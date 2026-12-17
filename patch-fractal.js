// patch-fractal.js — deterministic fractal detail for a plangen tile patch.
//
// Input is the 'plangen-patch' JSON written by plangen/patch-export.js: a
// cluster of planet tiles (core + halo) with their corner rings.
//
// Each tile is split into a fan of triangles (tile centre, corner k, corner k+1)
// and each triangle is refined by recursive midpoint displacement. Every vertex
// carries an integer key: corners and tile centres are keyed by their plangen
// id, and the midpoint of edge (a, b) is keyed by hash(min(ka,kb), max(ka,kb)).
// A midpoint's height depends only on its edge's endpoint keys and heights, so
// two tiles that share a border build the identical profile along it, and any
// patch of the planet regenerates the same detail.
//
// Nothing is stored: heightAt(q) finds the fan triangle containing q, descends
// `levels` times computing only the three midpoints it needs, and interpolates
// in the leaf. All geometry is on the unit sphere in planet coordinates, so the
// result is independent of which patch or projection asked for it.
//
//   var pf = new PatchFractal(patchJson, {levels, roughness, persistence, ...});
//   pf.heightAtXY(x, y)   — height at a point of the Erosion unit square
//   pf.tileAtXY(x, y)     — the patch tile record under that point (or null)
//   pf.coreOutline()      — [[x0,y0,x1,y1], ...] core boundary in square coords
//   pf.riverEntries(box, inset) — where water from upstream tiles off the map enters it

(function (root) {

    function mix32(h) {
        h ^= h >>> 16;
        h = Math.imul(h, 0x85ebca6b);
        h ^= h >>> 13;
        h = Math.imul(h, 0xc2b2ae35);
        h ^= h >>> 16;
        return h >>> 0;
    }

    function hash32(a, b) {
        return mix32((mix32((a ^ 0x9e3779b9) >>> 0) + Math.imul(b | 0, 0x27d4eb2f)) >>> 0);
    }

    // FNV-1a
    function hashString(s) {
        var h = 0x811c9dc5;
        for (var i = 0; i < s.length; i++) {
            h ^= s.charCodeAt(i);
            h = Math.imul(h, 0x01000193);
        }
        return h >>> 0;
    }

    function hashToUnit(k) {
        return mix32((k ^ 0x5bd1e995) >>> 0) / 4294967296;
    }

    function normalize(v) {
        var l = Math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
        return [v[0] / l, v[1] / l, v[2] / l];
    }

    function dot(a, b) {
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    }

    function cross(a, b) {
        return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
    }

    // Triple product: > 0 when q is left of the great circle a→b.
    function side(a, b, q) {
        return dot(cross(a, b), q);
    }

    // Smallest of the three edge tests: >= 0 means q is inside spherical triangle abc
    // (abc counter-clockwise seen from outside).
    function insideness(a, b, c, q) {
        return Math.min(side(a, b, q), side(b, c, q), side(c, a, q));
    }

    function smooth(t) {
        return t * t * (3 - 2 * t);
    }

    function PatchFractal(patch, opts) {
        if (!patch || patch.format !== 'plangen-patch') {
            throw new Error('Not a plangen-patch file');
        }
        opts = opts || {};
        this.levels = opts.levels !== undefined ? opts.levels : 7;
        this.roughness = opts.roughness !== undefined ? opts.roughness : 0.25;
        this.persistence = opts.persistence !== undefined ? opts.persistence : 0.55;
        this.seaRelief = opts.seaRelief !== undefined ? opts.seaRelief : 0.15;
        this.noiseAmp = opts.noiseAmp !== undefined ? opts.noiseAmp : 0.015;
        this.margin = opts.margin !== undefined ? opts.margin : 0.4;

        var seedKey = hashString(String(patch.seed));
        this.noiseKey = hash32(seedKey, 3);
        var cornerSalt = hash32(seedKey, 1);
        var tileSalt = hash32(seedKey, 2);

        var corners = {};
        for (var i = 0; i < patch.corners.length; i++) {
            var c = patch.corners[i];
            corners[c.id] = { key: hash32(cornerSalt, c.id), p: normalize(c.position), h: c.elevationMedian };
        }

        this.cornerById = corners;
        this.center = normalize(patch.center);
        var up = Math.abs(this.center[1]) > 0.99 ? [1, 0, 0] : [0, 1, 0];
        this.east = normalize(cross(up, this.center));
        this.north = cross(this.center, this.east);

        this.tiles = [];
        this.tris = [];
        for (var i = 0; i < patch.tiles.length; i++) {
            var t = patch.tiles[i];
            var tile = {
                id: t.id, core: t.core, ring: t.ring, elevation: t.elevation,
                outflow: t.outflow || 0, runoff: t.runoff || 0, sources: t.sources || [],
                v: { key: hash32(tileSalt, t.id), p: normalize(t.position), h: t.elevation },
                corners: []
            };
            for (var k = 0; k < t.corners.length; k++) {
                if (corners[t.corners[k]]) tile.corners.push(corners[t.corners[k]]);
            }
            // Order the ring counter-clockwise around the tile seen from outside.
            var tp = tile.v.p;
            var te = normalize(cross(Math.abs(tp[1]) > 0.99 ? [1, 0, 0] : [0, 1, 0], tp));
            var tn = cross(tp, te);
            tile.corners.sort(function (a, b) {
                return Math.atan2(dot(a.p, tn), dot(a.p, te)) - Math.atan2(dot(b.p, tn), dot(b.p, te));
            });
            this.tiles.push(tile);
            if (tile.corners.length !== t.corners.length) continue; // incomplete ring at the patch rim
            for (var k = 0; k < tile.corners.length; k++) {
                var a = tile.v, b = tile.corners[k], c2 = tile.corners[(k + 1) % tile.corners.length];
                var cen = normalize([a.p[0] + b.p[0] + c2.p[0], a.p[1] + b.p[1] + c2.p[1], a.p[2] + b.p[2] + c2.p[2]]);
                this.tris.push({
                    tile: tile, a: a, b: b, c: c2, cen: cen,
                    cosR: Math.min(dot(cen, a.p), dot(cen, b.p), dot(cen, c2.p)) - 1e-9
                });
            }
        }

        // Noise frequency must be the same everywhere on the planet, so derive it
        // from the global tile spacing rather than from any one tile's size.
        var spacing;
        if (patch.tileCount) {
            spacing = Math.sqrt(4 * Math.PI / patch.tileCount);
        } else {
            var sum = 0;
            for (var i = 0; i < this.tris.length; i++) sum += 2 * Math.acos(Math.min(1, dot(this.tris[i].a.p, this.tris[i].b.p)));
            spacing = sum / Math.max(1, this.tris.length);
        }
        this.noiseFreq = 8 / spacing;

        this.midCache = {};
        this.fitCore();
    }

    // Gnomonic projection about the patch centre, scaled so the core's bounding
    // box spans ±margin of the unit square. y points south (screen down).
    PatchFractal.prototype.project = function (q) {
        var d = dot(q, this.center);
        return [dot(q, this.east) / d, dot(q, this.north) / d];
    };

    PatchFractal.prototype.fitCore = function () {
        var lo = [Infinity, Infinity], hi = [-Infinity, -Infinity];
        for (var i = 0; i < this.tiles.length; i++) {
            if (!this.tiles[i].core) continue;
            var cs = this.tiles[i].corners;
            for (var k = 0; k < cs.length; k++) {
                var uv = this.project(cs[k].p);
                lo[0] = Math.min(lo[0], uv[0]); lo[1] = Math.min(lo[1], uv[1]);
                hi[0] = Math.max(hi[0], uv[0]); hi[1] = Math.max(hi[1], uv[1]);
            }
        }
        this.uc = (lo[0] + hi[0]) / 2;
        this.vc = (lo[1] + hi[1]) / 2;
        this.scale = 2 * this.margin / Math.max(hi[0] - lo[0], hi[1] - lo[1]);
    };

    PatchFractal.prototype.toXY = function (q) {
        var uv = this.project(q);
        return [(uv[0] - this.uc) * this.scale, -(uv[1] - this.vc) * this.scale];
    };

    PatchFractal.prototype.toSphere = function (x, y) {
        var u = x / this.scale + this.uc, v = -y / this.scale + this.vc;
        var c = this.center, e = this.east, n = this.north;
        return normalize([c[0] + u * e[0] + v * n[0], c[1] + u * e[1] + v * n[1], c[2] + u * e[2] + v * n[2]]);
    };

    // Coarse rough-terrain mask: oceans and lowlands stay smooth, mountains get rough.
    PatchFractal.prototype.relief = function (ha, hb) {
        var m = Math.max(ha, hb);
        return m > 0 ? 0.1 + m : this.seaRelief;
    };

    PatchFractal.prototype.midpoint = function (a, b, level) {
        var lo = Math.min(a.key, b.key), hi = Math.max(a.key, b.key);
        var cacheId = lo + ':' + hi;
        var m = this.midCache[cacheId];
        if (m) return m;
        var key = hash32(lo, hi);
        var amp = this.roughness * Math.pow(this.persistence, level) * this.relief(a.h, b.h);
        m = {
            key: key,
            p: normalize([a.p[0] + b.p[0], a.p[1] + b.p[1], a.p[2] + b.p[2]]),
            h: (a.h + b.h) / 2 + amp * (hashToUnit(key) * 2 - 1)
        };
        this.midCache[cacheId] = m;
        return m;
    };

    PatchFractal.prototype.locate = function (q) {
        var best = null, bestIn = -Infinity;
        for (var i = 0; i < this.tris.length; i++) {
            var t = this.tris[i];
            if (dot(t.cen, q) < t.cosR) continue;
            var ins = insideness(t.a.p, t.b.p, t.c.p, q);
            if (ins > bestIn) {
                bestIn = ins;
                best = t;
            }
        }
        return bestIn > -1e-9 ? best : null;
    };

    // Trilinear value noise on a global lattice (seamless across patches).
    PatchFractal.prototype.valueNoise = function (q, freq) {
        var x = q[0] * freq, y = q[1] * freq, z = q[2] * freq;
        var ix = Math.floor(x), iy = Math.floor(y), iz = Math.floor(z);
        var fx = smooth(x - ix), fy = smooth(y - iy), fz = smooth(z - iz);
        var key = this.noiseKey;
        function corner(dx, dy, dz) {
            return hashToUnit(hash32(hash32(hash32(key, ix + dx), iy + dy), iz + dz));
        }
        function lerp(a, b, t) { return a + (b - a) * t; }
        return lerp(
            lerp(lerp(corner(0, 0, 0), corner(1, 0, 0), fx), lerp(corner(0, 1, 0), corner(1, 1, 0), fx), fy),
            lerp(lerp(corner(0, 0, 1), corner(1, 0, 1), fx), lerp(corner(0, 1, 1), corner(1, 1, 1), fx), fy),
            fz) * 2 - 1;
    };

    PatchFractal.prototype.nearestTile = function (q) {
        var best = null, bestD = -Infinity;
        for (var i = 0; i < this.tiles.length; i++) {
            var d = dot(this.tiles[i].v.p, q);
            if (d > bestD) {
                bestD = d;
                best = this.tiles[i];
            }
        }
        return best;
    };

    PatchFractal.prototype.heightAt = function (q) {
        var tri = this.locate(q);
        if (!tri) return this.nearestTile(q).elevation;

        var a = tri.a, b = tri.b, c = tri.c;
        for (var level = 0; level < this.levels; level++) {
            var ab = this.midpoint(a, b, level);
            var bc = this.midpoint(b, c, level);
            var ca = this.midpoint(c, a, level);
            var kids = [[a, ab, ca], [ab, b, bc], [ca, bc, c], [ab, bc, ca]];
            var best = kids[3], bestIn = -Infinity;
            for (var k = 0; k < 4; k++) {
                var ins = insideness(kids[k][0].p, kids[k][1].p, kids[k][2].p, q);
                if (ins > bestIn) {
                    bestIn = ins;
                    best = kids[k];
                }
            }
            a = best[0]; b = best[1]; c = best[2];
        }

        // Barycentric weights from the spherical sub-triangle areas (≈ planar at leaf scale).
        var wa = Math.max(0, side(b.p, c.p, q)), wb = Math.max(0, side(c.p, a.p, q)), wc = Math.max(0, side(a.p, b.p, q));
        var sum = wa + wb + wc;
        var h = sum > 0 ? (wa * a.h + wb * b.h + wc * c.h) / sum : (a.h + b.h + c.h) / 3;

        if (this.noiseAmp) {
            // About eight noise cells across a tile.
            h += this.noiseAmp * this.relief(h, h) * this.valueNoise(q, this.noiseFreq);
        }
        return h;
    };

    PatchFractal.prototype.heightAtXY = function (x, y) {
        return this.heightAt(this.toSphere(x, y));
    };

    PatchFractal.prototype.tileAtXY = function (x, y) {
        var q = this.toSphere(x, y);
        var tri = this.locate(q);
        return tri ? tri.tile : null;
    };

    // Borders of the core region: core-tile edges not shared with another core tile.
    PatchFractal.prototype.coreOutline = function () {
        var count = {}, seg = {};
        for (var i = 0; i < this.tiles.length; i++) {
            var t = this.tiles[i];
            if (!t.core) continue;
            for (var k = 0; k < t.corners.length; k++) {
                var a = t.corners[k], b = t.corners[(k + 1) % t.corners.length];
                var id = a.key < b.key ? a.key + ':' + b.key : b.key + ':' + a.key;
                count[id] = (count[id] || 0) + 1;
                seg[id] = [a, b];
            }
        }
        var out = [];
        for (var id in count) {
            if (count[id] !== 1) continue;
            var p0 = this.toXY(seg[id][0].p), p1 = this.toXY(seg[id][1].p);
            out.push([p0[0], p0[1], p1[0], p1[1]]);
        }
        return out;
    };

    // Water that plangen routes into an on-map tile from a neighbour that is off
    // the map (or not in the patch at all). A tile is on the map when its centre
    // lies within ±box of the square. Each entry sits at the shared border, or
    // if that is outside ±inset, at the first point inside it on the way to the
    // receiving tile's centre (keeping entries clear of the map rim, where
    // water would drain straight back off). flow is in plangen outflow units.
    PatchFractal.prototype.riverEntries = function (box, inset) {
        var byId = {};
        if (inset === undefined) inset = box;
        var within = function (xy, b) { return Math.abs(xy[0]) <= b && Math.abs(xy[1]) <= b; };
        var inside = function (xy) { return within(xy, box); };
        for (var i = 0; i < this.tiles.length; i++) {
            this.tiles[i].xy = this.toXY(this.tiles[i].v.p);
            byId[this.tiles[i].id] = this.tiles[i];
        }
        var entries = [];
        for (var i = 0; i < this.tiles.length; i++) {
            var t = this.tiles[i];
            if (t.elevation <= 0 || !inside(t.xy)) continue;
            for (var k = 0; k < t.sources.length; k++) {
                var src = t.sources[k];
                if (byId[src.id] && inside(byId[src.id].xy)) continue;
                var a = this.cornerById[src.corners[0]], b = this.cornerById[src.corners[1]];
                if (!a || !b) continue;
                var mid = this.toXY(normalize([a.p[0] + b.p[0], a.p[1] + b.p[1], a.p[2] + b.p[2]]));
                var xy = t.xy;
                for (var s = 0; s <= 20; s++) {
                    var p = [mid[0] + (t.xy[0] - mid[0]) * s / 20, mid[1] + (t.xy[1] - mid[1]) * s / 20];
                    if (within(p, inset)) {
                        xy = p;
                        break;
                    }
                }
                entries.push({ x: xy[0], y: xy[1], flow: src.outflow, from: src.id, to: t.id });
            }
        }
        return entries;
    };

    root.PatchFractal = PatchFractal;
    root.patchHash32 = hash32;
    if (typeof module !== 'undefined' && module.exports) {
        module.exports = { PatchFractal: PatchFractal, hash32: hash32, hashToUnit: hashToUnit };
    }
})(typeof window !== 'undefined' ? window : this);

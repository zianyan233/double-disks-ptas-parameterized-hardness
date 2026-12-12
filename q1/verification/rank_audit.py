#!/usr/bin/env python3
"""Exact independent checks of the signed rank rule and channel elimination.

No intersections are estimated. A prescribed fixed point is realized by
families of rational-radius disk arcs. The projections are clamped, including
cases where the fixed point is outside the rectangular projection domain.
"""
from collections import Counter
from itertools import product
from math import lcm
import json

if not __debug__:
    raise SystemExit("Run without -O.")

DIRECTIONS = ((0, 1, 1), (3, 4, 5), (-3, 4, 5), (20, 21, 29), (-20, 21, 29))
D = lcm(*(z for _, _, z in DIRECTIONS)) * 10**15
QUERIES = list(product(range(-6, 7, 2), repeat=2))


def sign(x):
    return int(x > 0) - int(x < 0)


def clip(x):
    return min(6, max(-6, x))


def vertical_arcs(u, v, side, R, directions):
    """Every extreme arc passes through (clamp(u),v).
    Subordinate arcs test nontrivial finite unions.  The slopes are <1.
    side=+1 means the site is below the query; -1 means it is above.
    """
    sites = []
    for x, y, z in directions:
        assert x*x+y*y == z*z and R % z == 0 and y > 0
        a, b = clip(u)-R*x//z, v-side*(R*y//z)
        assert (a-clip(u))**2 + (b-v)**2 == R**2
        sites.extend(((a, b), (a, b-side), (a+1, b-3*side)))
    for a, b in sites:
        assert all(2*(a-t)**2 < R**2 for t in (-6, 6))
        assert all(side*(t-b) > 0 for t in (-6, 6))
        assert (a-clip(u))**2 + (b-v)**2 >= R**2
    return sites


def covered(sites, x, y, R):
    return any((x-a)**2+(y-b)**2 <= R*R for a, b in sites)


def infer(p, m, sv, sh):
    """Only the trichotomies of the two rank cuts are available here."""
    if p == m == 0:
        return True, True
    if p*m <= 0:
        return sv*(p-m) < 0, None
    return None, sh*(p+m) < 0


def check_rank():
    c = Counter()
    # Include exact hits, ties on either diagonal, inside and outside cuts,
    # and comparison frames in both signed directions, for radii 1 and 2.
    for k, sv, sh, (u, v), family in product(
            (1, 2), (-1, 1), (-1, 1),
            product(range(-8, 9), repeat=2), (0, 1)):
        R = k*D
        # The mixed set is a stress test of the contraction condition,
        # not an assumption that one orientation bin has this full aperture.
        vertical = vertical_arcs(u, v, sv, R,
                                 DIRECTIONS if family else (DIRECTIONS[3],))
        horizontal = vertical_arcs(v, u, sh, R,
                                   DIRECTIONS if family else (DIRECTIONS[4],))
        for x, y in QUERIES:
            p, m = sign((x+y)-(u+v)), sign((x-y)-(u-v))
            f, g = infer(p, m, sv, sh)
            c["queries"] += 1
            c["clamped"] += int(u != clip(u) or v != clip(v))
            c["one_tie"] += int((p == 0) != (m == 0))
            c["both_tie"] += int(p == m == 0)
            assert f is not None or g is not None
            if f is not None:
                c["vertical"] += 1
                assert f == covered(vertical, x, y, R)
            if g is not None:
                c["horizontal"] += 1
                assert g == covered(horizontal, y, x, R)
    assert min(c.values()) > 0
    return dict(c)


def check_elimination():
    # Three modes, each with two signed channels. Per channel: absent,
    # undetermined false/true, or determined false/true. Enumerate all.
    c = Counter()
    modes = (0, 0, 1, 1, 2, 2)
    for status in product((-1, 0, 1, 2, 3), repeat=6):
        unresolved = [i for i, u in enumerate(status) if u in (0, 1)]
        if any(modes[i] != modes[j] for i in unresolved for j in unresolved):
            continue  # some two nonempty channels have no rank decision
        hits = [i for i, u in enumerate(status) if u == 3]
        chosen = modes[hits[0]] if hits else modes[unresolved[0]] if unresolved else None
        gain = any(s in (1, 3) for s in status)
        retained = any(modes[i] == chosen and s in (1, 3) for i, s in enumerate(status))
        assert retained == gain
        c["admissible"] += 1
        c["covered"] += int(gain)
        c["without_mode"] += int(chosen is None)
    return dict(c)


if __name__ == "__main__":
    print(json.dumps({"ranks": check_rank(), "channels": check_elimination()},
                     indent=2, sort_keys=True))

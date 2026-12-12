#!/usr/bin/env python3
"""Independent finite tests for the path DP in a fixed orientation mode.

Coordinates are integers divided by SCALE. Exact disk membership uses squares,
and an exact radical comparator is used only in a separate completeness check.
The dynamic program and the unrestricted binary assignment enumeration use
neither envelopes nor the chosen winners to compute their optima.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from random import Random

if not __debug__:
    raise SystemExit("Do not use optimized Python: the tests require assertions.")

SCALE = 1600
CELL = SCALE // 16
BAD = -10**6


def covers(site, client, radius):
    x, y = site
    a, b = client
    return (x-a)**2 + (y-b)**2 <= (SCALE*radius)**2


def cmp_arc(a, A, b, B):
    """Sign of a+sqrt(A) - b-sqrt(B) for strictly positive radicands."""
    assert A > 0 and B > 0
    if a < b:
        return -cmp_arc(b, B, a, A)
    if a == b:
        return (A > B) - (A < B)
    d = a-b
    z = B-A-d*d
    if z <= 0:
        return 1
    return (4*d*d*A > z*z) - (4*d*d*A < z*z)


def witness(sites, colors, radius, q, below):
    candidates = [i for i, r in enumerate(colors) if r == radius]
    if not candidates:
        return -1  # dummy before the first AP; cannot certify a query
    x, y = q
    values = [(v if below else -v, (SCALE*radius)**2 - (x-u)**2)
              for u, v in sites]
    w = candidates[0]
    for i in candidates[1:]:
        if cmp_arc(*values[i], *values[w]) > 0:
            w = i
    assert (sites[w][1] < y) == below
    return w


def merge(local, events):
    """Topological sort of all consecutive local schedule constraints."""
    after = [[] for _ in range(events)]
    deg = [0] * events
    for calls in local:
        order = [c[-1] for c in sorted(calls)]
        for a, b in zip(order, order[1:]):
            after[a].append(b)
            deg[b] += 1
    ready = [e for e, x in enumerate(deg) if x == 0]
    result = []
    while ready:
        e = ready.pop()
        result.append(e)
        for v in after[e]:
            deg[v] -= 1
            if not deg[v]:
                ready.append(v)
    return result


def direct(sites, lists, colors):
    score = 0
    for radius, endpoints, queries in lists:
        for q in queries:
            hit = any(c == radius and covers(p, q, radius)
                      for j, _ in endpoints for p, c in zip(sites[j], colors[j]))
            if radius == 2 and not hit:
                return BAD
            score += int(radius == 1 and hit)
    return score


def replay(sites, lists, colors, stats):
    """Every coloring has a monotone merged witness plan, even if infeasible."""
    local = [[] for _ in sites]
    events = []
    for e, (r, ends, queries) in enumerate(lists):
        last = {j: -1 for j, _ in ends}
        for u, q in enumerate(queries):
            ranks = []
            for j, below in ends:
                w = witness(sites[j], colors[j], r, q, below)
                assert last[j] <= w
                last[j] = w
                hit = w >= 0 and colors[j][w] == r and covers(sites[j][w], q, r)
                assert hit == any(c == r and covers(p, q, r)
                                  for c, p in zip(colors[j], sites[j]))
                stats["winner_tests"] += 1
                ranks.append((j, w))
                local[j].append((w, e, u, len(events)))
            events.append((e, u, r, q, ranks))
    order = merge(local, len(events))
    assert len(order) == len(events)
    active = [-1] * len(sites)
    cursor = [0] * len(lists)
    score, ok = 0, True
    for event in order:
        e, u, r, q, ranks = events[event]
        assert u == cursor[e]
        cursor[e] += 1
        hit = False
        for j, w in ranks:
            assert w >= active[j]
            active[j] = w
            hit |= w >= 0 and colors[j][w] == r and covers(sites[j][w], q, r)
        if r == 2 and not hit:
            ok = False
        if r == 1 and hit:
            score += 1
    return score if ok else BAD


def brute(sites, lists, stats):
    optimum = BAD
    for colors in product(*(product((1, 2), repeat=len(row)) for row in sites)):
        value = direct(sites, lists, colors)
        assert replay(sites, lists, colors, stats) == value
        optimum = max(optimum, value)
        stats["assignments"] += 1
        stats["feasible_assignments"] += int(value != BAD)
    return optimum


def dp(sites, lists, stats):
    """State per vertex encodes current site rank and its assigned radius.
    The next transition colors just one future site or consumes one list head.
    No history or optimum-specific ranks are part of this recurrence.
    """
    lengths = tuple(len(row[2]) for row in lists)

    @lru_cache(None)
    def solve(current, cursors):
        if cursors == lengths:
            # Completing remaining site lists is cost-free, with arbitrary colors.
            return 0
        best = BAD
        for j, v in enumerate(current):
            nxt = (v+1)//2
            if nxt < len(sites[j]):
                for bit in (0, 1):
                    state = current[:j] + (1+2*nxt+bit,) + current[j+1:]
                    best = max(best, solve(state, cursors))
        for e, u in enumerate(cursors):
            if u == lengths[e]:
                continue
            r, ends, queries = lists[e]
            hit = any(current[j] > 0 and (current[j]-1) % 2 + 1 == r
                      and covers(sites[j][(current[j]-1)//2], queries[u], r) for j, _ in ends)
            if r == 2 and not hit:
                continue
            nextpos = cursors[:e] + (u+1,) + cursors[e+1:]
            tail = solve(current, nextpos)
            if tail != BAD:
                best = max(best, tail + int(r == 1 and hit))
        return best

    answer = solve((0,) * len(sites), (0,) * len(lists))
    stats["dp_states"] += solve.cache_info().currsize
    solve.cache_clear()
    return answer


def path_cases():
    """Every hard edge bridging an occupied middle slot is forbidden."""
    count = 0
    for bits in product((False, True), repeat=10):
        occupied = [i for i, y in enumerate(bits) if y]
        pairs = {(a, b) for a in occupied for b in occupied
                 if b-a == 1 or (b-a == 2 and not bits[a+1])}
        assert pairs <= set(zip(occupied, occupied[1:]))
        count += 1
    # Reversing a shared event order is possible in a triangle if the
    # center vacancy rule is dropped. Local schedules need not then merge.
    triangle = [[(0, 2), (1, 0)], [(0, 0), (1, 1)], [(0, 1), (1, 2)]]
    assert not merge(triangle, 3)
    return count


def instances():
    rng = Random(25201)
    def row(slot, m):
        choices = [(0, 0), (30, 0), (49, 0), (50, 0), (99, 0), (0, 1),
                   (50, 1), (99, 1), (0, 2), (50, 2), (99, 2), (50, 3)]
        return sorted((x, SCALE*slot+y) for x, y in rng.sample(choices, m))

    # Entries are integer vertical slots of the side-1/16 cells.
    for slots, sizes, spec, repeat in (
            ((0,), (4,), ((1, 1, 4), (-2, 2, 4)), 15),
            ((0, 2), (3, 3), ((1, 1, 4), (-2, 2, 3), (4, 2, 2)), 12),
            ((0, 4), (3, 3), ((2, 2, 3), (-1, 1, 3), (5, 1, 4)), 12),
            ((0, 2, 6), (2, 3, 2), ((1, 1, 4), (4, 2, 4), (7, 1, 2)), 12),
            ((0, 2, 6, 8), (2, 2, 2, 2), ((1, 1, 3), (4, 2, 3), (7, 1, 3)), 15),
            ((0, 4, 6, 10), (2, 2, 2, 2), ((2, 2, 3), (5, 1, 3), (8, 2, 3)), 10)):
        for _ in range(repeat):
            points = [row(v, m) for v, m in zip(slots, sizes)]
            lists = []
            for y, r, t in spec:
                ends = [(i, v < y) for i, v in enumerate(slots) if abs(v-y) == r]
                assert ends
                assert r != 2 or y not in slots
                qs = row(y, t)
                if r == 2:
                    assert not any(covers(p, q, 1) for q in qs for site in points for p in site)
                lists.append((r, ends, qs))
            yield points, lists


def main():
    stats = Counter(path_patterns=path_cases())
    for sites, lists in instances():
        stats["instances"] += 1
        a = brute(sites, lists, stats)
        b = dp(sites, lists, stats)
        assert a == b, (a, b, sites, lists)
        stats["impossible_modes"] += int(a == BAD)
        stats["positive_modes"] += int(a > 0)
    assert stats["impossible_modes"] and stats["positive_modes"]
    print(json.dumps(stats, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

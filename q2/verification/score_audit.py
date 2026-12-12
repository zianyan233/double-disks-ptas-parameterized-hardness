#!/usr/bin/env python3
"""Independent all-assignment replay of the score lemma and the one-sided clock.

Each reward is represented by its own radius-one incidence mask.  No pair
accounting is used to compute the reference gain.  The finite networks exercise
the hypotheses of the abstract forcing argument, not the geometric embedding.
"""
import json
from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def network(n, edges, sizes, stats):
    """sizes[i]=0 for a bridge; otherwise number of labels at a fallback."""
    m = len(edges)
    assert len(sizes) == m
    degree = Counter(p for endpoints in edges for p in endpoints)
    reached = {0}
    for _ in range(n):
        for p, q in edges:
            if p in reached or q in reached:
                reached.update((p, q))
    assert reached == set(range(n))

    positive = [(1 << i) for i in range(n)]
    negative = [(1 << (n + i)) for i in range(m)]
    labels, next_index = [], n + m
    for d in sizes:
        labels.append([1 << (next_index + j) for j in range(d)])
        next_index += d
    blocks = [i for i, d in enumerate(sizes) if d]
    assert len(blocks) % 2 == 0
    partner = {i: blocks[j ^ 1] for j, i in enumerate(blocks)}
    rewards, required, locks = [positive[0]], [], []
    for p, a in enumerate(positive):
        rewards.extend([a] * (2 * degree[p]))
    for i, (p, q) in enumerate(edges):
        b = negative[i]
        required.extend((positive[p] | b, positive[q] | b))
        if not sizes[i]:
            rewards.extend([b] * 4)
            continue
        rewards.extend([b] * 2)
        required.append(sum(labels[i]))
        for a in labels[i]:
            rewards.extend([b | a, b | a])
            locks.append(a | b | negative[partner[i]])

    fallback = sum(negative)
    top = sum(positive)
    baseline = sum(2 * (1 + d) if d else 4 for d in sizes)
    assert fallback.bit_count() == m
    assert all(x & fallback != x for x in required + locks)
    assert sum(bool(x & fallback) for x in rewards) == baseline
    stats["networks"] += 1
    best = [-1, -1]
    opt = [set(), set()]
    for S in range(1 << next_index):
        stats["assignments"] += 1
        if any(S & r == r for r in required):
            continue
        stats["locally_feasible"] += 1
        actual = sum(bool(S & r) for r in rewards)
        pairs = 0
        active = S & top == top and not (S & fallback)
        for i, (p, q) in enumerate(edges):
            x = bool(S & positive[p])
            y = bool(S & positive[q])
            z = not bool(S & negative[i])
            d = sizes[i] or 1
            a = sum(not (S & v) for v in labels[i]) if sizes[i] else 1
            assert x <= z and y <= z and 1 <= a <= d
            group = x + y + (d - a if z else d + 1)
            assert group <= d + 1
            assert (group == d + 1) == (x == y == z and (not z or a == 1))
            pairs += group
            active = active and a == 1
        assert actual == 2 * pairs + bool(S & positive[0])
        assert actual <= baseline + 1
        assert (actual > baseline) == active
        assert (actual == baseline) == (not (S & top) and S & fallback == fallback)
        if any(S & r == r for r in locks):
            continue
        stats["lock_feasible"] += 1
        assert (actual == baseline) == (S == fallback)
        if active:
            assert S.bit_count() == n + sum(d - 1 for d in sizes if d)
        # Two independent final feasibility families: one forbids all-positive
        # activation by a large-disk test, the other permits every local profile.
        for yes in (False, True):
            if not yes and S & top == top:
                continue
            if actual > best[yes]:
                best[yes] = actual
                opt[yes].clear()
            if actual == best[yes]:
                opt[yes].add(S)
    assert best == [baseline, baseline + 1]
    assert opt[False] == {fallback}
    expected = 1
    for d in sizes:
        expected *= d or 1
    assert len(opt[True]) == expected


def check_clocks(stats):
    for bound in range(17):
        for f in (lambda i: i ** 2 + 1, lambda i: 33 - i,
                  lambda i: (19 * i + 7) % 23, lambda i: int(i == 0)):
            for bits, exponent in product((1, 3, 17, 24), (0, 1, 3)):
                deadline = max(map(f, range(bound + 1))) * bits ** exponent
                for yes in (False, True):
                    for k in range(34 if yes else bound + 1):
                        limit = f(k) * bits ** exponent
                        for elapsed in {0, limit, min(limit, deadline), min(limit, deadline + 1)}:
                            assert elapsed <= limit
                            result = None if elapsed > deadline else 12 + int(yes)
                            assert (result is None or result > 12) == yes
                            stats["clock_cases"] += 1
                            stats["yes_timeouts"] += int(result is None)
    assert stats["yes_timeouts"] > 0


def main():
    stats = Counter()
    for n, edges in ((2, [(0, 1), (1, 0)]),
                     (3, [(0, 1), (1, 2), (2, 0)]),
                     (4, [(1, 0), (1, 2), (3, 1)]),
                     (3, [(0, 1), (1, 2), (0, 2), (1, 0)])):
        for sizes in product(range(4), repeat=len(edges)):
            if sum(d > 0 for d in sizes) not in (0, 2, 4):
                continue
            if sum(sizes) > 8:
                continue
            network(n, edges, sizes, stats)
    check_clocks(stats)
    print(json.dumps(dict(stats), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

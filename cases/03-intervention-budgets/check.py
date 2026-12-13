"""Recompute the switch example with Python 3.10+ and no third-party packages."""
import json
from math import comb
from itertools import combinations


def need(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def signatures(states, queries):
    # One bit per test. Enumerate the missing sets that each test can complete.
    signatures = [0] * states
    for j, q in enumerate(queries):
        m = q
        while True:
            signatures[m] |= 1 << j
            if m == 0:
                break
            m = (m - 1) & q
    return signatures


def check_budget(d, r):
    n = 1 << d
    k = min(r, d - 1)
    legal = [q for q in range(n) if q.bit_count() <= r]
    layer = [q for q in legal if q.bit_count() == k]
    complete = signatures(n, legal)
    compact = signatures(n, layer)
    c = sum(comb(d, j) for j in range(r + 1)) + int(r < d)
    need(c == len(set(complete)) == len(set(compact)), (d, r, 'classes'))
    need(len(layer) == comb(d, k), (d, r, 'layer'))
    # The all-missing state and deficit q differ only at q in the entire legal panel.
    col = {q: j for j, q in enumerate(legal)}
    for q in layer:
        need(complete[q] ^ complete[-1] == 1 << col[q], (d, r, 'witness', q))
    return dict(d=d, r=r, classes=c, tests=len(layer), allowed=len(legal))


def arbitrary_families(d=3):
    # Independently search ALL subpanels preserving the number of classes.
    # A subpanel only merges classes, so equality of the counts preserves the partition.
    n = 1 << d
    choices = list(range(n))
    families = 0
    for mask in range(1 << n):
        qs = [q for q in choices if mask & (1 << q)]
        candidate = {
            q for q in qs if any(
                not q & (1 << i) and all((p & q) != q or p & (1 << i) or p == q for p in qs)
                for i in range(d))
        }
        target = len(set(signatures(n, qs)))
        for k in range(len(qs) + 1):
            for sub in combinations(qs, k):
                equivalent = len(set(signatures(n, sub))) == target
                need(equivalent == candidate.issubset(sub), (qs, sub))
        families += 1
    return families


def main():
    rows = [check_budget(d, r) for d in range(1, 13) for r in range(d + 1)]
    print(json.dumps(dict(arbitrary_three_switch_families=arbitrary_families(),
                          budgets_checked=len(rows), twelve_switches=rows[-13:]), indent=2))


if __name__ == '__main__':
    main()

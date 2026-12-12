"""Independent integer checks of the pairwise ledger.

No imports from the planner. Integers, including cross-multiplied
inequalities, are exact. These finite tests are not a uniform proof.
"""

from collections import Counter
from itertools import permutations, product
import json


stats = Counter()


def require(event, label):
    if not event:
        raise ArithmeticError(label)


def prefixes():
    """All row words of lengths 0..8 from {0,1,8}, all n=2..4.
    Opponents' choices are arbitrary, not aligned with this observer.
    """
    for n in range(2, 5):
        for m in range(9):
            for seq in product((0, 1, 8), repeat=m):
                stats["ordered_rows"] += 1
                highs = [max(seq[s:]) for s in range(m)]
                lows = [min(seq[s:]) for s in range(m)]
                bank = sorted(seq, reverse=True)[n-1] if m >= n else 0
                for i in range(n):
                    goods = seq[i::n] == tuple(highs[i::n])
                    chores = seq[i::n] == tuple(lows[i::n])
                    if not goods and not chores:
                        continue
                    if goods and m >= n:
                        require(seq[i] >= bank, "first turn misses bank")
                        stats["banked_first"] += 1
                    for end in range(m+1):
                        own = seq[i:end:n]
                        require(len(own) == (end+n-1-i)//n, "turn count")
                        for j in range(n):
                            if i == j:
                                continue
                            other = seq[j:end:n]
                            if goods:
                                charged = other if i < j else other[1:]
                                require(sum(charged) <= sum(own), "favorite pairing")
                                stats["goods_prefix"] += 1
                            if chores:
                                charged = own if not end % n and i < j else own[:-1]
                                require(sum(charged) <= sum(other), "cheapest pairing")
                                stats["chore_prefix"] += 1


def rotations():
    """Exact repeated-type ledger, including the incomplete last cycle."""
    for n in range(2, 7):
        for tiny, alphabet in ((True, (0, 1, 3)), (False, (8, 9))):
            for vector in product(alphabet, repeat=n):
                totals = [0]*n
                for k in range(2*n+1):
                    recipients = [(i+k) % n for i in range(n)]
                    require(sorted(recipients) == list(range(n)), "non-bijection")
                    for i, column in enumerate(recipients):
                        totals[i] += vector[column]
                    if (k+1) % n == 0:
                        require(min(totals) == max(totals), "unequal full cycle")
                    if tiny:
                        require(max(totals)-min(totals) <= n*3, "tail overcharge")
                    else:
                        require(8*max(totals) <= 9*min(totals), "non-flat rotation")
                    stats["rotation_prefix"] += 1


def resets():
    """Enumerate all within-packet permutations, n=2,3, any 1..n+1
    active packets. Packets are in increasing order of scale, which
    loses no row patterns because prefix tests concern whole updates.
    Use beta=4/5, epsilon=1/16, r=9/8, K=32(q+1), B=K+1.
    """
    for n in (2, 3):
        q = n*(n+1)
        K = 32*(q+1)
        B = K+1
        rows = list(permutations(range(n)))
        # Hypothetical previous total saturates 2M with M=1.
        old = 2
        skipped = [B**e for e in range(1, q+1)]
        for k in range(1, n+2):
            for labels in product(rows, repeat=k):
                gs = [[B**(q+1+n*p+rank) for rank in option]
                      for p, option in enumerate(labels)]
                hi = max(gs[-1])
                require(old + sum(map(sum, gs)) <= 2*hi, "active history reset")
                for i in range(n):
                    mine = [g[i] for g in gs]
                    # All lower-ranked agents pick later on each guard.
                    reverse_ok = all(g[i] <= g[z] for g in gs for z in range(i))
                    for j in range(n):
                        if i == j:
                            continue
                        credit = sum(g[j] for g in gs)
                        owe = old + sum(mine)
                        require(16*(owe-mine[-1]) <= credit, "peak exemption")
                        stats["paid_comparisons"] += 1
                        if not reverse_ok:
                            continue
                        for cycles in (0, n+1, 2*(n+1)):
                            # Nondecreasing costs make every chooser legitimate.
                            # A jump at i's turn stresses the shifted comparison.
                            cyclic = [B**(2*q+1+(s+n-i)//n) for s in range(n*cycles)]
                            own = cyclic[i::n]
                            other = cyclic[j::n]
                            for e in range(q):
                                # Worst e-member subset of the protected leftovers.
                                extra = sum(skipped[q-e:])
                                require(K*extra <= q*credit, "set-aside")
                                guard_drop = mine[-1] if i < j else 0
                                cycle_drop = own[-1] if i > j and own else 0
                                require(not (guard_drop and cycle_drop), "two deletions")
                                require(16*(owe+extra-guard_drop) <= credit, "guards")
                                require(sum(own)-cycle_drop <= sum(other), "rounds")
                                # Saturate passive slack: a=U=16, x=r*a+eps*U=19.
                                cost = 19+owe+extra+sum(own)
                                rhs = 16+credit+sum(other)
                                require(4*(cost-guard_drop-cycle_drop) <= 5*rhs,
                                        "literal chore test")
                                stats["guarded_terminal"] += 1


def negative_controls():
    """Counterexamples only to local variants, not to online algorithms."""
    q = 6
    B = 32*(q+1)+1
    L, H = B**(q+1), B**(q+2)
    # With forward instead of reverse guards, agent 1 can be charged H
    # in a guard, then H on the final turn of a complete cyclic portion.
    # Agent 0 takes L in the guard; all earlier cyclical turns cost zero.
    require(4*(2*H-H) > 5*L, "missed same-order obstruction")
    # With reversed guards but no residue protection, agent 0 can likewise
    # face H in a guard and H on the initial turn of a partial last cycle.
    scheduled = [0]*q+[H]
    require(4*(H+sum(scheduled[::2])-H) > 5*(L+sum(scheduled[1::2])),
            "missed residue obstruction")
    stats["negative_controls"] = 2


def shares():
    """Enumerate every comparison partition and every ownership map."""
    for n, m in ((2, 6), (3, 5)):
        maps = tuple(product(range(n), repeat=m))
        for values in product((0, 1, 7), repeat=m):
            allocations = []
            for allocation in maps:
                total, peak = [0]*n, [0]*n
                for a, cost in zip(allocation, values):
                    total[a] += cost
                    peak[a] = max(peak[a], cost)
                allocations.append((total, peak))
            goods = max(min(t) for t, _ in allocations)
            chores = min(max(t) for t, _ in allocations)
            for total, peak in allocations:
                for i in range(n):
                    if all(4*(total[j]-peak[j]) <= 5*total[i] for j in range(n)):
                        require(4*goods <= (4+5*(n-1))*total[i], "goods share")
                        stats["goods_MMS"] += 1
                    if all(4*(total[i]-peak[i]) <= 5*total[j] for j in range(n)):
                        require((5+4*(n-1))*total[i] <= (5*n+4*(n-1))*chores,
                                "chore share")
                        stats["chore_MMS"] += 1


if __name__ == "__main__":
    prefixes()
    rotations()
    resets()
    negative_controls()
    shares()
    print(json.dumps(dict(stats), indent=2, sort_keys=True))

"""Exact checks for the fixed-agent reordering construction (stdlib only).

The packet machinery uses magnitude codes e=-1 (zero) and e>=0 (32**e).
Thus all values represented are exact integers.  We never round arbitrary
values onto this grid.  A reference test uses r=16, epsilon=1, beta=1/18.
The analytical sufficient width is enormous for the small test horizons.
We test early updates *only* with a direct packet/charge certificate;
the scheduler equations are checked separately.  This tests transitions,
not an assertion that the worst-case buffer bound is attained in examples.
"""
from collections import Counter, defaultdict
from itertools import product, combinations, permutations
import hashlib

if not __debug__:
    raise SystemExit("Run without -O: this verifier requires active assertions.")

R = 18
r = 16
eps = 1


def value(e):
    return 0 if e == -1 else 1 << (5*e)


def iroot_up(n, a):
    x, y = 0, n+1
    while x+1 < y:
        z = (x+y)//2
        if z**a <= n:
            x = z
        else:
            y = z
    return y


class Params:
    def __init__(self, n, N):
        self.n, self.N = n, N
        assert n >= 2 and N >= 1
        q = self.q = n*(n+1)
        self.K = 2*q+2
        L = self.lam = iroot_log(self.K, r)
        C = self.C = q*N + n*2**n*N**(n*n)
        u = self.u = iroot_log(C, r)
        d = 3**(n-1)
        t = iroot_up(N, d+1)
        self.T = t**d
        self.J = n*t
        self.D = 3*n*q+1
        self.ell = (self.J+1)*self.D + n+2
        P = self.P = n*(2*self.ell+1)
        p = P
        for _ in range(n-1):
            p = (L+1)*p**3
        Z = u+self.T+L*p+1
        self.B = n*n*Z+n
        size = n*P+q+n*self.B+n*(u+1)**n
        self.b = q*((size+q-1)//q)
        assert self.b % q == 0 and size <= self.b < size+q


def iroot_log(x, a):
    s = 1
    while a**s < x:
        s += 1
    return s


def hall(A):
    """Find an injection, else return a deficient union; exact small n."""
    n = len(A)
    match = {}
    def visit(i, seen):
        for x in A[i]:
            if x not in seen:
                seen.add(x)
                if x not in match or visit(match[x], seen):
                    match[x] = i
                    return True
        return False
    for i in range(n):
        if not visit(i, set()):
            for size in range(1, n+1):
                for s in combinations(range(n), size):
                    h = set().union(*(A[j] for j in s))
                    if len(h) < size:
                        return None, (s, h)
            raise AssertionError('no obstruction')
    out = [None]*n
    for x, i in match.items():
        out[i] = x
    assert len(set(out)) == n and all(x in A[i] for i, x in enumerate(out))
    return out, None


def thin(row, p, k, factor):
    """Construct a positive monotone k-separated or factor-flat subsequence."""
    if row.count(0) >= p:
        return 'flat', [i for i, x in enumerate(row) if x == 0][:p]
    groups = defaultdict(list)
    up, dn = {}, {}
    for i, x in enumerate(row):
        if x == 0:
            continue
        up[i] = max((up[j] for j in up if row[j]*k < x),
                    key=len, default=[]) + [i]
        dn[i] = max((dn[j] for j in dn if row[j] > k*x),
                    key=len, default=[]) + [i]
        if len(up[i]) >= p:
            return 'up', up[i]
        if len(dn[i]) >= p:
            return 'down', dn[i]
        groups[len(up[i]), len(dn[i])].append(i)
    for a in groups.values():
        b = min(row[i] for i in a)
        assert max(row[i] for i in a) <= b*k
        bands = defaultdict(list)
        for i in a:
            v = b*factor
            while v < row[i]:
                v *= factor
            bands[v].append(i)
        for sub in bands.values():
            if len(sub) >= p:
                return 'flat', sub[:p]
    assert len(row) < (iroot_log(k, factor)+1)*p**3
    return None, []


def check_search():
    failures = successes = 0
    for mode in ('goods', 'chores'):
        for a in product((0, 1, 4), repeat=6):
            rows = [a[:3], a[3:]]
            for tiny in product((0, 1, 4), repeat=2):
                pool = set(range(3))
                while len(pool) >= 2:
                    choice = max if mode == 'goods' else min
                    best = [choice(row[x] for x in pool) for row in rows]
                    if mode == 'goods':
                        A = [[x for x in pool if best[i] <= max(tiny[i], 2*row[x])]
                             for i, row in enumerate(rows)]
                    else:
                        A = [[x for x in pool if row[x] <= max(tiny[i], 2*best[i])]
                             for i, row in enumerate(rows)]
                    packet, fail = hall(A)
                    brute = any(all(x in A[i] for i,x in enumerate(perm))
                                for perm in permutations(pool, 2))
                    assert (packet is not None) == brute
                    if packet is not None:
                        successes += 1
                        break
                    rows_bad, hide = fail
                    assert 0 < len(hide) < len(rows_bad)
                    pool -= hide
                    for i in rows_bad:
                        after = choice(rows[i][x] for x in pool)
                        if mode == 'goods':
                            assert best[i] > max(tiny[i], 2*after)
                        else:
                            assert after > max(tiny[i], 2*best[i])
                    failures += 1
    print('ordinary matching and strict Hall exits:', successes, failures)
    stats = Counter()
    for row in product((0, 1, 2, 5, 11), repeat=6):
        mode, idx = thin(row, 2, 4, 2)
        got = [row[i] for i in idx]
        assert len(got) == 2 and idx == sorted(set(idx))
        if mode == 'flat':
            assert max(got) <= 2*min(got)
        elif mode == 'up':
            assert got[0] > 0 and 4*got[0] < got[1]
        else:
            assert got[1] > 0 and got[0] > 4*got[1]
        stats[mode] += 1
    print('thinning:', sorted(stats.items()))


def partial_only(k, active, a, b, val):
    """One candidate compatibility test, over individual packet endpoints."""
    if set(a) & set(b):
        return False
    for i in active:
        x, y = [val[g][i] for g in a], [val[g][i] for g in b]
        if max(x) >= min(y) and max(y) >= min(x):
            return False
        gap = max(min(y)-max(x), min(x)-max(y))
        if gap <= 0 or 32**min(gap, k.bit_length()) <= k:
            return False
    return True


class Check:
    def __init__(self, n, N, mode):
        self.p = Params(n, N)
        self.mode = mode
        self.n = n
        self.rows = range(n)
        self.val, self.owner, self.issued = [], [], []
        self.totals = [[0]*n for _ in self.rows]
        self.maximum = [[0]*n for _ in self.rows]
        self.active_max = [-1]*n
        self.active_amt = [[0]*n for _ in self.rows]
        self.active_big = [[0]*n for _ in self.rows]
        self.source = [None]*n
        self.ladders = []
        self.locked = set()
        self.types = Counter()
        self.stats = Counter()
        self.levels = [set() for _ in self.rows]
        self.charged = [set() for _ in self.rows]
        self.digest = hashlib.sha256()

    def ref(self, i):
        row = self.totals[i]
        return (row[i] if self.mode == 'goods' else
                min(row[j] for j in self.rows if i != j))

    def add(self, v):
        x = len(self.val)
        assert len(v) == self.n
        self.val.append(tuple(v))
        self.owner.append(None)
        for i, e in enumerate(v):
            assert e >= -1
            self.levels[i].add(e)
            assert len(self.levels[i]) <= self.p.N
        return x

    def send(self, x, j, source=None):
        assert self.owner[x] is None
        self.owner[x] = j
        self.issued.append(x)
        self.digest.update((str(x)+':'+str(j)+';').encode())
        for i, e in enumerate(self.val[x]):
            w = value(e)
            self.totals[i][j] += w
            self.maximum[i][j] = max(self.maximum[i][j], w)
            if source is not None:
                a, idx = source
                if self.ladders[a][1][i]:
                    self.active_amt[i][j] += w
                    self.active_big[i][j] = max(self.active_big[i][j], w)
                    if e > self.active_max[i]:
                        self.active_max[i] = e
                        self.source[i] = a, idx

    def certificate(self, normal=True):
        self.stats['checks'] += 1
        for i in self.rows:
            for j in self.rows:
                if i == j:
                    continue
                b, c = (j,i) if self.mode == 'goods' else (i,j)
                assert self.totals[i][b]-self.maximum[i][b] <= R*self.totals[i][c]
                if normal:
                    av, am = self.active_amt[i], self.active_big[i]
                    assert sum(av) <= 2*value(self.active_max[i])
                    assert av[b]-am[b] <= eps*av[c]
                    assert (self.totals[i][b]-av[b] <=
                            r*(self.totals[i][c]-av[c])+eps*self.ref(i))

    def ordinary(self, packets):
        assert len(packets) == self.n+1
        old = [self.ref(i) for i in self.rows]
        high_row = None
        for packet, high in packets:
            items = [self.val[x] for x in packet]
            if high is not None:
                assert all(value(v[high]) > old[high] for v in items)
                high_row = high
                for i, row in enumerate(zip(*items)):
                    a = [value(e) for e in row]
                    if self.mode == 'goods':
                        assert max(a) <= r*a[i] or self.p.C*max(a) <= old[i]
                    else:
                        assert a[i] <= r*min(a) or self.p.C*a[i] <= old[i]
                shift = 0
            else:
                tiny = []
                for i, row in enumerate(zip(*items)):
                    a = [value(e) for e in row]
                    assert max(a) <= old[i]
                    small = self.p.C*max(a) <= old[i]
                    assert small or max(a) <= r*min(a)
                    tiny.append(small)
                key = tuple(items), tuple(tiny)
                shift = self.types[key] % self.n
                self.types[key] += 1
                self.stats['cycles'] += int(shift == self.n-1)
            for i, x in enumerate(packet):
                self.send(x, (i-shift)%self.n)
        if high_row is not None:
            assert old[high_row] < self.ref(high_row)
            self.stats['high'] += 1
            assert self.stats['high'] <= self.n*self.p.N
        else:
            self.stats['low'] += 1
        self.certificate()

    def ladder(self, trigger, packets, tickets):
        p = self.p
        assert len(packets) == 2*p.ell+1
        src = [x for packet in packets for x in packet]
        assert len(src) == len(set(src)) == p.P and not self.locked.intersection(src)
        assert all(self.owner[x] is None for x in src)
        labels = [self.val[x] for x in src]
        direction = []
        for row in zip(*labels):
            if min(row) == max(row):
                direction.append(0)
            else:
                sign = 1 if row[0] < row[-1] else -1
                assert min(row) >= 0
                assert all((b-a)*sign > 0 and 32**min(abs(b-a),p.K.bit_length()) > p.K
                           for a,b in zip(row,row[1:]))
                direction.append(sign)
        assert direction[trigger]
        t = {self.val[x][trigger] for x in tickets}
        assert len(t) >= p.T and self.ref(trigger) < value(min(t))
        assert max(t) < min(z[trigger] for z in labels)
        assert not t & self.charged[trigger]
        self.charged[trigger].update(t)
        self.locked.update(src)
        self.ladders.append((packets, tuple(direction)))
        return len(self.ladders)-1

    def packet(self, a, idx):
        assert 0 <= idx <= 2*self.p.ell
        return self.ladders[a][0][idx]

    def outgoing(self, i, count):
        a, idx = self.source[i]
        s = self.ladders[a][1][i]
        assert s
        out = [(a,idx+s*j) for j in range(1,count+1)]
        for p in out:
            assert p[0] == a
            for x in self.packet(*p):
                assert x in self.locked and self.owner[x] is None
                assert self.val[x][i] > self.active_max[i]
        return out

    def select(self, fresh=None, skip=()):
        """Deterministic joint selection; full D distinct candidates per slot."""
        p = self.p
        active_rows = [i for i in self.rows if self.source[i] is not None]
        slots = []
        for i in active_rows:
            opts = self.outgoing(i, p.D+len(skip))
            slots.append([a for a in opts if a not in skip][:p.D])
        while len(slots) < self.n+1:
            if fresh is None:
                slots.append(slots[0])
            else:
                slots.append([(fresh,p.ell+j) for j in range(1,p.D+1)])
        chosen = []
        def visit(i):
            if i == len(slots):
                return True
            for a in slots[i]:
                good = True
                for b in chosen:
                    active = [j for j in self.rows if self.ladders[a[0]][1][j]
                              and self.ladders[b[0]][1][j]]
                    if not partial_only(p.K, active, self.packet(*a),
                                        self.packet(*b), self.val):
                        self.stats['conflicts'] += 1
                        good = False
                        break
                if good:
                    chosen.append(a)
                    if visit(i+1):
                        return True
                    chosen.pop()
            return False
        assert visit(0)
        assert len(chosen) == len(set(chosen)) == self.n+1
        return chosen

    def paid(self, trigger, packets, tickets):
        old = self.ref(trigger)
        a = self.ladder(trigger, packets, tickets)
        chosen = self.select(a)
        for z, slot in enumerate(chosen):
            for j, x in enumerate(self.packet(*slot)):
                self.send(x,(j+z+self.stats['paid'])%self.n,slot)
        self.stats['paid'] += 1
        assert self.stats['paid'] < self.p.J
        assert old < value(min(self.val[x][trigger] for x in tickets))
        assert value(max(self.val[x][trigger] for x in tickets)) <= self.ref(trigger)
        self.locked.clear()
        for b, _ in set(u for u in self.source if u is not None):
            for pack in self.ladders[b][0]:
                if self.owner[pack[0]] is None:
                    self.locked.update(pack)
        assert len(self.locked) <= self.n*self.p.P
        self.certificate()

    def cyclic(self, free):
        rows = [sorted(free,key=lambda x:(self.val[x][i],x),
                       reverse=self.mode=='chores') for i in self.rows]
        for j in range(len(free)):
            i = j%self.n
            while self.owner[rows[i][-1]] is not None:
                rows[i].pop()
            self.send(rows[i].pop(), i)
            if not len(self.issued)%self.p.q:
                self.certificate(False)

    def drain(self):
        p = self.p
        free = {x for x,a in enumerate(self.owner) if a is None}
        leftovers = []
        act = [i for i in self.rows if self.source[i] is not None]
        if self.mode == 'chores' and act:
            focal = act[0]
            skip = self.outgoing(focal, self.n+1)
            s = len(free)%p.q
            leftovers = [x for u in skip for x in self.packet(*u)][:s]
            free.difference_update(leftovers)
            slots = self.select(skip=skip)
            for u in slots:
                pack = set(self.packet(*u))
                for i in reversed(self.rows):
                    x = min(pack,key=lambda y:(self.val[y][i],y))
                    pack.remove(x)
                    free.remove(x)
                    self.send(x,i)
            self.certificate(False)
            assert len(free)%p.q == 0
        self.cyclic(free)
        for x in leftovers:
            self.send(x, focal)
        self.stats['set_aside'] += len(leftovers)
        self.certificate(False)
        assert len(self.val) == len(set(self.issued)) == len(self.issued)
        assert all(a is not None for a in self.owner)


def exact_paid(mode, length_adjust=0):
    """Early certified ladders: activation, opposite orientations, reuse.

    Each rank ticket is a distinct arrived unassigned item; these and
    every unissued guard are included in the full terminal check.
    """
    a = Check(3,3**10-1, mode)
    p = a.p
    # Initial true Hall match at a high level, then several low tuple
    # cancellations (tiny is not assumed merely because the entry is zero).
    for z in range(4):
        packs = []
        for i in range(a.n+1):
            if z == 0:
                V, high = [(100,100,100)]*a.n, 0
            else:
                V, high = [(0,100,100),(1,100,100),(2,100,100)], None
            packs.append(([a.add(x) for x in V], high))
        a.ordinary(packs)
    # In the first ladder A and B have the same orientation; C the
    # opposite. The second ladder is flat in C, the third flat in A.
    # The exact choices force multiple slots to compete for packets.
    for stage, (i, signs) in enumerate([(0,(1,1,-1)), (1,(-1,1,0)), (2,(0,-1,1))]):
        base = a.ref(i).bit_length()//5 + 1
        tickets = []
        for k in range(p.T):
            e = base+k
            v = [0,0,0]
            v[i] = e
            tickets.append(a.add(v))
        start = base+p.T
        out = []
        for k in range(p.P):
            row = []
            for j,s in enumerate(signs):
                if not s:
                    e = 0
                else:
                    first = start if j == i else 400
                    e = first+(k if s>0 else p.P-1-k)
                row.append(e)
            out.append(a.add(row))
        a.paid(i,[out[j:j+a.n] for j in range(0,p.P,a.n)],tickets)
    for k in range(length_adjust):
        a.add((-1,k,-1))
    a.drain()
    print(mode, 'certified transactions:', len(a.val), sorted(a.stats.items()),
          'issued sha256', a.digest.hexdigest())


def clocks():
    count = 0
    for q in (2,6,12,20):
        for b in (q,2*q,5*q):
            for m in range(3*q+2):
                u = 0
                for t in range(1,b+m+1):
                    virtual = m if t>=m else q*((max(0,t-b)+q-1)//q)
                    actual = min(m,max(0,t-b))
                    assert actual <= virtual <= min(t,m)
                    assert min(t,m)-actual <= b
                    assert actual in (u,u+1)
                    assert t%q or actual%q==0 or actual==m
                    u = actual
                    count += 1
                assert u==m
    print('exact queue clocks:',count)


if __name__ == '__main__':
    check_search()
    clocks()
    exact_paid('goods', 1)
    exact_paid('chores', 2)

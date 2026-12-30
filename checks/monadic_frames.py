"""The two constructions of Section 8 of the paper, on random finite frames.

A frame consists of points 0, ..., n-1, a partial order and a partition into worlds, such that
x E y <= z implies x <= u E z for some u.

First construction (Theorem 8): new worlds with copies of maximal points. The program checks that
  * the new structure is a frame,
  * translated formulas keep their truth values,
  * the frame G with the points 0 < 1 < 2 < 3 and the worlds {0}, {1,2,3} is no longer a p-morphic
    image of a generated subframe. Equivalently, the formula J is valid.

Second construction (Theorem 9): final worlds are replaced by worlds with at most k points that
are not maximal. The program checks that
  * the new structure satisfies the frame condition,
  * translated formulas keep their truth values,
  * the formulas of Lemma 8.4 that belong to M_k are true, and that the other ones can fail.

Run with: python3 monadic_frames.py   (Python 3, no packages needed, less than a minute)
"""
import itertools
import random

rnd = random.Random(1)


# ---------------------------------------------------------------- frames

def closure(n, rel):
    r = [[i == j or (i, j) in rel for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if r[i][k]:
                for j in range(n):
                    if r[k][j]:
                        r[i][j] = True
    return r


def is_frame(n, le, cl):
    return all(any(le[x][u] and cl[u] == cl[z] for u in range(n))
               for x in range(n) for y in range(n) if cl[x] == cl[y]
               for z in range(n) if le[y][z])


def random_frame():
    while True:
        n = rnd.randint(1, 7)
        worlds = rnd.randint(1, 3)
        cl = [rnd.randrange(worlds) for _ in range(n)]
        q = rnd.choice([.3, .5, .8])
        le = closure(n, {(i, j) for i in range(n) for j in range(i + 1, n) if rnd.random() < q})
        if is_frame(n, le, cl):
            return n, le, cl


def worlds_of(frame):
    """The worlds, with their maximal points, and whether they are final."""
    n, le, cl = frame
    for c in sorted(set(cl)):
        world = [x for x in range(n) if cl[x] == c]
        final = all(cl[y] == c for x in world for y in range(n) if le[x][y])
        top = [x for x in world if all(y == x or not le[x][y] for y in range(n))]
        yield c, world, final, top


def add_copies(frame):
    """First construction. Returns the new frame and the map to the old points."""
    n, le, cl = frame
    pts = [(x, None) for x in range(n)]
    for c, world, final, top in worlds_of(frame):
        if final and len(top) < len(world):
            pts += [(m, c) for m in top]

    def leq(p, q):
        if p[1] is None and q[1] is None:
            return le[p[0]][q[0]]
        if p[1] is None:
            return le[p[0]][q[0]] and cl[p[0]] != q[1]
        return p == q or q == (p[0], None)

    return (len(pts), [[leq(p, q) for q in pts] for p in pts],
            [(p[1] is None, cl[p[0]]) for p in pts]), [p[0] for p in pts]


def small_worlds(frame, k):
    """Second construction."""
    n, le, cl = frame
    pts = []
    for c, world, final, top in worlds_of(frame):
        if not final:
            pts += [(x, (c, None)) for x in world]
            continue
        rest = [x for x in world if x not in top]
        for size in range(min(k, len(rest)) + 1):
            for s in itertools.combinations(rest, size):
                pts += [(x, (c, s)) for x in top + list(s)]
    return (len(pts), [[le[p[0]][q[0]] for q in pts] for p in pts],
            [p[1] for p in pts]), [p[0] for p in pts]


# ---------------------------------------------------------------- truth

class Model:
    """Sets of points are lists of truth values."""

    def __init__(self, frame):
        n, le, cl = frame
        self.n = n
        self.up = [[j for j in range(n) if le[i][j]] for i in range(n)]
        self.eq = [[j for j in range(n) if cl[i] == cl[j]] for i in range(n)]

    def box(self, a): return [all(a[j] for j in s) for s in self.up]
    def dia(self, a): return [any(a[j] for j in s) for s in self.up]
    def all(self, a): return [all(a[j] for j in s) for s in self.eq]
    def ex(self, a): return [any(a[j] for j in s) for s in self.eq]


def neg(a): return [not x for x in a]
def con(*l): return [all(t) for t in zip(*l)]
def imp(a, b): return [(not x) or y for x, y in zip(a, b)]


def random_formula(depth):
    if depth == 0 or rnd.random() < .15:
        return rnd.choice([('p', 0), ('p', 1), ('p', 2), ('bot',)])
    c = rnd.choice(['and', 'or', 'imp', 'imp', 'all', 'ex'])
    if c in ('all', 'ex'):
        return c, random_formula(depth - 1)
    return c, random_formula(depth - 1), random_formula(depth - 1)


def T(m, f, v):
    """The truth values of the translation of an intuitionistic formula."""
    if f[0] == 'p':
        return m.box(v[f[1]])
    if f[0] == 'bot':
        return [False] * m.n
    a = T(m, f[1], v)
    if f[0] == 'all':
        return m.box(m.all(a))
    if f[0] == 'ex':
        return m.ex(a)
    b = T(m, f[2], v)
    if f[0] == 'and':
        return con(a, b)
    if f[0] == 'or':
        return [x or y for x, y in zip(a, b)]
    return m.box(imp(a, b))


def random_set(n):
    q = rnd.choice([.3, .5, .7])
    return [rnd.random() < q for _ in range(n)]


def same_values(frame, new, orig):
    v = [random_set(frame[0]) for _ in range(3)]
    f = random_formula(4)
    a = T(Model(frame), f, v)
    b = T(Model(new), f, [[x[o] for o in orig] for x in v])
    return all(b[i] == a[o] for i, o in enumerate(orig))


# ---------------------------------------------------------------- Theorem 8

G = (4, [[i <= j for j in range(4)] for i in range(4)], [0, 1, 1, 1])


def maps_onto_G(frame):
    """Is G a p-morphic image of a generated subframe?"""
    n, le, cl = frame
    for start in range(n):
        gen, todo = {start}, [start]
        while todo:
            a = todo.pop()
            for b in range(n):
                if b not in gen and (le[a][b] or cl[a] == cl[b]):
                    gen.add(b)
                    todo.append(b)
        order = sorted(gen, key=lambda a: sum(le[a]))   # from above
        g = {}

        def extend(i):
            if i == len(order):
                return set(g.values()) == {0, 1, 2, 3} and all(
                    {g[b] for b in gen if cl[b] == cl[a]} == {t for t in range(4) if G[2][t] == G[2][g[a]]}
                    for a in gen)
            a = order[i]
            above = {g[b] for b in gen if b != a and le[a][b]}
            for t in range(4):
                if above | {t} == set(range(t, 4)) and all(G[2][g[b]] == G[2][t] for b in g if cl[b] == cl[a]):
                    g[a] = t
                    if extend(i + 1):
                        return True
                    del g[a]
            return False

        if extend(0):
            return True
    return False


def test_theorem8(rounds):
    assert maps_onto_G(G)
    before = 0
    for frame in [G] + [random_frame() for _ in range(rounds)]:
        new, orig = add_copies(frame)
        n, le, cl = new
        assert is_frame(*new)
        assert all(i == j or not (le[i][j] and le[j][i]) for i in range(n) for j in range(n))
        assert same_values(frame, new, orig)
        before += maps_onto_G(frame)
        assert not maps_onto_G(new)
    print(f"Theorem 8: {rounds + 1} frames. G is an image of {before} of them, but of no new frame.")


# ---------------------------------------------------------------- Theorem 9

def test_theorem9(rounds):
    count = {'k>=n': 0, 'k<n': 0}
    other = {'k>=n': 0, 'k<n': 0}
    done = 0
    while done < rounds:
        frame = random_frame()
        k = rnd.randint(1, 3)
        new, orig = small_worlds(frame, k)
        if new[0] > 80:
            continue
        done += 1
        assert is_frame(*new)
        assert same_values(frame, new, orig)
        m = Model(new)
        for _ in range(4):
            # The letters p_0, ..., p_n are chosen in such a way that chi_n is often true.
            n = rnd.randint(1, k + 2)
            size, le, _ = frame
            h = [rnd.randrange(n + 1) for _ in range(size)]
            level = [max(h[y] for y in range(size) if le[y][x]) for x in range(size)]
            for x in range(size):
                if sum(le[x]) == 1:
                    level[x] = n
            p = [m.box([level[o] >= i for o in orig]) for i in range(n + 1)]
            chi = m.box(m.all(m.box(neg(m.box(neg(p[n]))))))
            occur = [True] * m.n
            for i in range(n):
                chi = con(chi, m.box(m.all(m.box(imp(p[i + 1], p[i])))),
                          m.box(neg(m.box(m.all(m.box(imp(p[i], p[i + 1])))))))
                occur = con(occur, m.ex(con(p[i], neg(p[i + 1]))))
            if not any(chi):
                continue
            case = 'k>=n' if k >= n else 'k<n'
            often = m.box(m.dia(occur))
            count[case] += 1
            assert all(imp(chi, often if k >= n else neg(often)))
            other[case] += not all(imp(chi, neg(often) if k >= n else often))
    assert min(count.values()) > 0 and other == count
    print(f"Theorem 9: {rounds} frames, and models in which chi_n is true: "
          f"{count['k>=n']} with k >= n, {count['k<n']} with k < n. Lemma 8.4 holds in all of them.")


test_theorem8(6000)
test_theorem9(8000)

"""Theta and Theta_1 in random finite Kripke bundles.

Theorem 4 of the paper says that both formulas are valid in every Kripke bundle whose base is
Noetherian. The base of a finite bundle is Noetherian if and only if it is a partial order.
The program evaluates the formulas in random bundles of this kind and finds no refutation.

As a control it also uses bases that are not partial orders. There both formulas can fail, so
the program is able to find refutations. A second control uses formulas whose behaviour is
known: Casari's formula holds in all Kripke frames with a Noetherian base, but not in all
Kripke bundles with such a base.

Run with: python3 finite_bundles.py   (Python 3, no packages needed, about a minute)
"""
import itertools
import random

Bot = ('bot',)
def At(p, x): return ('at', p, x)
def Imp(a, b): return ('imp', a, b)
def And(a, b): return ('and', a, b)
def Or(a, b): return ('or', a, b)
def All(x, a): return ('all', x, a)
def Neg(a): return Imp(a, Bot)

def free(a, memo={}):
    if a not in memo:
        t = a[0]
        memo[a] = (frozenset() if t == 'bot' else frozenset(a[2]) if t == 'at'
                   else free(a[2]) - {a[1]} if t == 'all' else free(a[1]) | free(a[2]))
    return memo[a]

P = lambda v: At('P', v)
Q = lambda v: At('Q', v)
NN = lambda a: Neg(Neg(a))
THETA = Neg(And(Neg(All('x', Imp(P('x'), Q('x')))),
                Neg(All('y', Imp(All('x', Imp(P('x'), Or(Q('x'), P('y')))), P('y'))))))
GAMMA = All('x', Imp(NN(P('x')), P('x')))
THETA1 = Imp(Imp(All('y', Imp(All('x', Imp(NN(P('x')), Or(P('x'), NN(P('y'))))),
                              Or(NN(P('y')), GAMMA))), GAMMA), GAMMA)
ALLP = All('y', P('y'))
CASARI = Imp(All('x', Imp(Imp(P('x'), ALLP), ALLP)), ALLP)

class Bundle:
    """Worlds 0..n-1. Individuals are pairs (world, number). `up[w]` lists the worlds above w,
    and `inh[a][v]` lists the inheritors of the individual a in the world v."""

    def __init__(self, up, dom, inh, val):
        self.up, self.dom, self.inh, self.val, self.memo = up, dom, inh, val, {}

    def follow(self, env, v):
        """All ways to replace the values of env by inheritors in v. Equal values stay equal."""
        values = sorted(set(d for _, d in env))
        for choice in itertools.product(*(self.inh[a][v] for a in values)):
            m = dict(zip(values, choice))
            yield {x: m[d] for x, d in env}

    def forces(self, w, env, f):
        env = tuple(sorted((x, d) for x, d in env.items() if x in free(f)))
        key = (w, env, f)
        if key not in self.memo:
            self.memo[key] = self.compute(w, env, f)
        return self.memo[key]

    def compute(self, w, env, f):
        t, e = f[0], dict(env)
        if t == 'bot': return False
        if t == 'at': return e[f[2]] in self.val[f[1]]
        if t == 'and': return self.forces(w, e, f[1]) and self.forces(w, e, f[2])
        if t == 'or': return self.forces(w, e, f[1]) or self.forces(w, e, f[2])
        if t == 'imp':
            return all(not self.forces(v, h, f[1]) or self.forces(v, h, f[2])
                       for v in self.up[w] for h in self.follow(env, v))
        return all(self.forces(v, {**h, f[1]: d}, f[2])
                   for v in self.up[w] for h in self.follow(env, v) for d in self.dom[v])

    def valid(self, f):
        return all(self.forces(w, {}, f) for w in range(len(self.up)))

def random_bundle(rng, partial_order, frame=False):
    """A random bundle. With frame=True every individual is its only inheritor."""
    n = rng.randint(1, 4)
    le = [[i == j or ((i < j or not partial_order) and rng.random() < .5) for j in range(n)]
          for i in range(n)]
    for k, i, j in itertools.product(range(n), repeat=3):
        le[i][j] = le[i][j] or (le[i][k] and le[k][j])
    up = [[v for v in range(n) if le[w][v]] for w in range(n)]
    if frame:
        # numbers are names of individuals, and domains grow
        base = [set(k for k in range(3) if rng.random() < .5) for _ in range(n)]
        names = [set([0]).union(*(base[u] for u in range(n) if le[u][w])) for w in range(n)]
        dom = [[(w, k) for k in sorted(names[w])] for w in range(n)]
        rho = set(((w, k), (v, k)) for w in range(n) for v in up[w] for k in names[w])
    else:
        dom = [[(w, k) for k in range(rng.randint(1, 3))] for w in range(n)]
        rho = set((a, a) for d in dom for a in d)
        for w in range(n):
            for v in up[w]:
                for a in dom[w]:
                    if v != w: rho.add((a, rng.choice(dom[v])))
                    rho.update((a, b) for b in dom[v] if rng.random() < .15)
        while True:
            new = set((a, d) for a, b in rho for c, d in rho if b == c) - rho
            if not new: break
            rho |= new
    inh = {a: {v: [b for b in dom[v] if (a, b) in rho] for v in up[a[0]]} for d in dom for a in d}
    val = {}
    for letter, density in (('P', .3), ('Q', .15)):
        start = [a for d in dom for a in d if rng.random() < density]
        val[letter] = set(b for a, b in rho if a in start)
    return Bundle(up, dom, inh, val)

def count(rng, total, formula, **kind):
    return sum(not random_bundle(rng, **kind).valid(formula) for _ in range(total))

def refuting_bundle():
    """Two worlds that see each other, and individuals a, c in the world 0 and b, d in the
    world 1. Only a has P but not Q, and only d does not have P. So `some x has P but not Q`
    is true in the world 0 and false in the world 1. This bundle refutes Theta."""
    a, c, b, d = (0, 0), (0, 1), (1, 0), (1, 1)
    inh = {a: {0: [a, c], 1: [b]}, c: {0: [c], 1: [b]}, b: {0: [c], 1: [b]}, d: {0: [c], 1: [b, d]}}
    return Bundle([[0, 1], [0, 1]], [[a, c], [b, d]], inh, {'P': {a, b, c}, 'Q': {b, c}})

if __name__ == '__main__':
    rng, N = random.Random(1), 20000
    print('refuted / tested')
    for name, f in (('Theta', THETA), ('Theta_1', THETA1)):
        bad = count(rng, N, f, partial_order=True)
        print('%-8s Noetherian base     %5d / %d' % (name, bad, N))
        assert bad == 0
        bad = count(rng, N, f, partial_order=False)
        print('%-8s arbitrary base      %5d / %d   (control)' % (name, bad, N))
    bad = count(rng, N, CASARI, partial_order=True, frame=True)
    print('Casari   Noetherian frames   %5d / %d   (control, must be 0)' % (bad, N))
    assert bad == 0
    bad = count(rng, N, CASARI, partial_order=True)
    print('Casari   Noetherian base     %5d / %d   (control, must not be 0)' % (bad, N))
    assert bad > 0
    assert not refuting_bundle().valid(THETA)
    print('a bundle with two worlds that see each other refutes Theta')

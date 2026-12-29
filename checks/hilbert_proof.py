"""Explicit proofs of T(Theta) and T(Theta_1) in the Hilbert calculus for QGrz.

The program has two parts. `is_axiom` and `check` are a small verifier: a proof is a list of
lines, and every line has to be an instance of an axiom scheme or follow from earlier lines
by modus ponens, generalization or necessitation. The rest only builds proofs and need not
be trusted. Variables are named, and substitution refuses to capture a variable.

Run with: python3 hilbert_proof.py           (Python 3, no packages needed)
          python3 hilbert_proof.py --print   (also prints the proofs, about 1000 lines each)
"""
import random
import sys

sys.setrecursionlimit(100000)

# ---------------------------------------------------------------------------- formulas

Bot = ('bot',)
def At(p, *xs): return ('at', p, xs)
def Imp(a, b): return ('imp', a, b)
def And(a, b): return ('and', a, b)
def Or(a, b): return ('or', a, b)
def All(x, a): return ('all', x, a)
def Ex(x, a): return ('ex', x, a)
def Box(a): return ('box', a)
def Neg(a): return Imp(a, Bot)

def free(a, memo={}):
    """The set of free variables."""
    if a not in memo:
        t = a[0]
        if t == 'bot': r = frozenset()
        elif t == 'at': r = frozenset(a[2])
        elif t in ('all', 'ex'): r = free(a[2]) - {a[1]}
        else: r = frozenset().union(*map(free, a[1:]))
        memo[a] = r
    return memo[a]

def sub(a, x, y):
    """a[y/x]; raises ValueError if y would be captured."""
    t = a[0]
    if x not in free(a): return a
    if t == 'at': return ('at', a[1], tuple(y if z == x else z for z in a[2]))
    if t in ('all', 'ex'):
        if a[1] == y: raise ValueError('capture')
        return (t, a[1], sub(a[2], x, y))
    return (t,) + tuple(sub(b, x, y) for b in a[1:])

# ---------------------------------------------------------------------------- verifier

VARIABLES = ['x', 'y']

def substitution_instance(inst, x, a):
    for y in VARIABLES:
        try:
            if sub(a, x, y) == inst: return True
        except ValueError:
            pass
    return False

def is_axiom(f):
    """The name of an axiom scheme of QGrz of which f is an instance, or None."""
    if f[0] != 'imp': return None
    a, b = f[1], f[2]
    imp = lambda c: c[0] == 'imp'
    # classical propositional logic
    if imp(b) and b[2] == a: return 'K'
    if imp(a) and imp(a[2]) and b == Imp(Imp(a[1], a[2][1]), Imp(a[1], a[2][2])): return 'S'
    if imp(b) and b[2] == And(a, b[1]): return 'and-intro'
    if a[0] == 'and' and b == a[1]: return 'and-left'
    if a[0] == 'and' and b == a[2]: return 'and-right'
    if b[0] == 'or' and b[1] == a: return 'or-left'
    if b[0] == 'or' and b[2] == a: return 'or-right'
    if imp(a) and imp(b) and imp(b[1]) and b[1][2] == a[2] \
            and b[2] == Imp(Or(a[1], b[1][1]), a[2]): return 'or-elim'
    if a == Neg(Neg(b)): return 'double negation'
    # quantifiers
    if a[0] == 'all' and substitution_instance(b, a[1], a[2]): return 'all-elim'
    if a[0] == 'all' and imp(a[2]) and a[1] not in free(a[2][1]) \
            and b == Imp(a[2][1], All(a[1], a[2][2])): return 'all-distribute'
    if b[0] == 'ex' and substitution_instance(a, b[1], b[2]): return 'ex-intro'
    if a[0] == 'all' and imp(a[2]) and a[1] not in free(a[2][2]) \
            and b == Imp(Ex(a[1], a[2][1]), a[2][2]): return 'ex-distribute'
    # S4 and Grzegorczyk's axiom
    if a[0] == 'box' and imp(a[1]) and b == Imp(Box(a[1][1]), Box(a[1][2])): return 'box-K'
    if a[0] == 'box' and b == a[1]: return 'box-T'
    if a[0] == 'box' and b == Box(a): return 'box-4'
    if a == Box(Imp(Box(Imp(b, Box(b))), b)): return 'Grz'
    return None

def check(lines, goal):
    """Verify a proof of `goal`. Returns how often each axiom scheme is used."""
    seen, used = [], {}
    for i, (f, why) in enumerate(lines):
        if why[0] == 'axiom':
            name = is_axiom(f)
            assert name, 'line %d is not an axiom' % i
            used[name] = used.get(name, 0) + 1
        elif why[0] == 'mp':
            j, k = why[1:]
            assert 0 <= j < i and 0 <= k < i and seen[j] == Imp(seen[k], f), 'line %d: mp' % i
        elif why[0] == 'gen':
            assert 0 <= why[1] < i and f[0] == 'all' and f[2] == seen[why[1]], 'line %d: gen' % i
        elif why[0] == 'nec':
            assert 0 <= why[1] < i and f == Box(seen[why[1]]), 'line %d: nec' % i
        else:
            raise AssertionError('unknown rule')
        seen.append(f)
    assert seen[-1] == goal, 'wrong conclusion'
    return used

# ---------------------------------------------------------------------------- proof builder

LINES, INDEX = [], {}

def reset():
    LINES.clear(); INDEX.clear()

def add(f, why):
    if f not in INDEX:
        INDEX[f] = len(LINES); LINES.append((f, why))
    return f

def ax(f):
    assert is_axiom(f), f
    return add(f, ('axiom',))

def mp_line(ab, a): return add(ab[2], ('mp', INDEX[ab], INDEX[a]))
def gen_line(x, a): return add(All(x, a), ('gen', INDEX[a]))
def nec_line(a): return add(Box(a), ('nec', INDEX[a]))

class D:
    """A derivation from hypotheses: a hypothesis, a theorem, or modus ponens."""
    def __init__(self, kind, f, a=None, b=None):
        self.kind, self.f, self.a, self.b = kind, f, a, b
        self.hyps = {f} if kind == 'hyp' else a.hyps | b.hyps if kind == 'mp' else frozenset()

def hyp(f): return D('hyp', f)
def thm(f): return D('thm', f)
def axiom(f): return thm(ax(f))
def mp(p, q):
    assert p.f[0] == 'imp' and p.f[1] == q.f
    return D('mp', p.f[2], p, q)

def intro(h, d):
    """The deduction theorem: from a derivation of a with hypothesis h to one of h -> a."""
    if h not in d.hyps: return mp(axiom(Imp(d.f, Imp(h, d.f))), d)
    if d.kind == 'hyp':
        k1, k2 = Imp(h, Imp(Imp(h, h), h)), Imp(h, Imp(h, h))
        return mp(mp(axiom(Imp(k1, Imp(k2, Imp(h, h)))), axiom(k1)), axiom(k2))
    p, q = intro(h, d.a), intro(h, d.b)
    s = Imp(Imp(h, Imp(d.b.f, d.f)), Imp(Imp(h, d.b.f), Imp(h, d.f)))
    return mp(mp(axiom(s), p), q)

def close(d):
    """Turn a derivation without hypotheses into lines."""
    assert not d.hyps
    if d.kind == 'mp': return mp_line(close(d.a), close(d.b))
    return d.f

def nec(d):
    """Necessitation. All hypotheses have to be boxed."""
    if d.kind == 'hyp':
        assert d.f[0] == 'box'
        return mp(axiom(Imp(d.f, Box(d.f))), d)
    if not d.hyps: return thm(nec_line(close(d)))
    return mp(mp(axiom(Imp(Box(d.a.f), Imp(Box(d.b.f), Box(d.f)))), nec(d.a)), nec(d.b))

def gen(x, d):
    """Generalization. The variable must not be free in the hypotheses."""
    hs = sorted(d.hyps, key=repr)
    assert all(x not in free(h) for h in hs)
    for h in hs: d = intro(h, d)
    body = d.f
    r = thm(gen_line(x, close(d)))
    for h in reversed(hs):
        body = body[2]
        r = mp(mp(axiom(Imp(All(x, Imp(h, body)), Imp(h, All(x, body)))), r), hyp(h))
    return r

def unbox(d): return mp(axiom(Imp(d.f, d.f[1])), d)
def inst(d, y): return mp(axiom(Imp(d.f, sub(d.f[2], d.f[1], y))), d)
def exfalso(f, d): return mp(axiom(Imp(Neg(Neg(f)), f)), intro(Neg(f), d))
def by_contradiction(f, d): return mp(axiom(Imp(Neg(Neg(f)), f)), intro(Neg(f), d))
def conj(p, q): return mp(mp(axiom(Imp(p.f, Imp(q.f, And(p.f, q.f)))), p), q)
def left(d): return mp(axiom(Imp(d.f, d.f[1])), d)
def right(d): return mp(axiom(Imp(d.f, d.f[2])), d)
def inl(d, b): return mp(axiom(Imp(d.f, Or(d.f, b))), d)
def inr(a, d): return mp(axiom(Imp(d.f, Or(a, d.f))), d)
def cases(d, l, r):
    """From a or b, a derivation l of c from a, and a derivation r of c from b."""
    (_, a, b), c = d.f, l.f
    p, q = intro(a, l), intro(b, r)
    return mp(mp(mp(axiom(Imp(p.f, Imp(q.f, Imp(d.f, c)))), p), q), d)
def ex_intro(d, x, y, body): return mp(axiom(Imp(sub(body, x, y), Ex(x, body))), d)
def ex_elim(d, e):
    """From ex x a and a derivation e of c from a."""
    _, x, a = d.f
    r = gen(x, intro(a, e))
    return mp(mp(axiom(Imp(r.f, Imp(d.f, e.f))), r), d)
def box_all(x, a, d):
    """From a derivation of b with hypothesis a to box all x box (a -> b)."""
    return nec(gen(x, nec(intro(a, d))))

def switching(g, A, always, never):
    """The switching lemma. `always` derives g from box(g or A) and boxed hypotheses, and
    `never` derives g from box(g or not A) and boxed hypotheses."""
    B = Or(g, A)
    loop = Box(Imp(B, Box(B)))
    # in the context `loop`, the formula A gives g
    a_g = mp(intro(Box(B), always), mp(unbox(hyp(loop)), inr(g, hyp(A))))
    goal = Or(g, Neg(A))
    not_a = intro(A, mp(hyp(Neg(goal)), inl(a_g, Neg(A))))
    either = by_contradiction(goal, mp(hyp(Neg(goal)), inr(g, not_a)))
    b = inl(mp(intro(Box(goal), never), nec(either)), A)
    step = nec(intro(loop, b))
    b = mp(axiom(Imp(step.f, B)), step)          # Grzegorczyk's axiom for B
    return mp(intro(Box(B), always), nec(b))

# ---------------------------------------------------------------------------- translation

def T(a):
    """The Goedel translation."""
    t = a[0]
    if t == 'at': return Box(a)
    if t == 'bot': return a
    if t in ('and', 'or'): return (t, T(a[1]), T(a[2]))
    if t == 'imp': return Box(Imp(T(a[1]), T(a[2])))
    if t == 'all': return Box(All(a[1], T(a[2])))
    if t == 'ex': return Ex(a[1], T(a[2]))

P = lambda v: At('P', v)
Q = lambda v: At('Q', v)
NN = lambda a: Neg(Neg(a))

# ---------------------------------------------------------------------------- the two proofs

PHI1 = All('x', Imp(P('x'), Q('x')))
PHI2 = All('y', Imp(All('x', Imp(P('x'), Or(Q('x'), P('y')))), P('y')))
THETA = Neg(And(Neg(PHI1), Neg(PHI2)))

GAMMA = All('x', Imp(NN(P('x')), P('x')))
PHI = All('y', Imp(All('x', Imp(NN(P('x')), Or(P('x'), NN(P('y'))))), Or(NN(P('y')), GAMMA)))
THETA1 = Imp(Imp(PHI, GAMMA), GAMMA)

def prove_theta():
    p, q = (lambda v: T(P(v))), (lambda v: T(Q(v)))
    h1, h2 = T(Neg(PHI1)), T(Neg(PHI2))
    body = And(p('x'), Neg(q('x')))
    A, g = Ex('x', body), Bot
    # box(bot or not A) contradicts h1
    a = ex_intro(conj(hyp(p('x')), hyp(Neg(q('x')))), 'x', 'x', body)
    d = cases(unbox(hyp(Box(Or(g, Neg(A))))), hyp(Bot), mp(hyp(Neg(A)), a))
    d = box_all('x', p('x'), by_contradiction(q('x'), d))
    assert d.f == T(PHI1)
    never = mp(unbox(hyp(h1)), d)
    # box(bot or A) contradicts h2
    Dy = T(PHI2[2][1])
    d = mp(unbox(inst(unbox(hyp(Dy)), 'x')), left(hyp(body)))
    d = cases(d, mp(right(hyp(body)), hyp(q('x'))), mp(hyp(Neg(p('y'))), hyp(p('y'))))
    d = cases(unbox(hyp(Box(Or(g, A)))), hyp(Bot), ex_elim(hyp(A), d))
    d = box_all('y', Dy, by_contradiction(p('y'), d))
    assert d.f == T(PHI2)
    always = mp(unbox(hyp(h2)), d)
    d = switching(g, A, always, never)
    both = hyp(And(h1, h2))
    d = mp(mp(intro(h1, intro(h2, d)), left(both)), right(both))
    nec_line(close(intro(And(h1, h2), d)))
    return T(THETA), Or(g, A)

def prove_theta1():
    p, m = (lambda v: T(P(v))), (lambda v: T(NN(P(v))))
    g, F = T(GAMMA), T(PHI)
    h = Box(Imp(F, g))
    body = And(m('x'), Neg(p('x')))
    A = Ex('x', body)
    # box(g or not A) gives g
    a = ex_intro(conj(hyp(m('x')), hyp(Neg(p('x')))), 'x', 'x', body)
    c1 = mp(unbox(inst(unbox(hyp(g)), 'x')), hyp(m('x')))
    c2 = by_contradiction(p('x'), mp(hyp(Neg(A)), a))
    d = box_all('x', m('x'), cases(unbox(hyp(Box(Or(g, Neg(A))))), c1, c2))
    assert d.f == g
    never = d
    # box(g or A) and h give g
    D1 = T(PHI[2][1])
    d = mp(unbox(inst(unbox(hyp(D1)), 'x')), left(hyp(body)))
    d = cases(d, exfalso(m('y'), mp(right(hyp(body)), hyp(p('x')))), hyp(m('y')))
    d = cases(unbox(hyp(Box(Or(g, A)))), inr(m('y'), hyp(g)), inl(ex_elim(hyp(A), d), g))
    d = box_all('y', D1, d)
    assert d.f == F
    always = mp(unbox(hyp(h)), d)
    d = switching(g, A, always, never)
    nec_line(close(intro(h, d)))
    return T(THETA1), Or(g, A)

def show(f):
    t = f[0]
    if t == 'bot': return '⊥'
    if t == 'at': return f[1] + ''.join(f[2])
    if t == 'box': return '□' + show(f[1])
    if t in ('all', 'ex'): return {'all': '∀', 'ex': '∃'}[t] + f[1] + show(f[2])
    if t == 'imp' and f[2] == Bot: return '¬' + show(f[1])
    return '(' + show(f[1]) + {'and': ' ∧ ', 'or': ' ∨ ', 'imp': ' → '}[t] + show(f[2]) + ')'

def corrupt(lines, rng):
    """Damage one line."""
    lines = list(lines)
    i = rng.randrange(len(lines))
    f, why = lines[i]
    if why[0] == 'axiom': lines[i] = (Imp(f[2], f[1]), why)
    elif why[0] == 'mp': lines[i] = (f, ('mp', why[2], why[1]))
    else: lines[i] = (f, (why[0], why[1] - 1))
    return lines

if __name__ == '__main__':
    for name, prove in (('Theta', prove_theta), ('Theta_1', prove_theta1)):
        reset()
        goal, B = prove()
        used = check(LINES, goal)
        print('T(%s): proof with %d lines verified' % (name, len(LINES)))
        print('   axioms used:', ', '.join('%s %d' % kv for kv in sorted(used.items())))
        grz = [f for f, why in LINES if why[0] == 'axiom' and is_axiom(f) == 'Grz']
        assert [f[2] for f in grz] == [B] and not free(B)
        print("   Grzegorczyk's axiom is used for one formula only, the sentence g or A")
        rng, rejected = random.Random(0), 0
        for _ in range(50):
            try:
                check(corrupt(LINES, rng), goal)
            except AssertionError:
                rejected += 1
        assert rejected == 50
        print('   control: %d of 50 damaged copies were rejected' % rejected)
        if '--print' in sys.argv:
            for i, (f, why) in enumerate(LINES):
                reason = is_axiom(f) if why[0] == 'axiom' else ' '.join(map(str, why))
                print('%5d  %s   [%s]' % (i, show(f), reason))

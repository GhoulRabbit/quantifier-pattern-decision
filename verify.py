"""Deciding reducibility of quantifier patterns with realizability.

Run python -I verify.py IFE II or python -I verify.py for the finite tests.
E = exists, A = forall, F = cofinitely many, I = infinitely many.
The empty word means a single bit.  Standard library, Python 3.10+.
Integer outputs 0/1/2 mean impossible, possible, arbitrarily many copies.
The last assertion concerns all finite powers with uniform constructions.
The tests check finite calculations, not the proofs about infinite witnesses.
"""
import sys
from functools import lru_cache
from itertools import product
from collections import Counter

LETTERS = 'EAFI'
C, G, U, V, H = 'A', 'I', 'F', 'FE', 'IFE'
RULES = [('EE','E'),('AA','A'),('EF','EA'),('AI','AE')]
def dual(x):
    return x.translate(str.maketrans(LETTERS,'AEIF'))

def contract(x):
    while True:
        old=x
        for r,s in RULES: x=x.replace(r,s)
        if old==x: return x

def normal(x):
    if any(c not in LETTERS for c in x): raise ValueError("Use E, A, F and I.")
    x=contract(x)
    while x.endswith(('AE','IE','IF')):
        x=contract(x[:-2]+('IA' if x.endswith('IF') else 'I'))
    return x

def level(x):
    out=[]
    for e in x.replace('F','EA').replace('I','AE'):
        if not out or out[-1]!=e: out.append(e)
    return ''.join(out)

def dominates(y,x):
    p,q=level(x),level(y)
    return len(p)<len(q) or p==q

def shape(x,small=False):
    x=contract(x)
    return x if small or not x.endswith('A') else x[:-1]

@lru_cache(None)
def cap(x,y,small=False):
    """Table in the paper, for reduced shapes. small=True: finite labels."""
    if not x: return 2
    if not y: return 0
    a,p=x[0],x[1:]
    b,q=y[0],y[1:]
    def sub(z):
        return cap(shape(z,small),q,small)
    if small and x=='A':
        return sub(x) if b=='E' else 2
    if b in 'AF':
        if a=='A' or a==b=='F': u=p
        elif a=='I': u='E'+p
        else: u=x
        return 2*int(sub(u)>0)
    if a=='E': return sub(p)
    if a=='F': return 2*int(sub('A'+p)>0)
    if b=='E': return sub(x)
    if a=='A': return 2*int(sub(p)==2)
    if sub('E'+p)==2: return 2
    return int(sub(p)>0)

@lru_cache(None)
def admitsH(y):
    g=cut(y,G)
    if g is None or cap('I',g)==0: return False
    if cap('I',g)==2: return True
    z=y[1:] if y.startswith('E') else y
    assert z.startswith('I')
    return dominates(z[1:],V)

@lru_cache(None)
def cut(y,t):
    for j in range(len(y)-1,-1,-1):
        if (admitsH(y[j:]) if t==H else dominates(y[j:],t)):
            if t in (U,V):
                assert y[j] in 'EFI'
                return y[:j]+('I' if y[j]=='I' else 'E')
            return shape(y[:j])
    return None

def via_cuts(x,y):
    x,y=normal(x),normal(y)
    if not dominates(y,x): return 0
    if x in ('','E'): return 2
    t=next(t for t in (H,V,U,C,G) if x.endswith(t))
    p=x[:-len(t)]
    q=cut(y,t)
    if q is None: return 0
    if t==H:
        return min(cap(shape(p),q),cap(shape(p+'I'),cut(y,G)))
    small=t in (U,V)
    return cap(shape(p,small),q,small)


# Direct algorithm. Determine the operation and the child states before
# evaluating them. The main comparison uses an explicit stack.
BASE = ('','E',C,G,U,V)
def step(x,y):
    if not dominates(y,x): return 'zero',()
    if x in BASE: return 'two',()
    if y in BASE: return 'zero',()
    a,p=x[0],x[1:]
    b,q=y[0],y[1:]
    if b=='I' and x in ('AF','AFE'):
        return 'L',((C if x=='AF' else G,q),)
    token={
      'A': ('Lp','Lp','sx','Mp'),
      'F': ('Lx','Lp','LAp','LAp'),
      'E': ('Lx','Lx','sp','sp'),
      'I': ('LEp','LEp','sx','J')
    }[a]['AFEI'.index(b)]
    if token=='J': return 'J',((normal('E'+p),q),(p,q))
    w=token[1:]
    v=x if w=='x' else normal(w[:-1]+p)
    return token[0],((v,q),)

def score(left,right,memo=None):
    pair=(normal(left),normal(right))
    if memo is None: memo={}
    todo=[pair]
    while todo:
        k=todo[-1]
        if k in memo:
            todo.pop()
            continue
        op,args=step(*k)
        if any(j not in memo for j in args):
            todo.extend(j for j in args if j not in memo)
            continue
        v=[memo[j] for j in args]
        if op=='zero': t=0
        elif op=='two': t=2
        elif op=='L': t=2*int(v[0]>0)
        elif op=='M': t=2*int(v[0]==2)
        elif op=='s': t=v[0]
        else:
            assert op=='J'
            t=2 if v[0]==2 else int(v[1]>0)
        memo[k]=t
        todo.pop()
    return memo[pair]

def representative(x):
    x=normal(x)
    while True:
        for j in range(len(x)-2,-1,-1):
            if x[j:j+2]=='IE':
                p=x[j+1:]
                if score(p,p)==2:
                    x=normal(x[:j]+'A'+p)
                    break
        else: return x

def irreducibles(maxlevel):
    todo=['']
    out=[]
    while todo:
        w=todo.pop()
        out.append(w)
        for a in LETTERS:
            s=w+a
            if len(level(s))<=maxlevel and contract(s)==s:
                todo.append(s)
    return sorted(out)

def closure(nodes, edges):
    rel=set(edges)|{(v,v) for v in nodes}
    for k in nodes:
        for i in nodes:
            if (i,k) in rel:
                rel.update((i,j) for j in nodes if (k,j) in rel)
    return rel

def joint_edges(ir):
    # Prefixes OK on the special final-letter conversion.
    edges=set()
    for u in ir:
        if u.endswith('E'): edges.add((u,u[:-1]+'F'))
        if u.endswith('A'): edges.add((u,u[:-1]+'I'))
        for i in range(len(u)+1):
            for a in LETTERS:
                edges.add((u,u[:i]+a+u[i:]))
            if i<len(u):
                target={'E':'I','A':'F','I':'AE','F':'EA'}[u[i]]
                edges.add((u,u[:i]+target+u[i+1:]))
    return closure(ir,{(u,contract(v)) for u,v in edges if len(level(v))<=4})

def test_joint(ir):
    graph=joint_edges(ir)
    both={(s,t) for s,t in product(ir,repeat=2) if score(s,t)
          and score(dual(s),dual(t))}
    assert graph==both and len(graph)==877
    levels=['','E','A','EA','AE','EAE','AEA','EAEA','AEAE']
    for v in levels:
        xs=[w for w in ir if level(w)==v]
        p=sum((x,y) in graph for x in xs for y in ir)
        q=sum((x,y) in graph for x in xs for y in xs)
        print(v or '-',len(xs),q,p)
    print('Joint tests:',len(ir)**2,'reachable:',len(graph))

def temporal_check():
    # A finite input lists first-light times. None encodes a hole.
    # All positions outside the listed cells are already lit.
    n=3
    def lower(row):
        return max([i+1 for i,t in enumerate(row) if t is None] or [0])
    hits=0
    options=(None,0,2,4)
    for raw in product(options,repeat=2*n):
        table=[raw[2*i:2*i+2] for i in range(n)]
        truth=[lower(row) for row in table]
        for g in product(*(range(t,n+1) for t in truth)):
            for length in range(1,n+1):
                M=max([length]+list(g[:length]))
                T=max(g[:M])
                b=[]
                for i in range(length):
                    dark=[t+1 for t,s in enumerate(table[i]) if t<g[i]
                          and (s is None or s>T)]
                    b.append(max(dark or [0]))
                B=max([length]+b)
                assert B<=M
                for i,c in enumerate(b):
                    assert truth[i]<=c<=g[i]
                    if c>truth[i]:
                        s=table[i][c-1]
                        assert s is not None and s>T and max(truth[:B])<=s
                hits+=1
    return hits

def check_counts(n):
    S=[1,1,3]
    P=[1,1,1]
    D=[1,1,3]
    for j in range(3,n+1):
        S.append(2*P[j-1]+S[j-2])
        P.append(2*S[j-1]+P[j-2]-S[j-3]-int(j==3))
        D.append(2*D[j-1]+D[j-2])
    words=irreducibles(n)
    print("level, Sigma, Pi, joint per side")
    for i in range(1,n+1):
        for sign,expected in [('E',S[i]),('A',P[i])]:
            part=[x for x in words if len(level(x))==i and level(x)[0]==sign]
            pairs={(representative(x),representative(dual(x))) for x in part}
            assert len(part)==len(pairs)==D[i]
            assert len({p[0] for p in pairs})==expected
        print(i,S[i],P[i],D[i])

def blocks(k,m,j):
    # Source number j is zero based.  Predetermined one/two-level blocks.
    if m==2*k:
        singles=set()
    elif m==2*k-1 and j<k:
        singles={2*j}
    elif m==2*k-2 and j<k-1:
        singles={2*j,2*j+1}
    else: raise ValueError((k,m,j))
    out=[]
    i=0
    while i<m:
        if i in singles: out.append([i])
        else: out.append([i,i+1])
        i+=len(out[-1])
    return out

def check_towers():
    seen=0
    for k in range(1,65):
        for m,n in ((2*k-2,k-1),(2*k-1,k),(2*k,2*k+3)):
            if not n: continue
            schedules=[blocks(k,m,j) for j in range(n)]
            for b in schedules:
                assert len(b)==k
                assert sum(b,[])==list(range(m))
                assert all(len(t) in (1,2) for t in b)
            cnt=Counter(t[0] for b in schedules for t in b if len(t)==1)
            assert all(i<=1 for i in cnt.values())
            seen+=1
            if k<=16:
                assert score('I'*k+'A','I'*m+'A')==(2 if m==2*k else 1)
    return seen

def order_checks(xs,memo):
    # Every positive chain is positive. If either comparison takes all
    # finite powers, then so does their composite.
    rows=[(sum(1<<j for j,y in enumerate(xs) if score(x,y,memo)),
           sum(1<<j for j,y in enumerate(xs) if score(x,y,memo)==2)) for x in xs]
    for i,(a,b) in enumerate(rows):
        assert ((a>>i)&1)==1
        for j,(c,d) in enumerate(rows):
            if (a>>j)&1:
                assert not (c&~a) and not (d&~b)
            if (b>>j)&1: assert not (c&~b)

def finite_tests():
    if not __debug__: raise SystemExit("Run with assertions enabled.")
    check_counts(9)
    test_joint(irreducibles(4))
    raw=0
    for n in range(9):
        for letters in product(LETTERS,repeat=n):
            x=''.join(letters)
            y=contract(x)
            assert level(x)==level(y)==level(normal(x))
            assert dual(y)==contract(dual(x))
            for a,b in RULES:
                for j in range(n-1):
                    if x[j:j+2]==a:
                        assert contract(x[:j]+b+x[j+2:])==y
            raw+=1
    print("Unrestricted words of length at most eight:",raw)
    xs=sorted({normal(t) for t in irreducibles(7)})
    reps={x:representative(x) for x in xs}
    memo={}
    counts=Counter()
    for x,y in product(xs,repeat=2):
        a=score(x,y,memo)
        assert a==via_cuts(x,y),(x,y,a,via_cuts(x,y))
        assert a==score(reps[x],reps[y],memo)
        assert (reps[x]==reps[y])==bool(a and score(y,x,memo))
        counts[a]+=1
    print("Reduced words through level seven:",len(xs))
    print("Ordered comparisons, direct table vs cuts:",sum(counts.values()),sorted(counts.items()))
    order_checks(xs,memo)
    print("Composition of positive and all-power entries checked.")
    print("List block schedules checked:",check_towers())
    print("Array encodings:",temporal_check())

def main():
    if len(sys.argv)==1: finite_tests()
    elif len(sys.argv)==3:
        x,y=sys.argv[1:]
        print("Positive representatives:",repr(representative(x)),repr(representative(y)))
        print("Forward and reverse scores:",score(x,y),score(y,x))
        print("Di-equivalent:",contract(x)==contract(y))
        print("0 = no, 1 = yes, 2 = yes for all finite powers of the source")
        if max(len(level(x)),len(level(y)))<=4:
            print("Di-reduction forward:",bool(score(x,y) and score(dual(x),dual(y))))
    else: raise SystemExit("Use python -I verify.py [P Q] with letters E A F I.")

if __name__=='__main__': main()

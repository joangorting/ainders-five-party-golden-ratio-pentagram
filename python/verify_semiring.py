"""Finite controls. Operates on unlabelled summands with labelled parties.
All coefficients are integers. No real logarithms or floating-point tests.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path
import re

def need(ok):
    if not ok:
        raise SystemExit('verification failed')

def partitions(s=(0,)):
    if len(s)==5:
        yield s
    else:
        for i in range(max(s)+2):
            yield from partitions(s+(i,))

edges=list(combinations(range(5),2))
def graph(t):
    return tuple(sorted(tuple(sorted(e)) for e in zip(t,t[1:]+t[:1])))
def parity(t):
    return sum(t[i]>t[j] for i,j in edges)%2
def contract(g,p):
    return tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in g if p[i]!=p[j]))

lean=Path(__file__).resolve().parent.parent / 'lean'
src=(lean / 'FiveGoal.lean').read_text(encoding='utf-8')
flags=[tuple(map(int,e.split())) for e in re.findall(r'cycle k q ([0-4](?: [0-4]){4})',src)]
need(len(flags)==12)
S,T=[list(map(graph,cs)) for cs in (flags[:6],flags[6:])]
all_cycles=Counter((parity(t),graph(t)) for t in permutations(range(5)))
need(all_cycles==Counter({(j,g):10 for j,gs in enumerate([S,T]) for g in gs}))
# Cross-check the separate rate and canonical geometry presentations.
rate=(lean / 'PentagramOperationalRate.lean').read_text(encoding='utf-8')
rate_flags=[tuple(map(int,e.split())) for e in re.findall(
    r'\| [0-5] => cycleTensor k q ([0-4](?: [0-4]){4})',rate)]
need(rate_flags==flags)
bridge=(lean / 'PentagramOAIBridge.lean').read_text(encoding='utf-8')
for name,gs in [('evenCycles',S),('oddCycles',T)]:
    table=bridge.split('def '+name+' :',1)[1].split('\n\n',1)[0]
    canonical=[tuple(map(int,e.split(', '))) for e in re.findall(
        r'!\[([0-4](?:, [0-4]){4})\]',table)]
    need(Counter(map(graph,canonical))==Counter(gs))
    need(Counter(e for g in gs for e in g)==Counter({e:3 for e in edges}))
parts=list(partitions())
need(Counter(len(set(p)) for p in parts)=={1:1,2:15,3:25,4:10,5:1})
projections=[p for p in parts if len(set(p))<5]
def projected(gs,p): return Counter(contract(g,p) for g in gs)
need(all(projected(S,p)==projected(T,p) for p in projections))
need(projected(S,tuple(range(5)))!=projected(T,tuple(range(5))))
bad=S[:-1]+[T[0]]
need(any(projected(bad,p)!=projected(T,p) for p in projections))
print('120 permutations, 12 cycles, 51 non-discrete partitions (50 with 2 to 4 blocks, plus one with 1 block). Discrete and switched-flag controls passed.')

points=[(0,0),(4,0),(9,0),(9,12),(0,12)]
def offset(g):
    a,b=-42,0
    for i,j in g:
        r=sum((x-y)**2 for x,y in zip(points[i],points[j]))
        if isqrt(r)**2==r: a+=isqrt(r)
        else:
            need(r==160)
            b+=1
    return (a,b)
X,Y=map(lambda gs: list(map(offset,gs)),[S,T])
need(X==[(0,0),(4,1),(8,0),(18,0),(4,1),(-4,1)])
need(Y==[(10,1),(14,0),(6,0),(2,1),(-8,1),(6,0)])
need(12**2<160<13**2)
for offsets,(a,b) in [(X,(18,0)),(Y,(10,1))]:
    need(offsets.count((a,b))==1)
    need(all(x+13*y<a+12*b for x,y in offsets if (x,y)!=(a,b)))
print('All 12 exact (integer, sqrt(160)) offsets reproduced in source order. Both leading terms are unique.')

p=(0,0,1,1,2)
for gs in [S,T]:
    counts=Counter((sum(0 in e for e in contract(g,p)),sum(2 in e for e in contract(g,p))) for g in gs)
    need(counts=={(2,2):3,(4,2):3})
print('The three-block projection has multiplicities 3 + 3 at (pair cut, singleton cut) = (2,2),(4,2).')

# Formal graph sums on flags. Expand products as edge multisets.
def times(L,R):
    terms=Counter()
    for x,a in L.items():
        for y,b in R.items(): terms[tuple(sorted(x+y))]+=a*b
    return terms
def project(P,p):
    out=Counter()
    for g,c in P.items(): out[contract(g,p)]+=c
    return out
def key(P): return tuple(sorted(P.items()))
mon={(0,0):Counter({():1})}
for n in range(1,5):
    for i in range(n+1):
        j=n-i
        mon[i,j]=times(mon[i-1,j],Counter(S)) if i else times(mon[i,j-1],Counter(T))
need(len(set(key(a) for a in mon.values()))==15)
count=0
for r in projections:
    contracted={ij:project(M,r) for ij,M in mon.items()}
    for n in range(5):
        need(len({key(contracted[i,n-i]) for i in range(n+1)})==1)
        count+=1
small=[ij for ij in mon if sum(ij)<=2]
full,folded,reverse=set(),{},{}
for choice in product(range(3),repeat=len(small)):
    P=Counter()
    degree=[0,0,0]
    for ij,c in zip(small,choice):
        degree[sum(ij)]+=c
        for g,m in mon[ij].items(): P[g]+=m*c
    P=+P
    signature=tuple(degree)
    full.add(key(P))
    kp=key(project(P,p))
    need(folded.setdefault(kp,signature)==signature and reverse.setdefault(signature,kp)==kp)
need(len(full)==729 and len(folded)==105)
print('%d degree/partition checks through degree 4. 729 coefficient arrays through degree 2 gave 729 distinct graph sums and exactly 105 projected graph sums.'%count)

# Slope matrix test in a rational configuration. With five sites, choose three
# fixed hull vertices. Moving the fourth interior label gives independent square
# roots for its incident distances. The square-free parts are compared exactly.
def rad(n):
    r=1
    for k in range(2,isqrt(n)+1):
        while n%(k*k)==0:
            n//=k*k
            r*=k
    return n,r
def slopes(P,anchor):
    ds=[rad(sum((P[i][j]-P[l][j])**2 for j in (0,1))) for i,l in edges]
    hull=[edges.index(h) for h in [(0,1),(1,2),(0,2)]]
    rows=[]
    for i,(r,c) in enumerate(ds):
        row=Counter({r:2*c})
        if anchor in edges[i]:
            for h in hull:
                u,v=ds[h]
                row[u]-=v
        rows.append(row)
    return ds,rows
pts=[(0,0),(17,1),(3,19),(4,5),(10,4)]
def inside(a,b,x):
    return (b[0]-a[0])*(x[1]-a[1])>(b[1]-a[1])*(x[0]-a[0])
need(all(inside(pts[i],pts[(i+1)%3],x) for i in range(3) for x in pts[3:]))
ds,rows=slopes(pts,3)
need(len(set(d for d,_ in ds))==10)
need(all(rows[i][d]==2*c and all(row[d]==0 for j,row in enumerate(rows) if j!=i)
         for i,(d,c) in enumerate(ds) if 3 in edges[i]))
need(all(rows[i]=={d:2*c} for i,(d,c) in enumerate(ds) if 3 not in edges[i]))
hull=[edges.index(h) for h in [(0,1),(1,2),(0,2)]]
_,badrows=slopes(pts,0)
need(all(sum(badrows[i][r] for i in hull)==0 for r,_ in ds))
print('Integer interior-anchor example, ten distinct square-free parts:',ds)
print('Boundary-anchor negative control: the three perimeter slopes sum to zero.')

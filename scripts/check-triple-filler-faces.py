#!/usr/bin/env python3
"""Finite consistency tests of the three-face construction, not Lean proofs."""
from itertools import combinations_with_replacement, permutations, product
faces=[(0,1,2),(1,2,3),(0,1,3)]
vertices=set(range(4))
edges=set(combinations_with_replacement(range(4),2))
triangles=set(combinations_with_replacement(range(4),3))
assert set().union(*map(set,faces))==vertices
assert set().union(*(set(combinations_with_replacement(f,2)) for f in faces))==edges
covered=set().union(*(set(combinations_with_replacement(f,3)) for f in faces))
assert triangles-covered=={(0,2,3)}
for i,j,common in [(0,1,(1,2)),(0,2,(0,1)),(1,2,(1,3))]:
    assert set(faces[i])&set(faces[j])==set(common)
    assert set(combinations_with_replacement(faces[i],2))&set(combinations_with_replacement(faces[j],2))==set(combinations_with_replacement(common,2))
print('PASS: all 4 vertices, 10 edges, 19/20 face-covered triangles; omitted triangle 023')
print('PASS: all 3 pairwise face intersections, including identity edges')
# Noncommutative S3 target; arbitrary vertex potentials on [2] x [3].
# These generate compatible functors on all three adjacent cylinders.
S3=list(permutations(range(3)))
def mul(g,f): return tuple(g[f[x]] for x in range(3))
def inv(g): return tuple(g.index(x) for x in range(3))
count=missing=0
for sample in range(216):
    p={(x,i): S3[(sample//(6**((x*4+i)%3)) + 2*x + i*i)%6] for x in range(3) for i in range(4)}
    def orig(x,y,i,j): return mul(p[y,j],inv(p[x,i]))
    def adjacent(x,y,k): return orig(x,y,k,k+1)
    # Build faces 012,123 by pair gluing, then 013 by gluing 01 to 13.
    def t(x,y,i,j):
        if (i,j)==(0,2): return mul(adjacent(x,y,1),adjacent(x,x,0))
        return orig(x,y,i,j)
    def u(x,y,i,j):
        if (i,j)==(1,3): return mul(adjacent(x,y,2),adjacent(x,x,1))
        return orig(x,y,i,j)
    def v(x,y,i,j):
        if (i,j)==(0,3): return mul(u(x,y,1,3),adjacent(x,x,0))
        if (i,j)==(1,3): return u(x,y,1,3)
        return t(x,y,i,j) if j<=1 else orig(x,y,i,j)
    def W(x,y,i,j):
        vals=[q(x,y,i,j) for face,q in zip(faces,[t,u,v]) if i in face and j in face]
        assert vals and all(a==vals[0] for a in vals)
        return vals[0]
    for (x,y,z),(i,j,l) in product(combinations_with_replacement(range(3),3),sorted(triangles)):
        assert mul(W(y,z,j,l),W(x,y,i,j))==W(x,z,i,l)
        count+=1
        if (i,j,l)==(0,2,3):
            a=W(x,x,0,1); b=W(x,y,1,2); c=W(y,z,2,3)
            assert W(x,y,0,2)==mul(b,a)
            assert W(x,z,1,3)==mul(c,b)
            assert W(x,z,0,3)==mul(mul(c,b),a)==mul(c,mul(b,a))
            missing+=1
print(f'PASS: {count} composition equations, including {missing} omitted-triangle checks')

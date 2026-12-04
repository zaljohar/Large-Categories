#!/usr/bin/env python3
"""Finite sanity checks only: not a proof of the Lean theorems."""
from itertools import permutations, combinations_with_replacement, product

edges1 = [(i,j) for i in range(2) for j in range(i,2)]
edges2 = [(i,j) for i in range(3) for j in range(i,3)]
left = {(i,j) for i,j in edges1}
right = {(i+1,j+1) for i,j in edges1}
assert left & right == {(1,1)}
assert set(edges2) - (left | right) == {(0,2)}
triangles = list(combinations_with_replacement(range(3),3))
mixed = [p for p in triangles if p[0]==0 and p[2]==2]
assert len(triangles)==10 and mixed==[(0,0,2),(0,1,2),(0,2,2)]
for i,j,k in triangles:
    assert (i,j,k) in mixed or ((i,j) in left and (j,k) in left and (i,k) in left) or ((i,j) in right and (j,k) in right and (i,k) in right)
print('PASS: 3 vertices, 6 edges, 10 triangles; precisely 3 mixed triangles')

# Functors from [2] × [1] into the one-object group category S3, obtained
# from arbitrary object potentials. The common slice has the same potentials.
# Composition is not commutative, so reversing the long-edge factors is tested.
S3 = list(permutations(range(3)))
identity = tuple(range(3))
def mul(g,f): return tuple(g[f[x]] for x in range(3))
def inv(g): return tuple(g.index(x) for x in range(3))
def arrow(p,x,y,i,j): return mul(p[y,j],inv(p[x,i]))
count = 0
reversed_failures = 0
for k in range(216):
    p = {(x,i): S3[(k//(6**((x*3+i)%3)) + 2*x + i*i) % 6]
         for x in range(3) for i in range(3)}
    def F(x,y,i,j): return arrow(p,x,y,i,j)
    def G(x,y,i,j): return arrow(p,x,y,i+1,j+1)
    def W(x,y,i,j):
        if j<=1: return F(x,y,i,j)
        if i>=1: return G(x,y,i-1,j-1)
        return mul(G(x,y,0,1),F(x,x,0,1))
    for x,y in combinations_with_replacement(range(3),2):
        assert W(x,y,1,1)==F(x,y,1,1)==G(x,y,0,0)
        assert W(x,y,0,2)==arrow(p,x,y,0,2)
        reversed_failures += (mul(F(x,x,0,1),G(x,y,0,1))!=W(x,y,0,2))
    for (x,y,z),(i,j,l) in product(combinations_with_replacement(range(3),3),triangles):
        assert mul(W(y,z,j,l),W(x,y,i,j))==W(x,z,i,l)
        count+=1
    for x,i in product(range(3),repeat=2):
        assert W(x,x,i,i)==identity
assert reversed_failures>0
print(f'PASS: {count} composition equations in a noncommutative finite test category')
print(f'PASS: {reversed_failures} instances distinguish the correct long-edge order from reversal')

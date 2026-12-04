#!/usr/bin/env python3
"""Independent finite combinatorial sanity check, not a Lean verification."""
from itertools import product

maps = {
    's0': (0,), 's1': (1,), 'pr': (0,0),
    'e01': (0,1), 'e12': (1,2), 'e02': (0,2),
    'd012': (0,1,2), 'd123': (1,2,3), 'd023': (0,2,3), 'd013': (0,1,3),
    'collapse0': (0,0,1), 'collapse1': (0,1,1), 'idA': (0,), 'idOne': (0,1),
}

def comp(f, g):
    return tuple(maps[g][i] for i in maps[f])

def edges(n):
    return {(i,j) for i,j in product(range(n), repeat=2) if i <= j}

def image_edges(f):
    return {(maps[f][i], maps[f][j]) for i,j in edges(len(maps[f]))}

for f, a in maps.items():
    assert all(a[i] <= a[j] for i,j in edges(len(a))), f

relations = [
    ('vertex0','s0','e01','s0','e02'),
    ('vertex1','s1','e01','s0','e12'),
    ('vertex2','s1','e12','s1','e02'),
    ('collapse00','e01','collapse0','pr','s0'),
    ('collapse12','e12','collapse1','pr','s1'),
    ('shared01','e01','d012','e01','d013'),
    ('shared12','e12','d012','e01','d123'),
    ('shared23','e12','d123','e12','d023'),
    ('shared02','e02','d012','e01','d023'),
    ('shared13','e02','d123','e12','d013'),
    ('shared03','e02','d023','e02','d013'),
]
identities = [
    ('section0','s0','pr','idA'), ('section1','s1','pr','idA'),
    ('collapse01','e12','collapse0','idOne'), ('collapse02','e02','collapse0','idOne'),
    ('collapse11','e01','collapse1','idOne'), ('collapse13','e02','collapse1','idOne'),
]
for name, f,g,h,k in relations:
    assert comp(f,g) == comp(h,k), name
    print(name + ': PASS (finite vertex and hence edge maps)')
for name,f,g,h in identities:
    assert comp(f,g) == maps[h], name
    print(name + ': PASS (finite vertex and hence edge maps)')
assert set(maps['e01']) | set(maps['e12']) == {0,1,2}
assert image_edges('e01') | image_edges('e12') | {(0,2)} == edges(3)
assert (0,2) not in image_edges('e01') | image_edges('e12')
assert (0,1) in image_edges('e01') and (1,2) in image_edges('e12')
print('Vertex coverage, arrow coverage, and short-edge membership: PASS')
print('SANITY CHECK ONLY: no claim of Lean elaboration or represented filler existence.')

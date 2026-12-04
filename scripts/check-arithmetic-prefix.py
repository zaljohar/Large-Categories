"""Independent finite sanity checks of the de Bruijn prefix equations.
Not a verification of Lean source or of the consistency theorem.
"""
from itertools import product

def put(f,k,x):
    return lambda i: x if i==k else f(i)
def push(x,f):
    return lambda i: x if i==0 else f(i-1)
def prefix(k,v,t):
    return lambda i: v(i) if i<k else t(i-k)

cases=0
for values in product(range(3), repeat=4):
    v=lambda i: values[i%4]
    t=lambda i: values[(i+2)%4]
    for k in range(9):
        for i in range(20):
            assert prefix(k+1,v,t)(i)==prefix(k,v,push(v(k),t))(i)
            for a in range(3):
                u=put(v,k,a)
                assert prefix(k+1,u,t)(i)==prefix(k,v,push(a,t))(i)
                cases+=1
print(f'Prefix equations: {cases} finite cases passed (both directions).')
# Test the renamed number indices used by induction in all three places.
checks=0
for v0,x,y in product(range(3),repeat=3):
    v=lambda i: (v0+i)%3
    for i in range(20):
        assert push(x,v)(0 if i==0 else i+1)==put(v,0,x)(i)
        assert push(y,push(x,v))(1 if i==0 else i+2)==put(v,0,x)(i)
        assert push(y,push(x,v))(0 if i==0 else i+2)==put(v,0,y)(i)
        checks+=3
print(f'Induction valuation reindexing: {checks} finite cases passed.')

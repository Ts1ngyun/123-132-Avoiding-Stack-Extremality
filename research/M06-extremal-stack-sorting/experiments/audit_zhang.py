"""Independent checks for M06, reading classical 123/132 directly above a distinct stack."""
from functools import lru_cache
from itertools import combinations, permutations
import json


def literal(w):
    stack, output = [], []
    for x in w:
        # The old stack avoids 123 and 132. Any new bad triple must start at its new top x.
        while any(x<a and x<b and a!=b for a,b in combinations(reversed(stack),2)):
            output.append(stack.pop())
        stack.append(x)
    return tuple(output+stack[::-1])


@lru_cache(None)
def quotient(w):
    stack, output=[],[]
    for x in w:
        while sum(y>x for y in stack)>=2:
            output.append(stack.pop())
        stack.append(x)
    return tuple(output+stack[::-1])


def project(w,k):
    return tuple(min(x,k+1) for x in w)


def cycle_distances(nexts):
    depth = {}
    for start in nexts:
        if start in depth:
            continue
        seen,trail={},[]
        q=start
        while q not in depth and q not in seen:
            seen[q]=len(trail)
            trail.append(q)
            q=nexts[q]
        if q in seen:
            cyclic=seen[q]
            for v in trail[cyclic:]:
                depth[v]=0
            trail=trail[:cyclic]
        for v in reversed(trail):
            depth[v]=1+depth[nexts[v]]
    return depth


def is_target(q,k):
    n=len(q)
    return all(q[n-2*i]==i for i in range(1,k+1))


def original(n):
    states=list(permutations(range(1,n+1)))
    edges={w:literal(w) for w in states}
    depth=cycle_distances(edges)
    k=(n-1)//2
    assert all((depth[w]==0)==is_target(w,k) for w in states)
    assert max(depth.values())==2*k
    checks=0
    for w,v in edges.items():
        for j in range(n+1):
            assert project(v,j)==quotient(project(w,j))
            checks+=1
    return {w for w in states if depth[w]==2*k},checks


def quotient_words(k,n):
    H=k+1
    for sites in permutations(range(n),k):
        w=[H]*n
        for i,pos in enumerate(sites,1):
            w[pos]=i
        yield tuple(w)


def general(k,n):
    extremes=set()
    count=0
    for w in quotient_words(k,n):
        count+=1
        q=w
        first=None
        mid=None
        for d in range(2*k+1):
            if d==k-1:
                mid=q[0]
            if is_target(q,k) and first is None:
                first=d
            q=quotient(q)
        assert first is not None and ((mid==k)==(first==2*k))
        if first==2*k:
            assert w[-(n-2*k+2):]==(1,)+(k+1,)*(n-2*k+1)
            assert k==1 or w[0]==k+1
            extremes.add(w)
    return extremes,count


if __name__=='__main__':
    extremes={}
    projection_checks=0
    for n in range(1,9):
        x,c=original(n)
        extremes[n]=x
        projection_checks+=c
        if n%2==0:
            for w in permutations(range(1,n+1)):
                final=w[-1]
                std=tuple(a-(a>final) for a in w[:-1])
                assert (w in x)==(final>=n//2 and std in extremes[n-1])
        quotient.cache_clear()
    ntrials=0
    maxcounts={}
    for k in range(1,5):
        prev=None
        row=[]
        for n in range(2*k+1,2*k+5):
            current,tested=general(k,n)
            ntrials+=tested
            if prev is not None:
                assert {w+(k+1,) for w in prev}==current
            prev=current
            row.append(len(current))
        maxcounts[k]=row
        quotient.cache_clear()
    print(json.dumps(dict(raw_extreme_counts={n:len(x) for n,x in extremes.items()},
                          raw_quotient_commutations=projection_checks,
                          generalized_words_checked=ntrials,extreme_counts=maxcounts),indent=2))

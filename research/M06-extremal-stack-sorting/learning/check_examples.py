"""Executable figures. Words are tuples; stack order is top to bottom."""
from itertools import permutations
from collections import Counter

def step(word):
    stack, output = [], []
    for x in word:
        while sum(y > x for y in stack) >= 2:
            output.append(stack.pop(0))
        stack.insert(0, x)
    return tuple(output + stack)

def trajectory(word):
    seen, orbit = {}, []
    while word not in seen:
        seen[word] = len(orbit)
        orbit.append(word)
        word = step(word)
    return orbit, seen[word]

def rank_prefix(word):
    prefix = word[:-1]
    return tuple(1 + sum(y < x for y in prefix) for x in prefix)

if __name__ == '__main__':
    for n in range(1,8):
        histogram = Counter(trajectory(p)[1] for p in permutations(range(1,n+1)))
        print(n, sorted(histogram.items()))
    for p in [(3,2,1,4,5),(3,2,1,4,5,6),(5,2,1,4,3),(4,2,1,3,5,6)]:
        orbit, start = trajectory(p)
        print(p, 'first periodic index',start, *orbit)

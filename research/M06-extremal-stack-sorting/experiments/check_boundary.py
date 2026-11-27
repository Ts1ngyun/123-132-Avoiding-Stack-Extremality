"""Check Zhang's cyclic indexing and the trailing-rank criterion through order eight."""
from itertools import combinations, permutations


def stack_pass(word):
    stack = []  # top first
    output = []
    for letter in word:
        # Inspect the whole proposed stack directly, as in the published definition.
        while any(a < b < c or a < c < b for a, b, c in combinations([letter] + stack, 3)):
            output.append(stack.pop(0))
        stack.insert(0, letter)
    return tuple(output + stack)


def cyclic_shape(word):
    n = len(word)
    floor_rank = (n + 1) // 2
    position = n - (2 if n % 2 else 3)

    def entry(i):
        return word[(i - 1) % n]

    return (entry(1) >= floor_rank and entry(position) == 1 and
            all(entry(i) >= floor_rank for i in range(position + 1, n + 1)))


def main():
    previous = set()
    expected = [(1, 0), (2, 1), (2, 2), (6, 6), (6, 0), (24, 0), (120, 0), (600, 0)]
    print("order\tmax_transient\textremizers\tviolating_original_4.3")
    for n, counts in enumerate(expected, start=1):
        edges = {w: stack_pass(w) for w in permutations(range(1, n + 1))}
        depths = {}
        for start in edges:
            path = {}
            w = start
            while w not in path:
                path[w] = len(path)
                w = edges[w]
            depths[start] = path[w]
        maximum = max(depths.values())
        winners = {w for w in edges if depths[w] == maximum}
        violations = {w for w in winners if not cyclic_shape(w)}
        if (len(winners), len(violations)) != counts:
            raise ValueError(f"Unexpected counts for order {n}")
        if n == 2 and violations != {(2, 1)}:
            raise ValueError("Unexpected boundary exception")
        if n % 2 == 0:
            for w in edges:
                r = w[-1]
                shorter = tuple(x - (x > r) for x in w[:-1])
                if (w in winners) != (r >= n // 2 and shorter in previous):
                    raise ValueError(f"Trailing-rank mismatch at {w}")
        print(n, maximum, len(winners), len(violations), sep="\t")
        previous = winners


if __name__ == "__main__":
    main()

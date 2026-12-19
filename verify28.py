#!/usr/bin/env python3
"""Finite checks with integers and rational arithmetic, Python 3.10+.

The input ranges are fixed below. Spectral tests use signed pivots, matrix
squares or invariant subspaces. No random inputs or numerical eigensolvers.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, factorial, floor


def check(condition, evidence):
    if not condition:
        raise ArithmeticError(evidence)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def check_regular(rows, degree, *, loops=False):
    for i, row in enumerate(rows):
        check(row.bit_length() <= len(rows) and row.bit_count() == degree and
              (loops or not (row >> i & 1)) and all(rows[j] >> i & 1 for j in bits(row)),
              ("regular adjacency", len(rows), degree, i))


def regular(n, d):
    """All labelled simple d-regular graphs by fixing successive rows."""
    rows = [0]*n

    def extend(i):
        if i == n:
            yield tuple(rows)
            return
        need = d-rows[i].bit_count()
        free = [j for j in range(i+1, n) if rows[j].bit_count() < d]
        if not 0 <= need <= len(free):
            return
        for extra in combinations(free, need):
            for j in extra:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            yield from extend(i+1)
            for j in extra:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
    yield from extend(0)


def shift_sign(rows, t):
    """Sign of t - mu by exact congruence on denominator(t) * (A + t I)."""
    n = len(rows)
    block = [[t.numerator if i == j else t.denominator * ((row >> j) & 1)
              for j in range(n)] for i, row in enumerate(rows)]
    sign = 1
    for i, row in enumerate(block):
        pivot = row[i]
        if pivot < 0 or (pivot == 0 and any(row[i+1:])):
            return -1
        if pivot == 0:
            sign = 0
            continue
        # Positive multiple of the Schur complement, upper triangle only.
        for j in range(i+1, n):
            for k in range(j, n):
                block[j][k] = pivot * block[j][k] - row[j] * row[k]
    return sign


def spectral_interval(rows, d):
    """Return either an exact mu or a strict bracket with constant h."""
    n = len(rows)
    # n*t/(d+t) crosses k at t = k*d/(n-k). Include integer eigenvalues.
    cuts = {F(k*d, n-k) for k in range(1, n)}
    cuts.update(F(k) for k in range(1, min(d, n-d)+1))
    lo = F(0)
    for hi in sorted(cuts):
        sign = shift_sign(rows, hi)
        if sign == 0:
            return hi, hi
        if sign > 0:
            break
        lo = hi
    else:
        raise ArithmeticError(("no spectral upper bound", rows))
    while hi - lo > F(1, 4096):
        mid = (lo+hi)/2
        sign = shift_sign(rows, mid)
        if sign == 0:
            return mid, mid
        if sign > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi


def finite():
    graphs = tests = different = changed_h = exact = boundary = 0
    for n in range(2, 8):
        for d in range(1, n):
            if n*d % 2:
                continue
            for rows in regular(n, d):
                check_regular(rows, d)
                graphs += 1
                counts = [0]*(n+1)
                counts[0] = 1
                induced = F(0)
                for mask in range(1, 1 << n):
                    size = mask.bit_count()
                    twice = sum((rows[i] & mask).bit_count() for i in bits(mask))
                    counts[size] += twice == 0
                    if size < n:
                        induced = max(induced, F(d*size**2-n*twice, size*(n-size)))

                lo, hi = spectral_interval(rows, d)
                h = ceil(n*hi/(d+hi))-1
                check(0 <= hi-lo <= F(1, 4096) and h*(d+hi) < n*hi <= (h+1)*(d+hi),
                      ("cutoff", rows, lo, hi, h))
                if lo == hi:
                    check(shift_sign(rows, hi) == 0, (rows, hi))
                    exact += 1
                    boundary += n*hi == (h+1)*(d+hi)
                else:
                    check(shift_sign(rows, lo) < 0 < shift_sign(rows, hi), (rows, lo, hi))
                    check(floor(n*lo/(d+lo)) == h, ("h changes", rows, lo, hi))
                compare = shift_sign(rows, induced)
                check(compare <= 0, (rows, induced))
                different += compare < 0
                h_induced = ceil(n*induced/(d+induced))-1
                changed_h += h != h_induced

                # With h fixed the coefficients increase in q. Using the upper
                # endpoint for mu gives a certified lower bound on q.
                for parameter, cutoff in ((hi, h), (induced, h_induced)):
                    q = 1-(d+parameter)/n
                    check(0 <= q < 1 and 0 <= cutoff < n, (rows, q, cutoff))
                    for m, count in enumerate(counts):
                        bound = sum(comb(cutoff, m-j)*comb(n-cutoff, j)*q**comb(j, 2)
                                    for j in range(m+1))
                        check(count <= bound, (rows, parameter, m, count, bound))
                tests += n+1
    check((graphs, tests) == (1124, 8765), (graphs, tests))
    print("OK", graphs, "labelled regular graphs of orders 2..7, d >= 1")
    print("   least eigenvalue -mu,", exact, "exact mu,", graphs-exact,
          "strict brackets of width <= 1/4096,", boundary, "integral mu/beta")
    print("  ", tests, "coefficients each for spectral and induced parameters,",
          different, "different parameters,", changed_h, "different h")


def independence(rows):
    counts = [0]*(len(rows)+1)

    def visit(mask, k):
        counts[k] += 1
        while mask:
            b = mask & -mask
            mask ^= b
            visit(mask & ~rows[b.bit_length()-1], k+1)

    visit((1 << len(rows))-1, 0)
    return counts


def symplectic():
    cases = 0
    for r in range(1, 5):
        side = 2**r
        n = side**2-1
        rows = []
        for x in range(1, n+1):
            flip = ((x % side) << r) | (x >> r)
            rows.append(sum(1 << (y-1) for y in range(1, n+1)
                            if (flip & y).bit_count() % 2))
        check_regular(rows, side**2//2)
        for i, row in enumerate(rows):
            for j in range(i):
                check((row & rows[j]).bit_count() == side**2//4, (i, j))
        if r > 3:
            continue
        counts = independence(rows)
        check(counts[side-1] == product_count(r) and sum(counts[side:]) == 0, r)
        for m in range(1, side):
            lower = (1-F(2**r, 2**m))*2**comb(r+1, 2)*comb(side-1, m)
            check(counts[m] >= lower, (r, m))
            cases += 1
    print("OK binary symplectic squares up to 255 vertices,", cases, "independent set counts")


def product_count(r):
    count = 1
    for i in range(1, r+1):
        count *= 2**i+1
    return count


def binary_field(side, modulus):
    def mul(x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x >= side:
                x ^= modulus
        return value

    table = [[mul(x, y) for y in range(side)] for x in range(side)]
    check(all(len(set(line)) == side for line in table[1:]), ("field", side))
    return table


def sparse_symplectic():
    mul = binary_field(4, 7)
    for h in (1, 2):
        points = list(product(range(4), repeat=2*h))[1:]
        lines = [min(tuple(mul[t][a] for a in x) for t in range(1, 4)) for x in points]
        rows = []
        for x in points:
            row = binary = 0
            for j, y in enumerate(points):
                z = 0
                for i in range(h):
                    z ^= mul[x[i]][y[h+i]] ^ mul[x[h+i]][y[i]]
                row |= (z == 1) << j
                binary |= (z & 1) << j
            check(row & ~binary == 0 and binary.bit_count() == 4**(2*h)//2, x)
            rows.append(row)
        check_regular(rows, 4**(2*h-1))
        for i, row in enumerate(rows):
            for j in range(i):
                expected = 4**(2*h-2) if lines[i] != lines[j] else 0
                check((row & rows[j]).bit_count() == expected, (h, i, j))
    print("OK symplectic graphs over F_4, h = 1, 2, projective block squares and binary inclusion")


def lifted_sets(rows, dual, r, q):
    """Lift every symmetric binary matrix in coordinates dual for ell(x*y)."""
    side = 1 << r
    triangle = [(i, j) for i in range(r) for j in range(i, r)]
    distinct = set()
    for code in range(1 << len(triangle)):
        matrix = [0]*r
        for k in bits(code):
            i, j = triangle[k]
            matrix[i] |= 1 << j
            matrix[j] |= 1 << i
        vertices = 0
        for x in range(1, side):
            sx = sum(((x & line).bit_count() % 2) << i for i, line in enumerate(matrix))
            index = x*side+dual[sx]-1
            vertices |= ((1 << q)-1) << (index*q)
        check(vertices.bit_count() == q*(side-1) and
              all(not (rows[v] & vertices) for v in bits(vertices)), (r, q, code))
        distinct.add(vertices)
    check(len(distinct) == 1 << comb(r+1, 2), (r, q))
    return len(distinct)


def fourier_square(rows, pairings, side, q, mask):
    """Recover the mode from edges of the lift and check its square entrywise."""
    n = side**2-1
    signs = [(mask & u).bit_count() % 2 for u in range(q)]
    supports, negatives = [], []
    for i, row in enumerate(rows):
        x, u = divmod(i, q)
        support = negative = 0
        for j in bits(row):
            y, v = divmod(j, q)
            support |= 1 << y
            negative |= (signs[u] ^ signs[v]) << y
        check(support.bit_count() == side**2//2, (side, q, i))
        if u == 0:
            supports.append(support)
            negatives.append(negative)
        else:
            check((support, negative) == (supports[x], negatives[x]), (side, q, mask, i))

    if mask:
        def character(f):
            # A set bit denotes -1. Include the zero vector for the full H_f.
            full = [sum(1 << j for j, z in enumerate(line) if (f & z).bit_count() % 2)
                    for line in pairings]
            check(all((u ^ v).bit_count() == side**2//2 for u, v in combinations(full, 2)),
                  ("character square", side, f))
            return [row >> 1 for row in full[1:]]

        left, right = character(2*mask), character(2*mask+1)
        for x, (a, b) in enumerate(zip(left, right)):
            check(supports[x] == a ^ b and negatives[x] == (a & ~b),
                  ("character difference", side, q, mask, x))
        index = {row: j for j, row in enumerate(right)}
        perm = [index[row] for row in left]
        check(sorted(perm) == list(range(n)), ("character permutation", side, mask))

    for i in range(n):
        for j in range(i+1):
            common = supports[i] & supports[j]
            square = common.bit_count() - 2*(common & (negatives[i] ^ negatives[j])).bit_count()
            if mask:
                # T^2 I - mode^2 = T^2/4 (I+P)(I+P)^t for a permutation P.
                factor = 2*(i == j) - (perm[i] == j) - (perm[j] == i)
            else:
                factor = 1 + (i == j)
            check(4*square == side**2*factor, ("Fourier square", side, q, mask, i, j))


def lifts():
    cases = modes = independent_lifts = largest = 0
    for r, modulus in ((2, 7), (3, 11), (4, 19)):
        side = 1 << r
        mul = binary_field(side, modulus)
        points = list(product(range(side), repeat=2))
        pairings = [[mul[x][v] ^ mul[y][u] for u, v in points] for x, y in points]
        dual = {sum((mul[1 << i][y] & 1) << i for i in range(r)): y for y in range(side)}
        check(len(dual) == side, ("dual basis", side))
        for line in pairings[1:]:
            check(sum(z & 1 for z in line) == side**2//2, (r, line))
        for a in range(1, r):
            q = 1 << a
            # ell is the low bit and pi consists of the next a bits.
            rows = [sum(1 << (j*q+(u ^ ((z >> 1) & (q-1))))
                        for j, z in enumerate(line[1:]) if z & 1)
                    for line in pairings[1:] for u in range(q)]
            check(len(rows) == q*(side**2-1), (r, q))
            check_regular(rows, side**2//2)
            independent_lifts += lifted_sets(rows, dual, r, q)
            for mask in range(q):
                fourier_square(rows, pairings, side, q, mask)
            modes += q-1
            cases += 1
            largest = max(largest, len(rows))
    print("OK", cases, "simple regular lifts over F_4, F_8, F_16, up to", largest, "vertices")
    print("   ell = low bit, pi = next a bits for each 1 <= a < r")
    print("  ", independent_lifts, "independent lifts, distinct within each graph")
    print("   Fourier squares for", cases, "constant and", modes,
          "nonconstant characters, nonprincipal squares <= T^2")


def contrasts(n):
    """Constant vector followed by a basis of the sum-zero subspace."""
    yield [1]*n
    for i in range(1, n):
        yield [int(j == i) - int(j == 0) for j in range(n)]


def norm_squares(rows, fields, classes):
    """Apply A_* twice to every vector of a tensor product basis."""
    neighbours = [tuple(bits(row)) for row in rows]

    def apply(vector):
        return [sum(vector[j] for j in line) for line in neighbours]

    for i, x in enumerate(contrasts(fields)):
        for j, u in enumerate(contrasts(classes)):
            vector = [a*b for a in x for b in u]
            if i == 0:
                square = 0 if j else (fields-1)**2
            else:
                square = fields if j else 1
            check(apply(apply(vector)) == [square*y for y in vector],
                  ("norm square", fields, classes, i, j))


def norm_graphs():
    tests = dimensions = 0
    cases = [(5, 1, 1), (7, 1, 3), (3, 2, 1), (5, 2, 1), (5, 2, 2),
             (5, 1, 4), (3, 3, 1), (3, 3, 2)]
    for q, a, h in cases:
        nonsquare = next(x for x in range(2, q) if pow(x, (q-1)//2, q) == q-1)
        classes = sorted({pow(x, h, q) for x in range(1, q)})
        labels = list(product(range(q), repeat=a))
        vertices = list(product(labels, classes))
        check(len(vertices) == q**a*(q-1)//h, (q, a, h))

        def norm(z):
            if a == 1:
                return z[0]
            if a == 2:
                return (z[0]**2-nonsquare*z[1]**2) % q
            # Determinant of multiplication modulo X^3-X-1 over F_3.
            check((a, q) == (3, 3), (q, a))
            x, y, w = z
            return (x*((x+w)**2-y*(y+w)) - w*(y*(x+w)-w*(y+w))
                    + y*(y*y-w*(x+w))) % q

        def adjacent(first, second):
            x, u = first
            y, v = second
            z = tuple((i+j) % q for i, j in zip(x, y))
            return pow(norm(z), h, q) == u*v % q

        rows = [sum(1 << i for i, w in enumerate(vertices) if adjacent(v, w))
                for v in vertices]
        check_regular(rows, q**a-1, loops=True)
        for i, j in combinations(range(len(rows)), 2):
            (x, u), (y, v) = vertices[i], vertices[j]
            expected = 0 if x == y else h*((q**a-1)//(q-1))-int(u == v)
            check((rows[i] & rows[j]).bit_count() == expected, (q, a, h, i, j))
        norm_squares(rows, len(labels), len(classes))
        dimensions += len(rows)
        for group in combinations(rows, a+1):
            common = group[0]
            for row in group[1:]:
                common &= row
            check(common.bit_count() <= factorial(a)*h**a, (q, a, h, group))
            tests += 1
    print("OK", len(cases), "norm graphs with loops, degrees a = 1..3,", tests,
          "common-neighbour bounds")
    print("  ", dimensions, "basis vectors checked for A_*^2, nonprincipal squares <= q^a")


def batches():
    pairs = negative = tests = words = 0
    for u in (2, 3, 4):
        masks = range(1 << u)
        for Q in (F(2), F(3), F(7), F(5, 2)):
            for ell in range(1, min(3, ceil(Q))+1):
                batch = list(product(range(u), repeat=ell))
                scale = Q.denominator * ell
                # Integer scores equal scale times Z. All tuples are ordered.
                scores = [[scale-Q.numerator*sum((m >> v) & 1 for v in sample)
                           for sample in batch] for m in masks]
                means = [1-Q*m.bit_count()/u for m in masks]
                for m in masks:
                    check(sum(scores[m]) == means[m]*scale*len(batch), (u, Q, ell, m))

                for y, z in product(masks, repeat=2):
                    gy, gz = means[y], means[z]
                    overlap = Q*(y & z).bit_count()/u
                    c = Q/ell*(overlap-(1-gy)*(1-gz)/Q)
                    outcomes = list(zip(scores[y], scores[z]))
                    mixed = F(sum(a*b for a, b in outcomes), scale**2*len(batch))
                    check(mixed - gy*gz == c, ("covariance", u, Q, ell, y, z))
                    pairs += 1
                    negative += c < 0
                    for r in (2, 3, 4, 8):
                        check(mixed**r == (gy*gz+c)**r, (u, Q, ell, r, y, z))
                        size = len(batch)**r
                        if size > 4096:
                            continue
                        sy = sz = joint = 0
                        for samples in product(outcomes, repeat=r):
                            vy = vz = 1
                            for a, b in samples:
                                vy *= a
                                vz *= b
                            sy += vy
                            sz += vz
                            joint += vy*vz
                        ey, ez = F(sy, size*scale**r), F(sz, size*scale**r)
                        covariance = F(joint, size*scale**(2*r)) - ey*ez
                        check((ey, ez) == (gy**r, gz**r) and
                              covariance == (gy*gz+c)**r-(gy*gz)**r,
                              ("batch products", u, Q, ell, r, y, z))
                        tests += 1
                        words += size
    check(negative > 0, ("missing negative covariance", pairs))
    print("OK", pairs, "one-batch covariances including", negative, "negative")
    print("   all pairs of masks for u = 2..4, Q in {2, 3, 7, 5/2}, lengths 1..min(3, ceil(Q))")
    print("  ", tests, "product cases with at most 4096 words each,", words,
          "ordered samples with replacement, r in {2, 3, 4, 8}")


if __name__ == "__main__":
    finite()
    symplectic()
    sparse_symplectic()
    lifts()
    norm_graphs()
    batches()
    print("PASS exact checks on these finite instances only.")

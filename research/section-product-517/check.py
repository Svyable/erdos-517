import itertools,math
for J in range(7):
    for l in itertools.product(range(4),repeat=J):
        assert math.prod(l) <= 3**J
for B in range(200): assert B < 2**B or B==0
print("section-product check OK")

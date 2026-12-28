"""Same algorithms as bench.tl. Usage: bench.py FUNCTION N"""
import sys


def fib(n):
    return n if n < 2 else fib(n - 1) + fib(n - 2)


def sum(n):
    acc = 0
    for i in range(n):
        acc += i
    return acc


def primes(n):
    count = 0
    for i in range(2, n):
        d = 2
        prime = True
        while prime and d * d <= i:
            if i % d == 0:
                prime = False
            else:
                d += 1
        if prime:
            count += 1
    return count


def sieve(n):
    composite = bytearray(n)
    count = 0
    for i in range(2, n):
        if not composite[i]:
            count += 1
            j = i * i
            while j < n:
                composite[j] = 1
                j += i
    return count


print(globals()[sys.argv[1]](int(sys.argv[2])))

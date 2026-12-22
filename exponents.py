"""Floating-point table of the exponents compared in the paper. Not part of the proof."""
from math import log

L2, L3 = log(2), log(3)
G = log(4 / 3)
MU, THETA = 2 / G, 0.6090897679238187
H = lambda p: -p * log(p) - (1 - p) * log(1 - p)


def here(c):
    """1 - c (log 2 - H(theta_c)), theta_c = (log 2 - 1/c) / log 3."""
    return 1 - c * (L2 - H((L2 - 1 / c) / L3))


def transfer(c, theta):
    """Leen's delta(c) for a window parameter theta, valid below his c(theta)."""
    a = L2 - theta * L3
    return (1 - c * a) / (1 - MU * a) if c < (1 + MU * theta * L3) / L2 else None


def winkler(alpha):
    """Lower exponent (2) of Winkler's preprint, for 1/2 < alpha < 0.50434."""
    t = G / (10 * L2)
    if not 0.5 < alpha < 1 / (2 - t * (2 - L3 / L2)):
        return None
    p = 1 / (2 - (2 - 1 / alpha) / t)
    return 1 - t * (L2 - H(p)) / p / (L2 / alpha - L3)


if __name__ == '__main__':
    show = lambda x: '      -' if x is None else f'{x:.6f}'
    print('     c   ones-ratio   this      W=16      W=22')
    for c in (MU, 7.2, 7.65, 8, 10, 15, 20, 30, 41):
        print(f'{c:7.3f}  {(L2 - 1 / c) / L3:.6f}  {here(c):.6f}  {show(transfer(c, .56124))}  {show(transfer(c, .569908))}')
    print(' alpha     this      Winkler')
    for a in (.50016, .501, .502, .503, .504):
        print(f'{a:.5f}  {here(1 / (L2 - a * L3)):.7f}  {show(winkler(a))}')

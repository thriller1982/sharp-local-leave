"""Exact checks of the two scalar endpoints and the high-moment obstruction."""
from fractions import Fraction as F

def mul(u, v):
    w = [0]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            w[i+j] += a*b
    return w

def power(u, k):
    w = [1]
    for _ in range(k):
        w = mul(w, u)
    return w

def check(p, order, coeff):
    # Ascending coefficients. For p=1 the two terms of 1+t^(p-1) coincide.
    lhs = mul([1,1], power([1,0,0,1],p))
    rhs = mul([0,1], power([1,0,1],p))
    for i,b in enumerate(rhs):
        lhs[i] -= b
        lhs[i+p-1] -= b
    assert lhs == mul(power([-1,1],order), coeff)
    assert min(coeff)>0
    print(f"p={p}: degree {len(lhs)-1}, root order {order}, positive quotient verified")

check(1,2,[1,1,1])
check(7,4,[1,4,10,20,42,63,91,119,140,140,140,119,91,63,42,20,10,4,1])

# R_p(1+h)^p > 1 iff (1-h)^p ((1+h)^p+1+h) > (1-h/2)^p (2+h).
# Twice the Taylor coefficient is quadratic in p. Check its three coefficients
# by evaluating at three distinct arguments, using generalized binomials.
for p in [F(1),F(7),F(15,2)]:
    c=p*(p-1)/2
    diff=2*c-p*(p+1)+c-(2*c/4-p/2)
    assert diff == p*(p-7)/4
    assert (p+1)-2*p == 1-p
print("Obstacle: quadratic coefficient p*(p-7)/8 verified")
for p in [7,8]:
    x=F(101,100)
    ratio_power=(2*(2-x)/(3-x))**p*(x**p+x)/(1+x)
    assert (ratio_power>1)==(p>7)
    print(f"x=101/100, p={p}, R_p^p - 1 = {ratio_power-1}")

# Check the cyclic midpoint construction for all allowed h at small odd orders.
for n in range(3,42,2):
    for h in range(1,(n-1)//2+1):
        edges=set()
        cross=set()
        for i in range(n):
            for j in range(1,h+1):
                k=(i+j)%n
                mid=(i+k)*pow(2,-1,n)%n
                edges.add(tuple(sorted((i,k))))
                cross.update([(i,mid),(k,mid)])
        assert len(edges)==n*h and len(cross)==2*n*h
        assert all(sum(m==v for _,m in cross)==2*h for v in range(n))
print("Cyclic witnesses checked for odd class sizes 3 through 41")

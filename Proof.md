# Exact divisor counts in several intervals

**Formal status.** [Window.Joint.point_four](JointProfiles.lean#L25300) proves the dichotomy below and simultaneous negligibility of all inadmissible vectors. [Window.Joint.total](JointProfiles.lean#L25244) proves the total order for nonempty families. Both use only the stated regime for the sequences and the definitions below. The [standalone proof](JointProfiles.lean) imports mathlib. See the [verification log](joint-check.txt). The written proof uses published estimates of Kevin Ford. The formal proof uses a separate construction with rough factors on separated scales. The extra squarefree and coprimality conditions on the outputs and the applications to rectangular tables remain written arguments. No priority claim is made.

## 1. Statement

Put
$$
D(y)=(\log y)^{-\delta}(\log\log y)^{-3/2},
\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.
$$
Let $y\to\infty$, $x\ge y^2$ and
$$
\frac{x}{(\log y)^{10}}\le h=o(x),\qquad
x/y^2\longrightarrow T\in[1,\infty].
$$
Fix finitely many intervals $I_j=(a_j,b_j]$ with $0<a_j<b_j<\infty$. Overlap is allowed. For $z>0$ let $v(z)$ be the vector of their indicators, and put $v(\infty)=0$. Count divisors using
$$
V(n)=\sum_{d\mid n}v(d/y).
$$
For finite $T$ take as generators the vectors
$$
v(z)+v(T/z)
$$
where $z>0$ and neither argument is an interval endpoint. For $T=\infty$ use $v(z)$ with $z$ off the endpoints. Let $S_T$ consist of all finite sums of these generators, including the empty sum.

**Claim.** For every fixed nonzero vector $b$ of nonnegative integers,
$$
\#\{x-h<n\le x: V(n)=b\}=
\begin{cases}
\asymp hD(y),& b\in S_T,\\
o(hD(y)),& b\notin S_T.
\end{cases}
$$
The total count with $V(n)\ne0$ is of order $hD(y)$ for a nonempty list of intervals. Even the union of all vectors outside $S_T$ has size $o(hD(y))$. Constants may depend on the fixed data, including $T$ and the desired vector. No limiting fractions are asserted.

For a single interval $(1,\lambda]$, reflection $z\mapsto T/z$ preserves the interior exactly when $T=\lambda$. In that case $S_T$ consists of the nonnegative even integers. In every other case the generator 1 occurs. The lower proportion for each fixed positive count holds uniformly when $|x/y^2-\lambda|$ stays bounded below by a positive constant. Otherwise a sequence with proportions tending to zero would have a subsequence on which $x/y^2$ converges in $[1,\infty]$ to a value different from $\lambda$, contradicting the claim. For the two intervals $(1,\sqrt\lambda]$, $(\sqrt\lambda,\lambda]$ at $T=\lambda$ the generators are $(0,0)$ and $(1,1)$. Thus every fixed pair $(r,r)$ with $r>0$ occurs with positive lower proportion. Unequal counts taken together have negligible proportion.

## 2. Inputs and moving endpoints

Use [Ford, Annals of Mathematics 168 (2008), Theorems 1 and 2 and Corollary 2](https://arxiv.org/pdf/math/0401223#page=5) for the counts $H(x,u,v)$ of integers up to $x$ having a divisor in $(u,v]$. We also use [Lemma 2.3](https://arxiv.org/pdf/math/0401223#page=15) for integers with no small prime factors.

Here is a consequence of the short-interval upper estimate that will be used at the endpoints. For fixed $c>0$ with $c\le\sqrt T$ and small fixed $\eta>0$, the number of $x-h<n\le x$ having a divisor in $(cy e^{-\eta},cy e^{\eta}]$ is
$$
\ll_c hD(y)\, \log(1/(2\eta))\, (2\eta)^{\kappa}
\quad\text{eventually in } y,\qquad
\kappa=\frac{\log(1/\log 2)}{\log 2}>0.
$$
Indeed $u=cy e^{-\eta}\le\sqrt x$ eventually. Apply Theorem 2 with length $2h$, which meets its threshold for large $y$ and is at most $x$. In Theorem 1(v) set $\beta=\log(1/(2\eta))/\log\log u$. For each fixed $\eta$ the factor $\max(1,-\xi)$ is eventually comparable to $\sqrt{\log\log u}$ with absolute constants. The exponent $G$ in (1.3) is convex near zero with $G(0)=\delta$ and $G'(0)=\kappa$. Inserting $G(\beta)\ge\delta+\kappa\beta$ in Ford's bound $\beta/((\log u)^{G(\beta)}\max(1,-\xi))$ gives the displayed estimate. The implied constant can be taken independent of small fixed $\eta$ after increasing the starting point. See also [Ford and Tenenbaum, equation (1.6)](https://arxiv.org/pdf/math/0607460#page=2).

If $T<\infty$ and $c>\sqrt T$, reflect the divisor to $n/d$. A strip of relative width tending to zero about $cy$ becomes one about $(T/c)y$, since $n/y^2\to T$ uniformly. It follows in every case, by taking $\eta$ to zero after the upper limit in $y$, that the number meeting any fixed finite collection of such shrinking strips is $o(hD(y))$. The same argument with a finite cover by fixed bands gives $O(hD(y))$ for all hits. For example, for finite $T$ one can always use the smaller of the two factors, which is at most $\sqrt x$ and bounded below by a fixed positive multiple of $y$ for a hit.

For finite $T$, remove squares and the integers with divisors near the endpoints. Squares contribute $O(\sqrt x)=o(hD(y))$. More precisely, use logarithmic strips of half-width $2\sup_{x-h<t\le x}|\log(t/(Ty^2))|+1/y$ around each endpoint. On every remaining integer, the pair $d,n/d$ contributes exactly $v(d/y)+v(T/(d/y))$, with both arguments off endpoints. This proves necessity. For infinite $T$ remove the endpoint strips only and sum the single-divisor vectors directly.

## 3. Realizing a prescribed list

Write $Y=y$, $Z=x/y$, $R=Z/Y\ge1$. Fix $C>2$ and a nonempty list of positive real numbers $z_1,\ldots,z_l$, with repetitions allowed. Given any fixed open neighborhoods of these points we construct $\gg hD(y)$ distinct squarefree integers $n\in(x-h,x]$ with distinct divisors $d_i$ in the prescribed neighborhoods after division by $Y$. All $2l$ divisors $d_i,n/d_i$ are distinct. Every divisor of $n$ in
$$
[Y/C,CY]\ \cup\ [Z/C,CZ]
$$
belongs to that list. This assertion is uniform for $Z\ge Y$ and $x/(\log y)^{10}\le h\le x/2$. We may require $(n,F)=1$ for any fixed positive integer $F$.

**Choosing the fixed primes.** Choose $0<\epsilon<1/10$ so that each $[z_i,(1+\epsilon)^2 z_i]$ lies in its prescribed neighborhood. For a sufficiently large fixed $U$, take distinct primes $w_i\in(Uz_i,(1+\epsilon)Uz_i]$ exceeding $F$, and let $g=\prod_i w_i$. Existence follows from the prime number theorem or from Ford's Lemma 2.3 with the cutoff half the upper endpoint. Arrange
$$
(1+\epsilon)/U <1/(2C),\qquad U(\min_i z_i)^2>2C.
$$

We need the following property for every $b_0\in(Y/U,(1+\epsilon)Y/U]$. If $j\mid g$ and
$$
b_0j\in [Y/(2C),2CY]\ \cup\ [Z/(2C),2CZ],
\tag{1}
$$
then $j$ is one of the $w_i$. For the first band this follows by excluding 1 and products of at least two primes. For the second band make two fixed choices of the prime list. With the first choice $U_1,g_1$, put $R_0=1+2C(1+\epsilon)g_1/U_1$. For $R>R_0$ the entire list of multiples $b_0j$ lies below $Z/(2C)$. For $1\le R\le R_0$ use a second choice $U_2$ so large that $U_2(\min_i z_i)^2>2CR_0$. This excludes all products of at least two primes from both bands. The choice of list is common to all integers in the construction for each $x,y$.

**Shifted isolation.** Put $K=\lfloor Y^{1/10}\rfloor$, $L=\lceil R\rceil$. Use the project's [uniform shifted isolation bound](JointProfiles.lean#L20941), with offset $(1,L)$ and a fixed integer $B$ larger than $F$, both possible $g$, and $8C(1+\epsilon)Ug$ for both choices. In the notation of the Lean file, the mass uses the sets [source](JointProfiles.lean#L10553) and [marked with the wide condition](JointProfiles.lean#L20404). It gives squarefree $a=st$ with $Ba\le K$, marked by a divisor $s$, such that
$$
\sum_{(a,s)}\frac1a\gg_B(\log K)^2 D(K),
\qquad
f\mid a,\quad f/s\in\bigcup_{\rho=1,L,1/L}[\rho/B,B\rho]
\quad\Longrightarrow\quad f=s.
\tag{2}
$$
The quantifier over offsets comes after the choice of the lower constant and the threshold. This is needed for unbounded $R$. Also every prime of $a$ exceeds $B$. A smaller prime dividing $s$ would allow division of $s$ by that prime, and one dividing $t$ would allow multiplication of $s$ by it, contradicting (2).

**Choosing the remaining factors.** For each marked pair take a prime $p$ with
$$
Y/U<ps\le (1+\epsilon)Y/U.
$$
There are $\gg Y/(s\log Y)$ choices. For each one set
$$
V=\frac{x}{g\,a\,p},\qquad \Delta=Vh/x,\qquad w=\min(2CY,V/2).
$$
Choose $q$ in $(V-\Delta,V]$ with every prime factor exceeding $w$. We have $V\asymp Z/t\gg Y^{9/10}$ and $\log w\asymp\log Y$. Ford's Lemma 2.3 applies since $V\ge2w$ and $(\log Y)^{-10}$ eventually exceeds the lemma's exponential threshold in $\sqrt{\log V}$. It gives $\gg\Delta/\log Y$ choices. If $w=V/2$ then $q$ is prime and we drop $q=p$ if necessary. In the other case the number of $q$ divisible by a prime square with prime above $2CY$ is at most
$$
V\sum_{m>2CY}m^{-2}\ll V/Y=o(\Delta/\log Y).
$$
We discard these too. All prime factors of $q$ exceed $K$ and $p>K$ for sufficiently large $Y$. Also $p<2CY$, so $p$ cannot divide $q$ in the second case. Thus $n=g\,a\,p\,q$ is squarefree, coprime to $F$, and lies in $(x-h,x]$.

**Completeness.** Put $d_i=psw_i$. The $d_i/Y$ have the required locations. All $d_i$ contain $p$ and none of their complements do. Given any divisor $d$ in either of the two original bands, the pair $d,n/d$ has an orientation $(u,v)$ satisfying
$$
Y/(2C)\le u\le 2CY,\qquad Z/(2C)\le v\le 2CZ.
$$
This uses $x/2\le n\le x$. Since $ga\le K$, the factor $u$ must use $p$ or a factor of $q$. When all prime factors of $q$ exceed $2CY$, $u$ must use $p$ alone among these. When $q$ is prime, $pq=n/(ga)>2CY$ for large $Y$, so $u$ uses exactly one of $p,q$. In both cases **one of the two factors** is $pfj$ with $f\mid a$, $j\mid g$. It lies in the union of bands in (1).

Dividing by $psj$ now gives
$$
\frac fs\in
\left[\frac{U}{2C(1+\epsilon)g},\,2CU\right]\cdot\{1,R\}.
$$
Because $R\le L\le2R$, (2) forces $f=s$. Property (1) forces $j=w_i$. This proves the assertion about all divisors in the two original bands, including any that came from the complementary side.

**Counting distinct outputs.** The part of $n/g$ supported on primes at most $K$ is exactly $a$. After removing it there are at most two choices for $p$. If $q$ is prime there are only two prime factors, and if $q$ has all prime factors above $2CY$ then $p$ is the unique prime below that cutoff. For each choice the condition on $ps$ determines $s$ uniquely by unshifted isolation. This bounds the overcount by two. Multiplying the two counts of choices gives $\gg h/(a(\log Y)^2)$, since $V\asymp Z/t$ and $st=a$. Summation in (2) gives $\gg hD(y)$ as claimed.

**Finishing the proof of §1.** For a representation of $b$ as a sum of nonzero generators, use their arguments as the list $z_i$. Choose the neighborhoods so small that membership in every interval is constant there and also constant for the reflected arguments. This is possible by the endpoint condition and uniform convergence of $n/y^2$ to $T$. For $T=\infty$ the complements eventually exceed every interval. Take $C$ large enough to cover all prescribed intervals at scale $Y$. Completeness leaves exactly the required vector. At least one nonzero generator exists whenever the list of intervals is nonempty. This also proves the asserted lower bound on the total count of hits.

## 4. Consequences for rectangular tables

For $N\le M$ let $A(N,M)$ count distinct values $ij$ with $1\le i\le N$, $1\le j\le M$. Write $A_r(N,M)$ for the count with exactly $r$ ordered cells. Let $N\to\infty$.

**Separated aspect ratios.** For every fixed $\epsilon>0$ and positive integer $r$,
$$
M\ge (1+\epsilon)N
\quad\Longrightarrow\quad
A_r(N,M)\asymp_{r,\epsilon} A(N,M)\asymp NM D(N).
$$
The upper bound is [boxUpper](JointProfiles.lean#L21057). For the lower bound choose $1/(1+\epsilon)<\theta<1$. In the construction of §3 take $Y=N$, $Z=M$, $x=NM$ and $h=(1-\theta)x$, increasing $\theta$ if needed to ensure $h<x/2$. Prescribe $r$ points in $(\theta,1)$ with neighborhoods contained in that interval. Each $d_i$ is a valid first coordinate and its partner exceeds $N$, since $n>\theta NM>N^2$. Any first coordinate must lie in $(\theta N,N]$. Taking $C>1/\theta$ leaves precisely the $r$ prescribed cells. This even locates the first coordinates in arbitrarily chosen fixed subintervals of $(\theta N,N)$ of positive relative length.

**Aspect ratios tending to one.** If $M/N\to1$, all odd counts together are $o(A(N,M))$. Each fixed even count $2r$ with $r\ge1$ retains positive lower proportion. Indeed the distinct values affected by the added columns are bounded by $H(NM,N,M)$. The thin-band estimate in §2 applies here to the global count by using Theorem 1 directly, with the lower endpoint of the enlarged strip at $Ne^{-\eta}$. Thus $H(NM,N,M)=o(N^2D(N))$. In the square only the $N$ diagonal squares have odd multiplicity. Use the [square-table estimate](JointProfiles.lean#L20251) to conclude. In particular, for a sequence of rectangles and a fixed odd $r$, positive lower proportion holds if and only if $\liminf M/N>1$.

**Several table sizes at once.** Fix $1=\lambda_0<\lambda_1<\cdots<\lambda_s$. For every fixed nonzero nondecreasing vector of nonnegative integers $(b_0,\ldots,b_s)$ with $b_0$ even, there are $\asymp N^2D(N)$ distinct integers whose ordered multiplicities in the tables $N\times\lfloor\lambda_jN\rfloor$ are simultaneously $b_j$. For an odd $b_0$ there are at most $N$.

To see this, fix $0<\rho<1$ and regard $\rho N^2$ as the desired product. Normalize coordinates by $N$. For $b_0/2$ pairs choose distinct normalized larger coordinates $v$ in $(\sqrt{\rho},1)$. For $b_j-b_{j-1}$ more pairs choose $v\in(\lambda_{j-1},\lambda_j)$. The normalized smaller coordinates should be near $\rho/v$. Apply the construction with both scales equal to $Y'=Z'=\sqrt{\rho}N$, product endpoint $x'=\rho N^2$, and target arguments $\sqrt{\rho}/v$. Take $h'=\eta x'$ for a sufficiently small fixed $\eta>0$. The strict inequalities persist throughout sufficiently small neighborhoods of the targets. Choose $C$ large enough to include all possible first and second coordinates in the last table, since every such coordinate lies between $(1-\eta)\rho N/\lambda_s$ and $\lambda_s N$. Each initial pair gives two cells and each later pair gives one new cell when its larger coordinate enters. There are no other cells. The upper bound follows from the last table. Odd initial multiplicity forces a square.

For example, a positive proportion of the distinct values in the last table have successive multiplicities $2,3,3,7$ at widths $N,\lfloor1.1N\rfloor,\lfloor1.2N\rfloor,2N$. All counts in this example concern the same integers.

## 5. Reproducing the example

The following Python code checks the finite counts in the introduction. It does not test the asymptotic estimates.

~~~python
from math import isqrt

y = 10_000
for ratio in (2, 3):
    x = ratio * y**2
    h = x // 10_000
    left, right = [0] * h, [0] * h
    for d in range(y + 1, 2*y + 1):
        target = left if d <= isqrt(2*y*y) else right
        for j in range(x % d, h, d):
            target[j] += 1
    total = [a+b for a,b in zip(left, right)]
    assert sum(total) == sum(x//d - (x-h)//d for d in range(y+1, 2*y+1))
    odd = [x-j for j, count in enumerate(total) if count % 2]
    if ratio == 2:
        assert odd == [200000000, 199996164, 199990000]
    print(x, h, h-total.count(0), total.count(1), len(odd),
          sum(a == b and a > 0 for a,b in zip(left, right)))

for width, goal in zip((100, 110, 120, 200), (2, 3, 3, 7)):
    cells = [(i, 9504//i) for i in range(1,101) if 9504%i == 0 and 9504//i <= width]
    assert len(cells) == goal
    print(width, cells)
~~~

No assertion is made for arbitrary shrinking divisor windows, for the limiting proportions, or for general product intervals shorter than the lower bound in §1.

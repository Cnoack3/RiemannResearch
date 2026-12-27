# Translated Mellin boxes and the limit of linear estimates

This note accompanies `RiemannResearch/Analysis/MellinCarrier.lean`. The weighted construction below is a paper argument. It does not settle the twin prime conjecture, with or without RH and GRH.

## The exact finite expression

Write $W_X=\mathbb P\cap[X,9X/8]$, $N_X=|W_X|$, $m=\max(6,\lceil(16X)^{1/12}\rceil)$, and $C_X=\#\{p\in W_X:p+2\in W_X\}$. For $e(x)=\exp(2\pi i x)$ and $\nu$ the law of the sum of twelve independent uniforms on $[-1,1]$, put $t=\pi X(c+u)/2$ and
$$
J_X(c)=\int\frac1m\sum_{h=0}^{m-1}
 \left(\sum_{p\in W_X} e(-h(p+2)/m)(p+2)^{-it}\right)
 \left(\sum_{q\in W_X} e(hq/m)q^{it}\right)d\nu(u).
$$
Expanding the two finite sums, the character average keeps precisely $q\equiv p+2\bmod m$. For $y=(\pi X/2)(\log q-\log(p+2))$, integration gives $\exp(icy)\operatorname{sinc}(y)^{12}$. This is the termwise character and box identity in the Lean file. When $c=13$ all frequencies are in $[\pi X/2,25\pi X/2]$.

For $X\ge16$ and $|q-(p+2)|=jm>0$, both endpoints are at most $5X/4$, hence $|y|\ge 6jm/5$. The proof uses
$$
(5/(6jm))^{12}\le \frac{1}{2m^{12}}\left(\frac1j-\frac1{j+1}\right).
$$
Summing both directions gives $|J_X(c)-C_X|\le N_X/m^{12}\le1/8$. Also $N_X\log X\le\theta(2X)\le 2X\log4\le16X$, so the error is at most $1/\log X$. Both bounds are uniform for arbitrary real $c$. The geometric grid $X_n=(17/16)^n$ captures every sufficiently large twin. A hit contributes at least $7/8$ in modulus. Without a hit the squared bound is summable on the grid. This proves the equivalence for any sequence $c_n$, including constant 13.

## A simultaneous obstruction for one-point estimates

Fix any deterministic collection $\mathcal F_k$ of at most $Y^A$ complex coefficient vectors on the integers in $[Y,4Y]$, with $Y=2^k$ and $|f(n)|\le1$. Collections may depend on the actual primes. There is a single weight $w(n)\in\{0,4\}$ for all positive integers such that $w(n)w(n+2)=0$ identically and, for every sufficiently large $k$,
$$
\sup_{f\in\mathcal F_k}\left|\sum_{Y\le p\le 4Y}(w(p)-1)f(p)\right|
\le K_A\sqrt{Y\log Y}.
$$

**Proof.** Take independent fair bits $B_n$ and put $w(n)=4B_n(1-B_{n+2})$. Then $\mathbb E w(n)=1$, while adjacent starts two apart cannot both survive. Partition the integers by the parity of $\lfloor n/2\rfloor$. Within each class the bit pairs are disjoint, so the centered summands are independent. For each real or imaginary component, the range length of a summand is at most four. There are at most $4Y$ terms. The two-sided Hoeffding inequality bounds the probability of exceeding $s$ in one component of one class by $2\exp(-s^2/(32Y))$. If the full complex sum has magnitude greater than $T$, one of the four real sums has magnitude greater than $T/4$. A union bound over the vectors gives
$$8Y^A\exp(-T^2/(512Y)).$$
Choose $T=\sqrt{512(A+3)Y\log Y}$. The exceptional probabilities sum over $k$, so almost surely only finitely many exceptions occur. This proves existence without a numerical trial.

For example take all interval cutoffs in this block, all Dirichlet characters or additive phases with moduli at most $Y^D$, both Mellin factors with $|t|\le Y^D$, and products of a fixed number of these phases, for any fixed $D$. A mesh $Y^{-3}$ in each real frequency uses polynomially many vectors. Differentiating a phase costs at most $\log(4Y+2)$ per term, so interpolation costs $O(Y^{-2}\log Y)$ per frequency. For log weights divide by $\log(4Y+2)$ first, then multiply the error by that factor. The block $[Y,4Y]$ contains every full window with $Y\le X<2Y$. One may take a countable intersection for all integer $D$.

Now insert $w$ in both prime sums. All true entries disappear. The same spacing bound, with $|w(p)w(q)|\le16$, gives
$$
\sup_{c\in\mathbb R}|J_X^{(w)}(c)|\le16N_X/m^{12}\le16/\log X.
$$
Thus the weighted squares sum on the geometric grid, despite simultaneous square-root accuracy in the linear data. A proof relying only on such error tolerances and valid for all these bounded weights cannot force divergence. These weights change diagonal norms and do not satisfy prime-specific Euler product identities. This construction is neither a counterexample to RH plus GRH implying twin primes nor an independence result. It identifies the information lost by substituting separate linear estimates for a signed mixed estimate.

## Remaining target

It suffices to force $|J_{X_n}(13)|>1/\log X_n$ for arbitrarily large $n$. Equivalently, a proof that the unweighted integrals cannot obey the no-hit envelope eventually would suffice. Neither a gap-two asymptotic nor any prescribed density of successful indices is needed.

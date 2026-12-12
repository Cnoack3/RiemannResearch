# What a verified height gives for the one-prime-sum criterion

The index is a positive integer $n$. The [finite prime test](PRIME_RUNS_FIXED_CONTOUR.md) assigns
$$
 j=4+v_2(v_2(n)+1),\quad H_n=n(1+\sqrt2/(v_2(n)+2)),\quad W_n=H_n/j.
$$
Let $S$ denote the indices where the Gaussian prime sum strictly exceeds the main term. This count concerns **indices of the prime test**. It is neither a count of off-line zeros nor an upper bound on the probability of RH failing.

## From low zeros to small slopes

Suppose every nontrivial zero with $0<\gamma<Y$ is on the critical line. For integers $j\ge4$ satisfying $2j+3/4\le Y^2$, each nontrivial zero in the finite trace has strictly negative rate. Indeed the on-line rate is $-\gamma^2/(4j)$. Above the checked range use
$$
 4j r_j(\rho)=2j+3/4-\gamma^2+(\beta-1)(4j+\beta+1)<0.
$$
For this fixed slope the normalized deficit tends to $1/2$ as the center tends to infinity. Thus after a finite prefix all slopes up to $3+e$ pass, whenever $2(3+e)+3/4\le Y^2$.

## Uniform counting

Write $m=2^e$. The remaining indices have $m\mid v_2(n)+1$, hence $2^{m-1}\mid n$. There exists a finite $A$ independent of the starting point such that
$$
 |S\cap [a,a+L)|\le A+1+\lfloor L/2^{m-1}\rfloor .
$$
The [prefix bound](Analysis/RunPrefixDensity.lean) and [verified-height transfer](Analysis/RunVerifiedHeight.lean) give a uniform asymptotic upper bound $2^{1-m}$, in the precise sense of an eventual bound $2^{1-m}+\varepsilon$ for every $\varepsilon>0$. The height check is an explicit premise.

**Paper sharpening.** The exact limiting fraction of indices with $j>3+e$ is $1/(2^m-1)$, uniformly in the starting point. For each $k\ge1$ the class $v_2(n)=km-1$ is a single residue class modulo $2^{km}$. The first $K$ classes have total fraction within $K/L$ of $\sum_{k=1}^K2^{-km}$. The remaining classes are contained in multiples of $2^{(K+1)m-1}$, contributing at most $2^{1-(K+1)m}+1/L$. Let $L$ and then $K$ tend to infinity. This computes the density of the possible support only. The same number is an upper bound for the upper Banach density of $S$.

## Published input and the limitation

D. J. Platt and T. S. Trudgian, [The Riemann hypothesis is true up to $3\cdot10^{12}$](https://doi.org/10.1112/blms.12460), *Bulletin of the London Mathematical Society* (2021), give the rigorous interval computation. See also the [author preprint](https://arxiv.org/abs/2004.09765). Taking $Y=3\cdot10^{12}$ permits
$$
 e=4{,}499{,}999{,}999{,}999{,}999{,}999{,}999{,}996
   =45\cdot10^{23}-4.
$$
The budget has slack $5/4$. The formal theorem keeps the double power symbolic and takes the published zero check as an argument. It does not replay the interval computation or give a practical starting index.

This very small fixed bound comes partly from the chosen schedule. If RH fails, the lower frequency from one off-line zero is positive but depends on its detecting progression. Nothing forces it above this fixed upper bound. For an RH proof the arithmetic estimate must exclude a fixed obstruction however sparse its progression is.

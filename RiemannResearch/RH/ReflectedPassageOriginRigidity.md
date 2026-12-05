# The origin of the reflected prime passage sheet detects horizontal displacement

**Status.** This is a written analytic proof of a growth identity and an RH equivalence for the original row-major prime array. The links below identify the Lean definitions and ingredients. The [single-endpoint bound](../Analysis/ReflectedPassageOrigin.lean) and the [PNT selection of a visible row](../Analysis/ReflectedPassagePrimeRows.lean) now give a Lean proof of the cofinal boundedness criterion. The Lean normalization is $P_n/\sqrt m$ with threshold $\sqrt2$. The normalization in this note is $P_n/\sqrt{2m}$ with threshold 1. The [cumulative maximum theorem](../Analysis/ReflectedPassageGrowth.lean) proves the exact growth identity in the normalization of this note, for any diverging row schedule and the log of the last included prime. The [strip and subpower equivalences](../Analysis/ReflectedPassageSubpower.lean) use the first omitted prime. Weighted tests in this note are analytic. The upper estimate that would establish RH remains open.

## The sheet observable

Write $\xi(s)=\tfrac12 s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ with its entire continuation, and $\Xi(z)=\xi(\tfrac12+iz)$. Use the finite set $\mathcal Z_T$ of all zeros $\rho=\beta+i\gamma$ of $\xi$ with $0<\gamma\le T$. These are exactly the nontrivial zeta zeros at those heights. The corresponding zero of $\Xi$ is $z=\gamma-i(\beta-\tfrac12)$, which is real precisely when $\beta=\tfrac12$. Write $d_\rho=|\beta-\tfrac12|$ and $\Delta_*=\sup_{\gamma>0}d_\rho$ over all such zeros. Analytic multiplicity does not change a maximum.

For $n\ge1$ put $m=n^3$, $Q_n=p_{3nm}$ with $p_1=2$, and $C_n=\sqrt{2m}$. Place the first $3nm$ primes in increasing order in $n$ rows of $3m$ cells on $[-1,2]$. Each cell has width $1/m$. In the reflected view its increment is $\sqrt{2/m}\cosh(d_\rho\log p)\cos(\gamma\log p)$. Linearly interpolate within each cell. Let $P_n(\rho)$ be the maximum passage reward on $[0,1]$ in the prescribed row order, with nondecreasing switching times. The centered sheet at its spatial origin is $S_n(\rho;0,0)=n^{1/6}(P_n(\rho)-2\sqrt n)$. Thus the observable below uses one value of the existing sheet.

For any integer schedule $n=n(T)\to\infty$, including $n(T)=\lfloor(\log\log T)^{1/5}\rfloor$ at large $T$, define
$$
M(T)=\max\left(\{1\}\cup
\left\{\frac{2\sqrt n+n^{-1/6}S_n(\rho;0,0)}{C_n}\,\middle|\,\rho\in\mathcal Z_T\right\}\right).
$$
The schedule is fixed across all labels of a prefix. The number $1$ covers empty prefixes and makes the logarithm well-defined.

**Growth identity.**
$$
\lim_{T\to\infty}\frac{\log M(T)}{\log Q_{n(T)}}=\Delta_* .
$$

## Why one fixed zero survives the maximum

Every cell slope divided by $C_n$ equals $\cosh(d_\rho\log p)\cos(\gamma\log p)\le p^{d_\rho}\le Q_n^{d_\rho}$. A path spends a total of one time unit across its rows. Integrating the slope bound gives $P_n(\rho)/C_n\le Q_n^{d_\rho}$. In particular **every critical-line zero obeys the exact cap $P_n(\rho)/C_n\le1$ for every $n$**, even when all its phases are coherent.

Fix $\rho$ of positive height. Set $Q=Q_n$, $a=e^{-\pi/(3\gamma)}$ and
$$
X=\exp\!\left(\frac{2\pi}{\gamma}\left\lfloor\frac{\gamma\log Q}{2\pi}\right\rfloor\right).
$$
Then $e^{-2\pi/\gamma}Q<X\le Q$. Throughout the band $aX<p\le X$, the phase $\gamma\log p$ lies within $\pi/3$ of the multiple of $2\pi$ at $X$, so its cosine is at least $1/2$. For fixed $\gamma$, the prime number theorem gives
$$
\pi(X)-\pi(aX)\sim(1-a)X/\log X\gg_\gamma Q/\log Q\sim 3nm.
$$
Here $X\to\infty$, $a$ is fixed, and $\pi(Q)=3nm$. In particular there are at least $6m$ consecutive prime indices in the band for every sufficiently large $n$. Starting from the first index in the band, skip at most $3m-1$ indices to reach a row boundary. The following $3m$ indices fit entirely in the band.

Use this row for the whole interval $[0,1]$. Switch through earlier rows at time $0$ and later rows at time $1$. This admissible path works in either traversal order. Its normalized slope throughout the interval is at least $p^{d_\rho}/4$ since $\cosh(d_\rho\log p)\ge p^{d_\rho}/2$. Consequently
$$
\tfrac14 e^{-7\pi d_\rho/(3\gamma)} Q_n^{d_\rho}
\ \le\ P_n(\rho)/C_n\ \le\ Q_n^{d_\rho}
$$
eventually for this fixed zero. The threshold in $n$ can depend on $\rho$. No uniformity in the ordinate is needed.

The upper bound holds for every label, so $M(T)\le Q_{n(T)}^{\Delta_*}$. Each fixed zero belongs to every prefix past its height and eventually satisfies the lower bound along the schedule. Taking logarithms gives a lower limit at least $d_\rho$. Taking the supremum over the fixed zeros gives the claimed identity without assuming that the supremum is attained.

## Equivalent upper estimates

Each of the following statements is equivalent to RH.

- $M(T)=1$ for all sufficiently large $T$.
- There is a finite constant $B$ with $M(T)\le B$ at arbitrarily large heights.
- For each $\varepsilon>0$ there are arbitrarily large $T$ with $M(T)\le Q_{n(T)}^\varepsilon$.

RH gives the exact cap whenever $n(T)\ge1$. For the converse, the weakest listed estimate and the growth identity give $\Delta_*=0$. Conjugation sends each negative-height zero to a positive-height zero with the same real part. The functional equation also reflects $\beta$ to $1-\beta$ at a fixed height, explaining the even reflected amplitude. There are no real zeta zeros in $0<\beta<1$, since the alternating eta series is positive there and $1-2^{1-\beta}<0$. This exhausts the zeros of $\xi$.

The open task is to prove one of these upper estimates independently for the actual reflected sheets. Uniform occurrence sampling can give a single fixed exceptional label weight tending to zero. A dyadic window eventually discards it. The usual Airy weak limit supplies no bound for the maximum used here. The argument also makes no claim about simplicity.

## A single rate under the original sampling law

Keep the original array, slow clock and uniform draw from all $N(T)$ positive-height occurrences through $T$. Write $R^P=P_n^P/\sqrt{2m}$ and $R^O=P_n^O/\sqrt{2m}$ for the normalized reflected and orbit rewards at the origin. Always $R^O\le1$. For the 1-Lipschitz function $f(x)=(x-1)_+$,
$
N(T)W_1(\operatorname{Law}R^P,\operatorname{Law}R^O)\ \ge\ N(T)\mathbb E f(R^P)
=\sum_{0<\gamma\le T}m_\rho\,(R^P(\rho)-1)_+\ \ge\ M(T)-1.
$
Here $W_1$ is the first Wasserstein distance on the real line and $M(T)$ is the capped prefix maximum defined above. The first inequality follows from $f(R^O)=0$ and $|f(u)-f(v)|\le|u-v|$ in every coupling. On RH the rewards coincide for every occurrence, making all three nonnegative quantities zero. A fixed off-line zero makes the last quantity tend to infinity. **A bounded total excess along an unbounded sequence is equivalent to RH.** So is a cofinal $O(1/N(T))$ bound for the distance between the normalized laws. In the centered sheet coordinates the required rate is $O(n^{5/3}/N(T))$ by affine scaling. More generally, for each positive $a$, an upper bound $O_a(Q_n^a)$ for the total excess at arbitrarily large $T$ suffices, by the maximum growth identity. These estimates concern the two finite fields before taking their common Airy limit. At the level of a probability law the factor $1/N(T)$ is the mass of a single occurrence.

## A bounded test that retains individual labels

Let $w(\gamma)=(1+\gamma^2)^{-1}$, let $m_\rho$ be the analytic order, and normalize the prefix weights $m_\rho w(\gamma)$ by their sum $Z_T$ for nonempty prefixes. The total $Z=\lim Z_T$ is positive and finite, since the number of occurrences through $H$ is $O(H\log H)$ and the mass of the block $(2^j,2^{j+1}]$ is $O((j+1)2^{-j})$. Set $h(v)=\min(1,\max(0,v-1))$. The cap gives $h(P_n/C_n)=0$ at every critical zero. For each fixed off-line zero the lower bound gives $h(P_n/C_n)=1$ eventually. Extend each prefix test by zero beyond its cutoff. Dominated convergence against the fixed summable weights yields
$$
\lim_{T\to\infty}\frac1{Z_T}\sum_{\rho\in\mathcal Z_T}
m_\rho w(\gamma)\,h(P_{n(T)}(\rho)/C_{n(T)})
=\frac1Z\sum_{\gamma>0,\,\beta\ne1/2}m_\rho w(\gamma).
$$
Vanishing of this bounded Lipschitz test is another RH-equivalent upper estimate. Its law weights fixed labels positively in the limit. Establishing vanishing under this weighting remains open.

## Sources and verification scope

- [The completed ξ function](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/RH/WeilExplicitFormula/WeilEF/Effective.lean#L529), [positive-height cutoff and analytic multiplicities](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/ActualZeroOrdinate.lean#L28), and [the positive-height reduction to RH](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/MontgomeryFejerCertificate.lean#L152).
- [Ordered primes](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/ConsecutiveRatioGapDecoder.lean#L21) use zero-based indices. [The shared array](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/SharedPrimeArrayBounds.lean#L27) defines the three amplitudes, [interpolated rows](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/SharedPrimeArrayBounds.lean#L87) and [centered field](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/SharedPrimeArrayBounds.lean#L135). The [cut simplex](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/Analysis/PrimePhaseDirectedPassage.lean#L35) permits coincident switches.
- [Prime-counting asymptotic](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/NumberTheory/PrimeNumberTheorem/Consequences.lean#L806), [asymptotic for the indexed prime](https://github.com/Cnoack3/RiemannResearch/blob/1e1e536d7134027b796ef451c86a6876596e2aea/RiemannResearch/NumberTheory/PrimeNumberTheorem/Consequences.lean#L971), and [MIT lecture notes on the prime number theorem](https://math.mit.edu/classes/18.785/2025/LectureNotes16.pdf).

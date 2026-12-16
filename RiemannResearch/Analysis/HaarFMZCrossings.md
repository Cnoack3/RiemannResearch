# Preserving one oscillation

Use the dyadic sum $B$ from [the first shift argument](HaarFMZShift.md). No bounded-height calculation or tensor comparison enters the proof.

**Unconditional paper theorem.** Put $H(M)=B(M)-M\log 2+c\sqrt M$, $c=3\sqrt 2-4$. For every $\varepsilon>0$ there is $b>0$ such that for all sufficiently large real $X$, the interval

$$
[X,\,X(\log X)^{1/2+\varepsilon}]
$$

contains integers with $H(M)>b\sqrt M$ and others with $H(M)<-b\sqrt M$. Hence it contains an integer with $|H(M)|=o(1)$ as $X\to\infty$. The same conclusions hold for the dyadic ordinate energy, with a possibly smaller $b$.

## Grouping separated frequencies

We use $F,L,\ell$ from [the first shift argument](HaarFMZShift.md). Its nontrivial exponents are $z_j=\delta_j+\mathrm i\lambda_j$ with $|\delta_j|\le1/2$. Fix $\pi<d<2\pi(1/2+\varepsilon)$, and set $a=\ell^{-2}$, $D=d/a$. Consider a finite conjugation-symmetric set of exponents with frequencies mutually separated by $D$ and $|\lambda_j|\ge KD$, where $K$ is a sufficiently large fixed integer.

There is a probability on $[0,2a]$ with zero exponential moments at every one of these exponents. On $[-1,1]$ take $w(t)=\frac\pi4\cos(\pi t/2)$ with transform

$$
W_0(z)=\int_{-1}^{1}w(t)e^{zt}\,\mathrm{d}t=\frac{\pi^2\cosh z}{\pi^2+4z^2}
$$

by removable continuation. Solve $Ma'=-b'$ with $M_{jk}=W_0(az_j-\mathrm ia\lambda_k)$ and $b'_j=W_0(az_j)$. The diagonal is at least 1. Since $|\cosh(u+\mathrm iv)|\le\cosh u$ and $|\pi^2+4z^2|\ge4|z|^2-\pi^2$, the off-diagonal absolute column sums are at most

$$
2\cosh(a/2)\sum_{n\ge1}\frac{\pi^2}{4n^2d^2-\pi^2}\le q<1
$$

for all large $X$. Indeed $d>\pi$ and $2\sum_{n\ge1}(4n^2-1)^{-1}=1$ by telescoping. The same bound with $n\ge K$ controls $\|b'\|_1$, so choose $K$ large enough that $\|b'\|_1<(1-q)/2$. A Neumann series gives $\|a'\|_1<1/2$. Uniqueness and symmetry make

$$
w(t)\left(1+\sum_k a'_k e^{-\mathrm ia\lambda_k t}\right)
$$

real and nonnegative with positive integral. Normalize and take the image by $t\mapsto a(t+1)$. The linear system gives exactly the required vanishing.

## The mode to preserve

Of the zeros with least positive ordinate $\gamma_*$ choose one with maximal real part, and put $z_*=\rho_*-1/2$. Its real part is nonnegative by reflection. Its coefficient in $F$ is nonzero by [the dyadic kernel](HaarFMZIndependent.md), collecting multiplicity. The second family has strictly negative real part. We retain this pair with its multiplicity.

## Small frequencies

Except for all copies of $z_*$ and its conjugate, cancel every pair with $0<\lambda_j<KD$. For each pair take the probability on $\{0,h_j\}$ with $h_j=\pi/\lambda_j$ and moment

$$
\frac{e^{\delta_j h_j}+e^{z h_j}}{1+e^{\delta_j h_j}}.
$$

At $z=z_*$ this cannot vanish. The second family has strictly smaller real part. In the first family equality of real parts would require $\gamma_*/\lambda_j$ to be an odd integer for cancellation, possible only at the excluded pair. For large $\lambda_j$ the modulus is at least $\cos(\gamma_* h_j/2)$ by projecting onto the midpoint direction. Since $\sum_j\lambda_j^{-2}<\infty$, the product stays bounded away from zero. The support lengths sum to $O((\log(KD))^2)=o(\ell)$ by the zero count.

## Growing modes

Group only the positive frequencies $KD\le\lambda_j\le L$ with $\delta_j>0$, necessarily from the first family. In increasing order assign each to a class separated by $D$, opening a new class only when needed. The Riemann–von Mangoldt formula \[5\]

$$
N(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}+O(\log(t+2))
$$

bounds the count in any interval of length $D$ here by $(D/(2\pi)+O(1))\ell$. Reflection halves that upper bound for $\delta_j>0$. At each step only classes with a member in the preceding length $D$ are unavailable. We need at most $J\le(D/(4\pi)+O(1))\ell$ classes. Add each class’s conjugates and apply the separated-class argument. The total support cost is $2aJ\le(d/(2\pi)+o(1))\ell$. Each factor at $z_*$ has modulus at least $\cos(a\gamma_*)$. Their product has lower bound tending to 1 as $Ja^2=O(a\ell)=o(1)$.

## Convolution and crossing

Convolve these laws and $\lceil L\rceil$ uniforms on $[0,8/L]$ to form $V$. The uniforms preserve $z_*$ up to a modulus factor at least $\cos(4\gamma_*/L)^{\lceil L\rceil}\to1$. The remaining growing frequencies above $L$ cost $O(e^{L/2+O(\ell)}3^{-L})=o(1)$ by [the first shift argument](HaarFMZShift.md). All uncanceled non-growing terms except the retained pair are $o(1)$ by absolute summability above $KD$ and trivial-zero decay. Uniformly for $0\le u\le2\pi/\gamma_*$, therefore,

$$
\mathbb{E} F(L+u+V)=2\Re(A_L e^{z_*u})+o(1),\qquad
|A_L|\gg e^{L\Re z_*}\ge1,
$$

where $A_L$ is the retained coefficient times $e^{Lz_*}\mathbb{E} e^{z_* V}$. Vary $u$ over this full period. Both strict signs occur with a fixed margin in the average, hence at points of its support. Total displacement is at most $(d/(2\pi)+o(1))\ell$, with room for rounding. The rounding and prime-power estimates in [the first shift argument](HaarFMZShift.md) transfer both signs to $H(M)/\sqrt M$.

Finally let $J(k)=\sum_{k<p\le2k}w(p)=\log2+o(1)$ by partial summation and the prime number theorem, using $w(p)=(p-1)\log p/p^2$. Then $B(M+1)-B(M)=J(2M)+J(2M+1)-J(M)=\log2+o(1)$. Thus adjacent $H$ values differ by $o(1)$, proving the crossing claim. This controls selected scales only.

[5] E. Hasanalizade, Q. Shen and P.-J. Wong, [Counting zeros of the Riemann zeta function](https://arxiv.org/abs/2107.06506).

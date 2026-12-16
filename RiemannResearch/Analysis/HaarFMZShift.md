# A good scale in every long enough interval

Use the notation of sections 4 and 5 of [the independent prime tests](HaarFMZIndependent.md). The sum is

$
B(M)=\sum_{k=M}^{2M-1}\sum_{k<p\le2k}\frac{(p-1)\log p}{p^2}.
$

**Unconditional paper theorem.** Let $A>0$ and $c=3\sqrt 2-4$. For each sufficiently large real $X$ there is an integer $M\ge X$ satisfying

$$
\log(M/X)\le\tfrac{1}{8}(\log\log X)^2+O_A(\log\log X),\qquad
|B(M)-M\log 2+c\sqrt M|\ll_A\frac{\sqrt M}{(\log M)^A}.
$$

The same $M$ works for the dyadic ordinate energy of section 4. This uses no verification of zeros up to any prescribed height. The conclusion selects one scale in the interval.

## Finite cancellation

A real sum $\sum_j\Re(c_j e^{z_j u})$, with $\Im z_j>0$, has a zero in $[0,\sum_j\pi/\Im z_j]$. Indeed, for one mode put $h=\pi/\Im z$ and $w=e^{h\Re z}$. Then $w+e^{hz}=0$. The operator $g(u)\mapsto wg(u)+g(u+h)$ kills that mode, preserving the other frequencies. Successive application gives zero as a positive combination of samples in the interval. Continuity gives a zero. The finite step is [proved in Lean](HaarFMZShift.lean) as `zero_sample`. The analytic application below is a paper proof.

## Smoothing the other frequencies

Write $L=\log X$, $\ell=\log L$ and $F(t)=e^{-t/2}(Q(e^t)-e^t\log2)+c$. Section 5 expands $F$ in exponentials with exponents $\rho-1/2$ and $(\rho-1)/2$, plus $O(e^{-3t/2})$ from trivial zeros. Both coefficient series are absolutely summable by quadratic decay and the classical zero count.

Let $V$ be the sum of $\lceil L\rceil$ uniforms on $[0,8/L]$ and $\lceil(A+1)\ell/\log 2\rceil$ uniforms on $[0,8/\gamma_*]$, all independent. Here $\gamma_*>0$ is the least positive ordinate. For a uniform on $[0,d]$, the multiplier is $(e^{dz}-1)/(dz)$. For $\Re z\le0$ each long uniform contributes at most $1/2$ in modulus, since $|\Im z|\ge\gamma_*/2$. Their combined contribution to $\mathbb{E} F(L+u+V)$ is $O_A(L^{-A-1})$.

For $\Re z>0$ and $|\gamma|>L$, each short uniform contributes at most $(1+e^{4/L})/8\le1/3$. Thus for $0\le u\le\ell^2$ the total of these modes is $O_A(e^{L/2+O_A(\ell^2)}3^{-L})$. The remaining conjugate pairs form a finite real sum. Its cost in the preceding lemma is

$$
\sum_{\beta>1/2,\ 0<\gamma\le L}\frac{\pi}{\gamma}
\le\frac{\pi}{2}\sum_{0<\gamma\le L}\frac1{\gamma}
=\tfrac{1}{8}\ell^2+O(\ell)
$$

by reflection and partial summation of $N(T)=(T/(2\pi))\log T+O(T)$.

## Returning to integers

At the resulting $u$, the average of $F$ is $O_A(L^{-A-1})$. By continuity that value is attained for some shift $v$ between 0 and $\sup V=O_A(\ell)$. Round $e^{L+u+v}$ up to $M$. The change in $Q$ is $O(1)$ by Lipschitz continuity and Chebyshev. The loss $Q(M)-B(M)$ is $O(M^{1/3}\log M+1)$ by section 4. Both costs fit the stated error since $\log M\sim L$. The ordinate version follows from `blockEnergy_bound`. This supplies unbounded successful scales. The eventual upper bound for **every** sufficiently large scale remains open.

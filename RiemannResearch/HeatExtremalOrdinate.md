# The second-order heat limit detects the lowest extremal ordinate

**Paper theorem, 12 December 2026.** The finite prime-power observations below determine whether any zero attains the supremum of the real parts. If one does, they recover the least absolute ordinate there. This works on the critical line as well. It does not establish criticality.

## Observations

Take either zeta or a fixed primitive nonprincipal character $\chi$. Assume the set of nontrivial zeros is nonempty. Let $\beta_*$ be the supremum of their real parts and $D=\beta_*-1/2\ge0$ by reflection. Write
$$
 c_\zeta(r)=1,\quad c_\chi(r)=\Re\chi(r),\qquad
 \delta_\zeta=1,\quad\delta_\chi=0 .
$$
Let $\tau_F=1$ for an even nonprincipal character and zero otherwise. It counts the trivial zero at the origin.

For integers $j\to\infty$, assume $H=H(j)\ge j$ and $j\log(2j)/H\to0$. For example, $j=k^2,H=k^4$ works. Use $1\le m\le j$, $n=mH$, and put
$$
 \Phi_j(s)=s+\frac{s^2}{4j},\qquad a_j=\Phi_j(1/2),\qquad
 g_{j,n}(v)=\sqrt{\frac j{\pi n}}e^{-j(v-n)^2/n}.
$$
Measure
$$
 C_{j,m}=e^{-a_j n}\left(
 \delta_F e^{n\Phi_j(1)}
 -\sum_{2\le r\le e^{2n}}\Lambda(r)c_F(r)g_{j,n}(\log r)
 -\tau_F\right),\qquad
 A_j^\circ=\max_{1\le m\le j}\frac{\log([C_{j,m}]_++e^{-n/8})}{n}.
$$
All powers count, with $c_\chi(p^r)=\Re(\chi(p)^r)$. The minus sign on $\tau_F$ removes the contribution of the trivial zero. A floor of 1 would hide the negative rate on RH.

## The two limits

We have $A_j^\circ\to D$. If $\beta_*$ is attained, let $g$ be the smallest absolute ordinate of a zero with real part $\beta_*$. Then
$$
 \boxed{\lim_{j\to\infty}4j(D-A_j^\circ)=
 \begin{cases}
 g^2+1/4-\beta_*^2,&\text{if the supremum is attained},\\
 +\infty,&\text{otherwise}.
 \end{cases}}
$$
In particular, on RH the limit of $-4j A_j^\circ$ is the square of the first positive zeta ordinate. For a character satisfying criticality the analogous answer can be zero if there is a central zero.

**Proof.** Use the Gaussian contour and finite disk lemma of the companion heat test. To make the inputs precise, let $\mathcal Z_F$ contain all signed nontrivial zeros with multiplicity, taking the disjoint union for $\chi,\bar\chi$ in the character case. Take $b_\zeta=1,b_\chi=1/2$. The Gaussian inversion on $\Re s=2$ shifted to $-1/2$ gives the exact identity
$$
 C_{j,m}=b_F\sum_{\rho\in\mathcal Z_F}e^{n(\Phi_j(\rho)-a_j)}
 +e^{-a_jn}(W_{j,m}-I_{j,m}),
$$
where $W$ is the omitted prime-power tail and $I$ is the left-edge integral of the negative logarithmic derivative (averaged with its conjugate-character counterpart for $\chi$), times $e^{n\Phi_j(s)}ds/(2\pi i)$. The $-\tau_F$ residue in the full sum cancels exactly. The functional equation gives $e^{-a_jn}I=O_F(e^{-n})$ since $n/j\ge1$. For $v>2n$, $2v-j(v-n)^2/n\le(4-j)n$ when $j\ge4$. Thus
$$
 |W|\le\sqrt{j/(\pi n)}e^{(4-j)n}\sum_{r\ge2}\Lambda(r)r^{-2}.
$$
For $|\gamma|>2\sqrt j$, $\Re\Phi_j(\rho)-a_j\le-1/4-\gamma^2/(64j)$. Since the unit-interval zero count is $O_F(\log(2+|\gamma|))$, the discarded zero tail costs $O_F(e^{-n/4})$.

Retain the multiset $\mathcal C_j$ with $|\gamma|\le2\sqrt j$, including both signs for both cases. Set
$$
 N_j=|\mathcal C_j|,\quad z_\rho=e^{H(\Phi_j(\rho)-a_j)},\quad
 d_j=\max_{\rho\in\mathcal C_j}(\Re\Phi_j(\rho)-a_j).
$$
Eventually $1\le8N_j\le j$ and
$$
 C_{j,m}=b_F\Re\sum_{\rho\in\mathcal C_j}z_\rho^m+O_F(e^{-n/4})
$$
uniformly in $m$. The error is at most $e^{-n/8}$ eventually. Every fixed zero eventually occurs and has exponent tending to $\beta-1/2$, while $d_j\le D+3/(16j)$. Hence $d_j\to D$ and $d_j\ge-1/8$ eventually.

The finite disk lemma states that for $N$ points of modulus at most one with at least one of modulus one, some $1\le m\le8N$ gives real power sum greater than $1/4$. Apply it to $z_\rho e^{-Hd_j}$. At that index the quantity inside the logarithm exceeds $(b_F/4)e^{nd_j}$. For every index it is at most $b_FN_j e^{nd_j}+2e^{-n/8}\le(b_FN_j+2)e^{nd_j}$. Therefore
$$
 d_j-\frac{\log(4/b_F)}H\le A_j^\circ
 \le d_j+\frac{\log(b_FN_j+2)}H .
$$
Both errors are $o(1/j)$, which proves the first limit.

The decisive equality is
$$
 4j(D-d_j)=\min_{\rho\in\mathcal C_j}
 \{4j(\beta_*-\beta)+\gamma^2+1/4-\beta^2\}.
$$
Each candidate is at least $\gamma^2-3/4$. Below any fixed bound only a fixed finite set of zeros can compete. Each of these with $\beta<\beta_*$ eventually exceeds the bound. If the supremum is attained, choose the bound above $g^2+1/4-\beta_*^2$. The minimum eventually equals this number. Otherwise it tends to infinity. Combining with the comparison proves the second limit.

## Multiplicity at the detected ordinate

In the attained case put $q_j=D-(g^2+1/4-\beta_*^2)/(4j)$. The same finite-set argument gives a fixed positive gap between the minimizing value and every other distinct value of the displayed cost for all large $j$. Thus the other normalized contributions are at most $O_F(N_j e^{-cH/j})=o(1)$ for some $c>0$. Conjugation gives, uniformly in the block,
$$
 e^{-mHq_j}C_{j,m}=M\cos(m\theta_j)+o(1),\quad
 \theta_j=H\Im\Phi_j(\beta_*+ig),
$$
where $M=b_F\#\{\rho\in\mathcal Z_F:\beta=\beta_*,\ |\gamma|=g\}$. If $g=0$ the cosine is 1. Otherwise pigeonholing the $j+1$ multiples $0,\theta_j,\ldots,j\theta_j$ modulo $2\pi$ produces some $1\le m\le j$ within $2\pi/j$ of a complete turn modulo $2\pi$. Hence
$$
 \lim_{j\to\infty}\max_{1\le m\le j} e^{-mHq_j} C_{j,m}=M .
$$
For zeta this gives twice the multiplicity at the positive ordinate. For a complex character it gives the sum of multiplicities at the two signed ordinates, counted just once at zero. This formula uses the exact limiting parameters. It gives no numerical stability guarantee if estimates of those parameters are substituted.

## Readouts using only finite observations

Neither limiting parameter has to be inserted into an estimator. When both scales are available, take
$$
 G_j=8j(A_{2j}^\circ-A_j^\circ)+(1/2+A_j^\circ)^2-1/4 .
$$
If the supremum is attained, the preceding expansion gives $G_j\to g^2$. Otherwise a maximizing zero $\rho_j$ for $d_j$ escapes every bounded height, since $\beta_j\to\beta_*$ and each bounded set contains only finitely many zeros. That same zero is available at scale $2j$. Consequently
$$
 8j(d_{2j}-d_j)\ge\gamma_j^2+1/4-\beta_j^2\longrightarrow+\infty .
$$
The $o(1/j)$ errors do not affect this conclusion.

For multiplicity, take $L=\lfloor j^{1/4}\rfloor$ and let $\widehat A_j$ be the maximum defining $A_j^\circ$ restricted to multiples of $L$. Apply the disk lemma to $(z_\rho e^{-Hd_j})^L$. Since $8N_j L\le j$ eventually, the detecting index still lies in the block. Every tested index now satisfies $m\ge L$, so the same two bounds give $H|\widehat A_j-d_j|=O_F(\log(2j)/L)$. For $m\le\lfloor\sqrt L\rfloor$ the error in the exponent is uniformly $o(1)$. The cosine argument on this shorter growing block proves, in the attained case,
$$
 \boxed{\lim_{j\to\infty}\max_{1\le m\le\lfloor\sqrt L\rfloor}
 e^{-mH\widehat A_j}C_{j,m}=M.}
$$
These are exact finite formulas. Precision loss in the original cancellation of the prime main term remains a separate numerical issue.

The contour estimates and finite disk proof are detailed in the companion heat test, sections 3–4. The latter uses the finite modulation argument of Kadiri, Ng and Wong, [The least prime ideal in the Chebotarev density theorem](https://arxiv.org/abs/1902.08640), theorem 2.2, with the constant proved separately in the companion note.

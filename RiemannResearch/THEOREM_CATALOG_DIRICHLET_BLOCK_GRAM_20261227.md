# TP-06 · Dirichlet and shifted-prime Gram matrices

[DirichletBlockGram.lean](Analysis/DirichletBlockGram.lean) in
`RiemannResearch.Analysis.DirichletBlockGram`.
This develops Mixed papers 4325 and 4394. **TP-06 stays open.**

## Two endpoint readings at linear level

Assume Dirichlet GRH as in the repository. This includes RH at level one.
For a natural $X\ge3$ take the least even $q\ge X+2$, and put
$I=(X,2X+2]\cap\mathbb N$. Use the contour exhaustion of
[DirichletContourReadout](Analysis/DirichletContourReadout.lean).
The input for character $\chi$ at stage j is the single difference

$$
Z_j(\chi)=\operatorname{read}_\chi(2X+2,j)-\operatorname{read}_\chi(X,j).
$$

Each read includes its signed zero sum with multiplicities, principal
correction and vertical integral. The j parameter indexes the chosen
exhaustion for each character. There is no common explicit height bound
in this theorem.

1. The level is $X+2$ or $X+3$. All primes in I are units modulo q
   since a prime greater than X dividing q would have to equal the even
   number q. The residues of the whole interval are distinct.
2. Telescoping the existing site limits gives
   $Z_j(\chi)\to\sum_{n\in I}\chi(n)\Lambda(n)$. At every unit n in I,
   character inversion yields

   $$
   R_j(n)=\varphi(q)^{-1}\sum_\chi\overline{\chi(n)} Z_j(\chi)
      \longrightarrow\Lambda(n).
   $$

3. Set the bit to one precisely at units with
   $\Re R_j(n)>3\log(n)/4$. A prime has $\Lambda(n)=\log n$.
   Any composite has $\Lambda(n)\le(\log n)/2$, including all proper
   powers. A strict error below $(\log n)/4$ suffices. For each block,
   all the bits are eventually correct simultaneously. The quarter-log
   margin cannot be increased at this threshold, as a square and a
   prime are both at that distance from it.
4. Let $U_r(n)$ be this bit at $n+r$ for $r=0,1,2$ and $X<n\le2X$.
   The full matrix of inner products of these three columns eventually
   equals the matrix for the corresponding prime indicators. In particular
   the $(0,2)$ entry counts exactly the twin starts in $(X,2X]$, including
   any whose second prime lies outside the block.

### Verification scope

* `level_bounds`, `prime_unit`, `distinct`, `telescope`, `inversion`
  and `composite_bound` are unconditional. `stable_bit` is a
  deterministic perturbation result.
* `block_limit`, `recovery_limit`, `bit_limit`, `simultaneous`
  and `gram_rigidity` use Dirichlet GRH. All hold on each fixed
  block, with no cofinal positivity input.
* `attained` and `strict_iff_twins` connect the result to
  [TwinJointGram](Analysis/TwinJointGram.lean). With $a,b$ the two
  actual prime columns and $z=U_0+U_2$, the previously established
  identity is

  $$
  S_X(z)+\|z-a-b\|_2^2=2\langle a,b\rangle .
  $$

  The squared error now vanishes eventually for this explicit nonlinear
  decoding. This realizes the optimal surplus even on empty blocks, where
  its value is zero. No claim about an unthresholded linear span is needed.
  Positivity for arbitrarily large X is equivalent to TP-06.

## A pure zero Gram at height one (paper proof under Dirichlet GRH)

This variant trades the linear conductor for a larger prime conductor.
It does not use the vertical integral. It is a different reading from
the Lean contour construction above.

Write $L=\log X$, $R=3L/8-2$, $M=\lfloor X^{7/4}\rfloor$, for X large.
By Bertrand take a prime $2M<Q<4M$. Use **all odd characters** modulo
Q. They are primitive since Q is prime. Set

$$
H(t)=\frac{\cos^2(R\sqrt{t^2-1})}{\cosh^2 R}\,
       \left(\frac{\sin t}{t}\right)^4,\qquad
B(u)=\frac{1}{2\pi}\int_{\mathbb R} H(t)e^{-iut}\,dt.
$$

The value at zero is continuous. The cosine series contains only even
powers of the square root. Thus H is entire. For real t it is nonnegative.
Use the two sample positions $0,L$ in the Dirichlet-zero Gram matrix.
Its entry at $(L,0)$, retaining multiplicities, is

$$
Z_\chi=\sum_{|\gamma|\le1} m_\chi(\gamma) H(\gamma) X^{i\gamma}.
$$

Each summand of the matrix is a nonnegative multiple of the outer product
of $(1,X^{i\gamma})$ with itself. Let $W_\chi$ be the untruncated entry.

### Band and tail estimates

For $z=x+iy$, the inequality $|z^2-1|\le |z|^2+1$ implies
$|\Im\sqrt{z^2-1}|\le\sqrt{1+y^2}\le1+|y|$. It follows that

$$
|H(z)|\ll e^{(2R+4)|y|}(1+|z|)^{-4}.
$$

Moving the Fourier integral to the horizontal line of height
$-\operatorname{sgn}(u)Y$ and then sending $Y$ to infinity proves
$B(u)=0$ for $|u|>2R+4=3L/4$. The vertical edges vanish by the
fourth-power decay for each fixed Y. Also
$H(t)\le4e^{-2R}|t|^{-4}$ on $|t|>1$.
For $|u|\le\log 3$ we have $B(u)\gg 1/\sqrt L$ uniformly. Indeed B is real,
$\cos(ut)\ge\cos(\log 3)>0$ on $|t|\le1$, and on $|t|\le R^{-1/2}$
we have $R\sqrt{1-t^2}\ge R-1$, so H is bounded below by a positive
absolute constant there. The omitted integral is $O(e^{-2R})$.

The uniform zero count $N_\chi(T)\ll T\log(Q(T+2))$ for $T\ge1$
then gives, by summing dyadic tails,

$$
\max_{\chi\ {\rm odd}}|Z_\chi-W_\chi|\ll e^{-2R}\log Q
          \ll X^{-3/4}\log X .
$$

Here the character set grows with X. No fixed finite set of zeros
or fixed conductor is asserted to determine all primes.

### Cancelling the archimedean term

Apply the primitive Guinand–Weil explicit formula to
$h(t)=H(t)e^{itL}$. It is analytic and has fourth-power decay in every
fixed horizontal strip for each X. In the convention with frequency
$\log m/(2\pi)$, its transform there is $2\pi B(\log(m/X))$.
The negative prime frequencies are all outside the band. The conductor
and gamma terms depend only on Q and parity. Thus for odd characters

$$
W_\chi=c_X-\sum_{m=2}^{M}\chi(m)b_m\Lambda(m), \qquad
b_m=B(\log(m/X))/\sqrt m .
$$

For $X<n\le2X+2$, define

$$
D_n(Z)=\frac{1}{Q-1}\sum_{\chi\bmod Q}
  (\overline{\chi(-n)}-\overline{\chi(n)}) Z_\chi .
$$

Even characters have zero coefficient, so their readings may be set to
zero. Character orthogonality cancels the constant term because neither
$n$ nor $-n$ is 1 modulo Q. Only the term $m=n$ survives since $2M<Q$.
Hence $D_n(W)=b_n\Lambda(n)$ exactly. The sum of the absolute normalized
coefficients is one. Consequently

$$
|\Re D_n(Z)-b_n\Lambda(n)|\ll X^{-3/4}\log X
      =o(b_n\log n)
$$

uniformly, using $b_n\gg (X\log X)^{-1/2}$. Thresholding at
$3b_n\log n/4$ recovers every prime bit simultaneously. The full
shifted Gram follows by inner products. The Lean lemmas `odd_inversion`
and `odd_gram_transfer` cover this last finite step with the
explicit equation, support, weights and error hypotheses supplied.
The analytic estimates in this section have not been formalized.

References for analytic inputs

* Chirre, Pereira Júnior and de Laat, [equation (2.1)](https://arxiv.org/pdf/2005.02393#page=3),
  the primitive character explicit formula and transform convention.
* Bennett, Martin, O'Bryant and Rechnitzer, [Counting Zeros of Dirichlet L-Functions](https://arxiv.org/abs/2005.02989),
  the uniform zero count used for the dyadic tail.

## What is still required

**Conditional research reduction.** The open arithmetic obligation is
strict positivity of the cross entry on unbounded blocks. The two endpoints
above prove recovery from the contour data. The odd-character variant gives
a separate paper construction from zeros alone. Neither establishes the
crossing. For instance, even at the exact optimum, the Gram matrix of two
nonzero disjoint masks is positive definite and its off-diagonal entry is
zero. This explains the limitation of a positivity-only argument. Such
masks are not a counterexample to an implication from RH and GRH about
the actual primes.

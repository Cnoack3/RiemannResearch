# Direct deletion bound from a single Fujii moment

Let $W(t)$ count actual zero occurrences in a translated window of width $h>0$ and $V(t)$ count marked occurrences there. Write $N$ for the prefix size, $D$ for the number marked and $\delta=D/N$. Let $F$ count any ordered pairs of distinct labels at the same height touching the marked set. This includes different copies of the same multiple zero. Every occurrence must have height in $[h,T]$ so that each marked label and each counted pair contributes length exactly $h$. For the microscopic widths below this support condition holds eventually.

For real $p\ge1$, if $\int W^{p+1}\le MhN$ with $M>0$, then

$$
\frac{F}{N}+\delta\le
\frac{2p}{p+1}\left(\frac{2M}{p+1}\right)^{1/p}\delta^{1-1/p}.
$$

The earlier `FujiiPowerDetector.masked_power` obtains the same exponent for integral orders through a row estimate. The new argument keeps an explicit coefficient and the $+\delta$ term and allows real orders. In Lean the argument named `p` in `Masked.sharp_rate` is the moment order minus two. It equals $p-1$ in the notation here.

The proof counts $F_t\le W(W-1)-(W-V)(W-V-1)=2WV-V^2-V$. At $W>0$, maximize $x^{1/p}(2-x)$ on $[0,1]$ with $x=V/W$. The maximizing fraction is $2/(p+1)$. Integrating the resulting pointwise bound by Hölder gives the display since $\int V=hD$. For $p=1$ use $F_t+V\le W^2$ directly. The Lean proof uses the equivalent weighted arithmetic–geometric mean inequality with a free parameter $u$ and then sets $u=(2M/((p+1)\delta))^{1/p}$ for $D>0$.

The **cubic case** has the exact finite form

$$
27h(F+D)^2\le32D\int W^3.
$$

Three coincident labels, with two marked and all six ordered off-diagonal pairs counted, give equality. Sharpness here concerns arbitrary occupancy patterns. In particular, one cluster of $k$ labels among $N=\lceil k^{p+1}\rceil$ labels with all the other windows disjoint keeps the normalized $(p+1)$-moment bounded by two. Marking the whole cluster yields $\delta\asymp k^{-p}$ and $F/N\asymp k^{1-p}$. No larger exponent follows from that one moment alone. A translated moment of order $q$ therefore gives exponent $(q-2)/(q-1)$.

The dyadic version `eventually_omitted_sharp` assumes the single count moment $C$ at width $2\pi r/\log U$ on $[U,2U]$. It allows $M=(C+\varepsilon)/s$ for any $\varepsilon>0$ and $0<s<r$, with one common height cutoff for all omitted sets. The literature reference is Arias de Reyna and Rodgers, [Theorem 34 (Fujii) and Corollary 35, p. 27](https://arxiv.org/pdf/2311.13441#page=27). The analytic moment bound remains a Lean hypothesis. Vanishing normalized deletion loss does not certify an absolute RH threshold.

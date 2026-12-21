# Sources for the local zeta formula

The four modules XuWindowFourier, XuContinuousFormula, XuWindowIdentity and
XuWindowError adapt the bounded-variation window theory in the
[archived proof by ajp88](https://github.com/josusanmartin/riemann/blob/4cb8c48b2ca6d1605012d4fe97ec546ca8b08800/submissions/ajp88-rh-second-moment-second-order/proof/Solution.lean).
The Git blob is `ef07e46514b6022ea1f9b7245b7c5806bf175dce`.
The archive credits Kristian Muri Knausgård for the localized explicit
formula and Yi Liu for the intervening work. The derivative argument in
XuDistinctCharge also uses the order argument in BHB.Red from the archive.

The port of 21 December 2026 extracts only the relevant mathematical Lean
source. Its inputs include sections ThirdMoment (counting convention),
TMA_Kernel (the critical ordinate identity), BHB_Red_CS (the derivative test),
FejerMultiplicity, Distinct67_Window, Distinct67_WPA_LinAlg,
Distinct67_WPA_Hats, Distinct67_WPA_Fourier,
Distinct67_WPA_EFCont, Distinct67_WPA_WindowEF and Distinct67_WPA_EFBounds.
The modules use this repository's relocated Zeta23 theory. They omit the
archive's source packing, generated numerical tables, proof of RH, board
interface and final coefficient. Here RH is an explicit hypothesis where
needed. Imports, names, sections, layout and some proofs have changed.

The scalar multiplicity test follows Yuanda Xu,
[Simple zeros of the Riemann zeta-function](https://arxiv.org/abs/2611.34546v1),
Lemma 3.1 and §7.1. The scale in the imported formula is log T.
See [the Apache 2.0 license](XuWindowLicense.md) and the original
notices below. The historical numerical claims refer to their respective
source submissions.

## Original notices

```text
/- By ajp88, 2026-12-21, for the second-moment board (Apache-2.0, section 4(b) notice of changes).
Under the site RH foundation: asymptotically, the sum over the zeros of zeta of their squared
multiplicities is at most 2463422333/1905120000 (about 1.2931) times the number of zeros counted
with multiplicity.
Changed from yi-liu-r87c-k24-s33-f200-distinct, by way of ajp88-rh-simple-or-double-r87c and
ajp88-rh-simple-or-double-second-order: the general theory of that file is kept, with the weight
and the cost of a double zero changed as in those two entries; the rest of that file's packed
source, including its numerical certificate, is removed; the section `Src_SD3` is added, a new
proof for this board, and the closing statements are this board's. `Src_SD3` adapts the section
`Src_SD2` of the second of those entries, including declarations copied from the removed part and
renamed `sd3_`.
The notices of the previous authors follow, unchanged. -/
/- R87C-F200 by Yi Liu. 2^-33 13-block factors + 200-digit Farey-locked bound on R86 K24 (split BP/EI). -/
/- R86 by Yi Liu. Exact Gram scale and folded integer moment computation. Prior notices follow. -/
/- Yi Liu, 15 December 2026. R85 K=24, modified Apache-2.0 source.
critical-line under the site RH foundation, 54092001652512406729753237518753662494685797947416143921995577471154541391019255041214288380813111176442353299894758857036899269209981588193733768828933557404115591162769237136663321535455195639328752/63076509183245534468691594652207849847286315942551259498009760593934087002419914650491788232947292103627990975014635013553312531413754675967829518622029006039966923308376802361948967648482512165963109 (200-digit Farey optimal <= 0.857561750847182195) for distinct critical-line zeros.
Based on Kristian Muri Knausgård's knausgard-rh-marked9m-compact-distinct
and knausgard-rh-marked9m-simple. Preserves the R84 joint integer search
payload. Uses 24 detectors, new exact Gram and moment certificates, and
77 columns for the 181-row first Gram factor. Adds lossless text coding.
Upstream provenance and original bound follow. -/
/- Assuming RH, the asymptotic proportion of distinct zeros is at least 85.7560454520031% on (T, 2T] and (0, T].
Kristian Muri Knausgård, 10 December 2026.

The proof extends knausgard-rh-titan20-distinct with nine one-mark Feng detectors, in addition to six standard tapers.
It uses the Bui–Heath-Brown mollified derivative estimates and Xu’s mixed moment method, extended to marked coefficients.
The localised explicit formula uses 181 coordinates on a 1/20 hat grid, a mixed test at 4/20, and 16 parity-split positive
semidefinite blocks, three shared. The QR factors lie on the 2^-32 grid.

K. M. Knausgård, "Distinct zeros of the Riemann zeta function beyond 6/7", https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros
This version omits unused earlier D9 and smaller Gram computations. It shares the rational arithmetic proofs between the six standard
and nine marked detectors. The marked checks group equal mark degrees and partition the words modulo three.
SPDX-License-Identifier: Apache-2.0 -/
```

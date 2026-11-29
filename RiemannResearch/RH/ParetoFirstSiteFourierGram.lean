import RiemannResearch.RH.ParetoOrdinateVarianceBounds
import RiemannResearch.RH.IntegerDPPGramDeterminant
import RiemannResearch.RH.IntegerDPPKernel
import RiemannResearch.RH.ParetoTailCapacity
import RiemannResearch.RH.ParetoGibbsTailBasis
import RiemannResearch.RH.ParetoOrdinateFiniteBands
import RiemannResearch.Analysis.FiniteHilbertGramMatrix

/-! # Finite first-site Fourier variance and arithmetic Gram determinants

For a legal projection residual the first-site Fourier coefficient equals its squared
norm. Removing that constant before Cauchy–Schwarz yields a determinant bound valid
at every height. The cofinal criterion uses the actual occurrence average, retaining
analytic multiplicities.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.OrdinateCosine
open CoefficientStabilization RiemannResearch.Analysis.ActualZeroOrdinate

/-- The finite Fourier quadratic form, in centered second-moment notation. -/
def finiteFourierVariance (T : ℝ) (v : ThresholdHilbert) (M : ℕ) : ℝ :=
  occurrenceAverage T (fun t => cosineSiteHead v M t ^ 2) -
    occurrenceAverage T (cosineSiteHead v M)^2

/-- Centering around any fixed scalar adds the squared displacement of the mean. -/
private theorem occurrence_shift_square (T : ℝ) (hT : Ncount 0 T ≠ 0)
    (f : ℝ → ℝ) (c : ℝ) :
    occurrenceAverage T (fun t => (f t - c)^2) =
      occurrenceAverage T (fun t => f t ^ 2) - occurrenceAverage T f ^ 2 +
        (occurrenceAverage T f - c)^2 := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hT
  simp only [occurrenceAverage, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_copies,
    nsmul_eq_mul]
  field_simp [hn]
  ring

private theorem siteHead_sub_first_sq (v : ThresholdHilbert) (m : ℕ) (t : ℝ) :
    (cosineSiteHead v (m+1) t - rowCoefficient v 0)^2 ≤
      (1/2 - 1/((m : ℝ)+2)) * (‖v‖^2 - 2 * rowCoefficient v 0 ^ 2) := by
  let a (k : ℕ) := rowCoefficient v (k+1) *
    Real.cos (Real.log (((k+1)+1 : ℕ) : ℝ) * t)
  have hsum : cosineSiteHead v (m+1) t - rowCoefficient v 0 = ∑ k ∈ Finset.range m, a k := by
    rw [cosineSiteHead, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range m, a k) +
      rowCoefficient v 0 * Real.cos (Real.log (((0+1 : ℕ) : ℝ)) * t) - rowCoefficient v 0 = _
    simp
  have hab (k : ℕ) : |a k| ≤ Real.sqrt (paretoWeight (k+1)) * |v (k+1)| := by
    have h : |rowCoefficient v (k+1)| = Real.sqrt (paretoWeight (k+1)) * |v (k+1)| := by
      apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs, mul_pow, sq_abs, Real.sq_sqrt (paretoWeight_pos _).le, rowCoefficient_sq]
    dsimp only [a]
    rw [← h, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun k => Real.sqrt (paretoWeight (k+1))) (fun k => |v (k+1)|)
  simp only [Real.sq_sqrt (paretoWeight_pos _).le, sq_abs] at hcs
  have hw0 : paretoWeight 0 = 1/2 := by norm_num [paretoWeight]
  have hw := paretoWeight_partial_sum (m+1)
  rw [Finset.sum_range_succ', hw0] at hw
  have hm : (∑ k ∈ Finset.range m, paretoWeight (k+1)) = 1/2 - 1/((m : ℝ)+2) := by
    push_cast at hw
    rw [show (m : ℝ)+1+1 = (m : ℝ)+2 by ring] at hw
    linarith
  have he := (hilbert_coordinate_square_summable v).sum_le_tsum
    (Finset.range (m+1)) (fun k _ => sq_nonneg _)
  rw [← hilbert_norm_sq, Finset.sum_range_succ'] at he
  have h0 := rowCoefficient_sq v 0
  rw [hw0] at h0
  have ht : (∑ k ∈ Finset.range m, (v (k+1))^2) ≤ ‖v‖^2 - 2 * rowCoefficient v 0 ^ 2 := by
    linarith
  rw [hsum, ← hm]
  have hle := (Finset.abs_sum_le_sum_abs a (Finset.range m)).trans
    (Finset.sum_le_sum fun k _ => hab k)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hs
  exact hs.trans (hcs.trans (mul_le_mul_of_nonneg_left ht
    (Finset.sum_nonneg fun k _ => (paretoWeight_pos (k+1)).le)))

/-- A height-uniform bound with the exact Pareto mass of sites two through m+1. -/
theorem finiteFourierVariance_le_tail_energy (T : ℝ) (v : ThresholdHilbert) (m : ℕ) :
    finiteFourierVariance T v (m+1) ≤
      (1/2 - 1/((m : ℝ)+2)) * (‖v‖^2 - 2 * rowCoefficient v 0 ^ 2) := by
  let B := (1/2 - 1/((m : ℝ)+2)) * (‖v‖^2 - 2 * rowCoefficient v 0 ^ 2)
  have hb (t : ℝ) := siteHead_sub_first_sq v m t
  by_cases hn : Ncount 0 T = 0
  · have hB := (sq_nonneg _).trans (hb 0)
    simpa [finiteFourierVariance, occurrenceAverage, hn] using hB
  have h := occurrence_shift_square T hn (cosineSiteHead v (m+1)) (rowCoefficient v 0)
  have ha : occurrenceAverage T
      (fun t => (cosineSiteHead v (m+1) t - rowCoefficient v 0)^2) ≤ B := by
    unfold occurrenceAverage
    apply (div_le_iff₀ (show (0 : ℝ) < Ncount 0 T by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
    calc
      _ ≤ ∑ _i : Copies T, B := Finset.sum_le_sum fun i _ => hb (copyOrdinate T i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul, mul_comm]
  unfold finiteFourierVariance
  dsimp only [B] at ha
  linarith only [ha, h,
    sq_nonneg (occurrenceAverage T (cosineSiteHead v (m+1)) - rowCoefficient v 0)]

/-- Exact first-site coefficient of a finite legal projection residual. -/
theorem finiteResidual_first_coefficient (r : ℕ) :
    let q := (finiteSpace r)ᗮ.starProjection (paretoPointHilbert 0)
    rowCoefficient q 0 = ‖q‖^2 := by
  let S := (finiteSpace r)ᗮ
  let e := paretoPointHilbert 0
  change rowCoefficient (S.starProjection e) 0 = ‖S.starProjection e‖^2
  rw [← real_inner_self_eq_norm_sq, S.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem e),
    real_inner_comm, inner_paretoPoint]
  rfl

/-- The ratio of the tail and full legal Gram determinants bounds the actual finite
Fourier variance at every height. -/
theorem finiteFourierVariance_le_gram_det (T : ℝ) (r m : ℕ) :
    let d := (IntegerDPP.tailGram r).det / (IntegerDPP.fullGram r).det
    finiteFourierVariance T ((finiteSpace r)ᗮ.starProjection (paretoPointHilbert 0)) (m+1) ≤
      (1/2 - 1/((m : ℝ)+2)) * (d * (1-d) / 2) := by
  let q := (finiteSpace r)ᗮ.starProjection (paretoPointHilbert 0)
  have hd : (IntegerDPP.tailGram r).det / (IntegerDPP.fullGram r).det = 2 * ‖q‖^2 := by
    rw [IntegerDPP.gram_det_ratio_eq_vacancy, IntegerDPP.vacancy_eq_kernel_complement]
    exact (IntegerDPP.first_site_projection_complement (finiteSpace r)).trans (by
      simp only [q, Submodule.starProjection_orthogonal_val])
  dsimp only
  rw [hd]
  have h := finiteFourierVariance_le_tail_energy T q m
  rw [show rowCoefficient q 0 = ‖q‖^2 from finiteResidual_first_coefficient r] at h
  exact h.trans_eq (by ring)

/-- Residual for the first r legal residues, in physical first-site normalization. -/
def finiteSiteResidual (r : ℕ) : ThresholdHilbert :=
  (finiteSpace r)ᗮ.starProjection (paretoPointHilbert 0)

/-- Finite first-site residuals converge in Hilbert norm along all legal ranks. -/
theorem finiteSiteResidual_tendsto :
    Tendsto finiteSiteResidual atTop (𝓝 firstSiteResidual) := by
  change Tendsto (fun r => (finiteSpace r)ᗮ.starProjection (paretoPointHilbert 0)) atTop _
  simp only [firstSiteResidual, Submodule.starProjection_orthogonal_val]
  exact tendsto_const_nhds.sub
    (RiemannResearch.Analysis.ExhaustiveWalk.walkProjection_tendsto
      residueAtom id Function.surjective_id (paretoPointHilbert 0))

/-- Simultaneous height, rank and physical cutoff limits, with independent schedules. -/
theorem finiteFourierVariance_tendsto {T : ℕ → ℝ} {r M : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hr : Tendsto r atTop atTop) (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => finiteFourierVariance (T j) (finiteSiteResidual (r j)) (M j))
      atTop (𝓝 (limitingRowVariance firstSiteResidual)) := by
  let e := paretoPointHilbert 0
  let q := fun j => finiteSiteResidual (r j)
  have hq : Tendsto q atTop (𝓝 firstSiteResidual) := finiteSiteResidual_tendsto.comp hr
  have hqB (j : ℕ) : ‖q j‖ ≤ ‖e‖ := (finiteSpace (r j))ᗮ.norm_starProjection_apply_le e
  have hmass : Tendsto (fun j => ‖e‖^2 / ((M j : ℝ)+1)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (tendsto_natCast_atTop_atTop.comp hM).atTop_add tendsto_const_nhds
  have hcut0 : Tendsto (fun j => 4 * ‖e‖ * Real.sqrt (‖e‖^2 / ((M j : ℝ)+1))) atTop (𝓝 0) := by
    simpa using hmass.sqrt.const_mul (4 * ‖e‖)
  have htr : Tendsto (fun j => finiteFourierVariance (T j) (q j) (M j) -
      rowObservationVariance (T j) (q j)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) _ hcut0
    intro j
    rw [abs_sub_comm]
    apply (abs_variance_sub_cosineSiteHead_le (T j) (q j) (M j)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hqB j) (by norm_num))
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hqB j) 2) (by positivity)))
      (Real.sqrt_nonneg _) (by positivity)
  have hproj : Tendsto (fun j => rowObservationVariance (T j) (q j) -
      rowObservationVariance (T j) firstSiteResidual) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    have h := (hq.norm.add_const ‖firstSiteResidual‖).mul (tendsto_iff_norm_sub_tendsto_zero.mp hq)
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun j => abs_rowObservationVariance_sub_le (T j) (q j) firstSiteResidual) h
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using
    htr.add (hproj.add ((rowObservationVariance_tendsto firstSiteResidual).comp hT))

private theorem rowCoefficient_pair (v : ThresholdHilbert) (k : ℕ) :
    rowCoefficient v k = inner ℝ v (paretoPointHilbert k) := by
  rw [inner_paretoPoint]
  rfl

/-- Each finite residual coefficient is the difference between the ambient pairing and
the pairing of its two legal load vectors through the inverse full Gram matrix. -/
theorem finiteSiteResidual_coefficient_eq_gram (r k : ℕ) :
    let a := fun i : Fin r => residueAtom i.val
    rowCoefficient (finiteSiteResidual r) k =
      inner ℝ (paretoPointHilbert 0) (paretoPointHilbert k) -
        dotProduct (RiemannResearch.Analysis.FiniteHilbertGram.cross a (paretoPointHilbert 0))
          ((IntegerDPP.fullGram r)⁻¹.mulVec
            (RiemannResearch.Analysis.FiniteHilbertGram.cross a (paretoPointHilbert k))) := by
  dsimp only
  rw [← finite_residual_inverseGram, rowCoefficient_pair]
  let S := (finiteSpace r)ᗮ
  change inner ℝ (S.starProjection _) _ = inner ℝ (S.starProjection _) (S.starProjection _)
  rw [S.inner_starProjection_left_eq_right, S.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _)]

/-- Finite diagonal energy of the nonconstant sites. The Gram formula gives each
coefficient using the legal space of the specified rank. -/
def finiteGramDiagonal (r m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, rowCoefficient (finiteSiteResidual r) (k+1)^2) / 2

/-- Pure inverse-Gram formula on the nonconstant sites. The ambient off-diagonal
pairings vanish and the sign of each residual coefficient disappears on squaring. -/
theorem finiteGramDiagonal_eq_inverseGram (r m : ℕ) :
    let a := fun i : Fin r => residueAtom i.val
    let b := fun k => RiemannResearch.Analysis.FiniteHilbertGram.cross a (paretoPointHilbert k)
    finiteGramDiagonal r m =
      (∑ k ∈ Finset.range m, (dotProduct (b 0) ((IntegerDPP.fullGram r)⁻¹.mulVec (b (k+1))))^2)
        / 2 := by
  simp [finiteGramDiagonal, finiteSiteResidual_coefficient_eq_gram, inner_paretoPoint]

/-- The arithmetic head omits exactly the displayed positive tail. Its size is
bounded by one Pareto weight times the total residual energy, uniformly in rank. -/
theorem finiteGramDiagonal_remainder (r m : ℕ) :
    let q := finiteSiteResidual r
    limitingRowVariance q - finiteGramDiagonal r m =
      (∑' k : ℕ, rowCoefficient q ((k+m)+1)^2) / 2 ∧
    limitingRowVariance q - finiteGramDiagonal r m ≤ paretoWeight (m+1) * ‖q‖^2 / 2 := by
  let q := finiteSiteResidual r
  have hs := (summable_nat_add_iff 1).mpr (rowCoefficient_sq_summable q)
  have hsplit := hs.sum_add_tsum_nat_add m
  change (∑' k : ℕ, rowCoefficient q (k+1)^2) / 2 -
    (∑ k ∈ Finset.range m, rowCoefficient q (k+1)^2) / 2 = _ ∧ _
  have heq : limitingRowVariance q - finiteGramDiagonal r m =
      (∑' k : ℕ, rowCoefficient q ((k+m)+1)^2) / 2 := by
    unfold limitingRowVariance finiteGramDiagonal
    change _ / 2 - (∑ k ∈ Finset.range m, rowCoefficient q (k+1)^2) / 2 = _
    linarith only [hsplit]
  refine ⟨heq, heq.le.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let c := paretoWeight (m+1)
  have hterm (k : ℕ) : rowCoefficient q ((k+m)+1)^2 ≤ c * (q ((k+m)+1))^2 := by
    rw [rowCoefficient_sq]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold c paretoWeight
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m), sq_nonneg (k : ℝ)]
  have hV := hilbert_coordinate_square_summable q
  have hv := (summable_nat_add_iff (m+1)).mpr hV
  have hv' : Summable (fun k : ℕ => (q ((k+m)+1))^2) := by simpa only [Nat.add_assoc] using hv
  have htail := ((summable_nat_add_iff m).mpr hs).tsum_le_tsum hterm (hv'.mul_left c)
  rw [hv'.tsum_mul_left] at htail
  apply htail.trans (mul_le_mul_of_nonneg_left _ (paretoWeight_pos _).le)
  have hh := hV.sum_add_tsum_nat_add (m+1)
  rw [← hilbert_norm_sq] at hh
  simp only [Nat.add_assoc]
  linarith only [hh, Finset.sum_nonneg (s := Finset.range (m+1)) (fun k _ => sq_nonneg (q k))]

/-- After m nonconstant sites the diagonal truncation error is at most one quarter of
the next Pareto mass, independently of the legal rank. -/
theorem finiteGramDiagonal_remainder_le (r m : ℕ) :
    limitingRowVariance (finiteSiteResidual r) - finiteGramDiagonal r m ≤
      paretoWeight (m+1) / 4 := by
  have hnorm := (finiteSpace r)ᗮ.norm_starProjection_apply_le (paretoPointHilbert 0)
  have h : ‖finiteSiteResidual r‖^2 ≤ 1/2 := by
    rw [← TailCapacity.firstPoint_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact (finiteGramDiagonal_remainder r m).2.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (paretoWeight_pos _).le) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring))

/-- The finite arithmetic sum has the same limit at every cofinal rank and cutoff. -/
theorem finiteGramDiagonal_tendsto {r m : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun j => finiteGramDiagonal (r j) (m j)) atTop
      (𝓝 (limitingRowVariance firstSiteResidual)) := by
  let e := paretoPointHilbert 0
  let f (j k : ℕ) := if k < m j then rowCoefficient (finiteSiteResidual (r j)) (k+1)^2 else 0
  have hq := finiteSiteResidual_tendsto.comp hr
  have hc (k : ℕ) : Tendsto (fun j => f j k) atTop
      (𝓝 (rowCoefficient firstSiteResidual (k+1)^2)) := by
    have h := (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := paretoPointHilbert (k+1)))).pow 2
    simp only [← rowCoefficient_pair, Function.comp_apply] at h
    apply h.congr'
    filter_upwards [hm.eventually_gt_atTop k] with j hj
    simp [f, hj]
  have hb (j k : ℕ) : ‖f j k‖ ≤ paretoWeight (k+1) * ‖e‖^2 := by
    have hcoord := (hilbert_coordinate_square_summable (finiteSiteResidual (r j))).le_tsum
      (k+1) (fun k _ => sq_nonneg _)
    rw [← hilbert_norm_sq] at hcoord
    have hnorm := (finiteSpace (r j))ᗮ.norm_starProjection_apply_le e
    have he : ‖finiteSiteResidual (r j)‖^2 ≤ ‖e‖^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    by_cases hk : k < m j
    · dsimp only [f]
      rw [if_pos hk, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), rowCoefficient_sq]
      exact mul_le_mul_of_nonneg_left (hcoord.trans he) (paretoWeight_pos (k+1)).le
    · simpa [f, hk] using mul_nonneg (paretoWeight_pos (k+1)).le (sq_nonneg ‖e‖)
  have hw := (summable_nat_add_iff 1).mpr paretoWeight_hasSum.summable
  have h := tendsto_tsum_of_dominated_convergence (hw.mul_right (‖e‖^2)) hc
    (Eventually.of_forall hb)
  have heq (j : ℕ) : (∑' k, f j k) = ∑ k ∈ Finset.range (m j),
      rowCoefficient (finiteSiteResidual (r j)) (k+1)^2 := by
    have hz (k : ℕ) (hk : k ∉ Finset.range (m j)) : f j k = 0 :=
      if_neg (fun hl => hk (Finset.mem_range.mpr hl))
    rw [tsum_eq_sum hz]
    exact Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))
  simpa only [heq, finiteGramDiagonal, limitingRowVariance] using h.div_const 2

/-- On the concrete schedule T = r = j and M = j+1 the signed Fourier remainder vanishes. -/
theorem finiteFourierVariance_sub_gramDiagonal_tendsto :
    Tendsto (fun j : ℕ => finiteFourierVariance (j : ℝ) (finiteSiteResidual j) (j+1) -
      finiteGramDiagonal j j) atTop (𝓝 0) := by
  have hF := finiteFourierVariance_tendsto (T := fun j : ℕ => (j : ℝ))
    (r := fun j => j) (M := fun j => j+1) tendsto_natCast_atTop_atTop tendsto_id
    (tendsto_add_atTop_nat 1)
  have hA := finiteGramDiagonal_tendsto (r := fun j => j) (m := fun j => j)
    tendsto_id tendsto_id
  simpa only [sub_self] using hF.sub hA

/-- The remaining upper estimate is purely arithmetic and can be tested at a single schedule. -/
theorem rh_iff_finiteGramDiagonal_liminf :
    RiemannHypothesis ↔ liminf (fun j => finiteGramDiagonal j j) atTop ≤ 0 := by
  rw [(finiteGramDiagonal_tendsto (r := fun j => j) (m := fun j => j)
    tendsto_id tendsto_id).liminf_eq,
    rh_iff_first_site_vacancy_zero, ← first_site_residual_sq]
  change ‖firstSiteResidual‖^2 = 0 ↔ limitingRowVariance firstSiteResidual ≤ 0
  constructor
  · intro h
    simpa only [h, zero_div] using limitingRowVariance_le firstSiteResidual
  · intro h
    have hc := firstSiteResidual_cubic_le.trans h
    by_contra hn
    have hp : 0 < ‖firstSiteResidual‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn)
    exact (not_lt_of_ge hc) (by positivity)

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.finiteFourierVariance_le_gram_det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteFourierVariance_le_gram_det

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.finiteGramDiagonal_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteGramDiagonal_remainder

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.finiteFourierVariance_sub_gramDiagonal_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteFourierVariance_sub_gramDiagonal_tendsto

/--
info: 'RiemannResearch.RH.Pareto.OrdinateCosine.rh_iff_finiteGramDiagonal_liminf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_iff_finiteGramDiagonal_liminf

end RiemannResearch.RH.Pareto.OrdinateCosine

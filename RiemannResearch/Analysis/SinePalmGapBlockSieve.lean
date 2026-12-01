import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.SinePalmRankTail
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

/-!
# Actual consecutive gaps and the reduced Palm Janossy expansion

For a typical occurrence, select an increasing tuple of later labels. Sieve
out labels skipped between the anchor and the last tuple member. For the
unit sine process the defining factorial densities of the reduced Palm DPP
give the marked integrals below. See Shirai and Takahashi, JFA 205 (2003),
and Arias de Reyna and Rodgers, arXiv:2311.13441, Theorem 2(iv). The
arithmetic comparison of each fixed-order coefficient is an open input.
-/

noncomputable section
open Finset Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve
open ActualZeroOrdinate RiemannResearch.RH.Pareto.ResidueMellin SinePalmRankTail


private theorem binomial_sieve_error (n R : ℕ) :
    |(if n = 0 then (1 : ℝ) else 0) -
      ∑ r ∈ range R, (-1 : ℝ) ^ r * (n.choose r : ℝ)| ≤ n.choose R := by
  cases R with
  | zero => by_cases h : n = 0 <;> simp [h]
  | succ R =>
    cases n with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
    | succ n =>
      have he : ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((n + 1).choose r : ℝ) =
          (-1 : ℝ) ^ R * (n.choose R : ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := R))
      rw [he]
      simp only [Nat.succ_ne_zero, if_false, zero_sub, abs_neg, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      rw [Nat.choose_succ_succ']
      exact_mod_cast (by omega : n.choose R ≤ n.choose R + n.choose (R + 1))

private theorem marked_sieve_error {ι : Type*} (C : Finset ι) (s : ι → ℕ) (R : ℕ) :
    |(∑ c ∈ C, if s c = 0 then (1 : ℝ) else 0) -
      ∑ r ∈ range R, (-1 : ℝ) ^ r * ∑ c ∈ C, ((s c).choose r : ℝ)| ≤
        ∑ c ∈ C, ((s c).choose R : ℝ) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := range R) (t := C), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
    binomial_sieve_error (s c) R)

/-- Each coordinate gives the number of occurrence labels skipped before the
next marked label. A skip of zero allows coincident successive ordinates. -/
abbrev Plan (T : ℝ) (d : ℕ) := Fin (Ncount 0 T) × (Fin d → Fin (Ncount 0 T + 1))

def skipped {T : ℝ} {d : ℕ} (c : Plan T d) : ℕ := ∑ i, (c.2 i).val

def markedLabel {T : ℝ} {d : ℕ} (c : Plan T d) (r : Fin d) : ℕ :=
  c.1.val + (r.val + 1) + ∑ i ∈ Finset.Iic r, (c.2 i).val

/-- Candidates passing the cumulative spacing cutoffs. Every later occurrence
is identified by label; no assumption excludes ties. -/
def candidates (T : ℝ) {d : ℕ} (h : Fin d → ℝ) : Finset (Plan T d) := by
  classical
  exact univ.filter fun c => c.1.val + d + skipped c < Ncount 0 T ∧
    ∀ r, cutoffOrdinate T (markedLabel c r) - cutoffOrdinate T c.1.val ≤ h r

/-- Count all choices of r skipped labels in each candidate, per occurrence. -/
def actualCoeff (T : ℝ) {d : ℕ} (h : Fin d → ℝ) (r : ℕ) : ℝ :=
  (∑ c ∈ candidates T h, ((skipped c).choose r : ℝ)) / (Ncount 0 T : ℝ)

def actualBlockProb (T : ℝ) {d : ℕ} (h : Fin d → ℝ) : ℝ :=
  (((candidates T h).filter (fun c => skipped c = 0)).card : ℝ) / (Ncount 0 T : ℝ)

theorem skipped_eq_zero_iff {T : ℝ} {d : ℕ} (c : Plan T d) :
    skipped c = 0 ↔ c.2 = 0 := by
  simp only [skipped, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h
    funext i
    exact Fin.ext (h i)
  · intro h i
    rw [h]
    rfl

theorem consecutivePlan_mem_iff (T : ℝ) {d : ℕ} (h : Fin d → ℝ) (j : Fin (Ncount 0 T)) :
    (j, 0) ∈ candidates T h ↔ j.val + d < Ncount 0 T ∧
      ∀ r, cutoffOrdinate T (j.val + (r.val + 1)) - cutoffOrdinate T j.val ≤ h r := by
  classical
  simp [candidates, skipped, markedLabel]

theorem actualBlockProb_sieve_error (T : ℝ) {d : ℕ} (h : Fin d → ℝ) (R : ℕ) :
    |actualBlockProb T h - ∑ r ∈ range R, (-1 : ℝ) ^ r * actualCoeff T h r| ≤
      actualCoeff T h R := by
  classical
  let C := candidates T h
  have hcard : (((C.filter (fun c => skipped c = 0)).card : ℕ) : ℝ) =
      ∑ c ∈ C, if skipped c = 0 then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  have he : (∑ r ∈ range R, (-1 : ℝ) ^ r * actualCoeff T h r) =
      (∑ c ∈ C, ∑ r ∈ range R, (-1 : ℝ) ^ r * ((skipped c).choose r : ℝ)) /
        (Ncount 0 T : ℝ) := by
    simp only [actualCoeff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  change |(((C.filter _).card : ℝ) / _) - _| ≤ _
  rw [hcard, he, ← sub_div, abs_div, Nat.abs_cast,
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ =>
    binomial_sieve_error (skipped c) R)


/-- The zero-skip mass uses exactly the genuine anchors and the occurrence
normalization of the prime-contour gap-block identity. -/
theorem actualBlockProb_eq_anchor_count (T : ℝ) {d : ℕ} (h : Fin d → ℝ) :
    actualBlockProb T h =
      (((range (Ncount 0 T - d)).filter fun j => ∀ r : Fin d,
        cutoffOrdinate T (j + (r.val + 1)) - cutoffOrdinate T j ≤ h r).card : ℝ) /
          (Ncount 0 T : ℝ) := by
  classical
  unfold actualBlockProb
  congr 1
  norm_cast
  apply Finset.card_bij (fun c _ => c.1.val)
  · intro c hc
    obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hc
    have he : c = (c.1, 0) := Prod.ext rfl ((skipped_eq_zero_iff c).mp hz)
    have hg := (consecutivePlan_mem_iff T h c.1).mp (he ▸ hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hg.2⟩
  · intro c hc e he hce
    apply Prod.ext (Fin.ext hce)
    exact ((skipped_eq_zero_iff c).mp (Finset.mem_filter.mp hc).2).trans
      ((skipped_eq_zero_iff e).mp (Finset.mem_filter.mp he).2).symm
  · intro j hj
    obtain ⟨hjr, hh⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hjr
    let a : Fin (Ncount 0 T) := ⟨j, by omega⟩
    exact ⟨(a, 0), Finset.mem_filter.mpr ⟨(consecutivePlan_mem_iff T h a).mpr
      ⟨by dsimp [a]; omega, hh⟩, (skipped_eq_zero_iff _).mpr rfl⟩, rfl⟩



/-- Each marked tuple in a factorial coefficient can be tested against
the right-continuous signed prime contour, including at tied endpoints. -/
theorem mem_candidates_iff_primePrefix {A T : ℝ} (hA : 0 < A) (hbase : cutoff A = ∅)
    {d : ℕ} (h : Fin d → ℝ) (c : Plan T d) :
    c ∈ candidates T h ↔ c.1.val + d + skipped c < Ncount 0 T ∧
      ∀ r, (markedLabel c r : ℝ) < PrimeCountingWindow.primePrefix A
        (min T (PrimeCountingWindow.primeLabelHeight A T c.1.val + h r)) := by
  classical
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro htop
  rw [PrimeCountingWindow.primeLabelHeight_eq_cutoffOrdinate hA hbase c.1.isLt]
  apply forall_congr'
  intro r
  have hsum : ∑ i ∈ Finset.Iic r, (c.2 i).val ≤ skipped c :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hr := r.isLt
  have hind : markedLabel c r < Ncount 0 T := by unfold markedLabel; omega
  rw [PrimeCountingWindow.primePrefix_eq_count hA hbase, sub_le_iff_le_add, add_comm (h r)]
  exact_mod_cast cutoffOrdinate_le_iff_lt_Ncount hind



/-- At the full occurrence cutoff the next coefficient vanishes, so the
finite alternating expansion is an equality with all signs retained. -/
theorem actualBlockProb_exact (T : ℝ) {d : ℕ} (h : Fin d → ℝ) :
    actualBlockProb T h = ∑ r ∈ range (Ncount 0 T), (-1 : ℝ) ^ r * actualCoeff T h r := by
  classical
  have hz : actualCoeff T h (Ncount 0 T) = 0 := by
    have hsum : (∑ c ∈ candidates T h, ((skipped c).choose (Ncount 0 T) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have htop := (Finset.mem_filter.mp (show c ∈ candidates T h from hc)).2.1
      have hs : skipped c < Ncount 0 T := by omega
      simp [Nat.choose_eq_zero_of_lt hs]
    simp [actualCoeff, hsum]
  have he := actualBlockProb_sieve_error T h (Ncount 0 T)
  rw [hz] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)


/-- Mark d successive ordered positions, then integrate over r unordered
extra points before the terminal marked point. The order-r term carries
the factor 1/r!; the marked positions have already been ordered. -/
def palmCoeff (Q : ℝ) {d : ℕ} (x : Fin (d + 1) → ℝ) (r : ℕ) : ℝ := by
  classical
  exact (∫ z in (Set.univ.pi (fun _ : Fin ((d + 1) + r) => Ioc 0 Q)),
    if StrictMono (fun i : Fin (d + 1) => z (i.castAdd r)) ∧
      (∀ i : Fin (d + 1), z (i.castAdd r) ≤ x i) ∧
      (∀ i : Fin r, z (i.natAdd (d + 1)) < z ((Fin.last d).castAdd r))
    then (Matrix.of (fun i j => reducedSineKernel (z i) (z j))).det else 0) / r.factorial

/-- A uniform integrable bound for all coefficients of a fixed block. -/
theorem abs_palmCoeff_le {Q : ℝ} (hQ : 0 ≤ Q) {d : ℕ} (x : Fin (d + 1) → ℝ) (r : ℕ) :
    |palmCoeff Q x r| ≤ Q ^ (d + 1 + r) / r.factorial := by
  classical
  let box := Set.univ.pi (fun _ : Fin ((d + 1) + r) => Ioc 0 Q)
  have hb : (volume box).toReal = Q ^ (d + 1 + r) := by
    simpa [box] using (Real.volume_pi_Ioc_toReal (a := fun _ : Fin ((d + 1) + r) => (0 : ℝ))
      (b := fun _ => Q) (fun _ => hQ))
  unfold palmCoeff
  rw [abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Real.norm_eq_abs, ← hb]
  have hi : IntegrableOn (fun _ : Fin ((d + 1) + r) → ℝ => (1 : ℝ)) box :=
    integrableOn_const (by simp [box, Real.volume_pi_Ioc])
  apply (norm_integral_le_of_norm_le (μ := volume.restrict box) hi ?_).trans_eq
    (by simp [Measure.real, smul_eq_mul])
  apply ae_of_all
  intro z
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (reducedSineKernel_posSemidef z).det_nonneg]
    exact reducedSineKernel_det_le_one z
  · simp

theorem summable_palmCoeff {Q : ℝ} (hQ : 0 ≤ Q) {d : ℕ} (x : Fin (d + 1) → ℝ) :
    Summable (palmCoeff Q x) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp Q).summable.mul_left (Q ^ (d + 1))
  apply hs.of_norm_bounded
  intro r
  rw [Real.norm_eq_abs]
  simpa only [pow_add, mul_div_assoc] using abs_palmCoeff_le hQ x r

/-- Janossy expansion of the sine Palm cumulative block probability. -/
def palmBlockSeries (Q : ℝ) {d : ℕ} (x : Fin (d + 1) → ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * palmCoeff Q x r



/-- In any locally finite random configuration, index the eligible marked
tuples in the bounded window by C(w) and count their skipped labels by s.
The DPP factorial moment formula for these tuples identifies the expected
consecutive-block count with the determinant series. -/
theorem expected_consecutive_mass_eq_palmSeries {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Ω → Finset ι) (s : Ω → ι → ℕ)
    {Q : ℝ} (hQ : 0 ≤ Q) {d : ℕ} (x : Fin (d + 1) → ℝ)
    (hi : ∀ r : ℕ, Integrable (fun w => ∑ c ∈ C w, ((s w c).choose r : ℝ)) μ)
    (hm : Integrable (fun w => ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0) μ)
    (hPalm : ∀ r : ℕ, (∫ w, ∑ c ∈ C w, ((s w c).choose r : ℝ) ∂μ) = palmCoeff Q x r) :
    (∫ w, ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0 ∂μ) = palmBlockSeries Q x := by
  classical
  let good (w : Ω) := ∑ c ∈ C w, if s w c = 0 then (1 : ℝ) else 0
  let coeff (w : Ω) (r : ℕ) := ∑ c ∈ C w, ((s w c).choose r : ℝ)
  let poly (R : ℕ) (w : Ω) := ∑ r ∈ range R, (-1 : ℝ) ^ r * coeff w r
  have hpoly (R : ℕ) : Integrable (poly R) μ :=
    integrable_finsetSum _ fun r _ => (hi r).const_mul _
  have hInt (R : ℕ) : (∫ w, poly R w ∂μ) = ∑ r ∈ range R, (-1 : ℝ) ^ r * palmCoeff Q x r := by
    simp only [poly, coeff, integral_finsetSum _ (fun r _ => (hi r).const_mul ((-1 : ℝ) ^ r)),
      integral_const_mul, hPalm]
  have hb (R : ℕ) : ‖(∫ w, good w ∂μ) - ∑ r ∈ range R, (-1 : ℝ) ^ r * palmCoeff Q x r‖ ≤
      palmCoeff Q x R := by
    rw [← hInt, ← integral_sub hm (hpoly R), ← hPalm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hm.sub (hpoly R)).norm (hi R) ?_)
    intro w
    simpa only [Real.norm_eq_abs, good, poly, coeff, Pi.sub_apply] using
      marked_sieve_error (C w) (s w) R
  have hs := summable_palmCoeff hQ x
  have hSigned : Summable (fun r : ℕ => (-1 : ℝ) ^ r * palmCoeff Q x r) := by
    apply hs.norm.of_norm_bounded
    intro r
    simp [norm_mul]
  have hz := squeeze_zero_norm hb hs.tendsto_atTop_zero
  have hpartial := hSigned.hasSum.tendsto_sum_nat
  have hlim := (tendsto_const_nhds (x := ∫ w, good w ∂μ) (f := atTop)).sub hpartial
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hz)

/-- Passing to the determinant at each fixed inclusion-exclusion order
suffices. The determinant majorant supplies the tail as the order grows. -/
theorem actualBlockProb_tendsto_of_palmCoeff {Q : ℝ} (hQ : 0 ≤ Q)
    {d : ℕ} (x : Fin (d + 1) → ℝ) (h : ℝ → Fin (d + 1) → ℝ)
    (hmatch : ∀ r : ℕ, Tendsto (fun T => actualCoeff T (h T) r) atTop (𝓝 (palmCoeff Q x r))) :
    Tendsto (fun T => actualBlockProb T (h T)) atTop (𝓝 (palmBlockSeries Q x)) := by
  have hsum := summable_palmCoeff hQ x
  have hSigned : Summable (fun r : ℕ => (-1 : ℝ) ^ r * palmCoeff Q x r) := by
    apply hsum.norm.of_norm_bounded
    intro r
    simp [norm_mul]
  have hPartial := hSigned.hasSum.tendsto_sum_nat
  have hZero := hsum.tendsto_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨R, hR, hsmall⟩ := ((Metric.tendsto_nhds.mp hPartial (ε / 4) hε4).and
    (Metric.tendsto_nhds.mp hZero (ε / 4) hε4)).exists
  have hp : Tendsto (fun T => ∑ r ∈ range R, (-1 : ℝ) ^ r * actualCoeff T (h T) r)
      atTop (𝓝 (∑ r ∈ range R, (-1 : ℝ) ^ r * palmCoeff Q x r)) :=
    tendsto_finsetSum _ fun r _ => (hmatch r).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hp (ε / 4) hε4,
    Metric.tendsto_nhds.mp (hmatch R) (ε / 4) hε4] with T hP hC
  have htail := actualBlockProb_sieve_error T (h T) R
  have h₁ := dist_triangle (actualBlockProb T (h T))
    (∑ r ∈ range R, (-1 : ℝ) ^ r * actualCoeff T (h T) r) (palmBlockSeries Q x)
  have h₂ := dist_triangle (∑ r ∈ range R, (-1 : ℝ) ^ r * actualCoeff T (h T) r)
    (∑ r ∈ range R, (-1 : ℝ) ^ r * palmCoeff Q x r) (palmBlockSeries Q x)
  change dist (∑ r ∈ range R, (-1 : ℝ) ^ r * palmCoeff Q x r) (palmBlockSeries Q x) < ε / 4 at hR
  rw [Real.dist_eq] at hC hsmall
  rw [sub_zero] at hsmall
  have hc := (abs_lt.mp hC).2
  have hz := (abs_lt.mp hsmall).2
  rw [← Real.dist_eq] at htail
  linarith

end RiemannResearch.Analysis.SinePalmGapBlockSieve

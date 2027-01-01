import RiemannResearch.Analysis.TwoPrimeDyadicLoss
import RiemannResearch.Analysis.TwoPrimeMellinLaw
import RiemannResearch.Analysis.TwoPrimeMellinBlocks
import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.TwoPrimeMellinGaussian
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Individual estimates from one-sided Mellin samples
For (22) of *Page12_Positive_Samples*, p. 5, we need bounds on an entire inner block,
including its negative samples. Center the signed Gaussian at each label in turn.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling MellinSamplePositive ActualZeroOrdinate AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

private theorem self_sample {V : ℕ → ℝ} {i : ℕ} {x δ : ℝ}
    (hi : ordinate i = x) (hx : 0 < x) (hb : MellinSamplePositive.Bounded V)
    (hs : |avg ordinate x V| ≤ δ) :
    |V i| ≤ ∑' j, weight ordinate x j * (2 * pos V j + δ) := by
  have hw := weight_sum x hx
  have hp := weighted_summable hw (pos_bounded hb)
  have ha := weighted_summable hw (show MellinSamplePositive.Bounded (fun j => |V j|) from
    fun j => by simpa using hb j)
  have h₁ : |V i| ≤ ∑' j, weight ordinate x j * |V j| := by
    have hh := ha.le_tsum i (fun j _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _))
    simpa [weight, hi] using hh
  have h₂ : avg ordinate x (fun j => |V j|) ≤ 2 * avg ordinate x (pos V) + δ := by
    linarith only [avg_identity hw hb, (abs_le.mp hs).1]
  unfold avg at h₂
  rw [← mul_div_assoc, div_le_iff₀ (mass_pos hw), add_mul, div_mul_cancel₀ _
    (mass_pos hw).ne'] at h₂
  apply h₁.trans
  refine h₂.trans_eq ?_
  rw [mul_comm δ, mass, ← hw.tsum_mul_right, ← hp.tsum_mul_left,
      ← (hp.mul_left 2).tsum_add (hw.mul_right δ)]
  exact tsum_congr (fun j => by ring)

private def shellStep (U : ℝ) (j : ℕ) : ℝ := if j < Ncount 0 U then 1 else 0

private theorem shellStep_summable (U : ℝ) : Summable (shellStep U) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Ncount 0 U)) ?_
  intro j hj
  exact if_neg (mt Finset.mem_range.mpr hj)

private theorem shellStep_sum (U : ℝ) : ∑' j, shellStep U j = (Ncount 0 U : ℝ) := by
  have h : ∀ j ∉ Finset.range (Ncount 0 U), shellStep U j = 0 :=
    fun _ hj => if_neg (mt Finset.mem_range.mpr hj)
  rw [tsum_eq_sum h]
  calc
    _ = ∑ _j ∈ Finset.range (Ncount 0 U), (1 : ℝ) :=
      Finset.sum_congr rfl (fun _ hj => if_pos (Finset.mem_range.mp hj))
    _ = _ := by simp


private theorem inner_far {x R : ℝ} (hR : 0 < R)
    (hl : 5 / 4 * R ≤ x) (hu : x ≤ 7 / 4 * R) {j : ℕ} (hj : j ∉ labels R) :
    weight ordinate x j ≤ Real.exp (-R / 100) := by
  have hx : 0 < x := by linarith
  have ha : R / 4 ≤ |ordinate j - x| := by
    rw [le_abs]
    rw [mem_labels] at hj
    rcases lt_or_ge (ordinate j) R with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith [lt_of_not_ge fun hh => hj ⟨h, hh⟩])
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ R / 4) ha 2
  rw [sq_abs] at hs
  rw [weight, Real.exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu hR.le]

private theorem inner_tail {x R : ℝ} (hR : 0 < R)
    (hl : 5 / 4 * R ≤ x) (hu : x ≤ 7 / 4 * R) {j : ℕ} (hj : 8 * R ≤ ordinate j) :
    weight ordinate x j ≤ Real.exp (-R / 100) * Real.exp (-ordinate j / 4) := by
  have hx : 0 < x := by linarith
  rw [weight, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ ordinate j - 4 * x by linarith) (label_positive j).le,
    mul_nonneg (show 0 ≤ ordinate j - 8 * R by linarith) hx.le]

private theorem sample_majorant {V : ℕ → ℝ} {x R B C δ : ℝ}
    (hR : 0 < R) (hl : 5 / 4 * R ≤ x) (hu : x ≤ 7 / 4 * R)
    (hB : Real.exp (-R / 100) ≤ B) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hd : δ ≤ C) (hdB : δ ≤ C * B)
    (hb : MellinSamplePositive.Bounded V) (hi : ∀ j ∈ labels R, V j ≤ 5 * B) (j : ℕ) :
    weight ordinate x j * (2 * pos V j + δ) ≤
      ((10 + C) * B) * (shellStep (8 * R) j + Real.exp (-ordinate j / 4)) := by
  have hp := (Real.exp_pos _).trans_le hB
  have hx : 0 < x := by linarith
  have hpos : 0 ≤ pos V j := le_max_right _ _
  have ht : 2 * pos V j + δ ≤ 10 + C := by
    linarith [(le_abs_self _).trans (pos_bounded hb j)]
  simp only [shellStep, ← ordinate_le_iff_count]
  by_cases hj : ordinate j ≤ 8 * R
  · rw [if_pos hj]
    refine le_trans (b := (10 + C) * B) ?_
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.exp_pos _).le))
    by_cases hj' : j ∈ labels R
    · have hw : weight ordinate x j ≤ 1 := by
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hf : pos V j ≤ 5 * B := max_le (hi j hj') (by positivity)
      exact (mul_le_of_le_one_left (by positivity) hw).trans (by linarith)
    · rw [mul_comm (10 + C)]
      exact mul_le_mul ((inner_far hR hl hu hj').trans hB) ht (by positivity) hp.le
  · rw [if_neg hj, zero_add, mul_assoc (10 + C), mul_comm (10 + C)]
    exact mul_le_mul ((inner_tail hR hl hu (not_le.mp hj).le).trans
      (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)) ht (by positivity) (by positivity)

private theorem sample_sum {V : ℕ → ℝ} {i : ℕ} {x R B C δ : ℝ}
    (hx : ordinate i = x) (hR : 0 < R) (hl : 5 / 4 * R ≤ x) (hu : x ≤ 7 / 4 * R)
    (hB : Real.exp (-R / 100) ≤ B) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hd : δ ≤ C) (hdB : δ ≤ C * B)
    (hb : MellinSamplePositive.Bounded V) (hi : ∀ j ∈ labels R, V j ≤ 5 * B)
    (hs : |avg ordinate x V| ≤ δ) :
    |V i| ≤ ((10 + C) * B) * ((Ncount 0 (8 * R) : ℝ) + ∑' j, Real.exp (-ordinate j / 4)) := by
  have hx' : 0 < x := by linarith
  have hw := weight_sum x hx'
  have hsum := (shellStep_summable (8 * R)).add exp_label_sum
  have hf : Summable (fun j => weight ordinate x j * (2 * pos V j + δ)) := by
    refine (((weighted_summable hw (pos_bounded hb)).mul_left 2).add (hw.mul_right δ)).congr ?_
    intro j
    ring
  refine (self_sample hx hx' hb hs).trans ?_
  rw [← shellStep_sum, ← (shellStep_summable (8 * R)).tsum_add exp_label_sum,
    ← hsum.tsum_mul_left]
  exact hf.tsum_le_tsum (sample_majorant hR hl hu hB hC hδ hd hdB hb hi)
    (hsum.mul_left _)

private theorem count_square :
    ∀ᶠ R : ℝ in atTop, (Ncount 0 (8 * R) : ℝ) ≤ (8 * R)^2 := by
  have hc := eventually_count_le_log_of_lt (c := 1)
    (by rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith [Real.pi_gt_d6])
  have ht : Tendsto (fun R : ℝ => 8 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 8)
  filter_upwards [ht.eventually hc, eventually_gt_atTop (0:ℝ)] with R h hR
  have h8 : 0 < 8 * R := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h8) h8.le]

private theorem absorb_count {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ R : ℝ in atTop,
      (10 + C) * ((Ncount 0 (8 * R) : ℝ) + ∑' j, Real.exp (-ordinate j / 4)) ≤
        Real.exp (d / 2 * Real.sqrt R) := by
  let M := ∑' j, Real.exp (-ordinate j / 4)
  let K := (10 + C) * 65
  have ht := (Real.tendsto_exp_div_pow_atTop 4).comp
    (Real.tendsto_sqrt_atTop.const_mul_atTop (show 0 < d / 2 by positivity))
  filter_upwards [count_square, eventually_ge_atTop M, eventually_ge_atTop (1:ℝ),
    ht.eventually (eventually_ge_atTop (K / (d / 2)^4))] with R hc hM hR he
  have hR0 : 0 < R := by linarith
  change K / (d / 2)^4 ≤ Real.exp (d / 2 * Real.sqrt R) / (d / 2 * Real.sqrt R)^4 at he
  rw [le_div_iff₀ (by positivity), mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity),
    show Real.sqrt R ^ 4 = R ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hR0.le]] at he
  refine le_trans ?_ he
  change (10 + C) * ((Ncount 0 (8 * R) : ℝ) + M) ≤ (10 + C) * 65 * R^2
  rw [mul_assoc (10 + C)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Interior samples are small in absolute value if their common one-sided
bound has sufficiently large logarithmic loss. The constants are independent
of the set of radii satisfying that condition. -/
theorem inner_samples (rh : RiemannHypothesis) (P Q : Law) {p : ℝ → ℝ}
    (hp : ∀ R, 0 ≤ p R)
    (hh : ∀ᶠ R : ℝ in atTop, ∀ j ∈ labels R,
      vGap P Q (ordinate j) ≤ p R + 4 * Real.exp (-4 * R)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R : ℝ in atTop, Real.sqrt R ≤ loss (p R) R →
      ∀ j : ℕ, 5 / 4 * R ≤ ordinate j → ordinate j ≤ 7 / 4 * R →
        |vGap P Q (ordinate j)| ≤ threshold d p R := by
  obtain ⟨K, c, hK, hc, h⟩ := signed_average_decay (comparison rh)
  let V := fun j => vGap P Q (ordinate j)
  let C := K + 1
  have hC : 0 < C := by unfold C; linarith
  let d := min c (1 / 100)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hdc : d ≤ c := min_le_left _ _
  have hd1 : d ≤ 1 / 100 := min_le_right _ _
  have hs : ∀ᶠ x : ℝ in atTop, |avg ordinate x V| ≤ C * Real.exp (-c * x) := by
    filter_upwards [h] with x hx
    have ht := hx (P : Measure unitInterval) (Q : Measure unitInterval)
      (by infer_instance) (by infer_instance)
    unfold avg
    rw [div_eq_inv_mul]
    exact ht.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith : K ≤ C)
      (Real.exp_pos _).le)
  obtain ⟨u, hu⟩ := eventually_atTop.1 hs
  refine ⟨d, hd,?_⟩
  filter_upwards [hh, eventually_ge_atTop u, eventually_gt_atTop (0:ℝ),
    absorb_count hC hd] with R hR huR hpos hcnt hg i hi hi'
  let L := loss (p R) R
  have hL : 0 < L := (Real.sqrt_pos.2 hpos).trans_le hg
  have hLR : L ≤ R := loss_le (hp R) hpos.le
  let B := Real.exp (-d * L)
  have hB : Real.exp (-R / 100) ≤ B := Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hd1 hL.le])
  have hb : ∀ j ∈ labels R, V j ≤ 5 * B := by
    intro j hj
    have h₁ : p R ≤ B := (le_exp_loss (hp R) hL).trans
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd1 hL.le]))
    have h₂ : Real.exp (-4 * R) ≤ B := (Real.exp_le_exp.mpr (by linarith :
      -4 * R ≤ -R / 100)).trans hB
    exact (hR j hj).trans (by linarith)
  have hx : 0 < ordinate i := label_positive i
  have hδ : Real.exp (-c * ordinate i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hx.le)
  have hδB : Real.exp (-c * ordinate i) ≤ B := Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul hdc (show L ≤ ordinate i by linarith) hL.le hc.le])
  have H := sample_sum (i := i) (δ := C * Real.exp (-c * ordinate i))
    rfl hpos hi hi' hB hC (by positivity)
    (mul_le_of_le_one_right hC.le hδ) (mul_le_mul_of_nonneg_left hδB hC.le)
    (show MellinSamplePositive.Bounded V from fun j => vGap_bound P Q _)
    hb (hu (ordinate i) (by linarith))
  refine H.trans ?_
  rw [mul_comm (10 + C), mul_assoc, threshold, max_eq_right hg]
  apply (mul_le_mul_of_nonneg_left hcnt (by unfold B; positivity : 0 ≤ B)).trans
  unfold B
  rw [← Real.exp_add, Real.exp_le_exp]
  change -d * L + d / 2 * Real.sqrt R ≤ -(d / 2) * L
  nlinarith only [mul_le_mul_of_nonneg_left (show Real.sqrt R ≤ L from hg) hd.le]

end RiemannResearch.Analysis.UnitProbe.TwoPrime

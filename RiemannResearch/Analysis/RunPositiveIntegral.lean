import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunPrimeEdge
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact positive integral criterion for finite prime sums

Source: user-provided argument, Prime Windows and Fixed Zeros, §3.
All limits in time have a fixed slope. The positive integral is an extended
Lebesgue integral, including at the boundary rate.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def attenuated (j : ℕ) (b t : ℝ) : ℝ := Real.exp (-(t*b)) * runReading j t

def positiveIntegral (j : ℕ) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (1:ℝ), ENNReal.ofReal (1/(1 + (attenuated j b t)^2))

theorem attenuated_bounded {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hd : slopeRate j ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, |attenuated j b t| ≤ C := by
  obtain ⟨B,hB,h⟩ := traceJet_bounded (j:=j) (d:=b)
    (fun _ hz => (rate_le_slopeRate hz).trans hd) 0
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [reading_error hj,eventually_ge_atTop (0:ℝ)] with t he ht
  have h1 := h 0 le_rfl t ht
  rw [traceJet_zero] at h1
  have h2 : |Real.exp (-(t*b)) * (runReading j t - runTrace j t)| ≤ 1 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ht ((slopeRate_nonneg j).trans hd)))) (abs_nonneg _) he
  rw [mul_sub] at h2
  unfold attenuated
  linarith [abs_sub_abs_le_abs_sub (Real.exp (-(t*b))*runReading j t)
    (Real.exp (-(t*b))*runTrace j t)]


theorem tail_integral_top {f : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, ENNReal.ofReal c ≤ f t) :
    (∫⁻ t in Ici (1:ℝ), f t) = ⊤ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  apply top_unique
  calc
    ⊤ = ∫⁻ _t in Ici (max T 1), ENNReal.ofReal c := by
      rw [setLIntegral_const,Real.volume_Ici,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    _ ≤ ∫⁻ t in Ici (max T 1), f t :=
      setLIntegral_mono' measurableSet_Ici fun t ht => hT t ((le_max_left _ _).trans ht)
    _ ≤ _ := lintegral_mono_set (Ici_subset_Ici.mpr (le_max_right _ _))

/-- An arbitrary bounded nonnegative test may be used if its cost off the
small set is summable over integer windows. -/
theorem integral_lt_top_of_smallSet {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b)
    (hd : b < slopeRate j) {f : ℝ → ℝ≥0∞} (hu : ∀ t, f t ≤ 1)
    {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hs : Summable g)
    (hoff : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (n : ℝ) (n + 1),
      Real.exp (t * b) < |runReading j t| → f t ≤ ENNReal.ofReal (g n)) :
    (∫⁻ t in Ici (1:ℝ), f t) < ⊤ := by
  obtain ⟨C,hC,h⟩ := prime_smallSet_decay hj hb hd
  let a := (slopeRate j-b)/(jetOrder j:ℝ)
  have ha : 0 < a := div_pos (sub_pos.mpr hd) (Nat.cast_pos.mpr (jetOrder_pos (hb.trans_lt hd)))
  let u := fun n : ℕ => C * Real.exp (-a)^n + g n
  have hu' (n : ℕ) : 0 ≤ u n := add_nonneg (by positivity) (hg n)
  have hs' : Summable u :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left C).add hs
  let I := fun n : ℕ => Icc (n:ℝ) (n+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop.eventually h).and hoff)
  have key (n : ℕ) (hn : N ≤ n) : (∫⁻ t in I n, f t) ≤ ENNReal.ofReal (u n) := by
    obtain ⟨h₁,h₂⟩ := hN n hn
    let S := smallSet j b n
    have he : volume S ≤ ENNReal.ofReal (C * Real.exp (-a)^n) := by
      rw [← Real.exp_nat_mul,mul_neg]
      exact h₁
    have hsm : (∫⁻ t in S, f t) ≤ volume S := by
      simpa only [setLIntegral_const,one_mul] using
        (setLIntegral_mono (s:=S) (μ:=volume) (g:=fun _ => (1:ℝ≥0∞))
          measurable_const (fun t _ => hu t))
    have hlg : (∫⁻ t in I n \ S, f t) ≤ ENNReal.ofReal (g n) := by
      calc
        _ ≤ ∫⁻ _t in I n \ S, ENNReal.ofReal (g n) := by
          apply setLIntegral_mono measurable_const
          rintro t ⟨ht,hn'⟩
          exact h₂ t ht (lt_of_not_ge fun he' =>
            hn' ⟨⟨ht.1,ht.2.trans (by linarith)⟩,he'⟩)
        _ ≤ ∫⁻ _t in I n, ENNReal.ofReal (g n) := lintegral_mono_set sdiff_subset
        _ = _ := by simp [I,Real.volume_Icc]
    unfold u
    rw [ENNReal.ofReal_add (by positivity) (hg n)]
    refine le_trans (lintegral_mono_set (show I n ⊆ S ∪ (I n \ S) from ?_)) ?_
    · intro x hx
      exact or_iff_not_imp_left.mpr fun hh => ⟨hx,hh⟩
    · exact (lintegral_union_le _ _ _).trans (add_le_add (hsm.trans he) hlg)
  have cover : Ici (1:ℝ) ⊆ Icc 0 (N:ℝ) ∪ ⋃ n : ℕ, I (n+N) := by
    intro x hx
    have hx' : 0 ≤ x := zero_le_one.trans hx
    rcases le_total x (N:ℝ) with he|he
    · exact Or.inl ⟨hx',he⟩
    · refine Or.inr (mem_iUnion.mpr ⟨⌊x⌋₊-N,?_⟩)
      rw [Nat.sub_add_cancel (Nat.le_floor he)]
      exact ⟨Nat.floor_le hx',(Nat.lt_floor_add_one x).le⟩
  apply lt_of_le_of_lt ((lintegral_mono_set cover).trans (lintegral_union_le _ _ _))
  apply ENNReal.add_lt_top.mpr
  constructor
  · apply lt_of_le_of_lt (setLIntegral_mono (g:=fun _ => (1:ℝ≥0∞))
      measurable_const (fun t _ => hu t))
    rw [setLIntegral_const,one_mul,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · apply lt_of_le_of_lt (lintegral_iUnion_le _ _)
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => key (n+N) (by omega)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hu' (n+N))
      ((summable_nat_add_iff N).mpr hs')]
    exact ENNReal.ofReal_lt_top

theorem positiveIntegral_iff {j : ℕ} (hj : 4 ≤ j) {b : ℝ} (hb : 0 ≤ b) :
    positiveIntegral j b = ⊤ ↔ slopeRate j ≤ b := by
  constructor
  · intro he
    by_contra! hd
    obtain ⟨c,hbc,hc⟩ := exists_between hd
    let a := c-b
    have ha : 0 < a := sub_pos.mpr hbc
    have hs := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    apply (ne_of_lt (integral_lt_top_of_smallSet (f:=fun t =>
      ENNReal.ofReal (1/(1 + (attenuated j b t)^2))) hj (hb.trans hbc.le) hc
      (fun t => ENNReal.ofReal_le_one.mpr (div_le_self zero_le_one
        (le_add_of_nonneg_right (sq_nonneg _)))) (fun n => by positivity) hs ?_)) he
    filter_upwards with n
    intro t ht ht'
    have hh : Real.exp (n*a) ≤ |attenuated j b t| := by
      rw [attenuated,abs_mul,abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ Real.exp (t*a) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.1 ha.le)
        _ = Real.exp (-(t*b)) * Real.exp (t*c) := by
          rw [← Real.exp_add]; unfold a; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht'.le (Real.exp_pos _).le
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_nat_mul, mul_neg,Real.exp_neg,one_div]
    apply (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr
    apply hh.trans
    nlinarith [sq_abs (attenuated j b t), sq_nonneg (|attenuated j b t| - 1/2)]
  · intro hd
    obtain ⟨C,hC,h⟩ := attenuated_bounded hj hd
    apply tail_integral_top (show 0 < 1/(1+C^2) by positivity)
    filter_upwards [h] with t ht
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2) _))

/-- Even irregular nonnegative thresholds converging to zero work.
The constant threshold case includes its endpoint. -/
theorem cofinal_integral_iff_strip {b : ℝ} (hb : 0 ≤ b) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ᶠ j in atTop, 0 ≤ u j) :
    (∃ᶠ j in atTop, positiveIntegral j (b + u j) = ⊤) ↔ maximalDisplacement ≤ b := by
  constructor
  · intro hf
    by_contra! h
    have ht := tendsto_const_nhds (x:=b) |>.add hu
    rw [add_zero] at ht
    obtain ⟨j,he,hj,hh,hl⟩ := (hf.and_eventually ((eventually_ge_atTop 4).and
      (hp.and (ht.eventually_lt slopeRate_tendsto h)))).exists
    exact hl.not_ge ((positiveIntegral_iff hj (add_nonneg hb hh)).mp he)
  · intro hd
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 4,hp] with j hj hh
    exact (positiveIntegral_iff hj (add_nonneg hb hh)).mpr
      ((slopeRate_le_displacement hj).trans (hd.trans (le_add_of_nonneg_right hh)))

theorem cofinal_positiveIntegral_iff_RH :
    (∃ᶠ j : ℕ in atTop, positiveIntegral j (1/(j:ℝ)) = ⊤) ↔ RiemannHypothesis := by
  simpa only [zero_add,show maximalDisplacement ≤ 0 ↔ RiemannHypothesis from
    ⟨fun h => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h maximalDisplacement_nonneg),
     fun h => (maximalDisplacement_eq_zero_iff_RH.mpr h).le⟩] using
    (cofinal_integral_iff_strip le_rfl
      (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun j => by positivity))

theorem cofinal_unscaled_integral_iff_RH :
    (∃ᶠ j : ℕ in atTop, positiveIntegral j 0 = ⊤) ↔ RiemannHypothesis := by
  simpa only [zero_add,show maximalDisplacement ≤ 0 ↔ RiemannHypothesis from
    ⟨fun h => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h maximalDisplacement_nonneg),
     fun h => (maximalDisplacement_eq_zero_iff_RH.mpr h).le⟩] using
    (cofinal_integral_iff_strip le_rfl (tendsto_const_nhds (x:=(0:ℝ)))
      (Eventually.of_forall fun _ => le_rfl))

#print axioms positiveIntegral_iff
#print axioms cofinal_positiveIntegral_iff_RH

end RiemannResearch.Analysis.PrimeRuns

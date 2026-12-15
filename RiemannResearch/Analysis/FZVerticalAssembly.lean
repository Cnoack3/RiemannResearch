import RiemannResearch.Analysis.FZVerticalBlock
import RiemannResearch.Analysis.FZAnnularEquivalence
import Mathlib.Tactic

/-!
# Assemble all height shells for the vertical moment

The right edge is summed in geometric progression. This keeps the entire
inner taper exponent. Only the finitely many initial rows use the zero
mollifier. See RH/FZVerticalAssembly.md.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate


theorem VerticalBlock.join {J : Finset ℤ} {α T z H A G A₁ A₂ G₁ G₂ : ℝ}
    (p : ℤ → Prop) [DecidablePred p]
    (h₁ : VerticalBlock (J.filter p) α T z H A₁ G₁)
    (h₂ : VerticalBlock (J.filter fun j => ¬ p j) α T z H A₂ G₂)
    (ha : A₁ + A₂ ≤ A) (hg : G₁ + G₂ ≤ G) :
    VerticalBlock J α T z H A G := by
  obtain ⟨f, hf, hfa, hfg⟩ := h₁
  obtain ⟨g, hh, hga, hgg⟩ := h₂
  let r := fun j => if p j then f j else g j
  have he (w : ℂ) : (∑ j ∈ J, ‖r j w‖ ^ 2) =
      (∑ j ∈ J.filter p, ‖f j w‖ ^ 2) + ∑ j ∈ J.filter (fun j => ¬p j), ‖g j w‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not J p (fun j => ‖r j w‖ ^ 2)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j hj => by simp [r, (Finset.mem_filter.mp hj).2])
      (Finset.sum_congr rfl fun j hj => by simp [r, (Finset.mem_filter.mp hj).2])
  refine ⟨r, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hp : p j
    · simpa [r, hp] using hf j (Finset.mem_filter.mpr ⟨hj, hp⟩)
    simpa [r, hp] using hh j (Finset.mem_filter.mpr ⟨hj, hp⟩)
  · intro w hw hi
    rw [he]
    exact (add_le_add (hfa w hw hi) (hga w hw hi)).trans ha
  intro w hw hi
  rw [he]
  exact (add_le_add (hfg w hw hi) (hgg w hw hi)).trans hg

theorem block_initial {J : Finset ℤ} {α T z H A G : ℝ} (ht : 1 < T)
    (ha : (J.card : ℝ) ≤ A) (hg : (J.card : ℝ) ≤ G) :
    VerticalBlock J α T z H A G := by
  refine ⟨fun _ _ => -1, fun j hj => ⟨⟨fun _ => 0, fun _ => analyticAt_const,
    fun _ => by simp⟩, fun _ _ => analyticAt_const, ?_⟩, ?_, ?_⟩
  · intro w hw
    simp only [norm_neg, norm_one]
    exact one_le_mul_of_one_le_of_one_le (show 1 ≤ rowConstant α by
      unfold rowConstant
      exact le_add_of_nonneg_left (by positivity)) (one_le_pow₀ ht.le)
  · intro w hw hi
    simpa using ha
  intro w hw hi
  simpa using hg

theorem shell_one (n : ℕ) : 1 ≤ shellRadius n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)

theorem shell_next (n : ℕ) : shellRadius (n + 1) = 4 / 3 * shellRadius n := pow_succ' _ _

theorem block_all {α H θ : ℝ} (ha : 0 < α) (hθ : θ < 1)
    (hs : FlatSamples α θ (H + 1 / α)) :
    ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ n ≥ N, ∀ T : ℝ, 1 < T → H + 1 ≤ T →
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ J ⊆ nodes α T z, (∀ j ∈ J, (j : ℝ) < shellRadius n) →
      VerticalBlock J α T z H (D * shellRadius n) (D * shellRadius n ^ (1 - θ)) := by
  obtain ⟨B, hB, hs⟩ := hs
  have hR : Tendsto shellRadius atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hs.and (hR.eventually (eventually_ge_atTop (α * (H + 2)))))
  have hd : 0 < 1 - θ := by linarith
  let q := (4 / 3 : ℝ) ^ (1 - θ) - 1
  have hq : 0 < q := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
  let D := 4 * shellRadius N + 3 * B + 288 / q
  have hr : 0 < shellRadius N := zero_lt_one.trans_le (shell_one _)
  have hD : 0 ≤ D := by unfold D; positivity
  have hD₁ : 4 * shellRadius N ≤ D := by unfold D; linarith [show 0 < 288 / q by positivity]
  have hD₂ : 3 * B ≤ D := by unfold D; linarith [show 0 < 288 / q by positivity]
  have hD₃ : 288 ≤ D * q := (div_le_iff₀ hq).mp (by unfold D; linarith)
  refine ⟨D, N, hD, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro T ht hh z hz J hJ hu
    have hc := (below_card hJ (shell_one N) (fun j hj => by linarith [hu j hj])).trans hD₁
    exact block_initial ht (hc.trans (le_mul_of_one_le_right hD (shell_one _)))
      (hc.trans (le_mul_of_one_le_right hD (Real.one_le_rpow (shell_one _) hd.le)))
  | succ n hn ih =>
    intro T ht hh z hz J hJ hu
    rw [shell_next] at hu ⊢
    obtain ⟨⟨X, Y, hx, hy, hy', hx', hs'⟩, hl⟩ := hN n hn
    refine VerticalBlock.join (fun j => (j : ℝ) < shellRadius n)
      (ih T ht hh z hz _ (fun _ hj => hJ (Finset.mem_filter.mp hj).1)
        fun j hj => (Finset.mem_filter.mp hj).2)
      (block_shell ha ht hh hz (fun _ hj => hJ (Finset.mem_filter.mp hj).1)
        (shell_one n) hl (fun j hj => le_of_not_gt (Finset.mem_filter.mp hj).2)
        (fun j hj => hu j (Finset.mem_filter.mp hj).1) hx hy hy' hx' hs') ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_right hD₂ (zero_le_one.trans (shell_one n))]
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans (shell_one n))]
    unfold q at hD₃
    linarith only [mul_le_mul_of_nonneg_right hD₃
      (Real.rpow_nonneg (zero_le_one.trans (shell_one n)) (1 - θ))]

theorem verticalMoment_of_flat {α κ H : ℝ} (ha : 0 < α) (hk : 6 < κ)
    (hs : FlatSamples α (6 / κ) (H + 1 / α)) : VerticalMoment α κ 8 H := by
  have hk0 : 0 < κ := by linarith
  have hθ : 6 / κ < 1 := (div_lt_one hk0).mpr hk
  let d := 1 - 6 / κ
  have hd : 0 ≤ d := sub_nonneg.mpr hθ.le
  obtain ⟨D, N, hD, hN⟩ := block_all ha hθ hs
  let W := 4 / 3 * (α + 1)
  have hw : 0 < W := by unfold W; positivity
  let K := rowConstant α
  let B := D * W + D * W ^ d + 4 * W * K ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hB₁ : D * W ≤ B := by
    unfold B
    linarith [show 0 ≤ D * W ^ d by positivity, show 0 ≤ 4 * W * K ^ 2 by positivity]
  have hB₂ : D * W ^ d ≤ B := by
    unfold B
    linarith [show 0 ≤ D * W by positivity, show 0 ≤ 4 * W * K ^ 2 by positivity]
  have hB₃ : 4 * W * K ^ 2 ≤ B := by
    unfold B
    linarith [show 0 ≤ D * W by positivity, show 0 ≤ D * W ^ d by positivity]
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (H + 1),
    eventually_ge_atTop (shellRadius N / α)] with T ht hh hn
  intro z hz
  have ht0 : 0 < T := by linarith
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near
    (show 1 ≤ α * T + 1 by linarith [mul_pos ha ht0]) (show 1 < (4 / 3 : ℝ) by norm_num)
  have hN' : N ≤ n + 1 := by
    by_contra! h
    have hnr : (4 / 3 : ℝ) ^ (n + 1) ≤ shellRadius N := pow_right_mono₀ (by norm_num) h.le
    linarith [(div_le_iff₀ ha).mp hn]
  have hr : shellRadius (n + 1) ≤ W * T := by
    rw [shell_next]
    unfold shellRadius W
    linarith
  have hj (j : ℤ) (h : j ∈ nodes α T z) : (j : ℝ) < shellRadius (n + 1) := by
    have he := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
    have hu : (j : ℝ) ≤ (⌊α * T⌋ : ℝ) + 1 := by exact_mod_cast he
    exact lt_of_le_of_lt (by linarith [Int.floor_le (α * T)]) hn₂
  obtain ⟨f, hf, hax, hgap⟩ := hN _ hN' T ht hh z hz _ (Finset.Subset.refl _) hj
  refine ⟨f, fun j h => (hf j h).1, fun j h => (hf j h).2.1, ?_, ?_, ?_⟩
  · intro w h₁ h₂
    exact (hax w h₁ h₂).trans ((mul_le_mul_of_nonneg_left hr hD).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hB₁ ht0.le))
  · intro w h
    have hcard := below_card (α:=α) (T := T) (z := z) (Finset.Subset.refl _) (shell_one (n + 1))
      (fun j hj' => by linarith [hj j hj', shell_one (n + 1)])
    refine (Finset.sum_le_sum (fun j hj' => pow_le_pow_left₀ (norm_nonneg _)
      ((hf j hj').2.2 w h) 2)).trans ?_
    have he : Real.exp (8 * Real.log T) = T ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log ht0]
    rw [Finset.sum_const, nsmul_eq_mul, he]
    refine (mul_le_mul_of_nonneg_right (show ((nodes α T z).card : ℝ) ≤ 4 * (W * T) by linarith)
      (sq_nonneg _)).trans ?_
    change 4 * (W * T) * (K * T ^ 4) ^ 2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right hB₃ (show 0 ≤ T ^ 9 by positivity)]
  intro w h₁ h₂
  refine (hgap w h₁ h₂).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans (shell_one _)) hr hd) hD).trans ?_)
  rw [Real.mul_rpow hw.le ht0.le, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hB₂ (Real.rpow_nonneg ht0.le d)).trans_eq ?_
  rw [Real.rpow_def_of_pos ht0, show Real.log T * d = Real.log T + -6 * (1 / κ) * Real.log T by
    unfold d; ring, Real.exp_add, Real.exp_log ht0, ← mul_assoc B T]

theorem fujii_of_flat {α κ H : ℝ} (ha : α ≠ 0) (hk : 6 < κ)
    (hw : 1 ≤ 2 * |α| * κ) (hH : 1 ≤ H) (hh : 8 + 6 ≤ 2 * (1 / κ) * H ^ 2)
    (h : FlatSamples |α| (6 / κ) (H + 1 / |α|)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |sharp α T x y| ≤ B ∧ T / (Ncount 0 T : ℝ) * |sharp α T x y| ≤ B / Real.log T :=
  fujii_improvement_of_moment ha (by linarith) hw (by norm_num) hH hh
    (verticalMoment_of_flat (abs_pos.mpr ha) hk h)

theorem annular_of_flat {α κ H c : ℝ} (ha : 0 < α) (hk : 6 < κ)
    (hw : 1 ≤ 2 * α * κ) (hH : 1 ≤ H) (hh : 8 + 6 ≤ 2 * (1 / κ) * H ^ 2)
    (h : FlatSamples α (6 / κ) (H + 1 / α)) (hc : 0 ≤ c) (hcost : c * κ < 1) :
    AnnularComparison α c := by
  have hk1 : 1 ≤ κ := by linarith
  have hs := samples_of_moment hk1 (by norm_num) hH hh (verticalMoment_of_flat ha hk h)
  have hm := sampledMean_of_vertical hk1 (by
    linarith [(div_le_one (show 0 < κ by linarith)).mpr hk1]) hs
  obtain ⟨B, hB⟩ := mass_of_sampledMean ha (by norm_num) hk1 hw hm hc hcost
  exact annularComparison_of_localMass ha hc hB

end RiemannResearch.Analysis.FZInterval

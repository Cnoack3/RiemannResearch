import RiemannResearch.Analysis.FZPrescribedMass
import Mathlib.Tactic

/-!
# Dyadic assembly for the critical line and an explicit initial segment bound
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

/-- A local mean on every sufficiently high dyadic interval. -/
def DyadicSampling (α l : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ S : ℝ in atTop, ∃ X Y : ℕ, 1 ≤ X ∧ X < Y ∧ (Y : ℝ) ≤ S ∧
      l * Real.log S ≤ Real.log X ∧
      ∀ (z : ℝ) (J : Finset ℤ), (∀ j ∈ J, node α z j ∈ Icc S (2 * S)) →
        FlatAxis J (node α z) (fun _ => X) (fun _ => Y) H (B * S)

/-- Split at half the largest occupied height, avoiding choices of a dyadic index. -/
theorem combine_blocks {U H B T p : ℝ} {t : ℤ → ℝ}
    (hU : H + 1 ≤ 2 * U) (hB : 0 ≤ B) (ht : 1 ≤ T)
    (hb : ∀ S : ℝ, U ≤ S → S ≤ T → ∀ K : Finset ℤ,
      (∀ j ∈ K, t j ∈ Icc S (2 * S)) →
      ∃ X Y : ℕ, 1 ≤ X ∧ X < Y ∧ (Y : ℝ) ≤ T ∧ p * Real.log T ≤ Real.log X ∧
        FlatAxis K t (fun _ => X) (fun _ => Y) H (B * S))
    (J : Finset ℤ) (V : ℝ) (hv : 0 ≤ V) (hV : V ≤ T + 1)
    (hJ : ∀ j ∈ J, t j ∈ Icc (2 * U) V) (hu : 0 ≤ U) :
    ∃ X Y : ℤ → ℕ, FlatRange J t X Y T p H ∧ FlatAxis J t X Y H (B * V) := by
  classical
  induction J using Finset.strongInductionOn generalizing V with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h | h
    · subst J
      refine ⟨fun _ => 0, fun _ => 0, ⟨by simp, by simp, by simp⟩, ?_⟩
      intro y _
      simpa using mul_nonneg hB hv
    obtain ⟨i, hi, hm⟩ := Finset.exists_max_image J t h
    let S := t i / 2
    have he : 2 * S = t i := by unfold S; ring
    have hs : U ≤ S := by linarith [(hJ i hi).1]
    have hs' : S ≤ T := by linarith [(hJ i hi).2]
    let K := J.filter (fun j => S ≤ t j)
    have hk : K ⊆ J := Finset.filter_subset _ _
    have hi' : i ∈ K := Finset.mem_filter.mpr ⟨hi, by linarith⟩
    have hlt : J \ K ⊂ J := ⟨Finset.sdiff_subset, fun he' =>
      (Finset.mem_sdiff.mp (he' hi)).2 hi'⟩
    obtain ⟨X, Y, hr, ha⟩ := ih _ hlt S (hu.trans hs) (by linarith) (by
      intro j hj
      obtain ⟨hj', hn⟩ := Finset.mem_sdiff.mp hj
      exact ⟨(hJ j hj').1, le_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hj', h⟩)⟩)
    obtain ⟨x, y, hx, hy, hy', hx', hxy⟩ := hb S hs hs' K (by
      intro j hj
      rw [he]
      exact ⟨(Finset.mem_filter.mp hj).2, hm _ (hk hj)⟩)
    let X' := fun j => if j ∈ K then x else X j
    let Y' := fun j => if j ∈ K then y else Y j
    refine ⟨X', Y', ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun j hj => ⟨hU.trans (hJ j hj).1, (hJ j hj).2.trans hV⟩
    · intro j hj
      by_cases hj' : j ∈ K
      · simpa [X', Y', hj'] using And.intro hx (And.intro hy hy')
      · simpa [X', Y', hj'] using hr.length j (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    · intro j hj
      by_cases hj' : j ∈ K
      · simpa [X', hj'] using hx'
      · simpa [X', hj'] using hr.start j (Finset.mem_sdiff.mpr ⟨hj, hj'⟩)
    · intro u hu'
      rw [← Finset.sum_sdiff hk]
      refine le_trans (b := B * S + B * S) (add_le_add ?_ ?_) ?_
      · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (ha u hu')
        intro j hj
        simp [X', Y', (Finset.mem_sdiff.mp hj).2]
      · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hxy u hu')
        intro j hj
        simp [X', Y', hj]
      · linarith only [mul_le_mul_of_nonneg_left
          (show 2 * S ≤ V from he.trans_le (hJ i hi).2) hB]

theorem initial_nodes {α T z U : ℝ} (ha : 0 < α) (hz : 0 ≤ z) (hu : 1 ≤ U) :
    (((nodes α T z) \ (nodes α T z).filter (fun j => 2 * U ≤ node α z j)).card : ℝ) ≤
      (2 * α + 2) * U := by
  have hr : 0 ≤ 2 * α * U := by have := zero_lt_one.trans_le hu; positivity
  have hsub : nodes α T z \ (nodes α T z).filter (fun j => 2 * U ≤ node α z j) ⊆
      Finset.Icc (-1 : ℤ) ⌊2 * α * U⌋ := by
    intro j hj
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hj
    have he : node α z j < 2 * U :=
      lt_of_not_ge fun h' => hn (Finset.mem_filter.mpr ⟨h, h'⟩)
    rw [node, div_lt_iff₀ ha] at he
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1,
      Int.le_floor.mpr (by linarith)⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  rw [Int.card_Icc]
  have h0 := Int.floor_nonneg.mpr hr
  have hi : (0 : ℤ) ≤ ⌊2 * α * U⌋ + 1 - -1 := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]
  push_cast
  linarith [Int.floor_le (2 * α * U)]

theorem flatSampling_of_dyadic {α l p : ℝ} (ha : 0 < α) (hp : 0 < p) (hl : p < l)
    (hs : DyadicSampling α l) : FlatSampling α p := by
  intro H hH
  obtain ⟨B, hB, h⟩ := hs H hH
  have hl0 := hp.trans hl
  let ρ := p / l
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ < 1 := (div_lt_one hl0).mpr hl
  let C := 2 * B + (2 * α + 2)
  have hc : 2 * B ≤ C := le_add_of_nonneg_right (by positivity)
  have hc' : 2 * α + 2 ≤ C := le_add_of_nonneg_left (by positivity)
  have hu : Tendsto (fun T : ℝ => Real.exp (ρ * Real.log T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hr)
  obtain ⟨S₀, hS⟩ := eventually_atTop.1 h
  refine ⟨C, 1 - ρ, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hu.eventually (eventually_ge_atTop S₀),
    hu.eventually (eventually_ge_atTop (H + 1))] with T ht hS₀ hU
  let U := Real.exp (ρ * Real.log T)
  change S₀ ≤ U at hS₀
  change H + 1 ≤ U at hU
  have ht0 := zero_lt_one.trans ht
  intro z hz
  let J := (nodes α T z).filter (fun j => 2 * U ≤ node α z j)
  have hj : ∀ j ∈ J, node α z j ∈ Icc (2 * U) (T + 1) := by
    intro j hj'
    obtain ⟨hj'', hj'''⟩ := Finset.mem_filter.mp hj'
    exact ⟨hj''', (le_abs_self _).trans (Finset.mem_filter.mp hj'').2⟩
  obtain ⟨X, Y, hrange, haxis⟩ := combine_blocks (H := H) (p := p)
    (by linarith : H + 1 ≤ 2 * U) hB ht.le (by
      intro S hu' hs' K hk
      obtain ⟨X, Y, hx, hy, hy', hx', haxis⟩ := hS S (hS₀.trans hu')
      refine ⟨X, Y, hx, hy, hy'.trans hs', ?_, haxis z K hk⟩
      have hlog := Real.log_le_log (Real.exp_pos _) hu'
      rw [Real.log_exp] at hlog
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hlog hl0.le).trans hx')
      unfold ρ
      field_simp
      exact le_rfl) J (T + 1) (by positivity) le_rfl hj (by linarith)
  refine ⟨J, X, Y, Finset.filter_subset _ _, ?_, hrange, ?_⟩
  · have he : T * Real.exp (-(1 - ρ) * Real.log T) = U := by
      unfold U
      conv_lhs => lhs; rw [← Real.exp_log ht0]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc, he]
    exact (initial_nodes ha hz.1 (by linarith : 1 ≤ U)).trans
      (mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg _))
  · intro u hu'
    refine (haxis u hu').trans ?_
    linarith only [mul_le_mul_of_nonneg_right hc ht0.le, mul_le_mul_of_nonneg_left ht.le hB]

#print axioms flatSampling_of_dyadic

end RiemannResearch.Analysis.FZInterval

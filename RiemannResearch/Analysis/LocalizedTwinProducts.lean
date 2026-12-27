import Lean.Util.CollectAxioms
import Mathlib.Tactic.LinearCombination
import RiemannResearch.Analysis.FixedTupleNormalization
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.LocalizedTwinProducts

theorem product_reading_error (a b r s e : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hr : |r - a| ≤ e) (hs : |s - b| ≤ e) :
    |r * s - a * b| ≤ 2 * e + e ^ 2 := by
  have he : 0 ≤ e := (abs_nonneg _).trans hr
  rw [show r * s - a * b =
    (r - a) * b + a * (s - b) + (r - a) * (s - b) by ring]
  calc
    _ ≤ |(r - a) * b + a * (s - b)| + |(r - a) * (s - b)| := abs_add_le _ _
    _ ≤ (|(r - a) * b| + |a * (s - b)|) + |(r - a) * (s - b)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ e * 1 + 1 * e + e * e := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add
        (add_le_add (mul_le_mul hr hb1 hb he)
          (mul_le_mul ha1 hs (abs_nonneg _) zero_le_one))
        (mul_le_mul hr hs (abs_nonneg _) he)
    _ = _ := by ring

theorem weighted_product_reading_error {ι : Type*}
    (I : Finset ι) (a b r s w : ι → ℝ) (M e : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ha1 : ∀ i ∈ I, a i ≤ 1)
    (hb : ∀ i ∈ I, 0 ≤ b i) (hb1 : ∀ i ∈ I, b i ≤ 1)
    (hr : ∀ i ∈ I, |r i - a i| ≤ e) (hs : ∀ i ∈ I, |s i - b i| ≤ e)
    (hw : ∀ i ∈ I, |w i| ≤ M) :
    |(∑ i ∈ I, w i * (r i * s i)) - ∑ i ∈ I, w i * (a i * b i)| ≤
      (I.card : ℝ) * (M * (2 * e + e ^ 2)) := by
  have hp : ∀ i ∈ I, |w i * (r i * s i - a i * b i)| ≤ M * (2 * e + e ^ 2) := by
    intro i hi
    rw [abs_mul]
    exact mul_le_mul (hw i hi)
      (product_reading_error _ _ _ _ _ (ha i hi) (ha1 i hi) (hb i hi) (hb1 i hi)
        (hr i hi) (hs i hi))
      (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ i ∈ I, |w i * (r i * s i - a i * b i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le I (fun i => w i * (r i * s i - a i * b i)))
    _ ≤ ∑ _i ∈ I, M * (2 * e + e ^ 2) := Finset.sum_le_sum hp
    _ = _ := by simp [nsmul_eq_mul]

/--
info: 'RiemannResearch.Analysis.LocalizedTwinProducts.weighted_product_reading_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_product_reading_error

def properPowerCover (B K : ℕ) : Finset ℕ :=
  ((Finset.range B).product (Finset.range K)).image (fun p => (p.1 + 1) ^ (p.2 + 2))

theorem card_properPowerCover_le (B K : ℕ) :
    (properPowerCover B K).card ≤ B * K := by
  unfold properPowerCover
  exact Finset.card_image_le.trans (by simp)

theorem proper_power_mem_cover (B K Y b k : ℕ)
    (hb : 2 ≤ b) (hk : 2 ≤ k) (hpow : b ^ k ≤ Y)
    (hB : Y < (B + 1) ^ 2) (hK : Y < 2 ^ (K + 2)) :
    b ^ k ∈ properPowerCover B K := by
  have hbB : b ≤ B := by
    by_contra h
    have hle : B + 1 ≤ b := by omega
    have hsq : (B + 1) ^ 2 ≤ b ^ 2 := by gcongr
    have hmono : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
    exact (not_le_of_gt hB) (hsq.trans (hmono.trans hpow))
  have hkK : k < K + 2 := by
    by_contra h
    have hle : K + 2 ≤ k := by omega
    have htwo : 2 ^ (K + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    have hmono : 2 ^ k ≤ b ^ k := by gcongr
    exact (not_le_of_gt hK) (htwo.trans (hmono.trans hpow))
  apply Finset.mem_image.mpr
  have h1 : b - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have h2 : k - 2 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have he : (b - 1 + 1) ^ (k - 2 + 2) = b ^ k := by
    rw [show b - 1 + 1 = b by omega, show k - 2 + 2 = k by omega]
  exact ⟨(b - 1, k - 2), Finset.mem_product.mpr ⟨h1, h2⟩, he⟩

theorem weighted_two_site_cover_error
    (I C : Finset ℕ) (a b ap bp w : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ n ∈ I, |w n| ≤ M)
    (ha : ∀ n ∈ I, 0 ≤ a n ∧ a n ≤ 1)
    (hb : ∀ n ∈ I, 0 ≤ b n ∧ b n ≤ 1)
    (hap : ∀ n ∈ I, 0 ≤ ap n ∧ ap n ≤ 1)
    (hbp : ∀ n ∈ I, 0 ≤ bp n ∧ bp n ≤ 1)
    (hleft : ∀ n ∈ I, n ∉ C → a n = ap n)
    (hright : ∀ n ∈ I, n + 2 ∉ C → b n = bp n) :
    |(∑ n ∈ I, w n * (a n * b n)) - ∑ n ∈ I, w n * (ap n * bp n)| ≤
      (2 : ℝ) * (C.card : ℝ) * M := by
  let bad := C ∪ C.image (fun n => n - 2)
  have hcard : (I.filter fun n => n ∈ bad).card ≤ 2 * C.card := by
    have hsub : I.filter (fun n => n ∈ bad) ⊆ bad :=
      fun _ hn => (Finset.mem_filter.mp hn).2
    calc
      _ ≤ bad.card := Finset.card_le_card hsub
      _ ≤ C.card + (C.image fun n => n - 2).card := Finset.card_union_le _ _
      _ ≤ 2 * C.card := by
        have h := Finset.card_image_le (s := C) (f := fun n => n - 2)
        omega
  have hEq : ∀ n ∈ I, n ∉ bad →
      w n * (a n * b n) = w n * (ap n * bp n) := by
    intro n hn hnb
    have hn0 : n ∉ C := fun h => hnb (Finset.mem_union.mpr (Or.inl h))
    have hn2 : n + 2 ∉ C := by
      intro h
      apply hnb
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨n + 2, h, by omega⟩))
    rw [hleft n hn hn0, hright n hn hn2]
  have hError : ∀ n ∈ I, n ∈ bad →
      |w n * (a n * b n) - w n * (ap n * bp n)| ≤ M := by
    intro n hn _
    have hnon : 0 ≤ a n * b n := mul_nonneg (ha n hn).1 (hb n hn).1
    have hnon' : 0 ≤ ap n * bp n := mul_nonneg (hap n hn).1 (hbp n hn).1
    have hle : a n * b n ≤ 1 := by
      simpa using mul_le_mul (ha n hn).2 (hb n hn).2 (hb n hn).1 zero_le_one
    have hle' : ap n * bp n ≤ 1 := by
      simpa using mul_le_mul (hap n hn).2 (hbp n hn).2 (hbp n hn).1 zero_le_one
    have hab : |a n * b n - ap n * bp n| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul (hw n hn) hab (abs_nonneg _) hM).trans_eq (mul_one M)
  apply (FixedTuple.abs_weighted_sub_le I bad _ _ M hEq hError).trans
  apply mul_le_mul_of_nonneg_right _ hM
  exact_mod_cast hcard

theorem weighted_readings_to_two_site_cover
    (I C : Finset ℕ) (a b ap bp r s w : ℕ → ℝ) (M e : ℝ)
    (hM : 0 ≤ M) (hw : ∀ n ∈ I, |w n| ≤ M)
    (ha : ∀ n ∈ I, 0 ≤ a n ∧ a n ≤ 1)
    (hb : ∀ n ∈ I, 0 ≤ b n ∧ b n ≤ 1)
    (hap : ∀ n ∈ I, 0 ≤ ap n ∧ ap n ≤ 1)
    (hbp : ∀ n ∈ I, 0 ≤ bp n ∧ bp n ≤ 1)
    (hr : ∀ n ∈ I, |r n - a n| ≤ e)
    (hs : ∀ n ∈ I, |s n - b n| ≤ e)
    (hleft : ∀ n ∈ I, n ∉ C → a n = ap n)
    (hright : ∀ n ∈ I, n + 2 ∉ C → b n = bp n) :
    |(∑ n ∈ I, w n * (r n * s n)) - ∑ n ∈ I, w n * (ap n * bp n)| ≤
      (I.card : ℝ) * (M * (2 * e + e ^ 2)) + 2 * (C.card : ℝ) * M := by
  let R := ∑ n ∈ I, w n * (r n * s n)
  let A := ∑ n ∈ I, w n * (a n * b n)
  let P := ∑ n ∈ I, w n * (ap n * bp n)
  change |R - P| ≤ _
  rw [show R - P = (R - A) + (A - P) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (weighted_product_reading_error I a b r s w M e
      (fun n hn => (ha n hn).1) (fun n hn => (ha n hn).2)
      (fun n hn => (hb n hn).1) (fun n hn => (hb n hn).2) hr hs hw)
    (weighted_two_site_cover_error I C a b ap bp w M hM hw ha hb hap hbp hleft hright))

/-- info: 'RiemannResearch.Analysis.LocalizedTwinProducts.weighted_readings_to_two_site_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_readings_to_two_site_cover

/-- info: 'RiemannResearch.Analysis.LocalizedTwinProducts.card_properPowerCover_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_properPowerCover_le

/-- info: 'RiemannResearch.Analysis.LocalizedTwinProducts.proper_power_mem_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proper_power_mem_cover

/-- info: 'RiemannResearch.Analysis.LocalizedTwinProducts.weighted_two_site_cover_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_two_site_cover_error

theorem centered_square_split_pointwise (P₀ P₂ S₀ S₂ R₀ R₂ c₀ c₂ : ℝ)
    (hp : S₀ * P₂ = 0) (hs : S₀ * S₂ = 0) :
    (P₀ + S₀ + R₀ - c₀) * (P₂ + S₂ + R₂ - c₂) - (P₀ - c₀) * (P₂ - c₂) =
      S₂ * (P₀ - c₀) - S₀ * c₂ +
        R₀ * (P₂ + S₂ + R₂ - c₂) + (P₀ + S₀ - c₀) * R₂ := by
  linear_combination hp + hs

theorem centered_square_tail_bound (w M a b r s : ℝ)
    (hw : |w| ≤ M) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |w * (r * b + a * s)| ≤ M * (r + s) := by
  rw [abs_mul]
  refine mul_le_mul hw ?_ (abs_nonneg _) ((abs_nonneg w).trans hw)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
  simpa only [mul_one, one_mul] using add_le_add
    (mul_le_mul_of_nonneg_left hb hr) (mul_le_mul_of_nonneg_right ha hs)

end RiemannResearch.Analysis.LocalizedTwinProducts

#print axioms RiemannResearch.Analysis.LocalizedTwinProducts.centered_square_split_pointwise
#print axioms RiemannResearch.Analysis.LocalizedTwinProducts.centered_square_tail_bound

run_cmd do
  for decl in [``RiemannResearch.Analysis.LocalizedTwinProducts.centered_square_split_pointwise,
      ``RiemannResearch.Analysis.LocalizedTwinProducts.centered_square_tail_bound] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

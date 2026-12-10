import RiemannResearch.Analysis.FMZCriticalSobolev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Dyadic shell computations for the critical FMZ test. Shell index `j` here
denotes shell `j + 1` in §2 of `FMZ_Sobolev_Endpoint.md`. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZDyadicShells

def shellMass (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * 2^(j+1))

/-- Absolute mass of the included shells at the strict cutoff `c·2^(j+1)`. -/
def tailMass (j : ℕ) : ℝ := ∑' h : ℕ, shellMass (j + h)

theorem normalized_tail_eq (j : ℕ) :
    ((j : ℝ) + 1) * 2^(j+1) * tailMass j =
    ∑' h : ℕ, (1 / 2 : ℝ)^h * (((j : ℝ) + 1) / ((j : ℝ) + 1 + h)) := by
  rw [tailMass, ← tsum_mul_left]
  apply tsum_congr
  intro h
  have he : j + h + 1 = (j + 1) + h := by omega
  simp only [shellMass, he, Nat.cast_add, pow_add, div_pow, one_pow]
  have h₁ : (j : ℝ) + h + 1 ≠ 0 := by positivity
  have h₂ : (j : ℝ) + 1 + h ≠ 0 := by positivity
  field_simp
  ring

/-- For physical shell index `j+1` the error in the normalized mass is at most `2/(j+1)`. -/
theorem normalized_tail_error_le (j : ℕ) :
    |2 - ((j : ℝ) + 1)*2^(j+1)*tailMass j| ≤ 2/((j : ℝ)+1) := by
  let r : ℝ := 1/2
  let n : ℝ := (j : ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 ≤ r := by norm_num [r]
  have hg : HasSum (fun h : ℕ => r^h) 2 := by
    convert (hasSum_geometric_of_lt_one hr (by norm_num [r])) using 1 <;> norm_num [r]
  have hd : HasSum (fun h : ℕ => (h : ℝ)*r^h) 2 := by
    have H := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by norm_num [r] : ‖r‖ < 1)
    have hm : r / (1 - r)^2 = 2 := by norm_num [r]
    rw [hm] at H
    exact H
  let f := fun h : ℕ => r^h*(n/(n+h))
  have fp (h : ℕ) : 0 ≤ f h := mul_nonneg (pow_nonneg hr _) (div_nonneg hn.le (by positivity))
  have fl (h : ℕ) : f h ≤ r^h := by
    have H : n/(n+h) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
    simpa using mul_le_mul_of_nonneg_left H (pow_nonneg hr h)
  have hf : Summable f := hg.summable.of_norm_bounded (fun h => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fp h)]
    exact fl h)
  have hdiff : (∑' h : ℕ, (r^h-f h)) = 2 - ((j : ℝ)+1)*2^(j+1)*tailMass j := by
    rw [hg.summable.tsum_sub hf, hg.tsum_eq, normalized_tail_eq] <;> rfl
  rw [← hdiff, abs_of_nonneg (tsum_nonneg fun h => sub_nonneg.mpr (fl h))]
  have hd' := hd.mul_right n⁻¹
  have H : tsum (fun h : ℕ => r^h - f h) ≤ tsum (fun h : ℕ => ((h:ℝ)*r^h)*n⁻¹) :=
    (hg.summable.sub hf).tsum_le_tsum (fun h => by
      have hden : 0 < n+h := by positivity
      have haux : (h:ℝ)/(n+h) ≤ (h:ℝ)/n :=
        div_le_div_of_nonneg_left (by positivity) hn (by simp)
      calc
        _ = r^h*((h:ℝ)/(n+h)) := by dsimp [f]; field_simp; ring
        _ ≤ r^h*((h:ℝ)/n) := mul_le_mul_of_nonneg_left haux (pow_nonneg hr _)
        _ = _ := by ring) hd'.summable
  rw [hd'.tsum_eq] at H
  simpa [n, div_eq_mul_inv] using H

private theorem index_tendsto :
    Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The normalized dyadic tail tends to exactly two. -/
theorem normalized_tail_tendsto :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) * 2^(j+1) * tailMass j) atTop (𝓝 2) := by
  let g := fun h : ℕ => (1 / 2 : ℝ)^h
  have hg : HasSum g 2 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)) using 1 <;> norm_num [g]
  let f := fun (j h : ℕ) => g h * (((j : ℝ) + 1) / ((j : ℝ) + 1 + h))
  have hp (h : ℕ) : Tendsto (fun j => f j h) atTop (𝓝 (g h)) := by
    have H : Tendsto (fun j : ℕ => (h : ℝ) / ((j : ℝ) + 1 + h)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ index_tendsto)
    have H' : Tendsto (fun j : ℕ => 1 - (h : ℝ) / ((j : ℝ) + 1 + h)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub H
    convert H'.const_mul (g h) using 1
    · funext j
      dsimp [f]
      have Hden : (j : ℝ) + 1 + h ≠ 0 := by positivity
      field_simp
      <;> ring
    · simp
  have hb : ∀ᶠ j : ℕ in atTop, ∀ h, ‖f j h‖ ≤ g h := by
    apply Eventually.of_forall
    intro j h
    have H : ((j : ℝ) + 1) / ((j : ℝ) + 1 + h) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      simp
    change |g h * (((j : ℝ) + 1) / ((j : ℝ) + 1 + h))| ≤ g h
    rw [abs_of_nonneg (by dsimp [g]; positivity)]
    simpa using mul_le_mul_of_nonneg_left H (show 0 ≤ g h by dsimp [g]; positivity)
  simp_rw [normalized_tail_eq]
  simpa only [hg.tsum_eq] using
    (tendsto_tsum_of_dominated_convergence hg.summable hp hb)

/-- The bare absolute tail tends to zero after multiplication by the cutoff. -/
theorem weak_tail_tendsto (c : ℝ) :
    Tendsto (fun j : ℕ => c * 2^(j+1) * tailMass j) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ => c / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop index_tendsto
  convert H.mul normalized_tail_tendsto using 1
  · funext j
    have hn : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · norm_num

/-- The same absolute tail has exact nonzero logarithmic limit. -/
theorem logarithmic_tail_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => c * 2^(j+1) * Real.log (2*c*2^(j+1)) * tailMass j)
      atTop (𝓝 (2*c*Real.log 2)) := by
  have H : Tendsto (fun j : ℕ => Real.log (2*c) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop index_tendsto
  have H' : Tendsto (fun j : ℕ => c * (Real.log (2*c) / ((j : ℝ) + 1) + Real.log 2))
      atTop (𝓝 (c * Real.log 2)) := by
    simpa using (H.add_const (Real.log 2)).const_mul c
  convert H'.mul normalized_tail_tendsto using 1
  · funext j
    rw [Real.log_mul (by positivity : 2*c ≠ 0) (by positivity : (2:ℝ)^(j+1) ≠ 0),
      Real.log_pow]
    push_cast
    have hn : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · ring

/-- A full-dimensional lattice box with (R^d) sites and the coefficient
(1/(j R^{d+1})) has exactly the same mass for every dimension. -/
theorem box_mass {d R j : ℕ} (hR : 0 < R) (hj : 0 < j)
    (s : Finset (Fin d → ℤ)) (hcard : s.card = R^d) :
    (∑ _k ∈ s, 1 / ((j : ℝ) * (R : ℝ)^(d+1))) = 1 / ((j : ℝ) * R) := by
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
  rw [pow_succ]
  have hr : (R : ℝ) ≠ 0 := by positivity
  have hpr : (R : ℝ)^d ≠ 0 := pow_ne_zero _ hr
  field_simp

/-- Critical energy of a full-dimensional shell. -/
theorem box_energy_le {d R j : ℕ} (hR : 0 < R) (hj : 0 < j)
    (s : Finset (Fin d → ℤ)) (hcard : s.card = R^d)
    (hr : ∀ k ∈ s, ‖k‖ ≤ 2*(R : ℝ)) :
    (∑ k ∈ s, (1 / ((j : ℝ) * (R : ℝ)^(d+1)))^2 * (1+‖k‖)^(d+2)) ≤
      (3 : ℝ)^(d+2) / (j : ℝ)^2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc
    _ ≤ ∑ _k ∈ s, (1 / ((j : ℝ) * (R : ℝ)^(d+1)))^2 * (3*(R : ℝ))^(d+2) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (by linarith [hr k hk]) _
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, mul_pow, pow_add]
      have hr' : (R : ℝ) ≠ 0 := by positivity
      have hp : (R : ℝ)^d ≠ 0 := pow_ne_zero _ hr'
      field_simp

/-- The radial upper bound on the energy of all shells is summable. -/
theorem summable_box_bound (d : ℕ) :
    Summable (fun j : ℕ => (3 : ℝ)^(d+2) / ((j : ℝ) + 1)^2) := by
  have H := (summable_nat_add_iff 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa [div_eq_mul_inv] using H.mul_left ((3 : ℝ)^(d+2))

end RiemannResearch.Analysis.FMZDyadicShells

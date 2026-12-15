import RiemannResearch.Analysis.FZEulerSpectrum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Product coefficients of the pole-free section

Source: user-provided argument. Combine the two Euler lists before pushing
the (m,d) summation to n = m*d. Both upper cutoffs are retained.
-/

noncomputable section
open scoped Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

/-- The two copies of each multiple of four have total coefficient -3. -/
def sectionEntry (m : ℕ) : ℂ := 1 - (if 4 ∣ m then 4 else 0)

def sectionDivisors (X N n : ℕ) :=
  n.divisors.filter (fun d => d ≤ X ∧ n / d ≤ 4*N)

def sectionCoeff (X N n : ℕ) : ℂ :=
  ∑ d ∈ sectionDivisors X N n, sectionEntry (n/d) * taperEntry X d

theorem merge_section_lists (N : ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 (4*N), sectionEntry m * F m) =
      (∑ m ∈ Finset.Icc 1 (4*N), F m) + ∑ k ∈ Finset.Icc 1 N, -4 * F (4*k) := by
  have h : (∑ m ∈ (Finset.Icc 1 (4*N)).filter (fun m => 4 ∣ m), 4 * F m) =
      ∑ k ∈ Finset.Icc 1 N, 4 * F (4*k) := by
    symm
    apply Finset.sum_bij (fun k _ => 4*k)
    · intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩, dvd_mul_right _ _⟩
    · intro i _ j _ h
      omega
    · intro m hm
      obtain ⟨hm,k,rfl⟩ := Finset.mem_filter.mp hm
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
    · intros; rfl
  simp only [sectionEntry, sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.sum_filter, h, neg_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

theorem section_pushforward (X N : ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 (4*N), ∑ d ∈ Finset.Icc 1 X,
      sectionEntry m * taperEntry X d * F (m*d)) =
      ∑ n ∈ Finset.Icc 1 (4*N*X), sectionCoeff X N n * F n := by
  let P := (Finset.Icc 1 (4*N)) ×ˢ (Finset.Icc 1 X)
  let g : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have h : ∀ z ∈ P, g z ∈ Finset.Icc 1 (4*N*X) := by
    intro z hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hz
    obtain ⟨hu,hU⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv,hV⟩ := Finset.mem_Icc.mp hv
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hu hv,Nat.mul_le_mul hU hV⟩
  rw [← Finset.sum_product _ _ (fun z : ℕ × ℕ =>
    sectionEntry z.1 * taperEntry X z.2 * F (z.1*z.2)), ← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have hd (d : ℕ) (hd : d ∈ sectionDivisors X N n) :
      d ∣ n ∧ 0 < d ∧ d ≤ X ∧ n / d ≤ 4*N :=
    ⟨Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1,
      Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
  rw [sectionCoeff, Finset.sum_mul]
  symm
  apply Finset.sum_bij (fun d _ => (n/d,d))
  · intro d hmem
    obtain ⟨hd,hd',hX,hN⟩ := hd d hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) hd',hN⟩,
        Finset.mem_Icc.mpr ⟨hd',hX⟩⟩, Nat.div_mul_cancel hd⟩
  · intro i _ j _ h
    exact congrArg Prod.snd h
  · rintro ⟨m,d⟩ hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hm,hd⟩ := Finset.mem_product.mp hz
    obtain ⟨hd',hX⟩ := Finset.mem_Icc.mp hd
    change m*d = n at he
    have he' : n/d = m := by rw [← he,Nat.mul_div_cancel _ hd']
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨he ▸ dvd_mul_left d m, hn'.ne'⟩, hX, he'.symm ▸ (Finset.mem_Icc.mp hm).2⟩,
        Prod.ext he' rfl⟩
  · intro d hmem
    simp only [Nat.div_mul_cancel (hd d hmem).1]

/-- Value on the unrestricted divisor lattice. The coefficient at 1 is exceptional. -/
def initialTaper (X n : ℕ) : ℝ :=
  if n = 1 then 1 else ArithmeticFunction.vonMangoldt n / Real.log X

theorem unrestricted_taper {X : ℕ} (hx : 1 < X) (n : ℕ) :
    ∑ d ∈ n.divisors, taperEntry X d = (initialTaper X n : ℂ) := by
  have hl := (Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast hx)).ne'
  by_cases h : n = 1
  · subst n
    simp only [Nat.divisors_one, Finset.sum_singleton, taperEntry, Nat.cast_one,
      Real.log_one, sub_zero, div_self hl]
    simp [initialTaper]
  have hm : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta]
    simp [h]
  have hw := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  rw [initialTaper, if_neg h]
  calc
    _ = (↑(∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℝ) * Real.log X -
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) / Real.log X) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [taperEntry, ArithmeticFunction.log_apply]
      push_cast
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, hw, zero_mul,
        zero_sub, neg_neg]

theorem fourth_divisors {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => 4 ∣ n/d) =
      if 4 ∣ n then (n/4).divisors else ∅ := by
  by_cases h : 4 ∣ n
  · rw [if_pos h, ← Nat.divisors_filter_dvd_of_dvd hn.ne' (Nat.div_dvd_of_dvd h)]
    apply Finset.filter_congr
    intro d hd
    rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd),
      Nat.dvd_div_iff_mul_dvd h, Nat.mul_comm]
  · rw [if_neg h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    exact h (hd'.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))

theorem sectionCoeff_initial {X N n : ℕ} (hx : 1 < X) (hn : 0 < n)
    (hnx : n ≤ X) (hnN : n ≤ 4 * N) :
    sectionCoeff X N n =
      (initialTaper X n : ℂ) - if 4 ∣ n then 4 * (initialTaper X (n/4) : ℂ) else 0 := by
  have hd : sectionDivisors X N n = n.divisors := by
    apply Finset.filter_true_of_mem
    exact fun d h => ⟨(Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h)).trans hnx,
      (Nat.div_le_self _ _).trans hnN⟩
  rw [sectionCoeff,hd]
  simp only [sectionEntry, sub_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    ← Finset.sum_filter, fourth_divisors hn, ← Finset.mul_sum, unrestricted_taper hx]
  split <;> simp [unrestricted_taper hx]

#print axioms sectionCoeff_initial
#print axioms section_pushforward

end RiemannResearch.Analysis.FZInterval

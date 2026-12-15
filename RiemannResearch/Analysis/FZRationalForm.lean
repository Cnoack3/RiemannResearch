import RiemannResearch.Analysis.FZTaperMultiples
import RiemannResearch.Analysis.FZGcdLog
import RiemannResearch.Analysis.FZExclusionMean
import Mathlib.Tactic

/-!
# Signed common-divisor form in the prescribed-frequency calculation

Equation (10) of RH/FZPhaseSelberg.md. Both cutoffs are real, and
each of the two logarithmic derivative terms is kept in the identity.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

def taperTerm (B : Finset ℕ) (U : ℝ) (g : ℕ → ℝ) (m : ℕ) :=
  coefficient B m / m * (g m * (Real.log U - Real.log m))

theorem gcd_divisor_sum (m n N : ℕ) (hm : m ∈ Finset.Icc 1 N) (w : ℕ → ℝ) :
    ∑ d ∈ (m.gcd n).divisors, w d =
      ∑ d ∈ Finset.Icc 1 N, if d ∣ m ∧ d ∣ n then w d else 0 := by
  obtain ⟨hm0, hmN⟩ := Finset.mem_Icc.mp hm
  have hg := Nat.gcd_pos_of_pos_left n hm0
  have he : (m.gcd n).divisors = (Finset.Icc 1 N).filter (fun k => k ∣ m ∧ k ∣ n) := by
    ext k
    constructor
    · intro hk
      have h₁ := (Nat.dvd_of_mem_divisors hk).trans (Nat.gcd_dvd_left m n)
      have h₂ := (Nat.dvd_of_mem_divisors hk).trans (Nat.gcd_dvd_right m n)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hk, (Nat.le_of_dvd hm0 h₁).trans hmN⟩, h₁, h₂⟩
    · intro hk
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hk
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h₁ h₂, hg.ne'⟩
  rw [he, Finset.sum_filter]

def bilinearTaper (B : Finset ℕ) (U V : ℝ) (g h w : ℕ → ℝ) :=
  ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊V⌋₊,
    taperTerm B U g m * taperTerm B V h n * (∑ d ∈ (m.gcd n).divisors, w d)

theorem bilinearTaper_eq (B : Finset ℕ) {U X : ℝ} (hu : U ≤ X) (V : ℝ) (g h w : ℕ → ℝ) :
    bilinearTaper B U V g h w =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, w d * taperRow B U d g * taperRow B V d h := by
  let I := Finset.Icc 1 ⌊U⌋₊
  let J := Finset.Icc 1 ⌊V⌋₊
  let K := Finset.Icc 1 ⌊X⌋₊
  let a := fun d m : ℕ => if d ∣ m then taperTerm B U g m else 0
  let b := fun d n : ℕ => if d ∣ n then taperTerm B V h n else 0
  calc
    _ = ∑ m ∈ I, ∑ n ∈ J, ∑ d ∈ K, w d * a d m * b d n := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => ?_
      have hm' : m ∈ K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
        (Finset.mem_Icc.mp hm).2.trans (Nat.floor_mono hu)⟩
      rw [gcd_divisor_sum m n _ hm', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h₁ : d ∣ m <;> by_cases h₂ : d ∣ n <;> simp [h₁, h₂, a, b]
      ring
    _ = ∑ m ∈ I, ∑ d ∈ K, ∑ n ∈ J, w d * a d m * b d n :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ K, ∑ m ∈ I, ∑ n ∈ J, w d * a d m * b d n := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      change _ = w d * (∑ m ∈ I, a d m) * (∑ n ∈ J, b d n)
      rw [Finset.mul_sum (s := I), Finset.sum_mul]
      simp_rw [Finset.mul_sum]

def rationalForm (B : Finset ℕ) (U V c : ℝ) :=
  ∑ m ∈ Finset.Icc 1 ⌊U⌋₊, ∑ n ∈ Finset.Icc 1 ⌊V⌋₊,
    taperTerm B U (fun _ => 1) m * taperTerm B V (fun _ => 1) n * (m.gcd n : ℝ) *
    (c + Real.log (m.gcd n) - Real.log m / 2 - Real.log n / 2)

theorem rationalForm_eq (B : Finset ℕ) (U V c : ℝ) :
    rationalForm B U V c =
      c * bilinearTaper B U V (fun _ => 1) (fun _ => 1) phiReal +
      bilinearTaper B U V (fun _ => 1) (fun _ => 1) logPhi -
      bilinearTaper B U V (fun j => Real.log j) (fun _ => 1) phiReal / 2 -
      bilinearTaper B U V (fun _ => 1) (fun j => Real.log j) phiReal / 2 := by
  simp only [rationalForm, bilinearTaper, sum_phiReal, sum_logPhi,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  unfold taperTerm
  ring

def RowControl (B : Finset ℕ) (U C : ℝ) (g : ℕ → ℝ) :=
  ∀ d : ℕ, 0 < d → |taperRow B U d g| ≤ C * exclusionCost (B ∪ d.primeFactors) / d

theorem row_controls :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) →
      ∀ U X : ℝ, 1 ≤ U → U ≤ X →
        RowControl B U C (fun _ => 1) ∧
        RowControl B U (C * (1 + Real.log X)) (fun j => Real.log j) := by
  obtain ⟨C, hc, hC⟩ := taperRows_bound
  refine ⟨C, hc, ?_⟩
  intro B hB U X hu hux
  have hl := Real.log_nonneg (hu.trans hux)
  have he (d : ℕ) : 0 ≤ exclusionCost (B ∪ d.primeFactors) :=
    zero_le_one.trans (exclusion_one (by
      intro p hp
      exact (Finset.mem_union.mp hp).elim (hB p) Nat.prime_of_mem_primeFactors))
  have hz (d : ℕ) (hd : U < d) (g : ℕ → ℝ) : taperRow B U d g = 0 := by
    unfold taperRow
    refine Finset.sum_eq_zero fun j hj => if_neg ?_
    intro h
    have hle := (Nat.le_of_dvd (Finset.mem_Icc.mp hj).1 h).trans (Finset.mem_Icc.mp hj).2
    exact hd.not_ge ((Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith)))
  constructor
  · intro d hd
    rcases le_or_gt (d : ℝ) U with h | h
    · exact (hC B hB d U hd h).1
    · rw [hz d h, abs_zero]
      exact div_nonneg (mul_nonneg hc (he d)) (Nat.cast_nonneg _)
  · intro d hd
    have h₁ := he d
    rcases le_or_gt (d : ℝ) U with h | h
    · refine (hC B hB d U hd h).2.trans ?_
      have hx : Real.log U ≤ 1 + Real.log X := by
        linarith [Real.log_le_log (zero_lt_one.trans_le hu) hux]
      exact (mul_le_mul_of_nonneg_left hx (by positivity :
        0 ≤ C * exclusionCost (B ∪ d.primeFactors) / d)).trans_eq (by ring)
    · rw [hz d h, abs_zero]
      positivity

theorem bilinearTaper_le {B : Finset ℕ} {U V X A G W D : ℝ} {g h w : ℕ → ℝ}
    (hu : U ≤ X) (hx : 1 ≤ X) (ha : 0 ≤ A) (hg : 0 ≤ G) (hw : 0 ≤ W) (hd : 0 ≤ D)
    (hm : ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N, exclusionCost (B ∪ k.primeFactors) ^ 2 / k) ≤
        exclusionCost B ^ 2 * (D * (1 + Real.log N)))
    (h1 : RowControl B U A g) (h2 : RowControl B V G h)
    (h3 : ∀ d ∈ Finset.Icc 1 ⌊X⌋₊, |w d| ≤ W * d) :
    |bilinearTaper B U V g h w| ≤
      W * A * G * (exclusionCost B ^ 2 * (D * (1 + Real.log X))) := by
  have he : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog := Real.log_le_log (by exact_mod_cast he : (0 : ℝ) < ⌊X⌋₊)
    (Nat.floor_le (by linarith))
  have hsum := (hm ⌊X⌋₊).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) hlog) hd) (sq_nonneg _))
  rw [bilinearTaper_eq B hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ W * A * G))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hmem
  have hd0 : 0 < d := (Finset.mem_Icc.mp hmem).1
  rw [abs_mul, abs_mul]
  have ha' := h1 d hd0
  refine (mul_le_mul (mul_le_mul (h3 d hmem) ha' (abs_nonneg _) (by positivity))
    (h2 d hd0) (abs_nonneg _) (mul_nonneg (by positivity) ((abs_nonneg _).trans ha'))).trans_eq ?_
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp

/-- A uniform two-log cost, with the signed terms exposed in rationalForm_eq. -/
theorem rationalForm_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B : Finset ℕ, (∀ p ∈ B, p.Prime) →
      ∀ U V X c : ℝ, 1 ≤ U → U ≤ X → 1 ≤ V → V ≤ X →
      |rationalForm B U V c| ≤
        K * exclusionCost B ^ 2 * (1 + Real.log X) * (|c| + 2 * (1 + Real.log X)) := by
  obtain ⟨C, hc, hC⟩ := row_controls
  obtain ⟨D, hd, hD⟩ := exclusion_harmonic
  refine ⟨C ^ 2 * D, by positivity, ?_⟩
  intro B hB U V X c hu hu' hv hv'
  have hx := hu.trans hu'
  let L := 1 + Real.log X
  have hl : 0 ≤ L := by unfold L; linarith [Real.log_nonneg hx]
  have hphi (d : ℕ) (_ : d ∈ Finset.Icc 1 ⌊X⌋₊) : |phiReal d| ≤ 1 * (d : ℝ) := by
    change |(Nat.totient d : ℝ)| ≤ _
    rw [abs_of_nonneg (by positivity), one_mul]
    exact_mod_cast Nat.totient_le d
  have hlog (d : ℕ) (h : d ∈ Finset.Icc 1 ⌊X⌋₊) : |logPhi d| ≤ L * d := by
    obtain ⟨h1, h2⟩ := logPhi_bounds d
    rw [abs_of_nonneg h1, mul_comm]
    obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp h
    have he := Real.log_le_log (by exact_mod_cast hd1 : 0 < (d : ℝ))
      ((Nat.cast_le.mpr hd2).trans (Nat.floor_le (by linarith)))
    exact h2.trans (mul_le_mul_of_nonneg_left (by unfold L; linarith) (by positivity))
  obtain ⟨h₀, h₁⟩ := hC B hB U X hu hu'
  obtain ⟨h₂, h₃⟩ := hC B hB V X hv hv'
  have ha := bilinearTaper_le hu' hx hc hc zero_le_one hd.le (hD B hB) h₀ h₂ hphi
  have hb := bilinearTaper_le hu' hx hc hc hl hd.le (hD B hB) h₀ h₂ hlog
  have hcl := mul_nonneg hc hl
  have he := bilinearTaper_le hu' hx hcl hc zero_le_one hd.le (hD B hB) h₁ h₂ hphi
  have hf := bilinearTaper_le hu' hx hc hcl zero_le_one hd.le (hD B hB) h₀ h₃ hphi
  rw [rationalForm_eq]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold L at hb he hf
  linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg c), hb, he, hf]

#print axioms rationalForm_eq
#print axioms rationalForm_bound

end RiemannResearch.Analysis.FZInterval

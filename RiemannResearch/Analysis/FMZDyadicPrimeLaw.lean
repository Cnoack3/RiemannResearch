import RiemannResearch.Analysis.FMZPrimeCriticalEndpoint
import RiemannResearch.Analysis.FMZDyadicLatticeExample
import RiemannResearch.Analysis.FinitePrimeModeCoefficients

/-!
# One-prime signed law for the dyadic endpoint example

Section 2 of the endpoint note places half the mass of each positive Fourier
coefficient at the two reflected sites. The real-valued test has the original
absolute phase tail and half its critical energy. Section 4 gives its signed
ordinate law with the explicit prime-power coefficient.
-/
noncomputable section
open Filter Function
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZDyadicShells
open FMZCriticalSobolev GeneralFrequencyFMZ ActualZeroOrdinate PrimePhaseTorus RiemannResearch.Fourier
private abbrev Mode := Fin 1 → ℤ

private def reflectMode : Mode ≃ Mode where
  toFun k := -k
  invFun k := -k
  left_inv k := neg_neg k
  right_inv k := neg_neg k

/-- The dyadic example with reflected half-coefficients. -/
def dyadicRealTest (k : Fin 1 → ℤ) : ℂ := (dyadicTest k + dyadicTest (-k))/2

private theorem dyadicRealTest_even (k : Mode) : dyadicRealTest (-k) = dyadicRealTest k := by
  simp [dyadicRealTest,add_comm]

private theorem dyadicRealTest_star (k : Mode) : star (dyadicRealTest k) = dyadicRealTest k := by
  simp [dyadicRealTest,dyadicTest_star]

private theorem positive_or_reflected_zero (k : Mode) : dyadicTest k = 0 ∨ dyadicTest (-k) = 0 := by
  rcases le_or_gt (k 0) 0 with h|h
  · exact Or.inl (dyadicTest_zero_of_nonpos h)
  · exact Or.inr (dyadicTest_zero_of_nonpos (by simp only [Pi.neg_apply]; omega))

private theorem norm_dyadicRealTest (k : Mode) :
    ‖dyadicRealTest k‖ = (‖dyadicTest k‖ + ‖dyadicTest (-k)‖)/2 := by
  rcases positive_or_reflected_zero k with h|h <;> simp [dyadicRealTest,h,norm_div]

private theorem dyadicRealTest_energy_at (k : Mode) :
    energy dyadicRealTest k = (energy dyadicTest k + energy dyadicTest (-k))/4 := by
  rw [energy,norm_dyadicRealTest]
  rcases positive_or_reflected_zero k with h|h <;>
    simp only [energy,h,norm_neg,norm_zero,zero_add,add_zero,zero_pow,zero_mul] <;> ring

/-- Halving the positive coefficients and reflecting them halves the complete
critical energy; the original coefficients have disjoint reflected support. -/
theorem dyadicRealTest_energy :
    Summable (energy dyadicRealTest) ∧
      (∑' k, energy dyadicRealTest k) = (∑' k, energy dyadicTest k)/2 := by
  let e := energy dyadicTest
  have he : Summable e := dyadicTest_energy
  have hr : Summable (fun k : Mode => e (-k)) := reflectMode.summable_iff.2 he
  have ht : (∑' k : Mode, e (-k)) = ∑' k, e k := reflectMode.tsum_eq e
  constructor
  · exact ((he.add hr).mul_right (1/4:ℝ)).congr fun k => by
      rw [dyadicRealTest_energy_at]; change (e k+e (-k))*(1/4) = (e k+e (-k))/4; ring
  · simp_rw [dyadicRealTest_energy_at,div_eq_mul_inv]
    rw [tsum_mul_right,he.tsum_add hr,ht]
    ring

/-- The absolute phase tails agree at *every* real cutoff. -/
theorem dyadicRealTest_phaseTail (c J : ℝ) :
    modeTail dyadicRealTest (fun k => c*‖k‖) J = modeTail dyadicTest (fun k => c*‖k‖) J := by
  classical
  let term := fun k : Mode => if J < c*‖k‖ then ‖dyadicTest k‖ else 0
  have hs : Summable term := modeTail_summable (summable_norm_of_energy dyadicTest_energy) _ _
  have hr : Summable (fun k : Mode => term (-k)) := reflectMode.summable_iff.2 hs
  have ht : (∑' k : Mode, term (-k)) = ∑' k, term k := reflectMode.tsum_eq term
  change (∑' k : Mode, if J < c*‖k‖ then ‖dyadicRealTest k‖ else 0) = ∑' k, term k
  have hterm (k : Mode) :
      (if J < c*‖k‖ then ‖dyadicRealTest k‖ else 0) = (term k+term (-k))*(1/2) := by
    dsimp only [term]
    rw [norm_neg,norm_dyadicRealTest]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [tsum_mul_right,hs.tsum_add hr,ht]; ring

theorem dyadicRealTest_logarithmic_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => c*2^(j+1) * Real.log (2*c*2^(j+1)) *
      modeTail dyadicRealTest (fun k => c*‖k‖) (c*2^(j+1)))
      atTop (𝓝 (2*c*Real.log 2)) := by
  simpa only [dyadicRealTest_phaseTail] using (dyadicTest_logarithmic_limit hc)

/-- The value of the centered orbit Fourier series is real at every height. -/
theorem dyadicRealTest_orbit_real (u : Mode → ℝ) (hu : ∀ k, u (-k) = -u k) (t : ℝ) :
    star (centeredOrbitTest dyadicRealTest u t) = centeredOrbitTest dyadicRealTest u t := by
  classical
  let f := fun k => if u k = 0 then (0:ℂ) else dyadicRealTest k * ZeroOrdinate.phase (u k) t
  change star (∑' k, f k) = ∑' k, f k
  rw [tsum_star]
  calc
    _ = ∑' k : Mode, f (-k) := by
      apply tsum_congr
      intro k
      by_cases hk : u k = 0
      · simp [f,hk,hu]
      · simp [f,hu,hk,dyadicRealTest_even,dyadicRealTest_star,ZeroOrdinate.phase_neg,mul_comm]
    _ = _ := reflectMode.tsum_eq f

private theorem scalar_frequency (p : ℕ) (k : Mode) :
    angularFrequency (fun _ : Fin 1 => Real.log (p:ℝ)/(2*Real.pi)) k = (k 0 : ℝ)*Real.log (p:ℝ) := by
  simp only [angularFrequency,Fin.sum_univ_one]
  field_simp [Real.pi_ne_zero] <;> ring

private theorem mainMode_prime_axis (p : ℕ) (hp : p.Prime) (k : Mode) (hk : k 0 ≠ 0)
    (hD : UniformSelbergDensity (1/4)) :
    mainMode ((k 0:ℝ)*Real.log (p:ℝ)) =
      -(Real.log p / (2*Real.pi) : ℂ) * (((Real.sqrt (p:ℝ))⁻¹ : ℝ) : ℂ)^(k 0).natAbs := by
  let P : Finset ℕ := {p}
  let w := fun _ : ℕ => k 0
  have hP : ∀ q ∈ P, q.Prime := by simpa [P] using hp
  have hpP : p ∈ P := by simp [P]
  let n := primeNumerator P w
  let m := primeDenominator P w
  have hn : 1 ≤ n := primeProduct_pos P _ hP
  have hm : 1 ≤ m := primeProduct_pos P _ hP
  have hne : n ≠ m := by
    intro h
    exact hk ((primeNumerator_eq_denominator_iff P w hP).1 h p hpP)
  have hl : Real.log ((n:ℝ)/m) = (k 0:ℝ)*Real.log (p:ℝ) := by
    rw [prime_log_ratio_eq_frequency P w hP]; simp [primeFrequency,P,w]
  have hv : (k 0:ℝ)*Real.log (p:ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk) (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hz (T : ℝ) : ordinateMode T ((k 0:ℝ)*Real.log (p:ℝ)) =
      centeredRationalOrdinate T n m/(T:ℂ) := by
    simp only [ordinateMode_eq,centeredRationalOrdinate,hl,if_neg hv,if_neg hne,sub_zero]
  have hmain : mainMode ((k 0:ℝ)*Real.log (p:ℝ)) = rationalFMZMain n m := by
    apply tendsto_nhds_unique (ordinateMode_limit _ hD)
    simp_rw [hz]; exact tendsto_centeredRationalOrdinate_div_of_uniformSelberg hn hm hD
  rw [hmain]
  apply rationalFMZMain_prime_single_axis P w hP hpP hk
  intro q hq hneq
  exact (hneq (by simpa [P] using hq)).elim

/-- Exact signed height-normalized limit for one prime. Its geometric weight
is p raised to minus one half of the absolute Fourier index. -/
theorem single_prime_critical_limit (p : ℕ) (hp : p.Prime) (a : Mode → ℂ)
    (hE : Summable (energy a)) (hD : UniformSelbergDensity (1/4)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
        centeredOrbitTest a (fun k => (k 0:ℝ)*Real.log (p:ℝ)) ρ.im) / (T:ℂ)) atTop
      (𝓝 (-(Real.log p/(2*Real.pi):ℂ) * ∑' k : Mode,
        if k 0 = 0 then 0 else a k * (((Real.sqrt (p:ℝ))⁻¹:ℝ):ℂ)^(k 0).natAbs)) := by
  have h := primeVector_critical_limit (fun _ : Fin 1 => p) (fun _ => hp.pos) a hE hD
  let u := fun k : Mode => (k 0:ℝ)*Real.log (p:ℝ)
  have hfun : angularFrequency (fun _ : Fin 1 => Real.log (p:ℝ)/(2*Real.pi)) = u :=
    funext (scalar_frequency p)
  dsimp only at h
  rw [hfun] at h
  have he : (∑' k, a k * mainMode (u k)) = -(Real.log p/(2*Real.pi):ℂ) *
      ∑' k : Mode, if k 0 = 0 then 0 else
        a k * (((Real.sqrt (p:ℝ))⁻¹:ℝ):ℂ)^(k 0).natAbs := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro k
    by_cases hk : k 0 = 0
    · simp [u,hk,mainMode,orient]
    · rw [if_neg hk, show mainMode (u k) = _ from mainMode_prime_axis p hp k hk hD]
      ring
  rw [he] at h
  exact h

theorem dyadicTest_one_prime_signed_limit (p : ℕ) (hp : p.Prime) (hD : UniformSelbergDensity (1/4)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
        centeredOrbitTest dyadicTest (fun k => (k 0:ℝ)*Real.log (p:ℝ)) ρ.im)/(T:ℂ))
      atTop (𝓝 (-(Real.log p/(2*Real.pi):ℂ)*∑' k : Mode, if k 0 = 0 then 0 else
        dyadicTest k * (((Real.sqrt (p:ℝ))⁻¹:ℝ):ℂ)^(k 0).natAbs)) :=
  single_prime_critical_limit p hp _ dyadicTest_energy hD

theorem dyadicRealTest_one_prime_signed_limit (p : ℕ) (hp : p.Prime) (hD : UniformSelbergDensity (1/4)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
        centeredOrbitTest dyadicRealTest (fun k => (k 0:ℝ)*Real.log (p:ℝ)) ρ.im)/(T:ℂ))
      atTop (𝓝 (-(Real.log p/(2*Real.pi):ℂ)*∑' k : Mode, if k 0 = 0 then 0 else
        dyadicRealTest k * (((Real.sqrt (p:ℝ))⁻¹:ℝ):ℂ)^(k 0).natAbs)) :=
  single_prime_critical_limit p hp _ dyadicRealTest_energy.1 hD
end RiemannResearch.Analysis.FMZDyadicShells

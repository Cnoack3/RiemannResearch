import RiemannResearch.Analysis.CyclotomicZeroOrders
import RiemannResearch.Analysis.CyclotomicFourier
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Local Mellin residues and the character Fourier diagnostic

The logarithmic derivative is taken with positive sign. Its negative is
the continued Mellin transform of the twisted von Mangoldt measure.
The unitary character transform retains the individual zero orders.
Source: user-provided simplicity question and the normalized character
basis in CyclotomicFourier.
-/

noncomputable section
open Filter Finset Zeta23.ThmE
open scoped Topology
namespace RiemannResearch.Analysis.AllConductorPrimorial
variable {q : ℕ} [NeZero q] {ρ : ℂ}

/-- On the original half-plane the Mellin transform is an absolutely convergent series. -/
theorem mellin_prime_powers (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv χ.LFunction s := by
  rw [χ.LSeries_twist_vonMangoldt_eq hs]
  change _ = -(deriv χ.LFunction s / χ.LFunction s)
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs, neg_div]

/-- Residue extraction by a deleted-neighborhood limit, including order zero. -/
theorem mellin_residue (χ : DirichletCharacter ℂ q) (h1 : ρ ≠ 1) :
    Tendsto (fun z => (z - ρ) * logDeriv χ.LFunction z)
      (𝓝[≠] ρ) (𝓝 (zeroMultL χ ρ : ℂ)) := by
  obtain ⟨ha, ho⟩ := L_order χ h1
  obtain ⟨g, hg, hu, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  let m := zeroMultL χ ρ
  let p : ℂ → ℂ := fun z => (z - ρ) ^ m
  have he' : χ.LFunction =ᶠ[𝓝 ρ] p * g := by
    filter_upwards [he] with z hz
    exact hz
  have hc : ContinuousAt (logDeriv g) ρ :=
    hg.deriv.continuousAt.div hg.continuousAt hu
  have ht : Tendsto (fun z => (m : ℂ) + (z - ρ) * logDeriv g z)
      (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
    have hc' : ContinuousAt (fun z => (m : ℂ) + (z - ρ) * logDeriv g z) ρ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hc)
    simpa using (hc'.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ)))
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_eventually_nhds.mpr he').filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hu).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz hez hgz hag
  have hn : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hp : DifferentiableAt ℂ p z := (differentiableAt_id.sub_const ρ).pow m
  have hd : logDeriv p z = (m : ℂ) / (z - ρ) := by
    have h := logDeriv_comp (f := fun w : ℂ => w ^ m) (g := fun w => w - ρ)
      (x := z) (by fun_prop) (by fun_prop)
    change logDeriv p z = _ at h
    rw [h, logDeriv_pow, ((hasDerivAt_id' z).sub_const ρ).deriv, mul_one]
  have hm : logDeriv (p * g) z = logDeriv p z + logDeriv g z :=
    logDeriv_mul z (show p z ≠ 0 from pow_ne_zero m hn) hgz hp hag.differentiableAt
  rw [show logDeriv χ.LFunction z = logDeriv (p * g) z from by
        change deriv χ.LFunction z / χ.LFunction z = deriv (p * g) z / (p * g) z
        rw [Filter.EventuallyEq.deriv_eq hez, Filter.EventuallyEq.eq_of_nhds hez],
      hm, hd]
  rw [mul_add, ← mul_div_assoc, mul_comm (z - ρ) (m : ℂ), mul_div_cancel_right₀ _ hn]

open Classical in
/-- Restrict to S before Fourier synthesis. Use all characters or just the primitive ones. -/
def residueWave (S : Finset (DirichletCharacter ℂ q)) (ρ : ℂ) :
    EuclideanSpace ℂ (ZMod q)ˣ :=
  (characterBasis q).repr.symm
    (WithLp.toLp 2 (fun χ => if χ ∈ S then (zeroMultL χ ρ : ℂ) else 0))

theorem residue_parseval (S : Finset (DirichletCharacter ℂ q)) (ρ : ℂ) :
    ‖residueWave S ρ‖ ^ 2 = ((∑ χ ∈ S, zeroMultL χ ρ ^ 2 : ℕ) : ℝ) := by
  classical
  rw [residueWave, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Nat.cast_sum]
  simp only [apply_ite norm, norm_zero, Complex.norm_natCast,
    ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_pow]
  rw [← sum_filter]
  simp

theorem individual_simple_iff (S : Finset (DirichletCharacter ℂ q)) (ρ : ℂ) :
    ‖residueWave S ρ‖ ^ 2 = ((∑ χ ∈ S, zeroMultL χ ρ : ℕ) : ℝ) ↔
    ∀ χ ∈ S, zeroMultL χ ρ ≤ 1 := by
  rw [residue_parseval, Nat.cast_inj, eq_comm]
  have le (n : ℕ) : n ≤ n ^ 2 := by
    cases n <;> nlinarith
  rw [sum_eq_sum_iff_of_le (fun χ _ => le (zeroMultL χ ρ))]
  refine forall_congr' fun χ => forall_congr' fun _ => ?_
  generalize zeroMultL χ ρ = n
  constructor
  · intro h
    by_contra! hn
    nlinarith
  · intro h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp

open Classical in
/-- The surplus from squaring a total order counts ordered pairs of distinct characters. -/
theorem coincidence_split (S : Finset (DirichletCharacter ℂ q)) (ρ : ℂ) :
    ((∑ χ ∈ S, zeroMultL χ ρ : ℕ) : ℝ) ^ 2 =
      ‖residueWave S ρ‖ ^ 2 +
        ((∑ χ ∈ S, ∑ ψ ∈ S.erase χ, zeroMultL χ ρ * zeroMultL ψ ρ : ℕ) : ℝ) := by
  classical
  rw [residue_parseval, ← Nat.cast_pow, ← Nat.cast_add, Nat.cast_inj, sq,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun χ hχ => ?_
  rw [mul_sum, ← add_sum_erase _ _ hχ, sq]

open Classical in
/-- Equality at the upper extreme tests disjointness, even for a single multiple zero. -/
theorem separated_iff (S : Finset (DirichletCharacter ℂ q)) (ρ : ℂ) :
    ((∑ χ ∈ S, zeroMultL χ ρ : ℕ) : ℝ) ^ 2 = ‖residueWave S ρ‖ ^ 2 ↔
      ∀ χ ∈ S, ∀ ψ ∈ S.erase χ, zeroMultL χ ρ = 0 ∨ zeroMultL ψ ρ = 0 := by
  classical
  rw [coincidence_split, add_eq_left, Nat.cast_eq_zero]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  refine forall_congr' fun χ => forall_congr' fun _ => ?_
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Nat.mul_eq_zero]

theorem primitive_simple_iff (q : ℕ) [NeZero q] (ρ : ℂ) :
    ‖residueWave (univ.filter fun χ : DirichletCharacter ℂ q => χ.conductor = q) ρ‖ ^ 2 =
      (A ρ q : ℝ) ↔ ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → zeroMultL χ ρ ≤ 1 := by
  rw [A, dif_neg (NeZero.ne q), individual_simple_iff]
  simp [DirichletCharacter.IsPrimitive]

end RiemannResearch.Analysis.AllConductorPrimorial

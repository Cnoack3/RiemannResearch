import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualDistinctOrdinateProportion
import RiemannResearch.Analysis.GaussianDistinctRootCollision
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-!
# Combining a local residual with a distinct-zero count

The local test comes from Xu, arXiv:2611.34546v1, §§3 and 7.1.
We keep the square at a zero of order m, and fit the two costs at m = 2, 3.
The polynomial remainder has a sign because the order is integral.
-/

noncomputable section
open Finset Zeta23
namespace RiemannResearch.Analysis.Xu
open ActualZeroOrdinate ActualZeroCollisionCertificate

def price (t : ℝ) : ℝ := (3 * (t + t ^ 2 / 4) - 1) / 2

theorem one_le_price {t : ℝ} (ht : 1 ≤ t) : 1 ≤ price t := by
  unfold price
  nlinarith [sq_nonneg t]

theorem payment_identity (t m : ℝ) :
    m * (1 + t * (m - 2) / 2) ^ 2 + 2 * (price t - 1) * (m - 1) -
      price t * (m ^ 2 - m) =
    (m - 2) * (m - 3) * (m * t ^ 2 / 4 - (price t - 1) / 3) := by
  unfold price
  ring

theorem payment_nonneg (t : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ ((m : ℝ) - 2) * (m - 3) * (m * t ^ 2 / 4 - (price t - 1) / 3) := by
  rcases hm.eq_or_lt with h | h
  · subst m
    norm_num
  · have hh : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) ?_
    unfold price
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg t),
      sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg t]

/-- Only the real part of the residual at multiple zeros is constrained. -/
theorem charge_order {t : ℝ} (ht : 1 ≤ t) {m : ℕ} (hm : 0 < m) (z : ℂ)
    (hz : 2 ≤ m → 1 + t * ((m : ℝ) - 2) / 2 ≤ z.re) :
    price t * ((m : ℝ) ^ 2 - m) ≤
      m * Complex.normSq z + 2 * (price t - 1) * ((m : ℝ) - 1) := by
  by_cases h : 2 ≤ m
  · have hm' : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast h)
    have ht' : 0 ≤ t := by linarith
    have ha : (1 + t * ((m : ℝ) - 2) / 2) ^ 2 ≤ Complex.normSq z := by
      refine (pow_le_pow_left₀ (by positivity) (hz h) 2).trans ?_
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.im]
    linarith only [payment_identity t m, payment_nonneg t m h,
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)]
  · have : m = 1 := by omega
    subst m
    simpa using Complex.normSq_nonneg z

/-- A multiple zero annihilates every mollified first derivative. -/
theorem deriv_vanish {ρ : ℂ} (hρ : IsNontrivialZero ρ) (hm : 2 ≤ zeroMult ρ) :
    deriv riemannZeta ρ = 0 := by
  by_contra hn
  have hne : ρ ≠ 1 := fun e => ne_of_lt hρ.2.2 (by rw [e, Complex.one_re])
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have ha := hd.analyticAt (isOpen_compl_singleton.mem_nhds hne)
  have ho := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hρ.1 hn
  have : zeroMult ρ = 1 := by unfold zeroMult; rw [ho]; rfl
  omega

theorem diagonal_sq (hRH : RiemannHypothesis) (T : ℝ) :
    actualCollision T = ∑ ρ ∈ cutoff T, (zeroMult ρ) ^ 2 := by
  rw [actualCollision_eq_rootDiagonal_add, distinctRootCollision_zero_of_critical (T := T)
    (fun _ h => RH_implies_on_line hRH (mem_cutoff.mp h).1), add_zero]
  rfl

def energy (T : ℝ) (z : ℂ → ℂ) : ℝ :=
  realSum T (fun ρ => Complex.normSq (z ρ))

theorem collision_le_energy (hRH : RiemannHypothesis) (T : ℝ) {t : ℝ} (ht : 1 ≤ t)
    (z : ℂ → ℂ) (hz : ∀ ρ ∈ cutoff T, 2 ≤ zeroMult ρ →
      1 + t * ((zeroMult ρ : ℝ) - 2) / 2 ≤ (z ρ).re) :
    price t * ((actualCollision T : ℝ) - Ncount 0 T) ≤ energy T z +
      2 * (price t - 1) * ((Ncount 0 T : ℝ) - N0star 0 T) := by
  have hc : (N0star 0 T : ℝ) ≤ (cutoff T).card := by
    exact_mod_cast (distinctCritical_le_distinctOrdinates T).trans Finset.card_image_le
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hc (Ncount 0 T : ℝ))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_price ht)))) _)
  rw [diagonal_sq hRH T, count_eq_sum]
  simp only [Nat.cast_sum, Nat.cast_pow, energy, realSum]
  have h := Finset.sum_le_sum (s := cutoff T) fun ρ hρ =>
    charge_order ht (multiplicity_pos hρ) (z ρ) (hz ρ hρ)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] using h

end RiemannResearch.Analysis.Xu

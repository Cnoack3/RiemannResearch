import RiemannResearch.Analysis.XuDistinctCharge
import RiemannResearch.Analysis.XuLocalResidual
import RiemannResearch.Analysis.XuProjection
import RiemannResearch.Analysis.XuEndpoint
import RiemannResearch.Analysis.MultiplicityResidual
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomerySublogPrimitive
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic

/-!
# Xu's simple-zero route to the coefficient 1.29160349

Theorem 1 and the mixed moments in Yuanda Xu, arXiv:2611.34546v1, enter as
two explicit hypotheses. This proof needs no input on distinct zeros.
-/

noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.Xu
open ActualZeroOrdinate ActualZeroCollisionCertificate MultiplicityResidual MontgomeryPositiveGap

def multipleCopies (T : ℝ) : ℝ :=
  realSum T (fun ρ => if 2 ≤ zeroMult ρ then 1 else 0)

theorem total_loss (hRH : RiemannHypothesis) (T a : ℝ) :
    realSum T (fun ρ => loss a (zeroMult ρ)) =
      slope a * ((actualCollision T : ℝ) - Ncount 0 T) - (slope a - 1) * multipleCopies T := by
  rw [diagonal_sq hRH T, count_eq_sum]
  simp only [Nat.cast_sum, Nat.cast_pow, multipleCopies, realSum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  unfold loss
  ring

theorem test_loss (v : Test) {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    loss tilt (zeroMult ρ) ≤ mixed (tilt * witness) (v.Y ρ) (v.R ρ) := by
  let x := v.Y ρ - (witness : ℂ) * v.R ρ
  have h : 2 ≤ zeroMult ρ →
      v.Y ρ = 1 ∧ 1 + witness * ((zeroMult ρ : ℝ) - 2) / 2 - 0 ≤ x.re := by
    intro hm
    have h0 := deriv_vanish hρ hm
    have hy : v.Y ρ = 1 := by simp [Test.Y, h0]
    have hq := local_at_zero v.normalized v.pos v.large (⟨ρ, hρ⟩ : zetaZeroConfig.carrier)
    change (localWitness v.g v.ψ v.H ρ).re ≤ 1 - (zeroMult ρ : ℝ) / 2 at hq
    refine ⟨hy, ?_⟩
    simp [x, hy, Test.R, h0]
    linarith only [mul_le_mul_of_nonneg_left hq (by norm_num [witness] : 0 ≤ witness)]
  have he : mix tilt x (v.Y ρ) = v.Y ρ - ((tilt * witness : ℝ) : ℂ) * v.R ρ := by
    simp only [mix, x, Complex.ofReal_mul]
    ring
  have hh := charge_at tilt (by norm_num [tilt]) (zeroMult ρ) x (v.Y ρ)
    (e := 0) le_rfl (by simp) h
  simpa only [he, mul_zero, sub_zero, one_pow, mul_one, mixed] using hh

theorem covered_simple_of_RH (hRH : RiemannHypothesis) {T : ℝ} {n : ℕ}
    {f : Fin n → Test} (hc : Covers T f) :
    slope tilt * ((actualCollision T : ℝ) - Ncount 0 T) -
        (slope tilt - 1) * multipleCopies T ≤
      moment T f yy - 2 * (tilt * witness) * moment T f cross +
        (tilt * witness) ^ 2 * moment T f rr := by
  rw [← total_loss hRH, ← moment_identity]
  unfold realSum moment
  refine sum_le_sum fun ρ hρ => ?_
  have hp := tilted_endpoint_bound.1
  have hq : 0 ≤ loss tilt (zeroMult ρ) := by
    unfold loss
    split_ifs with hh
    · have hh' : 2 ≤ (zeroMult ρ : ℝ) := by exact_mod_cast hh
      nlinarith
    · have : zeroMult ρ = 1 := by have := multiplicity_pos hρ; omega
      simp [this]
  have hn : 0 ≤ (zeroMult ρ : ℝ) := Nat.cast_nonneg _
  refine le_trans (le_mul_of_one_le_right (mul_nonneg hn hq) (hc ρ hρ)) ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (test_loss (f i) (mem_cutoff.mp hρ).1)
    (mul_nonneg hn ((f i).nonneg ρ))
  linarith only [h]

/-- Xu's Theorem 1 in complementary copy-count form under RH. -/
def SimpleEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    multipleCopies T ≤ (28725934 / 100000000 + ε) * (Ncount 0 T : ℝ)

theorem collision_of_simple_estimate (hRH : RiemannHypothesis)
    (hm : MomentBounds mixedB mixedD) (hs : SimpleEstimate) :
    ∀ᶠ T : ℝ in atTop,
      (actualCollision T : ℝ) / (Ncount 0 T : ℝ) < 1291603486 / 1000000000 := by
  let e : ℝ := 1 / 100000000000
  have he : 0 < e := by norm_num [e]
  have ht : 0 < tilt * witness := by norm_num [tilt, witness]
  have hp := tilted_endpoint_bound.1
  have hb : (8 / 27 + e) - 2 * (tilt * witness) * (mixedB - e) +
      (tilt * witness) ^ 2 * (mixedD + e) +
      (slope tilt - 1) * (28725934 / 100000000 + e) <
      slope tilt * (1291603486 / 1000000000 - 1) := by
    norm_num [e, MultiplicityResidual.slope, tilt, witness, mixedB, mixedD]
  filter_upwards [hm e he, hs e he, eventually_count_pos] with T h hsT hn
  obtain ⟨n, f, hf, hy, hx, hr⟩ := h
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hh := covered_simple_of_RH hRH hf
  rw [div_lt_iff₀ hn']
  have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * (tilt * witness))
  have hr' := mul_le_mul_of_nonneg_left hr (sq_nonneg (tilt * witness))
  have hs' := mul_le_mul_of_nonneg_left hsT (sub_nonneg.mpr hp.le)
  have huv := add_le_add (add_le_add (sub_le_sub hy hx') hr') hs'
  have hu := (sub_le_iff_le_add.mp hh).trans huv
  have hv := mul_lt_mul_of_pos_right hb hn'
  have hl : MultiplicityResidual.slope tilt *
      ((actualCollision T : ℝ) - Ncount 0 T) <
      MultiplicityResidual.slope tilt * (1291603486 / 1000000000 - 1) * (Ncount 0 T : ℝ) :=
    hu.trans_lt (lt_of_eq_of_lt (by ring) hv)
  rw [mul_assoc (MultiplicityResidual.slope tilt) _ (Ncount 0 T : ℝ)] at hl
  have hf' := (mul_lt_mul_iff_right₀ (zero_lt_one.trans hp)).mp hl
  linarith only [hf']

theorem cubeRoot_of_simple_estimate (hRH : RiemannHypothesis)
    (hm : MomentBounds mixedB mixedD) (hs : SimpleEstimate) :
    ∀ᶠ T : ℝ in atTop,
      (cubeRootRadius T ^ 2 - 129160349 / 100000000 * cubeRootRadius T) / 2 <
        strictGapPrimitive T (cubeRootRadius T) :=
  primitive_of_collision (a := 1291603486 / 1000000000) (b := 1291603488 / 1000000000)
    (c := 129160349 / 100000000) (by norm_num) (by norm_num)
    (collision_of_simple_estimate hRH hm hs)

/--
info: 'RiemannResearch.Analysis.Xu.covered_simple_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covered_simple_of_RH

/--
info: 'RiemannResearch.Analysis.Xu.cubeRoot_of_simple_estimate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeRoot_of_simple_estimate

end RiemannResearch.Analysis.Xu

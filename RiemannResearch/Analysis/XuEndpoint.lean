import RiemannResearch.Analysis.XuCovariances
import RiemannResearch.Analysis.XuDistinctCharge
import RiemannResearch.Analysis.XuProjection
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomerySublogPrimitive
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic

/-!
# Conditional numerical bounds from mixed moments and the distinct proportion

The three bounds on the weighted sums and the lower bound on N0star are
explicit hypotheses. For the paper calculations see THEOREM_CATALOG_XU_WINDOW.md.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.Xu
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPrimeTrace MontgomeryPositiveGap

/-- One-sided estimates suffice. The cover, mollifiers and bases may vary with T. -/
def MomentBounds (B D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, ∃ f : Fin n → Test,
    Covers T f ∧ moment T f yy ≤ (8 / 27 + ε) * (Ncount 0 T : ℝ) ∧
    (B - ε) * (Ncount 0 T : ℝ) ≤ moment T f cross ∧
    moment T f rr ≤ (D + ε) * (Ncount 0 T : ℝ)

def DistinctLower (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, (κ - ε) * (Ncount 0 T : ℝ) ≤ (N0star 0 T : ℝ)

def cost (t B D κ ε : ℝ) : ℝ :=
  (8 / 27 + ε) - 2 * t * (B - ε) + t ^ 2 * (D + ε) +
    2 * (price t - 1) * (1 - κ + ε)

theorem collision_of_moments (hRH : RiemannHypothesis) {t B D κ ε a : ℝ}
    (ht : 1 ≤ t) (he : 0 < ε) (hm : MomentBounds B D) (hd : DistinctLower κ)
    (hb : cost t B D κ ε < price t * (a - 1)) :
    ∀ᶠ T : ℝ in atTop, (actualCollision T : ℝ) / (Ncount 0 T : ℝ) < a := by
  have hp := one_le_price ht
  have hp' : 0 < price t := zero_lt_one.trans_le hp
  have ht' : 0 ≤ t := zero_le_one.trans ht
  filter_upwards [hm ε he, hd ε he, eventually_count_pos] with T h hdT hn
  obtain ⟨n, f, hf, hy, hx, hr⟩ := h
  have hh := covered_collision_of_RH hRH ht hf
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  rw [div_lt_iff₀ hn']
  by_contra! h
  unfold cost at hb
  linarith only [hh, mul_lt_mul_of_pos_right hb hn', hy,
    mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * t),
    mul_le_mul_of_nonneg_left hr (sq_nonneg t),
    mul_le_mul_of_nonneg_left hdT (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hp)),
    mul_le_mul_of_nonneg_left h hp'.le]

theorem primitive_of_collision {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : ∀ᶠ T : ℝ in atTop, (actualCollision T : ℝ) / (Ncount 0 T : ℝ) < a) :
    ∀ᶠ T : ℝ in atTop, (cubeRootRadius T ^ 2 - c * cubeRootRadius T) / 2 <
      strictGapPrimitive T (cubeRootRadius T) := by
  have hi : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hb := (hi.const_mul a).eventually_lt_const (by simpa using hab : a * 1 < b)
  apply sublog_primitive_lower hbc
    (cubeRootRadius_rates.1.eventually (eventually_gt_atTop (0 : ℝ))) cubeRootRadius_rates.2
  filter_upwards [ha, hb, eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hc hd hn hT
  have hx := (div_lt_iff₀ (by exact_mod_cast hn : 0 < (Ncount 0 T : ℝ))).mp hc
  change a * ((Ncount 0 T : ℝ) / unfoldedLength T) < b at hd
  rw [← mul_div_assoc] at hd
  exact (div_lt_div_of_pos_right hx (unfoldedLength_pos hT)).trans hd

def mixedB : ℝ := 352643608931 / 71165952000000
def mixedD : ℝ := 6735054433292025624721100070697 / 1004149296300294144000000000000000
def distinctRate : ℝ := 34302470793 / 40000000000

theorem residual_constants :
    (Endpoint.valueYY : ℝ) = 8 / 27 ∧ (Endpoint.valueYR : ℝ) = mixedB ∧
      (Endpoint.valueRR : ℝ) = mixedD := by
  obtain ⟨hy, hb, hd⟩ := Endpoint.residual_table
  rw [hy, hb, hd]
  norm_num [mixedB, mixedD]

/-- Even the lower distinct proportion 0.856 suffices for this target. -/
theorem cubeRoot_129160349 (hRH : RiemannHypothesis)
    (hm : MomentBounds mixedB mixedD) (hd : DistinctLower (856 / 1000)) :
    ∀ᶠ T : ℝ in atTop,
      (cubeRootRadius T ^ 2 - 129160349 / 100000000 * cubeRootRadius T) / 2 <
        strictGapPrimitive T (cubeRootRadius T) := by
  apply primitive_of_collision (a := 12915 / 10000) (b := 12916 / 10000)
    (by norm_num) (by norm_num)
  exact collision_of_moments hRH (t := 3291 / 2000) (ε := 1 / 100000000000)
    (by norm_num) (by norm_num) hm hd (by norm_num [cost, price, mixedB, mixedD])

theorem collision_128932512 (hRH : RiemannHypothesis)
    (hm : MomentBounds mixedB mixedD) (hd : DistinctLower distinctRate) :
    ∀ᶠ T : ℝ in atTop,
      (actualCollision T : ℝ) / (Ncount 0 T : ℝ) < 1289325118 / 1000000000 :=
  collision_of_moments hRH (t := 3291 / 2000) (ε := 1 / 100000000000)
    (by norm_num) (by norm_num) hm hd (by norm_num [cost, price, mixedB, mixedD, distinctRate])

theorem cubeRoot_128932512 (hRH : RiemannHypothesis)
    (hm : MomentBounds mixedB mixedD) (hd : DistinctLower distinctRate) :
    ∀ᶠ T : ℝ in atTop,
      (cubeRootRadius T ^ 2 - 128932512 / 100000000 * cubeRootRadius T) / 2 <
        strictGapPrimitive T (cubeRootRadius T) :=
  primitive_of_collision (a := 1289325118 / 1000000000)
    (b := 1289325119 / 1000000000) (c := 128932512 / 100000000) (by norm_num) (by norm_num)
    (collision_128932512 hRH hm hd)

/--
info: 'RiemannResearch.Analysis.Xu.cubeRoot_129160349' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeRoot_129160349

/--
info: 'RiemannResearch.Analysis.Xu.collision_128932512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_128932512

/--
info: 'RiemannResearch.Analysis.Xu.cubeRoot_128932512' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeRoot_128932512


/-- Synthetic copy fractions. This tests only the information in the mixed
quadratic and proportion constraints. No zeta zeros are being constructed. -/
def doubleShare : ℝ := 5519582981 / 20000000000
def tripleShare : ℝ := 266919339 / 40000000000

theorem compatible_shares :
    0 < doubleShare ∧ 0 < tripleShare ∧
    715 / 1000 < 1 - doubleShare - tripleShare ∧
    1 - doubleShare / 2 - 2 * tripleShare / 3 = distinctRate ∧
    1 + doubleShare + 2 * tripleShare = 1289325116 / 1000000000 := by
  norm_num [doubleShare, tripleShare, distinctRate]

/-- Simultaneous compatibility for every real linear combination, including
all tilts. The remaining two by two moment matrix is positive definite. -/
theorem compatible_moments (x y : ℝ) :
    doubleShare * x ^ 2 + tripleShare * (x + y / 2) ^ 2 ≤
      8 / 27 * x ^ 2 - 2 * mixedB * x * y + mixedD * y ^ 2 := by
  let a := 8 / 27 - doubleShare - tripleShare
  let b := mixedB + tripleShare / 2
  let d := mixedD - tripleShare / 4
  have ha : 0 < a := by norm_num [a, doubleShare, tripleShare]
  have hd : 0 < a * d - b ^ 2 := by
    norm_num [a, b, d, mixedB, mixedD, doubleShare, tripleShare]
  apply (mul_le_mul_iff_right₀ ha).mp
  have h := add_nonneg (sq_nonneg (a * x - b * y)) (mul_nonneg hd.le (sq_nonneg y))
  dsimp [a, b, d] at h ⊢
  linarith only [h]

/--
info: 'RiemannResearch.Analysis.Xu.compatible_moments' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compatible_moments

end RiemannResearch.Analysis.Xu

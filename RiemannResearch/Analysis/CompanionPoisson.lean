import RiemannResearch.Analysis.CompanionLower
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ShiftedXiKernel
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer

/-!
# A smoothing of the distinct zeros with an absolute multiplicity test

The mass uses one rational weight at each zero of the companion. The full
sum uses the same weights and is a logarithmic derivative of xi. At the
endpoint q = 1 / 2 their difference recovers the logarithmic deficit. As q
grows the contribution of each fixed excess copy increases to one.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CompanionPoisson
open CompanionEndpoint RealXiPrimeCountBudget ActualZeroHorizontalEnergy
open ActualZeroOrdinate SquarefreeXiCompanion

def pulse (q : ℝ) (ρ : NontrivialZero) : ℝ :=
  q ^ 2 / (q ^ 2 + ρ.val.im ^ 2)

def mass (q : ℝ) := ∑' ρ, pulse q ρ

def full (q : ℝ) := q * (_root_.logDeriv Zeta23.XiPrime.xi ((q+1 / 2 : ℝ) : ℂ)).re

def miss (q : ℝ) (ρ : NontrivialZero) :=
  ((zeroMult ρ.val : ℝ) - 1) * pulse q ρ

theorem pulse_nonneg (q : ℝ) (ρ : NontrivialZero) : 0 ≤ pulse q ρ := by
  unfold pulse
  positivity

theorem pulse_le_one {q : ℝ} (hq : 1 / 2 ≤ q) (ρ : NontrivialZero) :
    pulse q ρ ≤ 1 := by
  have hp : 0 < q := by linarith
  rw [pulse,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ρ.val.im]

theorem mult_ge_one (ρ : NontrivialZero) : (1:ℝ) ≤ zeroMult ρ.val := by
  exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property

theorem miss_nonneg (q : ℝ) (ρ : NontrivialZero) : 0 ≤ miss q ρ :=
  mul_nonneg (sub_nonneg.mpr (mult_ge_one ρ)) (pulse_nonneg q ρ)

theorem full_sum (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (fun ρ : NontrivialZero => (zeroMult ρ.val : ℝ) * pulse q ρ) (full q) := by
  have hp : 0 < q := by linarith
  have hs := (weightedKernel_summable hq).hasSum.mul_left (q ^ 2)
  rw [weightedKernel_tsum hq] at hs
  have hu : q ^ 2 * ((_root_.logDeriv Zeta23.XiPrime.xi ((q+1 / 2 : ℝ) : ℂ)).re / q) = full q := by
    unfold full
    field_simp
  rw [hu] at hs
  change HasSum (fun ρ : NontrivialZero => q ^ 2 * weightedKernel q ρ) (full q) at hs
  refine hs.congr_fun ?_
  intro ρ
  have hl := RH_implies_on_line rh ρ.property
  have hd : 0 < ρ.val.im ^ 2 + q ^ 2 := by positivity
  simp only [weightedKernel,ShiftedXiKernel.kernel,hl,sub_self,pulse,
    add_comm (q^2) (ρ.val.im^2)]
  field_simp
  ring

theorem mass_sum (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (pulse q) (mass q) := by
  have hs := (full_sum rh hq).summable
  exact (Summable.of_nonneg_of_le (pulse_nonneg q) (fun ρ =>
    le_mul_of_one_le_left (pulse_nonneg q ρ) (mult_ge_one ρ)) hs).hasSum

theorem miss_sum (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (miss q) (full q - mass q) := by
  refine ((full_sum rh hq).sub (mass_sum rh hq)).congr_fun fun ρ => ?_
  simp [miss,sub_mul]

theorem endpoint (rh : RiemannHypothesis) :
    full (1 / 2) - mass (1 / 2) = deficit / 4 := by
  apply (miss_sum rh (q:=1 / 2) le_rfl).unique
  refine (deficit_sum.div_const 4).congr_fun fun ρ => ?_
  rw [miss,pulse,weight_on_line rh]
  ring

theorem gap_monotone (rh : RiemannHypothesis) {q r : ℝ}
    (hq : 1 / 2 ≤ q) (hr : q ≤ r) : full q - mass q ≤ full r - mass r := by
  rw [← (miss_sum rh hq).tsum_eq,← (miss_sum rh (hq.trans hr)).tsum_eq]
  apply (miss_sum rh hq).summable.tsum_le_tsum _ (miss_sum rh (hq.trans hr)).summable
  intro ρ
  unfold miss
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (mult_ge_one ρ))
  have hp : 0 < q := by linarith
  have hp' := hp.trans_le hr
  rw [pulse,pulse,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le hr 2) (sq_nonneg ρ.val.im)]

theorem lower_of_mass (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    target * Real.exp (-2 * (full q - mass q)) ≤ ‖companion 1‖ := by
  have h := gap_monotone rh le_rfl hq
  rw [endpoint rh] at h
  rw [norm_identity]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (by rw [target_eq]; positivity)

private theorem pos_miss (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (CompanionEndpoint.posPart (miss q)) ((full q - mass q) / 2) := by
  refine posPart_sum (miss_sum rh hq) ?_
  intro ρ
  rw [miss,miss,bar_mult,pulse,pulse,bar_im,neg_sq]

theorem multiple_cost (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q)
    {z : ℂ} (hz : IsNontrivialZero z) (hp : 0 < z.im) (hm : zeroMult z ≠ 1) :
    2 * (q^2 / (q^2 + z.im^2)) ≤ full q - mass q := by
  let ρ : NontrivialZero := ⟨z,hz⟩
  have hs := pos_miss rh hq
  have hl := hs.summable.le_tsum ρ (fun i _ => by
    unfold CompanionEndpoint.posPart
    split_ifs <;> first | exact miss_nonneg q i | exact le_rfl)
  rw [hs.tsum_eq,CompanionEndpoint.posPart,if_pos hp,miss] at hl
  have hm' : (2:ℝ) ≤ zeroMult ρ.val := by
    have hn := zetaSeam.one_le_mult _ hz
    exact_mod_cast (show 2 ≤ zeroMult z by omega)
  have hh := le_mul_of_one_le_left (pulse_nonneg q ρ)
    (by linarith : 1 ≤ (zeroMult ρ.val:ℝ) - 1)
  change 2 * pulse q ρ ≤ _
  linarith only [hh,hl]

/-- A fixed excess copy in the upper half-plane and its conjugate
leave only bounded room after multiplication by q². -/
theorem bounded_if_multiple (rh : RiemannHypothesis) {q : ℝ} (hq : 1 / 2 ≤ q)
    {z : ℂ} (hz : IsNontrivialZero z) (hp : 0 < z.im) (hm : zeroMult z ≠ 1) :
    q ^ 2 * (2 + mass q - full q) ≤ 2 * z.im ^ 2 := by
  have h := multiple_cost rh hq hz hp hm
  have hq' : 0 < q := by linarith
  have he : 2 - 2 * (q^2 / (q^2 + z.im^2)) = 2 * z.im^2 / (q^2 + z.im^2) := by
    field_simp
    ring
  calc
    _ ≤ q^2 * (2 - 2 * (q^2 / (q^2 + z.im^2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ _ := by
      rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (z.im^2)]

theorem no_loss (rh : RiemannHypothesis) (h : target ≤ ‖companion 1‖)
    {q : ℝ} (hq : 1 / 2 ≤ q) : mass q = full q := by
  have hs := lower_iff_simple.mp h
  apply (mass_sum rh hq).unique
  apply (full_sum rh hq).congr_fun
  intro ρ
  simp [hs ρ.val ρ.property]

theorem lower_iff_unbounded (rh : RiemannHypothesis) :
    target ≤ ‖companion 1‖ ↔
      ∀ M : ℝ, ∃ q : ℝ, 1 / 2 ≤ q ∧ M < q^2 * (2 + mass q - full q) := by
  constructor
  · intro h M
    let q := max 1 M
    have h1 : 1 ≤ q := le_max_left _ _
    have h2 : M ≤ q := le_max_right _ _
    have hq : 1 / 2 ≤ q := by linarith
    refine ⟨q,hq,?_⟩
    rw [no_loss rh h hq]
    nlinarith
  · intro h
    apply lower_iff_simple.mpr
    suffices ∀ T : ℝ, ∀ z ∈ cutoff T, z.re = 1 / 2 ∧ zeroMult z = 1 from
      (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp this).2
    intro T z hz
    obtain ⟨h0,hp,_⟩ := mem_cutoff.mp hz
    refine ⟨RH_implies_on_line rh h0,?_⟩
    by_contra hm
    obtain ⟨q,hq,hlt⟩ := h (2 * z.im ^ 2)
    exact hlt.not_ge (bounded_if_multiple rh hq h0 hp hm)

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.full_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_sum

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.miss_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms miss_sum

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.gap_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_monotone

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.lower_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_of_mass

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.multiple_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiple_cost

/-- info: 'RiemannResearch.Analysis.CompanionPoisson.lower_iff_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_iff_unbounded

end RiemannResearch.Analysis.CompanionPoisson

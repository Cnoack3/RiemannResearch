import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TiltedConverse
import RiemannResearch.Analysis.TiltedMixedExpansion
import RiemannResearch.Analysis.TiltedBandwidth
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCollisionCertificate
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.PrimeTupleCountLaws
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single silent tilt on arbitrarily large dyadic blocks

Source: user-provided silent-probe question, following the mixed energy in
THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, sections 2 and 3.
Keep b = 4/S fixed and select X before taking the height T arbitrarily large.
The two signs use the same bandwidth.
Conditional research reduction. The open input is Reduced itself.
-/

noncomputable section
open Filter Finset Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TiltedPrimeOrdinate
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open UnifiedPrimeOrdinate PrimeTupleCountLaws CalibratedTwins

namespace Silent

/-- S = 2 C₂, using the positive offsets {1,3}. -/
def S : ℝ := tupleSingularSeries twin

theorem S_pos : 0 < S := twin_series_pos

def shift (X : ℕ) (T : ℝ) := tilt twin X silent (4 / S) T

/-- The two-sign test at one fixed height. -/
def Pass (X : ℕ) (T : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧
    max (energy (copyOrdinate T) (shift X T) R)
        (energy (copyOrdinate T) (-(shift X T)) R) < (Ncount 0 T : ℝ) + 2

def Reduced : Prop := ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, Pass X T

def SimpleZeros : Prop := ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1

theorem silent_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (moment twin X silent) atTop (𝓝 (rate twin X)) := by
  have hz : Tendsto (bulk silent) atTop (𝓝 (target silent)) := by
    rw [silent_target, show bulk silent = fun _ => 0 from funext silent_bulk]
    exact tendsto_const_nhds
  simpa only [silent_target, add_zero, mul_one] using moment_limit twin hx hz

theorem sum_shift (X : ℕ) {T : ℝ} (hn : 0 < Ncount 0 T) :
    ∑ i, shift X T i = 4 / S * (moment twin X silent T - S) := by
  unfold shift
  rw [tilt_sum _ _ _ _ hn, model, silent_target, add_zero, mul_one]
  rfl

/-- A repeated ordinate costs at least two ordered pairs. -/
theorem extract_pass {X : ℕ} {T : ℝ} (hn : 0 < Ncount 0 T) (h : Pass X T) :
    Function.Injective (copyOrdinate T) ∧ |moment twin X silent T - S| < S / 2 := by
  obtain ⟨R, _, hR⟩ := h
  rw [← card_copies] at hR
  obtain ⟨hi, hm⟩ := extract hR
  have hs := S_pos
  rw [sum_shift X hn, abs_mul, abs_of_pos (by positivity : 0 < 4 / S),
    div_mul_eq_mul_div, div_lt_iff₀ hs] at hm
  exact ⟨hi, by linarith⟩

theorem critical_simple {X : ℕ} (h : ∃ᶠ T : ℝ in atTop, Pass X T) :
    RiemannHypothesis ∧ SimpleZeros := by
  apply MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp
  intro H ρ hρ
  obtain ⟨T, ht, hn, hT⟩ :=
    (h.and_eventually (eventually_count_pos.and (eventually_ge_atTop H))).exists
  obtain ⟨hz, hp, hH⟩ := mem_cutoff.mp hρ
  exact (copyOrdinate_injective_iff T).mp (extract_pass hn ht).1 ρ
    (mem_cutoff.mpr ⟨hz, hp, hH.trans hT⟩)

/-- At fixed X a strict bound on the moments gives a closed interval in the limit. -/
theorem closed_band {X : ℕ} (hx : 1 ≤ X) (h : ∃ᶠ T : ℝ in atTop, Pass X T) :
    S / 2 ≤ rate twin X ∧ rate twin X ≤ 3 * S / 2 := by
  have hl := ((silent_limit hx).sub_const S).abs
  have hle : |rate twin X - S| ≤ S / 2 := by
    by_contra! hgt
    obtain ⟨T, ht, hn, he⟩ := (h.and_eventually
      (eventually_count_pos.and (hl.eventually (lt_mem_nhds hgt)))).exists
    exact (not_lt_of_ge he.le) (extract_pass hn ht).2
  obtain ⟨h₁, h₂⟩ := abs_le.mp hle
  constructor <;> linarith

theorem cofinal_band (h : Reduced) :
    ∃ᶠ X : ℕ in atTop, S / 2 ≤ rate twin X ∧ rate twin X ≤ 3 * S / 2 := by
  unfold Reduced at h
  exact (h.and_eventually (eventually_ge_atTop 1)).mono fun _ hX => closed_band hX.2 hX.1

theorem twins_of_band
    (h : ∃ᶠ X : ℕ in atTop, S / 2 ≤ rate twin X ∧ rate twin X ≤ 3 * S / 2) :
    Twins := by
  intro N
  obtain ⟨X, ⟨hl,_⟩, hx⟩ := (h.and_eventually (eventually_ge_atTop N)).exists
  have hp := lt_of_lt_of_le (half_pos S_pos) hl
  rw [twin_rate] at hp
  have hcard : 0 < ((Ioc X (2*X)).filter fun n => n.Prime ∧ (n+2).Prime).card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hp
  obtain ⟨n,hn⟩ := card_pos.mp hcard
  obtain ⟨hn, hp', hq'⟩ := mem_filter.mp hn
  exact ⟨n,hx.trans_lt (mem_Ioc.mp hn).1,hp',hq'⟩

/-- No zeta or Dirichlet hypothesis is needed for this implication. -/
theorem joint (h : Reduced) : RiemannHypothesis ∧ SimpleZeros ∧ Twins := by
  obtain ⟨_, hX⟩ := (show ∃ᶠ X : ℕ in atTop, ∃ᶠ T : ℝ in atTop, Pass X T from h).exists
  exact ⟨(critical_simple hX).1, (critical_simple hX).2, twins_of_band (cofinal_band h)⟩

/-- Exact value of the diagonal excess, including its exponential curvature. -/
def diagonal (X : ℕ) (T : ℝ) : ℝ :=
  max (∑ i, Real.exp (shift X T i)) (∑ i, Real.exp (-shift X T i)) -
    (Ncount 0 T : ℝ)

theorem pass_iff (X : ℕ) (T : ℝ) :
    Pass X T ↔ Function.Injective (copyOrdinate T) ∧ diagonal X T < 2 := by
  unfold Pass diagonal
  rw [← card_copies, common_band_exact, sub_lt_iff_lt_add, add_comm (2:ℝ)]

private theorem linear_lower {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Fintype.card ι : ℝ) + ∑ i, u i ≤ ∑ i, Real.exp (u i) := by
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => Real.add_one_le_exp (u i))
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    add_comm (∑ i, u i)] using h

theorem diagonal_lower (X : ℕ) (T : ℝ) : |∑ i, shift X T i| ≤ diagonal X T := by
  have hp := linear_lower (shift X T)
  have hm := linear_lower (fun i => -shift X T i)
  rw [card_copies] at hp
  rw [card_copies, sum_neg_distrib] at hm
  unfold diagonal
  apply abs_le.mpr
  constructor
  · have h := hm.trans (le_max_right (∑ i, Real.exp (shift X T i)) _)
    linarith only [h]
  · have h := hp.trans (le_max_left _ (∑ i, Real.exp (-shift X T i)))
    linarith only [h]

/-- Uniform control over the deleted ordinate gives an arbitrarily small
Taylor cost at each fixed cutoff. -/
theorem signed_exp_upper {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (∑ i, Real.exp (shift X T i)) < (Ncount 0 T : ℝ) + (∑ i, shift X T i) + ε ∧
      (∑ i, Real.exp (-shift X T i)) < (Ncount 0 T : ℝ) - (∑ i, shift X T i) + ε := by
  have hs := S_pos
  let A := 4 / S * (1 + |rate twin X - S|)
  have hc : Tendsto (fun T : ℝ => 1 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa using polylog_count 0
  have h₁ := hc.const_mul A
  have h₂ := ((hc.const_mul (A^2)).mul_const (Real.exp 1)).div_const 2
  simp only [mul_zero, zero_mul, zero_div, mul_one_div] at h₁ h₂
  filter_upwards [eventually_count_pos, uniform_signal twin hx zero_lt_one,
    h₁.eventually (gt_mem_nhds zero_lt_one), h₂.eventually (gt_mem_nhds he)]
      with T hn hsig ha heps
  have hcard : 0 < (Fintype.card (Copies T) : ℝ) := by rw [card_copies]; positivity
  have hub : ∀ i, |shift X T i| ≤ A / (Fintype.card (Copies T) : ℝ) := by
    intro i
    have hresp : response silent T i = 1 := by simp [response, test, silent]
    unfold shift tilt
    rw [card_copies, hresp, mul_one, model, silent_target, add_zero, mul_one,
      abs_div, abs_of_pos (by positivity : 0 < (Ncount 0 T : ℝ)), abs_mul,
      abs_of_pos (by positivity : 0 < 4 / S)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 / S)
    exact (abs_sub_le _ (rate twin X) _).trans (add_le_add (hsig _).le le_rfl)
  have hA : A / (Fintype.card (Copies T) : ℝ) ≤ 1 := by rw [card_copies]; exact ha.le
  have hp := exp_sum_bound (shift X T) hcard hub hA
  have hm := exp_sum_bound (fun i => -shift X T i) hcard
    (fun i => by rw [abs_neg]; exact hub i) hA
  rw [card_copies] at hp hm
  rw [sum_neg_distrib] at hm
  exact ⟨by linarith only [hp,heps], by linarith only [hm,heps]⟩

theorem diagonal_upper {X : ℕ} (hx : 1 ≤ X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, diagonal X T < |∑ i, shift X T i| + ε := by
  filter_upwards [signed_exp_upper hx he] with T h
  unfold diagonal
  rw [sub_lt_iff_lt_add]
  exact max_lt (by linarith only [h.1,le_abs_self (∑ i, shift X T i)])
    (by linarith only [h.2,neg_le_abs (∑ i, shift X T i)])

/-- The limiting diagonal excess is a rescaled absolute twin-rate discrepancy.
This limit uses neither simplicity nor a prime-pair asymptotic. -/
theorem diagonal_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (diagonal X) atTop (𝓝 (4 / S * |rate twin X - S|)) := by
  have hs := S_pos
  have hl : Tendsto (fun T => |∑ i, shift X T i|) atTop
      (𝓝 (4 / S * |rate twin X - S|)) := by
    refine (((silent_limit hx).sub_const S).abs.const_mul (4 / S)).congr' ?_
    filter_upwards [eventually_count_pos] with T hn
    rw [sum_shift X hn, abs_mul, abs_of_pos (by positivity : 0 < 4 / S)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hl.eventually (lt_mem_nhds ha)] with T ht
    exact ht.trans_le (diagonal_lower X T)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    filter_upwards [hl.eventually (gt_mem_nhds hb),
      diagonal_upper hx (sub_pos.mpr hba)] with T ht hu
    exact hu.trans_le (by linarith)

/-- Infimal common-band energy minus the baseline. Includes all collisions. -/
def optimum (X : ℕ) (T : ℝ) : ℝ :=
  max (tieMass (copyOrdinate T) (shift X T))
      (tieMass (copyOrdinate T) (-(shift X T))) - (Ncount 0 T : ℝ)

theorem optimum_eq_inf (X : ℕ) (T : ℝ) :
    optimum X T =
      sInf {z : ℝ | ∃ R : ℝ, 0 < R ∧
        max (energy (copyOrdinate T) (shift X T) R)
            (energy (copyOrdinate T) (-(shift X T)) R) = z} - (Ncount 0 T : ℝ) := by
  rw [common_band_inf, optimum]

theorem pass_iff_opt (X : ℕ) (T : ℝ) : Pass X T ↔ optimum X T < 2 := by
  rw [Pass, common_band_iff, optimum, sub_lt_iff_lt_add, add_comm (2:ℝ)]

theorem cost_limit (rh : RiemannHypothesis) (hs : SimpleZeros) {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (optimum X) atTop (𝓝 (4 / S * |rate twin X - S|)) := by
  have heq : optimum X = diagonal X := by
    funext T
    have hi : Function.Injective (copyOrdinate T) := by
      apply (copyOrdinate_injective_iff T).mpr
      intro ρ hρ
      exact ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, hs _ (mem_cutoff.mp hρ).1⟩
    simp only [optimum, diagonal, tieMass_inj hi, Pi.neg_apply]
  rw [heq]
  exact diagonal_limit hx

theorem cost_lt_iff (X : ℕ) :
    4 / S * |rate twin X - S| < 2 ↔ S / 2 < rate twin X ∧ rate twin X < 3 * S / 2 := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ S_pos]
  constructor
  · intro h
    obtain ⟨hl, hu⟩ := abs_lt.mp (show |rate twin X - S| < S / 2 by linarith)
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    have ha : |rate twin X - S| < S / 2 := abs_lt.mpr (by constructor <;> linarith)
    linarith

/-- A positive saving independent of height (but allowed to depend on X)
has an exact converse. The strict test by itself need not supply this saving. -/
theorem interior_iff {X : ℕ} (hx : 1 ≤ X) :
    (∃ c : ℝ, c < 2 ∧ ∃ᶠ T : ℝ in atTop, optimum X T < c) ↔
    (RiemannHypothesis ∧ SimpleZeros) ∧ (S / 2 < rate twin X ∧ rate twin X < 3 * S / 2) := by
  constructor
  · rintro ⟨c, hc, h⟩
    have hz := critical_simple (X := X) (h.mono fun T ht => (pass_iff_opt X T).mpr (ht.trans hc))
    refine ⟨hz, (cost_lt_iff X).mp (lt_of_le_of_lt ?_ hc)⟩
    by_contra! hgt
    obtain ⟨T,ht,hg⟩ := (h.and_eventually
      ((cost_limit hz.1 hz.2 hx).eventually (lt_mem_nhds hgt))).exists
    exact (not_lt_of_ge hg.le) ht
  · rintro ⟨⟨rh, hs⟩, hb⟩
    obtain ⟨c, hc, hc'⟩ := exists_between ((cost_lt_iff X).mpr hb)
    exact ⟨c, hc', ((cost_limit rh hs hx).eventually (gt_mem_nhds hc)).frequently⟩

theorem of_open_band (rh : RiemannHypothesis) (hs : SimpleZeros)
    (h : ∃ᶠ X : ℕ in atTop, S / 2 < rate twin X ∧ rate twin X < 3 * S / 2) : Reduced := by
  unfold Reduced
  refine (h.and_eventually (eventually_ge_atTop 1)).mono ?_
  intro X hX
  exact ((cost_limit rh hs hX.2).eventually
    (gt_mem_nhds ((cost_lt_iff X).mpr hX.1))).frequently.mono fun T ht =>
      (pass_iff_opt X T).mpr ht

/-- Remove the actual number of extra ordered ties, then divide by the
mean multiplicity per occurrence. No simplicity assumption is made. -/
def scaled (X : ℕ) (T : ℝ) : ℝ :=
  (optimum X T - collision (copyOrdinate T)) / Vzero T

theorem V_pos {T : ℝ} (hn : 0 < Ncount 0 T) : 0 < Vzero T := by
  have hc : 0 ≤ collision (copyOrdinate T) := by
    unfold collision
    apply sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    unfold multiplicity
    have hi : 0 < (univ.filter fun j => copyOrdinate T j = copyOrdinate T i).card :=
      card_pos.mpr ⟨i, by simp⟩
    exact_mod_cast (show 1 ≤ (univ.filter fun j => copyOrdinate T j = copyOrdinate T i).card
      from hi)
  rw [Vzero_eq hn]
  positivity

private theorem weighted_quad {ι : Type*} [Fintype ι] (y u : ι → ℝ)
    {A N : ℝ} (hu : ∀ i, |u i| ≤ A / N) (ha : A / N ≤ 1) :
    quadError y u ≤ (A^2 / N * Real.exp 1 / 2) * (weighted y (fun _ => 1) / N) := by
  unfold quadError weighted
  rw [sum_div, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : u i ^ 2 * Real.exp |u i| / 2 ≤ (A / N)^2 * Real.exp 1 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((hu i).trans ha)) (Real.exp_pos _).le
      (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
  have hm : 0 ≤ multiplicity y i := by unfold multiplicity; positivity
  refine (mul_le_mul_of_nonneg_left h hm).trans (le_of_eq ?_)
  ring

theorem scaled_error {X : ℕ} {T δ : ℝ} (hn : 0 < Ncount 0 T)
    (hsig : ∀ y : ℝ, |signal twin X T y - rate twin X| ≤ δ) :
    |scaled X T - (4 / S * |rate twin X - S|)| ≤
      quadError (copyOrdinate T) (shift X T) / Vzero T + 4 / S * δ := by
  have hs := S_pos
  have hv := V_pos hn
  have hu (i : Copies T) : shift X T i =
      4 / S * (signal twin X T (copyOrdinate T i) * 1 - S) / (Ncount 0 T : ℝ) := by
    have hresp : response silent T i = 1 := by simp [response, test, silent]
    unfold shift tilt
    simp only [hresp, model, silent_target, add_zero, mul_one, S]
  have h := mixed_enclosure (copyOrdinate T) (shift X T) (S := S)
    (L := rate twin X) (by positivity : 0 < 4 / S)
    (by positivity : (0:ℝ) < Ncount 0 T) (fun _ => 1)
    (fun i => signal twin X T (copyOrdinate T i)) (fun _ => zero_le_one)
    hu (fun i => hsig _) (show |rate twin X - rate twin X| ≤ 0 by simp)
  change |excessInf (copyOrdinate T) (shift X T) - (collision (copyOrdinate T) +
    4 / S * |rate twin X * Vzero T - S * Vzero T|)| ≤
    quadError (copyOrdinate T) (shift X T) + 4 / S * (δ + 0) * Vzero T at h
  rw [excessInf, card_copies, ← optimum_eq_inf, ← sub_mul, abs_mul, abs_of_pos hv,
    add_zero, ← mul_assoc, ← sub_sub] at h
  unfold scaled
  have hd (a b : ℝ) : a / Vzero T - b = (a - b * Vzero T) / Vzero T := by
    rw [sub_div, mul_div_cancel_right₀ _ hv.ne']
  rw [hd, abs_div, abs_of_pos hv, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
  exact h

/-- Unconditional limit for the full bandwidth infimum, after accounting
for every collision. Works even if the multiplicities are unbounded. -/
theorem scaled_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (scaled X) atTop (𝓝 (4 / S * |rate twin X - S|)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs := S_pos
  have hb : 0 < 4 / S := by positivity
  let δ := (ε / 2) / (4 / S)
  have hd : 0 < δ := div_pos (half_pos he) hb
  have hδ : 4 / S * δ = ε / 2 := mul_div_cancel₀ _ hb.ne'
  let A := 4 / S * (δ + |rate twin X - S|)
  have hc : Tendsto (fun T : ℝ => 1 / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
    simpa using polylog_count 0
  have h₁ := hc.const_mul A
  have h₂ := ((hc.const_mul (A^2)).mul_const (Real.exp 1)).div_const 2
  simp only [mul_zero, zero_mul, zero_div, mul_one_div] at h₁ h₂
  filter_upwards [eventually_count_pos, uniform_signal twin hx hd,
    h₁.eventually (gt_mem_nhds zero_lt_one), h₂.eventually (gt_mem_nhds (half_pos he))]
      with T hn hsig ha heps
  have hn' : 0 < (Ncount 0 T : ℝ) := by positivity
  have hub : ∀ i, |shift X T i| ≤ A / (Ncount 0 T : ℝ) := by
    intro i
    have hresp : response silent T i = 1 := by simp [response, test, silent]
    unfold shift tilt
    rw [hresp, mul_one, model, silent_target, add_zero, mul_one,
      abs_div, abs_of_pos hn', abs_mul, abs_of_pos hb]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact (abs_sub_le _ (rate twin X) _).trans (add_le_add (hsig _).le le_rfl)
  have hq : quadError (copyOrdinate T) (shift X T) / Vzero T < ε/2 := by
    apply (div_lt_iff₀ (V_pos hn)).mpr
    exact (weighted_quad (copyOrdinate T) (shift X T) hub ha.le).trans_lt
      (mul_lt_mul_of_pos_right heps (V_pos hn))
  rw [Real.dist_eq]
  refine (scaled_error hn (fun y => (hsig y).le)).trans_lt ?_
  rw [hδ]
  linarith

end Silent
end RiemannResearch.Analysis.TiltedPrimeOrdinate

run_cmd do
  for decl in [``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.joint,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.cofinal_band,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.pass_iff,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.diagonal_limit,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.optimum_eq_inf,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.cost_limit,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.interior_iff,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.of_open_band,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.scaled_error,
      ``RiemannResearch.Analysis.TiltedPrimeOrdinate.Silent.scaled_limit] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

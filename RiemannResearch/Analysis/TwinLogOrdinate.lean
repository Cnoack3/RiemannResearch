import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.TwinLogIntegral
import RiemannResearch.Analysis.TwinLogSeparation
import RiemannResearch.Analysis.MellinPrimeResolvent
import RiemannResearch.Analysis.MellinTwinZeroTest
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.CalibratedMultiplicity
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.LiminfLimsup
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# The actual ordinate form of the signed three-halves criterion

The bounded window identity uses no hypothesis on zeros. The moving
window version under RH uses one band with multiplicities via the
compact Weil formula. No pair lower bound is assumed in these equivalences.
-/
noncomputable section
open Filter Finset
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.TwinLogFilter
open MellinPrimeResolvent CalibratedTwins ActualZeroOrdinate

def picked (X : ℝ) (r : ℕ → ℝ) := (labels X).filter fun n => 3/4 < r n

theorem pick {n : ℕ} {r : ℝ} (h : |r - coeff n| ≤ 1 / 8) :
    3/4 < r ↔ n.Prime := by
  by_cases hp : n.Prime
  · rw [prime_one hp] at h
    exact iff_of_true (by linarith [abs_le.mp h]) hp
  exact iff_of_false (by linarith [abs_le.mp h, (composite_bound hp).2]) hp

theorem picked_eq {X : ℝ} {r : ℕ → ℝ}
    (h : ∀ n ∈ labels X, |r n - coeff n| ≤ 1 / 8) : picked X r = primes X :=
  filter_congr (fun n hn => pick (h n hn))

def fixedJ (X T : ℝ) := signed X (picked X (zeroCoeff T))

theorem fixed_eq (X : ℝ) : ∀ᶠ T in atTop, fixedJ X T = J X := by
  have hn (n : ℕ) : ∀ᶠ T in atTop, |zeroCoeff T n - coeff n| ≤ 1 / 8 := by
    filter_upwards [(Metric.tendsto_nhds.mp (zeroCoeff_limit n)) (1 / 8)
      (by norm_num)] with T h
    rw [Real.dist_eq] at h
    exact h.le
  have hall : ∀ᶠ T in atTop, ∀ n ∈ labels X, |zeroCoeff T n - coeff n| ≤ 1 / 8 :=
    (eventually_all_finset _).mpr (fun n _ => hn n)
  filter_upwards [hall] with T h
  rw [fixedJ, picked_eq h, J]

def linePoint (γ : ℝ) : ℂ := 1 / 2 + (γ : ℂ) * Complex.I

def lineReading (T : ℝ) (H : ℕ → ℂ → ℂ) (n : ℕ) : ℝ :=
  (∑ i : Copies (2 * T), if T < copyOrdinate (2*T) i then
    -((n : ℂ) ^ linePoint (copyOrdinate (2*T) i) *
      H n (linePoint (copyOrdinate (2*T) i) - (3 * (T:ℂ) / 2)*Complex.I)).re
    else 0) / Real.log n

theorem lineReading_eq (rh : RiemannHypothesis) (T : ℝ) (H : ℕ → ℂ → ℂ) (n : ℕ) :
    lineReading T H n = CalibratedTwins.reading T H n := by
  unfold lineReading CalibratedTwins.reading
  congr 1
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hz,ht,_⟩ := mem_cutoff.mp i.1.property
  have hreal : i.1.val.re = 1/2 := by
    apply rh _ hz.1
    · rintro ⟨n,e⟩
      rw [e] at ht
      simp at ht
    · intro e
      rw [e] at ht
      simp at ht
  have he : linePoint (copyOrdinate (2*T) i) = i.1.val := by
    apply Complex.ext <;> simp [linePoint,copyOrdinate,hreal]
  simp only [CalibratedTwins.wave, he]

def movingJ (φ : ℝ → ℂ) (X : ℝ) :=
  signed X (picked X (lineReading (LocalizedTwins.height ⌊X⌋₊)
    (LocalizedTwins.kernel φ ⌊X⌋₊)))

theorem moving_eq (rh : RiemannHypothesis) {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    movingJ φ =ᶠ[atTop] J := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (LocalizedTwins.all_jumps hf hs h0)
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (N:ℝ)] with X hx hnx
  have hx0 : 0 ≤ X := by linarith
  have hfl := Nat.lt_floor_add_one X
  have he : 1 ≤ (⌊X⌋₊ : ℝ) := by linarith
  have hv := hN ⌊X⌋₊ ((Nat.le_floor_iff hx0).mpr hnx)
  unfold movingJ J
  apply congrArg (signed X)
  apply picked_eq
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hu' : (n:ℝ) ≤ 3*X/2+2 := (Nat.le_floor_iff (by linarith : 0 ≤ 3*X/2+2)).mp hu
  have hbound : n ≤ 2 * ⌊X⌋₊ + 2 := by
    exact_mod_cast (show (n:ℝ) ≤ 2 * (⌊X⌋₊ : ℝ) + 2 by linarith)
  have h := hv n hl hbound
  rw [CalibratedMultiplicity.psi_jump] at h
  rw [lineReading_eq rh, coeff]
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem often_iff : (∃ᶠ X in atTop, 1/2 < J X) ↔ Twins := by
  constructor
  · intro h N
    obtain ⟨X,hJ,h16,hN⟩ := (h.and_eventually ((eventually_ge_atTop (16:ℝ)).and
      (eventually_ge_atTop (N:ℝ)))).exists
    obtain ⟨p,hp⟩ := (crossing h16).mpr hJ
    obtain ⟨ha,_,h1,h2⟩ := (mem_hits h16).mp hp
    exact ⟨p,by exact_mod_cast hN.trans_lt ha,h1,h2⟩
  · intro h
    apply frequently_atTop.mpr
    intro A
    obtain ⟨p,hp,h1,h2⟩ := h ⌈max 17 (A+1)⌉₊
    have hu := (Nat.le_ceil (max 17 (A+1))).trans_lt
      (show (⌈max 17 (A+1)⌉₊:ℝ) < p by exact_mod_cast hp)
    have hl := (max_lt_iff.mp hu).1
    have hb := (max_lt_iff.mp hu).2
    have hx : 16 ≤ (p:ℝ)-1 := by linarith
    exact ⟨(p:ℝ)-1,by linarith,(crossing hx).mp
      ⟨p,(mem_hits hx).mpr ⟨by linarith,by linarith,h1,h2⟩⟩⟩

/-- Use extended reals so unbounded counts have the intended limsup. -/
def upper (f : ℝ → ℝ) := limsup (fun X => (f X : EReal)) atTop

theorem limsup_iff : ((1/2 : ℝ) : EReal) < upper J ↔ Twins := by
  constructor
  · intro h
    apply often_iff.mp
    have h' : ∃ᶠ X in atTop, ((1/2 : ℝ) : EReal) < (J X : EReal) :=
      frequently_lt_of_lt_limsup (h := h)
    exact h'.mono fun X hx => EReal.coe_lt_coe_iff.mp hx
  · intro h
    have hu : ∃ᶠ X in atTop, ((3/4 : ℝ) : EReal) ≤ (J X : EReal) := by
      apply ((often_iff.mpr h).and_eventually (eventually_ge_atTop (16:ℝ))).mono
      rintro X ⟨hj,hx⟩
      have hn : (1:ℝ) ≤ (hits X).card := by
        exact_mod_cast card_pos.mpr ((crossing hx).mpr hj)
      have he := (margin hx).trans (one_div_le_one_div_of_le (by norm_num) hx)
      exact EReal.coe_le_coe_iff.mpr (by linarith [abs_le.mp he])
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num : (1/2:ℝ) < 3/4))
      (le_limsup_of_frequently_le hu)

/-- A single pair clears the entire error budget, however sparse the other windows. -/
theorem threshold_iff : (∃ᶠ X in atTop, 1 / X < J X) ↔ Twins := by
  rw [← often_iff]
  constructor
  · intro h
    apply (h.and_eventually (eventually_ge_atTop (16:ℝ))).mono
    rintro X ⟨hx,hX⟩
    apply (crossing hX).mp
    by_contra hh
    have he := margin hX
    rw [not_nonempty_iff_eq_empty.mp hh, card_empty, Nat.cast_zero, sub_zero] at he
    exact hx.not_ge ((le_abs_self _).trans he)
  · intro h
    apply (h.and_eventually (eventually_ge_atTop (16:ℝ))).mono
    rintro X ⟨hx,hX⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith : 2 ≤ X)) hx

theorem positive_iff : (0 : EReal) < upper J ↔ Twins := by
  constructor
  · intro h
    by_contra hn
    have he : ∀ᶠ X in atTop, J X ≤ 1/X := by
      have hh : ¬ ∃ᶠ X in atTop, 1/X < J X := mt threshold_iff.mp hn
      exact (not_frequently.mp hh).mono fun _ h' => le_of_not_gt h'
    have ht : Tendsto (fun X : ℝ => ((1 / X : ℝ) : EReal)) atTop (𝓝 0) := by
      have hr : Tendsto (fun X : ℝ => 1 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using EReal.tendsto_coe.mpr hr
    apply h.not_ge
    unfold upper
    rw [← ht.limsup_eq]
    exact limsup_le_limsup (he.mono (fun _ hx => EReal.coe_le_coe_iff.mpr hx))
  · intro h
    exact lt_trans (by norm_num : (0 : EReal) < ((1/2 : ℝ) : EReal)) (limsup_iff.mpr h)

def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def profile (x : ℝ) := (bump x : ℂ)

theorem profile_eq (rh : RiemannHypothesis) :
    movingJ profile =ᶠ[atTop] J := by
  apply moving_eq rh
  · exact Complex.ofRealCLM.contDiff.comp bump.contDiff
  · intro u hu
    by_contra! h
    have he := bump.zero_of_le_dist (x := u) (by
      rw [Real.dist_eq, sub_zero]
      exact h.le)
    exact hu (by simp [profile, he])
  · have he := bump.one_of_mem_closedBall (x := 0)
      (Metric.mem_closedBall_self bump.rIn_pos.le)
    simp [profile, he]

theorem ordinate_budget_iff (rh : RiemannHypothesis) :
    (∃ᶠ X in atTop, 1 / X < movingJ profile X) ↔ Twins := by
  rw [← threshold_iff]
  constructor
  · intro h
    apply (h.and_eventually (profile_eq rh)).mono
    rintro X ⟨hX,he⟩
    exact he ▸ hX
  · intro h
    apply (h.and_eventually (profile_eq rh)).mono
    rintro X ⟨hX,he⟩
    rw [he]
    exact hX

theorem ordinate_iff (rh : RiemannHypothesis) {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ)
    (hs : ∀ u, φ u ≠ 0 → |u| ≤ 1) (h0 : φ 0 = 1) :
    ((1/2 : ℝ) : EReal) < upper (movingJ φ) ↔ Twins := by
  have he : upper (movingJ φ) = upper J := by
    unfold upper
    apply limsup_congr
    filter_upwards [moving_eq rh hf hs h0] with X hX
    rw [hX]
  rw [he, limsup_iff]

end RiemannResearch.Analysis.TwinLogFilter

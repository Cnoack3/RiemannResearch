import RiemannResearch.Analysis.XiOverlapPositivity
import RiemannResearch.Analysis.CompanionPoisson
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.Analytic.Order

/-!
# The overlap fraction seen from one actual zeta zero

Blowing up a zero along any fixed non-tangential ray retains exactly (m-1)/m.
Both fields are evaluated away from the critical line.
-/
noncomputable section
open Filter Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.XiOverlap

def point (h t : ℝ) : ℂ := ((1 / 2+h : ℝ) : ℂ) + (t:ℂ)*Complex.I
def A (h t : ℝ) := (logDeriv xi (point h t)).re
def B (h t : ℝ) := (logDeriv xiDeriv (point h t)).re
def fraction (h t : ℝ) := min (A h t) (B h t) / A h t

theorem right {h : ℝ} (hh : 0 < h) (t : ℝ) : 1 / 2 < (point h t).re := by
  simpa [point] using hh

theorem A_pos (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 < A h t := first_pos rh (right hh t)

theorem fraction_bounds (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    0 ≤ fraction h t ∧ fraction h t ≤ 1 := by
  have ha := A_pos rh hh t
  have hb : 0 ≤ B h t := second_nonneg rh (right hh t)
  exact ⟨div_nonneg (le_min ha.le hb) ha.le,(div_le_one ha).mpr (min_le_left _ _)⟩

theorem A_continuous (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    Continuous (A h) := by
  have hc : Continuous (point h) := by unfold point; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn : xi (point h t) ≠ 0 := fun e =>
    (right hh t).ne' (RH_implies_on_line rh ((xi_eq_zero_iff _).mp e))
  exact Complex.continuous_re.continuousAt.comp
    (((xiDeriv_analyticAt _).continuousAt.div (xi_analyticAt _).continuousAt hn).comp
      hc.continuousAt)

theorem fraction_continuous (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    Continuous (fraction h) := by
  have hc : Continuous (point h) := by unfold point; fun_prop
  have ha := A_continuous rh hh
  have hb : Continuous (B h) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn := deriv_ne rh (right hh t)
    exact Complex.continuous_re.continuousAt.comp
      (((xiDeriv_analyticAt _).deriv.continuousAt.div
        (xiDeriv_analyticAt _).continuousAt hn).comp hc.continuousAt)
  exact (ha.min hb).div ha (fun t => (A_pos rh hh t).ne')

private theorem residue {f : ℂ → ℂ} {ρ : ℂ} (ha : AnalyticAt ℂ f ρ)
    (ht : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun s => (s-ρ)*logDeriv f s) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  let m := analyticOrderNatAt f ρ
  obtain ⟨g,hg,hg₀,hfac⟩ := ha.analyticOrderAt_ne_top.mp ht
  have hfactor : f =ᶠ[𝓝 ρ] (fun s => (s-ρ)^m * g s) := hfac
  have hreg : ContinuousAt (fun s => logDeriv g s) ρ :=
    hg.deriv.continuousAt.div hg.continuousAt hg₀
  have hlim : Tendsto (fun s => (m:ℂ) + (s-ρ)*logDeriv g s) (𝓝[≠] ρ) (𝓝 (m:ℂ)) := by
    have hcont : ContinuousAt (fun s => (m:ℂ) + (s-ρ)*logDeriv g s) ρ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hreg)
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hfactor.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hg₀),
    mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt] with s hs hfs hgs hgas
  have hsr : s-ρ ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
  have hh : f =ᶠ[𝓝 s] (fun u : ℂ => (u-ρ)^m * g u) := hfs
  have he : logDeriv f s = logDeriv (fun u : ℂ => (u-ρ)^m * g u) s := by
    simp only [logDeriv_apply, hh.deriv_eq, hh.self_of_nhds]
  have hw : logDeriv (fun u : ℂ => (u-ρ)^m) s = (m:ℂ)/(s-ρ) := by
    rw [show (fun u : ℂ => (u-ρ)^m) = (fun u : ℂ => u^m) ∘ (fun u => u-ρ) from rfl,
      logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
    simp
  rw [he, logDeriv_mul (f := fun u : ℂ => (u-ρ)^m) (g := g) s
    (pow_ne_zero _ hsr) hgs (by fun_prop) hgas.differentiableAt, hw]
  field_simp [hsr] <;> ring

private theorem profile {f : ℂ → ℂ} {ρ : ℂ} (ha : AnalyticAt ℂ f ρ)
    (ht : analyticOrderAt f ρ ≠ ⊤) (hr : ρ.re = 1 / 2) (u : ℝ) :
    Tendsto (fun h : ℝ => h * (logDeriv f (point h (ρ.im+h*u))).re) (𝓝[>] 0)
      (𝓝 ((analyticOrderNatAt f ρ:ℝ)/(1+u^2))) := by
  let z := (1:ℂ) + (u:ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp [z] at this
  have he (h : ℝ) : point h (ρ.im+h*u) - ρ = (h:ℂ)*z := by
    apply Complex.ext <;> simp [point,z,hr] <;> ring
  have hl : Tendsto (fun h : ℝ => point h (ρ.im+h*u)) (𝓝[>] 0) (𝓝[≠] ρ) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun h : ℝ => point h (ρ.im+h*u)) := by unfold point; fun_prop
      have he0 : point 0 (ρ.im+0*u) = ρ := sub_eq_zero.mp (by rw [he]; simp)
      simpa only [he0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds
        (s := Set.Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hx : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < h from hh))
      exact sub_ne_zero.mp (by rw [he]; exact mul_ne_zero hx hz)
  have ht' := (Complex.continuous_re.tendsto _).comp
    (((residue ha ht).comp hl).div_const z)
  have hm (m : ℕ) : ((m:ℂ)/z).re = (m:ℝ)/(1+u^2) := by
    simp [Complex.div_re,Complex.normSq_apply,z,pow_two]
  rw [hm] at ht'
  apply ht'.congr'
  filter_upwards with h
  simp only [Function.comp_apply,he,Pi.div_apply,Pi.mul_apply]
  rw [show (h:ℂ)*z * logDeriv f (point h (ρ.im+h*u)) / z =
      (h:ℂ) * logDeriv f (point h (ρ.im+h*u)) by field_simp]
  simp

theorem orders (ρ : NontrivialZero) :
    (analyticOrderNatAt xiDeriv ρ.val : ℝ) = (zeroMult ρ.val : ℝ) - 1 := by
  have hz := (xi_eq_zero_iff _).mpr ρ.property
  have he : analyticOrderAt xi ρ.val = analyticOrderAt xiDeriv ρ.val + 1 := by
    simpa only [hz,sub_zero,xiDeriv] using (xi_analyticAt ρ.val).analyticOrderAt_deriv_add_one.symm
  have hn : analyticOrderNatAt xi ρ.val = analyticOrderNatAt xiDeriv ρ.val + 1 := by
    rw [analyticOrderNatAt,he,← xiDerivMult_cast,← Nat.cast_add_one,ENat.toNat_natCast]
    rfl
  rw [analyticOrderNatAt_xi ρ.property] at hn
  rw [hn,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem A_profile (rh : RiemannHypothesis) (ρ : NontrivialZero) (u : ℝ) :
    Tendsto (fun h : ℝ => h * A h (ρ.val.im+h*u)) (𝓝[>] 0)
      (𝓝 ((zeroMult ρ.val:ℝ)/(1+u^2))) := by
  have hr := RH_implies_on_line rh ρ.property
  have hn : analyticOrderAt xi ρ.val ≠ ⊤ := by
    intro e
    have he := analyticOrderNatAt_xi ρ.property
    rw [analyticOrderNatAt,e,ENat.toNat_top] at he
    exact (Nat.ne_of_gt (zetaSeam.one_le_mult ρ.val ρ.property)) he.symm
  have ha := profile (xi_analyticAt ρ.val) hn hr u
  rw [analyticOrderNatAt_xi ρ.property] at ha
  exact ha

theorem fraction_profile (rh : RiemannHypothesis) (ρ : NontrivialZero) (u : ℝ) :
    Tendsto (fun h : ℝ => fraction h (ρ.val.im+h*u)) (𝓝[>] 0)
      (𝓝 (((zeroMult ρ.val:ℝ)-1)/(zeroMult ρ.val:ℝ))) := by
  have hr := RH_implies_on_line rh ρ.property
  have ha := A_profile rh ρ u
  have hb := profile (xiDeriv_analyticAt ρ.val) (analyticOrderAt_xiDeriv_ne_top _) hr u
  rw [orders ρ] at hb
  have hm : 0 < (zeroMult ρ.val:ℝ) := lt_of_lt_of_le zero_lt_one (CompanionPoisson.mult_ge_one ρ)
  have hu : 0 < 1+u^2 := by positivity
  have hlim := (ha.min hb).div ha (div_pos hm hu).ne'
  rw [min_eq_right (div_le_div_of_nonneg_right (by linarith) hu.le),
    div_div_div_cancel_right₀ hu.ne'] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [Pi.div_apply]
  rw [← mul_min_of_nonneg _ _ hp.le,mul_div_mul_left _ _ hp.ne']
  rfl

end RiemannResearch.Analysis.XiOverlap

import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith

/-!
# Vertical curvature of the squared zeta modulus

Source: RH edition of the KPZ edge manuscript, p. i. The proof initially
works at any zero away from the pole. RH is used to cover every nontrivial
zero by the critical-line statistic. There is no simplicity assumption.
-/
noncomputable section
open Filter Zeta23
open scoped Topology RealInnerProductSpace
namespace RiemannResearch.Analysis.ZeroCurvature

theorem multiplicity_one {ρ : ℂ} (hp : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    zeroMult ρ = 1 ↔ deriv riemannZeta ρ ≠ 0 := by
  have ha := analyticAt_riemannZeta hp
  unfold zeroMult
  constructor
  · intro he
    have hn : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      intro ht
      simp [ht] at he
    have hv := ENat.natCast_toNat hn
    rw [he] at hv
    have hd := (analyticOrderAt_deriv_eq_iff (n := 0) ha hz).mp (by simpa using hv.symm)
    exact ha.deriv.analyticOrderAt_eq_zero.mp (by simpa using hd)
  · intro hd
    simp [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd]

/-- Real second derivative along a complex line, at a zero. -/
theorem normSq_second {f : ℂ → ℂ} {x : ℝ} (ha : AnalyticAt ℂ f ↑x) (hz : f ↑x = 0) :
    deriv (deriv (fun u : ℝ => ‖f ↑u‖ ^ 2)) x = 2 * ‖deriv f ↑x‖ ^ 2 := by
  have he : deriv (fun u : ℝ => ‖f ↑u‖ ^ 2) =ᶠ[𝓝 x]
      (fun u : ℝ => 2 * inner ℝ (f ↑u) (deriv f ↑u)) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually ha.eventually_analyticAt]
      with u hu
    exact hu.differentiableAt.hasDerivAt.comp_ofReal.norm_sq.deriv
  rw [he.deriv_eq]
  have hd := ha.differentiableAt.hasDerivAt.comp_ofReal
  have hd' := ha.deriv.differentiableAt.hasDerivAt.comp_ofReal
  simpa [hz, real_inner_self_eq_norm_sq] using
    ((hd.inner ℝ hd').const_mul (2 : ℝ)).deriv

def density (t : ℝ) := ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2

theorem critical_curvature (t : ℝ) (hz : riemannZeta (1 / 2 + (t : ℂ) * Complex.I) = 0) :
    deriv (deriv density) t =
      2 * ‖deriv riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
  let g : ℂ → ℂ := fun z => 1 / 2 + z * Complex.I
  have hp : g ↑t ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [g] at hr
  have hg : AnalyticAt ℂ g ↑t := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hd : HasDerivAt g Complex.I ↑t := by
    simpa [g] using (((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).const_add (1 / 2 : ℂ))
  have hc := (analyticAt_riemannZeta hp).comp hg
  have hder := ((differentiableAt_riemannZeta hp).hasDerivAt.comp _ hd).deriv
  change deriv (deriv (fun u : ℝ => ‖(riemannZeta ∘ g) ↑u‖ ^ 2)) t = _
  rw [normSq_second hc hz, hder, norm_mul, Complex.norm_I, mul_one]

theorem simple_iff_positive (rh : RiemannHypothesis) {ρ : ℂ} (hz : IsNontrivialZero ρ) :
    zeroMult ρ = 1 ↔ 0 < deriv (deriv density) ρ.im := by
  have he : (1 / 2 + (ρ.im : ℂ) * Complex.I) = ρ := by
    apply Complex.ext <;> simp [RH_implies_on_line rh hz]
  have hp : ρ ≠ 1 := by
    intro h
    have := hz.2.2
    simp [h] at this
  rw [critical_curvature _ (by rw [he]; exact hz.1), he, multiplicity_one hp hz.1]
  exact ⟨fun h => mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr h)),
    fun h hn => by simp [hn] at h⟩

/-- info: 'RiemannResearch.Analysis.ZeroCurvature.simple_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_positive

end RiemannResearch.Analysis.ZeroCurvature

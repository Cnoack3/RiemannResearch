import RiemannResearch.Analysis.FZPrimeScale
import RiemannResearch.Analysis.FZTwoWidths
import RiemannResearch.Analysis.FZSharpInterval
import RiemannResearch.Analysis.FZWeakLimits
import RiemannResearch.Analysis.FSZModes
import RiemannResearch.Analysis.FSZFullArc
import RiemannResearch.Analysis.FSZPackets
import RiemannResearch.Analysis.FSZLocal

/-!
# Theorem 2 on one circle lattice

Ford, Soundararajan and Zaharescu, arXiv:0805.2745v3, Theorem 2.
The upper band is needed only for the chosen scale. The lower modes
use the real Landau formula in FZGrowingBand. Everything below applies
to the actual zeta ordinates with analytic multiplicities.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval

theorem mean_interval (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (hp : Profile α G) (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (hub : MeanBand α) : IntervalLaw α G := by
  apply (interval_iff_uniform h0).mpr
  refine uniform_of_quartic hg h0 h1 fourth_lower ?_
  intro B ε hB he
  filter_upwards [small_primitive_mean rh ha hp hub hB he] with T ht
  intro n _ hn z
  exact (fourth_upper (int_centered α T hp.cont) n z).trans
    (mul_le_mul_of_nonneg_right (ht n hn) (by positivity))

theorem lattice_interval (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (hp : Profile α G) (hg : ContDiff ℝ 1 G)
    (h0 : G 0 = 0) (h1 : G 1 = 0) (hub : UpperBand α) : IntervalLaw α G :=
  mean_interval rh ha hp hg h0 h1 (hub.mean ha)

theorem lattice_resonance (rh : RiemannHypothesis) {p a q : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hq : 0 < q) (hc : a.Coprime q) (hub : UpperBand (scale p a q)) :
    IntervalLaw (scale p a q) (resonant p a q) ∧
    Tendsto (fun T => Real.log T * arcD (scale p a q) T) atTop
      (𝓝 (2 * sharpConstant p a q)) := by
  obtain ⟨h0,h1⟩ := prime_ends hp ha q
  have h := lattice_interval rh (scale_pos hp ha hq) (prime_profile hp ha hq hc)
    (prime_smooth hp ha q) h0 h1 hub
  exact ⟨h,prime_arc_limit hp ha hq hc h⟩

theorem lattice_flat (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α)
    (hn : Nonresonant α) (hub : UpperBand α) :
    IntervalLaw α (fun _ => 0) ∧ Tendsto (fun T => Real.log T * arcD α T) atTop (𝓝 0) := by
  have h := lattice_interval rh ha (flat_profile ha hn) contDiff_const rfl rfl hub
  exact ⟨h,flat_arc_limit h⟩

theorem mean_theorem_two (rh : RiemannHypothesis) {α : ℝ} (ha : 0 < α) (h : MeanBand α)
    {G : ℝ → ℝ} (hp : ArithmeticProfile α G) :
    IntervalLaw α G ∧ ∃ C : ℝ, Tendsto (fun T => Real.log T * arcD α T) atTop (𝓝 C) ∧
      ((Nonresonant α ∧ C = 0) ∨
       ∃ p a q : ℕ, p.Prime ∧ 0 < a ∧ 0 < q ∧ a.Coprime q ∧
         α = scale p a q ∧ C = 2 * sharpConstant p a q) := by
  unfold ArithmeticProfile at hp
  rw [abs_of_pos ha] at hp
  rcases hp with ⟨hn,rfl⟩ | ⟨p,a,q,hh,ha',hq,hc,rfl,rfl⟩
  · have hl := mean_interval rh ha (flat_profile ha hn) contDiff_const rfl rfl h
    exact ⟨hl,0,flat_arc_limit hl,Or.inl ⟨hn,rfl⟩⟩
  · obtain ⟨h0,h1⟩ := prime_ends hh ha' q
    have hl := mean_interval rh ha (prime_profile hh ha' hq hc)
      (prime_smooth hh ha' q) h0 h1 h
    exact ⟨hl,_,prime_arc_limit hh ha' hq hc hl,Or.inr ⟨p,a,q,hh,ha',hq,hc,rfl,rfl⟩⟩

theorem theorem_two (rh : RiemannHypothesis) (h : ConjectureThree) {α : ℝ} (ha : 0 < α)
    {G : ℝ → ℝ} (hp : ArithmeticProfile α G) :
    IntervalLaw α G ∧ ∃ C : ℝ, Tendsto (fun T => Real.log T * arcD α T) atTop (𝓝 C) ∧
      ((Nonresonant α ∧ C = 0) ∨
       ∃ p a q : ℕ, p.Prime ∧ 0 < a ∧ 0 < q ∧ a.Coprime q ∧
         α = scale p a q ∧ C = 2 * sharpConstant p a q) :=
  mean_theorem_two rh ha ((h.upper α).mean ha) hp

end RiemannResearch.Analysis.FZInterval

end

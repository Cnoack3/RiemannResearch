import RiemannResearch.Analysis.RunStrideSeparation
import RiemannResearch.Analysis.RunSingleLog
import RiemannResearch.Analysis.RunOddApprox
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunPairLog
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Two distinct progressions of a common slope

A single small reading gives an exponentially accurate odd approximant.
Distinct strides preclude two such readings anywhere within a shared
exponential window. The progression carrying all the large readings
may change with the window.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

private theorem phase_approx {r N v : ℕ} {x c d : ℝ} (hd : 0 < d)
    (hc : 7*d ≤ c) (hr : N ≤ r) (hr' : 2*(r : ℝ)+1 ≤ Real.exp (d*N))
    (he : |Real.cos (((r : ℝ) + 1 / 2) * (stride v * x))| *
        Real.exp (c * (2 * (r : ℝ) + 1)) < 1 / 4) :
    ∃ q m : ℤ, q ≠ 0 ∧ m ≠ 0 ∧ |(q : ℝ)| ≤ Real.exp (d*N) ∧
      |q * (stride v * (x / Real.pi)) - (m : ℝ)| * Real.exp (d*N)^7 < 1 / 4 := by
  obtain ⟨m,hm,h⟩ := odd_approx_cos ((2*(r : ℝ)+1)*(stride v*(x/Real.pi)))
  have hid : (2*(r : ℝ)+1)*(stride v*(x/Real.pi))*Real.pi/2 =
      ((r : ℝ)+1 / 2)*(stride v*x) := by
    field_simp
    <;> ring
  rw [hid] at h
  refine ⟨2*(r : ℤ)+1,m,by omega,?_,?_,?_⟩
  · obtain ⟨a,ha⟩ := hm
    omega
  · push_cast
    rwa [abs_of_pos (by positivity : 0 < 2*(r : ℝ)+1)]
  · push_cast
    refine (mul_le_mul h ?_ (by positivity) (abs_nonneg _)).trans_lt he
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    rw [← mul_assoc]
    have hNr : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hbound : (N : ℝ) ≤ 2 * (r : ℝ) + 1 := by
      linarith only [hNr, Nat.cast_nonneg (α := ℝ) r]
    exact mul_le_mul hc hbound (Nat.cast_nonneg N) (by linarith only [hc, hd])

def highWindow (v N : ℕ) (d u : ℝ) : Prop :=
  ∀ r : ℕ, N ≤ r → 2*(r : ℝ)+1 ≤ Real.exp (d*N) → u < jumpLog (runIndex v r)

/-- In every sufficiently late window, at least one of any two fixed
distinct valuations of the slope has no subcritical observation. -/
theorem joint_high_windows {j v w : ℕ} (hj : 4 ≤ j) (hn : ¬ leaderException j)
    (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (hs : 4 + (v + 1).factorization 2 = j) (ht : 4 + (w + 1).factorization 2 = j)
    {u : ℝ} (hu : 0 ≤ u) (hp : u < slopeRate j) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, highWindow v N d u ∨ highWindow w N d u := by
  have he : ∃ b : ℕ, j < b ∧ ∃ z, FirstLeader j z ∧ FirstLeader b z := by
    by_contra h
    exact hn ⟨hu.trans_lt hp, fun b hb z hz hz' => (h ⟨b,hb,z,hz,hz'⟩).elim⟩
  obtain ⟨b,hb,z,hz,hz'⟩ := he
  have huniq := fun {y} (hm : y ∈ modes j) (he : rate j y = rate j z) =>
    first_unique (by omega) hb hz hz' hm he
  have hp' : u < rate j z := by
    by_contra! h
    exact hp.not_ge (slopeRate_le hu fun y hm => (hz.2.1 y hm).trans h)
  obtain ⟨c,hc,hv'⟩ := small_jump_phase hv hs hz huniq hu hp'
  obtain ⟨f,hf,hw'⟩ := small_jump_phase hw ht hz huniq hu hp'
  let d := min c f / 7
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K,hK⟩ := no_joint_approx hne (freq j z / Real.pi)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hv'.and hw')
  refine ⟨d,hd,?_⟩
  have hlim := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  filter_upwards [eventually_ge_atTop A,hlim.eventually (eventually_ge_atTop K)]
    with N ha hk
  by_cases h : highWindow v N d u
  · exact Or.inl h
  unfold highWindow at h
  push Not at h
  obtain ⟨r,hr,hr',hl⟩ := h
  right
  intro s hs' hs''
  by_contra! hl'
  obtain ⟨q,m,hq,_,hq',hm⟩ := phase_approx hd
    (by unfold d; linarith [min_le_left c f]) hr hr' ((hA r (ha.trans hr)).1 hl)
  obtain ⟨p,n,_,hn',hp'',hn''⟩ := phase_approx hd
    (by unfold d; linarith [min_le_right c f]) hs' hs'' ((hA s (ha.trans hs')).2 hl')
  change K ≤ Real.exp ((N : ℝ)*d) at hk
  rw [mul_comm] at hk
  exact hK _ hk q p m n hq hn' hq' hp'' hm hn''

#print axioms joint_high_windows
end RiemannResearch.Analysis.PrimeRuns

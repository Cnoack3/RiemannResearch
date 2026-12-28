import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# A sixth Fourier mode separates rank gain from a prime race

Source: user's TP-06 question on Mellin rigidity and the OpenAI tensor method.
The centered product has an exact in-phase component and a separate
quadrature component. Dirichlet's theorem forces arbitrarily late
quadrature jumps even when the real component does not change there.
Strict rank gain on arbitrarily late windows remains open.
-/
noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi PrimorialProjection TwinDelta TwinPowerTransfer CalibratedTwins

def rootSix : ℂ := ⟨1/2,Real.sqrt 3 / 2⟩

theorem root_quadratic : rootSix^2 = rootSix - 1 := by
  apply Complex.ext <;> simp [rootSix,pow_two] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem root_order : rootSix^6 = 1 ∧ rootSix^3 ≠ 1 ∧ rootSix^2 ≠ 1 := by
  have hc : rootSix^3 = -1 := by
    rw [show rootSix^3 = rootSix^2*rootSix by ring,root_quadratic,sub_mul,← pow_two,root_quadratic]
    ring
  refine ⟨by rw [show 6 = 3*2 by rfl,pow_mul,hc]; norm_num,by rw [hc]; norm_num,?_⟩
  rw [root_quadratic]
  intro h
  have := congrArg Complex.re h
  norm_num [rootSix] at this

/-- Ordered offsets -2,-1,0,1,2,3 from a site p = 5 mod 6.
The center is 2b at multiples of 3 and b elsewhere. -/
def sixthCell (z b x y : ℂ) : ℂ :=
  z^4 * (-2*b) * (x-b) + z^5 * (-b) * (-2*b) + (x-b) * (y-b)
    + z * (-2*b) * (-b) + z^2 * (y-b) * (-2*b) + z^3 * (-b) * (-b)

theorem sixth_split {z : ℂ} (hz : z ^ 2 = z - 1) (b x y : ℂ) :
    sixthCell z b x y = x*y + (2*z-1)*b*(x-y) := by
  have h3 : z^3 = -1 := by rw [show z^3 = z^2*z by ring,hz,sub_mul,← pow_two,hz]; ring
  have h4 : z^4 = -z := by rw [show z^4 = z^3*z by ring,h3]; ring
  have h5 : z^5 = 1-z := by rw [show z^5 = z^4*z by ring,h4,neg_mul,← pow_two,hz]; ring
  unfold sixthCell
  rw [h5,h4,h3,hz]
  ring

open scoped Classical in
def readBit (r : ℕ → ℝ) (n : ℕ) : ℝ := if Detect r n then 1 else 0

def tone (z : ℂ) (r : ℕ → ℝ) (b : ℝ) (p : ℕ) : ℂ :=
  if p % 6 = 5 then sixthCell z b (readBit r p) (readBit r (p+2)) else 0

def weightedTone (X : ℕ) (r : ℕ → ℝ) (z : ℂ) (b : ℕ → ℝ) (w : ℕ → ℂ) :=
  ∑ p ∈ block X, w p * tone z r (b p) p

def skew (p : ℕ) :=
  if p % 6 = 5 then indicator p - indicator (p+2) else (0:ℝ)

def imbalance (X : ℕ) := ∑ p ∈ block X, skew p

def sixthMode (X : ℕ) (r : ℕ → ℝ) :=
  weightedTone X r rootSix (fun _ => 1) (fun _ => 1)

variable {X : ℕ} {r : ℕ → ℝ}

theorem tone_exact (hx : 3 ≤ X) (hr : Recovered X r)
    {p : ℕ} (hp : p ∈ block X) {z : ℂ} (hz : z ^ 2 = z - 1) (b : ℝ) :
    tone z r b p = (bit p : ℂ) + (2*z-1)*b*(skew p : ℂ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  by_cases h : p % 6 = 5
  · have h1 := hr.primes p hl (by omega)
    have h2 := hr.primes (p+2) (by omega) (by omega)
    rw [tone,if_pos h,sixth_split hz,skew,if_pos h]
    by_cases a : p.Prime <;> by_cases d : (p+2).Prime <;>
      simp [readBit,bit,indicator,h1,h2,a,d]
  · have hc : bit p = 0 := by
      by_contra hn
      obtain ⟨h₁,h₂⟩ := TwinDelta.support (by omega : 3 < p) hn
      omega
    simp [tone,skew,h,hc]

/-- Orientation averaging works for arbitrary complex weights, including
Mellin phases, and a separate real centering constant on every cell. -/
theorem orientation_sum (hx : 3 ≤ X) (hr : Recovered X r)
    (b : ℕ → ℝ) (w : ℕ → ℂ) :
    weightedTone X r rootSix b w + weightedTone X r (1-rootSix) b w =
    2 * ∑ p ∈ block X, w p * (bit p : ℂ) := by
  have hc : (1-rootSix)^2 = (1-rootSix)-1 := by
    rw [sub_sq,root_quadratic]
    ring
  unfold weightedTone
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [tone_exact hx hr hp root_quadratic,tone_exact hx hr hp hc]
  ring

theorem mode_split (hx : 3 ≤ X) (hr : Recovered X r) :
    sixthMode X r = (delta X : ℂ) + (2*rootSix-1)*(imbalance X : ℂ) := by
  unfold sixthMode weightedTone imbalance
  rw [delta_sum,Nat.cast_sum,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p hp => by simp [tone_exact hx hr hp root_quadratic]

theorem mode_components (hx : 3 ≤ X) (hr : Recovered X r) :
    (sixthMode X r).re = delta X ∧
    (sixthMode X r).im = Real.sqrt 3 * imbalance X := by
  rw [mode_split hx hr]
  constructor <;> simp [rootSix] <;> ring_nf <;> simp

theorem mode_rank (F : Type) [Field F] (hx : 3 ≤ X) (hr : Recovered X r) :
    (labelMatrix F (hiddenLabel (supportBits X r))).rank +
      2 * (sixthMode X r).re =
    ((labelMatrix F (copiedLabel (supportBits X r))).rank : ℝ) := by
  rw [(mode_components hx hr).1]
  have h := rank_comparison F (supportBits X r)
  rw [overlap_exact hr] at h
  exact_mod_cast h

theorem imbalance_step (hx : 3 ≤ X) :
    imbalance (X+1) + skew (X+1) = imbalance X + skew (2*X+1) := by
  have he : insert (X+1) (block (X+1)) =
      insert (2*X+2) (insert (2*X+1) (block X)) := by
    ext n
    simp only [mem_insert,block,mem_Ioc]
    omega
  have h0 : skew (2*X+2) = 0 := if_neg (by omega)
  have h := congrArg (fun S : Finset ℕ => ∑ n ∈ S, skew n) he
  simp only [sum_insert (show X+1 ∉ block (X+1) by simp [block]),
    sum_insert (show 2*X+2 ∉ insert (2*X+1) (block X) by simp [block] <;> omega),
    sum_insert (show 2*X+1 ∉ block X by simp [block]),h0,zero_add] at h
  unfold imbalance
  linarith

/-- Genuine oscillation at the same frequency with no change in the rank gain. -/
theorem transverse_steps :
    ∃ᶠ X : ℕ in atTop, imbalance X = imbalance (X+1) + 1 ∧ delta X = delta (X+1) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨p,hp,hq,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N+8) (q := 30) (a := 23) (by decide) (by decide)
  change p % 30 = 23 % 30 at hmod
  let X := p - 1
  have hx : 3 ≤ X := by unfold X; omega
  have hn : X+1 = p := by unfold X; omega
  have hl : p % 6 = 5 := by omega
  have hm : (2*X+1) % 6 ≠ 5 := by omega
  have hc : ¬(p+2).Prime := by
    intro h
    have hd : 5 ∣ p+2 := by omega
    rcases h.eq_one_or_self_of_dvd 5 hd with h5|h5 <;> omega
  have hs : skew p = 1 := by simp [skew,hl,indicator,hq,hc]
  have hb : bit (2*X+1) = 0 := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := TwinDelta.support (by omega : 3 < 2*X+1) h
    omega
  refine ⟨X,by unfold X; omega,?_,?_⟩
  · have h := imbalance_step hx
    rw [hn,hs,show skew (2*X+1) = 0 from if_neg hm] at h
    rw [hn]
    linarith
  · have h := TwinDelta.step hx
    rw [hb,hn,show bit p = 0 by simp [bit,hc]] at h
    rw [hn]
    omega

theorem actual_transverse (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    let A := fun X => sixthMode X (read X (η X) (P X))
    ∃ᶠ X : ℕ in atTop, (A X).im = (A (X+1)).im + Real.sqrt 3 ∧
      (A X).re = (A (X+1)).re := by
  dsimp only
  have he : ∀ᶠ X : ℕ in atTop, (sixthMode X (read X (η X) (P X))).re = delta X ∧
      (sixthMode X (read X (η X) (P X))).im = Real.sqrt 3 * imbalance X := by
    filter_upwards [uniform_ball rh,hp,eventually_ge_atTop (3:ℕ)] with X h hx h3
    exact mode_components h3 (h _ hx.1 _ hx.2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (transverse_steps.and_eventually (eventually_ge_atTop N)).mono
  rintro X ⟨⟨hi,hd⟩,hX⟩
  obtain ⟨ha,hb⟩ := hN X hX
  obtain ⟨hc,hh⟩ := hN (X+1) (by omega)
  rw [ha,hb,hc,hh,hi,hd]
  constructor <;> ring

theorem actual_imaginary_lower (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    ∃ᶠ X in atTop, Real.sqrt 3 / 2 ≤ |(sixthMode X (read X (η X) (P X))).im| := by
  rw [frequently_atTop]
  intro N
  have h := actual_transverse rh hp
  dsimp only at h
  obtain ⟨X,hX,hi,_⟩ := frequently_atTop.1 h N
  by_cases hs : Real.sqrt 3 / 2 ≤ |(sixthMode X (read X (η X) (P X))).im|
  · exact ⟨X,hX,hs⟩
  · refine ⟨X+1,by omega,?_⟩
    have h1 := le_abs_self (sixthMode X (read X (η X) (P X))).im
    have h2 := neg_le_abs (sixthMode (X+1) (read (X+1) (η (X+1)) (P (X+1)))).im
    linarith

theorem actual_sixth (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    (∃ᶠ X in atTop, 0 < (sixthMode X (read X (η X) (P X))).re) ↔ Twins := by
  rw [← actual_copy ℂ rh hp]
  have h : ∀ᶠ X in atTop, 0 < (sixthMode X (read X (η X) (P X))).re ↔
      copyGain ℂ (supportBits X (read X (η X) (P X))) := by
    filter_upwards [uniform_ball rh,hp,eventually_ge_atTop (3:ℕ)] with X hu hX hx
    have hr := hu _ hX.1 _ hX.2
    rw [(mode_components hx hr).1,gain_iff ℂ hr,Nat.cast_pos]
  exact ⟨fun f => (f.and_eventually h).mono fun _ e => e.2.mp e.1,
    fun f => (f.and_eventually h).mono fun _ e => e.2.mpr e.1⟩

run_cmd do
  for decl in [``root_order,``sixth_split,``orientation_sum,``mode_components,
      ``mode_rank,``transverse_steps,``actual_transverse,``actual_imaginary_lower,``actual_sixth] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end

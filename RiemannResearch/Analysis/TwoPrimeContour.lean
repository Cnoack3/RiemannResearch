import RiemannResearch.Analysis.TwoPrimeMesh
import RiemannResearch.Analysis.TwoPrimeMellinReadout
import RiemannResearch.Analysis.TiltedOneSign
import RiemannResearch.Analysis.TiltedSilent
import RiemannResearch.Analysis.UnifiedPrimeOrdinate
import RiemannResearch.Analysis.CyclotomicZeroOrders
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.NumberTheory.GRHProgressions.Progression
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import RiemannResearch.RH.WeilExplicitFormula.Defs
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Signed contour samples at two horizontal shifts

For the level-six Mellin function F of TwoPrimeMesh, compare the Cauchy
integrals at z + 2h and z + 3h on one circle. The coefficient in the
difference is fixed, independent of zero locations and derivatives.
At a repeated line zero every sufficiently fine net has a failing center.
For a compact segment with all line orders at most one, the sign holds
uniformly. Neither statement assumes a conjecture on zero locations.

The final transfer to the silent probe uses RH, with separate GRH and
FieldLines entry points. The sign on arbitrary segments remains open.
Source for the mesh condition: program notebook, Note 1003.
-/

noncomputable section
open Filter Metric Zeta23 Zeta23.ThmE
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeContour
open TwoPrimeMesh TwoPrimeTail TiltedPrimeOrdinate UnifiedPrimeOrdinate ArithmeticKPZ
open RiemannResearch.NumberTheory.GRHProgressions

/-- The contour is fixed while the two evaluation points move. -/
def sample (z : ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ w in C(z, 1 / 4), (w - (z + (x : ℂ)))⁻¹ • F w

def contrast (z : ℂ) (h : ℝ) : ℝ :=
  3 * ‖sample z (2 * h)‖ ^ 2 - ‖sample z (3 * h)‖ ^ 2

theorem cauchy {z : ℂ} (hz : z.re = 1 / 2) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1 / 4) :
    sample z x = F (z + (x : ℂ)) := by
  have hd : DifferentiableOn ℂ F (closedBall z (1 / 4)) := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have hb := (Complex.abs_re_le_norm (s - z)).trans hs
    rw [Complex.sub_re, hz, abs_le] at hb
    exact (orders (s := s) (by linarith) (by linarith)).1.differentiableAt.differentiableWithinAt
  have hm : z + (x : ℂ) ∈ ball z (1 / 4) := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hx]
  have hc := (hd.mono closure_ball_subset_closedBall).diffContOnCl
  exact hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hm

theorem contrast_eq {z : ℂ} (hz : z.re = 1 / 2) {h : ℝ} (hp : 0 < h) (hh : h < 1 / 12) :
    contrast z h = 3 * ‖F (z + ((2 * h : ℝ) : ℂ))‖ ^ 2 -
      ‖F (z + ((3 * h : ℝ) : ℂ))‖ ^ 2 := by
  rw [contrast, cauchy hz (by positivity) (by linarith), cauchy hz (by positivity) (by linarith)]

private theorem pythagoras {s z : ℂ} (he : z.re = s.re) (x : ℝ) :
    ‖z + (x : ℂ) - s‖ ^ 2 = ‖z - s‖ ^ 2 + x ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, he]
  ring

/-- Control both horizontal samples by the same nonzero analytic factor. -/
private theorem factor {s : ℂ} (hs : s.re = 1 / 2) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∀ w : ℂ, ‖w - s‖ < d →
      9 * D * (‖w - s‖ ^ 2) ^ zeroMult s ≤ ‖F w‖ ^ 2 ∧
      ‖F w‖ ^ 2 ≤ 11 * D * (‖w - s‖ ^ 2) ^ zeroMult s := by
  obtain ⟨ha, ho⟩ := orders (s := s) (by linarith) (by linarith)
  obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_eq_natCast.mp ho
  let D := ‖g s‖ ^ 2 / 10
  have hD : 0 < D := by unfold D; positivity
  have hc : ContinuousAt (fun w => ‖g w‖ ^ 2) s := hg.continuousAt.norm.pow 2
  have hl : 9 * D < ‖g s‖ ^ 2 := by unfold D at *; linarith
  have hu : ‖g s‖ ^ 2 < 11 * D := by unfold D at *; linarith
  have ht : ∀ᶠ w in 𝓝 s, 9 * D ≤ ‖g w‖ ^ 2 ∧ ‖g w‖ ^ 2 ≤ 11 * D := by
    filter_upwards [hc.eventually (lt_mem_nhds hl), hc.eventually (gt_mem_nhds hu)] with w h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨d, hd, hw⟩ := Metric.eventually_nhds_iff.mp (he.and ht)
  refine ⟨D, d, hD, hd, ?_⟩
  intro w hws
  obtain ⟨he', hl', hu'⟩ := hw (show dist w s < d by rwa [dist_eq_norm])
  rw [he', smul_eq_mul, norm_mul, mul_pow, norm_pow,
    ← pow_mul ‖w - s‖ (zeroMult s) 2, Nat.mul_comm (zeroMult s) 2,
    pow_mul, mul_comm _ (‖g w‖ ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_right hl' (by positivity),
    mul_le_mul_of_nonneg_right hu' (by positivity)⟩

private theorem shift_near {s z : ℂ} {x d : ℝ} (hx : 0 ≤ x)
    (hd : ‖z - s‖ + x < d) : ‖z + (x : ℂ) - s‖ < d := by
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by rwa [Complex.norm_of_nonneg hx])

private theorem growth {a b : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b) {m : ℕ} (hm : 2 ≤ m) :
    4 * a ^ m ≤ b ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_add, ← mul_assoc]
  exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ ha.le (by linarith) _)
    (by positivity) (sq_nonneg _)

private theorem power_loss {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ) :
    (b ^ m - a ^ m) * b ≤ (m : ℝ) * (b - a) * b ^ m := by
  have hb := ha.trans_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    calc
      _ = (b ^ m - a ^ m) * b * b + a ^ m * ((b - a) * b) := by ring
      _ ≤ (m : ℝ) * (b - a) * b ^ m * b + b ^ m * ((b - a) * b) :=
        add_le_add (mul_le_mul_of_nonneg_right ih hb.le)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab m)
            (mul_nonneg (sub_nonneg.mpr hab) hb.le))
      _ = _ := by ring

private theorem sign_geometry {m : ℕ} {x h D X Y : ℝ} (hx : 0 ≤ x)
    (hp : 0 < h) (hd : 0 < D)
    (hX : 9 * D * (x + (2 * h) ^ 2) ^ m ≤ X ∧ X ≤ 11 * D * (x + (2 * h) ^ 2) ^ m)
    (hY : 9 * D * (x + (3 * h) ^ 2) ^ m ≤ Y ∧ Y ≤ 11 * D * (x + (3 * h) ^ 2) ^ m) :
    (3 * X - Y ≤ 0 → 2 ≤ m ∧ x + 9 * h ^ 2 < 10 * m * h ^ 2) ∧
    (2 ≤ m → x ≤ h ^ 2 → 3 * X - Y < 0) := by
  let a := x + (2 * h) ^ 2
  let b := x + (3 * h) ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := by unfold a b; nlinarith
  have hb := ha.trans_le hab
  change 9 * D * a ^ m ≤ X ∧ X ≤ 11 * D * a ^ m at hX
  change 9 * D * b ^ m ≤ Y ∧ Y ≤ 11 * D * b ^ m at hY
  constructor
  · intro hn
    have hlo : 27 * a ^ m ≤ 11 * b ^ m := by
      apply le_of_mul_le_mul_left _ hd
      linarith only [hX.1, hY.2, hn]
    have hbig : 2 ≤ m := by
      by_contra hlt
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with h | h
      · rw [h, pow_zero, pow_zero] at hlo
        norm_num at hlo
      · rw [h, pow_one, pow_one] at hlo
        unfold a b at hlo
        nlinarith
    refine ⟨hbig, ?_⟩
    have hhalf : b ^ m - a ^ m > b ^ m / 2 := by linarith [pow_pos ha m]
    have hf := (mul_lt_mul_of_pos_right hhalf hb).trans_le (power_loss ha hab m)
    have hk : b < 2 * m * (b - a) := by
      apply lt_of_mul_lt_mul_right _ (pow_pos hb m).le
      linarith only [hf]
    unfold a b at hk
    linarith only [hk]
  · intro hm hnear
    have hg := growth ha (show 2 * a ≤ b by unfold a b; nlinarith) hm
    linarith only [hX.2, hY.1, mul_le_mul_of_nonneg_left hg hd.le,
      mul_pos hd (pow_pos ha m)]

/-- A failure is confined to distance O(h) of a multiple zero. Conversely
every center within h of that zero has strictly negative contrast. -/
private theorem local_sign {s : ℂ} (hs : s.re = 1 / 2) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ ball s d, z.re = 1 / 2 →
      (contrast z h ≤ 0 → 2 ≤ zeroMult s ∧
        ‖z - s‖ ^ 2 + 9 * h ^ 2 < 10 * zeroMult s * h ^ 2) ∧
      (2 ≤ zeroMult s → ‖z - s‖ ≤ h → contrast z h < 0) := by
  obtain ⟨D,d,hD,hd,hf⟩ := factor hs
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 / 12 by norm_num)), mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < d / 6 by positivity))] with h hp hh hl z hz he
  change 0 < h at hp
  change h < d / 6 at hl
  rw [mem_ball, dist_eq_norm] at hz
  rw [contrast_eq he hp hh]
  have bound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 3 * h) := hf
    (z + (x : ℂ)) (shift_near hx (by linarith))
  have hX := bound (2 * h) (by positivity) (by linarith)
  have hY := bound (3 * h) (by positivity) le_rfl
  rw [pythagoras (he.trans hs.symm)] at hX hY
  have hg := sign_geometry (sq_nonneg _) hp hD hX hY
  exact ⟨hg.1, fun hm hnear => hg.2 hm (pow_le_pow_left₀ (norm_nonneg _) hnear 2)⟩

def segment (R : ℝ) : Set ℂ := TwoPrimeMesh.box R (1 / 2)

private theorem on_line {R : ℝ} {z : ℂ} (hz : z ∈ segment R) : z.re = 1 / 2 :=
  le_antisymm hz.2.2 hz.2.1

/-- Uniform outer bound, independent of RH or simplicity. -/
theorem locate (R : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z ∈ segment R, contrast z h ≤ 0 →
      ∃ s ∈ segment R, IsNontrivialZero s ∧ 2 ≤ zeroMult s ∧
        ‖z - s‖ ^ 2 + 9 * h ^ 2 < 10 * zeroMult s * h ^ 2 := by
  let p := fun K : Set ℂ => ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ z ∈ K, z ∈ segment R → contrast z h ≤ 0 →
      ∃ s ∈ segment R, IsNontrivialZero s ∧ 2 ≤ zeroMult s ∧
        ‖z - s‖ ^ 2 + 9 * h ^ 2 < 10 * zeroMult s * h ^ 2
  suffices hh : p (segment R) by
    filter_upwards [hh] with h hq z hz
    exact hq z hz hz
  refine (compact_box R (1 / 2)).induction_on (p := p) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ z hz => (Set.notMem_empty z hz).elim
  · intro a b hab hb
    exact hb.mono fun h hh z hz => hh z (hab hz)
  · intro a b ha hb
    filter_upwards [ha, hb] with h hA hB z hz
    exact hz.elim (hA z) (hB z)
  · intro s hs
    have he := on_line hs
    obtain ⟨d,hd,hq⟩ := local_sign he
    refine ⟨ball s d, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hd), ?_⟩
    filter_upwards [hq] with h hh z hz hzm hn
    obtain ⟨hm,hr⟩ := (hh z hz (on_line hzm)).1 hn
    refine ⟨s, hs, ⟨?_, by linarith, by linarith⟩, hm, hr⟩
    by_contra hne
    have hs1 : s ≠ 1 := by intro e; norm_num [e] at he
    have ha := (AllConductorPrimorial.L_order (1 : DirichletCharacter ℂ 1) hs1).1
    rw [DirichletCharacter.LFunction_modOne_eq] at ha
    have hm0 : zeroMult s = 0 := by
      rw [zeroMult, ha.analyticOrderAt_eq_zero.mpr hne]
      rfl
    omega

/-- Uniform inner bound at each exception, with no separation input. -/
theorem detect {s : ℂ} (hs : s.re = 1 / 2) (hm : 2 ≤ zeroMult s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z : ℂ, z.re = 1 / 2 → ‖z - s‖ ≤ h → contrast z h < 0 := by
  obtain ⟨d,hd,hq⟩ := local_sign hs
  filter_upwards [hq, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with h hh hl z hz hn
  have hb : z ∈ ball s d := by rw [mem_ball, dist_eq_norm]; exact hn.trans_lt hl
  exact (hh z hb hz).2 hm hn

/-- One fixed sign, with no adjustable lower threshold. -/
def Signed (R : ℝ) : Prop :=
  ∃ᶠ h : ℝ in 𝓝[>] 0, ∃ S : Finset ℂ, Net (segment R) h S ∧
    ∀ z ∈ S, 0 < contrast z h

/-- One net along a subsequence is enough for Note 1003 at every A.
Conversely the sign holds for all centers once the mesh is fine enough. -/
theorem signed_iff (R : ℝ) : Signed R ↔ Escapes 1 (segment R) := by
  rw [segment, escapes_iff (by norm_num) 1]
  constructor
  · intro hh s hs _
    have he := on_line hs
    refine ⟨he, ?_⟩
    by_contra hn
    have hm : 2 ≤ zeroMult s := by omega
    obtain ⟨h, ⟨S,hS,hgood⟩, hbad⟩ := (hh.and_eventually (detect he hm)).exists
    obtain ⟨z,hz,hnear⟩ := hS.2 s hs
    exact (hgood z hz).asymm (hbad z (on_line (hS.1 z hz)) hnear.le)
  · intro hg
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, locate R] with h hp hl
    obtain ⟨S, hS⟩ := exists_net (compact_box R (1 / 2)) (show 0 < h from hp)
    refine ⟨S,hS,?_⟩
    intro z hz
    by_contra! hn
    obtain ⟨s,hs,ht,hm,_⟩ := hl z (hS.1 z hz) hn
    have hm' := (hg s hs ht).2
    omega

theorem signed_iff_note1003 : (∀ R : ℝ, Signed R) ↔ LineTest :=
  forall_congr' signed_iff

theorem signed_iff_simple (rh : RiemannHypothesis) :
    (∀ R : ℝ, Signed R) ↔ Silent.SimpleZeros := by
  rw [signed_iff_note1003]
  constructor
  · intro h s hs
    have he := RH_implies_on_line rh hs
    exact le_antisymm (good_of_escapes (h ‖s‖) hs ⟨le_rfl, he.ge, he.le⟩).2
      (zetaSeam.one_le_mult s hs)
  · intro hs T
    exact strip_of_rh_simple rh hs T _ le_rfl (by norm_num)

theorem signed_iff_silent_grh (grh : Goldbach.GRH) :
    (∀ R : ℝ, Signed R) ↔ OneSign.Probes silent := by
  have rh : RiemannHypothesis := by
    apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
    intro s hz h0 h1
    apply grh 1 (1 : DirichletCharacter ℂ 1) s h0 h1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  rw [signed_iff_simple rh, OneSign.silent_probe_iff]
  exact ⟨fun hs => ⟨rh,hs⟩, And.right⟩

theorem signed_iff_readout (erh : FieldLines) (cut : ℝ → ℝ) :
    (∀ R : ℝ, Signed R) ↔ ∃ᶠ T : ℝ in atTop, ∃ U : ℝ, cut T < U ∧
      0 < edge U 0 ∧ readout T (ratio23 U) < (Ncount 0 T : ℝ) + 2 :=
  (signed_iff_silent_grh (AllConductorPrimorial.of_openAI_erh erh)).trans
    (silent_iff_readout cut)

run_cmd do
  for decl in [``RiemannResearch.Analysis.TwoPrimeContour.cauchy,
      ``RiemannResearch.Analysis.TwoPrimeContour.locate,
      ``RiemannResearch.Analysis.TwoPrimeContour.detect,
      ``RiemannResearch.Analysis.TwoPrimeContour.signed_iff,
      ``RiemannResearch.Analysis.TwoPrimeContour.signed_iff_simple,
      ``RiemannResearch.Analysis.TwoPrimeContour.signed_iff_silent_grh,
      ``RiemannResearch.Analysis.TwoPrimeContour.signed_iff_readout] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

end RiemannResearch.Analysis.TwoPrimeContour

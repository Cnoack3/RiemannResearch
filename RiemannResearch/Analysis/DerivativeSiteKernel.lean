import RiemannResearch.Analysis.DerivativeSiteScore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A decreasing comparison for the derivative site packet

For the classical inequality on (0,π/2), see J. Math. Inequal. 7,
https://files.ele-math.com/articles/jmi-07-52.pdf, p. 1.
The Cusa-Huygens inequality controls both the derivative of the comparison
kernel and the packet itself. We prove the global form needed here.
The resulting bound is finite and keeps the gate and all multiplicities.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand
namespace DerivativeSite
open ActualZeroOrdinate

private def defect (x : ℝ) := 2*x + x*Real.cos x - 3*Real.sin x

private theorem defect_deriv (x : ℝ) :
    HasDerivAt defect (2 - 2*Real.cos x - x*Real.sin x) x := by
  have hi := hasDerivAt_id' x
  have hd := ((hi.const_mul 2).add (hi.mul (Real.hasDerivAt_cos x))).sub
    ((Real.hasDerivAt_sin x).const_mul 3)
  unfold defect
  convert hd using 1 <;> first | rfl | ring

private theorem sin_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ Real.pi) :
    x * Real.cos x ≤ Real.sin x := by
  let g := fun t : ℝ => Real.sin t - t * Real.cos t
  have hd (t : ℝ) : HasDerivAt g (t * Real.sin t) t := by
    have he := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
    change HasDerivAt (fun u => Real.sin u - u * Real.cos u) _ _
    convert he using 1 <;> first | rfl | ring
  have hm : MonotoneOn g (Set.Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    exact mul_nonneg hy.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le)
  have hz : g 0 = 0 := by simp [g]
  have h := hm (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx,hu⟩ hx
  rw [hz] at h
  exact sub_nonneg.mp h

private theorem defect_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ defect x := by
  by_cases h : x ≤ 3
  · have hm : MonotoneOn defect (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (defect_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (defect_deriv y).differentiableAt.differentiableWithinAt)
      intro y hy
      rw [interior_Icc] at hy
      obtain ⟨hl,hu⟩ := hy
      have hp : 0 < y / 2 := by linarith
      have hs := sin_lower hp.le (show y/2 ≤ Real.pi by linarith [Real.pi_gt_three])
      have hn := Real.sin_nonneg_of_nonneg_of_le_pi hp.le (by linarith [Real.pi_gt_three])
      rw [(defect_deriv y).deriv]
      have eq : y = 2*(y/2) := by ring
      rw [eq, Real.cos_two_mul, Real.sin_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq (y/2), mul_le_mul_of_nonneg_left hs hn]
    have hz : defect 0 = 0 := by simp [defect]
    simpa only [hz] using hm (by norm_num : (0:ℝ) ∈ Set.Icc 0 3) ⟨hx,h⟩ hx
  · unfold defect
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hx, Real.sin_le_one x]

/-- The cosine transform of the symmetric quadratic taper, at positive argument. -/
def taper (x : ℝ) := if x ≤ 0 then 1 else 6 * (x - Real.sin x) / x^3

private theorem taper_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt taper (-6 * defect x / x^4) x := by
  have hi := hasDerivAt_id' x
  have hd := (((hi.sub (Real.hasDerivAt_sin x)).const_mul 6).div
    (hi.pow 3) (by positivity : x^3 ≠ 0))
  have he : taper =ᶠ[nhds x] (fun t : ℝ => 6 * (t - Real.sin t) / t^3) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact if_neg (not_le.mpr hy)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1 <;> try rfl
  simp only [defect, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

theorem taper_anti : AntitoneOn taper (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun y hy => (taper_deriv hy).continuousAt.continuousWithinAt)
    (fun y hy =>
      (taper_deriv (x := y) (by simpa only [interior_Ioi, Set.mem_Ioi] using hy)).differentiableAt
        |>.differentiableWithinAt)
  intro y hy
  have hp : 0 < y := by simpa only [interior_Ioi, Set.mem_Ioi] using hy
  rw [(taper_deriv hp).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (defect_nonneg hp.le)) (by positivity)

theorem packet_le_taper {x : ℝ} (hx : 0 < x) :
    |packet x| ≤ taper (rate*x) := by
  have h : 0 < rate*x := by unfold rate; positivity
  rw [taper, if_neg (not_le.mpr h), le_div_iff₀ (by positivity : 0 < (rate*x)^3),
    mul_comm, ← abs_of_pos (pow_pos h 3), ← abs_mul, packet_closed]
  apply abs_le.mpr
  have hl := mul_le_mul_of_nonneg_left (Real.cos_le_one (rate*x)) h.le
  have hr := Real.sin_le (show 0 ≤ rate*x from h.le)
  have hd := defect_nonneg h.le
  unfold defect at hd
  constructor <;> linarith

theorem envelope_le_taper (a : ℝ) : envelope a ≤ taper (rate*a)^2 := by
  rcases le_or_gt a 0 with ha | ha
  · have hr : rate*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold rate; positivity) ha
    rw [taper, if_pos hr, one_pow]
    exact envelope_le_one _
  have hr : 0 < rate := by unfold rate; positivity
  have : Nonempty {y : ℝ // a ≤ |y|} := ⟨⟨a,le_abs_self _⟩⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  have hp := ha.trans_le y.property
  have ht := (packet_le_taper hp).trans
    (taper_anti (mul_pos hr ha) (mul_pos hr hp) (mul_le_mul_of_nonneg_left y.property hr.le))
  have he : packet |y.val| = packet y.val := by
    rcases le_total 0 y.val with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, packet_neg]
  rw [he] at ht
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2

def taperTotal (T : ℝ) := realSum (height T) (fun ρ =>
  taper (rate * ratio T ρ)^2 * gate (eta T) (witness T ρ.im)^2)

theorem total_le_taper (T : ℝ) : total T ≤ taperTotal T := by
  apply realSum_mono
  intro ρ _
  exact mul_le_mul_of_nonneg_right (envelope_le_taper _) (sq_nonneg _)

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.total_le_taper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total_le_taper

/-- Unequally weighted Taylor comparison at a common midpoint.
Use x and y for the deviations of the two squared derivative ratios,
l for the slope of the packet response, and C for a remainder bound.
The difference of the weights only multiplies the antisymmetric deviation.
No differentiability or error estimate for zeta is assumed here. -/
theorem paired_response {u v p q m l x y A B C : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |x + y| ≤ A) (hb : |x - y| ≤ B)
    (hp : |p - m - l * x| ≤ C) (hq : |q - m - l * y| ≤ C) :
    |u * p + v * q - (u + v) * m| ≤
      (u + v) * C + |l| / 2 * ((u + v) * A + |u - v| * B) := by
  have hsum : |(u + v) * (x + y) + (u - v) * (x - y)| ≤
      (u + v) * A + |u - v| * B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hu hv)]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (add_nonneg hu hv))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  have hr : |u * (p - m - l * x) + v * (q - m - l * y)| ≤ (u + v) * C := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
  rw [show u * p + v * q - (u + v) * m =
    (u * (p - m - l * x) + v * (q - m - l * y)) +
      l / 2 * ((u + v) * (x + y) + (u - v) * (x - y)) by ring]
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.paired_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paired_response

/-- The value at a nonzero critical argument of the packet.
Source: Mixed Research Program, ZS-01 paper-226. For the trigonometric
form of the spherical Bessel functions see DLMF 10.49.3.
The location of critical points is a separate analytic question. -/
theorem packet_stationary_sq {x : ℝ} (hz : rate * x ≠ 0)
    (hg : ((rate*x)^2 - 3) * Real.sin (rate*x) +
      3 * (rate*x) * Real.cos (rate*x) = 0) :
    ((rate*x)^4 + 3*(rate*x)^2 + 9) * packet x ^ 2 = 9 := by
  let z := rate*x
  let s := Real.sin z
  let t := Real.cos z
  let u := s - z*t
  let g := (z^2 - 3)*s + 3*z*t
  have hs : s^2 + t^2 = 1 := Real.sin_sq_add_cos_sq z
  have hg0 : g = 0 := hg
  have he : (z^4 + 3*z^2 + 9)*u^2 = z^6 := by
    calc
      _ = z^6*(s^2 + t^2) - (4*z^2 + 6)*u*g - (1+z^2)*g^2 := by
        dsimp only [u, g]
        ring
      _ = _ := by rw [hs, hg0]; ring
  have hp : z^3 * packet x = 3*u := packet_closed x
  refine mul_left_cancel₀ (pow_ne_zero 6 hz) ?_
  change z^6 * ((z^4 + 3*z^2 + 9)*packet x ^ 2) = z^6 * 9
  calc
    _ = (z^4 + 3*z^2 + 9)*(z^3*packet x)^2 := by ring
    _ = 9*((z^4 + 3*z^2 + 9)*u^2) := by rw [hp]; ring
    _ = _ := by rw [he]; ring

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.packet_stationary_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packet_stationary_sq

/-- Necessary count cap given the explicit cost per close occurrence.
Source: Mixed Research Program, ZS-01 paper-251. The two analytic
inequalities are inputs. This proves only the rational comparison. -/
theorem close_count_cap {N : ℕ} {S η : ℝ}
    (hc : (N : ℝ) * (178/693 : ℝ)^2 ≤ S)
    (hs : S ≤ 2 + 829/500 * η) (hη : η ≤ 1/100) :
    N ≤ 30 := by
  by_contra h
  have hn : (31 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 31 ≤ N from Nat.succ_le_of_lt (show 30 < N from lt_of_not_ge h))
  linarith only [hc, hs, hη, hn]

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.close_count_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms close_count_cap

/-- Finite isolation bound from the curvature estimate and a bound
after deleting the nearest neighbor. Source: MRP ZS-01 paper-279.
The two analytic estimates are explicit hypotheses. -/
theorem isolated_floor {b D K M f R : ℝ}
    (hb : 0 ≤ b) (hD : 0 < D) (hM : 0 ≤ M) (hf : 0 ≤ f)
    (hdisc : b * K ≤ 2 * D + b^2 * M / 3)
    (hdel : b ≤ D * R) :
    b * (K + f) / (2 * D) ≤ 1 + (f + b * M / 3) * R / 2 := by
  have hp : 0 ≤ f + b * M / 3 := by positivity
  rw [div_le_iff₀ (by positivity : 0 < 2 * D)]
  calc
    b * (K + f) = b * K + b * f := by ring
    _ ≤ 2 * D + b^2 * M / 3 + b * f := add_le_add hdisc le_rfl
    _ = 2 * D + (f + b * M / 3) * b := by ring
    _ ≤ 2 * D + (f + b * M / 3) * (D * R) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdel hp)
    _ = (1 + (f + b * M / 3) * R / 2) * (2 * D) := by ring

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.isolated_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isolated_floor

/-- v = s₀ - λ and d = ρ - λ for a noncentral factor. -/
theorem geometric_gap (n : ℕ) {A v : ℂ} (hv : v ≠ 0) (hd : v - A ≠ 0) :
    1 / (v - A) - (∑ j ∈ Finset.range n, (A / v)^j / v) =
      (A / v)^n / (v - A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ]
    field_simp
    <;> ring

/-- With a contractive quotient the error has no inverse gap factor. -/
theorem geometric_gap_error (n : ℕ) {A v : ℂ} (hv : v ≠ 0)
    (hd : v - A ≠ 0) (hx : ‖A / v‖ ≤ 1) :
    ‖1 / (v - A) - (A / v)^n / (v - A)‖ ≤ (n : ℝ) / ‖v‖ := by
  rw [← geometric_gap n hv hd, sub_sub_cancel]
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖(A / v)^j / v‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) / ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
    _ = _ := by simp [div_eq_mul_inv]

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.geometric_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_gap

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.geometric_gap_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometric_gap_error

/-- Finite cubic comparison for the derivative score (ZS-01, paper-351).
The packet moment bound and the signed discrepancy bound are hypotheses. -/
theorem cubic_budget {T A J E : ℝ} (ha : 1 ≤ A) (he : 0 ≤ eta T)
    (ht : mass T ≤ (829/125 : ℝ) * eta T * A^4)
    (hid : small T A = 9/2 * J + E)
    (hj : J ≤ 4421/10000) (hx : E ≤ 1/100) :
    total T ≤ 2 + 829/500 * eta T := by
  have ht' : mass T / (8*A^4) ≤ 829/1000 * eta T := by
    have hA : 0 < A := by linarith
    rw [div_le_iff₀ (show 0 < 8*A^4 by positivity)]
    linarith only [ht]
  linarith only [sum_tail T ha, ht', he, hid, hj, hx]

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.cubic_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubic_budget

/-- Absorb the weighted second moment into packet mass and total weight
whenever the fourth-power envelope is bounded (ZS-01, paper-415). -/
theorem packet_moment_absorb {ι : Type*} (s : Finset ι)
    (w F x : ι → ℝ) (R C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ F i)
    (hc : ∀ i ∈ s, F i * x i ^ 4 ≤ C) :
    2 * R * (∑ i ∈ s, w i * F i * x i ^ 2) ≤
      R ^ 2 * (∑ i ∈ s, w i * F i) + C * (∑ i ∈ s, w i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h0 := mul_nonneg (mul_nonneg (hw i hi) (hf i hi))
    (sq_nonneg (R - x i ^ 2))
  have h1 := mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)
  linarith only [h0, h1]

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.packet_moment_absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms packet_moment_absorb

/-- Transfer a squared discriminant estimate through a perturbed denominator. -/
theorem discriminant_rescale {a e q d : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hl : 1/2 ≤ q) (hu : q ≤ 2)
    (hq : a * |q - 1| ≤ e)
    (hd : |q^2 * d^2 - a^2| ≤ e * (1 + a)) :
    |d^2 - a^2| ≤ 16 * e * (1 + a) := by
  have hq1 : 0 ≤ q + 1 := by linarith
  have hq2 : (1:ℝ)/4 ≤ q^2 := by nlinarith [sq_nonneg (q - 1/2)]
  have hb : |a * (q - 1) * (q + 1) * a| ≤ e * 3 * a := by
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hq1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hq (by linarith : q + 1 ≤ 3) hq1 he) ha
  have h : q^2 * |d^2 - a^2| ≤ e * (1 + a) + e * 3 * a := by
    rw [← abs_of_nonneg (sq_nonneg q), ← abs_mul,
      show q^2 * (d^2 - a^2) =
        (q^2 * d^2 - a^2) - a * (q - 1) * (q + 1) * a by ring]
    refine le_trans ?_ (add_le_add hd hb)
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (q^2 * d^2 - a^2) 0 (a * (q - 1) * (q + 1) * a)
  linarith only [h, mul_le_mul_of_nonneg_right hq2 (abs_nonneg (d^2 - a^2)), he]

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.discriminant_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discriminant_rescale

/-- Exact arithmetic slack for the Taylor degree at a local count bound m. -/
theorem jet_degree_margin (m : ℕ) :
    let n := (51 + 48 * m) / 30
    let r := (51 + 48 * m) % 30
    60 * (n + 1) = 100 + 95 * m + (4 + m) + 2 * (29 - r) ∧
      100 + 95 * m + (4 + m) ≤ 60 * (n + 1) := by
  dsimp only
  have h := Nat.mod_add_div (51 + 48 * m) 30
  have hr := Nat.mod_lt (51 + 48 * m) (by decide : 0 < 30)
  omega

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.jet_degree_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jet_degree_margin

/-- Separate a fourth-power packet bound into a curvature term and a
clipped first moment for the contribution from the derivative floor. -/
theorem floor_fourth_clip {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : z ≤ x + y) :
    min 1 (z ^ 4) ≤ 16 * x ^ 4 + 16 * min 1 y := by
  have hp := pow_nonneg hx 4
  have hq : 0 ≤ min 1 y := le_min zero_le_one hy
  rcases le_total y x with h | h
  · have hb : z ^ 4 ≤ 16 * x ^ 4 := by
      calc
        _ ≤ (2 * x) ^ 4 := pow_le_pow_left₀ hz (by linarith) 4
        _ = _ := by ring
    exact (min_le_right (1 : ℝ) (z ^ 4)).trans (by linarith)
  · rcases le_total 1 y with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left (1 : ℝ) (z ^ 4)).trans (by linarith)
    · have hb : z ^ 4 ≤ 16 * y ^ 4 := by
        calc
          _ ≤ (2 * y) ^ 4 := pow_le_pow_left₀ hz (by linarith) 4
          _ = _ := by ring
      have hpow : y ^ 4 ≤ y := by
        calc
          _ = y ^ 3 * y := by ring
          _ ≤ 1 ^ 3 * y :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h1 3) hy
          _ = _ := by ring
      rw [min_eq_right h1]
      exact (min_le_right (1 : ℝ) (z ^ 4)).trans (by linarith)

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.floor_fourth_clip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_fourth_clip

/-- Relative error after clipping both inverse ratios from below at one. -/
theorem clipped_inverse_square {a b δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 0 ≤ δ) (h : |a - b| ≤ δ * b) :
    |1 / a ^ 2 - 1 / b ^ 2| ≤ 2 * δ := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have hadd : b + a ≤ 2 * a * b := by
    nlinarith [mul_le_mul_of_nonneg_right ha pb.le,
      mul_le_mul_of_nonneg_left hb pa.le]
  have eq : 1 / a ^ 2 - 1 / b ^ 2 = (b - a) * (b + a) / (a ^ 2 * b ^ 2) := by
    field_simp
    <;> ring
  rw [eq, abs_div, abs_mul, abs_sub_comm b a,
    abs_of_pos (show 0 < b + a by positivity),
    abs_of_pos (show 0 < a ^ 2 * b ^ 2 by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < a ^ 2 * b ^ 2)).2
  calc
    _ ≤ δ * b * (2 * a * b) :=
      mul_le_mul h hadd (by positivity) (by positivity)
    _ = (2 * δ * b ^ 2) * a := by ring
    _ ≤ (2 * δ * b ^ 2) * a ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith : a ≤ a ^ 2) (by positivity)
    _ = _ := by ring

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.clipped_inverse_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_inverse_square

/-- Recover the constant, linear and quadratic terms from five shifted values.
The scaled identities include the degenerate step zero. -/
theorem five_shift_rows (A B C D E s : ℝ) :
    let q := fun x : ℝ => A + B * x + C * x ^ 2 + D * x ^ 3 + E * x ^ 4
    (5 * q s - 10 * q (2 * s) + 10 * q (3 * s) - 5 * q (4 * s) + q (5 * s) = A) ∧
    (-77 * q s + 214 * q (2 * s) - 234 * q (3 * s) + 122 * q (4 * s) - 25 * q (5 * s) = 12 * s * B) ∧
    (71 * q s - 236 * q (2 * s) + 294 * q (3 * s) - 164 * q (4 * s) + 35 * q (5 * s) = 24 * s ^ 2 * C) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.five_shift_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms five_shift_rows

end DerivativeSite
end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand

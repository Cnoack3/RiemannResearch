import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Finite prime-power Parseval tests of zeta multiplicity

The only analytic input to the tests is the *linear* explicit formula
`Explicit`. Its paper derivation integrates von Mangoldt's formula
(Strömbergsson, Analytic Number Theory, §13, pp. 200ff).
The Gram and sampling arguments use finite prime-power coefficient vectors.
The prime inequalities at arbitrarily small steps remain open.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimePowerTrace
open SelbergSharp

/-- Integral of log(1-v²) from 0 to r, with the continuous endpoint. -/
def arch (r : ℝ) : ℝ :=
  (r-1) * Real.log (1-r) + (r+1) * Real.log (1+r) - 2*r

/-- A finite prime-power formula at every real shift. -/
def B (t : ℝ) : ℝ :=
  if t = 0 then baseline else
    let x := Real.exp |t|
    let P := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / x)
    Real.sqrt x * (1 + Real.eulerMascheroniConstant + P - |t|)
      - Real.log (2 * Real.pi) / Real.sqrt x - Real.sqrt x / 2 * arch (1 / x)

@[simp] theorem B_zero : B 0 = baseline := by simp [B]

/-- The phase offset encodes both the real and the imaginary parts.
Each zero enters with its first power of multiplicity only. -/
def Explicit : Prop := ∀ t a : ℝ,
  HasSum (fun z : ZeroPoint => mass z * Real.cos (z.val.im * t + a))
    (B t * Real.cos a)

theorem product (he : Explicit) : ProductIdentity := by
  simpa [ProductIdentity] using he 0 0

def smooth (h t : ℝ) : ℝ :=
  B t / 4 + (2 * B t - B (t+h) - B (t-h)) / h^2

def factor (h g : ℝ) : ℝ :=
  1/4 + (g * Real.sinc (g*h/2))^2

theorem factor_eq {h : ℝ} (hh : h ≠ 0) (g : ℝ) :
    factor h g = 1/4 + (2 - 2 * Real.cos (g*h)) / h^2 := by
  by_cases hg : g = 0
  · simp [hg, factor]
  have hn : g*h/2 ≠ 0 := div_ne_zero (mul_ne_zero hg hh) (by norm_num)
  have hc : Real.cos (g*h) = 1 - 2 * Real.sin (g*h/2)^2 := by
    have he := Real.cos_two_mul (g*h/2)
    rw [show 2*(g*h/2) = g*h by ring] at he
    nlinarith [Real.sin_sq_add_cos_sq (g*h/2)]
  unfold factor
  rw [Real.sinc, if_neg hn, hc]
  field_simp
  ring

theorem smoothed (he : Explicit) {h : ℝ} (hh : h ≠ 0) (t a : ℝ) :
    HasSum (fun z : ZeroPoint => mass z * factor h z.val.im *
      Real.cos (z.val.im * t + a)) (smooth h t * Real.cos a) := by
  have hp := ((he t a).mul_left (1/4)).add
    (((((he t a).mul_left 2).sub (he (t+h) a)).sub (he (t-h) a)).mul_left (1/h^2))
  convert hp using 1
  · rfl
  · funext z
    try dsimp only
    rw [factor_eq hh, show z.val.im * (t+h) + a =
      z.val.im * t + a + z.val.im*h by ring,
      show z.val.im * (t-h) + a = z.val.im * t + a - z.val.im*h by ring,
      Real.cos_add (z.val.im*t+a), Real.cos_sub (z.val.im*t+a)]
    ring
  · unfold smooth
    ring

/-- A finite probability distribution on prime-power coordinates. -/
structure Row where
  sites : Finset ℕ
  w : ℕ → ℝ
  pure : ∀ i ∈ sites, IsPrimePow i
  nonneg : ∀ i ∈ sites, 0 ≤ w i
  total : ∑ i ∈ sites, w i = 1

def gram (r : Row) (K : ℝ → ℝ) : ℝ :=
  ∑ i ∈ r.sites, ∑ j ∈ r.sites,
    r.w i * r.w j * K (Real.log i - Real.log j)

/-- Squared inner product of two frequency vectors on a prime-power row. -/
def overlap (r : Row) (d : ℝ) : ℝ :=
  gram r (fun t => Real.cos (d*t))

theorem parseval (r : Row) (d : ℝ) :
    overlap r d =
      (∑ i ∈ r.sites, r.w i * Real.cos (d*Real.log i))^2 +
      (∑ i ∈ r.sites, r.w i * Real.sin (d*Real.log i))^2 := by
  unfold overlap gram
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [mul_sub, Real.cos_sub]
  ring

theorem overlap_nonneg (r : Row) (d : ℝ) : 0 ≤ overlap r d := by
  rw [parseval]
  positivity

@[simp] theorem overlap_zero (r : Row) : overlap r 0 = 1 := by
  simp [parseval, r.total]

theorem overlap_le (r : Row) (d : ℝ) : overlap r d ≤ 1 := by
  rw [← overlap_zero r]
  unfold overlap gram
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (r.nonneg i hi) (r.nonneg j hj))
  dsimp only
  rw [zero_mul, Real.cos_zero]
  exact Real.cos_le_one _

private theorem sum_rows {ι α : Type*} (S : Finset α)
    (f : α → ι → ℝ) (g : α → ℝ) (hf : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun z => ∑ i ∈ S, f i z) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem gram_sum {ι : Type*} (r : Row) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ t, HasSum (fun z => f z t) (g t)) :
    HasSum (fun z => gram r (f z)) (gram r g) := by
  unfold gram
  apply sum_rows
  intro i
  apply sum_rows
  intro j
  exact (hf _).mul_left _

theorem gram_scale (r : Row) (k : ℝ) (f : ℝ → ℝ) :
    gram r (fun t => k * f t) = k * gram r f := by
  unfold gram
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Arithmetic peak at a real probe u. -/
def peak (r : Row) (h u : ℝ) : ℝ :=
  gram r (fun t => smooth h t * Real.cos (u*t))

/-- Arithmetic mixed trace with no zero parameters. -/
def mixed (r : Row) (h : ℝ) : ℝ := gram r (fun t => B t * smooth h t)

theorem peak_sum (he : Explicit) (r : Row) {h : ℝ} (hh : h ≠ 0) (u : ℝ) :
    HasSum (fun z : ZeroPoint => mass z * factor h z.val.im * overlap r (z.val.im-u))
      (peak r h u) := by
  have hs : ∀ t : ℝ, HasSum (fun z : ZeroPoint =>
      mass z * factor h z.val.im * Real.cos ((z.val.im-u)*t))
      (smooth h t * Real.cos (u*t)) := by
    intro t
    simpa only [Real.cos_neg, sub_mul, ← sub_eq_add_neg] using smoothed he hh t (-(u*t))
  simpa only [gram_scale, overlap, peak] using
    gram_sum r (fun z t => mass z * factor h z.val.im * Real.cos ((z.val.im-u)*t))
      (fun t => smooth h t * Real.cos (u*t)) hs

theorem mixed_sum (he : Explicit) (r : Row) (h : ℝ) :
    HasSum (fun z : ZeroPoint => mass z * peak r h z.val.im) (mixed r h) := by
  have hs : ∀ t : ℝ, HasSum (fun z : ZeroPoint =>
      mass z * (smooth h t * Real.cos (z.val.im*t))) (B t * smooth h t) := by
    intro t
    simpa only [add_zero, Real.cos_zero, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm]
      using (he t 0).mul_right (smooth h t)
  simpa only [gram_scale, peak, mixed] using
    gram_sum r (fun z t => mass z * (smooth h t * Real.cos (z.val.im*t)))
      (fun t => B t * smooth h t) hs

private theorem lower_sum {ι : Type*} {f : ι → ℝ} {L : ℝ} (hs : HasSum f L)
    (hn : ∀ i, 0 ≤ f i) (S : Finset ι) : ∑ i ∈ S, f i ≤ L := by
  classical
  apply ge_of_tendsto (show Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 L) from hs)
  filter_upwards [eventually_ge_atTop S] with s h
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hn i)

theorem mass_nonneg (z : ZeroPoint) : 0 ≤ mass z := by
  unfold mass
  positivity

theorem weight_nonneg (z : ZeroPoint) (h : ℝ) : 0 ≤ mass z * factor h z.val.im := by
  apply mul_nonneg (mass_nonneg z)
  unfold factor
  positivity

/-- The diagonal alone is a lower bound at every finite width. -/
theorem peak_diagonal (he : Explicit) (r : Row) {h : ℝ} (hh : h ≠ 0) (z : ZeroPoint) :
    mass z * factor h z.val.im ≤ peak r h z.val.im := by
  classical
  simpa only [Finset.sum_singleton, sub_self, overlap_zero, mul_one] using
    lower_sum (peak_sum he r hh z.val.im)
      (fun y => mul_nonneg (weight_nonneg y h) (overlap_nonneg _ _)) {z}

theorem mixed_diagonal (he : Explicit) (r : Row) {h : ℝ} (hh : h ≠ 0)
    (S : Finset ZeroPoint) :
    ∑ z ∈ S, mass z * (mass z * factor h z.val.im) ≤ mixed r h := by
  apply le_trans _ (lower_sum (mixed_sum he r h) (fun z =>
    mul_nonneg (mass_nonneg z) ((weight_nonneg z h).trans (peak_diagonal he r hh z))) S)
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (peak_diagonal he r hh z) (mass_nonneg z)

theorem weight_at_zero (z : ZeroPoint) :
    mass z * factor 0 z.val.im = (mult z : ℝ) := by
  simp only [mass, factor, mul_zero, zero_div, Real.sinc_zero, mul_one]
  exact div_mul_cancel₀ _ (by positivity)

theorem diagonal_at_zero (z : ZeroPoint) :
    mass z * (mass z * factor 0 z.val.im) = energy z := by
  rw [weight_at_zero]
  unfold energy mass
  ring

theorem factor_continuous (g : ℝ) : Continuous (fun h => factor h g) := by
  unfold factor
  fun_prop

/-- No uniform spectral limit is needed. Choose a fresh row for each scale. -/
def TraceCap : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ (h : ℝ) (r : Row), 0 < h ∧ h < δ ∧ mixed r h ≤ baseline

/-- Alternative test with a fixed margin. -/
def PeakCap : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ (h : ℝ) (r : Row), 0 < h ∧ h < δ ∧ ∀ u : ℝ, peak r h u ≤ 3/2

private theorem at_zero {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < x ∧ x < δ ∧ f x ≤ b) : f 0 ≤ b := by
  by_contra! hbad
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (lt_mem_nhds hbad))
  obtain ⟨x,hx,hlt,hb⟩ := h δ hδ
  exact (not_lt_of_ge hb) (hball (by simpa [Real.dist_eq, abs_of_pos hx] using hlt :
    dist x 0 < δ))

theorem finite_energy_le (he : Explicit) (hc : TraceCap) (S : Finset ZeroPoint) :
    ∑ z ∈ S, energy z ≤ baseline := by
  simp_rw [← diagonal_at_zero]
  apply at_zero (f := fun h => ∑ z ∈ S, mass z * (mass z * factor h z.val.im))
  · exact continuous_finsetSum _ fun z _ =>
      continuous_const.mul (continuous_const.mul (factor_continuous _))
  intro δ hd
  obtain ⟨h,r,hp,hl,hr⟩ := hc δ hd
  exact ⟨h,hp,hl,(mixed_diagonal he r hp.ne' S).trans hr⟩

/-- Neither summability of squared multiplicities nor Cramér's theorem
is a premise. The total mass uses the formula at shift zero. -/
theorem simple_of_trace (rh : RiemannHypothesis) (he : Explicit) (hc : TraceCap) :
    Simple := by
  classical
  intro s hz
  let z : ZeroPoint := ⟨s,hz⟩
  have hbound : energy z - mass z ≤ 0 := by
    have ht : Tendsto (fun S : Finset ZeroPoint => ∑ w ∈ S, mass w)
        atTop (𝓝 baseline) := product he
    suffices hub : energy z - mass z + baseline ≤ baseline by linarith
    apply le_of_tendsto (ht.const_add (energy z - mass z))
    filter_upwards [eventually_ge_atTop ({z} : Finset ZeroPoint)] with S hs
    have hi : energy z - mass z ≤ ∑ w ∈ S, (energy w - mass w) :=
      Finset.single_le_sum (fun w _ => excess_nonneg rh w) (hs (Finset.mem_singleton_self z))
    rw [Finset.sum_sub_distrib] at hi
    change energy z - mass z + (∑ w ∈ S, mass w) ≤ baseline
    linarith [finite_energy_le he hc S]
  apply (mult_one_iff rh z).mp
  have hp := mult_pos rh z
  by_contra hn
  have hm : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  rw [excess_exact] at hbound
  exact (not_lt_of_ge hbound) (div_pos (mul_pos (by linarith) (by linarith)) (by positivity))

theorem simple_of_peak (rh : RiemannHypothesis) (he : Explicit) (hc : PeakCap) :
    Simple := by
  intro s hz
  let z : ZeroPoint := ⟨s,hz⟩
  have hm : (mult z : ℝ) ≤ 3/2 := by
    rw [← weight_at_zero]
    apply at_zero (f := fun h => mass z * factor h z.val.im)
      (continuous_const.mul (factor_continuous _))
    intro δ hd
    obtain ⟨h,r,hp,hl,hr⟩ := hc δ hd
    exact ⟨h,hp,hl,(peak_diagonal he r hp.ne' z).trans (hr _)⟩
  apply (mult_one_iff rh z).mp
  have hp := mult_pos rh z
  by_contra hn
  have h2 : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  linarith

/-- A HasSum conclusion certifies summability as well as the value. -/
theorem vanishing (rh : RiemannHypothesis) (he : Explicit) (hc : TraceCap ∨ PeakCap) :
    HasSum (fun z : ZeroPoint =>
      (mult z : ℝ) * ((mult z : ℝ) - 1) / (1 / 4 + z.val.im ^ 2)) 0 := by
  have hs := hc.elim (simple_of_trace rh he) (simple_of_peak rh he)
  have hm : ∀ z : ZeroPoint, mult z = 1 := fun z =>
    (mult_one_iff rh z).mpr (hs _ z.property)
  simp [hm]

/-- Universal arithmetic upper bound. It becomes too large at small h. -/
theorem peak_upper (he : Explicit) (r : Row) {h : ℝ} (hh : h ≠ 0) (u : ℝ) :
    peak r h u ≤ (1/4 + 4/h^2) * baseline := by
  have hb : HasSum (fun z => (1/4 + 4/h^2) * mass z)
      ((1/4 + 4/h^2) * baseline) := (show HasSum mass baseline from product he).mul_left _
  apply le_of_tendsto_of_tendsto (peak_sum he r hh u) hb
  apply Eventually.of_forall
  intro S
  apply Finset.sum_le_sum
  intro z _
  have hf : factor h z.val.im ≤ 1/4 + 4/h^2 := by
    rw [factor_eq hh]
    have hx := div_le_div_of_nonneg_right (show 2 - 2 * Real.cos (z.val.im*h) ≤ 4 by
      linarith [Real.neg_one_le_cos (z.val.im*h)]) (sq_nonneg h)
    linarith
  calc
    _ ≤ mass z * factor h z.val.im :=
      mul_le_of_le_one_right (weight_nonneg z h) (overlap_le _ _)
    _ ≤ mass z * (1/4 + 4/h^2) := mul_le_mul_of_nonneg_left hf (mass_nonneg z)
    _ = _ := mul_comm _ _

theorem coarse_trace (he : Explicit) (r : Row) {h : ℝ} (hh : 1/2 ≤ h)
    (hC : baseline ≤ 1/20) : mixed r h ≤ baseline := by
  have h0 : 0 < h := by linarith
  have hfactor : 1/4 + 4/h^2 ≤ 65/4 := by
    have hd : 4/h^2 ≤ 16 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hup (u : ℝ) : peak r h u ≤ 1 := by
    apply (peak_upper he r h0.ne' u).trans
    exact (mul_le_mul_of_nonneg_left hC (by positivity)).trans (by linarith)
  apply le_of_tendsto_of_tendsto (mixed_sum he r h) (show HasSum mass baseline from product he)
  exact Eventually.of_forall fun _ =>
    Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (mass_nonneg z) (hup _)

/-- Listing the occurrences of one ordinate separately gives precisely
the grouped Hadamard weight, with no bound on the multiplicity. -/
theorem copy_mass (z : ZeroPoint) :
    (∑ _ : Fin (mult z), (1 : ℝ) / (1/4 + z.val.im ^ 2)) = mass z := by
  simp [mass, div_eq_mul_inv]

/-- Ordered pairs of occurrences give the squared weight in Parseval. -/
theorem copy_energy (z : ZeroPoint) :
    (∑ _ : Fin (mult z), ∑ _ : Fin (mult z),
      (1 : ℝ) / (1/4 + z.val.im ^ 2)) = energy z := by
  simp [energy, div_eq_mul_inv, sq, mul_assoc]

theorem copy_excess (z : ZeroPoint) :
    (∑ i : Fin (mult z), ∑ _j ∈ Finset.univ.erase i,
      (1 : ℝ) / (1/4 + z.val.im ^ 2)) =
       (mult z : ℝ) * ((mult z : ℝ) - 1) / (1/4 + z.val.im ^ 2) := by
  rw [← excess_exact, ← copy_energy, ← copy_mass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact eq_sub_of_add_eq (Finset.sum_erase_add _
    (fun _ : Fin (mult z) => (1 : ℝ) / (1/4 + z.val.im ^ 2)) (Finset.mem_univ i))

/-- A bounded interval has a constant change in its numerator above the
last replaced point. Equal-size replacement preserves its limiting frequency.
See Ford and Zaharescu, arXiv:math/0405459, §1 for the zeta application. -/
theorem frequency_replace {N A : ℝ → ℝ} {L : ℝ} (c : ℝ)
    (hn : Tendsto N atTop atTop)
    (ha : Tendsto (fun t => A t / N t) atTop (𝓝 L)) :
    Tendsto (fun t => (A t + c) / N t) atTop (𝓝 L) := by
  have hc : Tendsto (fun t => c / N t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  simpa only [add_div, add_zero] using ha.add hc

def atom (x : ℝ) : ℝ := 1 / (1/4 + x^2)

/-- Coalescing three simple ordinates can preserve their total Hadamard
mass while creating positive ordered-pair excess. This is a statement
about weighted configurations, with no change to the zeta function. -/
theorem triple_collision {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ g : ℝ, 0 < g ∧ 3 * atom g = atom a + atom b + atom c ∧
      3 * (3 - 1) * atom g = 2 * (atom a + atom b + atom c) ∧
      0 < 3 * (3 - 1) * atom g := by
  have bound (x : ℝ) (hx : 0 < x) : atom x < 4 := by
    unfold atom
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos hx]
  let w := atom a + atom b + atom c
  have hw : 0 < w := by
    unfold w atom
    positivity
  have hu : w < 12 := by
    unfold w
    linarith [bound a ha, bound b hb, bound c hc]
  have hr : 0 < 3 / w - 1/4 := sub_pos.mpr ((lt_div_iff₀ hw).mpr (by linarith))
  let g := Real.sqrt (3 / w - 1/4)
  have hg : 3 * atom g = w := by
    unfold atom g
    rw [Real.sq_sqrt hr.le, show (1 : ℝ)/4 + (3 / w - 1/4) = 3 / w by ring]
    field_simp
  refine ⟨g, Real.sqrt_pos.2 hr, hg, ?_, ?_⟩
  · change 3 * (3 - 1) * atom g = 2 * w
    linarith
  · linarith

end RiemannResearch.Analysis.PrimePowerTrace
end

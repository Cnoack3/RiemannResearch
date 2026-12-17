import RiemannResearch.Analysis.DyadicPrimeSpline
import RiemannResearch.Analysis.DyadicLogMoments
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Basic
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-! # Positive profile and transfer between signed prime comparisons

Source: RH and the dyadic two-point law, pp. 1–4 and 11–12.
The analytic input on subsequential residuals and the arithmetic comparison
are separated from the limit arguments.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.DyadicGUE2Profile
open DyadicAnchoredSinePairs DyadicLogMoments DyadicPrimeSpline

def sample (w : ℝ → ℝ) (r T : ℝ) := anchoredTest T (fun d => w (d/r)) / r

def model (w : ℝ → ℝ) (r : ℝ) := ∫ v in (0:ℝ)..2, w v * sineDensity (r*v)

def error (w : ℝ → ℝ) (r T : ℝ) := sample w r T - model w r

/-- Anchor one occurrence. The profile on positive gaps is half of
the even test when it vanishes on the nonpositive half-line. -/
theorem sample_even (w : ℝ → ℝ) (hw : ∀ v, v ≤ 0 → w v = 0)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    sample w r T = anchoredTest T (fun d => w (|d| / r)) / (2 * r) := by
  have e (d : ℝ) : w (|d| / r) = w (d/r) + w (-d/r) := by
    rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hd, hw (-d/r) (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le),
        add_zero]
    · rw [abs_of_nonpos hd, hw (d/r) (div_nonpos_of_nonpos_of_nonneg hd hr.le), zero_add]
  let S := block T
  let f := fun d => w (MontgomeryPositiveGap.unfoldingScale T * d / r)
  have h : pairSum S S (fun d => w (|MontgomeryPositiveGap.unfoldingScale T * d| / r)) =
      2 * pairSum S S f := by
    have g (d : ℝ) : w (|MontgomeryPositiveGap.unfoldingScale T * d| / r) = f (-d) + f d := by
      rw [e, add_comm]
      simp [f]
    calc
      _ = pairSum S S (fun d => f (-d)) + pairSum S S f := by
        simp only [g, pairSum, mul_add, Finset.sum_add_distrib]
      _ = _ := by rw [pairSum_neg, two_mul]
  unfold sample anchoredTest
  dsimp only
  dsimp [S, f] at h
  rw [h, abs_zero, zero_div, hw 0 le_rfl]
  ring


theorem gue_error (w : ℝ → ℝ) (cw : Continuous w)
    (lo : ∀ v, v ≤ 0 → w v = 0) (hi : ∀ v, 2 ≤ v → w v = 0)
    {r : ℝ} (hr : 0 < r) (hg : DyadicGUE2) :
    Tendsto (error w r) atTop (𝓝 0) := by
  have h := hg (fun u => w (u / r)) (2*r)
    (cw.comp (continuous_id.div_const r)) (by positivity)
    (fun u hu => hi _ ((le_div_iff₀ hr).mpr hu))
  have eq : (∫ u in (0:ℝ)..2*r, w (u/r) * sineDensity u) = r * model w r := by
    have he := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := 2*r)
      (fun v => w v * sineDensity (r*v)) hr.ne'
    simp only [mul_div_cancel₀ _ hr.ne', zero_div, mul_div_cancel_right₀ _ hr.ne',
      smul_eq_mul] at he
    exact he
  have ht : Tendsto (sample w r) atTop (𝓝 (model w r)) := by
    simp_rw [funext (sample_even w lo hr)]
    rw [eq] at h
    convert h.div_const (2*r) using 2
    field_simp
  unfold error
  simpa only [sub_self] using ht.sub_const (model w r)

/-- A form of limsup ≤ b which also rules out spurious real limsups
of unbounded functions. -/
def Upper (f : ℝ → ℝ) (b : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, f t ≤ b + ε

theorem upper_of_zero {f : ℝ → ℝ} {b : ℝ} (h : Tendsto f atTop (𝓝 0)) (hb : 0 ≤ b) :
    Upper f b := fun _ hε => (h.eventually_le_const (add_pos_of_nonneg_of_pos hb hε))

theorem upper_limsup {f : ℝ → ℝ} {b : ℝ}
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (hl : IsBoundedUnder (· ≥ ·) atTop f) :
    Upper f b ↔ limsup f atTop ≤ b := by
  rw [limsup_le_iff hl.isCoboundedUnder_le hf]
  constructor
  · intro h c hc
    filter_upwards [h ((c-b)/2) (by linarith)] with t ht
    linarith
  · intro h ε hε
    filter_upwards [h (b+ε) (by linarith)] with t ht
    exact ht.le

theorem upper_transport {f g : ℝ → ℝ} {b : ℝ} (h : Upper f b)
    (e : Tendsto (fun t => g t - f t) atTop (𝓝 0)) : Upper g b := by
  intro ε hε
  filter_upwards [h (ε/2) (by linarith), e.eventually_le_const
    (show 0 < ε/2 by linarith)] with t h₁ h₂
  linarith


/-- Finite measures on the inverse-frequency interval. The two moment
sequences acquire the same strictly positive multiplier under dilation.
The underlying transform factorization is a hypothesis. -/
theorem inverse_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ k : ℕ, MemLp id k μ) (hν : ∀ k : ℕ, MemLp id k ν)
    (hs : ∀ᵐ x : ℝ ∂μ, |x| ≤ 1)
    (hm : ∀ k : ℕ, ∃ a : ℝ, 0 < a ∧
      a * (∫ x : ℝ, x^k ∂μ) = a * (∫ x : ℝ, x^k ∂ν)) : μ = ν := by
  have h (k : ℕ) : (∫ x : ℝ, x^k ∂μ) = ∫ x : ℝ, x^k ∂ν := by
    obtain ⟨a,ha,eq⟩ := hm k
    exact mul_left_cancel₀ ha.ne' eq
  apply determinate_of_rate hμ hν h (c := 1) zero_lt_one
  apply (integrable_const (μ := μ) (1:ℝ)).congr
  filter_upwards [hs] with x hx
  have h₁ : 1 < offset := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  simp [rate, if_neg (not_le.mpr (hx.trans_lt h₁))]

/-- The constants are uniform in all sufficiently large fixed r. -/
def Critical (E : ℝ → ℝ → ℝ) : Prop :=
  ∃ c C R : ℝ, 0 < c ∧ 0 < C ∧ ∀ r, R ≤ r →
    Upper (E r) (C * Real.exp (-(c * rate r)))

theorem critical_of_limit {E : ℝ → ℝ → ℝ}
    (h : ∀ r : ℝ, 0 < r → Tendsto (E r) atTop (𝓝 0)) : Critical E := by
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, fun r hr => ?_⟩
  exact upper_of_zero (h r (zero_lt_one.trans_le hr)) (by positivity)

/-- Every sequence of heights has a common subsequence with a smoothed
signed residual. The split includes the possible zero atom in the core.
The last fields specify Mellin factorization and identification of the original test. -/
structure Witness (E : ℝ → ℝ → ℝ) (T : ℕ → ℝ)
    (f : ℝ → ℝ) (b : ℝ) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  pos : Measure ℝ
  neg : Measure ℝ
  fp : IsFiniteMeasure pos
  fn : IsFiniteMeasure neg
  mp : ∀ k : ℕ, MemLp id k pos
  mn : ∀ k : ℕ, MemLp id k neg
  gap : charFun pos =ᶠ[𝓝 0] charFun neg
  h : ℝ → ℝ
  measurable : Measurable h
  limit : ∀ r : ℝ, 0 < r → Tendsto (fun n => E r (T (φ n))) atTop (𝓝 (h r))
  density : ∀ R : ℝ, 0 < R →
    pos.restrict {x | R ≤ |x|} =
      (volume.restrict {x | R ≤ |x|}).withDensity
        (fun x : ℝ => ENNReal.ofReal (h |x|))
  /-- The spectra are weighted by ξ⁻² and pushed to 1/ξ on the positive half-line. -/
  plus : Measure ℝ
  minus : Measure ℝ
  plusFinite : IsFiniteMeasure plus
  minusFinite : IsFiniteMeasure minus
  plusMom : ∀ k : ℕ, MemLp id k plus
  minusMom : ∀ k : ℕ, MemLp id k minus
  support : ∀ᵐ x : ℝ ∂plus, |x| ≤ 1
  mellin : pos = neg → ∀ k : ℕ, ∃ a : ℝ, 0 < a ∧
    a * (∫ x : ℝ, x^k ∂plus) = a * (∫ x : ℝ, x^k ∂minus)
  recover : plus = minus →
    Tendsto (fun n => anchoredTest (T (φ n)) (fun d => f |d|)) atTop
      (𝓝 (2 * ∫ u in (0:ℝ)..b, f u * sineDensity u))

def Residuals (E : ℝ → ℝ → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (b : ℝ), Continuous f → 0 < b → (∀ u, b ≤ u → f u = 0) →
    ∀ T : ℕ → ℝ, Tendsto T atTop atTop → Nonempty (Witness E T f b)


theorem gue_of_critical {E : ℝ → ℝ → ℝ} (res : Residuals E)
    (h : Critical E) : DyadicGUE2 := by
  obtain ⟨c,C,R,hc,hC,hR⟩ := h
  intro f b hf hb hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose T hT hbad using fun n : ℕ => hn (n:ℝ)
  have ht : Tendsto T atTop atTop := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  obtain ⟨w⟩ := res f b hf hb hs T ht
  let : IsFiniteMeasure w.pos := w.fp
  let : IsFiniteMeasure w.neg := w.fn
  have he (r : ℝ) (hr : max R 1 ≤ r) : w.h r ≤ C * Real.exp (-(c * rate r)) := by
    have hp := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
    apply le_of_forall_pos_le_add
    intro δ hδ
    exact le_of_tendsto (w.limit r hp) ((ht.comp w.mono.tendsto_atTop).eventually
      (hR r ((le_max_left _ _).trans hr) δ hδ))
  have hi : w.pos = w.neg := by
    apply gap_unique w.mp w.mn w.gap (R := max R 1) hc hC.le
    rw [w.density _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
    apply le_trans _ (Measure.restrict_le_self (μ := volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (C * Real.exp (-(c * rate |x|))))) (s := {x | max R 1 ≤ |x|}))
    rw [restrict_withDensity (show MeasurableSet {x : ℝ | max R 1 ≤ |x|} from
       measurableSet_le measurable_const continuous_abs.measurable)]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (show MeasurableSet {x : ℝ | max R 1 ≤ |x|} from
       measurableSet_le measurable_const continuous_abs.measurable)] with x hx
    exact ENNReal.ofReal_le_ofReal (he |x| hx)
  let : IsFiniteMeasure w.plus := w.plusFinite
  let : IsFiniteMeasure w.minus := w.minusFinite
  have inv := inverse_unique w.plusMom w.minusMom w.support (w.mellin hi)
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp (w.recover inv) ε hε).exists
  exact (not_lt_of_ge (hbad (w.φ n))) hn'

theorem critical_iff_gue (w : ℝ → ℝ) (cw : Continuous w)
    (lo : ∀ v, v ≤ 0 → w v = 0) (hi : ∀ v, 2 ≤ v → w v = 0)
    (res : Residuals (error w)) : Critical (error w) ↔ DyadicGUE2 :=
  ⟨gue_of_critical res, fun h => critical_of_limit (fun _ hr => gue_error w cw lo hi hr h)⟩


/-- Signed scale relation including the full remainder. The constant
I(q) is already included in every D n. -/
def defect (D : ℕ → ℝ → ℝ) (n : ℕ) (T : ℝ) :=
  D n (2*T) - coeff n * D n T - (1 - coeff n) * D (n + 1) T

def Recurs (D : ℕ → ℝ → ℝ) : Prop := ∀ n, Tendsto (defect D n) atTop (𝓝 0)

theorem exact_step (D : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    D (n + 1) t = (D n (2 * t) - coeff n * D n t - defect D n t) / (1 - coeff n) := by
  apply (eq_div_iff (denom_pos n).ne').mpr
  unfold defect
  ring

theorem recur_zero {D : ℕ → ℝ → ℝ} (e : Recurs D)
    (h : Tendsto (D 0) atTop (𝓝 0)) (n : ℕ) : Tendsto (D n) atTop (𝓝 0) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have t : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have h₁ := (((ih.comp t).sub (ih.const_mul (coeff n))).sub (e n)).div_const (1 - coeff n)
    simp only [mul_zero, sub_self, zero_div] at h₁
    rw [funext (exact_step D n)]
    exact h₁


def amp (n : ℕ) := ((12:ℝ) - 32 * coeff n) / 11

theorem amp_step (n : ℕ) :
    (1 + coeff n) * amp n ≤ (1 - coeff n) * amp (n + 1) := by
  unfold amp
  rw [coeff_succ]
  nlinarith [sq_nonneg (coeff n)]

/-- Uniform factor 12/11, independent of the number of steps. -/
theorem recur_abs {D : ℕ → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (e : Recurs D)
    (h : Upper (fun t => |D 0 t|) b) (n : ℕ) :
    Upper (fun t => |D n t|) (amp n * b) := by
  induction n with
  | zero => simpa [show amp 0 = 1 by norm_num [amp, coeff]] using h
  | succ n ih =>
    intro ε hε
    have hδ : 0 < ε/4 := by linarith
    have t : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have ha := coeff_pos n
    have hd := denom_pos n
    have h₁ := mul_le_mul_of_nonneg_right (amp_step n) hb
    have h₂ := mul_le_mul_of_nonneg_right (coeff_le n) hε.le
    have he := (e n).abs
    rw [abs_zero] at he
    filter_upwards [ih _ hδ, t.eventually (ih _ hδ), he.eventually_le_const hδ]
      with x hx hy hz
    rw [exact_step D n x, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hu := abs_sub (D n (2*x) - coeff n * D n x) (defect D n x)
    have hv := abs_sub (D n (2*x)) (coeff n * D n x)
    rw [abs_mul, abs_of_pos ha] at hv
    linarith only [hu,hv,hy,hz,mul_le_mul_of_nonneg_left hx ha.le,h₁,h₂,hε]


/-- The signed comparison comes back down with no inflation of b. -/
theorem descend {D : ℕ → ℝ → ℝ} {b : ℝ} (e : Recurs D)
    (n : ℕ) (bd : ∃ K : ℝ, ∀ᶠ t in atTop, |D n t| ≤ K)
    (hn : Upper (D (n + 1)) b) : Upper (D n) b := by
  obtain ⟨K,hK⟩ := bd
  have hu : IsBoundedUnder (· ≤ ·) atTop (D n) :=
    ⟨K, hK.mono fun t ht => (le_abs_self _).trans ht⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (D n) :=
    ⟨-K, hK.mono fun t ht => (abs_le.mp ht).1⟩
  rw [upper_limsup hu hl]
  let L := limsup (D n) atTop
  by_contra! h
  change b < L at h
  let δ := (1-coeff n)*(L-b)/3
  have hδ : 0 < δ := div_pos (mul_pos (denom_pos n) (sub_pos.mpr h)) (by norm_num)
  have h₁ := eventually_lt_of_limsup_lt (show limsup (D n) atTop < L + δ
    from lt_add_of_pos_right L hδ) hu
  have hd := denom_pos n
  have ha := coeff_pos n
  have h₂ : ∀ᶠ t in atTop, D n (2 * t) ≤ L - δ := by
    filter_upwards [hn δ hδ, h₁, (e n).eventually_le_const hδ] with t ht hs he
    unfold defect at he
    have heq : 3*δ = (1-coeff n)*(L-b) := by unfold δ; ring
    linarith only [heq, he, mul_le_mul_of_nonneg_left ht hd.le,
      mul_le_mul_of_nonneg_left hs.le ha.le]
  have tt : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h₃ : ∀ᶠ t in atTop, D n t ≤ L-δ := by
    filter_upwards [tt.eventually h₂] with t ht
    simpa only [show 2 * (t/2) = t by ring] using ht
  have h₄ : L ≤ L - δ := limsup_le_of_le hl.isCoboundedUnder_le h₃
  linarith

theorem descend_all {D : ℕ → ℝ → ℝ} {b : ℝ} (e : Recurs D)
    (bd : ∃ K : ℝ, ∀ᶠ t in atTop, |D 0 t| ≤ K)
    (n : ℕ) (hn : Upper (D n) b) : Upper (D 0) b := by
  obtain ⟨K,hK⟩ := bd
  have hab : Upper (fun t => |D 0 t|) |K| := by
    intro ε hε
    filter_upwards [hK] with t ht
    linarith [le_abs_self K]
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    apply descend e n _ hn
    exact ⟨_, recur_abs (abs_nonneg _) e hab n 1 zero_lt_one⟩


/-- Ordered prime sum of (25), with both cutoffs retained. N is a common
finite upper index for the two labels. -/
def primeSum (N n : ℕ) (q : ℝ → ℝ) (T : ℝ) : ℝ :=
  let Y := T * (Real.log T)^2 / Real.log (Real.log T)
  let P := (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ Y < (p:ℝ))
  2 / (Real.log T)^2 *
    ∑ p ∈ P, ∑ p' ∈ P, if p ≠ p' ∧ T * |Real.log ((p:ℝ) / p')| ≤ 8 then
      (Real.log p * Real.log p' / Real.sqrt ((p:ℝ)*p')) *
        q (Real.log p / Real.log T) * weight n (T * Real.log ((p:ℝ)/p')) else 0

def correction (q : ℝ → ℝ) := ∫ α : ℝ, max (|α|-1) 0 * q α

def band (r : ℝ) := Real.log (Real.log r)

def steps (r : ℝ) := ⌈(band r - 5) / 2⌉₊

theorem enough_moments (r : ℝ) : band r ≤ 2 * (steps r : ℝ) + 5 := by
  have h : (band r - 5) / 2 ≤ (steps r : ℝ) := Nat.le_ceil _
  linarith

def primeResponse (q : ℝ → ℝ → ℝ) (r T : ℝ) : ℝ :=
  primeSum ⌈Real.exp (8/T + band r * Real.log T)⌉₊ (steps r) (q r) T + correction (q r)



/-- The actual Fourier test from page 8. The cutoff χ is supplied by the caller. -/
def fourierTest (w χ : ℝ → ℝ) (r α : ℝ) : ℝ :=
  χ (α / band r) * ∫ v : ℝ, w v * Real.cos (2 * Real.pi * r * α * v)

theorem test_vanish {w χ : ℝ → ℝ} (hc : ∀ a, 1 ≤ |a| → χ a = 0)
    {r α : ℝ} (hb : 0 < band r) (ha : band r ≤ |α|) : fourierTest w χ r α = 0 := by
  have hh : 1 ≤ |α / band r| := by
    rw [abs_div, abs_of_pos hb, one_le_div hb]
    exact ha
  rw [fourierTest, hc _ hh, zero_mul]

/-- No nonzero close pair lies beyond the common finite upper cutoff in (25). -/
theorem cutoff_valid {q : ℝ → ℝ} {r T p p' : ℝ}
    (ht : 1 < T) (hp : 0 < p) (hp' : 0 < p')
    (hs : ∀ a, band r ≤ |a| → q a = 0)
    (h : q (Real.log p / Real.log T) ≠ 0)
    (hnear : T * |Real.log (p/p')| ≤ 8) :
    max p p' ≤ Real.exp (8/T + band r * Real.log T) := by
  have t := zero_lt_one.trans ht
  have k := lt_of_not_ge (mt (hs _) h)
  have a := (div_lt_iff₀ (Real.log_pos ht)).mp ((le_abs_self _).trans_lt k)
  have b : |Real.log (p/p')| ≤ 8 / T := by
    rw [le_div_iff₀ t, mul_comm]
    exact hnear
  rw [Real.log_div hp.ne' hp'.ne'] at b
  rw [max_le_iff, ← Real.log_le_iff_le_exp hp, ← Real.log_le_iff_le_exp hp']
  constructor
  · linarith [show 0 < 8/T by positivity]
  · linarith [(abs_le.mp b).1]

/-- Add a one-sided critical-rate truncation error. -/
theorem critical_add {E G : ℝ → ℝ → ℝ} (h : Critical E)
    (e : Critical (fun r t => G r t - E r t)) : Critical G := by
  obtain ⟨a,A,R,ha,hA,h⟩ := h
  obtain ⟨c,C,S,hc,hC,e⟩ := e
  refine ⟨min a c,A+C,max R S,lt_min ha hc,add_pos hA hC,?_⟩
  intro r hr ε hε
  obtain ⟨hR,hS⟩ := max_le_iff.mp hr
  have hp := rate_nonneg r
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left a c) hp))) hA.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right a c) hp))) hC.le
  filter_upwards [h r hR (ε/2) (by linarith), e r hS (ε/2) (by linarith)] with t ht he
  linarith

/-- Conditional passage from (24) to the actual factorial law. E is
the smoothed-height error. The cutoff error, boundedness, scale identity,
removal of continuous terms and subsequential representation are inputs. -/
theorem gue_of_prime {E q : ℝ → ℝ → ℝ} {D : ℝ → ℕ → ℝ → ℝ}
    (res : Residuals E)
    (tail : Critical (fun r t => E r t - D r 0 t))
    (sc : ∀ᶠ r in atTop, Recurs (D r))
    (bd : ∀ᶠ r in atTop, ∃ K : ℝ, ∀ᶠ t in atTop, |D r 0 t| ≤ K)
    (cl : ∀ᶠ r in atTop,
      Tendsto (fun t => D r (steps r) t - primeResponse q r t) atTop (𝓝 0))
    (arith : Critical (primeResponse q)) : DyadicGUE2 := by
  apply gue_of_critical res
  refine critical_add (E := fun r t => D r 0 t) ?_ tail
  obtain ⟨c,C,R,hc,hC,h⟩ := arith
  obtain ⟨S, hs⟩ := eventually_atTop.1 (sc.and (bd.and cl))
  refine ⟨c,C,max R S,hc,hC,?_⟩
  intro r hr
  obtain ⟨hR,hS⟩ := max_le_iff.mp hr
  obtain ⟨s,d,a⟩ := hs r hS
  exact descend_all s d (steps r) (upper_transport (h r hR) a)

theorem critical_prime_of_gue {q : ℝ → ℝ → ℝ} {D : ℝ → ℕ → ℝ → ℝ}
    (sc : ∀ᶠ r in atTop, Recurs (D r))
    (cl : ∀ᶠ r in atTop,
      Tendsto (fun t => D r (steps r) t - primeResponse q r t) atTop (𝓝 0))
    (base : DyadicGUE2 → ∀ᶠ r in atTop, Tendsto (D r 0) atTop (𝓝 0))
    (hg : DyadicGUE2) : Critical (primeResponse q) := by
  obtain ⟨S, hs⟩ := eventually_atTop.1 (sc.and (cl.and (base hg)))
  refine ⟨1,1,S,zero_lt_one,zero_lt_one,?_⟩
  intro r hr
  obtain ⟨s,a,b⟩ := hs r hr
  apply upper_of_zero _ (by positivity)
  have ht := (recur_zero s b (steps r)).sub a
  change Tendsto (fun t => primeResponse q r t) atTop (𝓝 0)
  simpa only [sub_self, sub_sub_cancel] using ht

end RiemannResearch.Analysis.DyadicGUE2Profile

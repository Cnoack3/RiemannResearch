import RiemannResearch.Analysis.TwoMarkGaussian
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-clock passage for two prime marks

The clock is ordered by prime powers, not by physical translations.
See TwoMarkGaussianLimit.md §§6–7. The Brownian scaling input uses
Dauvergne, Ortmann and Virág, https://arxiv.org/abs/1812.00309, Theorem 1.3.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal
namespace RiemannResearch.Analysis.TwoMarkPassage
open PrimePhasePassage

abbrev Paths := Bool → C(unitInterval, ℝ)

/-- One family in increasing prime-power order, after removing zero weights.
The coefficient is already divided by the square root of the total variance. -/
structure Layer where
  size : ℕ
  p : Fin size → ℕ
  k : Fin size → ℕ
  a : Fin size → ℝ
  prime : ∀ i, (p i).Prime
  power : ∀ i, 0 < k i
  ordered : StrictMono (fun i => p i ^ k i)
  nz : ∀ i, a i ≠ 0
  unit : ∑ i, a i ^ 2 / 2 = 1


section Arithmetic
open Zeta23 MontgomeryLocalMass
open scoped ENNReal

/-- Uniform actual occurrences on (T,2T], repeating an ordinate according
to its analytic multiplicity. -/
def bulkLaw (T : ℝ) (hN : 0 < Ncount T (2 * T)) : ProbabilityMeasure ℝ := by
  let μ : Measure ℝ := (Ncount T (2 * T) : ℝ≥0∞)⁻¹ •
    ∑ i : WindowCopies T (2 * T), Measure.dirac i.1.val.im
  refine ⟨μ, ?_⟩
  constructor
  simp only [μ, Measure.smul_apply, Measure.finsetSum_apply, MeasurableSet.univ,
    measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [card_windowCopies]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

def raw (W : ℝ → ℝ) (X : ℝ) (p k : ℕ) :=
  Real.log p / Real.sqrt ((p : ℝ)^k) * W ((p : ℝ)^k / X)

/-- A complete ordered enumeration of the nonzero mark weights. False
is the lower residue class for twins, true the upper. -/
structure Sample (W : ℝ → ℝ) where
  T : ℝ
  X : ℝ
  positive : 0 < X
  count : 0 < Ncount T (2 * T)
  family : Bool → Layer
  residue : ∀ b i, 3 < (family b).p i ∧ (family b).p i % 3 = if b then 1 else 2
  complete : ∀ (b : Bool) (p k : ℕ), p.Prime → 3 < p → p % 3 = (if b then 1 else 2) →
    0 < k → raw W X p k ≠ 0 → ∃ i, (family b).p i = p ∧ (family b).k i = k
  sigma : Bool → ℝ
  positive_sigma : ∀ b, 0 < sigma b
  weights : ∀ b i, (family b).a i =
    raw W X ((family b).p i) ((family b).k i) / sigma b

namespace Sample
variable {W : ℝ → ℝ} (s : Sample W)
def law := bulkLaw s.T s.count
theorem variance_identity (b : Bool) :
    ∑ i, (raw W s.X ((s.family b).p i) ((s.family b).k i)) ^ 2 / 2 =
      s.sigma b ^ 2 := by
  have h := (s.family b).unit
  calc
    _ = (∑ i, (s.family b).a i ^ 2 / 2) * s.sigma b ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [s.weights]
      have hp := s.positive_sigma b
      field_simp
    _ = _ := by rw [h, one_mul]
end Sample
end Arithmetic

namespace Layer
variable (s : Layer)

def width (i : Fin s.size) := s.a i ^ 2 / 2
def left (i : Fin s.size) := ∑ j ∈ Finset.univ.filter (· < i), s.width j
def part (i : Fin s.size) (t : ℝ) :=
  max 0 (min 1 ((t - s.left i) / s.width i))
def reward (γ : ℝ) (i : Fin s.size) :=
  s.a i * Real.cos (γ * s.k i * Real.log (s.p i))
def path (γ : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t => ∑ i, s.part i t.val * s.reward γ i, by unfold part; fun_prop⟩

theorem width_pos (i : Fin s.size) : 0 < s.width i :=
  div_pos (sq_pos_of_ne_zero (s.nz i)) zero_lt_two

theorem right_le (i : Fin s.size) : s.left i + s.width i ≤ 1 := by
  let u := Finset.univ.filter (· < i)
  have hi : i ∉ u := by simp [u]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert i u)) (f := s.width)
    (fun j _ _ => (s.width_pos j).le)
  rw [Finset.sum_insert hi, show (∑ j, s.width j) = 1 from s.unit] at h
  rw [add_comm]
  exact h

theorem start (γ : ℝ) : s.path γ 0 = 0 := by
  change (∑ i, s.part i 0 * s.reward γ i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : 0 ≤ s.left i := Finset.sum_nonneg fun j _ => (s.width_pos j).le
  have h' : (0 - s.left i) / s.width i ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (s.width_pos i).le
  rw [part, max_eq_left ((min_le_right _ _).trans h'), zero_mul]

theorem finish (γ : ℝ) : s.path γ 1 = ∑ i, s.reward γ i := by
  change (∑ i, s.part i 1 * s.reward γ i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : 1 ≤ (1 - s.left i) / s.width i := by
    rw [le_div_iff₀ (s.width_pos i)]
    linarith [s.right_le i]
  rw [part, min_eq_left h, max_eq_right zero_le_one, one_mul]

end Layer

/-- The ordinate is shared across both families and all powers. -/
def paths (s : Bool → Layer) (γ : ℝ) : Paths := fun b => (s b).path γ


open TwoMarkLimit

/-- Each quadrature uses exactly the same base-prime phase as its partner. -/
def quadratures (s : Bool → Layer) (γ : ℝ) : Coeff :=
  WithLp.toLp 2 (fun i : Bool × Bool =>
    if i.2 then -∑ j, (s i.1).a j *
      Real.sin (γ * (s i.1).k j * Real.log ((s i.1).p j))
    else ∑ j, (s i.1).reward γ j)

theorem clock_quadrature (s : Bool → Layer) (γ : ℝ) (b : Bool) :
    paths s γ b 1 = quadratures s γ (b,false) := by
  exact (s b).finish γ

theorem continuous_quadratures (s : Bool → Layer) : Continuous (quadratures s) := by
  unfold quadratures Layer.reward
  refine (PiLp.continuous_toLp 2 (fun _ : Bool × Bool => ℝ)).comp ?_
  apply continuous_pi
  rintro ⟨i,j⟩
  cases j <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

def coefficientLaw (s : Bool → Layer) (ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure Coeff :=
  ν.map (continuous_quadratures s).measurable.aemeasurable


section Translated
variable (I : Set ℝ)

/-- Actual translation of the prime-power phases. The two deterministic
continuous corrections encode the change from Haar normalization to the
specified mean and standard deviation at each point. -/
def translated (s : Bool → Layer) (H : ℝ) (scale shift : Bool → C(I, ℝ))
    (γ : ℝ) : Bool → C(I, ℝ) :=
  fun b => ⟨fun u => scale b u *
    (∑ i, (s b).reward (γ + 2 * Real.pi * u.val / H) i) + shift b u,
    by unfold Layer.reward; fun_prop⟩

theorem continuous_translated (s : Bool → Layer) (H : ℝ) (scale shift : Bool → C(I, ℝ)) :
    Continuous (translated I s H scale shift) := by
  apply continuous_pi
  intro b
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ℝ × I => scale b z.2 *
    (∑ i, (s b).reward (z.1 + 2 * Real.pi * z.2.val / H) i) + shift b z.2)
  unfold Layer.reward
  fun_prop

variable [CompactSpace I] [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)]
  [SecondCountableTopology C(I, ℝ)]

def markLaw (s : Bool → Layer) (ν : ProbabilityMeasure ℝ) (H : ℝ)
    (scale shift : Bool → C(I, ℝ)) : ProbabilityMeasure (Bool → C(I, ℝ)) :=
  ν.map (continuous_translated I s H scale shift).measurable.aemeasurable

/-- The compact joint law with a mean sup-norm error on the original
common ordinate. No independence on the ordinate space is needed. -/
theorem translated_limit {W : ℝ → ℝ} (sample : ℕ → Sample W)
    (H : ℕ → ℝ) (scale shift : ℕ → Bool → C(I, ℝ)) (c : ℝ)
    (h : ∀ t : Coeff, ∃ (B : Blocks) (η : ℕ → ℝ),
      Comparison (fun n => charFun (coefficientLaw (sample n).family ((sample n).law) : Measure Coeff) t) B.cf ∧
      Tendsto B.variance atTop (𝓝 (‖t‖ ^ 2)) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ i,
        ‖B.f n i - Complex.exp (-(B.v n i : ℂ) / 2)‖ ≤ η n * B.v n i)
    (D : ℕ → ℝ → ℝ) (hD : ∀ n, Integrable (D n) ((sample n).law))
    (hd : ∀ n γ, dist (translated I (sample n).family (H n) (scale n) (shift n) γ)
      (carrier I c (quadratures (sample n).family γ)) ≤ D n γ)
    (hz : Tendsto (fun n => ∫ γ, D n γ ∂((sample n).law)) atTop (𝓝 0)) :
    Tendsto (fun n => markLaw I (sample n).family ((sample n).law) (H n) (scale n) (shift n)) atTop
      (𝓝 (normal.map (continuous_carrier I c).measurable.aemeasurable)) := by
  apply spatial_limit I c (fun n => coefficientLaw (sample n).family ((sample n).law)) (joint_gaussian _ h)
    _ _ hz
  rintro f ⟨M,hM⟩ L hL
  filter_upwards with n
  let F := translated I (sample n).family (H n) (scale n) (shift n)
  let G := fun γ => carrier I c (quadratures (sample n).family γ)
  have hF : Continuous F := continuous_translated I _ _ _ _
  have hG : Continuous G := (continuous_carrier I c).comp (continuous_quadratures _)
  have int (A : ℝ → Bool → C(I, ℝ)) (ha : Continuous A) :
      Integrable (fun γ => f (A γ)) ((sample n).law) := by
    refine Integrable.of_bound (hL.continuous.comp ha).aestronglyMeasurable
      (M + ‖f 0‖) (Filter.Eventually.of_forall fun γ => ?_)
    have h₁ := hM (A γ) 0
    rw [dist_eq_norm] at h₁
    simpa only [sub_add_cancel] using (norm_add_le (f (A γ) - f 0) (f 0)).trans
      (add_le_add h₁ le_rfl)
  have ef : (∫ x, f x ∂(markLaw I (sample n).family ((sample n).law) (H n) (scale n) (shift n))) =
      ∫ γ, f (F γ) ∂((sample n).law) :=
    integral_map hF.measurable.aemeasurable hL.continuous.aestronglyMeasurable
  have eg : (∫ a, f (carrier I c a) ∂(coefficientLaw (sample n).family ((sample n).law))) =
      ∫ γ, f (G γ) ∂((sample n).law) :=
    integral_map (continuous_quadratures (sample n).family).measurable.aemeasurable
      (hL.continuous.comp (continuous_carrier I c)).aestronglyMeasurable
  rw [ef, eg, ← integral_sub (int F hF) (int G hG), ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((int F hF).sub (int G hG)).norm ((hD n).const_mul (L : ℝ)) ?_)
  intro γ
  change ‖f (F γ) - f (G γ)‖ ≤ (L : ℝ) * D n γ
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul (F γ) (G γ)).trans (mul_le_mul_of_nonneg_left (hd n γ) L.property)

end Translated

def time (q j : ℕ) (t : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((j : ℝ) + (t + 1) / 3) / q)

def row (q : ℕ) (S : Paths) (i : Fin (2 * q)) (t : ℝ) :=
  let f := S (decide (i.val % 2 = 1))
  Real.sqrt (3 * (q : ℝ)) * (f (time q (i.val / 2) t) - f (time q (i.val / 2) (-1)))

theorem continuous_row (q : ℕ) (S : Paths) (i : Fin (2 * q)) :
    Continuous (row q S i) := by
  unfold row time
  fun_prop

theorem row_bound (q : ℕ) (S R : Paths) (i : Fin (2 * q)) (t : ℝ) :
    |row q S i t - row q R i t| ≤ 2 * Real.sqrt (3 * (q : ℝ)) * dist S R := by
  have h (b : Bool) (x : unitInterval) : |S b x - R b x| ≤ dist S R := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist x).trans (dist_le_pi_dist S R b)
  let b := decide (i.val % 2 = 1)
  have h₁ := abs_le.mp (h b (time q (i.val / 2) t))
  have h₂ := abs_le.mp (h b (time q (i.val / 2) (-1)))
  unfold row
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    show 2 * Real.sqrt (3 * (q : ℝ)) * dist S R =
      Real.sqrt (3 * (q : ℝ)) * (2 * dist S R) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  dsimp [b] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def startX (q : ℕ) (x : ℝ) := 2*x*((2 * q : ℕ) : ℝ)^(-1/3:ℝ)
def endY (q : ℕ) (y : ℝ) := 1 + 2*y*((2 * q : ℕ) : ℝ)^(-1/3:ℝ)
def edge (q : ℕ) := ((2 * q : ℕ) : ℝ)^(1/6:ℝ)
def loss (q : ℕ) := edge q * (2 * (((2 * q : ℕ) : ℝ) * (2 * Real.sqrt (3 * (q : ℝ)))))

/-- Extend continuously to reversed endpoints by a zero-length partition. -/
def value (q : ℕ) (S : Paths) (x y : ℝ) :=
  edge q * (passage (row q S) (startX q x) (max (startX q x) (endY q y)) -
    2 * Real.sqrt (2 * q : ℕ) - 2 * (y-x) * edge q)

theorem value_bound {q : ℕ} (hq : 0 < q) (S R : Paths) (x y : ℝ) :
    |value q S x y - value q R x y| ≤ loss q * dist S R := by
  have hp := passage_stability (show 0 < 2 * q by omega) (row q S) (row q R)
    (continuous_row q S) (continuous_row q R) (le_max_left (startX q x) (endY q y))
    (fun _ => 2 * Real.sqrt (3 * (q : ℝ)) * dist S R)
    (fun i t _ => row_bound q S R i t)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  have he : 0 ≤ edge q := by unfold edge; positivity
  unfold value loss
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left hp he).trans_eq (by ring)

variable (K : Set (ℝ × ℝ)) [CompactSpace K]

def field (q : ℕ) (S : Paths) : C(K, ℝ) := by
  have h := continuous_passage (X := K) (fun _ => row q S)
    (fun i => (continuous_row q S i).comp continuous_snd)
    (fun z => startX q z.val.1) (fun z => max (startX q z.val.1) (endY q z.val.2))
    (by unfold startX; fun_prop) (by unfold startX endY; fun_prop)
  exact ⟨fun z => value q S z.val.1 z.val.2,
    continuous_const.mul ((h.sub continuous_const).sub (by fun_prop))⟩

def lip (q : ℕ) : ℝ≥0 := ⟨loss q, by unfold loss edge; positivity⟩

theorem field_lipschitz {q : ℕ} (hq : 0 < q) :
    LipschitzWith (lip q) (field K q) := by
  refine LipschitzWith.of_dist_le_mul fun S R => ?_
  apply (ContinuousMap.dist_le (mul_nonneg (lip q).property dist_nonneg)).mpr
  intro z
  rw [Real.dist_eq]
  exact value_bound hq S R z.val.1 z.val.2


/-- For q = floor(m^(1/8)), the comparison cost C m^(-1/4) is at
most C/q². This is the exact edge amplification of the latter cost. -/
theorem loss_rate_eq (q : ℕ) (hq : 0 < q) (C : ℝ) :
    loss q * (C / (q : ℝ)^2) =
      (8 * (2:ℝ)^(1/6:ℝ) * Real.sqrt 3 * C) * (q : ℝ)^(-(1/3):ℝ) := by
  have h : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold loss edge
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) h.le,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_eq_rpow (q : ℝ)]
  have he : (q : ℝ)^(-(1/3):ℝ) =
      (q : ℝ)^(1/6:ℝ) * (q : ℝ)^(1/2:ℝ) / (q : ℝ) := by
    rw [← Real.rpow_add h, show -(1/3:ℝ) = 1/6 + 1/2 - 1 by norm_num,
      Real.rpow_sub h, Real.rpow_one]
  rw [he]
  field_simp
  ring

theorem loss_rate (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (htop : Tendsto q atTop atTop)
    (C : ℝ) : Tendsto (fun n => loss (q n) * (C / (q n : ℝ) ^ 2)) atTop (𝓝 0) := by
  simp_rw [fun n => loss_rate_eq (q n) (hq n) C]
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop.comp htop)
  simpa [Function.comp_def] using
    h.const_mul (8 * (2:ℝ)^(1/6:ℝ) * Real.sqrt 3 * C)

/-- Push the same ordinate law through both normalized prime-power paths. -/
theorem continuous_paths (s : Bool → Layer) : Continuous (paths s) := by
  apply continuous_pi
  intro b
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : ℝ × unitInterval =>
    ∑ i, (s b).part i x.2.val * (s b).reward x.1 i)
  unfold Layer.part Layer.reward
  fun_prop

section Laws
variable [MeasurableSpace Paths] [BorelSpace Paths]
  [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]

def clockLaw (s : Bool → Layer) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure Paths :=
  ν.map (continuous_paths s).measurable.aemeasurable

def fieldLaw {q : ℕ} (hq : 0 < q) (μ : ProbabilityMeasure Paths) :
    ProbabilityMeasure C(K, ℝ) :=
  μ.map (field_lipschitz K hq).continuous.measurable.aemeasurable

/-- Input comparison on just two clocks, uniform over test functions.
No rows, partitions or endpoint fields occur in this condition. -/
def ClockComparison (μ ν : ProbabilityMeasure Paths) (ε : ℝ) : Prop :=
  ∀ (g : Paths → ℝ) (M : ℝ) (L : ℝ≥0), (∀ x y, dist (g x) (g y) ≤ M) →
    LipschitzWith L g →
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ (|M| + (L : ℝ)) * ε

/-- The Brownian endpoint theorem and a quantitative two-clock comparison
imply convergence of the entire edge field on any fixed compact set. -/
theorem airy_transfer (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (μ : ℕ → ProbabilityMeasure Paths) (wiener : ProbabilityMeasure Paths)
    (sheet : ProbabilityMeasure C(K, ℝ)) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hrate : Tendsto (fun n => loss (q n) * ε n) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ClockComparison (μ n) wiener (ε n))
    (hdov : Tendsto (fun n => fieldLaw K (hq n) wiener) atTop (𝓝 sheet)) :
    Tendsto (fun n => fieldLaw K (hq n) (μ n)) atTop (𝓝 sheet) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hw := tendsto_iff_forall_lipschitz_integral_tendsto.mp hdov f hb hl
  obtain ⟨M,hM⟩ := hb
  obtain ⟨L,hL⟩ := hl
  have hm (n : ℕ) (ν : ProbabilityMeasure Paths) :
      (∫ y, f y ∂(fieldLaw K (hq n) ν)) =
        ∫ x, f (field K (q n) x) ∂ν :=
    integral_map (field_lipschitz K (hq n)).continuous.measurable.aemeasurable
      hL.continuous.aestronglyMeasurable
  have hlim : Tendsto (fun n => |M| * ε n + (L : ℝ) * (loss (q n) * ε n))
      atTop (𝓝 0) := by
    simpa using (hε.const_mul |M|).add (hrate.const_mul (L : ℝ))
  have hd : Tendsto (fun n => (∫ y, f y ∂(fieldLaw K (hq n) (μ n))) -
      ∫ y, f y ∂(fieldLaw K (hq n) wiener)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hc] with n hn
    rw [Real.norm_eq_abs, hm, hm]
    have h := hn (f ∘ field K (q n)) M (L * lip (q n))
      (fun x y => hM _ _) (hL.comp (field_lipschitz K (hq n)))
    refine h.trans_eq ?_
    change (|M| + (L : ℝ) * loss (q n)) * ε n = _
    ring
  simpa only [sub_add_cancel, zero_add] using hd.add hw


/-- Specialization to the two prime-power paths driven by a single
ordinate law. The two external inputs are a quantitative comparison
before splitting into rows and the Brownian sheet limit. -/
theorem clock_sheet (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (htop : Tendsto q atTop atTop)
    {W : ℝ → ℝ} (sample : ℕ → Sample W)
    (wiener : ProbabilityMeasure Paths) (sheet : ProbabilityMeasure C(K, ℝ)) (C : ℝ)
    (hc : ∀ᶠ n in atTop, ClockComparison (clockLaw (sample n).family ((sample n).law)) wiener (C / (q n : ℝ) ^ 2))
    (hdov : Tendsto (fun n => fieldLaw K (hq n) wiener) atTop (𝓝 sheet)) :
    Tendsto (fun n => fieldLaw K (hq n) (clockLaw (sample n).family ((sample n).law))) atTop (𝓝 sheet) := by
  have hv : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp htop
  have hz : Tendsto (fun n => C / (q n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hv)
  exact airy_transfer K q hq (fun n => clockLaw (sample n).family ((sample n).law)) wiener sheet _
    hz (loss_rate q hq htop C) hc hdov

end Laws
end RiemannResearch.Analysis.TwoMarkPassage

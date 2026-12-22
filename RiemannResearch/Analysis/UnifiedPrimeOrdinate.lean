import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.FMZFixedRationalSynthesis
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Prime marks on zeta occurrence correlations

Sources: fixed rational FMZ synthesis, CalibratedTwins and the absolute Fejér
certificate in this project. For the sine determinant convention see
Arias de Reyna and Rodgers, On convergence of points to limiting processes,
with an application to zeta zeros. See the accompanying catalog for scope.

The window is held fixed in the height limit. All zero labels retain their
multiplicities. The mixed inequality is a research target.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnifiedPrimeOrdinate
open ActualZeroOrdinate CalibratedTwins MontgomeryFormFactor ActualZeroCollisionCertificate

/-- Subtract the cosine of one occurrence at height y before testing a site. -/
def row (T y : ℝ) (n : ℕ) : ℝ :=
  -(2*Real.pi*Real.sqrt n) *
    ((ordinateSum T (Real.log n) / (T:ℂ)).re - Real.cos (Real.log n*y)/T) / Real.log n

theorem row_limit {n : ℕ} (hv : Valid n) (y : ℝ → ℝ) :
    Tendsto (fun T => row T (y T) n) atTop (𝓝 (indicator n)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hv.1; omega)
  have h := tendsto_rational_ordinate_div_vonMangoldt (n:=n) (m:=1) le_rfl hv.1
  simp only [Nat.cast_one, div_one, one_dvd, if_true, Nat.div_one] at h
  have hc : Tendsto (fun T : ℝ => Real.cos (Real.log n * y T)/T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun T : ℝ => 1/T) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hT.le
  have hr := (Complex.continuous_re.tendsto _).comp h
  rw [← jump_indicator hv, CalibratedMultiplicity.psi_jump]
  have hh := ((hr.sub hc).const_mul (-(2*Real.pi*Real.sqrt n))).div_const (Real.log n)
  simp only [Function.comp_def, Complex.neg_re, Complex.ofReal_re, sub_zero,
    neg_mul_neg, mul_div_cancel₀ _ (by positivity : 2*Real.pi*Real.sqrt n ≠ 0)] at hh
  exact hh

/-- Retain the full signed pair score before clipping it to the unit interval. -/
def mark (X : ℕ) (T y : ℝ) : ℝ := min 1 (max 0 (score (sites X) (row T y)))

theorem mark_bounds (X : ℕ) (T y : ℝ) : 0 ≤ mark X T y ∧ mark X T y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem score_limit {X : ℕ} (hx : 1 ≤ X) (y : ℝ → ℝ) :
    Tendsto (fun T => score (sites X) (row T (y T))) atTop (𝓝 (count (sites X) : ℝ)) := by
  classical
  rw [← score_exact]
  apply tendsto_finsetSum
  intro n hn
  obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hn
  have hl := (Finset.mem_Ioc.mp h).1
  exact (row_limit (site_valid h₁ (by omega)) y).mul (row_limit (site_valid h₂ (by omega)) y)

theorem mark_limit {X : ℕ} (hx : 1 ≤ X) (y : ℝ → ℝ) :
    Tendsto (fun T => mark X T (y T)) atTop
      (𝓝 (if 0 < count (sites X) then (1:ℝ) else 0)) := by
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hz : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h := hc.min (hz.max (score_limit hx y))
  rw [max_eq_right (Nat.cast_nonneg _)] at h
  split_ifs with hp
  · rwa [min_eq_left (show (1:ℝ) ≤ count (sites X) by exact_mod_cast hp)] at h
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt hp), Nat.cast_zero, min_eq_right zero_le_one] at h
    exact h

def weight (X : ℕ) (T : ℝ) (i : Copies T) := mark X T (copyOrdinate T i)
def mass (X : ℕ) (T : ℝ) : ℝ := (∑ i : Copies T, weight X T i) / Ncount 0 T

theorem extrema (X : ℕ) :
    ∃ l u : ℝ → ℝ, ∀ T (i : Copies T),
      mark X T (l T) ≤ weight X T i ∧ weight X T i ≤ mark X T (u T) := by
  classical
  have h (T : ℝ) : ∃ a b : ℝ, ∀ i : Copies T,
      mark X T a ≤ weight X T i ∧ weight X T i ≤ mark X T b := by
    by_cases hT : (Finset.univ : Finset (Copies T)).Nonempty
    · obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ (weight X T) hT
      obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ (weight X T) hT
      exact ⟨copyOrdinate T i, copyOrdinate T j, fun a =>
        ⟨hi a (Finset.mem_univ _), hj a (Finset.mem_univ _)⟩⟩
    · exact ⟨0,0,fun i => (hT ⟨i, Finset.mem_univ _⟩).elim⟩
  choose l u h using h
  exact ⟨l,u,h⟩

theorem mass_bounds {X : ℕ} {T a b : ℝ} (hn : 0 < Ncount 0 T)
    (h : ∀ i : Copies T, a ≤ weight X T i ∧ weight X T i ≤ b) :
    a ≤ mass X T ∧ mass X T ≤ b := by
  have hp : (0:ℝ) < Ncount 0 T := by exact_mod_cast hn
  unfold mass
  rw [le_div_iff₀ hp,div_le_iff₀ hp,mul_comm a,mul_comm b]
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (h i).1)
  · simpa only [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (h i).2)

theorem mass_limit {X : ℕ} (hx : 1 ≤ X) :
    Tendsto (mass X) atTop (𝓝 (if 0 < count (sites X) then (1:ℝ) else 0)) := by
  obtain ⟨l,u,h⟩ := extrema X
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (mark_limit hx l) (mark_limit hx u)
  · filter_upwards [eventually_count_pos] with T hT using (mass_bounds hT (h T)).1
  · filter_upwards [eventually_count_pos] with T hT using (mass_bounds hT (h T)).2

/-- k neighbours and one distinguished root, tested against a nonnegative
continuous compactly supported function on all k signed displacements. -/
structure Probe where
  k : ℕ
  f : (Fin k → ℝ) → ℝ
  positive : ∀ x, 0 ≤ f x
  continuous : Continuous f
  compact : HasCompactSupport f

def silent : Probe where
  k := 1
  f := fun _ => 0
  positive _ := le_rfl
  continuous := continuous_const
  compact := by simp [HasCompactSupport, tsupport]

def sineDensity {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  let z : Fin (k+1) → ℝ := Fin.cons 0 x
  (Matrix.of fun i j => Real.sinc (Real.pi * (z i - z j))).det

def target (p : Probe) : ℝ := ∫ x, p.f x * sineDensity x

open scoped Classical in
def tuples (p : Probe) (T : ℝ) :=
  (Finset.univ : Finset (Fin (p.k + 1) → Copies T)).filter Function.Injective

def test (p : Probe) (T : ℝ) (v : Fin (p.k + 1) → Copies T) :=
  p.f fun j => Real.log T / (2*Real.pi) *
    (copyOrdinate T (v j.succ) - copyOrdinate T (v 0))

def bulk (p : Probe) (T : ℝ) : ℝ := (∑ v ∈ tuples p T, test p T v) / Ncount 0 T

def marked (X : ℕ) (p : Probe) (T : ℝ) : ℝ :=
  (∑ v ∈ tuples p T, weight X T (v 0) * test p T v) / Ncount 0 T

/-- Exact signed correction, with only label coincidences excluded. -/
theorem difference (X : ℕ) (p : Probe) (T : ℝ) :
    bulk p T - marked X p T =
      (∑ v ∈ tuples p T, (1 - weight X T (v 0)) * test p T v) / Ncount 0 T := by
  rw [bulk, marked, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [sub_mul, one_mul]

theorem sandwich {X : ℕ} (p : Probe) {T a : ℝ}
    (h : ∀ i : Copies T, a ≤ weight X T i) :
    a * bulk p T ≤ marked X p T ∧ marked X p T ≤ bulk p T := by
  unfold marked bulk
  rw [← mul_div_assoc,Finset.mul_sum]
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h _) (p.positive _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (p.positive _)
      (mark_bounds X T (copyOrdinate T (v 0))).2

/-- This transfer also works for unbounded numbers of nearby tuples.
No tightness or moment bound on the actual zero configurations is assumed. -/
theorem transfer {X : ℕ} (hx : 1 ≤ X) (hp : 0 < count (sites X)) (p : Probe) (c : ℝ) :
    Tendsto (marked X p) atTop (𝓝 c) ↔ Tendsto (bulk p) atTop (𝓝 c) := by
  obtain ⟨l,_,h⟩ := extrema X
  have hl := mark_limit hx l
  rw [if_pos hp] at hl
  have hs (T : ℝ) := sandwich (X:=X) p (T:=T) (a:=mark X T (l T)) (fun i => (h T i).1)
  constructor
  · intro hm
    have hu := hm.div hl one_ne_zero
    rw [div_one] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hu
    · exact Eventually.of_forall fun T => (hs T).2
    · filter_upwards [hl.eventually (lt_mem_nhds zero_lt_one)] with T hT
      exact (le_div_iff₀ hT).mpr (by rw [mul_comm]; exact (hs T).1)
  · intro hb
    have hd := hl.mul hb
    rw [one_mul] at hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hb
      (Eventually.of_forall fun T => (hs T).1) (Eventually.of_forall fun T => (hs T).2)

/-- The anchored all-orders sine correlation formulation. -/
def GUE : Prop := ∀ p : Probe, Tendsto (bulk p) atTop (𝓝 (target p))

/-- Excess in ordered pairs, without division by the number of zeros. -/
def excess (T R : ℝ) :=
  (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - Ncount 0 T

theorem excess_nonneg {T R : ℝ} (ht : 1 < T) (hr : 0 < R) : 0 ≤ excess T R := by
  rw [excess,normalized_fejer_eq_collision_add_nonzeroGap ht hr]
  have ha : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    exact Nat.le_add_right _ _
  exact sub_nonneg.mpr (le_add_of_le_of_nonneg (by exact_mod_cast ha)
    (fejerNonzeroGapRemainder_nonneg _ _))

def Pass (X : ℕ) (p : Probe) (b T R : ℝ) : Prop :=
  1/2 + excess T R / 4 + b * |marked X p T - target p| < mass X T

def Window (X : ℕ) : Prop := ∀ p : Probe, ∀ b : ℝ, 0 < b →
  ∀ᶠ T : ℝ in atTop, ∃ R : ℝ, 0 < R ∧ Pass X p b T R

def Comparison : Prop := ∃ᶠ X : ℕ in atTop, Window X

theorem pass_bounds {X : ℕ} {p : Probe} {b T R : ℝ} (hb : 0 < b) (ht : 1 < T)
    (hn : 0 < Ncount 0 T) (hr : 0 < R) (h : Pass X p b T R) :
    1/2 < mass X T ∧ excess T R < 2 ∧ b * |marked X p T - target p| < 1/2 := by
  have he := excess_nonneg ht hr
  have hm : mass X T ≤ 1 := (mass_bounds (X:=X) hn
    (fun i => mark_bounds X T (copyOrdinate T i))).2
  have hc := mul_nonneg hb.le (abs_nonneg (marked X p T - target p))
  unfold Pass at h
  constructor
  · linarith
  constructor <;> linarith

theorem window_twins {X : ℕ} (hx : 1 ≤ X) (h : Window X) : 0 < count (sites X) := by
  by_contra hn
  have hm := mass_limit hx
  rw [if_neg hn] at hm
  obtain ⟨T, ⟨R,hr,hpass⟩, ht, hc, hs⟩ := ((h silent 1 zero_lt_one).and
    ((eventually_gt_atTop (1:ℝ)).and (eventually_count_pos.and
      (hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))))).exists
  exact (not_lt_of_ge hs.le) (pass_bounds zero_lt_one ht hc hr hpass).1

theorem window_simple {X : ℕ} (h : Window X) :
    RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  apply cofinal_fejer_rh_and_simple_iff.mp
  intro H
  obtain ⟨T, ⟨R,hr,hpass⟩, ht, hc, hH⟩ := ((h silent 1 zero_lt_one).and
    ((eventually_gt_atTop (1:ℝ)).and (eventually_count_pos.and (eventually_ge_atTop H)))).exists
  have he := (pass_bounds zero_lt_one ht hc hr hpass).2.1
  unfold excess at he
  exact ⟨T,R,hH,ht,hr,by linarith⟩

theorem window_GUE {X : ℕ} (hx : 1 ≤ X) (h : Window X) : GUE := by
  intro p
  apply (transfer hx (window_twins hx h) p _).mp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hb : 0 < 1/ε := by positivity
  filter_upwards [h p _ hb, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hp ht hn
  obtain ⟨R,hr,hpass⟩ := hp
  have ha := (pass_bounds hb ht hn hr hpass).2.2
  rw [one_div, inv_mul_lt_iff₀ he] at ha
  rw [Real.dist_eq]
  linarith

theorem window_iff {X : ℕ} (hx : 1 ≤ X) :
    Window X ↔ 0 < count (sites X) ∧
      (RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE := by
  constructor
  · intro h
    exact ⟨window_twins hx h, window_simple h, window_GUE hx h⟩
  rintro ⟨hp, hs, hg⟩ p b hb
  have hm := mass_limit hx
  rw [if_pos hp] at hm
  have hw := (transfer hx hp p _).mpr (hg p)
  have he := (hw.sub_const (target p)).abs.const_mul b
  rw [sub_self,abs_zero,mul_zero] at he
  filter_upwards [hm.eventually (lt_mem_nhds (show (7:ℝ)/8 < 1 by norm_num)),
    he.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    eventually_gt_atTop (1:ℝ)] with T hm' he' ht
  have hl := fejer_limit_at_fixed_height ht
  rw [(actualCollision_eq_count_iff T).mpr
    (all_cutoffs_critical_simple_iff_global.mpr hs T)] at hl
  obtain ⟨R,hr,hr'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hl.eventually (gt_mem_nhds (show (Ncount 0 T:ℝ) < Ncount 0 T + 1 by linarith)))).exists
  refine ⟨R,hr,?_⟩
  unfold Pass excess
  linarith

/-- A single mixed comparison. Its establishment is open even under RH and GRH. -/
theorem unified_iff :
    Comparison ↔ Twins ∧ (RiemannHypothesis ∧
      ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE := by
  rw [Comparison, ← count_iff sites_covers]
  constructor
  · intro h
    obtain ⟨X,hX,hx⟩ := (h.and_eventually (eventually_ge_atTop 1)).exists
    exact ⟨(h.and_eventually (eventually_ge_atTop 1)).mono fun _ h' =>
      window_twins h'.2 h'.1, window_simple hX, window_GUE hx hX⟩
  · rintro ⟨h,hs,hg⟩
    exact (h.and_eventually (eventually_ge_atTop 1)).mono fun _ h' =>
      (window_iff h'.2).mpr ⟨h'.1,hs,hg⟩

theorem under_RH (rh : RiemannHypothesis) :
    Comparison ↔ Twins ∧ (∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) ∧ GUE := by
  rw [unified_iff, and_iff_right rh]

section OffDiagonal

open ZeroOrdinate
open scoped ComplexConjugate

/- A second way to use the actual occurrences. Remove only identical labels.
Two different labels at the same ordinate are still counted. -/
open scoped Classical in
def off (T u v : ℝ) : ℂ :=
  ∑ i : Copies T, ∑ j ∈ Finset.univ.erase i,
    phase u (copyOrdinate T i) * star (phase v (copyOrdinate T j))

theorem off_exact (T u v : ℝ) :
    off T u v + ordinateSum T (u-v) = ordinateSum T u * star (ordinateSum T v) := by
  classical
  have ho (a : ℝ) : ordinateSum T a = ∑ i : Copies T, phase a (copyOrdinate T i) := by
    rw [ordinateSum, sum_eq_copies]
    rfl
  rw [off, ho, ho, ho, star_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [phase_sub, Finset.mul_sum]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)

/-- The erased label is nonresonant for the gap two, including when both
endpoints are prime. Thus it is o(T) before the T² normalization. -/
theorem contact_zero {n : ℕ} (hn : 2 < n) :
    Tendsto (fun T : ℝ => ordinateSum T (Real.log (n+2:ℕ) - Real.log n) / (T:ℂ))
      atTop (𝓝 0) := by
  have hnd : ¬ n ∣ n+2 := by
    intro hd
    have h2 : n ∣ 2 := (Nat.dvd_add_right (dvd_refl n)).mp hd
    exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) h2)
  have h := tendsto_rational_ordinate_div_vonMangoldt (n:=n+2) (m:=n) (by omega) (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (0:ℝ) < (↑(n+2:ℕ):ℝ) := by positivity
  simpa only [Real.log_div hp.ne' hn'.ne', if_neg hnd, Complex.ofReal_zero, neg_zero] using h

def coeff (n : ℕ) : ℝ := -(2*Real.pi*Real.sqrt n) / Real.log n

def channel (T : ℝ) (n : ℕ) : ℂ :=
  (coeff n : ℂ) * (ordinateSum T (Real.log n) / (T:ℂ))

theorem channel_limit {n : ℕ} (hv : Valid n) :
    Tendsto (fun T : ℝ => channel T n) atTop (𝓝 (indicator n : ℂ)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hv.1; omega)
  have h := tendsto_rational_ordinate_div_vonMangoldt (n:=n) (m:=1) le_rfl hv.1
  simp only [Nat.cast_one, div_one, one_dvd, if_true, Nat.div_one] at h
  have e : coeff n * (-(ArithmeticFunction.vonMangoldt n /
      (2*Real.pi*Real.sqrt n))) = indicator n := by
    rw [← jump_indicator hv, CalibratedMultiplicity.psi_jump, coeff]
    have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hv.1)
    field_simp
  have h' := h.const_mul (coeff n : ℂ)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, e] at h'
  exact h'

def offSite (T : ℝ) (n : ℕ) : ℂ :=
  (coeff (n+2):ℂ) * coeff n *
    (off T (Real.log (n+2:ℕ)) (Real.log n) / (T:ℂ)^2)

theorem offSite_split (T : ℝ) (n : ℕ) :
    offSite T n =
      channel T (n+2) * star (channel T n) -
      (coeff (n+2):ℂ) * coeff n *
        ((ordinateSum T (Real.log (n+2:ℕ) - Real.log n) / (T:ℂ)) / (T:ℂ)) := by
  unfold offSite channel
  rw [eq_sub_of_add_eq (off_exact T (Real.log (n+2:ℕ)) (Real.log n))]
  simp only [Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal]
  simp only [div_eq_mul_inv]
  ring

theorem offSite_limit {n : ℕ} (hn : 2 < n) (h : Valid n) (h' : Valid (n+2)) :
    Tendsto (fun T : ℝ => offSite T n) atTop (𝓝 ((indicator (n+2) * indicator n : ℝ) : ℂ)) := by
  have hi := (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun T : ℝ => 1/T) atTop (𝓝 0))
  simp only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,
    one_div] at hi
  have hf := ((contact_zero hn).mul hi).const_mul ((coeff (n+2):ℂ) * coeff n)
  have ht := ((channel_limit h').mul (channel_limit h).star).sub hf
  simp only [Complex.star_def,Complex.conj_ofReal,mul_zero,sub_zero,
    ← Complex.ofReal_mul] at ht
  apply ht.congr'
  filter_upwards with T
  rw [offSite_split]
  simp only [div_eq_mul_inv,Complex.star_def,Complex.ofReal_mul]

theorem off_window_limit {X : ℕ} (hx : 2 ≤ X) :
    Tendsto (fun T : ℝ => ∑ n ∈ sites X, offSite T n) atTop (𝓝 (count (sites X) : ℂ)) := by
  classical
  rw [← Complex.ofReal_natCast, ← score_exact, score, Complex.ofReal_sum]
  apply tendsto_finsetSum
  intro n hn
  obtain ⟨h,h₁,h₂⟩ := Finset.mem_filter.mp hn
  have hl := (Finset.mem_Ioc.mp h).1
  rw [mul_comm]
  exact offSite_limit (by omega) (site_valid h₁ (by omega)) (site_valid h₂ (by omega))

/-- A sign test entirely on the off-diagonal transform, with the height
limit taken after the window has been selected. -/
theorem off_twins_iff :
    (∃ᶠ X : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      1/2 < (∑ n ∈ sites X, offSite T n).re) ↔ Twins := by
  rw [← count_iff sites_covers]
  have ha (X : ℕ) (hx : 2 ≤ X) :
      Tendsto (fun T : ℝ => (∑ n ∈ sites X, offSite T n).re)
        atTop (𝓝 (count (sites X) : ℝ)) := by
    simpa only [Function.comp_def, Complex.natCast_re] using
      (Complex.continuous_re.tendsto _).comp (off_window_limit hx)
  constructor
  · intro h
    apply (h.and_eventually (eventually_ge_atTop 2)).mono
    rintro X ⟨hX,hx⟩
    by_contra! hn
    have ht := ha X hx
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at ht
    obtain ⟨T,h₁,h₂⟩ := (hX.and
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
    exact (not_lt_of_ge h₂.le) h₁
  · intro h
    apply (h.and_eventually (eventually_ge_atTop 2)).mono
    rintro X ⟨hX,hx⟩
    have hc : (1:ℝ) ≤ count (sites X) := by exact_mod_cast hX
    exact (ha X hx).eventually (lt_mem_nhds (by linarith : (1:ℝ)/2 < count (sites X)))

end OffDiagonal

end RiemannResearch.Analysis.UnifiedPrimeOrdinate

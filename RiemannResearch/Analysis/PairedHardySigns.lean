import RiemannResearch.Analysis.OneSidedSineTests
import RiemannResearch.Analysis.HardyZContourSign
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.ActualUnfoldedOccurrenceMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dyadic Hardy sign criterion for zeta correlation convergence

The target is Theorem 2(i) of Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441. This file proves the transfer from
simultaneous sign changes to all positive factorial tests, by spreading
their mass over dyadic cells and applying Fatou twice. Together with the
upper covers this proves the correlation criterion. Both the lower
sign estimate and the upper covers are explicit hypotheses.
See THEOREM_CATALOG_PAIRED_HARDY_20261226.md for the argument and scope.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy
open FixedRankContour MontgomeryPositiveGap
open Zeta23.XiPrime (hardyZ)

variable {k : ℕ}
local notation "E" => (Fin (k + 1) → ℝ)
local notation "J" => (Fin (k + 1) → ℤ)

def width (m : ℕ) : ℝ := (1 / 2 : ℝ)^m

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

def code (m : ℕ) (x : E) : J := fun i => ⌈x i / width m⌉

def box (m : ℕ) (j : J) : Set E :=
  Set.pi univ fun i => Ioc (((j i : ℝ)-1)*width m) ((j i : ℝ)*width m)

theorem mem_box {m : ℕ} {j : J} {x : E} : x ∈ box m j ↔ code m x = j := by
  simp only [box, Set.mem_pi, mem_univ, forall_const, mem_Ioc, code, funext_iff,
    Int.ceil_eq_iff, lt_div_iff₀ (width_pos m), div_le_iff₀ (width_pos m)]

theorem box_meas (m : ℕ) (j : J) : MeasurableSet (box m j) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioc

theorem box_volume (m : ℕ) (j : J) :
    volume (box m j) = ENNReal.ofReal (width m ^ (k + 1)) := by
  rw [box, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioc, sub_mul, one_mul, sub_sub_cancel, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (width_pos m).le]

def left (m : ℕ) (j : ℤ) : ℝ := ((j : ℝ) - 1) * width m

def right (m : ℕ) (j : ℤ) : ℝ := (j : ℝ) * width m

def signs (a b : ℝ) : ℝ := hardyZ a / |hardyZ a| * (hardyZ b / |hardyZ b|)

/-- One common height for every pair. The endpoints with a zero are null. -/
def flips (T : ℝ) (m : ℕ) (j : J) : Set ℝ :=
  {t | ∀ i, signs (t + left m (j i) / unfoldingScale T)
    (t + right m (j i) / unfoldingScale T) = -1}

theorem signs_eq {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : RvM.GoodHeight a) (hgb : RvM.GoodHeight b) :
    signs a b = (-1 : ℝ) ^ Ncount a b := by
  have he (t : ℝ) : (-1 : ℝ) ^ Ncount 0 t = criticalSign t := by
    rw [prefix_split, pow_add, pow_mul]
    norm_num [criticalSign]
  rw [signs, hardyZ_joint ha hab hga hgb, ← he, ← he, Ncount_add (by linarith : 0 ≤ a) hab.le,
    pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

def tuple (T t : ℝ) (e : Fin (k + 1) ↪ ℤ) : E := fun i => scaledPosition T t (e i)

open ActualZeroOrdinate ThreePrimeFirstGap

theorem witness {T t : ℝ} (hT : 1 < T) (m : ℕ) (j : J) (hj : Function.Injective j)
    (ht : t ∈ flips T m j)
    (hl : ∀ i, 1 ≤ t + left m (j i) / unfoldingScale T)
    (hg : ∀ i, RvM.GoodHeight (t + left m (j i) / unfoldingScale T))
    (hg' : ∀ i, RvM.GoodHeight (t + right m (j i) / unfoldingScale T)) :
    ∃ e : Fin (k + 1) ↪ ℤ, code m (tuple T t e) = j := by
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  let a := fun i => t + left m (j i) / unfoldingScale T
  let b := fun i => t + right m (j i) / unfoldingScale T
  let n := fun i => Ncount 0 (a i)
  let y := fun i => scaledPosition T t (n i : ℤ)
  have hbox : y ∈ box m j := by
    intro i _
    have hw : left m (j i) < right m (j i) :=
      mul_lt_mul_of_pos_right (by linarith) (width_pos m)
    have hab : a i < b i := add_lt_add_right (div_lt_div_of_pos_right hw hL) _
    have hn : 0 < Ncount (a i) (b i) := by
      have h := (signs_eq (hl i) hab (hg i) (hg' i)).symm.trans (ht i)
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, pow_zero] at h
      norm_num at h
    have h1 : a i < ordinate (n i) :=
      lt_of_not_ge fun h => (lt_irrefl (n i)) ((ordinate_le_iff_count _ _).mp h)
    have h2 : ordinate (n i) ≤ b i := by
      rw [ordinate_le_iff_count, Ncount_add (show 0 ≤ a i from zero_le_one.trans (hl i)) hab.le]
      exact Nat.lt_add_of_pos_right hn
    change left m (j i) < unfoldingScale T * (ordinate (n i) - t) ∧
      unfoldingScale T * (ordinate (n i) - t) ≤ right m (j i)
    rw [mul_comm, ← div_lt_iff₀ hL, ← le_div_iff₀ hL]
    dsimp only [a,b] at h1 h2
    constructor <;> linarith
  have he := mem_box.mp hbox
  have hi : Function.Injective (fun i => (n i : ℤ)) := by
    intro i r h
    apply hj
    rw [← he]
    simp only [code,y,h]
  exact ⟨⟨_,hi⟩,he⟩

theorem eventually_witness (m : ℕ) (j : J) (hj : Function.Injective j) :
    ∀ᶠ T : ℝ in atTop, ∀ᵐ t ∂heightMeasure T, t ∈ flips T m j →
      ∃ e : Fin (k + 1) ↪ ℤ, code m (tuple T t e) = j := by
  have hL : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have he : ∀ᶠ T : ℝ in atTop, ∀ i, 1 ≤ T + left m (j i) / unfoldingScale T := by
    apply Filter.eventually_all.mpr
    intro i
    have hb := (tendsto_const_nhds (x := left m (j i))).div_atTop hL
    filter_upwards [eventually_ge_atTop (2:ℝ),
      hb.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with T hT h
    linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),he] with T hT h
  rw [heightMeasure, ae_iff, Measure.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [← ae_iff]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [ae_all_iff.mpr (fun i => ActualZeroDiscrepancy.ae_goodHeight_shift
      (left m (j i) / unfoldingScale T)),
    ae_all_iff.mpr (fun i => ActualZeroDiscrepancy.ae_goodHeight_shift
      (right m (j i) / unfoldingScale T))] with t hg hg' ht hx
  exact witness hT m j hj hx (fun i => (h i).trans (by linarith [ht.1])) hg hg'

def cellMass (f : E → ℝ) (m : ℕ) (T : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t, ∑' e : Fin (k + 1) ↪ ℤ,
    (box m (code m (tuple T t e))).indicator
      (fun _ => ENNReal.ofReal (f (tuple T t e))) x ∂heightMeasure T

theorem code_meas (m : ℕ) : Measurable (code (k := k) m) := by
  unfold code
  exact measurable_pi_lambda _ fun i => ((measurable_pi_apply i).div_const _).ceil

theorem mass_meas (f : E → ℝ) (m : ℕ) (T : ℝ) :
    Measurable (cellMass f m T) := by
  classical
  let g := fun j : J => ∫⁻ t, ∑' e : Fin (k + 1) ↪ ℤ,
    if j = code m (tuple T t e) then ENNReal.ofReal (f (tuple T t e)) else 0 ∂heightMeasure T
  have he : cellMass f m T = g ∘ code m := by
    funext x
    simp only [cellMass, g, Function.comp_apply, Set.indicator_apply, mem_box]
  rw [he]
  exact (measurable_of_countable g).comp (code_meas m)

local instance instCountableEmb : Countable (Fin (k + 1) ↪ ℤ) := by
  apply Function.Injective.countable (f := fun e : Fin (k + 1) ↪ ℤ => (e : Fin (k + 1) → ℤ))
  intro e d hed
  ext i
  exact congrFun hed i

theorem tuple_cont (T : ℝ) (e : Fin (k + 1) ↪ ℤ) : Continuous (fun t => tuple T t e) :=
  continuous_pi fun _ => continuous_const.mul (continuous_const.sub continuous_id)

def density (f : E → ℝ) (m : ℕ) (T : ℝ) (x : E) :=
  cellMass f m T x / ENNReal.ofReal (width m ^ (k + 1))

theorem density_meas (f : E → ℝ) (m : ℕ) (T : ℝ) :
    Measurable (density f m T) := (mass_meas f m T).div_const _

theorem mass_integral {f : E → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (m : ℕ) {T : ℝ} (hT : 1 < T) :
    (∫⁻ x, cellMass f m T x) = ENNReal.ofReal (width m ^ (k + 1)) *
      ENNReal.ofReal (∫ t, physicalTest f T t ∂heightMeasure T) := by
  classical
  have hp : 0 < T := zero_lt_one.trans hT
  let _ := heightMeasure_probability hp
  let G := fun (e : Fin (k + 1) ↪ ℤ) (x : E) (t : ℝ) =>
    (box m (code m (tuple T t e))).indicator (fun _ => ENNReal.ofReal (f (tuple T t e))) x
  have hG (e : Fin (k + 1) ↪ ℤ) : Measurable (Function.uncurry (G e)) := by
    let A := {p : E × ℝ | code m p.1 = code m (tuple T p.2 e)}
    have ha : MeasurableSet A := measurableSet_eq_fun
      ((code_meas m).comp measurable_fst)
      ((code_meas m).comp ((tuple_cont T e).measurable.comp measurable_snd))
    have hh : Function.uncurry (G e) =
        A.indicator (fun p : E × ℝ => ENNReal.ofReal (f (tuple T p.2 e))) := by
      ext p : 1
      simp only [Function.uncurry, G, A, Set.indicator_apply, mem_box, mem_ofPred_eq]
    rw [hh]
    exact ((hc.measurable.comp ((tuple_cont T e).measurable.comp measurable_snd)).ennreal_ofReal
      ).indicator ha
  have hsum : Measurable (Function.uncurry (fun x t => ∑' e, G e x t)) :=
    Measurable.tsum (fun e => hG e)
  have hi : Integrable (physicalTest f T) (heightMeasure T) := by
    have hb := physicalTest_intervalIntegrable hc hs hT
    rw [heightMeasure]
    exact Integrable.smul_measure (hb.1.mono_set Ioo_subset_Ioc_self) ENNReal.ofReal_ne_top
  have hn' (t : ℝ) : 0 ≤ physicalTest f T t := tsum_nonneg fun _ => hn _
  change (∫⁻ x, ∫⁻ t, ∑' e, G e x t ∂heightMeasure T) = _
  rw [lintegral_lintegral_swap hsum.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn'),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have hg (e : Fin (k + 1) ↪ ℤ) : AEMeasurable (fun x => G e x t) volume :=
    (measurable_const.indicator (box_meas m (code m (tuple T t e)))).aemeasurable
  rw [lintegral_tsum hg, physicalTest,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => hn _) (label_summable hs hT t),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro e
  dsimp only [G]
  rw [lintegral_indicator_const (box_meas m _),box_volume,mul_comm]
  rfl

theorem same_code_close {m : ℕ} {x y : E} (h : code m y = code m x) : dist y x ≤ width m := by
  rw [dist_pi_le_iff (width_pos m).le]
  intro i
  have hx := (mem_box.mpr (rfl : code m x = code m x)) i (mem_univ _)
  have hy := (mem_box.mpr h) i (mem_univ _)
  rw [Real.dist_eq, abs_le]
  rw [Set.mem_Ioc] at hx hy
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

theorem width_lim : Tendsto width atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem separated {x : E} (h : Function.Injective x) :
    ∀ᶠ m in atTop, Function.Injective (code m x) := by
  have ht : ∀ᶠ m in atTop, ∀ i j, code m x i = code m x j → i = j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hd := dist_pos.mpr (h.ne hij)
    filter_upwards [width_lim.eventually_lt_const hd] with m hm he
    have hx := (mem_box.mpr (rfl : code m x = code m x))
    have hi := hx i (mem_univ _)
    have hj := hx j (mem_univ _)
    rw [Set.mem_Ioc, he] at hi
    rw [Set.mem_Ioc] at hj
    exfalso
    rw [Real.dist_eq,lt_abs] at hm
    rcases hm with ha|ha <;> nlinarith [hi.1,hi.2,hj.1,hj.2]
  exact ht.mono fun _ hm _ _ => hm _ _

theorem density_integral {f : E → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (m : ℕ) {T : ℝ} (hT : 1 < T) :
    (∫⁻ x, density f m T x) =
      ENNReal.ofReal (∫ t, physicalTest f T t ∂heightMeasure T) := by
  have hv := (ENNReal.ofReal_pos.mpr (pow_pos (width_pos m) (k + 1))).ne'
  simp only [density, div_eq_mul_inv]
  rw [lintegral_mul_const _ (mass_meas f m T), mass_integral hc hs hn m hT,
    mul_right_comm, ENNReal.mul_inv_cancel hv ENNReal.ofReal_ne_top, one_mul]

theorem detected_le_mass {f : E → ℝ} {m : ℕ} {x : E} {b : ℝ}
    (hlocal : ∀ y, code m y = code m x → b ≤ f y)
    (hsep : Function.Injective (code m x)) :
    ∀ᶠ T : ℝ in atTop, ENNReal.ofReal b * heightMeasure T (flips T m (code m x)) ≤
      cellMass f m T x := by
  classical
  let A (T : ℝ) := {t | ∃ e : Fin (k + 1) ↪ ℤ, code m (tuple T t e) = code m x}
  have ha (T : ℝ) : MeasurableSet (A T) := by
    simp only [A, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro e
    exact ((code_meas m).comp (tuple_cont T e).measurable) (measurableSet_singleton _)
  filter_upwards [eventually_witness m _ hsep] with T ht
  have hb : heightMeasure T (flips T m (code m x)) ≤ heightMeasure T (A T) :=
    measure_mono_ae ht
  refine (mul_le_mul_of_nonneg_left hb (bot_le)).trans ?_
  rw [← lintegral_indicator_const (ha T)]
  apply lintegral_mono
  intro t
  by_cases h : t ∈ A T
  · rw [indicator_of_mem h]
    obtain ⟨e,he⟩ := h
    refine le_trans ?_ (ENNReal.le_tsum e)
    rw [indicator_of_mem (mem_box.mpr he.symm)]
    exact ENNReal.ofReal_le_ofReal (hlocal _ he)
  · rw [indicator_of_notMem h]
    exact bot_le

def sineDet (x : E) : ℝ :=
  Matrix.det (fun i j => Real.sinc (Real.pi * (x i - x j)))

theorem injective_of_det_pos {x : E} (hd : 0 < sineDet x) : Function.Injective x := by
  intro i j he
  by_contra hij
  have hz : sineDet x = 0 := by
    apply Matrix.det_zero_of_row_eq hij
    funext l
    simp only [he]
  exact hd.ne' hz

/-- Strict thresholds encode the two lower limits. The height threshold
may depend on the tuple and mesh, and the mesh threshold on the tuple. -/
def SignLower : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ᵐ x : (Fin (k + 1) → ℝ), Function.Injective x →
    ∀ a : ℝ, 0 < a → a < sineDet x → ∀ᶠ m : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal a ≤ heightMeasure T (flips T m (code m x)) /
        ENNReal.ofReal (width m ^ (k + 1))

theorem pointwise_lower (h : SignLower) (hk : 0 < k) {f : E → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∀ᵐ x : E, ENNReal.ofReal (f x * sineDet x) ≤
      liminf (fun m => liminf (fun n => density f m (u n) x) atTop) atTop := by
  filter_upwards [h k hk] with x hx
  by_cases hp : 0 < f x * sineDet x
  case neg =>
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp)]
    exact bot_le
  have hf : 0 < f x := (hn x).lt_of_ne fun he => by rw [← he,zero_mul] at hp; exact lt_irrefl _ hp
  have hd := pos_of_mul_pos_right hp (hn x)
  have hi := injective_of_det_pos hd
  have hl : Tendsto (fun r : ℝ => ENNReal.ofReal ((f x - r) * (sineDet x - r)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (f x * sineDet x))) := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (ENNReal.tendsto_ofReal
      (((tendsto_const_nhds (x := f x)).sub ht).mul ((tendsto_const_nhds (x := sineDet x)).sub ht)))
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hf), eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with r hr hfr hdr
  change 0 < r at hr
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) r hr
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [separated hi, width_lim.eventually_lt_const hδ,
    hx hi _ (sub_pos.mpr hdr) (sub_lt_self _ hr)] with m hm hw hsign
  have hloc : ∀ y, code m y = code m x → f x - r ≤ f y := by
    intro y hy
    have hh := hclose ((same_code_close hy).trans_lt hw)
    rw [Real.dist_eq,abs_lt] at hh
    linarith [hh.1]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hu.eventually hsign,hu.eventually (detected_le_mass hloc hm)] with n hs he
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr (le_of_lt hfr))]
  refine (mul_le_mul_of_nonneg_left hs (bot_le)).trans ?_
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right he _

theorem lower_of_signs (h : SignLower) : LowerSineTests := by
  intro k hk f hc hs hn ε hε
  by_contra hbad
  obtain ⟨u,hu,hfail⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ T in atTop, ¬ -ε ≤ sineRemainder f T from not_eventually.mp hbad)
  let B := sineIntegral f - ε
  have hb (n : ℕ) : (∫ t, physicalTest f (u n) t ∂heightMeasure (u n)) < B := by
    have hh := not_le.mp (hfail n)
    unfold sineRemainder at hh
    dsimp [B]
    linarith
  have hB : 0 ≤ B := le_trans (integral_nonneg fun _ => tsum_nonneg fun _ => hn _) (hb 0).le
  let F := fun (m n : ℕ) => density f m (u n)
  let H := fun m (x : Fin (k + 1) → ℝ) => liminf (fun n => F m n x) atTop
  have hF (m n : ℕ) : Measurable (F m n) := density_meas f m (u n)
  have hH (m : ℕ) : Measurable (H m) := Measurable.liminf (hF m)
  have hbound (m : ℕ) : (∫⁻ x, H m x) ≤ ENNReal.ofReal B := by
    refine (lintegral_liminf_le (hF m)).trans ?_
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hT
    change (∫⁻ x, density f m (u n) x) ≤ _
    rw [density_integral hc hs hn m hT]
    exact ENNReal.ofReal_le_ofReal (hb n).le
  have hfinal : ENNReal.ofReal (sineIntegral f) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x * sineDet x) := by
        let g := fun x => f x * sineDet x
        have hg : Integrable g := sine_integrable hc hs
        have hg' : Integrable (fun x => max (g x) 0) := by
          have hid : (fun x => max (g x) 0) = (fun x => (g x + ‖g x‖) / 2) := by
            funext x
            rw [Real.norm_eq_abs]
            rcases le_total (g x) 0 with hx|hx
            · rw [max_eq_right hx, abs_of_nonpos hx]
              ring
            · rw [max_eq_left hx, abs_of_nonneg hx]
              ring
          rw [hid]
          exact (hg.add hg.norm).div_const _
        have hmono := integral_mono hg hg' (fun x => le_max_left (g x) 0)
        refine (ENNReal.ofReal_le_ofReal hmono).trans ?_
        rw [ofReal_integral_eq_lintegral_ofReal hg' (ae_of_all _ fun x => le_max_right _ _)]
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (max (g x) 0) ≤ ENNReal.ofReal (g x)
        rcases le_total (g x) 0 with hx|hx
        · rw [max_eq_right hx, ENNReal.ofReal_zero]
          exact bot_le
        · rw [max_eq_left hx]
      _ ≤ ∫⁻ x, liminf (fun m => H m x) atTop :=
        lintegral_mono_ae (pointwise_lower h hk hc hn hu)
      _ ≤ liminf (fun m => ∫⁻ x, H m x) atTop := lintegral_liminf_le hH
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  exact (not_le.mpr (sub_lt_self _ hε)) ((ENNReal.ofReal_le_ofReal_iff hB).mp hfinal)

theorem conditionI_of_signs (h : SignLower) (upper : UpperSineCovers) : ConditionI :=
  conditionI_iff_lower_and_covers.mpr ⟨lower_of_signs h, upper⟩

end RiemannResearch.Analysis.AriasRodgersHeight.PairedHardy

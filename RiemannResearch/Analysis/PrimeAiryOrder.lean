import RiemannResearch.Analysis.PrimeAirySchedule
import RiemannResearch.Analysis.PrimeAiryTwoSource
import RiemannResearch.Analysis.PrimeAirySlab
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Order of the limiting sheet from the lattice update

This proves the form of the quadrangle inequality needed in the shear
bound. Compare Dauvergne, Ortmann and Virág, The directed landscape,
Lemma 9.1. Here the proof uses single-source supporting forms for the
KSZ exponential update and a deterministic approximation argument.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis
open PrimeAiryCorrection PrimeAiryWindows PrimeAirySlab
local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
local instance : MetricSpace Sheet := metrizableSpaceMetric Sheet

variable {r : Rule} {b : Scales} {γ : ℝ} {ω : Noise} {e : Environment} {P : Law}

theorem parent {W : Weights} (pc : Supports W) {l : ℤ} (hl : 0 ≤ l)
    {d i j : ℤ} {a : ℝ} (ha : 0 ≤ a) (h : W 0 d (l + 1) j > a * W 0 i (l + 1) j) :
    W 0 d l (j - 1) > a * W 0 i l (j - 1) ∨ W 0 d l j > a * W 0 i l j := by
  obtain ⟨x,y,hx,hy,eq,minor⟩ := pc l j 0 d hl
  by_contra! bad
  have h₁ := mul_le_mul_of_nonneg_left bad.1 hx
  have h₂ := mul_le_mul_of_nonneg_left bad.2 hy
  have h₃ := mul_le_mul_of_nonneg_left (minor 0 i hl) ha
  linarith

theorem no_cross (pc : Supports (weight r b γ ω)) {d : ℤ} (hd : 0 ≤ d)
    {a : ℝ} (ha : 0 < a) (l : ℤ) (hl : 0 ≤ l) :
    ∀ y z : ℤ, y ≤ z →
      weight r b γ ω 0 d l y > a * weight r b γ ω 0 0 l y →
      weight r b γ ω 0 0 l z > a⁻¹ * weight r b γ ω 0 d l z → False := by
  induction l, hl using Int.leInduction with
  | base =>
    intro y z h h₁ h₂
    have hy : Feasible 0 d 0 y := by
      by_contra g
      rw [weight,if_neg g] at h₁
      exact (not_lt.mpr (mul_nonneg ha.le (weight_nn _ _ _ _))) h₁
    have hz : Feasible 0 0 0 z := by
      by_contra g
      rw [weight,if_neg g] at h₂
      exact (not_lt.mpr (mul_nonneg (inv_pos.mpr ha).le (weight_nn _ _ _ _))) h₂
    unfold Feasible at hy hz
    have he : y = z := by omega
    rw [he] at h₁
    rw [gt_iff_lt,inv_mul_lt_iff₀ ha] at h₂
    exact h₁.not_ge h₂.le
  | succ l hl ih =>
    intro y z h h₁ h₂
    rcases h.eq_or_lt with he|h'
    · rw [he] at h₁
      rw [gt_iff_lt,inv_mul_lt_iff₀ ha] at h₂
      exact h₁.not_ge h₂.le
    rcases parent pc hl ha.le h₁ with s | s <;>
      rcases parent pc hl (inv_pos.mpr ha).le h₂ with t | t <;>
      exact ih _ _ (by omega) s t

theorem sheet_order_at (pc : Supports (weight r b γ ω)) (hg : 0 < γ)
    {d y z : ℤ} {n : ℕ} (hd : 0 ≤ d) (hyz : y ≤ z)
    (hy : Feasible 0 0 (layer n) y ∧ Feasible 0 d (layer n) y)
    (hz : Feasible 0 0 (layer n) z ∧ Feasible 0 d (layer n) z) :
    let S := sheetAt r b n ω
    let x := (d : ℝ) / space b n
    S (x,coord b (layer n) y) - S (0,coord b (layer n) y) ≤
    S (x,coord b (layer n) z) - S (0,coord b (layer n) z) := by
  have h : logScore r b γ ω 0 d (layer n) y - logScore r b γ ω 0 0 (layer n) y ≤
      logScore r b γ ω 0 d (layer n) z - logScore r b γ ω 0 0 (layer n) z := by
    by_contra! bad
    obtain ⟨u,lo,hi⟩ := exists_between bad
    refine no_cross pc hd (Real.exp_pos u) (layer n) (by unfold layer; positivity) y z hyz ?_ ?_
    · simp only [weight,if_pos hy.1,if_pos hy.2,← Real.exp_add,gt_iff_lt,Real.exp_lt_exp]
      linarith
    · simp only [weight,if_pos hz.1,if_pos hz.2,← Real.exp_neg,← Real.exp_add,gt_iff_lt,Real.exp_lt_exp]
      linarith
  rw [← grid_score hg hy.2,← grid_score hg hy.1,← grid_score hg hz.2,← grid_score hg hz.1,
    Int.cast_zero,zero_div,← mul_sub,← mul_sub] at h
  have hv := b.ha
  have hn := Npos n
  exact le_of_mul_le_mul_left h (by unfold vertical; positivity)

theorem approximate (conv : Tendsto (laws r b e) atTop (𝓝 P))
    {Good : Noise → Prop} (good : ∀ᵐ ω ∂(e.law : Measure Noise), Good ω) :
    ∀ᵐ S ∂(sheetLaw P : Measure Sheet), ∃ (φ : ℕ → ℕ) (w : ℕ → Noise),
      Tendsto φ atTop atTop ∧ (∀ i, Good (w i)) ∧
      Tendsto (fun i => sheetAt r b (φ i) (w i)) atTop (𝓝 S) := by
  let A (i : ℕ) := {S : Sheet | ∃ n ≥ i, ∃ ω, Good ω ∧ sheetAt r b n ω = S}
  let μ := (e.law : Measure Noise)
  let Q (n : ℕ) := lawOf μ (sheet_meas r b n)
  have lim : Tendsto Q atTop (𝓝 (sheetLaw P)) := sheet_limit conv tendsto_id
  have full (i : ℕ) : ∀ᵐ S ∂(sheetLaw P : Measure Sheet), S ∈ closure (A i) := by
    let F := closure (A i)
    have hF : IsClosed F := isClosed_closure
    have he (n : ℕ) (hn : i ≤ n) : (Q n : Measure Sheet).real F = 1 := by
      change (μ.map (sheetAt r b n)).real F = 1
      rw [map_measureReal_apply (sheet_meas r b n) hF.measurableSet]
      have ae : ∀ᵐ ω ∂μ, ω ∈ sheetAt r b n ⁻¹' F :=
        good.mono fun ω h => subset_closure (s := A i) ⟨n,hn,ω,h,rfl⟩
      rw [measureReal_def,(mem_ae_iff_prob_eq_one ((sheet_meas r b n) hF.measurableSet)).mp ae,ENNReal.toReal_one]
    have hle : 1 ≤ (sheetLaw P : Measure Sheet).real F := by
      by_contra! h
      obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop i).and (closed_cost lim hF h)).exists
      exact hl.ne (he n hn)
    apply (mem_ae_iff_prob_eq_one hF.measurableSet).mpr
    exact le_antisymm prob_le_one ((ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).mp
      (by simpa [measureReal_def] using hle))
  filter_upwards [ae_all_iff.mpr full] with S hS
  have choose (i : ℕ) : ∃ n ≥ i, ∃ ω, Good ω ∧ dist (sheetAt r b n ω) S < ((i : ℝ) + 1)⁻¹ := by
    obtain ⟨s,⟨n,hn,ω,hω,rfl⟩,hs⟩ := Metric.mem_closure_iff.mp (hS i)
      ((i : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨n,hn,ω,hω,by rwa [dist_comm]⟩
  choose φ hφ w hw h using choose
  refine ⟨φ,w,tendsto_atTop_mono hφ tendsto_id,hw,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).le)
    (tendsto_inv_atTop_zero.comp N_top)

def indexAt (b : Scales) (n : ℕ) (x : ℝ) : ℤ := ⌊space b n * x⌋
def targetAt (b : Scales) (n : ℕ) (y : ℝ) : ℤ := ⌊station b n (layer n) y⌋

theorem round_limit (b : Scales) (y : ℝ) (v : ℕ → ℝ) :
    Tendsto (fun n => ((⌊v n + space b n * y⌋:ℤ) - v n) / space b n) atTop (𝓝 y) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) (space_top b))
  intro n
  rw [Real.dist_eq,abs_le]
  have h := space_pos b n
  have h₀ := Int.floor_le (v n + space b n * y)
  have h₁ := Int.lt_floor_add_one (v n + space b n * y)
  constructor <;> field_simp <;> linarith

theorem origin_limit (b : Scales) (x : ℝ) :
    Tendsto (fun n => (indexAt b n x : ℝ) / space b n) atTop (𝓝 x) := by
  simpa [indexAt] using round_limit b x (fun _ => 0)

theorem station_limit (b : Scales) (y : ℝ) :
    Tendsto (fun n => coord b (layer n) (targetAt b n y)) atTop (𝓝 y) := by
  simpa only [coord,movingPos,targetAt,station,layer_real,space] using
    round_limit b y (fun n => b.v * layer n)

theorem reachable (b : Scales) (x y : ℝ) :
    ∀ᶠ n in atTop, Feasible 0 (indexAt b n x) (layer n) (targetAt b n y) := by
  have f := (station_limit b y).sub (origin_limit b x)
  have g := ((f.const_mul b.β).div_atTop (cube_top.comp N_top)).const_add b.v
  rw [add_zero] at g
  filter_upwards [g.eventually (Ioo_mem_nhds b.hv.1 b.hv.2)] with n hn
  have hc : 0 < cube (N n) := Real.rpow_pos_of_pos (Npos n) _
  have hb := b.hb
  have hn' := Npos n
  have eq : b.v + b.β * (coord b (layer n) (targetAt b n y) -
      (indexAt b n x : ℝ) / space b n) / cube (N n) =
      ((targetAt b n y : ℝ) - indexAt b n x) / N n := by
    unfold coord movingPos space
    rw [layer_real,← cube_two hn'.le]
    rw [show (targetAt b n y : ℝ) - b.v * N n =
        (targetAt b n y : ℝ) - b.v * cube (N n) ^ 3 by rw [cube_pow hn'.le]]
    conv_rhs => rw [← cube_pow hn'.le]
    field_simp
    <;> ring
  change b.v + b.β * (coord b (layer n) (targetAt b n y) -
      (indexAt b n x : ℝ) / space b n) / cube (N n) ∈ Ioo (0 : ℝ) 1 at hn
  rw [eq,mem_Ioo,lt_div_iff₀ hn',div_lt_iff₀ hn',zero_mul,one_mul,← layer_real] at hn
  have lo : indexAt b n x < targetAt b n y := by exact_mod_cast sub_pos.mp hn.1
  have hi : targetAt b n y - indexAt b n x < layer n := by exact_mod_cast hn.2
  unfold Feasible
  omega

theorem reach_zero (b : Scales) (y : ℝ) :
    ∀ᶠ n in atTop, Feasible 0 0 (layer n) (targetAt b n y) := by
  simpa [indexAt] using reachable b 0 y

/-- The required Airy quadrangle inequality follows from the
single-source update and weak convergence, by simultaneous approximation. -/
theorem ordered_limit (conv : Tendsto (laws r b e) atTop (𝓝 P)) (hg : 0 < γ)
    (pc : ∀ᵐ ω ∂(e.law : Measure Noise), Supports (weight r b γ ω)) :
    ∀ᵐ S ∂(sheetLaw P : Measure Sheet), Ordered S := by
  filter_upwards [approximate conv pc] with S h
  obtain ⟨φ,w,hφ,hw,hS⟩ := h
  intro x hx y z hyz
  let U i := sheetAt r b (φ i) (w i)
  have ev : Continuous (fun p : Sheet × (ℝ × ℝ) => p.1 p.2) := by fun_prop
  have diff (y : ℝ) :
      Tendsto (fun i => U i ((indexAt b (φ i) x : ℝ) / space b (φ i),
          coord b (layer (φ i)) (targetAt b (φ i) y)) -
        U i (0,coord b (layer (φ i)) (targetAt b (φ i) y))) atTop (𝓝 (S (x,y) - S (0,y))) := by
    have h₁ := (origin_limit b x).comp hφ
    have h₂ := (station_limit b y).comp hφ
    exact ((ev.tendsto (S,(x,y))).comp (hS.prodMk_nhds (h₁.prodMk_nhds h₂))).sub
      ((ev.tendsto (S,(0,y))).comp
        (hS.prodMk_nhds ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds h₂)))
  refine le_of_tendsto_of_tendsto (diff y) (diff z) ?_
  filter_upwards [hφ.eventually (reachable b x y),hφ.eventually (reachable b x z),
    hφ.eventually (reach_zero b y),hφ.eventually (reach_zero b z)] with i a g c d
  have hi : 0 ≤ indexAt b (φ i) x := Int.floor_nonneg.mpr (mul_nonneg (space_pos _ _).le hx)
  have hy : targetAt b (φ i) y ≤ targetAt b (φ i) z := Int.floor_mono
    (add_le_add_right (mul_le_mul_of_nonneg_left hyz (space_pos _ _).le) _)
  exact sheet_order_at (hw i) hg hi hy ⟨c,a⟩ ⟨d,g⟩

end RiemannResearch.Analysis.PrimeAiryLattice

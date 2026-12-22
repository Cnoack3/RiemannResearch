import RiemannResearch.Analysis.PrimeSamplePoisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ordinary prime sampling on a bounded frequency interval

Source: Prime samples and Poisson peaks for zeta multiplicities, pp. 1–3.
The uniform approximation by finite trigonometric sums after prime sampling
is isolated below. We prove the frequency localization and the conversion
to a grid bound, allowing arbitrary multiplicities and arbitrarily small
gaps. The independent arithmetic upper estimate is not supplied here.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeSamplePoisson
open SelbergSharp

def site (t : ℝ) : ℂ := 1/2 + (t : ℂ)*Complex.I

/-- R_X in the paper. The p term includes the jump at p. -/
def sample (X t : ℝ) : ℂ :=
  -(site t) / (Real.log X : ℂ) *
    ∑ p ∈ Finset.Icc 1 ⌊X⌋₊, primeMellinTerm (site t) p

/-- Character average on [0,L], with argument vL/2. -/
def wave (u : ℝ) : ℂ := (Real.sinc u : ℂ) * Complex.exp ((u : ℂ)*Complex.I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_cont : Continuous wave := by unfold wave; fun_prop

theorem wave_norm (u : ℝ) : ‖wave u‖ = |Real.sinc u| := by
  simp [wave, Complex.norm_exp]

theorem wave_decay (u : ℝ) : ‖wave u‖ * |u| ≤ 1 := by
  rw [wave_norm, ← abs_mul]
  by_cases hu : u = 0
  · simp [hu]
  rw [Real.sinc_of_ne_zero hu, div_mul_cancel₀ _ hu]
  exact Real.abs_sin_le_one _

def packet (X t : ℝ) (z : ZeroPoint) : ℂ :=
  (mult z : ℂ) * wave ((z.val.im-t)*Real.log X/2)

/-- Uniform finite-head approximation. On paper the mean-square Fourier
remainder and the bounded quadratic jump correction give this by Cauchy–
Schwarz. The factor (1/2+it)/ρ can be replaced by one on each fixed
head because |u sinc u| ≤ 1. This input makes no separation assumption. -/
def SampleExpansion : Prop :=
  ∀ H : ℝ, 0 < H → ∀ ε : ℝ, 0 < ε → ∀ S : Finset ZeroPoint,
    ∃ T : Finset ZeroPoint, S ⊆ T ∧ ∀ᶠ X : ℝ in atTop,
      ∀ t : ℝ, |t| ≤ H → ‖sample X t - ∑ z ∈ T, packet X t z‖ ≤ ε

theorem packet_bound (X t : ℝ) (z : ZeroPoint) :
    ‖packet X t z‖ ≤ (mult z : ℝ) := by
  rw [packet, norm_mul, Complex.norm_natCast, wave_norm]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

private theorem packet_tail (X t δ : ℝ) (z : ZeroPoint)
    (hx : 0 < Real.log X) (hδ : 0 < δ) (ht : δ ≤ |z.val.im - t|) :
    ‖packet X t z‖ ≤ (2 * mult z / δ) / Real.log X := by
  rw [packet, norm_mul, Complex.norm_natCast, le_div_iff₀ hx, le_div_iff₀ hδ]
  have hu := wave_decay ((z.val.im-t)*Real.log X/2)
  rw [abs_div, abs_mul, abs_of_pos hx, abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  calc
    _ ≤ (mult z : ℝ) * ‖wave ((z.val.im-t)*Real.log X/2)‖ * Real.log X *
        |z.val.im - t| := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hu
                                    (Nat.cast_nonneg (α := ℝ) (mult z))]

private theorem packet_off (z : ZeroPoint) {t : ℝ} {u : ℝ → ℝ}
    (hu : Tendsto u atTop (𝓝 t)) (hne : z.val.im ≠ t) :
    Tendsto (fun X => packet X (u X) z) atTop (𝓝 0) := by
  let δ := |z.val.im - t| / 2
  have hp : 0 < |z.val.im - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hd : 0 < δ := half_pos hp
  have hh := ((hu.const_sub z.val.im).abs).eventually (lt_mem_nhds (half_lt_self hp))
  have hl : Tendsto (fun X => (2 * (mult z : ℝ) / δ) / Real.log X)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun X => norm_nonneg _
  · filter_upwards [hh, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)]
      with X h hx
    exact packet_tail _ _ _ _ hx hd h.le

private theorem ordinate_inj (rh : RiemannHypothesis) (z w : ZeroPoint)
    (h : z.val.im = w.val.im) : z = w :=
  Subtype.ext (Complex.ext ((location rh z).trans (location rh w).symm) h)

/-- Recovery also holds for moving frequencies o(1/log X) from one zero. -/
theorem sample_moving (rh : RiemannHypothesis) (he : SampleExpansion)
    (z : ZeroPoint) {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 z.val.im))
    (hv : Tendsto (fun X => (z.val.im - u X) * Real.log X / 2) atTop (𝓝 0)) :
    Tendsto (fun X => sample X (u X)) atTop (𝓝 (mult z : ℂ)) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,happ⟩ := he (|z.val.im|+1) (by positivity) _ (half_pos hε) {z}
  have hz := hT (Finset.mem_singleton_self z)
  have hh : Tendsto (fun X => ∑ w ∈ T, packet X (u X) w)
      atTop (𝓝 (mult z : ℂ)) := by
    let g : ZeroPoint → ℂ := fun w => if w = z then (mult z : ℂ) else 0
    have hk : ∀ w ∈ T, Tendsto (fun X => packet X (u X) w) atTop (𝓝 (g w)) := by
      intro w _
      by_cases h : w = z
      · subst w
        simpa only [packet, Function.comp_def, g, if_true, wave_zero, mul_one] using
          ((wave_cont.tendsto _).comp hv).const_mul (mult z : ℂ)
      · simpa only [g, if_neg h] using
          packet_off w hu (fun hi => h (ordinate_inj rh w z hi))
    have hs := tendsto_finsetSum T hk
    simpa [g,hz] using hs
  have hb := hu.abs.eventually (gt_mem_nhds (show |z.val.im| < |z.val.im|+1 by linarith))
  filter_upwards [happ,hb,Metric.tendsto_nhds.mp hh _ (half_pos hε)] with X ha hd hl
  have h := ha (u X) hd.le
  rw [← dist_eq_norm] at h
  exact lt_of_le_of_lt (dist_triangle _ _ _) (show
    dist (sample X (u X)) (∑ w ∈ T, packet X (u X) w) +
    dist (∑ w ∈ T, packet X (u X) w) (mult z : ℂ) < ε by linarith)

theorem sample_at_zero (rh : RiemannHypothesis) (he : SampleExpansion) (z : ZeroPoint) :
    Tendsto (fun X => sample X z.val.im) atTop (𝓝 (mult z : ℂ)) := by
  apply sample_moving rh he z tendsto_const_nhds
  simp

theorem sample_regular (he : SampleExpansion) (t : ℝ) (ht : ∀ z : ZeroPoint, z.val.im ≠ t) :
    Tendsto (fun X => sample X t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,_,happ⟩ := he (|t|+1) (by positivity) _ (half_pos hε) ∅
  have hh : Tendsto (fun X => ∑ w ∈ T, packet X t w) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T
      (fun w _ => packet_off w tendsto_const_nhds (ht w))
  filter_upwards [happ,Metric.tendsto_nhds.mp hh _ (half_pos hε)] with X ha hl
  have h := ha t (by linarith)
  rw [← dist_eq_norm] at h
  exact lt_of_le_of_lt (dist_triangle _ _ _) (show
    dist (sample X t) (∑ w ∈ T, packet X t w) +
    dist (∑ w ∈ T, packet X t w) 0 < ε by linarith)

/-- Integer indexing is finite at fixed H and X>1. We keep both endpoints. -/
def OnGrid (X H t : ℝ) : Prop :=
  |t| ≤ H ∧ (|t| = H ∨ ∃ j : ℤ, t = (j : ℝ) / (Real.log X)^2)

def GridCap : Prop :=
  ∀ H : ℝ, 0 < H → ∃ᶠ X : ℝ in atTop,
    ∀ t : ℝ, OnGrid X H t → ‖sample X t‖ ≤ 3/2

def nearestBelow (X t : ℝ) : ℝ := (⌊t * (Real.log X)^2⌋ : ℝ) / (Real.log X)^2

theorem nearestBelow_limits (t : ℝ) :
    Tendsto (fun X => nearestBelow X t) atTop (𝓝 t) ∧
    Tendsto (fun X => (t - nearestBelow X t)*Real.log X/2) atTop (𝓝 0) := by
  let u := fun X => t - nearestBelow X t
  have hb : ∀ᶠ X : ℝ in atTop, 0 ≤ u X ∧ u X * (Real.log X)^2 ≤ 1 ∧ 1 ≤ Real.log X := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X h
    have hp : 0 < Real.log X := by linarith
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _)),?_,h⟩
    unfold u nearestBelow
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Int.lt_floor_add_one (t*(Real.log X)^2)]
  have hl : Tendsto (fun X => 1 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hu : Tendsto u atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · exact hb.mono fun _ h => h.1
    filter_upwards [hb] with X h
    apply (le_div_iff₀ (by linarith [h.2.2] : 0 < Real.log X)).mpr
    exact (mul_le_mul_of_nonneg_left (show Real.log X ≤ (Real.log X)^2 by
      nlinarith [h.2.2]) h.1).trans h.2.1
  constructor
  · simpa only [u, sub_sub_cancel, sub_zero] using hu.const_sub t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [hb] with X h
    exact div_nonneg (mul_nonneg h.1 (by linarith [h.2.2])) (by norm_num)
  filter_upwards [hb] with X h
  apply (le_div_iff₀ (by linarith [h.2.2] : 0 < Real.log X)).mpr
  change u X * Real.log X / 2 * Real.log X ≤ 1
  linarith only [h.2.1]

theorem simple_of_grid (rh : RiemannHypothesis) (he : SampleExpansion)
    (hg : GridCap) : Simple := by
  intro s hz
  let z : ZeroPoint := ⟨s,hz⟩
  apply (mult_one_iff rh z).mp
  have hp := mult_pos rh z
  by_contra hn
  have h2 : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
  obtain ⟨hu,hv⟩ := nearestBelow_limits z.val.im
  have h := (sample_moving rh he z hu hv).norm
  rw [Complex.norm_natCast] at h
  have ht := h.eventually (lt_mem_nhds (show (3:ℝ)/2 < mult z by linarith))
  have hb := hu.abs.eventually (gt_mem_nhds (show |z.val.im| < |z.val.im|+1 by linarith))
  apply hg (|z.val.im|+1) (by positivity)
  filter_upwards [ht,hb] with X hX hd
  intro hc
  exact (not_le.mpr hX) (hc _ ⟨hd.le, Or.inr ⟨⌊z.val.im * (Real.log X)^2⌋,rfl⟩⟩)

/-- A fixed head has a separation radius. The assertion is deliberately
made only after the finite set has been selected. -/
private theorem separate (rh : RiemannHypothesis) (T : Finset ZeroPoint) (H : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ z ∈ T, H < |z.val.im| → δ ≤ |z.val.im| - H) ∧
      ∀ z ∈ T, ∀ w ∈ T, z ≠ w → 2 * δ ≤ |z.val.im - w.val.im| := by
  classical
  let U : Finset ℝ := T.image (fun z => |z.val.im|-H) ∪
    (T ×ˢ T).image (fun p => |p.1.val.im - p.2.val.im| / 2)
  let V := insert 1 (U.filter (0 < ·))
  have hn : V.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hv : 0 < V.min' hn := by
    have hm := Finset.mem_insert.mp (show V.min' hn ∈ insert 1 (U.filter (0 < ·)) from
      Finset.min'_mem V hn)
    rcases hm with h|h
    · rw [h]; norm_num
    exact (Finset.mem_filter.mp h).2
  have hl : ∀ x ∈ U, 0 < x → V.min' hn ≤ x := fun x hx hp =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hp⟩))
  refine ⟨_,hv,fun z hz hp => hl _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ hz)) (sub_pos.mpr hp),?_⟩
  intro z hz w hw hne
  have hd : z.val.im ≠ w.val.im := fun e => hne (ordinate_inj rh z w e)
  have hh := hl (|z.val.im-w.val.im|/2) (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(z,w), Finset.mem_product.mpr ⟨hz,hw⟩,rfl⟩))
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr hd)))
  linarith

theorem compact_upper (rh : RiemannHypothesis) (he : SampleExpansion)
    {H B : ℝ} (hH : 0 < H) (hB : 0 ≤ B)
    (hm : ∀ z : ZeroPoint, |z.val.im| ≤ H → (mult z : ℝ) ≤ B) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ H → ‖sample X t‖ ≤ B + ε := by
  classical
  obtain ⟨T,_,happ⟩ := he H hH _ (half_pos hp) ∅
  obtain ⟨δ,hδ,hout,hsep⟩ := separate rh T H
  let c := fun z : ZeroPoint => 2 * (mult z : ℝ) / δ
  have hc : Tendsto (fun X => (∑ z ∈ T, c z) / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [happ, hc.eventually (gt_mem_nhds (half_pos hp)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with X ha hu hx
  intro t ht
  have he' (S : Finset ZeroPoint) (hs : S ⊆ T) (hf : ∀ z ∈ S, δ ≤ |z.val.im - t|) :
      ‖∑ z ∈ S, packet X t z‖ ≤ ε/2 := by
    calc
      _ ≤ ∑ z ∈ S, ‖packet X t z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S, c z / Real.log X :=
        Finset.sum_le_sum fun z hz => packet_tail _ _ _ _ hx hδ (hf z hz)
      _ ≤ ∑ z ∈ T, c z / Real.log X :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => by unfold c; positivity)
      _ ≤ _ := by rw [← Finset.sum_div]; exact hu.le
  have hhead : ‖∑ z ∈ T, packet X t z‖ ≤ B + ε/2 := by
    by_cases h : ∃ z ∈ T, |z.val.im - t| < δ
    · obtain ⟨z,hz,hd⟩ := h
      have hzin : |z.val.im| ≤ H := by
        by_contra! hl
        linarith [hout z hz hl, abs_sub_abs_le_abs_sub z.val.im t]
      have hf : ∀ w ∈ T.erase z, δ ≤ |w.val.im-t| := by
        intro w hw
        obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
        linarith [hsep w hw' z hz hne, abs_sub_le w.val.im t z.val.im,
          abs_sub_comm t z.val.im]
      rw [← Finset.add_sum_erase _ _ hz]
      exact (norm_add_le _ _).trans
        (add_le_add ((packet_bound X t z).trans (hm z hzin))
         (he' _ (Finset.erase_subset _ _) hf))
    · push Not at h
      exact (he' T (Finset.Subset.refl _) h).trans (le_add_of_nonneg_left hB)
  have hx' := norm_add_le (sample X t - ∑ z ∈ T, packet X t z) (∑ z ∈ T, packet X t z)
  rw [sub_add_cancel] at hx'
  linarith [ha t ht]

theorem grid_iff (rh : RiemannHypothesis) (he : SampleExpansion) :
    GridCap ↔ Simple := by
  refine ⟨simple_of_grid rh he, ?_⟩
  intro hs H hH
  have h := compact_upper rh he hH (by norm_num : (0:ℝ) ≤ 1)
    (fun z _ => by rw [(mult_one_iff rh z).mpr (hs _ z.property)]; norm_num)
    (by norm_num : (0:ℝ) < 1/2)
  exact (h.mono fun _ hu t ht => (hu t ht.1).trans (by norm_num)).frequently


/-- The fixed-height set is finite by the linear mass identity. This
requires no asymptotic zero count and no input on the square sum. -/
theorem height_finite (rh : RiemannHypothesis) {H : ℝ} (hh : 0 < H) :
    {z : ZeroPoint | |z.val.im| ≤ H}.Finite := by
  have ht := (show HasSum mass baseline from hadamard rh).summable.tendsto_cofinite_zero
  have he := ht.eventually (gt_mem_nhds (show 0 < 1 / (1/4+H^2) by positivity))
  change Set.Finite ({z : ZeroPoint | mass z < 1 / (1/4+H^2)}ᶜ) at he
  apply he.subset
  intro z hz
  have h : |z.val.im| ≤ H := hz
  have hp : (1 : ℝ) ≤ mult z := by exact_mod_cast (show 1 ≤ mult z from mult_pos rh z)
  change ¬ mass z < 1 / (1/4+H^2)
  apply not_lt.mpr
  unfold mass
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha : z.val.im^2 ≤ H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  exact le_trans (by linarith : 1 * (1/4+z.val.im^2) ≤ 1/4+H^2)
    (le_mul_of_one_le_left (by positivity) hp)

/-- A height maximum includes 0 by convention if the interval is empty. -/
def HeightMaximum (H : ℝ) (m : ℕ) : Prop :=
  (∀ z : ZeroPoint, |z.val.im| ≤ H → mult z ≤ m) ∧
  (m = 0 ∨ ∃ z : ZeroPoint, |z.val.im| ≤ H ∧ mult z = m)

theorem height_maximum (rh : RiemannHypothesis) {H : ℝ} (hh : 0 < H) :
    ∃ m : ℕ, HeightMaximum H m := by
  classical
  let F := (height_finite rh hh).toFinset
  have he : ∀ z : ZeroPoint, z ∈ F ↔ |z.val.im| ≤ H :=
    fun z => by simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases hf : F.Nonempty
  · obtain ⟨z,hz,hmax⟩ := F.exists_max_image mult hf
    exact ⟨mult z, fun w hw => hmax w ((he w).mpr hw),
      Or.inr ⟨z,(he z).mp hz,rfl⟩⟩
  · exact ⟨0,fun z hz => False.elim (hf ⟨z,(he z).mpr hz⟩),Or.inl rfl⟩

def sampleSup (window : ℝ → Set ℝ) (X : ℝ) :=
  sSup ((fun t => ‖sample X t‖) '' (window X))

/-- The same proof works on the entire interval and on any subset
containing the integer grid and both endpoints. -/
theorem sample_sup_limit (rh : RiemannHypothesis) (he : SampleExpansion)
    {H : ℝ} (hh : 0 < H) {m : ℕ} (hm : HeightMaximum H m)
    (window : ℝ → Set ℝ) (hin : ∀ X t, OnGrid X H t → t ∈ window X)
    (hout : ∀ X t, t ∈ window X → |t| ≤ H) :
    Tendsto (sampleSup window) atTop (𝓝 (m : ℝ)) := by
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ t ∈ window X, ‖sample X t‖ ≤ (m : ℝ) + ε := by
    intro ε hp
    have hb := compact_upper rh he hh (Nat.cast_nonneg (α := ℝ) m)
      (fun z hz => by exact_mod_cast hm.1 z hz) hp
    exact hb.mono fun X hX t ht => hX _ (hout X t ht)
  have h0 (X : ℝ) : (0 : ℝ) ∈ window X :=
    hin X 0 ⟨by simpa using hh.le,Or.inr ⟨0,by simp⟩⟩
  have hsup : ∀ᶠ X : ℝ in atTop, ∀ t ∈ window X, ‖sample X t‖ ≤ sampleSup window X := by
    filter_upwards [hbound 1 one_pos] with X hb
    intro t ht
    apply le_csSup _ (Set.mem_image_of_mem _ ht)
    refine ⟨(m : ℝ) + 1,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hb u hu
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rcases hm.2 with hz | ⟨z,hz,hmz⟩
    · subst m
      rw [Nat.cast_zero] at hb
      exact hsup.mono fun X hX => hb.trans_le
        ((norm_nonneg _).trans (hX 0 (h0 X)))
    have hprobe : ∃ u : ℝ → ℝ, (∀ᶠ X in atTop, u X ∈ window X) ∧
        Tendsto (fun X => sample X (u X)) atTop (𝓝 (mult z : ℂ)) := by
      rcases hz.eq_or_lt with h|h
      · exact ⟨fun _ => z.val.im, Eventually.of_forall fun X =>
          hin _ _ ⟨hz,Or.inl h⟩, sample_at_zero rh he z⟩
      obtain ⟨hu,hv⟩ := nearestBelow_limits z.val.im
      refine ⟨fun X => nearestBelow X z.val.im,?_,sample_moving rh he z hu hv⟩
      filter_upwards [hu.abs.eventually (gt_mem_nhds h)] with X hX
      exact hin _ _ ⟨hX.le,Or.inr ⟨⌊z.val.im * (Real.log X)^2⌋,rfl⟩⟩
    obtain ⟨u,hu,ht⟩ := hprobe
    have h := ht.norm
    rw [Complex.norm_natCast,hmz] at h
    filter_upwards [hsup,hu,h.eventually (lt_mem_nhds hb)] with X hX hW hv
    exact hv.trans_le (hX _ hW)
  · intro b hb
    filter_upwards [hbound _ (half_pos (sub_pos.mpr hb))] with X hX
    have hle : sampleSup window X ≤ (m:ℝ) + (b-m)/2 := by
      apply csSup_le
      · exact ⟨_,Set.mem_image_of_mem _ (h0 X)⟩
      rintro _ ⟨t,ht,rfl⟩
      exact hX t ht
    linarith

/-- Formula (3), including the discrete version with the same integer limit. -/
theorem both_maxima (rh : RiemannHypothesis) (he : SampleExpansion)
    {H : ℝ} (hh : 0 < H) :
    ∃ m : ℕ, HeightMaximum H m ∧
      Tendsto (sampleSup (fun _ => {t | |t| ≤ H})) atTop (𝓝 (m : ℝ)) ∧
      Tendsto (sampleSup (fun X => {t | OnGrid X H t})) atTop (𝓝 (m : ℝ)) := by
  obtain ⟨m,hm⟩ := height_maximum rh hh
  exact ⟨m,hm,sample_sup_limit rh he hh hm _ (fun _ _ h => h.1) (fun _ _ h => h),
    sample_sup_limit rh he hh hm _ (fun _ _ h => h) (fun _ _ h => h.1)⟩

def coefficient (X t : ℝ) : ℂ :=
  (∑ p ∈ Finset.Icc 1 ⌊X⌋₊, primeMellinTerm (site t) p) / (Real.log X : ℂ)

private theorem sample_coefficient (X t : ℝ) :
    -sample X t / site t = coefficient X t := by
  have h : site t ≠ 0 := by
    intro h
    have ht := congrArg Complex.re h
    norm_num [site] at ht
  unfold sample coefficient
  by_cases hl : (Real.log X : ℂ) = 0
  · simp [hl]
  field_simp
  <;> ring

theorem prime_coefficient (rh : RiemannHypothesis) (he : SampleExpansion)
    (z : ZeroPoint) :
    Tendsto (fun X => coefficient X z.val.im) atTop (𝓝 (-(mult z : ℂ) / z.val)) := by
  have ht := (sample_at_zero rh he z).neg.div_const (site z.val.im)
  have hz : site z.val.im = z.val := by
    apply Complex.ext <;> simp [site,location rh z]
  simp_rw [sample_coefficient] at ht
  rw [hz] at ht
  exact ht

theorem coefficient_regular (he : SampleExpansion) (t : ℝ)
    (ht : ∀ z : ZeroPoint, z.val.im ≠ t) :
    Tendsto (fun X => coefficient X t) atTop (𝓝 0) := by
  have h := (sample_regular he t ht).neg.div_const (site t)
  simpa only [sample_coefficient,neg_zero,zero_div] using h
end RiemannResearch.Analysis.PrimeSamplePoisson
end

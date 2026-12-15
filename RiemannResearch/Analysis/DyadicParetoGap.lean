import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.AriasRodgersSimpleCriticalHeight
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroDisplacementMoments
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.DyadicGapRoundingThreshold
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Pareto gaps on the actual occurrence sample

Source: Christian Noack, user-provided reflected Landau rows note, §§2–3
(15 December 2026). The fixed-offset weak comparison only needs the
telescoping first moment and the proved Selberg estimate. For the stronger
unbounded test estimate we display the gap power input separately, following
Fujii as recorded by Ivić, https://arxiv.org/abs/1610.01317, (1.1)–(1.3).
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ParetoGap
open RiemannResearch.RH.Pareto.ReflectedTransport
open ActualZeroOrdinate ActualOrdinatePath AriasRodgersHeight MontgomeryPositiveGap
open ThreePrimeFirstGap
open InfiniteDyadicPrimePath (count count_atTop)

def mean (T : ℝ) (f : ℕ → ℝ) : ℝ := (∑ j ∈ Finset.range (count T), f j) / (count T : ℝ)

theorem mean_mono {T : ℝ} {f g : ℕ → ℝ}
    (h : ∀ j ∈ Finset.range (count T), f j ≤ g j) : mean T f ≤ mean T g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_nonneg {T : ℝ} {f : ℕ → ℝ}
    (h : ∀ j ∈ Finset.range (count T), 0 ≤ f j) : 0 ≤ mean T f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

theorem mean_add (T : ℝ) (f g : ℕ → ℝ) :
    mean T (fun j => f j + g j) = mean T f + mean T g := by
  rw [mean, Finset.sum_add_distrib, add_div]; rfl

theorem mean_mul (T c : ℝ) (f : ℕ → ℝ) :
    mean T (fun j => c * f j) = c * mean T f := by
  rw [mean, ← Finset.mul_sum, mul_div_assoc]; rfl

def idx (T : ℝ) (j : ℕ) (r : ℤ) : ℤ := (Ncount 0 T : ℤ) + j + r

def inside (T : ℝ) (j : ℕ) (r : ℤ) : Prop :=
  0 ≤ idx T j r ∧ (idx T j r).toNat < Ncount 0 (4 * T)

theorem eventually_inside (r : ℤ) :
    ∀ᶠ T : ℝ in atTop, ∀ j ∈ Finset.range (count T), inside T j r := by
  have h₂ : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b / 2)).mono fun T h => by linarith
  filter_upwards [eventually_ge_atTop (ordinate r.natAbs), eventually_ge_atTop (0 : ℝ),
    (count_atTop.comp h₂).eventually_gt_atTop r.natAbs] with T ht hT hu j hj
  have ha := (ordinate_le_iff_count r.natAbs T).mp ht
  have hb := Ncount_add (a := 0) (b := T) (c := 2 * T) hT (by linarith)
  have hc := Ncount_add (a := 0) (b := 2 * T) (c := 4 * T) (by linarith) (by linarith)
  change r.natAbs < count (2 * T) at hu
  rw [Finset.mem_range] at hj
  unfold count at hj hu
  rw [show 2 * (2 * T) = 4 * T by ring] at hu
  unfold inside idx
  omega

def label (T : ℝ) (j : ℕ) (r : ℤ) (h : inside T j r) : Copies (4 * T) :=
  rankCopy (4 * T) ⟨(idx T j r).toNat, h.2⟩

/-- Outside the finite prefix only, extend by a projected row at the same
signed ordinate. For fixed r all sampled labels are genuine eventually. -/
def point (T : ℝ) (j : ℕ) (r : ℤ) : ℂ := by
  classical
  exact if h : inside T j r then (label T j r h).1.1 else
    ⟨1 / 2, signedOrdinate (idx T j r)⟩

theorem point_eq {T : ℝ} {j : ℕ} {r : ℤ} (h : inside T j r) :
    point T j r = (label T j r h).1.1 := by simp [point, h]

theorem point_strip (T : ℝ) (j : ℕ) (r : ℤ) : Strip (point T j r) := by
  by_cases h : inside T j r
  · rw [point_eq h]
    exact displacement_lt_half (label T j r h).1.2
  · norm_num [point, h, Strip]

theorem point_im (T : ℝ) (j : ℕ) (r : ℤ) :
    (point T j r).im = ordinates (Ncount 0 T + j) r := by
  have hi : ordinates (Ncount 0 T + j) r = signedOrdinate (idx T j r) := by
    simp [ordinates, idx]
  rw [hi]
  by_cases h : inside T j r
  · rw [point_eq h]
    change copyOrdinate _ (rankCopy _ _) = _
    rw [rankCopy_height]
    exact congrArg signedOrdinate (Int.toNat_of_nonneg h.1)
  · simp [point, h]

def realGap (T : ℝ) (j : ℕ) (r : ℤ) := unfoldingScale T * edgeGap T j r

abbrev Sites := ℝ → ℕ → ℤ → Set ℕ

def rowGap (E : Sites) (T : ℝ) (j : ℕ) (r : ℤ) :=
  decoded (unfoldingScale T) (E T j r) (point T j r) (point T j (r + 1))

def HasTwo (E : Sites) : Prop := ∀ T j r, 1 ∈ E T j r

theorem positive_scale {T : ℝ} (ht : 1 < T) : 0 < unfoldingScale T :=
  div_pos (Real.log_pos ht) (by positivity)

theorem scale_limit : Tendsto unfoldingScale atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity)

theorem mean_gap (r : ℤ) :
    Tendsto (fun T => mean T (fun j => realGap T j r)) atTop (𝓝 1) := by
  obtain ⟨K, _, he⟩ := dyadic_edge_localization
  have ha : Tendsto (fun T => edgeMass T r / T) atTop (𝓝 1) := by
    have hb : Tendsto (fun T : ℝ => 2 * K / T) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
    filter_upwards [he, Real.tendsto_log_atTop.eventually_ge_atTop (r.natAbs : ℝ),
      eventually_gt_atTop (0 : ℝ)] with T h hl ht
    obtain ⟨h₁,h₂⟩ := h.1 r (Nat.le_floor hl)
    rw [Real.norm_eq_abs, div_sub_one ht.ne', abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) ht.le
  have hf := (ha.mul dyadic_gap_cost).div_const (2 * Real.pi)
  rw [one_mul, div_self (by positivity : (2 : ℝ) * Real.pi ≠ 0)] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  simp only [mean, realGap, ← Finset.mul_sum, sum_edgeGap, unfoldingScale]
  field_simp

theorem edge_eq (T : ℝ) (j : ℕ) (r : ℤ) :
    (point T j (r + 1)).im - (point T j r).im = edgeGap T j r := by
  rw [point_im, point_im, edgeGap]

theorem row_sandwich {E : Sites} (hE : HasTwo E) {T : ℝ} (ht : 1 < T) (j : ℕ) (r : ℤ) :
    0 ≤ rowGap E T j r ∧ rowGap E T j r ≤ realGap T j r := by
  have h := decoded_bounds (hE T j r) (point_strip T j r) (point_strip T j (r + 1))
    (by rw [edge_eq]; exact edgeGap_nonneg _ _ _) (positive_scale ht)
  rw [edge_eq] at h
  exact ⟨h.1, h.2.1⟩

def mark (T : ℝ) (j : ℕ) (r : ℤ) :=
  (unfoldingScale T * |(point T j r).re - 1 / 2|)^3

theorem mark_nonneg {T : ℝ} (ht : 1 < T) (j : ℕ) (r : ℤ) : 0 ≤ mark T j r :=
  pow_nonneg (mul_nonneg (positive_scale ht).le (abs_nonneg _)) _

def coeff : ℝ := 1 + |centralBound| / (24 * (Real.log 2 ^ 2 / 6))

theorem coeff_one : 1 ≤ coeff := le_add_of_nonneg_right (by positivity)

/-- A single estimate valid both in and out of the central strip. -/
theorem row_error {E : Sites} (hE : HasTwo E) {T : ℝ} (ht : 1 < T) (j : ℕ) (r : ℤ) :
    (realGap T j r - rowGap E T j r) * unfoldingScale T ^ 2 ≤
      coeff * realGap T j r ^ 3 + 64 * (mark T j r + mark T j (r + 1)) := by
  have hL := positive_scale ht
  have hg : 0 ≤ realGap T j r := mul_nonneg hL.le (edgeGap_nonneg _ _ _)
  have h₁ := point_strip T j r
  have h₂ := point_strip T j (r + 1)
  have hd := (row_sandwich hE ht j r).1
  have hm := mark_nonneg ht j r
  have hn := mark_nonneg ht j (r + 1)
  have hc := coeff_one
  by_cases h : Central (point T j r) ∧ Central (point T j (r + 1))
  · have hp := moment_floor (hE T j r) h₁ h₂
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have hf : moment (E T j r) (point T j r) (point T j (r + 1)) 4 /
        (24 * moment (E T j r) (point T j r) (point T j (r + 1)) 2) ≤ coeff := by
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      exact div_le_div₀ (abs_nonneg _) ((central_fourth _ h.1 h.2).trans (le_abs_self _))
        (by positivity) (by gcongr)
    have he := (decoded_bounds (hE T j r) h₁ h₂
      (by rw [edge_eq]; exact edgeGap_nonneg _ _ _) hL).2.2
    rw [edge_eq, le_div_iff₀ (by positivity)] at he
    exact he.trans ((mul_le_mul_of_nonneg_right hf (pow_nonneg hg _)).trans
      (le_add_of_nonneg_right (by positivity)))
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ hd) (sq_nonneg _))
  rcases le_total (unfoldingScale T) (realGap T j r) with hlg | hlg
  · have ha := pow_le_pow_left₀ hL.le hlg 2
    exact le_trans (mul_le_mul_of_nonneg_left ha hg) (by
      linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hg 3), hm, hn])
  have hb : unfoldingScale T ^ 3 ≤ 64 * (mark T j r + mark T j (r + 1)) := by
    have hbad (i : ℤ) (hi : ¬ Central (point T j i)) :
        unfoldingScale T ^ 3 ≤ 64 * mark T j i := by
      unfold Central at hi
      have ha := pow_le_pow_left₀
        (show 0 ≤ unfoldingScale T * (1 / 4) by positivity)
        (mul_le_mul_of_nonneg_left (not_le.mp hi).le hL.le) 3
      unfold mark
      linarith only [ha]
    by_cases hz : Central (point T j r)
    · linarith only [hm, hbad (r + 1) (fun hw => h ⟨hz, hw⟩)]
    · linarith only [hn, hbad r hz]
  linarith only [hb, mul_le_mul_of_nonneg_right hlg (sq_nonneg (unfoldingScale T)),
    mul_nonneg (zero_le_one.trans hc) (pow_nonneg hg 3)]

theorem mark_sum {T : ℝ} (ht : 4 ≤ T) {r : ℤ}
    (hr : ∀ j ∈ Finset.range (count T), inside T j r) :
    ∑ j ∈ Finset.range (count T), mark T j r ≤
      (1 * Real.log (4 * T)) ^ (2 + 1) *
        (∑ c : Copies (4 * T), copyDisplacement (4 * T) c ^ (2 + 1)) := by
  classical
  have hl := positive_scale (show 1 < T by linarith)
  have hu : unfoldingScale T ≤ 1 * Real.log (4 * T) := by
    rw [one_mul]
    exact le_trans (div_le_self (Real.log_nonneg (by linarith : 1 ≤ T))
      (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi))
      (Real.log_le_log (by linarith) (by linarith))
  rw [Finset.mul_sum]
  let s := Finset.range (count T)
  let f : s → Copies (4 * T) := fun j => label T j.val r (hr j.val j.property)
  have hf : Function.Injective f := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    apply Subtype.ext
    change i = j
    have ha := congrArg Fin.val ((rankCopy (4 * T)).injective h)
    change (idx T i r).toNat = (idx T j r).toNat at ha
    have hi' := (hr i hi).1
    have hj' := (hr j hj).1
    unfold idx at *
    omega
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (s.attach.image f)) (fun c _ _ => mul_nonneg
      (pow_nonneg (hl.trans_le hu).le _) (pow_nonneg (abs_nonneg _) _)))
  rw [Finset.sum_image hf.injOn, ← Finset.sum_attach s]
  apply Finset.sum_le_sum
  rintro ⟨j,hj⟩ _
  rw [mark, point_eq (hr j hj), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hl.le (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) 3

theorem mean_mark_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℤ, ∀ᶠ T : ℝ in atTop, mean T (fun j => mark T j r) ≤ A := by
  obtain ⟨C, U, hc, _, hD⟩ := uniformSelbergDensity_one
  refine ⟨96 * C * (2 * Real.pi + 1), by positivity, fun r => ?_⟩
  filter_upwards [eventually_inside r, eventually_ge_atTop U, eventually_ge_atTop (4 : ℝ),
    dyadic_gap_cost.eventually_lt_const (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)]
    with T hr hU ht hb
  have ht' : 0 < T := by linarith
  have hlog := Real.log_pos (show 1 < T by linarith)
  have h4 : Real.log (4 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) ht'.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) ht]
  have h := (mark_sum ht hr).trans (displacementSum_le_of_selberg 2
    (by linarith) hc zero_lt_one (hD (4 * T) (by linarith)))
  have h' : ∑ j ∈ Finset.range (count T), mark T j r ≤ 96 * C * (T * Real.log T) := by
    norm_num [Nat.factorial] at h
    linarith only [h, mul_le_mul_of_nonneg_left h4 (show 0 ≤ C * T by positivity)]
  apply (div_le_div_of_nonneg_right h' (Nat.cast_nonneg (count T))).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb.le (by positivity)

/-- The only additional input for the unbounded Lipschitz estimate. -/
def CubicGapBound (r : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, mean T (fun j => realGap T j r ^ 3) ≤ C

def err (E : Sites) (T : ℝ) (j : ℕ) (r : ℤ) :=
  realGap T j r - rowGap E T j r

/-- The global cubic power sum, with the repository's terminal truncation. -/
def FujiiThird : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in atTop,
    (Real.log U)^2 * (∑ j ∈ Finset.range (Ncount 0 U), cutoffGap U j ^ 3) ≤ C * U

theorem shifted_cubic (hf : FujiiThird) (r : ℤ) : CubicGapBound r := by
  obtain ⟨C,hc,hc'⟩ := hf
  have h₄ : Tendsto (fun T : ℝ => 4 * T) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b / 4)).mono fun T h => by linarith
  refine ⟨4 * C * (2 * Real.pi + 1), ?_⟩
  filter_upwards [eventually_inside r, eventually_inside (r + 1), h₄.eventually hc',
    eventually_gt_atTop (1 : ℝ), dyadic_gap_cost.eventually_lt_const
      (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)] with T hr hs hu ht hb
  have ht' : 0 < T := by linarith
  have hlog := Real.log_pos ht
  have hl : unfoldingScale T ≤ Real.log T :=
    div_le_self hlog.le (by linarith [Real.pi_gt_three])
  let f (j : ℕ) := (idx T j r).toNat
  have he (j : ℕ) (hj : j ∈ Finset.range (count T)) :
      edgeGap T j r = cutoffGap (4 * T) (f j) := by
    have h₁ := hr j hj
    have h₂ := hs j hj
    have hi : (idx T j (r + 1)).toNat = f j + 1 := by
      unfold f
      unfold inside idx at *
      omega
    have eq (i : ℤ) (h : inside T j i) :
        ordinates (Ncount 0 T + j) i = cutoffOrdinate (4 * T) (idx T j i).toNat := by
      rw [← point_im, point_eq h, ← ordinate_eq_cutoff h.2]
      exact rankCopy_height _ _
    rw [edgeGap, eq _ h₂, eq _ h₁, hi, cutoffGap]

  have hm : ∑ j ∈ Finset.range (count T), edgeGap T j r ^ 3 ≤
      ∑ j ∈ Finset.range (Ncount 0 (4 * T)), cutoffGap (4 * T) j ^ 3 := by
    have hinj : Set.InjOn f (Finset.range (count T)) := by
      intro i h₁ j h₂ h
      have ha := (hr i h₁).1
      have hb' := (hr j h₂).1
      unfold f at h
      unfold idx at *
      omega
    have sub : (Finset.range (count T)).image f ⊆ Finset.range (Ncount 0 (4 * T)) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hr i hi).2
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => pow_nonneg (cutoffGap_nonneg _ _) _))
    rw [Finset.sum_image hinj]
    exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [he j hj])
  have hL := positive_scale ht
  have hq : unfoldingScale T ^ 2 * (∑ j ∈ Finset.range (count T), edgeGap T j r ^ 3)
      ≤ C * (4 * T) := by
    apply le_trans _ hu
    exact mul_le_mul (pow_le_pow_left₀ hL.le
      (hl.trans (Real.log_le_log ht' (by linarith))) _) hm
      (Finset.sum_nonneg fun j _ => pow_nonneg (edgeGap_nonneg _ _ _) _) (sq_nonneg _)
  simp only [mean, realGap, mul_pow, ← Finset.mul_sum]
  rw [pow_succ', mul_assoc]
  apply (div_le_div_of_nonneg_right (mul_le_mul hl hq
    (by exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
      pow_nonneg (edgeGap_nonneg _ _ _) _)) hlog.le) (Nat.cast_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb.le (by positivity : 0 ≤ 4 * C))
  exact le_of_eq (by ring)

theorem mean_error_rate {r : ℤ} (hf : CubicGapBound r) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ E : Sites, HasTwo E →
      mean T (fun j => |err E T j r|) ≤ C / unfoldingScale T ^ 2 := by
  obtain ⟨A, _, ha⟩ := mean_mark_bound
  obtain ⟨B, hb⟩ := hf
  refine ⟨coeff * B + 64 * (A + A), ?_⟩
  filter_upwards [ha r, ha (r + 1), hb, eventually_gt_atTop (1 : ℝ)]
    with T h₁ h₂ h₃ ht E hE
  have hL := positive_scale ht
  rw [le_div_iff₀ (by positivity), mul_comm, ← mean_mul]
  have hi (j : ℕ) : unfoldingScale T ^ 2 * |err E T j r| ≤
      coeff * realGap T j r ^ 3 + 64 * (mark T j r + mark T j (r + 1)) := by
    rw [err, abs_of_nonneg (sub_nonneg.mpr (row_sandwich hE ht j r).2), mul_comm]
    exact row_error hE ht j r
  apply (mean_mono (fun j _ => hi j)).trans
  rw [mean_add, mean_mul, mean_mul, mean_add]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans coeff_one))
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))

def clipped (E : Sites) (T : ℝ) (j : ℕ) (r : ℤ) := min 1 (err E T j r)

theorem clipped_bound {E : Sites} (hE : HasTwo E) {T : ℝ} (ht : 1 < T)
    {K : ℝ} (hk : 0 < K) (j : ℕ) (r : ℤ) :
    clipped E T j r ≤ (1 / K) * realGap T j r + (1 / unfoldingScale T ^ 2) *
      (coeff * K ^ 3 + 64 * (mark T j r + mark T j (r + 1))) := by
  have hp := positive_scale ht
  have hg : 0 ≤ realGap T j r := mul_nonneg hp.le (edgeGap_nonneg _ _ _)
  have hm := mark_nonneg ht j r
  have hn := mark_nonneg ht j (r + 1)
  have hc := zero_le_one.trans coeff_one
  rcases le_total K (realGap T j r) with h | h
  · apply (min_le_left _ _).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk, one_mul]
    exact h
  · apply (min_le_right _ _).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact (row_error hE ht j r).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h 3) hc) _)

theorem clipped_limit {E : Sites} (hE : HasTwo E) (r : ℤ) :
    Tendsto (fun T => mean T (fun j => clipped E T j r)) atTop (𝓝 0) := by
  obtain ⟨A, _, ha⟩ := mean_mark_bound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := 4 / ε
  have hk : 0 < K := by unfold K; positivity
  have htend : Tendsto (fun T => 1 / unfoldingScale T ^ 2 * (coeff * K ^ 3 + 64 * (A + A)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun T => unfoldingScale T ^ 2) atTop atTop := by
      simpa only [sq] using scale_limit.atTop_mul_atTop₀ scale_limit
    simpa using (hsq.const_div_atTop (1 : ℝ)).mul_const
      (coeff * K ^ 3 + 64 * (A + A))
  filter_upwards [ha r, ha (r + 1), (mean_gap r).eventually_lt_const
    (by norm_num : (1 : ℝ) < 2), eventually_gt_atTop (1 : ℝ), count_atTop.eventually_gt_atTop 0,
    htend.eventually_lt_const (half_pos hε)] with T h₁ h₂ h₃ ht hm h₄
  have hp : 0 < (count T : ℝ) := by exact_mod_cast hm
  have hn : 0 ≤ mean T (fun j => clipped E T j r) :=
    mean_nonneg fun j _ => le_min zero_le_one (sub_nonneg.mpr (row_sandwich hE ht j r).2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  apply lt_of_le_of_lt (mean_mono (fun j _ => clipped_bound hE ht hk j r))
  rw [mean_add, mean_mul, mean_mul, mean_add, mean_mul _ 64, mean_add]
  have hid : mean T (fun _ => coeff * K ^ 3) = coeff * K ^ 3 := by
    simp [mean, hp.ne']
  rw [hid]
  have hc : 1 / K * 2 = ε / 2 := by unfold K; field_simp; norm_num
  apply lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left h₃.le (by positivity : 0 ≤ 1 / K))
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 64)) _)
        (show 0 ≤ 1 / unfoldingScale T ^ 2 by positivity)))
  rw [hc]
  linarith

theorem mean_sum {d : ℕ} (T : ℝ) (f : Fin d → ℕ → ℝ) :
    mean T (fun j => ∑ i, f i j) = ∑ i, mean T (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem test_rate {d : ℕ} (r : Fin d → ℤ) (h : ∀ i, CubicGapBound (r i)) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ E : Sites, HasTwo E →
    ∀ f : (Fin d → ℝ) → ℝ, (∀ x y, |f x - f y| ≤ ∑ i, |x i - y i|) →
    |mean T (fun j => f (fun i => realGap T j (r i))) -
      mean T (fun j => f (fun i => rowGap E T j (r i)))| ≤ C / unfoldingScale T ^ 2 := by
  choose c hc using fun i => mean_error_rate (h i)
  refine ⟨∑ i, c i, ?_⟩
  filter_upwards [eventually_all.mpr hc] with T ht E hE f hf
  rw [mean, mean, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (count T))]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
  apply (mean_mono (T := T) (fun j _ =>
    hf (fun i => realGap T j (r i)) (fun i => rowGap E T j (r i)))).trans
  rw [mean_sum T (fun i j => |realGap T j (r i) - rowGap E T j (r i)|), Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => ht i E hE

theorem block_clipped_limit {E : Sites} (hE : HasTwo E) {d : ℕ} (r : Fin d → ℤ)
    (a : Fin d → ℝ) :
    Tendsto (fun T => mean T (fun j => ∑ i, a i * clipped E T j (r i))) atTop (𝓝 0) := by
  have h (i : Fin d) := (clipped_limit hE (r i)).const_mul (a i)
  simpa only [mean_sum, mean_mul, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => h i)

end RiemannResearch.Analysis.ParetoGap

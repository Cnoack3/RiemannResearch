import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.RH.ParetoWeights
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalescing adjacent singleton heights

Source: Christian Noack, user-provided reflected Landau rows note, §4,
15 December 2026. A list of levels is the run-length representation of the
ordered sample. Singletons are on the critical line. A multiple level contains
at least two marks at a common height. No spectral assumption is imposed.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ParetoComparison
open RiemannResearch.RH.Pareto RiemannResearch.RH.Pareto.ReflectedTransport

def line (t : ℝ) : ℂ := ⟨1 / 2, t⟩

inductive Level
  | single (t : ℝ)
  | many (t a b : ℝ) (rest : List ℝ)

def fibre (t : ℝ) (v : List ℝ) : List ℂ := v.map (fun a => ⟨a,t⟩)

def raw : List Level → List ℂ
  | [] => []
  | .single t :: l => line t :: raw l
  | .many t a b v :: l => fibre t (a :: b :: v) ++ raw l

def paired : List Level → List ℂ
  | [] => []
  | [.single t] => [line t]
  | .single t :: .single u :: l =>
    line ((t + u) / 2) :: line ((t + u) / 2) :: paired l
  | .single s :: .many t a b v :: l => line s :: (fibre t (a :: b :: v) ++ paired l)
  | .many t a b v :: l => fibre t (a :: b :: v) ++ paired l

def ties : List ℂ → ℕ
  | [] | [_] => 0
  | x :: y :: l => (if y.im = x.im then 1 else 0) + ties (y :: l)

def squares : List ℂ → ℝ
  | [] | [_] => 0
  | x :: y :: l => (y.im - x.im)^2 + squares (y :: l)

def cost : List Level → ℝ
  | [] | [.single _] => 0
  | .single t :: .single u :: l => (u - t)^2 + cost l
  | .single _ :: .many _ _ _ _ :: l => cost l
  | .many _ _ _ _ :: l => cost l

theorem same_re (l : List Level) : (paired l).map Complex.re = (raw l).map Complex.re := by
  fun_induction paired l <;> simp_all [raw, line]

theorem same_length (l : List Level) : (paired l).length = (raw l).length := by
  simpa using congrArg List.length (same_re l)

theorem same_amplitudes (l : List Level) :
    (paired l).map rootAmplitude = (raw l).map rootAmplitude := by
  let A := fun (a : ℝ) (n : ℕ) => Real.cosh (Real.log ((n : ℝ) + 1) * (a - 1 / 2))
  simpa only [List.map_map] using! congrArg (List.map A) (same_re l)

theorem same_costs (l : List Level) :
    (paired l).map (fun z => radialCost (rootAmplitude z)) =
      (raw l).map (fun z => radialCost (rootAmplitude z)) := by
  simpa only [List.map_map] using! congrArg (List.map radialCost) (same_amplitudes l)

theorem ties_mono (p l : List ℂ) : ties l ≤ ties (p ++ l) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.cons_append]
    cases h : p ++ l with
    | nil => rw [h] at ih; simpa [ties] using ih
    | cons b t =>
      rw [h] at ih
      rw [ties]
      exact ih.trans (Nat.le_add_left _ _)

theorem fibre_ties (t a : ℝ) (v : List ℝ) (l : List ℂ) :
    v.length + ties l ≤ ties (fibre t (a :: v) ++ l) := by
  induction v generalizing a with
  | nil => simpa using ties_mono (fibre t [a]) l
  | cons b v ih =>
    change (b :: v).length + ties l ≤ ties (⟨a,t⟩ :: ⟨b,t⟩ :: (fibre t v ++ l))
    rw [ties, if_pos rfl, List.length_cons]
    have h := ih b
    change v.length + ties l ≤ ties (⟨b,t⟩ :: (fibre t v ++ l)) at h
    omega

theorem many_step (t a b : ℝ) (v : List ℝ) (l : List ℂ) (hl : l.length ≤ 3 * ties l + 1) :
    (fibre t (a :: b :: v) ++ l).length ≤ 3 * ties (fibre t (a :: b :: v) ++ l) := by
  have h := fibre_ties t a (b :: v) l
  rw [List.length_cons] at h
  rw [List.length_append, show (fibre t (a :: b :: v)).length = v.length + 2 by
    simp [fibre]]
  omega

/-- At least (D-1)/3 internal zero gaps, also for empty and one-point lists. -/
theorem third_ties (l : List Level) : (paired l).length ≤ 3 * ties (paired l) + 1 := by
  fun_induction paired l with
  | case1 => simp [ties]
  | case2 => simp [ties]
  | case3 t u l ih =>
    rw [ties, if_pos rfl, List.length_cons, List.length_cons]
    have h := ties_mono [line ((t + u) / 2)] (paired l)
    rw [List.singleton_append] at h
    omega
  | case4 s t a b v l ih =>
    have h := many_step t a b v _ ih
    have hh := ties_mono [line s] (fibre t (a :: b :: v) ++ paired l)
    rw [List.singleton_append] at hh
    rw [List.length_cons]
    omega
  | case5 t a b v l ih =>
    exact (many_step t a b v _ ih).trans (Nat.le_add_right _ _)

theorem squares_mono (p l : List ℂ) : squares l ≤ squares (p ++ l) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.cons_append]
    cases h : p ++ l with
    | nil => rw [h] at ih; simpa [squares] using ih
    | cons b t =>
      rw [h] at ih
      rw [squares]
      exact ih.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem cost_le (l : List Level) : cost l ≤ squares (raw l) := by
  fun_induction paired l with
  | case1 => simp [cost, raw, squares]
  | case2 => simp [cost, raw, squares]
  | case3 t u l ih =>
    rw [cost, raw, raw, squares]
    exact add_le_add le_rfl (ih.trans (squares_mono [line u] (raw l)))
  | case4 s t a b v l ih =>
    rw [cost, raw, raw]
    exact ih.trans (squares_mono (line s :: fibre t (a :: b :: v)) (raw l))
  | case5 t a b v l ih =>
    rw [cost, raw]
    exact ih.trans (squares_mono _ _)

def total {V : Type*} [AddCommMonoid V] (f : ℂ → V) (l : List ℂ) := (l.map f).sum

theorem sum_error {V : Type*} [NormedAddCommGroup V] (f : ℂ → V) (K : ℝ)
    (hf : ∀ a b : ℝ, ‖(f (line ((a + b) / 2)) + f (line ((a + b) / 2))) -
      (f (line a) + f (line b))‖ ≤ K * (b - a)^2) (l : List Level) :
    ‖total f (paired l) - total f (raw l)‖ ≤ K * cost l := by
  fun_induction paired l with
  | case1 => simp [raw, cost]
  | case2 => simp [raw, cost]
  | case3 t u l ih =>
    rw [raw, raw, cost, mul_add]
    simp only [total, List.map_cons, List.sum_cons, ← add_assoc]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hf t u) ih)
  | case4 s t a b v l ih =>
    simpa only [total, raw, cost, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, add_sub_add_left_eq_sub] using ih
  | case5 t a b v l ih =>
    simpa only [total, raw, cost, List.map_append,
      List.sum_append, add_sub_add_left_eq_sub] using ih

theorem line_row (t : ℝ) (n : ℕ) : row (line t) n = ZeroOrdinate.phase (ell n) t := by
  simp [row, rootAmplitude, rootPhase, line, ell]

theorem mid_phase (a b u : ℝ) :
    ‖(ZeroOrdinate.phase u ((a + b) / 2) + ZeroOrdinate.phase u ((a + b) / 2)) -
      (ZeroOrdinate.phase u a + ZeroOrdinate.phase u b)‖ ≤ u^2 / 4 * (b - a)^2 := by
  let m := (a + b) / 2
  let x := u * (b - a) / 2
  have he : ZeroOrdinate.phase u a + ZeroOrdinate.phase u b =
      ZeroOrdinate.phase u m * ((2 * Real.cos x : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_add]
    unfold ZeroOrdinate.phase
    rw [← Complex.exp_add, ← Complex.exp_add, add_comm]
    unfold x m
    push_cast
    congr 2 <;> ring
  rw [he, show (a + b) / 2 = m from rfl,
    show ZeroOrdinate.phase u m + ZeroOrdinate.phase u m -
      ZeroOrdinate.phase u m * ((2 * Real.cos x : ℝ) : ℂ) =
      ZeroOrdinate.phase u m * ((2 - 2 * Real.cos x : ℝ) : ℂ) by push_cast; ring,
    norm_mul, ZeroOrdinate.phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Real.cos_le_one x] : 0 ≤ 2 - 2 * Real.cos x)]
  have hc := Real.sin_sq_eq_half_sub (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at hs
  unfold x at *
  linarith

theorem row_bound (l : List Level) (n : ℕ) :
    ‖total (fun z => row z n) (paired l) - total (fun z => row z n) (raw l)‖ ≤
      ell n ^ 2 / 4 * cost l := by
  apply sum_error
  intro a b
  simp only [line_row]
  exact mid_phase a b _

def fourth : ℝ := ∑' n, paretoWeight n * ell n ^ 4

def rowTerm (l : List Level) (n : ℕ) := paretoWeight n *
  ‖total (fun z => row z n) (paired l) - total (fun z => row z n) (raw l)‖ ^ 2

theorem fourth_summable : Summable (fun n => paretoWeight n * ell n ^ 4) := by
  have hs : Strip (line 0) := by norm_num [Strip, line]
  simpa [mass, rootAmplitude, line] using summable_moment Set.univ hs hs 4

theorem row_control (l : List Level) :
    Summable (rowTerm l) ∧ (∑' n, rowTerm l n) ≤ fourth * (cost l / 4) ^ 2 := by
  have hs := fourth_summable.mul_right ((cost l / 4)^2)
  have he (n : ℕ) : rowTerm l n ≤ paretoWeight n * ell n ^ 4 * (cost l / 4)^2 := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (row_bound l n) 2) (paretoWeight_pos n).le).trans_eq
    ring
  have hf : Summable (rowTerm l) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (paretoWeight_pos _).le (sq_nonneg _)) he hs
  rw [fourth, ← tsum_mul_right]
  exact ⟨hf, hf.tsum_le_tsum he hs⟩

theorem taylor_side (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t) {M : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ M * |x - y|) (m d : ℝ) :
    f (m + d) - f m - g m * d ≤ M / 2 * d^2 := by
  let F (s : ℝ) := f (m + s * d) - s * (g m * d) - s^2 * (M / 2 * d^2)
  let G (s : ℝ) := g (m + s * d) * d - g m * d - 2 * s * (M / 2 * d^2)
  have hd (s : ℝ) : HasDerivAt F (G s) s := by
    have h₁ := (hf (m + s * d)).comp s (((hasDerivAt_id' s).mul_const d).const_add m)
    have h₂ := (hasDerivAt_id' s).mul_const (g m * d)
    have h₃ := ((hasDerivAt_id' s).pow 2).mul_const (M / 2 * d^2)
    simpa [F, G, Function.comp_def] using! (h₁.sub h₂).sub h₃
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have h := hg (m + s * d) m
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hs.1] at h
  have hh := (le_abs_self ((g (m + s * d) - g m) * d))
  rw [abs_mul] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right h (abs_nonneg d))
  rw [mul_assoc, mul_assoc, ← sq, sq_abs] at hu
  simp [G, F] at he
  linarith

theorem midpoint_smooth (f g h : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {M : ℝ} (hh : ∀ t, |h t| ≤ M) (a b : ℝ) :
    |(f ((a + b) / 2) + f ((a + b) / 2)) - (f a + f b)| ≤ M / 4 * (b - a)^2 := by
  have hl (x y : ℝ) : |g x - g y| ≤ M * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => by simpa using hh t)
        (Set.mem_univ y) (Set.mem_univ x)
  let m := (a + b) / 2
  have hpos (x : ℝ) := taylor_side f g hf hl m (x - m)
  have hneg (x : ℝ) := taylor_side (fun t => -f t) (fun t => -g t) (fun t => (hf t).neg)
    (M := M) (fun x y => by simpa only [neg_sub_neg, abs_sub_comm] using hl x y) m (x - m)
  simp only [add_sub_cancel] at hpos hneg
  unfold m at *
  apply abs_le.mpr
  constructor <;> linarith only [hpos a, hpos b, hneg a, hneg b]

theorem smooth_error (f g h : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {M : ℝ} (hh : ∀ t, |h t| ≤ M) (l : List Level) :
    |total (fun z => f z.im) (paired l) - total (fun z => f z.im) (raw l)| ≤
      M / 4 * squares (raw l) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hh 0)
  rw [← Real.norm_eq_abs]
  exact (sum_error (fun z => f z.im) (M / 4)
    (fun a b => by rw [Real.norm_eq_abs]; exact midpoint_smooth f g h hf hg hh a b) l).trans
      (mul_le_mul_of_nonneg_left (cost_le l) (by positivity))

/-- Count the last label against an arbitrary external successor. -/
def survivors (L s u : ℝ) : List ℂ → ℕ
  | [] => 0
  | [x] => if s < L * (u - x.im) then 1 else 0
  | x :: y :: l => (if s < L * (y.im - x.im) then 1 else 0) + survivors L s u (y :: l)

theorem survivors_ties (L u : ℝ) {s : ℝ} (hs : 0 ≤ s) (l : List ℂ) :
    survivors L s u l + ties l ≤ l.length := by
  induction l with
  | nil => simp [survivors, ties]
  | cons x l ih =>
    cases l with
    | nil => simp [survivors, ties]; split <;> omega
    | cons y l =>
      rw [survivors, ties, List.length_cons]
      by_cases h : y.im = x.im
      · rw [if_pos h, h, sub_self, mul_zero, if_neg (not_lt.mpr hs)]
        omega
      · rw [if_neg h]
        split <;> omega

def fraction (L s u : ℝ) (l : List Level) : ℝ :=
  (survivors L s u (paired l) : ℝ) / (raw l).length

theorem fraction_le (L u : ℝ) {s : ℝ} (hs : 0 ≤ s) (l : List Level) :
    fraction L s u l ≤ 2 / 3 + 1 / (3 * ((raw l).length : ℝ)) := by
  have h₁ := survivors_ties L u hs (paired l)
  have h₂ := third_ties l
  have h₃ := same_length l
  have h : 3 * survivors L s u (paired l) ≤ 2 * (raw l).length + 1 := by omega
  have hr : (3 : ℝ) * survivors L s u (paired l) ≤ 2 * ((raw l).length : ℝ) + 1 := by
    exact_mod_cast h
  unfold fraction
  by_cases hn : (raw l).length = 0
  · simp [hn]; norm_num
  have hp : 0 < ((raw l).length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  field_simp
  linarith

theorem cost_nonneg (l : List Level) : 0 ≤ cost l := by
  fun_induction cost l <;> first | assumption | positivity

theorem full_error (l : List Level) :
    Real.sqrt (∑' n, rowTerm l n) ≤ Real.sqrt fourth / 4 * squares (raw l) := by
  apply (Real.sqrt_le_sqrt (row_control l).2).trans
  have h : 0 ≤ fourth :=
    tsum_nonneg fun n => mul_nonneg (paretoWeight_pos n).le (by positivity)
  have hl := cost_nonneg l
  rw [Real.sqrt_mul h, Real.sqrt_sq (by positivity)]
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost_le l) (Real.sqrt_nonneg _)) (by norm_num)

/-- Signed height-scale comparison under the stated second moment input. -/
theorem signed_bound {l : List Level} {T K : ℝ} (ht : 1 < T)
    (hq : squares (raw l) ≤ K * T / Real.log T) :
    Real.sqrt (∑' n, rowTerm l n) / T ≤ Real.sqrt fourth / 4 * K / Real.log T := by
  have hp : 0 < T := by linarith
  rw [div_le_iff₀ hp]
  apply (full_error l).trans
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Real.sqrt fourth / 4)).trans_eq
    (by ring)

theorem smooth_signed_bound (f g h : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {M : ℝ} (hh : ∀ t, |h t| ≤ M)
    {l : List Level} {T K : ℝ} (ht : 1 < T)
    (hq : squares (raw l) ≤ K * T / Real.log T) (center : ℝ) :
    |(total (fun z => f z.im) (paired l) - (paired l).length * center) / T -
      (total (fun z => f z.im) (raw l) - (raw l).length * center) / T| ≤
        M / 4 * K / Real.log T := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hh 0)
  have hp : 0 < T := by linarith
  rw [same_length, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (smooth_error f g h hf hg hh l).trans
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ M / 4)).trans_eq (by ring)

def ordered (l : List ℂ) := l.Pairwise (fun x y => x.im ≤ y.im)

private theorem lower (t : ℝ) (l : List Level) (h : ∀ z ∈ raw l, t ≤ z.im) :
    ∀ z ∈ paired l, t ≤ z.im := by
  fun_induction paired l with
  | case1 => simp
  | case2 => simpa only [raw] using h
  | case3 a b l ih =>
    simp only [raw, List.forall_mem_cons, line] at h ⊢
    exact ⟨by linarith [h.1,h.2.1], by linarith [h.1,h.2.1], ih h.2.2⟩
  | case4 s t a b v l ih =>
    simp only [raw, List.forall_mem_cons, List.forall_mem_append] at h ⊢
    exact ⟨h.1, h.2.1, ih h.2.2⟩
  | case5 t a b v l ih =>
    simp only [raw, List.forall_mem_append] at h ⊢
    exact ⟨h.1, ih h.2⟩

private theorem keep_prefix (p : List ℂ) (l : List Level)
    (ih : ordered (raw l) → ordered (paired l)) (h : ordered (p ++ raw l)) :
    ordered (p ++ paired l) := by
  rw [ordered, List.pairwise_append] at h ⊢
  exact ⟨h.1, ih h.2.1, fun x hx => lower _ _ (h.2.2 x hx)⟩

theorem paired_ordered (l : List Level) (h : ordered (raw l)) : ordered (paired l) := by
  fun_induction paired l with
  | case1 => exact h
  | case2 => exact h
  | case3 a b l ih =>
    simp only [ordered, raw, List.pairwise_cons, List.forall_mem_cons, line] at h ⊢
    have hm : (a + b) / 2 ≤ b := by linarith [h.1.1]
    have hb := lower b l h.2.1
    have hmid : ∀ z ∈ paired l, (a + b) / 2 ≤ z.im := fun z hz => hm.trans (hb z hz)
    exact ⟨⟨le_rfl, hmid⟩, hmid, ih h.2.2⟩
  | case4 s t a b v l ih =>
    exact keep_prefix (line s :: fibre t (a :: b :: v)) l ih h
  | case5 t a b v l ih =>
    exact keep_prefix (fibre t (a :: b :: v)) l ih h

def height : Level → ℝ
  | .single s => s
  | .many s _ _ _ => s

def distinct (l : List Level) := l.Pairwise (fun a b => height a < height b)

theorem level_mem (l : List Level) (a : Level) (ha : a ∈ l) :
    ∃ z ∈ raw l, z.im = height a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · cases a with
      | single t => exact ⟨line t, by simp [raw], rfl⟩
      | many t a b v => exact ⟨⟨a,t⟩, by simp [raw, fibre], rfl⟩
    obtain ⟨z,hz,he⟩ := ih ha
    exact ⟨z, by cases x <;> simp [raw,hz], he⟩

theorem split_level (s : ℝ) (l : List ℂ) (hl : ordered l) (hs : ∀ z ∈ l, s ≤ z.im) :
    ∃ (v : List ℝ) (r : List ℂ), l = fibre s v ++ r ∧
      (∀ z ∈ r, s < z.im) ∧ ordered r ∧ r.length ≤ l.length := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,hl,le_rfl⟩
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hl
    rcases (hs a (by simp)).eq_or_lt with he | hp
    · obtain ⟨v,r,hl',hr,hh,hb⟩ := ih h₂ (fun z hz => hs z (by simp [hz]))
      have ha : a = (⟨a.re,s⟩ : ℂ) := Complex.ext rfl he.symm
      refine ⟨a.re :: v, r, ?_, hr, hh, hb.trans (by simp)⟩
      change a :: l = (⟨a.re,s⟩ : ℂ) :: (fibre s v ++ r)
      exact congrArg₂ List.cons ha hl'
    · refine ⟨[],a :: l,rfl,?_,hl,le_rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hp
      · exact hp.trans_le (h₁ z hz)

open Zeta23 ActualZeroOrdinate

theorem group_levels (l : List ℂ) (ho : ordered l)
    (hs : ∀ z ∈ l, reflect z ∈ l) :
    ∃ b : List Level, raw b = l ∧ distinct b := by
  induction l using (measure (fun v : List ℂ => v.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact ⟨[], rfl, List.Pairwise.nil⟩
    | cons z l =>
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
      obtain ⟨v,r,he,hr,hh,hb⟩ := split_level z.im l h₂ h₁
      have hmem (w : ℂ) (hw : w ∈ fibre z.im v) : w.im = z.im := by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
        rfl
      have hrefl (w : ℂ) (hw : w ∈ r) : reflect w ∈ r := by
        have hu := hs w (by simp [he,hw])
        have ht := hr w hw
        rw [he, List.mem_cons, List.mem_append] at hu
        rcases hu with h | h | h
        · have h' := congrArg Complex.im h
          rw [reflect_im] at h'
          exact (ht.ne h'.symm).elim
        · have h' := hmem _ h
          rw [reflect_im] at h'
          exact (ht.ne h'.symm).elim
        · exact h
      obtain ⟨b, hraw, hd⟩ := ih r
        (show r.length < (z :: l).length from Nat.lt_succ_of_le hb) hh hrefl
      have hlt (a : Level) (ha : a ∈ b) : z.im < height a := by
        obtain ⟨x, hx, hx'⟩ := level_mem b a ha
        rw [hraw] at hx
        exact (hr x hx).trans_eq hx'
      cases v with
      | nil =>
        have hu := hs z (by simp)
        change l = r at he
        rw [he,List.mem_cons] at hu
        have hz : reflect z = z := hu.resolve_right (fun h => by
          have h' := hr _ h
          rw [reflect_im] at h'
          exact lt_irrefl _ h')
        have hh' := congrArg Complex.re hz
        rw [reflect_re] at hh'
        have hz' : line z.im = z := Complex.ext (by change 1 / 2 = z.re; linarith) rfl
        refine ⟨.single z.im :: b, ?_, List.pairwise_cons.mpr ⟨hlt,hd⟩⟩
        rw [raw,hraw,he,hz']
      | cons a v =>
        refine ⟨.many z.im z.re a v :: b, ?_, List.pairwise_cons.mpr ⟨hlt,hd⟩⟩
        rw [raw, hraw, he]
        rfl

end RiemannResearch.Analysis.ParetoComparison

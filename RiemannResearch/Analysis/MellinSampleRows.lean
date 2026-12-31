import RiemannResearch.Analysis.MellinSampleCrossing

/-!
# Integrating an alternating grid over one half-period

Source: *Mellin sampling at zeta ordinates*, page 6. Integrating over the
grid offset covers each half-period exactly once. For an even function
the resulting symmetric integral is twice its positive half.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.MellinSampleRows
open MellinSampleCrossing

def row (d : ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (4*n), signTest (F (x - 2*n*d + k*d))

theorem sign_int {F : ℝ → ℝ} (hf : Measurable F) (a b : ℝ) :
    IntervalIntegrable (fun t => signTest (F t)) volume a b := by
  rw [intervalIntegrable_iff]
  unfold Set.uIoc
  apply (integrable_const (1 : ℝ)).mono' (measurable_signTest.comp hf).aestronglyMeasurable
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs, Function.comp_apply, abs_signTest]

theorem row_bound (d : ℝ) (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |row d F n x| ≤ 4*(n:ℝ) := by
  unfold row
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_signTest]

theorem row_measurable (d : ℝ) {F : ℝ → ℝ} (hf : Measurable F) (n : ℕ) :
    Measurable (row d F n) := by
  unfold row
  generalize 4*n = m
  induction m with
  | zero => simp [measurable_const]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (measurable_signTest.comp
      (hf.comp ((measurable_id.sub measurable_const).add measurable_const)))

private theorem shifted_grid {F : ℝ → ℝ} (hf : Measurable F) {d : ℝ} (hd : 0 < d)
    (r : ℝ) (m : ℕ) :
    (∫ x in Ioc 0 d, ∑ k ∈ Finset.range m, signTest (F (x-r+k*d))) =
      ∫ t in -r..(-r+m*d), signTest (F t) := by
  have hm (k : ℕ) : Measurable (fun x : ℝ => F (x-r+k*d)) :=
    hf.comp ((measurable_id.sub measurable_const).add measurable_const)
  have hi (k : ℕ) : IntegrableOn (fun x => signTest (F (x-r+k*d))) (Ioc 0 d) :=
    (sign_int (hm k) 0 d).1
  rw [integral_finsetSum _ (fun k _ => hi k)]
  induction m with
  | zero => simp
  | succ m ih =>
    have he (x : ℝ) : x-r+m*d = x + (-r+m*d) := by ring
    rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_of_le hd.le]
    simp only [he]
    rw [intervalIntegral.integral_comp_add_right (fun t => signTest (F t)), zero_add,
      intervalIntegral.integral_add_adjacent_intervals (sign_int hf _ _) (sign_int hf _ _),
      Nat.cast_succ, show -r+((m:ℝ)+1)*d = d+(-r+m*d) by ring]

theorem average_row {F : ℝ → ℝ} (hf : Measurable F) (hev : ∀ t, F (-t) = F t)
    {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ x in Ioc 0 d, row d F n x) = 2 * ∫ t in (0:ℝ)..(2*n*d), signTest (F t) := by
  unfold row
  rw [shifted_grid hf hd, show -(2*(n:ℝ)*d) + ((4*n:ℕ):ℝ)*d = 2*n*d by push_cast; ring]
  let r := 2*(n:ℝ)*d
  have hneg : (∫ t in -r..(0:ℝ), signTest (F t)) =
      ∫ t in (0:ℝ)..r, signTest (F t) := by
    calc
      _ = ∫ t in (0:ℝ)..r, signTest (F (0-t)) := by
        rw [intervalIntegral.integral_comp_sub_left (fun t => signTest (F t)), zero_sub, sub_zero]
      _ = _ := by simp only [zero_sub, hev]
  rw [← intervalIntegral.integral_add_adjacent_intervals (sign_int hf (-r) 0)
    (sign_int hf 0 r), hneg, two_mul]

end RiemannResearch.Analysis.MellinSampleRows

/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedPassagePrimeRows
import RiemannResearch.Analysis.PrimeOnlySineKernel

/-!
# The bulk GUE kernel from geometric prime rows

Use the row indices floor(n q^j), with 0 < q < 1 and j from 1 to m.
The log-prime differences from the first cell of row n, divided by log q,
approach j. A midpoint calibration and the symmetric signs give a real
cosine kernel. We average over all n^3 central primes of each selected
row. At each m a sufficiently large array works for all query points.
There is no requirement that n and m grow at the same rate.

The row grid is from the geometric-prime-row note of Christian Noack.
The indexed prime asymptotic is `row_log_shift`. We use the general
ratio q, including the rational ratio 1 - 1/(24(1+ceil |H|)) of the note
and the particularly coarse ratio 1/2. See `PrimeOnlySineKernel` for
a different prime quadrature. We obtain convergence of the deterministic
matrix entries, all finite determinants, and their reduced Palm versions
at prescribed locations. These theorems concern a kernel, with no assertion
that the zeros are distributed according to its determinantal point process.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeometricPrimeGUERows
open PrimePhasePassage.SharedArray

def index (q : ℝ) (n j : ℕ) := ⌊q^j * (n:ℝ)⌋₊

def position (q : ℝ) (n j i : ℕ) :=
  (logCell (n^3) (index q n j) (n^3+i) - logCell (n^3) n 0) / Real.log q

theorem index_valid {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {n j : ℕ}
    (hn : 0 < n) (hj : 0 < j) : index q n j < n := by
  unfold index
  apply (Nat.floor_lt (by positivity)).mpr
  have he : q^j < 1 := pow_lt_one₀ h0.le h1 hj.ne'
  exact mul_lt_of_lt_one_left (by exact_mod_cast hn) he

theorem eventual_position {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n^3, |position q n j i - j| ≤ 1 := by
  let c := q^j
  have hlog : Real.log c = (j:ℝ) * Real.log q := Real.log_pow q j
  have he := Real.log_neg h0 h1
  have hlim (b : ℕ) : Tendsto (fun n : ℕ =>
      logCell (n^3) (index q n j + b) 0 - logCell (n^3) n 0) atTop
        (𝓝 ((j:ℝ)*Real.log q)) := by
    simpa only [index, ← hlog] using row_log_shift c (pow_pos h0 _) b
  let t := (j:ℝ)*Real.log q
  filter_upwards [(hlim 0).eventually (eventually_gt_nhds (show t+Real.log q<t by linarith)),
    (hlim 1).eventually (eventually_lt_nhds (show t<t-Real.log q by linarith))] with n hl hh i hi
  simp only [Nat.add_zero] at hl
  obtain ⟨ha,hb⟩ := logCell_interval (n^3) (index q n j) (n^3+i) (by omega)
  dsimp [t] at hl hh
  unfold position
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff_of_neg he]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff_of_neg he]
    linarith

def good (q : ℝ) (m n : ℕ) := 0 < n ∧ ∀ r < m, ∀ i < n^3, |position q n (r+1) i - (r+1:ℕ)| ≤ 1

theorem eventual_good {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, good q m n := by
  induction m with
  | zero =>
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨hn, fun r hr => by omega⟩
  | succ m ih =>
    filter_upwards [ih,eventual_position h0 h1 (m+1)] with n hn he
    refine ⟨hn.1,fun r hr => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hl | rfl
    · exact hn.2 r hl
    · exact he

theorem exists_schedule {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    ∃ n : ℕ → ℕ, (∀ m, m ≤ n m) ∧ (∀ m, good q m (n m)) := by
  have h (m : ℕ) := ((eventually_ge_atTop m).and (eventual_good h0 h1 m)).exists
  choose n hn hg using h
  exact ⟨n,hn,hg⟩

def avg (m : ℕ) (f : ℕ → ℝ) := (∑ j ∈ Finset.range m, f j) / (m:ℝ)

theorem avg_const {m : ℕ} (hm : 0 < m) (c : ℝ) : avg m (fun _ => c) = c := by
  simp [avg, mul_div_cancel_left₀, (Nat.cast_pos.mpr hm : (0:ℝ)<m).ne']

theorem avg_error {m : ℕ} (hm : 0 < m) {f g : ℕ → ℝ} {B : ℝ}
    (h : ∀ j < m, |f j - g j| ≤ B) : |avg m f - avg m g| ≤ B := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [avg,avg,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ ∑ j ∈ Finset.range m, |f j - g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range m, B := Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))
    _ = _ := by simp [mul_comm]

def mid (m : ℕ) (a : ℝ) := avg m (fun j => Real.cos (((j:ℝ)+1/2) * (a/m)))

def quad (q : ℝ) (m n : ℕ) (a : ℝ) := avg m fun r => avg (n^3) fun i =>
  Real.cos ((position q n (r+1) i - 1/2) * (a/m))

def kernel (q : ℝ) (m n : ℕ) (x : ℝ) := quad q m n (Real.pi*x)

theorem kernel_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (q : ℝ) : kernel q m n 0 = 1 := by
  simp [kernel, quad, avg_const hm, avg_const (pow_pos hn 3)]

theorem quad_error {m n : ℕ} {q : ℝ} (hm : 0 < m) (hg : good q m n) (a : ℝ) :
    |quad q m n a - mid m a| ≤ |a| / m := by
  apply avg_error hm
  intro r hr
  let y := ((r:ℝ)+1/2) * (a/m)
  change |avg (n^3) _ - Real.cos y| ≤ _
  rw [← avg_const (pow_pos hg.1 3) (Real.cos y)]
  apply avg_error (pow_pos hg.1 3)
  intro i hi
  apply (Real.abs_cos_sub_cos_le _ _).trans
  have he : (position q n (r+1) i - 1/2) * (a/m) - y =
      (position q n (r+1) i - (r+1:ℕ)) * (a/m) := by dsimp [y]; push_cast; ring
  rw [he, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ ↑m)]
  exact mul_le_of_le_one_left (by positivity) (hg.2 r hr i hi)

private theorem sine_sum (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range m, Real.cos (((j:ℝ)+1/2)*t)) * (2*Real.sin (t/2)) =
      Real.sin ((m:ℝ)*t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_add, Nat.cast_one]
    let z := ((m:ℝ)+1/2)*t
    have h1 : (m:ℝ)*t = z-t/2 := by dsimp [z]; ring
    have h2 : ((m:ℝ)+1)*t = z+t/2 := by dsimp [z]; ring
    rw [h1,h2,Real.sin_sub,Real.sin_add]
    dsimp [z]
    ring

theorem mid_sinc {m : ℕ} (hm : 0 < m) (a : ℝ) :
    mid m a * Real.sinc ((a/m)/2) = Real.sinc a := by
  have hp : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  by_cases ha : a=0
  · subst a
    simp [mid,avg_const hm]
  have h := sine_sum m (a/m)
  rw [show (m:ℝ)*(a/m) = a by field_simp] at h
  rw [Real.sinc_of_ne_zero (by exact div_ne_zero (div_ne_zero ha hp) (by norm_num)),
    Real.sinc_of_ne_zero ha, mid, avg]
  have alg (z w : ℝ) : z / (m:ℝ) * (w / (a/m/2)) = z*(2*w)/a := by field_simp
  rw [alg, h]

theorem mid_tendsto (a : ℝ) : Tendsto (fun m => mid m a) atTop (𝓝 (Real.sinc a)) := by
  have hs := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop a
  have hu : Tendsto (fun m : ℕ => Real.sinc ((a/m)/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto _).comp (hs.div_const 2)
  have hv := (tendsto_const_nhds (x:=Real.sinc a)).div hu one_ne_zero
  rw [div_one] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 0,hu.eventually (lt_mem_nhds zero_lt_one)] with m hm hv
  exact ((eq_div_iff hv.ne').mpr (mid_sinc hm a)).symm

theorem kernel_tendsto {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m)) (x : ℝ) :
    Tendsto (fun m => kernel q m (n m) x) atTop (𝓝 (Real.sinc (Real.pi*x))) := by
  let a := Real.pi*x
  have he : Tendsto (fun m => quad q m (n m) a - mid m a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop |a|)
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact quad_error hm (hg m) a
  simpa [kernel,a] using he.add (mid_tendsto a)

theorem det_tendsto {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Tendsto (fun m => Matrix.det (fun i j => kernel q m (n m) (x i-x j))) atTop
      (𝓝 (Matrix.det (fun i j => Real.sinc (Real.pi*(x i-x j))))) := by
  have he := tendsto_pi_nhds.mpr (fun i : ι => tendsto_pi_nhds.mpr
    (fun j : ι => kernel_tendsto hg (x i-x j)))
  exact (continuous_id.matrix_det.tendsto _).comp he

def palm (f : ℝ → ℝ) (x y : ℝ) := f (x-y) - f x * f (-y)

theorem palm_det_tendsto {q : ℝ} {n : ℕ → ℕ} (hg : ∀ m, good q m (n m))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Tendsto (fun m => Matrix.det (fun i j => palm (kernel q m (n m)) (x i) (x j))) atTop
      (𝓝 (Matrix.det (fun i j => palm (fun t => Real.sinc (Real.pi*t)) (x i) (x j)))) := by
  have he := tendsto_pi_nhds.mpr (fun i : ι => tendsto_pi_nhds.mpr (fun j : ι =>
    (kernel_tendsto hg (x i-x j)).sub ((kernel_tendsto hg (x i)).mul (kernel_tendsto hg (-x j)))))
  exact (continuous_id.matrix_det.tendsto _).comp he

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.exists_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_schedule

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.quad_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quad_error

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.det_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms det_tendsto

/-- info: 'RiemannResearch.Analysis.GeometricPrimeGUERows.palm_det_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms palm_det_tendsto

end RiemannResearch.Analysis.GeometricPrimeGUERows

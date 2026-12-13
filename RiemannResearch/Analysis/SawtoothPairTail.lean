import RiemannResearch.Analysis.PeriodicWeightedTailIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Period means and weighted tails of pairs of centered sawtooth functions. -/

noncomputable section
open Set MeasureTheory
open RiemannResearch.Analysis.PeriodicWeightedTailIntegral
namespace RiemannResearch.Analysis.SawtoothPairTail

/-! ## Centered rows and the range estimate -/

def row (a u : ℝ) : ℝ := Int.fract (a*u) - 1/2

def centered (a b K u : ℝ) : ℝ := row a u * row b u - K/12

lemma row_abs (a u : ℝ) : |row a u| ≤ 1/2 := by
  unfold row
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg (a*u), Int.fract_lt_one (a*u)]

lemma row_meas (a : ℝ) : Measurable (row a) :=
  (measurable_const.mul measurable_id).fract.sub measurable_const

lemma centered_meas (a b K : ℝ) : Measurable (centered a b K) :=
  ((row_meas a).mul (row_meas b)).sub measurable_const

lemma row_period {a L : ℝ} (h : ∃ k : ℤ, a*L = k) : Function.Periodic (row a) L := by
  obtain ⟨k,hk⟩ := h
  intro u
  simp only [row, mul_add, hk, Int.fract_add_intCast]

lemma centered_range (a b K u : ℝ) :
    centered a b K u ∈ Icc (-((3+K)/12)) ((3-K)/12) := by
  have hv : |row a u * row b u| ≤ (1/2 : ℝ)*(1/2) := by
    rw [abs_mul]
    exact mul_le_mul (row_abs a u) (row_abs b u) (abs_nonneg _) (by norm_num)
  rw [abs_le] at hv
  unfold centered
  constructor <;> linarith [hv.1, hv.2]

lemma centered_abs (a b : ℝ) {K : ℝ} (hK : 0 ≤ K) (u : ℝ) :
    |centered a b K u| ≤ (3+K)/12 := by
  have h := centered_range a b K u
  exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩

/-- The only mean input is a finite unweighted integral. Here the pair period
may be any positive real common period, not necessarily an integer. -/
theorem pair_clip {a b K L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : ∃ k : ℤ, a*L = k) (hb : ∃ k : ℤ, b*L = k) (hK : K ∈ Icc (0:ℝ) 1)
    (hz : (∫ u in (0:ℝ)..L, centered a b K u) = 0) :
    |∫ u in Ioi T, centered a b K u / u^2| ≤
      min (((9-K^2)*L/72) / T^2) (((3+K)/12) / T) := by
  have hp : Function.Periodic (centered a b K) L := by
    intro u
    simp only [centered, row_period ha u, row_period hb u]
  apply clip_of_primitive hT (centered_meas a b K) (centered_abs a b hK.1)
  intro s _
  have h := period_primitive (A := (3+K)/12) (B := (3-K)/12) hL
    (by linarith [hK.1]) (by linarith [hK.2]) (by linarith)
    (centered_meas a b K) hp hz (centered_range a b K) T s
  rw [show (3+K)/12 + (3-K)/12 = 1/2 by ring] at h
  linarith

theorem pair_clip_simple {a b K L T : ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : ∃ k : ℤ, a*L = k) (hb : ∃ k : ℤ, b*L = k) (hK : K ∈ Icc (0:ℝ) 1)
    (hz : (∫ u in (0:ℝ)..L, centered a b K u) = 0) :
    |∫ u in Ioi T, centered a b K u / u^2| ≤ min (L/(8*T^2)) (1/(3*T)) := by
  apply (pair_clip hT hL ha hb hK hz).trans
  apply min_le_min
  · rw [show L/(8*T^2) = (L/8)/T^2 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg K) hL.le])
      (sq_nonneg T)
  · rw [show 1/(3*T) = (1/3)/T by ring]
    exact div_le_div_of_nonneg_right (by linarith [hK.2]) hT.le

/-! ## Exact diagonal constant with a periodic Bernoulli primitive -/

def bernoulliPrimitive (z : ℝ) : ℝ := z^3/3 - z^2/2 + z/6

private def diag (z : ℝ) : ℝ := (Int.fract z - 1/2)^2 - 1/12

private lemma diag_abs (z : ℝ) : |diag z| ≤ 1/6 := by
  have hh : |Int.fract z - 1/2| ≤ 1/2 := by simpa [row] using row_abs 1 z
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  unfold diag
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (Int.fract z - 1/2)]

private lemma diag_local (x y : ℝ) : IntervalIntegrable diag volume x y := by
  apply intervalIntegrable_iff.mpr
  have hm : Measurable diag := by
    unfold diag
    simp only [sq]
    exact ((measurable_id.fract.sub measurable_const).mul
      (measurable_id.fract.sub measurable_const)).sub measurable_const
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (1/6) ?_
  exact ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact diag_abs t

private lemma bernoulliPrimitive_bound {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    |bernoulliPrimitive z| ≤ 1/(36*Real.sqrt 3) := by
  let y := Real.sqrt 3 * (2*z-1)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hy : -2 ≤ y ∧ y ≤ 2 := by
    dsimp [y]
    constructor <;> nlinarith [hz.1, hz.2]
  have he : y^3 - 3*y = 72*Real.sqrt 3*bernoulliPrimitive z := by
    dsimp [y, bernoulliPrimitive]
    linear_combination (Real.sqrt 3 * (2*z-1)^3) * hs
  have low := mul_nonneg (show 0 ≤ 2+y by linarith [hy.1]) (sq_nonneg (y-1))
  have high := mul_nonneg (show 0 ≤ 2-y by linarith [hy.2]) (sq_nonneg (y+1))
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < 36*Real.sqrt 3 by positivity),
    ← abs_mul, abs_le]
  constructor <;> linarith only [low, high, he]

private lemma bernoulliPrimitive_integral {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..z, diag u) = bernoulliPrimitive z := by
  let d : ℝ → ℝ := fun u => (u-1/2)^2 - 1/12
  have hd (u : ℝ) : HasDerivAt bernoulliPrimitive (d u) u := by
    have h := (((hasDerivAt_id' u).pow 3).div_const (3:ℝ)).sub
      (((hasDerivAt_id' u).pow 2).div_const (2:ℝ))
    convert h.add ((hasDerivAt_id' u).div_const (6:ℝ)) using 1 <;>
      (try simp [bernoulliPrimitive, d]) <;> first | rfl | ring
  have hreg : IntervalIntegrable d volume 0 z :=
    (show Continuous d by unfold d; fun_prop).intervalIntegrable _ _
  calc
    _ = ∫ u in (0:ℝ)..z, d u := by
      apply intervalIntegral.integral_congr_Ioo_of_le hz.1
      intro u hu
      simp only [diag, d, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2.trans_le hz.2⟩]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := bernoulliPrimitive) (fun t _ => hd t) hreg]
      simp [bernoulliPrimitive]

private lemma diag_primitive (z : ℝ) :
    (∫ u in (0:ℝ)..z, diag u) = bernoulliPrimitive (Int.fract z) := by
  have hp : Function.Periodic diag 1 := by
    intro x
    have h : Int.fract (x+1) = Int.fract x := Int.fract_add_one x
    simp only [diag, h]
  have h0 : (∫ u in (0:ℝ)..1, diag u) = 0 := by
    rw [bernoulliPrimitive_integral (z := 1) ⟨by norm_num, le_rfl⟩]
    unfold bernoulliPrimitive
    norm_num
  have hf : Function.Periodic (fun t => ∫ u in (0:ℝ)..t, diag u) 1 := by
    intro t
    change (∫ u in (0 : ℝ)..t+1, diag u) = ∫ u in (0 : ℝ)..t, diag u
    rw [hp.intervalIntegral_add_eq_add 0 t diag_local, zero_add, h0, add_zero]
  have hh := (hf.zsmul ⌊z⌋) (Int.fract z)
  rw [zsmul_eq_mul, mul_one, show Int.fract z + (⌊z⌋ : ℝ) = z by
    unfold Int.fract; ring] at hh
  exact hh.trans (bernoulliPrimitive_integral ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

/-- The diagonal requires no external mean or period certificate. -/
theorem diagonal_clip_phase {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    |∫ u in Ioi T, centered a a 1 u / u^2| ≤
      min ((a⁻¹ * (1 / (36 * Real.sqrt 3) + |bernoulliPrimitive (Int.fract (a*T))|)) / T^2) ((1/6)/T) := by
  have hd (u : ℝ) : centered a a 1 u = diag (a*u) := by
    simp only [centered, row, diag, sq]
  apply clip_of_primitive (M := 1/6) hT (centered_meas a a 1)
    (fun u => by rw [hd]; exact diag_abs _)
  intro s _
  simp_rw [hd]
  rw [intervalIntegral.integral_comp_mul_left diag ha.ne', smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr ha)]
  have h (x : ℝ) : |∫ u in (0:ℝ)..x, diag u| ≤ 1/(36*Real.sqrt 3) := by
    rw [diag_primitive]
    exact bernoulliPrimitive_bound ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have add := intervalIntegral.integral_add_adjacent_intervals
    (diag_local 0 (a*T)) (diag_local (a*T) (a*s))
  have hs : (∫ u in a*T..a*s, diag u) =
      (∫ u in (0:ℝ)..a*s, diag u) - ∫ u in (0:ℝ)..a*T, diag u := by linarith
  rw [hs]
  calc
    _ ≤ a⁻¹ * (1 / (36 * Real.sqrt 3) + |∫ u in (0:ℝ)..a*T, diag u|) :=
      mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h _) le_rfl))
        (inv_pos.mpr ha).le
    _ = _ := by rw [diag_primitive]

/-- At an integral starting phase, the Bernoulli primitive vanishes. -/
theorem diagonal_clip_integral_phase {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hp : ∃ k : ℤ, a * T = k) :
    |∫ u in Ioi T, centered a a 1 u / u ^ 2| ≤
      min ((a⁻¹ / (36 * Real.sqrt 3)) / T ^ 2) ((1 / 6) / T) := by
  obtain ⟨k, hk⟩ := hp
  simpa [hk, bernoulliPrimitive, div_eq_mul_inv] using diagonal_clip_phase ha hT

/-! ## The unweighted pair mean by two finite translation averages

The distribution identity is a finite telescoping computation. A Bézout
translation cycles the first row while leaving the second fixed. This gives
the same mean as Lemma 1 of the paper without a separate CRT enumeration.
-/

private lemma range_sum_real (n : ℕ) :
    (∑ k ∈ Finset.range n, (k:ℝ)) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma saw_distribution {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (∑ k ∈ Finset.range n, (Int.fract (x + (k:ℝ)/n) - 1/2)) =
      Int.fract ((n:ℝ)*x) - 1/2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let F : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range n, (Int.fract (t + (k:ℝ)/n) - 1/2)
  have hp : Function.Periodic F (1/(n:ℝ)) := by
    intro t
    let f : ℕ → ℝ := fun k => Int.fract (t+(k:ℝ)/n) - 1/2
    have hz : f n = f 0 := by
      simp [f, div_self hn'.ne', Int.fract_add_one]
    have he : F (t+1/(n:ℝ)) = ∑ k ∈ Finset.range n, f (k+1) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      push_cast
      rw [show t+1/(n:ℝ)+k/n = t+((k:ℝ)+1)/n by ring]
    rw [he]
    change (∑ k ∈ Finset.range n, f (k+1)) = ∑ k ∈ Finset.range n, f k
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_range_sub, hz, sub_self]
  let r := Int.fract ((n:ℝ)*x)
  have hr : r ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hx : r/n + ⌊(n:ℝ)*x⌋ • (1/(n:ℝ)) = x := by
    rw [zsmul_eq_mul]
    unfold r Int.fract
    field_simp
    <;> ring
  have hper := (hp.zsmul ⌊(n:ℝ)*x⌋) (r/n)
  rw [hx] at hper
  change F x = r-1/2
  rw [hper]
  have hcell (k : ℕ) (hk : k ∈ Finset.range n) :
      Int.fract (r/n + (k:ℝ)/n) - 1/2 = r/n + (k:ℝ)/n - 1/2 := by
    have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [Int.fract_eq_self.mpr ⟨add_nonneg (div_nonneg hr.1 hn'.le) (by positivity), by
      rw [← add_div, div_lt_one hn']
      linarith [hr.2]⟩]
  unfold F
  rw [Finset.sum_congr rfl hcell]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, range_sum_real]
  field_simp
  <;> ring

private lemma row_product_local (a b x y : ℝ) :
    IntervalIntegrable (fun t => row a t * row b t) volume x y := by
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((row_meas a).mul (row_meas b)).aestronglyMeasurable ((1/2)*(1/2)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (row_abs _ _) (row_abs _ _) (abs_nonneg _) (by norm_num)

private lemma collapse_row {a b L : ℝ} {m n : ℕ} (hn : 0 < n) (hcop : m.Coprime n)
    (ha : a*L = m) (hb : ∃ z : ℤ, b*L = (n:ℝ)*z) :
    (n:ℝ)*(∫ u in (0:ℝ)..L, row a u * row b u) =
      ∫ u in (0:ℝ)..L, row ((n:ℝ)*a) u * row b u := by
  obtain ⟨z, hz⟩ := hb
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let s := Nat.gcdA m n
  let t := Nat.gcdB m n
  have hbez : (m:ℝ)*s = 1-(n:ℝ)*t := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [show Nat.gcd m n = 1 from hcop] at h
    have h' : (1:ℝ) = (m:ℝ)*s + (n:ℝ)*t := by
      dsimp [s,t]
      exact_mod_cast h
    linarith
  let δ : ℕ → ℝ := fun i => (i:ℝ)*s*L/n
  have hδa (i : ℕ) : a*δ i = (i:ℝ)/n + ((-(i:ℤ)*t : ℤ) : ℝ) := by
    dsimp [δ]
    push_cast
    rw [show a*((i:ℝ)*s*L/n) = (i:ℝ)*(a*L*(s:ℝ))/n by ring, ha, hbez]
    field_simp
    <;> ring
  have hδb (i : ℕ) : b*δ i = (((i:ℤ)*s*z : ℤ) : ℝ) := by
    dsimp [δ]
    push_cast
    rw [show b*((i:ℝ)*s*L/n) = (i:ℝ)*(s:ℝ)*(b*L)/n by ring, hz]
    field_simp
    <;> ring
  let f := fun u => row a u * row b u
  have hp : Function.Periodic f L := by
    have pa : Function.Periodic (row a) L := row_period ⟨m, by simpa using ha⟩
    have pb : Function.Periodic (row b) L := row_period ⟨(n:ℤ)*z, by simpa using hz⟩
    intro u
    simp only [f, pa u, pb u]
  have hi (i : ℕ) : IntervalIntegrable (fun u => f (u+δ i)) volume 0 L := by
    rw [IntervalIntegrable.comp_add_right_iff]
    exact row_product_local a b _ _
  have shift (i : ℕ) : (∫ u in (0:ℝ)..L, f (u+δ i)) = ∫ u in (0:ℝ)..L, f u := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm L (δ i),
      hp.intervalIntegral_add_eq (δ i) 0, zero_add]
  have sum (u : ℝ) : (∑ i ∈ Finset.range n, f (u+δ i)) = row ((n:ℝ)*a) u * row b u := by
    have hstep (i : ℕ) : f (u+δ i) =
        (Int.fract (a*u + (i:ℝ)/n)-1/2)*row b u := by
      simp only [f, row, mul_add, hδa, hδb, ← add_assoc, Int.fract_add_intCast]
    simp only [hstep, ← Finset.sum_mul, saw_distribution hn, row, mul_assoc]
  calc
    _ = ∑ i ∈ Finset.range n, ∫ u in (0:ℝ)..L, f (u+δ i) := by
      simp_rw [shift]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, f]
    _ = ∫ u in (0:ℝ)..L, ∑ i ∈ Finset.range n, f (u+δ i) :=
      (intervalIntegral.integral_finsetSum (f := fun i u => f (u+δ i)) (fun i _ => hi i)).symm
    _ = _ := by simp_rw [sum]

private lemma row_square_mean {a L : ℝ} (ha : 0 < a) (hL : ∃ k : ℤ, a*L = k) :
    (∫ u in (0:ℝ)..L, row a u * row a u) = L/12 := by
  obtain ⟨k,hk⟩ := hL
  have h0 : (∫ u in (0:ℝ)..L, diag (a*u)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left diag ha.ne', mul_zero, hk, diag_primitive,
      Int.fract_intCast]
    simp [bernoulliPrimitive]
  have he : (fun u => diag (a*u)) = (fun u => row a u * row a u - 1/12) := by
    ext u
    simp only [diag, row, sq]
  rw [he, intervalIntegral.integral_sub (row_product_local a a 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h0
  linarith

/-- Koksma's identity at the common period L, in reduced integer frequencies.
No weighted or unweighted covariance hypothesis is required. -/
theorem centered_mean {a b L : ℝ} {m n : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hn : 0 < n) (hcop : m.Coprime n) (ham : a*L = m) (hbn : b*L = n) :
    (∫ u in (0:ℝ)..L, centered a b (1/((m:ℝ)*n)) u) = 0 := by
  have h1 := collapse_row (b := b) hn hcop ham ⟨1, by simpa using hbn⟩
  have h2 := collapse_row (b := (n:ℝ)*a) hm hcop.symm hbn
    ⟨(n:ℤ), by rw [mul_assoc, ham] <;> push_cast <;> ring⟩
  have eqab : (m:ℝ)*b = (n:ℝ)*a := by rw [← ham, ← hbn]; ring
  have h3 := row_square_mean (a := (n:ℝ)*a) (L := L) (by positivity)
    ⟨(n:ℤ)*m, by rw [mul_assoc, ham] <;> push_cast <;> ring⟩
  rw [eqab, h3] at h2
  have hswap : (fun u => row b u * row ((n:ℝ)*a) u) =
      (fun u => row ((n:ℝ)*a) u * row b u) := by funext u; exact mul_comm _ _
  rw [hswap, ← h1] at h2
  unfold centered
  rw [intervalIntegral.integral_sub (row_product_local a b 0 L) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have hmn : (m:ℝ)*n ≠ 0 := by positivity
  apply mul_left_cancel₀ hmn
  rw [mul_zero, mul_sub, mul_assoc (m:ℝ) (n:ℝ), h2]
  field_simp
  <;> ring

/--
info: 'RiemannResearch.Analysis.SawtoothPairTail.centered_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_mean

/--
info: 'RiemannResearch.Analysis.SawtoothPairTail.diagonal_clip_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_clip_phase

/--
info: 'RiemannResearch.Analysis.SawtoothPairTail.diagonal_clip_integral_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_clip_integral_phase

/--
info: 'RiemannResearch.Analysis.SawtoothPairTail.pair_clip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_clip

end RiemannResearch.Analysis.SawtoothPairTail

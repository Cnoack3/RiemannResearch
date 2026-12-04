import RiemannResearch.Analysis.PrimePhaseDirectedPassage

/-! # Exact unequal-duration calibration of a prime-passage field

Apply a common Brownian time dilation to every finite prime row, and then
optimize its passage. The identity is pathwise for this dilated array. The
replacement of a separately constructed random array by this dilation requires
its own comparison in law. The row-rounding bounds keep the shared physical
clock, including the deterministic tilt in the two endpoints.
-/

noncomputable section

open Set
namespace RiemannResearch.Analysis.PrimePhasePassage.UnequalClock

/-- A common time dilation commutes with maximization, including coincident endpoints. -/
theorem passage_dilate {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ → ℝ)
    (hw : ∀ j, Continuous (w j)) (D a b : ℝ) :
    passage (fun j t => Real.sqrt D * w j (t / D)) a b =
      Real.sqrt D * passage w (a / D) (b / D) := by
  have hscore (s : Fin (N + 1) → unitInterval) :
      score (fun j t => Real.sqrt D * w j (t / D)) a b s =
        Real.sqrt D * score w (a / D) (b / D) s := by
    have htime (v : unitInterval) : cutTime a b v / D = cutTime (a / D) (b / D) v := by
      unfold cutTime
      ring
    simp only [score, htime, ← mul_sub, Finset.mul_sum]
  obtain ⟨s, hs, es, ms⟩ := exists_max_score hN w hw (a / D) (b / D)
  obtain ⟨t, ht, et, mt⟩ := exists_max_score hN
    (fun j t => Real.sqrt D * w j (t / D))
    (fun j => continuous_const.mul ((hw j).comp (continuous_id.div_const D))) a b
  rw [et, es, hscore]
  apply le_antisymm (mul_le_mul_of_nonneg_left (ms t ht) (Real.sqrt_nonneg _))
  simpa only [hscore] using mt s hs

/-- Sum of the independently rounded row counts for three slabs. -/
def totalRows (n : ℕ) (a b c : ℝ) : ℕ :=
  ⌊a * n⌋₊ + ⌊b * n⌋₊ + ⌊c * n⌋₊

theorem total_deficit (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)*(n:ℝ) - totalRows n a b c ∈ Ico (0:ℝ) 3 := by
  have aux (x : ℝ) (hx : 0 ≤ x) :
      (⌊x * n⌋₊ : ℝ) ≤ x * n ∧ x * n < (⌊x * n⌋₊ : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩
  obtain ⟨a₁,a₂⟩ := aux a ha
  obtain ⟨b₁,b₂⟩ := aux b hb
  obtain ⟨c₁,c₂⟩ := aux c hc
  simp only [totalRows, Nat.cast_add, mem_Ico]
  constructor <;> linarith

private theorem sixth_facts {z : ℝ} (hz : 0 < z) :
    (z ^ (1/6:ℝ)) ^ 3 = Real.sqrt z ∧ (z ^ (1/6:ℝ)) ^ 6 = z ∧
    z ^ (-1/3:ℝ) = ((z ^ (1/6:ℝ)) ^ 2)⁻¹ := by
  have p (k : ℕ) : (z ^ (1/6:ℝ)) ^ k = z ^ ((1/6:ℝ) * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  constructor
  · rw [p, Real.sqrt_eq_rpow]
    norm_num
  constructor
  · rw [p]
    norm_num
  · rw [p, ← Real.rpow_neg hz.le]
    norm_num

/-- Exact finite physical-edge identity, for a single ordinate, any mesh, and
either repository row order. With s=n^(1/6), S=N^(1/6), the multiplier of
both endpoints is q=S²/(D s²), the height multiplier is s√D/S, and the same
relative square-root deficit controls both signed centering corrections. -/
theorem prime_edge_scale (n N m : ℕ) (hn : 0 < n) (hN : 0 < N)
    {D : ℝ} (hD : 0 < D) (γ x y : ℝ) (order : RowOrder) :
    let s := (n:ℝ) ^ (1/6:ℝ)
    let S := (N:ℝ) ^ (1/6:ℝ)
    let q := S^2 / (D * s^2)
    let r := (N:ℝ) / (D * n)
    s * (passage (fun j : Fin N => fun t =>
        Real.sqrt D * primeRow m γ (order.index j) (t / D))
        (2*x*(n:ℝ)^(-1/3:ℝ)) (D+2*y*(n:ℝ)^(-1/3:ℝ)) -
        2*D*Real.sqrt n - 2*(y-x)*s) =
      (s * Real.sqrt D / S) * edgeField N m γ (q*x) (q*y) order +
        2*D*s^4*(Real.sqrt r-1) + 2*s^2*(Real.sqrt r-1)*(y-x) := by
  let s := (n:ℝ) ^ (1/6:ℝ)
  let S := (N:ℝ) ^ (1/6:ℝ)
  let q := S^2 / (D*s^2)
  let h := Real.sqrt D
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < s := Real.rpow_pos_of_pos hn' _
  have hS : 0 < S := Real.rpow_pos_of_pos hN' _
  have hh : 0 < h := Real.sqrt_pos.2 hD
  have hh2 : h^2 = D := Real.sq_sqrt hD.le
  obtain ⟨hs3, hs6, hsx⟩ := sixth_facts hn'
  obtain ⟨hS3, hS6, hSx⟩ := sixth_facts hN'
  change s^3 = _ at hs3
  change S^3 = _ at hS3
  change s^6 = _ at hs6
  change S^6 = _ at hS6
  change _ = (s^2)⁻¹ at hsx
  change _ = (S^2)⁻¹ at hSx
  have hr : Real.sqrt ((N:ℝ)/(D*n)) = S^3 / (h*s^3) := by
    rw [Real.sqrt_div hN'.le, Real.sqrt_mul hD.le, ← hs3, ← hS3]
  have hleft : 2*x*(n:ℝ)^(-1/3:ℝ)/D = 2*(q*x)*(N:ℝ)^(-1/3:ℝ) := by
    rw [hsx, hSx]; dsimp [q]; field_simp <;> ring
  have hright : (D+2*y*(n:ℝ)^(-1/3:ℝ))/D = 1+2*(q*y)*(N:ℝ)^(-1/3:ℝ) := by
    rw [hsx, hSx]; dsimp [q]; field_simp <;> ring
  change s * (_ - 2*D*Real.sqrt n - 2*(y-x)*s) =
    (s*h/S)*edgeField N m γ (q*x) (q*y) order +
    2*D*s^4*(Real.sqrt ((N:ℝ)/(D*n))-1)+2*s^2*(Real.sqrt ((N:ℝ)/(D*n))-1)*(y-x)
  rw [passage_dilate hN _ (fun j => by unfold primeRow; fun_prop) D,
    hleft, hright, edgeField, hr, ← hs3, ← hS3]
  generalize passage _ _ _ = P
  change s*(h*P-2*D*s^3-2*(y-x)*s) =
    (s*h/S)*(S*(P-2*S^3-2*(q*y-q*x)*S)) +
    2*D*s^4*(S^3/(h*s^3)-1) + 2*s^2*(S^3/(h*s^3)-1)*(y-x)
  dsimp [q]
  rw [← hh2]
  field_simp
  <;> ring

/-- Rationalization exposes the exact common error. The bounds apply to each
of the three independently rounded durations, including zero-sized slabs. -/
theorem rounding_bounds {D n N : ℝ} (hD : 0 < D) (hn : 0 < n) (hN : 0 ≤ N)
    (hdef : D * n - N ∈ Ico (0 : ℝ) 3) :
    let r := N/(D*n)
    let s := n^(1/6:ℝ)
    1-Real.sqrt r = (D*n-N)/(D*n*(1+Real.sqrt r)) ∧
    |2*D*s^4*(Real.sqrt r-1)| ≤ 6/s^2 ∧
    |2*s^2*(Real.sqrt r-1)| ≤ 6/(D*s^4) := by
  let r := N/(D*n)
  let s := n^(1/6:ℝ)
  have hr : 0 ≤ r := div_nonneg hN (mul_pos hD hn).le
  have hr₁ : r ≤ 1 := (div_le_one (mul_pos hD hn)).2 (by linarith [hdef.1])
  have hs : 0 < s := Real.rpow_pos_of_pos hn _
  have hs6 : s^6 = n := (sixth_facts hn).2.1
  have hh := Real.sqrt_nonneg r
  have hh₁ : Real.sqrt r ≤ 1 := by nlinarith [Real.sq_sqrt hr]
  have he : 1-Real.sqrt r = (D*n-N)/(D*n*(1+Real.sqrt r)) := by
    apply (eq_div_iff (by positivity : D*n*(1+Real.sqrt r) ≠ 0)).2
    have hR : (Real.sqrt r)^2*(D*n) = N := by
      rw [Real.sq_sqrt hr]; dsimp [r]; field_simp
    nlinarith only [hR]
  change 1-Real.sqrt r = _ ∧ |2*D*s^4*(Real.sqrt r-1)| ≤ _ ∧
    |2*s^2*(Real.sqrt r-1)| ≤ _
  refine ⟨he, ?_⟩
  have hbd : 1-Real.sqrt r ≤ 3/(D*n) := by
    rw [he, div_le_div_iff₀ (by positivity) (mul_pos hD hn)]
    have h' := mul_le_mul_of_nonneg_right hdef.2.le (mul_pos hD hn).le
    nlinarith only [h', mul_nonneg (mul_pos hD hn).le hh]
  rw [← hs6] at hbd
  have hb := (le_div_iff₀ (by positivity)).1 hbd
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh₁)),
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hh₁))]
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hb]
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hb]

end RiemannResearch.Analysis.PrimePhasePassage.UnequalClock

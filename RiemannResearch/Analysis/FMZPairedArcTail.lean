import RiemannResearch.Analysis.FMZDyadicArcCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pair consecutive odd modes before bounding the tail of the wider Prime Atlas
filter. The numerical series bound needs no hypothesis on prime correlations.
-/
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.FMZArcMargin

theorem paired_sines (x y : ℝ) (h : y - x = 2 * base 19 100) :
    sin x ^ 4 + sin y ^ 4 ≤ 1031/1000 := by
  let c := cos (y - x)
  let z := cos (y + x)
  have hc : c^2 ≤ 361/2500 := by
    have e : c = sin (3*π/25) := by
      unfold c
      rw [h, ← Real.sin_pi_div_two_sub]
      congr 1
      unfold base
      norm_num
      <;> ring
    have hu : |c| ≤ 19/50 := by
      rw [e]
      refine (Real.abs_sin_le_abs (x := 3*π/25)).trans ?_
      rw [abs_of_pos (by positivity)]
      linarith [piBounds.2]
    nlinarith [sq_abs c, pow_le_pow_left₀ (abs_nonneg c) hu 2]
  have he : sin x ^ 4 + sin y ^ 4 =
      1 - c^2/2 - c*z + (c^2-1/2)*z^2 := by
    have hs : sin x ^ 2 + sin y ^ 2 = 1 - c*z := by
      unfold c z
      rw [cos_sub, cos_add]
      rw [show (cos y * cos x + sin y * sin x) * (cos y * cos x - sin y * sin x) =
          cos y ^ 2 * cos x ^ 2 - sin y ^ 2 * sin x ^ 2 by ring,
        cos_sq', cos_sq']
      ring
    have hm : sin x * sin y = (c-z)/2 := by
      unfold c z
      rw [cos_sub, cos_add]
      ring
    calc
      _ = (sin x ^ 2 + sin y ^ 2)^2 - 2*(sin x * sin y)^2 := by ring
      _ = _ := by rw [hs, hm]; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg z), sq_nonneg (7*z+10*c),
    sq_nonneg z, sq_nonneg c]

theorem arithmetic_floor (n : ℕ) :
    1 / (2*(n:ℝ)+5)^2 ≤ arithmetic n := by
  let f : ℕ → ℝ := fun p => ((p:ℝ)-1)/((p:ℝ)-2)
  have hprod (l : List ℕ) (hl : ∀ p ∈ l, 3 ≤ p) : 1 ≤ (l.map f).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons]
      have hp : (3:ℝ) ≤ p := by exact_mod_cast hl p (by simp)
      have hf : 1 ≤ f p := (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
      exact one_le_mul_of_one_le_of_one_le hf (ih (fun q hq => hl q (by simp [hq])))
  have he : 2*(n:ℝ)+5 = ((2*n+5:ℕ):ℝ) := by push_cast; rfl
  rw [he]
  exact div_le_div_of_nonneg_right (hprod (factors (n+2) (2*n+5)) (fun p hp =>
    ((sieve_spec _ p).mp (List.mem_filter.mp hp).1).2.1)) (sq_nonneg _)

def saved (n : ℕ) := arithmetic n - arithmetic n * retained 19 100 n

theorem saving_pair (n : ℕ) :
    969/1000 / (2*(n:ℝ)+7)^2 ≤ saved n + saved (n+1) := by
  let x (i : ℕ) := base 19 100 * ((rowAt i).1 : ℝ)
  have hxy : x (n+1) - x n = 2 * base 19 100 := by
    simp [x,rowAt]
    <;> ring
  have hr (i : ℕ) : retained 19 100 i ≤ sin (x i)^4 :=
    mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have hs : 969/1000 ≤ (1-retained 19 100 n) + (1-retained 19 100 (n+1)) := by
    linarith [paired_sines _ _ hxy, hr n, hr (n+1)]
  have h₁ : 1 / (2*(n:ℝ)+7)^2 ≤ arithmetic n :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+5 ≤ 2*n+7 by linarith) 2)).trans
      (arithmetic_floor n)
  have h₂ : 1 / (2*(n:ℝ)+7)^2 ≤ arithmetic (n+1) := by
    convert arithmetic_floor (n+1) using 2
    push_cast
    <;> ring
  rw [div_eq_mul_one_div (969/1000 : ℝ)]
  unfold saved
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (2*(n:ℝ)+7)^2),
    mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (retained_bounds 19 100 n).2),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (retained_bounds 19 100 (n+1)).2)]

theorem tail_credit (m : ℕ) :
    969/4000 * (1/(1031/10) - 1/(1031/10+4*(m:ℝ))) ≤ ∑ i ∈ range (2*m), saved (49+i) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ]
    have hp := saving_pair (49+2*m)
    have he : 2*((49+2*m:ℕ):ℝ)+7 = 105+4*(m:ℝ) := by push_cast; ring
    rw [he] at hp
    have ht : 969/4000 * (1/(1031/10+4*(m:ℝ)) - 1/(1031/10+4*(m+1:ℝ))) ≤
        969/1000 / (105+4*(m:ℝ))^2 := by
      field_simp
      <;> linarith
    push_cast
    rw [← Nat.add_assoc 49]
    linarith


theorem paired_penalty : penalty 19 100 + 231/100000 ≤ loss 19 100 := by
  have hg : ∀ n, 0 ≤ arithmetic n := fun n => W_pos _ _
  have hs := summable_of_sum_range_le hg partial_estimate
  have he := Real.tsum_le_of_sum_range_le hg partial_estimate
  have hp (n : ℕ) (h : n < 49) : arithmetic n = weight (rowAt n) := by
    unfold arithmetic
    rw [← stable (2*n+5) (n+2) (by omega) (by omega) 50 (by omega)]
    unfold W
    rw [show factors 50 (2*n+5) = (rowAt n).2 from prefix_factors ⟨n,h⟩]
    rfl
  have hR : Summable (fun n => arithmetic n * retained 19 100 n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hg n) (retained_bounds 19 100 n).1)
      (fun n => mul_le_of_le_one_right (hg n) (retained_bounds 19 100 n).2) hs
  have hterm (n : ℕ) (hn : n ∈ Finset.range 49) :
      term 19 100 (rowAt n) ≤ arithmetic n - arithmetic n * retained 19 100 n := by
    have hn' := Finset.mem_range.mp hn
    let j := (rowAt n).1
    have hsin := folded 19 100 j (by decide) (small19 ⟨n,hn'⟩)
    have hj : (5:ℝ) ≤ j := by simp [j,rowAt]
    have hc : 0 ≤ 1 - 9/(j:ℝ)^2 :=
      sub_nonneg.mpr ((div_le_iff₀ (by nlinarith : 0 < (j:ℝ)^2)).mpr (by nlinarith))
    have h4 : sin (base 19 100 * j)^4 ≤ envelope 19 100 j ^ 4 := by
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ sin (base 19 100 * j)^4 by positivity), one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) hsin 4
    rw [← mul_one_sub]
    change weight (rowAt n) * _ ≤ _
    rw [← hp n hn']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left h4 hc) _) (hg n)
  have hhead : total 19 100 ≤ ∑ i ∈ range 49, saved i := by
    rw [total_as_sum]
    exact sum_le_sum hterm
  have hf (m : ℕ) :
      total 19 100 + 969/4000 * (1/(1031/10) - 1/(1031/10+4*(m:ℝ))) ≤
        (∑' i, arithmetic i) - ∑' i, arithmetic i * retained 19 100 i := by
    rw [← hs.tsum_sub hR]
    have hsav : Summable saved := hs.sub hR
    refine le_trans ?_ (hsav.sum_le_tsum (range (49+2*m)) (fun i _ =>
      sub_nonneg.mpr (mul_le_of_le_one_right (hg i) (retained_bounds 19 100 i).2)))
    rw [sum_range_add]
    exact add_le_add hhead (tail_credit m)
  have htail := hf 100000
  norm_num at htail
  let u : ℝ := 333/106*19/100
  have hu : 0 < u := by unfold u; norm_num
  have hlo : u ≤ base 19 100 := by
    unfold u base
    norm_num
    linarith [piBounds.1]
  have hn : 0 ≤ ∑' n, arithmetic n * retained 19 100 n :=
    tsum_nonneg fun n => mul_nonneg (hg n) (retained_bounds 19 100 n).1
  unfold penalty loss
  refine le_trans (add_le_add (div_le_div_of_nonneg_left hn
    (by positivity : 0 < 8 * u^4) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.le hlo 4) (by norm_num))) le_rfl) ?_
  unfold u
  norm_num
  linarith [euler_upper]

theorem paired_caps :
    penalty 19 100 < 4393/100000 ∧ 73881/100000 < constantTerm 19 100 arithmetic := by
  have h := (arithmetic_bounds (by decide) (by decide) (by decide) small19).1
  have he : constantTerm 19 100 arithmetic = mainGain 19 100 - penalty 19 100 := rfl
  constructor <;> linarith [paired_penalty, wider_numbers.2, margin19]

theorem paired_every_block {s : ℕ → ℕ → ℝ} {d b : ℕ → ℝ}
    {twins major minor : ℕ → ℝ}
    (hd : HasSum d (penalty 19 100)) (hb : Summable b)
    (hs : ∀ k, Summable (s k))
    (hfixed : ∀ n, Tendsto (fun k => max (s k n - 24 / 7 * d n) 0) atTop (𝓝 0))
    (hdom : ∀ᶠ k in atTop, ∀ n, max (s k n - 24 / 7 * d n) 0 ≤ b n)
    (ht : ∀ k, 0 ≤ twins k)
    (hbal : ∀ k, minor k + major k = mainGain 19 100 * twins k - ∑' n, s k n)
    (hm : Tendsto major atTop (𝓝 (mainGain 19 100 - penalty 19 100))) :
    ∀ᶠ k in atTop, -89304/100000 < minor k := by
  have hc := cumulative_upper (κ := 24/7) hd hb hs hfixed hdom
    (show (0:ℝ) < 1/1000000 by norm_num)
  have hu : ∀ᶠ i in atTop, major i < mainGain 19 100 - penalty 19 100 + 1/1000000 :=
    hm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hc, hu] with i hi hmaj
  have ha : 0 ≤ mainGain 19 100 := by unfold mainGain; positivity
  linarith [hbal i, mul_nonneg ha (ht i), wider_caps.1, paired_caps.1]


theorem wider_twin_price {twins cost major minor : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ twins k) (hc : ∀ k, 0 ≤ cost k)
    (hbal : ∀ k, minor k + major k = mainGain 19 100 * twins k - cost k)
    (hm : Tendsto major atTop (𝓝 (constantTerm 19 100 arithmetic)))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, -7365/10000 - ε ≤ minor k) :
    ∃ᶠ k in atTop, 293/100000 < twins k := by
  apply ((hs (1/1000000) (by norm_num)).and_eventually
    (hm.eventually (lt_mem_nhds paired_caps.2))).mono
  intro k hk
  have hm' : 73881/100000 < major k := hk.2
  linarith [hk.1, hc k, hbal k, mul_le_mul_of_nonneg_right wider_caps.1.le (ht k)]

end RiemannResearch.Analysis.FMZArcMargin

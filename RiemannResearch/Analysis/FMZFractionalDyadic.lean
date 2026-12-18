import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FourierBoxTranslation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Direct logarithmically weighted cube estimates

Source: user-provided endpoint argument, 17 December 2026. All estimates
are uniform on finite subsums. The cube hypotheses apply to arbitrary
nonnegative rows, including translated-line estimates.
-/

noncomputable section
open Filter RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open FMZCriticalSobolev FMZQuantitativeEndpoint
variable {d : ℕ}

def fmzWeight (e b : ℝ) (k : Mode d) : ℝ :=
  (1 + ‖k‖)^((d : ℝ) + e) * (Real.log (2 + (1 + ‖k‖))) ^ (2 * b)

theorem fmzWeight_pos (e b : ℝ) (k : Mode d) : 0 < fmzWeight e b k := by
  have hl := Real.log_pos (show 1 < 2 + (1 + ‖k‖) by linarith [norm_nonneg k])
  unfold fmzWeight
  positivity

theorem fmzWeight_base (e : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : Mode d) :
    (1 + ‖k‖)^((d : ℝ) + e) ≤ fmzWeight e b k := by
  have hl : 1 ≤ Real.log (2+(1 + ‖k‖)) :=
    (show 1 ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg k]))
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by linarith))

theorem real_cube_count {R : ℝ} (hR : 1 ≤ R) (t : Finset (Mode d))
    (ht : ∀ k ∈ t, ‖k‖ ≤ R) : (t.card:ℝ) ≤ 3^d * R^d := by
  have hs : t ⊆ latticeCube d ⌊R⌋₊ := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := (norm_le_pi_norm k i).trans (ht k hk)
    rw [Int.norm_eq_abs] at h
    have ha : (k i).natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using h)
    apply Finset.mem_Icc.mpr
    omega
  have h := Finset.card_le_card hs
  rw [latticeCube_card] at h
  have hc : (t.card:ℝ) ≤ (2*(⌊R⌋₊:ℝ)+1)^d := by exact_mod_cast h
  rw [← mul_pow]
  exact hc.trans (pow_le_pow_left₀ (by positivity)
    (by linarith [Nat.floor_le (zero_le_one.trans hR)]) _)

private theorem dyadic_head_aux {P g K : ℝ} (hp : 0 ≤ P) (hg : 1 ≤ g) (hK : 0 ≤ K)
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    ∀ H : ℝ, 0 < H → H ≤ (2:ℝ)^n →
    (∀ R : ℝ, 1 ≤ R → R ≤ H → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^P * R^g) →
    ∀ s : Finset (Mode d), (∀ k ∈ s, 1 + ‖k‖ ≤ H) →
      ∑ k ∈ s, f k / (1 + ‖k‖)^P ≤ 2 * (2:ℝ)^P * K * H^g := by
  induction n with
  | zero =>
    intro H hH hu hc s hs
    by_cases h : 1 ≤ H
    · have hh : H = 1 := le_antisymm (by simpa using hu) h
      subst H
      have hb := hc 1 le_rfl le_rfl s (fun k hk => by linarith [hs k hk])
      simp only [Real.one_rpow,mul_one] at hb ⊢
      refine (Finset.sum_le_sum (fun k _ => div_le_self (hf k) (Real.one_le_rpow
        (show 1 ≤ 1 + ‖k‖ by simp) hp))).trans (hb.trans ?_)
      exact le_mul_of_one_le_left hK
        (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow (by norm_num) hp))
    · rw [Finset.eq_empty_iff_forall_notMem.mpr (show ∀ k, k ∉ s from fun k hk =>
        h (by linarith [hs k hk,norm_nonneg k])), Finset.sum_empty]
      positivity
  | succ n ih =>
    intro H hH hu hc s hs
    by_cases h : 1 ≤ H
    · let p := fun k : Mode d => 1 + ‖k‖ ≤ H/2
      rw [pow_succ] at hu
      have ht := ih (H/2) (by positivity) (by linarith)
        (fun R hR hr => hc R hR (by linarith)) (s.filter p)
        (fun _ hk => (Finset.mem_filter.mp hk).2)
      let u := s.filter (fun k => ¬p k)
      have hh : (∑ k ∈ u, f k / (1 + ‖k‖)^P) ≤ 2^P * K * H^g := by
        calc
          _ ≤ (∑ k ∈ u, f k) / (H/2)^P := by
            rw [Finset.sum_div]
            exact Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_left (hf _) (by positivity)
              (Real.rpow_le_rpow (by positivity) (le_of_not_ge (Finset.mem_filter.mp hk).2) hp)
          _ ≤ (K * H^P * H^g) / (H/2)^P :=
            div_le_div_of_nonneg_right (hc H h le_rfl u (fun k hk => by
              linarith [hs k (Finset.mem_filter.mp hk).1])) (by positivity)
          _ = _ := by rw [Real.div_rpow hH.le (by norm_num)]; field_simp
      have ht' : (H/2)^g ≤ H^g/2 := by
        rw [Real.div_rpow hH.le (by norm_num)]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg)
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      refine (add_le_add ht hh).trans ?_
      linarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*(2:ℝ)^P*K)]
    · rw [Finset.eq_empty_iff_forall_notMem.mpr (show ∀ k, k ∉ s from fun k hk =>
        h (by linarith [hs k hk,norm_nonneg k])), Finset.sum_empty]
      positivity

theorem dyadic_head_power {P g K H : ℝ} (hp : 0 ≤ P) (hg : 1 ≤ g) (hK : 0 ≤ K)
    (hH : 1 ≤ H) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hc : ∀ R : ℝ, 1 ≤ R → R ≤ H → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^P * R^g)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 1 + ‖k‖ ≤ H) :
    ∑ k ∈ s, f k / (1 + ‖k‖)^P ≤ 2 * (2:ℝ)^P * K * H^g := by
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop H |>.exists
  exact dyadic_head_aux hp hg hK f hf n H (zero_lt_one.trans_le hH) hn hc s hs

private theorem dyadic_tail_aux {e K : ℝ} (he : 1 ≤ e) (hK : 0 ≤ K)
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    ∀ H : ℝ, 1 ≤ H →
    (∀ R : ℝ, H ≤ R → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^d) →
    ∀ s : Finset (Mode d), (∀ k ∈ s, H < 1 + ‖k‖) →
      (∀ k ∈ s, 1 + ‖k‖ ≤ (2:ℝ)^n * H) →
      ∑ k ∈ s, f k / (1 + ‖k‖)^((d : ℝ)+e) ≤ 2 * (2:ℝ)^d * K / H^e := by
  induction n with
  | zero =>
    intro H hH hc s hlo hhi
    rw [Finset.eq_empty_iff_forall_notMem.mpr (show ∀ k, k ∉ s from fun k hk =>
      (not_lt_of_ge (by simpa using hhi k hk)) (hlo k hk)), Finset.sum_empty]
    have := zero_lt_one.trans_le hH
    positivity
  | succ n ih =>
    intro H hH hc s hlo hhi
    let p := fun k : Mode d => 1 + ‖k‖ ≤ 2*H
    have hH0 := zero_lt_one.trans_le hH
    have ht := ih (2*H) (by linarith) (fun R hr => hc R (by linarith))
      (s.filter (fun k => ¬p k)) (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
      (fun k hk => by simpa only [pow_succ, mul_assoc] using hhi k (Finset.mem_filter.mp hk).1)
    let u := s.filter p
    have hh : (∑ k ∈ u, f k / (1 + ‖k‖)^((d : ℝ)+e)) ≤ 2^d * K / H^e := by
      calc
        _ ≤ (∑ k ∈ u, f k) / H^((d : ℝ)+e) := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun k hk => div_le_div_of_nonneg_left (hf k) (by positivity)
            (Real.rpow_le_rpow hH0.le (hlo k (Finset.mem_filter.mp hk).1).le
              (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
        _ ≤ K * (2*H)^d / H^((d : ℝ)+e) :=
          div_le_div_of_nonneg_right (hc (2*H) (by linarith) u (fun k hk => by
            have hk' : 1 + ‖k‖ ≤ 2*H := (Finset.mem_filter.mp hk).2
            linarith)) (by positivity)
        _ = _ := by rw [Real.rpow_add hH0, Real.rpow_natCast, mul_pow]; field_simp
    have ht' : 2 * (2:ℝ)^d * K / (2*H)^e ≤ 2^d * K / H^e := by
      rw [Real.mul_rpow (by norm_num) hH0.le]
      have h2 : (2:ℝ) ≤ 2^e := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right h2 (show 0 ≤ H^e by positivity))).trans_eq (by ring)
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    exact (add_le_add hh (ht.trans ht')).trans_eq (by ring)

theorem dyadic_tail_power {e K H : ℝ} (he : 1 ≤ e) (hK : 0 ≤ K) (hH : 1 ≤ H)
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hc : ∀ R : ℝ, H ≤ R → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^d) (s : Finset (Mode d)) (hs : ∀ k ∈ s, H < 1 + ‖k‖) :
    ∑ k ∈ s, f k / (1 + ‖k‖)^((d : ℝ)+e) ≤ 2 * (2:ℝ)^d * K / H^e := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
    (zero_lt_one.trans_le hH)
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop (∑ k ∈ s, (1 + ‖k‖))).exists
  exact dyadic_tail_aux he hK f hf n H hH hc s hs (fun k hk =>
    (Finset.single_le_sum (fun i _ => by positivity) hk).trans hn)

/-- Weighted version of dyadic head summation. Split once at the square
root to retain the full logarithm, even for very large fixed b. -/
theorem dyadic_log_head {e b g K H : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b)
    (hg : 1 ≤ g) (hK : 0 ≤ K) (hH : 1 < H)
    (hlog : (Real.log H) ^ (2 * b) ≤ Real.sqrt H)
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hc : ∀ R : ℝ, 1 ≤ R → R ≤ H → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^((d : ℝ)+e) * R^g)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 1 + ‖k‖ ≤ H) :
    ∑ k ∈ s, f k / fmzWeight e b k ≤
      (1 + (2:ℝ) ^ (2 * b)) * (2 * 2^((d : ℝ)+e) * K * H^g) / (Real.log H) ^ (2 * b) := by
  let P := (d : ℝ)+e
  let p := fun k : Mode d => 1 + ‖k‖ ≤ Real.sqrt H
  have hH0 := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  have hp : 0 ≤ P := by unfold P; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hu : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH.le
  have hur : Real.sqrt H ≤ H := by nlinarith [Real.sq_sqrt hH0.le]
  let A := 2 * (2:ℝ)^P * K
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hlow : (∑ k ∈ s.filter p, f k / fmzWeight e b k) * (Real.log H) ^ (2 * b) ≤
      A * H^g := by
    have h := dyadic_head_power hp hg hK hu f hf (fun R hr h => hc R hr (h.trans hur))
      (s.filter p) (fun k hk => (Finset.mem_filter.mp hk).2)
    have hu' : (Real.log H) ^ (2 * b) ≤ (Real.sqrt H)^g :=
      hlog.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hu hg)
    refine (mul_le_mul ((Finset.sum_le_sum (fun k _ => div_le_div_of_nonneg_left (hf k)
      (by positivity) (fmzWeight_base e hb k))).trans h) hu' (by positivity)
        (by positivity)).trans_eq ?_
    unfold A
    rw [mul_assoc,← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.mul_self_sqrt hH0.le]
  have hhigh : (∑ k ∈ s.filter (fun k => ¬ p k), f k / fmzWeight e b k) *
      (Real.log H) ^ (2 * b) ≤ (2:ℝ) ^ (2 * b) * (A * H^g) := by
    let u := s.filter (fun k => ¬ p k)
    have h := dyadic_head_power hp hg hK hH.le f hf hc u
      (fun k hk => hs k (Finset.mem_filter.mp hk).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ) ^ (2 * b)))
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hr := le_of_not_ge (show ¬ 1 + ‖k‖ ≤ Real.sqrt H from (Finset.mem_filter.mp hk).2)
    have hx : 0 < Real.log (2 + (1 + ‖k‖)) := Real.log_pos (by linarith)
    have hz : Real.log H ≤ 2 * Real.log (2 + (1 + ‖k‖)) := by
      have hh := Real.log_le_log hH0 (show H ≤ (2+(1 + ‖k‖))^2 by
        nlinarith [Real.sq_sqrt hH0.le,Real.sqrt_nonneg H])
      simpa using hh
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hl.le hz (by linarith : 0 ≤ 2*b)) (div_nonneg (hf k)
        (fmzWeight_pos e b k).le)).trans_eq ?_
    unfold fmzWeight P
    rw [Real.mul_rpow (by norm_num) hx.le]
    field_simp
  rw [le_div_iff₀ (by positivity), ← Finset.sum_filter_add_sum_filter_not s p,add_mul]
  exact (add_le_add hlow hhigh).trans_eq (by unfold A P; ring)

theorem dyadic_log_tail {e b K H : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hH : 1 < H)
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hc : ∀ R : ℝ, H ≤ R → ∀ t : Finset (Mode d), (∀ k ∈ t, ‖k‖ ≤ R) →
      ∑ k ∈ t, f k ≤ K * R^d) (s : Finset (Mode d)) (hs : ∀ k ∈ s, H < 1 + ‖k‖) :
    ∑ k ∈ s, f k / fmzWeight e b k ≤
      2 * (2:ℝ)^d * K / H^e / (Real.log H) ^ (2 * b) := by
  have hl := Real.log_pos hH
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (dyadic_tail_power he hK hH.le f hf hc s hs) (by positivity))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro k hk
  rw [fmzWeight, ← div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (hf k) (by positivity)) (by positivity)
    (Real.rpow_le_rpow hl.le (Real.log_le_log (zero_lt_one.trans hH)
      (by linarith [hs k hk])) (by linarith))

/-- Direct inverse-weight tail. The estimate holds for every finite subfamily. -/
theorem inverse_fmz_tail {e b H : ℝ} (he : 1 ≤ e) (hb : 0 ≤ b) (hH : 1 < H)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, H < 1 + ‖k‖) :
    ∑ k ∈ s, (fmzWeight e b k)⁻¹ ≤
      2 * (2:ℝ)^d * 3^d / H^e / (Real.log H) ^ (2 * b) := by
  simpa only [one_div] using dyadic_log_tail he hb (by positivity : 0 ≤ (3:ℝ)^d)
    hH (fun _ : Mode d => 1) (fun _ => zero_le_one)
    (fun R h t ht => by simpa using real_cube_count (hH.le.trans h) t ht) s hs

/-- The squared quadratic multiplier. At e = 3/2 the head power is 5/2. -/
theorem quadratic_fmz_head {e b H : ℝ} (he : 1 ≤ e) (he' : e ≤ 3)
    (hb : 0 ≤ b) (hH : 1 < H) (hl : (Real.log H) ^ (2 * b) ≤ Real.sqrt H)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, 1 + ‖k‖ ≤ H) :
    ∑ k ∈ s, (1 + ‖k‖)^4 / fmzWeight e b k ≤
      (1 + (2:ℝ) ^ (2 * b)) * (2 * 2^((d : ℝ)+e) * (3^d * 16) * H^(4-e)) /
        (Real.log H) ^ (2 * b) := by
  apply dyadic_log_head he hb (by linarith) (by positivity) hH hl _
    (fun _ => by positivity) _ s hs
  intro R hr _ t ht
  have hr0 := zero_lt_one.trans_le hr
  calc
    _ ≤ ∑ _k ∈ t, (2*R)^4 := Finset.sum_le_sum fun k hk =>
      pow_le_pow_left₀ (by positivity) (by linarith [ht k hk]) _
    _ = (t.card:ℝ) * (2*R)^4 := by simp
    _ ≤ 3^d * R^d * (2*R)^4 :=
      mul_le_mul_of_nonneg_right (real_cube_count hr t ht) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hr0,Real.rpow_natCast,Real.rpow_sub hr0,Real.rpow_ofNat]
      field_simp
      ring

/-- Count shifted centers once for every shift in an active coordinate. -/
theorem translated_cube_sum (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    (i : Fin d) {R U B : ℝ} (hu : 1 ≤ U) (hur : U ≤ R) (hb : 0 ≤ B)
    (hl : ∀ x, ‖x‖ ≤ R + (⌊U⌋₊ : ℝ) →
      ∑ j ∈ lineSegment (axisLine i) ⌊U⌋₊, f (x + j) ≤ B)
    (s : Finset (Mode d)) (hs : ∀ k ∈ s, ‖k‖ ≤ R) :
    ∑ k ∈ s, f k ≤ 6^d * R^d * B / U := by
  classical
  let C := lineSegment (axisLine i) ⌊U⌋₊
  let S := (s ×ˢ C).image (fun p => p.1 - p.2)
  have h0 := zero_lt_one.trans_le hu
  have hc : U ≤ (C.card:ℝ) := by
    dsimp only [C]
    rw [card_lineSegment _ (axisLine_injective i)]
    push_cast
    linarith [Nat.lt_floor_add_one U, Nat.cast_nonneg (α:=ℝ) ⌊U⌋₊]
  have hS (x) (hx : x ∈ S) : ‖x‖ ≤ R + (⌊U⌋₊ : ℝ) := by
    obtain ⟨⟨k,j⟩,hkj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk,hj⟩ := Finset.mem_product.mp hkj
    exact (norm_sub_le k j).trans (add_le_add (hs k hk) (norm_mem_axisLine i hj))
  have hcard : (S.card:ℝ) ≤ 6^d * R^d := by
    have h := real_cube_count (by linarith : 1 ≤ 2*R) S
      (fun x hx => by linarith [hS x hx,Nat.floor_le h0.le])
    exact h.trans_eq (by rw [mul_pow,← mul_assoc,← mul_pow]; norm_num)
  have hshift (j) (hj : j ∈ C) : ∑ k ∈ s, f k ≤ ∑ x ∈ S, f (x + j) := by
    simpa using sum_add_le_of_mapsTo s S (fun x => f (x + j)) (fun x => hf _) (-j)
      (fun k hk => by
        rw [← sub_eq_add_neg]
        exact Finset.mem_image.mpr ⟨(k,j), Finset.mem_product.mpr ⟨hk,hj⟩,rfl⟩)
  rw [le_div_iff₀ h0,mul_comm _ U]
  calc
    _ ≤ (C.card:ℝ) * ∑ k ∈ s, f k := mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun k _ => hf k)
    _ = ∑ _j ∈ C, ∑ k ∈ s, f k := by simp
    _ ≤ ∑ j ∈ C, ∑ x ∈ S, f (x + j) := Finset.sum_le_sum hshift
    _ = ∑ x ∈ S, ∑ j ∈ C, f (x + j) := Finset.sum_comm
    _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum fun x hx => hl x (hS x hx)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcard hb

end RiemannResearch.Analysis.GeneralFrequencyFMZ

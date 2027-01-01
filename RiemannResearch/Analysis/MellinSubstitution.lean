import RiemannResearch.Analysis.MellinBandCost
import RiemannResearch.Analysis.MellinWheel
import RiemannResearch.Analysis.MellinDivisorMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous substitution of the truncated wheel in the score
-/

noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.CompositeMellinTransfer

theorem tau_one {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (show 1 ≤ n.divisors.card from
    card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩)

theorem shortMask_le (X : ℕ) {n : ℕ} (hn : 0 < n) : |shortMask X n| ≤ tau n := by
  let s := atEndpoint X n
  have inj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) ↑s.powerset := by
    have prime_iff (A : Finset ℕ) (hA : A ∈ s.powerset) (p : ℕ) (hp : Nat.Prime p) :
        p ∣ (∏ q ∈ A, q) ↔ p ∈ A := by
      constructor
      · intro h
        obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
        have hq' := (mem_filter.mp (mem_filter.mp (mem_powerset.mp hA hq)).1).2.1
        rw [(Nat.prime_dvd_prime_iff_eq hp hq').mp hd]
        exact hq
      · exact fun h => dvd_prod_of_mem (fun x => x) h
    intro A hA B hB e
    ext p
    by_cases hp : Nat.Prime p
    · rw [← prime_iff A hA p hp, ← prime_iff B hB p hp]
      exact Iff.of_eq (congrArg (fun z => p ∣ z) e)
    · have notin (U : Finset ℕ) (hU : U ∈ s.powerset) : p ∉ U :=
        fun h => hp (mem_filter.mp (mem_filter.mp (mem_powerset.mp hU h)).1).2.1
      simp [notin A hA, notin B hB]
  have hsub : s.powerset.image (fun A : Finset ℕ => ∏ p ∈ A, p) ⊆ n.divisors := by
    intro k hk
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
    exact Nat.mem_divisors.mpr ⟨subset_divides A (fun p hp =>
      let h := mem_filter.mp (mem_powerset.mp hA hp)
      ⟨(mem_filter.mp h.1).2.1,h.2⟩), hn.ne'⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injOn inj] at hcard
  unfold shortMask tau
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans hcard)


def roughDiv (X : ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ =>
    (d : ℝ) ≤ Y ∧ d.Coprime (wheel X (zetaCut X))), (ArithmeticFunction.moebius d : ℝ)

theorem rough_le (X : ℕ) (Y : ℝ) (n : ℕ) : |roughDiv X Y n| ≤ tau n := by
  unfold roughDiv tau
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _d ∈ n.divisors.filter (fun d : ℕ =>
    (d : ℝ) ≤ Y ∧ d.Coprime (wheel X (zetaCut X))), (1 : ℝ))
  · exact sum_le_sum fun d _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_filter_le _ _)

def weighted (X : ℕ) (Y : ℝ) (n : ℕ) :=
  let W := wheel X (zetaCut X)
  let v := (Nat.totient W : ℝ) / W
  let a := 1 / (v * Real.log n)
  a + (1-a) * roughDiv X Y n

def shortG (X : ℕ) (Y : ℝ) (n : ℕ) := shortMask X n * weighted X Y n

theorem full_mask (X : ℕ) (Y : ℝ) (n : ℕ) :
    g X Y n = mask X n * weighted X Y n := by
  by_cases h : n.Coprime (wheel X (zetaCut X))
  · have eq : roughDiv X Y n = divisor Y n := by
      unfold roughDiv divisor
      refine sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [mem_filter]
      exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,
        h.of_dvd_left (Nat.mem_divisors.mp a.1).1⟩⟩
    simp only [g, model, mask, weighted, eq, if_pos h, one_mul]
  · simp only [g, model, mask, if_neg h, zero_mul]

theorem coefficient_bound (Y : ℕ → ℝ) :
    ∀ᶠ X in atTop, ∀ n : ℕ, X < n →
      |weighted X (Y X) n| ≤ tau n := by
  filter_upwards [wheel_lower, eventually_gt_atTop 0] with X h hx
  intro n hn
  let W := wheel X (zetaCut X)
  let v := (Nat.totient W : ℝ) / W
  let a := 1 / (v * Real.log n)
  have hv : 0 < v := h.1
  have h1 : 1 ≤ v * Real.log n := h.2.trans
    (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hn.le)) hv.le)
  have ha : 0 ≤ a := one_div_nonneg.mpr (by linarith)
  have ha' : a ≤ 1 := one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by norm_num)
  have hn' := tau_one (hx.trans hn)
  change |a + (1-a) * roughDiv X (Y X) n| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha')]
  nlinarith [mul_le_mul_of_nonneg_left (rough_le X (Y X) n) (sub_nonneg.mpr ha'),
    mul_nonneg ha (sub_nonneg.mpr hn')]


def endpoint (X : ℕ) (Y : ℝ) (prime short : Bool) (n : ℕ) :=
  if prime then primes n else if short then shortG X Y n else g X Y n

def truncError (Y : ℕ → ℝ) (p q : Bool) (X n : ℕ) :=
  endpoint X (Y X) p false n * endpoint X (Y X) q false (n + 2) -
  endpoint X (Y X) p true n * endpoint X (Y X) q true (n + 2)

/-- The same mean square saving for G,G and for both mixed directions. -/
theorem truncError_rapid (Y : ℕ → ℝ) (p q : Bool) :
    Rapid fun X => (∑ n ∈ Ioc X (2 * X), truncError Y p q X n ^ 2) / X := by
  refine rapid_tau_loss _ (D := 2) (by norm_num) ?_ ?_
  · refine Eventually.of_forall fun X n hn h => ?_
    have exactAt (k : ℕ) (hk : n ∉ exceptional X k) (u : Bool) :
        endpoint X (Y X) u false (n + k) = endpoint X (Y X) u true (n + k) := by
      have e : shortMask X (n + k) = mask X (n + k) := mask_exact hn k hk
      simp only [endpoint, shortG, e, full_mask, Bool.false_eq_true, if_false, if_true]
    have h₁ := exactAt 0 (fun he => h (mem_union.mpr (Or.inl he))) p
    have h₂ := exactAt 2 (fun he => h (mem_union.mpr (Or.inr he))) q
    rw [Nat.add_zero] at h₁
    unfold truncError
    rw [h₁, h₂, sub_self]
  filter_upwards [coefficient_bound Y] with X hx
  intro n hn
  have bound (m : ℕ) (hm : X < m) (p b : Bool) :
      |endpoint X (Y X) p b m| ≤ tau m ^ 2 := by
    have ht := tau_one (show 0 < m by omega)
    cases p
    · have hmask : |if b then shortMask X m else mask X m| ≤ tau m := by
        split
        · exact shortMask_le X (by omega)
        · unfold mask
          split <;> simp <;> linarith
      have he : endpoint X (Y X) false b m =
          (if b then shortMask X m else mask X m) * weighted X (Y X) m := by
        cases b <;> simp [endpoint, shortG, full_mask]
      rw [he, abs_mul, sq]
      exact mul_le_mul hmask (hx m hm) (abs_nonneg _) (tau_nonneg _)
    · simp only [endpoint, if_true, primes]
      split
      · rw [abs_one]
        exact one_le_pow₀ ht
      · rw [abs_zero]
        exact sq_nonneg _
  have hn' := (mem_Ioc.mp hn).1
  have both (b : Bool) :
      |endpoint X (Y X) p b n * endpoint X (Y X) q b (n + 2)| ≤ tau n ^ 2 * tau (n + 2) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul (bound _ hn' p b) (bound _ (by omega) q b) (abs_nonneg _) (sq_nonneg _)
  unfold truncError
  refine (abs_sub _ _).trans ?_
  linarith [both true, both false]

/-- True selects the prime mask and false selects the model. The same
estimate holds for every shift-two comparison and every band up to X. -/
theorem truncation_in_band (Y T : ℕ → ℝ) (p q : Bool)
    (ht : ∀ᶠ X in atTop, 0 ≤ T X ∧ T X ≤ (X : ℝ)) :
    Rapid fun X => bandCost X (T X) (truncError Y p q X) :=
  cost_rapid ht (truncError_rapid Y p q)

theorem truncation_on_admissible {Y T : ℕ → ℝ} (p q : Bool)
    (h : Admissible Y T)
    (hy : ∀ᶠ X : ℕ in atTop, Real.exp (Real.log X / 4) ≤ Y X) :
    Rapid fun X => bandCost X (T X) (truncError Y p q X) := by
  apply truncation_in_band
  filter_upwards [parameters h hy] with X hX
  exact ⟨zero_le_one.trans hX.1, hX.2.1⟩

end RiemannResearch.Analysis.CompositeMellinTransfer

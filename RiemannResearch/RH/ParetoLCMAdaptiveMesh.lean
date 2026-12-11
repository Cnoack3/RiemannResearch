import RiemannResearch.RH.ParetoCompositeTowerRank
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two ingredients for the divisor-log mesh

The smaller running period can be used twice inside the larger period. A
mixed finite difference of the logarithm takes an exact intermediate value
with a positive, explicit absolute value. Neither result needs a zeta zero.
-/

namespace RiemannResearch.RH.QFullDivisorProjection

private theorem mul_finset_lcm_dvd {a D : ℕ} (s : Finset ℕ)
    (ha : 0 < a) (had : a ∣ D) (h : ∀ b ∈ s, a * b ∣ D) :
    a * s.lcm id ∣ D := by
  obtain ⟨q, rfl⟩ := had
  have H : s.lcm id ∣ q := by
    apply Finset.lcm_dvd
    intro b hb
    obtain ⟨t, ht⟩ := h b hb
    exact ⟨t, Nat.eq_of_mul_eq_mul_left ha (by simpa [Nat.mul_assoc] using ht)⟩
  obtain ⟨t, ht⟩ := H
  exact ⟨t, by rw [ht, Nat.mul_assoc]⟩

/-- Two copies of the entire smaller running LCM fit in the larger period. -/
theorem compositePeriod_square_dvd {i j : ℕ} (hij : (i + 4)^2 ≤ j + 4) :
    (compositePeriod i : ℕ) * (compositePeriod i : ℕ) ∣ (compositePeriod j : ℕ) := by
  let s := Finset.Icc 1 (i + 4)
  have hU : s.lcm id = (compositePeriod i : ℕ) := rfl
  have hii : i ≤ j := by nlinarith [Nat.zero_le (i*i)]
  have hsmall : (compositePeriod i : ℕ) ∣ (compositePeriod j : ℕ) :=
    compositePeriod_nested hii
  have hrow : ∀ a ∈ s, a * (compositePeriod i : ℕ) ∣ (compositePeriod j : ℕ) := by
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
    rw [← hU]
    apply mul_finset_lcm_dvd s ha₁ (compositePeriod_dvd_of_le ha₁ (by omega))
    intro b hb
    obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
    apply compositePeriod_dvd_of_le (Nat.mul_pos ha₁ hb₁)
    exact (Nat.mul_le_mul ha₂ hb₂).trans (by simpa [pow_two] using hij)
  change (compositePeriod i : ℕ) * s.lcm id ∣ (compositePeriod j : ℕ)
  apply mul_finset_lcm_dvd s (compositePeriod i).pos hsmall
  intro b hb
  simpa only [Nat.mul_comm] using hrow b hb

/-- Every numerator and denominator dividing the smaller period can be
used to adjust a divisor based at that period. Division is recorded by
the exact identity, so no rounding enters the adjustment. -/
theorem compositePeriod_ratio_adjustment {i j c u v : ℕ}
    (hc : c * ((compositePeriod i : ℕ) * (compositePeriod i : ℕ)) ∣ (compositePeriod j : ℕ))
    (hu : u ∣ (compositePeriod i : ℕ)) (hv : v ∣ (compositePeriod i : ℕ)) :
    ∃ d : ℕ, d ∣ (compositePeriod j : ℕ) ∧ d * v = c * (compositePeriod i : ℕ) * u := by
  obtain ⟨k, hk⟩ := hv
  have hk' : k ∣ (compositePeriod i : ℕ) := ⟨v, by rw [hk, Nat.mul_comm]⟩
  have Hd : c * (k * u) ∣ c * ((compositePeriod i : ℕ) * (compositePeriod i : ℕ)) :=
    Nat.mul_dvd_mul_left c (Nat.mul_dvd_mul hk' hu)
  exact ⟨c * (k * u), Hd.trans hc, by rw [hk]; ring⟩

end RiemannResearch.RH.QFullDivisorProjection

namespace RiemannResearch.RH.DivisorLogMesh

open Set

/-- Successively apply the forward differences with the given steps. -/
def mixedDifference : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h :: hs, f, x => mixedDifference hs f (x+h) - mixedDifference hs f x

private theorem hasDerivAt_mixedDifference {f g : ℝ → ℝ}
    (hg : ∀ x > 0, HasDerivAt f (g x) x) (hs : List ℝ)
    (hh : ∀ h ∈ hs, 0 < h) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (mixedDifference hs f) (mixedDifference hs g x) x := by
  induction hs generalizing x with
  | nil => exact hg x hx
  | cons h hs ih =>
    have hp := hh h (by simp)
    have hh' : ∀ a ∈ hs, 0 < a := fun a ha => hh a (by simp [ha])
    have ht := (ih hh' (x+h) (by linarith)).comp x ((hasDerivAt_id x).add_const h)
    simpa [mixedDifference, Function.comp_def] using ht.fun_sub (ih hh' x hx)

/-- Repeated Lagrange mean value theorem for unequal positive steps. -/
theorem mixedDifference_eq_intermediate {F : ℕ → ℝ → ℝ}
    (hF : ∀ k x, 0 < x → HasDerivAt (F k) (F (k+1) x) x)
    (hs : List ℝ) (hh : ∀ h ∈ hs, 0 < h) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    ∃ y ∈ Icc x (x+hs.sum), mixedDifference hs (F k) x = hs.prod * F (k+hs.length) y := by
  induction hs generalizing k x with
  | nil => exact ⟨x, by simp, by simp [mixedDifference]⟩
  | cons h hs ih =>
    have hp := hh h (by simp)
    have hh' : ∀ a ∈ hs, 0 < a := fun a ha => hh a (by simp [ha])
    have H := fun y (hy : 0 < y) => hasDerivAt_mixedDifference (hF k) hs hh' y hy
    obtain ⟨z, hz, hM⟩ := exists_hasDerivAt_eq_slope
      (mixedDifference hs (F k)) (mixedDifference hs (F (k+1))) (show x < x+h by linarith)
      (fun y hy => (H y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => H y (lt_trans hx hy.1))
    obtain ⟨y, hy, hY⟩ := ih hh' (k+1) z (lt_trans hx hz.1)
    have hZ : mixedDifference hs (F k) (x+h) - mixedDifference hs (F k) x =
        mixedDifference hs (F (k+1)) z * h := by
      rw [show x+h-x = h by ring] at hM
      exact ((eq_div_iff hp.ne').mp hM).symm
    refine ⟨y, ⟨hz.1.le.trans hy.1, ?_⟩, ?_⟩
    · simp only [List.sum_cons]
      linarith [hy.2, hz.2]
    · simp only [mixedDifference, List.prod_cons, List.length_cons]
      rw [hZ, hY]
      rw [show k + (hs.length+1) = k+1+hs.length by omega]
      ring

/-- The logarithm and its successive derivatives on the positive ray. -/
noncomputable def logDerivative : ℕ → ℝ → ℝ
  | 0 => Real.log
  | n+1 => fun x => (-1:ℝ)^n * (n.factorial : ℝ) / x^(n+1)

private theorem hasDerivAt_logDerivative (k : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (logDerivative k) (logDerivative (k+1) x) x := by
  cases k with
  | zero => simpa [logDerivative] using Real.hasDerivAt_log hx.ne'
  | succ n =>
    let C : ℝ := (-1 : ℝ)^n * (n.factorial : ℝ)
    have h := (hasDerivAt_const x C).fun_div
      (hasDerivAt_pow (n+1) x) (pow_ne_zero _ hx.ne')
    have he : (0 * x^(n+1) - C * ((↑(n+1) : ℝ) * x^(n+1-1))) / (x^(n+1))^2 =
        (-1 : ℝ)^(n+1) * ((n+1).factorial : ℝ) / x^((n+1)+1) := by
      dsimp only [C]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx.ne']
      <;> ring
    change HasDerivAt (fun y : ℝ => C / y^(n+1))
      ((-1 : ℝ)^(n+1) * ((n+1).factorial : ℝ) / x^((n+1)+1)) x
    rw [← he]
    exact h

/-- The exact positive magnitude of a logarithmic finite difference.
This gives the two-sided estimates by replacing the intermediate point
with either endpoint of the interval. -/
theorem abs_mixedDifference_log {h : ℝ} {hs : List ℝ}
    (hh : ∀ a ∈ h::hs, 0 < a) (x : ℝ) (hx : 0 < x) :
    ∃ y ∈ Icc x (x+(h::hs).sum), |mixedDifference (h::hs) Real.log x| =
      (h::hs).prod * (hs.length.factorial : ℝ) / y^(hs.length+1) := by
  obtain ⟨y, hy, H⟩ := mixedDifference_eq_intermediate hasDerivAt_logDerivative (h::hs) hh 0 x hx
  change mixedDifference (h::hs) Real.log x = _ at H
  have hy' := hx.trans_le hy.1
  have prod_nn : ∀ (l : List ℝ), (∀ a ∈ l, 0 < a) → 0 ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      exact mul_nonneg (hl a (by simp)).le (ih (fun b hb => hl b (by simp [hb])))
  have hprod := prod_nn (h::hs) hh
  refine ⟨y,hy,?_⟩
  rw [H]
  simp only [Nat.zero_add, List.length_cons, logDerivative, abs_mul, abs_div, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hprod, abs_of_pos hy',
    abs_of_nonneg (Nat.cast_nonneg hs.length.factorial : (0 : ℝ) ≤ _)]
  ring

end RiemannResearch.RH.DivisorLogMesh

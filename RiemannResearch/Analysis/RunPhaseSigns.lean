import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both signs in every sufficiently long phase block

A finite geometric sum extracts any chosen coefficient after division
by its phase. The untwisted block sum is uniformly bounded when no
phase is one. Together these give both signs without a second moment.
See PrimeRuns.md for the application to the leading frequencies.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns

variable {ι : Type*} [Fintype ι]

def phaseSum (z c : ι → ℂ) (n : ℕ) : ℂ := ∑ i, c i * z i ^ n

/-- At a unit phase equal to one there is no error after extracting its
constant term. The quotient here is zero there, by the field convention. -/
def phaseCost (z c : ι → ℂ) : ℝ := ∑ i, ‖c i‖ * (2 / ‖z i - 1‖)

private theorem geometric (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) (a L : ℕ) :
    ‖∑ k ∈ Finset.range L, z ^ (a+k)‖ ≤ 2 / ‖z - 1‖ := by
  have hid : (∑ k ∈ Finset.range L, z ^ (a+k)) * (z - 1) = z ^ (a+L) - z ^ a := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, add_mul, ih, ← Nat.add_assoc, pow_succ]
      ring
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1)), ← norm_mul, hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_pow, hz, one_pow, one_pow]
  norm_num

/-- Uniform in the initial index and the length. The sum over constant
phases is retained, so this also applies to a real leading zero. -/
theorem phaseProjection (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (a L : ℕ) :
    ‖(∑ k ∈ Finset.range L, phaseSum z c (a+k)) -
      (L:ℂ) * ∑ i, (if z i = 1 then c i else 0)‖ ≤ phaseCost z c := by
  unfold phaseSum phaseCost
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  by_cases h : z i = 1
  · simp [h, mul_comm]
  · rw [if_neg h, mul_zero, sub_zero, norm_mul]
    exact mul_le_mul_of_nonneg_left (geometric (z i) (hz i) h a L) (norm_nonneg _)

private theorem smallMean (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (h1 : ∀ i, z i ≠ 1) (a L : ℕ) :
    |∑ k ∈ Finset.range L, (phaseSum z c (a+k)).re| ≤ phaseCost z c := by
  have h : ‖∑ k ∈ Finset.range L, phaseSum z c (a+k)‖ ≤ phaseCost z c := by
    simpa [h1] using phaseProjection z c hz a L
  rw [← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans h

/-- Project onto one selected phase. The resulting absolute sum grows at
least linearly, with a constant loss independent of the block. -/
theorem phaseMass (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hinj : Function.Injective z) (hr : ∀ n, (phaseSum z c n).im = 0)
    (i : ι) (a L : ℕ) :
    (L:ℝ) * ‖c i‖ ≤ (∑ k ∈ Finset.range L, |(phaseSum z c (a+k)).re|) +
      phaseCost (fun j => z j / z i) c := by
  classical
  let w := fun j => z j / z i
  have hi : z i ≠ 0 := norm_pos_iff.mp (by rw [hz i]; norm_num)
  have hw (j : ι) : ‖w j‖ = 1 := by
    dsimp only [w]
    rw [norm_div, hz j, hz i, div_one]
  have hunit (j : ι) : w j = 1 ↔ i = j := by
    dsimp only [w]
    rw [div_eq_iff hi, one_mul, hinj.eq_iff, eq_comm]
  have hconst : (∑ j, (if w j = 1 then c j else 0)) = c i := by
    simp only [hunit, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hnorm (n : ℕ) : ‖phaseSum w c n‖ = |(phaseSum z c n).re| := by
    have he : phaseSum w c n = phaseSum z c n / z i ^ n := by
      unfold phaseSum
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show w j = z j / z i from rfl, div_pow, div_eq_mul_inv, mul_assoc]
    rw [he, norm_div, norm_pow, hz i, one_pow, div_one]
    have hreal : phaseSum z c n = ((phaseSum z c n).re : ℂ) := by
      apply Complex.ext
      · exact rfl
      · rw [hr n, Complex.ofReal_im]
    conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have h := phaseProjection w c hw a L
  rw [hconst] at h
  let T := ∑ k ∈ Finset.range L, phaseSum w c (a+k)
  have hu : ‖T‖ ≤ ∑ k ∈ Finset.range L, |(phaseSum z c (a+k)).re| := by
    unfold T
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (hnorm (a+k)).le)
  have hb := norm_sub_le T (T - (L:ℂ) * c i)
  rw [sub_sub_cancel, norm_mul, Complex.norm_natCast] at hb
  exact hb.trans (add_le_add hu h)

/-- Both signs occur on every block of one fixed length, with a gap from
zero determined by any one of the nonzero coefficients. -/
theorem phaseSignsAt (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h1 : ∀ i, z i ≠ 1)
    (hinj : Function.Injective z) (hr : ∀ n, (phaseSum z c n).im = 0)
    (i : ι) (hc : c i ≠ 0) :
    ∃ L : ℕ, ∀ a : ℕ,
      (∃ n, a ≤ n ∧ n < a+L ∧ (phaseSum z c n).re < -(‖c i‖ / 4)) ∧
      (∃ n, a ≤ n ∧ n < a+L ∧ ‖c i‖ / 4 < (phaseSum z c n).re) := by
  let D := phaseCost (fun j => z j / z i) c
  have hi : 0 < ‖c i‖ := norm_pos_iff.mpr hc
  obtain ⟨L,hL⟩ := exists_nat_gt ((phaseCost z c + D) / (‖c i‖ / 2))
  have hbound := (div_lt_iff₀ (by positivity : 0 < ‖c i‖ / 2)).mp hL
  unfold D at hbound
  refine ⟨L, ?_⟩
  intro a
  have hab := phaseMass z c hz hinj hr i a L
  obtain ⟨hlo,hup⟩ := abs_le.mp (smallMean z c hz h1 a L)
  constructor
  · by_contra! hn
    have hsum : (∑ k ∈ Finset.range L, |(phaseSum z c (a+k)).re|) ≤
        ∑ k ∈ Finset.range L, ((phaseSum z c (a+k)).re + ‖c i‖ / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hK := Finset.mem_range.mp hk
      have h := hn (a+k) (by omega) (by omega)
      exact abs_le.mpr ⟨by linarith only [h], by linarith only [hi]⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith only [hsum,hup,hab,hbound]
  · by_contra! hn
    have hsum : (∑ k ∈ Finset.range L, |(phaseSum z c (a+k)).re|) ≤
        ∑ k ∈ Finset.range L, (-(phaseSum z c (a+k)).re + ‖c i‖ / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hK := Finset.mem_range.mp hk
      have h := hn (a+k) (by omega) (by omega)
      exact abs_le.mpr ⟨by linarith only [hi], by linarith only [h]⟩
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    linarith only [hsum,hlo,hab,hbound]

variable [Nonempty ι]

theorem phaseSigns (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h1 : ∀ i, z i ≠ 1)
    (hinj : Function.Injective z) (hc : ∀ i, c i ≠ 0)
    (hr : ∀ n, (phaseSum z c n).im = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ a : ℕ,
      (∃ n, a ≤ n ∧ n < a+L ∧ (phaseSum z c n).re < -ε) ∧
      (∃ n, a ≤ n ∧ n < a+L ∧ ε < (phaseSum z c n).re) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨‖c i‖ / 4, div_pos (norm_pos_iff.mpr (hc i)) (by norm_num),
    phaseSignsAt z c hz h1 hinj hr i (hc i)⟩

/-- Only positive frequencies are needed if no two phases are reciprocal.
Adding a disjoint conjugate family recovers twice the real part. -/
theorem phaseRealSigns (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (h1 : ∀ i, z i ≠ 1)
    (hinj : Function.Injective z) (hc : ∀ i, c i ≠ 0)
    (hp : ∀ i j, z i * z j ≠ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ a : ℕ,
      (∃ n, a ≤ n ∧ n < a+L ∧ (phaseSum z c n).re < -ε) ∧
      (∃ n, a ≤ n ∧ n < a+L ∧ ε < (phaseSum z c n).re) := by
  let w : ι ⊕ ι → ℂ := Sum.elim z (fun j => conj (z j))
  let d : ι ⊕ ι → ℂ := Sum.elim c (fun j => conj (c j))
  have hid (i : ι) : z i * conj (z i) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz i]
    norm_num
  have hsep (i j : ι) : z i ≠ conj (z j) := by
    intro he
    apply hp j i
    rw [he, hid]
  have hw (j : ι ⊕ ι) : ‖w j‖ = 1 := by
    cases j with
    | inl i => exact hz i
    | inr i => exact (Complex.norm_conj _).trans (hz i)
  have hw1 (j : ι ⊕ ι) : w j ≠ 1 := by
    cases j with
    | inl i => exact h1 i
    | inr i =>
      intro he
      change conj (z i) = 1 at he
      have hh := hid i
      rw [he, mul_one] at hh
      exact h1 i hh
  have hwinj : Function.Injective w := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (hinj h)
    · exact (hsep i j h).elim
    · exact (hsep j i h.symm).elim
    · change conj (z i) = conj (z j) at h
      have hh := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj] at hh
      exact congrArg Sum.inr (hinj hh)
  have hd (j : ι ⊕ ι) : d j ≠ 0 := by
    cases j with
    | inl i => exact hc i
    | inr i =>
      intro he
      change conj (c i) = 0 at he
      have hh := congrArg (starRingEnd ℂ) he
      simp only [Complex.conj_conj, map_zero] at hh
      exact hc i hh
  have he (n : ℕ) : phaseSum w d n = phaseSum z c n + conj (phaseSum z c n) := by
    unfold phaseSum
    rw [Fintype.sum_sum_type]
    change (∑ i, c i * z i ^ n) + (∑ i, conj (c i) * (conj (z i)) ^ n) = _
    simp only [map_sum, map_mul, map_pow]
  have hr (n : ℕ) : (phaseSum w d n).im = 0 := by
    rw [he, Complex.add_im, Complex.conj_im, add_neg_cancel]
  obtain ⟨ε,hε,L,hL⟩ := phaseSigns w d hw hw1 hwinj hd hr
  refine ⟨ε/2, by positivity, L, ?_⟩
  intro a
  obtain ⟨⟨n,hn,hN,hl⟩,⟨m,hm,hM,hu⟩⟩ := hL a
  rw [he, Complex.add_re, Complex.conj_re] at hl hu
  exact ⟨⟨n,hn,hN,by linarith only [hl]⟩,⟨m,hm,hM,by linarith only [hu]⟩⟩

#print axioms phaseSigns
#print axioms phaseRealSigns

end RiemannResearch.Analysis.PrimeRuns

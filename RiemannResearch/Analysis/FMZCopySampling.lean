import RiemannResearch.Analysis.FMZUnitSampling
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Zeta23 Finset
namespace RiemannResearch.Analysis.FMZSampling
open ActualZeroOrdinate MontgomeryLocalMass

theorem window_card (T x : ℝ) :
    ((windows (copyOrdinate T) x).card : ℝ) ≤ (Ncount (x - 1) x : ℝ) := by
  let s := windows (copyOrdinate T) x
  let f : {i // i ∈ s} → WindowCopies (x - 1) x := fun i =>
    ⟨⟨i.val.1.val, by
      rw [Set.Finite.mem_toFinset]
      obtain ⟨hu,hl⟩ := (Finset.mem_filter.mp i.property).2
      exact ⟨(mem_cutoff.mp i.val.1.property).1, sub_lt_iff_lt_add.mpr hl, hu⟩⟩,
      i.val.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨ρ,hρ⟩,k⟩,hi⟩ ⟨⟨⟨σ,hσ⟩,l⟩,hj⟩ h
    have hv : ρ = σ := congrArg (fun w => w.1.val) h
    subst σ
    have hk : k = l := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst l
    rfl
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, card_windowCopies] at hh
  exact_mod_cast hh

theorem window_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T →
    ∀ x ∈ Set.Ioc 0 (T + 1), ((windows (copyOrdinate T) x).card : ℝ) ≤ C * Real.log (T+3) := by
  obtain ⟨C,hC,h⟩ := local_zero_count
  refine ⟨C,hC,?_⟩
  intro T hT x hx
  have hh := h (x - 1)
  rw [sub_add_cancel] at hh
  have hu : |x - 1| ≤ T := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact (window_card T x).trans (hh.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by linarith)) (by linarith)))

def mult (T : ℝ) (i : Copies T) : ℝ :=
  ((Finset.univ.filter (fun j : Copies T => copyOrdinate T j = copyOrdinate T i)).card : ℝ)

theorem mult_nonneg (T : ℝ) (i : Copies T) : 0 ≤ mult T i := Nat.cast_nonneg _

theorem heights (T : ℝ) (i : Copies T) : 0 < copyOrdinate T i ∧ copyOrdinate T i ≤ T :=
  (mem_cutoff.mp i.1.2).2

def cubicMass (T : ℝ) : ℝ := ∑ i : Copies T, mult T i ^ 2

theorem cubic_le {T B : ℝ}
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows (copyOrdinate T) x).card : ℝ) ≤ B) :
    cubicMass T ≤ (Ncount 0 T : ℝ) * B ^ 2 := by
  rw [← card_copies, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (mult_nonneg T i)
  obtain ⟨hl,hu⟩ := heights T i
  refine le_trans ?_ (hc (copyOrdinate T i) ⟨hl, by linarith⟩)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hj).2]; exact ⟨le_rfl,by linarith⟩⟩

theorem mult_one {T : ℝ} (hs : Function.Injective (copyOrdinate T)) (i : Copies T) :
    mult T i = 1 := by
  classical
  have h : (Finset.univ.filter (fun j : Copies T => copyOrdinate T j = copyOrdinate T i)) =
      ({i} : Finset (Copies T)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hs.eq_iff]
  rw [mult, h, card_singleton, Nat.cast_one]

theorem cubic_simple {T : ℝ} (hs : Function.Injective (copyOrdinate T)) :
    cubicMass T = Ncount 0 T := by
  simp only [cubicMass, mult_one hs, one_pow, sum_const, card_univ, card_copies,
    nsmul_eq_mul, mul_one]

theorem weighted_sampling {T B L : ℝ}
    (ht : 0 ≤ T) (hb : 0 ≤ B)
    (hc : ∀ x ∈ Set.Ioc 0 (T + 1), ((windows (copyOrdinate T) x).card : ℝ) ≤ B)
    (s : Finset ℕ) (a : ℕ → ℂ) (v : ℕ → ℝ)
    (hv : ∀ n ∈ s, |v n| ≤ 1) (hl : T + 1 ≤ L)
    (h : ∀ m ∈ s, ∀ n ∈ s, |(m : ℝ) - n| ≤ (L / 2) * |v m - v n|) :
    (∑ i : Copies T, mult T i * ‖poly s a v (copyOrdinate T i)‖) ≤
      Real.sqrt (cubicMass T * (B * (cost L * (4 * ∑ n ∈ s, ‖a n‖ ^ 2)))) := by
  apply Real.le_sqrt_of_sq_le
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ (mult T)
    (fun i => ‖poly s a v (copyOrdinate T i)‖)).trans
  exact mul_le_mul_of_nonneg_left (sampling _ ht (heights T) hb hc s a v hv hl h)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

end RiemannResearch.Analysis.FMZSampling

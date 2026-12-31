import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.PrimeDirichletHighMoment
import RiemannResearch.RH.MertensElementary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Sqrt

/-! # Prime and higher-power coefficients of the averaged trace -/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

open PrimeMoment RiemannResearch.RH
open ArithmeticFunction

theorem vm_nonneg (m : ℕ) : 0 ≤ vmWeight m :=
  div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem cut_le {L : ℝ} {m : ℕ} (h : m ≤ cutoff L) : (m:ℝ) ≤ Real.exp (3*L) :=
  (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le)

theorem log_cut {L : ℝ} {m : ℕ} (hl : 1 ≤ L) (h : m ≤ cutoff L) :
    Real.log m ≤ 3*L := by
  by_cases hm : m = 0
  · simp [hm]; linarith
  · exact (Real.log_le_iff_le_exp (by positivity)).mpr (cut_le h)

private theorem prefix_bound {L : ℝ} (hl : 1 ≤ L) :
    ∑ m ∈ Finset.range (cutoff L + 1), Λ m / (m:ℝ) ≤ 12*L := by
  have h1 : 1 ≤ cutoff L := Nat.le_floor (by
    push_cast; exact Real.one_le_exp_iff.mpr (by linarith))
  have h := (abs_le.mp (mangoldtReciprocalPrefix_discrepancy_bound
    (N := cutoff L) (by omega))).2
  unfold mangoldtReciprocalPrefix at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), log_cut hl (le_refl (cutoff L))]

private theorem square_vm {L : ℝ} (hl : 1 ≤ L) :
    ∑ m ∈ Finset.range (cutoff L + 1), vmWeight m ^ 2 ≤ 36*L^2 := by
  have h := mul_le_mul_of_nonneg_left (prefix_bound hl) (by linarith : 0 ≤ 3*L)
  rw [Finset.mul_sum] at h
  refine (Finset.sum_le_sum ?_).trans (h.trans_eq (by ring))
  intro m hm
  have hm' : m ≤ cutoff L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [vmWeight, div_pow, Real.sq_sqrt (by positivity), sq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (vonMangoldt_le_log.trans (log_cut hl hm')) vonMangoldt_nonneg) (by positivity)

private theorem geo_vm {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), vmWeight (p^(k+2)) ≤ 4 * (Λ p / (p:ℝ)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 := Real.sq_sqrt hp0.le
  have hv : 4/3 ≤ Real.sqrt p := by nlinarith [Real.sqrt_nonneg (p:ℝ)]
  let r := (Real.sqrt p)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r ≤ 3/4 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  have hgeom : ∑ k ∈ Finset.range (N+1), r^k ≤ 4 := by
    have h := geom_sum_mul r (N+1)
    nlinarith [Finset.sum_nonneg (s := Finset.range (N+1)) (fun i _ => pow_nonneg hr i),
      pow_nonneg hr (N+1)]
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgeom
    (div_nonneg vonMangoldt_nonneg hp0.le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [vmWeight, vonMangoldt_apply_pow (by omega : k + 2 ≠ 0), Nat.cast_pow,
    show Real.sqrt ((p:ℝ)^(k+2)) = (Real.sqrt p)^(k+2) from by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (p:ℝ)) (k+2)), pow_right_comm, hp1],
    pow_add, hp1]
  unfold r
  rw [inv_pow]
  exact le_of_eq (by field_simp)

def primeSet (L : ℝ) := (Finset.range (cutoff L+1)).filter Nat.Prime

private theorem higher_vm {L : ℝ} (hl : 1 ≤ L) :
    ∑ m ∈ (Finset.range (cutoff L+1)).filter (fun m => ¬ Nat.Prime m), vmWeight m ≤
      48 * L := by
  let S := Finset.range (cutoff L+1)
  let P := primeSet L
  let D := S.filter (fun m => ¬ Nat.Prime m)
  let f := fun x : ℕ × ℕ => x.1^(x.2+2)
  have hin : D.filter (fun m => vmWeight m ≠ 0) ⊆ (P ×ˢ S).image f := by
    intro m hm
    obtain ⟨hd,hv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hd
    have hz : Λ m ≠ 0 := by intro h; simp [vmWeight, h] at hv
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hz)
    have hk2 : 2 ≤ k := by
      by_contra! h1
      have : k = 1 := by omega
      subst k
      simp only [pow_one] at he
      exact hn (he ▸ hp)
    have hp' : p ≤ m := by
      rw [← he]
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega)
    have hk' : k ≤ m := by
      rw [← he]
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.two_le k)
    refine Finset.mem_image.mpr ⟨(p,k-2), Finset.mem_product.mpr ⟨?_,?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp'.trans_lt
        (Finset.mem_range.mp hs)),hp⟩
    · exact Finset.mem_range.mpr ((Nat.sub_le k 2).trans_lt (hk'.trans_lt (Finset.mem_range.mp hs)))
    · simp only [f, Nat.sub_add_cancel hk2, he]
  calc
    ∑ m ∈ D, vmWeight m = ∑ m ∈ D.filter (fun m => vmWeight m ≠ 0), vmWeight m := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun m hm h => by
        by_contra hv
        exact h (Finset.mem_filter.mpr ⟨hm,hv⟩)
    _ ≤ ∑ m ∈ (P ×ˢ S).image f, vmWeight m :=
      Finset.sum_le_sum_of_subset_of_nonneg hin fun i _ _ => vm_nonneg i
    _ ≤ ∑ x ∈ P ×ˢ S, vmWeight (f x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (s := P ×ˢ S)
        (t := (P ×ˢ S).image f) (fun i hi => Finset.mem_image_of_mem f hi)
        (fun x => vmWeight (f x))]
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.single_le_sum (f := fun x => vmWeight (f x))
        (fun i _ => vm_nonneg _) (Finset.mem_filter.mpr ⟨hx,rfl⟩)
    _ ≤ ∑ p ∈ P, 4 * (Λ p / (p:ℝ)) := by
      rw [Finset.sum_product]
      exact Finset.sum_le_sum fun p hp => geo_vm (Finset.mem_filter.mp hp).2 _
    _ ≤ 48*L := by
      rw [← Finset.mul_sum]
      have h : ∑ p ∈ P, Λ p / (p:ℝ) ≤ 12*L :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (prefix_bound hl)
      linarith

def realSum (L : ℝ) (b : ℕ → ℝ) (t : ℝ) :=
  ∑ m ∈ Finset.range (cutoff L + 1), vmWeight m * b m * Real.cos (t * Real.log m)

private theorem real_term (a t : ℝ) (m : ℕ) :
    ((a:ℂ) * dirichletPhase t m).re = a * Real.cos (t * Real.log m) := by
  rw [dirichletPhase, show (Real.log (m:ℝ) : ℂ) * Complex.I * t =
    ((t * Real.log m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem finite_primes {L C : ℝ} (hl : 1 ≤ L) (hC : 1 ≤ C) (b : ℕ → ℝ)
    (hb : ∀ m, |b m| ≤ C/L) :
    ∃ (N : ℕ) (p : Fin N → ℕ) (a : Fin N → ℂ),
      (∀ j, Nat.Prime (p j)) ∧ Function.Injective p ∧ (∀ j, p j ≤ cutoff L) ∧
      (∑ j, ‖a j‖^2) ≤ 36*C^2 ∧
      ∀ t : ℝ, |realSum L b t - (phaseSum p a t).re| ≤ 48*C := by
  have hl' : 0 < L := by linarith
  have hc' : 0 < C := by linarith
  let P := primeSet L
  let e := P.equivFin.symm
  let p := fun j => (e j).val
  let a := fun j => ((vmWeight (p j) * b (p j) : ℝ) : ℂ)
  have he (f : ℕ → ℝ) : (∑ j, f (p j)) = ∑ m ∈ P, f m := by
    rw [← Finset.sum_attach P f]
    exact Equiv.sum_comp e (fun j => f j.val)
  refine ⟨P.card,p,a,fun j => (Finset.mem_filter.mp (e j).property).2,
    fun i j h => e.injective (Subtype.ext h),fun j =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (e j).property).1),?_,?_⟩
  · simp only [a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [he (fun m => (vmWeight m * b m)^2)]
    have hP : ∑ m ∈ P, vmWeight m^2 ≤ 36*L^2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)).trans (square_vm hl)
    have h := mul_le_mul_of_nonneg_right hP (sq_nonneg (C/L))
    rw [Finset.sum_mul] at h
    refine (Finset.sum_le_sum ?_).trans (h.trans_eq (by field_simp <;> ring))
    intro m _
    rw [mul_pow, ← sq_abs (b m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb m) _) (sq_nonneg _)
  · intro t
    unfold realSum phaseSum
    rw [Complex.re_sum]
    simp only [a, real_term]
    rw [he (fun m => vmWeight m * b m * Real.cos (t * Real.log m))]
    let f := fun m : ℕ => vmWeight m * b m * Real.cos (t * Real.log m)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (cutoff L + 1)) Nat.Prime f]
    change |(∑ m ∈ P, f m) + _ - (∑ m ∈ P, f m)| ≤ _
    rw [add_sub_cancel_left]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have h := mul_le_mul_of_nonneg_right (higher_vm hl) (by positivity : 0 ≤ C/L)
    rw [Finset.sum_mul] at h
    refine (Finset.sum_le_sum ?_).trans (h.trans_eq (by field_simp <;> ring))
    intro m _
    unfold f
    rw [abs_mul, abs_mul, abs_of_nonneg (vm_nonneg m)]
    exact (mul_le_of_le_one_right (mul_nonneg (vm_nonneg m) (abs_nonneg _)) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (hb m) (vm_nonneg m))

end RiemannResearch.Analysis.UnitProbe.MellinSampling

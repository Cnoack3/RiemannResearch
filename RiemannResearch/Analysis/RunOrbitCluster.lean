import RiemannResearch.Analysis.RunOrbitSmall
import RiemannResearch.Analysis.RunBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact component test for finite power sums

Source: user-provided question on larger leading sets. Collapse all
characters having equal m-th powers before testing each residue. The
surviving character may depend on the residue.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns.Orbit
variable {ι : Type*} (s : Finset ι) (q c : ι → ℂ)

/-- The exponent identifies every pair that ever agrees at a positive power. -/
def Resolves (m : ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ d : ℕ, 0 < d → q i ^ d = q j ^ d → q i ^ m = q j ^ m

theorem exists_resolving : ∃ m : ℕ, 0 < m ∧ Resolves s q m := by
  classical
  have h (p : ι × ι) : ∃ k : ℕ, 0 < k ∧
      ∀ d : ℕ, 0 < d → q p.1 ^ d = q p.2 ^ d → q p.1 ^ k = q p.2 ^ k := by
    by_cases he : ∃ n : ℕ, 0 < n ∧ q p.1 ^ n = q p.2 ^ n
    · obtain ⟨n,hn,he⟩ := he
      exact ⟨n,hn,fun _ _ _ => he⟩
    exact ⟨1,one_pos,fun d hd hq => (he ⟨d,hd,hq⟩).elim⟩
  choose k hk hq using h
  refine ⟨∏ p ∈ s ×ˢ s, k p,Finset.prod_pos (fun p _ => hk p),?_⟩
  intro i hi j hj d hd he
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem k (Finset.mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ s ×ˢ s)
  have e : q i ^ k (i,j) = q j ^ k (i,j) := hq (i,j) d hd he
  rw [ht,pow_mul,pow_mul,e]

def cluster (m : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ s with q i ^ m = z ^ m, c i * q i ^ n

def Survives (m : ℕ) : Prop :=
  ∀ r : ℕ, r < m → ∃ i ∈ s, cluster s q c m (q i) r ≠ 0

theorem cluster_step {m : ℕ} (z : ℂ) (n d : ℕ) (hd : m ∣ d) :
    cluster s q c m z (n+d) = cluster s q c m z n * z ^ d := by
  unfold cluster
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : q i ^ m = z ^ m := (Finset.mem_filter.mp hi).2
  obtain ⟨k,rfl⟩ := hd
  rw [pow_add,pow_mul,h,← pow_mul,mul_assoc]

def powerReading (n : ℕ) : ℂ := ∑ i ∈ s, c i * q i ^ n

theorem zero_progression {m r : ℕ}
    (h : ∀ i ∈ s, cluster s q c m (q i) r = 0) (k : ℕ) :
    powerReading s q c (r + m*k) = 0 := by
  classical
  let f := fun i => q i ^ m
  unfold powerReading
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi)]
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  change cluster s q c m (q i) (r + m*k) = 0
  rw [cluster_step s q c _ _ _ (dvd_mul_right _ _),h i hi,zero_mul]

private theorem rare_residue {m r : ℕ} (hm : 0 < m)
    (hq : ∀ i ∈ s, ‖q i‖ = 1) (hmq : Resolves s q m)
    {i : ι} (hi : i ∈ s) (hne : cluster s q c m (q i) r ≠ 0) :
    Rare (fun t a n => (a+n)%m = r ∧ ‖powerReading s q c (a+n)‖ < t) := by
  classical
  let z := q i
  have hz : ‖z‖ = 1 := hq i hi
  let f := cluster s q c m z
  let p := fun (a n : ℕ) => if (a+n)%m = r then f (a+n) else z ^ (a+n)
  have hp (a n d : ℕ) (hd : m ∣ d) : p a (n+d) = p a n * z ^ d := by
    have hh : (a+n+d)%m = (a+n)%m := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
    unfold p
    rw [← Nat.add_assoc,hh]
    split
    · exact cluster_step s q c z _ _ hd
    · exact pow_add _ _ _
  have hb : ∃ b : ℝ, 0 < b ∧ ∀ a n, b ≤ ‖p a n‖ := by
    refine ⟨min 1 ‖f r‖,lt_min one_pos (norm_pos_iff.mpr hne),fun a n => ?_⟩
    unfold p
    split
    · rename_i he
      have h : r + m*((a+n)/m) = a+n := by rw [← he]; exact Nat.mod_add_div _ _
      have h' : f (a+n) = f r * z ^ (m*((a+n)/m)) :=
        (congrArg f h.symm).trans (cluster_step s q c z r _ (dvd_mul_right _ _))
      rw [h',norm_mul,norm_pow,hz,one_pow,mul_one]
      exact min_le_right _ _
    · rw [norm_pow,hz,one_pow]
      exact min_le_left _ _
  let T := s.filter fun j => ¬ q j ^ m = z ^ m
  have hsep (j : ι) (hj : j ∈ T) (d : ℕ) (hd : 0 < d) (he : z ^ d = q j ^ d) : False :=
    (Finset.mem_filter.mp hj).2 (hmq j (Finset.mem_filter.mp hj).1 i hi d hd he.symm)
  have hrare := small_power_sum T q (fun j a => c j * q j ^ a) hm
    (fun j hj => hq j (Finset.mem_filter.mp hj).1) hsep p hp hb
  refine hrare.mono ?_
  rintro t _ a n ⟨he,hl⟩
  have h : p a n + ∑ j ∈ T, c j * q j ^ a * q j ^ n = powerReading s q c (a+n) := by
    unfold p
    rw [if_pos he]
    simp only [mul_assoc,← pow_add]
    exact Finset.sum_filter_add_sum_filter_not s (fun j => q j ^ m = z ^ m)
      (fun j => c j * q j ^ (a+n))
  rwa [h]

/-- Uniform small-value decay holds exactly when no residue loses every
grouped coefficient. The exponent can be chosen by exists_resolving. -/
theorem rare_iff_survives {m : ℕ} (hm : 0 < m) (hq : ∀ i ∈ s, ‖q i‖ = 1)
    (hmq : Resolves s q m) :
    Rare (fun t a n => ‖powerReading s q c (a+n)‖ < t) ↔ Survives s q c m := by
  classical
  constructor
  · intro hh r hr
    by_contra! h
    have hzero := zero_progression s q c h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨e,he,hK⟩ := hh (1 / m) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hK
    let L := N+1
    have hl : 0 < L := Nat.succ_pos _
    have hkl : N ≤ m*L := (Nat.le_succ N).trans (le_mul_of_one_le_left hl.le hm)
    have hk := hN _ hkl e he le_rfl r
    rw [fraction_zero,div_lt_iff₀ (by positivity : (0 : ℝ) < ((m*L : ℕ):ℝ))] at hk
    push_cast at hk
    rw [← mul_assoc,one_div,inv_mul_cancel₀ hm'.ne',one_mul] at hk
    apply hk.not_ge
    apply Nat.cast_le.mpr
    have hinj : Function.Injective (fun k : ℕ => m*k) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hm he
    have hs : L = ((Finset.range L).image (fun k => m*k)).card := by
      rw [Finset.card_image_of_injective _ hinj,Finset.card_range]
    refine hs.le.trans (Finset.card_le_card ?_)
    intro n hn
    obtain ⟨k,hk',rfl⟩ := Finset.mem_image.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk') hm),?_⟩
    simpa only [hzero,norm_zero] using he
  · intro hs
    let P := fun r t (a n : ℕ) => (a+n)%m = r ∧ ‖powerReading s q c (a+n)‖ < t
    have h (r : ℕ) (hr : r ∈ Finset.range m) : Rare (P r) := by
      obtain ⟨i,hi,hne⟩ := hs r (Finset.mem_range.mp hr)
      exact rare_residue s q c hm hq hmq hi hne
    exact (rare_union P _ h).mono fun _ _ a n ht =>
      ⟨(a+n)%m,Finset.mem_range.mpr (Nat.mod_lt _ hm),rfl,ht⟩

#print axioms exists_resolving
#print axioms zero_progression
#print axioms rare_iff_survives
end RiemannResearch.Analysis.PrimeRuns.Orbit

import RiemannResearch.Analysis.TwinJointGram
import Lean.Elab.Tactic.Omega

/-!
# Two disjoint even neighbours for each twin start

Source: the joint Gram question. All sampled sites must stay inside (X,2X].
At the left endpoint the second neighbour is moved inward by four.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinJointGram

def twinSites (X : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun n => n.Prime ∧ (n + 2).Prime

def nextEven (n : ℕ) := n + 1

def otherEven (X n : ℕ) := if X + 1 < n then n - 1 else n + 3

theorem otherEven_cases (X n : ℕ) :
    (X + 1 < n ∧ otherEven X n = n - 1) ∨
    (n ≤ X + 1 ∧ otherEven X n = n + 3) := by
  unfold otherEven
  split <;> omega

theorem prime_mod_ne {n d : ℕ} (hp : n.Prime) (h₁ : 1 < d) (h₂ : d < n) :
    n % d ≠ 0 := by
  intro h
  have hh := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
  omega

theorem twin_site_data {X n : ℕ} (hX : 6 ≤ X) (hn : n ∈ twinSites X) :
    X < n ∧ n ≤ 2 * X ∧ n % 2 = 1 ∧ n % 3 = 2 := by
  obtain ⟨hi,hp,hq⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have ha := prime_mod_ne (d := 2) hp (by omega) (by omega)
  have hb := prime_mod_ne (d := 3) hp (by omega) (by omega)
  have hc := prime_mod_ne (d := 3) hq (by omega) (by omega)
  omega

theorem mate_data {X n : ℕ} (hX : 6 ≤ X) (hn : n ∈ twinSites X) :
    nextEven n ∈ Ioc X (2 * X) ∧ nextEven n % 2 = 0 ∧
    otherEven X n ∈ Ioc X (2 * X) ∧ otherEven X n % 2 = 0 := by
  obtain ⟨hl,hu,ho,_⟩ := twin_site_data hX hn
  simp only [nextEven,mem_Ioc]
  rcases otherEven_cases X n with h | h <;> omega

theorem masks_at_even {n : ℕ} (hn : 2 < n) (he : n % 2 = 0) :
    mask 0 n = 0 ∧ mask 2 n = 0 := by
  have hp : ¬ n.Prime := fun h => prime_mod_ne h (by omega : 1 < 2) hn he
  have hq : ¬ (n + 2).Prime := fun h =>
    prime_mod_ne h (by omega : 1 < 2) (by omega) (by omega)
  simp [mask,hp,hq]

theorem mate_masks {X n : ℕ} (hX : 6 ≤ X) (hn : n ∈ twinSites X) :
    (mask 0 (nextEven n) = 0 ∧ mask 2 (nextEven n) = 0) ∧
    (mask 0 (otherEven X n) = 0 ∧ mask 2 (otherEven X n) = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := mate_data hX hn
  have hl := (mem_Ioc.mp ha).1
  have hr := (mem_Ioc.mp hc).1
  exact ⟨masks_at_even (by omega) hb, masks_at_even (by omega) hd⟩

theorem triple_sum_le {X : ℕ} (hX : 6 ≤ X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ twinSites X, (f n + f (nextEven n) + f (otherEven X n))) ≤
      ∑ n ∈ Ioc X (2 * X), f n := by
  let E := twinSites X
  have hu : Set.InjOn nextEven (↑E : Set ℕ) := by
    intro a _ b _ h
    unfold nextEven at h
    omega
  have hv : Set.InjOn (otherEven X) (↑E : Set ℕ) := by
    intro a ha b hb h
    have hm := (twin_site_data hX ha).2.2.2
    have hn := (twin_site_data hX hb).2.2.2
    rcases otherEven_cases X a with h₁ | h₁ <;>
      rcases otherEven_cases X b with h₂ | h₂ <;> omega
  have hd : Disjoint E (E.image nextEven) := by
    rw [disjoint_left]
    intro a ha him
    obtain ⟨b,hb,rfl⟩ := mem_image.mp him
    have h₁ := (twin_site_data hX ha).2.2.1
    have h₂ := (mate_data hX hb).2.1
    omega
  have he : Disjoint (E ∪ E.image nextEven) (E.image (otherEven X)) := by
    rw [disjoint_left]
    intro a ha him
    obtain ⟨b,hb,rfl⟩ := mem_image.mp him
    rcases mem_union.mp ha with h | h
    · have h₁ := (twin_site_data hX h).2.2.1
      have h₂ := (mate_data hX hb).2.2.2
      omega
    · obtain ⟨a,hsite,hab⟩ := mem_image.mp h
      have h₁ := (twin_site_data hX hsite).2.2.2
      have h₂ := (twin_site_data hX hb).2.2.2
      unfold nextEven at hab
      rcases otherEven_cases X b with h₃ | h₃ <;> omega
  have hs : E ∪ E.image nextEven ∪ E.image (otherEven X) ⊆ Ioc X (2 * X) := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · rcases mem_union.mp h with hi | hi
      · exact (mem_filter.mp hi).1
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
        exact (mate_data hX hb).1
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact (mate_data hX hb).2.2.1
  have hh := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)
  rw [sum_union he,sum_union hd,sum_image hu,sum_image hv] at hh
  simpa only [sum_add_distrib,E] using hh

end RiemannResearch.Analysis.TwinJointGram

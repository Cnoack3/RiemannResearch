import RiemannResearch.Analysis.TwoHeightGram
import RiemannResearch.Analysis.FMZPrimeBlocks
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summable weights on the unmatched shift-two band

Both orientations of a positive prime difference are charged to the
smaller prime. This uses fixed-shift sparsity without any uniform sieve
estimate in the shift. The excluded equal-site column would invalidate
that argument. The matching column is removed only in the error.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace RiemannResearch.Analysis.GramDistanceMass
open TwoHeightGram FMZPrimeBlocks

def sites (X : ℕ) : Finset (ℕ × ℕ) :=
  ((lower X) ×ˢ (upper X)).filter fun t => t.2 ∈ (band X t.1).erase (t.1+2)

def gap (t : ℕ × ℕ) : ℕ := t.1 - t.2 + (t.2 - t.1)

def miss (t : ℕ × ℕ) : ℕ := t.1 + 2 - t.2 + (t.2 - (t.1+2))

private def key (t : ℕ × ℕ) : ℕ × Bool :=
  if t.1 < t.2 then (t.1,true) else (t.2,false)

private theorem properties {X : ℕ} {t : ℕ × ℕ} (ht : t ∈ sites X) :
    0 < gap t ∧ 0 < miss t ∧ gap t ≤ 3 * miss t ∧
      (key t).1 ∈ shiftSet X (gap t) := by
  rcases t with ⟨p,q⟩
  obtain ⟨hpq,he⟩ := mem_filter.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hp',pp⟩ := mem_filter.mp hp
  obtain ⟨hq',pq⟩ := mem_filter.mp hq
  obtain ⟨pl,pr⟩ := mem_Ioc.mp hp'
  obtain ⟨ql,qr⟩ := mem_Ioc.mp hq'
  obtain ⟨hne,hb⟩ := mem_erase.mp he
  have hdiag := (mem_filter.mp hb).2.1
  dsimp only [gap, miss, key] at *
  refine ⟨by omega, by omega, by omega, ?_⟩
  split
  · change p ∈ shiftSet X (p-q+(q-p))
    rw [shiftSet, mem_filter, show p+(p-q+(q-p)) = q by omega]
    exact ⟨hp,pq,qr⟩
  · change q ∈ shiftSet X (p-q+(q-p))
    rw [shiftSet, mem_filter, show q+(p-q+(q-p)) = p by omega]
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pq⟩,pp,by omega⟩

theorem fiber_bound (X h : ℕ) :
    ((sites X).filter fun t => gap t = h).card ≤ (shiftSet X h).card * 2 := by
  let R := (shiftSet X h) ×ˢ (univ : Finset Bool)
  have hc : R.card = (shiftSet X h).card * 2 := by simp [R]
  rw [← hc]
  apply card_le_card_of_injOn key
  · intro t ht
    obtain ⟨ht',hh⟩ := mem_filter.mp ht
    exact mem_product.mpr ⟨hh ▸ (properties ht').2.2.2,mem_univ _⟩
  · rintro ⟨p,q⟩ ht ⟨a,b⟩ hu he
    have h1 := (mem_filter.mp ht).2
    have h2 := (mem_filter.mp hu).2
    dsimp only [gap] at h1 h2
    dsimp only [key] at he
    split_ifs at he <;> simp at he <;> apply Prod.ext <;> dsimp <;> omega

private def bucket (F : ℕ → ℕ × ℕ → ℝ) (X h : ℕ) : ℝ :=
  scale X * ∑ t ∈ (sites X).filter (fun t => gap t = h), F X t

private theorem regroup (F : ℕ → ℕ × ℕ → ℝ) (X : ℕ) :
    (∑' h, bucket F X h) = scale X * ∑ t ∈ sites X, F X t := by
  rw [tsum_eq_sum (s := (sites X).image gap)]
  · unfold bucket
    rw [← Finset.mul_sum, sum_fiberwise_of_maps_to
      (fun t ht => mem_image_of_mem gap ht : ∀ t ∈ sites X, gap t ∈ (sites X).image gap)]
  · intro h hh
    have h0 : ((sites X).filter fun t => gap t = h) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      exact hh (mem_image.mpr ⟨t,mem_filter.mp ht⟩)
    simp [bucket,h0]

/-- Signed marks can change with the block. Only their summable envelope
in the unshifted prime difference is fixed. -/
theorem summable_transfer (F : ℕ → ℕ × ℕ → ℝ) (w : ℕ → ℝ)
    (hw : Summable w) (hw0 : ∀ h, 0 ≤ w h)
    (hF : ∀ X, ∀ t ∈ sites X, |F X t| ≤ w (gap t)) :
    Tendsto (fun X => scale X * ∑ t ∈ sites X, F X t) atTop (𝓝 0) := by
  have hb (X h : ℕ) : ‖bucket F X h‖ ≤ pairMass X h * (2 * w h) := by
    rw [Real.norm_eq_abs, bucket, abs_mul, abs_of_nonneg (scale_nonneg X)]
    calc
      _ ≤ scale X * ∑ t ∈ (sites X).filter (fun t => gap t = h), w h := by
        apply mul_le_mul_of_nonneg_left _ (scale_nonneg X)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro t ht
        obtain ⟨ht',hh⟩ := mem_filter.mp ht
        exact hh ▸ hF X t ht'
      _ ≤ scale X * ((((shiftSet X h).card * 2 : ℕ) : ℝ) * w h) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fiber_bound X h)) (hw0 h))
          (scale_nonneg X)
      _ = _ := by unfold pairMass; push_cast; ring
  have hl (h : ℕ) : Tendsto (fun X => bucket F X h) atTop (𝓝 0) := by
    by_cases hz : h = 0
    · subst h
      have empty (X : ℕ) : ((sites X).filter fun t => gap t = 0) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨ht',he⟩ := mem_filter.mp ht
        exact (properties ht').1.ne' he
      simp only [bucket,empty,sum_empty,mul_zero]
      exact tendsto_const_nhds
    have ht := (sparse_pairs (Nat.pos_of_ne_zero hz)).mul_const (2 * w h)
    rw [zero_mul] at ht
    exact squeeze_zero_norm (fun X => hb X h) ht
  have hd : ∀ᶠ X : ℕ in atTop, ∀ h, ‖bucket F X h‖ ≤ 4 * w h := by
    filter_upwards [mass_one.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with X hx
    intro h
    have hm : pairMass X h ≤ 2 := by
      refine le_trans ?_ hx.le
      simp only [mass, sum_const, nsmul_eq_mul, mul_one, pairMass]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (scale_nonneg X)
    refine (hb X h).trans ?_
    have h0 := hw0 h
    linarith only [mul_le_mul_of_nonneg_right hm h0]
  have hs := tendsto_tsum_of_dominated_convergence (f := bucket F) (g := fun _ => (0 : ℝ))
    (hw.mul_left 4) hl hd
  simpa only [regroup, tsum_zero] using hs

/-- The squared reciprocal distance to the match has negligible mass
at prime density scale, with both shifted endpoints retained. -/
theorem inverse_square :
    Tendsto (fun X => scale X * ∑ t ∈ sites X, 1 / (miss t : ℝ)^2) atTop (𝓝 0) := by
  refine summable_transfer (fun _ t => 1 / (miss t : ℝ)^2)
    (fun h => 9 * (1 / (h : ℝ)^2))
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 9)
    (fun _ => by positivity) ?_
  intro X t ht
  obtain ⟨hg,hm,hle,_⟩ := properties ht
  have g : 0 < (gap t : ℝ) := Nat.cast_pos.mpr hg
  have m : 0 < (miss t : ℝ) := Nat.cast_pos.mpr hm
  have he : (gap t : ℝ) ≤ 3 * (miss t : ℝ) := by exact_mod_cast hle
  rw [abs_of_pos (by positivity : 0 < 1 / (miss t : ℝ)^2), ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [pow_le_pow_left₀ g.le he 2]

/--
info: 'RiemannResearch.Analysis.GramDistanceMass.fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiber_bound

/--
info: 'RiemannResearch.Analysis.GramDistanceMass.summable_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms summable_transfer

/--
info: 'RiemannResearch.Analysis.GramDistanceMass.inverse_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inverse_square

end RiemannResearch.Analysis.GramDistanceMass

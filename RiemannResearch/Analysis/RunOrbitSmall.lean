import RiemannResearch.Analysis.RunRecurrentCube
import RiemannResearch.Analysis.RunObservationDensity
import RiemannResearch.Analysis.RunBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform small values of finite power sums

Source: user-provided compact-orbit problem. We use the finite-return
argument of RunRecurrentCube with a common small-value threshold, uniform
over initial points. A distinguished part may contain several characters
which coincide after taking a common power. Its norm must stay bounded
away from zero. The other characters need only be separated from that
part, not from each other.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
namespace Orbit
variable {X : Type*}

/-- Threshold and minimum block length independent of the initial point. -/
def Rare (P : ℝ → X → ℕ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ K : ℕ in atTop,
    ∀ t : ℝ, 0 < t → t ≤ ε → ∀ x : X, runFraction (P t x) 0 K < δ

theorem fraction_zero (P : ℕ → Prop) [DecidablePred P] (K : ℕ) :
    runFraction P 0 K = (((Finset.range K).filter P).card : ℝ) / K := by
  simp [runFraction,runCount]

theorem fraction_mono {P Q : ℕ → Prop} (hsub : ∀ n, P n → Q n) (K : ℕ) :
    runFraction P 0 K ≤ runFraction Q 0 K := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
  apply Nat.cast_le.mpr
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn,h0,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hn,h0,hsub n hp⟩

theorem Rare.mono {P Q : ℝ → X → ℕ → Prop} (h : Rare Q)
    (hsub : ∀ t : ℝ, 0 < t → ∀ x n, P t x n → Q t x n) : Rare P := by
  intro δ hδ
  obtain ⟨ε,he,hh⟩ := h δ hδ
  refine ⟨ε,he,?_⟩
  filter_upwards [hh] with K hK t ht hte x
  refine lt_of_le_of_lt ?_ (hK t ht hte x)
  exact fraction_mono (hsub t ht x) K

theorem rare_union (P : ℕ → ℝ → X → ℕ → Prop) (S : Finset ℕ)
    (h : ∀ d ∈ S, Rare (P d)) :
    Rare (fun t x n => ∃ d ∈ S, P d t x n) := by
  induction S using Finset.induction_on with
  | empty =>
    intro δ hδ
    exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ _ =>
      by simpa [runFraction,runCount] using hδ⟩
  | @insert i S _ ih =>
    intro δ hδ
    obtain ⟨e,he,he'⟩ := h i (Finset.mem_insert_self _ _) _ (half_pos hδ)
    obtain ⟨f,hf,hf'⟩ := ih (fun d hd => h d (Finset.mem_insert_of_mem hd)) _ (half_pos hδ)
    refine ⟨min e f,lt_min he hf,?_⟩
    filter_upwards [he',hf'] with K ha hb t ht hte x
    have hsum := add_lt_add (ha t ht (hte.trans (min_le_left _ _)) x)
      (hb t ht (hte.trans (min_le_right _ _)) x)
    rw [add_halves] at hsum
    refine lt_of_le_of_lt (fraction_cover ?_ 0 K) hsum
    rintro n ⟨d,hd,hp⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Or.inl hp
    · exact Or.inr ⟨d,hd,hp⟩

private theorem rare_returns {P : ℝ → X → ℕ → Prop}
    (h : ∀ d : ℕ, 0 < d → Rare (fun t x n => P t x n ∧ P t x (n+d))) :
    Rare P := by
  intro δ hδ
  obtain ⟨q,hq⟩ := exists_nat_gt (4 / δ)
  have hqp : 0 < (q : ℝ) := lt_trans (by positivity) hq
  have hq' : 0 < q := by exact_mod_cast hqp
  obtain ⟨ε,he,hh⟩ := rare_union (fun d t x n => P t x n ∧ P t x (n+d))
    (Finset.Icc 1 q) (fun d hd => h d (Finset.mem_Icc.mp hd).1) _ (half_pos hδ)
  refine ⟨ε,he,?_⟩
  filter_upwards [hh,eventually_ge_atTop q] with L hL hqL t ht hte x
  let R := fun r => ∃ d ∈ Finset.Icc 1 q, P t x r ∧ P t x (r+d)
  let Q := fun r => P t x r ∧ ¬ R r
  have hl : 0 < (L : ℝ) := by exact_mod_cast hq'.trans_le hqL
  have hs (m n : ℕ) (_ : 0 ≤ m) (hmn : m < n) (hm : Q m) (hn : Q n) : m + q ≤ n := by
    by_contra! _
    exact hm.2 ⟨n-m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hm.1,
      by simpa only [Nat.add_sub_of_le hmn.le] using hn.1⟩
  have hc : (runCount Q 0 L : ℝ) ≤ ((L / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show runCount Q 0 L ≤ L / q + 1 by
      simpa using runCount_of_spacing hq' hs 0 L)
  have hd : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / q :=
    (le_div_iff₀ hqp).mpr (by exact_mod_cast Nat.div_mul_le_self L q)
  have h₁ : 1 ≤ (L : ℝ) / q := (one_le_div hqp).mpr (by exact_mod_cast hqL)
  have h₂ : (L : ℝ) / q < δ / 4 * L := by
    rw [div_lt_iff₀ hqp]
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hq) hl]
  have hm : runFraction Q 0 L < δ / 2 := by
    rw [runFraction, div_lt_iff₀ hl]
    linarith only [hc,hd,h₁,h₂]
  have hh' := add_lt_add hm (hL t ht hte x)
  rw [add_halves] at hh'
  refine lt_of_le_of_lt (fraction_cover (Q := Q) (R := R) ?_ 0 L) hh'
  intro r hp
  by_cases hr : R r
  · exact Or.inr hr
  · exact Or.inl ⟨hp,hr⟩

private theorem rare_multiples {P : ℝ → X → ℕ → Prop} {m : ℕ} (hm : 0 < m)
    (h : ∀ d : ℕ, 0 < d → m ∣ d → Rare (fun t x n => P t x n ∧ P t x (n+d))) :
    Rare P := by
  let Q := fun i t x n => n % m = i ∧ P t x n
  have hr (i : ℕ) : Rare (Q i) := by
    apply rare_returns
    intro d hd
    by_cases he : m ∣ d
    · exact (h d hd he).mono fun _ _ _ _ hp => ⟨hp.1.2,hp.2.2⟩
    intro δ hδ
    refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    intro K t _ _ x
    have hno (n : ℕ) : ¬ (Q i t x n ∧ Q i t x (n+d)) := by
      rintro ⟨⟨ha,_⟩,⟨hb,_⟩⟩
      have hmod : Nat.ModEq m n (n+d) := ha.trans hb.symm
      have hdiv := (Nat.modEq_iff_dvd' (Nat.le_add_right n d)).mp hmod
      exact he (by simpa using hdiv)
    simpa [runFraction,runCount,hno] using hδ
  exact (rare_union Q (Finset.range m) (fun i _ => hr i)).mono
    fun _ _ _ n hp => ⟨n%m,Finset.mem_range.mpr (Nat.mod_lt n hm),rfl,hp⟩

/-- One cluster at step m has a uniform lower bound. Extra terms can
have arbitrary mutual coincidences, even identical phase steps. -/
theorem small_power_sum {ι : Type*} (s : Finset ι) (q : ι → ℂ)
    (c : ι → X → ℂ) {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hq : ∀ i ∈ s, ‖q i‖ = 1)
    (hsep : ∀ i ∈ s, ∀ d : ℕ, 0 < d → z ^ d ≠ q i ^ d)
    (p : X → ℕ → ℂ) (hstep : ∀ x n d, m ∣ d → p x (n+d) = p x n * z ^ d)
    (hmin : ∃ b : ℝ, 0 < b ∧ ∀ x n, b ≤ ‖p x n‖) :
    Rare (fun t x n => ‖p x n + ∑ i ∈ s, c i x * q i ^ n‖ < t) := by
  classical
  induction s using Finset.induction_on generalizing p c with
  | empty =>
    intro δ hδ
    obtain ⟨b,hb,hb'⟩ := hmin
    refine ⟨b,hb,Eventually.of_forall ?_⟩
    intro K t _ hte x
    have hn (n : ℕ) : ¬ ‖p x n‖ < t := not_lt.mpr (hte.trans (hb' x n))
    simpa [runFraction,runCount,hn] using hδ
  | @insert i s hi ih =>
    apply rare_multiples hm
    intro d hd hmd
    let w := q i ^ d
    let a := z ^ d - w
    have ha : 0 < ‖a‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr (hsep i (Finset.mem_insert_self _ _) d hd))
    have hw : ‖w‖ = 1 := by rw [show w = q i ^ d from rfl,norm_pow,
      hq i (Finset.mem_insert_self _ _),one_pow]
    let b := fun j x => c j x * (q j ^ d - w)
    let g := fun x n => p x n * a
    have hg (x : X) (n k : ℕ) (hk : m ∣ k) : g x (n+k) = g x n * z ^ k := by
      unfold g
      rw [hstep x n k hk,mul_right_comm]
    obtain ⟨u,hu,hu'⟩ := hmin
    have hlow : ∃ v : ℝ, 0 < v ∧ ∀ x n, v ≤ ‖g x n‖ := by
      refine ⟨u * ‖a‖,mul_pos hu ha,fun x n => ?_⟩
      rw [show g x n = p x n * a from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_right (hu' x n) ha.le
    have hr := ih b (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (fun j hj => hsep j (Finset.mem_insert_of_mem hj)) g hg hlow
    let f := fun x n => p x n + ∑ j ∈ insert i s, c j x * q j ^ n
    have hid (x : X) (n : ℕ) :
        g x n + ∑ j ∈ s, b j x * q j ^ n = f x (n+d) - f x n * w := by
      have he : (∑ j ∈ s, b j x * q j ^ n) =
          (∑ j ∈ s, c j x * q j ^ (n+d)) - (∑ j ∈ s, c j x * q j ^ n) * w := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [b]; rw [pow_add]; ring
      rw [he]
      unfold f g a w
      rw [Finset.sum_insert hi,Finset.sum_insert hi,hstep x n d hmd,pow_add]
      ring
    intro δ hδ
    obtain ⟨e,he,he'⟩ := hr δ hδ
    refine ⟨e/2,half_pos he,?_⟩
    filter_upwards [he'] with K hK t ht hte x
    refine lt_of_le_of_lt ?_ (hK (t+t) (add_pos ht ht) (by linarith) x)
    apply fraction_mono
    intro n hn
    change ‖g x n + ∑ j ∈ s, b j x * q j ^ n‖ < t+t
    rw [hid]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    rw [norm_mul,hw,mul_one]
    exact add_lt_add hn.2 hn.1

#print axioms small_power_sum
end Orbit
end RiemannResearch.Analysis.PrimeRuns

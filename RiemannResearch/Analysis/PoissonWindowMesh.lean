import RiemannResearch.Analysis.XiOverlapKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite positive Poisson tests for bounded windows

Source: user-provided argument, *Prime powers, zeta ordinates and the twin-prime
surplus*, pp. 12–13, for the joint observation question. Here the bandwidth
can be any positive real. A mesh of width h gives a lower bound inside the
interval, while outside a fixed enlargement each term costs O(h²) times
one common integrable weight. The mesh is fixed before taking a height limit.
-/

noncomputable section
open Set
namespace RiemannResearch.Analysis.PoissonWindow
open XiOverlap

/-- Finite positive linear combinations of Poisson kernels. The factor π
is absorbed in the coefficient, so the kernel here is K. -/
inductive Probe where
  | atom (x a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w)
  | add (p q : Probe)

def Probe.test : Probe → ℝ → ℝ
  | .atom x a w _ _, y => w * K a (x - y)
  | .add p q, y => p.test y + q.test y

theorem Probe.nonneg (p : Probe) (y : ℝ) : 0 ≤ p.test y := by
  induction p with
  | atom x a w ha hw => exact mul_nonneg hw (K_pos ha _).le
  | add p q hp hq => exact add_nonneg hp hq

theorem Probe.continuous (p : Probe) : Continuous p.test := by
  induction p with
  | atom x a w ha hw =>
    exact continuous_const.mul ((K_cont ha).comp (continuous_const.sub continuous_id))
  | add p q hp hq => exact hp.add hq

def anchor (e : ℝ) (he : 0 ≤ e) := Probe.atom 0 1 e one_pos he

/-- Separate two sets to arbitrary accuracy relative to the same anchor. -/
def Separates (B C : Set ℝ) : Prop :=
  ∀ M e : ℝ, 0 < M → 0 < e → ∃ p : Probe,
    (∀ y ∈ B, M ≤ p.test y) ∧ (∀ y ∉ C, p.test y ≤ e * K 1 (0 - y))

theorem separates_empty : Separates ∅ ∅ := by
  intro M e _ he
  exact ⟨anchor e he.le, fun _ h => h.elim, fun _ _ => le_rfl⟩

theorem Separates.union {B C D E : Set ℝ} (h : Separates B C) (g : Separates D E) :
    Separates (B ∪ D) (C ∪ E) := by
  intro M e hm he
  obtain ⟨p, hp, hp'⟩ := h M _ hm (half_pos he)
  obtain ⟨q, hq, hq'⟩ := g M _ hm (half_pos he)
  refine ⟨.add p q, ?_, ?_⟩
  · rintro y (hy|hy)
    · exact (hp y hy).trans (le_add_of_nonneg_right (q.nonneg y))
    · exact (hq y hy).trans (le_add_of_nonneg_left (p.nonneg y))
  · intro y hy
    rw [Probe.test]
    have ht := add_le_add (hp' y (fun h => hy (.inl h))) (hq' y (fun h => hy (.inr h)))
    linarith

private def cost (R d : ℝ) := 2 + (1 + 2 * R ^ 2) / d ^ 2

private theorem tail {c y R d h M : ℝ} (hc : |c| ≤ R) (hd : 0 < d)
    (hy : d ≤ |c-y|) (hh : 0 < h) (hm : 0 < M) :
    2*M*h * K h (c-y) ≤ 2*M*h^2 * cost R d * K 1 (0-y) := by
  have hc' := sq_le_sq.mpr (hc.trans (le_abs_self R))
  have hy' := sq_le_sq.mpr (by rwa [abs_of_pos hd] : |d| ≤ |c-y|)
  have hb : 1 + (0-y)^2 ≤ cost R d * (h^2 + (c-y)^2) := by
    have hx : 1 + 2 * R^2 ≤ (1 + 2 * R^2) / d^2 * (h^2 + (c-y)^2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < d^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    unfold cost
    nlinarith [sq_nonneg (2*c-y), sq_nonneg h]
  unfold K
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*M*h^2) using 1 <;> ring

private theorem grid (a b M h d : ℝ) (hm : 0 < M) (hh : 0 < h) (hd : 0 < d)
    (n : ℕ) (hn : a + n*h ≤ b) :
    ∃ p : Probe, (∀ y ∈ Ioc a (a+n*h), M ≤ p.test y) ∧
      (∀ y ∉ Ioc (a-d) (b+d),
        p.test y ≤ n * (2*M*h^2 * cost (|a|+|b|) d * K 1 (0-y))) := by
  induction n with
  | zero =>
    refine ⟨anchor 0 le_rfl, ?_, ?_⟩
    · simp
    · simp [anchor, Probe.test]
  | succ n ih =>
    push_cast at hn ⊢
    let c := a + n*h
    have hac : a ≤ c := le_add_of_nonneg_right (by positivity)
    have hcb : c ≤ b := by unfold c; nlinarith
    obtain ⟨p, hp, hp'⟩ := ih hcb
    let q := Probe.atom c h (2*M*h) hh (by positivity)
    refine ⟨.add p q, ?_, ?_⟩
    · intro y hy
      rcases le_or_gt y c with h₁|h₁
      · exact (hp y ⟨hy.1,h₁⟩).trans (le_add_of_nonneg_right (q.nonneg y))
      · apply le_add_of_nonneg_of_le (p.nonneg y)
        change M ≤ 2*M*h * (h / (h^2 + (c-y)^2))
        have h₂ : y ≤ c+h := by unfold c; linarith [hy.2]
        have hs : (c-y)^2 ≤ h^2 := by nlinarith
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hs hm.le]
    · intro y hy
      have hc : |c| ≤ |a|+|b| := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
      have hdist : d ≤ |c-y| := by
        by_cases h₁ : a-d < y
        · have h₂ : b+d < y := lt_of_not_ge fun h₂ => hy ⟨h₁,h₂⟩
          linarith [neg_le_abs (c-y)]
        · linarith [le_abs_self (c-y)]
      rw [Probe.test, add_mul, one_mul]
      exact add_le_add (hp' y hy) (tail hc hd hdist hh hm)

theorem separates_Ioc {a b d : ℝ} (hab : a < b) (hd : 0 < d) :
    Separates (Ioc a b) (Ioc (a-d) (b+d)) := by
  intro M e hm he
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M*(b-a)^2 * cost (|a|+|b|) d / e)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by unfold cost; positivity) hn
  let h := (b-a) / (n:ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hn'
  have heq : a + n * h = b := by unfold h; field_simp; ring
  obtain ⟨p,hp,hp'⟩ := grid a b M h d hm hh hd n heq.le
  rw [heq] at hp
  refine ⟨p,hp,fun y hy => (hp' y hy).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (K_pos one_pos _).le
  calc
    _ = 2*M*(b-a)^2 * cost (|a|+|b|) d / n := by unfold h; field_simp
    _ ≤ e := (div_le_iff₀ hn').mpr (by simpa only [mul_comm e] using ((div_lt_iff₀ he).mp hn).le)

end RiemannResearch.Analysis.PoissonWindow

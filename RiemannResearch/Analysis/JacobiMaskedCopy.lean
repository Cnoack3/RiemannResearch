import RiemannResearch.Analysis.GuinandTensorJump
import RiemannResearch.Analysis.GuinandStability
import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.OrdinateBandResolvent
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Copying a masked digit on the decoded Jacobi packet

Source: user's tensor question and the label-copying construction in
OpenAI, The extended Riemann hypothesis for Dedekind zeta functions,
11 December 2026, outline, "From matrix rank to tensor functionals".
We use the matrix flattening over an arbitrary field. The rank gain
is twice the dyadic twin count. Its cofinal positivity is open.
-/
noncomputable section
open Finset Filter Zeta23
namespace RiemannResearch.Analysis.JacobiGap
open OrdinateJacobi PrimorialProjection TwinDelta TwinPowerTransfer CalibratedTwins

variable (F : Type) [Field F]

def labelMatrix {ι κ : Type} [DecidableEq κ] (f : ι → κ) : Matrix ι κ F :=
  Matrix.of fun i j => if f i = j then 1 else 0

theorem rank_labels {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Surjective f) : (labelMatrix F f).rank = Fintype.card κ := by
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  classical
  have h : labelMatrix F g * labelMatrix F f = (1 : Matrix κ κ F) := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (g i)]
    · simp [labelMatrix,hg i,Matrix.one_apply]
    · intro b _ hb
      simp [labelMatrix,Ne.symm hb]
    · simp
  have hle := Matrix.rank_mul_le_right (labelMatrix F g) (labelMatrix F f)
  rw [h,Matrix.rank_one] at hle
  exact le_antisymm (Matrix.rank_le_card_width _) hle

def hide (v b : Bool) : Bool := if v then !b else b

theorem unhide (v c : Bool) : hide v (hide v c) = c := by cases v <;> cases c <;> rfl

def shift (A : Finset ℕ) := A.image fun n => n + 2
def cover (A : Finset ℕ) := A ∪ shift A

theorem shift_card (A : Finset ℕ) : (shift A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

def siteLabel (A : Finset ℕ) (p : ↥A) (v : Bool) : ↥(cover A) :=
  if v then ⟨p.val + 2,mem_union.mpr (.inr (mem_image.mpr ⟨p.val,p.property,rfl⟩))⟩
  else ⟨p.val,mem_union.mpr (.inl p.property)⟩

def hiddenLabel (A : Finset ℕ) (i : ↥A × Bool × Bool) : ↥(cover A) × Bool :=
  (siteLabel A i.1 i.2.1,hide i.2.1 i.2.2)

/-- After copying v, the column (p+2v,v,c) is equivalently indexed by (p,v,c). -/
def copiedLabel (A : Finset ℕ) (i : ↥A × Bool × Bool) : ↥A × Bool × Bool :=
  (i.1,i.2.1,hide i.2.1 i.2.2)

theorem hidden_onto (A : Finset ℕ) : Function.Surjective (hiddenLabel A) := by
  rintro ⟨⟨y,hy⟩,c⟩
  rcases mem_union.mp hy with h|h
  · exact ⟨(⟨y,h⟩,false,c),rfl⟩
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    refine ⟨(⟨p,hp⟩,true,hide true c),?_⟩
    exact Prod.ext rfl (unhide true c)

theorem copied_onto (A : Finset ℕ) : Function.Surjective (copiedLabel A) := by
  rintro ⟨p,v,c⟩
  exact ⟨(p,v,hide v c),Prod.ext rfl (Prod.ext rfl (unhide v c))⟩

theorem rank_comparison (A : Finset ℕ) :
    (labelMatrix F (hiddenLabel A)).rank + 2 * (A ∩ shift A).card =
    (labelMatrix F (copiedLabel A)).rank := by
  rw [rank_labels F _ (hidden_onto A),rank_labels F _ (copied_onto A)]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  unfold cover
  have h := card_union_add_card_inter A (shift A)
  rw [shift_card] at h
  omega

open scoped Classical in
def supportBits (X : ℕ) (r : ℕ → ℝ) :=
  (Ioc X (2 * X + 2)).filter (Detect r)

variable {X : ℕ} {r : ℕ → ℝ}

theorem support_mem (hr : Recovered X r) (n : ℕ) :
    n ∈ supportBits X r ↔ X < n ∧ n ≤ 2 * X + 2 ∧ n.Prime := by
  classical
  rw [supportBits,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.1.1,h.1.2,(hr.primes _ h.1.1 h.1.2).mp h.2⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,(hr.primes _ h.1 h.2.1).mpr h.2.2⟩⟩

theorem overlap_exact (hr : Recovered X r) :
    (supportBits X r ∩ shift (supportBits X r)).card = delta X := by
  have h : supportBits X r ∩ shift (supportBits X r) =
      shift ((block X).filter fun n => n.Prime ∧ (n + 2).Prime) := by
    ext n
    simp only [mem_inter,shift,mem_image,mem_filter,block,mem_Ioc,support_mem hr]
    constructor
    · rintro ⟨⟨_,hu,hq⟩,p,⟨hl,_,hp⟩,rfl⟩
      exact ⟨p,⟨⟨hl,by omega⟩,hp,hq⟩,rfl⟩
    · rintro ⟨p,⟨⟨hl,hu⟩,hp,hq⟩,rfl⟩
      exact ⟨⟨by omega,by omega,hq⟩,p,⟨hl,by omega,hp⟩,rfl⟩
  rw [h,shift_card]
  rfl

def copyGain (A : Finset ℕ) : Prop :=
  (labelMatrix F (hiddenLabel A)).rank < (labelMatrix F (copiedLabel A)).rank

theorem gain_iff (hr : Recovered X r) :
    copyGain F (supportBits X r) ↔ 0 < delta X := by
  have h := rank_comparison F (supportBits X r)
  rw [overlap_exact hr] at h
  unfold copyGain
  omega

theorem gain_threshold (hx : 3 ≤ X) (hr : Recovered X r) :
    copyGain F (supportBits X r) ↔ -inverseSum X r < tensor (2 * X) X r :=
  (gain_iff F hr).trans (negative_threshold hx hr).symm

theorem actual_copy (rh : RiemannHypothesis) {η : ℕ → ℝ} {P : ℕ → Packet}
    (hp : ∀ᶠ X in atTop, 0 < η X ∧ Near X (η X) (P X)) :
    (∃ᶠ X in atTop, copyGain F (supportBits X (read X (η X) (P X)))) ↔ Twins := by
  rw [← actual_iff rh hp]
  have h : ∀ᶠ X in atTop, copyGain F (supportBits X (read X (η X) (P X))) ↔
      0 < tensor (2 * X) X (read X (η X) (P X)) := by
    filter_upwards [uniform_ball rh,hp,eventually_ge_atTop (3 : ℕ)] with X hu hX hx
    have hr := hu _ hX.1 _ hX.2
    exact (gain_iff F hr).trans (tensor_sign hx hr).symm
  exact ⟨fun f => (f.and_eventually h).mono fun _ e => e.2.mp e.1,
    fun f => (f.and_eventually h).mono fun _ e => e.2.mpr e.1⟩

run_cmd do
  for decl in [``rank_labels,``rank_comparison,``overlap_exact,``gain_iff,``gain_threshold,
      ``actual_copy] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end

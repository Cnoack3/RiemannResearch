import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Convert
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite diagonal determinant comparison in the normalized prime Gram window program.
A pair encodes one eigenvalue and the mark from a diagonal perturbation.
The trace and marked terms are kept separately, including at eigenvalue one.
See GramDetVariation and GramFredholmWindow for the noncommuting matrix
argument and trace-norm comparison, and the accompanying moving window note.
-/

namespace RiemannResearch.Analysis.PrimeGramWindow
noncomputable section

def z : List (ℝ × ℝ) → ℝ
  | [] => 1
  | p :: ps => (1-p.1)*z ps

def single (b : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (1-p.1)*single b ps + p.1*z ps*b p.2

theorem zero_one_weights (ps : List (ℝ × ℝ))
    (hx : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ 1) :
    0 ≤ z ps ∧ 0 ≤ single (fun _ => 1) ps ∧
    z ps + single (fun _ => 1) ps ≤ 1 := by
  induction ps with
  | nil => simp [z,single]
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := hx p (by simp)
    obtain ⟨ha,hb,hs⟩ := ih (fun q hq => hx q (List.mem_cons_of_mem p hq))
    have hc := sub_nonneg.mpr hp'
    simp only [z, single, mul_one]
    exact ⟨mul_nonneg hc ha, add_nonneg (mul_nonneg hc hb) (mul_nonneg hp ha),
      by linarith [mul_nonneg hp hb]⟩

theorem directional_det_bound (ps : List (ℝ × ℝ)) {t M : ℝ}
    (hx : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ 1)
    (hv : ∀ p ∈ ps, p.2 ≤ M) (hm : 0 ≤ M) (ht : t ≤ M) :
    z ps*t + single id ps ≤ M := by
  induction ps with
  | nil => simpa [z, single] using ht
  | cons p ps ih =>
    obtain ⟨hp, hp'⟩ := hx p (by simp)
    have hx' : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.1 ≤ 1 := fun q hq => hx q (List.mem_cons_of_mem p hq)
    have recb := ih hx' (fun q hq => hv q (List.mem_cons_of_mem p hq))
    obtain ⟨ha,hb,hs⟩ := zero_one_weights ps hx'
    have h1 : z ps * p.2 ≤ M := calc
      _ ≤ z ps * M := mul_le_mul_of_nonneg_left (hv p (by simp)) ha
      _ ≤ M := mul_le_of_le_one_left hm (by linarith)
    simp only [z, single, id_eq]
    linarith [mul_le_mul_of_nonneg_left recb (sub_nonneg.mpr hp'),
      mul_le_mul_of_nonneg_left h1 hp]

/- Complement to the marked recursion. The pointwise functions use the real variable u. -/
def zDir : List (ℝ × ℝ) → ℝ → ℝ
  | [] => fun _ => 1
  | p :: ps => (fun u => 1-p.1-u*p.2) * zDir ps

def vTrace : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => p.2 + vTrace ps

theorem zDir_zero (ps : List (ℝ × ℝ)) : zDir ps 0 = z ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [zDir, z, ih]

theorem zDir_product (ps : List (ℝ × ℝ)) (u : ℝ) :
    zDir ps u = (ps.map (fun p => 1 - p.1 - u * p.2)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [zDir, ih]

theorem zDir_hasDerivAt (ps : List (ℝ × ℝ)) :
    HasDerivAt (zDir ps) (-(z ps*vTrace ps + single id ps)) 0 := by
  induction ps with
  | nil => simpa [zDir, z, vTrace, single] using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | cons p ps ih =>
    have hp : HasDerivAt (fun u : ℝ => 1-p.1-u*p.2) (-p.2) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const p.2).const_sub (1-p.1))
    have h := hp.mul ih
    rw [zDir_zero] at h
    rw [zDir]
    have hsum : -(z (p :: ps)*vTrace (p :: ps) + single id (p :: ps)) =
        (-p.2) * z ps + (1 - p.1 - 0 * p.2) * (-(z ps*vTrace ps + single id ps)) := by
      simp only [z, single, id_eq, vTrace]
      ring
    rw [hsum]
    exact h

theorem negative_deriv_le (ps : List (ℝ × ℝ)) {M : ℝ}
    (hx : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 ≤ 1)
    (hv : ∀ p ∈ ps, p.2 ≤ M) (hm : 0 ≤ M) (ht : vTrace ps ≤ M) :
    -deriv (zDir ps) 0 ≤ M := by
  rw [(zDir_hasDerivAt ps).deriv, neg_neg]
  exact directional_det_bound ps hx hv hm ht

end
end RiemannResearch.Analysis.PrimeGramWindow

run_cmd do
  for decl in [``RiemannResearch.Analysis.PrimeGramWindow.zero_one_weights,
      ``RiemannResearch.Analysis.PrimeGramWindow.directional_det_bound,
      ``RiemannResearch.Analysis.PrimeGramWindow.zDir_zero,
      ``RiemannResearch.Analysis.PrimeGramWindow.zDir_product,
      ``RiemannResearch.Analysis.PrimeGramWindow.zDir_hasDerivAt,
      ``RiemannResearch.Analysis.PrimeGramWindow.negative_deriv_le] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"

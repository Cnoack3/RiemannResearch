import RiemannResearch.Analysis.PrimePhasePolymer
import RiemannResearch.Analysis.PrimePhasePassageSchedules
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parity walk specialization of the prime phase transfer

Use integer slots on each time slice to encode the sites of the parity lattice.
The endpoint family consists of reachable pairs inside the finite box. Each
walk has one fixed padding outside the requested interval. This gives the
normalized, finite, point-to-point walk sum, in the exponential convention of
Alberts, Khanin and Quastel, arXiv:1202.4398, equation (21) and Theorem 2.7.
No invariance principle or stochastic heat kernel limit is invoked.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.Polymer
open PrimeTorusHaar ActualPrimeTorusFMZ PrimeOrbitCosine TensorFejer

abbrev Slots (m : ℕ) := Fin (2*m + 1)
abbrev Walk (m : ℕ) := Fin (m + 1) → Slots m
abbrev Cells (m : ℕ) := Fin m × Slots m

variable {m : ℕ} {P : Finset ℕ}

def position (u : Walk m) (t : Fin (m + 1)) : ℤ :=
  2 * (u t).val - 2 * (m : ℤ) + ((t.val % 2 : ℕ) : ℤ)

def Valid (i j : Fin (m + 1)) (z w : ℤ) (u : Walk m) : Prop :=
  position u i = z ∧ position u j = w ∧
  (∀ t, t < i ∨ j < t → u t = 0) ∧
  (∀ t, i ≤ t → t ≤ j → |position u t| ≤ 2 * (m : ℤ)) ∧
  ∀ t : Fin m, i ≤ t.castSucc → t.succ ≤ j →
    |position u t.succ - position u t.castSucc| = 1

structure Bridge (m : ℕ) where
  i : Fin (m + 1)
  j : Fin (m + 1)
  lt : i < j
  z : ℤ
  w : ℤ
  reachable : ∃ u, Valid i j z w u

def paths (e : Bridge m) : Finset (Walk m) := by
  classical
  exact Finset.univ.filter (Valid e.i e.j e.z e.w)

theorem paths_nonempty (e : Bridge m) : (paths e).Nonempty := by
  classical
  obtain ⟨u,hu⟩ := e.reachable
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩

def steps (e : Bridge m) : Finset (Fin m) :=
  Finset.univ.filter fun t => e.i ≤ t.castSucc ∧ t.succ ≤ e.j

def sites (p : Cells m ↪ P) (e : Bridge m) (u : Walk m) : Finset P :=
  (steps e).image fun t => p (t,u t.succ)

theorem sites_sum (p : Cells m ↪ P) (e : Bridge m) (u : Walk m) (g : P → ℝ) :
    ∑ q ∈ sites p e u, g q = ∑ t ∈ steps e, g (p (t,u t.succ)) := by
  unfold sites
  refine Finset.sum_image ?_
  intro t _ v _ h
  exact congrArg Prod.fst (p.injective h)

theorem budget {n : ℕ} (h : m ^ 2 ≤ n ^ 3) :
    Nonempty (Cells m ↪ firstPrimes (dimension n (powerMesh 2 n))) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Cells, Slots, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    (firstPrimes_spec _).1]
  have hd : dimension n (powerMesh 2 n) = 3 * n ^ 3 := by
    simp [dimension, powerMesh]
    ring
  rw [hd]
  have he : m ≤ m ^ 2 := by
    by_cases hz : m = 0
    · simp [hz]
    · simpa [pow_two] using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  nlinarith

def stepsCount (e : Bridge m) := e.j.val - e.i.val

/-- log of the parity normalization times the simple symmetric walk weight. -/
def walkWeight (logNorm : ℝ) (e : Bridge m) : ℝ :=
  Real.log (Real.sqrt m / 2) - (stepsCount e : ℝ) * (logNorm + Real.log 2)

def kernel (p : Cells m ↪ P) (b logNorm : ℝ) (e : Bridge m) (x : Torus P) : ℝ :=
  (Real.sqrt m / 2) * Real.exp (-((stepsCount e : ℝ) * logNorm)) *
    (∑ u ∈ paths e, (2:ℝ)⁻¹ ^ stepsCount e *
      Real.exp (∑ t ∈ steps e, b * (Real.sqrt 2 * (fourier 1 (x (p (t,u t.succ)))).re)))

theorem kernel_identity (hm : 0 < m) (p : Cells m ↪ P) (b logNorm : ℝ)
    (e : Bridge m) (x : Torus P) :
    kernel p b logNorm e x =
      ∑ u ∈ paths e, Real.exp (energy b (walkWeight logNorm e) (sites p e u) x) := by
  have hw : Real.exp (walkWeight logNorm e) = Real.sqrt m / 2 *
      Real.exp (-((stepsCount e : ℝ) * logNorm)) * (2:ℝ)⁻¹ ^ stepsCount e := by
    rw [walkWeight, mul_add, ← sub_sub, Real.exp_sub, Real.exp_sub,
      Real.exp_log (by positivity)]
    simp only [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
      inv_pow, div_eq_mul_inv]
  unfold kernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [energy, Real.exp_add, hw, sites_sum]
  ring

theorem kernel_pos (hm : 0 < m) (p : Cells m ↪ P) (b logNorm : ℝ) (e : Bridge m) (x : Torus P) :
    0 < kernel p b logNorm e x := by
  rw [kernel_identity hm]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) (paths_nonempty e)

theorem log_kernel (hm : 0 < m) (p : Cells m ↪ P) (b logNorm : ℝ) (e : Bridge m) (x : Torus P) :
    Real.log (kernel p b logNorm e x) =
      freeEnergy b (paths e) (fun _ => walkWeight logNorm e) (sites p e) x := by
  rw [kernel_identity hm]
  rfl

/-- Interpolate positive kernels before taking logarithms. A zero weight
can simply be omitted from the finite support. -/
theorem log_mixture_stable {E : Type} (s : Finset E) (hs : s.Nonempty)
    (w u v : E → ℝ) (hw : ∀ e ∈ s, 0 < w e) (hu : ∀ e ∈ s, 0 < u e)
    (hv : ∀ e ∈ s, 0 < v e) (r : ℝ)
    (h : ∀ e ∈ s, |Real.log (u e) - Real.log (v e)| ≤ r) :
    |Real.log (∑ e ∈ s, w e * u e) - Real.log (∑ e ∈ s, w e * v e)| ≤ r := by
  have he (a : E → ℝ) (ha : ∀ e ∈ s, 0 < a e) :
      Real.log (∑ e ∈ s, w e * a e) =
        logPart s (fun e => Real.log (w e) + Real.log (a e)) := by
    unfold logPart
    congr 1
    refine Finset.sum_congr rfl ?_
    intro e h'
    rw [Real.exp_add, Real.exp_log (hw e h'), Real.exp_log (ha e h')]
  rw [he u hu, he v hv]
  apply logPart_stable hs
  intro e he'
  rw [add_sub_add_left_eq_sub]
  exact h e he'

/-- The even time horizon from the diffusive lattice schedule fits the
available number of independent sites. -/
def horizon (n : ℕ) := 2 * ⌊Real.sqrt ((n:ℝ)^3) / 2⌋₊

theorem horizon_sq (n : ℕ) : horizon n ^ 2 ≤ n ^ 3 := by
  have h : (horizon n : ℝ) ≤ Real.sqrt ((n:ℝ)^3) := by
    unfold horizon
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ Real.sqrt ((n:ℝ)^3)/2)]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (horizon n : ℝ)) h 2
  rw [Real.sq_sqrt (by positivity)] at he
  exact_mod_cast he

theorem horizon_pos {n : ℕ} (hn : 2 ≤ n) : 0 < horizon n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (2:ℝ)^2 ≤ (n:ℝ)^3 :=
    le_trans (by norm_num : (2:ℝ)^2 ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hn' 3)
  have h := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ (n:ℝ)^3)).mpr hs
  unfold horizon
  exact Nat.mul_pos (by decide) (Nat.floor_pos.mpr (by linarith))

/-- One draw drives all reachable pairs. The centering constant may depend
on temperature and on the walk length. -/
theorem walk_transfer {α ε : ℝ} (hα : 0 < α) (hroom : 3 * α < 1) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let P := firstPrimes (dimension n (powerMesh 2 n))
      ∀ m : ℕ, 0 < m → m ^ 2 ≤ n ^ 3 → ∃ p : Cells m ↪ P,
        ∀ (b logNorm : ℝ) (f : C(Torus P, ℂ)),
        |b| ≤ 1 → ‖f‖ ≤ 1 →
        (∀ x y : Torus P, ∀ r : ℝ, 0 ≤ r →
          (∀ e : Bridge m, |Real.log (kernel p b logNorm e x) -
            Real.log (kernel p b logNorm e y)| ≤ r) → ‖f x - f y‖ ≤ r) →
        ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ < ε := by
  filter_upwards [polymer_transfer hα hroom hε] with T h
  dsimp only
  intro m hm hs
  obtain ⟨p⟩ := budget hs
  refine ⟨p, ?_⟩
  intro b logNorm f hb hf hl
  apply h (Bridge m) (Walk m) b paths (fun e _ => walkWeight logNorm e) (sites p)
    f hb hf paths_nonempty
  intro x y r hr hg
  apply hl x y r hr
  intro e
  rw [log_kernel hm, log_kernel hm]
  exact hg e

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.log_mixture_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_mixture_stable
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.horizon_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizon_sq
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.horizon_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizon_pos
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.sites_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sites_sum
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_identity
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_pos
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.log_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_kernel
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.walk_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_transfer
end RiemannResearch.Analysis.PrimePhasePassage.Polymer

import RiemannResearch.Analysis.HilbertNuclearPositiveSeries
import RiemannResearch.Analysis.NuclearSeries
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Trace-norm estimates for positive Hilbert-space windows

The norm is the infimum over nuclear representations in `HilbertNuclearNorm`.
The countable two-family estimate is the Hilbert–Schmidt product inequality
in rank-one coordinates. For context see B. Simon, *Trace Ideals and Their
Applications*, 2nd ed., §2, and the proof of Theorem 5 in A. Soshnikov,
*Determinantal random point fields*, https://arxiv.org/abs/math/0002099.
-/

noncomputable section
open Filter
open scoped ENNReal Topology BigOperators
namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


omit [InnerProductSpace ℂ H] in
private theorem extend_pair {ι : Type*} {j : ι → ℕ} (hj : Function.Injective j)
    (a b : ι → H) {E : Type*} [Zero E] (f : H → H → E) (hf : f 0 0 = 0) :
    (fun n => f (Function.extend j a 0 n) (Function.extend j b 0 n)) =
      Function.extend j (fun i => f (a i) (b i)) 0 := by
  classical
  funext n
  by_cases h : ∃ i, j i = n
  · obtain ⟨i, rfl⟩ := h
    simp only [hj.extend_apply]
  · simp [Function.extend, h, hf]

/-- Bound the nuclear norm using any countable index type, including a finite one. -/
theorem traceNorm_le_rep {ι : Type*} [Countable ι] (a b : ι → H) {T : H →L[ℂ] H}
    {s : ℝ} (hs : HasSum (fun i => ‖a i‖ * ‖b i‖) s)
    (hT : HasSum (fun i => rankOne (a i) (b i)) T) :
    traceNorm T ≤ ENNReal.ofReal s := by
  classical
  obtain ⟨j,hj⟩ := exists_injective_nat ι
  have hc := (hasSum_extend_zero hj).2 hs
  have ht := (hasSum_extend_zero hj).2 hT
  rw [← extend_pair hj a b (fun x y => ‖x‖ * ‖y‖) (by simp)] at hc
  rw [← extend_pair hj a b rankOne (by ext z; simp [rankOne])] at ht
  unfold traceNorm
  exact iInf_le_of_le (Function.extend j a 0) <| iInf_le_of_le (Function.extend j b 0) <|
    iInf_le_of_le hc.summable <| (iInf_le _ ht).trans_eq (congrArg ENNReal.ofReal hc.tsum_eq)

theorem traceNorm_eq_mass [CompleteSpace H] {ι : Type*} [Countable ι] (a : ι → H) {T : H →L[ℂ] H}
    {s : ℝ} (hs : HasSum (fun i => ‖a i‖ ^ 2) s)
    (hT : HasSum (fun i => rankOne (a i) (a i)) T) :
    traceNorm T = ENNReal.ofReal s := by
  classical
  obtain ⟨j,hj⟩ := exists_injective_nat ι
  have hc := (hasSum_extend_zero hj).2 hs
  have ht := (hasSum_extend_zero hj).2 hT
  rw [← extend_pair hj a a (fun x _ => ‖x‖ ^ 2) (by simp)] at hc
  rw [← extend_pair hj a a rankOne (by ext z; simp [rankOne])] at ht
  rw [traceNorm_eq_tsum_sq_of_hasSum _ hc.summable ht, hc.tsum_eq]

theorem traceNorm_add_le (A B : H →L[ℂ] H) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  classical
  conv_rhs => unfold traceNorm
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro c d hcd hB a b hab hA
  let u : ℕ ⊕ ℕ → H := Sum.elim a c
  let v : ℕ ⊕ ℕ → H := Sum.elim b d
  have hc : HasSum (fun i => ‖u i‖ * ‖v i‖)
      ((∑' i, ‖a i‖ * ‖b i‖) + ∑' i, ‖c i‖ * ‖d i‖) :=
    HasSum.sum (f := fun i => ‖u i‖ * ‖v i‖) hab.hasSum hcd.hasSum
  have ht : HasSum (fun i => rankOne (u i) (v i)) (A + B) :=
    HasSum.sum (f := fun i => rankOne (u i) (v i)) hA hB
  exact (traceNorm_le_rep u v hc ht).trans_eq
    (ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity))

private theorem traceNorm_neg_le (A : H →L[ℂ] H) : traceNorm (-A) ≤ traceNorm A := by
  conv_rhs => unfold traceNorm
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => le_iInf fun ht => ?_
  apply traceNorm_le_rep (fun i => -a i) b
  · simpa only [norm_neg] using hs.hasSum
  · have he (i : ℕ) : rankOne (-a i) (b i) = -rankOne (a i) (b i) := by
      ext x
      change inner ℂ (b i) x • (-a i) = -(inner ℂ (b i) x • a i)
      exact smul_neg _ _
    simpa only [he] using ht.neg

@[simp] theorem traceNorm_neg (A : H →L[ℂ] H) : traceNorm (-A) = traceNorm A :=
  le_antisymm (traceNorm_neg_le A) (by simpa only [neg_neg] using traceNorm_neg_le (-A))

theorem traceNorm_sub_comm (A B : H →L[ℂ] H) : traceNorm (A - B) = traceNorm (B - A) := by
  rw [← traceNorm_neg (A - B), neg_sub]

theorem traceNorm_triangle (A B C : H →L[ℂ] H) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (A - B) (B - C)

/-- An auxiliary trace-norm limit transfers exactly when its distance from
the legal sequence vanishes. All operators act on the same Hilbert space. -/
theorem traceNorm_tendsto_iff_gap {ι : Type*} {l : Filter ι}
    (A B : ι → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hB : Tendsto (fun n => traceNorm (B n - T)) l (𝓝 0)) :
    Tendsto (fun n => traceNorm (A n - T)) l (𝓝 0) ↔
      Tendsto (fun n => traceNorm (B n - A n)) l (𝓝 0) := by
  have hTB : Tendsto (fun n => traceNorm (T - B n)) l (𝓝 0) := by
    simpa only [traceNorm_sub_comm T] using hB
  constructor
  · intro h
    have hTA : Tendsto (fun n => traceNorm (T - A n)) l (𝓝 0) := by
      simpa only [traceNorm_sub_comm T] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hB.add hTA) (fun _ => bot_le) (fun n => traceNorm_triangle _ T _)
  · intro h
    have hAB : Tendsto (fun n => traceNorm (A n - B n)) l (𝓝 0) := by
      simpa only [fun n => traceNorm_sub_comm (A n) (B n)] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hAB.add hB) (fun _ => bot_le) (fun n => traceNorm_triangle _ (B n) _)

/-- The geometric-mean bound on a mixed block. The same bound applies to
countably many columns and does not depend on their number. -/
theorem traceNorm_cross_le {ι : Type*} [Countable ι] (u v : ι → H)
    (hu : Summable (fun i => ‖u i‖ ^ 2)) (hv : Summable (fun i => ‖v i‖ ^ 2))
    {T : H →L[ℂ] H} (hT : HasSum (fun i => rankOne (u i) (v i)) T) :
    traceNorm T ≤ ENNReal.ofReal (Real.sqrt ((∑' i, ‖u i‖^2) * ∑' i, ‖v i‖^2)) := by
  have h : Summable (fun i => ‖u i‖ * ‖v i‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun i => show ‖u i‖ * ‖v i‖ ≤ ‖u i‖^2 + ‖v i‖^2 by nlinarith [sq_nonneg (‖u i‖-‖v i‖)])
      (hu.add hv)
  refine (traceNorm_le_rep u v h.hasSum hT).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.le_sqrt_of_sq_le
  exact le_of_tendsto_of_tendsto' (h.hasSum.pow 2) (Filter.Tendsto.mul hu.hasSum hv.hasSum)
    (fun s => Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖))

end RiemannResearch.Analysis.HilbertNuclear

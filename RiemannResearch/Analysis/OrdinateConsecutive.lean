import RiemannResearch.Analysis.OrdinateJacobi
import RiemannResearch.Analysis.GuinandSignedWheel
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.LocalizedTwins
import RiemannResearch.Analysis.PrimorialParity
import RiemannResearch.Analysis.PrimorialProjection
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.TwinPowerTransfer
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Consecutive primes from the tridiagonal data of zeta ordinates

Source: user's tridiagonal question. A finite tridiagonal and the total
number of occurrences suffice. The decoder uses finite moment matching.
It is an existence and uniqueness argument, without a numerical conditioning
claim. The gap test checks every interior site.
-/
noncomputable section
open Filter Finset ArithmeticFunction Zeta23
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.OrdinateJacobi
open ActualZeroOrdinate PrimorialProjection TwinPowerTransfer CalibratedTwins

/-- The diagonal and squared edge weights of a symmetric tridiagonal. -/
structure Packet where
  N : ℕ
  diag : Fin N → ℝ
  edgeSq : Fin N → ℝ

def Packet.data (P : Packet) : Data where
  a j := if h : j < P.N then P.diag ⟨j,h⟩ else 0
  b j := if h : j < P.N then P.edgeSq ⟨j,h⟩ else 0

def encode {ι : Type} [Fintype ι] (x : ι → ℝ) : Packet where
  N := Fintype.card ι
  diag j := (jacobi x).a j.val
  edgeSq j := (jacobi x).b j.val

def Compatible (P : Packet) (y : Fin P.N → ℝ) :=
  ∀ k < 2 * P.N, symmetricWalk P.data P.N k 0 = ∑ i, y i ^ k

theorem packet_moments {ι : Type} [Fintype ι] (x : ι → ℝ) {k : ℕ}
    (hk : k < 2 * Fintype.card ι) :
    symmetricWalk (encode x).data (encode x).N k 0 = ∑ i, x i ^ k := by
  have hr : ∀ j < Fintype.card ι,
      (encode x).data.a j = (jacobi x).a j ∧ (encode x).data.b j = (jacobi x).b j := by
    intro j hj
    simp [Packet.data,encode,hj]
  have h₀ : (encode x).data.b 0 = 0 := by
    simp [Packet.data,encode,jacobi]
  have hnonneg (j : ℕ) : 0 ≤ (encode x).data.b j := by
    by_cases hj : j < Fintype.card ι
    · rw [(hr j hj).2]
      exact b_nonneg x j
    · simp [Packet.data,encode,hj]
  rw [symmetric_root _ h₀ hnonneg,walk_eq hr _ _ _ (by omega)]
  exact moments x k

theorem compatible_exists {ι : Type} [Fintype ι] (x : ι → ℝ) :
    ∃ y, Compatible (encode x) y := by
  refine ⟨fun i => x ((Fintype.equivFin ι).symm i), ?_⟩
  intro k hk
  rw [packet_moments x hk]
  exact ((Fintype.equivFin ι).symm.sum_comp (fun i => x i ^ k)).symm

open scoped Classical in
/-- The value of a test on the finite spectral measure, determined by
the supplied coefficients alone. The default handles unrealizable packets. -/
def readSum (P : Packet) (f : ℝ → ℝ) :=
  if h : ∃ y, Compatible P y then ∑ i, f (h.choose i) else 0

theorem readSum_exact {ι : Type} [Fintype ι] (x : ι → ℝ) (f : ℝ → ℝ) :
    readSum (encode x) f = ∑ i, f (x i) := by
  classical
  have h := compatible_exists x
  rw [readSum,dif_pos h]
  apply sum_of_moments
  intro k hk
  rw [Fintype.card_fin] at hk
  change k < Fintype.card ι + Fintype.card ι at hk
  have hu : k < 2 * Fintype.card ι := by omega
  exact (h.choose_spec k hu).symm.trans (packet_moments x hu)

def zeros (X : ℕ) : Packet := encode (copyOrdinate (2 * LocalizedTwins.height X))

def reading (P : Packet) (X n : ℕ) := 1 - readSum P (ordinateWave X n)

theorem reading_exact (X : ℕ) : reading (zeros X) X = guinandRow X := by
  funext n
  rw [reading,zeros,readSum_exact]
  rfl

def hit (P : Packet) (X n : ℕ) : Prop := 0 < clippedLog (reading P X) n

theorem primes (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2*X+2 →
      (hit (zeros X) X n ↔ n.Prime) := by
  filter_upwards [guinand_clip rh] with X hX
  intro n hn hu
  rw [hit,reading_exact,hX n hn hu]
  by_cases hp : n.Prime
  · have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < n)
    simp [hp,vonMangoldt_apply_prime hp,hl]
  · simp [hp]

def gap (P : Packet) (X p q : ℕ) : Prop :=
  p < q ∧ hit P X p ∧ hit P X q ∧ ∀ m : ℕ, p < m → m < q → ¬ hit P X m

def consecutive (p q : ℕ) : Prop :=
  p < q ∧ p.Prime ∧ q.Prime ∧ ∀ m : ℕ, p < m → m < q → ¬ m.Prime

theorem consecutive_iff (rh : RiemannHypothesis) :
    ∀ᶠ X : ℕ in atTop, ∀ p q : ℕ, X < p → q ≤ 2*X+2 →
      (gap (zeros X) X p q ↔ consecutive p q) := by
  filter_upwards [primes rh] with X hx
  intro p q hp hq
  by_cases h : p < q
  · rw [gap,consecutive,hx p hp (by omega),hx q (by omega) hq]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun m => forall_congr' fun hpm => forall_congr' fun hmq =>
        not_congr (hx m (by omega) (by omega))
  · simp [gap,consecutive,h]

theorem consecutive_two {p : ℕ} (hp : 2 < p) :
    consecutive p (p+2) ↔ p.Prime ∧ (p+2).Prime := by
  refine ⟨fun h => ⟨h.2.1,h.2.2.1⟩,?_⟩
  rintro ⟨h1,h2⟩
  refine ⟨by omega,h1,h2,?_⟩
  intro m hm hn h
  rcases h1.eq_two_or_odd with a|a <;> rcases h.eq_two_or_odd with b|b <;> omega

/-- The cofinal assertion remains a separate arithmetic condition. -/
theorem twins_iff_gap (rh : RiemannHypothesis) :
    Twins ↔ ∃ᶠ X : ℕ in atTop, ∃ p ∈ block X, gap (zeros X) X p (p+2) := by
  rw [← count_iff block_covers]
  have he : ∀ᶠ X : ℕ in atTop,
      (0 < count (block X) ↔ ∃ p ∈ block X, gap (zeros X) X p (p+2)) := by
    filter_upwards [consecutive_iff rh,eventually_ge_atTop (2:ℕ)] with X hc hx
    rw [count,card_pos]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨hb,h1,h2⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
      exact ⟨p,hb,(hc p _ hl (by omega)).mpr ((consecutive_two (by omega)).mpr ⟨h1,h2⟩)⟩
    · rintro ⟨p,hb,hg⟩
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
      exact ⟨p,mem_filter.mpr ⟨hb,(consecutive_two (by omega)).mp
        ((hc p _ hl (by omega)).mp hg)⟩⟩
  exact ⟨fun hf => (hf.and_eventually he).mono fun _ h => h.2.mp h.1,
    fun hf => (hf.and_eventually he).mono fun _ h => h.2.mpr h.1⟩

run_cmd do
  for decl in [``packet_moments,
      ``compatible_exists,
      ``readSum_exact,
      ``reading_exact,
      ``primes,
      ``consecutive_iff,
      ``consecutive_two,
      ``twins_iff_gap] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateJacobi
end

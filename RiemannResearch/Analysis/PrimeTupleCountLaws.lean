import RiemannResearch.Analysis.LogarithmicPrimePairs
import RiemannResearch.Analysis.SinePalmGapBlockSieve
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Prime counts and consecutive prime gaps from fixed-order tuple asymptotics

Gallagher, *On the distribution of primes in short intervals*, Mathematika 23
(1976), Theorem 1, https://doi.org/10.1112/S0025579300016442, supplies the
conditional arithmetic setting. The hypotheses below are averaged counts of
distinct prime tuples, with integer starts or with a specified initial prime.
The finite sieve proves the distributional implications. The hypotheses are
stated separately so that prime-rooted sampling is explicit.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeTupleCountLaws

/-- Actual prime-producing forward shifts. There is no cutoff on the last prime. -/
def shifts (n H : ℕ) : Finset ℕ := (Ioc 0 H).filter fun d => (n+d).Prime

def average (s : Finset ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ s, f n) / s.card

def countMass (s : Finset ℕ) (H : ℕ → ℕ) (k : ℕ) : ℝ :=
  average s fun n => if (shifts n (H n)).card = k then 1 else 0

/-- Each k-element subset contributes once and certifies k distinct prime shifts. -/
def tupleMean (s : Finset ℕ) (H : ℕ → ℕ) (k : ℕ) : ℝ :=
  average s fun n => (((shifts n (H n)).powersetCard k).card : ℝ)

private theorem tupleMean_eq_choose (s : Finset ℕ) (H : ℕ → ℕ) (k : ℕ) :
    tupleMean s H k = average s (fun n => (((shifts n (H n)).card.choose k : ℕ) : ℝ)) := by
  simp [tupleMean, card_powersetCard]

private theorem sieve_atom (n k R : ℕ) :
    |(if n=k then (1:ℝ) else 0) - ∑ j ∈ range R,
      (-1:ℝ)^j * ((k+j).choose k : ℝ) * (n.choose (k+j) : ℝ)| ≤
        ((k+R).choose k : ℝ) * (n.choose (k+R) : ℝ) := by
  have h := SinePalmGapBlockSieve.marked_sieve_error ({0} : Finset ℕ) (fun _ => n-k) R
  simp only [sum_singleton] at h
  have hmul (j : ℕ) : ((k+j).choose k : ℝ) * (n.choose (k+j) : ℝ) =
      (n.choose k : ℝ) * ((n-k).choose j : ℝ) := by
    rw [mul_comm]
    have hchoose := Nat.choose_mul (n := n) (k := k+j) (s := k) (Nat.le_add_right k j)
    simp only [Nat.add_sub_cancel_left] at hchoose
    exact_mod_cast hchoose
  have hind : (if n=k then (1:ℝ) else 0) =
      (n.choose k : ℝ) * (if n-k=0 then 1 else 0) := by
    rcases lt_trichotomy n k with hn | rfl | hn
    · simp [hn.ne, Nat.choose_eq_zero_of_lt hn]
    · simp
    · simp [hn.ne', show n-k ≠ 0 by omega]
  rw [hind, hmul]
  simp_rw [mul_assoc, hmul, mul_left_comm ((-1:ℝ)^_ ) (n.choose k : ℝ) _, ← mul_sum]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private theorem countMass_error (s : Finset ℕ) (H : ℕ → ℕ) (k R : ℕ) :
    |countMass s H k - ∑ j ∈ range R, (-1:ℝ)^j * ((k+j).choose k : ℝ) * tupleMean s H (k+j)| ≤
      ((k+R).choose k : ℝ) * tupleMean s H (k+R) := by
  simp only [tupleMean_eq_choose, countMass, average, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm (s := range R) (t := s), ← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => sieve_atom _ k R)

def poissonCoefficient (rate : ℝ) (j : ℕ) : ℝ := rate^j / j.factorial

private theorem choose_poissonCoefficient (rate : ℝ) (k j : ℕ) :
    ((k+j).choose k : ℝ) * poissonCoefficient rate (k+j) =
      poissonCoefficient rate k * poissonCoefficient rate j := by
  have hc : ((k+j).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((k+j).factorial : ℝ) := by
    have hf := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    simp only [Nat.add_sub_cancel_left] at hf
    exact_mod_cast hf
  have hp : (0:ℝ) < ((k+j).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right k j)
  unfold poissonCoefficient
  rw [← hc, pow_add]
  field_simp [hp.ne']

/-- Fixed-order averaged prime tuple estimates, for a specified choice of anchors and windows. -/
def AveragedPrimeTuples (s : ℕ → Finset ℕ) (H : ℕ → ℕ → ℕ) (rate : ℝ) : Prop :=
  ∀ r : ℕ, Tendsto (fun X => tupleMean (s X) (H X) r) atTop (𝓝 (poissonCoefficient rate r))

/-- The conditional Poisson mass at every integer k, from actual finite tuple counts. -/
theorem prime_count_poisson_of_tuple_means {s : ℕ → Finset ℕ} {H : ℕ → ℕ → ℕ}
    {rate : ℝ} (hTuples : AveragedPrimeTuples s H rate) (k : ℕ) :
    Tendsto (fun X => countMass (s X) (H X) k) atTop
      (𝓝 (poissonCoefficient rate k * Real.exp (-rate))) := by
  let w (X j : ℕ) := ((k+j).choose k : ℝ) * tupleMean (s X) (H X) (k+j)
  let a (j : ℕ) := poissonCoefficient rate k * poissonCoefficient rate j
  let b := poissonCoefficient rate k * Real.exp (-rate)
  have hlim (j : ℕ) : Tendsto (fun X => w X j) atTop (𝓝 (a j)) := by
    simpa [w, a, choose_poissonCoefficient] using (hTuples (k+j)).const_mul (((k+j).choose k : ℕ) : ℝ)
  have hplus : HasSum (fun j : ℕ => poissonCoefficient rate j) (Real.exp rate) := by
    simpa only [poissonCoefficient, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp rate
  have hminus : HasSum (fun j : ℕ => poissonCoefficient (-rate) j) (Real.exp (-rate)) := by
    simpa only [poissonCoefficient, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-rate)
  have hs : HasSum (fun j : ℕ => (-1:ℝ)^j * a j) b := by
    apply (hminus.mul_left (poissonCoefficient rate k)).congr_fun
    intro j
    have hneg : (-rate)^j = (-1:ℝ)^j * rate^j := by rw [← mul_pow, neg_one_mul]
    simp only [a, poissonCoefficient, hneg]
    ring
  have hz : Tendsto a atTop (𝓝 0) := (hplus.summable.mul_left _).tendsto_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε4 : 0 < ε/4 := by linarith
  obtain ⟨R,hR,hsmall⟩ := ((Metric.tendsto_nhds.mp hs.tendsto_sum_nat (ε/4) hε4).and
    (Metric.tendsto_nhds.mp hz (ε/4) hε4)).exists
  have hp : Tendsto (fun X => ∑ j ∈ range R, (-1:ℝ)^j * w X j) atTop
      (𝓝 (∑ j ∈ range R, (-1:ℝ)^j * a j)) := tendsto_finsetSum _ fun j _ => (hlim j).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp hp (ε/4) hε4,
    Metric.tendsto_nhds.mp (hlim R) (ε/4) hε4] with X hP hC
  have htail : dist (countMass (s X) (H X) k) (∑ j ∈ range R, (-1:ℝ)^j * w X j) ≤ w X R := by
    simpa only [w, Real.dist_eq, mul_assoc] using countMass_error (s X) (H X) k R
  have h₁ := dist_triangle (countMass (s X) (H X) k) (∑ j ∈ range R, (-1:ℝ)^j * w X j) b
  have h₂ := dist_triangle (∑ j ∈ range R, (-1:ℝ)^j * w X j) (∑ j ∈ range R, (-1:ℝ)^j * a j) b
  change dist (∑ j ∈ range R, (-1:ℝ)^j * a j) b < ε/4 at hR
  rw [Real.dist_eq] at hC hsmall
  rw [sub_zero] at hsmall
  have hc := (abs_lt.mp hC).2
  have hz' := (abs_lt.mp hsmall).2
  change dist (countMass (s X) (H X) k) b < ε
  linarith

/-- Gallagher's integer anchors 1 ≤ n ≤ X and short interval of length floor(λ log X). -/
theorem short_interval_poisson {rate : ℝ}
    (hTuples : AveragedPrimeTuples (fun X => Ioc 0 X)
      (fun X _ => LogarithmicPrimePairs.shiftWidth rate X) rate) (k : ℕ) :
    Tendsto (fun X : ℕ => countMass (Ioc 0 X) (fun _ => LogarithmicPrimePairs.shiftWidth rate X) k)
      atTop (𝓝 (poissonCoefficient rate k * Real.exp (-rate))) :=
  prime_count_poisson_of_tuple_means hTuples k

/-- Empirical frequency with which each shift in D produces a prime. -/
def tupleFrequency (s : Finset ℕ) (width : ℕ → ℕ) (D : Finset ℕ) : ℝ :=
  average s fun n => if D ⊆ shifts n (width n) then 1 else 0

theorem tupleMean_eq_sum_frequencies (s : Finset ℕ) (width : ℕ → ℕ) (b r : ℕ)
    (hwidth : ∀ n ∈ s, width n ≤ b) :
    tupleMean s width r = ∑ D ∈ (Ioc 0 b).powersetCard r, tupleFrequency s width D := by
  classical
  unfold tupleMean tupleFrequency average
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hsub : shifts n (width n) ⊆ Ioc 0 b := by
    intro a ha
    rcases mem_filter.mp ha with ⟨ha,_⟩
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2.trans (hwidth n hn)⟩
  have hp : (shifts n (width n)).powersetCard r =
      ((Ioc 0 b).powersetCard r).filter (fun D => D ⊆ shifts n (width n)) := by
    ext D
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hd, hr⟩
      exact ⟨⟨hd.trans hsub,hr⟩,hd⟩
    · rintro ⟨⟨_,hr⟩,hd⟩
      exact ⟨hd,hr⟩
  change (((shifts n (width n)).powersetCard r).card : ℝ) = _
  rw [hp]
  simp [Finset.sum_boole]

/-- Hardy–Littlewood's residue-class product for a finite shift pattern. -/
def tupleSingularSeries (D : Finset ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - ((D.image (fun d => d % p.val)).card : ℝ) / (p.val : ℝ)) /
    (1 - 1 / (p.val : ℝ)) ^ D.card

def tupleMain (X : ℕ) (D : Finset ℕ) : ℝ := tupleSingularSeries D / (Real.log X)^D.card

/-- The averaged arithmetic error and the averaged singular-series main term
are explicit inputs. Gallagher's paper supplies the latter for all fixed orders. -/
theorem short_interval_poisson_of_tuple_comparison (rate : ℝ)
    (herror : ∀ r : ℕ, Tendsto (fun X : ℕ =>
      ∑ D ∈ (Ioc 0 (LogarithmicPrimePairs.shiftWidth rate X)).powersetCard r,
        |tupleFrequency (Ioc 0 X) (fun _ => LogarithmicPrimePairs.shiftWidth rate X) D -
          tupleMain X D|) atTop (𝓝 0))
    (hmain : ∀ r : ℕ, Tendsto (fun X : ℕ =>
      ∑ D ∈ (Ioc 0 (LogarithmicPrimePairs.shiftWidth rate X)).powersetCard r, tupleMain X D)
      atTop (𝓝 (poissonCoefficient rate r))) (k : ℕ) :
    Tendsto (fun X : ℕ => countMass (Ioc 0 X) (fun _ => LogarithmicPrimePairs.shiftWidth rate X) k)
      atTop (𝓝 (poissonCoefficient rate k * Real.exp (-rate))) := by
  apply short_interval_poisson
  intro r
  let sets (X : ℕ) := (Ioc 0 (LogarithmicPrimePairs.shiftWidth rate X)).powersetCard r
  let main (X : ℕ) := ∑ D ∈ sets X, tupleMain X D
  let actual (X : ℕ) := tupleMean (Ioc 0 X) (fun _ => LogarithmicPrimePairs.shiftWidth rate X) r
  have hd : Tendsto (fun X => actual X - main X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (herror r)
    apply Eventually.of_forall
    intro X
    dsimp [actual, main, sets]
    rw [tupleMean_eq_sum_frequencies _ _ (LogarithmicPrimePairs.shiftWidth rate X) r (fun _ _ => le_rfl),
      ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have ht := hd.add (show Tendsto main atTop (𝓝 (poissonCoefficient rate r)) from hmain r)
  simpa only [Pi.add_def, sub_add_cancel, zero_add] using ht

private theorem exists_forward_prime (n : ℕ) : ∃ g : ℕ, 0 < g ∧ (n+g).Prime := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨q-n, by omega, by simpa [show n+(q-n)=q by omega] using hp⟩

/-- Distance to the least prime strictly larger than n. -/
def nextPrimeGap (n : ℕ) := Nat.find (exists_forward_prime n)

theorem shifts_empty_iff_gap (n H : ℕ) : (shifts n H).card = 0 ↔ H < nextPrimeGap n := by
  have spec := Nat.find_spec (exists_forward_prime n)
  change 0 < nextPrimeGap n ∧ (n+nextPrimeGap n).Prime at spec
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty
    by_contra! he
    exact hempty _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨spec.1,he⟩,spec.2⟩)
  · intro h d hd
    rcases mem_filter.mp hd with ⟨hi,hp⟩
    rcases mem_Ioc.mp hi with ⟨hpos,hwidth⟩
    exact (not_le_of_gt h) ((Nat.find_min' (exists_forward_prime n) ⟨hpos,hp⟩).trans hwidth)

/-- The exponential survival law for the ordinary consecutive prime gap
divided by log p, conditional on the averaged prime-rooted tuple estimates. -/
theorem normalized_prime_gap_exponential {rate : ℝ} (hrate : 0 ≤ rate)
    (hRoot : AveragedPrimeTuples (fun X => (Ioc 0 X).filter Nat.Prime)
      (fun _ p => LogarithmicPrimePairs.shiftWidth rate p) rate) :
    Tendsto (fun X : ℕ => average ((Ioc 0 X).filter Nat.Prime) fun p =>
      if rate < (nextPrimeGap p : ℝ) / Real.log p then 1 else 0) atTop (𝓝 (Real.exp (-rate))) := by
  have h := prime_count_poisson_of_tuple_means hRoot 0
  simp only [poissonCoefficient, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h
  apply h.congr
  intro X
  unfold countMass average
  congr 1
  apply sum_congr rfl
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
  have he : (shifts p (LogarithmicPrimePairs.shiftWidth rate p)).card = 0 ↔
      rate < (nextPrimeGap p : ℝ)/Real.log p := by
    rw [shifts_empty_iff_gap, lt_div_iff₀ hlog, LogarithmicPrimePairs.shiftWidth,
      Nat.floor_lt (mul_nonneg hrate hlog.le)]
  simp only [he]

#print axioms short_interval_poisson
#print axioms normalized_prime_gap_exponential

end RiemannResearch.Analysis.PrimeTupleCountLaws

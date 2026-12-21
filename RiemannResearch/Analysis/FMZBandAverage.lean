import RiemannResearch.Analysis.FMZAnnularShift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Averaging disjoint bands of gaps in the shift-two detector

Source: C. Noack, FMZ Shift Two, final section, and the annular variant
on FMZ · Haar · Primes, Multi-prime limits §§8–10. Each signed row is
one ordered pair of zero labels, after integration in the height variable.
Analytic reconstruction and counting estimates are inputs. No lower
bound on the resulting four-label sum is assumed in the comparison.
-/

noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.FMZAnnular

variable {ι κ : Type*}

def mean (J : Finset κ) (q : κ → ℝ) : ℝ :=
  (∑ j ∈ J, q j) / J.card

theorem mean_error {J : Finset κ} (hne : J.Nonempty)
    {q : κ → ℝ} {t ε : ℝ} (h : ∀ j ∈ J, |q j - t| ≤ ε) :
    |mean J q - t| ≤ ε := by
  have hp : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hl := sum_le_sum (s := J) (f := fun _ => t - ε) (g := q)
    (fun j hj => by linarith [(abs_le.mp (h j hj)).1])
  have hu := sum_le_sum (s := J) (f := q) (g := fun _ => t + ε)
    (fun j hj => by linarith [(abs_le.mp (h j hj)).2])
  simp only [sum_const, nsmul_eq_mul] at hl hu
  unfold mean
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

/-- Tag each ordered pair by its unique band. The factor 1/M goes
inside each row, including when the number M of bands varies. -/
theorem tagged_mean [DecidableEq κ] (s : Finset ι) (J : Finset κ)
    (tag : ι → κ) (a : ι → ℝ) (ht : ∀ p ∈ s, tag p ∈ J) :
    mean J (fun j => ∑ p ∈ s.filter (fun p => tag p = j), a p) =
    ∑ p ∈ s, a p / J.card := by
  unfold mean
  simp only [sum_filter]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp [ht p hp, div_eq_mul_inv]

/-- A family of rows in the expansion of the square, indexed by a
predicate on ordered pairs of rows. -/
def part (s : Finset ι) (u : ι → ℝ) (R : ι → ι → Prop) [DecidableRel R] : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s.filter (R p), u p * u q

theorem square_split (s : Finset ι) (u : ι → ℝ) (R : ι → ι → Prop)
    [DecidableRel R] :
    (∑ p ∈ s, u p) ^ 2 = part s u R + part s u (fun p q => ¬ R p q) := by
  unfold part
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : R p q <;> simp [h]

theorem part_bound (s : Finset ι) (u : ι → ℝ) (R : ι → ι → Prop)
    [DecidableRel R] {D b : ℝ}
    (hd : ∀ p ∈ s, ((s.filter (R p)).card : ℝ) ≤ D)
    (hu : ∀ p ∈ s, |u p| ≤ b) :
    |part s u R| ≤ s.card * (D * b ^ 2) := by
  unfold part
  calc
    _ ≤ ∑ p ∈ s, |∑ q ∈ s.filter (R p), u p * u q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ s, D * b ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      calc
        _ ≤ ∑ q ∈ s.filter (R p), |u p * u q| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ s.filter (R p), b ^ 2 := by
          refine sum_le_sum fun q hq => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hu p hp) (hu q (mem_filter.mp hq).1)
            (abs_nonneg _) ((abs_nonneg _).trans (hu p hp))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hd p hp) (sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Delete near row pairs, with no sign assumption on any row. -/
theorem far_error (s : Finset ι) (u : ι → ℝ) (R : ι → ι → Prop)
    [DecidableRel R] {D b : ℝ}
    (hd : ∀ p ∈ s, ((s.filter (R p)).card : ℝ) ≤ D)
    (hu : ∀ p ∈ s, |u p| ≤ b) :
    |(∑ p ∈ s, u p) ^ 2 - part s u (fun p q => ¬ R p q)| ≤
      s.card * (D * b ^ 2) := by
  rw [square_split s u R, add_sub_cancel_right]
  exact part_bound s u R hd hu

/-- Compare only different bands. The correction is a sum of squares,
so the cross average can never exceed the square of the mean. -/
theorem cross_identity [DecidableEq κ] (J : Finset κ) (q : κ → ℝ) :
    (J.card : ℝ) * part J q (fun i j => i ≠ j) +
      (∑ i ∈ J, ∑ j ∈ J, (q i - q j) ^ 2) / 2 =
      ((J.card : ℝ) - 1) * (∑ j ∈ J, q j) ^ 2 := by
  have diag : part J q (fun i j => i = j) = ∑ i ∈ J, q i ^ 2 := by
    unfold part
    refine sum_congr rfl fun i hi => ?_
    rw [sum_filter]
    simp [hi, sq]
  have split := square_split J q (fun i j => i = j)
  rw [diag] at split
  have pair : (∑ i ∈ J, ∑ j ∈ J, (q i - q j) ^ 2) =
      2 * (J.card : ℝ) * (∑ i ∈ J, q i ^ 2) - 2 * (∑ i ∈ J, q i) ^ 2 := by
    have row (i : κ) : (∑ j ∈ J, (q i - q j) ^ 2) =
        (J.card : ℝ) * q i ^ 2 + (∑ j ∈ J, q j ^ 2) -
        2 * q i * (∑ j ∈ J, q j) := by
      have hconst : (J.card : ℝ) * q i ^ 2 = ∑ _j ∈ J, q i ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
      rw [mul_sum, hconst, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    simp_rw [row]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      ← sum_mul, ← mul_sum]
    ring
  rw [pair, split]
  ring

theorem spread_bound (J : Finset κ) (q : κ → ℝ) {ε : ℝ}
    (h : ∀ i ∈ J, ∀ j ∈ J, |q i - q j| ≤ 2 * ε) :
    (∑ i ∈ J, ∑ j ∈ J, (q i - q j) ^ 2) ≤
      (J.card : ℝ) * (J.card * (2 * ε) ^ 2) := by
  calc
    _ ≤ ∑ _i ∈ J, ∑ _j ∈ J, (2 * ε) ^ 2 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i hi j hj) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

/-- If Q is one of the bands, m their mean, and E the far sum, then
a strictly positive limsup is equivalent for Q and E. The sign floor
is necessary since squaring alone loses the sign. -/
theorem far_strict_iff {Q m E ε ρ : ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hr : Tendsto ρ atTop (𝓝 0))
    (h : ∀ᶠ x in atTop, -ε x ≤ m x ∧ |m x - Q x| ≤ 2 * ε x ∧
      |m x ^ 2 - E x| ≤ ρ x) :
    Above Q 0 ↔ Above E 0 := by
  constructor
  · rintro ⟨η, hη, hQ⟩
    have hs : 0 < η ^ 2 / 8 := by positivity
    refine ⟨η ^ 2 / 8, hs, fun M => ?_⟩
    obtain ⟨N, hn⟩ := eventually_atTop.1
      ((h.and (he.eventually (Iio_mem_nhds (show 0 < η / 4 by linarith)))).and
        (hr.eventually (Iio_mem_nhds hs)))
    obtain ⟨x, hx, hu⟩ := hQ (max M N)
    obtain ⟨⟨⟨_,hd,hb⟩,h₁⟩,h₂⟩ := hn x (le_trans (le_max_right _ _) hx)
    change ε x < η / 4 at h₁
    change ρ x < η ^ 2 / 8 at h₂
    have hm : η / 2 ≤ m x := by linarith [(abs_le.mp hd).1]
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ η / 2) hm 2
    exact ⟨x, le_trans (le_max_left _ _) hx, by linarith [(abs_le.mp hb).2]⟩
  · rintro ⟨η, hη, hE⟩
    let t := Real.sqrt η
    have ht : 0 < t := Real.sqrt_pos.2 hη
    have ht2 : t ^ 2 = η := Real.sq_sqrt hη.le
    refine ⟨t / 4, by linarith, fun M => ?_⟩
    obtain ⟨N, hn⟩ := eventually_atTop.1
      ((h.and (he.eventually (Iio_mem_nhds (show 0 < t / 8 by linarith)))).and
        (hr.eventually (Iio_mem_nhds (half_pos hη))))
    obtain ⟨x, hx, hu⟩ := hE (max M N)
    obtain ⟨⟨⟨hl,hd,hb⟩,h₁⟩,h₂⟩ := hn x (le_trans (le_max_right _ _) hx)
    change ε x < t / 8 at h₁
    change ρ x < η / 2 at h₂
    have hm : t / 2 ≤ m x := by
      by_contra hn'
      have hmul := mul_nonneg (by linarith : 0 ≤ t / 2 - m x)
        (by linarith : 0 ≤ t / 2 + m x)
      linarith [(abs_le.mp hb).1]
    exact ⟨x, le_trans (le_max_left _ _) hx, by linarith [(abs_le.mp hd).2]⟩


/-- Finite input for a moving collection of bands. Rows are tagged by
band index, and close p q marks precisely the products to be removed.
The analytic hypothesis is a uniform reconstruction about a nonnegative
number, which is allowed to be zero. -/
structure BandData (ι κ : Type*) [DecidableEq κ] where
  rows : Finset ι
  bands : Finset κ
  first : κ
  first_mem : first ∈ bands
  tag : ι → κ
  valid : ∀ p ∈ rows, tag p ∈ bands
  weight : ι → ℝ
  close : ι → ι → Prop
  dec : DecidableRel close
  degree : ℝ
  bound : ℝ
  center : ℝ
  error : ℝ
  nonneg : 0 ≤ center
  count : ∀ p ∈ rows, ((@Finset.filter ι (close p) (dec p) rows).card : ℝ) ≤ degree
  size : ∀ p ∈ rows, |weight p / bands.card| ≤ bound
  uniform : ∀ j ∈ bands, |(∑ p ∈ rows.filter (fun p => tag p = j),
    weight p) - center| ≤ error

namespace BandData
variable [DecidableEq κ] (d : BandData ι κ)

def response (j : κ) : ℝ :=
  ∑ p ∈ d.rows.filter (fun p => d.tag p = j), d.weight p

def tail : ℝ := by
  letI := d.dec
  exact part d.rows (fun p => d.weight p / d.bands.card) (fun p q => ¬ d.close p q)

def loss : ℝ := d.rows.card * (d.degree * d.bound ^ 2)

theorem comparison :
    -d.error ≤ mean d.bands d.response ∧
    |mean d.bands d.response - d.response d.first| ≤ 2 * d.error ∧
    |mean d.bands d.response ^ 2 - d.tail| ≤ d.loss := by
  have hm : |mean d.bands d.response - d.center| ≤ d.error :=
    mean_error ⟨d.first, d.first_mem⟩ d.uniform
  have hf : |d.response d.first - d.center| ≤ d.error := d.uniform _ d.first_mem
  obtain ⟨ml, mu⟩ := abs_le.mp hm
  obtain ⟨fl, fu⟩ := abs_le.mp hf
  refine ⟨by linarith [d.nonneg], abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  let _ := d.dec
  unfold response
  rw [tagged_mean d.rows d.bands d.tag d.weight d.valid]
  exact far_error d.rows _ d.close d.count d.size

theorem first_iff_tail (family : ℝ → BandData ι κ)
    (he : Tendsto (fun x => (family x).error) atTop (𝓝 0))
    (hr : Tendsto (fun x => (family x).loss) atTop (𝓝 0)) :
    Above (fun x => (family x).response (family x).first) 0 ↔
      Above (fun x => (family x).tail) 0 :=
  far_strict_iff (m := fun x => mean (family x).bands (family x).response)
    he hr (Eventually.of_forall fun x => (family x).comparison)

end BandData

end RiemannResearch.Analysis.FMZAnnular

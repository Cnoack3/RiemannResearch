import RiemannResearch.Analysis.HankelMobiusGCD

/-!
# Isolating a single shifted prime pair in a short Mellin window

Source: user question of 21 December 2026 on applying the gcd-six energy
to twins. The filter here acts on primes and uses a growing bandwidth.
All finite leakage estimates are unconditional.
-/

noncomputable section
open scoped BigOperators
open Filter
namespace RiemannResearch.Analysis.TwinMellinWindow

/-- The gcd-six energy has no raw shift-two summands. -/
theorem gap_two_excluded (n : ℕ) : n.gcd (n + 2) ≠ 6 := by
  intro he
  have h := Nat.gcd_dvd_left n (n + 2)
  have h' := Nat.gcd_dvd_right n (n + 2)
  rw [he] at h h'
  omega

private theorem distortion_one {X p q η : ℝ} (hx : 0 < X) (hp : X ≤ p)
    (hpq : p ≤ q) (hq : q ≤ X * (1 + η)) :
    |X * (Real.log q - Real.log p) - (q - p)| ≤ η * |q - p| := by
  have hp' := hx.trans_le hp
  have hq' := hp'.trans_le hpq
  have hu := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  have hl := Real.log_le_sub_one_of_pos (div_pos hp' hq')
  rw [Real.log_div hq'.ne' hp'.ne'] at hu
  rw [Real.log_div hp'.ne' hq'.ne'] at hl
  have h₁ := (le_div_iff₀ hp').mp (show 1 + (Real.log q - Real.log p) ≤ q / p from
    by linarith)
  have h₂ := (le_div_iff₀ hq').mp (show 1 + (Real.log p - Real.log q) ≤ p / q from
    by linarith)
  have ha := sub_nonneg.mpr (Real.log_le_log hp' hpq)
  have hb := mul_le_mul_of_nonneg_right hp ha
  have hc := mul_le_mul_of_nonneg_right hq ha
  have he : 0 ≤ η := by nlinarith [hp.trans (hpq.trans hq)]
  have hd : X * (Real.log q - Real.log p) ≤ q - p := by nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hd he]
  · linarith [mul_nonneg he (sub_nonneg.mpr hpq)]

theorem distortion {X p q η : ℝ} (hx : 0 < X) (hp : X ≤ p) (hp' : p ≤ X * (1 + η))
    (hq : X ≤ q) (hq' : q ≤ X * (1 + η)) :
    |X * (Real.log q - Real.log p) - (q - p)| ≤ η * |q - p| := by
  rcases le_total p q with h|h
  · exact distortion_one hx hp h hq'
  · rw [show X * (Real.log q - Real.log p) - (q - p) =
        -(X * (Real.log p - Real.log q) - (p - q)) by ring, abs_neg, abs_sub_comm q p]
    exact distortion_one hx hq h hp'

/-- A zero at every other even integer, including the diagonal. -/
def response (u : ℝ) := Real.sinc (Real.pi / 2 * (u - 2)) ^ 4

theorem response_nonneg (u : ℝ) : 0 ≤ response u := by unfold response; positivity

theorem response_le {u η : ℝ} {m : ℤ} (hη : 0 ≤ η) (he : η ≤ 1 / 4)
    (hm : m ≠ 0) (hu : |u - 2 - 2 * m| ≤ 4 * η * |(m : ℝ)|) :
    response u ≤ (4 * η) ^ 4 := by
  let t : ℝ := Real.pi / 2 * (u - 2)
  let y : ℝ := m * Real.pi
  have hy : 0 < |y| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hm) Real.pi_ne_zero)
  have hdiff : |t - y| ≤ 2 * η * |y| := by
    rw [show t - y = Real.pi / 2 * (u - 2 - 2 * m) by unfold t y; ring,
      abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    refine (mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le).trans ?_
    unfold y
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact le_of_eq (by ring)
  have ht : |y| ≤ 2 * |t| := by
    have ha := abs_sub_abs_le_abs_sub y t
    rw [abs_sub_comm] at ha
    nlinarith [mul_le_mul_of_nonneg_right he hy.le]
  have ht' := abs_pos.mp (show 0 < |t| by linarith)
  have hs : |Real.sin t| ≤ |t - y| := by
    have hz : Real.sin y = 0 := Real.sin_int_mul_pi m
    simpa only [hz, sub_zero] using Real.abs_sin_sub_sin_le t y
  have hf : |Real.sinc t| ≤ 4 * η := by
    rw [Real.sinc_of_ne_zero ht', abs_div, div_le_iff₀ (abs_pos.mpr ht')]
    exact (hs.trans hdiff).trans (by nlinarith [mul_le_mul_of_nonneg_left ht hη])
  have hb := pow_le_pow_left₀ (abs_nonneg _) hf 4
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.sinc t ^ 4)] at hb
  exact hb

def pairValue (X : ℝ) (p q : ℕ) : ℝ :=
  response (X * (Real.log q - Real.log p))

theorem pair_le {p q : ℕ} {X η : ℝ}
    (hx : 0 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 4)
    (hp : X ≤ p) (hp' : (p : ℝ) ≤ X * (1 + η))
    (hq : X ≤ q) (hq' : (q : ℝ) ≤ X * (1 + η))
    (hpo : Odd p) (hqo : Odd q) (hne : q ≠ p + 2) :
    pairValue X p q ≤ (4 * η) ^ 4 := by
  obtain ⟨i,hi⟩ := hpo
  obtain ⟨j,hj⟩ := hqo
  let m : ℤ := j - (i : ℤ) - 1
  have hm : m ≠ 0 := by unfold m; omega
  have hh : (q : ℝ) - p = 2 + 2 * m := by
    unfold m
    rw [hi,hj]
    push_cast
    ring
  have ha : 1 ≤ |(m : ℝ)| := by
    have hy : (1 : ℤ) ≤ |m| := by
      have hf : (0 : ℤ) < |m| := abs_pos.mpr hm
      omega
    exact_mod_cast hy
  apply response_le hη he hm
  rw [sub_sub, ← hh]
  refine (distortion hx hp hp' hq hq').trans ?_
  rw [hh]
  have hb : |2 + 2 * (m : ℝ)| ≤ 4 * |(m : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hη]

/-- Any collection of primes in a short multiplicative window. -/
def PrimeWindow (X η : ℝ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ (p : ℝ) ≤ X * (1 + η)

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, Real.log p

def energy (P : Finset ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, Real.log p * Real.log q * pairValue X p q

def twins (P : Finset ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if q = p + 2 then Real.log p * Real.log q * pairValue X p q else 0

def leakage (P : Finset ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if q = p + 2 then 0 else Real.log p * Real.log q * pairValue X p q

theorem decomposition (P : Finset ℕ) (X : ℝ) :
    energy P X = twins P X + leakage P X := by
  unfold energy twins leakage
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by split <;> simp

theorem leakage_bounds {P : Finset ℕ} {X η : ℝ}
    (hw : PrimeWindow X η P) (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 4) :
    0 ≤ leakage P X ∧ leakage P X ≤ mass P ^ 2 * (4 * η) ^ 4 := by
  have hl (p : ℕ) (hp : p ∈ P) := Real.log_nonneg
    ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  have ho (p : ℕ) (hp : p ∈ P) : Odd p := by
    apply (hw p hp).1.odd_of_ne_two
    intro h
    have ha := (hw p hp).2.1
    rw [h, Nat.cast_ofNat] at ha
    linarith
  constructor
  · refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hl p hp) (hl q hq)) (response_nonneg _)
  · unfold mass leakage
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq => ?_
    have h := mul_nonneg (hl p hp) (hl q hq)
    split
    · exact mul_nonneg h (by positivity)
    · rename_i hne
      exact mul_le_mul_of_nonneg_left (pair_le (by linarith : 0 < X) hη he
        (hw p hp).2.1 (hw p hp).2.2 (hw q hq).2.1 (hw q hq).2.2 (ho p hp) (ho q hq) hne) h

theorem detects {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 4)
    (h : mass P ^ 2 * (4 * η) ^ 4 < energy P X) :
    ∃ p ∈ P, p + 2 ∈ P := by
  by_contra! hn
  have hz : twins P X = 0 := by
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have hne : q ≠ p + 2 := by
      intro e
      subst q
      exact hn p hp hq
    rw [if_neg hne]
  rw [decomposition, hz, zero_add] at h
  exact (not_lt_of_ge (leakage_bounds hw hx hη he).2) h

/-- The strict inequality is the missing arithmetic input. -/
theorem unbounded_twins
    (h : ∀ A : ℝ, ∃ X η : ℝ, ∃ P : Finset ℕ, A < X ∧ 2 < X ∧
      0 ≤ η ∧ η ≤ 1 / 4 ∧ PrimeWindow X η P ∧ mass P ^ 2 * (4 * η) ^ 4 < energy P X) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro B
  obtain ⟨X,η,P,hB,hx,hη,he,hw,hc⟩ := h B
  obtain ⟨p,hp,hq⟩ := detects hw hx hη he hc
  exact ⟨p,by exact_mod_cast hB.trans_le (hw p hp).2.1,(hw p hp).1,(hw (p+2) hq).1⟩

/-- A genuine twin gives a response of at least one half for sufficiently
small relative width. The constant is independent of the center X. -/
theorem response_half : ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - 2| < δ → 1 / 2 < response u := by
  have hc : Continuous response := by
    unfold response
    exact (Real.continuous_sinc.comp (by fun_prop : Continuous (fun u : ℝ =>
      Real.pi / 2 * (u - 2)))).pow 4
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 2)) (1 / 2)
    (by norm_num)
  refine ⟨δ,hδ,fun u hu => ?_⟩
  have hh := hd (show dist u 2 < δ by rwa [Real.dist_eq])
  rw [Real.dist_eq, show response 2 = 1 by simp [response]] at hh
  linarith [(abs_lt.mp hh).1]

/-- The same threshold works even for a window containing just one twin.
The mass bound is automatic for the power window in the note, eventually. -/
theorem detection_iff : ∃ δ : ℝ, 0 < δ ∧ ∀ {P : Finset ℕ} {X η : ℝ},
    PrimeWindow X η P → 2 < X → 2 ≤ Real.log X → 0 ≤ η → η ≤ 1 / 4 →
    2 * η < δ → mass P ^ 2 * (4 * η) ^ 4 ≤ 1 →
    (mass P ^ 2 * (4 * η) ^ 4 < energy P X ↔ ∃ p ∈ P, p + 2 ∈ P) := by
  obtain ⟨δ,hδ,hd⟩ := response_half
  refine ⟨δ,hδ,?_⟩
  intro P X η hw hx hl hη he hwid hb
  refine ⟨detects hw hx hη he,?_⟩
  rintro ⟨p,hp,hq⟩
  have hx' : 0 < X := by linarith
  have hh := distortion hx' (hw p hp).2.1 (hw p hp).2.2
    (hw (p + 2) hq).2.1 (hw (p + 2) hq).2.2
  rw [show ((↑(p + 2) : ℝ) - p) = 2 by push_cast; ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  have hs : 1 / 2 < pairValue X p (p + 2) := hd _ (hh.trans_lt (by linarith))
  have hl' (q : ℕ) (hq : q ∈ P) : 2 ≤ Real.log q :=
    hl.trans (Real.log_le_log hx' (hw q hq).2.1)
  have hn (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P) :
      0 ≤ Real.log a * Real.log b * pairValue X a b :=
    mul_nonneg (mul_nonneg (by linarith [hl' a ha]) (by linarith [hl' b hb])) (response_nonneg _)
  have hm : 4 ≤ Real.log p * Real.log (p + 2 : ℕ) := by
    nlinarith [hl' p hp,hl' (p + 2) hq]
  have hy : 1 < Real.log p * Real.log (p + 2 : ℕ) * pairValue X p (p + 2) := by
    nlinarith
  apply (hb.trans_lt hy).trans_le
  exact (Finset.single_le_sum (hn p hp) hq).trans (Finset.single_le_sum
    (fun a ha => Finset.sum_nonneg (hn a ha)) hp)

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.leakage_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leakage_bounds

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.unbounded_twins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_twins

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.detection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms detection_iff

end RiemannResearch.Analysis.TwinMellinWindow

end

/-!
# One-sided tests on translated blocks for multiple zeta zeros

Source: the 21 December 2026 follow-up to the continuous Möbius energy.
The spectral approximation is a separate hypothesis. See MOBIUS_MELLIN_WINDOWS.md
for its paper proof and the independent open arithmetic estimate.
-/

noncomputable section
open Filter Zeta23 LiCriterion
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid
open ActualZeroOrdinate

/-- The cost of an arbitrary interval of consecutive samples. -/
def blockCost (F : ℕ → ℝ) (s N : ℕ) :=
  ∑ j ∈ Finset.range N, max (F (s + j)) 0

/-- A single frequency has interval sums bounded below uniformly in the
starting point, including at resonance. -/
theorem cosine_floor (a : ℝ) : ∃ C : ℝ, ∀ s N : ℕ,
    -C ≤ ∑ j ∈ Finset.range N, Real.cos (↑(s + j) * a) := by
  by_cases h : Real.sin (a / 2) = 0
  · have hc : Real.cos a = 1 := by
      rw [show a = 2 * (a / 2) by ring, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (a / 2)]
    have hs : Real.sin a = 0 := by
      rw [show a = 2 * (a / 2) by ring, Real.sin_two_mul, h]
      ring
    have he (n : ℕ) : Real.cos (n * a) = 1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, ih, hc, hs]; ring
    refine ⟨0, fun s N => ?_⟩
    simp only [neg_zero]
    exact Finset.sum_nonneg fun j _ => by rw [he]; exact zero_le_one
  let f (n : ℕ) := Real.sin (n * a - a / 2)
  have hd (n : ℕ) : f (n + 1) - f n = Real.cos (n * a) * (2 * Real.sin (a / 2)) := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, show (n + 1 : ℝ) * a - a / 2 = n * a + a / 2 by ring,
        Real.sin_add, Real.sin_sub]
    ring
  refine ⟨2 / |2 * Real.sin (a / 2)|, fun s N => ?_⟩
  have ht : (∑ j ∈ Finset.range N, Real.cos (↑(s + j) * a)) * (2 * Real.sin (a / 2)) =
      f (s + N) - f s := by
    rw [Finset.sum_mul]
    simp_rw [← hd, Nat.add_assoc]
    simpa using Finset.sum_range_sub (fun j => f (s + j)) N
  apply (neg_le_of_abs_le ?_)
  rw [le_div_iff₀ (abs_pos.mpr (mul_ne_zero two_ne_zero h)), ← abs_mul, ht]
  refine (abs_sub _ _).trans ?_
  unfold f
  linarith [Real.abs_sin_le_one ((↑(s + N) : ℝ) * a - a / 2), Real.abs_sin_le_one (s * a - a / 2)]

/-- A nonnegative bounded test picks up a linear lower bound on its own
frequency. Aliases and phase coincidences require no independence assumption. -/
theorem weighted_cosine_floor (b a : ℝ) : ∃ C : ℝ, ∀ s N : ℕ,
    (if a = b then (N : ℝ) / 2 else 0) - C ≤
      ∑ j ∈ Finset.range N, (1 + Real.cos (↑(s + j) * b)) * Real.cos (↑(s + j) * a) := by
  obtain ⟨A,ha⟩ := cosine_floor a
  obtain ⟨B,hb⟩ := cosine_floor (a + b)
  obtain ⟨D,hd⟩ := cosine_floor (a - b)
  refine ⟨A + B / 2 + |D| / 2, fun s N => ?_⟩
  have he (x : ℝ) : (1 + Real.cos (x * b)) * Real.cos (x * a) =
      Real.cos (x * a) + Real.cos (x * (a + b)) / 2 + Real.cos (x * (a - b)) / 2 := by
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_div]
  split_ifs with h
  · rw [sub_eq_zero.mpr h]
    simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith [ha s N, hb s N, abs_nonneg D]
  · linarith [ha s N, hb s N, hd s N, le_abs_self D]

/-- Selberg's second von Mangoldt function, μ * (log²). -/
def secondLambda (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log (↑(n / d) : ℝ)) ^ 2

/-- Compact autocorrelation of exp(x) on [0,log(4/3)]. -/
def bump (x : ℝ) : ℝ :=
  if |x| ≤ Real.log (4 / 3) then ((16 / 9) * Real.exp (-|x|) - Real.exp |x|) / 2 else 0

/-- Only integers in [3·4^j/4, 4·4^j/3] can contribute. -/
def selbergSample (j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (2 * 4 ^ j), secondLambda n / Real.sqrt n *
    bump (j * Real.log 4 - Real.log n)

/-- The symmetric five-term operation, indexed by its left endpoint. -/
def fiveTerms (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 * f n - 20 * f (n + 1) + 33 * f (n + 2) - 20 * f (n + 3) + 4 * f (n + 4)

/-- The whole residue from the pole at 1 disappears exactly. -/
theorem kill_pole (A B : ℝ) (n : ℕ) :
    fiveTerms (fun j => 2 ^ j * (A * j + B)) n = 0 := by
  unfold fiveTerms
  simp only [pow_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem wave_response (a x : ℝ) :
    4 * Real.cos (x - 2 * a) - 20 * Real.cos (x - a) + 33 * Real.cos x -
      20 * Real.cos (x + a) + 4 * Real.cos (x + 2 * a) =
      (5 - 4 * Real.cos a) ^ 2 * Real.cos x := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_add, Real.cos_add, Real.cos_two_mul]
  ring

/-- The first two samples have no influence on the late-block test. -/
def selbergExcess (j : ℕ) : ℝ :=
  fiveTerms selbergSample (j - 2) / (j * Real.log 4)

/-- Twice the transform at a positive ordinate times m(m-1).
Here a = log(4/3), so the modulus squared in the numerator is at least 1/9. -/
def dyadicCoeff (z : ℂ) : ℝ :=
  (zeroMult z : ℝ) * ((zeroMult z - 1 : ℕ) : ℝ) *
    (2 * (1 / 9 + 8 / 3 * (1 - Real.cos (z.im * Real.log (4 / 3)))) / (1 + z.im ^ 2)) *
    (5 - 4 * Real.cos (z.im * Real.log 4)) ^ 2

theorem dyadicCoeff_nonneg (z : ℂ) : 0 ≤ dyadicCoeff z := by
  have h := sub_nonneg.mpr (Real.cos_le_one (z.im * Real.log (4 / 3)))
  unfold dyadicCoeff
  positivity

theorem dyadicCoeff_pos {z : ℂ} {H : ℝ} (hz : z ∈ cutoff H) (hm : zeroMult z ≠ 1) :
    0 < dyadicCoeff z := by
  have hp := multiplicity_pos hz
  have hq : 0 < zeroMult z - 1 := by omega
  have h := sub_nonneg.mpr (Real.cos_le_one (z.im * Real.log (4 / 3)))
  have hpos : 0 < 5 - 4 * Real.cos (z.im * Real.log 4) := by
    linarith [Real.cos_le_one (z.im * Real.log 4)]
  unfold dyadicCoeff
  positivity

def dyadicPhase (z : ℂ) := z.im * Real.log 4

def dyadicSeries (T : ℝ) (n : ℕ) :=
  ∑ z ∈ cutoff T, dyadicCoeff z * Real.cos (n * dyadicPhase z)

/-- Finite cutoff approximation in the late samples. No uniformity of the
starting index in T or in the requested precision is needed. -/
def DyadicApprox (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧
    ∀ᶠ n in atTop, |F n - dyadicSeries T n| ≤ ε

/-- The finite weighted sum dominates the contribution of one chosen
frequency. The cost C can depend on the entire finite cutoff. -/
theorem series_floor {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) :
    ∃ C : ℝ, ∀ s N : ℕ, dyadicCoeff z * (N / 2 : ℝ) - C ≤
      ∑ j ∈ Finset.range N, (1 + Real.cos (↑(s + j) * dyadicPhase z)) *
        dyadicSeries T (s + j) := by
  classical
  choose D hD using fun w => weighted_cosine_floor (dyadicPhase z) (dyadicPhase w)
  refine ⟨∑ w ∈ cutoff T, dyadicCoeff w * D w, fun s N => ?_⟩
  let g (w : ℂ) := dyadicCoeff w *
    (if dyadicPhase w = dyadicPhase z then (N : ℝ) / 2 else 0)
  have hg : dyadicCoeff z * (N / 2 : ℝ) ≤ ∑ w ∈ cutoff T, g w := by
    have hn (w : ℂ) (_ : w ∈ cutoff T) : 0 ≤ g w := by
      unfold g
      exact mul_nonneg (dyadicCoeff_nonneg w) (by split <;> positivity)
    simpa [g] using Finset.single_le_sum hn hz
  refine (sub_le_sub hg le_rfl).trans ?_
  unfold dyadicSeries
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  unfold g
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hD w s N) (dyadicCoeff_nonneg w)).trans ?_
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by ring)

/-- Every sufficiently late translated interval has this lower bound.
Taking the approximation error arbitrarily small recovers b(z)/4 per sample. -/
theorem block_floor {F : ℕ → ℝ} (hp : DyadicApprox F) {H : ℝ} {z : ℂ}
    (hz : z ∈ cutoff H) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∃ C : ℝ, ∀ s N : ℕ, J ≤ s →
      (dyadicCoeff z / 4 - ε) * N - C ≤ blockCost F s N := by
  obtain ⟨T,hT,he⟩ := hp ε hε H
  obtain ⟨J,hJ⟩ := eventually_atTop.1 he
  obtain ⟨hz₁,hz₂,hz₃⟩ := mem_cutoff.mp hz
  obtain ⟨C,hC⟩ := series_floor (mem_cutoff.mpr ⟨hz₁,hz₂,hz₃.trans hT⟩)
  refine ⟨J,C / 2,fun s N hs => ?_⟩
  have hbound (n : ℕ) (hn : J ≤ n) : (1 + Real.cos (n * dyadicPhase z)) *
      dyadicSeries T n ≤ 2 * max (F n) 0 + 2 * ε := by
    have hu := (abs_le.mp (hJ n hn)).1
    have hw := Real.neg_one_le_cos (n * dyadicPhase z)
    apply (mul_le_mul_of_nonneg_left
      (show dyadicSeries T n ≤ max (F n) 0 + ε by linarith [le_max_left (F n) 0])
      (show 0 ≤ 1 + Real.cos (n * dyadicPhase z) by linarith)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.cos_le_one (n * dyadicPhase z)])
      (add_nonneg (le_max_right _ _) hε.le)
  have h := (hC s N).trans (Finset.sum_le_sum fun j _ =>
    hbound (s + j) (hs.trans (Nat.le_add_right _ _)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h
  unfold blockCost
  linarith

/-- Arbitrarily long late blocks of small average positive excess. -/
def SparseBlockSaving (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ s N : ℕ, J ≤ s ∧ J ≤ N ∧ blockCost F s N ≤ ε * N

theorem simple_iff_sparseBlocks (rh : RiemannHypothesis) {F : ℕ → ℝ} (hp : DyadicApprox F) :
    (∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) ↔ SparseBlockSaving F := by
  constructor
  · intro hs ε hε J
    obtain ⟨T,_,he⟩ := hp ε hε 0
    obtain ⟨s,hs₀⟩ := eventually_atTop.1 he
    refine ⟨max s J,J,le_max_right _ _,le_rfl,?_⟩
    have hz (n : ℕ) : dyadicSeries T n = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      simp [dyadicCoeff, hs w (mem_cutoff.mp hw).1]
    unfold blockCost
    calc
      _ ≤ ∑ _j ∈ Finset.range J, ε := by
        refine Finset.sum_le_sum fun j _ => max_le ?_ hε.le
        have hu := hs₀ (max s J + j) ((le_max_left _ _).trans (Nat.le_add_right _ _))
        rw [hz, sub_zero] at hu
        exact (le_abs_self _).trans hu
      _ = _ := by simp [mul_comm]
  · intro hb
    apply (simple_iff_saturated rh).mpr
    intro A
    obtain ⟨H,hA,hH⟩ := regular_above A
    refine ⟨H,hA.le,hH.1.le,(saturated_iff rh hH.1.le).mpr ?_⟩
    intro z hz
    by_contra hm
    have hpz := dyadicCoeff_pos hz hm
    have he : 0 < dyadicCoeff z / 16 := by positivity
    obtain ⟨J,C,hC⟩ := block_floor hp hz he
    obtain ⟨M,hM⟩ := exists_nat_gt (C / (dyadicCoeff z / 8))
    obtain ⟨s,N,hs,hN,hb'⟩ := hb _ he (max J M)
    have hn : (M : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have hu := (div_lt_iff₀ (by positivity : 0 < dyadicCoeff z / 8)).mp (hM.trans_le hn)
    linarith [hC s N ((le_max_left _ _).trans hs)]

theorem blocks_iff_six (rh : RiemannHypothesis) {F : ℕ → ℝ} (hp : DyadicApprox F)
    (h6 : ∀ H, Regular H → DivisorProfile H (gcdEnergy 6 H)) :
    SparseBlockSaving F ↔ ∀ A : ℝ, ∃ H : ℝ, A < H ∧ Regular H ∧
      QuadraticSaving (gcdEnergy 6 H) :=
  (simple_iff_sparseBlocks rh hp).symm.trans (simple_iff_quadratic rh (gcdEnergy 6) h6)

/-- Concrete purely arithmetic version. Both analytic expansions are explicit
hypotheses, and the saving on the left is open. -/
theorem selberg_iff_six (rh : RiemannHypothesis) (hp : DyadicApprox selbergExcess)
    (h6 : ∀ H, Regular H → DivisorProfile H (gcdEnergy 6 H)) :
    SparseBlockSaving selbergExcess ↔ ∀ A : ℝ, ∃ H : ℝ, A < H ∧ Regular H ∧
      QuadraticSaving (gcdEnergy 6 H) :=
  blocks_iff_six rh hp h6

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.block_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_floor

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.simple_iff_sparseBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_sparseBlocks

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.blocks_iff_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blocks_iff_six

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.kill_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kill_pole

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.wave_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wave_response

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.selberg_iff_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selberg_iff_six

end RiemannResearch.Analysis.HankelWindow.MobiusGrid

end

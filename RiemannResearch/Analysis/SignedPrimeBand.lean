import RiemannResearch.Analysis.PrimePacketEnergy

/-!
# A signed high-frequency criterion for simplicity

Source: THEOREM_CATALOG_PRIME_PACKET_ENERGY_20261222.md, the follow-up
question on the signed complement and THEOREM_CATALOG_SIGNED_PRIME_BAND_20261222.md.
All trace, analytic approximation and cofinal arithmetic hypotheses are explicit.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand

def L (T : ℝ) := Real.log T / (2 * Real.pi)
def h (T r : ℝ) := r / L T
def freq (T r v : ℝ) := (21/40) * v * L T / r
def triangle (T u : ℝ) := max 0 (1 - 4 * |u| / L T)

def low (T r : ℝ) :=
  packetMean fun v => triangle T (freq T r v) * (primeRow T r v ^ 2 - primeDiagonal T)

def high (T r : ℝ) := excess T r - low T r

def J (T r u : ℝ) :=
  triangle T u * cosineTransform (fun t => packet t ^ 2) (h T r * u)

/-- The triangular taper kills every term with n > T^(1/4) when T > 1. -/
def mainTerm (T r : ℝ) :=
  let Y := T + Real.sqrt T
  h T r * ((8/7) * (∫ t in (-Y)..Y, gammaDensity t ^ 2) +
    Y / Real.pi ^ 2 * (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 / n *
      J T r (Real.log n / (2 * Real.pi))) -
    (∫ t in (-Y)..Y, gammaDensity t) * (∫ u : ℝ, J T r u))

def signedValue (T r : ℝ) := high T r + mainTerm T r

theorem signed_exact (T r : ℝ) :
    signedValue T r = excess T r + (mainTerm T r - low T r) := by
  unfold signedValue high
  ring

def Below (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ T in atTop, f T ≤ b - ε

theorem below_transfer {f g : ℝ → ℝ} {a b : ℝ}
    (hlim : Tendsto (fun T => f T - g T) atTop (𝓝 (a - b)))
    (hg : Below g b) : Below f a := by
  obtain ⟨ε,hε,hg⟩ := hg
  refine ⟨ε/2,by linarith,?_⟩
  have hb := hlim.eventually (gt_mem_nhds (show a-b < a-b+ε/2 by linarith))
  exact (hg.and_eventually hb).mono (fun T hT => by linarith [hT.1,hT.2])

theorem signed_iff {s : ℝ → ℝ}
    (hl : Tendsto (fun T => mainTerm T (s T) - low T (s T)) atTop (𝓝 0)) :
    Below (fun T => signedValue T (s T)) 4 ↔ Below (fun T => excess T (s T)) 4 := by
  constructor
  · apply below_transfer
    have he (T : ℝ) : excess T (s T) - signedValue T (s T) =
        -(mainTerm T (s T) - low T (s T)) := by rw [signed_exact]; ring
    simpa only [he,sub_self,neg_zero] using hl.neg
  · apply below_transfer
    have he (T : ℝ) : signedValue T (s T) - excess T (s T) =
        mainTerm T (s T) - low T (s T) := by rw [signed_exact]; ring
    simpa only [he,sub_self] using hl

theorem signed_simplicity {s : ℝ → ℝ}
    (ht : ∀ᶠ T in atTop, 0 < s T ∧ Nonempty (LinearData T (s T)))
    (hl : Tendsto (fun T => mainTerm T (s T) - low T (s T)) atTop (𝓝 0))
    (hb : Below (fun T => signedValue T (s T)) 4) :
    RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1 := by
  obtain ⟨ε,hε,hb⟩ := (signed_iff hl).mp hb
  exact global_strict_four ht (hb.mono (fun _ hT => by linarith))

/-! ## Ordinary primes beyond the transition band -/

/-- This uses primes only, even at a prescribed finite height. -/
def ordinaryLine (T u : ℝ) :=
  -(∑' p : ℕ, if p.Prime then
      Real.log p / Real.sqrt p *
      (cosineTransform (heightWeight T) (u - Real.log p / (2 * Real.pi)) +
        cosineTransform (heightWeight T) (u + Real.log p / (2 * Real.pi)))
    else 0) / (2 * Real.pi)

def gate (k T u : ℝ) := min 1 (max 0 (|u| / L T - k))

def blended (k T r v : ℝ) :=
  let x := primeRow T r v + 1 / 2
  x + gate k T (freq T r v) * (ordinaryLine T (freq T r v) - x)

def ordinaryEnergy (k T r : ℝ) := centered (blended k T r) (primeDiagonal T)

theorem deep_eq {k T r v : ℝ} (hu : k + 1 ≤ |freq T r v| / L T) :
    blended k T r v = ordinaryLine T (freq T r v) := by
  have hg : gate k T (freq T r v) = 1 :=
    min_eq_left (le_trans (by linarith : 1 ≤ |freq T r v| / L T - k) (le_max_right _ _))
  simp only [blended,hg,one_mul]
  ring

theorem gate_error {k T r η : ℝ} (hη : 0 ≤ η)
    (he : ∀ v, k < |freq T r v| / L T →
      |ordinaryLine T (freq T r v) - (primeRow T r v + 1 / 2)| ≤ η) (v : ℝ) :
    |blended k T r v - (primeRow T r v + 1 / 2)| ≤ η := by
  simp only [blended,add_sub_cancel_left,abs_mul]
  by_cases h : k < |freq T r v| / L T
  · have hn : 0 ≤ gate k T (freq T r v) :=
      le_min zero_le_one (le_max_left _ _)
    rw [abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans (he v h)
  · have hg : gate k T (freq T r v) = 0 := by
      rw [gate,max_eq_left (sub_nonpos.mpr (not_lt.mp h)),min_eq_right zero_le_one]
    simpa only [hg,abs_zero,zero_mul] using hη

/-- The trace approximation starts only at the lower edge of the band.
The constant 1/4 and the linear term both survive the diagonal subtraction. -/
theorem correction {k T r M η : ℝ}
    (hc : Continuous (primeRow T r)) (hp : Continuous (blended k T r))
    (hm : ∀ v, |primeRow T r v| ≤ M) (hη : 0 ≤ η)
    (he : ∀ v, k < |freq T r v| / L T →
      |ordinaryLine T (freq T r v) - (primeRow T r v + 1 / 2)| ≤ η) :
    |ordinaryEnergy k T r - (excess T r + packetMean (primeRow T r) + 1/4)| ≤
      4 * (η * (2 * (M + 1 / 2) + η)) := by
  have hM (v : ℝ) : |primeRow T r v + 1 / 2| ≤ M + 1 / 2 := by
    have h := abs_add_le (primeRow T r v) (1 / 2)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h
    linarith [hm v]
  unfold ordinaryEnergy excess
  rw [← shifted_square hc]
  exact centered_change (hc.add continuous_const) hp hM (gate_error hη he) _

/-- Sufficient bound using only uniform control of the linear trace errors.
There is no hypothesis that the linear packet mean is small. -/
theorem ordinary_criterion {k : ℝ} {s M η : ℝ → ℝ}
    (ht : ∀ᶠ T in atTop, 0 < s T ∧ Nonempty (LinearData T (s T)))
    (hl : Tendsto (fun T => mainTerm T (s T) - low T (s T)) atTop (𝓝 0))
    (hc : ∀ᶠ T in atTop, Continuous (primeRow T (s T)) ∧ Continuous (blended k T (s T)))
    (hm : ∀ᶠ T in atTop, ∀ v, |primeRow T (s T) v| ≤ M T)
    (he : ∀ᶠ T in atTop, 0 ≤ η T ∧ ∀ v, k < |freq T (s T) v| / L T →
      |ordinaryLine T (freq T (s T) v) - (primeRow T (s T) v + 1 / 2)| ≤ η T)
    (hs : Tendsto (fun T => 4 * (η T * (2 * (M T + 1 / 2) + η T))) atTop (𝓝 0))
    (hb : Below (fun T => ordinaryEnergy k T (s T)) (17 / 4)) :
    Below (fun T => signedValue T (s T)) 4 ∧
      (RiemannHypothesis ∧ ∀ z : ℂ, IsNontrivialZero z → zeroMult z = 1) := by
  suffices h : Below (fun T => signedValue T (s T)) 4 from
    ⟨h,signed_simplicity ht hl h⟩
  obtain ⟨ε,hε,hb⟩ := hb
  have hs' := hs.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by linarith))
  have hl' := hl.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by linarith))
  refine ⟨ε/2,by linarith,?_⟩
  have hh : ∀ᶠ T in atTop, ordinaryEnergy k T (s T) ≤ 17 / 4 - ε →
      signedValue T (s T) ≤ 4 - ε/2 := by
    filter_upwards [ht,hc,hm,he,hs',hl'] with T hT hC hM hE hS hL
    intro hbT
    have hp := firstMoment_nonneg hT.2.some
    have hq := (abs_le.mp (correction hC.1 hC.2 hM hE.1 hE.2)).1
    rw [signed_exact]
    linarith only [hp,hq,hS,hL,hbT]
  exact (hb.and_eventually hh).mono (fun _ h => h.2 h.1)

end RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand

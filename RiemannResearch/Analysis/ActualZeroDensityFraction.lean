import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative exceptional fractions for marked passage fields

The checked Gabriel--Littlewood estimate retains both exponents in
Chourasiya--Simonič, arXiv:2507.15184v2, Corollary 1, equation (3):
the height exponent is q = 3(1-σ)/(2-σ), and the logarithmic exponent is
2+q. Normalization gives the exact curved exponential kernel below.

The alternative Selberg bound remains conditional on the explicitly
supplied `UniformSelbergDensity a`. The published Conrey--Baluyot range
is every fixed 0 < a < 8/7; the near-line moment provider is not assumed
to have been formalized. Constants are uniform in the moving strip width,
but may depend on a. All counts retain actual analytic multiplicities.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The sharp Ingham exceptional-fraction profile after count normalization. -/
def inghamFractionKernel (T δ : ℝ) : ℝ :=
  (Real.log T)^2 * Real.exp (-(2*δ/(3/2-δ) *
    (Real.log T + Real.log (Real.log T))))

theorem inghamFractionKernel_nonneg (T δ : ℝ) :
    0 ≤ inghamFractionKernel T δ := by
  unfold inghamFractionKernel
  positivity

/-- Exact algebra: no replacement of the logarithmic exponent by three. -/
theorem ingham_fraction_kernel_identity (T δ : ℝ) (hT : 1 < T) (hδ : δ ≤ 1/2) :
    let q := 3*(1-(1/2+δ))/(2-(1/2+δ))
    T^q * (Real.log T)^(2+q) = T * Real.log T * inghamFractionKernel T δ := by
  let L := Real.log T
  let X := Real.log L
  let r := 2*δ/(3/2-δ)
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hL : 0 < L := Real.log_pos hT
  have hd : (3/2:ℝ)-δ ≠ 0 := by linarith
  have hq : 3*(1-(1/2+δ))/(2-(1/2+δ)) = 1-r := by
    dsimp [r]
    rw [show (2:ℝ)-(1/2+δ) = 3/2-δ by ring,
      show (3:ℝ)*(1-(1/2+δ)) = (3/2-δ)-2*δ by ring,
      sub_div,div_self hd]
  have htwo : Real.exp (2*X) = L^2 := by
    rw [show (2:ℝ)*X = (2:ℕ)*X by norm_num, Real.exp_nat_mul, Real.exp_log hL]
  have hwhole : Real.exp (L+3*X) = T*L*L^2 := by
    calc
      _ = Real.exp L * Real.exp X * Real.exp (2*X) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [Real.exp_log hT0,Real.exp_log hL,htwo]
  dsimp only
  rw [hq,Real.rpow_def_of_pos hT0,Real.rpow_def_of_pos hL]
  change Real.exp (L*(1-r)) * Real.exp (X*(2+(1-r))) =
    T*L*(L^2*Real.exp (-(r*(L+X))))
  rw [← Real.exp_add,show L*(1-r)+X*(2+(1-r)) =
    (L+3*X)+-(r*(L+X)) by ring,Real.exp_add,hwhole]
  ring

/-- One constant and one height threshold work for every strip width. -/
theorem exceptional_fraction_ingham_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
      strictTail T δ / (Ncount 0 T : ℝ) ≤ C * inghamFractionKernel T δ := by
  obtain ⟨D,hD,hd⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨32*Real.pi*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_count_ge_log]
    with T hT hcount δ hδ
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hN : 0 < (Ncount 0 T : ℝ) := lt_of_lt_of_le (by positivity) hcount
  have hnorm : T * Real.log T ≤ (16*Real.pi) * (Ncount 0 T : ℝ) := by
    calc
      _ = (16*Real.pi) * (1/(16*Real.pi)*T*Real.log T) := by
        field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  have hσ : 1/2+δ ∈ Icc (1/2:ℝ) 1 := by
    constructor <;> linarith [hδ.1,hδ.2]
  let q := 3*(1-(1/2+δ))/(2-(1/2+δ))
  have hraw := hd T hT (1/2+δ) hσ
  change rightInclusiveCount T (1/2+δ) ≤
    D * min (T*Real.log T) (T^q*(Real.log T)^(2+q)) at hraw
  have htail : strictTail T δ ≤
      2*D*(T*Real.log T)*inghamFractionKernel T δ := by
    calc
      _ ≤ 2*rightInclusiveCount T (1/2+δ) :=
        strictTail_le_twice_inclusive T δ hδ.1
      _ ≤ 2*(D*(T^q*(Real.log T)^(2+q))) := by
        exact mul_le_mul_of_nonneg_left
          (hraw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le))
          (by norm_num)
      _ = _ := by
        rw [ingham_fraction_kernel_identity T δ hT1 hδ.2]
        ring
  have hk := inghamFractionKernel_nonneg T δ
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ _ := htail
    _ = (2*D*inghamFractionKernel T δ)*(T*Real.log T) := by ring
    _ ≤ (2*D*inghamFractionKernel T δ)*((16*Real.pi)*(Ncount 0 T : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

/-- The stronger Selberg option uses a named analytic premise, not a provider. -/
theorem exceptional_fraction_selberg_uniform {a : ℝ} (hD : UniformSelbergDensity a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
      strictTail T δ / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-(a*Real.log T)*δ) := by
  obtain ⟨D,T₀,hD,hT₀,hbound⟩ := hD
  let C := 2*D/(1/(16*Real.pi))+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop T₀,eventually_count_ge_log]
    with T hT hcount δ hδ
  have h := normalized_strictTail_of_selbergDensity T D a δ (1/(16*Real.pi))
    (hT₀.trans_le hT) hD (by positivity) hδ (hbound T hT) hcount
  exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le)

/-- Keep both density bounds and select their smaller value at each height and width. -/
theorem exceptional_fraction_selberg_ingham {a : ℝ} (hD : UniformSelbergDensity a) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) (1/2),
      strictTail T δ / (Ncount 0 T : ℝ) ≤
        min (C * Real.exp (-(a*Real.log T)*δ)) (D * inghamFractionKernel T δ) := by
  obtain ⟨C,hC,hS⟩ := exceptional_fraction_selberg_uniform hD
  obtain ⟨D,hD,hI⟩ := exceptional_fraction_ingham_sharp
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hS,hI] with T hS hI δ hδ
  exact le_min (hS δ hδ) (hI δ hδ)

/-- Solving the full curved Ingham exponent for an exponential exceptional budget. -/
def curvedInghamMarkCut (T g : ℝ) : ℝ :=
  (3*Real.log (Real.log T)+(3/2)*g) /
    (2*Real.log T+4*Real.log (Real.log T)+g)

theorem ingham_fraction_kernel_curved {T g : ℝ} (hL : 0 < Real.log T)
    (hX : 0 ≤ Real.log (Real.log T)) (hg : 0 ≤ g)
    (hcut : curvedInghamMarkCut T g ≤ 1/2) :
    inghamFractionKernel T (curvedInghamMarkCut T g) = Real.exp (-g) := by
  let L := Real.log T
  let X := Real.log L
  let δ := curvedInghamMarkCut T g
  have hLn : L ≠ 0 := ne_of_gt hL
  have hden : 0 < 2*L+4*X+g := by positivity
  have hgap : 0 < (3/2:ℝ)-δ := by change δ ≤ 1/2 at hcut; linarith
  have hid : (2*δ/((3/2:ℝ)-δ))*(L+X) = 2*X+g := by
    rw [div_mul_eq_mul_div,div_eq_iff hgap.ne']
    dsimp [δ,curvedInghamMarkCut,L,X]
    field_simp [hden.ne']
    <;> ring
  have htwo : Real.exp (2*X) = L^2 := by
    rw [show (2:ℝ)*X = (2:ℕ)*X by norm_num, Real.exp_nat_mul,Real.exp_log hL]
  change L^2*Real.exp (-((2*δ/((3/2:ℝ)-δ))*(L+X))) = Real.exp (-g)
  rw [hid,show -(2*X+g) = -(2*X)+-g by ring,Real.exp_add,Real.exp_neg,htwo]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hLn),one_mul]

/-- The exceptional budget is uniform in g, including moving nonnegative margins. -/
theorem exceptional_fraction_ingham_curved :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      strictTail T (curvedInghamMarkCut T g) / (Ncount 0 T : ℝ) ≤
        C * Real.exp (-g) := by
  obtain ⟨C,hC,hbound⟩ := exceptional_fraction_ingham_sharp
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 0]
    with T hT hL hX g hg
  have hnonneg : 0 ≤ curvedInghamMarkCut T g := by
    unfold curvedInghamMarkCut
    positivity
  by_cases hcut : curvedInghamMarkCut T g ≤ 1/2
  · simpa only [ingham_fraction_kernel_curved hL hX hg hcut] using
      hT (curvedInghamMarkCut T g) ⟨hnonneg,hcut⟩
  · have hz : strictTail T (curvedInghamMarkCut T g) = 0 := by
      rw [strictTail_eq_realSum,realSum]
      apply Finset.sum_eq_zero
      intro ρ hρ
      have hρ' := displacement_lt_half hρ
      rw [if_neg (by linarith : ¬ curvedInghamMarkCut T g < |ρ.re-1/2|),mul_zero]
    rw [hz,zero_div]
    positivity

#print axioms exceptional_fraction_ingham_sharp
#print axioms exceptional_fraction_selberg_ingham
#print axioms exceptional_fraction_ingham_curved

end RiemannResearch.Analysis.ActualZeroOrdinate

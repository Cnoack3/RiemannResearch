import RiemannResearch.RH.ParetoGramWindow
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Recovering multiplicities and the Gram projection trace

Source: user-provided descending inversion. Widths at thresholds at least
two see only orders at least two. We also allow a final reading in (1,2)
or a supplied count with multiplicity. The endpoint readings are obtained
from ParetoGramDoubling.doubling_limit.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.RH.Pareto.GramTransport.Spectrum
open RiemannResearch.Analysis ActualZeroOrdinate

variable {A B c T : ℝ} {M k : ℕ}

def fullWidth (c : ℝ) (m : ℕ) : ℝ := 2 * radiusAt c m

/-- The half-width lost at each endpoint is added back. -/
def corrected (A B c : ℝ) : ℝ :=
  coefficient A B c + radiusAt c (orderAt A) + radiusAt c (orderAt B)

/-- Unweighted number of distinct sites of a given order in the closed interval. -/
def bin (A B : ℝ) (m : ℕ) : ℕ :=
  ((sites A B).filter fun a => orderAt a = m).card

def Bounded (A B : ℝ) (M : ℕ) : Prop := ∀ a ∈ sites A B, orderAt a ≤ M

theorem has_bound (A B : ℝ) : ∃ M, Bounded A B M :=
  ⟨(sites A B).sup orderAt, fun _ ha => Finset.le_sup (f := orderAt) ha⟩

theorem endpoint_order (a : ℝ) {m : ℕ} :
    Tendsto (ratio a) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)^m)) ↔ orderAt a = m := by
  have ht : Tendsto (ratio a) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)^orderAt a)) := doubling_limit a
  refine ⟨fun h => ?_, fun h => by rwa [← h]⟩
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (tendsto_nhds_unique ht h)

private theorem at_end {t : ℝ} (ht : t ∈ Icc A B) (hc : 1 < c) :
    (∑ a ∈ sites A B, if a = t then radiusAt c (orderAt a) else 0) =
      radiusAt c (orderAt t) := by
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    have h₀ : orderAt t = 0 := Nat.eq_zero_of_not_pos fun hp => h (mem_sites.mpr ⟨ht,hp⟩)
    rw [h₀,radiusAt_zero (by simpa using hc.le : (2:ℝ)^0 ≤ c)]

theorem corrected_eq (hab : A ≤ B) (hc : 1 < c) :
    corrected A B c = ∑ a ∈ sites A B, fullWidth c (orderAt a) := by
  rw [corrected, coefficient, ← at_end (show A ∈ Icc A B from ⟨le_rfl,hab⟩) hc,
    ← at_end (show B ∈ Icc A B from ⟨hab,le_rfl⟩) hc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold sides fullWidth
  split_ifs <;> ring

theorem histogram_sum (hM : Bounded A B M) (f : ℕ → ℝ) :
    (∑ a ∈ sites A B, f (orderAt a)) =
      ∑ m ∈ Finset.range (M+1), (bin A B m : ℝ) * f m := by
  classical
  calc
    _ = ∑ a ∈ sites A B, ∑ m ∈ Finset.range (M+1),
        if orderAt a = m then f m else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have hm : orderAt a ∈ Finset.range (M+1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hM a ha))
      rw [Finset.sum_ite_eq,if_pos hm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,bin]

theorem spectrum_eq (hab : A ≤ B) (hc : 1 < c) (hM : Bounded A B M) :
    corrected A B c = ∑ m ∈ Finset.range (M+1), (bin A B m : ℝ) * fullWidth c m := by
  rw [corrected_eq hab hc, histogram_sum hM (fullWidth c)]

/-- A zero reading at the dyadic threshold gives a certified stopping rule. -/
theorem stop_iff (hab : A ≤ B) (hM : 0 < M) :
    corrected A B ((2:ℝ)^M) = 0 ↔ Bounded A B M := by
  have hp : 1 < (2:ℝ)^M := one_lt_pow₀ (by norm_num) hM.ne'
  rw [corrected_eq hab hp]
  have hs : StrictMono (fun j : ℕ => (2:ℝ)^j) := pow_right_strictMono₀ (by norm_num)
  constructor
  · intro he a ha
    by_contra! h
    have hl : 0 < fullWidth ((2:ℝ)^M) (orderAt a) :=
      mul_pos (by norm_num) (radiusAt_pos hp (hs h))
    have hu : fullWidth ((2:ℝ)^M) (orderAt a) ≤
        ∑ b ∈ sites A B, fullWidth ((2:ℝ)^M) (orderAt b) :=
      Finset.single_le_sum (fun _ _ => mul_nonneg (by norm_num) (radiusAt_nonneg _ _)) ha
    exact hl.not_ge (hu.trans_eq he)
  · intro hb
    exact Finset.sum_eq_zero fun a ha => by
      rw [fullWidth, radiusAt_zero (hs.monotone (hb a ha)),mul_zero]

/-- One triangular pivot. The lower threshold may equal the preceding peak. -/
theorem recover_bin (hab : A ≤ B) (hM : Bounded A B M) (hk : 1 ≤ k) (hkM : k ≤ M)
    (hc : 1 < c) (hlo : (2:ℝ)^(k-1) ≤ c) (hhi : c < (2:ℝ)^k) :
    (bin A B k : ℝ) =
      (corrected A B c - ∑ m ∈ Finset.Ioc k M, (bin A B m : ℝ) * fullWidth c m) /
        fullWidth c k := by
  have hp : 0 < fullWidth c k := mul_pos (by norm_num) (radiusAt_pos hc hhi)
  let f := fun m => (bin A B m : ℝ) * fullWidth c m
  have hm : k ∈ Finset.range (M+1) := Finset.mem_range.mpr (by omega)
  have hsub : Finset.Ioc k M ⊆ (Finset.range (M+1)).erase k := by
    intro m h
    simp only [Finset.mem_Ioc] at h
    simp only [Finset.mem_erase,Finset.mem_range]
    omega
  have ht : ∑ m ∈ Finset.Ioc k M, f m = ∑ m ∈ (Finset.range (M+1)).erase k, f m := by
    apply Finset.sum_subset hsub
    intro m h h'
    simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_Ioc] at h h'
    have hmc := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show m ≤ k-1 by omega)).trans hlo
    simp [f, fullWidth, radiusAt_zero hmc]
  rw [eq_div_iff hp.ne',spectrum_eq hab hc hM,eq_sub_iff_add_eq]
  change f k + ∑ m ∈ Finset.Ioc k M, f m = ∑ m ∈ Finset.range (M+1), f m
  rw [ht, Finset.add_sum_erase _ _ hm]

/-- A concrete schedule. Only k=1 uses a sample below two. -/
def level (k : ℕ) : ℝ := ((2:ℝ)^(k-1) + (2:ℝ)^k) / 2

theorem level_spec (hk : 1 ≤ k) :
    1 < level k ∧ (2:ℝ)^(k-1) < level k ∧ level k < (2:ℝ)^k := by
  have h := pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)
    (show k-1 < k by omega)
  have h₁ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k-1)
  unfold level
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Back substitution with n remaining steps, with no access to the unknown bins. -/
def invert (D : ℝ → ℝ) (M : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, k => (D (level k) - ∑ m ∈ Finset.Ioc k M,
      invert D M n m * fullWidth (level k) m) / fullWidth (level k) k

/-- Use n=M to recover every occupied bin. For k≥2, every recursive call stays above two. -/
theorem invert_eq (hab : A ≤ B) (hM : Bounded A B M) (n : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ M) (hn : M < k + n) :
    invert (corrected A B) M n k = (bin A B k : ℝ) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    obtain ⟨hc,hl,hu⟩ := level_spec hk
    rw [invert, recover_bin hab hM hk hkm hc hl.le hu]
    have he : (∑ m ∈ Finset.Ioc k M, invert (corrected A B) M n m * fullWidth (level k) m) =
        ∑ m ∈ Finset.Ioc k M, (bin A B m : ℝ) * fullWidth (level k) m := by
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hlm,hmM⟩ := Finset.mem_Ioc.mp hm
      rw [ih (k := m) (by omega) hmM (by omega)]
    rw [he]

private theorem zero_not_site (T : ℝ) : (0:ℝ) ∉ sites 0 T := by
  intro h
  have hz := (mem_sites.mp h).2
  have hn : riemannZeta (point 0 0) ≠ 0 := by
    simpa [point] using RiemannResearch.RH.riemannZeta_ofReal_ne_zero (1/2)
      (by norm_num) (by norm_num)
  have h₀ := (analyticAt_riemannZeta (point_ne_one 0)).analyticOrderAt_eq_zero.mpr hn
  simp [orderAt, zeroMult,h₀] at hz

theorem sites_cutoff (rh : RiemannHypothesis) (T : ℝ) :
    (sites 0 T).image (fun a => point a 0) = cutoff T := by
  ext ρ
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨hp,hT⟩,hm⟩ := mem_sites.mp ha
    have hpos := hp.lt_of_ne (fun e => zero_not_site T (e.symm ▸ ha))
    have hz : riemannZeta (point a 0) = 0 := by
      by_contra hn
      have h := (analyticAt_riemannZeta (point_ne_one a)).analyticOrderAt_eq_zero.mpr hn
      simp [orderAt,zeroMult,h] at hm
    exact mem_cutoff.mpr ⟨⟨hz,by norm_num,by norm_num⟩, by simpa using hpos, by simpa using hT⟩
  · intro h
    obtain ⟨hz,hp,hT⟩ := mem_cutoff.mp h
    have he : point ρ.im 0 = ρ := by
      apply Complex.ext <;> simp [RH_implies_on_line rh hz]
    refine Finset.mem_image.mpr ⟨ρ.im,mem_sites.mpr ⟨⟨hp.le,hT⟩,?_⟩,he⟩
    rw [orderAt,he]
    exact multiplicity_pos h

theorem cutoff_histogram (rh : RiemannHypothesis) (hM : Bounded 0 T M) (f : ℕ → ℝ) :
    (∑ ρ ∈ cutoff T, f (zeroMult ρ)) =
      ∑ m ∈ Finset.range (M+1), (bin 0 T m : ℝ) * f m := by
  have hi : Set.InjOn (fun a => point a 0) ↑(sites 0 T) := by
    intro a _ b _ e
    simpa using congrArg Complex.im e
  rw [← sites_cutoff rh, Finset.sum_image hi]
  exact histogram_sum hM f

/-- Under RH this trace is the nullity by orthogonal_projection and project_fixed. -/
theorem gram_histogram (rh : RiemannHypothesis) (hM : Bounded 0 T M) :
    ∑ i : Copies T, diag i =
      ∑ m ∈ Finset.range (M+1), (bin 0 T m : ℝ) * ((m:ℝ)-1) := by
  rw [← cutoff_histogram rh hM (fun m => (m:ℝ)-1),trace_eq,count_eq_sum]
  simp [Roots,Finset.sum_sub_distrib]

/-- No sub-two threshold is needed to compute the nullity. -/
theorem gram_from_readings (rh : RiemannHypothesis) (hT : 0 ≤ T) (hM : Bounded 0 T M) :
    ∑ i : Copies T, diag i = ∑ m ∈ Finset.Ioc 1 M,
      invert (corrected 0 T) M M m * ((m:ℝ)-1) := by
  rw [gram_histogram rh hM]
  have hsub : Finset.Ioc 1 M ⊆ Finset.range (M+1) := by
    intro m hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hm).2)
  have hz : bin 0 T 0 = 0 := by
    rw [bin, Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun _ ha => (mem_sites.mp ha).2.ne'
  symm
  calc
    _ = ∑ m ∈ Finset.Ioc 1 M, (bin 0 T m : ℝ) * ((m:ℝ)-1) := by
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hm
      rw [invert_eq (k := m) hT hM M (by omega) hu (by omega)]
    _ = _ := by
      apply Finset.sum_subset hsub
      intro m hm hn
      simp only [Finset.mem_range,Finset.mem_Ioc] at hm hn
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp [hz]

/-- When N is supplied, the unobserved simple bin is determined by subtraction. -/
theorem simple_from_total (rh : RiemannHypothesis) (hM : Bounded 0 T M) (h1 : 1 ≤ M) :
    (bin 0 T 1 : ℝ) = (Ncount 0 T : ℝ) -
      ∑ m ∈ Finset.Ioc 1 M, (bin 0 T m : ℝ) * (m:ℝ) := by
  rw [count_eq_sum, Nat.cast_sum,cutoff_histogram rh hM (fun m => (m:ℝ))]
  let f := fun m => (bin 0 T m : ℝ) * (m:ℝ)
  have hm : 1 ∈ Finset.range (M+1) := Finset.mem_range.mpr (by omega)
  have hsub : Finset.Ioc 1 M ⊆ (Finset.range (M+1)).erase 1 := by
    intro m h
    simp only [Finset.mem_Ioc] at h
    simp only [Finset.mem_erase,Finset.mem_range]
    omega
  have ht : ∑ m ∈ Finset.Ioc 1 M, f m = ∑ m ∈ (Finset.range (M+1)).erase 1, f m := by
    apply Finset.sum_subset hsub
    intro m h h'
    simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_Ioc] at h h'
    rw [show m = 0 by omega]
    simp [f]
  rw [eq_sub_iff_add_eq]
  have he : (bin 0 T 1 : ℝ) = f 1 := by simp [f]
  rw [he]
  change f 1 + ∑ m ∈ Finset.Ioc 1 M, f m = ∑ m ∈ Finset.range (M+1), f m
  rw [ht, Finset.add_sum_erase _ _ hm]

end RiemannResearch.RH.Pareto.GramTransport.Spectrum

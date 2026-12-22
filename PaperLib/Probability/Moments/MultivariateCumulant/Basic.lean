module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Cumulant Calculus, Moment–Cumulant Bridge, and Gaussian Vanishing

Extends combinatorial joint and diagonal cumulants (`ProbabilityTheory.jointCumulant`,
`ProbabilityTheory.diagCumulant`) and analytic classical cumulants (`ProbabilityTheory.cumulant`)
with almost-everywhere congruence and measure-pushforward invariance, full multilinearity under
finite `L^p` moments, translation semi-invariance in orders `≥ 2`, the recursive
combinatorial–analytic bridge identifying `diagCumulant r X μ = cumulant X r μ` for `1 ≤ r` when
`0` lies in the interior of `integrableExpSet X μ`, the discrete polarization formula expressing
`r! * jointCumulant` via subset-sum diagonal cumulants, vanishing of all cumulants of order `r ≥ 3`
for `HasGaussianLaw` variables, finite jointly Gaussian families, and `IsGaussianProcess`
stochastic processes, and concrete `[Nontrivial]` Gaussian vs. Rademacher separation witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.jointMomentSetFun_congr_ae`,
  `PaperLib.ProbabilityTheory.jointCumulant_congr_ae`,
  `PaperLib.ProbabilityTheory.diagCumulant_congr_ae`,
  `PaperLib.ProbabilityTheory.jointCumulant_map_embedding`,
  `PaperLib.ProbabilityTheory.jointCumulant_univ_comp_equiv`,
  `PaperLib.ProbabilityTheory.jointCumulant_map`,
  `PaperLib.ProbabilityTheory.diagCumulant_map`,
  `PaperLib.ProbabilityTheory.diagCumulant_id_map`,
  `PaperLib.ProbabilityTheory.diagCumulant_congr_identDistrib`,
  `PaperLib.ProbabilityTheory.jointCumulant_congr_identDistrib`.
* `PaperLib.ProbabilityTheory.jointCumulant_const_mul_left`,
  `PaperLib.ProbabilityTheory.jointCumulant_update_smul`,
  `PaperLib.ProbabilityTheory.jointCumulant_update_zero`,
  `PaperLib.ProbabilityTheory.jointCumulant_update_add_of_integrable`,
  `PaperLib.ProbabilityTheory.jointCumulant_update_add`,
  `PaperLib.ProbabilityTheory.jointCumulant_update_sum`,
  `PaperLib.ProbabilityTheory.jointCumulant_univ_sum`,
  `PaperLib.ProbabilityTheory.diagCumulant_sum`.
* `PaperLib.ProbabilityTheory.jointCumulant_eq_zero_of_const`,
  `PaperLib.ProbabilityTheory.jointCumulant_eq_zero_of_ae_const`,
  `PaperLib.ProbabilityTheory.diagCumulant_const_of_two_le`,
  `PaperLib.ProbabilityTheory.diagCumulant_const_mul`,
  `PaperLib.ProbabilityTheory.diagCumulant_neg`,
  `PaperLib.ProbabilityTheory.diagCumulant_add_const_one`,
  `PaperLib.ProbabilityTheory.diagCumulant_add_const_of_two_le`,
  `PaperLib.ProbabilityTheory.diagCumulant_sub_const_of_two_le`.
* `PaperLib.ProbabilityTheory.integral_pow_succ_eq_sum_diagCumulant`,
  `PaperLib.ProbabilityTheory.diagCumulant_eq_cumulant`.
* `PaperLib.ProbabilityTheory.HasGaussianLaw.zero_mem_interior_integrableExpSet`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.diagCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.factorial_mul_jointCumulant_eq_sum_diagCumulant`,
  `PaperLib.ProbabilityTheory.IsGaussianProcess.jointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.IsGaussianProcess.jointCumulant_finset_eq_zero`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.isGaussianProcess`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.jointCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.jointCumulant_finset_eq_zero`.
* `PaperLib.ProbabilityTheory.not_hasGaussianLaw_rademacherMeasure`.

## References

* G. Peccati and M. S. Taqqu, *Wiener Chaos: Moments, Cumulants and Diagrams*, Springer, 2011,
  DOI `10.1007/978-88-470-1679-8`.
* T. P. Speed, *Cumulants and Partition Lattices*, Austral. J. Statist. **25** (1983),
  DOI `10.1111/j.1467-842x.1983.tb00391.x`.
* V. P. Leonov and A. N. Shiryaev, *On a Method of Calculation of Semi-Invariants*,
  Theory Probab. Appl. **4** (1959), DOI `10.1137/1104031`.
* G.-C. Rota, *On the Foundations of Combinatorial Theory I. Theory of Möbius Functions*,
  Z. Wahrsch. Verw. Gebiete **2** (1964), DOI `10.1007/bf00531932`.
* Tadashi Matsumoto, T. J. Sullivan, *Images of Gaussian and other stochastic processes under
  closed, densely-defined, unbounded linear operators*, arXiv:2305.03594 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Congruence, Functoriality, and Pushforward API -/

section CongruenceAndMap

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Almost-everywhere equal families have the same `jointMomentSetFun` on any finite index set. -/
theorem jointMomentSetFun_congr_ae {f g : ι → Ω → ℝ} {μ : Measure Ω} {I : Finset ι}
    (h : ∀ i ∈ I, f i =ᵐ[μ] g i) :
    jointMomentSetFun f μ I = jointMomentSetFun g μ I := by
  rw [jointMomentSetFun_def, jointMomentSetFun_def]
  refine integral_congr_ae ?_
  filter_upwards [(Filter.eventually_all_finset I).2 h] with ω hω
  exact Finset.prod_congr rfl hω

/-- Almost-everywhere congruence of `jointCumulant` on `S`. -/
theorem jointCumulant_congr_ae [DecidableEq ι] {S : Finset ι} {f g : ι → Ω → ℝ}
    {μ : Measure Ω} (h : ∀ i ∈ S, f i =ᵐ[μ] g i) :
    jointCumulant S f μ = jointCumulant S g μ := by
  rw [jointCumulant_def, jointCumulant_def]
  exact setCumulant_congr fun I hI _ ↦
    jointMomentSetFun_congr_ae fun i hi ↦ h i (hI hi)

/-- Almost-everywhere congruence of `diagCumulant`. -/
theorem diagCumulant_congr_ae {r : ℕ} {f g : Ω → ℝ} {μ : Measure Ω} (h : f =ᵐ[μ] g) :
    diagCumulant r f μ = diagCumulant r g μ := by
  rw [diagCumulant_def, diagCumulant_def]
  exact jointCumulant_congr_ae fun _ _ ↦ h

/-- Functoriality of `jointCumulant` under an injective index embedding `e : ι' ↪ ι`. -/
theorem jointCumulant_map_embedding {ι' : Type*} [DecidableEq ι'] [DecidableEq ι]
    (e : ι' ↪ ι) (S : Finset ι') (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant (S.map e) f μ = jointCumulant S (fun i' ↦ f (e i')) μ := by
  rw [jointCumulant_def, jointCumulant_def, setCumulant_map]
  refine setCumulant_congr fun I _ _ ↦ ?_
  simp only [jointMomentSetFun_def, Finset.prod_map]

/-- Reindexing invariance of `jointCumulant Finset.univ` under an index equivalence `e : ι' ≃ ι`. -/
theorem jointCumulant_univ_comp_equiv {ι' : Type*} [Fintype ι'] [Fintype ι]
    [DecidableEq ι'] [DecidableEq ι] (e : ι' ≃ ι) (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant Finset.univ (fun i' ↦ f (e i')) μ = jointCumulant Finset.univ f μ := by
  have h := jointCumulant_map_embedding e.toEmbedding Finset.univ f μ
  rw [Finset.univ_map_equiv_to_embedding] at h
  exact h.symm

/-- Pushforward invariance of `jointCumulant` under `Measure.map`. -/
theorem jointCumulant_map {Ω' : Type*} [MeasurableSpace Ω'] [DecidableEq ι]
    {g : Ω → Ω'} {μ : Measure Ω} (hg : AEMeasurable g μ) {S : Finset ι} {f : ι → Ω' → ℝ}
    (hf : ∀ i ∈ S, AEStronglyMeasurable (f i) (μ.map g)) :
    jointCumulant S f (μ.map g) = jointCumulant S (fun i ω ↦ f i (g ω)) μ := by
  rw [jointCumulant_def, jointCumulant_def]
  refine setCumulant_congr fun I hI _ ↦ ?_
  rw [jointMomentSetFun_def, jointMomentSetFun_def, integral_map hg]
  exact Finset.aestronglyMeasurable_fun_prod I fun i hi ↦ hf i (hI hi)

/-- Pushforward invariance of `diagCumulant` under `Measure.map`. -/
theorem diagCumulant_map {Ω' : Type*} [MeasurableSpace Ω']
    {g : Ω → Ω'} {μ : Measure Ω} (hg : AEMeasurable g μ) {f : Ω' → ℝ}
    (hf : AEStronglyMeasurable f (μ.map g)) (r : ℕ) :
    diagCumulant r f (μ.map g) = diagCumulant r (fun ω ↦ f (g ω)) μ := by
  rw [diagCumulant_def, diagCumulant_def]
  exact jointCumulant_map hg (fun _ _ ↦ hf)

/-- The diagonal cumulants of an a.e.-measurable random variable `X` coincide with those of `id`
under `μ.map X`. -/
theorem diagCumulant_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ) (r : ℕ) :
    diagCumulant r id (μ.map X) = diagCumulant r X μ :=
  diagCumulant_map hX measurable_id.aestronglyMeasurable r

/-- Identically distributed real random variables have equal diagonal cumulants of all orders. -/
theorem diagCumulant_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) (r : ℕ) :
    diagCumulant r X μ = diagCumulant r Y ν := by
  rw [← diagCumulant_id_map hXY.aemeasurable_fst, ← diagCumulant_id_map hXY.aemeasurable_snd,
    hXY.map_eq]

/-- Identically distributed real random families have equal joint cumulants on every finite
index set. -/
theorem jointCumulant_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] [DecidableEq ι]
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') μ ν) (S : Finset ι) :
    jointCumulant S X μ = jointCumulant S Y ν := by
  have h1 := jointCumulant_map hXY.aemeasurable_fst (S := S) (f := fun i (x : ι → ℝ) ↦ x i)
    fun i _ ↦ (measurable_pi_apply i).aestronglyMeasurable
  have h2 := jointCumulant_map hXY.aemeasurable_snd (S := S) (f := fun i (x : ι → ℝ) ↦ x i)
    fun i _ ↦ (measurable_pi_apply i).aestronglyMeasurable
  rw [← h1, ← h2, hXY.map_eq]

end CongruenceAndMap

/-! ### 2. Full Multilinearity of `jointCumulant` and `diagCumulant_sum` -/

section Multilinearity

variable {ι Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_finset_prod_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {I S : Finset ι} (hIS : I ⊆ S) {f : ι → Ω → ℝ} (hf : ∀ i ∈ I, MemLp (f i) S.card μ) :
    Integrable (fun ω ↦ ∏ i ∈ I, f i ω) μ := by
  by_cases hI : I = ∅
  · subst hI
    simp
  · have hpos : 0 < I.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hI)
    have hmem : ∀ i ∈ I, MemLp (f i) (I.card : ℝ≥0∞) μ := fun i hi ↦
      (hf i hi).mono_exponent (Nat.cast_le.mpr (Finset.card_le_card hIS))
    have hprod := MemLp.fun_prod hmem
    have hsum : (∑ _i ∈ I, ((I.card : ℝ≥0∞))⁻¹)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top I.card),
        inv_one]
    rwa [hsum, memLp_one_iff_integrable] at hprod

/-- Scaling every coordinate of a finite family pulls the product of scalars out of
`jointCumulant`. -/
theorem jointCumulant_const_mul_left [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant S (fun i ω ↦ c i * f i ω) μ =
      (∏ i ∈ S, c i) * jointCumulant S f μ := by
  rw [jointCumulant_eq_sum_finpartition, jointCumulant_eq_sum_finpartition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hbi : ∏ B ∈ P.parts, ∏ i ∈ B, c i = ∏ i ∈ S, c i := by
    have h := Finset.prod_biUnion (s := P.parts) (t := id) (f := c)
      (fun B₁ hB₁ B₂ hB₂ hne ↦ P.disjoint hB₁ hB₂ hne)
    rw [P.biUnion_parts] at h
    exact h.symm
  have hprod : (∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, (c i * f i ω) ∂μ) =
      (∏ i ∈ S, c i) * ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, f i ω ∂μ := by
    calc (∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, (c i * f i ω) ∂μ)
        = ∏ B ∈ P.parts, (∏ i ∈ B, c i) * ∫ ω, ∏ i ∈ B, f i ω ∂μ := by
            refine Finset.prod_congr rfl fun B _ ↦ ?_
            simp_rw [Finset.prod_mul_distrib, integral_const_mul]
      _ = (∏ B ∈ P.parts, ∏ i ∈ B, c i) * ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, f i ω ∂μ :=
            Finset.prod_mul_distrib
      _ = (∏ i ∈ S, c i) * ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, f i ω ∂μ := by rw [hbi]
  rw [hprod]
  ring

/-- Homogeneity of `jointCumulant` in any single coordinate `i₀ ∈ S`. -/
theorem jointCumulant_update_smul [DecidableEq ι] {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S)
    (f : ι → Ω → ℝ) (c : ℝ) (g : Ω → ℝ) (μ : Measure Ω) :
    jointCumulant S (Function.update f i₀ (fun ω ↦ c * g ω)) μ =
      c * jointCumulant S (Function.update f i₀ g) μ := by
  rw [jointCumulant_eq_sum_finpartition, jointCumulant_eq_sum_finpartition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hmem : P.part i₀ ∈ P.parts := P.part_mem.mpr hi₀
  have hi₀_mem : i₀ ∈ P.part i₀ := P.mem_part hi₀
  have hprod : (∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, Function.update f i₀ (fun ω ↦ c * g ω) i ω ∂μ) =
      c * ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, Function.update f i₀ g i ω ∂μ := by
    rw [← Finset.mul_prod_erase P.parts _ hmem, ← Finset.mul_prod_erase P.parts _ hmem]
    have hother : ∏ I ∈ P.parts.erase (P.part i₀),
          ∫ ω, ∏ i ∈ I, Function.update f i₀ (fun ω ↦ c * g ω) i ω ∂μ =
        ∏ I ∈ P.parts.erase (P.part i₀),
          ∫ ω, ∏ i ∈ I, Function.update f i₀ g i ω ∂μ := by
      refine Finset.prod_congr rfl fun I hI ↦ integral_congr_ae (ae_of_all _ fun ω ↦
        Finset.prod_congr rfl fun i hi ↦ ?_)
      have hne : i ≠ i₀ := fun heq ↦ (Finset.mem_erase.mp hI).1
        (P.part_eq_of_mem (Finset.mem_erase.mp hI).2 (heq ▸ hi)).symm
      simp [Function.update_of_ne hne]
    have hpart : (∫ ω, ∏ i ∈ P.part i₀, Function.update f i₀ (fun ω ↦ c * g ω) i ω ∂μ) =
        c * ∫ ω, ∏ i ∈ P.part i₀, Function.update f i₀ g i ω ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Finset.mul_prod_erase (P.part i₀) _ hi₀_mem,
        ← Finset.mul_prod_erase (P.part i₀) _ hi₀_mem, Function.update_self, Function.update_self]
      have hrest : ∏ i ∈ (P.part i₀).erase i₀, Function.update f i₀ (fun ω ↦ c * g ω) i ω =
          ∏ i ∈ (P.part i₀).erase i₀, Function.update f i₀ g i ω :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest, mul_assoc]
    rw [hother, hpart, mul_assoc]
  rw [hprod]
  ring

/-- Setting any coordinate `i₀ ∈ S` to zero annihilates `jointCumulant`. -/
@[simp]
theorem jointCumulant_update_zero [DecidableEq ι] {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S)
    (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant S (Function.update f i₀ 0) μ = 0 := by
  have h := jointCumulant_update_smul hi₀ f 0 0 μ
  have h0 : (fun ω : Ω ↦ (0 : ℝ) * (0 : Ω → ℝ) ω) = (0 : Ω → ℝ) := by ext; simp
  rwa [h0, zero_mul] at h

/-- Coordinatewise additivity of `jointCumulant` under exact subset-product integrability on
blocks containing `i₀`. -/
theorem jointCumulant_update_add_of_integrable [DecidableEq ι] {S : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ S) (f : ι → Ω → ℝ) (g₁ g₂ : Ω → ℝ) (μ : Measure Ω)
    (hg₁ : ∀ I ⊆ S, i₀ ∈ I → Integrable (fun ω ↦ ∏ i ∈ I, Function.update f i₀ g₁ i ω) μ)
    (hg₂ : ∀ I ⊆ S, i₀ ∈ I → Integrable (fun ω ↦ ∏ i ∈ I, Function.update f i₀ g₂ i ω) μ) :
    jointCumulant S (Function.update f i₀ (fun ω ↦ g₁ ω + g₂ ω)) μ =
      jointCumulant S (Function.update f i₀ g₁) μ +
        jointCumulant S (Function.update f i₀ g₂) μ := by
  rw [jointCumulant_eq_sum_finpartition, jointCumulant_eq_sum_finpartition,
    jointCumulant_eq_sum_finpartition, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hmem : P.part i₀ ∈ P.parts := P.part_mem.mpr hi₀
  have hi₀_mem : i₀ ∈ P.part i₀ := P.mem_part hi₀
  have hsub : P.part i₀ ⊆ S := P.le hmem
  have hother (h : Ω → ℝ) :
      ∏ I ∈ P.parts.erase (P.part i₀), ∫ ω, ∏ i ∈ I, Function.update f i₀ h i ω ∂μ =
        ∏ I ∈ P.parts.erase (P.part i₀), ∫ ω, ∏ i ∈ I, f i ω ∂μ := by
    refine Finset.prod_congr rfl fun I hI ↦ integral_congr_ae (ae_of_all _ fun ω ↦
      Finset.prod_congr rfl fun i hi ↦ ?_)
    have hne : i ≠ i₀ := fun heq ↦ (Finset.mem_erase.mp hI).1
      (P.part_eq_of_mem (Finset.mem_erase.mp hI).2 (heq ▸ hi)).symm
    simp [Function.update_of_ne hne]
  have hpt : (fun ω ↦ ∏ i ∈ P.part i₀, Function.update f i₀ (fun ω ↦ g₁ ω + g₂ ω) i ω) =
      fun ω ↦ (∏ i ∈ P.part i₀, Function.update f i₀ g₁ i ω) +
        (∏ i ∈ P.part i₀, Function.update f i₀ g₂ i ω) := by
    ext ω
    rw [← Finset.mul_prod_erase (P.part i₀) _ hi₀_mem,
      ← Finset.mul_prod_erase (P.part i₀) _ hi₀_mem,
      ← Finset.mul_prod_erase (P.part i₀) _ hi₀_mem,
      Function.update_self, Function.update_self, Function.update_self]
    have hrest (h : Ω → ℝ) :
        ∏ i ∈ (P.part i₀).erase i₀, Function.update f i₀ h i ω =
          ∏ i ∈ (P.part i₀).erase i₀, f i ω :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest, hrest, hrest, add_mul]
  have hint : (∫ ω, ∏ i ∈ P.part i₀, Function.update f i₀ (fun ω ↦ g₁ ω + g₂ ω) i ω ∂μ) =
      (∫ ω, ∏ i ∈ P.part i₀, Function.update f i₀ g₁ i ω ∂μ) +
        (∫ ω, ∏ i ∈ P.part i₀, Function.update f i₀ g₂ i ω ∂μ) := by
    rw [hpt]
    exact integral_add (hg₁ (P.part i₀) hsub hi₀_mem) (hg₂ (P.part i₀) hsub hi₀_mem)
  rw [← Finset.mul_prod_erase P.parts _ hmem, ← Finset.mul_prod_erase P.parts _ hmem,
    ← Finset.mul_prod_erase P.parts _ hmem, hother, hother, hother, hint]
  ring

/-- Coordinatewise additivity of `jointCumulant` under finite `L^{|S|}` moments on a finite measure
space. -/
theorem jointCumulant_update_add [DecidableEq ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) (f : ι → Ω → ℝ) (g₁ g₂ : Ω → ℝ)
    (hg₁ : MemLp g₁ S.card μ) (hg₂ : MemLp g₂ S.card μ)
    (hf : ∀ i ∈ S.erase i₀, MemLp (f i) S.card μ) :
    jointCumulant S (Function.update f i₀ (fun ω ↦ g₁ ω + g₂ ω)) μ =
      jointCumulant S (Function.update f i₀ g₁) μ +
        jointCumulant S (Function.update f i₀ g₂) μ := by
  have hint (g : Ω → ℝ) (hg : MemLp g S.card μ) :
      ∀ I ⊆ S, i₀ ∈ I → Integrable (fun ω ↦ ∏ i ∈ I, Function.update f i₀ g i ω) μ := by
    intro I hIS _
    refine integrable_finset_prod_of_memLp hIS fun i hi ↦ ?_
    by_cases heq : i = i₀
    · subst heq; simpa using hg
    · simpa [Function.update_of_ne heq] using hf i (Finset.mem_erase.mpr ⟨heq, hIS hi⟩)
  exact jointCumulant_update_add_of_integrable hi₀ f g₁ g₂ μ (hint g₁ hg₁) (hint g₂ hg₂)

/-- Coordinatewise linearity of `jointCumulant` over finite sums. -/
theorem jointCumulant_update_sum [DecidableEq ι] {κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) (f : ι → Ω → ℝ) (I : Finset κ) (g : κ → Ω → ℝ)
    (hg : ∀ j ∈ I, MemLp (g j) S.card μ) (hf : ∀ i ∈ S.erase i₀, MemLp (f i) S.card μ) :
    jointCumulant S (Function.update f i₀ (fun ω ↦ ∑ j ∈ I, g j ω)) μ =
      ∑ j ∈ I, jointCumulant S (Function.update f i₀ (g j)) μ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      have h0 : (fun ω : Ω ↦ ∑ j ∈ (∅ : Finset κ), g j ω) = (0 : Ω → ℝ) := by ext; simp
      rw [h0, jointCumulant_update_zero hi₀, Finset.sum_empty]
  | insert j J hj ih =>
      have hj_mem : MemLp (g j) S.card μ := hg j (Finset.mem_insert_self j J)
      have hJ_mem : ∀ x ∈ J, MemLp (g x) S.card μ := fun x hx ↦
        hg x (Finset.mem_insert_of_mem hx)
      have hsum_mem : MemLp (fun ω ↦ ∑ x ∈ J, g x ω) S.card μ :=
        memLp_finsetSum J hJ_mem
      have hfun : (fun ω ↦ ∑ x ∈ insert j J, g x ω) =
          fun ω ↦ g j ω + ∑ x ∈ J, g x ω := by
        ext ω; rw [Finset.sum_insert hj]
      rw [hfun, jointCumulant_update_add hi₀ f (g j) _ hj_mem hsum_mem hf,
        ih hJ_mem, Finset.sum_insert hj]

/-- Full multilinearity of `jointCumulant Finset.univ` over finite sums in every coordinate. -/
theorem jointCumulant_univ_sum {κ : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] (I : ι → Finset κ) (g : ι → κ → Ω → ℝ)
    (hg : ∀ i, ∀ j ∈ I i, MemLp (g i j) (Fintype.card ι) μ) :
    jointCumulant Finset.univ (fun i ω ↦ ∑ j ∈ I i, g i j ω) μ =
      ∑ idx ∈ Fintype.piFinset I, jointCumulant Finset.univ (fun i ↦ g i (idx i)) μ := by
  classical
  by_cases hemp : ∃ i₀, I i₀ = ∅
  · obtain ⟨i₀, hi₀⟩ := hemp
    have hzero : (fun i ω ↦ ∑ j ∈ I i, g i j ω) =
        Function.update (fun i ω ↦ ∑ j ∈ I i, g i j ω) i₀ 0 := by
      ext i ω
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [Function.update_of_ne hi]
    have hpi : Fintype.piFinset I = ∅ := Finset.eq_empty_of_forall_notMem fun idx hidx ↦ by
      have := (Fintype.mem_piFinset.mp hidx) i₀
      simp [hi₀] at this
    rw [hzero, jointCumulant_update_zero (Finset.mem_univ i₀), hpi, Finset.sum_empty]
  · push Not at hemp
    let d : ι → κ := fun i ↦ (hemp i).choose
    have hgen : ∀ (T : Finset ι) (h : ι → Ω → ℝ),
        (∀ i ∉ T, MemLp (h i) (Fintype.card ι) μ) →
        jointCumulant Finset.univ
            (fun i ↦ if i ∈ T then (fun ω ↦ ∑ j ∈ I i, g i j ω) else h i) μ =
          ∑ idx ∈ Fintype.piFinset (fun i ↦ if i ∈ T then I i else {d i}),
            jointCumulant Finset.univ (fun i ↦ if i ∈ T then g i (idx i) else h i) μ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          intro h _
          have hset : Fintype.piFinset (fun i ↦ if i ∈ (∅ : Finset ι) then I i else {d i}) =
              {d} := by ext idx; simp [funext_iff]
          rw [hset]; simp
      | insert a T ha ih =>
          intro h hh
          have hupd : (fun i ↦ if i ∈ insert a T then (fun ω ↦ ∑ j ∈ I i, g i j ω) else h i) =
              Function.update (fun i ↦ if i ∈ T then (fun ω ↦ ∑ j ∈ I i, g i j ω) else h i) a
                (fun ω ↦ ∑ j ∈ I a, g a j ω) := by
            ext i ω
            by_cases hi : i = a
            · subst hi; simp
            · rw [Function.update_of_ne hi]; simp [Finset.mem_insert, hi]
          have hmem_other : ∀ i ∈ (Finset.univ : Finset ι).erase a,
              MemLp (if i ∈ T then (fun ω ↦ ∑ j ∈ I i, g i j ω) else h i)
                (Fintype.card ι) μ := by
            intro i hi
            have hia : i ≠ a := (Finset.mem_erase.mp hi).1
            by_cases hiT : i ∈ T
            · simp only [hiT, ↓reduceIte]
              exact memLp_finsetSum (I i) fun j hj ↦ hg i j hj
            · simp only [hiT, ↓reduceIte]
              exact hh i (by simp [Finset.mem_insert, hia, hiT])
          rw [hupd, jointCumulant_update_sum (Finset.mem_univ a) _ (I a) (g a)
            (fun j hj ↦ by simpa using hg a j hj) hmem_other]
          have hstep : ∀ j ∈ I a,
              jointCumulant Finset.univ
                  (Function.update
                    (fun i ↦ if i ∈ T then (fun ω ↦ ∑ x ∈ I i, g i x ω) else h i) a (g a j))
                  μ =
                ∑ idx ∈ Fintype.piFinset (fun i ↦ if i ∈ T then I i else {d i}),
                  jointCumulant Finset.univ
                    (fun i ↦ if i ∈ insert a T then g i (Function.update idx a j i) else h i)
                    μ := by
            intro j hj
            have hupd2 : Function.update
                  (fun i ↦ if i ∈ T then (fun ω ↦ ∑ x ∈ I i, g i x ω) else h i) a (g a j) =
                (fun i ↦ if i ∈ T then (fun ω ↦ ∑ x ∈ I i, g i x ω)
                  else Function.update h a (g a j) i) := by
              ext i ω
              by_cases hi : i = a
              · subst hi; simp [ha]
              · simp [Function.update_of_ne hi]
            rw [hupd2, ih (Function.update h a (g a j)) (fun i hiT ↦ by
              by_cases hi : i = a
              · subst hi
                simpa using hg i j hj
              · rw [Function.update_of_ne hi]
                exact hh i (by simp [Finset.mem_insert, hi, hiT]))]
            refine Finset.sum_congr rfl fun idx _ ↦ congrArg (jointCumulant Finset.univ · μ) ?_
            ext i ω
            by_cases hi : i = a
            · subst hi; simp [ha]
            · rw [Function.update_of_ne hi]
              simp [Finset.mem_insert, hi]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_sigma (I a)
            (fun _ ↦ Fintype.piFinset (fun i ↦ if i ∈ T then I i else {d i}))
            (fun p ↦ jointCumulant Finset.univ
              (fun i ↦ if i ∈ insert a T then g i (Function.update p.2 a p.1 i) else h i) μ)]
          refine Finset.sum_bij'
            (fun p _ i ↦ Function.update p.2 a p.1 i)
            (fun idx _ ↦ ⟨idx a, Function.update idx a (d a)⟩)
            ?_ ?_ ?_ ?_ ?_
          · rintro ⟨j, idx⟩ hp
            simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
            intro i; by_cases hi : i = a
            · subst hi; simp [hp.1]
            · simp [Finset.mem_insert, hi, hp.2 i]
          · intro idx hidx
            simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hidx ⊢
            refine ⟨by simpa using hidx a, fun i ↦ ?_⟩
            by_cases hi : i = a
            · subst hi; simp [ha]
            · simpa [Finset.mem_insert, hi] using hidx i
          · rintro ⟨j, idx⟩ hp
            simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp
            refine Sigma.ext (by simp) (heq_of_eq (funext fun i ↦ ?_))
            by_cases hi : i = a
            · subst hi; have := hp.2 i; simp [ha] at this; simp [this]
            · simp [hi]
          · intro idx _; ext i; by_cases hi : i = a <;> simp [hi]
          · rintro ⟨_, _⟩ _; rfl
    simpa using hgen Finset.univ (fun _ _ ↦ 0) (by simp)

/-- Expansion of the diagonal cumulant of a finite linear combination into joint cumulants. -/
theorem diagCumulant_sum {κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ] (r : ℕ) (I : Finset κ)
    (c : κ → ℝ) (X : κ → Ω → ℝ) (hX : ∀ i ∈ I, MemLp (X i) r μ) :
    diagCumulant r (fun ω ↦ ∑ i ∈ I, c i * X i ω) μ =
      ∑ idx : Fin r → I, (∏ k, c (idx k)) * jointCumulant Finset.univ (fun k ↦ X (idx k)) μ := by
  rw [diagCumulant_def]
  have hsum := jointCumulant_univ_sum (ι := Fin r) (μ := μ) (fun _ ↦ I)
    (fun _ j ω ↦ c j * X j ω) (fun _ j hj ↦ by simpa using (hX j hj).const_mul (c j))
  rw [hsum]
  refine Finset.sum_bij' (fun idx hidx k ↦ ⟨idx k, (Fintype.mem_piFinset.mp hidx) k⟩)
    (fun (idx : Fin r → I) _ k ↦ (idx k).val) (fun _ _ ↦ Finset.mem_univ _)
    (fun idx _ ↦ Fintype.mem_piFinset.mpr fun k ↦ (idx k).property)
    (fun _ _ ↦ by ext k; rfl) (fun _ _ ↦ by ext k; rfl)
    fun idx _ ↦ jointCumulant_const_mul_left Finset.univ (fun k ↦ c (idx k))
      (fun k ↦ X (idx k)) μ

end Multilinearity

/-! ### 3. Shift Semi-Invariance -/

section ShiftSemiInvariance

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- If `2 ≤ S.card` and at least one variable in `S` is constant everywhere, then
`jointCumulant S f μ = 0` on any probability space. -/
theorem jointCumulant_eq_zero_of_const [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ι} (hS : 2 ≤ S.card) {f : ι → Ω → ℝ} {c : ℝ}
    (hconst : ∃ i₀ ∈ S, ∀ ω, f i₀ ω = c) :
    jointCumulant S f μ = 0 := by
  obtain ⟨i₀, hi₀, hfc⟩ := hconst
  have hdisj : Disjoint {i₀} (S.erase i₀) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ S)
  have hM : ({i₀} : Finset ι).Nonempty := Finset.singleton_nonempty i₀
  have hN : (S.erase i₀).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
  have hU : {i₀} ∪ S.erase i₀ = S := by rw [Finset.singleton_union, Finset.insert_erase hi₀]
  rw [jointCumulant_def]
  refine setCumulant_eq_zero_of_mul_disjoint hdisj hM hN hU fun I hI J hJ ↦ ?_
  rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
  · simp [jointMomentSetFun_empty]
  · have hi₀J : i₀ ∉ J := fun h ↦ Finset.notMem_erase i₀ S (hJ h)
    simp only [Finset.singleton_union, jointMomentSetFun_def, Finset.prod_insert hi₀J, hfc,
      integral_const_mul, Finset.prod_singleton, integral_const, probReal_univ, smul_eq_mul,
      one_mul]

/-- If `2 ≤ S.card` and at least one variable in `S` is almost surely constant, then
`jointCumulant S f μ = 0`. -/
theorem jointCumulant_eq_zero_of_ae_const [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Finset ι} (hS : 2 ≤ S.card) {f : ι → Ω → ℝ} {c : ℝ}
    (hconst : ∃ i₀ ∈ S, f i₀ =ᵐ[μ] fun _ ↦ c) :
    jointCumulant S f μ = 0 := by
  classical
  obtain ⟨i₀, hi₀, hfc⟩ := hconst
  rw [jointCumulant_congr_ae (g := Function.update f i₀ (fun _ ↦ c)) fun i _ ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa using hfc
    · simp [Function.update_of_ne hi]]
  exact jointCumulant_eq_zero_of_const (c := c) hS ⟨i₀, hi₀, fun _ ↦ by simp⟩

/-- Every diagonal cumulant of order `r ≥ 2` of a constant random variable vanishes on a
probability space. -/
theorem diagCumulant_const_of_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ)
    {r : ℕ} (hr : 2 ≤ r) :
    diagCumulant r (fun _ : Ω ↦ c) μ = 0 := by
  rw [diagCumulant_def]
  exact jointCumulant_eq_zero_of_const (c := c) (by simpa using hr)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, fun _ ↦ rfl⟩

/-- Degree-`r` homogeneity of `diagCumulant` under scalar multiplication. -/
theorem diagCumulant_const_mul (μ : Measure Ω) (a : ℝ) (X : Ω → ℝ) (r : ℕ) :
    diagCumulant r (fun ω ↦ a * X ω) μ = a ^ r * diagCumulant r X μ := by
  rw [diagCumulant_def, diagCumulant_def,
    jointCumulant_const_mul_left Finset.univ (fun _ : Fin r ↦ a) (fun _ ↦ X) μ]
  simp

/-- Reflection parity of `diagCumulant`: `diagCumulant r (-X) μ = (-1) ^ r * diagCumulant r X μ`. -/
theorem diagCumulant_neg (μ : Measure Ω) (X : Ω → ℝ) (r : ℕ) :
    diagCumulant r (-X) μ = (-1 : ℝ) ^ r * diagCumulant r X μ := by
  have hneg : (-X) = fun ω ↦ (-1 : ℝ) * X ω := by ext ω; simp
  rw [hneg, diagCumulant_const_mul]

/-- First-order shift equivariance of `diagCumulant`. -/
theorem diagCumulant_add_const_one {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) (c : ℝ) :
    diagCumulant 1 (fun ω ↦ X ω + c) μ = diagCumulant 1 X μ + c := by
  rw [diagCumulant_one, diagCumulant_one, integral_add hX (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Translation semi-invariance of `diagCumulant` for orders `r ≥ 2` whenever `X ∈ L^r(μ)`. -/
theorem diagCumulant_add_const_of_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {r : ℕ} (hX : MemLp X r μ) (c : ℝ) (hr : 2 ≤ r) :
    diagCumulant r (fun ω ↦ X ω + c) μ = diagCumulant r X μ := by
  let Y : Fin 2 → Ω → ℝ := fun i ↦ if i = 0 then X else fun _ ↦ c
  have hsum : (fun ω ↦ X ω + c) = fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin 2)), 1 * Y i ω := by
    ext ω
    simp [Fin.sum_univ_two, Y]
  have hY : ∀ i ∈ (Finset.univ : Finset (Fin 2)), MemLp (Y i) r μ := fun i _ ↦ by
    fin_cases i
    · simpa [Y] using hX
    · simpa [Y] using memLp_const c
  rw [hsum, diagCumulant_sum r Finset.univ (fun _ ↦ 1) Y hY]
  rw [Finset.sum_eq_single
    (fun _ : Fin r ↦ (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin 2))))]
  · simp [Y, diagCumulant_def]
  · intro idx _ hne
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
    have hk0_ne : (idx k₀).val ≠ 0 := fun h0 ↦ hk₀ (Subtype.ext h0)
    have hk1 : (idx k₀).val = 1 := by omega
    have hzero : jointCumulant Finset.univ (fun k ↦ Y (idx k)) μ = 0 :=
      jointCumulant_eq_zero_of_const (c := c) (by simpa using hr)
        ⟨k₀, Finset.mem_univ k₀, fun _ ↦ by simp [Y, hk1]⟩
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Subtracting a deterministic constant preserves `diagCumulant` in orders `r ≥ 2` whenever
`X ∈ L^r(μ)`. -/
theorem diagCumulant_sub_const_of_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {r : ℕ} (hX : MemLp X r μ) (c : ℝ) (hr : 2 ≤ r) :
    diagCumulant r (fun ω ↦ X ω - c) μ = diagCumulant r X μ := by
  simpa only [sub_eq_add_neg] using diagCumulant_add_const_of_two_le hX (-c) hr

end ShiftSemiInvariance

/-! ### 4. Bridge Between Combinatorial `diagCumulant` and Analytic `cumulant` -/

section AnalyticBridge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma finpartition_heq_parts {α : Type*} [DecidableEq α] {S T : Finset α}
    {P : Finpartition S} {Q : Finpartition T} (hST : S = T) (hp : P.parts = Q.parts) :
    HEq P Q := by
  subst hST
  exact heq_of_eq (Finpartition.ext hp)

private def finpartitionEraseEquiv {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.val) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
     P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
       ext x
       simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
       exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
           (h ▸ hxI) (P.mem_part ha)), P.le hIP hxI⟩,
           fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
         fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part hxS⟩,
           P.part_mem.mpr hxS⟩, P.mem_part hxS⟩⟩)⟩
  invFun x := x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha)
            fun hzK ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property hzK)).2),
          fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.val <;> tauto⟩)
  left_inv P := by
    ext I; simp [Finset.insert_erase (P.mem_part ha), Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty _ _
    have haK : a ∉ x.1.val :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property h)).1 rfl
    have hPa : P.part a = insert a x.1.val := P.eq_of_mem_parts (P.part_mem.mpr ha)
      (Finset.mem_insert_self _ _) (P.mem_part ha) (Finset.mem_insert_self a x.1.val)
    have hKval : (P.part a).erase a = x.1.val := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.val ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self a x.1.val))).1).1 rfl
    exact Sigma.ext (Subtype.ext hKval) (finpartition_heq_parts
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.val; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

private lemma sum_finpartition_prod_diagCumulant {α : Type*} [DecidableEq α]
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (U : Finset α) :
    ∑ Q : Finpartition U, ∏ I ∈ Q.parts, diagCumulant I.card X μ = moment X U.card μ := by
  by_cases hU : U = ∅
  · subst hU
    have huniv : (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty _} := by
      ext P; have hP : P = Finpartition.empty _ := by
        ext I; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
      simp [hP]
    rw [huniv]; simp [moment_def]
  · have hmob := eq_sum_finpartition_prod_setCumulant (Finset.ne_empty_iff_nonempty.mp hU)
      (jointMomentSetFun (fun _ : α ↦ X) μ)
    rw [show jointMomentSetFun (fun _ : α ↦ X) μ U = moment X U.card μ by
      simp [jointMomentSetFun_def, moment_def]] at hmob
    rw [hmob]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.prod_congr rfl fun I _ ↦ ?_
    rw [← jointCumulant_def, jointCumulant_const_eq_diagCumulant]

/-- **Combinatorial moment–cumulant recursion**: on any probability space, distinguishing the
block containing `0 : Fin (n + 1)` in `integral_pow_eq_sum_finpartition_diagCumulant` expresses
`moment X (n + 1) μ` via lower moments and diagonal cumulants. -/
theorem integral_pow_succ_eq_sum_diagCumulant [IsProbabilityMeasure μ] (X : Ω → ℝ) (n : ℕ) :
    moment X (n + 1) μ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * moment X (n - k) μ * diagCumulant (k + 1) X μ := by
  have hm : moment X (n + 1) μ = ∫ ω, X ω ^ (n + 1) ∂μ := by rw [moment_def, Pi.pow_def]
  rw [hm, integral_pow_eq_sum_finpartition_diagCumulant (Nat.succ_pos n)]
  have ha : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  rw [← Equiv.sum_comp (finpartitionEraseEquiv ha).symm, Fintype.sum_sigma]
  set T := (Finset.univ : Finset (Fin (n + 1))).erase (0 : Fin (n + 1))
  have hTcard : T.card = n := by
    rw [Finset.card_erase_of_mem ha, Finset.card_univ, Fintype.card_fin]; omega
  have hterm (K : T.powerset) :
      (∑ Q : Finpartition (T \ K.val),
          ∏ I ∈ ((finpartitionEraseEquiv ha).symm ⟨K, Q⟩).parts, diagCumulant I.card X μ) =
        moment X (n - K.val.card) μ * diagCumulant (K.val.card + 1) X μ := by
    have haK : (0 : Fin (n + 1)) ∉ K.val :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp K.property h)).1 rfl
    have hpull : (∑ Q : Finpartition (T \ K.val),
          ∏ I ∈ ((finpartitionEraseEquiv ha).symm ⟨K, Q⟩).parts, diagCumulant I.card X μ) =
        diagCumulant (K.val.card + 1) X μ *
          ∑ Q : Finpartition (T \ K.val), ∏ I ∈ Q.parts, diagCumulant I.card X μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      have hnot : insert (0 : Fin (n + 1)) K.val ∉ Q.parts := fun h ↦ (Finset.mem_erase.mp
        (Finset.mem_sdiff.mp (Q.le h (Finset.mem_insert_self _ K.val))).1).1 rfl
      change ∏ I ∈ insert (insert (0 : Fin (n + 1)) K.val) Q.parts, diagCumulant I.card X μ = _
      rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem haK]
    rw [hpull, sum_finpartition_prod_diagCumulant, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp K.property), hTcard, mul_comm]
  rw [Finset.sum_congr rfl fun K _ ↦ hterm K,
    Finset.sum_coe_sort T.powerset
      (fun K ↦ moment X (n - K.card) μ * diagCumulant (K.card + 1) X μ),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      fun K hK ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card (Finset.mem_powerset.mp hK)).trans_eq hTcard))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter,
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hTcard, mul_assoc]

/-- **Combinatorial–analytic cumulant bridge**: on a probability space, whenever `0` lies in the
interior of `integrableExpSet X μ`, the combinatorial diagonal cumulant `diagCumulant r X μ` agrees
with the analytic derivative cumulant `cumulant X r μ` for every `1 ≤ r`. -/
theorem diagCumulant_eq_cumulant [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) {r : ℕ} (hr : 1 ≤ r) :
    diagCumulant r X μ = cumulant X r μ := by
  have hsucc (n : ℕ) : diagCumulant (n + 1) X μ = cumulant X (n + 1) μ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have heq := (integral_pow_succ_eq_sum_diagCumulant (μ := μ) X n).symm.trans
        (moment_succ_eq_sum_moment_mul_cumulant hX n)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hprefix : ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * moment X (n - k) μ * diagCumulant (k + 1) X μ =
          ∑ k ∈ Finset.range n,
            (n.choose k : ℝ) * moment X (n - k) μ * cumulant X (k + 1) μ :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hprefix] at heq
      have hm0 : moment X 0 μ = 1 := by simp [moment_def]
      simpa [Nat.choose_self, Nat.sub_self, hm0] using add_left_cancel heq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact hsucc n

end AnalyticBridge

/-! ### 5. Higher-Order Cumulant Vanishing for Gaussians and Discrete Polarization -/

section GaussianVanishing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any real random variable with `HasGaussianLaw X P`, `0` lies in the interior of
`integrableExpSet X P`. -/
theorem HasGaussianLaw.zero_mem_interior_integrableExpSet {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasGaussianLaw X P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  simp [hX.integrableExpSet_gaussianReal]

/-- **Vanishing of higher-order diagonal Gaussian cumulants**: if `HasGaussianLaw X P` and `3 ≤ r`,
then `diagCumulant r X P = 0`. -/
theorem HasGaussianLaw.diagCumulant_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    (hX : HasGaussianLaw X P) {r : ℕ} (hr : 3 ≤ r) :
    diagCumulant r X P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw : HasLaw X (gaussianReal P[X] Var[X; P].toNNReal) P :=
    ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩
  rw [diagCumulant_eq_cumulant (HasGaussianLaw.zero_mem_interior_integrableExpSet hX) (by omega)]
  exact cumulant_gaussianReal_of_three_le hlaw hr

/-- **Discrete polarization formula for joint cumulants**: on a finite measure space with
`X k ∈ L^r(μ)` for all `k : Fin r`, `r! * jointCumulant Finset.univ X μ` equals the alternating sum
of order-`r` diagonal cumulants of subset sums `∑ k ∈ A, X k`. -/
theorem factorial_mul_jointCumulant_eq_sum_diagCumulant {μ : Measure Ω} [IsFiniteMeasure μ]
    (r : ℕ) (X : Fin r → Ω → ℝ) (hX : ∀ k : Fin r, MemLp (X k) r μ) :
    ∑ A : Finset (Fin r),
        (-1 : ℝ) ^ (r - A.card) * diagCumulant r (fun ω ↦ ∑ k ∈ A, X k ω) μ =
      (r.factorial : ℝ) * jointCumulant Finset.univ X μ := by
  classical
  have hexpand (A : Finset (Fin r)) :
      diagCumulant r (fun ω ↦ ∑ k ∈ A, X k ω) μ =
        ∑ f : Fin r → Fin r,
          if Finset.image f Finset.univ ⊆ A then
            jointCumulant Finset.univ (fun k ↦ X (f k)) μ
          else 0 := by
    have h1 := diagCumulant_sum r A (fun _ ↦ 1) X (fun k _ ↦ hX k)
    simp only [Finset.prod_const_one, one_mul] at h1
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun (idx : Fin r → A) _ k ↦ (idx k).val)
      (fun f hf k ↦
        ⟨f k, (Finset.mem_filter.mp hf).2 (Finset.mem_image_of_mem f (Finset.mem_univ k))⟩)
      (fun _ _ ↦ by simp [Finset.subset_iff]) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ by ext k; rfl) (fun _ _ ↦ by ext k; rfl) (fun _ _ ↦ rfl)
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (f : Fin r → Fin r) :
      (∑ A : Finset (Fin r),
          (-1 : ℝ) ^ (r - A.card) *
            if Finset.image f Finset.univ ⊆ A then
              jointCumulant Finset.univ (fun k ↦ X (f k)) μ
            else 0) =
        if Function.Bijective f then jointCumulant Finset.univ X μ else 0 := by
    let R : Finset (Fin r) := Finset.image f Finset.univ
    let U : Finset (Fin r) := Finset.univ \ R
    have hcoeff : (∑ A : Finset (Fin r),
          if R ⊆ A then (-1 : ℝ) ^ (r - A.card) else 0) =
        if R = Finset.univ then 1 else 0 := by
      rw [← Finset.sum_filter]
      have hbij : (∑ A ∈ Finset.univ.filter (R ⊆ ·), (-1 : ℝ) ^ (r - A.card)) =
          ∑ B ∈ U.powerset, (-1 : ℝ) ^ (U.card - B.card) := by
        refine Finset.sum_bij' (fun A _ ↦ A \ R) (fun B _ ↦ R ∪ B)
          (fun A _ ↦ Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.subset_univ A) Subset.rfl))
          (fun _ _ ↦ by simp)
          (fun A hA ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hA).2)
          (fun B hB ↦ Finset.union_sdiff_cancel_left
            (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB)))
          fun A hA ↦ ?_
        have hRA : R ⊆ A := (Finset.mem_filter.mp hA).2
        have hUcard : U.card = r - R.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
            Fintype.card_fin]
        have hA_le : A.card ≤ r := by simpa using Finset.card_le_univ A
        have hRA_le : R.card ≤ A.card := Finset.card_le_card hRA
        rw [Finset.card_sdiff_of_subset hRA, hUcard]
        congr 1; omega
      have hbinom : (∑ B ∈ U.powerset, (-1 : ℝ) ^ (U.card - B.card)) =
          ∏ _i ∈ U, (1 + (-1 : ℝ)) := by
        rw [Finset.prod_add]
        exact Finset.sum_congr rfl fun B hB ↦ by
          rw [Finset.prod_const_one, one_mul, Finset.prod_const,
            Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB)]
      rw [hbij, hbinom, Finset.prod_const, add_neg_cancel, zero_pow_eq]
      by_cases hU0 : U.card = 0
      · have hR : R = Finset.univ := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hU0
          exact Finset.eq_univ_iff_forall.mpr fun x ↦ hU0 (Finset.mem_univ x)
        simp [hU0, hR]
      · have hR : R ≠ Finset.univ := fun h ↦ hU0 (by simp [U, h])
        simp [hU0, hR]
    have hsplit : (∑ A : Finset (Fin r),
          (-1 : ℝ) ^ (r - A.card) *
            if R ⊆ A then jointCumulant Finset.univ (fun k ↦ X (f k)) μ else 0) =
        (∑ A : Finset (Fin r), if R ⊆ A then (-1 : ℝ) ^ (r - A.card) else 0) *
          jointCumulant Finset.univ (fun k ↦ X (f k)) μ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hcoeff]
    have hbij_iff : R = Finset.univ ↔ Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card, and_iff_left rfl]
      simp only [R, Finset.eq_univ_iff_forall, Finset.mem_image, Finset.mem_univ, true_and]
      rfl
    by_cases hf : Function.Bijective f
    · have hR : R = Finset.univ := hbij_iff.mpr hf
      have hmap : jointCumulant Finset.univ (fun k ↦ X (f k)) μ =
          jointCumulant Finset.univ X μ :=
        jointCumulant_univ_comp_equiv (Equiv.ofBijective f hf) X μ
      rw [ite_eq_left hR, ite_eq_left hf, one_mul, hmap]
    · have hR : R ≠ Finset.univ := fun h ↦ hf (hbij_iff.mp h)
      rw [ite_eq_right hR, ite_eq_right hf, zero_mul]
  rw [Finset.sum_congr rfl fun f _ ↦ hinner f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (Finset.univ.filter (fun f : Fin r → Fin r ↦ Function.Bijective f)).card =
      r.factorial := by
    have hcard : Fintype.card {f : Fin r → Fin r // Function.Bijective f} =
        Fintype.card (Equiv.Perm (Fin r)) :=
      Fintype.card_congr
        { toFun := fun f ↦ Equiv.ofBijective f.val f.property
          invFun := fun e ↦ ⟨e, e.bijective⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
    rw [← Fintype.card_of_subtype
        (Finset.univ.filter (fun f : Fin r → Fin r ↦ Function.Bijective f))
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))),
      hcard, Fintype.card_perm, Fintype.card_fin]
  rw [hcount]

/-- **Vanishing of higher-order joint cumulants for Gaussian processes**: if `X : T → Ω → ℝ` is a
Gaussian process under `P`, `3 ≤ r`, and `idx : Fin r → T`, then
`jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0`. -/
theorem IsGaussianProcess.jointCumulant_eq_zero {T : Type*} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) {r : ℕ} (hr : 3 ≤ r) (idx : Fin r → T) :
    jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmem : ∀ k : Fin r, MemLp (X (idx k)) r P := fun k ↦
    (hX.hasGaussianLaw_eval (idx k)).memLp (ENNReal.natCast_ne_top r)
  have hpol := factorial_mul_jointCumulant_eq_sum_diagCumulant r (fun k ↦ X (idx k)) hmem
  have hsum0 : ∑ A : Finset (Fin r),
      (-1 : ℝ) ^ (r - A.card) * diagCumulant r (fun ω ↦ ∑ k ∈ A, X (idx k) ω) P = 0 := by
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    have hgauss : HasGaussianLaw (fun ω ↦ ∑ k ∈ A, X (idx k) ω) P :=
      (hX.comp_right idx).hasGaussianLaw_fun_sum (I := A)
    rw [HasGaussianLaw.diagCumulant_eq_zero hgauss hr, mul_zero]
  rw [hsum0] at hpol
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  exact (mul_eq_zero.mp hpol.symm).resolve_left hfac

/-- Set-indexed vanishing of higher-order joint cumulants (`3 ≤ S.card`) for a Gaussian process. -/
theorem IsGaussianProcess.jointCumulant_finset_eq_zero {T : Type*} [DecidableEq T]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {S : Finset T} (hS : 3 ≤ S.card) :
    jointCumulant S X P = 0 := by
  let e : Fin S.card ↪ T := (S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have hmap : (Finset.univ : Finset (Fin S.card)).map e = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (S.equivFin.symm k).property, fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
  rw [← hmap, jointCumulant_map_embedding]
  exact IsGaussianProcess.jointCumulant_eq_zero hX hS fun k ↦ e k

/-- Any finite family of real random variables with `HasGaussianLaw (fun ω i ↦ X i ω) P` forms a
Gaussian process `IsGaussianProcess X P`. -/
theorem HasGaussianLaw.isGaussianProcess {ι : Type*} [Finite ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    IsGaussianProcess X P where
  hasGaussianLaw I := by
    have : Fintype ι := Fintype.ofFinite ι
    let L : (ι → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i : I ↦ .proj i.val
    change HasGaussianLaw (L ∘ fun ω i ↦ X i ω) P
    exact hX.map L

/-- **Vanishing of higher-order joint cumulants for jointly Gaussian vectors**: if `[Finite ι]`,
`HasGaussianLaw (fun ω i ↦ X i ω) P`, `3 ≤ r`, and `idx : Fin r → ι`, then
`jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0`. -/
theorem HasGaussianLaw.jointCumulant_eq_zero {ι : Type*} [Finite ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    {r : ℕ} (hr : 3 ≤ r) (idx : Fin r → ι) :
    jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0 :=
  IsGaussianProcess.jointCumulant_eq_zero (HasGaussianLaw.isGaussianProcess hX) hr idx

/-- Set-indexed vanishing of higher-order joint cumulants (`3 ≤ S.card`) for a finite jointly
Gaussian family. -/
theorem HasGaussianLaw.jointCumulant_finset_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    {S : Finset ι} (hS : 3 ≤ S.card) :
    jointCumulant S X P = 0 :=
  IsGaussianProcess.jointCumulant_finset_eq_zero (HasGaussianLaw.isGaussianProcess hX) hS

end GaussianVanishing

/-! ### 6. Concrete `[Nontrivial]` Gaussian vs. Rademacher Separation Witnesses -/

section Witnesses

/-- The symmetric Rademacher law is not Gaussian, as certified by its nonzero fourth diagonal
cumulant (`-2 ≠ 0`). -/
theorem not_hasGaussianLaw_rademacherMeasure :
    ¬ HasGaussianLaw id TauCeti.Probability.rademacherMeasure := by
  intro h
  have h0 := HasGaussianLaw.diagCumulant_eq_zero h (by decide : 3 ≤ 4)
  rw [diagCumulant_four_id_rademacherMeasure] at h0
  norm_num at h0

/-- Concrete `[Nontrivial]` witness comparing a correlated bivariate Gaussian vector (whose second
joint cumulant is `1 ≠ 0` while all joint cumulants of order `≥ 3` vanish) and standard normal
vs. symmetric Rademacher fourth diagonal cumulants (`0` vs. `-2 ≠ 0`). -/
private theorem exists_multivariateGaussian_cumulant_witness :
    Nontrivial ℝ ∧
      (let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
       let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.1 + p.2
       HasGaussianLaw (fun p i ↦ X i p) P ∧
         jointCumulant {0, 1} X P = 1 ∧
         (∀ {r : ℕ}, 3 ≤ r → ∀ idx : Fin r → Fin 2,
           jointCumulant Finset.univ (fun k ↦ X (idx k)) P = 0)) ∧
      diagCumulant 4 id (gaussianReal 0 1) = 0 ∧
      diagCumulant 4 id TauCeti.Probability.rademacherMeasure ≠ 0 := by
  let g01 : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := g01.prod g01
  let X : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ if i = 0 then p.1 else p.1 + p.2
  let L : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then .fst ℝ ℝ ℝ else .fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ
  have hG : HasGaussianLaw (fun p i ↦ X i p) P := by
    have hcomp : (fun p i ↦ X i p) = L ∘ id := by
      ext p i
      fin_cases i <;> simp [X, L]
    rw [hcomp]
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
  have hcov : jointCumulant {0, 1} X P = 1 := by
    rw [jointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hi0 : Integrable (fun x : ℝ ↦ x) g01 :=
      (memLp_id_gaussianReal' 2 (by simp)).integrable (by simp)
    have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) g01 :=
      (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
    have hm1 : ∫ x : ℝ, x ∂g01 = 0 := by simp [g01]
    have hm2 : ∫ x : ℝ, x ^ 2 ∂g01 = 1 := by
      have hv := variance_eq_sub (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by simp))
      rw [variance_id_gaussianReal] at hv
      simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, NNReal.coe_one] at hv
      change ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1; linarith
    have hint_fst : ∫ p : ℝ × ℝ, p.1 ∂P = 0 := by
      simpa [P, hm1] using integral_fun_fst (μ := g01) (ν := g01) (fun x : ℝ ↦ x)
    have hint_snd : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
      simpa [P, hm1] using integral_fun_snd (μ := g01) (ν := g01) (fun x : ℝ ↦ x)
    have hint_sq : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P = 1 := by
      have h := integral_fun_fst (μ := g01) (ν := g01) (fun x : ℝ ↦ x ^ 2)
      rwa [probReal_univ, one_smul, hm2] at h
    have hint_prod : ∫ p : ℝ × ℝ, p.1 * p.2 ∂P = 0 := by
      simpa [P, hm1] using
        integral_prod_mul (μ := g01) (ν := g01) (L := ℝ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
    have hsum_int : ∫ p : ℝ × ℝ, (p.1 + p.2) ∂P = 0 := by
      rw [integral_add (hi0.comp_fst g01) (hi0.comp_snd g01), hint_fst, hint_snd, add_zero]
    have hmul_int : ∫ p : ℝ × ℝ, p.1 * (p.1 + p.2) ∂P = 1 := by
      have hpt : (fun p : ℝ × ℝ ↦ p.1 * (p.1 + p.2)) = fun p ↦ p.1 ^ 2 + p.1 * p.2 := by
        ext p; ring
      rw [hpt, integral_add (hi2.comp_fst g01) (hi0.mul_prod hi0), hint_sq, hint_prod, add_zero]
    simp only [X, ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hmul_int, hint_fst, hsum_int]; norm_num
  refine ⟨inferInstance, ⟨hG, hcov, fun hr idx ↦ HasGaussianLaw.jointCumulant_eq_zero hG hr idx⟩,
    HasGaussianLaw.diagCumulant_eq_zero (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1))
      (by decide : 3 ≤ 4),
    by rw [diagCumulant_four_id_rademacherMeasure]; norm_num⟩

end Witnesses

end PaperLib.ProbabilityTheory

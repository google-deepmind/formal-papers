module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Stein's Method Under Local Dependence and Gaussian Kolmogorov–Wasserstein Bounds

Local-dependence neighborhood structures for finite families of real-valued random variables,
factor-support constructors from mutually independent coordinates, the local-dependence variance
decomposition, the Chen–Goldstein–Shao `1`-Wasserstein normal approximation bound (with variance,
bounded-summand, singleton-neighborhood, and Rademacher specializations), and the Gaussian
Kolmogorov–Wasserstein smoothing inequality with strict-tail and two-sided rejection-region bounds.

## Main declarations

* `ProbabilityTheory.localDepNeighborhoodSum`, `ProbabilityTheory.IsLocalDependencyNeighborhood`:
  neighborhood partial sums and the `[DecidableEq ι]`-free local-dependence predicate.
* `ProbabilityTheory.isLocalDependencyNeighborhood_of_iIndepFun`,
  `ProbabilityTheory.isLocalDependencyNeighborhood_of_iIndepFun_dependsOn`,
  `ProbabilityTheory.isLocalDependencyNeighborhood_pi`: factor-support constructors.
* `ProbabilityTheory.integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum`: exact second
  moment decomposition under local dependence.
* `ProbabilityTheory.wassersteinEDist_one_localDependence_l1_le`,
  `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le`,
  `ProbabilityTheory.exists_rademacher_localDependence_witness`: Chen–Goldstein–Shao
  local-dependence `1`-Wasserstein normal approximation bounds and Rademacher witness.
* `ProbabilityTheory.abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`,
  `ProbabilityTheory.kolmogorovSmirnovDist_gaussianReal_zero_one_le`,
  `ProbabilityTheory.abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le`,
  `ProbabilityTheory.measureReal_lt_or_gt_ge_of_wassersteinEDist_one_le`: Gaussian
  Kolmogorov–Wasserstein smoothing inequalities and two-sided tail lower bounds.

Following Chen, Goldstein & Shao, *Normal Approximation by
Stein's Method*, Springer, 2011, Section 4.7, and Nourdin & Peccati, *Normal Approximations with
Malliavin Calculus*, Cambridge University Press, 2012, Appendix C:
* `localDepNeighborhoodSum`,
  `IsLocalDependencyNeighborhood`, `sum_sub_localDepNeighborhoodSum_eq_compl`,
  `sum_sub_localDepNeighborhoodSum_eq`.
* `isLocalDependencyNeighborhood_of_iIndepFun`,
  `isLocalDependencyNeighborhood_of_iIndepFun_dependsOn`, `isLocalDependencyNeighborhood_pi`,
  `isLocalDependencyNeighborhood_singleton_of_iIndepFun`,
  `integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum`.
* `wassersteinEDist_one_localDependence_l1_le`,
  `wassersteinEDist_one_localDependence_variance_le`,
  `wassersteinEDist_one_localDependence_l1_le_of_bdd`,
  `wassersteinEDist_one_localDependence_variance_le_of_bdd`,
  `wassersteinEDist_one_singleton_localDependence_le`,
  `wassersteinEDist_one_sum_div_sqrt_card_le_of_abs_eq_one`,
  `exists_rademacher_localDependence_witness`.
*
  `abs_cdf_sub_gaussianReal_zero_one_le_mul_sqrt_wasserstein`,
  `abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein`,
  `kolmogorovSmirnovDist_gaussianReal_zero_one_le_sharp`,
  `kolmogorovSmirnovDist_gaussianReal_zero_one_le`,
  `kolmogorovSmirnovDist_gaussianReal_zero_one_le_of_le`,
  `abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le_sharp`,
  `abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le`,
  `measureReal_lt_or_gt_ge_of_wassersteinEDist_one_ne_top`,
  `measureReal_lt_or_gt_ge_of_wassersteinEDist_one_le`.

## References

* Anum Fatima, Gesine Reinert, *A Pure Hypothesis Test for Inhomogeneous Random Graph Models
  Based on a Kernelised Stein Discrepancy*, arXiv:2505.21580 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Local-Dependence Neighborhoods, Factor-Support Constructors, and Variance Identity -/

/-- For `ξ : ι → Ω → ℝ` and neighborhoods `A : ι → Finset ι`, `localDepNeighborhoodSum A ξ i` is
the local partial sum `ω ↦ ∑ j ∈ A i, ξ j ω`. -/
def localDepNeighborhoodSum {Ω ι : Type*} (A : ι → Finset ι) (ξ : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ :=
  ∑ j ∈ A i, ξ j ω

/-- Definitional unfolding of `localDepNeighborhoodSum A ξ i`. -/
lemma localDepNeighborhoodSum_def {Ω ι : Type*} (A : ι → Finset ι) (ξ : ι → Ω → ℝ) (i : ι) :
    localDepNeighborhoodSum A ξ i = fun ω ↦ ∑ j ∈ A i, ξ j ω := rfl

@[simp, grind =]
theorem localDepNeighborhoodSum_apply {Ω ι : Type*} (A : ι → Finset ι) (ξ : ι → Ω → ℝ) (i : ι)
    (ω : Ω) : localDepNeighborhoodSum A ξ i ω = ∑ j ∈ A i, ξ j ω := rfl

/-- Singleton-neighborhood evaluation `localDepNeighborhoodSum (fun j ↦ {j}) ξ i ω = ξ i ω`. -/
theorem localDepNeighborhoodSum_singleton {Ω ι : Type*} (ξ : ι → Ω → ℝ) (i : ι) (ω : Ω) :
    localDepNeighborhoodSum (fun j ↦ {j}) ξ i ω = ξ i ω := by simp

/-- Subtracting `localDepNeighborhoodSum A ξ i ω` from `∑ j, ξ j ω` equals `∑ j ∈ (A i)ᶜ, ξ j ω`. -/
theorem sum_sub_localDepNeighborhoodSum_eq_compl {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ι) (ξ : ι → Ω → ℝ) (i : ι) (ω : Ω) :
    (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω = ∑ j ∈ (A i)ᶜ, ξ j ω := by
  rw [localDepNeighborhoodSum_apply, Finset.compl_eq_univ_sdiff]
  linarith [Finset.sum_sdiff (f := fun j ↦ ξ j ω) (Finset.subset_univ (A i))]

/-- Subtracting `localDepNeighborhoodSum A ξ i ω` from `∑ j, ξ j ω` equals the sum over
`Finset.univ.filter (· ∉ A i)`. -/
theorem sum_sub_localDepNeighborhoodSum_eq {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ι) (ξ : ι → Ω → ℝ) (i : ι) (ω : Ω) :
    (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω =
      ∑ j ∈ Finset.univ.filter (· ∉ A i), ξ j ω :=
  (sum_sub_localDepNeighborhoodSum_eq_compl A ξ i ω).trans <|
    Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

section LocalDependencePredicate

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A finite family `ξ : ι → Ω → ℝ` admits `A : ι → Finset ι` as local-dependence neighborhoods
under `P` if every `ξ i` is measurable and independent of `(∑ j, ξ j) - localDepNeighborhoodSum`. -/
def IsLocalDependencyNeighborhood (P : Measure Ω) (ξ : ι → Ω → ℝ) (A : ι → Finset ι) : Prop :=
  (∀ i, Measurable (ξ i)) ∧
    ∀ i, IndepFun (ξ i) (fun ω ↦ (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω) P

/-- Definitional unfolding of `IsLocalDependencyNeighborhood`. -/
lemma isLocalDependencyNeighborhood_def (P : Measure Ω) (ξ : ι → Ω → ℝ) (A : ι → Finset ι) :
    IsLocalDependencyNeighborhood P ξ A = ((∀ i, Measurable (ξ i)) ∧
      ∀ i, IndepFun (ξ i) (fun ω ↦ (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω) P) := rfl

@[simp, grind =]
theorem isLocalDependencyNeighborhood_iff {P : Measure Ω} {ξ : ι → Ω → ℝ} {A : ι → Finset ι} :
    IsLocalDependencyNeighborhood P ξ A ↔ (∀ i, Measurable (ξ i)) ∧
      ∀ i, IndepFun (ξ i) (fun ω ↦ (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω) P := Iff.rfl

/-- Characterization of `IsLocalDependencyNeighborhood` via the complement finset `(A i)ᶜ`. -/
theorem isLocalDependencyNeighborhood_iff_compl [DecidableEq ι] {P : Measure Ω} {ξ : ι → Ω → ℝ}
    {A : ι → Finset ι} : IsLocalDependencyNeighborhood P ξ A ↔
      (∀ i, Measurable (ξ i)) ∧ ∀ i, IndepFun (ξ i) (fun ω ↦ ∑ j ∈ (A i)ᶜ, ξ j ω) P := by
  simp_rw [isLocalDependencyNeighborhood_iff, ← sum_sub_localDepNeighborhoodSum_eq_compl]

/-- Characterization of `IsLocalDependencyNeighborhood` via `Finset.univ.filter (· ∉ A i)`. -/
theorem isLocalDependencyNeighborhood_iff_filter [DecidableEq ι] {P : Measure Ω} {ξ : ι → Ω → ℝ}
    {A : ι → Finset ι} : IsLocalDependencyNeighborhood P ξ A ↔ (∀ i, Measurable (ξ i)) ∧
      ∀ i, IndepFun (ξ i) (fun ω ↦ ∑ j ∈ Finset.univ.filter (· ∉ A i), ξ j ω) P := by
  simp_rw [isLocalDependencyNeighborhood_iff, ← sum_sub_localDepNeighborhoodSum_eq]

/-- Measurability of each summand `ξ i` under `IsLocalDependencyNeighborhood P ξ A`. -/
theorem IsLocalDependencyNeighborhood.measurable {P : Measure Ω} {ξ : ι → Ω → ℝ} {A : ι → Finset ι}
    (h : IsLocalDependencyNeighborhood P ξ A) (i : ι) : Measurable (ξ i) := h.1 i

/-- Independence of `ξ i` from `ω ↦ (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω`. -/
theorem IsLocalDependencyNeighborhood.indepFun_sub {P : Measure Ω} {ξ : ι → Ω → ℝ}
    {A : ι → Finset ι} (h : IsLocalDependencyNeighborhood P ξ A) (i : ι) :
    IndepFun (ξ i) (fun ω ↦ (∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω) P := h.2 i

/-- Measurability of `localDepNeighborhoodSum A ξ i` under `IsLocalDependencyNeighborhood`. -/
theorem IsLocalDependencyNeighborhood.measurable_localDepNeighborhoodSum {P : Measure Ω}
    {ξ : ι → Ω → ℝ} {A : ι → Finset ι} (h : IsLocalDependencyNeighborhood P ξ A) (i : ι) :
    Measurable (localDepNeighborhoodSum A ξ i) := Finset.measurable_sum (A i) fun j _ ↦ h.1 j

/-- Measurability of `ω ↦ ∑ i, ξ i ω` under `IsLocalDependencyNeighborhood`. -/
theorem IsLocalDependencyNeighborhood.measurable_sum {P : Measure Ω} {ξ : ι → Ω → ℝ}
    {A : ι → Finset ι} (h : IsLocalDependencyNeighborhood P ξ A) :
    Measurable (fun ω ↦ ∑ i, ξ i ω) := Finset.measurable_sum Finset.univ fun i _ ↦ h.1 i

/-- **Factor-support constructor for local-dependence neighborhoods**: if `(X k)_{k : κ}` are
mutually independent measurable random variables under `P`, each `g i` is measurable on `S i`, and
`j ∈ A i` whenever `S i` and `S j` intersect, then `ξ i ω := g i (fun k : S i ↦ X k ω)` satisfies
`IsLocalDependencyNeighborhood P ξ A`. -/
theorem isLocalDependencyNeighborhood_of_iIndepFun {κ : Type*} {α : κ → Type*}
    [∀ k, MeasurableSpace (α k)] {P : Measure Ω} {X : (k : κ) → Ω → α k}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k)) {S : ι → Finset κ}
    {g : (i : ι) → ((k : S i) → α k) → ℝ} (hg : ∀ i, Measurable (g i))
    {A : ι → Finset ι} (hA : ∀ i j, ¬ Disjoint (S i) (S j) → j ∈ A i) :
    IsLocalDependencyNeighborhood P (fun i ω ↦ g i (fun k ↦ X k ω)) A := by
  classical
  rw [isLocalDependencyNeighborhood_iff_compl]
  refine ⟨fun i ↦ (hg i).comp (measurable_pi_iff.mpr fun k ↦ hX_meas k), fun i ↦ ?_⟩
  let B : Finset ι := (A i)ᶜ; let T : Finset κ := B.biUnion S
  have hST : Disjoint (S i) T := Finset.disjoint_left.mpr fun k hkSi hkT ↦ by
    rcases Finset.mem_biUnion.mp hkT with ⟨j, hjB, hkSj⟩
    exact (Finset.mem_compl.mp hjB) (hA i j (Finset.not_disjoint_iff.mpr ⟨k, hkSi, hkSj⟩))
  let ψ : ((k : T) → α k) → ℝ := fun u ↦
    ∑ j ∈ B.attach, g j.val (fun k ↦ u ⟨k.val,
      Finset.subset_biUnion_of_mem S j.property k.property⟩)
  have hψ_meas : Measurable ψ := Finset.measurable_sum B.attach fun j _ ↦
    (hg j.val).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  exact ((hX_indep.indepFun_finset (S i) T hST hX_meas).comp (hg i) hψ_meas).congr
    (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ Finset.sum_attach B fun j ↦ g j (fun k ↦ X k ω))

/-- Full-configuration variant of `isLocalDependencyNeighborhood_of_iIndepFun` for measurable
functions `g : ι → ((k : κ) → α k) → ℝ` depending only on coordinates in `S i`. -/
theorem isLocalDependencyNeighborhood_of_iIndepFun_dependsOn {κ : Type*} {α : κ → Type*}
    [∀ k, MeasurableSpace (α k)] {P : Measure Ω} [IsProbabilityMeasure P] {X : (k : κ) → Ω → α k}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k)) {S : ι → Finset κ}
    {g : ι → ((k : κ) → α k) → ℝ} (hg : ∀ i, Measurable (g i))
    (hdep : ∀ i (u v : (k : κ) → α k), (∀ k ∈ S i, u k = v k) → g i u = g i v)
    {A : ι → Finset ι} (hA : ∀ i j, ¬ Disjoint (S i) (S j) → j ∈ A i) :
    IsLocalDependencyNeighborhood P (fun i ω ↦ g i (fun k ↦ X k ω)) A := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  let extMap (i : ι) (w : (k : S i) → α k) (k : κ) : α k :=
    if hk : k ∈ S i then w ⟨k, hk⟩ else X k ω₀
  have hext_meas (i : ι) : Measurable (extMap i) := measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k ∈ S i
    · simpa only [extMap, hk, ↓reduceDIte] using measurable_pi_apply (⟨k, hk⟩ : S i)
    · simpa only [extMap, hk, ↓reduceDIte] using measurable_const
  have hξ_eq : (fun i ω ↦ ((g i) ∘ (extMap i)) (fun k ↦ X k ω)) =
      fun i ω ↦ g i (fun k ↦ X k ω) := by
    ext i ω; exact hdep i _ _ fun k hk ↦ by simp [extMap, hk]
  exact hξ_eq ▸ isLocalDependencyNeighborhood_of_iIndepFun hX_indep hX_meas
    (fun i ↦ (hg i).comp (hext_meas i)) hA

/-- Mutually independent measurable summands admit singleton neighborhoods `A i = {i}`. -/
theorem isLocalDependencyNeighborhood_singleton_of_iIndepFun {P : Measure Ω} {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun ξ P) (hmeas : ∀ i, Measurable (ξ i)) :
    IsLocalDependencyNeighborhood P ξ (fun i ↦ {i}) :=
  isLocalDependencyNeighborhood_of_iIndepFun hindep hmeas (S := fun i ↦ {i})
    (g := fun i u ↦ u ⟨i, Finset.mem_singleton_self i⟩) (fun _ ↦ measurable_pi_apply _)
    (A := fun i ↦ {i}) fun i j hnd ↦ by
      classical
      rcases Finset.not_disjoint_iff.mp hnd with ⟨_, hki, hkj⟩
      rwa [← Finset.mem_singleton.mp hkj]

end LocalDependencePredicate

private lemma memLp_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, MemLp (f j) p P) :
    MemLp (fun ω ↦ ∑ j ∈ s, f j ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, ← Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Local-dependence variance decomposition**: for centered `L²(P)` random variables with
local-dependence neighborhoods `A`, `∫ (∑ i, ξ i) ^ 2 = ∑ i, ∫ ξ i * localDepNeighborhoodSum`. -/
theorem integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {ξ : ι → Ω → ℝ}
    {A : ι → Finset ι} (hLD : IsLocalDependencyNeighborhood P ξ A) (h2 : ∀ i, MemLp (ξ i) 2 P)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) :
    ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = ∑ i, ∫ ω, ξ i ω * localDepNeighborhoodSum A ξ i ω ∂P := by
  let W : Ω → ℝ := fun ω ↦ ∑ j, ξ j ω; let η : ι → Ω → ℝ := localDepNeighborhoodSum A ξ
  have hW2 : MemLp W 2 P := memLp_sum_apply Finset.univ fun j _ ↦ h2 j
  have hη2 : ∀ i, MemLp (η i) 2 P := fun i ↦ memLp_sum_apply (A i) fun j _ ↦ h2 j
  have hξW_int : ∀ i, Integrable (fun ω ↦ ξ i ω * W ω) P := fun i ↦ (h2 i).integrable_mul hW2
  change ∫ ω, (W ω) ^ 2 ∂P = ∑ i, ∫ ω, ξ i ω * η i ω ∂P
  rw [show (fun ω ↦ (W ω) ^ 2) = fun ω ↦ ∑ i, ξ i ω * W ω from
      funext fun ω ↦ by dsimp only [W]; rw [sq, Finset.sum_mul],
    integral_finsetSum Finset.univ fun i _ ↦ hξW_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Integrable (fun ω ↦ ξ i ω * η i ω) P := (h2 i).integrable_mul (hη2 i)
  have h2_sub : Integrable (fun ω ↦ ξ i ω * (W ω - η i ω)) P :=
    (h2 i).integrable_mul (hW2.sub (hη2 i))
  rw [show (fun ω ↦ ξ i ω * W ω) = fun ω ↦ ξ i ω * η i ω + ξ i ω * (W ω - η i ω) from
      funext fun _ ↦ by ring,
    integral_add h1 h2_sub,
    (hLD.indepFun_sub i).integral_fun_mul_eq_mul_integral (hLD.measurable i).aestronglyMeasurable
      (hLD.measurable_sum.sub (hLD.measurable_localDepNeighborhoodSum i)).aestronglyMeasurable,
    hm i, zero_mul, add_zero]

/-- Product-measure specialization of `isLocalDependencyNeighborhood_of_iIndepFun` on
`Measure.pi μ`. -/
theorem isLocalDependencyNeighborhood_pi {ι κ : Type*} {α : κ → Type*}
    [∀ k, MeasurableSpace (α k)] [Fintype ι] [Fintype κ] (μ : (k : κ) → Measure (α k))
    [∀ k, IsProbabilityMeasure (μ k)] {S : ι → Finset κ} {g : (i : ι) → ((k : S i) → α k) → ℝ}
    (hg : ∀ i, Measurable (g i)) {A : ι → Finset ι} (hA : ∀ i j, ¬ Disjoint (S i) (S j) → j ∈ A i) :
    IsLocalDependencyNeighborhood (Measure.pi μ) (fun i ω ↦ g i (fun k ↦ ω k)) A :=
  isLocalDependencyNeighborhood_of_iIndepFun
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun k ↦ measurable_pi_apply k) hg hA

/-! ### 2. Chen–Goldstein–Shao Local-Dependence `1`-Wasserstein Normal Approximation -/

section LocalDependenceWasserstein

private lemma abs_sub_sub_mul_deriv_le_mul_sq {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦
      (((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)).sub
        ((((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv
          (by ring) |>.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy; dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx; dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

private lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h → |∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have _ : IsProbabilityMeasure (P.map W) := ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable hγ_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

private lemma integrable_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P :=
  memLp_one_iff_integrable.mp <| memLp_sum_apply s fun j hj ↦ memLp_one_iff_integrable.mpr (hf j hj)

private lemma integrable_abs_mul_sq_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 3 P) (hv : MemLp v 3 P) :
    Integrable (fun ω ↦ |u ω * v ω ^ 2|) P := by
  have hu3 : Integrable (fun ω ↦ |u ω| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hu.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hv3 : Integrable (fun ω ↦ |v ω| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hv.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  refine ((hu3.add (hv3.const_mul 2)).div_const 3).mono'
    (hu.aestronglyMeasurable.mul (hv.aestronglyMeasurable.pow 2)).norm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg (v ω)),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hfac : |u ω| ^ 3 + 2 * |v ω| ^ 3 - 3 * (|u ω| * v ω ^ 2) =
      (|u ω| - |v ω|) ^ 2 * (|u ω| + 2 * |v ω|) := by rw [← sq_abs (v ω)]; ring
  linarith [mul_nonneg (sq_nonneg (|u ω| - |v ω|)) (by positivity : 0 ≤ |u ω| + 2 * |v ω|)]

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 4 P) (hv : MemLp v 4 P) : MemLp (fun ω ↦ u ω * v ω) 2 P := by
  have hu4 : Integrable (fun ω ↦ |u ω| ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hu.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hv4 : Integrable (fun ω ↦ |v ω| ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hv.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have huv_meas := hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm huv_meas).mpr <|
    ((hu4.add hv4).div_const 2).mono' (huv_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|u ω| ^ 2 - |v ω| ^ 2)]

private lemma integral_abs_sub_integral_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) :
    ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P ≤ sqrt (variance Z P) := by
  set m := ∫ ω', Z ω' ∂P; set s := sqrt (variance Z P)
  have hint_abs : Integrable (fun ω ↦ |Z ω - m|) P :=
    ((hZ2.integrable one_le_two).sub (integrable_const m)).abs
  have hint_sq : Integrable (fun ω ↦ (Z ω - m) ^ 2) P := (hZ2.sub (memLp_const m)).integrable_sq
  have hvar : variance Z P = ∫ ω, (Z ω - m) ^ 2 ∂P := variance_eq_integral hZ2.aemeasurable
  by_cases hs0 : s = 0
  · have hae := ae_eq_integral_of_variance_eq_zero hZ2 ((sqrt_eq_zero (variance_nonneg Z P)).mp hs0)
    have hzero : ∫ ω, |Z ω - m| ∂P = 0 :=
      (integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω, sub_self, abs_zero])).trans
        (integral_zero Ω ℝ)
    linarith [sqrt_nonneg (variance Z P)]
  · have hs_pos : 0 < s := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hs0)
    calc ∫ ω, |Z ω - m| ∂P
        ≤ ∫ ω, (s ^ 2 + (Z ω - m) ^ 2) / (2 * s) ∂P :=
          integral_mono hint_abs (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s))
            fun ω ↦ (le_div_iff₀ (by positivity)).mpr
              (by nlinarith [sq_nonneg (|Z ω - m| - s), sq_abs (Z ω - m)])
      _ = (s ^ 2 + variance Z P) / (2 * s) := by
          rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const, hvar]
          simp [probReal_univ]
      _ = s := by rw [← sq_sqrt (variance_nonneg Z P)]; field_simp [hs_pos.ne']; ring

/-- **Chen–Goldstein–Shao Local-Dependence `1`-Wasserstein Normal Approximation Bound (`L¹` Form)**:
for centered random variables `(ξ i)_{i : ι}` in `L³(P)` with local-dependence neighborhoods `A` and
unit total variance `∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1`, `W₁(Law(∑ i, ξ i), N(0, 1))` is bounded by
`√(2 / π) * ∫ |∑ i, (ξ i * η i - ∫ ξ i * η i)| + ∑ i, ∫ |ξ i * η i ^ 2|`. -/
theorem wassersteinEDist_one_localDependence_l1_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {A : ι → Finset ι}
    (hLD : IsLocalDependencyNeighborhood P ξ A) (h3 : ∀ i, MemLp (ξ i) 3 P)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        (∫ ω, |∑ i, (ξ i ω * localDepNeighborhoodSum A ξ i ω -
          ∫ ω', ξ i ω' * localDepNeighborhoodSum A ξ i ω' ∂P)| ∂P) +
        ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum A ξ i ω ^ 2| ∂P) := by
  let W : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω; let η : ι → Ω → ℝ := localDepNeighborhoodSum A ξ
  have h2 : ∀ i, MemLp (ξ i) 2 P := fun i ↦ (h3 i).mono_exponent (by norm_num)
  have hξ_int : ∀ i, Integrable (ξ i) P := fun i ↦ (h2 i).integrable one_le_two
  have hW_meas : Measurable W := hLD.measurable_sum
  have hW_int : Integrable W P := integrable_sum_apply Finset.univ fun i _ ↦ hξ_int i
  have hη3 : ∀ i, MemLp (η i) 3 P := fun i ↦ memLp_sum_apply (A i) fun j _ ↦ h3 j
  have hη2 : ∀ i, MemLp (η i) 2 P := fun i ↦ (hη3 i).mono_exponent (by norm_num)
  have hξη_int : ∀ i, Integrable (fun ω ↦ ξ i ω * η i ω) P := fun i ↦ (h2 i).integrable_mul (hη2 i)
  have hξη2_int : ∀ i, Integrable (fun ω ↦ |ξ i ω * η i ω ^ 2|) P :=
    fun i ↦ integrable_abs_mul_sq_of_memLp_three (h3 i) (hη3 i)
  have hsum_mean : ∑ i, ∫ ω', ξ i ω' * η i ω' ∂P = 1 :=
    (integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum hLD h2 hm).symm.trans hvar
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith hW_meas hW_int
    fun h hh ↦ ?_
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hf_meas : Measurable f := hf_c1.continuous.measurable
  have hdf_meas : Measurable (deriv f) := (hf_c1.continuous_deriv le_rfl).measurable
  have hf_bdd : ∀ u, |f u| ≤ 1 := fun u ↦ by
    simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hh u
  have hdf_bdd : ∀ u, |deriv f u| ≤ sqrt (2 / π) := fun u ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hh u
  have hdf_lip : ∀ u v, |deriv f u - deriv f v| ≤ 2 * |u - v| := fun u v ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh u v
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P :=
    ((integrable_const |h 0|).add hW_int.norm).mono'
      (hh.continuous.measurable.comp hW_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        have hlip := hh.dist_le_mul (W ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)])
  have hdfW_int : Integrable (fun ω ↦ deriv f (W ω)) P :=
    Integrable.of_bound (hdf_meas.comp hW_meas).aestronglyMeasurable (sqrt (2 / π))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W ω))
  have hξf_int : ∀ i (g : Ω → ℝ), Measurable g → Integrable (fun ω ↦ ξ i ω * f (g ω)) P :=
    fun i g hg ↦ (hξ_int i).norm.mono'
      ((hLD.measurable i).mul (hf_meas.comp hg)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (g ω)))
  have hdiff_int : ∀ i, Integrable (fun ω ↦ ξ i ω * (f (W ω) - f (W ω - η i ω))) P := fun i ↦
    ((hξf_int i W hW_meas).sub
      (hξf_int i _ (hW_meas.sub (hLD.measurable_localDepNeighborhoodSum i)))).congr
      (ae_of_all _ fun _ ↦ (mul_sub _ _ _).symm)
  have hWf_int : Integrable (fun ω ↦ W ω * f (W ω)) P := by
    rw [show (fun ω ↦ W ω * f (W ω)) = fun ω ↦ ∑ i, ξ i ω * f (W ω) from
      funext fun ω ↦ Finset.sum_mul Finset.univ (fun i ↦ ξ i ω) (f (W ω))]
    exact integrable_sum_apply Finset.univ fun i _ ↦ hξf_int i W hW_meas
  have hstein : ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 =
      ∫ ω, deriv f (W ω) ∂P - ∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P := by
    have h1 : ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 =
        ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := by
      calc ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1
          = ∫ ω, (h (W ω) - ∫ z, h z ∂gaussianReal 0 1) ∂P := by
            rw [integral_sub hhW_int (integrable_const _), integral_const]; simp [probReal_univ]
        _ = ∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P := integral_congr_ae (ae_of_all _ fun ω ↦
            (normalSteinOp_normalSteinSol_of_lipschitzWith hh (W ω)).symm)
        _ = ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := integral_sub hdfW_int hWf_int
    rw [h1]; congr 1
    rw [show (fun ω ↦ W ω * f (W ω)) = fun ω ↦ ∑ i, ξ i ω * f (W ω) from
        funext fun ω ↦ Finset.sum_mul Finset.univ (fun i ↦ ξ i ω) (f (W ω)),
      integral_finsetSum Finset.univ fun i _ ↦ hξf_int i W hW_meas]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi_meas : Measurable (fun ω ↦ W ω - η i ω) :=
      hW_meas.sub (hLD.measurable_localDepNeighborhoodSum i)
    have hzero : ∫ ω, ξ i ω * f (W ω - η i ω) ∂P = 0 := by
      have hmul :=
        ((hLD.indepFun_sub i).comp measurable_id hf_meas).integral_fun_mul_eq_mul_integral
          (hLD.measurable i).aestronglyMeasurable (hf_meas.comp hWi_meas).aestronglyMeasurable
      simpa only [Function.comp_apply, id_eq, hm i, zero_mul] using hmul
    rw [show (fun ω ↦ ξ i ω * (f (W ω) - f (W ω - η i ω))) =
        fun ω ↦ ξ i ω * f (W ω) - ξ i ω * f (W ω - η i ω) from funext fun _ ↦ mul_sub _ _ _,
      integral_sub (hξf_int i W hW_meas) (hξf_int i _ hWi_meas), hzero, sub_zero]
  let U : Ω → ℝ := fun ω ↦ ∑ i, (ξ i ω * η i ω - ∫ ω', ξ i ω' * η i ω' ∂P)
  have hU_int : Integrable U P :=
    integrable_sum_apply Finset.univ fun i _ ↦ (hξη_int i).sub (integrable_const _)
  have hdfU_int : Integrable (fun ω ↦ deriv f (W ω) * U ω) P :=
    (hU_int.norm.const_mul (sqrt (2 / π))).mono'
      ((hdf_meas.comp hW_meas).aestronglyMeasurable.mul hU_int.1) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω)) (abs_nonneg _))
  have hξηdf_int : ∀ i, Integrable (fun ω ↦ ξ i ω * η i ω * deriv f (W ω)) P := fun i ↦
    ((hξη_int i).norm.const_mul (sqrt (2 / π))).mono'
      (((hLD.measurable i).mul (hLD.measurable_localDepNeighborhoodSum i)).mul
        (hdf_meas.comp hW_meas)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (sqrt (2 / π))]
        exact mul_le_mul_of_nonneg_left (hdf_bdd (W ω)) (abs_nonneg _))
  let R : ι → Ω → ℝ := fun i ω ↦ ξ i ω * ((f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω))
  have hR_pt : ∀ i ω, |R i ω| ≤ |ξ i ω * η i ω ^ 2| := fun i ω ↦ by
    have ht := abs_sub_sub_mul_deriv_le_mul_sq hf_c1 hdf_lip (W ω) (W ω - η i ω)
    have hrem : |(f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω)| ≤ η i ω ^ 2 := by
      rw [show f (W ω - η i ω) - f (W ω) - (W ω - η i ω - W ω) * deriv f (W ω) =
          -((f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω)) by ring, abs_neg,
        show (W ω - η i ω - W ω) ^ 2 = η i ω ^ 2 by ring] at ht; linarith
    dsimp only [R]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (η i ω))]
    exact mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
  have hR_int : ∀ i, Integrable (R i) P := fun i ↦ ((hdiff_int i).sub (hξηdf_int i)).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, R]; ring)
  have hdecomp : ∫ ω, deriv f (W ω) ∂P - ∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P =
      -(∫ ω, deriv f (W ω) * U ω ∂P) - ∑ i, ∫ ω, R i ω ∂P := by
    have h1 : ∫ ω, deriv f (W ω) * U ω ∂P =
        (∑ i, ∫ ω, ξ i ω * η i ω * deriv f (W ω) ∂P) - ∫ ω, deriv f (W ω) ∂P := by
      have hU_eq : (fun ω ↦ deriv f (W ω) * U ω) =
          fun ω ↦ (∑ i, ξ i ω * η i ω * deriv f (W ω)) - deriv f (W ω) := funext fun ω ↦ by
        dsimp only [U]; rw [Finset.sum_sub_distrib, hsum_mean, ← Finset.sum_mul]; ring
      rw [hU_eq, integral_sub (integrable_sum_apply Finset.univ fun i _ ↦ hξηdf_int i) hdfW_int,
        integral_finsetSum Finset.univ fun i _ ↦ hξηdf_int i]
    have h2 : ∑ i, ∫ ω, R i ω ∂P = (∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P) -
        ∑ i, ∫ ω, ξ i ω * η i ω * deriv f (W ω) ∂P := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_sub (hdiff_int i) (hξηdf_int i)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, R]; ring)
    linarith
  rw [hstein, hdecomp]
  have hb1 : |-(∫ ω, deriv f (W ω) * U ω ∂P)| ≤ sqrt (2 / π) * ∫ ω, |U ω| ∂P := by
    rw [abs_neg]; exact (abs_integral_le_integral_abs.trans (integral_mono hdfU_int.abs
      (hU_int.abs.const_mul _) fun ω ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω))
          (abs_nonneg _))).trans_eq (integral_const_mul _ _)
  have hb2 : |∑ i, ∫ ω, R i ω ∂P| ≤ ∑ i, ∫ ω, |ξ i ω * η i ω ^ 2| ∂P :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      abs_integral_le_integral_abs.trans (integral_mono (hR_int i).abs (hξη2_int i) (hR_pt i))
  exact (abs_sub _ _).trans (add_le_add hb1 hb2)

/-- **Chen–Goldstein–Shao Local-Dependence `1`-Wasserstein Bound (Variance Form)**: under
`MemLp (ξ i) 4 P`, Cauchy–Schwarz bounds the `L¹` quadratic-variation term via `variance`. -/
theorem wassersteinEDist_one_localDependence_variance_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {A : ι → Finset ι}
    (hLD : IsLocalDependencyNeighborhood P ξ A) (h4 : ∀ i, MemLp (ξ i) 4 P)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        sqrt (variance (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum A ξ i ω) P) +
        ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum A ξ i ω ^ 2| ∂P) := by
  refine (wassersteinEDist_one_localDependence_l1_le hLD
    (fun i ↦ (h4 i).mono_exponent (by norm_num)) hm hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  let η : ι → Ω → ℝ := localDepNeighborhoodSum A ξ
  have hprod2 : ∀ i, MemLp (fun ω ↦ ξ i ω * η i ω) 2 P := fun i ↦
    memLp_two_mul_of_memLp_four (h4 i) (memLp_sum_apply (A i) fun j _ ↦ h4 j)
  let Z : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω * η i ω
  have hZ2 : MemLp Z 2 P := memLp_sum_apply Finset.univ fun i _ ↦ hprod2 i
  have hZ_mean : ∫ ω', Z ω' ∂P = ∑ i, ∫ ω', ξ i ω' * η i ω' ∂P :=
    integral_finsetSum Finset.univ fun i _ ↦ (hprod2 i).integrable one_le_two
  rw [show (fun ω ↦ |∑ i, (ξ i ω * η i ω - ∫ ω', ξ i ω' * η i ω' ∂P)|) =
      fun ω ↦ |Z ω - ∫ ω', Z ω' ∂P| from
      funext fun _ ↦ by simp only [Z, Finset.sum_sub_distrib, hZ_mean]]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (integral_abs_sub_integral_le_sqrt_variance hZ2) (sqrt_nonneg _))
    le_rfl

/-- Bounded-summand specialization of `wassersteinEDist_one_localDependence_l1_le`. -/
theorem wassersteinEDist_one_localDependence_l1_le_of_bdd {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {A : ι → Finset ι}
    (hLD : IsLocalDependencyNeighborhood P ξ A) (hbdd : ∀ i, ∃ B, ∀ ω, |ξ i ω| ≤ B)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        (∫ ω, |∑ i, (ξ i ω * localDepNeighborhoodSum A ξ i ω -
          ∫ ω', ξ i ω' * localDepNeighborhoodSum A ξ i ω' ∂P)| ∂P) +
        ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum A ξ i ω ^ 2| ∂P) :=
  wassersteinEDist_one_localDependence_l1_le hLD
    (fun i ↦ let ⟨B, hB⟩ := hbdd i; MemLp.of_bound (hLD.measurable i).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)) hm hvar

/-- Bounded-summand specialization of `wassersteinEDist_one_localDependence_variance_le`. -/
theorem wassersteinEDist_one_localDependence_variance_le_of_bdd {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {A : ι → Finset ι}
    (hLD : IsLocalDependencyNeighborhood P ξ A) (hbdd : ∀ i, ∃ B, ∀ ω, |ξ i ω| ≤ B)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
        sqrt (variance (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum A ξ i ω) P) +
        ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum A ξ i ω ^ 2| ∂P) :=
  wassersteinEDist_one_localDependence_variance_le hLD
    (fun i ↦ let ⟨B, hB⟩ := hbdd i; MemLp.of_bound (hLD.measurable i).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)) hm hvar

/-- Singleton-neighborhood specialization (`A i = {i}`) for mutually independent summands. -/
theorem wassersteinEDist_one_singleton_localDependence_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun ξ P) (hmeas : ∀ i, Measurable (ξ i)) (h3 : ∀ i, MemLp (ξ i) 3 P)
    (hm : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) * (∫ ω, |∑ i, (ξ i ω ^ 2 - ∫ ω', ξ i ω' ^ 2 ∂P)| ∂P) +
        ∑ i, ∫ ω, |ξ i ω| ^ 3 ∂P) := by
  refine (wassersteinEDist_one_localDependence_l1_le
    (isLocalDependencyNeighborhood_singleton_of_iIndepFun hindep hmeas) h3 hm hvar).trans_eq ?_
  have hcube : ∀ i ω, |ξ i ω * ξ i ω ^ 2| = |ξ i ω| ^ 3 := fun i ω ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ξ i ω)), ← sq_abs]; ring
  simp only [localDepNeighborhoodSum_singleton, ← sq, hcube]

/-- Quantitative `1`-Wasserstein rate `(√|ι|)⁻¹` for standardized sums of mutually independent
centered unit-modulus (Rademacher) random variables `|ε i ω| = 1`. -/
theorem wassersteinEDist_one_sum_div_sqrt_card_le_of_abs_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ι → Ω → ℝ}
    (hindep : iIndepFun ε P) (hmeas : ∀ i, Measurable (ε i))
    (hm : ∀ i, ∫ ω, ε i ω ∂P = 0) (habs : ∀ i ω, |ε i ω| = 1) :
    TauCeti.wassersteinEDist 1
        (P.map (fun ω ↦ (∑ i, ε i ω) / sqrt (Fintype.card ι))) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((sqrt (Fintype.card ι))⁻¹) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < sqrt n := sqrt_pos.mpr hn_pos
  let ξ : ι → Ω → ℝ := fun i ω ↦ ε i ω / sqrt n
  have hξ_indep : iIndepFun ξ P := hindep.comp (fun _ x ↦ x / sqrt n) (fun _ ↦ by fun_prop)
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ (hmeas i).div_const _
  have hξ_sq : ∀ i ω, ξ i ω ^ 2 = n⁻¹ := fun i ω ↦ by
    dsimp only [ξ]; rw [div_pow, ← sq_abs (ε i ω), habs i ω, one_pow, sq_sqrt hn_pos.le, one_div]
  have hξ_3 : ∀ i, MemLp (ξ i) 3 P := fun i ↦
    MemLp.of_bound (hξ_meas i).aestronglyMeasurable (sqrt n)⁻¹ (ae_of_all _ fun ω ↦ by
      dsimp only [ξ]; rw [Real.norm_eq_abs, abs_div, habs i ω, abs_of_pos hsqrt_pos, one_div])
  have hξ_m : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by dsimp only [ξ]; rw [integral_div, hm i, zero_div]
  have hLD := isLocalDependencyNeighborhood_singleton_of_iIndepFun hξ_indep hξ_meas
  have hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1 := by
    rw [integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum hLD
      (fun i ↦ (hξ_3 i).mono_exponent (by norm_num)) hξ_m]
    simp only [localDepNeighborhoodSum_singleton, ← sq, hξ_sq, integral_const, probReal_univ,
      one_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  rw [show (fun ω ↦ (∑ i, ε i ω) / sqrt n) = fun ω ↦ ∑ i, ξ i ω from
    funext fun ω ↦ Finset.sum_div Finset.univ (fun i ↦ ε i ω) (sqrt n)]
  refine (wassersteinEDist_one_singleton_localDependence_le hξ_indep hξ_meas hξ_3 hξ_m
    hvar).trans_eq ?_
  congr 1
  have hterm1 : (∫ ω, |∑ i, (ξ i ω ^ 2 - ∫ ω', ξ i ω' ^ 2 ∂P)| ∂P) = 0 := by simp [hξ_sq]
  have hpt : ∀ i ω, |ξ i ω| ^ 3 = (n * sqrt n)⁻¹ := fun i ω ↦ by
    dsimp only [ξ]; rw [abs_div, habs i ω, abs_of_pos hsqrt_pos, div_pow, one_pow]
    rw [show (sqrt n) ^ 3 = (sqrt n) ^ 2 * sqrt n by ring, sq_sqrt hn_pos.le, one_div]
  rw [hterm1, mul_zero, zero_add]
  simp only [hpt, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change n * (n * sqrt n)⁻¹ = (sqrt n)⁻¹; field_simp [hn_pos.ne', hsqrt_pos.ne']

/-- Concrete intended-domain non-vacuity witness on the fair coin-flip product space
`Fin n → Bool` (`n ≠ 0`) achieving `W₁(Law(∑ i, ξ i), N(0, 1)) ≤ (√n)⁻¹`. -/
theorem exists_rademacher_localDependence_witness (n : ℕ) [NeZero n] :
    ∃ (P : Measure (Fin n → Bool)) (ξ : Fin n → (Fin n → Bool) → ℝ),
      IsProbabilityMeasure P ∧ IsLocalDependencyNeighborhood P ξ (fun i ↦ {i}) ∧
        (∀ i, ∫ ω, ξ i ω ∂P = 0) ∧ (∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1) ∧
        TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
          ENNReal.ofReal ((sqrt n)⁻¹) := by
  let μ₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have _ : IsProbabilityMeasure μ₀ := ⟨by
    rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul,
      Pi.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ μ₀)
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsgn_mean_μ₀ : ∫ b, sgn b ∂μ₀ = 0 := by
    rw [integral_fintype Integrable.of_finite]; simp [μ₀, sgn, measureReal_def]
  let ε : Fin n → (Fin n → Bool) → ℝ := fun i ω ↦ sgn (ω i)
  have hε_meas : ∀ i, Measurable (ε i) := fun i ↦ measurable_of_finite (ε i)
  have hε_indep : iIndepFun ε P :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ₀) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ sgn) (fun _ ↦ measurable_of_finite sgn)
  have hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0 := fun i ↦ by
    have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).map_eq
    have hi := hsgn_mean_μ₀
    rwa [← hmp, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite sgn).aestronglyMeasurable] at hi
  have hε_abs : ∀ i ω, |ε i ω| = 1 := fun i ω ↦ by dsimp only [ε, sgn]; cases ω i <;> norm_num
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let ξ : Fin n → (Fin n → Bool) → ℝ := fun i ω ↦ ε i ω / sqrt n
  have hξ_indep : iIndepFun ξ P := hε_indep.comp (fun _ x ↦ x / sqrt n) (fun _ ↦ by fun_prop)
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ (hε_meas i).div_const _
  have hLD := isLocalDependencyNeighborhood_singleton_of_iIndepFun hξ_indep hξ_meas
  have hξ_m : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i ↦ by
    dsimp only [ξ]; rw [integral_div, hε_mean i, zero_div]
  have hξ_2 : ∀ i, MemLp (ξ i) 2 P := fun i ↦
    MemLp.of_bound (hξ_meas i).aestronglyMeasurable (sqrt n)⁻¹ (ae_of_all _ fun ω ↦ by
      dsimp only [ξ]
      rw [Real.norm_eq_abs, abs_div, hε_abs i ω, abs_of_pos (sqrt_pos.mpr hn_pos), one_div])
  have hvar : ∫ ω, (∑ i, ξ i ω) ^ 2 ∂P = 1 := by
    rw [integral_sq_sum_eq_sum_integral_mul_localDepNeighborhoodSum hLD hξ_2 hξ_m]
    have hsq : ∀ i ω, ξ i ω * ξ i ω = (n : ℝ)⁻¹ := fun i ω ↦ by
      have h1 : ε i ω * ε i ω = 1 := by dsimp only [ε, sgn]; cases ω i <;> norm_num
      dsimp only [ξ]; rw [div_mul_div_comm, h1, ← sq, sq_sqrt hn_pos.le, one_div]
    simp only [localDepNeighborhoodSum_singleton, hsq, integral_const, probReal_univ, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hw := wassersteinEDist_one_sum_div_sqrt_card_le_of_abs_eq_one hε_indep hε_meas hε_mean hε_abs
  rw [Fintype.card_fin] at hw
  have hsum_eq : (fun ω ↦ ∑ i, ξ i ω) = fun ω ↦ (∑ i, ε i ω) / sqrt n :=
    funext fun ω ↦ (Finset.sum_div Finset.univ (fun i ↦ ε i ω) (sqrt n)).symm
  exact ⟨P, ξ, inferInstance, hLD, hξ_m, hvar, hsum_eq ▸ hw⟩

end LocalDependenceWasserstein

/-! ### 3. Gaussian Kolmogorov–Wasserstein Smoothing Inequalities -/

section KolmogorovWasserstein

private def smoothingRamp (a ε u : ℝ) : ℝ := max 0 (min ε (a + ε - u))

private lemma lipschitzWith_smoothingRamp (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzWith 1 (smoothingRamp a ε) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, smoothingRamp, max_def, min_def]
  split_ifs <;> simp only [abs_le] <;>
    exact ⟨by linarith [le_abs_self (u - v), neg_abs_le (u - v)],
      by linarith [le_abs_self (u - v), neg_abs_le (u - v)]⟩

private lemma integrable_smoothingRamp (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : Integrable (smoothingRamp a ε) μ :=
  Integrable.of_bound (lipschitzWith_smoothingRamp a hε).continuous.aestronglyMeasurable ε
    (ae_of_all _ fun u ↦ by
      dsimp only [smoothingRamp]; rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le hε (min_le_left _ _))

private lemma indicator_Iic_le_smoothingRamp (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    (Iic a).indicator (fun _ ↦ ε) u ≤ smoothingRamp a ε u := by
  by_cases hu : u ≤ a
  · rw [indicator_of_mem (mem_Iic.mpr hu), smoothingRamp, min_eq_left (by linarith),
      max_eq_right hε]
  · rw [indicator_of_notMem (mem_Iic.not.mpr hu)]; exact le_max_left 0 _

private lemma smoothingRamp_le_indicator_Iio (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (u : ℝ) :
    smoothingRamp a ε u ≤ (Iio (a + ε)).indicator (fun _ ↦ ε) u := by
  by_cases hu : u < a + ε
  · rw [indicator_of_mem (mem_Iio.mpr hu)]; exact max_le hε (min_le_left _ _)
  · rw [indicator_of_notMem (mem_Iio.not.mpr hu), smoothingRamp]
    exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

private lemma abs_cdf_gaussianReal_zero_one_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ (sqrt (2 * π))⁻¹ * |x - y| := by
  let L : ℝ≥0 := ⟨(sqrt (2 * π))⁻¹, by positivity⟩
  have hlip : LipschitzWith L (cdf (gaussianReal 0 1)) :=
    lipschitzWith_of_nnNorm_deriv_le
      (fun u ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).differentiableAt)
      fun u ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).deriv,
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u),
          TauCeti.Probability.gaussianPDFReal_zero_one]
        exact mul_le_of_le_one_right (by positivity)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h := hlip.dist_le_mul x y; rwa [Real.dist_eq, Real.dist_eq] at h

private lemma gaussian_smoothing_step {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cdf μ x - cdf (gaussianReal 0 1) x ≤
        (TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal / ε + (sqrt (2 * π))⁻¹ * ε ∧
      cdf (gaussianReal 0 1) x - μ.real (Iio x) ≤
        (TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal / ε + (sqrt (2 * π))⁻¹ * ε := by
  let γ : Measure ℝ := gaussianReal 0 1; set W : ℝ := (TauCeti.wassersteinEDist 1 μ γ).toReal
  have hkr_pos (a : ℝ) : ∫ u, smoothingRamp a ε u ∂μ - ∫ u, smoothingRamp a ε u ∂γ ≤ W :=
    (ENNReal.ofReal_le_iff_le_toReal hW).mp
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (lipschitzWith_smoothingRamp a hε.le)
        (integrable_smoothingRamp μ a hε.le) (integrable_smoothingRamp γ a hε.le))
  have hkr_neg (a : ℝ) : ∫ u, smoothingRamp a ε u ∂γ - ∫ u, smoothingRamp a ε u ∂μ ≤ W := by
    have h := (ENNReal.ofReal_le_iff_le_toReal hW).mp
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (lipschitzWith_smoothingRamp a hε.le).neg
        (integrable_smoothingRamp μ a hε.le).neg (integrable_smoothingRamp γ a hε.le).neg)
    simp only [Pi.neg_apply, integral_neg] at h; linarith
  have hlo (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : ℝ) :
      ε * cdf ρ a ≤ ∫ u, smoothingRamp a ε u ∂ρ := by
    have h1 := integral_mono ((integrable_const ε).indicator measurableSet_Iic)
      (integrable_smoothingRamp ρ a hε.le) (indicator_Iic_le_smoothingRamp a hε.le)
    rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm, ← cdf_eq_real] at h1
  have hhi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : ℝ) :
      ∫ u, smoothingRamp a ε u ∂ρ ≤ ε * ρ.real (Iio (a + ε)) := by
    have h1 := integral_mono (integrable_smoothingRamp ρ a hε.le)
      ((integrable_const ε).indicator measurableSet_Iio) (smoothingRamp_le_indicator_Iio a hε.le)
    rwa [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_comm] at h1
  refine ⟨?_, ?_⟩
  · have hγ_le : γ.real (Iio (x + ε)) ≤ cdf γ (x + ε) := by
      rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self
    have hlip := (le_abs_self _).trans (abs_cdf_gaussianReal_zero_one_sub_le (x + ε) x)
    rw [add_sub_cancel_left, abs_of_pos hε] at hlip
    have hcomb : ε * (cdf μ x - cdf γ x) ≤ W + (sqrt (2 * π))⁻¹ * ε ^ 2 := by
      nlinarith [hlo μ x, hkr_pos x, hhi γ x, mul_le_mul_of_nonneg_left hγ_le hε.le,
        mul_le_mul_of_nonneg_left hlip hε.le]
    rw [show W / ε + (sqrt (2 * π))⁻¹ * ε = (W + (sqrt (2 * π))⁻¹ * ε ^ 2) / ε by
      field_simp [hε.ne']]
    exact (le_div_iff₀ hε).mpr (by linarith)
  · have hhi' : ∫ u, smoothingRamp (x - ε) ε u ∂μ ≤ ε * μ.real (Iio x) := by
      simpa only [sub_add_cancel] using hhi μ (x - ε)
    have hlip := (le_abs_self _).trans (abs_cdf_gaussianReal_zero_one_sub_le x (x - ε))
    rw [sub_sub_cancel, abs_of_pos hε] at hlip
    have hcomb : ε * (cdf γ x - μ.real (Iio x)) ≤ W + (sqrt (2 * π))⁻¹ * ε ^ 2 := by
      nlinarith [hlo γ (x - ε), hkr_neg (x - ε), hhi', mul_le_mul_of_nonneg_left hlip hε.le]
    rw [show W / ε + (sqrt (2 * π))⁻¹ * ε = (W + (sqrt (2 * π))⁻¹ * ε ^ 2) / ε by
      field_simp [hε.ne']]
    exact (le_div_iff₀ hε).mpr (by linarith)

private lemma gaussian_smoothing_opt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
        (2 / sqrt (sqrt (2 * π))) *
          sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) ∧
      |μ.real (Iio x) - cdf (gaussianReal 0 1) x| ≤
        (2 / sqrt (sqrt (2 * π))) *
          sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) := by
  let γ : Measure ℝ := gaussianReal 0 1; set W : ℝ := (TauCeti.wassersteinEDist 1 μ γ).toReal
  have hIio_le : μ.real (Iio x) ≤ cdf μ x := by
    rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self
  have hboth_eps : ∀ ε > 0, |cdf μ x - cdf γ x| ≤ W / ε + (sqrt (2 * π))⁻¹ * ε ∧
      |μ.real (Iio x) - cdf γ x| ≤ W / ε + (sqrt (2 * π))⁻¹ * ε := fun ε hε ↦ by
    obtain ⟨h1, h2⟩ := gaussian_smoothing_step hW x hε
    exact ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ W) with hW0 | hW_pos
  · change 0 = W at hW0; rw [← hW0, sqrt_zero, mul_zero]
    have hzero : ∀ a : ℝ, (∀ ε > 0, a ≤ 0 / ε + (sqrt (2 * π))⁻¹ * ε) → a ≤ 0 := fun a ha ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hc_pos : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
      have h := ha (δ * sqrt (2 * π)) (mul_pos hδ hc_pos)
      rw [zero_div, zero_add] at h
      have h1 : (sqrt (2 * π))⁻¹ * (δ * sqrt (2 * π)) = δ := by field_simp [hc_pos.ne']
      linarith
    exact ⟨hzero _ fun ε hε ↦ by have h := (hboth_eps ε hε).1; rwa [← hW0] at h,
      hzero _ fun ε hε ↦ by have h := (hboth_eps ε hε).2; rwa [← hW0] at h⟩
  · set c : ℝ := sqrt (sqrt (2 * π))
    have hs2pi : 0 < sqrt (2 * π) := sqrt_pos.mpr (by positivity)
    have hc_pos : 0 < c := sqrt_pos.mpr hs2pi
    have hc_sq : c ^ 2 = sqrt (2 * π) := sq_sqrt hs2pi.le
    have hsW_pos : 0 < sqrt W := sqrt_pos.mpr hW_pos
    have hW_sq : (sqrt W) ^ 2 = W := sq_sqrt hW_pos.le
    obtain ⟨hb1, hb2⟩ := hboth_eps (c * sqrt W) (mul_pos hc_pos hsW_pos)
    have hval : W / (c * sqrt W) + (sqrt (2 * π))⁻¹ * (c * sqrt W) = (2 / c) * sqrt W := by
      nth_rw 1 [← hW_sq]; rw [← hc_sq]; field_simp [hc_pos.ne', hsW_pos.ne']; ring
    exact ⟨hb1.trans_eq hval, hb2.trans_eq hval⟩

private lemma two_div_sqrt_sqrt_two_pi_le_two : 2 / sqrt (sqrt (2 * π)) ≤ 2 :=
  div_le_self zero_le_two <| Real.one_le_sqrt.mpr <|
    Real.one_le_sqrt.mpr (by linarith [pi_gt_three])

/-- **Sharp Gaussian Kolmogorov–Wasserstein Pointwise CDF Bound**. -/
theorem abs_cdf_sub_gaussianReal_zero_one_le_mul_sqrt_wasserstein {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      (2 / sqrt (sqrt (2 * π))) * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  (gaussian_smoothing_opt hW x).1

/-- **Gaussian Kolmogorov–Wasserstein Pointwise CDF Bound** (`≤ 2 * √W₁`). -/
theorem abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) :
    |cdf μ x - cdf (gaussianReal 0 1) x| ≤
      2 * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  (abs_cdf_sub_gaussianReal_zero_one_le_mul_sqrt_wasserstein hW x).trans
    (mul_le_mul_of_nonneg_right two_div_sqrt_sqrt_two_pi_le_two (sqrt_nonneg _))

/-- **Sharp Gaussian Kolmogorov–Wasserstein Uniform Distance Bound**. -/
theorem kolmogorovSmirnovDist_gaussianReal_zero_one_le_sharp {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤
      (2 / sqrt (sqrt (2 * π))) * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  kolmogorovSmirnovDist_le_iff.mpr (abs_cdf_sub_gaussianReal_zero_one_le_mul_sqrt_wasserstein hW)

/-- **Gaussian Kolmogorov–Wasserstein Uniform Distance Bound** (`≤ 2 * √W₁`). -/
theorem kolmogorovSmirnovDist_gaussianReal_zero_one_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤
      2 * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  kolmogorovSmirnovDist_le_iff.mpr
    (abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hW)

private lemma sqrt_toReal_wasserstein_le_of_le_ofReal {μ : Measure ℝ} {δ : ℝ}
    (hw : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≤ ENNReal.ofReal δ) :
    sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) ≤ sqrt δ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · have hw0 : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) = 0 :=
      nonpos_iff_eq_zero.mp (hw.trans_eq (ENNReal.ofReal_eq_zero.mpr hδ))
    rw [hw0, ENNReal.toReal_zero, sqrt_zero, sqrt_eq_zero_of_nonpos hδ]
  · exact sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hδ.le hw)

/-- Upper-bound specialization of `kolmogorovSmirnovDist_gaussianReal_zero_one_le` from
`W₁(μ, N(0, 1)) ≤ ENNReal.ofReal δ`. -/
theorem kolmogorovSmirnovDist_gaussianReal_zero_one_le_of_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {δ : ℝ}
    (hw : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≤ ENNReal.ofReal δ) :
    kolmogorovSmirnovDist μ (gaussianReal 0 1) ≤ 2 * sqrt δ :=
  (kolmogorovSmirnovDist_gaussianReal_zero_one_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)).trans
    (mul_le_mul_of_nonneg_left (sqrt_toReal_wasserstein_le_of_le_ofReal hw) zero_le_two)

/-- **Sharp Strict-Tail Gaussian Kolmogorov–Wasserstein Bound** on `μ.real (Set.Iio x)`. -/
theorem abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le_sharp {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) :
    |μ.real (Iio x) - cdf (gaussianReal 0 1) x| ≤
      (2 / sqrt (sqrt (2 * π))) * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  (gaussian_smoothing_opt hW x).2

/-- **Strict-Tail Gaussian Kolmogorov–Wasserstein Bound** (`≤ 2 * √W₁`). -/
theorem abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (x : ℝ) :
    |μ.real (Iio x) - cdf (gaussianReal 0 1) x| ≤
      2 * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) :=
  (abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le_sharp hW x).trans
    (mul_le_mul_of_nonneg_right two_div_sqrt_sqrt_two_pi_le_two (sqrt_nonneg _))

/-- **Two-Sided Rejection Probability Lower Bound (`W₁ ≠ ⊤` Form)** for thresholds `x ≤ y`. -/
theorem measureReal_lt_or_gt_ge_of_wassersteinEDist_one_ne_top {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hW : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤)
    {x y : ℝ} (hxy : x ≤ y) :
    1 - cdf (gaussianReal 0 1) y + cdf (gaussianReal 0 1) x -
        4 * sqrt ((TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal) ≤
      μ.real {u | u < x ∨ y < u} := by
  have hset : {u : ℝ | u < x ∨ y < u} = Iio x ∪ Ioi y := rfl
  have hdisj : Disjoint (Iio x) (Ioi y) :=
    Set.disjoint_left.mpr fun _ (hux : _ < x) (hyu : y < _) ↦ by linarith
  have hcompl : μ.real (Iic y) + μ.real (Ioi y) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ y) (h2 : y < _) ↦
      not_lt_of_ge h1 h2) measurableSet_Ioi, Iic_union_Ioi, probReal_univ]
  have hunion : μ.real {u | u < x ∨ y < u} = μ.real (Iio x) + (1 - cdf μ y) := by
    rw [hset, measureReal_union hdisj measurableSet_Ioi, cdf_eq_real]; linarith
  have h1 := (abs_le.mp (abs_measureReal_Iio_sub_cdf_gaussianReal_zero_one_le hW x)).1
  have h2 := (abs_le.mp (abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hW y)).2
  linarith

/-- **Two-Sided Rejection Probability Lower Bound (`W₁ ≤ ENNReal.ofReal δ` Form)**. -/
theorem measureReal_lt_or_gt_ge_of_wassersteinEDist_one_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {δ : ℝ}
    (hw : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≤ ENNReal.ofReal δ)
    {x y : ℝ} (hxy : x ≤ y) :
    1 - cdf (gaussianReal 0 1) y + cdf (gaussianReal 0 1) x - 4 * sqrt δ ≤
      μ.real {u | u < x ∨ y < u} := by
  have hmain := measureReal_lt_or_gt_ge_of_wassersteinEDist_one_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hxy
  linarith [sqrt_toReal_wasserstein_le_of_le_ofReal hw]

end KolmogorovWasserstein

end ProbabilityTheory

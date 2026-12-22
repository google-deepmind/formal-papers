module

public import PaperLib.Analysis.QuantitativeRectifiability.AhlforsRegular
public import PaperLib.Analysis.QuantitativeRectifiability.CalderonZygmundKernel
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Off-Set Layer Potentials, Vector Riesz Square Functions, and Littlewood–Paley Estimates

This module develops scalar and vector off-set layer potentials, Carleson/tent-space $L^2$ gradient
square-function bounds on $E^c$, and discrete David–Semmes Littlewood–Paley wavelet square-function
bounds on $L^2(\mathcal{H}^d \llcorner_E)$:

1. **Layer potentials and square-function predicates**: `MeasureTheory.scalarLayerPotential`,
   `MeasureTheory.SatisfiesOffSetSquareFunctionBound`, `MeasureTheory.vectorRieszLayerPotential`,
   `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound`,
   `MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound`, and wavelet $L^2$ integrability
   (`MeasureTheory.IsADRegularSet.integrableOn_dyadicScaledKernel_mul`).
2. **Codimension-one regularity and coordinate Riesz equivalence**: off-set power-decay $L^2$
   membership (`MeasureTheory.IsADRegularSet.memLp_norm_sub_rpow_neg`), integrability and Fréchet
   differentiation (`MeasureTheory.IsADRegularSet.hasFDerivAt_scalarLayerPotential`), pure-integral
   criteria, and equivalence between vector and coordinate Riesz bounds
   (`MeasureTheory.IsADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord`).
3. **Zero-dimensional harmonic analysis and codimension-two counterexample**: unconditional $0$-ADR
   Littlewood–Paley bounds in $\mathbb{R}^m$ vs. failure on $\mathbb{R}^{m+1}$, local constancy and
   off-set Riesz bounds on $0$-ADR subsets of $\mathbb{R}^1$, and logarithmic divergence failure of
   scalar and vector $0$-dimensional Riesz bounds for $\{0\} \subseteq \mathbb{R}^2$.

## Main declarations
* `MeasureTheory.scalarLayerPotential`, `MeasureTheory.SatisfiesOffSetSquareFunctionBound`,
  `MeasureTheory.vectorRieszLayerPotential`, `MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound`,
  `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound`
* `MeasureTheory.IsADRegularSet.memLp_norm_sub_rpow_neg`,
  `MeasureTheory.IsADRegularSet.hasFDerivAt_scalarLayerPotential`,
  `MeasureTheory.IsADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord`
* `MeasureTheory.IsADRegularSetWith.satisfiesDiscreteLittlewoodPaleyBound_zero`,
  `MeasureTheory.not_satisfiesDiscreteLittlewoodPaleyBound_zero_univ`,
  `MeasureTheory.IsADRegularSet.eventuallyEq_scalarLayerPotential_zero`,
  `MeasureTheory.IsADRegularSet.isLocallyConstant_scalarLayerPotential_zero`,
  `MeasureTheory.IsADRegularSet.hasFDerivAt_scalarLayerPotential_zero`,
  `MeasureTheory.not_satisfiesOffSetSquareFunctionBound_zero_singleton_plane`,
  `MeasureTheory.not_satisfiesVectorRieszSquareFunctionBound_zero_singleton_plane`
-/

@[expose] public section
open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

private lemma setIntegral_hausdorffMeasure_zero_finset {m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (F : Finset (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → V) :
    ∫ y in (F : Set (EuclideanSpace ℝ (Fin m))), g y ∂μH[(0 : ℕ)] = ∑ y ∈ F, g y := by
  rw [hausdorffMeasure_zero_restrict_finset F, integral_finsetSum_measure]
  exacts [Finset.sum_congr rfl fun a _ ↦ integral_dirac g a,
    fun _ _ ↦ integrable_dirac eNorm_lt_top]

private lemma setLIntegral_hausdorffMeasure_zero_finset {m : ℕ}
    (F : Finset (EuclideanSpace ℝ (Fin m))) (g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ y in (F : Set (EuclideanSpace ℝ (Fin m))), g y ∂μH[(0 : ℕ)] = ∑ y ∈ F, g y := by
  rw [hausdorffMeasure_zero_restrict_finset F, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun a _ ↦ lintegral_dirac a g
/-! ### Layer potentials, off-set square functions, and discrete Littlewood–Paley bounds -/
section LayerPotentialDefs
variable {m : ℕ}
/-- Scalar layer potential $\mathcal{S}_{d,K,E} f(x) = \int_E K(x - y) f(y) d\mathcal{H}^d(y)$. -/
noncomputable def scalarLayerPotential (d : ℕ) (K : EuclideanSpace ℝ (Fin m) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := ∫ y in E, K (x - y) * f y ∂μH[d]
section ScalarBasic
variable {d : ℕ} (K : EuclideanSpace ℝ (Fin m) → ℝ)
/-- Definitional evaluation formula for `MeasureTheory.scalarLayerPotential`. -/
@[simp, grind =] theorem scalarLayerPotential_apply (E : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    scalarLayerPotential d K E f x = ∫ y in E, K (x - y) * f y ∂μH[d] := rfl

/-- The scalar layer potential over the empty set vanishes identically. -/
@[simp high] theorem scalarLayerPotential_empty (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : scalarLayerPotential d K ∅ f x = 0 := by simp

/-- The scalar layer potential of the zero density vanishes identically. -/
@[simp high] theorem scalarLayerPotential_zero (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) : scalarLayerPotential d K E 0 x = 0 := by simp
end ScalarBasic
/-- On a singleton $\{p\}$ at $d = 0$, $\mathcal{S}_{0,K,\{p\}} f(x) = K(x - p) f(p)$. -/
theorem scalarLayerPotential_zero_singleton (K : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : scalarLayerPotential 0 K {p} f x = K (x - p) * f p := by
  have h := setIntegral_hausdorffMeasure_zero_finset {p} (fun y ↦ K (x - y) * f y)
  rwa [Finset.coe_singleton, Finset.sum_singleton] at h

/-- Off-set $L^2$ gradient square-function bound for $\mathcal{S}_{d,K,E}$. -/
def SatisfiesOffSetSquareFunctionBound (d : ℕ) (K : EuclideanSpace ℝ (Fin m) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  E.Nonempty ∧ ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
    (∀ x ∈ Eᶜ, DifferentiableAt ℝ (scalarLayerPotential d K E f) x) ∧
    (∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E ^ ((2 : ℝ) - (m : ℝ) + (d : ℝ)) *
        ‖fderiv ℝ (scalarLayerPotential d K E f) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d])

/-- Definitional characterization of `MeasureTheory.SatisfiesOffSetSquareFunctionBound`. -/
@[simp, grind =] theorem satisfiesOffSetSquareFunctionBound_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin m) → ℝ} {E : Set (EuclideanSpace ℝ (Fin m))} :
    SatisfiesOffSetSquareFunctionBound d K E ↔ E.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
        (∀ x ∈ Eᶜ, DifferentiableAt ℝ (scalarLayerPotential d K E f) x) ∧
        (∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E ^ ((2 : ℝ) - (m : ℝ) + (d : ℝ)) *
            ‖fderiv ℝ (scalarLayerPotential d K E f) x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d]) := Iff.rfl

/-- Any set satisfying `MeasureTheory.SatisfiesOffSetSquareFunctionBound` is nonempty. -/
theorem SatisfiesOffSetSquareFunctionBound.nonempty {d : ℕ} {K : EuclideanSpace ℝ (Fin m) → ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (h : SatisfiesOffSetSquareFunctionBound d K E) :
    E.Nonempty := h.1

/-- Vector Riesz layer potential $\mathcal{R}_{d,E} f(x)$ on $\mathbb{R}^m$. -/
noncomputable def vectorRieszLayerPotential (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∫ y in E, f y • rieszLayerKernel d (x - y) ∂μH[d]
section VectorBasic
variable {d : ℕ}
/-- Definitional evaluation formula for `MeasureTheory.vectorRieszLayerPotential`. -/
@[simp, grind =] theorem vectorRieszLayerPotential_apply (E : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    vectorRieszLayerPotential d E f x = ∫ y in E, f y • rieszLayerKernel d (x - y) ∂μH[d] := rfl

/-- The vector Riesz layer potential over the empty set vanishes identically. -/
@[simp high] theorem vectorRieszLayerPotential_empty (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : vectorRieszLayerPotential d ∅ f x = 0 := by simp

/-- The vector Riesz layer potential of the zero density vanishes identically. -/
@[simp high] theorem vectorRieszLayerPotential_zero (E : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) : vectorRieszLayerPotential d E 0 x = 0 := by simp
end VectorBasic
/-- On a singleton $\{p\}$ at $d = 0$, $\mathcal{R}_{0,\{p\}} f(x) = f(p) \mathcal{K}_0(x - p)$. -/
theorem vectorRieszLayerPotential_zero_singleton (p : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    vectorRieszLayerPotential 0 {p} f x = f p • rieszLayerKernel 0 (x - p) := by
  have h := setIntegral_hausdorffMeasure_zero_finset {p} (fun y ↦ f y • rieszLayerKernel 0 (x - y))
  rwa [Finset.coe_singleton, Finset.sum_singleton] at h

/-- Off-set $L^2$ gradient square-function bound for $\mathcal{R}_{d,E}$. -/
def SatisfiesVectorRieszSquareFunctionBound (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  E.Nonempty ∧ ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
    (∀ x ∈ Eᶜ, DifferentiableAt ℝ (vectorRieszLayerPotential d E f) x) ∧
    (∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E ^ ((2 : ℝ) - (m : ℝ) + (d : ℝ)) *
        ‖fderiv ℝ (vectorRieszLayerPotential d E f) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d])

/-- Definitional characterization of `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound`. -/
@[simp, grind =] theorem satisfiesVectorRieszSquareFunctionBound_iff {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} : SatisfiesVectorRieszSquareFunctionBound d E ↔
      E.Nonempty ∧ ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄,
        MemLp f 2 (μH[d].restrict E) →
          (∀ x ∈ Eᶜ, DifferentiableAt ℝ (vectorRieszLayerPotential d E f) x) ∧
          (∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E ^ ((2 : ℝ) - (m : ℝ) + (d : ℝ)) *
              ‖fderiv ℝ (vectorRieszLayerPotential d E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d]) := Iff.rfl

/-- Any set satisfying `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound` is nonempty. -/
theorem SatisfiesVectorRieszSquareFunctionBound.nonempty {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (h : SatisfiesVectorRieszSquareFunctionBound d E) :
    E.Nonempty := h.1

/-- Discrete David–Semmes Littlewood–Paley wavelet bound on $L^2(\mathcal{H}^d \llcorner_E)$. -/
def SatisfiesDiscreteLittlewoodPaleyBound (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  E.Nonempty ∧ ∀ ⦃ψ : EuclideanSpace ℝ (Fin m) → ℝ⦄, IsSmoothCompactOddKernel ψ →
    ∃ C_LP : ℝ, 0 < C_LP ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
      (∑' k : ℤ, ∫⁻ x in E,
        ENNReal.ofReal ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
        ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d]

/-- Definitional characterization of `MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound`. -/
@[simp, grind =] theorem satisfiesDiscreteLittlewoodPaleyBound_iff {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} : SatisfiesDiscreteLittlewoodPaleyBound d E ↔
      E.Nonempty ∧ ∀ ⦃ψ : EuclideanSpace ℝ (Fin m) → ℝ⦄, IsSmoothCompactOddKernel ψ →
        ∃ C_LP : ℝ, 0 < C_LP ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
          (∑' k : ℤ, ∫⁻ x in E,
            ENNReal.ofReal ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
            ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := Iff.rfl

/-- Any set satisfying `MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound` is nonempty. -/
theorem SatisfiesDiscreteLittlewoodPaleyBound.nonempty {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (h : SatisfiesDiscreteLittlewoodPaleyBound d E) :
    E.Nonempty := h.1

/-- Compactly supported odd wavelets are $L^2(\mathcal{H}^d \llcorner_E)$-integrable on $E$. -/
theorem IsADRegularSet.integrableOn_dyadicScaledKernel_mul {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E))
    (k : ℤ) (x : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun y ↦ dyadicScaledKernel d ψ k (x - y) * f y) E μH[d] := by
  have := hE.isLocallyFiniteMeasure_restrict
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ dyadicScaledKernel d ψ k (x - y)
  have hlin : Continuous fun y : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) ^ (-k) • (x - y) :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin m) ↦ (2 : ℝ) ^ (-k)).smul
      (continuous_const.sub continuous_id)
  have hg_cont : Continuous g := by
    simp only [g, dyadicScaledKernel_apply]
    exact continuous_const.mul (hψ.contDiff.continuous.comp hlin)
  obtain ⟨R, hR⟩ := hψ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  have hg_cpt : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x ((2 : ℝ) ^ k * max R 0)) fun y hy ↦ ?_
    rw [Function.mem_support] at hy; dsimp only [g] at hy; rw [dyadicScaledKernel_apply] at hy
    have hmem := hR (subset_tsupport ψ (Function.mem_support.mpr (right_ne_zero_of_mul hy)))
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hmul : ‖x - y‖ < (2 : ℝ) ^ k * R := by
      rw [show ‖x - y‖ = (2 : ℝ) ^ k * ((2 : ℝ) ^ (-k) * ‖x - y‖) by
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]]
      exact mul_lt_mul_of_pos_left hmem (by positivity)
    exact hmul.le.trans (mul_le_mul_of_nonneg_left (le_max_left R 0) (by positivity))
  exact (hg_cont.memLp_of_hasCompactSupport (p := 2) hg_cpt).integrable_mul hf

end LayerPotentialDefs

/-! ### Off-set regularity and coordinate Riesz square-function equivalence -/
private lemma infDist_pos_of_isADRegularSet {m d : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hE : IsADRegularSet d E) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ Eᶜ) :
    0 < Metric.infDist x₀ E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx₀

private lemma sub_ne_zero_of_mem_compl {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ Eᶜ) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ E) :
    x - y ≠ 0 := sub_ne_zero.mpr fun hxy ↦ hx (hxy ▸ hy)

private lemma measurable_infDist_mul_norm_fderiv_sq {m : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (E : Set (EuclideanSpace ℝ (Fin m)))
    (g : EuclideanSpace ℝ (Fin m) → V) :
    Measurable fun x ↦ ENNReal.ofReal (Metric.infDist x E * ‖fderiv ℝ g x‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp
    ((Metric.continuous_infDist_pt E).measurable.mul ((measurable_fderiv ℝ g).norm.pow_const 2))

private lemma rieszLayerKernel_smul_eq_sum {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fun y ↦ f y • rieszLayerKernel n (x - y)) = fun y ↦ ∑ j : Fin (n + 1),
      (rieszCoordKernel n j (x - y) * f y) • EuclideanSpace.single j (1 : ℝ) := by
  ext y i; simp [Pi.single_apply, mul_comm]

section CodimensionOneRegularity
variable {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
/-- Off-set power-decay $L^2(\mathcal{H}^n \llcorner_E)$ membership on $n$-ADR $E$ for $x_0 \in E^c$
and $\alpha \ge 0$ with $\mathrm{diam}(E) < \infty$, $n = 0$, or $n < 2\alpha$. -/
theorem IsADRegularSet.memLp_norm_sub_rpow_neg (hE : IsADRegularSet n E)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Eᶜ) {α : ℝ} (hα : 0 ≤ α)
    (hdecay : Metric.ediam E < ⊤ ∨ n = 0 ∨ (n : ℝ) < 2 * α) :
    MemLp (fun y ↦ ‖x₀ - y‖ ^ (-α)) 2 (μH[n].restrict E) := by
  obtain ⟨C_E, hCE⟩ := hE; set δ : ℝ := Metric.infDist x₀ E
  have hδ_pos : 0 < δ := infDist_pos_of_isADRegularSet ⟨C_E, hCE⟩ hx₀
  have hy_ge : ∀ y ∈ E, δ ≤ ‖x₀ - y‖ := fun y hy ↦ by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
  have hcont : ContinuousOn (fun y ↦ ‖x₀ - y‖ ^ (-α)) E :=
    ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦
      Or.inl (hδ_pos.trans_le (hy_ge y hy)).ne'
  have hmeas := hcont.aestronglyMeasurable hCE.isClosed.measurableSet (μ := μH[n])
  have hbounded_case (hdiam : Metric.ediam E < ⊤) :
      MemLp (fun y ↦ ‖x₀ - y‖ ^ (-α)) 2 (μH[n].restrict E) := by
    have := hCE.isLocallyFiniteMeasure_restrict
    have hcomp := Metric.isCompact_of_isClosed_isBounded hCE.isClosed
      (Metric.isBounded_iff_ediam_ne_top.mpr hdiam.ne)
    have hfin : Fact (μH[n] E < ⊤) := ⟨by
      simpa [Measure.restrict_apply_self] using hcomp.measure_lt_top (μ := μH[n].restrict E)⟩
    have : IsFiniteMeasure (μH[n].restrict E) := isFiniteMeasure_restrict.mpr hfin.out.ne
    refine MemLp.of_bound hmeas (δ ^ (-α)) ?_
    filter_upwards [ae_restrict_mem hCE.isClosed.measurableSet] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hδ_pos.trans_le (hy_ge y hy)).le _)]
    exact Real.rpow_le_rpow_of_nonpos hδ_pos (hy_ge y hy) (neg_nonpos.mpr hα)
  by_cases hdiam : Metric.ediam E < ⊤
  · exact hbounded_case hdiam
  rcases hdecay with hlt | rfl | hn_lt
  · exact absurd hlt hdiam
  · exact hbounded_case (Metric.isBounded_iff_ediam_ne_top.mp hCE.finite_of_zero.isBounded).lt_top
  · rw [not_lt, top_le_iff] at hdiam; rw [memLp_two_iff_integrable_sq hmeas]
    refine ⟨(hcont.pow 2).aestronglyMeasurable hCE.isClosed.measurableSet, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    let A (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      E ∩ ({y | (2 : ℝ) ^ k * δ ≤ ‖x₀ - y‖} ∩ {y | ‖x₀ - y‖ < (2 : ℝ) ^ (k + 1) * δ})
    have hcov : E ⊆ ⋃ k : ℕ, A k := fun y hy ↦ by
      have hm₀_pos := Nat.floor_pos.mpr ((one_le_div hδ_pos).mpr (hy_ge y hy))
      let k : ℕ := Nat.log 2 (Nat.floor (‖x₀ - y‖ / δ)); refine mem_iUnion.mpr ⟨k, hy, ?_, ?_⟩
      · have hle := (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hm₀_pos.ne')).trans
          (Nat.floor_le (by positivity : 0 ≤ ‖x₀ - y‖ / δ))
        have hc : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← le_div_iff₀ hδ_pos, ← hc]
      · have hlt : ‖x₀ - y‖ / δ < ((2 ^ (k + 1) : ℕ) : ℝ) := (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
        have hc : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
        rwa [Set.mem_ofPred_eq, ← div_lt_iff₀ hδ_pos, ← hc]
    have hshell (k : ℕ) : ∫⁻ y in A k, ENNReal.ofReal ((‖x₀ - y‖ ^ (-α)) ^ 2) ∂μH[n] ≤
        ENNReal.ofReal (C_E * (4 : ℝ) ^ n * δ ^ ((n : ℝ) - 2 * α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2 * α))) ^ k := by
      by_cases hAk : (A k).Nonempty
      · obtain ⟨yk, hykE, _, hyk_lt⟩ := hAk; rw [Set.mem_ofPred_eq] at hyk_lt
        have hAk_sub : A k ⊆ E ∩ Metric.ball yk ((2 : ℝ) ^ (k + 2) * δ) := by
          rintro y ⟨hyE, _, hy_lt⟩; rw [Set.mem_ofPred_eq] at hy_lt
          refine ⟨hyE, Metric.mem_ball.mpr ?_⟩; have htri := dist_triangle_left y yk x₀
          rw [dist_eq_norm y yk, dist_eq_norm x₀ y, dist_eq_norm x₀ yk] at htri
          rw [dist_eq_norm y yk]
          linarith [show 2 ^ (k + 1) * δ + 2 ^ (k + 1) * δ = 2 ^ (k + 2) * δ by ring]
        have hmeas_Ak := (measure_mono hAk_sub).trans
          (hCE.upper_bound hykE (by positivity) (by simp [hdiam]))
        have hval_le : ∀ y ∈ A k, ENNReal.ofReal ((‖x₀ - y‖ ^ (-α)) ^ 2) ≤
            ENNReal.ofReal (((2 : ℝ) ^ k * δ) ^ (-2 * α)) := by
          rintro y ⟨hyE, hy_lo, _⟩; rw [Set.mem_ofPred_eq] at hy_lo
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.rpow_natCast (‖x₀ - y‖ ^ (-α)) 2,
            ← Real.rpow_mul (hδ_pos.trans_le (hy_ge y hyE)).le,
            show -α * ((2 : ℕ) : ℝ) = -2 * α by push_cast; ring]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hy_lo (by linarith)
        have hnm : Measurable fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x₀ - y‖ :=
          (continuous_const.sub continuous_id).norm.measurable
        have hAk_m : MeasurableSet (A k) := hCE.isClosed.measurableSet.inter
          ((measurableSet_le measurable_const hnm).inter (measurableSet_lt hnm measurable_const))
        refine (setLIntegral_mono' hAk_m hval_le).trans ?_
        rw [setLIntegral_const]; refine (mul_le_mul_right hmeas_Ak _).trans_eq ?_
        have hCE_pos := hCE.pos_constant
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [Real.mul_rpow (by positivity) hδ_pos.le, mul_pow,
          show ((2 : ℝ) ^ (k + 2)) ^ n = (4 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ n by ring,
          ← Real.rpow_natCast ((2 : ℝ) ^ k) n, ← Real.rpow_natCast δ n,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) - 2 * α)) k]
        have h2k : ((2 : ℝ) ^ k) ^ (-2 * α) * ((2 : ℝ) ^ k) ^ (n : ℝ) =
            ((2 : ℝ) ^ ((n : ℝ) - 2 * α)) ^ (k : ℝ) := by
          rw [mul_comm, ← Real.rpow_add (by positivity),
            show (n : ℝ) + -2 * α = (n : ℝ) - 2 * α by ring, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ)]
        have hδp : δ ^ (-2 * α) * δ ^ (n : ℝ) = δ ^ ((n : ℝ) - 2 * α) := by
          rw [mul_comm, ← Real.rpow_add hδ_pos, show (n : ℝ) + -2 * α = (n : ℝ) - 2 * α by ring]
        rw [show ((2 : ℝ) ^ k) ^ (-2 * α) * δ ^ (-2 * α) * (C_E * ((4 : ℝ) ^ n *
          ((2 : ℝ) ^ k) ^ (n : ℝ) * δ ^ (n : ℝ))) = C_E * (4 : ℝ) ^ n * (δ ^ (-2 * α) *
            δ ^ (n : ℝ)) * (((2 : ℝ) ^ k) ^ (-2 * α) * ((2 : ℝ) ^ k) ^ (n : ℝ)) by ring, hδp, h2k]
      · simp [Set.not_nonempty_iff_eq_empty.mp hAk]
    refine ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans_lt
      ((tsum_le_tsum hshell).trans_lt ?_); rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hq : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2 * α)) < 1 :=
      ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))

section ScalarCodimOne
variable {K f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
/-- Off-set integrability of $y \mapsto K(x_0 - y) f(y)$ on $n$-ADR $E \subseteq \mathbb{R}^{n+1}$
for $C^2$ odd $(-n)$-homogeneous $K$, $f \in L^2(\mathcal{H}^n \llcorner_E)$, and $x_0 \in E^c$. -/
theorem IsADRegularSet.integrableOn_kernel_mul (hE : IsADRegularSet n E)
    (hK : IsC2OddHomogeneousKernel K) (hf : MemLp f 2 (μH[n].restrict E)) (hx₀ : x₀ ∈ Eᶜ) :
    IntegrableOn (fun y ↦ K (x₀ - y) * f y) E μH[n] := by
  obtain ⟨C_K, _, hCK⟩ := hK.exists_abs_le
  have hdecay : Metric.ediam E < ⊤ ∨ n = 0 ∨ (n : ℝ) < 2 * (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (Or.inl rfl)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; exact Or.inr (Or.inr (by linarith))
  have hpow := (hE.memLp_norm_sub_rpow_neg hx₀ (Nat.cast_nonneg n) hdecay).const_mul C_K
  have hcont : ContinuousOn (fun y ↦ K (x₀ - y)) E :=
    hK.continuousOn_compl_zero.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hy ↦ sub_ne_zero_of_mem_compl hx₀ hy
  refine (hpow.mono' (hcont.aestronglyMeasurable hE.isClosed.measurableSet) ?_).integrable_mul hf
  filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
  rw [Real.norm_eq_abs]; exact hCK (sub_ne_zero_of_mem_compl hx₀ hy)

/-- Fréchet derivative $D(\mathcal{S}_{n,K,E} f)(x_0) = \int_E f(y) D K(x_0 - y) d\mathcal{H}^n(y)$
under the integral sign for $n$-ADR $E$, $C^2$ odd $(-n)$-homogeneous $K$, and $x_0 \in E^c$. -/
theorem IsADRegularSet.hasFDerivAt_scalarLayerPotential (hE : IsADRegularSet n E)
    (hK : IsC2OddHomogeneousKernel K) (hf : MemLp f 2 (μH[n].restrict E)) (hx₀ : x₀ ∈ Eᶜ) :
    HasFDerivAt (scalarLayerPotential n K E f)
      (∫ y in E, f y • fderiv ℝ K (x₀ - y) ∂μH[n]) x₀ := by
  obtain ⟨M_K, hMK_nn, hMK⟩ := hK.exists_norm_fderiv_le
  have hopen_zero : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hK_diff := (isC2OddHomogeneousKernel_iff.mp hK).1.differentiableOn (by norm_num)
  set δ : ℝ := Metric.infDist x₀ E; have hδ_pos : 0 < δ := infDist_pos_of_isADRegularSet hE hx₀
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ_pos)
  have hy_pos : ∀ y ∈ E, 0 < ‖x₀ - y‖ := fun y hy ↦
    hδ_pos.trans_le (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy)
  have hs_sep : ∀ x ∈ s, ∀ y ∈ E, (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := fun x hx y hy ↦ by
    have hx_lt : ‖x - x₀‖ < δ / 2 := by simpa [s, dist_eq_norm] using hx
    have hy_ge : δ ≤ ‖x₀ - y‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
    have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
    rw [norm_sub_rev x₀ x] at htri; linarith
  have hs_compl : ∀ x ∈ s, x ∈ Eᶜ := fun x hx hxE ↦ by
    have hle := hs_sep x hx x hxE; rw [sub_self, norm_zero] at hle; linarith [hy_pos x hxE]
  let bound : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ (M_K * (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-((n : ℝ) + 1))) * ‖f y‖
  have hbound_int : Integrable bound (μH[n].restrict E) :=
    ((hE.memLp_norm_sub_rpow_neg hx₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      (Or.inr (Or.inr (by linarith)))).const_mul (M_K * (2 : ℝ) ^ (n + 1))).integrable_mul hf.norm
  have hF'_cont : ContinuousOn (fun y ↦ fderiv ℝ K (x₀ - y)) E :=
    hK.continuousOn_fderiv.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hy ↦ sub_ne_zero_of_mem_compl hx₀ hy
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ K (x - y) * f y) (F' := fun x y ↦ f y • fderiv ℝ K (x - y)) hs_nhds
    ?_ (hE.integrableOn_kernel_mul hK hf hx₀)
    (hf.aestronglyMeasurable.smul (hF'_cont.aestronglyMeasurable hE.isClosed.measurableSet))
    ?_ hbound_int ?_
  · filter_upwards [hs_nhds] with x hx
    exact (hE.integrableOn_kernel_mul hK hf (hs_compl x hx)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy x hx
    have hxy_pos := hy_pos y hy; have hsep := hs_sep x hx y hy
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hsep)
    have hrpow : ‖x - y‖ ^ (-(n : ℝ) - 1) ≤ (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-((n : ℝ) + 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep (by linarith)).trans_eq ?_
      rw [show -(n : ℝ) - 1 = -((n : ℝ) + 1) by ring, Real.mul_rpow (by norm_num) hxy_pos.le,
        one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        show -(-((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [norm_smul, mul_comm]; exact (mul_le_mul_of_nonneg_right ((hMK hxy_ne).trans
      (mul_le_mul_of_nonneg_left hrpow hMK_nn)) (norm_nonneg _)).trans_eq (by dsimp [bound]; ring)
  · filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy x hx
    have hxy_pos := hy_pos y hy
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hs_sep x hx y hy))
    have hcomp := (hK_diff.differentiableAt (hopen_zero.mem_nhds hxy_ne)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y); rw [ContinuousLinearMap.comp_id] at hcomp
    exact (hcomp.const_smul (f y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [Pi.smul_apply, mul_comm])

/-- Off-set Fréchet differentiability of `MeasureTheory.scalarLayerPotential` on $E^c$. -/
theorem IsADRegularSet.differentiableAt_scalarLayerPotential (hE : IsADRegularSet n E)
    (hK : IsC2OddHomogeneousKernel K) (hf : MemLp f 2 (μH[n].restrict E)) (hx₀ : x₀ ∈ Eᶜ) :
    DifferentiableAt ℝ (scalarLayerPotential n K E f) x₀ :=
  (hE.hasFDerivAt_scalarLayerPotential hK hf hx₀).differentiableAt

/-- Integral formula for the Fréchet derivative of `MeasureTheory.scalarLayerPotential` on $E^c$. -/
theorem IsADRegularSet.fderiv_scalarLayerPotential (hE : IsADRegularSet n E)
    (hK : IsC2OddHomogeneousKernel K) (hf : MemLp f 2 (μH[n].restrict E)) (hx₀ : x₀ ∈ Eᶜ) :
    fderiv ℝ (scalarLayerPotential n K E f) x₀ = ∫ y in E, f y • fderiv ℝ K (x₀ - y) ∂μH[n] :=
  (hE.hasFDerivAt_scalarLayerPotential hK hf hx₀).fderiv

/-- Pure-integral criterion for `SatisfiesOffSetSquareFunctionBound` on $n$-ADR $E$. -/
theorem IsADRegularSet.satisfiesOffSetSquareFunctionBound_iff (hE : IsADRegularSet n E)
    (hK : IsC2OddHomogeneousKernel K) : SatisfiesOffSetSquareFunctionBound n K E ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
        ∫⁻ x in Eᶜ, ENNReal.ofReal
            (Metric.infDist x E * ‖fderiv ℝ (scalarLayerPotential n K E f) x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  have hexp : (2 : ℝ) - ((n + 1 : ℕ) : ℝ) + (n : ℝ) = 1 := by push_cast; ring
  rw [MeasureTheory.satisfiesOffSetSquareFunctionBound_iff]; simp_rw [hexp, Real.rpow_one]
  exact ⟨fun ⟨_, C, hC, hb⟩ ↦ ⟨C, hC, fun f hf ↦ (hb hf).2⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨hE.nonempty, C, hC, fun f hf ↦
      ⟨fun x hx ↦ hE.differentiableAt_scalarLayerPotential hK hf hx, hb hf⟩⟩⟩
end ScalarCodimOne
section VectorCodimOnePointwise
variable {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
/-- Off-set Bochner integrability of $y \mapsto f(y) \mathcal{K}_n(x - y)$ on $n$-ADR $E$. -/
theorem IsADRegularSet.integrableOn_rieszLayerKernel_smul (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) :
    IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) E μH[n] := by
  rw [rieszLayerKernel_smul_eq_sum]; exact integrable_finsetSum _ fun j _ ↦
    (hE.integrableOn_kernel_mul (isC2OddHomogeneousKernel_rieszCoordKernel n j) hf hx).smul_const _

private lemma vectorRieszLayerPotential_eq_sum_single (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) :
    vectorRieszLayerPotential n E f x = ∑ j : Fin (n + 1),
      scalarLayerPotential n (rieszCoordKernel n j) E f x • EuclideanSpace.single j (1 : ℝ) := by
  rw [vectorRieszLayerPotential_apply, rieszLayerKernel_smul_eq_sum,
    integral_finsetSum _ fun j _ ↦ (hE.integrableOn_kernel_mul
      (isC2OddHomogeneousKernel_rieszCoordKernel n j) hf hx).smul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul_const, scalarLayerPotential_apply]

/-- Coordinate identity $(\mathcal{R}_{n,E} f(x))_j = \mathcal{S}_{n, K_{n,j}, E} f(x)$ on $E^c$. -/
theorem IsADRegularSet.vectorRieszLayerPotential_coord (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) (j : Fin (n + 1)) :
    vectorRieszLayerPotential n E f x j = scalarLayerPotential n (rieszCoordKernel n j) E f x := by
  rw [vectorRieszLayerPotential_eq_sum_single hE hf hx]; simp [Pi.single_apply]

private lemma hasFDerivAt_vectorRieszLayerPotential (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) :
    HasFDerivAt (vectorRieszLayerPotential n E f) (∑ j : Fin (n + 1),
      (fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x).smulRight
        (EuclideanSpace.single j (1 : ℝ))) x := by
  refine (HasFDerivAt.fun_sum fun j _ ↦ (hE.differentiableAt_scalarLayerPotential
    (isC2OddHomogeneousKernel_rieszCoordKernel n j) hf hx).hasFDerivAt.smul_const
    _).congr_of_eventuallyEq ?_; filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hx] with z hz
  exact vectorRieszLayerPotential_eq_sum_single hE hf hz

/-- Off-set Fréchet differentiability of `MeasureTheory.vectorRieszLayerPotential` on $E^c$. -/
theorem IsADRegularSet.differentiableAt_vectorRieszLayerPotential (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) :
    DifferentiableAt ℝ (vectorRieszLayerPotential n E f) x :=
  (hasFDerivAt_vectorRieszLayerPotential hE hf hx).differentiableAt

/-- Coordinate expansion of `fderiv` of `MeasureTheory.vectorRieszLayerPotential` on $E^c$. -/
theorem IsADRegularSet.fderiv_vectorRieszLayerPotential_apply (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (vectorRieszLayerPotential n E f) x v = ∑ j : Fin (n + 1),
      (fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x v) •
        EuclideanSpace.single j 1 := by
  rw [(hasFDerivAt_vectorRieszLayerPotential hE hf hx).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

private lemma fderiv_vectorRieszLayerPotential_coord (hE : IsADRegularSet n E)
    (hf : MemLp f 2 (μH[n].restrict E)) (hx : x ∈ Eᶜ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : (fderiv ℝ (vectorRieszLayerPotential n E f) x v) j =
      fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x v := by
  rw [hE.fderiv_vectorRieszLayerPotential_apply hf hx v]; simp [Pi.single_apply]
end VectorCodimOnePointwise
/-- Pure-integral criterion for `SatisfiesVectorRieszSquareFunctionBound` on $n$-ADR $E$. -/
theorem IsADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff (hE : IsADRegularSet n E) :
    SatisfiesVectorRieszSquareFunctionBound n E ↔ ∃ C : ℝ, 0 < C ∧
      ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
        ∫⁻ x in Eᶜ, ENNReal.ofReal
            (Metric.infDist x E * ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  have hexp : (2 : ℝ) - ((n + 1 : ℕ) : ℝ) + (n : ℝ) = 1 := by push_cast; ring
  rw [MeasureTheory.satisfiesVectorRieszSquareFunctionBound_iff]; simp_rw [hexp, Real.rpow_one]
  exact ⟨fun ⟨_, C, hC, hb⟩ ↦ ⟨C, hC, fun f hf ↦ (hb hf).2⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨hE.nonempty, C, hC, fun f hf ↦
      ⟨fun x hx ↦ hE.differentiableAt_vectorRieszLayerPotential hf hx, hb hf⟩⟩⟩

/-- On $n$-ADR $E$, `SatisfiesVectorRieszSquareFunctionBound n E` holds iff
`SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E` holds for all $j$. -/
theorem IsADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord
    (hE : IsADRegularSet n E) : SatisfiesVectorRieszSquareFunctionBound n E ↔
      ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E := by
  rw [hE.satisfiesVectorRieszSquareFunctionBound_iff]
  refine ⟨fun ⟨C, hC, hb⟩ j ↦ ?_, fun hcoord ↦ ?_⟩
  · rw [hE.satisfiesOffSetSquareFunctionBound_iff (isC2OddHomogeneousKernel_rieszCoordKernel n j)]
    refine ⟨C, hC, fun f hf ↦ (setLIntegral_mono' hE.isClosed.isOpen_compl.measurableSet
      fun x hx ↦ ?_).trans (hb hf)⟩
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Metric.infDist_nonneg)
    have hop : ‖fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x‖ ≤
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [← fderiv_vectorRieszLayerPotential_coord hE hf hx v j]
        exact (PiLp.norm_apply_le _ j).trans
          ((fderiv ℝ (vectorRieszLayerPotential n E f) x).le_opNorm v)
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  · choose C hC_pos hC_bound using fun j ↦ (hE.satisfiesOffSetSquareFunctionBound_iff
      (isC2OddHomogeneousKernel_rieszCoordKernel n j)).mp (hcoord j)
    refine ⟨∑ j : Fin (n + 1), C j, Finset.sum_pos (fun j _ ↦ hC_pos j) Finset.univ_nonempty,
      fun f hf ↦ ?_⟩
    have hpt : ∀ x ∈ Eᶜ, ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ≤ ∑ j : Fin (n + 1),
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x‖ ^ 2) := fun x hx ↦ by
      set S : ℝ := ∑ j : Fin (n + 1),
        ‖fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x‖ ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hop : ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ≤ Real.sqrt S := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun v ↦ ?_
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v)),
          mul_pow, Real.sq_sqrt hS_nn, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [fderiv_vectorRieszLayerPotential_coord hE hf hx v j]
        have hle := (fderiv ℝ (scalarLayerPotential n (rieszCoordKernel n j) E f) x).le_opNorm v
        rw [Real.norm_eq_abs] at hle; exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (mul_pow _ _ 2))
      have hop_sq := (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hS_nn)
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        mul_nonneg Metric.infDist_nonneg (sq_nonneg _), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hop_sq Metric.infDist_nonneg)
    refine (setLIntegral_mono' hE.isClosed.isOpen_compl.measurableSet hpt).trans ?_
    rw [lintegral_finsetSum _ fun j _ ↦ measurable_infDist_mul_norm_fderiv_sq E
      (scalarLayerPotential n (rieszCoordKernel n j) E f)]
    exact (Finset.sum_le_sum fun j _ ↦ hC_bound j hf).trans_eq
      (by rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hC_pos j).le])

end CodimensionOneRegularity

/-! ### Zero-dimensional harmonic analysis and codimension-two counterexample -/
section ZeroDimAndCounterexample
/-- Every $(0, C)$-ADR set $E \subseteq \mathbb{R}^m$ satisfies the $0$-dimensional LP bound. -/
theorem IsADRegularSetWith.satisfiesDiscreteLittlewoodPaleyBound_zero {m : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith 0 C E) :
    SatisfiesDiscreteLittlewoodPaleyBound 0 E := by
  classical
  refine ⟨hE.nonempty, fun ψ hψ ↦ ?_⟩
  let F : Finset (EuclideanSpace ℝ (Fin m)) := hE.finite_of_zero.toFinset
  have hFE : (F : Set (EuclideanSpace ℝ (Fin m))) = E := hE.finite_of_zero.coe_toFinset
  let S : ℝ≥0∞ :=
    ∑ x ∈ F, ∑ y ∈ F, ∑' k : ℤ, ENNReal.ofReal ((dyadicScaledKernel 0 ψ k (x - y)) ^ 2)
  have hS_lt_top : S < ⊤ := ENNReal.sum_lt_top.mpr fun x _ ↦
    ENNReal.sum_lt_top.mpr fun y _ ↦ hψ.tsum_dyadicScaledKernel_zero_sq_lt_top (x - y)
  refine ⟨S.toReal + 1, by positivity, fun f _ ↦ ?_⟩
  have hS_le : S ≤ ENNReal.ofReal (S.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hS_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  have hterm (k : ℤ) : ∫⁻ x in E, ENNReal.ofReal
      ((∫ y in E, dyadicScaledKernel 0 ψ k (x - y) * f y ∂μH[(0 : ℕ)]) ^ 2) ∂μH[(0 : ℕ)] ≤
      (∑ x ∈ F, ∑ y ∈ F, ENNReal.ofReal ((dyadicScaledKernel 0 ψ k (x - y)) ^ 2)) *
        (∑ y ∈ F, ENNReal.ofReal (f y ^ 2)) := by
    rw [← hFE, setLIntegral_hausdorffMeasure_zero_finset, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [setIntegral_hausdorffMeasure_zero_finset,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (Finset.sum_mul_sq_le_sq_mul_sq F (fun y ↦ dyadicScaledKernel 0 ψ k (x - y)) f)
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
    Finset.sum_congr rfl fun _ _ ↦ Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable),
    ← hFE, setLIntegral_hausdorffMeasure_zero_finset]; exact mul_le_mul_left hS_le _

/-- Every $0$-ADR set $E \subseteq \mathbb{R}^m$ satisfies the $0$-dimensional LP bound. -/
theorem IsADRegularSet.satisfiesDiscreteLittlewoodPaleyBound_zero {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet 0 E) :
    SatisfiesDiscreteLittlewoodPaleyBound 0 E :=
  let ⟨_, hC⟩ := hE; hC.satisfiesDiscreteLittlewoodPaleyBound_zero

/-- Equivalence of $0$-UR and the $0$-dimensional Littlewood–Paley bound on $0$-ADR $E$. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_zero_iff_littlewoodPaley {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet 0 E) :
    IsUniformlyRectifiableSet 0 E ↔ SatisfiesDiscreteLittlewoodPaleyBound 0 E :=
  ⟨fun _ ↦ hE.satisfiesDiscreteLittlewoodPaleyBound_zero,
    fun _ ↦ isUniformlyRectifiableSet_zero_iff_isADRegularSet.mpr hE⟩

/-- Non-tautology witness: $\mathbb{R}^{m+1}$ fails the $0$-dimensional Littlewood–Paley bound. -/
theorem not_satisfiesDiscreteLittlewoodPaleyBound_zero_univ (m : ℕ) :
    ¬ SatisfiesDiscreteLittlewoodPaleyBound 0
      (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  classical
  intro h; obtain ⟨ψ, hψ, hψ_pos, -⟩ := exists_isSmoothCompactOddKernel_pos_on_Ioo m
  obtain ⟨C_LP, hC_pos, hbound⟩ := h.2 hψ
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
  have hμ_univ : (μH[((0 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict Set.univ =
      Measure.count := by
    rw [Measure.restrict_univ, Nat.cast_zero, TauCeti.hausdorffMeasure_zero_eq_count]
  have hf_lp : MemLp f 2 ((μH[(0 : ℕ)] : Measure _).restrict Set.univ) := by
    rw [hμ_univ]; exact memLp_indicator_const 2 (measurableSet_singleton 0).nullMeasurableSet
      (1 : ℝ) (Or.inr (by rw [count_singleton]; exact ENNReal.one_ne_top))
  have hRHS : ∫⁻ y in (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ENNReal.ofReal (f y ^ 2) ∂μH[(0 : ℕ)] = 1 := by
    rw [hμ_univ, show (fun y ↦ ENNReal.ofReal (f y ^ 2)) = Set.indicator {0} 1 by
      ext y; by_cases hy : y = 0 <;> simp [f, hy],
      lintegral_indicator_one (measurableSet_singleton 0), count_singleton]
  have hinter (x : EuclideanSpace ℝ (Fin (m + 1))) :
      ∫ y in (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        dyadicScaledKernel 0 ψ 0 (x - y) * f y ∂μH[(0 : ℕ)] = ψ x := by
    rw [hμ_univ, show (fun y ↦ dyadicScaledKernel 0 ψ 0 (x - y) * f y) =
        Set.indicator {0} (fun y ↦ ψ (x - y)) by ext y; by_cases hy : y = 0 <;> simp [f, hy],
      integral_indicator (measurableSet_singleton 0), Measure.restrict_singleton, count_singleton,
      one_smul, integral_dirac, sub_zero]
  let pt (i : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
    ((1 / 2 : ℝ) + 1 / ((i : ℝ) + 4)) • EuclideanSpace.single 0 (1 : ℝ)
  have hpt0 (i : ℕ) : pt i 0 = (1 / 2 : ℝ) + ((i : ℝ) + 4)⁻¹ := by simp [pt, EuclideanSpace.single]
  have hpt_inj : Function.Injective pt := fun i j hij ↦ by
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) hij; rw [hpt0, hpt0] at hc
    exact Nat.cast_injective (R := ℝ) (add_right_cancel (inv_inj.mp (add_left_cancel hc)))
  let N : ℕ := Nat.floor (4 * C_LP) + 1
  let S : Finset (EuclideanSpace ℝ (Fin (m + 1))) := (Finset.range N).image pt
  have hcard : S.card = N := by rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hlow_pt : ∀ z ∈ S, ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal ((ψ z) ^ 2) := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; let t : ℝ := (1 / 2 : ℝ) + 1 / ((i : ℝ) + 4)
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by
      have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : (4 : ℝ) ≤ (i : ℝ) + 4); dsimp [t]; linarith⟩
    have hψ_ge : (1 / 2 : ℝ) ≤ ψ (pt i) :=
      (by dsimp [t]; linarith [show (0 : ℝ) ≤ 1 / ((i : ℝ) + 4) by positivity] :
        (1 / 2 : ℝ) ≤ t).trans (hψ_pos t ht_Ioo)
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  let term (k : ℤ) : ℝ≥0∞ := ∫⁻ x in (Set.univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
    ENNReal.ofReal ((∫ y in Set.univ, dyadicScaledKernel 0 ψ k (x - y) * f y ∂μH[(0 : ℕ)]) ^ 2)
      ∂μH[(0 : ℕ)]
  have hk0 : ENNReal.ofReal ((N : ℝ) / 4) ≤ ENNReal.ofReal C_LP :=
    calc ENNReal.ofReal ((N : ℝ) / 4) = ∑ _ ∈ S, ENNReal.ofReal (1 / 4 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg N), div_eq_mul_one_div]
      _ ≤ ∫⁻ z in (S : Set _), ENNReal.ofReal ((ψ z) ^ 2) ∂μH[(0 : ℕ)] :=
          (Finset.sum_le_sum hlow_pt).trans_eq (setLIntegral_hausdorffMeasure_zero_finset S _).symm
      _ ≤ term 0 := by dsimp only [term]; simp_rw [hinter]; exact lintegral_mono_set (subset_univ _)
      _ ≤ ∑' k : ℤ, term k := _root_.le_tsum term 0
      _ ≤ ENNReal.ofReal C_LP := (hbound hf_lp).trans_eq (by rw [hRHS, mul_one])
  have hreal := (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp hk0
  have hgt : 4 * C_LP < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one (4 * C_LP)
  linarith

section ZeroDimCodimOne
variable {E : Set (EuclideanSpace ℝ (Fin 1))} {K : EuclideanSpace ℝ (Fin 1) → ℝ}
/-- For $0$-ADR $E \subseteq \mathbb{R}^1$, $C^2$ odd $0$-homogeneous $K$, and $f$,
$\mathcal{S}_{0,K,E} f$ equals $\mathcal{S}_{0,K,E} f(x_0)$ eventually near each $x_0 \in E^c$. -/
theorem IsADRegularSet.eventuallyEq_scalarLayerPotential_zero (hE : IsADRegularSet 0 E)
    (hK : IsC2OddHomogeneousKernel (n := 0) K) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ Eᶜ) :
    scalarLayerPotential 0 K E f =ᶠ[𝓝 x₀]
      Function.const (EuclideanSpace ℝ (Fin 1)) (scalarLayerPotential 0 K E f x₀) := by
  classical
  have ⟨_, hCE⟩ := hE
  let F : Finset (EuclideanSpace ℝ (Fin 1)) := hCE.finite_of_zero.toFinset
  have hFE : (F : Set (EuclideanSpace ℝ (Fin 1))) = E := hCE.finite_of_zero.coe_toFinset
  set δ : ℝ := Metric.infDist x₀ E; have hδ_pos : 0 < δ := infDist_pos_of_isADRegularSet hE hx₀
  have hnorm1 (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ = |w 0| := by
    have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    exact (sq_eq_sq₀ (norm_nonneg w) (abs_nonneg (w 0))).mp (hsq.trans (sq_abs (w 0)).symm)
  filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx
  rw [Function.const_apply, scalarLayerPotential_apply, scalarLayerPotential_apply, ← hFE,
    setIntegral_hausdorffMeasure_zero_finset, setIntegral_hausdorffMeasure_zero_finset]
  refine Finset.sum_congr rfl fun y hyF ↦ ?_
  have hyE : y ∈ E := hFE ▸ Finset.mem_coe.mpr hyF
  have hlt_δ : |(x - x₀) 0| < δ := by rw [← hnorm1, ← dist_eq_norm]; exact Metric.mem_ball.mp hx
  have hδ_le : δ ≤ |(x₀ - y) 0| := by
    rw [← hnorm1, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hyE
  have hprod_lt : |(x - x₀) 0 * (x₀ - y) 0| < ((x₀ - y) 0) ^ 2 := by
    rw [abs_mul, ← sq_abs, sq]
    exact mul_lt_mul_of_pos_right (hlt_δ.trans_le hδ_le) (hδ_pos.trans_le hδ_le)
  have hsign : 0 < (x - y) 0 * (x₀ - y) 0 := by
    rw [show (x - y) 0 = (x₀ - y) 0 + (x - x₀) 0 by simp]; linarith [(abs_lt.mp hprod_lt).1]
  rw [hK.eq_of_same_sign_zero hsign]

/-- For $0$-ADR $E \subseteq \mathbb{R}^1$, $C^2$ odd $0$-homogeneous $K$, and $f$, the domain
restriction of $\mathcal{S}_{0,K,E} f$ to $E^c$ is locally constant. -/
theorem IsADRegularSet.isLocallyConstant_scalarLayerPotential_zero (hE : IsADRegularSet 0 E)
    (hK : IsC2OddHomogeneousKernel (n := 0) K) (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    IsLocallyConstant ((Eᶜ : Set (EuclideanSpace ℝ (Fin 1))).domRestrict
      (scalarLayerPotential 0 K E f)) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x₀ ↦
    continuous_subtypeVal.continuousAt.eventually
      (hE.eventuallyEq_scalarLayerPotential_zero hK f x₀.property)

/-- For $0$-ADR $E \subseteq \mathbb{R}^1$, $C^2$ odd $0$-homogeneous $K$, and $f$,
$\mathcal{S}_{0,K,E} f$ has Fréchet derivative $0$ at every $x_0 \in E^c$. -/
theorem IsADRegularSet.hasFDerivAt_scalarLayerPotential_zero (hE : IsADRegularSet 0 E)
    (hK : IsC2OddHomogeneousKernel (n := 0) K) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ Eᶜ) :
    HasFDerivAt (scalarLayerPotential 0 K E f) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x₀ :=
  (hasFDerivAt_const (scalarLayerPotential 0 K E f x₀) x₀).congr_of_eventuallyEq
    (hE.eventuallyEq_scalarLayerPotential_zero hK f hx₀)

/-- For $0$-ADR $E \subseteq \mathbb{R}^1$, $C^2$ odd $0$-homogeneous $K$, and $f$, `fderiv` of
$\mathcal{S}_{0,K,E} f$ vanishes at every $x_0 \in E^c$. -/
theorem IsADRegularSet.fderiv_scalarLayerPotential_zero (hE : IsADRegularSet 0 E)
    (hK : IsC2OddHomogeneousKernel (n := 0) K) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ Eᶜ) :
    fderiv ℝ (scalarLayerPotential 0 K E f) x₀ = 0 :=
  (hE.hasFDerivAt_scalarLayerPotential_zero hK f hx₀).fderiv

/-- Every $0$-ADR set $E \subseteq \mathbb{R}^1$ satisfies the scalar off-set bound for $K$. -/
theorem IsADRegularSet.satisfiesOffSetSquareFunctionBound_zero (hE : IsADRegularSet 0 E)
    (hK : IsC2OddHomogeneousKernel (n := 0) K) : SatisfiesOffSetSquareFunctionBound 0 K E := by
  rw [hE.satisfiesOffSetSquareFunctionBound_iff hK]; refine ⟨1, zero_lt_one, fun f _ ↦ ?_⟩
  rw [(setLIntegral_congr_fun hE.isClosed.isOpen_compl.measurableSet fun x hx ↦ by
    rw [hE.fderiv_scalarLayerPotential_zero hK f hx, norm_zero, zero_pow two_ne_zero, mul_zero,
      ENNReal.ofReal_zero]).trans lintegral_zero]; exact bot_le
end ZeroDimCodimOne
/-- Every $0$-ADR set $E \subseteq \mathbb{R}^1$ satisfies the vector Riesz off-set bound. -/
theorem IsADRegularSet.satisfiesVectorRieszSquareFunctionBound_zero
    {E : Set (EuclideanSpace ℝ (Fin 1))} (hE : IsADRegularSet 0 E) :
    SatisfiesVectorRieszSquareFunctionBound 0 E :=
  (hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord (n := 0)).mpr fun j ↦
    hE.satisfiesOffSetSquareFunctionBound_zero (isC2OddHomogeneousKernel_rieszCoordKernel 0 j)

/-- Positive witness: `parallelHyperplanePair 0` satisfies the $0$-dimensional scalar bound. -/
theorem satisfiesOffSetSquareFunctionBound_parallelHyperplanePair_zero
    {K : EuclideanSpace ℝ (Fin 1) → ℝ} (hK : IsC2OddHomogeneousKernel (n := 0) K) :
    SatisfiesOffSetSquareFunctionBound 0 K (parallelHyperplanePair 0) :=
  (isADRegularSet_parallelHyperplanePair 0).satisfiesOffSetSquareFunctionBound_zero hK

/-- Positive witness: `parallelHyperplanePair 0` satisfies the vector Riesz bound. -/
theorem satisfiesVectorRieszSquareFunctionBound_parallelHyperplanePair_zero :
    SatisfiesVectorRieszSquareFunctionBound 0 (parallelHyperplanePair 0) :=
  (isADRegularSet_parallelHyperplanePair 0).satisfiesVectorRieszSquareFunctionBound_zero

/-- Positive witness: `parallelHyperplanePair 0` satisfies the $0$-dimensional LP bound. -/
theorem satisfiesDiscreteLittlewoodPaleyBound_parallelHyperplanePair_zero :
    SatisfiesDiscreteLittlewoodPaleyBound 0 (parallelHyperplanePair 0) :=
  (isADRegularSet_parallelHyperplanePair 0).satisfiesDiscreteLittlewoodPaleyBound_zero

/-- Every singleton $\{x\}$ in a metric Borel space is $(0, 1)$-Ahlfors–David regular. -/
theorem isADRegularSetWith_zero_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) : IsADRegularSetWith 0 1 ({x} : Set X) := by
  have hmeas1 : μH[((0 : ℕ) : ℝ)] ({x} : Set X) = 1 := by
    rw [Nat.cast_zero, TauCeti.hausdorffMeasure_zero_eq_count, count_singleton]
  refine ⟨isClosed_singleton, by rw [hmeas1]; exact one_ne_zero, zero_lt_one,
    fun y hy r hr _ ↦ ?_, fun y hy r hr _ ↦ ?_⟩ <;>
  · rw [mem_singleton_iff.mp hy,
      inter_eq_left.mpr (singleton_subset_iff.mpr (Metric.mem_ball_self hr)), hmeas1]; simp

/-- Every singleton $\{x\}$ in a metric Borel space is $0$-Ahlfors–David regular. -/
theorem isADRegularSet_zero_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) : IsADRegularSet 0 ({x} : Set X) :=
  ⟨1, isADRegularSetWith_zero_singleton x⟩

/-- Positive witness: $\{x\} \subseteq \mathbb{R}^m$ satisfies the $0$-dimensional LP bound. -/
theorem satisfiesDiscreteLittlewoodPaleyBound_zero_singleton {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) :
    SatisfiesDiscreteLittlewoodPaleyBound 0 ({x} : Set (EuclideanSpace ℝ (Fin m))) :=
  (isADRegularSetWith_zero_singleton x).satisfiesDiscreteLittlewoodPaleyBound_zero

private lemma norm_fderiv_rieszCoordKernel_zero_ge_one :
    (1 : ℝ) ≤ ‖fderiv ℝ (rieszCoordKernel 0 (0 : Fin 2))
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ := by
  let K : EuclideanSpace ℝ (Fin 2) → ℝ := rieszCoordKernel 0 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hdiff := ((contDiffOn_rieszCoordKernel (d := 0) (k := 2) (0 : Fin 2)).differentiableOn
    (by norm_num)).differentiableAt
      (isClosed_singleton.isOpen_compl.mem_nhds (by simp [e₁] : e₁ ≠ 0))
  have hγ : HasDerivAt (fun t : ℝ ↦ e₁ + t • e₀) e₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add e₁
  have hdiff0 : HasFDerivAt K (fderiv ℝ K e₁) (e₁ + (0 : ℝ) • e₀) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ K (e₁ + t • e₀)) ((fderiv ℝ K e₁) e₀) 0 :=
    (hdiff0.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq EventuallyEq.rfl
  have hslope : HasDerivAt (fun t : ℝ ↦ K (e₁ + t • e₀)) 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]; have hK0 : K (e₁ + (0 : ℝ) • e₀) = 0 := by simp [K, e₁]
    have hcongr :
        (fun t : ℝ ↦ t⁻¹ • (K (e₁ + ((0 : ℝ) + t) • e₀) - K (e₁ + (0 : ℝ) • e₀))) =ᶠ[𝓝[≠] 0]
          fun t : ℝ ↦ ‖e₁ + t • e₀‖ ^ (-(0 : ℝ) - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, hK0, sub_zero, smul_eq_mul]
      have hKt : K (e₁ + t • e₀) = ‖e₁ + t • e₀‖ ^ (-(0 : ℝ) - 1) * t := by
        dsimp only [K]; rw [rieszCoordKernel_eq_mul, Nat.cast_zero]; simp [e₀, e₁]
      rw [hKt]; field_simp [ht]
    rw [tendsto_congr' hcongr]
    have hcont : ContinuousAt (fun t : ℝ ↦ ‖e₁ + t • e₀‖ ^ (-(0 : ℝ) - 1)) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
        ).rpow_const (Or.inl (by simp [PiLp.norm_single]))
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by dsimp only [e₁]; simp [PiLp.norm_single])
  have hle := (fderiv ℝ K e₁).le_opNorm e₀
  rw [hcomp.unique hslope, Real.norm_eq_abs, abs_one,
    show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one] at hle; exact hle

private lemma fderiv_rieszCoordKernel_zero_smul_plane {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    fderiv ℝ (rieszCoordKernel 0 (0 : Fin 2)) (r • w) =
      r⁻¹ • fderiv ℝ (rieszCoordKernel 0 (0 : Fin 2)) w := by
  have hev : (fun z ↦ rieszCoordKernel 0 (0 : Fin 2) (r • z)) =ᶠ[𝓝 w]
      rieszCoordKernel 0 (0 : Fin 2) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hw] with z hz
    simpa using rieszCoordKernel_smul_of_pos (d := 0) (0 : Fin 2) hr hz
  have heq : r • fderiv ℝ (rieszCoordKernel 0 (0 : Fin 2)) (r • w) =
      fderiv ℝ (rieszCoordKernel 0 (0 : Fin 2)) w := by
    rw [← fderiv_comp_smul]; exact hev.fderiv_eq
  rw [← heq, inv_smul_smul₀ hr.ne']

/-- Codimension-two counterexample: $\{0\} \subseteq \mathbb{R}^2$ fails the $0$-dimensional scalar
off-set square-function bound for $K_{0,0}$. -/
theorem not_satisfiesOffSetSquareFunctionBound_zero_singleton_plane :
    ¬ SatisfiesOffSetSquareFunctionBound 0 (rieszCoordKernel 0 (0 : Fin 2))
      ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h; let K : EuclideanSpace ℝ (Fin 2) → ℝ := rieszCoordKernel 0 0
  obtain ⟨C, hC_pos, hbound⟩ := h.2
  have hμ0 : (μH[((0 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))).restrict {0} =
      Measure.dirac 0 := by
    have h0 := hausdorffMeasure_zero_restrict_finset ({0} : Finset (EuclideanSpace ℝ (Fin 2)))
    simpa only [Finset.coe_singleton, Finset.sum_singleton] using h0
  have hf_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 (μH[(0 : ℕ)].restrict {0}) := by
    rw [hμ0]; exact memLp_const (1 : ℝ)
  have hpot_eq : scalarLayerPotential 0 K {0} (fun _ ↦ 1) = K := by
    ext x; rw [scalarLayerPotential_zero_singleton, sub_zero, mul_one]
  have hK_int : ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ,
      ENNReal.ofReal (‖fderiv ℝ K x‖ ^ 2) ∂volume ≤ ENNReal.ofReal C := by
    have hb := (hbound hf_lp).2
    have hexp : (2 : ℝ) - ((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) = 0 := by norm_num
    have hRHS : ∫⁻ y in ({0} : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal ((1 : ℝ) ^ 2) ∂μH[(0 : ℕ)] = 1 := by
      rw [hμ0, one_pow, ENNReal.ofReal_one, lintegral_dirac]
    change ∫⁻ x in ({0} : Set _)ᶜ, ENNReal.ofReal (Metric.infDist x {0} ^ ((2 : ℝ) - (2 : ℕ) +
      (0 : ℕ)) * ‖fderiv ℝ (scalarLayerPotential 0 K {0} fun _ ↦ 1) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C * ∫⁻ y in ({0} : Set _), ENNReal.ofReal ((1 : ℝ) ^ 2) ∂μH[(0 : ℕ)] at hb
    rw [hpot_eq, hexp, hRHS, mul_one] at hb
    exact (setLIntegral_congr_fun isClosed_singleton.isOpen_compl.measurableSet fun x _ ↦ by
      simp only [Real.rpow_zero, one_mul]).le.trans hb
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hopen : IsOpen (({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) := isClosed_singleton.isOpen_compl
  have hcont_fd : ContinuousOn (fderiv ℝ K) ({0}ᶜ) :=
    ((contDiffOn_rieszCoordKernel (d := 0) (k := 2) (0 : Fin 2)).continuousOn_fderivWithin
      hopen.uniqueDiffOn (by norm_num)).congr fun _ hw ↦ (fderivWithin_of_isOpen hopen hw).symm
  have hcont_at : ContinuousAt (fun w ↦ ‖fderiv ℝ K w‖) e₁ := continuous_norm.continuousAt.comp
    (hcont_fd.continuousAt (hopen.mem_nhds (by simp [e₁] : e₁ ≠ 0)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff_ball.mp (hcont_at.eventually (lt_mem_nhds
    (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) norm_fderiv_rieszCoordKernel_zero_ge_one)))
  let ε : ℝ := min δ₀ (1 / 4 : ℝ); have hε_pos : 0 < ε := lt_min hδ₀_pos (by norm_num)
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let B (k : ℕ) := Metric.ball ((4 : ℝ) ^ k • e₁) ((4 : ℝ) ^ k * ε)
  have hB_bounds (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ B k) :
      (3 / 4 : ℝ) * (4 : ℝ) ^ k < ‖z‖ ∧ ‖z‖ < (5 / 4 : ℝ) * (4 : ℝ) ^ k ∧
        ((4 : ℝ) ^ k)⁻¹ ^ 2 / 4 ≤ ‖fderiv ℝ K z‖ ^ 2 := by
    have h4k_pos : 0 < (4 : ℝ) ^ k := by positivity
    let w : EuclideanSpace ℝ (Fin 2) := ((4 : ℝ) ^ k)⁻¹ • z
    have hz_eq : z = (4 : ℝ) ^ k • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ h4k_pos.ne', one_smul]
    have hw_dist : ‖w - e₁‖ < ε := by
      have hz_dist : ‖z - (4 : ℝ) ^ k • e₁‖ < (4 : ℝ) ^ k * ε := by simpa [B, dist_eq_norm] using hz
      rw [show w - e₁ = ((4 : ℝ) ^ k)⁻¹ • (z - (4 : ℝ) ^ k • e₁) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ h4k_pos.ne', one_smul], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr h4k_pos.le)]
      exact (inv_mul_lt_iff₀ h4k_pos).mpr hz_dist
    have hw_lo : (3 / 4 : ℝ) < ‖w‖ := by
      have htri : ‖e₁‖ ≤ ‖w‖ + ‖e₁ - w‖ := by simpa using norm_add_le w (e₁ - w)
      rw [he₁_norm, norm_sub_rev] at htri; linarith
    have hw_hi : ‖w‖ < 5 / 4 := by
      have htri : ‖w‖ ≤ ‖e₁‖ + ‖w - e₁‖ := by simpa using norm_add_le e₁ (w - e₁)
      rw [he₁_norm] at htri; linarith
    have hw_fd : (1 / 2 : ℝ) ≤ ‖fderiv ℝ K w‖ := (hδ₀ w (Metric.mem_ball.mpr
      (by rw [dist_eq_norm]; exact hw_dist.trans_le (min_le_left _ _)))).le
    refine ⟨?_, ?_, ?_⟩
    · rw [hz_eq, norm_smul, Real.norm_of_nonneg h4k_pos.le]
      exact mul_comm ((4 : ℝ) ^ k) (3 / 4) ▸ mul_lt_mul_of_pos_left hw_lo h4k_pos
    · rw [hz_eq, norm_smul, Real.norm_of_nonneg h4k_pos.le, mul_comm]
      exact mul_lt_mul_of_pos_right hw_hi h4k_pos
    · rw [hz_eq, fderiv_rieszCoordKernel_zero_smul_plane h4k_pos (norm_pos_iff.mp (by linarith)),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h4k_pos.le), mul_pow]
      have hsq : (1 / 4 : ℝ) ≤ ‖fderiv ℝ K w‖ ^ 2 := by nlinarith
      exact (by ring : ((4 : ℝ) ^ k)⁻¹ ^ 2 / 4 = ((4 : ℝ) ^ k)⁻¹ ^ 2 * (1 / 4)).trans_le
        (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hB_sub (k : ℕ) : B k ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := fun z hz hz0 ↦ by
    rw [mem_singleton_iff] at hz0; have hlo := (hB_bounds k z hz).1
    rw [hz0, norm_zero] at hlo; linarith [show 0 < (3 / 4 : ℝ) * (4 : ℝ) ^ k by positivity]
  have hdisj_lt : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (B i) (B j) := fun i j hij ↦
    disjoint_left.mpr fun z hzi hzj ↦ by
      have hi_ub := (hB_bounds i z hzi).2.1; have hj_lb := (hB_bounds j z hzj).1
      have hpow : (4 : ℝ) ^ (i + 1) ≤ (4 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
      rw [pow_succ] at hpow; linarith [show 0 < (4 : ℝ) ^ i by positivity]
  let ω₂ : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2 / 4) * ω₂
  have hc₀_pos : 0 < c₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (measure_ball_pos volume 0 zero_lt_one).ne'
  have hc₀_lt_top : c₀ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hball_lb (k : ℕ) : c₀ ≤ ∫⁻ z in B k, ENNReal.ofReal (‖fderiv ℝ K z‖ ^ 2) ∂volume := by
    have hvol : volume (B k) = ENNReal.ofReal (((4 : ℝ) ^ k * ε) ^ 2) * ω₂ := by
      simpa [B, ω₂, finrank_euclideanSpace_fin] using
        addHaar_ball_of_pos volume ((4 : ℝ) ^ k • e₁) (by positivity : 0 < (4 : ℝ) ^ k * ε)
    have hcancel : ε ^ 2 / 4 = (((4 : ℝ) ^ k)⁻¹ ^ 2 / 4) * ((4 : ℝ) ^ k * ε) ^ 2 := by
      field_simp [show (4 : ℝ) ^ k ≠ 0 by positivity]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_ball fun z hz ↦
      ENNReal.ofReal_le_ofReal (hB_bounds k z hz).2.2); dsimp only [c₀]
    rw [setLIntegral_const, hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hcancel]
  let N : ℕ := Nat.floor (C / c₀.toReal) + 1
  have hc₀_real_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_lt_top.ne
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) B := fun i _ j _ hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [hdisj_lt hlt, absurd rfl hij, (hdisj_lt hgt).symm]
  have hsum_le : (N : ℝ≥0∞) * c₀ ≤ ENNReal.ofReal C := by
    rw [show (N : ℝ≥0∞) * c₀ = ∑ _ ∈ Finset.range N, c₀ by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact ((Finset.sum_le_sum fun k _ ↦ hball_lb k).trans_eq
      (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball) _).symm).trans
        ((lintegral_mono_set (iUnion₂_subset fun k _ ↦ hB_sub k)).trans hK_int)
  have hreal_le : (N : ℝ) * c₀.toReal ≤ C := by
    simpa [ENNReal.toReal_ofReal hC_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
  have hgt : C / c₀.toReal < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ hc₀_real_pos).mp hgt]

/-- Codimension-two counterexample: $\{0\} \subseteq \mathbb{R}^2$ fails the $0$-dimensional vector
Riesz off-set square-function bound. -/
theorem not_satisfiesVectorRieszSquareFunctionBound_zero_singleton_plane :
    ¬ SatisfiesVectorRieszSquareFunctionBound 0 ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hvec; apply not_satisfiesOffSetSquareFunctionBound_zero_singleton_plane
  obtain ⟨h_ne, C, hC_pos, hbound⟩ := hvec
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hπ₀_norm : ‖π₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [π₀, one_mul] using PiLp.norm_apply_le v (0 : Fin 2)
  refine ⟨h_ne, C, hC_pos, fun f hf ↦ ?_⟩; obtain ⟨hdiff_vec, hint_vec⟩ := hbound hf
  have hcomp_eq : scalarLayerPotential 0 (rieszCoordKernel 0 (0 : Fin 2)) {0} f =
      π₀ ∘ vectorRieszLayerPotential 0 {0} f := by
    ext x; rw [Function.comp_apply, scalarLayerPotential_zero_singleton,
      vectorRieszLayerPotential_zero_singleton]; simp [π₀, rieszCoordKernel_apply, mul_comm]
  refine ⟨fun x hx ↦ by rw [hcomp_eq]; exact π₀.differentiableAt.comp x (hdiff_vec x hx), ?_⟩
  refine (setLIntegral_mono' isOpen_compl_singleton.measurableSet fun x hx ↦ ?_).trans hint_vec
  refine ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg Metric.infDist_nonneg _))
  have hfd : fderiv ℝ (scalarLayerPotential 0 (rieszCoordKernel 0 (0 : Fin 2)) {0} f) x =
      π₀.comp (fderiv ℝ (vectorRieszLayerPotential 0 {0} f) x) := by
    rw [hcomp_eq]; exact (π₀.hasFDerivAt.comp x (hdiff_vec x hx).hasFDerivAt).fderiv
  have hnorm_le : ‖fderiv ℝ (scalarLayerPotential 0 (rieszCoordKernel 0 (0 : Fin 2)) {0} f) x‖ ≤
      ‖fderiv ℝ (vectorRieszLayerPotential 0 {0} f) x‖ := by
    rw [hfd]; exact (π₀.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hπ₀_norm)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

end ZeroDimAndCounterexample
end MeasureTheory

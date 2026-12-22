module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import PaperLib.Dynamics.Ergodic.GroupSystem
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Abelian Følner Mean Ergodic Theory, Generic Points, and Koopman Correlation Decay

This module develops Hilbert-space mean ergodic theory, subsequence generic points, and
Koopman--von Neumann correlation decay along discrete Følner sequences of abelian groups:

1. **Finite-window averages** (`MeasureTheory.folnerSumAvg`): normalized finite-set sums
   $|F|^{-1} \sum_{i \in F} f(i)$ in real modules, with linearity, monotonicity, norm bounds,
   discrete Cauchy--Schwarz (`MeasureTheory.sq_folnerSumAvg_le`), and the indicator bridge to
   `AddCommGroup.folnerRelDensity`.
2. **Følner-generic points and group Koopman eigenfunctions** (`MeasureTheory.IsFolnerGeneric`,
   `MeasureTheory.IsGroupEigenfunction`): continuous-observable genericity with equivariant factor
   pushforward (`MeasureTheory.IsFolnerGeneric.map`), complex Koopman eigenfunctions with closure
   laws and almost-everywhere congruence (`MeasureTheory.IsGroupEigenfunction.congr_ae`), and the
   additive ergodicity bridge `MeasureTheory.isFamilyErgodic_vadd_iff`.
3. **Hilbert-space mean ergodic theorem** (`MeasureTheory.unitaryFixedSubspace`,
   `MeasureTheory.tendsto_folnerSumAvg_orthogonalProjection`): norm convergence of Følner averages
   of commuting linear isometries on a Hilbert space to the orthogonal projection onto the joint
   fixed-point subspace.
4. **Subsequence generic points** (`MeasureTheory.exists_subseq_ae_isFolnerGeneric`): extraction
   of a strictly increasing subsequence along which almost every point of an ergodic compact
   metrizable system is generic.
5. **Koopman--von Neumann / Wiener correlation decay**
   (`MeasureTheory.tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction`) and sharpness
   witnesses on a nontrivial two-point compact metrizable $\mathbb{Z}$-system.

## Main declarations

- `MeasureTheory.folnerSumAvg`, `MeasureTheory.folnerSumAvg_def`,
  `MeasureTheory.folnerSumAvg_const`, `MeasureTheory.folnerSumAvg_add`,
  `MeasureTheory.folnerSumAvg_sub`, `MeasureTheory.folnerSumAvg_smul`,
  `MeasureTheory.norm_folnerSumAvg_le`, `MeasureTheory.sq_folnerSumAvg_le`,
  `MeasureTheory.folnerSumAvg_indicator_one`.
- `MeasureTheory.IsFolnerGeneric`, `MeasureTheory.isFolnerGeneric_def`,
  `MeasureTheory.isFolnerGeneric_iff`, `MeasureTheory.IsFolnerGeneric.comp`,
  `MeasureTheory.IsFolnerGeneric.map`.
- `MeasureTheory.IsGroupEigenfunction`, `MeasureTheory.isGroupEigenfunction_def`,
  `MeasureTheory.isGroupEigenfunction_iff`, `MeasureTheory.isGroupEigenfunction_zero`,
  `MeasureTheory.isGroupEigenfunction_const`, `MeasureTheory.IsGroupEigenfunction.congr_ae`,
  `MeasureTheory.isFamilyErgodic_vadd_iff`.
- `MeasureTheory.unitaryFixedSubspace`, `MeasureTheory.tendsto_folnerSumAvg_coboundary_zero`,
  `MeasureTheory.tendsto_folnerSumAvg_orthogonalProjection`.
- `MeasureTheory.tendsto_Lp_folnerSumAvg_const_of_ergodicVAdd`,
  `MeasureTheory.exists_subseq_ae_isFolnerGeneric`.
- `MeasureTheory.tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction`,
  `MeasureTheory.exists_nontrivial_isGroupEigenfunction_folnerAvg_eq_one`,
  `MeasureTheory.exists_nontrivial_ergodicVAdd_isFolnerGeneric`.

## References

* Shisheng Li, Yong Su, *Solutions to several problems on infinite sumset configurations*,
  arXiv:2610.39637 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2610.39637): https://github.com/daizisheng/kmrr25.
-/

@[expose] public section

open Filter Function Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology lp

namespace MeasureTheory

/-! ### 1. Finite-window averages -/

section FolnerSumAvg

variable {ι E : Type*}

section Module

variable [AddCommMonoid E] [Module ℝ E]

/-- Normalized average $|F|^{-1} \sum_{i \in F} f(i)$ of $f : \iota \to E$ over a finite set $F$,
valued in any $\mathbb{R}$-module $E$ (equal to $0$ when $F = \emptyset$). -/
noncomputable def folnerSumAvg (F : Finset ι) (f : ι → E) : E :=
  ((F.card : ℝ))⁻¹ • ∑ i ∈ F, f i

/-- Definitional unfolding of `MeasureTheory.folnerSumAvg`. -/
theorem folnerSumAvg_def (F : Finset ι) (f : ι → E) :
    folnerSumAvg F f = ((F.card : ℝ))⁻¹ • ∑ i ∈ F, f i := rfl

/-- The finite-set average over the empty finset vanishes. -/
@[simp]
theorem folnerSumAvg_empty (f : ι → E) : folnerSumAvg (∅ : Finset ι) f = 0 := by
  simp [folnerSumAvg]

/-- The finite-set average over a singleton evaluates at its element. -/
@[simp]
theorem folnerSumAvg_singleton (a : ι) (f : ι → E) : folnerSumAvg ({a} : Finset ι) f = f a := by
  simp [folnerSumAvg]

/-- The finite-set average of the identically zero function vanishes. -/
@[simp]
theorem folnerSumAvg_zero (F : Finset ι) : folnerSumAvg F (0 : ι → E) = 0 := by
  simp [folnerSumAvg]

/-- Congruence of `MeasureTheory.folnerSumAvg` for functions agreeing on $F$. -/
theorem folnerSumAvg_congr {F : Finset ι} {f g : ι → E} (h : ∀ i ∈ F, f i = g i) :
    folnerSumAvg F f = folnerSumAvg F g := by
  rw [folnerSumAvg_def, folnerSumAvg_def, Finset.sum_congr rfl h]

/-- Over a nonempty finite set $F$, the average of a constant $c$ equals $c$. -/
theorem folnerSumAvg_const {F : Finset ι} (hF : F.Nonempty) (c : E) :
    folnerSumAvg F (fun _ ↦ c) = c := by
  have hpos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_ne_zero
  rw [folnerSumAvg_def, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hpos, one_smul]

/-- Additivity of `MeasureTheory.folnerSumAvg` in the integrand. -/
theorem folnerSumAvg_add (F : Finset ι) (f g : ι → E) :
    folnerSumAvg F (fun i ↦ f i + g i) = folnerSumAvg F f + folnerSumAvg F g := by
  rw [folnerSumAvg_def, Finset.sum_add_distrib, smul_add, ← folnerSumAvg_def, ← folnerSumAvg_def]

/-- Scalar homogeneity of `MeasureTheory.folnerSumAvg` for scalars commuting with $\mathbb{R}$. -/
theorem folnerSumAvg_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    (c : R) (F : Finset ι) (f : ι → E) :
    folnerSumAvg F (fun i ↦ c • f i) = c • folnerSumAvg F f := by
  rw [folnerSumAvg_def, ← Finset.smul_sum, smul_comm, ← folnerSumAvg_def]

end Module

section GroupModule

variable [AddCommGroup E] [Module ℝ E]

/-- Negation commutes with `MeasureTheory.folnerSumAvg`. -/
theorem folnerSumAvg_neg (F : Finset ι) (f : ι → E) :
    folnerSumAvg F (fun i ↦ -f i) = -folnerSumAvg F f := by
  rw [folnerSumAvg_def, Finset.sum_neg_distrib, smul_neg, ← folnerSumAvg_def]

/-- Subtraction distributes through `MeasureTheory.folnerSumAvg`. -/
theorem folnerSumAvg_sub (F : Finset ι) (f g : ι → E) :
    folnerSumAvg F (fun i ↦ f i - g i) = folnerSumAvg F f - folnerSumAvg F g := by
  simp only [sub_eq_add_neg, folnerSumAvg_add, folnerSumAvg_neg]

end GroupModule

section RealAndNormed

/-- Nonnegativity of `MeasureTheory.folnerSumAvg` for nonnegative real-valued functions. -/
theorem folnerSumAvg_nonneg {F : Finset ι} {g : ι → ℝ} (hg : ∀ i ∈ F, 0 ≤ g i) :
    0 ≤ folnerSumAvg F g := by
  rw [folnerSumAvg_def, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hg)

/-- Pointwise monotonicity of `MeasureTheory.folnerSumAvg` on real-valued functions. -/
theorem folnerSumAvg_mono {F : Finset ι} {g₁ g₂ : ι → ℝ} (h : ∀ i ∈ F, g₁ i ≤ g₂ i) :
    folnerSumAvg F g₁ ≤ folnerSumAvg F g₂ := by
  rw [← sub_nonneg, ← folnerSumAvg_sub]
  exact folnerSumAvg_nonneg fun i hi ↦ sub_nonneg.mpr (h i hi)

/-- Triangle inequality for `MeasureTheory.folnerSumAvg` in a seminormed $\mathbb{R}$-space. -/
theorem norm_folnerSumAvg_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset ι) (f : ι → E) :
    ‖folnerSumAvg F f‖ ≤ folnerSumAvg F (fun i ↦ ‖f i‖) := by
  rw [folnerSumAvg_def, folnerSumAvg_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le F f) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Uniform norm bound for `MeasureTheory.folnerSumAvg` from a pointwise bound $C \ge 0$ on $F$. -/
theorem norm_folnerSumAvg_le_of_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Finset ι} {f : ι → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ F, ‖f i‖ ≤ C) :
    ‖folnerSumAvg F f‖ ≤ C := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simpa using hC
  · exact (norm_folnerSumAvg_le F f).trans
      ((folnerSumAvg_mono hf).trans_eq (folnerSumAvg_const hF C))

/-- Discrete Cauchy--Schwarz inequality for `MeasureTheory.folnerSumAvg`:
$\bigl(|F|^{-1} \sum_{i \in F} g(i)\bigr)^2 \le |F|^{-1} \sum_{i \in F} g(i)^2$. -/
theorem sq_folnerSumAvg_le (F : Finset ι) (g : ι → ℝ) :
    (folnerSumAvg F g) ^ 2 ≤ folnerSumAvg F (fun i ↦ (g i) ^ 2) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    rw [folnerSumAvg_def, folnerSumAvg_def, smul_eq_mul, smul_eq_mul, mul_pow, inv_pow,
      inv_mul_le_iff₀ (pow_pos hpos 2)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ ↦ (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    calc
      (∑ i ∈ F, g i) ^ 2 ≤ (F.card : ℝ) * ∑ i ∈ F, (g i) ^ 2 := hcs
      _ = (F.card : ℝ) ^ 2 * (((F.card : ℝ))⁻¹ * ∑ i ∈ F, (g i) ^ 2) := by
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hpos.ne']

/-- The finite-window average of a $\{0, 1\}$-indicator equals `AddCommGroup.folnerRelDensity`. -/
theorem folnerSumAvg_indicator_one (F : Finset ι) (A : Set ι) :
    folnerSumAvg F (A.indicator fun _ ↦ (1 : ℝ)) = AddCommGroup.folnerRelDensity F A := by
  classical
  rw [AddCommGroup.folnerRelDensity_eq_card_filter_div, folnerSumAvg_def, smul_eq_mul,
    div_eq_inv_mul, Finset.sum_indicator_eq_sum_filter]
  simp

end RealAndNormed

end FolnerSumAvg

/-! ### 2. Følner-generic points, group Koopman eigenfunctions, and ergodic VAdd bridge -/

section GenericAndEigen

/-- A point $y \in Y$ is **generic for $\nu$ along $\Phi$** if empirical averages of every
$f \in C(Y, \mathbb{R})$ along $\Phi_N +_v y$ converge to $\int f\, d\nu$. -/
def IsFolnerGeneric {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [VAdd Γ Y]
    (ν : Measure Y) (Φ : ℕ → Finset Γ) (y : Y) : Prop :=
  ∀ f : C(Y, ℝ),
    Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y)))
      Filter.atTop (nhds (∫ x, f x ∂ν))

/-- Definitional unfolding of `MeasureTheory.IsFolnerGeneric`. -/
theorem isFolnerGeneric_def {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [VAdd Γ Y]
    (ν : Measure Y) (Φ : ℕ → Finset Γ) (y : Y) :
    IsFolnerGeneric ν Φ y =
      ∀ f : C(Y, ℝ),
        Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y)))
          Filter.atTop (nhds (∫ x, f x ∂ν)) := rfl

/-- Logical characterization of `MeasureTheory.IsFolnerGeneric`. -/
@[simp, grind =]
theorem isFolnerGeneric_iff {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [VAdd Γ Y]
    {ν : Measure Y} {Φ : ℕ → Finset Γ} {y : Y} :
    IsFolnerGeneric ν Φ y ↔
      ∀ f : C(Y, ℝ),
        Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y)))
          Filter.atTop (nhds (∫ x, f x ∂ν)) := Iff.rfl

/-- Evaluation of `MeasureTheory.IsFolnerGeneric` on a continuous observable $f$. -/
theorem IsFolnerGeneric.tendsto {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [VAdd Γ Y]
    {ν : Measure Y} {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y) (f : C(Y, ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ y)))
      Filter.atTop (nhds (∫ x, f x ∂ν)) := hy f

/-- Genericity along $\Phi$ passes to any strictly increasing subsequence $\Phi \circ \varphi$. -/
theorem IsFolnerGeneric.comp {Γ Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [VAdd Γ Y]
    {ν : Measure Y} {Φ : ℕ → Finset Γ} {y : Y} (hy : IsFolnerGeneric ν Φ y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsFolnerGeneric ν (Φ ∘ φ) y := fun f ↦ (hy f).comp hφ.tendsto_atTop

/-- Pushforward of `MeasureTheory.IsFolnerGeneric` along a continuous map $\pi : C(Y, Z)$ that
intertwines the $\Gamma$-orbit of $y$. -/
theorem IsFolnerGeneric.map {Γ Y Z : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [VAdd Γ Y] [VAdd Γ Z] {ν : Measure Y} {Φ : ℕ → Finset Γ} {y : Y}
    (hy : IsFolnerGeneric ν Φ y) (π : C(Y, Z)) (heqv : ∀ γ : Γ, π (γ +ᵥ y) = γ +ᵥ π y) :
    IsFolnerGeneric (ν.map π) Φ (π y) := fun g ↦ by
  rw [integral_map π.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  simpa only [ContinuousMap.comp_apply, heqv] using hy (g.comp π)

/-- A function $h : Y \to \mathbb{C}$ is a **Koopman eigenfunction** of the $\Gamma$-action on
$(Y, \mu)$ if $h(\gamma +_v y) = \psi(\gamma) h(y)$ $\mu$-almost everywhere for every $\gamma$. -/
def IsGroupEigenfunction {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    (μ : Measure Y) (h : Y → ℂ) : Prop :=
  ∃ ψ : Γ → ℂ, ∀ γ : Γ, (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h y

/-- Definitional unfolding of `MeasureTheory.IsGroupEigenfunction`. -/
theorem isGroupEigenfunction_def {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    (μ : Measure Y) (h : Y → ℂ) :
    IsGroupEigenfunction (Γ := Γ) μ h =
      ∃ ψ : Γ → ℂ, ∀ γ : Γ, (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h y := rfl

/-- Logical characterization of `MeasureTheory.IsGroupEigenfunction`. -/
@[simp, grind =]
theorem isGroupEigenfunction_iff {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {μ : Measure Y} {h : Y → ℂ} :
    IsGroupEigenfunction (Γ := Γ) μ h ↔
      ∃ ψ : Γ → ℂ, ∀ γ : Γ, (fun y ↦ h (γ +ᵥ y)) =ᵐ[μ] fun y ↦ ψ γ * h y := Iff.rfl

/-- The zero function is a group Koopman eigenfunction. -/
theorem isGroupEigenfunction_zero {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y] (μ : Measure Y) :
    IsGroupEigenfunction (Γ := Γ) μ (0 : Y → ℂ) :=
  ⟨fun _ ↦ 0, fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩

/-- Every constant function $y \mapsto c$ is a group Koopman eigenfunction with eigenvalue $1$. -/
theorem isGroupEigenfunction_const {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    (μ : Measure Y) (c : ℂ) :
    IsGroupEigenfunction (Γ := Γ) μ (fun _ ↦ c) :=
  ⟨fun _ ↦ 1, fun _ ↦ Eventually.of_forall fun _ ↦ (one_mul c).symm⟩

/-- Scalar multiples of group Koopman eigenfunctions are group Koopman eigenfunctions. -/
theorem IsGroupEigenfunction.smul {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {μ : Measure Y} {h : Y → ℂ} (hh : IsGroupEigenfunction (Γ := Γ) μ h) (c : ℂ) :
    IsGroupEigenfunction (Γ := Γ) μ (c • h) := by
  rcases hh with ⟨ψ, hψ⟩
  exact ⟨ψ, fun γ ↦ (hψ γ).mono fun y hy ↦ by simp only [Pi.smul_apply, smul_eq_mul, hy]; ring⟩

/-- Pointwise complex conjugates of group Koopman eigenfunctions are group eigenfunctions. -/
theorem IsGroupEigenfunction.conj {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {μ : Measure Y} {h : Y → ℂ} (hh : IsGroupEigenfunction (Γ := Γ) μ h) :
    IsGroupEigenfunction (Γ := Γ) μ (fun y ↦ conj (h y)) := by
  rcases hh with ⟨ψ, hψ⟩
  exact ⟨fun γ ↦ conj (ψ γ), fun γ ↦ (hψ γ).mono fun y hy ↦ by simp [hy]⟩

/-- Pointwise products of group Koopman eigenfunctions are group Koopman eigenfunctions. -/
theorem IsGroupEigenfunction.mul {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {μ : Measure Y} {h₁ h₂ : Y → ℂ}
    (hh₁ : IsGroupEigenfunction (Γ := Γ) μ h₁) (hh₂ : IsGroupEigenfunction (Γ := Γ) μ h₂) :
    IsGroupEigenfunction (Γ := Γ) μ (fun y ↦ h₁ y * h₂ y) := by
  rcases hh₁ with ⟨ψ₁, hψ₁⟩
  rcases hh₂ with ⟨ψ₂, hψ₂⟩
  refine ⟨fun γ ↦ ψ₁ γ * ψ₂ γ, fun γ ↦ ?_⟩
  filter_upwards [hψ₁ γ, hψ₂ γ] with y hy₁ hy₂
  rw [hy₁, hy₂]; ring

/-- Invariance of `MeasureTheory.IsGroupEigenfunction` under $\mu$-almost-everywhere congruence for
a $\Gamma$-invariant measure $\mu$. -/
theorem IsGroupEigenfunction.congr_ae {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    {μ : Measure Y} [VAddInvariantMeasure Γ Y μ] {h₁ h₂ : Y → ℂ}
    (hh₁ : IsGroupEigenfunction (Γ := Γ) μ h₁) (heq : h₁ =ᵐ[μ] h₂) :
    IsGroupEigenfunction (Γ := Γ) μ h₂ := by
  rcases hh₁ with ⟨ψ, hψ⟩
  refine ⟨ψ, fun γ ↦ ?_⟩
  filter_upwards [(tendsto_vadd_ae μ γ).eventually heq, hψ γ, heq] with y hsh heig h12
  rw [← hsh, heig, h12]

/-- Bridge between `MeasureTheory.IsFamilyErgodic` and `ErgodicVAdd` for measurable additive
actions. -/
theorem isFamilyErgodic_vadd_iff {G Ω : Type*} [MeasurableSpace Ω] [VAdd G Ω]
    [MeasurableConstVAdd G Ω] {μ : Measure Ω} :
    IsFamilyErgodic (fun (g : G) (x : Ω) ↦ g +ᵥ x) μ ↔ ErgodicVAdd G Ω μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun g ↦ measurePreserving_vadd g μ, fun s hs hpre ↦ ?_⟩⟩
  · have : VAddInvariantMeasure G Ω μ :=
      ⟨fun g s hs ↦ (h.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩
    exact ⟨fun hs hpre ↦ h.eventuallyEmptyOrUniv hs.nullMeasurableSet hpre⟩
  · rcases eventuallyEmptyOrUniv_iff.mp
        (aeconst_of_forall_preimage_vadd_ae_eq G hs.nullMeasurableSet hpre) with h1 | h0
    · exact Or.inr (ae_iff.mp h1)
    · exact Or.inl (by simpa using ae_iff.mp h0)

end GenericAndEigen

/-! ### 3. Hilbert-space Mean Ergodic Theorem along abelian Følner sequences -/

section HilbertMeanErgodic

variable {Γ 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The closed submodule $\bigcap_{\gamma \in \Gamma} \ker(U_\gamma - \mathrm{id})$ of vectors fixed
by every linear isometry in a family $U : \Gamma \to H \to_{\ell i} H$. -/
def unitaryFixedSubspace (U : Γ → H →ₗᵢ[𝕜] H) : Submodule 𝕜 H :=
  ⨅ γ : Γ, LinearMap.ker ((U γ).toLinearMap - LinearMap.id)

/-- Definitional unfolding of `MeasureTheory.unitaryFixedSubspace`. -/
theorem unitaryFixedSubspace_def (U : Γ → H →ₗᵢ[𝕜] H) :
    unitaryFixedSubspace U = ⨅ γ : Γ, LinearMap.ker ((U γ).toLinearMap - LinearMap.id) := rfl

/-- Membership characterization for `MeasureTheory.unitaryFixedSubspace`. -/
@[simp, grind =]
theorem mem_unitaryFixedSubspace_iff {U : Γ → H →ₗᵢ[𝕜] H} {v : H} :
    v ∈ unitaryFixedSubspace U ↔ ∀ γ : Γ, U γ v = v := by
  simp [unitaryFixedSubspace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- The joint fixed-point subspace `MeasureTheory.unitaryFixedSubspace` is closed in $H$. -/
theorem isClosed_unitaryFixedSubspace (U : Γ → H →ₗᵢ[𝕜] H) :
    IsClosed (unitaryFixedSubspace U : Set H) := by
  have hset : (unitaryFixedSubspace U : Set H) = ⋂ γ : Γ, {v : H | U γ v = v} := by ext v; simp
  exact hset ▸ isClosed_iInter fun γ ↦ isClosed_eq (U γ).continuous continuous_id

/-- In a complete inner-product space, `MeasureTheory.unitaryFixedSubspace` admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionUnitaryFixedSubspace [CompleteSpace H]
    (U : Γ → H →ₗᵢ[𝕜] H) : (unitaryFixedSubspace U).HasOrthogonalProjection :=
  have : CompleteSpace (unitaryFixedSubspace U) :=
    (isClosed_unitaryFixedSubspace U).completeSpace_coe
  inferInstance

private def coboundarySubmodule (U : Γ → H →ₗᵢ[𝕜] H) : Submodule 𝕜 H :=
  Submodule.span 𝕜 {w : H | ∃ (γ : Γ) (z : H), U γ z - z = w}

private lemma orthogonal_unitaryFixedSubspace_le_closure [AddCommGroup Γ] [CompleteSpace H]
    {U : Γ → H →ₗᵢ[𝕜] H} (hU0 : U 0 = LinearIsometry.id)
    (hUadd : ∀ γ₁ γ₂ : Γ, U (γ₁ + γ₂) = (U γ₁).comp (U γ₂)) :
    (unitaryFixedSubspace U)ᗮ ≤ (coboundarySubmodule U).topologicalClosure := by
  have hle : (coboundarySubmodule U)ᗮ ≤ unitaryFixedSubspace U := by
    intro x hx
    rw [mem_unitaryFixedSubspace_iff]
    intro γ
    have hinv : ∀ y : H, U (-γ) (U γ y) = y := fun y ↦ by
      simpa [neg_add_cancel, hU0] using (DFunLike.congr_fun (hUadd (-γ) γ) y).symm
    have hinv' : ∀ y : H, U γ (U (-γ) y) = y := fun y ↦ by
      simpa [add_neg_cancel, hU0] using (DFunLike.congr_fun (hUadd γ (-γ)) y).symm
    have horth : ∀ z : H, ⟪U (-γ) x - x, z⟫_𝕜 = 0 := fun z ↦ by
      have hx0 : ⟪x, U γ z - z⟫_𝕜 = 0 := inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨γ, z, rfl⟩))
      have hiso : ⟪x, U γ z⟫_𝕜 = ⟪U (-γ) x, z⟫_𝕜 := by
        rw [← (U (-γ)).inner_map_map x (U γ z), hinv z]
      rw [inner_sub_left, ← hiso, ← inner_sub_right, hx0]
    have hzero : U (-γ) x = x := sub_eq_zero.mp (inner_self_eq_zero.mp (horth (U (-γ) x - x)))
    calc U γ x = U γ (U (-γ) x) := by rw [hzero]
      _ = x := hinv' x
  exact (Submodule.orthogonal_le hle).trans_eq (Submodule.orthogonal_orthogonal_eq_closure _)

section Averaging

variable [NormedSpace ℝ H]

/-- Every finite-window average of linear isometries is a contraction:
$\| |F|^{-1} \sum_{\gamma \in F} U_\gamma v \| \le \|v\|$. -/
theorem norm_folnerSumAvg_linearIsometry_le (U : Γ → H →ₗᵢ[𝕜] H) (F : Finset Γ) (v : H) :
    ‖folnerSumAvg F (fun γ ↦ U γ v)‖ ≤ ‖v‖ :=
  norm_folnerSumAvg_le_of_le (norm_nonneg v) fun γ _ ↦ ((U γ).norm_map v).le

/-- Vectors in `MeasureTheory.unitaryFixedSubspace` are fixed by nonempty finite-window averages. -/
theorem folnerSumAvg_linearIsometry_eq_self {U : Γ → H →ₗᵢ[𝕜] H} {F : Finset Γ}
    (hF : F.Nonempty) {v : H} (hv : v ∈ unitaryFixedSubspace U) :
    folnerSumAvg F (fun γ ↦ U γ v) = v := by
  rw [folnerSumAvg_congr fun γ _ ↦ mem_unitaryFixedSubspace_iff.mp hv γ]
  exact folnerSumAvg_const hF v

/-- Along any Følner sequence $\Phi$ in an abelian group $\Gamma$, Følner averages of every
coboundary $U_{\gamma_0} z - z$ converge to $0$ in norm. -/
theorem tendsto_folnerSumAvg_coboundary_zero [AddCommGroup Γ] {U : Γ → H →ₗᵢ[𝕜] H}
    (hUadd : ∀ γ₁ γ₂ : Γ, U (γ₁ + γ₂) = (U γ₁).comp (U γ₂))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (γ₀ : Γ) (z : H) :
    Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ U γ (U γ₀ z - z)))
      Filter.atTop (nhds 0) := by
  classical
  have hbound : ∀ F : Finset Γ, F.Nonempty →
      ‖folnerSumAvg F (fun γ ↦ U γ (U γ₀ z - z))‖ ≤
        2 * (1 - (((F : Set Γ) ∩ ((γ₀ + ·) '' (F : Set Γ))).ncard : ℝ) / (F.card : ℝ)) * ‖z‖ := by
    intro F hF
    rw [AddCommGroup.ncard_inter_image_add_eq_card]
    set F' := F.image (γ₀ + ·)
    have hcard : F'.card = F.card := Finset.card_image_of_injective F (add_right_injective γ₀)
    have hsum_shift : ∑ γ ∈ F, U γ (U γ₀ z) = ∑ x ∈ F', U x z := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ add_right_injective γ₀ h]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [add_comm γ₀ γ]
      exact (DFunLike.congr_fun (hUadd γ γ₀) z).symm
    have hsum_diff : ∑ γ ∈ F, U γ (U γ₀ z - z) =
        ∑ x ∈ F' \ F, U x z - ∑ x ∈ F \ F', U x z := by
      have h1 : ∑ x ∈ F', U x z = ∑ x ∈ F' \ F, U x z + ∑ x ∈ F' ∩ F, U x z := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F' F), Finset.sdiff_union_inter]
      have h2 : ∑ x ∈ F, U x z = ∑ x ∈ F \ F', U x z + ∑ x ∈ F' ∩ F, U x z := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter F F'),
          Finset.sdiff_union_inter]
      simp_rw [map_sub, Finset.sum_sub_distrib, hsum_shift, h1, h2, add_sub_add_right_eq_sub]
    have hnorm_sum : ‖∑ γ ∈ F, U γ (U γ₀ z - z)‖ ≤
        ((F' \ F).card + (F \ F').card : ℝ) * ‖z‖ := by
      rw [hsum_diff]
      have ha : ‖∑ x ∈ F' \ F, U x z‖ ≤ (F' \ F).card * ‖z‖ := (norm_sum_le _ _).trans (by simp)
      have hb : ‖∑ x ∈ F \ F', U x z‖ ≤ (F \ F').card * ‖z‖ := (norm_sum_le _ _).trans (by simp)
      linarith [norm_sub_le (∑ x ∈ F' \ F, U x z) (∑ x ∈ F \ F', U x z)]
    have hs1 := Finset.card_sdiff_add_card_inter F' F
    have hs2 := Finset.card_sdiff_add_card_inter F F'
    rw [hcard, Finset.inter_comm] at hs1
    have hcards : ((F' \ F).card + (F \ F').card : ℝ) = 2 * ((F.card : ℝ) - (F ∩ F').card) := by
      have hnat : (F' \ F).card + (F \ F').card + 2 * (F ∩ F').card = 2 * F.card := by omega
      have hreal : ((F' \ F).card + (F \ F').card + 2 * (F ∩ F').card : ℝ) =
          2 * (F.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    rw [folnerSumAvg_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    calc
      ((F.card : ℝ))⁻¹ * ‖∑ γ ∈ F, U γ (U γ₀ z - z)‖
        ≤ ((F.card : ℝ))⁻¹ * (((F' \ F).card + (F \ F').card : ℝ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hpos.le)
      _ = 2 * (1 - ((F ∩ F').card : ℝ) / (F.card : ℝ)) * ‖z‖ := by rw [hcards]; field_simp
  have hrhs : Tendsto
      (fun N ↦ 2 * (1 - (((Φ N : Set Γ) ∩ ((γ₀ + ·) '' (Φ N : Set Γ))).ncard : ℝ) /
        ((Φ N).card : ℝ)) * ‖z‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hΦ.tendsto_inter_div γ₀)).const_mul 2).mul_const ‖z‖
  exact squeeze_zero_norm (fun N ↦ hbound (Φ N) (hΦ.nonempty N)) hrhs

/-- **Hilbert-space Mean Ergodic Theorem along abelian Følner sequences**: for any isometric action
$U : \Gamma \to H \to_{\ell i} H$ of an abelian group $\Gamma$ on a Hilbert space $H$ and any
Følner sequence $\Phi$, the averages $|\Phi_N|^{-1} \sum_{\gamma \in \Phi_N} U_\gamma v$ converge
in norm to the orthogonal projection of $v$ onto `MeasureTheory.unitaryFixedSubspace`. -/
theorem tendsto_folnerSumAvg_orthogonalProjection [AddCommGroup Γ] [CompleteSpace H]
    [IsScalarTower ℝ 𝕜 H] {U : Γ → H →ₗᵢ[𝕜] H} (hU0 : U 0 = LinearIsometry.id)
    (hUadd : ∀ γ₁ γ₂ : Γ, U (γ₁ + γ₂) = (U γ₁).comp (U γ₂))
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (v : H) :
    Filter.Tendsto (fun N : ℕ ↦ folnerSumAvg (Φ N) (fun γ ↦ U γ v))
      Filter.atTop (nhds ((unitaryFixedSubspace U).starProjection v)) := by
  have : SMulCommClass ℝ 𝕜 H :=
    ⟨fun r c x ↦ by rw [← algebraMap_smul 𝕜 r (c • x), ← algebraMap_smul 𝕜 r x, smul_smul,
      smul_smul, Algebra.commutes]⟩
  have hspan : ∀ w ∈ coboundarySubmodule U,
      Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ U γ w)) atTop (𝓝 0) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨γ₀, z, rfl⟩
      exact tendsto_folnerSumAvg_coboundary_zero hUadd hΦ γ₀ z
    | zero =>
      simp only [map_zero]
      exact tendsto_const_nhds.congr fun N ↦ (folnerSumAvg_zero (Φ N)).symm
    | add x y _ _ ihx ihy => simpa only [map_add, folnerSumAvg_add, add_zero] using ihx.add ihy
    | smul c x _ ihx => simpa only [map_smul, folnerSumAvg_smul, smul_zero] using ihx.const_smul c
  have hclos : ∀ w ∈ (coboundarySubmodule U).topologicalClosure,
      Tendsto (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ U γ w)) atTop (𝓝 0) := by
    intro w hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw_cl : w ∈ closure (coboundarySubmodule U : Set H) := hw
    obtain ⟨w₀, hw₀, hdist⟩ := Metric.mem_closure_iff.mp hw_cl (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hdist
    filter_upwards [(Metric.tendsto_nhds.mp (hspan w₀ hw₀)) (ε / 2) (half_pos hε)] with N hN
    rw [dist_zero_right] at hN ⊢
    have hsplit : folnerSumAvg (Φ N) (fun γ ↦ U γ w) =
        folnerSumAvg (Φ N) (fun γ ↦ U γ (w - w₀)) + folnerSumAvg (Φ N) (fun γ ↦ U γ w₀) := by
      rw [← folnerSumAvg_add]
      exact folnerSumAvg_congr fun γ _ ↦ by simp [sub_add_cancel]
    have hle1 := norm_add_le (folnerSumAvg (Φ N) (fun γ ↦ U γ (w - w₀)))
      (folnerSumAvg (Φ N) (fun γ ↦ U γ w₀))
    have hle2 := norm_folnerSumAvg_linearIsometry_le U (Φ N) (w - w₀)
    rw [hsplit]; linarith
  set p := (unitaryFixedSubspace U).starProjection v
  have hp_mem : p ∈ unitaryFixedSubspace U := Submodule.starProjection_apply_mem _ v
  have hq_mem : v - p ∈ (unitaryFixedSubspace U)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hq_lim := hclos (v - p) (orthogonal_unitaryFixedSubspace_le_closure hU0 hUadd hq_mem)
  have heq : (fun N ↦ folnerSumAvg (Φ N) (fun γ ↦ U γ v)) =
      fun N ↦ p + folnerSumAvg (Φ N) (fun γ ↦ U γ (v - p)) := funext fun N ↦ by
    calc folnerSumAvg (Φ N) (fun γ ↦ U γ v)
      _ = folnerSumAvg (Φ N) (fun γ ↦ U γ p + U γ (v - p)) :=
        folnerSumAvg_congr fun γ _ ↦ by rw [← map_add, add_sub_cancel]
      _ = p + folnerSumAvg (Φ N) (fun γ ↦ U γ (v - p)) := by
        rw [folnerSumAvg_add, folnerSumAvg_linearIsometry_eq_self (hΦ.nonempty N) hp_mem]
  rw [heq]
  simpa using tendsto_const_nhds.add hq_lim

end Averaging

end HilbertMeanErgodic

/-! ### 4. Subsequence generic points on compact metrizable spaces -/

section SubsequenceGeneric

private noncomputable def koopmanIsometry {Γ Y : Type*} (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace Y]
    [VAdd Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y) [VAddInvariantMeasure Γ Y ν] (γ : Γ) :
    Lp 𝕜 2 ν →ₗᵢ[𝕜] Lp 𝕜 2 ν :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (γ +ᵥ ·) (measurePreserving_vadd γ ν)

private lemma coeFn_koopmanIsometry {Γ Y : Type*} (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace Y]
    [VAdd Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (γ : Γ) (f : Lp 𝕜 2 ν) :
    (koopmanIsometry 𝕜 ν γ f : Y → 𝕜) =ᵐ[ν] fun y ↦ f (γ +ᵥ y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_vadd γ ν)

private lemma koopmanIsometry_zero {Γ Y : Type*} (𝕜 : Type*) [RCLike 𝕜] [AddGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y)
    [VAddInvariantMeasure Γ Y ν] :
    koopmanIsometry 𝕜 ν (0 : Γ) = LinearIsometry.id := by
  ext f : 1
  rw [Lp.ext_iff]
  filter_upwards [coeFn_koopmanIsometry 𝕜 ν (0 : Γ) f] with y hy
  rw [hy, zero_vadd]; rfl

private lemma koopmanIsometry_add {Γ Y : Type*} (𝕜 : Type*) [RCLike 𝕜] [AddCommGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y)
    [VAddInvariantMeasure Γ Y ν] (γ₁ γ₂ : Γ) :
    koopmanIsometry 𝕜 ν (γ₁ + γ₂) = (koopmanIsometry 𝕜 ν γ₁).comp (koopmanIsometry 𝕜 ν γ₂) := by
  ext f : 1
  rw [Lp.ext_iff]
  filter_upwards [coeFn_koopmanIsometry 𝕜 ν (γ₁ + γ₂) f,
    coeFn_koopmanIsometry 𝕜 ν γ₁ (koopmanIsometry 𝕜 ν γ₂ f),
    (measurePreserving_vadd γ₁ ν).quasiMeasurePreserving.ae (coeFn_koopmanIsometry 𝕜 ν γ₂ f)]
    with y h12 h1 h2
  change koopmanIsometry 𝕜 ν (γ₁ + γ₂) f y = koopmanIsometry 𝕜 ν γ₁ (koopmanIsometry 𝕜 ν γ₂ f) y
  have h2' : koopmanIsometry 𝕜 ν γ₂ f (γ₁ +ᵥ y) = f (γ₂ +ᵥ (γ₁ +ᵥ y)) := h2
  rw [h12, h1, h2', ← add_vadd, add_comm]

private lemma koopmanIsometry_neg_apply {Γ Y : Type*} (𝕜 : Type*) [RCLike 𝕜] [AddCommGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y)
    [VAddInvariantMeasure Γ Y ν] (γ : Γ) (f : Lp 𝕜 2 ν) :
    koopmanIsometry 𝕜 ν (-γ) (koopmanIsometry 𝕜 ν γ f) = f := by
  simpa [neg_add_cancel, koopmanIsometry_zero] using
    (DFunLike.congr_fun (koopmanIsometry_add 𝕜 ν (-γ) γ) f).symm

/-- **$L^2$ Mean Ergodic Theorem for ergodic additive group actions**: for an ergodic
probability-preserving measurable action of an abelian group $\Gamma$ on $(Y, \nu)$ and a Følner
sequence $\Phi$, the $L^2(\nu)$ Følner averages of every $f \in L^2(\nu; \mathbb{R})$ converge to
the constant function $\int f\, d\nu$. -/
theorem tendsto_Lp_folnerSumAvg_const_of_ergodicVAdd {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ErgodicVAdd Γ Y ν]
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) (f : Lp ℝ 2 ν) :
    Filter.Tendsto
      (fun N : ℕ ↦ folnerSumAvg (Φ N)
        (fun γ ↦ Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) f))
      Filter.atTop (nhds ((memLp_const (∫ x, f x ∂ν)).toLp (fun _ ↦ ∫ x, f x ∂ν))) := by
  let U := koopmanIsometry (Γ := Γ) ℝ ν
  have hmet := tendsto_folnerSumAvg_orthogonalProjection
    (koopmanIsometry_zero ℝ ν) (koopmanIsometry_add ℝ ν) hΦ f
  suffices hproj : (unitaryFixedSubspace U).starProjection f =
      (memLp_const (∫ x, f x ∂ν)).toLp (fun _ ↦ ∫ x, f x ∂ν) by rwa [hproj] at hmet
  set w := (unitaryFixedSubspace U).starProjection f
  have hw_mem : w ∈ unitaryFixedSubspace U := Submodule.starProjection_apply_mem _ f
  have hfam : IsFamilyErgodic (fun (γ : Γ) (y : Y) ↦ γ +ᵥ y) ν :=
    isFamilyErgodic_vadd_iff.mpr inferInstance
  have hw_inv : ∀ γ : Γ, (w : Y → ℝ) ∘ (γ +ᵥ ·) =ᵐ[ν] w := fun γ ↦ by
    have heq : koopmanIsometry ℝ ν γ w = w := mem_unitaryFixedSubspace_iff.mp hw_mem γ
    exact (coeFn_koopmanIsometry ℝ ν γ w).symm.trans (by rw [heq])
  obtain ⟨c, hc⟩ := hfam.ae_const_of_invariant_aestronglyMeasurable (Lp.aestronglyMeasurable w)
    hw_inv
  set oneLp : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hone_ae : (oneLp : Y → ℝ) =ᵐ[ν] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hone_mem : oneLp ∈ unitaryFixedSubspace U := by
    rw [mem_unitaryFixedSubspace_iff]
    intro γ
    rw [Lp.ext_iff]
    filter_upwards [coeFn_koopmanIsometry ℝ ν γ oneLp,
      (measurePreserving_vadd γ ν).quasiMeasurePreserving.ae hone_ae, hone_ae] with y h1 h2 h3
    have h2' : oneLp (γ +ᵥ y) = 1 := h2
    rw [h1, h2', h3]
  have horth : ⟪f - w, oneLp⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero f oneLp hone_mem
  have hinner_eq : ⟪w, oneLp⟫_ℝ = ⟪f, oneLp⟫_ℝ :=
    (sub_eq_zero.mp (by rwa [inner_sub_left] at horth)).symm
  have hw_int : ⟪w, oneLp⟫_ℝ = c := by
    rw [L2.inner_def]
    have hae : (fun y ↦ inner ℝ (w y) (oneLp y)) =ᵐ[ν] fun _ ↦ c := by
      filter_upwards [hc, hone_ae] with y hy h1
      rw [RCLike.inner_apply, hy, h1]; simp
    rw [integral_congr_ae hae, integral_const]; simp
  have hf_int : ⟪f, oneLp⟫_ℝ = ∫ x, f x ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae (hone_ae.mono fun y h1 ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, h1]; simp
  have hc_eq : c = ∫ x, f x ∂ν := hw_int.symm.trans (hinner_eq.trans hf_int)
  rw [Lp.ext_iff]
  have hconst_eq : (Function.const Y c : Y → ℝ) =ᵐ[ν] fun _ ↦ ∫ x, f x ∂ν :=
    Eventually.of_forall fun _ ↦ hc_eq
  exact (hc.trans hconst_eq).trans (MemLp.coeFn_toLp _).symm

private lemma coeFn_folnerSumAvg_koopman {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] (ν : Measure Y) [VAddInvariantMeasure Γ Y ν]
    (F : Finset Γ) {f : Y → ℝ} (hf : MemLp f 2 ν) :
    ((folnerSumAvg F (fun γ ↦
        Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) (hf.toLp f)) :
        Lp ℝ 2 ν) : Y → ℝ) =ᵐ[ν]
      fun y ↦ folnerSumAvg F (fun γ ↦ f (γ +ᵥ y)) := by
  classical
  let g (γ : Γ) : Lp ℝ 2 ν :=
    Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) (hf.toLp f)
  have hsum : ((∑ γ ∈ F, g γ : Lp ℝ 2 ν) : Y → ℝ) =ᵐ[ν] fun y ↦ ∑ γ ∈ F, f (γ +ᵥ y) := by
    induction F using Finset.induction_on with
    | empty => exact Lp.coeFn_zero ℝ 2 ν
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      filter_upwards [Lp.coeFn_add (g a) (∑ γ ∈ s, g γ),
        Lp.coeFn_compMeasurePreserving (hf.toLp f) (measurePreserving_vadd a ν),
        (measurePreserving_vadd a ν).quasiMeasurePreserving.ae hf.coeFn_toLp, ih]
        with y hadd hcomp ha hsum_s
      have hadd' : ((g a + ∑ γ ∈ s, g γ : Lp ℝ 2 ν) : Y → ℝ) y =
          (g a : Y → ℝ) y + ((∑ γ ∈ s, g γ : Lp ℝ 2 ν) : Y → ℝ) y := hadd
      have hcomp' : (g a : Y → ℝ) y = (hf.toLp f : Y → ℝ) (a +ᵥ y) := hcomp
      have ha' : (hf.toLp f : Y → ℝ) (a +ᵥ y) = f (a +ᵥ y) := ha
      rw [hadd', hcomp', ha', hsum_s]
  rw [folnerSumAvg_def]
  filter_upwards [Lp.coeFn_smul (((F.card : ℝ))⁻¹) (∑ γ ∈ F, g γ), hsum] with y hsmul hy
  have hsmul' : ((((F.card : ℝ))⁻¹ • ∑ γ ∈ F, g γ : Lp ℝ 2 ν) : Y → ℝ) y =
      ((F.card : ℝ))⁻¹ • ((∑ γ ∈ F, g γ : Lp ℝ 2 ν) : Y → ℝ) y := hsmul
  rw [folnerSumAvg_def, hsmul', hy]

private lemma exists_subseq_ae_tendsto_single {Γ Y : Type*} [AddCommGroup Γ]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ErgodicVAdd Γ Y ν]
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) (f : C(Y, ℝ)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ y ∂ν, Tendsto (fun i ↦ folnerSumAvg (Ψ (ψ i)) (fun γ ↦ f (γ +ᵥ y)))
        atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hf_mem : MemLp f 2 ν :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
  set c := ∫ x, f x ∂ν
  have hc_eq : ∫ x, (hf_mem.toLp f) x ∂ν = c := integral_congr_ae hf_mem.coeFn_toLp
  have hL2 := tendsto_Lp_folnerSumAvg_const_of_ergodicVAdd ν hΨ (hf_mem.toLp f)
  rw [hc_eq] at hL2
  set cLp : Lp ℝ 2 ν := (memLp_const c).toLp (fun _ ↦ c)
  let avgLp (N : ℕ) : Lp ℝ 2 ν := folnerSumAvg (Ψ N)
    (fun γ ↦ Lp.compMeasurePreserving (γ +ᵥ ·) (measurePreserving_vadd γ ν) (hf_mem.toLp f))
  have heLp : Tendsto (fun N ↦
      eLpNorm ((fun y ↦ folnerSumAvg (Ψ N) (fun γ ↦ f (γ +ᵥ y))) - fun _ ↦ c) 2 ν)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N ↦ ‖avgLp N - cLp‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hL2
    have hofReal : Tendsto (fun N ↦ ENNReal.ofReal ‖avgLp N - cLp‖) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    refine hofReal.congr fun N ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (avgLp N - cLp)).ne]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (avgLp N) cLp, coeFn_folnerSumAvg_koopman ν (Ψ N) hf_mem,
      MemLp.coeFn_toLp (memLp_const c)] with y hsub havg hc_fn
    have hsub' : ((avgLp N - cLp : Lp ℝ 2 ν) : Y → ℝ) y =
        (avgLp N : Y → ℝ) y - (cLp : Y → ℝ) y := hsub
    rw [hsub', havg, hc_fn]; rfl
  exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero heLp).exists_seq_tendsto_ae

/-- **Existence of Følner-generic points along a subsequence**: for any ergodic
probability-preserving continuous action of an abelian group $\Gamma$ on a compact metrizable
Borel space $(Y, \nu)$ and any Følner sequence $\Phi$, there exists a strictly increasing
subsequence $\Phi \circ \varphi$ along which $\nu$-almost every point is generic for $\nu$. -/
theorem exists_subseq_ae_isFolnerGeneric {Γ Y : Type*} [AddCommGroup Γ]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ErgodicVAdd Γ Y ν]
    {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂ν, IsFolnerGeneric ν (Φ ∘ φ) y := by
  let D : ℕ → C(Y, ℝ) := TopologicalSpace.denseSeq C(Y, ℝ)
  have hdense : DenseRange D := TopologicalSpace.denseRange_denseSeq C(Y, ℝ)
  let step : ∀ (k : ℕ) (σ : { s : ℕ → ℕ // StrictMono s }),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ᵐ y ∂ν, Tendsto (fun i ↦ folnerSumAvg ((Φ ∘ σ.val) (ψ i)) (fun γ ↦ D k (γ +ᵥ y)))
          atTop (𝓝 (∫ x, D k x ∂ν)) :=
    fun k σ ↦ exists_subseq_ae_tendsto_single ν (hΦ.comp σ.property) (D k)
  let nextSub (k : ℕ) (σ : { s : ℕ → ℕ // StrictMono s }) : { s : ℕ → ℕ // StrictMono s } :=
    ⟨σ.val ∘ (step k σ).choose, σ.property.comp (step k σ).choose_spec.1⟩
  let stage : ℕ → { s : ℕ → ℕ // StrictMono s } :=
    fun k ↦ Nat.rec (nextSub 0 ⟨id, strictMono_id⟩) (fun m prev ↦ nextSub (m + 1) prev) k
  have hstage_ae : ∀ k : ℕ, ∀ᵐ y ∂ν,
      Tendsto (fun i ↦ folnerSumAvg (Φ ((stage k).val i)) (fun γ ↦ D k (γ +ᵥ y)))
        atTop (𝓝 (∫ x, D k x ∂ν)) := fun k ↦ by
    cases k with
    | zero => exact (step 0 ⟨id, strictMono_id⟩).choose_spec.2
    | succ m => exact (step (m + 1) (stage m)).choose_spec.2
  have hstage_tail : ∀ k d : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (stage (k + d)).val = (stage k).val ∘ ρ := by
    intro k d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      let ψ := (step (k + d + 1) (stage (k + d))).choose
      have hψ : StrictMono ψ := (step (k + d + 1) (stage (k + d))).choose_spec.1
      refine ⟨ρ ∘ ψ, hρ.comp hψ, ?_⟩
      change (stage (k + d)).val ∘ ψ = (stage k).val ∘ (ρ ∘ ψ)
      rw [heq]; rfl
  let φ : ℕ → ℕ := fun n ↦ (stage n).val n
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    let ψ := (step (n + 1) (stage n)).choose
    have hψ : StrictMono ψ := (step (n + 1) (stage n)).choose_spec.1
    change (stage n).val n < (stage n).val (ψ (n + 1))
    exact (stage n).property (Nat.lt_succ_self n |>.trans_le (hψ.id_le (n + 1)))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr hstage_ae] with y hy
  intro f
  have hD_diag : ∀ k : ℕ,
      Tendsto (fun n ↦ folnerSumAvg (Φ (φ n)) (fun γ ↦ D k (γ +ᵥ y)))
        atTop (𝓝 (∫ x, D k x ∂ν)) := fun k ↦ by
    have htail : ∀ d : ℕ, ∃ m ≥ k + d, φ (k + d) = (stage k).val m := fun d ↦ by
      rcases hstage_tail k d with ⟨ρ, hρ, heq⟩
      exact ⟨ρ (k + d), hρ.id_le (k + d), congrFun heq (k + d)⟩
    choose idx hidx_ge hidx_eq using htail
    let α : ℕ → ℕ := fun n ↦ if n < k then n else idx (n - k)
    have hα_ge : ∀ n : ℕ, n ≤ α n := fun n ↦ by
      by_cases hn : n < k
      · simp [α, hn]
      · simp only [α, hn, ↓reduceIte]
        have := hidx_ge (n - k)
        omega
    refine ((hy k).comp (tendsto_atTop_mono hα_ge tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnot : ¬ n < k := not_lt.mpr hn
    have hk : k + (n - k) = n := Nat.add_sub_of_le hn
    simp only [Function.comp_apply, α, hnot, ↓reduceIte]
    rw [← hidx_eq (n - k), hk]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hdense f (ε / 3) (by positivity)
  rw [dist_comm, dist_eq_norm] at hk
  have hnorm_symm : ‖f - D k‖ < ε / 3 := by rwa [norm_sub_rev]
  have hint_diff : |∫ x, f x ∂ν - ∫ x, D k x ∂ν| ≤ ‖f - D k‖ := by
    have hf_int : Integrable f ν := (MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (.of_forall f.norm_coe_le_norm)).integrable one_le_two
    have hD_int : Integrable (D k) ν := (MemLp.of_bound (D k).continuous.aestronglyMeasurable ‖D k‖
      (.of_forall (D k).norm_coe_le_norm)).integrable one_le_two
    rw [← integral_sub hf_int hD_int, ← Real.norm_eq_abs]
    calc
      ‖∫ x, (f x - D k x) ∂ν‖ ≤ ∫ x, ‖f x - D k x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖f - D k‖ ∂ν := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (.of_forall fun x ↦ (f - D k).norm_coe_le_norm x)
      _ = ‖f - D k‖ := by simp
  filter_upwards [(Metric.tendsto_nhds.mp (hD_diag k)) (ε / 3) (by positivity)] with n hn
  dsimp only [Function.comp_apply]
  rw [Real.dist_eq] at hn ⊢
  have havg_diff :
      |folnerSumAvg (Φ (φ n)) (fun γ ↦ f (γ +ᵥ y)) -
        folnerSumAvg (Φ (φ n)) (fun γ ↦ D k (γ +ᵥ y))| ≤ ‖f - D k‖ := by
    rw [← folnerSumAvg_sub, ← Real.norm_eq_abs]
    exact norm_folnerSumAvg_le_of_le (norm_nonneg _) fun γ _ ↦ (f - D k).norm_coe_le_norm (γ +ᵥ y)
  have htri : |folnerSumAvg (Φ (φ n)) (fun γ ↦ f (γ +ᵥ y)) - ∫ x, f x ∂ν| ≤
      |folnerSumAvg (Φ (φ n)) (fun γ ↦ f (γ +ᵥ y)) -
        folnerSumAvg (Φ (φ n)) (fun γ ↦ D k (γ +ᵥ y))| +
      |folnerSumAvg (Φ (φ n)) (fun γ ↦ D k (γ +ᵥ y)) - ∫ x, D k x ∂ν| +
      |∫ x, D k x ∂ν - ∫ x, f x ∂ν| := by
    set a := folnerSumAvg (Φ (φ n)) (fun γ ↦ f (γ +ᵥ y))
    set b := folnerSumAvg (Φ (φ n)) (fun γ ↦ D k (γ +ᵥ y))
    set Ia := ∫ x, f x ∂ν
    set Ib := ∫ x, D k x ∂ν
    have heq : a - Ia = (a - b) + ((b - Ib) + (Ib - Ia)) := by ring
    rw [heq]
    linarith [abs_add_le (a - b) ((b - Ib) + (Ib - Ia)), abs_add_le (b - Ib) (Ib - Ia)]
  rw [abs_sub_comm (∫ x, D k x ∂ν)] at htri
  linarith

end SubsequenceGeneric

/-! ### 5. Koopman--von Neumann / Wiener correlation decay -/

section WienerKoopman

private noncomputable def complexConjCLM : ℂ →SL[starRingEnd ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := starRingEnd ℂ, map_add' := map_add _, map_smul' := fun c z ↦ map_mul _ c z }
    1 fun z ↦ by simp

private noncomputable def conjLpCLM {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) :
    Lp ℂ 2 μ →SL[starRingEnd ℂ] Lp ℂ 2 μ :=
  complexConjCLM.compLpL 2 μ

private lemma coeFn_conjLpCLM {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Lp ℂ 2 μ) :
    (conjLpCLM μ f : Y → ℂ) =ᵐ[μ] fun y ↦ conj (f y) :=
  complexConjCLM.coeFn_compLpL f

private lemma conjLpCLM_involutive {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Lp ℂ 2 μ) : conjLpCLM μ (conjLpCLM μ f) = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLpCLM μ (conjLpCLM μ f), coeFn_conjLpCLM μ f] with y h1 h2
  simp [h1, h2]

private lemma inner_conjLpCLM {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f g : Lp ℂ 2 μ) : ⟪conjLpCLM μ f, conjLpCLM μ g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjLpCLM μ f, coeFn_conjLpCLM μ g] with y hf hg
  simp [hf, hg]

private noncomputable def conjHilbertBasis {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) : HilbertBasis ι ℂ (Lp ℂ 2 μ) :=
  have horth : Orthonormal ℂ (fun i ↦ conjLpCLM μ (b i)) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_conjLpCLM, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs <;> simp
  HilbertBasis.mkOfOrthogonalEqBot horth <| by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hrepr : b.repr (conjLpCLM μ x) = 0 := lp.ext <| funext fun i ↦ by
      rw [b.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
      have hi := hx (conjLpCLM μ (b i)) (Submodule.subset_span ⟨i, rfl⟩)
      have h1 := inner_conjLpCLM μ (b i) (conjLpCLM μ x)
      rw [conjLpCLM_involutive, hi] at h1
      exact (RingHom.injective (starRingEnd ℂ)) (by simpa using h1.symm)
    have h0 : conjLpCLM μ x = 0 := b.repr.injective (by simpa using hrepr)
    simpa [conjLpCLM_involutive] using congrArg (conjLpCLM μ) h0

private noncomputable def kernelOp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (K : Lp ℂ 2 (μ.prod μ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let H := Lp ℂ 2 μ
  let L₁ : H →L[ℂ] StrongDual ℂ H :=
    (ContinuousLinearMap.compL ℂ H (Lp ℂ 2 (μ.prod μ)) ℂ (innerSL ℂ K)).comp
      (Lp.prodMulL ℂ).flip
  ((InnerProductSpace.toDual ℂ H).symm : StrongDual ℂ H →SL[starRingEnd ℂ] H).comp
    (L₁.comp (conjLpCLM μ))

private lemma inner_kernelOp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (K : Lp ℂ 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    ⟪kernelOp K f, g⟫_ℂ = ⟪K, Lp.prodMul g (conjLpCLM μ f)⟫_ℂ := by
  change (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ) (kernelOp K f)) g = _
  simp [kernelOp]

private lemma isCompactOperator_kernelOp {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [SigmaFinite μ] (K : Lp ℂ 2 (μ.prod μ)) : IsCompactOperator (kernelOp K) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let B := b.prod (conjHilbertBasis b)
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  have henergy : (kernelOp K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
    rw [(kernelOp K).hilbertSchmidtEnergy_eq_tsum_tsum b b, _root_.tsum_comm,
      ← _root_.tsum_prod' (f := fun p : ι × ι ↦ ‖⟪b p.1, kernelOp K (b p.2)⟫_ℂ‖ₑ ^ 2),
      ← B.tsum_eNorm_inner_sq K]
    refine tsum_congr fun p ↦ ?_
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm, inner_kernelOp, norm_inner_symm]
    dsimp only [B]
    rw [HilbertBasis.prod_apply]
    simp [conjHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [henergy]
  exact ENNReal.pow_ne_top eNorm_ne_top

private lemma conjLpCLM_koopman {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    [MeasurableConstVAdd Γ Y] (μ : Measure Y) [VAddInvariantMeasure Γ Y μ]
    (γ : Γ) (f : Lp ℂ 2 μ) :
    conjLpCLM μ (koopmanIsometry ℂ μ γ f) = koopmanIsometry ℂ μ γ (conjLpCLM μ f) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLpCLM μ (koopmanIsometry ℂ μ γ f), coeFn_koopmanIsometry ℂ μ γ f,
    coeFn_koopmanIsometry ℂ μ γ (conjLpCLM μ f),
    (measurePreserving_vadd γ μ).quasiMeasurePreserving.ae (coeFn_conjLpCLM μ f)]
    with y h1 h2 h3 h4
  have h4' : conjLpCLM μ f (γ +ᵥ y) = conj (f (γ +ᵥ y)) := h4
  rw [h1, h2, h3, h4']

private lemma prod_koopman_prodMul {Γ Y : Type*} [MeasurableSpace Y] [VAdd Γ Y]
    [MeasurableConstVAdd Γ Y] (μ : Measure Y) [SigmaFinite μ] [VAddInvariantMeasure Γ Y μ]
    (γ : Γ) (a b : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (Prod.map (γ +ᵥ ·) (γ +ᵥ ·))
      ((measurePreserving_vadd γ μ).prod (measurePreserving_vadd γ μ)) (Lp.prodMul a b) =
      Lp.prodMul (koopmanIsometry ℂ μ γ a) (koopmanIsometry ℂ μ γ b) := by
  rw [Lp.ext_iff]
  have hmp := (measurePreserving_vadd γ μ).prod (measurePreserving_vadd γ μ)
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul a b) hmp,
    hmp.quasiMeasurePreserving.ae (Lp.coeFn_prodMul a b),
    Lp.coeFn_prodMul (koopmanIsometry ℂ μ γ a) (koopmanIsometry ℂ μ γ b),
    (Measure.quasiMeasurePreserving_fst (ν := μ)).ae (coeFn_koopmanIsometry ℂ μ γ a),
    (Measure.quasiMeasurePreserving_snd (μ := μ)).ae (coeFn_koopmanIsometry ℂ μ γ b)]
    with p hp1 hp2 hp3 ha hb
  have ha' : koopmanIsometry ℂ μ γ a p.1 = a (γ +ᵥ p.1) := ha
  have hb' : koopmanIsometry ℂ μ γ b p.2 = b (γ +ᵥ p.2) := hb
  dsimp only [Prod.map_fst, Prod.map_snd] at hp2
  rw [hp1, Function.comp_apply, hp2, hp3, ha', hb']

private lemma kernelOp_comm_koopman {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y} [SigmaFinite μ]
    [VAddInvariantMeasure Γ Y μ] {K : Lp ℂ 2 (μ.prod μ)}
    (hK : ∀ γ : Γ,
      Lp.compMeasurePreserving (Prod.map (γ +ᵥ ·) (γ +ᵥ ·))
        ((measurePreserving_vadd γ μ).prod (measurePreserving_vadd γ μ)) K = K)
    (γ : Γ) :
    kernelOp K ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
      (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L kernelOp K := by
  ext f : 1
  refine ext_inner_right ℂ fun g ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hadj_U : ⟪koopmanIsometry ℂ μ γ (kernelOp K f), g⟫_ℂ =
      ⟪kernelOp K f, koopmanIsometry ℂ μ (-γ) g⟫_ℂ := by
    rw [← (koopmanIsometry ℂ μ (-γ)).inner_map_map, koopmanIsometry_neg_apply]
  let U₂ : Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
    Lp.compMeasurePreservingₗᵢ (p := 2) ℂ (Prod.map (γ +ᵥ ·) (γ +ᵥ ·))
      ((measurePreserving_vadd γ μ).prod (measurePreserving_vadd γ μ))
  have hU₂K : U₂ K = K := hK γ
  have hinv_g : koopmanIsometry ℂ μ γ (koopmanIsometry ℂ μ (-γ) g) = g := by
    simpa using koopmanIsometry_neg_apply ℂ μ (-γ) g
  rw [inner_kernelOp, conjLpCLM_koopman, hadj_U, inner_kernelOp]
  conv_rhs =>
    rw [← U₂.inner_map_map K _, hU₂K]
    change ⟪K, Lp.compMeasurePreserving _ _ (Lp.prodMul _ _)⟫_ℂ
    rw [prod_koopman_prodMul, hinv_g]

private lemma exists_common_eigenvector_of_commuting {Γ : Type*} :
    ∀ (n : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F],
      Module.finrank ℂ F = n → Nontrivial F →
      ∀ (W : Γ → Module.End ℂ F), (∀ γ₁ γ₂ : Γ, W γ₁ ∘ₗ W γ₂ = W γ₂ ∘ₗ W γ₁) →
        ∃ x : F, x ≠ 0 ∧ ∃ ψ : Γ → ℂ, ∀ γ : Γ, W γ x = ψ γ • x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ _ _ hfin hnt W hcomm
    by_cases hscalar : ∀ γ : Γ, ∃ c : ℂ, W γ = c • LinearMap.id
    · choose ψ hψ using hscalar
      obtain ⟨x, hx⟩ := exists_ne (0 : F)
      exact ⟨x, hx, ψ, fun γ ↦ by simp [hψ γ]⟩
    · push Not at hscalar
      rcases hscalar with ⟨γ₀, hγ₀⟩
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (W γ₀)
      let E := Module.End.eigenspace (W γ₀) c
      have hE_nt : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hc
      have hE_ne_top : E ≠ ⊤ := fun htop ↦ hγ₀ c <| LinearMap.ext fun x ↦ by
        simpa [E, Module.End.mem_eigenspace_iff] using (htop ▸ Submodule.mem_top : x ∈ E)
      have hinv : ∀ (γ : Γ), ∀ y ∈ E, W γ y ∈ E := fun γ y hy ↦ by
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        have hc_y : W γ₀ (W γ y) = W γ (W γ₀ y) := LinearMap.congr_fun (hcomm γ₀ γ) y
        rw [hc_y, hy, map_smul]
      let W' : Γ → Module.End ℂ E := fun γ ↦ (W γ).restrict (hinv γ)
      have hcomm' : ∀ γ₁ γ₂ : Γ, W' γ₁ ∘ₗ W' γ₂ = W' γ₂ ∘ₗ W' γ₁ := fun γ₁ γ₂ ↦ by
        ext ⟨y, _⟩; exact LinearMap.congr_fun (hcomm γ₁ γ₂) y
      obtain ⟨⟨x, _⟩, hx_ne, ψ, hψ⟩ :=
        ih (Module.finrank ℂ E) (hfin ▸ Submodule.finrank_lt hE_ne_top) rfl hE_nt W' hcomm'
      exact ⟨x, fun hx0 ↦ hx_ne (Subtype.ext hx0), ψ, fun γ ↦ congrArg Subtype.val (hψ γ)⟩

private lemma span_common_eigenvectors_eq_top {Γ E : Type*} [AddCommGroup Γ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Γ → E →ₗᵢ[ℂ] E) (hV0 : V 0 = LinearIsometry.id)
    (hVadd : ∀ γ₁ γ₂ : Γ, V (γ₁ + γ₂) = (V γ₁).comp (V γ₂)) :
    Submodule.span ℂ {e : E | ∃ ψ : Γ → ℂ, ∀ γ : Γ, V γ e = ψ γ • e} = ⊤ := by
  set S := Submodule.span ℂ {e : E | ∃ ψ : Γ → ℂ, ∀ γ : Γ, V γ e = ψ γ • e}
  have hS_inv : ∀ (γ : Γ), ∀ s ∈ S, V γ s ∈ S := fun γ s hs ↦ by
    induction hs using Submodule.span_induction with
    | mem e he =>
      rcases he with ⟨ψ, hψ⟩
      exact (hψ γ).symm ▸ S.smul_mem (ψ γ) (Submodule.subset_span ⟨ψ, hψ⟩)
    | zero => simp
    | add a b _ _ iha ihb => exact map_add (V γ) a b ▸ S.add_mem iha ihb
    | smul c a _ iha => exact map_smul (V γ) c a ▸ S.smul_mem c iha
  have hS_orth_inv : ∀ (γ : Γ), ∀ y ∈ Sᗮ, V γ y ∈ Sᗮ := fun γ y hy ↦ by
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro s hs
    have hinv_s : V γ (V (-γ) s) = s := by
      simpa [add_neg_cancel, hV0] using (DFunLike.congr_fun (hVadd γ (-γ)) s).symm
    rw [← hinv_s, (V γ).inner_map_map]
    exact hy (V (-γ) s) (hS_inv (-γ) s hs)
  suffices hbot : Sᗮ = ⊥ by
    have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
    rw [Submodule.eq_top_iff']
    intro z
    have hz : z - S.starProjection z = 0 := by
      simpa [hbot] using S.sub_starProjection_mem_orthogonal z
    exact sub_eq_zero.mp hz ▸ S.starProjection_apply_mem z
  by_contra hne
  have hnt : Nontrivial Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  let W : Γ → Module.End ℂ Sᗮ := fun γ ↦ (V γ).toLinearMap.restrict (hS_orth_inv γ)
  have hcomm : ∀ γ₁ γ₂ : Γ, W γ₁ ∘ₗ W γ₂ = W γ₂ ∘ₗ W γ₁ := fun γ₁ γ₂ ↦ by
    ext ⟨y, _⟩
    have h1 := DFunLike.congr_fun (hVadd γ₁ γ₂) y
    have h2 := DFunLike.congr_fun (hVadd γ₂ γ₁) y
    rw [add_comm] at h1
    exact h1.symm.trans h2
  obtain ⟨⟨x, hx_orth⟩, hx_ne, ψ, hψ⟩ :=
    exists_common_eigenvector_of_commuting (Module.finrank ℂ Sᗮ) rfl hnt W hcomm
  have hx_S : x ∈ S := Submodule.subset_span ⟨ψ, fun γ ↦ congrArg Subtype.val (hψ γ)⟩
  exact hx_ne <| Subtype.ext <|
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal S x).mp hx_orth x hx_S)

private lemma selfAdjoint_compact_apply_eq_zero_of_ortho {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y}
    [VAddInvariantMeasure Γ Y μ] {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA_sa : IsSelfAdjoint A) (hA_comp : IsCompactOperator A)
    (hA_comm : ∀ γ : Γ, A ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
      (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L A)
    {v : Y → ℂ} (hv : MemLp v 2 μ)
    (hortho : ∀ h : Y → ℂ, MemLp h 2 μ → IsGroupEigenfunction (Γ := Γ) μ h →
      ∫ y, v y * conj (h y) ∂μ = 0) :
    A (hv.toLp v) = 0 := by
  have hnorm : IsStarNormal A := hA_sa.isStarNormal
  change hv.toLp v ∈ LinearMap.ker (A : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
  rw [← hnorm.orthogonalComplement_iSup_eigenspaces_ne_zero_eq_ker hA_comp,
    Submodule.mem_orthogonal]
  suffices hle : (⨆ (c : ℂ) (_ : c ≠ 0),
      Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c) ≤
      (Submodule.span ℂ {hv.toLp v})ᗮ from
    fun u hu ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)
  refine iSup₂_le fun c hc ↦ ?_
  set Ec := Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c
  have : FiniteDimensional ℂ Ec := ContinuousLinearMap.finite_dimensional_eigenspace hA_comp c hc
  have hEc_inv : ∀ (γ : Γ), ∀ x ∈ Ec, koopmanIsometry ℂ μ γ x ∈ Ec := fun γ x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change A x = c • x at hx
    change A (koopmanIsometry ℂ μ γ x) = c • koopmanIsometry ℂ μ γ x
    have hcomm_x : A (koopmanIsometry ℂ μ γ x) = koopmanIsometry ℂ μ γ (A x) :=
      DFunLike.congr_fun (hA_comm γ) x
    rw [hcomm_x, hx, map_smul]
  let V : Γ → Ec →ₗᵢ[ℂ] Ec := fun γ ↦
    { toLinearMap := (koopmanIsometry ℂ μ γ).toLinearMap.restrict (hEc_inv γ)
      norm_map' := fun ⟨x, _⟩ ↦ (koopmanIsometry ℂ μ γ).norm_map x }
  have hV0 : V 0 = LinearIsometry.id := by
    ext ⟨x, _⟩ : 1; exact Subtype.ext (DFunLike.congr_fun (koopmanIsometry_zero ℂ μ) x)
  have hVadd : ∀ γ₁ γ₂ : Γ, V (γ₁ + γ₂) = (V γ₁).comp (V γ₂) := fun γ₁ γ₂ ↦ by
    ext ⟨x, _⟩ : 1; exact Subtype.ext (DFunLike.congr_fun (koopmanIsometry_add ℂ μ γ₁ γ₂) x)
  have hspan_top := span_common_eigenvectors_eq_top V hV0 hVadd
  intro x hx
  have hsub_map := Submodule.mem_map_of_mem (f := Ec.subtype)
    (hspan_top ▸ Submodule.mem_top : (⟨x, hx⟩ : Ec) ∈ _)
  rw [Submodule.map_span] at hsub_map
  refine (Submodule.span_le.mpr ?_) hsub_map
  rintro _ ⟨⟨e, _⟩, ⟨ψ, hψ⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  have he_eig : IsGroupEigenfunction (Γ := Γ) μ e := ⟨ψ, fun γ ↦ by
    have heq_Lp : koopmanIsometry ℂ μ γ e = ψ γ • e := congrArg Subtype.val (hψ γ)
    filter_upwards [coeFn_koopmanIsometry ℂ μ γ e, Lp.coeFn_smul (ψ γ) e] with y h1 h2
    rw [← h1, heq_Lp, h2, Pi.smul_apply, smul_eq_mul]⟩
  rw [L2.inner_def]
  have hint_eq : ∫ y, inner ℂ (e y) ((hv.toLp v) y) ∂μ = ∫ y, v y * conj (e y) ∂μ :=
    integral_congr_ae (hv.coeFn_toLp.mono fun y hy ↦ by
      dsimp only; rw [RCLike.inner_apply, hy, mul_comm])
  exact hint_eq.trans (hortho e (Lp.memLp e) he_eig)

/-- **Koopman--von Neumann / Wiener correlation decay along abelian Følner sequences**: for any
measure-preserving measurable action of an abelian group $\Gamma$ on a $\sigma$-finite space
$(Y, \mu)$, any $v \in L^2(\mu; \mathbb{C})$ orthogonal to every $L^2$ group Koopman
eigenfunction, and any Følner sequence $\Theta$ in $\Gamma$, the Følner averages
$|\Theta_M|^{-1} \sum_{\beta \in \Theta_M} |\int v(\beta +_v y)\overline{v(y)}\, d\mu(y)|$
converge to $0$. -/
theorem tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction {Γ Y : Type*}
    [AddCommGroup Γ] [MeasurableSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y]
    (μ : Measure Y) [SigmaFinite μ] [VAddInvariantMeasure Γ Y μ]
    {v : Y → ℂ} (hv : MemLp v 2 μ)
    (hortho : ∀ h : Y → ℂ, MemLp h 2 μ → IsGroupEigenfunction (Γ := Γ) μ h →
      ∫ y, v y * conj (h y) ∂μ = 0)
    {Θ : ℕ → Finset Γ} (hΘ : AddCommGroup.IsFolnerSeq Θ) :
    Filter.Tendsto
      (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖))
      Filter.atTop (nhds 0) := by
  let vLp := hv.toLp v
  let V := Lp.prodMul vLp (conjLpCLM μ vLp)
  have : MeasurableConstVAdd Γ (Y × Y) :=
    ⟨fun γ ↦ ((measurable_const_vadd γ).comp measurable_fst).prodMk
      ((measurable_const_vadd γ).comp measurable_snd)⟩
  have : VAddInvariantMeasure Γ (Y × Y) (μ.prod μ) :=
    ⟨fun γ s hs ↦ ((measurePreserving_vadd γ μ).prod
      (measurePreserving_vadd γ μ)).measure_preimage hs.nullMeasurableSet⟩
  let U₂ := koopmanIsometry (Γ := Γ) (Y := Y × Y) ℂ (μ.prod μ)
  have hmet := tendsto_folnerSumAvg_orthogonalProjection
    (koopmanIsometry_zero (Γ := Γ) (Y := Y × Y) ℂ (μ.prod μ))
    (koopmanIsometry_add (Γ := Γ) (Y := Y × Y) ℂ (μ.prod μ)) hΘ V
  set K := (unitaryFixedSubspace U₂).starProjection V
  have hK_mem : K ∈ unitaryFixedSubspace U₂ := Submodule.starProjection_apply_mem _ V
  have hK_inv : ∀ γ : Γ,
      Lp.compMeasurePreserving (Prod.map (γ +ᵥ ·) (γ +ᵥ ·))
        ((measurePreserving_vadd γ μ).prod (measurePreserving_vadd γ μ)) K = K :=
    fun γ ↦ mem_unitaryFixedSubspace_iff.mp hK_mem γ
  let T := kernelOp K
  have hT_comp : IsCompactOperator T := isCompactOperator_kernelOp K
  have hT_adj_comp : IsCompactOperator (ContinuousLinearMap.adjoint T) :=
    ContinuousLinearMap.isCompactOperator_adjoint_iff.mpr hT_comp
  have hT_comm : ∀ γ : Γ, T ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
      (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L T := kernelOp_comm_koopman hK_inv
  have hU_adj : ∀ γ : Γ,
      ContinuousLinearMap.adjoint (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
        (koopmanIsometry ℂ μ (-γ)).toContinuousLinearMap := fun γ ↦ by
    ext x : 1
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [LinearIsometry.coe_toContinuousLinearMap]
    rw [← (koopmanIsometry ℂ μ (-γ)).inner_map_map (koopmanIsometry ℂ μ γ y) x,
      koopmanIsometry_neg_apply]
  have hT_adj_comm : ∀ γ : Γ,
      ContinuousLinearMap.adjoint T ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
        (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint T :=
    fun γ ↦ by
      have hc := congrArg ContinuousLinearMap.adjoint (hT_comm (-γ))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hU_adj (-γ),
        neg_neg] at hc
      exact hc.symm
  let A₁ := T + ContinuousLinearMap.adjoint T
  let A₂ := Complex.I • (ContinuousLinearMap.adjoint T - T)
  have hA₁_sa : IsSelfAdjoint A₁ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp [A₁]
    rw [map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hA₂_sa : IsSelfAdjoint A₂ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp [A₂]
    rw [map_smulₛₗ, Complex.conj_I, map_sub, ContinuousLinearMap.adjoint_adjoint, neg_smul,
       ← smul_neg, neg_sub]
  have hA₁_comm : ∀ γ : Γ, A₁ ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
      (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L A₁ := fun γ ↦ by
    simp only [A₁, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hT_comm γ,
      hT_adj_comm γ]
  have hA₂_comm : ∀ γ : Γ, A₂ ∘L (koopmanIsometry ℂ μ γ).toContinuousLinearMap =
      (koopmanIsometry ℂ μ γ).toContinuousLinearMap ∘L A₂ := fun γ ↦ by
    simp only [A₂, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hT_comm γ, hT_adj_comm γ]
  have hA₁_zero := selfAdjoint_compact_apply_eq_zero_of_ortho hA₁_sa
    (hT_comp.add hT_adj_comp) hA₁_comm hv hortho
  have hA₂_zero := selfAdjoint_compact_apply_eq_zero_of_ortho hA₂_sa
    ((hT_adj_comp.sub hT_comp).smul Complex.I) hA₂_comm hv hortho
  have hT_zero : T vLp = 0 := by
    have hsum : T vLp + ContinuousLinearMap.adjoint T vLp = 0 := hA₁_zero
    have hdiff : ContinuousLinearMap.adjoint T vLp - T vLp = 0 :=
      (smul_eq_zero.mp hA₂_zero).resolve_left Complex.I_ne_zero
    have h2 : (2 : ℂ) • T vLp = 0 := by
      rw [two_smul]
      calc T vLp + T vLp
        _ = (T vLp + ContinuousLinearMap.adjoint T vLp) -
              (ContinuousLinearMap.adjoint T vLp - T vLp) := by abel
        _ = 0 := by rw [hsum, hdiff, sub_zero]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hKV_zero : ⟪K, V⟫_ℂ = 0 := by
    rw [← inner_kernelOp K vLp vLp]
    change ⟪T vLp, vLp⟫_ℂ = 0
    rw [hT_zero, inner_zero_left]
  have hK_zero : K = 0 := by
    have horth : ⟪V - K, K⟫_ℂ = 0 := Submodule.starProjection_inner_eq_zero V K hK_mem
    rw [inner_sub_left, inner_eq_zero_symm.mp hKV_zero, zero_sub, neg_eq_zero] at horth
    exact inner_self_eq_zero.mp horth
  rw [hK_zero] at hmet
  have hsq_tendsto : Tendsto
      (fun M ↦ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖ ^ 2))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun w : Lp ℂ 2 (μ.prod μ) ↦ Complex.re ⟪V, w⟫_ℂ) :=
      Complex.continuous_re.comp (innerSL ℂ V).continuous
    have hinner_lim : Tendsto
        (fun M ↦ Complex.re ⟪V, folnerSumAvg (Θ M) (fun β ↦ U₂ β V)⟫_ℂ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hmet
    refine hinner_lim.congr fun M ↦ ?_
    let φ : Lp ℂ 2 (μ.prod μ) →ₗ[ℝ] ℝ :=
      Complex.reLm.comp ((innerSL ℂ V).toLinearMap.restrictScalars ℝ)
    change φ (folnerSumAvg (Θ M) (fun β ↦ U₂ β V)) = _
    rw [folnerSumAvg_def, map_smul, map_sum, ← folnerSumAvg_def]
    refine folnerSumAvg_congr fun β _ ↦ ?_
    change Complex.re ⟪V, U₂ β V⟫_ℂ = _
    have hshift : U₂ β V =
        Lp.prodMul (koopmanIsometry ℂ μ β vLp) (conjLpCLM μ (koopmanIsometry ℂ μ β vLp)) := by
      rw [conjLpCLM_koopman]
      exact prod_koopman_prodMul μ β vLp (conjLpCLM μ vLp)
    rw [hshift]
    dsimp only [V]
    rw [Lp.inner_prodMul, inner_conjLpCLM, mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    congr 2
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp, coeFn_koopmanIsometry ℂ μ β vLp,
      (measurePreserving_vadd β μ).quasiMeasurePreserving.ae hv.coeFn_toLp] with y hv0 hcomp hvβ
    have hvβ' : vLp (β +ᵥ y) = v (β +ᵥ y) := hvβ
    rw [RCLike.inner_apply, hv0, hcomp, hvβ', mul_comm]
  have hsqrt : Tendsto
      (fun M ↦ Real.sqrt (folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  refine squeeze_zero (fun M ↦ folnerSumAvg_nonneg fun _ _ ↦ norm_nonneg _) (fun M ↦ ?_) hsqrt
  have hnonneg : 0 ≤ folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, v (β +ᵥ y) * conj (v y) ∂μ‖) :=
    folnerSumAvg_nonneg fun _ _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt (sq_folnerSumAvg_le (Θ M) _)

end WienerKoopman

/-! ### 6. Nontrivial sharpness and non-vacuity witnesses -/

section Witnesses

private noncomputable def uniformBool : Measure Bool :=
  ((2 : ℝ≥0∞))⁻¹ • Measure.count

private instance instIsProbabilityMeasureUniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  have hcard : Measure.count (Set.univ : Set Bool) = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    rfl
  rw [uniformBool, smul_apply, hcard, smul_eq_mul]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private instance instBoolIntAddAction : AddAction ℤ Bool where
  vadd n b := xor (decide (n % 2 ≠ 0)) b
  zero_vadd b := by cases b <;> decide
  add_vadd m n b := by
    change xor (decide ((m + n) % 2 ≠ 0)) b =
      xor (decide (m % 2 ≠ 0)) (xor (decide (n % 2 ≠ 0)) b)
    have hm : m % 2 = 0 ∨ m % 2 = 1 := Int.emod_two_eq_zero_or_one m
    have hn : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
    have hmn : (m + n) % 2 = (m % 2 + n % 2) % 2 := Int.add_emod m n 2
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> rw [hmn, hm, hn] <;> cases b <;> decide

private instance instContinuousConstVAddBoolInt : ContinuousConstVAdd ℤ Bool :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

private instance instErgodicVAddUniformBool : ErgodicVAdd ℤ Bool uniformBool := by
  have hmp_equiv : ∀ e : Bool ≃ Bool, MeasurePreserving e uniformBool uniformBool := fun e ↦ by
    refine MeasurePreserving.smul_measure ⟨Measurable.of_discrete, ?_⟩ _
    ext s hs
    rw [Measure.map_apply Measurable.of_discrete hs,
      Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply hs,
      show e ⁻¹' s = e.symm '' s from (e.image_symm_eq_preimage s).symm]
    exact congrArg ENat.toENNReal (e.symm.injective.encard_image s)
  have hmp : IsFamilyMeasurePreserving (fun (n : ℤ) (b : Bool) ↦ n +ᵥ b) uniformBool := fun n ↦
    hmp_equiv
      { toFun := (n +ᵥ ·)
        invFun := ((-n) +ᵥ ·)
        left_inv := fun b ↦ by dsimp only; rw [← add_vadd, neg_add_cancel, zero_vadd]
        right_inv := fun b ↦ by dsimp only; rw [← add_vadd, add_neg_cancel, zero_vadd] }
  rw [← isFamilyErgodic_vadd_iff]
  refine ⟨hmp, fun s _ hinv ↦ ?_⟩
  have hpt : ∀ b : Bool, ((!b) ∈ s) = (b ∈ s) := fun b ↦ by
    by_contra hne
    have hsub : {b} ⊆ {x : Bool | (((1 : ℤ) +ᵥ x) ∈ s) ≠ (x ∈ s)} := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      have h1b : ((1 : ℤ) +ᵥ b) = !b := by cases b <;> rfl
      simpa [h1b] using hne
    have h0 := measure_mono_null hsub (ae_iff.mp (Filter.eventuallyEqSet_iff'.mp (hinv 1)))
    simp [uniformBool] at h0
  by_cases ht : true ∈ s
  · right
    have hf : false ∈ s := by simpa [ht] using (hpt true).symm
    have hsc : sᶜ = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hsc]
  · left
    have hf : false ∉ s := by simpa [ht] using (hpt true).symm
    have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [hs]

/-- **Sharpness of eigenfunction orthogonality in Koopman--von Neumann correlation decay**: there
exists a nontrivial compact metrizable ergodic $\mathbb{Z}$-system $(Y, \mu)$ and a mean-zero
$L^2(\mu)$ function $h$ ($\int h\, d\mu = 0$) that is a nonconstant group Koopman eigenfunction and
satisfies
$|\Theta_M|^{-1} \sum_{\beta \in \Theta_M} |\int h(\beta +_v y)\overline{h(y)}\, d\mu| = 1$
for every Følner sequence $\Theta$ in $\mathbb{Z}$, showing that orthogonality to constants alone
does not suffice in `tendsto_folnerAvg_norm_inner_eq_zero_of_ortho_eigenfunction`. -/
theorem exists_nontrivial_isGroupEigenfunction_folnerAvg_eq_one :
    ∃ (Y : Type) (_ : Nontrivial Y) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : TopologicalSpace.MetrizableSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : AddAction ℤ Y) (_ : ContinuousConstVAdd ℤ Y) (μ : Measure Y),
      IsProbabilityMeasure μ ∧ ErgodicVAdd ℤ Y μ ∧
      ∃ h : Y → ℂ, MemLp h 2 μ ∧ ∫ y, h y ∂μ = 0 ∧ IsGroupEigenfunction (Γ := ℤ) μ h ∧
        ∀ (Θ : ℕ → Finset ℤ), AddCommGroup.IsFolnerSeq Θ → ∀ M : ℕ,
          folnerSumAvg (Θ M) (fun β ↦ ‖∫ y, h (β +ᵥ y) * conj (h y) ∂μ‖) = 1 := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, instBoolIntAddAction, instContinuousConstVAddBoolInt, uniformBool,
    instIsProbabilityMeasureUniformBool, instErgodicVAddUniformBool, ?_⟩
  let h : Bool → ℂ := fun b ↦ if b then -1 else 1
  let ψ : ℤ → ℂ := fun n ↦ if n % 2 = 0 then 1 else -1
  have hshift : ∀ (n : ℤ) (b : Bool), h (n +ᵥ b) = ψ n * h b := fun n b ↦ by
    change h (xor (decide (n % 2 ≠ 0)) b) = (if n % 2 = 0 then 1 else -1) * h b
    rcases Int.emod_two_eq_zero_or_one n with hn | hn <;> rw [hn] <;> cases b <;> simp [h]
  have hint0 : ∫ y, h y ∂uniformBool = 0 := by
    have hmp1 := measurePreserving_vadd (1 : ℤ) uniformBool
    have hcomp : ∫ y, h ((1 : ℤ) +ᵥ y) ∂uniformBool = ∫ y, h y ∂uniformBool := by
      rw [← integral_map hmp1.measurable.aemeasurable
        continuous_of_discreteTopology.aestronglyMeasurable, hmp1.map_eq]
    have hneg : (fun y : Bool ↦ h ((1 : ℤ) +ᵥ y)) = fun y ↦ -h y := by
      funext y; rw [hshift 1 y]; simp [ψ]
    rw [hneg, integral_neg] at hcomp
    have h2 : (2 : ℂ) * ∫ y, h y ∂uniformBool = 0 := by linear_combination -hcomp
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨h, MemLp.of_discrete, hint0, ⟨ψ, fun n ↦ Eventually.of_forall (hshift n)⟩,
    fun Θ hΘ M ↦ ?_⟩
  have hcorr : ∀ β : ℤ, ‖∫ y, h (β +ᵥ y) * conj (h y) ∂uniformBool‖ = 1 := fun β ↦ by
    have hpt : (fun y : Bool ↦ h (β +ᵥ y) * conj (h y)) = fun _ ↦ ψ β := by
      funext y; rw [hshift β y]; cases y <;> simp [h]
    rw [hpt, integral_const, probReal_univ, one_smul]
    dsimp [ψ]; split_ifs <;> simp
  simp_rw [hcorr]
  exact folnerSumAvg_const (hΘ.nonempty M) 1

/-- **Nontrivial joint non-vacuity witness** for `MeasureTheory.exists_subseq_ae_isFolnerGeneric`:
on a nontrivial compact metrizable ergodic $\mathbb{Z}$-system, there exist a Følner sequence in
$\mathbb{Z}$ and a strictly increasing subsequence along which almost every point is generic. -/
theorem exists_nontrivial_ergodicVAdd_isFolnerGeneric :
    ∃ (Y : Type) (_ : Nontrivial Y) (_ : TopologicalSpace Y) (_ : CompactSpace Y)
      (_ : TopologicalSpace.MetrizableSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (_ : AddAction ℤ Y) (_ : ContinuousConstVAdd ℤ Y) (μ : Measure Y)
      (Φ : ℕ → Finset ℤ) (φ : ℕ → ℕ),
      IsProbabilityMeasure μ ∧ ErgodicVAdd ℤ Y μ ∧ AddCommGroup.IsFolnerSeq Φ ∧ StrictMono φ ∧
      (∀ᵐ y ∂μ, IsFolnerGeneric μ (Φ ∘ φ) y) := by
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq ℤ
  obtain ⟨φ, hφ, hgen⟩ := exists_subseq_ae_isFolnerGeneric uniformBool hΦ
  exact ⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, instBoolIntAddAction, instContinuousConstVAddBoolInt, uniformBool,
    Φ, φ, instIsProbabilityMeasureUniformBool, instErgodicVAddUniformBool, hΦ, hφ, hgen⟩

end Witnesses

end MeasureTheory

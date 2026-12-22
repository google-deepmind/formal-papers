module

public import PaperLib.Optimization.Convex.ConvexInterpolation.Classes
public import PaperLib.Optimization.ScaledRelativeGraph.Arc
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.FenchelMoreau

/-! # Scaled Relative Graphs of Convex Subdifferential Classes
Scaled Relative Graph (SRG) theory for subdifferentials of proper, convex, lsc functionals
(`VariationalAnalysis.InGamma0` and `PaperLib.Optimization.IsSmoothStronglyConvex`) on
`HilbertOperator.{u}`:
1. Subdifferential operator classes (`convexSubdiffClass`, `stronglyConvexSubdiffClass`,
   `smoothConvexSubdiffClass`, `stronglyConvexSmoothSubdiffClass`, `subdiffClass`), bridges,
   and SRG-full hulls (`srgHull`).
2. Algebraic identities, Baillon–Haddad duality, Moreau resolvent, Rockafellar–Brezis
   intersection decomposition.
3. Exact SRGs and resolvent SRGs for all subdifferential classes.
4. Symmetry of linear subdifferentials, non-SRG-fullness, and `HasRightArcProperty` of hulls.
5. Strict SRG containment at intersections, class hierarchy, and sharp quadratic moduli.
## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0). -/

public section

open ComplexConjugate Set
open VariationalAnalysis (InGamma0 IsStronglyConvexWith IsStronglySmoothWith halfNormSq)
open PaperLib.Optimization (IsSmoothStronglyConvex)
open scoped InnerProductSpace Real

namespace MonotoneOperator

universe u

/-! ### 1. Subdifferential Operator Classes and Canonical Inclusions -/

/-- Class $\partial \mathcal{F}_{0, \infty}$ of subdifferentials of $f \in \Gamma_0(H)$. -/
@[expose] def convexSubdiffClass : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, InGamma0 f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem convexSubdiffClass_def :
    convexSubdiffClass.{u} = {A | ∃ f : A.Space → EReal, InGamma0 f ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_convexSubdiffClass_iff {A : HilbertOperator.{u}} :
    A ∈ convexSubdiffClass.{u} ↔ ∃ f : A.Space → EReal, InGamma0 f ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_convexSubdiffClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H → Set H} :
    B ∈ onSpace H convexSubdiffClass.{u} ↔
      ∃ f : H → EReal, InGamma0 f ∧ B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

/-- Class $\partial \mathcal{F}_{\mu, \infty}$ of subdifferentials of $\mu$-strongly convex
$f \in \Gamma_0(H)$. -/
@[expose] def stronglyConvexSubdiffClass (μ : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem stronglyConvexSubdiffClass_def (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ =
      {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_stronglyConvexSubdiffClass_iff {μ : ℝ} {A : HilbertOperator.{u}} :
    A ∈ stronglyConvexSubdiffClass.{u} μ ↔
      ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_stronglyConvexSubdiffClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : ℝ} {B : H → Set H} :
    B ∈ onSpace H (stronglyConvexSubdiffClass.{u} μ) ↔
      ∃ f : H → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

@[simp] theorem stronglyConvexSubdiffClass_zero :
    stronglyConvexSubdiffClass.{u} 0 = convexSubdiffClass.{u} := by
  ext A; simp only [mem_stronglyConvexSubdiffClass_iff, mem_convexSubdiffClass_iff]
  exact ⟨fun ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩, fun ⟨f, hf, hA⟩ ↦
    ⟨f, hf, VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hf.convex_epigraph, hA⟩⟩

theorem stronglyConvexSubdiffClass_subset_convexSubdiffClass (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ ⊆ convexSubdiffClass.{u} :=
  fun _ ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩

theorem stronglyConvexSubdiffClass_anti {μ₁ μ₂ : ℝ} (h : μ₁ ≤ μ₂) :
    stronglyConvexSubdiffClass.{u} μ₂ ⊆ stronglyConvexSubdiffClass.{u} μ₁ :=
  fun _ ⟨f, hf, hsc, hA⟩ ↦ ⟨f, hf, hsc.mono h, hA⟩

/-- Class $\partial \mathcal{F}_{0, L}$ of subdifferentials of $L$-strongly smooth
$f \in \Gamma_0(H)$. -/
@[expose] def smoothConvexSubdiffClass (L : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglySmoothWith L f ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem smoothConvexSubdiffClass_def (L : ℝ) :
    smoothConvexSubdiffClass.{u} L =
      {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_smoothConvexSubdiffClass_iff {L : ℝ} {A : HilbertOperator.{u}} :
    A ∈ smoothConvexSubdiffClass.{u} L ↔
      ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglySmoothWith L f ∧
        A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_smoothConvexSubdiffClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {B : H → Set H} :
    B ∈ onSpace H (smoothConvexSubdiffClass.{u} L) ↔
      ∃ f : H → EReal, InGamma0 f ∧ IsStronglySmoothWith L f ∧
        B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

theorem smoothConvexSubdiffClass_subset_convexSubdiffClass (L : ℝ) :
    smoothConvexSubdiffClass.{u} L ⊆ convexSubdiffClass.{u} :=
  fun _ ⟨f, hf, _, hA⟩ ↦ ⟨f, hf, hA⟩

theorem smoothConvexSubdiffClass_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    smoothConvexSubdiffClass.{u} L₁ ⊆ smoothConvexSubdiffClass.{u} L₂ :=
  fun _ ⟨f, hf, hsm, hA⟩ ↦ ⟨f, hf, hsm.mono h, hA⟩

/-- Class $\partial \mathcal{F}_{\mu, L}$ of subdifferentials of $\mu$-strongly convex,
$L$-strongly smooth $f \in \Gamma_0(H)$. -/
@[expose] def stronglyConvexSmoothSubdiffClass (μ L : ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
    IsStronglySmoothWith L f ∧ A.op = TauCeti.subdifferential (innerₗ A.Space) f}

theorem stronglyConvexSmoothSubdiffClass_def (μ L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      {A | ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        IsStronglySmoothWith L f ∧ A.op = TauCeti.subdifferential (innerₗ A.Space) f} := rfl

@[simp, grind =] theorem mem_stronglyConvexSmoothSubdiffClass_iff {μ L : ℝ}
    {A : HilbertOperator.{u}} :
    A ∈ stronglyConvexSmoothSubdiffClass.{u} μ L ↔
      ∃ f : A.Space → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        IsStronglySmoothWith L f ∧ A.op = TauCeti.subdifferential (innerₗ A.Space) f := Iff.rfl

theorem mem_onSpace_stronglyConvexSmoothSubdiffClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ} {B : H → Set H} :
    B ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
      ∃ f : H → EReal, InGamma0 f ∧ IsStronglyConvexWith μ f ∧
        IsStronglySmoothWith L f ∧ B = TauCeti.subdifferential (innerₗ H) f := Iff.rfl

@[simp] theorem stronglyConvexSmoothSubdiffClass_zero_left (L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} 0 L = smoothConvexSubdiffClass.{u} L := by
  ext A; simp only [mem_stronglyConvexSmoothSubdiffClass_iff, mem_smoothConvexSubdiffClass_iff]
  exact ⟨fun ⟨f, hf, _, hsm, hA⟩ ↦ ⟨f, hf, hsm, hA⟩, fun ⟨f, hf, hsm, hA⟩ ↦
    ⟨f, hf, VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hf.convex_epigraph,
      hsm, hA⟩⟩

/-- Every operator in `convexSubdiffClass` is maximally monotone (Minty–Rockafellar). -/
theorem convexSubdiffClass_subset_maximalMonotone :
    convexSubdiffClass.{u} ⊆ {A : HilbertOperator.{u} | IsMaximalMonotone A.op} := by
  rintro A ⟨f, hf, hA⟩; change IsMaximalMonotone A.op; rw [hA]
  exact isMaximalMonotone_subdifferential hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous

theorem convexSubdiffClass_subset_monotoneClass :
    convexSubdiffClass.{u} ⊆ monotoneClass.{u} := by
  rintro A ⟨f, _, hA⟩; rw [mem_monotoneClass_iff, hA]; exact isSetMonotone_subdifferential f

theorem stronglyConvexSubdiffClass_subset_stronglyMonotoneClass (μ : ℝ) :
    stronglyConvexSubdiffClass.{u} μ ⊆ stronglyMonotoneClass.{u} μ := by
  rintro A ⟨f, _, hsc, hA⟩; rw [mem_stronglyMonotoneClass_iff, hA]
  exact hsc.isSetStronglyMonotone_subdifferential

/-- Class `∂ℱ_{μ, L}` of subdifferential operators `∂φ` of proper closed `μ`-strongly
convex functions `φ : H → EReal` with `L`-Lipschitz subgradients. -/
@[expose] def subdiffClass (μ : ℝ) (L : WithTop ℝ) : Set HilbertOperator.{u} :=
  {A | ∃ φ : A.Space → EReal, IsSmoothStronglyConvex μ L φ ∧
    A.op = TauCeti.subdifferential (innerₗ A.Space) φ}

theorem subdiffClass_def (μ : ℝ) (L : WithTop ℝ) :
    subdiffClass.{u} μ L = {A : HilbertOperator.{u} | ∃ φ : A.Space → EReal,
      IsSmoothStronglyConvex μ L φ ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) φ} := rfl

@[simp, grind =] theorem mem_subdiffClass_iff {μ : ℝ} {L : WithTop ℝ}
    {A : HilbertOperator.{u}} :
    A ∈ subdiffClass.{u} μ L ↔ ∃ φ : A.Space → EReal,
      IsSmoothStronglyConvex μ L φ ∧
      A.op = TauCeti.subdifferential (innerₗ A.Space) φ := Iff.rfl

@[grind =] theorem mem_onSpace_subdiffClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : ℝ} {L : WithTop ℝ} {A : H → Set H} :
    A ∈ onSpace H (subdiffClass.{u} μ L) ↔ ∃ φ : H → EReal,
      IsSmoothStronglyConvex μ L φ ∧ A = TauCeti.subdifferential (innerₗ H) φ := Iff.rfl

theorem subdiffClass_mono {μ₁ μ₂ : ℝ} {L₁ L₂ : WithTop ℝ} (hμ : μ₁ ≤ μ₂)
    (hL : L₂ ≤ L₁) :
    subdiffClass.{u} μ₂ L₂ ⊆ subdiffClass.{u} μ₁ L₁ :=
  fun _ ⟨φ, hφ, hA⟩ ↦ ⟨φ, hφ.mono hμ hL, hA⟩

private lemma tauCeti_inGamma0_iff_variational {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {φ : E → EReal} :
    TauCeti.InGamma0 φ ↔ InGamma0 φ := by
  simp only [TauCeti.inGamma0_iff, VariationalAnalysis.inGamma0_iff,
    TauCeti.isProper_iff, VariationalAnalysis.isProperPotential_iff]
  exact ⟨fun ⟨hp, hc, hl⟩ ↦ ⟨hp, hl, hc⟩, fun ⟨hp, hl, hc⟩ ↦ ⟨hp, hc, hl⟩⟩

theorem subdiffClass_subset_convexSubdiffClass (μ : ℝ) (L : WithTop ℝ) :
    subdiffClass.{u} μ L ⊆ convexSubdiffClass.{u} :=
  fun _ ⟨φ, hφ, hA⟩ ↦ ⟨φ, tauCeti_inGamma0_iff_variational.mp hφ.inGamma0, hA⟩

theorem isMaximalMonotone_of_mem_subdiffClass {μ : ℝ} {L : WithTop ℝ} {A : HilbertOperator.{u}}
    (hA : A ∈ subdiffClass.{u} μ L) : IsMaximalMonotone A.op :=
  convexSubdiffClass_subset_maximalMonotone (subdiffClass_subset_convexSubdiffClass μ L hA)

@[simp] theorem subdiffClass_top (μ : ℝ) :
    subdiffClass.{u} μ ⊤ = stronglyConvexSubdiffClass.{u} μ := by
  ext A; simp only [mem_subdiffClass_iff, mem_stronglyConvexSubdiffClass_iff,
    PaperLib.Optimization.isSmoothStronglyConvex_iff,
    PaperLib.Optimization.isSubgradLipschitz_top_iff, and_true,
    tauCeti_inGamma0_iff_variational, and_assoc]

theorem subdiffClass_zero_top :
    subdiffClass.{u} 0 ⊤ = convexSubdiffClass.{u} := by
  rw [subdiffClass_top, stronglyConvexSubdiffClass_zero]

theorem subdiffClass_coe {μ L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    subdiffClass.{u} μ (L₀ : WithTop ℝ) = stronglyConvexSmoothSubdiffClass.{u} μ L₀ := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (subdiffClass.{u} μ (L₀ : WithTop ℝ)) ↔
    B ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L₀)
  simp only [mem_onSpace_subdiffClass_iff, mem_onSpace_stronglyConvexSmoothSubdiffClass_iff,
    PaperLib.Optimization.isSmoothStronglyConvex_coe_iff_isStronglySmoothWith hL₀,
    tauCeti_inGamma0_iff_variational, and_assoc]

theorem subdiffClass_zero_coe {L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    subdiffClass.{u} 0 (L₀ : WithTop ℝ) = smoothConvexSubdiffClass.{u} L₀ := by
  rw [subdiffClass_coe hL₀, stronglyConvexSmoothSubdiffClass_zero_left]

/-- The smallest SRG-full operator class containing `𝒜`. -/
@[expose] def srgHull (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {A | srg A.op ⊆ classSRG 𝒜}

theorem srgHull_def (𝒜 : Set HilbertOperator.{u}) :
    srgHull 𝒜 = {A | srg A.op ⊆ classSRG 𝒜} := rfl

@[simp, grind =] theorem mem_srgHull_iff {𝒜 : Set HilbertOperator.{u}}
    {A : HilbertOperator.{u}} : A ∈ srgHull 𝒜 ↔ srg A.op ⊆ classSRG 𝒜 := Iff.rfl

@[grind =] theorem mem_onSpace_srgHull_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {𝒜 : Set HilbertOperator.{u}} {A : H → Set H} :
    A ∈ onSpace H (srgHull 𝒜) ↔ srg A ⊆ classSRG 𝒜 := Iff.rfl

theorem subset_srgHull (𝒜 : Set HilbertOperator.{u}) : 𝒜 ⊆ srgHull 𝒜 :=
  fun _ hA ↦ srg_subset_classSRG hA

@[simp] theorem classSRG_srgHull (𝒜 : Set HilbertOperator.{u}) :
    classSRG (srgHull 𝒜) = classSRG 𝒜 := by
  refine Set.Subset.antisymm ?_ (classSRG_mono (subset_srgHull 𝒜))
  intro z hz; obtain ⟨_, hA, hzA⟩ := mem_classSRG_iff.mp hz; exact hA hzA

@[simp] theorem finiteClassSRG_srgHull (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (srgHull 𝒜) = finiteClassSRG 𝒜 := by
  simp [finiteClassSRG_def, classSRG_srgHull]

theorem isSRGFull_srgHull (𝒜 : Set HilbertOperator.{u}) : IsSRGFull (srgHull 𝒜) := by
  rw [isSRGFull_iff]; intro A; rw [mem_srgHull_iff, classSRG_srgHull]

theorem srgHull_subset_of_isSRGFull {𝒜 ℬ : Set HilbertOperator.{u}}
    (hℬ : IsSRGFull ℬ) (hsub : 𝒜 ⊆ ℬ) : srgHull 𝒜 ⊆ ℬ :=
  fun A hA ↦ (isSRGFull_iff.mp hℬ A).mpr (hA.trans (classSRG_mono hsub))

/-! ### 2. Algebraic Class Identities and Baillon–Haddad Duality -/

section PotentialHelpers

private lemma coe_mul_halfNormSq_eq {H : Type*} [Norm H] (c : ℝ) (z : H) :
    (c : EReal) * halfNormSq z = (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]; congr 1; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inGamma0_sub_half_mul_norm_sq {f : H → EReal} {μ : ℝ}
    (hf : InGamma0 f) (hsc : IsStronglyConvexWith μ f) :
    InGamma0 (fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have heq : (fun z : H ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ f z + ((-((μ / 2) * ‖z‖ ^ 2) : ℝ) : EReal) := by
    funext z; rw [sub_eq_add_neg, EReal.coe_neg]
  refine ⟨⟨fun z ↦ ?_, z₀, ?_⟩, ?_, VariationalAnalysis.isStronglyConvexWith_iff.mp hsc⟩
  · rw [heq]; exact EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot z, EReal.coe_ne_bot _⟩
  · rw [heq]; exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
  · rw [heq]
    exact hf.lowerSemicontinuous.add' (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2)).neg).lowerSemicontinuous fun z ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hf.ne_bot z))

private lemma isStronglyConvexWith_add_coe_mul_halfNormSq {g : H → EReal} {μ : ℝ}
    (hg : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    IsStronglyConvexWith μ (fun z ↦ g z + (μ : EReal) * halfNormSq z) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]; convert hg using 1; ext ⟨z, r⟩
  simp only [Set.mem_ofPred_eq, coe_mul_halfNormSq_eq, EReal.add_sub_cancel_right]

private lemma isStronglySmoothWith_add_coe_halfNormSq {g : H → EReal} {L μ : ℝ}
    (hg : IsStronglySmoothWith L g) :
    IsStronglySmoothWith (L + μ) (fun z ↦ g z + (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  have htoReal : ∀ z, (g z + (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)).toReal =
      (g z).toReal + (μ / 2) * ‖z‖ ^ 2 := fun z ↦ by
    conv_lhs =>
      rw [← EReal.coe_toReal (hg.ne_top z) (hg.ne_bot z), ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨fun z ↦ ⟨EReal.add_ne_bot_iff.mpr ⟨hg.ne_bot z, EReal.coe_ne_bot _⟩,
    EReal.add_ne_top (hg.ne_top z) (EReal.coe_ne_top _)⟩, ?_⟩
  convert (VariationalAnalysis.isStronglySmoothWith_iff.mp hg).2 using 1
  ext z; rw [htoReal z]; ring

private lemma isStronglyConvexWith_add_const {f : H → EReal} {μ : ℝ}
    (hf : IsStronglyConvexWith μ f) (ρ : ℝ) :
    IsStronglyConvexWith μ (fun z ↦ f z + (ρ : EReal)) := by
  have hiff : ∀ (a : EReal) (q t : ℝ),
      a + (ρ : EReal) - (q : EReal) ≤ (t : EReal) ↔
        a - (q : EReal) ≤ ((t - ρ : ℝ) : EReal) := fun a q t ↦ by
    induction a with
    | bot => simp
    | top => simp [EReal.top_sub (EReal.coe_ne_top _), -EReal.coe_sub]
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [VariationalAnalysis.isStronglyConvexWith_iff] at hf ⊢
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hiff] at h₁ h₂ ⊢
  have hc := hf (x := (x₁, t₁ - ρ)) (y := (x₂, t₂ - ρ)) h₁ h₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  rwa [show a * (t₁ - ρ) + b * (t₂ - ρ) = a * t₁ + b * t₂ - ρ by
    linear_combination ρ * hab.symm] at hc

private lemma subdiff_add_halfNormSq {g : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ g z + (μ : EReal) * halfNormSq z) =
      opAdd (opSmul μ (ofFun id)) (TauCeti.subdifferential (innerₗ H) g) := by
  funext x; ext y
  rw [VariationalAnalysis.mem_subdifferential_add_coe_mul_halfNormSq_iff hg_bot hg_conv hμ,
    mem_opAdd_iff]; simp only [mem_opSmul_iff, mem_ofFun_iff, id_eq]
  refine ⟨fun h ↦ ⟨μ • x, ⟨x, rfl, rfl⟩, y - μ • x, h, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨_, ⟨_, rfl, rfl⟩, w, hw, rfl⟩; simpa [add_sub_cancel_left] using hw

private lemma opInv_subdifferential_inGamma0 [CompleteSpace H] {f : H → EReal} (hf : InGamma0 f) :
    opInv (TauCeti.subdifferential (innerₗ H) f) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
  have h := congrArg opInv (VariationalAnalysis.opInv_subdifferential_fenchelConjugate
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous)
  rw [opInv_opInv] at h; exact h.symm

end PotentialHelpers

/-- **Baillon–Haddad theorem** for $\Gamma_0(H)$. -/
theorem isStronglySmoothWith_iff_isSetCocoercive_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf : InGamma0 f) {L : ℝ} (hL : 0 < L) :
    IsStronglySmoothWith L f ↔
      IsSetCocoercive L⁻¹ (TauCeti.subdifferential (innerₗ H) f) := by
  have hconj := hf.fenchelConjugate; have hL_inv : 0 < L⁻¹ := inv_pos.mpr hL
  rw [isSetCocoercive_iff_isSetStronglyMonotone_opInv, opInv_subdifferential_inGamma0 hf,
    ← VariationalAnalysis.isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential
      hconj.isProperPotential hconj.convex_epigraph hconj.lowerSemicontinuous hL_inv.le,
    VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
      hconj.isProperPotential hconj.convex_epigraph hconj.lowerSemicontinuous hL_inv,
    inv_inv, hf.biconjugate_eq]

@[simp] theorem classInv_convexSubdiffClass :
    classInv convexSubdiffClass.{u} = convexSubdiffClass.{u} := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classInv convexSubdiffClass.{u}) ↔
    B ∈ onSpace H convexSubdiffClass.{u}
  rw [mem_onSpace_classInv_iff, mem_onSpace_convexSubdiffClass_iff,
    mem_onSpace_convexSubdiffClass_iff]
  refine ⟨fun ⟨f, hf, hB⟩ ↦
      ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate, ?_⟩,
    fun ⟨f, hf, hB⟩ ↦
      ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate, ?_⟩⟩
  · rw [← opInv_subdifferential_inGamma0 hf, ← hB, opInv_opInv]
  · rw [hB, opInv_subdifferential_inGamma0 hf]

theorem classSmul_convexSubdiffClass_pos {α : ℝ} (hα : 0 < α) :
    classSmul α convexSubdiffClass.{u} = convexSubdiffClass.{u} := by
  have hsmul_sub : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {c : ℝ} (hc : 0 < c) {f : H → EReal} (hf : InGamma0 f),
      opSmul c (TauCeti.subdifferential (innerₗ H) f) =
        TauCeti.subdifferential (innerₗ H) (fun x ↦ (c : EReal) * f x) := by
    intro H _ _ c hc f hf; funext x; ext y
    have hcf : InGamma0 (fun z ↦ (c : EReal) * f z) := hf.smul_pos hc
    rw [mem_opSmul_iff, show (∃ u ∈ TauCeti.subdifferential (innerₗ H) f x, c • u = y) ↔
        c⁻¹ • y ∈ TauCeti.subdifferential (innerₗ H) f x from
      ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← heq, inv_smul_smul₀ hc.ne'],
       fun hy ↦ ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc.ne' y⟩⟩]
    by_cases hx : f x = ⊤
    · have hcx : (fun z ↦ (c : EReal) * f z) x = ⊤ := by
        dsimp; rw [hx]; exact EReal.coe_mul_top_of_pos hc
      rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) hx,
        TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H)
          (f := fun z ↦ (c : EReal) * f z) hcx]
      simp
    · have hcne : ∀ {w : EReal}, w ≠ ⊥ → (w ≠ ⊤ ↔ (c : EReal) * w ≠ ⊤) :=
        fun {w} hw ↦ by
          induction w with
          | bot => exact absurd rfl hw
          | top => simp [EReal.coe_mul_top_of_pos hc]
          | coe r =>
            rw [← EReal.coe_mul]
            exact ⟨fun _ ↦ EReal.coe_ne_top _, fun _ ↦ EReal.coe_ne_top _⟩
      have hcx : (c : EReal) * f x ≠ ⊤ := (hcne (hf.ne_bot x)).mp hx
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hf.ne_bot hx,
        TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hcf.ne_bot hcx]
      refine ⟨fun h x' hx' ↦ ?_, fun h x' hx' ↦ ?_⟩
      · have hle := mul_le_mul_of_nonneg_left (h x' ((hcne (hf.ne_bot x')).mpr hx')) hc.le
        rw [EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe, innerₗ_apply_apply]
        rw [innerₗ_apply_apply, real_inner_smul_right] at hle
        linarith [mul_inv_cancel_left₀ hc.ne' ⟪x' - x, y⟫_ℝ]
      · have hle := mul_le_mul_of_nonneg_left
          (h x' ((hcne (hf.ne_bot x')).mp hx')) (inv_pos.mpr hc).le
        rw [EReal.toReal_mul, EReal.toReal_mul, EReal.toReal_coe, innerₗ_apply_apply] at hle
        rw [innerₗ_apply_apply, real_inner_smul_right]
        linarith [inv_mul_cancel_left₀ hc.ne' (f x).toReal,
          inv_mul_cancel_left₀ hc.ne' (f x').toReal]
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (classSmul α convexSubdiffClass.{u}) ↔
    B ∈ onSpace H convexSubdiffClass.{u}
  rw [mem_onSpace_classSmul_iff, mem_onSpace_convexSubdiffClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨f, hf, hAf⟩ := (mem_onSpace_convexSubdiffClass_iff).mp hA
    exact ⟨fun x ↦ (α : EReal) * f x, hf.smul_pos hα, by rw [hAf, hsmul_sub hα hf]⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨TauCeti.subdifferential (innerₗ H) (fun x ↦ ((α⁻¹ : ℝ) : EReal) * f x),
      (mem_onSpace_convexSubdiffClass_iff).mpr ⟨_, hf.smul_pos (inv_pos.mpr hα), rfl⟩, ?_⟩
    rw [hsmul_sub hα (hf.smul_pos (inv_pos.mpr hα))]
    congr 1; funext x
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hα.ne', EReal.coe_one, one_mul]

/-- Identity-shift decomposition of strongly convex subdifferentials for $\mu \ge 0$. -/
theorem stronglyConvexSubdiffClass_eq_classShiftId {μ : ℝ} (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ = classShiftId μ convexSubdiffClass.{u} := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (stronglyConvexSubdiffClass.{u} μ) ↔
    B ∈ onSpace H (classShiftId μ convexSubdiffClass.{u})
  rw [mem_onSpace_stronglyConvexSubdiffClass_iff, mem_onSpace_classShiftId_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hsc, rfl⟩
    let g : H → EReal := fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have hg : InGamma0 g := inGamma0_sub_half_mul_norm_sq hf hsc
    have hfg : (fun z ↦ g z + (μ : EReal) * halfNormSq z) = f := by
      funext z; dsimp only [g]; rw [coe_mul_halfNormSq_eq, EReal.sub_add_cancel]
    exact ⟨TauCeti.subdifferential (innerₗ H) g,
      (mem_onSpace_convexSubdiffClass_iff).mpr ⟨g, hg, rfl⟩,
      by rw [← subdiff_add_halfNormSq hg.ne_bot hg.convex_epigraph hμ, hfg]⟩
  · rintro ⟨A, hA, hB⟩
    obtain ⟨g, hg, hAg⟩ := (mem_onSpace_convexSubdiffClass_iff).mp hA
    exact ⟨fun z ↦ g z + (μ : EReal) * halfNormSq z,
      hg.add_coe_mul_halfNormSq hμ, isStronglyConvexWith_add_coe_mul_halfNormSq hg.convex_epigraph,
      by rw [← hB, hAg, subdiff_add_halfNormSq hg.ne_bot hg.convex_epigraph hμ]⟩

theorem stronglyConvexSubdiffClass_eq_inter_stronglyMonotoneClass {μ : ℝ} (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ =
      convexSubdiffClass.{u} ∩ stronglyMonotoneClass.{u} μ := by
  refine Set.Subset.antisymm (Set.subset_inter
    (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)
    (stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ)) ?_
  rintro A ⟨⟨f, hf, hA⟩, hsm⟩
  rw [mem_stronglyMonotoneClass_iff, hA] at hsm
  exact ⟨f, hf,
    (VariationalAnalysis.isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hμ).mpr hsm, hA⟩

/-- Relational-inversion duality between $L$-smooth and $L^{-1}$-strongly convex subdifferential
classes ($L > 0$). -/
theorem smoothConvexSubdiffClass_eq_classInv {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = classInv (stronglyConvexSubdiffClass.{u} L⁻¹) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (smoothConvexSubdiffClass.{u} L) ↔
    B ∈ onSpace H (classInv (stronglyConvexSubdiffClass.{u} L⁻¹))
  rw [mem_onSpace_smoothConvexSubdiffClass_iff, mem_onSpace_classInv_iff,
    mem_onSpace_stronglyConvexSubdiffClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hsm, rfl⟩
    exact ⟨TauCeti.fenchelConjugate (innerₗ H) f, hf.fenchelConjugate,
      VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_of_isStronglySmoothWith hL hsm,
      opInv_subdifferential_inGamma0 hf⟩
  · rintro ⟨g, hg, hsc, hB⟩
    have hsm := (VariationalAnalysis.isStronglyConvexWith_iff_isStronglySmoothWith_fenchelConjugate
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous (inv_pos.mpr hL)).mp hsc
    rw [inv_inv] at hsm
    exact ⟨TauCeti.fenchelConjugate (innerₗ H) g, hg.fenchelConjugate, hsm,
      by rw [← opInv_subdifferential_inGamma0 hg, ← hB, opInv_opInv]⟩

theorem smoothConvexSubdiffClass_eq_classInv_classShiftId {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = classInv (classShiftId L⁻¹ convexSubdiffClass.{u}) := by
  rw [smoothConvexSubdiffClass_eq_classInv hL,
    stronglyConvexSubdiffClass_eq_classShiftId (inv_nonneg.mpr hL.le)]

theorem classResolvent_convexSubdiffClass {α : ℝ} (hα : 0 < α) :
    classResolvent α convexSubdiffClass.{u} = smoothConvexSubdiffClass.{u} 1 := by
  rw [classResolvent_eq, classSmul_convexSubdiffClass_pos hα,
    smoothConvexSubdiffClass_eq_classInv_classShiftId zero_lt_one, inv_one]

theorem smoothConvexSubdiffClass_subset_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L ⊆ cocoerciveClass.{u} L⁻¹ := by
  rw [smoothConvexSubdiffClass_eq_classInv hL, cocoerciveClass_eq_classInv_stronglyMonotoneClass]
  rintro A ⟨B, hB, rfl⟩
  exact ⟨B, stronglyConvexSubdiffClass_subset_stronglyMonotoneClass L⁻¹ hB, rfl⟩

theorem smoothConvexSubdiffClass_eq_inter_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L = convexSubdiffClass.{u} ∩ cocoerciveClass.{u} L⁻¹ := by
  refine Set.Subset.antisymm (Set.subset_inter
    (smoothConvexSubdiffClass_subset_convexSubdiffClass L)
    (smoothConvexSubdiffClass_subset_cocoerciveClass hL)) ?_
  rintro A ⟨⟨f, hf, hA⟩, hcoc⟩
  rw [mem_cocoerciveClass_iff, hA] at hcoc
  exact ⟨f, hf, (isStronglySmoothWith_iff_isSetCocoercive_subdifferential hf hL).mpr hcoc, hA⟩

theorem smoothConvexSubdiffClass_subset_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    smoothConvexSubdiffClass.{u} L ⊆ lipschitzClass.{u} L := by
  rcases hL.eq_or_lt with rfl | hpos
  · rintro A ⟨f, hf, hsm, hA⟩; rw [mem_lipschitzClass_iff, hA]
    obtain ⟨c, d, heq⟩ := (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine
      hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous).mp hsm
    have hsub : TauCeti.subdifferential (innerₗ A.Space) f = ofFun (fun _ ↦ c) := by
      funext x; ext w
      rw [show f = fun z : A.Space ↦ ((⟪c, z⟫_ℝ + d : ℝ) : EReal) from funext heq]
      have hcv : ConvexOn ℝ Set.univ (fun z : A.Space ↦ ⟪c, z⟫_ℝ + d) :=
        ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
      simpa using TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        (g := fun _ ↦ c) hcv (by simpa using (innerSL ℝ c).hasFDerivAt.add_const d)
    rw [hsub]; rintro x y _ _ rfl rfl; simp
  · intro A hA; have hcoc := smoothConvexSubdiffClass_subset_cocoerciveClass hpos hA
    rw [mem_cocoerciveClass_iff] at hcoc; rw [mem_lipschitzClass_iff]
    simpa only [inv_inv] using hcoc.isSetLipschitz (inv_pos.mpr hpos)

/-- Identity-shift decomposition of $(\mu, L)$-strongly convex and smooth subdifferentials. -/
theorem stronglyConvexSmoothSubdiffClass_eq_classShiftId {μ : ℝ} (hμ : 0 ≤ μ) (L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      classShiftId μ (smoothConvexSubdiffClass.{u} (L - μ)) := by
  ext T; cases T with | mk H B =>
  change B ∈ onSpace H (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
    B ∈ onSpace H (classShiftId μ (smoothConvexSubdiffClass.{u} (L - μ)))
  rw [mem_onSpace_stronglyConvexSmoothSubdiffClass_iff, mem_onSpace_classShiftId_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hsc, hsm, rfl⟩
    let g : H → EReal := fun z ↦ f z - (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    have hg : InGamma0 g := inGamma0_sub_half_mul_norm_sq hf hsc
    have hg_eq : g = fun z ↦ f z + ((((-μ) / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
      funext z; dsimp only [g]; rw [sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
    have hg_sm : IsStronglySmoothWith (L - μ) g := by
      rw [hg_eq, sub_eq_add_neg]; exact isStronglySmoothWith_add_coe_halfNormSq hsm
    have hfg : (fun z ↦ g z + (μ : EReal) * halfNormSq z) = f := by
      funext z; dsimp only [g]; rw [coe_mul_halfNormSq_eq, EReal.sub_add_cancel]
    exact ⟨TauCeti.subdifferential (innerₗ H) g,
      (mem_onSpace_smoothConvexSubdiffClass_iff).mpr ⟨g, hg, hg_sm, rfl⟩,
      by rw [← subdiff_add_halfNormSq hg.ne_bot hg.convex_epigraph hμ, hfg]⟩
  · rintro ⟨A, hA, hB⟩
    obtain ⟨g, hg, hg_sm, hAg⟩ := (mem_onSpace_smoothConvexSubdiffClass_iff).mp hA
    have hf_sm : IsStronglySmoothWith L (fun z ↦ g z + (μ : EReal) * halfNormSq z) := by
      simpa only [coe_mul_halfNormSq_eq, sub_add_cancel] using
        isStronglySmoothWith_add_coe_halfNormSq (μ := μ) hg_sm
    exact ⟨_, hg.add_coe_mul_halfNormSq hμ,
      isStronglyConvexWith_add_coe_mul_halfNormSq hg.convex_epigraph, hf_sm,
      by rw [← hB, hAg, subdiff_add_halfNormSq hg.ne_bot hg.convex_epigraph hμ]⟩

/-- Exact intersection decomposition via Rockafellar–Brezis subdifferential integration. -/
theorem stronglyConvexSmoothSubdiffClass_eq_inter (μ L : ℝ) :
    stronglyConvexSmoothSubdiffClass.{u} μ L =
      stronglyConvexSubdiffClass.{u} μ ∩ smoothConvexSubdiffClass.{u} L := by
  refine Set.Subset.antisymm
    (fun A ⟨f, hf, hsc, hsm, hA⟩ ↦ ⟨⟨f, hf, hsc, hA⟩, ⟨f, hf, hsm, hA⟩⟩) ?_
  rintro A ⟨⟨f₁, hf₁, hsc₁, hA₁⟩, ⟨f₂, hf₂, hsm₂, hA₂⟩⟩
  obtain ⟨ρ, hρ⟩ :=
    hf₁.exists_eq_add_const_of_subdifferential_eq hf₂ (hA₁.symm.trans hA₂)
  refine ⟨f₂, hf₂, ?_, hsm₂, hA₂⟩
  rw [show f₂ = fun x ↦ f₁ x + (ρ : EReal) from funext hρ]
  exact isStronglyConvexWith_add_const hsc₁ ρ

theorem stronglyConvexSmoothSubdiffClass_subset_inter {μ L : ℝ} (hL : 0 < L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊆
      stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} L⁻¹ := by
  rw [stronglyConvexSmoothSubdiffClass_eq_inter]
  exact Set.inter_subset_inter (stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ)
    (smoothConvexSubdiffClass_subset_cocoerciveClass hL)

/-! ### 3. Exact Scaled Relative Graphs of Subdifferential Classes -/

section TwoDimSubdiffModel

private abbrev E2 := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private noncomputable def vec2 (a b : ℝ) : E2.{u} :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then a else b

private lemma vec2_eq_of_any (x : E2.{u}) :
    x = vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1)) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma vec2_zero : vec2.{u} 0 0 = 0 := by
  apply (WithLp.ofLp_injective 2); funext i; simp [vec2]

private lemma vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2.{u} a₁ b₁ - vec2.{u} a₂ b₂ = vec2.{u} (a₁ - a₂) (b₁ - b₂) := by
  apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2.{u} a₁ b₁, vec2.{u} a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  have huniv : (Finset.univ : Finset (ULift.{u} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
    ext ⟨j⟩; fin_cases j <;> simp
  rw [PiLp.inner_apply, huniv, Finset.sum_pair (fun h ↦ Fin.zero_ne_one (congrArg ULift.down h))]
  simp [vec2, mul_comm]

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2.{u} a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

private lemma vec2_ne_zero_of_sq_pos {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) : vec2.{u} a b ≠ 0 := by
  intro h0; have hn := congrArg (fun v : E2.{u} ↦ ‖v‖ ^ 2) h0
  rw [norm_sq_vec2] at hn; simp at hn; linarith

private lemma vec2_one_zero_ne_zero : vec2.{u} 1 0 ≠ 0 := vec2_ne_zero_of_sq_pos (by norm_num)

private lemma norm_vec2_one_zero : ‖vec2.{u} 1 0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_vec2]; ring)

private instance : Nontrivial E2.{u} := ⟨⟨vec2 1 0, 0, vec2_one_zero_ne_zero⟩⟩

private lemma complex_normSq_id (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq z

private lemma complex_eq_of_re_norm_sq {p : ℂ} {x y : ℝ} (hre : p.re = x)
    (hn : ‖p‖ ^ 2 = x ^ 2 + y ^ 2) (him_nn : 0 ≤ p.im) (hy_nn : 0 ≤ y) :
    p = (x : ℂ) + (y : ℂ) * Complex.I := by
  have hid := complex_normSq_id p
  have him_sq : p.im ^ 2 = y ^ 2 := by linarith [hid, hn, show p.re ^ 2 = x ^ 2 by rw [hre]]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with h | h <;>
    exact Complex.ext (by simp [hre]) (by simp; linarith)

private noncomputable def absFstFun (p : E2.{u}) : EReal := ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)

private lemma inGamma0_absFstFun : InGamma0 absFstFun.{u} := by
  have hcont : Continuous (fun p : E2.{u} ↦ |p.ofLp (ULift.up 0)|) :=
    continuous_abs.comp ((continuous_apply (ULift.up 0)).comp (PiLp.continuous_ofLp 2 _))
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous,
    fun ⟨p₁, t₁⟩ h₁ ⟨p₂, t₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  simp only [absFstFun, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply] at h₁ h₂ ⊢
  calc |a * p₁.ofLp (ULift.up 0) + b * p₂.ofLp (ULift.up 0)|
      ≤ |a * p₁.ofLp (ULift.up 0)| + |b * p₂.ofLp (ULift.up 0)| := abs_add_le _ _
    _ = a * |p₁.ofLp (ULift.up 0)| + b * |p₂.ofLp (ULift.up 0)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t₁ + b * t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma vec2_one_zero_mem_subdiff_absFst {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u} (vec2 x y) := by
  change vec2.{u} 1 0 ∈ TauCeti.subdifferential (innerₗ E2.{u})
    (fun p : E2.{u} ↦ ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)) (vec2 x y)
  rw [TauCeti.mem_subdifferential_coe_iff]; intro p
  conv_lhs => rw [vec2_eq_of_any p]
  rw [vec2_sub, innerₗ_apply_apply, inner_vec2]
  have hx0 : (vec2.{u} x y).ofLp (ULift.up 0) = x := by simp [vec2]
  rw [hx0, abs_of_nonneg hx]; linarith [le_abs_self (p.ofLp (ULift.up 0))]

private lemma srg_subdifferential_absFstFun :
    srg (TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u}) =
      ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := by
  let A := TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u}
  have h0 : (0 : E2.{u}) ∈ A 0 := by
    change (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u})
      (fun p : E2.{u} ↦ ((|p.ofLp (ULift.up 0)| : ℝ) : EReal)) 0
    rw [TauCeti.mem_subdifferential_coe_iff]; intro p; simp
  refine Set.Subset.antisymm ?_ ?_
  · rw [← classSRG_monotoneClass.{u}, ← srg_hilbertOperator_of]
    exact srg_subset_classSRG
      (convexSubdiffClass_subset_monotoneClass ⟨_, inGamma0_absFstFun, rfl⟩)
  · rintro ζ (⟨z, hz, rfl⟩ | rfl)
    · rcases eq_or_ne z 0 with rfl | hzne
      · exact coe_mem_srg_iff.mpr ⟨vec2 1 0, vec2 2 0, vec2 1 0, vec2 1 0, true,
          vec2_one_zero_mem_subdiff_absFst zero_le_one 0,
          vec2_one_zero_mem_subdiff_absFst (by norm_num) 0,
          fun h ↦ by
            have h' := congrArg (fun p : E2.{u} ↦ p.ofLp (ULift.up 0)) h; simp [vec2] at h',
          (srgPoint_same_val _ _ _ true).symm⟩
      · have hnsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzne)
        let x₁ : E2.{u} := vec2 (z.re / ‖z‖ ^ 2) (z.im / ‖z‖ ^ 2)
        have hz_sq := complex_normSq_id z
        have hx₁_sq : ‖x₁‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
          dsimp only [x₁]; rw [norm_sq_vec2, div_pow, div_pow, ← add_div, hz_sq,
            sq (‖z‖ ^ 2), div_self_mul_self']
        have hx₁_ne : x₁ ≠ 0 := fun h ↦ by
          rw [h, norm_zero, zero_pow two_ne_zero] at hx₁_sq
          exact (inv_pos.mpr hnsq_pos).ne' hx₁_sq.symm
        have hu₁ := vec2_one_zero_mem_subdiff_absFst (div_nonneg hz hnsq_pos.le)
          (z.im / ‖z‖ ^ 2)
        let p : ℂ := srgPoint (vec2.{u} 1 0) 0 x₁ 0 true
        have hp_re : p.re = z.re := by
          dsimp only [p, x₁]
          rw [srgPoint_re _ _ hx₁_ne, sub_zero, sub_zero, inner_vec2, hx₁_sq]
          field_simp [hnsq_pos.ne']; ring
        have hp_nsq : ‖p‖ ^ 2 = ‖z‖ ^ 2 := by
          dsimp only [p]; rw [norm_srgPoint, div_pow, sub_zero, sub_zero, norm_vec2_one_zero,
            one_pow, hx₁_sq, one_div, inv_inv]
        have hp_im_sq : p.im ^ 2 = z.im ^ 2 := by
          linarith [complex_normSq_id p, hz_sq, hp_nsq, show p.re ^ 2 = z.re ^ 2 by rw [hp_re]]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp_im_sq with him | him
        · exact coe_mem_srg_iff.mpr ⟨x₁, 0, vec2 1 0, 0, true, hu₁, h0, hx₁_ne,
            (Complex.ext hp_re him).symm⟩
        · have hconj : srgPoint (vec2.{u} 1 0) 0 x₁ 0 false = conj p :=
            (conj_srgPoint (vec2.{u} 1 0) 0 x₁ 0 true).symm
          exact coe_mem_srg_iff.mpr ⟨x₁, 0, vec2 1 0, 0, false, hu₁, h0, hx₁_ne,
            (by rw [hconj]; exact Complex.ext (by simp [hp_re]) (by simp [him]))⟩
    · rw [infty_mem_srg_iff, isAtMostSingleValued_iff]; push Not
      exact ⟨0, vec2 1 0, by simpa [vec2_zero] using vec2_one_zero_mem_subdiff_absFst le_rfl 0,
        0, h0, vec2_one_zero_ne_zero⟩

/-! #### Exact SRG Theorems -/

/-- Exact Scaled Relative Graph of `convexSubdiffClass`. -/
theorem classSRG_convexSubdiffClass :
    classSRG convexSubdiffClass.{u} = ((↑) '' {z : ℂ | 0 ≤ z.re}) ∪ {OnePoint.infty} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← classSRG_monotoneClass.{u}]
    exact classSRG_mono convexSubdiffClass_subset_monotoneClass
  · rw [← srg_subdifferential_absFstFun.{u},
      ← srg_hilbertOperator_of (TauCeti.subdifferential (innerₗ E2.{u}) absFstFun.{u})]
    exact srg_subset_classSRG ⟨absFstFun.{u}, inGamma0_absFstFun, rfl⟩

theorem finiteClassSRG_convexSubdiffClass :
    finiteClassSRG convexSubdiffClass.{u} = {z : ℂ | 0 ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_convexSubdiffClass]

/-- Exact Scaled Relative Graph of `stronglyConvexSubdiffClass μ` for $\mu \ge 0$. -/
theorem classSRG_stronglyConvexSubdiffClass {μ : ℝ} (hμ : 0 ≤ μ) :
    classSRG (stronglyConvexSubdiffClass.{u} μ) =
      ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := by
  rw [stronglyConvexSubdiffClass_eq_classShiftId hμ, classSRG_classShiftId,
    classSRG_convexSubdiffClass, ← classSRG_monotoneClass.{u}, ← stronglyMonotoneClass_zero.{u},
    ← classSRG_classShiftId, classShiftId_stronglyMonotoneClass.{u}, add_zero,
    classSRG_stronglyMonotoneClass.{u}]

theorem finiteClassSRG_stronglyConvexSubdiffClass {μ : ℝ} (hμ : 0 ≤ μ) :
    finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) = {z : ℂ | μ ≤ z.re} := by
  ext z; simp [finiteClassSRG_def, classSRG_stronglyConvexSubdiffClass hμ]

/-- Exact Scaled Relative Graph of `smoothConvexSubdiffClass L` for $L \ge 0$. -/
theorem classSRG_smoothConvexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    classSRG (smoothConvexSubdiffClass.{u} L) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
  rcases hL.eq_or_lt with rfl | hpos
  · refine Set.Subset.antisymm ?_ ?_
    · simpa [classSRG_lipschitzClass.{u} le_rfl] using
        classSRG_mono (smoothConvexSubdiffClass_subset_lipschitzClass.{u} le_rfl)
    · simp only [zero_div, Complex.ofReal_zero, Metric.closedBall_zero, Set.image_singleton,
        Set.singleton_subset_iff]
      let f0 : E2.{u} → EReal := fun _ ↦ ((0 : ℝ) : EReal)
      have hf0 : InGamma0 f0 :=
        ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩, lowerSemicontinuous_const, by
          convert (convexOn_const (0 : ℝ)
            (convex_univ (𝕜 := ℝ) (E := E2.{u}))).convex_epigraph using 1
          ext ⟨z, r⟩; simp [f0]⟩
      have hf0_sm : IsStronglySmoothWith 0 f0 :=
        VariationalAnalysis.isStronglySmoothWith_zero_iff.mpr
          ⟨fun _ ↦ ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩,
            concaveOn_const 0 convex_univ⟩
      have h0_mem : ∀ z : E2.{u},
          (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u}) f0 z := fun z ↦ by
        change (0 : E2.{u}) ∈ TauCeti.subdifferential (innerₗ E2.{u})
          (fun _ : E2.{u} ↦ ((0 : ℝ) : EReal)) z
        rw [TauCeti.mem_subdifferential_coe_iff]; simp
      exact mem_classSRG_iff.mpr
        ⟨HilbertOperator.of (TauCeti.subdifferential (innerₗ E2.{u}) f0),
          ⟨f0, hf0, hf0_sm, rfl⟩,
          coe_mem_srg_iff.mpr ⟨vec2 1 0, 0, 0, 0, true, h0_mem _, h0_mem _, vec2_one_zero_ne_zero,
            (srgPoint_same_val _ _ _ true).symm⟩⟩
  · have hinv : 0 < L⁻¹ := inv_pos.mpr hpos
    rw [smoothConvexSubdiffClass_eq_classInv hpos, classSRG_classInv,
      classSRG_stronglyConvexSubdiffClass hinv.le, ← classSRG_stronglyMonotoneClass.{u},
      ← classSRG_classInv, ← cocoerciveClass_eq_classInv_stronglyMonotoneClass.{u},
      classSRG_cocoerciveClass.{u} hinv, show (2 * L⁻¹)⁻¹ = L / 2 by field_simp [hpos.ne']]

theorem finiteClassSRG_smoothConvexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    finiteClassSRG (smoothConvexSubdiffClass.{u} L) =
      Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
  ext z; simp [finiteClassSRG_def, classSRG_smoothConvexSubdiffClass hL]

theorem mem_finiteClassSRG_smoothConvexSubdiffClass_iff {L : ℝ} (hL : 0 ≤ L) {z : ℂ} :
    z ∈ finiteClassSRG (smoothConvexSubdiffClass.{u} L) ↔ ‖z‖ ^ 2 ≤ L * z.re := by
  rw [finiteClassSRG_smoothConvexSubdiffClass hL, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ L / 2), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact Scaled Relative Graph of `stronglyConvexSmoothSubdiffClass μ L` for $0 \le \mu \le L$. -/
theorem classSRG_stronglyConvexSmoothSubdiffClass {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2) := by
  rw [stronglyConvexSmoothSubdiffClass_eq_classShiftId hμ L, classSRG_classShiftId,
    classSRG_smoothConvexSubdiffClass (sub_nonneg.mpr hμL)]
  ext ζ; induction ζ using OnePoint.rec with
  | infty => simp
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm]
    rw [show w - (μ : ℂ) - (((L - μ) / 2 : ℝ) : ℂ) = w - (((μ + L) / 2 : ℝ) : ℂ) by
      push_cast; ring]

theorem finiteClassSRG_stronglyConvexSmoothSubdiffClass {μ L : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) :
    finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) =
      Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2) := by
  ext z; simp [finiteClassSRG_def, classSRG_stronglyConvexSmoothSubdiffClass hμ hμL]

theorem mem_finiteClassSRG_stronglyConvexSmoothSubdiffClass_iff {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) {z : ℂ} :
    z ∈ finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ↔
      ‖z‖ ^ 2 + μ * L ≤ (μ + L) * z.re := by
  rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hμL) zero_le_two),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact SRG of `subdiffClass μ ⊤` for `0 ≤ μ`: `{z : ℂ | μ ≤ z.re} ∪ {∞}`. -/
theorem classSRG_subdiffClass_top {μ : ℝ} (hμ : 0 ≤ μ) :
    classSRG (subdiffClass.{u} μ ⊤) =
      ((↑) '' {z : ℂ | μ ≤ z.re}) ∪ {OnePoint.infty} := by
  rw [subdiffClass_top, classSRG_stronglyConvexSubdiffClass hμ]

theorem finiteClassSRG_subdiffClass_top {μ : ℝ} (hμ : 0 ≤ μ) :
    finiteClassSRG (subdiffClass.{u} μ ⊤) = {z : ℂ | μ ≤ z.re} := by
  rw [subdiffClass_top, finiteClassSRG_stronglyConvexSubdiffClass hμ]

/-- Exact SRG of `subdiffClass μ (L₀ : WithTop ℝ)` for `0 ≤ μ ≤ L₀`. -/
theorem classSRG_subdiffClass_coe {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    classSRG (subdiffClass.{u} μ (L₀ : WithTop ℝ)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((L₀ + μ) / 2 : ℝ) : ℂ) ((L₀ - μ) / 2) := by
  rw [subdiffClass_coe (hμ.trans hμL), classSRG_stronglyConvexSmoothSubdiffClass hμ hμL,
    add_comm μ L₀]

@[simp] theorem finiteClassSRG_subdiffClass_coe {μ L₀ : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L₀) :
    finiteClassSRG (subdiffClass.{u} μ (L₀ : WithTop ℝ)) =
      Metric.closedBall (((L₀ + μ) / 2 : ℝ) : ℂ) ((L₀ - μ) / 2) := by
  rw [subdiffClass_coe (hμ.trans hμL), finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL,
    add_comm μ L₀]

/-! #### Resolvent SRG Theorems -/

private lemma norm_sub_coe_real_sq (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * a * z.re + a ^ 2 := by
  have hz := complex_normSq_id z; have hza := complex_normSq_id (z - (a : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hza
  linarith

private lemma norm_one_sub_coe_mul_sq (c : ℝ) (w : ℂ) :
    ‖(1 : ℂ) - (c : ℂ) * w‖ ^ 2 = 1 - 2 * c * w.re + c ^ 2 * ‖w‖ ^ 2 := by
  have hw := complex_normSq_id w; have h1 := complex_normSq_id ((1 : ℂ) - (c : ℂ) * w)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub] at h1
  nlinarith

private lemma invSet_coe_closedBall {c r : ℝ} (hc : 0 < c - r) (hr : 0 ≤ r) :
    OnePoint.invSet (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c : ℂ) r) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((c - r)⁻¹ + (c + r)⁻¹) / 2 : ℝ) : ℂ)
          (((c - r)⁻¹ - (c + r)⁻¹) / 2) := by
  let p : ℝ := (c - r) * (c + r); have hcp : 0 < c + r := by linarith
  have hp_pos : 0 < p := mul_pos hc hcp
  let c' : ℝ := ((c - r)⁻¹ + (c + r)⁻¹) / 2
  let r' : ℝ := ((c - r)⁻¹ - (c + r)⁻¹) / 2
  have hc'_eq : c' = c / p := by dsimp only [c', p]; field_simp [hc.ne', hcp.ne']; ring
  have hr'_nn : 0 ≤ r' := by
    rw [show r' = r / p by dsimp only [r', p]; field_simp [hc.ne', hcp.ne']; ring]
    exact div_nonneg hr hp_pos.le
  have h0_not1 : (0 : ℂ) ∉ Metric.closedBall (c : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith
  have h0_not2 : (0 : ℂ) ∉ Metric.closedBall (c' : ℂ) r' := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg (by dsimp only [c']; positivity)]
    dsimp only [c', r']; linarith [inv_pos.mpr hcp]
  have hequiv : ∀ z : ℂ, z ≠ 0 → (z⁻¹ ∈ Metric.closedBall (c : ℂ) r ↔
      z ∈ Metric.closedBall (c' : ℂ) r') := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) hr, ← sq_le_sq₀ (norm_nonneg _) hr'_nn]
    have hzn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    have hid : ‖z⁻¹ - (c : ℂ)‖ ^ 2 * ‖z‖ ^ 2 = ‖1 - (c : ℂ) * z‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul, sub_mul, inv_mul_cancel₀ hz]
    have hscl : ‖z⁻¹ - (c : ℂ)‖ ^ 2 ≤ r ^ 2 ↔
        ‖(1 : ℂ) - (c : ℂ) * z‖ ^ 2 ≤ r ^ 2 * ‖z‖ ^ 2 :=
      ⟨fun h ↦ by simpa [hid] using mul_le_mul_of_nonneg_right h hzn.le,
        fun h ↦ le_of_mul_le_mul_right (by simpa [hid] using h) hzn⟩
    rw [hscl, norm_one_sub_coe_mul_sq, norm_sub_coe_real_sq]
    have hc'sq : c' ^ 2 - r' ^ 2 = p⁻¹ := by
      dsimp only [c', r', p]; field_simp [hc.ne', hcp.ne']; ring
    have hmul_p : ‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 ≤ r' ^ 2 ↔
        p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2) ≤ 0 :=
      ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hp_pos.le (by linarith),
        fun h ↦ by linarith [nonpos_of_mul_nonpos_right h hp_pos]⟩
    have hid2 : p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2) =
        (1 - 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2) - r ^ 2 * ‖z‖ ^ 2 := by
      calc p * (‖z‖ ^ 2 - 2 * c' * z.re + c' ^ 2 - r' ^ 2)
          = p * ‖z‖ ^ 2 - 2 * (p * c') * z.re + p * (c' ^ 2 - r' ^ 2) := by ring
        _ = (c ^ 2 - r ^ 2) * ‖z‖ ^ 2 - 2 * c * z.re + 1 := by
            rw [hc'sq, hc'_eq, mul_div_cancel₀ _ hp_pos.ne', mul_inv_cancel₀ hp_pos.ne']; ring
        _ = (1 - 2 * c * z.re + c ^ 2 * ‖z‖ ^ 2) - r ^ 2 * ‖z‖ ^ 2 := by ring
    rw [hmul_p, hid2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  ext w; induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.infty_mem_invSet_iff]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, and_false, exists_false,
      exists_eq_right, iff_false]; exact h0_not1
  | coe z =>
    rw [OnePoint.mem_invSet_iff]; by_cases hz : z = 0
    · subst hz; rw [OnePoint.extInv_zero]
      simp only [Set.mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
        OnePoint.coe_eq_coe, exists_eq_right, false_iff]; exact h0_not2
    · rw [OnePoint.extInv_coe_of_ne_zero hz]
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]; exact hequiv z hz

/-- Exact SRG of `classResolvent α (stronglyConvexSubdiffClass μ)` for `α > 0`, `μ ≥ 0`. -/
theorem classSRG_classResolvent_stronglyConvexSubdiffClass {α μ : ℝ} (hα : 0 < α)
    (hμ : 0 ≤ μ) :
    classSRG (classResolvent α (stronglyConvexSubdiffClass.{u} μ)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  have h1 : classSRG (classResolvent α (stronglyConvexSubdiffClass.{u} μ)) =
      classSRG (classResolvent α (stronglyMonotoneClass.{u} μ)) := by
    rw [classSRG_classResolvent hα.ne', classSRG_classResolvent hα.ne',
      classSRG_stronglyConvexSubdiffClass hμ, classSRG_stronglyMonotoneClass]
  rw [h1, classResolvent_stronglyMonotoneClass hα,
    classSRG_cocoerciveClass (by positivity [hα, hμ])]

@[simp] theorem finiteClassSRG_classResolvent_stronglyConvexSubdiffClass {α μ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) :
    finiteClassSRG (classResolvent α (stronglyConvexSubdiffClass.{u} μ)) =
      Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  ext z; simp [finiteClassSRG_def, classSRG_classResolvent_stronglyConvexSubdiffClass hα hμ]

/-- Exact SRG of `classResolvent α (stronglyConvexSmoothSubdiffClass μ L₀)` for `α > 0` and
`0 ≤ μ ≤ L₀`: closed disk with endpoints `(1 + α * L₀)⁻¹` and `(1 + α * μ)⁻¹`. -/
theorem classSRG_classResolvent_stronglyConvexSmoothSubdiffClass {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    classSRG (classResolvent α (stronglyConvexSmoothSubdiffClass.{u} μ L₀)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
          (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  rw [classSRG_classResolvent hα.ne', classSRG_stronglyConvexSmoothSubdiffClass hμ hμL]
  let c₀ := (μ + L₀) / 2; let r₀ := (L₀ - μ) / 2
  let c₁ := 1 + α * c₀; let r₁ := α * r₀
  have hc₁ : c₁ - r₁ = 1 + α * μ := by dsimp only [c₁, r₁, c₀, r₀]; ring
  have hc₂ : c₁ + r₁ = 1 + α * L₀ := by dsimp only [c₁, r₁, c₀, r₀]; ring
  have hinner : OnePoint.addComplexSet 1 (OnePoint.smulRealSet α
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c₀ : ℂ) r₀)) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (c₁ : ℂ) r₁ := by
    ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe w =>
      rw [OnePoint.coe_mem_addComplexSet_iff, OnePoint.coe_mem_smulRealSet_iff hα.ne']
      simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
        dist_eq_norm]
      have hid : α⁻¹ • (w - 1) - (c₀ : ℂ) = ((α : ℂ)⁻¹) * (w - (c₁ : ℂ)) := by
        have hc₁c : (c₁ : ℂ) = 1 + (α : ℂ) * (c₀ : ℂ) := by
          dsimp only [c₁]; push_cast; ring
        rw [Complex.real_smul, Complex.ofReal_inv, hc₁c]; field_simp [hα.ne']; ring
      rw [hid, ← Complex.ofReal_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr hα).le, inv_mul_le_iff₀ hα]
  rw [hinner, invSet_coe_closedBall (by rw [hc₁]; positivity [hα, hμ])
    (by dsimp only [r₁, r₀]; positivity [hα, sub_nonneg.mpr hμL]), hc₁, hc₂]

@[simp] theorem finiteClassSRG_classResolvent_stronglyConvexSmoothSubdiffClass {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    finiteClassSRG (classResolvent α (stronglyConvexSmoothSubdiffClass.{u} μ L₀)) =
      Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
        (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  ext z; simp [finiteClassSRG_def,
    classSRG_classResolvent_stronglyConvexSmoothSubdiffClass hα hμ hμL]

/-- Exact SRG of `classResolvent α (subdiffClass μ ⊤)` for `α > 0`, `μ ≥ 0`. -/
theorem classSRG_classResolvent_subdiffClass_top {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    classSRG (classResolvent α (subdiffClass.{u} μ ⊤)) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  rw [subdiffClass_top, classSRG_classResolvent_stronglyConvexSubdiffClass hα hμ]

theorem finiteClassSRG_classResolvent_subdiffClass_top {α μ : ℝ} (hα : 0 < α)
    (hμ : 0 ≤ μ) :
    finiteClassSRG (classResolvent α (subdiffClass.{u} μ ⊤)) =
      Metric.closedBall (((2 * (1 + α * μ))⁻¹ : ℝ) : ℂ) (2 * (1 + α * μ))⁻¹ := by
  rw [subdiffClass_top, finiteClassSRG_classResolvent_stronglyConvexSubdiffClass hα hμ]

/-- Exact SRG of `classResolvent α (subdiffClass μ ↑L₀)` for `α > 0`, `0 ≤ μ ≤ L₀`. -/
theorem classSRG_classResolvent_subdiffClass_coe {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    classSRG (classResolvent α (subdiffClass.{u} μ (L₀ : WithTop ℝ))) =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
          (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  rw [subdiffClass_coe (hμ.trans hμL),
    classSRG_classResolvent_stronglyConvexSmoothSubdiffClass hα hμ hμL]

@[simp] theorem finiteClassSRG_classResolvent_subdiffClass_coe {α μ L₀ : ℝ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    finiteClassSRG (classResolvent α (subdiffClass.{u} μ (L₀ : WithTop ℝ))) =
      Metric.closedBall ((((1 + α * μ)⁻¹ + (1 + α * L₀)⁻¹) / 2 : ℝ) : ℂ)
        (((1 + α * μ)⁻¹ - (1 + α * L₀)⁻¹) / 2) := by
  rw [subdiffClass_coe (hμ.trans hμL),
    finiteClassSRG_classResolvent_stronglyConvexSmoothSubdiffClass hα hμ hμL]

/-! ### 4. Symmetry of Linear Subdifferentials, Non-SRG-Fullness, and Right-Arc Hulls -/

/-- Every continuous linear operator $T : H \toL[\mathbb{R}] H$ with graph $\partial f$ is
symmetric: $\langle T x, y \rangle = \langle x, T y \rangle$. -/
theorem inner_apply_eq_of_ofFun_eq_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {f : H → EReal}
    (hTf : ofFun T = TauCeti.subdifferential (innerₗ H) f) (x y : H) :
    ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  obtain ⟨_, hgrad⟩ := VariationalAnalysis.hasLipschitzGrad_of_mem_subdifferential_lipschitz
    (norm_nonneg T) (fun z ↦ by rw [← hTf]; rfl) fun y₁ y₂ ↦ by
      rw [← map_sub]; exact T.le_opNorm (y₁ - y₂)
  set φ : H → ℝ := fun z ↦ (f z).toReal
  have hquad : ∀ z : H, φ z = φ 0 + (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ := fun z ↦ by
    let ψ : ℝ → ℝ := fun t ↦ φ (t • z) - (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ * t ^ 2
    have hψ : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
      have ht : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
        simpa using (hasDerivAt_id t).smul_const z
      have hφ : HasDerivAt (fun s : ℝ ↦ φ (s • z)) (t * ⟪T z, z⟫_ℝ) t := by
        simpa [Function.comp_def, innerSL_apply_apply] using
          (hgrad.hasFDerivAt (t • z)).comp_hasDerivAt t ht
      have hq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ⟪T z, z⟫_ℝ * s ^ 2)
          (t * ⟪T z, z⟫_ℝ) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * ⟪T z, z⟫_ℝ)) using 1; ring
      have hd := hφ.sub hq; rwa [sub_self] at hd
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hψ t).differentiableAt)
      (fun t ↦ (hψ t).deriv) 1 0
    simp only [ψ, one_smul, zero_smul] at hc; linarith
  let γ : ℝ → ℝ := fun t ↦ φ (x + t • y)
  have hγ₁ : HasDerivAt γ ⟪T x, y⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    simpa [γ, Function.comp_def, zero_smul, add_zero, innerSL_apply_apply] using
      (hgrad.hasFDerivAt (x + (0 : ℝ) • y)).comp_hasDerivAt (0 : ℝ) hpath
  have hγ_eq : γ = fun t ↦ (φ 0 + (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ) +
      ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ)) * t +
      ((1 / 2 : ℝ) * ⟪T y, y⟫_ℝ) * t ^ 2 := by
    funext t; dsimp only [γ]; rw [hquad (x + t • y)]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hγ₂ : HasDerivAt γ ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ)) 0 := by
    rw [hγ_eq]
    have hd1 := (hasDerivAt_const (0 : ℝ) (φ 0 + (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul ((1 / 2 : ℝ) * (⟪T x, y⟫_ℝ + ⟪T y, x⟫_ℝ)))
    have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * ⟪T y, y⟫_ℝ)
    convert hd1.add hd2 using 1
    · ext t; simp [id_eq]
    · simp
  linarith [hγ₁.unique hγ₂, real_inner_comm x (T y)]

private lemma norm_rotScaleVec (z : ℂ) (x : E2.{u}) :
    ‖vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
      (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))‖ = ‖z‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_vec2]
  have hx := norm_sq_vec2 (x.ofLp (ULift.up 0)) (x.ofLp (ULift.up 1))
  rw [← vec2_eq_of_any x] at hx; rw [hx, ← complex_normSq_id z]; ring

private noncomputable def rotScaleCLM (z : ℂ) : E2.{u} →L[ℝ] E2.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ vec2 (z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1))
        (z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1))
      map_add' := fun x y ↦ by
        apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring
      map_smul' := fun c x ↦ by
        apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [vec2] <;> ring }
    ‖z‖ fun x ↦ (norm_rotScaleVec z x).le

private lemma inner_rotScaleCLM_sub (z : ℂ) (x y : E2.{u}) :
    ⟪x - y, rotScaleCLM.{u} z x - rotScaleCLM.{u} z y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  rw [← map_sub]
  set a : ℝ := (x - y).ofLp (ULift.up 0); set b : ℝ := (x - y).ofLp (ULift.up 1)
  have hxy_eq : x - y = vec2 a b := vec2_eq_of_any (x - y)
  have hxy_sq : ‖x - y‖ ^ 2 = a ^ 2 + b ^ 2 := by rw [hxy_eq, norm_sq_vec2]
  have hr : rotScaleCLM.{u} z (x - y) = vec2 (z.re * a - z.im * b) (z.im * a + z.re * b) := rfl
  rw [hr, hxy_sq]; conv_lhs => rw [hxy_eq]
  rw [inner_vec2]; ring

private lemma srg_ofFun_rotScaleCLM (z : ℂ) :
    srg (ofFun (rotScaleCLM.{u} z)) =
      {((z : ℂ) : OnePoint ℂ), ((conj z : ℂ) : OnePoint ℂ)} := by
  have hp_mem : ∀ {x y : E2.{u}} (hxy : x ≠ y) (sgn : Bool),
      srgPoint (rotScaleCLM.{u} z x) (rotScaleCLM.{u} z y) x y sgn = z ∨
        srgPoint (rotScaleCLM.{u} z x) (rotScaleCLM.{u} z y) x y sgn = conj z := by
    intro x y hxy sgn; let p := srgPoint (rotScaleCLM.{u} z x) (rotScaleCLM.{u} z y) x y sgn
    have hre : p.re = z.re := by
      dsimp only [p]; rw [srgPoint_re _ _ hxy, real_inner_comm, inner_rotScaleCLM_sub,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne']
    have hn : ‖rotScaleCLM.{u} z (x - y)‖ = ‖z‖ * ‖x - y‖ := norm_rotScaleVec z (x - y)
    have hnorm : ‖p‖ = ‖z‖ := by
      dsimp only [p]; rw [norm_srgPoint, ← map_sub, hn,
        mul_div_cancel_right₀ _ (norm_sub_pos_iff.mpr hxy).ne']
    have him_sq : p.im ^ 2 = z.im ^ 2 := by
      linarith [complex_normSq_id p, complex_normSq_id z,
        show ‖p‖ ^ 2 = ‖z‖ ^ 2 by rw [hnorm], show p.re ^ 2 = z.re ^ 2 by rw [hre]]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · exact Or.inl (Complex.ext hre him)
    · exact Or.inr (Complex.ext (by simpa [p] using hre) (by simpa [p] using him))
  refine Set.Subset.antisymm ?_ ?_
  · intro ζ hζ; induction ζ using OnePoint.rec with
    | infty => exact absurd (isAtMostSingleValued_ofFun _) (infty_mem_srg_iff.mp hζ)
    | coe w =>
      obtain ⟨x, y, _, _, sgn, rfl, rfl, hxy, rfl⟩ := coe_mem_srg_iff.mp hζ
      rcases hp_mem hxy sgn with hw | hw <;> simp [hw]
  · let e1 := vec2.{u} 1 0; let T := rotScaleCLM.{u} z
    have hm := hp_mem (x := e1) (y := 0) vec2_one_zero_ne_zero true
    have hc : conj (srgPoint (T e1) (T 0) e1 0 true) = srgPoint (T e1) (T 0) e1 0 false :=
      conj_srgPoint _ _ _ _ true
    have ht : ((srgPoint (T e1) (T 0) e1 0 true : ℂ) : OnePoint ℂ) ∈ srg (ofFun T) :=
      coe_mem_srg_iff.mpr ⟨e1, 0, _, _, true, rfl, rfl, vec2_one_zero_ne_zero, rfl⟩
    have hf : ((srgPoint (T e1) (T 0) e1 0 false : ℂ) : OnePoint ℂ) ∈ srg (ofFun T) :=
      coe_mem_srg_iff.mpr ⟨e1, 0, _, _, false, rfl, rfl, vec2_one_zero_ne_zero, rfl⟩
    rintro _ (rfl | rfl) <;> rcases hm with heq | heq
    · rwa [heq] at ht
    · rw [heq, Complex.conj_conj] at hc; rwa [← hc] at hf
    · rw [heq] at hc; rwa [← hc] at hf
    · rwa [heq] at ht

private lemma notMem_rotScaleCLM {z : ℂ} (hz : z.im ≠ 0) :
    HilbertOperator.of (ofFun (rotScaleCLM.{u} z)) ∉ convexSubdiffClass.{u} :=
  fun ⟨f, _, h⟩ ↦ by
    have h' : ofFun (rotScaleCLM.{u} z) = TauCeti.subdifferential (innerₗ E2.{u}) f := h
    have hsym := inner_apply_eq_of_ofFun_eq_subdifferential h' (vec2 1 0) (vec2 0 1)
    have h1 : rotScaleCLM.{u} z (vec2 1 0) = vec2 z.re z.im := by
      apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [rotScaleCLM, vec2]
    have h2 : rotScaleCLM.{u} z (vec2 0 1) = vec2 (-z.im) z.re := by
      apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [rotScaleCLM, vec2]
    rw [h1, h2, inner_vec2, inner_vec2] at hsym; exact hz (by linarith)

/-- Explicit continuous linear rotation witness on $\mathbb{R}^2$ (`E2`) whose SRG is
$\{i, -i\} \subseteq \mathcal{G}(\partial \mathcal{F}_{0, \infty})$ yet which belongs to
`monotoneClass` and not to `convexSubdiffClass`. -/
theorem exists_linear_srg_subset_notMem_convexSubdiffClass :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H),
      srg (ofFun T) = {((Complex.I : ℂ) : OnePoint ℂ), ((-Complex.I : ℂ) : OnePoint ℂ)} ∧
      srg (ofFun T) ⊆ classSRG convexSubdiffClass.{u} ∧
      HilbertOperator.of (ofFun T) ∈ monotoneClass.{u} ∧
      HilbertOperator.of (ofFun T) ∉ convexSubdiffClass.{u} := by
  refine ⟨E2.{u}, inferInstance, inferInstance, inferInstance, rotScaleCLM.{u} Complex.I,
    by simpa using srg_ofFun_rotScaleCLM.{u} Complex.I, ?_, ?_, notMem_rotScaleCLM (by simp)⟩
  · rw [srg_ofFun_rotScaleCLM, classSRG_convexSubdiffClass]
    rintro _ (rfl | rfl) <;> exact Or.inl ⟨_, by simp, rfl⟩
  · refine (isSRGFull_monotoneClass _).mpr ?_
    rw [srg_hilbertOperator_of, srg_ofFun_rotScaleCLM, classSRG_monotoneClass]
    rintro _ (rfl | rfl) <;> exact Or.inl ⟨_, by simp, rfl⟩

/-- Explicit continuous linear shifted-rotation witness on $\mathbb{R}^2$ (`E2`) for
$0 \le \mu < L$ whose SRG lies on the boundary of
$\mathcal{G}(\partial \mathcal{F}_{\mu, L})$ yet which is not a subdifferential. -/
theorem exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H),
      srg (ofFun T) ⊆ classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ∧
      HilbertOperator.of (ofFun T) ∈
        stronglyMonotoneClass.{u} μ ∩ cocoerciveClass.{u} L⁻¹ ∧
      HilbertOperator.of (ofFun T) ∉ convexSubdiffClass.{u} := by
  let z : ℂ := (((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I
  have hz_mem : z ∈ finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
    have hz_sub : z - (((μ + L) / 2 : ℝ) : ℂ) = (((L - μ) / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; ring
    rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL.le, Metric.mem_closedBall,
      dist_eq_norm, hz_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hsrg_sub : srg (ofFun (rotScaleCLM.{u} z)) ⊆
      classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) := by
    rw [srg_ofFun_rotScaleCLM]; rintro _ (rfl | rfl)
    · exact hz_mem
    · exact conj_mem_finiteClassSRG_iff.mpr hz_mem
  have hL_pos : 0 < L := lt_of_le_of_lt hμ hμL
  refine ⟨E2.{u}, inferInstance, inferInstance, inferInstance, rotScaleCLM.{u} z, hsrg_sub, ?_,
    notMem_rotScaleCLM (by simp [z]; linarith)⟩
  refine ((isSRGFull_inter (isSRGFull_stronglyMonotoneClass μ)
    (isSRGFull_cocoerciveClass (inv_pos.mpr hL_pos))) _).mpr ?_
  rw [srg_hilbertOperator_of]
  exact hsrg_sub.trans (classSRG_mono (stronglyConvexSmoothSubdiffClass_subset_inter hL_pos))

end TwoDimSubdiffModel

private lemma not_srgFull_of_sub {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : 𝒜 ⊆ convexSubdiffClass.{u}) : ¬ IsSRGFull 𝒜 := fun hfull ↦
  not_isSRGFull_maximalMonotoneClass.{u} <| isSRGFull_iff_forall_subset.mpr fun _ _ ↦ by
    obtain ⟨_, _, hsrg, hnot⟩ :=
      not_isMaximalMonotone_singleton_zero (H := EuclideanSpace ℝ (ULift.{u} (Fin 2)))
    exact (hnot (convexSubdiffClass_subset_maximalMonotone
      (h𝒜 (hfull.mem_of_srg_eq_empty hsrg)))).elim

/-- `convexSubdiffClass` ($\partial \mathcal{F}_{0, \infty}$) is NOT SRG-full. -/
theorem not_isSRGFull_convexSubdiffClass : ¬ IsSRGFull convexSubdiffClass.{u} :=
  not_srgFull_of_sub Set.Subset.rfl

theorem not_isSRGFull_stronglyConvexSubdiffClass (μ : ℝ) :
    ¬ IsSRGFull (stronglyConvexSubdiffClass.{u} μ) :=
  not_srgFull_of_sub (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)

theorem not_isSRGFull_smoothConvexSubdiffClass (L : ℝ) :
    ¬ IsSRGFull (smoothConvexSubdiffClass.{u} L) :=
  not_srgFull_of_sub (smoothConvexSubdiffClass_subset_convexSubdiffClass L)

theorem not_isSRGFull_stronglyConvexSmoothSubdiffClass (μ L : ℝ) :
    ¬ IsSRGFull (stronglyConvexSmoothSubdiffClass.{u} μ L) :=
  not_srgFull_of_sub ((stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans
    (Set.inter_subset_left.trans (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ)))

theorem not_isSRGFull_subdiffClass {μ : ℝ} {L : WithTop ℝ}
    (_hμ : 0 ≤ μ) (_hμL : (μ : WithTop ℝ) < L) : ¬ IsSRGFull (subdiffClass.{u} μ L) :=
  not_srgFull_of_sub (subdiffClass_subset_convexSubdiffClass μ L)

theorem hasRightArcProperty_srgHull_stronglyConvexSubdiffClass {μ : ℝ} (hμ : 0 ≤ μ) :
    HasRightArcProperty (srgHull (stronglyConvexSubdiffClass.{u} μ)) := by
  have heq : srgHull (stronglyConvexSubdiffClass.{u} μ) = stronglyMonotoneClass.{u} μ := by
    ext A; rw [mem_srgHull_iff, classSRG_stronglyConvexSubdiffClass hμ,
      ← classSRG_stronglyMonotoneClass.{u} μ]
    exact (isSRGFull_iff.mp (isSRGFull_stronglyMonotoneClass.{u} μ) A).symm
  rw [heq]; exact hasRightArcProperty_stronglyMonotoneClass μ

theorem hasRightArcProperty_srgHull_stronglyConvexSmoothSubdiffClass {μ L₀ : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L₀) :
    HasRightArcProperty (srgHull (stronglyConvexSmoothSubdiffClass.{u} μ L₀)) := by
  refine hasRightArcProperty_of_finiteClassSRG_eq_closedBall
    (c := (μ + L₀) / 2) (R := (L₀ - μ) / 2) (isSRGFull_srgHull _) (by linarith) ?_
  rw [finiteClassSRG_srgHull, finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ hμL]

theorem hasRightArcProperty_srgHull_convexSubdiffClass :
    HasRightArcProperty (srgHull convexSubdiffClass.{u}) :=
  stronglyConvexSubdiffClass_zero ▸ hasRightArcProperty_srgHull_stronglyConvexSubdiffClass le_rfl

theorem hasRightArcProperty_srgHull_smoothConvexSubdiffClass {L₀ : ℝ} (hL₀ : 0 ≤ L₀) :
    HasRightArcProperty (srgHull (smoothConvexSubdiffClass.{u} L₀)) :=
  stronglyConvexSmoothSubdiffClass_zero_left L₀ ▸
    hasRightArcProperty_srgHull_stronglyConvexSmoothSubdiffClass le_rfl hL₀

/-- `srgHull (subdiffClass μ L)` satisfies `HasRightArcProperty` for `0 ≤ μ` and
`(μ : WithTop ℝ) ≤ L`. -/
theorem hasRightArcProperty_srgHull_subdiffClass {μ : ℝ} {L : WithTop ℝ}
    (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) ≤ L) :
    HasRightArcProperty (srgHull (subdiffClass.{u} μ L)) := by
  rcases eq_or_ne L ⊤ with rfl | hL_ne
  · rw [subdiffClass_top]; exact hasRightArcProperty_srgHull_stronglyConvexSubdiffClass hμ
  · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
    have hle : μ ≤ L₀ := WithTop.coe_le_coe.mp hμL
    rw [subdiffClass_coe (hμ.trans hle)]
    exact hasRightArcProperty_srgHull_stronglyConvexSmoothSubdiffClass hμ hle

/-! ### 5. Strict SRG Containment at Subdifferential Intersections -/

theorem finiteClassSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) :
    finiteClassSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊂
      finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        finiteClassSRG (smoothConvexSubdiffClass.{u} L) := by
  have hL : 0 < L := hμ.trans hμL
  rw [stronglyConvexSmoothSubdiffClass_eq_inter]
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_inter
    (fun _ hz ↦ classSRG_mono Set.inter_subset_left hz)
    (fun _ hz ↦ classSRG_mono Set.inter_subset_right hz), fun heq ↦ ?_⟩
  rw [← stronglyConvexSmoothSubdiffClass_eq_inter] at heq
  let z : ℂ := (μ : ℂ) + (Real.sqrt (μ * (L - μ)) : ℂ) * Complex.I
  have hz_re : z.re = μ := by simp [z]
  have hz_nsq : ‖z‖ ^ 2 = μ * L := by
    rw [← complex_normSq_id z, hz_re, show z.im = Real.sqrt (μ * (L - μ)) by simp [z],
      Real.sq_sqrt (mul_pos hμ (sub_pos.mpr hμL)).le]; ring
  have hz_rhs : z ∈ finiteClassSRG (stronglyConvexSubdiffClass.{u} μ) ∩
      finiteClassSRG (smoothConvexSubdiffClass.{u} L) := by
    rw [Set.mem_inter_iff, finiteClassSRG_stronglyConvexSubdiffClass hμ.le,
      mem_finiteClassSRG_smoothConvexSubdiffClass_iff hL.le, Set.mem_ofPred_eq, hz_re, hz_nsq]
    exact ⟨le_rfl, by rw [mul_comm]⟩
  rw [← heq, mem_finiteClassSRG_stronglyConvexSmoothSubdiffClass_iff hμ.le hμL.le, hz_re,
    hz_nsq] at hz_rhs; nlinarith

/-- Strict containment of extended-complex SRGs for $0 < \mu < L$. -/
theorem classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} μ L) ⊂
      classSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  have hss := finiteClassSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter.{u} hμ hμL
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ hss.ne ?_⟩
  · rw [stronglyConvexSmoothSubdiffClass_eq_inter]
    exact Set.subset_inter (classSRG_mono Set.inter_subset_left)
      (classSRG_mono Set.inter_subset_right)
  · ext w; simpa only [finiteClassSRG_def, OnePoint.mem_finitePart_iff, Set.mem_inter_iff] using
      Set.ext_iff.mp heq (w : OnePoint ℂ)

theorem classSRG_inter_subdiffClass_ssubset_inter_classSRG {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ < L) :
    classSRG (stronglyConvexSubdiffClass.{u} μ ∩ smoothConvexSubdiffClass.{u} L) ⊂
      classSRG (stronglyConvexSubdiffClass.{u} μ) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  rw [← stronglyConvexSmoothSubdiffClass_eq_inter]
  exact classSRG_stronglyConvexSmoothSubdiffClass_ssubset_inter hμ hμL

theorem classSRG_stronglyConvexSmoothSubdiffClass_zero_eq_inter (L : ℝ) :
    classSRG (stronglyConvexSmoothSubdiffClass.{u} 0 L) =
      classSRG (stronglyConvexSubdiffClass.{u} 0) ∩
        classSRG (smoothConvexSubdiffClass.{u} L) := by
  rw [stronglyConvexSmoothSubdiffClass_zero_left, stronglyConvexSubdiffClass_zero]
  exact (Set.inter_eq_right.mpr
    (classSRG_mono (smoothConvexSubdiffClass_subset_convexSubdiffClass L))).symm

/-! ### 6. Strict Class Hierarchy and Sharpness Witnesses -/

theorem stronglyConvexSubdiffClass_ssubset_convexSubdiffClass {μ : ℝ} (hμ : 0 < μ) :
    stronglyConvexSubdiffClass.{u} μ ⊂ convexSubdiffClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨stronglyConvexSubdiffClass_subset_convexSubdiffClass μ, fun heq ↦ ?_⟩
  have hsrg := congrArg finiteClassSRG heq
  rw [finiteClassSRG_stronglyConvexSubdiffClass hμ.le, finiteClassSRG_convexSubdiffClass] at hsrg
  have h0 : (0 : ℂ) ∈ {z : ℂ | μ ≤ z.re} := by rw [hsrg]; simp
  simp [hμ.not_ge] at h0

theorem smoothConvexSubdiffClass_ssubset_convexSubdiffClass {L : ℝ} (hL : 0 ≤ L) :
    smoothConvexSubdiffClass.{u} L ⊂ convexSubdiffClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨smoothConvexSubdiffClass_subset_convexSubdiffClass L, fun heq ↦ ?_⟩
  have hsrg := congrArg classSRG heq
  rw [classSRG_smoothConvexSubdiffClass hL, classSRG_convexSubdiffClass] at hsrg
  rcases (hsrg ▸ Or.inr rfl : (OnePoint.infty : OnePoint ℂ) ∈
    ((↑) '' Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2))) with ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem stronglyConvexSmoothSubdiffClass_ssubset_stronglyConvexSubdiffClass
    {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊂ stronglyConvexSubdiffClass.{u} μ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans Set.inter_subset_left,
      fun heq ↦ ?_⟩
  have hsrg := congrArg classSRG heq
  rw [classSRG_stronglyConvexSmoothSubdiffClass hμ hμL,
    classSRG_stronglyConvexSubdiffClass hμ] at hsrg
  rcases (hsrg ▸ Or.inr rfl : (OnePoint.infty : OnePoint ℂ) ∈
    ((↑) '' Metric.closedBall (((μ + L) / 2 : ℝ) : ℂ) ((L - μ) / 2))) with ⟨z, _, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem stronglyConvexSmoothSubdiffClass_ssubset_smoothConvexSubdiffClass
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    stronglyConvexSmoothSubdiffClass.{u} μ L ⊂ smoothConvexSubdiffClass.{u} L := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(stronglyConvexSmoothSubdiffClass_eq_inter μ L).subset.trans Set.inter_subset_right,
      fun heq ↦ ?_⟩
  have hsrg := congrArg finiteClassSRG heq
  rw [finiteClassSRG_stronglyConvexSmoothSubdiffClass hμ.le hμL,
    finiteClassSRG_smoothConvexSubdiffClass (hμ.le.trans hμL)] at hsrg
  have h0 : (0 : ℂ) ∈ Metric.closedBall ((L / 2 : ℝ) : ℂ) (L / 2) := by
    rw [Metric.mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  rw [← hsrg, Metric.mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)] at h0
  linarith

theorem convexSubdiffClass_ssubset_monotoneClass :
    convexSubdiffClass.{u} ⊂ monotoneClass.{u} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨convexSubdiffClass_subset_monotoneClass, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, _, hmon, hnot⟩ :=
    exists_linear_srg_subset_notMem_convexSubdiffClass.{u}
  exact hnot (heq ▸ hmon)

theorem stronglyConvexSubdiffClass_ssubset_stronglyMonotoneClass {μ : ℝ} (hμ : 0 ≤ μ) :
    stronglyConvexSubdiffClass.{u} μ ⊂ stronglyMonotoneClass.{u} μ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨stronglyConvexSubdiffClass_subset_stronglyMonotoneClass μ, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, hmem, hnot⟩ :=
    exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass.{u} hμ (lt_add_one μ)
  exact hnot (stronglyConvexSubdiffClass_subset_convexSubdiffClass μ (heq ▸ hmem.1))

theorem smoothConvexSubdiffClass_ssubset_cocoerciveClass {L : ℝ} (hL : 0 < L) :
    smoothConvexSubdiffClass.{u} L ⊂ cocoerciveClass.{u} L⁻¹ := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨smoothConvexSubdiffClass_subset_cocoerciveClass hL, fun heq ↦ ?_⟩
  obtain ⟨_, _, _, _, T, _, hmem, hnot⟩ :=
    exists_linear_srg_subset_notMem_stronglyConvexSmoothSubdiffClass.{u} le_rfl hL
  exact hnot (smoothConvexSubdiffClass_subset_convexSubdiffClass L (heq ▸ hmem.2))

section DiagonalQuadraticWitness

private noncomputable def diagQuadFun (μ L : ℝ) (p : E2.{u}) : EReal :=
  ((((μ / 2) * (p.ofLp (ULift.up 0)) ^ 2 + (L / 2) * (p.ofLp (ULift.up 1)) ^ 2) : ℝ) : EReal)

private lemma convexOn_sq_coord (i : ULift.{u} (Fin 2)) :
    ConvexOn ℝ Set.univ (fun p : E2.{u} ↦ (p.ofLp i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  have hd : a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2 - (a * x.ofLp i + b * y.ofLp i) ^ 2 =
      a * b * (x.ofLp i - y.ofLp i) ^ 2 := by
    linear_combination (a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2) * hab.symm
  nlinarith [sq_nonneg (x.ofLp i - y.ofLp i), mul_nonneg ha hb]

/-- Concrete two-dimensional diagonal quadratic witness
$f_{\mu, L}(x_1, x_2) = \frac{\mu}{2} x_1^2 + \frac{L}{2} x_2^2$ ($0 \le \mu < L$) in
`stronglyConvexSmoothSubdiffClass μ L` with sharp moduli $\mu$, $L$ and extreme SRG points. -/
theorem exists_mem_stronglyConvexSmoothSubdiffClass_sharp_moduli {μ L : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ A : HilbertOperator.{u},
      A ∈ stronglyConvexSmoothSubdiffClass.{u} μ L ∧
      (∀ μ' : ℝ, μ < μ' → A ∉ stronglyConvexSubdiffClass.{u} μ') ∧
      (∀ L' : ℝ, 0 ≤ L' → L' < L → A ∉ smoothConvexSubdiffClass.{u} L') ∧
      (μ : ℂ) ∈ finiteSRG A.op ∧ (L : ℂ) ∈ finiteSRG A.op ∧
      ((((μ + L) / 2 : ℝ) : ℂ) +
        (((L - μ) / 2 : ℝ) : ℂ) * Complex.I) ∈ finiteSRG A.op := by
  let f := diagQuadFun.{u} μ L; have hL : 0 ≤ L := hμ.trans hμL.le
  have hcont : Continuous (fun p : E2.{u} ↦
      (μ / 2) * (p.ofLp (ULift.up 0)) ^ 2 + (L / 2) * (p.ofLp (ULift.up 1)) ^ 2) :=
    (continuous_const.mul (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).pow 2)).add
      (continuous_const.mul (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).pow 2))
  have hf_gamma : InGamma0 f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, by
      convert (((convexOn_sq_coord.{u} (ULift.up 0)).smul (div_nonneg hμ zero_le_two)).add
        ((convexOn_sq_coord.{u} (ULift.up 1)).smul (div_nonneg hL zero_le_two))).convex_epigraph
        using 1
      ext ⟨p, r⟩; simp only [f, diagQuadFun, Set.mem_ofPred_eq, EReal.coe_le_coe_iff,
        Set.mem_univ, true_and, smul_eq_mul, Pi.add_apply]⟩
  have hnorm_coord : ∀ p : E2.{u}, ‖p‖ ^ 2 =
      (p.ofLp (ULift.up 0)) ^ 2 + (p.ofLp (ULift.up 1)) ^ 2 := fun p ↦ by
    have := norm_sq_vec2 (p.ofLp (ULift.up 0)) (p.ofLp (ULift.up 1))
    rwa [← vec2_eq_of_any p] at this
  have hf_sc : IsStronglyConvexWith μ f := by
    rw [VariationalAnalysis.isStronglyConvexWith_iff]
    convert ((convexOn_sq_coord.{u} (ULift.up 1)).smul
      (div_nonneg (sub_nonneg.mpr hμL.le) zero_le_two)).convex_epigraph using 1
    ext ⟨p, r⟩; simp only [f, diagQuadFun, Set.mem_ofPred_eq, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, hnorm_coord p, Set.mem_univ, true_and, smul_eq_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hf_sm : IsStronglySmoothWith L f := by
    refine ⟨fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
    convert (convexOn_sq_coord.{u} (ULift.up 0)).smul
      (div_nonneg (sub_nonneg.mpr hμL.le) zero_le_two) using 1
    ext p; simp only [f, diagQuadFun, EReal.toReal_coe, hnorm_coord p, smul_eq_mul]; ring
  let B := TauCeti.subdifferential (innerₗ E2.{u}) f
  let D : E2.{u} → E2.{u} := fun p ↦ vec2 (μ * p.ofLp (ULift.up 0)) (L * p.ofLp (ULift.up 1))
  have hD_mem : ∀ p : E2.{u}, D p ∈ B p := fun p ↦ by
    change D p ∈ TauCeti.subdifferential (innerₗ E2.{u}) (fun q : E2.{u} ↦
      (((μ / 2 * (q.ofLp (ULift.up 0)) ^ 2 + L / 2 * (q.ofLp (ULift.up 1)) ^ 2) : ℝ) : EReal)) p
    rw [TauCeti.mem_subdifferential_coe_iff]; intro q
    have hpq : q - p = vec2 (q.ofLp (ULift.up 0) - p.ofLp (ULift.up 0))
        (q.ofLp (ULift.up 1) - p.ofLp (ULift.up 1)) := by
      conv_lhs => rw [vec2_eq_of_any q, vec2_eq_of_any p]; rw [vec2_sub]
    rw [innerₗ_apply_apply, hpq, inner_vec2]
    nlinarith [mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg (q.ofLp (ULift.up 0) -
      p.ofLp (ULift.up 0))), mul_nonneg (div_nonneg hL zero_le_two)
      (sq_nonneg (q.ofLp (ULift.up 1) - p.ofLp (ULift.up 1)))]
  have h0_mem : (0 : E2.{u}) ∈ B 0 := by
    have h0 := hD_mem 0; rwa [show D 0 = 0 by simp [D, vec2_zero]] at h0
  have hpt : ∀ (c d x y : ℝ), vec2.{u} c d ≠ 0 →
      x = (μ * c ^ 2 + L * d ^ 2) / (c ^ 2 + d ^ 2) →
      x ^ 2 + y ^ 2 = ((μ * c) ^ 2 + (L * d) ^ 2) / (c ^ 2 + d ^ 2) → 0 ≤ y →
      (x : ℂ) + (y : ℂ) * Complex.I ∈ finiteSRG B := fun c d x y hne hx hxy hy ↦ by
    have hD : D (vec2 c d) = vec2 (μ * c) (L * d) := by
      apply (WithLp.ofLp_injective 2); funext ⟨j⟩; fin_cases j <;> simp [D, vec2]
    exact coe_mem_srg_iff.mpr ⟨vec2 c d, 0, vec2 (μ * c) (L * d), 0, true, hD ▸ hD_mem _,
      h0_mem, hne, (complex_eq_of_re_norm_sq
        (by rw [srgPoint_re _ _ hne, sub_zero, sub_zero, norm_sq_vec2, inner_vec2, hx]; ring)
        (by rw [norm_srgPoint, div_pow, sub_zero, sub_zero, norm_sq_vec2, norm_sq_vec2, hxy])
        (by rw [srgPoint_im_true]; exact mul_nonneg (by positivity) (sin_zeroedAngle_nonneg _ _))
        hy).symm⟩
  have hμ_srg : (μ : ℂ) ∈ finiteSRG B := by
    simpa using hpt 1 0 μ 0 vec2_one_zero_ne_zero (by ring) (by ring) le_rfl
  have hL_srg : (L : ℂ) ∈ finiteSRG B := by
    simpa using hpt 0 1 L 0 (vec2_ne_zero_of_sq_pos (by norm_num)) (by ring) (by ring) le_rfl
  have hapex_srg :
      ((((μ + L) / 2 : ℝ) : ℂ) + (((L - μ) / 2 : ℝ) : ℂ) * Complex.I) ∈ finiteSRG B :=
    hpt 1 1 ((μ + L) / 2) ((L - μ) / 2) (vec2_ne_zero_of_sq_pos (by norm_num)) (by ring)
      (by ring) (div_nonneg (sub_nonneg.mpr hμL.le) zero_le_two)
  refine ⟨HilbertOperator.of B, ⟨f, hf_gamma, hf_sc, hf_sm, rfl⟩,
    fun μ' hμ' hmem' ↦ ?_, fun L' hL'0 hL' hmem' ↦ ?_, hμ_srg, hL_srg, hapex_srg⟩
  · have hz : (μ : ℂ) ∈ finiteClassSRG (stronglyConvexSubdiffClass.{u} μ') :=
      srg_subset_classSRG hmem' hμ_srg
    rw [finiteClassSRG_stronglyConvexSubdiffClass (hμ.trans hμ'.le), Set.mem_ofPred_eq,
      Complex.ofReal_re] at hz; linarith
  · have hz : (L : ℂ) ∈ finiteClassSRG (smoothConvexSubdiffClass.{u} L') :=
      srg_subset_classSRG hmem' hL_srg
    rw [mem_finiteClassSRG_smoothConvexSubdiffClass_iff hL'0, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz; nlinarith [lt_of_le_of_lt hμ hμL]

end DiagonalQuadraticWitness

end MonotoneOperator

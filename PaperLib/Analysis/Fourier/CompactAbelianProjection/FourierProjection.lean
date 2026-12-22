/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CompactAbelianProjection.RudinAveraging
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.MeasureTheory.Group.Circle

import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Trigonometric Subspaces, Berman–Marcinkiewicz–Rudin, and Product Factorization

This module studies finite-dimensional trigonometric polynomial subspaces $C_\Lambda(G)$ of
$C(G, \mathbb{C})$ on compact commutative topological groups $G$, their Dirichlet kernels
$D_\Lambda(x) = \sum_{\gamma \in \Lambda} \gamma(x)$ and Fourier partial-sum projections
$S_\Lambda$, and establishes the Berman–Marcinkiewicz–Rudin formula identifying both the relative
projection constant $\lambda_{\mathbb{C}}(C_\Lambda(G), C(G, \mathbb{C}))$ and the absolute
Banach-space projection constant $\lambda_{\mathbb{C}}(C_\Lambda(G))$ with the $L^1(\mu_G)$-norm of
$D_\Lambda$, together with Parseval's universal $\sqrt{|\Lambda|}$ upper bound and exact
multiplicative factorization across finite product groups.

## Main declarations

- `PaperLib.PontryaginDual.linearIndependent_toContinuousMap`,
  `PaperLib.PontryaginDual.dense_span_toContinuousMap_of_compactSpace`: linear independence over
  $\mathbb{C}$ of continuous characters in $C(G, \mathbb{C})$ and Peter–Weyl uniform density of
  trigonometric polynomials on arbitrary compact commutative topological groups (without
  Hausdorffness).
- `PaperLib.PontryaginDual.trigPolySubmodule`, `PaperLib.PontryaginDual.trigPolyBasis`,
  `PaperLib.PontryaginDual.finrank_trigPolySubmodule`: the finite-dimensional subspace
  $C_\Lambda(G)$ spanned by $\Lambda \subseteq \widehat{G}$, its canonical character basis, and
  $\dim_{\mathbb{C}} C_\Lambda(G) = |\Lambda|$.
- `PaperLib.PontryaginDual.dirichletKernel`, `PaperLib.PontryaginDual.fourierPartialSumCLM`,
`PaperLib.PontryaginDual.fourierProjection`: the Dirichlet kernel $D_\Lambda \in C(G, \mathbb{C})$,
the Fourier partial-sum endomorphism $S_\Lambda : C(G, \mathbb{C}) \toL[\mathbb{C}] C(G,
\mathbb{C})$, and the continuous linear retraction onto `trigPolySubmodule Λ`.
- `PaperLib.PontryaginDual.fourierPartialSumCLM_apply_eq_integral_dirichletKernel`,
  `PaperLib.PontryaginDual.norm_fourierPartialSumCLM`,
  `PaperLib.PontryaginDual.norm_fourierProjection`: convolution identity
  $(S_\Lambda f)(x) = \int_G f(x y^{-1}) D_\Lambda(y)\,d\mu_G(y)$ and exact operator norm
  $\|S_\Lambda\| = \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$ via smooth sign regularization.
- `PaperLib.ContinuousMap.norm_coind₁_trivial_apply`,
  `PaperLib.ContinuousMap.continuous_coind₁_trivial_orbit`,
  `PaperLib.PontryaginDual.fourierProjection_equivariant`,
  `PaperLib.PontryaginDual.eq_fourierProjection_of_equivariant_retraction`,
  `PaperLib.PontryaginDual.relativeProjectionConstant_trigPolySubmodule`,
  `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule`: strong continuity and isometry of
  Mathlib's `(ContRepresentation.trivial 𝕜 G 𝕜).coind₁` on $C(G, \mathbb{K})$, uniqueness of
  $G$-equivariant retractions onto $C_\Lambda(G)$, and the Berman–Marcinkiewicz–Rudin
  projection-constant identity.
- `PaperLib.PontryaginDual.integral_norm_sq_sum_smul_toContinuousMap`,
  `PaperLib.PontryaginDual.integral_norm_sq_dirichletKernel`,
  `PaperLib.PontryaginDual.integral_norm_dirichletKernel_le_sqrt_card`,
  `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_le_sqrt_card`: Parseval identity on
  $C_\Lambda(G)$ and universal Cauchy–Schwarz upper bound $\le \sqrt{|\Lambda|}$.
- `PaperLib.PontryaginDual.piChar`, `PaperLib.PontryaginDual.piSpectrum`,
  `PaperLib.PontryaginDual.prodChar`, `PaperLib.PontryaginDual.prodSpectrum`,
  `PaperLib.PontryaginDual.zpowSpectrum`, `PaperLib.PontryaginDual.zpowSpectrum_one_of_nonempty`,
  `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum`,
  `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_prodSpectrum`,
  `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum_zpowSpectrum`:
  product-group projection factorization, cyclic character power spectra, and sharpness of power
  injectivity on `Circle`.
## References
- Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro, *Projection
constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib

/-! ### 1. Left-Regular Translation Representation on `C(G, 𝕜)` -/

namespace ContinuousMap

section LeftRegular

variable (𝕜 G : Type*) [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Left-regular translation continuous linear map `(τ(a) f)(x) = f(a⁻¹ * x)` on `C(G, 𝕜)`. -/
noncomputable def leftTranslateCLM (a : G) : C(G, 𝕜) →L[𝕜] C(G, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨fun x ↦ a⁻¹ * x, continuous_const.mul continuous_id⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (_root_.ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦
        f.norm_coe_le_norm (a⁻¹ * x)

/-- Defining formula for `PaperLib.ContinuousMap.leftTranslateCLM`. -/
theorem leftTranslateCLM_def (a : G) (f : C(G, 𝕜)) :
    leftTranslateCLM 𝕜 G a f = f.comp ⟨fun x ↦ a⁻¹ * x, continuous_const.mul continuous_id⟩ := by
  rw [leftTranslateCLM]; rfl

@[simp, grind =]
theorem leftTranslateCLM_apply (a : G) (f : C(G, 𝕜)) (x : G) :
    leftTranslateCLM 𝕜 G a f x = f (a⁻¹ * x) := by
  rw [leftTranslateCLM_def]; rfl

/-- Each left-translation operator `leftTranslateCLM 𝕜 G a` is norm-preserving on `C(G, 𝕜)`. -/
@[simp]
theorem norm_leftTranslateCLM_apply (a : G) (f : C(G, 𝕜)) :
    ‖leftTranslateCLM 𝕜 G a f‖ = ‖f‖ := by
  refine le_antisymm ((_root_.ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ by
    rw [leftTranslateCLM_apply]; exact f.norm_coe_le_norm (a⁻¹ * x)) ?_
  refine (_root_.ContinuousMap.norm_le _ (norm_nonneg (leftTranslateCLM 𝕜 G a f))).2 fun x ↦ ?_
  simpa [leftTranslateCLM_apply] using (leftTranslateCLM 𝕜 G a f).norm_coe_le_norm (a * x)

/-- Every `(ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a` acts isometrically on `C(G, 𝕜)`. -/
@[simp]
theorem norm_coind₁_trivial_apply (a : G) (f : C(G, 𝕜)) :
    ‖(ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a f‖ = ‖f‖ := by
  have h : (ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a f = leftTranslateCLM 𝕜 G a f := by
    ext x; simp [leftTranslateCLM_apply]
  rw [h, norm_leftTranslateCLM_apply]

omit [CompactSpace G] in
/-- Strong continuity of `(ContRepresentation.trivial 𝕜 G 𝕜).coind₁`: for every `f : C(G, 𝕜)`,
the orbit map `a ↦ (ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a f` is continuous from `G` into
`C(G, 𝕜)`. -/
theorem continuous_coind₁_trivial_orbit (f : C(G, 𝕜)) :
    Continuous fun a : G ↦ (ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a f := by
  let F : C(G × G, 𝕜) :=
    ⟨fun p ↦ f (p.1⁻¹ * p.2), f.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  have heq : (fun a : G ↦ (ContRepresentation.trivial 𝕜 G 𝕜).coind₁ a f) = F.curry := by
    ext a x; simp [F]
  rw [heq]; exact F.curry.continuous

end LeftRegular

end ContinuousMap

namespace PontryaginDual

open _root_.PontryaginDual hiding toContinuousMap pow_apply
  inv_apply one_apply

/-! ### 2. Character Independence, Trigonometric Subspaces, and Uniform Density -/

section Algebraic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private lemma star_coe_circle (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) :=
  (Circle.coe_inv_eq_conj z).symm

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Pointwise integer power of a continuous character in `PontryaginDual G`. -/
@[simp, grind =]
theorem zpow_apply (χ : PontryaginDual G) (k : ℤ) (g : G) : (χ ^ k) g = χ g ^ k := by
  cases k with
  | ofNat n => simp [PontryaginDual.pow_apply]
  | negSucc n => simp [PontryaginDual.inv_apply, PontryaginDual.pow_apply]

/-- Dedekind–Artin linear independence over `ℂ` of continuous characters in `C(G, ℂ)` (requiring
no compactness or separation axiom on `G`). -/
theorem linearIndependent_toContinuousMap :
    LinearIndependent ℂ (PontryaginDual.toContinuousMap (G := G)) := by
  let coeLM : C(G, ℂ) →ₗ[ℂ] G → ℂ :=
    { toFun := fun f ↦ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let toHom : PontryaginDual G → (G →* ℂ) := fun χ ↦
    { toFun := fun g ↦ (χ g : ℂ)
      map_one' := by rw [_root_.map_one, Circle.coe_one]
      map_mul' := fun x y ↦ by rw [_root_.map_mul, Circle.coe_mul] }
  have hInj : Function.Injective toHom := fun χ₁ χ₂ h ↦
    PontryaginDual.ext fun g ↦ Circle.ext (DFunLike.congr_fun h g)
  have hli : LinearIndependent ℂ (fun χ : PontryaginDual G ↦ (toHom χ : G → ℂ)) :=
    (linearIndependent_monoidHom G ℂ).comp toHom hInj
  have heq : (coeLM ∘ PontryaginDual.toContinuousMap (G := G)) = fun χ ↦ (toHom χ : G → ℂ) := by
    funext χ g; simp [coeLM, toHom]
  rw [← heq] at hli
  exact LinearIndependent.of_comp coeLM hli

/-- The finite-dimensional **trigonometric polynomial subspace** $C_\Lambda(G)$
of $C(G, \mathbb{C})$ spanned over `ℂ` by `Λ : Finset (PontryaginDual G)`. -/
def trigPolySubmodule (Λ : Finset (PontryaginDual G)) : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (PontryaginDual.toContinuousMap '' (Λ : Set (PontryaginDual G)))

/-- Defining formula for `PontryaginDual.trigPolySubmodule`. -/
theorem trigPolySubmodule_def (Λ : Finset (PontryaginDual G)) :
    trigPolySubmodule Λ =
      Submodule.span ℂ (PontryaginDual.toContinuousMap '' (Λ : Set (PontryaginDual G))) := by
  rw [trigPolySubmodule]

@[simp, grind =]
theorem trigPolySubmodule_empty :
    trigPolySubmodule (∅ : Finset (PontryaginDual G)) = ⊥ := by
  simp [trigPolySubmodule_def]

theorem trigPolySubmodule_singleton (γ : PontryaginDual G) :
    trigPolySubmodule ({γ} : Finset (PontryaginDual G)) =
      Submodule.span ℂ {PontryaginDual.toContinuousMap γ} := by
  simp [trigPolySubmodule_def]

theorem trigPolySubmodule_mono {Λ₁ Λ₂ : Finset (PontryaginDual G)} (h : Λ₁ ⊆ Λ₂) :
    trigPolySubmodule Λ₁ ≤ trigPolySubmodule Λ₂ := by
  rw [trigPolySubmodule_def, trigPolySubmodule_def]
  exact Submodule.span_mono (Set.image_mono h)

theorem toContinuousMap_mem_trigPolySubmodule {Λ : Finset (PontryaginDual G)}
    {γ : PontryaginDual G} (hγ : γ ∈ Λ) :
    PontryaginDual.toContinuousMap γ ∈ trigPolySubmodule Λ := by
  rw [trigPolySubmodule_def]
  exact Submodule.subset_span ⟨γ, hγ, rfl⟩

theorem sum_smul_toContinuousMap_mem_trigPolySubmodule (Λ : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) :
    (∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ) ∈ trigPolySubmodule Λ :=
  Submodule.sum_mem _ fun _ hγ ↦ Submodule.smul_mem _ _ (toContinuousMap_mem_trigPolySubmodule hγ)

/-- Explicit expansion characterization of membership in `trigPolySubmodule Λ`. -/
theorem mem_trigPolySubmodule_iff {Λ : Finset (PontryaginDual G)} {f : C(G, ℂ)} :
    f ∈ trigPolySubmodule Λ ↔
      ∃ c : PontryaginDual G → ℂ, f = ∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ := by
  classical
  constructor
  · intro hf
    rw [trigPolySubmodule_def] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨γ₀, hγ₀, rfl⟩
      have hγ₀' : γ₀ ∈ Λ := hγ₀
      refine ⟨fun γ ↦ if γ = γ₀ then 1 else 0, ?_⟩
      simp_rw [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq' Λ γ₀]
      simp only [hγ₀', ↓reduceIte]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨cu, rfl⟩; rcases hv with ⟨cv, rfl⟩
      exact ⟨cu + cv, by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    | smul a u _ hu =>
      rcases hu with ⟨cu, rfl⟩
      exact ⟨a • cu, by simp [Pi.smul_apply, mul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    exact sum_smul_toContinuousMap_mem_trigPolySubmodule Λ c

/-- Canonical character basis of `trigPolySubmodule Λ` indexed by `Λ`. -/
def trigPolyBasis (Λ : Finset (PontryaginDual G)) :
    Module.Basis Λ ℂ (trigPolySubmodule Λ) :=
  (Module.Basis.span
    (linearIndependent_toContinuousMap.comp (Subtype.val : Λ → PontryaginDual G)
      Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ <| by rw [trigPolySubmodule_def, Set.range_comp, Subtype.range_coe])

@[simp, grind =]
theorem coe_trigPolyBasis_apply (Λ : Finset (PontryaginDual G)) (γ : Λ) :
    ((trigPolyBasis Λ γ : trigPolySubmodule Λ) : C(G, ℂ)) =
        PontryaginDual.toContinuousMap γ.val := by
  rw [trigPolyBasis]; simp

/-- Every trigonometric polynomial subspace `trigPolySubmodule Λ` is finite-dimensional. -/
instance instFiniteDimensionalTrigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    FiniteDimensional ℂ (trigPolySubmodule Λ) :=
  Module.Finite.of_basis (trigPolyBasis Λ)

/-- The complex dimension of `trigPolySubmodule Λ` equals `#Λ`. -/
@[simp]
theorem finrank_trigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    Module.finrank ℂ (trigPolySubmodule Λ) = Λ.card := by
  rw [Module.finrank_eq_card_basis (trigPolyBasis Λ), Fintype.card_coe]

/-- `trigPolySubmodule Λ` is nontrivial if and only if `Λ` is nonempty. -/
theorem nontrivial_trigPolySubmodule_iff {Λ : Finset (PontryaginDual G)} :
    Nontrivial (trigPolySubmodule Λ) ↔ Λ.Nonempty := by
  constructor
  · intro _
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have : Subsingleton (trigPolySubmodule (∅ : Finset (PontryaginDual G))) := by
      rw [trigPolySubmodule_empty]; infer_instance
    exact false_of_nontrivial_of_subsingleton (trigPolySubmodule (∅ : Finset (PontryaginDual G)))
  · rintro ⟨γ, hγ⟩
    refine ⟨⟨0, ⟨PontryaginDual.toContinuousMap γ, toContinuousMap_mem_trigPolySubmodule hγ⟩,
      fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun u : trigPolySubmodule Λ ↦ (u : C(G, ℂ)) 1) h
    simp only [ZeroMemClass.coe_zero, zero_apply, toContinuousMap_apply,
      _root_.map_one, Circle.coe_one, zero_ne_one] at h1

/-- The **Dirichlet kernel** $D_\Lambda(x) = \sum_{\gamma \in \Lambda} \gamma(x)$ in
$C(G, \mathbb{C})$. -/
def dirichletKernel (Λ : Finset (PontryaginDual G)) : C(G, ℂ) :=
  ∑ γ ∈ Λ, PontryaginDual.toContinuousMap γ

/-- Defining formula for `PontryaginDual.dirichletKernel`. -/
theorem dirichletKernel_def (Λ : Finset (PontryaginDual G)) :
    dirichletKernel Λ = ∑ γ ∈ Λ, PontryaginDual.toContinuousMap γ := by
  rw [dirichletKernel]

@[simp, grind =]
theorem dirichletKernel_apply (Λ : Finset (PontryaginDual G)) (x : G) :
    dirichletKernel Λ x = ∑ γ ∈ Λ, (γ x : ℂ) := by
  rw [dirichletKernel_def, FunLike.coe_sum, Finset.sum_apply]
  simp only [toContinuousMap_apply]

@[simp]
theorem dirichletKernel_empty :
    dirichletKernel (∅ : Finset (PontryaginDual G)) = 0 := by
  rw [dirichletKernel_def, Finset.sum_empty]

@[simp]
theorem dirichletKernel_singleton (γ : PontryaginDual G) :
    dirichletKernel ({γ} : Finset (PontryaginDual G)) = PontryaginDual.toContinuousMap γ := by
  rw [dirichletKernel_def, Finset.sum_singleton]

theorem dirichletKernel_mem_trigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    dirichletKernel Λ ∈ trigPolySubmodule Λ := by
  simpa [dirichletKernel_def] using sum_smul_toContinuousMap_mem_trigPolySubmodule Λ fun _ ↦ 1

theorem dirichletKernel_one (Λ : Finset (PontryaginDual G)) :
    dirichletKernel Λ 1 = Λ.card := by
  rw [dirichletKernel_apply]
  simp only [_root_.map_one, Circle.coe_one, Finset.sum_const, nsmul_eq_mul, mul_one]

end Algebraic

section PeterWeylAbelian

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Uniform density of trigonometric polynomials on arbitrary compact commutative groups** (via
the Peter–Weyl exhaustion `TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual`, without requiring
`[T2Space G]`). -/
theorem dense_span_toContinuousMap_of_compactSpace :
    Dense ((Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))) :
      Submodule ℂ C(G, ℂ)) :
      Set C(G, ℂ)) := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hspan : characterSpan (irrepModelOfPontryaginDual (G := G)) =
      Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))) := by
    rw [characterSpan_def]
    congr 2; ext χ g
    exact (character_irrepModelOfPontryaginDual_apply χ g).trans (toContinuousMap_apply χ g).symm
  have htop :
      (Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G)))).topologicalClosure =
        ⊤ := by
    rw [← hspan, (isIrrepSkeleton_irrepModelOfPontryaginDual
      (G := G)).topologicalClosure_span_character_eq_classFunctionSubmodule,
      classFunctionSubmodule_eq_top_of_commGroup]
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop]; rfl

end PeterWeylAbelian

/-! ### 3. Fourier Partial-Sum Projections and Exact Convolution Norm -/

section CompactFourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Every finite-dimensional subspace `trigPolySubmodule Λ` is complete. -/
instance instCompleteSpaceTrigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    CompleteSpace (trigPolySubmodule Λ) :=
  FiniteDimensional.completeSpace ℂ (trigPolySubmodule Λ)

omit [IsTopologicalGroup G] in
/-- Every continuous character on a compact group has uniform norm `1` in `C(G, ℂ)`. -/
theorem norm_toContinuousMap_eq_one (γ : PontryaginDual G) :
    ‖PontryaginDual.toContinuousMap γ‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by
    rw [toContinuousMap_apply, Circle.norm_coe]) ?_
  have h1 := (PontryaginDual.toContinuousMap γ).norm_coe_le_norm 1
  rwa [toContinuousMap_apply, _root_.map_one, Circle.coe_one, norm_one] at h1

omit [CompactSpace G] in
/-- Left translation by `a : G` scales `toContinuousMap γ` by `star (γ a : ℂ)`. -/
theorem coind₁_trivial_toContinuousMap (a : G) (γ : PontryaginDual G) :
    (ContRepresentation.trivial ℂ G ℂ).coind₁ a (PontryaginDual.toContinuousMap γ) =
      star (γ a : ℂ) • PontryaginDual.toContinuousMap γ := by
  ext x
  rw [ContRepresentation.coind₁_apply_apply, ContRepresentation.trivial_apply, smul_apply,
    toContinuousMap_apply, toContinuousMap_apply, _root_.map_mul, _root_.map_inv, Circle.coe_mul,
    ← star_coe_circle, smul_eq_mul]

omit [CompactSpace G] in
/-- Every trigonometric polynomial subspace `trigPolySubmodule Λ` is invariant under the
left-regular translation representation `(ContRepresentation.trivial ℂ G ℂ).coind₁`. -/
theorem coind₁_trivial_mem_trigPolySubmodule (Λ : Finset (PontryaginDual G)) (a : G)
    {f : C(G, ℂ)} (hf : f ∈ trigPolySubmodule Λ) :
    (ContRepresentation.trivial ℂ G ℂ).coind₁ a f ∈ trigPolySubmodule Λ := by
  rw [mem_trigPolySubmodule_iff] at hf
  rcases hf with ⟨c, rfl⟩
  rw [map_sum]
  refine Submodule.sum_mem _ fun γ hγ ↦ ?_
  rw [map_smul, coind₁_trivial_toContinuousMap, smul_smul]
  exact Submodule.smul_mem _ _ (toContinuousMap_mem_trigPolySubmodule hγ)

section WithHaar

variable [MeasurableSpace G] [BorelSpace G]

/-- Continuous linear functional `f ↦ fourierCoeff f γ` on `C(G, ℂ)`. -/
noncomputable def pontryaginFourierCoeffCLM (γ : PontryaginDual G) : C(G, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ fourierCoeff f γ
      map_add' := fun f g ↦ fourierCoeff_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) γ
      map_smul' := fun c f ↦ fourierCoeff_smul c f γ }
    1
    fun f ↦ by
      rw [one_mul]
      exact norm_fourierCoeff_continuousMap_le f γ

/-- Defining formula for `PaperLib.PontryaginDual.pontryaginFourierCoeffCLM`. -/
theorem pontryaginFourierCoeffCLM_def (γ : PontryaginDual G) (f : C(G, ℂ)) :
    pontryaginFourierCoeffCLM γ f = fourierCoeff f γ := by
  rw [pontryaginFourierCoeffCLM]
  rfl

@[simp, grind =]
theorem pontryaginFourierCoeffCLM_apply (γ : PontryaginDual G) (f : C(G, ℂ)) :
    pontryaginFourierCoeffCLM γ f = fourierCoeff f γ :=
  pontryaginFourierCoeffCLM_def γ f

/-- Fourier coefficients extract exact coordinates of any linear combination of characters. -/
theorem fourierCoeff_sum_smul_toContinuousMap (Λ : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) (χ : PontryaginDual G) [Decidable (χ ∈ Λ)] :
    fourierCoeff ((∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) : G → ℂ) χ =
      if χ ∈ Λ then c χ else 0 := by
  let _ := Classical.decEq (PontryaginDual G)
  have hcalc : pontryaginFourierCoeffCLM χ (∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ) =
      if χ ∈ Λ then c χ else 0 := by
    rw [map_sum]
    simp_rw [map_smul, pontryaginFourierCoeffCLM_apply, fourierCoeff_toContinuousMap, smul_eq_mul]
    by_cases hχ : χ ∈ Λ
    · simp only [hχ, ↓reduceIte]
      rw [Finset.sum_eq_single χ]
      · simp only [↓reduceIte, mul_one]
      · intro γ _ hγ; simp only [Ne.symm hγ, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hχ hnot
    · simp only [hχ, ↓reduceIte]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hne : χ ≠ γ := fun heq ↦ hχ (heq ▸ hγ)
      simp only [hne, ↓reduceIte, mul_zero]
  rwa [pontryaginFourierCoeffCLM_apply] at hcalc

/-- Any `f ∈ trigPolySubmodule Λ` has vanishing Fourier coefficients outside `Λ`. -/
theorem fourierCoeff_eq_zero_of_mem_trigPolySubmodule_of_notMem
    {Λ : Finset (PontryaginDual G)} {f : C(G, ℂ)} (hf : f ∈ trigPolySubmodule Λ)
    {χ : PontryaginDual G} (hχ : χ ∉ Λ) :
    fourierCoeff f χ = 0 := by
  classical
  rw [mem_trigPolySubmodule_iff] at hf; rcases hf with ⟨c, rfl⟩
  rw [fourierCoeff_sum_smul_toContinuousMap]; simp only [hχ, ↓reduceIte]

/-- Exact finite Fourier expansion of any `f ∈ trigPolySubmodule Λ` over `Λ`. -/
theorem eq_sum_fourierCoeff_of_mem_trigPolySubmodule {Λ : Finset (PontryaginDual G)}
    {f : C(G, ℂ)} (hf : f ∈ trigPolySubmodule Λ) :
    f = ∑ γ ∈ Λ, fourierCoeff f γ • PontryaginDual.toContinuousMap γ := by
  classical
  rw [mem_trigPolySubmodule_iff] at hf; rcases hf with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [fourierCoeff_sum_smul_toContinuousMap]; simp only [hγ, ↓reduceIte]

/-- The **Fourier partial-sum operator** $S_\Lambda$ on $C(G, \mathbb{C})$, sending
$f \mapsto \sum_{\gamma \in \Lambda} \widehat{f}(\gamma)\,\gamma$. -/
def fourierPartialSumCLM (Λ : Finset (PontryaginDual G)) :
    C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  ∑ γ ∈ Λ, (pontryaginFourierCoeffCLM γ).smulRight (PontryaginDual.toContinuousMap γ)

/-- Defining formula for `PaperLib.PontryaginDual.fourierPartialSumCLM`. -/
theorem fourierPartialSumCLM_def (Λ : Finset (PontryaginDual G)) :
    fourierPartialSumCLM Λ =
      ∑ γ ∈ Λ, (pontryaginFourierCoeffCLM γ).smulRight (PontryaginDual.toContinuousMap γ) := by
  rw [fourierPartialSumCLM]

@[simp, grind =]
theorem fourierPartialSumCLM_apply (Λ : Finset (PontryaginDual G)) (f : C(G, ℂ)) :
    fourierPartialSumCLM Λ f = ∑ γ ∈ Λ, fourierCoeff f γ • PontryaginDual.toContinuousMap γ := by
  rw [fourierPartialSumCLM_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, pontryaginFourierCoeffCLM_apply]

@[simp]
theorem fourierPartialSumCLM_empty :
    fourierPartialSumCLM (∅ : Finset (PontryaginDual G)) = 0 := by
  rw [fourierPartialSumCLM_def, Finset.sum_empty]

theorem fourierPartialSumCLM_mem_trigPolySubmodule (Λ : Finset (PontryaginDual G))
    (f : C(G, ℂ)) :
    fourierPartialSumCLM Λ f ∈ trigPolySubmodule Λ := by
  rw [fourierPartialSumCLM_apply]
  exact sum_smul_toContinuousMap_mem_trigPolySubmodule Λ (fourierCoeff f)

/-- `fourierPartialSumCLM Λ` acts as the identity on `trigPolySubmodule Λ`. -/
theorem fourierPartialSumCLM_eq_self_of_mem {Λ : Finset (PontryaginDual G)} {f : C(G, ℂ)}
    (hf : f ∈ trigPolySubmodule Λ) :
    fourierPartialSumCLM Λ f = f := by
  rw [fourierPartialSumCLM_apply]
  exact (eq_sum_fourierCoeff_of_mem_trigPolySubmodule hf).symm

/-- Action of `fourierPartialSumCLM Λ` on a character `toContinuousMap γ` (`γ ∈ Λ` vs `γ ∉ Λ`). -/
theorem fourierPartialSumCLM_toContinuousMap (Λ : Finset (PontryaginDual G))
    (γ : PontryaginDual G) [Decidable (γ ∈ Λ)] :
    fourierPartialSumCLM Λ (PontryaginDual.toContinuousMap γ) =
      if γ ∈ Λ then PontryaginDual.toContinuousMap γ else 0 := by
  let _ := Classical.decEq (PontryaginDual G)
  rw [fourierPartialSumCLM_apply]
  by_cases hγ : γ ∈ Λ
  · simp only [hγ, ↓reduceIte]
    rw [Finset.sum_eq_single γ]
    · rw [fourierCoeff_toContinuousMap]; simp only [↓reduceIte, one_smul]
    · intro χ _ hχ; rw [fourierCoeff_toContinuousMap]; simp only [hχ, ↓reduceIte, zero_smul]
    · intro hnot; exact absurd hγ hnot
  · simp only [hγ, ↓reduceIte]
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    have hne : χ ≠ γ := fun heq ↦ hγ (heq ▸ hχ)
    rw [fourierCoeff_toContinuousMap]; simp only [hne, ↓reduceIte, zero_smul]

/-- `fourierPartialSumCLM Λ` is idempotent on `C(G, ℂ)`. -/
theorem fourierPartialSumCLM_idem (Λ : Finset (PontryaginDual G)) (f : C(G, ℂ)) :
    fourierPartialSumCLM Λ (fourierPartialSumCLM Λ f) = fourierPartialSumCLM Λ f :=
  fourierPartialSumCLM_eq_self_of_mem (fourierPartialSumCLM_mem_trigPolySubmodule Λ f)

/-- The **Fourier projection** $S_\Lambda : C(G, \mathbb{C}) \toL[\mathbb{C}] C_\Lambda(G)$
viewed as a continuous linear retraction onto `trigPolySubmodule Λ`. -/
def fourierProjection (Λ : Finset (PontryaginDual G)) :
    C(G, ℂ) →L[ℂ] trigPolySubmodule Λ :=
  (fourierPartialSumCLM Λ).codRestrict (trigPolySubmodule Λ)
    (fourierPartialSumCLM_mem_trigPolySubmodule Λ)

/-- Defining formula for `PaperLib.PontryaginDual.fourierProjection`. -/
theorem fourierProjection_def (Λ : Finset (PontryaginDual G)) :
    fourierProjection Λ =
      (fourierPartialSumCLM Λ).codRestrict (trigPolySubmodule Λ)
        (fourierPartialSumCLM_mem_trigPolySubmodule Λ) := by
  rw [fourierProjection]

@[simp, grind =]
theorem coe_fourierProjection_apply (Λ : Finset (PontryaginDual G)) (f : C(G, ℂ)) :
    ((fourierProjection Λ f : trigPolySubmodule Λ) : C(G, ℂ)) = fourierPartialSumCLM Λ f := by
  rw [fourierProjection_def, ContinuousLinearMap.coe_codRestrict_apply]

/-- `fourierProjection Λ` is a continuous linear retraction onto `trigPolySubmodule Λ`. -/
@[simp]
theorem fourierProjection_retraction (Λ : Finset (PontryaginDual G))
    (p : trigPolySubmodule Λ) :
    fourierProjection Λ (p : C(G, ℂ)) = p :=
  Subtype.ext <| (coe_fourierProjection_apply Λ p).trans
      (fourierPartialSumCLM_eq_self_of_mem p.property)

/-- Coercing the codomain of `fourierProjection Λ` into `C(G, ℂ)` preserves its operator norm. -/
theorem norm_fourierProjection_eq_norm_fourierPartialSumCLM (Λ : Finset (PontryaginDual G)) :
    ‖fourierProjection Λ‖ = ‖fourierPartialSumCLM Λ‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [← Submodule.norm_coe, coe_fourierProjection_apply]
      exact (fourierPartialSumCLM Λ).le_opNorm f)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [← coe_fourierProjection_apply Λ f, Submodule.norm_coe]
      exact (fourierProjection Λ).le_opNorm f)

/-- **Convolution formula for Fourier partial sums**:
$(S_\Lambda f)(x) = \int_G f(x y^{-1})\,D_\Lambda(y)\,d\mu_G(y)$. -/
theorem fourierPartialSumCLM_apply_eq_integral_dirichletKernel
    (Λ : Finset (PontryaginDual G)) (f : C(G, ℂ)) (x : G) :
    fourierPartialSumCLM Λ f x =
      ∫ y : G, f (x * y⁻¹) * dirichletKernel Λ y ∂TauCeti.haarProb G := by
  rw [fourierPartialSumCLM_apply]
  have heval : (∑ γ ∈ Λ, fourierCoeff f γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) x =
      ∑ γ ∈ Λ, fourierCoeff f γ * (γ x : ℂ) := by
    rw [FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_apply, toContinuousMap_apply, smul_eq_mul]
  rw [heval]
  have hterm : ∀ γ ∈ Λ, fourierCoeff f γ * (γ x : ℂ) =
      ∫ y : G, f (x * y⁻¹) * (γ y : ℂ) ∂TauCeti.haarProb G := fun γ _ ↦ by
    rw [fourierCoeff_def, ← MeasureTheory.integral_mul_const]
    have hshift := integral_mul_left_eq_self
      (μ := TauCeti.haarProb G) (fun z : G ↦ (star (γ z : ℂ) * f z) * (γ x : ℂ)) x
    have hinv := integral_inv_eq_self
      (μ := TauCeti.haarProb G) (fun y : G ↦ (star (γ (x * y) : ℂ) * f (x * y)) * (γ x : ℂ))
    rw [← hshift, ← hinv]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have hchar : star (γ (x * y⁻¹) : ℂ) * (γ x : ℂ) = (γ y : ℂ) := by
      have hx : star (γ x : ℂ) * (γ x : ℂ) = 1 := by
        rw [star_coe_circle, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      calc star (γ (x * y⁻¹) : ℂ) * (γ x : ℂ)
          = star ((γ x : ℂ) * (γ y⁻¹ : ℂ)) * (γ x : ℂ) := by rw [_root_.map_mul, Circle.coe_mul]
        _ = star (γ y⁻¹ : ℂ) * (star (γ x : ℂ) * (γ x : ℂ)) := by rw [star_mul, mul_assoc]
        _ = (γ y : ℂ) := by rw [hx, mul_one, _root_.map_inv, star_coe_circle, inv_inv]
    calc (star (γ (x * y⁻¹) : ℂ) * f (x * y⁻¹)) * (γ x : ℂ)
        = f (x * y⁻¹) * (star (γ (x * y⁻¹) : ℂ) * (γ x : ℂ)) := by ring
      _ = f (x * y⁻¹) * (γ y : ℂ) := by rw [hchar]
  have hint : ∀ γ ∈ Λ, Integrable (fun y : G ↦ f (x * y⁻¹) * (γ y : ℂ)) (TauCeti.haarProb G) :=
    fun γ _ ↦ Continuous.integrable_of_hasCompactSupport
      ((f.continuous.comp (continuous_const.mul continuous_inv)).mul
        (continuous_subtypeVal.comp (map_continuous γ))) (HasCompactSupport.of_compactSpace _)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum Λ hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [dirichletKernel_apply, Finset.mul_sum]

/-- **Exact operator norm of `fourierPartialSumCLM Λ`**:
$\|S_\Lambda\|_{C(G) \to C(G)} = \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem norm_fourierPartialSumCLM (Λ : Finset (PontryaginDual G)) :
    ‖fourierPartialSumCLM Λ‖ = ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G := by
  set I := ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G
  have hD_int : Integrable (fun y : G ↦ ‖dirichletKernel Λ y‖) (TauCeti.haarProb G) :=
    (dirichletKernel Λ).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hI_nonneg fun f ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg hI_nonneg (norm_nonneg f))).2 fun x ↦ ?_
    rw [fourierPartialSumCLM_apply_eq_integral_dirichletKernel]
    calc ‖∫ y : G, f (x * y⁻¹) * dirichletKernel Λ y ∂TauCeti.haarProb G‖
        ≤ ∫ y : G, ‖f (x * y⁻¹) * dirichletKernel Λ y‖ ∂TauCeti.haarProb G :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : G, ‖f‖ * ‖dirichletKernel Λ y‖ ∂TauCeti.haarProb G := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hD_int.const_mul ‖f‖) (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm (x * y⁻¹)) (norm_nonneg _)
      _ = I * ‖f‖ := by rw [integral_const_mul, mul_comm]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hden_cont : Continuous fun y : G ↦ ((‖dirichletKernel Λ y⁻¹‖ + ε : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (((dirichletKernel Λ).continuous.comp continuous_inv).norm.add continuous_const)
    have hden_ne : ∀ y : G, ((‖dirichletKernel Λ y⁻¹‖ + ε : ℝ) : ℂ) ≠ 0 := fun y ↦ by
      exact_mod_cast (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
    let gε : C(G, ℂ) :=
      ⟨fun y ↦ star (dirichletKernel Λ y⁻¹) / ((‖dirichletKernel Λ y⁻¹‖ + ε : ℝ) : ℂ),
        (continuous_star.comp ((dirichletKernel Λ).continuous.comp continuous_inv)).div
          hden_cont hden_ne⟩
    have hgε_norm : ‖gε‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).2 fun y ↦ ?_
      change ‖star (dirichletKernel Λ y⁻¹) / ((‖dirichletKernel Λ y⁻¹‖ + ε : ℝ) : ℂ)‖ ≤ 1
      have hpos : 0 < ‖dirichletKernel Λ y⁻¹‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos]
      linarith
    have heval1 : fourierPartialSumCLM Λ gε 1 =
        ((∫ y : G, ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε)
          ∂TauCeti.haarProb G : ℝ) : ℂ) := by
      rw [fourierPartialSumCLM_apply_eq_integral_dirichletKernel,
        ← integral_complex_ofReal (f := fun y : G ↦
          ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      change (star (dirichletKernel Λ (1 * y⁻¹)⁻¹) /
          ((‖dirichletKernel Λ (1 * y⁻¹)⁻¹‖ + ε : ℝ) : ℂ)) * dirichletKernel Λ y = _
      rw [one_mul, inv_inv, div_mul_eq_mul_div, star_mul_self_eq_norm_sq]; push_cast; rfl
    have hfrac_int : Integrable
        (fun y : G ↦ ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε))
        (TauCeti.haarProb G) := by
      have hcont : Continuous fun y : G ↦
          ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε) :=
        ((dirichletKernel Λ).continuous.norm.pow 2).div
          ((dirichletKernel Λ).continuous.norm.add continuous_const)
          fun y ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ y : G, ‖dirichletKernel Λ y‖ - ε ≤
        ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε) := fun y ↦ by
      set t := ‖dirichletKernel Λ y‖
      have ht : 0 ≤ t := norm_nonneg _
      have hpos : 0 < t + ε := add_pos_of_nonneg_of_pos ht hε
      rw [le_div_iff₀ hpos]
      nlinarith
    have hint_le : I - ε ≤
        ∫ y : G, ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε)
          ∂TauCeti.haarProb G := by
      have hsub : ∫ y : G, (‖dirichletKernel Λ y‖ - ε) ∂TauCeti.haarProb G = I - ε := by
        rw [integral_sub hD_int (integrable_const ε), integral_const]
        simp [I]
      rw [← hsub]
      exact integral_mono (hD_int.sub (integrable_const ε)) hfrac_int hpt
    have hfrac_nonneg : 0 ≤
        ∫ y : G, ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε)
          ∂TauCeti.haarProb G :=
      integral_nonneg fun y ↦ div_nonneg (sq_nonneg _)
        (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).le
    have hbound : ∫ y : G, ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε)
        ∂TauCeti.haarProb G ≤ ‖fourierPartialSumCLM Λ‖ := by
      calc ∫ y : G, ‖dirichletKernel Λ y‖ ^ 2 / (‖dirichletKernel Λ y‖ + ε) ∂TauCeti.haarProb G
          = ‖fourierPartialSumCLM Λ gε 1‖ := by
              rw [heval1, Complex.norm_real, Real.norm_of_nonneg hfrac_nonneg]
        _ ≤ ‖fourierPartialSumCLM Λ gε‖ := (fourierPartialSumCLM Λ gε).norm_coe_le_norm 1
        _ ≤ ‖fourierPartialSumCLM Λ‖ * ‖gε‖ := (fourierPartialSumCLM Λ).le_opNorm gε
        _ ≤ ‖fourierPartialSumCLM Λ‖ * 1 :=
              mul_le_mul_of_nonneg_left hgε_norm (norm_nonneg _)
        _ = ‖fourierPartialSumCLM Λ‖ := mul_one _
    linarith

/-- **Exact operator norm of `fourierProjection Λ`**:
$\|\mathrm{fourierProjection}\;\Lambda\| = \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem norm_fourierProjection (Λ : Finset (PontryaginDual G)) :
    ‖fourierProjection Λ‖ = ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G :=
  (norm_fourierProjection_eq_norm_fourierPartialSumCLM Λ).trans (norm_fourierPartialSumCLM Λ)

/-- Left translation by `a : G` multiplies the `γ`-th Fourier coefficient by `star (γ a : ℂ)`. -/
theorem fourierCoeff_coind₁_trivial (a : G) (f : C(G, ℂ)) (γ : PontryaginDual G) :
    fourierCoeff ((ContRepresentation.trivial ℂ G ℂ).coind₁ a f) γ =
      star (γ a : ℂ) * fourierCoeff f γ := by
  rw [fourierCoeff_def, fourierCoeff_def, ← MeasureTheory.integral_const_mul]
  have hshift := integral_mul_left_eq_self
    (μ := TauCeti.haarProb G) (fun y : G ↦ star (γ a : ℂ) * (star (γ y : ℂ) * f y)) a⁻¹
  rw [← hshift]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change star (γ x : ℂ) * f (a⁻¹ * x) =
    star (γ a : ℂ) * (star (γ (a⁻¹ * x) : ℂ) * f (a⁻¹ * x))
  have hchar : star (γ a : ℂ) * star (γ (a⁻¹ * x) : ℂ) = star (γ x : ℂ) := by
    have hgrp : a⁻¹ * x * a = x := by simp [mul_comm]
    rw [← star_mul, ← Circle.coe_mul, ← _root_.map_mul, hgrp]
  rw [← mul_assoc, hchar]

/-- `fourierPartialSumCLM Λ` commutes with the left-regular translation representation. -/
theorem fourierPartialSumCLM_equivariant (Λ : Finset (PontryaginDual G)) (a : G) (f : C(G, ℂ)) :
    fourierPartialSumCLM Λ ((ContRepresentation.trivial ℂ G ℂ).coind₁ a f) =
      (ContRepresentation.trivial ℂ G ℂ).coind₁ a (fourierPartialSumCLM Λ f) := by
  rw [fourierPartialSumCLM_apply, fourierPartialSumCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [fourierCoeff_coind₁_trivial, map_smul, coind₁_trivial_toContinuousMap, smul_smul, mul_comm]

/-- `fourierProjection Λ` commutes with the left-regular translation representation restricted to
`trigPolySubmodule Λ`. -/
theorem fourierProjection_equivariant (Λ : Finset (PontryaginDual G)) (a : G) (f : C(G, ℂ)) :
    ((fourierProjection Λ ((ContRepresentation.trivial ℂ G ℂ).coind₁ a f) :
        trigPolySubmodule Λ) : C(G, ℂ)) =
      (ContRepresentation.trivial ℂ G ℂ).coind₁ a (fourierProjection Λ f : C(G, ℂ)) := by
  rw [coe_fourierProjection_apply, coe_fourierProjection_apply, fourierPartialSumCLM_equivariant]

end WithHaar

end CompactFourier

/-! ### 4. The Berman–Marcinkiewicz–Rudin Projection-Constant Theorem -/

section BMR

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Uniqueness of $G$-equivariant continuous linear retractions onto $C_\Lambda(G)$**: any
continuous linear retraction `P : C(G, ℂ) →L[ℂ] trigPolySubmodule Λ` commuting with
`(ContRepresentation.trivial ℂ G ℂ).coind₁` equals `fourierProjection Λ`. -/
theorem eq_fourierProjection_of_equivariant_retraction {Λ : Finset (PontryaginDual G)}
    (P : C(G, ℂ) →L[ℂ] trigPolySubmodule Λ) (hP_ret : ∀ p : trigPolySubmodule Λ, P p = p)
    (hP_eq : ∀ (a : G) (f : C(G, ℂ)),
      (P ((ContRepresentation.trivial ℂ G ℂ).coind₁ a f) : C(G, ℂ)) =
        (ContRepresentation.trivial ℂ G ℂ).coind₁ a (P f)) :
    P = fourierProjection Λ := by
  classical
  have hchar : ∀ γ : PontryaginDual G, P (PontryaginDual.toContinuousMap γ) =
      fourierProjection Λ (PontryaginDual.toContinuousMap γ) := fun γ ↦ by
    by_cases hγ : γ ∈ Λ
    · have hmem : PontryaginDual.toContinuousMap γ ∈ trigPolySubmodule Λ :=
        toContinuousMap_mem_trigPolySubmodule hγ
      exact (hP_ret ⟨PontryaginDual.toContinuousMap γ, hmem⟩).trans
        (fourierProjection_retraction Λ ⟨PontryaginDual.toContinuousMap γ, hmem⟩).symm
    · apply Subtype.ext
      rw [coe_fourierProjection_apply, fourierPartialSumCLM_toContinuousMap]
      simp only [hγ, ↓reduceIte]
      have hprop : (P (PontryaginDual.toContinuousMap γ) : C(G, ℂ)) =
          (P (PontryaginDual.toContinuousMap γ) : C(G, ℂ)) 1 •
            PontryaginDual.toContinuousMap γ := by
        ext x
        have hx := congrArg (fun u : C(G, ℂ) ↦ u 1) (hP_eq x⁻¹ (PontryaginDual.toContinuousMap γ))
        rw [coind₁_trivial_toContinuousMap, map_smul] at hx
        change (star (γ x⁻¹ : ℂ) • (P (PontryaginDual.toContinuousMap γ) : C(G, ℂ))) 1 =
            ((ContRepresentation.trivial ℂ G ℂ).coind₁ x⁻¹
              (P (PontryaginDual.toContinuousMap γ))) 1 at hx
        rw [smul_apply, ContRepresentation.coind₁_apply_apply, ContRepresentation.trivial_apply,
          inv_inv, mul_one, _root_.map_inv, star_coe_circle, inv_inv, smul_eq_mul, mul_comm] at hx
        rw [smul_apply, toContinuousMap_apply, smul_eq_mul]; exact hx.symm
      have hc0 : (P (PontryaginDual.toContinuousMap γ) : C(G, ℂ)) 1 = 0 := by
        have h0 := fourierCoeff_eq_zero_of_mem_trigPolySubmodule_of_notMem
          (P (PontryaginDual.toContinuousMap γ)).property hγ
        rw [hprop] at h0
        change fourierCoeff
          (((P (PontryaginDual.toContinuousMap γ) : C(G, ℂ)) 1) •
            (PontryaginDual.toContinuousMap γ : G → ℂ)) γ = 0 at h0
        rw [fourierCoeff_smul, fourierCoeff_toContinuousMap] at h0; simpa using h0
      rw [hprop, hc0, zero_smul]
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := G))),
      P f = fourierProjection Λ f := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨γ, rfl⟩; exact hchar γ
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [hu]
  have heq_set : (Set.univ : Set C(G, ℂ)) ⊆ {f : C(G, ℂ) | P f = fourierProjection Λ f} := by
    rw [← dense_span_toContinuousMap_of_compactSpace.closure_eq]
    exact IsClosed.closure_subset_iff (isClosed_eq P.continuous (fourierProjection Λ).continuous)
      |>.2 fun f hf ↦ hspan f hf
  ext f : 1; exact heq_set (Set.mem_univ f)

/-- **Berman–Marcinkiewicz–Rudin relative projection-constant formula**: for every finite spectrum
$\Lambda \subseteq \widehat{G}$ (including $\Lambda = \emptyset$),
$\lambda_{\mathbb{C}}(C_\Lambda(G), C(G, \mathbb{C})) = \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem relativeProjectionConstant_trigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    (trigPolySubmodule Λ).relativeProjectionConstant =
      ENNReal.ofReal (∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G) := by
  have havg := Submodule.relativeProjectionConstant_eq_of_unique_equivariant
    ((ContRepresentation.trivial ℂ G ℂ).coind₁) (ContinuousMap.continuous_coind₁_trivial_orbit ℂ G)
    (ContinuousMap.norm_coind₁_trivial_apply ℂ G) (trigPolySubmodule Λ)
    (fun a _ hf ↦ coind₁_trivial_mem_trigPolySubmodule Λ a hf)
    (fourierProjection Λ) (fourierProjection_retraction Λ)
    (fun Q hQ_ret hQ_eq ↦ eq_fourierProjection_of_equivariant_retraction Q hQ_ret hQ_eq)
  rw [havg, ← ofReal_norm, norm_fourierProjection]

/-- **Berman–Marcinkiewicz–Rudin absolute projection-constant formula**: for every finite spectrum
$\Lambda \subseteq \widehat{G}$ (including $\Lambda = \emptyset$),
$\lambda_{\mathbb{C}}(C_\Lambda(G)) = \int_G \|D_\Lambda(x)\|\,d\mu_G(x)$. -/
theorem projectionConstant_trigPolySubmodule (Λ : Finset (PontryaginDual G)) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) =
      ENNReal.ofReal (∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G) := by
  rw [ContinuousMap.projectionConstant_submodule_eq_relativeProjectionConstant,
    relativeProjectionConstant_trigPolySubmodule]

/-- Equality of `NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ)` with the extended operator
norm `‖fourierProjection Λ‖ₑ`. -/
theorem projectionConstant_trigPolySubmodule_eq_norm_fourierProjection
    (Λ : Finset (PontryaginDual G)) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) = ‖fourierProjection Λ‖ₑ := by
  rw [projectionConstant_trigPolySubmodule, ← norm_fourierProjection, ofReal_norm]

end BMR

/-! ### 5. Parseval's Identity on $C_\Lambda(G)$ and Universal $\sqrt{|\Lambda|}$ Bound -/

section Parseval

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Parseval's identity for finite trigonometric polynomials**:
$\int_G \|\sum_{\gamma \in \Lambda} c_\gamma \gamma(x)\|^2\,d\mu_G(x) =
\sum_{\gamma \in \Lambda} \|c_\gamma\|^2$. -/
theorem integral_norm_sq_sum_smul_toContinuousMap (Λ : Finset (PontryaginDual G))
    (c : PontryaginDual G → ℂ) :
    ∫ x : G, ‖(∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) x‖ ^ 2
        ∂TauCeti.haarProb G =
      ∑ γ ∈ Λ, ‖c γ‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (f := fun x : G ↦
    ‖(∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) x‖ ^ 2)]
  have hexp : ∀ x : G,
      ((‖(∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) x‖ ^ 2 : ℝ) : ℂ) =
        ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, star (c γ₁) * c γ₂ * (star (γ₁ x : ℂ) * (γ₂ x : ℂ)) := fun x ↦ by
    set S := (∑ γ ∈ Λ, c γ • PontryaginDual.toContinuousMap γ : C(G, ℂ)) x
    have hS : S = ∑ γ ∈ Λ, c γ * (γ x : ℂ) := by
      simp only [S, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        toContinuousMap_apply, smul_eq_mul]
    rw [← star_mul_self_eq_norm_sq S, hS, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [star_mul]; ring
  simp_rw [hexp]
  have hint : ∀ γ₁ γ₂ : PontryaginDual G, Integrable
      (fun x : G ↦ star (c γ₁) * c γ₂ * (star (γ₁ x : ℂ) * (γ₂ x : ℂ))) (TauCeti.haarProb G) :=
    fun γ₁ γ₂ ↦ Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul ((continuous_star.comp (continuous_subtypeVal.comp
        (map_continuous γ₁))).mul (continuous_subtypeVal.comp (map_continuous γ₂))))
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Λ fun γ₁ _ ↦ integrable_finsetSum Λ fun γ₂ _ ↦ hint γ₁ γ₂]
  have hrow : ∀ γ₁ ∈ Λ,
      ∫ x : G, (∑ γ₂ ∈ Λ, star (c γ₁) * c γ₂ * (star (γ₁ x : ℂ) * (γ₂ x : ℂ)))
        ∂TauCeti.haarProb G = ((‖c γ₁‖ ^ 2 : ℝ) : ℂ) := fun γ₁ hγ₁ ↦ by
    rw [integral_finsetSum Λ fun γ₂ _ ↦ hint γ₁ γ₂]
    have hcol : ∀ γ₂ ∈ Λ,
        ∫ x : G, star (c γ₁) * c γ₂ * (star (γ₁ x : ℂ) * (γ₂ x : ℂ)) ∂TauCeti.haarProb G =
          if γ₁ = γ₂ then ((‖c γ₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun γ₂ _ ↦ by
      rw [MeasureTheory.integral_const_mul, integral_conj_mul_eq_ite]
      split_ifs with heq
      · subst heq; rw [mul_one, star_mul_self_eq_norm_sq]
      · simp
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq Λ γ₁]; simp only [hγ₁, ↓reduceIte]
  rw [Finset.sum_congr rfl hrow]; push_cast; rfl

/-- Exact second moment of the Dirichlet kernel:
$\int_G \|D_\Lambda(x)\|^2\,d\mu_G(x) = |\Lambda|$. -/
theorem integral_norm_sq_dirichletKernel (Λ : Finset (PontryaginDual G)) :
    ∫ x : G, ‖dirichletKernel Λ x‖ ^ 2 ∂TauCeti.haarProb G = Λ.card := by
  have h := integral_norm_sq_sum_smul_toContinuousMap Λ fun _ ↦ (1 : ℂ)
  simpa [dirichletKernel_def] using h

/-- Universal Cauchy–Schwarz bound on the $L^1$ norm of the Dirichlet kernel:
$\int_G \|D_\Lambda(x)\|\,d\mu_G(x) \le \sqrt{|\Lambda|}$. -/
theorem integral_norm_dirichletKernel_le_sqrt_card (Λ : Finset (PontryaginDual G)) :
    ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G ≤ √(Λ.card : ℝ) := by
  set I₁ := ∫ x : G, ‖dirichletKernel Λ x‖ ∂TauCeti.haarProb G
  have h1 : Integrable (fun x : G ↦ ‖dirichletKernel Λ x‖) (TauCeti.haarProb G) :=
    (dirichletKernel Λ).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : G ↦ ‖dirichletKernel Λ x‖ ^ 2) (TauCeti.haarProb G) :=
    ((dirichletKernel Λ).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar : 0 ≤ ∫ x : G, (‖dirichletKernel Λ x‖ - I₁) ^ 2 ∂TauCeti.haarProb G :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x : G, (‖dirichletKernel Λ x‖ - I₁) ^ 2 ∂TauCeti.haarProb G =
      (Λ.card : ℝ) - 2 * I₁ * I₁ + I₁ ^ 2 := by
    have hsub_int : Integrable
        (fun x : G ↦ ‖dirichletKernel Λ x‖ ^ 2 - (2 * I₁) * ‖dirichletKernel Λ x‖)
        (TauCeti.haarProb G) := h2.sub (h1.const_mul (2 * I₁))
    have hfun : (fun x : G ↦ (‖dirichletKernel Λ x‖ - I₁) ^ 2) =
        fun x ↦ (‖dirichletKernel Λ x‖ ^ 2 - (2 * I₁) * ‖dirichletKernel Λ x‖) + I₁ ^ 2 := by
      ext x; ring
    rw [hfun, integral_add hsub_int (integrable_const (I₁ ^ 2)),
      integral_sub h2 (h1.const_mul (2 * I₁)), integral_const_mul, integral_const,
      integral_norm_sq_dirichletKernel]
    simp [I₁]
  rw [hexp] at hvar
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **Universal Cauchy–Schwarz upper bound on `projectionConstant ℂ (trigPolySubmodule Λ)`** for a
compact commutative group. -/
theorem projectionConstant_trigPolySubmodule_le_sqrt_card
    (Λ : Finset (PontryaginDual G)) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule Λ) ≤ ENNReal.ofReal √(Λ.card : ℝ) := by
  rw [projectionConstant_trigPolySubmodule]
  exact ENNReal.ofReal_le_ofReal (integral_norm_dirichletKernel_le_sqrt_card Λ)

end Parseval

/-! ### 6. Product-Group Factorization, Cyclic Character Powers, and Sharpness Witness -/

section ProductFactorization

private lemma continuous_prod_finset {X M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] {ι : Type*} (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : X ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Circle.coe_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Circle.coe_mul, ih]

section PiSpectrum

/-- Tensor-product character $x \mapsto \prod_i \chi_i(x_i)$ on a finite product $\prod_i G_i$. -/
def piChar {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (χ : ∀ i, PontryaginDual (G i)) :
    PontryaginDual (∀ i, G i) := by
  let _ := Fintype.ofFinite ι
  exact
    { toFun := fun x ↦ ∏ i, χ i (x i)
      map_one' := by simp only [Pi.one_apply, _root_.map_one, Finset.prod_const_one]
      map_mul' := fun x y ↦ by simp only [Pi.mul_apply, _root_.map_mul, Finset.prod_mul_distrib]
      continuous_toFun := continuous_prod_finset Finset.univ
        (fun i (x : ∀ j, G j) ↦ χ i (x i)) fun i _ ↦
          (map_continuous (χ i)).comp (continuous_apply i) }

theorem piChar_def {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (χ : ∀ i, PontryaginDual (G i)) (x : ∀ i, G i) :
    piChar χ x = ∏ i, χ i (x i) := by
  have hft : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [piChar]; exact Finset.prod_congr (by rw [hft]) fun _ _ ↦ rfl

@[simp, grind =]
theorem piChar_apply {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (χ : ∀ i, PontryaginDual (G i)) (x : ∀ i, G i) :
    piChar χ x = ∏ i, χ i (x i) :=
  piChar_def χ x

@[simp]
theorem piChar_one {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] :
    piChar (fun i : ι ↦ (1 : PontryaginDual (G i))) = 1 := by
  cases nonempty_fintype ι
  ext x; rw [piChar_apply, PontryaginDual.one_apply]
  simp only [PontryaginDual.one_apply, Finset.prod_const_one]

/-- Tensor-product character construction `piChar` is injective on finite products. -/
theorem piChar_injective {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] :
    Function.Injective (piChar (G := G)) := by
  classical
  cases nonempty_fintype ι
  intro χ₁ χ₂ h; funext i; refine PontryaginDual.ext fun g ↦ ?_
  have heval := congrArg (fun ψ : PontryaginDual (∀ j, G j) ↦ ψ (Function.update 1 i g)) h
  have hprod : ∀ χ : ∀ j, PontryaginDual (G j),
      piChar χ (Function.update 1 i g) = χ i g := fun χ ↦ by
    rw [piChar_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase i, χ j (Function.update (1 : ∀ k, G k) i g j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.one_apply,
          OneHomClass.map_one (χ j)]
    rw [hrest, mul_one]
  rwa [hprod χ₁, hprod χ₂] at heval

theorem piChar_eq_one_iff {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] {χ : ∀ i, PontryaginDual (G i)} :
    piChar χ = 1 ↔ ∀ i, χ i = 1 := by
  rw [← piChar_one, piChar_injective.eq_iff, funext_iff]

/-- Tensor-product finite spectrum $\bigotimes_i E_i \subseteq \widehat{\prod_i G_i}$. -/
def piSpectrum {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (E : ∀ i, Finset (PontryaginDual (G i))) :
    Finset (PontryaginDual (∀ i, G i)) := by
  classical
  let _ := Fintype.ofFinite ι
  exact (Fintype.piFinset E).map ⟨piChar, piChar_injective⟩

theorem piSpectrum_def {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    (E : ∀ i, Finset (PontryaginDual (G i))) :
    piSpectrum E = (Fintype.piFinset E).map ⟨piChar, piChar_injective⟩ := by
  rw [piSpectrum]; ext ψ; simp

@[grind =]
theorem mem_piSpectrum_iff {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] {E : ∀ i, Finset (PontryaginDual (G i))}
    {ψ : PontryaginDual (∀ i, G i)} :
    ψ ∈ piSpectrum E ↔ ∃ χ : ∀ i, PontryaginDual (G i), (∀ i, χ i ∈ E i) ∧ piChar χ = ψ := by
  classical cases nonempty_fintype ι; simp [piSpectrum_def]

@[simp]
theorem card_piSpectrum {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (E : ∀ i, Finset (PontryaginDual (G i))) :
    (piSpectrum E).card = ∏ i, (E i).card := by
  classical rw [piSpectrum_def, Finset.card_map, Fintype.card_piFinset]

/-- Pointwise factorization of the Dirichlet kernel on a finite product group:
$D_{\bigotimes_i E_i}(x) = \prod_i D_{E_i}(x_i)$. -/
theorem dirichletKernel_piSpectrum_apply {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    (E : ∀ i, Finset (PontryaginDual (G i))) (x : ∀ i, G i) :
    dirichletKernel (piSpectrum E) x = ∏ i, dirichletKernel (E i) (x i) := by
  classical
  rw [dirichletKernel_apply, piSpectrum_def, Finset.sum_map]
  simp_rw [Function.Embedding.coeFn_mk, piChar_apply, circle_coe_prod, dirichletKernel_apply]
  exact (Finset.prod_univ_sum E fun i (γ : PontryaginDual (G i)) ↦ (γ (x i) : ℂ)).symm

end PiSpectrum

private lemma integral_mul_continuousMap_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (πK : C(X, K)) (W : C(X, ℂ)) (C_const : ℂ)
    (hchar : ∀ ψ : PontryaginDual K,
      ∫ x : X, (ψ (πK x) : ℂ) * W x ∂μ =
        (∫ y : K, (ψ y : ℂ) ∂TauCeti.haarProb K) * C_const)
    (v : C(K, ℂ)) :
    ∫ x : X, v (πK x) * W x ∂μ = (∫ y : K, v y ∂TauCeti.haarProb K) * C_const := by
  let L₁ : C(K, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ x : X, f (πK x) * W x ∂μ
        map_add' := fun f₁ f₂ ↦ by
          have hi₁ : Integrable (fun x : X ↦ f₁ (πK x) * W x) μ :=
            Continuous.integrable_of_hasCompactSupport
              ((f₁.continuous.comp πK.continuous).mul W.continuous)
              (HasCompactSupport.of_compactSpace _)
          have hi₂ : Integrable (fun x : X ↦ f₂ (πK x) * W x) μ :=
            Continuous.integrable_of_hasCompactSupport
              ((f₂.continuous.comp πK.continuous).mul W.continuous)
              (HasCompactSupport.of_compactSpace _)
          have hadd : (fun x : X ↦ (f₁ + f₂) (πK x) * W x) =
              fun x ↦ f₁ (πK x) * W x + f₂ (πK x) * W x := by ext x; simp [add_mul]
          rw [hadd, integral_add hi₁ hi₂]
        map_smul' := fun c f ↦ by
          have hsmul : (fun x : X ↦ (c • f) (πK x) * W x) =
              fun x ↦ c * (f (πK x) * W x) := by ext x; simp [mul_assoc]
          rw [hsmul, MeasureTheory.integral_const_mul]; rfl }
      ‖W‖ fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∫ x : X, f (πK x) * W x ∂μ‖
            ≤ ∫ x : X, ‖f (πK x) * W x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, ‖W‖ * ‖f‖ ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
              dsimp only; rw [norm_mul, mul_comm]
              exact mul_le_mul (W.norm_coe_le_norm x) (f.norm_coe_le_norm (πK x))
                (norm_nonneg _) (norm_nonneg _)
          _ = ‖W‖ * ‖f‖ := by simp
  let L₂ : C(K, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (∫ y : K, f y ∂TauCeti.haarProb K) * C_const
        map_add' := fun f₁ f₂ ↦ by
          have hi₁ : Integrable (fun y : K ↦ f₁ y) (TauCeti.haarProb K) :=
            f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hi₂ : Integrable (fun y : K ↦ f₂ y) (TauCeti.haarProb K) :=
            f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hadd : (fun y : K ↦ (f₁ + f₂) y) = fun y ↦ f₁ y + f₂ y := by ext y; rfl
          rw [hadd, integral_add hi₁ hi₂, add_mul]
        map_smul' := fun c f ↦ by
          have hsmul : (fun y : K ↦ (c • f) y) = fun y ↦ c * f y := by ext y; rfl
          rw [hsmul, MeasureTheory.integral_const_mul, mul_assoc]; rfl }
      ‖C_const‖ fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_comm ‖C_const‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∫ y : K, f y ∂TauCeti.haarProb K‖
            ≤ ∫ y : K, ‖f y‖ ∂TauCeti.haarProb K := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : K, ‖f‖ ∂TauCeti.haarProb K :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Eventually.of_forall fun y ↦ f.norm_coe_le_norm y)
          _ = ‖f‖ := by simp
  have hspan : ∀ f ∈ Submodule.span ℂ (Set.range (PontryaginDual.toContinuousMap (G := K))),
      L₁ f = L₂ f := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨ψ, rfl⟩
      simp only [L₁, L₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        toContinuousMap_apply]
      exact hchar ψ
    | zero => simp
    | add v₁ v₂ _ _ hv₁ hv₂ => simp [hv₁, hv₂]
    | smul c w _ hw => simp [hw]
  have hall : (Set.univ : Set C(K, ℂ)) ⊆ {f : C(K, ℂ) | L₁ f = L₂ f} := by
    rw [← dense_span_toContinuousMap_of_compactSpace.closure_eq]
    exact IsClosed.closure_subset_iff (isClosed_eq L₁.continuous L₂.continuous)
      |>.2 fun f hf ↦ hspan f hf
  exact hall (Set.mem_univ v)

/-- Multiplicativity of Haar integration of factorized continuous complex functions on a finite
product of compact commutative groups (proved via Peter–Weyl character-span density, without
requiring `[T2Space]` or `[SecondCountableTopology]`). -/
theorem integral_prod_continuousMap_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {mG : MeasurableSpace (∀ i, G i)} [BorelSpace (∀ i, G i)]
    (u : ∀ i, C(G i, ℂ)) :
    ∫ x : ∀ i, G i, (∏ i, u i (x i)) ∂TauCeti.haarProb (∀ i, G i) =
      ∏ i, ∫ y : G i, u i y ∂TauCeti.haarProb (G i) := by
  classical
  have hchar : ∀ χ : ∀ i, PontryaginDual (G i),
      ∫ x : ∀ i, G i, (∏ i, (χ i (x i) : ℂ)) ∂TauCeti.haarProb (∀ i, G i) =
        ∏ i, ∫ y : G i, (χ i y : ℂ) ∂TauCeti.haarProb (G i) := fun χ ↦ by
    have hL : ∫ x : ∀ i, G i, (∏ i, (χ i (x i) : ℂ)) ∂TauCeti.haarProb (∀ i, G i) =
        ∫ x : ∀ i, G i, (piChar χ x : ℂ) ∂TauCeti.haarProb (∀ i, G i) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [piChar_apply, circle_coe_prod]
    rw [hL, integral_eq_ite]; simp_rw [integral_eq_ite, piChar_eq_one_iff]
    split_ifs with hall
    · symm; refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : χ i = 1 := hall i; simp only [hi, ↓reduceIte]
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      symm; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_; simp only [hi₀, ↓reduceIte]
  have hind : ∀ (S : Finset ι) (χ : ∀ i, PontryaginDual (G i)),
      ∫ x : ∀ i, G i,
        ((∏ i ∈ S, u i (x i)) * ∏ i ∈ Finset.univ \ S, (χ i (x i) : ℂ))
        ∂TauCeti.haarProb (∀ i, G i) =
      (∏ i ∈ S, ∫ y : G i, u i y ∂TauCeti.haarProb (G i)) *
        ∏ i ∈ Finset.univ \ S, ∫ y : G i, (χ i y : ℂ) ∂TauCeti.haarProb (G i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro χ; simpa using hchar χ
    | insert a S ha ih =>
      intro χ
      let W : C(∀ i, G i, ℂ) :=
        ⟨fun x ↦ (∏ i ∈ S, u i (x i)) * ∏ i ∈ Finset.univ \ insert a S, (χ i (x i) : ℂ),
          (continuous_prod_finset S (fun i (x : ∀ j, G j) ↦ u i (x i)) fun i _ ↦
            (u i).continuous.comp (continuous_apply i)).mul
            (continuous_prod_finset _ (fun i (x : ∀ j, G j) ↦ (χ i (x i) : ℂ)) fun i _ ↦
              continuous_subtypeVal.comp ((map_continuous (χ i)).comp (continuous_apply i)))⟩
      let πa : C(∀ i, G i, G a) := ⟨fun x ↦ x a, continuous_apply a⟩
      let C_rhs : ℂ := (∏ i ∈ S, ∫ y : G i, u i y ∂TauCeti.haarProb (G i)) *
        ∏ i ∈ Finset.univ \ insert a S, ∫ y : G i, (χ i y : ℂ) ∂TauCeti.haarProb (G i)
      have hsdiff : Finset.univ \ S = insert a (Finset.univ \ insert a S) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hiS ↦ if hia : i = a then Or.inl hia else Or.inr fun h ↦ h.elim hia hiS,
          fun h ↦ h.elim (fun hia ↦ hia ▸ ha) fun hnot hiS ↦ hnot (Or.inr hiS)⟩
      have ha_not : a ∉ Finset.univ \ insert a S := by simp
      have heq_u := integral_mul_continuousMap_eq (TauCeti.haarProb (∀ i, G i)) πa W C_rhs
        (fun ψ ↦ by
          let χ' : ∀ i, PontryaginDual (G i) := Function.update χ a ψ
          have hL : ∫ x : ∀ i, G i, (ψ (πa x) : ℂ) * W x ∂TauCeti.haarProb (∀ i, G i) =
              ∫ x : ∀ i, G i, ((∏ i ∈ S, u i (x i)) *
                ∏ i ∈ Finset.univ \ S, (χ' i (x i) : ℂ)) ∂TauCeti.haarProb (∀ i, G i) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            simp only [W, πa, ContinuousMap.coe_mk]
            rw [hsdiff, Finset.prod_insert ha_not]
            have h1 : (χ' a (x a) : ℂ) = (ψ (x a) : ℂ) := by dsimp [χ']; rw [Function.update_self]
            have h2 : ∏ i ∈ Finset.univ \ insert a S, (χ' i (x i) : ℂ) =
                ∏ i ∈ Finset.univ \ insert a S, (χ i (x i) : ℂ) :=
              Finset.prod_congr rfl fun i hi ↦ by
                have hia : i ≠ a := fun heq ↦ ha_not (heq ▸ hi)
                dsimp [χ']; rw [Function.update_of_ne hia]
            rw [h1, h2]; ring
          have hR : (∏ i ∈ S, ∫ y : G i, u i y ∂TauCeti.haarProb (G i)) *
              (∏ i ∈ Finset.univ \ S, ∫ y : G i, (χ' i y : ℂ) ∂TauCeti.haarProb (G i)) =
              (∫ y : G a, (ψ y : ℂ) ∂TauCeti.haarProb (G a)) * C_rhs := by
            dsimp only [C_rhs]; rw [hsdiff, Finset.prod_insert ha_not]
            have h1 : (∫ y : G a, (χ' a y : ℂ) ∂TauCeti.haarProb (G a)) =
                ∫ y : G a, (ψ y : ℂ) ∂TauCeti.haarProb (G a) := by
              dsimp [χ']; rw [Function.update_self]
            have h2 : (∏ i ∈ Finset.univ \ insert a S,
                  ∫ y : G i, (χ' i y : ℂ) ∂TauCeti.haarProb (G i)) =
                ∏ i ∈ Finset.univ \ insert a S, ∫ y : G i, (χ i y : ℂ) ∂TauCeti.haarProb (G i) :=
              Finset.prod_congr rfl fun i hi ↦ by
                have hia : i ≠ a := fun heq ↦ ha_not (heq ▸ hi)
                dsimp [χ']; rw [Function.update_of_ne hia]
            rw [h1, h2]; ring
          rw [hL, ih χ', hR]) (u a)
      have hLHS : ∫ x : ∀ i, G i,
          ((∏ i ∈ insert a S, u i (x i)) * ∏ i ∈ Finset.univ \ insert a S, (χ i (x i) : ℂ))
          ∂TauCeti.haarProb (∀ i, G i) =
          ∫ x : ∀ i, G i, u a (πa x) * W x ∂TauCeti.haarProb (∀ i, G i) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [W, πa, ContinuousMap.coe_mk, Finset.prod_insert ha, mul_assoc]
      rw [hLHS, heq_u]; dsimp only [C_rhs]; rw [Finset.prod_insert ha, mul_assoc]
  simpa using hind Finset.univ fun i ↦ (1 : PontryaginDual (G i))

/-- Exact factorization of $L^1(\mu)$-norms of Dirichlet kernels on finite products of compact
commutative groups. -/
theorem integral_norm_dirichletKernel_piSpectrum {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    {mG : MeasurableSpace (∀ i, G i)} [BorelSpace (∀ i, G i)]
    (E : ∀ i, Finset (PontryaginDual (G i))) :
    ∫ x : ∀ i, G i, ‖dirichletKernel (piSpectrum E) x‖ ∂TauCeti.haarProb (∀ i, G i) =
      ∏ i, ∫ y : G i, ‖dirichletKernel (E i) y‖ ∂TauCeti.haarProb (G i) := by
  let u : ∀ i, C(G i, ℂ) := fun i ↦
    ⟨fun y ↦ ((‖dirichletKernel (E i) y‖ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (dirichletKernel (E i)).continuous.norm⟩
  apply Complex.ofReal_injective
  have hL : ((∫ x : ∀ i, G i, ‖dirichletKernel (piSpectrum E) x‖
        ∂TauCeti.haarProb (∀ i, G i) : ℝ) : ℂ) =
      ∫ x : ∀ i, G i, (∏ i, u i (x i)) ∂TauCeti.haarProb (∀ i, G i) := by
    rw [← integral_complex_ofReal (f := fun x : ∀ i, G i ↦ ‖dirichletKernel (piSpectrum E) x‖)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [u]; rw [dirichletKernel_piSpectrum_apply, norm_prod]; push_cast; rfl
  have hR : (((∏ i, ∫ y : G i, ‖dirichletKernel (E i) y‖
        ∂TauCeti.haarProb (G i) : ℝ)) : ℂ) =
      ∏ i, ∫ y : G i, u i y ∂TauCeti.haarProb (G i) := by
    push_cast; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← integral_complex_ofReal (f := fun y : G i ↦ ‖dirichletKernel (E i) y‖)]; rfl
  rw [hL, integral_prod_continuousMap_pi u, hR]

/-- **Product-group projection-constant factorization**:
$\lambda_{\mathbb{C}}(C_{\bigotimes_i E_i}(\prod_i G_i)) =
\prod_i \lambda_{\mathbb{C}}(C_{E_i}(G_i))$. -/
theorem projectionConstant_trigPolySubmodule_piSpectrum {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
    (E : ∀ i, Finset (PontryaginDual (G i))) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (piSpectrum E)) =
      ∏ i, NormedSpace.projectionConstant ℂ (trigPolySubmodule (E i)) := by
  let _ : ∀ i, MeasurableSpace (G i) := fun i ↦ borel (G i)
  have : ∀ i, BorelSpace (G i) := fun _ ↦ ⟨rfl⟩
  let mG : MeasurableSpace (∀ i, G i) := borel (∀ i, G i)
  have : BorelSpace (∀ i, G i) := ⟨rfl⟩
  rw [projectionConstant_trigPolySubmodule, integral_norm_dirichletKernel_piSpectrum]
  simp_rw [projectionConstant_trigPolySubmodule]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ norm_nonneg _

section ProdSpectrum

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

/-- Binary tensor-product character $(x, y) \mapsto \gamma_1(x) \gamma_2(y)$ on $G \times H$. -/
def prodChar (γ₁ : PontryaginDual G) (γ₂ : PontryaginDual H) :
    PontryaginDual (G × H) where
  toFun p := γ₁ p.1 * γ₂ p.2
  map_one' := by change γ₁ 1 * γ₂ 1 = 1; rw [_root_.map_one, _root_.map_one, one_mul]
  map_mul' p q := by
    change γ₁ (p.1 * q.1) * γ₂ (p.2 * q.2) = (γ₁ p.1 * γ₂ p.2) * (γ₁ q.1 * γ₂ q.2)
    rw [MulHomClass.map_mul γ₁, MulHomClass.map_mul γ₂]; ac_rfl
  continuous_toFun :=
    ((map_continuous γ₁).comp continuous_fst).mul ((map_continuous γ₂).comp continuous_snd)

theorem prodChar_def (γ₁ : PontryaginDual G) (γ₂ : PontryaginDual H) (p : G × H) :
    prodChar γ₁ γ₂ p = γ₁ p.1 * γ₂ p.2 := by rw [prodChar]; rfl

@[simp, grind =]
theorem prodChar_apply (γ₁ : PontryaginDual G) (γ₂ : PontryaginDual H) (p : G × H) :
    prodChar γ₁ γ₂ p = γ₁ p.1 * γ₂ p.2 :=
  prodChar_def γ₁ γ₂ p

/-- Uncurried binary tensor-product character construction `prodChar` is injective. -/
theorem prodChar_uncurry_injective :
    Function.Injective (fun p : PontryaginDual G × PontryaginDual H ↦ prodChar p.1 p.2) := by
  rintro ⟨γ₁, γ₂⟩ ⟨δ₁, δ₂⟩ h
  refine Prod.ext (PontryaginDual.ext fun g ↦ ?_) (PontryaginDual.ext fun k ↦ ?_)
  · simpa only [prodChar_apply, _root_.map_one, mul_one] using
      congrArg (fun ψ : PontryaginDual (G × H) ↦ ψ (g, 1)) h
  · simpa only [prodChar_apply, _root_.map_one, one_mul] using
      congrArg (fun ψ : PontryaginDual (G × H) ↦ ψ (1, k)) h

@[simp]
theorem prodChar_eq_one_iff {γ₁ : PontryaginDual G} {γ₂ : PontryaginDual H} :
    prodChar γ₁ γ₂ = 1 ↔ γ₁ = 1 ∧ γ₂ = 1 := by
  have h1 : prodChar (1 : PontryaginDual G) (1 : PontryaginDual H) = 1 := by
    ext p
    rw [prodChar_apply, PontryaginDual.one_apply, PontryaginDual.one_apply,
      PontryaginDual.one_apply, one_mul]
  rw [← h1]
  change (fun p : PontryaginDual G × PontryaginDual H ↦ prodChar p.1 p.2) (γ₁, γ₂) =
    (fun p : PontryaginDual G × PontryaginDual H ↦ prodChar p.1 p.2) (1, 1) ↔ _
  rw [prodChar_uncurry_injective.eq_iff, Prod.mk.injEq]

/-- Binary tensor-product finite spectrum $E_1 \otimes E_2 \subseteq \widehat{G \times H}$. -/
def prodSpectrum (E₁ : Finset (PontryaginDual G)) (E₂ : Finset (PontryaginDual H)) :
    Finset (PontryaginDual (G × H)) :=
  (E₁ ×ˢ E₂).map ⟨fun p ↦ prodChar p.1 p.2, prodChar_uncurry_injective⟩

theorem prodSpectrum_def (E₁ : Finset (PontryaginDual G)) (E₂ : Finset (PontryaginDual H)) :
    prodSpectrum E₁ E₂ =
      (E₁ ×ˢ E₂).map ⟨fun p ↦ prodChar p.1 p.2, prodChar_uncurry_injective⟩ := by
  rw [prodSpectrum]

end ProdSpectrum

/-- **Binary product-group projection-constant factorization**:
$\lambda_{\mathbb{C}}(C_{E_1 \otimes E_2}(G \times H)) =
\lambda_{\mathbb{C}}(C_{E_1}(G)) \cdot \lambda_{\mathbb{C}}(C_{E_2}(H))$. -/
theorem projectionConstant_trigPolySubmodule_prodSpectrum
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (E₁ : Finset (PontryaginDual G)) (E₂ : Finset (PontryaginDual H)) :
    NormedSpace.projectionConstant ℂ (trigPolySubmodule (prodSpectrum E₁ E₂)) =
      NormedSpace.projectionConstant ℂ (trigPolySubmodule E₁) *
        NormedSpace.projectionConstant ℂ (trigPolySubmodule E₂) := by
  classical
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (G × H) := borel (G × H)
  have : BorelSpace (G × H) := ⟨rfl⟩
  have hchar : ∀ (γ₁ : PontryaginDual G) (γ₂ : PontryaginDual H),
      ∫ p : G × H, (γ₁ p.1 : ℂ) * (γ₂ p.2 : ℂ) ∂TauCeti.haarProb (G × H) =
        (∫ x : G, (γ₁ x : ℂ) ∂TauCeti.haarProb G) *
          (∫ y : H, (γ₂ y : ℂ) ∂TauCeti.haarProb H) := fun γ₁ γ₂ ↦ by
    have hL : ∫ p : G × H, (γ₁ p.1 : ℂ) * (γ₂ p.2 : ℂ) ∂TauCeti.haarProb (G × H) =
        ∫ p : G × H, (prodChar γ₁ γ₂ p : ℂ) ∂TauCeti.haarProb (G × H) := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [prodChar_apply, Circle.coe_mul]
    rw [hL, integral_eq_ite, integral_eq_ite, integral_eq_ite, prodChar_eq_one_iff]
    by_cases h1 : γ₁ = 1 <;> by_cases h2 : γ₂ = 1 <;> simp [h1, h2]
  have hstep1 : ∀ (u : C(G, ℂ)) (γ₂ : PontryaginDual H),
      ∫ p : G × H, u p.1 * (γ₂ p.2 : ℂ) ∂TauCeti.haarProb (G × H) =
        (∫ x : G, u x ∂TauCeti.haarProb G) * (∫ y : H, (γ₂ y : ℂ) ∂TauCeti.haarProb H) :=
    fun u γ₂ ↦ integral_mul_continuousMap_eq (TauCeti.haarProb (G × H)) ⟨Prod.fst, continuous_fst⟩
      ⟨fun p ↦ (γ₂ p.2 : ℂ), continuous_subtypeVal.comp ((map_continuous γ₂).comp continuous_snd)⟩
      (∫ y : H, (γ₂ y : ℂ) ∂TauCeti.haarProb H) (fun γ₁ ↦ hchar γ₁ γ₂) u
  have hstep2 : ∀ (u : C(G, ℂ)) (w : C(H, ℂ)),
      ∫ p : G × H, u p.1 * w p.2 ∂TauCeti.haarProb (G × H) =
        (∫ x : G, u x ∂TauCeti.haarProb G) * (∫ y : H, w y ∂TauCeti.haarProb H) := fun u w ↦ by
    have hswap : ∫ p : G × H, w p.2 * u p.1 ∂TauCeti.haarProb (G × H) =
        (∫ y : H, w y ∂TauCeti.haarProb H) * (∫ x : G, u x ∂TauCeti.haarProb G) :=
      integral_mul_continuousMap_eq (TauCeti.haarProb (G × H)) ⟨Prod.snd, continuous_snd⟩
        ⟨fun p ↦ u p.1, u.continuous.comp continuous_fst⟩ (∫ x : G, u x ∂TauCeti.haarProb G)
        (fun γ₂ ↦ by
          calc ∫ p : G × H, (γ₂ p.2 : ℂ) * u p.1 ∂TauCeti.haarProb (G × H)
              = ∫ p : G × H, u p.1 * (γ₂ p.2 : ℂ) ∂TauCeti.haarProb (G × H) :=
                  integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
            _ = (∫ y : H, (γ₂ y : ℂ) ∂TauCeti.haarProb H) * ∫ x : G, u x ∂TauCeti.haarProb G := by
                  rw [hstep1 u γ₂, mul_comm]) w
    calc ∫ p : G × H, u p.1 * w p.2 ∂TauCeti.haarProb (G × H)
        = ∫ p : G × H, w p.2 * u p.1 ∂TauCeti.haarProb (G × H) :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
      _ = (∫ x : G, u x ∂TauCeti.haarProb G) * ∫ y : H, w y ∂TauCeti.haarProb H := by
            rw [hswap, mul_comm]
  have hD : ∀ p : G × H, dirichletKernel (prodSpectrum E₁ E₂) p =
      dirichletKernel E₁ p.1 * dirichletKernel E₂ p.2 := fun p ↦ by
    rw [dirichletKernel_apply, prodSpectrum_def, Finset.sum_map, Finset.sum_product,
      dirichletKernel_apply, dirichletKernel_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    change ((prodChar γ₁ γ₂ p : Circle) : ℂ) = _; rw [prodChar_apply, Circle.coe_mul]
  have hint : ∫ p : G × H, ‖dirichletKernel (prodSpectrum E₁ E₂) p‖ ∂TauCeti.haarProb (G × H) =
      (∫ x : G, ‖dirichletKernel E₁ x‖ ∂TauCeti.haarProb G) *
        (∫ y : H, ‖dirichletKernel E₂ y‖ ∂TauCeti.haarProb H) := by
    let u₁ : C(G, ℂ) := ⟨fun x ↦ ((‖dirichletKernel E₁ x‖ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (dirichletKernel E₁).continuous.norm⟩
    let u₂ : C(H, ℂ) := ⟨fun y ↦ ((‖dirichletKernel E₂ y‖ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (dirichletKernel E₂).continuous.norm⟩
    apply Complex.ofReal_injective
    have hL : ((∫ p : G × H, ‖dirichletKernel (prodSpectrum E₁ E₂) p‖
          ∂TauCeti.haarProb (G × H) : ℝ) : ℂ) =
        ∫ p : G × H, u₁ p.1 * u₂ p.2 ∂TauCeti.haarProb (G × H) := by
      rw [← integral_complex_ofReal (f := fun p : G × H ↦ ‖dirichletKernel (prodSpectrum E₁ E₂) p‖)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [u₁, u₂]; rw [hD p, norm_mul]; push_cast; rfl
    have hR : (((∫ x : G, ‖dirichletKernel E₁ x‖ ∂TauCeti.haarProb G) *
          (∫ y : H, ‖dirichletKernel E₂ y‖ ∂TauCeti.haarProb H) : ℝ) : ℂ) =
        (∫ x : G, u₁ x ∂TauCeti.haarProb G) * (∫ y : H, u₂ y ∂TauCeti.haarProb H) := by
      push_cast
      rw [← integral_complex_ofReal (f := fun x : G ↦ ‖dirichletKernel E₁ x‖),
        ← integral_complex_ofReal (f := fun y : H ↦ ‖dirichletKernel E₂ y‖)]; rfl
    rw [hL, hstep2 u₁ u₂, hR]
  rw [projectionConstant_trigPolySubmodule, projectionConstant_trigPolySubmodule,
    projectionConstant_trigPolySubmodule, hint,
    ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Cyclic character power spectrum $\{\gamma^k : k \in I\} \subseteq \widehat{G}$. -/
def zpowSpectrum {G : Type*} [CommGroup G] [TopologicalSpace G]
    (γ : PontryaginDual G) (I : Finset ℤ) : Finset (PontryaginDual G) := by
  classical exact I.image fun k : ℤ ↦ γ ^ k

theorem zpowSpectrum_def {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DecidableEq (PontryaginDual G)] (γ : PontryaginDual G) (I : Finset ℤ) :
    zpowSpectrum γ I = I.image fun k : ℤ ↦ γ ^ k := by
  rw [zpowSpectrum]; ext χ; simp

@[grind =]
theorem mem_zpowSpectrum_iff {G : Type*} [CommGroup G] [TopologicalSpace G]
    {γ : PontryaginDual G} {I : Finset ℤ} {χ : PontryaginDual G} :
    χ ∈ zpowSpectrum γ I ↔ ∃ k ∈ I, γ ^ k = χ := by
  classical rw [zpowSpectrum_def, Finset.mem_image]

/-- For a nonempty integer exponent set `I`, the power spectrum of the trivial character `1`
collapses to the singleton `{1}`. -/
theorem zpowSpectrum_one_of_nonempty {G : Type*} [CommGroup G] [TopologicalSpace G]
    {I : Finset ℤ} (hI : I.Nonempty) :
    zpowSpectrum (1 : PontryaginDual G) I = {1} := by
  classical
  ext χ
  simp only [mem_zpowSpectrum_iff, one_zpow, Finset.mem_singleton]
  rcases hI with ⟨k₀, hk₀⟩
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨k₀, hk₀, h.symm⟩⟩

/-- **Cyclic character power factorization**: when $k \mapsto \gamma_i^k$ is injective on
$I_i \subseteq \mathbb{Z}$ for each $i$, the product spectrum of $E_i = \{\gamma_i^k : k \in I_i\}$
has projection constant $\prod_i \int_{G_i} \|\sum_{k \in I_i} \gamma_i(x_i)^k\|\,d\mu_{G_i}$. -/
theorem projectionConstant_trigPolySubmodule_piSpectrum_zpowSpectrum
    {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (γ : ∀ i, PontryaginDual (G i)) (I : ι → Finset ℤ)
    (hinj : ∀ i, Set.InjOn (fun k : ℤ ↦ γ i ^ k) (I i : Set ℤ)) :
    NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (piSpectrum fun i ↦ zpowSpectrum (γ i) (I i))) =
      ∏ i, ENNReal.ofReal
        (∫ x : G i, ‖∑ k ∈ I i, (γ i x : ℂ) ^ k‖ ∂TauCeti.haarProb (G i)) := by
  classical
  rw [projectionConstant_trigPolySubmodule_piSpectrum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [projectionConstant_trigPolySubmodule]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 1
  rw [dirichletKernel_apply, zpowSpectrum_def, Finset.sum_image (hinj i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_apply, Circle.coe_zpow]

/-- Sharpness of power injectivity on the `[Nontrivial]` group `Circle`: for `γ = 1` and
`I = {-1, 0, 1}`, `zpowSpectrum 1 I = {1}` has nontrivial trigonometric subspace of projection
constant `1`, whereas the uncollapsed power sum integrates to `3 ≠ 1`. -/
example :
    let I : Finset ℤ := {-1, 0, 1}
    Nontrivial (trigPolySubmodule (zpowSpectrum (1 : PontryaginDual Circle) I)) ∧
      NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (zpowSpectrum (1 : PontryaginDual Circle) I)) = 1 ∧
      ENNReal.ofReal (∫ z : Circle, ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖
        ∂TauCeti.haarProb Circle) = 3 ∧
      NormedSpace.projectionConstant ℂ
        (trigPolySubmodule (zpowSpectrum (1 : PontryaginDual Circle) I)) ≠
        ENNReal.ofReal (∫ z : Circle, ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖
          ∂TauCeti.haarProb Circle) := by
  intro I
  have hspec : zpowSpectrum (1 : PontryaginDual Circle) I = {1} :=
    zpowSpectrum_one_of_nonempty ⟨0, by simp [I]⟩
  have hproj : NormedSpace.projectionConstant ℂ
      (trigPolySubmodule (zpowSpectrum (1 : PontryaginDual Circle) I)) = 1 := by
    rw [hspec, projectionConstant_trigPolySubmodule]
    have hnorm1 : ∀ z : Circle, ‖dirichletKernel ({1} : Finset (PontryaginDual Circle)) z‖ = 1 :=
      fun z ↦ by
        rw [dirichletKernel_singleton, toContinuousMap_apply, PontryaginDual.one_apply,
          Circle.coe_one, norm_one]
    simp_rw [hnorm1]; rw [integral_const]; simp
  have hsum : ∀ z : Circle, ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖ = 3 := fun z ↦ by
    have hI : ∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k = 3 := by
      simp only [PontryaginDual.one_apply, Circle.coe_one, one_zpow, Finset.sum_const]
      have hcard : I.card = 3 := by decide
      rw [hcard]; norm_num
    rw [hI]; norm_num
  have hint : ENNReal.ofReal (∫ z : Circle, ‖∑ k ∈ I, ((1 : PontryaginDual Circle) z : ℂ) ^ k‖
      ∂TauCeti.haarProb Circle) = 3 := by simp_rw [hsum]; rw [integral_const]; simp
  refine ⟨nontrivial_trigPolySubmodule_iff.2 (by rw [hspec]; exact Finset.singleton_nonempty 1),
    hproj, hint, by rw [hproj, hint]; norm_num⟩
end ProductFactorization
end PontryaginDual
end PaperLib
end
end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism

import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Commutative Associative Algebroids, `F`-Algebroids, and Transposed `F`-Algebroids

Foundational theory of commutative associative algebroids, `F`-algebroids, `F`-manifolds, and
transposed `F`-algebroids over a smooth real manifold `M`, built on `TauCeti.LieAlgebroid`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.CommAssocAlgebroid`, `PaperLib.Manifold.CommAssocAlgebroid.zero`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsSectionDerivation`,
  `PaperLib.Manifold.CommAssocAlgebroid.bundleMul`: commutative associative algebroids and
  induced bundle products.
* `PaperLib.Manifold.FAlgebroid`, `PaperLib.Manifold.FAlgebroid.hertlingManinTensor`,
  `PaperLib.Manifold.FManifold`, `PaperLib.Manifold.FManifold.tangentFAlgebroid`:
  `F`-algebroids, `F`-manifolds, and tangent `F`-algebroids.
* `PaperLib.Manifold.FAlgebroid.IsTransposed`,
  `PaperLib.Manifold.FAlgebroid.IsSubalgebraSubmodule`, `PaperLib.Manifold.FAlgebroid.Hom`:
  transposed `F`-algebroids, `F`-subalgebras, and morphisms.
* `PaperLib.Manifold.FAlgebroid.ofTransposed`,
  `PaperLib.Manifold.CommAssocAlgebroid.zeroAnchorTransposed`,
  `PaperLib.Manifold.FAlgebroid.derivationAtIdentity`,
  `PaperLib.Manifold.FAlgebroid.derivationAtIdentityBundleHom`: transposed construction from the
  transposed Leibniz rule and zero-anchor derivation data.
* `PaperLib.Manifold.FAlgebroid.ofZeroBracket`, `PaperLib.Manifold.FAlgebroid.ofZeroMul`,
  `PaperLib.Manifold.FAlgebroid.dualNumberTransposedFAlgebroid`,
  `PaperLib.Manifold.FAlgebroid.prodNonTransposedFAlgebroid`: canonical and nontrivial positive
  and negative separation witnesses.

## Main results

* `PaperLib.Manifold.CommAssocAlgebroid.mul_eq_of_eq_at`,
  `PaperLib.Manifold.CommAssocAlgebroid.bundleMul_unique`: pointwise tensoriality and uniqueness
  of the smooth bundle bilinear product.
* `PaperLib.Manifold.FAlgebroid.ofTransposed_isTransposed`,
  `PaperLib.Manifold.FAlgebroid.Hom.isTransposed_of_injective`,
  `PaperLib.Manifold.FAlgebroid.IsSubalgebraSubmodule.transposed`: automatic Hertling–Manin
  relation from the transposed Leibniz rule and inheritance along subalgebroids and injective
  morphisms.
* `PaperLib.Manifold.FAlgebroid.isSectionDerivation_derivationAtIdentity`,
  `PaperLib.Manifold.FAlgebroid.eq_zeroAnchorTransposed_derivationAtIdentity`,
  `PaperLib.Manifold.FAlgebroid.derivationAtIdentityBundleHom_unique`: unital zero-anchor
  transposed classification and bundle endomorphism representation.
* `PaperLib.Manifold.FAlgebroid.IsTransposed.anchorDeriv_smul_mul`: fundamental
  anchor-multiplication obstruction for transposed `F`-algebroids.
* `PaperLib.Manifold.FAlgebroid.dualNumberTransposedFAlgebroid_isTransposed`,
  `PaperLib.Manifold.FAlgebroid.dualNumberTransposedFAlgebroid_bracket_ne_zero`,
  `PaperLib.Manifold.FAlgebroid.not_isTransposed_prodNonTransposedFAlgebroid`: separation
  between transposed and general `F`-algebroids.

## References

* C. Hertling and Y. I. Manin, *Weak Frobenius manifolds*, Internat. Math. Res. Notices (1999),
  doi:10.1155/s1073792899000148.
* C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge University
  Press, 2002, doi:10.1017/cbo9780511543104.
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, Cambridge University
  Press, 2005, doi:10.1017/cbo9781107325883.
* C. Bai, R. Bai, L. Guo, and Y. Wu, *Transposed Poisson algebras, Novikov-Poisson algebras and
  3-Lie algebras*, J. Algebra (2023), doi:10.1016/j.jalgebra.2023.06.006.
* B. Dubrovin, *Geometry of 2D topological field theories*, Integrable Systems and Quantum
  Groups, Springer, 1996, doi:10.1007/bfb0094793.

## Tags

F-algebroid, transposed F-algebroid, F-manifold, Lie algebroid, transposed Poisson algebra,
Hertling-Manin
-/

public section
noncomputable section
open Bundle FiberBundle Manifold TauCeti
open scoped ContDiff Topology

namespace PaperLib.Manifold
section MainTheory
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

variable (I F V) in
/-- A commutative associative algebroid structure on a smooth real vector bundle `V → M`: a
`C^∞(M, ℝ)`-bilinear commutative associative multiplication on smooth global sections of `V`. -/
@[ext] structure CommAssocAlgebroid where
  /-- The `C^∞(M, ℝ)`-bilinear multiplication on smooth global sections. -/
  mul : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯
  /-- Commutativity of the section multiplication. -/
  mul_comm (X Y : Cₛ^∞⟮I; F, V⟯) : mul X Y = mul Y X
  /-- Associativity of the section multiplication. -/
  mul_assoc (X Y Z : Cₛ^∞⟮I; F, V⟯) : mul (mul X Y) Z = mul X (mul Y Z)
/-- Extensionality for `CommAssocAlgebroid`. -/
add_decl_doc CommAssocAlgebroid.ext
/-- Extensionality equivalence for `CommAssocAlgebroid`. -/
add_decl_doc CommAssocAlgebroid.ext_iff

namespace CommAssocAlgebroid
variable (I F V) in
/-- The zero commutative associative algebroid structure on `V`, with zero multiplication. -/
def zero : CommAssocAlgebroid I F V := ⟨0, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The section multiplication of `CommAssocAlgebroid.zero` vanishes identically. -/
@[simp] theorem zero_mul (X Y : Cₛ^∞⟮I; F, V⟯) : (zero I F V).mul X Y = 0 := (rfl)

section Algebraic
variable (C : CommAssocAlgebroid I F V)
/-- Left-commutativity of the section multiplication in a commutative associative algebroid. -/
theorem mul_left_comm (X Y Z : Cₛ^∞⟮I; F, V⟯) : C.mul X (C.mul Y Z) = C.mul Y (C.mul X Z) := by
  rw [← C.mul_assoc, C.mul_comm X Y, C.mul_assoc]

/-- Right-commutativity of the section multiplication in a commutative associative algebroid. -/
theorem mul_right_comm (X Y Z : Cₛ^∞⟮I; F, V⟯) : C.mul (C.mul X Y) Z = C.mul (C.mul X Z) Y := by
  rw [C.mul_assoc, C.mul_comm Y Z, ← C.mul_assoc]

/-- Smooth-function scalar multiplication pulls out of the left argument of `C.mul`. -/
theorem mul_smul_left (f : C^∞⟮I, M; ℝ⟯) (X Y : Cₛ^∞⟮I; F, V⟯) :
    C.mul (f • X) Y = f • C.mul X Y := congrArg (fun g ↦ g Y) (C.mul.map_smul f X)

/-- Smooth-function scalar multiplication pulls out of the right argument of `C.mul`. -/
theorem mul_smul_right (X : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) (Y : Cₛ^∞⟮I; F, V⟯) :
    C.mul X (f • Y) = f • C.mul X Y := (C.mul X).map_smul f Y

/-- Real scalar multiplication pulls out of the left argument of `C.mul`. -/
theorem mul_const_smul_left (c : ℝ) (X Y : Cₛ^∞⟮I; F, V⟯) :
    C.mul (c • X) Y = c • C.mul X Y :=
  congrArg (fun g ↦ g Y) (LinearMapClass.map_smul_of_tower C.mul c X)

/-- Real scalar multiplication pulls out of the right argument of `C.mul`. -/
theorem mul_const_smul_right (X : Cₛ^∞⟮I; F, V⟯) (c : ℝ) (Y : Cₛ^∞⟮I; F, V⟯) :
    C.mul X (c • Y) = c • C.mul X Y := LinearMapClass.map_smul_of_tower (C.mul X) c Y

/-- A smooth section `e` is an identity section of `C` if `e · X = X` for all sections `X`. -/
def IsIdentitySection (e : Cₛ^∞⟮I; F, V⟯) : Prop := ∀ X : Cₛ^∞⟮I; F, V⟯, C.mul e X = X

/-- Definitional unfolding of `CommAssocAlgebroid.IsIdentitySection`. -/
theorem isIdentitySection_def (e : Cₛ^∞⟮I; F, V⟯) :
    C.IsIdentitySection e = ∀ X : Cₛ^∞⟮I; F, V⟯, C.mul e X = X := (rfl)

/-- Equivalence characterization of `CommAssocAlgebroid.IsIdentitySection`. -/
theorem isIdentitySection_iff (e : Cₛ^∞⟮I; F, V⟯) :
    C.IsIdentitySection e ↔ ∀ X : Cₛ^∞⟮I; F, V⟯, C.mul e X = X := Iff.rfl

/-- Left identity law for an identity section `e`. -/
theorem IsIdentitySection.mul_left {C : CommAssocAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯}
    (he : C.IsIdentitySection e) (X : Cₛ^∞⟮I; F, V⟯) : C.mul e X = X := he X

/-- Right identity law for an identity section `e`. -/
theorem IsIdentitySection.mul_right {C : CommAssocAlgebroid I F V} {e : Cₛ^∞⟮I; F, V⟯}
    (he : C.IsIdentitySection e) (X : Cₛ^∞⟮I; F, V⟯) : C.mul X e = X := by rw [C.mul_comm, he X]

/-- Uniqueness of the identity section in a commutative associative algebroid. -/
theorem IsIdentitySection.unique {C : CommAssocAlgebroid I F V} {e₁ e₂ : Cₛ^∞⟮I; F, V⟯}
    (he₁ : C.IsIdentitySection e₁) (he₂ : C.IsIdentitySection e₂) : e₁ = e₂ := by
  rw [← he₂.mul_right e₁, he₁.mul_left e₂]

/-- A `C^∞(M, ℝ)`-linear endomorphism `D` of smooth sections is a section derivation of `C` if
`D (X · Y) = X · D Y + Y · D X` for all smooth sections `X` and `Y`. -/
def IsSectionDerivation (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) : Prop :=
  ∀ X Y : Cₛ^∞⟮I; F, V⟯, D (C.mul X Y) = C.mul X (D Y) + C.mul Y (D X)

/-- Definitional unfolding of `CommAssocAlgebroid.IsSectionDerivation`. -/
theorem isSectionDerivation_def (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    C.IsSectionDerivation D = ∀ X Y, D (C.mul X Y) = C.mul X (D Y) + C.mul Y (D X) := (rfl)

/-- Equivalence characterization of `CommAssocAlgebroid.IsSectionDerivation`. -/
theorem isSectionDerivation_iff (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    C.IsSectionDerivation D ↔ ∀ X Y, D (C.mul X Y) = C.mul X (D Y) + C.mul Y (D X) := Iff.rfl

/-- The zero endomorphism is a section derivation of any commutative associative algebroid. -/
theorem isSectionDerivation_zero : C.IsSectionDerivation 0 := fun _ _ ↦ by simp

/-- Every section derivation annihilates any identity section. -/
theorem IsSectionDerivation.map_identity {C : CommAssocAlgebroid I F V}
    {D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯} {e : Cₛ^∞⟮I; F, V⟯}
    (hD : C.IsSectionDerivation D) (he : C.IsIdentitySection e) : D e = 0 := by
  have h := hD e e; rw [he.mul_left, he.mul_left] at h; exact add_eq_left.1 h.symm
end Algebraic

section Tensoriality
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I]
section SectionLift
variable [T2Space M]
variable (I F V) in
private def liftSectionAt (x : M) (v : V x) : Cₛ^∞⟮I; F, V⟯ :=
  ⟨(FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose,
    (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.1⟩

private theorem liftSectionAt_apply (x : M) (v : V x) : liftSectionAt I F V x v x = v :=
  (FiberBundle.exists_contMDiff_section_eq I F ∞ v).choose_spec.2
end SectionLift
section FiberCLM
variable [FiniteDimensional ℝ F]
variable (F V) in
private def fiberLinearMapToCLM {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (x : M) (L : V x →ₗ[ℝ] W) : V x →L[ℝ] W :=
  let e : V x ≃L[ℝ] F :=
    (trivializationAt F V x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt F V x)
  (L.comp e.symm.toLinearMap).toContinuousLinearMap.comp e.toContinuousLinearMap

private theorem fiberLinearMapToCLM_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (x : M) (L : V x →ₗ[ℝ] W) (v : V x) : fiberLinearMapToCLM F V x L v = L v :=
  congrArg L (((trivializationAt F V x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)).symm_apply_apply v)
end FiberCLM

variable [T2Space M] [FiniteDimensional ℝ F]
private theorem sectionEndo_eq_of_eq_at
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) {p : M} {X X' : Cₛ^∞⟮I; F, V⟯}
    (hX : X p = X' p) : T X p = T X' p := by
  classical
  let Φ : (Π x : M, V x) → V p := fun s ↦ if hs : CMDiff ∞ (T% s) then T ⟨s, hs⟩ p else 0
  have hadd : ∀ {s s' : Π x : M, V x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% s') →
      Φ (s + s') = Φ s + Φ s' := fun {s s'} hs hs' ↦ by
    have hsum : CMDiff ∞ (T% (s + s')) := hs.add_section hs'
    have hsec : (⟨s + s', hsum⟩ : Cₛ^∞⟮I; F, V⟯) = ⟨s, hs⟩ + ⟨s', hs'⟩ := by ext x; rfl
    simp only [Φ, hsum, hs, hs', ↓reduceDIte]
    rw [hsec, map_add, ContMDiffSection.coe_add, Pi.add_apply]
  have hsmul : ∀ {f : M → ℝ} {s : Π x : M, V x}, ContMDiff I 𝓘(ℝ) ∞ f →
      CMDiff ∞ (T% s) → Φ (f • s) = f p • Φ s := fun {f s} hf hs ↦ by
    have hprod : CMDiff ∞ (T% (f • s)) := hf.smul_section hs
    let fMap : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    have hsec : (⟨f • s, hprod⟩ : Cₛ^∞⟮I; F, V⟯) = fMap • (⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) := by
      ext x; rw [ContMDiffSection.smul_apply]; rfl
    simp only [Φ, hprod, hs, ↓reduceDIte]
    rw [hsec, map_smul, ContMDiffSection.smul_apply]; rfl
  have h := TauCeti.Manifold.eq_of_contMDiff_tensorial Φ p hadd hsmul X.contMDiff X'.contMDiff hX
  have hXη : (⟨X, X.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = X := rfl
  have hX'η : (⟨X', X'.contMDiff⟩ : Cₛ^∞⟮I; F, V⟯) = X' := rfl
  simpa only [Φ, X.contMDiff, X'.contMDiff, ↓reduceDIte, hXη, hX'η] using h

variable (C : CommAssocAlgebroid I F V)
/-- Pointwise tensoriality of `C.mul`: on a finite-rank smooth vector bundle over a
finite-dimensional Hausdorff manifold, `(X · Y) p` depends only on `X p` and `Y p`. -/
theorem mul_eq_of_eq_at {p : M} {X X' Y Y' : Cₛ^∞⟮I; F, V⟯}
    (hX : X p = X' p) (hY : Y p = Y' p) : C.mul X Y p = C.mul X' Y' p := by
  rw [C.mul_comm X Y, sectionEndo_eq_of_eq_at (C.mul Y) hX, C.mul_comm Y X',
    sectionEndo_eq_of_eq_at (C.mul X') hY]

/-- If `X p = 0`, then `(X · Y) p = 0`. -/
theorem mul_apply_eq_zero_of_left {p : M} {X Y : Cₛ^∞⟮I; F, V⟯} (hX : X p = 0) :
    C.mul X Y p = 0 := by simpa using C.mul_eq_of_eq_at (X' := 0) (Y' := Y) hX rfl

/-- If `Y p = 0`, then `(X · Y) p = 0`. -/
theorem mul_apply_eq_zero_of_right {p : M} {X Y : Cₛ^∞⟮I; F, V⟯} (hY : Y p = 0) :
    C.mul X Y p = 0 := by simpa using C.mul_eq_of_eq_at (X' := X) (Y' := 0) rfl hY

/-- Local germ agreement for the section multiplication in a commutative associative algebroid. -/
theorem mul_eventuallyEq_of_eventuallyEq {p : M} {X X' Y Y' : Cₛ^∞⟮I; F, V⟯}
    (hX : ∀ᶠ q in 𝓝 p, X q = X' q) (hY : ∀ᶠ q in 𝓝 p, Y q = Y' q) :
    ∀ᶠ q in 𝓝 p, C.mul X Y q = C.mul X' Y' q := by
  filter_upwards [hX, hY] with q hXq hYq using C.mul_eq_of_eq_at hXq hYq

section BundleMaps
variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
private def sectionEndoToBundleHom (T : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯ :=
  let fiberMap (x : M) : V x →L[ℝ] V x := fiberLinearMapToCLM F V x
    { toFun := fun v ↦ T (liftSectionAt I F V x v) x
      map_add' := fun u v ↦ by
        simpa using sectionEndo_eq_of_eq_at T (show liftSectionAt I F V x (u + v) x =
          (liftSectionAt I F V x u + liftSectionAt I F V x v) x by simp [liftSectionAt_apply])
      map_smul' := fun c v ↦ by
        simpa [LinearMapClass.map_smul_of_tower T c] using sectionEndo_eq_of_eq_at T
          (show liftSectionAt I F V x (c • v) x = (c • liftSectionAt I F V x v) x by
            simp [liftSectionAt_apply]) }
  ⟨fiberMap, (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := F) (V := V)
    (G := F) (W := V) fiberMap).2 fun s hs ↦ by
    have hfun : (fun x ↦ TotalSpace.mk' F x (fiberMap x (s x))) =
        fun x ↦ TotalSpace.mk' F x (T ⟨s, hs⟩ x) := by
      funext x; congr 1; dsimp [fiberMap]; rw [fiberLinearMapToCLM_apply]
      exact sectionEndo_eq_of_eq_at T
        (liftSectionAt_apply (I := I) (F := F) (V := V) x ((⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) x))
    rw [hfun]; exact (T ⟨s, hs⟩).contMDiff⟩

private theorem sectionEndoToBundleHom_apply
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (X : Cₛ^∞⟮I; F, V⟯) (x : M) :
    sectionEndoToBundleHom T x (X x) = T X x := by
  dsimp [sectionEndoToBundleHom]; rw [fiberLinearMapToCLM_apply]
  exact sectionEndo_eq_of_eq_at T (liftSectionAt_apply (I := I) (F := F) (V := V) x (X x))

/-- The smooth bundle bilinear map `V →L[ℝ] V →L[ℝ] V` induced by `C` on a finite-rank smooth
vector bundle over a finite-dimensional Hausdorff manifold. -/
def bundleMul : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x →L[ℝ] V x⟯ :=
  let fiberLin (x : M) : V x →ₗ[ℝ] (V x →L[ℝ] V x) :=
    { toFun := fun u ↦ sectionEndoToBundleHom (C.mul (liftSectionAt I F V x u)) x
      map_add' := fun u₁ u₂ ↦ by
        ext v; let Y := liftSectionAt I F V x v
        rw [add_apply, ← liftSectionAt_apply (I := I) (F := F) (V := V) x v,
          sectionEndoToBundleHom_apply, sectionEndoToBundleHom_apply, sectionEndoToBundleHom_apply]
        simpa [map_add] using C.mul_eq_of_eq_at (Y := Y) (Y' := Y)
          (show liftSectionAt I F V x (u₁ + u₂) x =
            (liftSectionAt I F V x u₁ + liftSectionAt I F V x u₂) x by simp [liftSectionAt_apply])
          rfl
      map_smul' := fun c u ↦ by
        ext v; let Y := liftSectionAt I F V x v
        rw [RingHom.id_apply, smul_apply, ← liftSectionAt_apply (I := I) (F := F) (V := V) x v,
          sectionEndoToBundleHom_apply, sectionEndoToBundleHom_apply]
        simpa [C.mul_const_smul_left] using C.mul_eq_of_eq_at (Y := Y) (Y' := Y)
          (show liftSectionAt I F V x (c • u) x = (c • liftSectionAt I F V x u) x by
            simp [liftSectionAt_apply]) rfl }
  let fiberMap (x : M) : V x →L[ℝ] V x →L[ℝ] V x := fiberLinearMapToCLM F V x (fiberLin x)
  ⟨fiberMap, (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := F) (V := V)
    (G := F →L[ℝ] F) (W := fun x ↦ V x →L[ℝ] V x) fiberMap).2 fun s hs ↦ by
    have hfun :
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (fiberMap x (s x))) =
          fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x
            (sectionEndoToBundleHom (C.mul ⟨s, hs⟩) x) := by
      funext x; congr 1; ext v; rw [← liftSectionAt_apply (I := I) (F := F) (V := V) x v]
      change (fiberLinearMapToCLM F V x (fiberLin x) (s x)) (liftSectionAt I F V x v x) =
        sectionEndoToBundleHom (C.mul ⟨s, hs⟩) x (liftSectionAt I F V x v x)
      rw [fiberLinearMapToCLM_apply]
      change sectionEndoToBundleHom (C.mul (liftSectionAt I F V x (s x))) x
          (liftSectionAt I F V x v x) =
        sectionEndoToBundleHom (C.mul ⟨s, hs⟩) x (liftSectionAt I F V x v x)
      rw [sectionEndoToBundleHom_apply, sectionEndoToBundleHom_apply]
      exact C.mul_eq_of_eq_at
        (liftSectionAt_apply (I := I) (F := F) (V := V) x ((⟨s, hs⟩ : Cₛ^∞⟮I; F, V⟯) x)) rfl
    rw [hfun]; exact (sectionEndoToBundleHom (C.mul ⟨s, hs⟩)).contMDiff⟩

/-- Pointwise evaluation of `C.bundleMul` on smooth sections recovers `C.mul`. -/
@[simp] theorem bundleMul_apply (X Y : Cₛ^∞⟮I; F, V⟯) (x : M) :
    C.bundleMul x (X x) (Y x) = C.mul X Y x := by
  dsimp [bundleMul]; rw [fiberLinearMapToCLM_apply]
  change sectionEndoToBundleHom (C.mul (liftSectionAt I F V x (X x))) x (Y x) = C.mul X Y x
  rw [sectionEndoToBundleHom_apply]
  exact C.mul_eq_of_eq_at (liftSectionAt_apply (I := I) (F := F) (V := V) x (X x)) rfl

/-- Uniqueness of the smooth bundle bilinear map representing `C.mul`. -/
theorem bundleMul_unique
    (Φ : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x →L[ℝ] V x⟯)
    (hΦ : ∀ (X Y : Cₛ^∞⟮I; F, V⟯) (x : M), Φ x (X x) (Y x) = C.mul X Y x) : Φ = C.bundleMul := by
  ext x u v
  rw [← liftSectionAt_apply (I := I) (F := F) (V := V) x u,
    ← liftSectionAt_apply (I := I) (F := F) (V := V) x v, hΦ, C.bundleMul_apply]

/-- Fiberwise commutativity of `C.bundleMul`. -/
theorem bundleMul_comm (x : M) (u v : V x) : C.bundleMul x u v = C.bundleMul x v u := by
  rw [← liftSectionAt_apply (I := I) (F := F) (V := V) x u,
    ← liftSectionAt_apply (I := I) (F := F) (V := V) x v,
    C.bundleMul_apply, C.bundleMul_apply, C.mul_comm]

/-- Fiberwise associativity of `C.bundleMul`. -/
theorem bundleMul_assoc (x : M) (u v w : V x) :
    C.bundleMul x (C.bundleMul x u v) w = C.bundleMul x u (C.bundleMul x v w) := by
  rw [← liftSectionAt_apply (I := I) (F := F) (V := V) x u,
    ← liftSectionAt_apply (I := I) (F := F) (V := V) x v,
    ← liftSectionAt_apply (I := I) (F := F) (V := V) x w,
    C.bundleMul_apply, C.bundleMul_apply, C.bundleMul_apply, C.bundleMul_apply, C.mul_assoc]
end BundleMaps
end Tensoriality
end CommAssocAlgebroid

variable [IsManifold I ∞ M]
variable (I F V) in
/-- An `F`-algebroid structure on a smooth real vector bundle `V → M`: a Lie algebroid structure
together with a commutative associative algebroid multiplication satisfying Hertling–Manin. -/
@[ext] structure FAlgebroid extends LieAlgebroid I F V, CommAssocAlgebroid I F V where
  /-- The Hertling–Manin relation relating the Lie bracket and commutative associative product. -/
  hertlingManin (X Y Z W : Cₛ^∞⟮I; F, V⟯) :
    bracket (mul X Y) (mul Z W) - mul (bracket (mul X Y) Z) W - mul Z (bracket (mul X Y) W) =
      mul X (bracket Y (mul Z W) - mul (bracket Y Z) W - mul Z (bracket Y W)) +
        mul Y (bracket X (mul Z W) - mul (bracket X Z) W - mul Z (bracket X W))
/-- Extensionality for `FAlgebroid`. -/
add_decl_doc FAlgebroid.ext
/-- Extensionality equivalence for `FAlgebroid`. -/
add_decl_doc FAlgebroid.ext_iff

namespace FAlgebroid
section Core
variable (A : FAlgebroid I F V)
/-- The Hertling–Manin defect tensor `P_X(Y, Z) = [X, Y · Z] - [X, Y] · Z - Y · [X, Z]`. -/
def hertlingManinTensor (X Y Z : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
  A.bracket X (A.mul Y Z) - A.mul (A.bracket X Y) Z - A.mul Y (A.bracket X Z)

/-- Definitional unfolding of `FAlgebroid.hertlingManinTensor`. -/
theorem hertlingManinTensor_def (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor X Y Z =
      A.bracket X (A.mul Y Z) - A.mul (A.bracket X Y) Z - A.mul Y (A.bracket X Z) := (rfl)

/-- Symmetry of the Hertling–Manin tensor in its last two arguments. -/
theorem hertlingManinTensor_comm (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor X Y Z = A.hertlingManinTensor X Z Y := by
  simp only [hertlingManinTensor_def, A.mul_comm Y Z, A.mul_comm (A.bracket X Y) Z,
    A.mul_comm Y (A.bracket X Z)]; abel

/-- `FAlgebroid.hertlingManinTensor` vanishes when its first argument is zero. -/
@[simp] theorem hertlingManinTensor_zero_left (Y Z : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor 0 Y Z = 0 := by simp [hertlingManinTensor_def]

/-- `FAlgebroid.hertlingManinTensor` vanishes when its second argument is zero. -/
@[simp] theorem hertlingManinTensor_zero_mid (X Z : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor X 0 Z = 0 := by simp [hertlingManinTensor_def]

/-- `FAlgebroid.hertlingManinTensor` vanishes when its third argument is zero. -/
@[simp] theorem hertlingManinTensor_zero_right (X Y : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor X Y 0 = 0 := by simp [hertlingManinTensor_def]

/-- The Hertling–Manin relation written in terms of `FAlgebroid.hertlingManinTensor`. -/
theorem hertlingManin_eq (X Y Z W : Cₛ^∞⟮I; F, V⟯) :
    A.hertlingManinTensor (A.mul X Y) Z W =
      A.mul X (A.hertlingManinTensor Y Z W) + A.mul Y (A.hertlingManinTensor X Z W) :=
  A.hertlingManin X Y Z W

/-- An `F`-algebroid is transposed if `2 • (Z · [X, Y]) = [Z · X, Y] + [X, Z · Y]` on sections. -/
def IsTransposed : Prop := ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
  (2 : ℝ) • A.mul Z (A.bracket X Y) = A.bracket (A.mul Z X) Y + A.bracket X (A.mul Z Y)

/-- Definitional unfolding of `FAlgebroid.IsTransposed`. -/
theorem isTransposed_def : A.IsTransposed = ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
    (2 : ℝ) • A.mul Z (A.bracket X Y) = A.bracket (A.mul Z X) Y + A.bracket X (A.mul Z Y) := (rfl)

/-- Equivalence characterization of `FAlgebroid.IsTransposed`. -/
theorem isTransposed_iff : A.IsTransposed ↔ ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
    (2 : ℝ) • A.mul Z (A.bracket X Y) =
      A.bracket (A.mul Z X) Y + A.bracket X (A.mul Z Y) := Iff.rfl

/-- Characterization of `FAlgebroid.IsTransposed` using natural-number scalar `(2 : ℕ) •`. -/
theorem isTransposed_iff_nsmul : A.IsTransposed ↔ ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
    (2 : ℕ) • A.mul Z (A.bracket X Y) = A.bracket (A.mul Z X) Y + A.bracket X (A.mul Z Y) := by
  simp only [isTransposed_iff, two_smul]

/-- A `C^∞(M, ℝ)`-submodule of sections is an `F`-subalgebra if closed under `mul` and
`bracket`. -/
def IsSubalgebraSubmodule (S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) : Prop :=
  (∀ X ∈ S, ∀ Y ∈ S, A.mul X Y ∈ S) ∧ (∀ X ∈ S, ∀ Y ∈ S, A.bracket X Y ∈ S)

/-- Definitional unfolding of `FAlgebroid.IsSubalgebraSubmodule`. -/
theorem isSubalgebraSubmodule_def (S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) :
    A.IsSubalgebraSubmodule S =
      ((∀ X ∈ S, ∀ Y ∈ S, A.mul X Y ∈ S) ∧ (∀ X ∈ S, ∀ Y ∈ S, A.bracket X Y ∈ S)) := (rfl)

/-- Equivalence characterization of `FAlgebroid.IsSubalgebraSubmodule`. -/
theorem isSubalgebraSubmodule_iff (S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯) :
    A.IsSubalgebraSubmodule S ↔
      (∀ X ∈ S, ∀ Y ∈ S, A.mul X Y ∈ S) ∧ (∀ X ∈ S, ∀ Y ∈ S, A.bracket X Y ∈ S) := Iff.rfl

/-- Multiplication closure of an `F`-subalgebra submodule. -/
theorem IsSubalgebraSubmodule.mul_mem {A : FAlgebroid I F V}
    {S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯} (hS : A.IsSubalgebraSubmodule S)
    {X Y : Cₛ^∞⟮I; F, V⟯} (hX : X ∈ S) (hY : Y ∈ S) : A.mul X Y ∈ S := hS.1 X hX Y hY

/-- Bracket closure of an `F`-subalgebra submodule. -/
theorem IsSubalgebraSubmodule.bracket_mem {A : FAlgebroid I F V}
    {S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯} (hS : A.IsSubalgebraSubmodule S)
    {X Y : Cₛ^∞⟮I; F, V⟯} (hX : X ∈ S) (hY : Y ∈ S) : A.bracket X Y ∈ S := hS.2 X hX Y hY

/-- Any `F`-subalgebra submodule of a transposed `F`-algebroid inherits the transposed identity. -/
theorem IsSubalgebraSubmodule.transposed {A : FAlgebroid I F V}
    {S : Submodule C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯} (hS : A.IsSubalgebraSubmodule S)
    (hA : A.IsTransposed) (X Y Z : S) :
    (⟨(2 : ℝ) • A.mul Z.val (A.bracket X.val Y.val),
        S.smul_of_tower_mem (2 : ℝ)
          (hS.mul_mem Z.property (hS.bracket_mem X.property Y.property))⟩ : S) =
      ⟨A.bracket (A.mul Z.val X.val) Y.val + A.bracket X.val (A.mul Z.val Y.val),
        S.add_mem (hS.bracket_mem (hS.mul_mem Z.property X.property) Y.property)
          (hS.bracket_mem X.property (hS.mul_mem Z.property Y.property))⟩ :=
  Subtype.ext (hA X.val Y.val Z.val)
end Core

private theorem two_smul_defect_eq_of_transposed
    (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • C.mul Z (L.bracket X Y) = L.bracket (C.mul Z X) Y + L.bracket X (C.mul Z Y))
    (X Y Z : Cₛ^∞⟮I; F, V⟯) :
    (2 : ℝ) • (L.bracket X (C.mul Y Z) - C.mul (L.bracket X Y) Z - C.mul Y (L.bracket X Z)) =
      L.bracket Z (C.mul X Y) + L.bracket Y (C.mul X Z) := by
  have h1 := htp X Z Y; have h2 := htp X Y Z
  rw [C.mul_comm Y X, L.bracket_swap (C.mul X Y) Z] at h1
  rw [C.mul_comm Z (L.bracket X Y), C.mul_comm Z X, C.mul_comm Z Y,
    L.bracket_swap (C.mul X Z) Y] at h2
  linear_combination (norm := module) -(h1 + h2)

/-- Any Lie algebroid and commutative associative algebroid satisfying the transposed Leibniz rule
automatically satisfy Hertling–Manin, yielding a transposed `F`-algebroid. -/
def ofTransposed (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (htp : ∀ X Y Z : Cₛ^∞⟮I; F, V⟯,
      (2 : ℝ) • C.mul Z (L.bracket X Y) = L.bracket (C.mul Z X) Y + L.bracket X (C.mul Z Y)) :
    FAlgebroid I F V where
  toLieAlgebroid := L
  toCommAssocAlgebroid := C
  hertlingManin X Y Z W := by
    let P (u v w : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; F, V⟯ :=
      L.bracket u (C.mul v w) - C.mul (L.bracket u v) w - C.mul v (L.bracket u w)
    change P (C.mul X Y) Z W = C.mul X (P Y Z W) + C.mul Y (P X Z W)
    have hP := two_smul_defect_eq_of_transposed L C htp
    have h4 (u v : Cₛ^∞⟮I; F, V⟯) : (4 : ℝ) • C.mul u (P v Z W) =
        L.bracket (C.mul u W) (C.mul v Z) + L.bracket W (C.mul (C.mul u v) Z) +
          (L.bracket (C.mul u Z) (C.mul v W) + L.bracket Z (C.mul (C.mul u v) W)) := by
      have hmul : (4 : ℝ) • C.mul u (P v Z W) = (2 : ℝ) • C.mul u ((2 : ℝ) • P v Z W) := by
        rw [C.mul_const_smul_right, smul_smul]; norm_num
      rw [hmul, hP v Z W, map_add, smul_add, htp W (C.mul v Z) u, htp Z (C.mul v W) u,
        ← C.mul_assoc u v Z, ← C.mul_assoc u v W]
    have h4X := h4 X Y; have h4Y := h4 Y X; rw [C.mul_comm Y X] at h4Y
    have hswap1 := L.bracket_swap (C.mul X W) (C.mul Y Z)
    have hswap2 := L.bracket_swap (C.mul X Z) (C.mul Y W)
    have h4XY : (4 : ℝ) • P (C.mul X Y) Z W =
        (4 : ℝ) • (C.mul X (P Y Z W) + C.mul Y (P X Z W)) := by
      have hL : (4 : ℝ) • P (C.mul X Y) Z W = (2 : ℝ) • ((2 : ℝ) • P (C.mul X Y) Z W) := by
        rw [smul_smul]; norm_num
      rw [hL, hP (C.mul X Y) Z W, smul_add]
      linear_combination (norm := module) -(h4X + h4Y) - hswap1 - hswap2
    exact smul_right_injective (Cₛ^∞⟮I; F, V⟯) (by norm_num : (4 : ℝ) ≠ 0) h4XY

/-- The underlying Lie algebroid of `FAlgebroid.ofTransposed L C htp` is `L`. -/
@[simp] theorem ofTransposed_toLieAlgebroid (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (htp : ∀ X Y Z, (2 : ℝ) • C.mul Z (L.bracket X Y) =
      L.bracket (C.mul Z X) Y + L.bracket X (C.mul Z Y)) :
    (ofTransposed L C htp).toLieAlgebroid = L := (rfl)

/-- The underlying commutative associative algebroid of `FAlgebroid.ofTransposed L C htp` is
`C`. -/
@[simp] theorem ofTransposed_toCommAssocAlgebroid (L : LieAlgebroid I F V)
    (C : CommAssocAlgebroid I F V) (htp : ∀ X Y Z, (2 : ℝ) • C.mul Z (L.bracket X Y) =
      L.bracket (C.mul Z X) Y + L.bracket X (C.mul Z Y)) :
    (ofTransposed L C htp).toCommAssocAlgebroid = C := (rfl)

/-- Every `F`-algebroid constructed via `FAlgebroid.ofTransposed` is transposed. -/
theorem ofTransposed_isTransposed (L : LieAlgebroid I F V) (C : CommAssocAlgebroid I F V)
    (htp : ∀ X Y Z, (2 : ℝ) • C.mul Z (L.bracket X Y) =
      L.bracket (C.mul Z X) Y + L.bracket X (C.mul Z Y)) :
    (ofTransposed L C htp).IsTransposed := htp

/-- Fundamental anchor obstruction: in any transposed `F`-algebroid (with no Hausdorff,
finite-rank, boundaryless, or identity assumption),
`a_V(X)(f) • (Z · Y) = a_V(Y)(f) • (Z · X)` for all sections `X, Y, Z` and smooth `f`. -/
theorem IsTransposed.anchorDeriv_smul_mul {A : FAlgebroid I F V}
    (hA : A.IsTransposed) (X Y Z : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv X f • A.mul Z Y = A.anchorDeriv Y f • A.mul Z X := by
  have h1 := hA X Y (f • Z); have h2 := hA X Y Z
  rw [A.mul_smul_left f Z, A.mul_smul_left f Z, A.mul_smul_left f Z,
    A.bracket_smul_left, A.bracket_smul_right, smul_comm (2 : ℝ) f] at h1
  exact sub_eq_zero.1 ((by linear_combination (norm := module) h1 - f • h2 :
    (0 : Cₛ^∞⟮I; F, V⟯) = A.anchorDeriv X f • A.mul Z Y - A.anchorDeriv Y f • A.mul Z X)).symm
end FAlgebroid

private def CommAssocAlgebroid.zeroAnchorLieAlgebroid (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    LieAlgebroid I F V where
  anchor := 0
  bracket := LinearMap.mk₂ ℝ (fun X Y ↦ C.mul X (D Y) - C.mul Y (D X))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c _ _ ↦ by simp only [C.mul_const_smul_left, C.mul_const_smul_right,
      LinearMapClass.map_smul_of_tower D c, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c _ _ ↦ by simp only [C.mul_const_smul_left, C.mul_const_smul_right,
      LinearMapClass.map_smul_of_tower D c, smul_sub])
  bracket_self _ := sub_self _
  bracket_bracket X Y Z := by
    simp only [LinearMap.mk₂_apply, LinearMap.sub_apply, map_sub]
    rw [hD Y (D Z), hD Z (D Y), hD X (D Y), hD Y (D X), hD X (D Z), hD Z (D X)]
    simp only [map_add, C.mul_assoc]
    rw [C.mul_comm (D Z) (D X), C.mul_comm (D Y) (D X), C.mul_comm (D Z) (D Y),
      C.mul_left_comm X Y (D (D Z)), C.mul_left_comm X Z (D (D Y)), C.mul_left_comm Z Y (D (D X))]
    abel
  bracket_smul_apply _ _ _ _ := by
    simp only [LinearMap.mk₂_apply, map_smul, C.mul_smul_right, ContMDiffSection.coe_zero,
      Pi.zero_apply, zero_apply, map_zero, zero_smul, add_zero, LinearMap.smul_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply, smul_sub]

/-- Forward half of the zero-anchor classification: a section derivation `D` of `C` induces a
zero-anchor transposed `F`-algebroid with bracket `[X, Y] = X · D Y - Y · D X`. -/
def CommAssocAlgebroid.zeroAnchorTransposed (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    FAlgebroid I F V :=
  FAlgebroid.ofTransposed (C.zeroAnchorLieAlgebroid D hD) C fun X Y Z ↦ by
    change (2 : ℝ) • C.mul Z (C.mul X (D Y) - C.mul Y (D X)) =
      (C.mul (C.mul Z X) (D Y) - C.mul Y (D (C.mul Z X))) +
        (C.mul X (D (C.mul Z Y)) - C.mul (C.mul Z Y) (D X))
    rw [hD Z X, hD Z Y]; simp only [map_sub, map_add, two_smul, C.mul_assoc]
    rw [C.mul_left_comm Y Z (D X), C.mul_left_comm X Z (D Y), C.mul_left_comm X Y (D Z)]; abel

/-- The anchor of `C.zeroAnchorTransposed D hD` is zero. -/
@[simp] theorem CommAssocAlgebroid.zeroAnchorTransposed_anchor (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    (C.zeroAnchorTransposed D hD).anchor = 0 := (rfl)

/-- The bracket of `C.zeroAnchorTransposed D hD` is `[X, Y] = X · D Y - Y · D X`. -/
@[simp] theorem CommAssocAlgebroid.zeroAnchorTransposed_bracket (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D)
    (X Y : Cₛ^∞⟮I; F, V⟯) :
    (C.zeroAnchorTransposed D hD).bracket X Y = C.mul X (D Y) - C.mul Y (D X) := (rfl)

/-- The multiplication of `C.zeroAnchorTransposed D hD` coincides with `C.mul`. -/
@[simp] theorem CommAssocAlgebroid.zeroAnchorTransposed_mul (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D)
    (X Y : Cₛ^∞⟮I; F, V⟯) : (C.zeroAnchorTransposed D hD).mul X Y = C.mul X Y := (rfl)

/-- Every `F`-algebroid constructed by `CommAssocAlgebroid.zeroAnchorTransposed` is transposed. -/
theorem CommAssocAlgebroid.zeroAnchorTransposed_isTransposed (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D) :
    (C.zeroAnchorTransposed D hD).IsTransposed := FAlgebroid.ofTransposed_isTransposed _ _ _

/-- In `C.zeroAnchorTransposed D hD` with identity section `e`, bracketing with `e` recovers
`D`. -/
theorem CommAssocAlgebroid.zeroAnchorTransposed_bracket_identity (C : CommAssocAlgebroid I F V)
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯) (hD : C.IsSectionDerivation D)
    {e : Cₛ^∞⟮I; F, V⟯} (he : C.IsIdentitySection e) (Y : Cₛ^∞⟮I; F, V⟯) :
    (C.zeroAnchorTransposed D hD).bracket e Y = D Y := by
  rw [zeroAnchorTransposed_bracket, he.mul_left, hD.map_identity he, map_zero, sub_zero]

namespace FAlgebroid
/-- For a zero-anchor `F`-algebroid `A` and section `e`, `Y ↦ [e, Y]` is `C^∞(M, ℝ)`-linear. -/
def derivationAtIdentity (A : FAlgebroid I F V) (e : Cₛ^∞⟮I; F, V⟯)
    (hρ : A.anchor = 0) : Cₛ^∞⟮I; F, V⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F, V⟯ where
  toFun Y := A.bracket e Y
  map_add' := map_add (A.bracket e)
  map_smul' f Y := by
    rw [RingHom.id_apply, A.bracket_smul_right]
    have h0 : A.anchorDeriv e f = 0 := by ext x; simp [LieAlgebroid.anchorDeriv_apply, hρ]
    rw [h0, zero_smul, add_zero]

/-- Evaluation formula for `FAlgebroid.derivationAtIdentity`. -/
@[simp] theorem derivationAtIdentity_apply (A : FAlgebroid I F V) (e : Cₛ^∞⟮I; F, V⟯)
    (hρ : A.anchor = 0) (Y : Cₛ^∞⟮I; F, V⟯) :
    A.derivationAtIdentity e hρ Y = A.bracket e Y := (rfl)

private theorem bracket_identity_laws {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (X Y : Cₛ^∞⟮I; F, V⟯) :
    A.bracket e (A.mul X Y) = A.mul X (A.bracket e Y) + A.mul Y (A.bracket e X) ∧
      A.bracket X Y = A.mul X (A.bracket e Y) - A.mul Y (A.bracket e X) := by
  have h1 := hA e Y X; have h2 := hA e X Y
  rw [he.mul_right X] at h1; rw [he.mul_right Y, A.mul_comm Y X, A.bracket_swap Y X] at h2
  exact ⟨smul_right_injective (Cₛ^∞⟮I; F, V⟯) (by norm_num : (2 : ℝ) ≠ 0)
      (by linear_combination (norm := module) -(h1 + h2)),
    smul_right_injective (Cₛ^∞⟮I; F, V⟯) (by norm_num : (2 : ℝ) ≠ 0)
      (by linear_combination (norm := module) -(h1 - h2))⟩

/-- In any unital transposed `F`-algebroid with identity section `e` (with no zero-anchor
assumption), bracketing with `e` acts as a derivation of the section product:
`[e, X · Y] = X · [e, Y] + Y · [e, X]`. -/
theorem IsTransposed.bracket_identity_mul {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (X Y : Cₛ^∞⟮I; F, V⟯) :
    A.bracket e (A.mul X Y) = A.mul X (A.bracket e Y) + A.mul Y (A.bracket e X) :=
  (A.bracket_identity_laws hA he X Y).1

/-- In any unital transposed `F`-algebroid with identity section `e` (with no zero-anchor
assumption), the Lie bracket is determined by `[e, -]` via
`[X, Y] = X · [e, Y] - Y · [e, X]`. -/
theorem IsTransposed.bracket_eq_of_isIdentitySection {A : FAlgebroid I F V} (hA : A.IsTransposed)
    {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (X Y : Cₛ^∞⟮I; F, V⟯) :
    A.bracket X Y = A.mul X (A.bracket e Y) - A.mul Y (A.bracket e X) :=
  (A.bracket_identity_laws hA he X Y).2

/-- Converse zero-anchor classification (derivation property): in a unital zero-anchor transposed
`F`-algebroid `A` with identity `e`, `A.derivationAtIdentity e hρ` is a section derivation. -/
theorem isSectionDerivation_derivationAtIdentity {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (hρ : A.anchor = 0) :
    A.toCommAssocAlgebroid.IsSectionDerivation (A.derivationAtIdentity e hρ) := fun X Y ↦
  hA.bracket_identity_mul he X Y

/-- Converse zero-anchor classification (reconstruction): every unital zero-anchor transposed
`F`-algebroid equals `zeroAnchorTransposed` of `A.derivationAtIdentity e hρ`. -/
theorem eq_zeroAnchorTransposed_derivationAtIdentity {A : FAlgebroid I F V}
    (hA : A.IsTransposed) {e : Cₛ^∞⟮I; F, V⟯} (he : A.IsIdentitySection e) (hρ : A.anchor = 0) :
    A = A.toCommAssocAlgebroid.zeroAnchorTransposed (A.derivationAtIdentity e hρ)
      (A.isSectionDerivation_derivationAtIdentity hA he hρ) := by
  have hLie : A.toLieAlgebroid =
      (A.toCommAssocAlgebroid.zeroAnchorTransposed (A.derivationAtIdentity e hρ)
        (A.isSectionDerivation_derivationAtIdentity hA he hρ)).toLieAlgebroid :=
    LieAlgebroid.ext hρ (LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦
      hA.bracket_eq_of_isIdentitySection he X Y)
  cases A; dsimp at hLie ⊢; congr 1

section DerivationBundleHom
variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V I]
/-- On a finite-rank smooth vector bundle over a finite-dimensional Hausdorff manifold, the
derivation `Y ↦ [e, Y]` of a zero-anchor `F`-algebroid is represented by a smooth bundle
endomorphism in `Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯`. -/
def derivationAtIdentityBundleHom (A : FAlgebroid I F V) (e : Cₛ^∞⟮I; F, V⟯)
    (hρ : A.anchor = 0) : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯ :=
  CommAssocAlgebroid.sectionEndoToBundleHom (A.derivationAtIdentity e hρ)

/-- Pointwise evaluation of `A.derivationAtIdentityBundleHom e hρ` recovers `[e, Y]`. -/
@[simp] theorem derivationAtIdentityBundleHom_apply (A : FAlgebroid I F V)
    (e : Cₛ^∞⟮I; F, V⟯) (hρ : A.anchor = 0) (Y : Cₛ^∞⟮I; F, V⟯) (x : M) :
    A.derivationAtIdentityBundleHom e hρ x (Y x) = A.bracket e Y x :=
  CommAssocAlgebroid.sectionEndoToBundleHom_apply (A.derivationAtIdentity e hρ) Y x

/-- Uniqueness of the smooth bundle endomorphism representing `Y ↦ [e, Y]`. -/
theorem derivationAtIdentityBundleHom_unique (A : FAlgebroid I F V)
    (e : Cₛ^∞⟮I; F, V⟯) (hρ : A.anchor = 0)
    (Φ : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯)
    (hΦ : ∀ (Y : Cₛ^∞⟮I; F, V⟯) (x : M), Φ x (Y x) = A.bracket e Y x) :
    Φ = A.derivationAtIdentityBundleHom e hρ := by
  ext x v
  rw [← CommAssocAlgebroid.liftSectionAt_apply (I := I) (F := F) (V := V) x v,
    hΦ, A.derivationAtIdentityBundleHom_apply]
end DerivationBundleHom

/-- Any commutative associative algebroid becomes a transposed `F`-algebroid with zero bracket. -/
def ofZeroBracket (C : CommAssocAlgebroid I F V) : FAlgebroid I F V :=
  ofTransposed (LieAlgebroid.abelian I F V) C fun _ _ _ ↦ by
    have h0 (u v : Cₛ^∞⟮I; F, V⟯) : (LieAlgebroid.abelian I F V).bracket u v = 0 := by ext x; simp
    simp [h0]

/-- The underlying Lie algebroid of `FAlgebroid.ofZeroBracket C` is `LieAlgebroid.abelian`. -/
@[simp] theorem ofZeroBracket_toLieAlgebroid (C : CommAssocAlgebroid I F V) :
    (ofZeroBracket C).toLieAlgebroid = LieAlgebroid.abelian I F V := (rfl)

/-- The underlying commutative associative algebroid of `FAlgebroid.ofZeroBracket C` is `C`. -/
@[simp] theorem ofZeroBracket_toCommAssocAlgebroid (C : CommAssocAlgebroid I F V) :
    (ofZeroBracket C).toCommAssocAlgebroid = C := (rfl)

/-- `FAlgebroid.ofZeroBracket C` is always transposed. -/
theorem ofZeroBracket_isTransposed (C : CommAssocAlgebroid I F V) :
    (ofZeroBracket C).IsTransposed := ofTransposed_isTransposed _ _ _

/-- Any Lie algebroid becomes a transposed `F`-algebroid with zero multiplication. -/
def ofZeroMul (L : LieAlgebroid I F V) : FAlgebroid I F V :=
  ofTransposed L (CommAssocAlgebroid.zero I F V) fun _ _ _ ↦ by simp

/-- The underlying Lie algebroid of `FAlgebroid.ofZeroMul L` is `L`. -/
@[simp] theorem ofZeroMul_toLieAlgebroid (L : LieAlgebroid I F V) :
    (ofZeroMul L).toLieAlgebroid = L := (rfl)

/-- The underlying commutative associative algebroid of `FAlgebroid.ofZeroMul L` is zero. -/
@[simp] theorem ofZeroMul_toCommAssocAlgebroid (L : LieAlgebroid I F V) :
    (ofZeroMul L).toCommAssocAlgebroid = CommAssocAlgebroid.zero I F V := (rfl)

/-- `FAlgebroid.ofZeroMul L` is always transposed. -/
theorem ofZeroMul_isTransposed (L : LieAlgebroid I F V) :
    (ofZeroMul L).IsTransposed := ofTransposed_isTransposed _ _ _
end FAlgebroid

section FManifoldSection
variable [FiniteDimensional ℝ E]
variable (I M) in
/-- An `F`-manifold structure on `M`: a commutative associative product on smooth vector fields
satisfying the Hertling–Manin relation with `LieAlgebroid.tangent I M`. -/
@[ext] structure FManifold extends CommAssocAlgebroid I E (TangentSpace I : M → Type _) where
  /-- The Hertling–Manin relation for the vector-field product with `LieAlgebroid.tangent I M`. -/
  hertlingManin (X Y Z W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LieAlgebroid.tangent I M).bracket (mul X Y) (mul Z W) -
        mul ((LieAlgebroid.tangent I M).bracket (mul X Y) Z) W -
        mul Z ((LieAlgebroid.tangent I M).bracket (mul X Y) W) =
      mul X ((LieAlgebroid.tangent I M).bracket Y (mul Z W) -
          mul ((LieAlgebroid.tangent I M).bracket Y Z) W -
          mul Z ((LieAlgebroid.tangent I M).bracket Y W)) +
        mul Y ((LieAlgebroid.tangent I M).bracket X (mul Z W) -
          mul ((LieAlgebroid.tangent I M).bracket X Z) W -
          mul Z ((LieAlgebroid.tangent I M).bracket X W))
/-- Extensionality for `FManifold`. -/
add_decl_doc FManifold.ext
/-- Extensionality equivalence for `FManifold`. -/
add_decl_doc FManifold.ext_iff

namespace FManifold
/-- The tangent `F`-algebroid of an `F`-manifold `FM`. -/
def tangentFAlgebroid (FM : FManifold I M) : FAlgebroid I E (TangentSpace I : M → Type _) :=
  ⟨LieAlgebroid.tangent I M, FM.toCommAssocAlgebroid, FM.hertlingManin⟩

/-- The underlying Lie algebroid of `FM.tangentFAlgebroid` is `LieAlgebroid.tangent I M`. -/
@[simp] theorem tangentFAlgebroid_toLieAlgebroid (FM : FManifold I M) :
    FM.tangentFAlgebroid.toLieAlgebroid = LieAlgebroid.tangent I M := (rfl)

/-- The underlying commutative associative algebroid of `FM.tangentFAlgebroid`. -/
@[simp] theorem tangentFAlgebroid_toCommAssocAlgebroid (FM : FManifold I M) :
    FM.tangentFAlgebroid.toCommAssocAlgebroid = FM.toCommAssocAlgebroid := (rfl)
end FManifold
end FManifoldSection
end MainTheory

section FAlgebroidHom
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {V₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]

namespace FAlgebroid
section HomDef
variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
/-- A base-preserving morphism `Φ : A₁ → A₂` between `F`-algebroids over `M`: a Lie algebroid
morphism whose section pushforward also preserves the commutative associative product. -/
@[ext] structure Hom (A₁ : FAlgebroid I F₁ V₁) (A₂ : FAlgebroid I F₂ V₂) extends
    A₁.toLieAlgebroid.Hom A₂.toLieAlgebroid where
  /-- Compatibility with the section multiplication on smooth global sections. -/
  map_mul_apply (a b : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    toBundleHom x (A₁.mul a b x) = A₂.mul (toHom.mapSection a) (toHom.mapSection b) x
/-- Extensionality for `FAlgebroid.Hom`. -/
add_decl_doc Hom.ext
/-- Extensionality equivalence for `FAlgebroid.Hom`. -/
add_decl_doc Hom.ext_iff

namespace Hom
variable {A₁ : FAlgebroid I F₁ V₁} {A₂ : FAlgebroid I F₂ V₂}
/-- Pushforward of smooth sections along a base-preserving `F`-algebroid morphism. -/
def mapSection (Φ : A₁.Hom A₂) : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F₂, V₂⟯ :=
  Φ.toHom.mapSection

/-- Pointwise evaluation formula `(Φ.mapSection a) x = Φ.toBundleHom x (a x)`. -/
@[simp] theorem mapSection_apply (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) (x : M) :
    Φ.mapSection a x = Φ.toBundleHom x (a x) := Φ.toHom.mapSection_apply a x

/-- Section pushforward along an `F`-algebroid morphism preserves section brackets. -/
@[simp] theorem mapSection_bracket (Φ : A₁.Hom A₂) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    Φ.mapSection (A₁.bracket a b) = A₂.bracket (Φ.mapSection a) (Φ.mapSection b) :=
  Φ.toHom.mapSection_bracket a b

/-- Section pushforward along an `F`-algebroid morphism preserves section multiplication. -/
@[simp] theorem mapSection_mul (Φ : A₁.Hom A₂) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    Φ.mapSection (A₁.mul a b) = A₂.mul (Φ.mapSection a) (Φ.mapSection b) := by
  ext x; exact (Φ.mapSection_apply _ x).trans (Φ.map_mul_apply a b x)

/-- Transposedness pulls back along any `F`-algebroid morphism with injective `mapSection`. -/
theorem isTransposed_of_injective (Φ : A₁.Hom A₂) (hinj : Function.Injective Φ.mapSection)
    (hA₂ : A₂.IsTransposed) : A₁.IsTransposed := fun X Y Z ↦ hinj <| by
  rw [LinearMapClass.map_smul_of_tower Φ.mapSection (2 : ℝ), mapSection_mul, mapSection_bracket,
    map_add, mapSection_bracket, mapSection_bracket, mapSection_mul, mapSection_mul]
  exact hA₂ (Φ.mapSection X) (Φ.mapSection Y) (Φ.mapSection Z)
end Hom
end HomDef

section HomId
variable [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
/-- The identity base-preserving morphism on an `F`-algebroid. -/
protected def Hom.id (A : FAlgebroid I F₁ V₁) : A.Hom A :=
  ⟨LieAlgebroid.Hom.id A.toLieAlgebroid, fun _ _ _ ↦ by simp⟩

/-- Fiberwise evaluation of `FAlgebroid.Hom.id`. -/
@[simp] theorem Hom.id_toBundleHom_apply (A : FAlgebroid I F₁ V₁) (x : M) (v : V₁ x) :
    (Hom.id A).toBundleHom x v = v := LieAlgebroid.Hom.id_toBundleHom_apply A.toLieAlgebroid x v

/-- Section pushforward along `FAlgebroid.Hom.id` is the identity. -/
@[simp] theorem Hom.id_mapSection (A : FAlgebroid I F₁ V₁) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    (Hom.id A).mapSection a = a := by ext x; simp
end HomId

section HomComp
variable [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  {A₁ : FAlgebroid I F₁ V₁} {A₂ : FAlgebroid I F₂ V₂} {A₃ : FAlgebroid I F₃ V₃}
/-- Composition of base-preserving `F`-algebroid morphisms. -/
protected def Hom.comp (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) : A₁.Hom A₃ where
  toHom := Ψ.toHom.comp Φ.toHom
  map_mul_apply a b x := by
    rw [LieAlgebroid.Hom.comp_toBundleHom_apply, LieAlgebroid.Hom.comp_mapSection,
      LieAlgebroid.Hom.comp_mapSection, ← Φ.mapSection_apply, Φ.mapSection_mul]
    exact Ψ.map_mul_apply (Φ.mapSection a) (Φ.mapSection b) x

/-- Fiberwise evaluation of `Ψ.comp Φ` for `F`-algebroid morphisms. -/
@[simp] theorem Hom.comp_toBundleHom_apply (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) (x : M) (v : V₁ x) :
    (Ψ.comp Φ).toBundleHom x v = Ψ.toBundleHom x (Φ.toBundleHom x v) :=
  LieAlgebroid.Hom.comp_toBundleHom_apply Ψ.toHom Φ.toHom x v

/-- Section pushforward along `Ψ.comp Φ` is the composition of the individual pushforwards. -/
@[simp] theorem Hom.comp_mapSection (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    (Ψ.comp Φ).mapSection a = Ψ.mapSection (Φ.mapSection a) := by ext x; simp
end HomComp

/-- Left identity law for composition of base-preserving `F`-algebroid morphisms. -/
@[simp] theorem Hom.id_comp [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    {A₁ : FAlgebroid I F₁ V₁} {A₂ : FAlgebroid I F₂ V₂} (Φ : A₁.Hom A₂) :
    (Hom.id A₂).comp Φ = Φ := by ext x v; simp

/-- Right identity law for composition of base-preserving `F`-algebroid morphisms. -/
@[simp] theorem Hom.comp_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    {A₁ : FAlgebroid I F₁ V₁} {A₂ : FAlgebroid I F₂ V₂} (Φ : A₁.Hom A₂) :
    Φ.comp (Hom.id A₁) = Φ := by ext x v; simp

/-- Associativity of composition of base-preserving `F`-algebroid morphisms. -/
theorem Hom.comp_assoc {F₄ : Type*} [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] {V₄ : M → Type*}
    [TopologicalSpace (TotalSpace F₄ V₄)] [∀ x, AddCommGroup (V₄ x)] [∀ x, Module ℝ (V₄ x)]
    [∀ x, TopologicalSpace (V₄ x)] [FiberBundle F₄ V₄] [VectorBundle ℝ F₄ V₄]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
    [∀ x, IsTopologicalAddGroup (V₄ x)] [∀ x, ContinuousSMul ℝ (V₄ x)]
    {A₁ : FAlgebroid I F₁ V₁} {A₂ : FAlgebroid I F₂ V₂} {A₃ : FAlgebroid I F₃ V₃}
    {A₄ : FAlgebroid I F₄ V₄} (Ξ : A₃.Hom A₄) (Ψ : A₂.Hom A₃) (Φ : A₁.Hom A₂) :
    (Ξ.comp Ψ).comp Φ = Ξ.comp (Ψ.comp Φ) := by ext x v; simp
end FAlgebroid
end FAlgebroidHom

section Witnesses
private def mkTrivialSection (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  ⟨fun x ↦ (u x, v x), fun x ↦ by
    rw [Bundle.contMDiffAt_section_iff]
    exact (contMDiff_iff_contDiff.2 (hu.prodMk hv)).contMDiffAt⟩

@[simp] private theorem mkTrivialSection_apply (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) : mkTrivialSection u v hu hv x = (u x, v x) := (rfl)

private theorem contDiff_of_trivialSection
    (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).1) ∧ ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).2) := by
  have hfun : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x ↦ (X x : ℝ × ℝ)) := fun x ↦
    (Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, ℝ)) (F := ℝ × ℝ)
      (E := Bundle.Trivial ℝ (ℝ × ℝ)) x).1 (X.contMDiff x)
  exact ⟨(contMDiff_iff_contDiff.1 hfun).fst, (contMDiff_iff_contDiff.1 hfun).snd⟩

private theorem contDiff_fst_of_section (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).1) := (contDiff_of_trivialSection X).1

private theorem contDiff_snd_of_section (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (X x).2) := (contDiff_of_trivialSection X).2

private theorem contDiff_deriv_top {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (deriv u) := hu.deriv'

private def mkPointwiseCommAssoc (op : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (hcomm : ∀ p q, op p q = op q p) (hassoc : ∀ p q r, op (op p q) r = op p (op q r))
    (hcd1 : ∀ X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯,
      ContDiff ℝ ∞ (fun x ↦ (op (X x) (Y x)).1))
    (hcd2 : ∀ X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯,
      ContDiff ℝ ∞ (fun x ↦ (op (X x) (Y x)).2)) :
    CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) where
  mul := LinearMap.mk₂ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ (fun X Y ↦ mkTrivialSection _ _ (hcd1 X Y) (hcd2 X Y))
    (fun _ _ _ ↦ by ext x <;> simp [map_add])
    (fun f X Y ↦ by
      ext x <;> simp only [mkTrivialSection_apply, ContMDiffSection.smul_apply] <;>
        exact congrArg _ (LinearMap.map_smul₂ op (f x) (X x) (Y x)))
    (fun _ _ _ ↦ by ext x <;> simp [map_add])
    (fun f X Y ↦ by
      ext x <;> simp only [mkTrivialSection_apply, ContMDiffSection.smul_apply] <;>
        exact congrArg _ ((op (X x)).map_smul (f x) (Y x)))
  mul_comm X Y := by ext x <;> exact congrArg _ (hcomm (X x) (Y x))
  mul_assoc X Y Z := by ext x <;> exact congrArg _ (hassoc (X x) (Y x) (Z x))

/-- Dual-number commutative associative algebroid on the trivial rank-2 bundle over `ℝ`, with
fiberwise product `(a, b) * (c, d) = (a * c, a * d + b * c)`. -/
def FAlgebroid.dualNumberCommAssocAlgebroid :
    CommAssocAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
  mkPointwiseCommAssoc
    (LinearMap.mk₂ ℝ (fun p q ↦ (p.1 * q.1, p.1 * q.2 + p.2 * q.1))
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring))
    (fun _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun X Y ↦ (contDiff_fst_of_section X).mul (contDiff_fst_of_section Y))
    (fun X Y ↦ ((contDiff_fst_of_section X).mul (contDiff_snd_of_section Y)).add
      ((contDiff_snd_of_section X).mul (contDiff_fst_of_section Y)))

/-- Pointwise evaluation of multiplication in `FAlgebroid.dualNumberCommAssocAlgebroid`. -/
@[simp] theorem FAlgebroid.dualNumberCommAssocAlgebroid_mul_apply
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) (x : ℝ) :
    dualNumberCommAssocAlgebroid.mul X Y x =
      ((X x).1 * (Y x).1, (X x).1 * (Y x).2 + (X x).2 * (Y x).1) := (rfl)

/-- The constant identity section `(1, 0)` of `FAlgebroid.dualNumberCommAssocAlgebroid`. -/
def FAlgebroid.dualNumberIdentity : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  mkTrivialSection (fun _ ↦ 1) (fun _ ↦ 0) contDiff_const contDiff_const

/-- Pointwise evaluation of `FAlgebroid.dualNumberIdentity`. -/
@[simp] theorem FAlgebroid.dualNumberIdentity_apply (x : ℝ) :
    dualNumberIdentity x = (1, 0) := (rfl)

/-- `(1, 0)` is an identity section of `FAlgebroid.dualNumberCommAssocAlgebroid`. -/
theorem FAlgebroid.dualNumberIdentity_isIdentity :
    dualNumberCommAssocAlgebroid.IsIdentitySection dualNumberIdentity := fun _ ↦ by
  ext x <;> simp [dualNumberCommAssocAlgebroid, mkPointwiseCommAssoc, dualNumberIdentity]

/-- The `C^∞(ℝ, ℝ)`-linear derivation `(a, b) ↦ (0, b)` on the dual-number algebroid over `ℝ`. -/
def FAlgebroid.dualNumberDerivation :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯]
      Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  ⟨⟨fun X ↦ mkTrivialSection (fun _ ↦ 0) (fun x ↦ (X x).2) contDiff_const
      (contDiff_snd_of_section X), fun _ _ ↦ by ext x <;> simp⟩, fun _ _ ↦ by ext x <;> simp⟩

/-- Pointwise evaluation of `FAlgebroid.dualNumberDerivation`. -/
@[simp] theorem FAlgebroid.dualNumberDerivation_apply
    (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) (x : ℝ) :
    dualNumberDerivation X x = (0, (X x).2) := (rfl)

/-- `FAlgebroid.dualNumberDerivation` is a section derivation of the dual-number algebroid. -/
theorem FAlgebroid.dualNumberDerivation_isSectionDerivation :
    dualNumberCommAssocAlgebroid.IsSectionDerivation dualNumberDerivation := fun _ _ ↦ by
  ext x
  · simp [dualNumberCommAssocAlgebroid, mkPointwiseCommAssoc, dualNumberDerivation]
  · simp only [dualNumberCommAssocAlgebroid, mkPointwiseCommAssoc, LinearMap.mk₂_apply,
      dualNumberDerivation, LinearMap.coe_mk, AddHom.coe_mk, mkTrivialSection_apply,
      ContMDiffSection.coe_add, Pi.add_apply, Prod.snd_add]; ring

/-- Positive nontrivial witness: a unital zero-anchor transposed `F`-algebroid on the trivial
rank-2 bundle over `ℝ` with nonvanishing Lie bracket. -/
def FAlgebroid.dualNumberTransposedFAlgebroid :
    FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) :=
  dualNumberCommAssocAlgebroid.zeroAnchorTransposed dualNumberDerivation
    dualNumberDerivation_isSectionDerivation

/-- The underlying commutative associative algebroid of `dualNumberTransposedFAlgebroid`. -/
@[simp] theorem FAlgebroid.dualNumberTransposedFAlgebroid_toCommAssocAlgebroid :
    dualNumberTransposedFAlgebroid.toCommAssocAlgebroid = dualNumberCommAssocAlgebroid := (rfl)

/-- The anchor of `FAlgebroid.dualNumberTransposedFAlgebroid` is zero. -/
@[simp] theorem FAlgebroid.dualNumberTransposedFAlgebroid_anchor :
    dualNumberTransposedFAlgebroid.anchor = 0 := (rfl)

/-- The Lie bracket of `FAlgebroid.dualNumberTransposedFAlgebroid`. -/
@[simp] theorem FAlgebroid.dualNumberTransposedFAlgebroid_bracket
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) :
    dualNumberTransposedFAlgebroid.bracket X Y =
      dualNumberCommAssocAlgebroid.mul X (dualNumberDerivation Y) -
        dualNumberCommAssocAlgebroid.mul Y (dualNumberDerivation X) := (rfl)

/-- `FAlgebroid.dualNumberTransposedFAlgebroid` is transposed. -/
theorem FAlgebroid.dualNumberTransposedFAlgebroid_isTransposed :
    dualNumberTransposedFAlgebroid.IsTransposed :=
  dualNumberCommAssocAlgebroid.zeroAnchorTransposed_isTransposed _ _

/-- `FAlgebroid.dualNumberTransposedFAlgebroid` has a nonvanishing Lie bracket. -/
theorem FAlgebroid.dualNumberTransposedFAlgebroid_bracket_ne_zero :
    dualNumberTransposedFAlgebroid.bracket ≠ 0 := fun h0 ↦ by
  let Y := mkTrivialSection (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const
  have hXY : (dualNumberTransposedFAlgebroid.bracket dualNumberIdentity Y (0 : ℝ)).2 = 0 := by
    rw [h0]; rfl
  simp [dualNumberTransposedFAlgebroid, dualNumberCommAssocAlgebroid, mkPointwiseCommAssoc,
    dualNumberDerivation, dualNumberIdentity, Y] at hXY

private theorem deriv_add_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    deriv (fun t ↦ u t + v t) x = deriv u x + deriv v x :=
  deriv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)

private theorem deriv_mul_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    deriv (fun t ↦ u t * v t) x = deriv u x * v x + u x * deriv v x :=
  deriv_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)

/-- Negative separation witness: a unital `F`-algebroid on the trivial rank-2 bundle over `ℝ`
with coordinatewise product `(u₁, v₁) * (u₂, v₂) = (u₁ * u₂, v₁ * v₂)`, anchor `(u, v) ↦ u • ∂_x`,
and bracket `[(u₁, v₁), (u₂, v₂)] = (u₁ u₂' - u₂ u₁', u₁ v₂' - u₂ v₁')` that is NOT transposed. -/
def FAlgebroid.prodNonTransposedFAlgebroid :
    FAlgebroid 𝓘(ℝ, ℝ) (ℝ × ℝ) (Bundle.Trivial ℝ (ℝ × ℝ)) where
  toCommAssocAlgebroid := mkPointwiseCommAssoc
    (LinearMap.mk₂ ℝ (fun p q ↦ (p.1 * q.1, p.2 * q.2))
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring))
    (fun _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
    (fun X Y ↦ (contDiff_fst_of_section X).mul (contDiff_fst_of_section Y))
    (fun X Y ↦ (contDiff_snd_of_section X).mul (contDiff_snd_of_section Y))
  anchor :=
    let anchorMap : ∀ x : ℝ, Bundle.Trivial ℝ (ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)
    ⟨anchorMap, (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℝ)) (F := ℝ × ℝ)
      (V := Bundle.Trivial ℝ (ℝ × ℝ)) (G := ℝ) (W := TangentSpace 𝓘(ℝ, ℝ)) anchorMap).2 fun s hs ↦
      contMDiff_vectorSpace_iff_contDiff.2 (contDiff_fst_of_section ⟨s, hs⟩)⟩
  bracket := LinearMap.mk₂ ℝ
    (fun X Y ↦ mkTrivialSection
      (fun x ↦ (X x).1 * deriv (fun t ↦ (Y t).1) x - (Y x).1 * deriv (fun t ↦ (X t).1) x)
      (fun x ↦ (X x).1 * deriv (fun t ↦ (Y t).2) x - (Y x).1 * deriv (fun t ↦ (X t).2) x)
      (((contDiff_fst_of_section X).mul (contDiff_deriv_top (contDiff_fst_of_section Y))).sub
        ((contDiff_fst_of_section Y).mul (contDiff_deriv_top (contDiff_fst_of_section X))))
      (((contDiff_fst_of_section X).mul (contDiff_deriv_top (contDiff_snd_of_section Y))).sub
        ((contDiff_fst_of_section Y).mul (contDiff_deriv_top (contDiff_snd_of_section X)))))
    (fun X₁ X₂ _ ↦ by
      ext x <;> simp only [mkTrivialSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
        Prod.fst_add, Prod.snd_add, deriv_add_of_contDiff (contDiff_fst_of_section X₁)
          (contDiff_fst_of_section X₂), deriv_add_of_contDiff (contDiff_snd_of_section X₁)
          (contDiff_snd_of_section X₂)] <;> ring)
    (fun _ _ _ ↦ by ext x <;> simp [deriv_const_mul_field] <;> ring)
    (fun _ Y₁ Y₂ ↦ by
      ext x <;> simp only [mkTrivialSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
        Prod.fst_add, Prod.snd_add, deriv_add_of_contDiff (contDiff_fst_of_section Y₁)
          (contDiff_fst_of_section Y₂), deriv_add_of_contDiff (contDiff_snd_of_section Y₁)
          (contDiff_snd_of_section Y₂)] <;> ring)
    (fun _ _ _ ↦ by ext x <;> simp [deriv_const_mul_field] <;> ring)
  bracket_self _ := by ext x <;> simp
  bracket_bracket X Y Z := by
    have hd2 {u v w₁ w₂ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
        (hw₁ : ContDiff ℝ ∞ w₁) (hw₂ : ContDiff ℝ ∞ w₂) (x : ℝ) :
        deriv (fun t ↦ u t * deriv w₂ t - v t * deriv w₁ t) x =
          deriv u x * deriv w₂ x + u x * deriv (deriv w₂) x -
            (deriv v x * deriv w₁ x + v x * deriv (deriv w₁) x) := by
      rw [show (fun t ↦ u t * deriv w₂ t - v t * deriv w₁ t) =
          (fun t ↦ u t * deriv w₂ t) - (fun t ↦ v t * deriv w₁ t) from rfl,
        deriv_sub ((hu.mul (contDiff_deriv_top hw₂)).differentiable (by simp) x)
          ((hv.mul (contDiff_deriv_top hw₁)).differentiable (by simp) x),
        deriv_mul_of_contDiff hu (contDiff_deriv_top hw₂),
        deriv_mul_of_contDiff hv (contDiff_deriv_top hw₁)]
    have hX1 := contDiff_fst_of_section X; have hY1 := contDiff_fst_of_section Y
    have hZ1 := contDiff_fst_of_section Z; have hX2 := contDiff_snd_of_section X
    have hY2 := contDiff_snd_of_section Y; have hZ2 := contDiff_snd_of_section Z
    ext x <;> simp only [LinearMap.mk₂_apply, mkTrivialSection_apply, ContMDiffSection.coe_add,
      Pi.add_apply, Prod.fst_add, Prod.snd_add]
    · rw [hd2 hY1 hZ1 hY1 hZ1 x, hd2 hX1 hY1 hX1 hY1 x, hd2 hX1 hZ1 hX1 hZ1 x]; ring
    · rw [hd2 hY1 hZ1 hY2 hZ2 x, hd2 hX1 hY1 hX2 hY2 x, hd2 hX1 hZ1 hX2 hZ2 x]; ring
  bracket_smul_apply X Y f x := by
    have hf := contMDiff_iff_contDiff.1 f.contMDiff
    have hmvf : mvfderiv 𝓘(ℝ, ℝ) f x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (X x).1) =
        (X x).1 * deriv f x := by rw [mvfderiv_eq_fderiv]; simp [mul_comm]
    ext <;> simp only [LinearMap.mk₂_apply, ContMDiffSection.smul_apply, mkTrivialSection_apply,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> dsimp
    · rw [hmvf, deriv_mul_of_contDiff hf (contDiff_fst_of_section Y)]; ring
    · rw [hmvf, deriv_mul_of_contDiff hf (contDiff_snd_of_section Y)]; ring
  hertlingManin X Y Z W := by
    ext x <;> simp only [mkPointwiseCommAssoc, LinearMap.mk₂_apply, mkTrivialSection_apply,
      ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_add, Pi.add_apply, Prod.fst_sub,
      Prod.fst_add, Prod.snd_sub, Prod.snd_add,
      deriv_mul_of_contDiff (contDiff_fst_of_section X) (contDiff_fst_of_section Y),
      deriv_mul_of_contDiff (contDiff_fst_of_section Z) (contDiff_fst_of_section W),
      deriv_mul_of_contDiff (contDiff_snd_of_section X) (contDiff_snd_of_section Y),
      deriv_mul_of_contDiff (contDiff_snd_of_section Z) (contDiff_snd_of_section W)] <;> ring

/-- Pointwise evaluation of multiplication in `FAlgebroid.prodNonTransposedFAlgebroid`. -/
@[simp] theorem FAlgebroid.prodNonTransposedFAlgebroid_mul_apply
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) (x : ℝ) :
    prodNonTransposedFAlgebroid.mul X Y x = ((X x).1 * (Y x).1, (X x).2 * (Y x).2) := (rfl)

/-- Pointwise evaluation of the anchor of `FAlgebroid.prodNonTransposedFAlgebroid`. -/
@[simp] theorem FAlgebroid.prodNonTransposedFAlgebroid_anchor_apply (x : ℝ)
    (v : Bundle.Trivial ℝ (ℝ × ℝ) x) :
    prodNonTransposedFAlgebroid.anchor x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v.1 := (rfl)

/-- Pointwise evaluation of the Lie bracket of `FAlgebroid.prodNonTransposedFAlgebroid`. -/
@[simp] theorem FAlgebroid.prodNonTransposedFAlgebroid_bracket_apply
    (X Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯) (x : ℝ) :
    prodNonTransposedFAlgebroid.bracket X Y x =
      ((X x).1 * deriv (fun t ↦ (Y t).1) x - (Y x).1 * deriv (fun t ↦ (X t).1) x,
       (X x).1 * deriv (fun t ↦ (Y t).2) x - (Y x).1 * deriv (fun t ↦ (X t).2) x) := (rfl)

/-- The constant identity section `(1, 1)` of `FAlgebroid.prodNonTransposedFAlgebroid`. -/
def FAlgebroid.prodNonTransposedIdentity : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ :=
  mkTrivialSection (fun _ ↦ 1) (fun _ ↦ 1) contDiff_const contDiff_const

/-- Pointwise evaluation of `FAlgebroid.prodNonTransposedIdentity`. -/
@[simp] theorem FAlgebroid.prodNonTransposedIdentity_apply (x : ℝ) :
    prodNonTransposedIdentity x = (1, 1) := (rfl)

/-- `(1, 1)` is an identity section of `FAlgebroid.prodNonTransposedFAlgebroid`. -/
theorem FAlgebroid.prodNonTransposedIdentity_isIdentity :
    prodNonTransposedFAlgebroid.IsIdentitySection prodNonTransposedIdentity := fun _ ↦ by
  ext x <;> simp [prodNonTransposedFAlgebroid, mkPointwiseCommAssoc, prodNonTransposedIdentity]

/-- `FAlgebroid.prodNonTransposedFAlgebroid` is a unital `F`-algebroid that is not transposed. -/
theorem FAlgebroid.not_isTransposed_prodNonTransposedFAlgebroid :
    ¬ prodNonTransposedFAlgebroid.IsTransposed := fun hT ↦ by
  let X := mkTrivialSection (fun _ ↦ 1) (fun _ ↦ 0) contDiff_const contDiff_const
  let Y := mkTrivialSection (fun _ ↦ 0) (fun x ↦ x) contDiff_const contDiff_id
  let Z := mkTrivialSection (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const
  have h := congrArg (fun s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ × ℝ, Bundle.Trivial ℝ (ℝ × ℝ)⟯ ↦ (s 0).2) (hT X Y Z)
  simp [prodNonTransposedFAlgebroid, mkPointwiseCommAssoc, X, Y, Z] at h

end Witnesses
end PaperLib.Manifold

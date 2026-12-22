/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.FAlgebroid.Deformation
public import PaperLib.Geometry.Lie.ComplexProduct
public import PaperLib.LinearAlgebra.End.Cyclic

import PaperLib.Geometry.Manifold.FAlgebroid.Classification
public import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Eventual Identities, David–Strachan Duality, Euler Sections, and Regularity

Coordinate-free theory of iterated section powers, Manin eventual identities and the
David–Strachan characterization theorem, dual `F`-algebroids and `F`-manifolds, the
corrected-derivation characterization and algebraic/Lie closure of pseudoeventual identities,
universal Nijenhuis torsion and power-bracket identities, Euler sections/vector fields, and
pointwise/generic regularity on smooth bundles and manifolds.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Manifold.CommAssocAlgebroid.powSection`,
  `PaperLib.Manifold.CommAssocAlgebroid.mulEnd`,
  `PaperLib.Manifold.CommAssocAlgebroid.SatisfiesHertlingManin`,
  `PaperLib.Manifold.CommAssocAlgebroid.toFAlgebroid`: iterated section powers, multiplication
  endomorphisms, and Hertling–Manin compatibility.
* `PaperLib.Manifold.FAlgebroid.IsManinEventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.twistDefect`,
  `PaperLib.Manifold.FAlgebroid.dualFAlgebroid`,
  `PaperLib.Manifold.FManifold.IsPseudoeventualIdentity`,
  `PaperLib.Manifold.FManifold.IsEventualIdentity`,
  `PaperLib.Manifold.FManifold.IsManinEventualIdentity`,
  `PaperLib.Manifold.FManifold.dualFManifold`: Manin eventual identities and dual `F`-algebroids
  and `F`-manifolds.
* `PaperLib.Manifold.FAlgebroid.corrDeriv`: corrected `ℝ`-linear derivation operator attached to a
  section relative to a reference section.
* `PaperLib.Manifold.FAlgebroid.IsEulerSection`,
  `PaperLib.Manifold.FManifold.IsEulerField`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsRegularAt`,
  `PaperLib.Manifold.FManifold.IsRegularAt`,
  `PaperLib.Manifold.FManifold.IsRegular`,
  `PaperLib.Manifold.FManifold.IsGenericallyRegular`: Euler sections/vector fields and pointwise,
  everywhere, and generic regularity.
* `PaperLib.Manifold.JordanFManifold.jordanPlane`,
  `PaperLib.Manifold.JordanFManifold.jordanPlaneIdentity`,
  `PaperLib.Manifold.JordanFManifold.jordanPlaneEuler`,
  `PaperLib.Manifold.JordanFManifold.jordanPlaneNonPseudoeventual`: canonical rank-2 non-transposed
  Jordan-block `F`-manifold benchmark on `ℝ × ℝ`.

## Main results

* `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.inv_unique`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.twist_mul_powSection`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.twist_powSection_mul`: uniqueness of
  inverses and twisted Krylov power laws.
* `PaperLib.Manifold.FAlgebroid.twistDefect_eq`,
  `PaperLib.Manifold.FAlgebroid.twistDefect_twist_mul_sub`,
  `PaperLib.Manifold.FAlgebroid.isPseudoeventualIdentity_inv_iff`,
  `PaperLib.Manifold.FAlgebroid.hertlingManin_twist_iff_isPseudoeventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.isManinEventualIdentity_iff_isEventualIdentity`,
  `PaperLib.Manifold.FManifold.isManinEventualIdentity_iff_isEventualIdentity`: David–Strachan
  characterization theorem for `F`-algebroids and `F`-manifolds.
* `PaperLib.Manifold.FAlgebroid.isPseudoeventualIdentity_iff_corrDeriv_mul`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.mul`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.powSection`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.bracket`: corrected-derivation
  characterization and algebraic/Lie subalgebra closure of pseudoeventual identities.
* `PaperLib.Manifold.FAlgebroid.nijenhuisTorsion_mulEnd_apply`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.nijenhuisTorsion_mulEnd_eq_zero`,
  `PaperLib.LinearMap.bracket_pow_apply_of_nijenhuisTorsion_eq_zero`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.bracket_mul_powSection_right`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.bracket_mul_powSection`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.bracket_krylov_mul_powSection`,
  `PaperLib.Manifold.FAlgebroid.IsPseudoeventualIdentity.bracket_krylov_mul_powSection_eq_zero`:
  universal Nijenhuis torsion identity and power-bracket formulas.
* `PaperLib.Manifold.FAlgebroid.IsEulerSection.bracket_identity`,
  `PaperLib.Manifold.FAlgebroid.IsEulerSection.isPseudoeventualIdentity`,
  `PaperLib.Manifold.FAlgebroid.IsEulerSection.isEventualIdentity`,
  `PaperLib.Manifold.CommAssocAlgebroid.isRegularAt_iff_minpoly_eq_charpoly`,
  `PaperLib.Manifold.CommAssocAlgebroid.IsIdentitySection.isRegularAt_iff_isCyclicVector`,
  `PaperLib.Manifold.FManifold.IsRegular.isGenericallyRegular`,
  `PaperLib.Manifold.JordanFManifold.jordanPlane_isRegularAt_iff`: Euler sections, unit
  cyclic-vector regularity equivalence, and rank-2 Jordan benchmark properties.

## References

* Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, American Mathematical
  Society, 1999, doi:10.1090/coll/047.
* L. David and I. A. B. Strachan, *Dubrovin's duality for F-manifolds with eventual identities*,
  Adv. Math. (2010), doi:10.1016/j.aim.2010.11.006.
* A. Arsie and P. Lorenzoni, *F-Manifolds with Eventual Identities, Bidifferential Calculus and
  Twisted Lenard-Magri Chains*, Internat. Math. Res. Notices (2012), doi:10.1093/imrn/rns172.
* C. Hertling and Y. I. Manin, *Weak Frobenius manifolds*, Internat. Math. Res. Notices (1999),
  doi:10.1155/s1073792899000148.
* C. Hertling, *Frobenius Manifolds and Moduli Spaces for Singularities*, Cambridge University
  Press, 2002, doi:10.1017/cbo9780511543104.
* L. David and C. Hertling, *Regular F-manifolds: initial conditions and Frobenius metrics*,
  Ann. Sc. Norm. Super. Pisa Cl. Sci. (2017), doi:10.2422/2036-2145.201507_006.
* Sara Perletti, Ian A.B. Strachan, *Regular F -manifolds with eventual identities*,
  arXiv:2407.06368 (2024) (source licensed under CC BY 4.0).

## Tags

F-algebroid, F-manifold, eventual identity, David-Strachan duality, Nijenhuis torsion,
Euler vector field, regular F-manifold
-/

public section
noncomputable section
open Bundle FiberBundle Manifold Polynomial TauCeti
open scoped ContDiff Topology

/-! ### 0. General Nijenhuis Two-Parameter Bracket Recurrence -/

namespace PaperLib.LinearMap
section NijenhuisRecurrence
variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
private theorem bracket_apply_pow_of_nijenhuisTorsion_eq_zero {bracket : G →ₗ[R] G →ₗ[R] G}
    {L : Module.End R G} (hN : _root_.LinearMap.nijenhuisTorsion bracket L = 0) (u v : G) (m : ℕ) :
    bracket (L u) ((L ^ m) v) =
      L (bracket u ((L ^ m) v)) + (L ^ m) (bracket (L u) v) - (L ^ (1 + m)) (bracket u v) := by
  induction m with
  | zero => simp only [pow_zero, one_apply_eq_self, Nat.add_zero, pow_one]; abel
  | succ m ih =>
    have hNm : _root_.LinearMap.nijenhuisTorsion bracket L u ((L ^ m) v) = 0 := by rw [hN]; rfl
    rw [_root_.LinearMap.nijenhuisTorsion_apply] at hNm
    have hbr : bracket (L u) (L ((L ^ m) v)) = L (bracket (L u) ((L ^ m) v)) +
        L (bracket u (L ((L ^ m) v))) - L (L (bracket u ((L ^ m) v))) := by
      linear_combination (norm := abel) hNm
    simp only [pow_succ', mul_apply_eq_comp]
    rw [hbr, ih, map_sub, map_add, Nat.add_succ, pow_succ', mul_apply_eq_comp]; abel

/-- Two-parameter Nijenhuis power-bracket recurrence for `L : Module.End R G` with `N_L = 0`. -/
theorem bracket_pow_apply_of_nijenhuisTorsion_eq_zero {bracket : G →ₗ[R] G →ₗ[R] G}
    {L : Module.End R G} (hN : _root_.LinearMap.nijenhuisTorsion bracket L = 0) (n m : ℕ)
    (u v : G) :
    bracket ((L ^ n) u) ((L ^ m) v) = (L ^ n) (bracket u ((L ^ m) v)) +
      (L ^ m) (bracket ((L ^ n) u) v) - (L ^ (n + m)) (bracket u v) := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, Nat.zero_add]; abel
  | succ n ih =>
    have h1 := bracket_apply_pow_of_nijenhuisTorsion_eq_zero hN ((L ^ n) u) v m
    simp only [pow_succ', mul_apply_eq_comp, Nat.succ_add] at h1 ⊢
    rw [h1, ih, map_sub, map_add]; abel_nf
end NijenhuisRecurrence
end PaperLib.LinearMap

section MainTheory
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
local notation "Sec" => Cₛ^∞⟮I; F, V⟯
local notation "VF" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-! ### 1. Section Powers, Inverse Uniqueness, and Twisted Power Laws -/

namespace PaperLib.Manifold.CommAssocAlgebroid
section ExplicitC
variable (C : CommAssocAlgebroid I F V)
/-- Iterated section power `e · X^n` (`powSection e X 0 = e`, `powSection e X (n+1) = · · X`). -/
def powSection (e X : Sec) : ℕ → Sec | 0 => e | n + 1 => C.mul (powSection e X n) X

/-- Zeroth section power equals the base section `e`. -/
@[simp, grind =] theorem powSection_zero (e X : Sec) : C.powSection e X 0 = e := (rfl)

/-- Successor step for `CommAssocAlgebroid.powSection`. -/
@[simp, grind =] theorem powSection_succ (e X : Sec) (n : ℕ) :
    C.powSection e X (n + 1) = C.mul (C.powSection e X n) X := (rfl)

/-- Left section multiplication commutes with `CommAssocAlgebroid.powSection` in the base slot. -/
theorem mul_powSection_comm (Y e X : Sec) (n : ℕ) :
    C.mul Y (C.powSection e X n) = C.powSection (C.mul Y e) X n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powSection_succ, powSection_succ, ← C.mul_assoc, ih]

/-- Section multiplication by `α` viewed as an `ℝ`-linear endomorphism of `Cₛ^∞⟮I; F, V⟯`. -/
def mulEnd (α : Sec) : Module.End ℝ Sec := (C.mul α).restrictScalars ℝ

/-- Definitional unfolding of `CommAssocAlgebroid.mulEnd`. -/
theorem mulEnd_def (α : Sec) : C.mulEnd α = (C.mul α).restrictScalars ℝ := (rfl)

/-- Evaluation of `CommAssocAlgebroid.mulEnd`. -/
@[simp, grind =] theorem mulEnd_apply (α X : Sec) : C.mulEnd α X = C.mul α X := (rfl)

/-- Iterated `powSection` coincides with iterating the multiplication endomorphism `C.mulEnd`. -/
theorem powSection_eq_mulEnd_pow_apply (e α : Sec) (n : ℕ) :
    C.powSection e α n = (C.mulEnd α ^ n) e := by
  induction n with
  | zero => simp
  | succ n ih => rw [powSection_succ, ih, pow_succ', mul_apply_eq_comp, mulEnd_apply, C.mul_comm]
end ExplicitC

section ImplicitC
variable {C : CommAssocAlgebroid I F V}
/-- First power of `X` relative to an identity section `e` equals `X`. -/
theorem IsIdentitySection.powSection_one {e : Sec} (he : C.IsIdentitySection e) (X : Sec) :
    C.powSection e X 1 = X := by rw [powSection_succ, powSection_zero, he.mul_left]

/-- Every power of an identity section `e` relative to `e` equals `e`. -/
theorem IsIdentitySection.powSection_self {e : Sec} (he : C.IsIdentitySection e) (n : ℕ) :
    C.powSection e e n = e := by
  induction n with | zero => rfl | succ n ih => rw [powSection_succ, ih, he.mul_left]

/-- Addition law `e · X^(m + n) = (e · X^m) · (e · X^n)` relative to an identity section `e`. -/
theorem IsIdentitySection.powSection_add {e : Sec} (he : C.IsIdentitySection e) (X : Sec)
    (m n : ℕ) : C.powSection e X (m + n) = C.mul (C.powSection e X m) (C.powSection e X n) := by
  induction n with
  | zero => rw [Nat.add_zero, powSection_zero, he.mul_right]
  | succ n ih => rw [Nat.add_succ, powSection_succ, powSection_succ, ih, C.mul_assoc]

/-- Relative to an identity section `e`, `(C.mulEnd α ^ n) β = β · (e · α^n)`. -/
theorem IsIdentitySection.mulEnd_pow_apply {e : Sec} (he : C.IsIdentitySection e) (α β : Sec)
    (n : ℕ) : (C.mulEnd α ^ n) β = C.mul β (C.powSection e α n) := by
  rw [← C.powSection_eq_mulEnd_pow_apply, C.mul_powSection_comm, he.mul_right]

/-- Uniqueness of multiplicative inverses relative to an identity section `e`. -/
theorem IsIdentitySection.inv_unique {e X₁ X₂ Y : Sec} (he : C.IsIdentitySection e)
    (h₁ : C.mul X₁ Y = e) (h₂ : C.mul X₂ Y = e) : X₁ = X₂ :=
  (he.mul_right X₁).symm.trans <| h₂ ▸ (C.mul_left_comm X₁ X₂ Y).trans (h₁.symm ▸ he.mul_right X₂)

/-- If `E_inv · E_sec = e` for an identity `e`, `E_sec` is an identity for `C.twist E_inv`. -/
theorem IsIdentitySection.twist_inv_isIdentitySection {e E_inv E_sec : Sec}
    (he : C.IsIdentitySection e) (hinv : C.mul E_inv E_sec = e) :
    (C.twist E_inv).IsIdentitySection E_sec :=
  C.twist_isIdentitySection he (C.mul_comm E_sec E_inv ▸ hinv)

/-- **Twisted Krylov product law**: `(E_sec · α^i) *_E_inv (E_sec · α^j) = E_sec · α^(i + j)`. -/
theorem IsIdentitySection.twist_mul_powSection {e E_inv E_sec : Sec} (he : C.IsIdentitySection e)
    (hinv : C.mul E_inv E_sec = e) (α : Sec) (i j : ℕ) :
    (C.twist E_inv).mul (C.mul E_sec (C.powSection e α i)) (C.mul E_sec (C.powSection e α j)) =
      C.mul E_sec (C.powSection e α (i + j)) := by
  let Pi := C.powSection e α i; let Pj := C.powSection e α j
  calc (C.twist E_inv).mul (C.mul E_sec Pi) (C.mul E_sec Pj)
    _ = C.mul (C.mul (C.mul E_sec Pi) (C.mul E_sec Pj)) E_inv := C.twist_mul _ _ _
    _ = C.mul (C.mul E_sec (C.mul E_sec (C.mul Pi Pj))) E_inv := congrArg (fun Z ↦ C.mul Z E_inv)
      (by rw [← C.mul_assoc (C.mul E_sec Pi) E_sec Pj, C.mul_right_comm E_sec Pi E_sec,
            C.mul_assoc (C.mul E_sec E_sec) Pi Pj, C.mul_assoc E_sec E_sec (C.mul Pi Pj)])
    _ = C.mul E_sec (C.mul (C.mul E_inv E_sec) (C.mul Pi Pj)) := by
      rw [C.mul_comm _ E_inv, ← C.mul_assoc E_inv E_sec, C.mul_left_comm (C.mul E_inv E_sec)]
    _ = C.mul E_sec (C.powSection e α (i + j)) := by rw [hinv, he.mul_left, ← he.powSection_add]

/-- **Twisted Krylov power law**: `(C.twist E_inv).powSection E_sec (E_sec · α) k = E_sec · α^k`. -/
theorem IsIdentitySection.twist_powSection_mul {e E_inv E_sec : Sec} (he : C.IsIdentitySection e)
    (hinv : C.mul E_inv E_sec = e) (α : Sec) (k : ℕ) :
    (C.twist E_inv).powSection E_sec (C.mul E_sec α) k = C.mul E_sec (C.powSection e α k) := by
  induction k with
  | zero => rw [powSection_zero, powSection_zero, he.mul_right]
  | succ k ih =>
    calc (C.twist E_inv).powSection E_sec (C.mul E_sec α) (k + 1)
      _ = (C.twist E_inv).mul (C.mul E_sec (C.powSection e α k))
            (C.mul E_sec (C.powSection e α 1)) := by rw [powSection_succ, ih, he.powSection_one]
      _ = C.mul E_sec (C.powSection e α (k + 1)) := he.twist_mul_powSection hinv α k 1
end ImplicitC

section TensorialPow
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] [T2Space M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
/-- Pointwise evaluation of `CommAssocAlgebroid.powSection` via powers of `bundleMul`. -/
@[simp] theorem powSection_apply (C : CommAssocAlgebroid I F V) (e X : Sec) (n : ℕ) (x : M) :
    C.powSection e X n x = ((C.bundleMul x (X x)).toLinearMap ^ n) (e x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [powSection_succ, ← C.bundleMul_apply, C.bundleMul_comm, ih, pow_succ',
      mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
end TensorialPow
end PaperLib.Manifold.CommAssocAlgebroid

/-! ### 2. David–Strachan Characterization Theorem and Dual `F`-Algebroids / `F`-Manifolds -/

section DavidStrachan
variable [IsManifold I ∞ M]
namespace PaperLib.Manifold.CommAssocAlgebroid
/-- Predicate asserting that `C` and `L` satisfy the Hertling–Manin compatibility relation. -/
def SatisfiesHertlingManin (C : CommAssocAlgebroid I F V) (L : LieAlgebroid I F V) : Prop :=
  ∀ X Y Z W : Sec, L.bracket (C.mul X Y) (C.mul Z W) - C.mul (L.bracket (C.mul X Y) Z) W -
      C.mul Z (L.bracket (C.mul X Y) W) =
    C.mul X (L.bracket Y (C.mul Z W) - C.mul (L.bracket Y Z) W - C.mul Z (L.bracket Y W)) +
      C.mul Y (L.bracket X (C.mul Z W) - C.mul (L.bracket X Z) W - C.mul Z (L.bracket X W))

/-- Definitional unfolding of `CommAssocAlgebroid.SatisfiesHertlingManin`. -/
theorem satisfiesHertlingManin_def (C : CommAssocAlgebroid I F V) (L : LieAlgebroid I F V) :
    C.SatisfiesHertlingManin L = ∀ X Y Z W : Sec,
      L.bracket (C.mul X Y) (C.mul Z W) - C.mul (L.bracket (C.mul X Y) Z) W -
          C.mul Z (L.bracket (C.mul X Y) W) =
        C.mul X (L.bracket Y (C.mul Z W) - C.mul (L.bracket Y Z) W - C.mul Z (L.bracket Y W)) +
          C.mul Y (L.bracket X (C.mul Z W) - C.mul (L.bracket X Z) W - C.mul Z (L.bracket X W)) :=
  (rfl)

/-- Logical characterization of `CommAssocAlgebroid.SatisfiesHertlingManin`. -/
@[grind =] theorem satisfiesHertlingManin_iff (C : CommAssocAlgebroid I F V)
    (L : LieAlgebroid I F V) : C.SatisfiesHertlingManin L ↔ ∀ X Y Z W : Sec,
      L.bracket (C.mul X Y) (C.mul Z W) - C.mul (L.bracket (C.mul X Y) Z) W -
          C.mul Z (L.bracket (C.mul X Y) W) =
        C.mul X (L.bracket Y (C.mul Z W) - C.mul (L.bracket Y Z) W - C.mul Z (L.bracket Y W)) +
          C.mul Y (L.bracket X (C.mul Z W) - C.mul (L.bracket X Z) W - C.mul Z (L.bracket X W)) :=
  Iff.rfl

/-- Bundle `C` and `L` satisfying `C.SatisfiesHertlingManin L` into an `FAlgebroid`. -/
def toFAlgebroid (C : CommAssocAlgebroid I F V) (L : LieAlgebroid I F V)
    (hHM : C.SatisfiesHertlingManin L) : FAlgebroid I F V := ⟨L, C, hHM⟩

/-- Underlying Lie algebroid of `CommAssocAlgebroid.toFAlgebroid`. -/
@[simp, grind =] theorem toFAlgebroid_toLieAlgebroid (C : CommAssocAlgebroid I F V)
    (L : LieAlgebroid I F V) (hHM : C.SatisfiesHertlingManin L) :
    (C.toFAlgebroid L hHM).toLieAlgebroid = L := (rfl)

/-- Underlying commutative associative algebroid of `CommAssocAlgebroid.toFAlgebroid`. -/
@[simp, grind =] theorem toFAlgebroid_toCommAssocAlgebroid (C : CommAssocAlgebroid I F V)
    (L : LieAlgebroid I F V) (hHM : C.SatisfiesHertlingManin L) :
    (C.toFAlgebroid L hHM).toCommAssocAlgebroid = C := (rfl)
end PaperLib.Manifold.CommAssocAlgebroid

namespace PaperLib.Manifold.FAlgebroid

section ExplicitA
variable (A : FAlgebroid I F V)
/-- Every `F`-algebroid satisfies `CommAssocAlgebroid.SatisfiesHertlingManin`. -/
theorem satisfiesHertlingManin :
    A.toCommAssocAlgebroid.SatisfiesHertlingManin A.toLieAlgebroid := A.hertlingManin

/-- **Manin eventual identity**: `E_sec` admits an inverse `E_inv` (`E_inv · E_sec = e`) whose
dual product `X * Y = (X · Y) · E_inv` satisfies Hertling–Manin with `A.toLieAlgebroid`. -/
def IsManinEventualIdentity (e E_sec : Sec) : Prop := ∃ E_inv : Sec, A.mul E_inv E_sec = e ∧
  (A.toCommAssocAlgebroid.twist E_inv).SatisfiesHertlingManin A.toLieAlgebroid

/-- Definitional unfolding of `FAlgebroid.IsManinEventualIdentity`. -/
theorem isManinEventualIdentity_def (e E_sec : Sec) : A.IsManinEventualIdentity e E_sec =
    (∃ E_inv : Sec, A.mul E_inv E_sec = e ∧
      (A.toCommAssocAlgebroid.twist E_inv).SatisfiesHertlingManin A.toLieAlgebroid) := (rfl)

/-- Logical characterization of `FAlgebroid.IsManinEventualIdentity`. -/
@[grind =] theorem isManinEventualIdentity_iff (e E_sec : Sec) :
    A.IsManinEventualIdentity e E_sec ↔ ∃ E_inv : Sec, A.mul E_inv E_sec = e ∧
      (A.toCommAssocAlgebroid.twist E_inv).SatisfiesHertlingManin A.toLieAlgebroid := Iff.rfl

/-- Hertling–Manin defect `P⋆_X(Y, Z)` of `(A.toLieAlgebroid, A.twist I_sec)`. -/
def twistDefect (I_sec X Y Z : Sec) : Sec :=
  let C' := A.toCommAssocAlgebroid.twist I_sec
  A.bracket X (C'.mul Y Z) - C'.mul (A.bracket X Y) Z - C'.mul Y (A.bracket X Z)

/-- Definitional unfolding of `FAlgebroid.twistDefect`. -/
theorem twistDefect_def (I_sec X Y Z : Sec) : A.twistDefect I_sec X Y Z =
    A.bracket X ((A.toCommAssocAlgebroid.twist I_sec).mul Y Z) -
      (A.toCommAssocAlgebroid.twist I_sec).mul (A.bracket X Y) Z -
      (A.toCommAssocAlgebroid.twist I_sec).mul Y (A.bracket X Z) := (rfl)

/-- Expansion `P⋆_X(Y, Z) = P_X(Y, Z) · I_sec + (Y · Z) · [X, I_sec] + P_X(Y · Z, I_sec)`. -/
theorem twistDefect_eq (I_sec X Y Z : Sec) : A.twistDefect I_sec X Y Z =
    A.mul (A.hertlingManinTensor X Y Z) I_sec + A.mul (A.mul Y Z) (A.bracket X I_sec) +
      A.hertlingManinTensor X (A.mul Y Z) I_sec := by
  rw [twistDefect_def, CommAssocAlgebroid.twist_mul, CommAssocAlgebroid.twist_mul,
    CommAssocAlgebroid.twist_mul, A.hertlingManinTensor_def, A.hertlingManinTensor_def]
  simp only [map_sub, LinearMap.sub_apply]; abel

private theorem bracket_twist_mul_self (I_sec U W : Sec) :
    A.bracket (A.mul (A.mul U W) I_sec) I_sec = -A.hertlingManinTensor I_sec (A.mul U W) I_sec -
      A.mul (A.hertlingManinTensor I_sec U W) I_sec + A.mul (A.mul (A.bracket U I_sec) W) I_sec +
      A.mul (A.mul U (A.bracket W I_sec)) I_sec := by
  rw [A.bracket_swap (A.mul (A.mul U W) I_sec) I_sec, A.hertlingManinTensor_def,
    A.hertlingManinTensor_def, A.bracket_self I_sec, map_zero, sub_zero,
    A.bracket_swap I_sec U, A.bracket_swap I_sec W]
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]; abel

/-- **Universal twisted Hertling–Manin defect identity**: for `C' = A.twist I_sec` and
`Φ(Y, Z) = I_sec · P_{I_sec}(Y, Z) + P_{I_sec}(Y · Z, I_sec)`,
`P⋆_{U ⋆ W}(Y, Z) - U ⋆ P⋆_W(Y, Z) - W ⋆ P⋆_U(Y, Z) = (U · W) · Φ(Y, Z) - (Y · Z) · Φ(U, W)`. -/
theorem twistDefect_twist_mul_sub (I_sec U W Y Z : Sec) :
    A.twistDefect I_sec ((A.toCommAssocAlgebroid.twist I_sec).mul U W) Y Z -
        (A.toCommAssocAlgebroid.twist I_sec).mul U (A.twistDefect I_sec W Y Z) -
        (A.toCommAssocAlgebroid.twist I_sec).mul W (A.twistDefect I_sec U Y Z) =
      A.mul (A.mul U W) (A.mul I_sec (A.hertlingManinTensor I_sec Y Z) +
          A.hertlingManinTensor I_sec (A.mul Y Z) I_sec) -
        A.mul (A.mul Y Z) (A.mul I_sec (A.hertlingManinTensor I_sec U W) +
          A.hertlingManinTensor I_sec (A.mul U W) I_sec) := by
  simp only [CommAssocAlgebroid.twist_mul, twistDefect_eq]
  rw [A.hertlingManin_eq (A.mul U W) I_sec Y Z, A.hertlingManin_eq U W Y Z,
    A.hertlingManin_eq (A.mul U W) I_sec (A.mul Y Z) I_sec,
    A.hertlingManin_eq U W (A.mul Y Z) I_sec, A.bracket_twist_mul_self I_sec U W]
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply]
  have h3 (S T : Sec) : A.mul (A.mul I_sec (A.mul S T)) I_sec =
      A.mul (A.mul S (A.mul T I_sec)) I_sec := by
    rw [A.mul_left_comm I_sec S T, A.mul_comm I_sec T]
  rw [show A.mul (A.mul (A.mul U W) (A.hertlingManinTensor I_sec Y Z)) I_sec =
      A.mul (A.mul U W) (A.mul I_sec (A.hertlingManinTensor I_sec Y Z)) by
      rw [A.mul_assoc, A.mul_comm _ I_sec],
    A.mul_comm (A.hertlingManinTensor I_sec U W) I_sec, h3 U, h3 W,
    show A.mul (A.mul Y Z) (A.mul (A.mul (A.bracket U I_sec) W) I_sec) =
      A.mul (A.mul W (A.mul (A.mul Y Z) (A.bracket U I_sec))) I_sec by
      rw [← A.mul_assoc (A.mul Y Z), A.mul_comm (A.bracket U I_sec) W,
        A.mul_left_comm (A.mul Y Z) W],
    show A.mul (A.mul Y Z) (A.mul (A.mul U (A.bracket W I_sec)) I_sec) =
      A.mul (A.mul U (A.mul (A.mul Y Z) (A.bracket W I_sec))) I_sec by
      rw [← A.mul_assoc (A.mul Y Z), A.mul_left_comm (A.mul Y Z) U],
    A.mul_comm I_sec (A.mul U _), A.mul_comm I_sec (A.mul W _)]; abel
end ExplicitA

section ImplicitA
variable {A : FAlgebroid I F V}
private theorem hertlingManinTensor_identity_left {e : Sec} (he : A.IsIdentitySection e)
    (Y Z : Sec) : A.hertlingManinTensor e Y Z = 0 := by
  simpa [A.bracket_self] using
    (A.isPseudoeventualIdentity_iff e e).1 he.isPseudoeventualIdentity Y Z

private theorem hertlingManinTensor_identity_mid {e : Sec} (he : A.IsIdentitySection e)
    (X Z : Sec) : A.hertlingManinTensor X e Z = A.mul (A.bracket e X) Z := by
  rw [A.hertlingManinTensor_def, he.mul_left Z, he.mul_left (A.bracket X Z), A.bracket_swap X e,
    map_neg, LinearMap.neg_apply]; abel

private theorem hertlingManinTensor_identity_right {e : Sec} (he : A.IsIdentitySection e)
    (X Y : Sec) : A.hertlingManinTensor X Y e = A.mul (A.bracket e X) Y := by
  rw [A.hertlingManinTensor_comm X Y e, hertlingManinTensor_identity_mid he X Y]

private theorem bracket_identity_mul_eq {e : Sec} (he : A.IsIdentitySection e) (U W : Sec) :
    A.bracket e (A.mul U W) = A.mul (A.bracket e U) W + A.mul U (A.bracket e W) := by
  have h0 := hertlingManinTensor_identity_left he U W
  rw [A.hertlingManinTensor_def] at h0; linear_combination (norm := abel) h0

/-- Multiplicative inverse invariance of `IsPseudoeventualIdentity`: if `E_inv · E_sec = e` for an
identity `e` of `A`, then `E_inv` is a pseudoeventual identity iff `E_sec` is. -/
theorem isPseudoeventualIdentity_inv_iff {e E_inv E_sec : Sec} (he : A.IsIdentitySection e)
    (hinv : A.mul E_inv E_sec = e) :
    A.IsPseudoeventualIdentity e E_inv ↔ A.IsPseudoeventualIdentity e E_sec := by
  have aux : ∀ {I₀ E₀ : Sec}, A.mul I₀ E₀ = e →
      A.IsPseudoeventualIdentity e I₀ → A.IsPseudoeventualIdentity e E₀ := by
    intro I₀ E₀ hIE hI; rw [isPseudoeventualIdentity_iff] at hI ⊢; intro X Y
    have hbr : A.mul E₀ (A.bracket e I₀) = -A.mul I₀ (A.bracket e E₀) := by
      have h := bracket_identity_mul_eq he I₀ E₀
      rw [hIE, A.bracket_self, A.mul_comm (A.bracket e I₀) E₀] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hmulE := congrArg (A.mul E₀) (show A.mul I₀ (A.hertlingManinTensor E₀ X Y) +
        A.mul E₀ (A.hertlingManinTensor I₀ X Y) = 0 by
      rw [← A.hertlingManin_eq I₀ E₀ X Y, hIE, hertlingManinTensor_identity_left he])
    have h1 : A.mul E₀ (A.mul I₀ (A.hertlingManinTensor E₀ X Y)) =
        A.hertlingManinTensor E₀ X Y := by
      rw [← A.mul_assoc E₀ I₀, A.mul_comm E₀ I₀, hIE, he.mul_left]
    have h2 : A.mul E₀ (A.mul E₀ (A.hertlingManinTensor I₀ X Y)) =
        -A.mul (A.mul (A.bracket e E₀) X) Y := by
      rw [hI X Y, A.mul_assoc (A.bracket e I₀) X Y, ← A.mul_assoc E₀ (A.bracket e I₀), hbr,
        map_neg, LinearMap.neg_apply, map_neg, A.mul_assoc I₀ (A.bracket e E₀) (A.mul X Y),
        ← A.mul_assoc E₀ I₀, A.mul_comm E₀ I₀, hIE, he.mul_left,
        ← A.mul_assoc (A.bracket e E₀) X Y]
    rw [map_add, map_zero, h1, h2, ← sub_eq_add_neg] at hmulE; exact sub_eq_zero.1 hmulE
  exact ⟨aux hinv, aux (A.mul_comm E_sec E_inv ▸ hinv)⟩
end ImplicitA

/-- Twisting `A` by `E_inv` satisfies Hertling–Manin iff its inverse `E_sec` (`E_inv · E_sec = e`)
is a pseudoeventual identity relative to `e`. -/
theorem hertlingManin_twist_iff_isPseudoeventualIdentity (A : FAlgebroid I F V)
    {e E_inv E_sec : Sec} (he : A.IsIdentitySection e) (hinv : A.mul E_inv E_sec = e) :
    (A.toCommAssocAlgebroid.twist E_inv).SatisfiesHertlingManin A.toLieAlgebroid ↔
      A.IsPseudoeventualIdentity e E_sec := by
  rw [← A.isPseudoeventualIdentity_inv_iff he hinv, CommAssocAlgebroid.satisfiesHertlingManin_iff]
  let Φ (Y Z : Sec) : Sec :=
    A.mul E_inv (A.hertlingManinTensor E_inv Y Z) + A.hertlingManinTensor E_inv (A.mul Y Z) E_inv
  have hHM_iff : (∀ U W Y Z : Sec,
        A.twistDefect E_inv ((A.toCommAssocAlgebroid.twist E_inv).mul U W) Y Z =
          (A.toCommAssocAlgebroid.twist E_inv).mul U (A.twistDefect E_inv W Y Z) +
            (A.toCommAssocAlgebroid.twist E_inv).mul W (A.twistDefect E_inv U Y Z)) ↔
      ∀ U W Y Z : Sec, A.mul (A.mul U W) (Φ Y Z) = A.mul (A.mul Y Z) (Φ U W) := by
    refine ⟨fun h U W Y Z ↦ ?_, fun h U W Y Z ↦ ?_⟩
    · have hd := A.twistDefect_twist_mul_sub E_inv U W Y Z
      change _ = A.mul (A.mul U W) (Φ Y Z) - A.mul (A.mul Y Z) (Φ U W) at hd; rw [h U W Y Z] at hd
      exact sub_eq_zero.1 (by linear_combination (norm := abel) -hd)
    · have hd := A.twistDefect_twist_mul_sub E_inv U W Y Z
      change _ = A.mul (A.mul U W) (Φ Y Z) - A.mul (A.mul Y Z) (Φ U W) at hd
      rw [h U W Y Z, sub_self] at hd; linear_combination (norm := abel) hd
  change (∀ U W Y Z : Sec, A.twistDefect E_inv ((A.toCommAssocAlgebroid.twist E_inv).mul U W) Y Z =
    (A.toCommAssocAlgebroid.twist E_inv).mul U (A.twistDefect E_inv W Y Z) +
      (A.toCommAssocAlgebroid.twist E_inv).mul W (A.twistDefect E_inv U Y Z)) ↔ _
  rw [hHM_iff, isPseudoeventualIdentity_iff]; refine ⟨fun hΦ Y Z ↦ ?_, fun hI U W Y Z ↦ ?_⟩
  · have hΦee : Φ e e = A.mul E_inv (A.bracket e E_inv) + A.mul E_inv (A.bracket e E_inv) := by
      simp only [Φ, he.mul_left e, hertlingManinTensor_identity_mid he, he.mul_right,
        A.mul_comm (A.bracket e E_inv) E_inv]
    have hΦYZ (A₁ A₂ : Sec) : Φ A₁ A₂ = A.mul E_inv (A.mul (A.mul (A.bracket e E_inv) A₁) A₂) +
        A.mul E_inv (A.mul (A.mul (A.bracket e E_inv) A₁) A₂) := by
      have h0 := hΦ e e A₁ A₂; rw [he.mul_left e, he.mul_left (Φ A₁ A₂), hΦee, map_add] at h0
      rwa [show A.mul (A.mul A₁ A₂) (A.mul E_inv (A.bracket e E_inv)) =
          A.mul E_inv (A.mul (A.mul (A.bracket e E_inv) A₁) A₂) by
        rw [A.mul_left_comm (A.mul A₁ A₂) E_inv, A.mul_comm (A.mul A₁ A₂) (A.bracket e E_inv),
          A.mul_assoc (A.bracket e E_inv) A₁ A₂]] at h0
    have hZ_e (B : Sec) : A.hertlingManinTensor E_inv B E_inv =
        A.mul E_inv (A.mul (A.bracket e E_inv) B) := add_left_cancel (by
      have hB := hΦYZ B e; simp only [Φ, he.mul_right, hertlingManinTensor_identity_right he] at hB
      exact hB)
    have hYZ := hΦYZ Y Z; dsimp only [Φ] at hYZ
    rw [hZ_e (A.mul Y Z), ← A.mul_assoc (A.bracket e E_inv) Y Z] at hYZ
    have hmulE := congrArg (A.mul E_sec) (add_right_cancel hYZ)
    rwa [← A.mul_assoc E_sec E_inv, ← A.mul_assoc E_sec E_inv, A.mul_comm E_sec E_inv, hinv,
      he.mul_left, he.mul_left] at hmulE
  · have hΦ_eq (A₁ A₂ : Sec) : Φ A₁ A₂ = A.mul (A.mul A₁ A₂)
        (A.mul E_inv (A.bracket e E_inv) + A.mul E_inv (A.bracket e E_inv)) := by
      dsimp only [Φ]; rw [hI A₁ A₂, hI (A.mul A₁ A₂) E_inv, map_add,
        show A.mul E_inv (A.mul (A.mul (A.bracket e E_inv) A₁) A₂) =
            A.mul (A.mul A₁ A₂) (A.mul E_inv (A.bracket e E_inv)) by
          rw [A.mul_assoc (A.bracket e E_inv) A₁ A₂, A.mul_comm (A.bracket e E_inv) (A.mul A₁ A₂),
            A.mul_left_comm E_inv (A.mul A₁ A₂)],
        show A.mul (A.mul (A.bracket e E_inv) (A.mul A₁ A₂)) E_inv =
            A.mul (A.mul A₁ A₂) (A.mul E_inv (A.bracket e E_inv)) by
          rw [A.mul_comm (A.bracket e E_inv) (A.mul A₁ A₂), A.mul_assoc,
            A.mul_comm (A.bracket e E_inv) E_inv]]
    rw [hΦ_eq Y Z, hΦ_eq U W, ← A.mul_assoc (A.mul U W), ← A.mul_assoc (A.mul Y Z),
      A.mul_comm (A.mul U W) (A.mul Y Z)]

/-- **David–Strachan Characterization Theorem** (coordinate-free `F`-algebroid form): relative to
an identity `e` of `A`, `E_sec` is a Manin eventual identity iff it is an eventual identity. -/
theorem isManinEventualIdentity_iff_isEventualIdentity {A : FAlgebroid I F V} {e E_sec : Sec}
    (he : A.IsIdentitySection e) :
    A.IsManinEventualIdentity e E_sec ↔ A.IsEventualIdentity e E_sec := by
  rw [isManinEventualIdentity_iff, isEventualIdentity_iff]
  exact ⟨fun ⟨E_inv, hinv, hHM⟩ ↦
    ⟨(A.hertlingManin_twist_iff_isPseudoeventualIdentity he hinv).1 hHM, E_inv, hinv⟩,
    fun ⟨hPs, E_inv, hinv⟩ ↦
      ⟨E_inv, hinv, (A.hertlingManin_twist_iff_isPseudoeventualIdentity he hinv).2 hPs⟩⟩

/-- The **dual `F`-algebroid** `(V, a_V, [-,-]_V, *_E_inv)` with identity section `E_sec`. -/
def dualFAlgebroid (A : FAlgebroid I F V) {e E_sec E_inv : Sec} (he : A.IsIdentitySection e)
    (hPs : A.IsPseudoeventualIdentity e E_sec) (hinv : A.mul E_inv E_sec = e) : FAlgebroid I F V :=
  (A.toCommAssocAlgebroid.twist E_inv).toFAlgebroid A.toLieAlgebroid
    ((A.hertlingManin_twist_iff_isPseudoeventualIdentity he hinv).2 hPs)

/-- Underlying Lie algebroid of `FAlgebroid.dualFAlgebroid`. -/
@[simp, grind =] theorem dualFAlgebroid_toLieAlgebroid (A : FAlgebroid I F V) {e E_sec E_inv : Sec}
    (he : A.IsIdentitySection e) (hPs : A.IsPseudoeventualIdentity e E_sec)
    (hinv : A.mul E_inv E_sec = e) :
    (A.dualFAlgebroid he hPs hinv).toLieAlgebroid = A.toLieAlgebroid := (rfl)

/-- Underlying commutative associative algebroid of `FAlgebroid.dualFAlgebroid`. -/
@[simp, grind =] theorem dualFAlgebroid_toCommAssocAlgebroid (A : FAlgebroid I F V)
    {e E_sec E_inv : Sec} (he : A.IsIdentitySection e) (hPs : A.IsPseudoeventualIdentity e E_sec)
    (hinv : A.mul E_inv E_sec = e) :
    (A.dualFAlgebroid he hPs hinv).toCommAssocAlgebroid = A.toCommAssocAlgebroid.twist E_inv :=
  (rfl)

/-- Multiplication formula in `FAlgebroid.dualFAlgebroid`. -/
theorem dualFAlgebroid_mul (A : FAlgebroid I F V) {e E_sec E_inv : Sec}
    (he : A.IsIdentitySection e) (hPs : A.IsPseudoeventualIdentity e E_sec)
    (hinv : A.mul E_inv E_sec = e) (X Y : Sec) :
    (A.dualFAlgebroid he hPs hinv).mul X Y = A.mul (A.mul X Y) E_inv := by
  rw [dualFAlgebroid_toCommAssocAlgebroid, CommAssocAlgebroid.twist_mul]

/-- `E_sec` is an identity section of `A.dualFAlgebroid he hPs hinv`. -/
theorem dualFAlgebroid_isIdentitySection (A : FAlgebroid I F V) {e E_sec E_inv : Sec}
    (he : A.IsIdentitySection e) (hPs : A.IsPseudoeventualIdentity e E_sec)
    (hinv : A.mul E_inv E_sec = e) : (A.dualFAlgebroid he hPs hinv).IsIdentitySection E_sec :=
  he.twist_inv_isIdentitySection hinv
end PaperLib.Manifold.FAlgebroid

section FManifoldDuality
variable [FiniteDimensional ℝ E]
namespace PaperLib.Manifold.FManifold
private theorem isIdentitySection_tangentFAlgebroid {FM : FManifold I M} {e : VF}
    (he : FM.IsIdentitySection e) : FM.tangentFAlgebroid.IsIdentitySection e := by
  rw [CommAssocAlgebroid.isIdentitySection_iff, FM.tangentFAlgebroid_toCommAssocAlgebroid]
  exact he.mul_left
section ExplicitFM
variable (FM : FManifold I M)
/-- Pseudoeventual identity vector field on an `F`-manifold `FM`. -/
def IsPseudoeventualIdentity (e E_sec : VF) : Prop :=
  FM.tangentFAlgebroid.IsPseudoeventualIdentity e E_sec

/-- Definitional unfolding of `FManifold.IsPseudoeventualIdentity`. -/
theorem isPseudoeventualIdentity_def (e E_sec : VF) : FM.IsPseudoeventualIdentity e E_sec =
    FM.tangentFAlgebroid.IsPseudoeventualIdentity e E_sec := (rfl)

/-- Logical characterization of `FManifold.IsPseudoeventualIdentity`. -/
@[simp, grind =] theorem isPseudoeventualIdentity_iff (e E_sec : VF) :
    FM.IsPseudoeventualIdentity e E_sec ↔
      FM.tangentFAlgebroid.IsPseudoeventualIdentity e E_sec := Iff.rfl

/-- Eventual identity vector field on an `F`-manifold `FM`. -/
def IsEventualIdentity (e E_sec : VF) : Prop := FM.tangentFAlgebroid.IsEventualIdentity e E_sec

/-- Definitional unfolding of `FManifold.IsEventualIdentity`. -/
theorem isEventualIdentity_def (e E_sec : VF) :
    FM.IsEventualIdentity e E_sec = FM.tangentFAlgebroid.IsEventualIdentity e E_sec := (rfl)

/-- Logical characterization of `FManifold.IsEventualIdentity`. -/
@[simp, grind =] theorem isEventualIdentity_iff (e E_sec : VF) :
    FM.IsEventualIdentity e E_sec ↔ FM.tangentFAlgebroid.IsEventualIdentity e E_sec := Iff.rfl

/-- Manin eventual identity vector field on an `F`-manifold `FM`. -/
def IsManinEventualIdentity (e E_sec : VF) : Prop :=
  FM.tangentFAlgebroid.IsManinEventualIdentity e E_sec

/-- Definitional unfolding of `FManifold.IsManinEventualIdentity`. -/
theorem isManinEventualIdentity_def (e E_sec : VF) : FM.IsManinEventualIdentity e E_sec =
    FM.tangentFAlgebroid.IsManinEventualIdentity e E_sec := (rfl)

/-- Logical characterization of `FManifold.IsManinEventualIdentity`. -/
@[simp, grind =] theorem isManinEventualIdentity_iff (e E_sec : VF) :
    FM.IsManinEventualIdentity e E_sec ↔
      FM.tangentFAlgebroid.IsManinEventualIdentity e E_sec := Iff.rfl
end ExplicitFM

/-- **David–Strachan Characterization Theorem for `F`-Manifolds**: relative to an identity vector
field `e` of `FM`, `E_sec` is a Manin eventual identity iff it is an eventual identity. -/
theorem isManinEventualIdentity_iff_isEventualIdentity {FM : FManifold I M} {e E_sec : VF}
    (he : FM.IsIdentitySection e) :
    FM.IsManinEventualIdentity e E_sec ↔ FM.IsEventualIdentity e E_sec :=
  FM.tangentFAlgebroid.isManinEventualIdentity_iff_isEventualIdentity
    (isIdentitySection_tangentFAlgebroid he)

/-- The **dual `F`-manifold** `(M, *_E_inv)` associated to an eventual identity `E_sec` of `FM`. -/
def dualFManifold (FM : FManifold I M) {e E_sec E_inv : VF} (he : FM.IsIdentitySection e)
    (hPs : FM.IsPseudoeventualIdentity e E_sec) (hinv : FM.mul E_inv E_sec = e) : FManifold I M :=
  ⟨FM.toCommAssocAlgebroid.twist E_inv, by
    have hinv' : FM.tangentFAlgebroid.mul E_inv E_sec = e := by
      simpa only [FM.tangentFAlgebroid_toCommAssocAlgebroid] using hinv
    have hHM := (FM.tangentFAlgebroid.hertlingManin_twist_iff_isPseudoeventualIdentity
      (isIdentitySection_tangentFAlgebroid he) hinv').2 hPs
    simpa only [CommAssocAlgebroid.satisfiesHertlingManin_iff,
      FM.tangentFAlgebroid_toLieAlgebroid, FM.tangentFAlgebroid_toCommAssocAlgebroid] using hHM⟩

/-- Underlying commutative associative algebroid of `FManifold.dualFManifold`. -/
@[simp, grind =] theorem dualFManifold_toCommAssocAlgebroid (FM : FManifold I M)
    {e E_sec E_inv : VF} (he : FM.IsIdentitySection e)
    (hPs : FM.IsPseudoeventualIdentity e E_sec) (hinv : FM.mul E_inv E_sec = e) :
    (FM.dualFManifold he hPs hinv).toCommAssocAlgebroid = FM.toCommAssocAlgebroid.twist E_inv :=
  (rfl)

/-- `E_sec` is an identity vector field of the dual `F`-manifold `FM.dualFManifold he hPs hinv`. -/
theorem dualFManifold_isIdentitySection (FM : FManifold I M) {e E_sec E_inv : VF}
    (he : FM.IsIdentitySection e) (hPs : FM.IsPseudoeventualIdentity e E_sec)
    (hinv : FM.mul E_inv E_sec = e) : (FM.dualFManifold he hPs hinv).IsIdentitySection E_sec := by
  rw [CommAssocAlgebroid.isIdentitySection_iff, dualFManifold_toCommAssocAlgebroid]
  exact (he.twist_inv_isIdentitySection hinv).mul_left
end PaperLib.Manifold.FManifold
end FManifoldDuality
end DavidStrachan

/-! ### 3. Corrected-Derivation Characterization and Algebraic / Lie Closure -/

section PseudoeventualClosure
variable [IsManifold I ∞ M]
namespace PaperLib.Manifold.FAlgebroid
section ExplicitA
variable (A : FAlgebroid I F V)
/-- Corrected `ℝ`-linear operator `D_U(X) = [U, X] + [e, U] · X` attached to `e` and `U`. -/
def corrDeriv (e U : Sec) : Sec →ₗ[ℝ] Sec := A.bracket U + (A.mul (A.bracket e U)).restrictScalars ℝ

/-- Definitional unfolding of `FAlgebroid.corrDeriv`. -/
theorem corrDeriv_def (e U : Sec) :
    A.corrDeriv e U = A.bracket U + (A.mul (A.bracket e U)).restrictScalars ℝ := (rfl)

/-- Pointwise section evaluation of `FAlgebroid.corrDeriv`. -/
@[simp, grind =] theorem corrDeriv_apply (e U X : Sec) :
    A.corrDeriv e U X = A.bracket U X + A.mul (A.bracket e U) X := (rfl)

/-- **Corrected-derivation characterization**: `U` is a pseudoeventual identity relative to `e` iff
`A.corrDeriv e U` is an `ℝ`-linear derivation of `A.mul`. -/
theorem isPseudoeventualIdentity_iff_corrDeriv_mul (e U : Sec) :
    A.IsPseudoeventualIdentity e U ↔ ∀ X Y : Sec,
      A.corrDeriv e U (A.mul X Y) = A.mul (A.corrDeriv e U X) Y + A.mul X (A.corrDeriv e U Y) := by
  rw [isPseudoeventualIdentity_iff]; refine ⟨fun h X Y ↦ ?_, fun h X Y ↦ ?_⟩
  · have hXY := h X Y; rw [A.hertlingManinTensor_def] at hXY
    simp only [corrDeriv_apply, map_add, LinearMap.add_apply]
    rw [← A.mul_assoc (A.bracket e U) X Y, A.mul_left_comm X (A.bracket e U) Y,
      ← A.mul_assoc (A.bracket e U) X Y]; linear_combination (norm := abel) hXY
  · have hXY := h X Y; simp only [corrDeriv_apply, map_add, LinearMap.add_apply] at hXY
    rw [← A.mul_assoc (A.bracket e U) X Y, A.mul_left_comm X (A.bracket e U) Y,
      ← A.mul_assoc (A.bracket e U) X Y] at hXY
    rw [A.hertlingManinTensor_def]; linear_combination (norm := abel) hXY

/-- The zero section is a pseudoeventual identity relative to any section `e`. -/
theorem isPseudoeventualIdentity_zero (e : Sec) : A.IsPseudoeventualIdentity e 0 := by
  rw [isPseudoeventualIdentity_iff]; intro X Y; simp
end ExplicitA

section ImplicitA
variable {A : FAlgebroid I F V}
/-- For any identity section `e` of `A` and any section `U`, `A.corrDeriv e U` annihilates `e`. -/
theorem corrDeriv_identity {e : Sec} (he : A.IsIdentitySection e) (U : Sec) :
    A.corrDeriv e U e = 0 := by
  rw [corrDeriv_apply, he.mul_right, A.bracket_swap U e, neg_add_cancel]

/-- Closure of `IsPseudoeventualIdentity` under real scalar multiplication. -/
theorem IsPseudoeventualIdentity.const_smul {e U : Sec} (hU : A.IsPseudoeventualIdentity e U)
    (c : ℝ) : A.IsPseudoeventualIdentity e (c • U) := by
  rw [isPseudoeventualIdentity_iff_corrDeriv_mul] at hU ⊢; intro X Y
  have hc (Z : Sec) : A.corrDeriv e (c • U) Z = c • A.corrDeriv e U Z := by
    simp only [corrDeriv_apply, map_smul, LinearMap.smul_apply, A.mul_const_smul_left, smul_add]
  rw [hc, hc, hc, A.mul_const_smul_left, A.mul_const_smul_right, ← smul_add, hU X Y]

/-- Closure of `IsPseudoeventualIdentity` under section addition. -/
theorem IsPseudoeventualIdentity.add {e U W : Sec} (hU : A.IsPseudoeventualIdentity e U)
    (hW : A.IsPseudoeventualIdentity e W) : A.IsPseudoeventualIdentity e (U + W) := by
  rw [isPseudoeventualIdentity_iff_corrDeriv_mul] at hU hW ⊢; intro X Y
  have ha (Z : Sec) : A.corrDeriv e (U + W) Z = A.corrDeriv e U Z + A.corrDeriv e W Z := by
    simp only [corrDeriv_apply, map_add, LinearMap.add_apply]; abel
  rw [ha, ha, ha, map_add, LinearMap.add_apply, map_add, hU X Y, hW X Y]; abel

/-- Closure of `IsPseudoeventualIdentity` under negation. -/
theorem IsPseudoeventualIdentity.neg {e U : Sec} (hU : A.IsPseudoeventualIdentity e U) :
    A.IsPseudoeventualIdentity e (-U) := by simpa using hU.const_smul (-1 : ℝ)

/-- Closure of `IsPseudoeventualIdentity` under subtraction. -/
theorem IsPseudoeventualIdentity.sub {e U W : Sec} (hU : A.IsPseudoeventualIdentity e U)
    (hW : A.IsPseudoeventualIdentity e W) : A.IsPseudoeventualIdentity e (U - W) :=
  sub_eq_add_neg U W ▸ hU.add hW.neg

/-- Closure of `IsPseudoeventualIdentity` under section multiplication relative to identity `e`. -/
theorem IsPseudoeventualIdentity.mul {e U W : Sec} (he : A.IsIdentitySection e)
    (hU : A.IsPseudoeventualIdentity e U) (hW : A.IsPseudoeventualIdentity e W) :
    A.IsPseudoeventualIdentity e (A.mul U W) := by
  rw [isPseudoeventualIdentity_iff] at hU hW ⊢; intro X Y
  rw [A.hertlingManin_eq U W X Y, hU X Y, hW X Y, bracket_identity_mul_eq he U W]
  simp only [map_add, LinearMap.add_apply]
  rw [← A.mul_assoc U, ← A.mul_assoc U, ← A.mul_assoc W, ← A.mul_assoc W,
    A.mul_comm W (A.bracket e U), add_comm]

/-- Closure of `IsPseudoeventualIdentity` under iterated section powers `powSection`. -/
theorem IsPseudoeventualIdentity.powSection {e U : Sec} (he : A.IsIdentitySection e)
    (hU : A.IsPseudoeventualIdentity e U) (n : ℕ) :
    A.IsPseudoeventualIdentity e (A.powSection e U n) := by
  induction n with | zero => exact he.isPseudoeventualIdentity | succ _ ih => exact ih.mul he hU

/-- Closure of `IsEventualIdentity` under section multiplication. -/
theorem IsEventualIdentity.mul {e U W : Sec} (he : A.IsIdentitySection e)
    (hU : A.IsEventualIdentity e U) (hW : A.IsEventualIdentity e W) :
    A.IsEventualIdentity e (A.mul U W) := by
  rw [isEventualIdentity_iff] at hU hW ⊢
  obtain ⟨hUPs, U_inv, hUinv⟩ := hU; obtain ⟨hWPs, W_inv, hWinv⟩ := hW
  refine ⟨hUPs.mul he hWPs, A.mul U_inv W_inv, ?_⟩
  rw [A.mul_assoc U_inv W_inv (A.mul U W), ← A.mul_assoc W_inv U W, A.mul_comm W_inv U,
    A.mul_assoc U W_inv W, hWinv, he.mul_right, hUinv]

/-- Multiplying by an eventual identity preserves and reflects `IsPseudoeventualIdentity`. -/
theorem isPseudoeventualIdentity_mul_iff_of_inv {e E_inv E_sec α : Sec}
    (he : A.IsIdentitySection e) (hinv : A.mul E_inv E_sec = e)
    (hE : A.IsPseudoeventualIdentity e E_sec) :
    A.IsPseudoeventualIdentity e (A.mul E_sec α) ↔ A.IsPseudoeventualIdentity e α :=
  ⟨fun h ↦ by
    have hprod := ((A.isPseudoeventualIdentity_inv_iff he hinv).2 hE).mul he h
    rwa [← A.mul_assoc E_inv E_sec α, hinv, he.mul_left] at hprod, fun h ↦ hE.mul he h⟩

/-- **Lie-subalgebra closure of `IsPseudoeventualIdentity`**: relative to an identity section `e`
of `A`, `[U, W]` is a pseudoeventual identity whenever `U` and `W` are. -/
theorem IsPseudoeventualIdentity.bracket {e U W : Sec} (he : A.IsIdentitySection e)
    (hU : A.IsPseudoeventualIdentity e U) (hW : A.IsPseudoeventualIdentity e W) :
    A.IsPseudoeventualIdentity e (A.bracket U W) := by
  let DU := A.corrDeriv e U; let DW := A.corrDeriv e W
  let cU := A.bracket e U; let cW := A.bracket e W
  have hDU := (A.isPseudoeventualIdentity_iff_corrDeriv_mul e U).1 hU
  have hDW := (A.isPseudoeventualIdentity_iff_corrDeriv_mul e W).1 hW
  have hbrU (X : Sec) : A.bracket U X = DU X - A.mul cU X := eq_sub_of_add_eq rfl
  have hbrW (X : Sec) : A.bracket W X = DW X - A.mul cW X := eq_sub_of_add_eq rfl
  have hbrUW (X : Sec) : A.bracket (A.bracket U W) X =
      DU (DW X) - DW (DU X) - A.mul (DU cW - DW cU) X := by
    have hJ : A.bracket (A.bracket U W) X =
        A.bracket U (A.bracket W X) - A.bracket W (A.bracket U X) := by
      linear_combination (norm := abel) -(A.bracket_bracket U W X)
    rw [hJ, hbrW X, hbrU X, hbrU (DW X - A.mul cW X), hbrW (DU X - A.mul cU X),
      map_sub, map_sub, map_sub, map_sub, hDU cW X, hDW cU X, map_sub, LinearMap.sub_apply,
      A.mul_left_comm cU cW X]; abel
  have hcUW : A.bracket e (A.bracket U W) = DU cW - DW cU := by
    have heval := hbrUW e
    rw [A.bracket_swap (A.bracket U W) e, A.corrDeriv_identity he U, A.corrDeriv_identity he W,
      map_zero, map_zero, sub_self, zero_sub, he.mul_right] at heval; exact neg_injective heval
  have hCD (X : Sec) : A.corrDeriv e (A.bracket U W) X = DU (DW X) - DW (DU X) := by
    rw [corrDeriv_apply, hbrUW X, hcUW, sub_add_cancel]
  rw [isPseudoeventualIdentity_iff_corrDeriv_mul]; intro X Y; simp only [hCD]
  rw [hDW X Y, map_add, hDU (DW X) Y, hDU X (DW Y),
    hDU X Y, map_add, hDW (DU X) Y, hDW X (DU Y), map_sub, LinearMap.sub_apply, map_sub]; abel
end ImplicitA
end PaperLib.Manifold.FAlgebroid
end PseudoeventualClosure

/-! ### 4. Universal Nijenhuis Torsion Formula and Power-Bracket Identities -/

section NijenhuisAndPowerBrackets
variable [IsManifold I ∞ M]
namespace PaperLib.Manifold.FAlgebroid
/-- **Universal Nijenhuis–Hertling–Manin identity**: in any `F`-algebroid `A` (no identity section
needed), `N_{α · -}(X, Y) = X · P_α(α, Y) - Y · P_α(α, X)`. -/
theorem nijenhuisTorsion_mulEnd_apply (A : FAlgebroid I F V) (α X Y : Sec) :
    LinearMap.nijenhuisTorsion A.bracket (A.mulEnd α) X Y =
      A.mul X (A.hertlingManinTensor α α Y) - A.mul Y (A.hertlingManinTensor α α X) := by
  have hHM := A.hertlingManin_eq α X α Y
  rw [A.hertlingManinTensor_def (A.mul α X) α Y, A.hertlingManinTensor_def X α Y] at hHM
  have hswap : A.bracket (A.mul α X) α =
      -A.hertlingManinTensor α α X + A.mul α (A.bracket X α) := by
    rw [A.bracket_swap (A.mul α X) α, A.hertlingManinTensor_def α α X, A.bracket_self α, map_zero,
      LinearMap.zero_apply, A.bracket_swap α X, map_neg]; abel
  rw [LinearMap.nijenhuisTorsion_apply]; simp only [CommAssocAlgebroid.mulEnd_apply]
  rw [hswap] at hHM
  simp only [map_add, map_neg, map_sub, LinearMap.add_apply, LinearMap.neg_apply,
    A.mul_comm (A.hertlingManinTensor α α X) Y, A.mul_assoc α (A.bracket X α) Y] at hHM
  linear_combination (norm := abel) hHM

section ImplicitA
variable {A : FAlgebroid I F V}
/-- If `α` is a pseudoeventual identity relative to `e`, `A.mulEnd α` has zero Nijenhuis torsion. -/
theorem IsPseudoeventualIdentity.nijenhuisTorsion_mulEnd_eq_zero {e α : Sec}
    (hα : A.IsPseudoeventualIdentity e α) : LinearMap.nijenhuisTorsion A.bracket (A.mulEnd α) = 0 :=
  LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, A.nijenhuisTorsion_mulEnd_apply,
      (A.isPseudoeventualIdentity_iff e α).1 hα α Y, (A.isPseudoeventualIdentity_iff e α).1 hα α X,
      A.mul_left_comm X (A.mul (A.bracket e α) α) Y, A.mul_left_comm Y (A.mul (A.bracket e α) α) X,
      A.mul_comm Y X, sub_self]

private theorem corrDeriv_powSection_apply {e β₀ : Sec} (he : A.IsIdentitySection e)
    (hβ₀ : A.IsPseudoeventualIdentity e β₀) (α : Sec) (m : ℕ) :
    A.corrDeriv e β₀ (A.powSection e α m) =
      (m : ℝ) • A.mul (A.corrDeriv e β₀ α) (A.powSection e α (m - 1)) := by
  have hD := (A.isPseudoeventualIdentity_iff_corrDeriv_mul e β₀).1 hβ₀
  induction m with
  | zero => simp [A.corrDeriv_identity he β₀]
  | succ k ih =>
    rcases k with _ | k
    · rw [he.powSection_one]; simp [he.mul_right]
    · rw [CommAssocAlgebroid.powSection_succ, hD (A.powSection e α (k + 1)) α, ih]
      simp only [Nat.add_sub_cancel, A.mul_const_smul_left, A.mul_assoc]
      rw [← CommAssocAlgebroid.powSection_succ, A.mul_comm (A.powSection e α (k + 1))]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- **Single-power bracket formula**: for an identity `e` and pseudoeventual identity `β₀`,
`[β₀, β₁ · α^m] = m ([e, β₀] · β₁) · α^m + m ([β₀, α] · β₁) · α^(m - 1) + [β₀, β₁] · α^m`. -/
theorem IsPseudoeventualIdentity.bracket_mul_powSection_right {e β₀ : Sec}
    (he : A.IsIdentitySection e) (hβ₀ : A.IsPseudoeventualIdentity e β₀) (β₁ α : Sec) (m : ℕ) :
    A.bracket β₀ (A.mul β₁ (A.powSection e α m)) =
      (m : ℝ) • A.mul (A.mul (A.bracket e β₀) β₁) (A.powSection e α m) +
        (m : ℝ) • A.mul (A.mul (A.bracket β₀ α) β₁) (A.powSection e α (m - 1)) +
        A.mul (A.bracket β₀ β₁) (A.powSection e α m) := by
  have hD := (A.isPseudoeventualIdentity_iff_corrDeriv_mul e β₀).1 hβ₀ β₁ (A.powSection e α m)
  rw [corrDeriv_powSection_apply he hβ₀ α m] at hD
  have hterm : (m : ℝ) • A.mul β₁ (A.mul (A.corrDeriv e β₀ α) (A.powSection e α (m - 1))) =
      (m : ℝ) • A.mul (A.mul (A.bracket e β₀) β₁) (A.powSection e α m) +
        (m : ℝ) • A.mul (A.mul (A.bracket β₀ α) β₁) (A.powSection e α (m - 1)) := by
    rcases m with _ | k
    · simp
    · simp only [corrDeriv_apply, Nat.add_sub_cancel, map_add, LinearMap.add_apply, smul_add]
      rw [show A.mul β₁ (A.mul (A.bracket β₀ α) (A.powSection e α k)) =
            A.mul (A.mul (A.bracket β₀ α) β₁) (A.powSection e α k) by
          rw [← A.mul_assoc β₁, A.mul_comm β₁ (A.bracket β₀ α)],
        show A.mul β₁ (A.mul (A.mul (A.bracket e β₀) α) (A.powSection e α k)) =
            A.mul (A.mul (A.bracket e β₀) β₁) (A.powSection e α (k + 1)) by
          rw [A.mul_assoc (A.bracket e β₀) α, A.mul_comm α (A.powSection e α k),
            ← CommAssocAlgebroid.powSection_succ, ← A.mul_assoc β₁, A.mul_comm β₁ _], add_comm]
  rw [A.mul_const_smul_right, hterm] at hD
  simp only [corrDeriv_apply, map_add, LinearMap.add_apply, ← A.mul_assoc (A.bracket e β₀) β₁] at hD
  linear_combination (norm := abel) hD

private theorem mul_bracket_mul_powSection_eq {e β₀ : Sec} (he : A.IsIdentitySection e)
    (hβ₀ : A.IsPseudoeventualIdentity e β₀) (β₁ α : Sec) (n m : ℕ) :
    A.mul (A.powSection e α n) (A.bracket β₀ (A.mul β₁ (A.powSection e α m))) =
      (m : ℝ) • A.mul (A.powSection e α (n + m - 1)) (A.bracket β₀ (A.mul β₁ α)) -
        ((m : ℝ) - 1) • A.mul (A.powSection e α (n + m)) (A.bracket β₀ β₁) := by
  rcases m with _ | k
  · simp [he.mul_right]
  · have hm := hβ₀.bracket_mul_powSection_right he β₁ α (k + 1)
    have h1 := hβ₀.bracket_mul_powSection_right he β₁ α 1; rw [Nat.add_sub_cancel] at hm
    rw [he.powSection_one, Nat.sub_self, CommAssocAlgebroid.powSection_zero, he.mul_right,
      Nat.cast_one, one_smul, one_smul] at h1
    have hmul_m := congrArg (A.mul (A.powSection e α n)) hm
    have hmul_1 := congrArg (fun Z ↦ ((k + 1 : ℕ) : ℝ) • A.mul (A.powSection e α (n + k)) Z) h1
    have hp1 (W : Sec) : A.mul (A.powSection e α n) (A.mul W (A.powSection e α (k + 1))) =
        A.mul (A.powSection e α (n + (k + 1))) W := by
      rw [A.mul_left_comm (A.powSection e α n) W, ← he.powSection_add α n (k + 1), A.mul_comm]
    have hp2 : A.mul (A.powSection e α n)
          (A.mul (A.mul (A.bracket β₀ α) β₁) (A.powSection e α k)) =
        A.mul (A.powSection e α (n + k)) (A.mul (A.bracket β₀ α) β₁) := by
      rw [A.mul_left_comm (A.powSection e α n) _ (A.powSection e α k), ← he.powSection_add α n k,
        A.mul_comm]
    have hp3 (W : Sec) : A.mul (A.powSection e α (n + k)) (A.mul W α) =
        A.mul (A.powSection e α (n + (k + 1))) W := by
      rw [A.mul_left_comm (A.powSection e α (n + k)) W α,
        show A.mul (A.powSection e α (n + k)) α = A.powSection e α (n + (k + 1)) from rfl,
        A.mul_comm]
    simp only [map_add, A.mul_const_smul_right, hp1, hp2, hp3, smul_add] at hmul_m hmul_1
    rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_assoc, sub_smul, one_smul]
    linear_combination (norm := abel) hmul_m - hmul_1

/-- **Two-parameter power-bracket identity** (`1 ≤ n + m`) for pseudoeventual `α, β₀, β₁`:
`[β₀ · α^n, β₁ · α^m] = α^(n+m-1) · (m [β₀, β₁ · α] + n [β₀ · α, β₁]) - (n+m-1) α^(n+m) · [β₀, β₁]`.
-/
theorem IsPseudoeventualIdentity.bracket_mul_powSection {e α β₀ β₁ : Sec}
    (he : A.IsIdentitySection e) (hα : A.IsPseudoeventualIdentity e α)
    (hβ₀ : A.IsPseudoeventualIdentity e β₀) (hβ₁ : A.IsPseudoeventualIdentity e β₁)
    {n m : ℕ} (hnm : 1 ≤ n + m) :
    A.bracket (A.mul β₀ (A.powSection e α n)) (A.mul β₁ (A.powSection e α m)) =
      A.mul (A.powSection e α (n + m - 1))
          ((m : ℝ) • A.bracket β₀ (A.mul β₁ α) + (n : ℝ) • A.bracket (A.mul β₀ α) β₁) -
        ((n + m - 1 : ℕ) : ℝ) • A.mul (A.powSection e α (n + m)) (A.bracket β₀ β₁) := by
  have hrec := PaperLib.LinearMap.bracket_pow_apply_of_nijenhuisTorsion_eq_zero
    hα.nijenhuisTorsion_mulEnd_eq_zero n m β₀ β₁
  simp only [he.mulEnd_pow_apply] at hrec
  have hm := mul_bracket_mul_powSection_eq he hβ₀ β₁ α n m
  have hn := mul_bracket_mul_powSection_eq he hβ₁ β₀ α m n
  rw [Nat.add_comm m n, A.bracket_swap β₁ (A.mul β₀ (A.powSection e α n)),
    A.bracket_swap β₁ (A.mul β₀ α), A.bracket_swap β₁ β₀, map_neg, map_neg, map_neg,
    smul_neg, smul_neg] at hn
  rw [hrec, A.mul_comm (A.bracket β₀ _) (A.powSection e α n),
    A.mul_comm (A.bracket _ β₁) (A.powSection e α m),
    A.mul_comm (A.bracket β₀ β₁) (A.powSection e α (n + m)), hm, map_add,
    A.mul_const_smul_right, A.mul_const_smul_right, Nat.cast_sub hnm, Nat.cast_add, Nat.cast_one]
  linear_combination (norm := module) -hn

/-- **Krylov frame bracket corollary (`1 ≤ i + j`)**: for pseudoeventual `E_sec, α`,
`[E_sec · α^i, E_sec · α^j] = (j - i) α^(i + j - 1) · [E_sec, E_sec · α]`. -/
theorem IsPseudoeventualIdentity.bracket_krylov_mul_powSection {e E_sec α : Sec}
    (he : A.IsIdentitySection e) (hE : A.IsPseudoeventualIdentity e E_sec)
    (hα : A.IsPseudoeventualIdentity e α) {i j : ℕ} (hij : 1 ≤ i + j) :
    A.bracket (A.mul E_sec (A.powSection e α i)) (A.mul E_sec (A.powSection e α j)) =
      ((j : ℤ) - (i : ℤ)) •
        A.mul (A.powSection e α (i + j - 1)) (A.bracket E_sec (A.mul E_sec α)) := by
  rw [hα.bracket_mul_powSection he hE hE hij, A.bracket_self E_sec, map_zero, smul_zero, sub_zero,
    A.bracket_swap (A.mul E_sec α) E_sec, smul_neg, ← sub_eq_add_neg, ← sub_smul,
    A.mul_const_smul_right, ← Int.cast_smul_eq_zsmul ℝ ((j : ℤ) - (i : ℤ))]; simp

/-- **Flat Krylov frame corollary**: if `[E_sec, E_sec · α] = 0` for pseudoeventual identities
`E_sec, α` relative to `e`, then `[E_sec · α^i, E_sec · α^j] = 0` for all `i, j : ℕ`. -/
theorem IsPseudoeventualIdentity.bracket_krylov_mul_powSection_eq_zero {e E_sec α : Sec}
    (he : A.IsIdentitySection e) (hE : A.IsPseudoeventualIdentity e E_sec)
    (hα : A.IsPseudoeventualIdentity e α) (hcomm : A.bracket E_sec (A.mul E_sec α) = 0)
    (i j : ℕ) :
    A.bracket (A.mul E_sec (A.powSection e α i)) (A.mul E_sec (A.powSection e α j)) = 0 := by
  by_cases hij : 1 ≤ i + j
  · rw [hE.bracket_krylov_mul_powSection he hα hij, hcomm, map_zero, smul_zero]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩; exact A.bracket_self _
end ImplicitA
end PaperLib.Manifold.FAlgebroid
end NijenhuisAndPowerBrackets

/-! ### 5. Euler Sections / Euler Vector Fields and Pointwise / Generic Regularity -/

section EulerAndRegularity
variable [IsManifold I ∞ M]
namespace PaperLib.Manifold.FAlgebroid
section ExplicitA
variable (A : FAlgebroid I F V)
/-- `E_euler` is an **Euler section** of weight `1` if `P_{E_euler}(X, Y) = X · Y` for all `X, Y`.
-/
def IsEulerSection (E_euler : Sec) : Prop :=
  ∀ X Y : Sec, A.hertlingManinTensor E_euler X Y = A.mul X Y

/-- Definitional unfolding of `FAlgebroid.IsEulerSection`. -/
theorem isEulerSection_def (E_euler : Sec) :
    A.IsEulerSection E_euler = ∀ X Y : Sec, A.hertlingManinTensor E_euler X Y = A.mul X Y := (rfl)

/-- Logical characterization of `FAlgebroid.IsEulerSection`. -/
@[grind =] theorem isEulerSection_iff (E_euler : Sec) :
    A.IsEulerSection E_euler ↔ ∀ X Y : Sec, A.hertlingManinTensor E_euler X Y = A.mul X Y := Iff.rfl
end ExplicitA
section ImplicitA
variable {A : FAlgebroid I F V}
/-- For any Euler section `E_euler` and identity section `e` of `A`, `[e, E_euler] = e`. -/
theorem IsEulerSection.bracket_identity {e E_euler : Sec} (hE : A.IsEulerSection E_euler)
    (he : A.IsIdentitySection e) : A.bracket e E_euler = e := by
  have h1 := (A.isEulerSection_iff E_euler).1 hE e e
  rwa [hertlingManinTensor_identity_mid he, he.mul_right, he.mul_left] at h1

/-- Every Euler section of a unital `F`-algebroid `(A, e)` is a pseudoeventual identity. -/
theorem IsEulerSection.isPseudoeventualIdentity {e E_euler : Sec} (hE : A.IsEulerSection E_euler)
    (he : A.IsIdentitySection e) : A.IsPseudoeventualIdentity e E_euler := by
  rw [isPseudoeventualIdentity_iff]; intro X Y
  rw [(A.isEulerSection_iff E_euler).1 hE X Y, hE.bracket_identity he, he.mul_left]

/-- Every multiplicatively invertible Euler section of `(A, e)` is an eventual identity. -/
theorem IsEulerSection.isEventualIdentity {e E_euler : Sec} (hE : A.IsEulerSection E_euler)
    (he : A.IsIdentitySection e) (hinv : ∃ E_inv : Sec, A.mul E_inv E_euler = e) :
    A.IsEventualIdentity e E_euler :=
  (A.isEventualIdentity_iff e E_euler).2 ⟨hE.isPseudoeventualIdentity he, hinv⟩
end ImplicitA
end PaperLib.Manifold.FAlgebroid

namespace PaperLib.Manifold.CommAssocAlgebroid
section BundleRegularity
variable [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] [T2Space M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
section ExplicitC
variable (C : CommAssocAlgebroid I F V)
/-- `E_euler` is **regular at `x`** if `v ↦ E_euler(x) · v` is a cyclic endomorphism of `V x`. -/
def IsRegularAt (E_euler : Sec) (x : M) : Prop :=
  Module.End.IsCyclicEnd (C.bundleMul x (E_euler x)).toLinearMap

/-- Definitional unfolding of `CommAssocAlgebroid.IsRegularAt`. -/
theorem isRegularAt_def (E_euler : Sec) (x : M) : C.IsRegularAt E_euler x =
    Module.End.IsCyclicEnd (C.bundleMul x (E_euler x)).toLinearMap := (rfl)

/-- Logical characterization of `CommAssocAlgebroid.IsRegularAt`. -/
@[simp, grind =] theorem isRegularAt_iff (E_euler : Sec) (x : M) : C.IsRegularAt E_euler x ↔
    Module.End.IsCyclicEnd (C.bundleMul x (E_euler x)).toLinearMap := Iff.rfl

/-- `E_euler` is regular at `x` iff `minpoly = charpoly` for `v ↦ E_euler(x) · v` via
`VectorBundle.finiteDimensional`. -/
theorem isRegularAt_iff_minpoly_eq_charpoly (E_euler : Sec) (x : M) :
    C.IsRegularAt E_euler x ↔
      let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
      minpoly ℝ (C.bundleMul x (E_euler x)).toLinearMap =
        (C.bundleMul x (E_euler x)).toLinearMap.charpoly := by
  let _ : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  rw [isRegularAt_iff, Module.End.isCyclicEnd_iff_minpoly_eq_charpoly]
end ExplicitC
/-- **Unit cyclic-vector equivalence**: when `e` is an identity section of `C`, `E_euler` is
regular at `x` if and only if `e x` is a cyclic vector for `v ↦ E_euler(x) · v` on `V x`. -/
theorem IsIdentitySection.isRegularAt_iff_isCyclicVector {C : CommAssocAlgebroid I F V} {e : Sec}
    (he : C.IsIdentitySection e) (E_euler : Sec) (x : M) : C.IsRegularAt E_euler x ↔
      Module.End.IsCyclicVector (C.bundleMul x (E_euler x)).toLinearMap (e x) := by
  rw [isRegularAt_iff]; let L : Module.End ℝ (V x) := (C.bundleMul x (E_euler x)).toLinearMap
  change L.IsCyclicEnd ↔ L.IsCyclicVector (e x); refine ⟨fun hCyc ↦ ?_, fun hVec ↦ hVec.isCyclicEnd⟩
  have : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  have he_id (w : V x) : C.bundleMul x (e x) w = w := by
    obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
    let S : Sec := ⟨s, hs⟩; have hSw : S x = w := hsx
    rw [← hSw, C.bundleMul_apply e S x, he.mul_left]
  have hL_mul (k : ℕ) (u w : V x) : (L ^ k) (C.bundleMul x u w) = C.bundleMul x ((L ^ k) u) w := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih]
      exact (C.bundleMul_assoc x (E_euler x) ((L ^ k) u) w).symm
  have haeval_mul (p : ℝ[X]) : ∀ w : V x, aeval L p w = C.bundleMul x (aeval L p (e x)) w := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro w; simp only [map_add, LinearMap.add_apply, add_apply, hp w, hq w]
    | monomial k c =>
      intro w; rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_apply, ← hL_mul k (e x) w, he_id]
  have hann : L.krylovAnnihilator (e x) = Ideal.span {minpoly ℝ L} := by
    refine le_antisymm (fun p hp ↦ ?_) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_krylovAnnihilator_iff, minpoly.aeval, LinearMap.zero_apply])
    rw [Module.End.mem_krylovAnnihilator_iff] at hp; rw [Ideal.mem_span_singleton]
    refine minpoly.dvd ℝ L (LinearMap.ext fun w ↦ ?_)
    rw [haeval_mul p w, hp, map_zero, zero_apply, LinearMap.zero_apply]
  have hfin : Module.finrank ℝ (L.krylovSubmodule (e x)) = Module.finrank ℝ (V x) := by
    rw [← (L.krylovQuotientEquiv (e x)).finrank_eq,
      ((Submodule.quotEquivOfEq _ _ hann).restrictScalars ℝ).finrank_eq,
      _root_.finrank_quotient_span_eq_natDegree,
      Module.End.isCyclicEnd_iff_natDegree_minpoly_eq_finrank.mp hCyc]
  exact (Module.End.isCyclicVector_def L (e x)).2 (Submodule.eq_top_of_finrank_eq hfin)
end BundleRegularity
end PaperLib.Manifold.CommAssocAlgebroid

namespace PaperLib.Manifold.FManifold
section ManifoldEulerAndRegularity
variable [FiniteDimensional ℝ E]
section ExplicitFM
variable (FM : FManifold I M)
/-- `E_euler` is an **Euler vector field** on `FM` if `P_{E_euler}(X, Y) = X · Y` for all `X, Y`. -/
def IsEulerField (E_euler : VF) : Prop := FM.tangentFAlgebroid.IsEulerSection E_euler

/-- Definitional unfolding of `FManifold.IsEulerField`. -/
theorem isEulerField_def (E_euler : VF) :
    FM.IsEulerField E_euler = FM.tangentFAlgebroid.IsEulerSection E_euler := (rfl)

/-- Logical characterization of `FManifold.IsEulerField`. -/
@[simp, grind =] theorem isEulerField_iff (E_euler : VF) :
    FM.IsEulerField E_euler ↔ FM.tangentFAlgebroid.IsEulerSection E_euler := Iff.rfl
end ExplicitFM
section ImplicitFM
variable {FM : FManifold I M}
/-- For any Euler vector field `E_euler` and identity `e` of `FM`, `[e, E_euler] = e`. -/
theorem IsEulerField.bracket_identity {e E_euler : VF} (hE : FM.IsEulerField E_euler)
    (he : FM.IsIdentitySection e) : (LieAlgebroid.tangent I M).bracket e E_euler = e := by
  simpa only [FM.tangentFAlgebroid_toLieAlgebroid] using
    FAlgebroid.IsEulerSection.bracket_identity hE (isIdentitySection_tangentFAlgebroid he)

/-- Every Euler vector field of a unital `F`-manifold `(FM, e)` is a pseudoeventual identity. -/
theorem IsEulerField.isPseudoeventualIdentity {e E_euler : VF} (hE : FM.IsEulerField E_euler)
    (he : FM.IsIdentitySection e) : FM.IsPseudoeventualIdentity e E_euler :=
  FAlgebroid.IsEulerSection.isPseudoeventualIdentity hE (isIdentitySection_tangentFAlgebroid he)

/-- Every invertible Euler vector field of `(FM, e)` is an eventual identity. -/
theorem IsEulerField.isEventualIdentity {e E_euler : VF} (hE : FM.IsEulerField E_euler)
    (he : FM.IsIdentitySection e) (hinv : ∃ E_inv, FM.mul E_inv E_euler = e) :
    FM.IsEventualIdentity e E_euler := by
  refine FAlgebroid.IsEulerSection.isEventualIdentity hE (isIdentitySection_tangentFAlgebroid he) ?_
  simpa only [FM.tangentFAlgebroid_toCommAssocAlgebroid] using hinv
end ImplicitFM

section Regularity
variable [T2Space M]
section ExplicitFM
variable (FM : FManifold I M)
/-- `E_euler` is **regular at `x : M`** on `FM` if `v ↦ E_euler(x) · v` is cyclic on `T_x M`. -/
def IsRegularAt (E_euler : VF) (x : M) : Prop := FM.toCommAssocAlgebroid.IsRegularAt E_euler x

/-- Definitional unfolding of `FManifold.IsRegularAt`. -/
theorem isRegularAt_def (E_euler : VF) (x : M) :
    FM.IsRegularAt E_euler x = FM.toCommAssocAlgebroid.IsRegularAt E_euler x := (rfl)

/-- Logical characterization of `FManifold.IsRegularAt`. -/
@[simp, grind =] theorem isRegularAt_iff (E_euler : VF) (x : M) :
    FM.IsRegularAt E_euler x ↔ FM.toCommAssocAlgebroid.IsRegularAt E_euler x := Iff.rfl

/-- Minimal-equals-characteristic-polynomial criterion for `FManifold.IsRegularAt`. -/
theorem isRegularAt_iff_minpoly_eq_charpoly (E_euler : VF) (x : M) :
    FM.IsRegularAt E_euler x ↔
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I : M → Type _) x
      minpoly ℝ (FM.bundleMul x (E_euler x)).toLinearMap =
        (FM.bundleMul x (E_euler x)).toLinearMap.charpoly :=
  FM.toCommAssocAlgebroid.isRegularAt_iff_minpoly_eq_charpoly E_euler x

/-- `(FM, E_euler)` is **everywhere regular** if `FM.IsRegularAt E_euler x` holds at all `x`. -/
def IsRegular (E_euler : VF) : Prop := ∀ x : M, FM.IsRegularAt E_euler x

/-- Definitional unfolding of `FManifold.IsRegular`. -/
theorem isRegular_def (E_euler : VF) : FM.IsRegular E_euler = ∀ x : M, FM.IsRegularAt E_euler x :=
  (rfl)

/-- Logical characterization of `FManifold.IsRegular`. -/
@[grind =] theorem isRegular_iff (E_euler : VF) :
    FM.IsRegular E_euler ↔ ∀ x : M, FM.IsRegularAt E_euler x := Iff.rfl

/-- `(FM, E_euler)` is **generically regular** if `interior {x | FM.IsRegularAt E_euler x}` is
dense in `M`. -/
def IsGenericallyRegular (E_euler : VF) : Prop :=
  Dense (interior {x : M | FM.IsRegularAt E_euler x})

/-- Definitional unfolding of `FManifold.IsGenericallyRegular`. -/
theorem isGenericallyRegular_def (E_euler : VF) :
    FM.IsGenericallyRegular E_euler = Dense (interior {x : M | FM.IsRegularAt E_euler x}) := (rfl)

/-- Logical characterization of `FManifold.IsGenericallyRegular`. -/
@[simp, grind =] theorem isGenericallyRegular_iff (E_euler : VF) :
    FM.IsGenericallyRegular E_euler ↔ Dense (interior {x : M | FM.IsRegularAt E_euler x}) := Iff.rfl
end ExplicitFM
/-- Unit cyclic-vector criterion for `FManifold.IsRegularAt` when `FM` has identity `e`. -/
theorem isRegularAt_iff_isCyclicVector {FM : FManifold I M} {e : VF} (he : FM.IsIdentitySection e)
    (E_euler : VF) (x : M) : FM.IsRegularAt E_euler x ↔
      Module.End.IsCyclicVector (FM.bundleMul x (E_euler x)).toLinearMap (e x) :=
  he.isRegularAt_iff_isCyclicVector E_euler x

/-- Every everywhere-regular `F`-manifold `(FM, E_euler)` is generically regular. -/
theorem IsRegular.isGenericallyRegular {FM : FManifold I M} {E_euler : VF}
    (hReg : FM.IsRegular E_euler) : FM.IsGenericallyRegular E_euler := by
  have huniv : {x : M | FM.IsRegularAt E_euler x} = Set.univ :=
    Set.eq_univ_of_forall ((FM.isRegular_iff E_euler).1 hReg)
  rw [isGenericallyRegular_iff, huniv, interior_univ]; exact dense_univ
end Regularity
end ManifoldEulerAndRegularity
end PaperLib.Manifold.FManifold
end EulerAndRegularity
end MainTheory

/-! ### 6. Nontrivial Non-Transposed Rank-2 Jordan `F`-Manifold Benchmark Witnesses on `ℝ × ℝ` -/

namespace PaperLib.Manifold.JordanFManifold
section JordanPlaneWitness
open PaperLib.Manifold.FManifold
local notation "Plane" => ℝ × ℝ
local notation "IPlane" => 𝓘(ℝ, ℝ × ℝ)
local notation "CP" => C^∞⟮IPlane, Plane; ℝ⟯
local notation "VP" => Cₛ^∞⟮IPlane; Plane, (TangentSpace IPlane : Plane → Type _)⟯
private def jPair (f g : CP) : VP := ⟨fun p ↦ (f p, g p), contMDiff_vectorSpace_iff_contDiff.2
  ((contMDiff_iff_contDiff.1 f.contMDiff).prodMk (contMDiff_iff_contDiff.1 g.contMDiff))⟩

private def jProj (pr : Plane →L[ℝ] ℝ) : VP →ₗ[CP] CP where
  toFun X := ⟨fun p ↦ pr (X p),
    contMDiff_iff_contDiff.2 (pr.contDiff.comp (contMDiff_vectorSpace_iff_contDiff.1 X.contMDiff))⟩
  map_add' _ _ := by ext p; exact pr.map_add _ _
  map_smul' f X := ContMDiffMap.ext fun p ↦
    (congrArg pr (ContMDiffSection.smul_apply f X p)).trans (pr.map_smul (f p) (X p : Plane))

private abbrev jFst := jProj (ContinuousLinearMap.fst ℝ ℝ ℝ)

private abbrev jSnd := jProj (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] private theorem jFst_pair (f g : CP) : jFst (jPair f g) = f := by ext p; rfl

@[simp] private theorem jSnd_pair (f g : CP) : jSnd (jPair f g) = g := by ext p; rfl

@[simp] private theorem jPair_apply (f g : CP) (p : Plane) : (jPair f g p : Plane) = (f p, g p) :=
  (rfl)

private theorem jPlane_ext {X Y : VP} (h1 : jFst X = jFst Y) (h2 : jSnd X = jSnd Y) : X = Y :=
  ContMDiffSection.ext fun p ↦ Prod.ext (congrArg (· p) h1) (congrArg (· p) h2)

private def jordanPlaneCommAssoc :
    CommAssocAlgebroid IPlane Plane (TangentSpace IPlane : Plane → Type _) where
  mul := LinearMap.mk₂ CP (fun X Y ↦ jPair (jFst X * jFst Y) (jFst X * jSnd Y + jSnd X * jFst Y))
    (fun _ _ _ ↦ jPlane_ext (by simp [add_mul]) (by simp; ring))
    (fun _ _ _ ↦ jPlane_ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring))
    (fun _ _ _ ↦ jPlane_ext (by simp [mul_add]) (by simp; ring))
    (fun _ _ _ ↦ jPlane_ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring))
  mul_comm _ _ := jPlane_ext (by simp; ring) (by simp; ring)
  mul_assoc _ _ _ := jPlane_ext (by simp; ring) (by simp; ring)

private def jE₁ : VP := jPair 1 0

private def jE₂ : VP := jPair 0 1

private def jCoord₁ : CP :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff⟩

private def jCoord₂ : CP :=
  ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff⟩

private abbrev jDeriv (E₀ : VP) :=
  vectorFieldDerivation ((LieAlgebroid.tangent IPlane Plane).anchorField E₀)

private theorem jPlane_bracket_eq (A B : VP) :
    (LieAlgebroid.tangent IPlane Plane).bracket A B = jPair
      (jFst A * jDeriv jE₁ (jFst B) + jSnd A * jDeriv jE₂ (jFst B) -
        jFst B * jDeriv jE₁ (jFst A) - jSnd B * jDeriv jE₂ (jFst A))
      (jFst A * jDeriv jE₁ (jSnd B) + jSnd A * jDeriv jE₂ (jSnd B) -
        jFst B * jDeriv jE₁ (jSnd A) - jSnd B * jDeriv jE₂ (jSnd A)) := by
  have he₁₂ : (LieAlgebroid.tangent IPlane Plane).bracket jE₁ jE₂ = 0 := by
    ext p; rw [LieAlgebroid.tangent_bracket_apply]
    exact VectorField.mlieBracket_const_model_space ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) p
  have he₂₁ : (LieAlgebroid.tangent IPlane Plane).bracket jE₂ jE₁ = 0 := by
    rw [LieAlgebroid.bracket_swap, he₁₂, neg_zero]
  have had (E₀ : VP) (f : CP) :
      (LieAlgebroid.tangent IPlane Plane).anchorDeriv E₀ f = jDeriv E₀ f := by
    ext p; rw [LieAlgebroid.anchorDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      LieAlgebroid.anchorField_apply]
  have hdec (S : VP) : S = jFst S • jE₁ + jSnd S • jE₂ :=
    jPlane_ext (by simp [jE₁, jE₂]) (by simp [jE₁, jE₂])
  conv_lhs => rw [hdec A, hdec B]
  simp only [map_add, LinearMap.add_apply, LieAlgebroid.bracket_smul_left,
    LieAlgebroid.bracket_smul_right, LieAlgebroid.bracket_self, smul_zero]
  rw [he₁₂, he₂₁]; simp only [smul_zero, LieAlgebroid.anchorDeriv_smul_left]; simp only [had]
  exact jPlane_ext (by simp [jE₁, jE₂, smul_eq_mul]; ring) (by simp [jE₁, jE₂, smul_eq_mul]; ring)

private theorem jDeriv_coord : jDeriv jE₁ jCoord₁ = 1 ∧ jDeriv jE₁ jCoord₂ = 0 ∧
    jDeriv jE₂ jCoord₁ = 0 ∧ jDeriv jE₂ jCoord₂ = 1 := by
  have eval_clm (L : Plane →L[ℝ] ℝ) (E₀ : VP) (v : Plane) (hv : ∀ p, (E₀ p : Plane) = v) :
      jDeriv E₀ (⟨L, L.contMDiff⟩ : CP) = (⟨fun _ ↦ L v, contMDiff_const⟩ : CP) := by
    let fL : CP := ⟨L, L.contMDiff⟩; change jDeriv E₀ fL = (⟨fun _ ↦ L v, contMDiff_const⟩ : CP)
    ext p; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorField_apply,
      LieAlgebroid.tangent_anchor_apply, mvfderiv_eq_fderiv_apply]
    change fderiv ℝ L p (E₀ p : Plane) = L v; rw [L.fderiv, hv p]
  exact ⟨eval_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) jE₁ (1, 0) fun _ ↦ rfl,
    eval_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) jE₁ (1, 0) fun _ ↦ rfl,
    eval_clm (ContinuousLinearMap.fst ℝ ℝ ℝ) jE₂ (0, 1) fun _ ↦ rfl,
    eval_clm (ContinuousLinearMap.snd ℝ ℝ ℝ) jE₂ (0, 1) fun _ ↦ rfl⟩

/-- Canonical non-transposed rank-2 Jordan-block `F`-manifold on `ℝ × ℝ` with tangent product
`(a₁, a₂) ∘ (b₁, b₂) = (a₁ b₁, a₁ b₂ + a₂ b₁)`. -/
def jordanPlane : FManifold IPlane Plane where
  toCommAssocAlgebroid := jordanPlaneCommAssoc
  hertlingManin X Y Z W := jPlane_ext
    (by simp only [map_sub, map_add, jordanPlaneCommAssoc, LinearMap.mk₂_apply,
          jPlane_bracket_eq, jFst_pair, jSnd_pair, Derivation.leibniz, smul_eq_mul]; ring)
    (by simp only [map_sub, map_add, jordanPlaneCommAssoc, LinearMap.mk₂_apply,
          jPlane_bracket_eq, jFst_pair, jSnd_pair, Derivation.leibniz, smul_eq_mul]; ring)

/-- Pointwise multiplication formula in `JordanFManifold.jordanPlane`. -/
@[simp, grind =] theorem jordanPlane_mul_apply (X Y : VP) (p : Plane) :
    (jordanPlane.mul X Y p : Plane) =
      ((X p : Plane).1 * (Y p : Plane).1,
        (X p : Plane).1 * (Y p : Plane).2 + (X p : Plane).2 * (Y p : Plane).1) := (rfl)

/-- Constant identity vector field `e = (1, 0)` of `JordanFManifold.jordanPlane`. -/
def jordanPlaneIdentity : VP := jE₁

/-- Pointwise evaluation of `JordanFManifold.jordanPlaneIdentity`. -/
@[simp, grind =] theorem jordanPlaneIdentity_apply (p : Plane) :
    (jordanPlaneIdentity p : Plane) = (1, 0) := (rfl)

/-- Canonical Euler vector field `E(u₁, u₂) = (u₁, u₂)` of `JordanFManifold.jordanPlane`. -/
def jordanPlaneEuler : VP := jPair jCoord₁ jCoord₂

/-- Pointwise evaluation of `JordanFManifold.jordanPlaneEuler`. -/
@[simp, grind =] theorem jordanPlaneEuler_apply (p : Plane) :
    (jordanPlaneEuler p : Plane) = p := (rfl)

/-- Smooth vector field `W(u₁, u₂) = (u₂, 0)` failing to be a pseudoeventual identity. -/
def jordanPlaneNonPseudoeventual : VP := jPair jCoord₂ 0

/-- Pointwise evaluation of `JordanFManifold.jordanPlaneNonPseudoeventual`. -/
@[simp, grind =] theorem jordanPlaneNonPseudoeventual_apply (p : Plane) :
    (jordanPlaneNonPseudoeventual p : Plane) = (p.2, 0) := (rfl)

/-- `jordanPlaneIdentity` is an identity vector field of `jordanPlane`. -/
theorem jordanPlaneIdentity_isIdentity : jordanPlane.IsIdentitySection jordanPlaneIdentity :=
  (jordanPlane.isIdentitySection_iff jordanPlaneIdentity).2 fun X ↦ jPlane_ext
    (by simp [jordanPlane, jordanPlaneCommAssoc, jordanPlaneIdentity, jE₁])
    (by simp [jordanPlane, jordanPlaneCommAssoc, jordanPlaneIdentity, jE₁])

/-- The 2-dimensional `F`-manifold `jordanPlane` is not transposed. -/
theorem not_isTransposed_jordanPlane_tangentFAlgebroid :
    ¬ jordanPlane.tangentFAlgebroid.IsTransposed := by
  rw [jordanPlane.isTransposed_tangentFAlgebroid_iff_of_nontrivial jordanPlaneIdentity_isIdentity]
  simp [Module.finrank_prod]

/-- `jordanPlaneEuler` (`E(u₁, u₂) = (u₁, u₂)`) is an Euler vector field of `jordanPlane`. -/
theorem jordanPlaneEuler_isEulerField : jordanPlane.IsEulerField jordanPlaneEuler := by
  rw [isEulerField_iff, FAlgebroid.isEulerSection_iff]; intro X Y
  obtain ⟨h11, h12, h21, h22⟩ := jDeriv_coord
  rw [jordanPlane.tangentFAlgebroid.hertlingManinTensor_def]
  exact jPlane_ext
    (by simp only [jordanPlane, FManifold.tangentFAlgebroid_toLieAlgebroid,
          FManifold.tangentFAlgebroid_toCommAssocAlgebroid, jordanPlaneCommAssoc,
          jordanPlaneEuler, map_sub, map_add, LinearMap.mk₂_apply, jPlane_bracket_eq,
          jFst_pair, jSnd_pair, h11, h12, h21, h22, Derivation.leibniz, smul_eq_mul]; ring)
    (by simp only [jordanPlane, FManifold.tangentFAlgebroid_toLieAlgebroid,
          FManifold.tangentFAlgebroid_toCommAssocAlgebroid, jordanPlaneCommAssoc,
          jordanPlaneEuler, map_sub, map_add, LinearMap.mk₂_apply, jPlane_bracket_eq,
          jFst_pair, jSnd_pair, h11, h12, h21, h22, Derivation.leibniz, smul_eq_mul]; ring)

/-- `[e, E] = e` on `jordanPlane`. -/
theorem jordanPlane_bracket_identity_euler :
    (LieAlgebroid.tangent IPlane Plane).bracket jordanPlaneIdentity jordanPlaneEuler =
      jordanPlaneIdentity :=
  jordanPlaneEuler_isEulerField.bracket_identity jordanPlaneIdentity_isIdentity

/-- `jordanPlaneEuler` is a pseudoeventual identity of `jordanPlane`. -/
theorem jordanPlaneEuler_isPseudoeventualIdentity :
    jordanPlane.IsPseudoeventualIdentity jordanPlaneIdentity jordanPlaneEuler :=
  jordanPlaneEuler_isEulerField.isPseudoeventualIdentity jordanPlaneIdentity_isIdentity

/-- `jordanPlane` is regular at `p = (u₁, u₂)` with respect to `jordanPlaneEuler` iff `u₂ ≠ 0`. -/
theorem jordanPlane_isRegularAt_iff (p : Plane) :
    jordanPlane.IsRegularAt jordanPlaneEuler p ↔ p.2 ≠ 0 := by
  rw [jordanPlane.isRegularAt_iff_isCyclicVector jordanPlaneIdentity_isIdentity]
  let eqv : TangentSpace IPlane p ≃ₗ[ℝ] Plane :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toLinearEquiv
  let L : Module.End ℝ (TangentSpace IPlane p) :=
    (jordanPlane.bundleMul p (jordanPlaneEuler p)).toLinearMap
  let f : Module.End ℝ Plane := eqv.conj L
  rw [(eqv.isCyclicVector_conj_iff (f := L) (v := jordanPlaneIdentity p)).symm]
  have hf_apply (b : Plane) : f b = (p.1 * b.1, p.1 * b.2 + p.2 * b.1) := by
    let B : VP := jPair (ContMDiffMap.const b.1) (ContMDiffMap.const b.2)
    change eqv (jordanPlane.bundleMul p (jordanPlaneEuler p) (B p)) = _
    rw [jordanPlane.bundleMul_apply jordanPlaneEuler B p]; rfl
  refine ⟨fun hCyc hu₂ ↦ ?_, fun hu₂ ↦ ?_⟩
  · have hpow_snd (n : ℕ) : ((f ^ n) (1, 0)).2 = 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, hf_apply, ih, hu₂]; ring
    let S : Submodule ℝ Plane := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
    have hle : f.krylovSubmodule (1, 0) ≤ S := by
      rw [Module.End.krylovSubmodule_def, Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact hpow_snd n
    rw [(Module.End.isCyclicVector_def f (1, 0)).1 hCyc] at hle
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ S := hle Submodule.mem_top
    change ((0 : ℝ), (1 : ℝ)).2 = 0 at hmem; norm_num at hmem
  · rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]; rintro ⟨a, b⟩ -
    let c₂ : ℝ := b * p.2⁻¹; let c₁ : ℝ := a - c₂ * p.1
    have hv : (a, b) = c₁ • ((f ^ 0) (1, 0)) + c₂ • ((f ^ 1) (1, 0)) := by
      rw [pow_zero, one_apply_eq_self, pow_one, hf_apply]; ext <;> dsimp [c₁, c₂]
      · ring
      · simp [mul_assoc, inv_mul_cancel₀ hu₂]
    rw [hv]; exact add_mem (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c₂ (Submodule.subset_span ⟨1, rfl⟩))

/-- `jordanPlane` with Euler field `jordanPlaneEuler` is generically regular on `ℝ × ℝ`. -/
theorem jordanPlaneEuler_isGenericallyRegular :
    jordanPlane.IsGenericallyRegular jordanPlaneEuler := by
  rw [isGenericallyRegular_iff]
  have hset : {p : Plane | jordanPlane.IsRegularAt jordanPlaneEuler p} = {p : Plane | p.2 ≠ 0} :=
    Set.ext jordanPlane_isRegularAt_iff
  rw [hset, (show IsOpen {p : Plane | p.2 ≠ 0} from isOpen_ne.preimage continuous_snd).interior_eq,
    Metric.dense_iff]; intro p ε hε
  by_cases hp : p.2 ≠ 0
  · exact ⟨p, Metric.mem_ball_self hε, hp⟩
  · push Not at hp; refine ⟨(p.1, ε / 2), ?_, ne_of_gt (half_pos hε)⟩
    rw [Metric.mem_ball, Prod.dist_eq, hp]
    simp only [dist_self, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε),
      max_eq_right (le_of_lt (half_pos hε))]; exact half_lt_self hε

/-- `jordanPlane` with Euler field `jordanPlaneEuler` is not everywhere regular on `ℝ × ℝ`. -/
theorem not_isRegular_jordanPlaneEuler : ¬ jordanPlane.IsRegular jordanPlaneEuler := by
  rw [FManifold.isRegular_iff]; exact fun h ↦ (jordanPlane_isRegularAt_iff (0, 0)).1 (h (0, 0)) rfl

/-- `jordanPlaneNonPseudoeventual` (`W(u₁, u₂) = (u₂, 0)`) is not a pseudoeventual identity. -/
theorem not_isPseudoeventualIdentity_jordanPlaneNonPseudoeventual :
    ¬ jordanPlane.IsPseudoeventualIdentity jordanPlaneIdentity jordanPlaneNonPseudoeventual := by
  rw [isPseudoeventualIdentity_iff, FAlgebroid.isPseudoeventualIdentity_iff]; intro h
  obtain ⟨_, _, _, h22⟩ := jDeriv_coord
  have h2 := congrArg (fun S : VP ↦ (S (0, 0) : Plane).2) (h jE₂ jE₂)
  rw [jordanPlane.tangentFAlgebroid.hertlingManinTensor_def] at h2
  have hmul0 : jordanPlane.tangentFAlgebroid.mul jE₂ jE₂ = 0 := jPlane_ext
    (by simp [jordanPlane, jordanPlaneCommAssoc, jE₂])
    (by simp [jordanPlane, jordanPlaneCommAssoc, jE₂])
  have hrhs0 : jordanPlane.tangentFAlgebroid.mul
      (jordanPlane.tangentFAlgebroid.mul
        (jordanPlane.tangentFAlgebroid.bracket jordanPlaneIdentity jordanPlaneNonPseudoeventual)
        jE₂) jE₂ = 0 := by rw [jordanPlane.tangentFAlgebroid.mul_assoc, hmul0, map_zero]
  rw [hmul0, map_zero, zero_sub, hrhs0] at h2
  have hbr : jordanPlane.tangentFAlgebroid.bracket jordanPlaneNonPseudoeventual jE₂ = -jE₁ := by
    rw [show jordanPlane.tangentFAlgebroid.bracket =
        (LieAlgebroid.tangent IPlane Plane).bracket from
      congrArg LieAlgebroid.bracket jordanPlane.tangentFAlgebroid_toLieAlgebroid, jPlane_bracket_eq]
    have hfw : jFst jordanPlaneNonPseudoeventual = jCoord₂ := jFst_pair _ _
    have hsw : jSnd jordanPlaneNonPseudoeventual = 0 := jSnd_pair _ _
    have hf2 : jFst jE₂ = 0 := jFst_pair 0 1; have hs2 : jSnd jE₂ = 1 := jSnd_pair 0 1
    have hd01 : jDeriv jE₁ (0 : CP) = 0 := map_zero _
    have hd02 : jDeriv jE₂ (0 : CP) = 0 := map_zero _
    have hd11 : jDeriv jE₁ (1 : CP) = 0 := Derivation.map_one_eq_zero _
    have hd12 : jDeriv jE₂ (1 : CP) = 0 := Derivation.map_one_eq_zero _
    exact jPlane_ext (by rw [jFst_pair, hfw, hsw, hf2, hs2, hd01, hd02, h22]; simp [jE₁])
      (by rw [jSnd_pair, hfw, hsw, hf2, hs2, hd11, hd12, hd01, hd02]; simp [jE₁])
  have hm12 : jordanPlane.tangentFAlgebroid.mul (-jE₁) jE₂ = -jE₂ := by
    rw [map_neg, LinearMap.neg_apply, show jordanPlane.tangentFAlgebroid.mul = jordanPlane.mul from
      congrArg CommAssocAlgebroid.mul jordanPlane.tangentFAlgebroid_toCommAssocAlgebroid]
    exact congrArg Neg.neg (jordanPlaneIdentity_isIdentity.mul_left jE₂)
  have hm21 : jordanPlane.tangentFAlgebroid.mul jE₂ (-jE₁) = -jE₂ := by
    rw [jordanPlane.tangentFAlgebroid.mul_comm, hm12]
  rw [hbr, hm12, hm21, neg_neg, sub_neg_eq_add] at h2
  change (jE₂ (0, 0) : Plane).2 + (jE₂ (0, 0) : Plane).2 = 0 at h2; simp [jE₂] at h2
end JordanPlaneWitness
end PaperLib.Manifold.JordanFManifold

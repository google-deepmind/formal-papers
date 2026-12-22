module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebra
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebraBridge
public import PaperLib.LinearAlgebra.BilinearForm.HyperbolicSignature

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Timorin--McMullen Facet Pullback, Hard Lefschetz Step, and Hodge--Riemann Base Cases

This module develops the Hard Lefschetz and Hodge--Riemann inductive engine on McMullen's polytope
algebra for `Convex.SimplePolytopeType n N`: graded quotients, Lefschetz powers, primitive
subspaces, and Lefschetz bilinear forms; the facet pullback homomorphism and exact adjoint
expansion; Timorin's Hard Lefschetz step (`satisfiesHardLefschetz_of_facets_hodgeRiemann`);
homotopy transfer (`satisfiesHodgeRiemann_of_cone_connected`); base cases in dimensions `1`, `2`,
`3`, and arbitrary-dimension simplices; and non-degenerate witnesses on `squareSimplePolytopeType`.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.Convex
open PaperLib _root_.Convex

open Filter MeasureTheory
open scoped ENNReal Pointwise RealInnerProductSpace Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Part 1: Graded quotients, Lefschetz powers, primitive subspaces, and bilinear forms -/

/-- The degree-`k` homogeneous piece of `ℝ[X_0, ..., X_{N-1}] / I` as an `ℝ`-vector space. For
`N = m + 1`, this is definitionally equal to `homogeneousQuotient m I k`. -/
abbrev gradedQuotient (N : ℕ) (I : Ideal (MvPolynomial (Fin N) ℝ)) (k : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin N) ℝ k ⧸
    (I.restrictScalars ℝ).comap (MvPolynomial.homogeneousSubmodule (Fin N) ℝ k).subtype

/-- The linear form `∑ i, h i • X i` in `MvPolynomial (Fin N) ℝ`. For `N = m + 1`, this is
definitionally equal to `supportLinearForm h`. -/
@[expose] noncomputable def supportLinearFormN {N : ℕ} (h : Fin N → ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ i : Fin N, h i • MvPolynomial.X i

theorem supportLinearFormN_def {N : ℕ} (h : Fin N → ℝ) :
    supportLinearFormN h = ∑ i : Fin N, h i • MvPolynomial.X i := rfl

/-- `supportLinearFormN h` is homogeneous of degree `1`. -/
theorem isHomogeneous_supportLinearFormN {N : ℕ} (h : Fin N → ℝ) :
    (supportLinearFormN h).IsHomogeneous 1 := by
  have h1 := TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule h 1
  rw [pow_one] at h1; exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp h1

/-- The `r`-th power `(supportLinearFormN h) ^ r` is homogeneous of degree `r`. -/
theorem isHomogeneous_supportLinearFormN_pow {N : ℕ} (h : Fin N → ℝ) (r : ℕ) :
    ((supportLinearFormN h) ^ r).IsHomogeneous r :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mp
    (TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule h r)

private lemma eq_supportLinearFormN_of_isHomogeneous_one {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous 1) :
    P = supportLinearFormN (fun i : Fin N ↦ P.coeff (Finsupp.single i 1)) := by
  conv_lhs =>
    rw [← MvPolynomial.homogeneousComponent_eq_self hP,
      MvPolynomial.homogeneousComponent_one_eq_sum]
  rfl

/-- Every degree-`k` piece `gradedQuotient N I k` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_gradedQuotient (N : ℕ) (I : Ideal (MvPolynomial (Fin N) ℝ)) (k : ℕ) :
    Module.Finite ℝ (gradedQuotient N I k) :=
  have := Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin N) ℝ k)
  Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

private lemma mem_comap_ann_iff {n N k : ℕ} (T : SimplePolytopeType n N)
    (P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    P ∈ ((polytopeAnnIdeal T).restrictScalars ℝ).comap
        (MvPolynomial.homogeneousSubmodule (Fin N) ℝ k).subtype ↔
      polyDiffOp P.val (volumePoly T) = 0 :=
  (mem_polytopeAnnIdeal_iff T)

private noncomputable def liftGradedBilin {n N j k : ℕ} (T : SimplePolytopeType n N)
    (c : ℝ) (M : MvPolynomial (Fin N) ℝ) :
    gradedQuotient N (polytopeAnnIdeal T) j →ₗ[ℝ]
      gradedQuotient N (polytopeAnnIdeal T) k →ₗ[ℝ] ℝ := by
  let raw : MvPolynomial.homogeneousSubmodule (Fin N) ℝ j →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin N) ℝ k →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦
        { toFun := fun Q ↦
            c * MvPolynomial.constantCoeff (polyDiffOp (M * P.val * Q.val) (volumePoly T))
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext Q; simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by ext Q; simp; ring }
  let liftR : MvPolynomial.homogeneousSubmodule (Fin N) ℝ j →ₗ[ℝ]
      gradedQuotient N (polytopeAnnIdeal T) k →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ Submodule.liftQ _ (raw P) fun Q hQ ↦ by
        change c * MvPolynomial.constantCoeff (polyDiffOp (M * P.val * Q.val) (volumePoly T)) = 0
        rw [map_mul, mul_apply_eq_comp, ((mem_comap_ann_iff T) Q).mp hQ, map_zero, map_zero,
          mul_zero]
      map_add' := fun P₁ P₂ ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ by
        change raw (P₁ + P₂) Q = raw P₁ Q + raw P₂ Q; rw [map_add, LinearMap.add_apply]
      map_smul' := fun a P ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ by
        change raw (a • P) Q = a * raw P Q; rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  exact Submodule.liftQ _ liftR fun P hP ↦ LinearMap.ext fun y ↦
    Submodule.Quotient.induction_on _ y fun Q ↦ by
      change c * MvPolynomial.constantCoeff (polyDiffOp (M * P.val * Q.val) (volumePoly T)) = 0
      rw [show M * P.val * Q.val = (M * Q.val) * P.val by ring, map_mul, mul_apply_eq_comp,
        ((mem_comap_ann_iff T) P).mp hP, map_zero, map_zero, mul_zero]

/-- The degree-`n` Poincaré duality bilinear pairing on `gradedQuotient N T.polytopeAnnIdeal`. -/
noncomputable def gradedPairing {n N : ℕ} (T : SimplePolytopeType n N) (k : ℕ) :
    gradedQuotient N (polytopeAnnIdeal T) k →ₗ[ℝ]
      gradedQuotient N (polytopeAnnIdeal T) (n - k) →ₗ[ℝ] ℝ :=
  (liftGradedBilin T) 1 1

@[simp, grind =]
theorem gradedPairing_apply {n N : ℕ} (T : SimplePolytopeType n N) (k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k)
    (Q : MvPolynomial.homogeneousSubmodule (Fin N) ℝ (n - k)) :
    (gradedPairing T) k (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      MvPolynomial.constantCoeff (polyDiffOp (P.val * Q.val) (volumePoly T)) := by
  change (1 : ℝ) * MvPolynomial.constantCoeff (polyDiffOp (1 * P.val * Q.val) (volumePoly T)) = _
  simp only [one_mul]

/-- On `SimplePolytopeType n (m + 1)`, `gradedPairing` coincides with `polytopePairing`. -/
theorem gradedPairing_eq_polytopePairing {n m : ℕ} (T : SimplePolytopeType n (m + 1)) (k : ℕ) :
    (gradedPairing T) k = (polytopePairing T) k :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦
    LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun _ ↦ by
      rw [gradedPairing_apply, polytopePairing_apply]

/-- Left nondegeneracy of `T.gradedPairing k` for `k ≤ n`. -/
theorem gradedPairing_injective_left {n N k : ℕ} (T : SimplePolytopeType n N) (hk : k ≤ n) :
    Function.Injective ((gradedPairing T) k) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]; refine ((mem_comap_ann_iff T) P).mpr ?_
  let R : MvPolynomial (Fin N) ℝ := polyDiffOp P.val (volumePoly T)
  have h0 : (gradedPairing T) k (Submodule.Quotient.mk P)
      (Submodule.Quotient.mk ⟨R, isHomogeneous_polyDiffOp P.property
          (isHomogeneous_volumePoly T) hk⟩) =
      0 := by rw [hx]; rfl
  rw [gradedPairing_apply, mul_comm, map_mul, mul_apply_eq_comp] at h0
  exact constantCoeff_polyDiffOp_self_eq_zero_iff.mp h0

/-- Poincaré duality symmetry for the graded quotients of `T.polytopeAnnIdeal`. -/
theorem finrank_gradedQuotient_symm {n N k : ℕ} (T : SimplePolytopeType n N) (hk : k ≤ n) :
    Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) k) =
      Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) (n - k)) := by
  have hle : ∀ j ≤ n, Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) j) ≤
      Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) (n - j)) := fun j hj ↦ by
    have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) j
    have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) (n - j)
    have h1 := LinearMap.finrank_le_finrank_of_injective ((gradedPairing_injective_left T) hj)
    rwa [Subspace.dual_finrank_eq] at h1
  have h2 := hle (n - k) (Nat.sub_le n k); rw [Nat.sub_sub_self hk] at h2
  exact le_antisymm (hle k hk) h2

/-- Iterated Lefschetz multiplication by `(supportLinearFormN h) ^ r` from degree `k` to
degree `k + r` on `gradedQuotient N T.polytopeAnnIdeal`. -/
noncomputable def lefschetzPowMap {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k r : ℕ) :
    gradedQuotient N (polytopeAnnIdeal T) k →ₗ[ℝ]
      gradedQuotient N (polytopeAnnIdeal T) (k + r) := by
  let Lr := (supportLinearFormN h) ^ r
  have hLr : Lr.IsHomogeneous r := isHomogeneous_supportLinearFormN_pow h r
  let raw : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k →ₗ[ℝ]
      gradedQuotient N (polytopeAnnIdeal T) (k + r) :=
    { toFun := fun P ↦ Submodule.Quotient.mk
        ⟨Lr * P.val, by simpa [Nat.add_comm] using hLr.mul P.property⟩
      map_add' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp }
  refine Submodule.liftQ _ raw fun P hP ↦ ?_
  change Submodule.Quotient.mk (⟨Lr * P.val, by simpa [Nat.add_comm] using hLr.mul P.property⟩ :
    MvPolynomial.homogeneousSubmodule (Fin N) ℝ (k + r)) = 0
  rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mul_mem_left (polytopeAnnIdeal T) Lr hP

@[simp, grind =]
theorem lefschetzPowMap_apply {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k r : ℕ) (P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    (lefschetzPowMap T) h k r (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk ⟨(supportLinearFormN h) ^ r * P.val,
        by simpa [Nat.add_comm] using
            (isHomogeneous_supportLinearFormN_pow h r).mul P.property⟩ := by rfl

@[simp, grind =]
theorem lefschetzPowMap_zero {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (x : gradedQuotient N (polytopeAnnIdeal T) k) :
    (lefschetzPowMap T) h k 0 x = x := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [lefschetzPowMap_apply]; congr 1; apply Subtype.ext; simp

/-- For `N = m + 1`, `lefschetzPowMap h k 1` agrees with `lefschetzMulMap h k`. -/
theorem lefschetzPowMap_one_eq_lefschetzMulMap {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (h : Fin (m + 1) → ℝ) (k : ℕ) : (lefschetzPowMap T) h k 1 = (lefschetzMulMap T) h k :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ by
    rw [lefschetzPowMap_apply, lefschetzMulMap_apply]
    congr 1; apply Subtype.ext; dsimp only; rw [pow_one]; rfl

/-- The degree-`k` primitive subspace `P^k_h = ker(L_h^{n - 2k + 1})` (`2 * k ≤ n`). -/
noncomputable def primitiveSubspace {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (_hk : 2 * k ≤ n) : Submodule ℝ (gradedQuotient N (polytopeAnnIdeal T) k) :=
  LinearMap.ker ((lefschetzPowMap T) h k (n - 2 * k + 1))

theorem primitiveSubspace_def {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (hk : 2 * k ≤ n) :
    (primitiveSubspace T) h k hk = LinearMap.ker ((lefschetzPowMap T) h k (n - 2 * k + 1)) := by rfl

@[simp, grind =]
theorem mem_primitiveSubspace_iff {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (hk : 2 * k ≤ n) {x : gradedQuotient N (polytopeAnnIdeal T) k} :
    x ∈ (primitiveSubspace T) h k hk ↔ (lefschetzPowMap T) h k (n - 2 * k + 1) x = 0 := by rfl

/-- The degree-`k` Hodge--Riemann / Lefschetz symmetric bilinear form
`([P], [Q]) ↦ (-1)^k * constantCoeff (polyDiffOp (L_h^{n - 2k} * P * Q) V_T)`. -/
noncomputable def lefschetzBilinForm {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (_hk : 2 * k ≤ n) :
    LinearMap.BilinForm ℝ (gradedQuotient N (polytopeAnnIdeal T) k) :=
  (liftGradedBilin T) ((-1 : ℝ) ^ k) ((supportLinearFormN h) ^ (n - 2 * k))

@[simp, grind =]
theorem lefschetzBilinForm_apply {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (hk : 2 * k ≤ n) (P Q : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    (lefschetzBilinForm T) h k hk (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q) =
      (-1 : ℝ) ^ k * MvPolynomial.constantCoeff
        (polyDiffOp ((supportLinearFormN h) ^ (n - 2 * k) * P.val * Q.val) (volumePoly T)) := by rfl

/-- Symmetry of the Lefschetz bilinear form `T.lefschetzBilinForm h k hk`. -/
theorem isSymm_lefschetzBilinForm {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ)
    (k : ℕ) (hk : 2 * k ≤ n) : ((lefschetzBilinForm T) h k hk).IsSymm :=
  ⟨fun x y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [lefschetzBilinForm_apply, mul_right_comm]⟩

/-- Hard Lefschetz property at `h`: `L_h^{n - 2k} : A^k(T) → A^{n - k}(T)` is injective for
every `2 * k ≤ n`. -/
def SatisfiesHardLefschetz {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) : Prop :=
  ∀ k : ℕ, 2 * k ≤ n → Function.Injective ((lefschetzPowMap T) h k (n - 2 * k))

theorem satisfiesHardLefschetz_def {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) :
    (SatisfiesHardLefschetz T) h =
      ∀ k : ℕ, 2 * k ≤ n → Function.Injective ((lefschetzPowMap T) h k (n - 2 * k)) := by rfl

@[grind =]
theorem satisfiesHardLefschetz_iff {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) :
    (SatisfiesHardLefschetz T) h ↔
      ∀ k : ℕ, 2 * k ≤ n → Function.Injective ((lefschetzPowMap T) h k (n - 2 * k)) := by rfl

/-- Under `SatisfiesHardLefschetz h`, every smaller Lefschetz power `L_h^r` (`2 * k + r ≤ n`) is
injective on `A^k(T)`. -/
theorem SatisfiesHardLefschetz.injective_lefschetzPowMap_le {n N : ℕ}
    {T : SimplePolytopeType n N} {h : Fin N → ℝ} (hHL : (SatisfiesHardLefschetz T) h)
    {k r : ℕ} (hkr : 2 * k + r ≤ n) : Function.Injective ((lefschetzPowMap T) h k r) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx
  apply hHL k (by omega); rw [map_zero, lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
  change (supportLinearFormN h) ^ (n - 2 * k) * P.val ∈ (polytopeAnnIdeal T)
  rw [show n - 2 * k = (n - 2 * k - r) + r by omega, pow_add, mul_assoc]
  exact Ideal.mul_mem_left (polytopeAnnIdeal T) _ hx

/-- Under `SatisfiesHardLefschetz h`, single-step Lefschetz multiplication
`T.lefschetzMulMap h k : A^k(T) → A^{k+1}(T)` is injective for every `2 * k < n`. -/
theorem SatisfiesHardLefschetz.injective_lefschetzMulMap {n m : ℕ}
    {T : SimplePolytopeType n (m + 1)} {h : Fin (m + 1) → ℝ} (hHL : (SatisfiesHardLefschetz T) h)
    {k : ℕ} (hk : 2 * k < n) : Function.Injective ((lefschetzMulMap T) h k) := by
  rw [← (lefschetzPowMap_one_eq_lefschetzMulMap T) h k]
  exact hHL.injective_lefschetzPowMap_le (by omega)

/-- Hodge--Riemann relations at `h`: Hard Lefschetz holds together with strict positivity of
`T.lefschetzBilinForm h k hk` on nonzero primitive elements for all `2 * k ≤ n`. -/
def SatisfiesHodgeRiemann {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) : Prop :=
  (SatisfiesHardLefschetz T) h ∧
    ∀ (k : ℕ) (hk : 2 * k ≤ n) (x : gradedQuotient N (polytopeAnnIdeal T) k),
      x ∈ (primitiveSubspace T) h k hk → x ≠ 0 → 0 < (lefschetzBilinForm T) h k hk x x

theorem satisfiesHodgeRiemann_def {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) :
    (SatisfiesHodgeRiemann T) h =
      ((SatisfiesHardLefschetz T) h ∧
        ∀ (k : ℕ) (hk : 2 * k ≤ n) (x : gradedQuotient N (polytopeAnnIdeal T) k),
          x ∈ (primitiveSubspace T) h k hk → x ≠ 0 → 0 < (lefschetzBilinForm T) h k hk x x) := by
            rfl

@[grind =]
theorem satisfiesHodgeRiemann_iff {n N : ℕ} (T : SimplePolytopeType n N) (h : Fin N → ℝ) :
    (SatisfiesHodgeRiemann T) h ↔
      (SatisfiesHardLefschetz T) h ∧
        ∀ (k : ℕ) (hk : 2 * k ≤ n) (x : gradedQuotient N (polytopeAnnIdeal T) k),
          x ∈ (primitiveSubspace T) h k hk → x ≠ 0 → 0 < (lefschetzBilinForm T) h k hk x x := by rfl

/-- Kernel of `T.lefschetzBilinForm h k hk` equals `ker (T.lefschetzPowMap h k (n - 2k))`. -/
theorem ker_lefschetzBilinForm_eq_ker_lefschetzPowMap {n N : ℕ} (T : SimplePolytopeType n N)
    (h : Fin N → ℝ) (k : ℕ) (hk : 2 * k ≤ n) :
    ((lefschetzBilinForm T) h k hk).ker = LinearMap.ker ((lefschetzPowMap T) h k (n - 2 * k)) := by
  ext x; obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  constructor
  · intro hker; rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
    have hdeg : ((supportLinearFormN h) ^ (n - 2 * k) * P.val).IsHomogeneous (n - k) := by
      have h1 := (isHomogeneous_supportLinearFormN_pow h (n - 2 * k)).mul P.property
      rwa [show n - 2 * k + k = n - k by omega] at h1
    let y : gradedQuotient N (polytopeAnnIdeal T) (n - k) := Submodule.Quotient.mk ⟨_, hdeg⟩
    have hy0 : y = 0 := by
      apply (gradedPairing_injective_left T) (Nat.sub_le n k); rw [map_zero]
      refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun Q ↦ ?_
      have hQdeg : Q.val.IsHomogeneous k := by
          simpa [Nat.sub_sub_self (by omega : k ≤ n)] using Q.property
      have h0 := hker (Submodule.Quotient.mk ⟨Q.val, hQdeg⟩)
      rw [lefschetzBilinForm_apply] at h0; rw [gradedPairing_apply, LinearMap.zero_apply]
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k (by norm_num))
    have hy_ann := (Submodule.Quotient.mk_eq_zero _).mp hy0
    exact ((mem_comap_ann_iff T) _).mpr (((mem_comap_ann_iff T) _).mp hy_ann)
  · intro hpow y; obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hpow
    rw [lefschetzBilinForm_apply, mul_comm _ Q.val, map_mul, mul_apply_eq_comp,
      ((mem_comap_ann_iff T) _).mp hpow, map_zero, map_zero, mul_zero]

/-- On `L_h(A^k(T))`, the degree-`(k + 1)` Lefschetz bilinear form equals `-B_{T, h, k}`. -/
theorem lefschetzBilinForm_lefschetzPowMap_one {n N : ℕ} (T : SimplePolytopeType n N)
    (h : Fin N → ℝ) (k : ℕ) (hk : 2 * (k + 1) ≤ n)
    (x y : gradedQuotient N (polytopeAnnIdeal T) k) :
    (lefschetzBilinForm T) h (k + 1) hk ((lefschetzPowMap T) h k 1 x)
        ((lefschetzPowMap T) h k 1 y) = -(lefschetzBilinForm T) h k (by omega) x y := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [lefschetzPowMap_apply, lefschetzBilinForm_apply, pow_one]
  rw [pow_succ (-1 : ℝ) k, show (supportLinearFormN h) ^ (n - 2 * (k + 1)) *
      (supportLinearFormN h * P.val) * (supportLinearFormN h * Q.val) =
      (supportLinearFormN h) ^ (n - 2 * k) * P.val * Q.val by
        rw [show n - 2 * k = n - 2 * (k + 1) + 2 by omega, pow_add, sq]; ring]; ring

/-- Primitive elements in degree `k + 1` are orthogonal to `range (L_h : A^k → A^{k+1})`. -/
theorem lefschetzBilinForm_eq_zero_of_mem_primitiveSubspace {n N : ℕ} (T : SimplePolytopeType n N)
    (h : Fin N → ℝ) (k : ℕ) (hk : 2 * (k + 1) ≤ n)
    {x : gradedQuotient N (polytopeAnnIdeal T) (k + 1)}
    (hx : x ∈ (primitiveSubspace T) h (k + 1) hk) (y : gradedQuotient N (polytopeAnnIdeal T) k) :
    (lefschetzBilinForm T) h (k + 1) hk x ((lefschetzPowMap T) h k 1 y) = 0 := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [mem_primitiveSubspace_iff, lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx
  rw [lefschetzPowMap_apply, lefschetzBilinForm_apply]; dsimp only
  rw [pow_one, show (supportLinearFormN h) ^ (n - 2 * (k + 1)) * P.val *
      (supportLinearFormN h * Q.val) =
      Q.val * ((supportLinearFormN h) ^ (n - 2 * (k + 1) + 1) * P.val) by rw [pow_succ]; ring,
    map_mul, mul_apply_eq_comp, ((mem_comap_ann_iff T) _).mp hx, map_zero, map_zero, mul_zero]

/-! ### Part 2: Facet pullback homomorphism and exact adjoint identity -/

private lemma pderiv_polyDiffOp_comm_aux {N : ℕ} (i : Fin N) (A P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv i (polyDiffOp A P) = polyDiffOp A (MvPolynomial.pderiv i P) := by
  have h1 : MvPolynomial.pderiv i (polyDiffOp A P) =
      (polyDiffOp (MvPolynomial.X i) * polyDiffOp A) P := by
    rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
  have h2 : polyDiffOp A (MvPolynomial.pderiv i P) =
      (polyDiffOp A * polyDiffOp (MvPolynomial.X i)) P := by
    rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
  rw [h1, h2, ← polyDiffOp_mul, ← polyDiffOp_mul, mul_comm]

private lemma eval_aeval_eq_aux {M N : ℕ} (h : Fin N → ℝ)
    (f : Fin M → MvPolynomial (Fin N) ℝ) (Q : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.eval h (MvPolynomial.aeval f Q) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval h (f k)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP => simp [hP]

private lemma constantCoeff_aeval_linearFormOfLM {N M : ℕ}
    (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (G : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.constantCoeff (MvPolynomial.aeval (linearFormOfLM L) G) =
      MvPolynomial.constantCoeff G := by
  have h0 : ∀ k : Fin M, MvPolynomial.constantCoeff (linearFormOfLM L k) = 0 := fun k ↦ by
    rw [linearFormOfLM_def, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k _ => simp [map_mul, MvPolynomial.aeval_X, h0]

private lemma polyDiffOp_supportLinearFormN_apply {N : ℕ} (v : Fin N → ℝ)
    (P : MvPolynomial (Fin N) ℝ) :
    polyDiffOp (supportLinearFormN v) P = ∑ i : Fin N, v i • MvPolynomial.pderiv i P := by
  rw [supportLinearFormN_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, polyDiffOp_X]; rfl

private lemma pderiv_aeval_linearFormOfLM {N M : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (j : Fin N) (F : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval (linearFormOfLM L) F) =
      MvPolynomial.aeval (linearFormOfLM L)
        (polyDiffOp (supportLinearFormN (L (Pi.single j 1))) F) := by
  let f := linearFormOfLM L; let c := L (Pi.single j 1)
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      polyDiffOp_supportLinearFormN_apply]; simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hP, pderiv_linearFormOfLM,
      polyDiffOp_supportLinearFormN_apply, polyDiffOp_supportLinearFormN_apply]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, smul_add,
      Finset.sum_add_distrib, map_add, map_sum, map_smul, map_mul, MvPolynomial.aeval_X]
    have h1 : (∑ i : Fin M, c i • (MvPolynomial.aeval f P *
        MvPolynomial.aeval f (if k = i then (1 : MvPolynomial (Fin M) ℝ) else 0))) =
        MvPolynomial.aeval f P * MvPolynomial.C (c k) := by
      rw [Finset.sum_eq_single k]
      · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
      · intro i _ hik; simp [hik.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ i : Fin M, c i • (MvPolynomial.aeval f (MvPolynomial.pderiv i P) * f k)) =
        (∑ i : Fin M, c i • MvPolynomial.aeval f (MvPolynomial.pderiv i P)) * f k := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [MvPolynomial.smul_eq_C_mul]; ring
    rw [h1, h2]

/-- The algebra homomorphism `ℝ[X_0, ..., X_{N-1}] →ₐ[ℝ] ℝ[Y_0, ..., Y_{M-1}]` adjoint to
`T.facetHeightMap hn i`. -/
noncomputable def facetPullbackAlgHom {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i : Fin N) : MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin (T.neighborCount i)) ℝ :=
  MvPolynomial.aeval fun j ↦ supportLinearFormN (T.facetHeightMap hn i (Pi.single j 1))

@[simp, grind =]
theorem facetPullbackAlgHom_X {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i j : Fin N) : (facetPullbackAlgHom T) hn i (MvPolynomial.X j) =
      supportLinearFormN (T.facetHeightMap hn i (Pi.single j 1)) := by
  simp [facetPullbackAlgHom]

/-- `T.facetPullbackAlgHom hn i` maps `supportLinearFormN h` to
`supportLinearFormN (T.facetHeightMap hn i h)`. -/
@[simp, grind =]
theorem facetPullbackAlgHom_supportLinearFormN {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (i : Fin N) (h : Fin N → ℝ) :
    (facetPullbackAlgHom T) hn i (supportLinearFormN h) =
      supportLinearFormN (T.facetHeightMap hn i h) := by
  rw [supportLinearFormN_def, map_sum]
  simp_rw [map_smul, facetPullbackAlgHom_X, supportLinearFormN_def, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hh : h = ∑ j : Fin N, h j • Pi.single j (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hh, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.sum_smul]

/-- `T.facetPullbackAlgHom hn i` preserves homogeneity of every degree `k`. -/
theorem isHomogeneous_facetPullbackAlgHom {n N k : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i : Fin N) {P : MvPolynomial (Fin N) ℝ} (hP : P.IsHomogeneous k) :
    ((facetPullbackAlgHom T) hn i P).IsHomogeneous k := by
  rw [facetPullbackAlgHom]
  simpa only [one_mul] using hP.aeval (fun j ↦ supportLinearFormN (T.facetHeightMap hn i
    (Pi.single j 1))) fun _ ↦ isHomogeneous_supportLinearFormN _

/-- Multivariate chain rule: differential operators commute with `aeval (linearFormOfLM _)` via
`facetPullbackAlgHom`. -/
theorem polyDiffOp_aeval_facetHeightMap {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i : Fin N) (P : MvPolynomial (Fin N) ℝ)
    (F : MvPolynomial (Fin (T.neighborCount i)) ℝ) :
    polyDiffOp P (MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i)) F) =
      MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i))
        (polyDiffOp ((facetPullbackAlgHom T) hn i P) F) := by
  induction P using MvPolynomial.induction_on generalizing F with
  | C a =>
    rw [polyDiffOp_C, LinearMap.smul_apply, one_apply_eq_self, facetPullbackAlgHom,
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      LinearMap.smul_apply, one_apply_eq_self, map_smul]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X P j hP =>
    rw [polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_X]
    change polyDiffOp P (MvPolynomial.pderiv j
      (MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i)) F)) = _
    rw [pderiv_aeval_linearFormOfLM, hP, map_mul, facetPullbackAlgHom_X, polyDiffOp_mul,
      mul_apply_eq_comp]

/-- Exact differential-operator pullback identity on `pderiv i T.volumePoly`. -/
theorem polyDiffOp_pderiv_volumePoly {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) (P : MvPolynomial (Fin N) ℝ) :
    polyDiffOp P (MvPolynomial.pderiv i (volumePoly T)) =
      MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i))
        (polyDiffOp ((facetPullbackAlgHom T) hn i P) (volumePoly (T.facetType hn i))) := by
  rw [(pderiv_volumePoly T) hn hne i]
  exact (polyDiffOp_aeval_facetHeightMap T) hn i P (volumePoly (T.facetType hn i))

private lemma surjective_facetHeightMap_aux {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i : Fin N) : Function.Surjective (T.facetHeightMap hn i) := by
  classical
  intro y
  let h : Fin N → ℝ := fun j ↦
    if hj : ∃ l : Fin (T.neighborCount i), T.neighborIdx i l = j then
      T.facetNormalScale i hj.choose * y hj.choose else 0
  refine ⟨h, funext fun l ↦ ?_⟩
  have hi : h i = 0 := dite_eq_right_iff.mpr fun ⟨l', hl'⟩ ↦ absurd hl' (T.neighborIdx_ne i l')
  have hl : h (T.neighborIdx i l) = T.facetNormalScale i l * y l := by
    have hex : ∃ l' : Fin (T.neighborCount i), T.neighborIdx i l' = T.neighborIdx i l := ⟨l, rfl⟩
    simp only [h, hex, ↓reduceDIte]; rw [T.neighborIdx_injective i hex.choose_spec]
  rw [T.facetHeightMap_apply hn i h l, hl, hi, zero_mul, sub_zero,
    inv_mul_cancel_left₀ (T.facetNormalScale_pos i l).ne']

/-- `T.facetPullbackAlgHom hn i` maps `T.polytopeAnnIdeal` into
`(T.facetType hn i).polytopeAnnIdeal`. -/
theorem facetPullbackAlgHom_mem_polytopeAnnIdeal {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) (i : Fin N) {P : MvPolynomial (Fin N) ℝ}
    (hP : P ∈ (polytopeAnnIdeal T)) :
    (facetPullbackAlgHom T) hn i P ∈ (polytopeAnnIdeal (T.facetType hn i)) := by
  rw [mem_polytopeAnnIdeal_iff] at hP ⊢
  have hp : MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i))
      (polyDiffOp ((facetPullbackAlgHom T) hn i P) (volumePoly (T.facetType hn i))) = 0 := by
    rw [← (polyDiffOp_pderiv_volumePoly T) hn hne i P, ← pderiv_polyDiffOp_comm_aux, hP, map_zero]
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open isOpen_univ Set.univ_nonempty fun y _ ↦ ?_
  obtain ⟨h, rfl⟩ := (surjective_facetHeightMap_aux T) hn i y
  have hev := congrArg (MvPolynomial.eval h) hp
  rw [eval_aeval_eq_aux, show (fun k ↦ MvPolynomial.eval h (linearFormOfLM (T.facetHeightMap hn i)
      k)) = T.facetHeightMap hn i h from funext fun k ↦ eval_linearFormOfLM _ k h, map_zero] at hev
  exact hev

/-- **Exact Adjoint Identity**: pairing with `X i * P * Q` against `T.volumePoly` equals pairing
with `ψ_i(P) * ψ_i(Q)` against `(T.facetType hn i).volumePoly`. -/
theorem constantCoeff_polyDiffOp_X_mul {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) (P Q : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.constantCoeff (polyDiffOp (MvPolynomial.X i * P * Q) (volumePoly T)) =
      MvPolynomial.constantCoeff
        (polyDiffOp ((facetPullbackAlgHom T) hn i P * (facetPullbackAlgHom T) hn i Q)
          (volumePoly (T.facetType hn i))) := by
  rw [show MvPolynomial.X i * P * Q = (P * Q) * MvPolynomial.X i by ring, polyDiffOp_mul,
    mul_apply_eq_comp, polyDiffOp_X]
  change MvPolynomial.constantCoeff (polyDiffOp (P * Q) (MvPolynomial.pderiv i (volumePoly T))) = _
  rw [(polyDiffOp_pderiv_volumePoly T) hn hne i (P * Q), map_mul,
    constantCoeff_aeval_linearFormOfLM]

/-- Degree-`k` facet pullback linear map `A^k(T) →ₗ[ℝ] A^k(T_i)`. -/
noncomputable def facetPullback {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) (k : ℕ) :
    gradedQuotient N (polytopeAnnIdeal T) k →ₗ[ℝ]
      gradedQuotient (T.neighborCount i) (polytopeAnnIdeal (T.facetType hn i)) k := by
  let raw : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k →ₗ[ℝ]
      gradedQuotient (T.neighborCount i) (polytopeAnnIdeal (T.facetType hn i)) k :=
    { toFun := fun P ↦ Submodule.Quotient.mk
        ⟨(facetPullbackAlgHom T) hn i P.val, (isHomogeneous_facetPullbackAlgHom T) hn i P.property⟩
      map_add' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp
      map_smul' := fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp }
  refine Submodule.liftQ _ raw fun P hP ↦ ?_
  change Submodule.Quotient.mk (⟨(facetPullbackAlgHom T) hn i P.val,
    (isHomogeneous_facetPullbackAlgHom T) hn i P.property⟩ :
    MvPolynomial.homogeneousSubmodule (Fin (T.neighborCount i)) ℝ k) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact (facetPullbackAlgHom_mem_polytopeAnnIdeal T) hn hne i hP

@[simp, grind =]
theorem facetPullback_apply {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) (k : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :
    (facetPullback T) hn hne i k (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk
        ⟨(facetPullbackAlgHom T) hn i P.val,
            (isHomogeneous_facetPullbackAlgHom T) hn i P.property⟩ := by rfl

/-- Facet pullback intertwines iterated Lefschetz maps along `T.facetHeightMap hn i`. -/
theorem facetPullback_lefschetzPowMap {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (i : Fin N) (h : Fin N → ℝ) (k r : ℕ)
    (x : gradedQuotient N (polytopeAnnIdeal T) k) :
    (facetPullback T) hn hne i (k + r) ((lefschetzPowMap T) h k r x) =
      (lefschetzPowMap (T.facetType hn i)) (T.facetHeightMap hn i h) k r
        ((facetPullback T) hn hne i k x) := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [lefschetzPowMap_apply, facetPullback_apply, facetPullback_apply, lefschetzPowMap_apply]
  congr 1; apply Subtype.ext
  change (facetPullbackAlgHom T) hn i ((supportLinearFormN h) ^ r * P.val) =
    (supportLinearFormN (T.facetHeightMap hn i h)) ^ r * (facetPullbackAlgHom T) hn i P.val
  rw [map_mul, map_pow, facetPullbackAlgHom_supportLinearFormN]

/-- **Exact Facet Expansion of the Lefschetz Bilinear Form**: for `2 * k < n`, `B_{T, h, k}`
splits as the `h`-weighted sum of facet Lefschetz forms pulled back along `T.facetPullback`. -/
theorem lefschetzBilinForm_eq_sum_facet {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) (h : Fin N → ℝ) (k : ℕ) (hk : 2 * k < n)
    (x y : gradedQuotient N (polytopeAnnIdeal T) k) :
    (lefschetzBilinForm T) h k (le_of_lt hk) x y =
      ∑ i : Fin N, h i *
        (lefschetzBilinForm (T.facetType hn i)) (T.facetHeightMap hn i h) k (by omega)
          ((facetPullback T) hn hne i k x) ((facetPullback T) hn hne i k y) := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let L := supportLinearFormN h
  rw [lefschetzBilinForm_apply]
  have hpow : L ^ (n - 2 * k) =
      ∑ i : Fin N, h i • (MvPolynomial.X i * L ^ (n - 1 - 2 * k)) := by
    rw [show n - 2 * k = (n - 1 - 2 * k) + 1 by omega, pow_succ',
      show L = ∑ i : Fin N, h i • MvPolynomial.X i from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc]
  rw [show supportLinearFormN h = L from rfl, hpow, Finset.sum_mul, Finset.sum_mul, map_sum,
    LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [facetPullback_apply, facetPullback_apply, lefschetzBilinForm_apply]; dsimp only
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, LinearMap.smul_apply,
    MvPolynomial.constantCoeff_smul, smul_eq_mul,
    show MvPolynomial.X i * L ^ (n - 1 - 2 * k) * P.val * Q.val =
      MvPolynomial.X i * (L ^ (n - 1 - 2 * k) * P.val) * Q.val by ring,
    (constantCoeff_polyDiffOp_X_mul T) hn hne i (L ^ (n - 1 - 2 * k) * P.val) Q.val,
    map_mul ((facetPullbackAlgHom T) hn i), map_pow ((facetPullbackAlgHom T) hn i),
    facetPullbackAlgHom_supportLinearFormN]; ring

/-- **Facet-Pullback Vanishing Criterion**: if `k < n` and `T.facetPullback hn hne i k x = 0` for
every facet `i`, then `x = 0`. -/
theorem eq_zero_of_forall_facetPullback_eq_zero {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) {k : ℕ} (hk : k < n)
    {x : gradedQuotient N (polytopeAnnIdeal T) k}
    (hx : ∀ i : Fin N, (facetPullback T) hn hne i k x = 0) : x = 0 := by
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (gradedPairing_injective_left T) (le_of_lt hk); rw [map_zero]
  refine LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ ?_
  rw [gradedPairing_apply, LinearMap.zero_apply]
  have hQ : Q.val = ((n - k : ℕ) : ℝ)⁻¹ •
      ∑ i : Fin N, MvPolynomial.X i * MvPolynomial.pderiv i Q.val := by
    rw [Q.property.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hQ, mul_smul_comm, Finset.mul_sum, map_smul, LinearMap.smul_apply,
    MvPolynomial.constantCoeff_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hi0 : polyDiffOp ((facetPullbackAlgHom T) hn i P.val) (volumePoly (T.facetType hn i)) =
      0 := by
    have hxi := hx i; rw [facetPullback_apply, Submodule.Quotient.mk_eq_zero] at hxi
    exact ((mem_comap_ann_iff (T.facetType hn i)) _).mp hxi
  rw [show P.val * (MvPolynomial.X i * MvPolynomial.pderiv i Q.val) =
      MvPolynomial.X i * P.val * MvPolynomial.pderiv i Q.val by ring,
    (constantCoeff_polyDiffOp_X_mul T) hn hne i P.val (MvPolynomial.pderiv i Q.val),
    mul_comm ((facetPullbackAlgHom T) hn i P.val), map_mul, mul_apply_eq_comp, hi0, map_zero,
      map_zero]

/-! ### Part 3: Translation invariance and Timorin's Hard Lefschetz inductive step -/

private lemma dim_one_normals_pair {N : ℕ} (T : SimplePolytopeType 1 N) (hne : T.cone.Nonempty) :
    ∃ i₀ i₁ : Fin N, i₀ ≠ i₁ ∧ T.normals i₀ = EuclideanSpace.single (0 : Fin 1) 1 ∧
      T.normals i₁ = -EuclideanSpace.single (0 : Fin 1) 1 ∧ ∀ i : Fin N, i = i₀ ∨ i = i₁ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have hunit : ∀ i : Fin N, T.normals i = e₀ ∨ T.normals i = -e₀ := fun i ↦ by
    have hsq : ((T.normals i).ofLp 0) ^ 2 = 1 := by
      have h1 := real_inner_self_eq_norm_sq (T.normals i)
      rw [T.norm_normals i, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simp only [Fin.sum_univ_one, dotProduct,
        star_trivial] at h1; linarith [sq ((T.normals i).ofLp 0)]
    rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;>
      · ext j; rw [show j = 0 from Fin.ext (by omega)]; simp [e₀, h]
  have hex : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ i : Fin N, T.normals i = s • e₀ := fun s hs ↦ by
    obtain ⟨I, _, w, hw, _, hsum⟩ := T.normalFan_complete hne (s • e₀)
    by_contra hno; push Not at hno
    have hall : ∀ i : Fin N, T.normals i = (-s) • e₀ := fun i ↦ by
      rcases hs with rfl | rfl <;> rcases hunit i with h | h <;>
        first | exact absurd (by simpa using h) (hno i) | simpa using h
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h1 : (1 : ℝ) = ∑ i ∈ I, ⟪s • e₀, w i • T.normals i⟫ := by
      rw [← inner_sum, ← hsum, real_inner_smul_left, real_inner_smul_right, he₀, mul_one, hss]
    have hle : ∑ i ∈ I, ⟪s • e₀, w i • T.normals i⟫ ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      rw [hall i, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, he₀,
        show s * (w i * (-s * 1)) = -(w i * (s * s)) by ring, hss, mul_one]; linarith [hw i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex 1 (Or.inl rfl); obtain ⟨i₁, hi₁⟩ := hex (-1) (Or.inr rfl)
  simp only [one_smul, neg_smul] at hi₀ hi₁
  have hne01 : i₀ ≠ i₁ := fun heq ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hi₀.symm.trans (heq ▸ hi₁))
    simp [e₀] at hc; norm_num at hc
  exact ⟨i₀, i₁, hne01, hi₀, hi₁, fun i ↦ (hunit i).imp
    (fun hi ↦ T.normals_injective hne (hi.trans hi₀.symm))
    (fun hi ↦ T.normals_injective hne (hi.trans hi₁.symm))⟩

private lemma translationForm_mem_polytopeAnnIdeal_ge_one {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 1 ≤ n) (hne : T.cone.Nonempty) (v : EuclideanSpace ℝ (Fin n)) :
    supportLinearFormN (translationVecLM T.normals v) ∈ (polytopeAnnIdeal T) := by
  rcases n with _ | _ | m
  · omega
  · rw [mem_polytopeAnnIdeal_iff, polyDiffOp_supportLinearFormN_apply, volumePoly_one]
    obtain ⟨i₀, i₁, hne01, hi₀, hi₁, hall⟩ := dim_one_normals_pair T hne
    have hp : ∀ i : Fin N, MvPolynomial.pderiv i (∑ j : Fin N, MvPolynomial.X j) =
        (1 : MvPolynomial (Fin N) ℝ) := fun i ↦ by
      rw [map_sum, Finset.sum_eq_single i (fun _ _ h ↦ MvPolynomial.pderiv_X_of_ne h)
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [MvPolynomial.pderiv_X]
    simp_rw [hp, translationVecLM_apply, MvPolynomial.smul_eq_C_mul, mul_one, ← map_sum,
      show (Finset.univ : Finset (Fin N)) = {i₀, i₁} by ext i; simp [hall i],
      Finset.sum_pair hne01, hi₀, hi₁, inner_neg_right, add_neg_cancel, map_zero]
  · rw [show supportLinearFormN (translationVecLM T.normals v) =
      ∑ i : Fin N, ⟪v, T.normals i⟫ • MvPolynomial.X i from
      Finset.sum_congr rfl fun i _ ↦ by rw [translationVecLM_apply]]
    exact (translationForm_mem_polytopeAnnIdeal T) (by omega) hne v

/-- Support vectors differing by an element of `translationSubspace T.normals` induce identical
iterated Lefschetz maps (`1 ≤ n`, `T.cone.Nonempty`). -/
theorem lefschetzPowMap_eq_of_sub_mem_translationSubspace {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 1 ≤ n) (hne : T.cone.Nonempty) {h h' : Fin N → ℝ}
    (hdiff : h' - h ∈ translationSubspace T.normals) (k r : ℕ) :
    (lefschetzPowMap T) h' k r = (lefschetzPowMap T) h k r := by
  obtain ⟨v, hv⟩ := mem_translationSubspace_iff.mp hdiff
  have hLdiff : supportLinearFormN h' - supportLinearFormN h ∈ (polytopeAnnIdeal T) := by
    rw [show supportLinearFormN h' - supportLinearFormN h = supportLinearFormN (h' - h) by
      simp only [supportLinearFormN_def, ← Finset.sum_sub_distrib, Pi.sub_apply, sub_smul],
      show h' - h = translationVecLM T.normals v from funext fun i ↦ (hv i).symm]
    exact (translationForm_mem_polytopeAnnIdeal_ge_one T) hn hne v
  obtain ⟨Q, hQ⟩ := sub_dvd_pow_sub_pow (supportLinearFormN h') (supportLinearFormN h) r
  have hpow : (supportLinearFormN h') ^ r - (supportLinearFormN h) ^ r ∈ (polytopeAnnIdeal T) := by
    rw [hQ]; exact Ideal.mul_mem_right Q (polytopeAnnIdeal T) hLdiff
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun P ↦ ?_
  rw [lefschetzPowMap_apply, lefschetzPowMap_apply, Submodule.Quotient.eq]
  change (supportLinearFormN h') ^ r * P.val -
      (supportLinearFormN h) ^ r * P.val ∈ (polytopeAnnIdeal T)
  rw [← sub_mul]; exact Ideal.mul_mem_right P.val (polytopeAnnIdeal T) hpow

/-- Support vectors differing by a translation induce identical Lefschetz bilinear forms (`1 ≤ n`,
`T.cone.Nonempty`). -/
theorem lefschetzBilinForm_eq_of_sub_mem_translationSubspace {n N : ℕ}
    (T : SimplePolytopeType n N) (hn : 1 ≤ n) (hne : T.cone.Nonempty) {h h' : Fin N → ℝ}
    (hdiff : h' - h ∈ translationSubspace T.normals) (k : ℕ) (hk : 2 * k ≤ n) :
    (lefschetzBilinForm T) h' k hk = (lefschetzBilinForm T) h k hk := by
  have hpow := (lefschetzPowMap_eq_of_sub_mem_translationSubspace T) hn hne hdiff k (n - 2 * k)
  refine LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun P ↦
    LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun Q ↦ ?_
  have hP := LinearMap.congr_fun hpow (Submodule.Quotient.mk P)
  rw [lefschetzPowMap_apply, lefschetzPowMap_apply, Submodule.Quotient.eq] at hP
  have hP' := ((mem_comap_ann_iff T) _).mp hP; simp only [Submodule.coe_sub] at hP'
  simp only [lefschetzBilinForm_apply]; congr 1; refine sub_eq_zero.mp ?_
  rw [← map_sub, ← LinearMap.sub_apply, ← map_sub, ← sub_mul, mul_comm _ Q.val, map_mul,
    mul_apply_eq_comp, hP', map_zero, map_zero]

/-- Translation invariance of `SatisfiesHodgeRiemann` (`1 ≤ n`, `T.cone.Nonempty`). -/
theorem satisfiesHodgeRiemann_of_sub_mem_translationSubspace {n N : ℕ}
    (T : SimplePolytopeType n N) (hn : 1 ≤ n) (hne : T.cone.Nonempty) {h h' : Fin N → ℝ}
    (hdiff : h' - h ∈ translationSubspace T.normals) (hHR : (SatisfiesHodgeRiemann T) h) :
    (SatisfiesHodgeRiemann T) h' := by
  refine ⟨fun k hk ↦ ?_, fun k hk x hx hx0 ↦ ?_⟩
  · rw [(lefschetzPowMap_eq_of_sub_mem_translationSubspace T) hn hne hdiff k (n - 2 * k)]
    exact hHR.1 k hk
  · rw [(lefschetzBilinForm_eq_of_sub_mem_translationSubspace T) hn hne hdiff k hk]
    refine hHR.2 k hk x ?_ hx0; rw [mem_primitiveSubspace_iff] at hx ⊢
    rwa [(lefschetzPowMap_eq_of_sub_mem_translationSubspace T) hn hne hdiff k (n - 2 * k + 1)] at hx

/-- **Timorin's Hard Lefschetz Inductive Step**: if `2 ≤ n`, `h ∈ T.cone`, and every facet
`T.facetType hn i` satisfies the Hodge--Riemann relations at `T.facetHeightMap hn i h`, then `T`
satisfies Hard Lefschetz at `h`. -/
theorem satisfiesHardLefschetz_of_facets_hodgeRiemann {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) {h : Fin N → ℝ} (hh : h ∈ T.cone)
    (hfacets : ∀ i : Fin N,
      (SatisfiesHodgeRiemann (T.facetType hn i)) (T.facetHeightMap hn i h)) :
    (SatisfiesHardLefschetz T) h := by
  have hne : T.cone.Nonempty := ⟨h, hh⟩
  obtain ⟨x₀, hx₀⟩ := hh.2.2
  let h' : Fin N → ℝ := h + translationVecLM T.normals (-x₀)
  have hh'_pos : ∀ i : Fin N, 0 < h' i := fun i ↦ by
    have hlt := (T.mem_interior_halfspacePolytope_iff.mp hx₀) i
    change 0 < h i + ⟪-x₀, T.normals i⟫; rw [inner_neg_left]; linarith
  have hdiff : h' - h ∈ translationSubspace T.normals := by
    rw [show h' - h = translationVecLM T.normals (-x₀) by simp [h']]
    exact LinearMap.mem_range_self _ (-x₀)
  have hfacets' : ∀ i : Fin N,
      (SatisfiesHodgeRiemann (T.facetType hn i)) (T.facetHeightMap hn i h') := fun i ↦
    (satisfiesHodgeRiemann_of_sub_mem_translationSubspace (T.facetType hn i)) (by omega)
      ⟨_, T.facetHeightMap_mem_cone hn i hh⟩
      (by rw [← map_sub, show h' - h = translationVecLM T.normals (-x₀) by simp [h']]
          exact T.facetHeightMap_translationVecLM_mem hn i (-x₀)) (hfacets i)
  intro k hk
  rw [← (lefschetzPowMap_eq_of_sub_mem_translationSubspace T) (by omega) hne hdiff k (n - 2 * k),
    injective_iff_map_eq_zero]; intro x hx
  rcases eq_or_lt_of_le hk with heq | hlt
  · rw [show n - 2 * k = 0 by omega] at hx; simpa only [lefschetzPowMap_zero] using hx
  · have hker : x ∈ ((lefschetzBilinForm T) h' k hk).ker := by
      rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T) h' k hk]; exact hx
    have hB0 : (lefschetzBilinForm T) h' k hk x x = 0 := LinearMap.congr_fun hker x
    have hprim : ∀ i : Fin N, (facetPullback T) hn hne i k x ∈
        (primitiveSubspace (T.facetType hn i)) (T.facetHeightMap hn i h') k (by omega) := fun i ↦ by
      rw [mem_primitiveSubspace_iff, ← (facetPullback_lefschetzPowMap T) hn hne i h' k]
      have hx' : (lefschetzPowMap T) h' k (n - 1 - 2 * k + 1) x = 0 := by
        obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
        refine ((mem_comap_ann_iff T) _).mpr ?_
        rw [show n - 1 - 2 * k + 1 = n - 2 * k by omega]; exact ((mem_comap_ann_iff T) _).mp hx
      rw [hx', map_zero]
    have hsum0 : ∑ i : Fin N, h' i *
        (lefschetzBilinForm (T.facetType hn i)) (T.facetHeightMap hn i h') k (by omega)
          ((facetPullback T) hn hne i k x) ((facetPullback T) hn hne i k x) = 0 := by
      rw [← (lefschetzBilinForm_eq_sum_facet T) hn hne h' k hlt x x]; exact hB0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      by_cases hxi : (facetPullback T) hn hne i k x = 0
      · simp [hxi]
      · exact mul_nonneg (hh'_pos i).le ((hfacets' i).2 k (by omega) _ (hprim i) hxi).le).mp hsum0
    refine (eq_zero_of_forall_facetPullback_eq_zero T) hn hne (by omega) fun i ↦ ?_
    by_contra hxi
    linarith [hall i (Finset.mem_univ i),
      mul_pos (hh'_pos i) ((hfacets' i).2 k (by omega) _ (hprim i) hxi)]

/-! ### Part 4: Lefschetz decomposition and homotopy invariance of Hodge--Riemann -/

private lemma constantCoeff_polyDiffOp_smul_add_smul_pow {N : ℕ} (a b : ℝ)
    (A B R V : MvPolynomial (Fin N) ℝ) (r : ℕ) :
    MvPolynomial.constantCoeff (polyDiffOp ((a • A + b • B) ^ r * R) V) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * a ^ j * b ^ (r - j) *
        MvPolynomial.constantCoeff (polyDiffOp (A ^ j * B ^ (r - j) * R) V) := by
  rw [add_pow, Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (a • A) ^ j * (b • B) ^ (r - j) * ↑(r.choose j) * R =
      ((r.choose j : ℝ) * a ^ j * b ^ (r - j)) • (A ^ j * B ^ (r - j) * R) by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_natCast]; ring,
    map_smul, LinearMap.smul_apply, MvPolynomial.constantCoeff_smul, smul_eq_mul]

private lemma eventually_sigPos_le_aux {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, _root_.sigPos (Q t₀) ≤ _root_.sigPos (Q t) := by
  obtain ⟨U, hU_dim, hU_pos⟩ := QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef (Q t₀)
  have hG_open : IsOpen {p : ℝ × U | 0 < Q p.1 p.2.val} := isOpen_lt continuous_const
    (hcont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hsub : ({t₀} : Set ℝ) ×ˢ Metric.sphere (0 : U) 1 ⊆ {p : ℝ × U | 0 < Q p.1 p.2.val} := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩; rw [Set.mem_singleton_iff] at ht; subst ht
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    exact hU_pos u fun h0 ↦ by simp [h0] at hu_norm
  obtain ⟨V₁, V₂, hV₁_open, _, ht₀V₁, hSV₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : U) 1) hG_open hsub
  refine Filter.mem_of_superset (hV₁_open.mem_nhds (ht₀V₁ (Set.mem_singleton t₀))) fun t ht ↦ ?_
  rw [← hU_dim]; refine le_sigPos_of_posDef (Q t) fun v hv ↦ ?_
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : U := ‖v‖⁻¹ • v
  have hu_sph : u ∈ Metric.sphere (0 : U) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
      inv_mul_cancel₀ hnv.ne']
  rw [QuadraticMap.restrict_apply, show v = ‖v‖ • u by rw [smul_smul, mul_inv_cancel₀ hnv.ne',
    one_smul], Submodule.coe_smul_of_tower, (Q t).map_smul, smul_eq_mul]
  exact mul_pos (mul_pos hnv hnv) (@hprod (t, u) ⟨ht, hSV₂ hu_sph⟩)

private lemma sigPos_eq_of_continuous_nondegenerate_Icc_aux {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {Q : ℝ → _root_.QuadraticForm ℝ W}
    (hcont : Continuous fun p : ℝ × W ↦ Q p.1 p.2)
    (hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).Nondegenerate) :
    _root_.sigPos (Q 0) = _root_.sigPos (Q 1) := by
  let f : Set.Icc (0 : ℝ) 1 → ℕ := fun t ↦ _root_.sigPos (Q t.val)
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro t₀
    have hpos :=
      continuous_subtypeVal.continuousAt.eventually (eventually_sigPos_le_aux hcont t₀.val)
    let Qneg : ℝ → _root_.QuadraticForm ℝ W := fun t ↦ -Q t
    have hcont_neg : Continuous fun p : ℝ × W ↦ Qneg p.1 p.2 := by simpa [Qneg] using hcont.neg
    have hneg : ∀ᶠ t : Set.Icc (0 : ℝ) 1 in 𝓝 t₀,
        _root_.sigNeg (Q t₀.val) ≤ _root_.sigNeg (Q t.val) := by
      simpa only [Qneg, sigPos_neg] using
        continuous_subtypeVal.continuousAt.eventually
          (eventually_sigPos_le_aux hcont_neg t₀.val)
    filter_upwards [hpos, hneg] with t hle_pos hle_neg
    have hsum_t := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t.val)
        (hnondeg t.val t.property)
    have hsum_0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (Q t₀.val)
        (hnondeg t₀.val t₀.property)
    dsimp only [f]; omega
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨Set.nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  exact hlc.apply_eq_of_preconnectedSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

private lemma isCompl_primitiveSubspace_range_lefschetz {n N : ℕ} (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hHL : (SatisfiesHardLefschetz T) h) (k : ℕ) (hk : 2 * (k + 1) ≤ n) :
    IsCompl ((primitiveSubspace T) h (k + 1) hk) (LinearMap.range ((lefschetzPowMap T) h k 1)) := by
  let L := supportLinearFormN h; let r := n - 2 * (k + 1) + 1
  have hr : n - 2 * k = r + 1 := by omega
  have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) k
  have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) (k + (n - 2 * k))
  have hfin_eq : Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) k) =
      Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) (k + (n - 2 * k))) := by
    rw [show k + (n - 2 * k) = n - k by omega]; exact (finrank_gradedQuotient_symm T) (by omega)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
    (hHL k (by omega))
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro z hzP ⟨y, hy⟩; subst hy
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mem_primitiveSubspace_iff, lefschetzPowMap_apply, lefschetzPowMap_apply,
      Submodule.Quotient.mk_eq_zero] at hzP
    have hy0 : (Submodule.Quotient.mk P : gradedQuotient N (polytopeAnnIdeal T) k) = 0 := by
      apply hHL k (by omega); rw [map_zero, lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
      change L ^ (n - 2 * k) * P.val ∈ (polytopeAnnIdeal T)
      rw [hr, pow_add, mul_assoc]; exact hzP
    rw [hy0, map_zero]
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hdeg : (L ^ r * Q.val).IsHomogeneous (k + (n - 2 * k)) := by
      have h1 := (isHomogeneous_supportLinearFormN_pow h r).mul Q.property
      rwa [show r + (k + 1) = k + (n - 2 * k) by omega] at h1
    obtain ⟨y, hy⟩ := hsurj (Submodule.Quotient.mk ⟨_, hdeg⟩)
    obtain ⟨R, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hsub : Submodule.Quotient.mk Q - (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R) ∈
        (primitiveSubspace T) h (k + 1) hk := by
      rw [mem_primitiveSubspace_iff, map_sub, sub_eq_zero, lefschetzPowMap_apply,
        lefschetzPowMap_apply, lefschetzPowMap_apply, Submodule.Quotient.eq]
      rw [lefschetzPowMap_apply, Submodule.Quotient.eq] at hy
      have hdiff : L ^ (n - 2 * k) * R.val - L ^ r * Q.val ∈ (polytopeAnnIdeal T) := hy
      change L ^ r * Q.val - L ^ r * (L ^ 1 * R.val) ∈ (polytopeAnnIdeal T)
      rw [show L ^ r * Q.val - L ^ r * (L ^ 1 * R.val) =
          -(L ^ (n - 2 * k) * R.val - L ^ r * Q.val) by
        rw [hr, pow_add]; ring]
      exact Submodule.neg_mem _ hdiff
    rw [show Submodule.Quotient.mk Q = (Submodule.Quotient.mk Q -
      (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R)) +
      (lefschetzPowMap T) h k 1 (Submodule.Quotient.mk R) by abel]
    exact Submodule.add_mem_sup hsub ⟨Submodule.Quotient.mk R, rfl⟩

private lemma sigNeg_and_nondegenerate_orthogonal_isCompl {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hker : B.ker = ⊥) {P R : Submodule ℝ V} (hcompl : IsCompl P R)
    (horth : ∀ p ∈ P, ∀ r ∈ R, B p r = 0) :
    _root_.sigNeg B.toQuadraticMap =
        _root_.sigNeg (B.toQuadraticMap.restrict P) + _root_.sigNeg (B.toQuadraticMap.restrict R) ∧
      (B.toQuadraticMap.restrict P).Nondegenerate := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let e : (P × R) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl P R hcompl
  have hcomp : B.toQuadraticMap.comp e.toLinearMap =
      (B.toQuadraticMap.restrict P).prod (B.toQuadraticMap.restrict R) := by
    ext ⟨p, r⟩; change B (p.val + r.val) (p.val + r.val) = B p.val p.val + B r.val r.val
    simp only [map_add, LinearMap.add_apply, horth p.val p.property r.val r.property,
      (hB.eq r.val p.val).trans (horth p.val p.property r.val r.property), add_zero, zero_add]
  refine ⟨by rw [← QuadraticForm.sigNeg_comp_of_surjective B.toQuadraticMap e.surjective, hcomp,
    QuadraticForm.sigNeg_prod], QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr ?_⟩
  rw [show B.toQuadraticMap.restrict P = (B.restrict P).toQuadraticMap from rfl,
    LinearMap.BilinForm.radical_toQuadraticMap _ (hB.restrict P), Submodule.eq_bot_iff]
  intro p hp
  have hp_val : p.val ∈ B.ker := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v ↦ ?_
    obtain ⟨p', hp', r, hr, rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ P ⊔ R by rw [hcompl.codisjoint.eq_top]; trivial)
    rw [map_add, horth p.val p.property r hr, add_zero]; exact LinearMap.congr_fun hp ⟨p', hp'⟩
  rw [hker, Submodule.mem_bot] at hp_val; exact Subtype.ext hp_val

private lemma sigPos_lefschetzBilinForm_eq_of_cone_line {n N : ℕ} (T : SimplePolytopeType n N)
    (hHL : ∀ h ∈ T.cone, (SatisfiesHardLefschetz T) h)
    {h₀ h₁ : Fin N → ℝ} (hh₀ : h₀ ∈ T.cone) (hh₁ : h₁ ∈ T.cone) (k : ℕ) (hk : 2 * k ≤ n) :
    _root_.sigPos ((lefschetzBilinForm T) h₀ k hk).toQuadraticMap =
      _root_.sigPos ((lefschetzBilinForm T) h₁ k hk).toQuadraticMap := by
  have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) k
  let d := Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) k)
  let b := Module.finBasis ℝ (gradedQuotient N (polytopeAnnIdeal T) k)
  let e : gradedQuotient N (polytopeAnnIdeal T) k ≃ₗ[ℝ] (Fin d → ℝ) := b.equivFun
  let hPath : ℝ → Fin N → ℝ := fun t ↦ (1 - t) • h₀ + t • h₁
  let B (t : ℝ) := (lefschetzBilinForm T) (hPath t) k hk
  let Qpath : ℝ → _root_.QuadraticForm ℝ (Fin d → ℝ) :=
    fun t ↦ (B t).toQuadraticMap.comp e.symm.toLinearMap
  have hcont_pair : ∀ x y, Continuous fun t : ℝ ↦ B t x y := fun x y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hexp : (fun t : ℝ ↦ B t (Submodule.Quotient.mk P) (Submodule.Quotient.mk Q)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ k * ∑ j ∈ Finset.range (n - 2 * k + 1),
          ((n - 2 * k).choose j : ℝ) * (1 - t) ^ j * t ^ (n - 2 * k - j) *
            MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h₀) ^ j *
              (supportLinearFormN h₁) ^ (n - 2 * k - j) * (P.val * Q.val)) (volumePoly T)) := by
      ext t
      have hL : supportLinearFormN (hPath t) =
          (1 - t) • supportLinearFormN h₀ + t • supportLinearFormN h₁ := by
        simp only [supportLinearFormN_def, hPath, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
      rw [show B t = (lefschetzBilinForm T) (hPath t) k hk from rfl, lefschetzBilinForm_apply, hL,
        mul_assoc, constantCoeff_polyDiffOp_smul_add_smul_pow]
    rw [hexp]; fun_prop
  have hcont : Continuous fun p : ℝ × (Fin d → ℝ) ↦ Qpath p.1 p.2 := by
    have hform : (fun p : ℝ × (Fin d → ℝ) ↦ Qpath p.1 p.2) = fun p : ℝ × (Fin d → ℝ) ↦
        ∑ r : Fin d, ∑ s : Fin d, p.2 r * p.2 s * B p.1 (b r) (b s) := by
      ext ⟨t, v⟩; change B t (e.symm v) (e.symm v) = _
      rw [show e.symm v = ∑ r : Fin d, v r • b r from b.equivFun_symm_apply v]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [((isSymm_lefschetzBilinForm T) (hPath t) k hk).eq (b s) (b r)]; ring
    rw [hform]
    exact continuous_finsetSum Finset.univ fun r _ ↦
      continuous_finsetSum Finset.univ fun s _ ↦
        (((continuous_apply r).comp continuous_snd).mul
          ((continuous_apply s).comp continuous_snd)).mul
          ((hcont_pair (b r) (b s)).comp continuous_fst)
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hnondeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Qpath t).Nondegenerate := fun t ⟨ht0, ht1⟩ ↦ by
    have hker_t : (B t).ker = ⊥ := by
      rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot]
      exact hHL (hPath t) (T.convex_cone hh₀ hh₁ (by linarith) ht0 (by ring)) k hk
    have hsym_t : ((B t).comp e.symm.toLinearMap e.symm.toLinearMap).IsSymm :=
      ⟨fun x y ↦ ((isSymm_lefschetzBilinForm T) (hPath t) k hk).eq (e.symm x) (e.symm y)⟩
    refine QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr ?_
    rw [show Qpath t = ((B t).comp e.symm.toLinearMap e.symm.toLinearMap).toQuadraticMap from rfl,
      LinearMap.BilinForm.radical_toQuadraticMap _ hsym_t, Submodule.eq_bot_iff]
    intro v hv
    have hev : e.symm v ∈ (B t).ker := by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun w ↦ ?_
      simpa [e.symm_apply_apply] using LinearMap.congr_fun hv (e w)
    rw [hker_t, Submodule.mem_bot] at hev; exact e.symm.injective (by simpa using hev)
  have hsig_eq := sigPos_eq_of_continuous_nondegenerate_Icc_aux hcont hnondeg
  rw [QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    QuadraticForm.sigPos_comp_of_surjective _ e.symm.surjective,
    show B 0 = (lefschetzBilinForm T) h₀ k hk by dsimp [B]; congr 1; ext i; simp [hPath],
    show B 1 = (lefschetzBilinForm T) h₁ k hk by dsimp [B]; congr 1; ext i; simp [hPath]] at hsig_eq
  exact hsig_eq

/-- **Homotopy Transfer of Hodge--Riemann Relations on `T.cone`**: if `T.SatisfiesHardLefschetz`
holds throughout `T.cone` and `T.SatisfiesHodgeRiemann h₀` holds at one `h₀ ∈ T.cone`, then
`T.SatisfiesHodgeRiemann h` holds for every `h ∈ T.cone`. -/
theorem satisfiesHodgeRiemann_of_cone_connected {n N : ℕ} (T : SimplePolytopeType n N)
    (hHL : ∀ h ∈ T.cone, (SatisfiesHardLefschetz T) h)
    {h₀ : Fin N → ℝ} (hh₀ : h₀ ∈ T.cone) (hHR₀ : (SatisfiesHodgeRiemann T) h₀)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : (SatisfiesHodgeRiemann T) h := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let Q (q : Fin N → ℝ) (j : ℕ) (hj : 2 * j ≤ n) := ((lefschetzBilinForm T) q j hj).toQuadraticMap
  have hnd : ∀ q ∈ T.cone, ∀ (j : ℕ) (hj : 2 * j ≤ n), (Q q j hj).Nondegenerate := fun q hq j hj ↦
    by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot,
      LinearMap.BilinForm.radical_toQuadraticMap _ ((isSymm_lefschetzBilinForm T) q j hj),
      (ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot]
    exact hHL q hq j hj
  have hsig_both : ∀ (j : ℕ) (hj : 2 * j ≤ n),
      _root_.sigPos (Q h j hj) = _root_.sigPos (Q h₀ j hj) ∧
      _root_.sigNeg (Q h j hj) = _root_.sigNeg (Q h₀ j hj) := fun j hj ↦ by
    have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) j
    have hpos : _root_.sigPos (Q h j hj) = _root_.sigPos (Q h₀ j hj) :=
      ((sigPos_lefschetzBilinForm_eq_of_cone_line T) hHL hh₀ hh j hj).symm
    have hs1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ (hnd h hh j hj)
    have hs0 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ (hnd h₀ hh₀ j hj)
    exact ⟨hpos, by omega⟩
  refine ⟨hHL h hh, fun k hk x hx hx0 ↦ ?_⟩
  have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) k
  cases k with
  | zero =>
    have hposDef0 : (Q h₀ 0 hk).PosDef := fun y hy ↦ hHR₀.2 0 hk y (by
      rw [mem_primitiveSubspace_iff]; obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
      refine ((mem_comap_ann_iff T) _).mpr (polyDiffOp_eq_zero_of_lt (k := n + 1) ?_
        (isHomogeneous_volumePoly T) (by omega))
      simpa using (isHomogeneous_supportLinearFormN_pow h₀ (n - 2 * 0 + 1)).mul P.property) hy
    have hneg0 := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposDef0).1
    exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
      ⟨(hsig_both 0 hk).2.trans hneg0,
        QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hnd h hh 0 hk)⟩) x hx0
  | succ k =>
    have hsplit : ∀ q ∈ T.cone,
        _root_.sigNeg (Q q (k + 1) hk) =
          _root_.sigNeg ((Q q (k + 1) hk).restrict ((primitiveSubspace T) q (k + 1) hk)) +
            _root_.sigPos (Q q k (by omega)) ∧
        ((Q q (k + 1) hk).restrict ((primitiveSubspace T) q (k + 1) hk)).Nondegenerate :=
          fun q hq ↦ by
      have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) k
      have hker_q : ((lefschetzBilinForm T) q (k + 1) hk).ker = ⊥ := by
        rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.ker_eq_bot]
        exact hHL q hq (k + 1) hk
      obtain ⟨hsig, hnd_P⟩ := sigNeg_and_nondegenerate_orthogonal_isCompl
        ((isSymm_lefschetzBilinForm T) q (k + 1) hk) hker_q
        ((isCompl_primitiveSubspace_range_lefschetz T) (hHL q hq) k hk)
        fun p hp r ⟨y, hy⟩ ↦ by
          rw [← hy]; exact (lefschetzBilinForm_eq_zero_of_mem_primitiveSubspace T) q k hk hp y
      let eR := LinearEquiv.ofInjective ((lefschetzPowMap T) q k 1)
        ((hHL q hq).injective_lefschetzPowMap_le (by omega))
      have hcomp_neg : ((Q q (k + 1) hk).restrict
          (LinearMap.range ((lefschetzPowMap T) q k 1))).comp eR.toLinearMap =
          (-1 : ℝ) • Q q k (by omega) := by
        ext u; change (lefschetzBilinForm T) q (k + 1) hk ((lefschetzPowMap T) q k 1 u)
            ((lefschetzPowMap T) q k 1 u) = (-1 : ℝ) * (lefschetzBilinForm T) q k (by omega) u u
        rw [(lefschetzBilinForm_lefschetzPowMap_one T) q k hk u u]; ring
      exact ⟨by rw [hsig, ← QuadraticForm.sigNeg_comp_of_surjective _ eR.surjective, hcomp_neg,
        QuadraticForm.sigNeg_smul_of_neg _ (by norm_num : (-1 : ℝ) < 0)], hnd_P⟩
    have hposDef0 : ((Q h₀ (k + 1) hk).restrict ((primitiveSubspace T) h₀ (k + 1) hk)).PosDef :=
      fun v hv ↦ hHR₀.2 (k + 1) hk v.val v.property fun h0 ↦ hv (Subtype.ext h0)
    have hneg0 := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hposDef0).1
    have hneg_h : _root_.sigNeg ((Q h (k + 1) hk).restrict ((primitiveSubspace T) h (k + 1) hk)) =
        0 := by
      have h1 := (hsplit h hh).1; have h0 := (hsplit h₀ hh₀).1
      have hsn := (hsig_both (k + 1) hk).2; have hsp := (hsig_both k (by omega)).1; omega
    exact ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mpr
      ⟨hneg_h, QuadraticMap.nondegenerate_iff_radical_eq_bot.mp (hsplit h hh).2⟩)
      ⟨x, hx⟩ fun h0 ↦ hx0 (congrArg Subtype.val h0)

/-! ### Part 5: Hodge--Riemann base cases (dimensions 1, 2, 3 and simplex types) -/

private lemma volume_real_halfspacePolytope_pos_aux {n N : ℕ} (T : SimplePolytopeType n N)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : 0 < volume.real (halfspacePolytope T.normals h) :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hh.2.2).trans_le (measure_mono interior_subset)).ne'
    (T.isCompact_halfspacePolytope hh).measure_lt_top.ne

private lemma constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval :
    ∀ {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}, P.IsHomogeneous d → ∀ h : Fin N → ℝ,
      MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h) ^ d) P) =
        (d.factorial : ℝ) * MvPolynomial.eval h P
  | _, 0, P, hP, h => by
    rw [pow_zero, map_one, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, one_mul]
    conv_rhs => rw [hP.eq_C_constantCoeff, MvPolynomial.eval_C]
  | _, d + 1, P, hP, h => by
    have hP' : (polyDiffOp (supportLinearFormN h) P).IsHomogeneous d := by
      simpa using isHomogeneous_polyDiffOp (isHomogeneous_supportLinearFormN h) hP (by omega)
    have heul : MvPolynomial.eval h (polyDiffOp (supportLinearFormN h) P) =
        ((d + 1 : ℕ) : ℝ) * MvPolynomial.eval h P := by
      rw [polyDiffOp_supportLinearFormN_apply, map_sum,
        show ∑ i : Fin _, MvPolynomial.eval h (h i • MvPolynomial.pderiv i P) =
          MvPolynomial.eval h (∑ i : Fin _, MvPolynomial.X i * MvPolynomial.pderiv i P) by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [MvPolynomial.smul_eq_C_mul],
        hP.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
    rw [pow_succ, polyDiffOp_mul, mul_apply_eq_comp,
      constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval hP' h, heul, Nat.factorial_succ,
      Nat.cast_mul]; ring

private lemma eval_volumePoly_pos_ge_one {n N : ℕ} (T : SimplePolytopeType n N) (hn : 1 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : 0 < MvPolynomial.eval h (volumePoly T) := by
  rcases n with _ | _ | m
  · omega
  · obtain ⟨i₀, i₁, hne01, hi₀, hi₁, hall⟩ := dim_one_normals_pair T ⟨h, hh⟩
    obtain ⟨x₀, hx₀⟩ := hh.2.2; have hlt := T.mem_interior_halfspacePolytope_iff.mp hx₀
    rw [volumePoly_one, map_sum,
      show (Finset.univ : Finset (Fin N)) = {i₀, i₁} by ext i; simp [hall i],
      Finset.sum_pair hne01, MvPolynomial.eval_X, MvPolynomial.eval_X]
    have h0 := hlt i₀; have h1 := hlt i₁; rw [hi₀] at h0; rw [hi₁, inner_neg_right] at h1; linarith
  · rw [(eval_volumePoly_eq_volume_real T) (by omega) hh]
    exact (volume_real_halfspacePolytope_pos_aux T) hh

private lemma degree_zero_lefschetz_and_hr {n N : ℕ} (T : SimplePolytopeType n N) (hn : 1 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    Function.Injective ((lefschetzPowMap T) h 0 n) ∧
      ∀ x : gradedQuotient N (polytopeAnnIdeal T) 0,
        x ≠ 0 → 0 < (lefschetzBilinForm T) h 0 (Nat.zero_le n) x x := by
  have hval_pos : 0 < (n.factorial : ℝ) * MvPolynomial.eval h (volumePoly T) :=
    mul_pos (Nat.cast_pos.mpr n.factorial_pos) ((eval_volumePoly_pos_ge_one T) hn hh)
  have hmk0 : ∀ P : MvPolynomial.homogeneousSubmodule (Fin N) ℝ 0,
      MvPolynomial.constantCoeff P.val = 0 →
        (Submodule.Quotient.mk P : gradedQuotient N (polytopeAnnIdeal T) 0) = 0 := fun P hc ↦ by
    rw [Submodule.Quotient.mk_eq_zero]; refine ((mem_comap_ann_iff T) P).mpr ?_
    rw [P.property.eq_C_constantCoeff, hc, map_zero, map_zero, LinearMap.zero_apply]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx
    have hc0 : MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h) ^ n * P.val)
        (volumePoly T)) = 0 := by rw [((mem_comap_ann_iff T) _).mp hx, map_zero]
    rw [P.property.eq_C_constantCoeff, mul_comm, polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_C,
      LinearMap.smul_apply, one_apply_eq_self, MvPolynomial.constantCoeff_smul, smul_eq_mul,
      constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T) h] at hc0
    exact hmk0 P ((mul_eq_zero.mp hc0).resolve_right hval_pos.ne')
  · intro x hx0; obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hc_ne : MvPolynomial.constantCoeff P.val ≠ 0 := fun hc ↦ hx0 (hmk0 P hc)
    rw [lefschetzBilinForm_apply, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero,
      P.property.eq_C_constantCoeff,
      show (supportLinearFormN h) ^ n * MvPolynomial.C (MvPolynomial.constantCoeff P.val) *
        MvPolynomial.C (MvPolynomial.constantCoeff P.val) =
        MvPolynomial.C (MvPolynomial.constantCoeff P.val * MvPolynomial.constantCoeff P.val) *
          (supportLinearFormN h) ^ n by rw [map_mul]; ring,
      polyDiffOp_mul, mul_apply_eq_comp, polyDiffOp_C, LinearMap.smul_apply, one_apply_eq_self,
      MvPolynomial.constantCoeff_smul, smul_eq_mul,
      constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T) h]
    exact mul_pos (mul_self_pos.mpr hc_ne) hval_pos

/-- **Dimension-1 Hodge--Riemann Base Case**: for any `1`-dimensional simple polytope type `T`
and any `h ∈ T.cone`, `T.SatisfiesHodgeRiemann h` holds. -/
theorem satisfiesHodgeRiemann_dim_one {N : ℕ} (T : SimplePolytopeType 1 N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) : (SatisfiesHodgeRiemann T) h := by
  obtain ⟨hinj0, hpos0⟩ := (degree_zero_lefschetz_and_hr T) le_rfl hh
  refine ⟨fun k hk ↦ ?_, fun k hk x _ hx0 ↦ ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0; exact hinj0
  · have hk0 : k = 0 := by omega
    subst hk0; exact hpos0 x hx0

private lemma brunnMinkowski_deg_one_nonpos {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) {u : Fin N → ℝ}
    (horth : MvPolynomial.constantCoeff
      (polyDiffOp ((supportLinearFormN h) ^ (n - 1) * supportLinearFormN u) (volumePoly T)) = 0) :
    MvPolynomial.constantCoeff
      (polyDiffOp ((supportLinearFormN h) ^ (n - 2) * supportLinearFormN u *
        supportLinearFormN u) (volumePoly T)) ≤ 0 := by
  let Lh := supportLinearFormN h; let Lu := supportLinearFormN u
  let c : ℕ → ℝ := fun j ↦ MvPolynomial.constantCoeff (polyDiffOp (Lu ^ j * Lh ^ (n - j))
    (volumePoly T))
  let W₀ : ℝ := (n.factorial : ℝ) * volume.real (halfspacePolytope T.normals h)
  have hW₀_pos : 0 < W₀ := mul_pos (Nat.cast_pos.mpr n.factorial_pos)
    ((volume_real_halfspacePolytope_pos_aux T) hh)
  let c₂ : ℝ := (n.choose 2 : ℝ) * c 2
  let S₃ : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ 3 ≤ j
  let R : ℝ → ℝ := fun t ↦ ∑ j ∈ S₃, (n.choose j : ℝ) * t ^ (j - 3) * c j
  have hexp : ∀ t : ℝ, (n.factorial : ℝ) * MvPolynomial.eval (h + t • u) (volumePoly T) =
      W₀ + c₂ * t ^ 2 + t ^ 3 * R t := fun t ↦ by
    have hL : supportLinearFormN (h + t • u) = t • Lu + (1 : ℝ) • Lh := by
      simp only [Lh, Lu, supportLinearFormN_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, Finset.smul_sum, mul_smul, one_smul]; rw [add_comm]
    rw [← constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T),
      ← mul_one ((supportLinearFormN (h + t • u)) ^ n), hL,
      constantCoeff_polyDiffOp_smul_add_smul_pow]
    simp only [one_pow, mul_one]
    let f : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * t ^ j * c j
    have hsplit : ∑ j ∈ Finset.range (n + 1), f j = f 0 + f 1 + f 2 + ∑ j ∈ S₃, f j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ 3 ≤ j),
        show (Finset.range (n + 1)).filter (fun j ↦ ¬ 3 ≤ j) = {0, 1, 2} by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]; omega,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [S₃]; ring
    have hf0 : f 0 = W₀ := by
      simp only [f, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, c, Lh,
        Nat.sub_zero,
          constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T),
        (eval_volumePoly_eq_volume_real T) hn hh, W₀]
    have hf1 : f 1 = 0 := by dsimp only [f, c]; rw [pow_one, pow_one, mul_comm Lu, horth, mul_zero]
    have hf3 : ∑ j ∈ S₃, f j = t ^ 3 * R t := by
      dsimp only [R]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj3 : 3 ≤ j := (Finset.mem_filter.mp hj).2; dsimp only [f]
      rw [show t ^ 3 * ((n.choose j : ℝ) * t ^ (j - 3) * c j) =
        (n.choose j : ℝ) * (t ^ 3 * t ^ (j - 3)) * c j by ring, ← pow_add,
        show 3 + (j - 3) = j by omega]
    change ∑ j ∈ Finset.range (n + 1), f j = _; rw [hsplit, hf0, hf1, hf3]; dsimp only [f, c₂]; ring
  obtain ⟨δ, hδ, hδ_cone⟩ := Metric.isOpen_iff.mp
    (T.isOpen_cone.preimage (by fun_prop : Continuous fun s : ℝ ↦ h + s • u)) (0 : ℝ)
    (by simpa using hh)
  let G : ℝ → ℝ := fun t ↦ 2 * W₀ * c₂ + t * (c₂ ^ 2 * t + W₀ * (R t - R (-t)) +
    c₂ * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t))
  have hG_le : ∀ t ∈ Set.Ioo (0 : ℝ) δ, G t ≤ 0 := fun t ⟨ht0, htδ⟩ ↦ by
    have hp : h + t • u ∈ T.cone :=
      hδ_cone (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
    have hm : h + (-t) • u ∈ T.cone :=
      hδ_cone (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht0]; exact htδ)
    let A := halfspacePolytope T.normals (h + t • u)
    let Bset := halfspacePolytope T.normals (h + (-t) • u)
    let C := halfspacePolytope T.normals h
    have hmid : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • Bset = C := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← T.halfspacePolytope_smul_add_smul hp hm (by norm_num) (by norm_num)]
      congr 1; ext i; simp; ring
    have hBM := TauCeti.volume_rpow_mul_volume_rpow_le (A := A) (B := Bset)
      (isClosed_halfspacePolytope T.normals (h + (-t) • u)).measurableSet.nullMeasurableSet
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hmid, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hBM
    have hhalf : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x ↦ by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    have hsq_enn : volume A * volume Bset ≤ volume C * volume C := by
      have hm := mul_le_mul' hBM hBM
      rwa [mul_mul_mul_comm, hhalf, hhalf] at hm
    have hreal := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.mul_ne_top
      (T.isCompact_halfspacePolytope hh).measure_lt_top.ne
      (T.isCompact_halfspacePolytope hh).measure_lt_top.ne) hsq_enn) (sq_nonneg (n.factorial : ℝ))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      ← Measure.real_def] at hreal
    have hAp : (n.factorial : ℝ) * volume.real A = W₀ + c₂ * t ^ 2 + t ^ 3 * R t := by
      rw [← (eval_volumePoly_eq_volume_real T) hn hp]; exact hexp t
    have hBm : (n.factorial : ℝ) * volume.real Bset = W₀ + c₂ * t ^ 2 - t ^ 3 * R (-t) := by
      rw [← (eval_volumePoly_eq_volume_real T) hn hm, hexp (-t)]; ring
    have hprod_le : (W₀ + c₂ * t ^ 2 + t ^ 3 * R t) * (W₀ + c₂ * t ^ 2 - t ^ 3 * R (-t)) ≤
        W₀ * W₀ := by rw [← hAp, ← hBm]; dsimp only [W₀, C]; linarith
    have hid : (W₀ + c₂ * t ^ 2 + t ^ 3 * R t) * (W₀ + c₂ * t ^ 2 - t ^ 3 * R (-t)) - W₀ * W₀ =
        t ^ 2 * G t := by dsimp [G]; ring
    exact nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos ht0)
  have h2_le : 2 * W₀ * c₂ ≤ 0 := le_of_tendsto
    (by simpa [G] using ((by dsimp [G, R]; fun_prop : Continuous G).continuousAt (x := 0)
      ).tendsto.mono_left nhdsWithin_le_nhds) (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) hG_le)
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hc2_le : c 2 ≤ 0 := nonpos_of_mul_nonpos_right
    (by dsimp only [c₂] at h2_le; linarith) (by positivity : 0 < 2 * W₀ * (n.choose 2 : ℝ))
  simpa only [c, Lh, Lu, show Lu ^ 2 * Lh ^ (n - 2) = Lh ^ (n - 2) * Lu * Lu by rw [sq]; ring]
    using hc2_le

private lemma degree_one_hr_of_hl {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone)
    (hHL1 : Function.Injective ((lefschetzPowMap T) h 1 (n - 2))) :
    ∀ x : gradedQuotient N (polytopeAnnIdeal T) 1,
      x ∈ (primitiveSubspace T) h 1 hn → x ≠ 0 → 0 < (lefschetzBilinForm T) h 1 hn x x := by
  let B₁ : LinearMap.BilinForm ℝ (gradedQuotient N (polytopeAnnIdeal T) 1) :=
    -(lefschetzBilinForm T) h 1 hn
  have hB₁_sym : B₁.IsSymm := ((isSymm_lefschetzBilinForm T) h 1 hn).neg
  let z : gradedQuotient N (polytopeAnnIdeal T) 1 :=
    Submodule.Quotient.mk ⟨supportLinearFormN h, isHomogeneous_supportLinearFormN h⟩
  have hrep : ∀ w : gradedQuotient N (polytopeAnnIdeal T) 1, ∃ u : Fin N → ℝ, w =
      Submodule.Quotient.mk ⟨supportLinearFormN u, isHomogeneous_supportLinearFormN u⟩ := fun w ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact ⟨fun i ↦ P.val.coeff (Finsupp.single i 1),
      congrArg Submodule.Quotient.mk (Subtype.ext
          (eq_supportLinearFormN_of_isHomogeneous_one P.property))⟩
  have hzz : 0 < B₁ z z := by
    change 0 < -(lefschetzBilinForm T) h 1 hn z z
    rw [lefschetzBilinForm_apply, pow_one, Nat.mul_one,
      show (supportLinearFormN h) ^ (n - 2) * supportLinearFormN h * supportLinearFormN h =
        (supportLinearFormN h) ^ n by
          rw [← pow_succ, ← pow_succ, show n - 2 + 1 + 1 = n by omega],
      constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T) h]
    linarith [mul_pos (Nat.cast_pos.mpr n.factorial_pos)
      ((eval_volumePoly_pos_ge_one T) (by omega) hh)]
  have horth : ∀ w : gradedQuotient N (polytopeAnnIdeal T) 1, B₁ w z = 0 → B₁ w w ≤ 0 := by
    intro w hw; obtain ⟨u, rfl⟩ := hrep w
    change -((lefschetzBilinForm T) h 1 hn _ _) = 0 at hw
    change -((lefschetzBilinForm T) h 1 hn _ _) ≤ 0
    rw [lefschetzBilinForm_apply, pow_one, Nat.mul_one] at hw ⊢
    have h0 : MvPolynomial.constantCoeff (polyDiffOp ((supportLinearFormN h) ^ (n - 1) *
        supportLinearFormN u) (volumePoly T)) = 0 := by
      rw [show (supportLinearFormN h) ^ (n - 1) * supportLinearFormN u =
        (supportLinearFormN h) ^ (n - 2) * supportLinearFormN u * supportLinearFormN h by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring]; linarith
    linarith [(brunnMinkowski_deg_one_nonpos T) hn hh h0]
  intro x hx hx0
  have hxz : B₁ x z = 0 := by
    obtain ⟨u, rfl⟩ := hrep x
    rw [mem_primitiveSubspace_iff, lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero] at hx
    change -((lefschetzBilinForm T) h 1 hn _ _) = 0
    rw [lefschetzBilinForm_apply, pow_one, Nat.mul_one,
      show (supportLinearFormN h) ^ (n - 2) * supportLinearFormN u * supportLinearFormN h =
        (supportLinearFormN h) ^ (n - 2 * 1 + 1) * supportLinearFormN u by
          rw [Nat.mul_one, pow_succ]; ring,
      ((mem_comap_ann_iff T) _).mp hx, map_zero, mul_zero, neg_zero]
  have hxx_ne : B₁ x x ≠ 0 := fun hxx0 ↦ hx0 <| by
    have hker : x ∈ ((lefschetzBilinForm T) h 1 hn).ker := by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
      have hy0 := hB₁_sym.eq_zero_of_nonpos_ker_of_self_eq_zero hzz horth hxz hxx0 y
      change -(lefschetzBilinForm T) h 1 hn x y = 0 at hy0; rw [LinearMap.zero_apply]; linarith
    rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap T), LinearMap.mem_ker] at hker
    exact hHL1 (by simpa [Nat.mul_one] using hker)
  have hneg : B₁ x x < 0 := lt_of_le_of_ne (horth x hxz) hxx_ne
  change -(lefschetzBilinForm T) h 1 hn x x < 0 at hneg; linarith

/-- **Dimension-2 Hodge--Riemann Base Case**: every `2`-dimensional simple polytope type satisfies
`SatisfiesHodgeRiemann h` for all `h ∈ T.cone`. -/
theorem satisfiesHodgeRiemann_dim_two {N : ℕ} (T : SimplePolytopeType 2 N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) : (SatisfiesHodgeRiemann T) h := by
  obtain ⟨hinj0, hpos0⟩ := (degree_zero_lefschetz_and_hr T) (by omega) hh
  have hinj1 : Function.Injective ((lefschetzPowMap T) h 1 0) := fun _ _ hxy ↦ by simpa using hxy
  have hpos1 := (degree_one_hr_of_hl T) (le_refl 2) hh hinj1
  refine ⟨fun k hk ↦ ?_, fun k hk x hx hx0 ↦ ?_⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hpos0 x hx0
    · exact hpos1 x hx hx0

/-- **Dimension-3 Hodge--Riemann Base Case**: every `3`-dimensional simple polytope type satisfies
`SatisfiesHodgeRiemann h` for all `h ∈ T.cone`. -/
theorem satisfiesHodgeRiemann_dim_three {N : ℕ} (T : SimplePolytopeType 3 N) {h : Fin N → ℝ}
    (hh : h ∈ T.cone) : (SatisfiesHodgeRiemann T) h := by
  have hHL : (SatisfiesHardLefschetz T) h :=
    (satisfiesHardLefschetz_of_facets_hodgeRiemann T) (by omega) hh fun i ↦
      (satisfiesHodgeRiemann_dim_two (T.facetType (by omega) i)) (T.facetHeightMap_mem_cone _ i hh)
  obtain ⟨_, hpos0⟩ := (degree_zero_lefschetz_and_hr T) (by omega) hh
  have hpos1 := (degree_one_hr_of_hl T) (by omega) hh (hHL 1 (by omega))
  refine ⟨hHL, fun k hk x hx hx0 ↦ ?_⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact hpos0 x hx0
  · exact hpos1 x hx hx0

/-- **Arbitrary-Dimension Simplex Hodge--Riemann Base Case** (`N`-general): if `1 ≤ n`,
`h ∈ T.cone`, and `finrank ℝ (gradedQuotient N T.polytopeAnnIdeal k) = 1` for every `k ≤ n`, then
`T.SatisfiesHodgeRiemann h` holds. -/
theorem satisfiesHodgeRiemann_of_finrank_eq_one {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 1 ≤ n) {h : Fin N → ℝ} (hh : h ∈ T.cone)
    (hdim : ∀ k ≤ n, Module.finrank ℝ (gradedQuotient N (polytopeAnnIdeal T) k) = 1) :
    (SatisfiesHodgeRiemann T) h := by
  obtain ⟨_, hpos0⟩ := (degree_zero_lefschetz_and_hr T) hn hh
  have hval_pos : 0 < (n.factorial : ℝ) * MvPolynomial.eval h (volumePoly T) :=
    mul_pos (Nat.cast_pos.mpr n.factorial_pos) ((eval_volumePoly_pos_ge_one T) hn hh)
  let L := supportLinearFormN h
  let e : ∀ k : ℕ, gradedQuotient N (polytopeAnnIdeal T) k := fun k ↦
    Submodule.Quotient.mk ⟨L ^ k, isHomogeneous_supportLinearFormN_pow h k⟩
  have he_ne : ∀ k ≤ n, e k ≠ 0 := fun k hk he0 ↦ by
    rw [Submodule.Quotient.mk_eq_zero] at he0
    have hmem_n : L ^ n ∈ (polytopeAnnIdeal T) := by
      rw [show L ^ n = L ^ (n - k) * L ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
      exact Ideal.mul_mem_left (polytopeAnnIdeal T) _ he0
    have h0 : MvPolynomial.constantCoeff (polyDiffOp (L ^ n) (volumePoly T)) = 0 := by
      rw [(mem_polytopeAnnIdeal_iff T).mp hmem_n, map_zero]
    rw [constantCoeff_polyDiffOp_pow_eq_factorial_mul_eval (isHomogeneous_volumePoly T) h] at h0
    linarith
  have hspan : ∀ k ≤ n, ∀ x : gradedQuotient N (polytopeAnnIdeal T) k, ∃ c : ℝ, x = c • e k := by
    intro k hk x; have := finiteDimensional_gradedQuotient N (polytopeAnnIdeal T) k
    have htop : (ℝ ∙ e k) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (he_ne k hk), hdim k hk])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show x ∈ (ℝ ∙ e k) by rw [htop]; trivial)
    exact ⟨c, hc.symm⟩
  have hpow_e : ∀ k r : ℕ, (lefschetzPowMap T) h k r (e k) = e (k + r) := fun k r ↦ by
    rw [lefschetzPowMap_apply]; congr 1; apply Subtype.ext
    change L ^ r * L ^ k = L ^ (k + r); rw [← pow_add, Nat.add_comm]
  refine ⟨fun k hk ↦ ?_, fun k hk x hx hx0 ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro x hx; obtain ⟨c, rfl⟩ := hspan k (by omega) x
    rw [map_smul, hpow_e] at hx
    rw [(smul_eq_zero.mp hx).resolve_right (he_ne (k + (n - 2 * k)) (by omega)), zero_smul]
  · cases k with
    | zero => exact hpos0 x hx0
    | succ k =>
      obtain ⟨c, rfl⟩ := hspan (k + 1) (by omega) x
      rw [mem_primitiveSubspace_iff, map_smul, hpow_e] at hx
      exact absurd (by rw [(smul_eq_zero.mp hx).resolve_right
        (he_ne (k + 1 + (n - 2 * (k + 1) + 1)) (by omega)), zero_smul]) hx0

/-- **Arbitrary-Dimension Simplex Hodge--Riemann Base Case** (via `MvPolynomial.hilbertFun`): if
`1 ≤ n`, `h ∈ T.cone`, and `MvPolynomial.hilbertFun ℝ m T.polytopeAnnIdeal k = 1` for all `k ≤ n`,
then `T.SatisfiesHodgeRiemann h` holds. -/
theorem satisfiesHodgeRiemann_of_hilbertFun_eq_one {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hn : 1 ≤ n) {h : Fin (m + 1) → ℝ} (hh : h ∈ T.cone)
    (hdim : ∀ k ≤ n, MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) k = 1) :
    (SatisfiesHodgeRiemann T) h :=
  (satisfiesHodgeRiemann_of_finrank_eq_one T) hn hh hdim

end SimplePolytopeType
open SimplePolytopeType

/-! ### Non-degenerate concrete witnesses on `squareSimplePolytopeType` -/

/-- Concrete Hodge--Riemann witness on `squareSimplePolytopeType` at `h = (1, 1, 1, 1)`. -/
theorem squareSimplePolytopeType_satisfiesHodgeRiemann :
    (SatisfiesHodgeRiemann squareSimplePolytopeType) (fun _ : Fin 4 ↦ (1 : ℝ)) :=
  (satisfiesHodgeRiemann_dim_two squareSimplePolytopeType) ones_mem_squareSimplePolytopeType_cone

/-- Active non-degenerate degree-`1` primitive witness on `squareSimplePolytopeType`: the class of
`X 0 + X 1 - X 2 - X 3` is nonzero, primitive at `h = (1, 1, 1, 1)`, and has positive Lefschetz
form value `8`. -/
private theorem squareSimplePolytopeType_primitive_witness :
    ∃ x : homogeneousQuotient 3 (polytopeAnnIdeal squareSimplePolytopeType) 1,
      x ∈ (primitiveSubspace squareSimplePolytopeType)
        (fun _ ↦ 1) 1 (le_refl 2) ∧ x ≠ 0 ∧
        (lefschetzBilinForm squareSimplePolytopeType)
          (fun _ ↦ 1) 1 (le_refl 2) x x = 8 := by
  let u : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then 1 else -1
  let h : Fin 4 → ℝ := fun _ ↦ 1
  let x : homogeneousQuotient 3 (polytopeAnnIdeal squareSimplePolytopeType) 1 :=
    Submodule.Quotient.mk ⟨supportLinearFormN u,
      isHomogeneous_supportLinearFormN u⟩
  have hpv : ∀ i : Fin 4,
    MvPolynomial.pderiv i (volumePoly squareSimplePolytopeType) =
      if i = 0 ∨ i = 1 then MvPolynomial.X 2 + MvPolynomial.X 3
      else MvPolynomial.X 0 + MvPolynomial.X 1 := fun i ↦ by
    rw [squareSimplePolytopeType_volumePoly]; fin_cases i <;> simp [MvPolynomial.pderiv_X]
  have hLu_vol : polyDiffOp (supportLinearFormN u)
      (volumePoly squareSimplePolytopeType) =
        (2 : ℝ) • (MvPolynomial.X 2 + MvPolynomial.X 3) -
        (2 : ℝ) • (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    rw [polyDiffOp_supportLinearFormN_apply, Fin.sum_univ_four]
    simp only [hpv, u, true_or, or_true, ↓reduceIte, Fin.reduceEq, or_self]; module
  have hprim : x ∈ (primitiveSubspace squareSimplePolytopeType) h 1 (le_refl 2) := by
    rw [mem_primitiveSubspace_iff, lefschetzPowMap_apply, Submodule.Quotient.mk_eq_zero]
    refine (mem_polytopeAnnIdeal_iff squareSimplePolytopeType).mpr ?_
    change polyDiffOp ((supportLinearFormN h) ^ 1 * supportLinearFormN u)
        (volumePoly squareSimplePolytopeType) = 0
    rw [pow_one, polyDiffOp_mul, mul_apply_eq_comp, hLu_vol,
      polyDiffOp_supportLinearFormN_apply, Fin.sum_univ_four]
    simp [h, MvPolynomial.pderiv_X]
  have hval : (lefschetzBilinForm squareSimplePolytopeType) h 1 (le_refl 2) x x = 8 := by
    rw [lefschetzBilinForm_apply, pow_one, Nat.mul_one, Nat.sub_self, pow_zero,
      one_mul, polyDiffOp_mul, mul_apply_eq_comp, hLu_vol,
      polyDiffOp_supportLinearFormN_apply, Fin.sum_univ_four]
    simp [u, MvPolynomial.pderiv_X]; norm_num
  exact ⟨x, hprim, fun hx0 ↦ by rw [hx0, map_zero] at hval; norm_num at hval, hval⟩

end PaperLib.Convex

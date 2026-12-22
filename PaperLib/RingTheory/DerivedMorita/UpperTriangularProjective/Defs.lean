module

public import PaperLib.RingTheory.DerivedMorita.AdditiveEnvelope
public import Mathlib.LinearAlgebra.Matrix.Block

import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# Upper-Triangular $2 \times 2$ Matrix Algebra, Center, and Idempotent Projectives

Over a commutative semiring or ring $K$, the upper-triangular $2 \times 2$ matrix $K$-algebra
$T_2(K) \subseteq M_2(K)$ provides the foundational algebraic model for Rickard--Keller derived
Morita separation:

1. **Matrix units and center**: `TauCeti.upperTriangularTwoSubalgebra K` cuts out upper-triangular
   $2 \times 2$ matrices (`M 1 0 = 0`) with carrier `TauCeti.UpperTriangularTwo K`, primitive
   orthogonal idempotents `TauCeti.upperTriangularIdemOne K` ($e_1$) and
   `TauCeti.upperTriangularIdemTwo K` ($e_2$), and strictly upper-triangular unit
   `TauCeti.upperTriangularUnitOneTwo K` ($e_{12}$). Its center is canonically $K$-algebra
   isomorphic to $K$ (`TauCeti.upperTriangularTwoCenterAlgEquiv`) and over any integral domain has
   only trivial idempotents (`TauCeti.isIdempotentElem_center_upperTriangularTwo_iff`), in contrast
   to the nontrivial central idempotent `TauCeti.prodFstCenterElem A₁ A₂` in $Z(A_1 \times A_2)$.
2. **Idempotent projective summands**: for any ring $A$ and orthogonal idempotents $e_1 + e_2 = 1$,
   `TauCeti.rightIdemSubmodule e₁` cuts out the finitely generated projective left ideal $A e_1$,
   decomposes the regular object `TauCeti.finiteProjectiveRegularObj A` into a biproduct
   (`TauCeti.rightIdemRegularIsoBiprod`), satisfies `TauCeti.rightIdem_hom_eq_zero` when
   $e_1 A e_2 = \{0\}$, and identifies $\mathrm{End}_A(A e) \simeq_{\mathrm{Alg}/K} K$ whenever the
   corner subalgebra $e A e$ is $1$-dimensional (`TauCeti.rightIdemEndAlgEquiv`).

## Main declarations

* `Subring.instAlgebraCenter`, `TauCeti.upperTriangularTwoSubalgebra`, `TauCeti.UpperTriangularTwo`,
  `TauCeti.upperTriangularIdemOne`, `TauCeti.upperTriangularIdemTwo`,
  `TauCeti.upperTriangularUnitOneTwo`, `TauCeti.upperTriangularTwoCenterAlgEquiv`,
  `TauCeti.isIdempotentElem_center_upperTriangularTwo_iff`, `TauCeti.prodFstCenterElem_ne_zero`,
  `TauCeti.prodFstCenterElem_ne_one`: $T_2(K)$, matrix units, center $K$-algebra equivalence, and
  central connectedness vs. $A_1 \times A_2$.
* `TauCeti.rightIdemSubmodule`, `TauCeti.rightIdemPairDecomp`,
  `TauCeti.finiteProjective_rightIdemSubmodule`, `TauCeti.rightIdemRegularIsoBiprod`,
  `TauCeti.rightIdem_hom_eq_zero`, `TauCeti.rightIdemEndAlgEquiv`: right-multiplication idempotent
  left ideals, biproduct decompositions, morphism vanishing, and $1$-dimensional corner endomorphism
  equivalences.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix
open scoped ModuleCat.Algebra

universe u

/-! ### 1. Center Algebra Instance and Upper-Triangular $2 \times 2$ Matrix Algebra $T_2(K)$ -/

namespace Subring

/-- For any $R$-algebra $A$ over a commutative ring $R$, `Subring.center A` inherits the canonical
$R$-algebra structure from `Subalgebra.center R A`. -/
instance instAlgebraCenter {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    Algebra R (Subring.center A) :=
  inferInstanceAs (Algebra R (Subalgebra.center R A))

end Subring

namespace TauCeti

section SemiringMatrixUnits
variable (K : Type u) [CommSemiring K]

/-- The $K$-subalgebra $T_2(K) \subseteq M_2(K)$ of upper-triangular $2 \times 2$ matrices over a
commutative semiring $K$. -/
@[expose] def upperTriangularTwoSubalgebra : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := { M : Matrix (Fin 2) (Fin 2) K | M.IsUpperTriangular }
  zero_mem' := BlockTriangular.zero
  one_mem' := blockTriangular_one
  add_mem' hM hN := hM.add hN
  mul_mem' hM hN := hM.mul hN
  algebraMap_mem' r := blockTriangular_algebraMap r

theorem upperTriangularTwoSubalgebra_def :
    (upperTriangularTwoSubalgebra K : Set (Matrix (Fin 2) (Fin 2) K)) =
      { M : Matrix (Fin 2) (Fin 2) K | M.IsUpperTriangular } := rfl

variable {K} in
/-- A $2 \times 2$ matrix $M$ lies in `TauCeti.upperTriangularTwoSubalgebra K` if and only if its
lower-left entry $M_{1, 0}$ vanishes. -/
@[simp, grind =]
theorem mem_upperTriangularTwoSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) K} :
    M ∈ upperTriangularTwoSubalgebra K ↔ M 1 0 = 0 := by
  refine ⟨fun h ↦ h (by decide : (0 : Fin 2) < 1), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact absurd hij (by decide)
  · exact h
  · exact absurd hij (lt_irrefl _)

/-- Carrier type of the upper-triangular $2 \times 2$ matrix $K$-algebra $T_2(K)$. -/
abbrev UpperTriangularTwo : Type u := ↥(upperTriangularTwoSubalgebra K)

/-- The upper-left primitive idempotent $e_1 = E_{0, 0} \in T_2(K)$. -/
@[expose] def upperTriangularIdemOne : UpperTriangularTwo K :=
  ⟨single 0 0 1, blockTriangular_single (by decide) 1⟩

@[simp, grind =]
theorem upperTriangularIdemOne_coe :
    (upperTriangularIdemOne K : Matrix (Fin 2) (Fin 2) K) = single 0 0 1 := rfl

/-- The lower-right primitive idempotent $e_2 = E_{1, 1} \in T_2(K)$. -/
@[expose] def upperTriangularIdemTwo : UpperTriangularTwo K :=
  ⟨single 1 1 1, blockTriangular_single (by decide) 1⟩

@[simp, grind =]
theorem upperTriangularIdemTwo_coe :
    (upperTriangularIdemTwo K : Matrix (Fin 2) (Fin 2) K) = single 1 1 1 := rfl

/-- The strictly upper-triangular matrix unit $e_{12} = E_{0, 1} \in T_2(K)$. -/
@[expose] def upperTriangularUnitOneTwo : UpperTriangularTwo K :=
  ⟨single 0 1 1, blockTriangular_single (by decide) 1⟩

@[simp, grind =]
theorem upperTriangularUnitOneTwo_coe :
    (upperTriangularUnitOneTwo K : Matrix (Fin 2) (Fin 2) K) = single 0 1 1 := rfl

@[simp, grind =]
theorem upperTriangularIdemOne_mul_self :
    upperTriangularIdemOne K * upperTriangularIdemOne K = upperTriangularIdemOne K := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularIdemTwo_mul_self :
    upperTriangularIdemTwo K * upperTriangularIdemTwo K = upperTriangularIdemTwo K := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularIdemOne_mul_idemTwo :
    upperTriangularIdemOne K * upperTriangularIdemTwo K = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularIdemTwo_mul_idemOne :
    upperTriangularIdemTwo K * upperTriangularIdemOne K = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularIdemOne_mul_unitOneTwo :
    upperTriangularIdemOne K * upperTriangularUnitOneTwo K = upperTriangularUnitOneTwo K := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularUnitOneTwo_mul_idemTwo :
    upperTriangularUnitOneTwo K * upperTriangularIdemTwo K = upperTriangularUnitOneTwo K := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularIdemTwo_mul_unitOneTwo :
    upperTriangularIdemTwo K * upperTriangularUnitOneTwo K = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularUnitOneTwo_mul_idemOne :
    upperTriangularUnitOneTwo K * upperTriangularIdemOne K = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

@[simp, grind =]
theorem upperTriangularUnitOneTwo_mul_self :
    upperTriangularUnitOneTwo K * upperTriangularUnitOneTwo K = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, single]

/-- Complete orthogonal decomposition $e_1 + e_2 = 1$ in $T_2(K)$. -/
theorem upperTriangularIdemOne_add_idemTwo :
    upperTriangularIdemOne K + upperTriangularIdemTwo K = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [single]

/-- Basis expansion $M = M_{0, 0} e_1 + M_{0, 1} e_{12} + M_{1, 1} e_2$ for every $M \in T_2(K)$. -/
theorem upperTriangularTwo_eq_linear_comb (M : UpperTriangularTwo K) :
    M = (M : Matrix (Fin 2) (Fin 2) K) 0 0 • upperTriangularIdemOne K +
      (M : Matrix (Fin 2) (Fin 2) K) 0 1 • upperTriangularUnitOneTwo K +
      (M : Matrix (Fin 2) (Fin 2) K) 1 1 • upperTriangularIdemTwo K := by
  have h10 := (mem_upperTriangularTwoSubalgebra_iff).mp M.property
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [single, h10]

/-- `TauCeti.UpperTriangularTwo K` is a finite $K$-module spanned by $\{e_1, e_{12}, e_2\}$. -/
instance instModuleFiniteUpperTriangularTwo : Module.Finite K (UpperTriangularTwo K) := by
  classical
  refine ⟨⟨{upperTriangularIdemOne K, upperTriangularUnitOneTwo K, upperTriangularIdemTwo K}, ?_⟩⟩
  rw [eq_top_iff]; intro M _; rw [upperTriangularTwo_eq_linear_comb K M]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end SemiringMatrixUnits

section CenterAndIdempotents

/-- Canonical $K$-algebra isomorphism $K \xrightarrow{\sim} Z(T_2(K))$ identifying the center of
$T_2(K)$ over any commutative ring $K$ with scalar multiples of the identity matrix. -/
@[expose] def upperTriangularTwoCenterAlgEquiv (K : Type u) [CommRing K] :
    K ≃ₐ[K] Subring.center (UpperTriangularTwo K) where
  toFun k := algebraMap K (Subring.center (UpperTriangularTwo K)) k
  invFun z := (z.val : Matrix (Fin 2) (Fin 2) K) 0 0
  left_inv k := by
    change (algebraMap K (Matrix (Fin 2) (Fin 2) K) k) 0 0 = k
    simp [Algebra.algebraMap_eq_smul_one]
  right_inv z := by
    have hz12 : z.val * upperTriangularUnitOneTwo K = upperTriangularUnitOneTwo K * z.val :=
      (Subring.mem_center_iff.mp z.property _).symm
    have hz1 : z.val * upperTriangularIdemOne K = upperTriangularIdemOne K * z.val :=
      (Subring.mem_center_iff.mp z.property _).symm
    have h01 : (z.val : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, single] using
        (congr_fun (congr_fun (congrArg Subtype.val hz1) 0) 1).symm
    have hdiag :
        (z.val : Matrix (Fin 2) (Fin 2) K) 0 0 = (z.val : Matrix (Fin 2) (Fin 2) K) 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, single] using
        congr_fun (congr_fun (congrArg Subtype.val hz12) 0) 1
    have h10 := (mem_upperTriangularTwoSubalgebra_iff).mp z.val.property
    apply Subtype.ext; apply Subtype.ext
    change algebraMap K (Matrix (Fin 2) (Fin 2) K) ((z.val : Matrix (Fin 2) (Fin 2) K) 0 0) =
      z.val.val
    ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one, h01, h10, hdiag]
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' r x := by
    rw [smul_eq_mul, map_mul, Algebra.smul_def]

@[simp, grind =]
theorem upperTriangularTwoCenterAlgEquiv_apply (K : Type u) [CommRing K] (k : K) :
    upperTriangularTwoCenterAlgEquiv K k =
      algebraMap K (Subring.center (UpperTriangularTwo K)) k := rfl

@[simp, grind =]
theorem upperTriangularTwoCenterAlgEquiv_symm_apply (K : Type u) [CommRing K]
    (z : Subring.center (UpperTriangularTwo K)) :
    (upperTriangularTwoCenterAlgEquiv K).symm z =
      (z.val : Matrix (Fin 2) (Fin 2) K) 0 0 := rfl

/-- Over an integral domain $K$, the center $Z(T_2(K)) \cong K$ is an integral domain. -/
instance instIsDomainCenterUpperTriangularTwo (K : Type u) [CommRing K] [IsDomain K] :
    IsDomain (Subring.center (UpperTriangularTwo K)) :=
  (upperTriangularTwoCenterAlgEquiv K).symm.toRingEquiv.isDomain

/-- Over an integral domain $K$, the center $Z(T_2(K))$ is centrally connected: its only idempotents
are $0$ and $1$. -/
@[grind =]
theorem isIdempotentElem_center_upperTriangularTwo_iff {K : Type u} [CommRing K] [IsDomain K]
    {c : Subring.center (UpperTriangularTwo K)} :
    IsIdempotentElem c ↔ c = 0 ∨ c = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one

/-- Whenever $A_1$ is nontrivial, $(1, 0) \in Z(A_1 \times A_2)$ is nonzero. -/
theorem prodFstCenterElem_ne_zero (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] [Nontrivial A₁] :
    prodFstCenterElem A₁ A₂ ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun z : Subring.center (A₁ × A₂) ↦ z.val.1) h)

/-- Whenever $A_2$ is nontrivial, $(1, 0) \in Z(A_1 \times A_2)$ is distinct from $1$. -/
theorem prodFstCenterElem_ne_one (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] [Nontrivial A₂] :
    prodFstCenterElem A₁ A₂ ≠ 1 := fun h ↦
  zero_ne_one (congrArg (fun z : Subring.center (A₁ × A₂) ↦ z.val.2) h)

end CenterAndIdempotents

/-! ### 2. Idempotent Left Ideals and Corner Endomorphism Equivalences -/

section IdempotentProjectiveHelpers

/-- Right-multiplication left ideal $\{x \in A \mid x e = x\}$ associated to an idempotent $e$. -/
@[expose] def rightIdemSubmodule {A : Type u} [Ring A] (e : A) : Submodule A A where
  carrier := { x : A | x * e = x }
  zero_mem' := zero_mul e
  add_mem' {a b} ha hb := by change (a + b) * e = a + b; rw [add_mul, ha, hb]
  smul_mem' a x hx := by change (a * x) * e = a * x; rw [mul_assoc, hx]

theorem rightIdemSubmodule_def {A : Type u} [Ring A] (e : A) :
    (rightIdemSubmodule e : Set A) = { x : A | x * e = x } := rfl

@[simp, grind =]
theorem mem_rightIdemSubmodule_iff {A : Type u} [Ring A] {e x : A} :
    x ∈ rightIdemSubmodule e ↔ x * e = x := Iff.rfl

/-- Orthogonal idempotent direct-sum decomposition $A \simeq_A A e_1 \times A e_2$. -/
@[expose] def rightIdemPairDecomp {A : Type u} [Ring A] {e₁ e₂ : A}
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂) (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (htot : e₁ + e₂ = 1) : A ≃ₗ[A] ↥(rightIdemSubmodule e₁) × ↥(rightIdemSubmodule e₂) where
  toFun x := (⟨x * e₁, by change (x * e₁) * e₁ = _; rw [mul_assoc, he₁]⟩,
    ⟨x * e₂, by change (x * e₂) * e₂ = _; rw [mul_assoc, he₂]⟩)
  map_add' x y := Prod.ext (Subtype.ext (add_mul x y _)) (Subtype.ext (add_mul x y _))
  map_smul' a x := Prod.ext (Subtype.ext (mul_assoc a x _)) (Subtype.ext (mul_assoc a x _))
  invFun p := p.1.val + p.2.val
  left_inv x := by change x * e₁ + x * e₂ = x; rw [← mul_add, htot, mul_one]
  right_inv p := Prod.ext
    (Subtype.ext (by
      change (p.1.val + p.2.val) * e₁ = p.1.val
      rw [add_mul, p.1.property, ← p.2.property, mul_assoc, h21, mul_zero, add_zero]))
    (Subtype.ext (by
      change (p.1.val + p.2.val) * e₂ = p.2.val
      rw [add_mul, p.2.property, ← p.1.property, mul_assoc, h12, mul_zero, zero_add]))

/-- Whenever $e_1 + e_2 = 1$ are orthogonal idempotents in $A$, `rightIdemSubmodule e₁` is finitely
generated and projective over $A$. -/
theorem finiteProjective_rightIdemSubmodule {A : Type u} [Ring A] {e₁ e₂ : A}
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂) (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (htot : e₁ + e₂ = 1) :
    finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e₁)) := by
  let proj := (LinearMap.fst _ _ _).comp (rightIdemPairDecomp he₁ he₂ h12 h21 htot).toLinearMap
  exact finiteProjectiveModules_iff.mpr
    ⟨Module.Finite.of_surjective proj fun x ↦ ⟨x.val, Subtype.ext x.property⟩,
      Module.Projective.of_split (rightIdemSubmodule e₁).subtype proj
        (LinearMap.ext fun x ↦ Subtype.ext x.property)⟩

/-- Direct-sum decomposition of `TauCeti.finiteProjectiveRegularObj A` induced by a complete pair of
orthogonal idempotents $e_1 + e_2 = 1$. -/
noncomputable def rightIdemRegularIsoBiprod {A : Type u} [Ring A] {e₁ e₂ : A}
    (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂) (h12 : e₁ * e₂ = 0) (h21 : e₂ * e₁ = 0)
    (htot : e₁ + e₂ = 1)
    (hP₁ : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e₁)))
    (hP₂ : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e₂))) :
    finiteProjectiveRegularObj A ≅
      (⟨ModuleCat.of A ↥(rightIdemSubmodule e₁), hP₁⟩ :
        (finiteProjectiveModules A).FullSubcategory) ⊞
      ⟨ModuleCat.of A ↥(rightIdemSubmodule e₂), hP₂⟩ :=
  let P₁ : (finiteProjectiveModules A).FullSubcategory :=
    ⟨ModuleCat.of A ↥(rightIdemSubmodule e₁), hP₁⟩
  let P₂ : (finiteProjectiveModules A).FullSubcategory :=
    ⟨ModuleCat.of A ↥(rightIdemSubmodule e₂), hP₂⟩
  let _ : PreservesBinaryBiproducts (finiteProjectiveModules A).ι :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (finiteProjectiveModules A).fullyFaithfulι.preimageIso
    ((rightIdemPairDecomp he₁ he₂ h12 h21 htot).toModuleIso ≪≫
      (ModuleCat.biprodIsoProd P₁.obj P₂.obj).symm ≪≫
      ((finiteProjectiveModules A).ι.mapBiprod P₁ P₂).symm)

/-- Any morphism $A e_1 \to A e_2$ in $\mathrm{proj}\text{-}A$ vanishes whenever $e_1$ is
idempotent and $e_1 A e_2 = \{0\}$. -/
theorem rightIdem_hom_eq_zero {A : Type u} [Ring A] {e₁ e₂ : A} (he₁ : e₁ * e₁ = e₁)
    (hvan : ∀ x : A, e₁ * x * e₂ = 0)
    {hP₁ : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e₁))}
    {hP₂ : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e₂))}
    (f : (⟨ModuleCat.of A ↥(rightIdemSubmodule e₁), hP₁⟩ :
        (finiteProjectiveModules A).FullSubcategory) ⟶
      ⟨ModuleCat.of A ↥(rightIdemSubmodule e₂), hP₂⟩) : f = 0 := by
  let φ : ↥(rightIdemSubmodule e₁) →ₗ[A] ↥(rightIdemSubmodule e₂) := ModuleCat.Hom.hom f.hom
  let g1 : ↥(rightIdemSubmodule e₁) := ⟨e₁, he₁⟩
  have hact : e₁ * (φ g1).val = (φ g1).val :=
    congrArg Subtype.val (show e₁ • φ g1 = φ g1 by
      rw [← φ.map_smul, show e₁ • g1 = g1 from Subtype.ext he₁])
  have hg0 : φ g1 = 0 := Subtype.ext (by rw [← (φ g1).property, ← hact, hvan]; rfl)
  apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : ↥(rightIdemSubmodule e₁)) ↦ ?_
  have hx : x = x.val • g1 := Subtype.ext x.property.symm
  change φ x = 0; rw [hx, φ.map_smul, hg0, smul_zero]

/-- Canonical $K$-algebra isomorphism $\mathrm{End}_A(A e) \xrightarrow{\sim} K$ for an idempotent
$e \in A$ whose corner subalgebra $e A e$ is $1$-dimensional over $K$, witnessed by a $K$-linear
functional `eval : A →ₗ[K] K` with `eval e = 1` and `e * x * e = eval (e * x * e) • e`. -/
def rightIdemEndAlgEquiv (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    {e : A} (he : e * e = e) (eval : A →ₗ[K] K) (heval : eval e = 1)
    (hcorner : ∀ x : A, e * x * e = eval (e * x * e) • e)
    (hP : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e))) :
    End (⟨ModuleCat.of A ↥(rightIdemSubmodule e), hP⟩ :
      (finiteProjectiveModules A).FullSubcategory) ≃ₐ[K] K where
  toFun f := eval ((ModuleCat.Hom.hom f.asHom.hom) (⟨e, he⟩ : ↥(rightIdemSubmodule e))).val
  invFun k := algebraMap K _ k
  left_inv f := by
    let P : (finiteProjectiveModules A).FullSubcategory :=
      ⟨ModuleCat.of A ↥(rightIdemSubmodule e), hP⟩
    let φ : ↥(rightIdemSubmodule e) →ₗ[A] ↥(rightIdemSubmodule e) := ModuleCat.Hom.hom f.asHom.hom
    let g : ↥(rightIdemSubmodule e) := ⟨e, he⟩
    have hg : e * (φ g).val * e = (φ g).val := by
      have h1 : e * (φ g).val = (φ g).val :=
        congrArg Subtype.val (show e • φ g = φ g by
          rw [← φ.map_smul, show e • g = g from Subtype.ext he])
      rw [h1, (φ g).property]
    let c := eval (φ g).val
    have hφg : φ g = algebraMap K A c • g := by
      apply Subtype.ext
      change (φ g).val = algebraMap K A c • e
      rw [algebraMap_smul, ← hg]
      simpa [c, hg] using hcorner (φ g).val
    apply End.ext; apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x : ↥(rightIdemSubmodule e)) ↦ ?_
    have halg : (algebraMap K (End P) c).asHom = c • 𝟙 P := by
      rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom]
    change (ModuleCat.Hom.hom ((algebraMap K (End P) c).asHom).hom) x = φ x
    rw [halg, ObjectProperty.smul_hom, InducedCategory.id_hom]
    change algebraMap K A c • x = φ x
    have hx : x = x.val • g := Subtype.ext x.property.symm
    conv_rhs => rw [hx]
    rw [φ.map_smul, hφg, ← smul_assoc]
    have hcomm : (x.val • algebraMap K A c : A) = algebraMap K A c * x.val := by
      rw [smul_eq_mul, ← Algebra.commutes]
    rw [hcomm, ← smul_eq_mul, smul_assoc, ← hx]
  right_inv k := by
    let P : (finiteProjectiveModules A).FullSubcategory :=
      ⟨ModuleCat.of A ↥(rightIdemSubmodule e), hP⟩
    have halg : (algebraMap K (End P) k).asHom = k • 𝟙 P := by
      rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom]
    change eval ((ModuleCat.Hom.hom ((algebraMap K (End P) k).asHom).hom)
      (⟨e, he⟩ : ↥(rightIdemSubmodule e))).val = k
    rw [halg, ObjectProperty.smul_hom, InducedCategory.id_hom]
    change eval (algebraMap K A k • e) = k
    rw [algebraMap_smul, eval.map_smul, heval, smul_eq_mul, mul_one]
  map_mul' f₁ f₂ := by
    let φ₁ : ↥(rightIdemSubmodule e) →ₗ[A] ↥(rightIdemSubmodule e) := ModuleCat.Hom.hom f₁.asHom.hom
    let φ₂ : ↥(rightIdemSubmodule e) →ₗ[A] ↥(rightIdemSubmodule e) := ModuleCat.Hom.hom f₂.asHom.hom
    let g : ↥(rightIdemSubmodule e) := ⟨e, he⟩
    have hg₂ : e * (φ₂ g).val * e = (φ₂ g).val := by
      have h1 : e * (φ₂ g).val = (φ₂ g).val :=
        congrArg Subtype.val (show e • φ₂ g = φ₂ g by
          rw [← φ₂.map_smul, show e • g = g from Subtype.ext he])
      rw [h1, (φ₂ g).property]
    have hφ₂ : φ₂ g = algebraMap K A (eval (φ₂ g).val) • g := by
      apply Subtype.ext
      change (φ₂ g).val = algebraMap K A (eval (φ₂ g).val) • e
      rw [algebraMap_smul, ← hg₂]
      simpa [hg₂] using hcorner (φ₂ g).val
    change eval (φ₁ (φ₂ g)).val = eval (φ₁ g).val * eval (φ₂ g).val
    conv_lhs => rw [hφ₂, φ₁.map_smul]
    change eval (algebraMap K A (eval (φ₂ g).val) • (φ₁ g).val) = _
    rw [algebraMap_smul, eval.map_smul, smul_eq_mul, mul_comm]
  map_add' _ _ := eval.map_add _ _
  map_smul' k f := by
    rw [End.smul_asHom, ObjectProperty.smul_hom]
    change eval (algebraMap K A k •
      ((ModuleCat.Hom.hom f.asHom.hom) (⟨e, he⟩ : ↥(rightIdemSubmodule e))).val) = _
    rw [algebraMap_smul, eval.map_smul]

@[simp, grind =]
theorem rightIdemEndAlgEquiv_apply (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    {e : A} (he : e * e = e) (eval : A →ₗ[K] K) (heval : eval e = 1)
    (hcorner : ∀ x : A, e * x * e = eval (e * x * e) • e)
    (hP : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e)))
    (f : End (⟨ModuleCat.of A ↥(rightIdemSubmodule e), hP⟩ :
      (finiteProjectiveModules A).FullSubcategory)) :
    rightIdemEndAlgEquiv K he eval heval hcorner hP f =
      eval ((ModuleCat.Hom.hom f.asHom.hom) (⟨e, he⟩ : ↥(rightIdemSubmodule e))).val := by rfl

@[simp, grind =]
theorem rightIdemEndAlgEquiv_symm_apply (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    {e : A} (he : e * e = e) (eval : A →ₗ[K] K) (heval : eval e = 1)
    (hcorner : ∀ x : A, e * x * e = eval (e * x * e) • e)
    (hP : finiteProjectiveModules A (ModuleCat.of A ↥(rightIdemSubmodule e))) (k : K) :
    (rightIdemEndAlgEquiv K he eval heval hcorner hP).symm k =
      algebraMap K (End (⟨ModuleCat.of A ↥(rightIdemSubmodule e), hP⟩ :
        (finiteProjectiveModules A).FullSubcategory)) k := by rfl

end IdempotentProjectiveHelpers

end TauCeti

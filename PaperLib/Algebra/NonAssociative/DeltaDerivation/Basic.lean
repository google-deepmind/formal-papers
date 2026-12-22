module

public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.Algebra.Ring.CentroidHom
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.LinearCombination

/-!
# δ-Derivations, Centroids, Unital Reduction, and Direct Products

Foundational theory of commutative centers, centroid maps, and $\delta$-derivations (in the sense
of Filippov and Kaygorodov) over arbitrary nonassociative rings and algebras, bridging directly to
Mathlib's `CentroidHom`, `TauCeti.derivationLieAlgebra`, and `NonAssocRing.assocCenter` from
`PaperLib.Algebra.NonAssociative.Alternative`.

1. **Commutative center**: `NonAssocRing.commCenter R A` collects elements commuting with every
   element of `A`, containing `NonAssocRing.assocCenterSubalgebra R A` and coinciding with it for
   associative rings.
2. **Centroid maps**: `NonAssocRing.IsCentroidMap` and `NonAssocRing.centroidSubmodule R A`,
   bridged to Mathlib's `CentroidHom A` and identified in the unital case with multiplication by
   elements of `NonAssocRing.assocCenter A`.
3. **$\delta$-derivations**: `NonAssocRing.IsDeltaDerivation`,
   `NonAssocRing.deltaDerivationSubmodule R A δ`, trivial/nontrivial predicates, and
   `NonAssocRing.HasNoNontrivialDeltaDerivations`, identifying $1$-derivations with
   `TauCeti.derivationLieAlgebra R A` and showing that centroid maps are $\delta$-derivations
   whenever $2\delta = 1$.
4. **Unital reduction**: in any unital nonassociative algebra, a $\delta$-derivation obeys
   $(1 - 2\delta)\varphi(1) = 0$ and $(1 - \delta)\varphi(x) = \delta(\varphi(1) x) =
   \delta(x\varphi(1))$. Over a field, every nontrivial $\delta$-derivation forces $2\delta = 1$,
   $\mathrm{char} \ne 2$, $\delta = 2^{-1}$, $\varphi(1) \in Z_{\mathrm{comm}}(A)$, and
   $\varphi = L_{\varphi(1)} = R_{\varphi(1)}$.
5. **Transport and direct products**: invariance across multiplicative linear equivalences,
   coordinate idempotent invariance for arbitrary indexed products `∀ i : ι, A i`, and closure of
   `HasNoNontrivialDeltaDerivations` under arbitrary direct products `Pi` and binary products
   `A × B`.

## Main declarations

- `NonAssocRing.commCenter`, `NonAssocRing.assocCenter_le_commCenter`,
  `NonAssocRing.commCenter_eq_assocCenterSubalgebra`
- `NonAssocRing.IsCentroidMap`, `NonAssocRing.IsCentroidMap.toCentroidHom`,
  `NonAssocRing.ofCentroidHom`, `NonAssocRing.isCentroidMap_iff_exists_centroidHom`,
  `NonAssocRing.centroidSubmodule`, `NonAssocRing.IsCentroidMap.map_one_mem_assocCenter`,
  `NonAssocRing.isCentroidMap_mulLeft_iff_mem_assocCenter`,
  `NonAssocRing.isCentroidMap_mulRight_iff_mem_assocCenter`
- `NonAssocRing.IsDeltaDerivation`, `NonAssocRing.deltaDerivationSubmodule`,
  `NonAssocRing.isDeltaDerivation_one_iff_mem_derivationLieAlgebra`,
  `NonAssocRing.deltaDerivationSubmodule_one_eq_derivationLieAlgebra`,
  `NonAssocRing.IsCentroidMap.isDeltaDerivation_of_two_mul_eq_one`,
  `NonAssocRing.IsTrivialDeltaDerivation`, `NonAssocRing.IsNontrivialDeltaDerivation`,
  `NonAssocRing.HasNoNontrivialDeltaDerivations`
- `NonAssocRing.IsDeltaDerivation.one_sub_two_mul_smul_map_one_eq_zero`,
  `NonAssocRing.IsDeltaDerivation.one_sub_smul_apply_eq_map_one_mul`,
  `NonAssocRing.IsDeltaDerivation.one_sub_smul_apply_eq_mul_map_one`,
  `NonAssocRing.IsDeltaDerivation.isCentroidMap_iff_map_one_mem_assocCenter`,
  `NonAssocRing.IsNontrivialDeltaDerivation.delta_eq_inv_two`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_of_two_eq_zero`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_iff_forall_inv_two`
- `NonAssocRing.HasNoNontrivialDeltaDerivations.iff_of_linearEquiv`,
  `NonAssocRing.IsDeltaDerivation.map_single_apply_eq_zero_of_ne`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_pi`,
  `NonAssocRing.hasNoNontrivialDeltaDerivations_prod`

## References

* Ivan Kaygorodov, Elizaveta Okhapkina, *$δ$-derivations of semisimple finite-dimensional
  structurable algebras*, arXiv:1212.0618 (2012) (source licensed under CC0 1.0).
-/

public section

namespace NonAssocRing

/-! ### 1. Commutative center -/

section CommCenter

variable (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- The *commutative center* $Z_{\mathrm{comm}}(A) = \{c \in A \mid \forall x,\, c x = x c\}$ of a
nonassociative `R`-algebra `A`, as an `R`-submodule of `A`. -/
def commCenter : Submodule R A where
  carrier := {c : A | ∀ x : A, c * x = x * c}
  zero_mem' x := by rw [zero_mul, mul_zero]
  add_mem' {a b} ha hb x := by rw [add_mul, mul_add, ha x, hb x]
  smul_mem' r a ha x := by rw [smul_mul_assoc, ha x, mul_smul_comm]

variable {R A}

/-- Carrier set definition of `NonAssocRing.commCenter`. -/
theorem commCenter_def : (commCenter R A : Set A) = {c : A | ∀ x : A, c * x = x * c} := by rfl

/-- Membership characterization for `NonAssocRing.commCenter`. -/
@[simp, grind =]
theorem mem_commCenter_iff {c : A} : c ∈ commCenter R A ↔ ∀ x : A, c * x = x * c := Iff.rfl

end CommCenter

section CommCenterSpecial

/-- In a unital nonassociative semiring, `1` lies in the commutative center. -/
theorem one_mem_commCenter {R A : Type*} [Semiring R] [NonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : (1 : A) ∈ commCenter R A :=
  mem_commCenter_iff.mpr fun x ↦ by rw [one_mul, mul_one]

/-- In a commutative nonassociative semiring, the commutative center is the entire algebra. -/
theorem commCenter_eq_top (R A : Type*) [Semiring R] [NonUnitalNonAssocCommSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    commCenter R A = ⊤ :=
  eq_top_iff.mpr fun c _ ↦ mem_commCenter_iff.mpr fun x ↦ mul_comm c x

/-- Every element of `NonAssocRing.assocCenter A` lies in `NonAssocRing.commCenter R A`. -/
theorem mem_commCenter_of_mem_assocCenter {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {c : A} (hc : c ∈ assocCenter A) :
    c ∈ commCenter R A :=
  mem_commCenter_iff.mpr (mem_assocCenter_iff.mp hc).2

/-- The commutative-associative center subalgebra is contained in the commutative center. -/
theorem assocCenter_le_commCenter (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (assocCenterSubalgebra R A).toSubmodule ≤ commCenter R A :=
  fun _ hc ↦ mem_commCenter_of_mem_assocCenter (mem_assocCenterSubalgebra_iff.mp hc)

/-- In an associative non-unital ring, membership in `assocCenter A` coincides with membership in
`commCenter R A`. -/
theorem mem_assocCenter_iff_mem_commCenter {R A : Type*} [Semiring R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {c : A} :
    c ∈ assocCenter A ↔ c ∈ commCenter R A := by
  rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff, mem_middleNucleus_iff,
    mem_rightNucleus_iff, mem_commCenter_iff]
  simp only [associator_apply, mul_assoc, sub_self, implies_true, and_self, true_and]

/-- In an associative non-unital algebra, the commutative center equals the commutative-associative
center subalgebra. -/
theorem commCenter_eq_assocCenterSubalgebra (R A : Type*) [CommRing R] [NonUnitalRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    commCenter R A = (assocCenterSubalgebra R A).toSubmodule :=
  Submodule.ext fun _ ↦
    (mem_assocCenter_iff_mem_commCenter (R := R)).symm.trans mem_assocCenterSubalgebra_iff.symm
end CommCenterSpecial

/-! ### 2. Centroid maps and bridge to Mathlib's `CentroidHom` -/

section CentroidMaps

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` is a *centroid map* if it commutes with both left
and right multiplication: `φ (x * y) = φ x * y` and `φ (x * y) = x * φ y` for all `x, y : A`. -/
def IsCentroidMap (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, φ (x * y) = φ x * y ∧ φ (x * y) = x * φ y

/-- Characterization of `NonAssocRing.IsCentroidMap`. -/
@[simp, grind =]
theorem isCentroidMap_iff {φ : A →ₗ[R] A} :
    IsCentroidMap φ ↔ ∀ x y : A, φ (x * y) = φ x * y ∧ φ (x * y) = x * φ y := Iff.rfl

/-- A centroid map commutes with right multiplication: `φ (x * y) = φ x * y`. -/
theorem IsCentroidMap.map_mul_right {φ : A →ₗ[R] A} (h : IsCentroidMap φ) (x y : A) :
    φ (x * y) = φ x * y := (h x y).1

/-- A centroid map commutes with left multiplication: `φ (x * y) = x * φ y`. -/
theorem IsCentroidMap.map_mul_left {φ : A →ₗ[R] A} (h : IsCentroidMap φ) (x y : A) :
    φ (x * y) = x * φ y := (h x y).2

/-- Package an `R`-linear centroid map as a Mathlib `CentroidHom A`. -/
def IsCentroidMap.toCentroidHom {φ : A →ₗ[R] A} (h : IsCentroidMap φ) : CentroidHom A where
  toFun := φ
  map_zero' := map_zero φ
  map_add' := map_add φ
  map_mul_left' x y := h.map_mul_left x y
  map_mul_right' x y := h.map_mul_right x y

/-- Pointwise evaluation of `IsCentroidMap.toCentroidHom`. -/
@[simp, grind =]
theorem IsCentroidMap.toCentroidHom_apply {φ : A →ₗ[R] A} (h : IsCentroidMap φ) (x : A) :
    h.toCentroidHom x = φ x := by rfl

/-- Promote a `CentroidHom A` that respects `R`-scalar multiplication to an `R`-linear map. -/
def ofCentroidHom (c : CentroidHom A) (hc : ∀ (r : R) (x : A), c (r • x) = r • c x) :
    A →ₗ[R] A where
  toFun := c
  map_add' := map_add c
  map_smul' := hc

/-- Pointwise evaluation of `NonAssocRing.ofCentroidHom`. -/
@[simp, grind =]
theorem ofCentroidHom_apply (c : CentroidHom A)
    (hc : ∀ (r : R) (x : A), c (r • x) = r • c x) (x : A) :
    ofCentroidHom c hc x = c x := by rfl

/-- Every `R`-linearized `CentroidHom A` satisfies `IsCentroidMap`. -/
theorem isCentroidMap_ofCentroidHom (c : CentroidHom A)
    (hc : ∀ (r : R) (x : A), c (r • x) = r • c x) :
    IsCentroidMap (ofCentroidHom c hc) :=
  fun x y ↦ ⟨CentroidHomClass.map_mul_right c x y, CentroidHomClass.map_mul_left c x y⟩

/-- An `R`-linear map is a centroid map if and only if its underlying function agrees with some
Mathlib `CentroidHom A`. -/
theorem isCentroidMap_iff_exists_centroidHom {φ : A →ₗ[R] A} :
    IsCentroidMap φ ↔ ∃ c : CentroidHom A, ∀ x : A, φ x = c x :=
  ⟨fun h ↦ ⟨h.toCentroidHom, fun _ ↦ rfl⟩, fun ⟨c, hc⟩ x y ↦
    ⟨by rw [hc, hc, CentroidHomClass.map_mul_right],
      by rw [hc, hc, CentroidHomClass.map_mul_left]⟩⟩

/-- The zero endomorphism is a centroid map. -/
theorem isCentroidMap_zero : IsCentroidMap (0 : A →ₗ[R] A) :=
  fun _ _ ↦ by simp

/-- The identity endomorphism is a centroid map. -/
theorem isCentroidMap_id : IsCentroidMap (LinearMap.id : A →ₗ[R] A) :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- The sum of two centroid maps is a centroid map. -/
theorem IsCentroidMap.add {φ ψ : A →ₗ[R] A} (hφ : IsCentroidMap φ) (hψ : IsCentroidMap ψ) :
    IsCentroidMap (φ + ψ) := fun x y ↦
  ⟨by simp only [LinearMap.add_apply, hφ.map_mul_right, hψ.map_mul_right, add_mul],
    by simp only [LinearMap.add_apply, hφ.map_mul_left, hψ.map_mul_left, mul_add]⟩

/-- The composition of two centroid maps is a centroid map. -/
theorem IsCentroidMap.comp {φ ψ : A →ₗ[R] A} (hφ : IsCentroidMap φ) (hψ : IsCentroidMap ψ) :
    IsCentroidMap (φ.comp ψ) := fun x y ↦
  ⟨by simp only [LinearMap.comp_apply, hψ.map_mul_right, hφ.map_mul_right],
    by simp only [LinearMap.comp_apply, hψ.map_mul_left, hφ.map_mul_left]⟩

end CentroidMaps

section CentroidRingAndModule

variable {R A : Type*}

/-- The negation of a centroid map is a centroid map. -/
theorem IsCentroidMap.neg [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ : A →ₗ[R] A} (hφ : IsCentroidMap φ) : IsCentroidMap (-φ) := fun x y ↦
  ⟨by simp only [LinearMap.neg_apply, hφ.map_mul_right, neg_mul],
    by simp only [LinearMap.neg_apply, hφ.map_mul_left, mul_neg]⟩

/-- The difference of two centroid maps is a centroid map. -/
theorem IsCentroidMap.sub [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {φ ψ : A →ₗ[R] A} (hφ : IsCentroidMap φ) (hψ : IsCentroidMap ψ) :
    IsCentroidMap (φ - ψ) := fun x y ↦
  ⟨by simp only [LinearMap.sub_apply, hφ.map_mul_right, hψ.map_mul_right, sub_mul],
    by simp only [LinearMap.sub_apply, hφ.map_mul_left, hψ.map_mul_left, mul_sub]⟩

/-- A scalar multiple of a centroid map is a centroid map. -/
theorem IsCentroidMap.smul [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (r : R) {φ : A →ₗ[R] A} (hφ : IsCentroidMap φ) :
    IsCentroidMap (r • φ) := fun x y ↦
  ⟨by simp only [LinearMap.smul_apply, hφ.map_mul_right, smul_mul_assoc],
    by simp only [LinearMap.smul_apply, hφ.map_mul_left, mul_smul_comm]⟩

/-- The *centroid submodule* $\Gamma_R(A) \subseteq \mathrm{End}_R(A)$ of all `R`-linear centroid
maps of `A`. -/
def centroidSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] : Submodule R (Module.End R A) where
  carrier := {φ | IsCentroidMap φ}
  zero_mem' := isCentroidMap_zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

/-- Carrier set definition of `NonAssocRing.centroidSubmodule`. -/
theorem centroidSubmodule_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    (centroidSubmodule R A : Set (Module.End R A)) = {φ | IsCentroidMap φ} := by rfl

/-- Membership characterization for `NonAssocRing.centroidSubmodule`. -/
@[simp, grind =]
theorem mem_centroidSubmodule_iff [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {φ : Module.End R A} :
    φ ∈ centroidSubmodule R A ↔ IsCentroidMap φ := Iff.rfl

end CentroidRingAndModule

section UnitalCentroid

variable {R A : Type*} [Semiring R]

/-- In a unital nonassociative semiring, a centroid map satisfies `φ x = φ 1 * x`. -/
theorem IsCentroidMap.apply_eq_map_one_mul [NonAssocSemiring A] [Module R A]
    {φ : A →ₗ[R] A} (h : IsCentroidMap φ) (x : A) : φ x = φ 1 * x := by
  simpa only [one_mul] using h.map_mul_right 1 x

/-- In a unital nonassociative semiring, a centroid map satisfies `φ x = x * φ 1`. -/
theorem IsCentroidMap.apply_eq_mul_map_one [NonAssocSemiring A] [Module R A]
    {φ : A →ₗ[R] A} (h : IsCentroidMap φ) (x : A) : φ x = x * φ 1 := by
  simpa only [mul_one] using h.map_mul_left x 1

/-- In a unital nonassociative algebra, every centroid map equals left multiplication by `φ 1`. -/
theorem IsCentroidMap.eq_mulLeft_map_one [NonAssocSemiring A] [Module R A] [SMulCommClass R A A]
    {φ : A →ₗ[R] A} (h : IsCentroidMap φ) : φ = LinearMap.mulLeft R (φ 1) :=
  LinearMap.ext fun x ↦ h.apply_eq_map_one_mul x

/-- In a unital nonassociative algebra, every centroid map equals right multiplication by `φ 1`. -/
theorem IsCentroidMap.eq_mulRight_map_one [NonAssocSemiring A] [Module R A] [IsScalarTower R A A]
    {φ : A →ₗ[R] A} (h : IsCentroidMap φ) : φ = LinearMap.mulRight R (φ 1) :=
  LinearMap.ext fun x ↦ h.apply_eq_mul_map_one x

/-- In a unital nonassociative ring, `φ 1` lies in `assocCenter A` for every centroid map `φ`. -/
theorem IsCentroidMap.map_one_mem_assocCenter [NonAssocRing A] [Module R A]
    {φ : A →ₗ[R] A} (h : IsCentroidMap φ) : φ 1 ∈ assocCenter A := by
  have hcomm : ∀ x : A, φ 1 * x = x * φ 1 := fun x ↦ by
    rw [← h.apply_eq_map_one_mul x, h.apply_eq_mul_map_one x]
  rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
    mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc]
  refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩, hcomm⟩
  · rw [← h.apply_eq_map_one_mul (x * y), ← h.apply_eq_map_one_mul x, h.map_mul_right x y]
  · rw [← hcomm x, ← h.apply_eq_map_one_mul x, ← h.map_mul_right x y, h.map_mul_left x y,
      h.apply_eq_map_one_mul y]
  · rw [← hcomm (x * y), ← hcomm y, ← h.apply_eq_map_one_mul (x * y),
      ← h.apply_eq_map_one_mul y, h.map_mul_left x y]

/-- Left multiplication `LinearMap.mulLeft R c` on a unital nonassociative ring is a centroid map
if and only if `c ∈ assocCenter A`. -/
theorem isCentroidMap_mulLeft_iff_mem_assocCenter [NonAssocRing A] [Module R A]
    [SMulCommClass R A A] {c : A} :
    IsCentroidMap (LinearMap.mulLeft R c) ↔ c ∈ assocCenter A := by
  constructor
  · intro h
    simpa only [LinearMap.mulLeft_apply, mul_one] using h.map_one_mem_assocCenter
  · intro hc x y
    rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
      mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc] at hc
    obtain ⟨⟨hl, _, hr⟩, hcomm⟩ := hc
    simp only [LinearMap.mulLeft_apply]
    exact ⟨(hl x y).symm, by rw [hcomm (x * y), hr x y, hcomm y]⟩

/-- Right multiplication `LinearMap.mulRight R c` on a unital nonassociative ring is a centroid map
if and only if `c ∈ assocCenter A`. -/
theorem isCentroidMap_mulRight_iff_mem_assocCenter [NonAssocRing A] [Module R A]
    [IsScalarTower R A A] {c : A} :
    IsCentroidMap (LinearMap.mulRight R c) ↔ c ∈ assocCenter A := by
  constructor
  · intro h
    simpa only [LinearMap.mulRight_apply, one_mul] using h.map_one_mem_assocCenter
  · intro hc x y
    rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
      mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc] at hc
    obtain ⟨⟨hl, _, hr⟩, hcomm⟩ := hc
    simp only [LinearMap.mulRight_apply]
    exact ⟨by rw [← hcomm (x * y), ← hl x y, hcomm x], hr x y⟩

end UnitalCentroid

/-! ### 3. δ-Derivations and bridge to `TauCeti.derivationLieAlgebra` -/

section DeltaDerivationDefs

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A linear map `φ : A →ₗ[R] A` is a *`δ`-derivation* (for `δ : R`) if
`φ (x * y) = δ • (φ x * y + x * φ y)` for all `x, y : A`. -/
def IsDeltaDerivation (δ : R) (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, φ (x * y) = δ • (φ x * y + x * φ y)

/-- Characterization of `NonAssocRing.IsDeltaDerivation`. -/
@[simp, grind =]
theorem isDeltaDerivation_iff {δ : R} {φ : A →ₗ[R] A} :
    IsDeltaDerivation δ φ ↔ ∀ x y : A, φ (x * y) = δ • (φ x * y + x * φ y) := Iff.rfl

/-- Applying a `δ`-derivation to a product `x * y`. -/
theorem IsDeltaDerivation.map_mul {δ : R} {φ : A →ₗ[R] A} (h : IsDeltaDerivation δ φ) (x y : A) :
    φ (x * y) = δ • (φ x * y + x * φ y) := h x y

/-- The zero endomorphism is a `δ`-derivation for every `δ : R`. -/
theorem isDeltaDerivation_zero (δ : R) : IsDeltaDerivation δ (0 : A →ₗ[R] A) :=
  fun _ _ ↦ by simp

/-- The sum of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.add {δ : R} {φ ψ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) :
    IsDeltaDerivation δ (φ + ψ) := fun x y ↦ by
  simp only [LinearMap.add_apply, hφ x y, hψ x y, add_mul, mul_add, ← smul_add]
  congr 1
  ac_rfl

/-- Every centroid map is a `δ`-derivation whenever `2 * δ = 1`. -/
theorem IsCentroidMap.isDeltaDerivation_of_two_mul_eq_one {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsCentroidMap φ) : IsDeltaDerivation δ φ := fun x y ↦ by
  have hδ2 : δ * (2 : R) = 1 := by rw [mul_two, ← two_mul, hδ]
  rw [← hφ.map_mul_right x y, ← hφ.map_mul_left x y, ← two_smul R (φ (x * y)), smul_smul, hδ2,
    one_smul]

/-- A `δ`-derivation is *trivial* if `φ = 0`, `δ = 0`, `δ = 1`, or `φ` is a centroid map. -/
def IsTrivialDeltaDerivation (δ : R) (φ : A →ₗ[R] A) : Prop :=
  IsDeltaDerivation δ φ ∧ (φ = 0 ∨ δ = 0 ∨ δ = 1 ∨ IsCentroidMap φ)

/-- Characterization of `NonAssocRing.IsTrivialDeltaDerivation`. -/
@[simp, grind =]
theorem isTrivialDeltaDerivation_iff {δ : R} {φ : A →ₗ[R] A} :
    IsTrivialDeltaDerivation δ φ ↔
      IsDeltaDerivation δ φ ∧ (φ = 0 ∨ δ = 0 ∨ δ = 1 ∨ IsCentroidMap φ) := Iff.rfl

/-- A `δ`-derivation is *nontrivial* if `φ ≠ 0`, `δ ≠ 0`, `δ ≠ 1`, and `φ` is not a centroid map. -/
def IsNontrivialDeltaDerivation (δ : R) (φ : A →ₗ[R] A) : Prop :=
  IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧ ¬ IsCentroidMap φ

/-- Characterization of `NonAssocRing.IsNontrivialDeltaDerivation`. -/
@[simp, grind =]
theorem isNontrivialDeltaDerivation_iff {δ : R} {φ : A →ₗ[R] A} :
    IsNontrivialDeltaDerivation δ φ ↔
      IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧ ¬ IsCentroidMap φ := Iff.rfl

/-- For a `δ`-derivation `φ`, being nontrivial is equivalent to not being trivial. -/
theorem isNontrivialDeltaDerivation_iff_not_isTrivialDeltaDerivation {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) :
    IsNontrivialDeltaDerivation δ φ ↔ ¬ IsTrivialDeltaDerivation δ φ := by
  simp only [isNontrivialDeltaDerivation_iff, isTrivialDeltaDerivation_iff, hφ, true_and]
  tauto

end DeltaDerivationDefs

section HasNoNontrivial

variable (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A nonassociative `R`-algebra `A` has *no nontrivial `δ`-derivations* if no `δ : R` and
`φ : A →ₗ[R] A` satisfy `IsNontrivialDeltaDerivation δ φ`. -/
def HasNoNontrivialDeltaDerivations : Prop :=
  ∀ (δ : R) (φ : A →ₗ[R] A), ¬ IsNontrivialDeltaDerivation δ φ

variable {R A}

/-- Characterization of `NonAssocRing.HasNoNontrivialDeltaDerivations`. -/
@[simp, grind =]
theorem hasNoNontrivialDeltaDerivations_iff :
    HasNoNontrivialDeltaDerivations R A ↔
      ∀ (δ : R) (φ : A →ₗ[R] A), ¬ IsNontrivialDeltaDerivation δ φ := Iff.rfl

/-- Equivalently, `A` has no nontrivial `δ`-derivations if and only if every `δ`-derivation of `A`
is trivial. -/
theorem hasNoNontrivialDeltaDerivations_iff_forall_trivial :
    HasNoNontrivialDeltaDerivations R A ↔
      ∀ (δ : R) (φ : A →ₗ[R] A), IsDeltaDerivation δ φ → IsTrivialDeltaDerivation δ φ := by
  constructor
  · intro h δ φ hφ
    by_contra hnt
    exact h δ φ ((isNontrivialDeltaDerivation_iff_not_isTrivialDeltaDerivation hφ).mpr hnt)
  · intro h δ φ hnt
    exact (isNontrivialDeltaDerivation_iff_not_isTrivialDeltaDerivation hnt.1).mp hnt (h δ φ hnt.1)

end HasNoNontrivial

section DeltaDerivationSubmodule

variable {R A : Type*}

/-- The negation of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.neg [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {δ : R} {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) : IsDeltaDerivation δ (-φ) :=
  fun x y ↦ by
    simp only [LinearMap.neg_apply, hφ x y, neg_mul, mul_neg, ← neg_add, smul_neg]

/-- The difference of two `δ`-derivations is a `δ`-derivation. -/
theorem IsDeltaDerivation.sub [Semiring R] [NonUnitalNonAssocRing A] [Module R A]
    {δ : R} {φ ψ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) (hψ : IsDeltaDerivation δ ψ) :
    IsDeltaDerivation δ (φ - ψ) := fun x y ↦ by
  simp only [LinearMap.sub_apply, hφ x y, hψ x y, sub_mul, mul_sub, ← smul_sub]
  congr 1
  abel

/-- A scalar multiple of a `δ`-derivation is a `δ`-derivation. -/
theorem IsDeltaDerivation.smul [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {δ : R} (r : R) {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) : IsDeltaDerivation δ (r • φ) := fun x y ↦ by
  simp only [LinearMap.smul_apply, hφ x y, smul_mul_assoc, mul_smul_comm, ← smul_add,
    smul_comm r δ]

/-- The `R`-submodule of all `δ`-derivations of `A` inside `Module.End R A`. -/
def deltaDerivationSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (δ : R) :
    Submodule R (Module.End R A) where
  carrier := {φ | IsDeltaDerivation δ φ}
  zero_mem' := isDeltaDerivation_zero δ
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.smul r

/-- Carrier set definition of `NonAssocRing.deltaDerivationSubmodule`. -/
theorem deltaDerivationSubmodule_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (δ : R) :
    (deltaDerivationSubmodule R A δ : Set (Module.End R A)) = {φ | IsDeltaDerivation δ φ} := by
  rfl

/-- Membership characterization for `NonAssocRing.deltaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_deltaDerivationSubmodule_iff [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {δ : R} {φ : Module.End R A} :
    φ ∈ deltaDerivationSubmodule R A δ ↔ IsDeltaDerivation δ φ := Iff.rfl

/-- Whenever `2 * δ = 1`, the centroid submodule is contained in the `δ`-derivation submodule. -/
theorem centroidSubmodule_le_deltaDerivationSubmodule_of_two_mul_eq_one (R A : Type*)
    [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {δ : R} (hδ : (2 : R) * δ = 1) :
    centroidSubmodule R A ≤ deltaDerivationSubmodule R A δ :=
  fun _ hφ ↦ (mem_centroidSubmodule_iff.mp hφ).isDeltaDerivation_of_two_mul_eq_one hδ

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear endomorphism is a `1`-derivation if and only if it belongs to
`TauCeti.derivationLieAlgebra R A`. -/
theorem isDeltaDerivation_one_iff_mem_derivationLieAlgebra [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {φ : Module.End R A} :
    IsDeltaDerivation (1 : R) φ ↔ φ ∈ TauCeti.derivationLieAlgebra R A := by
  simp only [isDeltaDerivation_iff, one_smul, TauCeti.mem_derivationLieAlgebra]

/-- The `1`-derivation submodule coincides with the underlying submodule of
`TauCeti.derivationLieAlgebra R A`. -/
theorem deltaDerivationSubmodule_one_eq_derivationLieAlgebra (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    deltaDerivationSubmodule R A (1 : R) = (TauCeti.derivationLieAlgebra R A).toSubmodule :=
  Submodule.ext fun _ ↦ isDeltaDerivation_one_iff_mem_derivationLieAlgebra

end DeltaDerivationSubmodule

/-! ### 4. Kaygorodov's unital reduction theorem -/

section UnitalReductionRing

variable {R A : Type*} [Ring R] [NonAssocRing A] [Module R A]

/-- In a unital nonassociative algebra, every `0`-derivation is zero. -/
theorem IsDeltaDerivation.eq_zero_of_delta_eq_zero {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation (0 : R) φ) : φ = 0 :=
  LinearMap.ext fun x ↦ by simpa only [mul_one, zero_smul, LinearMap.zero_apply] using hφ x 1

/-- In a unital nonassociative algebra, any `δ`-derivation satisfies `(1 - 2 * δ) • φ 1 = 0`. -/
theorem IsDeltaDerivation.one_sub_two_mul_smul_map_one_eq_zero {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) : (1 - 2 * δ) • φ 1 = 0 := by
  have h1 := hφ 1 1
  simp only [one_mul, mul_one] at h1
  rw [sub_smul, one_smul, mul_smul, two_smul, ← smul_add, ← h1, sub_self]

/-- In a unital nonassociative algebra, any `δ`-derivation satisfies
`(1 - δ) • φ x = δ • (φ 1 * x)`. -/
theorem IsDeltaDerivation.one_sub_smul_apply_eq_map_one_mul {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) (x : A) : (1 - δ) • φ x = δ • (φ 1 * x) := by
  have h1 := hφ 1 x
  simp only [one_mul, smul_add] at h1
  rw [sub_smul, one_smul, sub_eq_iff_eq_add]
  exact h1

/-- In a unital nonassociative algebra, any `δ`-derivation satisfies
`(1 - δ) • φ x = δ • (x * φ 1)`. -/
theorem IsDeltaDerivation.one_sub_smul_apply_eq_mul_map_one {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) (x : A) : (1 - δ) • φ x = δ • (x * φ 1) := by
  have h1 := hφ x 1
  simp only [mul_one, smul_add] at h1
  rw [sub_smul, one_smul, sub_eq_iff_eq_add, add_comm]
  exact h1

/-- In a unital nonassociative algebra, any `δ`-derivation satisfies
`δ • (φ 1 * x) = δ • (x * φ 1)`. -/
theorem IsDeltaDerivation.smul_map_one_mul_eq_mul_map_one {δ : R} {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) (x : A) : δ • (φ 1 * x) = δ • (x * φ 1) :=
  (hφ.one_sub_smul_apply_eq_map_one_mul x).symm.trans (hφ.one_sub_smul_apply_eq_mul_map_one x)

/-- If `2 * δ = 1` in `R`, then every `δ`-derivation of a unital algebra satisfies
`φ x = φ 1 * x`. -/
theorem IsDeltaDerivation.apply_eq_map_one_mul_of_two_mul_eq_one {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) (x : A) : φ x = φ 1 * x := by
  have h1 : (1 - δ : R) = δ := by
    have h2 : δ + δ = 1 := by rwa [two_mul] at hδ
    exact sub_eq_of_eq_add h2.symm
  have h := congrArg ((2 : R) • ·) (hφ.one_sub_smul_apply_eq_map_one_mul x)
  simpa only [h1, smul_smul, hδ, one_smul] using h

/-- If `2 * δ = 1` in `R`, then every `δ`-derivation of a unital algebra satisfies
`φ x = x * φ 1`. -/
theorem IsDeltaDerivation.apply_eq_mul_map_one_of_two_mul_eq_one {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) (x : A) : φ x = x * φ 1 := by
  have h1 : (1 - δ : R) = δ := by
    have h2 : δ + δ = 1 := by rwa [two_mul] at hδ
    exact sub_eq_of_eq_add h2.symm
  have h := congrArg ((2 : R) • ·) (hφ.one_sub_smul_apply_eq_mul_map_one x)
  simpa only [h1, smul_smul, hδ, one_smul] using h

/-- If `2 * δ = 1` in `R`, then `φ 1` commutes with every element of `A`. -/
theorem IsDeltaDerivation.map_one_comm_of_two_mul_eq_one {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) (x : A) : φ 1 * x = x * φ 1 := by
  rw [← hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x,
    hφ.apply_eq_mul_map_one_of_two_mul_eq_one hδ x]

/-- If `2 * δ = 1` in `R`, then `φ 1 ∈ commCenter R A`. -/
theorem IsDeltaDerivation.map_one_mem_commCenter_of_two_mul_eq_one [SMulCommClass R A A]
    [IsScalarTower R A A] {δ : R} (hδ : (2 : R) * δ = 1) {φ : A →ₗ[R] A}
    (hφ : IsDeltaDerivation δ φ) : φ 1 ∈ commCenter R A :=
  mem_commCenter_iff.mpr fun x ↦ hφ.map_one_comm_of_two_mul_eq_one hδ x

/-- If `2 * δ = 1` in `R`, then `φ = LinearMap.mulLeft R (φ 1)`. -/
theorem IsDeltaDerivation.eq_mulLeft_map_one_of_two_mul_eq_one [SMulCommClass R A A]
    {δ : R} (hδ : (2 : R) * δ = 1) {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) :
    φ = LinearMap.mulLeft R (φ 1) :=
  LinearMap.ext fun x ↦ hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x

/-- If `2 * δ = 1` in `R`, then `φ = LinearMap.mulRight R (φ 1)`. -/
theorem IsDeltaDerivation.eq_mulRight_map_one_of_two_mul_eq_one [IsScalarTower R A A]
    {δ : R} (hδ : (2 : R) * δ = 1) {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) :
    φ = LinearMap.mulRight R (φ 1) :=
  LinearMap.ext fun x ↦ hφ.apply_eq_mul_map_one_of_two_mul_eq_one hδ x

/-- If `2 * δ = 1` in `R`, then `φ 1` obeys the linearized `1/2`-derivation identity
`2 • (φ 1 * (x * y)) = φ 1 * x * y + x * (φ 1 * y)`. -/
theorem IsDeltaDerivation.two_smul_map_one_mul_mul {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) (x y : A) :
    (2 : R) • (φ 1 * (x * y)) = φ 1 * x * y + x * (φ 1 * y) := by
  have h := congrArg ((2 : R) • ·) (hφ x y)
  simp only [smul_smul, hδ, one_smul] at h
  rw [hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ (x * y),
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x,
    hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ y] at h
  exact h

/-- If `2 * δ = 1` in `R`, a `δ`-derivation `φ` of a unital algebra is a centroid map if and only
if `φ 1 ∈ assocCenter A`. -/
theorem IsDeltaDerivation.isCentroidMap_iff_map_one_mem_assocCenter {δ : R} (hδ : (2 : R) * δ = 1)
    {φ : A →ₗ[R] A} (hφ : IsDeltaDerivation δ φ) :
    IsCentroidMap φ ↔ φ 1 ∈ assocCenter A := by
  constructor
  · exact IsCentroidMap.map_one_mem_assocCenter
  · intro hc x y
    rw [mem_assocCenter_iff, mem_nucleus_iff, mem_leftNucleus_iff_mul_assoc,
      mem_middleNucleus_iff_mul_assoc, mem_rightNucleus_iff_mul_assoc] at hc
    obtain ⟨⟨hl, _, hr⟩, hcomm⟩ := hc
    rw [hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ (x * y),
      hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ x,
      hφ.apply_eq_map_one_mul_of_two_mul_eq_one hδ y]
    exact ⟨(hl x y).symm, by rw [hcomm (x * y), hr x y, hcomm y]⟩

end UnitalReductionRing

section UnitalReductionField

variable {K A : Type*} [Field K] [NonAssocRing A] [Module K A]

/-- For a nontrivial `δ`-derivation `φ` of a unital algebra over a field `K`, `φ 1 ≠ 0`. -/
theorem IsNontrivialDeltaDerivation.map_one_ne_zero {δ : K} {φ : A →ₗ[K] A}
    (h : IsNontrivialDeltaDerivation δ φ) : φ 1 ≠ 0 := by
  intro h1
  have hne : (1 - δ : K) ≠ 0 := sub_ne_zero.mpr h.2.2.2.1.symm
  apply h.2.1
  ext x
  have hx := h.1.one_sub_smul_apply_eq_map_one_mul x
  rw [h1, zero_mul, smul_zero, smul_eq_zero] at hx
  exact hx.resolve_left hne

/-- For a nontrivial `δ`-derivation of a unital algebra over a field `K`, `2 * δ = 1`. -/
theorem IsNontrivialDeltaDerivation.two_mul_eq_one {δ : K} {φ : A →ₗ[K] A}
    (h : IsNontrivialDeltaDerivation δ φ) : (2 : K) * δ = 1 := by
  have h0 := h.1.one_sub_two_mul_smul_map_one_eq_zero
  rw [smul_eq_zero] at h0
  exact (sub_eq_zero.mp (h0.resolve_right h.map_one_ne_zero)).symm

/-- A unital algebra over a field of characteristic `2` cannot admit a nontrivial `δ`-derivation. -/
theorem IsNontrivialDeltaDerivation.two_ne_zero {δ : K} {φ : A →ₗ[K] A}
    (h : IsNontrivialDeltaDerivation δ φ) : (2 : K) ≠ 0 := by
  intro h2
  have h1 := h.two_mul_eq_one
  rw [h2, zero_mul] at h1
  exact zero_ne_one h1

/-- For a nontrivial `δ`-derivation of a unital algebra over a field `K`, `δ = 2⁻¹`. -/
theorem IsNontrivialDeltaDerivation.delta_eq_inv_two {δ : K} {φ : A →ₗ[K] A}
    (h : IsNontrivialDeltaDerivation δ φ) : δ = (2 : K)⁻¹ := by
  have h1 := congrArg ((2 : K)⁻¹ * ·) h.two_mul_eq_one
  simpa only [← mul_assoc, inv_mul_cancel₀ h.two_ne_zero, one_mul, mul_one] using h1

/-- For a nontrivial `δ`-derivation `φ` of a unital algebra over a field `K`,
`φ x = φ 1 * x` and `φ x = x * φ 1` for all `x : A`. -/
theorem IsNontrivialDeltaDerivation.apply_eq_map_one_mul_and_mul_map_one {δ : K} {φ : A →ₗ[K] A}
    (h : IsNontrivialDeltaDerivation δ φ) (x : A) :
    φ x = φ 1 * x ∧ φ x = x * φ 1 :=
  ⟨h.1.apply_eq_map_one_mul_of_two_mul_eq_one h.two_mul_eq_one x,
    h.1.apply_eq_mul_map_one_of_two_mul_eq_one h.two_mul_eq_one x⟩

/-- For a nontrivial `δ`-derivation `φ` of a unital algebra over a field `K`,
`φ 1 ∈ commCenter K A`. -/
theorem IsNontrivialDeltaDerivation.map_one_mem_commCenter [SMulCommClass K A A]
    [IsScalarTower K A A] {δ : K} {φ : A →ₗ[K] A} (h : IsNontrivialDeltaDerivation δ φ) :
    φ 1 ∈ commCenter K A :=
  h.1.map_one_mem_commCenter_of_two_mul_eq_one h.two_mul_eq_one

/-- Over a field of characteristic `2`, every unital nonassociative algebra has no nontrivial
`δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_of_two_eq_zero (h2 : (2 : K) = 0) :
    HasNoNontrivialDeltaDerivations K A :=
  fun _ _ h ↦ h.two_ne_zero h2

/-- Over a field `K` with `(2 : K) ≠ 0`, a unital nonassociative `K`-algebra has no nontrivial
`δ`-derivations if and only if every `(2⁻¹ : K)`-derivation is a centroid map. -/
theorem hasNoNontrivialDeltaDerivations_iff_forall_inv_two (h2 : (2 : K) ≠ 0) :
    HasNoNontrivialDeltaDerivations K A ↔
      ∀ φ : A →ₗ[K] A, IsDeltaDerivation (2⁻¹ : K) φ → IsCentroidMap φ := by
  constructor
  · intro h φ hφ
    by_cases h0 : φ = 0
    · rw [h0]; exact isCentroidMap_zero
    · have hinv0 : (2⁻¹ : K) ≠ 0 := inv_ne_zero h2
      have hinv1 : (2⁻¹ : K) ≠ 1 := by
        intro heq
        have h21 : (2 : K) = 1 := by
          calc
            (2 : K) = 2 * 1 := (mul_one _).symm
            _ = 2 * 2⁻¹ := by rw [heq]
            _ = 1 := mul_inv_cancel₀ h2
        exact one_ne_zero (by linear_combination h21 - (one_add_one_eq_two (R := K)).symm)
      by_contra hnc
      exact h (2⁻¹ : K) φ ⟨hφ, h0, hinv0, hinv1, hnc⟩
  · intro hall δ φ hnt
    have hδ : δ = (2 : K)⁻¹ := hnt.delta_eq_inv_two
    have hφ' : IsDeltaDerivation (2⁻¹ : K) φ := hδ ▸ hnt.1
    exact hnt.2.2.2.2 (hall φ hφ')

end UnitalReductionField

/-! ### 5. Transport across equivalences and direct products -/

section Transport

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]

private lemma linearEquiv_symm_mul (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y)
    (u v : B) : e.symm (u * v) = e.symm u * e.symm v :=
  e.injective (by simp only [LinearEquiv.apply_symm_apply, he])

private lemma conjRingEquiv_apply_apply (e : A ≃ₗ[R] B) (φ : Module.End R A) (x : B) :
    (e.conjRingEquiv φ) x = e (φ (e.symm x)) := by rfl

/-- Conjugation by a multiplicative linear equivalence preserves and reflects centroid maps. -/
theorem isCentroidMap_conj_iff {e : A ≃ₗ[R] B} (he : ∀ x y : A, e (x * y) = e x * e y)
    {φ : Module.End R A} : IsCentroidMap (e.conjRingEquiv φ) ↔ IsCentroidMap φ := by
  simp only [isCentroidMap_iff, conjRingEquiv_apply_apply]
  constructor
  · intro h x y
    obtain ⟨h1, h2⟩ := h (e x) (e y)
    simp only [← he, LinearEquiv.symm_apply_apply] at h1 h2
    exact ⟨e.injective h1, e.injective h2⟩
  · intro h u v
    obtain ⟨h1, h2⟩ := h (e.symm u) (e.symm v)
    simp only [linearEquiv_symm_mul e he]
    exact ⟨by rw [h1, he, LinearEquiv.apply_symm_apply],
      by rw [h2, he, LinearEquiv.apply_symm_apply]⟩

/-- Conjugation by a multiplicative linear equivalence preserves and reflects `δ`-derivations. -/
theorem isDeltaDerivation_conj_iff {e : A ≃ₗ[R] B} (he : ∀ x y : A, e (x * y) = e x * e y)
    {δ : R} {φ : Module.End R A} :
    IsDeltaDerivation δ (e.conjRingEquiv φ) ↔ IsDeltaDerivation δ φ := by
  simp only [isDeltaDerivation_iff, conjRingEquiv_apply_apply]
  constructor
  · intro h x y
    have hxy := h (e x) (e y)
    simp only [← he, LinearEquiv.symm_apply_apply, ← map_add, ← map_smul] at hxy
    exact e.injective hxy
  · intro h u v
    simp only [linearEquiv_symm_mul e he, h, map_smul, map_add, he,
      LinearEquiv.apply_symm_apply]

/-- Conjugation by a multiplicative linear equivalence preserves and reflects trivial
`δ`-derivations. -/
theorem isTrivialDeltaDerivation_conj_iff {e : A ≃ₗ[R] B} (he : ∀ x y : A, e (x * y) = e x * e y)
    {δ : R} {φ : Module.End R A} :
    IsTrivialDeltaDerivation δ (e.conjRingEquiv φ) ↔ IsTrivialDeltaDerivation δ φ := by
  simp only [isTrivialDeltaDerivation_iff, isDeltaDerivation_conj_iff he,
    isCentroidMap_conj_iff he, map_eq_zero_iff e.conjRingEquiv e.conjRingEquiv.injective]

/-- Conjugation by a multiplicative linear equivalence preserves and reflects nontrivial
`δ`-derivations. -/
theorem isNontrivialDeltaDerivation_conj_iff {e : A ≃ₗ[R] B}
    (he : ∀ x y : A, e (x * y) = e x * e y) {δ : R} {φ : Module.End R A} :
    IsNontrivialDeltaDerivation δ (e.conjRingEquiv φ) ↔ IsNontrivialDeltaDerivation δ φ := by
  simp only [isNontrivialDeltaDerivation_iff, isDeltaDerivation_conj_iff he,
    isCentroidMap_conj_iff he, ne_eq, map_eq_zero_iff e.conjRingEquiv e.conjRingEquiv.injective]

/-- Absence of nontrivial `δ`-derivations transfers across multiplicative linear equivalences. -/
theorem HasNoNontrivialDeltaDerivations.iff_of_linearEquiv (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) :
    HasNoNontrivialDeltaDerivations R A ↔ HasNoNontrivialDeltaDerivations R B := by
  constructor
  · intro h δ ψ hnt
    obtain ⟨φ, rfl⟩ := e.conjRingEquiv.surjective ψ
    exact h δ φ ((isNontrivialDeltaDerivation_conj_iff he).mp hnt)
  · intro h δ φ hnt
    exact h δ (e.conjRingEquiv φ) ((isNontrivialDeltaDerivation_conj_iff he).mpr hnt)

end Transport

section DirectProducts

/-- Idempotent invariance in an arbitrary indexed product of unital nonassociative rings: for any
`δ`-derivation `φ`, `δ • φ (Pi.single i x) j = 0` whenever `j ≠ i`. -/
theorem IsDeltaDerivation.smul_map_single_apply_eq_zero_of_ne {R ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [Ring R] [∀ i, NonAssocRing (A i)] [∀ i, Module R (A i)]
    {δ : R} {φ : (∀ i, A i) →ₗ[R] (∀ i, A i)} (hφ : IsDeltaDerivation δ φ)
    {i j : ι} (hji : j ≠ i) (x : A i) :
    δ • φ (Pi.single i x) j = 0 := by
  let xi : ∀ k, A k := Pi.single i x
  let ei : ∀ k, A k := 1 - Pi.single i (1 : A i)
  have hmul : xi * ei = 0 := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [xi, ei]
    · simp [xi, ei, hk]
  have h0 : φ (xi * ei) = 0 := by rw [hmul, map_zero]
  rw [hφ xi ei] at h0
  have hj := congrFun h0 j
  simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply, xi, ei, Pi.sub_apply,
    Pi.one_apply, Pi.single_eq_of_ne hji, sub_zero, mul_one, zero_mul, add_zero] at hj
  exact hj

/-- Over a field `K`, every `δ`-derivation with `δ ≠ 0` preserves each factor of an arbitrary
indexed product of unital nonassociative `K`-algebras: `φ (Pi.single i x) j = 0` for `j ≠ i`. -/
theorem IsDeltaDerivation.map_single_apply_eq_zero_of_ne {K ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [Field K] [∀ i, NonAssocRing (A i)] [∀ i, Module K (A i)]
    {δ : K} (hδ : δ ≠ 0) {φ : (∀ i, A i) →ₗ[K] (∀ i, A i)} (hφ : IsDeltaDerivation δ φ)
    {i j : ι} (hji : j ≠ i) (x : A i) :
    φ (Pi.single i x) j = 0 :=
  (smul_eq_zero.mp (hφ.smul_map_single_apply_eq_zero_of_ne hji x)).resolve_left hδ

/-- Arbitrary indexed direct products of unital nonassociative `K`-algebras without nontrivial
`δ`-derivations again have no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_pi {K ι : Type*} {A : ι → Type*} [Field K]
    [∀ i, NonAssocRing (A i)] [∀ i, Module K (A i)]
    (hA : ∀ i : ι, HasNoNontrivialDeltaDerivations K (A i)) :
    HasNoNontrivialDeltaDerivations K (∀ i, A i) := by
  classical
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    intro φ hφ
    have h2inv : (2 : K) * (2⁻¹ : K) = 1 := mul_inv_cancel₀ h2
    have hmul : ∀ x : ∀ i, A i, φ x = φ 1 * x :=
      hφ.apply_eq_map_one_mul_of_two_mul_eq_one h2inv
    have hmul_i : ∀ (x : ∀ i, A i) (i : ι), φ x i = φ 1 i * x i := fun x i ↦
      congrFun (hmul x) i
    have hcoord : ∀ i : ι, IsCentroidMap
        ((LinearMap.proj i).comp (φ.comp (LinearMap.single K A i))) := by
      intro i
      refine (hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2).mp (hA i) _ fun a b ↦ ?_
      have hsingle : Pi.single (M := A) i (a * b) = Pi.single i a * Pi.single i b := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      change φ (Pi.single i (a * b)) i =
        (2⁻¹ : K) • (φ (Pi.single i a) i * b + a * φ (Pi.single i b) i)
      rw [hsingle, hφ (Pi.single i a) (Pi.single i b)]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.single_eq_same]
    have heval : ∀ (i : ι) (a : A i), φ (Pi.single i a) i = φ 1 i * a := fun i a ↦ by
      simpa only [Pi.single_eq_same] using hmul_i (Pi.single i a) i
    intro x y
    constructor <;> funext i
    · have hi := (hcoord i).map_mul_right (x i) (y i)
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, heval] at hi
      rw [hmul_i (x * y) i, Pi.mul_apply, hi, Pi.mul_apply, ← hmul_i x i]
    · have hi := (hcoord i).map_mul_left (x i) (y i)
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, heval] at hi
      rw [hmul_i (x * y) i, Pi.mul_apply, hi, Pi.mul_apply, ← hmul_i y i]

/-- On a binary product `A × B` of unital nonassociative `K`-algebras, a `δ`-derivation with
`δ ≠ 0` satisfies `(φ (a, 0)).2 = 0`. -/
theorem IsDeltaDerivation.map_inl_snd_eq_zero {K A B : Type*} [Field K]
    [NonAssocRing A] [NonAssocRing B] [Module K A] [Module K B]
    {δ : K} (hδ : δ ≠ 0) {φ : (A × B) →ₗ[K] (A × B)} (hφ : IsDeltaDerivation δ φ) (a : A) :
    (φ (a, 0)).2 = 0 := by
  have hmul : ((a, 0) : A × B) * (0, 1) = 0 := Prod.ext (mul_zero a) (zero_mul 1)
  have h0 : φ ((a, 0) * (0, 1)) = 0 := by rw [hmul, map_zero]
  rw [hφ (a, 0) (0, 1)] at h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_mul, mul_one, zero_mul, add_zero,
    Prod.snd_zero, smul_eq_zero] at h2
  exact h2.resolve_left hδ

/-- On a binary product `A × B` of unital nonassociative `K`-algebras, a `δ`-derivation with
`δ ≠ 0` satisfies `(φ (0, b)).1 = 0`. -/
theorem IsDeltaDerivation.map_inr_fst_eq_zero {K A B : Type*} [Field K]
    [NonAssocRing A] [NonAssocRing B] [Module K A] [Module K B]
    {δ : K} (hδ : δ ≠ 0) {φ : (A × B) →ₗ[K] (A × B)} (hφ : IsDeltaDerivation δ φ) (b : B) :
    (φ (0, b)).1 = 0 := by
  have hmul : ((0, b) : A × B) * (1, 0) = 0 := Prod.ext (zero_mul 1) (mul_zero b)
  have h0 : φ ((0, b) * (1, 0)) = 0 := by rw [hmul, map_zero]
  rw [hφ (0, b) (1, 0)] at h0
  have h1 := congrArg Prod.fst h0
  simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_mul, mul_one, zero_mul, add_zero,
    Prod.fst_zero, smul_eq_zero] at h1
  exact h1.resolve_left hδ

/-- Binary direct products of unital nonassociative `K`-algebras without nontrivial
`δ`-derivations again have no nontrivial `δ`-derivations. -/
theorem hasNoNontrivialDeltaDerivations_prod {K A B : Type*} [Field K]
    [NonAssocRing A] [NonAssocRing B] [Module K A] [Module K B]
    (hA : HasNoNontrivialDeltaDerivations K A) (hB : HasNoNontrivialDeltaDerivations K B) :
    HasNoNontrivialDeltaDerivations K (A × B) := by
  by_cases h2 : (2 : K) = 0
  · exact hasNoNontrivialDeltaDerivations_of_two_eq_zero h2
  · rw [hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2]
    intro φ hφ
    have h2inv : (2 : K) * (2⁻¹ : K) = 1 := mul_inv_cancel₀ h2
    have hmul : ∀ x : A × B, φ x = φ 1 * x := hφ.apply_eq_map_one_mul_of_two_mul_eq_one h2inv
    have hmul1 : ∀ x : A × B, (φ x).1 = (φ 1).1 * x.1 := fun x ↦ congrArg Prod.fst (hmul x)
    have hmul2 : ∀ x : A × B, (φ x).2 = (φ 1).2 * x.2 := fun x ↦ congrArg Prod.snd (hmul x)
    have hφA : IsCentroidMap ((LinearMap.fst K A B).comp (φ.comp (LinearMap.inl K A B))) := by
      refine (hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2).mp hA _ fun a₁ a₂ ↦ ?_
      change (φ (a₁ * a₂, 0)).1 = (2⁻¹ : K) • ((φ (a₁, 0)).1 * a₂ + a₁ * (φ (a₂, 0)).1)
      have hprod : ((a₁ * a₂, 0) : A × B) = (a₁, 0) * (a₂, 0) :=
        Prod.ext rfl (mul_zero 0).symm
      rw [hprod, hφ (a₁, 0) (a₂, 0)]
      rfl
    have hφB : IsCentroidMap ((LinearMap.snd K A B).comp (φ.comp (LinearMap.inr K A B))) := by
      refine (hasNoNontrivialDeltaDerivations_iff_forall_inv_two h2).mp hB _ fun b₁ b₂ ↦ ?_
      change (φ (0, b₁ * b₂)).2 = (2⁻¹ : K) • ((φ (0, b₁)).2 * b₂ + b₁ * (φ (0, b₂)).2)
      have hprod : ((0, b₁ * b₂) : A × B) = (0, b₁) * (0, b₂) :=
        Prod.ext (mul_zero 0).symm rfl
      rw [hprod, hφ (0, b₁) (0, b₂)]
      rfl
    have hevalA : ∀ a : A, (φ (a, 0)).1 = (φ 1).1 * a := fun a ↦ hmul1 (a, 0)
    have hevalB : ∀ b : B, (φ (0, b)).2 = (φ 1).2 * b := fun b ↦ hmul2 (0, b)
    intro x y
    constructor <;> refine Prod.ext ?_ ?_
    · have h1 := hφA.map_mul_right x.1 y.1
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply, hevalA] at h1
      rw [hmul1 (x * y), Prod.fst_mul, h1, Prod.fst_mul, ← hmul1 x]
    · have h2' := hφB.map_mul_right x.2 y.2
      simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply, hevalB] at h2'
      rw [hmul2 (x * y), Prod.snd_mul, h2', Prod.snd_mul, ← hmul2 x]
    · have h1 := hφA.map_mul_left x.1 y.1
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply, hevalA] at h1
      rw [hmul1 (x * y), Prod.fst_mul, h1, Prod.fst_mul, ← hmul1 y]
    · have h2' := hφB.map_mul_left x.2 y.2
      simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply, hevalB] at h2'
      rw [hmul2 (x * y), Prod.snd_mul, h2', Prod.snd_mul, ← hmul2 y]

end DirectProducts

end NonAssocRing

end

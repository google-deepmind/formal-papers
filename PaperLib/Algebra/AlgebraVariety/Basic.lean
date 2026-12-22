module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite-Dimensional Algebra Varieties, Structure Constants, and Polynomial Identities

Foundational Layer 3 theory of varieties of finite-dimensional (non-unital, non-associative)
algebras parameterized by structure constant tensors:

1. Structure constant tensors `AlgStruct R n` (`R^{n^3}`), bilinear maps, tensor homomorphisms,
   canonical linear equivalences, `AlgStruct.Alg` (`LinearMap.BilinAlg`), and `mkSkewSymmetric`.
2. Left `GL_n(R)` conjugation action `conjAction`, orbits, `Isomorphic`, and `NonUnitalAlgEquiv`.
3. Non-instance Zariski topology `zariskiTopology K n` via `MvPolynomial.zariskiClosure K`,
   Noetherianity (`noetherianSpace_zariskiTopology`), and `GL_n(K)` homeomorphisms.
4. Polynomial identities (`FreeNonUnitalNonAssocAlgebra`), `GL_n`-invariance and Zariski-closedness
   of `varietyOfIdentities n T`, standard identities (`anticommIdentity`, `lieIdentity`,
   `malcevIdentity`, `tortkaraIdentity`, `metabelianIdentity`, `nilpotentIdentities`), and
   concrete non-vacuity/separation witnesses (`heisenbergStruct`, `zariskiClosed_witness_one`).

## Main declarations

- `AlgebraVariety.AlgStruct`, `AlgebraVariety.AlgStruct.toBilinMap`,
  `AlgebraVariety.AlgStruct.toTensorHom`, `AlgebraVariety.algStructEquivBilinMap`,
  `AlgebraVariety.algStructEquivTensorHom`, `AlgebraVariety.tensorHomEquivDualTensor`,
  `AlgebraVariety.finrank_algStruct`, `AlgebraVariety.finrank_tensorHom`,
  `AlgebraVariety.AlgStruct.Alg`, `AlgebraVariety.AlgStruct.basis`,
  `AlgebraVariety.exists_algStruct_algEquiv`, `AlgebraVariety.AlgStruct.mkSkewSymmetric`
- `AlgebraVariety.conjAction`, `AlgebraVariety.conjActionLinearEquiv`,
  `AlgebraVariety.conjActionAlgEquiv`, `AlgebraVariety.orbit`, `AlgebraVariety.Isomorphic`,
  `AlgebraVariety.isomorphic_iff_nonempty_algEquiv`
- `AlgebraVariety.IsZariskiClosed`, `AlgebraVariety.zariskiTopology`,
  `AlgebraVariety.noetherianSpace_zariskiTopology`, `AlgebraVariety.conjActionHomeomorph`
- `AlgebraVariety.AlgIdentity`, `AlgebraVariety.SatisfiesIdentity`,
  `AlgebraVariety.varietyOfIdentities`, `AlgebraVariety.isZariskiClosed_varietyOfIdentities`,
  `AlgebraVariety.anticommIdentity`, `AlgebraVariety.lieIdentity`,
  `AlgebraVariety.malcevIdentity`, `AlgebraVariety.tortkaraIdentity`,
  `AlgebraVariety.metabelianIdentity`, `AlgebraVariety.nilpotentIdentities`
-/

@[expose] public section

open scoped TensorProduct NonUnitalAlgEquiv

namespace AlgebraVariety

/-! ### 1. Structure Constant Tensors and Canonical Linear Equivalences -/

/-- Structure constant tensor of dimension `n` over `R`, storing `c (i, j, k)` for
`e_i * e_j = ∑ k, c (i, j, k) • e_k`. Defined as an `abbrev` of `(Fin n × Fin n × Fin n) → R` so
`MvPolynomial.zariskiClosure` applies directly. -/
abbrev AlgStruct (R : Type*) (n : ℕ) : Type _ := (Fin n × Fin n × Fin n) → R

section SemiringStruct
variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The `R`-bilinear multiplication on `Fin n → R` induced by a structure constant tensor `c`. -/
def AlgStruct.toBilinMap (c : AlgStruct R n) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun x y k ↦ ∑ i, ∑ j, x i * y j * c (i, j, k))
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc, Finset.mul_sum])

@[simp, grind =] theorem AlgStruct.toBilinMap_apply (c : AlgStruct R n) (x y : Fin n → R)
    (k : Fin n) : c.toBilinMap x y k = ∑ i, ∑ j, x i * y j * c (i, j, k) := rfl

/-- Evaluating `c.toBilinMap` on standard basis vectors recovers `c (i, j, k)`. -/
@[grind =] theorem AlgStruct.toBilinMap_single_single (c : AlgStruct R n) (i j k : Fin n) :
    c.toBilinMap (Pi.single i 1) (Pi.single j 1) k = c (i, j, k) := by
  simp [AlgStruct.toBilinMap_apply, Pi.single_apply, ite_mul]

/-- Two structure constant tensors induce the same bilinear map if and only if they are equal. -/
theorem AlgStruct.toBilinMap_ext_iff {c₁ c₂ : AlgStruct R n} :
    c₁.toBilinMap = c₂.toBilinMap ↔ c₁ = c₂ :=
  ⟨fun h ↦ funext fun ⟨i, j, k⟩ ↦ by
    simpa only [AlgStruct.toBilinMap_single_single] using
      congrArg (fun B ↦ B (Pi.single i 1) (Pi.single j 1) k) h, fun h ↦ h ▸ rfl⟩

/-- The `R`-linear map `(Fin n → R) ⊗[R] (Fin n → R) →ₗ[R] (Fin n → R)` induced by `c`. -/
noncomputable def AlgStruct.toTensorHom (c : AlgStruct R n) :
    ((Fin n → R) ⊗[R] (Fin n → R)) →ₗ[R] (Fin n → R) := TensorProduct.lift c.toBilinMap

@[simp, grind =] theorem AlgStruct.toTensorHom_tmul (c : AlgStruct R n) (x y : Fin n → R) :
    c.toTensorHom (x ⊗ₜ[R] y) = c.toBilinMap x y := rfl

variable (R n) in
/-- Canonical `R`-linear equivalence between `AlgStruct R n` and `R`-bilinear maps on `Fin n → R`.
-/
def algStructEquivBilinMap :
    AlgStruct R n ≃ₗ[R] ((Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) where
  toFun c := c.toBilinMap
  invFun B p := B (Pi.single p.1 1) (Pi.single p.2.1 1) p.2.2
  left_inv c := funext fun ⟨i, j, k⟩ ↦ c.toBilinMap_single_single i j k
  right_inv B := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ by
    have hpi (z : Fin n → R) : z = ∑ i, z i • Pi.single (M := fun _ ↦ R) i 1 := by
      ext m; simp [Pi.single_apply]
    conv_rhs => rw [hpi x, hpi y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, AlgStruct.toBilinMap_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, mul_left_comm (x j) (y i)]
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [AlgStruct.toBilinMap_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      LinearMap.add_apply]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [AlgStruct.toBilinMap_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      LinearMap.smul_apply, mul_left_comm, Finset.mul_sum]

@[simp, grind =] theorem algStructEquivBilinMap_apply (c : AlgStruct R n) :
    algStructEquivBilinMap R n c = c.toBilinMap := rfl

@[simp, grind =] theorem algStructEquivBilinMap_symm_apply
    (B : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) (p : Fin n × Fin n × Fin n) :
    (algStructEquivBilinMap R n).symm B p = B (Pi.single p.1 1) (Pi.single p.2.1 1) p.2.2 := rfl

variable (R n) in
/-- Canonical `R`-linear equivalence `AlgStruct R n ≃ₗ[R] ((V ⊗ V) →ₗ[R] V)` for `V = Fin n → R`.
-/
noncomputable def algStructEquivTensorHom :
    AlgStruct R n ≃ₗ[R] (((Fin n → R) ⊗[R] (Fin n → R)) →ₗ[R] (Fin n → R)) :=
  (algStructEquivBilinMap R n).trans
    (TensorProduct.lift.equiv (RingHom.id R) (Fin n → R) (Fin n → R) (Fin n → R))

@[simp, grind =] theorem algStructEquivTensorHom_apply (c : AlgStruct R n) :
    algStructEquivTensorHom R n c = c.toTensorHom := rfl

@[simp, grind =] theorem algStructEquivTensorHom_symm_apply
    (f : ((Fin n → R) ⊗[R] (Fin n → R)) →ₗ[R] (Fin n → R)) (p : Fin n × Fin n × Fin n) :
    (algStructEquivTensorHom R n).symm f p =
      f (Pi.single p.1 1 ⊗ₜ[R] Pi.single p.2.1 1) p.2.2 := rfl

variable (R n) in
/-- Canonical `R`-linear equivalence `Hom(V ⊗ V, V) ≃ₗ[R] (V* ⊗ V*) ⊗ V` for `V = Fin n → R`,
built from `dualTensorHomEquiv` and `TensorProduct.dualDistribEquiv`. -/
noncomputable def tensorHomEquivDualTensor :
    (((Fin n → R) ⊗[R] (Fin n → R)) →ₗ[R] (Fin n → R)) ≃ₗ[R]
      ((Module.Dual R (Fin n → R) ⊗[R] Module.Dual R (Fin n → R)) ⊗[R] (Fin n → R)) :=
  (dualTensorHomEquiv R ((Fin n → R) ⊗[R] (Fin n → R)) (Fin n → R)).symm.trans
    (TensorProduct.congr (TensorProduct.dualDistribEquiv R (Fin n → R) (Fin n → R)).symm
      (LinearEquiv.refl R (Fin n → R)))

@[simp] theorem tensorHomEquivDualTensor_symm_tmul
    (φ ψ : Module.Dual R (Fin n → R)) (v x y : Fin n → R) :
    (tensorHomEquivDualTensor R n).symm ((φ ⊗ₜ[R] ψ) ⊗ₜ[R] v) (x ⊗ₜ[R] y) =
      (ψ y * φ x) • v := by simp [tensorHomEquivDualTensor]

variable (R n) in
/-- Over a commutative semiring with strong rank condition, `AlgStruct R n` has rank `n ^ 3`. -/
theorem finrank_algStruct [StrongRankCondition R] :
    Module.finrank R (AlgStruct R n) = n ^ 3 := by
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

variable (R n) in
/-- Over a commutative semiring with strong rank condition,
`Hom((Fin n → R) ⊗ (Fin n → R), Fin n → R)` has rank `n ^ 3`. -/
theorem finrank_tensorHom [StrongRankCondition R] :
    Module.finrank R (((Fin n → R) ⊗[R] (Fin n → R)) →ₗ[R] (Fin n → R)) = n ^ 3 := by
  rw [← (algStructEquivTensorHom R n).finrank_eq, finrank_algStruct]
end SemiringStruct

section RingStruct
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The non-unital non-associative `R`-algebra attached to `c` (`LinearMap.BilinAlg c.toBilinMap`).
-/
abbrev AlgStruct.Alg (c : AlgStruct R n) : Type _ := LinearMap.BilinAlg c.toBilinMap

/-- The `i`-th standard basis element of `c.Alg`. -/
def AlgStruct.basisElem (c : AlgStruct R n) (i : Fin n) : c.Alg :=
  LinearMap.toBilinAlg c.toBilinMap (Pi.single i 1)

@[simp, grind =] theorem AlgStruct.basisElem_val (c : AlgStruct R n) (i : Fin n) :
    (c.basisElem i).val = Pi.single i 1 := rfl

/-- Basis multiplication table in `c.Alg`: `e_i * e_j = ∑ k, c (i, j, k) • e_k`. -/
theorem AlgStruct.basisElem_mul_basisElem (c : AlgStruct R n) (i j : Fin n) :
    c.basisElem i * c.basisElem j = ∑ k, c (i, j, k) • c.basisElem k := by
  ext k
  have hsum : (∑ m : Fin n, c (i, j, m) • c.basisElem m).val =
      ∑ m : Fin n, c (i, j, m) • (c.basisElem m).val :=
    map_sum (LinearMap.ofBilinAlg c.toBilinMap) (fun m ↦ c (i, j, m) • c.basisElem m) Finset.univ
  rw [LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val, AlgStruct.basisElem_val,
    AlgStruct.toBilinMap_single_single, hsum]; simp [Pi.single_apply]

/-- The standard `R`-basis of `c.Alg` indexed by `Fin n`. -/
noncomputable def AlgStruct.basis (c : AlgStruct R n) : Module.Basis (Fin n) R c.Alg :=
  (Pi.basisFun R (Fin n)).map (LinearMap.toBilinAlg c.toBilinMap)

@[simp, grind =] theorem AlgStruct.basis_apply (c : AlgStruct R n) (i : Fin n) :
    c.basis i = c.basisElem i := by simp [AlgStruct.basis, AlgStruct.basisElem]

/-- A skew-symmetric tensor (`c (i, i, k) = 0`, `c (j, i, k) = -c (i, j, k)`) is alternating. -/
theorem AlgStruct.mul_self_eq_zero_of_skew {c : AlgStruct R n}
    (hdiag : ∀ i k, c (i, i, k) = 0) (hskew : ∀ i j k, c (j, i, k) = -c (i, j, k))
    (x : c.Alg) : x * x = 0 := by
  ext k; change ∑ i, ∑ j, x.val i * x.val j * c (i, j, k) = 0
  suffices ∀ s : Finset (Fin n), ∑ i ∈ s, ∑ j ∈ s, x.val i * x.val j * c (i, j, k) = 0 from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, hdiag a k, mul_zero, zero_add]
    rw [ih, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hskew a j k, mul_comm (x.val j) (x.val a), mul_neg, add_neg_cancel]
end RingStruct

/-- Over a field `K`, every `n`-dimensional non-unital non-associative algebra `A` is isomorphic
to `c.Alg` for some structure constant tensor `c : AlgStruct K n`. -/
theorem exists_algStruct_algEquiv {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [Module.Finite K A]
    {n : ℕ} (hdim : Module.finrank K A = n) :
    ∃ c : AlgStruct K n, Nonempty (A ≃ₙₐ[K] c.Alg) := by
  let b : Module.Basis (Fin n) K A := Module.finBasisOfFinrankEq K A hdim
  let c : AlgStruct K n := fun p ↦ b.equivFun (b p.1 * b p.2.1) p.2.2
  let eLin : A ≃ₗ[K] c.Alg := b.equivFun.trans (LinearMap.toBilinAlg c.toBilinMap)
  refine ⟨c, ⟨?_⟩⟩
  refine
    { toEquiv := eLin.toEquiv
      map_add' := eLin.map_add
      map_smul' := eLin.map_smul
      map_mul' := fun x y ↦ ?_ }
  ext k; change b.equivFun (x * y) k = c.toBilinMap (b.equivFun x) (b.equivFun y) k
  conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AlgStruct.toBilinMap_apply, c]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

section SkewStruct
/-- Constructs a skew-symmetric (alternating) structure constant tensor from a list of entries
`(i, j, k, a)`, adding `+a` at `(i, j, k)` and `-a` at `(j, i, k)`. -/
def AlgStruct.mkSkewSymmetric (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) : AlgStruct R n :=
  fun p ↦ (entries.map fun e ↦
    (if e.1 = p.1 ∧ e.2.1 = p.2.1 ∧ e.2.2.1 = p.2.2 then e.2.2.2 else 0) -
    (if e.2.1 = p.1 ∧ e.1 = p.2.1 ∧ e.2.2.1 = p.2.2 then e.2.2.2 else 0)).sum

@[simp, grind =] theorem AlgStruct.mkSkewSymmetric_self (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) (i k : Fin n) :
    AlgStruct.mkSkewSymmetric R n entries (i, i, k) = 0 := by
  induction entries with
  | nil => rfl
  | cons _ _ ih =>
    simp only [AlgStruct.mkSkewSymmetric, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_zero, sub_eq_zero]; simp only [and_left_comm]

/-- Swapping the first two indices negates `AlgStruct.mkSkewSymmetric`. -/
theorem AlgStruct.mkSkewSymmetric_swap (R : Type*) [CommRing R] (n : ℕ)
    (entries : List (Fin n × Fin n × Fin n × R)) (i j k : Fin n) :
    AlgStruct.mkSkewSymmetric R n entries (j, i, k) =
      -AlgStruct.mkSkewSymmetric R n entries (i, j, k) := by
  induction entries with
  | nil => simp [AlgStruct.mkSkewSymmetric]
  | cons _ _ ih =>
    simp only [AlgStruct.mkSkewSymmetric, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, neg_add, neg_sub]; congr 1; simp only [and_left_comm]
end SkewStruct

/-! ### 2. General Linear Conjugation Action and Isomorphism -/

section GLAction
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Left conjugation action of `GL (Fin n) R` on structure constant tensors:
`(conjAction g c).toBilinMap x y = g (c.toBilinMap (g⁻¹ x) (g⁻¹ y))`. -/
def conjAction (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) : AlgStruct R n :=
  (algStructEquivBilinMap R n).symm
    (LinearMap.mk₂ R
      (fun x y ↦ g.val.mulVec (c.toBilinMap ((g⁻¹).val.mulVec x) ((g⁻¹).val.mulVec y)))
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add]) (fun _ _ _ ↦ by simp [Matrix.mulVec_smul])
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add]) (fun _ _ _ ↦ by simp [Matrix.mulVec_smul]))

@[simp, grind =] theorem conjAction_toBilinMap (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) (x y : Fin n → R) :
    (conjAction g c).toBilinMap x y =
      g.val.mulVec (c.toBilinMap ((g⁻¹).val.mulVec x) ((g⁻¹).val.mulVec y)) :=
  congrArg (fun B ↦ B x y) ((algStructEquivBilinMap R n).apply_symm_apply _)

/-- Explicit coordinate sum formula for the conjugation action `conjAction g c`. -/
theorem conjAction_apply (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n)
    (i j k : Fin n) :
    conjAction g c (i, j, k) =
      ∑ a, ∑ b, ∑ r, g.val k r * (g⁻¹).val a i * (g⁻¹).val b j * c (a, b, r) := by
  have hmul (M : Matrix (Fin n) (Fin n) R) (p q : Fin n) : M.mulVec (Pi.single p 1) q = M q p := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  change g.val.mulVec (c.toBilinMap ((g⁻¹).val.mulVec (Pi.single i 1))
    ((g⁻¹).val.mulVec (Pi.single j 1))) k = _
  rw [Matrix.mulVec, dotProduct]; simp only [AlgStruct.toBilinMap_apply, hmul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

@[simp, grind =] theorem conjAction_one (c : AlgStruct R n) :
    conjAction (1 : Matrix.GeneralLinearGroup (Fin n) R) c = c := by
  rw [← AlgStruct.toBilinMap_ext_iff]; exact LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem conjAction_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) : conjAction (g₁ * g₂) c = conjAction g₁ (conjAction g₂ c) := by
  rw [← AlgStruct.toBilinMap_ext_iff]
  exact LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec]

@[simp] theorem conjAction_inv_conjAction (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) : conjAction g⁻¹ (conjAction g c) = c := by
  rw [← conjAction_mul, inv_mul_cancel, conjAction_one]

@[simp] theorem conjAction_conjAction_inv (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) : conjAction g (conjAction g⁻¹ c) = c := by
  rw [← conjAction_mul, mul_inv_cancel, conjAction_one]

/-- The conjugation action of `g ∈ GL_n(R)` as an `R`-linear automorphism of `AlgStruct R n`. -/
def conjActionLinearEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) :
    AlgStruct R n ≃ₗ[R] AlgStruct R n where
  toFun := conjAction g
  invFun := conjAction g⁻¹
  left_inv := conjAction_inv_conjAction g
  right_inv := conjAction_conjAction_inv g
  map_add' c₁ c₂ := by
    rw [← AlgStruct.toBilinMap_ext_iff]; refine LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ?_
    have h := (algStructEquivBilinMap R n).map_add
    simp only [algStructEquivBilinMap_apply] at h; simp [h, Matrix.mulVec_add]
  map_smul' r c := by
    rw [← AlgStruct.toBilinMap_ext_iff]; refine LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ?_
    have h := (algStructEquivBilinMap R n).map_smul
    simp only [algStructEquivBilinMap_apply] at h; simp [h, Matrix.mulVec_smul]

@[simp, grind =] theorem conjActionLinearEquiv_apply (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) : conjActionLinearEquiv g c = conjAction g c := rfl

@[simp, grind =] theorem conjActionLinearEquiv_symm_apply
    (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) :
    (conjActionLinearEquiv g).symm c = conjAction g⁻¹ c := rfl

/-- The non-unital `R`-algebra equivalence `c.Alg ≃ₙₐ[R] (conjAction g c).Alg` induced by `g`. -/
def conjActionAlgEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) :
    c.Alg ≃ₙₐ[R] (conjAction g c).Alg where
  toFun x := LinearMap.toBilinAlg (conjAction g c).toBilinMap (g.val.mulVec x.val)
  invFun y := LinearMap.toBilinAlg c.toBilinMap ((g⁻¹).val.mulVec y.val)
  left_inv x := by ext k; simp [Matrix.mulVec_mulVec]
  right_inv y := by ext k; simp [Matrix.mulVec_mulVec]
  map_add' x y := by ext k; simp [Matrix.mulVec_add]
  map_smul' r x := by ext k; simp [Matrix.mulVec_smul]
  map_mul' x y := by
    apply LinearMap.BilinAlg.ext
    change g.val.mulVec (c.toBilinMap x.val y.val) =
      (conjAction g c).toBilinMap (g.val.mulVec x.val) (g.val.mulVec y.val)
    rw [conjAction_toBilinMap]; simp [Matrix.mulVec_mulVec]

@[simp, grind =] theorem conjActionAlgEquiv_val (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : AlgStruct R n) (x : c.Alg) : (conjActionAlgEquiv g c x).val = g.val.mulVec x.val := rfl

/-- The `GL_n(R)`-orbit of a structure constant tensor `c`. -/
def orbit (c : AlgStruct R n) : Set (AlgStruct R n) :=
  Set.range (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦ conjAction g c)

@[simp, grind =] theorem mem_orbit_iff {c₁ c₂ : AlgStruct R n} :
    c₂ ∈ orbit c₁ ↔ ∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g c₁ = c₂ := Iff.rfl

/-- Every structure constant tensor lies in its own `GL_n(R)`-orbit. -/
theorem self_mem_orbit (c : AlgStruct R n) : c ∈ orbit c := ⟨1, conjAction_one c⟩

/-- Two structure constant tensors `c₁, c₂ : AlgStruct R n` are isomorphic if `c₂ ∈ orbit c₁`. -/
def Isomorphic (c₁ c₂ : AlgStruct R n) : Prop := c₂ ∈ orbit c₁

@[simp, grind =] theorem isomorphic_iff {c₁ c₂ : AlgStruct R n} :
    Isomorphic c₁ c₂ ↔ ∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g c₁ = c₂ := Iff.rfl

/-- Reflexivity of `Isomorphic`. -/
theorem Isomorphic.refl (c : AlgStruct R n) : Isomorphic c c := self_mem_orbit c

/-- Symmetry of `Isomorphic`. -/
theorem Isomorphic.symm {c₁ c₂ : AlgStruct R n} (h : Isomorphic c₁ c₂) : Isomorphic c₂ c₁ := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, conjAction_inv_conjAction g c₁⟩

/-- Transitivity of `Isomorphic`. -/
theorem Isomorphic.trans {c₁ c₂ c₃ : AlgStruct R n}
    (h₁₂ : Isomorphic c₁ c₂) (h₂₃ : Isomorphic c₂ c₃) : Isomorphic c₁ c₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨g₂ * g₁, conjAction_mul g₂ g₁ c₁⟩

/-- Two structure constant tensors over any commutative ring `R` lie in the same `GL_n(R)`-orbit
if and only if their associated non-unital `R`-algebras are isomorphic. -/
theorem isomorphic_iff_nonempty_algEquiv {c₁ c₂ : AlgStruct R n} :
    Isomorphic c₁ c₂ ↔ Nonempty (c₁.Alg ≃ₙₐ[R] c₂.Alg) := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨conjActionAlgEquiv g c₁⟩, fun ⟨e⟩ ↦ ?_⟩
  let fLin : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { toFun := fun v ↦ (e (LinearMap.toBilinAlg c₁.toBilinMap v)).val
      invFun := fun v ↦ (e.symm (LinearMap.toBilinAlg c₂.toBilinMap v)).val
      left_inv := fun _ ↦ congrArg LinearMap.BilinAlg.val (e.symm_apply_apply _)
      right_inv := fun _ ↦ congrArg LinearMap.BilinAlg.val (e.apply_symm_apply _)
      map_add' := fun u v ↦ by
        change (e (LinearMap.toBilinAlg c₁.toBilinMap u +
          LinearMap.toBilinAlg c₁.toBilinMap v)).val = _; rw [map_add]; rfl
      map_smul' := fun r v ↦ by
        change (e (r • LinearMap.toBilinAlg c₁.toBilinMap v)).val = _; rw [map_smul]; rfl }
  let g : Matrix.GeneralLinearGroup (Fin n) R :=
    ⟨LinearMap.toMatrix' fLin.toLinearMap, LinearMap.toMatrix' fLin.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩
  refine ⟨g, ?_⟩; rw [← AlgStruct.toBilinMap_ext_iff]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hg (v : Fin n → R) : g.val.mulVec v = fLin v := by simp [g]
  have hgi (v : Fin n → R) : (g⁻¹).val.mulVec v = fLin.symm v := by simp [g]
  change (conjAction g c₁).toBilinMap x y = c₂.toBilinMap x y
  rw [conjAction_toBilinMap, hg, hgi, hgi]
  have hm := congrArg LinearMap.BilinAlg.val
    (map_mul e (e.symm (LinearMap.toBilinAlg c₂.toBilinMap x))
      (e.symm (LinearMap.toBilinAlg c₂.toBilinMap y)))
  simp only [NonUnitalAlgEquiv.apply_symm_apply, LinearMap.BilinAlg.mul_val,
    LinearMap.toBilinAlg_val] at hm; exact hm
end GLAction

/-! ### 3. Zariski Topology on Structure Constant Space -/

section ZariskiTopology
variable {K : Type*} [Field K] {n : ℕ}

/-- A subset of `AlgStruct K n` is Zariski-closed if it is closed for `MvPolynomial.zariskiClosure`,
equivalently if it is the zero locus of an ideal of `MvPolynomial (Fin n × Fin n × Fin n) K`. -/
def IsZariskiClosed (S : Set (AlgStruct K n)) : Prop := (MvPolynomial.zariskiClosure K).IsClosed S

/-- Characterization of Zariski-closed subsets as zero loci of polynomial ideals. -/
theorem isZariskiClosed_iff_exists_ideal {S : Set (AlgStruct K n)} :
    IsZariskiClosed S ↔
      ∃ I : Ideal (MvPolynomial (Fin n × Fin n × Fin n) K), MvPolynomial.zeroLocus K I = S :=
  MvPolynomial.zariskiClosure_isClosed_iff

/-- Every polynomial zero locus in `AlgStruct K n` is Zariski-closed. -/
theorem isZariskiClosed_zeroLocus (I : Ideal (MvPolynomial (Fin n × Fin n × Fin n) K)) :
    IsZariskiClosed (MvPolynomial.zeroLocus K I) := MvPolynomial.zariskiClosure_isClosed_zeroLocus I

/-- The empty set is Zariski-closed. -/
theorem isZariskiClosed_empty : IsZariskiClosed (∅ : Set (AlgStruct K n)) :=
  isZariskiClosed_iff_exists_ideal.mpr ⟨⊤, by simp⟩

/-- Arbitrary intersections of Zariski-closed sets are Zariski-closed. -/
theorem isZariskiClosed_sInter {A : Set (Set (AlgStruct K n))}
    (hA : ∀ S ∈ A, IsZariskiClosed S) : IsZariskiClosed (⋂₀ A) := by
  refine isZariskiClosed_iff_exists_ideal.mpr ⟨⨆ S ∈ A, MvPolynomial.vanishingIdeal K S, ?_⟩
  ext c; simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_sInter]
  refine ⟨fun hc S hS ↦ ?_, fun hc p hp ↦ ?_⟩
  · rw [← (hA S hS).closure_eq, MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
    exact fun p hp ↦ hc p (Submodule.mem_iSup_of_mem S (Submodule.mem_iSup_of_mem hS hp))
  · exact (MvPolynomial.mem_vanishingIdeal_singleton_iff c p).mp
      ((iSup₂_le fun S hS ↦ MvPolynomial.vanishingIdeal_anti_mono
        (Set.singleton_subset_iff.mpr (hc S hS))) hp)

/-- Finite unions of Zariski-closed sets are Zariski-closed. -/
theorem isZariskiClosed_union {S₁ S₂ : Set (AlgStruct K n)}
    (h₁ : IsZariskiClosed S₁) (h₂ : IsZariskiClosed S₂) : IsZariskiClosed (S₁ ∪ S₂) := by
  rcases isZariskiClosed_iff_exists_ideal.mp h₁ with ⟨I₁, rfl⟩
  rcases isZariskiClosed_iff_exists_ideal.mp h₂ with ⟨I₂, rfl⟩
  refine isZariskiClosed_iff_exists_ideal.mpr ⟨I₁ ⊓ I₂, ?_⟩
  ext c; simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_union]
  refine ⟨fun hc ↦ ?_, fun h p ⟨hp₁, hp₂⟩ ↦ h.elim (fun h1 ↦ h1 p hp₁) (fun h2 ↦ h2 p hp₂)⟩
  by_cases h1 : ∀ p ∈ I₁, MvPolynomial.aeval c p = 0
  · exact Or.inl h1
  · push Not at h1; rcases h1 with ⟨p, hpI₁, hpc⟩
    refine Or.inr fun q hqI₂ ↦ (mul_eq_zero.mp ?_).resolve_left hpc
    simpa [map_mul] using hc (p * q) ⟨I₁.mul_mem_right q hpI₁, I₂.mul_mem_left p hqI₂⟩

variable (K n) in
/-- The Zariski topology on `AlgStruct K n`. Deliberately NOT registered as a global
`TopologicalSpace` instance so it never conflicts with analytic topologies on `ℂ`. -/
@[instance_reducible] def zariskiTopology : TopologicalSpace (AlgStruct K n) :=
  TopologicalSpace.ofClosed {S | IsZariskiClosed S} isZariskiClosed_empty
    (fun _ hA ↦ isZariskiClosed_sInter hA) (fun _ h₁ _ h₂ ↦ isZariskiClosed_union h₁ h₂)

/-- A set is closed in `zariskiTopology K n` if and only if it satisfies `IsZariskiClosed`. -/
theorem isClosed_zariskiTopology_iff {S : Set (AlgStruct K n)} :
    @IsClosed _ (zariskiTopology K n) S ↔ IsZariskiClosed S := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ {T : Set (AlgStruct K n) | IsZariskiClosed T} ↔ IsZariskiClosed S; simp

/-- The closure in `zariskiTopology K n` coincides with `MvPolynomial.zariskiClosure K`. -/
theorem closure_zariskiTopology_eq (S : Set (AlgStruct K n)) :
    @closure _ (zariskiTopology K n) S = MvPolynomial.zariskiClosure K S := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  exact subset_antisymm
    (closure_minimal ((MvPolynomial.zariskiClosure K).le_closure S)
      (isClosed_zariskiTopology_iff.mpr ((MvPolynomial.zariskiClosure K).isClosed_closure S)))
    ((isClosed_zariskiTopology_iff.mp isClosed_closure).closure_le_iff.mpr subset_closure)

/-- Equipped with `zariskiTopology K n`, `AlgStruct K n` is a Noetherian space. -/
theorem noetherianSpace_zariskiTopology :
    @TopologicalSpace.NoetherianSpace (AlgStruct K n) (zariskiTopology K n) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  refine ((TopologicalSpace.noetherianSpace_tfae (AlgStruct K n)).out 1 2).mpr ?_
  have hwf : WellFounded (· > · : Ideal (MvPolynomial (Fin n × Fin n × Fin n) K) →
      Ideal (MvPolynomial (Fin n × Fin n × Fin n) K) → Prop) :=
    isNoetherian_iff.mp (inferInstance : IsNoetherianRing (MvPolynomial (Fin n × Fin n × Fin n) K))
  refine (InvImage.wf (fun C : TopologicalSpace.Closeds (AlgStruct K n) ↦
      MvPolynomial.vanishingIdeal K (C : Set (AlgStruct K n))) hwf).mono fun C₁ C₂ hlt ↦ ?_
  refine lt_of_le_of_ne (MvPolynomial.vanishingIdeal_anti_mono hlt.le) fun heq ↦ hlt.ne ?_
  have hc₁ : MvPolynomial.zariskiClosure K (C₁ : Set (AlgStruct K n)) = C₁ :=
    (isClosed_zariskiTopology_iff.mp C₁.isClosed).closure_eq
  have hc₂ : MvPolynomial.zariskiClosure K (C₂ : Set (AlgStruct K n)) = C₂ :=
    (isClosed_zariskiTopology_iff.mp C₂.isClosed).closure_eq
  exact SetLike.ext' (by
    dsimp only at heq
    rw [← hc₁, ← hc₂, MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, heq])

/-- Conjugation by `g ∈ GL_n(K)` commutes with Zariski closure. -/
theorem zariskiClosure_image_conjAction (g : Matrix.GeneralLinearGroup (Fin n) K)
    (S : Set (AlgStruct K n)) :
    MvPolynomial.zariskiClosure K (conjAction g '' S) =
      conjAction g '' MvPolynomial.zariskiClosure K S :=
  MvPolynomial.zariskiClosure_image_linearEquiv (conjActionLinearEquiv g) S

/-- Conjugation by `g ∈ GL_n(K)` preserves and reflects Zariski closedness. -/
theorem isZariskiClosed_image_conjAction_iff (g : Matrix.GeneralLinearGroup (Fin n) K)
    {S : Set (AlgStruct K n)} : IsZariskiClosed (conjAction g '' S) ↔ IsZariskiClosed S :=
  MvPolynomial.zariskiClosure_isClosed_image_linearEquiv_iff (conjActionLinearEquiv g)

/-- Conjugation by `g ∈ GL_n(K)` is continuous in the Zariski topology. -/
theorem continuous_conjAction (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Continuous _ _ (zariskiTopology K n) (zariskiTopology K n) (conjAction g) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [continuous_iff_isClosed]; intro S hS; rw [isClosed_zariskiTopology_iff] at hS ⊢
  have hpre : conjAction g ⁻¹' S = conjAction g⁻¹ '' S := by
    ext c; exact ⟨fun hc ↦ ⟨conjAction g c, hc, conjAction_inv_conjAction g c⟩,
      fun ⟨d, hd, hEq⟩ ↦ by simpa [← hEq] using hd⟩
  rw [hpre]; exact (isZariskiClosed_image_conjAction_iff g⁻¹).mpr hS

/-- Conjugation by `g ∈ GL_n(K)` as a homeomorphism of `(AlgStruct K n, zariskiTopology K n)`. -/
def conjActionHomeomorph (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Homeomorph (AlgStruct K n) (AlgStruct K n) (zariskiTopology K n) (zariskiTopology K n) :=
  @Homeomorph.mk _ _ (zariskiTopology K n) (zariskiTopology K n)
    (conjActionLinearEquiv g).toEquiv (continuous_conjAction g) (continuous_conjAction g⁻¹)

@[simp] theorem conjActionHomeomorph_toEquiv (g : Matrix.GeneralLinearGroup (Fin n) K) :
    @Homeomorph.toEquiv _ _ (zariskiTopology K n) (zariskiTopology K n)
      (conjActionHomeomorph g) = (conjActionLinearEquiv g).toEquiv := rfl
end ZariskiTopology

/-! ### 4. Polynomial Identities and Varieties `L(T)` -/

section Identities

/-- A polynomial identity over `R`, given by an arity and a free non-associative polynomial. -/
structure AlgIdentity (R : Type*) [CommRing R] where
  /-- Number of free variables occurring in the identity. -/
  arity : ℕ
  /-- The defining non-associative polynomial in `arity` generators. -/
  poly : FreeNonUnitalNonAssocAlgebra R (Fin arity)

section IdentitySat
variable {R : Type*} [CommRing R]

/-- A non-unital non-associative `R`-algebra `A` satisfies `id` if `id.poly` vanishes under every
assignment `Fin id.arity → A`. -/
def SatisfiesIdentity (id : AlgIdentity R) (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop :=
  ∀ v : Fin id.arity → A, FreeNonUnitalNonAssocAlgebra.lift R v id.poly = 0

/-- A non-unital non-associative `R`-algebra `A` satisfies a set `T` of polynomial identities. -/
def SatisfiesIdentities (T : Set (AlgIdentity R)) (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop :=
  ∀ id ∈ T, SatisfiesIdentity id A

section Transfer
variable {A B : Type*} [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B]

/-- Satisfaction of a polynomial identity transfers along a non-unital algebra equivalence. -/
theorem SatisfiesIdentity.of_algEquiv {id : AlgIdentity R} (e : A ≃ₙₐ[R] B)
    (h : SatisfiesIdentity id A) : SatisfiesIdentity id B := by
  intro v
  have hcomp : e.toNonUnitalAlgHom.comp (FreeNonUnitalNonAssocAlgebra.lift R (e.symm ∘ v)) =
      FreeNonUnitalNonAssocAlgebra.lift R v := by
    apply FreeNonUnitalNonAssocAlgebra.hom_ext; intro i; simp
  rw [← hcomp, NonUnitalAlgHom.comp_apply, h (e.symm ∘ v), map_zero]

/-- Satisfaction of a polynomial identity is invariant under non-unital algebra equivalences. -/
theorem satisfiesIdentity_congr {id : AlgIdentity R} (e : A ≃ₙₐ[R] B) :
    SatisfiesIdentity id A ↔ SatisfiesIdentity id B :=
  ⟨fun h ↦ h.of_algEquiv e, fun h ↦ h.of_algEquiv e.symm⟩

/-- Satisfaction of a set of identities is invariant under non-unital algebra equivalences. -/
theorem satisfiesIdentities_congr {T : Set (AlgIdentity R)} (e : A ≃ₙₐ[R] B) :
    SatisfiesIdentities T A ↔ SatisfiesIdentities T B :=
  forall₂_congr fun _ _ ↦ satisfiesIdentity_congr e
end Transfer

/-- The variety `L_n(T) ⊆ AlgStruct R n` of `n`-dimensional algebras satisfying `T`. -/
def varietyOfIdentities (n : ℕ) (T : Set (AlgIdentity R)) : Set (AlgStruct R n) :=
  {c | SatisfiesIdentities T c.Alg}

@[simp, grind =] theorem mem_varietyOfIdentities_iff {n : ℕ} {T : Set (AlgIdentity R)}
    {c : AlgStruct R n} : c ∈ varietyOfIdentities n T ↔ SatisfiesIdentities T c.Alg := Iff.rfl

/-- `varietyOfIdentities` converts unions of identity sets into intersections of varieties. -/
theorem varietyOfIdentities_union (n : ℕ) (T₁ T₂ : Set (AlgIdentity R)) :
    varietyOfIdentities n (T₁ ∪ T₂) = varietyOfIdentities n T₁ ∩ varietyOfIdentities n T₂ := by
  ext c; simp only [mem_varietyOfIdentities_iff, SatisfiesIdentities, Set.mem_union,
    Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun id hid ↦ h id (Or.inl hid), fun id hid ↦ h id (Or.inr hid)⟩,
    fun ⟨h₁, h₂⟩ id hid ↦ hid.elim (h₁ id) (h₂ id)⟩

/-- Every polynomial-identity variety `varietyOfIdentities n T` is `GL_n(R)`-invariant. -/
theorem isInvariant_varietyOfIdentities {n : ℕ} {T : Set (AlgIdentity R)}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) :
    conjAction g c ∈ varietyOfIdentities n T ↔ c ∈ varietyOfIdentities n T :=
  (satisfiesIdentities_congr (conjActionAlgEquiv g c)).symm
end IdentitySat

@[ext] private structure UnivAlg (K : Type*) [Field K] (n : ℕ) where
  val : Fin n → MvPolynomial (Fin n × Fin n × Fin n) K

noncomputable section UnivAlgInstances
variable {K : Type*} [Field K] {n : ℕ}
private instance : Zero (UnivAlg K n) := ⟨⟨0⟩⟩

private instance : Add (UnivAlg K n) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance : Neg (UnivAlg K n) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance : Sub (UnivAlg K n) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance : SMul K (UnivAlg K n) := ⟨fun r x ↦ ⟨fun k ↦ MvPolynomial.C r * x.val k⟩⟩

private instance : Mul (UnivAlg K n) :=
  ⟨fun x y ↦ ⟨fun k ↦ ∑ i, ∑ j, x.val i * y.val j * MvPolynomial.X (i, j, k)⟩⟩

private lemma UnivAlg.zero_val : (0 : UnivAlg K n).val = 0 := rfl

private lemma UnivAlg.add_val (x y : UnivAlg K n) : (x + y).val = x.val + y.val := rfl

private lemma UnivAlg.smul_val (r : K) (x : UnivAlg K n) (k : Fin n) :
    (r • x).val k = MvPolynomial.C r * x.val k := rfl

private lemma UnivAlg.mul_val (x y : UnivAlg K n) (k : Fin n) :
    (x * y).val k = ∑ i, ∑ j, x.val i * y.val j * MvPolynomial.X (i, j, k) := rfl

private instance : AddCommGroup (UnivAlg K n) where
  add_assoc _ _ _ := UnivAlg.ext (add_assoc _ _ _)
  zero_add _ := UnivAlg.ext (zero_add _); add_zero _ := UnivAlg.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := UnivAlg.ext (neg_add_cancel _); add_comm _ _ := UnivAlg.ext (add_comm _ _)
  sub_eq_add_neg _ _ := UnivAlg.ext (sub_eq_add_neg _ _)

private instance : Module K (UnivAlg K n) where
  one_smul _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.smul_val])
  mul_smul _ _ _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.smul_val, map_mul, mul_assoc])
  smul_zero _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.smul_val, UnivAlg.zero_val])
  smul_add _ _ _ := UnivAlg.ext (funext fun _ ↦ by
    simp [UnivAlg.smul_val, UnivAlg.add_val, mul_add])
  add_smul _ _ _ := UnivAlg.ext (funext fun _ ↦ by
    simp [UnivAlg.smul_val, UnivAlg.add_val, map_add, add_mul])
  zero_smul _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.smul_val, UnivAlg.zero_val])

private instance : NonUnitalNonAssocRing (UnivAlg K n) where
  left_distrib _ _ _ := UnivAlg.ext (funext fun _ ↦ by
    simp only [UnivAlg.mul_val, UnivAlg.add_val, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib])
  right_distrib _ _ _ := UnivAlg.ext (funext fun _ ↦ by
    simp only [UnivAlg.mul_val, UnivAlg.add_val, Pi.add_apply, add_mul, Finset.sum_add_distrib])
  zero_mul _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.mul_val, UnivAlg.zero_val])
  mul_zero _ := UnivAlg.ext (funext fun _ ↦ by simp [UnivAlg.mul_val, UnivAlg.zero_val])

private instance : IsScalarTower K (UnivAlg K n) (UnivAlg K n) :=
  ⟨fun _ _ _ ↦ UnivAlg.ext (funext fun _ ↦ by
    simp only [smul_eq_mul, UnivAlg.mul_val, UnivAlg.smul_val, Finset.mul_sum, mul_assoc])⟩

private instance : SMulCommClass K (UnivAlg K n) (UnivAlg K n) :=
  ⟨fun _ _ _ ↦ UnivAlg.ext (funext fun _ ↦ by
    simp only [smul_eq_mul, UnivAlg.mul_val, UnivAlg.smul_val, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)⟩
end UnivAlgInstances

/-- Every polynomial-identity variety `varietyOfIdentities n T` over a field `K` is
Zariski-closed in `AlgStruct K n`. -/
theorem isZariskiClosed_varietyOfIdentities {K : Type*} [Field K] (n : ℕ)
    (T : Set (AlgIdentity K)) : IsZariskiClosed (varietyOfIdentities n T) := by
  let evalHom (c : AlgStruct K n) : UnivAlg K n →ₙₐ[K] c.Alg :=
    { toFun := fun x ↦ LinearMap.toBilinAlg c.toBilinMap (fun k ↦ MvPolynomial.aeval c (x.val k))
      map_zero' := by ext k; simp [UnivAlg.zero_val]
      map_add' := fun _ _ ↦ by ext k; simp [UnivAlg.add_val, map_add]
      map_smul' := fun _ _ ↦ by ext k; simp [UnivAlg.smul_val, map_mul]
      map_mul' := fun _ _ ↦ by
        ext k; simp only [LinearMap.BilinAlg.mul_val, LinearMap.toBilinAlg_val,
          AlgStruct.toBilinMap_apply, UnivAlg.mul_val, map_sum, map_mul, MvPolynomial.aeval_X] }
  let liftVec {m : ℕ} (v : Fin m → (Fin n → K)) : Fin m → UnivAlg K n :=
    fun a ↦ ⟨fun k ↦ MvPolynomial.C (v a k)⟩
  let eqSet : Set (MvPolynomial (Fin n × Fin n × Fin n) K) :=
    {q | ∃ id ∈ T, ∃ (v : Fin id.arity → (Fin n → K)) (k : Fin n),
      q = (FreeNonUnitalNonAssocAlgebra.lift K (liftVec v) id.poly).val k}
  refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span eqSet, ?_⟩
  rw [MvPolynomial.zeroLocus_span]; ext (c : AlgStruct K n)
  have heval (id : AlgIdentity K) (v : Fin id.arity → (Fin n → K)) (k : Fin n) :
      MvPolynomial.aeval c ((FreeNonUnitalNonAssocAlgebra.lift K (liftVec v) id.poly).val k) =
        (FreeNonUnitalNonAssocAlgebra.lift K
          (fun a ↦ LinearMap.toBilinAlg c.toBilinMap (v a)) id.poly).val k := by
    have hcomp : (evalHom c).comp (FreeNonUnitalNonAssocAlgebra.lift K (liftVec v)) =
        FreeNonUnitalNonAssocAlgebra.lift K (fun a ↦ LinearMap.toBilinAlg c.toBilinMap (v a)) := by
      apply FreeNonUnitalNonAssocAlgebra.hom_ext; intro a
      simp only [NonUnitalAlgHom.comp_apply, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
      ext j; simp [evalHom, liftVec]
    exact congrArg (fun F ↦ (F id.poly).val k) hcomp
  simp only [Set.mem_ofPred_eq, mem_varietyOfIdentities_iff, SatisfiesIdentities,
    SatisfiesIdentity]
  refine ⟨fun hc id hid v ↦ ?_, ?_⟩
  · ext k; exact (heval id (fun a ↦ (v a).val) k).symm.trans
      (hc _ ⟨id, hid, fun a ↦ (v a).val, k, rfl⟩)
  · rintro hc q ⟨id, hid, v, k, rfl⟩
    rw [heval id v k, hc id hid (fun a ↦ LinearMap.toBilinAlg c.toBilinMap (v a))]; rfl

/-! ### 5. Standard Polynomial Identities -/

section StandardIdentities
variable (R : Type*) [CommRing R]

/-- The anticommutative (alternating) identity `x₀ * x₀ = 0`. -/
noncomputable def anticommIdentity : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 1); ⟨1, x 0 * x 0⟩

/-- The cyclic Jacobi identity `(x₀ * x₁) * x₂ + (x₁ * x₂) * x₀ + (x₂ * x₀) * x₁ = 0`. -/
noncomputable def lieIdentity : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, (x 0 * x 1) * x 2 + (x 1 * x 2) * x 0 + (x 2 * x 0) * x 1⟩

/-- The Malcev identity `J(x₀, x₁, x₀ * x₂) - J(x₀, x₁, x₂) * x₀ = 0`. -/
noncomputable def malcevIdentity : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  let J (a b c : FreeNonUnitalNonAssocAlgebra R (Fin 3)) := (a * b) * c + (b * c) * a + (c * a) * b
  ⟨3, J (x 0) (x 1) (x 0 * x 2) - J (x 0) (x 1) (x 2) * x 0⟩

/-- The Tortkara identity `(x₀ * x₁) * (x₂ * x₁) - J(x₀, x₁, x₂) * x₁ = 0`. -/
noncomputable def tortkaraIdentity : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  let J (a b c : FreeNonUnitalNonAssocAlgebra R (Fin 3)) := (a * b) * c + (b * c) * a + (c * a) * b
  ⟨3, (x 0 * x 1) * (x 2 * x 1) - J (x 0) (x 1) (x 2) * x 1⟩

/-- The metabelian identity `(x₀ * x₁) * (x₂ * x₃) = 0`. -/
noncomputable def metabelianIdentity : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 4); ⟨4, (x 0 * x 1) * (x 2 * x 3)⟩

/-- Leaf-weight (number of generators with multiplicity) of a word in `FreeMagma α`. -/
def magmaWeight {α : Type*} : FreeMagma α → ℕ
  | .of _ => 1
  | .mul w₁ w₂ => magmaWeight w₁ + magmaWeight w₂

@[simp, grind =] theorem magmaWeight_of {α : Type*} (a : α) :
    magmaWeight (FreeMagma.of a) = 1 := rfl

@[simp, grind =] theorem magmaWeight_mul {α : Type*} (w₁ w₂ : FreeMagma α) :
    magmaWeight (w₁ * w₂) = magmaWeight w₁ + magmaWeight w₂ := rfl

/-- Nilpotency identities of class at most `m` (`A^{m+1} = 0`), consisting of all free-magma
monomials of weight `m + 1` in `Fin (m + 1)`. -/
def nilpotentIdentities (m : ℕ) : Set (AlgIdentity R) :=
  {id | ∃ w : FreeMagma (Fin (m + 1)), magmaWeight w = m + 1 ∧
    id = ⟨m + 1, FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w⟩}
end StandardIdentities

section StandardIdentityLemmas
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma lift_mul {X : Type*} (v : X → A) (p q : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R v (p * q) =
      FreeNonUnitalNonAssocAlgebra.lift R v p * FreeNonUnitalNonAssocAlgebra.lift R v q :=
  map_mul _ p q

private lemma lift_add {X : Type*} (v : X → A) (p q : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R v (p + q) =
      FreeNonUnitalNonAssocAlgebra.lift R v p + FreeNonUnitalNonAssocAlgebra.lift R v q :=
  map_add _ p q

private lemma lift_sub {X : Type*} (v : X → A) (p q : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R v (p - q) =
      FreeNonUnitalNonAssocAlgebra.lift R v p - FreeNonUnitalNonAssocAlgebra.lift R v q :=
  map_sub _ p q

/-- Characterization of `anticommIdentity`: `x * x = 0` for all `x : A`. -/
theorem satisfiesIdentity_anticommIdentity_iff :
    SatisfiesIdentity (anticommIdentity R) A ↔ ∀ x : A, x * x = 0 := by
  dsimp only [SatisfiesIdentity, anticommIdentity]
  simp only [lift_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  exact ⟨fun h x ↦ h (fun _ ↦ x), fun h v ↦ h (v 0)⟩

/-- An algebra satisfying `anticommIdentity` satisfies `x * y + y * x = 0`. -/
theorem mul_add_mul_swap_eq_zero_of_anticomm (h : SatisfiesIdentity (anticommIdentity R) A)
    (x y : A) : x * y + y * x = 0 := by
  have hself := satisfiesIdentity_anticommIdentity_iff.mp h
  have hxy := hself (x + y)
  simp only [add_mul, mul_add, hself x, hself y, zero_add, add_zero] at hxy
  rw [add_comm] at hxy; exact hxy

/-- Conversely, when `2 : R` is a unit, `x * y + y * x = 0` for all `x, y : A` implies
`SatisfiesIdentity (anticommIdentity R) A`. -/
theorem satisfiesIdentity_anticommIdentity_of_mul_add_mul_swap (h2 : IsUnit (2 : R))
    (h : ∀ x y : A, x * y + y * x = 0) : SatisfiesIdentity (anticommIdentity R) A := by
  rw [satisfiesIdentity_anticommIdentity_iff]; intro x; rcases h2 with ⟨u, hu⟩
  have hxx : (u : R) • (x * x) = 0 := by rw [hu, two_smul]; exact h x x
  calc x * x = ((u⁻¹ : Rˣ) : R) • ((u : R) • (x * x)) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [hxx, smul_zero]

/-- Any algebra defined by `AlgStruct.mkSkewSymmetric` satisfies `anticommIdentity`. -/
theorem satisfiesIdentity_anticommIdentity_mkSkewSymmetric {n : ℕ}
    (entries : List (Fin n × Fin n × Fin n × R)) :
    SatisfiesIdentity (anticommIdentity R) (AlgStruct.mkSkewSymmetric R n entries).Alg :=
  satisfiesIdentity_anticommIdentity_iff.mpr fun x ↦ AlgStruct.mul_self_eq_zero_of_skew
    (AlgStruct.mkSkewSymmetric_self R n entries) (AlgStruct.mkSkewSymmetric_swap R n entries) x

/-- Characterization of `lieIdentity`: `(a * b) * c + (b * c) * a + (c * a) * b = 0`. -/
theorem satisfiesIdentity_lieIdentity_iff :
    SatisfiesIdentity (lieIdentity R) A ↔
      ∀ a b c : A, (a * b) * c + (b * c) * a + (c * a) * b = 0 := by
  dsimp only [SatisfiesIdentity, lieIdentity]
  simp only [lift_add, lift_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  exact ⟨fun h a b c ↦ by simpa using h ![a, b, c], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Characterization of `malcevIdentity`: `J(a, b, a * c) = J(a, b, c) * a`. -/
theorem satisfiesIdentity_malcevIdentity_iff :
    SatisfiesIdentity (malcevIdentity R) A ↔
      ∀ a b c : A, ((a * b) * (a * c) + (b * (a * c)) * a + ((a * c) * a) * b) =
        ((a * b) * c + (b * c) * a + (c * a) * b) * a := by
  dsimp only [SatisfiesIdentity, malcevIdentity]
  simp only [lift_sub, lift_add, lift_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_eq_zero]
  exact ⟨fun h a b c ↦ by simpa using h ![a, b, c], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Every algebra satisfying `lieIdentity` satisfies `malcevIdentity`. -/
theorem satisfiesIdentity_malcevIdentity_of_lie (h : SatisfiesIdentity (lieIdentity R) A) :
    SatisfiesIdentity (malcevIdentity R) A := by
  rw [satisfiesIdentity_lieIdentity_iff] at h; rw [satisfiesIdentity_malcevIdentity_iff]
  intro a b c; rw [h a b (a * c), h a b c, zero_mul]

/-- Characterization of `tortkaraIdentity`: `(a * b) * (c * b) = J(a, b, c) * b`. -/
theorem satisfiesIdentity_tortkaraIdentity_iff :
    SatisfiesIdentity (tortkaraIdentity R) A ↔
      ∀ a b c : A, (a * b) * (c * b) = ((a * b) * c + (b * c) * a + (c * a) * b) * b := by
  dsimp only [SatisfiesIdentity, tortkaraIdentity]
  simp only [lift_sub, lift_add, lift_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_eq_zero]
  exact ⟨fun h a b c ↦ by simpa using h ![a, b, c], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Characterization of `metabelianIdentity`: `(a * b) * (c * d) = 0`. -/
theorem satisfiesIdentity_metabelianIdentity_iff :
    SatisfiesIdentity (metabelianIdentity R) A ↔ ∀ a b c d : A, (a * b) * (c * d) = 0 := by
  dsimp only [SatisfiesIdentity, metabelianIdentity]
  simp only [lift_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  exact ⟨fun h a b c d ↦ by simpa using h ![a, b, c, d], fun h v ↦ h (v 0) (v 1) (v 2) (v 3)⟩

/-- Every metabelian algebra satisfying the Jacobi identity satisfies the Tortkara identity. -/
theorem satisfiesIdentity_tortkaraIdentity_of_lie_metabelian
    (hlie : SatisfiesIdentity (lieIdentity R) A)
    (hmet : SatisfiesIdentity (metabelianIdentity R) A) :
    SatisfiesIdentity (tortkaraIdentity R) A := by
  rw [satisfiesIdentity_lieIdentity_iff] at hlie
  rw [satisfiesIdentity_metabelianIdentity_iff] at hmet
  rw [satisfiesIdentity_tortkaraIdentity_iff]; intro a b c; rw [hmet a b c b, hlie a b c, zero_mul]

private lemma lift_freeMagma_eq {α : Type*} (v : α → A) (w : FreeMagma α) :
    FreeNonUnitalNonAssocAlgebra.lift R v
      (FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w) = FreeMagma.lift v w := by
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp | ih2 _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma magmaWeight_map {α β : Type*} (f : α → β) (w : FreeMagma α) :
    magmaWeight (FreeMagma.map f w) = magmaWeight w := by
  induction w using FreeMagma.recOnMul with
  | ih1 _ => rfl | ih2 _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma lift_map_eq {α β : Type*} (f : α → β) (v : β → A) (w : FreeMagma α) :
    FreeMagma.lift v (FreeMagma.map f w) = FreeMagma.lift (v ∘ f) w := by
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp [FreeMagma.map] | ih2 _ _ ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

/-- Characterization of `nilpotentIdentities R m`: every `FreeMagma (Fin (m + 1))` word of
leaf-weight `m + 1` vanishes under all evaluations in `A`. -/
theorem satisfiesIdentities_nilpotentIdentities_iff (m : ℕ) :
    SatisfiesIdentities (nilpotentIdentities R m) A ↔
      ∀ (w : FreeMagma (Fin (m + 1))), magmaWeight w = m + 1 →
        ∀ v : Fin (m + 1) → A, FreeMagma.lift v w = 0 :=
  ⟨fun h w hw v ↦ by
      simpa [lift_freeMagma_eq] using
        h ⟨m + 1, FreeMagma.lift (FreeNonUnitalNonAssocAlgebra.of R) w⟩ ⟨w, hw, rfl⟩ v,
    fun h _ ⟨w, hw, hEq⟩ v ↦ by subst hEq; simpa [lift_freeMagma_eq] using h w hw v⟩

/-- If `A` satisfies `nilpotentIdentities R m`, then every binary-tree product of leaf-weight
`m + 1` over an arbitrary index type `α` vanishes in `A`. -/
theorem freeMagma_lift_eq_zero_of_nilpotent {α : Type*} {m : ℕ}
    (h : SatisfiesIdentities (nilpotentIdentities R m) A)
    (w : FreeMagma α) (hw : magmaWeight w = m + 1) (v : α → A) : FreeMagma.lift v w = 0 := by
  have hfin : ∀ u : FreeMagma α, ∃ (u' : FreeMagma (Fin (magmaWeight u)))
      (v' : Fin (magmaWeight u) → A), magmaWeight u' = magmaWeight u ∧
      FreeMagma.lift v' u' = FreeMagma.lift v u := by
    intro u; induction u using FreeMagma.recOnMul with
    | ih1 a => exact ⟨FreeMagma.of (0 : Fin 1), fun _ ↦ v a, rfl, rfl⟩
    | ih2 u₁ u₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨u₁', v₁, hu₁, hl₁⟩; rcases ih₂ with ⟨u₂', v₂, hu₂, hl₂⟩
      let k₁ := magmaWeight u₁; let k₂ := magmaWeight u₂
      let v' : Fin (k₁ + k₂) → A := Fin.addCases v₁ v₂
      refine ⟨FreeMagma.map (Fin.castAdd k₂) u₁' * FreeMagma.map (Fin.natAdd k₁) u₂', v',
        by simp [magmaWeight_map, hu₁, hu₂, k₁, k₂], ?_⟩
      change FreeMagma.lift v' (FreeMagma.map (Fin.castAdd k₂) u₁' *
        FreeMagma.map (Fin.natAdd k₁) u₂') = _
      rw [map_mul, lift_map_eq, lift_map_eq, map_mul]
      have h1 : v' ∘ Fin.castAdd k₂ = v₁ := funext fun _ ↦ by simp [v']
      have h2 : v' ∘ Fin.natAdd k₁ = v₂ := funext fun _ ↦ by simp [v']
      rw [h1, h2, hl₁, hl₂]
  rw [satisfiesIdentities_nilpotentIdentities_iff] at h
  rcases hfin w with ⟨w', v', hw', hl'⟩
  have hinv : Fin.cast hw.symm ∘ Fin.cast hw = id := funext fun _ ↦ by ext; rfl
  rw [← hl', show FreeMagma.lift v' w' =
      FreeMagma.lift (v' ∘ Fin.cast hw.symm) (FreeMagma.map (Fin.cast hw) w') by
    rw [lift_map_eq, Function.comp_assoc, hinv]; rfl]
  exact h (FreeMagma.map (Fin.cast hw) w')
    (by rw [magmaWeight_map, hw', hw]) (v' ∘ Fin.cast hw.symm)

private lemma magmaWeight_pos {α : Type*} (w : FreeMagma α) : 1 ≤ magmaWeight w := by
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp | ih2 _ _ ih₁ ih₂ => simp; omega

private lemma exists_contract_freeMagma {α : Type*} (v : α → A) :
    ∀ w : FreeMagma α, 2 ≤ magmaWeight w → ∃ (w' : FreeMagma (Option α)) (a₀ : A),
      magmaWeight w' + 1 = magmaWeight w ∧
      FreeMagma.lift (Option.elim' a₀ v) w' = FreeMagma.lift v w := by
  intro w; induction w using FreeMagma.recOnMul with
  | ih1 _ => intro h; simp [magmaWeight] at h
  | ih2 w₁ w₂ ih₁ ih₂ =>
    intro _
    by_cases h1 : 2 ≤ magmaWeight w₁
    · rcases ih₁ h1 with ⟨w₁', a₀, hw₁, hl₁⟩
      refine ⟨w₁' * FreeMagma.map some w₂, a₀, by simp [magmaWeight_map]; omega, ?_⟩
      rw [map_mul, map_mul, hl₁, lift_map_eq]; rfl
    · by_cases h2 : 2 ≤ magmaWeight w₂
      · rcases ih₂ h2 with ⟨w₂', a₀, hw₂, hl₂⟩
        refine ⟨FreeMagma.map some w₁ * w₂', a₀, by simp [magmaWeight_map]; omega, ?_⟩
        rw [map_mul, map_mul, hl₂, lift_map_eq]; rfl
      · have hw1 : magmaWeight w₁ = 1 := by have := magmaWeight_pos w₁; omega
        have hw2 : magmaWeight w₂ = 1 := by have := magmaWeight_pos w₂; omega
        exact ⟨FreeMagma.of none, FreeMagma.lift v (w₁ * w₂), by simp [hw1, hw2], rfl⟩

/-- Monotonicity of nilpotency class: if `m₁ ≤ m₂` and `A` satisfies `nilpotentIdentities R m₁`,
then `A` satisfies `nilpotentIdentities R m₂`. -/
theorem satisfiesIdentities_nilpotentIdentities_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (h : SatisfiesIdentities (nilpotentIdentities R m₁) A) :
    SatisfiesIdentities (nilpotentIdentities R m₂) A := by
  induction hle with
  | refl => exact h
  | @step m _ ih =>
    rw [satisfiesIdentities_nilpotentIdentities_iff]; intro w hw v
    rcases exists_contract_freeMagma v w (by omega) with ⟨w', a₀, hw', hl'⟩
    rw [← hl']; exact freeMagma_lift_eq_zero_of_nilpotent ih w' (by omega) (Option.elim' a₀ v)
end StandardIdentityLemmas

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses
/-- The 3-dimensional Heisenberg Lie algebra (`e₀ * e₁ = e₂`, `e₁ * e₀ = -e₂`) over `R`. -/
def heisenbergStruct (R : Type*) [CommRing R] : AlgStruct R 3 :=
  AlgStruct.mkSkewSymmetric R 3 [(0, 1, 2, 1)]

/-- The Heisenberg algebra satisfies the anticommutative, Jacobi, Malcev, Tortkara, metabelian,
and 2-step nilpotent (`m = 2`) identities over any commutative ring `R`. -/
theorem heisenbergStruct_mem_varieties (R : Type*) [CommRing R] :
    heisenbergStruct R ∈ varietyOfIdentities 3 ({anticommIdentity R, lieIdentity R,
      malcevIdentity R, tortkaraIdentity R, metabelianIdentity R} ∪ nilpotentIdentities R 2) := by
  have hmul (x y : (heisenbergStruct R).Alg) : (x * y).val 0 = 0 ∧ (x * y).val 1 = 0 ∧
      (x * y).val 2 = x.val 0 * y.val 1 - x.val 1 * y.val 0 := by
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    refine ⟨by simp [heisenbergStruct, AlgStruct.mkSkewSymmetric],
      by simp [heisenbergStruct, AlgStruct.mkSkewSymmetric], ?_⟩
    simp [Fin.sum_univ_three, heisenbergStruct, AlgStruct.mkSkewSymmetric]; ring
  have hcent {u : (heisenbergStruct R).Alg} (h0 : u.val 0 = 0) (h1 : u.val 1 = 0)
      (z : (heisenbergStruct R).Alg) : u * z = 0 ∧ z * u = 0 := by
    constructor <;> (ext k; fin_cases k <;> simp [hmul, h0, h1])
  have htriple (x y z : (heisenbergStruct R).Alg) : (x * y) * z = 0 ∧ x * (y * z) = 0 :=
    ⟨(hcent (hmul x y).1 (hmul x y).2.1 z).1, (hcent (hmul y z).1 (hmul y z).2.1 x).2⟩
  have hlie : SatisfiesIdentity (lieIdentity R) (heisenbergStruct R).Alg :=
    satisfiesIdentity_lieIdentity_iff.mpr fun a b c ↦ by
      rw [(htriple a b c).1, (htriple b c a).1, (htriple c a b).1]; simp
  have hmet : SatisfiesIdentity (metabelianIdentity R) (heisenbergStruct R).Alg :=
    satisfiesIdentity_metabelianIdentity_iff.mpr fun a b c d ↦ (htriple a b (c * d)).1
  rw [varietyOfIdentities_union]; refine ⟨fun id hid ↦ ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hid
    rcases hid with rfl | rfl | rfl | rfl | rfl
    · exact satisfiesIdentity_anticommIdentity_mkSkewSymmetric _
    · exact hlie
    · exact satisfiesIdentity_malcevIdentity_of_lie hlie
    · exact satisfiesIdentity_tortkaraIdentity_of_lie_metabelian hlie hmet
    · exact hmet
  · rw [mem_varietyOfIdentities_iff, satisfiesIdentities_nilpotentIdentities_iff]
    intro w hw v; cases w with
    | of _ => simp [magmaWeight] at hw
    | mul w₁ w₂ =>
      change magmaWeight w₁ + magmaWeight w₂ = 3 at hw; cases w₁ with
      | of a => cases w₂ with
        | of _ => simp [magmaWeight] at hw
        | mul u₁ u₂ => exact (htriple (v a) (FreeMagma.lift v u₁) (FreeMagma.lift v u₂)).2
      | mul u₁ u₂ =>
        exact (htriple (FreeMagma.lift v u₁) (FreeMagma.lift v u₂) (FreeMagma.lift v w₂)).1

/-- Over any nontrivial commutative ring `R`, the Heisenberg algebra is not 1-step nilpotent
(not abelian) and is not isomorphic to the zero algebra `0 : AlgStruct R 3`. -/
theorem heisenbergStruct_not_mem_nilpotent_one (R : Type*) [CommRing R] [Nontrivial R] :
    heisenbergStruct R ∉ varietyOfIdentities 3 (nilpotentIdentities R 1) ∧
      ¬ Isomorphic (heisenbergStruct R) (0 : AlgStruct R 3) := by
  have hprod : (heisenbergStruct R).basisElem 0 * (heisenbergStruct R).basisElem 1 ≠ 0 := by
    intro h0; have h2 := congrArg (fun x : (heisenbergStruct R).Alg ↦ x.val 2) h0
    change ((heisenbergStruct R).toBilinMap (Pi.single 0 1) (Pi.single 1 1)) 2 = 0 at h2
    rw [AlgStruct.toBilinMap_single_single] at h2
    simp [heisenbergStruct, AlgStruct.mkSkewSymmetric] at h2
  refine ⟨fun hmem ↦ hprod ?_, fun hiso ↦ ?_⟩
  · rw [mem_varietyOfIdentities_iff, satisfiesIdentities_nilpotentIdentities_iff] at hmem
    simpa [map_mul] using hmem (FreeMagma.of (0 : Fin 2) * FreeMagma.of (1 : Fin 2)) rfl
      ![(heisenbergStruct R).basisElem 0, (heisenbergStruct R).basisElem 1]
  · rcases isomorphic_iff_nonempty_algEquiv.mp hiso with ⟨e⟩
    apply hprod; apply e.injective; rw [map_mul, map_zero]
    ext k; simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]

/-- Over an infinite field `K`, the singleton `{0}` is Zariski-closed while its complement
`{c | c ≠ 0}` is not Zariski-closed in `AlgStruct K 1`. -/
theorem zariskiClosed_witness_one {K : Type*} [Field K] [Infinite K] :
    IsZariskiClosed ({(0 : AlgStruct K 1)} : Set (AlgStruct K 1)) ∧
      ¬ IsZariskiClosed ({c : AlgStruct K 1 | c ≠ 0}) := by
  refine ⟨?_, fun hcl ↦ ?_⟩
  · refine isZariskiClosed_iff_exists_ideal.mpr ⟨Ideal.span {MvPolynomial.X (0, 0, 0)}, ?_⟩
    rw [MvPolynomial.zeroLocus_span]; ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_X]
    refine ⟨fun hc ↦ funext fun ⟨i, j, k⟩ ↦ ?_, fun hc ↦ hc ▸ rfl⟩
    fin_cases i; fin_cases j; fin_cases k; exact hc
  · have h0 : (0 : AlgStruct K 1) ∈ MvPolynomial.zariskiClosure K {c : AlgStruct K 1 | c ≠ 0} := by
      rw [MvPolynomial.zariskiClosure_apply]
      refine MvPolynomial.mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem
        (v := (fun _ ↦ 1 : AlgStruct K 1)) fun t ht hEq ↦ ?_
      have := congrFun hEq (0, 0, 0); simp [ht] at this
    rw [hcl.closure_eq] at h0; exact h0 rfl
end Witnesses
end Identities
end AlgebraVariety

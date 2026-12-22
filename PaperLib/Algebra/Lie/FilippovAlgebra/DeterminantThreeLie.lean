module

public import PaperLib.Algebra.Lie.FilippovAlgebra.TraceExtension
public import PaperLib.Algebra.Lie.NambuPoisson.Examples
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Determinant Three-Lie Algebras on Commutative Associative Algebras

Three classical families of `3`-Lie (ternary Filippov) algebras on a commutative associative
`R`-algebra `A`, expressed uniformly via the `3 × 3` linear-row determinant alternating map
`threeRowDetBracket φ₀ φ₁ φ₂`:

1. **Trace–derivation `3`-Lie algebras**: any `R`-derivation `D : Derivation R A A` defines a
   Witt-type Lie bracket `derivationLieBracket D x y = D x * y - D y * x` (`DerivationLieAlgebra`);
   any `D`-symmetric trace `f : A →ₗ[R] R` satisfying `f (D x * y) = f (x * D y)` annihilates this
   Lie bracket and trace-extends it to `traceDerivationBracket D f = det[f; D; id]`
   (`TraceDerivationThreeLie`).
2. **Wronskian two-derivation `3`-Lie algebras**: two commuting derivations `D₁, D₂` equip `A` with
   the `3`-Lie bracket `wronskianThreeLieBracket D₁ D₂ = det[id; D₁; D₂]` (`WronskianThreeLie`).
3. **Jacobian three-derivation `3`-Lie algebras**: three pairwise commuting derivations
   `D₁, D₂, D₃` (`Derivation.IsPairwiseCommuting3 D₁ D₂ D₃`) equip the canonical carrier
   `NambuJacobian D₁ D₂ D₃` with the Nambu–Poisson `3`-Lie bracket
   `jacobianThreeLieBracket D₁ D₂ D₃ = det[D₁; D₂; D₃]` (`NambuJacobian.instFilippovAlgebra`).

## Main declarations
- `Algebra.FilippovAlgebra.threeRowDetBracket`,
  `Algebra.FilippovAlgebra.threeRowDetBracket_apply`,
  `Algebra.FilippovAlgebra.threeRowDetBracket_apply_expanded`,
  `Algebra.FilippovAlgebra.threeRowDetBracket_triple`
- `Algebra.FilippovAlgebra.derivationLieBracket`,
  `Algebra.FilippovAlgebra.DerivationLieAlgebra`, `Algebra.FilippovAlgebra.IsDerivationTrace`,
  `Algebra.FilippovAlgebra.traceDerivationBracket`,
  `Algebra.FilippovAlgebra.traceDerivationBracket_filippov`,
  `Algebra.FilippovAlgebra.TraceDerivationThreeLie`
- `Algebra.FilippovAlgebra.wronskianThreeLieBracket`,
  `Algebra.FilippovAlgebra.wronskianThreeLieBracket_filippov`,
  `Algebra.FilippovAlgebra.WronskianThreeLie`
- `Algebra.FilippovAlgebra.isPairwiseCommuting3_of_commute`,
  `Algebra.FilippovAlgebra.jacobianThreeLieBracket`,
  `Algebra.FilippovAlgebra.jacobianThreeLieBracket_apply_eq_nambuBracket`,
  `Algebra.FilippovAlgebra.jacobianThreeLieBracket_filippov`,
  `NambuJacobian.instFilippovAlgebra`, `NambuJacobian.toVal_filippovBracket`
- `Algebra.FilippovAlgebra.eulerDerivation`,
  `Algebra.FilippovAlgebra.exists_traceDerivation_poly_ne_zero`,
  `Algebra.FilippovAlgebra.commute_pderiv_toLinearMap`,
  `Algebra.FilippovAlgebra.exists_wronskian_mvPoly_ne_zero`,
  `Algebra.FilippovAlgebra.exists_jacobian_mvPoly_ne_zero`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Algebra.FilippovAlgebra

/-! ### 1. General `3 × 3` Linear-Row Determinant Alternating Map -/

section ThreeRowDet
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Alternating `R`-trilinear map sending `x : Fin 3 → A` to the `3 × 3` determinant with rows
`φ₀ ∘ x`, `φ₁ ∘ x`, and `φ₂ ∘ x`. -/
def threeRowDetBracket (φ₀ φ₁ φ₂ : A →ₗ[R] A) : A [⋀^Fin 3]→ₗ[R] A where
  toMultilinearMap :=
    ((Matrix.detRowAlternating : (Fin 3 → A) [⋀^Fin 3]→ₗ[A] A).toMultilinearMap.restrictScalars
      R).compLinearMap fun _ ↦ LinearMap.pi ![φ₀, φ₁, φ₂]
  map_eq_zero_of_eq' x i j hx hij := by
    change Matrix.det (Matrix.of fun s r ↦ (![φ₀, φ₁, φ₂] r) (x s)) = 0
    exact Matrix.det_zero_of_row_eq hij (by ext r; simp [hx])

/-- Definitional characterization of `FilippovAlgebra.threeRowDetBracket`. -/
theorem threeRowDetBracket_def (φ₀ φ₁ φ₂ : A →ₗ[R] A) :
    (threeRowDetBracket φ₀ φ₁ φ₂).toMultilinearMap =
      ((Matrix.detRowAlternating : (Fin 3 → A) [⋀^Fin 3]→ₗ[A] A).toMultilinearMap.restrictScalars
        R).compLinearMap fun _ ↦ LinearMap.pi ![φ₀, φ₁, φ₂] := by rfl

@[simp, grind =]
theorem threeRowDetBracket_apply (φ₀ φ₁ φ₂ : A →ₗ[R] A) (x : Fin 3 → A) :
    threeRowDetBracket φ₀ φ₁ φ₂ x = Matrix.det (Matrix.of ![φ₀ ∘ x, φ₁ ∘ x, φ₂ ∘ x]) := by
  change Matrix.det (Matrix.of fun s r ↦ (![φ₀, φ₁, φ₂] r) (x s)) = _
  rw [← Matrix.det_transpose]
  congr 1
  ext r s
  fin_cases r <;> rfl

/-- Cofactor expansion of `threeRowDetBracket φ₀ φ₁ φ₂ x` along the first row. -/
theorem threeRowDetBracket_apply_expanded (φ₀ φ₁ φ₂ : A →ₗ[R] A) (x : Fin 3 → A) :
    threeRowDetBracket φ₀ φ₁ φ₂ x =
      φ₀ (x 0) * (φ₁ (x 1) * φ₂ (x 2) - φ₁ (x 2) * φ₂ (x 1)) -
        φ₀ (x 1) * (φ₁ (x 0) * φ₂ (x 2) - φ₁ (x 2) * φ₂ (x 0)) +
        φ₀ (x 2) * (φ₁ (x 0) * φ₂ (x 1) - φ₁ (x 1) * φ₂ (x 0)) := by
  rw [threeRowDetBracket_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp_apply]
  ring

/-- Cofactor expansion of `threeRowDetBracket φ₀ φ₁ φ₂` on an explicit triple `![x, y, z]`. -/
theorem threeRowDetBracket_triple (φ₀ φ₁ φ₂ : A →ₗ[R] A) (x y z : A) :
    threeRowDetBracket φ₀ φ₁ φ₂ ![x, y, z] =
      φ₀ x * (φ₁ y * φ₂ z - φ₁ z * φ₂ y) -
        φ₀ y * (φ₁ x * φ₂ z - φ₁ z * φ₂ x) +
        φ₀ z * (φ₁ x * φ₂ y - φ₁ y * φ₂ x) := by
  simpa using threeRowDetBracket_apply_expanded φ₀ φ₁ φ₂ ![x, y, z]

end ThreeRowDet

/-! ### 2. Witt-Type Derivation Lie Algebra and Trace–Derivation `3`-Lie Algebra -/

section DerivationLieBracket
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Witt-type Lie bracket `[x, y]_D := D x * y - D y * x` associated to `D : Derivation R A A`. -/
def derivationLieBracket (D : Derivation R A A) (x y : A) : A :=
  D x * y - D y * x

/-- Unapplied unfolding of `FilippovAlgebra.derivationLieBracket`. -/
theorem derivationLieBracket_def (D : Derivation R A A) :
    derivationLieBracket D = fun x y ↦ D x * y - D y * x := by rfl

@[simp, grind =]
theorem derivationLieBracket_apply (D : Derivation R A A) (x y : A) :
    derivationLieBracket D x y = D x * y - D y * x := by rfl

end DerivationLieBracket

/-- Wrapper equipping a commutative `R`-algebra `A` with the Witt-type `LieRing`, `LieAlgebra R`,
and binary `FilippovAlgebra R 2` structures induced by `D : Derivation R A A`. -/
structure DerivationLieAlgebra (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) where
  /-- Wrap an element of `A` in `DerivationLieAlgebra R A D`. -/
  ofAlgebra ::
  /-- Underlying element of `A`. -/
  val : A

namespace DerivationLieAlgebra
section Structure
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

@[ext]
theorem ext {a b : DerivationLieAlgebra R A D} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `DerivationLieAlgebra R A D`. -/
instance : AddCommGroup (DerivationLieAlgebra R A D) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `DerivationLieAlgebra R A D`. -/
instance : Module R (DerivationLieAlgebra R A D) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp] theorem val_zero : (0 : DerivationLieAlgebra R A D).val = 0 := by rfl

@[simp] theorem val_add (a b : DerivationLieAlgebra R A D) : (a + b).val = a.val + b.val := by rfl

@[simp] theorem val_neg (a : DerivationLieAlgebra R A D) : (-a).val = -a.val := by rfl

@[simp] theorem val_sub (a b : DerivationLieAlgebra R A D) : (a - b).val = a.val - b.val := by rfl

@[simp] theorem val_smul (c : R) (a : DerivationLieAlgebra R A D) : (c • a).val = c • a.val := by
  rfl

variable (R A D) in
/-- Canonical `R`-linear equivalence identifying `A` with `DerivationLieAlgebra R A D`. -/
def linearEquiv : A ≃ₗ[R] DerivationLieAlgebra R A D :=
  { toFun := ofAlgebra, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : A) : linearEquiv R A D x = ⟨x⟩ := by rfl

@[simp]
theorem linearEquiv_symm_apply (x : DerivationLieAlgebra R A D) :
    (linearEquiv R A D).symm x = x.val := by rfl

/-- Lie bracket `⁅x, y⁆ = ⟨D x.val * y.val - D y.val * x.val⟩` on `DerivationLieAlgebra R A D`. -/
instance : Bracket (DerivationLieAlgebra R A D) (DerivationLieAlgebra R A D) :=
  ⟨fun x y ↦ ⟨derivationLieBracket D x.val y.val⟩⟩

@[simp, grind =]
theorem val_lie (x y : DerivationLieAlgebra R A D) :
    ⁅x, y⁆.val = derivationLieBracket D x.val y.val := by rfl

/-- Witt-type `LieRing` instance on `DerivationLieAlgebra R A D`. -/
instance instLieRing : LieRing (DerivationLieAlgebra R A D) where
  add_lie x y z := ext <| by
    simp only [val_lie, val_add, derivationLieBracket_apply, map_add]
    ring
  lie_add x y z := ext <| by
    simp only [val_lie, val_add, derivationLieBracket_apply, map_add]
    ring
  lie_self x := ext <| by
    simp [derivationLieBracket_apply]
  leibniz_lie x y z := ext <| by
    simp only [val_lie, val_add, derivationLieBracket_apply, map_sub, Derivation.leibniz,
      smul_eq_mul]
    ring

/-- Witt-type `LieAlgebra R` instance on `DerivationLieAlgebra R A D`. -/
instance instLieAlgebra : LieAlgebra R (DerivationLieAlgebra R A D) where
  lie_smul c x y := ext <| by
    simp [derivationLieBracket_apply, smul_sub]

/-- Binary `FilippovAlgebra R 2` instance on `DerivationLieAlgebra R A D`. -/
instance instFilippovAlgebra : FilippovAlgebra R 2 (DerivationLieAlgebra R A D) :=
  ofLieAlgebra R (DerivationLieAlgebra R A D)

@[simp, grind =]
theorem val_bracket (v : Fin 2 → DerivationLieAlgebra R A D) :
    (bracket R v).val = derivationLieBracket D (v 0).val (v 1).val := by rfl

end Structure
end DerivationLieAlgebra

section TraceDerivationTheorems
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An `R`-linear form `f : A →ₗ[R] R` is a `D`-symmetric trace if `f (D x * y) = f (x * D y)` for
all `x, y : A`. -/
def IsDerivationTrace (D : Derivation R A A) (f : A →ₗ[R] R) : Prop :=
  ∀ x y : A, f (D x * y) = f (x * D y)

/-- Definitional unfolding of `FilippovAlgebra.IsDerivationTrace`. -/
theorem isDerivationTrace_def (D : Derivation R A A) (f : A →ₗ[R] R) :
    IsDerivationTrace D f = ∀ x y : A, f (D x * y) = f (x * D y) := by rfl

/-- Characterization of `IsDerivationTrace` as a `D`-symmetry identity. -/
theorem isDerivationTrace_iff {D : Derivation R A A} {f : A →ₗ[R] R} :
    IsDerivationTrace D f ↔ ∀ x y : A, f (D x * y) = f (x * D y) := Iff.rfl

/-- Every `D`-symmetric trace `f` annihilates `derivationLieBracket D`. -/
theorem IsDerivationTrace.apply_derivationLieBracket_eq_zero {D : Derivation R A A}
    {f : A →ₗ[R] R} (hf : IsDerivationTrace D f) (x y : A) :
    f (derivationLieBracket D x y) = 0 := by
  rw [derivationLieBracket_apply, map_sub, mul_comm (D y) x, hf x y, sub_self]

/-- Every `D`-symmetric trace induces a binary `IsBracketTrace` on `DerivationLieAlgebra R A D`. -/
theorem IsDerivationTrace.isBracketTrace {D : Derivation R A A} {f : A →ₗ[R] R}
    (hf : IsDerivationTrace D f) :
    IsBracketTrace R 2 (f.comp (DerivationLieAlgebra.linearEquiv R A D).symm.toLinearMap) := by
  rw [isBracketTrace_iff]
  intro v
  exact hf.apply_derivationLieBracket_eq_zero (v 0).val (v 1).val

/-- Trace–derivation `3`-ary bracket `det[f; D; id]` on `A`. -/
def traceDerivationBracket (D : Derivation R A A) (f : A →ₗ[R] R) : A [⋀^Fin 3]→ₗ[R] A :=
  threeRowDetBracket ((Algebra.linearMap R A).comp f) D.toLinearMap LinearMap.id

/-- Definitional unfolding of `FilippovAlgebra.traceDerivationBracket`. -/
theorem traceDerivationBracket_def (D : Derivation R A A) (f : A →ₗ[R] R) :
    traceDerivationBracket D f =
      threeRowDetBracket ((Algebra.linearMap R A).comp f) D.toLinearMap LinearMap.id := by rfl

/-- Explicit expansion of `traceDerivationBracket D f` on `![x, y, z]`. -/
theorem traceDerivationBracket_triple (D : Derivation R A A) (f : A →ₗ[R] R) (x y z : A) :
    traceDerivationBracket D f ![x, y, z] =
      f x • (D y * z - D z * y) - f y • (D x * z - D z * x) + f z • (D x * y - D y * x) := by
  rw [traceDerivationBracket_def, threeRowDetBracket_triple]
  simp [Algebra.smul_def]

/-- `traceDerivationBracket D f` coincides with the `TraceExtension` of `DerivationLieAlgebra R A D`
by `f`. -/
theorem traceDerivationBracket_eq_traceExtension (D : Derivation R A A) (f : A →ₗ[R] R)
    (u : Fin 3 → A) :
    traceDerivationBracket D f u =
      (traceExtensionBracket R 2
        (f.comp (DerivationLieAlgebra.linearEquiv R A D).symm.toLinearMap)
        (DerivationLieAlgebra.ofAlgebra ∘ u)).val := by
  rw [traceDerivationBracket_def, threeRowDetBracket_apply_expanded, traceExtensionBracket_apply,
    Fin.sum_univ_three]
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Derivation.coeFn_coe,
    LinearMap.id_apply, Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_one_smul, Fin.val_two, Even.neg_one_pow (by decide : Even 2), DerivationLieAlgebra.val_add,
    DerivationLieAlgebra.val_neg, DerivationLieAlgebra.val_smul, LinearEquiv.coe_toLinearMap,
    DerivationLieAlgebra.linearEquiv_symm_apply, Function.comp_apply,
    DerivationLieAlgebra.val_bracket, Fin.removeNth, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
    derivationLieBracket_apply, Algebra.smul_def]
  norm_num
  ring

/-- If `f` is a `D`-symmetric trace, `traceDerivationBracket D f` satisfies the `3`-ary Filippov
identity. -/
theorem traceDerivationBracket_filippov {D : Derivation R A A} {f : A →ₗ[R] R}
    (hf : IsDerivationTrace D f) (x y : Fin 3 → A) (k : Fin 3) :
    traceDerivationBracket D f (Function.update x k (traceDerivationBracket D f y)) =
      ∑ i : Fin 3, traceDerivationBracket D f
        (Function.update y i (traceDerivationBracket D f (Function.update x k (y i)))) := by
  have hupd (z : Fin 3 → A) (r : Fin 3) (w : DerivationLieAlgebra R A D) :
      (DerivationLieAlgebra.ofAlgebra (R := R) (D := D) ∘ Function.update z r w.val) =
        Function.update (DerivationLieAlgebra.ofAlgebra ∘ z) r w := by
    ext j; rcases eq_or_ne j r with rfl | hjr <;> simp [*]
  have hfil := congrArg DerivationLieAlgebra.val
    (traceExtensionBracket_filippov hf.isBracketTrace
      (DerivationLieAlgebra.ofAlgebra ∘ x) (DerivationLieAlgebra.ofAlgebra ∘ y) k)
  have hsum_val (g : Fin 3 → DerivationLieAlgebra R A D) :
      (∑ i : Fin 3, g i).val = ∑ i : Fin 3, (g i).val :=
    map_sum (DerivationLieAlgebra.linearEquiv R A D).symm.toLinearMap g Finset.univ
  rw [hsum_val] at hfil
  rw [traceDerivationBracket_eq_traceExtension D f (Function.update x k _),
    traceDerivationBracket_eq_traceExtension D f y, hupd, hfil]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxy : (DerivationLieAlgebra.ofAlgebra (R := R) (D := D) ∘ Function.update x k (y i)) =
      Function.update (DerivationLieAlgebra.ofAlgebra ∘ x) k
        ((DerivationLieAlgebra.ofAlgebra ∘ y) i) := by
    ext j; rcases eq_or_ne j k with rfl | hjk <;> simp [*]
  rw [traceDerivationBracket_eq_traceExtension D f (Function.update y i _),
    traceDerivationBracket_eq_traceExtension D f (Function.update x k (y i)), hupd, hxy]

/-- Explicit `3`-ary `FilippovAlgebra` structure on `A` from a derivation `D` and `D`-symmetric
trace `f`. -/
@[instance_reducible]
def traceDerivationFilippovAlgebra {D : Derivation R A A} {f : A →ₗ[R] R}
    (hf : IsDerivationTrace D f) : FilippovAlgebra R 3 A where
  bracket := traceDerivationBracket D f
  filippov_top := traceDerivationBracket_filippov hf

end TraceDerivationTheorems

/-- Wrapper equipping `A` with the trace–derivation `3`-Lie algebra structure `det[f; D; id]`. -/
structure TraceDerivationThreeLie (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (f : A →ₗ[R] R) where
  /-- Wrap an element of `A` in `TraceDerivationThreeLie R A D f`. -/
  ofAlgebra ::
  /-- Underlying element of `A`. -/
  val : A

namespace TraceDerivationThreeLie
section Structure
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {D : Derivation R A A} {f : A →ₗ[R] R}

@[ext]
theorem ext {a b : TraceDerivationThreeLie R A D f} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `TraceDerivationThreeLie R A D f`. -/
instance : AddCommGroup (TraceDerivationThreeLie R A D f) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `TraceDerivationThreeLie R A D f`. -/
instance : Module R (TraceDerivationThreeLie R A D f) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp]
theorem val_zero : (0 : TraceDerivationThreeLie R A D f).val = 0 := by rfl

@[simp]
theorem val_add (a b : TraceDerivationThreeLie R A D f) : (a + b).val = a.val + b.val := by rfl

@[simp]
theorem val_neg (a : TraceDerivationThreeLie R A D f) : (-a).val = -a.val := by rfl

@[simp]
theorem val_sub (a b : TraceDerivationThreeLie R A D f) : (a - b).val = a.val - b.val := by rfl

@[simp]
theorem val_smul (c : R) (a : TraceDerivationThreeLie R A D f) :
    (c • a).val = c • a.val := by rfl

variable (R A D f) in
/-- Canonical `R`-linear equivalence identifying `A` with `TraceDerivationThreeLie R A D f`. -/
def linearEquiv : A ≃ₗ[R] TraceDerivationThreeLie R A D f :=
  { toFun := ofAlgebra, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : A) : linearEquiv R A D f x = ⟨x⟩ := by rfl

@[simp]
theorem linearEquiv_symm_apply (x : TraceDerivationThreeLie R A D f) :
    (linearEquiv R A D f).symm x = x.val := by rfl

variable (D f) in
/-- `FilippovAlgebra R 3` instance on `TraceDerivationThreeLie R A D f`. -/
instance instFilippovAlgebra [hf : Fact (IsDerivationTrace D f)] :
    FilippovAlgebra R 3 (TraceDerivationThreeLie R A D f) :=
  @ofLinearEquiv R 3 A (TraceDerivationThreeLie R A D f) _ _ _
    (traceDerivationFilippovAlgebra hf.out) _ _ (linearEquiv R A D f)

variable (D f) in
@[simp, grind =]
theorem val_bracket [Fact (IsDerivationTrace D f)]
    (x : Fin 3 → TraceDerivationThreeLie R A D f) :
    (bracket R x).val = traceDerivationBracket D f (val ∘ x) := by rfl

end Structure
end TraceDerivationThreeLie

/-! ### 3. Wronskian Two-Derivation `3`-Lie Algebra -/

section WronskianTheorems
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Wronskian `3`-ary determinant bracket `det[id; D₁; D₂]` associated to two derivations
`D₁, D₂ : Derivation R A A`. -/
def wronskianThreeLieBracket (D₁ D₂ : Derivation R A A) : A [⋀^Fin 3]→ₗ[R] A :=
  threeRowDetBracket LinearMap.id D₁.toLinearMap D₂.toLinearMap

/-- Definitional unfolding of `FilippovAlgebra.wronskianThreeLieBracket`. -/
theorem wronskianThreeLieBracket_def (D₁ D₂ : Derivation R A A) :
    wronskianThreeLieBracket D₁ D₂ =
      threeRowDetBracket LinearMap.id D₁.toLinearMap D₂.toLinearMap := by rfl

/-- Explicit expansion of `wronskianThreeLieBracket D₁ D₂` on `![x, y, z]`. -/
theorem wronskianThreeLieBracket_triple (D₁ D₂ : Derivation R A A) (x y z : A) :
    wronskianThreeLieBracket D₁ D₂ ![x, y, z] =
      x * (D₁ y * D₂ z - D₁ z * D₂ y) -
        y * (D₁ x * D₂ z - D₁ z * D₂ x) +
        z * (D₁ x * D₂ y - D₁ y * D₂ x) := by
  rw [wronskianThreeLieBracket_def, threeRowDetBracket_triple]
  rfl

/-- If `D₁` and `D₂` commute (`Commute D₁.toLinearMap D₂.toLinearMap`), then
`wronskianThreeLieBracket D₁ D₂` satisfies the `3`-ary Filippov identity. -/
theorem wronskianThreeLieBracket_filippov {D₁ D₂ : Derivation R A A}
    (hcomm : Commute D₁.toLinearMap D₂.toLinearMap) (x y : Fin 3 → A) (k : Fin 3) :
    wronskianThreeLieBracket D₁ D₂ (Function.update x k (wronskianThreeLieBracket D₁ D₂ y)) =
      ∑ s : Fin 3, wronskianThreeLieBracket D₁ D₂
        (Function.update y s (wronskianThreeLieBracket D₁ D₂ (Function.update x k (y s)))) := by
  set ω := wronskianThreeLieBracket D₁ D₂ with hω_def
  suffices hsnoc : ∀ x' : Fin 2 → A, ω (Fin.snoc x' (ω y)) =
      ∑ s : Fin 3, ω (Function.update y s (ω (Fin.snoc x' (y s)))) by
    rw [← ω.smul_map_snoc_removeNth k x (ω y), hsnoc (k.removeNth x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← ω.map_update_smul, ω.smul_map_snoc_removeNth]
  intro x'
  have h21 (a : A) : D₂ (D₁ a) = D₁ (D₂ a) :=
    LinearMap.congr_fun hcomm.eq.symm a
  let C₀ : A := D₁ (x' 0) * D₂ (x' 1) - D₂ (x' 0) * D₁ (x' 1)
  let C₁ : A := x' 1 * D₂ (x' 0) - x' 0 * D₂ (x' 1)
  let C₂ : A := x' 0 * D₁ (x' 1) - x' 1 * D₁ (x' 0)
  have hΔ (z : A) : ω (Fin.snoc x' z) = C₀ * z + C₁ * D₁ z + C₂ * D₂ z := by
    rw [hω_def, wronskianThreeLieBracket_def, threeRowDetBracket_apply_expanded]
    simp only [LinearMap.id_apply, Derivation.coeFn_coe, Fin.isValue]
    have h0 : Fin.snoc (α := fun _ ↦ A) x' z 0 = x' 0 := rfl
    have h1 : Fin.snoc (α := fun _ ↦ A) x' z 1 = x' 1 := rfl
    have h2 : Fin.snoc (α := fun _ ↦ A) x' z 2 = z := rfl
    rw [h0, h1, h2]
    dsimp only [C₀, C₁, C₂]
    ring
  have hdiv : D₁ C₁ + D₂ C₂ = -(2 * C₀) := by
    dsimp only [C₀, C₁, C₂]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, h21]
    ring
  have hD₁C₁ : D₁ C₁ = -(2 * C₀) - D₂ C₂ := eq_sub_of_add_eq hdiv
  rw [Fin.sum_univ_three, hΔ (ω y)]
  simp only [hΔ (y 0), hΔ (y 1), hΔ (y 2)]
  have hexp (u : Fin 3 → A) : ω u =
      u 0 * (D₁ (u 1) * D₂ (u 2) - D₁ (u 2) * D₂ (u 1)) -
        u 1 * (D₁ (u 0) * D₂ (u 2) - D₁ (u 2) * D₂ (u 0)) +
        u 2 * (D₁ (u 0) * D₂ (u 1) - D₁ (u 1) * D₂ (u 0)) := by
    rw [hω_def, wronskianThreeLieBracket_def, threeRowDetBracket_apply_expanded]
    rfl
  rw [hexp y, hexp, hexp, hexp]
  simp only [Fin.isValue, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
    map_add, map_sub, Derivation.leibniz, smul_eq_mul, h21, hD₁C₁]
  ring

/-- Explicit Wronskian `FilippovAlgebra R 3 A` structure from commuting derivations `D₁, D₂`. -/
@[instance_reducible]
def wronskianThreeLieFilippovAlgebra {D₁ D₂ : Derivation R A A}
    (hcomm : Commute D₁.toLinearMap D₂.toLinearMap) : FilippovAlgebra R 3 A where
  bracket := wronskianThreeLieBracket D₁ D₂
  filippov_top := wronskianThreeLieBracket_filippov hcomm

end WronskianTheorems

/-- Wrapper equipping `A` with the Wronskian `3`-Lie algebra structure `det[id; D₁; D₂]`. -/
structure WronskianThreeLie (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ : Derivation R A A) where
  /-- Wrap an element of `A` in `WronskianThreeLie R A D₁ D₂`. -/
  ofAlgebra ::
  /-- Underlying element of `A`. -/
  val : A

namespace WronskianThreeLie
section Structure
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {D₁ D₂ : Derivation R A A}

@[ext]
theorem ext {a b : WronskianThreeLie R A D₁ D₂} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `WronskianThreeLie R A D₁ D₂`. -/
instance : AddCommGroup (WronskianThreeLie R A D₁ D₂) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `WronskianThreeLie R A D₁ D₂`. -/
instance : Module R (WronskianThreeLie R A D₁ D₂) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp]
theorem val_zero : (0 : WronskianThreeLie R A D₁ D₂).val = 0 := by rfl

@[simp]
theorem val_add (a b : WronskianThreeLie R A D₁ D₂) : (a + b).val = a.val + b.val := by rfl

@[simp]
theorem val_neg (a : WronskianThreeLie R A D₁ D₂) : (-a).val = -a.val := by rfl

@[simp]
theorem val_sub (a b : WronskianThreeLie R A D₁ D₂) : (a - b).val = a.val - b.val := by rfl

@[simp]
theorem val_smul (c : R) (a : WronskianThreeLie R A D₁ D₂) :
    (c • a).val = c • a.val := by rfl

variable (R A D₁ D₂) in
/-- Canonical `R`-linear equivalence identifying `A` with `WronskianThreeLie R A D₁ D₂`. -/
def linearEquiv : A ≃ₗ[R] WronskianThreeLie R A D₁ D₂ :=
  { toFun := ofAlgebra, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : A) : linearEquiv R A D₁ D₂ x = ⟨x⟩ := by rfl

@[simp]
theorem linearEquiv_symm_apply (x : WronskianThreeLie R A D₁ D₂) :
    (linearEquiv R A D₁ D₂).symm x = x.val := by rfl

variable (D₁ D₂) in
/-- `FilippovAlgebra R 3` instance on `WronskianThreeLie R A D₁ D₂`. -/
instance instFilippovAlgebra [hcomm : Fact (Commute D₁.toLinearMap D₂.toLinearMap)] :
    FilippovAlgebra R 3 (WronskianThreeLie R A D₁ D₂) :=
  @ofLinearEquiv R 3 A (WronskianThreeLie R A D₁ D₂) _ _ _
    (wronskianThreeLieFilippovAlgebra hcomm.out) _ _ (linearEquiv R A D₁ D₂)

variable (D₁ D₂) in
@[simp, grind =]
theorem val_bracket [Fact (Commute D₁.toLinearMap D₂.toLinearMap)]
    (x : Fin 3 → WronskianThreeLie R A D₁ D₂) :
    (bracket R x).val = wronskianThreeLieBracket D₁ D₂ (val ∘ x) := by rfl

end Structure
end WronskianThreeLie

/-! ### 4. Jacobian Three-Derivation `3`-Lie Algebra (`NambuJacobian` Bridge) -/

section JacobianTheorems
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Build `PaperLib.Derivation.IsPairwiseCommuting3` from `Commute` on underlying `R`-linear
maps. -/
theorem isPairwiseCommuting3_of_commute {D₁ D₂ D₃ : Derivation R A A}
    (h₁₂ : Commute D₁.toLinearMap D₂.toLinearMap)
    (h₁₃ : Commute D₁.toLinearMap D₃.toLinearMap)
    (h₂₃ : Commute D₂.toLinearMap D₃.toLinearMap) :
    PaperLib.Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ where
  comm₁₂ x := LinearMap.congr_fun h₁₂.eq x
  comm₁₃ x := LinearMap.congr_fun h₁₃.eq x
  comm₂₃ x := LinearMap.congr_fun h₂₃.eq x

/-- Nambu–Poisson Jacobian `3`-ary determinant bracket `det[D₁; D₂; D₃]` associated to three
derivations `D₁, D₂, D₃ : Derivation R A A`, bundled as an alternating `3`-linear map. -/
def jacobianThreeLieBracket (D₁ D₂ D₃ : Derivation R A A) : A [⋀^Fin 3]→ₗ[R] A :=
  threeRowDetBracket D₁.toLinearMap D₂.toLinearMap D₃.toLinearMap

/-- Definitional unfolding of `FilippovAlgebra.jacobianThreeLieBracket`. -/
theorem jacobianThreeLieBracket_def (D₁ D₂ D₃ : Derivation R A A) :
    jacobianThreeLieBracket D₁ D₂ D₃ =
      threeRowDetBracket D₁.toLinearMap D₂.toLinearMap D₃.toLinearMap := by rfl

/-- Identification of `jacobianThreeLieBracket D₁ D₂ D₃ x` with
`PaperLib.Derivation.nambuBracket`. -/
@[simp, grind =]
theorem jacobianThreeLieBracket_apply_eq_nambuBracket (D₁ D₂ D₃ : Derivation R A A)
    (x : Fin 3 → A) :
    jacobianThreeLieBracket D₁ D₂ D₃ x =
      PaperLib.Derivation.nambuBracket D₁ D₂ D₃ (x 0) (x 1) (x 2) := by
  rw [jacobianThreeLieBracket_def, threeRowDetBracket_apply_expanded,
    PaperLib.Derivation.nambuBracket_def]
  dsimp
  ring

/-- Explicit expansion of `jacobianThreeLieBracket D₁ D₂ D₃` on `![x, y, z]`. -/
theorem jacobianThreeLieBracket_triple (D₁ D₂ D₃ : Derivation R A A) (x y z : A) :
    jacobianThreeLieBracket D₁ D₂ D₃ ![x, y, z] =
      D₁ x * (D₂ y * D₃ z - D₂ z * D₃ y) -
        D₁ y * (D₂ x * D₃ z - D₂ z * D₃ x) +
        D₁ z * (D₂ x * D₃ y - D₂ y * D₃ x) := by
  rw [jacobianThreeLieBracket_def, threeRowDetBracket_triple]
  rfl

/-- If `D₁, D₂, D₃` commute pairwise, then `jacobianThreeLieBracket D₁ D₂ D₃` satisfies the
`3`-ary Filippov identity (derived directly from `PaperLib.Derivation.filippov_nambuBracket`). -/
theorem jacobianThreeLieBracket_filippov {D₁ D₂ D₃ : Derivation R A A}
    (h₁₂ : Commute D₁.toLinearMap D₂.toLinearMap)
    (h₁₃ : Commute D₁.toLinearMap D₃.toLinearMap)
    (h₂₃ : Commute D₂.toLinearMap D₃.toLinearMap)
    (x y : Fin 3 → A) (k : Fin 3) :
    jacobianThreeLieBracket D₁ D₂ D₃
        (Function.update x k (jacobianThreeLieBracket D₁ D₂ D₃ y)) =
      ∑ s : Fin 3, jacobianThreeLieBracket D₁ D₂ D₃
        (Function.update y s
          (jacobianThreeLieBracket D₁ D₂ D₃ (Function.update x k (y s)))) := by
  have _ : PaperLib.Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ :=
    isPairwiseCommuting3_of_commute h₁₂ h₁₃ h₂₃
  let ω := jacobianThreeLieBracket D₁ D₂ D₃
  have hcyc (a b c : A) :
      PaperLib.Derivation.nambuBracket D₁ D₂ D₃ c a b =
        PaperLib.Derivation.nambuBracket D₁ D₂ D₃ a b c := by
    simp only [PaperLib.Derivation.nambuBracket_def]; ring
  have hsnoc : ∀ x' : Fin 2 → A, ω (Fin.snoc x' (ω y)) =
      ∑ s : Fin 3, ω (Function.update y s (ω (Fin.snoc x' (y s)))) := by
    intro x'
    have h0 (z : A) : Fin.snoc (α := fun _ ↦ A) x' z 0 = x' 0 := rfl
    have h1 (z : A) : Fin.snoc (α := fun _ ↦ A) x' z 1 = x' 1 := rfl
    have h2 (z : A) : Fin.snoc (α := fun _ ↦ A) x' z 2 = z := rfl
    rw [Fin.sum_univ_three]
    simp only [ω, jacobianThreeLieBracket_apply_eq_nambuBracket, h0, h1, h2, Fin.isValue,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [← hcyc (x' 0) (x' 1) (PaperLib.Derivation.nambuBracket D₁ D₂ D₃ (y 0) (y 1) (y 2)),
      ← hcyc (x' 0) (x' 1) (y 0), ← hcyc (x' 0) (x' 1) (y 1), ← hcyc (x' 0) (x' 1) (y 2)]
    exact PaperLib.Derivation.filippov_nambuBracket D₁ D₂ D₃ (y 0) (y 1) (y 2) (x' 0) (x' 1)
  rw [← ω.smul_map_snoc_removeNth k x (ω y), hsnoc (k.removeNth x), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← ω.map_update_smul, ω.smul_map_snoc_removeNth]

end JacobianTheorems

end Algebra.FilippovAlgebra

namespace NambuJacobian
section FilippovBridge
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D₁ D₂ D₃ : Derivation R A A}

/-- Canonical `FilippovAlgebra R 3 (PaperLib.NambuJacobian D₁ D₂ D₃)` instance obtained by bridging
`PaperLib.NambuJacobian.instIsLie3Algebra` through `FilippovAlgebra.ofIsLie3Algebra`. -/
instance instFilippovAlgebra [PaperLib.Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] :
    Algebra.FilippovAlgebra R 3 (PaperLib.NambuJacobian D₁ D₂ D₃) :=
  Algebra.FilippovAlgebra.ofIsLie3Algebra R (PaperLib.NambuJacobian D₁ D₂ D₃)

@[simp, grind =]
theorem toVal_filippovBracket [PaperLib.Derivation.IsPairwiseCommuting3 D₁ D₂ D₃]
    (x : Fin 3 → PaperLib.NambuJacobian D₁ D₂ D₃) :
    (Algebra.FilippovAlgebra.bracket R x).toVal =
      Algebra.FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃
        (PaperLib.NambuJacobian.toVal ∘ x) := by
  rw [Algebra.FilippovAlgebra.ofIsLie3Algebra_bracket_apply, PaperLib.NambuJacobian.toVal_lie3,
    Algebra.FilippovAlgebra.jacobianThreeLieBracket_apply_eq_nambuBracket]
  rfl

/-- Evaluating the ternary Filippov bracket on `PaperLib.NambuJacobian.ofVal ∘ x` returns the
embedded `jacobianThreeLieBracket D₁ D₂ D₃ x`. -/
theorem filippovBracket_ofVal [PaperLib.Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] (x : Fin 3 → A) :
    Algebra.FilippovAlgebra.bracket R
        (fun i ↦ (PaperLib.NambuJacobian.ofVal (x i) : PaperLib.NambuJacobian D₁ D₂ D₃)) =
      PaperLib.NambuJacobian.ofVal
        (Algebra.FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ x) := by
  apply PaperLib.NambuJacobian.ext; simp

end FilippovBridge
end NambuJacobian

namespace Algebra.FilippovAlgebra

/-! ### 5. Concrete Non-Abelian Polynomial Realizations -/

section PolynomialRealizations
variable (R : Type*) [CommRing R]

/-- Euler derivation `p ↦ p' * X` on the univariate polynomial algebra `R[X]`. -/
noncomputable def eulerDerivation : Derivation R R[X] R[X] :=
  Polynomial.mkDerivation R (Polynomial.X : R[X])

/-- Definitional unfolding of `FilippovAlgebra.eulerDerivation`. -/
theorem eulerDerivation_def :
    eulerDerivation R = Polynomial.mkDerivation R (Polynomial.X : R[X]) := by rfl

@[simp, grind =]
theorem eulerDerivation_apply (p : R[X]) :
    eulerDerivation R p = Polynomial.derivative p * Polynomial.X := by
  change Polynomial.mkDerivation R (Polynomial.X : R[X]) p = _
  rw [Polynomial.mkDerivation_apply, smul_eq_mul]

/-- Extracting the constant coefficient `Polynomial.lcoeff R 0` is an `eulerDerivation R`-symmetric
trace on `R[X]`. -/
theorem isDerivationTrace_euler_lcoeff_zero :
    IsDerivationTrace (eulerDerivation R) (Polynomial.lcoeff R 0) := by
  intro p q
  have h1 : (eulerDerivation R p * q).coeff 0 = 0 := by
    rw [eulerDerivation_apply, mul_right_comm, Polynomial.coeff_mul_X_zero]
  have h2 : (p * eulerDerivation R q).coeff 0 = 0 := by
    rw [eulerDerivation_apply, ← mul_assoc, Polynomial.coeff_mul_X_zero]
  rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply, h1, h2]

/-- On `R[X]`, the trace–derivation bracket of `eulerDerivation R` and `Polynomial.lcoeff R 0` sends
`![1, X, X ^ 2]` to `-X ^ 3`. -/
theorem traceDerivationBracket_euler_apply :
    traceDerivationBracket (eulerDerivation R) (Polynomial.lcoeff R 0)
      ![1, Polynomial.X, Polynomial.X ^ 2] = -(Polynomial.X ^ 3 : R[X]) := by
  rw [traceDerivationBracket_triple]
  simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero,
    Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, zero_smul, sub_zero, add_zero,
    one_smul, eulerDerivation_apply, Polynomial.derivative_X, one_mul,
    Polynomial.derivative_X_pow, Nat.cast_ofNat, map_ofNat]
  ring

/-- Over any nontrivial commutative ring `R`, `TraceDerivationThreeLie` for `eulerDerivation R` and
`Polynomial.lcoeff R 0` is non-abelian. -/
theorem exists_traceDerivation_poly_ne_zero [Nontrivial R] :
    let _ : Fact (IsDerivationTrace (eulerDerivation R) (Polynomial.lcoeff R 0)) :=
      ⟨isDerivationTrace_euler_lcoeff_zero R⟩
    ∃ u : Fin 3 → TraceDerivationThreeLie R R[X] (eulerDerivation R) (Polynomial.lcoeff R 0),
      bracket R u ≠ 0 := by
  let _ : Fact (IsDerivationTrace (eulerDerivation R) (Polynomial.lcoeff R 0)) :=
    ⟨isDerivationTrace_euler_lcoeff_zero R⟩
  refine ⟨fun s ↦ ⟨(![1, Polynomial.X, Polynomial.X ^ 2] : Fin 3 → R[X]) s⟩, fun h ↦ ?_⟩
  have hval : traceDerivationBracket (eulerDerivation R) (Polynomial.lcoeff R 0)
      ![1, Polynomial.X, Polynomial.X ^ 2] = 0 := congrArg TraceDerivationThreeLie.val h
  rw [traceDerivationBracket_euler_apply R, neg_eq_zero] at hval
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 3) hval
  simp [Polynomial.coeff_X_pow] at hcoeff

/-- Partial derivations `MvPolynomial.pderiv i` and `MvPolynomial.pderiv j` commute as `R`-linear
endomorphisms on `MvPolynomial σ R`. -/
theorem commute_pderiv_toLinearMap {σ : Type*} (i j : σ) :
    Commute (MvPolynomial.pderiv (R := R) i).toLinearMap
      (MvPolynomial.pderiv (R := R) j).toLinearMap :=
  LinearMap.ext fun p ↦ MvPolynomial.pderiv_comm i j p

/-- On `MvPolynomial (Fin 2) R`, the Wronskian `3`-Lie bracket of `pderiv 0` and `pderiv 1` sends
`![1, X 0, X 1]` to `1`. -/
theorem wronskianThreeLieBracket_pderiv_apply :
    wronskianThreeLieBracket (MvPolynomial.pderiv (R := R) (0 : Fin 2))
      (MvPolynomial.pderiv (R := R) (1 : Fin 2))
      ![1, MvPolynomial.X 0, MvPolynomial.X 1] = 1 := by
  rw [wronskianThreeLieBracket_triple]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [MvPolynomial.pderiv_X_of_ne h01, MvPolynomial.pderiv_X_of_ne h01.symm]

/-- Over any nontrivial commutative ring `R`, the Wronskian `3`-Lie algebra on
`MvPolynomial (Fin 2) R` is non-abelian. -/
theorem exists_wronskian_mvPoly_ne_zero [Nontrivial R] :
    let _ : Fact (Commute (MvPolynomial.pderiv (R := R) (0 : Fin 2)).toLinearMap
      (MvPolynomial.pderiv (R := R) (1 : Fin 2)).toLinearMap) :=
      ⟨commute_pderiv_toLinearMap R 0 1⟩
    ∃ u : Fin 3 → WronskianThreeLie R (MvPolynomial (Fin 2) R)
      (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1), bracket R u ≠ 0 := by
  let _ : Fact (Commute (MvPolynomial.pderiv (R := R) (0 : Fin 2)).toLinearMap
    (MvPolynomial.pderiv (R := R) (1 : Fin 2)).toLinearMap) :=
    ⟨commute_pderiv_toLinearMap R 0 1⟩
  refine ⟨fun s ↦ ⟨(![1, MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 3 → MvPolynomial (Fin 2) R) s⟩, fun h ↦ ?_⟩
  have hval : wronskianThreeLieBracket (MvPolynomial.pderiv (R := R) (0 : Fin 2))
      (MvPolynomial.pderiv (R := R) (1 : Fin 2))
      ![1, MvPolynomial.X 0, MvPolynomial.X 1] = 0 := congrArg WronskianThreeLie.val h
  rw [wronskianThreeLieBracket_pderiv_apply R] at hval
  exact one_ne_zero hval

/-- On `MvPolynomial (Fin 3) R`, the Nambu–Poisson Jacobian `3`-Lie bracket of `pderiv 0`,
`pderiv 1`, `pderiv 2` sends `![X 0, X 1, X 2]` to `1`, proved directly from
`MvPolyNambu3.lie3_X0_X1_X2`. -/
theorem jacobianThreeLieBracket_pderiv_apply :
    jacobianThreeLieBracket (MvPolynomial.pderiv (R := R) (0 : Fin 3))
      (MvPolynomial.pderiv (R := R) (1 : Fin 3))
      (MvPolynomial.pderiv (R := R) (2 : Fin 3))
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] = 1 := by
  rw [jacobianThreeLieBracket_apply_eq_nambuBracket]
  have h := congrArg PaperLib.NambuJacobian.toVal (PaperLib.MvPolyNambu3.lie3_X0_X1_X2 (R := R))
  simpa using h

/-- Over any nontrivial commutative ring `R`, the Nambu–Poisson Jacobian `3`-Lie algebra
`PaperLib.MvPolyNambu3 R` is non-abelian as a `FilippovAlgebra R 3`. -/
theorem exists_jacobian_mvPoly_ne_zero [Nontrivial R] :
    ∃ u : Fin 3 → PaperLib.MvPolyNambu3 R, bracket R u ≠ 0 := by
  refine ⟨fun s ↦ PaperLib.NambuJacobian.ofVal
      (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] s),
    fun h ↦ PaperLib.MvPolyNambu3.not_isLie3Abelian R ?_⟩
  have hval : (1 : PaperLib.MvPolyNambu3 R) = 0 := by
    have h2 : bracket R (fun s ↦ PaperLib.NambuJacobian.ofVal
        (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] s) :
          Fin 3 → PaperLib.MvPolyNambu3 R) =
        PaperLib.NambuJacobian.ofVal (jacobianThreeLieBracket (MvPolynomial.pderiv (R := R) 0)
          (MvPolynomial.pderiv 1) (MvPolynomial.pderiv 2)
          ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]) :=
      NambuJacobian.filippovBracket_ofVal _
    rw [h, jacobianThreeLieBracket_pderiv_apply, PaperLib.NambuJacobian.ofVal_one] at h2
    exact h2.symm
  exact False.elim (one_ne_zero hval)

end PolynomialRealizations

end Algebra.FilippovAlgebra

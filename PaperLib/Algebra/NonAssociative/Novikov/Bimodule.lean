module

public import PaperLib.Algebra.NonAssoc.Novikov

/-!
# Novikov Bimodules, Semidirect Products, Dual Representations, and O-Operators

Representation-theoretic and operator-theoretic foundations of left Novikov rings and `R`-algebras
over arbitrary commutative rings:

1. **Triviality, multiplicative Novikov predicates, and symmetrized multiplication**
   (`LeftNovikovRing.IsTrivial`, `LeftNovikovRing.IsLeftNovikovMul`, `LeftNovikovRing.symmMul`,
   `LeftNovikovAlgebra.mulLeft`, `LeftNovikovAlgebra.mulRight`, `LeftNovikovAlgebra.mulSymm`):
   proposition-level left Novikov characterization on `NonUnitalNonAssocRing`, promotion to
   `LeftNovikovRing` and `LeftNovikovAlgebra`, and `a ⋆ b = a * b + b * a` with its Novikov shift
   and commutator identities.
2. **Osborn Novikov bimodules and homomorphisms** (`LeftNovikovAlgebra.IsBimodule`,
   `LeftNovikovAlgebra.IsBimoduleHom`): linear representations `(l_A, r_A)` of `A` on an `R`-module
   `V`, summed action identities for `l_A + r_A`, the regular bimodule `(L_A, R_A)`, and
   equivariant linear maps.
3. **`A`-bimodule Novikov algebras and semidirect products**
   (`LeftNovikovAlgebra.IsBimoduleAlgebra`, `LeftNovikovAlgebra.SemidirectAlg`,
   `LeftNovikovAlgebra.BimoduleSemidirect`): compatible Novikov actions on `M`, separate data-only
   carriers `A ⋉ M` and `A ⋉ V` (without `[Mul V]`), and Hong's semidirect product equivalences.
4. **Dual representations and coadjoint semidirect products** (`LeftNovikovAlgebra.dualRep`,
   `LeftNovikovAlgebra.instIsBimoduleDual`, `LeftNovikovAlgebra.DualBimoduleSemidirect`,
   `LeftNovikovAlgebra.CoadjointSemidirect`): contragredient action `(φ^*(a) f)(v) = -f(φ(a) v)` on
   `Module.Dual R V`, the Hong–Bai–Guo dual bimodule `(V^*, l_A^* + r_A^*, -r_A^*)`, coadjoint
   specialization `(A^*, L_{A, ⋆}^*, -R_A^*)`, and contravariant transpose functoriality.
5. **Weighted $\mathcal{O}$-operators, Rota–Baxter operators, normalization, graphs, and descendant
   algebras** (`LeftNovikovAlgebra.IsOOperator`, `LeftNovikovAlgebra.IsBimoduleOOperator`,
   `LeftNovikovAlgebra.IsRotaBaxterOperator`, `LeftNovikovAlgebra.ScaledMul`,
   `LeftNovikovAlgebra.scaledAction`, `LeftNovikovAlgebra.OOperatorDescendant`): relative
   Rota–Baxter operators of weight `lam`, unit-weight normalization, graph subalgebras, and
   descendant left Novikov algebras.

## Main declarations

- `LeftNovikovRing.IsTrivial`, `LeftNovikovRing.IsLeftNovikovMul`,
  `LeftNovikovRing.IsLeftNovikovMul.toLeftNovikovRing`,
  `LeftNovikovRing.IsLeftNovikovMul.toLeftNovikovAlgebra`, `LeftNovikovRing.symmMul`,
  `LeftNovikovRing.symmMul_mul_left`, `LeftNovikovRing.symmMul_right_comm_sub`,
  `LeftNovikovRing.symmMul_mul_sub`.
- `LeftNovikovAlgebra.mulLeft`, `LeftNovikovAlgebra.mulRight`, `LeftNovikovAlgebra.mulSymm`,
  `LeftNovikovAlgebra.IsBimodule`, `LeftNovikovAlgebra.instIsBimoduleMulLeftMulRight`,
  `LeftNovikovAlgebra.IsBimodule.add_action_mul`,
  `LeftNovikovAlgebra.IsBimodule.add_action_comm_mul`, `LeftNovikovAlgebra.IsBimoduleHom`,
  `LeftNovikovAlgebra.IsBimoduleAlgebra`, `LeftNovikovAlgebra.instIsBimoduleAlgebraSelf`,
  `LeftNovikovAlgebra.IsBimodule.isBimoduleAlgebra_of_isTrivial`.
- `LeftNovikovAlgebra.SemidirectAlg`,
  `LeftNovikovAlgebra.isBimoduleAlgebra_iff_isLeftNovikovMul_semidirectAlg`,
  `LeftNovikovAlgebra.BimoduleSemidirect`,
  `LeftNovikovAlgebra.isBimodule_iff_isLeftNovikovMul_bimoduleSemidirect`.
- `LeftNovikovAlgebra.dualRep`, `LeftNovikovAlgebra.instIsBimoduleDual`,
  `LeftNovikovAlgebra.instIsBimoduleDualAdd`, `LeftNovikovAlgebra.instIsBimoduleCoadjoint`,
  `LeftNovikovAlgebra.IsBimoduleHom.dualMap`, `LeftNovikovAlgebra.DualBimoduleSemidirect`,
  `LeftNovikovAlgebra.CoadjointSemidirect`.
- `LeftNovikovAlgebra.IsOOperator`, `LeftNovikovAlgebra.IsBimoduleOOperator`,
  `LeftNovikovAlgebra.IsRotaBaxterOperator`, `LeftNovikovAlgebra.ScaledMul`,
  `LeftNovikovAlgebra.scaledAction`, `LeftNovikovAlgebra.isOOperator_units_iff`,
  `LeftNovikovAlgebra.isOOperator_ne_zero_iff`, `LeftNovikovAlgebra.isOOperator_iff_scaledMul`,
  `LeftNovikovAlgebra.oOperatorGraphMap`, `LeftNovikovAlgebra.IsOOperator.graphSubalgebra`,
  `LeftNovikovAlgebra.OOperatorDescendant`.

## References

* Jianfeng Yu, Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations
  and post-Novikov algebras*, arXiv:2505.20735 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Trivial multiplication, multiplicative Novikov predicate, and symmetrized product -/

namespace LeftNovikovRing

/-- A multiplication on `A` is *trivial* if every binary product vanishes (`∀ a b, a * b = 0`). -/
def IsTrivial (A : Type*) [Mul A] [Zero A] : Prop := ∀ a b : A, a * b = 0
/-- Definitional unfolding of `LeftNovikovRing.IsTrivial`. -/
theorem isTrivial_def (A : Type*) [Mul A] [Zero A] : IsTrivial A = ∀ a b : A, a * b = 0 := rfl
@[simp, grind =] theorem isTrivial_iff {A : Type*} [Mul A] [Zero A] :
    IsTrivial A ↔ ∀ a b : A, a * b = 0 := Iff.rfl

section IsLeftNovikovMul
/-- Proposition-level predicate asserting that the ambient multiplication on a
`NonUnitalNonAssocRing` satisfies the left pre-Lie and right-commutativity axioms. -/
def IsLeftNovikovMul (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  (∀ x y z : A, associator x y z = associator y x z) ∧
    (∀ x y z : A, (x * y) * z = (x * z) * y)

/-- Definitional unfolding of `LeftNovikovRing.IsLeftNovikovMul`. -/
theorem isLeftNovikovMul_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsLeftNovikovMul A =
      ((∀ x y z : A, associator x y z = associator y x z) ∧
        (∀ x y z : A, (x * y) * z = (x * z) * y)) := rfl

/-- Explicit equivalence characterizing `LeftNovikovRing.IsLeftNovikovMul`. -/
theorem isLeftNovikovMul_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsLeftNovikovMul A ↔
      (∀ x y z : A, associator x y z = associator y x z) ∧
        (∀ x y z : A, (x * y) * z = (x * z) * y) := Iff.rfl

/-- Left-symmetry of the associator extracted from `IsLeftNovikovMul`. -/
theorem IsLeftNovikovMul.assoc_symm {A : Type*} [NonUnitalNonAssocRing A]
    (h : IsLeftNovikovMul A) (x y z : A) : associator x y z = associator y x z := h.1 x y z
/-- Right-commutativity of multiplication extracted from `IsLeftNovikovMul`. -/
theorem IsLeftNovikovMul.mul_right_comm {A : Type*} [NonUnitalNonAssocRing A]
    (h : IsLeftNovikovMul A) (x y z : A) : (x * y) * z = (x * z) * y := h.2 x y z
/-- Every `LeftNovikovRing` satisfies `IsLeftNovikovMul`. -/
theorem IsLeftNovikovMul.of_leftNovikovRing {A : Type*} [LeftNovikovRing A] :
    IsLeftNovikovMul A := ⟨LeftPreLieRing.assoc_symm, LeftNovikovRing.mul_right_comm⟩

/-- Any `NonUnitalNonAssocRing` with trivial multiplication satisfies `IsLeftNovikovMul`. -/
theorem IsLeftNovikovMul.of_isTrivial {A : Type*} [NonUnitalNonAssocRing A] (h : IsTrivial A) :
    IsLeftNovikovMul A :=
  ⟨fun x y z ↦ by simp [associator_apply, h x y, h y z, h y x, h x z],
   fun x y z ↦ by simp [h x y, h x z]⟩

/-- Promotes `h : IsLeftNovikovMul A` on a `NonUnitalNonAssocRing` to `LeftNovikovRing A`. -/
@[instance_reducible]
def IsLeftNovikovMul.toLeftNovikovRing {A : Type*} [NonUnitalNonAssocRing A]
    (h : IsLeftNovikovMul A) : LeftNovikovRing A :=
  { assoc_symm' := h.1, mul_right_comm' := h.2 }

/-- Promotes `h : IsLeftNovikovMul A` on an `R`-bilinear `NonUnitalNonAssocRing` to
`LeftNovikovAlgebra R A` over `h.toLeftNovikovRing`. -/
@[instance_reducible]
def IsLeftNovikovMul.toLeftNovikovAlgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (h : IsLeftNovikovMul A) :
    @LeftNovikovAlgebra R A _ h.toLeftNovikovRing :=
  let _ : LeftNovikovRing A := h.toLeftNovikovRing
  { smul_assoc := smul_mul_assoc, smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }
end IsLeftNovikovMul

section SymmMul
/-- Symmetrized binary product `a ⋆ b = a * b + b * a` associated to a multiplication. -/
def symmMul {A : Type*} [Mul A] [Add A] (a b : A) : A := a * b + b * a
/-- Definitional formula `symmMul a b = a * b + b * a` (kept untagged so `symmMul` does not
expand prematurely inside tensor and bialgebra identities). -/
theorem symmMul_def {A : Type*} [Mul A] [Add A] (a b : A) : symmMul a b = a * b + b * a := rfl
/-- Commutativity `symmMul a b = symmMul b a` of the symmetrized product. -/
theorem symmMul_comm {A : Type*} [Mul A] [AddCommSemigroup A] (a b : A) :
    symmMul a b = symmMul b a := add_comm (a * b) (b * a)

@[simp] theorem zero_symmMul {A : Type*} [NonUnitalNonAssocSemiring A] (a : A) :
    symmMul 0 a = 0 := by simp [symmMul_def]
@[simp] theorem symmMul_zero {A : Type*} [NonUnitalNonAssocSemiring A] (a : A) :
    symmMul a 0 = 0 := by simp [symmMul_def]

/-- Left additivity of `LeftNovikovRing.symmMul`. -/
theorem symmMul_add_left {A : Type*} [NonUnitalNonAssocSemiring A] (a b c : A) :
    symmMul (a + b) c = symmMul a c + symmMul b c := by
  simp only [symmMul_def, add_mul, mul_add]; ac_rfl
/-- Right additivity of `LeftNovikovRing.symmMul`. -/
theorem symmMul_add_right {A : Type*} [NonUnitalNonAssocSemiring A] (a b c : A) :
    symmMul a (b + c) = symmMul a b + symmMul a c := by
  simp only [symmMul_def, add_mul, mul_add]; ac_rfl
/-- Left scalar linearity of `LeftNovikovRing.symmMul`. -/
@[simp] theorem smul_symmMul {R A : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (r : R) (a b : A) : symmMul (r • a) b = r • symmMul a b := by
  simp [symmMul_def, smul_mul_assoc, mul_smul_comm, smul_add]
/-- Right scalar linearity of `LeftNovikovRing.symmMul`. -/
@[simp] theorem symmMul_smul {R A : Type*} [Monoid R] [NonUnitalNonAssocSemiring A]
    [DistribMulAction R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (r : R) (a b : A) : symmMul a (r • b) = r • symmMul a b := by
  simp [symmMul_def, smul_mul_assoc, mul_smul_comm, smul_add]
/-- Left negation rule for `LeftNovikovRing.symmMul`. -/
@[simp] theorem neg_symmMul {A : Type*} [NonUnitalNonAssocRing A] (a b : A) :
    symmMul (-a) b = -symmMul a b := by simp only [symmMul_def, neg_mul, mul_neg]; abel
/-- Right negation rule for `LeftNovikovRing.symmMul`. -/
@[simp] theorem symmMul_neg {A : Type*} [NonUnitalNonAssocRing A] (a b : A) :
    symmMul a (-b) = -symmMul a b := by simp only [symmMul_def, neg_mul, mul_neg]; abel

/-- Shift identity `(a * b) ⋆ c = a ⋆ (c * b)` in a left Novikov ring. -/
theorem symmMul_mul_left {A : Type*} [LeftNovikovRing A] (a b c : A) :
    symmMul (a * b) c = symmMul a (c * b) := by
  have h1 := LeftPreLieRing.assoc_symm a c b
  have h2 := mul_right_comm a b c; have h3 := mul_right_comm c b a
  simp only [associator_apply] at h1; simp only [symmMul_def]; grind

/-- Right-commutator defect `(a ⋆ b) ⋆ c - (a ⋆ c) ⋆ b = -(a ⋆ (b * c - c * b))` in a left
Novikov ring. -/
theorem symmMul_right_comm_sub {A : Type*} [LeftNovikovRing A] (a b c : A) :
    symmMul (symmMul a b) c - symmMul (symmMul a c) b = -symmMul a (b * c - c * b) := by
  have h1 := LeftPreLieRing.assoc_symm c b a; have h2 := LeftPreLieRing.assoc_symm c a b
  have h3 := LeftPreLieRing.assoc_symm b a c; have h4 := mul_right_comm a b c
  have h5 := mul_right_comm b c a; have h6 := mul_right_comm c b a
  simp only [associator_apply] at h1 h2 h3
  simp only [symmMul_def, add_mul, mul_add, mul_sub, sub_mul]; grind

/-- Mixed symmetrized identity `(a * b) ⋆ c - (a ⋆ c) * b = a * (c * b) - (a * c) * b` in a left
Novikov ring. -/
theorem symmMul_mul_sub {A : Type*} [LeftNovikovRing A] (a b c : A) :
    symmMul (a * b) c - symmMul a c * b = a * (c * b) - (a * c) * b := by
  have h1 := LeftPreLieRing.assoc_symm a c b; have h2 := mul_right_comm a b c
  simp only [associator_apply] at h1; simp only [symmMul_def, add_mul]; grind
end SymmMul

end LeftNovikovRing

/-! ### 2. Bundled multiplication operators, Osborn Novikov bimodules, and homomorphisms -/

namespace LeftNovikovAlgebra

section MulOps
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Bundled `R`-linear left multiplication operator `L_A : A →ₗ[R] Module.End R A`. -/
abbrev mulLeft : A →ₗ[R] Module.End R A := LinearMap.mul R A
/-- Bundled `R`-linear right multiplication operator `R_A : A →ₗ[R] Module.End R A`. -/
abbrev mulRight : A →ₗ[R] Module.End R A := (LinearMap.mul R A).flip
/-- Bundled symmetrized multiplication operator `L_{A, ⋆} = L_A + R_A : A →ₗ[R] Module.End R A`. -/
def mulSymm : A →ₗ[R] Module.End R A := mulLeft R + mulRight R
/-- Definitional decomposition `mulSymm R = mulLeft R + mulRight R`. -/
theorem mulSymm_def : mulSymm R (A := A) = mulLeft R + mulRight R := rfl
@[simp, grind =] theorem mulSymm_apply (a b : A) : mulSymm R a b = a * b + b * a := rfl
/-- Pointwise agreement between `LeftNovikovAlgebra.mulSymm` and `LeftNovikovRing.symmMul`. -/
theorem mulSymm_apply_eq_symmMul (a b : A) : mulSymm R a b = LeftNovikovRing.symmMul a b := rfl
end MulOps

section Bimodule
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- **Osborn Novikov bimodule**: a pair of `R`-linear maps `lA rA : A →ₗ[R] Module.End R V`
satisfying the four left Novikov representation identities. -/
class IsBimodule (lA rA : A →ₗ[R] Module.End R V) : Prop where
  /-- Left representation preserves the commutator bracket `a * b - b * a`. -/
  lA_comm_mul (a b : A) (v : V) : lA (a * b - b * a) v = lA a (lA b v) - lA b (lA a v)
  /-- Mixed commutator law `[l_A(a), r_A(b)] = r_A(a * b) - r_A(b) ∘ r_A(a)`. -/
  lA_rA_comm (a b : A) (v : V) : lA a (rA b v) - rA b (lA a v) = rA (a * b) v - rA b (rA a v)
  /-- Right-module factorization of left action: `l_A(a * b) = r_A(b) ∘ l_A(a)`. -/
  lA_mul (a b : A) (v : V) : lA (a * b) v = rA b (lA a v)
  /-- Pairwise commutativity of right action operators: `r_A(a) ∘ r_A(b) = r_A(b) ∘ r_A(a)`. -/
  rA_comm (a b : A) (v : V) : rA a (rA b v) = rA b (rA a v)

/-- Equivalence characterizing `LeftNovikovAlgebra.IsBimodule` by its four defining identities. -/
theorem isBimodule_iff (lA rA : A →ₗ[R] Module.End R V) :
    IsBimodule lA rA ↔
      (∀ a b v, lA (a * b - b * a) v = lA a (lA b v) - lA b (lA a v)) ∧
        (∀ a b v, lA a (rA b v) - rA b (lA a v) = rA (a * b) v - rA b (rA a v)) ∧
        (∀ a b v, lA (a * b) v = rA b (lA a v)) ∧
        (∀ a b v, rA a (rA b v) = rA b (rA a v)) :=
  ⟨fun h ↦ ⟨h.lA_comm_mul, h.lA_rA_comm, h.lA_mul, h.rA_comm⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- In any Osborn Novikov bimodule, `(lA + rA) (a * b) v = (lA + rA) a (rA b v)`. -/
theorem IsBimodule.add_action_mul {lA rA : A →ₗ[R] Module.End R V} [h : IsBimodule lA rA]
    (a b : A) (v : V) : (lA + rA) (a * b) v = (lA + rA) a (rA b v) := by
  have h1 := h.lA_rA_comm a b v; have h2 := h.lA_mul a b v; have h3 := h.rA_comm a b v
  simp only [LinearMap.add_apply]; grind

/-- In any Osborn Novikov bimodule, `lA + rA` is a Lie representation for `a * b - b * a`. -/
theorem IsBimodule.add_action_comm_mul {lA rA : A →ₗ[R] Module.End R V} [h : IsBimodule lA rA]
    (a b : A) (v : V) :
    (lA + rA) a ((lA + rA) b v) - (lA + rA) b ((lA + rA) a v) = (lA + rA) (a * b - b * a) v := by
  have h1 := h.lA_comm_mul a b v; rw [map_sub, LinearMap.sub_apply] at h1
  have h2 := h.lA_rA_comm a b v; have h3 := h.lA_rA_comm b a v; have h4 := h.rA_comm a b v
  simp only [LinearMap.add_apply, map_add, map_sub, LinearMap.sub_apply]; grind

/-- The zero linear actions `(0, 0)` form a Novikov bimodule on any `R`-module `V`. -/
theorem isBimodule_zero : IsBimodule (0 : A →ₗ[R] Module.End R V) 0 :=
  { lA_comm_mul := fun _ _ _ ↦ by simp, lA_rA_comm := fun _ _ _ ↦ by simp,
    lA_mul := fun _ _ _ ↦ by simp, rA_comm := fun _ _ _ ↦ by simp }
/-- Automatic `IsBimodule` instance for the zero representation `(0, 0)`. -/
instance instIsBimoduleZero : IsBimodule (0 : A →ₗ[R] Module.End R V) 0 := isBimodule_zero
end Bimodule

section RegularBimodule
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
/-- Regular (adjoint) Novikov bimodule `(L_A, R_A)` of a left Novikov `R`-algebra `A` on itself. -/
instance instIsBimoduleMulLeftMulRight :
    IsBimodule (mulLeft R (A := A)) (mulRight R (A := A)) where
  lA_comm_mul a b v := by
    have h := LeftPreLieRing.assoc_symm a b v
    simp only [associator_apply] at h; simp only [LinearMap.mul_apply', sub_mul]; grind
  lA_rA_comm a b v := by
    have h := LeftPreLieRing.assoc_symm a v b
    simp only [associator_apply] at h; simp only [LinearMap.mul_apply', LinearMap.flip_apply]; grind
  lA_mul a b v := LeftNovikovRing.mul_right_comm a b v
  rA_comm a b v := LeftNovikovRing.mul_right_comm v b a
end RegularBimodule

section BimoduleHom
variable {R A V W U : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Predicate asserting that an `R`-linear map `f : V →ₗ[R] W` intertwines `(lV, rV)` and
`(lW, rW)`. -/
def IsBimoduleHom (lV rV : A →ₗ[R] Module.End R V) (lW rW : A →ₗ[R] Module.End R W)
    (f : V →ₗ[R] W) : Prop :=
  (∀ a v, f (lV a v) = lW a (f v)) ∧ (∀ a v, f (rV a v) = rW a (f v))
/-- Definitional unfolding of `LeftNovikovAlgebra.IsBimoduleHom`. -/
theorem isBimoduleHom_def (lV rV : A →ₗ[R] Module.End R V) (lW rW : A →ₗ[R] Module.End R W)
    (f : V →ₗ[R] W) :
    IsBimoduleHom lV rV lW rW f =
      ((∀ a v, f (lV a v) = lW a (f v)) ∧ (∀ a v, f (rV a v) = rW a (f v))) := rfl
@[simp, grind =] theorem isBimoduleHom_iff {lV rV : A →ₗ[R] Module.End R V}
    {lW rW : A →ₗ[R] Module.End R W} {f : V →ₗ[R] W} :
    IsBimoduleHom lV rV lW rW f ↔
      (∀ a v, f (lV a v) = lW a (f v)) ∧ (∀ a v, f (rV a v) = rW a (f v)) := Iff.rfl

/-- Left-action equivariance of a bimodule homomorphism. -/
theorem IsBimoduleHom.map_lA {lV rV : A →ₗ[R] Module.End R V} {lW rW : A →ₗ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsBimoduleHom lV rV lW rW f) (a : A) (v : V) :
    f (lV a v) = lW a (f v) := hf.1 a v
/-- Right-action equivariance of a bimodule homomorphism. -/
theorem IsBimoduleHom.map_rA {lV rV : A →ₗ[R] Module.End R V} {lW rW : A →ₗ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsBimoduleHom lV rV lW rW f) (a : A) (v : V) :
    f (rV a v) = rW a (f v) := hf.2 a v
/-- Equivariance of a bimodule homomorphism with respect to the summed action `l + r`. -/
theorem IsBimoduleHom.map_add_action {lV rV : A →ₗ[R] Module.End R V}
    {lW rW : A →ₗ[R] Module.End R W} {f : V →ₗ[R] W}
    (hf : IsBimoduleHom lV rV lW rW f) (a : A) (v : V) :
    f ((lV + rV) a v) = (lW + rW) a (f v) := by
  simp only [LinearMap.add_apply, map_add, hf.map_lA, hf.map_rA]
/-- The identity linear map is a bimodule homomorphism. -/
theorem isBimoduleHom_id (lV rV : A →ₗ[R] Module.End R V) :
    IsBimoduleHom lV rV lV rV LinearMap.id := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of bimodule homomorphisms is a bimodule homomorphism. -/
theorem IsBimoduleHom.comp {lV rV : A →ₗ[R] Module.End R V} {lW rW : A →ₗ[R] Module.End R W}
    {lU rU : A →ₗ[R] Module.End R U} {g : W →ₗ[R] U} {f : V →ₗ[R] W}
    (hg : IsBimoduleHom lW rW lU rU g) (hf : IsBimoduleHom lV rV lW rW f) :
    IsBimoduleHom lV rV lU rU (g.comp f) :=
  ⟨fun a v ↦ by simp only [LinearMap.comp_apply, hf.map_lA, hg.map_lA],
   fun a v ↦ by simp only [LinearMap.comp_apply, hf.map_rA, hg.map_rA]⟩
/-- The zero linear map is a bimodule homomorphism between any two representations. -/
theorem isBimoduleHom_zero (lV rV : A →ₗ[R] Module.End R V) (lW rW : A →ₗ[R] Module.End R W) :
    IsBimoduleHom lV rV lW rW 0 := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
/-- The inverse of a linear equivalence whose forward map is a bimodule homomorphism is also a
bimodule homomorphism. -/
theorem IsBimoduleHom.symm {lV rV : A →ₗ[R] Module.End R V} {lW rW : A →ₗ[R] Module.End R W}
    {e : V ≃ₗ[R] W} (he : IsBimoduleHom lV rV lW rW e.toLinearMap) :
    IsBimoduleHom lW rW lV rV e.symm.toLinearMap :=
  ⟨fun a w ↦ e.injective <| by simpa using (he.map_lA a (e.symm w)).symm,
   fun a w ↦ e.injective <| by simpa using (he.map_rA a (e.symm w)).symm⟩
end BimoduleHom

/-! ### 3. `A`-bimodule Novikov algebras -/

section BimoduleAlgebra
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- **`A`-bimodule Novikov algebra** (Hong): a `NonUnitalNonAssocRing` `M` carrying an `R`-module
structure and an Osborn Novikov bimodule `(lA, rA)` of `A` whose multiplication on `M` is left
Novikov and satisfies the four cross-compatibility identities with `lA` and `rA`. -/
class IsBimoduleAlgebra (lA rA : A →ₗ[R] Module.End R M) : Prop extends IsBimodule lA rA where
  /-- Left-symmetry of the associator on `M`. -/
  assoc_symm_M (u v w : M) : associator u v w = associator v u w
  /-- Right-commutativity of multiplication on `M`. -/
  mul_right_comm_M (u v w : M) : (u * v) * w = (u * w) * v
  /-- Left-action pre-Lie compatibility `(l_A(a) v) * w - l_A(a) (v * w) =
  (r_A(a) v) * w - v * (l_A(a) w)`. -/
  lA_mul_compat (a : A) (v w : M) : (lA a v) * w - lA a (v * w) = (rA a v) * w - v * (lA a w)
  /-- Right-action pre-Lie symmetry `r_A(a) (v * w) - v * (r_A(a) w) =
  r_A(a) (w * v) - w * (r_A(a) v)`. -/
  rA_mul_symm (a : A) (v w : M) : rA a (v * w) - v * (rA a w) = rA a (w * v) - w * (rA a v)
  /-- Right-commutativity of left action with `M`-multiplication. -/
  lA_mul_right_comm (a : A) (v w : M) : (lA a v) * w = (lA a w) * v
  /-- Associativity of right action with `M`-multiplication. -/
  rA_mul_assoc (a : A) (v w : M) : rA a (v * w) = (rA a v) * w

/-- Equivalence characterizing `LeftNovikovAlgebra.IsBimoduleAlgebra` over an arbitrary
`NonUnitalNonAssocRing M`. -/
theorem isBimoduleAlgebra_iff (lA rA : A →ₗ[R] Module.End R M) :
    IsBimoduleAlgebra lA rA ↔
      IsBimodule lA rA ∧
        (∀ u v w : M, associator u v w = associator v u w) ∧
        (∀ u v w : M, (u * v) * w = (u * w) * v) ∧
        (∀ a v w, (lA a v) * w - lA a (v * w) = (rA a v) * w - v * (lA a w)) ∧
        (∀ a v w, rA a (v * w) - v * (rA a w) = rA a (w * v) - w * (rA a v)) ∧
        (∀ a v w, (lA a v) * w = (lA a w) * v) ∧
        (∀ a v w, rA a (v * w) = (rA a v) * w) :=
  ⟨fun h ↦ ⟨h.toIsBimodule, h.assoc_symm_M, h.mul_right_comm_M, h.lA_mul_compat, h.rA_mul_symm,
      h.lA_mul_right_comm, h.rA_mul_assoc⟩,
   fun ⟨hb, h1, h2, h3, h4, h5, h6⟩ ↦
      { toIsBimodule := hb, assoc_symm_M := h1, mul_right_comm_M := h2, lA_mul_compat := h3,
        rA_mul_symm := h4, lA_mul_right_comm := h5, rA_mul_assoc := h6 }⟩

/-- Extracts `LeftNovikovRing.IsLeftNovikovMul M` from an `A`-bimodule Novikov algebra. -/
theorem IsBimoduleAlgebra.isLeftNovikovMul (lA rA : A →ₗ[R] Module.End R M)
    [h : IsBimoduleAlgebra lA rA] : LeftNovikovRing.IsLeftNovikovMul M :=
  ⟨h.assoc_symm_M, h.mul_right_comm_M⟩
/-- Promotes the underlying `NonUnitalNonAssocRing M` of an `A`-bimodule Novikov algebra to a
`LeftNovikovRing M`. -/
@[instance_reducible]
def IsBimoduleAlgebra.toLeftNovikovRing (lA rA : A →ₗ[R] Module.End R M)
    [IsBimoduleAlgebra lA rA] : LeftNovikovRing M :=
  (IsBimoduleAlgebra.isLeftNovikovMul lA rA).toLeftNovikovRing

/-- Any Osborn Novikov bimodule `(lA, rA)` on `M` with trivial multiplication is an `A`-bimodule
Novikov algebra. -/
theorem IsBimodule.isBimoduleAlgebra_of_isTrivial {lA rA : A →ₗ[R] Module.End R M}
    (hb : IsBimodule lA rA) (htriv : LeftNovikovRing.IsTrivial M) :
    IsBimoduleAlgebra lA rA where
  toIsBimodule := hb
  assoc_symm_M := (LeftNovikovRing.IsLeftNovikovMul.of_isTrivial htriv).assoc_symm
  mul_right_comm_M := (LeftNovikovRing.IsLeftNovikovMul.of_isTrivial htriv).mul_right_comm
  lA_mul_compat a v w := by simp [htriv (lA a v) w, htriv v w, htriv (rA a v) w, htriv v (lA a w)]
  rA_mul_symm a v w := by simp [htriv v w, htriv v (rA a w), htriv w v, htriv w (rA a v)]
  lA_mul_right_comm a v w := by simp [htriv (lA a v) w, htriv (lA a w) v]
  rA_mul_assoc a v w := by simp [htriv v w, htriv (rA a v) w]
end BimoduleAlgebra

section BimoduleAlgebraOfLeftNovikov
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [LeftNovikovRing M] [Module R M]
/-- When `M` already carries a `LeftNovikovRing` instance, `IsBimoduleAlgebra lA rA` reduces to
`IsBimodule lA rA` together with the four cross-multiplication identities. -/
theorem isBimoduleAlgebra_iff_of_leftNovikovRing (lA rA : A →ₗ[R] Module.End R M) :
    IsBimoduleAlgebra lA rA ↔
      IsBimodule lA rA ∧
        (∀ a v w, (lA a v) * w - lA a (v * w) = (rA a v) * w - v * (lA a w)) ∧
        (∀ a v w, rA a (v * w) - v * (rA a w) = rA a (w * v) - w * (rA a v)) ∧
        (∀ a v w, (lA a v) * w = (lA a w) * v) ∧
        (∀ a v w, rA a (v * w) = (rA a v) * w) :=
  ⟨fun h ↦ ⟨h.toIsBimodule, h.lA_mul_compat, h.rA_mul_symm, h.lA_mul_right_comm, h.rA_mul_assoc⟩,
   fun ⟨hb, h1, h2, h3, h4⟩ ↦
      { toIsBimodule := hb, assoc_symm_M := LeftPreLieRing.assoc_symm,
        mul_right_comm_M := LeftNovikovRing.mul_right_comm, lA_mul_compat := h1,
        rA_mul_symm := h2, lA_mul_right_comm := h3, rA_mul_assoc := h4 }⟩
end BimoduleAlgebraOfLeftNovikov

section SelfBimoduleAlgebra
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
/-- Every left Novikov `R`-algebra `A` is canonically an `A`-bimodule Novikov algebra over itself
via `(L_A, R_A)`. -/
instance instIsBimoduleAlgebraSelf :
    IsBimoduleAlgebra (mulLeft R (A := A)) (mulRight R (A := A)) where
  assoc_symm_M := LeftPreLieRing.assoc_symm
  mul_right_comm_M := LeftNovikovRing.mul_right_comm
  lA_mul_compat a v w := by
    simpa only [associator_apply, LinearMap.mul_apply', LinearMap.flip_apply] using
      LeftPreLieRing.assoc_symm a v w
  rA_mul_symm a v w := by
    simpa only [associator_apply, LinearMap.flip_apply, LinearMap.mul_apply'] using
      LeftPreLieRing.assoc_symm v w a
  lA_mul_right_comm a v w := LeftNovikovRing.mul_right_comm a v w
  rA_mul_assoc a v w := LeftNovikovRing.mul_right_comm v w a
end SelfBimoduleAlgebra

/-! ### 4. Semidirect products `SemidirectAlg` and `BimoduleSemidirect` -/

/-- **Semidirect product `A ⋉ M` of a Novikov algebra with an `A`-bimodule algebra `M`**:
data-only carrier pairing `algPart : A` and `modPart : M` with multiplication
`(a, u) * (b, v) = (a * b, lA a v + rA b u + u * v)`. -/
@[ext]
structure SemidirectAlg {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (lA rA : A →ₗ[R] Module.End R M) where
  /-- Underlying `A`-component in `SemidirectAlg lA rA`. -/
  algPart : A
  /-- Underlying `M`-component in `SemidirectAlg lA rA`. -/
  modPart : M

namespace SemidirectAlg
section Linear
variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] {lA rA : A →ₗ[R] Module.End R M}

/-- Zero element `(0, 0)` of `SemidirectAlg lA rA`. -/
instance instZero : Zero (SemidirectAlg lA rA) := ⟨⟨0, 0⟩⟩
/-- Inhabited instance on `SemidirectAlg lA rA` given by `0`. -/
instance instInhabited : Inhabited (SemidirectAlg lA rA) := ⟨0⟩
/-- Componentwise addition on `SemidirectAlg lA rA`. -/
instance instAdd : Add (SemidirectAlg lA rA) :=
  ⟨fun x y ↦ ⟨x.algPart + y.algPart, x.modPart + y.modPart⟩⟩
/-- Componentwise negation on `SemidirectAlg lA rA`. -/
instance instNeg : Neg (SemidirectAlg lA rA) := ⟨fun x ↦ ⟨-x.algPart, -x.modPart⟩⟩
/-- Componentwise subtraction on `SemidirectAlg lA rA`. -/
instance instSub : Sub (SemidirectAlg lA rA) :=
  ⟨fun x y ↦ ⟨x.algPart - y.algPart, x.modPart - y.modPart⟩⟩
/-- Componentwise scalar action on `SemidirectAlg lA rA`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S M] : SMul S (SemidirectAlg lA rA) :=
  ⟨fun s x ↦ ⟨s • x.algPart, s • x.modPart⟩⟩

@[simp, grind =] theorem zero_algPart : (0 : SemidirectAlg lA rA).algPart = 0 := rfl
@[simp, grind =] theorem zero_modPart : (0 : SemidirectAlg lA rA).modPart = 0 := rfl
@[simp, grind =] theorem add_algPart (x y : SemidirectAlg lA rA) :
    (x + y).algPart = x.algPart + y.algPart := rfl
@[simp, grind =] theorem add_modPart (x y : SemidirectAlg lA rA) :
    (x + y).modPart = x.modPart + y.modPart := rfl
@[simp, grind =] theorem neg_algPart (x : SemidirectAlg lA rA) : (-x).algPart = -x.algPart := rfl
@[simp, grind =] theorem neg_modPart (x : SemidirectAlg lA rA) : (-x).modPart = -x.modPart := rfl
@[simp, grind =] theorem sub_algPart (x y : SemidirectAlg lA rA) :
    (x - y).algPart = x.algPart - y.algPart := rfl
@[simp, grind =] theorem sub_modPart (x y : SemidirectAlg lA rA) :
    (x - y).modPart = x.modPart - y.modPart := rfl
@[simp, grind =] theorem smul_algPart {S : Type*} [SMul S A] [SMul S M] (s : S)
    (x : SemidirectAlg lA rA) : (s • x).algPart = s • x.algPart := rfl
@[simp, grind =] theorem smul_modPart {S : Type*} [SMul S A] [SMul S M] (s : S)
    (x : SemidirectAlg lA rA) : (s • x).modPart = s • x.modPart := rfl

/-- Componentwise additive commutative group structure on `SemidirectAlg lA rA`. -/
instance instAddCommGroup : AddCommGroup (SemidirectAlg lA rA) :=
  Function.Injective.addCommGroup (fun x : SemidirectAlg lA rA ↦ (x.algPart, x.modPart))
    (fun _ _ h ↦ SemidirectAlg.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `SemidirectAlg lA rA`. -/
instance instModule : Module R (SemidirectAlg lA rA) :=
  Function.Injective.module R
    ⟨⟨fun x : SemidirectAlg lA rA ↦ (x.algPart, x.modPart), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SemidirectAlg.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

/-- Left `R`-linear inclusion `a ↦ (a, 0)` into `SemidirectAlg lA rA`. -/
def inl : A →ₗ[R] SemidirectAlg lA rA :=
  ⟨⟨fun a ↦ ⟨a, 0⟩, fun _ _ ↦ SemidirectAlg.ext rfl (add_zero 0).symm⟩,
    fun r _ ↦ SemidirectAlg.ext rfl (smul_zero r).symm⟩
/-- Right `R`-linear inclusion `u ↦ (0, u)` into `SemidirectAlg lA rA`. -/
def inr : M →ₗ[R] SemidirectAlg lA rA :=
  ⟨⟨fun u ↦ ⟨0, u⟩, fun _ _ ↦ SemidirectAlg.ext (add_zero 0).symm rfl⟩,
    fun r _ ↦ SemidirectAlg.ext (smul_zero r).symm rfl⟩
/-- First `R`-linear projection `(a, u) ↦ a` from `SemidirectAlg lA rA`. -/
def fst : SemidirectAlg lA rA →ₗ[R] A := ⟨⟨algPart, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Second `R`-linear projection `(a, u) ↦ u` from `SemidirectAlg lA rA`. -/
def snd : SemidirectAlg lA rA →ₗ[R] M := ⟨⟨modPart, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Underlying `R`-linear equivalence `SemidirectAlg lA rA ≃ₗ[R] A × M`. -/
def equivProd : SemidirectAlg lA rA ≃ₗ[R] A × M :=
  { toFun := fun x ↦ (x.algPart, x.modPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem inl_algPart (a : A) : (inl a : SemidirectAlg lA rA).algPart = a := rfl
@[simp, grind =] theorem inl_modPart (a : A) : (inl a : SemidirectAlg lA rA).modPart = 0 := rfl
@[simp, grind =] theorem inr_algPart (u : M) : (inr u : SemidirectAlg lA rA).algPart = 0 := rfl
@[simp, grind =] theorem inr_modPart (u : M) : (inr u : SemidirectAlg lA rA).modPart = u := rfl
@[simp, grind =] theorem fst_apply (x : SemidirectAlg lA rA) : fst x = x.algPart := rfl
@[simp, grind =] theorem snd_apply (x : SemidirectAlg lA rA) : snd x = x.modPart := rfl
@[simp, grind =] theorem equivProd_apply (x : SemidirectAlg lA rA) :
    equivProd x = (x.algPart, x.modPart) := rfl
@[simp, grind =] theorem equivProd_symm_apply (p : A × M) :
    (equivProd (lA := lA) (rA := rA)).symm p = ⟨p.1, p.2⟩ := rfl
@[simp] theorem inl_fst_add_inr_snd (x : SemidirectAlg lA rA) :
    inl x.algPart + inr x.modPart = x := SemidirectAlg.ext (add_zero _) (zero_add _)
end Linear

section Ring
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] {lA rA : A →ₗ[R] Module.End R M}

/-- Semidirect multiplication `(a, u) * (b, v) = (a * b, lA a v + rA b u + u * v)`. -/
instance instMul : Mul (SemidirectAlg lA rA) where
  mul x y := ⟨x.algPart * y.algPart,
    lA x.algPart y.modPart + rA y.algPart x.modPart + x.modPart * y.modPart⟩

@[simp, grind =] theorem mul_algPart (x y : SemidirectAlg lA rA) :
    (x * y).algPart = x.algPart * y.algPart := rfl
@[simp, grind =] theorem mul_modPart (x y : SemidirectAlg lA rA) :
    (x * y).modPart =
      lA x.algPart y.modPart + rA y.algPart x.modPart + x.modPart * y.modPart := rfl

/-- Distributive non-unital nonassociative ring structure on `SemidirectAlg lA rA`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (SemidirectAlg lA rA) where
  left_distrib x y z := SemidirectAlg.ext (mul_add _ _ _) <| by
    simp only [mul_modPart, add_algPart, add_modPart, map_add, LinearMap.add_apply, mul_add]; abel
  right_distrib x y z := SemidirectAlg.ext (add_mul _ _ _) <| by
    simp only [mul_modPart, add_algPart, add_modPart, map_add, LinearMap.add_apply, add_mul]; abel
  zero_mul x := SemidirectAlg.ext (zero_mul _) <| by simp
  mul_zero x := SemidirectAlg.ext (mul_zero _) <| by simp

/-- Scalar-tower compatibility `(r • x) * y = r • (x * y)` on `SemidirectAlg lA rA`. -/
instance instIsScalarTower [IsScalarTower R A A] [IsScalarTower R M M] :
    IsScalarTower R (SemidirectAlg lA rA) (SemidirectAlg lA rA) where
  smul_assoc r x y := SemidirectAlg.ext (smul_mul_assoc r _ _) <| by simp [smul_mul_assoc, smul_add]
/-- Scalar-commutativity `r • (x * y) = x * (r • y)` on `SemidirectAlg lA rA`. -/
instance instSMulCommClass [SMulCommClass R A A] [SMulCommClass R M M] :
    SMulCommClass R (SemidirectAlg lA rA) (SemidirectAlg lA rA) where
  smul_comm r x y := SemidirectAlg.ext (mul_smul_comm r _ _).symm <| by
    simp [mul_smul_comm, smul_add]

@[simp] theorem inl_mul_inl (a b : A) : (inl a : SemidirectAlg lA rA) * inl b = inl (a * b) := by
  ext <;> simp
@[simp] theorem inl_mul_inr (a : A) (v : M) :
    (inl a : SemidirectAlg lA rA) * inr v = inr (lA a v) := by ext <;> simp
@[simp] theorem inr_mul_inl (u : M) (b : A) :
    (inr u : SemidirectAlg lA rA) * inl b = inr (rA b u) := by ext <;> simp
@[simp] theorem inr_mul_inr (u v : M) :
    (inr u : SemidirectAlg lA rA) * inr v = inr (u * v) := by ext <;> simp
end Ring
end SemidirectAlg

section HongEquivalence
variable {R A M : Type*} [CommRing R] [LeftNovikovRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- Left Novikov ring structure on `SemidirectAlg lA rA` induced by an `A`-bimodule Novikov
algebra `(M, ·, lA, rA)`. -/
instance SemidirectAlg.instLeftNovikovRing {lA rA : A →ₗ[R] Module.End R M}
    [h : IsBimoduleAlgebra lA rA] : LeftNovikovRing (SemidirectAlg lA rA) where
  assoc_symm' x y z :=
      SemidirectAlg.ext (LeftPreLieRing.assoc_symm x.algPart y.algPart z.algPart) <| by
    obtain ⟨a, u⟩ := x; obtain ⟨b, v⟩ := y; obtain ⟨c, w⟩ := z
    have h1 := IsBimodule.lA_comm_mul (lA := lA) (rA := rA) a b w
    rw [map_sub, LinearMap.sub_apply] at h1
    have h2 := IsBimodule.lA_rA_comm (lA := lA) (rA := rA) a c v
    have h3 := IsBimodule.lA_rA_comm (lA := lA) (rA := rA) b c u
    have h4 := h.rA_mul_symm c u v; have h5 := h.lA_mul_compat a v w
    have h6 := h.lA_mul_compat b u w; have h7 := h.assoc_symm_M u v w
    simp only [associator_apply] at h7 ⊢
    simp only [SemidirectAlg.sub_modPart, SemidirectAlg.mul_modPart, SemidirectAlg.mul_algPart,
      map_add, add_mul, mul_add]; grind
  mul_right_comm' x y z := SemidirectAlg.ext
      (LeftNovikovRing.mul_right_comm x.algPart y.algPart z.algPart) <| by
    obtain ⟨a, u⟩ := x; obtain ⟨b, v⟩ := y; obtain ⟨c, w⟩ := z
    have h1 := IsBimodule.lA_mul (lA := lA) (rA := rA) a b w
    have h2 := IsBimodule.lA_mul (lA := lA) (rA := rA) a c v
    have h3 := IsBimodule.rA_comm (lA := lA) (rA := rA) c b u
    have h4 := h.rA_mul_assoc c u v; have h5 := h.rA_mul_assoc b u w
    have h6 := h.lA_mul_right_comm a v w; have h7 := h.mul_right_comm_M u v w
    simp only [SemidirectAlg.mul_modPart, SemidirectAlg.mul_algPart, map_add, add_mul]; grind

/-- **Hong's semidirect product characterization**: `(M, ·, lA, rA)` is an `A`-bimodule Novikov
algebra if and only if `SemidirectAlg lA rA` satisfies `IsLeftNovikovMul`. -/
theorem isBimoduleAlgebra_iff_isLeftNovikovMul_semidirectAlg (lA rA : A →ₗ[R] Module.End R M) :
    IsBimoduleAlgebra lA rA ↔ LeftNovikovRing.IsLeftNovikovMul (SemidirectAlg lA rA) := by
  refine ⟨fun _ ↦ LeftNovikovRing.IsLeftNovikovMul.of_leftNovikovRing, fun h ↦ ?_⟩
  let inl : A →ₗ[R] SemidirectAlg lA rA := SemidirectAlg.inl
  let inr : M →ₗ[R] SemidirectAlg lA rA := SemidirectAlg.inr
  refine
    { lA_comm_mul := fun a b v ↦ ?_, lA_rA_comm := fun a b v ↦ ?_,
      lA_mul := fun a b v ↦ ?_, rA_comm := fun a b v ↦ ?_,
      assoc_symm_M := fun u v w ↦ ?_, mul_right_comm_M := fun u v w ↦ ?_,
      lA_mul_compat := fun a v w ↦ ?_, rA_mul_symm := fun a v w ↦ ?_,
      lA_mul_right_comm := fun a v w ↦ ?_, rA_mul_assoc := fun a v w ↦ ?_ }
  · have eq := congrArg SemidirectAlg.modPart (h.assoc_symm (inl a) (inl b) (inr v))
    simp only [inl, inr, associator_apply, SemidirectAlg.inl_mul_inl, SemidirectAlg.inl_mul_inr,
      SemidirectAlg.sub_modPart, SemidirectAlg.inr_modPart] at eq
    rw [map_sub, LinearMap.sub_apply]; grind
  · have eq := congrArg SemidirectAlg.modPart (h.assoc_symm (inl a) (inr v) (inl b))
    simp only [inl, inr, associator_apply, SemidirectAlg.inl_mul_inr, SemidirectAlg.inr_mul_inl,
      SemidirectAlg.inl_mul_inl, SemidirectAlg.sub_modPart, SemidirectAlg.inr_modPart] at eq; grind
  · simpa only [inl, inr, SemidirectAlg.inl_mul_inl, SemidirectAlg.inl_mul_inr,
      SemidirectAlg.inr_mul_inl, SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.mul_right_comm (inl a) (inl b) (inr v))
  · simpa only [inl, inr, SemidirectAlg.inr_mul_inl, SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.mul_right_comm (inr v) (inl b) (inl a))
  · simpa only [inr, associator_apply, SemidirectAlg.inr_mul_inr, SemidirectAlg.sub_modPart,
      SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.assoc_symm (inr u) (inr v) (inr w))
  · simpa only [inr, SemidirectAlg.inr_mul_inr, SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.mul_right_comm (inr u) (inr v) (inr w))
  · simpa only [inl, inr, associator_apply, SemidirectAlg.inl_mul_inr, SemidirectAlg.inr_mul_inr,
      SemidirectAlg.inr_mul_inl, SemidirectAlg.sub_modPart, SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.assoc_symm (inl a) (inr v) (inr w))
  · simpa only [inl, inr, associator_apply, SemidirectAlg.inr_mul_inr, SemidirectAlg.inr_mul_inl,
      SemidirectAlg.sub_modPart, SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.assoc_symm (inr v) (inr w) (inl a))
  · simpa only [inl, inr, SemidirectAlg.inl_mul_inr, SemidirectAlg.inr_mul_inr,
      SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.mul_right_comm (inl a) (inr v) (inr w))
  · simpa only [inl, inr, SemidirectAlg.inr_mul_inr, SemidirectAlg.inr_mul_inl,
      SemidirectAlg.inr_modPart] using
      congrArg SemidirectAlg.modPart (h.mul_right_comm (inr v) (inr w) (inl a))
end HongEquivalence

section SemidirectAlgLeftNovikovAlgebra
variable {R A M : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
  [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
/-- Left Novikov `R`-algebra structure on `SemidirectAlg lA rA` induced by an `R`-bilinear
`A`-bimodule Novikov algebra `(M, ·, lA, rA)`. -/
instance SemidirectAlg.instLeftNovikovAlgebra {lA rA : A →ₗ[R] Module.End R M}
    [IsBimoduleAlgebra lA rA] : LeftNovikovAlgebra R (SemidirectAlg lA rA) where
end SemidirectAlgLeftNovikovAlgebra

/-- **Abelian (pure bimodule) semidirect product `A ⋉_{lA, rA} V`**: data-only carrier pairing
`algPart : A` and `modPart : V` for an arbitrary `R`-module `V` (without `[Mul V]`), equipped with
product `(a, u) * (b, v) = (a * b, lA a v + rA b u)`. -/
@[ext]
structure BimoduleSemidirect {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (lA rA : A →ₗ[R] Module.End R V) where
  /-- Underlying `A`-component in `BimoduleSemidirect lA rA`. -/
  algPart : A
  /-- Underlying `V`-component in `BimoduleSemidirect lA rA`. -/
  modPart : V

namespace BimoduleSemidirect
section Linear
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] {lA rA : A →ₗ[R] Module.End R V}

/-- Zero element `(0, 0)` of `BimoduleSemidirect lA rA`. -/
instance instZero : Zero (BimoduleSemidirect lA rA) := ⟨⟨0, 0⟩⟩
/-- Inhabited instance on `BimoduleSemidirect lA rA` given by `0`. -/
instance instInhabited : Inhabited (BimoduleSemidirect lA rA) := ⟨0⟩
/-- Componentwise addition on `BimoduleSemidirect lA rA`. -/
instance instAdd : Add (BimoduleSemidirect lA rA) :=
  ⟨fun x y ↦ ⟨x.algPart + y.algPart, x.modPart + y.modPart⟩⟩
/-- Componentwise negation on `BimoduleSemidirect lA rA`. -/
instance instNeg : Neg (BimoduleSemidirect lA rA) := ⟨fun x ↦ ⟨-x.algPart, -x.modPart⟩⟩
/-- Componentwise subtraction on `BimoduleSemidirect lA rA`. -/
instance instSub : Sub (BimoduleSemidirect lA rA) :=
  ⟨fun x y ↦ ⟨x.algPart - y.algPart, x.modPart - y.modPart⟩⟩
/-- Componentwise scalar action on `BimoduleSemidirect lA rA`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S V] : SMul S (BimoduleSemidirect lA rA) :=
  ⟨fun s x ↦ ⟨s • x.algPart, s • x.modPart⟩⟩

@[simp, grind =] theorem zero_algPart : (0 : BimoduleSemidirect lA rA).algPart = 0 := rfl
@[simp, grind =] theorem zero_modPart : (0 : BimoduleSemidirect lA rA).modPart = 0 := rfl
@[simp, grind =] theorem add_algPart (x y : BimoduleSemidirect lA rA) :
    (x + y).algPart = x.algPart + y.algPart := rfl
@[simp, grind =] theorem add_modPart (x y : BimoduleSemidirect lA rA) :
    (x + y).modPart = x.modPart + y.modPart := rfl
@[simp, grind =] theorem neg_algPart (x : BimoduleSemidirect lA rA) :
    (-x).algPart = -x.algPart := rfl
@[simp, grind =] theorem neg_modPart (x : BimoduleSemidirect lA rA) :
    (-x).modPart = -x.modPart := rfl
@[simp, grind =] theorem sub_algPart (x y : BimoduleSemidirect lA rA) :
    (x - y).algPart = x.algPart - y.algPart := rfl
@[simp, grind =] theorem sub_modPart (x y : BimoduleSemidirect lA rA) :
    (x - y).modPart = x.modPart - y.modPart := rfl
@[simp, grind =] theorem smul_algPart {S : Type*} [SMul S A] [SMul S V] (s : S)
    (x : BimoduleSemidirect lA rA) : (s • x).algPart = s • x.algPart := rfl
@[simp, grind =] theorem smul_modPart {S : Type*} [SMul S A] [SMul S V] (s : S)
    (x : BimoduleSemidirect lA rA) : (s • x).modPart = s • x.modPart := rfl

/-- Componentwise additive commutative group structure on `BimoduleSemidirect lA rA`. -/
instance instAddCommGroup : AddCommGroup (BimoduleSemidirect lA rA) :=
  Function.Injective.addCommGroup (fun x : BimoduleSemidirect lA rA ↦ (x.algPart, x.modPart))
    (fun _ _ h ↦ BimoduleSemidirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `BimoduleSemidirect lA rA`. -/
instance instModule : Module R (BimoduleSemidirect lA rA) :=
  Function.Injective.module R
    ⟨⟨fun x : BimoduleSemidirect lA rA ↦ (x.algPart, x.modPart), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ BimoduleSemidirect.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)

/-- Left `R`-linear inclusion `a ↦ (a, 0)` into `BimoduleSemidirect lA rA`. -/
def inl : A →ₗ[R] BimoduleSemidirect lA rA :=
  ⟨⟨fun a ↦ ⟨a, 0⟩, fun _ _ ↦ BimoduleSemidirect.ext rfl (add_zero 0).symm⟩,
    fun r _ ↦ BimoduleSemidirect.ext rfl (smul_zero r).symm⟩
/-- Right `R`-linear inclusion `v ↦ (0, v)` into `BimoduleSemidirect lA rA`. -/
def inr : V →ₗ[R] BimoduleSemidirect lA rA :=
  ⟨⟨fun v ↦ ⟨0, v⟩, fun _ _ ↦ BimoduleSemidirect.ext (add_zero 0).symm rfl⟩,
    fun r _ ↦ BimoduleSemidirect.ext (smul_zero r).symm rfl⟩
/-- First `R`-linear projection `(a, v) ↦ a` from `BimoduleSemidirect lA rA`. -/
def fst : BimoduleSemidirect lA rA →ₗ[R] A := ⟨⟨algPart, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Second `R`-linear projection `(a, v) ↦ v` from `BimoduleSemidirect lA rA`. -/
def snd : BimoduleSemidirect lA rA →ₗ[R] V := ⟨⟨modPart, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear equivalence `BimoduleSemidirect lA rA ≃ₗ[R] A × V`. -/
def equivProd : BimoduleSemidirect lA rA ≃ₗ[R] A × V :=
  { toFun := fun x ↦ (x.algPart, x.modPart), invFun := fun p ↦ ⟨p.1, p.2⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem inl_algPart (a : A) : (inl a : BimoduleSemidirect lA rA).algPart = a := rfl
@[simp, grind =] theorem inl_modPart (a : A) : (inl a : BimoduleSemidirect lA rA).modPart = 0 := rfl
@[simp, grind =] theorem inr_algPart (v : V) : (inr v : BimoduleSemidirect lA rA).algPart = 0 := rfl
@[simp, grind =] theorem inr_modPart (v : V) : (inr v : BimoduleSemidirect lA rA).modPart = v := rfl
@[simp, grind =] theorem fst_apply (x : BimoduleSemidirect lA rA) : fst x = x.algPart := rfl
@[simp, grind =] theorem snd_apply (x : BimoduleSemidirect lA rA) : snd x = x.modPart := rfl
@[simp, grind =] theorem equivProd_apply (x : BimoduleSemidirect lA rA) :
    equivProd x = (x.algPart, x.modPart) := rfl
@[simp, grind =] theorem equivProd_symm_apply (p : A × V) :
    (equivProd (lA := lA) (rA := rA)).symm p = ⟨p.1, p.2⟩ := rfl
@[simp] theorem inl_fst_add_inr_snd (x : BimoduleSemidirect lA rA) :
    inl x.algPart + inr x.modPart = x := BimoduleSemidirect.ext (add_zero _) (zero_add _)
end Linear

section Ring
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] {lA rA : A →ₗ[R] Module.End R V}

/-- Semidirect multiplication `(a, u) * (b, v) = (a * b, lA a v + rA b u)` on
`BimoduleSemidirect lA rA`. -/
instance instMul : Mul (BimoduleSemidirect lA rA) where
  mul x y := ⟨x.algPart * y.algPart, lA x.algPart y.modPart + rA y.algPart x.modPart⟩

@[simp, grind =] theorem mul_algPart (x y : BimoduleSemidirect lA rA) :
    (x * y).algPart = x.algPart * y.algPart := rfl
@[simp, grind =] theorem mul_modPart (x y : BimoduleSemidirect lA rA) :
    (x * y).modPart = lA x.algPart y.modPart + rA y.algPart x.modPart := rfl

/-- Distributive non-unital nonassociative ring structure on `BimoduleSemidirect lA rA`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BimoduleSemidirect lA rA) where
  left_distrib x y z := BimoduleSemidirect.ext (mul_add _ _ _) <| by
    simp only [mul_modPart, add_algPart, add_modPart, map_add, LinearMap.add_apply]; abel
  right_distrib x y z := BimoduleSemidirect.ext (add_mul _ _ _) <| by
    simp only [mul_modPart, add_algPart, add_modPart, map_add, LinearMap.add_apply]; abel
  zero_mul x := BimoduleSemidirect.ext (zero_mul _) <| by simp
  mul_zero x := BimoduleSemidirect.ext (mul_zero _) <| by simp

/-- Scalar-tower compatibility `(r • x) * y = r • (x * y)` on `BimoduleSemidirect lA rA`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (BimoduleSemidirect lA rA) (BimoduleSemidirect lA rA) where
  smul_assoc r x y := BimoduleSemidirect.ext (smul_mul_assoc r _ _) <| by simp [smul_add]
/-- Scalar-commutativity `r • (x * y) = x * (r • y)` on `BimoduleSemidirect lA rA`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (BimoduleSemidirect lA rA) (BimoduleSemidirect lA rA) where
  smul_comm r x y := BimoduleSemidirect.ext (mul_smul_comm r _ _).symm <| by simp [smul_add]

@[simp, grind =] theorem inl_mul_inl (a b : A) :
    (inl a : BimoduleSemidirect lA rA) * inl b = inl (a * b) := by ext <;> simp
@[simp, grind =] theorem inl_mul_inr (a : A) (v : V) :
    (inl a : BimoduleSemidirect lA rA) * inr v = inr (lA a v) := by ext <;> simp
@[simp, grind =] theorem inr_mul_inl (v : V) (b : A) :
    (inr v : BimoduleSemidirect lA rA) * inl b = inr (rA b v) := by ext <;> simp
@[simp, grind =] theorem inr_mul_inr (u v : V) :
    (inr u : BimoduleSemidirect lA rA) * inr v = 0 := by ext <;> simp
@[simp] theorem symmMul_inl_inl (a b : A) :
    LeftNovikovRing.symmMul (inl a : BimoduleSemidirect lA rA) (inl b) =
      inl (LeftNovikovRing.symmMul a b) := by ext <;> simp [LeftNovikovRing.symmMul_def]
@[simp] theorem symmMul_inl_inr (a : A) (v : V) :
    LeftNovikovRing.symmMul (inl a : BimoduleSemidirect lA rA) (inr v) =
      inr (lA a v + rA a v) := by ext <;> simp [LeftNovikovRing.symmMul_def]
@[simp] theorem symmMul_inr_inl (v : V) (a : A) :
    LeftNovikovRing.symmMul (inr v : BimoduleSemidirect lA rA) (inl a) =
      inr (rA a v + lA a v) := by ext <;> simp [LeftNovikovRing.symmMul_def]
@[simp] theorem symmMul_inr_inr (u v : V) :
    LeftNovikovRing.symmMul (inr u : BimoduleSemidirect lA rA) (inr v) = 0 := by
  ext <;> simp [LeftNovikovRing.symmMul_def]
end Ring
end BimoduleSemidirect

section BimoduleSemidirectNovikov
variable {R A V : Type*} [CommRing R] [LeftNovikovRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Left Novikov ring structure on `BimoduleSemidirect lA rA` induced by an Osborn Novikov
bimodule `(V, lA, rA)`. -/
instance BimoduleSemidirect.instLeftNovikovRing {lA rA : A →ₗ[R] Module.End R V}
    [h : IsBimodule lA rA] : LeftNovikovRing (BimoduleSemidirect lA rA) where
  assoc_symm' x y z :=
      BimoduleSemidirect.ext (LeftPreLieRing.assoc_symm x.algPart y.algPart z.algPart) <| by
    obtain ⟨a, u⟩ := x; obtain ⟨b, v⟩ := y; obtain ⟨c, w⟩ := z
    have h1 := h.lA_comm_mul a b w; rw [map_sub, LinearMap.sub_apply] at h1
    have h2 := h.lA_rA_comm a c v; have h3 := h.lA_rA_comm b c u
    simp only [associator_apply, BimoduleSemidirect.sub_modPart, BimoduleSemidirect.mul_modPart,
      BimoduleSemidirect.mul_algPart, map_add]; grind
  mul_right_comm' x y z :=
      BimoduleSemidirect.ext (LeftNovikovRing.mul_right_comm x.algPart y.algPart z.algPart) <| by
    obtain ⟨a, u⟩ := x; obtain ⟨b, v⟩ := y; obtain ⟨c, w⟩ := z
    have h1 := h.lA_mul a b w; have h2 := h.lA_mul a c v; have h3 := h.rA_comm c b u
    simp only [BimoduleSemidirect.mul_modPart, BimoduleSemidirect.mul_algPart, map_add]; grind

/-- **Semidirect product characterization of Osborn Novikov bimodules**: `(V, lA, rA)` is a
bimodule over `A` if and only if `BimoduleSemidirect lA rA` satisfies `IsLeftNovikovMul`. -/
theorem isBimodule_iff_isLeftNovikovMul_bimoduleSemidirect (lA rA : A →ₗ[R] Module.End R V) :
    IsBimodule lA rA ↔ LeftNovikovRing.IsLeftNovikovMul (BimoduleSemidirect lA rA) := by
  refine ⟨fun _ ↦ LeftNovikovRing.IsLeftNovikovMul.of_leftNovikovRing, fun h ↦ ?_⟩
  let inl : A →ₗ[R] BimoduleSemidirect lA rA := BimoduleSemidirect.inl
  let inr : V →ₗ[R] BimoduleSemidirect lA rA := BimoduleSemidirect.inr
  refine { lA_comm_mul := fun a b v ↦ ?_, lA_rA_comm := fun a b v ↦ ?_,
           lA_mul := fun a b v ↦ ?_, rA_comm := fun a b v ↦ ?_ }
  · have eq := congrArg BimoduleSemidirect.modPart (h.assoc_symm (inl a) (inl b) (inr v))
    simp only [inl, inr, associator_apply, BimoduleSemidirect.inl_mul_inl,
      BimoduleSemidirect.inl_mul_inr, BimoduleSemidirect.sub_modPart,
      BimoduleSemidirect.inr_modPart] at eq
    rw [map_sub, LinearMap.sub_apply]; grind
  · have eq := congrArg BimoduleSemidirect.modPart (h.assoc_symm (inl a) (inr v) (inl b))
    simp only [inl, inr, associator_apply, BimoduleSemidirect.inl_mul_inr,
      BimoduleSemidirect.inr_mul_inl, BimoduleSemidirect.inl_mul_inl,
      BimoduleSemidirect.sub_modPart, BimoduleSemidirect.inr_modPart] at eq; grind
  · simpa only [inl, inr, BimoduleSemidirect.inl_mul_inl, BimoduleSemidirect.inl_mul_inr,
      BimoduleSemidirect.inr_mul_inl, BimoduleSemidirect.inr_modPart] using
      congrArg BimoduleSemidirect.modPart (h.mul_right_comm (inl a) (inl b) (inr v))
  · simpa only [inl, inr, BimoduleSemidirect.inr_mul_inl, BimoduleSemidirect.inr_modPart] using
      congrArg BimoduleSemidirect.modPart (h.mul_right_comm (inr v) (inl b) (inl a))
end BimoduleSemidirectNovikov

section BimoduleSemidirectLeftNovikovAlgebra
variable {R A V : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
  [AddCommGroup V] [Module R V]
/-- Left Novikov `R`-algebra structure on `BimoduleSemidirect lA rA` induced by an Osborn Novikov
bimodule `(V, lA, rA)`. -/
instance BimoduleSemidirect.instLeftNovikovAlgebra {lA rA : A →ₗ[R] Module.End R V}
    [IsBimodule lA rA] : LeftNovikovAlgebra R (BimoduleSemidirect lA rA) where
end BimoduleSemidirectLeftNovikovAlgebra

/-! ### 5. Contragredient representation and Hong–Bai–Guo dual Novikov bimodules -/

section DualRep
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Contragredient (negative transpose) linear action
`φ^* : A →ₗ[R] Module.End R (Module.Dual R V)` defined by `(dualRep φ a f) v = -f (φ a v)`. -/
def dualRep (φ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun a := -(φ a).dualMap
  map_add' a b := by ext f v; simp [add_comm]
  map_smul' r a := by ext f v; simp

/-- Definitional characterization of `LeftNovikovAlgebra.dualRep` via `LinearMap.dualMap`. -/
theorem dualRep_def (φ : A →ₗ[R] Module.End R V) (a : A) : dualRep φ a = -(φ a).dualMap := rfl
@[simp, grind =] theorem dualRep_apply (φ : A →ₗ[R] Module.End R V) (a : A) (f : Module.Dual R V)
    (v : V) : dualRep φ a f v = -f (φ a v) := rfl
@[simp] theorem dualRep_add (φ ψ : A →ₗ[R] Module.End R V) :
    dualRep (φ + ψ) = dualRep φ + dualRep ψ := by ext a f v; simp; abel
@[simp] theorem dualRep_neg (φ : A →ₗ[R] Module.End R V) : dualRep (-φ) = -dualRep φ := by
  ext a f v; simp
@[simp] theorem dualRep_zero : dualRep (0 : A →ₗ[R] Module.End R V) = 0 := by ext a f v; simp
@[simp] theorem dualRep_sub (φ ψ : A →ₗ[R] Module.End R V) :
    dualRep (φ - ψ) = dualRep φ - dualRep ψ := by ext a f v; simp; abel
@[simp] theorem dualRep_smul (r : R) (φ : A →ₗ[R] Module.End R V) :
    dualRep (r • φ) = r • dualRep φ := by ext a f v; simp [mul_neg]

/-- **Abelian semidirect product `A ⋉_{(l_A + r_A)^*, -r_A^*} V^*`** associated to a dual Novikov
bimodule. -/
abbrev DualBimoduleSemidirect (lA rA : A →ₗ[R] Module.End R V) :=
  BimoduleSemidirect (dualRep (lA + rA)) (-dualRep rA)
end DualRep

section DualBimodule
variable {R A V W : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **Hong–Bai–Guo dual Novikov bimodule**: if `(V, lA, rA)` is an Osborn Novikov bimodule over
`A`, then `(Module.Dual R V, lA^* + rA^*, -rA^*)` is also an Osborn Novikov bimodule over `A`. -/
instance instIsBimoduleDual {lA rA : A →ₗ[R] Module.End R V} [h : IsBimodule lA rA] :
    IsBimodule (dualRep lA + dualRep rA) (-dualRep rA) where
  lA_comm_mul a b f := by
    ext v
    have hm := IsBimodule.add_action_comm_mul (lA := lA) (rA := rA) a b v
    have hf := congrArg f hm
    simp only [LinearMap.add_apply, map_add, map_sub, LinearMap.sub_apply] at hf
    simp only [LinearMap.add_apply, LinearMap.sub_apply, dualRep_apply, map_add, map_sub]; grind
  lA_rA_comm a b f := by
    ext v
    have h1 := h.lA_rA_comm a b v; have h2 := h.rA_comm a b v
    have key : -(rA b (lA a v) + rA b (rA a v)) + (lA a (rA b v) + rA a (rA b v)) =
        rA (a * b) v - rA a (rA b v) := by grind
    have hf := congrArg f key
    simp only [map_add, map_neg, map_sub] at hf
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, dualRep_apply,
      neg_neg, map_add]; grind
  lA_mul a b f := by
    ext v
    have hm := IsBimodule.add_action_mul (lA := lA) (rA := rA) a b v
    simp only [LinearMap.add_apply] at hm
    simp only [LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply, neg_neg]
    rw [← neg_add, ← map_add, ← neg_add, ← map_add, hm]
  rA_comm a b f := by
    ext v; simp only [LinearMap.neg_apply, dualRep_apply, neg_neg, h.rA_comm b a v]

/-- Summed-action form `(Module.Dual R V, (lA + rA)^*, -rA^*)` of the dual Novikov bimodule. -/
instance instIsBimoduleDualAdd {lA rA : A →ₗ[R] Module.End R V} [IsBimodule lA rA] :
    IsBimodule (dualRep (lA + rA)) (-dualRep rA) := by
  rw [dualRep_add]; infer_instance

/-- Contravariant functoriality of dual bimodules along `LinearMap.dualMap`. -/
theorem IsBimoduleHom.dualMap {lV rV : A →ₗ[R] Module.End R V} {lW rW : A →ₗ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsBimoduleHom lV rV lW rW f) :
    IsBimoduleHom (dualRep lW + dualRep rW) (-dualRep rW)
      (dualRep lV + dualRep rV) (-dualRep rV) f.dualMap :=
  ⟨fun a g ↦ by ext v; simp [hf.map_lA, hf.map_rA], fun a g ↦ by ext v; simp [hf.map_rA]⟩
end DualBimodule

section Coadjoint
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]
/-- **Coadjoint semidirect product `A ⋉_{L_{A, ⋆}^*, -R_A^*} A^*`** on `A` and `Module.Dual R A`. -/
abbrev CoadjointSemidirect :=
  BimoduleSemidirect (dualRep (mulSymm R (A := A))) (-dualRep (mulRight R (A := A)))
end Coadjoint

section CoadjointNovikov
variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]
/-- **Coadjoint Novikov bimodule `(A^*, L_{A, ⋆}^*, -R_A^*)`** of a left Novikov `R`-algebra `A`. -/
instance instIsBimoduleCoadjoint :
    IsBimodule (dualRep (mulSymm R (A := A))) (-dualRep (mulRight R (A := A))) := by
  rw [mulSymm_def, dualRep_add]; infer_instance
end CoadjointNovikov

/-! ### 6. Weighted $\mathcal{O}$-operators, Rota–Baxter operators, and weight normalization -/

section OOperators
variable {R A M V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [AddCommGroup V] [Module R V]

/-- **Weighted $\mathcal{O}$-operator (relative Rota–Baxter operator) of weight `lam`**: an
`R`-linear map `α : M →ₗ[R] A` satisfying
`α u * α v = α (lA (α u) v + rA (α v) u + lam • (u * v))`. -/
def IsOOperator (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) : Prop :=
  ∀ u v : M, α u * α v = α (lA (α u) v + rA (α v) u + lam • (u * v))
/-- Definitional unfolding of `LeftNovikovAlgebra.IsOOperator`. -/
theorem isOOperator_def (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) :
    IsOOperator lA rA lam α =
      ∀ u v : M, α u * α v = α (lA (α u) v + rA (α v) u + lam • (u * v)) := rfl
@[simp, grind =] theorem isOOperator_iff {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} :
    IsOOperator lA rA lam α ↔
      ∀ u v : M, α u * α v = α (lA (α u) v + rA (α v) u + lam • (u * v)) := Iff.rfl
/-- The zero linear map `0 : M →ₗ[R] A` is an $\mathcal{O}$-operator of every weight `lam`. -/
theorem isOOperator_zero (lA rA : A →ₗ[R] Module.End R M) (lam : R) :
    IsOOperator lA rA lam (0 : M →ₗ[R] A) := fun _ _ ↦ by simp

/-- **Pure bimodule $\mathcal{O}$-operator** (Kupershmidt / Hong–Bai–Guo): an `R`-linear map
`α : V →ₗ[R] A` satisfying `α u * α v = α (lA (α u) v + rA (α v) u)`. -/
def IsBimoduleOOperator (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) : Prop :=
  ∀ u v : V, α u * α v = α (lA (α u) v + rA (α v) u)
/-- Definitional unfolding of `LeftNovikovAlgebra.IsBimoduleOOperator`. -/
theorem isBimoduleOOperator_def (lA rA : A →ₗ[R] Module.End R V) (α : V →ₗ[R] A) :
    IsBimoduleOOperator lA rA α = ∀ u v : V, α u * α v = α (lA (α u) v + rA (α v) u) := rfl
@[simp, grind =] theorem isBimoduleOOperator_iff {lA rA : A →ₗ[R] Module.End R V} {α : V →ₗ[R] A} :
    IsBimoduleOOperator lA rA α ↔ ∀ u v : V, α u * α v = α (lA (α u) v + rA (α v) u) := Iff.rfl
/-- The zero linear map `0 : V →ₗ[R] A` is a pure bimodule $\mathcal{O}$-operator. -/
theorem isBimoduleOOperator_zero (lA rA : A →ₗ[R] Module.End R V) :
    IsBimoduleOOperator lA rA (0 : V →ₗ[R] A) := fun _ _ ↦ by simp

/-- An $\mathcal{O}$-operator of weight `0` is equivalently a pure bimodule
$\mathcal{O}$-operator. -/
theorem isOOperator_zero_weight_iff_isBimoduleOOperator (lA rA : A →ₗ[R] Module.End R M)
    (α : M →ₗ[R] A) : IsOOperator lA rA 0 α ↔ IsBimoduleOOperator lA rA α := by simp
/-- When the multiplication on `M` is trivial, weighted $\mathcal{O}$-operators of any weight `lam`
coincide with pure bimodule $\mathcal{O}$-operators. -/
theorem isOOperator_iff_isBimoduleOOperator_of_isTrivial (lA rA : A →ₗ[R] Module.End R M)
    (lam : R) (α : M →ₗ[R] A) (htriv : LeftNovikovRing.IsTrivial M) :
    IsOOperator lA rA lam α ↔ IsBimoduleOOperator lA rA α := by simp [htriv _ _]
end OOperators

section RotaBaxter
variable (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- **Rota–Baxter operator of weight `lam`** on a (possibly nonassociative) ring `A`: an `R`-linear
endomorphism `T : Module.End R A` satisfying
`T x * T y = T (T x * y + x * T y + lam • (x * y))`. -/
def IsRotaBaxterOperator (lam : R) (T : Module.End R A) : Prop :=
  ∀ x y : A, T x * T y = T (T x * y + x * T y + lam • (x * y))
/-- Definitional unfolding of `LeftNovikovAlgebra.IsRotaBaxterOperator`. -/
theorem isRotaBaxterOperator_def (lam : R) (T : Module.End R A) :
    IsRotaBaxterOperator R lam T =
      ∀ x y : A, T x * T y = T (T x * y + x * T y + lam • (x * y)) := rfl
@[simp, grind =] theorem isRotaBaxterOperator_iff {lam : R} {T : Module.End R A} :
    IsRotaBaxterOperator R lam T ↔
      ∀ x y : A, T x * T y = T (T x * y + x * T y + lam • (x * y)) := Iff.rfl

/-- An endomorphism `T` of `A` is an $\mathcal{O}$-operator of weight `lam` associated to
`(L_A, R_A)` if and only if `T` is a Rota–Baxter operator of weight `lam`. -/
theorem isOOperator_self_iff_isRotaBaxterOperator [SMulCommClass R A A] [IsScalarTower R A A]
    (lam : R) (T : Module.End R A) :
    IsOOperator (mulLeft R (A := A)) (mulRight R (A := A)) lam T ↔
      IsRotaBaxterOperator R lam T := Iff.rfl
/-- The zero endomorphism `0 : Module.End R A` is a Rota–Baxter operator of every weight `lam`. -/
theorem isRotaBaxterOperator_zero (lam : R) : IsRotaBaxterOperator R lam (0 : Module.End R A) :=
  fun _ _ ↦ by simp
/-- On any `NonUnitalNonAssocRing A` carrying an `R`-module structure, `-LinearMap.id` is a
Rota–Baxter operator of weight `1`. -/
theorem isRotaBaxterOperator_neg_id :
    IsRotaBaxterOperator R (1 : R) (-LinearMap.id : Module.End R A) := by
  intro x y
  simp only [LinearMap.neg_apply, LinearMap.id_coe, id_eq, neg_mul, mul_neg, one_smul]; abel
end RotaBaxter

/-- **Scalar-rescaled multiplication wrapper `(M, ·_lam)`**: data-only wrapper equipping `M` with
the rescaled binary product `x * y = ⟨lam • (x.val * y.val)⟩`. -/
@[ext]
structure ScaledMul (R M : Type*) (lam : R) where
  /-- Underlying element of `M` in `ScaledMul R M lam`. -/
  val : M

namespace ScaledMul
section AddGroup
variable {R M : Type*} {lam : R}
/-- Zero element of `ScaledMul R M lam`. -/
instance instZero [Zero M] : Zero (ScaledMul R M lam) := ⟨⟨0⟩⟩
/-- Inhabited instance on `ScaledMul R M lam` given by `0`. -/
instance instInhabited [Zero M] : Inhabited (ScaledMul R M lam) := ⟨0⟩
/-- Addition on `ScaledMul R M lam` inherited from `M`. -/
instance instAdd [Add M] : Add (ScaledMul R M lam) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `ScaledMul R M lam` inherited from `M`. -/
instance instNeg [Neg M] : Neg (ScaledMul R M lam) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `ScaledMul R M lam` inherited from `M`. -/
instance instSub [Sub M] : Sub (ScaledMul R M lam) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `ScaledMul R M lam` inherited from `M`. -/
instance instSMul {S : Type*} [SMul S M] : SMul S (ScaledMul R M lam) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero M] : (0 : ScaledMul R M lam).val = 0 := rfl
@[simp, grind =] theorem add_val [Add M] (x y : ScaledMul R M lam) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val [Neg M] (x : ScaledMul R M lam) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val [Sub M] (x y : ScaledMul R M lam) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S) (x : ScaledMul R M lam) :
    (s • x).val = s • x.val := rfl

/-- Additive commutative group structure on `ScaledMul R M lam` inherited from `M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (ScaledMul R M lam) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ ScaledMul.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end AddGroup

section Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {lam : R}
/-- `R`-module structure on `ScaledMul R M lam` inherited from `M`. -/
instance instModule : Module R (ScaledMul R M lam) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ ScaledMul.ext) (fun _ _ ↦ rfl)
/-- Canonical `R`-linear unwrapping map `ScaledMul R M lam →ₗ[R] M`. -/
def toVal : ScaledMul R M lam →ₗ[R] M := ⟨⟨val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear wrapping map `M →ₗ[R] ScaledMul R M lam`. -/
def ofVal : M →ₗ[R] ScaledMul R M lam := ⟨⟨fun m ↦ ⟨m⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear equivalence `ScaledMul R M lam ≃ₗ[R] M`. -/
def equivVal : ScaledMul R M lam ≃ₗ[R] M :=
  { toFun := val, invFun := fun m ↦ ⟨m⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem toVal_apply (x : ScaledMul R M lam) : toVal x = x.val := rfl
@[simp, grind =] theorem ofVal_apply (m : M) : (ofVal m : ScaledMul R M lam).val = m := rfl
@[simp, grind =] theorem equivVal_apply (x : ScaledMul R M lam) : equivVal x = x.val := rfl
@[simp, grind =] theorem equivVal_symm_apply (m : M) :
    (equivVal : ScaledMul R M lam ≃ₗ[R] M).symm m = ⟨m⟩ := rfl
end Module

section Ring
variable {R M : Type*} [CommRing R] [NonUnitalNonAssocRing M] [Module R M] {lam : R}
/-- Rescaled multiplication `x * y = ⟨lam • (x.val * y.val)⟩` on `ScaledMul R M lam`. -/
instance instMul : Mul (ScaledMul R M lam) where mul x y := ⟨lam • (x.val * y.val)⟩
@[simp, grind =] theorem mul_val (x y : ScaledMul R M lam) :
    (x * y).val = lam • (x.val * y.val) := rfl
/-- Distributive non-unital nonassociative ring structure on `ScaledMul R M lam`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (ScaledMul R M lam) where
  left_distrib x y z := ScaledMul.ext <| by simp [mul_add, smul_add]
  right_distrib x y z := ScaledMul.ext <| by simp [add_mul, smul_add]
  zero_mul x := ScaledMul.ext <| by simp
  mul_zero x := ScaledMul.ext <| by simp

/-- Scalar-tower compatibility `(r • x) * y = r • (x * y)` on `ScaledMul R M lam`. -/
instance instIsScalarTower [IsScalarTower R M M] :
    IsScalarTower R (ScaledMul R M lam) (ScaledMul R M lam) where
  smul_assoc r x y := ScaledMul.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val
    simp only [mul_val, smul_val, smul_mul_assoc, smul_smul, mul_comm lam r]
/-- Scalar-commutativity `r • (x * y) = x * (r • y)` on `ScaledMul R M lam`. -/
instance instSMulCommClass [SMulCommClass R M M] :
    SMulCommClass R (ScaledMul R M lam) (ScaledMul R M lam) where
  smul_comm r x y := ScaledMul.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val
    simp only [mul_val, smul_val, mul_smul_comm, smul_smul, mul_comm r lam]
end Ring

section Novikov
variable {R M : Type*} [CommRing R] [LeftNovikovRing M] [LeftNovikovAlgebra R M] {lam : R}
/-- Rescaling the multiplication of a left Novikov `R`-algebra `M` yields `LeftNovikovRing`. -/
instance instLeftNovikovRing : LeftNovikovRing (ScaledMul R M lam) where
  assoc_symm' x y z := ScaledMul.ext <| by
    have h := LeftPreLieRing.assoc_symm x.val y.val z.val
    simp only [associator_apply] at h
    simp only [associator_apply, sub_val, mul_val, smul_mul_assoc, mul_smul_comm, ← smul_sub, h]
  mul_right_comm' x y z := ScaledMul.ext <| by
    simp only [mul_val, smul_mul_assoc, LeftNovikovRing.mul_right_comm x.val y.val z.val]
/-- Rescaling the multiplication of a left Novikov `R`-algebra `M` yields `LeftNovikovAlgebra`. -/
instance instLeftNovikovAlgebra : LeftNovikovAlgebra R (ScaledMul R M lam) where
end Novikov
end ScaledMul

section ScaledActionAndNormalization
section Action
variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
/-- Transports a linear action `φ : A →ₗ[R] Module.End R M` across `ScaledMul.equivVal`. -/
def scaledAction (lam : R) (φ : A →ₗ[R] Module.End R M) :
    A →ₗ[R] Module.End R (ScaledMul R M lam) where
  toFun a := ScaledMul.ofVal.comp ((φ a).comp ScaledMul.toVal)
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
/-- Definitional characterization of `LeftNovikovAlgebra.scaledAction`. -/
theorem scaledAction_def (lam : R) (φ : A →ₗ[R] Module.End R M) (a : A) :
    scaledAction lam φ a = ScaledMul.ofVal.comp ((φ a).comp ScaledMul.toVal) := rfl
@[simp, grind =] theorem scaledAction_apply_val (lam : R) (φ : A →ₗ[R] Module.End R M) (a : A)
    (x : ScaledMul R M lam) : (scaledAction lam φ a x).val = φ a x.val := rfl
end Action

section ScaledBimodule
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- Transporting an Osborn Novikov bimodule `(lA, rA)` to `ScaledMul R M lam` preserves
`IsBimodule`. -/
instance instIsBimoduleScaledAction [AddCommGroup M] [Module R M] (lam : R)
    {lA rA : A →ₗ[R] Module.End R M} [h : IsBimodule lA rA] :
    IsBimodule (scaledAction lam lA) (scaledAction lam rA) where
  lA_comm_mul a b x := ScaledMul.ext <| h.lA_comm_mul a b x.val
  lA_rA_comm a b x := ScaledMul.ext <| h.lA_rA_comm a b x.val
  lA_mul a b x := ScaledMul.ext <| h.lA_mul a b x.val
  rA_comm a b x := ScaledMul.ext <| h.rA_comm a b x.val

/-- Transporting an `R`-bilinear `A`-bimodule Novikov algebra to `ScaledMul R M lam` preserves
`IsBimoduleAlgebra`. -/
instance instIsBimoduleAlgebraScaledAction [NonUnitalNonAssocRing M] [Module R M]
    [IsScalarTower R M M] [SMulCommClass R M M] (lam : R)
    {lA rA : A →ₗ[R] Module.End R M} [h : IsBimoduleAlgebra lA rA] :
    IsBimoduleAlgebra (scaledAction lam lA) (scaledAction lam rA) where
  assoc_symm_M x y z := ScaledMul.ext <| by
    have hm := h.assoc_symm_M x.val y.val z.val; simp only [associator_apply] at hm
    simp only [associator_apply, ScaledMul.sub_val, ScaledMul.mul_val, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, hm]
  mul_right_comm_M x y z := ScaledMul.ext <| by
    simp only [ScaledMul.mul_val, smul_mul_assoc, h.mul_right_comm_M x.val y.val z.val]
  lA_mul_compat a v w := ScaledMul.ext <| by
    simp only [ScaledMul.sub_val, ScaledMul.mul_val, scaledAction_apply_val, map_smul,
      ← smul_sub, h.lA_mul_compat a v.val w.val]
  rA_mul_symm a v w := ScaledMul.ext <| by
    simp only [ScaledMul.sub_val, ScaledMul.mul_val, scaledAction_apply_val, map_smul,
      ← smul_sub, h.rA_mul_symm a v.val w.val]
  lA_mul_right_comm a v w := ScaledMul.ext <| by
    simp only [ScaledMul.mul_val, scaledAction_apply_val, h.lA_mul_right_comm a v.val w.val]
  rA_mul_assoc a v w := ScaledMul.ext <| by
    simp only [ScaledMul.mul_val, scaledAction_apply_val, map_smul, h.rA_mul_assoc a v.val w.val]

/-- **Unit-weight normalization via `ScaledMul`**: `α : M →ₗ[R] A` has weight `lam` on `M` iff
`α ∘ₗ ScaledMul.toVal` has weight `1` on `ScaledMul R M lam`. -/
theorem isOOperator_iff_scaledMul [NonUnitalNonAssocRing M] [Module R M]
    (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) :
    IsOOperator lA rA lam α ↔
      IsOOperator (scaledAction lam lA) (scaledAction lam rA) 1 (α.comp ScaledMul.toVal) :=
  ⟨fun h x y ↦ by simpa [LinearMap.comp_apply, one_smul] using h x.val y.val,
   fun h u v ↦ by simpa [LinearMap.comp_apply, one_smul] using h ⟨u⟩ ⟨v⟩⟩

/-- Scalar rescaling of a weighted $\mathcal{O}$-operator: if `α` has weight `lam`, then `c • α`
has weight `c * lam` for every `c : R`. -/
theorem IsOOperator.smul [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing M]
    [Module R M] {lA rA : A →ₗ[R] Module.End R M} {lam : R} {α : M →ₗ[R] A}
    (h : IsOOperator lA rA lam α) (c : R) :
    IsOOperator lA rA (c * lam) (c • α) := by
  intro u v; have hc : c * (c * lam) = c * lam * c := by ring
  simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, h u v, map_add, map_smul,
    smul_add, smul_smul, hc]

/-- **Unit-weight normalization by a unit scalar `u : Rˣ`**. -/
theorem isOOperator_units_iff [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing M]
    [Module R M] (lA rA : A →ₗ[R] Module.End R M) (u : Rˣ) (α : M →ₗ[R] A) :
    IsOOperator lA rA (u : R) α ↔ IsOOperator lA rA 1 ((↑u⁻¹ : R) • α) :=
  ⟨fun h ↦ by simpa [Units.inv_mul] using h.smul (↑u⁻¹ : R),
   fun h ↦ by simpa [smul_smul, Units.mul_inv] using h.smul (u : R)⟩
end ScaledBimodule

section FieldNormalization
variable {K A M : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [NonUnitalNonAssocRing M] [Module K M]
/-- **Unit-weight normalization over a field**: for `lam ≠ 0`, `α` has weight `lam` iff
`lam⁻¹ • α` has weight `1`. -/
theorem isOOperator_ne_zero_iff (lA rA : A →ₗ[K] Module.End K M) {lam : K} (α : M →ₗ[K] A)
    (hlam : lam ≠ 0) :
    IsOOperator lA rA lam α ↔ IsOOperator lA rA 1 (lam⁻¹ • α) :=
  isOOperator_units_iff lA rA (Units.mk0 lam hlam) α
end FieldNormalization
end ScaledActionAndNormalization

/-! ### 7. Graph subalgebras, descendant Novikov algebras, and non-vacuity checks -/

section GraphAndDescendant
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M]

/-- Graph `R`-linear embedding `u ↦ (α u, ⟨u⟩)` from `M` into
`SemidirectAlg (scaledAction lam lA) (scaledAction lam rA)`. -/
def oOperatorGraphMap (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) :
    M →ₗ[R] SemidirectAlg (scaledAction lam lA) (scaledAction lam rA) :=
  (SemidirectAlg.inl (lA := scaledAction lam lA) (rA := scaledAction lam rA)).comp α +
    (SemidirectAlg.inr (lA := scaledAction lam lA) (rA := scaledAction lam rA)).comp ScaledMul.ofVal

@[simp, grind =] theorem oOperatorGraphMap_algPart (lA rA : A →ₗ[R] Module.End R M) (lam : R)
    (α : M →ₗ[R] A) (u : M) : (oOperatorGraphMap lA rA lam α u).algPart = α u := by
  simp [oOperatorGraphMap]
@[simp, grind =] theorem oOperatorGraphMap_modPart (lA rA : A →ₗ[R] Module.End R M) (lam : R)
    (α : M →ₗ[R] A) (u : M) : (oOperatorGraphMap lA rA lam α u).modPart = ⟨u⟩ := by
  simp [oOperatorGraphMap]; rfl

/-- **Graph characterization of weighted $\mathcal{O}$-operators**: `α` has weight `lam` iff the
range of `oOperatorGraphMap lA rA lam α` is closed under multiplication. -/
theorem isOOperator_iff_range_oOperatorGraphMap_mul_mem (lA rA : A →ₗ[R] Module.End R M)
    (lam : R) (α : M →ₗ[R] A) :
    IsOOperator lA rA lam α ↔
      ∀ x ∈ LinearMap.range (oOperatorGraphMap lA rA lam α),
        ∀ y ∈ LinearMap.range (oOperatorGraphMap lA rA lam α),
          x * y ∈ LinearMap.range (oOperatorGraphMap lA rA lam α) := by
  constructor
  · rintro h _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨lA (α u) v + rA (α v) u + lam • (u * v), ?_⟩
    ext <;> simp [h u v]
  · intro h u v
    obtain ⟨w, hw⟩ := h _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have hw1 := congrArg SemidirectAlg.algPart hw
    have hw2 := congrArg (ScaledMul.val ∘ SemidirectAlg.modPart) hw
    simp only [oOperatorGraphMap_algPart, SemidirectAlg.mul_algPart] at hw1
    simp only [Function.comp_apply, oOperatorGraphMap_modPart, oOperatorGraphMap_algPart,
      SemidirectAlg.mul_modPart, ScaledMul.add_val, scaledAction_apply_val,
      ScaledMul.mul_val] at hw2
    rw [← hw1, hw2]

/-- Graph `NonUnitalSubalgebra` inside `SemidirectAlg (scaledAction lam lA) (scaledAction lam rA)`
determined by a weighted $\mathcal{O}$-operator `α`. -/
def IsOOperator.graphSubalgebra {lA rA : A →ₗ[R] Module.End R M} {lam : R}
    {α : M →ₗ[R] A} (hα : IsOOperator lA rA lam α) :
    NonUnitalSubalgebra R (SemidirectAlg (scaledAction lam lA) (scaledAction lam rA)) where
  __ := LinearMap.range (oOperatorGraphMap lA rA lam α)
  mul_mem' hx hy :=
    (isOOperator_iff_range_oOperatorGraphMap_mul_mem lA rA lam α).mp hα _ hx _ hy
end GraphAndDescendant

/-- **Descendant carrier `(M, *_α)` of a weighted $\mathcal{O}$-operator**: data-only wrapper
equipping `M` with `u *_α v = lA (α u) v + rA (α v) u + lam • (u * v)`. -/
@[ext]
structure OOperatorDescendant {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] (lA rA : A →ₗ[R] Module.End R M) (lam : R) (α : M →ₗ[R] A) where
  /-- Underlying element of `M` in `OOperatorDescendant lA rA lam α`. -/
  val : M

namespace OOperatorDescendant
section Ring
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] {lA rA : A →ₗ[R] Module.End R M} {lam : R}
  {α : M →ₗ[R] A}

/-- Zero element of `OOperatorDescendant lA rA lam α`. -/
instance instZero : Zero (OOperatorDescendant lA rA lam α) := ⟨⟨0⟩⟩
/-- Inhabited instance on `OOperatorDescendant lA rA lam α` given by `0`. -/
instance instInhabited : Inhabited (OOperatorDescendant lA rA lam α) := ⟨0⟩
/-- Addition on `OOperatorDescendant lA rA lam α` inherited from `M`. -/
instance instAdd : Add (OOperatorDescendant lA rA lam α) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `OOperatorDescendant lA rA lam α` inherited from `M`. -/
instance instNeg : Neg (OOperatorDescendant lA rA lam α) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `OOperatorDescendant lA rA lam α` inherited from `M`. -/
instance instSub : Sub (OOperatorDescendant lA rA lam α) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar action on `OOperatorDescendant lA rA lam α` inherited from `M`. -/
instance instSMul {S : Type*} [SMul S M] : SMul S (OOperatorDescendant lA rA lam α) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩
/-- Descendant multiplication `x * y = ⟨lA (α x.val) y.val + rA (α y.val) x.val +
lam • (x.val * y.val)⟩`. -/
instance instMul : Mul (OOperatorDescendant lA rA lam α) where
  mul x y := ⟨lA (α x.val) y.val + rA (α y.val) x.val + lam • (x.val * y.val)⟩

@[simp, grind =] theorem zero_val : (0 : OOperatorDescendant lA rA lam α).val = 0 := rfl
@[simp, grind =] theorem add_val (x y : OOperatorDescendant lA rA lam α) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem neg_val (x : OOperatorDescendant lA rA lam α) : (-x).val = -x.val := rfl
@[simp, grind =] theorem sub_val (x y : OOperatorDescendant lA rA lam α) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem smul_val {S : Type*} [SMul S M] (s : S)
    (x : OOperatorDescendant lA rA lam α) : (s • x).val = s • x.val := rfl
@[simp, grind =] theorem mul_val (x y : OOperatorDescendant lA rA lam α) :
    (x * y).val = lA (α x.val) y.val + rA (α y.val) x.val + lam • (x.val * y.val) := rfl

/-- Additive commutative group structure on `OOperatorDescendant lA rA lam α`. -/
instance instAddCommGroup : AddCommGroup (OOperatorDescendant lA rA lam α) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ OOperatorDescendant.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `R`-module structure on `OOperatorDescendant lA rA lam α`. -/
instance instModule : Module R (OOperatorDescendant lA rA lam α) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ OOperatorDescendant.ext) (fun _ _ ↦ rfl)

/-- Distributive non-unital nonassociative ring structure on `OOperatorDescendant lA rA lam α`. -/
instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (OOperatorDescendant lA rA lam α) where
  left_distrib x y z := OOperatorDescendant.ext <| by
    simp only [mul_val, add_val, map_add, LinearMap.add_apply, mul_add, smul_add]; abel
  right_distrib x y z := OOperatorDescendant.ext <| by
    simp only [mul_val, add_val, map_add, LinearMap.add_apply, add_mul, smul_add]; abel
  zero_mul x := OOperatorDescendant.ext <| by simp
  mul_zero x := OOperatorDescendant.ext <| by simp

/-- Scalar-tower compatibility on `OOperatorDescendant lA rA lam α`. -/
instance instIsScalarTower [IsScalarTower R M M] :
    IsScalarTower R (OOperatorDescendant lA rA lam α) (OOperatorDescendant lA rA lam α) where
  smul_assoc r x y := OOperatorDescendant.ext <| by
    change ((r • x) * y).val = (r • (x * y)).val
    simp only [mul_val, smul_val, map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add,
      smul_smul, mul_comm lam r]
/-- Scalar-commutativity on `OOperatorDescendant lA rA lam α`. -/
instance instSMulCommClass [SMulCommClass R M M] :
    SMulCommClass R (OOperatorDescendant lA rA lam α) (OOperatorDescendant lA rA lam α) where
  smul_comm r x y := OOperatorDescendant.ext <| by
    change (r • (x * y)).val = (x * (r • y)).val
    simp only [mul_val, smul_val, map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add,
      smul_smul, mul_comm r lam]

/-- Bundled non-unital `R`-algebra homomorphism `x ↦ α x.val` from `OOperatorDescendant` to `A`. -/
def toTargetHom (hα : IsOOperator lA rA lam α) :
    OOperatorDescendant lA rA lam α →ₙₐ[R] A where
  toFun x := α x.val
  map_smul' r x := α.map_smul r x.val
  map_zero' := α.map_zero
  map_add' x y := α.map_add x.val y.val
  map_mul' x y := (hα x.val y.val).symm

@[simp, grind =] theorem toTargetHom_apply (hα : IsOOperator lA rA lam α)
    (x : OOperatorDescendant lA rA lam α) : toTargetHom hα x = α x.val := rfl
end Ring

section DescendantNovikov
variable {R A M : Type*} [CommRing R] [LeftNovikovRing A] [Module R A]
  [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
  {lA rA : A →ₗ[R] Module.End R M} [IsBimoduleAlgebra lA rA] {lam : R} {α : M →ₗ[R] A}

/-- **Descendant left Novikov ring theorem**: any weighted $\mathcal{O}$-operator `α` on an
`A`-bimodule Novikov algebra `(M, ·, lA, rA)` induces a `LeftNovikovRing` structure on
`OOperatorDescendant lA rA lam α`. -/
@[instance_reducible]
def leftNovikovRing (hα : IsOOperator lA rA lam α) :
    LeftNovikovRing (OOperatorDescendant lA rA lam α) where
  assoc_symm' x y z := OOperatorDescendant.ext <| by
    have eq := congrArg (ScaledMul.val ∘ SemidirectAlg.modPart)
      (LeftPreLieRing.assoc_symm (oOperatorGraphMap lA rA lam α x.val)
        (oOperatorGraphMap lA rA lam α y.val) (oOperatorGraphMap lA rA lam α z.val))
    simpa only [associator_apply, Function.comp_apply, SemidirectAlg.sub_modPart,
      SemidirectAlg.mul_modPart, SemidirectAlg.mul_algPart, oOperatorGraphMap_algPart,
      oOperatorGraphMap_modPart, ScaledMul.sub_val, ScaledMul.add_val, ScaledMul.mul_val,
      scaledAction_apply_val, hα x.val y.val, hα y.val z.val, hα y.val x.val, hα x.val z.val,
      sub_val, mul_val] using eq
  mul_right_comm' x y z := OOperatorDescendant.ext <| by
    have eq := congrArg (ScaledMul.val ∘ SemidirectAlg.modPart)
      (LeftNovikovRing.mul_right_comm (oOperatorGraphMap lA rA lam α x.val)
        (oOperatorGraphMap lA rA lam α y.val) (oOperatorGraphMap lA rA lam α z.val))
    simpa only [Function.comp_apply, SemidirectAlg.mul_modPart, SemidirectAlg.mul_algPart,
      oOperatorGraphMap_algPart, oOperatorGraphMap_modPart, ScaledMul.add_val, ScaledMul.mul_val,
      scaledAction_apply_val, hα x.val y.val, hα x.val z.val, mul_val] using eq
end DescendantNovikov
end OOperatorDescendant

section NonVacuity
/-- Over any nontrivial commutative ring `R`, the identity map on `R` fails the weight-`0`
Rota–Baxter identity (`1 * 1 ≠ 1 * 1 + 1 * 1`). -/
theorem not_isRotaBaxterOperator_zero_id {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsRotaBaxterOperator R (0 : R) (LinearMap.id : Module.End R R) := by
  intro h; have h1 := h 1 1
  simp only [LinearMap.id_coe, id_eq, mul_one, zero_smul, add_zero] at h1
  have h0 : (1 : R) = 0 := by
    calc (1 : R) = (1 + 1) - 1 := by ring
      _ = 1 - 1 := by rw [← h1]
      _ = 0 := sub_self 1
  exact one_ne_zero h0

/-- Over any nontrivial commutative ring `R`, `CoadjointSemidirect R A` for the bivariate
Gel'fand–Dorfman left Novikov `R`-algebra `A = GelfandDorfman (bivariateSepDerivation R) 0` is a
noncommutative, nonassociative left Novikov `R`-algebra. -/
theorem exists_mul_ne_comm_and_assoc_coadjointSemidirect {R : Type*} [CommRing R] [Nontrivial R] :
    let A := GelfandDorfman (GelfandDorfman.bivariateSepDerivation R) 0
    (∃ x y : CoadjointSemidirect R A, x * y ≠ y * x) ∧
      (∃ x y z : CoadjointSemidirect R A, (x * y) * z ≠ x * (y * z)) := by
  intro A
  obtain ⟨a, b, hab⟩ := GelfandDorfman.exists_mul_ne_comm_bivariateSep (R := R)
  obtain ⟨x, y, z, hxyz⟩ := GelfandDorfman.exists_mul_assoc_ne_bivariateSep (R := R)
  refine ⟨⟨BimoduleSemidirect.inl a, BimoduleSemidirect.inl b, fun h ↦ hab ?_⟩,
    ⟨BimoduleSemidirect.inl x, BimoduleSemidirect.inl y, BimoduleSemidirect.inl z,
      fun h ↦ hxyz ?_⟩⟩
  · simpa using congrArg BimoduleSemidirect.algPart h
  · simpa using congrArg BimoduleSemidirect.algPart h
end NonVacuity

end LeftNovikovAlgebra

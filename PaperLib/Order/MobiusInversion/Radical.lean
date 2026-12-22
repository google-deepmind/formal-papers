module

public import PaperLib.Order.Extension.LinearExtension
public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Jacobson.Basic

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.NoncommRing

/-!
# Matrix Units, Jacobson Radical, Commutators, Corners, and Idempotent Diagonalization

Finite-dimensional ring- and algebra-theoretic structure of `IncidenceAlgebra K α` on locally
finite and finite partial orders: standard matrix units and canonical basis, faithful matrix
embedding and upper-triangular realization along linear extensions, diagonal subalgebra and corner
algebra isomorphisms, the strict upper-triangular ideal, nilpotency, Jacobson radical, commutator
submodule and ideal, covering characterization of `strictIdeal ^ 2`, simultaneous conjugation
diagonalization of orthogonal idempotents, order-isomorphism functoriality, and concrete `Fin 2`
witnesses.

## Main declarations

- `stdBasis`, `stdBasis_mul_stdBasis`, `sum_stdBasis_diag`, `eq_sum_stdBasis`,
  `isIdempotentElem_stdBasis_diag`, `orthogonalIdempotents_stdBasis_diag`,
  `completeOrthogonalIdempotents_stdBasis_diag`, `equivFunLe`, `basis`, `finrank_eq_card_le`.
- `toMatrixAlgHom`, `toMatrixAlgHom_injective`, `exists_linearExtension_upperTriangular`,
  `IsDiag`, `diagPart`, `diagAlgHom`, `diagInclAlgHom`, `diagSubalgebra`, `diagSubalgebraEquiv`,
  `diagSupp`, `diagIdem`, `isIdempotentElem_diagIdem`, `cornerAlgEquivIncidenceAlgebra`.
- `strictIdeal`, `strictIdeal_pow_eq_bot`, `isNilpotent_of_mem_strictIdeal`,
  `mem_jacobson_iff_forall_mem_jacobson_diag`, `strictIdeal_le_jacobson`,
  `jacobson_eq_strictIdeal`, `quotientStrictIdealAlgEquiv`, `commutatorSubmodule`,
  `commutatorIdeal`, `commutatorSubmodule_eq_strictIdeal`, `commutatorIdeal_eq_strictIdeal`,
  `strictIdeal_sq_iff`, `strictIdeal_sq_eq_span`.
- `orthoIdemDiagConjElem`, `orthoIdemDiagUnit`, `idemDiagConjElem`, `idemDiagUnit`,
  `exists_unit_conj_eq_diagPart_of_isIdempotentElem`,
  `exists_unit_conj_isDiag_of_isIdempotentElem`, `exists_unit_conj_eq_diagPart_of_orthogonal`,
  `exists_unit_conj_isDiag_of_orthogonal`, `exists_unit_conj_isDiag_of_pairwise_orthogonal`.
- `mapOrderIso`, `strictIdeal_fin_two_ne_bot`, `strictIdeal_fin_two_sq_eq_bot`,
  `fin_two_conj_diag_witness`.
-/

@[expose] public section

open Finset

namespace IncidenceAlgebra

private lemma sum_apply_entry {K α ι : Type*} [AddCommMonoid K] [LE α]
    (s : Finset ι) (g : ι → IncidenceAlgebra K α) (a b : α) :
    (∑ i ∈ s, g i) a b = ∑ i ∈ s, g i a b := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_apply]
  | cons _ _ _ ih => simp [add_apply, ih]

/-! ### 1. Standard matrix units and finite-dimensional basis -/

section StdBasisDef
variable {K α : Type*} [Zero K] [One K] [LE α] [DecidableEq α] [DecidableLE α]

/-- Standard matrix unit $e_{x, y} \in I(\alpha, K)$: $1$ at $(x, y)$ if $x \le y$, else $0$. -/
def stdBasis (x y : α) : IncidenceAlgebra K α where
  toFun a b := if a = x ∧ b = y ∧ x ≤ y then 1 else 0
  eq_zero_of_not_le' _ _ hab := by rw [ite_eq_right_iff]; rintro ⟨rfl, rfl, h⟩; exact (hab h).elim

theorem stdBasis_def (x y : α) :
    ⇑(stdBasis (K := K) x y) = fun a b ↦ if a = x ∧ b = y ∧ x ≤ y then 1 else 0 := rfl

@[simp, grind =] theorem stdBasis_apply (x y a b : α) :
    (stdBasis x y : IncidenceAlgebra K α) a b = if a = x ∧ b = y ∧ x ≤ y then 1 else 0 := rfl

@[simp] theorem stdBasis_eq_zero_of_not_le {x y : α} (hxy : ¬ x ≤ y) :
    (stdBasis x y : IncidenceAlgebra K α) = 0 := by ext a b; simp [hxy]
end StdBasisDef

section StdBasisPreorder
variable {K α : Type*} [Preorder α]

theorem stdBasis_self_apply [Zero K] [One K] [DecidableEq α] [DecidableLE α]
    (x a b : α) : (stdBasis x x : IncidenceAlgebra K α) a b = if a = x ∧ b = x then 1 else 0 := by
  simp [stdBasis_apply]

theorem stdBasis_ne_zero [Semiring K] [Nontrivial K] [DecidableEq α] [DecidableLE α]
    {x y : α} (hxy : x ≤ y) : (stdBasis x y : IncidenceAlgebra K α) ≠ 0 := fun h ↦ by
  have h1 := congr_arg (fun f : IncidenceAlgebra K α ↦ f x y) h; simp [hxy] at h1

/-- Expansion of any element of `IncidenceAlgebra K α` in the standard matrix units. -/
theorem eq_sum_stdBasis [Fintype α] [DecidableEq α] [DecidableLE α] [Semiring K]
    (f : IncidenceAlgebra K α) : f = ∑ x : α, ∑ y : α, f x y • stdBasis x y := by
  ext a b hab
  rw [sum_apply_entry]; simp_rw [sum_apply_entry, constSMul_apply, smul_eq_mul, stdBasis_apply]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h (Finset.mem_univ b)).elim)]
  simp [hab]

/-- The diagonal matrix units sum to the multiplicative identity `1`. -/
@[simp] theorem sum_stdBasis_diag [Fintype α] [DecidableEq α] [DecidableLE α] [Semiring K] :
    ∑ x : α, (stdBasis x x : IncidenceAlgebra K α) = 1 := by
  conv_rhs => rw [eq_sum_stdBasis (1 : IncidenceAlgebra K α)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [one_apply, h.symm])
    (fun h ↦ (h (Finset.mem_univ x)).elim)]
  simp [one_apply]

variable (K α) in
/-- Linear equivalence identifying `IncidenceAlgebra K α` with `{p : α × α // p.1 ≤ p.2} → K`. -/
def equivFunLe [DecidableLE α] [Semiring K] :
    IncidenceAlgebra K α ≃ₗ[K] ({p : α × α // p.1 ≤ p.2} → K) where
  toFun f p := f p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun a b ↦ if h : a ≤ b then g ⟨(a, b), h⟩ else 0, fun _ _ hab ↦ dite_eq_right hab⟩
  left_inv f := by ext a b hab; simp [hab]
  right_inv g := by ext ⟨⟨a, b⟩, hab⟩; simp [hab]

@[simp, grind =] theorem equivFunLe_apply [DecidableLE α] [Semiring K] (f : IncidenceAlgebra K α)
    (p : {p : α × α // p.1 ≤ p.2}) : equivFunLe K α f p = f p.val.1 p.val.2 := rfl

@[simp, grind =] theorem equivFunLe_symm_apply [DecidableLE α] [Semiring K]
    (g : {p : α × α // p.1 ≤ p.2} → K) (a b : α) :
    (equivFunLe K α).symm g a b = if h : a ≤ b then g ⟨(a, b), h⟩ else 0 := rfl

variable (K α) in
/-- Canonical `K`-basis of `IncidenceAlgebra K α` indexed by `{p : α × α // p.1 ≤ p.2}`. -/
noncomputable def basis [Finite α] [DecidableLE α] [Semiring K] :
    Module.Basis {p : α × α // p.1 ≤ p.2} K (IncidenceAlgebra K α) :=
  Module.Basis.ofEquivFun (equivFunLe K α)

@[simp, grind =] theorem basis_repr_apply [Finite α] [DecidableLE α] [Semiring K]
    (f : IncidenceAlgebra K α) (p : {p : α × α // p.1 ≤ p.2}) :
    (basis K α).repr f p = f p.val.1 p.val.2 := by simp [basis]

@[simp, grind =] theorem basis_apply [Finite α] [DecidableEq α] [DecidableLE α] [Semiring K]
    (p : {p : α × α // p.1 ≤ p.2}) : basis K α p = stdBasis p.val.1 p.val.2 := by
  ext a b hab
  simp only [basis, Module.Basis.coe_ofEquivFun, equivFunLe_symm_apply, stdBasis_apply]
  rw [dite_eq_left hab]
  by_cases h : ⟨(a, b), hab⟩ = p
  · subst h; simp [hab]
  · rw [Pi.single_eq_of_ne h, ite_eq_right]; rintro ⟨rfl, rfl, -⟩; exact h rfl

/-- Over a finite preorder, `IncidenceAlgebra K α` is finitely generated (and finite-dimensional
over a field). -/
instance instModuleFinite [Finite α] [Semiring K] : Module.Finite K (IncidenceAlgebra K α) := by
  classical
  exact Module.Finite.of_basis (basis K α)

/-- `Module.finrank` of `IncidenceAlgebra K α` equals `Fintype.card {p : α × α // p.1 ≤ p.2}`. -/
theorem finrank_eq_card_le [Fintype α] [DecidableLE α] [Ring K] [StrongRankCondition K] :
    Module.finrank K (IncidenceAlgebra K α) = Fintype.card {p : α × α // p.1 ≤ p.2} :=
  Module.finrank_eq_card_basis (basis K α)

end StdBasisPreorder

section StdBasisAlg
variable {K α : Type*} [Preorder α] [LocallyFiniteOrder α] [DecidableEq α] [Semiring K]

@[simp] theorem constSMul_one_mul (c : K) (f : IncidenceAlgebra K α) :
    (c • (1 : IncidenceAlgebra K α)) * f = c • f := by
  ext a b hab; simp only [mul_apply, constSMul_apply, one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ (h (Finset.left_mem_Icc.mpr hab)).elim)]
  simp

variable [DecidableLE α]

/-- Multiplication table of standard matrix units: $e_{x, y} e_{z, w} = e_{x, w}$ when
$y = z$, $x \le y$, and $z \le w$, and $0$ otherwise. -/
@[simp] theorem stdBasis_mul_stdBasis (x y z w : α) :
    (stdBasis x y : IncidenceAlgebra K α) * stdBasis z w =
      if y = z ∧ x ≤ y ∧ z ≤ w then stdBasis x w else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, hxy, hyw⟩; ext a b _; simp only [mul_apply, stdBasis_apply]
    obtain rfl | hax := eq_or_ne a x
    · obtain rfl | hbw := eq_or_ne b w
      · rw [Finset.sum_eq_single y (fun _ _ huy ↦ by simp [huy])
          (fun hy ↦ (hy (Finset.mem_Icc.mpr ⟨hxy, hyw⟩)).elim)]
        simp [hxy, hyw, hxy.trans hyw]
      · simp only [hbw, false_and, ↓reduceIte, and_false]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp
    · simp only [hax, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  · ext a b _; simp only [mul_apply, stdBasis_apply, zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h1 h2
    · exact (h ⟨h1.2.1.symm.trans h2.1, h1.2.2, h2.2.2⟩).elim
    all_goals simp

/-- Each diagonal matrix unit `stdBasis x x` is idempotent. -/
theorem isIdempotentElem_stdBasis_diag (x : α) :
    IsIdempotentElem (stdBasis x x : IncidenceAlgebra K α) := by simp [IsIdempotentElem]

/-- The diagonal matrix units form a family of pairwise orthogonal idempotents. -/
theorem orthogonalIdempotents_stdBasis_diag :
    OrthogonalIdempotents (fun x : α ↦ (stdBasis x x : IncidenceAlgebra K α)) where
  idem := isIdempotentElem_stdBasis_diag
  ortho _ _ hxy := by simp [hxy]

/-- On a finite locally finite preorder, the diagonal matrix units are complete orthogonal
idempotents. -/
theorem completeOrthogonalIdempotents_stdBasis_diag [Fintype α] :
    CompleteOrthogonalIdempotents (fun x : α ↦ (stdBasis x x : IncidenceAlgebra K α)) where
  __ := orthogonalIdempotents_stdBasis_diag
  complete := sum_stdBasis_diag

end StdBasisAlg

/-! ### 2. Matrix embedding, diagonal algebra, and corners -/

section MatrixEmbedding
variable {K α : Type*} [PartialOrder α] [Fintype α] [LocallyFiniteOrder α] [DecidableEq α]
  [CommSemiring K]

/-- Faithful `K`-algebra embedding of `IncidenceAlgebra K α` into `Matrix α α K`. -/
def toMatrixAlgHom : IncidenceAlgebra K α →ₐ[K] Matrix α α K where
  toFun f := Matrix.of fun a b ↦ f a b
  map_one' := by ext a b; simp [Matrix.one_apply, one_apply]
  map_mul' f g := by
    ext a b; simp only [Matrix.of_apply, mul_apply, Matrix.mul_apply]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rcases not_and_or.mp (by rwa [Finset.mem_Icc] at hx) with h | h
    · rw [f.apply_eq_zero_of_not_le h, zero_mul]
    · rw [g.apply_eq_zero_of_not_le h, mul_zero]
  map_zero' := by ext a b; rfl
  map_add' _ _ := by ext a b; rfl
  commutes' c := by
    ext a b; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, constSMul_apply, one_apply]

theorem toMatrixAlgHom_def :
    ⇑(toMatrixAlgHom (K := K) (α := α)) = fun f ↦ Matrix.of fun a b ↦ f a b := rfl

@[simp, grind =] theorem toMatrixAlgHom_apply (f : IncidenceAlgebra K α) (a b : α) :
    toMatrixAlgHom f a b = f a b := rfl

theorem toMatrixAlgHom_injective : Function.Injective (toMatrixAlgHom (K := K) (α := α)) :=
  fun _ _ hfg ↦ by ext a b _; exact congr_fun (congr_fun hfg a) b

/-- Reindexing `toMatrixAlgHom f` along a linear extension produces an upper-triangular matrix. -/
theorem isUpperTriangular_reindex_toMatrixAlgHom {n : Type*} [LinearOrder n]
    {e : α ≃ n} (he : e.symm.IsLinearExtension) (f : IncidenceAlgebra K α) :
    (Matrix.reindex e e (toMatrixAlgHom f)).IsUpperTriangular := fun _ _ hji ↦ by
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, toMatrixAlgHom_apply]
  exact f.apply_eq_zero_of_not_le fun hle ↦ hji.not_ge (he hle)

/-- Every finite poset `α` admits a bijection `e : α ≃ Fin (Fintype.card α)` (inverse to a linear
extension) under which `(toMatrixAlgHom f) (e.symm i) (e.symm j) = 0` whenever `j < i`. -/
theorem exists_linearExtension_upperTriangular :
    ∃ e : α ≃ Fin (Fintype.card α), e.symm.IsLinearExtension ∧
      ∀ (f : IncidenceAlgebra K α) (i j : Fin (Fintype.card α)),
        j < i → toMatrixAlgHom f (e.symm i) (e.symm j) = 0 := by
  obtain ⟨e₀, he₀⟩ := Equiv.exists_isLinearExtension α
  exact ⟨e₀.symm, by simpa using he₀, fun f _ _ hji ↦ by
    simpa using isUpperTriangular_reindex_toMatrixAlgHom (e := e₀.symm) (by simpa using he₀) f hji⟩

end MatrixEmbedding

section Diagonal
variable {K α : Type*}

/-- An element `f : IncidenceAlgebra K α` is diagonal if all off-diagonal entries vanish. -/
def IsDiag [Zero K] [LE α] (f : IncidenceAlgebra K α) : Prop := ∀ a b : α, a ≠ b → f a b = 0

theorem isDiag_iff [Zero K] [LE α] {f : IncidenceAlgebra K α} :
    IsDiag f ↔ ∀ a b : α, a ≠ b → f a b = 0 := Iff.rfl

theorem isDiag_zero [Zero K] [LE α] : IsDiag (0 : IncidenceAlgebra K α) := fun _ _ _ ↦ rfl

theorem isDiag_one [Zero K] [One K] [Preorder α] [DecidableEq α] :
    IsDiag (1 : IncidenceAlgebra K α) := fun _ _ hab ↦ by simp [one_apply, hab]

theorem isDiag_iff_toMatrix_isDiag [PartialOrder α] [Fintype α] [LocallyFiniteOrder α]
    [DecidableEq α] [CommSemiring K] {f : IncidenceAlgebra K α} :
    IsDiag f ↔ (toMatrixAlgHom f).IsDiag := ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

theorem isDiag_stdBasis_diag [Zero K] [One K] [Preorder α] [DecidableEq α] [DecidableLE α]
    (x : α) : IsDiag (stdBasis x x : IncidenceAlgebra K α) := fun _ _ hab ↦ by
  rw [stdBasis_self_apply, ite_eq_right]; rintro ⟨rfl, rfl⟩; exact hab rfl

theorem IsDiag.add [AddZeroClass K] [LE α] {f g : IncidenceAlgebra K α}
    (hf : IsDiag f) (hg : IsDiag g) : IsDiag (f + g) := fun a b hab ↦ by
  rw [add_apply, hf a b hab, hg a b hab, add_zero]

theorem IsDiag.neg [AddGroup K] [LE α] {f : IncidenceAlgebra K α} (hf : IsDiag f) :
    IsDiag (-f) := fun a b hab ↦ by rw [neg_apply, hf a b hab, neg_zero]

theorem IsDiag.sub [AddGroup K] [LE α] {f g : IncidenceAlgebra K α}
    (hf : IsDiag f) (hg : IsDiag g) : IsDiag (f - g) := fun a b hab ↦ by
  rw [sub_apply, hf a b hab, hg a b hab, sub_zero]

theorem IsDiag.smul {M : Type*} [Zero K] [SMulZeroClass M K] [LE α] (c : M)
    {f : IncidenceAlgebra K α} (hf : IsDiag f) : IsDiag (c • f) := fun a b hab ↦ by
  rw [constSMul_apply, hf a b hab, smul_zero]

/-- Left multiplication by a diagonal element scales each row by its diagonal entry. -/
theorem IsDiag.mul_apply_left [Preorder α] [LocallyFiniteOrder α] [NonUnitalNonAssocSemiring K]
    {f : IncidenceAlgebra K α} (hf : IsDiag f) (g : IncidenceAlgebra K α) (a b : α) :
    (f * g) a b = f a a * g a b := by
  classical
  rw [mul_apply]
  by_cases hab : a ≤ b
  · exact Finset.sum_eq_single a (fun x _ h ↦ by rw [hf a x h.symm, zero_mul])
      (fun h ↦ (h (Finset.left_mem_Icc.mpr hab)).elim)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, g.apply_eq_zero_of_not_le hab, mul_zero]

/-- Right multiplication by a diagonal element scales each column by its diagonal entry. -/
theorem IsDiag.mul_apply_right [Preorder α] [LocallyFiniteOrder α] [NonUnitalNonAssocSemiring K]
    (f : IncidenceAlgebra K α) {g : IncidenceAlgebra K α} (hg : IsDiag g) (a b : α) :
    (f * g) a b = f a b * g b b := by
  classical
  rw [mul_apply]
  by_cases hab : a ≤ b
  · exact Finset.sum_eq_single b (fun x _ h ↦ by rw [hg x b h, mul_zero])
      (fun h ↦ (h (Finset.right_mem_Icc.mpr hab)).elim)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, f.apply_eq_zero_of_not_le hab, zero_mul]

theorem IsDiag.mul [Preorder α] [LocallyFiniteOrder α] [NonUnitalNonAssocSemiring K]
    {f g : IncidenceAlgebra K α} (hf : IsDiag f) (hg : IsDiag g) : IsDiag (f * g) :=
  fun a b hab ↦ by rw [hf.mul_apply_left g a b, hg a b hab, mul_zero]

/-- The diagonal support `{x : α | f x x ≠ 0}` of `f : IncidenceAlgebra K α`. -/
def diagSupp [LE α] [Fintype α] [Zero K] [DecidableEq K] (f : IncidenceAlgebra K α) : Finset α :=
  Finset.univ.filter fun x ↦ f x x ≠ 0

@[simp, grind =] theorem mem_diagSupp [LE α] [Fintype α] [Zero K] [DecidableEq K]
    {f : IncidenceAlgebra K α} {x : α} : x ∈ diagSupp f ↔ f x x ≠ 0 := by simp [diagSupp]

end Diagonal

section DiagPart
variable {K α : Type*} [Preorder α] [DecidableEq α]

/-- The diagonal part of `f : IncidenceAlgebra K α`, zeroing all off-diagonal entries. -/
def diagPart [Zero K] (f : IncidenceAlgebra K α) : IncidenceAlgebra K α where
  toFun a b := if a = b then f a a else 0
  eq_zero_of_not_le' _ _ hab := by rw [ite_eq_right_iff]; rintro rfl; exact (hab le_rfl).elim

theorem diagPart_def [Zero K] (f : IncidenceAlgebra K α) :
    ⇑(diagPart f) = fun a b ↦ if a = b then f a a else 0 := rfl

@[simp, grind =] theorem diagPart_apply [Zero K] (f : IncidenceAlgebra K α) (a b : α) :
    diagPart f a b = if a = b then f a a else 0 := rfl

theorem diagPart_self [Zero K] (f : IncidenceAlgebra K α) (a : α) :
    diagPart f a a = f a a := by simp [diagPart_apply]

theorem isDiag_diagPart [Zero K] (f : IncidenceAlgebra K α) : IsDiag (diagPart f) :=
  fun _ _ hab ↦ by simp [diagPart_apply, hab]

theorem diagPart_eq_self_iff [Zero K] {f : IncidenceAlgebra K α} : diagPart f = f ↔ IsDiag f :=
  ⟨fun h ↦ h ▸ isDiag_diagPart f, fun hf ↦ by
    ext a b _; rw [diagPart_apply]; split_ifs with h
    · subst h; rfl
    · exact (hf a b h).symm⟩

@[simp] theorem diagPart_zero [Zero K] : diagPart (0 : IncidenceAlgebra K α) = 0 := by
  ext a b _; simp

@[simp] theorem diagPart_one [Zero K] [One K] : diagPart (1 : IncidenceAlgebra K α) = 1 :=
  diagPart_eq_self_iff.mpr isDiag_one

@[simp] theorem diagPart_add [AddZeroClass K] (f g : IncidenceAlgebra K α) :
    diagPart (f + g) = diagPart f + diagPart g := by
  ext a b _; by_cases h : a = b <;> simp [add_apply, h]

theorem diagPart_eq_sum [Fintype α] [DecidableLE α] [Semiring K] (f : IncidenceAlgebra K α) :
    diagPart f = ∑ x : α, f x x • stdBasis x x := by
  conv_lhs => rw [eq_sum_stdBasis (diagPart f)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single x (fun _ _ h ↦ by simp [diagPart_apply, h.symm])
    (fun h ↦ (h (Finset.mem_univ x)).elim)]
  simp

end DiagPart

section DiagAlgebras
variable {K α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

@[simp] theorem diagPart_mul [NonUnitalNonAssocSemiring K] (f g : IncidenceAlgebra K α) :
    diagPart (f * g) = diagPart f * diagPart g := by
  ext a b _; rw [(isDiag_diagPart f).mul_apply_left (diagPart g) a b, diagPart_self,
    diagPart_apply, diagPart_apply]
  split_ifs with hab
  · subst hab; exact mul_apply_self f g a
  · simp

/-- The diagonal projection preserves idempotents. -/
theorem isIdempotentElem_diagPart [NonUnitalNonAssocSemiring K] {e : IncidenceAlgebra K α}
    (he : IsIdempotentElem e) : IsIdempotentElem (diagPart e) := by
  rw [IsIdempotentElem, ← diagPart_mul, he.eq]

variable [CommSemiring K]

/-- Diagonal projection `f ↦ (a ↦ f a a)` as a `K`-algebra homomorphism. -/
def diagAlgHom : IncidenceAlgebra K α →ₐ[K] (α → K) where
  toFun f a := f a a
  map_one' := by ext a; simp
  map_mul' f g := by ext a; exact mul_apply_self f g a
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by ext a; simp [Algebra.algebraMap_eq_smul_one, constSMul_apply]

@[simp, grind =] theorem diagAlgHom_apply (f : IncidenceAlgebra K α) (a : α) :
    diagAlgHom f a = f a a := rfl

/-- Diagonal inclusion `(α → K) →ₐ[K] IncidenceAlgebra K α`. -/
def diagInclAlgHom : (α → K) →ₐ[K] IncidenceAlgebra K α where
  toFun d :=
    ⟨fun a b ↦ if a = b then d a else 0,
      fun _ _ hab ↦ ite_eq_right_iff.mpr fun h ↦ (hab h.le).elim⟩
  map_one' := by ext a b _; simp [one_apply]
  map_mul' d₁ d₂ := by
    ext a b _
    have hd₁ : IsDiag (⟨fun a b ↦ if a = b then d₁ a else 0,
        fun _ _ hab ↦ ite_eq_right_iff.mpr fun h ↦ (hab h.le).elim⟩ : IncidenceAlgebra K α) :=
      fun _ _ hxy ↦ by simp [hxy]
    rw [hd₁.mul_apply_left]; by_cases h : a = b <;> simp [h]
  map_zero' := by ext a b _; simp
  map_add' _ _ := by ext a b _; by_cases h : a = b <;> simp [add_apply, h]
  commutes' c := by
    ext a b _; by_cases h : a = b <;> simp [Algebra.algebraMap_eq_smul_one, constSMul_apply, h]

@[simp, grind =] theorem diagInclAlgHom_apply (d : α → K) (a b : α) :
    diagInclAlgHom d a b = if a = b then d a else 0 := rfl

@[simp] theorem diagAlgHom_diagInclAlgHom (d : α → K) :
    diagAlgHom (diagInclAlgHom (K := K) (α := α) d) = d := by ext a; simp

theorem diagInclAlgHom_diagAlgHom (f : IncidenceAlgebra K α) :
    diagInclAlgHom (diagAlgHom f) = diagPart f := by ext a b _; simp

theorem diagAlgHom_surjective : Function.Surjective (diagAlgHom (K := K) (α := α)) :=
  Function.RightInverse.surjective diagAlgHom_diagInclAlgHom

theorem diagInclAlgHom_injective : Function.Injective (diagInclAlgHom (K := K) (α := α)) :=
  Function.LeftInverse.injective diagAlgHom_diagInclAlgHom

variable (K α) in
/-- The `K`-subalgebra of diagonal elements of `IncidenceAlgebra K α`. -/
def diagSubalgebra : Subalgebra K (IncidenceAlgebra K α) where
  carrier := {f | IsDiag f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isDiag_one
  add_mem' hf hg := hf.add hg
  zero_mem' := isDiag_zero
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact isDiag_one.smul c

@[simp, grind =] theorem mem_diagSubalgebra_iff {f : IncidenceAlgebra K α} :
    f ∈ diagSubalgebra K α ↔ IsDiag f := Iff.rfl

variable (K α) in
/-- `diagSubalgebra K α` is isomorphic as a `K`-algebra to `α → K`. -/
def diagSubalgebraEquiv : diagSubalgebra K α ≃ₐ[K] (α → K) where
  toFun f := diagAlgHom f.val
  invFun d := ⟨diagInclAlgHom d, mem_diagSubalgebra_iff.mpr fun _ _ hab ↦ by simp [hab]⟩
  left_inv f := Subtype.ext (by
    dsimp only; rw [diagInclAlgHom_diagAlgHom]
    exact diagPart_eq_self_iff.mpr (mem_diagSubalgebra_iff.mp f.property))
  right_inv d := diagAlgHom_diagInclAlgHom d
  map_mul' f g := map_mul diagAlgHom f.val g.val
  map_add' f g := map_add diagAlgHom f.val g.val
  map_smul' c f := map_smul diagAlgHom c f.val

@[simp, grind =] theorem diagSubalgebraEquiv_apply (f : diagSubalgebra K α) (a : α) :
    diagSubalgebraEquiv K α f a = f.val a a := rfl

@[simp, grind =] theorem diagSubalgebraEquiv_symm_apply (d : α → K) (a b : α) :
    ((diagSubalgebraEquiv K α).symm d).val a b = if a = b then d a else 0 := rfl

end DiagAlgebras

section DiagIdemAndCorner
variable {K α : Type*} [PartialOrder α] [DecidableEq α]

/-- The diagonal idempotent associated to a finite subset `s : Finset α`. -/
def diagIdem [Zero K] [One K] (s : Finset α) : IncidenceAlgebra K α where
  toFun a b := if a = b ∧ a ∈ s then 1 else 0
  eq_zero_of_not_le' _ _ hab := by rw [ite_eq_right_iff]; rintro ⟨rfl, -⟩; exact (hab le_rfl).elim

theorem diagIdem_def [Zero K] [One K] (s : Finset α) :
    ⇑(diagIdem (K := K) s) = fun a b ↦ if a = b ∧ a ∈ s then 1 else 0 := rfl

@[simp, grind =] theorem diagIdem_apply [Zero K] [One K] (s : Finset α) (a b : α) :
    (diagIdem s : IncidenceAlgebra K α) a b = if a = b ∧ a ∈ s then 1 else 0 := rfl

theorem isDiag_diagIdem [Zero K] [One K] (s : Finset α) :
    IsDiag (diagIdem s : IncidenceAlgebra K α) := fun _ _ hab ↦ by simp [hab]

@[simp] theorem diagIdem_empty [Zero K] [One K] :
    (diagIdem (∅ : Finset α) : IncidenceAlgebra K α) = 0 := by ext a b _; simp

@[simp] theorem diagIdem_univ [Fintype α] [Zero K] [One K] :
    (diagIdem (Finset.univ : Finset α) : IncidenceAlgebra K α) = 1 := by ext a b _; simp [one_apply]

@[simp] theorem diagIdem_singleton [Zero K] [One K] [DecidableLE α] (x : α) :
    (diagIdem ({x} : Finset α) : IncidenceAlgebra K α) = stdBasis x x := by
  ext a b _; obtain rfl | hax := eq_or_ne a x
  · by_cases hbx : a = b <;> simp [hbx, eq_comm]
  · simp [hax]

theorem diagIdem_eq_sum [DecidableLE α] [Semiring K] (s : Finset α) :
    (diagIdem s : IncidenceAlgebra K α) = ∑ x ∈ s, stdBasis x x := by
  ext a b _; rw [diagIdem_apply, sum_apply_entry]; simp_rw [stdBasis_self_apply]
  by_cases h : a = b ∧ a ∈ s
  · rcases h with ⟨rfl, has⟩
    rw [ite_eq_left ⟨rfl, has⟩, Finset.sum_eq_single a (fun _ _ hxa ↦ by simp [hxa.symm])
      (fun ha ↦ (ha has).elim)]; simp
  · rw [ite_eq_right h]; refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    split_ifs with hax
    · exact (h ⟨hax.1.trans hax.2.symm, hax.1 ▸ hx⟩).elim
    · rfl

variable [LocallyFiniteOrder α]

theorem diagIdem_mul_apply [Semiring K] (s : Finset α) (f : IncidenceAlgebra K α)
    (a b : α) : ((diagIdem s : IncidenceAlgebra K α) * f) a b = if a ∈ s then f a b else 0 := by
  rw [(isDiag_diagIdem s).mul_apply_left f a b, diagIdem_apply]; by_cases h : a ∈ s <;> simp [h]

theorem mul_diagIdem_apply [Semiring K] (f : IncidenceAlgebra K α) (s : Finset α)
    (a b : α) : (f * (diagIdem s : IncidenceAlgebra K α)) a b = if b ∈ s then f a b else 0 := by
  rw [(isDiag_diagIdem s).mul_apply_right f a b, diagIdem_apply]; by_cases h : b ∈ s <;> simp [h]

@[simp] theorem diagIdem_mul_diagIdem [Semiring K] (s t : Finset α) :
    (diagIdem s : IncidenceAlgebra K α) * diagIdem t = diagIdem (s ∩ t) := by
  ext a b _; rw [diagIdem_mul_apply, diagIdem_apply, diagIdem_apply]
  obtain rfl | hab := eq_or_ne a b
  · by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]
  · simp [hab]

theorem isIdempotentElem_diagIdem [Semiring K] (s : Finset α) :
    IsIdempotentElem (diagIdem s : IncidenceAlgebra K α) := by simp [IsIdempotentElem]

theorem diagIdem_mul_eq_zero_of_disjoint [Semiring K] {s t : Finset α} (h : Disjoint s t) :
    (diagIdem s : IncidenceAlgebra K α) * diagIdem t = 0 := by
  rw [diagIdem_mul_diagIdem, Finset.disjoint_iff_inter_eq_empty.mp h, diagIdem_empty]

theorem mem_corner_diagIdem_iff [Semiring K] {s : Finset α} {f : IncidenceAlgebra K α} :
    f ∈ Subsemigroup.corner (diagIdem s : IncidenceAlgebra K α) ↔
      ∀ a b, (a ∉ s ∨ b ∉ s) → f a b = 0 := by
  rw [Subsemigroup.mem_corner_iff (isIdempotentElem_diagIdem s)]
  refine ⟨fun ⟨hl, hr⟩ a b hab ↦ ?_, fun hf ↦ ⟨?_, ?_⟩⟩
  · rcases hab with ha | hb
    · have h := congr_arg (fun g : IncidenceAlgebra K α ↦ g a b) hl
      rw [diagIdem_mul_apply, ite_eq_right ha] at h; exact h.symm
    · have h := congr_arg (fun g : IncidenceAlgebra K α ↦ g a b) hr
      rw [mul_diagIdem_apply, ite_eq_right hb] at h; exact h.symm
  · ext a b _; rw [diagIdem_mul_apply]; split_ifs with ha
    · rfl
    · exact (hf a b (Or.inl ha)).symm
  · ext a b _; rw [mul_diagIdem_apply]; split_ifs with hb
    · rfl
    · exact (hf a b (Or.inr hb)).symm

/-- For any finite subset `s : Finset α` (not necessarily order-convex), the corner algebra cut out
by `diagIdem s` is canonically isomorphic to `IncidenceAlgebra K {x : α // x ∈ s}`. -/
def cornerAlgEquivIncidenceAlgebra [CommSemiring K] (s : Finset α) :
    (isIdempotentElem_diagIdem (K := K) s).Corner ≃ₐ[K] IncidenceAlgebra K {x : α // x ∈ s} where
  toFun f := ⟨fun x y ↦ f.val x.val y.val, fun x y hxy ↦
    apply_eq_zero_of_not_le (a := x.val) (b := y.val) hxy f.val⟩
  invFun g :=
    ⟨⟨fun a b ↦ if h : a ∈ s ∧ b ∈ s then g ⟨a, h.1⟩ ⟨b, h.2⟩ else 0, fun a b hab ↦ by
      split_ifs with h
      · exact g.apply_eq_zero_of_not_le (a := ⟨a, h.1⟩) (b := ⟨b, h.2⟩) hab
      · rfl⟩,
    (mem_corner_diagIdem_iff (K := K)).mpr fun a b hab ↦ by rcases hab with h | h <;> simp [h]⟩
  left_inv f := Subtype.ext <| IncidenceAlgebra.ext fun a b _ ↦ by
    change (if h : a ∈ s ∧ b ∈ s then f.val a b else 0) = f.val a b
    split_ifs with h
    · rfl
    · exact ((mem_corner_diagIdem_iff (K := K)).mp f.property a b (not_and_or.mp h)).symm
  right_inv g := IncidenceAlgebra.ext fun x y _ ↦ by
    change (if h : x.val ∈ s ∧ y.val ∈ s then g ⟨x.val, h.1⟩ ⟨y.val, h.2⟩ else 0) = g x y
    simp [x.property, y.property]
  map_mul' f g := IncidenceAlgebra.ext fun x y _ ↦ by
    have hsub : (Finset.Icc x y).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (Finset.Icc x.val y.val).filter (· ∈ s) := by
      ext z; simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, mem_filter]
      exact ⟨fun ⟨⟨_, hws⟩, ⟨hxw, hwy⟩, hwz⟩ ↦ ⟨⟨hwz ▸ hxw, hwz ▸ hwy⟩, hwz ▸ hws⟩,
        fun ⟨⟨hxz, hzy⟩, hzs⟩ ↦ ⟨⟨z, hzs⟩, ⟨hxz, hzy⟩, rfl⟩⟩
    change (f * g).val x.val y.val = ∑ z ∈ Finset.Icc x y, f.val x.val z.val * g.val z.val y.val
    rw [IsIdempotentElem.Corner.val_mul, mul_apply]; symm
    calc ∑ z ∈ Finset.Icc x y, f.val x.val z.val * g.val z.val y.val
        = ∑ z ∈ (Finset.Icc x y).map ⟨Subtype.val, Subtype.val_injective⟩,
            f.val x.val z * g.val z y.val := (Finset.sum_map (Finset.Icc x y)
              ⟨Subtype.val, Subtype.val_injective⟩ (fun z ↦ f.val x.val z * g.val z y.val)).symm
      _ = ∑ z ∈ (Finset.Icc x.val y.val).filter (· ∈ s), f.val x.val z * g.val z y.val := by
          rw [hsub]
      _ = ∑ z ∈ Finset.Icc x.val y.val, f.val x.val z * g.val z y.val :=
        Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzf ↦ by
          rw [(mem_corner_diagIdem_iff (K := K)).mp f.property x.val z
            (Or.inr fun hzs ↦ hzf (Finset.mem_filter.mpr ⟨hz, hzs⟩)), zero_mul]
  map_add' _ _ := IncidenceAlgebra.ext fun _ _ _ ↦ rfl
  map_smul' c f := IncidenceAlgebra.ext fun x y _ ↦ by
    change (c • f).val x.val y.val = (c • (⟨fun x y ↦ f.val x.val y.val, fun x y hxy ↦
      apply_eq_zero_of_not_le (a := x.val) (b := y.val) hxy f.val⟩ :
        IncidenceAlgebra K {x : α // x ∈ s})) x y
    rw [IsIdempotentElem.Corner.val_smul]
    simp [constSMul_apply]

@[simp, grind =] theorem cornerAlgEquivIncidenceAlgebra_apply [CommSemiring K] (s : Finset α)
    (f : (isIdempotentElem_diagIdem (K := K) s).Corner) (x y : {x : α // x ∈ s}) :
    cornerAlgEquivIncidenceAlgebra s f x y = f.val x.val y.val := rfl

@[simp, grind =] theorem cornerAlgEquivIncidenceAlgebra_symm_apply [CommSemiring K] (s : Finset α)
    (g : IncidenceAlgebra K {x : α // x ∈ s}) (a b : α) :
    ((cornerAlgEquivIncidenceAlgebra s).symm g).val a b =
      if h : a ∈ s ∧ b ∈ s then g ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := rfl

end DiagIdemAndCorner

/-! ### 3. Strict upper-triangular ideal, nilpotency, Jacobson radical, and commutators -/

section StrictIdeal
variable {K α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

section SemiringIdeal
variable [Semiring K]

variable (K α) in
/-- The two-sided ideal of `IncidenceAlgebra K α` of elements vanishing on the diagonal. -/
def strictIdeal : Ideal (IncidenceAlgebra K α) where
  carrier := {f | ∀ a : α, f a a = 0}
  add_mem' hf hg a := by rw [add_apply, hf a, hg a, add_zero]
  zero_mem' _ := rfl
  smul_mem' _ _ hg a := by rw [smul_eq_mul, mul_apply_self, hg a, mul_zero]

@[simp, grind =] theorem mem_strictIdeal_iff {f : IncidenceAlgebra K α} :
    f ∈ strictIdeal K α ↔ ∀ a : α, f a a = 0 := Iff.rfl

instance strictIdeal_isTwoSided : (strictIdeal K α).IsTwoSided where
  mul_mem_of_left _ hf a := by rw [mul_apply_self, hf a, zero_mul]

private lemma strictIdeal_sq_eq_mul :
    (strictIdeal K α) ^ 2 = strictIdeal K α * strictIdeal K α := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]

theorem stdBasis_mem_strictIdeal_of_lt [DecidableLE α] {x y : α} (hxy : x < y) :
    (stdBasis x y : IncidenceAlgebra K α) ∈ strictIdeal K α := fun _ ↦ by
  rw [stdBasis_apply, ite_eq_right]; rintro ⟨rfl, h, -⟩; exact hxy.ne h

theorem stdBasis_mem_strictIdeal_iff [DecidableLE α] [Nontrivial K] {x y : α} (hxy : x ≤ y) :
    (stdBasis x y : IncidenceAlgebra K α) ∈ strictIdeal K α ↔ x < y :=
  ⟨fun h ↦ lt_of_le_of_ne hxy fun heq ↦ by
    subst heq; have hx := mem_strictIdeal_iff.mp h x; simp at hx,
  stdBasis_mem_strictIdeal_of_lt⟩

/-- Height-filtration vanishing for powers of `strictIdeal K α`: if `f ∈ strictIdeal ^ k`, then
`f a b = 0` whenever `#{y | y < b} < #{y | y < a} + k`. -/
theorem mem_strictIdeal_pow_apply_eq_zero [Fintype α] [DecidableLT α] {k : ℕ}
    {f : IncidenceAlgebra K α} (hf : f ∈ (strictIdeal K α) ^ k) (a b : α)
    (hlt : #(Finset.univ.filter (· < b)) < #(Finset.univ.filter (· < a)) + k) :
    f a b = 0 := by
  induction k generalizing f a b with
  | zero =>
    refine f.apply_eq_zero_of_not_le fun hab ↦ (Nat.not_lt_of_ge (Finset.card_le_card ?_))
      (by simpa using hlt)
    intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact lt_of_lt_of_le hy hab
  | succ k ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun g hg _ hh ↦ ?_)
      (fun _ _ hu hv ↦ by simp [add_apply, hu, hv])
    rw [mul_apply]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hx).1 with rfl | hax
    · rw [mem_strictIdeal_iff.mp hg a, zero_mul]
    · have hcard : #(Finset.univ.filter (· < a)) < #(Finset.univ.filter (· < x)) := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact lt_trans hy hax
        · have ha : a ∈ Finset.univ.filter (· < x) := by simp [hax]
          rw [← heq] at ha; simp at ha
      rw [ih hh x b (by omega), mul_zero]

/-- On a finite partial order `α`, the `|α|`-th power of `strictIdeal K α` is zero. -/
theorem strictIdeal_pow_eq_bot [Fintype α] : (strictIdeal K α) ^ (Fintype.card α) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; ext a b _
  refine mem_strictIdeal_pow_apply_eq_zero hf a b ?_
  have hlt : #(Finset.univ.filter (· < b)) < Fintype.card α := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq; have hb : b ∈ Finset.univ.filter (· < b) := by rw [heq]; exact Finset.mem_univ b
    simp at hb
  omega

/-- Every element of `strictIdeal K α` over a finite partial order satisfies `f ^ |α| = 0`. -/
theorem pow_card_eq_zero_of_mem_strictIdeal [Fintype α] {f : IncidenceAlgebra K α}
    (hf : f ∈ strictIdeal K α) : f ^ Fintype.card α = 0 := by
  have hmem : f ^ Fintype.card α ∈ (strictIdeal K α) ^ Fintype.card α := Ideal.pow_mem_pow hf _
  rwa [strictIdeal_pow_eq_bot, Submodule.mem_bot] at hmem

/-- Every element of `strictIdeal K α` over a finite partial order is nilpotent. -/
theorem isNilpotent_of_mem_strictIdeal [Finite α] {f : IncidenceAlgebra K α}
    (hf : f ∈ strictIdeal K α) : IsNilpotent f := by
  cases nonempty_fintype α; exact ⟨Fintype.card α, pow_card_eq_zero_of_mem_strictIdeal hf⟩

omit [LocallyFiniteOrder α] in
private lemma mem_addSubmonoid_of_vanish [Finite α] [DecidableLE α]
    (M : AddSubmonoid (IncidenceAlgebra K α))
    (hgen : ∀ (x z y : α) (c : K), x < z → z < y → c • stdBasis x y ∈ M)
    {f : IncidenceAlgebra K α} (hdiag : ∀ a, f a a = 0) (hcov : ∀ a b, a ⋖ b → f a b = 0) :
    f ∈ M := by
  cases nonempty_fintype α; rw [eq_sum_stdBasis f]
  refine sum_mem fun x _ ↦ sum_mem fun y _ ↦ ?_
  by_cases hxy : x ≤ y
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · rw [hdiag x, zero_smul]; exact M.zero_mem
    · by_cases hfx : f x y = 0
      · rw [hfx, zero_smul]; exact M.zero_mem
      · have hncov : ¬ x ⋖ y := fun hc ↦ hfx (hcov x y hc)
        rw [CovBy] at hncov; push Not at hncov
        obtain ⟨z, hxz, hzy⟩ := hncov hlt; exact hgen x z y (f x y) hxz hzy
  · rw [f.apply_eq_zero_of_not_le hxy, zero_smul]; exact M.zero_mem

/-- Characterization of `(strictIdeal K α) ^ 2` on a finite poset: an element lies in
`strictIdeal ^ 2` iff it vanishes on the diagonal and on all covering pairs `a ⋖ b`. -/
theorem strictIdeal_sq_iff [Finite α] {f : IncidenceAlgebra K α} :
    f ∈ (strictIdeal K α) ^ 2 ↔ (∀ a : α, f a a = 0) ∧ ∀ a b : α, a ⋖ b → f a b = 0 := by
  classical
  refine ⟨fun hf ↦ ⟨mem_strictIdeal_iff.mp (Ideal.pow_le_self (by decide) hf), fun a b hab ↦ ?_⟩,
    fun ⟨hdiag, hcov⟩ ↦ mem_addSubmonoid_of_vanish ((strictIdeal K α) ^ 2).toAddSubmonoid
      (fun x z y c hxz hzy ↦ ?_) hdiag hcov⟩
  · rw [strictIdeal_sq_eq_mul] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh ↦ ?_)
      (fun _ _ hu hv ↦ by simp [add_apply, hu, hv])
    rw [mul_apply]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hx).1 with rfl | hax
    · rw [mem_strictIdeal_iff.mp hg a, zero_mul]
    · rcases eq_or_lt_of_le (Finset.mem_Icc.mp hx).2 with rfl | hxb
      · rw [mem_strictIdeal_iff.mp hh x, mul_zero]
      · exact (hab.2 hax hxb).elim
  · have hmul : (stdBasis x z : IncidenceAlgebra K α) * stdBasis z y = stdBasis x y := by
      simp [hxz.le, hzy.le]
    change c • stdBasis x y ∈ (strictIdeal K α) ^ 2
    rw [← hmul, ← constSMul_one_mul c, ← mul_assoc, strictIdeal_sq_eq_mul]
    exact Ideal.mul_mem_mul ((strictIdeal K α).mul_mem_left _ (stdBasis_mem_strictIdeal_of_lt hxz))
      (stdBasis_mem_strictIdeal_of_lt hzy)

end SemiringIdeal

section CommSemiringIdeal
variable [CommSemiring K]

/-- `strictIdeal K α` is the kernel of the diagonal projection `diagAlgHom`. -/
theorem strictIdeal_eq_ker_diagAlgHom :
    strictIdeal K α =
      RingHom.ker (diagAlgHom (K := K) (α := α) : IncidenceAlgebra K α →+* (α → K)) := by
  ext f; simp [RingHom.mem_ker, funext_iff]

/-- Over a finite poset, `(strictIdeal K α) ^ 2` is spanned as a `K`-submodule by the matrix units
`stdBasis x y` for pairs with a strictly intermediate element `x < z < y`. -/
theorem strictIdeal_sq_eq_span [Finite α] [DecidableLE α] :
    ((strictIdeal K α) ^ 2).restrictScalars K =
      Submodule.span K
        {h : IncidenceAlgebra K α | ∃ x z y : α, x < z ∧ z < y ∧ h = stdBasis x y} := by
  set S : Set (IncidenceAlgebra K α) := {h | ∃ x z y : α, x < z ∧ z < y ∧ h = stdBasis x y}
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨hdiag, hcov⟩ := strictIdeal_sq_iff.mp hf
    exact mem_addSubmonoid_of_vanish (Submodule.span K S).toAddSubmonoid
      (fun x z y c hxz hzy ↦
        Submodule.smul_mem _ c (Submodule.subset_span ⟨x, z, y, hxz, hzy, rfl⟩)) hdiag hcov
  · rintro h ⟨x, z, y, hxz, hzy, rfl⟩
    change (stdBasis x y : IncidenceAlgebra K α) ∈ (strictIdeal K α) ^ 2
    have hmul : (stdBasis x z : IncidenceAlgebra K α) * stdBasis z y = stdBasis x y := by
      simp [hxz.le, hzy.le]
    rw [strictIdeal_sq_eq_mul, ← hmul]
    exact Ideal.mul_mem_mul (stdBasis_mem_strictIdeal_of_lt hxz)
      (stdBasis_mem_strictIdeal_of_lt hzy)

end CommSemiringIdeal

section JacobsonAndCommutator

/-- Elementwise characterization of the Jacobson radical over any associative unital ring `K`:
`f ∈ J(I(α, K))` iff every diagonal entry `f a a` lies in `J(K)`. -/
theorem mem_jacobson_iff_forall_mem_jacobson_diag [Ring K] {f : IncidenceAlgebra K α} :
    f ∈ Ring.jacobson (IncidenceAlgebra K α) ↔ ∀ a : α, f a a ∈ Ring.jacobson K := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  simp_rw [isUnit_iff_forall_isUnit_diag, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h a c ↦ ?_, fun h g a ↦ ?_⟩
  · simpa [add_apply, mul_apply_self, constSMul_apply] using h (c • (1 : IncidenceAlgebra K α)) a
  · simpa [add_apply, mul_apply_self] using h a (g a a)

/-- Over any associative unital ring `K`, `strictIdeal K α` lies in the Jacobson radical. -/
theorem strictIdeal_le_jacobson [Ring K] :
    strictIdeal K α ≤ Ring.jacobson (IncidenceAlgebra K α) := fun _ hf ↦
  mem_jacobson_iff_forall_mem_jacobson_diag.mpr fun a ↦ by
    rw [mem_strictIdeal_iff.mp hf a]; exact Submodule.zero_mem _

/-- Over any division ring (in particular, any field) `K`, the Jacobson radical of
`IncidenceAlgebra K α` equals `strictIdeal K α`. -/
theorem jacobson_eq_strictIdeal [DivisionRing K] :
    Ring.jacobson (IncidenceAlgebra K α) = strictIdeal K α := by
  refine le_antisymm (fun f hf ↦ ?_) strictIdeal_le_jacobson
  rw [mem_jacobson_iff_forall_mem_jacobson_diag] at hf
  rw [mem_strictIdeal_iff]; intro a; by_contra hne
  have hunit := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hf a)) (-(f a a)⁻¹)
  rw [neg_mul, inv_mul_cancel₀ hne, add_neg_cancel] at hunit; exact not_isUnit_zero hunit

variable [CommRing K]

variable (K α) in
/-- Explicit `K`-algebra isomorphism `(IncidenceAlgebra K α ⧸ strictIdeal K α) ≃ₐ[K] (α → K)`. -/
def quotientStrictIdealAlgEquiv : (IncidenceAlgebra K α ⧸ strictIdeal K α) ≃ₐ[K] (α → K) :=
  (Ideal.quotientEquivAlgOfEq K (strictIdeal_eq_ker_diagAlgHom (K := K) (α := α))).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (diagAlgHom_diagInclAlgHom (K := K) (α := α)))

@[simp, grind =] theorem quotientStrictIdealAlgEquiv_mk (f : IncidenceAlgebra K α) :
    quotientStrictIdealAlgEquiv K α (Ideal.Quotient.mk (strictIdeal K α) f) = fun a ↦ f a a := rfl

@[simp, grind =] theorem quotientStrictIdealAlgEquiv_symm_apply (d : α → K) :
    (quotientStrictIdealAlgEquiv K α).symm d =
      Ideal.Quotient.mk (strictIdeal K α) (diagInclAlgHom d) := rfl

variable (K α) in
/-- The `K`-submodule of `IncidenceAlgebra K α` spanned by all ring commutators `[f, g]`. -/
def commutatorSubmodule : Submodule K (IncidenceAlgebra K α) :=
  Submodule.span K {h : IncidenceAlgebra K α | ∃ f g, h = f * g - g * f}

variable (K α) in
/-- The ideal of `IncidenceAlgebra K α` generated by all ring commutators `[f, g]`. -/
def commutatorIdeal : Ideal (IncidenceAlgebra K α) :=
  Ideal.span {h : IncidenceAlgebra K α | ∃ f g, h = f * g - g * f}

/-- On a finite poset over a commutative ring `K`, the `K`-submodule spanned by commutators
coincides with `strictIdeal K α`. -/
theorem commutatorSubmodule_eq_strictIdeal [Finite α] :
    commutatorSubmodule K α = (strictIdeal K α).restrictScalars K := by
  cases nonempty_fintype α
  classical
  refine le_antisymm ?_ fun f hf ↦ ?_
  · rw [commutatorSubmodule, Submodule.span_le]
    rintro _ ⟨f, g, rfl⟩; change f * g - g * f ∈ strictIdeal K α
    intro a; rw [sub_apply, mul_apply_self, mul_apply_self, mul_comm, sub_self]
  · rw [eq_sum_stdBasis f]
    refine Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦ ?_
    by_cases hxy : x ≤ y
    · rcases eq_or_lt_of_le hxy with rfl | hlt
      · rw [mem_strictIdeal_iff.mp hf x, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨stdBasis x x, stdBasis x y, ?_⟩)
        simp [hlt.le, hlt.ne']
    · rw [f.apply_eq_zero_of_not_le hxy, zero_smul]; exact Submodule.zero_mem _

/-- On a finite poset over a commutative ring `K`, the ideal generated by commutators coincides with
`strictIdeal K α`. -/
theorem commutatorIdeal_eq_strictIdeal [Finite α] : commutatorIdeal K α = strictIdeal K α := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨f, g, rfl⟩ a; rw [sub_apply, mul_apply_self, mul_apply_self, mul_comm, sub_self]
  · have hsub : f ∈ commutatorSubmodule K α := by rw [commutatorSubmodule_eq_strictIdeal]; exact hf
    exact (Submodule.span_le.mpr fun _ hh ↦ Ideal.subset_span hh :
      commutatorSubmodule K α ≤ (commutatorIdeal K α).restrictScalars K) hsub

end JacobsonAndCommutator
end StrictIdeal

/-! ### 4. Conjugation diagonalization of idempotents -/

section IdempotentDiagonalization
variable {K α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [Ring K]

/-- The diagonal parts of pairwise orthogonal idempotents remain pairwise orthogonal idempotents. -/
theorem ortho_diagPart {ι : Type*} {e : ι → IncidenceAlgebra K α}
    (he : OrthogonalIdempotents e) : OrthogonalIdempotents (fun i ↦ diagPart (e i)) where
  idem i := isIdempotentElem_diagPart (he.idem i)
  ortho _ _ hij := by dsimp only; rw [← diagPart_mul, he.ortho hij, diagPart_zero]

/-- Explicit conjugating element `(1 - ∑ eᵢ)(1 - ∑ diagPart eᵢ) + ∑ eᵢ · diagPart eᵢ`
simultaneously diagonalizing a finite family of pairwise orthogonal idempotents. -/
def orthoIdemDiagConjElem {ι : Type*} [Fintype ι] (e : ι → IncidenceAlgebra K α) :
    IncidenceAlgebra K α :=
  (1 - ∑ i : ι, e i) * (1 - ∑ i : ι, diagPart (e i)) + ∑ i : ι, e i * diagPart (e i)

theorem orthoIdemDiagConjElem_def {ι : Type*} [Fintype ι] (e : ι → IncidenceAlgebra K α) :
    orthoIdemDiagConjElem e =
      (1 - ∑ i : ι, e i) * (1 - ∑ i : ι, diagPart (e i)) + ∑ i : ι, e i * diagPart (e i) := rfl

@[simp] theorem orthoIdemDiagConjElem_apply_self {ι : Type*} [Fintype ι]
    {e : ι → IncidenceAlgebra K α} (he : OrthogonalIdempotents e) (a : α) :
    orthoIdemDiagConjElem e a a = 1 := by
  let s : IncidenceAlgebra K α := ∑ i : ι, e i
  have hsd : s a a * s a a = s a a := by rw [← mul_apply_self, he.isIdempotentElem_sum.eq]
  have hdiag : (∑ i : ι, diagPart (e i)) a a = s a a := by
    rw [sum_apply_entry, sum_apply_entry]; exact Finset.sum_congr rfl fun i _ ↦ diagPart_self _ a
  have hprod : (∑ i : ι, e i * diagPart (e i)) a a = s a a := by
    rw [sum_apply_entry, sum_apply_entry]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_apply_self, diagPart_self, ← mul_apply_self, (he.idem i).eq]
  rw [orthoIdemDiagConjElem, add_apply, mul_apply_self, sub_apply, sub_apply,
    one_apply, ite_eq_left rfl, hdiag, hprod]
  calc (1 - s a a) * (1 - s a a) + s a a
      = 1 - s a a - s a a + s a a * s a a + s a a := by noncomm_ring
    _ = 1 - s a a - s a a + s a a + s a a := by rw [hsd]
    _ = 1 := by abel

/-- Intertwining identity `e i * M = M * diagPart (e i)` for `M = orthoIdemDiagConjElem e`. -/
theorem mul_orthoIdemDiagConjElem {ι : Type*} [Fintype ι] {e : ι → IncidenceAlgebra K α}
    (he : OrthogonalIdempotents e) (i : ι) :
    e i * orthoIdemDiagConjElem e = orthoIdemDiagConjElem e * diagPart (e i) := by
  classical
  have hd := ortho_diagPart he
  have h1 : e i * (1 - ∑ j : ι, e j) = 0 := by
    rw [mul_sub, mul_one, he.mul_sum_of_mem (Finset.mem_univ i), sub_self]
  have h2 : (1 - ∑ j : ι, diagPart (e j)) * diagPart (e i) = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single i (fun _ _ h ↦ hd.ortho h)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), (hd.idem i).eq, sub_self]
  have h3 : e i * ∑ j : ι, e j * diagPart (e j) = e i * diagPart (e i) := by
    rw [Finset.mul_sum, Finset.sum_eq_single i
      (fun _ _ h ↦ by rw [← mul_assoc, he.ortho h.symm, zero_mul])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), ← mul_assoc, (he.idem i).eq]
  have h4 : (∑ j : ι, e j * diagPart (e j)) * diagPart (e i) = e i * diagPart (e i) := by
    rw [Finset.sum_mul, Finset.sum_eq_single i
      (fun _ _ h ↦ by rw [mul_assoc, hd.ortho h, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), mul_assoc, (hd.idem i).eq]
  calc e i * orthoIdemDiagConjElem e
      = (e i * (1 - ∑ j : ι, e j)) * (1 - ∑ j : ι, diagPart (e j)) +
          e i * ∑ j : ι, e j * diagPart (e j) := by simp [orthoIdemDiagConjElem, mul_add, mul_assoc]
    _ = e i * diagPart (e i) := by rw [h1, zero_mul, zero_add, h3]
    _ = (1 - ∑ j : ι, e j) * ((1 - ∑ j : ι, diagPart (e j)) * diagPart (e i)) +
          (∑ j : ι, e j * diagPart (e j)) * diagPart (e i) := by rw [h2, mul_zero, zero_add, h4]
    _ = orthoIdemDiagConjElem e * diagPart (e i) := by
        simp [orthoIdemDiagConjElem, add_mul, mul_assoc]

/-- Explicit unit simultaneously conjugating a finite family of orthogonal idempotents to their
diagonal parts. -/
noncomputable def orthoIdemDiagUnit {ι : Type*} [Fintype ι] {e : ι → IncidenceAlgebra K α}
    (he : OrthogonalIdempotents e) : (IncidenceAlgebra K α)ˣ :=
  unitOfDiag (f := orthoIdemDiagConjElem e) fun a ↦ by
    rw [orthoIdemDiagConjElem_apply_self he a]; exact isUnit_one

@[simp, grind =] theorem coe_orthoIdemDiagUnit {ι : Type*} [Fintype ι]
    {e : ι → IncidenceAlgebra K α} (he : OrthogonalIdempotents e) :
    (orthoIdemDiagUnit he : IncidenceAlgebra K α) = orthoIdemDiagConjElem e := rfl

theorem inv_mul_mul_orthoIdemDiagUnit {ι : Type*} [Fintype ι]
    {e : ι → IncidenceAlgebra K α} (he : OrthogonalIdempotents e) (i : ι) :
    (↑(orthoIdemDiagUnit he)⁻¹ : IncidenceAlgebra K α) * e i *
      (orthoIdemDiagUnit he : IncidenceAlgebra K α) = diagPart (e i) := by
  rw [coe_orthoIdemDiagUnit he, mul_assoc, mul_orthoIdemDiagConjElem he i, ← mul_assoc,
    ← coe_orthoIdemDiagUnit he, Units.inv_mul, one_mul]

/-- Any finite family of pairwise orthogonal idempotents is simultaneously conjugate by a single
unit to their diagonal parts. -/
theorem exists_unit_conj_eq_diagPart_of_orthogonal {ι : Type*} [Finite ι]
    {e : ι → IncidenceAlgebra K α} (he : OrthogonalIdempotents e) :
    ∃ u : (IncidenceAlgebra K α)ˣ, ∀ i : ι,
      (↑u⁻¹ : IncidenceAlgebra K α) * e i * (u : IncidenceAlgebra K α) = diagPart (e i) := by
  cases nonempty_fintype ι; exact ⟨orthoIdemDiagUnit he, inv_mul_mul_orthoIdemDiagUnit he⟩

/-- Any finite family of pairwise orthogonal idempotents is simultaneously diagonalizable by
conjugation with a single unit. -/
theorem exists_unit_conj_isDiag_of_orthogonal {ι : Type*} [Finite ι]
    {e : ι → IncidenceAlgebra K α} (he : OrthogonalIdempotents e) :
    ∃ u : (IncidenceAlgebra K α)ˣ, ∀ i : ι,
      IsDiag ((↑u⁻¹ : IncidenceAlgebra K α) * e i * (u : IncidenceAlgebra K α)) := by
  cases nonempty_fintype ι
  exact ⟨orthoIdemDiagUnit he, fun i ↦ by
    rw [inv_mul_mul_orthoIdemDiagUnit he i]; exact isDiag_diagPart (e i)⟩

/-- Unbundled form of `exists_unit_conj_isDiag_of_orthogonal` (e.g., for `ι = Fin s`). -/
theorem exists_unit_conj_isDiag_of_pairwise_orthogonal {ι : Type*} [Finite ι]
    {e : ι → IncidenceAlgebra K α} (hidem : ∀ i : ι, IsIdempotentElem (e i))
    (hortho : ∀ i j : ι, i ≠ j → e i * e j = 0) :
    ∃ u : (IncidenceAlgebra K α)ˣ, ∀ i : ι,
      IsDiag ((↑u⁻¹ : IncidenceAlgebra K α) * e i * (u : IncidenceAlgebra K α)) :=
  exists_unit_conj_isDiag_of_orthogonal ⟨hidem, hortho⟩

/-- Explicit conjugating element `(1 - e)(1 - diagPart e) + e · diagPart e` for an idempotent. -/
def idemDiagConjElem (e : IncidenceAlgebra K α) : IncidenceAlgebra K α :=
  (1 - e) * (1 - diagPart e) + e * diagPart e

theorem idemDiagConjElem_eq_ortho (e : IncidenceAlgebra K α) :
    idemDiagConjElem e = orthoIdemDiagConjElem (fun _ : Unit ↦ e) := by
  simp [idemDiagConjElem, orthoIdemDiagConjElem]

/-- Explicit unit of `IncidenceAlgebra K α` conjugating an idempotent `e` to `diagPart e`. -/
noncomputable def idemDiagUnit {e : IncidenceAlgebra K α} (he : IsIdempotentElem e) :
    (IncidenceAlgebra K α)ˣ :=
  orthoIdemDiagUnit ((OrthogonalIdempotents.unique (e := fun _ : Unit ↦ e)).mpr he)

@[simp, grind =] theorem coe_idemDiagUnit {e : IncidenceAlgebra K α} (he : IsIdempotentElem e) :
    (idemDiagUnit he : IncidenceAlgebra K α) = idemDiagConjElem e := by
  rw [idemDiagUnit, coe_orthoIdemDiagUnit, idemDiagConjElem_eq_ortho]

theorem inv_mul_mul_idemDiagUnit {e : IncidenceAlgebra K α} (he : IsIdempotentElem e) :
    (↑(idemDiagUnit he)⁻¹ : IncidenceAlgebra K α) * e * (idemDiagUnit he : IncidenceAlgebra K α) =
      diagPart e :=
  inv_mul_mul_orthoIdemDiagUnit ((OrthogonalIdempotents.unique (e := fun _ : Unit ↦ e)).mpr he) ()

/-- Every idempotent `e : IncidenceAlgebra K α` is conjugate by a unit to `diagPart e`. -/
theorem exists_unit_conj_eq_diagPart_of_isIdempotentElem {e : IncidenceAlgebra K α}
    (he : IsIdempotentElem e) :
    ∃ u : (IncidenceAlgebra K α)ˣ,
      (↑u⁻¹ : IncidenceAlgebra K α) * e * (u : IncidenceAlgebra K α) = diagPart e :=
  ⟨idemDiagUnit he, inv_mul_mul_idemDiagUnit he⟩

/-- Every idempotent `e : IncidenceAlgebra K α` is diagonalizable by conjugation with a unit. -/
theorem exists_unit_conj_isDiag_of_isIdempotentElem {e : IncidenceAlgebra K α}
    (he : IsIdempotentElem e) :
    ∃ u : (IncidenceAlgebra K α)ˣ,
      IsDiag ((↑u⁻¹ : IncidenceAlgebra K α) * e * (u : IncidenceAlgebra K α)) :=
  ⟨idemDiagUnit he, by rw [inv_mul_mul_idemDiagUnit he]; exact isDiag_diagPart e⟩

end IdempotentDiagonalization

/-! ### 5. Poset isomorphism induced algebra equivalence -/

section OrderIsoFunctor
variable {K α β γ : Type*} [CommSemiring K]
  [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
  [PartialOrder γ] [LocallyFiniteOrder γ] [DecidableEq γ]

/-- An order isomorphism `σ : α ≃o β` induces `IncidenceAlgebra K α ≃ₐ[K] IncidenceAlgebra K β`
sending `f` to `(a, b) ↦ f (σ.symm a) (σ.symm b)` and `stdBasis x y` to `stdBasis (σ x) (σ y)`. -/
def mapOrderIso (σ : α ≃o β) : IncidenceAlgebra K α ≃ₐ[K] IncidenceAlgebra K β where
  toFun f :=
    ⟨fun a b ↦ f (σ.symm a) (σ.symm b), fun _ _ hab ↦
      f.apply_eq_zero_of_not_le fun h ↦ hab (σ.symm.le_iff_le.mp h)⟩
  invFun g :=
    ⟨fun a b ↦ g (σ a) (σ b), fun _ _ hab ↦
      g.apply_eq_zero_of_not_le fun h ↦ hab (σ.le_iff_le.mp h)⟩
  left_inv f := by ext a b _; simp
  right_inv g := by ext a b _; simp
  map_mul' f g := by
    ext a b _; simp only [mul_apply, coe_mk]; symm
    refine Finset.sum_bij (fun y _ ↦ σ.symm y) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
      (fun _ _ ↦ rfl)
    · intro y hy; rw [Finset.mem_Icc] at hy ⊢; exact ⟨σ.symm.monotone hy.1, σ.symm.monotone hy.2⟩
    · intro x hx; refine ⟨σ x, ?_, σ.symm_apply_apply x⟩
      rw [Finset.mem_Icc] at hx ⊢
      exact ⟨by simpa using σ.monotone hx.1, by simpa using σ.monotone hx.2⟩
  map_add' _ _ := by ext a b _; rfl
  map_smul' c f := by ext a b _; simp [constSMul_apply]

@[simp, grind =] theorem mapOrderIso_apply (σ : α ≃o β) (f : IncidenceAlgebra K α) (a b : β) :
    mapOrderIso σ f a b = f (σ.symm a) (σ.symm b) := rfl

@[simp, grind =] theorem mapOrderIso_symm_apply (σ : α ≃o β) (g : IncidenceAlgebra K β)
    (a b : α) : (mapOrderIso σ).symm g a b = g (σ a) (σ b) := rfl

@[simp] theorem mapOrderIso_refl : mapOrderIso (K := K) (OrderIso.refl α) = AlgEquiv.refl := by
  ext f a b; rfl

@[simp] theorem mapOrderIso_symm (σ : α ≃o β) :
    (mapOrderIso (K := K) σ).symm = mapOrderIso σ.symm := by ext g a b; rfl

theorem mapOrderIso_trans (σ : α ≃o β) (τ : β ≃o γ) :
    mapOrderIso (K := K) (σ.trans τ) = (mapOrderIso σ).trans (mapOrderIso τ) := by ext f a b; rfl

@[simp] theorem mapOrderIso_stdBasis [DecidableLE α] [DecidableLE β] (σ : α ≃o β) (x y : α) :
    mapOrderIso σ (stdBasis x y : IncidenceAlgebra K α) = stdBasis (σ x) (σ y) := by
  ext a b _; simp only [mapOrderIso_apply, stdBasis_apply]
  exact if_congr (by simp [σ.symm_apply_eq, σ.le_iff_le]) rfl rfl

@[simp] theorem mapOrderIso_diagPart (σ : α ≃o β) (f : IncidenceAlgebra K α) :
    mapOrderIso σ (diagPart f) = diagPart (mapOrderIso σ f) := by
  ext a b _; exact if_congr σ.symm.injective.eq_iff rfl rfl

@[simp] theorem mapOrderIso_diagIdem (σ : α ≃o β) (s : Finset α) :
    mapOrderIso σ (diagIdem s : IncidenceAlgebra K α) = diagIdem (s.map σ.toEquiv.toEmbedding) := by
  ext a b _; simp only [mapOrderIso_apply, diagIdem_apply, Finset.mem_map, RelIso.coe_fn_toEquiv,
    Function.Embedding.coeFn_mk]
  exact if_congr ⟨fun ⟨hab, hs⟩ ↦ ⟨σ.symm.injective hab, ⟨σ.symm a, hs, σ.apply_symm_apply a⟩⟩,
    fun ⟨rfl, x, hx, hxa⟩ ↦ ⟨rfl, (by rw [← hxa, σ.symm_apply_apply] : σ.symm a = x).symm ▸ hx⟩⟩
    rfl rfl

end OrderIsoFunctor

/-! ### 6. Concrete `[Nontrivial]` witnesses on `Fin 2` (`UT₂(ℚ)`) -/

section ConcreteWitness

/-- On `Fin 2`, `strictIdeal ℚ (Fin 2)` is nontrivial, witnessed by `stdBasis 0 1`. -/
theorem strictIdeal_fin_two_ne_bot : strictIdeal ℚ (Fin 2) ≠ ⊥ := fun hbot ↦ by
  have hmem : (stdBasis (0 : Fin 2) 1 : IncidenceAlgebra ℚ (Fin 2)) ∈ strictIdeal ℚ (Fin 2) :=
    stdBasis_mem_strictIdeal_of_lt (by decide : (0 : Fin 2) < 1)
  rw [hbot, Submodule.mem_bot] at hmem
  exact stdBasis_ne_zero (K := ℚ) (by decide : (0 : Fin 2) ≤ 1) hmem

/-- On `Fin 2`, `(strictIdeal ℚ (Fin 2)) ^ 2 = ⊥`. -/
theorem strictIdeal_fin_two_sq_eq_bot : (strictIdeal ℚ (Fin 2)) ^ 2 = ⊥ := by
  simpa using strictIdeal_pow_eq_bot (K := ℚ) (α := Fin 2)

/-- Positive witness for `IsDiag`: `stdBasis 0 0` is diagonal in `UT₂(ℚ)`. -/
theorem isDiag_stdBasis_zero_fin_two :
    IsDiag (stdBasis (0 : Fin 2) 0 : IncidenceAlgebra ℚ (Fin 2)) := isDiag_stdBasis_diag 0

/-- The element `e = e_{0,0} + e_{0,1}` in `UT₂(ℚ)` is idempotent. -/
theorem isIdempotentElem_fin_two_witness :
    IsIdempotentElem (stdBasis (0 : Fin 2) 0 + stdBasis 0 1 : IncidenceAlgebra ℚ (Fin 2)) := by
  rw [IsIdempotentElem, add_mul, mul_add, mul_add]; simp

/-- Negative witness for `IsDiag`: `e_{0,0} + e_{0,1}` in `UT₂(ℚ)` is not diagonal. -/
theorem not_isDiag_idempotent_fin_two :
    ¬ IsDiag (stdBasis (0 : Fin 2) 0 + stdBasis 0 1 : IncidenceAlgebra ℚ (Fin 2)) := fun hdiag ↦ by
  have h01 := hdiag 0 1 (by decide); simp [add_apply] at h01

/-- Explicit conjugation diagonalization witness in `UT₂(ℚ)`: `u = 1 - e_{0,1}` (inverse
`1 + e_{0,1}`) conjugates the non-diagonal idempotent `e_{0,0} + e_{0,1}` to `e_{0,0}`. -/
theorem fin_two_conj_diag_witness :
    ∃ u : (IncidenceAlgebra ℚ (Fin 2))ˣ,
      (u : IncidenceAlgebra ℚ (Fin 2)) = 1 - stdBasis 0 1 ∧
      (↑u⁻¹ : IncidenceAlgebra ℚ (Fin 2)) = 1 + stdBasis 0 1 ∧
      (↑u⁻¹ : IncidenceAlgebra ℚ (Fin 2)) * (stdBasis 0 0 + stdBasis 0 1) *
          (u : IncidenceAlgebra ℚ (Fin 2)) = stdBasis 0 0 ∧
      IsDiag ((↑u⁻¹ : IncidenceAlgebra ℚ (Fin 2)) * (stdBasis 0 0 + stdBasis 0 1) *
          (u : IncidenceAlgebra ℚ (Fin 2))) := by
  have hsq : (stdBasis (0 : Fin 2) 1 : IncidenceAlgebra ℚ (Fin 2)) * stdBasis 0 1 = 0 := by simp
  let u : (IncidenceAlgebra ℚ (Fin 2))ˣ :=
    { val := 1 - stdBasis 0 1, inv := 1 + stdBasis 0 1
      val_inv := by
        calc (1 - stdBasis (0 : Fin 2) 1 : IncidenceAlgebra ℚ (Fin 2)) * (1 + stdBasis 0 1)
            = 1 - stdBasis 0 1 * stdBasis 0 1 := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero]
      inv_val := by
        calc (1 + stdBasis (0 : Fin 2) 1 : IncidenceAlgebra ℚ (Fin 2)) * (1 - stdBasis 0 1)
            = 1 - stdBasis 0 1 * stdBasis 0 1 := by noncomm_ring
          _ = 1 := by rw [hsq, sub_zero] }
  have hconj : (↑u⁻¹ : IncidenceAlgebra ℚ (Fin 2)) * (stdBasis 0 0 + stdBasis 0 1) *
      (u : IncidenceAlgebra ℚ (Fin 2)) = stdBasis 0 0 := by
    change (1 + stdBasis 0 1) * (stdBasis 0 0 + stdBasis 0 1) * (1 - stdBasis 0 1) = stdBasis 0 0
    have h1 : (1 + stdBasis (0 : Fin 2) 1 : IncidenceAlgebra ℚ (Fin 2)) *
        (stdBasis 0 0 + stdBasis 0 1) = stdBasis 0 0 + stdBasis 0 1 := by
      rw [add_mul, one_mul, mul_add]; simp
    rw [h1, mul_sub, mul_one, add_mul]; simp
  exact ⟨u, rfl, rfl, hconj, by rw [hconj]; exact isDiag_stdBasis_diag 0⟩

end ConcreteWitness
end IncidenceAlgebra

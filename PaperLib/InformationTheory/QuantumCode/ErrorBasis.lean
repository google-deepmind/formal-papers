module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Unitary Bases, Nice Error Bases, and Multi-Site Operator Products

This module develops unitary operator bases (`IsUnitaryBasis`), nice error bases (`IsErrorBasis`),
multi-site/product/reindexed operator bases (`multiOp`, `prodOp`, `reindexOp`), and concrete qubit
witnesses (`pauliFinTwoOp`, `exists_isUnitaryBasis_not_isErrorBasis`) on `Matrix α α ℂ` under
standard Lean axioms.

## Main declarations

* **Unitary bases**: `IsUnitaryBasis`, `isUnitaryBasis_iff`, `IsUnitaryBasis.conjTranspose`,
  `IsUnitaryBasis.toBasis`, `IsUnitaryBasis.toBasis_repr_apply`,
  `IsUnitaryBasis.matrix_eq_sum_trace`, `IsUnitaryBasis.matrix_eq_inv_card_smul_sum_trace`,
  `IsUnitaryBasis.matrix_eq_inv_card_smul_sum_trace_conjTranspose`,
  `IsUnitaryBasis.entry_completeness`, `IsUnitaryBasis.sum_conj_eq_trace_smul_one`,
  `IsUnitaryBasis.sum_op_mul_conjTranspose_eq_trace_smul_one`.
* **Nice error bases**: `IsErrorBasis`, `isErrorBasis_iff`, `IsErrorBasis.commPhase_mul_symm`,
  `IsErrorBasis.exists_commPhase_ne_one_of_ne_idIdx`,
  `IsErrorBasis.sum_commPhase_eq_zero_of_ne_idIdx`,
  `IsErrorBasis.existsUnique_conjTranspose_eq_smul`, `IsErrorBasis.conjIdx`,
  `IsErrorBasis.conjScalar`, `IsErrorBasis.op_conjTranspose_eq_smul`,
  `IsErrorBasis.conjTranspose_op_conjIdx`.
* **Products and reindexing**: `multiOp`, `multiCommPhase`, `isUnitaryBasis_multiOp`,
  `isErrorBasis_multiOp`, `prodOp`, `prodCommPhase`, `isUnitaryBasis_prodOp`,
  `isErrorBasis_prodOp`, `reindexOp`, `reindexCommPhase`, `isUnitaryBasis_reindexOp`,
  `isErrorBasis_reindexOp`.
* **Witnesses**: `pauliFinTwoOp`, `pauliFinTwoCommPhase`, `isUnitaryBasis_pauliFinTwo`,
  `isErrorBasis_pauliFinTwo`, `exists_isErrorBasis_fin_two`,
  `exists_not_isUnitaryBasis_fin_two`, `exists_isUnitaryBasis_not_isErrorBasis`.

## References

* ChunJun Cao, Brad Lackey, *Quantum Weight Enumerators and Tensor Networks*, arXiv:2211.02756
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Kronecker Matrix

namespace QuantumInformation

private lemma scalar_eq_one_of_smul_one {α : Type*} [DecidableEq α] (hα : Nonempty α) {c : ℂ}
    (h : c • (1 : Matrix α α ℂ) = 1) : c = 1 := by
  obtain ⟨a₀⟩ := hα; simpa using congr_fun₂ h a₀ a₀

private lemma false_of_one_eq_zero {α : Type*} [DecidableEq α] (hα : Nonempty α)
    (h10 : (1 : Matrix α α ℂ) = 0) : False := by
  obtain ⟨a₀⟩ := hα
  have h : (1 : ℂ) = 0 := by simpa using congr_fun₂ h10 a₀ a₀
  exact one_ne_zero h

/-! ### 1. Unitary bases and trace-expansion completeness -/

section UnitaryBasis

/-- A family of unitary matrices `op : ι → Matrix α α ℂ` with distinguished identity index
`idIdx : ι` is a *unitary basis* if `α` is nonempty, `|ι| = |α| ^ 2`, `op idIdx = 1`, every
`op i` lies in `Matrix.unitaryGroup α ℂ`, and distinct elements are trace-orthogonal. -/
class IsUnitaryBasis {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) : Prop where
  /-- The underlying site index type `α` is nonempty. -/
  nonempty_site : Nonempty α
  /-- The basis index cardinality equals `|α| ^ 2`. -/
  card_eq_sq : Fintype.card ι = Fintype.card α ^ 2
  /-- The distinguished index `idIdx` evaluates to the identity matrix `1`. -/
  op_idIdx : op idIdx = 1
  /-- Every operator in the basis is unitary. -/
  mem_unitaryGroup : ∀ i, op i ∈ Matrix.unitaryGroup α ℂ
  /-- Distinct basis operators are orthogonal under `Tr (Aᴴ * B)`. -/
  trace_conjTranspose_mul_ne : ∀ ⦃i j : ι⦄, i ≠ j → ((op i)ᴴ * op j).trace = 0

/-- Characterization of `IsUnitaryBasis` by its five defining conditions. -/
@[grind =]
theorem isUnitaryBasis_iff {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) :
    IsUnitaryBasis op idIdx ↔
      Nonempty α ∧ Fintype.card ι = Fintype.card α ^ 2 ∧ op idIdx = 1 ∧
        (∀ i, op i ∈ Matrix.unitaryGroup α ℂ) ∧
        (∀ ⦃i j : ι⦄, i ≠ j → ((op i)ᴴ * op j).trace = 0) :=
  ⟨fun h ↦ ⟨h.nonempty_site, h.card_eq_sq, h.op_idIdx, h.mem_unitaryGroup,
    h.trace_conjTranspose_mul_ne⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace IsUnitaryBasis

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
  {op : ι → Matrix α α ℂ} {idIdx : ι}

/-- Transfer `IsUnitaryBasis` across pointwise equality of operator families. -/
theorem of_fun_eq (hB : IsUnitaryBasis op idIdx) {op' : ι → Matrix α α ℂ} {idIdx' : ι}
    (hop : ∀ i, op' i = op i) (hid : idIdx' = idIdx) : IsUnitaryBasis op' idIdx' where
  nonempty_site := hB.nonempty_site
  card_eq_sq := hB.card_eq_sq
  op_idIdx := by rw [hop, hid, hB.op_idIdx]
  mem_unitaryGroup i := by rw [hop]; exact hB.mem_unitaryGroup i
  trace_conjTranspose_mul_ne i j hij := by rw [hop, hop]; exact hB.trace_conjTranspose_mul_ne hij

/-- Transport `IsUnitaryBasis` along equivalences of the site type and index type. -/
theorem congr (hB : IsUnitaryBasis op idIdx) {β κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype κ] (eα : α ≃ β) (eι : ι ≃ κ) :
    IsUnitaryBasis (fun k ↦ (op (eι.symm k)).reindex eα eα) (eι idIdx) where
  nonempty_site := Nonempty.map eα hB.nonempty_site
  card_eq_sq := by rw [Fintype.card_congr eι.symm, Fintype.card_congr eα.symm, hB.card_eq_sq]
  op_idIdx := by
    simp only [Equiv.symm_apply_apply, hB.op_idIdx, Matrix.reindex_apply]
    ext a b; simp [Matrix.one_apply, eα.symm.apply_eq_iff_eq]
  mem_unitaryGroup k := by
    simpa [Matrix.reindex_apply] using
      (Matrix.submatrix_equiv_mem_unitary (e₁ := eα.symm) (e₂ := eα.symm)).mpr
        (hB.mem_unitaryGroup (eι.symm k))
  trace_conjTranspose_mul_ne k l hkl := by
    have hmul :
        ((op (eι.symm k)).reindex eα eα)ᴴ * (op (eι.symm l)).reindex eα eα =
          ((op (eι.symm k))ᴴ * op (eι.symm l)).reindex eα eα := by
      rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
      rfl
    have htr :
        (((op (eι.symm k))ᴴ * op (eι.symm l)).reindex eα eα).trace =
          ((op (eι.symm k))ᴴ * op (eι.symm l)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eα.symm fun x ↦ ((op (eι.symm k))ᴴ * op (eι.symm l)) x x
    rw [hmul, htr]
    exact hB.trace_conjTranspose_mul_ne (mt (fun h ↦ eι.symm.injective h) hkl)

/-- The cardinality of the site type `α` is strictly positive. -/
theorem card_carrier_pos (hB : IsUnitaryBasis op idIdx) : 0 < Fintype.card α :=
  Fintype.card_pos_iff.mpr hB.nonempty_site

/-- The complex cast of `Fintype.card α` is nonzero. -/
theorem card_carrier_ne_zero (hB : IsUnitaryBasis op idIdx) : (Fintype.card α : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr hB.card_carrier_pos.ne'

/-- The index type `ι` is nonempty (witnessed by `idIdx`). -/
theorem nonempty_index (_hB : IsUnitaryBasis op idIdx) : Nonempty ι := ⟨idIdx⟩

/-- Expanded cardinality identity `|ι| = |α| * |α|`. -/
theorem card_index_eq_mul (hB : IsUnitaryBasis op idIdx) :
    Fintype.card ι = Fintype.card α * Fintype.card α := by rw [hB.card_eq_sq, sq]

/-- Left unitarity: `(op i)ᴴ * op i = 1`. -/
theorem conjTranspose_mul_op (hB : IsUnitaryBasis op idIdx) (i : ι) : (op i)ᴴ * op i = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (hB.mem_unitaryGroup i)

/-- Right unitarity: `op i * (op i)ᴴ = 1`. -/
theorem op_mul_conjTranspose (hB : IsUnitaryBasis op idIdx) (i : ι) : op i * (op i)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (hB.mem_unitaryGroup i)

/-- Self inner product `Tr ((op i)ᴴ * op i) = |α|`. -/
theorem trace_conjTranspose_mul_self (hB : IsUnitaryBasis op idIdx) (i : ι) :
    ((op i)ᴴ * op i).trace = (Fintype.card α : ℂ) := by
  rw [hB.conjTranspose_mul_op i, Matrix.trace_one]

/-- Self inner product `Tr (op i * (op i)ᴴ) = |α|`. -/
theorem trace_mul_conjTranspose_self (hB : IsUnitaryBasis op idIdx) (i : ι) :
    (op i * (op i)ᴴ).trace = (Fintype.card α : ℂ) := by
  rw [hB.op_mul_conjTranspose i, Matrix.trace_one]

/-- Distinct operators also satisfy `Tr (op i * (op j)ᴴ) = 0`. -/
theorem trace_mul_conjTranspose_ne (hB : IsUnitaryBasis op idIdx) {i j : ι} (hij : i ≠ j) :
    (op i * (op j)ᴴ).trace = 0 := by
  rw [Matrix.trace_mul_comm]; exact hB.trace_conjTranspose_mul_ne hij.symm

/-- Trace orthogonality `Tr ((op i)ᴴ * op j) = if i = j then |α| else 0`. -/
theorem trace_conjTranspose_mul_ite [DecidableEq ι] (hB : IsUnitaryBasis op idIdx) (i j : ι) :
    ((op i)ᴴ * op j).trace = if i = j then (Fintype.card α : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact hB.trace_conjTranspose_mul_self i
  · exact hB.trace_conjTranspose_mul_ne h

/-- Trace orthogonality `Tr (op i * (op j)ᴴ) = if i = j then |α| else 0`. -/
theorem trace_mul_conjTranspose_ite [DecidableEq ι] (hB : IsUnitaryBasis op idIdx) (i j : ι) :
    (op i * (op j)ᴴ).trace = if i = j then (Fintype.card α : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact hB.trace_mul_conjTranspose_self i
  · exact hB.trace_mul_conjTranspose_ne h

/-- The adjoint family `fun i ↦ (op i)ᴴ` is also a unitary basis. -/
theorem conjTranspose (hB : IsUnitaryBasis op idIdx) :
    IsUnitaryBasis (fun i ↦ (op i)ᴴ) idIdx where
  nonempty_site := hB.nonempty_site
  card_eq_sq := hB.card_eq_sq
  op_idIdx := by rw [hB.op_idIdx, Matrix.conjTranspose_one]
  mem_unitaryGroup i := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hB.conjTranspose_mul_op i
  trace_conjTranspose_mul_ne i j hij := by
    rw [Matrix.conjTranspose_conjTranspose]; exact hB.trace_mul_conjTranspose_ne hij

/-- Trace of the identity basis element is `|α|`. -/
theorem trace_op_idIdx (hB : IsUnitaryBasis op idIdx) :
    (op idIdx).trace = (Fintype.card α : ℂ) := by rw [hB.op_idIdx, Matrix.trace_one]

/-- Every non-identity unitary basis operator is traceless. -/
theorem trace_op_eq_zero_of_ne (hB : IsUnitaryBasis op idIdx) {i : ι} (hi : i ≠ idIdx) :
    (op i).trace = 0 := by simpa [hB.op_idIdx] using hB.trace_conjTranspose_mul_ne hi.symm

/-- Distinct indices correspond to distinct operators. -/
theorem op_injective (hB : IsUnitaryBasis op idIdx) : Function.Injective op := by
  intro i j hij; by_contra hne
  have htr : ((op i)ᴴ * op j).trace = (Fintype.card α : ℂ) := by
    rw [hij, hB.trace_conjTranspose_mul_self]
  rw [hB.trace_conjTranspose_mul_ne hne] at htr
  exact hB.card_carrier_ne_zero htr.symm

/-- Equality of unitary basis operators is equivalent to equality of their indices. -/
theorem op_inj (hB : IsUnitaryBasis op idIdx) {i j : ι} : op i = op j ↔ i = j :=
  hB.op_injective.eq_iff

/-- A unitary basis is `ℂ`-linearly independent in `Matrix α α ℂ`. -/
theorem linearIndependent (hB : IsUnitaryBasis op idIdx) : LinearIndependent ℂ op := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have htr : ((op i)ᴴ * ∑ j, c j • op j).trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single i] at htr
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      hB.trace_conjTranspose_mul_self, mul_eq_zero] at htr
    exact htr.resolve_right hB.card_carrier_ne_zero
  · intro j _ hji
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      hB.trace_conjTranspose_mul_ne hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The linear span of a unitary basis is all of `Matrix α α ℂ`. -/
theorem span_eq_top (hB : IsUnitaryBasis op idIdx) : Submodule.span ℂ (Set.range op) = ⊤ :=
  hB.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [hB.card_eq_sq, sq, Module.finrank_matrix, Module.finrank_self, mul_one])

/-- The `Module.Basis` of `Matrix α α ℂ` formed by a unitary basis. -/
def toBasis (hB : IsUnitaryBasis op idIdx) : Module.Basis ι ℂ (Matrix α α ℂ) :=
  Module.Basis.mk hB.linearIndependent hB.span_eq_top.ge

/-- Definitional expansion of `IsUnitaryBasis.toBasis`. -/
theorem toBasis_def (hB : IsUnitaryBasis op idIdx) :
    hB.toBasis = Module.Basis.mk hB.linearIndependent hB.span_eq_top.ge := rfl

/-- Applying `IsUnitaryBasis.toBasis` to index `i` yields `op i`. -/
@[simp, grind =] theorem toBasis_apply (hB : IsUnitaryBasis op idIdx) (i : ι) :
    hB.toBasis i = op i := Module.Basis.mk_apply hB.linearIndependent hB.span_eq_top.ge i

/-- Explicit Fourier-trace coordinate formula for `M` in `IsUnitaryBasis.toBasis`. -/
theorem toBasis_repr_apply (hB : IsUnitaryBasis op idIdx) (M : Matrix α α ℂ) (i : ι) :
    hB.toBasis.repr M i = (Fintype.card α : ℂ)⁻¹ * ((op i)ᴴ * M).trace := by
  have htr : ((op i)ᴴ * M).trace = hB.toBasis.repr M i * (Fintype.card α : ℂ) := by
    conv_lhs => rw [← hB.toBasis.sum_repr M]
    simp_rw [toBasis_apply, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hB.trace_conjTranspose_mul_self]
    · intro j _ hji
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        hB.trace_conjTranspose_mul_ne hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htr, mul_comm, mul_assoc, mul_inv_cancel₀ hB.card_carrier_ne_zero, mul_one]

/-- Unscaled completeness expansion: `|α| • M = ∑ i, Tr ((op i)ᴴ * M) • op i`. -/
theorem matrix_eq_sum_trace (hB : IsUnitaryBasis op idIdx) (M : Matrix α α ℂ) :
    (Fintype.card α : ℂ) • M = ∑ i, ((op i)ᴴ * M).trace • op i := by
  conv_lhs => rw [← hB.toBasis.sum_repr M]
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB.toBasis_apply, hB.toBasis_repr_apply, smul_smul,
    mul_inv_cancel_left₀ hB.card_carrier_ne_zero]

/-- Scaled completeness expansion: `M = |α|⁻¹ • ∑ i, Tr ((op i)ᴴ * M) • op i`. -/
theorem matrix_eq_inv_card_smul_sum_trace (hB : IsUnitaryBasis op idIdx) (M : Matrix α α ℂ) :
    M = (Fintype.card α : ℂ)⁻¹ • ∑ i, ((op i)ᴴ * M).trace • op i := by
  rw [← hB.matrix_eq_sum_trace M, smul_smul, inv_mul_cancel₀ hB.card_carrier_ne_zero, one_smul]

/-- Conjugate-basis completeness expansion: `M = |α|⁻¹ • ∑ i, Tr (op i * M) • (op i)ᴴ`. -/
theorem matrix_eq_inv_card_smul_sum_trace_conjTranspose (hB : IsUnitaryBasis op idIdx)
    (M : Matrix α α ℂ) : M = (Fintype.card α : ℂ)⁻¹ • ∑ i, (op i * M).trace • (op i)ᴴ := by
  simpa using hB.conjTranspose.matrix_eq_inv_card_smul_sum_trace M

/-- Matrix-unit entry completeness:
`∑ i, star (op i a b) * op i c d = if a = c ∧ b = d then |α| else 0`. -/
theorem entry_completeness (hB : IsUnitaryBasis op idIdx) (a b c d : α) :
    ∑ i, star (op i a b) * op i c d = if a = c ∧ b = d then (Fintype.card α : ℂ) else 0 := by
  have h := congr_fun₂ (hB.matrix_eq_sum_trace (Matrix.single a b (1 : ℂ))) c d
  simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Matrix.sum_apply] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_single]; simp [Matrix.conjTranspose_apply]

/-- Unitary basis twirling identity: `∑ i, (op i)ᴴ * X * op i = (|α| * Tr X) • 1`. -/
theorem sum_conj_eq_trace_smul_one (hB : IsUnitaryBasis op idIdx) (X : Matrix α α ℂ) :
    ∑ i, (op i)ᴴ * X * op i = ((Fintype.card α : ℂ) * X.trace) • (1 : Matrix α α ℂ) := by
  ext b d
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  calc ∑ i, ∑ c, (∑ a, (op i)ᴴ b a * X a c) * op i c d
      = ∑ i, ∑ c, ∑ a, X a c * (star (op i a b) * op i c d) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.conjTranspose_apply]; ring
    _ = ∑ c, ∑ a, X a c * ∑ i, star (op i a b) * op i c d := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ c, ∑ a, X a c * (if a = c ∧ b = d then (Fintype.card α : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hB.entry_completeness a b c d]
    _ = ((Fintype.card α : ℂ) * X.trace) * (if b = d then 1 else 0) := by
          by_cases hbd : b = d
          · subst hbd
            simp only [and_true, ite_true, mul_one, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_eq_single c]
            · simp [mul_comm]
            · intro a _ hac; simp [hac]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          · simp [hbd]

/-- Dual unitary basis twirling identity: `∑ i, op i * X * (op i)ᴴ = (|α| * Tr X) • 1`. -/
theorem sum_op_mul_conjTranspose_eq_trace_smul_one (hB : IsUnitaryBasis op idIdx)
    (X : Matrix α α ℂ) :
    ∑ i, op i * X * (op i)ᴴ = ((Fintype.card α : ℂ) * X.trace) • (1 : Matrix α α ℂ) := by
  simpa using hB.conjTranspose.sum_conj_eq_trace_smul_one X

end IsUnitaryBasis

end UnitaryBasis

/-! ### 2. Nice error bases, phase calculus, and adjoint-permutation closure -/

section ErrorBasis

/-- A unitary basis `(op, idIdx)` is a *nice error basis* with commutation phase table
`commPhase` and root order `rootOrder > 0` if `op i * op j = commPhase i j • (op j * op i)` and
`commPhase i j ^ rootOrder = 1` for all `i, j : ι`. -/
class IsErrorBasis {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (commPhase : ι → ι → ℂ) (rootOrder : ℕ) : Prop
    extends IsUnitaryBasis op idIdx where
  /-- The root-of-unity order of commutation phases is strictly positive. -/
  rootOrder_pos : 0 < rootOrder
  /-- Error basis operators satisfy the twisted commutation law `E_i E_j = ω(i, j) E_j E_i`. -/
  comm_mul : ∀ i j, op i * op j = commPhase i j • (op j * op i)
  /-- Every commutation phase is a `rootOrder`-th root of unity. -/
  commPhase_pow : ∀ i j, commPhase i j ^ rootOrder = 1

/-- Characterization of `IsErrorBasis` in terms of `IsUnitaryBasis` and the twisted commutation
axioms. -/
@[grind =]
theorem isErrorBasis_iff {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (commPhase : ι → ι → ℂ) (rootOrder : ℕ) :
    IsErrorBasis op idIdx commPhase rootOrder ↔
      IsUnitaryBasis op idIdx ∧ 0 < rootOrder ∧
        (∀ i j, op i * op j = commPhase i j • (op j * op i)) ∧
        (∀ i j, commPhase i j ^ rootOrder = 1) :=
  ⟨fun h ↦ ⟨h.toIsUnitaryBasis, h.rootOrder_pos, h.comm_mul, h.commPhase_pow⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    { toIsUnitaryBasis := h₁, rootOrder_pos := h₂, comm_mul := h₃, commPhase_pow := h₄ }⟩

namespace IsErrorBasis

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
  {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}

private lemma scalar_of_commute_all_op (hB : IsUnitaryBasis op idIdx) {M : Matrix α α ℂ}
    (hcomm : ∀ j, Commute (op j) M) : M ∈ Set.range (Matrix.scalar α) := by
  refine Matrix.mem_range_scalar_iff_commute_single'.mpr fun a b ↦ ?_
  rw [Commute, SemiconjBy]
  have hM := hB.matrix_eq_inv_card_smul_sum_trace (Matrix.single a b (1 : ℂ))
  conv_lhs => rw [hM]
  conv_rhs => rw [hM]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hcomm j).eq]

/-- Transfer `IsErrorBasis` across pointwise equalities of operators and phase tables. -/
theorem of_fun_eq (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {op' : ι → Matrix α α ℂ} {idIdx' : ι} {commPhase' : ι → ι → ℂ}
    (hop : ∀ i, op' i = op i) (hid : idIdx' = idIdx)
    (hφ : ∀ i j, commPhase' i j = commPhase i j) :
    IsErrorBasis op' idIdx' commPhase' rootOrder where
  toIsUnitaryBasis := hE.toIsUnitaryBasis.of_fun_eq hop hid
  rootOrder_pos := hE.rootOrder_pos
  comm_mul i j := by rw [hop, hop, hφ]; exact hE.comm_mul i j
  commPhase_pow i j := by rw [hφ]; exact hE.commPhase_pow i j

/-- Transport `IsErrorBasis` along equivalences of the site type and index type. -/
theorem congr (hE : IsErrorBasis op idIdx commPhase rootOrder) {β κ : Type*}
    [Fintype β] [DecidableEq β] [Fintype κ] (eα : α ≃ β) (eι : ι ≃ κ) :
    IsErrorBasis (fun k ↦ (op (eι.symm k)).reindex eα eα) (eι idIdx)
      (fun k l ↦ commPhase (eι.symm k) (eι.symm l)) rootOrder where
  toIsUnitaryBasis := hE.toIsUnitaryBasis.congr eα eι
  rootOrder_pos := hE.rootOrder_pos
  comm_mul k l := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hE.comm_mul]
    ext a b; simp
  commPhase_pow k l := hE.commPhase_pow (eι.symm k) (eι.symm l)

/-- Swapping indices inverts the commutation phase: `ω(i, j) * ω(j, i) = 1`. -/
theorem commPhase_mul_symm (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase i j * commPhase j i = 1 := by
  have h1 : op i * op j = (commPhase i j * commPhase j i) • (op i * op j) := by
    calc op i * op j = commPhase i j • (op j * op i) := hE.comm_mul i j
      _ = (commPhase i j * commPhase j i) • (op i * op j) := by rw [hE.comm_mul j i, smul_smul]
  have h2 := congrArg (· * ((op j)ᴴ * (op i)ᴴ)) h1
  have hid : op i * op j * ((op j)ᴴ * (op i)ᴴ) = 1 := by
    rw [Matrix.mul_assoc (op i) (op j), ← Matrix.mul_assoc (op j) (op j)ᴴ,
      hE.op_mul_conjTranspose j, Matrix.one_mul, hE.op_mul_conjTranspose i]
  rw [Matrix.smul_mul, hid] at h2
  exact scalar_eq_one_of_smul_one hE.nonempty_site h2.symm

/-- Every commutation phase is nonzero. -/
theorem commPhase_ne_zero (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase i j ≠ 0 := fun h0 ↦ by
  have h := hE.commPhase_mul_symm i j; rw [h0, zero_mul] at h; exact zero_ne_one h

/-- Every commutation phase lies on the complex unit circle: `‖commPhase i j‖ = 1`. -/
theorem norm_commPhase (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    ‖commPhase i j‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hE.rootOrder_pos.ne').mp
    (by rw [← norm_pow, hE.commPhase_pow i j, norm_one])

/-- Complex conjugation equals inversion on `commPhase i j`. -/
theorem star_commPhase (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    star (commPhase i j) = (commPhase i j)⁻¹ :=
  (Complex.inv_eq_conj (hE.norm_commPhase i j)).symm

/-- Antisymmetry equals complex conjugation: `ω(j, i) = star (ω(i, j))`. -/
theorem commPhase_symm_eq_star (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase j i = star (commPhase i j) := by
  rw [hE.star_commPhase i j]; exact eq_inv_of_mul_eq_one_right (hE.commPhase_mul_symm i j)

/-- Antisymmetry equals multiplicative inversion: `ω(j, i) = (ω(i, j))⁻¹`. -/
theorem commPhase_symm_eq_inv (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase j i = (commPhase i j)⁻¹ := eq_inv_of_mul_eq_one_right (hE.commPhase_mul_symm i j)

/-- The identity operator commutes trivially on the left: `ω(idIdx, i) = 1`. -/
theorem commPhase_id_left (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    commPhase idIdx i = 1 := by
  have h := hE.comm_mul idIdx i
  rw [hE.op_idIdx, Matrix.one_mul, Matrix.mul_one] at h
  have h2 := congrArg (· * (op i)ᴴ) h
  rw [Matrix.smul_mul, hE.op_mul_conjTranspose i] at h2
  exact scalar_eq_one_of_smul_one hE.nonempty_site h2.symm

/-- The identity operator commutes trivially on the right: `ω(i, idIdx) = 1`. -/
theorem commPhase_id_right (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    commPhase i idIdx = 1 := by rw [hE.commPhase_symm_eq_star, hE.commPhase_id_left, star_one]

/-- Every error basis operator commutes with itself: `ω(i, i) = 1`. -/
theorem commPhase_self (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    commPhase i i = 1 := by
  have h := hE.comm_mul i i
  have h2 := congrArg (· * ((op i)ᴴ * (op i)ᴴ)) h
  have hid : op i * op i * ((op i)ᴴ * (op i)ᴴ) = 1 := by
    rw [Matrix.mul_assoc (op i) (op i), ← Matrix.mul_assoc (op i) (op i)ᴴ,
      hE.op_mul_conjTranspose i, Matrix.one_mul, hE.op_mul_conjTranspose i]
  rw [Matrix.smul_mul, hid] at h2
  exact scalar_eq_one_of_smul_one hE.nonempty_site h2.symm

/-- Commuting an operator past an adjoint:
`op i * (op j)ᴴ = commPhase j i • ((op j)ᴴ * op i)`. -/
theorem op_mul_conjTranspose_op (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    op i * (op j)ᴴ = commPhase j i • ((op j)ᴴ * op i) := by
  calc op i * (op j)ᴴ
      = ((op j)ᴴ * op j) * op i * (op j)ᴴ := by rw [hE.conjTranspose_mul_op j, Matrix.one_mul]
    _ = (op j)ᴴ * (commPhase j i • (op i * op j)) * (op j)ᴴ := by
          simp only [Matrix.mul_assoc, hE.comm_mul j i]
    _ = commPhase j i • ((op j)ᴴ * op i * (op j * (op j)ᴴ)) := by simp [Matrix.mul_assoc]
    _ = commPhase j i • ((op j)ᴴ * op i) := by rw [hE.op_mul_conjTranspose j, Matrix.mul_one]

/-- Commuting an adjoint past an operator:
`(op i)ᴴ * op j = commPhase j i • (op j * (op i)ᴴ)`. -/
theorem conjTranspose_op_mul_op (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    (op i)ᴴ * op j = commPhase j i • (op j * (op i)ᴴ) := by
  rw [hE.op_mul_conjTranspose_op j i, smul_smul, hE.commPhase_mul_symm j i, one_smul]

/-- Commuting two adjoint error-basis operators:
`(op i)ᴴ * (op j)ᴴ = commPhase i j • ((op j)ᴴ * (op i)ᴴ)`. -/
theorem conjTranspose_op_mul_conjTranspose_op (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (i j : ι) : (op i)ᴴ * (op j)ᴴ = commPhase i j • ((op j)ᴴ * (op i)ᴴ) := by
  have h := congrArg Matrix.conjTranspose (hE.comm_mul j i)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    ← hE.commPhase_symm_eq_star j i] at h
  exact h

/-- Every non-identity error basis operator has a non-commuting partner. -/
theorem exists_commPhase_ne_one_of_ne_idIdx (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {i : ι} (hi : i ≠ idIdx) : ∃ j, commPhase i j ≠ 1 := by
  by_contra hnone; push Not at hnone
  have hcomm_op : ∀ j, Commute (op j) (op i) := fun j ↦ by
    rw [Commute, SemiconjBy, hE.comm_mul j i, hE.commPhase_symm_eq_inv i j, hnone j, inv_one,
      one_smul]
  obtain ⟨c, hc⟩ := scalar_of_commute_all_op hE.toIsUnitaryBasis hcomm_op
  have htrc : (op i).trace = c * (Fintype.card α : ℂ) := by
    rw [← hc]; simp [Matrix.scalar_apply, mul_comm]
  rw [hE.trace_op_eq_zero_of_ne hi] at htrc
  have hc0 : c = 0 := (mul_eq_zero.mp htrc.symm).resolve_right hE.card_carrier_ne_zero
  exact false_of_one_eq_zero hE.nonempty_site
    (by rw [← hE.op_mul_conjTranspose i, ← hc, hc0, map_zero, Matrix.zero_mul])

/-- Character sum vanishing: `∑ j, commPhase i j = 0` for every `i ≠ idIdx`. -/
theorem sum_commPhase_eq_zero_of_ne_idIdx (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {i : ι} (hi : i ≠ idIdx) : ∑ j, commPhase i j = 0 := by
  have h1 : ∑ j, (op j)ᴴ * op i * op j = 0 := by
    rw [hE.sum_conj_eq_trace_smul_one (op i), hE.trace_op_eq_zero_of_ne hi, mul_zero, zero_smul]
  have h2 : ∑ j, (op j)ᴴ * op i * op j = (∑ j, commPhase i j) • op i := by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_assoc, hE.comm_mul i j, Matrix.mul_smul, ← Matrix.mul_assoc,
      hE.conjTranspose_mul_op j, Matrix.one_mul]
  rw [h2] at h1
  have h3 := congrArg (· * (op i)ᴴ) h1
  rw [Matrix.zero_mul, Matrix.smul_mul, hE.op_mul_conjTranspose i] at h3
  obtain ⟨a₀⟩ := hE.nonempty_site; simpa using congr_fun₂ h3 a₀ a₀

/-- Symmetric character sum vanishing: `∑ j, commPhase j i = 0` for every `i ≠ idIdx`. -/
theorem sum_commPhase_symm_eq_zero_of_ne_idIdx (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {i : ι} (hi : i ≠ idIdx) : ∑ j, commPhase j i = 0 := by
  have h : ∑ j, commPhase j i = star (∑ j, commPhase i j) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun j _ ↦ hE.commPhase_symm_eq_star i j
  rw [h, hE.sum_commPhase_eq_zero_of_ne_idIdx hi, star_zero]

/-- **Adjoint-permutation property of nice error bases**: for every `i : ι`, there exists a
unique `j : ι` such that `(op i)ᴴ` is a scalar multiple of `op j`. -/
theorem existsUnique_conjTranspose_eq_smul (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (i : ι) : ∃! j : ι, ∃ c : ℂ, (op i)ᴴ = c • op j := by
  let c : ι → ℂ := fun m ↦ (Fintype.card α : ℂ)⁻¹ * ((op m)ᴴ * (op i)ᴴ).trace
  have hexp : (op i)ᴴ = ∑ m, c m • op m := by
    simpa [c, Finset.smul_sum, smul_smul] using hE.matrix_eq_inv_card_smul_sum_trace (op i)ᴴ
  have hne0 : ∃ k, c k ≠ 0 := by
    by_contra h0; push Not at h0
    exact false_of_one_eq_zero hE.nonempty_site
      (by rw [← hE.conjTranspose_mul_op i, hexp]; simp [h0])
  obtain ⟨k, hck⟩ := hne0
  have hcoeff (j m : ι) : c m * commPhase j m = commPhase i j * c m := by
    have hway1 : op j * (op i)ᴴ * (op j)ᴴ = commPhase i j • (op i)ᴴ := by
      rw [hE.op_mul_conjTranspose_op j i, Matrix.smul_mul, Matrix.mul_assoc,
        hE.op_mul_conjTranspose j, Matrix.mul_one]
    have hway2 : op j * (op i)ᴴ * (op j)ᴴ = ∑ m', (c m' * commPhase j m') • op m' := by
      conv_lhs => rw [hexp]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, hE.comm_mul j m', Matrix.smul_mul, Matrix.mul_assoc,
        hE.op_mul_conjTranspose j, Matrix.mul_one, smul_smul]
    have hway1' : op j * (op i)ᴴ * (op j)ᴴ = ∑ m', (commPhase i j * c m') • op m' := by
      rw [hway1, hexp, Finset.smul_sum]; exact Finset.sum_congr rfl fun m' _ ↦ smul_smul _ _ _
    have heq : ∑ m', (c m' * commPhase j m' - commPhase i j * c m') • op m' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hway2, ← hway1', sub_self]
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hE.linearIndependent) _ heq m)
  have hk_phase (j : ι) : commPhase j k = commPhase i j :=
    mul_left_cancel₀ hck ((hcoeff j k).trans (mul_comm _ _))
  have huniq_coeff (l : ι) (hcl : c l ≠ 0) : l = k := by
    by_contra hlk
    have hl_phase (j : ι) : commPhase j l = commPhase i j :=
      mul_left_cancel₀ hcl ((hcoeff j l).trans (mul_comm _ _))
    have hcomm_op (j : ι) : Commute (op j) ((op k)ᴴ * op l) := by
      have hkl : commPhase k j * commPhase j l = 1 := by
        rw [hE.commPhase_symm_eq_star j k, hk_phase j, ← hl_phase j,
          ← hE.commPhase_symm_eq_star j l, hE.commPhase_mul_symm l j]
      calc op j * ((op k)ᴴ * op l)
          = (op j * (op k)ᴴ) * op l := (Matrix.mul_assoc _ _ _).symm
        _ = (commPhase k j • ((op k)ᴴ * op j)) * op l := by rw [hE.op_mul_conjTranspose_op j k]
        _ = commPhase k j • ((op k)ᴴ * (commPhase j l • (op l * op j))) := by
              simp only [Matrix.smul_mul, Matrix.mul_assoc, hE.comm_mul j l]
        _ = (commPhase k j * commPhase j l) • (((op k)ᴴ * op l) * op j) := by
              simp [smul_smul, Matrix.mul_assoc]
        _ = ((op k)ᴴ * op l) * op j := by rw [hkl, one_smul]
    obtain ⟨lam, hlam⟩ := scalar_of_commute_all_op hE.toIsUnitaryBasis hcomm_op
    have htrlam : ((op k)ᴴ * op l).trace = lam * (Fintype.card α : ℂ) := by
      rw [← hlam]; simp [Matrix.scalar_apply, mul_comm]
    rw [hE.trace_conjTranspose_mul_ne (Ne.symm hlk)] at htrlam
    have hlam0 : lam = 0 := (mul_eq_zero.mp htrlam.symm).resolve_right hE.card_carrier_ne_zero
    exact false_of_one_eq_zero hE.nonempty_site (by
      calc (1 : Matrix α α ℂ) = (op k * (op k)ᴴ) * (op l * (op l)ᴴ) := by
              rw [hE.op_mul_conjTranspose k, hE.op_mul_conjTranspose l, Matrix.one_mul]
        _ = op k * ((op k)ᴴ * op l) * (op l)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← hlam, hlam0, map_zero, Matrix.mul_zero, Matrix.zero_mul])
  have hsingle : (op i)ᴴ = c k • op k := by
    rw [hexp, Finset.sum_eq_single k]
    · intro l _ hlk
      have hcl : c l = 0 := by_contra fun h ↦ hlk (huniq_coeff l h)
      rw [hcl, zero_smul]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  refine ⟨k, ⟨c k, hsingle⟩, ?_⟩
  rintro j ⟨c', hj⟩; by_contra hjk
  have htr : ((op k)ᴴ * (op i)ᴴ).trace = c k * (Fintype.card α : ℂ) := by
    rw [hsingle, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hE.trace_conjTranspose_mul_self]
  have htr0 : ((op k)ᴴ * (op i)ᴴ).trace = 0 := by
    rw [hj, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      hE.trace_conjTranspose_mul_ne (Ne.symm hjk), mul_zero]
  rw [htr0] at htr
  exact hck ((mul_eq_zero.mp htr.symm).resolve_right hE.card_carrier_ne_zero)

/-- Unique partner index `conjIdx i` with `(op i)ᴴ` a scalar multiple of `op (conjIdx i)`. -/
def conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) : ι :=
  (hE.existsUnique_conjTranspose_eq_smul i).choose

/-- Definitional expansion of `IsErrorBasis.conjIdx`. -/
theorem conjIdx_def (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    hE.conjIdx i = (hE.existsUnique_conjTranspose_eq_smul i).choose := rfl

/-- Unimodular scalar `conjScalar i` with `(op i)ᴴ = conjScalar i • op (conjIdx i)`. -/
def conjScalar (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) : ℂ :=
  (hE.existsUnique_conjTranspose_eq_smul i).choose_spec.1.choose

/-- Definitional expansion of `IsErrorBasis.conjScalar`. -/
theorem conjScalar_def (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    hE.conjScalar i = (hE.existsUnique_conjTranspose_eq_smul i).choose_spec.1.choose := rfl

/-- Adjoint expansion in an error basis: `(op i)ᴴ = conjScalar i • op (conjIdx i)`. -/
theorem op_conjTranspose_eq_smul (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    (op i)ᴴ = hE.conjScalar i • op (hE.conjIdx i) :=
  (hE.existsUnique_conjTranspose_eq_smul i).choose_spec.1.choose_spec

/-- Any `j` with `(op i)ᴴ = c • op j` equals `hE.conjIdx i`. -/
theorem eq_conjIdx_of_conjTranspose_eq_smul (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {i j : ι} {c : ℂ} (h : (op i)ᴴ = c • op j) : j = hE.conjIdx i :=
  (hE.existsUnique_conjTranspose_eq_smul i).choose_spec.2 j ⟨c, h⟩

/-- The conjugate index of `idIdx` is `idIdx`. -/
@[simp] theorem conjIdx_idIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    hE.conjIdx idIdx = idIdx :=
  (hE.eq_conjIdx_of_conjTranspose_eq_smul (c := 1)
    (by rw [hE.op_idIdx, Matrix.conjTranspose_one, one_smul])).symm

/-- The conjugate scalar of `idIdx` is `1`. -/
@[simp] theorem conjScalar_idIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    hE.conjScalar idIdx = 1 := by
  have h := hE.op_conjTranspose_eq_smul idIdx
  rw [hE.conjIdx_idIdx, hE.op_idIdx, Matrix.conjTranspose_one] at h
  exact scalar_eq_one_of_smul_one hE.nonempty_site h.symm

/-- Every `conjScalar i` is nonzero. -/
theorem conjScalar_ne_zero (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    hE.conjScalar i ≠ 0 := fun h0 ↦ by
  have h := hE.op_conjTranspose_eq_smul i; rw [h0, zero_smul] at h
  exact false_of_one_eq_zero hE.nonempty_site
    (by rw [← hE.conjTranspose_mul_op i, h, Matrix.zero_mul])

/-- Every `conjScalar i` has modulus `1`: `‖conjScalar i‖ = 1`. -/
theorem norm_conjScalar (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    ‖hE.conjScalar i‖ = 1 := by
  have hop := hE.op_conjTranspose_eq_smul i
  have h : (1 : Matrix α α ℂ) =
      (hE.conjScalar i * star (hE.conjScalar i)) • (1 : Matrix α α ℂ) := by
    calc (1 : Matrix α α ℂ) = (op i)ᴴ * ((op i)ᴴ)ᴴ := by
            rw [Matrix.conjTranspose_conjTranspose, hE.conjTranspose_mul_op i]
      _ = (hE.conjScalar i • op (hE.conjIdx i)) *
            (hE.conjScalar i • op (hE.conjIdx i))ᴴ := by rw [← hop]
      _ = (hE.conjScalar i * star (hE.conjScalar i)) • (1 : Matrix α α ℂ) := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              hE.op_mul_conjTranspose (hE.conjIdx i)]
  have hre := congrArg Complex.re (scalar_eq_one_of_smul_one hE.nonempty_site h.symm)
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.one_re] at hre
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).mp hre

/-- Complex conjugation equals inversion on `conjScalar i`. -/
theorem star_conjScalar (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    star (hE.conjScalar i) = (hE.conjScalar i)⁻¹ :=
  (Complex.inv_eq_conj (hE.norm_conjScalar i)).symm

/-- Adjoint of the conjugated operator: `(op (conjIdx i))ᴴ = conjScalar i • op i`. -/
theorem conjTranspose_op_conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    (op (hE.conjIdx i))ᴴ = hE.conjScalar i • op i := by
  have h := congrArg Matrix.conjTranspose (hE.op_conjTranspose_eq_smul i)
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul] at h
  rw [h, smul_smul, hE.star_conjScalar i, mul_inv_cancel₀ (hE.conjScalar_ne_zero i), one_smul]

/-- `conjIdx` is an involution: `conjIdx (conjIdx i) = i`. -/
@[simp] theorem conjIdx_conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    hE.conjIdx (hE.conjIdx i) = i :=
  (hE.eq_conjIdx_of_conjTranspose_eq_smul (hE.conjTranspose_op_conjIdx i)).symm

/-- `conjIdx` is injective. -/
theorem conjIdx_injective (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    Function.Injective hE.conjIdx := Function.Involutive.injective hE.conjIdx_conjIdx

/-- `conjIdx` is bijective. -/
theorem conjIdx_bijective (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    Function.Bijective hE.conjIdx := Function.Involutive.bijective hE.conjIdx_conjIdx

/-- `conjIdx i = conjIdx j ↔ i = j`. -/
@[simp] theorem conjIdx_inj (hE : IsErrorBasis op idIdx commPhase rootOrder) {i j : ι} :
    hE.conjIdx i = hE.conjIdx j ↔ i = j := hE.conjIdx_injective.eq_iff

/-- `conjIdx i = idIdx ↔ i = idIdx`. -/
@[simp] theorem conjIdx_eq_idIdx_iff (hE : IsErrorBasis op idIdx commPhase rootOrder) {i : ι} :
    hE.conjIdx i = idIdx ↔ i = idIdx := by
  simpa only [hE.conjIdx_idIdx] using hE.conjIdx_inj (i := i) (j := idIdx)

/-- `conjScalar` is invariant under `conjIdx`: `conjScalar (conjIdx i) = conjScalar i`. -/
@[simp] theorem conjScalar_conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    hE.conjScalar (hE.conjIdx i) = hE.conjScalar i := by
  have h2 := hE.op_conjTranspose_eq_smul (hE.conjIdx i)
  rw [hE.conjIdx_conjIdx] at h2
  have h3 := congrArg (· * (op i)ᴴ) (h2.symm.trans (hE.conjTranspose_op_conjIdx i))
  rw [Matrix.smul_mul, Matrix.smul_mul, hE.op_mul_conjTranspose i] at h3
  have h4 : (hE.conjScalar (hE.conjIdx i) - hE.conjScalar i) • (1 : Matrix α α ℂ) = 0 := by
    rw [sub_smul, h3, sub_self]
  obtain ⟨a₀⟩ := hE.nonempty_site; exact sub_eq_zero.mp (by simpa using congr_fun₂ h4 a₀ a₀)

/-- Expressing `op (conjIdx i)` directly in terms of `(op i)ᴴ`. -/
theorem op_conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i : ι) :
    op (hE.conjIdx i) = star (hE.conjScalar i) • (op i)ᴴ := by
  rw [hE.op_conjTranspose_eq_smul i, smul_smul, hE.star_conjScalar i,
    inv_mul_cancel₀ (hE.conjScalar_ne_zero i), one_smul]

/-- Left conjugation invariance: `commPhase (conjIdx i) j = star (commPhase i j)`. -/
theorem commPhase_conjIdx_left (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase (hE.conjIdx i) j = star (commPhase i j) := by
  have h1 := hE.conjTranspose_op_mul_op i j
  rw [hE.op_conjTranspose_eq_smul i, Matrix.smul_mul, Matrix.mul_smul,
    hE.comm_mul (hE.conjIdx i) j, smul_smul, smul_smul,
    mul_comm (commPhase j i) (hE.conjScalar i)] at h1
  have h1' := congrArg ((hE.conjScalar i)⁻¹ • ·) h1
  simp only [smul_smul, inv_mul_cancel_left₀ (hE.conjScalar_ne_zero i)] at h1'
  have h3 : (commPhase (hE.conjIdx i) j - commPhase j i) • (op j * op (hE.conjIdx i)) = 0 := by
    rw [sub_smul, h1', sub_self]
  have h4 := congrArg (· * ((op (hE.conjIdx i))ᴴ * (op j)ᴴ)) h3
  have hid : (op j * op (hE.conjIdx i)) * ((op (hE.conjIdx i))ᴴ * (op j)ᴴ) = 1 := by
    rw [Matrix.mul_assoc (op j), ← Matrix.mul_assoc (op (hE.conjIdx i)),
      hE.op_mul_conjTranspose (hE.conjIdx i), Matrix.one_mul, hE.op_mul_conjTranspose j]
  rw [Matrix.zero_mul, Matrix.smul_mul, hid] at h4
  obtain ⟨a₀⟩ := hE.nonempty_site
  have hce : commPhase (hE.conjIdx i) j = commPhase j i :=
    sub_eq_zero.mp (by simpa using congr_fun₂ h4 a₀ a₀)
  rw [hce, hE.commPhase_symm_eq_star i j]

/-- Right conjugation invariance: `commPhase i (conjIdx j) = star (commPhase i j)`. -/
theorem commPhase_conjIdx_right (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase i (hE.conjIdx j) = star (commPhase i j) := by
  rw [hE.commPhase_symm_eq_star (hE.conjIdx j) i, hE.commPhase_conjIdx_left j i,
    hE.commPhase_symm_eq_star i j, star_star]

/-- Simultaneous conjugation leaves commutation phases invariant. -/
theorem commPhase_conjIdx_conjIdx (hE : IsErrorBasis op idIdx commPhase rootOrder) (i j : ι) :
    commPhase (hE.conjIdx i) (hE.conjIdx j) = commPhase i j := by
  rw [hE.commPhase_conjIdx_left, hE.commPhase_conjIdx_right, star_star]

end IsErrorBasis

end ErrorBasis

/-! ### 3. Multi-site products, binary products, and reindexing -/

section ProductsAndReindex

section MultiOp
variable {σ α ι : Type*} [Fintype σ]

/-- Multi-site tensor-product operator family `⨂_{s : σ} op (v s)` via `Matrix.kroneckerPi`. -/
def multiOp (op : ι → Matrix α α ℂ) (v : σ → ι) : Matrix (σ → α) (σ → α) ℂ :=
  Matrix.kroneckerPi fun s ↦ op (v s)

/-- Definitional expansion of `multiOp`. -/
theorem multiOp_def (op : ι → Matrix α α ℂ) (v : σ → ι) :
    multiOp op v = Matrix.kroneckerPi fun s ↦ op (v s) := rfl

/-- Entrywise formula for `multiOp`. -/
@[simp, grind =] theorem multiOp_apply (op : ι → Matrix α α ℂ) (v : σ → ι) (x y : σ → α) :
    multiOp op v x y = ∏ s, op (v s) (x s) (y s) := by rw [multiOp_def, Matrix.kroneckerPi_apply]

/-- Multi-site commutation phase `∏ s, commPhase (u s) (v s)`. -/
def multiCommPhase (commPhase : ι → ι → ℂ) (u v : σ → ι) : ℂ := ∏ s, commPhase (u s) (v s)

/-- Definitional expansion of `multiCommPhase`. -/
theorem multiCommPhase_def (commPhase : ι → ι → ℂ) (u v : σ → ι) :
    multiCommPhase commPhase u v = ∏ s, commPhase (u s) (v s) := rfl

/-- Pointwise evaluation of `multiCommPhase`. -/
@[simp, grind =] theorem multiCommPhase_apply (commPhase : ι → ι → ℂ) (u v : σ → ι) :
    multiCommPhase commPhase u v = ∏ s, commPhase (u s) (v s) := rfl

/-- Multiplication of multi-site operators acts sitewise. -/
theorem multiOp_mul [DecidableEq σ] [Fintype α] (op : ι → Matrix α α ℂ) (u v : σ → ι) :
    multiOp op u * multiOp op v = Matrix.kroneckerPi fun s ↦ op (u s) * op (v s) :=
  (Matrix.kroneckerPi_mul _ _).symm

/-- Conjugate transpose of a multi-site operator acts sitewise. -/
theorem multiOp_conjTranspose (op : ι → Matrix α α ℂ) (v : σ → ι) :
    (multiOp op v)ᴴ = Matrix.kroneckerPi fun s ↦ (op (v s))ᴴ :=
  Matrix.conjTranspose_kroneckerPi _

/-- Evaluating `multiOp` at the all-identity tuple yields `1` whenever `op idIdx = 1`. -/
theorem multiOp_const_idIdx [DecidableEq α] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hid : op idIdx = 1) : multiOp op (fun _ : σ ↦ idIdx) = 1 := by
  simp only [multiOp_def, hid]; exact Matrix.kroneckerPi_one

end MultiOp

/-- Reindexing `multiOp` on a disjoint sum `σ₁ ⊕ σ₂` splits as a Kronecker product. -/
theorem multiOp_sum_reindex {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [Fintype σ₂]
    (op : ι → Matrix α α ℂ) (v : σ₁ ⊕ σ₂ → ι) :
    (multiOp op v).reindex (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α)
        (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α) =
      multiOp op (v ∘ Sum.inl) ⊗ₖ multiOp op (v ∘ Sum.inr) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, multiOp_apply, Matrix.kronecker_apply,
    Function.comp_apply]
  exact Fintype.prod_sum_type fun s ↦
    op (v s) ((Equiv.sumArrowEquivProdArrow σ₁ σ₂ α).symm (x₁, x₂) s)
      ((Equiv.sumArrowEquivProdArrow σ₁ σ₂ α).symm (y₁, y₂) s)

/-- Transporting `multiOp` along a site equivalence `e : σ' ≃ σ`. -/
theorem multiOp_comp_equiv_reindex {σ σ' α ι : Type*} [Fintype σ] [Fintype σ']
    (op : ι → Matrix α α ℂ) (e : σ' ≃ σ) (v : σ → ι) :
    (multiOp op (v ∘ e)).reindex (Equiv.arrowCongr e (Equiv.refl α))
        (Equiv.arrowCongr e (Equiv.refl α)) =
      multiOp op v := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr_symm,
    Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply, multiOp_apply]
  exact Equiv.prod_comp e fun s ↦ op (v s) (x s) (y s)

/-- Multi-site tensor products of a unitary basis form a unitary basis on `σ → α`. -/
theorem isUnitaryBasis_multiOp {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) :
    IsUnitaryBasis (multiOp (σ := σ) op) (fun _ ↦ idIdx) where
  nonempty_site := ⟨fun _ ↦ Classical.choice hB.nonempty_site⟩
  card_eq_sq := by
    rw [Fintype.card_fun, Fintype.card_fun, hB.card_eq_sq, ← pow_mul, ← pow_mul, mul_comm 2]
  op_idIdx := multiOp_const_idIdx hB.op_idIdx
  mem_unitaryGroup v := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, multiOp_conjTranspose,
      multiOp_def, ← Matrix.kroneckerPi_mul]
    simp_rw [hB.op_mul_conjTranspose]; exact Matrix.kroneckerPi_one
  trace_conjTranspose_mul_ne u v huv := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp huv
    rw [multiOp_conjTranspose, multiOp_def, ← Matrix.kroneckerPi_mul, Matrix.trace_kroneckerPi]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (hB.trace_conjTranspose_mul_ne hs₀)

/-- Multi-site tensor products of a nice error basis form a nice error basis with the same
`rootOrder` and product phase `multiCommPhase commPhase`. -/
theorem isErrorBasis_multiOp {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    IsErrorBasis (multiOp (σ := σ) op) (fun _ ↦ idIdx) (multiCommPhase commPhase) rootOrder where
  toIsUnitaryBasis := isUnitaryBasis_multiOp hE.toIsUnitaryBasis
  rootOrder_pos := hE.rootOrder_pos
  comm_mul u v := by
    rw [multiOp_mul, multiOp_mul]; ext x y
    simp only [Matrix.kroneckerPi_apply, Matrix.smul_apply, smul_eq_mul, multiCommPhase_apply]
    calc ∏ s, (op (u s) * op (v s)) (x s) (y s)
        = ∏ s, commPhase (u s) (v s) * (op (v s) * op (u s)) (x s) (y s) := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [hE.comm_mul, Matrix.smul_apply, smul_eq_mul]
      _ = (∏ s, commPhase (u s) (v s)) * ∏ s, (op (v s) * op (u s)) (x s) (y s) :=
            Finset.prod_mul_distrib
  commPhase_pow u v := by
    rw [multiCommPhase_apply, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun s _ ↦ hE.commPhase_pow (u s) (v s)

/-- Adjoint expansion for multi-site error-basis operators. -/
theorem IsErrorBasis.multiOp_conjTranspose_eq_smul {σ α ι : Type*} [Fintype σ]
    [Fintype α] [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (v : σ → ι) :
    (multiOp op v)ᴴ =
      (∏ s, hE.conjScalar (v s)) • multiOp op (fun s ↦ hE.conjIdx (v s)) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, multiOp_apply, Matrix.smul_apply, smul_eq_mul, star_prod]
  calc ∏ s, star (op (v s) (y s) (x s))
      = ∏ s, hE.conjScalar (v s) * op (hE.conjIdx (v s)) (x s) (y s) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          simpa [Matrix.conjTranspose_apply] using
            congr_fun₂ (hE.op_conjTranspose_eq_smul (v s)) (x s) (y s)
    _ = (∏ s, hE.conjScalar (v s)) * ∏ s, op (hE.conjIdx (v s)) (x s) (y s) :=
          Finset.prod_mul_distrib

/-- Binary Kronecker product of two operator families. -/
def prodOp {α₁ α₂ ι₁ ι₂ : Type*} (op₁ : ι₁ → Matrix α₁ α₁ ℂ) (op₂ : ι₂ → Matrix α₂ α₂ ℂ)
    (p : ι₁ × ι₂) : Matrix (α₁ × α₂) (α₁ × α₂) ℂ := op₁ p.1 ⊗ₖ op₂ p.2

/-- Definitional expansion of `prodOp`. -/
theorem prodOp_def {α₁ α₂ ι₁ ι₂ : Type*} (op₁ : ι₁ → Matrix α₁ α₁ ℂ) (op₂ : ι₂ → Matrix α₂ α₂ ℂ)
    (p : ι₁ × ι₂) : prodOp op₁ op₂ p = op₁ p.1 ⊗ₖ op₂ p.2 := rfl

/-- Entrywise evaluation of `prodOp`. -/
@[simp, grind =] theorem prodOp_apply {α₁ α₂ ι₁ ι₂ : Type*} (op₁ : ι₁ → Matrix α₁ α₁ ℂ)
    (op₂ : ι₂ → Matrix α₂ α₂ ℂ) (p : ι₁ × ι₂) (a b : α₁ × α₂) :
    prodOp op₁ op₂ p a b = op₁ p.1 a.1 b.1 * op₂ p.2 a.2 b.2 := rfl

/-- Binary product commutation phase `φ₁ p.1 q.1 * φ₂ p.2 q.2`. -/
def prodCommPhase {ι₁ ι₂ : Type*} (φ₁ : ι₁ → ι₁ → ℂ) (φ₂ : ι₂ → ι₂ → ℂ) (p q : ι₁ × ι₂) : ℂ :=
  φ₁ p.1 q.1 * φ₂ p.2 q.2

/-- Definitional expansion of `prodCommPhase`. -/
theorem prodCommPhase_def {ι₁ ι₂ : Type*} (φ₁ : ι₁ → ι₁ → ℂ) (φ₂ : ι₂ → ι₂ → ℂ)
    (p q : ι₁ × ι₂) : prodCommPhase φ₁ φ₂ p q = φ₁ p.1 q.1 * φ₂ p.2 q.2 := rfl

/-- Pointwise evaluation of `prodCommPhase`. -/
@[simp, grind =] theorem prodCommPhase_apply {ι₁ ι₂ : Type*} (φ₁ : ι₁ → ι₁ → ℂ)
    (φ₂ : ι₂ → ι₂ → ℂ) (p q : ι₁ × ι₂) : prodCommPhase φ₁ φ₂ p q = φ₁ p.1 q.1 * φ₂ p.2 q.2 := rfl

/-- Binary Kronecker product of two unitary bases is a unitary basis. -/
theorem isUnitaryBasis_prodOp {α₁ α₂ ι₁ ι₂ : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype ι₁] [Fintype ι₂]
    {op₁ : ι₁ → Matrix α₁ α₁ ℂ} {id₁ : ι₁} {op₂ : ι₂ → Matrix α₂ α₂ ℂ} {id₂ : ι₂}
    (hB₁ : IsUnitaryBasis op₁ id₁) (hB₂ : IsUnitaryBasis op₂ id₂) :
    IsUnitaryBasis (prodOp op₁ op₂) (id₁, id₂) where
  nonempty_site := ⟨(Classical.choice hB₁.nonempty_site, Classical.choice hB₂.nonempty_site)⟩
  card_eq_sq := by
    rw [Fintype.card_prod, Fintype.card_prod, hB₁.card_eq_sq, hB₂.card_eq_sq, mul_pow]
  op_idIdx := by rw [prodOp_def, hB₁.op_idIdx, hB₂.op_idIdx, Matrix.one_kronecker_one]
  mem_unitaryGroup p :=
    Matrix.kronecker_mem_unitary (hB₁.mem_unitaryGroup p.1) (hB₂.mem_unitaryGroup p.2)
  trace_conjTranspose_mul_ne p q hpq := by
    rw [prodOp_def, prodOp_def, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
    by_cases h1 : p.1 = q.1
    · rw [hB₂.trace_conjTranspose_mul_ne (fun h2 ↦ hpq (Prod.ext h1 h2)), mul_zero]
    · rw [hB₁.trace_conjTranspose_mul_ne h1, zero_mul]

/-- Binary Kronecker product of two nice error bases is a nice error basis with phase order
`Nat.lcm r₁ r₂`. -/
theorem isErrorBasis_prodOp {α₁ α₂ ι₁ ι₂ : Type*} [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype ι₁] [Fintype ι₂]
    {op₁ : ι₁ → Matrix α₁ α₁ ℂ} {id₁ : ι₁} {φ₁ : ι₁ → ι₁ → ℂ} {r₁ : ℕ}
    {op₂ : ι₂ → Matrix α₂ α₂ ℂ} {id₂ : ι₂} {φ₂ : ι₂ → ι₂ → ℂ} {r₂ : ℕ}
    (hE₁ : IsErrorBasis op₁ id₁ φ₁ r₁) (hE₂ : IsErrorBasis op₂ id₂ φ₂ r₂) :
    IsErrorBasis (prodOp op₁ op₂) (id₁, id₂) (prodCommPhase φ₁ φ₂) (Nat.lcm r₁ r₂) where
  toIsUnitaryBasis := isUnitaryBasis_prodOp hE₁.toIsUnitaryBasis hE₂.toIsUnitaryBasis
  rootOrder_pos := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hE₁.rootOrder_pos.ne' hE₂.rootOrder_pos.ne')
  comm_mul p q := by
    rw [prodOp_def, prodOp_def, ← Matrix.mul_kronecker_mul, hE₁.comm_mul, hE₂.comm_mul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, prodCommPhase_apply,
      ← Matrix.mul_kronecker_mul]
  commPhase_pow p q := by
    rw [prodCommPhase_apply, mul_pow]
    obtain ⟨k₁, hk₁⟩ := Nat.dvd_lcm_left r₁ r₂
    obtain ⟨k₂, hk₂⟩ := Nat.dvd_lcm_right r₁ r₂
    have h1 : φ₁ p.1 q.1 ^ Nat.lcm r₁ r₂ = 1 := by rw [hk₁, pow_mul, hE₁.commPhase_pow, one_pow]
    have h2 : φ₂ p.2 q.2 ^ Nat.lcm r₁ r₂ = 1 := by rw [hk₂, pow_mul, hE₂.commPhase_pow, one_pow]
    rw [h1, h2, one_mul]

/-- Reindexed operator family along equivalences `eα : α ≃ β` and `eι : ι ≃ κ`. -/
def reindexOp {α β ι κ : Type*} (eα : α ≃ β) (eι : ι ≃ κ)
    (op : ι → Matrix α α ℂ) (k : κ) : Matrix β β ℂ := (op (eι.symm k)).reindex eα eα

/-- Definitional expansion of `reindexOp`. -/
theorem reindexOp_def {α β ι κ : Type*} (eα : α ≃ β) (eι : ι ≃ κ)
    (op : ι → Matrix α α ℂ) (k : κ) : reindexOp eα eι op k = (op (eι.symm k)).reindex eα eα := rfl

/-- Entrywise evaluation of `reindexOp`. -/
@[simp, grind =] theorem reindexOp_apply {α β ι κ : Type*} (eα : α ≃ β) (eι : ι ≃ κ)
    (op : ι → Matrix α α ℂ) (k : κ) (x y : β) :
    reindexOp eα eι op k x y = op (eι.symm k) (eα.symm x) (eα.symm y) := rfl

/-- Reindexed commutation phase table along `eι : ι ≃ κ`. -/
def reindexCommPhase {ι κ : Type*} (eι : ι ≃ κ) (commPhase : ι → ι → ℂ) (k l : κ) : ℂ :=
  commPhase (eι.symm k) (eι.symm l)

/-- Definitional expansion of `reindexCommPhase`. -/
theorem reindexCommPhase_def {ι κ : Type*} (eι : ι ≃ κ) (commPhase : ι → ι → ℂ) (k l : κ) :
    reindexCommPhase eι commPhase k l = commPhase (eι.symm k) (eι.symm l) := rfl

/-- Pointwise evaluation of `reindexCommPhase`. -/
@[simp, grind =] theorem reindexCommPhase_apply {ι κ : Type*} (eι : ι ≃ κ)
    (commPhase : ι → ι → ℂ) (k l : κ) :
    reindexCommPhase eι commPhase k l = commPhase (eι.symm k) (eι.symm l) := rfl

/-- Reindexing preserves `IsUnitaryBasis`. -/
theorem isUnitaryBasis_reindexOp {α β ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [Fintype β] [DecidableEq β] [Fintype κ] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (eα : α ≃ β) (eι : ι ≃ κ) (hB : IsUnitaryBasis op idIdx) :
    IsUnitaryBasis (reindexOp eα eι op) (eι idIdx) :=
  (hB.congr eα eι).of_fun_eq (fun _ ↦ rfl) rfl

/-- Reindexing preserves `IsErrorBasis`. -/
theorem isErrorBasis_reindexOp {α β ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [Fintype β] [DecidableEq β] [Fintype κ] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (eα : α ≃ β) (eι : ι ≃ κ) (hE : IsErrorBasis op idIdx commPhase rootOrder) :
    IsErrorBasis (reindexOp eα eι op) (eι idIdx) (reindexCommPhase eι commPhase) rootOrder :=
  hE.congr eα eι

end ProductsAndReindex


/-! ### 4. Concrete witnesses on `Fin 2` and `Fin 2 × Fin 2` -/

section Witnesses

/-- Single-qubit Pauli operator family indexed by `Fin 2 × Fin 2`:
`(0, 0) ↦ I`, `(0, 1) ↦ Z`, `(1, 0) ↦ X`, `(1, 1) ↦ X * Z`. -/
def pauliFinTwoOp (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  match p with
  | (0, 0) => 1
  | (0, 1) => Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  | (1, 0) => Matrix.of fun i j ↦ if i = j then 0 else 1
  | (1, 1) => Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -1 else 1)

/-- Definitional expansion of `pauliFinTwoOp`. -/
theorem pauliFinTwoOp_def (p : Fin 2 × Fin 2) :
    pauliFinTwoOp p = match p with
      | (0, 0) => 1
      | (0, 1) => Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
      | (1, 0) => Matrix.of fun i j ↦ if i = j then 0 else 1
      | (1, 1) => Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then -1 else 1) := rfl

/-- Evaluation of `pauliFinTwoOp (0, 0)` as the identity matrix. -/
@[simp, grind =] theorem pauliFinTwoOp_zero_zero : pauliFinTwoOp (0, 0) = 1 := rfl

/-- Commutation phase `(-1) ^ (p.2.val * q.1.val + p.1.val * q.2.val)` on `Fin 2 × Fin 2`. -/
def pauliFinTwoCommPhase (p q : Fin 2 × Fin 2) : ℂ :=
  (-1 : ℂ) ^ (p.2.val * q.1.val + p.1.val * q.2.val)

/-- Definitional expansion of `pauliFinTwoCommPhase`. -/
theorem pauliFinTwoCommPhase_def (p q : Fin 2 × Fin 2) :
    pauliFinTwoCommPhase p q = (-1 : ℂ) ^ (p.2.val * q.1.val + p.1.val * q.2.val) := rfl

/-- Pointwise evaluation of `pauliFinTwoCommPhase`. -/
@[simp, grind =] theorem pauliFinTwoCommPhase_apply (p q : Fin 2 × Fin 2) :
    pauliFinTwoCommPhase p q = (-1 : ℂ) ^ (p.2.val * q.1.val + p.1.val * q.2.val) := rfl

/-- The single-qubit Pauli operators form a unitary basis on `Fin 2`. -/
theorem isUnitaryBasis_pauliFinTwo :
    IsUnitaryBasis pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2)) where
  nonempty_site := ⟨0⟩
  card_eq_sq := by simp
  op_idIdx := rfl
  mem_unitaryGroup p := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliFinTwoOp, Matrix.mul_apply, Matrix.one_apply])
  trace_conjTranspose_mul_ne := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      first
      | (exfalso; exact hne rfl)
      | simp [pauliFinTwoOp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit Pauli operators form a nice error basis of order `2` on `Fin 2`. -/
theorem isErrorBasis_pauliFinTwo :
    IsErrorBasis pauliFinTwoOp ((0 : Fin 2), (0 : Fin 2)) pauliFinTwoCommPhase 2 where
  toIsUnitaryBasis := isUnitaryBasis_pauliFinTwo
  rootOrder_pos := by decide
  comm_mul p q := by
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliFinTwoOp, pauliFinTwoCommPhase, Matrix.mul_apply, Fin.sum_univ_two])
  commPhase_pow p q := by
    rw [pauliFinTwoCommPhase_apply, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Positive witness: `Fin 2` admits a nice error basis. -/
theorem exists_isErrorBasis_fin_two :
    ∃ (op : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (idIdx : Fin 2 × Fin 2)
      (φ : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ) (r : ℕ), IsErrorBasis op idIdx φ r :=
  ⟨pauliFinTwoOp, (0, 0), pauliFinTwoCommPhase, 2, isErrorBasis_pauliFinTwo⟩

/-- Negative witness: a constant family on `Fin 2` is not a unitary basis. -/
theorem exists_not_isUnitaryBasis_fin_two :
    ∃ (op : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (idIdx : Fin 2 × Fin 2),
      ¬ IsUnitaryBasis op idIdx := by
  refine ⟨fun _ ↦ 1, (0, 0), fun h ↦ ?_⟩
  have htr := h.trace_conjTranspose_mul_ne (i := (0, 0)) (j := (0, 1)) (by decide)
  simp [Matrix.trace_one] at htr

private def twistUnitaryFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  ((5 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦
    if i = j then (3 : ℂ) else if i = 0 then (4 : ℂ) else (-4 : ℂ)

private lemma twistUnitaryFinTwo_mem_unitaryGroup :
    twistUnitaryFinTwo ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [twistUnitaryFinTwo, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)

private def twistedProdOp :
    ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p ↦
  if p.1 = (1, 0) then pauliFinTwoOp p.1 ⊗ₖ (twistUnitaryFinTwo * pauliFinTwoOp p.2)
  else pauliFinTwoOp p.1 ⊗ₖ pauliFinTwoOp p.2

/-- Separation witness: there exists a 4-dimensional unitary basis (`Fin 2 × Fin 2`) that is not a
nice error basis for any commutation phase table or root order. -/
theorem exists_isUnitaryBasis_not_isErrorBasis :
    ∃ (op : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) →
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (idIdx : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)),
      IsUnitaryBasis op idIdx ∧ ∀ φ r, ¬ IsErrorBasis op idIdx φ r := by
  have hB : IsUnitaryBasis twistedProdOp ((0, 0), (0, 0)) := by
    have hprod := isUnitaryBasis_prodOp isUnitaryBasis_pauliFinTwo isUnitaryBasis_pauliFinTwo
    refine ⟨hprod.nonempty_site, hprod.card_eq_sq, ?_, ?_, ?_⟩
    · simp [twistedProdOp, pauliFinTwoOp_zero_zero]
    · intro p; dsimp only [twistedProdOp]; split_ifs with hp
      · exact Matrix.kronecker_mem_unitary (isUnitaryBasis_pauliFinTwo.mem_unitaryGroup p.1)
          (Submonoid.mul_mem _ twistUnitaryFinTwo_mem_unitaryGroup
            (isUnitaryBasis_pauliFinTwo.mem_unitaryGroup p.2))
      · exact hprod.mem_unitaryGroup p
    · intro p q hpq; dsimp only [twistedProdOp]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        by_cases hp : p.1 = (1, 0) <;> by_cases hq : q.1 = (1, 0)
        · simp only [hp, hq, ↓reduceIte, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
          have hW' : twistUnitaryFinTwoᴴ * twistUnitaryFinTwo = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp twistUnitaryFinTwo_mem_unitaryGroup
          have hW : (twistUnitaryFinTwo * pauliFinTwoOp p.2)ᴴ *
              (twistUnitaryFinTwo * pauliFinTwoOp q.2) =
              (pauliFinTwoOp p.2)ᴴ * pauliFinTwoOp q.2 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc twistUnitaryFinTwoᴴ, hW', Matrix.one_mul]
          rw [hW, isUnitaryBasis_pauliFinTwo.trace_conjTranspose_mul_ne h2, mul_zero]
        · exact absurd (h1.symm.trans hp) hq
        · exact absurd (h1.trans hq) hp
        · simp only [hp, hq, ↓reduceIte, Matrix.conjTranspose_kronecker,
            ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
            isUnitaryBasis_pauliFinTwo.trace_conjTranspose_mul_ne h2, mul_zero]
      · split_ifs <;>
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
            isUnitaryBasis_pauliFinTwo.trace_conjTranspose_mul_ne h1, zero_mul]
  refine ⟨twistedProdOp, ((0, 0), (0, 0)), hB, fun φ r hE ↦ ?_⟩
  have hcomm := hE.comm_mul ((1, 0), (0, 0)) ((0, 0), (0, 1))
  have h00 := congr_fun₂ hcomm (0, 0) (1, 0)
  have h10 := congr_fun₂ hcomm (0, 1) (1, 0)
  simp only [twistedProdOp, ↓reduceIte, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, pauliFinTwoOp,
    twistUnitaryFinTwo, Fin.sum_univ_two] at h00 h10
  norm_num at h00 h10
  rw [h00, one_mul] at h10
  norm_num at h10

end Witnesses

end QuantumInformation

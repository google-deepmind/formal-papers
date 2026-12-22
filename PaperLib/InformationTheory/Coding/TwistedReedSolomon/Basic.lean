module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.LCD

import Mathlib.Tactic.LinearCombination

/-!
# Linear Complementary Pairs and Twisted Reed–Solomon Codes

This module introduces linear complementary pairs (`PaperLib.Submodule.IsLCP`) of submodules and
linear codes, row-stacked square generator matrices
(`PaperLib.InformationTheory.Coding.stackGenMatrix`), and Twisted Generalized Reed–Solomon
(`PaperLib.InformationTheory.Coding.tgrsCode`) and Twisted Reed–Solomon
(`PaperLib.InformationTheory.Coding.trsCode`) evaluation codes over arbitrary fields, proved under
standard Lean axioms.

For codes `C` and `D` of complementary dimensions `k` and `n - k` with generator matrices `G_C` and
`G_D`, `PaperLib.Submodule.IsLCP C D` holds if and only if the stacked `n × n` matrix
`stackGenMatrix hk G_C G_D` is invertible (`IsUnit`), equivalently has nonzero determinant. For
Twisted Reed–Solomon codes with twist positions `t_j` and hook positions `h_j`, factoring the
generator matrix `trsGeneratorMatrix α k t h η` through the square Vandermonde matrix
`grsVandermonde α 1 n` via the sparse coefficient matrix `trsCoeffMatrix n k t h η` reduces the
LCP condition on a pair of TRS codes of dimensions `k` and `n - k` to invertibility (or trivial
row-combination kernel) of the stacked coefficient matrix.

## Main definitions

* `PaperLib.Submodule.IsLCP`: linear complementary pairs `(C, D)` of submodules satisfying
  `C ⊓ D = ⊥ ∧ C ⊔ D = ⊤`.
* `PaperLib.InformationTheory.Coding.stackGenMatrix`: row-stacked square `n × n` matrix built from
  `k × n` and `(n - k) × n` generator matrices.
* `PaperLib.InformationTheory.Coding.twistedPolyLinearMap`,
  `PaperLib.InformationTheory.Coding.twistedPolySubspace`: twisted polynomial encoding linear map
  `F[X]_{< k} →ₗ[F] F[X]` and twisted polynomial subspace.
* `PaperLib.InformationTheory.Coding.tgrsEvalLinearMap`,
  `PaperLib.InformationTheory.Coding.tgrsCode`, `PaperLib.InformationTheory.Coding.trsCode`:
  weighted twisted evaluation map and TGRS / TRS evaluation linear codes.
* `PaperLib.InformationTheory.Coding.tgrsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.trsGeneratorMatrix`: explicit generator matrices for TGRS and
  TRS codes.
* `PaperLib.InformationTheory.Coding.vandermondeRow`,
  `PaperLib.InformationTheory.Coding.vandermondeBasis`,
  `PaperLib.InformationTheory.Coding.trsCoeffMatrix`: Vandermonde evaluation vectors, basis of
  `Fin n → F`, and the sparse Vandermonde coefficient matrix for TRS codes.

## Main results

* `PaperLib.Submodule.isLCP_def`, `PaperLib.Submodule.isLCP_iff_isCompl`,
  `PaperLib.Submodule.IsLCP.isCompl`, `PaperLib.Submodule.IsLCP.inf_eq_bot`,
  `PaperLib.Submodule.IsLCP.sup_eq_top`, `PaperLib.Submodule.IsLCP.disjoint`: basic lattice
  characterizations of linear complementary pairs.
* `PaperLib.Submodule.IsLCP.symm`, `PaperLib.Submodule.isLCP_symm`,
  `PaperLib.Submodule.isLCP_euclideanDual_iff`,
  `PaperLib.Submodule.isLCP_euclideanDual_iff_isLCD`,
  `PaperLib.Submodule.IsLCP.finrank_add_finrank_eq`,
  `PaperLib.Submodule.isLCP_iff_inf_eq_bot_of_finrank_add_eq`,
  `PaperLib.Submodule.isLCP_iff_sup_eq_top_of_finrank_add_eq`: symmetry, duality invariance, LCD
  specialization, and finite-dimensional characterizations of linear complementary pairs.
* `PaperLib.InformationTheory.Coding.stackGenMatrix_def`,
  `PaperLib.InformationTheory.Coding.stackGenMatrix_apply_castAdd`,
  `PaperLib.InformationTheory.Coding.stackGenMatrix_apply_natAdd`,
  `PaperLib.InformationTheory.Coding.vecMul_stackGenMatrix`,
  `PaperLib.InformationTheory.Coding.stackGenMatrix_mul`,
  `PaperLib.InformationTheory.Coding.generatedBy_stackGenMatrix`,
  `PaperLib.InformationTheory.Coding.isUnit_stackGenMatrix_iff_forall_vecMul_eq_zero`,
  `PaperLib.InformationTheory.Coding.LinearCode.isLCP_iff_isUnit_stackGenMatrix`,
  `PaperLib.InformationTheory.Coding.LinearCode.isLCP_iff_det_stackGenMatrix_ne_zero`: stacked
  generator-matrix algebra and invertibility/determinant LCP criteria.
* `PaperLib.InformationTheory.Coding.coeff_twistedPolyLinearMap_of_lt`,
  `PaperLib.InformationTheory.Coding.injective_twistedPolyLinearMap`,
  `PaperLib.InformationTheory.Coding.finrank_twistedPolySubspace`,
  `PaperLib.InformationTheory.Coding.twistedPolyLinearMap_mem_degreeLT`: coefficient separation,
  injectivity, dimension, and degree bounds for twisted polynomials.
* `PaperLib.InformationTheory.Coding.injective_tgrsEvalLinearMap`,
  `PaperLib.InformationTheory.Coding.tgrsEncodingEquiv`,
  `PaperLib.InformationTheory.Coding.trsEncodingEquiv`,
  `PaperLib.InformationTheory.Coding.finrank_tgrsCode`,
  `PaperLib.InformationTheory.Coding.finrank_trsCode`,
  `PaperLib.InformationTheory.Coding.tgrsCode_ne_bot`,
  `PaperLib.InformationTheory.Coding.trsCode_ne_bot`,
  `PaperLib.InformationTheory.Coding.le_hammingMinDist_tgrsCode`,
  `PaperLib.InformationTheory.Coding.le_hammingMinDist_trsCode`,
  `PaperLib.InformationTheory.Coding.tgrsCode_le_grsCode`,
  `PaperLib.InformationTheory.Coding.trsCode_le_reedSolomonCode`,
  `PaperLib.InformationTheory.Coding.tgrsCode_reindex`,
  `PaperLib.InformationTheory.Coding.trsCode_reindex`,
  `PaperLib.InformationTheory.Coding.isPermutationEquivalent_tgrsCode_comp`,
  `PaperLib.InformationTheory.Coding.isPermutationEquivalent_trsCode_comp`,
  `PaperLib.InformationTheory.Coding.generatedBy_tgrsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.generatedBy_trsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.isGeneratorMatrix_tgrsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.isGeneratorMatrix_trsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.linearIndependent_row_tgrsGeneratorMatrix`,
  `PaperLib.InformationTheory.Coding.linearIndependent_row_trsGeneratorMatrix`: TGRS and TRS
  encoding isomorphisms, dimensions, distance bounds, GRS containment, permutation transport, and
  full-rank generator matrices.
* `PaperLib.InformationTheory.Coding.tgrsCode_eq_map_trsCode`,
  `PaperLib.InformationTheory.Coding.isMonomialEquivalent_tgrsCode_trsCode`,
  `PaperLib.InformationTheory.Coding.hammingMinDist_tgrsCode_eq_trsCode`,
  `PaperLib.InformationTheory.Coding.isMDS_tgrsCode_iff_trsCode`: monomial equivalence between
  TGRS and TRS codes, preserving minimum Hamming distance and MDS optimality.
* `PaperLib.InformationTheory.Coding.grsVandermonde_one_row`,
  `PaperLib.InformationTheory.Coding.isUnit_grsVandermonde_one`,
  `PaperLib.InformationTheory.Coding.trsCoeffMatrix_row_eq_single`,
  `PaperLib.InformationTheory.Coding.trsCoeffMatrix_row_eq_single_add`,
  `PaperLib.InformationTheory.Coding.trsGeneratorMatrix_eq_trsCoeffMatrix_mul_vandermonde`,
  `PaperLib.InformationTheory.Coding.isLCP_trsCode_iff_isUnit_stack_trsCoeffMatrix`,
  `PaperLib.InformationTheory.Coding.isLCP_trsCode_iff_det_stack_trsCoeffMatrix_ne_zero`,
  `PaperLib.InformationTheory.Coding.isLCP_trsCode_iff_forall_vecMul_eq_zero`: Vandermonde
  factorization and algebraic LCP criteria for TRS codes.

## References

* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed-Solomon codes", *IEEE International
  Symposium on Information Theory (ISIT)* (2017), doi:10.1109/isit.2017.8006545.
* P. Beelen, S. Puchinger, and J. Rosenkilde, "Twisted Reed–Solomon codes", *IEEE Trans. Inform.
  Theory* 68 (2022), 3047–3061, doi:10.1109/tit.2022.3146254.
* C. Carlet and S. Guilley, "Complementary dual codes for counter-measures to side-channel
  attacks", *Adv. Math. Commun.* 10 (2016), 131–150, doi:10.3934/amc.2016.10.131.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, doi:10.1016/s0924-6509(08)x7030-8.
* Shuo Sun, Wenwen Chen, Chao Liu, Yaozong Zhang, Xiaoqiang Wang, *Constructions of LCPs and LCD
  codes from twisted Reed-Solomon codes*, arXiv:2609.16921 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

/-! ### Linear complementary pairs of submodules -/

namespace PaperLib.Submodule

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Two submodules `C` and `D` form a *linear complementary pair* (*LCP*) when their intersection
is `⊥` and their sum is `⊤`. -/
def IsLCP (C D : _root_.Submodule R M) : Prop :=
  C ⊓ D = ⊥ ∧ C ⊔ D = ⊤

/-- Definitional characterization of `PaperLib.Submodule.IsLCP`. -/
theorem isLCP_def {C D : _root_.Submodule R M} :
    IsLCP C D ↔ C ⊓ D = ⊥ ∧ C ⊔ D = ⊤ :=
  Iff.rfl

/-- Two submodules form a linear complementary pair if and only if they are lattice complements. -/
@[simp]
theorem isLCP_iff_isCompl {C D : _root_.Submodule R M} :
    IsLCP C D ↔ IsCompl C D := by
  rw [isLCP_def, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- A linear complementary pair is a pair of lattice complements. -/
theorem IsLCP.isCompl {C D : _root_.Submodule R M} (h : IsLCP C D) :
    IsCompl C D :=
  isLCP_iff_isCompl.mp h

/-- The intersection of a linear complementary pair is `⊥`. -/
theorem IsLCP.inf_eq_bot {C D : _root_.Submodule R M} (h : IsLCP C D) :
    C ⊓ D = ⊥ :=
  h.1

/-- The supremum of a linear complementary pair is `⊤`. -/
theorem IsLCP.sup_eq_top {C D : _root_.Submodule R M} (h : IsLCP C D) :
    C ⊔ D = ⊤ :=
  h.2

/-- A linear complementary pair is disjoint. -/
theorem IsLCP.disjoint {C D : _root_.Submodule R M} (h : IsLCP C D) :
    Disjoint C D :=
  disjoint_iff.mpr h.1

/-- The linear complementary pair relation is symmetric. -/
theorem IsLCP.symm {C D : _root_.Submodule R M} (h : IsLCP C D) :
    IsLCP D C :=
  ⟨by rw [inf_comm]; exact h.1, by rw [sup_comm]; exact h.2⟩

/-- Symmetry equivalence for linear complementary pairs. -/
theorem isLCP_symm {C D : _root_.Submodule R M} :
    IsLCP C D ↔ IsLCP D C :=
  ⟨IsLCP.symm, IsLCP.symm⟩

end Semiring

section Field

section FiniteDim

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [Module.Finite F M]

/-- The dimensions of a linear complementary pair in a finite-dimensional vector space sum to the
ambient dimension. -/
theorem IsLCP.finrank_add_finrank_eq {C D : _root_.Submodule F M} (h : IsLCP C D) :
    Module.finrank F C + Module.finrank F D = Module.finrank F M := by
  have hsum := _root_.Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  exact hsum.symm

/-- When the dimensions of `C` and `D` sum to the ambient dimension, `IsLCP C D` is equivalent to
trivial intersection `C ⊓ D = ⊥`. -/
theorem isLCP_iff_inf_eq_bot_of_finrank_add_eq {C D : _root_.Submodule F M}
    (hdim : Module.finrank F C + Module.finrank F D = Module.finrank F M) :
    IsLCP C D ↔ C ⊓ D = ⊥ := by
  have hsum := _root_.Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [isLCP_def]
  refine ⟨fun h ↦ h.1, fun hinf ↦ ⟨hinf, ?_⟩⟩
  rw [hinf, finrank_bot, add_zero] at hsum
  exact _root_.Submodule.eq_top_of_finrank_eq (hsum.trans hdim)

/-- When the dimensions of `C` and `D` sum to the ambient dimension, `IsLCP C D` is equivalent to
spanning `C ⊔ D = ⊤`. -/
theorem isLCP_iff_sup_eq_top_of_finrank_add_eq {C D : _root_.Submodule F M}
    (hdim : Module.finrank F C + Module.finrank F D = Module.finrank F M) :
    IsLCP C D ↔ C ⊔ D = ⊤ := by
  have hsum := _root_.Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [isLCP_def]
  refine ⟨fun h ↦ h.2, fun hsup ↦ ⟨?_, hsup⟩⟩
  rw [hsup, finrank_top] at hsum
  have hzero : Module.finrank F ↥(C ⊓ D) = 0 := by omega
  exact _root_.Submodule.finrank_eq_zero.mp hzero

end FiniteDim

/-- Over a field, a code and its Euclidean dual form a linear complementary pair if and only if
the code is LCD. -/
theorem isLCP_euclideanDual_iff_isLCD {F ι : Type*} [Field F] [Fintype ι]
    {C : _root_.Submodule F (ι → F)} :
    IsLCP C C.euclideanDual ↔ C.IsLCD := by
  rw [isLCP_iff_isCompl, _root_.Submodule.isLCD_iff_isCompl]

/-- Over a field, `(C, D)` is a linear complementary pair if and only if
`(C.euclideanDual, D.euclideanDual)` is a linear complementary pair. -/
theorem isLCP_euclideanDual_iff {F ι : Type*} [Field F] [Fintype ι]
    {C D : _root_.Submodule F (ι → F)} :
    IsLCP C.euclideanDual D.euclideanDual ↔ IsLCP C D := by
  have fwd : ∀ {A B : _root_.Submodule F (ι → F)},
      IsLCP A B → IsLCP A.euclideanDual B.euclideanDual := by
    intro A B h
    have hdim : Module.finrank F A.euclideanDual + Module.finrank F B.euclideanDual =
        Module.finrank F (ι → F) := by
      have hA := _root_.Submodule.finrank_add_finrank_euclideanDual A
      have hB := _root_.Submodule.finrank_add_finrank_euclideanDual B
      have hAB := h.finrank_add_finrank_eq
      have hcard := Module.finrank_fintype_fun_eq_card F (η := ι)
      omega
    refine (isLCP_iff_inf_eq_bot_of_finrank_add_eq hdim).mpr ?_
    refine (_root_.Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    rw [_root_.Submodule.mem_inf, _root_.Submodule.mem_euclideanDual,
      _root_.Submodule.mem_euclideanDual] at hx
    obtain ⟨hxA, hxB⟩ := hx
    ext i
    classical
    have hmem : Pi.single i (1 : F) ∈ A ⊔ B := h.sup_eq_top ▸ _root_.Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := _root_.Submodule.mem_sup.mp hmem
    have hdot : (Pi.single i (1 : F)) ⬝ᵥ x = 0 := by
      rw [← hab, add_dotProduct, hxA a ha, hxB b hb, add_zero]
    rwa [single_dotProduct, one_mul] at hdot
  refine ⟨fun h ↦ ?_, fwd⟩
  have h' := fwd h
  rwa [_root_.Submodule.euclideanDual_euclideanDual,
    _root_.Submodule.euclideanDual_euclideanDual] at h'

end Field

end PaperLib.Submodule

/-! ### Row-stacked generator matrices and LCP characterizations -/

namespace PaperLib.InformationTheory.Coding

open TauCeti

section StackGenMatrix

/-- Stack a `k × n` matrix `G_C` above an `(n - k) × n` matrix `G_D` into a square `n × n`
matrix indexed by `Fin n`. -/
def stackGenMatrix {F : Type*} {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  (Matrix.fromRows G_C G_D).reindex
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))) (Equiv.refl (Fin n))

/-- Definitional expansion of `stackGenMatrix`. -/
theorem stackGenMatrix_def {F : Type*} {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F) :
    stackGenMatrix hk G_C G_D =
      (Matrix.fromRows G_C G_D).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))) (Equiv.refl (Fin n)) := (rfl)

/-- Top-block entry formula for `stackGenMatrix`. -/
@[simp]
theorem stackGenMatrix_apply_castAdd {F : Type*} {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F)
    (r : Fin k) (j : Fin n) :
    stackGenMatrix hk G_C G_D (Fin.cast (Nat.add_sub_of_le hk) (r.castAdd (n - k))) j =
      G_C r j := by
  rw [stackGenMatrix_def]
  change Matrix.fromRows G_C G_D (finSumFinEquiv.symm (r.castAdd (n - k))) j = G_C r j
  rw [finSumFinEquiv_symm_apply_castAdd, Matrix.fromRows_apply_inl]

/-- Bottom-block entry formula for `stackGenMatrix`. -/
@[simp]
theorem stackGenMatrix_apply_natAdd {F : Type*} {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F)
    (s : Fin (n - k)) (j : Fin n) :
    stackGenMatrix hk G_C G_D (Fin.cast (Nat.add_sub_of_le hk) (s.natAdd k)) j =
      G_D s j := by
  rw [stackGenMatrix_def]
  change Matrix.fromRows G_C G_D (finSumFinEquiv.symm (s.natAdd k)) j = G_D s j
  rw [finSumFinEquiv_symm_apply_natAdd, Matrix.fromRows_apply_inr]

/-- Left row-vector multiplication by `stackGenMatrix` decomposes into the sum of row-vector
multiplications against the top and bottom blocks. -/
theorem vecMul_stackGenMatrix {F : Type*} [Semiring F] {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F) (v : Fin n → F) :
    v ᵥ* stackGenMatrix hk G_C G_D =
      (fun r : Fin k ↦ v (Fin.cast (Nat.add_sub_of_le hk) (r.castAdd (n - k)))) ᵥ* G_C +
        (fun s : Fin (n - k) ↦ v (Fin.cast (Nat.add_sub_of_le hk) (s.natAdd k))) ᵥ* G_D := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [e]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [e]

/-- Right multiplication of a stacked matrix `stackGenMatrix hk G_C G_D` by `V` distributes into
the blocks `G_C * V` and `G_D * V`. -/
theorem stackGenMatrix_mul {F : Type*} [Semiring F] {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F)
    (V : Matrix (Fin n) (Fin n) F) :
    stackGenMatrix hk G_C G_D * V = stackGenMatrix hk (G_C * V) (G_D * V) := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  ext i j
  rw [stackGenMatrix_def, stackGenMatrix_def, Matrix.mul_apply]
  change ∑ l, Matrix.fromRows G_C G_D (e.symm i) l * V l j =
    Matrix.fromRows (G_C * V) (G_D * V) (e.symm i) j
  rw [← Matrix.fromRows_mul, Matrix.mul_apply]

/-- The row code generated by `stackGenMatrix hk G_C G_D` is the supremum of the row codes
generated by `G_C` and `G_D`. -/
@[simp]
theorem generatedBy_stackGenMatrix {F : Type*} [Field F] {n k : ℕ} (hk : k ≤ n)
    (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F) :
    (stackGenMatrix hk G_C G_D).generatedBy = G_C.generatedBy ⊔ G_D.generatedBy := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hsub : stackGenMatrix hk G_C G_D = (Matrix.fromRows G_C G_D).submatrix e.symm id := rfl
  rw [hsub, Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e.symm e.symm.surjective,
    Matrix.generatedBy_fromRows]

/-- Invertibility of `stackGenMatrix hk G_C G_D` over a field is equivalent to triviality of
all linear combinations `a ᵥ* G_C + c ᵥ* G_D = 0`. -/
theorem isUnit_stackGenMatrix_iff_forall_vecMul_eq_zero {F : Type*} [Field F] {n k : ℕ}
    (hk : k ≤ n) (G_C : Matrix (Fin k) (Fin n) F) (G_D : Matrix (Fin (n - k)) (Fin n) F) :
    IsUnit (stackGenMatrix hk G_C G_D) ↔
      ∀ (a : Fin k → F) (c : Fin (n - k) → F), a ᵥ* G_C + c ᵥ* G_D = 0 → a = 0 ∧ c = 0 := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← Matrix.vecMul_injective_iff_isUnit, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
  constructor
  · intro hinj a c hac
    let v : Fin n → F := Sum.elim a c ∘ e.symm
    have hv0 : v ᵥ* stackGenMatrix hk G_C G_D = 0 := by
      rw [vecMul_stackGenMatrix]
      have ha :
          (fun r : Fin k ↦ v (Fin.cast (Nat.add_sub_of_le hk) (r.castAdd (n - k)))) = a := by
        ext r; simp [v, e]
      have hc :
          (fun s : Fin (n - k) ↦ v (Fin.cast (Nat.add_sub_of_le hk) (s.natAdd k))) = c := by
        ext s; simp [v, e]
      rw [ha, hc, hac]
    have hv : v = 0 := hinj v hv0
    refine ⟨funext fun r ↦ ?_, funext fun s ↦ ?_⟩
    · simpa [v, e] using congrFun hv (e (Sum.inl r))
    · simpa [v, e] using congrFun hv (e (Sum.inr s))
  · intro hforall v hv
    rw [Matrix.vecMulLinear_apply, vecMul_stackGenMatrix] at hv
    obtain ⟨ha, hc⟩ := hforall _ _ hv
    ext i
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl r => simpa [e] using congrFun ha r
    | inr s => simpa [e] using congrFun hc s

end StackGenMatrix

namespace LinearCode

variable {F : Type*} [Field F] {n k : ℕ}

/-- Two linear codes `C` and `D` of complementary dimensions `k` and `n - k` with generator
matrices `G_C` and `G_D` form a linear complementary pair if and only if their stacked generator
matrix `stackGenMatrix hk G_C G_D` is a unit. -/
theorem isLCP_iff_isUnit_stackGenMatrix (hk : k ≤ n) {C D : LinearCode F (Fin n)}
    {G_C : Matrix (Fin k) (Fin n) F} {G_D : Matrix (Fin (n - k)) (Fin n) F}
    (hGC : C.IsGeneratorMatrix G_C) (hGD : D.IsGeneratorMatrix G_D)
    (hdimC : Module.finrank F C = k) (hdimD : Module.finrank F D = n - k) :
    PaperLib.Submodule.IsLCP C D ↔ IsUnit (stackGenMatrix hk G_C G_D) := by
  have hdim : Module.finrank F C + Module.finrank F D = Module.finrank F (Fin n → F) := by
    rw [hdimC, hdimD, Module.finrank_fin_fun]
    exact Nat.add_sub_of_le hk
  have hsup : C ⊔ D = (stackGenMatrix hk G_C G_D).generatedBy := by
    rw [generatedBy_stackGenMatrix, (TauCeti.LinearCode.isGeneratorMatrix_def C G_C).mp hGC,
      (TauCeti.LinearCode.isGeneratorMatrix_def D G_D).mp hGD]
  rw [PaperLib.Submodule.isLCP_iff_sup_eq_top_of_finrank_add_eq hdim, hsup, Matrix.generatedBy_def,
    LinearMap.range_eq_top]
  exact Matrix.vecMul_surjective_iff_isUnit

/-- Two linear codes `C` and `D` of complementary dimensions `k` and `n - k` with generator
matrices `G_C` and `G_D` form a linear complementary pair if and only if their stacked generator
matrix `stackGenMatrix hk G_C G_D` has nonzero determinant. -/
theorem isLCP_iff_det_stackGenMatrix_ne_zero (hk : k ≤ n) {C D : LinearCode F (Fin n)}
    {G_C : Matrix (Fin k) (Fin n) F} {G_D : Matrix (Fin (n - k)) (Fin n) F}
    (hGC : C.IsGeneratorMatrix G_C) (hGD : D.IsGeneratorMatrix G_D)
    (hdimC : Module.finrank F C = k) (hdimD : Module.finrank F D = n - k) :
    PaperLib.Submodule.IsLCP C D ↔ (stackGenMatrix hk G_C G_D).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isLCP_iff_isUnit_stackGenMatrix hk hGC hGD hdimC hdimD

end LinearCode

/-! ### Twisted polynomials, TGRS and TRS evaluation codes, and generator matrices -/

section TwistedPolynomials

variable {F : Type*} [Field F]

/-- Linear map `F[X]_{< k} →ₗ[F] F[X]` sending a polynomial `p` of degree `< k` to its twisted
counterpart `p + ∑ j, η_j p_{h_j} X^{k - 1 + t_j}`. -/
def twistedPolyLinearMap (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    Polynomial.degreeLT F k →ₗ[F] F[X] where
  toFun p := p.val + ∑ j : Fin ℓ, Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j))
  map_add' p q := by
    simp only [Submodule.coe_add, Polynomial.coeff_add, mul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, Polynomial.smul_monomial]
    refine congrArg (c • p.val + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact congrArg (Polynomial.monomial _) (by ring)

/-- Explicit constructor equation for `twistedPolyLinearMap`. -/
theorem twistedPolyLinearMap_def (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    twistedPolyLinearMap k t h η =
      { toFun := fun p ↦
          p.val + ∑ j : Fin ℓ, Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j))
        map_add' := fun p q ↦ by
          simp only [Submodule.coe_add, Polynomial.coeff_add, mul_add, map_add,
            Finset.sum_add_distrib]
          abel
        map_smul' := fun c p ↦ by
          simp only [SetLike.val_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            RingHom.id_apply, smul_add, Finset.smul_sum, Polynomial.smul_monomial]
          refine congrArg (c • p.val + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          exact congrArg (Polynomial.monomial _) (by ring) } := (rfl)

/-- Pointwise formula for `twistedPolyLinearMap`. -/
@[simp, grind =]
theorem twistedPolyLinearMap_apply (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (p : Polynomial.degreeLT F k) :
    twistedPolyLinearMap k t h η p =
      p.val + ∑ j : Fin ℓ, Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j)) :=
          (rfl)

/-- With zero twists (`ℓ = 0`), `twistedPolyLinearMap` reduces to the underlying polynomial. -/
theorem twistedPolyLinearMap_zero (k : ℕ) (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ)
    (p : Polynomial.degreeLT F k) :
    twistedPolyLinearMap k t h η p = p.val := by
  simp [twistedPolyLinearMap_apply]

/-- The subspace of `(k, t, h, η)`-twisted polynomials in `F[X]`. -/
def twistedPolySubspace (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    Submodule F F[X] :=
  LinearMap.range (twistedPolyLinearMap k t h η)

/-- `twistedPolySubspace` is the range of `twistedPolyLinearMap`. -/
theorem twistedPolySubspace_def (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    twistedPolySubspace k t h η = LinearMap.range (twistedPolyLinearMap k t h η) := (rfl)

/-- Membership in `twistedPolySubspace` characterizes images under `twistedPolyLinearMap`. -/
@[grind =]
theorem mem_twistedPolySubspace_iff {k ℓ : ℕ} {t h : Fin ℓ → ℕ} {η : Fin ℓ → Fˣ} {f : F[X]} :
    f ∈ twistedPolySubspace k t h η ↔
      ∃ p : Polynomial.degreeLT F k, twistedPolyLinearMap k t h η p = f :=
  LinearMap.mem_range

/-- With zero twists (`ℓ = 0`), `twistedPolySubspace` equals `Polynomial.degreeLT F k`. -/
@[simp]
theorem twistedPolySubspace_zero (k : ℕ) (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) :
    twistedPolySubspace k t h η = Polynomial.degreeLT F k := by
  ext f
  simp only [mem_twistedPolySubspace_iff, twistedPolyLinearMap_zero]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.property, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- When `1 ≤ k` and every twist position satisfies `1 ≤ t j`, all coefficients of degree `< k`
of `twistedPolyLinearMap k t h η p` agree with those of `p`. -/
theorem coeff_twistedPolyLinearMap_of_lt {k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk : 1 ≤ k) (ht : ∀ j, 1 ≤ t j) (p : Polynomial.degreeLT F k) {i : ℕ} (hi : i < k) :
    (twistedPolyLinearMap k t h η p).coeff i = p.val.coeff i := by
  rw [twistedPolyLinearMap_apply, Polynomial.coeff_add]
  have hsum :
      (∑ j : Fin ℓ, Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j))).coeff i =
        0 := by
    change Polynomial.lcoeff F i
      (∑ j : Fin ℓ, Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j))) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    have htj := ht j
    exact ite_eq_right_iff.mpr fun h_eq ↦ absurd h_eq (by omega)
  rw [hsum, add_zero]

/-- When `1 ≤ k` and `∀ j, 1 ≤ t j`, `twistedPolyLinearMap k t h η` is injective. -/
theorem injective_twistedPolyLinearMap {k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk : 1 ≤ k) (ht : ∀ j, 1 ≤ t j) :
    Function.Injective (twistedPolyLinearMap k t h η) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext1
  ext i
  by_cases hi : i < k
  · simp [← coeff_twistedPolyLinearMap_of_lt t h η hk ht p hi, hp]
  · have hdeg : p.val.degree < k := Polynomial.mem_degreeLT.mp p.property
    simp [Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (Nat.cast_le.mpr (not_lt.mp hi)))]

/-- When `1 ≤ k` and `∀ j, 1 ≤ t j`, the twisted polynomial subspace has dimension `k`. -/
theorem finrank_twistedPolySubspace {k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk : 1 ≤ k) (ht : ∀ j, 1 ≤ t j) :
    Module.finrank F (twistedPolySubspace k t h η) = k := by
  rw [twistedPolySubspace_def,
    ← (LinearEquiv.ofInjective _ (injective_twistedPolyLinearMap t h η hk ht)).finrank_eq,
    (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

/-- When `1 ≤ k ≤ n` and `∀ j, t j ≤ n - k`, every twisted polynomial in
`twistedPolyLinearMap k t h η` has degree strictly less than `n`. -/
theorem twistedPolyLinearMap_mem_degreeLT {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ht : ∀ j, t j ≤ n - k) (p : Polynomial.degreeLT F k) :
    twistedPolyLinearMap k t h η p ∈ Polynomial.degreeLT F n := by
  rw [twistedPolyLinearMap_apply]
  refine Submodule.add_mem _ (Polynomial.degreeLT_mono hkn p.property)
      (Submodule.sum_mem _ fun j _ ↦ ?_)
  rw [Polynomial.mem_degreeLT]
  have htj := ht j
  exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))

end TwistedPolynomials

section TwistedCodes

variable {F ι : Type*} [Field F]

/-- Weighted twisted-polynomial evaluation map `F[X]_{< k} →ₗ[F] (ι → F)` sending `p` to
`fun i ↦ (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i)`. -/
def tgrsEvalLinearMap (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) : Polynomial.degreeLT F k →ₗ[F] (ι → F) where
  toFun p i := (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i)
  map_add' p q := by
    ext i
    simp [map_add, mul_add]
  map_smul' c p := by
    ext i
    simp only [map_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

/-- Explicit constructor equation for `tgrsEvalLinearMap`. -/
theorem tgrsEvalLinearMap_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) :
    tgrsEvalLinearMap α v k t h η =
      { toFun := fun p i ↦ (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i)
        map_add' := fun p q ↦ by ext i; simp [map_add, mul_add]
        map_smul' := fun c p ↦ by
          ext i
          simp only [map_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
          ring } := (rfl)

/-- Pointwise evaluation formula for `tgrsEvalLinearMap`. -/
@[simp, grind =]
theorem tgrsEvalLinearMap_apply (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (p : Polynomial.degreeLT F k) (i : ι) :
    tgrsEvalLinearMap α v k t h η p i =
      (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i) := (rfl)

/-- The **Twisted Generalized Reed–Solomon (TGRS) code** `tgrsCode α v k t h η ≤ ι → F`. -/
def tgrsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    LinearCode F ι :=
  LinearMap.range (tgrsEvalLinearMap α v k t h η)

/-- The **Twisted Reed–Solomon (TRS) code** `trsCode α k t h η ≤ ι → F`, defined as `tgrsCode`
with unit column multipliers `1`. -/
def trsCode (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    LinearCode F ι :=
  tgrsCode α 1 k t h η

/-- `tgrsCode` is the range of `tgrsEvalLinearMap`. -/
theorem tgrsCode_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    tgrsCode α v k t h η = LinearMap.range (tgrsEvalLinearMap α v k t h η) := (rfl)

/-- `trsCode` is `tgrsCode` with unit multipliers `1`. -/
theorem trsCode_def (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    trsCode α k t h η = tgrsCode α 1 k t h η := (rfl)

/-- Membership characterization for `tgrsCode`. -/
@[simp, grind =]
theorem mem_tgrsCode {α : ι → F} {v : ι → Fˣ} {k ℓ : ℕ} {t h : Fin ℓ → ℕ} {η : Fin ℓ → Fˣ}
    {x : ι → F} :
    x ∈ tgrsCode α v k t h η ↔
      ∃ p : Polynomial.degreeLT F k,
        ∀ i, (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i) = x i := by
  rw [tgrsCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ ↦ rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, funext hp⟩

/-- Membership characterization for `trsCode`. -/
@[simp, grind =]
theorem mem_trsCode {α : ι → F} {k ℓ : ℕ} {t h : Fin ℓ → ℕ} {η : Fin ℓ → Fˣ} {x : ι → F} :
    x ∈ trsCode α k t h η ↔
      ∃ p : Polynomial.degreeLT F k,
        ∀ i, (twistedPolyLinearMap k t h η p).eval (α i) = x i := by
  simp [trsCode_def]

/-- With zero twists (`ℓ = 0`), `tgrsCode` reduces to `grsCode`. -/
@[simp]
theorem tgrsCode_zero (α : ι → F) (v : ι → Fˣ) (k : ℕ) (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) :
    tgrsCode α v k t h η = grsCode α v k := by
  ext x
  rw [mem_tgrsCode, mem_grsCode]
  simp only [twistedPolyLinearMap_zero]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.val, p.property, hp⟩, fun ⟨f, hf, hfx⟩ ↦ ⟨⟨f, hf⟩, hfx⟩⟩

/-- With zero twists (`ℓ = 0`), `trsCode` reduces to `reedSolomonCode`. -/
@[simp]
theorem trsCode_zero (α : ι → F) (k : ℕ) (t h : Fin 0 → ℕ) (η : Fin 0 → Fˣ) :
    trsCode α k t h η = reedSolomonCode α k := by
  rw [trsCode_def, tgrsCode_zero, reedSolomonCode_def]

/-- `tgrsCode α v k t h η` is the image of `trsCode α k t h η` under the coordinatewise rescaling
monomial equivalence `monomialEquiv v (Equiv.refl ι)`. -/
theorem tgrsCode_eq_map_trsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) :
    tgrsCode α v k t h η =
      (trsCode α k t h η).map (monomialEquiv v (Equiv.refl ι)).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_trsCode, mem_tgrsCode]
  refine exists_congr fun p ↦ forall_congr' fun i ↦ ?_
  rw [monomialEquiv_symm_apply, Equiv.refl_apply]
  exact ⟨fun hx ↦ by rw [← hx, ← mul_assoc, Units.inv_mul, one_mul],
    fun hx ↦ by rw [hx, ← mul_assoc, Units.mul_inv, one_mul]⟩

/-- Every Twisted Generalized Reed–Solomon code `tgrsCode α v k t h η` is monomially equivalent to
the unweighted Twisted Reed–Solomon code `trsCode α k t h η` on the same evaluation locus. -/
theorem isMonomialEquivalent_tgrsCode_trsCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    IsMonomialEquivalent (tgrsCode α v k t h η) (trsCode α k t h η) :=
  (isMonomialEquivalent_iff.mpr
    ⟨v, Equiv.refl ι, (tgrsCode_eq_map_trsCode α v k t h η).symm⟩).symm

/-- `tgrsCode α v k t h η` and `trsCode α k t h η` have the same minimum Hamming distance. -/
theorem hammingMinDist_tgrsCode_eq_trsCode [Fintype ι] [DecidableEq F]
    (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    (tgrsCode α v k t h η : Set (ι → F)).hammingMinDist =
      (trsCode α k t h η : Set (ι → F)).hammingMinDist :=
  (isMonomialEquivalent_tgrsCode_trsCode α v k t h η).hammingMinDist_eq

/-- `tgrsCode α v k t h η` is Maximum Distance Separable if and only if `trsCode α k t h η` is. -/
theorem isMDS_tgrsCode_iff_trsCode [Fintype ι] [DecidableEq F]
    (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    IsMDS (tgrsCode α v k t h η) ↔ IsMDS (trsCode α k t h η) :=
  (isMonomialEquivalent_tgrsCode_trsCode α v k t h η).isMDS_iff

/-- `tgrsCode α v k t h η` is contained in `grsCode α v (k + d)` whenever `1 ≤ k` and every
twist satisfies `t j ≤ d`. -/
theorem tgrsCode_le_grsCode (α : ι → F) (v : ι → Fˣ) {k d ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (hk : 1 ≤ k) (htd : ∀ j, t j ≤ d) :
    tgrsCode α v k t h η ≤ grsCode α v (k + d) := by
  rintro x hx
  obtain ⟨p, hp⟩ := mem_tgrsCode.mp hx
  refine mem_grsCode.mpr ⟨twistedPolyLinearMap k t h η p,
    twistedPolyLinearMap_mem_degreeLT t h η hk (Nat.le_add_right k d)
      (fun j ↦ by simpa [Nat.add_sub_cancel_left] using htd j) p, hp⟩

/-- `trsCode α k t h η` is contained in `reedSolomonCode α (k + d)` whenever `1 ≤ k` and every
twist satisfies `t j ≤ d`. -/
theorem trsCode_le_reedSolomonCode (α : ι → F) {k d ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk : 1 ≤ k) (htd : ∀ j, t j ≤ d) :
    trsCode α k t h η ≤ reedSolomonCode α (k + d) := by
  rw [trsCode_def, reedSolomonCode_def]
  exact tgrsCode_le_grsCode α 1 t h η hk htd

/-- Coordinate `reindex` transports `tgrsCode α v k t h η` to `α ∘ e` and `v ∘ e`. -/
theorem tgrsCode_reindex {κ : Type*} (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (e : κ ≃ ι) :
    reindex (tgrsCode α v k t h η) e = tgrsCode (α ∘ e) (v ∘ e) k t h η := by
  ext y
  simp only [mem_reindex, mem_tgrsCode, Function.comp_apply]
  exact ⟨fun ⟨x, ⟨p, hpx⟩, hyx⟩ ↦ ⟨p, fun j ↦ by rw [← hyx j, hpx (e j)]⟩,
    fun ⟨p, hpy⟩ ↦
      ⟨fun i ↦ (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i), ⟨p, fun _ ↦ rfl⟩, hpy⟩⟩

/-- Coordinate `reindex` transports `trsCode α k t h η` to `α ∘ e`. -/
theorem trsCode_reindex {κ : Type*} (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (e : κ ≃ ι) :
    reindex (trsCode α k t h η) e = trsCode (α ∘ e) k t h η :=
  tgrsCode_reindex α 1 k t h η e

/-- Permuting the evaluation locus and multipliers by `e : κ ≃ ι` yields a permutation-equivalent
TGRS code. -/
theorem isPermutationEquivalent_tgrsCode_comp {κ : Type*} (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (e : κ ≃ ι) :
    IsPermutationEquivalent (tgrsCode (α ∘ e) (v ∘ e) k t h η) (tgrsCode α v k t h η) := by
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  ext x
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Equiv.symm_symm, mem_tgrsCode, Function.comp_apply]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, fun i ↦ by simpa using hp (e.symm i)⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, fun j ↦ hp (e j)⟩⟩

/-- Permuting the evaluation locus by `e : κ ≃ ι` yields a permutation-equivalent TRS code. -/
theorem isPermutationEquivalent_trsCode_comp {κ : Type*} (α : ι → F) (k : ℕ) {ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (e : κ ≃ ι) :
    IsPermutationEquivalent (trsCode (α ∘ e) k t h η) (trsCode α k t h η) :=
  isPermutationEquivalent_tgrsCode_comp α 1 k t h η e

section Dimension

variable [Fintype ι]

/-- When `α` is injective, `1 ≤ k ≤ n ≤ Fintype.card ι`, and `1 ≤ t j ≤ n - k` for all `j`,
the TGRS evaluation map `tgrsEvalLinearMap α v k t h η` is injective. -/
theorem injective_tgrsEvalLinearMap {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    Function.Injective (tgrsEvalLinearMap α v k t h η) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let q : Polynomial.degreeLT F n :=
    ⟨twistedPolyLinearMap k t h η p,
      twistedPolyLinearMap_mem_degreeLT t h η hk1 hkn (fun j ↦ (ht j).2) p⟩
  have hgrs : grsEvalLinearMap α v n q = 0 := by
    ext i
    rw [grsEvalLinearMap_apply]
    exact congrFun hp i
  have hq0 : q = 0 := (injective_iff_map_eq_zero _).mp (injective_grsEvalLinearMap hα v hn) q hgrs
  have htw0 : twistedPolyLinearMap k t h η p = 0 := congrArg Subtype.val hq0
  exact (injective_iff_map_eq_zero _).mp
    (injective_twistedPolyLinearMap t h η hk1 (fun j ↦ (ht j).1)) p htw0

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] tgrsCode α v k t h η`
in the degree-bound regime. -/
def tgrsEncodingEquiv {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {n k ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    Polynomial.degreeLT F k ≃ₗ[F] tgrsCode α v k t h η :=
  LinearEquiv.ofInjective (tgrsEvalLinearMap α v k t h η)
    (injective_tgrsEvalLinearMap hα v t h η hk1 hkn hn ht)

/-- Coercing `tgrsEncodingEquiv` to a codeword agrees with `tgrsEvalLinearMap`. -/
@[simp]
theorem coe_tgrsEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (p : Polynomial.degreeLT F k) :
    (tgrsEncodingEquiv hα v t h η hk1 hkn hn ht p : ι → F) =
      tgrsEvalLinearMap α v k t h η p := by
  rfl

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] trsCode α k t h η`
in the degree-bound regime. -/
def trsEncodingEquiv {α : ι → F} (hα : Function.Injective α) {n k ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι)
    (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    Polynomial.degreeLT F k ≃ₗ[F] trsCode α k t h η :=
  tgrsEncodingEquiv hα 1 t h η hk1 hkn hn ht

/-- Coercing `trsEncodingEquiv` to a codeword agrees with `tgrsEvalLinearMap α 1`. -/
@[simp]
theorem coe_trsEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α) {n k ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (p : Polynomial.degreeLT F k) :
    (trsEncodingEquiv hα t h η hk1 hkn hn ht p : ι → F) =
      tgrsEvalLinearMap α 1 k t h η p := by
  rfl

/-- Under standard parameter bounds (`1 ≤ k ≤ n ≤ Fintype.card ι` and `1 ≤ t j ≤ n - k`), a TGRS
code has exact dimension `k`. -/
theorem finrank_tgrsCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    Module.finrank F (tgrsCode α v k t h η) = k := by
  rw [tgrsCode_def,
    ← (LinearEquiv.ofInjective _ (injective_tgrsEvalLinearMap hα v t h η hk1 hkn hn ht)).finrank_eq,
    (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

/-- Under standard parameter bounds (`1 ≤ k ≤ n ≤ Fintype.card ι` and `1 ≤ t j ≤ n - k`), a TRS
code has exact dimension `k`. -/
theorem finrank_trsCode {α : ι → F} (hα : Function.Injective α)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    Module.finrank F (trsCode α k t h η) = k := by
  rw [trsCode_def]
  exact finrank_tgrsCode hα 1 t h η hk1 hkn hn ht

/-- Under standard parameter bounds, `tgrsCode α v k t h η` is nonzero. -/
theorem tgrsCode_ne_bot {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    tgrsCode α v k t h η ≠ ⊥ := by
  intro hbot
  have hdim := finrank_tgrsCode hα v t h η hk1 hkn hn ht
  rw [hbot, finrank_bot] at hdim
  omega

/-- Under standard parameter bounds, `trsCode α k t h η` is nonzero. -/
theorem trsCode_ne_bot {α : ι → F} (hα : Function.Injective α)
    {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    trsCode α k t h η ≠ ⊥ := by
  rw [trsCode_def]
  exact tgrsCode_ne_bot hα 1 t h η hk1 hkn hn ht

/-- **Degree-bound minimum-distance lower bound for TGRS codes**: for injective `α : ι → F`,
`1 ≤ k`, `k + d ≤ Fintype.card ι`, and `1 ≤ t j ≤ d` for all `j`, the minimum Hamming distance of
`tgrsCode α v k t h η` is at least `Fintype.card ι - (k + d) + 1`. -/
theorem le_hammingMinDist_tgrsCode [DecidableEq F] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k d ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk : 1 ≤ k)
    (hcard : k + d ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ d) :
    Fintype.card ι - (k + d) + 1 ≤ (tgrsCode α v k t h η : Set (ι → F)).hammingMinDist := by
  have ht' : ∀ j, 1 ≤ t j ∧ t j ≤ (k + d) - k := fun j ↦ by
    simpa [Nat.add_sub_cancel_left] using ht j
  have hbot := tgrsCode_ne_bot hα v t h η hk (Nat.le_add_right k d) hcard ht'
  have hC' : (tgrsCode α v k t h η).toAddSubgroup ≠ ⊥ :=
    fun h0 ↦ hbot (Submodule.toAddSubgroup_injective h0)
  rw [show (tgrsCode α v k t h η : Set (ι → F)) =
      ((tgrsCode α v k t h η).toAddSubgroup : Set (ι → F)) from rfl,
    Set.le_hammingMinDist_iff_hammingNorm hC']
  intro x hx hx0
  obtain ⟨p, hpx⟩ := mem_tgrsCode.mp hx
  let q := twistedPolyLinearMap k t h η p
  have hq0 : q ≠ 0 := by
    intro hq
    apply hx0
    ext i
    simpa [q, hq] using (hpx i).symm
  have hqdeg : q ∈ Polynomial.degreeLT F (k + d) :=
    twistedPolyLinearMap_mem_degreeLT t h η hk (Nat.le_add_right k d) (fun j ↦ (ht' j).2) p
  have hqnat : q.natDegree ≤ k + d - 1 := by
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp hqdeg)
    omega
  classical
  let Z : Finset ι := Finset.univ.filter fun i ↦ x i = 0
  have hZ_roots : Finset.image α Z ⊆ q.roots.toFinset := by
    intro a ha
    obtain ⟨i, hiZ, rfl⟩ := Finset.mem_image.mp ha
    have hxi : x i = 0 := (Finset.mem_filter.mp hiZ).2
    have hev : q.eval (α i) = 0 := by
      have hmul : (v i : F) * q.eval (α i) = 0 := (hpx i).trans hxi
      exact (mul_eq_zero.mp hmul).resolve_left (v i).ne_zero
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
  have hZ_card : Z.card ≤ k + d - 1 := by
    calc Z.card
        = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hZ_roots
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ k + d - 1 := hqnat
  have hpart : hammingNorm x + Z.card = Fintype.card ι := by
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ x i ≠ 0)
    simpa [Z, hammingNorm] using hcompl
  omega

/-- **Degree-bound minimum-distance lower bound for TRS codes**: for injective `α : ι → F`,
`1 ≤ k`, `k + d ≤ Fintype.card ι`, and `1 ≤ t j ≤ d` for all `j`, the minimum Hamming distance of
`trsCode α k t h η` is at least `Fintype.card ι - (k + d) + 1`. -/
theorem le_hammingMinDist_trsCode [DecidableEq F] {α : ι → F} (hα : Function.Injective α)
    {k d ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (hk : 1 ≤ k)
    (hcard : k + d ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ d) :
    Fintype.card ι - (k + d) + 1 ≤ (trsCode α k t h η : Set (ι → F)).hammingMinDist := by
  rw [trsCode_def]
  exact le_hammingMinDist_tgrsCode hα 1 t h η hk hcard ht

end Dimension

section GeneratorMatrix

/-- Explicit `k × ι` generator matrix for `tgrsCode α v k t h η`. -/
def tgrsGeneratorMatrix (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) : Matrix (Fin k) ι F :=
  Matrix.of fun r : Fin k ↦ fun i : ι ↦
    (v i : F) * (α i ^ (r : ℕ) +
      ∑ j : Fin ℓ, if h j = (r : ℕ) then (η j : F) * α i ^ (k - 1 + t j) else 0)

/-- Explicit `k × ι` generator matrix for `trsCode α k t h η`. -/
def trsGeneratorMatrix (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    Matrix (Fin k) ι F :=
  tgrsGeneratorMatrix α 1 k t h η

/-- Constructor equation for `tgrsGeneratorMatrix`. -/
theorem tgrsGeneratorMatrix_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) :
    tgrsGeneratorMatrix α v k t h η =
      Matrix.of fun r : Fin k ↦ fun i : ι ↦
        (v i : F) * (α i ^ (r : ℕ) +
          ∑ j : Fin ℓ, if h j = (r : ℕ) then (η j : F) * α i ^ (k - 1 + t j) else 0) := (rfl)

/-- Constructor equation for `trsGeneratorMatrix`. -/
theorem trsGeneratorMatrix_def (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    trsGeneratorMatrix α k t h η = tgrsGeneratorMatrix α 1 k t h η := (rfl)

/-- Entry formula for `tgrsGeneratorMatrix`. -/
@[simp, grind =]
theorem tgrsGeneratorMatrix_apply (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) (r : Fin k) (i : ι) :
    tgrsGeneratorMatrix α v k t h η r i =
      (v i : F) * (α i ^ (r : ℕ) +
        ∑ j : Fin ℓ, if h j = (r : ℕ) then (η j : F) * α i ^ (k - 1 + t j) else 0) := (rfl)

/-- Entry formula for `trsGeneratorMatrix`. -/
@[simp, grind =]
theorem trsGeneratorMatrix_apply (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (r : Fin k) (i : ι) :
    trsGeneratorMatrix α k t h η r i =
      α i ^ (r : ℕ) +
        ∑ j : Fin ℓ, if h j = (r : ℕ) then (η j : F) * α i ^ (k - 1 + t j) else 0 := by
  simp [trsGeneratorMatrix_def, tgrsGeneratorMatrix_apply]

/-- When `h` is injective, each entry of `tgrsGeneratorMatrix` simplifies according to whether
`(r : ℕ)` lies in the range of `h`. -/
theorem tgrsGeneratorMatrix_apply_of_injective (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ}
    (t : Fin ℓ → ℕ) {h : Fin ℓ → ℕ} (hh : Function.Injective h) (η : Fin ℓ → Fˣ)
    (r : Fin k) (i : ι) :
    tgrsGeneratorMatrix α v k t h η r i =
      if hj : ∃ j : Fin ℓ, h j = (r : ℕ) then
        (v i : F) *
          (α i ^ (r : ℕ) + (η (Classical.choose hj) : F) * α i ^ (k - 1 + t (Classical.choose hj)))
      else
        (v i : F) * α i ^ (r : ℕ) := by
  rw [tgrsGeneratorMatrix_apply]
  by_cases hj : ∃ j : Fin ℓ, h j = (r : ℕ)
  · simp only [hj, ↓reduceDIte]
    have ⟨j₀, hj₀⟩ := hj
    have hch : Classical.choose hj = j₀ := hh ((Classical.choose_spec hj).trans hj₀.symm)
    rw [hch]
    congr 2
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hne
      exact ite_eq_right_iff.mpr fun hjeq ↦ absurd (hh (hjeq.trans hj₀.symm)) hne
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · simp only [hj, ↓reduceDIte]
    push Not at hj
    have hsum :
        (∑ j : Fin ℓ, if h j = (r : ℕ) then (η j : F) * α i ^ (k - 1 + t j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hjeq ↦ absurd hjeq (hj j)
    rw [hsum, add_zero]

/-- When `h` is injective, each entry of `trsGeneratorMatrix` simplifies according to whether
`(r : ℕ)` lies in the range of `h`. -/
theorem trsGeneratorMatrix_apply_of_injective (α : ι → F) (k : ℕ) {ℓ : ℕ} (t : Fin ℓ → ℕ)
    {h : Fin ℓ → ℕ} (hh : Function.Injective h) (η : Fin ℓ → Fˣ) (r : Fin k) (i : ι) :
    trsGeneratorMatrix α k t h η r i =
      if hj : ∃ j : Fin ℓ, h j = (r : ℕ) then
        α i ^ (r : ℕ) + (η (Classical.choose hj) : F) * α i ^ (k - 1 + t (Classical.choose hj))
      else
        α i ^ (r : ℕ) := by
  rw [trsGeneratorMatrix_def, tgrsGeneratorMatrix_apply_of_injective α 1 k t hh η r i]
  split_ifs <;> simp

private theorem sum_ite_eq_coeff {k : ℕ} (p : Polynomial.degreeLT F k) (m : ℕ) :
    (∑ r : Fin k, if m = (r : ℕ) then Polynomial.degreeLTEquiv F k p r else 0) =
      p.val.coeff m := by
  by_cases hm : m < k
  · let r₀ : Fin k := ⟨m, hm⟩
    rw [Finset.sum_eq_single r₀]
    · simp only [r₀, ↓reduceIte]
      rfl
    · intro r _ hne
      exact ite_eq_right_iff.mpr fun hmr ↦ absurd (Fin.ext hmr.symm) hne
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem
  · have hsum :
        (∑ r : Fin k, if m = (r : ℕ) then Polynomial.degreeLTEquiv F k p r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hmr ↦ absurd hmr (by omega)
    rw [hsum]
    have hdeg : p.val.degree < m :=
      (Polynomial.mem_degreeLT.mp p.property).trans_le (Nat.cast_le.mpr (not_lt.mp hm))
    exact (Polynomial.coeff_eq_zero_of_degree_lt hdeg).symm

/-- The row space of `tgrsGeneratorMatrix α v k t h η` equals `tgrsCode α v k t h η`. -/
@[simp]
theorem generatedBy_tgrsGeneratorMatrix (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    (tgrsGeneratorMatrix α v k t h η).generatedBy = tgrsCode α v k t h η := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_tgrsCode]
  have hid (p : Polynomial.degreeLT F k) (i : ι) :
      (Polynomial.degreeLTEquiv F k p ᵥ* tgrsGeneratorMatrix α v k t h η) i =
        (v i : F) * (twistedPolyLinearMap k t h η p).eval (α i) := by
    have heval_sum :
        (∑ j : Fin ℓ, Polynomial.monomial (k - 1 +
            t j) ((η j : F) * p.val.coeff (h j))).eval (α i) =
          ∑ j : Fin ℓ,
            (Polynomial.monomial (k - 1 + t j) ((η j : F) * p.val.coeff (h j))).eval (α i) :=
      map_sum (Polynomial.evalRingHom (α i)) _ _
    have hpeval : p.val.eval (α i) =
        ∑ r : Fin k, Polynomial.degreeLTEquiv F k p r * α i ^ (r : ℕ) :=
      Polynomial.eval_eq_sum_degreeLTEquiv p.property (α i)
    rw [Matrix.vecMul_apply, dotProduct, twistedPolyLinearMap_apply, Polynomial.eval_add,
      heval_sum, hpeval, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Matrix.col_apply, tgrsGeneratorMatrix_apply, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ ((· + ·) : F → F → F) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
    · ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_monomial, ← sum_ite_eq_coeff p (h j)]
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> ring
  constructor
  · rintro ⟨a, rfl⟩
    let p : Polynomial.degreeLT F k := (Polynomial.degreeLTEquiv F k).symm a
    refine ⟨p, fun i ↦ ?_⟩
    rw [← hid p i]
    simp [p]
  · rintro ⟨p, hp⟩
    exact ⟨Polynomial.degreeLTEquiv F k p, funext fun i ↦ (hid p i).trans (hp i)⟩

/-- The row space of `trsGeneratorMatrix α k t h η` equals `trsCode α k t h η`. -/
@[simp]
theorem generatedBy_trsGeneratorMatrix (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) :
    (trsGeneratorMatrix α k t h η).generatedBy = trsCode α k t h η := by
  rw [trsGeneratorMatrix_def, trsCode_def, generatedBy_tgrsGeneratorMatrix]

/-- `tgrsGeneratorMatrix α v k t h η` is a generator matrix for `tgrsCode α v k t h η`. -/
theorem isGeneratorMatrix_tgrsGeneratorMatrix (α : ι → F) (v : ι → Fˣ) (k : ℕ) {ℓ : ℕ}
    (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    (tgrsCode α v k t h η).IsGeneratorMatrix (tgrsGeneratorMatrix α v k t h η) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_tgrsGeneratorMatrix]

/-- `trsGeneratorMatrix α k t h η` is a generator matrix for `trsCode α k t h η`. -/
theorem isGeneratorMatrix_trsGeneratorMatrix (α : ι → F) (k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ)
    (η : Fin ℓ → Fˣ) :
    (trsCode α k t h η).IsGeneratorMatrix (trsGeneratorMatrix α k t h η) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_trsGeneratorMatrix]

/-- Under standard parameter bounds, the rows of `tgrsGeneratorMatrix α v k t h η` are linearly
independent over `F`. -/
theorem linearIndependent_row_tgrsGeneratorMatrix [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    LinearIndependent F (tgrsGeneratorMatrix α v k t h η).row := by
  have hrk : (tgrsGeneratorMatrix α v k t h η).rank = k := by
    rw [← Matrix.finrank_generatedBy, generatedBy_tgrsGeneratorMatrix,
      finrank_tgrsCode hα v t h η hk1 hkn hn ht]
  rw [← Matrix.finrank_span_range_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- Under standard parameter bounds, the rows of `trsGeneratorMatrix α k t h η` are linearly
independent over `F`. -/
theorem linearIndependent_row_trsGeneratorMatrix [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) {n k ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k) :
    LinearIndependent F (trsGeneratorMatrix α k t h η).row := by
  rw [trsGeneratorMatrix_def]
  exact linearIndependent_row_tgrsGeneratorMatrix hα 1 t h η hk1 hkn hn ht

end GeneratorMatrix

end TwistedCodes

/-! ### Vandermonde basis and coefficient-matrix LCP characterization for TRS codes -/

section VandermondeBridge

variable {F : Type*} [Field F]

/-- The `m`-th Vandermonde evaluation vector `i ↦ α i ^ m` on `ι`. -/
def vandermondeRow {ι : Type*} (α : ι → F) (m : ℕ) : ι → F :=
  fun i ↦ α i ^ m

/-- Definitional expansion of `vandermondeRow`. -/
theorem vandermondeRow_def {ι : Type*} (α : ι → F) (m : ℕ) :
    vandermondeRow α m = fun i ↦ α i ^ m := (rfl)

/-- Coordinate evaluation of `vandermondeRow`. -/
@[simp]
theorem vandermondeRow_apply {ι : Type*} (α : ι → F) (m : ℕ) (i : ι) :
    vandermondeRow α m i = α i ^ m := (rfl)

/-- Row `r` of the unweighted `n`-row Vandermonde matrix `grsVandermonde α 1 n` is
`vandermondeRow α r.1`. -/
theorem grsVandermonde_one_row {ι : Type*} (α : ι → F) (n : ℕ) (r : Fin n) :
    (grsVandermonde α 1 n).row r = vandermondeRow α r.val := by
  ext i
  simp [grsVandermonde_apply, vandermondeRow_apply]

/-- When `α : Fin n → F` is injective, the square Vandermonde matrix `grsVandermonde α 1 n` is a
unit in `Matrix (Fin n) (Fin n) F`. -/
theorem isUnit_grsVandermonde_one {n : ℕ} {α : Fin n → F} (hα : Function.Injective α) :
    IsUnit (grsVandermonde α 1 n) := by
  rw [Matrix.isUnit_iff_isUnit_det, grsVandermonde_one_eq_transpose_vandermonde,
    Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact hα

/-- Basis of `Fin n → F` formed by the Vandermonde evaluation vectors `vandermondeRow α m.1`
for an injective locus `α : Fin n → F`. -/
def vandermondeBasis {n : ℕ} {α : Fin n → F} (hα : Function.Injective α) :
    Module.Basis (Fin n) F (Fin n → F) :=
  Module.Basis.mk
    (v := fun m : Fin n ↦ vandermondeRow α m.val)
    (by
      have hli := linearIndependent_row_grsVandermonde hα 1 (by simp : n ≤ Fintype.card (Fin n))
      convert hli using 1
      ext m i
      exact (grsVandermonde_one_row α n m).symm ▸ rfl)
    (by
      have htop : Submodule.span F (Set.range (grsVandermonde α 1 n).row) = ⊤ := by
        rw [← Matrix.generatedBy_eq_span_rows, generatedBy_grsVandermonde, ← reedSolomonCode_def]
        exact reedSolomonCode_eq_top_of_card_le hα (by simp : Fintype.card (Fin n) ≤ n)
      have hr : Set.range (fun m : Fin n ↦ vandermondeRow α m.val) =
          Set.range (grsVandermonde α 1 n).row := by
        ext x
        simp [grsVandermonde_one_row]
      rw [hr, htop])

/-- The `m`-th vector of `vandermondeBasis hα` is `vandermondeRow α m.1`. -/
@[simp]
theorem vandermondeBasis_apply {n : ℕ} {α : Fin n → F} (hα : Function.Injective α) (m : Fin n) :
    vandermondeBasis hα m = vandermondeRow α m.val :=
  Module.Basis.mk_apply _ _ m

/-- The `k × n` coefficient matrix expressing the rows of `trsGeneratorMatrix α k t h η` in the
Vandermonde basis `1, α, …, α^{n - 1}`. -/
def trsCoeffMatrix (n k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun r : Fin k ↦ fun m : Fin n ↦
    (if (r : ℕ) = (m : ℕ) then (1 : F) else 0) +
      ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ k - 1 + t j = (m : ℕ) then (η j : F) else 0

/-- Constructor equation for `trsCoeffMatrix`. -/
theorem trsCoeffMatrix_def (n k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) :
    trsCoeffMatrix n k t h η =
      Matrix.of fun r : Fin k ↦ fun m : Fin n ↦
        (if (r : ℕ) = (m : ℕ) then (1 : F) else 0) +
          ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ k - 1 + t j = (m : ℕ) then (η j : F) else 0 := (rfl)

/-- Entry formula for `trsCoeffMatrix`. -/
@[simp, grind =]
theorem trsCoeffMatrix_apply (n k : ℕ) {ℓ : ℕ} (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ)
    (r : Fin k) (m : Fin n) :
    trsCoeffMatrix n k t h η r m =
      (if (r : ℕ) = (m : ℕ) then (1 : F) else 0) +
        ∑ j : Fin ℓ, if h j = (r : ℕ) ∧ k - 1 + t j = (m : ℕ) then (η j : F) else 0 := (rfl)

/-- For an untwisted row `(r : ℕ) ∉ Set.range h`, row `r` of `trsCoeffMatrix` is the standard
basis vector `Pi.single (Fin.castLE hk r) 1`. -/
theorem trsCoeffMatrix_row_eq_single {n k ℓ : ℕ} (hk : k ≤ n) (t : Fin ℓ → ℕ) {h : Fin ℓ → ℕ}
    (η : Fin ℓ → Fˣ) {r : Fin k} (hr : (r : ℕ) ∉ Set.range h) :
    (trsCoeffMatrix n k t h η).row r = Pi.single (Fin.castLE hk r) 1 := by
  ext m
  simp only [Matrix.row_apply, trsCoeffMatrix_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castLE]
  have hsum :
      (∑ j : Fin ℓ, if h j = (r : ℕ) ∧ k - 1 + t j = (m : ℕ) then (η j : F) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hconj ↦ absurd ⟨j, hconj.1⟩ hr
  rw [hsum, add_zero]
  by_cases hrm : (r : ℕ) = (m : ℕ)
  · simp [hrm]
  · have hmr : (m : ℕ) ≠ (r : ℕ) := Ne.symm hrm
    simp [hrm, hmr]

/-- When `h` is injective and `h j = (r : ℕ)`, row `r` of `trsCoeffMatrix` is the two-sparse
vector `Pi.single (Fin.castLE hk r) 1 + (η j : F) • Pi.single ⟨k - 1 + t j, _⟩ 1`. -/
theorem trsCoeffMatrix_row_eq_single_add {n k ℓ : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {t h : Fin ℓ → ℕ} (hh : Function.Injective h) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (η : Fin ℓ → Fˣ) {r : Fin k} {j : Fin ℓ} (hj : h j = (r : ℕ)) :
    (trsCoeffMatrix n k t h η).row r =
      Pi.single (Fin.castLE hk r) 1 +
        (η j : F) • Pi.single ⟨k - 1 + t j, by have := (ht j).2; omega⟩ 1 := by
  ext m
  simp only [Matrix.row_apply, trsCoeffMatrix_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, Fin.ext_iff, Fin.val_castLE]
  rw [Finset.sum_eq_single j]
  · simp only [hj, true_and]
    split_ifs <;> simp <;> tauto
  · intro j' _ hne
    exact ite_eq_right_iff.mpr fun hconj ↦ absurd (hh (hconj.1.trans hj.symm)) hne
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- Factorization of `trsGeneratorMatrix α k t h η` through the square Vandermonde matrix
`grsVandermonde α 1 n` via `trsCoeffMatrix n k t h η`. -/
theorem trsGeneratorMatrix_eq_trsCoeffMatrix_mul_vandermonde {n k ℓ : ℕ} (α : Fin n → F)
    (hk : k ≤ n) (t h : Fin ℓ → ℕ) (η : Fin ℓ → Fˣ) (ht : ∀ j, t j ≤ n - k) :
    trsGeneratorMatrix α k t h η = trsCoeffMatrix n k t h η * grsVandermonde α 1 n := by
  ext r i
  rw [trsGeneratorMatrix_apply, Matrix.mul_apply]
  have hk1 : 1 ≤ k := by have := r.isLt; omega
  simp only [trsCoeffMatrix_apply, grsVandermonde_apply, Pi.one_apply, Units.val_one, one_mul,
    add_mul, Finset.sum_add_distrib]
  refine congrArg₂ ((· + ·) : F → F → F) ?_ ?_
  · rw [Finset.sum_eq_single (Fin.castLE hk r)]
    · simp
    · intro m _ hne
      have hrm : (r : ℕ) ≠ (m : ℕ) := fun hrm ↦ hne (Fin.ext hrm.symm)
      simp [hrm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htj := ht j
    let mj : Fin n := ⟨k - 1 + t j, by omega⟩
    rw [Finset.sum_eq_single mj]
    · by_cases hhr : h j = (r : ℕ) <;> simp [mj, hhr]
    · intro m _ hne
      have htm : ¬ (h j = (r : ℕ) ∧ k - 1 + t j = (m : ℕ)) :=
        fun hconj ↦ hne (Fin.ext hconj.2.symm)
      simp [htm]
    · intro hmem
      exact absurd (Finset.mem_univ mj) hmem

/-- **Stacked coefficient-matrix criterion for LCP Twisted Reed–Solomon codes**: for an injective
evaluation locus `α : Fin n → F` and complementary dimensions `k` and `n - k` (`1 ≤ k`,
`1 ≤ n - k`), two TRS codes form a linear complementary pair if and only if the stacked
coefficient matrix `stackGenMatrix hk (trsCoeffMatrix n k t h η) (trsCoeffMatrix n (n - k) γ b δ)`
is a unit. -/
theorem isLCP_trsCode_iff_isUnit_stack_trsCoeffMatrix {n k ℓ₁ ℓ₂ : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) (hnk1 : 1 ≤ n - k)
    (t h : Fin ℓ₁ → ℕ) (η : Fin ℓ₁ → Fˣ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (γ b : Fin ℓ₂ → ℕ) (δ : Fin ℓ₂ → Fˣ) (hγ : ∀ j, 1 ≤ γ j ∧ γ j ≤ k) :
    PaperLib.Submodule.IsLCP (trsCode α k t h η) (trsCode α (n - k) γ b δ) ↔
      IsUnit (stackGenMatrix hk (trsCoeffMatrix n k t h η) (trsCoeffMatrix n (n - k) γ b δ)) := by
  have hn : n ≤ Fintype.card (Fin n) := by simp
  have hγ' : ∀ j, 1 ≤ γ j ∧ γ j ≤ n - (n - k) := by
    intro j
    rw [Nat.sub_sub_self hk]
    exact hγ j
  have hGC := isGeneratorMatrix_trsGeneratorMatrix α k t h η
  have hGD := isGeneratorMatrix_trsGeneratorMatrix α (n - k) γ b δ
  have hdimC := finrank_trsCode hα t h η hk1 hk hn ht
  have hdimD := finrank_trsCode hα γ b δ hnk1 (Nat.sub_le n k) hn hγ'
  rw [LinearCode.isLCP_iff_isUnit_stackGenMatrix hk hGC hGD hdimC hdimD,
    trsGeneratorMatrix_eq_trsCoeffMatrix_mul_vandermonde α hk t h η (fun j ↦ (ht j).2),
    trsGeneratorMatrix_eq_trsCoeffMatrix_mul_vandermonde α (Nat.sub_le n k) γ b δ
      (fun j ↦ (hγ' j).2),
    ← stackGenMatrix_mul]
  obtain ⟨u, hu⟩ := isUnit_grsVandermonde_one hα
  rw [← hu]
  exact ⟨fun hmul ↦ by simpa [Matrix.mul_assoc] using hmul.mul (Units.isUnit u⁻¹),
    fun hst ↦ hst.mul u.isUnit⟩

/-- **Stacked coefficient-matrix determinant criterion for LCP Twisted Reed–Solomon codes**:
under the same parameter assumptions, `trsCode α k t h η` and `trsCode α (n - k) γ b δ` form a
linear complementary pair if and only if the stacked coefficient matrix has nonzero determinant. -/
theorem isLCP_trsCode_iff_det_stack_trsCoeffMatrix_ne_zero {n k ℓ₁ ℓ₂ : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) (hnk1 : 1 ≤ n - k)
    (t h : Fin ℓ₁ → ℕ) (η : Fin ℓ₁ → Fˣ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (γ b : Fin ℓ₂ → ℕ) (δ : Fin ℓ₂ → Fˣ) (hγ : ∀ j, 1 ≤ γ j ∧ γ j ≤ k) :
    PaperLib.Submodule.IsLCP (trsCode α k t h η) (trsCode α (n - k) γ b δ) ↔
      (stackGenMatrix hk (trsCoeffMatrix n k t h η)
        (trsCoeffMatrix n (n - k) γ b δ)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact isLCP_trsCode_iff_isUnit_stack_trsCoeffMatrix hα hk1 hk hnk1 t h η ht γ b δ hγ

/-- **Row-combination kernel criterion for LCP Twisted Reed–Solomon codes**: under the same
parameter assumptions, `trsCode α k t h η` and `trsCode α (n - k) γ b δ` form a linear
complementary pair if and only if no nonzero pair `(a, c)` satisfies
`a ᵥ* trsCoeffMatrix n k t h η + c ᵥ* trsCoeffMatrix n (n - k) γ b δ = 0`. -/
theorem isLCP_trsCode_iff_forall_vecMul_eq_zero {n k ℓ₁ ℓ₂ : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) (hnk1 : 1 ≤ n - k)
    (t h : Fin ℓ₁ → ℕ) (η : Fin ℓ₁ → Fˣ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ n - k)
    (γ b : Fin ℓ₂ → ℕ) (δ : Fin ℓ₂ → Fˣ) (hγ : ∀ j, 1 ≤ γ j ∧ γ j ≤ k) :
    PaperLib.Submodule.IsLCP (trsCode α k t h η) (trsCode α (n - k) γ b δ) ↔
      ∀ (a : Fin k → F) (c : Fin (n - k) → F),
        a ᵥ* trsCoeffMatrix n k t h η + c ᵥ* trsCoeffMatrix n (n - k) γ b δ = 0 →
          a = 0 ∧ c = 0 := by
  rw [isLCP_trsCode_iff_isUnit_stack_trsCoeffMatrix hα hk1 hk hnk1 t h η ht γ b δ hγ,
    isUnit_stackGenMatrix_iff_forall_vecMul_eq_zero]

end VandermondeBridge

/-! ### Concrete positive and negative LCP witnesses over `ZMod 5` -/

section ConcreteWitness

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete witnesses
below without leaking a global instance. -/
local instance instFactPrimeFiveTRS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem injective_zmod_five_fin3 :
    Function.Injective (fun i : Fin 3 ↦ (i.val : ZMod 5)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem witness_vecMul_eq (η₀ δ₀ : (ZMod 5)ˣ) (a : Fin 2 → ZMod 5) (c : Fin 1 → ZMod 5) :
    a ᵥ* trsCoeffMatrix 3 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ η₀) +
      c ᵥ* trsCoeffMatrix 3 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 0) (fun _ ↦ δ₀) =
      fun j : Fin 3 ↦
        match j with
        | ⟨0, _⟩ => a 0 + c 0
        | ⟨1, _⟩ => a 1
        | ⟨2, _⟩ => a 0 * (η₀ : ZMod 5) + c 0 * (δ₀ : ZMod 5) := by
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, trsCoeffMatrix_apply]

/-- Positive LCP witness: over `ZMod 5` at length `n = 3`, the `[3, 2]` single-twist TRS code
spanned by `{1 + X^2, X}` and the `[3, 1]` single-twist TRS code spanned by `{1 + 2 X^2}` form a
linear complementary pair. -/
private theorem isLCP_trsCode_zmod_five_witness :
    PaperLib.Submodule.IsLCP
      (trsCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 2
        (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1))
      (trsCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1
        (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 0) (fun _ ↦ Units.mk0 (2 : ZMod 5) (by decide))) := by
  rw [isLCP_trsCode_iff_forall_vecMul_eq_zero injective_zmod_five_fin3 (by omega) (by omega)
    (by omega) _ _ _ (fun _ ↦ by omega) _ _ _ (fun _ ↦ by omega)]
  intro a c hac
  rw [witness_vecMul_eq] at hac
  have h0 : a 0 + c 0 = 0 := congrFun hac ⟨0, by omega⟩
  have h1 : a 1 = 0 := congrFun hac ⟨1, by omega⟩
  have h2 : a 0 * (1 : ZMod 5) + c 0 * (2 : ZMod 5) = 0 := congrFun hac ⟨2, by omega⟩
  rw [mul_one] at h2
  have hc0 : c 0 = 0 := by linear_combination h2 - h0
  have ha0 : a 0 = 0 := by simpa [hc0] using h0
  refine ⟨funext fun r ↦ ?_, funext fun s ↦ ?_⟩
  · fin_cases r
    · exact ha0
    · exact h1
  · fin_cases s
    exact hc0

/-- Negative LCP witness: over `ZMod 5` at length `n = 3`, when both TRS codes share the twist
polynomial `1 + X^2`, they intersect nontrivially and fail to form a linear complementary pair. -/
private theorem not_isLCP_trsCode_zmod_five_witness :
    ¬ PaperLib.Submodule.IsLCP
      (trsCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 2
        (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1))
      (trsCode (fun i : Fin 3 ↦ (i.val : ZMod 5)) 1
        (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1)) := by
  rw [isLCP_trsCode_iff_forall_vecMul_eq_zero injective_zmod_five_fin3 (by omega) (by omega)
    (by omega) _ _ _ (fun _ ↦ by omega) _ _ _ (fun _ ↦ by omega)]
  intro hforall
  have hac :
      (fun r : Fin 2 ↦ if r = 0 then (1 : ZMod 5) else 0) ᵥ*
        trsCoeffMatrix 3 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) +
      (fun _ : Fin 1 ↦ (-1 : ZMod 5)) ᵥ*
        trsCoeffMatrix 3 1 (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) = 0 := by
    rw [witness_vecMul_eq]
    ext j
    fin_cases j <;> simp
  obtain ⟨ha, _⟩ := hforall _ _ hac
  exact one_ne_zero (congrFun ha 0)

end ConcreteWitness

end PaperLib.InformationTheory.Coding

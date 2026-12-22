module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Computability.RE

/-!
# Computable Rational Matrix Kernels and Orthogonal Projection Bases

Uniformly computable rational linear algebra for list-encoded vectors `List ℚ` and matrices
`List (List ℚ)` under standard Lean axioms: list encodings and rational-to-real bridges,
decidable matrix-equation certificates for rational matrix kernels, computable kernel certificate
search and kernel basis extraction via `Nat.find`, and dot-product orthogonal complement helpers
(reusing `PaperLib.Matrix.dotOrthogonal` from
`PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant`).

## Main declarations

- Encodings & real base-change: `Matrix.vecOfList`, `Matrix.listOfVec`, `Matrix.matOfLists`,
  `Matrix.listsOfMat`, `Matrix.ratToRealVec`, `Matrix.ratToRealVec_mulVec`.
- Rational kernel certificates & basis algorithm: `Matrix.IsRatKernelCert`,
  `Matrix.isRatKernelCert_def`, `Matrix.isRatKernelCert_iff`, `Matrix.isRatKernelCert_spec`,
  `Matrix.exists_isRatKernelCert`, `Matrix.computablePred_isRatKernelCert`,
  `Matrix.computeRatKernelCert`, `Matrix.computeRatKernelCert_spec`,
  `Matrix.computable_computeRatKernelCert`, `Matrix.computeRatKernelBasis`,
  `Matrix.computable_computeRatKernelBasis`, `Matrix.length_computeRatKernelBasis`,
  `Matrix.mem_length_computeRatKernelBasis`, `Matrix.linearIndependent_computeRatKernelBasis`,
  `Matrix.span_computeRatKernelBasis`, `Matrix.span_image_computeRatKernelBasis`,
  `Matrix.mulVec_computeRatKernelBasis`.
- Orthogonal complement helpers & row-span duality: `Matrix.dotOrthogonal_eq_ker_rows`,
  `Matrix.dotOrthogonal_inf_eq_bot`, `Matrix.dotOrthogonal_isCompl`,
  `Matrix.isUnit_mul_transpose_of_linearIndependent_rows`, `Matrix.span_rows_orthogonal`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Encodable

namespace Matrix

/-! ### List encodings and rational-to-real bridges -/

section Encodings

/-- Decode a rational list `v : List ℚ` as a vector in `Fin n → ℚ` by zero-padding. -/
def vecOfList (n : ℕ) (v : List ℚ) : Fin n → ℚ := fun i ↦ v.getD i.val 0

/-- Definitional unfolding of `Matrix.vecOfList`. -/
theorem vecOfList_def (n : ℕ) (v : List ℚ) :
    vecOfList n v = fun i ↦ v.getD i.val 0 := by rfl

/-- Coordinate evaluation of `Matrix.vecOfList`. -/
@[simp, grind =] theorem vecOfList_apply (n : ℕ) (v : List ℚ) (i : Fin n) :
    vecOfList n v i = v.getD i.val 0 := by rfl

/-- Encode a rational vector `v : Fin n → ℚ` as a `List ℚ` of length `n`. -/
def listOfVec {n : ℕ} (v : Fin n → ℚ) : List ℚ := List.ofFn v

/-- Definitional unfolding of `Matrix.listOfVec`. -/
theorem listOfVec_def {n : ℕ} (v : Fin n → ℚ) : listOfVec v = List.ofFn v := by rfl

/-- Length of `Matrix.listOfVec v`. -/
@[simp, grind =] theorem length_listOfVec {n : ℕ} (v : Fin n → ℚ) :
    (listOfVec v).length = n := List.length_ofFn

/-- Zero-padded indexing into `Matrix.listOfVec v` recovers `v i`. -/
theorem getD_listOfVec {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    (listOfVec v).getD i.val 0 = v i := by
  rw [listOfVec_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
    Option.getD_some, List.getElem_ofFn]

/-- Decoding `Matrix.listOfVec v` returns `v`. -/
@[simp, grind =] theorem vecOfList_listOfVec {n : ℕ} (v : Fin n → ℚ) :
    vecOfList n (listOfVec v) = v := by
  ext i; exact getD_listOfVec v i

/-- Decode a list of rational row lists `M : List (List ℚ)` as a matrix in
`Matrix (Fin m) (Fin n) ℚ` by zero-padding missing rows and entries. -/
def matOfLists (m n : ℕ) (M : List (List ℚ)) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j ↦ (M.getD i.val []).getD j.val 0

/-- Definitional unfolding of `Matrix.matOfLists`. -/
theorem matOfLists_def (m n : ℕ) (M : List (List ℚ)) :
    matOfLists m n M = Matrix.of fun i j ↦ (M.getD i.val []).getD j.val 0 := by rfl

/-- Entry evaluation of `Matrix.matOfLists`. -/
@[simp, grind =] theorem matOfLists_apply (m n : ℕ) (M : List (List ℚ)) (i : Fin m) (j : Fin n) :
    matOfLists m n M i j = (M.getD i.val []).getD j.val 0 := by rfl

/-- Row evaluation of `Matrix.matOfLists`. -/
@[simp, grind =] theorem matOfLists_row (m n : ℕ) (M : List (List ℚ)) (i : Fin m) :
    matOfLists m n M i = vecOfList n (M.getD i.val []) := by rfl

/-- Encode a matrix `M : Matrix (Fin m) (Fin n) ℚ` as a `List (List ℚ)` of `m` rows of
length `n`. -/
def listsOfMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : List (List ℚ) :=
  List.ofFn fun i ↦ List.ofFn fun j ↦ M i j

/-- Definitional unfolding of `Matrix.listsOfMat`. -/
theorem listsOfMat_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    listsOfMat M = List.ofFn fun i ↦ List.ofFn fun j ↦ M i j := by rfl

/-- Row count of `Matrix.listsOfMat M`. -/
@[simp, grind =] theorem length_listsOfMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    (listsOfMat M).length = m := List.length_ofFn

/-- Decoding `Matrix.listsOfMat M` recovers `M`. -/
@[simp, grind =] theorem matOfLists_listsOfMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    matOfLists m n (listsOfMat M) = M := by
  ext i j
  rw [matOfLists_apply, listsOfMat_def]
  simp [List.getD_eq_getElem?_getD]

/-- Embed a rational vector `v : Fin n → ℚ` into `Fin n → ℝ`. -/
def ratToRealVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

/-- Definitional unfolding of `Matrix.ratToRealVec`. -/
theorem ratToRealVec_def {n : ℕ} (v : Fin n → ℚ) :
    ratToRealVec v = fun i ↦ (v i : ℝ) := by rfl

/-- Coordinate evaluation of `Matrix.ratToRealVec`. -/
@[simp, grind =] theorem ratToRealVec_apply {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    ratToRealVec v i = (v i : ℝ) := by rfl

/-- Matrix-vector multiplication commutes with rational-to-real entrywise embedding. -/
@[simp] theorem ratToRealVec_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (v : Fin n → ℚ) :
    (M.map (algebraMap ℚ ℝ)).mulVec (ratToRealVec v) = ratToRealVec (M.mulVec v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, ratToRealVec]

end Encodings

/-! ### Private computable list-matrix primitives -/

section PrivateComputableListMatrix

private abbrev RatMat := List (List ℚ)

private def listMatEntry (M : RatMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

private def listMatMul (m n p : ℕ) (A B : RatMat) : RatMat :=
  (List.range m).map fun i ↦ (List.range p).map fun k ↦
    ((List.range n).map fun j ↦ listMatEntry A i j * listMatEntry B j k).sum


private def listIdMat (n : ℕ) : RatMat :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ if i = j then 1 else 0


private lemma list_sum_map_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
    Fin.sum_univ_castSucc]; simp

private lemma matOfLists_listMatMul (m n p : ℕ) (A B : RatMat) :
    matOfLists m p (listMatMul m n p A B) = matOfLists m n A * matOfLists n p B := by
  ext i k
  simp [listMatMul, List.getD_eq_getElem?_getD, list_sum_map_range, Matrix.mul_apply, listMatEntry]


private lemma matOfLists_listIdMat (n : ℕ) :
    matOfLists n n (listIdMat n) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j; simp [listIdMat, List.getD_eq_getElem?_getD, Matrix.one_apply, Fin.ext_iff]


private lemma computable_listMatEntry {α : Type*} [Primcodable α] {M : α → RatMat}
    {i j : α → ℕ} (hM : Computable M) (hi : Computable i) (hj : Computable j) :
    Computable fun a ↦ listMatEntry (M a) (i a) (j a) :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp
    ((Primrec.list_getD ([] : List ℚ)).to_comp.comp hM hi) hj

private abbrev MulArgs := (ℕ × ℕ × ℕ) × (RatMat × RatMat)

private lemma computable_listMatMul_aux :
    Computable fun q : MulArgs ↦ listMatMul q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 := by
  have hm : Computable fun q : MulArgs ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hn : Computable fun q : MulArgs ↦ q.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hp : Computable fun q : MulArgs ↦ q.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hA : Computable fun q : MulArgs ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hB : Computable fun q : MulArgs ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hterm : Computable₂ fun (s : (MulArgs × ℕ) × ℕ) (j : ℕ) ↦
      listMatEntry s.1.1.2.1 s.1.2 j * listMatEntry s.1.1.2.2 j s.2 := by
    have hs : Computable fun x : ((MulArgs × ℕ) × ℕ) × ℕ ↦ x.1 := Computable.fst
    have hq := Computable.fst.comp (Computable.fst.comp hs)
    exact Computable₂.mk <|
      (computable_listMatEntry (hA.comp hq) (Computable.snd.comp (Computable.fst.comp hs))
        Computable.snd).mul
      (computable_listMatEntry (hB.comp hq) Computable.snd (Computable.snd.comp hs))
  have hentry : Computable₂ fun (s : MulArgs × ℕ) (k : ℕ) ↦
      ((List.range s.1.1.2.1).map fun j ↦
        listMatEntry s.1.2.1 s.2 j * listMatEntry s.1.2.2 j k).sum :=
    Computable₂.mk <| Computable.list_sum <| Computable.list_map
      (Primrec.list_range.to_comp.comp (hn.comp (Computable.fst.comp Computable.fst))) hterm
  have hrow : Computable₂ fun (q : MulArgs) (i : ℕ) ↦ (List.range q.1.2.2).map fun k ↦
      ((List.range q.1.2.1).map fun j ↦ listMatEntry q.2.1 i j * listMatEntry q.2.2 j k).sum :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (hp.comp Computable.fst)) hentry
  exact (Computable.list_map (Primrec.list_range.to_comp.comp hm) hrow).of_eq fun _ ↦ rfl

private lemma computable_listMatMul {α : Type*} [Primcodable α] {m n p : α → ℕ}
    {A B : α → RatMat} (hm : Computable m) (hn : Computable n) (hp : Computable p)
    (hA : Computable A) (hB : Computable B) :
    Computable fun a ↦ listMatMul (m a) (n a) (p a) (A a) (B a) :=
  (computable_listMatMul_aux.comp ((hm.pair (hn.pair hp)).pair (hA.pair hB))).of_eq fun _ ↦ rfl


private lemma computable_listIdMat_aux : Computable listIdMat := by
  have hentry : Computable₂ fun (q : ℕ × ℕ) (j : ℕ) ↦ if q.2 = j then (1 : ℚ) else 0 :=
    Computable₂.mk <| (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq fun ⟨⟨_, i⟩, j⟩ ↦ by
        by_cases h : i = j <;> simp [h]
  have hrow : Computable₂ fun (n i : ℕ) ↦
      (List.range n).map fun j ↦ if i = j then (1 : ℚ) else 0 :=
    Computable₂.mk <| Computable.list_map (Primrec.list_range.to_comp.comp Computable.fst) hentry
  exact (Computable.list_map Primrec.list_range.to_comp hrow).of_eq fun _ ↦ rfl

private lemma computable_listIdMat {α : Type*} [Primcodable α] {n : α → ℕ} (hn : Computable n) :
    Computable fun a ↦ listIdMat (n a) := computable_listIdMat_aux.comp hn


private lemma computablePred_forall_lt {α : Type*} [Primcodable α] {n : α → ℕ}
    {P : α × ℕ → Prop} (hn : Computable n) (hP : ComputablePred P) :
    ComputablePred fun a ↦ ∀ i < n a, P (a, i) :=
  (ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hn) hP).of_eq fun _ ↦ by
    simp [List.mem_range]

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : ComputablePred p) (hg : Computable g) :
    ComputablePred fun a ↦ p (g a) := by
  classical exact (hp.decide.comp hg).computablePred

private abbrev EqArgs := (ℕ × ℕ) × (RatMat × RatMat)

private lemma computablePred_matOfLists_eq_aux :
    ComputablePred fun q : EqArgs ↦
      matOfLists q.1.1 q.1.2 q.2.1 = matOfLists q.1.1 q.1.2 q.2.2 := by
  have he : ComputablePred fun s : (EqArgs × ℕ) × ℕ ↦
      listMatEntry s.1.1.2.1 s.1.2 s.2 = listMatEntry s.1.1.2.2 s.1.2 s.2 := by
    have hq : Computable fun s : (EqArgs × ℕ) × ℕ ↦ s.1.1 := Computable.fst.comp Computable.fst
    have hi : Computable fun s : (EqArgs × ℕ) × ℕ ↦ s.1.2 := Computable.snd.comp Computable.fst
    exact (computable_listMatEntry (Computable.fst.comp (Computable.snd.comp hq)) hi
      Computable.snd).computablePred_eq
      (computable_listMatEntry (Computable.snd.comp (Computable.snd.comp hq)) hi Computable.snd)
  have hcol : Computable fun s : EqArgs × ℕ ↦ s.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  refine (computablePred_forall_lt (Computable.fst.comp Computable.fst)
    (computablePred_forall_lt hcol he)).of_eq fun q ↦
    ⟨fun h ↦ by ext i j; exact h i.val i.isLt j.val j.isLt,
      fun h i hi j hj ↦ congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩⟩

private lemma computablePred_matOfLists_eq {α : Type*} [Primcodable α] {m n : α → ℕ}
    {A B : α → RatMat} (hm : Computable m) (hn : Computable n)
    (hA : Computable A) (hB : Computable B) :
    ComputablePred fun a ↦ matOfLists (m a) (n a) (A a) = matOfLists (m a) (n a) (B a) :=
  (computablePred_comp computablePred_matOfLists_eq_aux ((hm.pair hn).pair (hA.pair hB))).of_eq
    fun _ ↦ Iff.rfl

end PrivateComputableListMatrix

/-! ### Decidable certificate and computable rational matrix kernel basis -/

section RatKernelCert

/-- Decidable certificate `(r, U, V, W)` verifying that the first `r` columns of `U` form a basis
of the kernel of the `d × N` rational matrix `M`:
1. `r ≤ N`,
2. `U * V = 1` in `Matrix (Fin N) (Fin N) ℚ`,
3. for every `j : Fin N` with `j.1 < r`, `M.mulVec (fun i ↦ U i j) = 0`,
4. for `U₂` consisting of the last `N - r` columns of `U`, `W * (M * U₂) = 1`. -/
def IsRatKernelCert (d N : ℕ) (M : List (List ℚ))
    (cert : ℕ × List (List ℚ) × List (List ℚ) × List (List ℚ)) : Prop :=
  let (r, U, V, W) := cert
  let Mm := matOfLists d N M
  let Um := matOfLists N N U
  let Vm := matOfLists N N V
  let Wm := matOfLists (N - r) d W
  let U₂ : Matrix (Fin N) (Fin (N - r)) ℚ :=
    Matrix.of fun i j ↦ Um i ⟨r + j.val, by omega⟩
  r ≤ N ∧
  Um * Vm = 1 ∧
  (∀ j : Fin N, j.val < r → Mm.mulVec (fun i ↦ Um i j) = 0) ∧
  Wm * (Mm * U₂) = 1

/-- Definitional characterization of `Matrix.IsRatKernelCert`. -/
theorem isRatKernelCert_def (d N : ℕ) (M : List (List ℚ))
    (cert : ℕ × List (List ℚ) × List (List ℚ) × List (List ℚ)) :
    IsRatKernelCert d N M cert ↔
      cert.1 ≤ N ∧
      matOfLists N N cert.2.1 * matOfLists N N cert.2.2.1 = 1 ∧
      (∀ j : Fin N, j.val < cert.1 →
        (matOfLists d N M).mulVec (fun i ↦ matOfLists N N cert.2.1 i j) = 0) ∧
      matOfLists (N - cert.1) d cert.2.2.2 *
        (matOfLists d N M * Matrix.of fun (i : Fin N) (j : Fin (N - cert.1)) ↦
          matOfLists N N cert.2.1 i ⟨cert.1 + j.val, by omega⟩) = 1 :=
  Iff.rfl

/-- Tuple-unpacked characterization of `Matrix.IsRatKernelCert`. -/
@[simp, grind =] theorem isRatKernelCert_iff (d N : ℕ) (M : List (List ℚ))
    (r : ℕ) (U V W : List (List ℚ)) :
    IsRatKernelCert d N M (r, U, V, W) ↔
      r ≤ N ∧
      matOfLists N N U * matOfLists N N V = 1 ∧
      (∀ j : Fin N, j.val < r →
        (matOfLists d N M).mulVec (fun i ↦ matOfLists N N U i j) = 0) ∧
      matOfLists (N - r) d W *
        (matOfLists d N M * Matrix.of fun (i : Fin N) (j : Fin (N - r)) ↦
          matOfLists N N U i ⟨r + j.val, by omega⟩) = 1 :=
  Iff.rfl

/-- Specification of `Matrix.IsRatKernelCert`: for any valid certificate `(r, U, V, W)`, the first
`r` columns of `U` are linearly independent over `ℚ`, span
`LinearMap.ker (matOfLists d N M).mulVecLin`, and force
`Module.finrank ℚ (LinearMap.ker (matOfLists d N M).mulVecLin) = r`. -/
theorem isRatKernelCert_spec {d N : ℕ} {M : List (List ℚ)}
    {r : ℕ} {U V W : List (List ℚ)} (h : IsRatKernelCert d N M (r, U, V, W)) :
    let cols : Fin r → (Fin N → ℚ) := fun j i ↦
      matOfLists N N U i ⟨j.val, lt_of_lt_of_le j.isLt ((isRatKernelCert_iff _ _ _ _ _ _ _).mp h).1⟩
    LinearIndependent ℚ cols ∧
      Submodule.span ℚ (Set.range cols) = LinearMap.ker (matOfLists d N M).mulVecLin ∧
      Module.finrank ℚ (LinearMap.ker (matOfLists d N M).mulVecLin) = r := by
  classical
  rcases (isRatKernelCert_iff d N M r U V W).mp h with ⟨hr, hUV, hker, hleft⟩
  set Mm := matOfLists d N M
  set Um := matOfLists N N U
  set Vm := matOfLists N N V
  set Wm := matOfLists (N - r) d W
  let U₂ : Matrix (Fin N) (Fin (N - r)) ℚ :=
    Matrix.of fun i j ↦ Um i ⟨r + j.val, by omega⟩
  let cols : Fin r → (Fin N → ℚ) := fun j i ↦ Um i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
  have hVU : Vm * Um = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin N))).mp hUV
  have hli : LinearIndependent ℚ cols := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    have hVm : Vm.mulVec (∑ j : Fin r, c j • cols j) = 0 := by rw [hc, Matrix.mulVec_zero]
    have hcols_mul : ∀ j : Fin r, Vm.mulVec (cols j) =
        Pi.single (⟨j.val, lt_of_lt_of_le j.isLt hr⟩ : Fin N) (1 : ℚ) := fun j ↦ by
      ext l
      have hhl := congrFun (congrFun hVU l) ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hhl
      simpa [Matrix.mulVec, dotProduct, cols, Pi.single_apply, Fin.ext_iff, eq_comm] using hhl
    have hsum_eval := congrFun hVm ⟨k.val, lt_of_lt_of_le k.isLt hr⟩
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hcols_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hsum_eval
    simpa [Fin.val_inj, eq_comm] using hsum_eval.symm
  have hspan : Submodule.span ℚ (Set.range cols) = LinearMap.ker Mm.mulVecLin := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact hker ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ j.isLt
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      let y : Fin N → ℚ := Vm.mulVec x
      have hxy : x = Um.mulVec y := by
        calc x = (1 : Matrix (Fin N) (Fin N) ℚ).mulVec x := by simp
          _ = (Um * Vm).mulVec x := by rw [hUV]
          _ = Um.mulVec y := by rw [Matrix.mulVec_mulVec]
      let e : Fin (r + (N - r)) ≃ Fin N := finCongr (Nat.add_sub_of_le hr)
      let x₁ : Fin N → ℚ := ∑ j : Fin r, y ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ • cols j
      let y₂ : Fin (N - r) → ℚ := fun j ↦ y ⟨r + j.val, by omega⟩
      have hUm_split : Um.mulVec y = x₁ + U₂.mulVec y₂ := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, U₂, Matrix.of_apply, cols, x₁, y₂]
        rw [← Equiv.sum_comp e (fun k ↦ Um i k * y k), Fin.sum_univ_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : e (Fin.castAdd (N - r) j) = ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
          ext; simp [e]
        rw [hj, mul_comm]
      have hx₁_mem : x₁ ∈ Submodule.span ℚ (Set.range cols) :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hx₁_ker : Mm.mulVec x₁ = 0 := by
        simp only [x₁, Matrix.mulVec_sum, Matrix.mulVec_smul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hker ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ j.isLt, smul_zero]
      have hy₂_zero : y₂ = 0 := by
        have h1 : (Mm * U₂).mulVec y₂ = 0 := by
          rw [← Matrix.mulVec_mulVec]
          have hadd := congrArg Mm.mulVec hUm_split
          rw [← hxy, hx, Matrix.mulVec_add, hx₁_ker, zero_add] at hadd
          exact hadd.symm
        calc y₂ = (1 : Matrix (Fin (N - r)) (Fin (N - r)) ℚ).mulVec y₂ := by simp
          _ = (Wm * (Mm * U₂)).mulVec y₂ := by rw [hleft]
          _ = Wm.mulVec ((Mm * U₂).mulVec y₂) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h1, Matrix.mulVec_zero]
      have hx_eq : x = x₁ := by
        rw [hxy, hUm_split, hy₂_zero, Matrix.mulVec_zero, add_zero]
      rw [hx_eq]
      exact hx₁_mem
  refine ⟨hli, hspan, ?_⟩
  have hbasis := Module.Basis.span hli
  have hr_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range cols)) = r := by
    rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]
  rwa [hspan] at hr_eq

/-- Every `d × N` rational matrix admits a valid kernel basis certificate. -/
theorem exists_isRatKernelCert (d N : ℕ) (M : List (List ℚ)) :
    ∃ cert : ℕ × List (List ℚ) × List (List ℚ) × List (List ℚ), IsRatKernelCert d N M cert := by
  classical
  set Mm := matOfLists d N M
  let K : Submodule ℚ (Fin N → ℚ) := LinearMap.ker Mm.mulVecLin
  let r : ℕ := Module.finrank ℚ K
  have hr : r ≤ N := by
    calc r = Module.finrank ℚ K := rfl
      _ ≤ Module.finrank ℚ (Fin N → ℚ) := Submodule.finrank_le K
      _ = N := Module.finrank_fin_fun ℚ
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  have hL_dim : Module.finrank ℚ L = N - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hKL
    rw [Module.finrank_fin_fun ℚ] at hsum
    change r + Module.finrank ℚ L = N at hsum
    omega
  let bK : Module.Basis (Fin r) ℚ K := Module.finBasis ℚ K
  let bL : Module.Basis (Fin (N - r)) ℚ L := Module.finBasisOfFinrankEq ℚ L hL_dim
  let col : Fin N → (Fin N → ℚ) := fun j ↦
    if hj : j.val < r then (bK ⟨j.val, hj⟩ : Fin N → ℚ)
    else (bL ⟨j.val - r, by omega⟩ : Fin N → ℚ)
  let Um : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ col j i
  let e : Fin (r + (N - r)) ≃ Fin N := finCongr (Nat.add_sub_of_le hr)
  have hcol_li : LinearIndependent ℚ col := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hsum_split :
        (∑ j : Fin r, c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ • (bK j : Fin N → ℚ)) +
          (∑ j : Fin (N - r), c ⟨r + j.val, by omega⟩ • (bL j : Fin N → ℚ)) = 0 := by
      rw [← hc, ← Equiv.sum_comp e (fun k ↦ c k • col k), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : e (Fin.castAdd (N - r) j) = ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
          ext; simp [e]
        rw [hidx]; simp [col]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : e (Fin.natAdd r j) = ⟨r + j.val, by omega⟩ := by ext; simp [e]
        rw [hidx]; simp [col]
    set kSum : Fin N → ℚ := ∑ j : Fin r, c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ • (bK j : Fin N → ℚ)
    set lSum : Fin N → ℚ := ∑ j : Fin (N - r), c ⟨r + j.val, by omega⟩ • (bL j : Fin N → ℚ)
    have hk_mem : kSum ∈ K :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bK j).property
    have hl_mem : lSum ∈ L :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bL j).property
    have hk_eq_neg : kSum = -lSum := eq_neg_of_add_eq_zero_left hsum_split
    have hk_in_L : kSum ∈ L := hk_eq_neg ▸ L.neg_mem hl_mem
    have hk0 : kSum = 0 := (Submodule.eq_bot_iff _).mp hKL.disjoint.eq_bot kSum ⟨hk_mem, hk_in_L⟩
    have hl0 : lSum = 0 := by simpa [hk0] using hsum_split
    have hK_c : ∀ j : Fin r, c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = 0 := by
      have hk0' : (∑ j : Fin r, c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ • bK j) = 0 := by
        apply Subtype.ext
        simpa [kSum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hk0
      exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ hk0'
    have hL_c : ∀ j : Fin (N - r), c ⟨r + j.val, by omega⟩ = 0 := by
      have hl0' : (∑ j : Fin (N - r), c ⟨r + j.val, by omega⟩ • bL j) = 0 := by
        apply Subtype.ext
        simpa [lSum, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hl0
      exact Fintype.linearIndependent_iff.mp bL.linearIndependent _ hl0'
    intro j
    by_cases hj : j.val < r
    · exact hK_c ⟨j.val, hj⟩
    · have hsub : j.val - r < N - r := by omega
      have hfin : (⟨r + (⟨j.val - r, hsub⟩ : Fin (N - r)).val, by omega⟩ : Fin N) = j :=
        Fin.ext (by dsimp only; omega)
      rw [← hfin]
      exact hL_c ⟨j.val - r, hsub⟩
  have hUm_inj : Function.Injective Um.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hsum : ∑ j : Fin N, x j • col j = 0 := by
      rw [← hx]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Um,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    exact funext (Fintype.linearIndependent_iff.mp hcol_li x hsum)
  have hUm_surj : Function.Surjective Um.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hUm_inj
  let eUm : (Fin N → ℚ) ≃ₗ[ℚ] (Fin N → ℚ) :=
    LinearEquiv.ofBijective Um.mulVecLin ⟨hUm_inj, hUm_surj⟩
  let Vm : Matrix (Fin N) (Fin N) ℚ :=
    LinearMap.toMatrix' (eUm.symm : (Fin N → ℚ) →ₗ[ℚ] Fin N → ℚ)
  have hUV : Um * Vm = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hvec : (fun k ↦ Vm k j) = eUm.symm (Pi.single j 1) := by
      ext k
      simp [Vm, LinearMap.toMatrix'_apply]
    have hmul : (∑ k : Fin N, Um i k * Vm k j) = Um.mulVec (fun k ↦ Vm k j) i := rfl
    rw [hmul, hvec]
    change (Um.mulVecLin (eUm.symm (Pi.single j 1))) i = _
    rw [show Um.mulVecLin (eUm.symm (Pi.single j 1)) = eUm (eUm.symm (Pi.single j 1)) from rfl,
      eUm.apply_symm_apply, Pi.single_apply]
  have hker : ∀ j : Fin N, j.val < r → Mm.mulVec (fun i ↦ Um i j) = 0 := fun j hj ↦ by
    have hcol_mem : (fun i ↦ Um i j) ∈ K := by
      have heq : (fun i ↦ Um i j) = (bK ⟨j.val, hj⟩ : Fin N → ℚ) := by
        ext i; simp [Um, col, hj]
      rw [heq]; exact (bK ⟨j.val, hj⟩).property
    simpa [K, LinearMap.mem_ker] using hcol_mem
  let fL : L →ₗ[ℚ] (Fin d → ℚ) := Mm.mulVecLin.comp L.subtype
  have hfL_ker : LinearMap.ker fL = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hxK : (x : Fin N → ℚ) ∈ K := hx
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp hKL.disjoint.eq_bot x ⟨hxK, x.property⟩)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective fL hfL_ker
  let Wm : Matrix (Fin (N - r)) (Fin d) ℚ := LinearMap.toMatrix (Pi.basisFun ℚ (Fin d)) bL g
  let U₂ : Matrix (Fin N) (Fin (N - r)) ℚ :=
    Matrix.of fun i j ↦ Um i ⟨r + j.val, by omega⟩
  have hMU₂ : Mm * U₂ = LinearMap.toMatrix bL (Pi.basisFun ℚ (Fin d)) fL := by
    ext i j
    have hU₂col : (fun k ↦ U₂ k j) = (bL j : Fin N → ℚ) := by
      ext k
      simp [U₂, Um, col]
    have hmul : (Mm * U₂) i j = Mm.mulVec (fun k ↦ U₂ k j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hU₂col]
    simp [fL, LinearMap.toMatrix_apply, Pi.basisFun_repr]
  have hleft : Wm * (Mm * U₂) = 1 := by
    rw [hMU₂, ← LinearMap.toMatrix_comp bL (Pi.basisFun ℚ (Fin d)) bL g fL, hg,
      LinearMap.toMatrix_id]
  refine ⟨(r, listsOfMat Um, listsOfMat Vm, listsOfMat Wm), ?_⟩
  simp only [isRatKernelCert_iff, matOfLists_listsOfMat]
  exact ⟨hr, hUV, hker, hleft⟩

private abbrev RatKernelCert := ℕ × RatMat × RatMat × RatMat

private abbrev CertInput := (ℕ × ℕ) × RatMat

private lemma computable_u2Mat :
    Computable fun p : (ℕ × ℕ) × RatMat ↦
      (List.range p.1.1).map fun i ↦
        (List.range (p.1.1 - p.1.2)).map fun j ↦ listMatEntry p.2 i (p.1.2 + j) := by
  have hentry : Computable₂ fun (q : ((ℕ × ℕ) × RatMat) × ℕ) (j : ℕ) ↦
      listMatEntry q.1.2 q.2 (q.1.1.2 + j) :=
    Computable₂.mk <| computable_listMatEntry
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd)
  have hrow : Computable₂ fun (p : (ℕ × ℕ) × RatMat) (i : ℕ) ↦
      (List.range (p.1.1 - p.1.2)).map fun j ↦ listMatEntry p.2 i (p.1.2 + j) :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Primrec.nat_sub.to_comp.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))) hentry
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hrow).of_eq fun _ ↦ rfl

private lemma computablePred_mulVec_cols_zero :
    ComputablePred fun q : MulArgs ↦
      ∀ j < min q.1.2.1 q.1.2.2, ∀ i < q.1.1,
        ((List.range q.1.2.1).map fun k ↦ listMatEntry q.2.1 i k * listMatEntry q.2.2 k j).sum =
          0 := by
  have hsum : Computable fun s : (MulArgs × ℕ) × ℕ ↦
      ((List.range s.1.1.1.2.1).map fun k ↦
        listMatEntry s.1.1.2.1 s.2 k * listMatEntry s.1.1.2.2 k s.1.2).sum := by
    have hq : Computable fun s : (MulArgs × ℕ) × ℕ ↦ s.1.1 := Computable.fst.comp Computable.fst
    have hterm : Computable₂ fun (s : (MulArgs × ℕ) × ℕ) (k : ℕ) ↦
        listMatEntry s.1.1.2.1 s.2 k * listMatEntry s.1.1.2.2 k s.1.2 :=
      Computable₂.mk <|
        (computable_listMatEntry
          (Computable.fst.comp (Computable.snd.comp (hq.comp Computable.fst)))
          (Computable.snd.comp Computable.fst) Computable.snd).mul
        (computable_listMatEntry
          (Computable.snd.comp (Computable.snd.comp (hq.comp Computable.fst)))
          Computable.snd (Computable.snd.comp (Computable.fst.comp Computable.fst)))
    exact Computable.list_sum <| Computable.list_map
      (Primrec.list_range.to_comp.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp hq)))) hterm
  exact computablePred_forall_lt
    (Primrec.nat_min.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    (computablePred_forall_lt (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (hsum.computablePred_eq (Computable.const (0 : ℚ))))

/-- Checking `Matrix.IsRatKernelCert` is a computable predicate. -/
theorem computablePred_isRatKernelCert :
    ComputablePred fun p :
        ((ℕ × ℕ) × List (List ℚ)) × (ℕ × List (List ℚ) × List (List ℚ) × List (List ℚ)) ↦
      IsRatKernelCert p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hd : Computable fun p : CertInput × RatKernelCert ↦ p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hN : Computable fun p : CertInput × RatKernelCert ↦ p.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hM : Computable fun p : CertInput × RatKernelCert ↦ p.1.2 :=
    Computable.snd.comp Computable.fst
  have hr : Computable fun p : CertInput × RatKernelCert ↦ p.2.1 :=
    Computable.fst.comp Computable.snd
  have hU : Computable fun p : CertInput × RatKernelCert ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hV : Computable fun p : CertInput × RatKernelCert ↦ p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hW : Computable fun p : CertInput × RatKernelCert ↦ p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc1 := computablePred_comp Primrec.nat_le.computablePred (hr.pair hN)
  have hc2 := computablePred_matOfLists_eq hN hN (computable_listMatMul hN hN hN hU hV)
    (computable_listIdMat hN)
  have hU₂ := (computable_u2Mat.comp ((hN.pair hr).pair hU)).of_eq fun _ ↦ rfl
  have hc3 := (computablePred_comp computablePred_mulVec_cols_zero
    ((hd.pair (hN.pair hr)).pair (hM.pair hU))).of_eq fun _ ↦ Iff.rfl
  have hNsubr := Primrec.nat_sub.to_comp.comp hN hr
  have hc4 := computablePred_matOfLists_eq hNsubr hNsubr
    (computable_listMatMul hNsubr hd hNsubr hW (computable_listMatMul hd hN hNsubr hM hU₂))
    (computable_listIdMat hNsubr)
  refine (hc1.and (hc2.and (hc3.and hc4))).of_eq fun ⟨⟨⟨d, N⟩, M⟩, ⟨r, U, V, W⟩⟩ ↦ ?_
  rw [isRatKernelCert_iff, matOfLists_listMatMul, matOfLists_listIdMat,
    matOfLists_listMatMul, matOfLists_listMatMul, matOfLists_listIdMat]
  have hU₂_eq : matOfLists N (N - r) ((List.range N).map fun i ↦
      (List.range (N - r)).map fun j ↦ listMatEntry U i (r + j)) =
      Matrix.of fun (i : Fin N) (j : Fin (N - r)) ↦ matOfLists N N U i ⟨r + j.val, by omega⟩ := by
    ext i j; simp [List.getD_eq_getElem?_getD, listMatEntry]
  rw [hU₂_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  refine ⟨fun h j hj ↦ by
    ext i; simpa [Matrix.mulVec, dotProduct, list_sum_map_range, listMatEntry] using
      h j.val (lt_min j.isLt hj) i.val i.isLt, fun h j hj i hi ↦ ?_⟩
  simpa [Matrix.mulVec, dotProduct, list_sum_map_range, listMatEntry] using
    congrFun (h ⟨j, lt_of_lt_of_le hj (min_le_left _ _)⟩ (lt_of_lt_of_le hj (min_le_right _ _)))
      ⟨i, hi⟩

private noncomputable def ratKernelCertStep (q : CertInput) (n : ℕ) : Option RatKernelCert := by
  classical
  exact (@Encodable.decode RatKernelCert Primcodable.toEncodable n).bind fun cert ↦
    bif decide (IsRatKernelCert q.1.1 q.1.2 q.2 cert) then some cert else Option.none

private lemma ratKernelCertStep_dom (q : CertInput) :
    (Nat.rfindOpt (ratKernelCertStep q)).Dom := by
  classical
  obtain ⟨cert, hc⟩ := exists_isRatKernelCert q.1.1 q.1.2 q.2
  refine Nat.rfindOpt_dom.mpr
    ⟨@Encodable.encode RatKernelCert Primcodable.toEncodable cert, cert, ?_⟩
  rw [Option.mem_def, ratKernelCertStep,
    @Encodable.encodek RatKernelCert Primcodable.toEncodable cert, Option.bind_some,
    decide_eq_true hc, Bool.cond_true]


/-- Computably find a valid kernel basis certificate `(r, U, V, W)` for a `d × N` rational
matrix `M` via unbounded search `Nat.rfindOpt`. -/
noncomputable def computeRatKernelCert (q : (ℕ × ℕ) × List (List ℚ)) :
    ℕ × List (List ℚ) × List (List ℚ) × List (List ℚ) :=
  (Nat.rfindOpt (ratKernelCertStep q)).get (ratKernelCertStep_dom q)

/-- Specification of `Matrix.computeRatKernelCert`: the certificate returned for `q = ((d, N), M)`
satisfies `Matrix.IsRatKernelCert d N M`. -/
theorem computeRatKernelCert_spec (q : (ℕ × ℕ) × List (List ℚ)) :
    IsRatKernelCert q.1.1 q.1.2 q.2 (computeRatKernelCert q) := by
  classical
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (ratKernelCertStep_dom q))
  rw [Option.mem_def, ratKernelCertStep, Option.bind_eq_some_iff] at hn
  obtain ⟨cert, _, hcert⟩ := hn
  by_cases h : IsRatKernelCert q.1.1 q.1.2 q.2 cert
  · simp only [decide_eq_true h, Bool.cond_true, Option.some.injEq] at hcert
    dsimp [computeRatKernelCert]
    rw [← hcert]
    exact h
  · simp [h] at hcert

/-- `Matrix.computeRatKernelCert` is a total computable function. -/
theorem computable_computeRatKernelCert : Computable computeRatKernelCert := by
  classical
  have hQ : ComputablePred fun x : (CertInput × ℕ) × RatKernelCert ↦
      IsRatKernelCert x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2 :=
    computablePred_comp computablePred_isRatKernelCert
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hcheck : Computable₂ fun (p : CertInput × ℕ) (cert : RatKernelCert) ↦
      bif decide (IsRatKernelCert p.1.1.1 p.1.1.2 p.1.2 cert) then some cert else Option.none :=
    Computable₂.mk <| Computable.cond hQ.decide
      (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  have hstep : Computable₂ ratKernelCertStep := Computable₂.mk <|
    (Computable.option_bind (Computable.decode (α := RatKernelCert).comp Computable.snd)
      hcheck).of_eq fun _ ↦ rfl
  exact (Partrec.rfindOpt hstep).of_eq_tot fun q ↦ Part.get_mem (ratKernelCertStep_dom q)

private def certKernelBasis (N : ℕ) (cert : RatKernelCert) : RatMat :=
  (List.range (min N cert.1)).map fun j ↦ (List.range N).map fun i ↦ listMatEntry cert.2.1 i j

private lemma computable_certKernelBasis :
    Computable fun p : ℕ × RatKernelCert ↦ certKernelBasis p.1 p.2 := by
  have hU : Computable fun s : (ℕ × RatKernelCert) × ℕ ↦ s.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hentry : Computable₂ fun (q : (ℕ × RatKernelCert) × ℕ) (i : ℕ) ↦
      listMatEntry q.1.2.2.1 i q.2 :=
    Computable₂.mk <| computable_listMatEntry
      (hU.comp Computable.fst) Computable.snd (Computable.snd.comp Computable.fst)
  have hcol : Computable₂ fun (p : ℕ × RatKernelCert) (j : ℕ) ↦
      (List.range p.1).map fun i ↦ listMatEntry p.2.2.1 i j :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hentry
  exact (Computable.list_map (Primrec.list_range.to_comp.comp
    (Primrec.nat_min.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))) hcol).of_eq
    fun _ ↦ rfl

/-- Computably return a list of `r ≤ N` linearly independent rational vectors in `ℚ^N` spanning
`ker (matOfLists d N M)`. -/
noncomputable def computeRatKernelBasis (q : (ℕ × ℕ) × List (List ℚ)) : List (List ℚ) :=
  certKernelBasis q.1.2 (computeRatKernelCert q)

/-- `Matrix.computeRatKernelBasis` is a total computable function. -/
theorem computable_computeRatKernelBasis : Computable computeRatKernelBasis :=
  (computable_certKernelBasis.comp
    ((Computable.snd.comp Computable.fst).pair computable_computeRatKernelCert)).of_eq fun _ ↦ rfl

/-- Number of basis vectors returned by `Matrix.computeRatKernelBasis ((d, N), M)` equals the
dimension of `ker (matOfLists d N M)`. -/
theorem length_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) :
    (computeRatKernelBasis ((d, N), M)).length =
      Module.finrank ℚ (LinearMap.ker (matOfLists d N M).mulVecLin) := by
  have hcert := computeRatKernelCert_spec ((d, N), M)
  rcases heq : computeRatKernelCert ((d, N), M) with ⟨r, U, V, W⟩
  rw [heq] at hcert
  have hspec := isRatKernelCert_spec hcert
  have hr : r ≤ N := ((isRatKernelCert_iff _ _ _ _ _ _ _).mp hcert).1
  rw [hspec.2.2]; simp [computeRatKernelBasis, certKernelBasis, heq, hr]

/-- Every vector returned by `Matrix.computeRatKernelBasis ((d, N), M)` has length `N`. -/
theorem mem_length_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) {v : List ℚ}
    (hv : v ∈ computeRatKernelBasis ((d, N), M)) : v.length = N := by
  simp only [computeRatKernelBasis, certKernelBasis, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨j, _, rfl⟩; simp

private lemma vecOfList_computeRatKernelBasis_eq (d N : ℕ) (M : List (List ℚ))
    (j : Fin (computeRatKernelBasis ((d, N), M)).length) :
    let cert := computeRatKernelCert ((d, N), M)
    vecOfList N (computeRatKernelBasis ((d, N), M))[j.val] = fun i ↦
      matOfLists N N cert.2.1 i ⟨j.val, by
        have hlt := j.isLt
        simp only [computeRatKernelBasis, certKernelBasis, List.length_map,
          List.length_range] at hlt
        exact lt_of_lt_of_le hlt (min_le_left _ _)⟩ := by
  have hlt := j.isLt
  simp only [computeRatKernelBasis, certKernelBasis, List.length_map, List.length_range] at hlt
  ext i; simp [computeRatKernelBasis, certKernelBasis, List.getD_eq_getElem?_getD, listMatEntry]

/-- The vectors returned by `Matrix.computeRatKernelBasis ((d, N), M)` are linearly independent
over `ℚ`. -/
theorem linearIndependent_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) :
    LinearIndependent ℚ (fun j : Fin (computeRatKernelBasis ((d, N), M)).length ↦
      vecOfList N (computeRatKernelBasis ((d, N), M))[j.val]) := by
  have hcert := computeRatKernelCert_spec ((d, N), M)
  rcases heq : computeRatKernelCert ((d, N), M) with ⟨r, U, V, W⟩
  rw [heq] at hcert
  have hr : r ≤ N := ((isRatKernelCert_iff _ _ _ _ _ _ _).mp hcert).1
  have hlen : (computeRatKernelBasis ((d, N), M)).length = r := by
    simp [computeRatKernelBasis, certKernelBasis, heq, hr]
  let e : Fin (computeRatKernelBasis ((d, N), M)).length ≃ Fin r := finCongr hlen
  have hfn : (fun j : Fin (computeRatKernelBasis ((d, N), M)).length ↦
      vecOfList N (computeRatKernelBasis ((d, N), M))[j.val]) =
      (fun j : Fin r ↦ fun i : Fin N ↦
        matOfLists N N U i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) ∘ e := by
    ext j i; simpa [heq, e] using congrFun (vecOfList_computeRatKernelBasis_eq d N M j) i
  rw [hfn]; exact (isRatKernelCert_spec hcert).1.comp e e.injective

/-- The `ℚ`-span of the vectors returned by `Matrix.computeRatKernelBasis ((d, N), M)` equals
`LinearMap.ker (matOfLists d N M).mulVecLin`. -/
theorem span_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) :
    Submodule.span ℚ (Set.range fun j : Fin (computeRatKernelBasis ((d, N), M)).length ↦
      vecOfList N (computeRatKernelBasis ((d, N), M))[j.val]) =
      LinearMap.ker (matOfLists d N M).mulVecLin := by
  have hcert := computeRatKernelCert_spec ((d, N), M)
  rcases heq : computeRatKernelCert ((d, N), M) with ⟨r, U, V, W⟩
  rw [heq] at hcert
  have hr : r ≤ N := ((isRatKernelCert_iff _ _ _ _ _ _ _).mp hcert).1
  have hlen : (computeRatKernelBasis ((d, N), M)).length = r := by
    simp [computeRatKernelBasis, certKernelBasis, heq, hr]
  let e : Fin (computeRatKernelBasis ((d, N), M)).length ≃ Fin r := finCongr hlen
  have hrange : Set.range (fun j : Fin (computeRatKernelBasis ((d, N), M)).length ↦
      vecOfList N (computeRatKernelBasis ((d, N), M))[j.val]) =
      Set.range (fun j : Fin r ↦ fun i : Fin N ↦
        matOfLists N N U i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) := by
    ext x; simp only [Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj ▸ by
        ext i; simpa [heq, e] using (congrFun (vecOfList_computeRatKernelBasis_eq d N M j) i).symm⟩,
      fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj ▸ by
        ext i; simpa [heq,
          e] using congrFun (vecOfList_computeRatKernelBasis_eq d N M (e.symm j)) i⟩⟩
  rw [hrange, (isRatKernelCert_spec hcert).2.1]

/-- Set-image form of `Matrix.span_computeRatKernelBasis`. -/
theorem span_image_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) :
    Submodule.span ℚ (vecOfList N '' {v | v ∈ computeRatKernelBasis ((d, N), M)}) =
      LinearMap.ker (matOfLists d N M).mulVecLin := by
  rw [← span_computeRatKernelBasis d N M]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨v, hv, hx⟩ ↦ let ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
    ⟨⟨i, hi⟩, by rw [← hx, hiv]⟩, fun ⟨j, hj⟩ ↦ ⟨_, List.getElem_mem j.isLt, hj⟩⟩

/-- Every vector returned by `Matrix.computeRatKernelBasis ((d, N), M)` lies in
`ker (matOfLists d N M)`. -/
theorem mulVec_computeRatKernelBasis (d N : ℕ) (M : List (List ℚ)) {v : List ℚ}
    (hv : v ∈ computeRatKernelBasis ((d, N), M)) :
    (matOfLists d N M).mulVec (vecOfList N v) = 0 := by
  have hmem : vecOfList N v ∈ LinearMap.ker (matOfLists d N M).mulVecLin := by
    rw [← span_image_computeRatKernelBasis d N M]
    exact Submodule.subset_span ⟨v, hv, rfl⟩
  simpa [LinearMap.mem_ker] using hmem

end RatKernelCert

/-! ### Dot-product orthogonal complement and orthogonal quotient basis -/

section DotOrthogonal

open PaperLib.Matrix


/-- The dot-product orthogonal complement of the row-span of a matrix `M : Matrix (Fin m) (Fin d) R`
equals `LinearMap.ker M.mulVecLin`. -/
theorem dotOrthogonal_eq_ker_rows {R : Type*} [CommRing R] {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) R) :
    dotOrthogonal (Submodule.span R (Set.range fun i : Fin m ↦ M i)) =
      LinearMap.ker M.mulVecLin := by
  ext u
  rw [mem_dotOrthogonal_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hu
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct_comm]
    exact hu (M i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hu w hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [dotProduct_add, hx, hy, add_zero]) (fun c x _ hx ↦ by
      rw [dotProduct_smul, hx, smul_zero]) hw
    rintro _ ⟨i, rfl⟩
    rw [dotProduct_comm]
    exact congrFun hu i

/-- Over an ordered field `K`, any subspace `W ≤ (Fin d → K)` meets its dot-product orthogonal
complement trivially. -/
theorem dotOrthogonal_inf_eq_bot {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (W : Submodule K (Fin d → K)) : W ⊓ dotOrthogonal W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v ⟨hvW, hvO⟩
  exact dotProduct_self_eq_zero.mp (hvO v hvW)


/-- Over an ordered field `K`, `W` and `dotOrthogonal W` are complementary submodules of
`Fin d → K`. -/
theorem dotOrthogonal_isCompl {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (W : Submodule K (Fin d → K)) : IsCompl W (dotOrthogonal W) := by
  refine ⟨disjoint_iff.mpr (dotOrthogonal_inf_eq_bot W), codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (dotOrthogonal W)
  rw [dotOrthogonal_inf_eq_bot W, finrank_bot, add_zero,
    finrank_add_finrank_dotOrthogonal W, Fintype.card_fin] at hsup
  rw [Module.finrank_fin_fun K]
  exact hsup

/-- For any ordered field `K` and matrix `P : Matrix (Fin m) (Fin d) K` with `K`-linearly
independent rows, the Gram matrix `P * Pᵀ` is invertible (`IsUnit (P * Pᵀ)`), and `P.mulVecLin`
is surjective. -/
theorem isUnit_mul_transpose_of_linearIndependent_rows {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (P : Matrix (Fin m) (Fin d) K)
    (hli : LinearIndependent K fun i : Fin m ↦ P i) :
    IsUnit (P * Pᵀ) ∧ Function.Surjective P.mulVecLin := by
  classical
  have hinj : Function.Injective (P * Pᵀ).mulVec := by
    change Function.Injective (P * Pᵀ).mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    have hdot : (Pᵀ.mulVec y) ⬝ᵥ (Pᵀ.mulVec y) = 0 := by
      calc (Pᵀ.mulVec y) ⬝ᵥ (Pᵀ.mulVec y)
          = (Matrix.vecMul y P) ⬝ᵥ (Pᵀ.mulVec y) := by rw [Matrix.mulVec_transpose]
        _ = y ⬝ᵥ (P.mulVec (Pᵀ.mulVec y)) := by rw [← Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ ((P * Pᵀ).mulVec y) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy, dotProduct_zero]
    have hPTy : Pᵀ.mulVec y = 0 := dotProduct_self_eq_zero.mp hdot
    have hsum : ∑ i : Fin m, y i • P i = 0 := by
      rw [← hPTy]
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact funext (Fintype.linearIndependent_iff.mp hli y hsum)
  have hunit : IsUnit (P * Pᵀ) := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hunit, fun y ↦ ⟨Pᵀ.mulVec ((P * Pᵀ)⁻¹.mulVec y), ?_⟩⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Orthogonal quotient projection specification for
`P := computeRatKernelBasis ((L.length, d), L)`:
letting `W := span_ℚ (vecOfList d '' {v | v ∈ L})` and `Pm := matOfLists P.length d P`,
1. the rows of `Pm` are linearly independent over `ℚ`,
2. `Pm.mulVecLin` is surjective,
3. `ker Pm.mulVecLin = W`,
4. `P.length + finrank ℚ W = d`,
5. `Pm * Pmᵀ` is invertible (`IsUnit (Pm * Pmᵀ)`). -/
theorem span_rows_orthogonal (d : ℕ) (L : List (List ℚ)) :
    let P := computeRatKernelBasis ((L.length, d), L)
    let Pm := matOfLists P.length d P
    let W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
    LinearIndependent ℚ (fun i : Fin P.length ↦ Pm i) ∧
    Function.Surjective Pm.mulVecLin ∧
    LinearMap.ker Pm.mulVecLin = W ∧
    P.length + Module.finrank ℚ W = d ∧
    IsUnit (Pm * Pmᵀ) := by
  set P := computeRatKernelBasis ((L.length, d), L)
  set Pm := matOfLists P.length d P
  set W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
  have hrow_eq : (fun i : Fin P.length ↦ Pm i) = fun i : Fin P.length ↦ vecOfList d P[i.val] := by
    ext i j; simp [Pm, List.getD_eq_getElem?_getD]
  have hli : LinearIndependent ℚ (fun i : Fin P.length ↦ Pm i) := by
    rw [hrow_eq]; exact linearIndependent_computeRatKernelBasis L.length d L
  have hLm_span : Submodule.span ℚ (Set.range fun i : Fin L.length ↦
      matOfLists L.length d L i) = W := by
    congr 1; ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨L[i.val], List.getElem_mem i.isLt, ?_⟩
      ext j; simp [List.getD_eq_getElem?_getD]
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      refine ⟨⟨i, hi⟩, ?_⟩
      ext j; simp [List.getD_eq_getElem?_getD, hi]
  have hP_span : Submodule.span ℚ (Set.range fun i : Fin P.length ↦ Pm i) = dotOrthogonal W := by
    rw [hrow_eq, span_computeRatKernelBasis L.length d L, ← dotOrthogonal_eq_ker_rows, hLm_span]
  have hker : LinearMap.ker Pm.mulVecLin = W := by
    rw [← dotOrthogonal_eq_ker_rows, hP_span, dotOrthogonal_dotOrthogonal]
  have hdim : P.length + Module.finrank ℚ W = d := by
    have hP_len : P.length = Module.finrank ℚ (dotOrthogonal W) := by
      rw [← hP_span, finrank_span_eq_card hli, Fintype.card_fin]
    rw [hP_len, add_comm]
    exact (finrank_add_finrank_dotOrthogonal W).trans (Fintype.card_fin d)
  have ⟨hunit, hsurj⟩ := isUnit_mul_transpose_of_linearIndependent_rows Pm hli
  exact ⟨hli, hsurj, hker, hdim, hunit⟩

end DotOrthogonal


end Matrix

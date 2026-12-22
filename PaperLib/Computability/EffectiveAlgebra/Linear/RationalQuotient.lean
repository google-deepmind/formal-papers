module

public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalKernel
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.Primrec.List
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Computability.RE

/-!
# Computable Rational Matrix Inversion, Orthogonal Quotients, and Characteristic Polynomials

Computable rational linear algebra building on list encodings, kernel certificates, and orthogonal
complement projections from `PaperLib.Computability.EffectiveAlgebra.Linear.RationalKernel`
under standard Lean axioms: computable rational matrix inversion (matching Mathlib's totalized
inverse), computable induced quotient matrix actions on `ℚ^d / W` together with rational and real
base-change specifications, computable characteristic polynomials via recursive Laplace cofactor
expansion, and concrete low-dimensional witnesses.

## Main declarations

- Computable rational matrix inversion: `Matrix.computeRatMatInv`,
  `Matrix.computable_computeRatMatInv`, `Matrix.matOfLists_computeRatMatInv`,
  `Matrix.mul_matOfLists_computeRatMatInv`.
- Induced orthogonal quotient actions: `Matrix.computeQuotientAction`,
  `Matrix.computable_computeQuotientAction`, `Matrix.computeQuotientAction_spec`,
  `Matrix.computeQuotientAction_real_spec`.
- Computable characteristic polynomials: `Matrix.computeCharpolyRat`,
  `Matrix.computable_computeCharpolyRat`, `Matrix.length_computeCharpolyRat`,
  `Matrix.getD_computeCharpolyRat_eq_coeff`.
- Concrete low-dimensional witnesses: `Matrix.concrete_rat_kernel_witness`,
  `Matrix.concrete_quotient_action_witness`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Encodable

namespace Matrix

/-! ### Private computable list-matrix primitives -/

section PrivateComputableListMatrix

private abbrev RatMat := List (List ℚ)

private def listMatEntry (M : RatMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

private def listMatMul (m n p : ℕ) (A B : RatMat) : RatMat :=
  (List.range m).map fun i ↦ (List.range p).map fun k ↦
    ((List.range n).map fun j ↦ listMatEntry A i j * listMatEntry B j k).sum

private def listMatTranspose (m n : ℕ) (A : RatMat) : RatMat :=
  (List.range n).map fun j ↦ (List.range m).map fun i ↦ listMatEntry A i j

private def listIdMat (n : ℕ) : RatMat :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ if i = j then 1 else 0

private def listZeroMat (m n : ℕ) : RatMat := List.replicate m (List.replicate n 0)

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

private lemma matOfLists_listMatTranspose (m n : ℕ) (A : RatMat) :
    matOfLists n m (listMatTranspose m n A) = (matOfLists m n A)ᵀ := by
  ext j i; simp [listMatTranspose, List.getD_eq_getElem?_getD, listMatEntry]

private lemma matOfLists_listIdMat (n : ℕ) :
    matOfLists n n (listIdMat n) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j; simp [listIdMat, List.getD_eq_getElem?_getD, Matrix.one_apply, Fin.ext_iff]

private lemma matOfLists_listZeroMat (m n : ℕ) :
    matOfLists m n (listZeroMat m n) = (0 : Matrix (Fin m) (Fin n) ℚ) := by
  ext i j; simp [listZeroMat, List.getD_eq_getElem?_getD]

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

private lemma computable_listMatTranspose_aux :
    Computable fun q : (ℕ × ℕ) × RatMat ↦ listMatTranspose q.1.1 q.1.2 q.2 := by
  have hentry : Computable₂ fun (s : ((ℕ × ℕ) × RatMat) × ℕ) (i : ℕ) ↦ listMatEntry s.1.2 i s.2 :=
    Computable₂.mk <| computable_listMatEntry
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
      Computable.snd (Computable.snd.comp Computable.fst)
  have hrow : Computable₂ fun (q : (ℕ × ℕ) × RatMat) (j : ℕ) ↦
      (List.range q.1.1).map fun i ↦ listMatEntry q.2 i j :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      hentry
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst)) hrow).of_eq fun _ ↦ rfl

private lemma computable_listMatTranspose {α : Type*} [Primcodable α] {m n : α → ℕ}
    {A : α → RatMat} (hm : Computable m) (hn : Computable n) (hA : Computable A) :
    Computable fun a ↦ listMatTranspose (m a) (n a) (A a) :=
  (computable_listMatTranspose_aux.comp ((hm.pair hn).pair hA)).of_eq fun _ ↦ rfl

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

private lemma computable_listZeroMat {α : Type*} [Primcodable α] {m n : α → ℕ}
    (hm : Computable m) (hn : Computable n) : Computable fun a ↦ listZeroMat (m a) (n a) := by
  have hrow : Computable fun q : ℕ × ℕ ↦ (List.range q.2).map fun _ ↦ (0 : ℚ) :=
    Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (Computable₂.mk (Computable.const (0 : ℚ)))
  have hmat : Computable fun q : ℕ × ℕ ↦
      (List.range q.1).map fun _ ↦ (List.range q.2).map fun _ ↦ (0 : ℚ) :=
    Computable.list_map (Primrec.list_range.to_comp.comp Computable.fst)
      (Computable₂.mk (hrow.comp Computable.fst))
  exact (hmat.comp (hm.pair hn)).of_eq fun a ↦ by
    simp [listZeroMat]


end PrivateComputableListMatrix

/-! ### Computable rational matrix inversion and induced quotient action -/

section QuotientAction

/-- Computably invert a square `m × m` list-encoded rational matrix `A`: returns a list-encoded
inverse `A⁻¹` when `matOfLists m m A` is invertible, and `listZeroMat m m` otherwise (matching
Mathlib's totalized `Matrix.inv`). -/
noncomputable def computeRatMatInv (p : ℕ × List (List ℚ)) : List (List ℚ) :=
  let (m, A) := p
  let cert := computeRatKernelCert ((m, m), A)
  if cert.1 = 0 then listMatMul m m m cert.2.1 cert.2.2.2 else listZeroMat m m

/-- `Matrix.computeRatMatInv` is a total computable function. -/
theorem computable_computeRatMatInv : Computable computeRatMatInv := by
  have hm : Computable fun p : ℕ × List (List ℚ) ↦ p.1 := Computable.fst
  have hcert := computable_computeRatKernelCert.comp ((hm.pair hm).pair Computable.snd)
  have hcond := Primrec.eq.decide.to_comp.comp (Computable.fst.comp hcert) (Computable.const 0)
  have hU := Computable.fst.comp (Computable.snd.comp hcert)
  have hW := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hcert))
  exact (Computable.cond hcond (computable_listMatMul hm hm hm hU hW)
    (computable_listZeroMat hm hm)).of_eq fun ⟨m, A⟩ ↦ by
      dsimp only [computeRatMatInv]
      by_cases h : (computeRatKernelCert ((m, m), A)).1 = 0 <;> simp [h]

/-- Decoding `Matrix.computeRatMatInv (m, A)` equals `(matOfLists m m A)⁻¹` unconditionally. -/
theorem matOfLists_computeRatMatInv (m : ℕ) (A : List (List ℚ)) :
    matOfLists m m (computeRatMatInv (m, A)) = (matOfLists m m A)⁻¹ := by
  classical
  have hcert := computeRatKernelCert_spec ((m, m), A)
  rcases heq : computeRatKernelCert ((m, m), A) with ⟨r, U, V, W⟩
  rw [heq] at hcert
  have hspec := isRatKernelCert_spec hcert
  rcases (isRatKernelCert_iff m m A r U V W).mp hcert with ⟨_, _, _, hleft⟩
  set Am := matOfLists m m A
  by_cases hr0 : r = 0
  · subst hr0
    simp only [computeRatMatInv, heq, ↓reduceIte, matOfLists_listMatMul]
    have hU₂ : (Matrix.of fun (i : Fin m) (j : Fin (m - 0)) ↦
        matOfLists m m U i ⟨0 + j.val, by omega⟩) = matOfLists m m U := by
      ext i j; simp
    rw [hU₂] at hleft
    have hAmUW : (Am * matOfLists m m U) * matOfLists m m W = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mpr hleft
    rw [Matrix.mul_assoc] at hAmUW
    exact (Matrix.inv_eq_right_inv hAmUW).symm
  · simp only [computeRatMatInv, heq, hr0, ↓reduceIte, matOfLists_listZeroMat]
    have hnot_unit : ¬ IsUnit Am.det := fun hdet ↦ by
      have hinj : Function.Injective Am.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Am).mpr hdet)
      have h0 : Module.finrank ℚ (LinearMap.ker Am.mulVecLin) = 0 := by
        rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
      exact hr0 (hspec.2.2.symm.trans h0)
    exact (Matrix.nonsing_inv_apply_not_isUnit Am hnot_unit).symm

/-- For an invertible `m × m` rational matrix `A`, multiplying by `computeRatMatInv (m, A)` yields
the identity matrix. -/
theorem mul_matOfLists_computeRatMatInv {m : ℕ} {A : List (List ℚ)}
    (hunit : IsUnit (matOfLists m m A)) :
    matOfLists m m A * matOfLists m m (computeRatMatInv (m, A)) = 1 := by
  rw [matOfLists_computeRatMatInv]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private abbrev QuotInput := ℕ × List (List ℚ) × List (List (List ℚ))

/-- Computably compute an orthogonal quotient projection `P` for `W = span_ℚ(L) ≤ ℚ^d` of
codimension `d' = d - dim(W)`, together with the induced quotient action matrices
`B_j = (P * A_j * Pᵀ) * (P * Pᵀ)⁻¹` for a list of `d × d` rational matrices `As`. -/
noncomputable def computeQuotientAction (q : ℕ × List (List ℚ) × List (List (List ℚ))) :
    ℕ × List (List ℚ) × List (List (List ℚ)) :=
  let (d, L, As) := q
  let P := computeRatKernelBasis ((L.length, d), L)
  let d' := P.length
  let Pt := listMatTranspose d' d P
  let gramInv := computeRatMatInv (d', listMatMul d' d d' P Pt)
  let Bs := As.map fun A ↦ listMatMul d' d' d' (listMatMul d' d d' (listMatMul d' d d P A) Pt)
    gramInv
  (d', P, Bs)

/-- `Matrix.computeQuotientAction` is a total computable function. -/
theorem computable_computeQuotientAction : Computable computeQuotientAction := by
  have hd : Computable fun q : QuotInput ↦ q.1 := Computable.fst
  have hL : Computable fun q : QuotInput ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hAs : Computable fun q : QuotInput ↦ q.2.2 := Computable.snd.comp Computable.snd
  have hP := computable_computeRatKernelBasis.comp
    (((Computable.list_length.comp hL).pair hd).pair hL)
  have hd' := Computable.list_length.comp hP
  have hPt := computable_listMatTranspose hd' hd hP
  have hgramInv :=
    computable_computeRatMatInv.comp (hd'.pair (computable_listMatMul hd' hd hd' hP hPt))
  have hmap : Computable₂ fun (q : QuotInput) (A : List (List ℚ)) ↦
      let P := computeRatKernelBasis ((q.2.1.length, q.1), q.2.1)
      let d' := P.length
      let Pt := listMatTranspose d' q.1 P
      let gramInv := computeRatMatInv (d', listMatMul d' q.1 d' P Pt)
      listMatMul d' d' d' (listMatMul d' q.1 d' (listMatMul d' q.1 q.1 P A) Pt) gramInv :=
    Computable₂.mk <|
      computable_listMatMul (hd'.comp Computable.fst) (hd'.comp Computable.fst)
        (hd'.comp Computable.fst)
        (computable_listMatMul (hd'.comp Computable.fst) (hd.comp Computable.fst)
          (hd'.comp Computable.fst)
          (computable_listMatMul (hd'.comp Computable.fst) (hd.comp Computable.fst)
            (hd.comp Computable.fst) (hP.comp Computable.fst) Computable.snd)
          (hPt.comp Computable.fst))
        (hgramInv.comp Computable.fst)
  exact (hd'.pair (hP.pair (Computable.list_map hAs hmap))).of_eq fun _ ↦ rfl

/-- Rational specification of `Matrix.computeQuotientAction`: for `(d', P, Bs) =
computeQuotientAction (d, L, As)` and `W = span_ℚ (vecOfList d '' {v | v ∈ L})`, `Pm = matOfLists
d' d P` has linearly independent rows, surjective `mulVecLin`, kernel `W`, `d' + finrank ℚ W = d`,
`IsUnit (Pm * Pmᵀ)`, `Bs.length = As.length`, and whenever `A_j` preserves `W` we have
`Pm * A_j = B_j * Pm`. -/
theorem computeQuotientAction_spec (d : ℕ) (L : List (List ℚ)) (As : List (List (List ℚ))) :
    let res := computeQuotientAction (d, L, As)
    let d' := res.1
    let P := res.2.1
    let Bs := res.2.2
    let Pm := matOfLists d' d P
    let W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
    P.length = d' ∧
    Bs.length = As.length ∧
    LinearIndependent ℚ (fun i : Fin d' ↦ Pm i) ∧
    Function.Surjective Pm.mulVecLin ∧
    LinearMap.ker Pm.mulVecLin = W ∧
    d' + Module.finrank ℚ W = d ∧
    IsUnit (Pm * Pmᵀ) ∧
    (∀ j : Fin As.length,
      let Am := matOfLists d d As[j.val]
      let Bm := matOfLists d' d' (Bs.getD j.val [])
      (∀ w ∈ W, Am.mulVec w ∈ W) → Pm * Am = Bm * Pm) := by
  dsimp only [computeQuotientAction]
  set P := computeRatKernelBasis ((L.length, d), L)
  set d' := P.length
  set Pm := matOfLists d' d P
  set W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
  obtain ⟨hli, hsurj, hker, hdim, hunit⟩ := span_rows_orthogonal d L
  change LinearMap.ker Pm.mulVecLin = W at hker
  refine ⟨rfl, by simp, hli, hsurj, hker, hdim, hunit, fun j hinv ↦ ?_⟩
  set Am := matOfLists d d As[j.val]
  have hBm : matOfLists d' d' ((As.map fun A ↦
      listMatMul d' d' d' (listMatMul d' d d' (listMatMul d' d d P A) (listMatTranspose d' d P))
        (computeRatMatInv (d', listMatMul d' d d' P (listMatTranspose d' d P)))).getD j.val []) =
      Pm * Am * Pmᵀ * (Pm * Pmᵀ)⁻¹ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem j.isLt,
      Option.map_some, Option.getD_some, matOfLists_listMatMul, matOfLists_listMatMul,
      matOfLists_listMatMul, matOfLists_listMatTranspose, matOfLists_computeRatMatInv,
      matOfLists_listMatMul, matOfLists_listMatTranspose]
  rw [hBm]
  have hPPt : (Pm * Pmᵀ) * (Pm * Pmᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  let Q : Matrix (Fin d) (Fin d) ℚ := Pmᵀ * (Pm * Pmᵀ)⁻¹ * Pm
  have hPQ : Pm * Q = Pm := by
    calc Pm * Q = ((Pm * Pmᵀ) * (Pm * Pmᵀ)⁻¹) * Pm := by simp [Q, Matrix.mul_assoc]
      _ = (1 : Matrix (Fin d') (Fin d') ℚ) * Pm := by rw [hPPt]
      _ = Pm := Matrix.one_mul Pm
  have hP_sub : Pm * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPQ, sub_self]
  have hcol_W : ∀ x : Fin d → ℚ, ((1 - Q).mulVec x) ∈ W := fun x ↦ by
    rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP_sub,
      Matrix.zero_mulVec]
  have hPA_sub : Pm * (Am * (1 - Q)) = 0 := by
    ext r c
    have hmem : Am.mulVec ((1 - Q).mulVec (Pi.single c 1)) ∈ W := hinv _ (hcol_W _)
    rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc] at hmem
    have hcol :
        (((Pm * (Am * (1 - Q)) : Matrix (Fin d') (Fin d) ℚ)).mulVec (Pi.single c 1)) r =
          ((Pm * (Am * (1 - Q)) : Matrix (Fin d') (Fin d) ℚ)) r c := by
      simp [Matrix.mulVec_single]
    rw [← hcol]
    exact congrFun hmem r
  calc Pm * Am = Pm * (Am * Q + Am * (1 - Q)) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = Pm * (Am * Q) + Pm * (Am * (1 - Q)) := Matrix.mul_add _ _ _
    _ = Pm * (Am * Q) := by rw [hPA_sub, add_zero]
    _ = Pm * Am * Pmᵀ * (Pm * Pmᵀ)⁻¹ * Pm := by simp [Q, Matrix.mul_assoc]

/-- Real base-change specification of `Matrix.computeQuotientAction`: casting `Pm = matOfLists d' d
P` to `Pℝ := Pm.map (algebraMap ℚ ℝ)`,
1. `Pℝ * Pℝᵀ` is invertible over `ℝ`,
2. `Pℝ.mulVecLin` is surjective onto `Fin d' → ℝ`,
3. `ker Pℝ.mulVecLin = span_ℝ (ratToRealVec '' (vecOfList d '' {v | v ∈ L}))`,
4. for every `A_j` preserving `W = span_ℚ (vecOfList d '' {v | v ∈ L})`,
   `Pℝ * A_jℝ = B_jℝ * Pℝ`. -/
theorem computeQuotientAction_real_spec (d : ℕ) (L : List (List ℚ)) (As : List (List (List ℚ))) :
    let res := computeQuotientAction (d, L, As)
    let d' := res.1
    let P := res.2.1
    let Bs := res.2.2
    let Pm := matOfLists d' d P
    let Pℝ : Matrix (Fin d') (Fin d) ℝ := Pm.map (algebraMap ℚ ℝ)
    let W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
    let Wℝ : Submodule ℝ (Fin d → ℝ) :=
      Submodule.span ℝ (ratToRealVec '' (vecOfList d '' {v | v ∈ L}))
    IsUnit (Pℝ * Pℝᵀ) ∧
    Function.Surjective Pℝ.mulVecLin ∧
    LinearMap.ker Pℝ.mulVecLin = Wℝ ∧
    (∀ j : Fin As.length,
      let Am := matOfLists d d As[j.val]
      let Bm := matOfLists d' d' (Bs.getD j.val [])
      (∀ w ∈ W, Am.mulVec w ∈ W) →
        Pℝ * Am.map (algebraMap ℚ ℝ) = Bm.map (algebraMap ℚ ℝ) * Pℝ) := by
  have hspec := computeQuotientAction_spec d L As
  dsimp only at hspec ⊢
  set res := computeQuotientAction (d, L, As)
  set d' := res.1
  set P := res.2.1
  set Bs := res.2.2
  set Pm := matOfLists d' d P
  set Pℝ : Matrix (Fin d') (Fin d) ℝ := Pm.map (algebraMap ℚ ℝ)
  set W := Submodule.span ℚ (vecOfList d '' {v | v ∈ L})
  set Wℝ : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ (ratToRealVec '' (vecOfList d '' {v | v ∈ L}))
  rcases hspec with ⟨_, _, _, _, hker, hdim, hunit, hinter⟩
  have hgram_eq : Pℝ * Pℝᵀ = (Pm * Pmᵀ).map (algebraMap ℚ ℝ) := by
    rw [Matrix.map_mul, Matrix.transpose_map]
  have hunitℝ : IsUnit (Pℝ * Pℝᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hgram_eq,
      show ((Pm * Pmᵀ).map (algebraMap ℚ ℝ)) = (algebraMap ℚ ℝ).mapMatrix (Pm * Pmᵀ) from rfl,
      ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).map (algebraMap ℚ ℝ)
  have hsurjℝ : Function.Surjective Pℝ.mulVecLin := fun y ↦ by
    refine ⟨Pℝᵀ.mulVec ((Pℝ * Pℝᵀ)⁻¹.mulVec y), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitℝ), Matrix.one_mulVec]
  have hWℝ_le : Wℝ ≤ LinearMap.ker Pℝ.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, ratToRealVec_mulVec]
    have hw : vecOfList d v ∈ LinearMap.ker Pm.mulVecLin := by
      rw [hker]; exact Submodule.subset_span ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    rw [hw]; ext i; simp
  let m : ℕ := Module.finrank ℚ W
  let bW : Module.Basis (Fin m) ℚ W := Module.finBasis ℚ W
  have hWℝ_dim_ge : m ≤ Module.finrank ℝ Wℝ := by
    have hb_mem : ∀ k : Fin m, ratToRealVec (bW k : Fin d → ℚ) ∈ Wℝ := by
      have hall : ∀ w ∈ W, ratToRealVec w ∈ Wℝ := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
        | zero =>
          rw [show ratToRealVec (0 : Fin d → ℚ) = 0 from by ext i; simp]
          exact Wℝ.zero_mem
        | add x y _ _ hx hy =>
          rw [show ratToRealVec (x + y) = ratToRealVec x + ratToRealVec y from by ext i; simp]
          exact Wℝ.add_mem hx hy
        | smul c x _ hx =>
          rw [show ratToRealVec (c • x) = (c : ℝ) • ratToRealVec x from by ext i; simp]
          exact Wℝ.smul_mem (c : ℝ) hx
      exact fun k ↦ hall _ (bW k).property
    let M : Matrix (Fin m) (Fin d) ℚ := Matrix.of fun i j ↦ (bW i : Fin d → ℚ) j
    have hM_li : LinearIndependent ℚ (fun i : Fin m ↦ M i) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      have hc' : ∑ i : Fin m, c i • bW i = 0 := by
        apply Subtype.ext; ext j
        simpa [M, Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrFun hc j
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent c hc'
    have hM_unit := (isUnit_mul_transpose_of_linearIndependent_rows M hM_li).1
    let Mℝ : Matrix (Fin m) (Fin d) ℝ := M.map (algebraMap ℚ ℝ)
    have hMℝ_unit : IsUnit (Mℝ * Mℝᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.transpose_map, ← Matrix.map_mul,
        show ((M * Mᵀ).map (algebraMap ℚ ℝ)) = (algebraMap ℚ ℝ).mapMatrix (M * Mᵀ) from rfl,
        ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit).map (algebraMap ℚ ℝ)
    have hMℝ_li : LinearIndependent ℝ (fun i : Fin m ↦ ratToRealVec (bW i : Fin d → ℚ)) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      have hMTc : Mℝᵀ.mulVec c = 0 := by
        ext j
        simpa [Mℝ, M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using congrFun hc j
      have hgram : (Mℝ * Mℝᵀ).mulVec c = (Mℝ * Mℝᵀ).mulVec 0 := by
        rw [← Matrix.mulVec_mulVec, hMTc, Matrix.mulVec_zero, Matrix.mulVec_zero]
      exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hMℝ_unit hgram)
    have hspan_le : Submodule.span ℝ (Set.range fun i : Fin m ↦ ratToRealVec (bW i : Fin d → ℚ)) ≤
        Wℝ := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hb_mem i
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦
            ratToRealVec (bW i : Fin d → ℚ))) := (finrank_span_eq_card hMℝ_li).symm
      _ ≤ Module.finrank ℝ Wℝ := Submodule.finrank_mono hspan_le
  have hkerℝ_dim : Module.finrank ℝ (LinearMap.ker Pℝ.mulVecLin) = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Pℝ.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurjℝ, finrank_top, Module.finrank_fin_fun ℝ,
      Module.finrank_fin_fun ℝ] at hrn
    omega
  have hkerℝ : LinearMap.ker Pℝ.mulVecLin = Wℝ := by
    have hle_dim := Submodule.finrank_mono hWℝ_le
    exact (Submodule.eq_of_le_of_finrank_eq hWℝ_le (by omega)).symm
  refine ⟨hunitℝ, hsurjℝ, hkerℝ, fun j hinv ↦ ?_⟩
  simpa [Pℝ, Matrix.map_mul] using congrArg (fun M ↦ M.map (algebraMap ℚ ℝ)) (hinter j hinv)

end QuotientAction

/-! ### Computable rational characteristic polynomial via Laplace cofactor expansion -/

section CharpolyRat

private abbrev RatPoly := List ℚ

private abbrev RatPolyMat := List (List RatPoly)

private noncomputable def polyOfList : RatPoly → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

private lemma coeff_polyOfList (p : RatPoly) (j : ℕ) :
    (polyOfList p).coeff j = p.getD j 0 := by
  induction p generalizing j with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases j with
    | zero => simp [polyOfList]
    | succ j => simp [polyOfList, ih]

private def altSign (j : ℕ) : ℚ := j.rec 1 (fun _ x ↦ -x)

private lemma altSign_eq (j : ℕ) : altSign j = (-1 : ℚ) ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change -altSign j = (-1 : ℚ) ^ (j + 1)
    rw [ih, pow_succ]
    ring

private def polyScale (s : ℚ) (p : RatPoly) : RatPoly :=
  p.map fun c ↦ s * c

private lemma polyOfList_polyScale (s : ℚ) (p : RatPoly) :
    polyOfList (polyScale s p) = Polynomial.C s * polyOfList p := by
  ext j
  rw [coeff_polyOfList, Polynomial.coeff_C_mul, coeff_polyOfList]
  simp only [polyScale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[j]? <;> simp

private def polyMul (p q : RatPoly) : RatPoly :=
  (List.range (p.length + q.length)).map fun k ↦
    ((List.range (k + 1)).map fun i ↦ p.getD i 0 * q.getD (k - i) 0).sum

private lemma polyOfList_polyMul (p q : RatPoly) :
    polyOfList (polyMul p q) = polyOfList p * polyOfList q := by
  ext k
  rw [coeff_polyOfList, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (polyOfList p).coeff i * (polyOfList q).coeff j)]
  simp_rw [coeff_polyOfList]
  by_cases hk : k < p.length + q.length
  · simp only [polyMul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, list_sum_map_range]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ p[i]?.getD 0 * q[k - i]?.getD 0) (k + 1)
  · have hnone : (polyMul p q)[k]? = none := List.getElem?_eq_none (by simp [polyMul]; omega)
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hip : i < p.length
    · have hq : q.length ≤ k - i := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq, Option.getD_none, mul_zero]
    · have hp : p.length ≤ i := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, Option.getD_none, zero_mul]

private def polyMatEntry (M : RatPolyMat) (i j : ℕ) : RatPoly :=
  (M.getD i []).getD j []

private noncomputable def polyMatOfLists (m n : ℕ) (M : RatPolyMat) :
    Matrix (Fin m) (Fin n) (Polynomial ℚ) :=
  Matrix.of fun i j ↦ polyOfList (polyMatEntry M i.val j.val)

private def charmatrixList (d : ℕ) (A : RatMat) : RatPolyMat :=
  (List.range d).map fun i ↦ (List.range d).map fun j ↦
    if i = j then [-listMatEntry A i j, 1] else [-listMatEntry A i j]

private lemma polyMatOfLists_charmatrixList (d : ℕ) (A : RatMat) :
    polyMatOfLists d d (charmatrixList d A) = (matOfLists d d A).charmatrix := by
  ext i j
  simp only [polyMatOfLists, Matrix.of_apply, polyMatEntry, charmatrixList,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Matrix.charmatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, polyOfList, map_neg, map_one, mul_zero, add_zero, mul_one,
      listMatEntry, matOfLists_apply, Matrix.diagonal_apply_eq]
    ring
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hij, hval, polyOfList, listMatEntry]

private def submatrixRowZero (m : ℕ) (N : RatPolyMat) (j : ℕ) : RatPolyMat :=
  (List.range m).map fun r ↦ (List.range m).map fun c ↦
    polyMatEntry N (r + 1) (if c < j then c else c + 1)

private lemma polyMatOfLists_submatrixRowZero (m : ℕ) (N : RatPolyMat) (j : Fin (m + 1)) :
    polyMatOfLists m m (submatrixRowZero m N j.val) =
      (polyMatOfLists (m + 1) (m + 1) N).submatrix Fin.succ j.succAbove := by
  ext r c
  simp only [polyMatOfLists, Matrix.of_apply, Matrix.submatrix_apply, polyMatEntry,
    submatrixRowZero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.isLt,
    List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Fin.val_succ]
  congr 2
  split_ifs with h
  · have hc : c.castSucc < j := h
    rw [Fin.succAbove_of_castSucc_lt _ _ hc]; rfl
  · have hc : j ≤ c.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc _ _ hc]; rfl

private def expandLayer (m : ℕ) (state : List (RatPoly × RatPolyMat)) :
    List (RatPoly × RatPolyMat) :=
  (state.map fun term ↦ (List.range (m + 1)).map fun j ↦
    (polyMul term.1 (polyScale (altSign j) (polyMatEntry term.2 0 j)),
      submatrixRowZero m term.2 j)).flatten

private noncomputable def evalState (m : ℕ) (state : List (RatPoly × RatPolyMat)) : Polynomial ℚ :=
  (state.map fun term ↦ polyOfList term.1 * (polyMatOfLists m m term.2).det).sum

private lemma evalState_expandLayer (m : ℕ) (state : List (RatPoly × RatPolyMat)) :
    evalState m (expandLayer m state) = evalState (m + 1) state := by
  induction state with
  | nil => simp [evalState, expandLayer]
  | cons term rest ih =>
    simp only [evalState, expandLayer, List.map_cons, List.flatten_cons, List.map_append,
      List.sum_append, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    rw [List.map_map, list_sum_map_range, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    rw [polyMatOfLists_submatrixRowZero]
    simp only [polyOfList_polyMul, polyOfList_polyScale, altSign_eq, map_pow, map_neg, map_one,
      polyMatOfLists, Matrix.of_apply, Fin.val_zero]
    ring

private def expandState (d : ℕ) (A : RatMat) : ℕ → List (RatPoly × RatPolyMat)
  | 0 => [([1], charmatrixList d A)]
  | s + 1 => expandLayer (d - (s + 1)) (expandState d A s)

private lemma evalState_expandState (d : ℕ) (A : RatMat) (s : ℕ) (hs : s ≤ d) :
    evalState (d - s) (expandState d A s) = (matOfLists d d A).charpoly := by
  induction s with
  | zero =>
    simp [expandState, evalState, polyOfList, polyMatOfLists_charmatrixList, Matrix.charpoly]
  | succ s ih =>
    have hsd : d - s = (d - (s + 1)) + 1 := by omega
    rw [expandState, evalState_expandLayer, ← hsd]
    exact ih (Nat.le_of_succ_le hs)

private lemma sum_polyOfList_expandState (d : ℕ) (A : RatMat) :
    ((expandState d A d).map fun term ↦ polyOfList term.1).sum = (matOfLists d d A).charpoly := by
  have h := evalState_expandState d A d le_rfl
  rw [Nat.sub_self] at h
  simpa [evalState] using h

private lemma computable_altSign : Computable altSign := by
  have hstep : Computable₂ fun (_ : ℕ) (ih : ℕ × ℚ) ↦ -ih.2 := by
    have hv : Computable fun x : ℕ × (ℕ × ℚ) ↦ x.2.2 := Computable.snd.comp Computable.snd
    exact Computable₂.mk hv.neg
  refine (Computable.nat_rec Computable.id (Computable.const (1 : ℚ)) hstep).of_eq fun j ↦ ?_
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (- ·) ih

private lemma computable_polyScale : Computable₂ polyScale := by
  have hmul : Computable₂ fun (q : ℚ × RatPoly) (c : ℚ) ↦ q.1 * c := by
    have hs : Computable fun x : (ℚ × RatPoly) × ℚ ↦ x.1.1 := Computable.fst.comp Computable.fst
    exact Computable₂.mk <| hs.mul Computable.snd
  exact Computable₂.mk <| (Computable.list_map Computable.snd hmul).of_eq fun _ ↦ rfl

private lemma computable_polyMul : Computable₂ polyMul := by
  have hterm : Computable₂ fun (s : (RatPoly × RatPoly) × ℕ) (i : ℕ) ↦
      s.1.1.getD i 0 * s.1.2.getD (s.2 - i) 0 := by
    have hp : Computable fun x : ((RatPoly × RatPoly) × ℕ) × ℕ ↦ x.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hq : Computable fun x : ((RatPoly × RatPoly) × ℕ) × ℕ ↦ x.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hk : Computable fun x : ((RatPoly × RatPoly) × ℕ) × ℕ ↦ x.1.2 :=
      Computable.snd.comp Computable.fst
    have hsub : Computable fun x : ((RatPoly × RatPoly) × ℕ) × ℕ ↦ x.1.2 - x.2 :=
      Primrec.nat_sub.to_comp.comp hk Computable.snd
    exact Computable₂.mk <|
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp hp Computable.snd).mul
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp hq hsub)
  have hcoeff : Computable₂ fun (pq : RatPoly × RatPoly) (k : ℕ) ↦
      ((List.range (k + 1)).map fun i ↦ pq.1.getD i 0 * pq.2.getD (k - i) 0).sum :=
    Computable₂.mk <| Computable.list_sum <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.snd)) hterm
  have hlen : Computable fun pq : RatPoly × RatPoly ↦ pq.1.length + pq.2.length :=
    Primrec.nat_add.to_comp.comp
      (Computable.list_length.comp Computable.fst)
      (Computable.list_length.comp Computable.snd)
  exact Computable₂.mk <|
    (Computable.list_map (Primrec.list_range.to_comp.comp hlen) hcoeff).of_eq fun _ ↦ rfl

private lemma computable_polyMatEntry {α : Type*} [Primcodable α] {M : α → RatPolyMat}
    {i j : α → ℕ} (hM : Computable M) (hi : Computable i) (hj : Computable j) :
    Computable fun a ↦ polyMatEntry (M a) (i a) (j a) :=
  (Primrec.list_getD ([] : RatPoly)).to_comp.comp
    ((Primrec.list_getD ([] : List RatPoly)).to_comp.comp hM hi) hj

private lemma computable_charmatrixList : Computable₂ charmatrixList := by
  have hentry : Computable₂ fun (s : (ℕ × RatMat) × ℕ) (j : ℕ) ↦
      if s.2 = j then [-listMatEntry s.1.2 s.2 j, (1 : ℚ)] else [-listMatEntry s.1.2 s.2 j] := by
    have hA : Computable fun x : ((ℕ × RatMat) × ℕ) × ℕ ↦ x.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hi : Computable fun x : ((ℕ × RatMat) × ℕ) × ℕ ↦ x.1.2 :=
      Computable.snd.comp Computable.fst
    have hneg : Computable fun x : ((ℕ × RatMat) × ℕ) × ℕ ↦ -listMatEntry x.1.1.2 x.1.2 x.2 :=
      (computable_listMatEntry hA hi Computable.snd).neg
    have hdiag : Computable fun x : ((ℕ × RatMat) × ℕ) × ℕ ↦
        [-listMatEntry x.1.1.2 x.1.2 x.2, (1 : ℚ)] :=
      Computable.list_cons.comp hneg (Computable.const ([1] : RatPoly))
    have hoff : Computable fun x : ((ℕ × RatMat) × ℕ) × ℕ ↦ [-listMatEntry x.1.1.2 x.1.2 x.2] :=
      Computable.list_cons.comp hneg (Computable.const ([] : RatPoly))
    exact Computable₂.mk <|
      (Computable.cond (Primrec.eq.decide.to_comp.comp hi Computable.snd) hdiag hoff).of_eq
        fun ⟨⟨⟨_, _⟩, i⟩, j⟩ ↦ by by_cases h : i = j <;> simp [h]
  have hrow : Computable₂ fun (q : ℕ × RatMat) (i : ℕ) ↦
      (List.range q.1).map fun j ↦
        if i = j then [-listMatEntry q.2 i j, (1 : ℚ)] else [-listMatEntry q.2 i j] :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hentry
  exact Computable₂.mk <|
    (Computable.list_map (Primrec.list_range.to_comp.comp Computable.fst) hrow).of_eq fun _ ↦ rfl

private lemma computable_submatrixRowZero :
    Computable fun q : (ℕ × RatPolyMat) × ℕ ↦ submatrixRowZero q.1.1 q.1.2 q.2 := by
  have hentry : Computable₂ fun (s : ((ℕ × RatPolyMat) × ℕ) × ℕ) (c : ℕ) ↦
      polyMatEntry s.1.1.2 (s.2 + 1) (if c < s.1.2 then c else c + 1) := by
    have hN : Computable fun x : (((ℕ × RatPolyMat) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hj : Computable fun x : (((ℕ × RatPolyMat) × ℕ) × ℕ) × ℕ ↦ x.1.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hr : Computable fun x : (((ℕ × RatPolyMat) × ℕ) × ℕ) × ℕ ↦ x.1.2 + 1 :=
      Computable.succ.comp (Computable.snd.comp Computable.fst)
    have hcol : Computable fun x : (((ℕ × RatPolyMat) × ℕ) × ℕ) × ℕ ↦
        if x.2 < x.1.1.2 then x.2 else x.2 + 1 :=
      (Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.snd hj)
        Computable.snd (Computable.succ.comp Computable.snd)).of_eq
        fun ⟨⟨⟨⟨_, _⟩, j⟩, _⟩, c⟩ ↦ by by_cases h : c < j <;> simp [h]
    exact Computable₂.mk <| computable_polyMatEntry hN hr hcol
  have hrow : Computable₂ fun (q : (ℕ × RatPolyMat) × ℕ) (r : ℕ) ↦
      (List.range q.1.1).map fun c ↦
        polyMatEntry q.1.2 (r + 1) (if c < q.2 then c else c + 1) :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      hentry
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hrow).of_eq fun _ ↦ rfl

private lemma computable_expandLayer : Computable₂ expandLayer := by
  have hpair : Computable₂ fun (s : (ℕ × List (RatPoly × RatPolyMat)) × (RatPoly × RatPolyMat))
      (j : ℕ) ↦
      (polyMul s.2.1 (polyScale (altSign j) (polyMatEntry s.2.2 0 j)),
        submatrixRowZero s.1.1 s.2.2 j) := by
    have hm : Computable fun x :
        ((ℕ × List (RatPoly × RatPolyMat)) × (RatPoly × RatPolyMat)) × ℕ ↦ x.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hc : Computable fun x :
        ((ℕ × List (RatPoly × RatPolyMat)) × (RatPoly × RatPolyMat)) × ℕ ↦ x.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hN : Computable fun x :
        ((ℕ × List (RatPoly × RatPolyMat)) × (RatPoly × RatPolyMat)) × ℕ ↦ x.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have hj : Computable fun x :
        ((ℕ × List (RatPoly × RatPolyMat)) × (RatPoly × RatPolyMat)) × ℕ ↦ x.2 :=
      Computable.snd
    have hsign := computable_altSign.comp hj
    have hent := computable_polyMatEntry hN (Computable.const 0) hj
    have hscaled := computable_polyScale.comp hsign hent
    have hmul := computable_polyMul.comp hc hscaled
    have hsub := computable_submatrixRowZero.comp ((hm.pair hN).pair hj)
    exact Computable₂.mk <| hmul.pair hsub
  have houter : Computable₂ fun (q : ℕ × List (RatPoly × RatPolyMat))
      (term : RatPoly × RatPolyMat) ↦
      (List.range (q.1 + 1)).map fun j ↦
        (polyMul term.1 (polyScale (altSign j) (polyMatEntry term.2 0 j)),
          submatrixRowZero q.1 term.2 j) :=
    Computable₂.mk <| Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.succ.comp (Computable.fst.comp Computable.fst)))
      hpair
  exact Computable₂.mk <|
    (Primrec.list_flatten.to_comp.comp (Computable.list_map Computable.snd houter)).of_eq
      fun _ ↦ rfl

private lemma computable_expandState :
    Computable fun p : (ℕ × RatMat) × ℕ ↦ expandState p.1.1 p.1.2 p.2 := by
  have hinit : Computable fun p : (ℕ × RatMat) × ℕ ↦
      [(([1] : RatPoly), charmatrixList p.1.1 p.1.2)] :=
    Computable.list_cons.comp
      ((Computable.const ([1] : RatPoly)).pair
        (computable_charmatrixList.comp (Computable.fst.comp Computable.fst)
          (Computable.snd.comp Computable.fst)))
      (Computable.const ([] : List (RatPoly × RatPolyMat)))
  have hstep : Computable₂ fun (p : (ℕ × RatMat) × ℕ)
      (ih : ℕ × List (RatPoly × RatPolyMat)) ↦
      expandLayer (p.1.1 - (ih.1 + 1)) ih.2 := by
    have hd : Computable fun x : ((ℕ × RatMat) × ℕ) × (ℕ × List (RatPoly × RatPolyMat)) ↦
        x.1.1.1 := Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hs : Computable fun x : ((ℕ × RatMat) × ℕ) × (ℕ × List (RatPoly × RatPolyMat)) ↦
        x.2.1 + 1 := Computable.succ.comp (Computable.fst.comp Computable.snd)
    have hm : Computable fun x : ((ℕ × RatMat) × ℕ) × (ℕ × List (RatPoly × RatPolyMat)) ↦
        x.1.1.1 - (x.2.1 + 1) := Primrec.nat_sub.to_comp.comp hd hs
    have hst : Computable fun x : ((ℕ × RatMat) × ℕ) × (ℕ × List (RatPoly × RatPolyMat)) ↦
        x.2.2 := Computable.snd.comp Computable.snd
    exact Computable₂.mk <| computable_expandLayer.comp hm hst
  refine (Computable.nat_rec Computable.snd hinit hstep).of_eq fun ⟨⟨d, A⟩, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ s ih =>
    dsimp only [expandState]
    rw [ih]

/-- Computably return the list `[c_0, c_1, ..., c_d]` of coefficients of the characteristic
polynomial `det(X I - A)` of a `d × d` rational matrix `A`, via recursive Laplace cofactor
expansion along row 0. -/
def computeCharpolyRat (p : ℕ × List (List ℚ)) : List ℚ :=
  let state := expandState p.1 p.2 p.1
  (List.range (p.1 + 1)).map fun j ↦ (state.map fun term ↦ term.1.getD j 0).sum

/-- `Matrix.computeCharpolyRat` is a total computable function. -/
theorem computable_computeCharpolyRat : Computable computeCharpolyRat := by
  have hstate : Computable fun p : ℕ × RatMat ↦ expandState p.1 p.2 p.1 :=
    computable_expandState.comp (Computable.id.pair Computable.fst)
  have hentry : Computable₂ fun (q : (ℕ × RatMat) × ℕ) (term : RatPoly × RatPolyMat) ↦
      term.1.getD q.2 0 :=
    Computable₂.mk <| (Primrec.list_getD (0 : ℚ)).to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)
  have hcoeff : Computable₂ fun (p : ℕ × RatMat) (j : ℕ) ↦
      ((expandState p.1 p.2 p.1).map fun term ↦ term.1.getD j 0).sum :=
    Computable₂.mk <| Computable.list_sum <|
      Computable.list_map (hstate.comp Computable.fst) hentry
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.fst)) hcoeff).of_eq
    fun _ ↦ rfl

/-- `Matrix.computeCharpolyRat (d, A)` returns a list of length `d + 1`. -/
@[simp] theorem length_computeCharpolyRat (d : ℕ) (A : List (List ℚ)) :
    (computeCharpolyRat (d, A)).length = d + 1 := by
  simp [computeCharpolyRat]

/-- For every `j : ℕ`, `(computeCharpolyRat (d, A)).getD j 0` equals
`(matOfLists d d A).charpoly.coeff j`. -/
theorem getD_computeCharpolyRat_eq_coeff (d : ℕ) (A : List (List ℚ)) (j : ℕ) :
    (computeCharpolyRat (d, A)).getD j 0 = (matOfLists d d A).charpoly.coeff j := by
  by_cases hj : j ≤ d
  · have hlt : j < d + 1 := Nat.lt_succ_of_le hj
    simp only [computeCharpolyRat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some]
    rw [← sum_polyOfList_expandState d A]
    induction expandState d A d with
    | nil => simp
    | cons term rest ih => simp [coeff_polyOfList, ih]
  · have hdeg : (matOfLists d d A).charpoly.natDegree < j := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_computeCharpolyRat]; omega), Option.getD_none]

end CharpolyRat

/-! ### Concrete low-dimensional rational witnesses -/

section ConcreteWitnesses

/-- Concrete `2 × 3` rational kernel witness: for `M = [[1, 0, -1], [0, 1, -2]]`, the vector
`[1, 2, 1]` spans the 1-dimensional kernel, verified both by an explicit `Matrix.IsRatKernelCert`
and via `Matrix.computeRatKernelBasis`. -/
theorem concrete_rat_kernel_witness :
    let M : List (List ℚ) := [[1, 0, -1], [0, 1, -2]]
    let U : List (List ℚ) := [[1, 1, 0], [2, 0, 1], [1, 0, 0]]
    let V : List (List ℚ) := [[0, 0, 1], [1, 0, -1], [0, 1, -2]]
    let W : List (List ℚ) := [[1, 0], [0, 1]]
    IsRatKernelCert 2 3 M (1, U, V, W) ∧
    (computeRatKernelBasis ((2, 3), M)).length = 1 ∧
    Submodule.span ℚ (vecOfList 3 '' {v | v ∈ computeRatKernelBasis ((2, 3), M)}) =
      Submodule.span ℚ {![(1 : ℚ), 2, 1]} := by
  dsimp only
  let M : List (List ℚ) := [[1, 0, -1], [0, 1, -2]]
  let U : List (List ℚ) := [[1, 1, 0], [2, 0, 1], [1, 0, 0]]
  let V : List (List ℚ) := [[0, 0, 1], [1, 0, -1], [0, 1, -2]]
  let W : List (List ℚ) := [[1, 0], [0, 1]]
  have hcert : IsRatKernelCert 2 3 M (1, U, V, W) := by
    rw [isRatKernelCert_iff]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
    · intro j hj
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      ext i
      fin_cases i <;> simp [M, U, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, U, W, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hspec := isRatKernelCert_spec hcert
  dsimp only at hspec
  have hcols : Set.range (fun (j : Fin 1) (i : Fin 3) ↦
      matOfLists 3 3 U i ⟨j.val, by omega⟩) = {![(1 : ℚ), 2, 1]} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ?_, fun hx ↦ ⟨0, hx ▸ ?_⟩⟩
    · fin_cases j; ext i; fin_cases i <;> simp [U]
    · ext i; fin_cases i <;> simp [U]
  exact ⟨hcert, by rw [length_computeRatKernelBasis, hspec.2.2],
    by rw [span_image_computeRatKernelBasis, ← hspec.2.1, hcols]⟩

/-- Concrete `2 × 2` invariant-line quotient action and characteristic polynomial witness:
for `L = [[1, 0]]` (spanning the `e₀`-axis in `ℚ²`) and `A = [[3, 1], [0, 2]]` (which leaves
`span{e₀}` invariant), `computeQuotientAction (2, L, [A])` has codimension `d' = 1`, induces the
`1 × 1` quotient matrix `!![2]`, and `computeCharpolyRat` recovers the characteristic polynomial
`X - 2` (coefficients `[-2, 1]`). -/
theorem concrete_quotient_action_witness :
    let L : List (List ℚ) := [[1, 0]]
    let A : List (List ℚ) := [[3, 1], [0, 2]]
    let res := computeQuotientAction (2, L, [A])
    res.1 = 1 ∧
    matOfLists 1 1 (res.2.2.getD 0 []) = !![(2 : ℚ)] ∧
    computeCharpolyRat (1, res.2.2.getD 0 []) = [-2, 1] := by
  dsimp only
  let L : List (List ℚ) := [[1, 0]]
  let A : List (List ℚ) := [[3, 1], [0, 2]]
  set res := computeQuotientAction (2, L, [A])
  have hspec := computeQuotientAction_spec 2 L [A]
  dsimp only at hspec
  rcases hspec with ⟨_, _, hli, _, hker, hdim, _, hinter⟩
  set W := Submodule.span ℚ (vecOfList 2 '' {v | v ∈ L})
  have hW_eq : W = Submodule.span ℚ {![(1 : ℚ), 0]} := by
    have hset : vecOfList 2 '' {v : List ℚ | v ∈ L} = {![(1 : ℚ), 0]} := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hv, rfl⟩
        have hv' : v = [1, 0] := by simpa [L] using hv
        subst hv'
        ext i; fin_cases i <;> simp
      · rintro rfl
        refine ⟨[1, 0], by simp [L], ?_⟩
        ext i; fin_cases i <;> simp
    change Submodule.span ℚ (vecOfList 2 '' {v : List ℚ | v ∈ L}) = _
    rw [hset]
  have hW_dim : Module.finrank ℚ W = 1 := by
    rw [hW_eq]
    have hli1 : LinearIndependent ℚ (fun _ : Fin 1 ↦ ![(1 : ℚ), 0]) :=
      Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
        fin_cases k; simpa [Fin.sum_univ_one] using congrFun hc 0
    have hrange : ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ)) =
        Set.range (fun _ : Fin 1 ↦ ![(1 : ℚ), 0]) := by ext x; simp
    rw [hrange, finrank_span_eq_card hli1, Fintype.card_fin]
  have hd' : res.1 = 1 := by
    have hsum : res.1 + Module.finrank ℚ W = 2 := hdim
    omega
  have hinv : ∀ w ∈ W, (matOfLists 2 2 A).mulVec w ∈ W := fun w hw ↦ by
    rw [hW_eq, Submodule.mem_span_singleton] at hw ⊢
    obtain ⟨c, rfl⟩ := hw
    refine ⟨3 * c, ?_⟩
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hPA := hinter ⟨0, by decide⟩ hinv
  dsimp only at hPA
  have hPm_e0 : (matOfLists res.1 2 res.2.1).mulVec ![(1 : ℚ), 0] = 0 := by
    have hmem : ![(1 : ℚ), 0] ∈ LinearMap.ker (matOfLists res.1 2 res.2.1).mulVecLin := by
      rw [hker, hW_eq]; exact Submodule.subset_span (Set.mem_singleton _)
    simpa [LinearMap.mem_ker] using hmem
  have hP0_zero : ∀ i : Fin res.1, matOfLists res.1 2 res.2.1 i 0 = 0 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hPm_e0 i
  let i0 : Fin res.1 := ⟨0, by omega⟩
  have hP1_ne : matOfLists res.1 2 res.2.1 i0 1 ≠ 0 := fun h0 ↦
    hli.ne_zero i0 (by
      ext j
      match j with
      | ⟨0, _⟩ => exact hP0_zero i0
      | ⟨1, _⟩ => exact h0)
  have hB0_eq : matOfLists res.1 res.1 (res.2.2.getD 0 []) i0 i0 = 2 := by
    have hent := congrFun (congrFun hPA i0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hent
    have hLhs : matOfLists res.1 2 res.2.1 i0 0 * matOfLists 2 2 [A][0] 0 1 +
        matOfLists res.1 2 res.2.1 i0 1 * matOfLists 2 2 [A][0] 1 1 =
        matOfLists res.1 2 res.2.1 i0 1 * 2 := by
      rw [hP0_zero i0, zero_mul, zero_add]; simp [A]
    have hRhs : ∑ x : Fin res.1, matOfLists res.1 res.1 (res.2.2.getD 0 []) i0 x *
        matOfLists res.1 2 res.2.1 x 1 =
        matOfLists res.1 res.1 (res.2.2.getD 0 []) i0 i0 * matOfLists res.1 2 res.2.1 i0 1 := by
      refine Finset.sum_eq_single i0 (fun b _ hb ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      exfalso; apply hb; ext; dsimp only [i0]; omega
    rw [hLhs, hRhs, mul_comm (matOfLists res.1 2 res.2.1 i0 1) 2] at hent
    exact mul_right_cancel₀ hP1_ne hent.symm
  have hBmat : matOfLists 1 1 (res.2.2.getD 0 []) = !![(2 : ℚ)] := by
    ext i j; fin_cases i; fin_cases j
    simpa [matOfLists_apply, i0] using hB0_eq
  have hcp : computeCharpolyRat (1, res.2.2.getD 0 []) = [-2, 1] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < 2 := by simpa using hi₂
    have h1 : (computeCharpolyRat (1, res.2.2.getD 0 [])).getD i 0 =
        (matOfLists 1 1 (res.2.2.getD 0 [])).charpoly.coeff i :=
      getD_computeCharpolyRat_eq_coeff 1 (res.2.2.getD 0 []) i
    have h2 : (computeCharpolyRat (1, res.2.2.getD 0 [])).getD i 0 =
        (computeCharpolyRat (1, res.2.2.getD 0 []))[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
      rfl
    change (computeCharpolyRat (1, res.2.2.getD 0 []))[i] = [-2, 1][i]
    rw [← h2, h1, hBmat]
    have hchar : (!![(2 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ).charpoly =
        Polynomial.X - Polynomial.C 2 := by
      simp [Matrix.charpoly, Matrix.charmatrix]
    rw [hchar]
    interval_cases i <;> simp
  exact ⟨hd', hBmat, hcp⟩

end ConcreteWitnesses

end Matrix

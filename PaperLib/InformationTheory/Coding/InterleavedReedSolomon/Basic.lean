module

public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Interleaved Reed–Solomon Codes and the SPR Key-Equation Matrix

This module defines `r`-interleaved Reed–Solomon codes `Coding.interleavedReedSolomonCode`,
the **Simultaneous Polynomial Reconstruction (SPR)** problem predicate `Coding.IsSPRInstance`,
the error-locator polynomial `Coding.sprErrorLocator`, the error-splicing map
`Coding.sprSpliceY`, and the homogeneous SPR key-equation matrix `Coding.sprKeyEquationMatrix`
together with its polynomial-tuple kernel equivalence `Coding.kerSprKeyEquationEquiv` and
canonical error-locator solution `Coding.sprErrorLocatorSolution`.

## Main declarations

* `Coding.interleavedReedSolomonCode`, `Coding.interleavedReedSolomonCode_def`,
  `Coding.mem_interleavedReedSolomonCode`,
  `Coding.mem_interleavedReedSolomonCode_iff_exists_poly`,
  `Coding.interleavedReedSolomonCode_mono`, `Coding.interleavedReedSolomonCode_zero`,
  `Coding.finrank_interleavedReedSolomonCode`: `r`-row interleaved Reed–Solomon code over `F`.
* `Coding.IsSPRInstance`, `Coding.isSPRInstance_def`, `Coding.isSPRInstance_iff`,
  `Coding.sprErrorLocator`, `Coding.sprErrorLocator_def`, `Coding.sprErrorLocator_monic`,
  `Coding.sprErrorLocator_ne_zero`, `Coding.eval_sprErrorLocator_eq_zero_iff`,
  `Coding.sprSpliceY`, `Coding.isSPRInstance_sprSpliceY`.
* `Coding.sprKeyEquationMatrix`, `Coding.sprKeyEquationMatrix_def`,
  `Coding.mem_ker_sprKeyEquationMatrix_iff`, `Coding.sprKeyEquationPolyKer`,
  `Coding.kerSprKeyEquationEquiv`, `Coding.sprErrorLocatorSolution`,
  `Coding.sprErrorLocatorSolution_mem_ker`,
  `Coding.one_le_finrank_ker_sprKeyEquationMatrix_of_isSPRInstance`,
  `Coding.finrank_ker_sprKeyEquationMatrix_eq_one_of_empty`.

## References

* E. Guerrini, R. Lebreton, I. Zappatore, *Polynomial Linear System Solving with Errors by
  Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*, arXiv:1907.04401
  (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Polynomial TauCeti
open scoped Matrix

namespace Coding

/-! ### Interleaved Reed–Solomon codes, SPR instances, and error-locator polynomials -/

section InterleavedAndSPR

variable {F ι : Type*} [Field F]

/-- The **`r`-interleaved Reed–Solomon code** `interleavedReedSolomonCode α r k` over `F`,
consisting of `r × ι` matrices each of whose rows belongs to `reedSolomonCode α k`. -/
def interleavedReedSolomonCode (α : ι → F) (r k : ℕ) : Submodule F (Matrix (Fin r) ι F) where
  carrier := {C | ∀ i : Fin r, C.row i ∈ reedSolomonCode α k}
  zero_mem' _ := (reedSolomonCode α k).zero_mem
  add_mem' ha hb i := (reedSolomonCode α k).add_mem (ha i) (hb i)
  smul_mem' c _ ha i := (reedSolomonCode α k).smul_mem c (ha i)

/-- Defining carrier equation for `interleavedReedSolomonCode`. -/
theorem interleavedReedSolomonCode_def (α : ι → F) (r k : ℕ) :
    (interleavedReedSolomonCode α r k : Set (Matrix (Fin r) ι F)) =
      {C | ∀ i : Fin r, C.row i ∈ reedSolomonCode α k} := (rfl)

/-- A matrix `C` belongs to `interleavedReedSolomonCode α r k` if and only if each row `C.row i`
belongs to `reedSolomonCode α k`. -/
@[simp, grind =]
theorem mem_interleavedReedSolomonCode {α : ι → F} {r k : ℕ} {C : Matrix (Fin r) ι F} :
    C ∈ interleavedReedSolomonCode α r k ↔ ∀ i : Fin r, C.row i ∈ reedSolomonCode α k :=
  Iff.rfl

/-- Polynomial-evaluation characterization of `interleavedReedSolomonCode α r k`. -/
theorem mem_interleavedReedSolomonCode_iff_exists_poly {α : ι → F} {r k : ℕ}
    {C : Matrix (Fin r) ι F} :
    C ∈ interleavedReedSolomonCode α r k ↔
      ∃ f : Fin r → F[X],
        (∀ i, f i ∈ Polynomial.degreeLT F k) ∧ ∀ i j, (f i).eval (α j) = C i j := by
  rw [mem_interleavedReedSolomonCode]
  simp only [mem_reedSolomonCode, Matrix.row_apply]
  constructor
  · intro h
    choose f hf hfe using h
    exact ⟨f, hf, hfe⟩
  · rintro ⟨f, hf, hfe⟩ i
    exact ⟨f i, hf i, hfe i⟩

/-- Interleaved Reed–Solomon codes are monotone in the degree bound `k`. -/
@[gcongr]
theorem interleavedReedSolomonCode_mono (α : ι → F) (r : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    interleavedReedSolomonCode α r k₁ ≤ interleavedReedSolomonCode α r k₂ :=
  fun _ hC i ↦ reedSolomonCode_mono α hk (hC i)

/-- At degree bound `k = 0`, `interleavedReedSolomonCode α r 0` is the zero submodule `⊥`. -/
@[simp]
theorem interleavedReedSolomonCode_zero (α : ι → F) (r : ℕ) :
    interleavedReedSolomonCode α r 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun C hC ↦ ?_
  ext i j
  have hrow : C.row i ∈ reedSolomonCode α 0 := mem_interleavedReedSolomonCode.mp hC i
  rw [reedSolomonCode_zero, Submodule.mem_bot] at hrow
  simpa using congrFun hrow j

/-- When `α` is injective and `k ≤ Fintype.card ι`, `interleavedReedSolomonCode α r k` has exact
dimension `r * k` over `F`. -/
@[simp]
theorem finrank_interleavedReedSolomonCode [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (r : ℕ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Module.finrank F (interleavedReedSolomonCode α r k) = r * k := by
  let e : interleavedReedSolomonCode α r k ≃ₗ[F] (Fin r → reedSolomonCode α k) :=
    { toFun := fun C i ↦ ⟨C.val.row i, mem_interleavedReedSolomonCode.mp C.property i⟩
      invFun := fun g ↦ ⟨Matrix.of fun i j ↦ (g i).val j, fun i ↦ (g i).property⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext i j; rfl
      right_inv := fun _ ↦ by ext i j; rfl
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, finrank_reedSolomonCode hα hk]

/-- A **Simultaneous Polynomial Reconstruction (SPR) instance** `(y, E, f)` with parameters
`(α, k, e)`: `E.card ≤ e`, each `f i` has degree `< k`, and `y` agrees with
`fun i j ↦ (f i).eval (α j)` outside `E`. -/
def IsSPRInstance (α : ι → F) {r : ℕ} (k e : ℕ) (y : Matrix (Fin r) ι F) (E : Finset ι)
    (f : Fin r → F[X]) : Prop :=
  E.card ≤ e ∧ (∀ i, f i ∈ Polynomial.degreeLT F k) ∧ (∀ i j, j ∉ E → y i j = (f i).eval (α j))

/-- Defining equation for `IsSPRInstance`. -/
theorem isSPRInstance_def (α : ι → F) {r : ℕ} (k e : ℕ) (y : Matrix (Fin r) ι F) (E : Finset ι)
    (f : Fin r → F[X]) :
    IsSPRInstance α k e y E f =
      (E.card ≤ e ∧ (∀ i, f i ∈ Polynomial.degreeLT F k) ∧
        (∀ i j, j ∉ E → y i j = (f i).eval (α j))) := rfl

/-- Logical unfolding of `IsSPRInstance`. -/
theorem isSPRInstance_iff (α : ι → F) {r : ℕ} (k e : ℕ) (y : Matrix (Fin r) ι F) (E : Finset ι)
    (f : Fin r → F[X]) :
    IsSPRInstance α k e y E f ↔
      E.card ≤ e ∧ (∀ i, f i ∈ Polynomial.degreeLT F k) ∧
        (∀ i j, j ∉ E → y i j = (f i).eval (α j)) := Iff.rfl

/-- The **SPR error-locator polynomial** `∏ j ∈ E, (X - C (α j))` vanishing on `α '' E`. -/
def sprErrorLocator (α : ι → F) (E : Finset ι) : F[X] :=
  ∏ j ∈ E, (Polynomial.X - Polynomial.C (α j))

/-- Defining product formula for `sprErrorLocator`. -/
theorem sprErrorLocator_def (α : ι → F) (E : Finset ι) :
    sprErrorLocator α E = ∏ j ∈ E, (Polynomial.X - Polynomial.C (α j)) := rfl

/-- The SPR error-locator polynomial `sprErrorLocator α E` is monic. -/
theorem sprErrorLocator_monic (α : ι → F) (E : Finset ι) : (sprErrorLocator α E).Monic :=
  Polynomial.monic_prod_of_monic E _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)

/-- The SPR error-locator polynomial `sprErrorLocator α E` is nonzero. -/
theorem sprErrorLocator_ne_zero (α : ι → F) (E : Finset ι) : sprErrorLocator α E ≠ 0 :=
  (sprErrorLocator_monic α E).ne_zero

/-- The natural degree of `sprErrorLocator α E` equals `E.card`. -/
@[simp]
theorem natDegree_sprErrorLocator (α : ι → F) (E : Finset ι) :
    (sprErrorLocator α E).natDegree = E.card :=
  Polynomial.natDegree_finsetProd_X_sub_C_eq_card E α

/-- The degree of `sprErrorLocator α E` equals `(E.card : WithBot ℕ)`. -/
@[simp]
theorem degree_sprErrorLocator (α : ι → F) (E : Finset ι) :
    (sprErrorLocator α E).degree = E.card := by
  rw [Polynomial.degree_eq_natDegree (sprErrorLocator_ne_zero α E), natDegree_sprErrorLocator]

/-- When `E.card ≤ e`, `sprErrorLocator α E` belongs to `Polynomial.degreeLT F (e + 1)`. -/
theorem sprErrorLocator_mem_degreeLT (α : ι → F) {E : Finset ι} {e : ℕ} (hE : E.card ≤ e) :
    sprErrorLocator α E ∈ Polynomial.degreeLT F (e + 1) := by
  rw [Polynomial.mem_degreeLT, degree_sprErrorLocator]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hE)

/-- For every `j ∈ E`, `(sprErrorLocator α E).eval (α j) = 0`. -/
theorem eval_sprErrorLocator_eq_zero_of_mem (α : ι → F) {E : Finset ι} {j : ι} (hj : j ∈ E) :
    (sprErrorLocator α E).eval (α j) = 0 := by
  rw [sprErrorLocator_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hj (by simp)

/-- Root characterization of `sprErrorLocator α E` when `α` is injective:
`(sprErrorLocator α E).eval (α j) = 0 ↔ j ∈ E`. -/
theorem eval_sprErrorLocator_eq_zero_iff {α : ι → F} (hα : Function.Injective α)
    (E : Finset ι) (j : ι) :
    (sprErrorLocator α E).eval (α j) = 0 ↔ j ∈ E := by
  rw [sprErrorLocator_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at heq
    rwa [hα heq]
  · intro hj
    exact ⟨j, hj, by simp⟩

/-- Splicing clean evaluations `(f i).eval (α j)` outside `E` with prescribed values `yE` on `E`
produces an `r × ι` received matrix agreeing with `f` outside `E`. -/
def sprSpliceY [DecidableEq ι] (α : ι → F) {r : ℕ} (E : Finset ι) (f : Fin r → F[X])
    (yE : Fin r → E → F) : Matrix (Fin r) ι F :=
  Matrix.of fun i j ↦ if hj : j ∈ E then yE i ⟨j, hj⟩ else (f i).eval (α j)

/-- Defining formula for `sprSpliceY`. -/
theorem sprSpliceY_def [DecidableEq ι] (α : ι → F) {r : ℕ} (E : Finset ι) (f : Fin r → F[X])
    (yE : Fin r → E → F) :
    sprSpliceY α E f yE =
      Matrix.of fun i j ↦ if hj : j ∈ E then yE i ⟨j, hj⟩ else (f i).eval (α j) := rfl

/-- Pointwise evaluation of `sprSpliceY`. -/
@[simp, grind =]
theorem sprSpliceY_apply [DecidableEq ι] (α : ι → F) {r : ℕ} (E : Finset ι) (f : Fin r → F[X])
    (yE : Fin r → E → F) (i : Fin r) (j : ι) :
    sprSpliceY α E f yE i j = if hj : j ∈ E then yE i ⟨j, hj⟩ else (f i).eval (α j) := rfl

/-- Entry of `sprSpliceY` on an error position `j ∈ E`. -/
theorem sprSpliceY_apply_mem [DecidableEq ι] (α : ι → F) {r : ℕ} {E : Finset ι}
    (f : Fin r → F[X]) (yE : Fin r → E → F) (i : Fin r) {j : ι} (hj : j ∈ E) :
    sprSpliceY α E f yE i j = yE i ⟨j, hj⟩ := by simp [hj]

/-- Entry of `sprSpliceY` on a non-error position `j ∉ E`. -/
theorem sprSpliceY_apply_notMem [DecidableEq ι] (α : ι → F) {r : ℕ} {E : Finset ι}
    (f : Fin r → F[X]) (yE : Fin r → E → F) (i : Fin r) {j : ι} (hj : j ∉ E) :
    sprSpliceY α E f yE i j = (f i).eval (α j) := by simp [hj]

/-- Every spliced received matrix `sprSpliceY α E f yE` is an `IsSPRInstance` with error budget
`E.card` whenever `∀ i, f i ∈ Polynomial.degreeLT F k`. -/
theorem isSPRInstance_sprSpliceY [DecidableEq ι] (α : ι → F) {r : ℕ} (k : ℕ) {E : Finset ι}
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) (yE : Fin r → E → F) :
    IsSPRInstance α k E.card (sprSpliceY α E f yE) E f :=
  ⟨le_rfl, hf, fun i _ hj ↦ sprSpliceY_apply_notMem α f yE i hj⟩

end InterleavedAndSPR

/-! ### The SPR key-equation matrix and polynomial kernel characterization -/

section KeyEquation

variable {F ι : Type*} [Field F]

/-- Degree bound for polynomial products: if `Λ ∈ degreeLT F (e + 1)` and `f ∈ degreeLT F k`,
then `Λ * f ∈ degreeLT F (k + e)`. -/
theorem sprMul_mem_degreeLT_add {e k : ℕ} {Λ f : F[X]}
    (hΛ : Λ ∈ Polynomial.degreeLT F (e + 1)) (hf : f ∈ Polynomial.degreeLT F k) :
    Λ * f ∈ Polynomial.degreeLT F (k + e) := by
  by_cases h0 : Λ * f = 0
  · simp [h0]
  · have hΛ0 := left_ne_zero_of_mul h0
    have hf0 := right_ne_zero_of_mul h0
    have h1 : Λ.natDegree < e + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hΛ0).mpr (Polynomial.mem_degreeLT.mp hΛ)
    have h2 : f.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    have h3 := Polynomial.natDegree_mul_le (p := Λ) (q := f)
    exact Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega))

/-- The **SPR key-equation matrix** `sprKeyEquationMatrix α r k e y` whose right kernel encodes
polynomial tuples `(m_0, ..., m_{r-1}, Λ) ∈ (degreeLT F (k + e))^r × degreeLT F (e + 1)`
satisfying `m_i(α_j) = y_{ij} Λ(α_j)` for all `i : Fin r` and `j : ι`. -/
def sprKeyEquationMatrix (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F) :
    Matrix (Fin r × ι) ((Fin r × Fin (k + e)) ⊕ Fin (e + 1)) F :=
  Matrix.of fun p c ↦
    match c with
    | Sum.inl (i', d) => if p.1 = i' then (α p.2) ^ (d : ℕ) else 0
    | Sum.inr d => -(y p.1 p.2 * (α p.2) ^ (d : ℕ))

/-- Defining matrix equation for `sprKeyEquationMatrix`. -/
theorem sprKeyEquationMatrix_def (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F) :
    sprKeyEquationMatrix α r k e y =
      Matrix.of fun p c ↦
        match c with
        | Sum.inl (i', d) => if p.1 = i' then (α p.2) ^ (d : ℕ) else 0
        | Sum.inr d => -(y p.1 p.2 * (α p.2) ^ (d : ℕ)) := rfl

/-- Left-block entry of `sprKeyEquationMatrix` at column `Sum.inl (i', d)`. -/
@[simp, grind =]
theorem sprKeyEquationMatrix_apply_inl (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F)
    (i : Fin r) (j : ι) (i' : Fin r) (d : Fin (k + e)) :
    sprKeyEquationMatrix α r k e y (i, j) (Sum.inl (i', d)) =
      if i = i' then (α j) ^ (d : ℕ) else 0 := rfl

/-- Right-block entry of `sprKeyEquationMatrix` at column `Sum.inr d`. -/
@[simp, grind =]
theorem sprKeyEquationMatrix_apply_inr (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F)
    (i : Fin r) (j : ι) (d : Fin (e + 1)) :
    sprKeyEquationMatrix α r k e y (i, j) (Sum.inr d) = -(y i j * (α j) ^ (d : ℕ)) := rfl

/-- Polynomial characterization of `LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin`:
a vector `v` lies in the kernel if and only if the polynomials `m_i ∈ degreeLT F (k + e)` and
`Λ ∈ degreeLT F (e + 1)` represented by its two blocks satisfy `m_i(α_j) = y_{ij} Λ(α_j)`. -/
theorem mem_ker_sprKeyEquationMatrix_iff (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F)
    (v : ((Fin r × Fin (k + e)) ⊕ Fin (e + 1)) → F) :
    v ∈ LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin ↔
      ∀ (i : Fin r) (j : ι),
        ((Polynomial.degreeLTEquiv F (k + e)).symm (fun d ↦ v (Sum.inl (i, d)))).val.eval (α j) =
          y i j * ((Polynomial.degreeLTEquiv F (e + 1)).symm (fun d ↦ v (Sum.inr d))).val.eval
            (α j) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp only [Pi.zero_apply, Prod.forall, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine forall₂_congr fun i j ↦ ?_
  have hleft : (∑ x : Fin r, ∑ d : Fin (k + e),
      sprKeyEquationMatrix α r k e y (i, j) (Sum.inl (x, d)) * v (Sum.inl (x, d))) =
      ((Polynomial.degreeLTEquiv F (k + e)).symm (fun d ↦ v (Sum.inl (i, d)))).val.eval (α j) := by
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_eq_sum_degreeLTEquiv
        ((Polynomial.degreeLTEquiv F (k + e)).symm (fun d ↦ v (Sum.inl (i, d)))).property,
        LinearEquiv.apply_symm_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [mul_comm]
    · intro x _ hxi
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Ne.symm hxi]
    · simp
  have hright : (∑ d : Fin (e + 1),
      sprKeyEquationMatrix α r k e y (i, j) (Sum.inr d) * v (Sum.inr d)) =
      -(y i j * ((Polynomial.degreeLTEquiv F (e + 1)).symm (fun d ↦ v (Sum.inr d))).val.eval
        (α j)) := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv
      ((Polynomial.degreeLTEquiv F (e + 1)).symm (fun d ↦ v (Sum.inr d))).property,
      LinearEquiv.apply_symm_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [sprKeyEquationMatrix_apply_inr]
    ring
  rw [hleft, hright, ← sub_eq_add_neg, sub_eq_zero]

/-- Submodule of polynomial pairs `(m, Λ) ∈ (Fin r → degreeLT F (k + e)) × degreeLT F (e + 1)`
solving the homogeneous SPR key equation `m_i(α_j) = y_{ij} Λ(α_j)`. -/
def sprKeyEquationPolyKer (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F) :
    Submodule F ((Fin r → Polynomial.degreeLT F (k + e)) × Polynomial.degreeLT F (e + 1)) where
  carrier := {p | ∀ (i : Fin r) (j : ι), (p.1 i).val.eval (α j) = y i j * p.2.val.eval (α j)}
  zero_mem' _ _ := by simp
  add_mem' ha hb i j := by
    simp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add, Polynomial.eval_add, Prod.snd_add,
      ha i j, hb i j, mul_add]
  smul_mem' c p hp i j := by
    simp only [Prod.smul_fst, Pi.smul_apply, SetLike.val_smul, Prod.smul_snd,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hp i j]
    ring

/-- Membership characterization for `sprKeyEquationPolyKer`. -/
@[simp]
theorem mem_sprKeyEquationPolyKer {α : ι → F} {r k e : ℕ} {y : Matrix (Fin r) ι F}
    {p : (Fin r → Polynomial.degreeLT F (k + e)) × Polynomial.degreeLT F (e + 1)} :
    p ∈ sprKeyEquationPolyKer α r k e y ↔
      ∀ (i : Fin r) (j : ι), (p.1 i).val.eval (α j) = y i j * p.2.val.eval (α j) := Iff.rfl

/-- Canonical `F`-linear isomorphism identifying the kernel of `sprKeyEquationMatrix` with the
polynomial-tuple kernel `sprKeyEquationPolyKer`. -/
def kerSprKeyEquationEquiv (α : ι → F) (r k e : ℕ) (y : Matrix (Fin r) ι F) :
    LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin ≃ₗ[F]
      sprKeyEquationPolyKer α r k e y :=
  let eCoeff : (((Fin r × Fin (k + e)) ⊕ Fin (e + 1)) → F) ≃ₗ[F]
      ((Fin r → Polynomial.degreeLT F (k + e)) × Polynomial.degreeLT F (e + 1)) :=
    { toFun := fun v ↦
        (fun i ↦ (Polynomial.degreeLTEquiv F (k + e)).symm (fun d ↦ v (Sum.inl (i, d))),
          (Polynomial.degreeLTEquiv F (e + 1)).symm (fun d ↦ v (Sum.inr d)))
      invFun := fun p c ↦
        match c with
        | Sum.inl (i, d) => Polynomial.degreeLTEquiv F (k + e) (p.1 i) d
        | Sum.inr d => Polynomial.degreeLTEquiv F (e + 1) p.2 d
      left_inv := fun v ↦ by ext c; rcases c with ⟨i, d⟩ | d <;> simp
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
      map_add' := fun v w ↦ Prod.ext
        (funext fun i ↦ by
          change (Polynomial.degreeLTEquiv F (k + e)).symm
            ((fun d ↦ v (Sum.inl (i, d))) + (fun d ↦ w (Sum.inl (i, d)))) = _
          rw [map_add]; rfl)
        (by
          change (Polynomial.degreeLTEquiv F (e + 1)).symm
            ((fun d ↦ v (Sum.inr d)) + (fun d ↦ w (Sum.inr d))) = _
          rw [map_add]; rfl)
      map_smul' := fun c v ↦ Prod.ext
        (funext fun i ↦ by
          change (Polynomial.degreeLTEquiv F (k + e)).symm (c • fun d ↦ v (Sum.inl (i, d))) = _
          rw [map_smul]; rfl)
        (by
          change (Polynomial.degreeLTEquiv F (e + 1)).symm (c • fun d ↦ v (Sum.inr d)) = _
          rw [map_smul]; rfl) }
  eCoeff.ofSubmodules (LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin)
    (sprKeyEquationPolyKer α r k e y) (by
      ext p
      rw [Submodule.mem_map_equiv]
      simpa [eCoeff, mem_ker_sprKeyEquationMatrix_iff, mem_sprKeyEquationPolyKer] using
        (mem_ker_sprKeyEquationMatrix_iff α r k e y (eCoeff.symm p)).trans
          (by simp [eCoeff]))

/-- Product of `sprErrorLocator α E` and `f ∈ Polynomial.degreeLT F k` lies in
`Polynomial.degreeLT F (k + e)` whenever `E.card ≤ e`. -/
theorem sprErrorLocator_mul_mem_degreeLT (α : ι → F) {E : Finset ι} {e k : ℕ}
    (hE : E.card ≤ e) {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) :
    sprErrorLocator α E * f ∈ Polynomial.degreeLT F (k + e) :=
  sprMul_mem_degreeLT_add (sprErrorLocator_mem_degreeLT α hE) hf

/-- The canonical SPR key-equation vector `(Λ * f_i, Λ)` attached to `Λ = sprErrorLocator α E`
and polynomials `f`. -/
def sprErrorLocatorSolution (α : ι → F) {r : ℕ} (k e : ℕ) (E : Finset ι)
    (f : Fin r → F[X]) : ((Fin r × Fin (k + e)) ⊕ Fin (e + 1)) → F
  | Sum.inl (i, d) => (sprErrorLocator α E * f i).coeff d
  | Sum.inr d => (sprErrorLocator α E).coeff d

/-- Defining equation for `sprErrorLocatorSolution` on the `Sum.inl` block. -/
@[simp, grind =]
theorem sprErrorLocatorSolution_apply_inl (α : ι → F) {r : ℕ} (k e : ℕ) (E : Finset ι)
    (f : Fin r → F[X]) (i : Fin r) (d : Fin (k + e)) :
    sprErrorLocatorSolution α k e E f (Sum.inl (i, d)) =
      (sprErrorLocator α E * f i).coeff d := rfl

/-- Defining equation for `sprErrorLocatorSolution` on the `Sum.inr` block. -/
@[simp, grind =]
theorem sprErrorLocatorSolution_apply_inr (α : ι → F) {r : ℕ} (k e : ℕ) (E : Finset ι)
    (f : Fin r → F[X]) (d : Fin (e + 1)) :
    sprErrorLocatorSolution α k e E f (Sum.inr d) = (sprErrorLocator α E).coeff d := rfl

/-- When `E.card ≤ e`, the `(Sum.inr ⟨E.card, _⟩)` coordinate of `sprErrorLocatorSolution` is
`1`. -/
theorem sprErrorLocatorSolution_inr_card (α : ι → F) {r : ℕ} (k e : ℕ) {E : Finset ι}
    (hE : E.card ≤ e) (f : Fin r → F[X]) :
    sprErrorLocatorSolution α k e E f (Sum.inr ⟨E.card, Nat.lt_succ_of_le hE⟩) = 1 := by
  rw [sprErrorLocatorSolution_apply_inr]
  change (sprErrorLocator α E).coeff E.card = 1
  rw [← natDegree_sprErrorLocator α E, ← Polynomial.leadingCoeff]
  exact (sprErrorLocator_monic α E).leadingCoeff

/-- When `E.card ≤ e`, `sprErrorLocatorSolution α k e E f` is nonzero. -/
theorem sprErrorLocatorSolution_ne_zero (α : ι → F) {r : ℕ} (k e : ℕ) {E : Finset ι}
    (hE : E.card ≤ e) (f : Fin r → F[X]) :
    sprErrorLocatorSolution α k e E f ≠ 0 := by
  intro h0
  have h1 := congrFun h0 (Sum.inr ⟨E.card, Nat.lt_succ_of_le hE⟩)
  rw [sprErrorLocatorSolution_inr_card α k e hE f, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Whenever `(y, E, f)` is an SPR instance (`IsSPRInstance α k e y E f`),
`sprErrorLocatorSolution α k e E f` lies in the kernel of `sprKeyEquationMatrix α r k e y`. -/
theorem sprErrorLocatorSolution_mem_ker {α : ι → F} {r k e : ℕ} {y : Matrix (Fin r) ι F}
    {E : Finset ι} {f : Fin r → F[X]} (h : IsSPRInstance α k e y E f) :
    sprErrorLocatorSolution α k e E f ∈
      LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin := by
  rcases h with ⟨hE, hf, hy⟩
  rw [mem_ker_sprKeyEquationMatrix_iff]
  intro i j
  have hm : (Polynomial.degreeLTEquiv F (k + e)).symm
      (fun d ↦ sprErrorLocatorSolution α k e E f (Sum.inl (i, d))) =
      ⟨sprErrorLocator α E * f i, sprErrorLocator_mul_mem_degreeLT α hE (hf i)⟩ :=
    (Polynomial.degreeLTEquiv F (k + e)).injective
      (by rw [LinearEquiv.apply_symm_apply]; ext d; rfl)
  have hΛ : (Polynomial.degreeLTEquiv F (e + 1)).symm
      (fun d ↦ sprErrorLocatorSolution α k e E f (Sum.inr d)) =
      ⟨sprErrorLocator α E, sprErrorLocator_mem_degreeLT α hE⟩ :=
    (Polynomial.degreeLTEquiv F (e + 1)).injective
      (by rw [LinearEquiv.apply_symm_apply]; ext d; rfl)
  rw [hm, hΛ]
  simp only [Polynomial.eval_mul]
  by_cases hj : j ∈ E
  · simp [eval_sprErrorLocator_eq_zero_of_mem α hj]
  · rw [hy i j hj, mul_comm]

/-- Any SPR instance guarantees that the key-equation kernel has dimension at least `1`. -/
theorem one_le_finrank_ker_sprKeyEquationMatrix_of_isSPRInstance
    {α : ι → F} {r k e : ℕ} {y : Matrix (Fin r) ι F} {E : Finset ι} {f : Fin r → F[X]}
    (h : IsSPRInstance α k e y E f) :
    1 ≤ Module.finrank F (LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin) := by
  have hne : (⟨sprErrorLocatorSolution α k e E f, sprErrorLocatorSolution_mem_ker h⟩ :
      LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin) ≠ 0 := by
    intro h0
    exact sprErrorLocatorSolution_ne_zero α k e h.1 f (congrArg Subtype.val h0)
  have _ : Nontrivial (LinearMap.ker (sprKeyEquationMatrix α r k e y).mulVecLin) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos

/-- A polynomial of degree `≤ E.card` vanishing on `α '' E` (for injective `α`) is a scalar
multiple of `sprErrorLocator α E`. -/
theorem eq_smul_sprErrorLocator_of_eval_eq_zero {α : ι → F} (hα : Function.Injective α)
    {E : Finset ι} {Λ : F[X]} (hΛdeg : Λ ∈ Polynomial.degreeLT F (E.card + 1))
    (hΛroot : ∀ j ∈ E, Λ.eval (α j) = 0) :
    ∃ c : F, Λ = c • sprErrorLocator α E := by
  by_cases hΛ0 : Λ = 0
  · exact ⟨0, by simp [hΛ0]⟩
  have hle : E.val.map α ≤ Λ.roots := by
    refine (Multiset.le_iff_subset (E.nodup.map hα)).mpr fun x hx ↦ ?_
    rw [Multiset.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact (Polynomial.mem_roots hΛ0).mpr (hΛroot j (Finset.mem_def.mpr hj))
  have hdvd : sprErrorLocator α E ∣ Λ := by
    have hprod : ((E.val.map α).map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        sprErrorLocator α E := by rw [Multiset.map_map]; rfl
    rw [← hprod]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
      Λ.prod_multiset_X_sub_C_dvd
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := fun h ↦ hΛ0 (by simp [hq, h])
  have hnat : Λ.natDegree < E.card + 1 :=
    (Polynomial.natDegree_lt_iff_degree_lt hΛ0).mpr (Polynomial.mem_degreeLT.mp hΛdeg)
  have hdegq : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul (sprErrorLocator_ne_zero α E) hq0
    rw [← hq, natDegree_sprErrorLocator] at hmul
    omega
  refine ⟨q.coeff 0, ?_⟩
  conv_lhs => rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hdegq]
  simp [Polynomial.smul_eq_C_mul, mul_comm]

/-- When `E = ∅`, `α` is injective, `k ≤ Fintype.card ι`, and `∀ i, f i ∈ degreeLT F k`, the
key-equation kernel has exact dimension `1` for every `yE : Fin r → ∅ → F`. -/
theorem finrank_ker_sprKeyEquationMatrix_eq_one_of_empty [Fintype ι] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hk : k ≤ Fintype.card ι)
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k)
    (yE : Fin r → (∅ : Finset ι) → F) :
    Module.finrank F
      (LinearMap.ker (sprKeyEquationMatrix α r k 0 (sprSpliceY α ∅ f yE)).mulVecLin) = 1 := by
  rw [(kerSprKeyEquationEquiv α r k 0 (sprSpliceY α ∅ f yE)).finrank_eq]
  let Λ₀ : Polynomial.degreeLT F 1 := ⟨1, Polynomial.mem_degreeLT.mpr (by simp)⟩
  let gen : sprKeyEquationPolyKer α r k 0 (sprSpliceY α ∅ f yE) :=
    ⟨(fun i ↦ ⟨f i, by simpa using hf i⟩, Λ₀), fun i j ↦ by simp [Λ₀]⟩
  have hgen0 : gen ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p ↦ (p.val.2 : F[X])) h0
    simp [gen, Λ₀] at h1
  have hspan : (⊤ : Submodule F (sprKeyEquationPolyKer α r k 0 (sprSpliceY α ∅ f yE))) =
      Submodule.span F {gen} := by
    refine (Submodule.eq_top_iff'.mpr fun ⟨⟨m, Λ⟩, hm⟩ ↦ ?_).symm
    have hΛdeg : Λ.val ∈ Polynomial.degreeLT F ((∅ : Finset ι).card + 1) := Λ.property
    obtain ⟨c, hc⟩ := eq_smul_sprErrorLocator_of_eval_eq_zero hα hΛdeg (fun _ h ↦ by simp at h)
    have hΛc : Λ.val = Polynomial.C c := by
      simpa [sprErrorLocator_def, Polynomial.smul_eq_C_mul] using hc
    have hm_eq : ∀ i, (m i).val = c • f i := fun i ↦ by
      have hdiff : (m i).val - c • f i ∈ Polynomial.degreeLT F k :=
        (Polynomial.degreeLT F k).sub_mem (m i).property ((Polynomial.degreeLT F k).smul_mem c
            (hf i))
      have hroots : ∀ j ∈ (Finset.univ : Finset ι), ((m i).val - c • f i).eval (α j) = 0 := by
        intro j _
        have hij := hm i j
        rw [sprSpliceY_apply_notMem α f yE i (Finset.notMem_empty j), hΛc,
          Polynomial.eval_C] at hij
        simp [hij, Polynomial.smul_eq_C_mul, mul_comm]
      have hlt : ((m i).val - c • f i).degree < ↑(Finset.univ : Finset ι).card := by
        rw [Finset.card_univ]
        exact (Polynomial.mem_degreeLT.mp hdiff).trans_le (Nat.cast_le.mpr hk)
      exact sub_eq_zero.mp
        (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hlt hroots)
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext (Prod.ext (funext fun i ↦ Subtype.ext ?_) (Subtype.ext ?_))⟩
    · simp [gen, hm_eq i, Polynomial.smul_eq_C_mul]
    · simp [gen, Λ₀, hΛc, Polynomial.smul_eq_C_mul]
  rw [← finrank_top F (sprKeyEquationPolyKer α r k 0 (sprSpliceY α ∅ f yE)), hspan,
    finrank_span_singleton hgen0]

end KeyEquation

end Coding

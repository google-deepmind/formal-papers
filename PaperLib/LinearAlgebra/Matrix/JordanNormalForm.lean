module

public import PaperLib.Analysis.Matrix.JordanBlock
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.JordanChain.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Complex Jordan Normal Form and Conjugacy of Jordan Blocks

This module establishes the complex Jordan normal form for arbitrary square matrices
$A \in M_n(\mathbb{C})$ and unipotent matrices $A \in \mathrm{GL}_n(\mathbb{C})$ unconditionally
under standard Lean axioms, reusing `Matrix.jordanBlock` and `Matrix.jordanMatrix` from
`PaperLib.Analysis.Matrix.JordanBlock`. It also provides determinants, invertibility, block
reindexing, nilpotent kernel-power conjugacy, matrix exponentials of nilpotent Jordan blocks,
star-inverses, scalar rescalings, and explicit `2 × 2` and `3 × 3` witnesses.

## Main declarations

- **Jordan block and Jordan matrix API**:
  `Matrix.isUpperTriangular_jordanBlock`, `Matrix.det_jordanBlock`,
  `Matrix.isUnit_jordanBlock_iff`, `Matrix.jordanBlock_sub_smul_one`,
  `Matrix.jordanBlock_zero_add_smul_one`, `Matrix.jordanBlock_map_star`,
  `Matrix.jordanBlock_zero_pow_self`, `Matrix.jordanMatrix_reindex_blocks`,
  `Matrix.jordanMatrix_eq_reindex_blockDiagonal'`, `Matrix.det_jordanMatrix`,
  `Matrix.isUnit_jordanMatrix_iff`.
- **Complex Jordan Normal Form**:
  `Matrix.exists_isConj_jordanMatrix`.
- **Unipotent Jordan Normal Form**:
  `Matrix.exists_isConj_unipotent_jordanNormalForm`,
  `Matrix.exists_isConj_unipotent_jordanMatrix`,
  `Matrix.exists_isConj_jordanNormalForm_of_isNilpotent_sub_one`.
- **Nilpotent kernel-power, exponential, star-inverse, and scaling conjugacy**:
  `Matrix.exists_isConj_of_finrank_ker_pow_eq`, `Matrix.finrank_ker_pow_jordanBlock_zero`,
  `Matrix.exp_jordanBlock_zero_eq_nilpotentExp`, `Matrix.exists_isConj_exp_jordanBlock_zero`,
  `Matrix.exists_isConj_inv_jordanBlock`, `Matrix.exists_isConj_inv_map_star_jordanBlock`,
  `Matrix.exists_isConj_smul_jordanBlock`.
- **Non-vacuity and sharpness witnesses**:
  `Matrix.not_exists_isConj_diagonal_jordanBlock_one_two`,
  `Matrix.jordanNormalForm_witness_fin_two`,
  `Matrix.unipotent_jordanNormalForm_witness_fin_three`.

## References

* Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal, *On the Product of Coninvolutory Affine
  Transformations*, arXiv:2603.10719 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Conjugacy bridge between `GL` and `LinearEquiv` -/

section ConjBridge

private theorem exists_gl_conj_of_linearEquiv_conj {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (he : e.conj A.mulVecLin = B.mulVecLin) :
    ∃ P : GeneralLinearGroup (Fin n) ℂ, P.val * A * P⁻¹.val = B := by
  let Pmat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.toLinearMap
  let Qmat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : Pmat * Qmat = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hQP : Qmat * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Qmat, hPQ, hQP⟩, ?_⟩
  have hconj : Pmat * A * Qmat = B := by
    calc Pmat * A * Qmat
        = Pmat * LinearMap.toMatrix' A.mulVecLin * Qmat := by
          rw [Matrix.toMatrix'_mulVecLin]
      _ = LinearMap.toMatrix' (e.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.symm.toLinearMap) := by
          rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, LinearMap.comp_assoc]
      _ = LinearMap.toMatrix' (e.conj A.mulVecLin) := rfl
      _ = B := by rw [he, Matrix.toMatrix'_mulVecLin]
  exact hconj

private theorem toLin'_eq_of_toMatrix_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (hb : LinearMap.toMatrix b b A.mulVecLin = B) :
    b.equivFun.conj A.mulVecLin = B.mulVecLin := by
  have hlin : LinearMap.toMatrix' (b.equivFun.conj A.mulVecLin) =
      LinearMap.toMatrix b b A.mulVecLin := by
    ext i j
    rw [LinearMap.toMatrix'_apply, LinearEquiv.conj_apply_apply, LinearMap.toMatrix_apply,
      Module.Basis.equivFun_apply]
    have hsymm : b.equivFun.symm (Pi.single j 1) = b j := b.equivFun.symm_apply_eq.mpr (by
      ext k
      rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Pi.single_apply])
    rw [hsymm]
  rw [← LinearMap.mulVecLin_toMatrix' (b.equivFun.conj A.mulVecLin), hlin, hb]

private theorem exists_gl_conj_of_toMatrix_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (hb : LinearMap.toMatrix b b A.mulVecLin = B) :
    ∃ P : GeneralLinearGroup (Fin n) ℂ, P.val * A * P⁻¹.val = B :=
  exists_gl_conj_of_linearEquiv_conj b.equivFun (toLin'_eq_of_toMatrix_eq b hb)

end ConjBridge

/-! ### Determinants, invertibility, and block-reindexing for Jordan blocks -/

section JordanAPI

/-- A Jordan block `jordanBlock lam m` is upper triangular. -/
theorem isUpperTriangular_jordanBlock (lam : ℂ) (m : ℕ) :
    (jordanBlock lam m).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
  have hsup : i.val + 1 ≠ j.val := by have hlt : j.val < i.val := hij; omega
  simp [jordanBlock_apply, hne, hsup]

/-- The determinant of a Jordan block `jordanBlock lam m` equals `lam ^ m`. -/
@[simp] theorem det_jordanBlock (lam : ℂ) (m : ℕ) : (jordanBlock lam m).det = lam ^ m := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_jordanBlock lam m)]
  simp [jordanBlock_apply]

/-- A nonempty Jordan block `jordanBlock lam m` (`1 ≤ m`) is a unit iff `lam ≠ 0`. -/
theorem isUnit_jordanBlock_iff {lam : ℂ} {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (jordanBlock lam m) ↔ lam ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_jordanBlock]
  exact pow_ne_zero_iff (by omega)

/-- Subtracting `lam • 1` from `jordanBlock lam m` yields the nilpotent Jordan block
`jordanBlock 0 m`. -/
@[simp] theorem jordanBlock_sub_smul_one (lam : ℂ) (m : ℕ) :
    jordanBlock lam m - lam • (1 : Matrix (Fin m) (Fin m) ℂ) = jordanBlock 0 m := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlock_apply, jordanBlock_apply]
  split_ifs <;> simp

/-- Adding `lam • 1` to `jordanBlock 0 m` yields `jordanBlock lam m`. -/
@[simp] theorem jordanBlock_zero_add_smul_one (lam : ℂ) (m : ℕ) :
    jordanBlock 0 m + lam • (1 : Matrix (Fin m) (Fin m) ℂ) = jordanBlock lam m := by
  rw [← jordanBlock_sub_smul_one lam m, sub_add_cancel]

/-- Applying complex conjugation entrywise to `jordanBlock lam m` yields
`jordanBlock (star lam) m`. -/
theorem jordanBlock_map_star (lam : ℂ) (m : ℕ) :
    (jordanBlock lam m).map star = jordanBlock (star lam) m := by
  ext i j
  simp only [Matrix.map_apply, jordanBlock_apply]
  split_ifs <;> simp

private lemma jordanBlock_zero_pow_entry (m k : ℕ) (i j : Fin m) :
    (jordanBlock 0 m ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hij : i.val + (k + 1) = j.val
    · rw [ite_eq_left hij]
      have hl_lt : i.val + k < m := by omega
      let l₀ : Fin m := ⟨i.val + k, hl_lt⟩
      rw [Finset.sum_eq_single l₀]
      · have hne : l₀ ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [l₀] at hv
          omega
        simp [l₀, ih, jordanBlock_apply, hne, show l₀.val + 1 = j.val by omega]
      · intro l _ hll₀
        have hl_ne : i.val + k ≠ l.val := fun h ↦ hll₀ (Fin.ext h.symm)
        simp [ih, hl_ne]
      · intro hl₀
        exact (hl₀ (Finset.mem_univ l₀)).elim
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ih]
      split_ifs with hl
      · have hne : l ≠ j ∨ l.val + 1 ≠ j.val := by omega
        by_cases hlj : l = j
        · subst hlj
          simp [jordanBlock_apply]
        · have hsup : l.val + 1 ≠ j.val := by omega
          simp [jordanBlock_apply, hlj, hsup]
      · rw [zero_mul]

/-- The `m`-th power of `jordanBlock 0 m` vanishes. -/
@[simp] theorem jordanBlock_zero_pow_self (m : ℕ) : jordanBlock 0 m ^ m = 0 := by
  ext i j
  rw [jordanBlock_zero_pow_entry, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  omega

private lemma isNilpotent_jordanBlock_zero_aux (m : ℕ) : IsNilpotent (jordanBlock 0 m) :=
  ⟨m, jordanBlock_zero_pow_self m⟩

/-- Reindexing the blocks of a `jordanMatrix` along `σ : Fin r' ≃ Fin r` preserves the matrix. -/
theorem jordanMatrix_reindex_blocks {r r' m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (σ : Fin r' ≃ Fin r) :
    jordanMatrix (μ ∘ σ) (s ∘ σ) ((Equiv.sigmaCongrLeft σ).trans e) = jordanMatrix μ s e := by
  ext i j
  let e' := (Equiv.sigmaCongrLeft σ).trans e
  obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e'.surjective i
  obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e'.surjective j
  rcases eq_or_ne b₁ b₂ with rfl | hb
  · have hleft : jordanMatrix (μ ∘ σ) (s ∘ σ) e' (e' ⟨b₁, p₁⟩) (e' ⟨b₁, p₂⟩) =
        jordanBlock ((μ ∘ σ) b₁) ((s ∘ σ) b₁) p₁ p₂ :=
      jordanMatrix_apply_equiv (μ ∘ σ) (s ∘ σ) e' b₁ p₁ p₂
    have hright : jordanMatrix μ s e (e ⟨σ b₁, p₁⟩) (e ⟨σ b₁, p₂⟩) =
        jordanBlock (μ (σ b₁)) (s (σ b₁)) p₁ p₂ :=
      jordanMatrix_apply_equiv μ s e (σ b₁) p₁ p₂
    rw [hleft]
    change _ = jordanMatrix μ s e (e ⟨σ b₁, p₁⟩) (e ⟨σ b₁, p₂⟩)
    rw [hright]
    rfl
  · rw [jordanMatrix_apply_equiv_of_ne (μ ∘ σ) (s ∘ σ) e' hb]
    change 0 = jordanMatrix μ s e (e ⟨σ b₁, p₁⟩) (e ⟨σ b₂, p₂⟩)
    rw [jordanMatrix_apply_equiv_of_ne μ s e (σ.injective.ne hb)]

/-- A `jordanMatrix` is the reindexing of `Matrix.blockDiagonal'` of its `jordanBlock`s. -/
theorem jordanMatrix_eq_reindex_blockDiagonal' {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    jordanMatrix μ s e =
      (Matrix.blockDiagonal' fun b : Fin r ↦ jordanBlock (μ b) (s b)).reindex e e := by
  ext i j
  obtain ⟨⟨b₁, p₁⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b₂, p₂⟩, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rcases eq_or_ne b₁ b₂ with rfl | hb
  · rw [jordanMatrix_apply_equiv, Matrix.blockDiagonal'_apply_eq]
  · rw [jordanMatrix_apply_equiv_of_ne μ s e hb, Matrix.blockDiagonal'_apply_ne _ _ _ hb]

/-- The determinant of `jordanMatrix μ s e` is the product `∏ b, (μ b) ^ (s b)`. -/
@[simp] theorem det_jordanMatrix {r m : ℕ} (μ : Fin r → ℂ) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    (jordanMatrix μ s e).det = ∏ b : Fin r, (μ b) ^ (s b) := by
  have hbt : (jordanMatrix μ s e).BlockTriangular (fun i ↦ (e.symm i).1) := by
    intro i j hij
    have hne : (e.symm i).1 ≠ (e.symm j).1 := ne_of_gt hij
    rw [jordanMatrix_apply, dite_eq_right hne]
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  let eb : Fin (s b) ≃ {i : Fin m // (e.symm i).1 = b} :=
    { toFun := fun p ↦ ⟨e ⟨b, p⟩, by simp⟩
      invFun := fun i ↦ Fin.cast (congrArg s i.property) (e.symm i.val).2
      left_inv := fun p ↦ Fin.ext (by
        have hv : (e.symm (e ⟨b, p⟩)).2.val = p.val :=
          congrArg (fun y : Σ c : Fin r, Fin (s c) ↦ y.2.val) (e.symm_apply_apply _)
        simpa using hv)
      right_inv := fun i ↦ Subtype.ext (by
        have hpair : ∀ (z : Σ c : Fin r, Fin (s c)) (hz : z.1 = b),
            (⟨b, Fin.cast (congrArg s hz) z.2⟩ : Σ c : Fin r, Fin (s c)) = z := by
          rintro ⟨c, q⟩ rfl
          rfl
        dsimp only
        rw [hpair (e.symm i.val) i.property, e.apply_symm_apply]) }
  have hsub : ((jordanMatrix μ s e).toSquareBlock (fun i ↦ (e.symm i).1) b).reindex
      eb.symm eb.symm = jordanBlock (μ b) (s b) := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.toSquareBlock_def, eb, Equiv.coe_fn_mk]
    exact jordanMatrix_apply_equiv μ s e b p q
  rw [← Matrix.det_reindex_self eb.symm, hsub, det_jordanBlock]

/-- A `jordanMatrix` with positive block sizes (`∀ b, 1 ≤ s b`) is a unit iff every
eigenvalue `μ b` is nonzero. -/
theorem isUnit_jordanMatrix_iff {r m : ℕ} {μ : Fin r → ℂ} {s : Fin r → ℕ}
    (hs : ∀ b, 1 ≤ s b) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    IsUnit (jordanMatrix μ s e) ↔ ∀ b, μ b ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_jordanMatrix,
    Finset.prod_ne_zero_iff]
  refine ⟨fun h b ↦ ?_, fun h b _ ↦ pow_ne_zero (s b) (h b)⟩
  have hb := h b (Finset.mem_univ b)
  exact (pow_ne_zero_iff (by have := hs b; omega)).mp hb

end JordanAPI

/-! ### Complex Jordan Normal Form -/

section JordanNormalForm

private theorem maxGenEigenspace_ne_bot_iff_hasEigenvalue {n : ℕ}
    (f : Module.End ℂ (Fin n → ℂ)) (μ : ℂ) :
    f.maxGenEigenspace μ ≠ ⊥ ↔ f.HasEigenvalue μ := by
  constructor
  · intro hne
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
    exact Module.End.hasEigenvalue_of_hasGenEigenvalue hne
  · intro heig hbot
    apply heig
    rw [← le_bot_iff, ← hbot]
    exact Module.End.eigenspace_le_maxGenEigenspace

/-- **Complex Jordan Normal Form**: every square matrix `A : Matrix (Fin n) (Fin n) ℂ` is
conjugate by an element of `GL (Fin n) ℂ` to a block-diagonal Jordan matrix `jordanMatrix μ s e`
with all block sizes `s b ≥ 1`. -/
theorem exists_isConj_jordanMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (r : ℕ) (μ : Fin r → ℂ) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin n)
      (P : GeneralLinearGroup (Fin n) ℂ),
      (∀ b, 1 ≤ s b) ∧ P.val * A * P⁻¹.val = jordanMatrix μ s e := by
  let f : Module.End ℂ (Fin n → ℂ) := A.mulVecLin
  have htop : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  have hind : iSupIndep f.maxGenEigenspace := Module.End.independent_maxGenEigenspace f
  have hIntAll : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let Λ := {μ : ℂ // f.maxGenEigenspace μ ≠ ⊥}
  have hInt : DirectSum.IsInternal (fun μ : Λ ↦ f.maxGenEigenspace μ.val) :=
    DirectSum.isInternal_ne_bot_iff.mpr hIntAll
  have hfin_set : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}.Finite := by
    have hset : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥} = {μ : ℂ | f.HasEigenvalue μ} := by
      ext μ
      exact maxGenEigenspace_ne_bot_iff_hasEigenvalue f μ
    rw [hset]
    exact f.finite_hasEigenvalue
  let _instFinΛ : Fintype Λ := hfin_set.fintype
  let hmaps (μ : Λ) : Set.MapsTo (f - μ.val • (1 : Module.End ℂ (Fin n → ℂ)))
      (f.maxGenEigenspace μ.val) (f.maxGenEigenspace μ.val) :=
    Module.End.mapsTo_genEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ.val) μ.val ⊤
  let N (μ : Λ) : Module.End ℂ (f.maxGenEigenspace μ.val) :=
    (f - μ.val • (1 : Module.End ℂ (Fin n → ℂ))).restrict (hmaps μ)
  have hN (μ : Λ) : IsNilpotent (N μ) :=
    Module.End.isNilpotent_restrict_genEigenspace_top f μ.val (hmaps μ)
  choose ι instFinι hc using fun μ : Λ ↦ Module.End.exists_jordanChainBasis (hN μ)
  let c (μ : Λ) : (N μ).JordanChainBasis (ι μ) := Classical.choice (hc μ)
  let revEquiv (k : ℕ) : Fin k ≃ Fin k := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let v (μ : Λ) : Module.Basis (Σ i : ι μ, Fin ((c μ).len i)) ℂ (f.maxGenEigenspace μ.val) :=
    (c μ).basis.reindex (Equiv.sigmaCongrRight fun _ ↦ revEquiv _)
  let Bcoll := hInt.collectedBasis v
  let B := Σ μ : Λ, ι μ
  let _instFinB : Fintype B := inferInstance
  let r : ℕ := Fintype.card B
  let eB : Fin r ≃ B := (Fintype.equivFin B).symm
  let μblk (b : Fin r) : ℂ := (eB b).1.val
  let sblk (b : Fin r) : ℕ := (c (eB b).1).len (eB b).2
  let eSigma : (Σ b : Fin r, Fin (sblk b)) ≃ (Σ μ : Λ, Σ i : ι μ, Fin ((c μ).len i)) :=
    (Equiv.sigmaCongrLeft eB).trans (Equiv.sigmaAssoc fun μ i ↦ Fin ((c μ).len i))
  let bBlk : Module.Basis (Σ b : Fin r, Fin (sblk b)) ℂ (Fin n → ℂ) :=
    Bcoll.reindex eSigma.symm
  have hcard : Fintype.card (Σ b : Fin r, Fin (sblk b)) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis bBlk, Module.finrank_fin_fun, Fintype.card_fin]
  let e : (Σ b : Fin r, Fin (sblk b)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let bFin : Module.Basis (Fin n) ℂ (Fin n → ℂ) := bBlk.reindex e
  have hbBlk_apply (b : Fin r) (q : Fin (sblk b)) :
      bBlk ⟨b, q⟩ = (v (eB b).1 ⟨(eB b).2, q⟩ : Fin n → ℂ) := by
    simp only [bBlk, Module.Basis.reindex_apply, Equiv.symm_symm, eSigma, Equiv.trans_apply,
      Equiv.sigmaCongrLeft_apply, Equiv.sigmaAssoc, Equiv.coe_fn_mk, Bcoll,
      DirectSum.IsInternal.collectedBasis_coe]
  have hf_bBlk (b : Fin r) (q : Fin (sblk b)) :
      f (bBlk ⟨b, q⟩) = μblk b • bBlk ⟨b, q⟩ +
        if h : 0 < q.val then bBlk ⟨b, ⟨q.val - 1, by omega⟩⟩ else 0 := by
    rw [hbBlk_apply]
    let μ := (eB b).1
    let i := (eB b).2
    let x : f.maxGenEigenspace μ.val := v μ ⟨i, q⟩
    have hq_lt : q.val < (c μ).len i := q.isLt
    have hNx : ((N μ x : f.maxGenEigenspace μ.val) : Fin n → ℂ) = f (x : Fin n → ℂ) -
        μ.val • (x : Fin n → ℂ) := by
      change ((f - μ.val • (1 : Module.End ℂ (Fin n → ℂ))) (x : Fin n → ℂ)) = _
      simp
    have hfx : f (x : Fin n → ℂ) = μ.val • (x : Fin n → ℂ) +
        ((N μ x : f.maxGenEigenspace μ.val) : Fin n → ℂ) := by
      rw [hNx, add_sub_cancel]
    have hx_rev : x = (c μ).basis ⟨i, q.rev⟩ := by
      simp [x, v, Module.Basis.reindex_apply, revEquiv]
    have hNx_val : N μ x = if h : 0 < q.val then
        v μ ⟨i, ⟨q.val - 1, by have := hq_lt; omega⟩⟩ else 0 := by
      rw [hx_rev, (c μ).apply_basis]
      have hrev_val : q.rev.val = (c μ).len i - (q.val + 1) := Fin.val_rev q
      by_cases hq : 0 < q.val
      · have hlt : q.rev.val + 1 < (c μ).len i := by omega
        rw [dite_eq_left hq, dite_eq_left hlt]
        have hidx : (⟨q.rev.val + 1, hlt⟩ : Fin ((c μ).len i)) =
            (⟨q.val - 1, by have := hq_lt; omega⟩ : Fin ((c μ).len i)).rev :=
          Fin.ext (by
            have h1 : (⟨q.val - 1, by have := hq_lt; omega⟩ : Fin ((c μ).len i)).rev.val =
                (c μ).len i - (q.val - 1 + 1) := Fin.val_rev _
            dsimp only
            omega)
        have hv_eq : v μ ⟨i, ⟨q.val - 1, by have := hq_lt; omega⟩⟩ =
            (c μ).basis ⟨i, ⟨q.rev.val + 1, hlt⟩⟩ := by
          simp only [v, Module.Basis.reindex_apply, Equiv.sigmaCongrRight_symm,
            Equiv.sigmaCongrRight_apply]
          change (c μ).basis ⟨i, (revEquiv ((c μ).len i)).symm
              ⟨q.val - 1, by have := hq_lt; omega⟩⟩ = _
          rw [show (revEquiv ((c μ).len i)).symm ⟨q.val - 1, by have := hq_lt; omega⟩ =
              ⟨q.rev.val + 1, hlt⟩ from hidx.symm]
        exact hv_eq.symm
      · have hge : ¬ q.rev.val + 1 < (c μ).len i := by omega
        rw [dite_eq_right hq, dite_eq_right hge]
    rw [hfx, hNx_val]
    split_ifs with hq
    · rw [← hbBlk_apply b ⟨q.val - 1, by omega⟩, ← hbBlk_apply b q]
    · rw [Submodule.coe_zero, ← hbBlk_apply b q]
  have hmat : LinearMap.toMatrix bFin bFin f = jordanMatrix μblk sblk e := by
    ext p_fin q_fin
    obtain ⟨⟨b₁, p⟩, rfl⟩ := e.surjective p_fin
    obtain ⟨⟨b₂, q⟩, rfl⟩ := e.surjective q_fin
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, hf_bBlk b₂ q, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply]
    rcases eq_or_ne b₁ b₂ with rfl | hb
    · rw [jordanMatrix_apply_equiv]
      have hdiag : (if (⟨b₁, p⟩ : Σ b : Fin r, Fin (sblk b)) = ⟨b₁, q⟩ then (1 : ℂ) else 0) =
          if p = q then 1 else 0 := by
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; exact eq_of_heq (Sigma.mk.inj h1).2
        · exfalso; apply h1; subst h2; rfl
        · rfl
      rw [hdiag]
      by_cases hq : 0 < q.val
      · rw [dite_eq_left hq, Module.Basis.repr_self, Finsupp.single_apply]
        have hsup : (if (⟨b₁, p⟩ : Σ b : Fin r, Fin (sblk b)) = ⟨b₁, ⟨q.val - 1, by omega⟩⟩ then
            (1 : ℂ) else 0) = if p.val + 1 = q.val then 1 else 0 := by
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2
            have hpq : p = (⟨q.val - 1, by omega⟩ : Fin (sblk b₁)) :=
              eq_of_heq (Sigma.mk.inj h1).2
            have hv : p.val = q.val - 1 := congrArg Fin.val hpq
            omega
          · exfalso; apply h1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
          · rfl
        rw [hsup, jordanBlock_apply]
        by_cases hpq : p = q
        · subst hpq
          simp
        · by_cases h1 : p.val + 1 = q.val <;> simp [hpq, h1]
      · rw [dite_eq_right hq, map_zero, zero_apply, add_zero, jordanBlock_apply]
        have hsup : ¬ p.val + 1 = q.val := by omega
        by_cases hpq : p = q <;> simp [hpq, hsup]
    · rw [jordanMatrix_apply_equiv_of_ne μblk sblk e hb]
      have hne1 : (⟨b₁, p⟩ : Σ b : Fin r, Fin (sblk b)) ≠ ⟨b₂, q⟩ := fun h ↦
        hb (congrArg Sigma.fst h)
      rw [ite_eq_right hne1, mul_zero, zero_add]
      split_ifs with hq
      · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
        intro h
        exact hb (congrArg Sigma.fst h)
      · simp
  obtain ⟨P, hP⟩ := exists_gl_conj_of_toMatrix_eq bFin hmat
  exact ⟨r, μblk, sblk, e, P, fun b ↦ (c (eB b).1).len_pos (eB b).2, hP⟩

end JordanNormalForm

/-! ### Unipotent Jordan Normal Form -/

section UnipotentJordanNormalForm

theorem exists_isConj_unipotent_jordanNormalForm {n : ℕ} (A : GeneralLinearGroup (Fin n) ℂ)
    (hA : LinearMap.GeneralLinearGroup.IsUnipotent (GeneralLinearGroup.toLin A)) :
    ∃ (m₀ k : ℕ) (m : Fin k → ℕ)
      (e : (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≃ Fin n)
      (S : GeneralLinearGroup (Fin n) ℂ),
      (∀ i, 2 ≤ m i) ∧
      S.val * A.val * S⁻¹.val =
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0
          (Matrix.blockDiagonal' fun i : Fin k ↦ jordanBlock 1 (m i))).reindex e e := by
  have hnil_end : IsNilpotent (A.val - 1).mulVecLin := by
    have hnil := (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff (Fin n) ℂ A).mp hA
    exact hnil.map Matrix.toLinAlgEquiv'
  let N : Module.End ℂ (Fin n → ℂ) := (A.val - 1).mulVecLin
  obtain ⟨ι, _instFinι, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hnil_end
  classical
  let ι₀ := {i : ι // c.len i = 1}
  let ι₁ := {i : ι // 2 ≤ c.len i}
  let m₀ : ℕ := Fintype.card ι₀
  let k : ℕ := Fintype.card ι₁
  let e₀ : Fin m₀ ≃ ι₀ := (Fintype.equivFin ι₀).symm
  let e₁ : Fin k ≃ ι₁ := (Fintype.equivFin ι₁).symm
  let m : Fin k → ℕ := fun i ↦ c.len (e₁ i).val
  have hm : ∀ i, 2 ≤ m i := fun i ↦ (e₁ i).property
  let revEquiv (r : ℕ) : Fin r ≃ Fin r := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  let eIdx0 : (Fin m₀ ⊕ Σ j : ι₁, Fin (c.len j.val)) ≃ (Σ i : ι, Fin (c.len i)) :=
    { toFun := Sum.elim (fun a ↦ ⟨(e₀ a).val, Fin.cast (e₀ a).property.symm 0⟩)
        (fun p ↦ ⟨p.1.val, p.2⟩)
      invFun := fun p ↦ if h : c.len p.1 = 1 then Sum.inl (e₀.symm ⟨p.1, h⟩)
        else Sum.inr ⟨⟨p.1, by have := c.len_pos p.1; omega⟩, p.2⟩
      left_inv := fun x ↦ by
        rcases x with a | ⟨⟨j, hj⟩, q⟩
        · have h1 : c.len (e₀ a).val = 1 := (e₀ a).property
          rw [Sum.elim_inl]
          dsimp only
          rw [dite_eq_left h1]
          simp
        · have hne : c.len j ≠ 1 := by omega
          rw [Sum.elim_inr]
          dsimp only
          rw [dite_eq_right hne]
      right_inv := fun ⟨i, q⟩ ↦ by
        by_cases h1 : c.len i = 1
        · dsimp only
          rw [dite_eq_left h1, Sum.elim_inl]
          have hpair : ∀ (u : ι₀) (hu : u.val = i),
              (⟨u.val, Fin.cast u.property.symm (0 : Fin 1)⟩ : Σ t : ι, Fin (c.len t)) =
                  ⟨i, q⟩ := by
            rintro ⟨u, hu⟩ rfl
            congr 1
            exact Fin.ext (by simp; omega)
          exact hpair (e₀ (e₀.symm ⟨i, h1⟩)) (congrArg Subtype.val (e₀.apply_symm_apply _))
        · dsimp only
          rw [dite_eq_right h1, Sum.elim_inr] }
  let eIdx1 : (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≃ (Fin m₀ ⊕ Σ j : ι₁, Fin (c.len j.val)) :=
    (Equiv.refl (Fin m₀)).sumCongr
      ((Equiv.sigmaCongrRight fun i ↦ revEquiv (m i)).trans
        (Equiv.sigmaCongrLeft (β := fun j : ι₁ ↦ Fin (c.len j.val)) e₁))
  let eIdx : (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≃ (Σ i : ι, Fin (c.len i)) :=
    eIdx1.trans eIdx0
  let bSum : Module.Basis (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ℂ (Fin n → ℂ) :=
    c.basis.reindex eIdx.symm
  have hcard : Fintype.card (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis bSum, Module.finrank_fin_fun, Fintype.card_fin]
  let e : (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≃ Fin n := Fintype.equivOfCardEq hcard
  let bFin : Module.Basis (Fin n) ℂ (Fin n → ℂ) := bSum.reindex e
  have hA_eq : A.val.mulVecLin = (1 : Module.End ℂ (Fin n → ℂ)) + N := by
    change A.val.mulVecLin = LinearMap.id + (A.val - 1).mulVecLin
    rw [← Matrix.mulVecLin_one, ← map_add]
    congr 1
    abel
  have hbSum_inl (a : Fin m₀) : A.val.mulVecLin (bSum (Sum.inl a)) = bSum (Sum.inl a) := by
    have hb : bSum (Sum.inl a) = c.basis ⟨(e₀ a).val, Fin.cast (e₀ a).property.symm 0⟩ := by
      simp [bSum, Module.Basis.reindex_apply, eIdx, eIdx1, eIdx0]
    rw [hA_eq, LinearMap.add_apply, one_apply_eq_self, hb, c.apply_basis]
    have hnot : ¬ (Fin.cast (e₀ a).property.symm (0 : Fin 1)).val + 1 < c.len (e₀ a).val := by
      have := (e₀ a).property
      simp only [Fin.val_cast, Fin.val_zero]
      omega
    rw [dite_eq_right hnot, add_zero]
  have hbSum_inr (i : Fin k) (q : Fin (m i)) :
      A.val.mulVecLin (bSum (Sum.inr ⟨i, q⟩)) = bSum (Sum.inr ⟨i, q⟩) +
        if h : 0 < q.val then bSum (Sum.inr ⟨i, ⟨q.val - 1, by omega⟩⟩) else 0 := by
    have hb : bSum (Sum.inr ⟨i, q⟩) = c.basis ⟨(e₁ i).val, q.rev⟩ := by
      simp [bSum, Module.Basis.reindex_apply, eIdx, eIdx1, eIdx0, revEquiv]
    rw [hA_eq, LinearMap.add_apply, one_apply_eq_self, hb, c.apply_basis]
    have hrev_val : q.rev.val = m i - (q.val + 1) := Fin.val_rev q
    by_cases hq : 0 < q.val
    · have hlt : q.rev.val + 1 < c.len (e₁ i).val := by change q.rev.val + 1 < m i; omega
      rw [dite_eq_left hq, dite_eq_left hlt]
      congr 1
      have hidx : (⟨q.rev.val + 1, hlt⟩ : Fin (c.len (e₁ i).val)) =
          (⟨q.val - 1, by omega⟩ : Fin (m i)).rev :=
        Fin.ext (by
          have h1 : (⟨q.val - 1, by omega⟩ : Fin (m i)).rev.val = m i - (q.val - 1 + 1) :=
              Fin.val_rev _
          dsimp only
          change q.rev.val + 1 = (⟨q.val - 1, _⟩ : Fin (m i)).rev.val
          omega)
      have hb_prev : bSum (Sum.inr ⟨i, ⟨q.val - 1, by omega⟩⟩) =
          c.basis ⟨(e₁ i).val, ⟨q.rev.val + 1, hlt⟩⟩ := by
        simp only [bSum, Module.Basis.reindex_apply, Equiv.symm_symm, eIdx, Equiv.trans_apply,
          eIdx1, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sigmaCongrRight_apply, revEquiv,
          Equiv.coe_fn_mk, eIdx0, Sum.elim_inr]
        rw [← hidx]
        rfl
      exact hb_prev.symm
    · have hge : ¬ q.rev.val + 1 < c.len (e₁ i).val := by change ¬ q.rev.val + 1 < m i; omega
      rw [dite_eq_right hq, dite_eq_right hge]
  let tgt : Matrix (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0
      (Matrix.blockDiagonal' fun i : Fin k ↦ jordanBlock 1 (m i))
  have hmatSum : LinearMap.toMatrix bSum bSum A.val.mulVecLin = tgt := by
    ext x y
    rcases x with a₁ | ⟨i₁, p⟩ <;> rcases y with a₂ | ⟨i₂, q⟩
    · rw [LinearMap.toMatrix_apply, hbSum_inl, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [tgt, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp
      · simp [ha]
    · rw [LinearMap.toMatrix_apply, hbSum_inr, map_add, add_apply,
        Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (by simp)]
      simp only [tgt, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_add]
      split_ifs with hq
      · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (by simp)]
      · simp
    · rw [LinearMap.toMatrix_apply, hbSum_inl, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right (by simp)]
      simp only [tgt, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [LinearMap.toMatrix_apply, hbSum_inr, map_add, add_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      simp only [tgt, Matrix.fromBlocks_apply₂₂]
      rcases eq_or_ne i₁ i₂ with rfl | hi
      · rw [Matrix.blockDiagonal'_apply_eq, jordanBlock_apply]
        have hdiag : (if (Sum.inr ⟨i₁, p⟩ : Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) = Sum.inr ⟨i₁, q⟩
            then (1 : ℂ) else 0) = if p = q then 1 else 0 := by
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2
            exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h1)).2
          · exfalso; apply h1; subst h2; rfl
          · rfl
        rw [hdiag]
        by_cases hq : 0 < q.val
        · rw [dite_eq_left hq, Module.Basis.repr_self, Finsupp.single_apply]
          have hsup : (if (Sum.inr ⟨i₁, p⟩ : Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) =
              Sum.inr ⟨i₁, ⟨q.val - 1, by omega⟩⟩ then (1 : ℂ) else 0) =
              if p.val + 1 = q.val then 1 else 0 := by
            split_ifs with h1 h2 h2
            · rfl
            · exfalso; apply h2
              have hpq : p = (⟨q.val - 1, by omega⟩ : Fin (m i₁)) :=
                eq_of_heq (Sigma.mk.inj (Sum.inr.inj h1)).2
              have hv : p.val = q.val - 1 := congrArg Fin.val hpq
              omega
            · exfalso; apply h1
              exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega))))
            · rfl
          rw [hsup]
          by_cases hpq : p = q
          · subst hpq; simp
          · by_cases h1 : p.val + 1 = q.val <;> simp [hpq, h1]
        · rw [dite_eq_right hq, map_zero, zero_apply, add_zero]
          have hsup : ¬ p.val + 1 = q.val := by omega
          by_cases hpq : p = q <;> simp [hpq, hsup]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi]
        have hne1 : (Sum.inr ⟨i₁, p⟩ : Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≠ Sum.inr ⟨i₂, q⟩ :=
          fun h ↦ hi (congrArg Sigma.fst (Sum.inr.inj h))
        rw [ite_eq_right hne1, zero_add]
        split_ifs with hq
        · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
          intro h
          exact hi (congrArg Sigma.fst (Sum.inr.inj h))
        · simp
  have hmatFin : LinearMap.toMatrix bFin bFin A.val.mulVecLin = tgt.reindex e e := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, ← hmatSum, LinearMap.toMatrix_apply]
  obtain ⟨S, hS⟩ := exists_gl_conj_of_toMatrix_eq bFin hmatFin
  exact ⟨m₀, k, m, e, S, hm, hS⟩

/-- **Unipotent Jordan Normal Form** (`jordanMatrix` form): every unipotent matrix `A : GL n ℂ`
is conjugate in `GL n ℂ` to `fromBlocks 1 0 0 (jordanMatrix (fun _ ↦ 1) m e₁)` reindexed by `e`,
with all block sizes `m i ≥ 2`. -/
theorem exists_isConj_unipotent_jordanMatrix {n : ℕ} (A : GeneralLinearGroup (Fin n) ℂ)
    (hA : LinearMap.GeneralLinearGroup.IsUnipotent (GeneralLinearGroup.toLin A)) :
    ∃ (m₀ k M : ℕ) (m : Fin k → ℕ) (e₁ : (Σ i : Fin k, Fin (m i)) ≃ Fin M)
      (e : (Fin m₀ ⊕ Fin M) ≃ Fin n) (S : GeneralLinearGroup (Fin n) ℂ),
      (∀ i, 2 ≤ m i) ∧
      S.val * A.val * S⁻¹.val =
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0
          (jordanMatrix (fun _ ↦ 1) m e₁)).reindex e e := by
  obtain ⟨m₀, k, m, e, S, hm, hS⟩ := exists_isConj_unipotent_jordanNormalForm A hA
  let M : ℕ := Fintype.card (Σ i : Fin k, Fin (m i))
  let e₁ : (Σ i : Fin k, Fin (m i)) ≃ Fin M := Fintype.equivFin _
  let e' : (Fin m₀ ⊕ Fin M) ≃ Fin n := ((Equiv.refl (Fin m₀)).sumCongr e₁.symm).trans e
  refine ⟨m₀, k, M, m, e₁, e', S, hm, hS.trans ?_⟩
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : ∀ x : Fin n, e.symm x = (Equiv.refl (Fin m₀) |>.sumCongr e₁.symm) (e'.symm x) :=
    fun x ↦ by simp [e']
  rcases hxi : e'.symm i with a₁ | b₁ <;> rcases hxj : e'.symm j with a₂ | b₂
  · have hei : e.symm i = Sum.inl a₁ := by rw [hsymm, hxi]; rfl
    have hej : e.symm j = Sum.inl a₂ := by rw [hsymm, hxj]; rfl
    rw [hei, hej]
    simp
  · have hei : e.symm i = Sum.inl a₁ := by rw [hsymm, hxi]; rfl
    have hej : e.symm j = Sum.inr (e₁.symm b₂) := by rw [hsymm, hxj]; rfl
    rw [hei, hej]
    simp
  · have hei : e.symm i = Sum.inr (e₁.symm b₁) := by rw [hsymm, hxi]; rfl
    have hej : e.symm j = Sum.inl a₂ := by rw [hsymm, hxj]; rfl
    rw [hei, hej]
    simp
  · have hei : e.symm i = Sum.inr (e₁.symm b₁) := by rw [hsymm, hxi]; rfl
    have hej : e.symm j = Sum.inr (e₁.symm b₂) := by rw [hsymm, hxj]; rfl
    rw [hei, hej, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
      jordanMatrix_eq_reindex_blockDiagonal', Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Corollary of `exists_isConj_unipotent_jordanNormalForm` assuming `IsNilpotent (A.1 - 1)`. -/
theorem exists_isConj_jordanNormalForm_of_isNilpotent_sub_one {n : ℕ}
    (A : GeneralLinearGroup (Fin n) ℂ) (hA : IsNilpotent (A.val - 1)) :
    ∃ (m₀ k : ℕ) (m : Fin k → ℕ)
      (e : (Fin m₀ ⊕ Σ i : Fin k, Fin (m i)) ≃ Fin n)
      (S : GeneralLinearGroup (Fin n) ℂ),
      (∀ i, 2 ≤ m i) ∧
      S.val * A.val * S⁻¹.val =
        (Matrix.fromBlocks (1 : Matrix (Fin m₀) (Fin m₀) ℂ) 0 0
          (Matrix.blockDiagonal' fun i : Fin k ↦ jordanBlock 1 (m i))).reindex e e :=
  exists_isConj_unipotent_jordanNormalForm A
    ((LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff (Fin n) ℂ A).mpr hA)

end UnipotentJordanNormalForm

/-! ### Nilpotent kernel-power conjugacy, exponential, star-inverse, and scaling lemmas -/

section JordanConjugacy

/-- Two nilpotent `n × n` complex matrices whose powers have equal kernel dimensions are conjugate
in `GL n ℂ`. -/
theorem exists_isConj_of_finrank_ker_pow_eq {n : ℕ} {N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsNilpotent N₁) (h₂ : IsNilpotent N₂)
    (hker : ∀ k : ℕ, Module.finrank ℂ (LinearMap.ker (Matrix.toLin' N₁ ^ k)) =
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' N₂ ^ k))) :
    ∃ P : GeneralLinearGroup (Fin n) ℂ, P.val * N₁ * P⁻¹.val = N₂ := by
  have h₁' : IsNilpotent N₁.mulVecLin := h₁.map Matrix.toLinAlgEquiv'
  have h₂' : IsNilpotent N₂.mulVecLin := h₂.map Matrix.toLinAlgEquiv'
  obtain ⟨e, he⟩ := (Module.End.exists_linearEquiv_conj_eq_iff h₁' h₂').mpr hker
  exact exists_gl_conj_of_linearEquiv_conj e he

/-- The dimension of `ker ((toLin' (jordanBlock 0 m)) ^ k)` equals `min k m`. -/
@[simp] theorem finrank_ker_pow_jordanBlock_zero (m k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (jordanBlock 0 m) ^ k)) = min k m := by
  have hmem (v : Fin m → ℂ) : v ∈ LinearMap.ker (Matrix.toLin' (jordanBlock 0 m) ^ k) ↔
      ∀ j : Fin m, k ≤ j.val → v j = 0 := by
    change v ∈ LinearMap.ker ((jordanBlock 0 m).mulVecLin ^ k) ↔ _
    rw [LinearMap.mem_ker, ← Matrix.mulVecLin_pow, Matrix.mulVecLin_apply]
    constructor
    · intro hv j hj
      have hj_lt : j.val - k + k = j.val := by omega
      let i : Fin m := ⟨j.val - k, by omega⟩
      have hi := congrFun hv i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      have hterm : ∑ r : Fin m, (jordanBlock 0 m ^ k) i r * v r = v j := by
        rw [Finset.sum_eq_single j]
        · rw [jordanBlock_zero_pow_entry, ite_eq_left (by dsimp only [i]; omega), one_mul]
        · intro r _ hrj
          have hne : i.val + k ≠ r.val := fun h ↦ hrj (Fin.ext (by dsimp only [i] at h; omega))
          rw [jordanBlock_zero_pow_entry, ite_eq_right hne, zero_mul]
        · intro hj_mem
          exact (hj_mem (Finset.mem_univ j)).elim
      rwa [hterm] at hi
    · intro hv
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [jordanBlock_zero_pow_entry]
      split_ifs with hij
      · rw [one_mul, hv j (by omega)]
      · rw [zero_mul]
  let φ : LinearMap.ker (Matrix.toLin' (jordanBlock 0 m) ^ k) ≃ₗ[ℂ] (Fin (min k m) → ℂ) :=
    { toFun := fun v i ↦ v.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right k m)⟩
      invFun := fun w ↦ ⟨fun j ↦ if h : j.val < min k m then w ⟨j.val, h⟩ else 0,
        (hmem _).mpr fun j hj ↦ dite_eq_right (by omega)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j.val < min k m
        · simp [hj]
        · have h1 : (if h : j.val < min k m then v.val ⟨j.val, lt_of_lt_of_le h (min_le_right k m)⟩
              else 0) = 0 := dite_eq_right hj
          exact h1.trans ((hmem v.val).mp v.property j (by have := j.isLt; omega)).symm)
      right_inv := fun w ↦ funext fun i ↦ by simp [i.isLt] }
  rw [φ.finrank_eq, Module.finrank_fin_fun]

/-- For the nilpotent Jordan block `jordanBlock 0 m`, the analytic matrix exponential
`NormedSpace.exp` coincides with the algebraic nilpotent exponential `IsNilpotent.exp`. -/
theorem exp_jordanBlock_zero_eq_nilpotentExp (m : ℕ) :
    NormedSpace.exp (jordanBlock 0 m) = IsNilpotent.exp (jordanBlock 0 m) := by
  rw [NormedSpace.exp_eq_tsum_rat, IsNilpotent.exp_eq_sum (jordanBlock_zero_pow_self m)]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [pow_eq_zero_of_le hk (jordanBlock_zero_pow_self m), smul_zero]

/-- The matrix exponential `NormedSpace.exp (jordanBlock 0 m)` is conjugate in `GL m ℂ` to the
unipotent Jordan block `jordanBlock 1 m`. -/
theorem exists_isConj_exp_jordanBlock_zero (m : ℕ) :
    ∃ P : GeneralLinearGroup (Fin m) ℂ,
      P.val * NormedSpace.exp (jordanBlock 0 m) * P⁻¹.val = jordanBlock 1 m := by
  let J := jordanBlock 0 m
  let f : Module.End ℂ (Fin m → ℂ) := J.mulVecLin
  have hf_pow : f ^ m = 0 := by
    rw [← Matrix.mulVecLin_pow, jordanBlock_zero_pow_self, Matrix.mulVecLin_zero]
  have hf : IsNilpotent f := ⟨m, hf_pow⟩
  have hker (k : ℕ) :
      Module.finrank ℂ (LinearMap.ker (f ^ k)) =
        Module.finrank ℂ (LinearMap.ker ((IsNilpotent.exp f - 1) ^ k)) := by
    obtain ⟨u, hu, heq⟩ := hf.exists_commute_mul_eq_exp_sub_one
    rw [← heq, hu.mul_pow, (hu.pow_pow k k).eq, Module.End.mul_eq_comp,
      LinearMap.ker_comp_of_ker_eq_bot _
        (LinearMap.ker_eq_bot_of_injective ((Module.End.isUnit_iff _).1 (u.isUnit.pow k)).1)]
  obtain ⟨e, he⟩ := (Module.End.exists_linearEquiv_conj_eq_iff hf
    ⟨m, IsNilpotent.pow_exp_sub_one_eq_zero hf_pow⟩).2 hker
  have hmap_exp : (IsNilpotent.exp J).mulVecLin = IsNilpotent.exp f :=
    (isNilpotent_jordanBlock_zero_aux m).map_exp Matrix.toLinAlgEquiv'
  have hconj : e.symm.conj (NormedSpace.exp J).mulVecLin =
      (jordanBlock 1 m).mulVecLin := by
    rw [exp_jordanBlock_zero_eq_nilpotentExp, hmap_exp]
    have h1 : (jordanBlock 1 m).mulVecLin = f + 1 := by
      change (jordanBlock 1 m).mulVecLin = f + LinearMap.id
      rw [← jordanBlock_zero_add_smul_one 1 m, one_smul, Matrix.mulVecLin_add,
        Matrix.mulVecLin_one]
    rw [h1]
    have hexp : IsNilpotent.exp f = e.conj f + 1 := by
      rw [he, sub_add_cancel]
    have hconj_one : e.symm.conj (1 : Module.End ℂ (Fin m → ℂ)) = 1 := by
      ext v
      simp
    have hconj_self : e.symm.conj (e.conj f) = f := by
      ext v
      simp
    rw [hexp, map_add, hconj_one, hconj_self]
  exact exists_gl_conj_of_linearEquiv_conj e.symm hconj

/-- For `lam ≠ 0`, `(jordanBlock lam m)⁻¹` is conjugate in `GL m ℂ` to `jordanBlock lam⁻¹ m`. -/
theorem exists_isConj_inv_jordanBlock {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) :
    ∃ P : GeneralLinearGroup (Fin m) ℂ,
      P.val * (jordanBlock lam m)⁻¹ * P⁻¹.val = jordanBlock lam⁻¹ m := by
  let J := jordanBlock lam m
  have hJ_det : IsUnit J.det := by
    rw [det_jordanBlock, isUnit_iff_ne_zero]
    exact pow_ne_zero m hlam
  have hJ_unit : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr hJ_det
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
  have hJ_tri : J.IsUpperTriangular := isUpperTriangular_jordanBlock lam m
  let _instInvJ : Invertible J := hJ_unit.invertible
  have hJinv_tri : J⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hJ_tri
  have hJinv_diag (i : Fin m) : J⁻¹ i i = lam⁻¹ := by
    have hdiag := Matrix.inv_apply_diag_mul_of_isUpperTriangular hJ_tri i
    have hJii : J i i = lam := jordanBlock_apply_diag lam m i
    rw [hJii] at hdiag
    exact mul_right_cancel₀ hlam (hdiag.trans (inv_mul_cancel₀ hlam).symm)
  let N₁ : Matrix (Fin m) (Fin m) ℂ := J⁻¹ - lam⁻¹ • 1
  let N₂ : Matrix (Fin m) (Fin m) ℂ := jordanBlock 0 m
  have hN₁_tri : N₁.IsUpperTriangular := by
    refine hJinv_tri.sub fun i j hij ↦ ?_
    have hne : i ≠ j := ne_of_gt hij
    simp [hne]
  have hN₁_diag (i : Fin m) : N₁ i i = 0 := by
    simp [N₁, hJinv_diag i]
  have hN₁_nil : IsNilpotent N₁ :=
    Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero hN₁_tri hN₁_diag
  have hN₂_nil : IsNilpotent N₂ := isNilpotent_jordanBlock_zero_aux m
  let U : Matrix (Fin m) (Fin m) ℂ := -(lam⁻¹ • J⁻¹)
  have hU_unit : IsUnit U := by
    refine isUnit_iff_exists_inv.mpr ⟨-(lam • J), ?_⟩
    calc U * -(lam • J) = (lam * lam⁻¹) • (J⁻¹ * J) := by
          simp only [U, neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hlam, hJ_inv_mul, one_smul]
  have hN₁_fac : N₁ = U * N₂ := by
    have hJsub : J - lam • 1 = N₂ := jordanBlock_sub_smul_one lam m
    rw [← hJsub]
    calc N₁ = J⁻¹ - lam⁻¹ • 1 := rfl
      _ = -(lam⁻¹ • (J⁻¹ * J)) + (lam * lam⁻¹) • J⁻¹ := by
          rw [hJ_inv_mul, mul_inv_cancel₀ hlam, one_smul, sub_eq_neg_add]
      _ = -(lam⁻¹ • J⁻¹) * (J - lam • 1) := by
          simp only [mul_sub, neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_one, sub_neg_eq_add]
  have hcomm : Commute U N₂ := by
    have hJN : J * N₂ = N₂ * J := by
      have hJeq : J = N₂ + lam • 1 := (jordanBlock_zero_add_smul_one lam m).symm
      rw [hJeq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    have hJinvN : J⁻¹ * N₂ = N₂ * J⁻¹ := by
      calc J⁻¹ * N₂ = J⁻¹ * (N₂ * (J * J⁻¹)) := by
            rw [Matrix.mul_nonsing_inv J hJ_det, Matrix.mul_one]
        _ = J⁻¹ * ((J * N₂) * J⁻¹) := by rw [← Matrix.mul_assoc N₂ J J⁻¹, hJN]
        _ = (J⁻¹ * J) * N₂ * J⁻¹ := by simp only [Matrix.mul_assoc]
        _ = N₂ * J⁻¹ := by rw [hJ_inv_mul, Matrix.one_mul]
    simp only [U, Commute, SemiconjBy, neg_mul, mul_neg, Matrix.smul_mul, Matrix.mul_smul, hJinvN]
  have hker (k : ℕ) :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' N₁ ^ k)) =
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' N₂ ^ k)) := by
    change Module.finrank ℂ (LinearMap.ker (N₁.mulVecLin ^ k)) =
      Module.finrank ℂ (LinearMap.ker (N₂.mulVecLin ^ k))
    rw [← Matrix.mulVecLin_pow, hN₁_fac, hcomm.mul_pow, Matrix.mulVecLin_mul]
    have hUk : Function.Injective (U ^ k).mulVecLin := by
      have hUk_unit : IsUnit (U ^ k).mulVecLin :=
        (Matrix.isUnit_mulVecLin_iff).mpr (hU_unit.pow k)
      exact (Module.End.isUnit_iff _).mp hUk_unit |>.1
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hUk), ← Matrix.mulVecLin_pow]
  obtain ⟨P, hP⟩ := exists_isConj_of_finrank_ker_pow_eq hN₁_nil hN₂_nil hker
  refine ⟨P, ?_⟩
  have hshift : P.val * N₁ * P⁻¹.val = P.val * J⁻¹ * P⁻¹.val - lam⁻¹ • 1 := by
    simp only [N₁, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Units.mul_inv]
  rw [hshift] at hP
  rw [← jordanBlock_zero_add_smul_one lam⁻¹ m]
  change P.val * J⁻¹ * P⁻¹.val = N₂ + lam⁻¹ • 1
  rw [← hP, sub_add_cancel]

/-- For `lam ≠ 0`, `(jordanBlock lam m)⁻¹.map star` is conjugate in `GL m ℂ` to
`jordanBlock (star lam)⁻¹ m`. -/
theorem exists_isConj_inv_map_star_jordanBlock {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) :
    ∃ P : GeneralLinearGroup (Fin m) ℂ,
      P.val * (jordanBlock lam m)⁻¹.map star * P⁻¹.val = jordanBlock (star lam)⁻¹ m := by
  have hJ_det : IsUnit (jordanBlock lam m).det := by
    rw [det_jordanBlock, isUnit_iff_ne_zero]
    exact pow_ne_zero m hlam
  have hstar_inv : (jordanBlock lam m)⁻¹.map star = (jordanBlock (star lam) m)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← jordanBlock_map_star]
    have hmul := congrArg (Matrix.map · star) (Matrix.mul_nonsing_inv (jordanBlock lam m) hJ_det)
    have hmap_mul : (jordanBlock lam m).map star * (jordanBlock lam m)⁻¹.map star =
        (jordanBlock lam m * (jordanBlock lam m)⁻¹).map star := by
      change (starRingEnd ℂ).mapMatrix (jordanBlock lam m) *
          (starRingEnd ℂ).mapMatrix (jordanBlock lam m)⁻¹ =
        (starRingEnd ℂ).mapMatrix (jordanBlock lam m * (jordanBlock lam m)⁻¹)
      rw [← map_mul]
    rw [hmap_mul, hmul]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hstar_inv]
  exact exists_isConj_inv_jordanBlock (star_ne_zero.mpr hlam) m

/-- For `lam ≠ 0`, `lam • jordanBlock 1 m` is conjugate in `GL m ℂ` to `jordanBlock lam m` via
the diagonal scaling matrix `diagonal (fun i : Fin m ↦ lam ^ i.1)`. -/
theorem exists_isConj_smul_jordanBlock {lam : ℂ} (hlam : lam ≠ 0) (m : ℕ) :
    ∃ P : GeneralLinearGroup (Fin m) ℂ,
      P.val * (lam • jordanBlock 1 m) * P⁻¹.val = jordanBlock lam m := by
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i : Fin m ↦ lam ^ i.val
  let Dinv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i : Fin m ↦ (lam ^ i.val)⁻¹
  have hpow (i : Fin m) : lam ^ i.val ≠ 0 := pow_ne_zero i.val hlam
  have hDD : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hpow i)
    · rfl
  have hDD' : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hpow i)
    · rfl
  refine ⟨⟨D, Dinv, hDD, hDD'⟩, ?_⟩
  change D * (lam • jordanBlock 1 m) * Dinv = jordanBlock lam m
  ext i j
  simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    jordanBlock_apply]
  by_cases heq : i = j
  · subst heq
    simp only [ite_true, mul_one]
    rw [mul_right_comm, mul_inv_cancel₀ (hpow i), one_mul]
  · by_cases hsup : i.val + 1 = j.val
    · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_left hsup, mul_one, ← pow_succ, hsup,
        mul_inv_cancel₀ (hpow j)]
    · simp [heq, hsup]

end JordanConjugacy

/-! ### Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Non-diagonalizability witness: `jordanBlock 1 2` is not conjugate in `GL 2 ℂ` to any diagonal
matrix `Matrix.diagonal d`. -/
theorem not_exists_isConj_diagonal_jordanBlock_one_two :
    ¬ ∃ (P : GeneralLinearGroup (Fin 2) ℂ) (d : Fin 2 → ℂ),
      P.val * jordanBlock 1 2 * P⁻¹.val = Matrix.diagonal d := by
  rintro ⟨P, d, hPd⟩
  have hsub : P.val * jordanBlock 0 2 * P⁻¹.val = Matrix.diagonal (fun i ↦ d i - 1) := by
    calc P.val * jordanBlock 0 2 * P⁻¹.val
        = P.val * (jordanBlock 1 2 - 1) * P⁻¹.val := by
          rw [← jordanBlock_sub_smul_one 1 2, one_smul]
      _ = P.val * jordanBlock 1 2 * P⁻¹.val - 1 := by
          simp [mul_sub, sub_mul]
      _ = Matrix.diagonal d - 1 := by rw [hPd]
      _ = Matrix.diagonal (fun i ↦ d i - 1) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hsq : Matrix.diagonal (fun i : Fin 2 ↦ (d i - 1) ^ 2) = 0 := by
    have hdiag_sq : Matrix.diagonal (fun i : Fin 2 ↦ (d i - 1) ^ 2) =
        (Matrix.diagonal fun i : Fin 2 ↦ d i - 1) ^ 2 := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      simp [sq]
    rw [hdiag_sq, ← hsub, sq]
    calc (P.val * jordanBlock 0 2 * P⁻¹.val) * (P.val * jordanBlock 0 2 * P⁻¹.val)
        = P.val * jordanBlock 0 2 * (P⁻¹.val * P.val) * jordanBlock 0 2 * P⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = P.val * (jordanBlock 0 2 ^ 2) * P⁻¹.val := by
          simp [sq, Matrix.mul_assoc]
      _ = 0 := by rw [jordanBlock_zero_pow_self 2, mul_zero, zero_mul]
  have hd_one (i : Fin 2) : d i - 1 = 0 := by
    have hii := congrFun (congrFun hsq i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, sq_eq_zero_iff] at hii
    exact hii
  have hJ0 : P.val * jordanBlock 0 2 * P⁻¹.val = 0 := by
    rw [hsub]
    ext i j
    by_cases hij : i = j <;> simp [hij, hd_one]
  have hzero : jordanBlock 0 2 = 0 := by
    calc jordanBlock 0 2
        = P⁻¹.val * (P.val * jordanBlock 0 2 * P⁻¹.val) * P.val := by
          simp only [Matrix.mul_assoc, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹.val,
            Units.inv_mul, Matrix.one_mul]
      _ = 0 := by rw [hJ0, mul_zero, zero_mul]
  have h01 := congrFun (congrFun hzero 0) 1
  simp [jordanBlock_apply] at h01

/-- Explicit `2 × 2` Jordan normal form witness: the non-diagonal matrix `!![2, 1; -1, 0]` is
conjugate in `GL 2 ℂ` to `jordanBlock 1 2` (equivalently `jordanMatrix (fun _ ↦ 1) (fun _ ↦ 2) e`).
-/
theorem jordanNormalForm_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; -1, 0]
    ∃ (P : GeneralLinearGroup (Fin 2) ℂ) (e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2),
      P.val * A * P⁻¹.val = jordanMatrix (fun _ ↦ 1) (fun _ ↦ 2) e ∧
        P.val * A * P⁻¹.val = jordanBlock 1 2 := by
  intro A
  let Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 1]
  let Qmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1, 0]
  have hPQ : Pmat * Qmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hQP : Qmat * Pmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two]
  let P : GeneralLinearGroup (Fin 2) ℂ := ⟨Pmat, Qmat, hPQ, hQP⟩
  let e : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 :=
    { toFun := fun x ↦ x.2
      invFun := fun i ↦ ⟨0, i⟩
      left_inv := fun ⟨a, i⟩ ↦ by fin_cases a; rfl
      right_inv := fun _ ↦ rfl }
  have hconj : P.val * A * P⁻¹.val = jordanBlock 1 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pmat, Qmat, A, Matrix.mul_apply, Fin.sum_univ_two, jordanBlock_apply] <;> ring
  refine ⟨P, e, hconj.trans ?_, hconj⟩
  ext i j
  simp [e]

/-- Explicit `3 × 3` unipotent Jordan normal form witness combining `m₀ = 1` identity block and
`k = 1` non-trivial unipotent Jordan block of size `m 0 = 2`. -/
theorem unipotent_jordanNormalForm_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 !![2, 1; -1, 0]).reindex
        finSumFinEquiv finSumFinEquiv
    ∃ (U : GeneralLinearGroup (Fin 3) ℂ),
      U.val = A ∧
      LinearMap.GeneralLinearGroup.IsUnipotent (GeneralLinearGroup.toLin U) ∧
      ∃ (e : (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ≃ Fin 3) (S : GeneralLinearGroup (Fin 3) ℂ),
        S.val * U.val * S⁻¹.val =
          (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
            (Matrix.blockDiagonal' fun _ : Fin 1 ↦ jordanBlock 1 2)).reindex e e := by
  intro A
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; -1, 0]
  have hBsq : (B - 1) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let reidx := Matrix.reindexRingEquiv ℂ (finSumFinEquiv (m := 1) (n := 2))
  have hnilA : IsNilpotent (A - 1) := by
    refine ⟨2, ?_⟩
    have hsub : A - 1 = reidx (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (B - 1)) := by
      ext i j
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective i
      obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective j
      rcases x with x | x <;> rcases y with y | y <;>
        simp [A, reidx, B, Matrix.one_apply]
    rw [hsub, ← map_pow]
    have hpow : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (B - 1)) ^ 2 = 0 := by
      rw [Matrix.fromBlocks_diagonal_pow, zero_pow two_ne_zero, hBsq, Matrix.fromBlocks_zero]
    rw [hpow, map_zero]
  have hAunit : IsUnit A := by
    have h := hnilA.isUnit_one_add
    rwa [add_sub_cancel] at h
  let U : GeneralLinearGroup (Fin 3) ℂ := hAunit.unit
  have hUnil : IsNilpotent (U.val - 1) := hnilA
  have hUunip : LinearMap.GeneralLinearGroup.IsUnipotent (GeneralLinearGroup.toLin U) :=
    (LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff (Fin 3) ℂ U).mpr hUnil
  have hP_ex : ∃ P : GeneralLinearGroup (Fin 2) ℂ, P.val * B * P⁻¹.val = jordanBlock 1 2 := by
    let Pmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 1]
    let Qmat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1, 0]
    have hPQ : Pmat * Qmat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two]
    have hQP : Qmat * Pmat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pmat, Qmat, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨⟨Pmat, Qmat, hPQ, hQP⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Qmat, B, Matrix.mul_apply, Fin.sum_univ_two, jordanBlock_apply] <;> ring
  obtain ⟨P, hP⟩ := hP_ex
  let Smat : Matrix (Fin 3) (Fin 3) ℂ :=
    reidx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 P.val)
  let Tmat : Matrix (Fin 3) (Fin 3) ℂ :=
    reidx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 P⁻¹.val)
  have hST : Smat * Tmat = 1 := by
    dsimp only [Smat, Tmat]
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [map_one]
  have hTS : Tmat * Smat = 1 := by
    dsimp only [Smat, Tmat]
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [map_one]
  let S : GeneralLinearGroup (Fin 3) ℂ := ⟨Smat, Tmat, hST, hTS⟩
  let eBlk : (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ≃ (Fin 1 ⊕ Fin 2) :=
    (Equiv.refl (Fin 1)).sumCongr (Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin 2)
  let e : (Fin 1 ⊕ Σ _ : Fin 1, Fin 2) ≃ Fin 3 := eBlk.trans finSumFinEquiv
  refine ⟨U, rfl, hUunip, e, S, ?_⟩
  have hconj1 : S.val * U.val * S⁻¹.val =
      reidx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (jordanBlock 1 2)) := by
    change Smat * A * Tmat = _
    dsimp only [Smat, Tmat]
    rw [show A = reidx (Matrix.fromBlocks 1 0 0 B) from rfl, ← map_mul, ← map_mul,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    congr 1
    · simp
    · simp
    · simp
    · simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hP]
  rw [hconj1]
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  change (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (jordanBlock 1 2))
    (finSumFinEquiv.symm (finSumFinEquiv (eBlk x)))
    (finSumFinEquiv.symm (finSumFinEquiv (eBlk y))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a₁ | ⟨b₁, p⟩ <;> rcases y with a₂ | ⟨b₂, q⟩
  · simp [eBlk]
  · simp [eBlk]
  · simp [eBlk]
  · fin_cases b₁; fin_cases b₂
    simp only [eBlk, Equiv.sumCongr_apply, Sum.map_inr, Equiv.uniqueSigma_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply_eq, jordanBlock_apply]

end Witnesses

end Matrix

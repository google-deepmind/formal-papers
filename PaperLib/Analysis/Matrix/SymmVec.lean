module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue

import PaperLib.Analysis.NormedSpace.EuclideanDual

/-!
# Symmetric Vectorization and Weighted $\ell_\infty$ Dual Norms

Reusable matrix-norm and symmetric-vectorization infrastructure on top of
`TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue` and
`PaperLib.Analysis.Matrix.SparsityNorm`:

1. **Entrywise maximum norm (`Matrix.entryMaxNorm`)**: the finite supremum
   $\|A\|_{\max} = \sup_{i, j} |A_{ij}|$ on `Matrix ι κ ℝ` (totalized cleanly to `0` on empty index
   types), with nonnegativity, homogeneity, subadditivity, transpose invariance, entrywise bound
   characterization, attainment on nonempty finite types, and continuity.
2. **Symmetric rank-one matrices and isometric vectorization (`Matrix.symmVecMulVec`,
   `(TauCeti.symmetricOrthonormalBasis n).repr`)**: the symmetric outer product
   $\mathbf{x}\mathbf{x}^\top$ in `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`, explicit
   entrywise inverse formulas for `(TauCeti.symmetricOrthonormalBasis n).repr.symm`, the
   diagonal-plus-upper indexing equivalence `Matrix.upperTriangleDiagEquiv`, and the quadratic-form
   pairing $\mathbf{x}^\top Q \mathbf{x} =
   \langle \mathrm{svec}(\mathbf{x}\mathbf{x}^\top), \mathrm{svec}(Q) \rangle$.
3. **Weighted $\ell_\infty$ spaces and dual norms (`WithLInfWeight`, `Matrix.weightedLInfNorm`,
   `Matrix.svecMaxWeight`)**: for strictly positive coordinate weights `w : ι → ℝ`, the normed
   space `WithLInfWeight w` carrying the weighted $\ell_\infty$ norm
   $\|y\|_{\infty, w} = \max_i |w_i y_i|$, the exact strong-dual operator norm formula
   $\|\varphi\| = \sum_i w_i^{-1} |\varphi(e_i)|$, and specialization to the weight
   `Matrix.svecMaxWeight n` ($1$ on diagonal entries, $1/\sqrt{2}$ off-diagonal), establishing
   $\|\mathrm{svec}(A)\|_{\infty, S} = \|A\|_{\max}$,
   $\|\mathrm{svec}(A)\|_{\infty, S}^* = \|A\|_{1,1}$, and
   $\|\mathrm{svec}(\mathbf{x}\mathbf{x}^\top)\|_{\infty, S}^* = 1$ on the unit simplex.

## Main declarations

- `Matrix.entryMaxNorm`, `Matrix.abs_entry_le_entryMaxNorm`, `Matrix.entryMaxNorm_le_iff`,
  `Matrix.exists_abs_entry_eq_entryMaxNorm`, `Matrix.continuous_entryMaxNorm`.
- `Matrix.upperTriangleDiagEquiv`, `Matrix.symmVecMulVec`,
  `Matrix.coe_symmetricOrthonormalBasis_repr_symm_apply`,
  `Matrix.dotProduct_svec_vecMulVec`, `Matrix.norm_svec_vecMulVec`,
  `Matrix.symmVecMulVec_ne_zero_of_sum_eq_one`.
- `Matrix.weightedLInfNorm`, `WithLInfWeight`, `WithLInfWeight.norm_strongDual_eq_sum_inv_mul_abs`,
  `Matrix.svecMaxWeight`, `Matrix.weightedLInfNorm_svecMaxWeight_svec`,
  `Matrix.sum_inv_svecMaxWeight_mul_abs_svec`, `Matrix.svecDual`,
  `Matrix.norm_strongDual_svec_eq_entryL1Norm`, `Matrix.norm_strongDual_svec_vecMulVec_eq_one`.

## References

* Yandong Shi, Hayoung Choi, Yuanming Shi, Yong Zhou, *Algorithm Unrolling for Massive Access
  via Deep Neural Network with Theoretical Guarantee*, arXiv:2106.10426 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace NNReal Matrix

namespace Matrix

/-! ### Entrywise maximum norm `Matrix.entryMaxNorm` -/

section EntryMaxNorm

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- Entrywise maximum norm $\|A\|_{\max} = \sup_{i, j} |A_{ij}|$ on `Matrix ι κ ℝ`, defined via
`Finset.sup` on `ℝ≥0` so that empty index types evaluate cleanly to `0`. -/
def entryMaxNorm (A : Matrix ι κ ℝ) : ℝ :=
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  ((Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊ : ℝ≥0) : ℝ)

/-- Nonnegativity of `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ entryMaxNorm A :=
  NNReal.coe_nonneg _

/-- Every entry of `A` has absolute value at most `entryMaxNorm A`. -/
@[simp]
theorem abs_entry_le_entryMaxNorm (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |A i j| ≤ entryMaxNorm A := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have hle : ‖A i j‖₊ ≤ Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊ :=
    Finset.le_sup (f := fun p : ι × κ ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))
  simpa only [entryMaxNorm, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hle

/-- Upper-bound characterization of `Matrix.entryMaxNorm`: `entryMaxNorm A ≤ c` iff `0 ≤ c` and
`|A i j| ≤ c` for all `i, j`. -/
theorem entryMaxNorm_le_iff (A : Matrix ι κ ℝ) {c : ℝ} :
    entryMaxNorm A ≤ c ↔ 0 ≤ c ∧ ∀ i j, |A i j| ≤ c := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  constructor
  · intro h
    refine ⟨(entryMaxNorm_nonneg A).trans h, fun i j ↦ (abs_entry_le_entryMaxNorm A i j).trans h⟩
  · rintro ⟨hc, hij⟩
    have hsup : Finset.univ.sup (fun p : ι × κ ↦ ‖A p.1 p.2‖₊) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun p _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal c hc, Real.norm_eq_abs]
      exact hij p.1 p.2
    simpa only [entryMaxNorm, ← NNReal.coe_le_coe, Real.coe_toNNReal c hc] using hsup

@[simp]
theorem entryMaxNorm_zero : entryMaxNorm (0 : Matrix ι κ ℝ) = 0 := by
  apply le_antisymm _ (entryMaxNorm_nonneg _)
  rw [entryMaxNorm_le_iff]
  exact ⟨le_rfl, fun _ _ ↦ by simp⟩

@[simp]
theorem entryMaxNorm_eq_zero_iff (A : Matrix ι κ ℝ) : entryMaxNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have h0 : |A i j| ≤ 0 := (abs_entry_le_entryMaxNorm A i j).trans h.le
    exact abs_nonpos_iff.mp h0
  · rintro rfl; exact entryMaxNorm_zero

@[simp]
theorem entryMaxNorm_neg (A : Matrix ι κ ℝ) : entryMaxNorm (-A) = entryMaxNorm A := by
  apply le_antisymm <;> rw [entryMaxNorm_le_iff]
  · refine ⟨entryMaxNorm_nonneg A, fun i j ↦ ?_⟩
    simpa only [Matrix.neg_apply, abs_neg] using abs_entry_le_entryMaxNorm A i j
  · refine ⟨entryMaxNorm_nonneg (-A), fun i j ↦ ?_⟩
    simpa only [Matrix.neg_apply, abs_neg] using abs_entry_le_entryMaxNorm (-A) i j

@[simp]
theorem entryMaxNorm_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    entryMaxNorm (c • A) = |c| * entryMaxNorm A := by
  apply le_antisymm
  · rw [entryMaxNorm_le_iff]
    refine ⟨mul_nonneg (abs_nonneg c) (entryMaxNorm_nonneg A), fun i j ↦ ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_entry_le_entryMaxNorm A i j) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcpos), ← mul_assoc, inv_mul_cancel₀ hcpos.ne',
        one_mul, mul_comm]
      have hle : entryMaxNorm (c⁻¹ • (c • A)) ≤ |c⁻¹| * entryMaxNorm (c • A) := by
        rw [entryMaxNorm_le_iff]
        refine ⟨mul_nonneg (abs_nonneg _) (entryMaxNorm_nonneg _), fun i j ↦ ?_⟩
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_entry_le_entryMaxNorm (c • A) i j) (abs_nonneg _)
      simpa only [inv_smul_smul₀ hc, abs_inv, mul_comm] using hle

/-- Triangle inequality for `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_add_le (A B : Matrix ι κ ℝ) :
    entryMaxNorm (A + B) ≤ entryMaxNorm A + entryMaxNorm B := by
  rw [entryMaxNorm_le_iff]
  refine ⟨add_nonneg (entryMaxNorm_nonneg A) (entryMaxNorm_nonneg B), fun i j ↦ ?_⟩
  exact (abs_add_le (A i j) (B i j)).trans
    (add_le_add (abs_entry_le_entryMaxNorm A i j) (abs_entry_le_entryMaxNorm B i j))

@[simp]
theorem entryMaxNorm_transpose (A : Matrix ι κ ℝ) : entryMaxNorm Aᵀ = entryMaxNorm A := by
  apply le_antisymm <;> rw [entryMaxNorm_le_iff]
  · exact ⟨entryMaxNorm_nonneg A, fun i j ↦ abs_entry_le_entryMaxNorm A j i⟩
  · exact ⟨entryMaxNorm_nonneg Aᵀ, fun i j ↦ abs_entry_le_entryMaxNorm Aᵀ j i⟩

/-- On nonempty finite index types, `Matrix.entryMaxNorm A` is attained at some entry `(i, j)`. -/
theorem exists_abs_entry_eq_entryMaxNorm [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    ∃ (i : ι) (j : κ), |A i j| = entryMaxNorm A := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  obtain ⟨⟨i, j⟩, _, hp⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (ι × κ)))
    Finset.univ_nonempty (fun p : ι × κ ↦ ‖A p.1 p.2‖₊)
  refine ⟨i, j, ?_⟩
  have hcoe : ((‖A i j‖₊ : ℝ≥0) : ℝ) =
      ((Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊ : ℝ≥0) : ℝ) :=
    congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hp.symm
  simpa only [entryMaxNorm, coe_nnNorm, Real.norm_eq_abs] using hcoe

/-- Continuity of `Matrix.entryMaxNorm` on `Matrix ι κ ℝ`. -/
theorem continuous_entryMaxNorm : Continuous (entryMaxNorm : Matrix ι κ ℝ → ℝ) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  have h : (entryMaxNorm : Matrix ι κ ℝ → ℝ) =
      fun A ↦ ((Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊ : ℝ≥0) : ℝ) := by
    ext A; rfl
  rw [h]
  refine NNReal.continuous_coe.comp ?_
  have hsup : (fun A : Matrix ι κ ℝ ↦ Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊) =
      Finset.univ.sup fun p : ι × κ ↦ fun A : Matrix ι κ ℝ ↦ ‖A p.1 p.2‖₊ := by
    ext A; simp [Finset.sup_apply]
  rw [hsup]
  refine Finset.sup_induction (p := fun f : Matrix ι κ ℝ → ℝ≥0 ↦ Continuous f)
    continuous_const (fun _ hf _ hg ↦ hf.sup hg) fun p _ ↦ ?_
  exact continuous_nnNorm.comp ((continuous_apply p.2).comp (continuous_apply p.1))

end EntryMaxNorm

/-- Definitional formula for `Matrix.entryMaxNorm` with explicit `[Fintype]` instances. -/
theorem entryMaxNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    entryMaxNorm A = ((Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊ : ℝ≥0) : ℝ) := by
  dsimp only [entryMaxNorm]
  congr 1
  exact Finset.sup_congr (by ext p; simp) fun _ _ ↦ rfl

/-! ### Diagonal-plus-upper indexing, symmetric rank-one matrices, and symmetric vectorization -/

section SymmVec

/-- Explicit diagonal-first indexing equivalence decomposing `TauCeti.upperTriangle n` into
diagonal indices `Fin n` and strictly upper-triangular indices
`{ij : Fin n × Fin n // ij.1 < ij.2}`, witnessing `diag(I_n, (1 / √2) I_{m - n})`. -/
def upperTriangleDiagEquiv (n : ℕ) :
    Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2} ≃ TauCeti.upperTriangle n where
  toFun
    | Sum.inl i => ⟨(i, i), le_rfl⟩
    | Sum.inr ij => ⟨ij.val, ij.property.le⟩
  invFun ij :=
    if h : ij.val.1 = ij.val.2 then Sum.inl ij.val.1
    else Sum.inr ⟨ij.val, lt_of_le_of_ne ij.property h⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr ⟨⟨i, j⟩, hij⟩ => by
      dsimp only
      rw [dite_eq_right hij.ne]
  right_inv ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl

@[simp]
theorem upperTriangleDiagEquiv_inl (n : ℕ) (i : Fin n) :
    upperTriangleDiagEquiv n (Sum.inl i) = ⟨(i, i), le_rfl⟩ := rfl

@[simp]
theorem upperTriangleDiagEquiv_inr (n : ℕ) (ij : {ij : Fin n × Fin n // ij.1 < ij.2}) :
    upperTriangleDiagEquiv n (Sum.inr ij) = ⟨ij.val, ij.property.le⟩ := rfl

@[simp]
theorem upperTriangleDiagEquiv_symm_diag (n : ℕ) (i : Fin n) :
    (upperTriangleDiagEquiv n).symm ⟨(i, i), le_rfl⟩ = Sum.inl i := by
  simp [upperTriangleDiagEquiv]

@[simp]
theorem upperTriangleDiagEquiv_symm_of_lt (n : ℕ) {i j : Fin n} (hij : i < j) :
    (upperTriangleDiagEquiv n).symm ⟨(i, j), hij.le⟩ = Sum.inr ⟨(i, j), hij⟩ := by
  simp [upperTriangleDiagEquiv, hij.ne]

/-- Symmetric rank-one outer product $\mathbf{x}\mathbf{x}^\top$ in
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def symmVecMulVec {n : ℕ} (x : Fin n → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.vecMulVec x x,
    Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
      intro i j
      simp [Matrix.vecMulVec_apply, mul_comm]⟩

/-- Definitional formula for the underlying matrix of `Matrix.symmVecMulVec`. -/
theorem coe_symmVecMulVec {n : ℕ} (x : Fin n → ℝ) :
    ((symmVecMulVec x : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.vecMulVec x x := rfl

@[simp, grind =]
theorem coe_symmVecMulVec_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    ((symmVecMulVec x : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) i j = x i * x j := rfl

@[simp]
theorem coe_symmetricOrthonormalBasis_repr_symm_diag {n : ℕ}
    (v : EuclideanSpace ℝ (TauCeti.upperTriangle n)) (i : Fin n) :
    (((TauCeti.symmetricOrthonormalBasis n).repr.symm v :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) i i = v ⟨(i, i), le_rfl⟩ := by
  have h := congr_arg
    (fun u : EuclideanSpace ℝ (TauCeti.upperTriangle n) ↦ u ⟨(i, i), le_rfl⟩)
    ((TauCeti.symmetricOrthonormalBasis n).repr.apply_symm_apply v)
  simpa only [TauCeti.symmetricOrthonormalBasis_repr, ite_true, one_mul] using h

theorem coe_symmetricOrthonormalBasis_repr_symm_of_lt {n : ℕ}
    (v : EuclideanSpace ℝ (TauCeti.upperTriangle n)) {i j : Fin n} (hij : i < j) :
    (((TauCeti.symmetricOrthonormalBasis n).repr.symm v :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) i j = (1 / √2) * v ⟨(i, j), hij.le⟩ := by
  have hrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h := congr_arg
    (fun u : EuclideanSpace ℝ (TauCeti.upperTriangle n) ↦ u ⟨(i, j), hij.le⟩)
    ((TauCeti.symmetricOrthonormalBasis n).repr.apply_symm_apply v)
  rw [TauCeti.symmetricOrthonormalBasis_repr, ite_eq_right hij.ne] at h
  rw [← h]
  field_simp [hrt]

theorem coe_symmetricOrthonormalBasis_repr_symm_of_gt {n : ℕ}
    (v : EuclideanSpace ℝ (TauCeti.upperTriangle n)) {i j : Fin n} (hij : j < i) :
    (((TauCeti.symmetricOrthonormalBasis n).repr.symm v :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) i j = (1 / √2) * v ⟨(j, i), hij.le⟩ := by
  rw [selfAdjoint.coe_apply_comm]
  exact coe_symmetricOrthonormalBasis_repr_symm_of_lt v hij

/-- Explicit entrywise inverse formula for `(TauCeti.symmetricOrthonormalBasis n).repr.symm`,
reading diagonal coordinates directly and scaling off-diagonal coordinates by `1 / √2`. -/
theorem coe_symmetricOrthonormalBasis_repr_symm_apply {n : ℕ}
    (v : EuclideanSpace ℝ (TauCeti.upperTriangle n)) (i j : Fin n) :
    (((TauCeti.symmetricOrthonormalBasis n).repr.symm v :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then v ⟨(i, i), le_rfl⟩
      else if hij : i ≤ j then (1 / √2) * v ⟨(i, j), hij⟩
      else (1 / √2) * v ⟨(j, i), le_of_not_ge hij⟩ := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [coe_symmetricOrthonormalBasis_repr_symm_of_lt v hlt,
      ite_eq_right hlt.ne, dite_eq_left hlt.le]
  · simp
  · rw [coe_symmetricOrthonormalBasis_repr_symm_of_gt v hgt,
      ite_eq_right hgt.ne', dite_eq_right (not_le.mpr hgt)]

private lemma sum_prod_symm_eq_diag_add_two_mul_strictUpper {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j : Fin n, f j i = f i j) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
        2 * ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.1 ij.val.2 := by
  rw [show (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ p : Fin n × Fin n, f p.1 p.2 from
      (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ f p.1 p.2)).symm]
  let e : (Fin n ⊕ {ij : Fin n × Fin n // ij.1 < ij.2}) ⊕
      {ij : Fin n × Fin n // ij.1 < ij.2} ≃ Fin n × Fin n :=
    { toFun
        | Sum.inl (Sum.inl i) => (i, i)
        | Sum.inl (Sum.inr ij) => ij.val
        | Sum.inr ij => (ij.val.2, ij.val.1)
      invFun p :=
        if h : p.1 = p.2 then Sum.inl (Sum.inl p.1)
        else if hlt : p.1 < p.2 then Sum.inl (Sum.inr ⟨p, hlt⟩)
        else Sum.inr ⟨(p.2, p.1), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩
      left_inv
        | Sum.inl (Sum.inl i) => by simp
        | Sum.inl (Sum.inr ⟨⟨i, j⟩, hij⟩) => by simp [hij.ne, hij]
        | Sum.inr ⟨⟨i, j⟩, hij⟩ => by simp [hij.ne', not_lt.mpr hij.le]
      right_inv p := by
        rcases p with ⟨i, j⟩
        dsimp only
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt.ne, hlt]
        · simp
        · simp [hgt.ne', not_lt.mpr hgt.le] }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hswap : (∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.2 ij.val.1) =
      ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, f ij.val.1 ij.val.2 :=
    Finset.sum_congr rfl fun ij _ ↦ hf ij.val.1 ij.val.2
  simp only [e, Equiv.coe_fn_mk]
  rw [hswap, two_mul, add_assoc]

/-- Exact Frobenius/svec representation of the quadratic form $\mathbf{x}^\top Q \mathbf{x}$ via
`(TauCeti.symmetricOrthonormalBasis n).repr`. -/
theorem dotProduct_svec_vecMulVec {n : ℕ} (x : Fin n → ℝ)
    (Q : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    x ⬝ᵥ ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
      ⟪(TauCeti.symmetricOrthonormalBasis n).repr (symmVecMulVec x),
        (TauCeti.symmetricOrthonormalBasis n).repr Q⟫ := by
  rw [(TauCeti.symmetricOrthonormalBasis n).repr.inner_map_map,
    selfAdjoint.coe_inner, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [dotProduct, Matrix.mulVec, coe_symmVecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Frobenius norm of a symmetric rank-one matrix:
`‖(TauCeti.symmetricOrthonormalBasis n).repr (symmVecMulVec x)‖ = x ⬝ᵥ x`. -/
theorem norm_svec_vecMulVec {n : ℕ} (x : Fin n → ℝ) :
    ‖(TauCeti.symmetricOrthonormalBasis n).repr (symmVecMulVec x)‖ = x ⬝ᵥ x := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  rw [← sq_eq_sq₀ (norm_nonneg _) hnonneg, ← real_inner_self_eq_norm_sq,
    ← dotProduct_svec_vecMulVec x (symmVecMulVec x)]
  simp only [dotProduct, Matrix.mulVec, coe_symmVecMulVec_apply, Finset.mul_sum]
  calc ∑ i : Fin n, ∑ j : Fin n, x i * (x i * x j * x j)
      = ∑ i : Fin n, (x i * x i) * ∑ j : Fin n, x j * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : Fin n, x i * x i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Any vector `x` with unit coordinate sum `∑ i, x i = 1` generates a nonzero rank-one matrix
`symmVecMulVec x ≠ 0`. -/
theorem symmVecMulVec_ne_zero_of_sum_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    symmVecMulVec x ≠ 0 := by
  intro h0
  have hx0 : x = 0 := by
    ext i
    have hdiag : ((symmVecMulVec x : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ) i i = 0 := by
      rw [h0]; rfl
    rw [coe_symmVecMulVec_apply] at hdiag
    exact mul_self_eq_zero.mp hdiag
  simp [hx0] at hx

/-- Any vector `x` with unit coordinate sum `∑ i, x i = 1` satisfies
`(TauCeti.symmetricOrthonormalBasis n).repr (symmVecMulVec x) ≠ 0`. -/
theorem svec_symmVecMulVec_ne_zero_of_sum_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    (TauCeti.symmetricOrthonormalBasis n).repr (symmVecMulVec x) ≠ 0 := by
  intro h0
  exact symmVecMulVec_ne_zero_of_sum_eq_one hx
    ((TauCeti.symmetricOrthonormalBasis n).repr.injective (by simpa using h0))

end SymmVec

/-! ### Weighted $\ell_\infty$ norm, `WithLInfWeight`, and strong-dual norm -/

section WeightedLInf

section BasicNorm

variable {ι : Type*} [Finite ι]

/-- Weighted $\ell_\infty$ norm $\|y\|_{\infty, w} = \sup_i |w_i y_i|$ on `ι → ℝ`. -/
def weightedLInfNorm (w y : ι → ℝ) : ℝ :=
  let _ := Fintype.ofFinite ι
  ((Finset.univ.sup fun i : ι ↦ ‖w i * y i‖₊ : ℝ≥0) : ℝ)

theorem weightedLInfNorm_nonneg (w y : ι → ℝ) : 0 ≤ weightedLInfNorm w y :=
  NNReal.coe_nonneg _

theorem abs_mul_le_weightedLInfNorm (w y : ι → ℝ) (i : ι) :
    |w i * y i| ≤ weightedLInfNorm w y := by
  let _ := Fintype.ofFinite ι
  have hle : ‖w i * y i‖₊ ≤ Finset.univ.sup fun j : ι ↦ ‖w j * y j‖₊ :=
    Finset.le_sup (f := fun j : ι ↦ ‖w j * y j‖₊) (Finset.mem_univ i)
  simpa only [weightedLInfNorm, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hle

/-- Upper-bound characterization of `Matrix.weightedLInfNorm`. -/
theorem weightedLInfNorm_le_iff (w y : ι → ℝ) {c : ℝ} :
    weightedLInfNorm w y ≤ c ↔ 0 ≤ c ∧ ∀ i, |w i * y i| ≤ c := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro h
    refine ⟨(weightedLInfNorm_nonneg w y).trans h,
      fun i ↦ (abs_mul_le_weightedLInfNorm w y i).trans h⟩
  · rintro ⟨hc, hi⟩
    have hsup : Finset.univ.sup (fun i : ι ↦ ‖w i * y i‖₊) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal c hc, Real.norm_eq_abs]
      exact hi i
    simpa only [weightedLInfNorm, ← NNReal.coe_le_coe, Real.coe_toNNReal c hc] using hsup

@[simp]
theorem weightedLInfNorm_zero (w : ι → ℝ) : weightedLInfNorm w 0 = 0 := by
  apply le_antisymm _ (weightedLInfNorm_nonneg w 0)
  rw [weightedLInfNorm_le_iff]
  exact ⟨le_rfl, fun _ ↦ by simp⟩

@[simp]
theorem weightedLInfNorm_neg (w y : ι → ℝ) : weightedLInfNorm w (-y) = weightedLInfNorm w y := by
  apply le_antisymm <;> rw [weightedLInfNorm_le_iff]
  · refine ⟨weightedLInfNorm_nonneg w y, fun i ↦ ?_⟩
    simpa only [Pi.neg_apply, mul_neg, abs_neg] using abs_mul_le_weightedLInfNorm w y i
  · refine ⟨weightedLInfNorm_nonneg w (-y), fun i ↦ ?_⟩
    simpa only [Pi.neg_apply, mul_neg, abs_neg] using abs_mul_le_weightedLInfNorm w (-y) i

@[simp]
theorem weightedLInfNorm_smul (w : ι → ℝ) (c : ℝ) (y : ι → ℝ) :
    weightedLInfNorm w (c • y) = |c| * weightedLInfNorm w y := by
  apply le_antisymm
  · rw [weightedLInfNorm_le_iff]
    refine ⟨mul_nonneg (abs_nonneg c) (weightedLInfNorm_nonneg w y), fun i ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_weightedLInfNorm w y i) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcpos), ← mul_assoc, inv_mul_cancel₀ hcpos.ne',
        one_mul, mul_comm]
      have hle : weightedLInfNorm w (c⁻¹ • (c • y)) ≤ |c⁻¹| * weightedLInfNorm w (c • y) := by
        rw [weightedLInfNorm_le_iff]
        refine ⟨mul_nonneg (abs_nonneg _) (weightedLInfNorm_nonneg _ _), fun i ↦ ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_mul_le_weightedLInfNorm w (c • y) i) (abs_nonneg _)
      simpa only [inv_smul_smul₀ hc, abs_inv, mul_comm] using hle

/-- Triangle inequality for `Matrix.weightedLInfNorm`. -/
theorem weightedLInfNorm_add_le (w x y : ι → ℝ) :
    weightedLInfNorm w (x + y) ≤ weightedLInfNorm w x + weightedLInfNorm w y := by
  rw [weightedLInfNorm_le_iff]
  refine ⟨add_nonneg (weightedLInfNorm_nonneg w x) (weightedLInfNorm_nonneg w y), fun i ↦ ?_⟩
  rw [Pi.add_apply, mul_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_mul_le_weightedLInfNorm w x i) (abs_mul_le_weightedLInfNorm w y i))

/-- Definiteness of `Matrix.weightedLInfNorm` when every weight `w i` is nonzero. -/
theorem weightedLInfNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) (y : ι → ℝ) :
    weightedLInfNorm w y = 0 ↔ y = 0 := by
  constructor
  · intro h
    ext i
    have h0 : |w i * y i| ≤ 0 := (abs_mul_le_weightedLInfNorm w y i).trans h.le
    exact (mul_eq_zero.mp (abs_nonpos_iff.mp h0)).resolve_left (hw i)
  · rintro rfl; exact weightedLInfNorm_zero w

end BasicNorm

section DualFormula

variable {ι : Type*} [Fintype ι]

/-- Definitional formula for `Matrix.weightedLInfNorm` with an explicit `[Fintype]` instance. -/
theorem weightedLInfNorm_def (w y : ι → ℝ) :
    weightedLInfNorm w y = ((Finset.univ.sup fun i : ι ↦ ‖w i * y i‖₊ : ℝ≥0) : ℝ) := by
  dsimp only [weightedLInfNorm]
  congr 1
  exact Finset.sup_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Equivalence between `weightedLInfNorm w y` and `‖WithLp.toLp ⊤ (fun i ↦ w i * y i)‖`. -/
theorem weightedLInfNorm_eq_piLp_norm (w y : ι → ℝ) :
    weightedLInfNorm w y = ‖WithLp.toLp ⊤ (fun i ↦ w i * y i)‖ := by
  rw [PiLp.norm_eq_ciSup]
  by_cases hι : IsEmpty ι
  · simp only [Real.iSup_of_isEmpty]
    apply le_antisymm _ (weightedLInfNorm_nonneg w y)
    rw [weightedLInfNorm_le_iff]
    exact ⟨le_rfl, fun i ↦ hι.elim i⟩
  · rw [not_isEmpty_iff] at hι
    apply le_antisymm
    · rw [weightedLInfNorm_le_iff]
      refine ⟨Real.iSup_nonneg fun _ ↦ norm_nonneg _, fun i ↦ ?_⟩
      simpa only [Real.norm_eq_abs] using
        le_ciSup (Set.finite_range fun j : ι ↦ ‖(WithLp.toLp ⊤ fun k ↦ w k * y k) j‖).bddAbove i
    · exact ciSup_le fun i ↦ by
        simpa only [Real.norm_eq_abs] using abs_mul_le_weightedLInfNorm w y i

/-- Explicit weighted $\ell_1$ dual norm `weightedLInfDualNorm w z = ∑ i, (w i)⁻¹ * |z i|`. -/
def weightedLInfDualNorm (w z : ι → ℝ) : ℝ :=
  ∑ i : ι, (w i)⁻¹ * |z i|

theorem weightedLInfDualNorm_def (w z : ι → ℝ) :
    weightedLInfDualNorm w z = ∑ i : ι, (w i)⁻¹ * |z i| := rfl

/-- Exact variational dual-norm characterization: for positive weights `∀ i, 0 < w i`,
`sSup {z ⬝ᵥ y | weightedLInfNorm w y ≤ 1} = ∑ i, (w i)⁻¹ * |z i|`. -/
theorem sSup_dotProduct_weightedLInfNorm_le_one {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (z : ι → ℝ) :
    sSup {r : ℝ | ∃ y : ι → ℝ, weightedLInfNorm w y ≤ 1 ∧ z ⬝ᵥ y = r} =
      weightedLInfDualNorm w z := by
  let S : Set ℝ := {r : ℝ | ∃ y : ι → ℝ, weightedLInfNorm w y ≤ 1 ∧ z ⬝ᵥ y = r}
  have hne : S.Nonempty := ⟨0, 0, by simp [weightedLInfNorm_zero], by simp⟩
  have hle : ∀ y : ι → ℝ, weightedLInfNorm w y ≤ 1 → z ⬝ᵥ y ≤ weightedLInfDualNorm w z := by
    intro y hy
    calc z ⬝ᵥ y = ∑ i : ι, z i * y i := rfl
      _ ≤ ∑ i : ι, |z i * y i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : ι, (w i)⁻¹ * |z i| * |w i * y i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (hw i)]
        field_simp [(hw i).ne']
      _ ≤ ∑ i : ι, (w i)⁻¹ * |z i| * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
        · exact (abs_mul_le_weightedLInfNorm w y i).trans hy
        · exact mul_nonneg (inv_nonneg.mpr (hw i).le) (abs_nonneg _)
      _ = weightedLInfDualNorm w z := by
        simp [weightedLInfDualNorm_def]
  refine le_antisymm (csSup_le hne ?_) (le_csSup ⟨weightedLInfDualNorm w z, ?_⟩ ?_)
  · rintro r ⟨y, hy, rfl⟩
    exact hle y hy
  · rintro r ⟨y, hy, rfl⟩
    exact hle y hy
  · let y0 : ι → ℝ := fun i ↦ if 0 ≤ z i then (w i)⁻¹ else -(w i)⁻¹
    refine ⟨y0, ?_, ?_⟩
    · rw [weightedLInfNorm_le_iff]
      refine ⟨zero_le_one, fun i ↦ ?_⟩
      dsimp only [y0]
      split_ifs
      · rw [mul_inv_cancel₀ (hw i).ne', abs_one]
      · rw [mul_neg, mul_inv_cancel₀ (hw i).ne', abs_neg, abs_one]
    · simp only [dotProduct, y0, weightedLInfDualNorm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [abs_of_nonneg hi, mul_comm]
      · have hneg := abs_of_neg (not_le.mp hi)
        rw [hneg]
        ring

end DualFormula

end WeightedLInf

end Matrix

/-- Type wrapper equipping `ι → ℝ` with the weighted $\ell_\infty$ norm
`Matrix.weightedLInfNorm w` for strictly positive coordinate weights `w : ι → ℝ`.
Using a distinct structure prevents instance collisions with `Pi.normedAddCommGroup`. -/
@[ext]
structure WithLInfWeight {ι : Type*} (w : ι → ℝ) where
  /-- Underlying coordinate vector in `ι → ℝ`. -/
  toFun : ι → ℝ

namespace WithLInfWeight

section Core

variable {ι : Type*} {w : ι → ℝ}

instance : Zero (WithLInfWeight w) := ⟨⟨0⟩⟩

instance : Add (WithLInfWeight w) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩

instance : Neg (WithLInfWeight w) := ⟨fun x ↦ ⟨-x.toFun⟩⟩

instance : Sub (WithLInfWeight w) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩

instance : SMul ℝ (WithLInfWeight w) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp] theorem toFun_zero : (0 : WithLInfWeight w).toFun = 0 := rfl

@[simp] theorem toFun_add (x y : WithLInfWeight w) : (x + y).toFun = x.toFun + y.toFun := rfl

@[simp] theorem toFun_neg (x : WithLInfWeight w) : (-x).toFun = -x.toFun := rfl

@[simp] theorem toFun_sub (x y : WithLInfWeight w) : (x - y).toFun = x.toFun - y.toFun := rfl

@[simp] theorem toFun_smul (c : ℝ) (x : WithLInfWeight w) : (c • x).toFun = c • x.toFun := rfl

instance : AddCommGroup (WithLInfWeight w) where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _

instance : Module ℝ (WithLInfWeight w) where
  one_smul a := by
    refine WithLInfWeight.ext ?_
    exact one_smul ℝ a.toFun
  mul_smul c d a := by
    refine WithLInfWeight.ext ?_
    exact mul_smul c d a.toFun
  smul_zero c := by
    refine WithLInfWeight.ext ?_
    exact smul_zero c
  smul_add c a b := by
    refine WithLInfWeight.ext ?_
    exact smul_add c a.toFun b.toFun
  add_smul c d a := by
    refine WithLInfWeight.ext ?_
    exact add_smul c d a.toFun
  zero_smul a := by
    refine WithLInfWeight.ext ?_
    exact zero_smul ℝ a.toFun

/-- Linear equivalence identifying `WithLInfWeight w` with `ι → ℝ`. -/
def toFunLinearEquiv : WithLInfWeight w ≃ₗ[ℝ] (ι → ℝ) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toFunLinearEquiv_apply (x : WithLInfWeight w) : toFunLinearEquiv x = x.toFun := rfl

@[simp]
theorem toFunLinearEquiv_symm_apply (x : ι → ℝ) :
    (toFunLinearEquiv (w := w)).symm x = ⟨x⟩ := rfl

end Core

section Normed

variable {ι : Type*} [Finite ι] {w : ι → ℝ} [hw : Fact (∀ i, 0 < w i)]

instance : Norm (WithLInfWeight w) := ⟨fun x ↦ Matrix.weightedLInfNorm w x.toFun⟩

omit hw in
theorem norm_def (x : WithLInfWeight w) : ‖x‖ = Matrix.weightedLInfNorm w x.toFun := rfl

/-- `NormedSpace.Core` witness equipping `WithLInfWeight w` with the weighted $\ell_\infty$ norm. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WithLInfWeight w) where
  norm_nonneg x := Matrix.weightedLInfNorm_nonneg w x.toFun
  norm_eq_zero_iff x := by
    rw [norm_def, Matrix.weightedLInfNorm_eq_zero_iff (fun i ↦ (hw.out i).ne')]
    exact ⟨fun h ↦ WithLInfWeight.ext h, fun h ↦ by rw [h]; rfl⟩
  norm_smul c x := by
    rw [norm_def, norm_def, toFun_smul, Matrix.weightedLInfNorm_smul, Real.norm_eq_abs]
  norm_triangle x y := Matrix.weightedLInfNorm_add_le w x.toFun y.toFun

instance : NormedAddCommGroup (WithLInfWeight w) :=
  NormedAddCommGroup.ofCore (normedSpaceCore (w := w))

instance : NormedSpace ℝ (WithLInfWeight w) :=
  NormedSpace.ofCore (normedSpaceCore (w := w))

instance : FiniteDimensional ℝ (WithLInfWeight w) :=
  LinearEquiv.finiteDimensional (toFunLinearEquiv (w := w)).symm

/-- Linear coordinate-basis equivalence `WithLInfWeight w ≃L[ℝ] (ι → ℝ)` induced by
`toFunLinearEquiv`, certifying that `WithLInfWeight w` carries the standard finite-dimensional
topology. -/
def equivFunLInf : WithLInfWeight w ≃L[ℝ] (ι → ℝ) :=
  (toFunLinearEquiv (w := w)).toContinuousLinearEquiv

instance : MeasurableSpace (WithLInfWeight w) := borel (WithLInfWeight w)

instance : BorelSpace (WithLInfWeight w) := ⟨rfl⟩

end Normed

section DualNorm

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} [hw : Fact (∀ i, 0 < w i)]

/-- Exact dual-norm formula on `WithLInfWeight w`: for every continuous linear functional
`φ : StrongDual ℝ (WithLInfWeight w)`, its operator norm equals
`∑ i, (w i)⁻¹ * |φ ⟨Pi.single i 1⟩|`. -/
theorem norm_strongDual_eq_sum_inv_mul_abs [DecidableEq ι]
    (φ : StrongDual ℝ (WithLInfWeight w)) :
    ‖φ‖ = ∑ i : ι, (w i)⁻¹ * |φ ⟨Pi.single i 1⟩| := by
  let z : ι → ℝ := fun i ↦ φ ⟨Pi.single i 1⟩
  have hφ_eq : ∀ y : WithLInfWeight w, φ y = z ⬝ᵥ y.toFun := by
    intro y
    have hy : y = ∑ i : ι, y.toFun i • (⟨Pi.single i 1⟩ : WithLInfWeight w) := by
      ext j
      have hsum : ∀ (s : Finset ι) (f : ι → WithLInfWeight w),
          (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun := by
        intro s f
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum, Finset.sum_apply]
      simp [Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, z, mul_comm]
  by_cases hι : IsEmpty ι
  · have : Subsingleton (WithLInfWeight w) := ⟨fun a b ↦ by ext i; exact hι.elim i⟩
    simp
  · rw [not_isEmpty_iff] at hι
    have : Nontrivial (WithLInfWeight w) := by
      obtain ⟨i₀⟩ := hι
      refine ⟨⟨⟨Pi.single i₀ 1⟩, 0, fun h ↦ ?_⟩⟩
      have h0 := congr_fun (congr_arg WithLInfWeight.toFun h) i₀
      simp at h0
    refine le_antisymm ?_ ?_
    · refine φ.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (inv_nonneg.mpr (hw.out i).le) (abs_nonneg _)) fun y ↦ ?_
      rw [Real.norm_eq_abs, hφ_eq y]
      calc |z ⬝ᵥ y.toFun|
          ≤ ∑ i : ι, |z i * y.toFun i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : ι, (w i)⁻¹ * |z i| * |w i * y.toFun i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (hw.out i)]
          field_simp [(hw.out i).ne']
        _ ≤ ∑ i : ι, (w i)⁻¹ * |z i| * ‖y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
          · exact Matrix.abs_mul_le_weightedLInfNorm w y.toFun i
          · exact mul_nonneg (inv_nonneg.mpr (hw.out i).le) (abs_nonneg _)
        _ = (∑ i : ι, (w i)⁻¹ * |φ ⟨Pi.single i 1⟩|) * ‖y‖ := by
          rw [← Finset.sum_mul]
    · let y0 : WithLInfWeight w := ⟨fun i ↦ if 0 ≤ z i then (w i)⁻¹ else -(w i)⁻¹⟩
      have hy0_norm : ‖y0‖ = 1 := by
        obtain ⟨i₀⟩ := hι
        apply le_antisymm
        · rw [norm_def, Matrix.weightedLInfNorm_le_iff]
          refine ⟨zero_le_one, fun i ↦ ?_⟩
          dsimp only [y0]
          split_ifs
          · rw [mul_inv_cancel₀ (hw.out i).ne', abs_one]
          · rw [mul_neg, mul_inv_cancel₀ (hw.out i).ne', abs_neg, abs_one]
        · have h1 : |w i₀ * y0.toFun i₀| ≤ ‖y0‖ :=
            Matrix.abs_mul_le_weightedLInfNorm w y0.toFun i₀
          dsimp only [y0] at h1
          split_ifs at h1
          · rwa [mul_inv_cancel₀ (hw.out i₀).ne', abs_one] at h1
          · rwa [mul_neg, mul_inv_cancel₀ (hw.out i₀).ne', abs_neg, abs_one] at h1
      have hy0_ne : y0 ≠ 0 := by
        intro h
        have hnorm0 : ‖y0‖ = 0 := by rw [h, norm_zero]
        linarith [hy0_norm, hnorm0]
      have hval : φ y0 / ‖y0‖ = ∑ i : ι, (w i)⁻¹ * |φ ⟨Pi.single i 1⟩| := by
        rw [hy0_norm, div_one, hφ_eq y0, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [y0]
        split_ifs with hi
        · rw [abs_of_nonneg hi, mul_comm]
        · rw [abs_of_neg (not_le.mp hi)]
          ring
      rw [NormedSpace.norm_strongDual_eq_sSup, ← hval]
      exact le_csSup (NormedSpace.bddAbove_dualNormQuotientSet φ) ⟨y0, hy0_ne, rfl⟩

end DualNorm

end WithLInfWeight

namespace Matrix

/-! ### Specialization to the symmetric-vectorization max-norm weight `Matrix.svecMaxWeight` -/

section SvecMaxWeight

/-- Diagonal weight vector `svecMaxWeight n` on `TauCeti.upperTriangle n` equal to `1` on
diagonal entries and `1 / √2` on off-diagonal entries. -/
def svecMaxWeight (n : ℕ) (ij : TauCeti.upperTriangle n) : ℝ :=
  if ij.val.1 = ij.val.2 then 1 else 1 / √2

theorem svecMaxWeight_def (n : ℕ) (ij : TauCeti.upperTriangle n) :
    svecMaxWeight n ij = if ij.val.1 = ij.val.2 then 1 else 1 / √2 := rfl

@[simp]
theorem svecMaxWeight_diag (n : ℕ) (i : Fin n) :
    svecMaxWeight n ⟨(i, i), le_rfl⟩ = 1 := by
  simp [svecMaxWeight_def]

theorem svecMaxWeight_of_lt (n : ℕ) {i j : Fin n} (hij : i < j) :
    svecMaxWeight n ⟨(i, j), hij.le⟩ = 1 / √2 := by
  simp [svecMaxWeight_def, hij.ne]

/-- Every coordinate of `Matrix.svecMaxWeight n` is strictly positive. -/
theorem svecMaxWeight_pos (n : ℕ) (ij : TauCeti.upperTriangle n) :
    0 < svecMaxWeight n ij := by
  rw [svecMaxWeight_def]
  split_ifs
  · exact zero_lt_one
  · exact one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)

instance instFactSvecMaxWeightPos (n : ℕ) :
    Fact (∀ ij : TauCeti.upperTriangle n, 0 < svecMaxWeight n ij) :=
  ⟨svecMaxWeight_pos n⟩

/-- Weighted $\ell_\infty$ norm under `Matrix.svecMaxWeight n` recovers the matrix entrywise
maximum norm `entryMaxNorm (A : Matrix (Fin n) (Fin n) ℝ)`. -/
@[simp]
theorem weightedLInfNorm_svecMaxWeight_svec {n : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    weightedLInfNorm (svecMaxWeight n) ((TauCeti.symmetricOrthonormalBasis n).repr A) =
      entryMaxNorm (A : Matrix (Fin n) (Fin n) ℝ) := by
  have hrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hcoord : ∀ ij : TauCeti.upperTriangle n,
      |svecMaxWeight n ij * (TauCeti.symmetricOrthonormalBasis n).repr A ij| =
        |(A : Matrix (Fin n) (Fin n) ℝ) ij.val.1 ij.val.2| := by
    intro ij
    rw [svecMaxWeight_def, TauCeti.symmetricOrthonormalBasis_repr]
    split_ifs
    · rw [one_mul, one_mul]
    · rw [one_div, ← mul_assoc, inv_mul_cancel₀ hrt, one_mul]
  apply le_antisymm
  · rw [weightedLInfNorm_le_iff]
    refine ⟨entryMaxNorm_nonneg _, fun ij ↦ ?_⟩
    rw [hcoord ij]
    exact abs_entry_le_entryMaxNorm _ _ _
  · rw [entryMaxNorm_le_iff]
    refine ⟨weightedLInfNorm_nonneg _ _, fun i j ↦ ?_⟩
    rcases le_total i j with hij | hij
    · rw [← hcoord ⟨(i, j), hij⟩]
      exact abs_mul_le_weightedLInfNorm _ _ _
    · rw [selfAdjoint.coe_apply_comm A i j, ← hcoord ⟨(j, i), hij⟩]
      exact abs_mul_le_weightedLInfNorm _ _ _

/-- Weighted $\ell_1$ dual sum under `(svecMaxWeight n)⁻¹` recovers the matrix entrywise
$\ell_1$ norm. -/
theorem sum_inv_svecMaxWeight_mul_abs_svec {n : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ∑ ij : TauCeti.upperTriangle n,
        (svecMaxWeight n ij)⁻¹ * |(TauCeti.symmetricOrthonormalBasis n).repr A ij| =
      entryL1Norm (A : Matrix (Fin n) (Fin n) ℝ) := by
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hsqrt_nonneg : 0 ≤ √2 := Real.sqrt_nonneg 2
  let a := (A : Matrix (Fin n) (Fin n) ℝ)
  have hsym : ∀ i j : Fin n, |a j i| = |a i j| := fun i j ↦ by
    simp only [a, selfAdjoint.coe_apply_comm]
  have hlhs :
      (∑ ij : TauCeti.upperTriangle n,
        (svecMaxWeight n ij)⁻¹ * |(TauCeti.symmetricOrthonormalBasis n).repr A ij|) =
      (∑ i : Fin n, |a i i|) +
        2 * ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, |a ij.val.1 ij.val.2| := by
    rw [← Equiv.sum_comp (upperTriangleDiagEquiv n), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [a]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
      simp only [upperTriangleDiagEquiv_inr, svecMaxWeight_of_lt n hij, one_div, inv_inv,
        TauCeti.symmetricOrthonormalBasis_repr, ite_eq_right hij.ne, a]
      rw [abs_mul, abs_of_nonneg hsqrt_nonneg]
      calc √2 * (√2 * |a i j|) = (√2 * √2) * |a i j| := by ring
        _ = 2 * |a i j| := by rw [hsq2]
  have hrhs : entryL1Norm a =
      (∑ i : Fin n, |a i i|) +
        2 * ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2}, |a ij.val.1 ij.val.2| := by
    rw [entryL1Norm_def]
    exact sum_prod_symm_eq_diag_add_two_mul_strictUpper (fun i j ↦ |a i j|) hsym
  rw [hlhs, hrhs]

/-- Continuous linear functional on `WithLInfWeight (svecMaxWeight n)` induced by
`(TauCeti.symmetricOrthonormalBasis n).repr A` via dot product. -/
def svecDual {n : ℕ} (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    StrongDual ℝ (WithLInfWeight (svecMaxWeight n)) :=
  let v : TauCeti.upperTriangle n → ℝ := (TauCeti.symmetricOrthonormalBasis n).repr A
  let f : WithLInfWeight (svecMaxWeight n) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ v ⬝ᵥ y.toFun
      map_add' := fun x y ↦ dotProduct_add _ _ _
      map_smul' := fun c x ↦ dotProduct_smul _ _ _ }
  f.mkContinuous (entryL1Norm (A : Matrix (Fin n) (Fin n) ℝ)) fun y ↦ by
    rw [Real.norm_eq_abs]
    calc |v ⬝ᵥ y.toFun|
        ≤ ∑ ij : TauCeti.upperTriangle n, |v ij * y.toFun ij| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ij : TauCeti.upperTriangle n,
          (svecMaxWeight n ij)⁻¹ * |v ij| * |svecMaxWeight n ij * y.toFun ij| := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have hpos := svecMaxWeight_pos n ij
        rw [abs_mul, abs_mul, abs_of_pos hpos]
        field_simp [hpos.ne']
      _ ≤ ∑ ij : TauCeti.upperTriangle n,
          (svecMaxWeight n ij)⁻¹ * |v ij| * ‖y‖ := by
        refine Finset.sum_le_sum fun ij _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
        · exact abs_mul_le_weightedLInfNorm _ _ _
        · exact mul_nonneg (inv_nonneg.mpr (svecMaxWeight_pos n ij).le) (abs_nonneg _)
      _ = entryL1Norm (A : Matrix (Fin n) (Fin n) ℝ) * ‖y‖ := by
        rw [← Finset.sum_mul, sum_inv_svecMaxWeight_mul_abs_svec]

@[simp, grind =]
theorem svecDual_apply {n : ℕ} (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (y : WithLInfWeight (svecMaxWeight n)) :
    svecDual A y =
      ((TauCeti.symmetricOrthonormalBasis n).repr A : TauCeti.upperTriangle n → ℝ) ⬝ᵥ y.toFun :=
  rfl

theorem svecDual_apply_svec {n : ℕ}
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    svecDual A ⟨(TauCeti.symmetricOrthonormalBasis n).repr B⟩ = ⟪A, B⟫ := by
  rw [svecDual_apply, ← (TauCeti.symmetricOrthonormalBasis n).repr.inner_map_map A B,
    PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- For any symmetric matrix `A`, the strong-dual operator norm of `svecDual A` on
`WithLInfWeight (svecMaxWeight n)` equals the entrywise $\ell_1$ norm `entryL1Norm A`. -/
@[simp]
theorem norm_strongDual_svec_eq_entryL1Norm {n : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    ‖svecDual A‖ = entryL1Norm (A : Matrix (Fin n) (Fin n) ℝ) := by
  rw [WithLInfWeight.norm_strongDual_eq_sum_inv_mul_abs]
  have hsingle : ∀ ij : TauCeti.upperTriangle n,
      svecDual A ⟨Pi.single ij 1⟩ = (TauCeti.symmetricOrthonormalBasis n).repr A ij := fun ij ↦ by
    rw [svecDual_apply, dotProduct, Finset.sum_eq_single ij]
    · simp
    · intro ik _ hik
      simp [Pi.single_eq_of_ne hik]
    · intro hmem
      exact absurd (Finset.mem_univ ij) hmem
  simp_rw [hsingle, sum_inv_svecMaxWeight_mul_abs_svec]

/-- When `x : Fin n → ℝ` lies on the probability simplex (`∀ i, 0 ≤ x i` and `∑ i, x i = 1`),
the weighted $\ell_\infty$ dual norm of `symmVecMulVec x` equals `1`. -/
theorem norm_strongDual_svec_vecMulVec_eq_one {n : ℕ} {x : Fin n → ℝ}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ‖svecDual (symmVecMulVec x)‖ = 1 := by
  rw [norm_strongDual_svec_eq_entryL1Norm, entryL1Norm_def]
  simp only [coe_symmVecMulVec_apply]
  have hterm : ∀ i j : Fin n, |x i * x j| = x i * x j := fun i j ↦
    abs_of_nonneg (mul_nonneg (hx_nonneg i) (hx_nonneg j))
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hx_sum, mul_one]

end SvecMaxWeight

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness verifying `(TauCeti.symmetricOrthonormalBasis 2).repr` inner product,
`entryMaxNorm`, `entryL1Norm`, weighted $\ell_\infty$ norm, and unit dual norm on the simplex point
`![1/2, 1/2]`, versus strict separation `‖svecDual (symmVecMulVec ![1, 1])‖ = 4 ≠ 1` off the
simplex. -/
theorem exists_svec_weightedLInf_fin2_witness :
    ∃ (x y : Fin 2 → ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)),
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      entryMaxNorm (A : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
      weightedLInfNorm (svecMaxWeight 2) ((TauCeti.symmetricOrthonormalBasis 2).repr A) = 2 ∧
      entryL1Norm (A : Matrix (Fin 2) (Fin 2) ℝ) = 6 ∧
      ‖svecDual A‖ = 6 ∧
      ⟪(TauCeti.symmetricOrthonormalBasis 2).repr (symmVecMulVec x),
        (TauCeti.symmetricOrthonormalBasis 2).repr A⟫ = 3 / 2 ∧
      ‖svecDual (symmVecMulVec x)‖ = 1 ∧
      ‖svecDual (symmVecMulVec y)‖ = 4 ∧
      ‖svecDual (symmVecMulVec y)‖ ≠ 1 := by
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let y : Fin 2 → ℝ := ![1, 1]
  let A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨Matrix.of ![![1, 2], ![2, 1]],
      Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
        intro i j
        fin_cases i <;> fin_cases j <;> simp⟩
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_sum : ∑ i, x i = 1 := by rw [Fin.sum_univ_two]; norm_num [x]
  have hmax : entryMaxNorm (A : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    apply le_antisymm
    · rw [entryMaxNorm_le_iff]
      refine ⟨by norm_num, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · simpa [A] using abs_entry_le_entryMaxNorm (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hwmax :
      weightedLInfNorm (svecMaxWeight 2) ((TauCeti.symmetricOrthonormalBasis 2).repr A) = 2 := by
    rw [weightedLInfNorm_svecMaxWeight_svec, hmax]
  have hl1 : entryL1Norm (A : Matrix (Fin 2) (Fin 2) ℝ) = 6 := by
    rw [entryL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A]
  have hdualA : ‖svecDual A‖ = 6 := by
    rw [norm_strongDual_svec_eq_entryL1Norm, hl1]
  have hinner :
      ⟪(TauCeti.symmetricOrthonormalBasis 2).repr (symmVecMulVec x),
        (TauCeti.symmetricOrthonormalBasis 2).repr A⟫ = 3 / 2 := by
    rw [← dotProduct_svec_vecMulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A]
    norm_num [x]
  have hdualx : ‖svecDual (symmVecMulVec x)‖ = 1 :=
    norm_strongDual_svec_vecMulVec_eq_one hx_nonneg hx_sum
  have hdualy : ‖svecDual (symmVecMulVec y)‖ = 4 := by
    rw [norm_strongDual_svec_eq_entryL1Norm, entryL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [y]
  exact ⟨x, y, A, hx_nonneg, hx_sum, hmax, hwmax, hl1, hdualA, hinner, hdualx, hdualy, by linarith⟩

end Witnesses

end Matrix

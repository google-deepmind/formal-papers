module

public import PaperLib.RepresentationTheory.Symmetric.YoungIdempotent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RepresentationTheory.Symmetric.Vanishing

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Factorization

/-!
# Fayers Numbers, Sign-Twisted Matrices, and Integer Inverses

For an arbitrary Young diagram $\mu$ of size $N$, Fayers's signed pairing compares the column
equivalence classes of standard Young tableaux $\alpha \in \mathrm{SYT}(\mu)$ against those of
$\beta \in \mathrm{SYT}(\mu^t)$ by measuring the permutation sign from the column-superstandard
tableau $1_\mu = \mathrm{colSuperstandard}\,\mu$ to the unique filling $\gamma(\alpha, \beta)$
sharing rows with $\beta^t$ and columns with $\alpha$, when one exists.

Reindexing columns along transposition places both the Fayers matrix $F_\mu$ and its sign-twisted
counterpart $(\mathcal{E} F \mathcal{E})_\mu$ in upper block-triangular form with respect to
Young's lexicographic row-index order `RowIndexLt`, with diagonal entries $\pm 1$. Hence both
matrices are unimodular over $\mathbb{Z}$ and yield an explicit integer inverse-transpose matrix
$\Phi_\mu = ((\mathcal{E} F \mathcal{E})_\mu)^{-T}$.

## Main declarations

* `YoungDiagram.fayersSign`, `YoungDiagram.fayersConjSign`: the Fayers sign
  $\varepsilon(t) \in \mathbb{Z}^\times$ relative to `StandardYoungTableau.colSuperstandard μ`, and
  the conjugate sign $\varepsilon'(\beta) = \varepsilon(\beta^t)$.
* `YoungDiagram.fayersTableau`, `YoungDiagram.fayersNumber`: the canonical intersecting tableau
  row-equivalent to $\beta^t$ and column-equivalent to $\alpha$, and the Fayers number
  $[\alpha, \beta] \in \{-1, 0, 1\} \subset \mathbb{Z}$.
* `YoungDiagram.fayersMatrix`, `YoungDiagram.fayersSignedMatrix`: the integer matrices
  $F_\mu$ and $(\mathcal{E} F \mathcal{E})_\mu$ on $\mathrm{SYT}(\mu) \times \mathrm{SYT}(\mu^t)$.
* `YoungDiagram.blockTriangular_fayersMatrix`, `YoungDiagram.blockTriangular_fayersSignedMatrix`,
  `YoungDiagram.det_fayersMatrix_submatrix_transpose`,
  `YoungDiagram.det_fayersSignedMatrix_submatrix_transpose`, `YoungDiagram.isUnit_det_fayersMatrix`,
  `YoungDiagram.isUnit_det_fayersSignedMatrix`: row-index unitriangularity and unimodularity over
  $\mathbb{Z}$.
* `YoungDiagram.fayersPhi`, `YoungDiagram.fayersSignedMatrix_mul_fayersPhi_transpose`,
  `YoungDiagram.fayersPhi_transpose_mul_fayersSignedMatrix`,
  `YoungDiagram.fayersPhi_transpose_self`,
  `YoungDiagram.fayersPhi_transpose_eq_zero_of_rowIndexLt`, `YoungDiagram.fayersPhi_unique_right`:
  the integer inverse-transpose matrix $\Phi_\mu = ((\mathcal{E} F \mathcal{E})_\mu)^{-T}$, its
  triangularity, and its uniqueness characterization.
* `YoungDiagram.rectangleTwoTwoTableau`, `YoungDiagram.rectangleTwoTwoTableauEquiv`,
  `YoungDiagram.rectangleThreeTwoTableau`, `YoungDiagram.rectangleThreeTwoTableauEquiv`,
  `YoungDiagram.fayersSignedMatrix_two_two`, `YoungDiagram.fayersPhi_two_two`,
  `YoungDiagram.fayersNumber_three_two_last_first`,
  `YoungDiagram.fayersNumber_three_two_first_last`, `YoungDiagram.fayersSignedMatrix_three_two`,
  `YoungDiagram.fayersPhi_three_two`: explicit rectangular tableaux and witnesses on $(2, 2)$ and
  $(2, 2, 2)$.

## References

* Francis Brown, *Multivariable Vandermonde determinants, amalgams of matrices and Specht
  modules*, arXiv:2604.20390 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace YoungDiagram

open TauCeti TauCeti.YoungTableau TauCeti.StandardYoungTableau

/-! ### Fayers Signs -/

section Signs

/-- The Fayers sign $\varepsilon(t) \in \mathbb{Z}^\times$ of a $\mu$-tableau `t`: the sign of the
unique permutation carrying `StandardYoungTableau.colSuperstandard μ` to `t`. -/
noncomputable def fayersSign (μ : YoungDiagram) (t : YoungTableau μ) : ℤˣ :=
  Equiv.Perm.sign (relabelPerm (colSuperstandard μ).toTableau t)

/-- Definitional unfolding of `YoungDiagram.fayersSign`. -/
theorem fayersSign_def (μ : YoungDiagram) (t : YoungTableau μ) :
    fayersSign μ t = Equiv.Perm.sign (relabelPerm (colSuperstandard μ).toTableau t) :=
  (rfl)

@[simp]
theorem fayersSign_colSuperstandard (μ : YoungDiagram) :
    fayersSign μ (colSuperstandard μ).toTableau = 1 := by
  rw [fayersSign_def]
  have h : relabelPerm (colSuperstandard μ).toTableau (colSuperstandard μ).toTableau = 1 := by
    ext k; simp
  rw [h, map_one]

@[simp]
theorem fayersSign_relabel {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    fayersSign μ (relabel σ t) = Equiv.Perm.sign σ * fayersSign μ t := by
  rw [fayersSign_def, fayersSign_def]
  have h : relabelPerm (colSuperstandard μ).toTableau (relabel σ t) =
      σ * relabelPerm (colSuperstandard μ).toTableau t := by
    ext k; simp
  rw [h, map_mul]

/-- The Fayers sign squares to `1` in `ℤˣ`. -/
theorem fayersSign_mul_self (μ : YoungDiagram) (t : YoungTableau μ) :
    fayersSign μ t * fayersSign μ t = 1 :=
  Int.units_mul_self (fayersSign μ t)

/-- The integer cast of the Fayers sign squares to `1`. -/
theorem intCast_fayersSign_sq (μ : YoungDiagram) (t : YoungTableau μ) :
    (fayersSign μ t : ℤ) * (fayersSign μ t : ℤ) = 1 :=
  Int.units_coe_mul_self (fayersSign μ t)

/-- The conjugate Fayers sign $\varepsilon'(\beta) := \varepsilon(\beta^t)$ of a standard
tableau $\beta \in \mathrm{SYT}(\mu^t)$. -/
noncomputable def fayersConjSign (μ : YoungDiagram) (β : StandardYoungTableau μ.transpose) : ℤˣ :=
  fayersSign μ ((transposeEquiv μ).symm β).toTableau

/-- Definitional unfolding of `YoungDiagram.fayersConjSign`. -/
theorem fayersConjSign_def (μ : YoungDiagram) (β : StandardYoungTableau μ.transpose) :
    fayersConjSign μ β = fayersSign μ ((transposeEquiv μ).symm β).toTableau :=
  (rfl)

@[simp]
theorem fayersConjSign_transpose (μ : YoungDiagram) (α : StandardYoungTableau μ) :
    fayersConjSign μ α.transpose = fayersSign μ α.toTableau := by
  rw [fayersConjSign_def, ← transposeEquiv_apply, Equiv.symm_apply_apply]

/-- `fayersConjSign μ β` agrees with the permutation sign from
`(colSuperstandard μ).transpose` (= `rowSuperstandard μ.transpose`) to `β`. -/
theorem fayersConjSign_eq_sign_relabelPerm_rowSuperstandard (μ : YoungDiagram)
    (β : StandardYoungTableau μ.transpose) :
    fayersConjSign μ β =
      Equiv.Perm.sign (relabelPerm (rowSuperstandard μ.transpose).toTableau β.toTableau) := by
  rw [fayersConjSign_def, fayersSign_def]
  set b := (transposeEquiv μ).symm β
  have hb : b.transpose = β := by
    rw [← transposeEquiv_apply, Equiv.apply_symm_apply]
  have hperm : relabelPerm (rowSuperstandard μ.transpose).toTableau β.toTableau =
      (finCongr (YoungDiagram.card_transpose μ).symm).permCongr
        (relabelPerm (colSuperstandard μ).toTableau b.toTableau) := by
    ext k
    rw [relabelPerm_apply, ← hb, transpose_toTableau, Equiv.permCongr_apply, finCongr_apply,
      relabelPerm_apply, ← transpose_colSuperstandard, transpose_toTableau,
      transpose_symm_apply, transpose_apply, Equiv.apply_symm_apply]
    simp only [Fin.val_cast, finCongr_symm, finCongr_apply]
  rw [hperm, Equiv.Perm.sign_permCongr]

end Signs

/-! ### Canonical Intersecting Tableau and Fayers Number -/

private theorem fayersTableau_mem_and_inj {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    (∀ x : Fin μ.card,
      (rowIndex ((transposeEquiv μ).symm β).toTableau x, colIndex α.toTableau x) ∈ μ) ∧
    Function.Injective (fun x : Fin μ.card ↦
      (rowIndex ((transposeEquiv μ).symm β).toTableau x, colIndex α.toTableau x)) := by
  set b : YoungTableau μ := ((transposeEquiv μ).symm β).toTableau
  set σ : Equiv.Perm (Fin μ.card) := relabelPerm b α.toTableau
  have hα : relabel σ b = α.toTableau := relabel_relabelPerm b α.toTableau
  have hinj_pair : Function.Injective fun x : Fin μ.card ↦
      (rowIndex b x, colIndex α.toTableau x) := by
    intro x y hxy
    rw [Prod.mk.injEq] at hxy
    by_contra hne
    exact h ((rowMeetsColumnTwice_def _ _).mpr ⟨x, y, hne, hxy.1, hxy.2⟩)
  refine ⟨fun x ↦ ?_, hinj_pair⟩
  have hinj' : Function.Injective fun z : Fin μ.card ↦ (rowIndex b z, colIndex b (σ⁻¹ z)) := by
    simpa only [← hα, colIndex_relabel] using hinj_pair
  have hlt := colIndex_lt_rowLen_of_injective b σ⁻¹ hinj' x
  have hcol : colIndex b (σ⁻¹ x) = colIndex α.toTableau x := by
    rw [← hα, colIndex_relabel]
  rw [hcol] at hlt
  exact YoungDiagram.mem_iff_lt_rowLen.mpr hlt

private noncomputable def fayersTableauCellFun {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    Fin μ.card → ↥μ.cells := fun x ↦
  ⟨(rowIndex ((transposeEquiv μ).symm β).toTableau x, colIndex α.toTableau x),
    (YoungDiagram.mem_cells _).mpr ((fayersTableau_mem_and_inj α β h).1 x)⟩

private theorem fayersTableauCellFun_bijective {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    Function.Bijective (fayersTableauCellFun α β h) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ hxy ↦ (fayersTableau_mem_and_inj α β h).2 (congrArg Subtype.val hxy), by simp⟩

/-- When no row of $b = \beta^t$ meets a column of $\alpha$ twice, `fayersTableau α β h` is the
unique $\mu$-tableau whose rows coincide with those of $b$ and whose columns coincide with those of
$\alpha$. -/
noncomputable def fayersTableau {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    YoungTableau μ :=
  (Equiv.ofBijective (fayersTableauCellFun α β h) (fayersTableauCellFun_bijective α β h)).symm

@[simp]
theorem rowIndex_fayersTableau {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau)
    (x : Fin μ.card) :
    rowIndex (fayersTableau α β h) x = rowIndex ((transposeEquiv μ).symm β).toTableau x := by
  rw [rowIndex_def, fayersTableau, Equiv.symm_symm, Equiv.coe_ofBijective]
  rfl

@[simp]
theorem colIndex_fayersTableau {μ : YoungDiagram} (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau)
    (x : Fin μ.card) :
    colIndex (fayersTableau α β h) x = colIndex α.toTableau x := by
  rw [colIndex_def, fayersTableau, Equiv.symm_symm, Equiv.coe_ofBijective]
  rfl

/-- Any $\mu$-tableau with the same row partition as $\beta^t$ and column partition as $\alpha$
equals `fayersTableau α β h`. -/
theorem eq_fayersTableau_of_rowIndex_eq_of_colIndex_eq {μ : YoungDiagram}
    (α : StandardYoungTableau μ) (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau)
    {γ : YoungTableau μ}
    (hrow : ∀ x, rowIndex γ x = rowIndex ((transposeEquiv μ).symm β).toTableau x)
    (hcol : ∀ x, colIndex γ x = colIndex α.toTableau x) :
    γ = fayersTableau α β h := by
  ext c
  exact congrArg Fin.val <| rowIndex_colIndex_injective (fayersTableau α β h) <| Prod.ext
    (by dsimp only; rw [rowIndex_fayersTableau, ← hrow (γ c), rowIndex_apply, rowIndex_apply])
    (by dsimp only; rw [colIndex_fayersTableau, ← hcol (γ c), colIndex_apply, colIndex_apply])

@[simp]
theorem fayersTableau_transpose_self {μ : YoungDiagram} (α : StandardYoungTableau μ) :
    fayersTableau α α.transpose
      (by rw [← transposeEquiv_apply, Equiv.symm_apply_apply]
          exact not_rowMeetsColumnTwice_self α.toTableau) = α.toTableau := by
  refine (eq_fayersTableau_of_rowIndex_eq_of_colIndex_eq α α.transpose _ ?_ fun _ ↦ rfl).symm
  intro x
  rw [← transposeEquiv_apply, Equiv.symm_apply_apply]

/-- When no row of $b = \beta^t$ meets a column of $\alpha$ twice, the permutation sending $b$
to $\alpha$ factors as $p q$ with $p \in \mathrm{Row}(b)$, $q \in \mathrm{Col}(b)$, and
$p \cdot b = \gamma(\alpha, \beta)$. -/
theorem exists_mul_eq_relabelPerm_of_not_rowMeetsColumnTwice {μ : YoungDiagram}
    (α : StandardYoungTableau μ) (β : StandardYoungTableau μ.transpose)
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    ∃ p ∈ rowSubgroup ((transposeEquiv μ).symm β).toTableau,
      ∃ q ∈ colSubgroup ((transposeEquiv μ).symm β).toTableau,
        relabelPerm ((transposeEquiv μ).symm β).toTableau α.toTableau = p * q ∧
          relabel p ((transposeEquiv μ).symm β).toTableau = fayersTableau α β h := by
  set b := ((transposeEquiv μ).symm β).toTableau
  let σ : Equiv.Perm (Fin μ.card) := relabelPerm b α.toTableau
  have hrel : ¬ RowMeetsColumnTwice b (relabel σ b) := by
    rwa [relabel_relabelPerm]
  obtain ⟨p, hp, q, hq, hσ⟩ := Set.mem_mul.mp (mem_mul_of_not_rowMeetsColumnTwice hrel)
  refine ⟨p, SetLike.mem_coe.mp hp, q, SetLike.mem_coe.mp hq, hσ.symm, ?_⟩
  refine eq_fayersTableau_of_rowIndex_eq_of_colIndex_eq α β h ?_ ?_
  · intro x
    rw [rowIndex_relabel, mem_rowSubgroup.mp (inv_mem (SetLike.mem_coe.mp hp))]
  · intro x
    have hα : relabel (p * q) b = α.toTableau := by rw [hσ, relabel_relabelPerm]
    rw [← hα, colIndex_relabel, colIndex_relabel, mul_inv_rev, Equiv.Perm.mul_apply,
      mem_colSubgroup.mp (inv_mem (SetLike.mem_coe.mp hq))]

/-- The Fayers number $[\alpha, \beta] \in \{-1, 0, 1\} \subset \mathbb{Z}$ for
$\alpha \in \mathrm{SYT}(\mu)$ and $\beta \in \mathrm{SYT}(\mu^t)$. -/
noncomputable def fayersNumber (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) : ℤ := by
  classical
  exact if h : RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau then 0
    else (fayersSign μ (fayersTableau α β h) : ℤ)

/-- Definitional unfolding of `YoungDiagram.fayersNumber`. -/
theorem fayersNumber_def (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) [Decidable (RowMeetsColumnTwice
      ((transposeEquiv μ).symm β).toTableau α.toTableau)] :
    fayersNumber μ α β =
      if h : RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau then 0
      else (fayersSign μ (fayersTableau α β h) : ℤ) := by
  classical
  simp only [fayersNumber]
  split_ifs <;> rfl

/-- If a row of $\beta^t$ meets a column of $\alpha$ twice, then $[\alpha, \beta] = 0$. -/
theorem fayersNumber_eq_zero_of_rowMeetsColumnTwice {μ : YoungDiagram}
    {α : StandardYoungTableau μ} {β : StandardYoungTableau μ.transpose}
    (h : RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    fayersNumber μ α β = 0 := by
  classical
  rw [fayersNumber_def]
  split_ifs
  rfl

/-- If no row of $\beta^t$ meets a column of $\alpha$ twice, then
$[\alpha, \beta] = \varepsilon(\gamma(\alpha, \beta))$. -/
theorem fayersNumber_eq_fayersSign {μ : YoungDiagram} {α : StandardYoungTableau μ}
    {β : StandardYoungTableau μ.transpose}
    (h : ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau) :
    fayersNumber μ α β = (fayersSign μ (fayersTableau α β h) : ℤ) := by
  classical
  rw [fayersNumber_def]
  split_ifs
  rfl

/-- The Fayers number $[\alpha, \beta]$ vanishes if and only if a row of $\beta^t$ meets a
column of $\alpha$ twice. -/
theorem fayersNumber_eq_zero_iff {μ : YoungDiagram} {α : StandardYoungTableau μ}
    {β : StandardYoungTableau μ.transpose} :
    fayersNumber μ α β = 0 ↔
      RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau := by
  by_cases h : RowMeetsColumnTwice ((transposeEquiv μ).symm β).toTableau α.toTableau
  · exact ⟨fun _ ↦ h, fun _ ↦ fayersNumber_eq_zero_of_rowMeetsColumnTwice h⟩
  · refine ⟨fun h0 ↦ ?_, fun h1 ↦ absurd h1 h⟩
    have h1 := intCast_fayersSign_sq μ (fayersTableau α β h)
    rw [fayersNumber_eq_fayersSign h] at h0
    rw [h0, zero_mul] at h1
    exact absurd h1 one_ne_zero.symm

/-- At a transposed pair $(\alpha, \alpha^t)$, $[\alpha, \alpha^t] = \varepsilon(\alpha)$. -/
@[simp]
theorem fayersNumber_transpose_self (μ : YoungDiagram) (α : StandardYoungTableau μ) :
    fayersNumber μ α α.transpose = (fayersSign μ α.toTableau : ℤ) := by
  have hnot :
      ¬ RowMeetsColumnTwice ((transposeEquiv μ).symm α.transpose).toTableau α.toTableau := by
    rw [← transposeEquiv_apply, Equiv.symm_apply_apply]
    exact not_rowMeetsColumnTwice_self α.toTableau
  rw [fayersNumber_eq_fayersSign hnot, fayersTableau_transpose_self]

/-- At $(1_\mu, 1_\mu^t)$, the Fayers number equals $1$. -/
theorem fayersNumber_colSuperstandard_self (μ : YoungDiagram) :
    fayersNumber μ (colSuperstandard μ) (colSuperstandard μ).transpose = 1 := by
  rw [fayersNumber_transpose_self, fayersSign_colSuperstandard, Units.val_one]

/-- Row-index triangularity of the Fayers number: if $\tau <_{\mathrm{row}} \alpha$, then
$[\alpha, \tau^t] = 0$. -/
theorem fayersNumber_eq_zero_of_rowIndexLt {μ : YoungDiagram} {α τ : StandardYoungTableau μ}
    (hlt : RowIndexLt τ α) : fayersNumber μ α τ.transpose = 0 := by
  refine fayersNumber_eq_zero_of_rowMeetsColumnTwice ?_
  rw [← transposeEquiv_apply, Equiv.symm_apply_apply]
  exact rowMeetsColumnTwice_of_rowIndexLt hlt

/-! ### Fayers Matrices, Unitriangularity, Invertibility, and `fayersPhi` -/

/-- The Fayers matrix $F_\mu \in M_{\mathrm{SYT}(\mu) \times \mathrm{SYT}(\mu^t)}(\mathbb{Z})$
with entries $(F_\mu)_{\alpha, \beta} = [\alpha, \beta]$. -/
noncomputable def fayersMatrix (μ : YoungDiagram) :
    Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℤ :=
  Matrix.of (fayersNumber μ)

/-- Definitional unfolding of `YoungDiagram.fayersMatrix`. -/
theorem fayersMatrix_def (μ : YoungDiagram) :
    fayersMatrix μ = Matrix.of (fayersNumber μ) :=
  (rfl)

@[simp]
theorem fayersMatrix_apply (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) :
    fayersMatrix μ α β = fayersNumber μ α β :=
  (rfl)

/-- The sign-twisted Fayers matrix $(\mathcal{E} F \mathcal{E})_\mu$ with entries
$\varepsilon(\alpha)\, [\alpha, \beta]\, \varepsilon'(\beta)$. -/
noncomputable def fayersSignedMatrix (μ : YoungDiagram) :
    Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℤ :=
  Matrix.of fun α β ↦
    (fayersSign μ α.toTableau : ℤ) * fayersNumber μ α β * (fayersConjSign μ β : ℤ)

/-- Definitional unfolding of `YoungDiagram.fayersSignedMatrix`. -/
theorem fayersSignedMatrix_def (μ : YoungDiagram) :
    fayersSignedMatrix μ = Matrix.of fun α β ↦
      (fayersSign μ α.toTableau : ℤ) * fayersNumber μ α β * (fayersConjSign μ β : ℤ) :=
  (rfl)

@[simp]
theorem fayersSignedMatrix_apply (μ : YoungDiagram) (α : StandardYoungTableau μ)
    (β : StandardYoungTableau μ.transpose) :
    fayersSignedMatrix μ α β =
      (fayersSign μ α.toTableau : ℤ) * fayersNumber μ α β * (fayersConjSign μ β : ℤ) :=
  (rfl)

/-- Diagonal entry $(F_\mu)_{\alpha, \alpha^t} = \varepsilon(\alpha)$. -/
theorem fayersMatrix_transpose_self (μ : YoungDiagram) (α : StandardYoungTableau μ) :
    fayersMatrix μ α α.transpose = (fayersSign μ α.toTableau : ℤ) := by
  rw [fayersMatrix_apply, fayersNumber_transpose_self]

/-- Diagonal entry $(\mathcal{E} F \mathcal{E})_{\alpha, \alpha^t} = \varepsilon(\alpha)$. -/
theorem fayersSignedMatrix_transpose_self (μ : YoungDiagram) (α : StandardYoungTableau μ) :
    fayersSignedMatrix μ α α.transpose = (fayersSign μ α.toTableau : ℤ) := by
  rw [fayersSignedMatrix_apply, fayersNumber_transpose_self, fayersConjSign_transpose,
    mul_assoc, intCast_fayersSign_sq, mul_one]

/-- Strictly lower entries $(F_\mu)_{\alpha, \tau^t}$ vanish when $\tau <_{\mathrm{row}} \alpha$. -/
theorem fayersMatrix_transpose_eq_zero_of_rowIndexLt {μ : YoungDiagram}
    {α τ : StandardYoungTableau μ} (hlt : RowIndexLt τ α) :
    fayersMatrix μ α τ.transpose = 0 := by
  rw [fayersMatrix_apply, fayersNumber_eq_zero_of_rowIndexLt hlt]

/-- Strictly lower entries $(\mathcal{E} F \mathcal{E})_{\alpha, \tau^t}$ vanish when
$\tau <_{\mathrm{row}} \alpha$. -/
theorem fayersSignedMatrix_transpose_eq_zero_of_rowIndexLt {μ : YoungDiagram}
    {α τ : StandardYoungTableau μ} (hlt : RowIndexLt τ α) :
    fayersSignedMatrix μ α τ.transpose = 0 := by
  rw [fayersSignedMatrix_apply, fayersNumber_eq_zero_of_rowIndexLt hlt, mul_zero, zero_mul]

/-- Young's lexicographic row-index key embedding `StandardYoungTableau μ` into
`Lex (Fin μ.card → ℕ)`. -/
private noncomputable def rowLexKey {μ : YoungDiagram} (t : StandardYoungTableau μ) :
    Lex (Fin μ.card → ℕ) :=
  toLex fun i : Fin μ.card ↦ rowIndex t.toTableau i

private theorem rowLexKey_injective (μ : YoungDiagram) :
    Function.Injective (rowLexKey (μ := μ)) := fun _ _ h ↦
  eq_of_rowIndex_eq (congrFun (ofLex_inj.mp h))

/-- Reindexing columns along transposition puts $F_\mu$ in upper block-triangular form with respect
to Young's lexicographic row-index order. -/
theorem blockTriangular_fayersMatrix (μ : YoungDiagram) :
    ((fayersMatrix μ).submatrix id (transposeEquiv μ)).BlockTriangular
      (fun t : StandardYoungTableau μ ↦
        (toLex fun i : Fin μ.card ↦ rowIndex t.toTableau i)) := by
  intro α τ hlt
  change RowIndexLt τ α at hlt
  simp only [Matrix.submatrix_apply, id_eq, transposeEquiv_apply]
  exact fayersMatrix_transpose_eq_zero_of_rowIndexLt hlt

/-- Reindexing columns along transposition puts $(\mathcal{E} F \mathcal{E})_\mu$ in upper
block-triangular form with respect to Young's lexicographic row-index order. -/
theorem blockTriangular_fayersSignedMatrix (μ : YoungDiagram) :
    ((fayersSignedMatrix μ).submatrix id (transposeEquiv μ)).BlockTriangular
      (fun t : StandardYoungTableau μ ↦
        (toLex fun i : Fin μ.card ↦ rowIndex t.toTableau i)) := by
  intro α τ hlt
  change RowIndexLt τ α at hlt
  simp only [Matrix.submatrix_apply, id_eq, transposeEquiv_apply]
  exact fayersSignedMatrix_transpose_eq_zero_of_rowIndexLt hlt

private theorem det_eq_prod_diag_of_blockTriangular_rowLexKey {μ : YoungDiagram}
    (M : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ) ℤ)
    (hbt : M.BlockTriangular (rowLexKey (μ := μ))) :
    M.det = ∏ α : StandardYoungTableau μ, M α α := by
  classical
  rw [Matrix.BlockTriangular.det hbt]
  refine (Finset.prod_bij (fun α _ ↦ rowLexKey α) (fun α _ ↦ Finset.mem_image_of_mem _
    (Finset.mem_univ α)) (fun _ _ _ _ h ↦ rowLexKey_injective μ h)
    (fun b hb ↦ by
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨α, Finset.mem_univ α, rfl⟩)
    fun α _ ↦ ?_).symm
  let this : Unique { x : StandardYoungTableau μ // rowLexKey x = rowLexKey α } :=
    ⟨⟨⟨α, rfl⟩⟩, fun y ↦ Subtype.ext (rowLexKey_injective μ y.property)⟩
  rw [Matrix.det_unique]
  rfl

/-- Determinant of the column-reindexed Fayers matrix over $\mathbb{Z}$. -/
theorem det_fayersMatrix_submatrix_transpose (μ : YoungDiagram) :
    ((fayersMatrix μ).submatrix id (transposeEquiv μ)).det =
      ∏ α : StandardYoungTableau μ, (fayersSign μ α.toTableau : ℤ) := by
  rw [det_eq_prod_diag_of_blockTriangular_rowLexKey _ (blockTriangular_fayersMatrix μ)]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, transposeEquiv_apply, fayersMatrix_transpose_self]

/-- Determinant of the column-reindexed sign-twisted Fayers matrix over $\mathbb{Z}$. -/
theorem det_fayersSignedMatrix_submatrix_transpose (μ : YoungDiagram) :
    ((fayersSignedMatrix μ).submatrix id (transposeEquiv μ)).det =
      ∏ α : StandardYoungTableau μ, (fayersSign μ α.toTableau : ℤ) := by
  rw [det_eq_prod_diag_of_blockTriangular_rowLexKey _ (blockTriangular_fayersSignedMatrix μ)]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, transposeEquiv_apply, fayersSignedMatrix_transpose_self]

/-- The Fayers matrix has unit determinant over $\mathbb{Z}$. -/
theorem isUnit_det_fayersMatrix (μ : YoungDiagram) :
    IsUnit ((fayersMatrix μ).submatrix id (transposeEquiv μ)).det := by
  rw [det_fayersMatrix_submatrix_transpose]
  exact IsUnit.prod_univ_iff.mpr fun α ↦ Units.isUnit (fayersSign μ α.toTableau)

/-- The sign-twisted Fayers matrix has unit determinant over $\mathbb{Z}$. -/
theorem isUnit_det_fayersSignedMatrix (μ : YoungDiagram) :
    IsUnit ((fayersSignedMatrix μ).submatrix id (transposeEquiv μ)).det := by
  rw [det_fayersSignedMatrix_submatrix_transpose]
  exact IsUnit.prod_univ_iff.mpr fun α ↦ Units.isUnit (fayersSign μ α.toTableau)

/-- The integer inverse-transpose matrix $\Phi_\mu := ((\mathcal{E} F \mathcal{E})_\mu)^{-T}$ on
$\mathrm{SYT}(\mu) \times \mathrm{SYT}(\mu^t)$. -/
noncomputable def fayersPhi (μ : YoungDiagram) :
    Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℤ :=
  (((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹)ᵀ.submatrix id
    (transposeEquiv μ).symm

/-- Definitional unfolding of `YoungDiagram.fayersPhi`. -/
theorem fayersPhi_def (μ : YoungDiagram) :
    fayersPhi μ =
      (((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹)ᵀ.submatrix id
        (transposeEquiv μ).symm :=
  (rfl)

/-- Right inverse-transpose identity $(\mathcal{E} F \mathcal{E})_\mu \Phi_\mu^T = I$. -/
theorem fayersSignedMatrix_mul_fayersPhi_transpose (μ : YoungDiagram) :
    fayersSignedMatrix μ * (fayersPhi μ)ᵀ = 1 := by
  classical
  ext α γ
  rw [Matrix.mul_apply, fayersPhi_def]
  have hreindex : ∑ β : StandardYoungTableau μ.transpose,
      fayersSignedMatrix μ α β *
        ((((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹)ᵀ.submatrix id
          (transposeEquiv μ).symm)ᵀ β γ =
      ∑ δ : StandardYoungTableau μ,
        (fayersSignedMatrix μ).submatrix id (transposeEquiv μ) α δ *
          ((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹ δ γ := by
    refine Fintype.sum_equiv (transposeEquiv μ).symm _ _ fun β ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
  rw [hreindex, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_det_fayersSignedMatrix μ)]

/-- Left inverse-transpose identity $\Phi_\mu^T (\mathcal{E} F \mathcal{E})_\mu = I$. -/
theorem fayersPhi_transpose_mul_fayersSignedMatrix (μ : YoungDiagram) :
    (fayersPhi μ)ᵀ * fayersSignedMatrix μ = 1 := by
  classical
  ext β₁ β₂
  rw [Matrix.mul_apply, fayersPhi_def]
  have hmul :
      ∑ α : StandardYoungTableau μ,
        ((((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹)ᵀ.submatrix id
          (transposeEquiv μ).symm)ᵀ β₁ α * fayersSignedMatrix μ α β₂ =
      (((fayersSignedMatrix μ).submatrix id (transposeEquiv μ))⁻¹ *
        ((fayersSignedMatrix μ).submatrix id (transposeEquiv μ)))
        ((transposeEquiv μ).symm β₁) ((transposeEquiv μ).symm β₂) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
  rw [hmul, Matrix.nonsing_inv_mul _ (isUnit_det_fayersSignedMatrix μ),
    Matrix.one_apply, Matrix.one_apply]
  simp only [(transposeEquiv μ).symm.injective.eq_iff]

/-- Transposed identity $(\mathcal{E} F \mathcal{E})_\mu^T \Phi_\mu = I$. -/
theorem fayersSignedMatrix_transpose_mul_fayersPhi (μ : YoungDiagram) :
    (fayersSignedMatrix μ)ᵀ * fayersPhi μ = 1 := by
  have h := congrArg Matrix.transpose (fayersPhi_transpose_mul_fayersSignedMatrix μ)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- Transposed identity $\Phi_\mu (\mathcal{E} F \mathcal{E})_\mu^T = I$. -/
theorem fayersPhi_mul_fayersSignedMatrix_transpose (μ : YoungDiagram) :
    fayersPhi μ * (fayersSignedMatrix μ)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (fayersSignedMatrix_mul_fayersPhi_transpose μ)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- Reverse triangularity of $\Phi_\mu$: if $\alpha <_{\mathrm{row}} \tau$, then
$(\Phi_\mu)_{\alpha, \tau^t} = 0$. -/
theorem fayersPhi_transpose_eq_zero_of_rowIndexLt {μ : YoungDiagram}
    {α τ : StandardYoungTableau μ} (hlt : RowIndexLt α τ) :
    fayersPhi μ α τ.transpose = 0 := by
  classical
  let M : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ) ℤ :=
    (fayersSignedMatrix μ).submatrix id (transposeEquiv μ)
  let N : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ) ℤ := M⁻¹
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M (isUnit_det_fayersSignedMatrix μ)
  have hwf : WellFounded (fun z y : StandardYoungTableau μ ↦ RowIndexLt y z) :=
    @Finite.wellFounded_of_trans_of_irrefl (StandardYoungTableau μ) inferInstance
      (fun z y ↦ RowIndexLt y z) ⟨fun _ _ _ h₁ h₂ ↦ RowIndexLt.trans h₂ h₁⟩
      ⟨fun _ ↦ rowIndexLt_irrefl _⟩
  have hvan : ∀ x : StandardYoungTableau μ, RowIndexLt α x → N x α = 0 :=
    fun x ↦ hwf.induction (C := fun z ↦ RowIndexLt α z → N z α = 0) x fun y ih hay ↦ by
    have hzero : (M * N) y α = 0 := by
      rw [hMN, Matrix.one_apply_ne fun heq ↦ by rw [heq] at hay; exact rowIndexLt_irrefl α hay]
    rw [Matrix.mul_apply] at hzero
    have hsum : ∑ z : StandardYoungTableau μ, M y z * N z α = M y y * N y α := by
      refine Finset.sum_eq_single y (fun z _ hzy ↦ ?_) (fun hy ↦ absurd (Finset.mem_univ y) hy)
      rcases rowIndexLt_trichotomous z y with hlt_zy | rfl | hgt_zy
      · have hMz : M y z = 0 := by
          simp only [M, Matrix.submatrix_apply, id_eq, transposeEquiv_apply]
          exact fayersSignedMatrix_transpose_eq_zero_of_rowIndexLt hlt_zy
        rw [hMz, zero_mul]
      · exact absurd rfl hzy
      · have hNz : N z α = 0 := ih z hgt_zy (RowIndexLt.trans hay hgt_zy)
        rw [hNz, mul_zero]
    rw [hsum] at hzero
    have hMyy : M y y = (fayersSign μ y.toTableau : ℤ) := by
      simp only [M, Matrix.submatrix_apply, id_eq, transposeEquiv_apply,
        fayersSignedMatrix_transpose_self]
    rw [hMyy] at hzero
    have hmul := congrArg ((fayersSign μ y.toTableau : ℤ) * ·) hzero
    rw [mul_zero, ← mul_assoc, intCast_fayersSign_sq, one_mul] at hmul
    exact hmul
  rw [fayersPhi_def, Matrix.submatrix_apply, id_eq, ← transposeEquiv_apply,
    Equiv.symm_apply_apply, Matrix.transpose_apply]
  exact hvan τ hlt

/-- Diagonal entries of $\Phi_\mu$: $(\Phi_\mu)_{\alpha, \alpha^t} = \varepsilon(\alpha)$. -/
@[simp]
theorem fayersPhi_transpose_self (μ : YoungDiagram) (α : StandardYoungTableau μ) :
    fayersPhi μ α α.transpose = (fayersSign μ α.toTableau : ℤ) := by
  classical
  let M : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ) ℤ :=
    (fayersSignedMatrix μ).submatrix id (transposeEquiv μ)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_det_fayersSignedMatrix μ)
  have hdiag := congrFun (congrFun hMN α) α
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  have hsum : ∑ z : StandardYoungTableau μ, M α z * M⁻¹ z α = M α α * M⁻¹ α α := by
    refine Finset.sum_eq_single α (fun z _ hza ↦ ?_) (fun h ↦ absurd (Finset.mem_univ α) h)
    rcases rowIndexLt_trichotomous z α with hlt | rfl | hgt
    · have hMz : M α z = 0 := by
        simp only [M, Matrix.submatrix_apply, id_eq, transposeEquiv_apply]
        exact fayersSignedMatrix_transpose_eq_zero_of_rowIndexLt hlt
      rw [hMz, zero_mul]
    · exact absurd rfl hza
    · have hNz : M⁻¹ z α = 0 := by
        have hphi := fayersPhi_transpose_eq_zero_of_rowIndexLt hgt
        rwa [fayersPhi_def, Matrix.submatrix_apply, id_eq, ← transposeEquiv_apply,
          Equiv.symm_apply_apply, Matrix.transpose_apply] at hphi
      rw [hNz, mul_zero]
  rw [hsum] at hdiag
  have hMaa : M α α = (fayersSign μ α.toTableau : ℤ) := by
    simp only [M, Matrix.submatrix_apply, id_eq, transposeEquiv_apply,
      fayersSignedMatrix_transpose_self]
  rw [hMaa] at hdiag
  have hmul := congrArg ((fayersSign μ α.toTableau : ℤ) * ·) hdiag
  rw [mul_one, ← mul_assoc, intCast_fayersSign_sq, one_mul] at hmul
  rw [fayersPhi_def, Matrix.submatrix_apply, id_eq, ← transposeEquiv_apply,
    Equiv.symm_apply_apply, Matrix.transpose_apply]
  exact hmul

/-- Uniqueness characterization of $\Phi_\mu$ over any commutative ring $R$: any matrix
$C$ satisfying $(\mathcal{E} F \mathcal{E})_\mu C^T = I$ agrees with $\Phi_\mu$. -/
theorem fayersPhi_unique_right {R : Type*} [CommRing R] {μ : YoungDiagram}
    (C : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) R)
    (h : (fayersSignedMatrix μ).map (Int.castRingHom R) * Cᵀ = 1) :
    C = (fayersPhi μ).map (Int.castRingHom R) := by
  have hleft : ((fayersPhi μ).map (Int.castRingHom R))ᵀ *
      (fayersSignedMatrix μ).map (Int.castRingHom R) = 1 := by
    have htr : ((fayersPhi μ).map (Int.castRingHom R))ᵀ =
        ((fayersPhi μ)ᵀ).map (Int.castRingHom R) := rfl
    rw [htr, ← Matrix.map_mul, fayersPhi_transpose_mul_fayersSignedMatrix,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have htrans : Cᵀ = ((fayersPhi μ).map (Int.castRingHom R))ᵀ := by
    calc
      Cᵀ = 1 * Cᵀ := (Matrix.one_mul _).symm
      _ = ((fayersPhi μ).map (Int.castRingHom R))ᵀ *
            ((fayersSignedMatrix μ).map (Int.castRingHom R) * Cᵀ) := by
          rw [← Matrix.mul_assoc, hleft]
      _ = ((fayersPhi μ).map (Int.castRingHom R))ᵀ := by rw [h, Matrix.mul_one]
  simpa using congrArg Matrix.transpose htrans

/-! ### Explicit Rectangular Witnesses -/

section Witnesses

private def rectCellEquiv (m n : ℕ) :
    ↥(YoungDiagram.rect m n).cells ≃ Fin m × Fin n where
  toFun c :=
    let hc := YoungDiagram.mem_rect.mp ((YoungDiagram.mem_cells _).mp c.property)
    (⟨c.val.1, hc.1⟩, ⟨c.val.2, hc.2⟩)
  invFun p :=
    ⟨(p.1.val, p.2.val), (YoungDiagram.mem_cells _).mpr
      (YoungDiagram.mem_rect.mpr ⟨p.1.isLt, p.2.isLt⟩)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Fin.ext rfl) (Fin.ext rfl)

private def rectTableauFun {m n : ℕ} (f : Fin m → Fin n → Fin (m * n)) :
    ↥(YoungDiagram.rect m n).cells → Fin (YoungDiagram.rect m n).card :=
  fun c ↦ Fin.cast (YoungDiagram.card_rect m n).symm
    (f (rectCellEquiv m n c).1 (rectCellEquiv m n c).2)

private theorem rectTableauFun_bijective {m n : ℕ} {f : Fin m → Fin n → Fin (m * n)}
    (hinj : Function.Injective fun p : Fin m × Fin n ↦ f p.1 p.2) :
    Function.Bijective (rectTableauFun f) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro c₁ c₂ h
    exact (rectCellEquiv m n).injective (hinj (Fin.ext (by
      simpa [rectTableauFun] using congrArg Fin.val h)))
  · rw [Fintype.card_coe]
    exact (Fintype.card_fin _).symm

private noncomputable def rectTableau {m n : ℕ} (f : Fin m → Fin n → Fin (m * n))
    (hinj : Function.Injective fun p : Fin m × Fin n ↦ f p.1 p.2)
    (hrow : ∀ (i : Fin m) (j₁ j₂ : Fin n), j₁ < j₂ → f i j₁ < f i j₂)
    (hcol : ∀ (i₁ i₂ : Fin m) (j : Fin n), i₁ < i₂ → f i₁ j < f i₂ j) :
    StandardYoungTableau (YoungDiagram.rect m n) where
  toTableau := Equiv.ofBijective (rectTableauFun f) (rectTableauFun_bijective hinj)
  row_strict' := fun {i j₁ j₂} hj hmem ↦ by
    obtain ⟨hi, hj₂⟩ := YoungDiagram.mem_rect.mp hmem
    exact Fin.lt_def.mpr (hrow ⟨i, hi⟩ ⟨j₁, hj.trans hj₂⟩ ⟨j₂, hj₂⟩ hj)
  col_strict' := fun {i₁ i₂ j} hi hmem ↦ by
    obtain ⟨hi₂, hj⟩ := YoungDiagram.mem_rect.mp hmem
    exact Fin.lt_def.mpr (hcol ⟨i₁, hi.trans hi₂⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ hi)

private theorem rectTableau_toTableau_apply {m n : ℕ} (f : Fin m → Fin n → Fin (m * n))
    (hinj : Function.Injective fun p : Fin m × Fin n ↦ f p.1 p.2)
    (hrow : ∀ (i : Fin m) (j₁ j₂ : Fin n), j₁ < j₂ → f i j₁ < f i j₂)
    (hcol : ∀ (i₁ i₂ : Fin m) (j : Fin n), i₁ < i₂ → f i₁ j < f i₂ j)
    (i : Fin m) (j : Fin n)
    (hmem : (i.val, j.val) ∈ (YoungDiagram.rect m n).cells) :
    ((rectTableau f hinj hrow hcol).toTableau ⟨(i.val, j.val), hmem⟩).val = (f i j).val := by
  simp only [rectTableau, Equiv.coe_ofBijective, rectTableauFun, Fin.val_cast, rectCellEquiv]
  rfl

private theorem rowIndex_rectTableau {m n : ℕ} {f : Fin m → Fin n → Fin (m * n)}
    {hinj : Function.Injective fun p : Fin m × Fin n ↦ f p.1 p.2}
    {hrow : ∀ (i : Fin m) (j₁ j₂ : Fin n), j₁ < j₂ → f i j₁ < f i j₂}
    {hcol : ∀ (i₁ i₂ : Fin m) (j : Fin n), i₁ < i₂ → f i₁ j < f i₂ j}
    (i : Fin m) (j : Fin n) {k : Fin (YoungDiagram.rect m n).card}
    (hk : (f i j).val = k.val) :
    rowIndex (rectTableau f hinj hrow hcol).toTableau k = i.val := by
  have hmem : (i.val, j.val) ∈ (YoungDiagram.rect m n).cells :=
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rect.mpr ⟨i.isLt, j.isLt⟩)
  have hc : (rectTableau f hinj hrow hcol).toTableau ⟨(i.val, j.val), hmem⟩ = k :=
    Fin.ext ((rectTableau_toTableau_apply f hinj hrow hcol i j hmem).trans hk)
  rw [← hc, rowIndex_apply]

private theorem colIndex_rectTableau {m n : ℕ} {f : Fin m → Fin n → Fin (m * n)}
    {hinj : Function.Injective fun p : Fin m × Fin n ↦ f p.1 p.2}
    {hrow : ∀ (i : Fin m) (j₁ j₂ : Fin n), j₁ < j₂ → f i j₁ < f i j₂}
    {hcol : ∀ (i₁ i₂ : Fin m) (j : Fin n), i₁ < i₂ → f i₁ j < f i₂ j}
    (i : Fin m) (j : Fin n) {k : Fin (YoungDiagram.rect m n).card}
    (hk : (f i j).val = k.val) :
    colIndex (rectTableau f hinj hrow hcol).toTableau k = j.val := by
  have hmem : (i.val, j.val) ∈ (YoungDiagram.rect m n).cells :=
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rect.mpr ⟨i.isLt, j.isLt⟩)
  have hc : (rectTableau f hinj hrow hcol).toTableau ⟨(i.val, j.val), hmem⟩ = k :=
    Fin.ext ((rectTableau_toTableau_apply f hinj hrow hcol i j hmem).trans hk)
  rw [← hc, colIndex_apply]

private theorem fayersSign_relabel_eq {μ : YoungDiagram} (σ : Equiv.Perm (Fin μ.card))
    (t : YoungTableau μ)
    (h : relabel σ (colSuperstandard μ).toTableau = t) :
    fayersSign μ t = Equiv.Perm.sign σ := by
  rw [← h, fayersSign_relabel, fayersSign_colSuperstandard, mul_one]

private theorem fayersNumber_eq_zero_of_labels {μ : YoungDiagram}
    {α τ : StandardYoungTableau μ} {x y : Fin μ.card} (hxy : x ≠ y)
    (hrow : rowIndex τ.toTableau x = rowIndex τ.toTableau y)
    (hcol : colIndex α.toTableau x = colIndex α.toTableau y) :
    fayersNumber μ α τ.transpose = 0 := by
  refine fayersNumber_eq_zero_of_rowMeetsColumnTwice ?_
  rw [← transposeEquiv_apply, Equiv.symm_apply_apply]
  exact (YoungTableau.rowMeetsColumnTwice_def _ _).mpr ⟨x, y, hxy, hrow, hcol⟩

private theorem rowSuperstandard_symm_eq {m n : ℕ}
    (k : Fin (YoungDiagram.rect m n).card) (a b : ℕ) (ha : a < m) (hb : b < n)
    (hk : YoungDiagram.readingIndex (YoungDiagram.rect m n) (a, b) = k.val) :
    ((rowSuperstandard (YoungDiagram.rect m n)).toTableau.symm k : ℕ × ℕ) = (a, b) := by
  have hc : (rowSuperstandard (YoungDiagram.rect m n)).toTableau
      ⟨(a, b), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rect.mpr ⟨ha, hb⟩)⟩ = k :=
    Fin.ext (by simpa [rowSuperstandard_apply_val] using hk)
  exact congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr hc.symm)

private theorem colSuperstandard_symm_eq {m n : ℕ}
    (k : Fin (YoungDiagram.rect m n).card) (a b : ℕ) (ha : a < m) (hb : b < n)
    (hk : YoungDiagram.readingIndex (YoungDiagram.rect m n).transpose (b, a) = k.val) :
    ((colSuperstandard (YoungDiagram.rect m n)).toTableau.symm k : ℕ × ℕ) = (a, b) := by
  have hc : (colSuperstandard (YoungDiagram.rect m n)).toTableau
      ⟨(a, b), (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rect.mpr ⟨ha, hb⟩)⟩ = k :=
    Fin.ext (by simpa [colSuperstandard_apply_val] using hk)
  exact congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr hc.symm)

private def fin22Equiv : Fin 4 ≃ Fin (YoungDiagram.rect 2 2).card :=
  finCongr (YoungDiagram.card_rect 2 2).symm

private def fin32Equiv : Fin 6 ≃ Fin (YoungDiagram.rect 3 2).card :=
  finCongr (YoungDiagram.card_rect 3 2).symm

private theorem fayersPhi_eq_of_equiv {μ : YoungDiagram} {n : ℕ}
    (e : Fin n ≃ StandardYoungTableau μ) (C₀ : Matrix (Fin n) (Fin n) ℤ)
    (hmul : ∀ a c : Fin n, ∑ b : Fin n,
      fayersSignedMatrix μ (e a) (e b).transpose * C₀ c b = if a = c then 1 else 0)
    (i j : Fin n) :
    fayersPhi μ (e i) (e j).transpose = C₀ i j := by
  let e' : Fin n ≃ StandardYoungTableau μ.transpose := e.trans (transposeEquiv _)
  let C : Matrix (StandardYoungTableau μ) (StandardYoungTableau μ.transpose) ℤ := C₀.reindex e e'
  have hC : fayersSignedMatrix μ * Cᵀ = 1 := by
    ext α γ
    obtain ⟨a, rfl⟩ := e.surjective α
    obtain ⟨c, rfl⟩ := e.surjective γ
    rw [Matrix.mul_apply, Fintype.sum_equiv e'.symm _ (fun b : Fin n ↦
      fayersSignedMatrix μ (e a) (e' b) * C (e c) (e' b))
      fun β ↦ by simp [Matrix.transpose_apply]]
    have heq : ∑ b : Fin n, fayersSignedMatrix μ (e a) (e' b) * C (e c) (e' b) =
        if a = c then 1 else 0 := by
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (hmul a c)
      dsimp only [C]
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Equiv.trans_apply, transposeEquiv_apply]
    rw [heq, Matrix.one_apply]
    simp only [e.injective.eq_iff]
  have heq := fayersPhi_unique_right (R := ℤ) C (by simpa using hC)
  have hentry := congrFun (congrFun heq (e i)) (e' j)
  dsimp only [C] at hentry
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.map_apply, eq_intCast, Int.cast_id, Equiv.trans_apply, transposeEquiv_apply] at hentry
  exact hentry.symm

private theorem standardCount_rectangle_of_hook {m n c H : ℕ} (hn : 0 < n)
    (hhook : ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n, (m - i + (n - j) - 1) = H)
    (hfact : H * c = (m * n).factorial) :
    Fintype.card (StandardYoungTableau (YoungDiagram.rect m n)) = c := by
  have hcol : (YoungDiagram.rect m n).colLen 0 = m := by
    rw [YoungDiagram.colLen_rect]
    simp only [hn, ↓reduceIte]
  have hprod : ∏ cell ∈ (YoungDiagram.rect m n).cells,
      (YoungDiagram.rect m n).hookLength cell = H := by
    rw [YoungDiagram.prod_cells_eq_prod_range (N := m) _ hcol.le, ← hhook]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < m := Finset.mem_range.mp hi
    rw [YoungDiagram.rowLen_rect]; simp only [hi', ↓reduceIte]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < n := Finset.mem_range.mp hj
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      YoungDiagram.rowLen_rect, YoungDiagram.colLen_rect]
    simp only [hi', hj', ↓reduceIte]; omega
  have h := standardCount_mul_prod_hookLength (YoungDiagram.rect m n)
  rw [hprod, YoungDiagram.card_rect, ← hfact, standardCount_def] at h
  have hHpos : 0 < H := Nat.pos_of_ne_zero fun h0 ↦ by
    simp only [h0, zero_mul] at hfact
    exact Nat.factorial_ne_zero _ hfact.symm
  exact Nat.eq_of_mul_eq_mul_right hHpos (by simpa [Nat.mul_comm] using h)

/-- Explicit standard Young tableaux of shape $(2, 2)$ ordered by decreasing row index:
$\alpha_0 = 1_{(2,2)}$ (columns $\{0, 1\}, \{2, 3\}$) and $\alpha_1$ (columns $\{0, 2\}, \{1, 3\}$).
-/
noncomputable def rectangleTwoTwoTableau (i : Fin 2) :
    StandardYoungTableau (YoungDiagram.rect 2 2) :=
  match i with
  | 0 => colSuperstandard (YoungDiagram.rect 2 2)
  | 1 => rowSuperstandard (YoungDiagram.rect 2 2)

/-- First standard Young tableau of shape `(2, 2)` is `colSuperstandard`. -/
theorem rectangleTwoTwoTableau_zero :
    rectangleTwoTwoTableau 0 = colSuperstandard (YoungDiagram.rect 2 2) := by rfl

/-- Second standard Young tableau of shape `(2, 2)` is `rowSuperstandard`. -/
theorem rectangleTwoTwoTableau_one :
    rectangleTwoTwoTableau 1 = rowSuperstandard (YoungDiagram.rect 2 2) := by rfl

private theorem swap22_spec : ∀ a b : Fin 2,
    ((Equiv.swap (1 : Fin 4) 2) ⟨a.val + 2 * b.val, by omega⟩ : ℕ) = 2 * a.val + b.val := by
  decide

private theorem fayersSign_two_two (i : Fin 2) :
    fayersSign (YoungDiagram.rect 2 2) (rectangleTwoTwoTableau i).toTableau =
      if i = 0 then 1 else -1 := by
  rcases i with ⟨i, hi⟩
  interval_cases i
  · simp [rectangleTwoTwoTableau_zero]
  · refine (fayersSign_relabel_eq (fin22Equiv.permCongr (Equiv.swap 1 2)) _ ?_).trans ?_
    · ext ⟨⟨a, b⟩, hab⟩
      obtain ⟨ha, hb⟩ := YoungDiagram.mem_rect.mp ((YoungDiagram.mem_cells _).mp hab)
      have hcs : ((colSuperstandard (YoungDiagram.rect 2 2)).toTableau ⟨(a, b), hab⟩).val =
          a + 2 * b := by
        simp only [toTableau_apply, colSuperstandard_apply_val, Prod.swap_prod_mk,
          YoungDiagram.readingIndex_def, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_rect]
        interval_cases a <;> interval_cases b <;> decide
      have hrs : ((rowSuperstandard (YoungDiagram.rect 2 2)).toTableau ⟨(a, b), hab⟩).val =
          2 * a + b := by
        simp only [toTableau_apply, rowSuperstandard_apply_val, YoungDiagram.readingIndex_def,
          YoungDiagram.rowLen_rect]
        interval_cases a <;> interval_cases b <;> decide
      have hfin : (fin22Equiv.symm
          ((colSuperstandard (YoungDiagram.rect 2 2)).toTableau ⟨(a, b), hab⟩)) =
          ⟨a + 2 * b, by omega⟩ := Fin.ext (by simpa [fin22Equiv] using hcs)
      rw [relabel_apply, Equiv.permCongr_apply, fin22Equiv, finCongr_apply, Fin.val_cast]
      change ((Equiv.swap (1 : Fin 4) 2) (fin22Equiv.symm _)).val = _
      rw [hfin, swap22_spec ⟨a, ha⟩ ⟨b, hb⟩]
      exact hrs.symm
    · simp

/-- Explicit enumeration of all standard Young tableaux of shape $(2, 2)$. -/
noncomputable def rectangleTwoTwoTableauEquiv :
    Fin 2 ≃ StandardYoungTableau (YoungDiagram.rect 2 2) := by
  have hinj : Function.Injective rectangleTwoTwoTableau := fun i j hij ↦ by
    have hne := rowSuperstandard_ne_colSuperstandard (μ := YoungDiagram.rect 2 2)
      (by rw [YoungDiagram.rowLen_rect]; decide)
      (by rw [YoungDiagram.colLen_rect]; decide)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne.symm
    · exact absurd hij hne
    · rfl
  have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.rect 2 2)) = 2 :=
    standardCount_rectangle_of_hook (c := 2) (H := 12) (by decide) (by decide) (by decide)
  exact Equiv.ofBijective rectangleTwoTwoTableau
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)

@[simp]
theorem rectangleTwoTwoTableauEquiv_apply (i : Fin 2) :
    rectangleTwoTwoTableauEquiv i = rectangleTwoTwoTableau i := by
  rw [rectangleTwoTwoTableauEquiv, Equiv.coe_ofBijective]

/-- Entries of the sign-twisted Fayers matrix for shape $(2, 2)$: $\mathrm{diag}(1, -1)$. -/
theorem fayersSignedMatrix_two_two (i j : Fin 2) :
    fayersSignedMatrix (YoungDiagram.rect 2 2)
        (rectangleTwoTwoTableau i) (rectangleTwoTwoTableau j).transpose =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
  have h01 : fayersNumber (YoungDiagram.rect 2 2)
      (rectangleTwoTwoTableau 0) (rectangleTwoTwoTableau 1).transpose = 0 := by
    refine fayersNumber_eq_zero_of_labels (x := fin22Equiv 0) (y := fin22Equiv 1)
      (by simp) ?_ ?_
    · simp only [rowIndex_def, rectangleTwoTwoTableau_one]
      rw [rowSuperstandard_symm_eq (fin22Equiv 0) 0 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def]),
        rowSuperstandard_symm_eq (fin22Equiv 1) 0 1 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def])]
    · simp only [colIndex_def, rectangleTwoTwoTableau_zero]
      rw [colSuperstandard_symm_eq (fin22Equiv 0) 0 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def]),
        colSuperstandard_symm_eq (fin22Equiv 1) 1 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def])]
  have h10 : fayersNumber (YoungDiagram.rect 2 2)
      (rectangleTwoTwoTableau 1) (rectangleTwoTwoTableau 0).transpose = 0 := by
    refine fayersNumber_eq_zero_of_labels (x := fin22Equiv 0) (y := fin22Equiv 2)
      (by simp) ?_ ?_
    · simp only [rowIndex_def, rectangleTwoTwoTableau_zero]
      rw [colSuperstandard_symm_eq (fin22Equiv 0) 0 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def]),
        colSuperstandard_symm_eq (fin22Equiv 2) 0 1 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def])]
    · simp only [colIndex_def, rectangleTwoTwoTableau_one]
      rw [rowSuperstandard_symm_eq (fin22Equiv 0) 0 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def]),
        rowSuperstandard_symm_eq (fin22Equiv 2) 1 0 (by decide) (by decide)
          (by simp [fin22Equiv, YoungDiagram.readingIndex_def, YoungDiagram.rowLen_rect])]
  fin_cases i <;> fin_cases j
  · simp [fayersSign_two_two 0]
  · simp [h01]
  · simp [h10]
  · simp [fayersSign_two_two 1]

/-- Explicit values of $\Phi_{(2, 2)} = \mathrm{diag}(1, -1)$. -/
theorem fayersPhi_two_two (i j : Fin 2) :
    fayersPhi (YoungDiagram.rect 2 2)
        (rectangleTwoTwoTableau i) (rectangleTwoTwoTableau j).transpose =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
  let C₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun a b ↦ if a = b then (if a = 0 then 1 else -1) else 0
  have h := fayersPhi_eq_of_equiv rectangleTwoTwoTableauEquiv C₀ (fun a c ↦ by
    fin_cases a <;> fin_cases c <;>
      simp only [Fin.sum_univ_two, rectangleTwoTwoTableauEquiv_apply,
        fayersSignedMatrix_two_two, C₀, Matrix.of_apply] <;>
      decide) i j
  simpa [C₀, rectangleTwoTwoTableauEquiv_apply] using h

/-- Entry at row `i` and column `j` of the `k`-th standard Young tableau of shape `(2, 2, 2)`. -/
def rectangleThreeTwoEntry (k : Fin 5) (i : Fin 3) (j : Fin 2) : Fin (3 * 2) :=
  match k, i, j with
  | 0, 0, 0 => 0 | 0, 1, 0 => 1 | 0, 2, 0 => 2 | 0, 0, 1 => 3 | 0, 1, 1 => 4 | 0, 2, 1 => 5
  | 1, 0, 0 => 0 | 1, 1, 0 => 1 | 1, 2, 0 => 3 | 1, 0, 1 => 2 | 1, 1, 1 => 4 | 1, 2, 1 => 5
  | 2, 0, 0 => 0 | 2, 1, 0 => 1 | 2, 2, 0 => 4 | 2, 0, 1 => 2 | 2, 1, 1 => 3 | 2, 2, 1 => 5
  | 3, 0, 0 => 0 | 3, 1, 0 => 2 | 3, 2, 0 => 3 | 3, 0, 1 => 1 | 3, 1, 1 => 4 | 3, 2, 1 => 5
  | 4, 0, 0 => 0 | 4, 1, 0 => 2 | 4, 2, 0 => 4 | 4, 0, 1 => 1 | 4, 1, 1 => 3 | 4, 2, 1 => 5

/-- Definitional unfolding of `YoungDiagram.rectangleThreeTwoEntry`. -/
theorem rectangleThreeTwoEntry_def (k : Fin 5) (i : Fin 3) (j : Fin 2) :
    rectangleThreeTwoEntry k i j = match k, i, j with
      | 0, 0, 0 => 0 | 0, 1, 0 => 1 | 0, 2, 0 => 2 | 0, 0, 1 => 3 | 0, 1, 1 => 4 | 0, 2, 1 => 5
      | 1, 0, 0 => 0 | 1, 1, 0 => 1 | 1, 2, 0 => 3 | 1, 0, 1 => 2 | 1, 1, 1 => 4 | 1, 2, 1 => 5
      | 2, 0, 0 => 0 | 2, 1, 0 => 1 | 2, 2, 0 => 4 | 2, 0, 1 => 2 | 2, 1, 1 => 3 | 2, 2, 1 => 5
      | 3, 0, 0 => 0 | 3, 1, 0 => 2 | 3, 2, 0 => 3 | 3, 0, 1 => 1 | 3, 1, 1 => 4 | 3, 2, 1 => 5
      | 4, 0, 0 => 0 | 4, 1, 0 => 2 | 4, 2, 0 => 4 | 4, 0, 1 => 1 | 4, 1, 1 => 3 | 4, 2, 1 => 5 :=
  by rfl

private abbrev fun32 := rectangleThreeTwoEntry

private theorem fun32_inj (k : Fin 5) :
    Function.Injective fun p : Fin 3 × Fin 2 ↦ fun32 k p.1 p.2 := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  fin_cases k <;> fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp_all [fun32, rectangleThreeTwoEntry]

private theorem fun32_row (k : Fin 5) (i : Fin 3) (j₁ j₂ : Fin 2) (h : j₁ < j₂) :
    fun32 k i j₁ < fun32 k i j₂ := by
  fin_cases k <;> fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [fun32, rectangleThreeTwoEntry]

private theorem fun32_col (k : Fin 5) (i₁ i₂ : Fin 3) (j : Fin 2) (h : i₁ < i₂) :
    fun32 k i₁ j < fun32 k i₂ j := by
  fin_cases k <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;>
    simp_all [fun32, rectangleThreeTwoEntry]

/-- The five standard Young tableaux of shape $(2, 2, 2)$ in decreasing row-index order
$\alpha_1, \dots, \alpha_5$. -/
noncomputable def rectangleThreeTwoTableau (k : Fin 5) :
    StandardYoungTableau (YoungDiagram.rect 3 2) :=
  rectTableau (fun32 k) (fun32_inj k) (fun32_row k) (fun32_col k)

/-- Cellwise evaluation of `rectangleThreeTwoTableau k`. -/
@[simp]
theorem rectangleThreeTwoTableau_apply_val (k : Fin 5) (i : Fin 3) (j : Fin 2)
    (hmem : (i.val, j.val) ∈ (YoungDiagram.rect 3 2).cells) :
    (rectangleThreeTwoTableau k ⟨(i.val, j.val), hmem⟩).val =
      (rectangleThreeTwoEntry k i j).val := by
  rw [← toTableau_apply]
  exact rectTableau_toTableau_apply (fun32 k) (fun32_inj k) (fun32_row k) (fun32_col k) i j hmem

private theorem rectangleThreeTwoTableau_zero_eq :
    rectangleThreeTwoTableau 0 = colSuperstandard (YoungDiagram.rect 3 2) := by
  ext ⟨⟨i, j⟩, hij⟩
  obtain ⟨hi, hj⟩ := YoungDiagram.mem_rect.mp ((YoungDiagram.mem_cells _).mp hij)
  have hlhs : ((rectangleThreeTwoTableau 0).toTableau ⟨(i, j), hij⟩).val =
      (fun32 0 ⟨i, hi⟩ ⟨j, hj⟩).val :=
    rectTableau_toTableau_apply (fun32 0) (fun32_inj 0) (fun32_row 0) (fun32_col 0)
      ⟨i, hi⟩ ⟨j, hj⟩ hij
  rw [← toTableau_apply, hlhs]
  simp only [colSuperstandard_apply_val, Prod.swap_prod_mk, YoungDiagram.readingIndex_def,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_rect]
  have hcheck : ∀ (a : Fin 3) (b : Fin 2), (fun32 0 a b).val =
      (∑ x ∈ Finset.range b.val, if x < 2 then 3 else 0) + a.val := by decide
  exact hcheck ⟨i, hi⟩ ⟨j, hj⟩

private theorem fun32_rel_1 : ∀ (i : Fin 3) (j : Fin 2),
    Equiv.swap (2 : Fin 6) 3 (fun32 0 i j) = fun32 1 i j := by decide

private theorem fun32_rel_2 : ∀ (i : Fin 3) (j : Fin 2),
    (Equiv.swap (2 : Fin 6) 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 6)) (fun32 0 i j) =
      fun32 2 i j := by decide

private theorem fun32_rel_3 : ∀ (i : Fin 3) (j : Fin 2),
    (Equiv.swap (1 : Fin 6) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 6)) (fun32 0 i j) =
      fun32 3 i j := by decide

private theorem fun32_rel_4 : ∀ (i : Fin 3) (j : Fin 2),
    (Equiv.swap (1 : Fin 6) 2 * Equiv.swap 2 4 * Equiv.swap 4 3 : Equiv.Perm (Fin 6))
      (fun32 0 i j) = fun32 4 i j := by
  decide

private theorem fayersSign_three_two (k : Fin 5) :
    fayersSign (YoungDiagram.rect 3 2) (rectangleThreeTwoTableau k).toTableau =
      match k with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1 := by
  have hrel (k₀ : Fin 5) (τ : Equiv.Perm (Fin 6))
      (h : ∀ (i : Fin 3) (j : Fin 2), τ (fun32 0 i j) = fun32 k₀ i j) :
      relabel (fin32Equiv.permCongr τ) (colSuperstandard (YoungDiagram.rect 3 2)).toTableau =
        (rectangleThreeTwoTableau k₀).toTableau := by
    rw [← congrArg StandardYoungTableau.toTableau rectangleThreeTwoTableau_zero_eq]
    ext ⟨⟨a, b⟩, hab⟩
    obtain ⟨ha, hb⟩ := YoungDiagram.mem_rect.mp ((YoungDiagram.mem_cells _).mp hab)
    simp only [relabel_apply, Equiv.permCongr_apply, fin32Equiv, finCongr_symm, finCongr_apply,
      Fin.val_cast]
    have h0_val : ((rectangleThreeTwoTableau 0).toTableau ⟨(a, b), hab⟩).val =
        (fun32 0 ⟨a, ha⟩ ⟨b, hb⟩).val :=
      rectTableau_toTableau_apply (fun32 0) (fun32_inj 0) (fun32_row 0) (fun32_col 0)
        ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h0 : Fin.cast (YoungDiagram.card_rect 3 2)
        ((rectangleThreeTwoTableau 0).toTableau ⟨(a, b), hab⟩) = fun32 0 ⟨a, ha⟩ ⟨b, hb⟩ :=
      Fin.ext h0_val
    have hk : ((rectangleThreeTwoTableau k₀).toTableau ⟨(a, b), hab⟩).val =
        (fun32 k₀ ⟨a, ha⟩ ⟨b, hb⟩).val :=
      rectTableau_toTableau_apply (fun32 k₀) (fun32_inj k₀) (fun32_row k₀) (fun32_col k₀)
        ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hτ := congrArg Fin.val (h ⟨a, ha⟩ ⟨b, hb⟩)
    rw [h0, hτ]
    exact hk.symm
  fin_cases k
  · change fayersSign _ (rectangleThreeTwoTableau 0).toTableau = 1
    simp [rectangleThreeTwoTableau_zero_eq]
  · change fayersSign _ (rectangleThreeTwoTableau 1).toTableau = -1
    exact (fayersSign_relabel_eq (fin32Equiv.permCongr (Equiv.swap 2 3)) _
      (hrel 1 _ fun32_rel_1)).trans (by simp)
  · change fayersSign _ (rectangleThreeTwoTableau 2).toTableau = 1
    exact (fayersSign_relabel_eq (fin32Equiv.permCongr (Equiv.swap 2 3 * Equiv.swap 2 4)) _
      (hrel 2 _ fun32_rel_2)).trans (by simp)
  · change fayersSign _ (rectangleThreeTwoTableau 3).toTableau = 1
    exact (fayersSign_relabel_eq (fin32Equiv.permCongr (Equiv.swap 1 2 * Equiv.swap 2 3)) _
      (hrel 3 _ fun32_rel_3)).trans (by simp)
  · change fayersSign _ (rectangleThreeTwoTableau 4).toTableau = -1
    exact (fayersSign_relabel_eq
      (fin32Equiv.permCongr (Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3)) _
      (hrel 4 _ fun32_rel_4)).trans (by simp)

private theorem fun32_key_inj : ∀ a b : Fin 5,
    (fun32 a 0 1).val = (fun32 b 0 1).val →
    (fun32 a 1 0).val = (fun32 b 1 0).val →
    (fun32 a 2 0).val = (fun32 b 2 0).val → a = b := by
  decide

/-- Explicit enumeration of all five standard Young tableaux of shape $(2, 2, 2)$. -/
noncomputable def rectangleThreeTwoTableauEquiv :
    Fin 5 ≃ StandardYoungTableau (YoungDiagram.rect 3 2) := by
  have hinj : Function.Injective rectangleThreeTwoTableau := fun a b hab ↦ by
    have hcell (i : Fin 3) (j : Fin 2) : (fun32 a i j).val = (fun32 b i j).val := by
      have hm : (i.val, j.val) ∈ (YoungDiagram.rect 3 2).cells :=
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_rect.mpr ⟨i.isLt, j.isLt⟩)
      have ha := rectTableau_toTableau_apply (fun32 a) (fun32_inj a) (fun32_row a) (fun32_col a)
        i j hm
      have hb := rectTableau_toTableau_apply (fun32 b) (fun32_inj b) (fun32_row b) (fun32_col b)
        i j hm
      exact ha.symm.trans ((congrArg (fun t ↦ (t ⟨(i.val, j.val), hm⟩).val) hab).trans hb)
    exact fun32_key_inj a b (hcell 0 1) (hcell 1 0) (hcell 2 0)
  have hcard : Fintype.card (StandardYoungTableau (YoungDiagram.rect 3 2)) = 5 :=
    standardCount_rectangle_of_hook (c := 5) (H := 144) (by decide) (by decide) (by decide)
  exact Equiv.ofBijective rectangleThreeTwoTableau
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)

@[simp]
theorem rectangleThreeTwoTableauEquiv_apply (k : Fin 5) :
    rectangleThreeTwoTableauEquiv k = rectangleThreeTwoTableau k := by
  rw [rectangleThreeTwoTableauEquiv, Equiv.coe_ofBijective]

private theorem fayersNumber_three_two_eq_zero_of {i j : Fin 5}
    (r : Fin 3) (cx cy : Fin 2) (c : Fin 2) (rx ry : Fin 3)
    (hxy : fun32 j r cx ≠ fun32 j r cy)
    (hx : fun32 j r cx = fun32 i rx c) (hy : fun32 j r cy = fun32 i ry c) :
    fayersNumber (YoungDiagram.rect 3 2)
      (rectangleThreeTwoTableau i) (rectangleThreeTwoTableau j).transpose = 0 := by
  refine fayersNumber_eq_zero_of_labels (x := fin32Equiv (fun32 j r cx))
    (y := fin32Equiv (fun32 j r cy)) (fin32Equiv.injective.ne hxy) ?_ ?_
  · rw [rectangleThreeTwoTableau,
      rowIndex_rectTableau (f := fun32 j) r cx (by simp [fin32Equiv]),
      rowIndex_rectTableau (f := fun32 j) r cy (by simp [fin32Equiv])]
  · rw [rectangleThreeTwoTableau,
      colIndex_rectTableau (f := fun32 i) rx c (by simp [fin32Equiv, hx]),
      colIndex_rectTableau (f := fun32 i) ry c (by simp [fin32Equiv, hy])]

private def wit32 (i j : Fin 5) : Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 3 × Fin 3 :=
  match i, j with
  | 0, 1 | 0, 2 | 1, 0 | 3, 0 => (0, 0, 1, 0, 0, 2)
  | 0, 3 | 0, 4 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 1 | 3, 2 | 4, 1 | 4, 2 => (0, 0, 1, 0, 0, 1)
  | 1, 2 | 2, 0 | 2, 1 | 3, 4 | 4, 3 => (1, 0, 1, 0, 1, 2)
  | _, _ => (0, 0, 0, 0, 0, 0)

private theorem wit32_spec (i j : Fin 5) (hne : i ≠ j) (h40 : ¬ (i = 4 ∧ j = 0)) :
    let w := wit32 i j
    fun32 j w.1 w.2.1 ≠ fun32 j w.1 w.2.2.1 ∧
      fun32 j w.1 w.2.1 = fun32 i w.2.2.2.2.1 w.2.2.2.1 ∧
      fun32 j w.1 w.2.2.1 = fun32 i w.2.2.2.2.2 w.2.2.2.1 := by
  revert i j hne h40
  decide

/-- Off-diagonal nonvanishing Fayers number $[\alpha_5, \alpha_1^t] = -1$ for shape $(2, 2, 2)$. -/
theorem fayersNumber_three_two_last_first :
    fayersNumber (YoungDiagram.rect 3 2)
      (rectangleThreeTwoTableau 4) (rectangleThreeTwoTableau 0).transpose = -1 := by
  let σ : Equiv.Perm (Fin (YoungDiagram.rect 3 2).card) :=
    fin32Equiv.permCongr (Equiv.swap 1 4)
  let γ : YoungTableau (YoungDiagram.rect 3 2) :=
    relabel σ (colSuperstandard (YoungDiagram.rect 3 2)).toTableau
  have hγ₀ : relabel σ (rectangleThreeTwoTableau 0).toTableau = γ := by
    rw [congrArg StandardYoungTableau.toTableau rectangleThreeTwoTableau_zero_eq]
  have hrow_k : ∀ k : Fin 6, rowIndex γ (fin32Equiv k) =
      rowIndex (rectangleThreeTwoTableau 0).toTableau (fin32Equiv k) := fun k ↦ by
    rw [← hγ₀, rowIndex_relabel, rectangleThreeTwoTableau]
    rcases k with ⟨k, hk⟩
    interval_cases k <;>
      first
      | (rw [rowIndex_rectTableau 0 0 rfl, rowIndex_rectTableau 0 0 rfl])
      | (rw [rowIndex_rectTableau 1 1 rfl, rowIndex_rectTableau 1 0 rfl])
      | (rw [rowIndex_rectTableau 2 0 rfl, rowIndex_rectTableau 2 0 rfl])
      | (rw [rowIndex_rectTableau 0 1 rfl, rowIndex_rectTableau 0 1 rfl])
      | (rw [rowIndex_rectTableau 1 0 rfl, rowIndex_rectTableau 1 1 rfl])
      | (rw [rowIndex_rectTableau 2 1 rfl, rowIndex_rectTableau 2 1 rfl])
  have hcol_k : ∀ k : Fin 6, colIndex γ (fin32Equiv k) =
      colIndex (rectangleThreeTwoTableau 4).toTableau (fin32Equiv k) := fun k ↦ by
    rw [← hγ₀, colIndex_relabel, rectangleThreeTwoTableau, rectangleThreeTwoTableau]
    rcases k with ⟨k, hk⟩
    interval_cases k <;>
      first
      | (rw [colIndex_rectTableau 0 0 rfl, colIndex_rectTableau 0 0 rfl])
      | (rw [colIndex_rectTableau 1 1 rfl, colIndex_rectTableau 0 1 rfl])
      | (rw [colIndex_rectTableau 2 0 rfl, colIndex_rectTableau 1 0 rfl])
      | (rw [colIndex_rectTableau 0 1 rfl, colIndex_rectTableau 1 1 rfl])
      | (rw [colIndex_rectTableau 1 0 rfl, colIndex_rectTableau 2 0 rfl])
      | (rw [colIndex_rectTableau 2 1 rfl, colIndex_rectTableau 2 1 rfl])
  have hγrow : ∀ x, rowIndex γ x = rowIndex ((transposeEquiv (YoungDiagram.rect 3 2)).symm
      (rectangleThreeTwoTableau 0).transpose).toTableau x := fun x ↦ by
    obtain ⟨k, rfl⟩ := fin32Equiv.surjective x
    rw [← transposeEquiv_apply, Equiv.symm_apply_apply]
    exact hrow_k k
  have hγcol : ∀ x, colIndex γ x = colIndex (rectangleThreeTwoTableau 4).toTableau x := fun x ↦ by
    obtain ⟨k, rfl⟩ := fin32Equiv.surjective x
    exact hcol_k k
  have hnot : ¬ RowMeetsColumnTwice
      ((transposeEquiv (YoungDiagram.rect 3 2)).symm
        (rectangleThreeTwoTableau 0).transpose).toTableau
      (rectangleThreeTwoTableau 4).toTableau := by
    rw [YoungTableau.rowMeetsColumnTwice_def]
    rintro ⟨x, y, hxy, hrow, hcol⟩
    exact hxy (rowIndex_colIndex_injective γ
      (Prod.ext ((hγrow x).trans (hrow.trans (hγrow y).symm))
        ((hγcol x).trans (hcol.trans (hγcol y).symm))))
  have heq : γ = fayersTableau (rectangleThreeTwoTableau 4)
      (rectangleThreeTwoTableau 0).transpose hnot :=
    eq_fayersTableau_of_rowIndex_eq_of_colIndex_eq _ _ hnot hγrow hγcol
  rw [fayersNumber_eq_fayersSign hnot, ← heq, fayersSign_relabel_eq σ γ rfl]
  simp [σ, Equiv.Perm.sign_permCongr]

/-- Opposite corner Fayers number $[\alpha_1, \alpha_5^t] = 0$ for shape $(2, 2, 2)$. -/
theorem fayersNumber_three_two_first_last :
    fayersNumber (YoungDiagram.rect 3 2)
      (rectangleThreeTwoTableau 0) (rectangleThreeTwoTableau 4).transpose = 0 :=
  have hw := wit32_spec 0 4 (by decide) (by decide)
  fayersNumber_three_two_eq_zero_of _ _ _ _ _ _ hw.1 hw.2.1 hw.2.2

/-- Explicit entries of $(\mathcal{E} F \mathcal{E})_{(2,2,2)}$ in decreasing row-index order. -/
theorem fayersSignedMatrix_three_two (i j : Fin 5) :
    fayersSignedMatrix (YoungDiagram.rect 3 2)
        (rectangleThreeTwoTableau i) (rectangleThreeTwoTableau j).transpose =
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 0 => 1
      | 4, 4 => -1
      | _, _ => 0 := by
  by_cases hij : i = j
  · subst hij
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [fayersSign_three_two]
  · by_cases h40 : i = 4 ∧ j = 0
    · rcases h40 with ⟨rfl, rfl⟩
      simp [fayersSignedMatrix_apply, fayersSign_three_two 4, fayersSign_three_two 0,
        fayersNumber_three_two_last_first]
    · have hw := wit32_spec i j hij h40
      have hzero := fayersNumber_three_two_eq_zero_of _ _ _ _ _ _ hw.1 hw.2.1 hw.2.2
      simp only [fayersSignedMatrix_apply, hzero, mul_zero, zero_mul]
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      interval_cases i <;> interval_cases j <;> simp_all

/-- Explicit values of $\Phi_{(2, 2, 2)}$ in decreasing row-index order:
$\mathrm{diag}(1, -1, 1, 1, -1)$ plus $(\Phi_{(2,2,2)})_{\alpha_1, \alpha_5^t} = 1$. -/
theorem fayersPhi_three_two (i j : Fin 5) :
    fayersPhi (YoungDiagram.rect 3 2)
        (rectangleThreeTwoTableau i) (rectangleThreeTwoTableau j).transpose =
      match i, j with
      | 0, 0 => 1
      | 0, 4 => 1
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 4 => -1
      | _, _ => 0 := by
  let C₀ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => 1 | 0, 4 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => -1 | _, _ => 0
  have h := fayersPhi_eq_of_equiv rectangleThreeTwoTableauEquiv C₀ (fun a c ↦ by
    fin_cases a <;> fin_cases c <;>
      simp only [Fin.sum_univ_five, rectangleThreeTwoTableauEquiv_apply,
        fayersSignedMatrix_three_two, C₀, Matrix.of_apply] <;>
      decide) i j
  simpa [C₀, rectangleThreeTwoTableauEquiv_apply] using h

end Witnesses

end YoungDiagram

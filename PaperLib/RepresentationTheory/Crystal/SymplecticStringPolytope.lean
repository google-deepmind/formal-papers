module

public import PaperLib.Combinatorics.LatticePolytope.SymplecticDyckPath
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import PaperLib.RepresentationTheory.Crystal.StringConeSimilarity

import PaperLib.RepresentationTheory.Crystal.SymplecticWordInversions

/-!
# Symplectic FFLV-to-Demazure-String Affine Maps and Weight Lifts

Unimodular affine maps, additive translation vectors, and odd-indexed weight lifts associated with
the Cleusters--Fourier--Lerner correspondence between symplectic FFLV coordinates and Demazure
string coordinates:

1. **Unimodular linear matrix (`PaperLib.DemazureString.cflLinearMatrix`,
   `PaperLib.DemazureString.cflLinearGL`)**: explicit upper-triangular integer matrix
   `X_n ∈ GL(FFLVIdx n, ℤ)` with entries in `{0, -1, -2}`, diagonal `-1`, and determinant
   `(-1) ^ (n ^ 2)`.
2. **Additive translation vectors (`PaperLib.DemazureString.cflFundamentalTranslation`,
   `PaperLib.DemazureString.cflTranslation`)**: fundamental translation vectors `t_{n,ω_i}` and
   their additive extension `t_{n,μ}` to weight lattices.
3. **Odd-indexed weight lift (`PaperLib.DemazureString.cflLiftWeight`)**:
   dominant-chamber-preserving weight lift `ω_i ↦ ω_{2i}` into simply connected types `B_{2n-1}`
   and `C_{2n-1}`, compatible with the type `B/C` similarity scaling `bcSimilarityWeight`.
4. **Unimodular affine equivalence (`PaperLib.DemazureString.cflAffineEquiv`)**: explicit
   unimodular affine equivalence `T_{n,μ}(x) = X_n x + t_{n,μ}` on `FFLVIdx n → ℝ`, together with
   an internal rank-two witness verification of the reduced Demazure word, determinant, weight
   lift, similarity scaling, and affine evaluation.

All results in this module are proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.DemazureString.cflLinearMatrix`, `PaperLib.DemazureString.cflLinearGL`: the
  unimodular upper-triangular integer matrix `X_n` and its element in `GL(FFLVIdx n, ℤ)`.
* `PaperLib.DemazureString.cflFundamentalTranslation`, `PaperLib.DemazureString.cflTranslation`:
  fundamental translation vectors `t_{n, ω_i}` and their additive extension `t_{n, μ}`.
* `PaperLib.DemazureString.cflLiftWeight`: odd-indexed dominant weight lift `ω_i ↦ ω_{2i}` from
  `Fin n → ℤ` to `Fin (2 * n - 1) → ℤ`.
* `PaperLib.DemazureString.cflAffineEquiv`: unimodular affine equivalence
  `T_{n, μ}(x) = X_n x + t_{n, μ}`.

## Main results

* `PaperLib.DemazureString.cflLinearMatrix_apply`,
  `PaperLib.DemazureString.cflLinearMatrix_entry_range`,
  `PaperLib.DemazureString.cflLinearMatrix_shortDiag_col`,
  `PaperLib.DemazureString.cflLinearMatrix_not_isShortDiag_col`,
  `PaperLib.DemazureString.cflLinearMatrix_diag`,
  `PaperLib.DemazureString.isUpperTriangular_cflLinearMatrix`,
  `PaperLib.DemazureString.det_cflLinearMatrix`,
  `PaperLib.DemazureString.det_cflLinearMatrix_abs_one`,
  `PaperLib.DemazureString.coe_cflLinearGL`: complete entry evaluation, entry bounds, short-diagonal
  and off-short-diagonal columns, upper triangularity, and determinant `(-1) ^ (n ^ 2)` of `X_n`.
* `PaperLib.DemazureString.cflFundamentalTranslation_def`,
  `PaperLib.DemazureString.cflFundamentalTranslation_last`,
  `PaperLib.DemazureString.cflTranslation_apply`,
  `PaperLib.DemazureString.cflTranslation_single`: characterization and last-fundamental-weight
  values of `t_{n, μ}`.
* `PaperLib.DemazureString.cflLiftWeight_even`, `PaperLib.DemazureString.cflLiftWeight_odd`,
  `PaperLib.DemazureString.cflLiftWeight_mem_typeBDominantChamber`,
  `PaperLib.DemazureString.cflLiftWeight_mem_typeCDominantChamber`,
  `PaperLib.DemazureString.bcSimilarityWeight_cflLiftWeight`: coordinate evaluation,
  dominant-chamber membership in types `B_{2n-1}` and `C_{2n-1}`, and type `B/C` similarity
  compatibility of `cflLiftWeight`.
* `PaperLib.DemazureString.cflAffineEquiv_def`, `PaperLib.DemazureString.cflAffineEquiv_apply`,
  `PaperLib.DemazureString.cflAffineEquiv_symm_apply`,
  `PaperLib.DemazureString.cflAffineEquiv_intCast`,
  `PaperLib.DemazureString.isUnimodularAffineEquiv_cflAffineEquiv`,
  `PaperLib.DemazureString.cflAffineEquiv_add_apply`: evaluation, inverse, integer-point action,
  unimodularity, and additivity of `T_{n, μ}`.

## References

* E. Cleusters, G. Fourier, and F. Lerner, *FFLV polytopes are string polytopes*, 2024,
  `arXiv:2402.01492`.
* Y. Cho, N. Fujita, and E. Lee, *On combinatorics of string polytopes in types B and C*,
  *European J. Combin.* 126 (2025), 104126, `doi:10.1016/j.ejc.2025.104126`.
* N. Fujita, *Newton--Okounkov bodies for Bott--Samelson varieties and string polytopes for
  generalized Demazure modules*, *J. Algebra* 515 (2018), 408--447,
  `doi:10.1016/j.jalgebra.2018.08.019`.
* D. Bump and A. Schilling, *Crystal Bases: Representations and Combinatorics*, World Scientific,
  2017, `doi:10.1142/9876`.
* J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, Grad. Stud. Math. 42,
  Amer. Math. Soc., 2002, `doi:10.1090/gsm/042`.
* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open TauCeti TauCeti.DynkinType TauCeti.LSPath PaperLib.LSPath LatticePolytope DemazureString

namespace PaperLib.DemazureString

section AffineMap

/-- Cleusters--Fourier--Lerner unimodular integer matrix `X_n : Matrix (FFLVIdx n) (FFLVIdx n) ℤ`.
Columns are indexed by `c₂ : FFLVIdx n` and rows by `c₁ : FFLVIdx n`. -/
def cflLinearMatrix (n : ℕ) : Matrix (FFLVIdx n) (FFLVIdx n) ℤ :=
  Matrix.of fun c₁ c₂ ↦
    if c₂.isShortDiag then
      if c₁.col = c₂.col then
        if c₁.row.val = c₂.row.val then -1
        else if c₁.row.val < c₂.row.val then -2 else 0
      else 0
    else
      if c₁.col = c₂.col ∧ c₁.row.val ≤ c₂.row.val then -1
      else if c₁.row = c₂.row ∧ c₂.col.val < c₁.col.val ∧
          c₁.col.val < 2 * n - 2 - c₂.row.val then -1
      else if c₁.col.val = 2 * n - 2 - c₂.row.val ∧ c₁.row.val ≤ c₂.row.val then -1
      else 0

/-- Entrywise evaluation formula for `PaperLib.DemazureString.cflLinearMatrix n`. -/
theorem cflLinearMatrix_apply (n : ℕ) (c₁ c₂ : FFLVIdx n) :
    cflLinearMatrix n c₁ c₂ =
      if c₂.isShortDiag then
        if c₁.col = c₂.col then
          if c₁.row.val = c₂.row.val then -1
          else if c₁.row.val < c₂.row.val then -2 else 0
        else 0
      else
        if c₁.col = c₂.col ∧ c₁.row.val ≤ c₂.row.val then -1
        else if c₁.row = c₂.row ∧ c₂.col.val < c₁.col.val ∧
            c₁.col.val < 2 * n - 2 - c₂.row.val then -1
        else if c₁.col.val = 2 * n - 2 - c₂.row.val ∧ c₁.row.val ≤ c₂.row.val then -1
        else 0 := (rfl)

/-- Every entry of `PaperLib.DemazureString.cflLinearMatrix n` lies in `{0, -1, -2}`. -/
theorem cflLinearMatrix_entry_range (n : ℕ) (c₁ c₂ : FFLVIdx n) :
    cflLinearMatrix n c₁ c₂ ∈ ({0, -1, -2} : Set ℤ) := by
  dsimp only [cflLinearMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- Explicit column formula on short-diagonal basis vectors `c₂.isShortDiag`:
`X_n(e_{a,\bar a}) = -(e_{a,\bar a} + 2 ∑_{c < a} e_{c,\bar a})`. -/
theorem cflLinearMatrix_shortDiag_col (n : ℕ) (c₁ : FFLVIdx n) {c₂ : FFLVIdx n}
    (hc₂ : c₂.isShortDiag) :
    cflLinearMatrix n c₁ c₂ =
      if c₁ = c₂ then -1
      else if c₁.col = c₂.col ∧ c₁.row.val < c₂.row.val then -2
      else 0 := by
  dsimp only [cflLinearMatrix, Matrix.of_apply]
  rw [ite_eq_left hc₂]
  by_cases heq : c₁ = c₂
  · subst heq
    simp
  · rw [ite_eq_right heq]
    by_cases hcol : c₁.col = c₂.col
    · rw [ite_eq_left hcol]
      have hrow_ne : c₁.row.val ≠ c₂.row.val := fun h ↦ heq (FFLVIdx.ext (Fin.ext h) hcol)
      rw [ite_eq_right hrow_ne]
      by_cases hlt : c₁.row.val < c₂.row.val
      · rw [ite_eq_left hlt, ite_eq_left ⟨hcol, hlt⟩]
      · rw [ite_eq_right hlt, ite_eq_right (by rintro ⟨_, hlt'⟩; exact hlt hlt')]
    · rw [ite_eq_right hcol, ite_eq_right (by rintro ⟨hcol', _⟩; exact hcol hcol')]

/-- Explicit column formula on off-short-diagonal basis vectors `¬ c₂.isShortDiag`. -/
theorem cflLinearMatrix_not_isShortDiag_col (n : ℕ) (c₁ : FFLVIdx n) {c₂ : FFLVIdx n}
    (hc₂ : ¬ c₂.isShortDiag) :
    cflLinearMatrix n c₁ c₂ =
      if c₁.col = c₂.col ∧ c₁.row.val ≤ c₂.row.val then -1
      else if c₁.row = c₂.row ∧ c₂.col.val < c₁.col.val ∧
          c₁.col.val < 2 * n - 2 - c₂.row.val then -1
      else if c₁.col.val = 2 * n - 2 - c₂.row.val ∧ c₁.row.val ≤ c₂.row.val then -1
      else 0 := by
  rw [cflLinearMatrix_apply, ite_eq_right hc₂]

/-- Every diagonal entry of `PaperLib.DemazureString.cflLinearMatrix n` equals `-1`. -/
theorem cflLinearMatrix_diag (n : ℕ) (c : FFLVIdx n) :
    cflLinearMatrix n c c = -1 := by
  dsimp only [cflLinearMatrix, Matrix.of_apply]
  by_cases hs : c.isShortDiag
  · rw [ite_eq_left hs, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hs, ite_eq_left ⟨rfl, le_rfl⟩]

/-- `PaperLib.DemazureString.cflLinearMatrix n` is upper triangular in the column-descending,
row-ascending linear order on `LatticePolytope.FFLVIdx n`. -/
theorem isUpperTriangular_cflLinearMatrix (n : ℕ) :
    (cflLinearMatrix n).IsUpperTriangular := by
  intro c₁ c₂ hlt
  rw [fflvIdx_lt_iff] at hlt
  dsimp only [id] at hlt
  dsimp only [cflLinearMatrix, Matrix.of_apply]
  have hc₂_sum := c₂.sum_le
  by_cases hs : c₂.isShortDiag
  · rw [ite_eq_left hs]
    rcases hlt with hcol | ⟨hcol_eq, hrow⟩
    · rw [ite_eq_right (Fin.ne_of_val_ne (Fin.lt_def.mp hcol).ne)]
    · have hcol' : c₁.col = c₂.col := hcol_eq.symm
      have hrow' : c₂.row < c₁.row := hrow
      rw [ite_eq_left hcol', ite_eq_right (Fin.val_ne_of_ne (ne_of_gt hrow')),
        ite_eq_right (not_lt.mpr (Fin.lt_def.mp hrow').le)]
  · rw [ite_eq_right hs]
    rw [FFLVIdx.isShortDiag_iff] at hs
    rcases hlt with hcol | ⟨hcol_eq, hrow⟩
    · have hcol_lt : c₁.col.val < c₂.col.val := Fin.lt_def.mp hcol
      have h1 : ¬ (c₁.col = c₂.col ∧ c₁.row.val ≤ c₂.row.val) := fun ⟨h, _⟩ ↦
        absurd (congrArg Fin.val h) (by omega)
      have h2 : ¬ (c₁.row = c₂.row ∧ c₂.col.val < c₁.col.val ∧
          c₁.col.val < 2 * n - 2 - c₂.row.val) := fun ⟨_, hlt', _⟩ ↦
        absurd hlt' (not_lt_of_gt hcol_lt)
      have h3 : ¬ (c₁.col.val = 2 * n - 2 - c₂.row.val ∧ c₁.row.val ≤ c₂.row.val) := by
        rintro ⟨heq, _⟩
        omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    · have hcol' : c₁.col = c₂.col := hcol_eq.symm
      have hrow' : c₂.row.val < c₁.row.val := Fin.lt_def.mp hrow
      have h1 : ¬ (c₁.col = c₂.col ∧ c₁.row.val ≤ c₂.row.val) := fun ⟨_, h⟩ ↦
        absurd h (not_le_of_gt hrow')
      have h2 : ¬ (c₁.row = c₂.row ∧ c₂.col.val < c₁.col.val ∧
          c₁.col.val < 2 * n - 2 - c₂.row.val) := fun ⟨_, h, _⟩ ↦ by
        rw [hcol'] at h; exact Nat.lt_irrefl _ h
      have h3 : ¬ (c₁.col.val = 2 * n - 2 - c₂.row.val ∧ c₁.row.val ≤ c₂.row.val) := fun ⟨_, h⟩ ↦
        absurd h (not_le_of_gt hrow')
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- The determinant of `PaperLib.DemazureString.cflLinearMatrix n` equals `(-1) ^ (n ^ 2)`. -/
theorem det_cflLinearMatrix (n : ℕ) :
    (cflLinearMatrix n).det = (-1 : ℤ) ^ (n ^ 2) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_cflLinearMatrix n)]
  simp_rw [cflLinearMatrix_diag]
  rw [Finset.prod_const, Finset.card_univ, card_fflvIdx]

/-- The determinant of `PaperLib.DemazureString.cflLinearMatrix n` is `1` or `-1`. -/
theorem det_cflLinearMatrix_abs_one (n : ℕ) :
    (cflLinearMatrix n).det = 1 ∨ (cflLinearMatrix n).det = -1 := by
  rw [det_cflLinearMatrix]
  exact neg_one_pow_eq_or ℤ (n ^ 2)

/-- Cleusters--Fourier--Lerner linear matrix as an element of `GL(FFLVIdx n, ℤ)`. -/
noncomputable def cflLinearGL (n : ℕ) : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ :=
  Matrix.GeneralLinearGroup.mk'' (cflLinearMatrix n)
    (Int.isUnit_iff.mpr (det_cflLinearMatrix_abs_one n))

@[simp, grind =] theorem coe_cflLinearGL (n : ℕ) :
    (cflLinearGL n : Matrix (FFLVIdx n) (FFLVIdx n) ℤ) = cflLinearMatrix n := by
  simp [cflLinearGL]

/-- Fundamental translation vector `t_{n, ω_i} : FFLVIdx n → ℤ` (Cleusters--Fourier--Lerner,
2024, Definition 4.5) at the `i`-th fundamental weight (`0 ≤ i < n`). -/
def cflFundamentalTranslation (n : ℕ) (i : Fin n) (c : FFLVIdx n) : ℤ :=
  if c.row.val ≤ i.val ∧ i.val ≤ c.col.val then
    if c.isShortDiag then 1
    else if 2 * n - 2 ≤ c.col.val + i.val then 2 else 1
  else 0

/-- Definitional characterization of `PaperLib.DemazureString.cflFundamentalTranslation`. -/
theorem cflFundamentalTranslation_def (n : ℕ) (i : Fin n) (c : FFLVIdx n) :
    cflFundamentalTranslation n i c =
      if c.row.val ≤ i.val ∧ i.val ≤ c.col.val then
        if c.isShortDiag then 1
        else if 2 * n - 2 ≤ c.col.val + i.val then 2 else 1
      else 0 := (rfl)

/-- At the last fundamental weight `ω_{n-1}` (`i = n - 1`), `t_{n, ω_{n-1}}` equals `1` on
short-diagonal coordinates `c.isShortDiag` and lies in `{0, 2}` off the short diagonal. -/
theorem cflFundamentalTranslation_last {n : ℕ} (hn : 0 < n) (c : FFLVIdx n) :
    cflFundamentalTranslation n ⟨n - 1, Nat.sub_lt hn one_pos⟩ c =
      if c.isShortDiag then 1
      else if n - 1 ≤ c.col.val then 2 else 0 := by
  rw [cflFundamentalTranslation_def]
  have hrow : c.row.val ≤ n - 1 := Nat.le_pred_of_lt c.row.isLt
  by_cases hs : c.isShortDiag
  · have hs' : c.row.val + c.col.val = 2 * n - 2 := by rwa [FFLVIdx.isShortDiag_iff] at hs
    have hcol : n - 1 ≤ c.col.val := by omega
    simp only [FFLVIdx.isShortDiag_iff, hrow, hcol, hs', and_self, ↓reduceIte]
  · have hs' : c.row.val + c.col.val ≠ 2 * n - 2 := fun h ↦ by
      apply hs
      rwa [FFLVIdx.isShortDiag_iff]
    by_cases hcol : n - 1 ≤ c.col.val
    · have h2n : 2 * n - 2 ≤ c.col.val + (n - 1) := by omega
      simp only [FFLVIdx.isShortDiag_iff, hrow, hcol, hs', h2n, and_self, ↓reduceIte]
    · simp only [FFLVIdx.isShortDiag_iff, hcol, hs', and_false, ↓reduceIte]

/-- Linear translation map `μ ↦ t_{n, μ}` as an additive group homomorphism
`(Fin n → ℤ) →+ (FFLVIdx n → ℤ)`. -/
def cflTranslation (n : ℕ) : (Fin n → ℤ) →+ (FFLVIdx n → ℤ) where
  toFun μ c := ∑ i : Fin n, μ i * cflFundamentalTranslation n i c
  map_zero' := by ext c; simp
  map_add' μ₁ μ₂ := by
    ext c
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Definitional coordinate evaluation of `PaperLib.DemazureString.cflTranslation`. -/
theorem cflTranslation_apply (n : ℕ) (μ : Fin n → ℤ) (c : FFLVIdx n) :
    cflTranslation n μ c = ∑ i : Fin n, μ i * cflFundamentalTranslation n i c := (rfl)

@[simp, grind =] theorem cflTranslation_single (n : ℕ) (i : Fin n) :
    cflTranslation n (Pi.single i 1) = cflFundamentalTranslation n i := by
  ext c
  rw [cflTranslation_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-- Odd-indexed weight lift `ω_i ↦ ω_{2i}` (0-based `i ↦ 2 * i`) as an additive homomorphism
`(Fin n → ℤ) →+ (Fin (2 * n - 1) → ℤ)`. -/
def cflLiftWeight (n : ℕ) : (Fin n → ℤ) →+ (Fin (2 * n - 1) → ℤ) where
  toFun μ k := if _hk : Even k.val then μ ⟨k.val / 2, by have := k.isLt; omega⟩ else 0
  map_zero' := by ext k; split_ifs <;> rfl
  map_add' μ₁ μ₂ := by
    ext k
    by_cases hk : Even k.val <;> simp [hk]

@[simp, grind =] theorem cflLiftWeight_even (n : ℕ) (μ : Fin n → ℤ) (i : Fin n) :
    cflLiftWeight n μ ⟨2 * i.val, by have := i.isLt; omega⟩ = μ i := by
  dsimp only [cflLiftWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [dite_eq_left_iff.mpr fun hnot ↦ absurd (even_two_mul i.val) hnot]
  congr 1
  exact Fin.ext (by simp)

@[simp, grind =] theorem cflLiftWeight_odd (n : ℕ) (μ : Fin n → ℤ) (i : Fin n)
    (hi : 2 * i.val + 1 < 2 * n - 1) :
    cflLiftWeight n μ ⟨2 * i.val + 1, hi⟩ = 0 := by
  dsimp only [cflLiftWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact dite_eq_right_iff.mpr fun he ↦
    absurd he (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i.val))

/-- Weight dominance preservation for `PaperLib.DemazureString.cflLiftWeight` into type
`B_{2n-1}`. -/
theorem cflLiftWeight_mem_typeBDominantChamber {n : ℕ} {μ : Fin n → ℤ} (hμ : ∀ i, 0 ≤ μ i) :
    cflLiftWeight n μ ∈
      (typeBSimplyConnectedRootDatum (2 * n - 1)).dominantChamber
        (typeBSimplyConnectedBase (2 * n - 1)) := by
  rw [RootPairing.mem_dominantChamber]
  intro r hr
  have hrlt : (r : ℕ) < 2 * n - 1 := mem_typeBSimplyConnectedBase_support.mp hr
  have hreq : r = typeBSimpleIndex (2 * n - 1) ⟨r, hrlt⟩ :=
    Fin.ext (by simp [typeBSimpleIndex_val])
  rw [hreq, LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum,
    coroot_typeBSimpleIndex, dotProduct_single, mul_one]
  dsimp only [cflLiftWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs
  · exact hμ _
  · exact le_rfl

/-- Weight dominance preservation for `PaperLib.DemazureString.cflLiftWeight` into type
`C_{2n-1}`. -/
theorem cflLiftWeight_mem_typeCDominantChamber {n : ℕ} {μ : Fin n → ℤ} (hμ : ∀ i, 0 ≤ μ i) :
    cflLiftWeight n μ ∈
      (typeCSimplyConnectedRootDatum (2 * n - 1)).dominantChamber
        (typeCSimplyConnectedBase (2 * n - 1)) := by
  rw [RootPairing.mem_dominantChamber]
  intro r hr
  have hrlt : (r : ℕ) < 2 * n - 1 := mem_support_typeCSimplyConnectedBase.mp hr
  have hreq : r = typeCSimpleIndex (2 * n - 1) ⟨r, hrlt⟩ :=
    Fin.ext (by simp [typeCSimpleIndex_val])
  rw [hreq, LinearMap.flip_apply, toLinearMap_typeCSimplyConnectedRootDatum,
    coroot_typeCSimpleIndex, dotProduct_single, mul_one]
  dsimp only [cflLiftWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs
  · exact hμ _
  · exact le_rfl

/-- Applying `bcSimilarityWeight (2 * n - 1)` to `cflLiftWeight n μ` doubles every coordinate
`i < n - 1` and preserves the last coordinate `n - 1`. -/
theorem bcSimilarityWeight_cflLiftWeight (n : ℕ) (μ : Fin n → ℤ) :
    bcSimilarityWeight (2 * n - 1) (cflLiftWeight n μ) =
      cflLiftWeight n (fun i ↦ if i.val + 1 < n then 2 * μ i else μ i) := by
  ext k
  rw [bcSimilarityWeight_apply, bcSimilarityFactor_def]
  dsimp only [cflLiftWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases he : Even k.val
  · rw [dite_eq_left_iff.mpr (fun hnot ↦ absurd he hnot),
      dite_eq_left_iff.mpr (fun hnot ↦ absurd he hnot)]
    obtain ⟨j, hj⟩ := he
    have := k.isLt
    split_ifs with hlt hjn
    · rfl
    · exfalso; omega
    · exfalso; omega
    · simp
  · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h he),
      dite_eq_right_iff.mpr (fun h ↦ absurd h he), mul_zero]

/-- Cleusters--Fourier--Lerner unimodular affine equivalence `T_{n, μ}(x) = X_n x + t_{n, μ}`. -/
noncomputable def cflAffineEquiv (n : ℕ) (μ : Fin n → ℤ) :
    (FFLVIdx n → ℝ) ≃ᵃ[ℝ] (FFLVIdx n → ℝ) :=
  matrixAffineEquiv (cflLinearGL n) (cflTranslation n μ)

/-- Definitional formula for `PaperLib.DemazureString.cflAffineEquiv`. -/
theorem cflAffineEquiv_def (n : ℕ) (μ : Fin n → ℤ) :
    cflAffineEquiv n μ = matrixAffineEquiv (cflLinearGL n) (cflTranslation n μ) := (rfl)

@[simp, grind =] theorem cflAffineEquiv_apply (n : ℕ) (μ : Fin n → ℤ) (x : FFLVIdx n → ℝ) :
    cflAffineEquiv n μ x =
      ((cflLinearMatrix n).map (Int.cast : ℤ → ℝ)) *ᵥ x + intCast (cflTranslation n μ) := by
  rw [cflAffineEquiv_def, matrixAffineEquiv_apply, coe_cflLinearGL]

/-- Inverse application formula for `PaperLib.DemazureString.cflAffineEquiv`. -/
theorem cflAffineEquiv_symm_apply (n : ℕ) (μ : Fin n → ℤ) (y : FFLVIdx n → ℝ) :
    (cflAffineEquiv n μ).symm y =
      ((((cflLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
          Matrix (FFLVIdx n) (FFLVIdx n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (y - intCast (cflTranslation n μ)) := by
  rw [cflAffineEquiv_def, matrixAffineEquiv_symm_apply]

/-- Integer-point formula for `PaperLib.DemazureString.cflAffineEquiv`. -/
@[grind =] theorem cflAffineEquiv_intCast (n : ℕ) (μ : Fin n → ℤ) (z : FFLVIdx n → ℤ) :
    cflAffineEquiv n μ (intCast z) = intCast ((cflLinearMatrix n) *ᵥ z + cflTranslation n μ) := by
  rw [cflAffineEquiv_def, matrixAffineEquiv_intCast, coe_cflLinearGL]

/-- Every Cleusters--Fourier--Lerner affine map `T_{n, μ}` is a unimodular affine equivalence. -/
theorem isUnimodularAffineEquiv_cflAffineEquiv (n : ℕ) (μ : Fin n → ℤ) :
    IsUnimodularAffineEquiv (cflAffineEquiv n μ) :=
  isUnimodularAffineEquiv_matrixAffineEquiv (cflLinearGL n) (cflTranslation n μ)

/-- Compatibility of `PaperLib.DemazureString.cflAffineEquiv` with weight addition and vector
addition. -/
theorem cflAffineEquiv_add_apply (n : ℕ) (μ₁ μ₂ : Fin n → ℤ) (x y : FFLVIdx n → ℝ) :
    cflAffineEquiv n (μ₁ + μ₂) (x + y) =
      cflAffineEquiv n μ₁ x + cflAffineEquiv n μ₂ y := by
  simp only [cflAffineEquiv_apply, Matrix.mulVec_add, map_add, intCast_add]
  abel

end AffineMap

section RankTwoWitness

/-- Concrete rank-two verification of the Cleusters--Fourier--Lerner combinatorial data:
`cflDemazureWord 2 = [2, 1, 2, 0]` is reduced in `B₃` (and admits a longest extension),
`det (cflLinearMatrix 2) = 1`, `cflFundamentalTranslation 2 1` takes `1` on short diagonal cells
`(0, 2), (1, 1)`, `2` on `(0, 1)`, and `0` on `(0, 0)`, and `cflAffineEquiv 2 (Pi.single 1 1)`
maps `0` to `(1, 2, 1, 0)` while `bcSimilarityWeight 3` on
`cflLiftWeight 2 (Pi.single 0 1 + Pi.single 1 1)` gives `2 ω₀ + ω₂`. -/
private theorem symplectic_string_polytope_rankTwo_witness :
    cflDemazureWord 2 = [2, 1, 2, 0] ∧
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum 3)
        (typeBSimplyConnectedBase 3)).IsReduced (typeBWord 3 (cflDemazureWord 2)) ∧
      (cflLinearMatrix 2).det = 1 ∧
      cflLiftWeight 2 (Pi.single 1 1) = Pi.single 2 1 ∧
      bcSimilarityWeight 3 (cflLiftWeight 2 (Pi.single 0 1 + Pi.single 1 1)) =
        2 • Pi.single 0 1 + Pi.single 2 1 ∧
      ∃ c₀ c₁ c₂ c₃ : FFLVIdx 2,
        c₀.isShortDiag ∧ ¬ c₁.isShortDiag ∧ c₂.isShortDiag ∧ ¬ c₃.isShortDiag ∧
        cflTranslation 2 (Pi.single 1 1) c₀ = 1 ∧
        cflTranslation 2 (Pi.single 1 1) c₁ = 2 ∧
        cflTranslation 2 (Pi.single 1 1) c₂ = 1 ∧
        cflTranslation 2 (Pi.single 1 1) c₃ = 0 ∧
        (cflAffineEquiv 2 (Pi.single 1 1) 0) c₀ = 1 ∧
        (cflAffineEquiv 2 (Pi.single 1 1) 0) c₁ = 2 ∧
        (cflAffineEquiv 2 (Pi.single 1 1) 0) c₂ = 1 ∧
        (cflAffineEquiv 2 (Pi.single 1 1) 0) c₃ = 0 := by
  have hw : cflDemazureWord 2 = [2, 1, 2, 0] := by
    rw [cflDemazureWord_def]
    decide
  have hdet : (cflLinearMatrix 2).det = 1 := by
    rw [det_cflLinearMatrix]; decide
  have hlift : cflLiftWeight 2 (Pi.single 1 1) = Pi.single 2 1 := by
    ext k; fin_cases k <;> simp [cflLiftWeight]
  have hsim : bcSimilarityWeight 3 (cflLiftWeight 2 (Pi.single 0 1 + Pi.single 1 1)) =
      2 • Pi.single 0 1 + Pi.single 2 1 := by
    change bcSimilarityWeight (2 * 2 - 1) _ = _
    rw [bcSimilarityWeight_cflLiftWeight]
    ext k; fin_cases k <;> simp [cflLiftWeight]
  let c₀ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide⟩
  let c₁ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let c₂ : FFLVIdx 2 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩
  let c₃ : FFLVIdx 2 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩
  refine ⟨hw, isReduced_typeBWord_cflDemazureWord 2, hdet, hlift, hsim,
    c₀, c₁, c₂, c₃, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp [cflTranslation_single, cflFundamentalTranslation, c₀]
  · simp [cflTranslation_single, cflFundamentalTranslation, c₁]
  · simp [cflTranslation_single, cflFundamentalTranslation, c₂]
  · simp [cflTranslation_single, cflFundamentalTranslation, c₃]
  · simp [c₀, cflTranslation_single, cflFundamentalTranslation]
  · simp [c₁, cflTranslation_single, cflFundamentalTranslation]
  · simp [c₂, cflTranslation_single, cflFundamentalTranslation]
  · simp [c₃, cflTranslation_single, cflFundamentalTranslation]

end RankTwoWitness

end PaperLib.DemazureString

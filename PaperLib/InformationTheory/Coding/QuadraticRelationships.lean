module

public import PaperLib.InformationTheory.Coding.SubfieldSubcode
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.LinearAlgebra.Matrix.UpperEntries

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Quadratic Relationship Codes, Polar-Form Matrix Codes, and Pfaffian Ideals

This module formalizes the code of quadratic relationships `quadraticRelCode F v`
  $\mathcal{C}$ and its symmetric polar-form matrix code `quadraticRelMatrixCode F v`
  ($\mathscr{C}_{\mathrm{mat}}(\mathcal{V})$) associated with a basis $\mathcal{V}$ of a linear
  code, proves congruence invariance under basis change and the exact dimension formula
  $\dim \mathscr{C}_{\mathrm{mat}}(\mathcal{V}) = \dim \mathscr{C}_{\mathrm{rel}}(\mathcal{V}) =
  \binom{k+1}{2} - \dim \mathscr{C}^{\star 2}$
  across every field characteristic (including characteristic $2$), proves the rank-$\le 2$
  characterization for $4 \times 4$ Pfaffians (`Matrix.IsAlternating.pfaffian`), and constructs
  the rank-$2$ Pfaffian ideals `pfaffian2Ideal` ($\mathcal{P}_2(\mathbf{M})$) and
  `pfaffian2PlusIdeal` ($\mathcal{P}_2^+(\mathbf{M})$) under standard Lean axioms, reusing
  `TauCeti.upperTriangle` and `TauCeti.FinStrictUpper` for index types.

## Main declarations

* `InformationTheory.quadraticRelEvalMap`, `InformationTheory.quadraticRelCode`: the code of
  quadratic relationships $\mathscr{C}_{\mathrm{rel}}(\mathcal{V})$ indexed by
  `TauCeti.upperTriangle k`.
* `InformationTheory.quadraticRelForm`, `InformationTheory.relMatrix`,
  `InformationTheory.dotProduct_relMatrix_mulVec`, `InformationTheory.relMatrixLinearMap`,
  `InformationTheory.quadraticRelMatrixCode`: quadratic form $Q_{\mathbf{c}}$, symmetric polar-form
  matrix $\mathbf{M}_{\mathbf{c}}$, polar-form identity, and matrix code
  $\mathscr{C}_{\mathrm{mat}}(\mathcal{V})$.
* `InformationTheory.congruenceLinearMap`,
  `InformationTheory.quadraticRelMatrixCode_congruence`,
  `InformationTheory.finrank_quadraticRelCode`, `InformationTheory.finrank_quadraticRelMatrixCode`:
  congruence invariance under $\mathrm{GL}_k(\mathbb{F})$ basis change and the exact dimension
  formula in arbitrary characteristic.
* `InformationTheory.coordsOfSkew`, `InformationTheory.ofStrictUpperLinearMap`: strictly
  upper-triangular coordinates over `TauCeti.FinStrictUpper s` and linear isomorphism with
  alternating matrices via `Matrix.ofStrictUpper`.
* `Matrix.IsAlternating.pfaffian_two_eq_zero_iff_rank_le_two`: rank-$\le 2$ characterization of
  the $4 \times 4$ Pfaffian `Matrix.IsAlternating.pfaffian`.
* `InformationTheory.genericSkewMatrix`, `InformationTheory.pfaffian2Ideal`,
  `InformationTheory.linearSubspaceIdeal`, `InformationTheory.quadraticRelMatrixCoordSubspace`,
  `InformationTheory.pfaffian2PlusIdeal`, `InformationTheory.mem_zeroLocus_pfaffian2PlusIdeal_iff`:
  generic skew-symmetric matrix and rank-$2$ Pfaffian ideals $\mathcal{P}_2(\mathbf{M})$ and
  $\mathcal{P}_2^+(\mathbf{M})$.
* `InformationTheory.finrank_quadraticRelMatrixCode_rs_witness`: concrete non-vacuity witness on a
  $4$-dimensional Reed–Solomon evaluation code over $\mathbb{F}_5$.

## References

* Rocco Mora, *On the matrix code of quadratic relationships for a Goppa code*, arXiv:2310.20497
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace InformationTheory

open TauCeti

/-! ### Upper-triangular indices and code of quadratic relationships -/

section QuadraticRel

/-- Linear map evaluating a tuple `c : upperTriangle k → F` on the pairwise Schur products
`v i * v j` (`i ≤ j`). -/
def quadraticRelEvalMap (F : Type*) [CommSemiring F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) : (upperTriangle k → F) →ₗ[F] (ι → F) where
  toFun c := ∑ p : upperTriangle k, c p • (v p.val.1 * v p.val.2)
  map_add' c₁ c₂ := by
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

/-- Evaluation formula for `quadraticRelEvalMap`. -/
@[simp, grind =]
theorem quadraticRelEvalMap_apply (F : Type*) [CommSemiring F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) (c : upperTriangle k → F) :
    quadraticRelEvalMap F v c = ∑ p : upperTriangle k, c p • (v p.val.1 * v p.val.2) := (rfl)

/-- The **code of quadratic relationships** `quadraticRelCode F v`
($\mathscr{C}_{\mathrm{rel}}(\mathcal{V})$) for an indexed family `v : Fin k → ι → F`. -/
def quadraticRelCode (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) : LinearCode F (upperTriangle k) :=
  LinearMap.ker (quadraticRelEvalMap F v)

/-- Defining equation for `quadraticRelCode`. -/
theorem quadraticRelCode_def (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) :
    quadraticRelCode F v = LinearMap.ker (quadraticRelEvalMap F v) := (rfl)

/-- Membership in `quadraticRelCode F v` means
`∑ p : upperTriangle k, c p • (v p.1.1 * v p.1.2) = 0`. -/
@[simp, grind =]
theorem mem_quadraticRelCode_iff (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    {v : Fin k → ι → F} {c : upperTriangle k → F} :
    c ∈ quadraticRelCode F v ↔ ∑ p : upperTriangle k, c p • (v p.val.1 * v p.val.2) = 0 :=
  LinearMap.mem_ker

end QuadraticRel

/-! ### Quadratic forms, polar-form matrices, and matrix code of relationships -/

section MatrixCode

/-- The quadratic form `Q_c(x) = ∑_{i ≤ j} c_{i,j} x_i x_j` attached to
`c : upperTriangle k → F`. -/
def quadraticRelForm (F : Type*) [CommSemiring F] {k : ℕ}
    (c : upperTriangle k → F) (x : Fin k → F) : F :=
  ∑ p : upperTriangle k, c p * x p.val.1 * x p.val.2

/-- Defining equation for `quadraticRelForm`. -/
theorem quadraticRelForm_def (F : Type*) [CommSemiring F] {k : ℕ}
    (c : upperTriangle k → F) (x : Fin k → F) :
    quadraticRelForm F c x = ∑ p : upperTriangle k, c p * x p.val.1 * x p.val.2 := (rfl)

/-- The **polar-form matrix** `relMatrix F c : Matrix (Fin k) (Fin k) F` ($\mathbf{M}_{\mathbf{c}}$)
associated with `c : upperTriangle k → F`: off-diagonal `(i, j)` gets `c_{min i j, max i j}` and
diagonal `(i, i)` gets `2 * c_{i, i}`. -/
def relMatrix (F : Type*) [CommRing F] {k : ℕ}
    (c : upperTriangle k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j ↦
    if hlt : i < j then c ⟨(i, j), hlt.le⟩
    else if hgt : j < i then c ⟨(j, i), hgt.le⟩
    else 2 * c ⟨(i, i), le_rfl⟩

/-- Defining equation for `relMatrix`. -/
theorem relMatrix_def (F : Type*) [CommRing F] {k : ℕ} (c : upperTriangle k → F) :
    relMatrix F c = Matrix.of fun i j ↦
      if hlt : i < j then c ⟨(i, j), hlt.le⟩
      else if hgt : j < i then c ⟨(j, i), hgt.le⟩
      else 2 * c ⟨(i, i), le_rfl⟩ := (rfl)

/-- Strict upper-triangular entry of `relMatrix F c`. -/
@[simp]
theorem relMatrix_apply_of_lt (F : Type*) [CommRing F] {k : ℕ}
    (c : upperTriangle k → F) {i j : Fin k} (hij : i < j) :
    relMatrix F c i j = c ⟨(i, j), hij.le⟩ := by
  simp [relMatrix_def, hij]

/-- Strict lower-triangular entry of `relMatrix F c`. -/
@[simp]
theorem relMatrix_apply_of_gt (F : Type*) [CommRing F] {k : ℕ}
    (c : upperTriangle k → F) {i j : Fin k} (hji : j < i) :
    relMatrix F c i j = c ⟨(j, i), hji.le⟩ := by
  simp [relMatrix_def, not_lt.mpr hji.le, hji]

/-- Diagonal entry of `relMatrix F c`. -/
@[simp]
theorem relMatrix_apply_diag (F : Type*) [CommRing F] {k : ℕ}
    (c : upperTriangle k → F) (i : Fin k) :
    relMatrix F c i i = 2 * c ⟨(i, i), le_rfl⟩ := by
  simp [relMatrix_def]

/-- Every polar-form matrix `relMatrix F c` is symmetric. -/
theorem relMatrix_isSymm (F : Type*) [CommRing F] {k : ℕ} (c : upperTriangle k → F) :
    (relMatrix F c).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Over a ring of characteristic `2`, every polar-form matrix has zero diagonal. -/
theorem relMatrix_diag_eq_zero_of_charP_two (F : Type*) [CommRing F] [CharP F 2] {k : ℕ}
    (c : upperTriangle k → F) (i : Fin k) :
    relMatrix F c i i = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [relMatrix_apply_diag, h2, zero_mul]

private lemma upperTri_swap_inj {k : ℕ} {q₁ q₂ : Fin k × Fin k}
    {hq₁ : q₁.2 ≤ q₁.1} {hq₂ : q₂.2 ≤ q₂.1}
    (h : (⟨(q₁.2, q₁.1), hq₁⟩ : upperTriangle k) = ⟨(q₂.2, q₂.1), hq₂⟩) : q₁ = q₂ :=
  Prod.ext (congrArg Prod.snd (congrArg Subtype.val h))
    (congrArg Prod.fst (congrArg Subtype.val h))

private theorem sum_filter_gt_eq_upperTri {R : Type*} [AddCommMonoid R] {k : ℕ}
    (f : upperTriangle k → R) (g : Fin k × Fin k → R)
    (hg : ∀ q : Fin k × Fin k, (hq : q.2 < q.1) → g q = f ⟨(q.2, q.1), hq.le⟩) :
    (∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ q.2 < q.1, g q) =
      ∑ p : upperTriangle k, if p.val.1 = p.val.2 then 0 else f p := by
  have hsplit :
      (∑ p : upperTriangle k, if p.val.1 = p.val.2 then (0 : R) else f p) =
        ∑ p ∈ Finset.univ.filter (fun p : upperTriangle k ↦ p.val.1 < p.val.2), f p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases heq : p.val.1 = p.val.2
    · simp [heq]
    · simp [heq, lt_of_le_of_ne p.property heq]
  rw [hsplit]
  refine Finset.sum_bij (fun q hq ↦ ⟨(q.2, q.1), (Finset.mem_filter.1 hq).2.le⟩)
    (fun q hq ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩)
    (fun _ _ _ _ h ↦ upperTri_swap_inj h)
    (fun p hp ↦ ⟨(p.val.2, p.val.1),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩)
    (fun q hq ↦ hg q (Finset.mem_filter.1 hq).2)

private theorem sum_filter_le_eq_upperTri {R : Type*} [AddCommMonoid R] {k : ℕ}
    (f : upperTriangle k → R) (g : Fin k × Fin k → R)
    (hg : ∀ q : Fin k × Fin k, (hq : q.1 ≤ q.2) → g q = f ⟨q, hq⟩) :
    (∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≤ q.2, g q) =
      ∑ p : upperTriangle k, f p :=
  Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.1 hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun p _ ↦ ⟨p.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.property⟩, rfl⟩)
    (fun q hq ↦ hg q (Finset.mem_filter.1 hq).2)

/-- **Polar-form bilinear identity**: for all `w, z : Fin k → F`,
`w ⬝ᵥ (relMatrix F c *ᵥ z)` equals
`quadraticRelForm F c (w + z) - quadraticRelForm F c w - quadraticRelForm F c z`. -/
theorem dotProduct_relMatrix_mulVec (F : Type*) [CommRing F] {k : ℕ}
    (c : upperTriangle k → F) (w z : Fin k → F) :
    w ⬝ᵥ (relMatrix F c *ᵥ z) =
      quadraticRelForm F c (w + z) - quadraticRelForm F c w - quadraticRelForm F c z := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, quadraticRelForm_def, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  have hrhs :
      ∑ p : upperTriangle k, (c p * (w p.val.1 + z p.val.1) * (w p.val.2 + z p.val.2) -
          c p * w p.val.1 * w p.val.2 - c p * z p.val.1 * z p.val.2) =
        ∑ p : upperTriangle k, if p.val.1 = p.val.2 then w p.val.1 * ((2 * c p) * z p.val.1)
          else w p.val.1 * (c p * z p.val.2) + w p.val.2 * (c p * z p.val.1) :=
    Finset.sum_congr rfl fun p _ ↦ by split_ifs with heq <;> [rw [heq]; skip] <;> ring
  have hgt := sum_filter_gt_eq_upperTri (k := k) (fun p ↦ w p.val.2 * (c p * z p.val.1))
    (fun q ↦ w q.1 * (relMatrix F c q.1 q.2 * z q.2))
    (fun q hq ↦ by rw [relMatrix_apply_of_gt F c hq])
  have hle := sum_filter_le_eq_upperTri (k := k)
    (fun p ↦ if p.val.1 = p.val.2 then w p.val.1 * ((2 * c p) * z p.val.1)
      else w p.val.1 * (c p * z p.val.2))
    (fun q ↦ w q.1 * (relMatrix F c q.1 q.2 * z q.2))
    (fun q hle_q ↦ by
      by_cases heq : q.1 = q.2
      · obtain ⟨i, j⟩ := q; dsimp only at heq; subst heq; simp [relMatrix_apply_diag]
      · simp [heq, relMatrix_apply_of_lt F c (lt_of_le_of_ne hle_q heq)])
  have hlhs :
      (∑ i : Fin k, ∑ j : Fin k, w i * (relMatrix F c i j * z j)) =
        ∑ p : upperTriangle k, if p.val.1 = p.val.2 then w p.val.1 * ((2 * c p) * z p.val.1)
          else w p.val.1 * (c p * z p.val.2) + w p.val.2 * (c p * z p.val.1) := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin k × Fin k ↦ q.1 ≤ q.2)]
    have hnotle :
        (∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ ¬ q.1 ≤ q.2,
          w q.1 * (relMatrix F c q.1 q.2 * z q.2)) =
        ∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ q.2 < q.1,
          w q.1 * (relMatrix F c q.1 q.2 * z q.2) := by
      congr 2; ext q; simp [not_le]
    rw [hnotle, hle, hgt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
  exact hlhs.trans hrhs.symm

/-- Linear map sending quadratic relation coefficients `c : upperTriangle k → F` to the
symmetric polar-form matrix `relMatrix F c`. -/
def relMatrixLinearMap (F : Type*) [CommRing F] (k : ℕ) :
    (upperTriangle k → F) →ₗ[F] Matrix (Fin k) (Fin k) F where
  toFun := relMatrix F
  map_add' c₁ c₂ := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [mul_add]
    · simp [hji]
  map_smul' a c := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [mul_left_comm]
    · simp [hji]

/-- Evaluation formula for `relMatrixLinearMap`. -/
@[simp]
theorem relMatrixLinearMap_apply (F : Type*) [CommRing F] (k : ℕ)
    (c : upperTriangle k → F) :
    relMatrixLinearMap F k c = relMatrix F c := (rfl)

/-- The **matrix code of quadratic relationships** `quadraticRelMatrixCode F v`
($\mathscr{C}_{\mathrm{mat}}(\mathcal{V})$) with respect to `v : Fin k → ι → F`. -/
def quadraticRelMatrixCode (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) : Submodule F (Matrix (Fin k) (Fin k) F) :=
  (quadraticRelCode F v).map (relMatrixLinearMap F k)

/-- Defining equation for `quadraticRelMatrixCode`. -/
theorem quadraticRelMatrixCode_def (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) :
    quadraticRelMatrixCode F v = (quadraticRelCode F v).map (relMatrixLinearMap F k) := (rfl)

/-- Membership in `quadraticRelMatrixCode F v` means `M = relMatrix F c` for some
`c ∈ quadraticRelCode F v`. -/
@[simp, grind =]
theorem mem_quadraticRelMatrixCode_iff (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    {v : Fin k → ι → F} {M : Matrix (Fin k) (Fin k) F} :
    M ∈ quadraticRelMatrixCode F v ↔ ∃ c ∈ quadraticRelCode F v, relMatrix F c = M :=
  Submodule.mem_map

/-- Every matrix in `quadraticRelMatrixCode F v` is symmetric. -/
theorem isSymm_of_mem_quadraticRelMatrixCode (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    {v : Fin k → ι → F} {M : Matrix (Fin k) (Fin k) F}
    (hM : M ∈ quadraticRelMatrixCode F v) : M.IsSymm := by
  obtain ⟨c, _, rfl⟩ := (mem_quadraticRelMatrixCode_iff F).1 hM
  exact relMatrix_isSymm F c

/-- Over a field of characteristic `2`, every matrix in `quadraticRelMatrixCode F v` has zero
diagonal. -/
theorem diag_eq_zero_of_mem_quadraticRelMatrixCode (F : Type*) [Field F] [CharP F 2]
    {ι : Type*} {k : ℕ} {v : Fin k → ι → F} {M : Matrix (Fin k) (Fin k) F}
    (hM : M ∈ quadraticRelMatrixCode F v) (i : Fin k) : M i i = 0 := by
  obtain ⟨c, _, rfl⟩ := (mem_quadraticRelMatrixCode_iff F).1 hM
  exact relMatrix_diag_eq_zero_of_charP_two F c i

end MatrixCode

/-! ### Congruence invariance and dimension formula -/

section CongruenceAndDimension

/-- Congruence action `M ↦ Pᵀ * M * P` on `k × k` matrices over `F`. -/
def congruenceLinearMap (F : Type*) [CommRing F] {k : ℕ}
    (P : Matrix (Fin k) (Fin k) F) : Matrix (Fin k) (Fin k) F →ₗ[F] Matrix (Fin k) (Fin k) F where
  toFun M := Pᵀ * M * P
  map_add' M₁ M₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' a M := by simp

/-- Evaluation formula for `congruenceLinearMap`. -/
@[simp]
theorem congruenceLinearMap_apply (F : Type*) [CommRing F] {k : ℕ}
    (P M : Matrix (Fin k) (Fin k) F) :
    congruenceLinearMap F P M = Pᵀ * M * P := (rfl)

private def pullbackRelCoeffs {F : Type*} [CommRing F] {k : ℕ}
    (P : Matrix (Fin k) (Fin k) F) (c : upperTriangle k → F) : upperTriangle k → F :=
  fun q ↦
    if q.val.1 = q.val.2 then ∑ p : upperTriangle k, c p * P p.val.1 q.val.1 * P p.val.2 q.val.1
    else
      ∑ p : upperTriangle k,
        c p * (P p.val.1 q.val.1 * P p.val.2 q.val.2 + P p.val.1 q.val.2 * P p.val.2 q.val.1)

private theorem relMatrix_pullbackRelCoeffs {F : Type*} [CommRing F] {k : ℕ}
    (P : Matrix (Fin k) (Fin k) F) (c : upperTriangle k → F) :
    relMatrix F (pullbackRelCoeffs P c) = Pᵀ * relMatrix F c * P := by
  ext r s
  have hmul : (Pᵀ * relMatrix F c * P) r s =
      ∑ p : upperTriangle k,
        if p.val.1 = p.val.2 then 2 * c p * P p.val.1 r * P p.val.1 s
        else c p * (P p.val.1 r * P p.val.2 s + P p.val.2 r * P p.val.1 s) := by
    have hmul_assoc : (Pᵀ * relMatrix F c * P) r s =
        ∑ q : Fin k × Fin k, P q.1 r * relMatrix F c q.1 q.2 * P q.2 s := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    have hpart :
        (∑ q : Fin k × Fin k, P q.1 r * relMatrix F c q.1 q.2 * P q.2 s) =
          (∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≤ q.2,
            P q.1 r * relMatrix F c q.1 q.2 * P q.2 s) +
          (∑ q ∈ Finset.univ.filter fun q : Fin k × Fin k ↦ q.2 < q.1,
            P q.1 r * relMatrix F c q.1 q.2 * P q.2 s) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin k × Fin k ↦ q.1 ≤ q.2)]
      congr 2
      ext q
      simp [not_le]
    have hgt := sum_filter_gt_eq_upperTri (k := k)
      (fun p ↦ c p * (P p.val.2 r * P p.val.1 s))
      (fun q ↦ P q.1 r * relMatrix F c q.1 q.2 * P q.2 s)
      (fun q hq ↦ by rw [relMatrix_apply_of_gt F c hq]; ring)
    have hle := sum_filter_le_eq_upperTri (k := k)
      (fun p ↦ if p.val.1 = p.val.2 then 2 * c p * P p.val.1 r * P p.val.1 s
        else c p * (P p.val.1 r * P p.val.2 s))
      (fun q ↦ P q.1 r * relMatrix F c q.1 q.2 * P q.2 s)
      (fun q hle_q ↦ by
        by_cases heq : q.1 = q.2
        · obtain ⟨i, j⟩ := q; dsimp only at heq; subst heq
          simp only [relMatrix_apply_diag, ↓reduceIte]; ring
        · simp only [relMatrix_apply_of_lt F c (lt_of_le_of_ne hle_q heq), heq, ↓reduceIte]; ring)
    rw [hmul_assoc, hpart, hle, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  rw [hmul]
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [relMatrix_apply_of_lt F _ hrs]
    simp only [pullbackRelCoeffs, hrs.ne, ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp <;> [rw [hp]; skip] <;> ring
  · rw [relMatrix_apply_diag]
    simp only [pullbackRelCoeffs, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp <;> [rw [hp]; skip] <;> ring
  · rw [relMatrix_apply_of_gt F _ hsr]
    simp only [pullbackRelCoeffs, hsr.ne, ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp <;> [rw [hp]; skip] <;> ring

private theorem pullbackRelCoeffs_mem_quadraticRelCode {F : Type*} [Field F] {ι : Type*} {k : ℕ}
    {v w : Fin k → ι → F} {P : Matrix (Fin k) (Fin k) F}
    (hw : Matrix.of w = P * Matrix.of v)
    {d : upperTriangle k → F} (hd : d ∈ quadraticRelCode F w) :
    pullbackRelCoeffs P d ∈ quadraticRelCode F v := by
  rw [mem_quadraticRelCode_iff] at hd ⊢
  have hw_row : ∀ q : Fin k, w q = ∑ i : Fin k, P q i • v i := by
    intro q; ext x
    simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrFun hw q) x
  have hexpand :
      (∑ q : upperTriangle k, d q • (w q.val.1 * w q.val.2)) =
        ∑ p : upperTriangle k, pullbackRelCoeffs P d p • (v p.val.1 * v p.val.2) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have hsub : ∀ q : upperTriangle k,
        d q * (w q.val.1 x * w q.val.2 x) =
          ∑ i : Fin k, ∑ j : Fin k, d q * P q.val.1 i * P q.val.2 j * (v i x * v j x) := by
      intro q
      rw [hw_row q.val.1, hw_row q.val.2]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc d q * ((∑ i : Fin k, P q.val.1 i * v i x) * (∑ j : Fin k, P q.val.2 j * v j x))
          = ∑ i : Fin k, d q * (P q.val.1 i * v i x * ∑ j : Fin k, P q.val.2 j * v j x) := by
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i : Fin k, ∑ j : Fin k, d q * P q.val.1 i * P q.val.2 j * (v i x * v j x) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub]
    rw [Finset.sum_comm]
    have hswap :
        (∑ i : Fin k, ∑ q : upperTriangle k, ∑ j : Fin k,
            d q * P q.val.1 i * P q.val.2 j * (v i x * v j x)) =
          ∑ r : Fin k × Fin k, ∑ q : upperTriangle k,
            d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x) := by
      have hs1 : ∀ i : Fin k,
          (∑ q : upperTriangle k, ∑ j : Fin k, d q * P q.val.1 i * P q.val.2 j * (v i x * v j x)) =
            ∑ j : Fin k, ∑ q : upperTriangle k,
              d q * P q.val.1 i * P q.val.2 j * (v i x * v j x) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hs1]
      rw [← Fintype.sum_prod_type']
    have hpart :
        (∑ r : Fin k × Fin k,
          (∑ q : upperTriangle k, d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x))) =
          (∑ r ∈ Finset.univ.filter fun r : Fin k × Fin k ↦ r.1 ≤ r.2,
            ∑ q : upperTriangle k, d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x)) +
          (∑ r ∈ Finset.univ.filter fun r : Fin k × Fin k ↦ r.2 < r.1,
            ∑ q : upperTriangle k, d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k × Fin k ↦ r.1 ≤ r.2)]
      congr 2
      ext r
      simp [not_le]
    have hgt := sum_filter_gt_eq_upperTri (k := k)
      (fun p ↦ (∑ q : upperTriangle k, d q * (P q.val.1 p.val.2 * P q.val.2 p.val.1)) *
        (v p.val.1 x * v p.val.2 x))
      (fun r ↦ ∑ q : upperTriangle k, d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x))
      (fun r _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by ring)
    have hle := sum_filter_le_eq_upperTri (k := k)
      (fun p ↦ (∑ q : upperTriangle k, d q * (P q.val.1 p.val.1 * P q.val.2 p.val.2)) *
        (v p.val.1 x * v p.val.2 x))
      (fun r ↦ ∑ q : upperTriangle k, d q * P q.val.1 r.1 * P q.val.2 r.2 * (v r.1 x * v r.2 x))
      (fun r _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by ring)
    rw [hswap, hpart, hle, hgt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [pullbackRelCoeffs]
    split_ifs with hp
    · rw [hp, add_zero]
      simp [Finset.sum_mul, mul_assoc]
    · simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [← hexpand, hd]

/-- **Congruence invariance of the matrix code of quadratic relationships**: if two bases `v` and
`w` of an `[n, k]` linear code are related by `Matrix.of w = P * Matrix.of v` for `P ∈ GL_k(F)`,
then `Pᵀ * M * P ∈ quadraticRelMatrixCode F v` whenever `M ∈ quadraticRelMatrixCode F w`, and
`(quadraticRelMatrixCode F w).map (congruenceLinearMap F P) = quadraticRelMatrixCode F v`. -/
theorem quadraticRelMatrixCode_congruence (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v w : Fin k → ι → F) (P : Matrix.GeneralLinearGroup (Fin k) F)
    (hw : Matrix.of w = (P : Matrix (Fin k) (Fin k) F) * Matrix.of v) :
    (quadraticRelMatrixCode F w).map (congruenceLinearMap F P) = quadraticRelMatrixCode F v := by
  have hv : Matrix.of v =
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) * Matrix.of w := by
    rw [hw, ← Matrix.mul_assoc]
    have hmul : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) *
        (P : Matrix (Fin k) (Fin k) F) = 1 := by simp
    rw [hmul, Matrix.one_mul]
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    intro B hB
    obtain ⟨d, hd, rfl⟩ := (mem_quadraticRelMatrixCode_iff F).1 hB
    rw [Submodule.mem_comap, congruenceLinearMap_apply, ← relMatrix_pullbackRelCoeffs]
    exact (mem_quadraticRelMatrixCode_iff F).2
      ⟨pullbackRelCoeffs P d, pullbackRelCoeffs_mem_quadraticRelCode hw hd, rfl⟩
  · intro A hA
    obtain ⟨c, hc, rfl⟩ := (mem_quadraticRelMatrixCode_iff F).1 hA
    let PiM : Matrix (Fin k) (Fin k) F :=
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)
    let B : Matrix (Fin k) (Fin k) F := PiMᵀ * relMatrix F c * PiM
    have hB : B ∈ quadraticRelMatrixCode F w := by
      dsimp only [B, PiM]
      rw [← relMatrix_pullbackRelCoeffs]
      exact (mem_quadraticRelMatrixCode_iff F).2
        ⟨pullbackRelCoeffs (P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) c,
          pullbackRelCoeffs_mem_quadraticRelCode hv hc, rfl⟩
    refine Submodule.mem_map.2 ⟨B, hB, ?_⟩
    have hmul : PiM * (P : Matrix (Fin k) (Fin k) F) = 1 := by simp [PiM]
    have hmulT : (P : Matrix (Fin k) (Fin k) F)ᵀ * PiMᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    dsimp only [B, congruenceLinearMap_apply]
    calc (P : Matrix (Fin k) (Fin k) F)ᵀ * (PiMᵀ * relMatrix F c * PiM) *
          (P : Matrix (Fin k) (Fin k) F)
        = ((P : Matrix (Fin k) (Fin k) F)ᵀ * PiMᵀ) * relMatrix F c *
            (PiM * (P : Matrix (Fin k) (Fin k) F)) := by
          simp only [Matrix.mul_assoc]
      _ = relMatrix F c := by rw [hmulT, hmul, Matrix.one_mul, Matrix.mul_one]

/-- Membership transfer under `GL_k(F)` basis change: `B ∈ quadraticRelMatrixCode F w` if and
only if `Pᵀ * B * P ∈ quadraticRelMatrixCode F v` when `Matrix.of w = P * Matrix.of v`. -/
theorem mem_quadraticRelMatrixCode_congruence_iff (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v w : Fin k → ι → F) (P : Matrix.GeneralLinearGroup (Fin k) F)
    (hw : Matrix.of w = (P : Matrix (Fin k) (Fin k) F) * Matrix.of v)
    (B : Matrix (Fin k) (Fin k) F) :
    B ∈ quadraticRelMatrixCode F w ↔
      (P : Matrix (Fin k) (Fin k) F)ᵀ * B * (P : Matrix (Fin k) (Fin k) F) ∈
        quadraticRelMatrixCode F v := by
  rw [← quadraticRelMatrixCode_congruence F v w P hw]
  refine ⟨fun hB ↦ Submodule.mem_map.2 ⟨B, hB, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := Submodule.mem_map.1 h
  have hmul : (P : Matrix (Fin k) (Fin k) F) *
      ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) = 1 := by
    simp
  have hmulT : ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)ᵀ *
      (P : Matrix (Fin k) (Fin k) F)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
  have heq : B' = B := by
    calc B' = 1 * B' * 1 := by simp
      _ = (((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)ᵀ *
            (P : Matrix (Fin k) (Fin k) F)ᵀ) * B' *
            ((P : Matrix (Fin k) (Fin k) F) *
              ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)) := by
          rw [hmulT, hmul]
      _ = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)ᵀ *
            ((P : Matrix (Fin k) (Fin k) F)ᵀ * B' * (P : Matrix (Fin k) (Fin k) F)) *
            ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) := by
          simp only [Matrix.mul_assoc]
      _ = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)ᵀ *
            ((P : Matrix (Fin k) (Fin k) F)ᵀ * B * (P : Matrix (Fin k) (Fin k) F)) *
            ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F) := by
          simpa [congruenceLinearMap_apply] using
            congrArg (fun M ↦
              ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)ᵀ * M *
                ((P⁻¹ : Matrix.GeneralLinearGroup (Fin k) F) : Matrix (Fin k) (Fin k) F)) hBB'
      _ = 1 * B * 1 := by
          simp only [Matrix.mul_assoc, hmul, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hmulT, Matrix.one_mul]
      _ = B := by simp
  exact heq ▸ hB'

private theorem range_quadraticRelEvalMap_eq_schurSquare {F ι : Type*} [Field F]
    {k : ℕ} (v : Fin k → ι → F) :
    LinearMap.range (quadraticRelEvalMap F v) =
      LinearCode.schurSquare (Submodule.span F (Set.range v)) := by
  rw [LinearCode.schurSquare_eq_span_upperTri (v := v) rfl]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    rw [quadraticRelEvalMap_apply]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p 1, ?_⟩
    rw [quadraticRelEvalMap_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Pi.single_eq_of_ne hqp]
    · intro hp
      exact absurd (Finset.mem_univ p) hp

/-- **Exact dimension of the code of quadratic relationships**:
`finrank F (quadraticRelCode F v)` equals
`Nat.choose (k + 1) 2 - finrank F (schurSquare (span F (range v)))`. -/
theorem finrank_quadraticRelCode (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) :
    Module.finrank F (quadraticRelCode F v) =
      Nat.choose (k + 1) 2 -
        Module.finrank F (LinearCode.schurSquare (Submodule.span F (Set.range v))) := by
  classical
  have hcard : Fintype.card (upperTriangle k) = Nat.choose (k + 1) 2 := by
    rw [TauCeti.card_upperTriangle, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have h := (quadraticRelEvalMap F v).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, hcard,
    range_quadraticRelEvalMap_eq_schurSquare, ← quadraticRelCode_def] at h
  have hfin : Module.finrank F
      (LinearCode.schurSquare (Submodule.span F (Set.range v))) ≤ Nat.choose (k + 1) 2 := by
    rw [← range_quadraticRelEvalMap_eq_schurSquare]
    calc Module.finrank F (LinearMap.range (quadraticRelEvalMap F v))
        ≤ Module.finrank F (upperTriangle k → F) := LinearMap.finrank_range_le _
      _ = Nat.choose (k + 1) 2 := by rw [Module.finrank_fintype_fun_eq_card, hcard]
  omega

private theorem linearIndependent_sq_of_charP_two {F ι : Type*} [Field F] [CharP F 2]
    [Finite ι] {k : ℕ} {v : Fin k → ι → F} (hv : LinearIndependent F v) :
    LinearIndependent F (fun i : Fin k ↦ v i * v i) := by
  classical
  have hrow : LinearIndependent F (Matrix.of v).row := hv
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hrow
  have hrow_sq : LinearIndependent F (Matrix.of fun i : Fin k ↦ v i * v i).row := by
    refine Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.2 ⟨e, ?_⟩
    have hmap : ((Matrix.of fun i : Fin k ↦ v i * v i).submatrix id e) =
        ((Matrix.of v).submatrix id e).map (frobenius F 2) := by
      ext i j
      simp [frobenius_def, sq]
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, frobenius_def]
    exact pow_ne_zero 2 he
  exact hrow_sq

/-- **Exact dimension of the matrix code of quadratic relationships**: for any linearly independent
family `v : Fin k → ι → F` (in particular, any basis of an `[n, k]` linear code over any field `F`,
including characteristic `2`),
`finrank F (quadraticRelMatrixCode F v) = finrank F (quadraticRelCode F v)`. -/
theorem finrank_quadraticRelMatrixCode_eq_finrank_quadraticRelCode (F : Type*) [Field F]
    {ι : Type*} [Finite ι] {k : ℕ} {v : Fin k → ι → F} (hv : LinearIndependent F v) :
    Module.finrank F (quadraticRelMatrixCode F v) = Module.finrank F (quadraticRelCode F v) := by
  rw [quadraticRelMatrixCode_def]
  let f : quadraticRelCode F v →ₗ[F] (quadraticRelCode F v).map (relMatrixLinearMap F k) :=
    (relMatrixLinearMap F k).restrict
      (fun _ hc ↦ Submodule.mem_map.2 ⟨_, hc, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨M, hM⟩
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hM
    exact ⟨⟨c, hc⟩, rfl⟩
  have hf_inj : Function.Injective f := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hmat
    have hmat' : relMatrix F c₁ = relMatrix F c₂ := congrArg Subtype.val hmat
    have hsub_mem : c₁ - c₂ ∈ quadraticRelCode F v := (quadraticRelCode F v).sub_mem hc₁ hc₂
    have hsub_mat : relMatrix F (c₁ - c₂) = 0 := by
      calc relMatrix F (c₁ - c₂) = relMatrixLinearMap F k (c₁ - c₂) := rfl
        _ = relMatrixLinearMap F k c₁ - relMatrixLinearMap F k c₂ := map_sub _ _ _
        _ = relMatrix F c₁ - relMatrix F c₂ := rfl
        _ = 0 := sub_eq_zero.2 hmat'
    suffices hzero : c₁ - c₂ = 0 from Subtype.ext (sub_eq_zero.1 hzero)
    set d := c₁ - c₂
    by_cases h2 : (2 : F) = 0
    · have : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
      have hoff : ∀ p : upperTriangle k, p.val.1 < p.val.2 → d p = 0 := by
        intro p hp
        have h := congrFun (congrFun hsub_mat p.val.1) p.val.2
        simpa [relMatrix_apply_of_lt F d hp] using h
      rw [mem_quadraticRelCode_iff] at hsub_mem
      have hdiag_sum : ∑ i : Fin k, d ⟨(i, i), le_rfl⟩ • (v i * v i) = 0 := by
        rw [← hsub_mem]
        have hdiag_only :
            (∑ p : upperTriangle k, d p • (v p.val.1 * v p.val.2)) =
              ∑ p ∈ Finset.univ.filter fun p : upperTriangle k ↦ p.val.1 = p.val.2,
                d p • (v p.val.1 * v p.val.2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with hp
          · rfl
          · rw [hoff p (lt_of_le_of_ne p.property hp), zero_smul]
        rw [hdiag_only]
        exact Finset.sum_bij (fun i _ ↦ ⟨(i, i), le_rfl⟩)
          (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h))
          (fun p hp ↦ by
            have heq : p.val.1 = p.val.2 := (Finset.mem_filter.1 hp).2
            obtain ⟨⟨i, j⟩, hij⟩ := p
            dsimp only at heq; subst heq
            exact ⟨i, Finset.mem_univ i, rfl⟩)
          (fun _ _ ↦ rfl)
      have hli_sq := linearIndependent_sq_of_charP_two hv
      have hdiag : ∀ i : Fin k, d ⟨(i, i), le_rfl⟩ = 0 :=
        Fintype.linearIndependent_iff.1 hli_sq (fun i ↦ d ⟨(i, i), le_rfl⟩) hdiag_sum
      ext p
      by_cases heq : p.val.1 = p.val.2
      · obtain ⟨⟨i, j⟩, hij⟩ := p
        dsimp only at heq
        subst heq
        exact hdiag i
      · exact hoff p (lt_of_le_of_ne p.property heq)
    · ext p
      by_cases heq : p.val.1 = p.val.2
      · obtain ⟨⟨i, j⟩, hij⟩ := p
        dsimp only at heq
        subst heq
        have h := congrFun (congrFun hsub_mat i) i
        rw [relMatrix_apply_diag, Matrix.zero_apply, mul_eq_zero] at h
        exact h.resolve_left h2
      · have hlt : p.val.1 < p.val.2 := lt_of_le_of_ne p.property heq
        have h := congrFun (congrFun hsub_mat p.val.1) p.val.2
        simpa [relMatrix_apply_of_lt F d hlt] using h
  exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm.finrank_eq

/-- **Dimension formula for $\mathscr{C}_{\mathrm{mat}}(\mathcal{V})$**: for any basis (or linearly
independent tuple) `v : Fin k → ι → F` of a `k`-dimensional linear code `C`,
`finrank F (quadraticRelMatrixCode F v) = Nat.choose (k + 1) 2 - finrank F (schurSquare C)`. -/
theorem finrank_quadraticRelMatrixCode (F : Type*) [Field F] {ι : Type*} [Finite ι] {k : ℕ}
    {v : Fin k → ι → F} (hv : LinearIndependent F v) :
    Module.finrank F (quadraticRelMatrixCode F v) =
      Nat.choose (k + 1) 2 -
        Module.finrank F (LinearCode.schurSquare (Submodule.span F (Set.range v))) := by
  rw [finrank_quadraticRelMatrixCode_eq_finrank_quadraticRelCode F hv, finrank_quadraticRelCode]

end CongruenceAndDimension

/-- Over a field of characteristic `2`, every matrix in `quadraticRelMatrixCode F v` is
alternating (`Mᵀ = -M` and zero diagonal). -/
theorem isAlternating_of_mem_quadraticRelMatrixCode (F : Type*) [Field F] [CharP F 2]
    {ι : Type*} {k : ℕ} {v : Fin k → ι → F} {M : Matrix (Fin k) (Fin k) F}
    (hM : M ∈ quadraticRelMatrixCode F v) : M.IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, diag_eq_zero_of_mem_quadraticRelMatrixCode F hM⟩
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext i j
  have hsym := congrFun (congrFun (isSymm_of_mem_quadraticRelMatrixCode F hM) i) j
  rw [Matrix.transpose_apply] at hsym ⊢
  rw [Matrix.neg_apply, hsym]
  apply eq_neg_of_add_eq_zero_left
  calc M i j + M i j = (2 : F) * M i j := by ring
    _ = 0 := by rw [h2, zero_mul]

/-! ### Alternating matrices, 4×4 Pfaffians, and rank-2 Pfaffian ideals -/

section PfaffianIdeals

/-- Extract the strictly upper-triangular coordinate vector of an `s × s` matrix. -/
def coordsOfSkew {R : Type*} {s : ℕ} (M : Matrix (Fin s) (Fin s) R) :
    FinStrictUpper s → R :=
  fun p ↦ M p.val.1 p.val.2

/-- Evaluation of `coordsOfSkew M`. -/
@[simp]
theorem coordsOfSkew_apply {R : Type*} {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    (p : FinStrictUpper s) :
    coordsOfSkew M p = M p.val.1 p.val.2 := (rfl)

/-- Recovering strictly upper-triangular coordinates from `Matrix.ofStrictUpper v`. -/
@[simp]
theorem coordsOfSkew_ofStrictUpper {R : Type*} [AddGroup R] {s : ℕ}
    (v : FinStrictUpper s → R) :
    coordsOfSkew (Matrix.ofStrictUpper v) = v := by
  ext p
  exact Matrix.ofStrictUpper_apply_of_lt v p

/-- Reconstructing an alternating matrix `M` from its strictly upper-triangular coordinates. -/
theorem ofStrictUpper_coordsOfSkew {R : Type*} [AddGroup R] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) R} (hM : M.IsAlternating) :
    Matrix.ofStrictUpper (coordsOfSkew M) = M :=
  hM.ofStrictUpper_eq

/-- `R`-linear map `(FinStrictUpper s → R) →ₗ[R] Matrix (Fin s) (Fin s) R` induced by
`Matrix.ofStrictUpper`. -/
def ofStrictUpperLinearMap (R : Type*) [CommRing R] (s : ℕ) :
    (FinStrictUpper s → R) →ₗ[R] Matrix (Fin s) (Fin s) R where
  toFun := Matrix.ofStrictUpper
  map_add' v₁ v₂ := Matrix.ofStrictUpper_add v₁ v₂
  map_smul' a v := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [Matrix.ofStrictUpper_apply, hij]
    · simp
    · simp [Matrix.ofStrictUpper_apply, not_lt.mpr hji.le, hji]

/-- Evaluation formula for `ofStrictUpperLinearMap`. -/
@[simp]
theorem ofStrictUpperLinearMap_apply (R : Type*) [CommRing R] (s : ℕ)
    (v : FinStrictUpper s → R) :
    ofStrictUpperLinearMap R s v = Matrix.ofStrictUpper v := (rfl)

end PfaffianIdeals

end InformationTheory

namespace Matrix

private theorem det_submatrix_succAbove_eq_zero_of_pfaffian_two_eq_zero {K : Type*} [Field K]
    {N : Matrix (Fin (2 * 2)) (Fin (2 * 2)) K} (hN : N.IsAlternating)
    (hpf : hN.pfaffian = 0) (i₀ j₀ : Fin (2 * 2)) :
    (N.submatrix i₀.succAbove j₀.succAbove).det = 0 := by
  have hdiag : ∀ i, N i i = 0 := hN.diag_eq_zero
  have hentry : ∀ i j : Fin (2 * 2), N j i = -N i j := hN.apply_symm
  rw [hN.pfaffian_two] at hpf
  rw [Matrix.det_fin_three]
  fin_cases i₀ <;> fin_cases j₀ <;>
    simp only [Matrix.submatrix_apply] <;>
    dsimp only [Fin.succAbove] <;>
    norm_num <;>
    simp only [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hentry 0 1, hentry 0 2, hentry 0 3, hentry 1 2, hentry 1 3, hentry 2 3]
  · ring
  · linear_combination -N 2 3 * hpf
  · linear_combination -N 1 3 * hpf
  · linear_combination -N 1 2 * hpf
  · linear_combination N 2 3 * hpf
  · ring
  · linear_combination -N 0 3 * hpf
  · linear_combination -N 0 2 * hpf
  · linear_combination N 1 3 * hpf
  · linear_combination N 0 3 * hpf
  · ring
  · linear_combination -N 0 1 * hpf
  · linear_combination N 1 2 * hpf
  · linear_combination N 0 2 * hpf
  · linear_combination N 0 1 * hpf
  · ring

private theorem exists_not_mem_range_fin_four (f : Fin 3 → Fin 4) :
    ∃ i₀ : Fin 4, i₀ ∉ Set.range f := by
  by_contra h
  push Not at h
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_surjective f fun i ↦ h i
  simp at hcard

private lemma fin_four_eq_succAbove_comp {r : Fin 3 → Fin 4} {i₀ : Fin 4}
    (hi₀ : i₀ ∉ Set.range r) : ∃ σ : Fin 3 → Fin 3, r = i₀.succAbove ∘ σ := by
  refine ⟨fun k ↦ ⟨(r k : ℕ) - if i₀ < r k then 1 else 0, by
    have hlt : (r k : ℕ) < 4 := (r k).isLt
    have hne : (r k : ℕ) ≠ (i₀ : ℕ) := Fin.val_ne_of_ne fun h' ↦ hi₀ ⟨k, h'⟩
    split_ifs with h
    · have : (i₀ : ℕ) < (r k : ℕ) := h
      omega
    · have : (r k : ℕ) ≤ (i₀ : ℕ) := not_lt.1 h
      have : (i₀ : ℕ) < 4 := i₀.isLt
      omega⟩, ?_⟩
  ext k
  have hne : r k ≠ i₀ := fun h ↦ hi₀ ⟨k, h⟩
  have hlt4 : (r k : ℕ) < 4 := (r k).isLt
  simp only [Function.comp_apply]
  by_cases h1 : i₀ < r k
  · have hi_lt : (i₀ : ℕ) < (r k : ℕ) := h1
    have hlt' : i₀ ≤ (⟨(r k : ℕ) - 1, by omega⟩ : Fin 3).castSucc := by
      change (i₀ : ℕ) ≤ (r k : ℕ) - 1; omega
    have hsub : (⟨(r k : ℕ) - if i₀ < r k then 1 else 0, by
        split_ifs; omega⟩ : Fin 3) = ⟨(r k : ℕ) - 1, by omega⟩ :=
      Fin.ext (by simp [h1])
    rw [hsub, Fin.succAbove_of_le_castSucc _ _ hlt']
    simp only [Fin.val_succ]
    omega
  · have hlt_nat : (r k : ℕ) < (i₀ : ℕ) :=
      lt_of_le_of_ne (not_lt.1 h1) (Fin.val_ne_of_ne hne)
    have hi4 : (i₀ : ℕ) < 4 := i₀.isLt
    have hlt' : (⟨(r k : ℕ), by omega⟩ : Fin 3).castSucc < i₀ := hlt_nat
    have hsub : (⟨(r k : ℕ) - if i₀ < r k then 1 else 0, by
        split_ifs; omega⟩ : Fin 3) = ⟨(r k : ℕ), by omega⟩ :=
      Fin.ext (by simp [h1])
    rw [hsub, Fin.succAbove_of_castSucc_lt _ _ hlt']
    rfl

/-- **Rank-`≤ 2` Pfaffian criterion**: for an alternating $4 \times 4$ matrix `N` over any field
`K`, `hN.pfaffian = 0` if and only if `N.rank ≤ 2`. -/
theorem IsAlternating.pfaffian_two_eq_zero_iff_rank_le_two {K : Type*} [Field K]
    {N : Matrix (Fin (2 * 2)) (Fin (2 * 2)) K} (hN : N.IsAlternating) :
    hN.pfaffian = 0 ↔ N.rank ≤ 2 := by
  refine ⟨fun hpf ↦ ?_, fun hrank ↦ ?_⟩
  · rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    by_cases hr : Function.Injective r
    · by_cases hc : Function.Injective c
      · obtain ⟨i₀, hi₀⟩ := exists_not_mem_range_fin_four r
        obtain ⟨j₀, hj₀⟩ := exists_not_mem_range_fin_four c
        obtain ⟨σ, hr_eq⟩ := fin_four_eq_succAbove_comp hi₀
        obtain ⟨τ, hc_eq⟩ := fin_four_eq_succAbove_comp hj₀
        let eσ := Equiv.ofBijective σ ((Finite.injective_iff_bijective).1
          (Function.Injective.of_comp
            (show Function.Injective (i₀.succAbove ∘ σ) from hr_eq ▸ hr)))
        let eτ := Equiv.ofBijective τ ((Finite.injective_iff_bijective).1
          (Function.Injective.of_comp
            (show Function.Injective (j₀.succAbove ∘ τ) from hc_eq ▸ hc)))
        have hsub : N.submatrix r c =
            ((N.submatrix i₀.succAbove j₀.succAbove).submatrix eσ id).submatrix id eτ := by
          ext a b
          change N (r a) (c b) = N (i₀.succAbove (σ a)) (j₀.succAbove (τ b))
          rw [congrFun hr_eq a, congrFun hc_eq b]
          rfl
        rw [hsub, Matrix.det_permute', Matrix.det_permute,
          det_submatrix_succAbove_eq_zero_of_pfaffian_two_eq_zero hN hpf i₀ j₀]
        simp
      · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hc
        exact Matrix.det_zero_of_column_eq hne fun i ↦ by
          change N (r i) (c a) = N (r i) (c b); rw [hab]
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hr
      exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by
        change N (r a) (c j) = N (r b) (c j); rw [hab])
  · by_contra hpf
    have hdet : N.det ≠ 0 := by
      rw [← hN.pfaffian_sq_eq_det]
      exact pow_ne_zero 2 hpf
    have hrank4 : N.rank = 4 := by
      simpa using Matrix.rank_of_isUnit N
        ((Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hdet))
    omega

end Matrix

namespace InformationTheory

open TauCeti

section Ideals

/-- The **generic alternating/skew-symmetric `s × s` matrix** over
`MvPolynomial (FinStrictUpper s) R`. -/
def genericSkewMatrix (R : Type*) [CommRing R] (s : ℕ) :
    Matrix (Fin s) (Fin s) (MvPolynomial (FinStrictUpper s) R) :=
  Matrix.ofStrictUpper MvPolynomial.X

/-- `genericSkewMatrix R s` is alternating. -/
theorem isAlternating_genericSkewMatrix (R : Type*) [CommRing R] (s : ℕ) :
    (genericSkewMatrix R s).IsAlternating :=
  Matrix.isAlternating_ofStrictUpper MvPolynomial.X

/-- Evaluating `genericSkewMatrix R s` at `coordsOfSkew M` recovers any alternating matrix `M`. -/
@[simp]
theorem map_aeval_genericSkewMatrix {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {s : ℕ} {M : Matrix (Fin s) (Fin s) K} (hM : M.IsAlternating) :
    (genericSkewMatrix R s).map (MvPolynomial.aeval (coordsOfSkew M)) = M := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [genericSkewMatrix, Matrix.ofStrictUpper_apply, hij]
  · simp [genericSkewMatrix, hM.diag_eq_zero i]
  · simp [genericSkewMatrix, Matrix.ofStrictUpper_apply, not_lt.mpr hji.le, hji, hM.apply_symm j i]

/-- The **rank-2 Pfaffian ideal** `pfaffian2Ideal R s` ($\mathcal{P}_2(\mathbf{M})$), generated by
the $4 \times 4$ principal Pfaffians of `genericSkewMatrix R s`. -/
def pfaffian2Ideal (R : Type*) [CommRing R] (s : ℕ) :
    Ideal (MvPolynomial (FinStrictUpper s) R) :=
  Ideal.span (Set.range fun f : Fin (2 * 2) ↪o Fin s ↦
    ((isAlternating_genericSkewMatrix R s).submatrix f).pfaffian)

/-- Defining equation for `pfaffian2Ideal`. -/
theorem pfaffian2Ideal_def (R : Type*) [CommRing R] (s : ℕ) :
    pfaffian2Ideal R s = Ideal.span (Set.range fun f : Fin (2 * 2) ↪o Fin s ↦
      ((isAlternating_genericSkewMatrix R s).submatrix f).pfaffian) := (rfl)

private lemma aeval_submatrix_pfaffian {F K : Type*} [Field F] [Field K] [Algebra F K]
    {s : ℕ} (x : FinStrictUpper s → K) (f : Fin (2 * 2) ↪o Fin s) :
    MvPolynomial.aeval x (((isAlternating_genericSkewMatrix F s).submatrix f).pfaffian) =
      ((Matrix.isAlternating_ofStrictUpper x).submatrix f).pfaffian := by
  have hsub : ((genericSkewMatrix F s).submatrix f f).map (MvPolynomial.aeval x) =
      (Matrix.ofStrictUpper x).submatrix f f := by
    ext a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [genericSkewMatrix, Matrix.ofStrictUpper_apply, f.strictMono hab]
    · simp [genericSkewMatrix]
    · simp [genericSkewMatrix, Matrix.ofStrictUpper_apply,
        not_lt.mpr (f.strictMono hba).le, f.strictMono hba]
  rw [((isAlternating_genericSkewMatrix F s).submatrix f).pfaffian_two,
    ((Matrix.isAlternating_ofStrictUpper x).submatrix f).pfaffian_two]
  simp only [map_add, map_sub, map_mul]
  have hentry : ∀ a b : Fin (2 * 2),
      MvPolynomial.aeval x (((genericSkewMatrix F s).submatrix f f) a b) =
        ((Matrix.ofStrictUpper x).submatrix f f) a b :=
    fun a b ↦ congrFun (congrFun hsub a) b
  simp only [hentry]

/-- A coordinate vector `x : FinStrictUpper s → K` lies in the zero locus of `pfaffian2Ideal F s`
if and only if every $4 \times 4$ principal submatrix of `Matrix.ofStrictUpper x` has vanishing
Pfaffian (equivalently, rank at most `2`). -/
theorem mem_zeroLocus_pfaffian2Ideal_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {s : ℕ} {x : FinStrictUpper s → K} :
    x ∈ MvPolynomial.zeroLocus K (pfaffian2Ideal F s) ↔
      ∀ f : Fin (2 * 2) ↪o Fin s,
        ((Matrix.isAlternating_ofStrictUpper x).submatrix f).pfaffian = 0 := by
  rw [pfaffian2Ideal_def, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hx f
    rw [← aeval_submatrix_pfaffian (F := F) x f]
    exact hx _ (Ideal.subset_span ⟨f, rfl⟩)
  · intro hx p hp
    induction hp using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨f, rfl⟩
      rw [aeval_submatrix_pfaffian]
      exact hx f
    | zero => simp
    | add p q _ _ hp hq => simp [hp, hq]
    | smul a p _ hp => simp [hp]

/-- Ideal of homogeneous linear polynomials in `MvPolynomial σ F` vanishing identically on a
linear subspace `W ≤ σ → F`. -/
def linearSubspaceIdeal {F σ : Type*} [Field F] [Fintype σ] (W : Submodule F (σ → F)) :
    Ideal (MvPolynomial σ F) :=
  Ideal.span {f : MvPolynomial σ F |
    ∃ a : σ → F, (∀ w ∈ W, a ⬝ᵥ w = 0) ∧ f = ∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s}

/-- Defining equation for `linearSubspaceIdeal`. -/
theorem linearSubspaceIdeal_def {F σ : Type*} [Field F] [Fintype σ] (W : Submodule F (σ → F)) :
    linearSubspaceIdeal W = Ideal.span {f : MvPolynomial σ F |
      ∃ a : σ → F, (∀ w ∈ W, a ⬝ᵥ w = 0) ∧ f = ∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s} :=
  (rfl)

/-- Over any field extension `K / F`, the zero locus of `linearSubspaceIdeal W` in `σ → K` is the
`K`-linear span `LinearCode.extendScalars K W`. -/
theorem mem_zeroLocus_linearSubspaceIdeal_iff {F K σ : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype σ] {W : Submodule F (σ → F)} {x : σ → K} :
    x ∈ MvPolynomial.zeroLocus K (linearSubspaceIdeal W) ↔
      x ∈ LinearCode.extendScalars K W := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hxW
    have hnot : ¬ ((LinearCode.extendScalars K W).euclideanDual ≤
        (Submodule.span K {x}).euclideanDual) := by
      intro hsub
      have hxx : x ∈ (Submodule.span K {x}).euclideanDual.euclideanDual := by
        rw [Submodule.euclideanDual_euclideanDual]
        exact Submodule.subset_span (Set.mem_singleton x)
      have hxx' : x ∈ (LinearCode.extendScalars K W).euclideanDual.euclideanDual :=
        Submodule.euclideanDual_antitone hsub hxx
      rw [Submodule.euclideanDual_euclideanDual] at hxx'
      exact hxW hxx'
    rw [not_le_iff_exists_mem_notMem] at hnot
    obtain ⟨y, hyW, hyx⟩ := hnot
    rw [Submodule.mem_euclideanDual_span] at hyx
    push Not at hyx
    obtain ⟨z, hz, hxy⟩ := hyx
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [← LinearCode.extendScalars_euclideanDual, LinearCode.extendScalars_def] at hyW
    have hex : ∃ a ∈ W.euclideanDual, LinearCode.embedCodeword F K σ a ⬝ᵥ z ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : z ⬝ᵥ y = 0 := by
        have hdot : ∀ u ∈ Submodule.span K (⇑(LinearCode.embedCodeword F K σ) '' ↑W.euclideanDual),
            z ⬝ᵥ u = 0 := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem w hw =>
            rcases hw with ⟨a, ha, rfl⟩
            simpa [dotProduct_comm] using hall a ha
          | zero => simp
          | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
          | smul r u _ hu => rw [dotProduct_smul, hu, smul_zero]
        exact hdot y hyW
      exact hxy (by simpa [dotProduct_comm] using hzero)
    obtain ⟨a, ha, hax⟩ := hex
    let f : MvPolynomial σ F := ∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s
    have hf_mem : f ∈ linearSubspaceIdeal W := by
      rw [linearSubspaceIdeal_def]
      exact Ideal.subset_span ⟨a, fun w hw ↦ by
        rw [dotProduct_comm]
        exact Submodule.mem_euclideanDual.1 ha w hw, rfl⟩
    have haeval0 : MvPolynomial.aeval z f = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.1 hx) f hf_mem
    have haeval_eq : MvPolynomial.aeval z f = LinearCode.embedCodeword F K σ a ⬝ᵥ z := by
      simp [f, dotProduct, LinearCode.embedCodeword_apply]
    exact hax (haeval_eq ▸ haeval0)
  · rw [linearSubspaceIdeal_def, MvPolynomial.mem_zeroLocus_iff]
    rintro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨a, ha, rfl⟩
      have haeval_eq :
          MvPolynomial.aeval x (∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s) =
            LinearCode.embedCodeword F K σ a ⬝ᵥ x := by
        simp [dotProduct, LinearCode.embedCodeword_apply]
      rw [haeval_eq]
      rw [LinearCode.extendScalars_def] at hx
      have hdot : ∀ u ∈ Submodule.span K (⇑(LinearCode.embedCodeword F K σ) '' ↑W),
          LinearCode.embedCodeword F K σ a ⬝ᵥ u = 0 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨w, hw, rfl⟩
          rw [LinearCode.embedCodeword_dotProduct, ha w hw, map_zero]
        | zero => simp
        | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
        | smul r u _ hu => rw [dotProduct_smul, hu, smul_zero]
      exact hdot x hx
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul p g _ h => simp [h]

/-- Existence of `t = Fintype.card σ - Module.finrank F W` linearly independent homogeneous linear
polynomials spanning `linearSubspaceIdeal W`. -/
theorem exists_linearIndependent_span_linearSubspaceIdeal {F σ : Type*} [Field F] [Fintype σ]
    (W : Submodule F (σ → F)) :
    ∃ L : Fin (Fintype.card σ - Module.finrank F W) → MvPolynomial σ F,
      LinearIndependent F L ∧
      (∀ i, ∃ a : σ → F, L i = ∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s) ∧
      linearSubspaceIdeal W = Ideal.span (Set.range L) := by
  classical
  have hdim : Module.finrank F W.euclideanDual = Fintype.card σ - Module.finrank F W := by
    have h := Submodule.finrank_add_finrank_euclideanDual W
    omega
  let b := Module.finBasisOfFinrankEq F W.euclideanDual hdim
  let linForm : (σ → F) →ₗ[F] MvPolynomial σ F :=
    { toFun := fun a ↦ ∑ s : σ, MvPolynomial.C (a s) * MvPolynomial.X s
      map_add' := fun a₁ a₂ ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
          MvPolynomial.C_eq_algebraMap, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hlinForm_inj : Function.Injective linForm := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    ext s
    have hcoeff := congrArg (fun p : MvPolynomial σ F ↦ p.coeff (Finsupp.single s 1)) ha
    simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro t _ hts
      have hne : Finsupp.single s (1 : ℕ) ≠ Finsupp.single t (1 : ℕ) := fun h ↦
        hts.symm ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h)
      simp [hne]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  let L : Fin (Fintype.card σ - Module.finrank F W) → MvPolynomial σ F :=
    fun i ↦ linForm (b i : σ → F)
  refine ⟨L, ?_, fun i ↦ ⟨(b i : σ → F), rfl⟩, ?_⟩
  · have hli_b : LinearIndependent F (fun i ↦ (b i : σ → F)) :=
      b.linearIndependent.map' W.euclideanDual.subtype
        (LinearMap.ker_eq_bot.2 W.euclideanDual.injective_subtype)
    exact hli_b.map' linForm (LinearMap.ker_eq_bot.2 hlinForm_inj)
  · rw [linearSubspaceIdeal_def]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      have haW : a ∈ W.euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro w hw
        rw [dotProduct_comm]
        exact ha w hw
      have hsum : linForm a = ∑ i, MvPolynomial.C (b.repr ⟨a, haW⟩ i) * L i := by
        have hrepr : a = ∑ i, b.repr ⟨a, haW⟩ i • (b i : σ → F) := by
          have h0 : (∑ i, b.repr ⟨a, haW⟩ i • (b i : W.euclideanDual)) = ⟨a, haW⟩ :=
            b.sum_repr ⟨a, haW⟩
          have h1 : (∑ i, b.repr ⟨a, haW⟩ i • (b i : σ → F)) = a := by
            have := congrArg Subtype.val h0
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
          exact h1.symm
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.map_smul, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
      change linForm a ∈ Ideal.span (Set.range L)
      rw [hsum]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨(b i : σ → F), fun w hw ↦ by
        rw [dotProduct_comm]
        exact Submodule.mem_euclideanDual.1 (b i).property w hw, rfl⟩

/-- The coordinate subspace `quadraticRelMatrixCoordSubspace F v` inside `FinStrictUpper k → F`
whose alternating matrices `Matrix.ofStrictUpper x` belong to `quadraticRelMatrixCode F v`
(isomorphic to `quadraticRelMatrixCode F v` in characteristic `2`). -/
def quadraticRelMatrixCoordSubspace (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) : Submodule F (FinStrictUpper k → F) :=
  (quadraticRelMatrixCode F v).comap (ofStrictUpperLinearMap F k)

/-- Defining equation for `quadraticRelMatrixCoordSubspace`. -/
theorem quadraticRelMatrixCoordSubspace_def (F : Type*) [Field F] {ι : Type*}
    {k : ℕ} (v : Fin k → ι → F) :
    quadraticRelMatrixCoordSubspace F v =
      (quadraticRelMatrixCode F v).comap (ofStrictUpperLinearMap F k) := (rfl)

/-- Membership in `quadraticRelMatrixCoordSubspace F v`. -/
@[simp, grind =]
theorem mem_quadraticRelMatrixCoordSubspace_iff (F : Type*) [Field F]
    {ι : Type*} {k : ℕ} {v : Fin k → ι → F} {x : FinStrictUpper k → F} :
    x ∈ quadraticRelMatrixCoordSubspace F v ↔
      Matrix.ofStrictUpper x ∈ quadraticRelMatrixCode F v :=
  Submodule.mem_comap

/-- In characteristic `2`, `ofStrictUpperLinearMap F k` restricts to a linear isomorphism between
`quadraticRelMatrixCoordSubspace F v` and `quadraticRelMatrixCode F v`. -/
theorem finrank_quadraticRelMatrixCoordSubspace (F : Type*) [Field F] [CharP F 2]
    {ι : Type*} {k : ℕ} (v : Fin k → ι → F) :
    Module.finrank F (quadraticRelMatrixCoordSubspace F v) =
      Module.finrank F (quadraticRelMatrixCode F v) := by
  let f : quadraticRelMatrixCoordSubspace F v →ₗ[F] quadraticRelMatrixCode F v :=
    (ofStrictUpperLinearMap F k).restrict
      fun _ hx ↦ mem_quadraticRelMatrixCoordSubspace_iff F |>.1 hx
  have hf_inj : Function.Injective f := by
    intro ⟨x₁, _⟩ ⟨x₂, _⟩ h
    have hval : Matrix.ofStrictUpper x₁ = Matrix.ofStrictUpper x₂ := congrArg Subtype.val h
    have h1 := congrArg coordsOfSkew hval
    rw [coordsOfSkew_ofStrictUpper, coordsOfSkew_ofStrictUpper] at h1
    exact Subtype.ext h1
  have hf_surj : Function.Surjective f := by
    rintro ⟨M, hM⟩
    have hAlt := isAlternating_of_mem_quadraticRelMatrixCode F hM
    refine ⟨⟨coordsOfSkew M, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_quadraticRelMatrixCoordSubspace_iff, ofStrictUpper_coordsOfSkew hAlt]
      exact hM
    · exact ofStrictUpper_coordsOfSkew hAlt
  exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq

/-- The **augmented rank-2 Pfaffian ideal** `pfaffian2PlusIdeal F v` ($\mathcal{P}_2^+(\mathbf{M})$)
associated with `v : Fin k → ι → F` over a field `F`. -/
def pfaffian2PlusIdeal (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) : Ideal (MvPolynomial (FinStrictUpper k) F) :=
  pfaffian2Ideal F k ⊔ linearSubspaceIdeal (quadraticRelMatrixCoordSubspace F v)

/-- Defining equation for `pfaffian2PlusIdeal`. -/
theorem pfaffian2PlusIdeal_def (F : Type*) [Field F] {ι : Type*} {k : ℕ}
    (v : Fin k → ι → F) :
    pfaffian2PlusIdeal F v =
      pfaffian2Ideal F k ⊔ linearSubspaceIdeal (quadraticRelMatrixCoordSubspace F v) := (rfl)

/-- Over any field extension `K / F`, `x : FinStrictUpper k → K` lies in the zero locus of
`pfaffian2PlusIdeal F v` iff `x ∈ LinearCode.extendScalars K (quadraticRelMatrixCoordSubspace F v)`
and every $4 \times 4$ principal submatrix of `Matrix.ofStrictUpper x` has vanishing Pfaffian. -/
theorem mem_zeroLocus_pfaffian2PlusIdeal_iff {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] {k : ℕ} {v : Fin k → ι → F} {x : FinStrictUpper k → K} :
    x ∈ MvPolynomial.zeroLocus K (pfaffian2PlusIdeal F v) ↔
      x ∈ LinearCode.extendScalars K (quadraticRelMatrixCoordSubspace F v) ∧
        ∀ f : Fin (2 * 2) ↪o Fin k,
          ((Matrix.isAlternating_ofStrictUpper x).submatrix f).pfaffian = 0 := by
  rw [pfaffian2PlusIdeal_def]
  have hsup :
      MvPolynomial.zeroLocus K
          (pfaffian2Ideal F k ⊔ linearSubspaceIdeal (quadraticRelMatrixCoordSubspace F v)) =
        MvPolynomial.zeroLocus K (pfaffian2Ideal F k) ∩
          MvPolynomial.zeroLocus K (linearSubspaceIdeal (quadraticRelMatrixCoordSubspace F v)) := by
    ext y
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_inter_iff, Submodule.mem_sup]
    constructor
    · intro hy
      exact ⟨fun p hp ↦ hy p ⟨p, hp, 0, Submodule.zero_mem _, add_zero p⟩,
        fun q hq ↦ hy q ⟨0, Submodule.zero_mem _, q, hq, zero_add q⟩⟩
    · rintro ⟨h1, h2⟩ r ⟨p, hp, q, hq, rfl⟩
      rw [map_add, h1 p hp, h2 q hq, add_zero]
  rw [hsup, Set.mem_inter_iff, mem_zeroLocus_linearSubspaceIdeal_iff,
    mem_zeroLocus_pfaffian2Ideal_iff, and_comm]

/-- For any alternating `s × s` matrix `M` of rank at most `2`, every $4 \times 4$ principal
submatrix of `M` has vanishing Pfaffian. -/
theorem forall_pfaffian_submatrix_eq_zero_of_rank_le_two {K : Type*} [Field K] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) K} (hM : M.IsAlternating)
    (hrank : M.rank ≤ 2) (f : Fin (2 * 2) ↪o Fin s) :
    (hM.submatrix f).pfaffian = 0 := by
  refine ((hM.submatrix f).pfaffian_two_eq_zero_iff_rank_le_two).2 ?_
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hrank ⊢
  intro r c
  simpa [Matrix.submatrix_submatrix] using
    hrank (r.trans f.toEmbedding) (c.trans f.toEmbedding)

end Ideals

/-! ### Concrete non-vacuity witness on a Reed–Solomon code over GF(5) -/

section RSWitness

local instance instFactPrimeFiveQuadraticRelationships : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete non-vacuity witness: for the standard Vandermonde basis `v` of the `[5, 4]_5`
Reed–Solomon evaluation code over `ZMod 5`, the matrix code of quadratic relationships has
dimension `choose 5 2 - 5 = 5`. -/
theorem finrank_quadraticRelMatrixCode_rs_witness :
    let α : Fin 5 → ZMod 5 := fun i ↦ (i : ZMod 5)
    let v : Fin 4 → Fin 5 → ZMod 5 := (grsVandermonde α 1 4).row
    Module.finrank (ZMod 5) (quadraticRelMatrixCode (ZMod 5) v) = 5 := by
  intro α v
  have hα : Function.Injective α := fun i j h ↦ by
    exact Fin.ext (congrArg ZMod.val h)
  have hli : LinearIndependent (ZMod 5) v :=
    linearIndependent_row_grsVandermonde hα 1 (by decide)
  have hspan : Submodule.span (ZMod 5) (Set.range v) = reedSolomonCode α 4 := by
    rw [← Matrix.generatedBy_eq_span_rows, generatedBy_grsVandermonde, reedSolomonCode_def]
  have hsq : LinearCode.schurSquare (reedSolomonCode α 4) = ⊤ := by
    refine top_unique fun x hx ↦ ?_
    have hx5 : x ∈ reedSolomonCode α 5 := by
      rw [reedSolomonCode_eq_top_of_card_le hα (by decide)]; exact hx
    obtain ⟨f, hf, hfx⟩ := mem_reedSolomonCode.1 hx5
    rw [Polynomial.mem_degreeLT] at hf
    have hx_eq : x = ∑ k ∈ Finset.range 5, f.coeff k • (fun i : Fin 5 ↦ α i ^ k) := by
      ext i
      by_cases hf0 : f = 0
      · subst hf0; simp [← hfx i]
      · rw [← hfx i,
          Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf) _,
          Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, mul_comm]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    have hpow_mem : ∀ j < 4, (fun i : Fin 5 ↦ α i ^ j) ∈ reedSolomonCode α 4 := fun j hj ↦
      mem_reedSolomonCode.2 ⟨Polynomial.X ^ j, Polynomial.mem_degreeLT.2
        (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.2 hj), fun i ↦ by simp⟩
    have hk5 : k < 5 := Finset.mem_range.1 hk
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk5) with hk4 | rfl
    · have heq : (fun i : Fin 5 ↦ α i ^ k) =
          (fun i : Fin 5 ↦ α i ^ 0) * (fun i : Fin 5 ↦ α i ^ k) := by ext i; simp
      rw [heq, LinearCode.schurSquare_def]
      exact LinearCode.mul_mem_schurMul (hpow_mem 0 (by decide)) (hpow_mem k hk4)
    · have heq : (fun i : Fin 5 ↦ α i ^ 4) =
          (fun i : Fin 5 ↦ α i ^ 2) * (fun i : Fin 5 ↦ α i ^ 2) := by
        ext i; simp [show α i ^ 4 = α i ^ 2 * α i ^ 2 by ring]
      rw [heq]
      exact LinearCode.mul_self_mem_schurSquare (hpow_mem 2 (by decide))
  rw [finrank_quadraticRelMatrixCode (ZMod 5) hli, hspan, hsq, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  decide

end RSWitness

end InformationTheory

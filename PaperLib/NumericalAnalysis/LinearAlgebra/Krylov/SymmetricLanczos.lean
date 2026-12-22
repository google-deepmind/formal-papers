module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Symmetric Lanczos Tridiagonalization and Planar Reflections

This module develops two reusable Euclidean linear-algebra foundations for symmetric Krylov
solvers (such as MINRES, SYMMLQ, and MINARES) in `namespace Matrix`:

1. **Planar symmetric Householder reflections (`Matrix.symReflect`) and constructive annihilation
   parameters (`Matrix.symOrthoRadius`, `Matrix.symOrthoCos`, `Matrix.symOrthoSin`)**:
   real symmetric involutory reflections agreeing with the identity outside a $2 \times 2$
   principal block $\begin{bmatrix} c & s \\ s & -c \end{bmatrix}$ ($\det = -1$), together with
   unitary group membership, Euclidean norm preservation, coordinatewise vector/matrix action
   formulas, and constructive annihilation parameters $(c, s, r)$ satisfying $c^2 + s^2 = 1$,
   $c a + s b = r = \sqrt{a^2 + b^2}$, and $s a - c b = 0$.
2. **Constructive symmetric Lanczos tridiagonalization (`Matrix.LanczosState`,
   `Matrix.lanczosInit`, `Matrix.lanczosStep`, `Matrix.lanczosIter`, `Matrix.lanczosV`,
   `Matrix.lanczosAlpha`, `Matrix.lanczosBeta`, `Matrix.lanczosBasis`, `Matrix.lanczosTridiag`,
   `Matrix.lanczosRectTridiag`, `Matrix.lanczosGrade`)**:
   explicit three-term recurrence for real symmetric matrices $A \in M_{I \times I}(\mathbb{R})$
   starting from $b \in \ell^2(I, \mathbb{R}) \setminus \{0\}$, exact-arithmetic orthonormality
   and Krylov-subspace span before breakdown, finite termination at the Lanczos grade
   $1 \le \ell \le |I|$, rectangular and square Lanczos relations, bridges to
   `Matrix.IsBiLanczosDecomp` and `Matrix.IsRectArnoldi`, full column rank of the rectangular
   tridiagonal matrices, rank dichotomy $\mathrm{rank}(T_\ell) \in \{\ell, \ell - 1\}$,
   consistency equivalence $\mathrm{IsUnit}(T_\ell) \iff b \in \mathrm{range}(A)$, and concrete
   `Fin 3` consistent and inconsistent witnesses.

## Main declarations

- `Matrix.symReflect`, `Matrix.isSymm_symReflect`, `Matrix.symReflect_mul_self`,
  `Matrix.symReflect_mem_unitaryGroup`, `Matrix.det_symReflect`,
  `Matrix.norm_symReflect_toEuclideanLin`.
- `Matrix.symOrthoRadius`, `Matrix.symOrthoCos`, `Matrix.symOrthoSin`,
  `Matrix.symOrthoCos_sq_add_symOrthoSin_sq`, `Matrix.symOrthoCos_mul_add_symOrthoSin_mul`,
  `Matrix.symOrthoSin_mul_sub_symOrthoCos_mul`.
- `Matrix.LanczosState`, `Matrix.lanczosInit`, `Matrix.lanczosStepQ`, `Matrix.lanczosStepAlpha`,
  `Matrix.lanczosStepW`, `Matrix.lanczosStep`, `Matrix.lanczosIter`, `Matrix.lanczosV`,
  `Matrix.lanczosBeta`, `Matrix.lanczosAlpha`, `Matrix.lanczosBasis`, `Matrix.lanczosTridiag`,
  `Matrix.lanczosRectTridiag`, `Matrix.lanczosGrade`.
- `Matrix.lanczosV_norm_eq_one`, `Matrix.lanczosV_inner_eq_zero`,
  `Matrix.span_lanczosV_eq_krylovSubspace`, `Matrix.toEuclideanLin_lanczosV`,
  `Matrix.exists_lanczosBeta_eq_zero`, `Matrix.lanczosGrade_pos`, `Matrix.lanczosGrade_le_card`,
  `Matrix.lanczosBeta_pos_of_lt_grade`, `Matrix.lanczosBeta_grade`.
- `Matrix.lanczosV_orthonormal`, `Matrix.isUnitaryCols_lanczosBasis`,
  `Matrix.norm_lanczosBasis_toEuclideanLin`, `Matrix.mul_lanczosBasis_eq_rect`,
  `Matrix.isBiLanczosDecomp_lanczosBasis`, `Matrix.isRectArnoldi_lanczosBasis`,
  `Matrix.mul_lanczosBasis_grade`, `Matrix.range_lanczosBasis_toEuclideanLin`,
  `Matrix.krylovSubspace_lanczosGrade_eq_krylovSubmodule`,
  `Matrix.toEuclideanLin_b_eq_lanczosBasis`.
- `Matrix.lanczosRectTridiag_mulVec_injective`, `Matrix.rank_lanczosRectTridiag`,
  `Matrix.rank_lanczosTridiag_grade_ge`, `Matrix.rank_lanczosTridiag_grade_eq`,
  `Matrix.lanczosTridiag_grade_mulVec_eq_zero_first_ne_zero`,
  `Matrix.isUnit_lanczosTridiag_grade_iff_mem_range`,
  `Matrix.isUnit_lanczosTridiag_grade_iff_exists_eq`,
  `Matrix.exists_lanczos_consistent_and_inconsistent_fin_three`.

## References

* Alexis Montoison, Dominique Orban, Michael A. Saunders, *MinAres: An Iterative Solver for
  Symmetric Linear Systems*, arXiv:2310.01757 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### 1. Planar Symmetric Householder Reflections and Constructive Annihilation Parameters -/

section SymReflectDef
variable {I : Type*} [DecidableEq I]

/-- Planar symmetric Householder reflection `Q(p, q, c, s) ∈ M_{I × I}(ℝ)`, agreeing with `1`
outside `{p, q}` and having `{p, q}` principal block `[[c, s], [s, -c]]` when `p ≠ q`. -/
def symReflect (p q : I) (c s : ℝ) : Matrix I I ℝ :=
  of fun i j ↦
    if i = p then if j = p then c else if j = q then s else 0
    else if i = q then if j = p then s else if j = q then -c else 0
    else if i = j then 1 else 0

/-- Definitional expansion of `Matrix.symReflect`. -/
theorem symReflect_def (p q : I) (c s : ℝ) :
    symReflect p q c s = of fun i j ↦
      if i = p then if j = p then c else if j = q then s else 0
      else if i = q then if j = p then s else if j = q then -c else 0
      else if i = j then 1 else 0 := rfl

@[simp, grind =] theorem symReflect_apply_pp (p q : I) (c s : ℝ) :
    symReflect p q c s p p = c := by simp [symReflect]

@[simp, grind =] theorem symReflect_apply_pq {p q : I} (hpq : p ≠ q) (c s : ℝ) :
    symReflect p q c s p q = s := by simp [symReflect, hpq.symm]

@[simp, grind =] theorem symReflect_apply_qp {p q : I} (hpq : p ≠ q) (c s : ℝ) :
    symReflect p q c s q p = s := by simp [symReflect, hpq.symm]

@[simp, grind =] theorem symReflect_apply_qq {p q : I} (hpq : p ≠ q) (c s : ℝ) :
    symReflect p q c s q q = -c := by simp [symReflect, hpq.symm]

@[simp, grind =] theorem symReflect_apply_of_ne_row {p q i : I} (hip : i ≠ p) (hiq : i ≠ q)
    (c s : ℝ) (j : I) : symReflect p q c s i j = if i = j then 1 else 0 := by
  simp [symReflect, hip, hiq]

@[simp, grind =] theorem symReflect_apply_of_ne_col {p q j : I} (hjp : j ≠ p) (hjq : j ≠ q)
    (c s : ℝ) (i : I) : symReflect p q c s i j = if i = j then 1 else 0 := by
  by_cases hip : i = p
  · subst hip; simp [symReflect, hjp, hjq, hjp.symm]
  · by_cases hiq : i = q
    · subst hiq; simp [symReflect, hip, hjp, hjq, hjq.symm]
    · simp [symReflect, hip, hiq]

/-- For `p ≠ q`, the planar symmetric reflection `Matrix.symReflect p q c s` is symmetric. -/
theorem isSymm_symReflect {p q : I} (hpq : p ≠ q) (c s : ℝ) : (symReflect p q c s).IsSymm := by
  ext i j; rw [transpose_apply]
  by_cases hip : i = p
  · by_cases hjp : j = p
    · simp [hip, hjp]
    · by_cases hjq : j = q
      · simp [hip, hjq, hpq]
      · simp [hip, hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · by_cases hjp : j = p
      · simp [hiq, hjp, hpq]
      · by_cases hjq : j = q
        · simp [hiq, hjq, hpq]
        · simp [hiq, hjp, hjq, Ne.symm hjq]
    · simp [hip, hiq, eq_comm]
end SymReflectDef

section SymReflectAction
variable {I : Type*} [Fintype I]

private lemma sum_pair_support {α : Type*} [AddCommMonoid α] {p q : I}
    (hpq : p ≠ q) (f : I → α) (hf : ∀ j : I, j ≠ p → j ≠ q → f j = 0) :
    ∑ j : I, f j = f p + f q := by
  classical
  have hsub : ∑ j : I, f j = ∑ j ∈ ({p, q} : Finset I), f j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hf j hj.1 hj.2).symm
  rw [hsub, Finset.sum_pair hpq]

variable [DecidableEq I]

@[simp, grind =] theorem symReflect_mulVec_apply_p {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (v : I → ℝ) : (symReflect p q c s *ᵥ v) p = c * v p + s * v q := by
  rw [mulVec, dotProduct, sum_pair_support hpq]
  · simp [hpq]
  · intro j hjp hjq; simp [hjp, hjq, hjp.symm]

@[simp, grind =] theorem symReflect_mulVec_apply_q {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (v : I → ℝ) : (symReflect p q c s *ᵥ v) q = s * v p - c * v q := by
  rw [mulVec, dotProduct, sum_pair_support hpq]
  · simp [hpq]; ring
  · intro j hjp hjq; simp [hjp, hjq, hjq.symm]

@[simp, grind =] theorem symReflect_mulVec_apply_of_ne {p q i : I} (hip : i ≠ p) (hiq : i ≠ q)
    (c s : ℝ) (v : I → ℝ) : (symReflect p q c s *ᵥ v) i = v i := by
  simp [mulVec, dotProduct, hip, hiq]

@[simp, grind =] theorem symReflect_mul_apply_p {J : Type*} {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (M : Matrix I J ℝ) (j : J) : (symReflect p q c s * M) p j = c * M p j + s * M q j := by
  rw [Matrix.mul_apply, sum_pair_support hpq]
  · simp [hpq]
  · intro k hkp hkq; simp [hkp, hkq, hkp.symm]

@[simp, grind =] theorem symReflect_mul_apply_q {J : Type*} {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (M : Matrix I J ℝ) (j : J) : (symReflect p q c s * M) q j = s * M p j - c * M q j := by
  rw [Matrix.mul_apply, sum_pair_support hpq]
  · simp [hpq]; ring
  · intro k hkp hkq; simp [hkp, hkq, hkq.symm]

@[simp, grind =] theorem symReflect_mul_apply_of_ne {J : Type*} {p q i : I} (hip : i ≠ p)
    (hiq : i ≠ q) (c s : ℝ) (M : Matrix I J ℝ) (j : J) :
    (symReflect p q c s * M) i j = M i j := by simp [Matrix.mul_apply, hip, hiq]

@[simp, grind =] theorem mul_symReflect_apply_p {J : Type*} {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (M : Matrix J I ℝ) (i : J) : (M * symReflect p q c s) i p = M i p * c + M i q * s := by
  rw [Matrix.mul_apply, sum_pair_support hpq]
  · simp [hpq]
  · intro k hkp hkq; simp [hkp, hkq]

@[simp, grind =] theorem mul_symReflect_apply_q {J : Type*} {p q : I} (hpq : p ≠ q) (c s : ℝ)
    (M : Matrix J I ℝ) (i : J) : (M * symReflect p q c s) i q = M i p * s - M i q * c := by
  rw [Matrix.mul_apply, sum_pair_support hpq]
  · simp [hpq]; ring
  · intro k hkp hkq; simp [hkp, hkq]

@[simp, grind =] theorem mul_symReflect_apply_of_ne {J : Type*} {p q j : I} (hjp : j ≠ p)
    (hjq : j ≠ q) (c s : ℝ) (M : Matrix J I ℝ) (i : J) :
    (M * symReflect p q c s) i j = M i j := by simp [Matrix.mul_apply, hjp, hjq]

/-- Involutive identity: `symReflect p q c s * symReflect p q c s = 1` when `p ≠ q` and
`c ^ 2 + s ^ 2 = 1`. -/
theorem symReflect_mul_self {p q : I} (hpq : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    symReflect p q c s * symReflect p q c s = 1 := by
  ext i j
  by_cases hip : i = p
  · rw [hip, symReflect_mul_apply_p hpq]
    by_cases hjp : j = p
    · rw [hjp, symReflect_apply_pp, symReflect_apply_qp hpq, Matrix.one_apply_eq]; linarith
    · by_cases hjq : j = q
      · rw [hjq, symReflect_apply_pq hpq, symReflect_apply_qq hpq,
          Matrix.one_apply_ne hpq]; ring
      · simp [hjp, hjq, Ne.symm hjp, Ne.symm hjq, Matrix.one_apply_ne (Ne.symm hjp)]
  · by_cases hiq : i = q
    · rw [hiq, symReflect_mul_apply_q hpq]
      by_cases hjp : j = p
      · rw [hjp, symReflect_apply_pp, symReflect_apply_qp hpq,
          Matrix.one_apply_ne hpq.symm]; ring
      · by_cases hjq : j = q
        · rw [hjq, symReflect_apply_pq hpq, symReflect_apply_qq hpq, Matrix.one_apply_eq]; linarith
        · simp [hjp, hjq, Ne.symm hjp, Ne.symm hjq, Matrix.one_apply_ne (Ne.symm hjq)]
    · rw [symReflect_mul_apply_of_ne hip hiq, symReflect_apply_of_ne_row hip hiq, Matrix.one_apply]

/-- When `p ≠ q` and `c ^ 2 + s ^ 2 = 1`, `symReflect p q c s` belongs to `unitaryGroup I ℝ`. -/
theorem symReflect_mem_unitaryGroup {p q : I} (hpq : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    symReflect p q c s ∈ unitaryGroup I ℝ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    (isSymm_symReflect hpq c s).eq, symReflect_mul_self hpq hcs]

/-- Determinant of a planar symmetric reflection: `(symReflect p q c s).det = -1` when `p ≠ q`
and `c ^ 2 + s ^ 2 = 1`. -/
theorem det_symReflect {p q : I} (hpq : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (symReflect p q c s).det = -1 := by
  classical
  let e := (Equiv.sumCompl (fun i : I ↦ i = p ∨ i = q)).symm
  let e₂ : Fin 2 ≃ {i : I // i = p ∨ i = q} :=
    { toFun := fun k ↦ if k = 0 then ⟨p, Or.inl rfl⟩ else ⟨q, Or.inr rfl⟩
      invFun := fun x ↦ if x.val = p then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hpq.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hpq.symm] }
  let eFull := (Equiv.sumCongr e₂ (Equiv.refl _)).trans e.symm
  let B : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦
    if i = 0 then (if j = 0 then c else s) else (if j = 0 then s else -c)
  have hre : reindex eFull.symm eFull.symm (symReflect p q c s) = fromBlocks B 0 0 1 := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [eFull, e, e₂, B, symReflect, hpq.symm]
    · fin_cases i <;> simp [eFull, e, e₂, symReflect,
        show j.val ≠ p from fun h ↦ j.property (Or.inl h), show j.val ≠ q from fun h ↦ j.property
            (Or.inr h)]
    · fin_cases j <;> simp [eFull, e, e₂, symReflect,
        show i.val ≠ p from fun h ↦ i.property (Or.inl h), show i.val ≠ q from fun h ↦ i.property
            (Or.inr h)]
    · rw [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₂₂, Matrix.one_apply]
      simp [eFull, e, symReflect, Subtype.ext_iff,
        show i.val ≠ p from fun h ↦ i.property (Or.inl h), show i.val ≠ q from fun h ↦ i.property
            (Or.inr h)]
  rw [← det_reindex_self eFull.symm, hre, det_fromBlocks_zero₂₁, det_one, mul_one, det_fin_two]
  have hB : B 0 0 = c ∧ B 0 1 = s ∧ B 1 0 = s ∧ B 1 1 = -c := ⟨rfl, rfl, rfl, rfl⟩
  rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]; linarith

/-- Euclidean norm preservation: `‖(symReflect p q c s).toEuclideanLin v‖ = ‖v‖`. -/
theorem norm_symReflect_toEuclideanLin {p q : I} (hpq : p ≠ q) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (v : EuclideanSpace ℝ I) :
    ‖(symReflect p q c s).toEuclideanLin v‖ = ‖v‖ :=
  (IsUnitaryCols.of_mem_unitaryGroup (symReflect_mem_unitaryGroup hpq hcs)).norm_toEuclideanLin v
end SymReflectAction

section SymOrthoParams

/-- Constructive symmetric orthogonal reflection radius `r = √(a² + b²)`. -/
noncomputable def symOrthoRadius (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2)

/-- Definitional expansion of `Matrix.symOrthoRadius`. -/
theorem symOrthoRadius_def (a b : ℝ) : symOrthoRadius a b = Real.sqrt (a ^ 2 + b ^ 2) := rfl

/-- Constructive symmetric reflection cosine: `1` if `a = b = 0`, else `a / √(a² + b²)`. -/
noncomputable def symOrthoCos (a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then 1 else a / Real.sqrt (a ^ 2 + b ^ 2)

/-- Definitional expansion of `Matrix.symOrthoCos`. -/
theorem symOrthoCos_def (a b : ℝ) :
    symOrthoCos a b = if a = 0 ∧ b = 0 then 1 else a / Real.sqrt (a ^ 2 + b ^ 2) := rfl

/-- Constructive symmetric reflection sine: `0` if `a = b = 0`, else `b / √(a² + b²)`. -/
noncomputable def symOrthoSin (a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then 0 else b / Real.sqrt (a ^ 2 + b ^ 2)

/-- Definitional expansion of `Matrix.symOrthoSin`. -/
theorem symOrthoSin_def (a b : ℝ) :
    symOrthoSin a b = if a = 0 ∧ b = 0 then 0 else b / Real.sqrt (a ^ 2 + b ^ 2) := rfl

@[simp, grind =] theorem symOrthoRadius_zero_zero : symOrthoRadius 0 0 = 0 := by
  simp [symOrthoRadius]

@[simp, grind =] theorem symOrthoCos_zero_zero : symOrthoCos 0 0 = 1 := by simp [symOrthoCos]

@[simp, grind =] theorem symOrthoSin_zero_zero : symOrthoSin 0 0 = 0 := by simp [symOrthoSin]

/-- The reflection radius `symOrthoRadius a b` is nonnegative. -/
theorem symOrthoRadius_nonneg (a b : ℝ) : 0 ≤ symOrthoRadius a b := Real.sqrt_nonneg _

/-- When `a ≠ 0 ∨ b ≠ 0`, `symOrthoRadius a b` is strictly positive. -/
theorem symOrthoRadius_pos {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < symOrthoRadius a b := by
  rw [symOrthoRadius_def, Real.sqrt_pos]
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)

/-- When `a ≠ 0 ∨ b ≠ 0`, `symOrthoCos a b = a / √(a² + b²)`. -/
theorem symOrthoCos_eq_div {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    symOrthoCos a b = a / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hnot : ¬ (a = 0 ∧ b = 0) := by tauto
  simp [symOrthoCos, hnot]

/-- When `a ≠ 0 ∨ b ≠ 0`, `symOrthoSin a b = b / √(a² + b²)`. -/
theorem symOrthoSin_eq_div {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    symOrthoSin a b = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hnot : ¬ (a = 0 ∧ b = 0) := by tauto
  simp [symOrthoSin, hnot]

/-- Unconditional unit-circle normalization `symOrthoCos a b ^ 2 + symOrthoSin a b ^ 2 = 1`. -/
@[simp, grind =] theorem symOrthoCos_sq_add_symOrthoSin_sq (a b : ℝ) :
    symOrthoCos a b ^ 2 + symOrthoSin a b ^ 2 = 1 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; norm_num
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    simp only [symOrthoCos, symOrthoSin, hab, ↓reduceIte, div_pow, Real.sq_sqrt hpos.le]
    rw [← add_div, div_self hpos.ne']

/-- Compression identity `symOrthoCos a b * a + symOrthoSin a b * b = √(a² + b²)`. -/
@[simp, grind =] theorem symOrthoCos_mul_add_symOrthoSin_mul (a b : ℝ) :
    symOrthoCos a b * a + symOrthoSin a b * b = Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  · have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    have hr : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [symOrthoCos, symOrthoSin, hab, ↓reduceIte]
    calc a / Real.sqrt (a ^ 2 + b ^ 2) * a + b / Real.sqrt (a ^ 2 + b ^ 2) * b
        = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) := by ring
      _ = Real.sqrt (a ^ 2 + b ^ 2) ^ 2 / Real.sqrt (a ^ 2 + b ^ 2) := by
          rw [Real.sq_sqrt hpos.le]
      _ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [sq, mul_div_cancel_right₀ _ hr]

/-- Annihilation identity `symOrthoSin a b * a - symOrthoCos a b * b = 0`. -/
@[simp, grind =] theorem symOrthoSin_mul_sub_symOrthoCos_mul (a b : ℝ) :
    symOrthoSin a b * a - symOrthoCos a b * b = 0 := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  · simp only [symOrthoCos, symOrthoSin, hab, ↓reduceIte]; ring
end SymOrthoParams

/-! ### 2. Constructive Symmetric Lanczos Process and Matrix Objects -/

section LanczosDefs
variable {I : Type*}

/-- State of the constructive symmetric Lanczos iteration on `EuclideanSpace ℝ I`: previous basis
vector `vPrev`, current basis vector `vCurr`, and subdiagonal normalization scalar `beta`. -/
@[ext]
structure LanczosState (I : Type*) where
  /-- Previous Lanczos vector ($v_{k-1}$ in 1-based notation; `0` at step `0`). -/
  vPrev : EuclideanSpace ℝ I
  /-- Current Lanczos vector ($v_k$ in 1-based notation). -/
  vCurr : EuclideanSpace ℝ I
  /-- Normalization scalar ($\beta_k$ in 1-based notation; `‖b‖` at step `0`). -/
  beta : ℝ

variable [Fintype I]

/-- Initial Lanczos state `(0, ‖b‖⁻¹ • b, ‖b‖)` for a right-hand side `b`. -/
noncomputable def lanczosInit (b : EuclideanSpace ℝ I) : LanczosState I :=
  ⟨0, (‖b‖)⁻¹ • b, ‖b‖⟩

/-- Definitional expansion of `Matrix.lanczosInit`. -/
theorem lanczosInit_def (b : EuclideanSpace ℝ I) :
    lanczosInit b = ⟨0, (‖b‖)⁻¹ • b, ‖b‖⟩ := rfl

@[simp, grind =] theorem lanczosInit_vPrev (b : EuclideanSpace ℝ I) :
    (lanczosInit b).vPrev = 0 := rfl

@[simp, grind =] theorem lanczosInit_vCurr (b : EuclideanSpace ℝ I) :
    (lanczosInit b).vCurr = (‖b‖)⁻¹ • b := rfl

@[simp, grind =] theorem lanczosInit_beta (b : EuclideanSpace ℝ I) :
    (lanczosInit b).beta = ‖b‖ := rfl

variable [DecidableEq I]

/-- Intermediate Lanczos vector $q = A v_{\mathrm{curr}} - \beta v_{\mathrm{prev}}$. -/
noncomputable def lanczosStepQ (A : Matrix I I ℝ) (st : LanczosState I) : EuclideanSpace ℝ I :=
  A.toEuclideanLin st.vCurr - st.beta • st.vPrev

/-- Definitional expansion of `Matrix.lanczosStepQ`. -/
theorem lanczosStepQ_def (A : Matrix I I ℝ) (st : LanczosState I) :
    lanczosStepQ A st = A.toEuclideanLin st.vCurr - st.beta • st.vPrev := rfl

/-- Lanczos diagonal coefficient $\alpha = \langle v_{\mathrm{curr}}, q \rangle$. -/
noncomputable def lanczosStepAlpha (A : Matrix I I ℝ) (st : LanczosState I) : ℝ :=
  ⟪st.vCurr, lanczosStepQ A st⟫_ℝ

/-- Definitional expansion of `Matrix.lanczosStepAlpha`. -/
theorem lanczosStepAlpha_def (A : Matrix I I ℝ) (st : LanczosState I) :
    lanczosStepAlpha A st = ⟪st.vCurr, lanczosStepQ A st⟫_ℝ := rfl

/-- Orthogonalized Lanczos residual vector $w = q - \alpha v_{\mathrm{curr}}$. -/
noncomputable def lanczosStepW (A : Matrix I I ℝ) (st : LanczosState I) : EuclideanSpace ℝ I :=
  lanczosStepQ A st - lanczosStepAlpha A st • st.vCurr

/-- Definitional expansion of `Matrix.lanczosStepW`. -/
theorem lanczosStepW_def (A : Matrix I I ℝ) (st : LanczosState I) :
    lanczosStepW A st = lanczosStepQ A st - lanczosStepAlpha A st • st.vCurr := rfl

/-- Single constructive symmetric Lanczos step advancing `(vPrev, vCurr, beta)` to
`(vCurr, ‖w‖⁻¹ • w, ‖w‖)`. -/
noncomputable def lanczosStep (A : Matrix I I ℝ) (st : LanczosState I) : LanczosState I :=
  let w := lanczosStepW A st
  let β' := ‖w‖
  ⟨st.vCurr, β'⁻¹ • w, β'⟩

/-- Definitional expansion of `Matrix.lanczosStep`. -/
theorem lanczosStep_def (A : Matrix I I ℝ) (st : LanczosState I) :
    lanczosStep A st = ⟨st.vCurr, (‖lanczosStepW A st‖)⁻¹ • lanczosStepW A st,
      ‖lanczosStepW A st‖⟩ := rfl

@[simp, grind =] theorem lanczosStep_vPrev (A : Matrix I I ℝ) (st : LanczosState I) :
    (lanczosStep A st).vPrev = st.vCurr := rfl

@[simp, grind =] theorem lanczosStep_vCurr (A : Matrix I I ℝ) (st : LanczosState I) :
    (lanczosStep A st).vCurr = (‖lanczosStepW A st‖)⁻¹ • lanczosStepW A st := rfl

@[simp, grind =] theorem lanczosStep_beta (A : Matrix I I ℝ) (st : LanczosState I) :
    (lanczosStep A st).beta = ‖lanczosStepW A st‖ := rfl

/-- The `k`-th symmetric Lanczos state `(lanczosStep A)^[k] (lanczosInit b)`. -/
noncomputable def lanczosIter (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    LanczosState I := (lanczosStep A)^[k] (lanczosInit b)

/-- Definitional expansion of `Matrix.lanczosIter`. -/
theorem lanczosIter_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosIter A b k = (lanczosStep A)^[k] (lanczosInit b) := rfl

@[simp, grind =] theorem lanczosIter_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    lanczosIter A b 0 = lanczosInit b := rfl

@[simp, grind =] theorem lanczosIter_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosIter A b (k + 1) = lanczosStep A (lanczosIter A b k) :=
  Function.iterate_succ_apply' (lanczosStep A) k (lanczosInit b)

/-- The `k`-th symmetric Lanczos vector (`v_{k+1}` in 1-based notation). -/
noncomputable def lanczosV (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I := (lanczosIter A b k).vCurr

/-- Definitional expansion of `Matrix.lanczosV`. -/
theorem lanczosV_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosV A b k = (lanczosIter A b k).vCurr := rfl

/-- The `k`-th symmetric Lanczos subdiagonal scalar (`β_{k+1}` in 1-based notation). -/
noncomputable def lanczosBeta (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  (lanczosIter A b k).beta

/-- Definitional expansion of `Matrix.lanczosBeta`. -/
theorem lanczosBeta_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta A b k = (lanczosIter A b k).beta := rfl

/-- The `k`-th symmetric Lanczos diagonal scalar (`α_{k+1}` in 1-based notation). -/
noncomputable def lanczosAlpha (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  lanczosStepAlpha A (lanczosIter A b k)

/-- Definitional expansion of `Matrix.lanczosAlpha`. -/
theorem lanczosAlpha_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosAlpha A b k = lanczosStepAlpha A (lanczosIter A b k) := rfl

@[simp, grind =] theorem lanczosV_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    lanczosV A b 0 = (‖b‖)⁻¹ • b := rfl

@[simp, grind =] theorem lanczosBeta_zero (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    lanczosBeta A b 0 = ‖b‖ := rfl

/-- The previous Lanczos vector at step `k + 1` equals `lanczosV A b k`. -/
theorem lanczosIter_succ_vPrev (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) : (lanczosIter A b (k + 1)).vPrev = lanczosV A b k := by
  rw [lanczosIter_succ, lanczosStep_vPrev, lanczosV_def]

@[simp, grind =] theorem lanczosBeta_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta A b (k + 1) = ‖lanczosStepW A (lanczosIter A b k)‖ := by
  rw [lanczosBeta_def, lanczosIter_succ, lanczosStep_beta]

@[simp, grind =] theorem lanczosV_succ (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosV A b (k + 1) =
      (lanczosBeta A b (k + 1))⁻¹ • lanczosStepW A (lanczosIter A b k) := by
  rw [lanczosV_def, lanczosIter_succ, lanczosStep_vCurr, lanczosBeta_succ]

/-- The `k`-column Lanczos basis matrix $V_k$ with `j`-th column `lanczosV A b j`. -/
noncomputable def lanczosBasis (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    Matrix I (Fin k) ℝ := of fun i (j : Fin k) ↦ (lanczosV A b j).ofLp i

/-- Definitional expansion of `Matrix.lanczosBasis`. -/
theorem lanczosBasis_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBasis A b k = of fun i (j : Fin k) ↦ (lanczosV A b j).ofLp i := rfl

@[simp, grind =] theorem lanczosBasis_apply (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ)
    (i : I) (j : Fin k) : lanczosBasis A b k i j = (lanczosV A b j).ofLp i := rfl

/-- The `k × k` symmetric tridiagonal Lanczos matrix $T_k$. -/
noncomputable def lanczosTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then lanczosAlpha A b i
    else if (i : ℕ) = (j : ℕ) + 1 then lanczosBeta A b i
    else if (j : ℕ) = (i : ℕ) + 1 then lanczosBeta A b j
    else 0

/-- Definitional expansion of `Matrix.lanczosTridiag`. -/
theorem lanczosTridiag_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosTridiag A b k = of fun (i j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then lanczosAlpha A b i
      else if (i : ℕ) = (j : ℕ) + 1 then lanczosBeta A b i
      else if (j : ℕ) = (i : ℕ) + 1 then lanczosBeta A b j
      else 0 := rfl

@[simp, grind =] theorem lanczosTridiag_apply_self (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) (i : Fin k) : lanczosTridiag A b k i i = lanczosAlpha A b i := by
  simp [lanczosTridiag]

@[simp, grind =] theorem lanczosTridiag_apply_subdiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) {i j : Fin k} (hij : (i : ℕ) = (j : ℕ) + 1) :
    lanczosTridiag A b k i j = lanczosBeta A b ((j : ℕ) + 1) := by
  simp [lanczosTridiag, hij]

@[simp, grind =] theorem lanczosTridiag_apply_superdiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) {i j : Fin k} (hij : (j : ℕ) = (i : ℕ) + 1) :
    lanczosTridiag A b k i j = lanczosBeta A b ((i : ℕ) + 1) := by
  rw [lanczosTridiag, of_apply]
  split_ifs with h1 h2
  · omega
  · omega
  · rw [hij]

/-- Off-tridiagonal entries of `Matrix.lanczosTridiag` vanish. -/
theorem lanczosTridiag_apply_of_off_tridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ)
    {i j : Fin k} (hij : (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ)) :
    lanczosTridiag A b k i j = 0 := by
  have h1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  simp [lanczosTridiag, h1, h2, h3]

/-- The square Lanczos tridiagonal matrix `Matrix.lanczosTridiag` is symmetric. -/
theorem isSymm_lanczosTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosTridiag A b k).IsSymm := by
  ext i j; rw [transpose_apply]
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext h1 with rfl; simp
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · rw [lanczosTridiag_apply_superdiag A b k h2, lanczosTridiag_apply_subdiag A b k h2]
    · by_cases h3 : (j : ℕ) = (i : ℕ) + 1
      · rw [lanczosTridiag_apply_subdiag A b k h3, lanczosTridiag_apply_superdiag A b k h3]
      · rw [lanczosTridiag_apply_of_off_tridiag A b k (by omega),
          lanczosTridiag_apply_of_off_tridiag A b k (by omega)]

/-- The square Lanczos tridiagonal matrix satisfies `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_lanczosTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosTridiag A b k).IsTridiagonal := by
  rw [isTridiagonal_iff]; intro i j hij
  exact lanczosTridiag_apply_of_off_tridiag A b k hij.symm

/-- The rectangular `(k + 1) × k` Lanczos tridiagonal matrix $\underline{T}_k$. -/
noncomputable def lanczosRectTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then lanczosAlpha A b j
    else if (i : ℕ) = (j : ℕ) + 1 then lanczosBeta A b ((j : ℕ) + 1)
    else if (j : ℕ) = (i : ℕ) + 1 then lanczosBeta A b ((i : ℕ) + 1)
    else 0

/-- Definitional expansion of `Matrix.lanczosRectTridiag`. -/
theorem lanczosRectTridiag_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosRectTridiag A b k = of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if (i : ℕ) = (j : ℕ) then lanczosAlpha A b j
      else if (i : ℕ) = (j : ℕ) + 1 then lanczosBeta A b ((j : ℕ) + 1)
      else if (j : ℕ) = (i : ℕ) + 1 then lanczosBeta A b ((i : ℕ) + 1)
      else 0 := rfl

@[simp, grind =] theorem lanczosRectTridiag_apply_castSucc (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (k : ℕ) (j : Fin k) :
    lanczosRectTridiag A b k j.castSucc j = lanczosAlpha A b j := by simp [lanczosRectTridiag]

@[simp, grind =] theorem lanczosRectTridiag_apply_succ (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (k : ℕ) (j : Fin k) :
    lanczosRectTridiag A b k j.succ j = lanczosBeta A b ((j : ℕ) + 1) := by
  simp [lanczosRectTridiag]

@[simp, grind =] theorem lanczosRectTridiag_apply_superdiag (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (k : ℕ) {i : Fin (k + 1)} {j : Fin k} (hij : (j : ℕ) = (i : ℕ) + 1) :
    lanczosRectTridiag A b k i j = lanczosBeta A b ((i : ℕ) + 1) := by
  rw [lanczosRectTridiag, of_apply]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

@[simp, grind =] theorem lanczosRectTridiag_apply_last (A : Matrix I I ℝ)
    (b : EuclideanSpace ℝ I) (k : ℕ) (j : Fin k) :
    lanczosRectTridiag A b k (Fin.last k) j =
      if (j : ℕ) + 1 = k then lanczosBeta A b k else 0 := by
  rw [lanczosRectTridiag, of_apply, Fin.val_last]
  split_ifs <;> first | rfl | omega | (exact congrArg (lanczosBeta A b) (by omega))

/-- Off-tridiagonal entries of `Matrix.lanczosRectTridiag` vanish. -/
theorem lanczosRectTridiag_apply_of_off_tridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) {i : Fin (k + 1)} {j : Fin k}
    (hij : (j : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (j : ℕ)) :
    lanczosRectTridiag A b k i j = 0 := by
  have h1 : (i : ℕ) ≠ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  have h3 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
  simp [lanczosRectTridiag, h1, h2, h3]

/-- The rectangular Lanczos tridiagonal matrix satisfies `Matrix.IsRectTridiagonal`. -/
theorem isRectTridiagonal_lanczosRectTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosRectTridiag A b k).IsRectTridiagonal := by
  rw [isRectTridiagonal_iff]
  exact fun _ _ hij ↦ lanczosRectTridiag_apply_of_off_tridiag A b k hij

/-- The leading `k × k` block of `lanczosRectTridiag A b k` equals `lanczosTridiag A b k`. -/
@[simp, grind =] theorem topSquare_lanczosRectTridiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) : (lanczosRectTridiag A b k).topSquare = lanczosTridiag A b k := by
  ext i j; rw [topSquare_apply, lanczosRectTridiag_def, lanczosTridiag_def]
  simp only [of_apply, Fin.val_castSucc]; split_ifs with h1 h2 h3
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rfl

/-- The leading `k` columns of `lanczosBasis A b (k + 1)` equal `lanczosBasis A b k`. -/
@[simp, grind =] theorem firstCols_lanczosBasis (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) : (lanczosBasis A b (k + 1)).firstCols = lanczosBasis A b k := by
  ext i j; simp [firstCols_apply, lanczosBasis_apply]

/-- Initial vector recovery: for `b ≠ 0` and `0 < k`, `V_k (β_0 e_0) = b`. -/
theorem lanczosBasis_toEuclideanLin_single_zero (A : Matrix I I ℝ) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : 0 < k) :
    (lanczosBasis A b k).toEuclideanLin
      (EuclideanSpace.single ⟨0, hk⟩ (lanczosBeta A b 0)) = b := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, lanczosBasis_apply, lanczosV_zero, lanczosBeta_zero, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_mul]
end LanczosDefs

/-! ### 3. Exact-Arithmetic Theory, Finite Termination, and Consistency Criterion -/

section LanczosTheory
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_toEuclideanLin_symm {A : Matrix I I ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ I) : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, toEuclideanLin, toLpLin_apply]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- Every Lanczos subdiagonal scalar `lanczosBeta A b k` is nonnegative. -/
theorem lanczosBeta_nonneg (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    0 ≤ lanczosBeta A b k := by
  cases k with
  | zero => exact norm_nonneg b
  | succ k => rw [lanczosBeta_succ]; exact norm_nonneg _

private lemma lanczos_step_three_term (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosStepW A (lanczosIter A b k) =
      A.toEuclideanLin (lanczosV A b k) -
        (if k = 0 then 0 else lanczosBeta A b k • lanczosV A b (k - 1)) -
        lanczosAlpha A b k • lanczosV A b k := by
  rw [lanczosStepW_def, lanczosStepQ_def, ← lanczosV_def, ← lanczosAlpha_def, ← lanczosBeta_def]
  cases k with
  | zero => simp
  | succ k => simp [lanczosV_def]

/-- Three-term Lanczos recurrence (holds unconditionally for every `k : ℕ`). -/
theorem toEuclideanLin_lanczosV (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    A.toEuclideanLin (lanczosV A b k) =
      (if k = 0 then 0 else lanczosBeta A b k • lanczosV A b (k - 1)) +
        lanczosAlpha A b k • lanczosV A b k +
        lanczosBeta A b (k + 1) • lanczosV A b (k + 1) := by
  have hw : lanczosBeta A b (k + 1) • lanczosV A b (k + 1) =
      lanczosStepW A (lanczosIter A b k) := by
    rw [lanczosV_succ, smul_smul]
    by_cases h0 : lanczosBeta A b (k + 1) = 0
    · have hw0 : lanczosStepW A (lanczosIter A b k) = 0 := by
        rw [lanczosBeta_succ, norm_eq_zero] at h0; exact h0
      rw [hw0, smul_zero]
    · rw [mul_inv_cancel₀ h0, one_smul]
  rw [hw, lanczos_step_three_term]; abel

private lemma lanczos_strong_ind {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} :
    ∀ k : ℕ, (∀ m ≤ k, 0 < lanczosBeta A b m) →
      ‖lanczosV A b k‖ = 1 ∧ (∀ j < k, ⟪lanczosV A b j, lanczosV A b k⟫_ℝ = 0) ∧
      lanczosV A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) ∧
      Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ lanczosV A b j) =
        Module.End.krylovSubspace A.toEuclideanLin b (k + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hpos
    cases k with
    | zero =>
      have hb0 : ‖b‖ ≠ 0 := (hpos 0 le_rfl).ne'
      have hv0 : ‖lanczosV A b 0‖ = 1 := by
        rw [lanczosV_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0]
      have hmem : lanczosV A b 0 ∈ Module.End.krylovSubspace A.toEuclideanLin b 1 := by
        rw [Module.End.krylovSubspace_one, lanczosV_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
      have hspan : Submodule.span ℝ (Set.range fun j : Fin 1 ↦ lanczosV A b j) =
          Module.End.krylovSubspace A.toEuclideanLin b 1 := by
        rw [Module.End.krylovSubspace_one]
        refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ by
          fin_cases j; rw [← hj, ← Module.End.krylovSubspace_one A.toEuclideanLin b]; exact hmem) ?_
        have hv0_mem : lanczosV A b 0 ∈
            Submodule.span ℝ (Set.range fun j : Fin 1 ↦ lanczosV A b j) :=
          Submodule.subset_span ⟨(0 : Fin 1), rfl⟩
        have hb_eq : ‖b‖ • lanczosV A b 0 = b := by
          rw [lanczosV_zero, smul_smul, mul_inv_cancel₀ hb0, one_smul]
        have hb_mem : b ∈ Submodule.span ℝ (Set.range fun j : Fin 1 ↦ lanczosV A b j) :=
          Eq.subst (motive := fun x ↦
            x ∈ Submodule.span ℝ (Set.range fun j : Fin 1 ↦ lanczosV A b j)) hb_eq
            (Submodule.smul_mem _ ‖b‖ hv0_mem)
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr hb_mem
      exact ⟨hv0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), hmem, hspan⟩
    | succ k =>
      have ih_all : ∀ m ≤ k, ‖lanczosV A b m‖ = 1 ∧
          (∀ j < m, ⟪lanczosV A b j, lanczosV A b m⟫_ℝ = 0) ∧
          lanczosV A b m ∈ Module.End.krylovSubspace A.toEuclideanLin b (m + 1) ∧
          Submodule.span ℝ (Set.range fun j : Fin (m + 1) ↦ lanczosV A b j) =
            Module.End.krylovSubspace A.toEuclideanLin b (m + 1) :=
        fun m hm ↦ ih m (Nat.lt_succ_of_le hm)
          (fun r hr ↦ hpos r (hr.trans (hm.trans (Nat.le_succ k))))
      have hβ_pos : 0 < lanczosBeta A b (k + 1) := hpos (k + 1) le_rfl
      have hnorm : ‖lanczosV A b (k + 1)‖ = 1 := by
        rw [lanczosV_succ, norm_smul, norm_inv, Real.norm_of_nonneg hβ_pos.le,
          ← lanczosBeta_succ, inv_mul_cancel₀ hβ_pos.ne']
      have horth_w : ∀ j ≤ k, ⟪lanczosV A b j, lanczosStepW A (lanczosIter A b k)⟫_ℝ = 0 := by
        intro j hjk
        rcases eq_or_lt_of_le hjk with rfl | hjlt
        · rw [lanczosStepW_def, ← lanczosV_def, ← lanczosAlpha_def, inner_sub_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, (ih_all j le_rfl).1, one_pow,
            mul_one, lanczosAlpha_def, lanczosStepAlpha_def, ← lanczosV_def, sub_self]
        · rw [lanczos_step_three_term, inner_sub_right, inner_sub_right, real_inner_smul_right,
            (ih_all k le_rfl).2.1 j hjlt, mul_zero, sub_zero, inner_toEuclideanLin_symm hA,
            toEuclideanLin_lanczosV A b j]
          have hkj_prev : ⟪(if j = 0 then 0 else lanczosBeta A b j • lanczosV A b (j - 1)),
              lanczosV A b k⟫_ℝ = 0 := by
            split_ifs with hj0
            · simp
            · rw [real_inner_smul_left, (ih_all k le_rfl).2.1 (j - 1) (by omega), mul_zero]
          have hkj_curr : ⟪lanczosAlpha A b j • lanczosV A b j, lanczosV A b k⟫_ℝ = 0 := by
            rw [real_inner_smul_left, (ih_all k le_rfl).2.1 j hjlt, mul_zero]
          rw [inner_add_left, inner_add_left, hkj_prev, hkj_curr, zero_add, zero_add]
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjlt) with hj1_lt | hj1_eq
          · have h1 : ⟪lanczosBeta A b (j + 1) • lanczosV A b (j + 1), lanczosV A b k⟫_ℝ = 0 := by
              rw [real_inner_smul_left, (ih_all k le_rfl).2.1 (j + 1) hj1_lt, mul_zero]
            have h2 : ⟪lanczosV A b j,
                (if k = 0 then 0 else lanczosBeta A b k • lanczosV A b (k - 1))⟫_ℝ = 0 := by
              split_ifs with hk0
              · omega
              · rw [real_inner_smul_right, (ih_all (k - 1) (by omega)).2.1 j (by omega), mul_zero]
            rw [h1, h2, sub_self]
          · have hk0 : k ≠ 0 := by omega
            have hj_eq : j = k - 1 := by omega
            have hjk_eq : k - 1 + 1 = k := by omega
            simp only [hk0, ↓reduceIte, hj_eq, hjk_eq, real_inner_smul_left,
              real_inner_smul_right, real_inner_self_eq_norm_sq, (ih_all k le_rfl).1, one_pow,
              mul_one, (ih_all (k - 1) (by omega)).1, sub_self]
      have horth : ∀ j < k + 1, ⟪lanczosV A b j, lanczosV A b (k + 1)⟫_ℝ = 0 := fun j hj ↦ by
        rw [lanczosV_succ, real_inner_smul_right, horth_w j (Nat.lt_succ_iff.mp hj), mul_zero]
      have hmem : lanczosV A b (k + 1) ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
        rw [lanczosV_succ, lanczos_step_three_term]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_)
        · have hvk := (ih_all k le_rfl).2.2.1
          rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hvk ⊢
          rcases hvk with ⟨p, hp, hpeq⟩
          refine ⟨Polynomial.X * p, ?_,
            by rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hpeq]⟩
          rw [Polynomial.mem_degreeLT] at hp ⊢
          calc (Polynomial.X * p).degree ≤ Polynomial.X.degree + p.degree :=
                Polynomial.degree_mul_le _ _
            _ < 1 + (k + 1 : ℕ) := by
                rw [Polynomial.degree_X]; exact WithBot.add_lt_add_left (by simp) hp
            _ = (k + 2 : ℕ) := by norm_cast; omega
        · split_ifs with hk0
          · exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono A.toEuclideanLin b
              (by omega) (ih_all (k - 1) (by omega)).2.2.1)
        · exact Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono A.toEuclideanLin b
            (Nat.le_succ (k + 1)) (ih_all k le_rfl).2.2.1)
      have hspan : Submodule.span ℝ (Set.range fun j : Fin (k + 2) ↦ lanczosV A b j) =
          Module.End.krylovSubspace A.toEuclideanLin b (k + 2) := by
        refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ by
          dsimp only at hj; rw [← hj]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hjlt | hjeq
          · exact Module.End.krylovSubspace_mono A.toEuclideanLin b (by omega)
              (ih_all j (Nat.lt_succ_iff.mp hjlt)).2.2.1
          · rw [hjeq]; exact hmem) ?_
        have hprev_le : Module.End.krylovSubspace A.toEuclideanLin b (k + 1) ≤
            Submodule.span ℝ (Set.range fun j : Fin (k + 2) ↦ lanczosV A b j) := by
          rw [← (ih_all k le_rfl).2.2.2]
          exact Submodule.span_mono fun _ ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmlt | rfl
        · exact hprev_le (Module.End.pow_apply_mem_krylovSubspace _ _ hmlt)
        · have hk_mem : (A.toEuclideanLin ^ k) b ∈
              Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ lanczosV A b j) := by
            rw [(ih_all k le_rfl).2.2.2]
            exact Module.End.pow_apply_mem_krylovSubspace _ _ (Nat.lt_succ_self k)
          have hmap : A.toEuclideanLin ((A.toEuclideanLin ^ k) b) ∈
              Submodule.span ℝ (Set.range fun r : Fin (k + 2) ↦ lanczosV A b r) := by
            refine Submodule.span_induction ?_ (by simp)
              (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
              (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hk_mem
            rintro _ ⟨j, rfl⟩; rw [toEuclideanLin_lanczosV A b j]
            refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
            · split_ifs with hj0
              · exact Submodule.zero_mem _
              · exact Submodule.smul_mem _ _
                  (Submodule.subset_span ⟨⟨(j : ℕ) - 1, by omega⟩, rfl⟩)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, rfl⟩)
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
          have hpow_succ : (A.toEuclideanLin ^ (k + 1)) b =
              A.toEuclideanLin ((A.toEuclideanLin ^ k) b) := by
            rw [pow_succ', mul_apply_eq_comp]
          dsimp only; rw [hpow_succ]; exact hmap
      exact ⟨hnorm, horth, hmem, hspan⟩

/-- Before breakdown (`∀ m ≤ k, 0 < lanczosBeta A b m`), `lanczosV A b k` has unit norm. -/
theorem lanczosV_norm_eq_one {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} {k : ℕ}
    (hpos : ∀ m ≤ k, 0 < lanczosBeta A b m) : ‖lanczosV A b k‖ = 1 :=
  (lanczos_strong_ind hA k hpos).1

/-- Before breakdown, `lanczosV A b k` is orthogonal to every earlier `lanczosV A b j`. -/
theorem lanczosV_inner_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    {j k : ℕ} (hjk : j < k) (hpos : ∀ m ≤ k, 0 < lanczosBeta A b m) :
    ⟪lanczosV A b j, lanczosV A b k⟫_ℝ = 0 :=
  (lanczos_strong_ind hA k hpos).2.1 j hjk

/-- Before breakdown, `lanczosV A b k` belongs to $\mathcal{K}_{k+1}(A, b)$. -/
theorem lanczosV_mem_krylovSubspace {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    {k : ℕ} (hpos : ∀ m ≤ k, 0 < lanczosBeta A b m) :
    lanczosV A b k ∈ Module.End.krylovSubspace A.toEuclideanLin b (k + 1) :=
  (lanczos_strong_ind hA k hpos).2.2.1

/-- Before breakdown, `v_0, …, v_k` span $\mathcal{K}_{k+1}(A, b)$. -/
theorem span_lanczosV_eq_krylovSubspace {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} {k : ℕ} (hpos : ∀ m ≤ k, 0 < lanczosBeta A b m) :
    Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ lanczosV A b j) =
      Module.End.krylovSubspace A.toEuclideanLin b (k + 1) :=
  (lanczos_strong_ind hA k hpos).2.2.2

/-- Finite termination: for symmetric `A` and nonzero `b`, some `1 ≤ m ≤ Fintype.card I` has
`lanczosBeta A b m = 0`. -/
theorem exists_lanczosBeta_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) : ∃ m, 1 ≤ m ∧ m ≤ Fintype.card I ∧ lanczosBeta A b m = 0 := by
  by_contra hnone; push Not at hnone
  have hpos : ∀ m ≤ Fintype.card I, 0 < lanczosBeta A b m := fun m hm ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [lanczosBeta_zero]; exact norm_pos_iff.mpr hb
    · exact lt_of_le_of_ne (lanczosBeta_nonneg A b m)
        (Ne.symm (hnone m (Nat.pos_of_ne_zero hm0) hm))
  have hortho : Orthonormal ℝ (fun j : Fin (Fintype.card I + 1) ↦ lanczosV A b j) := by
    rw [orthonormal_iff_ite]; intro i j
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
    · have hij' : i ≠ j := fun h ↦ by omega
      simp only [hij', ↓reduceIte]
      exact lanczosV_inner_eq_zero hA hij (fun m hm ↦ hpos m (hm.trans (Nat.lt_succ_iff.mp j.isLt)))
    · rcases Fin.ext hij with rfl
      simp only [↓reduceIte, real_inner_self_eq_norm_sq,
        lanczosV_norm_eq_one hA (fun m hm ↦ hpos m (hm.trans (Nat.lt_succ_iff.mp i.isLt))), one_pow]
    · have hij' : i ≠ j := fun h ↦ by omega
      simp only [hij', ↓reduceIte]
      rw [real_inner_comm]
      exact lanczosV_inner_eq_zero hA hij (fun m hm ↦ hpos m (hm.trans (Nat.lt_succ_iff.mp i.isLt)))
  have hcard := hortho.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace] at hcard; omega

/-- The *Lanczos grade* of `(A, b)`: the least `m ≥ 1` with `lanczosBeta A b m = 0` (or `0` if
none exists). -/
noncomputable def lanczosGrade (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ lanczosBeta A b m = 0}

/-- Definitional expansion of `Matrix.lanczosGrade`. -/
theorem lanczosGrade_def (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) :
    lanczosGrade A b = sInf {m : ℕ | 1 ≤ m ∧ lanczosBeta A b m = 0} := rfl

private lemma lanczosGrade_spec {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) :
    1 ≤ lanczosGrade A b ∧ lanczosGrade A b ≤ Fintype.card I ∧
      lanczosBeta A b (lanczosGrade A b) = 0 ∧
      ∀ m < lanczosGrade A b, 0 < lanczosBeta A b m := by
  obtain ⟨m₀, hm₀1, hm₀_le, hm₀_eq⟩ := exists_lanczosBeta_eq_zero hA hb
  set S : Set ℕ := {m : ℕ | 1 ≤ m ∧ lanczosBeta A b m = 0}
  have hne : S.Nonempty := ⟨m₀, hm₀1, hm₀_eq⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  refine ⟨hmem.1, (Nat.sInf_le (⟨hm₀1, hm₀_eq⟩ : m₀ ∈ S)).trans hm₀_le, hmem.2, fun m hm ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [lanczosBeta_zero]; exact norm_pos_iff.mpr hb
  · have hnot : lanczosBeta A b m ≠ 0 := fun h0 ↦
      not_le_of_gt hm (Nat.sInf_le (⟨Nat.pos_of_ne_zero hm0, h0⟩ : m ∈ S))
    exact lt_of_le_of_ne (lanczosBeta_nonneg A b m) hnot.symm

/-- For symmetric `A` and nonzero `b`, `1 ≤ lanczosGrade A b`. -/
theorem lanczosGrade_pos {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    1 ≤ lanczosGrade A b := (lanczosGrade_spec hA hb).1

/-- For symmetric `A` and nonzero `b`, `lanczosGrade A b ≤ Fintype.card I`. -/
theorem lanczosGrade_le_card {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) : lanczosGrade A b ≤ Fintype.card I := (lanczosGrade_spec hA hb).2.1

/-- For symmetric `A` and nonzero `b`, `lanczosBeta A b (lanczosGrade A b) = 0`. -/
@[simp, grind =] theorem lanczosBeta_grade {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) : lanczosBeta A b (lanczosGrade A b) = 0 :=
  (lanczosGrade_spec hA hb).2.2.1

/-- For symmetric `A` and nonzero `b`, `0 < lanczosBeta A b m` for all `m < lanczosGrade A b`. -/
theorem lanczosBeta_pos_of_lt_grade {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {m : ℕ} (hm : m < lanczosGrade A b) : 0 < lanczosBeta A b m :=
  (lanczosGrade_spec hA hb).2.2.2 m hm

/-- Orthonormality of Lanczos vectors below the grade:
`⟪lanczosV A b i, lanczosV A b j⟫_ℝ = if i = j then 1 else 0` for `i, j < lanczosGrade A b`. -/
theorem lanczosV_orthonormal {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {i j : ℕ} (hi : i < lanczosGrade A b) (hj : j < lanczosGrade A b) :
    ⟪lanczosV A b i, lanczosV A b j⟫_ℝ = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp only [hij.ne, ↓reduceIte]
    exact lanczosV_inner_eq_zero hA hij
      (fun m hm ↦ lanczosBeta_pos_of_lt_grade hA hb (hm.trans_lt hj))
  · simp only [↓reduceIte, real_inner_self_eq_norm_sq,
      lanczosV_norm_eq_one hA (fun m hm ↦ lanczosBeta_pos_of_lt_grade hA hb (hm.trans_lt hi)),
      one_pow]
  · simp only [hij.ne', ↓reduceIte]
    rw [real_inner_comm]
    exact lanczosV_inner_eq_zero hA hij
      (fun m hm ↦ lanczosBeta_pos_of_lt_grade hA hb (hm.trans_lt hi))

/-- For `k ≤ lanczosGrade A b`, `lanczosBasis A b k` has orthonormal columns (`IsUnitaryCols`). -/
theorem isUnitaryCols_lanczosBasis {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    (lanczosBasis A b k).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ∑ i : I, (lanczosBasis A b k)ᴴ r i * lanczosBasis A b k i s =
      ⟪lanczosV A b r, lanczosV A b s⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [conjTranspose_apply, star_trivial, lanczosBasis_apply, dotProduct, mul_comm]
  rw [hinner, lanczosV_orthonormal hA hb (r.isLt.trans_le hk) (s.isLt.trans_le hk)]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
    simp [hrs, hne]

/-- Transpose-product form of column orthonormality:
`(lanczosBasis A b k)ᵀ * lanczosBasis A b k = 1` for `k ≤ lanczosGrade A b`. -/
theorem transpose_lanczosBasis_mul_self {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    (lanczosBasis A b k)ᵀ * lanczosBasis A b k = 1 := by
  simpa only [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using
    isUnitaryCols_lanczosBasis hA hb hk

/-- Euclidean isometry of `lanczosBasis A b k` for `k ≤ lanczosGrade A b`. -/
theorem norm_lanczosBasis_toEuclideanLin {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b)
    (y : EuclideanSpace ℝ (Fin k)) : ‖(lanczosBasis A b k).toEuclideanLin y‖ = ‖y‖ :=
  (isUnitaryCols_lanczosBasis hA hb hk).norm_toEuclideanLin y

/-- Rectangular Lanczos matrix relation:
`A * lanczosBasis A b k = lanczosBasis A b (k + 1) * lanczosRectTridiag A b k`. -/
theorem mul_lanczosBasis_eq_rect (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I) (k : ℕ) :
    A * lanczosBasis A b k = lanczosBasis A b (k + 1) * lanczosRectTridiag A b k := by
  ext i j
  have hrec := congr_fun (congr_arg WithLp.ofLp (toEuclideanLin_lanczosV A b j)) i
  simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hrec
  rw [show (A * lanczosBasis A b k) i j = (A *ᵥ (lanczosV A b j).ofLp) i by
    simp [Matrix.mul_apply, mulVec, dotProduct], hrec, Matrix.mul_apply]
  have hfilt : ∀ r : Fin (k + 1),
      r ≠ j.castSucc → r ≠ j.succ → (r : ℕ) + 1 ≠ (j : ℕ) →
        lanczosBasis A b (k + 1) i r * lanczosRectTridiag A b k r j = 0 := by
    intro r hr1 hr2 hr3
    have hne1 : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hr1 (Fin.ext h)
    have hne2 : (r : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hr2 (Fin.ext h)
    rw [lanczosRectTridiag_apply_of_off_tridiag A b k (by omega), mul_zero]
  by_cases hj0 : (j : ℕ) = 0
  · have hsub := (Finset.sum_subset (Finset.subset_univ ({j.castSucc, j.succ} : Finset _))
      fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact hfilt r hr.1 hr.2 (by omega)).symm
    rw [hsub, Finset.sum_pair (Fin.ne_of_lt (by simp [Fin.lt_def]))]
    simp only [hj0, ↓reduceIte, lanczosBasis_apply, Fin.val_castSucc, Fin.val_succ,
      lanczosRectTridiag_apply_castSucc, lanczosRectTridiag_apply_succ, WithLp.ofLp_zero,
      Pi.zero_apply, zero_add]; ring
  · let jPrev : Fin (k + 1) := ⟨(j : ℕ) - 1, by omega⟩
    have h12 : jPrev ≠ j.castSucc := fun h ↦ by
      have := congr_arg Fin.val h; simp only [jPrev, Fin.val_castSucc] at this; omega
    have h13 : jPrev ≠ j.succ := fun h ↦ by
      have := congr_arg Fin.val h; simp only [jPrev, Fin.val_succ] at this; omega
    have hsub := (Finset.sum_subset
      (Finset.subset_univ ({jPrev, j.castSucc, j.succ} : Finset _))
      fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact hfilt r hr.2.1 hr.2.2 fun h ↦ hr.1 (Fin.ext (by dsimp [jPrev]; omega))).symm
    rw [hsub, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair (Fin.ne_of_lt (by simp [Fin.lt_def]))]
    have hsup : (j : ℕ) = (jPrev : ℕ) + 1 := by dsimp [jPrev]; omega
    rw [lanczosRectTridiag_apply_superdiag A b k hsup, lanczosRectTridiag_apply_castSucc,
      lanczosRectTridiag_apply_succ, ← hsup]
    simp only [hj0, ↓reduceIte, lanczosBasis_apply, jPrev, Fin.val_castSucc, Fin.val_succ]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Bridge to `Matrix.IsBiLanczosDecomp` for `k < lanczosGrade A b`. -/
theorem isBiLanczosDecomp_lanczosBasis {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    A.IsBiLanczosDecomp (lanczosBasis A b (k + 1)) (lanczosBasis A b (k + 1))
      (lanczosRectTridiag A b k) := by
  rw [isBiLanczosDecomp_iff]
  refine ⟨isBiorthogonalPair_self_iff_isUnitaryCols.mpr (isUnitaryCols_lanczosBasis hA hb hk),
    isRectTridiagonal_lanczosRectTridiag A b k, ?_⟩
  rw [firstCols_lanczosBasis, mul_lanczosBasis_eq_rect]

/-- Bridge to `Matrix.IsRectArnoldi` for `k < lanczosGrade A b`. -/
theorem isRectArnoldi_lanczosBasis {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    A.IsRectArnoldi (lanczosBasis A b (k + 1)) (lanczosRectTridiag A b k) := by
  rw [isRectArnoldi_iff]
  refine ⟨isUnitaryCols_lanczosBasis hA hb hk,
    (isRectTridiagonal_lanczosRectTridiag A b k).isRectUpperHessenberg, ?_⟩
  rw [firstCols_lanczosBasis, mul_lanczosBasis_eq_rect]

/-- Invariant-subspace Lanczos relation at grade $\ell$:
`A * lanczosBasis A b ℓ = lanczosBasis A b ℓ * lanczosTridiag A b ℓ`. -/
theorem mul_lanczosBasis_grade {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) :
    let ℓ := lanczosGrade A b
    A * lanczosBasis A b ℓ = lanczosBasis A b ℓ * lanczosTridiag A b ℓ := by
  dsimp only; set ℓ := lanczosGrade A b
  rw [mul_lanczosBasis_eq_rect A b ℓ]; ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast : lanczosRectTridiag A b ℓ (Fin.last ℓ) j = 0 := by
    rw [lanczosRectTridiag_apply_last, lanczosBeta_grade hA hb]; simp
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have htop : lanczosRectTridiag A b ℓ r.castSucc j = lanczosTridiag A b ℓ r j := by
    simpa only [topSquare_apply] using
      congr_fun (congr_fun (topSquare_lanczosRectTridiag A b ℓ) r) j
  rw [htop]; rfl

/-- The range of `(lanczosBasis A b k).toEuclideanLin` equals $\mathcal{K}_k(A, b)$ for
`k ≤ lanczosGrade A b`. -/
theorem range_lanczosBasis_toEuclideanLin {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k ≤ lanczosGrade A b) :
    LinearMap.range (lanczosBasis A b k).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin b k := by
  have hrange : LinearMap.range (lanczosBasis A b k).toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin k ↦ lanczosV A b j) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ ⟨EuclideanSpace.single j 1, by
      rw [← hj]; apply WithLp.ofLp_injective 2; ext i
      simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]⟩)
    rintro _ ⟨y, rfl⟩
    have hy : (lanczosBasis A b k).toEuclideanLin y = ∑ j : Fin k, y.ofLp j • lanczosV A b j := by
      apply WithLp.ofLp_injective 2; ext i
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm]
    rw [hy]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hrange]
  cases k with
  | zero => simp [Module.End.krylovSubspace_zero]
  | succ k =>
    exact span_lanczosV_eq_krylovSubspace hA
      (fun m hm ↦ lanczosBeta_pos_of_lt_grade hA hb (by omega))

/-- At the Lanczos grade $\ell$, $\mathcal{K}_\ell(A, b) = K_A(b)$. -/
theorem krylovSubspace_lanczosGrade_eq_krylovSubmodule {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    Module.End.krylovSubspace A.toEuclideanLin b (lanczosGrade A b) =
      Module.End.krylovSubmodule A.toEuclideanLin b := by
  set ℓ := lanczosGrade A b
  have hinv : (Module.End.krylovSubspace A.toEuclideanLin b ℓ).map A.toEuclideanLin ≤
      Module.End.krylovSubspace A.toEuclideanLin b ℓ := by
    rw [← range_lanczosBasis_toEuclideanLin hA hb le_rfl]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(lanczosTridiag A b ℓ).toEuclideanLin y, ?_⟩
    have hmul := congr_arg (fun M : Matrix I (Fin ℓ) ℝ ↦ M.toEuclideanLin y)
      (mul_lanczosBasis_grade hA hb)
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul.symm
  have hstep := (Module.End.krylovSubspace_succ_eq_self_iff (lanczosGrade_pos hA hb)).mpr hinv
  rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule]
  refine le_antisymm (le_iSup _ ℓ) (iSup_le fun m ↦ ?_)
  rcases le_total m ℓ with hle | hle
  · exact Module.End.krylovSubspace_mono A.toEuclideanLin b hle
  · rw [Module.End.krylovSubspace_eq_of_succ_eq hstep hle]

/-- Representation of `A b` in the Lanczos basis when `2 ≤ k`:
`A b = V_k (β_0 α_0 e_0 + β_0 β_1 e_1)`. -/
theorem toEuclideanLin_b_eq_lanczosBasis {A : Matrix I I ℝ} {b : EuclideanSpace ℝ I} (hb : b ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    A.toEuclideanLin b = (lanczosBasis A b k).toEuclideanLin
      (EuclideanSpace.single ⟨0, by omega⟩ (lanczosBeta A b 0 * lanczosAlpha A b 0) +
        EuclideanSpace.single ⟨1, by omega⟩ (lanczosBeta A b 0 * lanczosBeta A b 1)) := by
  have hb_eq : b = lanczosBeta A b 0 • lanczosV A b 0 := by
    rw [lanczosBeta_zero, lanczosV_zero, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]
  have hAb : A.toEuclideanLin b =
      (lanczosBeta A b 0 * lanczosAlpha A b 0) • lanczosV A b 0 +
      (lanczosBeta A b 0 * lanczosBeta A b 1) • lanczosV A b 1 := by
    conv_lhs => rw [hb_eq]
    rw [map_smul, toEuclideanLin_lanczosV A b 0]
    simp only [↓reduceIte, zero_add, smul_add, smul_smul]
  rw [hAb]; apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, map_add, mulVec, dotProduct, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, lanczosBasis_apply]
  ring

/-- Representation of `A b` in the Lanczos basis at grade `1`: `A b = V_1 (β_0 α_0 e_0)`. -/
theorem toEuclideanLin_b_eq_lanczosBasis_one {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) (h1 : lanczosGrade A b = 1) :
    A.toEuclideanLin b = (lanczosBasis A b 1).toEuclideanLin
      (EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (lanczosBeta A b 0 * lanczosAlpha A b 0)) := by
  have hb_eq : b = lanczosBeta A b 0 • lanczosV A b 0 := by
    rw [lanczosBeta_zero, lanczosV_zero, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]
  have hβ1 : lanczosBeta A b 1 = 0 := h1 ▸ lanczosBeta_grade hA hb
  have hAb : A.toEuclideanLin b = (lanczosBeta A b 0 * lanczosAlpha A b 0) • lanczosV A b 0 := by
    conv_lhs => rw [hb_eq]
    rw [map_smul, toEuclideanLin_lanczosV A b 0, hβ1]
    simp only [↓reduceIte, zero_add, zero_smul, add_zero, smul_smul]
  rw [hAb]; apply WithLp.ofLp_injective 2; ext i
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, lanczosBasis_apply]
  ring

/-! ### 4. Full Column Rank, Grade Rank Dichotomy, and Consistency Criterion -/

/-- For `k < lanczosGrade A b`, left-multiplication by `lanczosRectTridiag A b k` is injective. -/
theorem lanczosRectTridiag_mulVec_injective {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) :
    Function.Injective (lanczosRectTridiag A b k).mulVec := by
  intro x y hxy
  have hdiff : lanczosRectTridiag A b k *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  suffices hzero : ∀ j : Fin k, (x - y) j = 0 by ext j; exact sub_eq_zero.mp (hzero j)
  rintro ⟨m, hm⟩
  have hdesc : ∀ d : ℕ, ∀ (r : ℕ) (hr : r < k), k - 1 - r = d → (x - y) ⟨r, hr⟩ = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro r hr hd
      have hrow := congr_fun hdiff ⟨r + 1, by omega⟩
      simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
      have hβ_pos : 0 < lanczosBeta A b (r + 1) := lanczosBeta_pos_of_lt_grade hA hb (by omega)
      have hsum : ∑ c : Fin k, lanczosRectTridiag A b k ⟨r + 1, by omega⟩ c * (x - y) c =
          lanczosBeta A b (r + 1) * (x - y) ⟨r, hr⟩ := by
        rw [Finset.sum_eq_single ⟨r, hr⟩]
        · exact congr_arg (· * (x - y) ⟨r, hr⟩) (lanczosRectTridiag_apply_succ A b k ⟨r, hr⟩)
        · intro c _ hc
          rcases lt_or_gt_of_ne (fun h : (c : ℕ) = r ↦ hc (Fin.ext h)) with hlt | hgt
          · rw [lanczosRectTridiag_apply_of_off_tridiag A b k (Or.inl (by dsimp; omega)), zero_mul]
          · rw [ih (k - 1 - (c : ℕ)) (by omega) c c.isLt rfl, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left hβ_pos.ne'
  exact hdesc (k - 1 - m) m hm rfl

/-- For `k < lanczosGrade A b`, `lanczosRectTridiag A b k` has full column rank `k`. -/
theorem rank_lanczosRectTridiag {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) {k : ℕ} (hk : k < lanczosGrade A b) : (lanczosRectTridiag A b k).rank = k := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (lanczosRectTridiag_mulVec_injective hA hb hk),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Any nonzero nullvector `z` of `lanczosTridiag A b (lanczosGrade A b)` has `z 0 ≠ 0`. -/
theorem lanczosTridiag_grade_mulVec_eq_zero_first_ne_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) {z : Fin (lanczosGrade A b) → ℝ}
    (hz : lanczosTridiag A b (lanczosGrade A b) *ᵥ z = 0) (hz_ne : z ≠ 0) :
    z ⟨0, lanczosGrade_pos hA hb⟩ ≠ 0 := by
  intro hz0; apply hz_ne; ext ⟨m, hm⟩
  have hind : ∀ m : ℕ, (hm : m < lanczosGrade A b) → z ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact hz0
      | succ r =>
        have hrow := congr_fun hz ⟨r, by omega⟩
        simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
        have hβ_pos : 0 < lanczosBeta A b (r + 1) := lanczosBeta_pos_of_lt_grade hA hb (by omega)
        have hsum : ∑ c : Fin (lanczosGrade A b),
              lanczosTridiag A b (lanczosGrade A b) ⟨r, by omega⟩ c * z c =
            lanczosBeta A b (r + 1) * z ⟨r + 1, hm⟩ := by
          rw [Finset.sum_eq_single ⟨r + 1, hm⟩]
          · rw [lanczosTridiag_apply_superdiag A b (lanczosGrade A b) (by dsimp)]
          · intro c _ hc
            rcases lt_or_gt_of_ne (fun h : (c : ℕ) = r + 1 ↦ hc (Fin.ext h)) with hlt | hgt
            · rw [ih (c : ℕ) hlt c.isLt, mul_zero]
            · rw [lanczosTridiag_apply_of_off_tridiag A b (lanczosGrade A b)
                  (Or.inr (by dsimp; omega)), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left hβ_pos.ne'
  exact hind m hm

/-- At grade $\ell$, `ℓ - 1 ≤ (lanczosTridiag A b ℓ).rank`. -/
theorem rank_lanczosTridiag_grade_ge {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) : lanczosGrade A b - 1 ≤ (lanczosTridiag A b (lanczosGrade A b)).rank := by
  set ℓ := lanczosGrade A b; have hℓ : 1 ≤ ℓ := lanczosGrade_pos hA hb
  let f : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin ℓ → ℝ) := (lanczosTridiag A b ℓ).mulVecLin
  have hker_le : Module.finrank ℝ (LinearMap.ker f) ≤ 1 := by
    let ev0 : LinearMap.ker f →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z.val ⟨0, hℓ⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ev0 := fun z₁ z₂ h12 ↦ Subtype.ext <| by
      by_contra hne
      have hsub_ker : lanczosTridiag A b ℓ *ᵥ (z₁.val - z₂.val) = 0 := by
        rw [mulVec_sub, show lanczosTridiag A b ℓ *ᵥ z₁.val = 0 from z₁.property,
          show lanczosTridiag A b ℓ *ᵥ z₂.val = 0 from z₂.property, sub_self]
      exact lanczosTridiag_grade_mulVec_eq_zero_first_ne_zero hA hb hsub_ker
        (sub_ne_zero.mpr hne) (sub_eq_zero.mpr h12)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by rw [Module.finrank_self])
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

/-- Rank dichotomy at grade $\ell$: `(lanczosTridiag A b ℓ).rank = ℓ ∨ rank = ℓ - 1`. -/
theorem rank_lanczosTridiag_grade_eq {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I}
    (hb : b ≠ 0) :
    (lanczosTridiag A b (lanczosGrade A b)).rank = lanczosGrade A b ∨
      (lanczosTridiag A b (lanczosGrade A b)).rank = lanczosGrade A b - 1 := by
  have hge := rank_lanczosTridiag_grade_ge hA hb
  have hle : (lanczosTridiag A b (lanczosGrade A b)).rank ≤ lanczosGrade A b := by
    simpa using (lanczosTridiag A b (lanczosGrade A b)).rank_le_card_width
  omega

/-- **Choi–Paige–Saunders consistency criterion (range form)**:
`IsUnit (lanczosTridiag A b (lanczosGrade A b)) ↔ b ∈ LinearMap.range A.toEuclideanLin`. -/
theorem isUnit_lanczosTridiag_grade_iff_mem_range {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    IsUnit (lanczosTridiag A b (lanczosGrade A b)) ↔ b ∈ LinearMap.range A.toEuclideanLin := by
  set ℓ := lanczosGrade A b; set T := lanczosTridiag A b ℓ; set V := lanczosBasis A b ℓ
  have hℓ : 1 ≤ ℓ := lanczosGrade_pos hA hb
  let e0 : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single ⟨0, hℓ⟩ (lanczosBeta A b 0)
  have hVe0 : V.toEuclideanLin e0 = b := lanczosBasis_toEuclideanLin_single_zero A hb hℓ
  have hAV : A * V = V * T := mul_lanczosBasis_grade hA hb
  constructor
  · intro hT
    have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
    let y : EuclideanSpace ℝ (Fin ℓ) := T⁻¹.toEuclideanLin e0
    refine ⟨V.toEuclideanLin y, ?_⟩
    have hmul : A.toEuclideanLin (V.toEuclideanLin y) = V.toEuclideanLin (T.toEuclideanLin y) := by
      have h := congr_arg (fun M : Matrix I (Fin ℓ) ℝ ↦ M.toEuclideanLin y) hAV
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using h
    have hTy : T.toEuclideanLin y = e0 := by
      change (toLpLin 2 2 T ∘ₗ toLpLin 2 2 T⁻¹) e0 = e0
      rw [← toLpLin_mul_same, mul_nonsing_inv T hdet, toLpLin_one, LinearMap.id_apply]
    rw [hmul, hTy, hVe0]
  · rintro ⟨x, hx⟩; by_contra hnot
    have hdet0 : T.det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot; exact hnot
    obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hz0 := lanczosTridiag_grade_mulVec_eq_zero_first_ne_zero hA hb hz hz_ne
    let zL : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 z
    have hAVz : A.toEuclideanLin (V.toEuclideanLin zL) = 0 := by
      have h := congr_arg (fun M : Matrix I (Fin ℓ) ℝ ↦ M.toEuclideanLin zL) hAV
      have hTz : T.toEuclideanLin zL = 0 := by
        apply WithLp.ofLp_injective 2; simpa [toEuclideanLin, toLpLin_apply, zL] using hz
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hTz, map_zero] using h
    have hinner0 : ⟪b, V.toEuclideanLin zL⟫_ℝ = 0 := by
      rw [← hx, ← inner_toEuclideanLin_symm hA, hAVz, inner_zero_right]
    have hinner_val : ⟪b, V.toEuclideanLin zL⟫_ℝ = lanczosBeta A b 0 * z ⟨0, hℓ⟩ := by
      have hdot : (V *ᵥ zL.ofLp) ⬝ᵥ (V *ᵥ e0.ofLp) = zL.ofLp ⬝ᵥ e0.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
          transpose_lanczosBasis_mul_self hA hb le_rfl, one_mulVec]
      calc ⟪b, V.toEuclideanLin zL⟫_ℝ = ⟪V.toEuclideanLin zL, V.toEuclideanLin e0⟫_ℝ := by
            rw [real_inner_comm, hVe0]
        _ = (V *ᵥ zL.ofLp) ⬝ᵥ (V *ᵥ e0.ofLp) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial, toEuclideanLin, toLpLin_apply, dotProduct_comm]
        _ = zL.ofLp ⬝ᵥ e0.ofLp := hdot
        _ = lanczosBeta A b 0 * z ⟨0, hℓ⟩ := by
            simp only [dotProduct, e0, zL, EuclideanSpace.single, PiLp.ofLp_single,
              Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              mul_comm]
    exact mul_ne_zero (by rw [lanczosBeta_zero]; exact norm_ne_zero_iff.mpr hb) hz0
      (hinner_val.symm.trans hinner0)

/-- **Choi–Paige–Saunders consistency criterion (existence form)**:
`IsUnit (lanczosTridiag A b (lanczosGrade A b)) ↔ ∃ x, A.toEuclideanLin x = b`. -/
theorem isUnit_lanczosTridiag_grade_iff_exists_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    IsUnit (lanczosTridiag A b (lanczosGrade A b)) ↔ ∃ x, A.toEuclideanLin x = b :=
  isUnit_lanczosTridiag_grade_iff_mem_range hA hb
end LanczosTheory

/-! ### 5. Concrete `Fin 3` Consistent and Inconsistent Witnesses -/

section FinThreeWitness

private lemma lanczosGrade_eq_finrank_krylovSubmodule {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) {b : EuclideanSpace ℝ I} (hb : b ≠ 0) :
    lanczosGrade A b = Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin b) := by
  rw [← krylovSubspace_lanczosGrade_eq_krylovSubmodule hA hb,
    ← range_lanczosBasis_toEuclideanLin hA hb le_rfl]
  have hinj : Function.Injective (lanczosBasis A b (lanczosGrade A b)).toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2
      ((isUnitaryCols_lanczosBasis hA hb le_rfl).mulVec_injective (congr_arg WithLp.ofLp hxy))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]

/-- Concrete `Fin 3` witnesses separating consistent full-grade symmetric Lanczos (`diag(1, 2, 3)`
with `b = (1, 1, 1)`, grade `3`, invertible `T_3`) from inconsistent rank-deficient symmetric
Lanczos (`diag(1, 0, 0)` with `b = (1, 1, 0)`, grade `2`, singular `T_2` of rank `1`). -/
theorem exists_lanczos_consistent_and_inconsistent_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.IsSymm ∧ b ≠ 0 ∧ lanczosGrade A b = 3 ∧ IsUnit (lanczosTridiag A b 3)) ∧
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      A.IsSymm ∧ b ≠ 0 ∧ lanczosGrade A b = 2 ∧
        ¬ IsUnit (lanczosTridiag A b 2) ∧ (lanczosTridiag A b 2).rank = 1) := by
  constructor
  · let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 3
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    have hA : A.IsSymm := diagonal_transpose d
    have hb : b ≠ 0 := fun h ↦ by simpa [b] using congr_fun (congr_arg WithLp.ofLp h) 0
    have hpow : ∀ m : ℕ, (A.toEuclideanLin ^ m) b = WithLp.toLp 2 (fun i : Fin 3 ↦ d i ^ m) := by
      intro m; induction m with
      | zero => apply WithLp.ofLp_injective 2; ext i; simp [b]
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]; apply WithLp.ofLp_injective 2; ext i
        simp [A, toEuclideanLin, toLpLin_apply, mulVec_diagonal, pow_succ']
    have hli : LinearIndependent ℝ (fun j : Fin 3 ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
      have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
      have h2 := congr_fun (congr_arg WithLp.ofLp hc) 2
      simp only [Fin.sum_univ_three, hpow, d, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1 h2
      norm_num at h0 h1 h2
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by linarith
      intro j; fin_cases j <;> assumption
    have hgrade : lanczosGrade A b = 3 := by
      have hle : lanczosGrade A b ≤ 3 := by simpa using lanczosGrade_le_card hA hb
      have hsub : Submodule.span ℝ (Set.range fun j : Fin 3 ↦ (A.toEuclideanLin ^ (j : ℕ)) b) ≤
          Module.End.krylovSubmodule A.toEuclideanLin b :=
        Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Module.End.pow_apply_mem_krylovSubmodule _ _ j
      have hge : 3 ≤ lanczosGrade A b := by
        rw [lanczosGrade_eq_finrank_krylovSubmodule hA hb]
        calc 3 = Module.finrank ℝ (Submodule.span ℝ
              (Set.range fun j : Fin 3 ↦ (A.toEuclideanLin ^ (j : ℕ)) b)) := by
              rw [finrank_span_eq_card hli, Fintype.card_fin]
          _ ≤ Module.finrank ℝ (Module.End.krylovSubmodule A.toEuclideanLin b) :=
              Submodule.finrank_mono hsub
      exact le_antisymm hle hge
    have hunit : IsUnit (lanczosTridiag A b 3) := by
      have hmem : b ∈ LinearMap.range A.toEuclideanLin := by
        refine ⟨WithLp.toLp 2 (fun i : Fin 3 ↦ (d i)⁻¹), ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        fin_cases i <;> simp [A, b, d, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
      have hu := (isUnit_lanczosTridiag_grade_iff_mem_range hA hb).mpr hmem
      exact (congrArg (fun n ↦ IsUnit (lanczosTridiag A b n)) hgrade).mp hu
    exact ⟨A, b, hA, hb, hgrade, hunit⟩
  · let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal d
    let b : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 ∨ i = 1 then 1 else 0)
    have hA : A.IsSymm := diagonal_transpose d
    have hb : b ≠ 0 := fun h ↦ by simpa [b] using congr_fun (congr_arg WithLp.ofLp h) 0
    have hAb : A.toEuclideanLin b = WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else 0) := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [A, b, d, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
    have hAAb : A.toEuclideanLin (A.toEuclideanLin b) = A.toEuclideanLin b := by
      rw [hAb]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [A, d, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
    have hpow_ge : ∀ m : ℕ, 1 ≤ m → (A.toEuclideanLin ^ m) b = A.toEuclideanLin b := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
          change (A.toEuclideanLin ^ (m + 2)) b = A.toEuclideanLin b
          rw [pow_succ', mul_apply_eq_comp, ih (Nat.succ_pos m), hAAb]
    have hkrylov : Module.End.krylovSubmodule A.toEuclideanLin b =
        Submodule.span ℝ (Set.range ![b, A.toEuclideanLin b]) := by
      refine le_antisymm ?_ ?_
      · rw [Module.End.krylovSubmodule_def, Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        cases m with
        | zero => exact Submodule.subset_span ⟨0, rfl⟩
        | succ m =>
          change (A.toEuclideanLin ^ (m + 1)) b ∈ _
          rw [hpow_ge (m + 1) (Nat.succ_pos m)]; exact Submodule.subset_span ⟨1, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact Module.End.mem_krylovSubmodule_self _ _
        · simpa using Module.End.pow_apply_mem_krylovSubmodule A.toEuclideanLin b 1
    have hli : LinearIndependent ℝ ![b, A.toEuclideanLin b] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
      have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hAb, b,
        WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
      norm_num at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro j; fin_cases j <;> assumption
    have hgrade : lanczosGrade A b = 2 := by
      rw [lanczosGrade_eq_finrank_krylovSubmodule hA hb, hkrylov, finrank_span_eq_card hli,
        Fintype.card_fin]
    have hnot_unit : ¬ IsUnit (lanczosTridiag A b 2) := by
      have hnot_mem : b ∉ LinearMap.range A.toEuclideanLin := by
        rintro ⟨x, hx⟩
        have h1 := congr_fun (congr_arg WithLp.ofLp hx) 1
        simp [A, b, d, toEuclideanLin, toLpLin_apply, mulVec_diagonal] at h1
      have hnu := mt (isUnit_lanczosTridiag_grade_iff_mem_range hA hb).mp hnot_mem
      exact (congrArg (fun n ↦ ¬ IsUnit (lanczosTridiag A b n)) hgrade).mp hnu
    have hrank : (lanczosTridiag A b 2).rank = 1 := by
      have hdich := rank_lanczosTridiag_grade_eq hA hb
      rw [hgrade] at hdich
      rcases hdich with h2 | h1
      · exfalso; apply hnot_unit
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
        have hrn := LinearMap.finrank_range_add_finrank_ker (lanczosTridiag A b 2).mulVecLin
        rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin] at hrn
        have hinj : Function.Injective (lanczosTridiag A b 2).mulVecLin :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        obtain ⟨z, hz_ne, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        exact hz_ne (hinj (by simpa using hz))
      · exact h1
    exact ⟨A, b, hA, hb, hgrade, hnot_unit, hrank⟩
end FinThreeWitness

end Matrix

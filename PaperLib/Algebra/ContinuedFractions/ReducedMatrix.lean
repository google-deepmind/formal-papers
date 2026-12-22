module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Karpenkov Step Matrices, Odd Regular Continued Fractions, and Reduced `GL(2, ℤ)` Matrices

Develops Karpenkov continued-fraction step and transfer matrices over arbitrary semirings and
rings, finite rational continued-fraction evaluation and canonical odd-length regular continued
fractions, and the semigroup and intrinsic entry characterization of reduced `GL(2, ℤ)` matrices.

## Main declarations

- **Karpenkov step and transfer matrices**: `GenContFract.swapMatrix`,
  `GenContFract.cfStepMatrix`, `GenContFract.cfMatrixProd`, `GenContFract.cfStepMatrixGL`,
  `GenContFract.cfMatrixProdGL`, `GenContFract.cfMatrixProd_eq_conj_continuantMatrix`,
  `GenContFract.cfMatrixProd_one_one`, `GenContFract.cfMatrixProd_zero_one`,
  `GenContFract.cfMatrixProd_one_zero`, `GenContFract.cfMatrixProd_zero_zero`,
  `GenContFract.cfMatrixProd_pow`, `GenContFract.transpose_cfMatrixProd`,
  `GenContFract.det_cfMatrixProd`, `GenContFract.isUnit_det_cfMatrixProd`.
- **Finite rational continued fractions and odd-length expansion**: `GenContFract.evalCF`,
  `GenContFract.evalCF_append_singleton_evalCF`, `GenContFract.evalCF_map_mul_of_sq_eq_one`,
  `GenContFract.IsOddRegularCF`, `GenContFract.regularCF`, `GenContFract.oddRegularCF`,
  `GenContFract.isOddRegularCF_oddRegularCF`, `GenContFract.evalCF_oddRegularCF`,
  `GenContFract.oddRegularCF_unique`, `GenContFract.oddRegularCF_eq_iff`,
  `GenContFract.oddRegularCF_int`, `GenContFract.evalCF_eq_continuant_div`.
- **Reduced `GL(2, ℤ)` matrices and injectivity**: `GenContFract.IsPosNonemptyList`,
  `GenContFract.IsReducedMatrix`, `GenContFract.isReducedMatrix_iff_entries`,
  `GenContFract.cfMatrixProd_injective_of_pos`, `GenContFract.cfMatrixProd_sq_injective_of_pos`,
  `GenContFract.IsReducedMatrix.mul`, `GenContFract.IsReducedMatrix.transpose`,
  `GenContFract.IsReducedMatrix.trace_pos`, `GenContFract.IsReducedMatrix.det_eq_one_or_neg_one`.
- **Witnesses**: `GenContFract.cfMatrixProd_one_two_witness`,
  `GenContFract.not_isReducedMatrix_one_witness`,
  `GenContFract.oddRegularCF_seven_fifths_witness`.

## References

* Vladimir V. Kisil, *Remark on Continued Fractions, Moebius Transformations and Cycles*,
  arXiv:1412.1457 (2014) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace GenContFract

/-! ### 1. Swap Matrix and Karpenkov Step / Transfer Matrices -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The `2 × 2` swap matrix `[[0, 1], [1, 0]]` over a semiring `R`. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

theorem swapMatrix_def :
    (swapMatrix : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by rfl

@[simp, grind =] theorem swapMatrix_zero_zero : (swapMatrix : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 :=
  by rfl

@[simp, grind =] theorem swapMatrix_zero_one : (swapMatrix : Matrix (Fin 2) (Fin 2) R) 0 1 = 1 :=
  by rfl

@[simp, grind =] theorem swapMatrix_one_zero : (swapMatrix : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 :=
  by rfl

@[simp, grind =] theorem swapMatrix_one_one : (swapMatrix : Matrix (Fin 2) (Fin 2) R) 1 1 = 0 :=
  by rfl

@[simp] theorem swapMatrix_mul_swapMatrix :
    (swapMatrix : Matrix (Fin 2) (Fin 2) R) * swapMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem swapMatrix_transpose : (swapMatrix : Matrix (Fin 2) (Fin 2) R)ᵀ = swapMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` Karpenkov continued-fraction step matrix `[[0, 1], [1, a]]` over a semiring `R`. -/
def cfStepMatrix (a : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => a

theorem cfStepMatrix_def (a : R) :
    cfStepMatrix a =
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => a := by rfl

@[simp, grind =] theorem cfStepMatrix_zero_zero (a : R) : cfStepMatrix a 0 0 = 0 := by rfl

@[simp, grind =] theorem cfStepMatrix_zero_one (a : R) : cfStepMatrix a 0 1 = 1 := by rfl

@[simp, grind =] theorem cfStepMatrix_one_zero (a : R) : cfStepMatrix a 1 0 = 1 := by rfl

@[simp, grind =] theorem cfStepMatrix_one_one (a : R) : cfStepMatrix a 1 1 = a := by rfl

/-- Conjugating `simpStepMatrix a` by `swapMatrix` yields `cfStepMatrix a`. -/
theorem cfStepMatrix_eq_conj_simpStepMatrix (a : R) :
    cfStepMatrix a = swapMatrix * simpStepMatrix a * swapMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Ordered product of Karpenkov step matrices `[[0, 1], [1, aᵢ]]` along a finite list `l`. -/
def cfMatrixProd (l : List R) : Matrix (Fin 2) (Fin 2) R := (l.map cfStepMatrix).prod

theorem cfMatrixProd_def (l : List R) : cfMatrixProd l = (l.map cfStepMatrix).prod := by rfl

@[simp, grind =] theorem cfMatrixProd_nil : cfMatrixProd ([] : List R) = 1 := by rfl

@[simp, grind =] theorem cfMatrixProd_cons (a : R) (l : List R) :
    cfMatrixProd (a :: l) = cfStepMatrix a * cfMatrixProd l := by simp [cfMatrixProd]

@[grind =] theorem cfMatrixProd_singleton (a : R) : cfMatrixProd [a] = cfStepMatrix a := by
  simp [cfMatrixProd]

@[simp, grind =] theorem cfMatrixProd_append (l₁ l₂ : List R) :
    cfMatrixProd (l₁ ++ l₂) = cfMatrixProd l₁ * cfMatrixProd l₂ := by
  simp [cfMatrixProd, List.prod_append]

/-- Bridge identity: `cfMatrixProd l` is conjugate to `continuantMatrix l` by `swapMatrix`. -/
theorem cfMatrixProd_eq_conj_continuantMatrix (l : List R) :
    cfMatrixProd l = swapMatrix * continuantMatrix l * swapMatrix := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [cfMatrixProd_cons, cfStepMatrix_eq_conj_simpStepMatrix, ih, continuantMatrix_cons]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc swapMatrix swapMatrix, swapMatrix_mul_swapMatrix, Matrix.one_mul]

private lemma swapMatrix_conj_apply (M : Matrix (Fin 2) (Fin 2) R) :
    (swapMatrix * M * swapMatrix : Matrix (Fin 2) (Fin 2) R) 1 1 = M 0 0 ∧
      (swapMatrix * M * swapMatrix : Matrix (Fin 2) (Fin 2) R) 0 1 = M 1 0 ∧
      (swapMatrix * M * swapMatrix : Matrix (Fin 2) (Fin 2) R) 1 0 = M 0 1 ∧
      (swapMatrix * M * swapMatrix : Matrix (Fin 2) (Fin 2) R) 0 0 = M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `(1, 1)` entry of `cfMatrixProd l` equals the Euler continuant `continuant l`. -/
@[simp, grind =] theorem cfMatrixProd_one_one (l : List R) : cfMatrixProd l 1 1 = continuant l := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, (swapMatrix_conj_apply _).1,
    continuantMatrix_zero_zero]

/-- The `(0, 1)` entry of `cfMatrixProd (a :: l)` equals `continuant l`. -/
@[grind =] theorem cfMatrixProd_zero_one (a : R) (l : List R) :
    cfMatrixProd (a :: l) 0 1 = continuant l := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, (swapMatrix_conj_apply _).2.1,
    continuantMatrix_one_zero]

/-- The `(1, 0)` entry of `cfMatrixProd (l ++ [z])` equals `continuant l`. -/
@[grind =] theorem cfMatrixProd_one_zero (l : List R) (z : R) :
    cfMatrixProd (l ++ [z]) 1 0 = continuant l := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, (swapMatrix_conj_apply _).2.2.1,
    continuantMatrix_zero_one]

/-- The `(0, 0)` entry of `cfMatrixProd (a :: l ++ [z])` equals `continuant l`. -/
@[grind =] theorem cfMatrixProd_zero_zero (a : R) (l : List R) (z : R) :
    cfMatrixProd (a :: l ++ [z]) 0 0 = continuant l := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, (swapMatrix_conj_apply _).2.2.2,
    continuantMatrix_one_one]

/-- Powers of `cfMatrixProd l` correspond to repeated concatenation `(List.replicate n l).flatten`.
-/
theorem cfMatrixProd_pow (l : List R) (n : ℕ) :
    cfMatrixProd l ^ n = cfMatrixProd (List.replicate n l).flatten := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, cfMatrixProd_append]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem transpose_cfStepMatrix (a : R) : (cfStepMatrix a)ᵀ = cfStepMatrix a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Over a commutative semiring `R`, transposing `cfMatrixProd l` reverses `l`. -/
theorem transpose_cfMatrixProd (l : List R) : (cfMatrixProd l)ᵀ = cfMatrixProd l.reverse := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, cfMatrixProd_eq_conj_continuantMatrix,
    Matrix.transpose_mul, Matrix.transpose_mul, swapMatrix_transpose,
    transpose_continuantMatrix, Matrix.mul_assoc]

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-- The Karpenkov step matrix `cfStepMatrix a` as an explicit element of `GL (Fin 2) R`, with
inverse `[[-a, 1], [1, 0]]`. -/
def cfStepMatrixGL (a : R) : GL (Fin 2) R where
  val := cfStepMatrix a
  inv := Matrix.of fun i j ↦ match i, j with | 0, 0 => -a | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem coe_cfStepMatrixGL (a : R) :
    (cfStepMatrixGL a : Matrix (Fin 2) (Fin 2) R) = cfStepMatrix a := by rfl

/-- The ordered product `cfMatrixProd l` lifted to `GL (Fin 2) R`. -/
def cfMatrixProdGL (l : List R) : GL (Fin 2) R := (l.map cfStepMatrixGL).prod

theorem cfMatrixProdGL_def (l : List R) : cfMatrixProdGL l = (l.map cfStepMatrixGL).prod := by rfl

@[simp, grind =] theorem cfMatrixProdGL_nil : cfMatrixProdGL ([] : List R) = 1 := by rfl

@[simp, grind =] theorem cfMatrixProdGL_cons (a : R) (l : List R) :
    cfMatrixProdGL (a :: l) = cfStepMatrixGL a * cfMatrixProdGL l := by simp [cfMatrixProdGL]

@[simp, grind =] theorem cfMatrixProdGL_append (l₁ l₂ : List R) :
    cfMatrixProdGL (l₁ ++ l₂) = cfMatrixProdGL l₁ * cfMatrixProdGL l₂ := by
  simp [cfMatrixProdGL, List.prod_append]

@[simp, grind =] theorem coe_cfMatrixProdGL (l : List R) :
    (cfMatrixProdGL l : Matrix (Fin 2) (Fin 2) R) = cfMatrixProd l := by
  induction l with | nil => rfl | cons _ _ ih => simp [cfMatrixProdGL_cons, cfMatrixProd_cons, ih]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

@[simp] theorem det_swapMatrix : (swapMatrix : Matrix (Fin 2) (Fin 2) R).det = -1 := by
  rw [Matrix.det_fin_two]; simp

@[simp] theorem det_cfStepMatrix (a : R) : (cfStepMatrix a).det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- Over a commutative ring `R`, the determinant of `cfMatrixProd l` equals `(-1) ^ l.length`. -/
@[simp] theorem det_cfMatrixProd (l : List R) : (cfMatrixProd l).det = (-1 : R) ^ l.length := by
  rw [cfMatrixProd_eq_conj_continuantMatrix, Matrix.det_mul, Matrix.det_mul, det_swapMatrix,
    det_continuantMatrix]; ring

/-- The determinant of `cfMatrixProd l` is always a unit in any commutative ring `R`. -/
theorem isUnit_det_cfMatrixProd (l : List R) : IsUnit (cfMatrixProd l).det := by
  rw [det_cfMatrixProd]; exact isUnit_neg_one.pow l.length

end CommRing

/-! ### 2. Finite Continued-Fraction Evaluation and Canonical Odd-Length Expansion -/

section EvalCF

variable {K : Type*} [DivisionRing K]

/-- Evaluates a finite list `[a₀, …, aₖ]` in a division ring `K` as the continued fraction
`a₀ + (a₁ + ⋯ + aₖ⁻¹)⁻¹`, with `[] ↦ 0`. -/
def evalCF : List K → K
  | [] => 0
  | [a] => a
  | a :: b :: rest => a + (evalCF (b :: rest))⁻¹

theorem evalCF_def (l : List K) :
    evalCF l = match l with
      | [] => 0 | [a] => a | a :: b :: rest => a + (evalCF (b :: rest))⁻¹ := by
  cases l with | nil => rfl | cons _ rest => cases rest <;> rfl

@[simp, grind =] theorem evalCF_nil : evalCF ([] : List K) = 0 := by rfl

@[simp, grind =] theorem evalCF_singleton (a : K) : evalCF [a] = a := by rfl

@[simp, grind =] theorem evalCF_cons_cons (a b : K) (rest : List K) :
    evalCF (a :: b :: rest) = a + (evalCF (b :: rest))⁻¹ := by rfl

/-- Tail-collapsing identity: for any prefix `l₁` and nonempty tail `l₂` in a division ring `K`,
`evalCF (l₁ ++ [evalCF l₂]) = evalCF (l₁ ++ l₂)`. -/
theorem evalCF_append_singleton_evalCF (l₁ : List K) {l₂ : List K} (hl₂ : l₂ ≠ []) :
    evalCF (l₁ ++ [evalCF l₂]) = evalCF (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl hl₂
      | cons b tl => simp
    | cons b tl =>
      simp only [List.cons_append, evalCF_cons_cons]
      rw [show evalCF (b :: (tl ++ [evalCF l₂])) = evalCF (b :: (tl ++ l₂)) by
        simpa [List.cons_append] using ih]

/-- Involutive sign-scaling law for `evalCF`: over a field `F`, if `δ ^ 2 = 1`, then multiplying
every partial quotient of `l` by `δ` multiplies `evalCF l` by `δ`. -/
theorem evalCF_map_mul_of_sq_eq_one {F : Type*} [Field F] {δ : F} (hδ : δ ^ 2 = 1) :
    ∀ l : List F, evalCF (l.map (δ * ·)) = δ * evalCF l
  | [] => by simp
  | [a] => by simp
  | a :: b :: rest => by
    have hδ_inv : δ⁻¹ = δ := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    have ih := evalCF_map_mul_of_sq_eq_one hδ (b :: rest)
    simp only [List.map_cons, evalCF_cons_cons] at ih ⊢
    rw [ih, mul_inv, hδ_inv, mul_add]

end EvalCF

section OddRegularCF

/-- Predicate characterizing canonical odd-length regular continued fraction expansions: `l` has
odd length and every partial quotient after the head is strictly positive. -/
def IsOddRegularCF (l : List ℤ) : Prop :=
  Odd l.length ∧ ∀ i (hi : i < l.length), 0 < i → 0 < l[i]

theorem isOddRegularCF_def (l : List ℤ) :
    IsOddRegularCF l ↔ Odd l.length ∧ ∀ i (hi : i < l.length), 0 < i → 0 < l[i] := Iff.rfl

@[simp] theorem isOddRegularCF_singleton (a : ℤ) : IsOddRegularCF [a] :=
  ⟨⟨0, by simp⟩, fun _ hi _ ↦ by simp at hi; omega⟩

theorem isOddRegularCF_cons_cons_iff {a b : ℤ} {rest : List ℤ} :
    IsOddRegularCF (a :: b :: rest) ↔ 0 < b ∧ (∀ x ∈ rest, 0 < x) ∧ Odd rest.length := by
  refine ⟨fun ⟨⟨k, hk⟩, hpos⟩ ↦ ⟨hpos 1 (by simp) (by omega), fun x hx ↦ ?_,
    ⟨k - 1, by simp at hk; omega⟩⟩, fun ⟨hb, hrest, ⟨k, hk⟩⟩ ↦ ⟨⟨k + 1, by simp [hk]; omega⟩,
    fun i hi _ ↦ ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact hpos (j + 2) (by simp; omega) (by omega)
  · rcases i with _ | _ | m
    · omega
    · simpa using hb
    · exact hrest _ (List.getElem_mem (by simp at hi; omega))

theorem isOddRegularCF_cons_cons_cons_iff {a b c : ℤ} {rest : List ℤ} :
    IsOddRegularCF (a :: b :: c :: rest) ↔ 0 < b ∧ 0 < c ∧ IsOddRegularCF (c :: rest) := by
  rw [isOddRegularCF_cons_cons_iff, isOddRegularCF_def]
  refine ⟨fun ⟨hb, hcr, hodd⟩ ↦ ⟨hb, hcr c List.mem_cons_self, hodd, fun i hi _ ↦ ?_⟩,
    fun ⟨hb, hc, hodd, hrest⟩ ↦ ⟨hb, fun x hx ↦ ?_, hodd⟩⟩
  · rcases i with _ | j
    · omega
    · exact hcr _ (List.mem_cons_of_mem c (List.getElem_mem (by simp at hi; omega)))
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
      exact hrest (j + 1) (by simp; omega) (by omega)

/-- Evaluating any nonempty list of strictly positive integers in `ℚ` gives a strictly positive
rational. -/
theorem evalCF_pos_of_pos :
    ∀ {l : List ℤ}, l ≠ [] → (∀ a ∈ l, 0 < a) → 0 < evalCF (l.map (Int.cast : ℤ → ℚ))
  | [], hl, _ => absurd rfl hl
  | [a], _, hpos => by simpa using (Int.cast_pos (R := ℚ)).mpr (hpos a List.mem_cons_self)
  | a :: b :: rest, _, hpos => by
    have ha : (0 : ℚ) < a := Int.cast_pos.mpr (hpos a List.mem_cons_self)
    have htail := evalCF_pos_of_pos (List.cons_ne_nil b rest)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, evalCF_cons_cons] at htail ⊢
    linarith [inv_pos.mpr htail]

/-- If `l` has length at least `2` and all entries after the head are positive, then
`(l[0] : ℚ) < evalCF (l.map Int.cast)`. -/
theorem evalCF_gt_head_of_pos {l : List ℤ} (hlen : 2 ≤ l.length)
    (hpos : ∀ i (hi : i < l.length), 0 < i → 0 < l[i]) :
    (l[0]'(by omega) : ℚ) < evalCF (l.map (Int.cast : ℤ → ℚ)) := by
  match l with
  | [] | [_] => simp at hlen
  | a :: b :: rest =>
    have htail := evalCF_pos_of_pos (List.cons_ne_nil b rest) (fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hpos (j + 1) (by simp at hj ⊢; omega) (by omega))
    simp only [List.getElem_cons_zero, List.map_cons, evalCF_cons_cons] at htail ⊢
    linarith [inv_pos.mpr htail]

private lemma evalCF_bounds_of_pos {a b : ℤ} {rest : List ℤ}
    (hb : 0 < b) (hrest : ∀ x ∈ rest, 0 < x) (hne1 : ¬ (rest = [] ∧ b = 1)) :
    (a : ℚ) < evalCF ((a :: b :: rest).map (Int.cast : ℤ → ℚ)) ∧
      evalCF ((a :: b :: rest).map (Int.cast : ℤ → ℚ)) < (a : ℚ) + 1 := by
  have hgt : (a : ℚ) < evalCF ((a :: b :: rest).map (Int.cast : ℤ → ℚ)) := by
    simpa using evalCF_gt_head_of_pos (l := a :: b :: rest) (by simp) (fun i hi _ ↦ by
      rcases i with _ | _ | m
      · omega
      · simpa using hb
      · exact hrest _ (List.getElem_mem (by simp at hi; omega)))
  have hbr_gt1 : (1 : ℚ) < evalCF ((b :: rest).map (Int.cast : ℤ → ℚ)) := by
    cases rest with
    | nil =>
      have : 2 ≤ b := by have : b ≠ 1 := fun h ↦ hne1 ⟨rfl, h⟩; omega
      simpa using (by exact_mod_cast this : (1 : ℚ) < b)
    | cons c tl =>
      have hbc : (b : ℚ) < evalCF ((b :: c :: tl).map (Int.cast : ℤ → ℚ)) := by
        simpa using evalCF_gt_head_of_pos (l := b :: c :: tl) (by simp) (fun i hi _ ↦ by
          rcases i with _ | j
          · omega
          · exact hrest _ (List.getElem_mem (by simp only [List.length_cons] at hi ⊢; omega)))
      have : (1 : ℚ) ≤ b := by exact_mod_cast hb
      linarith
  refine ⟨hgt, ?_⟩
  simp only [List.map_cons, evalCF_cons_cons] at hbr_gt1 ⊢
  linarith [(inv_lt_one₀ (by linarith)).mpr hbr_gt1]

private lemma floor_evalCF_of_isOddRegularCF {a : ℤ} {rest : List ℤ}
    (h : IsOddRegularCF (a :: rest)) :
    ⌊evalCF ((a :: rest).map (Int.cast : ℤ → ℚ))⌋ = a := by
  match rest with
  | [] => simp
  | [_] => rcases h.1 with ⟨k, hk⟩; simp at hk
  | b :: c :: tl =>
    obtain ⟨hb, hc, hodd⟩ := isOddRegularCF_cons_cons_cons_iff.mp h
    have hctl : ∀ x ∈ c :: tl, 0 < x := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
        exact hodd.2 (j + 1) (by simp; omega) (by omega)
    have hbd := evalCF_bounds_of_pos (a := a) hb hctl (by simp)
    exact Int.floor_eq_iff.mpr ⟨hbd.1.le, hbd.2⟩

private lemma rat_inv_sub_floor_den_lt {q : ℚ} (hq : q - (⌊q⌋ : ℚ) ≠ 0) :
    (q - (⌊q⌋ : ℚ))⁻¹.den < q.den := by
  set r : ℚ := q - (⌊q⌋ : ℚ)
  have hr_pos : 0 < r := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q) (Ne.symm (sub_ne_zero.mp hq)))
  have hr_lt : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q)
  have hden_le : r.den ≤ q.den := Nat.le_of_dvd q.den_pos (by simp [r])
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hlt_q : (r.num : ℚ) < (r.den : ℚ) :=
    (div_lt_one (Nat.cast_pos.mpr r.den_pos)).mp (by rwa [Rat.num_div_den])
  have hnum_lt : r.num < (r.den : ℤ) := Int.cast_lt (R := ℚ).mp (by simpa using hlt_q)
  have hinv_den : r⁻¹.den = r.num.natAbs := Rat.den_inv_of_ne_zero hq
  omega

/-- Standard computable regular continued-fraction expansion of `q : ℚ`, terminating with last
partial quotient `≥ 2` whenever `q ∉ ℤ`. -/
def regularCF (q : ℚ) : List ℤ :=
  if q - (⌊q⌋ : ℚ) = 0 then [⌊q⌋] else ⌊q⌋ :: regularCF (q - (⌊q⌋ : ℚ))⁻¹
termination_by q.den
decreasing_by exact rat_inv_sub_floor_den_lt ‹_›

theorem regularCF_def (q : ℚ) :
    regularCF q = if q - (⌊q⌋ : ℚ) = 0 then [⌊q⌋] else ⌊q⌋ :: regularCF (q - (⌊q⌋ : ℚ))⁻¹ := by
  rw [regularCF]

theorem regularCF_ne_nil (q : ℚ) : regularCF q ≠ [] := by rw [regularCF_def]; split_ifs <;> simp

private lemma regularCF_spec (q : ℚ) :
    evalCF ((regularCF q).map (Int.cast : ℤ → ℚ)) = q ∧
      (∀ i (hi : i < (regularCF q).length), 0 < i → 0 < (regularCF q)[i]) ∧
      (2 ≤ (regularCF q).length → 2 ≤ (regularCF q).getLast (regularCF_ne_nil q)) ∧
      (1 < q → 0 < (regularCF q)[0]'(List.length_pos_iff.mpr (regularCF_ne_nil q)) ∧
        (regularCF q = [⌊q⌋] → 2 ≤ ⌊q⌋)) := by
  induction hn : q.den using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hr : q - (⌊q⌋ : ℚ) = 0
    · have hrc : regularCF q = [⌊q⌋] := by rw [regularCF_def, ite_eq_left hr]
      have hq : (⌊q⌋ : ℚ) = q := by linarith
      refine ⟨by simp [hrc, hq], fun _ hi _ ↦ by simp [hrc] at hi; omega,
        fun hlen ↦ by simp [hrc] at hlen, fun hgt ↦ ?_⟩
      have h2 : (1 : ℤ) < ⌊q⌋ := by exact_mod_cast (show (1 : ℚ) < (⌊q⌋ : ℚ) by linarith)
      exact ⟨by simp [hrc]; omega, fun _ ↦ by omega⟩
    · have hrc : regularCF q = ⌊q⌋ :: regularCF (q - (⌊q⌋ : ℚ))⁻¹ := by
        rw [regularCF_def, ite_eq_right hr]
      set r : ℚ := q - (⌊q⌋ : ℚ)
      have hr_pos : 0 < r :=
        sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q) (Ne.symm (sub_ne_zero.mp hr)))
      have hinv_gt : 1 < r⁻¹ :=
        (one_lt_inv₀ hr_pos).mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q))
      obtain ⟨heval, hpos, hlast, hhead⟩ := ih r⁻¹.den (hn ▸ rat_inv_sub_floor_den_lt hr) r⁻¹ rfl
      have hne := regularCF_ne_nil r⁻¹; obtain ⟨h0, hsing⟩ := hhead hinv_gt
      have heval_cons : evalCF ((regularCF q).map (Int.cast : ℤ → ℚ)) = q := by
        rw [hrc]; cases htail : regularCF r⁻¹ with
        | nil => exact absurd htail hne
        | cons _ _ =>
          simp only [List.map_cons, evalCF_cons_cons]
          rw [← List.map_cons, ← htail, heval, inv_inv]; linarith
      refine ⟨heval_cons, fun i hi _ ↦ ?_, fun _ ↦ ?_, fun hq1 ↦ ?_⟩
      · simp only [hrc]; rcases i with _ | _ | m
        · omega
        · simpa using h0
        · exact hpos (m + 1) (by simp [hrc] at hi; omega) (by omega)
      · rw [show (regularCF q).getLast (regularCF_ne_nil q) = (regularCF r⁻¹).getLast hne by
          simp only [hrc, List.getLast_cons hne]]
        by_cases hlen1 : 2 ≤ (regularCF r⁻¹).length
        · exact hlast hlen1
        · generalize regularCF r⁻¹ = t at hne heval hsing hlen1 ⊢
          match t with
          | [] => exact absurd rfl hne
          | [b] =>
            have hb_fl : b = ⌊r⁻¹⌋ := by
              rw [← (by simpa using heval : (b : ℚ) = r⁻¹), Int.floor_intCast]
            simpa [hb_fl] using hsing (by rw [hb_fl])
          | _ :: _ :: _ => simp at hlen1
      · have hfl : 1 ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hq1.le)
        exact ⟨by simp [hrc]; omega, fun hc ↦ absurd (List.cons.inj (hrc.symm.trans hc)).2 hne⟩

private lemma evalCF_append_split_last {K : Type*} [DivisionRing K] (l : List K) (z : K) :
    evalCF (l ++ [z - 1, 1]) = evalCF (l ++ [z]) := by
  rw [← evalCF_append_singleton_evalCF l (l₂ := [z - 1, 1]) (by simp)]
  simp

/-- Computable canonical odd-length regular continued-fraction expansion of a rational number `q`.
-/
def oddRegularCF (q : ℚ) : List ℤ :=
  let l := regularCF q
  if l.length % 2 = 1 then l else l.dropLast ++ [l.getLast (regularCF_ne_nil q) - 1, 1]

theorem oddRegularCF_def (q : ℚ) :
    oddRegularCF q =
      let l := regularCF q
      if l.length % 2 = 1 then l else l.dropLast ++ [l.getLast (regularCF_ne_nil q) - 1, 1] := by
  rfl

/-- `oddRegularCF q` is always an odd-length regular continued fraction. -/
theorem isOddRegularCF_oddRegularCF (q : ℚ) : IsOddRegularCF (oddRegularCF q) := by
  have hne := regularCF_ne_nil q; obtain ⟨_, hpos, hlast, _⟩ := regularCF_spec q
  rw [oddRegularCF_def]; dsimp only
  by_cases hodd : (regularCF q).length % 2 = 1
  · rw [ite_eq_left hodd]; exact ⟨Nat.odd_iff.mpr hodd, hpos⟩
  · rw [ite_eq_right hodd]
    have hlen2 : 2 ≤ (regularCF q).length := by have := List.length_pos_iff.mpr hne; omega
    have hlast2 : 2 ≤ (regularCF q).getLast hne := hlast hlen2
    refine ⟨by simp only [List.length_append, List.length_dropLast, List.length_cons,
      List.length_nil]; exact Nat.odd_iff.mpr (by omega), fun i hi hi0 ↦ ?_⟩
    by_cases hilt : i < (regularCF q).dropLast.length
    · rw [List.getElem_append_left hilt, List.getElem_dropLast]
      exact hpos i (by rw [List.length_dropLast] at hilt; omega) hi0
    · rw [List.getElem_append_right (by omega)]
      have hhi : i < (regularCF q).length - 1 + 2 := by simpa [List.length_dropLast] using hi
      have hdl : (regularCF q).dropLast.length = (regularCF q).length - 1 := List.length_dropLast
      rcases (by omega : i - (regularCF q).dropLast.length = 0 ∨
          i - (regularCF q).dropLast.length = 1) with h0 | h1
      · simp only [h0, List.getElem_cons_zero]; omega
      · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; omega

/-- Evaluating `oddRegularCF q` in `ℚ` recovers `q`. -/
@[simp] theorem evalCF_oddRegularCF (q : ℚ) :
    evalCF ((oddRegularCF q).map (Int.cast : ℤ → ℚ)) = q := by
  have hne := regularCF_ne_nil q; obtain ⟨heval, _, _, _⟩ := regularCF_spec q
  rw [oddRegularCF_def]; dsimp only
  by_cases hodd : (regularCF q).length % 2 = 1
  · rw [ite_eq_left hodd]; exact heval
  · rw [ite_eq_right hodd, List.map_append]
    simp only [List.map_cons, List.map_nil, Int.cast_sub, Int.cast_one]
    rw [evalCF_append_split_last, ← List.map_singleton (f := (Int.cast : ℤ → ℚ)),
      ← List.map_append, List.dropLast_append_getLast hne]
    exact heval

/-- Uniqueness of canonical odd-length regular continued fraction expansions. -/
theorem oddRegularCF_unique {l₁ l₂ : List ℤ} (h₁ : IsOddRegularCF l₁) (h₂ : IsOddRegularCF l₂)
    (heq : evalCF (l₁.map (Int.cast : ℤ → ℚ)) = evalCF (l₂.map (Int.cast : ℤ → ℚ))) :
    l₁ = l₂ := by
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ l₂ with
  | ind n ih =>
    match l₁, l₂ with
    | [], _ => exact absurd h₁.1 (by decide)
    | _, [] => exact absurd h₂.1 (by decide)
    | a₁ :: r₁, a₂ :: r₂ =>
      have ha : a₁ = a₂ := by
        rw [← floor_evalCF_of_isOddRegularCF h₁, ← floor_evalCF_of_isOddRegularCF h₂, heq]
      subst ha
      match r₁, r₂ with
      | [], [] => rfl
      | [], b₂ :: c₂ :: t₂ =>
        have hgt := evalCF_gt_head_of_pos (l := a₁ :: b₂ :: c₂ :: t₂) (by simp) h₂.2
        simp only [List.getElem_cons_zero, List.map_singleton, evalCF_singleton] at hgt heq
        linarith
      | b₁ :: c₁ :: t₁, [] =>
        have hgt := evalCF_gt_head_of_pos (l := a₁ :: b₁ :: c₁ :: t₁) (by simp) h₁.2
        simp only [List.getElem_cons_zero, List.map_singleton, evalCF_singleton] at hgt heq
        linarith
      | [_], _ => rcases h₁.1 with ⟨k, hk⟩; simp at hk
      | _, [_] => rcases h₂.1 with ⟨k, hk⟩; simp at hk
      | b₁ :: c₁ :: t₁, b₂ :: c₂ :: t₂ =>
        obtain ⟨hb₁, hc₁, hodd₁⟩ := isOddRegularCF_cons_cons_cons_iff.mp h₁
        obtain ⟨hb₂, hc₂, hodd₂⟩ := isOddRegularCF_cons_cons_cons_iff.mp h₂
        have heq_tail : evalCF ((b₁ :: c₁ :: t₁).map (Int.cast : ℤ → ℚ)) =
            evalCF ((b₂ :: c₂ :: t₂).map (Int.cast : ℤ → ℚ)) := by
          simp only [List.map_cons, evalCF_cons_cons, add_right_inj, inv_inj] at heq ⊢
          exact heq
        have hpos_of : ∀ {c : ℤ} {t : List ℤ}, IsOddRegularCF (c :: t) → ∀ x ∈ t, 0 < x :=
          fun ho x hx ↦ by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            exact ho.2 (j + 1) (by simp; omega) (by omega)
        have ht₁ := hpos_of hodd₁; have ht₂ := hpos_of hodd₂
        have hnot_int : ∀ (b c : ℤ) (t : List ℤ), 0 < c → (∀ x ∈ t, 0 < x) →
            ¬ (t = [] ∧ c = 1) →
            ∀ k : ℤ, evalCF ((b :: c :: t).map (Int.cast : ℤ → ℚ)) ≠ (k : ℚ) :=
          fun b c t hc ht hne1 k hk ↦ by
            have hbd := evalCF_bounds_of_pos (a := b) hc ht hne1
            have h1 : b < k := by exact_mod_cast (hk ▸ hbd.1)
            have h2 : k < b + 1 := by
              exact_mod_cast (show (k : ℚ) < ((b + 1 : ℤ) : ℚ) by push_cast; linarith [hk, hbd.2])
            omega
        by_cases hc1 : t₁ = [] ∧ c₁ = 1
        · rcases hc1 with ⟨rfl, rfl⟩
          have hv1 : evalCF (([b₁, 1] : List ℤ).map (Int.cast : ℤ → ℚ)) =
              ((b₁ + 1 : ℤ) : ℚ) := by simp
          by_cases hc2 : t₂ = [] ∧ c₂ = 1
          · rcases hc2 with ⟨rfl, rfl⟩
            have hv2 : evalCF (([b₂, 1] : List ℤ).map (Int.cast : ℤ → ℚ)) =
                ((b₂ + 1 : ℤ) : ℚ) := by simp
            have hb_eq : b₁ + 1 = b₂ + 1 := by
              exact_mod_cast (by linarith : ((b₁ + 1 : ℤ) : ℚ) = ((b₂ + 1 : ℤ) : ℚ))
            rw [show b₁ = b₂ by omega]
          · exact absurd (heq_tail.symm.trans hv1) (hnot_int b₂ c₂ t₂ hc₂ ht₂ hc2 (b₁ + 1))
        · by_cases hc2 : t₂ = [] ∧ c₂ = 1
          · rcases hc2 with ⟨rfl, rfl⟩
            have hv2 : evalCF (([b₂, 1] : List ℤ).map (Int.cast : ℤ → ℚ)) =
                ((b₂ + 1 : ℤ) : ℚ) := by simp
            exact absurd (heq_tail.trans hv2) (hnot_int b₁ c₁ t₁ hc₁ ht₁ hc1 (b₂ + 1))
          · have hbd₁ := evalCF_bounds_of_pos (a := b₁) hc₁ ht₁ hc1
            have hbd₂ := evalCF_bounds_of_pos (a := b₂) hc₂ ht₂ hc2
            have hb_eq : b₁ = b₂ := by
              rw [← Int.floor_eq_iff.mpr ⟨hbd₁.1.le, hbd₁.2⟩,
                ← Int.floor_eq_iff.mpr ⟨hbd₂.1.le, hbd₂.2⟩, heq_tail]
            subst hb_eq
            have heq_ct : evalCF ((c₁ :: t₁).map (Int.cast : ℤ → ℚ)) =
                evalCF ((c₂ :: t₂).map (Int.cast : ℤ → ℚ)) := by
              simp only [List.map_cons, evalCF_cons_cons, add_right_inj, inv_inj] at heq_tail ⊢
              exact heq_tail
            rw [ih (c₁ :: t₁).length (by simp [← hn]) hodd₁ hodd₂ heq_ct rfl]

/-- Characterization of `oddRegularCF q = l` via `IsOddRegularCF` and `evalCF`. -/
theorem oddRegularCF_eq_iff {q : ℚ} {l : List ℤ} :
    oddRegularCF q = l ↔ IsOddRegularCF l ∧ evalCF (l.map (Int.cast : ℤ → ℚ)) = q :=
  ⟨fun h ↦ h ▸ ⟨isOddRegularCF_oddRegularCF q, evalCF_oddRegularCF q⟩,
    fun ⟨hl, he⟩ ↦
      oddRegularCF_unique (isOddRegularCF_oddRegularCF q) hl (by rw [evalCF_oddRegularCF, he])⟩

@[simp] theorem oddRegularCF_int (n : ℤ) : oddRegularCF (n : ℚ) = [n] :=
  oddRegularCF_eq_iff.mpr ⟨isOddRegularCF_singleton n, by simp⟩

/-- Over a field `F`, `evalCF (a :: rest) = continuant (a :: rest) / continuant rest` whenever all
suffix continuants of `rest` are nonzero. -/
theorem evalCF_eq_continuant_div {F : Type*} [Field F] (a : F) {rest : List F}
    (hne : ∀ s : List F, s <:+ rest → continuant s ≠ 0) :
    evalCF (a :: rest) = continuant (a :: rest) / continuant rest := by
  induction rest generalizing a with
  | nil => simp
  | cons b tl ih =>
    have htl : ∀ s : List F, s <:+ tl → continuant s ≠ 0 :=
      fun s hs ↦ hne s (hs.trans (List.suffix_cons b tl))
    have hKbt : continuant (b :: tl) ≠ 0 := hne (b :: tl) List.suffix_rfl
    have hKt : continuant tl ≠ 0 := htl tl List.suffix_rfl
    rw [evalCF_cons_cons, ih b htl, inv_div, continuant_cons_cons]
    field_simp [hKbt, hKt]

/-- Evaluates `evalCF ((a :: rest).map Int.cast)` in `ℚ` as the continuant ratio
`K(a :: rest) / K(rest)` whenever all entries of `rest` are positive. -/
theorem evalCF_map_intCast_eq_continuant_div (a : ℤ) {rest : List ℤ}
    (hpos : ∀ x ∈ rest, 0 < x) :
    evalCF ((a :: rest).map (Int.cast : ℤ → ℚ)) =
      ((continuant (a :: rest) : ℤ) : ℚ) / ((continuant rest : ℤ) : ℚ) := by
  have hcast : ∀ l : List ℤ, continuant (l.map (Int.cast : ℤ → ℚ)) = ((continuant l : ℤ) : ℚ) :=
    fun l ↦ by simpa [Function.comp_def] using (map_continuant (Int.castRingHom ℚ) l).symm
  rw [List.map_cons, evalCF_eq_continuant_div]
  · rw [← List.map_cons, hcast, hcast]
  · rintro s ⟨p, hp⟩
    have hs_eq : s = (rest.drop p.length).map (Int.cast : ℤ → ℚ) := by
      have hd := congrArg (List.drop p.length) hp
      rwa [List.drop_left, ← List.map_drop] at hd
    rw [hs_eq, hcast]
    exact Int.cast_ne_zero.mpr
      (continuant_pos (fun x hx ↦ hpos x (List.mem_of_mem_drop hx))).ne'

end OddRegularCF

/-! ### 3. Reduced `GL(2, ℤ)` Matrices and Intrinsic Entry Characterization -/

section ReducedMatrix

/-- Predicate for nonempty lists of strictly positive integers. -/
def IsPosNonemptyList (l : List ℤ) : Prop := l ≠ [] ∧ ∀ a ∈ l, 0 < a

theorem isPosNonemptyList_def (l : List ℤ) :
    IsPosNonemptyList l ↔ l ≠ [] ∧ ∀ a ∈ l, 0 < a := Iff.rfl

@[simp] theorem isPosNonemptyList_singleton_iff (a : ℤ) : IsPosNonemptyList [a] ↔ 0 < a := by
  simp [IsPosNonemptyList]

theorem isPosNonemptyList_cons_iff {a : ℤ} {l : List ℤ} :
    IsPosNonemptyList (a :: l) ↔ 0 < a ∧ ∀ x ∈ l, 0 < x := by simp [IsPosNonemptyList]

theorem IsPosNonemptyList.one_le {l : List ℤ} (h : IsPosNonemptyList l) :
    ∀ a ∈ l, (1 : ℤ) ≤ a := fun a ha ↦ h.2 a ha

theorem IsPosNonemptyList.append {l₁ l₂ : List ℤ}
    (h₁ : IsPosNonemptyList l₁) (h₂ : IsPosNonemptyList l₂) : IsPosNonemptyList (l₁ ++ l₂) :=
  ⟨List.append_ne_nil_of_left_ne_nil h₁.1 l₂,
    fun a ha ↦ (List.mem_append.mp ha).elim (h₁.2 a) (h₂.2 a)⟩

@[simp] theorem isPosNonemptyList_reverse_iff {l : List ℤ} :
    IsPosNonemptyList l.reverse ↔ IsPosNonemptyList l := by simp [IsPosNonemptyList]

@[simp] theorem isPosNonemptyList_rotate_iff {l : List ℤ} (k : ℕ) :
    IsPosNonemptyList (l.rotate k) ↔ IsPosNonemptyList l := by
  simp [IsPosNonemptyList, List.mem_rotate]

/-- A `2 × 2` integer matrix is **reduced** if it is a nonempty product of positive Karpenkov step
matrices `[[0, 1], [1, aᵢ]]` (`aᵢ > 0`). -/
def IsReducedMatrix (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ l, IsPosNonemptyList l ∧ M = cfMatrixProd l

theorem isReducedMatrix_def (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsReducedMatrix M ↔ ∃ l, IsPosNonemptyList l ∧ M = cfMatrixProd l := Iff.rfl

private lemma cfMatrixProd_entries_of_pos {l : List ℤ} (hl : IsPosNonemptyList l) :
    IsUnit (cfMatrixProd l).det ∧ 0 ≤ cfMatrixProd l 0 0 ∧
      cfMatrixProd l 0 0 ≤ cfMatrixProd l 0 1 ∧ cfMatrixProd l 0 0 ≤ cfMatrixProd l 1 0 ∧
      cfMatrixProd l 0 1 ≤ cfMatrixProd l 1 1 ∧ cfMatrixProd l 1 0 ≤ cfMatrixProd l 1 1 ∧
      1 ≤ cfMatrixProd l 0 1 ∧ 1 ≤ cfMatrixProd l 1 0 := by
  refine ⟨isUnit_det_cfMatrixProd l, ?_⟩
  match l with
  | [] => exact absurd rfl hl.1
  | [a] =>
    have ha : 1 ≤ a := hl.2 a List.mem_cons_self
    simp only [cfMatrixProd_singleton, cfStepMatrix_zero_zero, cfStepMatrix_zero_one,
      cfStepMatrix_one_zero, cfStepMatrix_one_one]; omega
  | a :: b :: rest =>
    rcases (b :: rest).eq_nil_or_concat with hnil | ⟨m, z, hmz⟩
    · exact absurd hnil (List.cons_ne_nil b rest)
    · rw [List.concat_eq_append] at hmz
      have hl_eq : a :: b :: rest = a :: m ++ [z] := by rw [List.cons_append, hmz]
      have ha : 1 ≤ a := hl.2 a List.mem_cons_self
      have hm_le : ∀ x ∈ m, (1 : ℤ) ≤ x := fun x hx ↦ hl.2 x (by rw [hl_eq]; simp [hx])
      have hz : 1 ≤ z := hl.2 z (by rw [hl_eq]; simp)
      have hmz_le : ∀ x ∈ m ++ [z], (1 : ℤ) ≤ x := fun x hx ↦ by
        rcases List.mem_append.mp hx with hxm | hxz
        · exact hm_le x hxm
        · rw [List.mem_singleton.mp hxz]; exact hz
      have ham_le : ∀ x ∈ a :: m, (1 : ℤ) ≤ x := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (hm_le x)
      rw [hl_eq, cfMatrixProd_zero_zero, cfMatrixProd_one_zero, cfMatrixProd_one_one,
        show cfMatrixProd (a :: m ++ [z]) 0 1 = continuant (m ++ [z]) by
          rw [List.cons_append, cfMatrixProd_zero_one]]
      have hKm := one_le_continuant hm_le; have hKmz := one_le_continuant hmz_le
      have hKam := one_le_continuant ham_le
      have hlt_01_11 : continuant (m ++ [z]) < continuant (a :: m ++ [z]) := by
        rw [List.cons_append]; exact continuant_lt_cons ha (by simp) hmz_le
      have hlt_10_11 : continuant (a :: m) < continuant (a :: m ++ [z]) := by
        rw [← continuant_reverse (a :: m), ← continuant_reverse (a :: m ++ [z]),
          List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact continuant_lt_cons hz (by simp) (fun x hx ↦ ham_le x (List.mem_reverse.mp hx))
      have hle_00_10 : continuant m ≤ continuant (a :: m) := by
        cases m with
        | nil => simpa using ha
        | cons _ _ => exact (continuant_lt_cons ha (by simp) hm_le).le
      have hle_00_01 : continuant m ≤ continuant (m ++ [z]) := by
        cases m with
        | nil => simpa using hz
        | cons u v =>
          rw [← continuant_reverse (u :: v), ← continuant_reverse ((u :: v) ++ [z]),
            List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact (continuant_lt_cons hz (by simp) (fun x hx ↦ hm_le x (List.mem_reverse.mp hx))).le
      omega

/-- **Intrinsic entry characterization of reduced `GL(2, ℤ)` matrices**: a `2 × 2` integer matrix
`M` is reduced iff `det M = ±1`, `0 ≤ M 0 0 ≤ min (M 0 1) (M 1 0)`,
`max (M 0 1) (M 1 0) ≤ M 1 1`, and `1 ≤ M 0 1, M 1 0`. -/
theorem isReducedMatrix_iff_entries (M : Matrix (Fin 2) (Fin 2) ℤ) :
    IsReducedMatrix M ↔
      IsUnit M.det ∧ 0 ≤ M 0 0 ∧ M 0 0 ≤ M 0 1 ∧ M 0 0 ≤ M 1 0 ∧
        M 0 1 ≤ M 1 1 ∧ M 1 0 ≤ M 1 1 ∧ 1 ≤ M 0 1 ∧ 1 ≤ M 1 0 := by
  refine ⟨fun ⟨l, hl, hM⟩ ↦ hM ▸ cfMatrixProd_entries_of_pos hl, fun h ↦ ?_⟩
  induction hn : (M 1 1).toNat using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    obtain ⟨hdet, h00, h00_01, h00_10, h01_11, h10_11, h01, h10⟩ := h
    have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 ∨ M 0 0 * M 1 1 - M 0 1 * M 1 0 = -1 := by
      rw [← Matrix.det_fin_two]; exact Int.isUnit_iff.mp hdet
    by_cases h0 : M 0 0 = 0
    · have hprod : M 0 1 * M 1 0 = 1 := by rcases hdet_eq with hd | hd <;> nlinarith
      have h01_eq : M 0 1 = 1 := by nlinarith
      have h10_eq : M 1 0 = 1 := by nlinarith
      refine ⟨[M 1 1], (isPosNonemptyList_singleton_iff _).mpr (by omega), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h01_eq, h10_eq]
    · by_cases h1 : M 0 0 = 1
      · rcases hdet_eq with hd1 | hdm1
        · have h11_eq : M 1 1 = M 1 0 * M 0 1 + 1 := by nlinarith
          refine ⟨[M 1 0, M 0 1], by simp [IsPosNonemptyList]; omega, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two, h1, h11_eq]
        · have h11_eq : M 1 1 = M 1 0 * M 0 1 - 1 := by nlinarith
          have : 2 ≤ M 1 0 := by nlinarith
          have : 2 ≤ M 0 1 := by nlinarith
          refine ⟨[M 1 0 - 1, 1, M 0 1 - 1], by simp [IsPosNonemptyList]; omega, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two, h1, h11_eq]; ring
      · have h00_ge2 : 2 ≤ M 0 0 := by omega
        set k : ℤ := M 1 0 / M 0 0; set r : ℤ := M 1 0 % M 0 0
        have hr_eq : r = M 1 0 - k * M 0 0 := by
          have := Int.emod_add_mul_ediv (M 1 0) (M 0 0); nlinarith
        have hr_nn : 0 ≤ r := Int.emod_nonneg (M 1 0) (by omega : M 0 0 ≠ 0)
        have hr_lt : r < M 0 0 := Int.emod_lt_of_pos (M 1 0) (by omega : 0 < M 0 0)
        have hndvd : ¬ M 0 0 ∣ 1 := fun hd ↦ by have := Int.le_of_dvd (by omega) hd; omega
        have hr_ne0 : r ≠ 0 := fun hr0 ↦ hndvd <| hdet_eq.elim
          (fun _ ↦ ⟨M 1 1 - M 0 1 * k, by nlinarith⟩) (fun _ ↦ ⟨M 0 1 * k - M 1 1, by nlinarith⟩)
        have hk_pos : 1 ≤ k := by nlinarith
        have h01_gt : M 0 0 < M 0 1 := by
          by_contra hle; have : M 0 1 = M 0 0 := by omega
          exact hndvd <| hdet_eq.elim (fun _ ↦ ⟨M 1 1 - M 1 0, by nlinarith⟩)
            (fun _ ↦ ⟨M 1 0 - M 1 1, by nlinarith⟩)
        set N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ match i, j with
          | 0, 0 => r | 0, 1 => M 1 1 - k * M 0 1 | 1, 0 => M 0 0 | 1, 1 => M 0 1
        have hNdet : N.det = -M.det := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [N, Matrix.of_apply]; nlinarith
        have hN01_mul : (M 1 1 - k * M 0 1) * M 0 0 =
            r * M 0 1 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by nlinarith
        have hN01_ge_r : r ≤ M 1 1 - k * M 0 1 := by rcases hdet_eq with hd | hd <;> nlinarith
        have hN01_lt : M 1 1 - k * M 0 1 < M 0 1 := by rcases hdet_eq with hd | hd <;> nlinarith
        have h01_lt_11 : M 0 1 < M 1 1 := by
          have : 1 * M 0 1 ≤ k * M 0 1 := mul_le_mul_of_nonneg_right hk_pos (by omega)
          omega
        have hN_red : IsReducedMatrix N := by
          refine ih (N 1 1).toNat ?_ N ⟨by rw [hNdet]; exact hdet.neg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            rfl
          · simp only [N, Matrix.of_apply]; subst hn; omega
          all_goals (simp only [N, Matrix.of_apply]; omega)
        obtain ⟨l', hl', hNl'⟩ := hN_red
        refine ⟨k :: l', isPosNonemptyList_cons_iff.mpr ⟨by omega, hl'.2⟩, ?_⟩
        rw [cfMatrixProd_cons, ← hNl']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [N, Matrix.mul_apply, Fin.sum_univ_two, hr_eq]

private lemma cfMatrixProd_zero_zero_eq_zero_iff {a : List ℤ} (ha : IsPosNonemptyList a) :
    cfMatrixProd a 0 0 = 0 ↔ a.length = 1 := by
  refine ⟨fun h00 ↦ ?_, fun hlen ↦ by match a with | [_] => simp | [] | _ :: _ :: _ => simp at hlen⟩
  match a with
  | [] => exact absurd rfl ha.1
  | [_] => rfl
  | x :: y :: rest =>
    rcases (y :: rest).eq_nil_or_concat with hnil | ⟨m, z, hmz⟩
    · exact absurd hnil (List.cons_ne_nil y rest)
    · rw [List.concat_eq_append] at hmz
      have hlen_eq : x :: y :: rest = x :: m ++ [z] := by rw [List.cons_append, hmz]
      rw [hlen_eq, cfMatrixProd_zero_zero] at h00
      have := one_le_continuant (l := m) (fun u hu ↦ ha.2 u (by rw [hlen_eq]; simp [hu]))
      omega

private lemma cfMatrixProd_len_two_of_zero_zero_one {a : List ℤ}
    (ha : IsPosNonemptyList a) (h00 : cfMatrixProd a 0 0 = 1)
    (hdet : (cfMatrixProd a).det = 1) : a.length = 2 := by
  match a with
  | [] => exact absurd rfl ha.1
  | [_] => simp at h00
  | [_, _] => rfl
  | x :: y :: z :: rest =>
    rcases (z :: rest).eq_nil_or_concat with hnil | ⟨m, w, hmw⟩
    · exact absurd hnil (List.cons_ne_nil z rest)
    · rw [List.concat_eq_append] at hmw
      have heq : x :: y :: z :: rest = x :: (y :: m) ++ [w] := by simp [hmw]
      rw [heq, cfMatrixProd_zero_zero] at h00
      cases m with
      | nil =>
        rw [heq, det_cfMatrixProd, show (x :: [y] ++ [w]).length = 3 from rfl] at hdet
        norm_num at hdet
      | cons u v =>
        have hy : 1 ≤ y := ha.2 y (by simp)
        have huv : ∀ t ∈ u :: v, (1 : ℤ) ≤ t := fun t ht ↦ ha.2 t (by
          rw [heq]; rcases List.mem_cons.mp ht with rfl | htv
          · simp
          · simp [htv])
        have hKuv := one_le_continuant huv
        have hKv := one_le_continuant (fun t ht ↦ huv t (List.mem_cons_of_mem u ht))
        rw [continuant_cons_cons] at h00; nlinarith

private lemma head_eq_ediv_of_pos_len_ge_three {x u : ℤ} {a' : List ℤ}
    (ha : IsPosNonemptyList (x :: u :: a')) (ha' : a' ≠ []) :
    cfMatrixProd (x :: u :: a') 1 1 / cfMatrixProd (x :: u :: a') 0 1 = x := by
  have hua : IsPosNonemptyList (u :: a') :=
    ⟨List.cons_ne_nil u a', fun t ht ↦ ha.2 t (List.mem_cons_of_mem x ht)⟩
  have hKa' := continuant_pos (fun t ht ↦ hua.one_le t (List.mem_cons_of_mem u ht))
  have hlt := continuant_lt_cons (hua.one_le u List.mem_cons_self) ha'
    (fun t ht ↦ hua.one_le t (List.mem_cons_of_mem u ht))
  rw [cfMatrixProd_zero_one, cfMatrixProd_one_one, continuant_cons_cons, add_comm,
    Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hKa'.le hlt, zero_add]

/-- **Injectivity of `cfMatrixProd` on positive nonempty lists**. -/
theorem cfMatrixProd_injective_of_pos {a b : List ℤ}
    (ha : IsPosNonemptyList a) (hb : IsPosNonemptyList b)
    (heq : cfMatrixProd a = cfMatrixProd b) : a = b := by
  induction hn : a.length using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h00 : cfMatrixProd a 0 0 = 0
    · have ha1 := (cfMatrixProd_zero_zero_eq_zero_iff ha).mp h00
      have hb1 := (cfMatrixProd_zero_zero_eq_zero_iff hb).mp (heq ▸ h00)
      match a, b with
      | [x], [y] =>
        have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) heq
        simp only [cfMatrixProd_singleton, cfStepMatrix_one_one] at h11; rw [h11]
      | [], _ | _ :: _ :: _, _ | _, [] | _, _ :: _ :: _ => simp at ha1 hb1
    · by_cases h2 : cfMatrixProd a 0 0 = 1 ∧ (cfMatrixProd a).det = 1
      · have ha2 := cfMatrixProd_len_two_of_zero_zero_one ha h2.1 h2.2
        have hb2 := cfMatrixProd_len_two_of_zero_zero_one hb (heq ▸ h2.1) (heq ▸ h2.2)
        match a, b with
        | [x₁, y₁], [x₂, y₂] =>
          have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) heq
          have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) heq
          simp only [cfMatrixProd_cons, cfMatrixProd_nil, Matrix.mul_one, Matrix.mul_apply,
            Fin.sum_univ_two, cfStepMatrix_zero_zero, cfStepMatrix_zero_one,
            cfStepMatrix_one_zero, cfStepMatrix_one_one] at h10 h01
          rw [show x₁ = x₂ by linarith, show y₁ = y₂ by linarith]
        | [], _ | [_], _ | _ :: _ :: _ :: _, _ | _, [] | _, [_] | _, _ :: _ :: _ :: _ =>
          simp at ha2 hb2
      · have hlen_ge3 : ∀ {c : List ℤ}, IsPosNonemptyList c → cfMatrixProd c = cfMatrixProd a →
            3 ≤ c.length := fun {c} hc hca ↦ by
          by_contra hlt
          have hne0 : c.length ≠ 0 := fun hz ↦ hc.1 (List.eq_nil_of_length_eq_zero hz)
          have hne1 : c.length ≠ 1 := fun h1' ↦
            h00 (hca ▸ (cfMatrixProd_zero_zero_eq_zero_iff hc).mpr h1')
          have hlen2 : c.length = 2 := by omega
          match c with
          | [x, y] =>
            apply h2; rw [← hca]
            exact ⟨by simp [cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two], by simp⟩
          | [] | [_] | _ :: _ :: _ :: _ => simp at hlen2
        have ha_ge3 := hlen_ge3 ha rfl; have hb_ge3 := hlen_ge3 hb heq.symm
        match a, b with
        | x :: u :: a', y :: v :: b' =>
          have hxy : x = y := by
            rw [← head_eq_ediv_of_pos_len_ge_three ha (by intro h; simp [h] at ha_ge3), heq,
              head_eq_ediv_of_pos_len_ge_three hb (by intro h; simp [h] at hb_ge3)]
          subst hxy
          have htail : cfMatrixProd (u :: a') = cfMatrixProd (v :: b') := by
            have h1 : cfStepMatrix x * cfMatrixProd (u :: a') =
                cfStepMatrix x * cfMatrixProd (v :: b') := by simpa [cfMatrixProd_cons] using heq
            have hinv : (cfStepMatrixGL x).inv * cfStepMatrix x = 1 := (cfStepMatrixGL x).inv_val
            simpa only [← Matrix.mul_assoc, hinv, Matrix.one_mul] using
              congrArg ((cfStepMatrixGL x).inv * ·) h1
          have hua : IsPosNonemptyList (u :: a') :=
            ⟨List.cons_ne_nil u a', fun t ht ↦ ha.2 t (List.mem_cons_of_mem x ht)⟩
          have hvb : IsPosNonemptyList (v :: b') :=
            ⟨List.cons_ne_nil v b', fun t ht ↦ hb.2 t (List.mem_cons_of_mem x ht)⟩
          rw [ih (u :: a').length (by simp [← hn]) hua hvb htail rfl]
        | [], _ | [_], _ | _, [] | _, [_] => simp at ha_ge3 hb_ge3

/-- Injectivity of the squared Karpenkov transfer matrix on positive nonempty lists. -/
theorem cfMatrixProd_sq_injective_of_pos {a b : List ℤ}
    (ha : IsPosNonemptyList a) (hb : IsPosNonemptyList b)
    (heq : cfMatrixProd a ^ 2 = cfMatrixProd b ^ 2) : a = b := by
  have happ := cfMatrixProd_injective_of_pos (ha.append ha) (hb.append hb)
    (by simpa [sq, cfMatrixProd_append] using heq)
  have hlen : a.length = b.length := by
    have := congrArg List.length happ; simp only [List.length_append] at this; omega
  simpa [List.take_left, hlen] using congrArg (List.take a.length) happ

/-- Reduced matrices form a subsemigroup of `Matrix (Fin 2) (Fin 2) ℤ` under multiplication. -/
theorem IsReducedMatrix.mul {M N : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReducedMatrix M) (hN : IsReducedMatrix N) : IsReducedMatrix (M * N) := by
  obtain ⟨l₁, hl₁, rfl⟩ := hM; obtain ⟨l₂, hl₂, rfl⟩ := hN
  exact ⟨l₁ ++ l₂, hl₁.append hl₂, (cfMatrixProd_append l₁ l₂).symm⟩

/-- The transpose of a reduced matrix is reduced. -/
theorem IsReducedMatrix.transpose {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReducedMatrix M) : IsReducedMatrix Mᵀ := by
  obtain ⟨l, hl, rfl⟩ := hM
  exact ⟨l.reverse, isPosNonemptyList_reverse_iff.mpr hl, transpose_cfMatrixProd l⟩

/-- Every reduced matrix has strictly positive trace. -/
theorem IsReducedMatrix.trace_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsReducedMatrix M) :
    0 < M.trace := by
  obtain ⟨_, h00, _, _, h01_11, _, h01, _⟩ := (isReducedMatrix_iff_entries M).mp hM
  rw [Matrix.trace_fin_two]; omega

/-- Every reduced matrix has determinant `1` or `-1`. -/
theorem IsReducedMatrix.det_eq_one_or_neg_one {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsReducedMatrix M) : M.det = 1 ∨ M.det = -1 :=
  Int.isUnit_iff.mp ((isReducedMatrix_iff_entries M).mp hM).1

end ReducedMatrix

/-! ### 4. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete Karpenkov transfer matrix and reducedness witness on `[1, 2]`. -/
theorem cfMatrixProd_one_two_witness :
    cfMatrixProd ([1, 2] : List ℤ) =
        (Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 3) ∧
      IsReducedMatrix (cfMatrixProd ([1, 2] : List ℤ)) := by
  refine ⟨?_, ⟨[1, 2], by simp [IsPosNonemptyList], rfl⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cfMatrixProd_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative witness for `IsReducedMatrix`: the identity matrix `1` is not reduced. -/
theorem not_isReducedMatrix_one_witness : ¬ IsReducedMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [isReducedMatrix_iff_entries]; norm_num

/-- Concrete canonical odd-length continued fraction witness `oddRegularCF (7 / 5) = [1, 2, 2]`,
paired with a negative witness showing `[1, 2]` fails `IsOddRegularCF`. -/
theorem oddRegularCF_seven_fifths_witness :
    oddRegularCF (7 / 5 : ℚ) = [1, 2, 2] ∧ IsOddRegularCF ([1, 2, 2] : List ℤ) ∧
      evalCF (([1, 2, 2] : List ℤ).map (Int.cast : ℤ → ℚ)) = 7 / 5 ∧
      ¬ IsOddRegularCF ([1, 2] : List ℤ) := by
  have hodd : IsOddRegularCF ([1, 2, 2] : List ℤ) :=
    isOddRegularCF_cons_cons_cons_iff.mpr ⟨by omega, by omega, isOddRegularCF_singleton 2⟩
  have heval : evalCF (([1, 2, 2] : List ℤ).map (Int.cast : ℤ → ℚ)) = 7 / 5 := by
    simp only [List.map_cons, List.map_nil, evalCF_cons_cons, evalCF_singleton]; norm_num
  exact ⟨oddRegularCF_eq_iff.mpr ⟨hodd, heval⟩, hodd, heval, fun ⟨⟨_, hk⟩, _⟩ ↦ by simp at hk⟩

end Witnesses

end GenContFract

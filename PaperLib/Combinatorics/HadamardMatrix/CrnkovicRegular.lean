module

public import PaperLib.Combinatorics.HadamardMatrix.Basic
public import PaperLib.Analysis.EquiangularTightFrame.SkewConference
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Crnković's Regular Hadamard Matrices of Order $4p^2$

This module formalizes Crnković's (2006) explicit construction of regular Hadamard matrices
of order $4p^2$ and line sum $2p$ when $p, 2p - 1$ are prime powers with $p \equiv 3 \pmod 4$:

1. **Auxiliary skew-symmetric matrix (`Matrix.crnkovicAuxSkew`)**: for a finite field $F_p$ of
   order $p \equiv 3 \pmod 4$, the $(2p + 1) \times (2p + 1)$ matrix $T$ on `Option Fp ⊕ Fp`
   built from `Matrix.paleySkewConferenceMatrix Fp`, $I_p + Q_p$, $-(I_p + Q_p)^\top$, $\pm 1$
   border vectors, and $-Q_p$ (where $Q_p(x, y) = \chi_{F_p}(y - x)$) satisfies $T^\top = -T$,
   zero diagonal, $\pm 1$ off-diagonal entries, zero line sums, and $T T^\top = (2p + 1) I - J$.
2. **Crnković regular Hadamard matrix (`Matrix.crnkovicHadamard`)**: combining
   `Matrix.crnkovicSign` with $T$ and the symmetric Paley matrix $Q_q$ over a finite field $F_q$
   of order $q = 2p - 1$ (so $q \equiv 1 \pmod 4$ and $\chi_{F_q}(-1) = 1$) yields a regular
   Hadamard matrix of order $4p^2$ and line sum $2p$ on `Unit ⊕ ((Option Fp ⊕ Fp) × Fq)`.
3. **Prime-power existence (`Matrix.exists_isRegularHadamard_four_mul_sq_of_isPrimePow`)**:
   instantiating $F_p$ and $F_q$ with `GaloisField` produces a regular Hadamard matrix in
   `Matrix (Fin (4 * p ^ 2)) (Fin (4 * p ^ 2)) ℝ` with line sum $2p$.
4. **Concrete witnesses and sharpness**: positive instantiation at $p = 3$ ($q = 5$, order $36$,
   line sum $6$) together with negative sharpness witnesses when $p \equiv 1 \pmod 4$ or
   $|F_q| \ne 2|F_p| - 1$.

## References

* Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov, et al., *Self-dual Hadamard bent
  sequences*, arXiv:2203.16439 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Private Finite-Field Quadratic Character Helpers -/

section QuadHelpers

private lemma ringChar_ne_two_of_card_mod_two_eq_one (F : Type*) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  have he := FiniteField.even_card_of_char_two h2
  omega

private lemma quadraticChar_neg_one_of_card_mod_four_eq_three (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hp : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, not_not]
  exact hp

private lemma quadraticChar_neg_one_of_card_mod_four_eq_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 := by
  have hsq : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq

private lemma quadraticChar_sub_skew {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hp : Fintype.card F % 4 = 3) (a b : F) :
    (quadraticChar F (a - b) : ℝ) = -(quadraticChar F (b - a) : ℝ) := by
  rw [show a - b = (-1 : F) * (b - a) by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_three F hp, neg_one_mul, Int.cast_neg]

private lemma quadraticChar_sub_symm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (a b : F) :
    (quadraticChar F (a - b) : ℝ) = (quadraticChar F (b - a) : ℝ) := by
  rw [show a - b = (-1 : F) * (b - a) by ring, map_mul,
    quadraticChar_neg_one_of_card_mod_four_eq_one F hq, one_mul]

private lemma quadraticChar_real_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) :
    (quadraticChar F x : ℝ) = 1 ∨ (quadraticChar F x : ℝ) = -1 := by
  rcases quadraticChar_dichotomy hx with h | h
  · left
    rw [h, Int.cast_one]
  · right
    rw [h, Int.cast_neg, Int.cast_one]

private lemma sum_quadraticChar_sub_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x : F) :
    ∑ y : F, (quadraticChar F (y - x) : ℝ) = 0 := by
  have h0 : ∑ z : F, (quadraticChar F z : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  simpa [sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.subRight x) fun z : F ↦ (quadraticChar F z : ℝ)).trans h0

private lemma sum_quadraticChar_sub_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (y : F) :
    ∑ x : F, (quadraticChar F (y - x) : ℝ) = 0 := by
  have h0 : ∑ z : F, (quadraticChar F z : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  simpa using (Equiv.sum_comp (Equiv.subLeft y) fun z : F ↦ (quadraticChar F z : ℝ)).trans h0

private lemma sum_quadraticChar_sub_sq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : F) :
    ∑ z : F, (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - x) : ℝ) =
      (Fintype.card F : ℝ) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), sub_self,
    quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
  have hterm :
      ∑ z ∈ (Finset.univ : Finset F).erase x,
          (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - x) : ℝ) =
        ∑ _z ∈ (Finset.univ : Finset F).erase x, (1 : ℝ) :=
    Finset.sum_congr rfl fun z hz ↦ by
      have hsq : (quadraticChar F (z - x) : ℝ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
      simpa only [sq] using hsq
  rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private lemma sum_quadraticChar_mul_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ u : F, (quadraticChar F u : ℝ) * (quadraticChar F (u + d) : ℝ) = -1 := by
  have h0 : ∑ v : F, (quadraticChar F v : ℝ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  have hsplit :
      ∑ u : F, (quadraticChar F u : ℝ) * (quadraticChar F (u + d) : ℝ) =
        ∑ u ∈ (Finset.univ : Finset F).erase 0, (quadraticChar F (1 + d * u⁻¹) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← Int.cast_mul, ← map_mul,
      show u * (u + d) = u ^ 2 * (1 + d * u⁻¹) by field_simp [hu0],
      map_mul, quadraticChar_sq_one' hu0, one_mul]
  have hbij :
      ∑ u ∈ (Finset.univ : Finset F).erase 0, (quadraticChar F (1 + d * u⁻¹) : ℝ) =
        ∑ v ∈ (Finset.univ : Finset F).erase 1, (quadraticChar F v : ℝ) :=
    Finset.sum_bij (fun u _ ↦ 1 + d * u⁻¹)
      (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ mul_ne_zero hd
        (inv_ne_zero (Finset.mem_erase.mp hu).1) (by linear_combination h), Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ inv_injective (mul_left_cancel₀ hd (by linear_combination heq)))
      (fun v hv ↦ ⟨d * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd
        (inv_ne_zero (sub_ne_zero.mpr (Finset.mem_erase.mp hv).1)), Finset.mem_univ _⟩,
        by field_simp [hd, sub_ne_zero.mpr (Finset.mem_erase.mp hv).1]; ring⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, hbij]
  have hall := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun v ↦ (quadraticChar F v : ℝ)) (Finset.mem_univ (1 : F))
  rw [h0, map_one, Int.cast_one] at hall
  linarith

private lemma sum_quadraticChar_sub_mul_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    ∑ z : F, (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - y) : ℝ) =
      if x = y then (Fintype.card F : ℝ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    exact sum_quadraticChar_sub_sq F x
  · simp only [hxy, ↓reduceIte]
    have hreindex :
        ∑ z : F, (quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - y) : ℝ) =
          ∑ u : F, (quadraticChar F u : ℝ) * (quadraticChar F (u + (x - y)) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight x) _).symm.trans <| Finset.sum_congr rfl fun u _ ↦ by
        change (quadraticChar F ((u + x) - x) : ℝ) * (quadraticChar F ((u + x) - y) : ℝ) = _
        rw [add_sub_cancel_right]
        congr 3
        ring
    rw [hreindex]
    exact sum_quadraticChar_mul_add hF (sub_ne_zero.mpr hxy)

private lemma sum_ite_add_mul_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : ℝ) (x y : F) :
    ∑ z : F,
        ((if x = z then (1 : ℝ) else 0) + a * (quadraticChar F (z - x) : ℝ)) *
        ((if y = z then (1 : ℝ) else 0) + b * (quadraticChar F (z - y) : ℝ)) =
      (if x = y then 1 else 0) + b * (quadraticChar F (x - y) : ℝ) +
        a * (quadraticChar F (y - x) : ℝ) +
        (a * b) * (if x = y then (Fintype.card F : ℝ) - 1 else -1) := by
  have hterm (z : F) :
      ((if x = z then (1 : ℝ) else 0) + a * (quadraticChar F (z - x) : ℝ)) *
          ((if y = z then (1 : ℝ) else 0) + b * (quadraticChar F (z - y) : ℝ)) =
        (if x = z then if y = z then (1 : ℝ) else 0 else 0) +
          (if x = z then b * (quadraticChar F (z - y) : ℝ) else 0) +
          (if y = z then a * (quadraticChar F (z - x) : ℝ) else 0) +
          (a * b) * ((quadraticChar F (z - x) : ℝ) * (quadraticChar F (z - y) : ℝ)) := by
    split_ifs <;> ring
  have h1 : ∑ z : F, (if x = z then if y = z then (1 : ℝ) else 0 else 0) =
      if x = y then 1 else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  have h2 : ∑ z : F, (if x = z then b * (quadraticChar F (z - y) : ℝ) else 0) =
      b * (quadraticChar F (x - y) : ℝ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h3 : ∑ z : F, (if y = z then a * (quadraticChar F (z - x) : ℝ) else 0) =
      a * (quadraticChar F (y - x) : ℝ) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h1, h2, h3, ← Finset.mul_sum, sum_quadraticChar_sub_mul_sub hF x y]

end QuadHelpers

/-! ### 1. Auxiliary $(2p + 1) \times (2p + 1)$ Skew Core -/

section AuxSkew

/-- Crnković's auxiliary $(2p + 1) \times (2p + 1)$ skew-symmetric matrix over a finite field
$F_p$, indexed by `Option Fp ⊕ Fp`: the top-left block is `Matrix.paleySkewConferenceMatrix Fp`,
the border vectors are $\mp \mathbf{1}$, the off-diagonal blocks are $I_p + Q_p$ and
$-(I_p + Q_p)^\top$, and the bottom-right block is $-Q_p$, where $Q_p(x, y) = \chi_{F_p}(y - x)$.
-/
def crnkovicAuxSkew (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp] :
    Matrix (Option Fp ⊕ Fp) (Option Fp ⊕ Fp) ℝ :=
  Matrix.of fun r s ↦ match r, s with
    | Sum.inl a, Sum.inl b => paleySkewConferenceMatrix Fp a b
    | Sum.inl none, Sum.inr _ => -1
    | Sum.inl (some x), Sum.inr y =>
        (if x = y then 1 else 0) + (quadraticChar Fp (y - x) : ℝ)
    | Sum.inr _, Sum.inl none => 1
    | Sum.inr x, Sum.inl (some y) =>
        -((if y = x then 1 else 0) + (quadraticChar Fp (x - y) : ℝ))
    | Sum.inr x, Sum.inr y => -(quadraticChar Fp (y - x) : ℝ)

/-- Definitional unfolding of `Matrix.crnkovicAuxSkew`. -/
theorem crnkovicAuxSkew_def (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp] :
    crnkovicAuxSkew Fp = Matrix.of fun r s ↦ match r, s with
      | Sum.inl a, Sum.inl b => paleySkewConferenceMatrix Fp a b
      | Sum.inl none, Sum.inr _ => -1
      | Sum.inl (some x), Sum.inr y =>
          (if x = y then 1 else 0) + (quadraticChar Fp (y - x) : ℝ)
      | Sum.inr _, Sum.inl none => 1
      | Sum.inr x, Sum.inl (some y) =>
          -((if y = x then 1 else 0) + (quadraticChar Fp (x - y) : ℝ))
      | Sum.inr x, Sum.inr y => -(quadraticChar Fp (y - x) : ℝ) := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inl_inl (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (a b : Option Fp) :
    crnkovicAuxSkew Fp (Sum.inl a) (Sum.inl b) = paleySkewConferenceMatrix Fp a b := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inl_none_inr (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (y : Fp) :
    crnkovicAuxSkew Fp (Sum.inl none) (Sum.inr y) = -1 := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inl_some_inr (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (x y : Fp) :
    crnkovicAuxSkew Fp (Sum.inl (some x)) (Sum.inr y) =
      (if x = y then 1 else 0) + (quadraticChar Fp (y - x) : ℝ) := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inr_inl_none (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (x : Fp) :
    crnkovicAuxSkew Fp (Sum.inr x) (Sum.inl none) = 1 := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inr_inl_some (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (x y : Fp) :
    crnkovicAuxSkew Fp (Sum.inr x) (Sum.inl (some y)) =
      -((if y = x then 1 else 0) + (quadraticChar Fp (x - y) : ℝ)) := by
  rfl

@[simp, grind =]
theorem crnkovicAuxSkew_inr_inr (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (x y : Fp) :
    crnkovicAuxSkew Fp (Sum.inr x) (Sum.inr y) = -(quadraticChar Fp (y - x) : ℝ) := by
  rfl

/-- Whenever $|F_p| \equiv 3 \pmod 4$, `Matrix.crnkovicAuxSkew Fp` is skew-symmetric:
$T^\top = -T$. -/
theorem crnkovicAuxSkew_transpose (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) :
    (crnkovicAuxSkew Fp)ᵀ = -crnkovicAuxSkew Fp := by
  have hP : (paleySkewConferenceMatrix Fp)ᵀ = -paleySkewConferenceMatrix Fp :=
    (isSkewConferenceMatrix_paleySkewConferenceMatrix Fp hp).1
  ext r s
  cases r with
  | inl a => cases s with
    | inl b =>
      have hab := congrFun (congrFun hP a) b
      simpa only [Matrix.transpose_apply, Matrix.neg_apply, crnkovicAuxSkew_inl_inl] using hab
    | inr y => cases a <;> simp
  | inr x => cases s with
    | inl b => cases b <;> simp
    | inr y =>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, crnkovicAuxSkew_inr_inr]
      rw [quadraticChar_sub_skew hp x y, neg_neg]

/-- Every diagonal entry of `Matrix.crnkovicAuxSkew Fp` vanishes. -/
theorem crnkovicAuxSkew_diag (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (r : Option Fp ⊕ Fp) :
    crnkovicAuxSkew Fp r r = 0 := by
  cases r with
  | inl a => cases a <;> simp
  | inr x => simp

/-- Every off-diagonal entry of `Matrix.crnkovicAuxSkew Fp` equals $1$ or $-1$. -/
theorem crnkovicAuxSkew_offDiag (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    {r s : Option Fp ⊕ Fp} (hrs : r ≠ s) :
    crnkovicAuxSkew Fp r s = 1 ∨ crnkovicAuxSkew Fp r s = -1 := by
  cases r with
  | inl a => cases s with
    | inl b =>
      cases a with
      | none => cases b with
        | none => exact (hrs rfl).elim
        | some _ => exact Or.inl rfl
      | some x => cases b with
        | none => exact Or.inr rfl
        | some y =>
          have hxy : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hrs (by rw [h.symm])
          simpa only [crnkovicAuxSkew_inl_inl, paleySkewConferenceMatrix_some_some] using
            quadraticChar_real_dichotomy hxy
    | inr y => cases a with
      | none => exact Or.inr rfl
      | some x =>
        rw [crnkovicAuxSkew_inl_some_inr]
        by_cases hxy : x = y
        · subst hxy
          left
          simp only [↓reduceIte, sub_self, quadraticChar_zero, Int.cast_zero, add_zero]
        · simp only [hxy, ↓reduceIte, zero_add]
          exact quadraticChar_real_dichotomy (sub_ne_zero.mpr (Ne.symm hxy))
  | inr x => cases s with
    | inl b => cases b with
      | none => exact Or.inl rfl
      | some y =>
        rw [crnkovicAuxSkew_inr_inl_some]
        by_cases hyx : y = x
        · subst hyx
          right
          simp only [↓reduceIte, sub_self, quadraticChar_zero, Int.cast_zero, add_zero]
        · simp only [hyx, ↓reduceIte, zero_add]
          rcases quadraticChar_real_dichotomy (sub_ne_zero.mpr (Ne.symm hyx)) with h | h
          · right
            rw [h]
          · left
            rw [h, neg_neg]
    | inr y =>
      rw [crnkovicAuxSkew_inr_inr]
      have hne : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hrs (by rw [h.symm])
      rcases quadraticChar_real_dichotomy hne with h | h
      · right
        rw [h]
      · left
        rw [h, neg_neg]

/-- Whenever $|F_p| \equiv 3 \pmod 4$, every row of `Matrix.crnkovicAuxSkew Fp` sums to zero. -/
theorem crnkovicAuxSkew_row_sum (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) (r : Option Fp ⊕ Fp) :
    ∑ s : Option Fp ⊕ Fp, crnkovicAuxSkew Fp r s = 0 := by
  have hchar : ringChar Fp ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fp (by omega)
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  cases r with
  | inl a => cases a with
    | none => simp
    | some x =>
      simp only [crnkovicAuxSkew_inl_inl, paleySkewConferenceMatrix_some_none,
        paleySkewConferenceMatrix_some_some, crnkovicAuxSkew_inl_some_inr,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [sum_quadraticChar_sub_left hchar x]
      ring
  | inr x =>
    simp only [crnkovicAuxSkew_inr_inl_none, crnkovicAuxSkew_inr_inl_some,
      crnkovicAuxSkew_inr_inr, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_quadraticChar_sub_right hchar x, sum_quadraticChar_sub_left hchar x]
    ring

/-- Whenever $|F_p| \equiv 3 \pmod 4$, every column of `Matrix.crnkovicAuxSkew Fp` sums to
zero. -/
theorem crnkovicAuxSkew_col_sum (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) (s : Option Fp ⊕ Fp) :
    ∑ r : Option Fp ⊕ Fp, crnkovicAuxSkew Fp r s = 0 := by
  have hskew (r : Option Fp ⊕ Fp) : crnkovicAuxSkew Fp r s = -crnkovicAuxSkew Fp s r := by
    have hT := congrFun (congrFun (crnkovicAuxSkew_transpose Fp hp) s) r
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using hT
  simp_rw [hskew, Finset.sum_neg_distrib, crnkovicAuxSkew_row_sum Fp hp s, neg_zero]

private lemma crnkovicAuxSkew_mul_transpose_inl_none_left (Fp : Type*) [Field Fp] [Fintype Fp]
    [DecidableEq Fp] (hp : Fintype.card Fp % 4 = 3) (s : Option Fp ⊕ Fp) :
    (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) (Sum.inl none) s =
      if Sum.inl none = s then 2 * (Fintype.card Fp : ℝ) else -1 := by
  have hchar : ringChar Fp ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fp (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option]
  cases s with
  | inl b => cases b with
    | none =>
      simp only [↓reduceIte, Matrix.transpose_apply, crnkovicAuxSkew_inl_inl,
        paleySkewConferenceMatrix_none_none, paleySkewConferenceMatrix_none_some,
        crnkovicAuxSkew_inl_none_inr, mul_zero, one_mul, neg_mul, mul_neg, neg_neg, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    | some y =>
      have hne : (Sum.inl none : Option Fp ⊕ Fp) ≠ Sum.inl (some y) := by simp
      simp only [hne, ↓reduceIte, Matrix.transpose_apply, crnkovicAuxSkew_inl_inl,
        paleySkewConferenceMatrix_none_none, paleySkewConferenceMatrix_some_none,
        paleySkewConferenceMatrix_none_some, paleySkewConferenceMatrix_some_some,
        crnkovicAuxSkew_inl_none_inr, crnkovicAuxSkew_inl_some_inr, zero_mul, zero_add, one_mul,
        neg_one_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ]
      rw [sum_quadraticChar_sub_left hchar y]
      ring
  | inr y =>
    simp only [reduceCtorEq, ↓reduceIte, Matrix.transpose_apply, crnkovicAuxSkew_inl_inl,
      paleySkewConferenceMatrix_none_none, crnkovicAuxSkew_inr_inl_none,
      paleySkewConferenceMatrix_none_some, crnkovicAuxSkew_inr_inl_some,
      crnkovicAuxSkew_inl_none_inr, crnkovicAuxSkew_inr_inr, zero_mul, zero_add, one_mul,
      neg_one_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    rw [sum_quadraticChar_sub_right hchar y, sum_quadraticChar_sub_left hchar y]
    ring

private lemma crnkovicAuxSkew_mul_transpose_inl_some_inl_some (Fp : Type*) [Field Fp] [Fintype Fp]
    [DecidableEq Fp] (hp : Fintype.card Fp % 4 = 3) (x y : Fp) :
    (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) (Sum.inl (some x)) (Sum.inl (some y)) =
      if x = y then 2 * (Fintype.card Fp : ℝ) else -1 := by
  have hchar : ringChar Fp ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fp (by omega)
  have hP := (isSkewConferenceMatrix_paleySkewConferenceMatrix Fp hp).2.2.2
  have hP_ent :
      ∑ a : Option Fp, paleySkewConferenceMatrix Fp (some x) a *
          paleySkewConferenceMatrix Fp (some y) a =
        if x = y then (Fintype.card Fp : ℝ) else 0 := by
    have h := congrFun (congrFun hP (some x)) (some y)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_option, Nat.add_sub_cancel, Option.some.injEq,
      mul_ite, mul_one, mul_zero] using h
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, crnkovicAuxSkew_inl_inl, crnkovicAuxSkew_inl_some_inr]
  rw [hP_ent]
  have hsum := sum_ite_add_mul_quadraticChar hchar (1 : ℝ) (1 : ℝ) x y
  simp only [one_mul] at hsum
  rw [hsum, quadraticChar_sub_skew hp x y]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, quadraticChar_zero, Int.cast_zero, neg_zero]
    ring
  · simp only [hxy, ↓reduceIte]
    ring

private lemma crnkovicAuxSkew_mul_transpose_inl_some_inr (Fp : Type*) [Field Fp] [Fintype Fp]
    [DecidableEq Fp] (hp : Fintype.card Fp % 4 = 3) (x y : Fp) :
    (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) (Sum.inl (some x)) (Sum.inr y) = -1 := by
  have hchar : ringChar Fp ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fp (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Matrix.transpose_apply, crnkovicAuxSkew_inl_inl, paleySkewConferenceMatrix_some_none,
    crnkovicAuxSkew_inr_inl_none, paleySkewConferenceMatrix_some_some,
    crnkovicAuxSkew_inr_inl_some, crnkovicAuxSkew_inl_some_inr, crnkovicAuxSkew_inr_inr,
    neg_mul, mul_neg, one_mul]
  have hmid :
      ∑ z : Fp, -((quadraticChar Fp (z - x) : ℝ) *
          ((if z = y then (1 : ℝ) else 0) + (quadraticChar Fp (y - z) : ℝ))) =
        -(quadraticChar Fp (y - x) : ℝ) +
          if x = y then (Fintype.card Fp : ℝ) - 1 else -1 := by
    have hmul (z : Fp) :
        -((quadraticChar Fp (z - x) : ℝ) *
            ((if z = y then (1 : ℝ) else 0) + (quadraticChar Fp (y - z) : ℝ))) =
          -(if z = y then (quadraticChar Fp (z - x) : ℝ) else 0) +
            (quadraticChar Fp (z - x) : ℝ) * (quadraticChar Fp (z - y) : ℝ) := by
      rw [quadraticChar_sub_skew hp y z]
      split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_quadraticChar_sub_mul_sub hchar x y]
  have hlast :
      ∑ z : Fp, -(((if x = z then (1 : ℝ) else 0) + (quadraticChar Fp (z - x) : ℝ)) *
          (quadraticChar Fp (z - y) : ℝ)) =
        -(quadraticChar Fp (x - y) : ℝ) -
          if x = y then (Fintype.card Fp : ℝ) - 1 else -1 := by
    have hmul (z : Fp) :
        -(((if x = z then (1 : ℝ) else 0) + (quadraticChar Fp (z - x) : ℝ)) *
            (quadraticChar Fp (z - y) : ℝ)) =
          -(if x = z then (quadraticChar Fp (z - y) : ℝ) else 0) -
            (quadraticChar Fp (z - x) : ℝ) * (quadraticChar Fp (z - y) : ℝ) := by
      split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [sum_quadraticChar_sub_mul_sub hchar x y]
  rw [hmid, hlast, quadraticChar_sub_skew hp x y]
  ring

private lemma crnkovicAuxSkew_mul_transpose_inr_inr (Fp : Type*) [Field Fp] [Fintype Fp]
    [DecidableEq Fp] (hp : Fintype.card Fp % 4 = 3) (x y : Fp) :
    (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) (Sum.inr x) (Sum.inr y) =
      if x = y then 2 * (Fintype.card Fp : ℝ) else -1 := by
  have hchar : ringChar Fp ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fp (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Matrix.transpose_apply, crnkovicAuxSkew_inr_inl_none, crnkovicAuxSkew_inr_inl_some,
    crnkovicAuxSkew_inr_inr, one_mul, neg_mul, mul_neg, neg_neg]
  have hrew :
      ∑ z : Fp,
          ((if z = x then (1 : ℝ) else 0) + (quadraticChar Fp (x - z) : ℝ)) *
          ((if z = y then (1 : ℝ) else 0) + (quadraticChar Fp (y - z) : ℝ)) =
        ∑ z : Fp,
          ((if x = z then (1 : ℝ) else 0) + (-1 : ℝ) * (quadraticChar Fp (z - x) : ℝ)) *
          ((if y = z then (1 : ℝ) else 0) + (-1 : ℝ) * (quadraticChar Fp (z - y) : ℝ)) :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [quadraticChar_sub_skew hp x z, quadraticChar_sub_skew hp y z]
      simp only [eq_comm (a := z)]
      ring
  rw [hrew, sum_ite_add_mul_quadraticChar hchar (-1) (-1) x y,
    sum_quadraticChar_sub_mul_sub hchar x y, quadraticChar_sub_skew hp x y]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, quadraticChar_zero, Int.cast_zero, neg_zero]
    ring
  · simp only [hxy, ↓reduceIte]
    ring

/-- Entrywise evaluation of `crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ`: $2p$ on the diagonal
and $-1$ off the diagonal whenever $|F_p| \equiv 3 \pmod 4$. -/
theorem crnkovicAuxSkew_mul_transpose_apply (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) (r s : Option Fp ⊕ Fp) :
    (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) r s =
      if r = s then 2 * (Fintype.card Fp : ℝ) else -1 := by
  have hsymm (a b : Option Fp ⊕ Fp) :
      (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) a b =
        (crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ) b a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  cases r with
  | inl a => cases a with
    | none => exact crnkovicAuxSkew_mul_transpose_inl_none_left Fp hp s
    | some x => cases s with
      | inl b => cases b with
        | none =>
          rw [hsymm, crnkovicAuxSkew_mul_transpose_inl_none_left Fp hp (Sum.inl (some x))]
          simp
        | some y =>
          simpa using crnkovicAuxSkew_mul_transpose_inl_some_inl_some Fp hp x y
      | inr y =>
        rw [crnkovicAuxSkew_mul_transpose_inl_some_inr Fp hp x y]
        simp
  | inr x => cases s with
    | inl b => cases b with
      | none =>
        rw [hsymm, crnkovicAuxSkew_mul_transpose_inl_none_left Fp hp (Sum.inr x)]
        simp
      | some y =>
        rw [hsymm, crnkovicAuxSkew_mul_transpose_inl_some_inr Fp hp y x]
        simp
    | inr y =>
      simpa using crnkovicAuxSkew_mul_transpose_inr_inr Fp hp x y

/-- Whenever $|F_p| \equiv 3 \pmod 4$, `Matrix.crnkovicAuxSkew Fp` satisfies
$T T^\top = (2p + 1) I - J$. -/
theorem crnkovicAuxSkew_mul_transpose (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) :
    crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ =
      (2 * (Fintype.card Fp : ℝ) + 1) • (1 : Matrix (Option Fp ⊕ Fp) (Option Fp ⊕ Fp) ℝ) -
        Matrix.of (fun _ _ ↦ 1) := by
  ext r s
  rw [crnkovicAuxSkew_mul_transpose_apply Fp hp r s]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  split_ifs <;> ring

/-- Whenever $|F_p| \equiv 3 \pmod 4$, `Matrix.crnkovicAuxSkew Fp` satisfies
$T^\top T = (2p + 1) I - J$. -/
theorem crnkovicAuxSkew_transpose_mul (Fp : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    (hp : Fintype.card Fp % 4 = 3) :
    (crnkovicAuxSkew Fp)ᵀ * crnkovicAuxSkew Fp =
      (2 * (Fintype.card Fp : ℝ) + 1) • (1 : Matrix (Option Fp ⊕ Fp) (Option Fp ⊕ Fp) ℝ) -
        Matrix.of (fun _ _ ↦ 1) := by
  have hT := crnkovicAuxSkew_transpose Fp hp
  calc
    (crnkovicAuxSkew Fp)ᵀ * crnkovicAuxSkew Fp =
        (-crnkovicAuxSkew Fp) * (-(crnkovicAuxSkew Fp)ᵀ) := by
      rw [hT, neg_neg]
    _ = crnkovicAuxSkew Fp * (crnkovicAuxSkew Fp)ᵀ := neg_mul_neg _ _
    _ = (2 * (Fintype.card Fp : ℝ) + 1) •
          (1 : Matrix (Option Fp ⊕ Fp) (Option Fp ⊕ Fp) ℝ) - Matrix.of (fun _ _ ↦ 1) :=
      crnkovicAuxSkew_mul_transpose Fp hp

end AuxSkew

/-! ### 2. Orbit Signs and Crnković's Regular Hadamard Matrix -/

section CrnkovicHadamard

/-- Orbit sign on `Option Fp ⊕ Fp`: $+1$ on the $p + 1$ indices `Sum.inl _` and $-1$ on the $p$
indices `Sum.inr _`. -/
def crnkovicSign {Fp : Type*} (r : Option Fp ⊕ Fp) : ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) r

/-- Definitional unfolding of `Matrix.crnkovicSign`. -/
theorem crnkovicSign_def {Fp : Type*} (r : Option Fp ⊕ Fp) :
    crnkovicSign r = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) r := by
  rfl

@[simp, grind =]
theorem crnkovicSign_inl {Fp : Type*} (a : Option Fp) :
    crnkovicSign (Sum.inl a : Option Fp ⊕ Fp) = 1 := by
  rfl

@[simp, grind =]
theorem crnkovicSign_inr {Fp : Type*} (x : Fp) :
    crnkovicSign (Sum.inr x : Option Fp ⊕ Fp) = -1 := by
  rfl

/-- Every orbit sign squares to $1$. -/
theorem crnkovicSign_sq_one {Fp : Type*} (r : Option Fp ⊕ Fp) :
    crnkovicSign r ^ 2 = 1 := by
  cases r <;> norm_num

/-- The sum of all orbit signs on `Option Fp ⊕ Fp` equals $1$. -/
theorem sum_crnkovicSign (Fp : Type*) [Fintype Fp] :
    ∑ r : Option Fp ⊕ Fp, crnkovicSign r = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [crnkovicSign_inl, crnkovicSign_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_option, nsmul_eq_mul, mul_one, mul_neg_one, Nat.cast_add, Nat.cast_one]
  ring

private lemma crnkovicSign_mul_eq_ite {Fp : Type*} (r s : Option Fp ⊕ Fp) :
    (if crnkovicSign r = crnkovicSign s then (-1 : ℝ) else 1) =
      -(crnkovicSign r * crnkovicSign s) := by
  cases r <;> cases s <;> norm_num

private lemma neg_sign_mul_neg_sign {Fp : Type*} (a b c : Option Fp ⊕ Fp) :
    (-(crnkovicSign a * crnkovicSign c)) * (-(crnkovicSign b * crnkovicSign c)) =
      crnkovicSign a * crnkovicSign b := by
  rw [neg_mul_neg]
  calc
    (crnkovicSign a * crnkovicSign c) * (crnkovicSign b * crnkovicSign c) =
        (crnkovicSign a * crnkovicSign b) * crnkovicSign c ^ 2 := by ring
    _ = crnkovicSign a * crnkovicSign b := by rw [crnkovicSign_sq_one, mul_one]

/-- Crnković's regular Hadamard matrix of order $4p^2$ attached to finite fields $F_p$ and $F_q$,
indexed by `Unit ⊕ ((Option Fp ⊕ Fp) × Fq)`. When $|F_p| \equiv 3 \pmod 4$ and
$|F_q| = 2|F_p| - 1$, it is regular with line sum $2|F_p|$. -/
noncomputable def crnkovicHadamard (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    Matrix (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inl _, Sum.inr (s, _) => crnkovicSign s
    | Sum.inr (r, _), Sum.inl _ => crnkovicSign r
    | Sum.inr (r, x), Sum.inr (s, y) =>
        if r = s then 1 else
          (if crnkovicSign r = crnkovicSign s then -1 else 1) *
            ((if x = y then 1 else 0) +
              crnkovicAuxSkew Fp r s * (quadraticChar Fq (y - x) : ℝ))

/-- Definitional unfolding of `Matrix.crnkovicHadamard`. -/
theorem crnkovicHadamard_def (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    crnkovicHadamard Fp Fq = Matrix.of fun i j ↦ match i, j with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl _, Sum.inr (s, _) => crnkovicSign s
      | Sum.inr (r, _), Sum.inl _ => crnkovicSign r
      | Sum.inr (r, x), Sum.inr (s, y) =>
          if r = s then 1 else
            (if crnkovicSign r = crnkovicSign s then -1 else 1) *
              ((if x = y then 1 else 0) +
                crnkovicAuxSkew Fp r s * (quadraticChar Fq (y - x) : ℝ)) := by
  rfl

@[simp, grind =]
theorem crnkovicHadamard_inl_inl (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] (u v : Unit) :
    crnkovicHadamard Fp Fq (Sum.inl u) (Sum.inl v) = 1 := by
  rfl

@[simp, grind =]
theorem crnkovicHadamard_inl_inr (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] (u : Unit) (s : Option Fp ⊕ Fp) (y : Fq) :
    crnkovicHadamard Fp Fq (Sum.inl u) (Sum.inr (s, y)) = crnkovicSign s := by
  rfl

@[simp, grind =]
theorem crnkovicHadamard_inr_inl (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] (r : Option Fp ⊕ Fp) (x : Fq) (v : Unit) :
    crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inl v) = crnkovicSign r := by
  rfl

@[simp, grind =]
theorem crnkovicHadamard_inr_inr_same (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] (r : Option Fp ⊕ Fp) (x y : Fq) :
    crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (r, y)) = 1 := by
  rw [crnkovicHadamard_def, Matrix.of_apply]
  simp

@[simp, grind =]
theorem crnkovicHadamard_inr_inr_ne (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq] {r s : Option Fp ⊕ Fp} (hrs : r ≠ s) (x y : Fq) :
    crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) =
      (if crnkovicSign r = crnkovicSign s then -1 else 1) *
        ((if x = y then 1 else 0) +
          crnkovicAuxSkew Fp r s * (quadraticChar Fq (y - x) : ℝ)) := by
  rw [crnkovicHadamard_def, Matrix.of_apply]
  simp [hrs]

/-- Every entry of `Matrix.crnkovicHadamard Fp Fq` equals $1$ or $-1$. -/
theorem crnkovicHadamard_entry_dichotomy (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (i j : Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) :
    crnkovicHadamard Fp Fq i j = 1 ∨ crnkovicHadamard Fp Fq i j = -1 := by
  rcases i with ⟨⟩ | ⟨r, x⟩ <;> rcases j with ⟨⟩ | ⟨s, y⟩
  · exact Or.inl rfl
  · cases s <;> [left; right] <;> simp
  · cases r <;> [left; right] <;> simp
  · by_cases hrs : r = s
    · subst hrs
      simp
    · rw [crnkovicHadamard_inr_inr_ne Fp Fq hrs x y]
      have hT := crnkovicAuxSkew_offDiag Fp hrs
      have hB : (if x = y then (1 : ℝ) else 0) +
          crnkovicAuxSkew Fp r s * (quadraticChar Fq (y - x) : ℝ) = 1 ∨
          (if x = y then (1 : ℝ) else 0) +
            crnkovicAuxSkew Fp r s * (quadraticChar Fq (y - x) : ℝ) = -1 := by
        by_cases hxy : x = y
        · subst hxy
          left
          simp only [↓reduceIte, sub_self, quadraticChar_zero, Int.cast_zero, mul_zero, add_zero]
        · simp only [hxy, ↓reduceIte, zero_add]
          have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          rcases hT with hT1 | hT1 <;> rcases quadraticChar_real_dichotomy hne with hQ | hQ
          · left; rw [hT1, hQ]; norm_num
          · right; rw [hT1, hQ]; norm_num
          · right; rw [hT1, hQ]; norm_num
          · left; rw [hT1, hQ]; norm_num
      rcases hB with hB1 | hB1 <;> by_cases hsig : crnkovicSign r = crnkovicSign s
      · right; simp only [hsig, ↓reduceIte, hB1]; norm_num
      · left; simp only [hsig, ↓reduceIte, hB1]; norm_num
      · left; simp only [hsig, ↓reduceIte, hB1]; norm_num
      · right; simp only [hsig, ↓reduceIte, hB1]; norm_num

/-- Every entry of `Matrix.crnkovicHadamard Fp Fq` squares to $1$. -/
theorem crnkovicHadamard_entry_sq_one (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (i j : Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) :
    crnkovicHadamard Fp Fq i j ^ 2 = 1 := by
  rcases crnkovicHadamard_entry_dichotomy Fp Fq i j with h | h <;> rw [h] <;> norm_num

private lemma card_crnkovicHadamard_index (Fp Fq : Type*) [Fintype Fp]
    [Fintype Fq] (hp : 1 ≤ Fintype.card Fp)
    (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) = 4 * Fintype.card Fp ^ 2 := by
  have hp2 : 1 ≤ 2 * Fintype.card Fp := by omega
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_option, hq]
  zify [hp2]
  ring

private lemma card_fq_mod_four_eq_one {Fp Fq : Type*} [Fintype Fp] [Fintype Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    Fintype.card Fq % 4 = 1 := by
  omega

/-- Every row of `Matrix.crnkovicHadamard Fp Fq` sums to $2|F_p|$ when $|F_q| = 2|F_p| - 1$. -/
theorem crnkovicHadamard_row_sum (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1)
    (i : Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) :
    ∑ j : Unit ⊕ ((Option Fp ⊕ Fp) × Fq), crnkovicHadamard Fp Fq i j =
      2 * (Fintype.card Fp : ℝ) := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hcharQ : ringChar Fq ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fq (by omega)
  have hq_real : (Fintype.card Fq : ℝ) = 2 * (Fintype.card Fp : ℝ) - 1 := by
    rw [hq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  rcases i with ⟨⟩ | ⟨r, x⟩
  · simp only [crnkovicHadamard_inl_inl, crnkovicHadamard_inl_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_crnkovicSign Fp, mul_one, hq_real]
    ring
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hdiag :
        ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (r, y)) =
          (Fintype.card Fq : ℝ) := by
      simp
    have hoff :
        ∑ s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
            ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) =
          -(crnkovicSign r) * (1 - crnkovicSign r) := by
      have hterm : ∀ s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
          ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) =
            -(crnkovicSign r * crnkovicSign s) := fun s hs ↦ by
        have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
        simp_rw [crnkovicHadamard_inr_inr_ne Fp Fq hrs x, crnkovicSign_mul_eq_ite,
          ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [sum_quadraticChar_sub_left hcharQ x]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hsum_erase :
          ∑ s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r, crnkovicSign s =
            1 - crnkovicSign r := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
          crnkovicSign (Finset.mem_univ r)
        rw [sum_crnkovicSign Fp] at h
        linarith
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_erase]
    simp only [crnkovicHadamard_inr_inl]
    rw [hdiag, hoff]
    have hsq : crnkovicSign r ^ 2 = 1 := crnkovicSign_sq_one r
    linarith [hq_real, hsq]

/-- Every column of `Matrix.crnkovicHadamard Fp Fq` sums to $2|F_p|$ when $|F_q| = 2|F_p| - 1$. -/
theorem crnkovicHadamard_col_sum (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1)
    (j : Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) :
    ∑ i : Unit ⊕ ((Option Fp ⊕ Fp) × Fq), crnkovicHadamard Fp Fq i j =
      2 * (Fintype.card Fp : ℝ) := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hcharQ : ringChar Fq ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fq (by omega)
  have hq_real : (Fintype.card Fq : ℝ) = 2 * (Fintype.card Fp : ℝ) - 1 := by
    rw [hq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  rcases j with ⟨⟩ | ⟨s, y⟩
  · simp only [crnkovicHadamard_inl_inl, crnkovicHadamard_inr_inl, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_crnkovicSign Fp, mul_one, hq_real]
    ring
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have hdiag :
        ∑ x : Fq, crnkovicHadamard Fp Fq (Sum.inr (s, x)) (Sum.inr (s, y)) =
          (Fintype.card Fq : ℝ) := by
      simp
    have hoff :
        ∑ r ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase s,
            ∑ x : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) =
          -(crnkovicSign s) * (1 - crnkovicSign s) := by
      have hterm : ∀ r ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase s,
          ∑ x : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) =
            -(crnkovicSign r * crnkovicSign s) := fun r hr ↦ by
        have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
        simp_rw [crnkovicHadamard_inr_inr_ne Fp Fq hrs, crnkovicSign_mul_eq_ite,
          ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [sum_quadraticChar_sub_right hcharQ y]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hsum_erase :
          ∑ r ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase s, crnkovicSign r =
            1 - crnkovicSign s := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
          crnkovicSign (Finset.mem_univ s)
        rw [sum_crnkovicSign Fp] at h
        linarith
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_erase]
      ring
    simp only [crnkovicHadamard_inl_inr]
    rw [hdiag, hoff]
    have hsq : crnkovicSign s ^ 2 = 1 := crnkovicSign_sq_one s
    linarith [hq_real, hsq]

private lemma sum_block_row_mul {Fp Fq : Type*} [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq4 : Fintype.card Fq % 4 = 1) (hcharQ : ringChar Fq ≠ 2)
    (r s t : Option Fp ⊕ Fp) (x z : Fq) :
    ∑ y : Fq,
        ((if x = y then (1 : ℝ) else 0) +
          crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - x) : ℝ)) *
        ((if z = y then (1 : ℝ) else 0) +
          crnkovicAuxSkew Fp s t * (quadraticChar Fq (y - z) : ℝ)) =
      (if x = z then 1 else 0) +
        (crnkovicAuxSkew Fp r t + crnkovicAuxSkew Fp s t) * (quadraticChar Fq (x - z) : ℝ) +
        crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t *
          (if x = z then (Fintype.card Fq : ℝ) - 1 else -1) := by
  rw [sum_ite_add_mul_quadraticChar hcharQ (crnkovicAuxSkew Fp r t) (crnkovicAuxSkew Fp s t) x z,
    quadraticChar_sub_symm hq4 z x]
  ring

private lemma crnkovicHadamard_mul_transpose_inr_inr_same (Fp Fq : Type*)
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1)
    (r : Option Fp ⊕ Fp) (x z : Fq) :
    (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ)
        (Sum.inr (r, x)) (Sum.inr (r, z)) =
      if x = z then 4 * (Fintype.card Fp : ℝ) ^ 2 else 0 := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hq4 : Fintype.card Fq % 4 = 1 := card_fq_mod_four_eq_one hp hq
  have hcharQ : ringChar Fq ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fq (by omega)
  have hq_real : (Fintype.card Fq : ℝ) = 2 * (Fintype.card Fp : ℝ) - 1 := by
    rw [hq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
      crnkovicHadamard_entry_sq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_crnkovicHadamard_index Fp Fq hp1 hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hxz, ↓reduceIte]
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hdiag :
        ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (r, y)) *
            ((crnkovicHadamard Fp Fq)ᵀ (Sum.inr (r, y)) (Sum.inr (r, z))) =
          (Fintype.card Fq : ℝ) := by
      simp
    have hoff :
        ∑ t ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
            ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
              ((crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (r, z))) =
          -2 * (Fintype.card Fp : ℝ) := by
      have hterm : ∀ t ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
          ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
              ((crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (r, z))) =
            2 * crnkovicAuxSkew Fp r t * (quadraticChar Fq (x - z) : ℝ) - 1 := fun t ht ↦ by
        have hrt : r ≠ t := (Finset.mem_erase.mp ht).1.symm
        simp only [Matrix.transpose_apply, crnkovicHadamard_inr_inr_ne Fp Fq hrt,
          crnkovicSign_mul_eq_ite]
        have hsign (y : Fq) :
            (-(crnkovicSign r * crnkovicSign t) *
                ((if x = y then (1 : ℝ) else 0) +
                  crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - x) : ℝ))) *
              (-(crnkovicSign r * crnkovicSign t) *
                ((if z = y then (1 : ℝ) else 0) +
                  crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - z) : ℝ))) =
              ((if x = y then (1 : ℝ) else 0) +
                crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - x) : ℝ)) *
              ((if z = y then (1 : ℝ) else 0) +
                crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - z) : ℝ)) := by
          rw [mul_mul_mul_comm, neg_sign_mul_neg_sign, ← sq, crnkovicSign_sq_one, one_mul]
        simp_rw [hsign]
        rw [sum_block_row_mul hq4 hcharQ r r t x z]
        have hT2 : crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp r t = 1 := by
          rcases crnkovicAuxSkew_offDiag Fp hrt with h | h <;> rw [h] <;> norm_num
        simp only [hxz, ↓reduceIte, zero_add, hT2, mul_neg_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hsumT :
          ∑ t ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r, crnkovicAuxSkew Fp r t = 0 := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
          (fun t ↦ crnkovicAuxSkew Fp r t) (Finset.mem_univ r)
        rw [crnkovicAuxSkew_row_sum Fp hp r, crnkovicAuxSkew_diag Fp r, zero_add] at h
        exact h
      have hsum2 :
          ∑ t ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
              2 * crnkovicAuxSkew Fp r t * (quadraticChar Fq (x - z) : ℝ) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsumT, zero_mul, mul_zero]
      have hcard_erase :
          ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r).card = 2 * Fintype.card Fp := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_sum,
          Fintype.card_option]
        omega
      rw [hsum2, zero_sub, Finset.sum_const, hcard_erase, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hdiag, hoff]
    simp only [crnkovicHadamard_inr_inl, Matrix.transpose_apply]
    have hr2 : crnkovicSign r * crnkovicSign r = 1 := by
      rw [← sq, crnkovicSign_sq_one]
    linarith [hq_real, hr2]

private lemma crnkovicHadamard_mul_transpose_inr_inr_ne_formula (Fp Fq : Type*)
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) (hq4 : Fintype.card Fq % 4 = 1)
    {r s : Option Fp ⊕ Fp} (hrs : r ≠ s) (x z : Fq) :
    (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ)
        (Sum.inr (r, x)) (Sum.inr (s, z)) =
      (crnkovicSign r * crnkovicSign s) *
        (-1 + (if x = z then (Fintype.card Fq : ℝ) else 0) +
          (∑ t ∈ (Finset.univ.erase r).erase s,
              (crnkovicAuxSkew Fp r t + crnkovicAuxSkew Fp s t)) *
            (quadraticChar Fq (x - z) : ℝ) +
          (∑ t ∈ (Finset.univ.erase r).erase s,
              crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t) *
            (if x = z then (Fintype.card Fq : ℝ) - 1 else -1)) := by
  have hcharQ : ringChar Fq ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fq (by omega)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  let U : Finset (Option Fp ⊕ Fp) := (Finset.univ.erase r).erase s
  have hsplit :
      (∑ t : Option Fp ⊕ Fp,
          ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
            (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (s, z))) =
        (∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (r, y)) *
            (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (r, y)) (Sum.inr (s, z))) +
        (∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) *
            (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (s, y)) (Sum.inr (s, z))) +
        ∑ t ∈ U, ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
            (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (s, z)) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
      (fun t ↦ ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
        (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (s, z))) (Finset.mem_univ r)
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r)
      (fun t ↦ ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
        (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (s, z)))
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
    rw [← h1, ← h2]
    ring
  have htr :
      ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (r, y)) *
          (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (r, y)) (Sum.inr (s, z)) =
        -(crnkovicSign r * crnkovicSign s) := by
    simp only [Matrix.transpose_apply, crnkovicHadamard_inr_inr_same, one_mul,
      crnkovicHadamard_inr_inr_ne Fp Fq hrs.symm, crnkovicSign_mul_eq_ite]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [sum_quadraticChar_sub_left hcharQ z]
    ring
  have hts :
      ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (s, y)) *
          (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (s, y)) (Sum.inr (s, z)) =
        -(crnkovicSign r * crnkovicSign s) := by
    simp only [Matrix.transpose_apply, crnkovicHadamard_inr_inr_same, mul_one,
      crnkovicHadamard_inr_inr_ne Fp Fq hrs, crnkovicSign_mul_eq_ite]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [sum_quadraticChar_sub_left hcharQ x]
    ring
  have hU_term : ∀ t ∈ U,
      ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inr (r, x)) (Sum.inr (t, y)) *
          (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (t, y)) (Sum.inr (s, z)) =
        (crnkovicSign r * crnkovicSign s) *
          ((if x = z then 1 else 0) +
            (crnkovicAuxSkew Fp r t + crnkovicAuxSkew Fp s t) * (quadraticChar Fq (x - z) : ℝ) +
            crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t *
              (if x = z then (Fintype.card Fq : ℝ) - 1 else -1)) := fun t ht ↦ by
    have hst : s ≠ t := (Finset.mem_erase.mp ht).1.symm
    have hrt : r ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm
    simp only [Matrix.transpose_apply, crnkovicHadamard_inr_inr_ne Fp Fq hrt,
      crnkovicHadamard_inr_inr_ne Fp Fq hst, crnkovicSign_mul_eq_ite]
    have hfac (y : Fq) :
        (-(crnkovicSign r * crnkovicSign t) *
            ((if x = y then (1 : ℝ) else 0) +
              crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - x) : ℝ))) *
          (-(crnkovicSign s * crnkovicSign t) *
            ((if z = y then (1 : ℝ) else 0) +
              crnkovicAuxSkew Fp s t * (quadraticChar Fq (y - z) : ℝ))) =
          (crnkovicSign r * crnkovicSign s) *
            (((if x = y then (1 : ℝ) else 0) +
                crnkovicAuxSkew Fp r t * (quadraticChar Fq (y - x) : ℝ)) *
              ((if z = y then (1 : ℝ) else 0) +
                crnkovicAuxSkew Fp s t * (quadraticChar Fq (y - z) : ℝ))) := by
      rw [mul_mul_mul_comm, neg_sign_mul_neg_sign]
    simp_rw [hfac, ← Finset.mul_sum, sum_block_row_mul hq4 hcharQ r s t x z]
  have hU_card : (U.card : ℝ) = (Fintype.card Fq : ℝ) := by
    have hs_mem : s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r :=
      Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
    have hc : U.card = 2 * Fintype.card Fp - 1 := by
      dsimp [U]
      rw [Finset.card_erase_of_mem hs_mem, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_sum, Fintype.card_option]
      omega
    rw [hc, ← hq]
  rw [hsplit, htr, hts, Finset.sum_congr rfl hU_term, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hU_card]
  simp_rw [Finset.sum_add_distrib]
  simp only [crnkovicHadamard_inr_inl, Matrix.transpose_apply]
  dsimp only [U]
  by_cases heq : x = z
  · simp only [heq, ↓reduceIte]
    ring
  · simp only [heq, ↓reduceIte]
    ring

private lemma crnkovicHadamard_mul_transpose_inr_inr_ne (Fp Fq : Type*)
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1)
    {r s : Option Fp ⊕ Fp} (hrs : r ≠ s) (x z : Fq) :
    (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ)
        (Sum.inr (r, x)) (Sum.inr (s, z)) = 0 := by
  have hq4 : Fintype.card Fq % 4 = 1 := card_fq_mod_four_eq_one hp hq
  let U : Finset (Option Fp ⊕ Fp) := (Finset.univ.erase r).erase s
  have hsum_add : ∑ t ∈ U, (crnkovicAuxSkew Fp r t + crnkovicAuxSkew Fp s t) = 0 := by
    have hskew : crnkovicAuxSkew Fp s r = -crnkovicAuxSkew Fp r s := by
      have h := congrFun (congrFun (crnkovicAuxSkew_transpose Fp hp) r) s
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
    have hU_r : ∑ t ∈ U, crnkovicAuxSkew Fp r t = -crnkovicAuxSkew Fp r s := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
        (fun t ↦ crnkovicAuxSkew Fp r t) (Finset.mem_univ r)
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r)
        (fun t ↦ crnkovicAuxSkew Fp r t) (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
      rw [crnkovicAuxSkew_row_sum Fp hp r, crnkovicAuxSkew_diag Fp r, zero_add] at h1
      dsimp only [U]
      linarith
    have hU_s : ∑ t ∈ U, crnkovicAuxSkew Fp s t = crnkovicAuxSkew Fp r s := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
        (fun t ↦ crnkovicAuxSkew Fp s t) (Finset.mem_univ r)
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r)
        (fun t ↦ crnkovicAuxSkew Fp s t) (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
      rw [crnkovicAuxSkew_row_sum Fp hp s] at h1
      change crnkovicAuxSkew Fp s s + ∑ t ∈ U, crnkovicAuxSkew Fp s t =
        ∑ t ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r, crnkovicAuxSkew Fp s t at h2
      rw [crnkovicAuxSkew_diag Fp s, zero_add] at h2
      linarith
    rw [Finset.sum_add_distrib, hU_r, hU_s, neg_add_cancel]
  have hsum_prod : ∑ t ∈ U, crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t = -1 := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Option Fp ⊕ Fp))
      (fun t ↦ crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t) (Finset.mem_univ r)
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r)
      (fun t ↦ crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t)
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
    have hmul : ∑ t : Option Fp ⊕ Fp, crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t = -1 := by
      have h := crnkovicAuxSkew_mul_transpose_apply Fp hp r s
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hrs, ↓reduceIte] using h
    rw [hmul, crnkovicAuxSkew_diag Fp r, zero_mul, zero_add] at h1
    change crnkovicAuxSkew Fp r s * crnkovicAuxSkew Fp s s +
        ∑ t ∈ U, crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t = _ at h2
    rw [crnkovicAuxSkew_diag Fp s, mul_zero, zero_add] at h2
    linarith
  rw [crnkovicHadamard_mul_transpose_inr_inr_ne_formula Fp Fq hq hq4 hrs x z]
  change (crnkovicSign r * crnkovicSign s) *
      (-1 + (if x = z then (Fintype.card Fq : ℝ) else 0) +
        (∑ t ∈ U, (crnkovicAuxSkew Fp r t + crnkovicAuxSkew Fp s t)) *
          (quadraticChar Fq (x - z) : ℝ) +
        (∑ t ∈ U, crnkovicAuxSkew Fp r t * crnkovicAuxSkew Fp s t) *
          (if x = z then (Fintype.card Fq : ℝ) - 1 else -1)) = 0
  rw [hsum_add, hsum_prod]
  by_cases hxz : x = z
  · simp only [hxz, ↓reduceIte]
    ring
  · simp only [hxz, ↓reduceIte]
    ring

/-- Row-orthogonality of `Matrix.crnkovicHadamard Fp Fq`: $H H^\top = 4p^2 I$ whenever
$|F_p| \equiv 3 \pmod 4$ and $|F_q| = 2|F_p| - 1$. -/
theorem crnkovicHadamard_mul_transpose (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ =
      (4 * (Fintype.card Fp : ℝ) ^ 2) •
        (1 : Matrix (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) ℝ) := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hq_real : (Fintype.card Fq : ℝ) = 2 * (Fintype.card Fp : ℝ) - 1 := by
    rw [hq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcharQ : ringChar Fq ≠ 2 := ringChar_ne_two_of_card_mod_two_eq_one Fq (by omega)
  have hinl_inr (r : Option Fp ⊕ Fp) (x : Fq) :
      (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ) (Sum.inl ()) (Sum.inr (r, x)) = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hdiag :
        ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inl ()) (Sum.inr (r, y)) *
            (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (r, y)) (Sum.inr (r, x)) =
          crnkovicSign r * (Fintype.card Fq : ℝ) := by
      simp [mul_comm]
    have hoff :
        ∑ s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
            ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inl ()) (Sum.inr (s, y)) *
              (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (s, y)) (Sum.inr (r, x)) =
          -2 * (Fintype.card Fp : ℝ) * crnkovicSign r := by
      have hterm : ∀ s ∈ (Finset.univ : Finset (Option Fp ⊕ Fp)).erase r,
          ∑ y : Fq, crnkovicHadamard Fp Fq (Sum.inl ()) (Sum.inr (s, y)) *
              (crnkovicHadamard Fp Fq)ᵀ (Sum.inr (s, y)) (Sum.inr (r, x)) =
            -crnkovicSign r := fun s hs ↦ by
        have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
        simp only [crnkovicHadamard_inl_inr, Matrix.transpose_apply,
          crnkovicHadamard_inr_inr_ne Fp Fq hrs, crnkovicSign_mul_eq_ite]
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [sum_quadraticChar_sub_left hcharQ x, mul_zero, add_zero, mul_one]
        calc
          crnkovicSign s * -(crnkovicSign r * crnkovicSign s) =
              -(crnkovicSign r * crnkovicSign s ^ 2) := by ring
          _ = -crnkovicSign r := by rw [crnkovicSign_sq_one, mul_one]
      rw [Finset.sum_congr rfl hterm]
      have hcard_erase :
          ((Finset.univ : Finset (Option Fp ⊕ Fp)).erase r).card = 2 * Fintype.card Fp := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_sum,
          Fintype.card_option]
        omega
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hdiag, hoff]
    simp only [crnkovicHadamard_inl_inl, Matrix.transpose_apply,
      crnkovicHadamard_inr_inl, one_mul]
    rw [hq_real]
    ring
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases i with ⟨⟩ | ⟨r, x⟩ <;> rcases j with ⟨⟩ | ⟨s, z⟩
  · simp only [↓reduceIte, mul_one, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
      crnkovicHadamard_entry_sq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_crnkovicHadamard_index Fp Fq hp1 hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [reduceCtorEq, ↓reduceIte, mul_zero]
    exact hinl_inr s z
  · simp only [reduceCtorEq, ↓reduceIte, mul_zero]
    have hsymm :
        (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ) (Sum.inr (r, x)) (Sum.inl ()) =
          (crnkovicHadamard Fp Fq * (crnkovicHadamard Fp Fq)ᵀ) (Sum.inl ()) (Sum.inr (r, x)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsymm]
    exact hinl_inr r x
  · by_cases hrs : r = s
    · subst hrs
      simpa using crnkovicHadamard_mul_transpose_inr_inr_same Fp Fq hp hq r x z
    · have hne : (Sum.inr (r, x) : Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) ≠ Sum.inr (s, z) := by
        intro h
        exact hrs (congrArg Prod.fst (Sum.inr.inj h))
      simp only [hne, ↓reduceIte, mul_zero]
      exact crnkovicHadamard_mul_transpose_inr_inr_ne Fp Fq hp hq hrs x z

/-- Whenever $|F_p| \equiv 3 \pmod 4$ and $|F_q| = 2|F_p| - 1$, `Matrix.crnkovicHadamard Fp Fq`
is a real Hadamard matrix. -/
theorem isHadamard_crnkovicHadamard (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    (crnkovicHadamard Fp Fq).IsHadamard := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hcard :
      (Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) : ℝ) = 4 * (Fintype.card Fp : ℝ) ^ 2 := by
    rw [card_crnkovicHadamard_index Fp Fq hp1 hq]
    push_cast
    rfl
  have hreg : IsRegular (Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) : ℝ) :=
    isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      (crnkovicHadamard_entry_dichotomy Fp Fq i j)) ?_ hreg
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hcard] using
    crnkovicHadamard_mul_transpose Fp Fq hp hq

/-- Column-orthogonality of `Matrix.crnkovicHadamard Fp Fq`: $H^\top H = 4p^2 I$ whenever
$|F_p| \equiv 3 \pmod 4$ and $|F_q| = 2|F_p| - 1$. -/
theorem crnkovicHadamard_transpose_mul (Fp Fq : Type*) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    (crnkovicHadamard Fp Fq)ᵀ * crnkovicHadamard Fp Fq =
      (4 * (Fintype.card Fp : ℝ) ^ 2) •
        (1 : Matrix (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) ℝ) := by
  have hp1 : 1 ≤ Fintype.card Fp := Fintype.card_pos
  have hcard :
      (Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) : ℝ) = 4 * (Fintype.card Fp : ℝ) ^ 2 := by
    rw [card_crnkovicHadamard_index Fp Fq hp1 hq]
    push_cast
    rfl
  simpa only [hcard] using (isHadamard_crnkovicHadamard Fp Fq hp hq).transpose_mul

/-- **Crnković's regular Hadamard theorem**: for finite fields $F_p$ and $F_q$ with
$|F_p| \equiv 3 \pmod 4$ and $|F_q| = 2|F_p| - 1$, `Matrix.crnkovicHadamard Fp Fq` is a regular
Hadamard matrix with constant line sum $2|F_p|$. -/
theorem isRegularHadamard_crnkovicHadamard (Fp Fq : Type*) [Field Fp] [Fintype Fp]
    [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hp : Fintype.card Fp % 4 = 3) (hq : Fintype.card Fq = 2 * Fintype.card Fp - 1) :
    (crnkovicHadamard Fp Fq).IsRegularHadamard (2 * (Fintype.card Fp : ℝ)) :=
  ⟨isHadamard_crnkovicHadamard Fp Fq hp hq,
    crnkovicHadamard_row_sum Fp Fq hq,
    crnkovicHadamard_col_sum Fp Fq hq⟩

end CrnkovicHadamard

/-! ### 3. Prime-Power Existence Theorem -/

section PrimePowerExistence

/-- Whenever $p$ and $2p - 1$ are prime powers with $p \equiv 3 \pmod 4$, there exists a regular
real Hadamard matrix of order $4p^2$ with constant line sum $2p$. -/
theorem exists_isRegularHadamard_four_mul_sq_of_isPrimePow {p : ℕ}
    (hp_pp : IsPrimePow p) (hq_pp : IsPrimePow (2 * p - 1)) (hp_mod : p % 4 = 3) :
    ∃ H : Matrix (Fin (4 * p ^ 2)) (Fin (4 * p ^ 2)) ℝ,
      H.IsRegularHadamard (2 * (p : ℝ)) := by
  classical
  rcases (isPrimePow_nat_iff p).mp hp_pp with ⟨p₀, k, hp₀, hk, hp_eq⟩
  rcases (isPrimePow_nat_iff (2 * p - 1)).mp hq_pp with ⟨q₀, m, hq₀, hm, hq_eq⟩
  have : Fact p₀.Prime := ⟨hp₀⟩
  have : Fact q₀.Prime := ⟨hq₀⟩
  have : Fintype (GaloisField p₀ k) := Fintype.ofFinite _
  have : Fintype (GaloisField q₀ m) := Fintype.ofFinite _
  have hcard_p : Fintype.card (GaloisField p₀ k) = p := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₀ k hk.ne', hp_eq]
  have hcard_q : Fintype.card (GaloisField q₀ m) = 2 * p - 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q₀ m hm.ne', hq_eq]
  have hreg := isRegularHadamard_crnkovicHadamard (GaloisField p₀ k) (GaloisField q₀ m)
    (by simpa [hcard_p] using hp_mod) (by simpa [hcard_p] using hcard_q)
  have hp1 : 1 ≤ Fintype.card (GaloisField p₀ k) := Fintype.card_pos
  have hcard_idx :
      Fintype.card (Unit ⊕ ((Option (GaloisField p₀ k) ⊕ GaloisField p₀ k) ×
        GaloisField q₀ m)) = 4 * p ^ 2 := by
    rw [card_crnkovicHadamard_index (GaloisField p₀ k) (GaloisField q₀ m) hp1
      (by simpa [hcard_p] using hcard_q), hcard_p]
  let e := Fintype.equivFinOfCardEq hcard_idx
  refine ⟨Matrix.reindex e e (crnkovicHadamard (GaloisField p₀ k) (GaloisField q₀ m)), ?_⟩
  simpa [hcard_p] using hreg.reindex e e

end PrimePowerExistence

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 3)` used to synthesize `Field (ZMod 3)` in the
witness section. -/
private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Local primality witness `Fact (Nat.Prime 5)` used to synthesize `Field (ZMod 5)` in the
witness section. -/
local instance instFactPrimeFiveCrnkovicRegular : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Positive witness at $p = 3$, $q = 5$: `crnkovicHadamard (ZMod 3) (ZMod 5)` is a regular
Hadamard matrix of order $36$ with line sum $6$. -/
theorem isRegularHadamard_crnkovicHadamard_zmod_three_five :
    (crnkovicHadamard (ZMod 3) (ZMod 5)).IsRegularHadamard 6 := by
  have hp : Fintype.card (ZMod 3) % 4 = 3 := by rw [ZMod.card 3]
  have hq : Fintype.card (ZMod 5) = 2 * Fintype.card (ZMod 3) - 1 := by
    rw [ZMod.card 5, ZMod.card 3]
  simpa [ZMod.card 3, show (2 : ℝ) * 3 = 6 by norm_num] using
    isRegularHadamard_crnkovicHadamard (ZMod 3) (ZMod 5) hp hq

/-- Positive witness of order $36$: there exists a `Fin 36 × Fin 36` regular real Hadamard matrix
with constant line sum $6$. -/
theorem exists_isRegularHadamard_thirtySix :
    ∃ H : Matrix (Fin 36) (Fin 36) ℝ, H.IsRegularHadamard 6 := by
  have hp3 : IsPrimePow 3 := Nat.prime_three.isPrimePow
  have hq5 : IsPrimePow (2 * 3 - 1) := Nat.prime_five.isPrimePow
  simpa [show 4 * 3 ^ 2 = 36 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] using
    exists_isRegularHadamard_four_mul_sq_of_isPrimePow hp3 hq5 rfl

/-- Sharpness of $p \equiv 3 \pmod 4$: at $p = 5 \equiv 1 \pmod 4$, `crnkovicAuxSkew (ZMod 5)` is
not skew-symmetric. -/
theorem not_crnkovicAuxSkew_transpose_zmod_five :
    (crnkovicAuxSkew (ZMod 5))ᵀ ≠ -crnkovicAuxSkew (ZMod 5) := by
  intro h
  have hent := congrFun (congrFun h (Sum.inl (some (0 : ZMod 5)))) (Sum.inl (some (1 : ZMod 5)))
  simp only [Matrix.transpose_apply, Matrix.neg_apply, crnkovicAuxSkew_inl_inl,
    paleySkewConferenceMatrix_some_some] at hent
  have h1 : quadraticChar (ZMod 5) (1 : ZMod 5) = 1 := map_one _
  have hm1 : quadraticChar (ZMod 5) (-1 : ZMod 5) = 1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_one (ZMod 5) (by rw [ZMod.card 5])
  rw [show (0 : ZMod 5) - 1 = -1 by ring, show (1 : ZMod 5) - 0 = 1 by ring, h1, hm1] at hent
  norm_num at hent

/-- Sharpness of $|F_q| = 2|F_p| - 1$: whenever $|F_q| \ne 2|F_p| - 1$,
`crnkovicHadamard Fp Fq` is not regular for any line sum $\sigma \in \mathbb{R}$. -/
theorem not_isRegularHadamard_crnkovicHadamard_of_card_ne (Fp Fq : Type*)
    [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq ≠ 2 * Fintype.card Fp - 1) (σ : ℝ) :
    ¬ (crnkovicHadamard Fp Fq).IsRegularHadamard σ := by
  intro hreg
  have hrow0 : σ = 1 + (Fintype.card Fq : ℝ) := by
    have h0 := hreg.row_sum (Sum.inl ())
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type] at h0
    simp only [crnkovicHadamard_inl_inl, crnkovicHadamard_inl_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h0
    rw [← Finset.mul_sum, sum_crnkovicSign Fp, mul_one] at h0
    exact h0.symm
  have hsq :
      (Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) : ℝ) = σ ^ 2 := hreg.card_eq_sq
  have hcard_idx :
      (Fintype.card (Unit ⊕ ((Option Fp ⊕ Fp) × Fq)) : ℝ) =
        1 + (2 * (Fintype.card Fp : ℝ) + 1) * (Fintype.card Fq : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_option]
    push_cast
    ring
  rw [hrow0, hcard_idx] at hsq
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.card_pos (α := Fq)
  have heq_real : (Fintype.card Fq : ℝ) = 2 * (Fintype.card Fp : ℝ) - 1 := by
    have hmul :
        (Fintype.card Fq : ℝ) * (2 * (Fintype.card Fp : ℝ) - 1 - Fintype.card Fq) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with hq0 | hdiff
    · linarith
    · linarith
  have hp_pos : 0 < Fintype.card Fp := Fintype.card_pos (α := Fp)
  have hp2 : 1 ≤ 2 * Fintype.card Fp := by omega
  have heq_int : (Fintype.card Fq : ℤ) = (2 * Fintype.card Fp - 1 : ℕ) := by
    apply Int.cast_injective (α := ℝ)
    push_cast [hp2]
    exact heq_real
  exact hq (Int.ofNat.inj heq_int)

/-- Concrete size-mismatch sharpness witness: `crnkovicHadamard (ZMod 3) (ZMod 3)` is not regular
for any $\sigma \in \mathbb{R}$. -/
theorem not_isRegularHadamard_crnkovicHadamard_zmod_three_three (σ : ℝ) :
    ¬ (crnkovicHadamard (ZMod 3) (ZMod 3)).IsRegularHadamard σ :=
  not_isRegularHadamard_crnkovicHadamard_of_card_ne (ZMod 3) (ZMod 3)
    (by rw [ZMod.card 3]; norm_num) σ

/-- Sharpness of $p \equiv 3 \pmod 4$ at matched field sizes: even when
$|F_q| = 9 = 2 \cdot 5 - 1$, `crnkovicHadamard (ZMod 5) Fq` fails orthogonality and is not
regular for any $\sigma \in \mathbb{R}$. -/
theorem not_isRegularHadamard_crnkovicHadamard_zmod_five_of_card_nine (Fq : Type*)
    [Field Fq] [Fintype Fq] [DecidableEq Fq] (hq : Fintype.card Fq = 9) (σ : ℝ) :
    ¬ (crnkovicHadamard (ZMod 5) Fq).IsRegularHadamard σ := by
  intro hreg
  let r : Option (ZMod 5) ⊕ ZMod 5 := Sum.inl (some 0)
  let s : Option (ZMod 5) ⊕ ZMod 5 := Sum.inl (some 1)
  have hrs : r ≠ s := fun h ↦
    (by decide : (0 : ZMod 5) ≠ 1) (Option.some.inj (Sum.inl.inj h))
  have hne : (Sum.inr (r, (0 : Fq)) : Unit ⊕ ((Option (ZMod 5) ⊕ ZMod 5) × Fq)) ≠
      Sum.inr (s, (0 : Fq)) := fun h ↦ hrs (congrArg Prod.fst (Sum.inr.inj h))
  have horth :
      (crnkovicHadamard (ZMod 5) Fq * (crnkovicHadamard (ZMod 5) Fq)ᵀ)
          (Sum.inr (r, (0 : Fq))) (Sum.inr (s, (0 : Fq))) = 0 := by
    have h := congrFun (congrFun hreg.isHadamard.mul_transpose (Sum.inr (r, (0 : Fq))))
      (Sum.inr (s, (0 : Fq)))
    simpa [hne] using h
  have hq5 : Fintype.card Fq = 2 * Fintype.card (ZMod 5) - 1 := by
    rw [hq, ZMod.card 5]
  have hq4 : Fintype.card Fq % 4 = 1 := by omega
  rw [crnkovicHadamard_mul_transpose_inr_inr_ne_formula (ZMod 5) Fq hq5 hq4 hrs 0 0] at horth
  let U : Finset (Option (ZMod 5) ⊕ ZMod 5) := (Finset.univ.erase r).erase s
  have hT_dot :
      ∑ t ∈ U, crnkovicAuxSkew (ZMod 5) r t * crnkovicAuxSkew (ZMod 5) s t = 1 := by
    have hchar5 : ringChar (ZMod 5) ≠ 2 :=
      ringChar_ne_two_of_card_mod_two_eq_one (ZMod 5) (by rw [ZMod.card 5])
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Option (ZMod 5) ⊕ ZMod 5))
      (fun t ↦ crnkovicAuxSkew (ZMod 5) r t * crnkovicAuxSkew (ZMod 5) s t) (Finset.mem_univ r)
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Option (ZMod 5) ⊕ ZMod 5)).erase r)
      (fun t ↦ crnkovicAuxSkew (ZMod 5) r t * crnkovicAuxSkew (ZMod 5) s t)
      (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)
    rw [crnkovicAuxSkew_diag (ZMod 5) r, zero_mul, zero_add] at h1
    rw [crnkovicAuxSkew_diag (ZMod 5) s, mul_zero, zero_add, h1] at h2
    dsimp only [U]
    rw [h2, Fintype.sum_sum_type, Fintype.sum_option]
    have h01 : (0 : ZMod 5) ≠ 1 := by decide
    have hm1 : quadraticChar (ZMod 5) (-1 : ZMod 5) = 1 :=
      quadraticChar_neg_one_of_card_mod_four_eq_one (ZMod 5) (by rw [ZMod.card 5])
    have h1z : quadraticChar (ZMod 5) (1 : ZMod 5) = 1 := map_one _
    have htop :
        ∑ z : ZMod 5, crnkovicAuxSkew (ZMod 5) r (Sum.inl (some z)) *
            crnkovicAuxSkew (ZMod 5) s (Sum.inl (some z)) = -1 := by
      simp only [r, s, crnkovicAuxSkew_inl_inl, paleySkewConferenceMatrix_some_some]
      rw [sum_quadraticChar_sub_mul_sub hchar5 (0 : ZMod 5) (1 : ZMod 5)]
      simp only [h01, ↓reduceIte]
    have hbot :
        ∑ z : ZMod 5, crnkovicAuxSkew (ZMod 5) r (Sum.inr z) *
            crnkovicAuxSkew (ZMod 5) s (Sum.inr z) = 1 := by
      simp only [r, s, crnkovicAuxSkew_inl_some_inr, sub_zero]
      have hsum := sum_ite_add_mul_quadraticChar hchar5 (1 : ℝ) (1 : ℝ) (0 : ZMod 5) (1 : ZMod 5)
      simp only [one_mul, h01, ↓reduceIte, zero_sub, sub_zero, hm1, h1z] at hsum
      rw [hsum]
      norm_num
    rw [htop, hbot]
    simp only [r, s, crnkovicAuxSkew_inl_inl, paleySkewConferenceMatrix_some_none,
      neg_mul, neg_neg, one_mul]
    norm_num
  change (crnkovicSign r * crnkovicSign s) *
      (-1 + (if (0 : Fq) = 0 then (Fintype.card Fq : ℝ) else 0) +
        (∑ t ∈ U, (crnkovicAuxSkew (ZMod 5) r t + crnkovicAuxSkew (ZMod 5) s t)) *
          (quadraticChar Fq ((0 : Fq) - 0) : ℝ) +
        (∑ t ∈ U, crnkovicAuxSkew (ZMod 5) r t * crnkovicAuxSkew (ZMod 5) s t) *
          (if (0 : Fq) = 0 then (Fintype.card Fq : ℝ) - 1 else -1)) = 0 at horth
  simp only [r, s, crnkovicSign_inl, mul_one, one_mul, ↓reduceIte, sub_self,
    quadraticChar_zero, Int.cast_zero, mul_zero, add_zero, hq, hT_dot] at horth
  norm_num at horth

/-- Inhabitation of the matched-size counterexample at $p = 5$, $|F_q| = 9 = 2 \cdot 5 - 1$. -/
theorem exists_card_nine_not_isRegularHadamard_crnkovicHadamard_zmod_five :
    ∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq),
      Fintype.card Fq = 9 ∧ ∀ σ : ℝ, ¬ (crnkovicHadamard (ZMod 5) Fq).IsRegularHadamard σ := by
  classical
  have : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  exact ⟨GaloisField 3 2, inferInstance, inferInstance, inferInstance, hcard,
    fun σ ↦ not_isRegularHadamard_crnkovicHadamard_zmod_five_of_card_nine
      (GaloisField 3 2) hcard σ⟩

end Witnesses

end Matrix

module

public import PaperLib.Combinatorics.HadamardMatrix.Equivalence
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum

/-!
# Paley Conference, Type I, and Type II Hadamard Matrices

For a finite field `F` of cardinality $q$, this module develops combinatorial infrastructure on the
projective line `OnePoint F` ($\mathrm{PG}(1, F) = \{\infty\} \cup F$) and constructs the classical
Paley (1933) conference, Type I, and Type II matrices over $\mathbb{Z}$:

1. **Combinatorial infrastructure on `OnePoint`**: computable `DecidableEq (OnePoint X)`, exact
   cardinality `Fintype.card (OnePoint X) = Fintype.card X + 1`, sum decomposition over
   `OnePoint X`, and the coordinate-negation involution `OnePoint.negEquiv`.
2. **Paley conference, Type I, and Type II matrices**: `FiniteField.paleyConfMatrix`,
   `FiniteField.paleyTypeIMatrix`, and `FiniteField.paleyTypeIIMatrix`, together with their
   entrywise evaluation lemmas, ring-isomorphism invariance, and `{1, -1}` (`unitary ℤ`) entry
   membership.
3. **Conference identities and transpose negation-permutation**: off-diagonal quadratic-character
   correlation in $\mathbb{Z}$, the odd-characteristic Gram identities
   $C C^{\mathsf{T}} = C^{\mathsf{T}} C = q I$, symmetry and $C^2 = q I$ for
   $q \equiv 1 \pmod{4}$, and transpose equivalence via coordinate negation
   `OnePoint.negEquiv` on `OnePoint F`.
4. **Paley Type I and Type II Hadamard theorems, sharpness, and concrete witnesses**:
   `(paleyTypeIMatrix F).IsHadamard` iff $q \equiv 3 \pmod{4}$ (with explicit sharpness for
   $q \equiv 1 \pmod{4}$ and $\mathrm{char}(F) = 2$), symmetry and
   `(paleyTypeIIMatrix F).IsHadamard` iff $q \equiv 1 \pmod{4}$, and concrete witnesses on
   `ZMod 3` (order $4$), `ZMod 5` (order $12$), and `ZMod 241` yielding Hadamard matrices on
   `Fin 484` and `Fin 22 × Fin 22` ($484 = 22^2$).

## Main declarations

- `OnePoint.instDecidableEq`, `OnePoint.card_onePoint`, `OnePoint.sum_onePoint`,
  `OnePoint.negEquiv`, `OnePoint.negEquiv_def`, `OnePoint.negEquiv_infty`, `OnePoint.negEquiv_coe`,
  `OnePoint.negEquiv_symm`, `OnePoint.negEquiv_negEquiv`: decidable equality, cardinality, sum
  splitting, and coordinate-negation involution on `OnePoint`.
- `FiniteField.paleyConfMatrix`, `FiniteField.paleyConfMatrix_def`,
  `FiniteField.paleyConfMatrix_infty_infty`, `FiniteField.paleyConfMatrix_infty_coe`,
  `FiniteField.paleyConfMatrix_coe_infty`, `FiniteField.paleyConfMatrix_coe_coe`,
  `FiniteField.paleyConfMatrix_diag`, `FiniteField.paleyConfMatrix_ringEquiv`,
  `FiniteField.paleyConfMatrix_offDiag_mem_unitary`,
  `FiniteField.paleyTypeIMatrix`, `FiniteField.paleyTypeIMatrix_def`,
  `FiniteField.paleyTypeIMatrix_infty_infty`, `FiniteField.paleyTypeIMatrix_infty_coe`,
  `FiniteField.paleyTypeIMatrix_coe_infty`, `FiniteField.paleyTypeIMatrix_coe_coe`,
  `FiniteField.paleyTypeIMatrix_coe_self`, `FiniteField.paleyTypeIMatrix_coe_ne`,
  `FiniteField.paleyTypeIMatrix_ringEquiv`, `FiniteField.paleyTypeIMatrix_apply_mem_unitary`,
  `FiniteField.paleyTypeIIMatrix`, `FiniteField.paleyTypeIIMatrix_def`,
  `FiniteField.paleyTypeIIMatrix_false_false`, `FiniteField.paleyTypeIIMatrix_false_true`,
  `FiniteField.paleyTypeIIMatrix_true_false`, `FiniteField.paleyTypeIIMatrix_true_true`,
  `FiniteField.paleyTypeIIMatrix_apply_mem_unitary`: Paley conference, Type I, and Type II
  matrices and their entrywise API.
- `FiniteField.sum_quadraticChar_sub_mul_quadraticChar_sub`,
  `FiniteField.paleyConfMatrix_transpose_eq_submatrix`,
  `FiniteField.paleyConfMatrix_mul_transpose`, `FiniteField.paleyConfMatrix_transpose_mul`,
  `FiniteField.isSymm_paleyConfMatrix`, `FiniteField.paleyConfMatrix_mul_self`,
  `FiniteField.paleyTypeIMatrix_transpose_eq_submatrix`,
  `FiniteField.isHadamardEquiv_transpose_paleyTypeIMatrix`: character correlation, conference
  identities, and transpose reindexing/equivalence under coordinate negation.
- `FiniteField.isHadamard_paleyTypeIMatrix`,
  `FiniteField.not_isHadamard_paleyTypeIMatrix_of_card_mod_four_eq_one`,
  `FiniteField.not_isHadamard_paleyTypeIMatrix_of_char_two`,
  `FiniteField.isHadamard_paleyTypeIMatrix_iff`,
  `FiniteField.isSymm_paleyTypeIIMatrix`, `FiniteField.isHadamard_paleyTypeIIMatrix`,
  `FiniteField.not_isHadamard_paleyTypeIIMatrix_of_card_mod_four_eq_three`,
  `FiniteField.not_isHadamard_paleyTypeIIMatrix_of_char_two`,
  `FiniteField.isHadamard_paleyTypeIIMatrix_iff`,
  `FiniteField.isHadamard_paleyTypeIMatrix_zmod_three`,
  `FiniteField.not_isHadamard_paleyTypeIMatrix_zmod_five`,
  `FiniteField.isHadamard_paleyTypeIIMatrix_zmod_five`,
  `FiniteField.isHadamard_paleyTypeIIMatrix_zmod_241`,
  `FiniteField.exists_isHadamard_fin_484`,
  `FiniteField.exists_isHadamard_prod_fin_22`: Paley Type I and Type II Hadamard characterizations,
  sharpness, and concrete witnesses of orders $4$, $12$, and $484$.

## References

* Vedran Krčadinac, Mario Osvin Pavčević, Kristijan Tabak, *Three-dimensional Hadamard matrices
  of Paley type*, arXiv:2305.12415 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix OnePoint

/-! ### 1. Combinatorial Infrastructure on `OnePoint` -/

namespace OnePoint

private def equivOption (X : Type*) : OnePoint X ≃ Option X where
  toFun
    | ∞ => none
    | (x : X) => Option.some x
  invFun
    | none => ∞
    | Option.some x => (x : OnePoint X)
  left_inv z := by
    cases z using OnePoint.rec <;> rfl
  right_inv o := by
    cases o <;> rfl

/-- Computable decidable equality on `OnePoint X` induced by decidable equality on `X`. -/
instance instDecidableEq {X : Type*} [DecidableEq X] : DecidableEq (OnePoint X)
  | ∞, ∞ => isTrue rfl
  | ∞, (y : X) => isFalse (OnePoint.infty_ne_coe y)
  | (x : X), ∞ => isFalse (OnePoint.coe_ne_infty x)
  | (x : X), (y : X) =>
    if h : x = y then isTrue (congrArg OnePoint.some h)
    else isFalse (fun hxy ↦ h (OnePoint.coe_eq_coe.mp hxy))

/-- The cardinality of `OnePoint X` over a finite type `X` is `Fintype.card X + 1`. -/
@[simp]
theorem card_onePoint (X : Type*) [Fintype X] :
    Fintype.card (OnePoint X) = Fintype.card X + 1 := by
  rw [Fintype.card_congr (equivOption X), Fintype.card_option]

/-- Splitting a finite sum over `OnePoint X` into the value at `∞` and the sum over `X`. -/
theorem sum_onePoint {X M : Type*} [Fintype X] [AddCommMonoid M] (f : OnePoint X → M) :
    (∑ x : OnePoint X, f x) = f ∞ + ∑ a : X, f a := by
  rw [← (equivOption X).symm.sum_comp, Fintype.sum_option]
  rfl

/-- Coordinate-negation involution on `OnePoint G`, fixing `∞` and sending `(x : G)` to
`(-x : G)`. -/
def negEquiv (G : Type*) [InvolutiveNeg G] : OnePoint G ≃ OnePoint G where
  toFun
    | ∞ => ∞
    | (x : G) => ((-x : G) : OnePoint G)
  invFun
    | ∞ => ∞
    | (x : G) => ((-x : G) : OnePoint G)
  left_inv z := by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe x => simp
  right_inv z := by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe x => simp

/-- Evaluation of `OnePoint.negEquiv` as `OnePoint.map (-·)`. -/
theorem negEquiv_def {G : Type*} [InvolutiveNeg G] (z : OnePoint G) :
    negEquiv G z = z.map (-·) := by
  cases z using OnePoint.rec <;> rfl

@[simp, grind =]
theorem negEquiv_infty (G : Type*) [InvolutiveNeg G] : negEquiv G ∞ = ∞ := rfl

@[simp, grind =]
theorem negEquiv_coe {G : Type*} [InvolutiveNeg G] (x : G) :
    negEquiv G (x : OnePoint G) = ((-x : G) : OnePoint G) := rfl

@[simp, grind =]
theorem negEquiv_symm (G : Type*) [InvolutiveNeg G] : (negEquiv G).symm = negEquiv G := rfl

@[simp, grind =]
theorem negEquiv_negEquiv {G : Type*} [InvolutiveNeg G] (z : OnePoint G) :
    negEquiv G (negEquiv G z) = z :=
  (negEquiv G).left_inv z

end OnePoint

namespace FiniteField

/-! ### 2. Paley Conference, Type I, and Type II Matrices -/

section Matrices

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

variable (F) in
/-- The **Paley conference matrix** on the projective line `OnePoint F` over a finite field `F`:
the integer matrix with zero diagonal, `1` along the infinity border off the diagonal, and
`quadraticChar F (y - x)` on finite pairs `(x, y)`. -/
def paleyConfMatrix : Matrix (OnePoint F) (OnePoint F) ℤ :=
  Matrix.of fun
    | ∞, ∞ => 0
    | ∞, (_ : F) => 1
    | (_ : F), ∞ => 1
    | (x : F), (y : F) => quadraticChar F (y - x)

/-- Definitional expansion of `FiniteField.paleyConfMatrix`. -/
theorem paleyConfMatrix_def :
    paleyConfMatrix F = Matrix.of fun
      | ∞, ∞ => 0
      | ∞, (_ : F) => 1
      | (_ : F), ∞ => 1
      | (x : F), (y : F) => quadraticChar F (y - x) := rfl

@[simp, grind =]
theorem paleyConfMatrix_infty_infty : paleyConfMatrix F ∞ ∞ = 0 := rfl

@[simp, grind =]
theorem paleyConfMatrix_infty_coe (y : F) : paleyConfMatrix F ∞ (y : OnePoint F) = 1 := rfl

@[simp, grind =]
theorem paleyConfMatrix_coe_infty (x : F) : paleyConfMatrix F (x : OnePoint F) ∞ = 1 := rfl

@[simp, grind =]
theorem paleyConfMatrix_coe_coe (x y : F) :
    paleyConfMatrix F (x : OnePoint F) (y : OnePoint F) = quadraticChar F (y - x) := rfl

/-- Every diagonal entry of `FiniteField.paleyConfMatrix` vanishes. -/
@[grind =]
theorem paleyConfMatrix_diag (p : OnePoint F) : paleyConfMatrix F p p = 0 := by
  cases p using OnePoint.rec <;> simp

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves the entries of
`FiniteField.paleyConfMatrix` along `OnePoint.map e`. -/
theorem paleyConfMatrix_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (p q : OnePoint F) :
    paleyConfMatrix E (p.map e) (q.map e) = paleyConfMatrix F p q := by
  cases p using OnePoint.rec <;> cases q using OnePoint.rec <;>
    simp [← map_sub]

/-- Every off-diagonal entry of `FiniteField.paleyConfMatrix` lies in `unitary ℤ` (`{1, -1}`). -/
@[simp]
theorem paleyConfMatrix_offDiag_mem_unitary {p q : OnePoint F} (hpq : p ≠ q) :
    paleyConfMatrix F p q ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · exact (hpq rfl).elim
  · simp
  · simp
  · rename_i x y
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hpq (congrArg OnePoint.some h.symm)
    simpa only [paleyConfMatrix_coe_coe] using quadraticChar_dichotomy hxy

variable (F) in
/-- The **Paley Type I matrix** on the projective line `OnePoint F` over a finite field `F`:
the integer `{1, -1}`-matrix with entry `-1` at `(∞, ∞)`, `1` at `(∞, y)`, `(x, ∞)`, and `(x, x)`
for `x, y : F`, and `quadraticChar F (y - x)` for distinct `x, y : F`. When
`Fintype.card F % 4 = 3`, this is a Hadamard matrix of order `Fintype.card F + 1`. -/
def paleyTypeIMatrix : Matrix (OnePoint F) (OnePoint F) ℤ :=
  Matrix.of fun
    | ∞, ∞ => -1
    | ∞, (_ : F) => 1
    | (_ : F), ∞ => 1
    | (x : F), (y : F) => if x = y then 1 else quadraticChar F (y - x)

/-- Definitional expansion of `FiniteField.paleyTypeIMatrix`. -/
theorem paleyTypeIMatrix_def :
    paleyTypeIMatrix F = Matrix.of fun
      | ∞, ∞ => -1
      | ∞, (_ : F) => 1
      | (_ : F), ∞ => 1
      | (x : F), (y : F) => if x = y then 1 else quadraticChar F (y - x) := rfl

@[simp, grind =]
theorem paleyTypeIMatrix_infty_infty : paleyTypeIMatrix F ∞ ∞ = -1 := rfl

@[simp, grind =]
theorem paleyTypeIMatrix_infty_coe (y : F) : paleyTypeIMatrix F ∞ (y : OnePoint F) = 1 := rfl

@[simp, grind =]
theorem paleyTypeIMatrix_coe_infty (x : F) : paleyTypeIMatrix F (x : OnePoint F) ∞ = 1 := rfl

@[simp, grind =]
theorem paleyTypeIMatrix_coe_coe (x y : F) :
    paleyTypeIMatrix F (x : OnePoint F) (y : OnePoint F) =
      if x = y then 1 else quadraticChar F (y - x) := rfl

/-- Diagonal evaluation of `FiniteField.paleyTypeIMatrix` at a finite point `(x : F)`. -/
@[grind =]
theorem paleyTypeIMatrix_coe_self (x : F) :
    paleyTypeIMatrix F (x : OnePoint F) (x : OnePoint F) = 1 := by
  simp

/-- Off-diagonal evaluation of `FiniteField.paleyTypeIMatrix` at distinct finite points
`x ≠ y : F`. -/
@[grind =]
theorem paleyTypeIMatrix_coe_ne {x y : F} (hxy : x ≠ y) :
    paleyTypeIMatrix F (x : OnePoint F) (y : OnePoint F) = quadraticChar F (y - x) := by
  simp [hxy]

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves the entries of
`FiniteField.paleyTypeIMatrix` along `OnePoint.map e`. -/
theorem paleyTypeIMatrix_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (p q : OnePoint F) :
    paleyTypeIMatrix E (p.map e) (q.map e) = paleyTypeIMatrix F p q := by
  cases p using OnePoint.rec <;> cases q using OnePoint.rec <;>
    simp [e.injective.eq_iff, ← map_sub]

/-- Every entry of `FiniteField.paleyTypeIMatrix` lies in `unitary ℤ` (`{1, -1}`). -/
@[simp]
theorem paleyTypeIMatrix_apply_mem_unitary (p q : OnePoint F) :
    paleyTypeIMatrix F p q ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · simp
  · simp
  · simp
  · rename_i x y
    rw [paleyTypeIMatrix_coe_coe]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      exact quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hxy))

variable (F) in
/-- The **Paley Type II matrix** of order `2 * (Fintype.card F + 1)` over a finite field `F`,
indexed by `Bool × OnePoint F` in four `(q + 1) × (q + 1)` blocks built from
`C = paleyConfMatrix F`:
- `(false, false) ↦ C + 1`
- `(false, true) ↦ C - 1`
- `(true, false) ↦ C - 1`
- `(true, true) ↦ -(C + 1)`.
When `Fintype.card F % 4 = 1`, this is a symmetric Hadamard matrix of order
`2 * (Fintype.card F + 1)`. -/
def paleyTypeIIMatrix : Matrix (Bool × OnePoint F) (Bool × OnePoint F) ℤ :=
  Matrix.of fun (b₁, p) (b₂, q) ↦
    match b₁, b₂ with
    | false, false => (paleyConfMatrix F + 1) p q
    | false, true => (paleyConfMatrix F - 1) p q
    | true, false => (paleyConfMatrix F - 1) p q
    | true, true => (-(paleyConfMatrix F + 1)) p q

/-- Definitional expansion of `FiniteField.paleyTypeIIMatrix`. -/
theorem paleyTypeIIMatrix_def :
    paleyTypeIIMatrix F = Matrix.of fun (b₁, p) (b₂, q) ↦
      match b₁, b₂ with
      | false, false => (paleyConfMatrix F + 1) p q
      | false, true => (paleyConfMatrix F - 1) p q
      | true, false => (paleyConfMatrix F - 1) p q
      | true, true => (-(paleyConfMatrix F + 1)) p q := rfl

@[simp, grind =]
theorem paleyTypeIIMatrix_false_false (p q : OnePoint F) :
    paleyTypeIIMatrix F (false, p) (false, q) = (paleyConfMatrix F + 1) p q := rfl

@[simp, grind =]
theorem paleyTypeIIMatrix_false_true (p q : OnePoint F) :
    paleyTypeIIMatrix F (false, p) (true, q) = (paleyConfMatrix F - 1) p q := rfl

@[simp, grind =]
theorem paleyTypeIIMatrix_true_false (p q : OnePoint F) :
    paleyTypeIIMatrix F (true, p) (false, q) = (paleyConfMatrix F - 1) p q := rfl

@[simp, grind =]
theorem paleyTypeIIMatrix_true_true (p q : OnePoint F) :
    paleyTypeIIMatrix F (true, p) (true, q) = (-(paleyConfMatrix F + 1)) p q := rfl

/-- Every entry of `FiniteField.paleyTypeIIMatrix` lies in `unitary ℤ` (`{1, -1}`). -/
@[simp]
theorem paleyTypeIIMatrix_apply_mem_unitary (u v : Bool × OnePoint F) :
    paleyTypeIIMatrix F u v ∈ unitary ℤ := by
  rcases u with ⟨b₁, p⟩
  rcases v with ⟨b₂, q⟩
  by_cases hpq : p = q
  · subst hpq
    cases b₁ <;> cases b₂ <;>
      simp [Unitary.mem_iff_eq_one_or_eq_neg_one, paleyConfMatrix_diag]
  · have hoff : paleyConfMatrix F p q ∈ unitary ℤ := paleyConfMatrix_offDiag_mem_unitary hpq
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one] at hoff ⊢
    cases b₁ <;> cases b₂ <;> simp only [paleyTypeIIMatrix_false_false,
      paleyTypeIIMatrix_false_true, paleyTypeIIMatrix_true_false, paleyTypeIIMatrix_true_true,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_ne hpq, add_zero,
      sub_zero]
    · exact hoff
    · exact hoff
    · exact hoff
    · omega

end Matrices

/-! ### 3. Conference Identities and Transpose Negation-Permutation -/

section ConferenceIdentities

private lemma ringChar_ne_two_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro hchar
  have heven := FiniteField.even_card_of_char_two hchar
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma quadraticChar_neg_one_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (isSquare_neg_one_iff.mpr (by omega))

/-- Off-diagonal quadratic-character correlation in `ℤ` over a finite field `F` of odd
characteristic: for distinct `a ≠ b : F`,
`∑ y : F, quadraticChar F (y - a) * quadraticChar F (y - b) = -1`. -/
theorem sum_quadraticChar_sub_mul_quadraticChar_sub (hF : ringChar F ≠ 2) {a b : F}
    (hab : a ≠ b) :
    ∑ y : F, quadraticChar F (y - a) * quadraticChar F (y - b) = -1 := by
  have hcomp :
      ∑ y : F, quadraticChar F (y - a) * quadraticChar F (y - b) =
        ∑ u : F, quadraticChar F (u * (1 * u + (a - b))) := by
    rw [← Equiv.sum_comp (Equiv.subRight a) (fun u : F ↦ quadraticChar F (u * (1 * u + (a - b))))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change quadraticChar F (y - a) * quadraticChar F (y - b) =
      quadraticChar F ((y - a) * (1 * (y - a) + (a - b)))
    rw [← map_mul]
    congr 1
    ring
  rw [hcomp, sum_quadraticChar_mul_linear_of_ne_zero hF 1 (sub_ne_zero.mpr hab), map_one]

variable (F) in
/-- Transposing `FiniteField.paleyConfMatrix F` coincides with simultaneously negating finite
coordinates via `OnePoint.negEquiv F`. -/
theorem paleyConfMatrix_transpose_eq_submatrix :
    (paleyConfMatrix F)ᵀ =
      (paleyConfMatrix F).submatrix (OnePoint.negEquiv F) (OnePoint.negEquiv F) := by
  ext p q
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · rename_i x y
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, OnePoint.negEquiv_coe,
      paleyConfMatrix_coe_coe]
    congr 1
    ring

/-- Right Gram conference identity for `FiniteField.paleyConfMatrix` in odd characteristic:
`paleyConfMatrix F * (paleyConfMatrix F)ᵀ = |F| • 1`. -/
theorem paleyConfMatrix_mul_transpose (hF : ringChar F ≠ 2) :
    paleyConfMatrix F * (paleyConfMatrix F)ᵀ = (Fintype.card F : ℤ) • 1 := by
  ext p q
  rw [Matrix.mul_apply, OnePoint.sum_onePoint]
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · simp
  · rename_i b
    simp only [Matrix.transpose_apply, paleyConfMatrix_infty_infty, paleyConfMatrix_coe_infty,
      zero_mul, paleyConfMatrix_infty_coe, paleyConfMatrix_coe_coe, one_mul, zero_add,
      Matrix.smul_apply, Matrix.one_apply_ne (OnePoint.infty_ne_coe b), smul_zero]
    have hsum : ∑ y : F, quadraticChar F (y - b) = ∑ u : F, quadraticChar F u :=
      Equiv.sum_comp (Equiv.subRight b) (fun u : F ↦ quadraticChar F u)
    rw [hsum, quadraticChar_sum_zero hF]
  · rename_i a
    simp only [Matrix.transpose_apply, paleyConfMatrix_coe_infty, paleyConfMatrix_infty_infty,
      mul_zero, paleyConfMatrix_coe_coe, paleyConfMatrix_infty_coe, mul_one, zero_add,
      Matrix.smul_apply, Matrix.one_apply_ne (OnePoint.coe_ne_infty a), smul_zero]
    have hsum : ∑ y : F, quadraticChar F (y - a) = ∑ u : F, quadraticChar F u :=
      Equiv.sum_comp (Equiv.subRight a) (fun u : F ↦ quadraticChar F u)
    rw [hsum, quadraticChar_sum_zero hF]
  · rename_i a b
    simp only [Matrix.transpose_apply, paleyConfMatrix_coe_infty, mul_one, paleyConfMatrix_coe_coe]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hsq : ∑ y : F, quadraticChar F (y - a) * quadraticChar F (y - a) =
          (Fintype.card F : ℤ) - 1 := by
        have hcomp : ∑ y : F, quadraticChar F (y - a) * quadraticChar F (y - a) =
            ∑ u : F, quadraticChar F (u * (1 * u)) := by
          rw [← Equiv.sum_comp (Equiv.subRight a)
            (fun u : F ↦ quadraticChar F (u * (1 * u)))]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          change quadraticChar F (y - a) * quadraticChar F (y - a) =
            quadraticChar F ((y - a) * (1 * (y - a)))
          rw [one_mul, ← map_mul]
        rw [hcomp, sum_quadraticChar_mul_self_mul 1, map_one, mul_one]
      omega
    · have hab' : (a : OnePoint F) ≠ (b : OnePoint F) := fun h ↦ hab (OnePoint.coe_eq_coe.mp h)
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hab', smul_zero]
      rw [sum_quadraticChar_sub_mul_quadraticChar_sub hF hab]
      omega

/-- Left Gram conference identity for `FiniteField.paleyConfMatrix` in odd characteristic:
`(paleyConfMatrix F)ᵀ * paleyConfMatrix F = |F| • 1`. -/
theorem paleyConfMatrix_transpose_mul (hF : ringChar F ≠ 2) :
    (paleyConfMatrix F)ᵀ * paleyConfMatrix F = (Fintype.card F : ℤ) • 1 := by
  let e := OnePoint.negEquiv F
  have hsubT : ((paleyConfMatrix F)ᵀ).submatrix e e = paleyConfMatrix F := by
    ext p q
    simp [e, paleyConfMatrix_transpose_eq_submatrix]
  calc (paleyConfMatrix F)ᵀ * paleyConfMatrix F
      = (paleyConfMatrix F).submatrix e e * ((paleyConfMatrix F)ᵀ).submatrix e e := by
        rw [← paleyConfMatrix_transpose_eq_submatrix, hsubT]
    _ = (paleyConfMatrix F * (paleyConfMatrix F)ᵀ).submatrix e e := by
        rw [Matrix.submatrix_mul_equiv]
    _ = ((Fintype.card F : ℤ) • (1 : Matrix (OnePoint F) (OnePoint F) ℤ)).submatrix e e := by
        rw [paleyConfMatrix_mul_transpose hF]
    _ = (Fintype.card F : ℤ) • 1 := by
        ext p q
        simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
          EmbeddingLike.apply_eq_iff_eq]

/-- When `Fintype.card F % 4 = 1`, `FiniteField.paleyConfMatrix F` is symmetric. -/
theorem isSymm_paleyConfMatrix (hF : Fintype.card F % 4 = 1) :
    (paleyConfMatrix F).IsSymm := by
  ext p q
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · rename_i x y
    simp only [Matrix.transpose_apply, paleyConfMatrix_coe_coe]
    rw [show x - y = (-1 : F) * (y - x) by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_one hF, one_mul]

/-- Symmetric conference identity for `FiniteField.paleyConfMatrix` when `Fintype.card F % 4 = 1`:
`paleyConfMatrix F * paleyConfMatrix F = |F| • 1`. -/
theorem paleyConfMatrix_mul_self (hF : Fintype.card F % 4 = 1) :
    paleyConfMatrix F * paleyConfMatrix F = (Fintype.card F : ℤ) • 1 := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card (by omega)
  simpa only [(isSymm_paleyConfMatrix hF).eq] using paleyConfMatrix_transpose_mul hodd

variable (F) in
/-- Transposing `FiniteField.paleyTypeIMatrix F` coincides with simultaneously negating finite
coordinates via `OnePoint.negEquiv F`. -/
theorem paleyTypeIMatrix_transpose_eq_submatrix :
    (paleyTypeIMatrix F)ᵀ =
      (paleyTypeIMatrix F).submatrix (OnePoint.negEquiv F) (OnePoint.negEquiv F) := by
  ext p q
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · rename_i x y
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, OnePoint.negEquiv_coe,
      paleyTypeIMatrix_coe_coe, neg_inj]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      congr 1
      ring

/-- The transpose of `FiniteField.paleyTypeIMatrix F` is Hadamard equivalent to
`FiniteField.paleyTypeIMatrix F` via coordinate negation `OnePoint.negEquiv F`. -/
theorem isHadamardEquiv_transpose_paleyTypeIMatrix :
    ((paleyTypeIMatrix F)ᵀ).IsHadamardEquiv (paleyTypeIMatrix F) := by
  rw [paleyTypeIMatrix_transpose_eq_submatrix]
  exact Matrix.IsHadamardEquiv.of_submatrix_equiv (OnePoint.negEquiv F) (OnePoint.negEquiv F)
    (paleyTypeIMatrix F)

end ConferenceIdentities

/-! ### 4. Paley Type I and Type II Hadamard Matrices, Sharpness, and Concrete Witnesses -/

section InftySignDiag

private def inftySignDiag (X : Type*) [DecidableEq X] : Matrix (OnePoint X) (OnePoint X) ℤ :=
  Matrix.diagonal fun p ↦ p.elim (-1) (fun _ ↦ 1)

private lemma inftySignDiag_transpose {X : Type*} [DecidableEq X] :
    (inftySignDiag X)ᵀ = inftySignDiag X :=
  Matrix.diagonal_transpose _

private lemma inftySignDiag_mul_self {X : Type*} [Fintype X] [DecidableEq X] :
    inftySignDiag X * inftySignDiag X = 1 := by
  rw [inftySignDiag, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext p
  cases p using OnePoint.rec <;> rfl

end InftySignDiag

section HadamardTheorems

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma paleyTypeIMatrix_eq_add_inftySignDiag :
    paleyTypeIMatrix F = paleyConfMatrix F + inftySignDiag F := by
  ext p q
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · simp [inftySignDiag]
  · simp [inftySignDiag]
  · simp [inftySignDiag]
  · rename_i x y
    by_cases hxy : x = y
    · subst hxy; simp [inftySignDiag]
    · simp [inftySignDiag, hxy]

private lemma paleyConfMatrix_mul_inftySignDiag_add_of_card_mod_four_eq_three
    (hF : Fintype.card F % 4 = 3) :
    paleyConfMatrix F * inftySignDiag F + inftySignDiag F * (paleyConfMatrix F)ᵀ = 0 := by
  ext p q
  rw [Matrix.add_apply, inftySignDiag, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.zero_apply]
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · simp
  · simp
  · simp
  · rename_i x y
    simp only [paleyConfMatrix_coe_coe, OnePoint.elim_some, mul_one, one_mul]
    rw [show x - y = (-1 : F) * (y - x) by ring, map_mul,
      quadraticChar_neg_one_of_card_mod_four_eq_three hF]
    omega

/-- **Paley's Type I Construction (1933)**: when `Fintype.card F % 4 = 3`,
`FiniteField.paleyTypeIMatrix F` is a Hadamard matrix of order `Fintype.card F + 1`. -/
theorem isHadamard_paleyTypeIMatrix (hF : Fintype.card F % 4 = 3) :
    (paleyTypeIMatrix F).IsHadamard := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card (by omega)
  have hmul : paleyTypeIMatrix F * (paleyTypeIMatrix F)ᴴ =
      (Fintype.card (OnePoint F) : ℤ) • 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, paleyTypeIMatrix_eq_add_inftySignDiag,
      Matrix.transpose_add, inftySignDiag_transpose]
    calc (paleyConfMatrix F + inftySignDiag F) * ((paleyConfMatrix F)ᵀ + inftySignDiag F)
        = paleyConfMatrix F * (paleyConfMatrix F)ᵀ +
            (paleyConfMatrix F * inftySignDiag F + inftySignDiag F * (paleyConfMatrix F)ᵀ) +
            inftySignDiag F * inftySignDiag F := by noncomm_ring
      _ = (Fintype.card F : ℤ) • 1 + 0 + 1 := by
          rw [paleyConfMatrix_mul_transpose hodd,
            paleyConfMatrix_mul_inftySignDiag_add_of_card_mod_four_eq_three hF,
            inftySignDiag_mul_self]
      _ = (Fintype.card (OnePoint F) : ℤ) • 1 := by
          rw [OnePoint.card_onePoint, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_zero]
  have hreg : IsRegular (Fintype.card (OnePoint F) : ℤ) :=
    IsRegular.of_ne_zero (by rw [OnePoint.card_onePoint]; positivity)
  exact Matrix.IsHadamard.of_mul_conjTranspose paleyTypeIMatrix_apply_mem_unitary hmul hreg

/-- **Sharpness of `Fintype.card F % 4 = 3` for Paley Type I**: when `Fintype.card F % 4 = 1`,
`FiniteField.paleyTypeIMatrix F` is not a Hadamard matrix. -/
theorem not_isHadamard_paleyTypeIMatrix_of_card_mod_four_eq_one
    (hF : Fintype.card F % 4 = 1) :
    ¬ (paleyTypeIMatrix F).IsHadamard := by
  intro hHad
  have h01 : ((0 : F) : OnePoint F) ≠ ((1 : F) : OnePoint F) :=
    fun heq ↦ zero_ne_one (OnePoint.coe_eq_coe.mp heq)
  have horth : (paleyTypeIMatrix F * (paleyTypeIMatrix F)ᵀ) (0 : F) (1 : F) = 0 := by
    have h := congr_fun₂ hHad.mul_conjTranspose (0 : F) (1 : F)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply,
      Matrix.one_apply_ne h01, smul_zero] using h
  have hprod : paleyTypeIMatrix F * (paleyTypeIMatrix F)ᵀ =
      ((Fintype.card F : ℤ) • 1 + 1) +
        (paleyConfMatrix F * inftySignDiag F + inftySignDiag F * paleyConfMatrix F) := by
    rw [paleyTypeIMatrix_eq_add_inftySignDiag, Matrix.transpose_add, inftySignDiag_transpose,
      (isSymm_paleyConfMatrix hF).eq]
    calc (paleyConfMatrix F + inftySignDiag F) * (paleyConfMatrix F + inftySignDiag F)
        = (paleyConfMatrix F * paleyConfMatrix F + inftySignDiag F * inftySignDiag F) +
            (paleyConfMatrix F * inftySignDiag F + inftySignDiag F * paleyConfMatrix F) := by
          noncomm_ring
      _ = ((Fintype.card F : ℤ) • 1 + 1) +
            (paleyConfMatrix F * inftySignDiag F + inftySignDiag F * paleyConfMatrix F) := by
          rw [paleyConfMatrix_mul_self hF, inftySignDiag_mul_self]
  rw [hprod] at horth
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h01, smul_zero, add_zero,
    zero_add, inftySignDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, OnePoint.elim_some,
    paleyConfMatrix_coe_coe, sub_zero, map_one, mul_one] at horth
  omega

/-- **Characteristic-`2` obstruction for Paley Type I**: when `ringChar F = 2`,
`FiniteField.paleyTypeIMatrix F` is not a Hadamard matrix (its rows `(0 : F)` and `(1 : F)` are
both identically `1`). -/
theorem not_isHadamard_paleyTypeIMatrix_of_char_two (hF : ringChar F = 2) :
    ¬ (paleyTypeIMatrix F).IsHadamard := by
  intro hHad
  have h01 : ((0 : F) : OnePoint F) ≠ ((1 : F) : OnePoint F) :=
    fun heq ↦ zero_ne_one (OnePoint.coe_eq_coe.mp heq)
  have horth : (paleyTypeIMatrix F * (paleyTypeIMatrix F)ᵀ) (0 : F) (1 : F) = 0 := by
    have h := congr_fun₂ hHad.mul_conjTranspose (0 : F) (1 : F)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply,
      Matrix.one_apply_ne h01, smul_zero] using h
  have hrow : ∀ (a : F) (z : OnePoint F), paleyTypeIMatrix F a z = 1 := by
    intro a z
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      rw [paleyTypeIMatrix_coe_coe]
      by_cases hay : a = y
      · simp [hay]
      · simp only [hay, ↓reduceIte]
        exact quadraticChar_eq_one_of_char_two hF (sub_ne_zero.mpr (Ne.symm hay))
  rw [Matrix.mul_apply] at horth
  simp only [Matrix.transpose_apply, hrow, mul_one, Finset.sum_const, Finset.card_univ,
    OnePoint.card_onePoint, nsmul_eq_mul] at horth
  omega

/-- Exact characterization: `FiniteField.paleyTypeIMatrix F` is Hadamard if and only if
`Fintype.card F % 4 = 3`. -/
@[simp]
theorem isHadamard_paleyTypeIMatrix_iff :
    (paleyTypeIMatrix F).IsHadamard ↔ Fintype.card F % 4 = 3 := by
  refine ⟨fun hHad ↦ ?_, isHadamard_paleyTypeIMatrix⟩
  by_cases hchar : ringChar F = 2
  · exact (not_isHadamard_paleyTypeIMatrix_of_char_two hchar hHad).elim
  · have hodd := FiniteField.odd_card_of_char_ne_two hchar
    have hmod : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exact (not_isHadamard_paleyTypeIMatrix_of_card_mod_four_eq_one h1 hHad).elim
    · exact h3

variable (F) in
private def paleyTypeIIBlock : Bool → Bool → Matrix (OnePoint F) (OnePoint F) ℤ
  | false, false => paleyConfMatrix F + 1
  | false, true => paleyConfMatrix F - 1
  | true, false => paleyConfMatrix F - 1
  | true, true => -(paleyConfMatrix F + 1)

private lemma paleyTypeIIMatrix_eq_block (b₁ b₂ : Bool) (p q : OnePoint F) :
    paleyTypeIIMatrix F (b₁, p) (b₂, q) = paleyTypeIIBlock F b₁ b₂ p q := by
  cases b₁ <;> cases b₂ <;> rfl

/-- When `Fintype.card F % 4 = 1`, `FiniteField.paleyTypeIIMatrix F` is symmetric. -/
theorem isSymm_paleyTypeIIMatrix (hF : Fintype.card F % 4 = 1) :
    (paleyTypeIIMatrix F).IsSymm := by
  have hC := isSymm_paleyConfMatrix hF
  ext ⟨b₁, p⟩ ⟨b₂, q⟩
  have hCp : paleyConfMatrix F q p = paleyConfMatrix F p q := congr_fun₂ hC p q
  cases b₁ <;> cases b₂ <;>
    simp [Matrix.transpose_apply, hCp, Matrix.one_apply, eq_comm]

/-- **Paley's Type II Construction (1933)**: when `Fintype.card F % 4 = 1`,
`FiniteField.paleyTypeIIMatrix F` is a Hadamard matrix of order `2 * (Fintype.card F + 1)`. -/
theorem isHadamard_paleyTypeIIMatrix (hF : Fintype.card F % 4 = 1) :
    (paleyTypeIIMatrix F).IsHadamard := by
  have hsymm := isSymm_paleyTypeIIMatrix hF
  have hmul : paleyTypeIIMatrix F * paleyTypeIIMatrix F =
      (Fintype.card (Bool × OnePoint F) : ℤ) • 1 := by
    ext ⟨b₁, p⟩ ⟨b₂, q⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [paleyTypeIIMatrix_eq_block, ← Matrix.mul_apply, ← Matrix.add_apply]
    have hblock :
        paleyTypeIIBlock F b₁ true * paleyTypeIIBlock F true b₂ +
          paleyTypeIIBlock F b₁ false * paleyTypeIIBlock F false b₂ =
          if b₁ = b₂ then (2 * (Fintype.card F + 1) : ℤ) • 1 else 0 := by
      cases b₁ <;> cases b₂ <;> dsimp only [paleyTypeIIBlock, reduceCtorEq, ite_true, ite_false]
      · calc (paleyConfMatrix F - 1) * (paleyConfMatrix F - 1) +
              (paleyConfMatrix F + 1) * (paleyConfMatrix F + 1)
            = (2 : ℤ) • (paleyConfMatrix F * paleyConfMatrix F + 1) := by noncomm_ring
          _ = (2 : ℤ) • ((Fintype.card F : ℤ) • 1 + 1) := by rw [paleyConfMatrix_mul_self hF]
          _ = (2 * (Fintype.card F + 1) : ℤ) • 1 := by
              rw [mul_add, mul_one, add_smul, smul_add, smul_smul]
      · noncomm_ring
      · noncomm_ring
      · calc -(paleyConfMatrix F + 1) * -(paleyConfMatrix F + 1) +
              (paleyConfMatrix F - 1) * (paleyConfMatrix F - 1)
            = (2 : ℤ) • (paleyConfMatrix F * paleyConfMatrix F + 1) := by noncomm_ring
          _ = (2 : ℤ) • ((Fintype.card F : ℤ) • 1 + 1) := by rw [paleyConfMatrix_mul_self hF]
          _ = (2 * (Fintype.card F + 1) : ℤ) • 1 := by
              rw [mul_add, mul_one, add_smul, smul_add, smul_smul]
    rw [hblock]
    by_cases hb : b₁ = b₂
    · subst hb
      simp [Fintype.card_prod, OnePoint.card_onePoint, Matrix.one_apply]
    · simp [hb]
  refine ⟨paleyTypeIIMatrix_apply_mem_unitary, ?_, ?_⟩ <;>
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm.eq] using hmul

/-- **Sharpness of `Fintype.card F % 4 = 1` for Paley Type II**: when `Fintype.card F % 4 = 3`,
`FiniteField.paleyTypeIIMatrix F` is not a Hadamard matrix. -/
theorem not_isHadamard_paleyTypeIIMatrix_of_card_mod_four_eq_three
    (hF : Fintype.card F % 4 = 3) :
    ¬ (paleyTypeIIMatrix F).IsHadamard := by
  intro hHad
  have hne : (false, ((0 : F) : OnePoint F)) ≠ (true, ((1 : F) : OnePoint F)) := by simp
  have horth :
      (paleyTypeIIMatrix F * (paleyTypeIIMatrix F)ᵀ)
        (false, ((0 : F) : OnePoint F)) (true, ((1 : F) : OnePoint F)) = 0 := by
    have h := congr_fun₂ hHad.mul_conjTranspose
      (false, ((0 : F) : OnePoint F)) (true, ((1 : F) : OnePoint F))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero] using h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib] at horth
  have hpointwise : ∀ r : OnePoint F,
      paleyTypeIIMatrix F (false, ((0 : F) : OnePoint F)) (true, r) *
          (paleyTypeIIMatrix F)ᵀ (true, r) (true, ((1 : F) : OnePoint F)) +
        paleyTypeIIMatrix F (false, ((0 : F) : OnePoint F)) (false, r) *
          (paleyTypeIIMatrix F)ᵀ (false, r) (true, ((1 : F) : OnePoint F)) =
        2 * ((1 : Matrix (OnePoint F) (OnePoint F) ℤ) (0 : F) r * paleyConfMatrix F (1 : F) r) -
          2 * ((1 : Matrix (OnePoint F) (OnePoint F) ℤ) (1 : F) r *
            paleyConfMatrix F (0 : F) r) := by
    intro r
    simp only [Matrix.transpose_apply, paleyTypeIIMatrix_false_false, paleyTypeIIMatrix_true_false,
      paleyTypeIIMatrix_false_true, paleyTypeIIMatrix_true_true, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply]
    ring
  simp_rw [hpointwise, Finset.sum_sub_distrib, ← Finset.mul_sum] at horth
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, paleyConfMatrix_coe_coe, zero_sub, sub_zero, map_one,
    quadraticChar_neg_one_of_card_mod_four_eq_three hF] at horth
  omega

/-- **Characteristic-`2` obstruction for Paley Type II**: when `ringChar F = 2`,
`FiniteField.paleyTypeIIMatrix F` is not a Hadamard matrix. -/
theorem not_isHadamard_paleyTypeIIMatrix_of_char_two (hF : ringChar F = 2) :
    ¬ (paleyTypeIIMatrix F).IsHadamard := by
  intro hHad
  have hne : (false, (∞ : OnePoint F)) ≠ (false, ((0 : F) : OnePoint F)) := by simp
  have horth :
      (paleyTypeIIMatrix F * (paleyTypeIIMatrix F)ᵀ)
        (false, ∞) (false, ((0 : F) : OnePoint F)) = 0 := by
    have h := congr_fun₂ hHad.mul_conjTranspose (false, ∞) (false, ((0 : F) : OnePoint F))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply,
      Matrix.one_apply_ne hne, smul_zero] using h
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib] at horth
  have hpointwise : ∀ r : OnePoint F,
      paleyTypeIIMatrix F (false, ∞) (true, r) *
          (paleyTypeIIMatrix F)ᵀ (true, r) (false, ((0 : F) : OnePoint F)) +
        paleyTypeIIMatrix F (false, ∞) (false, r) *
          (paleyTypeIIMatrix F)ᵀ (false, r) (false, ((0 : F) : OnePoint F)) =
        2 * (paleyConfMatrix F ∞ r * paleyConfMatrix F (0 : F) r +
          (1 : Matrix (OnePoint F) (OnePoint F) ℤ) ∞ r *
            (1 : Matrix (OnePoint F) (OnePoint F) ℤ) (0 : F) r) := by
    intro r
    simp only [Matrix.transpose_apply, paleyTypeIIMatrix_false_false, paleyTypeIIMatrix_false_true,
      Matrix.add_apply, Matrix.sub_apply]
    ring
  simp_rw [hpointwise, ← Finset.mul_sum] at horth
  rw [OnePoint.sum_onePoint] at horth
  have hsumF : ∑ a : F,
      (paleyConfMatrix F ∞ a * paleyConfMatrix F (0 : F) a +
        (1 : Matrix (OnePoint F) (OnePoint F) ℤ) ∞ a *
          (1 : Matrix (OnePoint F) (OnePoint F) ℤ) (0 : F) a) =
      (Fintype.card F : ℤ) - 1 := by
    have hterm : ∀ a : F,
        paleyConfMatrix F ∞ a * paleyConfMatrix F (0 : F) a +
          (1 : Matrix (OnePoint F) (OnePoint F) ℤ) ∞ a *
            (1 : Matrix (OnePoint F) (OnePoint F) ℤ) (0 : F) a =
          1 - if a = 0 then 1 else 0 := by
      intro a
      simp only [paleyConfMatrix_infty_coe, paleyConfMatrix_coe_coe, sub_zero, one_mul,
        Matrix.one_apply_ne (OnePoint.infty_ne_coe a), zero_mul, add_zero]
      by_cases ha : a = 0
      · subst ha; simp
      · simp only [ha, ↓reduceIte, sub_zero]
        exact quadraticChar_eq_one_of_char_two hF ha
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsumF] at horth
  simp only [paleyConfMatrix_infty_infty, zero_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (OnePoint.coe_ne_infty (0 : F)), one_mul, add_zero, zero_add] at horth
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Exact characterization: `FiniteField.paleyTypeIIMatrix F` is Hadamard if and only if
`Fintype.card F % 4 = 1`. -/
@[simp]
theorem isHadamard_paleyTypeIIMatrix_iff :
    (paleyTypeIIMatrix F).IsHadamard ↔ Fintype.card F % 4 = 1 := by
  refine ⟨fun hHad ↦ ?_, isHadamard_paleyTypeIIMatrix⟩
  by_cases hchar : ringChar F = 2
  · exact (not_isHadamard_paleyTypeIIMatrix_of_char_two hchar hHad).elim
  · have hodd := FiniteField.odd_card_of_char_ne_two hchar
    have hmod : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exact h1
    · exact (not_isHadamard_paleyTypeIIMatrix_of_card_mod_four_eq_three h3 hHad).elim

end HadamardTheorems

/-! ### 5. Concrete `[Nontrivial]` Witnesses (Orders 4, 12, and 484) -/

section ConcreteWitnesses

/-- Concrete order-`4` Hadamard witness: `paleyTypeIMatrix (ZMod 3)` is Hadamard. -/
theorem isHadamard_paleyTypeIMatrix_zmod_three :
    (paleyTypeIMatrix (ZMod 3)).IsHadamard :=
  isHadamard_paleyTypeIMatrix (by simp)

/-- Concrete sharpness witness on `ZMod 5` (`5 % 4 = 1`): `paleyTypeIMatrix (ZMod 5)` is not
Hadamard. -/
theorem not_isHadamard_paleyTypeIMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ (paleyTypeIMatrix (ZMod 5)).IsHadamard := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact not_isHadamard_paleyTypeIMatrix_of_card_mod_four_eq_one (by simp)

/-- Concrete order-`12` Hadamard witness: `paleyTypeIIMatrix (ZMod 5)` is Hadamard. -/
theorem isHadamard_paleyTypeIIMatrix_zmod_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (paleyTypeIIMatrix (ZMod 5)).IsHadamard := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact isHadamard_paleyTypeIIMatrix (by simp)

private lemma prime_241 : Nat.Prime 241 := by
  by_contra hnp
  have hsq : Nat.minFac 241 ^ 2 < 16 ^ 2 :=
    Nat.lt_of_le_of_lt (Nat.minFac_sq_le_self (by decide) hnp) (by decide)
  exact (by decide : ∀ d < 16, 2 ≤ d → ¬ d ∣ 241) (Nat.minFac 241)
    ((Nat.pow_lt_pow_iff_left (by decide)).mp hsq)
    (Nat.minFac_prime (by decide)).two_le (Nat.minFac_dvd 241)

/-- Concrete order-`484` (`2 * (241 + 1)`) Hadamard witness: `paleyTypeIIMatrix (ZMod 241)` is
Hadamard. -/
theorem isHadamard_paleyTypeIIMatrix_zmod_241 :
    have : Fact (Nat.Prime 241) :=
      ⟨not_not.mp fun hnp ↦
        (by decide : ∀ d < 16, 2 ≤ d → ¬ d ∣ 241) (Nat.minFac 241)
          ((Nat.pow_lt_pow_iff_left (by decide)).mp
            (Nat.lt_of_le_of_lt (Nat.minFac_sq_le_self (by decide) hnp) (by decide)))
          (Nat.minFac_prime (by decide)).two_le (Nat.minFac_dvd 241)⟩
    (paleyTypeIIMatrix (ZMod 241)).IsHadamard := by
  have : Fact (Nat.Prime 241) := ⟨prime_241⟩
  exact isHadamard_paleyTypeIIMatrix (by simp)

/-- Existence of an integer Hadamard matrix of order `484` (`Fin 484`), constructed by reindexing
`paleyTypeIIMatrix (ZMod 241)`. -/
theorem exists_isHadamard_fin_484 :
    ∃ H : Matrix (Fin 484) (Fin 484) ℤ, H.IsHadamard := by
  have : Fact (Nat.Prime 241) := ⟨prime_241⟩
  have hcard : Fintype.card (Bool × OnePoint (ZMod 241)) = Fintype.card (Fin 484) := by
    simp
  let e : Bool × OnePoint (ZMod 241) ≃ Fin 484 := Fintype.equivOfCardEq hcard
  exact ⟨Matrix.reindex e e (paleyTypeIIMatrix (ZMod 241)),
    (isHadamard_paleyTypeIIMatrix (F := ZMod 241) (by simp)).reindex e e⟩

/-- Existence of an integer Hadamard matrix indexed by `Fin 22 × Fin 22` (order `22 ^ 2 = 484`). -/
theorem exists_isHadamard_prod_fin_22 :
    ∃ H : Matrix (Fin 22 × Fin 22) (Fin 22 × Fin 22) ℤ, H.IsHadamard := by
  obtain ⟨H, hH⟩ := exists_isHadamard_fin_484
  have hcard : Fintype.card (Fin 484) = Fintype.card (Fin 22 × Fin 22) := by
    simp
  let e : Fin 484 ≃ Fin 22 × Fin 22 := Fintype.equivOfCardEq hcard
  exact ⟨Matrix.reindex e e H, hH.reindex e e⟩

end ConcreteWitnesses

end FiniteField

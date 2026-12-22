module

public import PaperLib.KnotTheory.Tangle.RationalTangle.Slope
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Farey Recursion, Matrix Continued Fractions, and Universal $\mathrm{SL}_2$ Trace Polynomials

Farey pairs and integer Farey sums on $\mathbb{P}^1(\mathbb{Q})$ (`WithTop ℚ`), matrix continued
fractions with Farey truncation identities, the Euclidean Christoffel matrix product in
$\mathrm{SL}_2(S)$, $\mathrm{SL}_2$ trace functions satisfying the Farey recursion, existence and
uniqueness of Farey-recursive functions over any commutative ring, and the parity factorization
$T_\alpha(w, z) = \mathrm{factor}(\alpha) \cdot T^0_\alpha(w^2, z^2)$ over $\mathbb{Z}[w, z]$.

## Main declarations

- `fareyDet`, `IsFareyPair`, `fareySumZ`, `isFareyPair_iff_abs_fareyDet`,
  `isFareyPair_fareySumZ_right`, `cfMat`, `cfProd`, `cfRawVec`, `cfRawNum`, `cfRawDen`, `cfSlope`,
  `cfSign`, `det_cfProd`, `gcd_cfRawNum_cfRawDen`, `isFareyPair_cfSlope_append_singleton`,
  `cfSlope_append_two`, `cfSlope_singleton_eq_fareySumZ`
- `euclidMat`, `euclidMat_add_of_det_one`, `euclidMat_one_right`, `euclidMat_one_left`,
  `trace_mul_sq`, `sl2FareyTrace`, `IsFareyRecursive`, `isFareyRecursive_sl2FareyTrace`,
  `IsFareyRecursive.fareySumZ_add_two`, `IsFareyRecursive.fareySumZ_sub_two`,
  `IsFareyRecursive.eq_of_values`, `fareyEval`, `isFareyRecursive_fareyEval`, `map_fareyEval`
- `fareyT`, `fareyFactor`, `fareyT0Poly`, `fareyT0`, `exists_fareyT0Poly`,
  `fareyT_eq_fareyFactor_mul_fareyT0`, `fareyT0_mem_adjoin_sq`, `aeval_fareyT_eq_fareyEval`

## Source correspondence & errata

(
 ). Errata: None.
-/

namespace KnotTheory.Farey
open PaperLib.KnotTheory
open scoped MatrixGroups

private lemma gcd_of_det_one {a b c d : ℤ} (h : (a * d - b * c).natAbs = 1) : Int.gcd a b = 1 :=
  Nat.eq_one_of_dvd_one <| by
    simpa [h] using Int.natAbs_dvd_natAbs.mpr (dvd_sub
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) d)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) c))

private lemma slopeNum_slopeDen_of_coprime {p q : ℤ} (h : Int.gcd p q = 1) :
    (slopeNum (homogeneousSlope p q) = p ∧ (slopeDen (homogeneousSlope p q) : ℤ) = q) ∨
      (slopeNum (homogeneousSlope p q) = -p ∧ (slopeDen (homogeneousSlope p q) : ℤ) = -q) :=
  (homogeneousSlope_eq_iff (gcd_slopeNum_slopeDen _) h).mp (homogeneousSlope_slopeNum_slopeDen _)

private lemma gcd_triple_of_det {u v : ℤ × ℤ} (h : (u.1 * v.2 - u.2 * v.1).natAbs = 1) :
    Int.gcd u.1 u.2 = 1 ∧ Int.gcd v.1 v.2 = 1 ∧
      Int.gcd (v.1 + u.1) (v.2 + u.2) = 1 ∧ Int.gcd (v.1 + 2 * u.1) (v.2 + 2 * u.2) = 1 :=
  ⟨gcd_of_det_one (c := v.1) (d := v.2) h,
    gcd_of_det_one (c := u.1) (d := u.2) (by rw [← Int.natAbs_neg]; convert h using 2; ring),
    gcd_of_det_one (c := u.1) (d := u.2) (by rw [← Int.natAbs_neg]; convert h using 2; ring),
    gcd_of_det_one (c := u.1) (d := u.2) (by rw [← Int.natAbs_neg]; convert h using 2; ring)⟩

@[expose] public section
section FareyPairs

/-- Signed Farey determinant $N(\alpha) D(\beta) - N(\beta) D(\alpha)$ on
$\mathbb{P}^1(\mathbb{Q})$. -/
def fareyDet (α β : WithTop ℚ) : ℤ :=
  slopeNum α * (slopeDen β : ℤ) - slopeNum β * (slopeDen α : ℤ)

lemma fareyDet_def (α β : WithTop ℚ) :
    fareyDet α β = slopeNum α * (slopeDen β : ℤ) - slopeNum β * (slopeDen α : ℤ) := rfl

@[simp, grind =] lemma fareyDet_self (α : WithTop ℚ) : fareyDet α α = 0 := by
  rw [fareyDet_def]; ring

lemma fareyDet_comm (α β : WithTop ℚ) : fareyDet α β = -fareyDet β α := by
  rw [fareyDet_def, fareyDet_def]; ring

lemma slopeDist_eq_natAbs_fareyDet (α β : WithTop ℚ) :
    slopeDist α β = (fareyDet α β).natAbs := rfl

/-- Two projective rational slopes form a Farey pair when their slope distance is $1$. -/
def IsFareyPair (α β : WithTop ℚ) : Prop := slopeDist α β = 1

lemma isFareyPair_def (α β : WithTop ℚ) : IsFareyPair α β = (slopeDist α β = 1) := rfl

@[simp, grind =] lemma isFareyPair_iff (α β : WithTop ℚ) :
    IsFareyPair α β ↔ slopeDist α β = 1 := Iff.rfl

/-- A pair of slopes is a Farey pair iff its signed Farey determinant has absolute value $1$. -/
theorem isFareyPair_iff_abs_fareyDet (α β : WithTop ℚ) : IsFareyPair α β ↔ |fareyDet α β| = 1 := by
  rw [isFareyPair_iff, slopeDist_eq_natAbs_fareyDet, abs_eq zero_le_one, Int.natAbs_eq_iff]; rfl

/-- Symmetry of the Farey pair relation. -/
theorem IsFareyPair.symm {α β : WithTop ℚ} (h : IsFareyPair α β) : IsFareyPair β α := by
  rwa [isFareyPair_iff, slopeDist_comm]

theorem isFareyPair_comm (α β : WithTop ℚ) : IsFareyPair α β ↔ IsFareyPair β α := ⟨.symm, .symm⟩

/-- Concrete positive witness: $(\infty, 0)$ is a Farey pair. -/
theorem isFareyPair_top_zero : IsFareyPair ⊤ 0 := by simp [isFareyPair_iff]

/-- Concrete negative witness: no slope forms a Farey pair with itself. -/
theorem not_isFareyPair_self (α : WithTop ℚ) : ¬ IsFareyPair α α := by simp

/-- Concrete negative witness: $0$ and $2$ do not form a Farey pair. -/
theorem not_isFareyPair_zero_two : ¬ IsFareyPair 0 ((2 : ℚ) : WithTop ℚ) := by
  rw [isFareyPair_iff, slopeDist_def, slopeNum_zero, slopeDen_zero, slopeNum_coe, slopeDen_coe]
  norm_num

/-- Integer-weighted Farey sum $\mathfrak{h}(N(\alpha) + k N(\beta), D(\alpha) + k D(\beta))$. -/
def fareySumZ (k : ℤ) (α β : WithTop ℚ) : WithTop ℚ :=
  homogeneousSlope (slopeNum α + k * slopeNum β) ((slopeDen α : ℤ) + k * (slopeDen β : ℤ))

lemma fareySumZ_def (k : ℤ) (α β : WithTop ℚ) : fareySumZ k α β =
    homogeneousSlope (slopeNum α + k * slopeNum β) ((slopeDen α : ℤ) + k * (slopeDen β : ℤ)) := rfl

@[simp, grind =] theorem fareySumZ_zero (α β : WithTop ℚ) : fareySumZ 0 α β = α := by
  simp [fareySumZ_def]

/-- Adding any integer multiple of $\beta$ to $\alpha$ preserves `IsFareyPair _ β`. -/
theorem isFareyPair_fareySumZ_right {α β : WithTop ℚ} (h : IsFareyPair α β) (k : ℤ) :
    IsFareyPair (fareySumZ k α β) β := by
  have hdet : ((slopeNum α + k * slopeNum β) * (slopeDen β : ℤ) -
      ((slopeDen α : ℤ) + k * (slopeDen β : ℤ)) * slopeNum β).natAbs = 1 := by
    have h' : (fareyDet α β).natAbs = 1 := h; convert h' using 2; rw [fareyDet_def]; ring
  rw [isFareyPair_iff, fareySumZ_def]
  conv_lhs => arg 2; rw [← homogeneousSlope_slopeNum_slopeDen β]
  rw [slopeDist_homogeneousSlope (gcd_of_det_one hdet) (gcd_slopeNum_slopeDen β)]
  convert hdet using 2; ring
end FareyPairs

section ContinuedFractions

/-- Elementary continued-fraction step matrix $\begin{pmatrix} 0 & 1 \\ 1 & a \end{pmatrix}$. -/
def cfMat (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, a]]

lemma cfMat_def (a : ℤ) : cfMat a = Matrix.of ![![0, 1], ![1, a]] := rfl

/-- Product of elementary continued-fraction step matrices along a list of integer quotients. -/
def cfProd : List ℤ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | a :: L => cfMat a * cfProd L

@[simp, grind =] lemma cfProd_nil : cfProd [] = 1 := rfl

@[simp, grind =] lemma cfProd_cons (a : ℤ) (L : List ℤ) :
    cfProd (a :: L) = cfMat a * cfProd L := rfl

@[simp, grind =] theorem cfProd_append (L₁ L₂ : List ℤ) :
    cfProd (L₁ ++ L₂) = cfProd L₁ * cfProd L₂ := by
  induction L₁ with | nil => simp | cons a L ih => simp [ih, Matrix.mul_assoc]

/-- Determinant of a continued-fraction matrix product. -/
theorem det_cfProd (L : List ℤ) : (cfProd L).det = (-1 : ℤ) ^ L.length := by
  induction L with | nil => simp | cons a L ih =>
    rw [cfProd_cons, Matrix.det_mul, show (cfMat a).det = -1 by simp [cfMat, Matrix.det_fin_two],
      ih, List.length_cons, pow_succ']

/-- Raw homogeneous coordinate vector obtained by applying `cfProd L` to $(0, 1)^{\mathsf{T}}$. -/
def cfRawVec (L : List ℤ) : Fin 2 → ℤ := (cfProd L).mulVec ![0, 1]

lemma cfRawVec_def (L : List ℤ) : cfRawVec L = (cfProd L).mulVec ![0, 1] := rfl

/-- Raw continued-fraction numerator (top entry of `cfRawVec L`). -/
def cfRawNum (L : List ℤ) : ℤ := cfRawVec L 0

lemma cfRawNum_def (L : List ℤ) : cfRawNum L = cfRawVec L 0 := rfl

/-- Raw continued-fraction denominator (bottom entry of `cfRawVec L`). -/
def cfRawDen (L : List ℤ) : ℤ := cfRawVec L 1

lemma cfRawDen_def (L : List ℤ) : cfRawDen L = cfRawVec L 1 := rfl

private lemma cfRawNum_eq_entry (L : List ℤ) : cfRawNum L = cfProd L 0 1 := by
  simp [cfRawNum_def, cfRawVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cfRawDen_eq_entry (L : List ℤ) : cfRawDen L = cfProd L 1 1 := by
  simp [cfRawDen_def, cfRawVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Raw numerator and denominator of any matrix continued fraction are coprime. -/
theorem gcd_cfRawNum_cfRawDen (L : List ℤ) : Int.gcd (cfRawNum L) (cfRawDen L) = 1 := by
  rw [cfRawNum_eq_entry, cfRawDen_eq_entry]
  refine gcd_of_det_one (c := cfProd L 0 0) (d := cfProd L 1 0) ?_
  rw [show cfProd L 0 1 * cfProd L 1 0 - cfProd L 1 1 * cfProd L 0 0 = -(cfProd L).det by
    rw [Matrix.det_fin_two]; ring, Int.natAbs_neg, det_cfProd, Int.natAbs_pow]; simp

/-- Projective rational slope defined by a list of integer continued-fraction quotients. -/
def cfSlope (L : List ℤ) : WithTop ℚ := homogeneousSlope (cfRawNum L) (cfRawDen L)

lemma cfSlope_def (L : List ℤ) : cfSlope L = homogeneousSlope (cfRawNum L) (cfRawDen L) := rfl

/-- Sign normalizing `(cfRawNum L, cfRawDen L)` to canonical slope coordinates. -/
def cfSign (L : List ℤ) : ℤ :=
  if cfRawDen L < 0 ∨ (cfRawDen L = 0 ∧ cfRawNum L < 0) then -1 else 1

lemma cfSign_def (L : List ℤ) :
    cfSign L = if cfRawDen L < 0 ∨ (cfRawDen L = 0 ∧ cfRawNum L < 0) then -1 else 1 := rfl

theorem cfSign_eq_one_or_neg_one (L : List ℤ) : cfSign L = 1 ∨ cfSign L = -1 := by
  rw [cfSign_def]; split_ifs <;> simp

private lemma cfSign_mul_pair (L : List ℤ) :
    cfSign L * cfRawNum L = slopeNum (cfSlope L) ∧
      cfSign L * cfRawDen L = (slopeDen (cfSlope L) : ℤ) := by
  have hden0 : (0 : ℤ) ≤ (slopeDen (cfSlope L) : ℤ) := Int.natCast_nonneg _
  rw [cfSlope_def] at hden0 ⊢
  have htop : cfRawDen L = 0 → slopeNum (homogeneousSlope (cfRawNum L) (cfRawDen L)) = 1 :=
    fun h ↦ by simp [h]
  rcases slopeNum_slopeDen_of_coprime (gcd_cfRawNum_cfRawDen L) with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · rw [hd] at hden0; rw [hn, hd]
    by_cases hneg : cfRawDen L < 0 ∨ (cfRawDen L = 0 ∧ cfRawNum L < 0)
    · rcases hneg with _ | ⟨hd0, _⟩
      · omega
      · have := htop hd0; omega
    · simp [cfSign_def, hneg]
  · rw [hd] at hden0; rw [hn, hd]
    by_cases hneg : cfRawDen L < 0 ∨ (cfRawDen L = 0 ∧ cfRawNum L < 0)
    · simp [cfSign_def, hneg]
    · push Not at hneg; have hd0 : cfRawDen L = 0 := (by omega)
      have := htop hd0; have := hneg.2 hd0; omega

/-- Multiplying the raw numerator by `cfSign L` yields the canonical numerator of `cfSlope L`. -/
theorem cfSign_mul_cfRawNum (L : List ℤ) : cfSign L * cfRawNum L = slopeNum (cfSlope L) :=
  (cfSign_mul_pair L).1

/-- Multiplying the raw denominator by `cfSign L` yields the canonical denominator. -/
theorem cfSign_mul_cfRawDen (L : List ℤ) : cfSign L * cfRawDen L = (slopeDen (cfSlope L) : ℤ) :=
  (cfSign_mul_pair L).2

@[simp, grind =] theorem cfSlope_nil : cfSlope [] = 0 := by
  rw [cfSlope_def, cfRawNum_eq_entry, cfRawDen_eq_entry, cfProd_nil]; simp

theorem cfSlope_singleton (a : ℤ) : cfSlope [a] = homogeneousSlope 1 a := by
  rw [cfSlope_def, cfRawNum_eq_entry, cfRawDen_eq_entry, cfProd_cons, cfProd_nil, Matrix.mul_one]
  simp [cfMat]

private lemma cfProd_append_singleton_col0 (L : List ℤ) (a : ℤ) :
    cfProd (L ++ [a]) 0 0 = cfRawNum L ∧ cfProd (L ++ [a]) 1 0 = cfRawDen L := by
  rw [cfProd_append, cfProd_cons, cfProd_nil, Matrix.mul_one, cfRawNum_eq_entry, cfRawDen_eq_entry]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cfMat]

/-- Consecutive continued-fraction truncations `cfSlope L` and `cfSlope (L ++ [a])` form a
Farey pair. -/
theorem isFareyPair_cfSlope_append_singleton (L : List ℤ) (a : ℤ) :
    IsFareyPair (cfSlope L) (cfSlope (L ++ [a])) := by
  rw [isFareyPair_iff, cfSlope_def, cfSlope_def,
    slopeDist_homogeneousSlope (gcd_cfRawNum_cfRawDen L) (gcd_cfRawNum_cfRawDen (L ++ [a]))]
  have hcol := cfProd_append_singleton_col0 L a
  rw [← hcol.1, ← hcol.2, cfRawNum_eq_entry, cfRawDen_eq_entry, ← Matrix.det_fin_two,
    det_cfProd, Int.natAbs_pow]; simp

/-- Two-step continued-fraction truncation equals a signed integer Farey sum of the previous two
truncations. -/
theorem cfSlope_append_two (L : List ℤ) (a b : ℤ) :
    cfSlope (L ++ [a, b]) =
      fareySumZ (cfSign L * cfSign (L ++ [a]) * b) (cfSlope L) (cfSlope (L ++ [a])) := by
  have hcol := cfProd_append_singleton_col0 L a
  have hraw : cfRawNum (L ++ [a, b]) = cfRawNum L + b * cfRawNum (L ++ [a]) ∧
      cfRawDen (L ++ [a, b]) = cfRawDen L + b * cfRawDen (L ++ [a]) := by
    rw [cfRawNum_eq_entry, cfRawDen_eq_entry, cfRawNum_eq_entry (L ++ [a]),
      cfRawDen_eq_entry (L ++ [a]), show L ++ [a, b] = (L ++ [a]) ++ [b] by simp, cfProd_append,
      cfProd_cons, cfProd_nil, Matrix.mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cfMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hcol.1, hcol.2]
    exact ⟨by ring, by ring⟩
  have hsq : cfSign (L ++ [a]) * cfSign (L ++ [a]) = 1 := by
    rcases cfSign_eq_one_or_neg_one (L ++ [a]) with h | h <;> simp [h]
  rw [cfSlope_def, fareySumZ_def, ← cfSign_mul_cfRawNum L, ← cfSign_mul_cfRawNum (L ++ [a]),
    ← cfSign_mul_cfRawDen L, ← cfSign_mul_cfRawDen (L ++ [a]),
    show cfSign L * cfRawNum L + cfSign L * cfSign (L ++ [a]) * b *
        (cfSign (L ++ [a]) * cfRawNum (L ++ [a])) = cfSign L * cfRawNum (L ++ [a, b]) by
      rw [hraw.1]; linear_combination b * cfSign L * cfRawNum (L ++ [a]) * hsq,
    show cfSign L * cfRawDen L + cfSign L * cfSign (L ++ [a]) * b *
        (cfSign (L ++ [a]) * cfRawDen (L ++ [a])) = cfSign L * cfRawDen (L ++ [a, b]) by
      rw [hraw.2]; linear_combination b * cfSign L * cfRawDen (L ++ [a]) * hsq]
  rcases cfSign_eq_one_or_neg_one L with h | h <;> simp [h]

/-- A singleton continued fraction equals the integer Farey sum of $\infty$ and $0$. -/
theorem cfSlope_singleton_eq_fareySumZ (a : ℤ) : cfSlope [a] = fareySumZ a ⊤ 0 := by
  rw [cfSlope_singleton, fareySumZ_def]; simp

end ContinuedFractions

section EuclidMat
variable {S : Type*} [CommRing S]

/-- Euclidean / Christoffel matrix product in $\mathrm{SL}_2(S)$ indexed by $(q, p) \in
\mathbb{N}^2$. -/
def euclidMat (U V : SL(2, S)) (q p : ℕ) : SL(2, S) :=
  if q = 0 then V else if p = 0 then U
  else if p ≤ q then euclidMat U (U * V) (q - p) p else euclidMat (U * V) V q (p - q)
termination_by q + p

@[simp, grind =] theorem euclidMat_zero_left (U V : SL(2, S)) (p : ℕ) :
    euclidMat U V 0 p = V := by rw [euclidMat]; simp

theorem euclidMat_zero_right (U V : SL(2, S)) {q : ℕ} (hq : q ≠ 0) :
    euclidMat U V q 0 = U := by rw [euclidMat]; simp [hq]

@[simp, grind =] theorem euclidMat_one_one (U V : SL(2, S)) :
    euclidMat U V 1 1 = U * V := by rw [euclidMat]; simp

private lemma euclidMat_step_le (U V : SL(2, S)) {q p : ℕ} (hq : q ≠ 0) (hle : p ≤ q) :
    euclidMat U V q p = euclidMat U (U * V) (q - p) p := by
  by_cases hp : p = 0
  · subst hp; rw [euclidMat_zero_right U V hq, Nat.sub_zero, euclidMat_zero_right U (U * V) hq]
  · conv_lhs => rw [euclidMat]; simp [hq, hp, hle]

private lemma euclidMat_step_lt (U V : SL(2, S)) {q p : ℕ} (hlt : q < p) :
    euclidMat U V q p = euclidMat (U * V) V q (p - q) := by
  by_cases hq : q = 0; · subst hq; simp
  · conv_lhs => rw [euclidMat]; simp [hq, show p ≠ 0 by omega, show ¬ p ≤ q by omega]

private lemma euclidMat_add_of_det_one_aux :
    ∀ n : ℕ, ∀ (U V : SL(2, S)) {q₁ p₁ q₂ p₂ : ℕ},
      q₁ + q₂ + (p₁ + p₂) = n → (q₂ : ℤ) * p₁ - (q₁ : ℤ) * p₂ = 1 →
      euclidMat U V (q₁ + q₂) (p₁ + p₂) = euclidMat U V q₂ p₂ * euclidMat U V q₁ p₁ := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U V q₁ p₁ q₂ p₂ hsum hdet
    have hnn : (0 : ℤ) ≤ (q₁ : ℤ) * p₂ := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hq₂_pos : 0 < q₂ := by
      by_contra h; obtain rfl : q₂ = 0 := (by omega); simp at hdet; linarith
    have hp₁_pos : 0 < p₁ := by
      by_contra h; obtain rfl : p₁ = 0 := (by omega); simp at hdet; linarith
    have h11 : ∀ {x y : ℕ}, (x : ℤ) * y = 1 → x = 1 ∧ y = 1 :=
      fun h ↦ mul_eq_one.mp (by exact_mod_cast h)
    by_cases hbase : q₁ = 0 ∧ p₂ = 0
    · rcases hbase with ⟨rfl, rfl⟩; rcases h11 (by simpa using hdet) with ⟨rfl, rfl⟩
      simp [euclidMat_zero_right]
    · by_cases hle : p₁ + p₂ ≤ q₁ + q₂
      · have hp₁_le : p₁ ≤ q₁ := by
          by_contra; by_cases hq₁0 : q₁ = 0
          · subst hq₁0; rcases h11 (by simpa using hdet) with ⟨rfl, rfl⟩
            exact hbase ⟨rfl, by omega⟩
          · nlinarith [show (q₁ : ℤ) + 1 ≤ p₁ by omega, show (p₂ : ℤ) + 1 ≤ q₂ by omega,
              show (1 : ℤ) ≤ q₁ by omega]
        have hp₂_le : p₂ ≤ q₂ := by
          by_contra; nlinarith [show (q₂ : ℤ) + 1 ≤ p₂ by omega, show (p₁ : ℤ) + 1 ≤ q₁ by omega]
        rw [euclidMat_step_le U V (by omega) hle,
          show q₁ + q₂ - (p₁ + p₂) = (q₁ - p₁) + (q₂ - p₂) by omega,
          euclidMat_step_le U V (by omega) hp₁_le, euclidMat_step_le U V hq₂_pos.ne' hp₂_le]
        refine ih (q₁ - p₁ + (q₂ - p₂) + (p₁ + p₂)) (by omega) U (U * V) rfl ?_
        rw [Nat.cast_sub hp₂_le, Nat.cast_sub hp₁_le]; linear_combination hdet
      · have hq₁_le : q₁ ≤ p₁ := by
          by_contra; nlinarith [show (p₁ : ℤ) + 1 ≤ q₁ by omega, show (q₂ : ℤ) + 2 ≤ p₂ by omega]
        have hq₂_le : q₂ ≤ p₂ := by
          by_contra; nlinarith [show (p₂ : ℤ) + 1 ≤ q₂ by omega, show (q₁ : ℤ) + 2 ≤ p₁ by omega]
        have hq₁_lt : q₁ < p₁ := by
          by_contra hge; obtain rfl : q₁ = p₁ := by omega
          nlinarith [show (q₁ : ℤ) * ((q₂ : ℤ) - p₂) = 1 by linear_combination hdet,
            show (q₂ : ℤ) - p₂ ≤ 0 by omega]
        have hfac2 : euclidMat U V q₂ p₂ = euclidMat (U * V) V q₂ (p₂ - q₂) := by
          by_cases hq₂eq : q₂ = p₂
          · subst hq₂eq
            obtain rfl : q₂ = 1 := by
              have : (q₂ : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
                ⟨(p₁ : ℤ) - q₁, by linear_combination -hdet⟩
              omega
            rw [euclidMat_one_one, Nat.sub_self, euclidMat_zero_right (U * V) V one_ne_zero]
          · exact euclidMat_step_lt U V (by omega)
        rw [euclidMat_step_lt U V (by omega),
          show p₁ + p₂ - (q₁ + q₂) = (p₁ - q₁) + (p₂ - q₂) by omega,
          euclidMat_step_lt U V hq₁_lt, hfac2]
        refine ih (q₁ + q₂ + (p₁ - q₁ + (p₂ - q₂))) (by omega) (U * V) V rfl ?_
        rw [Nat.cast_sub hq₁_le, Nat.cast_sub hq₂_le]; linear_combination hdet

/-- Christoffel multiplicativity of `euclidMat` on unimodular Farey pairs in the first quadrant. -/
theorem euclidMat_add_of_det_one (U V : SL(2, S)) {q₁ p₁ q₂ p₂ : ℕ}
    (hdet : (q₂ : ℤ) * p₁ - (q₁ : ℤ) * p₂ = 1) :
    euclidMat U V (q₁ + q₂) (p₁ + p₂) = euclidMat U V q₂ p₂ * euclidMat U V q₁ p₁ :=
  euclidMat_add_of_det_one_aux (q₁ + q₂ + (p₁ + p₂)) U V rfl hdet

/-- Evaluation of `euclidMat` along the horizontal line $p = 1$. -/
theorem euclidMat_one_right (U V : SL(2, S)) (q : ℕ) : euclidMat U V q 1 = U ^ q * V := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := euclidMat_add_of_det_one U V (q₁ := q) (p₁ := 1) (q₂ := 1) (p₂ := 0) (by simp)
    rw [add_zero, euclidMat_zero_right U V one_ne_zero, ih] at h; rw [h, pow_succ', mul_assoc]

/-- Evaluation of `euclidMat` along the vertical line $q = 1$. -/
theorem euclidMat_one_left (U V : SL(2, S)) (p : ℕ) : euclidMat U V 1 p = U * V ^ p := by
  induction p with
  | zero => simp [euclidMat_zero_right]
  | succ p ih =>
    have h := euclidMat_add_of_det_one U V (q₁ := 0) (p₁ := 1) (q₂ := 1) (p₂ := p) (by simp)
    rw [zero_add, add_comm 1 p, euclidMat_zero_left, ih] at h; rw [h, pow_succ, mul_assoc]

/-- Cayley–Hamilton trace identity for $\mathrm{SL}_2(S)$:
$\mathrm{tr}(Y X^2) = -\mathrm{tr}(Y) + \mathrm{tr}(X)\,\mathrm{tr}(Y X)$. -/
theorem trace_mul_sq (X Y : SL(2, S)) :
    ((Y : Matrix (Fin 2) (Fin 2) S) * (X : Matrix (Fin 2) (Fin 2) S) ^ 2).trace =
      -(Y : Matrix (Fin 2) (Fin 2) S).trace +
        (X : Matrix (Fin 2) (Fin 2) S).trace *
          ((Y : Matrix (Fin 2) (Fin 2) S) * (X : Matrix (Fin 2) (Fin 2) S)).trace := by
  have hsq : (X : Matrix (Fin 2) (Fin 2) S) ^ 2 + 1 =
      (X : Matrix (Fin 2) (Fin 2) S).trace • (X : Matrix (Fin 2) (Fin 2) S) := by
    have hdet : (X : Matrix (Fin 2) (Fin 2) S).det = 1 := X.det_coe
    rw [Matrix.det_fin_two] at hdet; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag,
        pow_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eta,
        Fin.mk_one, zero_ne_one, one_ne_zero, smul_eq_mul] <;>
      first | linear_combination -hdet | ring
  have h := congrArg (fun M ↦ ((Y : Matrix (Fin 2) (Fin 2) S) * M).trace) hsq
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul] at h
  linear_combination h

private lemma trace_inv_sl2 (X : SL(2, S)) :
    ((X⁻¹ : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace = (X : Matrix (Fin 2) (Fin 2) S).trace := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.adjugate_fin_two, add_comm]

/-- Trace function on $\mathbb{Q} \cup \{\infty\}$ associated with $U, V \in \mathrm{SL}_2(S)$. -/
def sl2FareyTrace (U V : SL(2, S)) (α : WithTop ℚ) : S :=
  match α with
  | ⊤ => (U : Matrix (Fin 2) (Fin 2) S).trace
  | (r : ℚ) =>
    if 0 ≤ r.num then (euclidMat U V r.num.toNat r.den : Matrix (Fin 2) (Fin 2) S).trace
    else (euclidMat U⁻¹ V (-r.num).toNat r.den : Matrix (Fin 2) (Fin 2) S).trace

lemma sl2FareyTrace_def (U V : SL(2, S)) (α : WithTop ℚ) :
    sl2FareyTrace U V α = match α with
      | ⊤ => (U : Matrix (Fin 2) (Fin 2) S).trace
      | (r : ℚ) =>
        if 0 ≤ r.num then (euclidMat U V r.num.toNat r.den : Matrix (Fin 2) (Fin 2) S).trace
        else (euclidMat U⁻¹ V (-r.num).toNat r.den : Matrix (Fin 2) (Fin 2) S).trace := rfl

@[simp, grind =] theorem sl2FareyTrace_top (U V : SL(2, S)) :
    sl2FareyTrace U V ⊤ = (U : Matrix (Fin 2) (Fin 2) S).trace := rfl

@[simp, grind =] theorem sl2FareyTrace_zero (U V : SL(2, S)) :
    sl2FareyTrace U V 0 = (V : Matrix (Fin 2) (Fin 2) S).trace := by
  change sl2FareyTrace U V ((0 : ℚ) : WithTop ℚ) = _; simp [sl2FareyTrace_def]

@[simp, grind =] theorem sl2FareyTrace_one (U V : SL(2, S)) :
    sl2FareyTrace U V 1 = ((U * V : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace := by
  change sl2FareyTrace U V ((1 : ℚ) : WithTop ℚ) = _; simp [sl2FareyTrace_def]

private lemma sl2FareyTrace_neg_num (U V : SL(2, S)) (a b : ℤ) :
    sl2FareyTrace U⁻¹ V (homogeneousSlope (-a) b) = sl2FareyTrace U V (homogeneousSlope a b) := by
  have hsn : ∀ α, sl2FareyTrace U V (slopeNeg α) = sl2FareyTrace U⁻¹ V α := fun α ↦ by
    induction α using WithTop.recTopCoe with
    | top => rw [slopeNeg_top, sl2FareyTrace_top, sl2FareyTrace_top, trace_inv_sl2]
    | coe r =>
      rw [slopeNeg_coe, sl2FareyTrace_def, sl2FareyTrace_def]
      simp only [Rat.neg_num, Rat.neg_den, neg_neg, inv_inv]
      by_cases h0 : r.num = 0; · simp [h0]
      · split_ifs <;> first | rfl | omega
  rw [← hsn]; congr 1
  by_cases hb : b = 0; · simp [hb]
  · rw [homogeneousSlope_of_ne_zero hb, homogeneousSlope_of_ne_zero hb, slopeNeg_coe]
    congr 1; simp [neg_div]

private lemma sl2FareyTrace_homogeneousSlope_nat (U V : SL(2, S)) {q p : ℕ}
    (hcop : Int.gcd (q : ℤ) (p : ℤ) = 1) :
    sl2FareyTrace U V (homogeneousSlope q p) =
      (euclidMat U V q p : Matrix (Fin 2) (Fin 2) S).trace := by
  by_cases hp : p = 0
  · subst hp; obtain rfl : q = 1 := by simpa using hcop
    simp [euclidMat_zero_right]
  · have hq : homogeneousSlope (q : ℤ) (p : ℤ) = (((q : ℚ) / p : ℚ) : WithTop ℚ) := by
      rw [homogeneousSlope_of_ne_zero (Int.natCast_ne_zero.mpr hp)]; simp
    set r : ℚ := (q : ℚ) / p
    have hnd := slopeNum_slopeDen_of_coprime hcop; rw [hq, slopeNum_coe, slopeDen_coe] at hnd
    have hr : r.num = q ∧ r.den = p := by
      rcases hnd with ⟨hn, hd⟩ | ⟨hn, hd⟩; · exact ⟨hn, by omega⟩
      · have := Int.natCast_pos.mpr r.den_pos; omega
    rw [hq, sl2FareyTrace_def]; simp [hr.1, hr.2]

private lemma sl2FareyTrace_int (U V : SL(2, S)) (m : ℤ) :
    sl2FareyTrace U V (homogeneousSlope m 1) =
      ((U ^ m * V : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace := by
  by_cases hm : 0 ≤ m
  · have h := sl2FareyTrace_homogeneousSlope_nat U V (q := m.toNat) (p := 1) (by simp)
    rw [Int.toNat_of_nonneg hm, Nat.cast_one] at h; rw [h, euclidMat_one_right,
      show U ^ m = U ^ m.toNat by conv_lhs => rw [← Int.toNat_of_nonneg hm, zpow_natCast]]
  · rw [← sl2FareyTrace_neg_num U V m 1]
    have h := sl2FareyTrace_homogeneousSlope_nat U⁻¹ V (q := (-m).toNat) (p := 1) (by simp)
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_one] at h; rw [h, euclidMat_one_right,
      show U ^ m = U⁻¹ ^ (-m).toNat by
        conv_lhs => rw [show m = -((-m).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]]

private lemma sl2FareyTrace_int_step (U V : SL(2, S)) (m : ℤ) :
    sl2FareyTrace U V (homogeneousSlope (m + 1) 1) =
      -sl2FareyTrace U V (homogeneousSlope (m - 1) 1) +
        sl2FareyTrace U V ⊤ * sl2FareyTrace U V (homogeneousSlope m 1) := by
  rw [sl2FareyTrace_int, sl2FareyTrace_int, sl2FareyTrace_int, sl2FareyTrace_top]
  have htr : ∀ k : ℤ, ((U ^ k * V : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace =
      ((V * U ^ k : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace := fun k ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]
  rw [htr, htr, htr,
    show (V * U ^ (m + 1) : SL(2, S)) = (V * U ^ (m - 1)) * U ^ 2 by
      rw [mul_assoc, ← zpow_natCast U 2, ← zpow_add]; congr 2; omega,
    show (V * U ^ m : SL(2, S)) = (V * U ^ (m - 1)) * U by
      rw [mul_assoc, ← zpow_add_one]; congr 2; omega,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow,
    Matrix.SpecialLinearGroup.coe_mul]
  exact trace_mul_sq U (V * U ^ (m - 1))

private lemma sl2FareyTrace_first_quadrant (U V : SL(2, S)) {q₁ p₁ q₂ p₂ : ℕ}
    (hdet : ((q₂ : ℤ) * p₁ - (p₂ : ℤ) * q₁).natAbs = 1) :
    sl2FareyTrace U V (homogeneousSlope (q₁ + 2 * q₂ : ℕ) (p₁ + 2 * p₂ : ℕ)) =
      -sl2FareyTrace U V (homogeneousSlope q₁ p₁) +
        sl2FareyTrace U V (homogeneousSlope q₂ p₂) *
          sl2FareyTrace U V (homogeneousSlope (q₁ + q₂ : ℕ) (p₁ + p₂ : ℕ)) := by
  have hc := gcd_triple_of_det (u := ((q₂ : ℤ), (p₂ : ℤ))) (v := ((q₁ : ℤ), (p₁ : ℤ))) hdet
  rw [sl2FareyTrace_homogeneousSlope_nat U V (by push_cast; exact hc.2.2.2),
    sl2FareyTrace_homogeneousSlope_nat U V hc.2.1, sl2FareyTrace_homogeneousSlope_nat U V hc.1,
    sl2FareyTrace_homogeneousSlope_nat U V (by push_cast; exact hc.2.2.1)]
  rcases (show (q₂ : ℤ) * p₁ - (q₁ : ℤ) * p₂ = 1 ∨ (q₁ : ℤ) * p₂ - (q₂ : ℤ) * p₁ = 1 by
    rcases (show (q₂ : ℤ) * p₁ - (p₂ : ℤ) * q₁ = 1 ∨ (q₂ : ℤ) * p₁ - (p₂ : ℤ) * q₁ = -1 by omega)
      with h | h; · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)) with hd | hd
  · rw [show q₁ + 2 * q₂ = q₁ + q₂ + q₂ by omega, show p₁ + 2 * p₂ = p₁ + p₂ + p₂ by omega,
      euclidMat_add_of_det_one U V (by push_cast; linear_combination hd),
      euclidMat_add_of_det_one U V hd, ← mul_assoc, ← pow_two,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow, Matrix.trace_mul_comm,
      Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm (euclidMat U V q₂ p₂ : Matrix (Fin 2) (Fin 2) S)]
    exact trace_mul_sq (euclidMat U V q₂ p₂) (euclidMat U V q₁ p₁)
  · rw [show q₁ + 2 * q₂ = q₂ + (q₁ + q₂) by omega, show p₁ + 2 * p₂ = p₂ + (p₁ + p₂) by omega,
      euclidMat_add_of_det_one U V (by push_cast; linear_combination hd), add_comm q₁ q₂,
      add_comm p₁ p₂, euclidMat_add_of_det_one U V hd, mul_assoc, ← pow_two,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_pow,
      Matrix.SpecialLinearGroup.coe_mul]
    exact trace_mul_sq (euclidMat U V q₂ p₂) (euclidMat U V q₁ p₁)

private lemma sl2FareyTrace_cross_step (U V : SL(2, S)) {k : ℕ} (hk : 1 ≤ k) :
    sl2FareyTrace U V (homogeneousSlope (2 * (k : ℤ) - 1) 2) = -sl2FareyTrace U V ⊤ +
      sl2FareyTrace U V (homogeneousSlope (k : ℤ) 1) *
        sl2FareyTrace U V (homogeneousSlope ((k : ℤ) - 1) 1) := by
  rw [show 2 * (k : ℤ) - 1 = ((k - 1 + k : ℕ) : ℤ) by omega,
    show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by rfl, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
    sl2FareyTrace_homogeneousSlope_nat U V (gcd_of_det_one (c := k) (d := 1) (by push_cast; omega)),
    sl2FareyTrace_homogeneousSlope_nat U V (by simp),
    sl2FareyTrace_homogeneousSlope_nat U V (by simp), sl2FareyTrace_top,
    euclidMat_add_of_det_one U V (by omega), show euclidMat U V (k - 1) 1 = U⁻¹ * euclidMat U V k 1
      by simp only [euclidMat_one_right]; conv_rhs =>
        rw [show k = (k - 1) + 1 by omega, pow_succ', mul_assoc, inv_mul_cancel_left],
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_assoc, ← pow_two, ← trace_inv_sl2 U]
  exact trace_mul_sq (euclidMat U V k 1) U⁻¹
end EuclidMat

section FareyRecursive

variable {R : Type*} [CommRing R]

/-- A function $F : \mathbb{Q} \cup \{\infty\} \to R$ is Farey-recursive if every unimodular
pair $(u, v) \in \mathbb{Z}^2 \times \mathbb{Z}^2$ satisfies
$F(v + 2u) = -F(v) + F(u)\,F(v + u)$ in homogeneous coordinates. -/
def IsFareyRecursive (F : WithTop ℚ → R) : Prop :=
  ∀ (u v : ℤ × ℤ), (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
    F (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
      -F (homogeneousSlope v.1 v.2) +
        F (homogeneousSlope u.1 u.2) * F (homogeneousSlope (v.1 + u.1) (v.2 + u.2))

lemma isFareyRecursive_def (F : WithTop ℚ → R) :
    IsFareyRecursive F =
      (∀ (u v : ℤ × ℤ), (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
        F (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
          -F (homogeneousSlope v.1 v.2) +
            F (homogeneousSlope u.1 u.2) * F (homogeneousSlope (v.1 + u.1) (v.2 + u.2))) := rfl

@[simp, grind =] lemma isFareyRecursive_iff (F : WithTop ℚ → R) :
    IsFareyRecursive F ↔
      ∀ (u v : ℤ × ℤ), (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
        F (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
          -F (homogeneousSlope v.1 v.2) +
            F (homogeneousSlope u.1 u.2) * F (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) := Iff.rfl

/-- Concrete negative witness: the constant function $1$ on $\mathbb{Z}$ is not Farey-recursive. -/
theorem not_isFareyRecursive_const_one : ¬ IsFareyRecursive (fun _ : WithTop ℚ ↦ (1 : ℤ)) := by
  intro h; have h1 := h (1, 0) (0, 1) (by decide); norm_num at h1

private lemma opp_sign_det_cases {a b c d : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : 0 < a)
    (hc : c < 0) (hdet : (a * d - b * c).natAbs = 1) :
    (b = 0 ∧ d = 1 ∧ a = 1) ∨ (d = 0 ∧ b = 1 ∧ c = -1) := by
  have hsum : a * d + b * (-c) = 1 := by
    have : 0 ≤ a * d := by nlinarith
    have : 0 ≤ b * (-c) := by nlinarith
    have : a * d - b * c = a * d + b * (-c) := by ring
    omega
  by_cases hb0 : b = 0
  · left; subst hb0; have : 0 < d := by nlinarith
    have : d ≤ 1 := Int.le_of_dvd zero_lt_one ⟨a, by linarith⟩; exact ⟨rfl, by omega, by nlinarith⟩
  · right; have hbc : 1 ≤ b * (-c) := by nlinarith [show 1 ≤ b by omega, show 1 ≤ -c by omega]
    have hd0 : d = 0 := by nlinarith
    have hb1 : b = 1 := by have : b ≤ 1 := Int.le_of_dvd zero_lt_one ⟨-c, by nlinarith⟩; omega
    exact ⟨hd0, hb1, by nlinarith⟩

private lemma sl2FareyTrace_step_of_nonneg_den {S : Type*} [CommRing S] (U V : SL(2, S))
    {u v : ℤ × ℤ} (hu2 : 0 ≤ u.2) (hv2 : 0 ≤ v.2) (hdet : (u.1 * v.2 - u.2 * v.1).natAbs = 1) :
    sl2FareyTrace U V (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
      -sl2FareyTrace U V (homogeneousSlope v.1 v.2) +
        sl2FareyTrace U V (homogeneousSlope u.1 u.2) *
          sl2FareyTrace U V (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) := by
  have hpos : ∀ (U V : SL(2, S)) {u v : ℤ × ℤ}, 0 ≤ u.1 → 0 ≤ u.2 → 0 ≤ v.2 →
      (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      sl2FareyTrace U V (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
        -sl2FareyTrace U V (homogeneousSlope v.1 v.2) + sl2FareyTrace U V (homogeneousSlope u.1 u.2)
          * sl2FareyTrace U V (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) := by
    intro U V u v hu1 hu2 hv2 hdet
    by_cases hv1 : 0 ≤ v.1
    · simpa [Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hu2,
        Int.toNat_of_nonneg hv2] using sl2FareyTrace_first_quadrant U V
        (q₁ := v.1.toNat) (p₁ := v.2.toNat) (q₂ := u.1.toNat) (p₂ := u.2.toNat)
        (by simpa [Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg hv1, Int.toNat_of_nonneg hu2,
          Int.toNat_of_nonneg hv2] using hdet)
    by_cases hu10 : u.1 = 0
    · have h := sl2FareyTrace_first_quadrant U⁻¹ V (q₁ := (-v.1).toNat) (p₁ := v.2.toNat)
        (q₂ := 0) (p₂ := u.2.toNat) (by
          simpa [hu10, Int.toNat_of_nonneg (show 0 ≤ -v.1 by omega),
            Int.toNat_of_nonneg hu2] using hdet)
      push_cast at h
      have h0 : sl2FareyTrace U⁻¹ V (homogeneousSlope 0 u.2) =
          sl2FareyTrace U V (homogeneousSlope 0 u.2) := by
        simpa using sl2FareyTrace_neg_num U V 0 u.2
      simpa [hu10, Int.toNat_of_nonneg (show 0 ≤ -v.1 by omega), Int.toNat_of_nonneg hv2,
        Int.toNat_of_nonneg hu2, sl2FareyTrace_neg_num, h0] using h
    · rcases opp_sign_det_cases hu2 hv2 (by omega) (by omega) hdet with
        ⟨hu20, hv21, hu11⟩ | ⟨hv20, hu21, hv11⟩
      · rw [hu20, hv21, hu11]
        simpa [add_assoc, add_comm, add_left_comm] using sl2FareyTrace_int_step U V (v.1 + 1)
      · rw [hv20, hu21, hv11]
        have hs := sl2FareyTrace_cross_step U V (k := u.1.toNat) (by omega)
        rw [Int.toNat_of_nonneg hu1] at hs
        simpa [show -1 + 2 * u.1 = 2 * u.1 - 1 by ring, show -1 + u.1 = u.1 - 1 by ring] using hs
  by_cases hu1 : 0 ≤ u.1
  · exact hpos U V hu1 hu2 hv2 hdet
  · have h := hpos U⁻¹ V (u := (-u.1, u.2)) (v := (-v.1, v.2)) (by omega) hu2 hv2
      (by rw [← Int.natAbs_neg]; convert hdet using 2; ring)
    simpa only [show -v.1 + 2 * -u.1 = -(v.1 + 2 * u.1) by ring,
      show -v.1 + -u.1 = -(v.1 + u.1) by ring, sl2FareyTrace_neg_num] using h

/-- Every $\mathrm{SL}_2(S)$ trace function `sl2FareyTrace U V` is Farey-recursive. -/
theorem isFareyRecursive_sl2FareyTrace {S : Type*} [CommRing S] (U V : SL(2, S)) :
    IsFareyRecursive (sl2FareyTrace U V) := by
  have hmain : ∀ (u v : ℤ × ℤ), 0 ≤ u.2 → (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      sl2FareyTrace U V (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) =
        -sl2FareyTrace U V (homogeneousSlope v.1 v.2) + sl2FareyTrace U V (homogeneousSlope u.1 u.2)
          * sl2FareyTrace U V (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) := fun u v hu2 hdet ↦ by
    by_cases hv2 : 0 ≤ v.2; · exact sl2FareyTrace_step_of_nonneg_den U V hu2 hv2 hdet
    by_cases hv22 : v.2 + 2 * u.2 ≤ 0
    · have hs := sl2FareyTrace_step_of_nonneg_den U V hu2
        (v := (-(v.1 + 2 * u.1), -(v.2 + 2 * u.2))) (by omega)
        (by rw [← Int.natAbs_neg]; convert hdet using 2; ring)
      simp only [show -(v.1 + 2 * u.1) + 2 * u.1 = -v.1 by ring,
        show -(v.2 + 2 * u.2) + 2 * u.2 = -v.2 by ring,
        show -(v.1 + 2 * u.1) + u.1 = -(v.1 + u.1) by ring,
        show -(v.2 + 2 * u.2) + u.2 = -(v.2 + u.2) by ring, homogeneousSlope_neg_neg] at hs
      linear_combination hs
    by_cases hmid : 0 ≤ v.2 + u.2
    · have hs := sl2FareyTrace_step_of_nonneg_den U V (u := (v.1 + u.1, v.2 + u.2))
        (v := (-v.1, -v.2)) hmid (by omega) (by rw [← Int.natAbs_neg]; convert hdet using 2; ring)
      simp only [show -v.1 + 2 * (v.1 + u.1) = v.1 + 2 * u.1 by ring,
        show -v.2 + 2 * (v.2 + u.2) = v.2 + 2 * u.2 by ring, show -v.1 + (v.1 + u.1) = u.1 by ring,
        show -v.2 + (v.2 + u.2) = u.2 by ring, homogeneousSlope_neg_neg] at hs
      linear_combination hs
    · have hs := sl2FareyTrace_step_of_nonneg_den U V (u := (-(v.1 + u.1), -(v.2 + u.2)))
        (v := (v.1 + 2 * u.1, v.2 + 2 * u.2)) (by omega) (by omega) (by convert hdet using 2; ring)
      simp only [show v.1 + 2 * u.1 + 2 * -(v.1 + u.1) = -v.1 by ring,
        show v.2 + 2 * u.2 + 2 * -(v.2 + u.2) = -v.2 by ring,
        show v.1 + 2 * u.1 + -(v.1 + u.1) = u.1 by ring,
        show v.2 + 2 * u.2 + -(v.2 + u.2) = u.2 by ring, homogeneousSlope_neg_neg] at hs
      linear_combination hs
  intro u v hdet
  by_cases hu2 : 0 ≤ u.2; · exact hmain u v hu2 hdet
  · have hs := hmain (-u.1, -u.2) (-v.1, -v.2) (by omega) (by convert hdet using 2; ring)
    simpa only [show -v.1 + 2 * -u.1 = -(v.1 + 2 * u.1) by ring,
      show -v.2 + 2 * -u.2 = -(v.2 + 2 * u.2) by ring, show -v.1 + -u.1 = -(v.1 + u.1) by ring,
      show -v.2 + -u.2 = -(v.2 + u.2) by ring, homogeneousSlope_neg_neg] using hs

/-- Forward Farey-sum recurrence along any Farey pair. -/
theorem IsFareyRecursive.fareySumZ_add_two {F : WithTop ℚ → R} (hF : IsFareyRecursive F)
    {α β : WithTop ℚ} (h : IsFareyPair α β) (k : ℤ) :
    F (fareySumZ (k + 2) β α) = -F (fareySumZ k β α) + F α * F (fareySumZ (k + 1) β α) := by
  have h' : (fareyDet α β).natAbs = 1 := h
  set na := slopeNum α; set da := (slopeDen α : ℤ); set nb := slopeNum β; set db := (slopeDen β : ℤ)
  have hα : homogeneousSlope na da = α := homogeneousSlope_slopeNum_slopeDen α
  simpa only [fareySumZ_def, hα, show nb + k * na + 2 * na = nb + (k + 2) * na by ring,
    show db + k * da + 2 * da = db + (k + 2) * da by ring,
    show nb + k * na + na = nb + (k + 1) * na by ring,
    show db + k * da + da = db + (k + 1) * da by ring] using
    hF (na, da) (nb + k * na, db + k * da) (by convert h' using 2; rw [fareyDet_def]; ring)

/-- Backward Farey-sum recurrence along any Farey pair. -/
theorem IsFareyRecursive.fareySumZ_sub_two {F : WithTop ℚ → R} (hF : IsFareyRecursive F)
    {α β : WithTop ℚ} (h : IsFareyPair α β) (k : ℤ) :
    F (fareySumZ (k - 2) β α) = -F (fareySumZ k β α) + F α * F (fareySumZ (k - 1) β α) := by
  have hrec := hF.fareySumZ_add_two h (k - 2)
  rw [show k - 2 + 2 = k by ring, show k - 2 + 1 = k - 1 by ring] at hrec; linear_combination hrec

/-- Specialization of `fareySumZ_add_two` at $k = 0$. -/
theorem IsFareyRecursive.fareySumZ_two {F : WithTop ℚ → R} (hF : IsFareyRecursive F)
    {α β : WithTop ℚ} (h : IsFareyPair α β) :
    F (fareySumZ 2 β α) = -F β + F α * F (fareySumZ 1 β α) := by
  simpa using hF.fareySumZ_add_two h 0

/-- Specialization of `fareySumZ_sub_two` at $k = 0$. -/
theorem IsFareyRecursive.fareySumZ_neg_two {F : WithTop ℚ → R} (hF : IsFareyRecursive F)
    {α β : WithTop ℚ} (h : IsFareyPair α β) :
    F (fareySumZ (-2) β α) = -F β + F α * F (fareySumZ (-1) β α) := by
  simpa using hF.fareySumZ_sub_two h 0

private lemma farey_induction {P : WithTop ℚ → Prop}
    (htop : P ⊤) (hzero : P 0) (hone : P 1)
    (hstep : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      P (homogeneousSlope u.1 u.2) → P (homogeneousSlope v.1 v.2) →
      P (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) →
      P (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2))) :
    ∀ α : WithTop ℚ, P α := by
  have hint_dir : ∀ s : ℤ, s = 1 ∨ s = -1 → P (homogeneousSlope s 1) →
      ∀ n : ℕ, P (homogeneousSlope (s * n) 1) := fun s hs h1 n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih => match n with
      | 0 => simpa using hzero
      | 1 => simpa using h1
      | n + 2 =>
        have h := hstep (s, 0) (s * n, 1) (by rcases hs with rfl | rfl <;> simp)
          (by simpa [homogeneousSlope_zero_right] using htop) (ih n (by omega))
          (by simpa [show s * n + s = s * ((n + 1 : ℕ) : ℤ) by push_cast; ring] using
            ih (n + 1) (by omega))
        simpa [show s * n + 2 * s = s * ((n + 2 : ℕ) : ℤ) by push_cast; ring] using h
  have hint : ∀ k : ℤ, P (homogeneousSlope k 1) := fun k ↦ by
    cases k with
    | ofNat n => simpa using hint_dir 1 (Or.inl rfl) (by simpa using hone) n
    | negSucc n =>
      simpa [Int.negSucc_eq] using hint_dir (-1) (Or.inr rfl) (by
        simpa using hstep (-1, 0) (1, 1) (by decide) (by simpa using htop)
          (by simpa using hone) (by simpa using hzero)) (n + 1)
  have hden : ∀ d : ℕ, ∀ α : WithTop ℚ, slopeDen α = d → P α := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | _ d ih => intro α hd; match d with
      | 0 => exact (show α = ⊤ by rw [← homogeneousSlope_slopeNum_slopeDen α, hd]; simp) ▸ htop
      | 1 => rw [← homogeneousSlope_slopeNum_slopeDen α, hd]; exact hint (slopeNum α)
      | d + 2 =>
        set p := slopeNum α; set q : ℕ := d + 2
        have hbez : p * p.gcdA q + (q : ℤ) * p.gcdB q = 1 := by
          simpa [show Int.gcd p q = 1 by simpa [p, q, hd] using gcd_slopeNum_slopeDen α] using
            (Int.gcd_eq_gcd_ab p q).symm
        set b : ℤ := p.gcdA q % (q : ℤ); set a : ℤ := -(p * (p.gcdA q / (q : ℤ)) + p.gcdB q)
        have hb_nonneg : 0 ≤ b := Int.emod_nonneg _ (by omega)
        have hb_lt : b < q := Int.emod_lt_of_pos _ (by omega)
        have hb_pos : 0 < b := by
          by_contra; rcases Int.dvd_of_emod_eq_zero (show b = 0 by omega) with ⟨k, hk⟩
          have : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one
            ⟨p * k + p.gcdB q, by linear_combination -(hbez - p * hk)⟩; omega
        have hdet_ab : p * b - (q : ℤ) * a = 1 := by
          dsimp [a, b]; linear_combination hbez + p * Int.emod_add_mul_ediv (p.gcdA q) (q : ℤ)
        have hden_lt : ∀ x y : ℤ, 0 ≤ y → y < q → P (homogeneousSlope x y) := fun x y hy0 hylt ↦ by
          by_cases hy : y = 0; · subst hy; simpa using htop
          · have hle : slopeDen (homogeneousSlope x y) ≤ y.toNat := by
              rw [homogeneousSlope_of_ne_zero hy, slopeDen_coe]
              have := Nat.le_of_dvd (Int.natAbs_pos.mpr hy) (show ((x : ℚ) / (y : ℚ)).den ∣ y.natAbs
                by simpa [Rat.divInt_eq_div] using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd x y))
              omega
            exact ih (slopeDen (homogeneousSlope x y)) (by omega) _ rfl
        have hsplit : ∀ u₁ u₂ : ℤ, (u₁ * q - u₂ * p).natAbs = 1 →
            0 < u₂ → 2 * u₂ < q → P (homogeneousSlope p q) := fun u₁ u₂ hd' _ _ ↦ by
          simpa only [show p - 2 * u₁ + 2 * u₁ = p by ring,
            show (q : ℤ) - 2 * u₂ + 2 * u₂ = q by ring] using
            hstep (u₁, u₂) (p - 2 * u₁, (q : ℤ) - 2 * u₂) (by convert hd' using 2; ring)
              (hden_lt u₁ u₂ (by omega) (by omega))
              (hden_lt (p - 2 * u₁) ((q : ℤ) - 2 * u₂) (by omega) (by omega))
              (hden_lt (p - 2 * u₁ + u₁) ((q : ℤ) - 2 * u₂ + u₂) (by omega) (by omega))
        rw [← homogeneousSlope_slopeNum_slopeDen α, hd]
        by_cases heq : 2 * b = q
        · have hb1 : b = 1 := by
            have : b ≤ 1 := Int.le_of_dvd zero_lt_one ⟨p - 2 * a, by
              rw [← heq] at hdet_ab; linear_combination -hdet_ab⟩; omega
          have hq2 : (q : ℤ) = 2 := (by omega); rw [hb1, hq2] at hdet_ab
          simpa only [show 1 + 2 * a = p by omega, show (0 : ℤ) + 2 * 1 = q by omega] using
            hstep (a, 1) (1, 0) (by simp) (hint a) (by simpa using htop)
              (by simpa [add_comm] using hint (a + 1))
        by_cases hlt : 2 * b < q
        · exact hsplit a b (by rw [show a * q - b * p = -1 by linear_combination -hdet_ab]; rfl)
            hb_pos hlt
        · exact hsplit (p - a) ((q : ℤ) - b)
            (by rw [show (p - a) * q - ((q : ℤ) - b) * p = 1 by linear_combination hdet_ab]; rfl)
            (by omega) (by omega)
  exact fun α ↦ hden (slopeDen α) α rfl

/-- Uniqueness theorem: a Farey-recursive function on $\mathbb{Q} \cup \{\infty\}$ is uniquely
determined by its values at $\infty$, $0$, and $1$. -/
theorem IsFareyRecursive.eq_of_values {F G : WithTop ℚ → R}
    (hF : IsFareyRecursive F) (hG : IsFareyRecursive G)
    (htop : F ⊤ = G ⊤) (hzero : F 0 = G 0) (hone : F 1 = G 1) : F = G := funext fun α ↦
  farey_induction (P := fun β ↦ F β = G β) htop hzero hone
    (fun u v hdet hu hv huv ↦ by rw [hF u v hdet, hG u v hdet, hu, hv, huv]) α

end FareyRecursive
end

private def quadU {R : Type*} [CommRing R] (a c : R) : SL(2, QuadraticAlgebra R (-1) c) :=
  ⟨Matrix.of ![![⟨a, 0⟩, ⟨0, 1⟩], ![⟨-c, 1⟩, ⟨0, 0⟩]], by rw [Matrix.det_fin_two]; ext <;> simp⟩

private def quadV {R : Type*} [CommRing R] (b c : R) : SL(2, QuadraticAlgebra R (-1) c) :=
  ⟨Matrix.of ![![⟨0, 0⟩, ⟨-1, 0⟩], ![⟨1, 0⟩, ⟨b, 0⟩]], by rw [Matrix.det_fin_two]; ext <;> simp⟩

private lemma sl2FareyTrace_quad_vals {R : Type*} [CommRing R] (a b c : R) :
    sl2FareyTrace (quadU a c) (quadV b c) ⊤ = ⟨a, 0⟩ ∧
    sl2FareyTrace (quadU a c) (quadV b c) 0 = ⟨b, 0⟩ ∧
    sl2FareyTrace (quadU a c) (quadV b c) 1 = ⟨c, 0⟩ :=
  ⟨by rw [sl2FareyTrace_top, Matrix.trace, Fin.sum_univ_two]; ext <;> simp [quadU],
   by rw [sl2FareyTrace_zero, Matrix.trace, Fin.sum_univ_two]; ext <;> simp [quadV],
   by rw [sl2FareyTrace_one, Matrix.trace, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul]
      ext <;> simp [quadU, quadV]⟩

private lemma sl2FareyTrace_quad_im_eq_zero {R : Type*} [CommRing R] (a b c : R)
    (α : WithTop ℚ) : (sl2FareyTrace (quadU a c) (quadV b c) α).im = 0 :=
  farey_induction (P := fun β ↦ (sl2FareyTrace (quadU a c) (quadV b c) β).im = 0)
    (by rw [(sl2FareyTrace_quad_vals a b c).1]) (by rw [(sl2FareyTrace_quad_vals a b c).2.1])
    (by rw [(sl2FareyTrace_quad_vals a b c).2.2]) (fun u v hdet hu hv huv ↦ by
      rw [isFareyRecursive_sl2FareyTrace (quadU a c) (quadV b c) u v hdet]; simp [hu, hv, huv]) α

public section
section FareyEval
variable {R : Type*} [CommRing R]

/-- Unique Farey-recursive function on $\mathbb{Q} \cup \{\infty\}$ with values $(a, b, c)$ at
$(\infty, 0, 1)$ over an arbitrary commutative ring $R$. -/
def fareyEval (a b c : R) (α : WithTop ℚ) : R := (sl2FareyTrace (quadU a c) (quadV b c) α).re

/-- `fareyEval a b c` is Farey-recursive for any $a, b, c \in R$. -/
theorem isFareyRecursive_fareyEval (a b c : R) : IsFareyRecursive (fareyEval a b c) := by
  intro u v h; dsimp only [fareyEval]
  rw [isFareyRecursive_sl2FareyTrace (quadU a c) (quadV b c) u v h]
  simp [sl2FareyTrace_quad_im_eq_zero]

@[simp, grind =] theorem fareyEval_top (a b c : R) : fareyEval a b c ⊤ = a := by
  dsimp only [fareyEval]; rw [(sl2FareyTrace_quad_vals a b c).1]

@[simp, grind =] theorem fareyEval_zero (a b c : R) : fareyEval a b c 0 = b := by
  dsimp only [fareyEval]; rw [(sl2FareyTrace_quad_vals a b c).2.1]

@[simp, grind =] theorem fareyEval_one (a b c : R) : fareyEval a b c 1 = c := by
  dsimp only [fareyEval]; rw [(sl2FareyTrace_quad_vals a b c).2.2]

/-- Naturality of `fareyEval` under ring homomorphisms. -/
theorem map_fareyEval {S : Type*} [CommRing S] (f : R →+* S) (a b c : R) (α : WithTop ℚ) :
    f (fareyEval a b c α) = fareyEval (f a) (f b) (f c) α := by
  have hcomp : IsFareyRecursive (fun β ↦ f (fareyEval a b c β)) := fun u v hdet ↦ by
    dsimp only; rw [isFareyRecursive_fareyEval a b c u v hdet, map_add, map_neg, map_mul]
  exact congrFun (hcomp.eq_of_values (isFareyRecursive_fareyEval (f a) (f b) (f c))
    (by simp) (by simp) (by simp)) α

end FareyEval
end

@[expose] public section
section UniversalPolynomials

/-- Universal Farey trace polynomial $T_\alpha(w, z) \in \mathbb{Z}[w, z]$ ($w = X_0, z = X_1$). -/
noncomputable def fareyT (α : WithTop ℚ) : MvPolynomial (Fin 2) ℤ :=
  fareyEval 0 (MvPolynomial.X 0) (MvPolynomial.X 1) α

lemma fareyT_def (α : WithTop ℚ) :
    fareyT α = fareyEval 0 (MvPolynomial.X 0) (MvPolynomial.X 1) α := rfl

/-- The universal trace polynomial family `fareyT` is Farey-recursive. -/
theorem isFareyRecursive_fareyT : IsFareyRecursive fareyT :=
  isFareyRecursive_fareyEval 0 (MvPolynomial.X 0) (MvPolynomial.X 1)

@[simp, grind =] theorem fareyT_top : fareyT ⊤ = 0 := fareyEval_top _ _ _

@[simp, grind =] theorem fareyT_zero : fareyT 0 = MvPolynomial.X 0 := fareyEval_zero _ _ _

@[simp, grind =] theorem fareyT_one : fareyT 1 = MvPolynomial.X 1 := fareyEval_one _ _ _

/-- Specialization of `fareyT` at $(a, b) \in R^2$ recovers `fareyEval 0 a b`. -/
theorem aeval_fareyT_eq_fareyEval {R : Type*} [CommRing R] (a b : R) (α : WithTop ℚ) :
    MvPolynomial.aeval ![a, b] (fareyT α) = fareyEval 0 a b α := by
  simpa [fareyT_def] using map_fareyEval
    (MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    0 (MvPolynomial.X 0) (MvPolynomial.X 1) α

/-- Parity monomial factor of $T_\alpha(w, z)$: $w$, $w z$, or $z$ according to the parities of
$N(\alpha)$ and $D(\alpha)$. -/
noncomputable def fareyFactor (α : WithTop ℚ) : MvPolynomial (Fin 2) ℤ :=
  if Even (slopeNum α) then MvPolynomial.X 0
  else if Even (slopeDen α) then MvPolynomial.X 0 * MvPolynomial.X 1 else MvPolynomial.X 1

lemma fareyFactor_def (α : WithTop ℚ) : fareyFactor α = if Even (slopeNum α) then MvPolynomial.X 0
    else if Even (slopeDen α) then MvPolynomial.X 0 * MvPolynomial.X 1 else MvPolynomial.X 1 := rfl

private def sgnW (α : WithTop ℚ) : ℤ :=
  if Even (slopeNum α) ∨ Even (slopeDen α) then -1 else 1

private def sgnZ (α : WithTop ℚ) : ℤ := if ¬ Even (slopeNum α) then -1 else 1

private lemma sgn_homogeneousSlope {p q : ℤ} (h : Int.gcd p q = 1) :
    sgnW (homogeneousSlope p q) = (if Even p ∨ Even q then -1 else 1) ∧
    sgnZ (homogeneousSlope p q) = (if ¬ Even p then -1 else 1) := by
  unfold sgnW sgnZ; rcases slopeNum_slopeDen_of_coprime h with ⟨hn, hd⟩ | ⟨hn, hd⟩
  · simp [hn, show Even (slopeDen (homogeneousSlope p q)) ↔ Even q by rw [← Int.even_natCast, hd]]
  · simp [hn, show Even (slopeDen (homogeneousSlope p q)) ↔ Even q by
      rw [← Int.even_natCast, hd, even_neg]]

private lemma sgn_triple {u v : ℤ × ℤ} (hdet : (u.1 * v.2 - u.2 * v.1).natAbs = 1) :
    (sgnW (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) = sgnW (homogeneousSlope v.1 v.2) ∧
     sgnW (homogeneousSlope u.1 u.2) * sgnW (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) =
       sgnW (homogeneousSlope v.1 v.2)) ∧
    (sgnZ (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) = sgnZ (homogeneousSlope v.1 v.2) ∧
     sgnZ (homogeneousSlope u.1 u.2) * sgnZ (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) =
       sgnZ (homogeneousSlope v.1 v.2)) := by
  have hc := gcd_triple_of_det hdet
  rw [(sgn_homogeneousSlope hc.2.2.2).1, (sgn_homogeneousSlope hc.2.1).1,
    (sgn_homogeneousSlope hc.1).1, (sgn_homogeneousSlope hc.2.2.1).1,
    (sgn_homogeneousSlope hc.2.2.2).2, (sgn_homogeneousSlope hc.2.1).2,
    (sgn_homogeneousSlope hc.1).2, (sgn_homogeneousSlope hc.2.2.1).2]
  have hmod : ((u.1 % 2) * (v.2 % 2) - (u.2 % 2) * (v.1 % 2)) % 2 = 1 := by
    have hodd : (u.1 * v.2 - u.2 * v.1) % 2 = 1 := by omega
    rw [Int.sub_emod, Int.mul_emod u.1 v.2, Int.mul_emod u.2 v.1] at hodd
    simpa [Int.sub_emod, Int.mul_emod] using hodd
  simp only [Int.even_iff]
  rcases Int.emod_two_eq_zero_or_one u.1 with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one u.2 with h2 | h2 <;>
    rcases Int.emod_two_eq_zero_or_one v.1 with h3 | h3 <;>
    rcases Int.emod_two_eq_zero_or_one v.2 with h4 | h4 <;>
    simp [h1, h2, h3, h4] at hmod <;> (refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> split_ifs <;> omega)

private lemma flip_fareyT_of_sgn (σ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ)
    (sgn : WithTop ℚ → ℤ) (hsq : ∀ α, sgn α * sgn α = 1)
    (htr : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      sgn (homogeneousSlope (v.1 + 2 * u.1) (v.2 + 2 * u.2)) = sgn (homogeneousSlope v.1 v.2) ∧
      sgn (homogeneousSlope u.1 u.2) * sgn (homogeneousSlope (v.1 + u.1) (v.2 + u.2)) =
        sgn (homogeneousSlope v.1 v.2))
    (h0 : sgn 0 • σ (MvPolynomial.X 0) = MvPolynomial.X 0)
    (h1 : sgn 1 • σ (MvPolynomial.X 1) = MvPolynomial.X 1) (α : WithTop ℚ) :
    σ (fareyT α) = sgn α • fareyT α := by
  have hG : IsFareyRecursive (fun β ↦ sgn β • σ (fareyT β)) := fun u v hdet ↦ by
    dsimp only; have ht := htr u v hdet
    rw [isFareyRecursive_fareyT u v hdet, map_add, map_neg, map_mul, smul_add, smul_neg,
      ht.1, ← ht.2, mul_smul, smul_mul_smul_comm]
  have hα := congrFun (hG.eq_of_values isFareyRecursive_fareyT
    (by simp) (by simpa using h0) (by simpa using h1)) α
  rw [← one_smul ℤ (σ (fareyT α)), ← hsq α, mul_smul, hα]

private lemma coeff_flip (k : Fin 2) (P : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) :
    (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = k then -MvPolynomial.X i else MvPolynomial.X i)
      P).coeff d = (-1 : ℤ) ^ (d k) * P.coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial e r =>
    have hmon : MvPolynomial.aeval
        (fun i : Fin 2 ↦ if i = k then -MvPolynomial.X i else MvPolynomial.X i)
        (MvPolynomial.monomial e r) = MvPolynomial.monomial e ((-1 : ℤ) ^ (e k) * r) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
          map_mul, map_pow, map_neg, map_one, eq_intCast]
      · rw [neg_pow (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)]; ring
      · rw [neg_pow (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)]; ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · ring
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]; ring

private lemma fareyFactor_eq_monomial (α : WithTop ℚ) :
    fareyFactor α = MvPolynomial.monomial
      (Finsupp.single 0 (if Even (slopeNum α) ∨ Even (slopeDen α) then 1 else 0) +
        Finsupp.single 1 (if Even (slopeNum α) then 0 else 1)) 1 := by
  have hnotboth : ¬ (Even (slopeNum α) ∧ Even (slopeDen α)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have h3 := Int.dvd_gcd (⟨a, by omega⟩ : (2 : ℤ) ∣ slopeNum α)
      (⟨(b : ℤ), by omega⟩ : (2 : ℤ) ∣ (slopeDen α : ℤ))
    rw [gcd_slopeNum_slopeDen α] at h3; norm_num at h3
  rw [fareyFactor_def]
  by_cases hN : Even (slopeNum α)
  · simp [hN, show ¬ Even (slopeDen α) from fun hD ↦ hnotboth ⟨hN, hD⟩, MvPolynomial.X]
  · by_cases hD : Even (slopeDen α) <;> simp [hN, hD, MvPolynomial.X]

private lemma aeval_sq_eq_expand (Q : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] Q =
      MvPolynomial.expand 2 Q :=
  congrArg (fun f ↦ f Q) (show (MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ) = MvPolynomial.expand 2 by
    ext i; fin_cases i <;> simp)

/-- Reduced polynomial $T^0_\alpha(u, v) \in \mathbb{Z}[u, v]$ dividing out `fareyFactor α`. -/
noncomputable def fareyT0Poly (α : WithTop ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ d ∈ (fareyT α).support, MvPolynomial.monomial
    (Finsupp.single 0 ((d 0 - (if Even (slopeNum α) ∨ Even (slopeDen α) then 1 else 0)) / 2) +
      Finsupp.single 1 ((d 1 - (if Even (slopeNum α) then 0 else 1)) / 2)) ((fareyT α).coeff d)

lemma fareyT0Poly_def (α : WithTop ℚ) : fareyT0Poly α = ∑ d ∈ (fareyT α).support,
    MvPolynomial.monomial
      (Finsupp.single 0 ((d 0 - (if Even (slopeNum α) ∨ Even (slopeDen α) then 1 else 0)) / 2) +
        Finsupp.single 1 ((d 1 - (if Even (slopeNum α) then 0 else 1)) / 2))
      ((fareyT α).coeff d) := rfl

/-- Squared-variable polynomial $T^0_\alpha(w^2, z^2) \in \mathbb{Z}[w^2, z^2]$. -/
noncomputable def fareyT0 (α : WithTop ℚ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] (fareyT0Poly α)

lemma fareyT0_def (α : WithTop ℚ) : fareyT0 α =
    MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] (fareyT0Poly α) := rfl

/-- Evaluation formula for `fareyT0` in terms of `fareyT0Poly`. -/
theorem fareyT0_eq_aeval_sq (α : WithTop ℚ) : fareyT0 α =
    MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] (fareyT0Poly α) := rfl

/-- Parity factorization $T_\alpha(w, z) = \mathrm{factor}(\alpha) \cdot T^0_\alpha(w^2, z^2)$. -/
theorem fareyT_eq_fareyFactor_mul_fareyT0 (α : WithTop ℚ) :
    fareyT α = fareyFactor α * fareyT0 α := by
  have hflipW := flip_fareyT_of_sgn
    (MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then -MvPolynomial.X i else MvPolynomial.X i)
    sgnW (fun β ↦ by unfold sgnW; split_ifs <;> norm_num) (fun _ _ h ↦ (sgn_triple h).1)
    (by simp [sgnW]) (by simp [sgnW, show slopeNum 1 = 1 from rfl, show slopeDen 1 = 1 from rfl]) α
  have hflipZ := flip_fareyT_of_sgn
    (MvPolynomial.aeval fun i : Fin 2 ↦ if i = 1 then -MvPolynomial.X i else MvPolynomial.X i)
    sgnZ (fun β ↦ by unfold sgnZ; split_ifs <;> norm_num) (fun _ _ h ↦ (sgn_triple h).2)
    (by simp [sgnZ]) (by simp [sgnZ, show slopeNum 1 = 1 from rfl]) α
  rw [fareyT0_def, aeval_sq_eq_expand, fareyT0Poly_def, fareyFactor_eq_monomial, map_sum,
    Finset.mul_sum]; conv_lhs => rw [(fareyT α).as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hne : (fareyT α).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hW : (-1 : ℤ) ^ (d 0) = sgnW α := mul_right_cancel₀ hne <| by
    have h := congrArg (fun P ↦ P.coeff d) hflipW
    rwa [coeff_flip 0, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at h
  have hZ : (-1 : ℤ) ^ (d 1) = sgnZ α := mul_right_cancel₀ hne <| by
    have h := congrArg (fun P ↦ P.coeff d) hflipZ
    rwa [coeff_flip 1, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at h
  have hpar : ∀ (k : ℕ) (p : Prop) [Decidable p], (-1 : ℤ) ^ k = (if p then -1 else 1) →
      k = (if p then 1 else 0) + 2 * ((k - if p then 1 else 0) / 2) := fun k p _ hk ↦ by
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow] at hk; rcases he with ⟨m, rfl⟩; split_ifs at hk ⊢; omega
    · rw [ho.neg_one_pow] at hk; rcases ho with ⟨m, rfl⟩; split_ifs at hk ⊢; omega
  refine congrArg (fun e ↦ MvPolynomial.monomial e ((fareyT α).coeff d)) (Finsupp.ext fun i ↦ ?_)
  fin_cases i
  · simpa using hpar (d 0) (Even (slopeNum α) ∨ Even (slopeDen α)) hW
  · have hp := hpar (d 1) (¬ Even (slopeNum α)) hZ
    by_cases h : Even (slopeNum α) <;> simpa [h] using hp

/-- Existence and uniqueness of the reduced polynomial $Q \in \mathbb{Z}[u, v]$ such that
$T_\alpha(w, z) = \mathrm{factor}(\alpha) \cdot Q(w^2, z^2)$. -/
theorem exists_fareyT0Poly (α : WithTop ℚ) :
    ∃! Q : MvPolynomial (Fin 2) ℤ, fareyT α = fareyFactor α *
      MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2] Q := by
  refine ⟨fareyT0Poly α, fareyT_eq_fareyFactor_mul_fareyT0 α, fun Q hQ ↦ ?_⟩
  have hfac_ne : fareyFactor α ≠ 0 := by rw [fareyFactor_eq_monomial]; simp
  refine MvPolynomial.expand_injective (by norm_num : 0 < 2) (mul_left_cancel₀ hfac_ne ?_)
  rw [← aeval_sq_eq_expand, ← aeval_sq_eq_expand, ← hQ, ← fareyT0_def,
    fareyT_eq_fareyFactor_mul_fareyT0]

/-- `fareyT0 α` lies in the $\mathbb{Z}$-subalgebra generated by $w^2$ and $z^2$. -/
theorem fareyT0_mem_adjoin_sq (α : WithTop ℚ) :
    fareyT0 α ∈ Algebra.adjoin ℤ ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} :
      Set (MvPolynomial (Fin 2) ℤ)) := by
  rw [fareyT0_def]
  induction fareyT0Poly α using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp (Algebra.subset_adjoin ?_); fin_cases i <;> simp

/-- Explicit value $T_{1/3}(w, z) = z (w^2 - 1)$ on the trefoil slope $1/3$. -/
theorem fareyT_one_third :
    fareyT ((1 / 3 : ℚ) : WithTop ℚ) = MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 - 1) := by
  have h12 : fareyT ((1 / 2 : ℚ) : WithTop ℚ) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have h := isFareyRecursive_fareyT (0, 1) (1, 0) (by decide)
    rw [show homogeneousSlope (1 + 2 * 0) (0 + 2 * 1) = ((1 / 2 : ℚ) : WithTop ℚ) by
      rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num] at h
    simpa [fareyT_top, fareyT_zero, fareyT_one] using h
  have h := isFareyRecursive_fareyT (0, 1) (1, 1) (by decide)
  rw [show homogeneousSlope (1 + 2 * 0) (1 + 2 * 1) = ((1 / 3 : ℚ) : WithTop ℚ) by
      rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num,
    show homogeneousSlope (1 + 0) (1 + 1) = ((1 / 2 : ℚ) : WithTop ℚ) by
      rw [homogeneousSlope_of_ne_zero (by decide)]; norm_num,
    show homogeneousSlope 1 1 = 1 by simp, show homogeneousSlope 0 1 = 0 by simp,
    fareyT_one, fareyT_zero, h12] at h; rw [h]; ring

/-- Explicit reduced polynomial $T^0_{1/3}(u, v) = u - 1$ on the trefoil slope $1/3$. -/
theorem fareyT0Poly_one_third : fareyT0Poly ((1 / 3 : ℚ) : WithTop ℚ) = MvPolynomial.X 0 - 1 := by
  have hfac : fareyFactor ((1 / 3 : ℚ) : WithTop ℚ) = MvPolynomial.X 1 := by
    rw [fareyFactor_def, slopeNum_coe, slopeDen_coe,
      show (1 / 3 : ℚ).num = 1 by norm_num, show (1 / 3 : ℚ).den = 3 by norm_num]
    simp [show ¬ Even (1 : ℤ) by decide, show ¬ Even (3 : ℕ) by decide]
  exact (exists_fareyT0Poly ((1 / 3 : ℚ) : WithTop ℚ)).unique
    (fareyT_eq_fareyFactor_mul_fareyT0 _)
    (by rw [fareyT_one_third, hfac, map_sub, MvPolynomial.aeval_X, map_one]; simp)

/-- Explicit squared-variable polynomial $T^0_{1/3}(w^2, z^2) = w^2 - 1$ on $1/3$. -/
theorem fareyT0_one_third : fareyT0 ((1 / 3 : ℚ) : WithTop ℚ) = MvPolynomial.X 0 ^ 2 - 1 := by
  rw [fareyT0_def, fareyT0Poly_one_third]; simp

end UniversalPolynomials
end
end KnotTheory.Farey

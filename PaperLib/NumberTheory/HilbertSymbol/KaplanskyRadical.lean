module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity

/-!
# Characteristic-Two Obstructions, Finite Fields, Kaplansky's Radical, and Hilbert Fields

Global field-theoretic structure of the norm-equation Hilbert symbol `TauCeti.hilbertSymbol`:
characteristic-two perfection criteria and asymmetry over `RatFunc (ZMod 2)`, unconditional
triviality over finite fields, Kaplansky's radical `TauCeti.kaplanskyRadical`, global
bimultiplicativity `TauCeti.IsHilbertBimultiplicative`, Kaplansky–Fröhlich Hilbert fields
`TauCeti.IsHilbertField`, the square-class bilinear form `TauCeti.generalHilbertSymbolForm`,
and concrete classifications and witnesses over local fields, `ℝ`, `ZMod 3`, and `ℚ`.

## Main declarations

* `TauCeti.hilbertSymbol_eq_one_iff_isSquare_of_charTwo`,
  `TauCeti.quadraticNormSubgroup_one_of_charTwo`, `TauCeti.hilbertSymbol_charTwo_perfect_tfae`,
  `TauCeti.exists_hilbertSymbol_ne_comm_ratFunc_zmod_two`.
* `TauCeti.hilbertSymbol_eq_one_of_finite`, `TauCeti.quadraticNormSubgroup_eq_top_of_finite`,
  `TauCeti.quadraticNormSubgroup_zero`, `TauCeti.quadraticNormSubgroup_zero_zmod_three_index`.
* `TauCeti.kaplanskyRadical`, `TauCeti.mem_kaplanskyRadical_iff_forall_left`,
  `TauCeti.mem_kaplanskyRadical_iff`, `TauCeti.kaplanskyRadical_tfae`,
  `TauCeti.neg_one_mem_kaplanskyRadical_iff_forall_self`,
  `TauCeti.neg_one_mem_kaplanskyRadical_iff_forall_sum_two_sq`,
  `TauCeti.kaplanskyRadical_map_ringEquiv`.
* `TauCeti.IsHilbertBimultiplicative`, `TauCeti.isHilbertBimultiplicative_tfae`,
  `TauCeti.IsHilbertField`,
  `TauCeti.isHilbertField_iff_bimultiplicative_and_kaplanskyRadical_eq_square`,
  `TauCeti.generalHilbertSymbolForm`, `TauCeti.nondegenerate_generalHilbertSymbolForm_iff`.
* `TauCeti.kaplanskyRadical_real`, `TauCeti.not_isHilbertField_zmod_three`,
  `TauCeti.not_isHilbertBimultiplicative_rat`, `TauCeti.not_isHilbertField_rat`.
-/

public section

namespace TauCeti

/-! ### Characteristic-two obstructions and perfection criteria -/

section CharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic `2`, if `IsSquare a`, then `hilbertSymbol a b = 1 ↔ IsSquare b`. -/
theorem hilbertSymbol_eq_one_iff_isSquare_of_charTwo {a b : Kˣ} (ha : IsSquare a) :
    hilbertSymbol a b = 1 ↔ IsSquare b := by
  refine ⟨fun h ↦ ?_, hilbertSymbol_eq_one_of_isSquare_right a⟩
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff _ _).mp h
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  refine Units.isSquare_coe_iff.mp ⟨x + c * y, ?_⟩
  rw [Units.val_mul] at hxy
  linear_combination hxy - ((c : K) * (c : K) * y ^ 2 + x * (c : K) * y) * h2

/-- In characteristic `2`, if `IsSquare a`, then `hilbertSymbol a b = -1 ↔ ¬ IsSquare b`. -/
theorem hilbertSymbol_eq_neg_one_iff_not_isSquare_of_charTwo {a b : Kˣ} (ha : IsSquare a) :
    hilbertSymbol a b = -1 ↔ ¬ IsSquare b := by
  rw [← Int.units_ne_iff_eq_neg, Ne, hilbertSymbol_eq_one_iff_isSquare_of_charTwo ha]

/-- Over a field of characteristic `2`, `hilbertSymbol 1 b = 1` iff `IsSquare b`. -/
theorem hilbertSymbol_one_left_eq_one_iff_of_charTwo (b : Kˣ) :
    hilbertSymbol 1 b = 1 ↔ IsSquare b :=
  hilbertSymbol_eq_one_iff_isSquare_of_charTwo IsSquare.one

/-- Over a field of characteristic `2`, `hilbertSymbol 1 b = -1` iff `¬ IsSquare b`. -/
theorem hilbertSymbol_one_left_eq_neg_one_iff_of_charTwo (b : Kˣ) :
    hilbertSymbol 1 b = -1 ↔ ¬ IsSquare b :=
  hilbertSymbol_eq_neg_one_iff_not_isSquare_of_charTwo IsSquare.one

/-- Over a field of characteristic `2`, `quadraticNormSubgroup (1 : K) = Subgroup.square Kˣ`. -/
@[simp] theorem quadraticNormSubgroup_one_of_charTwo :
    quadraticNormSubgroup (1 : K) = Subgroup.square Kˣ := by
  ext b
  rw [← Units.val_one (α := K), ← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    hilbertSymbol_one_left_eq_one_iff_of_charTwo, Subgroup.mem_square]

variable (K) in
/-- A field of characteristic `2` is perfect if and only if every element of `K` is a square. -/
theorem perfectField_iff_forall_isSquare_of_charTwo : PerfectField K ↔ ∀ x : K, IsSquare x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun _ x ↦ ?_, fun hsq ↦ ?_⟩
  · obtain ⟨y, hy⟩ := surjective_frobenius K 2 x
    exact ⟨y, by rw [← sq, ← frobenius_def, hy]⟩
  · have : PerfectRing K 2 := PerfectRing.ofSurjective K 2 fun x ↦ by
      obtain ⟨y, rfl⟩ := hsq x; exact ⟨y, by rw [frobenius_def, sq]⟩
    exact PerfectRing.toPerfectField K 2

variable (K) in
/-- Five-way perfection equivalence for `hilbertSymbol` in characteristic `2`: perfection of `K`,
surjectivity of squaring, global triviality, global symmetry, and `∀ b, hilbertSymbol 1 b = 1`. -/
theorem hilbertSymbol_charTwo_perfect_tfae :
    [PerfectField K, ∀ x : K, IsSquare x, ∀ a b : Kˣ, hilbertSymbol a b = 1,
      ∀ a b : Kˣ, hilbertSymbol a b = hilbertSymbol b a, ∀ b : Kˣ, hilbertSymbol 1 b = 1].TFAE := by
  tfae_have 1 ↔ 2 := perfectField_iff_forall_isSquare_of_charTwo K
  tfae_have 2 → 3 := fun hsq a b ↦
    hilbertSymbol_eq_one_of_isSquare_right a (Units.isSquare_coe_iff.mp (hsq b))
  tfae_have 3 → 4 := fun htriv a b ↦ by rw [htriv a b, htriv b a]
  tfae_have 4 → 5 := fun hcomm b ↦ by rw [hcomm 1 b, hilbertSymbol_one_right]
  tfae_have 5 → 2 := fun hone x ↦ by
    by_cases hx : x = 0
    · subst hx; exact IsSquare.zero
    · simpa using Units.isSquare_coe_iff.mpr
        ((hilbertSymbol_one_left_eq_one_iff_of_charTwo (Units.mk0 x hx)).mp (hone (Units.mk0 x hx)))
  tfae_finish

variable (K) in
/-- Over a field of characteristic `2`, `PerfectField K` iff `∀ a b : Kˣ, hilbertSymbol a b = 1`. -/
theorem perfectField_iff_forall_hilbertSymbol_eq_one_of_charTwo :
    PerfectField K ↔ ∀ a b : Kˣ, hilbertSymbol a b = 1 :=
  (hilbertSymbol_charTwo_perfect_tfae K).out 1 3

variable (K) in
/-- Over a field of characteristic `2`, `hilbertSymbol` is symmetric iff `K` is perfect. -/
theorem forall_hilbertSymbol_comm_iff_perfectField_of_charTwo :
    (∀ a b : Kˣ, hilbertSymbol a b = hilbertSymbol b a) ↔ PerfectField K :=
  (hilbertSymbol_charTwo_perfect_tfae K).out 4 1

variable (K) in
/-- Over a field of characteristic `2`, `∀ b : Kˣ, hilbertSymbol 1 b = 1` iff `K` is perfect. -/
theorem forall_hilbertSymbol_one_left_iff_perfectField_of_charTwo :
    (∀ b : Kˣ, hilbertSymbol 1 b = 1) ↔ PerfectField K :=
  (hilbertSymbol_charTwo_perfect_tfae K).out 5 1

end CharTwo

/-! ### Asymmetry witness over `RatFunc (ZMod 2)` -/

section RatFuncCharTwo

/-- Over any field `K`, the indeterminate `RatFunc.X : RatFunc K` is not a square in `RatFunc K`. -/
theorem not_isSquare_X_ratFunc {K : Type*} [Field K] : ¬ IsSquare (RatFunc.X : RatFunc K) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h ↦ RatFunc.X_ne_zero (by rw [hr, h, mul_zero])
  have hdeg := congr_arg RatFunc.intDegree hr
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul hr0 hr0] at hdeg
  omega

private lemma not_isSquare_units_X_ratFunc_zmod_two :
    ¬ IsSquare (Units.mk0 (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero) := by
  rw [← Units.isSquare_coe_iff, Units.val_mk0]; exact not_isSquare_X_ratFunc

/-- Over `RatFunc (ZMod 2)`, the Hilbert symbol `(1, X)` equals `-1`. -/
theorem hilbertSymbol_one_X_ratFunc_zmod_two :
    hilbertSymbol 1 (Units.mk0 (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero) = -1 :=
  (hilbertSymbol_one_left_eq_neg_one_iff_of_charTwo _).mpr not_isSquare_units_X_ratFunc_zmod_two

/-- Over `RatFunc (ZMod 2)`, the Hilbert symbol `(X, 1)` equals `1`. -/
theorem hilbertSymbol_X_one_ratFunc_zmod_two :
    hilbertSymbol (Units.mk0 (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero) 1 = 1 :=
  hilbertSymbol_one_right _

/-- Over `RatFunc (ZMod 2)`, there exist units with `hilbertSymbol a b ≠ hilbertSymbol b a`. -/
theorem exists_hilbertSymbol_ne_comm_ratFunc_zmod_two :
    ∃ a b : (RatFunc (ZMod 2))ˣ, hilbertSymbol a b ≠ hilbertSymbol b a :=
  ⟨1, Units.mk0 (RatFunc.X : RatFunc (ZMod 2)) RatFunc.X_ne_zero, by
    rw [hilbertSymbol_one_X_ratFunc_zmod_two, hilbertSymbol_X_one_ratFunc_zmod_two]; decide⟩

/-- The rational function field `RatFunc (ZMod 2)` is not perfect. -/
theorem not_perfectField_ratFunc_zmod_two : ¬ PerfectField (RatFunc (ZMod 2)) := by
  rw [← forall_hilbertSymbol_comm_iff_perfectField_of_charTwo]
  push Not; exact exists_hilbertSymbol_ne_comm_ratFunc_zmod_two

end RatFuncCharTwo

/-! ### Unconditional triviality over finite fields and sharpness at zero -/

section FiniteField

variable {K : Type*} [Field K] [Finite K]

/-- Over any finite field `K` (of arbitrary characteristic), `hilbertSymbol a b = 1`. -/
@[simp] theorem hilbertSymbol_eq_one_of_finite (a b : Kˣ) : hilbertSymbol a b = 1 := by
  by_cases h2 : ringChar K = 2
  · have : CharP K 2 := ringChar.of_eq h2
    exact (perfectField_iff_forall_hilbertSymbol_eq_one_of_charTwo K).mp PerfectField.ofFinite a b
  · let _ := Fintype.ofFinite K
    have hdeg {r : K} (hr : r ≠ 0) (d : K) :
        (Polynomial.C r * Polynomial.X ^ 2 + Polynomial.C d).degree = 2 := by
      rw [Polynomial.degree_add_C (by rw [Polynomial.degree_C_mul_X_pow 2 hr]; decide),
        Polynomial.degree_C_mul_X_pow 2 hr]; rfl
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
      (hdeg one_ne_zero (-(b : K))) (hdeg (neg_ne_zero.mpr a.ne_zero) 0)
      (FiniteField.odd_card_of_char_ne_two h2)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_zero, add_zero] at hxy
    exact (hilbertSymbol_eq_one_iff a b).mpr ⟨x, y, by linear_combination -hxy⟩

/-- Over any finite field `K`, `hilbertSymbolOnSquareClasses` is identically `1`. -/
@[simp] theorem hilbertSymbolOnSquareClasses_eq_one_of_finite (x y : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses x y = 1 := by
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y,
    hilbertSymbolOnSquareClasses_squareClass, hilbertSymbol_eq_one_of_finite]

/-- Over any finite field `K`, `quadraticNormSubgroup (a : K) = ⊤` for every `a : Kˣ`. -/
@[simp] theorem quadraticNormSubgroup_eq_top_of_finite (a : Kˣ) :
    quadraticNormSubgroup (a : K) = ⊤ :=
  eq_top_iff.mpr fun b _ ↦ (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b).mp
    (hilbertSymbol_eq_one_of_finite a b)

/-- Over any finite field `K`, `(quadraticNormSubgroup (a : K)).index = 1` for every `a : Kˣ`. -/
theorem quadraticNormSubgroup_index_eq_one_of_finite (a : Kˣ) :
    (quadraticNormSubgroup (a : K)).index = 1 := by
  rw [quadraticNormSubgroup_eq_top_of_finite, Subgroup.index_top]

end FiniteField

section ZeroRadicand

/-- Over any commutative ring `R`, `quadraticNormSubgroup (0 : R) = Subgroup.square Rˣ`. -/
@[simp] theorem quadraticNormSubgroup_zero {R : Type*} [CommRing R] :
    quadraticNormSubgroup (0 : R) = Subgroup.square Rˣ := by
  refine le_antisymm ?_ (square_le_quadraticNormSubgroup 0)
  intro b hb
  obtain ⟨z, hz⟩ := (mem_quadraticNormSubgroup_iff_exists_norm_eq 0 b).mp hb
  rw [QuadraticAlgebra.norm_def] at hz
  have hz' : z.re * z.re = b := by linear_combination hz
  have hre : IsUnit z.re := isUnit_of_mul_isUnit_left (hz' ▸ b.isUnit)
  exact Subgroup.mem_square.mpr ⟨hre.unit, Units.ext (by simpa using hz'.symm)⟩

/-- At the radicand `0 : ZMod 3`, `quadraticNormSubgroup 0 = Subgroup.square (ZMod 3)ˣ`. -/
theorem quadraticNormSubgroup_zero_zmod_three :
    quadraticNormSubgroup (0 : ZMod 3) = Subgroup.square (ZMod 3)ˣ :=
  quadraticNormSubgroup_zero

/-- At `0 : ZMod 3`, `quadraticNormSubgroup (0 : ZMod 3) ≠ ⊤`, witnessing sharpness of `a ≠ 0` in
`quadraticNormSubgroup_eq_top_of_finite`. -/
theorem quadraticNormSubgroup_zero_zmod_three_ne_top : quadraticNormSubgroup (0 : ZMod 3) ≠ ⊤ := by
  rw [quadraticNormSubgroup_zero_zmod_three]
  intro h
  obtain ⟨c, hc⟩ := Subgroup.mem_square.mp (h ▸ Subgroup.mem_top (-1 : (ZMod 3)ˣ))
  have hval : (c : ZMod 3) * (c : ZMod 3) = -1 := by simpa using congr_arg Units.val hc.symm
  exact (by decide : ∀ x : ZMod 3, x * x ≠ -1) c hval

/-- At the degenerate radicand `0 : ZMod 3`, `(quadraticNormSubgroup (0 : ZMod 3)).index = 2`. -/
theorem quadraticNormSubgroup_zero_zmod_three_index :
    (quadraticNormSubgroup (0 : ZMod 3)).index = 2 := by
  have hdvd : (quadraticNormSubgroup (0 : ZMod 3)).index ∣ Nat.card (ZMod 3)ˣ :=
    Subgroup.index_dvd_card _
  have hcard : Nat.card (ZMod 3)ˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (Subgroup.index_eq_one.mp h1) quadraticNormSubgroup_zero_zmod_three_ne_top
  · exact h2

end ZeroRadicand

/-! ### Kaplansky's radical of a field -/

section KaplanskyRadicalGeneral

variable {K : Type*} [Field K]

variable (K) in
/-- Kaplansky's radical of a field `K`, defined as `⨅ b : Kˣ, quadraticNormSubgroup (b : K)`. -/
noncomputable def kaplanskyRadical : Subgroup Kˣ :=
  ⨅ b : Kˣ, quadraticNormSubgroup (b : K)

variable (K) in
/-- Defining intersection formula for `TauCeti.kaplanskyRadical`. -/
theorem kaplanskyRadical_def :
    kaplanskyRadical K = ⨅ b : Kˣ, quadraticNormSubgroup (b : K) := by rfl

/-- Over any field `K`, `a ∈ kaplanskyRadical K` iff `∀ b : Kˣ, hilbertSymbol b a = 1`. -/
@[simp, grind =] theorem mem_kaplanskyRadical_iff_forall_left {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔ ∀ b : Kˣ, hilbertSymbol b a = 1 := by
  rw [kaplanskyRadical_def, Subgroup.mem_iInf]
  exact forall_congr' fun b ↦ (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup b a).symm

variable (K) in
/-- Over any field `K`, `Subgroup.square Kˣ ≤ kaplanskyRadical K`. -/
theorem square_le_kaplanskyRadical :
    Subgroup.square Kˣ ≤ kaplanskyRadical K :=
  le_iInf fun b ↦ square_le_quadraticNormSubgroup (b : K)

variable (K) in
/-- Over any field `K`, `-1 ∈ kaplanskyRadical K` iff `∀ a : Kˣ, hilbertSymbol a a = 1`. -/
theorem neg_one_mem_kaplanskyRadical_iff_forall_self :
    (-1 : Kˣ) ∈ kaplanskyRadical K ↔ ∀ a : Kˣ, hilbertSymbol a a = 1 := by
  rw [mem_kaplanskyRadical_iff_forall_left]
  exact forall_congr' fun a ↦ by rw [hilbertSymbol_self]

/-- A field isomorphism preserves membership in Kaplansky's radical on units. -/
theorem mem_kaplanskyRadical_units_map_ringEquiv {L : Type*} [Field L] (e : K ≃+* L)
    (a : Kˣ) : Units.map (e : K →* L) a ∈ kaplanskyRadical L ↔ a ∈ kaplanskyRadical K := by
  simp only [mem_kaplanskyRadical_iff_forall_left]
  refine ⟨fun h b ↦ ?_, fun h d ↦ ?_⟩
  · simpa only [hilbertSymbol_units_map_ringEquiv] using h (Units.map (e : K →* L) b)
  · have hd : Units.map (e : K →* L) (Units.map (e.symm : L →* K) d) = d := by ext; simp
    rw [← hd, hilbertSymbol_units_map_ringEquiv]; exact h _

/-- Every field isomorphism `e : K ≃+* L` maps `kaplanskyRadical K` onto `kaplanskyRadical L`. -/
theorem kaplanskyRadical_map_ringEquiv {L : Type*} [Field L] (e : K ≃+* L) :
    (kaplanskyRadical K).map (Units.map (e : K →* L)) = kaplanskyRadical L := by
  ext d; rw [Subgroup.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (mem_kaplanskyRadical_units_map_ringEquiv e a).mpr ha,
    fun hd ↦ ⟨Units.map (e.symm : L →* K) d,
      (mem_kaplanskyRadical_units_map_ringEquiv e.symm d).mpr hd, by ext; simp⟩⟩

/-- Over any finite field `K`, `kaplanskyRadical K = ⊤`. -/
@[simp] theorem kaplanskyRadical_eq_top_of_finite [Finite K] : kaplanskyRadical K = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦
    mem_kaplanskyRadical_iff_forall_left.mpr fun b ↦ hilbertSymbol_eq_one_of_finite b _

/-- Over any algebraically closed field `K`, `kaplanskyRadical K = ⊤`. -/
@[simp] theorem kaplanskyRadical_eq_top_of_isAlgClosed [IsAlgClosed K] : kaplanskyRadical K = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦
    mem_kaplanskyRadical_iff_forall_left.mpr fun b ↦ hilbertSymbol_eq_one_of_isAlgClosed b _

end KaplanskyRadicalGeneral

section KaplanskyRadicalCharNeTwo

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- When `2` is invertible, `a ∈ kaplanskyRadical K` iff `∀ b : Kˣ, hilbertSymbol a b = 1`. -/
theorem mem_kaplanskyRadical_iff {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔ ∀ b : Kˣ, hilbertSymbol a b = 1 := by
  rw [mem_kaplanskyRadical_iff_forall_left]
  exact forall_congr' fun b ↦ by rw [hilbertSymbol_comm]

/-- When `2` is invertible, `a ∈ kaplanskyRadical K` iff `quadraticNormSubgroup (a : K) = ⊤`. -/
theorem mem_kaplanskyRadical_iff_quadraticNormSubgroup_eq_top {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔ quadraticNormSubgroup (a : K) = ⊤ := by
  rw [mem_kaplanskyRadical_iff, Subgroup.eq_top_iff']
  exact forall_congr' fun b ↦ hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b

/-- When `2` is invertible in `K`, `a ∈ kaplanskyRadical K` iff
`(quadraticNormSubgroup (a : K)).index = 1`. -/
theorem mem_kaplanskyRadical_iff_index_eq_one {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔ (quadraticNormSubgroup (a : K)).index = 1 := by
  rw [mem_kaplanskyRadical_iff_quadraticNormSubgroup_eq_top, Subgroup.index_eq_one]

/-- Equivalent characterizations of membership in `kaplanskyRadical K` when `2` is invertible. -/
theorem kaplanskyRadical_tfae (a : Kˣ) :
    [a ∈ kaplanskyRadical K, ∀ b : Kˣ, hilbertSymbol a b = 1, ∀ b : Kˣ, hilbertSymbol b a = 1,
      quadraticNormSubgroup (a : K) = ⊤, (quadraticNormSubgroup (a : K)).index = 1].TFAE := by
  tfae_have 1 ↔ 2 := mem_kaplanskyRadical_iff
  tfae_have 1 ↔ 3 := mem_kaplanskyRadical_iff_forall_left
  tfae_have 1 ↔ 4 := mem_kaplanskyRadical_iff_quadraticNormSubgroup_eq_top
  tfae_have 4 ↔ 5 := Subgroup.index_eq_one.symm
  tfae_finish

variable (K) in
/-- When `2` is invertible in `K`, `-1 ∈ kaplanskyRadical K` iff every `b : Kˣ` is `x ^ 2 + y ^ 2`
in `K`. -/
theorem neg_one_mem_kaplanskyRadical_iff_forall_sum_two_sq :
    (-1 : Kˣ) ∈ kaplanskyRadical K ↔ ∀ b : Kˣ, ∃ x y : K, (b : K) = x ^ 2 + y ^ 2 := by
  rw [mem_kaplanskyRadical_iff]
  refine forall_congr' fun b ↦ ?_
  rw [hilbertSymbol_eq_one_iff]
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, sub_neg_eq_add]

end KaplanskyRadicalCharNeTwo

/-! ### Global bimultiplicativity, Hilbert fields, and square-class pairings -/

/-- A field `K` has bimultiplicative Hilbert symbol if `hilbertSymbol` is multiplicative in its
second argument across `Kˣ`. -/
class IsHilbertBimultiplicative (K : Type*) [Field K] : Prop where
  /-- Multiplicativity of the norm-equation Hilbert symbol in its second argument. -/
  mul_right (a b c : Kˣ) : hilbertSymbol a (b * c) = hilbertSymbol a b * hilbertSymbol a c

/-- Unpacking characterization of `TauCeti.IsHilbertBimultiplicative`. -/
@[simp, grind =] theorem isHilbertBimultiplicative_iff (K : Type*) [Field K] :
    IsHilbertBimultiplicative K ↔
      ∀ a b c : Kˣ, hilbertSymbol a (b * c) = hilbertSymbol a b * hilbertSymbol a c :=
  ⟨fun h ↦ h.mul_right, fun h ↦ ⟨h⟩⟩

section BimultiplicativeGeneral

variable {K : Type*} [Field K]

/-- Over any field `K`, `hilbertSymbol a b = -1` iff `b ∉ quadraticNormSubgroup (a : K)`. -/
theorem hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup (a b : Kˣ) :
    hilbertSymbol a b = -1 ↔ b ∉ quadraticNormSubgroup (a : K) := by
  rw [← Int.units_ne_iff_eq_neg, Ne, hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup]

variable (K) in
/-- `IsHilbertBimultiplicative K` iff `∀ a : Kˣ, (quadraticNormSubgroup (a : K)).index ∣ 2`. -/
theorem isHilbertBimultiplicative_iff_forall_index_dvd_two :
    IsHilbertBimultiplicative K ↔ ∀ a : Kˣ, (quadraticNormSubgroup (a : K)).index ∣ 2 := by
  rw [isHilbertBimultiplicative_iff]
  exact forall_congr' fun a ↦ hilbertSymbol_mul_iff_quadraticNormSubgroup_index_dvd_two a

variable (K) in
/-- `IsHilbertBimultiplicative K` holds iff `hilbertSymbol a b = -1` and `hilbertSymbol a c = -1`
imply `hilbertSymbol a (b * c) = 1`. -/
theorem isHilbertBimultiplicative_iff_neg_one_mul :
    IsHilbertBimultiplicative K ↔
      ∀ a b c : Kˣ, hilbertSymbol a b = -1 → hilbertSymbol a c = -1 →
        hilbertSymbol a (b * c) = 1 := by
  rw [isHilbertBimultiplicative_iff]
  refine ⟨fun h a b c hb hc ↦ by rw [h a b c, hb, hc]; decide, fun h a b c ↦ ?_⟩
  by_cases hb : b ∈ quadraticNormSubgroup (a : K) <;>
    by_cases hc : c ∈ quadraticNormSubgroup (a : K)
  · rw [(hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a (b * c)).mpr
        (Subgroup.mul_mem _ hb hc),
      (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b).mpr hb,
      (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a c).mpr hc, mul_one]
  · have hbc : b * c ∉ quadraticNormSubgroup (a : K) :=
      (Subgroup.mul_mem_cancel_left _ hb).not.mpr hc
    rw [(hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a (b * c)).mpr hbc,
      (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a b).mpr hb,
      (hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a c).mpr hc, one_mul]
  · have hbc : b * c ∉ quadraticNormSubgroup (a : K) :=
      (Subgroup.mul_mem_cancel_right _ hc).not.mpr hb
    rw [(hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a (b * c)).mpr hbc,
      (hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a b).mpr hb,
      (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup a c).mpr hc, mul_one]
  · have hb' := (hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a b).mpr hb
    have hc' := (hilbertSymbol_eq_neg_one_iff_notMem_quadraticNormSubgroup a c).mpr hc
    rw [h a b c hb' hc', hb', hc']; decide

variable [IsHilbertBimultiplicative K]

/-- Over a field with bimultiplicative Hilbert symbol, `hilbertSymbol` is multiplicative in its
second argument. -/
theorem hilbertSymbol_mul_right_of_bimultiplicative (a b c : Kˣ) :
    hilbertSymbol a (b * c) = hilbertSymbol a b * hilbertSymbol a c :=
  IsHilbertBimultiplicative.mul_right a b c

/-- Over a field with bimultiplicative Hilbert symbol, `hilbertSymbol` commutes with integer powers
in its second argument. -/
theorem hilbertSymbol_zpow_right_of_bimultiplicative (a b : Kˣ) (n : ℤ) :
    hilbertSymbol a (b ^ n) = hilbertSymbol a b ^ n :=
  map_zpow ({
    toFun := hilbertSymbol a
    map_one' := hilbertSymbol_one_right a
    map_mul' := hilbertSymbol_mul_right_of_bimultiplicative a } : Kˣ →* ℤˣ) b n

/-- Over a field with bimultiplicative Hilbert symbol, `hilbertSymbol` commutes with natural-number
powers in its second argument. -/
theorem hilbertSymbol_pow_right_of_bimultiplicative (a b : Kˣ) (n : ℕ) :
    hilbertSymbol a (b ^ n) = hilbertSymbol a b ^ n := by
  simpa only [zpow_natCast] using hilbertSymbol_zpow_right_of_bimultiplicative a b n

/-- Over a field with bimultiplicative Hilbert symbol, `hilbertSymbolOnSquareClasses` converts
square-class addition in its second argument into multiplication. -/
theorem hilbertSymbolOnSquareClasses_add_right_of_bimultiplicative (x y z : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses x (y + z) =
      hilbertSymbolOnSquareClasses x y * hilbertSymbolOnSquareClasses x z := by
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y, ← squareClass_toMul_out z,
    ← squareClass_mul]
  simp only [hilbertSymbolOnSquareClasses_squareClass]
  exact hilbertSymbol_mul_right_of_bimultiplicative _ _ _

end BimultiplicativeGeneral

section BimultiplicativeCharNeTwo

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Over a field with `2` invertible and bimultiplicative Hilbert symbol, `hilbertSymbol` is
multiplicative in its first argument. -/
theorem hilbertSymbol_mul_left_of_bimultiplicative [IsHilbertBimultiplicative K] (a b c : Kˣ) :
    hilbertSymbol (a * b) c = hilbertSymbol a c * hilbertSymbol b c := by
  simp only [hilbertSymbol_comm _ c]
  exact hilbertSymbol_mul_right_of_bimultiplicative c a b

/-- Over a field with `2` invertible and bimultiplicative Hilbert symbol, `hilbertSymbol` commutes
with integer powers in its first argument. -/
theorem hilbertSymbol_zpow_left_of_bimultiplicative [IsHilbertBimultiplicative K]
    (a b : Kˣ) (n : ℤ) : hilbertSymbol (a ^ n) b = hilbertSymbol a b ^ n := by
  rw [hilbertSymbol_comm, hilbertSymbol_zpow_right_of_bimultiplicative, hilbertSymbol_comm]

/-- Over a field with `2` invertible and bimultiplicative Hilbert symbol, `hilbertSymbol` commutes
with natural-number powers in its first argument. -/
theorem hilbertSymbol_pow_left_of_bimultiplicative [IsHilbertBimultiplicative K]
    (a b : Kˣ) (n : ℕ) : hilbertSymbol (a ^ n) b = hilbertSymbol a b ^ n := by
  simpa only [zpow_natCast] using hilbertSymbol_zpow_left_of_bimultiplicative a b n

/-- Over a field with `2` invertible and bimultiplicative Hilbert symbol,
`hilbertSymbolOnSquareClasses` converts square-class addition in its first argument into
multiplication. -/
theorem hilbertSymbolOnSquareClasses_add_left_of_bimultiplicative [IsHilbertBimultiplicative K]
    (x y z : SquareClassGroup K) :
    hilbertSymbolOnSquareClasses (x + y) z =
      hilbertSymbolOnSquareClasses x z * hilbertSymbolOnSquareClasses y z := by
  simp only [hilbertSymbolOnSquareClasses_comm _ z]
  exact hilbertSymbolOnSquareClasses_add_right_of_bimultiplicative z x y

variable (K) in
/-- When `2` is invertible, `IsHilbertBimultiplicative K` iff left multiplicativity holds. -/
theorem isHilbertBimultiplicative_iff_mul_left :
    IsHilbertBimultiplicative K ↔
      ∀ a b c : Kˣ, hilbertSymbol (a * b) c = hilbertSymbol a c * hilbertSymbol b c := by
  refine ⟨fun _ a b c ↦ hilbertSymbol_mul_left_of_bimultiplicative a b c, fun h ↦ ⟨fun a b c ↦ ?_⟩⟩
  simp only [hilbertSymbol_comm a]; exact h b c a

variable (K) in
/-- Four-way equivalence for `IsHilbertBimultiplicative K` when `2` is invertible: right
multiplicativity, left multiplicativity, norm index dividing `2`, and product closure of `-1`. -/
theorem isHilbertBimultiplicative_tfae :
    [IsHilbertBimultiplicative K,
      ∀ a b c : Kˣ, hilbertSymbol (a * b) c = hilbertSymbol a c * hilbertSymbol b c,
      ∀ a : Kˣ, (quadraticNormSubgroup (a : K)).index ∣ 2,
      ∀ a b c : Kˣ, hilbertSymbol a b = -1 → hilbertSymbol a c = -1 →
        hilbertSymbol a (b * c) = 1].TFAE := by
  tfae_have 1 ↔ 2 := isHilbertBimultiplicative_iff_mul_left K
  tfae_have 1 ↔ 3 := isHilbertBimultiplicative_iff_forall_index_dvd_two K
  tfae_have 1 ↔ 4 := isHilbertBimultiplicative_iff_neg_one_mul K
  tfae_finish

end BimultiplicativeCharNeTwo

/-! ### Kaplansky–Fröhlich Hilbert fields and square-class bilinear form -/

/-- A Kaplansky–Fröhlich Hilbert field is a field `K` in which every nonsquare unit `a : Kˣ` has
`(quadraticNormSubgroup (a : K)).index = 2`. -/
class IsHilbertField (K : Type*) [Field K] : Prop where
  /-- Every nonsquare unit radicand has quadratic norm subgroup of index `2`. -/
  index_eq_two_of_not_isSquare {a : Kˣ} : ¬ IsSquare a → (quadraticNormSubgroup (a : K)).index = 2

/-- Unpacking characterization of `TauCeti.IsHilbertField`. -/
@[simp, grind =] theorem isHilbertField_iff (K : Type*) [Field K] :
    IsHilbertField K ↔ ∀ a : Kˣ, ¬ IsSquare a → (quadraticNormSubgroup (a : K)).index = 2 :=
  ⟨fun h _ ha ↦ h.index_eq_two_of_not_isSquare ha, fun h ↦ ⟨fun ha ↦ h _ ha⟩⟩

/-- Over a Hilbert field `K`, every nonsquare unit `a : Kˣ` has quadratic norm subgroup of index
`2`. -/
theorem quadraticNormSubgroup_index_eq_two_of_isHilbertField {K : Type*} [Field K]
    [IsHilbertField K] {a : Kˣ} (ha : ¬ IsSquare a) : (quadraticNormSubgroup (a : K)).index = 2 :=
  IsHilbertField.index_eq_two_of_not_isSquare ha

section HilbertFieldCharNeTwo

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Every Hilbert field in which `2` is invertible has bimultiplicative Hilbert symbol. -/
instance instIsHilbertBimultiplicativeOfIsHilbertField [IsHilbertField K] :
    IsHilbertBimultiplicative K := by
  rw [isHilbertBimultiplicative_iff_forall_index_dvd_two]
  intro a
  by_cases ha : IsSquare a
  · rw [mem_kaplanskyRadical_iff_index_eq_one.mp
      (mem_kaplanskyRadical_iff.mpr fun b ↦ hilbertSymbol_eq_one_of_isSquare_left ha b)]
    exact one_dvd 2
  · rw [IsHilbertField.index_eq_two_of_not_isSquare ha]

variable (K) in
/-- When `2` is invertible in `K`, `IsHilbertField K` holds iff `IsHilbertBimultiplicative K` and
`kaplanskyRadical K = Subgroup.square Kˣ`. -/
theorem isHilbertField_iff_bimultiplicative_and_kaplanskyRadical_eq_square :
    IsHilbertField K ↔ IsHilbertBimultiplicative K ∧ kaplanskyRadical K = Subgroup.square Kˣ := by
  constructor
  · intro _
    refine ⟨inferInstance, le_antisymm ?_ (square_le_kaplanskyRadical K)⟩
    intro a ha
    rw [Subgroup.mem_square]
    by_contra hnsq
    have h1 := mem_kaplanskyRadical_iff_index_eq_one.mp ha
    have h2 := IsHilbertField.index_eq_two_of_not_isSquare hnsq
    omega
  · rintro ⟨hbim, hrad⟩
    refine ⟨fun {a} ha ↦ ?_⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp
        ((isHilbertBimultiplicative_iff_forall_index_dvd_two K).mp hbim a) with h1 | h2
    · exact absurd (Subgroup.mem_square.mp (hrad ▸ mem_kaplanskyRadical_iff_index_eq_one.mpr h1)) ha
    · exact h2

variable [IsHilbertBimultiplicative K]

variable (K) in
/-- Over any field `K` with `2` invertible and bimultiplicative Hilbert symbol, translating signs
via `TauCeti.additiveIntUnitsAddEquiv` defines a `ZMod 2`-bilinear form on `SquareClassGroup K`. -/
noncomputable def generalHilbertSymbolForm : LinearMap.BilinForm (ZMod 2) (SquareClassGroup K) :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y ↦ additiveIntUnitsAddEquiv (Additive.ofMul (hilbertSymbolOnSquareClasses x y)))
    (fun x x' y ↦ by
      rw [hilbertSymbolOnSquareClasses_add_left_of_bimultiplicative, ofMul_mul, map_add])
    (fun c x y ↦ by rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp)
    (fun x y y' ↦ by
      rw [hilbertSymbolOnSquareClasses_add_right_of_bimultiplicative, ofMul_mul, map_add])
    (fun c x y ↦ by rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp)

variable (K) in
/-- Defining `LinearMap.mk₂` presentation of `TauCeti.generalHilbertSymbolForm`. -/
theorem generalHilbertSymbolForm_def :
    generalHilbertSymbolForm K =
      LinearMap.mk₂ (ZMod 2)
        (fun x y ↦ additiveIntUnitsAddEquiv (Additive.ofMul (hilbertSymbolOnSquareClasses x y)))
        (fun x x' y ↦ by
          rw [hilbertSymbolOnSquareClasses_add_left_of_bimultiplicative, ofMul_mul, map_add])
        (fun c x y ↦ by rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp)
        (fun x y y' ↦ by
          rw [hilbertSymbolOnSquareClasses_add_right_of_bimultiplicative, ofMul_mul, map_add])
        (fun c x y ↦ by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp) := by rfl

/-- Pointwise evaluation of `TauCeti.generalHilbertSymbolForm` on square classes over a field `K`
with `2` invertible and bimultiplicative Hilbert symbol. -/
@[grind =] theorem generalHilbertSymbolForm_apply (x y : SquareClassGroup K) :
    generalHilbertSymbolForm K x y =
      additiveIntUnitsAddEquiv (Additive.ofMul (hilbertSymbolOnSquareClasses x y)) := by rfl

/-- Evaluation of `TauCeti.generalHilbertSymbolForm` on unit representatives `squareClass a` and
`squareClass b` over a field `K` with `2` invertible and bimultiplicative Hilbert symbol. -/
@[simp, grind =] theorem generalHilbertSymbolForm_squareClass (a b : Kˣ) :
    generalHilbertSymbolForm K (squareClass a) (squareClass b) =
      additiveIntUnitsAddEquiv (Additive.ofMul (hilbertSymbol a b)) := by
  rw [generalHilbertSymbolForm_apply, hilbertSymbolOnSquareClasses_squareClass]

/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol,
`(-1 : ℤˣ) ^ (generalHilbertSymbolForm K x y)` recovers `hilbertSymbolOnSquareClasses x y`. -/
@[simp, grind =] theorem neg_one_uzpow_generalHilbertSymbolForm (x y : SquareClassGroup K) :
    (-1 : ℤˣ) ^ (generalHilbertSymbolForm K x y) = hilbertSymbolOnSquareClasses x y := by
  rw [eq_comm, eq_neg_one_uzpow_iff, generalHilbertSymbolForm_apply]; simp

/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol,
`generalHilbertSymbolForm K x y = 0` iff `hilbertSymbolOnSquareClasses x y = 1`. -/
theorem generalHilbertSymbolForm_eq_zero_iff (x y : SquareClassGroup K) :
    generalHilbertSymbolForm K x y = 0 ↔ hilbertSymbolOnSquareClasses x y = 1 := by
  rw [← neg_one_uzpow_generalHilbertSymbolForm, neg_one_uzpow_eq_one_iff]

/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol,
`generalHilbertSymbolForm K x y = 1` iff `hilbertSymbolOnSquareClasses x y = -1`. -/
theorem generalHilbertSymbolForm_eq_one_iff (x y : SquareClassGroup K) :
    generalHilbertSymbolForm K x y = 1 ↔ hilbertSymbolOnSquareClasses x y = -1 := by
  rw [← Int.units_ne_iff_eq_neg, Ne, ← generalHilbertSymbolForm_eq_zero_iff]
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (generalHilbertSymbolForm K x y) with h | h <;>
    simp [h]

variable (K) in
/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol, the `ZMod 2`-bilinear
form `generalHilbertSymbolForm K` is symmetric. -/
theorem isSymm_generalHilbertSymbolForm : (generalHilbertSymbolForm K).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
    rw [generalHilbertSymbolForm_apply, generalHilbertSymbolForm_apply,
      hilbertSymbolOnSquareClasses_comm]

variable (K) in
/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol,
`(generalHilbertSymbolForm K).Nondegenerate` iff `kaplanskyRadical K = Subgroup.square Kˣ`. -/
theorem nondegenerate_generalHilbertSymbolForm_iff_kaplanskyRadical_eq_square :
    (generalHilbertSymbolForm K).Nondegenerate ↔ kaplanskyRadical K = Subgroup.square Kˣ := by
  constructor
  · intro hnd
    refine le_antisymm ?_ (square_le_kaplanskyRadical K)
    intro a ha
    rw [Subgroup.mem_square, ← squareClass_eq_zero_iff]
    refine hnd.1 (squareClass a) fun y ↦ ?_
    rw [← squareClass_toMul_out y, generalHilbertSymbolForm_eq_zero_iff,
      hilbertSymbolOnSquareClasses_squareClass]
    exact mem_kaplanskyRadical_iff.mp ha _
  · intro hrad
    have hleft : (generalHilbertSymbolForm K).SeparatingLeft := fun x hx ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : Kˣ, squareClass a = x :=
        ⟨Additive.toMul (Quotient.out x), squareClass_toMul_out x⟩
      rw [squareClass_eq_zero_iff, ← Subgroup.mem_square, ← hrad, mem_kaplanskyRadical_iff]
      intro b
      have h0 := hx (squareClass b)
      rwa [generalHilbertSymbolForm_eq_zero_iff, hilbertSymbolOnSquareClasses_squareClass] at h0
    exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (isSymm_generalHilbertSymbolForm K).eq x y ▸ hy x⟩

variable (K) in
/-- Over a field `K` with `2` invertible and bimultiplicative Hilbert symbol,
`(generalHilbertSymbolForm K).Nondegenerate` iff `IsHilbertField K`. -/
theorem nondegenerate_generalHilbertSymbolForm_iff :
    (generalHilbertSymbolForm K).Nondegenerate ↔ IsHilbertField K := by
  rw [nondegenerate_generalHilbertSymbolForm_iff_kaplanskyRadical_eq_square,
    isHilbertField_iff_bimultiplicative_and_kaplanskyRadical_eq_square]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

end HilbertFieldCharNeTwo

/-! ### Concrete instances and separation witnesses -/

section ConcreteInstances

/-- Every finite field (of arbitrary characteristic) has bimultiplicative Hilbert symbol. -/
instance instIsHilbertBimultiplicativeOfFinite {K : Type*} [Field K] [Finite K] :
    IsHilbertBimultiplicative K := ⟨fun a b c ↦ by simp⟩

/-- Every algebraically closed field (of arbitrary characteristic) is a Hilbert field. -/
instance instIsHilbertFieldOfIsAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    IsHilbertField K :=
  ⟨fun {a} ha ↦ absurd (Units.isSquare_coe_iff.mp (IsAlgClosed.isSquare (a : K))) ha⟩

/-- Every algebraically closed field has bimultiplicative Hilbert symbol. -/
instance instIsHilbertBimultiplicativeOfIsAlgClosed {K : Type*} [Field K] [IsAlgClosed K] :
    IsHilbertBimultiplicative K := ⟨fun a b c ↦ by simp [hilbertSymbol_eq_one_of_isAlgClosed]⟩

/-- Every nonarchimedean local field in which `2` is invertible is a Hilbert field. -/
instance instIsHilbertFieldOfIsNonarchimedeanLocalField {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Invertible (2 : K)] :
    IsHilbertField K :=
  ⟨fun ha ↦ quadraticNormSubgroup_index_eq_two_of_not_isSquare (Invertible.ne_zero (2 : K)) ha⟩

/-- Kaplansky's radical of `ℝ` equals the subgroup of positive real squares `Subgroup.square ℝˣ`. -/
theorem kaplanskyRadical_real : kaplanskyRadical ℝ = Subgroup.square ℝˣ := by
  refine le_antisymm ?_ (square_le_kaplanskyRadical ℝ)
  intro b hb
  rw [Subgroup.mem_square]
  by_contra hnsq
  obtain ⟨a, ha⟩ := exists_hilbertSymbol_real_eq_neg_one hnsq
  rw [mem_kaplanskyRadical_iff_forall_left.mp hb a] at ha
  exact absurd ha (by decide)

/-- A real unit belongs to `kaplanskyRadical ℝ` if and only if it is strictly positive. -/
theorem mem_kaplanskyRadical_real_iff (a : ℝˣ) : a ∈ kaplanskyRadical ℝ ↔ 0 < (a : ℝ) := by
  refine ⟨fun ha ↦ ?_, fun hpos ↦ mem_kaplanskyRadical_iff_forall_left.mpr fun b ↦
    (hilbertSymbol_real_eq_one_iff b a).mpr (Or.inr hpos)⟩
  rcases (hilbertSymbol_real_eq_one_iff (-1 : ℝˣ) a).mp
      (mem_kaplanskyRadical_iff_forall_left.mp ha (-1)) with hneg | hpos
  · norm_num at hneg
  · exact hpos

/-- The field `ℝ` of real numbers is a Hilbert field. -/
instance instIsHilbertFieldReal : IsHilbertField ℝ := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have : IsHilbertBimultiplicative ℝ := ⟨hilbertSymbol_real_mul_right⟩
  exact (isHilbertField_iff_bimultiplicative_and_kaplanskyRadical_eq_square ℝ).mpr
    ⟨inferInstance, kaplanskyRadical_real⟩

/-- Kaplansky's radical `kaplanskyRadical ℝ = Subgroup.square ℝˣ` has index `2` in `ℝˣ`. -/
theorem kaplanskyRadical_real_index : (kaplanskyRadical ℝ).index = 2 := by
  rw [kaplanskyRadical_real, Subgroup.index_eq_two_iff]
  have hsq : ∀ u : ℝˣ, u ∈ Subgroup.square ℝˣ ↔ 0 < (u : ℝ) := fun u ↦ by
    rw [← kaplanskyRadical_real, mem_kaplanskyRadical_real_iff]
  refine ⟨-1, fun b ↦ ?_⟩
  rw [hsq, hsq, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_pos, xor_iff_iff_not]
  exact ⟨fun h1 h2 ↦ lt_asymm h1 h2, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) b.ne_zero⟩

/-- The finite field `ZMod 3` has bimultiplicative Hilbert symbol. -/
theorem isHilbertBimultiplicative_zmod_three : IsHilbertBimultiplicative (ZMod 3) := inferInstance

/-- Over `ZMod 3`, `kaplanskyRadical (ZMod 3) = ⊤ ≠ Subgroup.square (ZMod 3)ˣ`. -/
theorem kaplanskyRadical_zmod_three_ne_square :
    kaplanskyRadical (ZMod 3) ≠ Subgroup.square (ZMod 3)ˣ := by
  rw [kaplanskyRadical_eq_top_of_finite, ← quadraticNormSubgroup_zero_zmod_three]
  exact quadraticNormSubgroup_zero_zmod_three_ne_top.symm

/-- The finite field `ZMod 3` is not a Hilbert field, separating `IsHilbertBimultiplicative` from
`IsHilbertField` in characteristic `≠ 2`. -/
theorem not_isHilbertField_zmod_three : ¬ IsHilbertField (ZMod 3) := by
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide)
  rw [isHilbertField_iff_bimultiplicative_and_kaplanskyRadical_eq_square]
  exact fun h ↦ kaplanskyRadical_zmod_three_ne_square h.2

private lemma not_exists_nat_sq_add_sq_eq_mul_sq {n p : ℕ} (hp : p.Prime)
    (hmod : ∀ a b : ZMod p, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0)
    (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n) :
    ∀ c : ℕ, 0 < c → ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ n * c ^ 2 := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc a b hab
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    have hcast : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      simpa [hn0] using congr_arg (Nat.cast : ℕ → ZMod p) hab
    obtain ⟨ha0, hb0⟩ := hmod a b hcast
    obtain ⟨a', rfl⟩ := (ZMod.natCast_eq_zero_iff a p).mp ha0
    obtain ⟨b', rfl⟩ := (ZMod.natCast_eq_zero_iff b p).mp hb0
    obtain ⟨m, rfl⟩ := hdvd
    have hpm : ¬ p ∣ m := fun ⟨k, hk⟩ ↦ hndvd ⟨k, by rw [hk]; ring⟩
    have hdiv : p * (a' ^ 2 + b' ^ 2) = m * c ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hab)
    have hp_c : p ∣ c :=
      hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ⟨a' ^ 2 + b' ^ 2, hdiv.symm⟩).resolve_left hpm)
    obtain ⟨c', rfl⟩ := hp_c
    have hc'0 : 0 < c' := Nat.pos_of_mul_pos_left hc
    exact ih c' (lt_mul_of_one_lt_left hc'0 hp.one_lt) hc'0 a' b'
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linear_combination hab))

private lemma hilbertSymbol_neg_one_nat_rat_eq_neg_one {n : ℕ} (hn : (n : ℚ) ≠ 0)
    {p : ℕ} (hp : p.Prime) (hmod : ∀ a b : ZMod p, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0)
    (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n) :
    hilbertSymbol (-1 : ℚˣ) (Units.mk0 (n : ℚ) hn) = -1 := by
  rw [hilbertSymbol_eq_neg_one_iff]
  rintro ⟨x, y, hxy⟩
  refine not_exists_nat_sq_add_sq_eq_mul_sq hp hmod hdvd hndvd
    (x.den * y.den) (mul_pos x.pos y.pos) (x.num.natAbs * y.den) (y.num.natAbs * x.den) ?_
  apply Nat.cast_injective (R := ℚ)
  push_cast
  have hx : (x.num.natAbs : ℚ) ^ 2 = (x.num : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hy : (y.num.natAbs : ℚ) ^ 2 = (y.num : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hxd : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
  have hyd : y * (y.den : ℚ) = y.num := Rat.mul_den_eq_num y
  simp only [Units.val_mk0, Units.val_neg, Units.val_one] at hxy
  linear_combination (y.den : ℚ) ^ 2 * hx + (x.den : ℚ) ^ 2 * hy
    - ((x * x.den + x.num) * y.den ^ 2) * hxd - ((y * y.den + y.num) * x.den ^ 2) * hyd
    - (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * hxy

/-- Over `ℚ`, `hilbertSymbol (-1) 3 = -1` since `3` is not a sum of two rational squares. -/
theorem hilbertSymbol_neg_one_three_rat :
    hilbertSymbol (-1 : ℚˣ) (Units.mk0 3 (by norm_num)) = -1 :=
  hilbertSymbol_neg_one_nat_rat_eq_neg_one (n := 3) (by norm_num) Nat.prime_three
    (by decide) (by decide) (by decide)

/-- Over `ℚ`, `hilbertSymbol (-1) 7 = -1` since `7` is not a sum of two rational squares. -/
theorem hilbertSymbol_neg_one_seven_rat :
    hilbertSymbol (-1 : ℚˣ) (Units.mk0 7 (by norm_num)) = -1 :=
  hilbertSymbol_neg_one_nat_rat_eq_neg_one (n := 7) (by norm_num) Nat.prime_seven
    (by decide) (by decide) (by decide)

/-- Over `ℚ`, `hilbertSymbol (-1) 21 = -1` since `21` is not a sum of two rational squares. -/
theorem hilbertSymbol_neg_one_twentyOne_rat :
    hilbertSymbol (-1 : ℚˣ) (Units.mk0 21 (by norm_num)) = -1 :=
  hilbertSymbol_neg_one_nat_rat_eq_neg_one (n := 21) (by norm_num) Nat.prime_three
    (by decide) (by decide) (by decide)

/-- The field `ℚ` does not have bimultiplicative Hilbert symbol, since `(-1, 3)_ℚ = (-1, 7)_ℚ =
(-1, 21)_ℚ = -1`. -/
theorem not_isHilbertBimultiplicative_rat : ¬ IsHilbertBimultiplicative ℚ := by
  intro h
  have hmul := h.mul_right (-1 : ℚˣ) (Units.mk0 3 (by norm_num)) (Units.mk0 7 (by norm_num))
  have hprod : Units.mk0 (3 : ℚ) (by norm_num) * Units.mk0 7 (by norm_num) =
      Units.mk0 21 (by norm_num) := Units.ext (by norm_num)
  rw [hprod, hilbertSymbol_neg_one_twentyOne_rat, hilbertSymbol_neg_one_three_rat,
    hilbertSymbol_neg_one_seven_rat] at hmul
  exact absurd hmul (by decide)

/-- The field `ℚ` of rational numbers is not a Hilbert field. -/
theorem not_isHilbertField_rat : ¬ IsHilbertField ℚ := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact fun _ ↦ not_isHilbertBimultiplicative_rat inferInstance

end ConcreteInstances

end TauCeti

end

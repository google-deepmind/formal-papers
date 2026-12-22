module

public import PaperLib.Algebra.QuadraticAlgebra.Galois
public import PaperLib.Algebra.QuadraticAlgebra.NormForm
public import PaperLib.Algebra.QuadraticAlgebra.Polynomial
public import PaperLib.Algebra.QuadraticAlgebra.Structure
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix

import TauCeti.Algebra.QuadraticAlgebra.Trichotomy
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# General Quadratic Algebras over Finite Fields

Finite-field theory of `QuadraticAlgebra F a b = F[X] / (X ^ 2 - b X - a)` in arbitrary
characteristic (including characteristic-`2` Artin–Schreier extensions, where `b ≠ 0` replaces the
odd-characteristic `b = 0` reduction):

1. **Discriminant dichotomy and uniqueness of finite quadratic field extensions
**: over any finite
   field `F` (including characteristic `2`), `QuadraticAlgebra F a b ≃ₐ[F] DualNumber F` iff
   `discr a b = 0`; when `discr a b ≠ 0`, the algebra either splits as `F × F` or is a field; and
   any two quadratic field extensions `QuadraticAlgebra F a b` and `QuadraticAlgebra F a' b'` are
   `F`-algebra isomorphic (`nonempty_algEquiv_of_isField_finite`).
2. **General `(a, b)` Frobenius**: in the inert/field
   regime, `FiniteField.frobeniusAlgHom = starAlgEquiv.toAlgHom`, `z ^ q = star z`,
   `(z ^ q) ^ q = z`, fixed locus `F` (`z.im = 0`), `trace z = z + z ^ q`,
   `norm z = z * z ^ q = z ^ (q + 1)`, and `b ≠ 0` in characteristic `2`; in the split regime,
   `z ^ q = z` characterizes splitting; in the ramified regime,
   `z ^ q = algebraMap F _ (e z).fst`.
3. **Norm and trace surjectivity**: over a finite
   field `F`, `norm` and `Units.map norm` are surjective iff
   `IsReduced (QuadraticAlgebra F a b) ∨ Even (Nat.card F)`; over any field `K`, `trace` is
   surjective iff `(2: K) ≠ 0 ∨ b ≠ 0` (over `[CommRing R]` iff `IsCoprime 2 b`).
4. **Unit, unitary, and `periodMatrixGroup` orders**:
   identifications and exact cardinalities across the inert, split, and ramified regimes.
5. **Witnesses**: Artin–Schreier `(1, 1)` over `ZMod 2`,
   ramified `(0, 0)` over `ZMod 2` and `ZMod 3`, inert `(-1, 0)` over `ZMod 3`, and split `(1, 0)`
   over `ZMod 5`.

## Main declarations

- `QuadraticAlgebra.nonempty_algEquiv_dualNumber_iff_discr_eq_zero_finite`,
  `QuadraticAlgebra.nonempty_algEquiv_prod_or_isField_of_discr_ne_zero_finite`,
  `QuadraticAlgebra.discr_ne_zero_of_isField_finite`,
  `QuadraticAlgebra.nonempty_algEquiv_of_isField_finite`: finite-field discriminant dichotomy and
  uniqueness of quadratic field extensions.
- `QuadraticAlgebra.frobeniusAlgHom_eq_starAlgEquiv_of_isField`,
  `QuadraticAlgebra.ne_zero_b_of_isField_of_char_two`,
  `QuadraticAlgebra.b_ne_zero_or_two_ne_zero_of_isField`,
  `QuadraticAlgebra.pow_card_eq_star_of_isField`, `QuadraticAlgebra.pow_card_pow_card_of_isField`,
  `QuadraticAlgebra.pow_card_eq_self_iff_im_eq_zero_of_isField`,
  `QuadraticAlgebra.pow_card_eq_self_iff_mem_range_of_isField`,
  `QuadraticAlgebra.setOf_pow_card_eq_self_of_isField`,
  `QuadraticAlgebra.algebraMap_trace_eq_add_pow_card_of_isField`,
  `QuadraticAlgebra.algebraMap_norm_eq_mul_pow_card_of_isField`,
  `QuadraticAlgebra.algebraMap_norm_eq_pow_card_add_one_of_isField`,
  `QuadraticAlgebra.pow_card_eq_self_of_split`,
  `QuadraticAlgebra.pow_card_eq_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.pow_card_eq_re_add_r_mul_im_of_double_root`,
  `QuadraticAlgebra.forall_pow_card_eq_self_iff_split`: general `(a, b)` Frobenius identities.
- `QuadraticAlgebra.norm_units_surjective_of_isField`,
  `QuadraticAlgebra.norm_surjective_of_isField`,
  `QuadraticAlgebra.norm_units_surjective_of_algEquiv_prod`,
  `QuadraticAlgebra.norm_surjective_of_algEquiv_prod`,
  `QuadraticAlgebra.norm_surjective_iff_forall_isSquare_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.norm_surjective_of_algEquiv_dualNumber_iff`,
  `QuadraticAlgebra.norm_units_surjective_of_algEquiv_dualNumber_iff`,
  `QuadraticAlgebra.norm_surjective_iff`, `QuadraticAlgebra.unitsMap_norm_surjective_iff`,
  `QuadraticAlgebra.trace_surjective_iff_isCoprime`, `QuadraticAlgebra.trace_surjective_iff`:
  norm and trace surjectivity criteria.
- `QuadraticAlgebra.unitsMulEquivProdOfAlgEquivProd`,
  `QuadraticAlgebra.unitaryMulEquivUnitsOfAlgEquivProd`,
  `QuadraticAlgebra.unitsMulEquivDualNumberOfAlgEquivDualNumber`,
  `QuadraticAlgebra.unitaryMulEquivOfAlgEquivDualNumber`,
  `QuadraticAlgebra.card_unitary_of_isField`, `QuadraticAlgebra.card_unitary_of_algEquiv_prod`,
  `QuadraticAlgebra.card_unitary_of_algEquiv_dualNumber_of_even`,
  `QuadraticAlgebra.card_unitary_of_algEquiv_dualNumber_of_odd`,
  `QuadraticAlgebra.card_units_of_isField`, `QuadraticAlgebra.card_units_of_algEquiv_prod`,
  `QuadraticAlgebra.card_units_of_algEquiv_dualNumber`,
  `QuadraticAlgebra.card_periodMatrixGroup_of_isField`,
  `QuadraticAlgebra.card_periodMatrixGroup_of_algEquiv_prod`,
  `QuadraticAlgebra.card_periodMatrixGroup_of_algEquiv_dualNumber`: unit, unitary, and
  period-matrix group identifications and orders.
- `QuadraticAlgebra.zmodTwo_artinSchreier_witness`, `QuadraticAlgebra.zmodTwo_ramified_witness`,
  `QuadraticAlgebra.zmodThree_ramified_witness`, `QuadraticAlgebra.zmodThree_inert_witness`,
  `QuadraticAlgebra.zmodFive_split_witness`: finite-field separation and boundary witnesses.
-/

public section

open DualNumber TrivSqZeroExt

namespace QuadraticAlgebra

/-! ### 1. Finite-field discriminant dichotomy and general `(a, b)` Frobenius -/

section DichotomyFinite

variable {F : Type*} [Field F] [Finite F]

/-- Over any finite field `F` (of arbitrary characteristic), `QuadraticAlgebra F a b` is
`F`-algebra isomorphic to `DualNumber F` if and only if `discr a b = 0`. -/
theorem nonempty_algEquiv_dualNumber_iff_discr_eq_zero_finite (a b : F) :
    Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F) ↔ discr a b = 0 := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    rw [discr_of_char_two, sq_eq_zero_iff, nonempty_algEquiv_dualNumber_iff_of_char_two]
    exact ⟨And.left, fun hb ↦
      ⟨hb, FiniteField.isSquare_of_char_two (ringChar.eq_iff.mpr inferInstance) a⟩⟩
  · have : NeZero (2 : F) := ⟨h2⟩
    exact nonempty_algEquiv_dualNumber_iff_discr_eq_zero

/-- Over a finite field `F`, whenever `discr a b ≠ 0`, `QuadraticAlgebra F a b` either splits as
`F × F` or is a field. -/
theorem nonempty_algEquiv_prod_or_isField_of_discr_ne_zero_finite {a b : F}
    (hd : discr a b ≠ 0) :
    Nonempty (QuadraticAlgebra F a b ≃ₐ[F] F × F) ∨ IsField (QuadraticAlgebra F a b) := by
  rcases trichotomy_general a b with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hd ((nonempty_algEquiv_dualNumber_iff_discr_eq_zero_finite a b).mp h))

/-- If `QuadraticAlgebra F a b` is a field over a finite field `F`, then `discr a b ≠ 0`. -/
theorem discr_ne_zero_of_isField_finite {a b : F} (hfield : IsField (QuadraticAlgebra F a b)) :
    discr a b ≠ 0 := fun hd ↦
  not_isField_of_nonempty_algEquiv_dualNumber
    ((nonempty_algEquiv_dualNumber_iff_discr_eq_zero_finite a b).mpr hd) hfield

end DichotomyFinite

section FrobeniusAlgHom

variable {F : Type*} [Field F] [Fintype F] {a b : F}

/-- Over a finite field `F` of arbitrary characteristic (including characteristic-`2` Artin–Schreier
extensions), whenever `QuadraticAlgebra F a b` is a field, `FiniteField.frobeniusAlgHom` coincides
with quadratic conjugation `starAlgEquiv`. -/
theorem frobeniusAlgHom_eq_starAlgEquiv_of_isField (hf : IsField (QuadraticAlgebra F a b)) :
    FiniteField.frobeniusAlgHom F (QuadraticAlgebra F a b) =
      (starAlgEquiv : QuadraticAlgebra F a b ≃ₐ[F] QuadraticAlgebra F a b).toAlgHom := by
  let : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp hf⟩
  rcases algHom_eq_id_or_starAlgEquiv_of_discr_ne_zero (discr_ne_zero_of_isField_finite hf)
      (FiniteField.frobeniusAlgHom F (QuadraticAlgebra F a b)) with h | h
  · exfalso
    have hω : (ω : QuadraticAlgebra F a b) ^ Fintype.card F = ω := by
      simpa [FiniteField.frobeniusAlgHom_apply] using DFunLike.congr_fun h ω
    rw [← Nat.card_eq_fintype_card,
      TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap] at hω
    rcases hω with ⟨r, hr⟩
    have him : (0 : F) = 1 := by
      simpa only [algebraMap_im, im_omega] using congrArg (im (R := F) (a := a) (b := b)) hr
    exact zero_ne_one him
  · exact h

end FrobeniusAlgHom

section FrobeniusFinite

variable {F : Type*} [Field F] [Finite F] {a b : F}

private lemma add_pow_of_sq_zero {A : Type*} [CommRing A] (u : A) {v : A} (hv : v ^ 2 = 0) :
    ∀ n : ℕ, (u + v) ^ n = u ^ n + n • (u ^ (n - 1) * v)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := add_pow_of_sq_zero u hv (n + 1)
    simp only [Nat.add_sub_cancel] at ih
    have h1 : ((n + 1) • (u ^ n * v)) * u = (n + 1) • (u ^ (n + 1) * v) := by
      rw [smul_mul_assoc, mul_right_comm, ← pow_succ]
    have h2 : ((n + 1) • (u ^ n * v)) * v = 0 := by
      rw [smul_mul_assoc, mul_assoc, ← sq, hv, mul_zero, smul_zero]
    rw [pow_succ, ih, add_mul, mul_add, mul_add, h1, h2, add_zero, ← pow_succ, add_assoc,
      add_comm (u ^ (n + 1) * v), ← succ_nsmul]
    rfl

/-- Over a finite field `F` of characteristic `2`, if `QuadraticAlgebra F a b` is a field then
necessarily `b ≠ 0` (every quadratic field extension of a finite field of characteristic `2` is
separable of Artin–Schreier type). -/
theorem ne_zero_b_of_isField_of_char_two [CharP F 2] (hf : IsField (QuadraticAlgebra F a b)) :
    b ≠ 0 := by
  intro hb
  have hchar : ringChar F = 2 := (ringChar.eq_iff (R := F) (p := 2)).mpr inferInstance
  obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hchar a
  exact isField_iff_forall_sq_ne.mp hf r (by rw [sq, ← hr, hb, zero_mul, add_zero])

/-- Over any finite field `F`, if `QuadraticAlgebra F a b` is a field, then either `b ≠ 0` or
`(2 : F) ≠ 0`, ensuring quadratic conjugation is nontrivial. -/
theorem b_ne_zero_or_two_ne_zero_of_isField (hf : IsField (QuadraticAlgebra F a b)) :
    b ≠ 0 ∨ (2 : F) ≠ 0 := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := ringChar.eq_iff.mp (by by_contra hne; exact Ring.two_ne_zero hne h2)
    exact Or.inl (ne_zero_b_of_isField_of_char_two hf)
  · exact Or.inr h2

/-- **General Frobenius in the inert/field regime**: over any finite field `F` (of arbitrary
characteristic) with `q = Nat.card F`, whenever `QuadraticAlgebra F a b` is a field,
`z ^ q = star z` for all `z`. -/
theorem pow_card_eq_star_of_isField (hf : IsField (QuadraticAlgebra F a b))
    (z : QuadraticAlgebra F a b) :
    z ^ Nat.card F = star z := by
  let : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, ← FiniteField.frobeniusAlgHom_apply F,
    frobeniusAlgHom_eq_starAlgEquiv_of_isField hf]
  simp [starAlgEquiv_apply]

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the `q`-th power map is an involution. -/
theorem pow_card_pow_card_of_isField (hf : IsField (QuadraticAlgebra F a b))
    (z : QuadraticAlgebra F a b) : (z ^ Nat.card F) ^ Nat.card F = z := by
  rw [pow_card_eq_star_of_isField hf, pow_card_eq_star_of_isField hf, star_star]

/-- In a finite quadratic field `QuadraticAlgebra F a b` (all characteristics, including
characteristic `2`), `z ^ Nat.card F = z` if and only if `z.im = 0`. -/
theorem pow_card_eq_self_iff_im_eq_zero_of_isField (hf : IsField (QuadraticAlgebra F a b))
    {z : QuadraticAlgebra F a b} :
    z ^ Nat.card F = z ↔ z.im = 0 := by
  rw [pow_card_eq_star_of_isField hf]
  exact star_eq_self_iff_im_eq_zero (IsRegular.of_ne_zero (discr_ne_zero_of_isField_finite hf)) z

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the fixed points of `z ↦ z ^ Nat.card F`
are exactly the scalars `Set.range (algebraMap F _)`. -/
theorem pow_card_eq_self_iff_mem_range_of_isField (hf : IsField (QuadraticAlgebra F a b))
    {z : QuadraticAlgebra F a b} :
    z ^ Nat.card F = z ↔ z ∈ Set.range (algebraMap F (QuadraticAlgebra F a b)) := by
  rw [pow_card_eq_self_iff_im_eq_zero_of_isField hf]
  refine ⟨fun him ↦ ⟨z.re, by ext <;> simp [him]⟩, ?_⟩
  rintro ⟨r, rfl⟩
  simp

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the fixed-point set of `z ↦ z ^ q`
equals `Set.range (algebraMap F _)`. -/
theorem setOf_pow_card_eq_self_of_isField (a b : F) (hf : IsField (QuadraticAlgebra F a b)) :
    {z : QuadraticAlgebra F a b | z ^ Nat.card F = z} =
      Set.range (algebraMap F (QuadraticAlgebra F a b)) := by
  ext z
  exact pow_card_eq_self_iff_mem_range_of_isField hf

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the trace satisfies
`algebraMap F _ (trace z) = z + z ^ Nat.card F`. -/
theorem algebraMap_trace_eq_add_pow_card_of_isField (hf : IsField (QuadraticAlgebra F a b))
    (z : QuadraticAlgebra F a b) : algebraMap F _ (trace z) = z + z ^ Nat.card F := by
  rw [pow_card_eq_star_of_isField hf, algebraMap_trace_eq_add_star]

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the norm satisfies
`algebraMap F _ (norm z) = z * z ^ Nat.card F`. -/
theorem algebraMap_norm_eq_mul_pow_card_of_isField (hf : IsField (QuadraticAlgebra F a b))
    (z : QuadraticAlgebra F a b) : algebraMap F _ (norm z) = z * z ^ Nat.card F := by
  rw [pow_card_eq_star_of_isField hf, algebraMap_norm_eq_mul_star]

/-- In a finite quadratic field `QuadraticAlgebra F a b`, the norm satisfies
`algebraMap F _ (norm z) = z ^ (Nat.card F + 1)`. -/
theorem algebraMap_norm_eq_pow_card_add_one_of_isField (hf : IsField (QuadraticAlgebra F a b))
    (z : QuadraticAlgebra F a b) : algebraMap F _ (norm z) = z ^ (Nat.card F + 1) := by
  rw [pow_add, pow_one, mul_comm, algebraMap_norm_eq_mul_pow_card_of_isField hf]

/-- **General Frobenius in the split regime**: whenever `QuadraticAlgebra F a b ≃ₐ[F] F × F`
exists (over a finite field `F` of arbitrary characteristic), `z ^ Nat.card F = z` for all `z`. -/
theorem pow_card_eq_self_of_split (h : Nonempty (QuadraticAlgebra F a b ≃ₐ[F] F × F))
    (z : QuadraticAlgebra F a b) : z ^ Nat.card F = z := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨e⟩ := h
  apply e.injective
  rw [map_pow, Nat.card_eq_fintype_card]
  ext <;> simp [FiniteField.pow_card]

/-- **General Frobenius in the ramified regime**: for any `e : QuadraticAlgebra F a b ≃ₐ[F]
DualNumber F` over a finite field `F`, the `Nat.card F`-th power kills the nilpotent component and
projects onto `algebraMap F _ (e z).fst`. -/
theorem pow_card_eq_of_algEquiv_dualNumber
    (e : QuadraticAlgebra F a b ≃ₐ[F] DualNumber F) (z : QuadraticAlgebra F a b) :
    z ^ Nat.card F = algebraMap F (QuadraticAlgebra F a b) (e z).fst := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _, n, _, hcard⟩ := FiniteField.card' F
  have hcast : (Nat.card F : F) = 0 := by
    rw [Nat.card_eq_fintype_card, hcard, Nat.cast_pow, CharP.cast_eq_zero, zero_pow n.ne_zero]
  apply e.injective
  rw [map_pow, AlgEquiv.commutes]
  have hw : e z = inl (e z).fst + inr (e z).snd := by ext <;> simp
  have hv : (inr (e z).snd : DualNumber F) ^ 2 = 0 := by ext <;> simp [sq]
  calc (e z) ^ Nat.card F
      = (inl (e z).fst + inr (e z).snd) ^ Nat.card F := congrArg (· ^ Nat.card F) hw
    _ = inl (e z).fst ^ Nat.card F +
        Nat.card F • (inl (e z).fst ^ (Nat.card F - 1) * inr (e z).snd) :=
      add_pow_of_sq_zero _ hv (Nat.card F)
    _ = inl ((e z).fst ^ Nat.card F) := by
      rw [← Nat.cast_smul_eq_nsmul F, hcast, zero_smul, add_zero, TrivSqZeroExt.inl_pow]
    _ = algebraMap F (DualNumber F) (e z).fst := by
      rw [Nat.card_eq_fintype_card, FiniteField.pow_card, TrivSqZeroExt.algebraMap_eq_inl]

/-- Explicit coordinate specialization of Frobenius at a double root `X ^ 2 - b X - a = (X - r) ^ 2`
over a finite field `F`: `z ^ Nat.card F = algebraMap F _ (z.re + r * z.im)`. -/
theorem pow_card_eq_re_add_r_mul_im_of_double_root (r : F) (ha : a = -r ^ 2) (hb : b = 2 * r)
    (z : QuadraticAlgebra F a b) :
    z ^ Nat.card F = algebraMap F (QuadraticAlgebra F a b) (z.re + r * z.im) := by
  simpa using pow_card_eq_of_algEquiv_dualNumber (algEquivDualNumberOfDoubleRoot r ha hb) z

/-- Over a finite field `F` (of arbitrary characteristic), `z ^ Nat.card F = z` holds for every
element `z : QuadraticAlgebra F a b` if and only if `QuadraticAlgebra F a b` splits as `F × F`. -/
theorem forall_pow_card_eq_self_iff_split :
    (∀ z : QuadraticAlgebra F a b, z ^ Nat.card F = z) ↔
      Nonempty (QuadraticAlgebra F a b ≃ₐ[F] F × F) := by
  refine ⟨fun hall ↦ ?_, pow_card_eq_self_of_split⟩
  rcases trichotomy_general a b with hsplit | hfield | hdual
  · exact hsplit
  · exfalso
    have him := (pow_card_eq_self_iff_im_eq_zero_of_isField hfield).mp (hall ω)
    exact one_ne_zero (by simpa only [im_omega] using him)
  · exfalso
    obtain ⟨e⟩ := hdual
    have hpow := hall (e.symm ε)
    rw [pow_card_eq_of_algEquiv_dualNumber e] at hpow
    have h0 : (e.symm ε : QuadraticAlgebra F a b) = 0 := by simpa using hpow.symm
    exact DualNumber.eps_ne_zero (by simpa using congrArg e h0)

/-- **Uniqueness of finite quadratic field extensions**: over a finite field `F`, any two
quadratic field extensions `QuadraticAlgebra F a b` and `QuadraticAlgebra F a' b'` are
`F`-algebra isomorphic. -/
theorem nonempty_algEquiv_of_isField_finite {a' b' : F}
    (h1 : IsField (QuadraticAlgebra F a b)) (h2 : IsField (QuadraticAlgebra F a' b')) :
    Nonempty (QuadraticAlgebra F a b ≃ₐ[F] QuadraticAlgebra F a' b') := by
  open Polynomial in
  let : Fintype F := Fintype.ofFinite F
  have : Finite (QuadraticAlgebra F a b) := (equivProd a b).finite_iff.mpr inferInstance
  have : Finite (QuadraticAlgebra F a' b') := (equivProd a' b').finite_iff.mpr inferInstance
  let : Fintype (QuadraticAlgebra F a b) := Fintype.ofFinite _
  let : Fintype (QuadraticAlgebra F a' b') := Fintype.ofFinite _
  have hdvd : defPoly a b ∣ X ^ (Fintype.card F ^ 2) - X := by
    rw [← aeval_omega_eq_zero_iff]
    let : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp h1⟩
    have hcard1 : Fintype.card (QuadraticAlgebra F a b) = Fintype.card F ^ 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_eq, Nat.card_eq_fintype_card]
    have hpow : (ω : QuadraticAlgebra F a b) ^ (Fintype.card F ^ 2) = ω := by
      rw [← hcard1]
      exact FiniteField.pow_card _
    simpa [sub_eq_zero] using hpow
  have hsplits2 : ((defPoly a b).map (algebraMap F (QuadraticAlgebra F a' b'))).Splits := by
    let : Fact (∀ r : F, r ^ 2 ≠ a' + b' * r) := ⟨isField_iff_forall_sq_ne.mp h2⟩
    have hcard2 : Fintype.card (QuadraticAlgebra F a' b') = Fintype.card F ^ 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_eq, Nat.card_eq_fintype_card]
    have hdiv2 :
        (defPoly a b).map (algebraMap F (QuadraticAlgebra F a' b')) ∣
          X ^ Fintype.card (QuadraticAlgebra F a' b') - X := by
      rw [hcard2]
      simpa using Polynomial.map_dvd (algebraMap F (QuadraticAlgebra F a' b')) hdvd
    have hfull : (X ^ Fintype.card (QuadraticAlgebra F a' b') -
        X : (QuadraticAlgebra F a' b')[X]).Splits := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X (QuadraticAlgebra F a' b'),
        ← Finset.card_def, Finset.card_univ, natDegree_X_pow_sub_X Fintype.one_lt_card]
    exact hfull.of_dvd (X_pow_sub_X_ne_zero Fintype.one_lt_card) hdiv2
  have hdeg2 : ((defPoly a b).map (algebraMap F (QuadraticAlgebra F a' b'))).degree ≠ 0 := by
    rw [degree_map, degree_defPoly]
    decide
  obtain ⟨α, hα⟩ := hsplits2.exists_eval_eq_zero hdeg2
  have hα_rel : α * α = a • (1 : QuadraticAlgebra F a' b') + b • α := by
    rw [eval_map_algebraMap, defPoly_def, aeval_sub, aeval_sub, aeval_X_pow, aeval_mul,
      aeval_C, aeval_X, aeval_C] at hα
    rw [← sq, Algebra.smul_def, Algebra.smul_def, mul_one]
    linear_combination hα
  let f : QuadraticAlgebra F a b →ₐ[F] QuadraticAlgebra F a' b' := QuadraticAlgebra.lift ⟨α, hα_rel⟩
  have finj : Function.Injective f := by
    let : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp h1⟩
    have : Nontrivial (QuadraticAlgebra F a' b') := h2.nontrivial
    exact f.toRingHom.injective
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_eq, natCard_eq]⟩
  exact ⟨AlgEquiv.ofBijective f hbij⟩

end FrobeniusFinite

/-! ### 2. Norm and trace surjectivity -/

section NormTraceCommRing

variable {R : Type*} [CommRing R] {a b : R}

/-- Over any commutative ring `R`, if `QuadraticAlgebra R a b` is isomorphic to `R × R`, then
`Units.map QuadraticAlgebra.norm` is surjective onto `Rˣ`. -/
theorem norm_units_surjective_of_algEquiv_prod
    (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R)) :
    Function.Surjective (Units.map (norm : QuadraticAlgebra R a b →* R)) := by
  obtain ⟨e⟩ := h
  intro u
  let w : (R × R)ˣ := ⟨((u : R), 1), ((↑u⁻¹ : R), 1), by simp, by simp⟩
  exact ⟨Units.map e.symm.toMonoidHom w, Units.ext (by
    simp [norm_eq_fst_mul_snd_of_algEquiv_prod e, w])⟩

/-- Over any commutative ring `R`, if `QuadraticAlgebra R a b` is isomorphic to `R × R`, then
`QuadraticAlgebra.norm` is surjective onto `R`. -/
theorem norm_surjective_of_algEquiv_prod (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] R × R)) :
    Function.Surjective (norm : QuadraticAlgebra R a b → R) := fun r ↦ by
  obtain ⟨e⟩ := h
  exact ⟨e.symm (r, 1), by simp [norm_eq_fst_mul_snd_of_algEquiv_prod e]⟩

/-- Over any commutative ring `R`, if `QuadraticAlgebra R a b` is isomorphic to `DualNumber R`,
then `QuadraticAlgebra.norm` is surjective onto `R` iff every element of `R` is a square. -/
theorem norm_surjective_iff_forall_isSquare_of_algEquiv_dualNumber
    (h : Nonempty (QuadraticAlgebra R a b ≃ₐ[R] DualNumber R)) :
    Function.Surjective (norm : QuadraticAlgebra R a b → R) ↔ ∀ x : R, IsSquare x := by
  obtain ⟨e⟩ := h
  refine ⟨fun hsurj x ↦ ?_, fun hsq x ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj x
    exact ⟨(e z).fst, by rw [← hz, norm_eq_sq_fst_of_algEquiv_dualNumber e z, sq]⟩
  · obtain ⟨y, rfl⟩ := hsq x
    exact ⟨algebraMap R _ y, by rw [norm_algebraMap, sq]⟩

/-- Over any commutative ring `R`, `QuadraticAlgebra.trace : QuadraticAlgebra R a b → R` is
surjective if and only if `2` and `b` are coprime (`IsCoprime (2 : R) b`). -/
theorem trace_surjective_iff_isCoprime :
    Function.Surjective (trace : QuadraticAlgebra R a b → R) ↔ IsCoprime (2 : R) b := by
  refine ⟨fun h ↦ ?_, fun ⟨u, v, huv⟩ r ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h 1
    exact ⟨z.re, z.im, by rw [trace_def] at hz; linear_combination hz⟩
  · exact ⟨⟨r * u, r * v⟩, by rw [trace_def]; linear_combination r * huv⟩

end NormTraceCommRing

section NormTraceField

variable {K : Type*} [Field K] {a b : K}

private lemma unitsMap_norm_surjective_iff_norm_surjective :
    Function.Surjective (Units.map (norm : QuadraticAlgebra K a b →* K)) ↔
      Function.Surjective (norm : QuadraticAlgebra K a b → K) := by
  refine ⟨fun hsurj r ↦ ?_, fun hsurj u ↦ ?_⟩
  · obtain rfl | hr := eq_or_ne r 0
    · exact ⟨0, norm_zero⟩
    · obtain ⟨u, hu⟩ := hsurj (Units.mk0 r hr)
      exact ⟨u, congrArg Units.val hu⟩
  · obtain ⟨z, hz⟩ := hsurj (u : K)
    exact ⟨(isUnit_iff_norm_isUnit.mpr (hz ▸ u.isUnit)).unit, Units.ext (by simpa using hz)⟩

/-- Over an arbitrary field `K` (not necessarily finite), `QuadraticAlgebra.trace` is surjective if
and only if `(2 : K) ≠ 0 ∨ b ≠ 0`. -/
theorem trace_surjective_iff :
    Function.Surjective (trace : QuadraticAlgebra K a b → K) ↔ (2 : K) ≠ 0 ∨ b ≠ 0 := by
  rw [trace_surjective_iff_isCoprime]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, huv⟩
    by_contra! h
    rw [h.1, h.2, mul_zero, mul_zero, add_zero] at huv
    exact zero_ne_one huv
  · rintro (h2 | hb)
    · exact ⟨2⁻¹, 0, by simp [inv_mul_cancel₀ h2]⟩
    · exact ⟨0, b⁻¹, by simp [inv_mul_cancel₀ hb]⟩

end NormTraceField

section NormFinite

variable {F : Type*} [Field F] [Finite F] {a b : F}

/-- In a finite quadratic field `QuadraticAlgebra F a b`, `Units.map QuadraticAlgebra.norm` is
surjective onto `Fˣ`. -/
theorem norm_units_surjective_of_isField (hf : IsField (QuadraticAlgebra F a b)) :
    Function.Surjective (Units.map (norm : QuadraticAlgebra F a b →* F)) := by
  let : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp hf⟩
  have : Finite (QuadraticAlgebra F a b) := Finite.of_equiv (F × F) (equivProd a b).symm
  have hsurj := FiniteField.unitsMap_norm_surjective F (QuadraticAlgebra F a b)
  intro u
  obtain ⟨x, hx⟩ := hsurj u
  exact ⟨x, Units.ext (by
    simpa [Algebra.norm_quadraticAlgebra_apply] using congrArg Units.val hx)⟩

/-- In a finite quadratic field `QuadraticAlgebra F a b`, `QuadraticAlgebra.norm` is surjective onto
`F`. -/
theorem norm_surjective_of_isField (hf : IsField (QuadraticAlgebra F a b)) :
    Function.Surjective (norm : QuadraticAlgebra F a b → F) := fun r ↦ by
  obtain rfl | hr := eq_or_ne r 0
  · exact ⟨0, norm_zero⟩
  · obtain ⟨u, hu⟩ := norm_units_surjective_of_isField hf (Units.mk0 r hr)
    exact ⟨u, congrArg Units.val hu⟩

/-- Over a finite field `F`, if `QuadraticAlgebra F a b ≃ₐ[F] DualNumber F`, then
`QuadraticAlgebra.norm` is surjective if and only if `Even (Nat.card F)` (characteristic `2`). -/
theorem norm_surjective_of_algEquiv_dualNumber_iff
    (h : Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)) :
    Function.Surjective (norm : QuadraticAlgebra F a b → F) ↔ Even (Nat.card F) := by
  rw [norm_surjective_iff_forall_isSquare_of_algEquiv_dualNumber h]
  let : Fintype F := Fintype.ofFinite F
  refine ⟨fun hall ↦ ?_, fun heven x ↦ ?_⟩
  · rw [← Nat.not_odd_iff_even]
    intro hodd
    obtain ⟨x, hx⟩ :=
      FiniteField.exists_nonsquare (TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd)
    exact hx (hall x)
  · have hchar : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr <| by
      simpa [Nat.card_eq_fintype_card, Nat.even_iff] using heven
    exact FiniteField.isSquare_of_char_two hchar x

/-- Over a finite field `F`, if `QuadraticAlgebra F a b ≃ₐ[F] DualNumber F`, then
`Units.map QuadraticAlgebra.norm` is surjective onto `Fˣ` iff `Even (Nat.card F)`. -/
theorem norm_units_surjective_of_algEquiv_dualNumber_iff
    (h : Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)) :
    Function.Surjective (Units.map (norm : QuadraticAlgebra F a b →* F)) ↔ Even (Nat.card F) :=
  unitsMap_norm_surjective_iff_norm_surjective.trans
    (norm_surjective_of_algEquiv_dualNumber_iff h)

/-- **Unified exact norm surjectivity criterion**: over any finite field `F` and arbitrary `(a, b)`,
`QuadraticAlgebra.norm` is surjective onto `F` iff either `QuadraticAlgebra F a b` is reduced or
`Even (Nat.card F)` (characteristic `2`). -/
theorem norm_surjective_iff :
    Function.Surjective (norm : QuadraticAlgebra F a b → F) ↔
      IsReduced (QuadraticAlgebra F a b) ∨ Even (Nat.card F) := by
  rcases trichotomy_general a b with hsplit | hfield | hdual
  · obtain ⟨e⟩ := hsplit
    have hred : IsReduced (QuadraticAlgebra F a b) := isReduced_of_injective e e.injective
    exact ⟨fun _ ↦ Or.inl hred, fun _ ↦ norm_surjective_of_algEquiv_prod ⟨e⟩⟩
  · let : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp hfield⟩
    have hred : IsReduced (QuadraticAlgebra F a b) := inferInstance
    exact ⟨fun _ ↦ Or.inl hred, fun _ ↦ norm_surjective_of_isField hfield⟩
  · have hnred : ¬ IsReduced (QuadraticAlgebra F a b) := by
      rw [isReduced_iff_isEmpty_algEquiv_dualNumber, not_isEmpty_iff]
      exact hdual
    rw [norm_surjective_of_algEquiv_dualNumber_iff hdual]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hnred⟩

/-- **Unified exact unit-norm surjectivity criterion**: over any finite field `F` and arbitrary
`(a, b)`, `Units.map QuadraticAlgebra.norm` is surjective onto `Fˣ` iff either
`QuadraticAlgebra F a b` is reduced or `Even (Nat.card F)`. -/
theorem unitsMap_norm_surjective_iff :
    Function.Surjective (Units.map (norm : QuadraticAlgebra F a b →* F)) ↔
      IsReduced (QuadraticAlgebra F a b) ∨ Even (Nat.card F) :=
  unitsMap_norm_surjective_iff_norm_surjective.trans norm_surjective_iff

end NormFinite

/-! ### 3. Unit groups, unitary groups, and `periodMatrixGroup` cardinalities -/

section UnitAndUnitaryEquivs

variable {R : Type*} [CommRing R] {a b : R}

/-- An `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] R × R` induces a multiplicative
unit-group isomorphism `(QuadraticAlgebra R a b)ˣ ≃* Rˣ × Rˣ`. -/
def unitsMulEquivProdOfAlgEquivProd
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    (QuadraticAlgebra R a b)ˣ ≃* Rˣ × Rˣ :=
  (Units.mapEquiv e.toRingEquiv.toMulEquiv).trans MulEquiv.prodUnits

/-- Structural factorization defining `QuadraticAlgebra.unitsMulEquivProdOfAlgEquivProd`. -/
theorem unitsMulEquivProdOfAlgEquivProd_def (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    unitsMulEquivProdOfAlgEquivProd e =
      (Units.mapEquiv e.toRingEquiv.toMulEquiv).trans MulEquiv.prodUnits := by rfl

/-- First coordinate of `QuadraticAlgebra.unitsMulEquivProdOfAlgEquivProd e u`. -/
@[simp, grind =]
theorem coe_unitsMulEquivProdOfAlgEquivProd_fst
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (u : (QuadraticAlgebra R a b)ˣ) :
    ((unitsMulEquivProdOfAlgEquivProd e u).1 : R) = (e (u : QuadraticAlgebra R a b)).1 := by rfl

/-- Second coordinate of `QuadraticAlgebra.unitsMulEquivProdOfAlgEquivProd e u`. -/
@[simp, grind =]
theorem coe_unitsMulEquivProdOfAlgEquivProd_snd
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (u : (QuadraticAlgebra R a b)ˣ) :
    ((unitsMulEquivProdOfAlgEquivProd e u).2 : R) = (e (u : QuadraticAlgebra R a b)).2 := by rfl

/-- Inverse formula for `QuadraticAlgebra.unitsMulEquivProdOfAlgEquivProd e`. -/
@[simp, grind =]
theorem coe_unitsMulEquivProdOfAlgEquivProd_symm_apply
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (p : Rˣ × Rˣ) :
    ((unitsMulEquivProdOfAlgEquivProd e).symm p : QuadraticAlgebra R a b) =
      e.symm ((p.1 : R), (p.2 : R)) := by rfl

/-- An `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] R × R` identifies
`unitary (QuadraticAlgebra R a b)` multiplicatively with `Rˣ` via `u ↦ (e u).1`. -/
def unitaryMulEquivUnitsOfAlgEquivProd
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) :
    unitary (QuadraticAlgebra R a b) ≃* Rˣ where
  toFun u :=
    { val := (e (u : QuadraticAlgebra R a b)).1
      inv := (e (u : QuadraticAlgebra R a b)).2
      val_inv := by
        rw [← norm_eq_fst_mul_snd_of_algEquiv_prod e, norm_eq_one_iff_mem_unitary.mpr u.prop]
      inv_val := by
        rw [mul_comm, ← norm_eq_fst_mul_snd_of_algEquiv_prod e,
          norm_eq_one_iff_mem_unitary.mpr u.prop] }
  invFun r :=
    ⟨e.symm ((r : R), (↑r⁻¹ : R)), norm_eq_one_iff_mem_unitary.mp (by
      rw [norm_eq_fst_mul_snd_of_algEquiv_prod e, e.apply_symm_apply]
      simp)⟩
  left_inv u := Subtype.ext (e.injective (by rw [e.apply_symm_apply]; ext <;> rfl))
  right_inv r := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

/-- Explicit formula for `QuadraticAlgebra.unitaryMulEquivUnitsOfAlgEquivProd`. -/
theorem unitaryMulEquivUnitsOfAlgEquivProd_def
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (u : unitary (QuadraticAlgebra R a b)) :
    (unitaryMulEquivUnitsOfAlgEquivProd e u : R) = (e (u : QuadraticAlgebra R a b)).1 := by rfl

/-- Scalar value of `QuadraticAlgebra.unitaryMulEquivUnitsOfAlgEquivProd e u`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivUnitsOfAlgEquivProd_apply
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (u : unitary (QuadraticAlgebra R a b)) :
    (unitaryMulEquivUnitsOfAlgEquivProd e u : R) = (e (u : QuadraticAlgebra R a b)).1 := by rfl

/-- Inverse formula for `QuadraticAlgebra.unitaryMulEquivUnitsOfAlgEquivProd e`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivUnitsOfAlgEquivProd_symm_apply
    (e : QuadraticAlgebra R a b ≃ₐ[R] R × R) (r : Rˣ) :
    ((unitaryMulEquivUnitsOfAlgEquivProd e).symm r : QuadraticAlgebra R a b) =
      e.symm ((r : R), (↑r⁻¹ : R)) := by rfl

/-- An `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R` identifies the unit
group `(QuadraticAlgebra R a b)ˣ` multiplicatively with `Rˣ × Multiplicative R`. -/
def unitsMulEquivDualNumberOfAlgEquivDualNumber
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) :
    (QuadraticAlgebra R a b)ˣ ≃* Rˣ × Multiplicative R :=
  (Units.mapEquiv e.toRingEquiv.toMulEquiv).trans (DualNumber.unitsEquiv R)

/-- Structural factorization defining
`QuadraticAlgebra.unitsMulEquivDualNumberOfAlgEquivDualNumber`. -/
theorem unitsMulEquivDualNumberOfAlgEquivDualNumber_def
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) :
    unitsMulEquivDualNumberOfAlgEquivDualNumber e =
      (Units.mapEquiv e.toRingEquiv.toMulEquiv).trans (DualNumber.unitsEquiv R) := by rfl

/-- Scalar unit coordinate of `unitsMulEquivDualNumberOfAlgEquivDualNumber e u`. -/
@[simp, grind =]
theorem coe_unitsMulEquivDualNumberOfAlgEquivDualNumber_fst
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : (QuadraticAlgebra R a b)ˣ) :
    ((unitsMulEquivDualNumberOfAlgEquivDualNumber e u).1 : R) =
      (e (u : QuadraticAlgebra R a b)).fst := by rfl

/-- Infinitesimal additive coordinate of `unitsMulEquivDualNumberOfAlgEquivDualNumber e u`. -/
@[simp, grind =]
theorem unitsMulEquivDualNumberOfAlgEquivDualNumber_snd
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : (QuadraticAlgebra R a b)ˣ) :
    Multiplicative.toAdd (unitsMulEquivDualNumberOfAlgEquivDualNumber e u).2 =
      ↑(unitsMulEquivDualNumberOfAlgEquivDualNumber e u).1⁻¹ *
        (e (u : QuadraticAlgebra R a b)).snd := by rfl

/-- Inverse formula for `unitsMulEquivDualNumberOfAlgEquivDualNumber e`. -/
@[simp, grind =]
theorem coe_unitsMulEquivDualNumberOfAlgEquivDualNumber_symm_apply
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : Rˣ) (t : Multiplicative R) :
    ((unitsMulEquivDualNumberOfAlgEquivDualNumber e).symm (u, t) : QuadraticAlgebra R a b) =
      e.symm (inl (u : R) + inr ((u : R) * Multiplicative.toAdd t)) := by
  simp [unitsMulEquivDualNumberOfAlgEquivDualNumber_def]

/-- An `R`-algebra equivalence `e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R` identifies
`unitary (QuadraticAlgebra R a b)` multiplicatively with
`(powMonoidHom 2 : Rˣ →* Rˣ).ker × Multiplicative R`. -/
def unitaryMulEquivOfAlgEquivDualNumber
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) :
    unitary (QuadraticAlgebra R a b) ≃*
      ↥(powMonoidHom 2 : Rˣ →* Rˣ).ker × Multiplicative R where
  toFun u :=
    let p := unitsMulEquivDualNumberOfAlgEquivDualNumber e (Unitary.toUnits u)
    (⟨p.1, by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
        Units.val_one]
      change ((e (u : QuadraticAlgebra R a b)).fst) ^ 2 = 1
      rw [← norm_eq_sq_fst_of_algEquiv_dualNumber e, norm_eq_one_iff_mem_unitary.mpr u.prop]⟩,
      p.2)
  invFun g :=
    ⟨((unitsMulEquivDualNumberOfAlgEquivDualNumber e).symm (g.1.val, g.2) :
        QuadraticAlgebra R a b),
      norm_eq_one_iff_mem_unitary.mp (by
        rw [norm_eq_sq_fst_of_algEquiv_dualNumber e,
          coe_unitsMulEquivDualNumberOfAlgEquivDualNumber_symm_apply, e.apply_symm_apply]
        have hsq : (g.1.val : R) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val g.1.prop
        simpa using hsq)⟩
  left_inv u := Subtype.ext (congrArg Units.val
    (MulEquiv.symm_apply_apply (unitsMulEquivDualNumberOfAlgEquivDualNumber e)
      (Unitary.toUnits u)))
  right_inv g := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;>
    · dsimp only
      have hu : ∀ (u : (QuadraticAlgebra R a b)ˣ) (hp),
          Unitary.toUnits (⟨(u : QuadraticAlgebra R a b), hp⟩ : unitary _) = u :=
        fun _ _ ↦ Units.ext rfl
      rw [hu, MulEquiv.apply_symm_apply]
  map_mul' u v := by
    refine Prod.ext (Subtype.ext ?_) ?_ <;>
    · simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]

/-- Explicit component formula for `QuadraticAlgebra.unitaryMulEquivOfAlgEquivDualNumber`. -/
theorem unitaryMulEquivOfAlgEquivDualNumber_def
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : unitary (QuadraticAlgebra R a b)) :
    (unitaryMulEquivOfAlgEquivDualNumber e u).1.val =
      (unitsMulEquivDualNumberOfAlgEquivDualNumber e (Unitary.toUnits u)).1 := by rfl

/-- Scalar unit coordinate of `unitaryMulEquivOfAlgEquivDualNumber e u`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivOfAlgEquivDualNumber_fst
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : unitary (QuadraticAlgebra R a b)) :
    ((unitaryMulEquivOfAlgEquivDualNumber e u).1.val : R) =
      (e (u : QuadraticAlgebra R a b)).fst := by rfl

/-- Infinitesimal additive coordinate of `unitaryMulEquivOfAlgEquivDualNumber e u`. -/
@[simp, grind =]
theorem unitaryMulEquivOfAlgEquivDualNumber_snd
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R) (u : unitary (QuadraticAlgebra R a b)) :
    Multiplicative.toAdd (unitaryMulEquivOfAlgEquivDualNumber e u).2 =
      ↑(unitaryMulEquivOfAlgEquivDualNumber e u).1.val⁻¹ *
        (e (u : QuadraticAlgebra R a b)).snd := by rfl

/-- Inverse formula for `unitaryMulEquivOfAlgEquivDualNumber e`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivOfAlgEquivDualNumber_symm_apply
    (e : QuadraticAlgebra R a b ≃ₐ[R] DualNumber R)
    (u : (powMonoidHom 2 : Rˣ →* Rˣ).ker) (t : Multiplicative R) :
    ((unitaryMulEquivOfAlgEquivDualNumber e).symm (u, t) : QuadraticAlgebra R a b) =
      e.symm (inl (u.val : R) + inr ((u.val : R) * Multiplicative.toAdd t)) :=
  coe_unitsMulEquivDualNumberOfAlgEquivDualNumber_symm_apply e u.val t

end UnitAndUnitaryEquivs

section UnitCardField

variable {K : Type*} [Field K] {a b : K}

/-- In the field regime (`IsField (QuadraticAlgebra K a b)`), the unit group has cardinality
`Nat.card K ^ 2 - 1`. -/
theorem card_units_of_isField (hf : IsField (QuadraticAlgebra K a b)) :
    Nat.card (QuadraticAlgebra K a b)ˣ = Nat.card K ^ 2 - 1 := by
  let : Fact (∀ r : K, r ^ 2 ≠ a + b * r) := ⟨isField_iff_forall_sq_ne.mp hf⟩
  rw [Nat.card_units, natCard_eq]

/-- In the split regime (`Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K)`), the unit group has
cardinality `(Nat.card K - 1) ^ 2`. -/
theorem card_units_of_algEquiv_prod (h : Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K)) :
    Nat.card (QuadraticAlgebra K a b)ˣ = (Nat.card K - 1) ^ 2 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr (unitsMulEquivProdOfAlgEquivProd e).toEquiv, Nat.card_prod, Nat.card_units, sq]

/-- In the ramified regime (`Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K)`), the unit
group has cardinality `Nat.card K * (Nat.card K - 1)`. -/
theorem card_units_of_algEquiv_dualNumber
    (h : Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K)) :
    Nat.card (QuadraticAlgebra K a b)ˣ = Nat.card K * (Nat.card K - 1) := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr (unitsMulEquivDualNumberOfAlgEquivDualNumber e).toEquiv, Nat.card_prod,
    Nat.card_units, Nat.card_congr Multiplicative.toAdd, mul_comm]

/-- In the split regime (`Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K)`), the unitary group has
cardinality `Nat.card K - 1`. -/
theorem card_unitary_of_algEquiv_prod (h : Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K)) :
    Nat.card (unitary (QuadraticAlgebra K a b)) = Nat.card K - 1 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr (unitaryMulEquivUnitsOfAlgEquivProd e).toEquiv, Nat.card_units]

/-- In the field regime, `periodMatrixGroup a b` has cardinality `Nat.card K ^ 2 - 1`. -/
theorem card_periodMatrixGroup_of_isField (hf : IsField (QuadraticAlgebra K a b)) :
    Nat.card (periodMatrixGroup a b) = Nat.card K ^ 2 - 1 := by
  rw [card_periodMatrixGroup, card_units_of_isField hf]

/-- In the split regime, `periodMatrixGroup a b` has cardinality `(Nat.card K - 1) ^ 2`. -/
theorem card_periodMatrixGroup_of_algEquiv_prod
    (h : Nonempty (QuadraticAlgebra K a b ≃ₐ[K] K × K)) :
    Nat.card (periodMatrixGroup a b) = (Nat.card K - 1) ^ 2 := by
  rw [card_periodMatrixGroup, card_units_of_algEquiv_prod h]

/-- In the ramified regime, `periodMatrixGroup a b` has cardinality
`Nat.card K * (Nat.card K - 1)`. -/
theorem card_periodMatrixGroup_of_algEquiv_dualNumber
    (h : Nonempty (QuadraticAlgebra K a b ≃ₐ[K] DualNumber K)) :
    Nat.card (periodMatrixGroup a b) = Nat.card K * (Nat.card K - 1) := by
  rw [card_periodMatrixGroup, card_units_of_algEquiv_dualNumber h]

end UnitCardField

private lemma ker_pow_two_mem_iff {K : Type*} [Field K] {u : Kˣ} :
    u ∈ (powMonoidHom 2 : Kˣ →* Kˣ).ker ↔ u = 1 ∨ u = -1 := by
  simp only [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
    Units.val_one, Units.val_neg, sq_eq_one_iff]

section UnitaryCardFinite

variable {F : Type*} [Field F] [Finite F] {a b : F}

/-- Over a finite field `F` with `q = Nat.card F` elements, in the inert/field regime
(`IsField (QuadraticAlgebra F a b)`), the unitary group has cardinality `q + 1`. -/
theorem card_unitary_of_isField (hf : IsField (QuadraticAlgebra F a b)) :
    Nat.card (unitary (QuadraticAlgebra F a b)) = Nat.card F + 1 := by
  let φ := Units.map (norm : QuadraticAlgebra F a b →* F)
  have hsurj := norm_units_surjective_of_isField hf
  have hidx : φ.ker.index = Nat.card F - 1 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, Nat.card_units]
  have hmul : Nat.card (unitary (QuadraticAlgebra F a b)) * (Nat.card F - 1) =
      Nat.card F ^ 2 - 1 := by
    calc Nat.card (unitary (QuadraticAlgebra F a b)) * (Nat.card F - 1)
        = Nat.card φ.ker * φ.ker.index := by
          rw [Nat.card_congr (unitaryMulEquivKerNorm a b).toEquiv, hidx]
      _ = Nat.card (QuadraticAlgebra F a b)ˣ := Subgroup.card_mul_index φ.ker
      _ = Nat.card F ^ 2 - 1 := card_units_of_isField hf
  have hq : 1 ≤ Nat.card F := Finite.one_lt_card.le
  have hq2 : 1 ≤ Nat.card F ^ 2 := one_le_pow₀ hq
  have hfact : (Nat.card F + 1) * (Nat.card F - 1) = Nat.card F ^ 2 - 1 := by
    zify [hq, hq2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Finite.one_lt_card) (hmul.trans hfact.symm)

/-- Over a finite field `F` of even cardinality (`ringChar F = 2`), in the ramified regime
(`Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)`), `unitary (QuadraticAlgebra F a b)` has
cardinality `Nat.card F`. -/
theorem card_unitary_of_algEquiv_dualNumber_of_even
    (h : Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)) (heven : Even (Nat.card F)) :
    Nat.card (unitary (QuadraticAlgebra F a b)) = Nat.card F := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨e⟩ := h
  have hchar : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr <| by
    simpa [Nat.card_eq_fintype_card, Nat.even_iff] using heven
  have h2 : (2 : F) = 0 := by
    have : CharP F 2 := ringChar.eq_iff.mp hchar
    exact CharP.cast_eq_zero F 2
  have hneg : (-1 : Fˣ) = 1 := Units.ext (by
    rw [Units.val_neg, Units.val_one, neg_eq_iff_add_eq_zero, ← two_mul, mul_one, h2])
  have huniq : Unique ↥(powMonoidHom 2 : Fˣ →* Fˣ).ker :=
    { default := 1
      uniq := fun ⟨u, hu⟩ ↦ Subtype.ext (by
        rcases ker_pow_two_mem_iff.mp hu with rfl | rfl <;> simp [hneg]) }
  rw [Nat.card_congr (unitaryMulEquivOfAlgEquivDualNumber e).toEquiv, Nat.card_prod,
    Nat.card_unique, one_mul, Nat.card_congr Multiplicative.toAdd]

/-- Over a finite field `F` of odd cardinality, in the ramified regime
(`Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)`), `unitary (QuadraticAlgebra F a b)` has
cardinality `2 * Nat.card F`. -/
theorem card_unitary_of_algEquiv_dualNumber_of_odd
    (h : Nonempty (QuadraticAlgebra F a b ≃ₐ[F] DualNumber F)) (hodd : Odd (Nat.card F)) :
    Nat.card (unitary (QuadraticAlgebra F a b)) = 2 * Nat.card F := by
  obtain ⟨e⟩ := h
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (TauCeti.FiniteField.ringChar_ne_two_of_odd_card hodd)
  have hne : (⟨-1, ker_pow_two_mem_iff.mpr (Or.inr rfl)⟩ :
      ↥(powMonoidHom 2 : Fˣ →* Fˣ).ker) ≠ 1 := fun heq ↦ by
    have hv : (-1 : F) = 1 := congrArg (fun x : ↥(powMonoidHom 2 : Fˣ →* Fˣ).ker ↦ (x.val : F)) heq
    exact h2 (by calc (2 : F) = 1 - (-1) := by ring
      _ = 0 := by rw [hv, sub_self])
  have hcard2 : Nat.card ↥(powMonoidHom 2 : Fˣ →* Fˣ).ker = 2 := by
    rw [Nat.card_eq_two_iff' (1 : ↥(powMonoidHom 2 : Fˣ →* Fˣ).ker)]
    exact ⟨⟨-1, ker_pow_two_mem_iff.mpr (Or.inr rfl)⟩, hne, fun ⟨u, hu⟩ h1 ↦ by
      rcases ker_pow_two_mem_iff.mp hu with rfl | rfl
      · exact False.elim (h1 rfl)
      · rfl⟩
  rw [Nat.card_congr (unitaryMulEquivOfAlgEquivDualNumber e).toEquiv, Nat.card_prod,
    hcard2, Nat.card_congr Multiplicative.toAdd]

end UnitaryCardFinite

/-! ### 4. Finite-field separation and boundary witnesses -/

section Witnesses

/-- Characteristic-`2` Artin–Schreier field witness over `ZMod 2`: `QuadraticAlgebra (ZMod 2) 1 1`
(`𝔽₄`) is a field in which `ω ^ 2 = star ω`, both `norm` and `trace` are surjective, and
`|unitary| = |Aˣ| = |periodMatrixGroup 1 1| = 3`. -/
theorem zmodTwo_artinSchreier_witness :
    IsField (QuadraticAlgebra (ZMod 2) 1 1) ∧
      (ω : QuadraticAlgebra (ZMod 2) 1 1) ^ 2 = star ω ∧
      Function.Surjective (norm : QuadraticAlgebra (ZMod 2) 1 1 → ZMod 2) ∧
      Function.Surjective (trace : QuadraticAlgebra (ZMod 2) 1 1 → ZMod 2) ∧
      Nat.card (unitary (QuadraticAlgebra (ZMod 2) 1 1)) = 3 ∧
      Nat.card (QuadraticAlgebra (ZMod 2) 1 1)ˣ = 3 ∧
      Nat.card (periodMatrixGroup (1 : ZMod 2) 1) = 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : IsField (QuadraticAlgebra (ZMod 2) 1 1) := isField_iff_forall_sq_ne.mpr (by decide)
  refine ⟨hf, by simpa [Nat.card_zmod] using pow_card_eq_star_of_isField hf ω,
    norm_surjective_of_isField hf, trace_surjective_iff.mpr (Or.inr one_ne_zero), ?_, ?_, ?_⟩
  · rw [card_unitary_of_isField hf, Nat.card_zmod]
  · rw [card_units_of_isField hf, Nat.card_zmod]; decide
  · rw [card_periodMatrixGroup_of_isField hf, Nat.card_zmod]; decide

/-- Characteristic-`2` ramified boundary witness over `ZMod 2`: `QuadraticAlgebra (ZMod 2) 0 0` has
surjective `norm` (even cardinality `2`), non-surjective `trace`, and `|unitary| = |Aˣ| = 2`. -/
theorem zmodTwo_ramified_witness :
    Function.Surjective (norm : QuadraticAlgebra (ZMod 2) 0 0 → ZMod 2) ∧
      ¬ Function.Surjective (trace : QuadraticAlgebra (ZMod 2) 0 0 → ZMod 2) ∧
      Nat.card (unitary (QuadraticAlgebra (ZMod 2) 0 0)) = 2 ∧
      Nat.card (QuadraticAlgebra (ZMod 2) 0 0)ˣ = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : Nonempty (QuadraticAlgebra (ZMod 2) 0 0 ≃ₐ[ZMod 2] DualNumber (ZMod 2)) :=
    ⟨algEquivDualNumber (ZMod 2)⟩
  have heven : Even (Nat.card (ZMod 2)) := by rw [Nat.card_zmod]; exact even_two
  refine ⟨(norm_surjective_of_algEquiv_dualNumber_iff hd).mpr heven, ?_, ?_, ?_⟩
  · rw [trace_surjective_iff]; decide
  · rw [card_unitary_of_algEquiv_dualNumber_of_even hd heven, Nat.card_zmod]
  · rw [card_units_of_algEquiv_dualNumber hd, Nat.card_zmod]

/-- Odd-characteristic ramified boundary witness over `ZMod 3`: `QuadraticAlgebra (ZMod 3) 0 0`
has non-surjective `norm`, surjective `trace`, `|unitary| = 6`, and `|Aˣ| = 6`. -/
theorem zmodThree_ramified_witness :
    ¬ Function.Surjective (norm : QuadraticAlgebra (ZMod 3) 0 0 → ZMod 3) ∧
      Function.Surjective (trace : QuadraticAlgebra (ZMod 3) 0 0 → ZMod 3) ∧
      Nat.card (unitary (QuadraticAlgebra (ZMod 3) 0 0)) = 6 ∧
      Nat.card (QuadraticAlgebra (ZMod 3) 0 0)ˣ = 6 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : Nonempty (QuadraticAlgebra (ZMod 3) 0 0 ≃ₐ[ZMod 3] DualNumber (ZMod 3)) :=
    ⟨algEquivDualNumber (ZMod 3)⟩
  have hodd : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; decide
  refine ⟨?_, trace_surjective_iff.mpr (Or.inl (by decide)), ?_, ?_⟩
  · rw [norm_surjective_of_algEquiv_dualNumber_iff hd, Nat.card_zmod]; decide
  · rw [card_unitary_of_algEquiv_dualNumber_of_odd hd hodd, Nat.card_zmod]
  · rw [card_units_of_algEquiv_dualNumber hd, Nat.card_zmod]

/-- Odd-characteristic inert field witness over `ZMod 3`: `QuadraticAlgebra (ZMod 3) (-1) 0` is a
field with `|unitary| = 4` and `|Aˣ| = 8`. -/
theorem zmodThree_inert_witness :
    IsField (QuadraticAlgebra (ZMod 3) (-1) 0) ∧
      Nat.card (unitary (QuadraticAlgebra (ZMod 3) (-1) 0)) = 4 ∧
      Nat.card (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ = 8 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hf : IsField (QuadraticAlgebra (ZMod 3) (-1) 0) :=
    isField_iff_forall_sq_ne.mpr (by decide)
  refine ⟨hf, ?_, ?_⟩
  · rw [card_unitary_of_isField hf, Nat.card_zmod]
  · rw [card_units_of_isField hf, Nat.card_zmod]; decide

/-- Split regime witness over `ZMod 5`: `QuadraticAlgebra (ZMod 5) 1 0` is isomorphic to
`ZMod 5 × ZMod 5` with `|unitary| = 4` and `|Aˣ| = 16`. -/
theorem zmodFive_split_witness :
    Nonempty (QuadraticAlgebra (ZMod 5) 1 0 ≃ₐ[ZMod 5] ZMod 5 × ZMod 5) ∧
      Nat.card (unitary (QuadraticAlgebra (ZMod 5) 1 0)) = 4 ∧
      Nat.card (QuadraticAlgebra (ZMod 5) 1 0)ˣ = 16 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsplit : Nonempty (QuadraticAlgebra (ZMod 5) 1 0 ≃ₐ[ZMod 5] ZMod 5 × ZMod 5) :=
    ⟨algEquivProdOfRoots (1 : ZMod 5) (-1) (Ne.isUnit (by decide)) (by decide) (by decide)⟩
  refine ⟨hsplit, ?_, ?_⟩
  · rw [card_unitary_of_algEquiv_prod hsplit, Nat.card_zmod]
  · rw [card_units_of_algEquiv_prod hsplit, Nat.card_zmod]; decide

end Witnesses

end QuadraticAlgebra

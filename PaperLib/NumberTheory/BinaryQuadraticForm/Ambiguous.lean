module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Reflection

import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.Algebra.QuadraticAlgebra.AlgEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal

/-!
# Ambiguous Reduced Binary Quadratic Forms and Elementary-2 Form Class Groups

This module formalizes the characterization of ambiguous (order dividing `2`) primitive reduced
binary quadratic forms of negative discriminant (Cox, Lemma 3.10) and the resulting
classification of Picard groups and imaginary quadratic class groups that are elementary abelian
`2`-groups.

For a reduced positive definite form `f = (a, b, c)` of discriminant `-n < 0`, if `b ≠ 0`,
`a ≠ b`, and `a ≠ c`, then `|b| < a < c`, so the reflected form `f.reflected = (a, -b, c)` is
also reduced and distinct from `f`. Uniqueness of reduced forms in `SL(2, ℤ)`-orbits then forces
`f` to be properly equivalent to `f.reflected` if and only if `b = 0 ∨ a = b ∨ a = c`
(`exists_smul_reflected_iff_of_isReducedForm`). Combined with the ideal-reflection criterion
`exists_eq_smul_reflected_iff_picClass_sq_eq_one`, this shows that the Picard class of a
primitive reduced form has order dividing `2` if and only if `b = 0 ∨ a = b ∨ a = c`
(`picClass_sq_eq_one_iff_of_mem_primitiveReducedForms`,
`orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms`).

Consequently, `Pic(O_{-n})` has exponent dividing `2` if and only if every primitive reduced form
of discriminant `-n` satisfies `b = 0 ∨ a = b ∨ a = c`. When this holds and
`#(primitiveReducedForms n) = 2 ^ k`, the structure theorem for finite elementary-`2` abelian
groups identifies `Pic(O_{-n})` with `Multiplicative (Fin k → ZMod 2)` (and
`Additive (Pic(O_{-n}))` with `Fin k → ZMod 2`), and for squarefree `D ≥ 1` with
`D ≡ 1, 2 (mod 4)` transfers this directly to `ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))`
via the fundamental discriminant `-4D`.

## Main declarations

* `BinaryQuadraticForm.isReducedForm_reflected_of_ne`: if `f` is reduced with `f.b ≠ 0`,
  `f.a ≠ f.b`, and `f.a ≠ f.c`, then `f.reflected` is reduced and `f.reflected ≠ f`.
* `BinaryQuadraticForm.exists_smul_reflected_iff_of_isReducedForm`: for reduced
  `f ∈ posDef n`, `f` is `SL(2, ℤ)`-equivalent to `f.reflected` iff
  `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`.
* `BinaryQuadraticForm.picClass_sq_eq_one_iff_of_mem_primitiveReducedForms`,
  `BinaryQuadraticForm.orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms`,
  `BinaryQuadraticForm.posDefProperClassToPic_sq_eq_one_iff_of_mem_primitiveReducedForms`,
  `BinaryQuadraticForm.orderOf_posDefProperClassToPic_le_two_iff_of_mem_primitiveReducedForms`:
  Cox's criterion characterizing order-`≤ 2` Picard classes of primitive reduced forms.
* `BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms`,
  `BinaryQuadraticForm.forall_orderOf_pic_le_two_iff_forall_mem_primitiveReducedForms`:
  elementary-`2` criterion for `Pic(O_{-n})` in terms of `primitiveReducedForms n`.
* `BinaryQuadraticForm.nonempty_mulEquiv_multiplicative_fin_zmod_two_of_sq_eq_one`,
  `BinaryQuadraticForm.nonempty_addEquiv_fin_zmod_two_of_sq_eq_one`: structure theorem for
  finite commutative groups of exponent dividing `2` and cardinality `2 ^ k`.
* `BinaryQuadraticForm.nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms`,
  `BinaryQuadraticForm.nonempty_pic_addEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms`:
  specialization to `Pic(O_{-n})` when all primitive reduced forms are ambiguous.
* `BinaryQuadraticForm.nonempty_classGroup_mulEquiv_pic_four_mul`,
  `nonempty_classGroup_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms`:
  transfer to `ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))` for squarefree `D ≥ 1` with
  `D % 4 = 1 ∨ D % 4 = 2`, plus concrete witnesses at `D = 5`, `D = 6`, and `n = 23`.

## References

* Thomas Jaklitsch, Thomas C. Martinez, Steven J. Miller, Sagnik Mukherjee, *Class Numbers and
  Pell's Equation $x^2 + 105y^2 = z^2$*, arXiv:2203.16709 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset MulAction NumberField
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields

/-- Negative natural casts in `ℚ` are not squares, making `QuadraticAlgebra ℚ (-(n : ℚ)) 0`
automatically a number field for `n ≠ 0`. -/
local instance instFactNotIsSquareNegNatCastRat (n : ℕ) [NeZero n] :
    Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

private lemma orderOf_le_two_iff_sq_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    orderOf x ≤ 2 ↔ x ^ 2 = 1 := by
  constructor
  · intro h
    have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
    have hdvd : orderOf x ∣ 2 := by
      have h12 : orderOf x = 1 ∨ orderOf x = 2 := by omega
      rcases h12 with hord | hord <;> simp [hord]
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  · exact orderOf_le_of_pow_eq_one two_pos

/-! ### Ambiguous reduced forms and Cox's criterion -/

/-- If `f` is reduced and satisfies `f.b ≠ 0`, `f.a ≠ f.b`, and `f.a ≠ f.c`, then `|f.b| < f.a`
and `f.a < f.c`, so its reflection `f.reflected` is again reduced and distinct from `f`. -/
theorem isReducedForm_reflected_of_ne {f : BinaryQuadraticForm ℤ}
    (hf : IsReducedForm f) (hb : f.b ≠ 0) (hab : f.a ≠ f.b) (hac : f.a ≠ f.c) :
    IsReducedForm f.reflected ∧ f.reflected ≠ f := by
  rw [isReducedForm_iff] at hf ⊢
  obtain ⟨hba, hac_le, hsign⟩ := hf
  have hba_lt : |f.b| < f.a := by
    refine lt_of_le_of_ne hba fun h ↦ hab ?_
    have hnonneg : 0 ≤ f.b := hsign (Or.inl h)
    rwa [abs_of_nonneg hnonneg, eq_comm] at h
  have hac_lt : f.a < f.c := lt_of_le_of_ne hac_le hac
  refine ⟨⟨?_, ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · simpa only [reflected_a, reflected_b, abs_neg] using hba
  · simpa only [reflected_a, reflected_c] using hac_le
  · simp only [reflected_a, reflected_b, reflected_c, abs_neg] at h
    rcases h with h | h
    · exact absurd h hba_lt.ne
    · exact absurd h hac_lt.ne
  · have hbeq : f.reflected.b = f.b := congrArg BinaryQuadraticForm.b h
    rw [reflected_b] at hbeq
    exact hb (by omega)

/-- A reduced positive definite integral binary quadratic form `f` of discriminant `-n < 0` is
`SL(2, ℤ)`-equivalent to its reflection `f.reflected` if and only if
`f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem exists_smul_reflected_iff_of_isReducedForm {n : ℕ} [NeZero n]
    {f : BinaryQuadraticForm ℤ} (hfpos : f ∈ posDef n) (hf : IsReducedForm f) :
    (∃ γ : SL(2, ℤ), f = γ • f.reflected) ↔ f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  constructor
  · rintro ⟨γ, hγ⟩
    by_contra hne
    push Not at hne
    obtain ⟨hb, hab, hac⟩ := hne
    obtain ⟨hred', hne'⟩ := isReducedForm_reflected_of_ne hf hb hab hac
    obtain ⟨hd, ha⟩ := mem_posDef.mp hfpos
    have hfpos' : f.reflected ∈ posDef n :=
      mem_posDef.mpr ⟨(discrim_reflected f).trans hd, by simpa only [reflected_a] using ha⟩
    have hq :
        (Quotient.mk'' ⟨f, hfpos⟩ : orbitRel.Quotient SL(2, ℤ) (posDef n)) =
          Quotient.mk'' ⟨f.reflected, hfpos'⟩ :=
      Quotient.sound' ⟨γ, Subtype.ext (by simpa only [SubMulAction.val_smul] using hγ.symm)⟩
    have heq : (⟨f, hfpos⟩ : posDef n) = ⟨f.reflected, hfpos'⟩ :=
      orbit_mk_injOn_isReducedForm hf hred' hq
    exact hne' (congrArg Subtype.val heq).symm
  · rintro (hb | hab | hac)
    · refine ⟨1, ?_⟩
      ext <;> simp [hb]
    · refine ⟨ModularGroup.T⁻¹, ?_⟩
      have hT : ModularGroup.T • f = f.reflected := by
        ext
        · simp
        · simp [hab]
          ring
        · simp [hab]
      rw [← hT, inv_smul_smul]
    · refine ⟨ModularGroup.S, ?_⟩
      ext <;> simp [hac]

/-- **Cox's criterion for ambiguous primitive reduced forms (order-`2` equation)**: for `n ≠ 0`
with `-n ≡ 0, 1 (mod 4)` and `f ∈ primitiveReducedForms n`, the Picard class of `f` satisfies
`c ^ 2 = 1` if and only if `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem picClass_sq_eq_one_iff_of_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms n) :
    picClass (-n) hn ⟨f, inf_le_right (a := posDef n)
        (mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf)⟩ ^ 2 = 1 ↔
      f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  have hmem := mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf
  obtain ⟨hd, ha, hprim⟩ := (mem_posDef_inf_primitiveForms n).mp hmem
  have hfpos : f ∈ posDef n := mem_posDef.mpr ⟨hd, ha⟩
  obtain ⟨-, hred, -⟩ := (mem_primitiveReducedForms (NeZero.ne n)).mp hf
  have hneg : (-n : ℤ) < 0 := neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  exact (exists_eq_smul_reflected_iff_picClass_sq_eq_one hn hneg hd hprim ha).symm.trans
    (exists_smul_reflected_iff_of_isReducedForm hfpos hred)

/-- **Cox's criterion for ambiguous primitive reduced forms (`orderOf` form)**: for `n ≠ 0` with
`-n ≡ 0, 1 (mod 4)` and `f ∈ primitiveReducedForms n`, the Picard class of `f` has order at most `2`
if and only if `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms n) :
    orderOf (picClass (-n) hn ⟨f, inf_le_right (a := posDef n)
        (mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf)⟩) ≤ 2 ↔
      f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  have : Finite (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
    Finite.of_equiv _ (posDefProperClassEquivPic n hn)
  exact (orderOf_le_two_iff_sq_eq_one _).trans
    (picClass_sq_eq_one_iff_of_mem_primitiveReducedForms n hn hf)

/-- Proper-class version of `picClass_sq_eq_one_iff_of_mem_primitiveReducedForms`. -/
theorem posDefProperClassToPic_sq_eq_one_iff_of_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms n) :
    posDefProperClassToPic n hn (Quotient.mk _
        ⟨f, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf⟩) ^ 2 = 1 ↔
      f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  rw [posDefProperClassToPic_mk]
  exact picClass_sq_eq_one_iff_of_mem_primitiveReducedForms n hn hf

/-- Proper-class `orderOf` version of `orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms`. -/
theorem orderOf_posDefProperClassToPic_le_two_iff_of_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (hf : f ∈ primitiveReducedForms n) :
    orderOf (posDefProperClassToPic n hn (Quotient.mk _
        ⟨f, mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hf⟩)) ≤ 2 ↔
      f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  rw [posDefProperClassToPic_mk]
  exact orderOf_picClass_le_two_iff_of_mem_primitiveReducedForms n hn hf

/-- **Elementary-`2` criterion for `Pic(O_{-n})` (`x ^ 2 = 1` form)**: every element of the Picard
group of the quadratic order of discriminant `-n` squares to `1` if and only if every primitive
reduced form of discriminant `-n` satisfies `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    (∀ x : Pic (QuadraticOrder.numberFieldOrder (-n) hn), x ^ 2 = 1) ↔
      ∀ f ∈ primitiveReducedForms n, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  rw [(picClass_primitiveReducedForms_bijective n hn).surjective.forall]
  refine ⟨fun h f hf ↦ ?_, fun h f ↦ ?_⟩
  · exact (picClass_sq_eq_one_iff_of_mem_primitiveReducedForms n hn hf).mp (h ⟨f, hf⟩)
  · exact (picClass_sq_eq_one_iff_of_mem_primitiveReducedForms n hn f.property).mpr
      (h f.val f.property)

/-- **Elementary-`2` criterion for `Pic(O_{-n})` (`orderOf` form)**: every element of the Picard
group of the quadratic order of discriminant `-n` has order at most `2` if and only if every
primitive reduced form of discriminant `-n` satisfies `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`. -/
theorem forall_orderOf_pic_le_two_iff_forall_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    (∀ x : Pic (QuadraticOrder.numberFieldOrder (-n) hn), orderOf x ≤ 2) ↔
      ∀ f ∈ primitiveReducedForms n, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  have : Finite (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
    Finite.of_equiv _ (posDefProperClassEquivPic n hn)
  simp_rw [orderOf_le_two_iff_sq_eq_one]
  exact forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms n hn

end TauCeti.BinaryQuadraticForm

namespace CommGroup

open TauCeti

/-- Structure theorem for finite elementary-`2` abelian groups (additive form): for a finite
commutative group `G` of cardinality `2 ^ k` whose elements all satisfy `g ^ 2 = 1`, `Additive G`
is additively isomorphic to `Fin k → ZMod 2`. -/
theorem nonempty_addEquiv_fin_zmod_two_of_sq_eq_one
    {G : Type*} [CommGroup G] [Finite G] (h2 : ∀ g : G, g ^ 2 = 1) {k : ℕ}
    (hcard : Nat.card G = 2 ^ k) :
    Nonempty (Additive G ≃+ (Fin k → ZMod 2)) := by
  let φ : Additive G →+ ElementaryTwoQuotient G :=
    { toFun := fun a ↦ elementaryTwoQuotientMk (Additive.toMul a)
      map_zero' := elementaryTwoQuotientMk_one
      map_add' := fun a b ↦ elementaryTwoQuotientMk_mul (Additive.toMul a) (Additive.toMul b) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hsq : IsSquare (Additive.toMul a) :=
      (elementaryTwoQuotientMk_eq_zero_iff (Additive.toMul a)).mp ha
    obtain ⟨x, hx⟩ := hsq
    have hx1 : Additive.toMul a = 1 := by
      rw [hx, ← pow_two, h2 x]
    exact Additive.toMul.injective (by simpa using hx1)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨g, rfl⟩ := elementaryTwoQuotientMk_surjective y
    exact ⟨Additive.ofMul g, rfl⟩
  let eQuot : Additive G ≃+ ElementaryTwoQuotient G :=
    AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hpow : 2 ^ k = 2 ^ Module.finrank (ZMod 2) (ElementaryTwoQuotient G) := by
    rw [← hcard, ← Nat.card_congr Additive.toMul, Nat.card_congr eQuot.toEquiv,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hfin : Module.finrank (ZMod 2) (ElementaryTwoQuotient G) = k :=
    (Nat.pow_right_injective le_rfl hpow).symm
  obtain ⟨eLin⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := ZMod 2)
    (M := ElementaryTwoQuotient G) (M' := Fin k → ZMod 2) (by simpa using hfin)
  exact ⟨eQuot.trans eLin.toAddEquiv⟩

/-- Structure theorem for finite elementary-`2` abelian groups (multiplicative form): a commutative
group `G` of cardinality `2 ^ k` whose elements all satisfy `g ^ 2 = 1` is multiplicatively
isomorphic to `Multiplicative (Fin k → ZMod 2)`. -/
theorem nonempty_mulEquiv_multiplicative_fin_zmod_two_of_sq_eq_one
    {G : Type*} [CommGroup G] [Finite G] (h2 : ∀ g : G, g ^ 2 = 1) {k : ℕ}
    (hcard : Nat.card G = 2 ^ k) :
    Nonempty (G ≃* Multiplicative (Fin k → ZMod 2)) :=
  (nonempty_addEquiv_fin_zmod_two_of_sq_eq_one h2 hcard).map AddEquiv.toMultiplicativeRight

end CommGroup

namespace TauCeti.BinaryQuadraticForm

open GlobalNumberFields

/-- If every primitive reduced form of discriminant `-n` satisfies `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`
and there are `2 ^ k` primitive reduced forms, then `Pic(O_{-n})` is multiplicatively isomorphic to
`Multiplicative (Fin k → ZMod 2)`. -/
theorem nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {k : ℕ}
    (hamb : ∀ f ∈ primitiveReducedForms n, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c)
    (hcard : #(primitiveReducedForms n) = 2 ^ k) :
    Nonempty (Pic (QuadraticOrder.numberFieldOrder (-n) hn) ≃*
      Multiplicative (Fin k → ZMod 2)) := by
  have : Finite (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
    Finite.of_equiv _ (posDefProperClassEquivPic n hn)
  exact CommGroup.nonempty_mulEquiv_multiplicative_fin_zmod_two_of_sq_eq_one
    ((forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms n hn).mpr hamb)
    ((nat_card_pic n hn).trans hcard)

/-- Additive form of `nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms`:
`Additive (Pic(O_{-n})) ≃+ (Fin k → ZMod 2)`. -/
theorem nonempty_pic_addEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) {k : ℕ}
    (hamb : ∀ f ∈ primitiveReducedForms n, f.b = 0 ∨ f.a = f.b ∨ f.a = f.c)
    (hcard : #(primitiveReducedForms n) = 2 ^ k) :
    Nonempty (Additive (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) ≃+ (Fin k → ZMod 2)) :=
  (nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms n hn hamb hcard).map
    MulEquiv.toAdditiveLeft

/-- Sharpness witness at discriminant `-23`: the primitive reduced form `2x² + xy + 3y²` does not
satisfy `b = 0 ∨ a = b ∨ a = c`, so its Picard class does not have order dividing `2` and
`Pic(O_{-23})` is not elementary-`2`. -/
theorem not_forall_pic_sq_eq_one_neg_twenty_three :
    ¬ ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(23 : ℕ) : ℤ) (by decide)), x ^ 2 = 1 := by
  rw [forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms 23 (by decide)]
  push Not
  refine ⟨⟨2, 1, 3⟩, ?_, by decide⟩
  rw [mem_primitiveReducedForms (by decide), isPrimitive_iff, content_def]
  refine ⟨by decide, by decide, by decide⟩

end TauCeti.BinaryQuadraticForm

namespace QuadraticAlgebra

open TauCeti TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields

local instance instFactNotIsSquareNegNatCastRatAmbiguous (n : ℕ) [NeZero n] :
    Fact (¬ IsSquare (-(n : ℚ))) :=
  ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos n)))⟩

/-- For a positive squarefree integer `D` with `D ≡ 1` or `2 (mod 4)`, `-4D` is a fundamental
discriminant and `ℚ(√(-4D)) ≃ₐ[ℚ] ℚ(√(-D))`, so the ideal class group of `ℚ(√(-D))` is
multiplicatively isomorphic to `Pic(O_{-4D})`. -/
theorem nonempty_classGroup_mulEquiv_pic_four_mul
    (D : ℕ) [NeZero D] (hD : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2) :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ≃*
      Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega))) := by
  have hfund : Int.IsFundamentalDiscr (-(4 * D : ℕ) : ℤ) := by
    rw [show (-(4 * D : ℕ) : ℤ) = 4 * (-(D : ℤ)) by push_cast; ring,
      Int.isFundamentalDiscr_four_mul]
    refine ⟨Int.squarefree_natAbs.mp (by simpa using hD), ?_⟩
    omega
  have hmax :
      QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega) =
        maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0) :=
    (QuadraticOrder.numberFieldOrder_eq_maximal_iff _ (by omega)).mpr hfund
  let u : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
  let eAlg : QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0 ≃ₐ[ℚ]
      QuadraticAlgebra ℚ (-(D : ℚ)) 0 :=
    QuadraticAlgebra.smulOmegaEquiv u (by dsimp [u]; push_cast; ring)
  let eCl : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0)) :=
    RingEquiv.classGroupEquiv eAlg.symm.toRingEquiv
  let ePicMax : Pic (maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0)) ≃*
      ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0)) :=
    maximalOrderPicEquiv _
  let eMaxOrder : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega)) ≃*
      Pic (maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-(4 * D : ℕ) : ℤ) : ℚ) 0)) :=
    ClassGroup.mulEquiv
      (Subalgebra.equivOfEq _ _ (congrArg NumberFieldOrder.toSubalgebra hmax)).toRingEquiv
  exact ⟨eCl.trans (ePicMax.symm.trans eMaxOrder.symm)⟩

/-- If `D ≥ 1` is squarefree with `D ≡ 1` or `2 (mod 4)`, every primitive reduced form of
discriminant `-4D` satisfies `f.b = 0 ∨ f.a = f.b ∨ f.a = f.c`, and
`#(primitiveReducedForms (4 * D)) = 2 ^ k`, then the ideal class group of `ℚ(√(-D))` is
multiplicatively isomorphic to `Multiplicative (Fin k → ZMod 2)`. -/
theorem nonempty_classGroup_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    (D : ℕ) [NeZero D] (hD : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2) {k : ℕ}
    (hamb : ∀ f ∈ primitiveReducedForms (4 * D), f.b = 0 ∨ f.a = f.b ∨ f.a = f.c)
    (hcard : #(primitiveReducedForms (4 * D)) = 2 ^ k) :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) ≃*
      Multiplicative (Fin k → ZMod 2)) := by
  obtain ⟨e₁⟩ := nonempty_classGroup_mulEquiv_pic_four_mul D hD hmod
  obtain ⟨e₂⟩ := nonempty_pic_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    (4 * D) (by omega) hamb hcard
  exact ⟨e₁.trans e₂⟩

/-- The class group of `ℚ(√(-5))` is isomorphic to `Multiplicative (Fin 1 → ZMod 2)`, certified by
its two ambiguous primitive reduced forms `x² + 5y²` and `2x² + 2xy + 3y²` of discriminant
`-20`. -/
theorem nonempty_classGroup_sqrt_neg_five_mulEquiv_zmod_two :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-((5 : ℕ) : ℚ)) 0)) ≃*
      Multiplicative (Fin 1 → ZMod 2)) := by
  refine nonempty_classGroup_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    5 Nat.prime_five.squarefree (Or.inl rfl) (k := 1) ?_ ?_
  · decide +kernel
  · decide +kernel

/-- The class group of `ℚ(√(-6))` is isomorphic to `Multiplicative (Fin 1 → ZMod 2)` (testing the
`D ≡ 2 (mod 4)` branch), certified by the two ambiguous primitive reduced forms `x² + 6y²` and
`2x² + 3y²` of discriminant `-24`. -/
theorem nonempty_classGroup_sqrt_neg_six_mulEquiv_zmod_two :
    Nonempty (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-((6 : ℕ) : ℚ)) 0)) ≃*
      Multiplicative (Fin 1 → ZMod 2)) := by
  have hsf6 : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  refine nonempty_classGroup_mulEquiv_fin_zmod_two_of_forall_mem_primitiveReducedForms
    6 hsf6 (Or.inr rfl) (k := 1) ?_ ?_
  · decide +kernel
  · decide +kernel

end QuadraticAlgebra

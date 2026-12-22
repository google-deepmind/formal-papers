module

public import PaperLib.RingTheory.Polynomial.FixedDivisor

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.UniqueFactorizationDomain.WeightedPrimitivePair

/-!
# Image-Primitivity, Reduced Fractions, and Squarefree Denominators

Given an integral domain `D` with fraction field `K`, this module develops the bridge between
irreducibility and image-primitivity in `Polynomial.intValued D K`, together with reduced fraction
representations `f / b` (`f: D[X]`, `b: D`) and squarefree denominators:

1. **Irreducibility, powers, and image-primitivity**: over
   any domain, divisors and powers of image-primitive elements remain image-primitive, and any
   image-primitive polynomial that is irreducible in `K[X]` is irreducible in `intValued D K`. Over
   a principal ideal domain `D`, every irreducible element `F: intValued D K` of positive degree is
   image-primitive (`Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos`). Conversely, if
   `fixedDivisorPoly D f = Ideal.span {b}` with `b ≠ 0`, then `f / b` is image-primitive.
2. **Reduced fractions and squarefree denominators (
 )**: the predicate `Polynomial.IsReducedFraction f b F`
   (allowing non-primitive numerators `f` for constant polynomials), degree preservation,
   fixed-divisor membership bridge, construction from primitive polynomials and closure under
   products and powers over UFDs, existence over ACCP domains (`WfDvdMonoid D`), uniqueness up to
   associates over UFDs (`Polynomial.IsReducedFraction.associated_of_isReducedFraction`), invariance
   of reduced fractions and degree under `Associated` in `intValued D K`, primitivity of reduced
   numerators for image-primitive and positive-degree irreducible elements, and
   `Polynomial.HasSquarefreeDenom` with positive and negative `(ℤ, ℚ)` benchmark witnesses.

## Main declarations

* `Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos`, `Polynomial.IsImagePrimitive.of_dvd`,
  `Polynomial.isImagePrimitive_pow`,
  `Polynomial.isImagePrimitive_of_fixedDivisorPoly_eq_span_singleton`,
  `Polynomial.irreducible_of_isImagePrimitive_of_irreducible_map`: image-primitivity criteria.
* `Polynomial.IsReducedFraction`, `Polynomial.isReducedFraction_def`,
  `Polynomial.isReducedFraction_iff`, `Polynomial.IsReducedFraction.of_isPrimitive`,
  `Polynomial.IsReducedFraction.toIntValuedAlgHom`, `Polynomial.IsReducedFraction.mul`,
  `Polynomial.IsReducedFraction.pow`, `Polynomial.IsReducedFraction.finset_prod`,
  `Polynomial.IsReducedFraction.multiset_prod`, `Polynomial.exists_isReducedFraction`,
  `Polynomial.IsReducedFraction.associated_of_isReducedFraction`,
  `Polynomial.IsReducedFraction.isPrimitive_of_irreducible_of_natDegree_pos`,
  `Polynomial.IsReducedFraction.isPrimitive_of_isImagePrimitive`,
  `Polynomial.IsReducedFraction.associated_of_associated_intValued`,
  `Polynomial.associated_intValued_of_associated_isReducedFraction`,
  `Polynomial.natDegree_eq_of_associated_intValued`: reduced fraction API over ACCP domains and
  UFDs.
* `Polynomial.HasSquarefreeDenom`, `Polynomial.hasSquarefreeDenom_def`,
  `Polynomial.hasSquarefreeDenom_iff`, `Polynomial.IsReducedFraction.hasSquarefreeDenom_iff`,
  `Polynomial.HasSquarefreeDenom.squarefree_of_isReducedFraction`,
  `Polynomial.hasSquarefreeDenom_two_rat`, `Polynomial.hasSquarefreeDenom_ringChoose_two_rat`,
  `Polynomial.not_hasSquarefreeDenom_X_div_four_rat`: squarefree denominators and `(ℤ, ℚ)`
  benchmark witnesses.

## References

* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Polynomial

section ImagePrimitiveIrreducible

private lemma algebraMap_ne_zero_of_ne_zero {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {b : D} (hb : b ≠ 0) : algebraMap D K b ≠ 0 :=
  (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hb

private lemma exists_eval_ne_zero_of_infinite {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] [Infinite D] {F : intValued D K} (hdeg : 0 < (F : K[X]).natDegree) :
    ∃ a : D, intValuedEvalAlgHom (IsFractionRing.injective D K) a F ≠ 0 := by
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have hFK0 : (F : K[X]) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hfin_roots : {a : D | (F : K[X]).IsRoot (algebraMap D K a)}.Finite :=
    (finite_setOfPred_isRoot hFK0).preimage hinj.injOn
  obtain ⟨a, _, ha⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ hfin_roots.toFinset
  refine ⟨a, fun h0 ↦ ha ?_⟩
  rw [Set.Finite.mem_toFinset]
  change (F : K[X]).eval (algebraMap D K a) = 0
  rw [← algebraMap_intValuedEvalAlgHom hinj a F, h0, map_zero]

private lemma exists_eval_ne_zero_of_isField {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (hfield : IsField D)
    {F : intValued D K} (hF : Irreducible F) (hdeg : 0 < (F : K[X]).natDegree) :
    ∃ a : D, intValuedEvalAlgHom (IsFractionRing.injective D K) a F ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  by_cases hfin : Finite D
  · have hsurj : Function.Surjective (algebraMap D K) :=
      IsFractionRing.surjective_iff_isField.mpr hfield
    let e : intValued D K ≃+* K[X] :=
      RingEquiv.ofBijective (intValued D K).val.toRingHom
        ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, fun _ ↦ hsurj _⟩, rfl⟩⟩
    have hirrK : Irreducible (F : K[X]) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF
    by_cases hdeg1 : (F : K[X]).natDegree = 1
    · by_contra hzero
      push Not at hzero
      have hroots : ∀ a : D, algebraMap D K a ∈ (F : K[X]).roots.toFinset := fun a ↦ by
        rw [Multiset.mem_toFinset, mem_roots hirrK.ne_zero, IsRoot,
          ← algebraMap_intValuedEvalAlgHom hinj a F, hzero a, map_zero]
      let incl : D → (F : K[X]).roots.toFinset := fun a ↦ ⟨algebraMap D K a, hroots a⟩
      have hincl : Function.Injective incl := fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy)
      have hcard_le : Nat.card D ≤ Nat.card (F : K[X]).roots.toFinset :=
        Nat.card_le_card_of_injective incl hincl
      have hcard_rhs : Nat.card (F : K[X]).roots.toFinset = (F : K[X]).roots.toFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      have hle1 : Nat.card D ≤ 1 :=
        (hcard_le.trans_eq hcard_rhs).trans
          ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq hdeg1))
      exact not_lt_of_ge hle1 Finite.one_lt_card
    · refine ⟨0, fun h0 ↦ hdeg1 ?_⟩
      have hroot : (F : K[X]).IsRoot (algebraMap D K 0) := by
        rw [IsRoot, ← algebraMap_intValuedEvalAlgHom hinj 0 F, h0, map_zero]
      exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hirrK hroot)
  · have hinf : Infinite D := not_finite_iff_infinite.mp hfin
    exact exists_eval_ne_zero_of_infinite hdeg

private lemma natDegree_eq_zero_of_eq_algebraMap_mul_unit {D K : Type*} [CommRing D] [Field K]
    [Algebra D K] {F G : intValued D K} {d : D}
    (hFG : F = algebraMap D (intValued D K) d * G) (hGu : IsUnit G) :
    (F : K[X]).natDegree = 0 := by
  have hGdeg : (G : K[X]).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (hGu.map (intValued D K).val.toRingHom)
  have hcoe : (F : K[X]) = C (algebraMap D K d) * (G : K[X]) := by
    have hval := congrArg Subtype.val hFG
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Algebra.smul_def,
      Polynomial.algebraMap_apply] using hval
  have hle : (F : K[X]).natDegree ≤
      (C (algebraMap D K d)).natDegree + (G : K[X]).natDegree := by
    rw [hcoe]
    exact natDegree_mul_le
  rw [natDegree_C, hGdeg, zero_add] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Over a principal ideal domain `D` with fraction field `K`, every irreducible integer-valued
polynomial `F : intValued D K` of positive degree is image-primitive (`fixedDivisor F = ⊤`). -/
theorem Irreducible.isImagePrimitive_of_natDegree_pos {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hdeg : 0 < (F : K[X]).natDegree) :
    IsImagePrimitive F := by
  by_cases hfield : IsField D
  · obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_isField hfield hF hdeg
    obtain ⟨b, hb⟩ := hfield.mul_inv_cancel ha
    rw [isImagePrimitive_iff, Ideal.eq_top_iff_one, ← hb]
    exact (fixedDivisor F).mul_mem_right b (eval_mem_fixedDivisor F a)
  · have hinf : Infinite D :=
      not_finite_iff_infinite.mp fun _ ↦ hfield (Finite.isField_of_domain D)
    obtain ⟨a, ha0⟩ := exists_eval_ne_zero_of_infinite hdeg
    let d : D := Submodule.IsPrincipal.generator (fixedDivisor F)
    have hspan : Ideal.span {d} = fixedDivisor F := Ideal.span_singleton_generator (fixedDivisor F)
    have hd0 : d ≠ 0 := by
      intro hd
      have hbot : fixedDivisor F = ⊥ := by rw [← hspan, hd, Ideal.span_singleton_zero]
      have hmem : intValuedEvalAlgHom (IsFractionRing.injective D K) a F ∈ fixedDivisor F :=
        eval_mem_fixedDivisor F a
      rw [hbot, Ideal.mem_bot] at hmem
      exact ha0 hmem
    obtain ⟨G, hFG⟩ := (algebraMap_dvd_intValued_iff hd0).mpr hspan.ge
    rcases hF.isUnit_or_isUnit hFG with hdu | hGu
    · rw [isUnit_algebraMap_intValued_iff] at hdu
      rw [isImagePrimitive_iff, ← hspan, Ideal.span_singleton_eq_top]
      exact hdu
    · exact absurd (natDegree_eq_zero_of_eq_algebraMap_mul_unit hFG hGu) hdeg.ne'

/-- Any divisor of an image-primitive integer-valued polynomial is image-primitive. -/
theorem IsImagePrimitive.of_dvd {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {F G : intValued D K} (hF : IsImagePrimitive F) (hGF : G ∣ F) :
    IsImagePrimitive G := by
  obtain ⟨H, rfl⟩ := hGF
  rw [isImagePrimitive_iff, eq_top_iff] at hF ⊢
  refine hF.trans (fixedDivisor_le_iff.mpr fun a ↦ ?_)
  rw [map_mul]
  exact (fixedDivisor G).mul_mem_right _ (eval_mem_fixedDivisor G a)

/-- Every power of an image-primitive integer-valued polynomial is image-primitive. -/
theorem isImagePrimitive_pow {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {F : intValued D K} (hF : IsImagePrimitive F) :
    ∀ n : ℕ, IsImagePrimitive (F ^ n)
  | 0 => by simpa only [pow_zero] using isImagePrimitive_one
  | n + 1 => by
    rw [isImagePrimitive_iff_forall_isPrime]
    intro P hP hle
    exact hF.not_le_prime (P := P) (fixedDivisor_le_iff.mpr fun a ↦ hP.mem_of_pow_mem (n + 1)
      (by simpa only [map_pow] using fixedDivisor_le_iff.mp hle a))

/-- If `F : intValued D K` is image-primitive and irreducible as a polynomial in `K[X]`, then
`F` is irreducible in `intValued D K`. -/
theorem irreducible_of_isImagePrimitive_of_irreducible_map {D K : Type*} [CommRing D]
    [Field K] [Algebra D K] [IsFractionRing D K] {F : intValued D K}
    (himg : IsImagePrimitive F) (hirr : Irreducible (F : K[X])) : Irreducible F := by
  refine ⟨fun hFu ↦ hirr.not_isUnit (hFu.map (intValued D K).val.toRingHom), fun G H hGH ↦ ?_⟩
  have hK : (F : K[X]) = (G : K[X]) * (H : K[X]) := congrArg Subtype.val hGH
  rcases hirr.isUnit_or_isUnit hK with hGu | hHu
  · left
    exact isUnit_intValued_iff_natDegree_eq_zero_and_isImagePrimitive.mpr
      ⟨natDegree_eq_zero_of_isUnit hGu, himg.of_dvd ⟨H, hGH⟩⟩
  · right
    exact isUnit_intValued_iff_natDegree_eq_zero_and_isImagePrimitive.mpr
      ⟨natDegree_eq_zero_of_isUnit hHu, himg.of_dvd ⟨G, mul_comm G H ▸ hGH⟩⟩

/-- If `f : D[X]` has fixed divisor ideal `Ideal.span {b}` with `b ≠ 0` in a domain `D`, then
`C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)` is image-primitive in `intValued D K`. -/
theorem isImagePrimitive_of_fixedDivisorPoly_eq_span_singleton {D K : Type*} [CommRing D]
    [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K] {f : D[X]} {b : D} (hb : b ≠ 0)
    (hfd : fixedDivisorPoly D f = Ideal.span {b})
    (hmem : C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K :=
      (C_inv_mul_map_mem_intValued_iff hb).mpr hfd.le) :
    IsImagePrimitive (⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩ : intValued D K) := by
  let F : intValued D K := ⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩
  change IsImagePrimitive F
  rw [isImagePrimitive_iff, Ideal.eq_top_iff_one]
  have hle : fixedDivisorPoly D f ≤ Ideal.span {b} * fixedDivisor F := by
    rw [fixedDivisorPoly_le_iff]
    intro a
    rw [← mul_intValuedEvalAlgHom_C_inv_mul_map hb hmem a]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (eval_mem_fixedDivisor F a)
  have hmem_b : b ∈ Ideal.span {b} * fixedDivisor F := hle (hfd ▸ Ideal.subset_span rfl)
  have hfactor : ∀ x ∈ Ideal.span {b} * fixedDivisor F, ∃ y ∈ fixedDivisor F, x = b * y := by
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · rintro r hr s hs
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨t * s, (fixedDivisor F).mul_mem_left t hs, by ring⟩
    · rintro x₁ x₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, (fixedDivisor F).add_mem hy₁ hy₂, (mul_add b y₁ y₂).symm⟩
  obtain ⟨y, hy, hyb⟩ := hfactor b hmem_b
  have hy1 : y = 1 := mul_left_cancel₀ hb (hyb.symm.trans (mul_one b).symm)
  exact hy1 ▸ hy

end ImagePrimitiveIrreducible

/-! ### Reduced fraction representations and squarefree denominators -/

section ReducedFraction

section PrimitiveClosure

/-- Over a unique factorization domain `D`, the product of two primitive polynomials is primitive.
-/
theorem IsPrimitive.mul_of_ufd {D : Type*} [CommRing D] [UniqueFactorizationMonoid D]
    {p q : D[X]} (hp : p.IsPrimitive) (hq : q.IsPrimitive) : (p * q).IsPrimitive := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid D)
  exact hp.mul hq

/-- Over a unique factorization domain `D`, every power of a primitive polynomial is primitive. -/
theorem IsPrimitive.pow_of_ufd {D : Type*} [CommRing D] [UniqueFactorizationMonoid D]
    {p : D[X]} (hp : p.IsPrimitive) : ∀ n : ℕ, (p ^ n).IsPrimitive
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; exact (hp.pow_of_ufd n).mul_of_ufd hp

/-- Over a unique factorization domain `D`, the product of a multiset of primitive polynomials is
primitive. -/
theorem IsPrimitive.multiset_prod_of_ufd {D : Type*} [CommRing D] [UniqueFactorizationMonoid D]
    (s : Multiset D[X]) (hs : ∀ p ∈ s, p.IsPrimitive) : s.prod.IsPrimitive := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.prod_cons]
    exact (hs p (Multiset.mem_cons_self p s)).mul_of_ufd
      (ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq))

/-- Over a unique factorization domain `D`, a finite product of primitive polynomials is primitive.
-/
theorem IsPrimitive.finset_prod_of_ufd {D ι : Type*} [CommRing D] [UniqueFactorizationMonoid D]
    (s : Finset ι) (g : ι → D[X]) (hg : ∀ i ∈ s, (g i).IsPrimitive) :
    (∏ i ∈ s, g i).IsPrimitive :=
  IsPrimitive.multiset_prod_of_ufd (s.val.map g) fun _ hp ↦
    let ⟨i, hi, h⟩ := Multiset.mem_map.mp hp
    h ▸ hg i hi

end PrimitiveClosure

section IsReducedFractionAPI

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]

/-- A pair `(f, b) : D[X] × D` is a *reduced fraction representation* of `F : K[X]` if `b ≠ 0`,
no prime divisor of `b` divides every coefficient of `f`, and `F = C (algebraMap D K b)⁻¹ *
f.map (algebraMap D K)`. Notice `f` is not required to be primitive (for example, constant
polynomials `C c` have reduced fraction `(C c, 1)`). -/
@[expose] def IsReducedFraction (f : D[X]) (b : D) (F : K[X]) : Prop :=
  b ≠ 0 ∧ (∀ p : D, Prime p → p ∣ b → ∃ n : ℕ, ¬ p ∣ f.coeff n) ∧
    F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)

/-- Definitional unfolding of `Polynomial.IsReducedFraction`. -/
theorem isReducedFraction_def (f : D[X]) (b : D) (F : K[X]) :
    IsReducedFraction f b F =
      (b ≠ 0 ∧ (∀ p : D, Prime p → p ∣ b → ∃ n : ℕ, ¬ p ∣ f.coeff n) ∧
        F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)) := rfl

/-- Logical characterization of `Polynomial.IsReducedFraction`. -/
@[grind =]
theorem isReducedFraction_iff {f : D[X]} {b : D} {F : K[X]} :
    IsReducedFraction f b F ↔
      b ≠ 0 ∧ (∀ p : D, Prime p → p ∣ b → ∃ n : ℕ, ¬ p ∣ f.coeff n) ∧
        F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) := Iff.rfl

/-- The denominator `b` in a reduced fraction representation is nonzero. -/
theorem IsReducedFraction.ne_zero {f : D[X]} {b : D} {F : K[X]} (h : IsReducedFraction f b F) :
    b ≠ 0 := h.1

/-- No prime divisor of the denominator divides all coefficients of the numerator. -/
theorem IsReducedFraction.not_forall_dvd {f : D[X]} {b : D} {F : K[X]}
    (h : IsReducedFraction f b F) {p : D} (hp : Prime p) (hpb : p ∣ b) :
    ∃ n : ℕ, ¬ p ∣ f.coeff n := h.2.1 p hp hpb

/-- Fractional formula `F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K)`. -/
theorem IsReducedFraction.eq {f : D[X]} {b : D} {F : K[X]} (h : IsReducedFraction f b F) :
    F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) := h.2.2

/-- A reduced fraction representation preserves `natDegree` when `algebraMap D K` is injective. -/
theorem IsReducedFraction.natDegree_eq [IsFractionRing D K] {f : D[X]} {b : D} {F : K[X]}
    (h : IsReducedFraction f b F) : F.natDegree = f.natDegree := by
  have hbK : algebraMap D K b ≠ 0 := algebraMap_ne_zero_of_ne_zero h.ne_zero
  rw [h.eq, natDegree_C_mul (inv_ne_zero hbK),
    natDegree_map_eq_of_injective (IsFractionRing.injective D K)]

/-- A reduced fraction representation preserves `degree` when `algebraMap D K` is injective. -/
theorem IsReducedFraction.degree_eq [IsFractionRing D K] {f : D[X]} {b : D} {F : K[X]}
    (h : IsReducedFraction f b F) : F.degree = f.degree := by
  have hbK : algebraMap D K b ≠ 0 := algebraMap_ne_zero_of_ne_zero h.ne_zero
  rw [h.eq, degree_C_mul (inv_ne_zero hbK),
    degree_map_eq_of_injective (IsFractionRing.injective D K)]

/-- A polynomial with reduced fraction `(f, b)` is `D`-valued iff `fixedDivisorPoly D f ≤
Ideal.span {b}`. -/
theorem IsReducedFraction.mem_intValued_iff [IsFractionRing D K] {f : D[X]} {b : D} {F : K[X]}
    (h : IsReducedFraction f b F) :
    F ∈ intValued D K ↔ fixedDivisorPoly D f ≤ Ideal.span {b} := by
  rw [h.eq]
  exact C_inv_mul_map_mem_intValued_iff h.ne_zero

/-- Any primitive polynomial `h : D[X]` and nonzero denominator `d : D` form a reduced fraction
representation of `C (algebraMap D K d)⁻¹ * h.map (algebraMap D K)`. -/
theorem IsReducedFraction.of_isPrimitive {h : D[X]} {d : D} (hh : h.IsPrimitive) (hd : d ≠ 0) :
    IsReducedFraction h d (C (algebraMap D K d)⁻¹ * h.map (algebraMap D K)) := by
  refine ⟨hd, fun p hp _ ↦ ?_, rfl⟩
  by_contra hall
  push Not at hall
  exact hp.not_isUnit (hh p (by rw [C_dvd_iff_dvd_coeff]; exact hall))

/-- Every primitive polynomial `h : D[X]` has reduced fraction `(h, 1)` inside `intValued D K`. -/
theorem IsReducedFraction.toIntValuedAlgHom [IsDomain D] {h : D[X]} (hh : h.IsPrimitive) :
    IsReducedFraction h 1 ((Polynomial.toIntValuedAlgHom D K h : intValued D K) : K[X]) := by
  rw [show ((Polynomial.toIntValuedAlgHom D K h : intValued D K) : K[X]) =
      C (algebraMap D K 1)⁻¹ * h.map (algebraMap D K) by
    rw [coe_toIntValuedAlgHom, map_one, inv_one, C_1, one_mul]]
  exact IsReducedFraction.of_isPrimitive hh one_ne_zero

/-- Over a unique factorization domain `D`, the product of two reduced fractions with primitive
numerators is again a reduced fraction. -/
theorem IsReducedFraction.mul [IsDomain D] [UniqueFactorizationMonoid D] {f₁ f₂ : D[X]}
    {b₁ b₂ : D} {F₁ F₂ : K[X]} (hf₁ : f₁.IsPrimitive) (hf₂ : f₂.IsPrimitive)
    (h₁ : IsReducedFraction f₁ b₁ F₁) (h₂ : IsReducedFraction f₂ b₂ F₂) :
    IsReducedFraction (f₁ * f₂) (b₁ * b₂) (F₁ * F₂) := by
  have hK : F₁ * F₂ =
      C (algebraMap D K (b₁ * b₂))⁻¹ * (f₁ * f₂).map (algebraMap D K) := by
    rw [h₁.eq, h₂.eq, Polynomial.map_mul, map_mul, mul_inv, C_mul]
    ring
  rw [hK]
  exact IsReducedFraction.of_isPrimitive (hf₁.mul_of_ufd hf₂)
    (mul_ne_zero h₁.ne_zero h₂.ne_zero)

/-- Over a unique factorization domain `D`, powers of a reduced fraction with primitive numerator
remain reduced fractions for `F ^ n`. -/
theorem IsReducedFraction.pow [IsDomain D] [UniqueFactorizationMonoid D] {f : D[X]} {b : D}
    (hf : f.IsPrimitive) (hb : b ≠ 0) {F : intValued D K}
    (hred : IsReducedFraction f b (F : K[X])) (n : ℕ) :
    IsReducedFraction (f ^ n) (b ^ n) ((F ^ n : intValued D K) : K[X]) := by
  rw [show ((F ^ n : intValued D K) : K[X]) =
      C (algebraMap D K (b ^ n))⁻¹ * (f ^ n).map (algebraMap D K) by
    rw [Subalgebra.coe_pow, hred.eq, mul_pow, ← C_pow, Polynomial.map_pow, inv_pow, ← map_pow]]
  exact IsReducedFraction.of_isPrimitive (hf.pow_of_ufd n) (pow_ne_zero n hb)

/-- Over a unique factorization domain `D`, a multiset product of integer-valued polynomials with
primitive reduced numerators has reduced fraction `(L.map hfun).prod / (L.map dfun).prod`. -/
theorem IsReducedFraction.multiset_prod [IsDomain D] [UniqueFactorizationMonoid D]
    (L : Multiset (intValued D K)) (hfun : intValued D K → D[X]) (dfun : intValued D K → D)
    (hrfun : ∀ H : intValued D K, IsReducedFraction (hfun H) (dfun H) (H : K[X]))
    (hprim : ∀ H ∈ L, (hfun H).IsPrimitive) :
    IsReducedFraction (L.map hfun).prod (L.map dfun).prod (L.prod : K[X]) := by
  have hprim_prod := IsPrimitive.multiset_prod_of_ufd (L.map hfun)
    fun _ hp ↦ let ⟨H, hH, h⟩ := Multiset.mem_map.mp hp; h ▸ hprim H hH
  have hne_prod : (L.map dfun).prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
    let ⟨H, _, hH0⟩ := Multiset.mem_map.mp h0; (hrfun H).ne_zero hH0
  have hK_eq : (L.prod : K[X]) =
      C (algebraMap D K (L.map dfun).prod)⁻¹ * (L.map hfun).prod.map (algebraMap D K) := by
    clear hprim_prod hne_prod hprim
    induction L using Multiset.induction_on with
    | empty => simp
    | cons H L ih =>
      rw [Multiset.prod_cons, Subalgebra.coe_mul, ih, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, (hrfun H).eq, Polynomial.map_mul, map_mul, mul_inv,
        C_mul]
      ring
  rw [hK_eq]
  exact IsReducedFraction.of_isPrimitive hprim_prod hne_prod

/-- Over a unique factorization domain `D`, a finite product of integer-valued polynomials with
primitive reduced numerators has reduced fraction `(∏ i ∈ s, hfun i) / (∏ i ∈ s, dfun i)`. -/
theorem IsReducedFraction.finset_prod [IsDomain D] [UniqueFactorizationMonoid D] {ι : Type*}
    (s : Finset ι) (G : ι → intValued D K) (hfun : ι → D[X]) (dfun : ι → D)
    (hrfun : ∀ i ∈ s, IsReducedFraction (hfun i) (dfun i) (G i : K[X]))
    (hprim : ∀ i ∈ s, (hfun i).IsPrimitive) :
    IsReducedFraction (∏ i ∈ s, hfun i) (∏ i ∈ s, dfun i)
      (((∏ i ∈ s, G i : intValued D K) : K[X])) := by
  have hprim_prod := IsPrimitive.finset_prod_of_ufd s hfun hprim
  have hne_prod : ∏ i ∈ s, dfun i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hrfun i hi).ne_zero
  have hK_eq : (((∏ i ∈ s, G i : intValued D K) : K[X])) =
      C (algebraMap D K (∏ i ∈ s, dfun i))⁻¹ * (∏ i ∈ s, hfun i).map (algebraMap D K) := by
    change (intValued D K).val (∏ i ∈ s, G i) = _
    rw [map_prod, Polynomial.map_prod, map_prod, ← Finset.prod_inv_distrib, map_prod C,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ (hrfun i hi).eq
  rw [hK_eq]
  exact IsReducedFraction.of_isPrimitive hprim_prod hne_prod

end IsReducedFractionAPI

private lemma C_dvd_of_forall_dvd_coeff {D : Type*} [CommRing D] {p : D} {f : D[X]}
    (hcoeff : ∀ n : ℕ, p ∣ f.coeff n) : C p ∣ f := by
  classical
  let f' : D[X] := ∑ n ∈ f.support, monomial n (Classical.choose (hcoeff n))
  refine ⟨f', ?_⟩
  calc
    f = ∑ n ∈ f.support, monomial n (f.coeff n) := f.as_sum_support
    _ = ∑ n ∈ f.support, C p * monomial n (Classical.choose (hcoeff n)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [C_mul_monomial, ← Classical.choose_spec (hcoeff n)]
    _ = C p * f' := by rw [Finset.mul_sum]

private lemma exists_isReducedFraction_aux {D K : Type*} [CommRing D] [WfDvdMonoid D]
    [Field K] [Algebra D K] [IsFractionRing D K] (F : K[X]) :
    ∀ b : D, b ≠ 0 → ∀ f : D[X], F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) →
      ∃ (f' : D[X]) (b' : D), IsReducedFraction f' b' F := by
  intro b
  refine (wellFounded_dvdNotUnit (α := D)).induction
    (C := fun b : D ↦ b ≠ 0 → ∀ f : D[X], F = C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) →
      ∃ (f' : D[X]) (b' : D), IsReducedFraction f' b' F) b ?_
  intro b ih hb f hF
  by_cases hred : ∀ p : D, Prime p → p ∣ b → ∃ n : ℕ, ¬ p ∣ f.coeff n
  · exact ⟨f, b, hb, hred, hF⟩
  · push Not at hred
    obtain ⟨p, hp, ⟨b', hb_eq⟩, hcoeff⟩ := hred
    obtain ⟨f', hf_eq⟩ := C_dvd_of_forall_dvd_coeff hcoeff
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul (hb_eq ▸ hb)
    have hlt : DvdNotUnit b' b := ⟨hb'0, p, hp.not_isUnit, by rw [hb_eq, mul_comm]⟩
    have hpK : algebraMap D K p ≠ 0 := algebraMap_ne_zero_of_ne_zero hp.ne_zero
    have hF' : F = C (algebraMap D K b')⁻¹ * f'.map (algebraMap D K) := by
      rw [hF, hb_eq, hf_eq, map_mul, Polynomial.map_mul, map_C, mul_inv, C_mul]
      calc
        C (algebraMap D K p)⁻¹ * C (algebraMap D K b')⁻¹ *
            (C (algebraMap D K p) * f'.map (algebraMap D K))
            = C (algebraMap D K b')⁻¹ *
                (C (algebraMap D K p)⁻¹ * C (algebraMap D K p) * f'.map (algebraMap D K)) := by
              ring
        _ = C (algebraMap D K b')⁻¹ * f'.map (algebraMap D K) := by
              rw [← C_mul, inv_mul_cancel₀ hpK, C_1, one_mul]
    exact ih b' hlt hb'0 f' hF'

/-- Every polynomial `F : K[X]` over the fraction field `K` of a domain `D` with ACCP
(`WfDvdMonoid D`) admits a reduced fraction representation `(f, b)`. -/
theorem exists_isReducedFraction {D K : Type*} [CommRing D] [IsDomain D] [WfDvdMonoid D]
    [Field K] [Algebra D K] [IsFractionRing D K] (F : K[X]) :
    ∃ (f : D[X]) (b : D), IsReducedFraction f b F := by
  obtain ⟨b₀, hb₀, hspec⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors D) F
  have hb₀0 : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have hb₀K : algebraMap D K b₀ ≠ 0 := algebraMap_ne_zero_of_ne_zero hb₀0
  have hF : F = C (algebraMap D K b₀)⁻¹ *
      (IsLocalization.integerNormalization (nonZeroDivisors D) F).map (algebraMap D K) := by
    rw [hspec, Algebra.smul_def, algebraMap_apply, ← smul_eq_C_mul,
      smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb₀K, C_1, one_mul]
  exact exists_isReducedFraction_aux F b₀ hb₀0 _ hF

private lemma isUnit_of_reduced_coprime_aux {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {f₁ f₂ : D[X]} {d b₁' b₂' : D} (hd0 : d ≠ 0)
    (hred : ∀ p : D, Prime p → p ∣ d * b₁' → ∃ n : ℕ, ¬ p ∣ f₁.coeff n)
    (hmin : ∀ ℓ : D, ℓ ∣ b₁' → ℓ ∣ b₂' → IsUnit ℓ)
    (heq : C (d * b₂') * f₁ = C (d * b₁') * f₂) (hb₁'0 : b₁' ≠ 0) :
    IsUnit b₁' := by
  by_contra hnu
  obtain ⟨p, hpirr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb₁'0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hp_not_dvd_b₂' : ¬ p ∣ b₂' := fun hpb₂' ↦ hp.not_isUnit (hmin p hpdvd hpb₂')
  have heq' : C b₂' * f₁ = C b₁' * f₂ := by
    have hCd : C d ≠ 0 := C_ne_zero.mpr hd0
    have hmul : C d * (C b₂' * f₁) = C d * (C b₁' * f₂) := by
      simpa only [C_mul, mul_assoc] using heq
    exact mul_left_cancel₀ hCd hmul
  obtain ⟨n, hn⟩ := hred p hp (dvd_mul_of_dvd_right hpdvd d)
  have hcoeff := congrArg (fun q : D[X] ↦ q.coeff n) heq'
  simp only [coeff_C_mul] at hcoeff
  have hpdvd_prod : p ∣ b₂' * f₁.coeff n := by
    rw [hcoeff]
    exact dvd_mul_of_dvd_left hpdvd (f₂.coeff n)
  exact hn ((hp.dvd_or_dvd hpdvd_prod).resolve_left hp_not_dvd_b₂')

/-- Over a unique factorization domain `D`, any two reduced fraction representations of the same
polynomial `F : K[X]` have associated denominators and associated numerators. -/
theorem IsReducedFraction.associated_of_isReducedFraction {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {f₁ f₂ : D[X]} {b₁ b₂ : D} {F : K[X]}
    (h₁ : IsReducedFraction f₁ b₁ F) (h₂ : IsReducedFraction f₂ b₂ F) :
    Associated b₁ b₂ ∧ Associated f₁ f₂ := by
  have hb₁K : algebraMap D K b₁ ≠ 0 := algebraMap_ne_zero_of_ne_zero h₁.ne_zero
  have hb₂K : algebraMap D K b₂ ≠ 0 := algebraMap_ne_zero_of_ne_zero h₂.ne_zero
  have heqK : C (algebraMap D K b₂) * f₁.map (algebraMap D K) =
      C (algebraMap D K b₁) * f₂.map (algebraMap D K) := by
    have hF := h₁.eq.symm.trans h₂.eq
    have hmul := congrArg (fun p : K[X] ↦ C (algebraMap D K b₁) * (C (algebraMap D K b₂) * p)) hF
    calc
      C (algebraMap D K b₂) * f₁.map (algebraMap D K)
          = C (algebraMap D K b₁) * (C (algebraMap D K b₂) *
              (C (algebraMap D K b₁)⁻¹ * f₁.map (algebraMap D K))) := by
        rw [mul_left_comm (C (algebraMap D K b₂)), ← mul_assoc (C (algebraMap D K b₁)), ← C_mul,
          mul_inv_cancel₀ hb₁K, C_1, one_mul]
      _ = C (algebraMap D K b₁) * (C (algebraMap D K b₂) *
              (C (algebraMap D K b₂)⁻¹ * f₂.map (algebraMap D K))) := hmul
      _ = C (algebraMap D K b₁) * f₂.map (algebraMap D K) := by
        rw [← mul_assoc (C (algebraMap D K b₂)), ← C_mul, mul_inv_cancel₀ hb₂K, C_1, one_mul]
  have heq : C b₂ * f₁ = C b₁ * f₂ := by
    apply map_injective (algebraMap D K) (IsFractionRing.injective D K)
    simpa only [Polynomial.map_mul, map_C] using heqK
  obtain ⟨d, b₁', b₂', hd0, hb₁_eq, hb₂_eq, hmin⟩ :=
    TauCeti.exists_eq_pow_mul_and_forall_isUnit_of_pow_dvd (α := D) one_ne_zero one_ne_zero
      (b := b₂) (Or.inl h₁.ne_zero)
  simp only [pow_one] at hb₁_eq hb₂_eq hmin
  have hb₁'0 : b₁' ≠ 0 := right_ne_zero_of_mul (hb₁_eq ▸ h₁.ne_zero)
  have hb₂'0 : b₂' ≠ 0 := right_ne_zero_of_mul (hb₂_eq ▸ h₂.ne_zero)
  have hu₁ : IsUnit b₁' := isUnit_of_reduced_coprime_aux hd0
    (fun p hp hpb ↦ h₁.not_forall_dvd hp (hb₁_eq ▸ hpb)) hmin
    (by rwa [← hb₂_eq, ← hb₁_eq]) hb₁'0
  have hu₂ : IsUnit b₂' := isUnit_of_reduced_coprime_aux hd0
    (fun p hp hpb ↦ h₂.not_forall_dvd hp (hb₂_eq ▸ hpb)) (fun ℓ h₂' h₁' ↦ hmin ℓ h₁' h₂')
    (by rwa [← hb₁_eq, ← hb₂_eq, eq_comm]) hb₂'0
  obtain ⟨u₁, hu₁_eq⟩ := hu₁
  obtain ⟨u₂, hu₂_eq⟩ := hu₂
  refine ⟨?_, ?_⟩
  · refine ⟨u₁⁻¹ * u₂, ?_⟩
    rw [hb₁_eq, hb₂_eq, ← hu₁_eq, ← hu₂_eq, Units.val_mul, mul_assoc,
      ← mul_assoc (u₁ : D), Units.mul_inv, one_mul]
  · have heq' : C (u₂ : D) * f₁ = C (u₁ : D) * f₂ := by
      rw [hu₁_eq, hu₂_eq]
      have hCd : C d ≠ 0 := C_ne_zero.mpr hd0
      have hmul : C d * (C b₂' * f₁) = C d * (C b₁' * f₂) := by
        simpa only [hb₁_eq, hb₂_eq, C_mul, mul_assoc] using heq
      exact mul_left_cancel₀ hCd hmul
    refine ⟨Units.map C.toMonoidHom (u₂ * u₁⁻¹), ?_⟩
    rw [Units.coe_map]
    change f₁ * C ((u₂ * u₁⁻¹ : Dˣ) : D) = f₂
    rw [Units.val_mul, C_mul, mul_comm f₁, mul_assoc, mul_left_comm (C (u₂ : D)),
      heq', ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]

/-- If `F : intValued D K` is irreducible of positive degree over a UFD `D` and `(f, b)` is a
reduced fraction representation of `(F : K[X])`, then `f` is primitive in `D[X]`. -/
theorem IsReducedFraction.isPrimitive_of_irreducible_of_natDegree_pos {D K : Type*} [CommRing D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hdeg : 0 < (F : K[X]).natDegree)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X])) : f.IsPrimitive := by
  intro r hr
  by_contra hru
  have hf0 : f ≠ 0 := by
    intro hf0
    have hFdeg : (F : K[X]).natDegree = 0 := by rw [hred.natDegree_eq, hf0, natDegree_zero]
    exact absurd hFdeg hdeg.ne'
  obtain ⟨g, hfg⟩ := hr
  have hr0 : r ≠ 0 := fun hr0 ↦ hf0 (by rw [hfg, hr0, C_0, zero_mul])
  obtain ⟨p, hpirr, c, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hcp : C p ∣ f := ⟨C c * g, by rw [hfg, C_mul, mul_assoc]⟩
  have hcoeff : ∀ n : ℕ, p ∣ f.coeff n := fun n ↦ by
    obtain ⟨q, hq⟩ := hcp
    rw [hq, coeff_C_mul]
    exact dvd_mul_right p (q.coeff n)
  have hp_not_dvd_b : ¬ p ∣ b := fun hpb ↦ by
    obtain ⟨n, hn⟩ := hred.not_forall_dvd hp hpb
    exact hn (hcoeff n)
  have hdiv : ∀ a : D, p ∣ intValuedEvalAlgHom (IsFractionRing.injective D K) a F := by
    intro a
    have hmul : b * intValuedEvalAlgHom (IsFractionRing.injective D K) a F = f.eval a := by
      have hmem : C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K :=
        hred.eq ▸ F.property
      have hF' : (⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩ : intValued D K) = F :=
        Subtype.ext hred.eq.symm
      rw [← hF']
      exact mul_intValuedEvalAlgHom_C_inv_mul_map hred.ne_zero hmem a
    have hpf : p ∣ f.eval a := by
      obtain ⟨q, hq⟩ := hcp
      rw [hq, eval_mul, eval_C]
      exact dvd_mul_right p (q.eval a)
    rw [← hmul] at hpf
    exact (hp.dvd_or_dvd hpf).resolve_left hp_not_dvd_b
  have hle : fixedDivisor F ≤ Ideal.span {p} :=
    fixedDivisor_le_iff.mpr fun a ↦ Ideal.mem_span_singleton.mpr (hdiv a)
  obtain ⟨G, hFG⟩ := (algebraMap_dvd_intValued_iff hp.ne_zero).mpr hle
  rcases hF.isUnit_or_isUnit hFG with hpu | hGu
  · rw [isUnit_algebraMap_intValued_iff] at hpu
    exact hp.not_isUnit hpu
  · exact absurd (natDegree_eq_zero_of_eq_algebraMap_mul_unit hFG hGu) hdeg.ne'

/-- Over a UFD `D`, if `H : intValued D K` is image-primitive and `(h, d)` is a reduced fraction
representation of `(H : K[X])`, then `h` is primitive in `D[X]`. -/
theorem IsReducedFraction.isPrimitive_of_isImagePrimitive {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {H : intValued D K} (himg : IsImagePrimitive H) {h : D[X]} {d : D}
    (hred : IsReducedFraction h d (H : K[X])) : h.IsPrimitive := by
  have hH0 : H ≠ 0 := fun h0 ↦ by
    rw [h0, isImagePrimitive_iff, fixedDivisor_zero] at himg
    exact bot_ne_top himg
  have hh0 : h ≠ 0 := fun hh ↦ hH0 <| Subtype.ext <| by
    rw [hred.eq, hh, Polynomial.map_zero, mul_zero]; rfl
  intro r hr
  by_contra hru
  obtain ⟨g, hhg⟩ := hr
  obtain ⟨p, hpirr, c, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hru
    (fun hr0 ↦ hh0 (by rw [hhg, hr0, C_0, zero_mul]))
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hcp : C p ∣ h := ⟨C c * g, by rw [hhg, C_mul, mul_assoc]⟩
  have hp_not_dvd_d : ¬ p ∣ d := fun hpd ↦ let ⟨n, hn⟩ := hred.not_forall_dvd hp hpd
    hn (by obtain ⟨q, hq⟩ := hcp; rw [hq, coeff_C_mul]; exact dvd_mul_right p _)
  have hdiv : ∀ a : D, p ∣ intValuedEvalAlgHom (IsFractionRing.injective D K) a H := fun a ↦ by
    have hmem : C (algebraMap D K d)⁻¹ * h.map (algebraMap D K) ∈ intValued D K :=
        hred.eq ▸ H.property
    have hmul : d * intValuedEvalAlgHom (IsFractionRing.injective D K) a H = h.eval a := by
      have hH' : (⟨C (algebraMap D K d)⁻¹ * h.map (algebraMap D K), hmem⟩ : intValued D K) = H :=
        Subtype.ext hred.eq.symm
      rw [← hH']
      exact mul_intValuedEvalAlgHom_C_inv_mul_map hred.ne_zero hmem a
    have hph : p ∣ h.eval a := by
      obtain ⟨q, hq⟩ := hcp
      rw [hq, eval_mul, eval_C]
      exact dvd_mul_right p _
    exact (hp.dvd_or_dvd (hmul ▸ hph)).resolve_left hp_not_dvd_d
  have hP := Ideal.isPrime_span_singleton_of_prime hp
  exact himg.not_le_prime (P := Ideal.span {p})
    (fixedDivisor_le_iff.mpr fun a ↦ Ideal.mem_span_singleton.mpr (hdiv a))

/-- Over a UFD `D`, associated elements `H₁` and `H₂` in `intValued D K` have associated
reduced denominators and associated reduced numerators. -/
theorem IsReducedFraction.associated_of_associated_intValued {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {H₁ H₂ : intValued D K} {h₁ h₂ : D[X]} {d₁ d₂ : D}
    (hr₁ : IsReducedFraction h₁ d₁ (H₁ : K[X])) (hr₂ : IsReducedFraction h₂ d₂ (H₂ : K[X]))
    (hassoc : Associated H₁ H₂) :
    Associated d₁ d₂ ∧ Associated h₁ h₂ := by
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨u₀, hu₀⟩ := isUnit_intValued_iff.mp u.isUnit
  have huK : ((u : intValued D K) : K[X]) = C (algebraMap D K u₀) := by rw [hu₀]; rfl
  have hH₂K : (H₂ : K[X]) =
      C (algebraMap D K d₁)⁻¹ * (C (u₀ : D) * h₁).map (algebraMap D K) := by
    rw [← hu, Subalgebra.coe_mul, huK, hr₁.eq, Polynomial.map_mul, map_C]
    ring
  have hred' : IsReducedFraction (C (u₀ : D) * h₁) d₁ (H₂ : K[X]) := by
    refine ⟨hr₁.ne_zero, fun p hp hpd ↦ ?_, hH₂K⟩
    obtain ⟨n, hn⟩ := hr₁.not_forall_dvd hp hpd
    exact ⟨n, fun hdvd ↦ hn (u₀.isUnit.dvd_mul_left.mp (by rwa [coeff_C_mul] at hdvd))⟩
  obtain ⟨hd, hh⟩ := hred'.associated_of_isReducedFraction hr₂
  exact ⟨hd, (associated_unit_mul_left h₁ (C (u₀ : D)) (isUnit_C.mpr u₀.isUnit)).symm.trans hh⟩

/-- Conversely, if reduced fraction representations of `H₁` and `H₂` in `intValued D K` have
associated denominators and associated numerators, then `H₁` and `H₂` are associated in
`intValued D K`. -/
theorem associated_intValued_of_associated_isReducedFraction {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    {H₁ H₂ : intValued D K} {h₁ h₂ : D[X]} {d₁ d₂ : D}
    (hr₁ : IsReducedFraction h₁ d₁ (H₁ : K[X])) (hr₂ : IsReducedFraction h₂ d₂ (H₂ : K[X]))
    (hd : Associated d₁ d₂) (hh : Associated h₁ h₂) : Associated H₁ H₂ := by
  obtain ⟨u_d, hud⟩ := hd
  obtain ⟨u_p, hup⟩ := hh
  obtain ⟨r, hr_unit, hr_eq⟩ := Polynomial.isUnit_iff.mp u_p.isUnit
  let u₀ : Dˣ := hr_unit.unit * u_d⁻¹
  refine ⟨(isUnit_algebraMap_intValued_iff.mpr u₀.isUnit).unit, Subtype.ext ?_⟩
  change (H₁ : K[X]) * C (algebraMap D K (u₀ : D)) = (H₂ : K[X])
  rw [hr₁.eq, hr₂.eq,
    show h₂.map (algebraMap D K) = h₁.map (algebraMap D K) * C (algebraMap D K r) by
      rw [← hup, Polynomial.map_mul, ← hr_eq, map_C],
    show algebraMap D K d₂ = algebraMap D K d₁ * algebraMap D K (u_d : D) by rw [← hud, map_mul],
    show algebraMap D K (u₀ : D) = algebraMap D K r * (algebraMap D K (u_d : D))⁻¹ by
      simp only [u₀, Units.val_mul, map_mul, IsUnit.unit_spec, map_units_inv],
    mul_inv, map_mul, C_mul]
  ring

/-- Associated elements in `intValued D K` have the same degree over `K`. -/
theorem natDegree_eq_of_associated_intValued {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] {H₁ H₂ : intValued D K} (h : Associated H₁ H₂) :
    (H₁ : K[X]).natDegree = (H₂ : K[X]).natDegree := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u₀, hu₀⟩ := isUnit_intValued_iff.mp u.isUnit
  have huK : ((u : intValued D K) : K[X]) = C (algebraMap D K (u₀ : D)) := by rw [hu₀]; rfl
  rw [show (H₂ : K[X]) = C (algebraMap D K (u₀ : D)) * (H₁ : K[X]) by
      rw [← hu, Subalgebra.coe_mul, huK, mul_comm],
    natDegree_C_mul (algebraMap_ne_zero_of_ne_zero u₀.ne_zero)]

/-- A polynomial `F : K[X]` has a *squarefree denominator* over `D` if it admits a reduced
fraction representation `(f, b)` with `Squarefree b`. -/
@[expose] def HasSquarefreeDenom (D : Type*) {K : Type*} [CommRing D] [Field K] [Algebra D K]
    (F : K[X]) : Prop :=
  ∃ (f : D[X]) (b : D), IsReducedFraction f b F ∧ Squarefree b

/-- Definitional unfolding of `Polynomial.HasSquarefreeDenom`. -/
theorem hasSquarefreeDenom_def (D : Type*) {K : Type*} [CommRing D] [Field K] [Algebra D K]
    (F : K[X]) :
    HasSquarefreeDenom D F =
      ∃ (f : D[X]) (b : D), IsReducedFraction f b F ∧ Squarefree b :=
  rfl

/-- Logical characterization of `Polynomial.HasSquarefreeDenom`. -/
@[grind =]
theorem hasSquarefreeDenom_iff (D : Type*) {K : Type*} [CommRing D] [Field K] [Algebra D K]
    {F : K[X]} :
    HasSquarefreeDenom D F ↔
      ∃ (f : D[X]) (b : D), IsReducedFraction f b F ∧ Squarefree b :=
  Iff.rfl

/-- Over a UFD `D`, `HasSquarefreeDenom D F` holds if and only if the denominator `b` of any
given reduced fraction representation `(f, b)` of `F` is squarefree. -/
theorem IsReducedFraction.hasSquarefreeDenom_iff {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {f : D[X]} {b : D} {F : K[X]} (h : IsReducedFraction f b F) :
    HasSquarefreeDenom D F ↔ Squarefree b := by
  refine ⟨fun ⟨_, _, h', hsq⟩ ↦ ?_, fun hsq ↦ ⟨f, b, h, hsq⟩⟩
  exact (h'.associated_of_isReducedFraction h).1.squarefree_iff.mp hsq

/-- If `F : K[X]` has a squarefree denominator over a UFD `D`, then the denominator of every
reduced fraction representation of `F` is squarefree. -/
theorem HasSquarefreeDenom.squarefree_of_isReducedFraction {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {f : D[X]} {b : D} {F : K[X]} (hF : HasSquarefreeDenom D F)
    (h : IsReducedFraction f b F) : Squarefree b :=
  h.hasSquarefreeDenom_iff.mp hF

/-- Concrete benchmark witness on `(ℤ, ℚ)`: the constant polynomial `2 : ℚ[X]` has squarefree
denominator over `ℤ` (witnessed by `(2 : ℤ[X], 1 : ℤ)`). -/
theorem hasSquarefreeDenom_two_rat : HasSquarefreeDenom ℤ (2 : ℚ[X]) := by
  refine ⟨2, 1, ⟨one_ne_zero, fun p hp h1 ↦ absurd (isUnit_of_dvd_one h1) hp.not_isUnit, ?_⟩,
    squarefree_one⟩
  simp

/-- Concrete benchmark witness on `(ℤ, ℚ)`: the binomial polynomial `Ring.choose (X : ℚ[X]) 2` has
squarefree denominator over `ℤ` (witnessed by `(X * (X - 1), 2)`). -/
theorem hasSquarefreeDenom_ringChoose_two_rat :
    HasSquarefreeDenom ℤ (Ring.choose (X : ℚ[X]) 2) := by
  refine ⟨X * (X - 1), 2, ⟨by decide, fun p hp _ ↦ ⟨2, fun hdvd ↦ ?_⟩, ?_⟩,
    (Int.prime_two).irreducible.squarefree⟩
  · have hcoeff : (X * (X - 1) : ℤ[X]).coeff 2 = 1 := by
      rw [mul_sub, mul_one, ← sq, coeff_sub, coeff_X_pow_self, coeff_X_of_ne_one (by decide),
        sub_zero]
    rw [hcoeff] at hdvd
    exact hp.not_isUnit (isUnit_of_dvd_one hdvd)
  · have h := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ 2
    rw [show (TauCeti.moduleNNRat : Module NNRat ℚ[X]) = inferInstanceAs (Module NNRat ℚ[X]) from
      Subsingleton.elim _ _] at h
    have hmul : (2 : ℚ[X]) * Ring.choose (X : ℚ[X]) 2 = X * (X - 1) := by
      simpa [descPochhammer_succ_right, smul_eq_C_mul, map_ofNat] using h
    calc
      Ring.choose (X : ℚ[X]) 2
          = C (algebraMap ℤ ℚ 2)⁻¹ * (2 * Ring.choose (X : ℚ[X]) 2) := by
        rw [← map_ofNat C 2, ← mul_assoc, ← C_mul]
        norm_num
      _ = C (algebraMap ℤ ℚ 2)⁻¹ * (X * (X - 1) : ℤ[X]).map (algebraMap ℤ ℚ) := by
        rw [hmul]
        simp

/-- Negative benchmark witness on `(ℤ, ℚ)`: `C (4⁻¹ : ℚ) * X` does not have a squarefree
denominator over `ℤ`. -/
theorem not_hasSquarefreeDenom_X_div_four_rat :
    ¬ HasSquarefreeDenom ℤ (C (4⁻¹ : ℚ) * X) := by
  have hred : IsReducedFraction (X : ℤ[X]) 4 (C (4⁻¹ : ℚ) * X) := by
    refine ⟨by decide, fun p hp _ ↦ ⟨1, fun hdvd ↦ ?_⟩, ?_⟩
    · rw [coeff_X_one] at hdvd
      exact hp.not_isUnit (isUnit_of_dvd_one hdvd)
    · simp
  rw [hred.hasSquarefreeDenom_iff]
  intro hsq
  have hu : IsUnit (2 : ℤ) := hsq 2 (by decide)
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

end ReducedFraction

end Polynomial

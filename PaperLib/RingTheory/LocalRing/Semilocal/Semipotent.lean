module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.SimpleRing.Corner
public import PaperLib.RingTheory.TwoSidedIdeal.Prime

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Semipotent Rings, Bounded Nilpotency Index, and Beidar's Simple Ring Theorem

This module (`PaperLib.RingTheory.LocalRing.Semilocal.Semipotent`) develops semipotent rings
(`PaperLib.IsSemipotentRing`, also called $I_0$-rings by Nicholson), rings of bounded index of
nilpotence (`PaperLib.HasBoundedNilpotencyIndex`), the sharp nilpotency bound $A^n = 0$ for
$n \times n$ matrices over arbitrary division rings, the prime-ring orthogonal idempotent bound
under bounded nilpotency index, and Beidar's structure theorem proving that every simple semipotent
ring of bounded nilpotency index is semisimple, left and right Artinian, and two-sided Goldie:

1. **Semipotent rings (`PaperLib.IsSemipotentRing`)**: right-ideal definition outside the Jacobson
   radical, equivalence with nonzero right ideals not contained in `Ring.jacobson R`, four-way
   left-right symmetric `List.TFAE` characterization (`PaperLib.isSemipotentRing_tfae`),
   opposite-ring and `RingEquiv` invariance, Nicholson's exchange-implies-semipotent theorem
   (`PaperLib.Ring.IsExchangeRing.isSemipotentRing`) with local, semisimple, semiperfect, and
   directed-colimit specializations, nonzero idempotents in every nonzero right ideal of a simple
   semipotent ring, and concrete witnesses on `ℚ`, `Matrix (Fin 2) (Fin 2) ℚ`, and `ℤ`.
2. **Bounded index of nilpotence (`PaperLib.HasBoundedNilpotencyIndex`) and Beidar's theorem**:
   definition and functoriality (`RingEquiv`, `MulOpposite`, `IsReduced`), nilpotency bound
   `A ^ n = 0` for nilpotent `n × n` matrices over any division ring
   (`PaperLib.Matrix.pow_eq_zero_of_isNilpotent`, `PaperLib.Matrix.hasBoundedNilpotencyIndex`),
   orthogonal-idempotent bounds in prime rings of nilpotency index `≤ n`
   (`PaperLib.IsPrimeRing.not_exists_orthogonal_idempotents_of_pow_nilpotent_eq_zero`,
   `PaperLib.IsPrimeRing.le_of_orthogonal_idempotents_of_pow_nilpotent_eq_zero`), Beidar's theorem
   that every simple semipotent ring of bounded nilpotency index is semisimple, left and right
   Artinian, and left, right, and two-sided Goldie
   (`PaperLib.IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
   `PaperLib.IsSimpleRing.isGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`), and
   sharpness on `DyadicMatrixDirectLimit`
   (`PaperLib.not_hasBoundedNilpotencyIndex_dyadicMatrixDirectLimit`,
   `PaperLib.not_isSemisimpleRing_dyadicMatrixDirectLimit`,
   `PaperLib.not_isArtinianRing_mulOpposite_dyadicMatrixDirectLimit`).

## Main declarations

* `PaperLib.IsSemipotentRing`, `PaperLib.isSemipotentRing_iff`,
  `PaperLib.isSemipotentRing_iff_ne_bot_not_subset_jacobson`,
  `PaperLib.isSemipotentRing_iff_exists_mul_right`, `PaperLib.isSemipotentRing_iff_forall_ideal`,
  `PaperLib.isSemipotentRing_iff_exists_mul_left`, `PaperLib.isSemipotentRing_tfae`,
  `PaperLib.isSemipotentRing_mulOpposite_iff`, `PaperLib.RingEquiv.isSemipotentRing`,
  `PaperLib.RingEquiv.isSemipotentRing_iff`.
* `PaperLib.Ring.IsExchangeRing.isSemipotentRing`, `PaperLib.IsLocalRing.isSemipotentRing`,
  `PaperLib.IsSemisimpleRing.isSemipotentRing`, `PaperLib.IsSemiperfectRing.isSemipotentRing`,
  `PaperLib.DirectLimit.instIsExchangeRing`,
  `PaperLib.IsSimpleRing.exists_ne_zero_isIdempotentElem_of_isSemipotentRing`.
* `PaperLib.isSemipotentRing_rat`, `PaperLib.isSemipotentRing_matrix_two_rat`,
  `PaperLib.not_isSemipotentRing_int`.
* `PaperLib.HasBoundedNilpotencyIndex`, `PaperLib.hasBoundedNilpotencyIndex_def`,
  `PaperLib.hasBoundedNilpotencyIndex_iff`, `PaperLib.RingEquiv.hasBoundedNilpotencyIndex`,
  `PaperLib.RingEquiv.hasBoundedNilpotencyIndex_iff`,
  `PaperLib.hasBoundedNilpotencyIndex_mulOpposite_iff`,
  `PaperLib.IsReduced.hasBoundedNilpotencyIndex`.
* `PaperLib.Matrix.pow_eq_zero_of_isNilpotent`, `PaperLib.Matrix.hasBoundedNilpotencyIndex`.
* `PaperLib.IsPrimeRing.not_exists_orthogonal_idempotents_of_pow_nilpotent_eq_zero`,
  `PaperLib.IsPrimeRing.le_of_orthogonal_idempotents_of_pow_nilpotent_eq_zero`,
  `PaperLib.IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
  `PaperLib.IsSimpleRing.isArtinianRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
`PaperLib.IsSimpleRing.isArtinianRing_mulOpposite_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
  `PaperLib.IsSimpleRing.isLeftGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
  `PaperLib.IsSimpleRing.isRightGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
  `PaperLib.IsSimpleRing.isGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex`,
  `PaperLib.isSemipotentRing_dyadicMatrixDirectLimit`,
  `PaperLib.not_hasBoundedNilpotencyIndex_dyadicMatrixDirectLimit`,
  `PaperLib.not_isSemisimpleRing_dyadicMatrixDirectLimit`,
  `PaperLib.not_isArtinianRing_mulOpposite_dyadicMatrixDirectLimit`.

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace PaperLib

/-! ### 1. Semipotent Rings (`IsSemipotentRing`) -/

section SemipotentDefs

variable (R : Type*) [Ring R]

/-- A ring `R` is *semipotent* (also called an $I_0$-ring by Nicholson) if every right ideal
`I : Submodule Rᵐᵒᵖ R` not contained in the Jacobson radical `Ring.jacobson R` contains a nonzero
idempotent element. -/
class IsSemipotentRing : Prop where
  /-- Every right ideal not contained in `Ring.jacobson R` contains a nonzero idempotent. -/
  exists_ne_zero_isIdempotentElem_of_not_subset_jacobson :
    ∀ I : Submodule Rᵐᵒᵖ R, ¬ ((I : Set R) ⊆ (Ring.jacobson R : Set R)) →
      ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e

variable {R}

/-- Unfolding characterization of `IsSemipotentRing`. -/
@[grind =]
theorem isSemipotentRing_iff :
    IsSemipotentRing R ↔
      ∀ I : Submodule Rᵐᵒᵖ R, ¬ ((I : Set R) ⊆ (Ring.jacobson R : Set R)) →
        ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e :=
  ⟨fun h ↦ h.exists_ne_zero_isIdempotentElem_of_not_subset_jacobson, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsSemipotentRing` restricting to nonzero right ideals `I ≠ ⊥` not
contained in `Ring.jacobson R`. -/
theorem isSemipotentRing_iff_ne_bot_not_subset_jacobson :
    IsSemipotentRing R ↔
      ∀ I : Submodule Rᵐᵒᵖ R, I ≠ ⊥ → ¬ ((I : Set R) ⊆ (Ring.jacobson R : Set R)) →
        ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e := by
  rw [isSemipotentRing_iff]
  refine ⟨fun h I _ hI ↦ h I hI, fun h I hI ↦ h I ?_ hI⟩
  rintro rfl
  exact hI fun x hx ↦ by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    rw [hx]
    exact (Ring.jacobson R).zero_mem

end SemipotentDefs

section SemipotentSymmetry

variable {R S : Type*} [Ring R] [Ring S]

/-- Right-multiple elementwise characterization of `IsSemipotentRing`: every `a ∉ Ring.jacobson R`
admits `r : R` such that `a * r` is a nonzero idempotent. -/
theorem isSemipotentRing_iff_exists_mul_right :
    IsSemipotentRing R ↔
      ∀ a : R, a ∉ Ring.jacobson R → ∃ r : R, a * r ≠ 0 ∧ IsIdempotentElem (a * r) := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ ⟨fun I hI ↦ ?_⟩⟩
  · have hnot : ¬ (((Submodule.span Rᵐᵒᵖ {a} : Submodule Rᵐᵒᵖ R) : Set R) ⊆
        (Ring.jacobson R : Set R)) :=
      fun hsub ↦ ha (hsub (Submodule.mem_span_singleton_self a))
    obtain ⟨e, heI, he0, he⟩ :=
      h.exists_ne_zero_isIdempotentElem_of_not_subset_jacobson _ hnot
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp heI
    have her : a * r.unop = e := by simpa [MulOpposite.smul_eq_mul_unop] using hr
    exact ⟨r.unop, her.symm ▸ he0, her.symm ▸ he⟩
  · obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
      by_contra! hsub
      exact hI hsub
    obtain ⟨r, har0, har⟩ := h a haJ
    have hmem : a * r ∈ I := by
      simpa [MulOpposite.smul_eq_mul_unop] using I.smul_mem (MulOpposite.op r) haI
    exact ⟨a * r, hmem, har0, har⟩

/-- Left-multiple elementwise characterization of `IsSemipotentRing`: every `a ∉ Ring.jacobson R`
admits `r : R` such that `r * a` is a nonzero idempotent. -/
theorem isSemipotentRing_iff_exists_mul_left :
    IsSemipotentRing R ↔
      ∀ a : R, a ∉ Ring.jacobson R → ∃ r : R, r * a ≠ 0 ∧ IsIdempotentElem (r * a) := by
  rw [isSemipotentRing_iff_exists_mul_right]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨r, har0, har⟩ := h a ha
    have he : (a * r) * (a * r) = a * r := har.eq
    refine ⟨r * (a * r), fun h0 ↦ har0 ?_, ?_⟩
    · calc a * r = (a * r) * (a * r) := he.symm
        _ = (a * r) * ((a * r) * (a * r)) := congrArg ((a * r) * ·) he.symm
        _ = a * ((r * (a * r)) * a) * r := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · change ((r * (a * r)) * a) * ((r * (a * r)) * a) = (r * (a * r)) * a
      calc ((r * (a * r)) * a) * ((r * (a * r)) * a)
        _ = r * ((a * r) * (a * r)) * (a * r) * a := by simp only [mul_assoc]
        _ = (r * (a * r)) * a := by rw [he, mul_assoc r (a * r) (a * r), he]
  · obtain ⟨r, hra0, hra⟩ := h a ha
    have he : (r * a) * (r * a) = r * a := hra.eq
    refine ⟨(r * a) * r, fun h0 ↦ hra0 ?_, ?_⟩
    · calc r * a = (r * a) * (r * a) := he.symm
        _ = (r * a) * ((r * a) * (r * a)) := congrArg ((r * a) * ·) he.symm
        _ = r * (a * ((r * a) * r)) * a := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    · change (a * ((r * a) * r)) * (a * ((r * a) * r)) = a * ((r * a) * r)
      calc (a * ((r * a) * r)) * (a * ((r * a) * r))
        _ = a * ((r * a) * (r * a)) * (r * a) * r := by simp only [mul_assoc]
        _ = a * ((r * a) * r) := by rw [he, mul_assoc a (r * a) (r * a), he, mul_assoc]

/-- Left-ideal characterization of `IsSemipotentRing`: every left ideal `I : Ideal R` not contained
in `Ring.jacobson R` contains a nonzero idempotent. -/
theorem isSemipotentRing_iff_forall_ideal :
    IsSemipotentRing R ↔
      ∀ I : Ideal R, ¬ (I ≤ Ring.jacobson R) → ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e := by
  rw [isSemipotentRing_iff_exists_mul_left]
  refine ⟨fun h I hI ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨a, haI, haJ⟩ : ∃ a ∈ I, a ∉ Ring.jacobson R := by
      by_contra! hle
      exact hI hle
    obtain ⟨r, hra0, hra⟩ := h a haJ
    exact ⟨r * a, I.mul_mem_left r haI, hra0, hra⟩
  · have hnot : ¬ (Ideal.span {a} ≤ Ring.jacobson R) :=
      fun hle ↦ ha (hle (Ideal.mem_span_singleton_self a))
    obtain ⟨e, heI, he0, he⟩ := h _ hnot
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp heI
    exact ⟨r, hr ▸ he0, hr ▸ he⟩

/-- **Four-way symmetric characterization of semipotent rings**: a ring `R` is semipotent iff every
element outside `Ring.jacobson R` has a nonzero idempotent right multiple, iff every left ideal not
contained in `Ring.jacobson R` contains a nonzero idempotent, iff every element outside
`Ring.jacobson R` has a nonzero idempotent left multiple. -/
theorem isSemipotentRing_tfae :
    List.TFAE [
      IsSemipotentRing R,
      ∀ a : R, a ∉ Ring.jacobson R → ∃ r : R, a * r ≠ 0 ∧ IsIdempotentElem (a * r),
      ∀ I : Ideal R, ¬ (I ≤ Ring.jacobson R) → ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e,
      ∀ a : R, a ∉ Ring.jacobson R → ∃ r : R, r * a ≠ 0 ∧ IsIdempotentElem (r * a)] := by
  tfae_have 1 ↔ 2 := isSemipotentRing_iff_exists_mul_right
  tfae_have 1 ↔ 3 := isSemipotentRing_iff_forall_ideal
  tfae_have 1 ↔ 4 := isSemipotentRing_iff_exists_mul_left
  tfae_finish

/-- Left-right symmetry of semipotent rings: `Rᵐᵒᵖ` is semipotent if and only if `R` is semipotent.
-/
theorem isSemipotentRing_mulOpposite_iff : IsSemipotentRing Rᵐᵒᵖ ↔ IsSemipotentRing R := by
  rw [isSemipotentRing_iff_exists_mul_right (R := Rᵐᵒᵖ),
    isSemipotentRing_iff_exists_mul_left (R := R)]
  refine ⟨fun h a ha ↦ ?_, fun h A hA ↦ ?_⟩
  · have hop : MulOpposite.op a ∉ Ring.jacobson Rᵐᵒᵖ :=
      mt TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp ha
    obtain ⟨R₀, h0, hidem⟩ := h (MulOpposite.op a) hop
    refine ⟨R₀.unop, fun hra ↦ h0 ?_, ?_⟩
    · exact MulOpposite.unop_injective (by simpa using hra)
    · change (R₀.unop * a) * (R₀.unop * a) = R₀.unop * a
      simpa using congrArg MulOpposite.unop hidem.eq
  · have hunop : A.unop ∉ Ring.jacobson R :=
      mt TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr hA
    obtain ⟨r, h0, hidem⟩ := h A.unop hunop
    refine ⟨MulOpposite.op r, fun hAr ↦ h0 ?_, ?_⟩
    · simpa using congrArg MulOpposite.unop hAr
    · change (A * MulOpposite.op r) * (A * MulOpposite.op r) = A * MulOpposite.op r
      exact MulOpposite.unop_injective (by simpa using hidem.eq)

private lemma ringEquiv_mem_jacobson_iff (f : R ≃+* S) {x : R} :
    f x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h y ↦ ?_, fun h z ↦ ?_⟩
  · have hu : IsUnit (f (1 + y * x)) := by simpa using h (f y)
    simpa using hu.map f.symm.toRingHom
  · have hu : IsUnit (f (1 + f.symm z * x)) := (h (f.symm z)).map f.toRingHom
    simpa using hu

/-- Transport of `IsSemipotentRing` along a ring equivalence `R ≃+* S`. -/
theorem RingEquiv.isSemipotentRing (f : R ≃+* S) [IsSemipotentRing R] : IsSemipotentRing S := by
  rw [isSemipotentRing_iff_exists_mul_right]
  intro b hb
  have hx : f.symm b ∉ Ring.jacobson R := by
    intro hmem
    exact hb (by simpa using (ringEquiv_mem_jacobson_iff f).mpr hmem)
  obtain ⟨r, hr0, hr⟩ := isSemipotentRing_iff_exists_mul_right.mp ‹_› (f.symm b) hx
  refine ⟨f r, fun h0 ↦ hr0 ?_, ?_⟩
  · apply f.injective
    simpa using h0
  · simpa using hr.map f.toRingHom

/-- A ring equivalence `R ≃+* S` preserves and reflects `IsSemipotentRing`. -/
theorem RingEquiv.isSemipotentRing_iff (f : R ≃+* S) : IsSemipotentRing R ↔ IsSemipotentRing S :=
  ⟨fun _ ↦ RingEquiv.isSemipotentRing f, fun _ ↦ RingEquiv.isSemipotentRing f.symm⟩

end SemipotentSymmetry

/-! ### 2. Exchange Rings, Classical Specializations, and Semipotence Witnesses -/

section SemipotentClassesAndWitnesses

variable {R : Type*} [Ring R]

/-- **Nicholson's theorem**: every exchange ring (`Ring.IsExchangeRing R`) is semipotent. -/
instance (priority := 100) Ring.IsExchangeRing.isSemipotentRing [Ring.IsExchangeRing R] :
    IsSemipotentRing R := by
  rw [isSemipotentRing_iff_exists_mul_left]
  intro a ha
  by_contra! hall
  have hleft_inv : ∀ y : R, ∃ z : R, z * (1 + y * a) = 1 := fun y ↦ by
    obtain ⟨e, u, v, he, hu, hv⟩ :=
      Ring.isExchangeElem_iff_exists_mul.mp (Ring.IsExchangeRing.isExchangeElem ((-y) * a))
    have he_mul : (u * (-y)) * a = e := by rwa [mul_assoc]
    have he_idem : IsIdempotentElem ((u * (-y)) * a) := he_mul.symm ▸ he
    have he0 : e = 0 := by
      by_contra he0
      exact hall (u * (-y)) (he_mul.symm ▸ he0) he_idem
    refine ⟨v, ?_⟩
    have hsub : 1 - (-y) * a = 1 + y * a := by
      rw [neg_mul, sub_neg_eq_add]
    rwa [hsub, he0, sub_zero] at hv
  refine ha (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_)
  obtain ⟨z, hz⟩ := hleft_inv y
  have hz_eq : 1 + (-(z * y)) * a = z := by
    calc 1 + (-(z * y)) * a = 1 - z * (y * a) := by rw [neg_mul, mul_assoc, sub_eq_add_neg]
      _ = z * (1 + y * a) - z * (y * a) := by rw [hz]
      _ = z := by rw [mul_add, mul_one, add_sub_cancel_right]
  obtain ⟨w, hw⟩ := hleft_inv (-(z * y))
  rw [hz_eq] at hw
  have hw_eq : w = 1 + y * a := by
    calc w = w * (z * (1 + y * a)) := by rw [hz, mul_one]
      _ = (w * z) * (1 + y * a) := (mul_assoc _ _ _).symm
      _ = 1 + y * a := by rw [hw, one_mul]
  exact isUnit_iff_exists.mpr ⟨z, by rwa [← hw_eq], hz⟩

/-- Every local ring is semipotent. -/
theorem IsLocalRing.isSemipotentRing [IsLocalRing R] : IsSemipotentRing R :=
  inferInstance

/-- Every semisimple ring is semipotent. -/
theorem IsSemisimpleRing.isSemipotentRing [IsSemisimpleRing R] : IsSemipotentRing R :=
  inferInstance

/-- Every semiperfect ring is semipotent. -/
theorem IsSemiperfectRing.isSemipotentRing [TauCeti.IsSemiperfectRing R] :
    IsSemipotentRing R :=
  inferInstance

/-- Directed colimits of exchange rings along unital ring homomorphisms are exchange rings (and
hence semipotent). -/
instance DirectLimit.instIsExchangeRing {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, Ring (G i)] [∀ i, Ring.IsExchangeRing (G i)]
    {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ i j (h : i ≤ j), T h}
    [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)]
    [∀ i j (h : i ≤ j), RingHomClass (T h) (G i) (G j)] [DirectedSystem G (f · · ·)] :
    Ring.IsExchangeRing (DirectLimit G f) where
  isExchangeElem x := by
    obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk f x
    exact (Ring.IsExchangeRing.isExchangeElem a).map (DirectLimit.Ring.of G f i)

private lemma jacobson_eq_bot_of_isSimpleRing [IsSimpleRing R] : Ring.jacobson R = ⊥ := by
  rcases IsSimpleRing.simple.eq_bot_or_eq_top (Ring.jacobson R).toTwoSided with hbot | htop
  · rw [eq_bot_iff]
    intro x hx
    exact (TwoSidedIdeal.mem_bot R).mp (hbot ▸ Ideal.mem_toTwoSided.mpr hx)
  · exfalso
    have h1 : (1 : R) ∈ Ring.jacobson R :=
      Ideal.mem_toTwoSided.mp (htop ▸ TwoSidedIdeal.mem_top R)
    exact (Ring.jacobson_lt_top R).ne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- In a simple semipotent ring `R`, every nonzero right ideal `I ≠ ⊥` contains a nonzero
idempotent element. -/
theorem IsSimpleRing.exists_ne_zero_isIdempotentElem_of_isSemipotentRing [IsSimpleRing R]
    [IsSemipotentRing R] {I : Submodule Rᵐᵒᵖ R} (hI : I ≠ ⊥) :
    ∃ e ∈ I, e ≠ 0 ∧ IsIdempotentElem e := by
  refine IsSemipotentRing.exists_ne_zero_isIdempotentElem_of_not_subset_jacobson I fun hsub ↦ ?_
  obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
  have hxJ : x ∈ Ring.jacobson R := hsub hxI
  rw [jacobson_eq_bot_of_isSimpleRing, Ideal.mem_bot] at hxJ
  exact hx0 hxJ

/-- The field of rational numbers `ℚ` is a semipotent ring. -/
theorem isSemipotentRing_rat : IsSemipotentRing ℚ :=
  inferInstance

/-- The noncommutative matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is a semipotent ring. -/
theorem isSemipotentRing_matrix_two_rat : IsSemipotentRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  inferInstance

/-- The ring of integers `ℤ` is not semipotent (`2 ∉ Ring.jacobson ℤ`, yet `2ℤ` has no nonzero
idempotents). -/
theorem not_isSemipotentRing_int : ¬ IsSemipotentRing ℤ := by
  intro h
  have h2 : (2 : ℤ) ∉ Ring.jacobson ℤ := by
    intro hmem
    have hu : IsUnit (1 + (1 : ℤ) * 2) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem 1
    rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> omega
  obtain ⟨r, hr0, hridem⟩ := isSemipotentRing_iff_exists_mul_right.mp h 2 h2
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hridem with h0 | h1
  · exact hr0 h0
  · omega

end SemipotentClassesAndWitnesses

/-! ### 3. Bounded Nilpotency Index and Division-Ring Matrix Bound -/

section BoundedNilpotencyIndex

variable (R : Type*) [Ring R]

/-- A ring `R` has *bounded index of nilpotence* (`HasBoundedNilpotencyIndex R`) if there exists an
integer `n > 0` such that `a ^ n = 0` for every nilpotent element `a : R`. -/
def HasBoundedNilpotencyIndex : Prop :=
  ∃ n > 0, ∀ a : R, IsNilpotent a → a ^ n = 0

/-- Definitional equality for `HasBoundedNilpotencyIndex`. -/
theorem hasBoundedNilpotencyIndex_def :
    HasBoundedNilpotencyIndex R = (∃ n > 0, ∀ a : R, IsNilpotent a → a ^ n = 0) := by rfl

variable {R}

/-- Unfolding equivalence for `HasBoundedNilpotencyIndex`. -/
@[grind =]
theorem hasBoundedNilpotencyIndex_iff :
    HasBoundedNilpotencyIndex R ↔ ∃ n > 0, ∀ a : R, IsNilpotent a → a ^ n = 0 := by rfl

/-- Transport of `HasBoundedNilpotencyIndex` along a ring equivalence `R ≃+* S`. -/
theorem RingEquiv.hasBoundedNilpotencyIndex {S : Type*} [Ring S] (f : R ≃+* S)
    (h : HasBoundedNilpotencyIndex R) : HasBoundedNilpotencyIndex S := by
  rcases h with ⟨n, hn, hpow⟩
  refine ⟨n, hn, fun b ⟨m, hbm⟩ ↦ ?_⟩
  have hnil : IsNilpotent (f.symm b) := ⟨m, by rw [← map_pow, hbm, map_zero]⟩
  have h0 := hpow (f.symm b) hnil
  calc b ^ n = f (f.symm b ^ n) := by rw [map_pow, f.apply_symm_apply]
    _ = 0 := by rw [h0, map_zero]

/-- A ring equivalence `R ≃+* S` preserves and reflects `HasBoundedNilpotencyIndex`. -/
theorem RingEquiv.hasBoundedNilpotencyIndex_iff {S : Type*} [Ring S] (f : R ≃+* S) :
    HasBoundedNilpotencyIndex R ↔ HasBoundedNilpotencyIndex S :=
  ⟨RingEquiv.hasBoundedNilpotencyIndex f, RingEquiv.hasBoundedNilpotencyIndex f.symm⟩

/-- Left-right symmetry of bounded nilpotency index: `Rᵐᵒᵖ` has bounded nilpotency index iff `R`
does. -/
theorem hasBoundedNilpotencyIndex_mulOpposite_iff :
    HasBoundedNilpotencyIndex Rᵐᵒᵖ ↔ HasBoundedNilpotencyIndex R := by
  rw [hasBoundedNilpotencyIndex_iff, hasBoundedNilpotencyIndex_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h a ⟨m, ham⟩ ↦ ?_, fun h A ⟨m, hAm⟩ ↦ ?_⟩
  · have hnil : IsNilpotent (MulOpposite.op a) := ⟨m, by rw [← MulOpposite.op_pow, ham,
      MulOpposite.op_zero]⟩
    simpa [← MulOpposite.op_pow] using congrArg MulOpposite.unop (h (MulOpposite.op a) hnil)
  · have hnil : IsNilpotent A.unop := ⟨m, by simpa using congrArg MulOpposite.unop hAm⟩
    exact MulOpposite.unop_injective (by simpa using h A.unop hnil)

/-- Every reduced ring has bounded nilpotency index (with index bound `1`). -/
theorem IsReduced.hasBoundedNilpotencyIndex [IsReduced R] : HasBoundedNilpotencyIndex R :=
  ⟨1, Nat.zero_lt_one, fun _ ha ↦ by rw [ha.eq_zero, pow_one]⟩

end BoundedNilpotencyIndex

section DivisionRingMatrices

/-- **Nilpotency bound for matrices over a division ring**: if `D` is any (possibly noncommutative)
division ring and `A : Matrix (Fin n) (Fin n) D` is nilpotent, then `A ^ n = 0`. -/
theorem Matrix.pow_eq_zero_of_isNilpotent {D : Type*} [DivisionRing D] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) D} (hA : IsNilpotent A) : A ^ n = 0 := by
  let g : (Fin n → D) →ₗ[D] (Fin n → D) :=
    { toFun := fun v ↦ v ᵥ* A
      map_add' := fun u v ↦ Matrix.add_vecMul A u v
      map_smul' := fun c v ↦ by
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, Finset.mul_sum] }
  have hg_pow : ∀ (k : ℕ) (v : Fin n → D), (g ^ k) v = v ᵥ* (A ^ k) := fun k ↦ by
    induction k with
    | zero => intro v; simp [Matrix.vecMul_one]
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih v]
      change (v ᵥ* (A ^ k)) ᵥ* A = v ᵥ* (A ^ (k + 1))
      rw [Matrix.vecMul_vecMul, ← pow_succ]
  let W : ℕ → Submodule D (Fin n → D) := fun k ↦ LinearMap.range (g ^ k)
  have hW_map : ∀ k : ℕ, (W k).map g = W (k + 1) := fun k ↦ by
    ext x
    simp only [W, Submodule.mem_map, LinearMap.mem_range]
    refine ⟨fun ⟨_, ⟨v, rfl⟩, hy⟩ ↦ ⟨v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨(g ^ k) v, ⟨v, rfl⟩, ?_⟩⟩
    · rwa [pow_succ', mul_apply_eq_comp]
    · rwa [pow_succ', mul_apply_eq_comp] at hv
  have hW_anti : ∀ k : ℕ, W (k + 1) ≤ W k := fun k x ⟨v, hv⟩ ↦ by
    refine ⟨g v, ?_⟩
    simpa [pow_succ] using hv
  have hW_anti_le : Antitone W := antitone_nat_of_succ_le hW_anti
  have hWn_bot : W n = ⊥ := by
    by_cases hstab : ∃ k < n, W (k + 1) = W k
    · obtain ⟨k, hkn, hk_eq⟩ := hstab
      have hconst : ∀ m : ℕ, W (k + m) = W k := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [← add_assoc, ← hW_map, ih, hW_map, hk_eq]
      obtain ⟨m, hm⟩ := hA
      have hkm0 : A ^ (k + m) = 0 := by rw [pow_add, hm, mul_zero]
      have hWkm_bot : W (k + m) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨v, rfl⟩
        rw [hg_pow, hkm0, Matrix.vecMul_zero]
        exact Submodule.zero_mem ⊥
      have hWk_bot : W k = ⊥ := by rwa [← hconst m]
      exact le_bot_iff.mp ((hW_anti_le hkn.le).trans_eq hWk_bot)
    · push Not at hstab
      have hstrict : ∀ k < n, Module.finrank D (W (k + 1)) < Module.finrank D (W k) :=
        fun k hk ↦ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hW_anti k) (hstab k hk))
      have hbound : ∀ j ≤ n, Module.finrank D (W j) + j ≤ n := by
        intro j
        induction j with
        | zero =>
          intro _
          have hle := Submodule.finrank_le (W 0)
          rw [Module.finrank_fin_fun] at hle
          omega
        | succ j ih =>
          intro hj
          have h1 := ih (Nat.le_of_succ_le hj)
          have h2 := hstrict j (Nat.lt_of_succ_le hj)
          omega
      have hfn0 : Module.finrank D (W n) = 0 := by
        have h := hbound n le_rfl
        omega
      exact (Submodule.eq_of_le_of_finrank_eq (bot_le : (⊥ : Submodule D (Fin n → D)) ≤ W n)
        (by simp [hfn0])).symm
  classical
  ext i j
  have hmem : (g ^ n) (Pi.single i 1) ∈ W n := ⟨Pi.single i 1, rfl⟩
  rw [hWn_bot, Submodule.mem_bot, hg_pow] at hmem
  have hj := congrFun hmem j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
  rw [Fintype.sum_eq_single i (fun x hx ↦ by simp [Pi.single_eq_of_ne hx]),
    Pi.single_eq_same, one_mul] at hj
  exact hj

/-- Over any division ring `D` and finite index type `ι`, the matrix ring `Matrix ι ι D` has bounded
index of nilpotence. -/
theorem Matrix.hasBoundedNilpotencyIndex {D ι : Type*} [DivisionRing D] [Fintype ι]
    [DecidableEq ι] : HasBoundedNilpotencyIndex (Matrix ι ι D) := by
  let eqv : Matrix ι ι D ≃+* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) D :=
    Matrix.reindexRingEquiv D (Fintype.equivFin ι)
  refine RingEquiv.hasBoundedNilpotencyIndex eqv.symm
    ⟨max (Fintype.card ι) 1, by positivity, fun A hA ↦ ?_⟩
  exact pow_eq_zero_of_le (le_max_left _ _) (Matrix.pow_eq_zero_of_isNilpotent hA)

end DivisionRingMatrices

/-! ### 4. Orthogonal Idempotents in Prime Rings and Beidar's Theorem for Simple Rings -/

section BeidarSimpleRing

/-- **Orthogonal-idempotent bound in prime rings of bounded nilpotency index**: if `R` is a prime
ring in which `a ^ n = 0` for every nilpotent element `a : R`, then `R` admits no family of `n + 1`
nonzero pairwise orthogonal idempotents. -/
theorem IsPrimeRing.not_exists_orthogonal_idempotents_of_pow_nilpotent_eq_zero {R : Type*}
    [Ring R] (hp : IsPrimeRing R) {n : ℕ} (hn : ∀ a : R, IsNilpotent a → a ^ n = 0) :
    ¬ ∃ e : Fin (n + 1) → R,
      (∀ i, e i ≠ 0) ∧ (∀ i, IsIdempotentElem (e i)) ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  rintro ⟨e, hne, hidem, horth⟩
  classical
  have hprime := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp hp).2
  let pickMid (a b : R) : R := if h : ∃ s : R, a * s * b ≠ 0 then h.choose else 0
  have hpick : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * pickMid a b * b ≠ 0 := by
    intro a b ha hb
    have hex : ∃ s : R, a * s * b ≠ 0 := by
      by_contra! hall
      exact (hprime a b hall).elim ha hb
    simp only [pickMid, hex, ↓reduceDIte]
    exact hex.choose_spec
  let pNat : ℕ → R := fun m ↦ Nat.rec (e 0)
    (fun k prev ↦
      if hk : k < n then
        prev * pickMid prev (e ⟨k + 1, Nat.succ_lt_succ hk⟩) * e ⟨k + 1, Nat.succ_lt_succ hk⟩
      else prev) m
  let r : Fin n → R := fun k ↦ pickMid (pNat k.val) (e k.succ)
  have hp_step : ∀ k : Fin n, pNat (k.val + 1) = pNat k.val * r k * e k.succ := fun k ↦ by
    change (if hk : k.val < n then
      pNat k.val * pickMid (pNat k.val) (e ⟨k.val + 1, Nat.succ_lt_succ hk⟩) *
        e ⟨k.val + 1, Nat.succ_lt_succ hk⟩
      else pNat k.val) = pNat k.val * r k * e k.succ
    split_ifs with hk
    · rfl
    · exact absurd k.isLt hk
  have hp_ne : ∀ m ≤ n, pNat m ≠ 0 := fun m ↦ by
    induction m with
    | zero => intro _; exact hne 0
    | succ m ih =>
      intro hm
      have hmn : m < n := Nat.lt_of_succ_le hm
      rw [hp_step ⟨m, hmn⟩]
      exact hpick (ih hmn.le) (hne _)
  have hp_end : ∀ m (hm : m ≤ n), pNat m * e ⟨m, Nat.lt_succ_of_le hm⟩ = pNat m := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      have he0_eq : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 := rfl
      rw [he0_eq]
      exact (hidem 0).eq
    | succ m _ =>
      intro hm
      have hmn : m < n := Nat.lt_of_succ_le hm
      have hstep := hp_step ⟨m, hmn⟩
      have heq : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = (⟨m, hmn⟩ : Fin n).succ := rfl
      rw [hstep, heq, mul_assoc, (hidem _).eq]
  let t : R := ∑ k : Fin n, e k.castSucc * r k * e k.succ
  have het_last : e (Fin.last n) * t = 0 := by
    dsimp only [t]
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne_idx : Fin.last n ≠ k.castSucc := fun h ↦
      Nat.ne_of_gt k.isLt (congrArg Fin.val h)
    rw [← mul_assoc, ← mul_assoc, horth _ _ hne_idx, zero_mul, zero_mul]
  have het_cast : ∀ k : Fin n, e k.castSucc * t = e k.castSucc * r k * e k.succ := fun k ↦ by
    dsimp only [t]
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [← mul_assoc, ← mul_assoc, (hidem _).eq]
    · intro j _ hjk
      have hne_idx : k.castSucc ≠ j.castSucc := fun h ↦ hjk (Fin.castSucc_inj.mp h).symm
      rw [← mul_assoc, ← mul_assoc, horth _ _ hne_idx, zero_mul, zero_mul]
    · simp
  have hvanish : ∀ (m : ℕ) (i : Fin (n + 1)), n < i.val + m → e i * t ^ m = 0 := fun m ↦ by
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      cases i using Fin.lastCases with
      | last =>
        rw [pow_succ', ← mul_assoc, het_last, zero_mul]
      | cast k =>
        rw [Fin.val_castSucc] at hi
        have hk_succ : n < k.succ.val + m := by
          rw [Fin.val_succ]; omega
        rw [pow_succ', ← mul_assoc, het_cast k, mul_assoc (e k.castSucc * r k), ih k.succ hk_succ,
          mul_zero]
  have ht_nil : IsNilpotent t := by
    refine ⟨n + 1, ?_⟩
    rw [pow_succ']
    dsimp only [t]
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_assoc, hvanish n k.succ (by rw [Fin.val_succ]; omega), mul_zero]
  have he0_pow : ∀ m ≤ n, e 0 * t ^ m = pNat m := fun m ↦ by
    induction m with
    | zero => intro _; simp [pNat]
    | succ m ih =>
      intro hm
      have hmn : m < n := Nat.lt_of_succ_le hm
      have hcast_eq : (⟨m, Nat.lt_succ_of_le hmn.le⟩ : Fin (n + 1)) =
          (⟨m, hmn⟩ : Fin n).castSucc := rfl
      calc e 0 * t ^ (m + 1)
        _ = (e 0 * t ^ m) * t := by rw [pow_succ, mul_assoc]
        _ = pNat m * t := by rw [ih hmn.le]
        _ = (pNat m * e (⟨m, hmn⟩ : Fin n).castSucc) * t := by
            rw [← hcast_eq, hp_end m hmn.le]
        _ = pNat m * (e (⟨m, hmn⟩ : Fin n).castSucc * t) := mul_assoc _ _ _
        _ = pNat m * (e (⟨m, hmn⟩ : Fin n).castSucc * r ⟨m, hmn⟩ * e (⟨m, hmn⟩ : Fin n).succ) := by
            rw [het_cast]
        _ = (pNat m * e (⟨m, hmn⟩ : Fin n).castSucc) * r ⟨m, hmn⟩ *
              e (⟨m, hmn⟩ : Fin n).succ := by simp only [mul_assoc]
        _ = pNat m * r ⟨m, hmn⟩ * e (⟨m, hmn⟩ : Fin n).succ := by
            rw [← hcast_eq, hp_end m hmn.le]
        _ = pNat (m + 1) := (hp_step ⟨m, hmn⟩).symm
  have htn0 : t ^ n = 0 := hn t ht_nil
  have hcontr : pNat n = 0 := by
    rw [← he0_pow n le_rfl, htn0, mul_zero]
  exact hp_ne n le_rfl hcontr

/-- **Cardinality bound for orthogonal idempotents in prime rings**: in any prime ring `R` where
`a ^ n = 0` for all nilpotent elements `a : R`, any `Fin m`-indexed family of nonzero pairwise
orthogonal idempotents satisfies `m ≤ n`. -/
theorem IsPrimeRing.le_of_orthogonal_idempotents_of_pow_nilpotent_eq_zero {R : Type*} [Ring R]
    (hp : IsPrimeRing R) {n m : ℕ} (hn : ∀ a : R, IsNilpotent a → a ^ n = 0) {e : Fin m → R}
    (hne : ∀ i, e i ≠ 0) (hidem : ∀ i, IsIdempotentElem (e i))
    (horth : ∀ i j, i ≠ j → e i * e j = 0) : m ≤ n := by
  by_contra! hlt
  have hle : n + 1 ≤ m := Nat.succ_le_of_lt hlt
  exact IsPrimeRing.not_exists_orthogonal_idempotents_of_pow_nilpotent_eq_zero hp hn
    ⟨fun i ↦ e (Fin.castLE hle i), fun i ↦ hne _, fun i ↦ hidem _,
      fun i j hij ↦ horth _ _ (fun h ↦ hij (Fin.castLE_injective hle h))⟩

private lemma isSimpleModule_span_of_maximal_orthogonal_idempotents {R : Type*} [Ring R]
    [IsSimpleRing R] [IsSemipotentRing R] {k : ℕ} {f : Fin k → R}
    (hf_ne : ∀ i, f i ≠ 0) (hf_idem : ∀ i, IsIdempotentElem (f i))
    (hf_orth : ∀ i j, i ≠ j → f i * f j = 0) (hf_sum : ∑ i, f i = 1)
    (hno_succ : ¬ ∃ f' : Fin (k + 1) → R, (∀ i, f' i ≠ 0) ∧ (∀ i, IsIdempotentElem (f' i)) ∧
      (∀ i j, i ≠ j → f' i * f' j = 0) ∧ ∑ i, f' i = 1)
    (i : Fin k) : IsSimpleModule Rᵐᵒᵖ (Submodule.span Rᵐᵒᵖ {f i}) := by
  classical
  set I : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {f i}
  have hmem_I : ∀ {x : R}, x ∈ I ↔ f i * x = x := fun {x} ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx ↦ ⟨MulOpposite.op x, ?_⟩⟩
    · rw [← hr, MulOpposite.smul_eq_mul_unop, ← mul_assoc, (hf_idem i).eq]
    · simpa [MulOpposite.smul_eq_mul_unop] using hx
  by_contra hnot_simple
  have hfi_mem : f i ∈ I := Submodule.mem_span_singleton_self (f i)
  have hnt : Nontrivial I :=
    ⟨⟨0, ⟨f i, hfi_mem⟩, fun h ↦ hf_ne i (congrArg Subtype.val h).symm⟩⟩
  have hex_sub : ∃ K : Submodule Rᵐᵒᵖ I, K ≠ ⊥ ∧ K ≠ ⊤ := by
    by_contra! hall
    exact hnot_simple ((isSimpleModule_iff Rᵐᵒᵖ I).mpr
      ⟨fun K ↦ or_iff_not_imp_left.mpr (hall K)⟩)
  obtain ⟨K, hK_bot, hK_top⟩ := hex_sub
  let J : Submodule Rᵐᵒᵖ R := K.map I.subtype
  have hJ_le : J ≤ I := Submodule.map_subtype_le I K
  have hJ_ne_bot : J ≠ ⊥ := by
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK_bot
    exact (Submodule.ne_bot_iff J).mpr
      ⟨x.val, Submodule.mem_map_of_mem hxK, fun h0 ↦ hx0 (Subtype.ext h0)⟩
  have hfi_notMem : f i ∉ J := by
    rintro ⟨x, hxK, hxfi⟩
    have hx_eq : x = ⟨f i, hfi_mem⟩ := Subtype.ext hxfi
    rw [hx_eq] at hxK
    refine hK_top (eq_top_iff.mpr fun y _ ↦ ?_)
    have hy_eq : (MulOpposite.op y.val) • (⟨f i, hfi_mem⟩ : I) = y :=
      Subtype.ext (hmem_I.mp y.property)
    exact hy_eq ▸ K.smul_mem (MulOpposite.op y.val) hxK
  obtain ⟨g, hgJ, hg0, hg_idem⟩ :=
    IsSimpleRing.exists_ne_zero_isIdempotentElem_of_isSemipotentRing hJ_ne_bot
  have hfig : f i * g = g := hmem_I.mp (hJ_le hgJ)
  let e₁ : R := g * f i
  let e₂ : R := f i - e₁
  have hfi_e₁ : f i * e₁ = e₁ := by dsimp only [e₁]; rw [← mul_assoc, hfig]
  have he₁_fi : e₁ * f i = e₁ := by dsimp only [e₁]; rw [mul_assoc, (hf_idem i).eq]
  have he₁_idem : IsIdempotentElem e₁ := by
    change (g * f i) * (g * f i) = g * f i
    rw [← mul_assoc, mul_assoc g (f i) g, hfig, hg_idem.eq]
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ hg0 <| by
    calc g = g * g := hg_idem.eq.symm
      _ = g * (f i * g) := by rw [hfig]
      _ = e₁ * g := (mul_assoc g (f i) g).symm
      _ = 0 := by rw [h0, zero_mul]
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ hfi_notMem <| by
    rw [sub_eq_zero.mp h0]
    simpa [e₁, MulOpposite.smul_eq_mul_unop] using J.smul_mem (MulOpposite.op (f i)) hgJ
  have he₁_e₂ : e₁ * e₂ = 0 := by dsimp only [e₂]; rw [mul_sub, he₁_fi, he₁_idem.eq, sub_self]
  have he₂_e₁ : e₂ * e₁ = 0 := by dsimp only [e₂]; rw [sub_mul, hfi_e₁, he₁_idem.eq, sub_self]
  have he₂_idem : IsIdempotentElem e₂ := by
    change (f i - e₁) * (f i - e₁) = f i - e₁
    rw [sub_mul, mul_sub, mul_sub, (hf_idem i).eq, hfi_e₁, he₁_fi, he₁_idem.eq, sub_self, sub_zero]
  have hfi_e₂ : f i * e₂ = e₂ := by dsimp only [e₂]; rw [mul_sub, (hf_idem i).eq, hfi_e₁]
  have he₂_fi : e₂ * f i = e₂ := by dsimp only [e₂]; rw [sub_mul, (hf_idem i).eq, he₁_fi]
  let f' : Fin (k + 1) → R := Fin.snoc (Function.update f i e₁) e₂
  refine hno_succ ⟨f', ?_, ?_, ?_, ?_⟩
  · intro m
    cases m using Fin.lastCases with
    | last => dsimp only [f']; rw [Fin.snoc_last]; exact he₂_ne
    | cast j =>
      dsimp only [f']; rw [Fin.snoc_castSucc]
      by_cases hji : j = i
      · subst hji; simpa using he₁_ne
      · simpa [hji] using hf_ne j
  · intro m
    cases m using Fin.lastCases with
    | last => dsimp only [f']; rw [Fin.snoc_last]; exact he₂_idem
    | cast j =>
      dsimp only [f']; rw [Fin.snoc_castSucc]
      by_cases hji : j = i
      · subst hji; simpa using he₁_idem
      · simpa [hji] using hf_idem j
  · intro m₁ m₂ hm
    cases m₁ using Fin.lastCases with
    | last =>
      cases m₂ using Fin.lastCases with
      | last => exact absurd rfl hm
      | cast j =>
        dsimp only [f']; rw [Fin.snoc_last, Fin.snoc_castSucc]
        by_cases hji : j = i
        · subst hji; simpa using he₂_e₁
        · rw [Function.update_of_ne hji, ← he₂_fi, mul_assoc, hf_orth i j (Ne.symm hji), mul_zero]
    | cast j₁ =>
      cases m₂ using Fin.lastCases with
      | last =>
        dsimp only [f']; rw [Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hj₁i : j₁ = i
        · subst hj₁i; simpa using he₁_e₂
        · rw [Function.update_of_ne hj₁i, ← hfi_e₂, ← mul_assoc, hf_orth j₁ i hj₁i, zero_mul]
      | cast j₂ =>
        have hj12 : j₁ ≠ j₂ := fun h ↦ hm (congrArg Fin.castSucc h)
        dsimp only [f']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        by_cases hj₁i : j₁ = i
        · subst hj₁i
          rw [Function.update_self, Function.update_of_ne hj12.symm, ← he₁_fi, mul_assoc,
            hf_orth j₁ j₂ hj12, mul_zero]
        · rw [Function.update_of_ne hj₁i]
          by_cases hj₂i : j₂ = i
          · subst hj₂i
            rw [Function.update_self, ← hfi_e₁, ← mul_assoc, hf_orth j₁ j₂ hj12, zero_mul]
          · rw [Function.update_of_ne hj₂i]
            exact hf_orth j₁ j₂ hj12
  · rw [Fin.sum_univ_castSucc]
    dsimp only [f']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hupd : ∑ j : Fin k, Function.update f i e₁ j + e₂ = ∑ j : Fin k, f j := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update f i e₁) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), Function.update_self]
      have herase : ∑ x ∈ Finset.univ.erase i, Function.update f i e₁ x =
          ∑ x ∈ Finset.univ.erase i, f x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 e₁ f
      rw [herase]
      dsimp only [e₂]
      abel
    rw [hupd, hf_sum]

/-- **Beidar's theorem for simple rings**: every simple semipotent ring with bounded index of
nilpotence is semisimple (`IsSemisimpleRing R`). -/
theorem IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsSemisimpleRing R := by
  obtain ⟨n, _, hn⟩ := hb
  have hp : IsPrimeRing R := inferInstance
  let P (k : ℕ) : Prop :=
    ∃ f : Fin k → R, (∀ i, f i ≠ 0) ∧ (∀ i, IsIdempotentElem (f i)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧ ∑ i, f i = 1
  have hP_le : ∀ {k : ℕ}, P k → k ≤ n :=
    fun ⟨_, hf0, hfi, hfo, _⟩ ↦
      IsPrimeRing.le_of_orthogonal_idempotents_of_pow_nilpotent_eq_zero hp hn hf0 hfi hfo
  have hP1 : P 1 := ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ IsIdempotentElem.one,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by simp⟩
  have hex_max : ∀ d k : ℕ, n - k ≤ d → P k → ∃ m, P m ∧ ¬ P (m + 1) := fun d ↦ by
    induction d with
    | zero =>
      intro k hk hPk
      refine ⟨k, hPk, fun hPk1 ↦ ?_⟩
      have hk1_le : k + 1 ≤ n := hP_le hPk1
      omega
    | succ d ih =>
      intro k hk hPk
      by_cases hnext : P (k + 1)
      · have hk1_le : k + 1 ≤ n := hP_le hnext
        exact ih (k + 1) (by omega) hnext
      · exact ⟨k, hPk, hnext⟩
  obtain ⟨k, ⟨f, hf_ne, hf_idem, hf_orth, hf_sum⟩, hno_succ⟩ := hex_max n 1 (by omega) hP1
  let I : Fin k → Submodule Rᵐᵒᵖ R := fun i ↦ Submodule.span Rᵐᵒᵖ {f i}
  have hsimple : ∀ i : Fin k, IsSimpleModule Rᵐᵒᵖ (I i) :=
    isSimpleModule_span_of_maximal_orthogonal_idempotents hf_ne hf_idem hf_orth hf_sum hno_succ
  have hiSup_top : (⨆ i : Fin k, I i) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sum : x = ∑ i : Fin k, f i * x := by
      rw [← Finset.sum_mul, hf_sum, one_mul]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hfx_I : f i * x ∈ I i := Submodule.mem_span_singleton.mpr
      ⟨MulOpposite.op x, MulOpposite.smul_eq_mul_unop _ _⟩
    exact Submodule.mem_iSup_of_mem i hfx_I
  have hss_op_mod : IsSemisimpleModule Rᵐᵒᵖ R :=
    isSemisimpleModule_of_isSemisimpleModule_submodule'
      (fun i ↦ by have := hsimple i; exact inferInstance) hiSup_top
  have hss_op : IsSemisimpleRing Rᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).isSemisimpleModule_iff.mp hss_op_mod
  exact isSemisimpleRing_mulOpposite_iff.mp hss_op

/-- **Beidar's theorem (left Artinian form)**: every simple semipotent ring with bounded index of
nilpotence is left Artinian (`IsArtinianRing R`). -/
theorem IsSimpleRing.isArtinianRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsArtinianRing R := by
  have : IsSemisimpleRing R :=
    IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb
  exact inferInstance

/-- **Beidar's theorem (right Artinian form)**: every simple semipotent ring with bounded index of
nilpotence is right Artinian (`IsArtinianRing Rᵐᵒᵖ`). -/
theorem IsSimpleRing.isArtinianRing_mulOpposite_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsArtinianRing Rᵐᵒᵖ := by
  have : IsSemisimpleRing R :=
    IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb
  have : IsSemisimpleRing Rᵐᵒᵖ := inferInstance
  exact inferInstance

/-- **Beidar's theorem (left Goldie form)**: every simple semipotent ring with bounded index of
nilpotence is a left Goldie ring (`IsLeftGoldieRing R`). -/
theorem IsSimpleRing.isLeftGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsLeftGoldieRing R := by
  have : IsSemisimpleRing R :=
    IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb
  exact isLeftGoldieRing_of_isNoetherianRing

/-- **Beidar's theorem (right Goldie form)**: every simple semipotent ring with bounded index of
nilpotence is a right Goldie ring (`IsRightGoldieRing R`). -/
theorem IsSimpleRing.isRightGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsRightGoldieRing R := by
  have : IsSemisimpleRing R :=
    IsSimpleRing.isSemisimpleRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb
  have : IsSemisimpleRing Rᵐᵒᵖ := inferInstance
  exact isRightGoldieRing_of_isNoetherianRing_mulOpposite

/-- **Beidar's theorem (two-sided Goldie form)**: every simple semipotent ring with bounded index of
nilpotence is a two-sided Goldie ring (`IsGoldieRing R`). -/
theorem IsSimpleRing.isGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex
    {R : Type*} [Ring R] [IsSimpleRing R] [IsSemipotentRing R]
    (hb : HasBoundedNilpotencyIndex R) : IsGoldieRing R :=
  (isGoldieRing_iff R).mpr
    ⟨IsSimpleRing.isLeftGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb,
      IsSimpleRing.isRightGoldieRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb⟩

/-- The simple directed colimit `DyadicMatrixDirectLimit` of `2^n × 2^n` rational matrix rings is
semipotent (in fact an exchange ring). -/
theorem isSemipotentRing_dyadicMatrixDirectLimit : IsSemipotentRing DyadicMatrixDirectLimit :=
  inferInstance

/-- **Sharpness of bounded nilpotency index in Beidar's theorem**: `DyadicMatrixDirectLimit` is a
simple semipotent ring that does *not* have bounded index of nilpotence. -/
theorem not_hasBoundedNilpotencyIndex_dyadicMatrixDirectLimit :
    ¬ HasBoundedNilpotencyIndex DyadicMatrixDirectLimit :=
  fun hb ↦ not_isArtinianRing_dyadicMatrixDirectLimit
    (IsSimpleRing.isArtinianRing_of_isSemipotentRing_of_hasBoundedNilpotencyIndex hb)

/-- The simple semipotent direct limit `DyadicMatrixDirectLimit` is not semisimple. -/
theorem not_isSemisimpleRing_dyadicMatrixDirectLimit :
    ¬ IsSemisimpleRing DyadicMatrixDirectLimit :=
  fun h ↦ not_isArtinianRing_dyadicMatrixDirectLimit
    (by have : IsSemisimpleRing DyadicMatrixDirectLimit := h; exact inferInstance)

private noncomputable def dyadicMatrixDirectLimitMulOpHom :
    DyadicMatrixDirectLimit →+* DyadicMatrixDirectLimitᵐᵒᵖ :=
  DirectLimit.Ring.lift (fun n : ℕ ↦ Matrix (Fin n → Bool) (Fin n → Bool) ℚ) dyadicMatrixHom
    DyadicMatrixDirectLimitᵐᵒᵖ
    (fun n ↦ (RingHom.op
      (DirectLimit.Ring.of (fun k : ℕ ↦ Matrix (Fin k → Bool) (Fin k → Bool) ℚ) dyadicMatrixHom
        n)).comp (Matrix.transposeRingEquiv (Fin n → Bool) ℚ).toRingHom)
    fun m n hmn X ↦ by
      apply MulOpposite.unop_injective
      change DirectLimit.Ring.of _ dyadicMatrixHom n (dyadicMatrixHom m n hmn X)ᵀ =
        DirectLimit.Ring.of _ dyadicMatrixHom m Xᵀ
      have htr : (dyadicMatrixHom m n hmn X)ᵀ = dyadicMatrixHom m n hmn Xᵀ := by
        ext i j
        simp only [Matrix.transpose_apply, dyadicMatrixHom_apply]
        have hsymm : (∀ k : Fin n, m ≤ k.val → j k = i k) ↔ (∀ k : Fin n, m ≤ k.val → i k = j k) :=
          forall_congr' fun k ↦ imp_congr_right fun _ ↦ eq_comm
        simp only [hsymm]
      rw [htr, DirectLimit.Ring.of_f]

private lemma dyadicMatrixDirectLimitMulOpHom_unop_apply_eq (x : DyadicMatrixDirectLimit) :
    (dyadicMatrixDirectLimitMulOpHom (dyadicMatrixDirectLimitMulOpHom x).unop).unop = x := by
  obtain ⟨n, X, rfl⟩ := DirectLimit.exists_eq_mk dyadicMatrixHom x
  change (dyadicMatrixDirectLimitMulOpHom
      (dyadicMatrixDirectLimitMulOpHom
        (DirectLimit.Ring.of _ dyadicMatrixHom n X)).unop).unop =
    DirectLimit.Ring.of _ dyadicMatrixHom n X
  dsimp only [dyadicMatrixDirectLimitMulOpHom]
  rw [DirectLimit.Ring.lift_of]
  change (dyadicMatrixDirectLimitMulOpHom (DirectLimit.Ring.of _ dyadicMatrixHom n Xᵀ)).unop = _
  dsimp only [dyadicMatrixDirectLimitMulOpHom]
  rw [DirectLimit.Ring.lift_of]
  change DirectLimit.Ring.of _ dyadicMatrixHom n Xᵀᵀ = _
  rw [Matrix.transpose_transpose]

private noncomputable def dyadicMatrixDirectLimitMulOpEquiv :
    DyadicMatrixDirectLimit ≃+* DyadicMatrixDirectLimitᵐᵒᵖ :=
  RingEquiv.ofRingHom dyadicMatrixDirectLimitMulOpHom
    ((RingEquiv.opOp DyadicMatrixDirectLimit).symm.toRingHom.comp
      dyadicMatrixDirectLimitMulOpHom.op)
    (RingHom.ext fun y ↦ MulOpposite.unop_injective
      (dyadicMatrixDirectLimitMulOpHom_unop_apply_eq y.unop))
    (RingHom.ext dyadicMatrixDirectLimitMulOpHom_unop_apply_eq)

/-- The simple semipotent direct limit `DyadicMatrixDirectLimit` is not right Artinian
(`¬ IsArtinianRing DyadicMatrixDirectLimitᵐᵒᵖ`). -/
theorem not_isArtinianRing_mulOpposite_dyadicMatrixDirectLimit :
    ¬ IsArtinianRing DyadicMatrixDirectLimitᵐᵒᵖ :=
  fun _ ↦ not_isArtinianRing_dyadicMatrixDirectLimit
    dyadicMatrixDirectLimitMulOpEquiv.symm.isArtinianRing

end BeidarSimpleRing

end PaperLib

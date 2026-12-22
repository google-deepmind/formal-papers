module

public import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix

import PaperLib.RingTheory.Jacobson.Quotient

/-!
# Hierarchy of $\Delta$-Clean, Uniquely Clean, and Quasipolar Rings

This module establishes the elementwise and ringwise implications, isomorphism invariance,
uniquely clean and uniquely $\Delta$-clean rigidity theorems, polynomial and matrix obstructions,
and triangular sharpness witnesses for the clean, $\Delta$-clean, uniquely clean, and quasipolar
hierarchies over arbitrary associative unital rings:
1. **General implications and radical collapse**: $\Delta$-clean (resp. strongly $\Delta$-clean)
   elements are clean (resp. strongly clean), $J$-quasipolar elements are $\Delta$-quasipolar and
   quasipolar, $J$-quasipolar (resp. $\Delta$-quasipolar) rings are strongly $J$-clean (resp.
   strongly $\Delta$-clean), $\Delta$-spectral and $J$-spectral idempotents are unique, and on
   $\Delta$-clean rings `PaperLib.Ring.deltaRadical R` equals `Ring.jacobson R`, equating
   $\Delta$-clean with $J$-clean, strongly $\Delta$-clean with strongly $J$-clean, and
   $\Delta$-quasipolar with $J$-quasipolar rings.
2. **Uniquely clean structure (Nicholson–Zhou) and Cui–Chen local criterion**: uniquely clean rings
   are abelian, pass to corners, satisfy `2 ∈ Ring.jacobson R` and `u - 1 ∈ Ring.jacobson R` for
   units `u`, and are $J$-quasipolar; `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)` holds iff `R`
   is local and uniquely clean (equivalently, local and $\Delta$-clean).
3. **Abelian equivalence and uniquely $\Delta$-clean rigidity**: over `[Ring.IsIdempotentCentral
   R]`, seven $\Delta$-clean/$J$-clean/uniquely clean/quasipolar classes coincide
   (`PaperLib.Ring.abelian_deltaClean_tfae`); unconditionally,
   `PaperLib.Ring.IsUniquelyDeltaCleanRing R ↔ PaperLib.Ring.IsUniqueCleanRing R`, and all nine
   ring classes are `RingEquiv`-invariant.
4. **Obstructions and `T_2(ZMod 2)` sharpness**: `x ^ 2 - x ∈ Ring.jacobson R` on $\Delta$-clean
   rings obstructs `PaperLib.Ring.IsDeltaCleanRing` on `Polynomial R` and `Matrix n n R`
   (`[Nontrivial n]`, `[Nontrivial R]`), while `Matrix.upperTriangularSubring (Fin 2) (ZMod 2)` is
   $J$-quasipolar yet neither abelian, uniquely clean, nor uniquely $\Delta$-clean.

## Main declarations

* `PaperLib.Ring.IsStronglyJCleanElem.isJCleanElem`, `PaperLib.Ring.IsJCleanElem.isDeltaCleanElem`,
  `PaperLib.Ring.IsStronglyJCleanElem.isStronglyDeltaCleanElem`,
  `PaperLib.Ring.IsStronglyDeltaCleanElem.isDeltaCleanElem`,
  `PaperLib.Ring.IsDeltaCleanElem.isCleanElem`,
  `PaperLib.Ring.IsStronglyDeltaCleanElem.isStronglyCleanElem`,
  `PaperLib.Ring.IsDeltaSpectralIdempotent.eq`, `PaperLib.Ring.IsJSpectralIdempotent.eq`,
  `PaperLib.Ring.IsJSpectralIdempotent.isDeltaSpectralIdempotent`,
  `PaperLib.Ring.IsJSpectralIdempotent.isSpectralIdempotent_one_sub`,
  `PaperLib.Ring.IsJQuasipolarElem.isDeltaQuasipolarElem`,
  `PaperLib.Ring.IsJQuasipolarElem.isQuasipolarElem`.
* `PaperLib.Ring.IsStronglyJCleanRing.toIsJCleanRing`,
  `PaperLib.Ring.IsJCleanRing.toIsDeltaCleanRing`,
  `PaperLib.Ring.IsStronglyJCleanRing.toIsStronglyDeltaCleanRing`,
  `PaperLib.Ring.IsStronglyDeltaCleanRing.toIsDeltaCleanRing`,
  `PaperLib.Ring.IsDeltaCleanRing.toIsCleanRing`,
  `PaperLib.Ring.IsStronglyDeltaCleanRing.toIsStronglyCleanRing`,
  `PaperLib.Ring.IsJQuasipolarRing.toIsDeltaQuasipolarRing`,
  `PaperLib.Ring.IsJQuasipolarRing.toIsQuasipolarRing`,
  `PaperLib.Ring.IsJQuasipolarRing.toIsStronglyJCleanRing`,
  `PaperLib.Ring.IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing`,
  `PaperLib.Ring.deltaRadical_eq_jacobson_of_isDeltaCleanRing`,
  `PaperLib.Ring.isDeltaCleanRing_iff_isJCleanRing`,
  `PaperLib.Ring.isStronglyDeltaCleanRing_iff_isStronglyJCleanRing`,
  `PaperLib.Ring.isDeltaQuasipolarRing_iff_isJQuasipolarRing`.
* `PaperLib.Ring.IsUniqueCleanElem.isCleanElem`, `PaperLib.Ring.IsUniqueCleanRing.toIsCleanRing`,
  `PaperLib.Ring.IsUniqueCleanRing.isIdempotentCentral`,
  `PaperLib.IsIdempotentElem.isUniqueCleanRing_corner_of_mem_center`,
  `PaperLib.IsIdempotentElem.isUniqueCleanRing_corner`,
  `PaperLib.Ring.two_mem_jacobson_of_isUniqueCleanRing`,
  `PaperLib.Ring.sub_one_mem_jacobson_of_isUnit_of_isUniqueCleanRing`,
  `PaperLib.Ring.IsUniqueCleanRing.isJQuasipolarRing`,
  `PaperLib.Ring.nonempty_quotient_jacobson_equiv_zmod_two_iff`,
  `PaperLib.Ring.local_deltaClean_tfae`, `PaperLib.Ring.abelian_deltaClean_tfae`,
  `PaperLib.Ring.two_mem_deltaRadical_of_isDeltaCleanRing`,
  `PaperLib.Ring.commute_of_isUniquelyDeltaCleanElem_of_isUnit`,
  `PaperLib.Ring.mem_deltaRadical_of_sq_eq_zero_of_isUniquelyDeltaCleanRing`,
  `PaperLib.Ring.IsUniquelyDeltaCleanRing.isIdempotentCentral`,
  `PaperLib.Ring.isUniquelyDeltaCleanRing_iff_isUniqueCleanRing`.
* `PaperLib.RingEquiv.isJCleanRing_iff`, `PaperLib.RingEquiv.isStronglyJCleanRing_iff`,
  `PaperLib.RingEquiv.isDeltaCleanRing_iff`, `PaperLib.RingEquiv.isStronglyDeltaCleanRing_iff`,
  `PaperLib.RingEquiv.isUniqueCleanRing_iff`, `PaperLib.RingEquiv.isUniquelyDeltaCleanRing_iff`,
  `PaperLib.RingEquiv.isJQuasipolarRing_iff`, `PaperLib.RingEquiv.isDeltaQuasipolarRing_iff`,
  `PaperLib.RingEquiv.isQuasipolarRing_iff`.
* `PaperLib.Ring.sq_sub_self_mem_jacobson_of_isDeltaCleanRing`,
  `PaperLib.Polynomial.not_isDeltaCleanRing`, `PaperLib.Matrix.not_isDeltaCleanRing`,
  `PaperLib.Matrix.instIsJQuasipolarRingUpperTriangularFinTwoZModTwo`,
  `PaperLib.Matrix.not_isIdempotentCentral_upperTriangularSubring_fin_two_zmod_two`,
  `PaperLib.Matrix.not_isUniqueCleanRing_upperTriangularSubring_fin_two_zmod_two`,
  `PaperLib.Matrix.not_isUniquelyDeltaCleanRing_upperTriangularSubring_fin_two_zmod_two`,
  `PaperLib.Matrix.exists_ne_deltaClean_decomp_upperTriangularSubring_fin_two_zmod_two`.

## References

* Tugce Pekacar Calci, Serhat Emirhan Soycan, *Rings with $Δ$-quasipolarity Property*,
  arXiv:2509.13885 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace PaperLib

namespace Ring

open _root_.Ring

/-! ### 1. General Elementwise & Ringwise Implications and Radical Collapse -/
section GeneralHierarchy
variable {R : Type*} [Ring R]

private lemma isUnit_two_mul_sub_one_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    IsUnit (2 * e - 1) := by
  have hinv : (2 * e - 1) * (2 * e - 1) = 1 := by
    have key : (2 * e - 1) * (2 * e - 1) = 4 * (e * e - e) + 1 := by noncomm_ring
    rw [key, he.eq, sub_self, mul_zero, zero_add]
  exact isUnit_iff_exists.mpr ⟨2 * e - 1, hinv, hinv⟩

private lemma isUnit_one_sub_two_mul_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    IsUnit (1 - 2 * e) :=
  neg_sub (2 * e) 1 ▸ (isUnit_two_mul_sub_one_of_isIdempotentElem he).neg

private lemma commute_one_sub_two_mul_sub_one_of_isIdempotentElem {e : R}
    (he : IsIdempotentElem e) : Commute (1 - e) (2 * e - 1) := by
  change (1 - e) * (2 * e - 1) = (2 * e - 1) * (1 - e)
  have key : (1 - e) * (2 * e - 1) - (2 * e - 1) * (1 - e) =
      2 * ((1 - e) * e - e * (1 - e)) := by noncomm_ring
  exact sub_eq_zero.mp (by rw [key, he.one_sub_mul_self, he.mul_one_sub_self, sub_self, mul_zero])

private lemma eq_one_of_isIdempotentElem_of_isUnit {e : R} (he : IsIdempotentElem e)
    (hu : IsUnit e) : e = 1 := by
  obtain ⟨u, rfl⟩ := hu
  calc (u : R) = (u : R) * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
    _ = ((u : R) * u) * ↑u⁻¹ := (mul_assoc _ _ _).symm
    _ = (u : R) * ↑u⁻¹ := by rw [he.eq]
    _ = 1 := u.mul_inv

private lemma eq_of_isIdempotentElem_of_commute_of_sub_mem_deltaRadical {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hcomm : Commute e f)
    (hsub : e - f ∈ deltaRadical R) : e = f := by
  have hef : e * f = f * e := hcomm.eq
  have hsq_eq : (e - f) ^ 2 = e - 2 * (e * f) + f := by
    calc (e - f) ^ 2 = e * e - e * f - f * e + f * f := by noncomm_ring
      _ = e - 2 * (e * f) + f := by rw [he.eq, hf.eq, ← hef]; noncomm_ring
  have hcube : (e - f) * (e - f) ^ 2 = e - f := by
    have hef1 : e * (e * f) = e * f := by rw [← mul_assoc, he.eq]
    have hef2 : f * (e * f) = e * f := by rw [← mul_assoc, ← hef, mul_assoc, hf.eq]
    calc (e - f) * (e - f) ^ 2 = (e - f) * (e - 2 * (e * f) + f) := by rw [hsq_eq]
      _ = e * e - 2 * (e * (e * f)) + e * f - f * e + 2 * (f * (e * f)) - f * f := by noncomm_ring
      _ = e - f := by rw [he.eq, hf.eq, hef1, hef2, ← hef]; noncomm_ring
  have hprod : (e - f) * (1 - (e - f) ^ 2) = 0 := by rw [mul_sub, mul_one, hcube, sub_self]
  have hsq : -((e - f) ^ 2) ∈ deltaRadical R :=
    pow_two (e - f) ▸ (deltaRadical R).neg_mem ((deltaRadical R).mul_mem hsub hsub)
  obtain ⟨u, hu_eq⟩ := show IsUnit (1 - (e - f) ^ 2) by
    simpa only [sub_eq_add_neg] using isUnit_one_add_of_mem_deltaRadical hsq
  refine sub_eq_zero.mp ?_
  calc e - f = (e - f) * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
    _ = ((e - f) * (1 - (e - f) ^ 2)) * ↑u⁻¹ := by rw [← mul_assoc, hu_eq]
    _ = 0 := by rw [hprod, zero_mul]

/-- In `a = e + j` (`j ∈ Ring.jacobson R`), `e` commutes with `j` iff `e` commutes with `a`. -/
theorem isStronglyJCleanElem_iff_commute_self {a : R} : IsStronglyJCleanElem a ↔
      ∃ e : R, IsIdempotentElem e ∧ a - e ∈ Ring.jacobson R ∧ Commute e a := by
  rw [isStronglyJCleanElem_iff]
  refine ⟨fun ⟨e, j, he, hj, hcomm, hsum⟩ ↦ ?_, fun ⟨e, he, hj, hcomm⟩ ↦ ?_⟩
  · have hj_eq : a - e = j := (eq_sub_of_add_eq' hsum.symm).symm
    exact ⟨e, he, hj_eq.symm ▸ hj, hsum ▸ (Commute.refl e).add_right hcomm⟩
  · exact ⟨e, a - e, he, hj, hcomm.sub_right (Commute.refl e), (add_sub_cancel e a).symm⟩

/-- In `a = e + d` (`d ∈ deltaRadical R`), `e` commutes with `d` iff `e` commutes with `a`. -/
theorem isStronglyDeltaCleanElem_iff_commute_self {a : R} : IsStronglyDeltaCleanElem a ↔
      ∃ e : R, IsIdempotentElem e ∧ a - e ∈ deltaRadical R ∧ Commute e a := by
  rw [isStronglyDeltaCleanElem_iff]
  refine ⟨fun ⟨e, d, he, hd, hcomm, hsum⟩ ↦ ?_, fun ⟨e, he, hd, hcomm⟩ ↦ ?_⟩
  · have hd_eq : a - e = d := (eq_sub_of_add_eq' hsum.symm).symm
    exact ⟨e, he, hd_eq.symm ▸ hd, hsum ▸ (Commute.refl e).add_right hcomm⟩
  · exact ⟨e, a - e, he, hd, hcomm.sub_right (Commute.refl e), (add_sub_cancel e a).symm⟩

/-- Every strongly $J$-clean element of a ring `R` is $J$-clean. -/
theorem IsStronglyJCleanElem.isJCleanElem {a : R} (ha : IsStronglyJCleanElem a) :
    IsJCleanElem a := by
  rcases isStronglyJCleanElem_iff.mp ha with ⟨e, j, he, hj, _, hsum⟩
  exact isJCleanElem_iff.mpr ⟨e, j, he, hj, hsum⟩

/-- Every $J$-clean element of a ring `R` is $\Delta$-clean. -/
theorem IsJCleanElem.isDeltaCleanElem {a : R} (ha : IsJCleanElem a) : IsDeltaCleanElem a := by
  rcases isJCleanElem_iff.mp ha with ⟨e, j, he, hj, hsum⟩
  exact isDeltaCleanElem_iff.mpr ⟨e, j, he, mem_deltaRadical_of_mem_jacobson hj, hsum⟩

/-- Every strongly $J$-clean element of a ring `R` is strongly $\Delta$-clean. -/
theorem IsStronglyJCleanElem.isStronglyDeltaCleanElem {a : R} (ha : IsStronglyJCleanElem a) :
    IsStronglyDeltaCleanElem a := by
  rcases isStronglyJCleanElem_iff.mp ha with ⟨e, j, he, hj, hcomm, hsum⟩
  exact isStronglyDeltaCleanElem_iff.mpr
    ⟨e, j, he, mem_deltaRadical_of_mem_jacobson hj, hcomm, hsum⟩

/-- Every strongly $\Delta$-clean element of a ring `R` is $\Delta$-clean. -/
theorem IsStronglyDeltaCleanElem.isDeltaCleanElem {a : R} (ha : IsStronglyDeltaCleanElem a) :
    IsDeltaCleanElem a := by
  rcases isStronglyDeltaCleanElem_iff.mp ha with ⟨e, d, he, hd, _, hsum⟩
  exact isDeltaCleanElem_iff.mpr ⟨e, d, he, hd, hsum⟩

/-- Every uniquely clean element of a ring `R` is clean. -/
theorem IsUniqueCleanElem.isCleanElem {a : R} (ha : IsUniqueCleanElem a) : IsCleanElem a :=
  _root_.Ring.IsUniquelyCleanElem.isCleanElem ha

/-- Every uniquely $\Delta$-clean element of a ring `R` is $\Delta$-clean. -/
theorem IsUniquelyDeltaCleanElem.isDeltaCleanElem {a : R} (ha : IsUniquelyDeltaCleanElem a) :
    IsDeltaCleanElem a := by
  obtain ⟨e, ⟨he, hd⟩, _⟩ := isUniquelyDeltaCleanElem_iff.mp ha
  exact isDeltaCleanElem_iff.mpr ⟨e, a - e, he, hd, (add_sub_cancel e a).symm⟩

/-- Every $\Delta$-clean element `a = e + d` is clean via `a = (1 - e) + (d + 2e - 1)`. -/
theorem IsDeltaCleanElem.isCleanElem {a : R} (ha : IsDeltaCleanElem a) : IsCleanElem a := by
  rcases isDeltaCleanElem_iff.mp ha with ⟨e, d, he, hd, rfl⟩
  have hu := mem_deltaRadical_iff.mp hd (2 * e - 1) (isUnit_two_mul_sub_one_of_isIdempotentElem he)
  exact isCleanElem_iff.mpr ⟨1 - e, d + (2 * e - 1), he.one_sub, hu, by noncomm_ring⟩

/-- Every strongly $\Delta$-clean element `a = e + d` is strongly clean via
`a = (1 - e) + (d + 2e - 1)`. -/
theorem IsStronglyDeltaCleanElem.isStronglyCleanElem {a : R} (ha : IsStronglyDeltaCleanElem a) :
    IsStronglyCleanElem a := by
  rcases isStronglyDeltaCleanElem_iff.mp ha with ⟨e, d, he, hd, hcomm, rfl⟩
  have hu := mem_deltaRadical_iff.mp hd (2 * e - 1) (isUnit_two_mul_sub_one_of_isIdempotentElem he)
  have hc : Commute (1 - e) (d + (2 * e - 1)) :=
    ((Commute.one_left d).sub_left hcomm).add_right
      (commute_one_sub_two_mul_sub_one_of_isIdempotentElem he)
  exact isStronglyCleanElem_iff.mpr ⟨1 - e, d + (2 * e - 1), he.one_sub, hu, hc, by noncomm_ring⟩

/-- Every $J$-clean element of a ring `R` is clean. -/
theorem IsJCleanElem.isCleanElem {a : R} (ha : IsJCleanElem a) : IsCleanElem a :=
  ha.isDeltaCleanElem.isCleanElem

/-- Every strongly $J$-clean element of a ring `R` is strongly clean. -/
theorem IsStronglyJCleanElem.isStronglyCleanElem {a : R} (ha : IsStronglyJCleanElem a) :
    IsStronglyCleanElem a := ha.isStronglyDeltaCleanElem.isStronglyCleanElem

/-- Over any ring `R`, an element `a : R` admits at most one $\Delta$-spectral idempotent. -/
theorem IsDeltaSpectralIdempotent.eq {a p q : R} (hp : IsDeltaSpectralIdempotent a p)
    (hq : IsDeltaSpectralIdempotent a q) : p = q := by
  rcases isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  rcases isDeltaSpectralIdempotent_iff.mp hq with ⟨hq_idem, hq_comm, hq_mem⟩
  have hsub : p - q ∈ deltaRadical R :=
    (show (a + p) - (a + q) = p - q by abel) ▸ (deltaRadical R).sub_mem hp_mem hq_mem
  exact eq_of_isIdempotentElem_of_commute_of_sub_mem_deltaRadical hp_idem hq_idem
    (mul_comm_of_mem_doubleCommutant hp_comm hq_comm) hsub

/-- Every $J$-spectral idempotent of `a : R` is a $\Delta$-spectral idempotent of `a`. -/
theorem IsJSpectralIdempotent.isDeltaSpectralIdempotent {a p : R}
    (hp : IsJSpectralIdempotent a p) : IsDeltaSpectralIdempotent a p := by
  rcases isJSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  exact isDeltaSpectralIdempotent_iff.mpr
    ⟨hp_idem, hp_comm, mem_deltaRadical_of_mem_jacobson hp_mem⟩

/-- Over any ring `R`, an element `a : R` admits at most one $J$-spectral idempotent. -/
theorem IsJSpectralIdempotent.eq {a p q : R} (hp : IsJSpectralIdempotent a p)
    (hq : IsJSpectralIdempotent a q) : p = q :=
  hp.isDeltaSpectralIdempotent.eq hq.isDeltaSpectralIdempotent

/-- If `p` is a $J$-spectral idempotent of `a : R`, then `1 - p` is a Koliha–Patrício spectral
idempotent of `a` (`IsSpectralIdempotent a (1 - p)`). -/
theorem IsJSpectralIdempotent.isSpectralIdempotent_one_sub {a p : R}
    (hp : IsJSpectralIdempotent a p) : IsSpectralIdempotent a (1 - p) := by
  rcases isJSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  have hq_comm : 1 - p ∈ doubleCommutant a :=
    (doubleCommutant a).sub_mem (doubleCommutant a).one_mem hp_comm
  have hu : IsUnit (a + (1 - p)) :=
    (show (a + p) + (1 - 2 * p) = a + (1 - p) by noncomm_ring) ▸
      mem_deltaRadical_iff.mp (mem_deltaRadical_of_mem_jacobson hp_mem) (1 - 2 * p)
        (isUnit_one_sub_two_mul_of_isIdempotentElem hp_idem)
  have hprod : a * (1 - p) = (a + p) * (1 - p) := by
    calc a * (1 - p) = (a + p) * (1 - p) - p * (1 - p) := by noncomm_ring
      _ = (a + p) * (1 - p) := by rw [hp_idem.mul_one_sub_self, sub_zero]
  have hqnil : IsQuasinilpotent (a * (1 - p)) :=
    hprod ▸ isQuasinilpotent_of_mem_jacobson (Ideal.mul_mem_right (1 - p) (Ring.jacobson R) hp_mem)
  exact isSpectralIdempotent_iff.mpr ⟨hp_idem.one_sub, hq_comm, hu, hqnil⟩

/-- Every $J$-quasipolar element of a ring `R` is $\Delta$-quasipolar. -/
theorem IsJQuasipolarElem.isDeltaQuasipolarElem {a : R} (ha : IsJQuasipolarElem a) :
    IsDeltaQuasipolarElem a := by
  rcases isJQuasipolarElem_iff.mp ha with ⟨p, hp⟩
  exact isDeltaQuasipolarElem_iff.mpr ⟨p, hp.isDeltaSpectralIdempotent⟩

/-- Every $J$-quasipolar element of a ring `R` is quasipolar. -/
theorem IsJQuasipolarElem.isQuasipolarElem {a : R} (ha : IsJQuasipolarElem a) :
    IsQuasipolarElem a := by
  rcases isJQuasipolarElem_iff.mp ha with ⟨p, hp⟩
  exact isQuasipolarElem_iff.mpr ⟨1 - p, hp.isSpectralIdempotent_one_sub⟩

/-- Every strongly $J$-clean ring is a $J$-clean ring. -/
instance (priority := 100) IsStronglyJCleanRing.toIsJCleanRing [IsStronglyJCleanRing R] :
    IsJCleanRing R :=
  isJCleanRing_iff.mpr fun a ↦ (IsStronglyJCleanRing.isStronglyJCleanElem a).isJCleanElem

/-- Every $J$-clean ring is a $\Delta$-clean ring. -/
instance (priority := 100) IsJCleanRing.toIsDeltaCleanRing [IsJCleanRing R] :
    IsDeltaCleanRing R :=
  isDeltaCleanRing_iff.mpr fun a ↦ (IsJCleanRing.isJCleanElem a).isDeltaCleanElem

/-- Every strongly $J$-clean ring is a strongly $\Delta$-clean ring. -/
instance (priority := 100) IsStronglyJCleanRing.toIsStronglyDeltaCleanRing
    [IsStronglyJCleanRing R] : IsStronglyDeltaCleanRing R :=
  isStronglyDeltaCleanRing_iff.mpr fun a ↦
    (IsStronglyJCleanRing.isStronglyJCleanElem a).isStronglyDeltaCleanElem

/-- Every strongly $\Delta$-clean ring is a $\Delta$-clean ring. -/
instance (priority := 100) IsStronglyDeltaCleanRing.toIsDeltaCleanRing
    [IsStronglyDeltaCleanRing R] : IsDeltaCleanRing R :=
  isDeltaCleanRing_iff.mpr fun a ↦
    (IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem a).isDeltaCleanElem

/-- Every $\Delta$-clean ring is a clean ring. -/
instance (priority := 100) IsDeltaCleanRing.toIsCleanRing [IsDeltaCleanRing R] : IsCleanRing R :=
  isCleanRing_iff.mpr fun a ↦ (IsDeltaCleanRing.isDeltaCleanElem a).isCleanElem

/-- Every strongly $\Delta$-clean ring is a strongly clean ring. -/
instance (priority := 100) IsStronglyDeltaCleanRing.toIsStronglyCleanRing
    [IsStronglyDeltaCleanRing R] : IsStronglyCleanRing R :=
  isStronglyCleanRing_iff.mpr fun a ↦
    (IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem a).isStronglyCleanElem

/-- Every uniquely clean ring is a clean ring. -/
theorem IsUniqueCleanRing.toIsCleanRing [IsUniqueCleanRing R] :
    IsCleanRing R :=
  inferInstance

/-- Every $J$-quasipolar ring is a $\Delta$-quasipolar ring. -/
instance (priority := 100) IsJQuasipolarRing.toIsDeltaQuasipolarRing [IsJQuasipolarRing R] :
    IsDeltaQuasipolarRing R :=
  isDeltaQuasipolarRing_iff.mpr fun a ↦
    (IsJQuasipolarRing.isJQuasipolarElem a).isDeltaQuasipolarElem

/-- Every $J$-quasipolar ring is a quasipolar ring. -/
instance (priority := 100) IsJQuasipolarRing.toIsQuasipolarRing [IsJQuasipolarRing R] :
    IsQuasipolarRing R :=
  isQuasipolarRing_iff.mpr fun a ↦ (IsJQuasipolarRing.isJQuasipolarElem a).isQuasipolarElem

/-- Every $J$-quasipolar ring is strongly $J$-clean via $J$-quasipolarity of `a - 1`. -/
instance (priority := 100) IsJQuasipolarRing.toIsStronglyJCleanRing [IsJQuasipolarRing R] :
    IsStronglyJCleanRing R := by
  refine isStronglyJCleanRing_iff.mpr fun a ↦ ?_
  obtain ⟨p, hp⟩ := isJQuasipolarElem_iff.mp (IsJQuasipolarRing.isJQuasipolarElem (a - 1))
  rcases isJSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  rw [doubleCommutant_sub_one] at hp_comm
  have he_comm : 1 - p ∈ commutant a :=
    doubleCommutant_le_commutant a ((doubleCommutant a).sub_mem (doubleCommutant a).one_mem hp_comm)
  exact isStronglyJCleanElem_iff_commute_self.mpr
    ⟨1 - p, hp_idem.one_sub, (show a - (1 - p) = a - 1 + p by abel) ▸ hp_mem,
      (mem_commutant_iff_commute.mp he_comm).symm⟩

/-- Every $\Delta$-quasipolar ring is strongly $\Delta$-clean via $\Delta$-quasipolarity of
`a - 1`. -/
instance (priority := 100) IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing
    [IsDeltaQuasipolarRing R] : IsStronglyDeltaCleanRing R := by
  refine isStronglyDeltaCleanRing_iff.mpr fun a ↦ ?_
  obtain ⟨p, hp⟩ := isDeltaQuasipolarElem_iff.mp
    (IsDeltaQuasipolarRing.isDeltaQuasipolarElem (a - 1))
  rcases isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  rw [doubleCommutant_sub_one] at hp_comm
  have he_comm : 1 - p ∈ commutant a :=
    doubleCommutant_le_commutant a ((doubleCommutant a).sub_mem (doubleCommutant a).one_mem hp_comm)
  exact isStronglyDeltaCleanElem_iff_commute_self.mpr
    ⟨1 - p, hp_idem.one_sub, (show a - (1 - p) = a - 1 + p by abel) ▸ hp_mem,
      (mem_commutant_iff_commute.mp he_comm).symm⟩

variable (R) in
/-- Over any $\Delta$-clean ring `R`,
`deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R)`. -/
theorem deltaRadical_eq_jacobson_of_isDeltaCleanRing [IsDeltaCleanRing R] :
    deltaRadical R = Ideal.asNonUnitalSubring (Ring.jacobson R) :=
  deltaRadical_eq_jacobson_of_isCleanRing R

/-- Over any $\Delta$-clean ring `R`, `x ∈ deltaRadical R ↔ x ∈ Ring.jacobson R`. -/
theorem mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing [IsDeltaCleanRing R] {x : R} :
    x ∈ deltaRadical R ↔ x ∈ Ring.jacobson R := by
  rw [deltaRadical_eq_jacobson_of_isDeltaCleanRing R, Ideal.mem_asNonUnitalSubring]

/-- A ring `R` is $\Delta$-clean if and only if `R` is $J$-clean. -/
theorem isDeltaCleanRing_iff_isJCleanRing : IsDeltaCleanRing R ↔ IsJCleanRing R := by
  refine ⟨fun h ↦ isJCleanRing_iff.mpr fun a ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨e, d, he, hd, rfl⟩ := isDeltaCleanElem_iff.mp (@IsDeltaCleanRing.isDeltaCleanElem R _ h a)
  exact isJCleanElem_iff.mpr ⟨e, d, he,
    (@mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing R _ h d).mp hd, rfl⟩

/-- A ring `R` is strongly $\Delta$-clean if and only if `R` is strongly $J$-clean. -/
theorem isStronglyDeltaCleanRing_iff_isStronglyJCleanRing :
    IsStronglyDeltaCleanRing R ↔ IsStronglyJCleanRing R := by
  refine ⟨fun h ↦ isStronglyJCleanRing_iff.mpr fun a ↦ ?_, fun _ ↦ inferInstance⟩
  have hD : IsDeltaCleanRing R := @IsStronglyDeltaCleanRing.toIsDeltaCleanRing R _ h
  obtain ⟨e, d, he, hd, hc, rfl⟩ := isStronglyDeltaCleanElem_iff.mp
    (@IsStronglyDeltaCleanRing.isStronglyDeltaCleanElem R _ h a)
  exact isStronglyJCleanElem_iff.mpr ⟨e, d, he,
    (@mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing R _ hD d).mp hd, hc, rfl⟩

/-- A ring `R` is $\Delta$-quasipolar if and only if `R` is $J$-quasipolar. -/
theorem isDeltaQuasipolarRing_iff_isJQuasipolarRing :
    IsDeltaQuasipolarRing R ↔ IsJQuasipolarRing R := by
  refine ⟨fun h ↦ isJQuasipolarRing_iff.mpr fun a ↦ ?_, fun _ ↦ inferInstance⟩
  have hD : IsDeltaCleanRing R :=
    @IsStronglyDeltaCleanRing.toIsDeltaCleanRing R _
      (@IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing R _ h)
  obtain ⟨p, hp⟩ := isDeltaQuasipolarElem_iff.mp
    (@IsDeltaQuasipolarRing.isDeltaQuasipolarElem R _ h a)
  rcases isDeltaSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
  exact isJQuasipolarElem_iff.mpr ⟨p, isJSpectralIdempotent_iff.mpr
    ⟨hp_idem, hp_comm,
      (@mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing R _ hD _).mp hp_mem⟩⟩
end GeneralHierarchy

/-! ### 2. Structure of Uniquely Clean Rings and Cui–Chen Local Residue Criterion -/
section UniquelyCleanStructure
variable {R : Type*} [Ring R]

/-- **Nicholson–Zhou abelianness theorem**: every uniquely clean ring is abelian
(`IsIdempotentCentral R`). -/
theorem IsUniqueCleanRing.isIdempotentCentral [IsUniqueCleanRing R] :
    IsIdempotentCentral R :=
  inferInstance

end UniquelyCleanStructure

end Ring

namespace IsIdempotentElem

open _root_.Ring _root_.IsIdempotentElem

variable {R : Type*} [Ring R]

/-- For any central idempotent `e` in a uniquely clean ring `R`, the corner ring `he.Corner`
(`e R e`) is uniquely clean. -/
theorem isUniqueCleanRing_corner_of_mem_center [Ring.IsUniqueCleanRing R]
    {e : R} (he : IsIdempotentElem e) (hc : e ∈ Subring.center R) :
    Ring.IsUniqueCleanRing he.Corner :=
  _root_.IsIdempotentElem.isUniquelyCleanRing_corner_of_mem_center he hc

/-- Every idempotent corner `he.Corner` of a uniquely clean ring `R` is uniquely clean. -/
theorem isUniqueCleanRing_corner [Ring.IsUniqueCleanRing R] {e : R}
    (he : IsIdempotentElem e) : Ring.IsUniqueCleanRing he.Corner :=
  _root_.IsIdempotentElem.isUniquelyCleanRing_corner he

end IsIdempotentElem

namespace Ring

open _root_.Ring

section UniquelyCleanStructure
variable {R : Type*} [Ring R]

variable (R) in
/-- Over any uniquely clean ring `R`, `(2 : R)` belongs to `Ring.jacobson R`. -/
theorem two_mem_jacobson_of_isUniqueCleanRing [IsUniqueCleanRing R] :
    (2 : R) ∈ Ring.jacobson R :=
  _root_.Ring.two_mem_jacobson_of_isUniquelyCleanRing

/-- Over any uniquely clean ring `R`, every unit `u : R` satisfies `u - 1 ∈ Ring.jacobson R`. -/
theorem sub_one_mem_jacobson_of_isUnit_of_isUniqueCleanRing [IsUniqueCleanRing R] {u : R}
    (hu : IsUnit u) : u - 1 ∈ Ring.jacobson R :=
  _root_.Ring.IsUniquelyCleanRing.sub_one_mem_jacobson_of_isUnit hu

/-- Every uniquely clean ring is $J$-quasipolar (hence quasipolar, $\Delta$-quasipolar, strongly
$J$-clean, and strongly $\Delta$-clean). -/
instance (priority := 100) IsUniqueCleanRing.isJQuasipolarRing [IsUniqueCleanRing R] :
    IsJQuasipolarRing R := by
  refine isJQuasipolarRing_iff.mpr fun a ↦ ?_
  obtain ⟨e, u, he, hu, rfl⟩ := isCleanElem_iff.mp (IsCleanRing.isCleanElem a)
  have hp_comm : 1 - e ∈ doubleCommutant (e + u) :=
    center_le_doubleCommutant (e + u) (IsIdempotentCentral.mem_subring_center he.one_sub)
  have hsum : (e + u) + (1 - e) = 2 + (u - 1) := by rw [← one_add_one_eq_two]; noncomm_ring
  exact isJQuasipolarElem_iff.mpr ⟨1 - e, isJSpectralIdempotent_iff.mpr ⟨he.one_sub, hp_comm,
    hsum ▸ (Ring.jacobson R).add_mem (two_mem_jacobson_of_isUniqueCleanRing R)
      (sub_one_mem_jacobson_of_isUnit_of_isUniqueCleanRing hu)⟩⟩

/-- **Cui–Chen local residue sufficiency (localness)**: if `(R ⧸ Ring.jacobson R) ≃+* ZMod 2`, then
`R` is a local ring. -/
theorem isLocalRing_of_quotient_jacobson_equiv_zmod_two
    (σ : (R ⧸ Ring.jacobson R) ≃+* ZMod 2) : IsLocalRing R := by
  let φ : R →+* ZMod 2 := σ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))
  have hnt : Nontrivial R := (σ.surjective.comp Ideal.Quotient.mk_surjective).nontrivial
  have hunit (x : R) : IsUnit x ↔ IsUnit (φ x) :=
    isUnit_quotient_jacobson_iff.symm.trans
      ⟨fun h ↦ h.map σ, fun h ↦ by
        have h' : IsUnit (σ.symm (σ (Ideal.Quotient.mk (Ring.jacobson R) x))) := h.map σ.symm
        rwa [σ.symm_apply_apply] at h'⟩
  refine @IsLocalRing.of_is_unit_or_is_unit_of_add_one R _ hnt fun {a b} hab ↦ ?_
  rw [hunit a, hunit b]
  have hφab : φ a + φ b = 1 := by rw [← map_add, hab, map_one]
  exact (by decide : ∀ x y : ZMod 2, x + y = 1 → IsUnit x ∨ IsUnit y) (φ a) (φ b) hφab

/-- **Cui–Chen local residue sufficiency (unique cleanness)**: if
`(R ⧸ Ring.jacobson R) ≃+* ZMod 2`, then `R` is uniquely clean. -/
theorem isUniqueCleanRing_of_quotient_jacobson_equiv_zmod_two
    (σ : (R ⧸ Ring.jacobson R) ≃+* ZMod 2) : IsUniqueCleanRing R := by
  have hloc : IsLocalRing R := isLocalRing_of_quotient_jacobson_equiv_zmod_two σ
  let φ : R →+* ZMod 2 := σ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))
  have hσ (x : R) : IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x) ↔ IsUnit (φ x) :=
    ⟨fun h ↦ h.map σ, fun h ↦ by
      have h' : IsUnit (σ.symm (σ (Ideal.Quotient.mk (Ring.jacobson R) x))) := h.map σ.symm
      rwa [σ.symm_apply_apply] at h'⟩
  have hunit (x : R) : IsUnit x ↔ φ x = 1 :=
    isUnit_quotient_jacobson_iff.symm.trans <|
      (hσ x).trans ((by decide : ∀ z : ZMod 2, IsUnit z ↔ z = 1) (φ x))
  refine isUniqueCleanRing_iff.mpr fun a ↦ isUniqueCleanElem_iff.mpr ?_
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (φ a) with h0 | h1
  · refine ⟨1, ⟨IsIdempotentElem.one, (hunit (a - 1)).mpr (by rw [map_sub, h0, map_one]; decide)⟩,
      fun e ⟨he, hue⟩ ↦ ?_⟩
    rcases @IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing R _ hloc e he with rfl | rfl
    · exfalso; have h := (hunit (a - 0)).mp hue; rw [sub_zero, h0] at h; exact zero_ne_one h
    · rfl
  · refine ⟨0, ⟨IsIdempotentElem.zero, (hunit (a - 0)).mpr (by rwa [sub_zero])⟩,
      fun e ⟨he, hue⟩ ↦ ?_⟩
    rcases @IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing R _ hloc e he with rfl | rfl
    · rfl
    · exfalso
      have h := (hunit (a - 1)).mp hue
      rw [map_sub, h1, map_one, sub_self] at h
      exact zero_ne_one h

/-- **Cui–Chen local residue necessity**: if `R` is a local $\Delta$-clean ring, then
`Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`. -/
theorem nonempty_quotient_jacobson_equiv_zmod_two_of_isLocalRing_of_isDeltaCleanRing
    [IsLocalRing R] [IsDeltaCleanRing R] : Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) := by
  classical
  let Q := R ⧸ Ring.jacobson R
  have h10Q : (1 : Q) ≠ 0 := one_ne_zero
  have hq01 (q : Q) : q = 0 ∨ q = 1 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨e, d, he, hd, rfl⟩ := isDeltaCleanElem_iff.mp (IsDeltaCleanRing.isDeltaCleanElem x)
    have hdJ : d ∈ Ring.jacobson R := mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing.mp hd
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hdJ, add_zero]
    rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (map_one _)
  have h11 : (1 : Q) + 1 = 0 :=
    (hq01 (1 + 1)).elim id fun h1 ↦ False.elim (h10Q (add_left_cancel (h1.trans (add_zero 1).symm)))
  have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10Z : (1 : ZMod 2) ≠ 0 := by decide
  have h11Z : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨RingEquiv.symm
    { toFun := fun z : ZMod 2 ↦ if z = 0 then (0 : Q) else 1
      invFun := fun q : Q ↦ if q = 0 then (0 : ZMod 2) else 1
      left_inv := fun z ↦ by rcases hz01 z with rfl | rfl <;> simp only [↓reduceIte, h10Q, h10Z]
      right_inv := fun q ↦ by rcases hq01 q with rfl | rfl <;> simp only [↓reduceIte, h10Q, h10Z]
      map_mul' := fun x y ↦ by
        rcases hz01 x with rfl | rfl <;> rcases hz01 y with rfl | rfl <;>
          simp only [mul_zero, mul_one, ↓reduceIte, h10Z]
      map_add' := fun x y ↦ by
        rcases hz01 x with rfl | rfl <;> rcases hz01 y with rfl | rfl <;>
          simp only [add_zero, zero_add, h11, h11Z, ↓reduceIte, h10Z] }⟩

/-- **Cui–Chen residue-field characterization**: `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)` iff
`R` is both local and uniquely clean. -/
theorem nonempty_quotient_jacobson_equiv_zmod_two_iff :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ↔ IsLocalRing R ∧ IsUniqueCleanRing R :=
  ⟨fun ⟨σ⟩ ↦ ⟨isLocalRing_of_quotient_jacobson_equiv_zmod_two σ,
    isUniqueCleanRing_of_quotient_jacobson_equiv_zmod_two σ⟩,
   fun ⟨h1, h2⟩ ↦
    @nonempty_quotient_jacobson_equiv_zmod_two_of_isLocalRing_of_isDeltaCleanRing R _ h1
      (@IsJCleanRing.toIsDeltaCleanRing R _ (@IsStronglyJCleanRing.toIsJCleanRing R _
        (@IsJQuasipolarRing.toIsStronglyJCleanRing R _
          (@IsUniqueCleanRing.isJQuasipolarRing R _ h2))))⟩

/-- Seven-way Cui–Chen equivalence for local clean/quasipolar rings via `R ⧸ J(R) ≃+* ZMod 2`. -/
theorem local_deltaClean_tfae :
    List.TFAE
      [Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2),
       IsLocalRing R ∧ IsUniqueCleanRing R,
       IsLocalRing R ∧ IsJQuasipolarRing R,
       IsLocalRing R ∧ IsDeltaQuasipolarRing R,
       IsLocalRing R ∧ IsStronglyDeltaCleanRing R,
       IsLocalRing R ∧ IsDeltaCleanRing R,
       IsLocalRing R ∧ IsJCleanRing R] := by
  tfae_have 1 → 2 := fun ⟨σ⟩ ↦ ⟨isLocalRing_of_quotient_jacobson_equiv_zmod_two σ,
    isUniqueCleanRing_of_quotient_jacobson_equiv_zmod_two σ⟩
  tfae_have 2 → 3 := fun ⟨hl, h⟩ ↦ ⟨hl, @IsUniqueCleanRing.isJQuasipolarRing R _ h⟩
  tfae_have 3 → 4 := fun ⟨hl, h⟩ ↦ ⟨hl, @IsJQuasipolarRing.toIsDeltaQuasipolarRing R _ h⟩
  tfae_have 4 → 5 := fun ⟨hl, h⟩ ↦ ⟨hl, @IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing R _ h⟩
  tfae_have 5 → 6 := fun ⟨hl, h⟩ ↦ ⟨hl, @IsStronglyDeltaCleanRing.toIsDeltaCleanRing R _ h⟩
  tfae_have 6 ↔ 7 := and_congr_right fun _ ↦ isDeltaCleanRing_iff_isJCleanRing
  tfae_have 6 → 1 := fun ⟨h1, h2⟩ ↦
    @nonempty_quotient_jacobson_equiv_zmod_two_of_isLocalRing_of_isDeltaCleanRing R _ h1 h2
  tfae_finish
end UniquelyCleanStructure

/-! ### 3. Moussavi–Danchev–Javan–Hasanzadeh Equivalence Over Abelian Rings -/
section AbelianEquivalence
variable {R : Type*} [Ring R]

/-- Over `[IsIdempotentCentral R]`, strongly $\Delta$-clean and $\Delta$-clean coincide
elementwise. -/
theorem isStronglyDeltaCleanElem_iff_isDeltaCleanElem_of_isIdempotentCentral
    [IsIdempotentCentral R] {a : R} : IsStronglyDeltaCleanElem a ↔ IsDeltaCleanElem a :=
  ⟨IsStronglyDeltaCleanElem.isDeltaCleanElem, fun ha ↦ by
    obtain ⟨e, d, he, hd, rfl⟩ := isDeltaCleanElem_iff.mp ha
    exact isStronglyDeltaCleanElem_iff.mpr
      ⟨e, d, he, hd, IsIdempotentCentral.commute_of_isIdempotentElem he d, rfl⟩⟩

/-- Over `[IsIdempotentCentral R]`, strongly $J$-clean and $J$-clean coincide elementwise. -/
theorem isStronglyJCleanElem_iff_isJCleanElem_of_isIdempotentCentral [IsIdempotentCentral R]
    {a : R} : IsStronglyJCleanElem a ↔ IsJCleanElem a :=
  ⟨IsStronglyJCleanElem.isJCleanElem, fun ha ↦ by
    obtain ⟨e, j, he, hj, rfl⟩ := isJCleanElem_iff.mp ha
    exact isStronglyJCleanElem_iff.mpr
      ⟨e, j, he, hj, IsIdempotentCentral.commute_of_isIdempotentElem he j, rfl⟩⟩

/-- Every abelian $\Delta$-clean ring is uniquely clean. -/
theorem isUniqueCleanRing_of_isIdempotentCentral_of_isDeltaCleanRing [IsIdempotentCentral R]
    [IsDeltaCleanRing R] : IsUniqueCleanRing R := by
  have hu_add_one : ∀ w : R, IsUnit w → w + 1 ∈ deltaRadical R := fun w hw ↦ by
    obtain ⟨g, d, hg, hd, hsum⟩ := isDeltaCleanElem_iff.mp (IsDeltaCleanRing.isDeltaCleanElem (-w))
    have hg_eq : -(d + w) = g := sub_eq_zero.mp (by
      have key : -(d + w) - g = (-w) - (g + d) := by abel
      rw [key, hsum, sub_self])
    have hg1 : g = 1 :=
      eq_one_of_isIdempotentElem_of_isUnit hg (hg_eq ▸ (mem_deltaRadical_iff.mp hd w hw).neg)
    have hw1 : w + 1 = -d := sub_eq_zero.mp (by
      have key : (w + 1) - (-d) = (1 + d) - (-w) := by abel
      rw [key, ← hg1, ← hsum, sub_self])
    exact hw1.symm ▸ (deltaRadical R).neg_mem hd
  have h2mem : (2 : R) ∈ deltaRadical R := by
    simpa only [one_add_one_eq_two] using hu_add_one 1 isUnit_one
  have hu_sub_one : ∀ w : R, IsUnit w → w - 1 ∈ deltaRadical R := fun w hw ↦ by
    have heq : (w + 1) - 2 = w - 1 := by rw [← one_add_one_eq_two]; noncomm_ring
    exact heq ▸ (deltaRadical R).sub_mem (hu_add_one w hw) h2mem
  refine isUniqueCleanRing_iff.mpr fun a ↦ ?_
  obtain ⟨e, u, he, hu, hsum⟩ := isCleanElem_iff.mp (IsCleanRing.isCleanElem a)
  have hae : a - e = u := (eq_sub_of_add_eq' hsum.symm).symm
  refine isUniqueCleanElem_iff.mpr ⟨e, ⟨he, hae.symm ▸ hu⟩, fun f ⟨hf, huf⟩ ↦ ?_⟩
  have hdiff : f - e ∈ deltaRadical R :=
    (show ((a - e) - 1) - ((a - f) - 1) = f - e by abel) ▸
      (deltaRadical R).sub_mem (hu_sub_one (a - e) (hae.symm ▸ hu)) (hu_sub_one (a - f) huf)
  exact eq_of_isIdempotentElem_of_commute_of_sub_mem_deltaRadical hf he
    (IsIdempotentCentral.commute_of_isIdempotentElem hf e) hdiff

/-- **Moussavi–Danchev–Javan–Hasanzadeh abelian equivalence**: over any abelian ring `R`
(`[IsIdempotentCentral R]`), $\Delta$-quasipolar, strongly $\Delta$-clean, $\Delta$-clean,
uniquely clean, $J$-quasipolar, strongly $J$-clean, and $J$-clean coincide. -/
theorem abelian_deltaClean_tfae [IsIdempotentCentral R] :
    List.TFAE
      [IsDeltaQuasipolarRing R, IsStronglyDeltaCleanRing R, IsDeltaCleanRing R,
       IsUniqueCleanRing R, IsJQuasipolarRing R, IsStronglyJCleanRing R, IsJCleanRing R] := by
  tfae_have 4 → 5 := fun h ↦ @IsUniqueCleanRing.isJQuasipolarRing R _ h
  tfae_have 5 → 1 := fun h ↦ @IsJQuasipolarRing.toIsDeltaQuasipolarRing R _ h
  tfae_have 1 → 2 := fun h ↦ @IsDeltaQuasipolarRing.toIsStronglyDeltaCleanRing R _ h
  tfae_have 2 → 3 := fun h ↦ @IsStronglyDeltaCleanRing.toIsDeltaCleanRing R _ h
  tfae_have 5 → 6 := fun h ↦ @IsJQuasipolarRing.toIsStronglyJCleanRing R _ h
  tfae_have 6 → 7 := fun h ↦ @IsStronglyJCleanRing.toIsJCleanRing R _ h
  tfae_have 7 → 3 := fun h ↦ @IsJCleanRing.toIsDeltaCleanRing R _ h
  tfae_have 3 → 4 := fun h ↦ @isUniqueCleanRing_of_isIdempotentCentral_of_isDeltaCleanRing R _ _ h
  tfae_finish

/-- Over an abelian ring `R`, `IsDeltaQuasipolarRing R ↔ IsUniqueCleanRing R`. -/
theorem isDeltaQuasipolarRing_iff_isUniqueCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsDeltaQuasipolarRing R ↔ IsUniqueCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 1 4

/-- Over an abelian ring `R`, `IsStronglyDeltaCleanRing R ↔ IsDeltaCleanRing R`. -/
theorem isStronglyDeltaCleanRing_iff_isDeltaCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsStronglyDeltaCleanRing R ↔ IsDeltaCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 2 3

/-- Over an abelian ring `R`, `IsStronglyDeltaCleanRing R ↔ IsUniqueCleanRing R`. -/
theorem isStronglyDeltaCleanRing_iff_isUniqueCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsStronglyDeltaCleanRing R ↔ IsUniqueCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 2 4

/-- Over an abelian ring `R`, `IsDeltaCleanRing R ↔ IsUniqueCleanRing R`. -/
theorem isDeltaCleanRing_iff_isUniqueCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsDeltaCleanRing R ↔ IsUniqueCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 3 4

/-- Over an abelian ring `R`, `IsJQuasipolarRing R ↔ IsUniqueCleanRing R`. -/
theorem isJQuasipolarRing_iff_isUniqueCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsJQuasipolarRing R ↔ IsUniqueCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 5 4

/-- Over an abelian ring `R`, `IsStronglyJCleanRing R ↔ IsJCleanRing R`. -/
theorem isStronglyJCleanRing_iff_isJCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsStronglyJCleanRing R ↔ IsJCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 6 7

/-- Over an abelian ring `R`, `IsJCleanRing R ↔ IsUniqueCleanRing R`. -/
theorem isJCleanRing_iff_isUniqueCleanRing_of_isIdempotentCentral
    [IsIdempotentCentral R] : IsJCleanRing R ↔ IsUniqueCleanRing R :=
  (abelian_deltaClean_tfae (R := R)).out 7 4
end AbelianEquivalence

/-! ### 4. Structural Rigidity and Abelianness of Uniquely $\Delta$-Clean Rings -/
section UniquelyDeltaClean
variable {R : Type*} [Ring R]

variable (R) in
/-- Over any $\Delta$-clean ring `R`, `(2 : R)` belongs to `deltaRadical R`. -/
theorem two_mem_deltaRadical_of_isDeltaCleanRing [IsDeltaCleanRing R] :
    (2 : R) ∈ deltaRadical R := by
  obtain ⟨e, d, he, hd, hsum⟩ :=
    isDeltaCleanElem_iff.mp (IsDeltaCleanRing.isDeltaCleanElem (-1 : R))
  have heq : -(d + 1) = e := sub_eq_zero.mp (by
    have key : -(d + 1) - e = (-1 : R) - (e + d) := by noncomm_ring
    rw [key, hsum, sub_self])
  have he1 : e = 1 :=
    eq_one_of_isIdempotentElem_of_isUnit he (heq ▸ (isUnit_add_one_of_mem_deltaRadical hd).neg)
  rw [he1] at hsum
  have h2d : (2 : R) = -d := sub_eq_zero.mp (by
    have key : (1 + 1 : R) - (-d) = (1 + d) - (-1) := by noncomm_ring
    rw [one_add_one_eq_two] at key
    rw [key, ← hsum, sub_self])
  exact h2d.symm ▸ (deltaRadical R).neg_mem hd

variable (R) in
/-- Over any $\Delta$-clean ring `R`, `(2 : R)` belongs to `Ring.jacobson R`. -/
theorem two_mem_jacobson_of_isDeltaCleanRing [IsDeltaCleanRing R] : (2 : R) ∈ Ring.jacobson R :=
  mem_deltaRadical_iff_mem_jacobson_of_isDeltaCleanRing.mp
    (two_mem_deltaRadical_of_isDeltaCleanRing R)

/-- **Unit-conjugation invariance in commutants**: if `a = e + (a - e)` is the unique $\Delta$-clean
decomposition of `a : R`, then every unit `u ∈ commutant a` commutes with `e`. -/
theorem commute_of_isUniquelyDeltaCleanElem_of_isUnit {a e u : R}
    (ha : IsUniquelyDeltaCleanElem a) (he : IsIdempotentElem e) (hd : a - e ∈ deltaRadical R)
    (hu : IsUnit u) (hcomm : u ∈ commutant a) : Commute u e := by
  obtain ⟨v, rfl⟩ := hu
  have hav : (v : R) * a * ↑v⁻¹ = a := by
    rw [← mem_commutant_iff.mp hcomm, mul_assoc, v.mul_inv, mul_one]
  have he' : IsIdempotentElem ((v : R) * e * ↑v⁻¹) := by
    change ((v : R) * e * ↑v⁻¹) * ((v : R) * e * ↑v⁻¹) = (v : R) * e * ↑v⁻¹
    calc ((v : R) * e * ↑v⁻¹) * ((v : R) * e * ↑v⁻¹)
      _ = (v : R) * (e * (↑v⁻¹ * v) * e) * ↑v⁻¹ := by simp only [mul_assoc]
      _ = (v : R) * e * ↑v⁻¹ := by rw [v.inv_mul, mul_one, he.eq]
  have hd' : a - (v : R) * e * ↑v⁻¹ ∈ deltaRadical R := by
    have hconj : a - (v : R) * e * ↑v⁻¹ = (v : R) * (a - e) * ↑v⁻¹ := by
      calc a - (v : R) * e * ↑v⁻¹ = (v : R) * a * ↑v⁻¹ - (v : R) * e * ↑v⁻¹ := by rw [hav]
        _ = (v : R) * (a - e) * ↑v⁻¹ := by noncomm_ring
    exact hconj.symm ▸ mul_mem_deltaRadical_of_isUnit_right
      (mul_mem_deltaRadical_of_isUnit_left v.isUnit hd) v⁻¹.isUnit
  have heq : (v : R) * e * ↑v⁻¹ = e :=
    (isUniquelyDeltaCleanElem_iff.mp ha).unique ⟨he', hd'⟩ ⟨he, hd⟩
  change (v : R) * e = e * v
  calc (v : R) * e = ((v : R) * e * ↑v⁻¹) * v := by rw [mul_assoc, v.inv_mul, mul_one]
    _ = e * v := by rw [heq]

/-- Every uniquely $\Delta$-clean square-zero element `x : R` (`x ^ 2 = 0`) belongs to
`deltaRadical R`. -/
theorem mem_deltaRadical_of_sq_eq_zero_of_isUniquelyDeltaCleanElem {x : R}
    (hx_uniq : IsUniquelyDeltaCleanElem x) (hx : x ^ 2 = 0) : x ∈ deltaRadical R := by
  obtain ⟨e, ⟨he, hd⟩, _⟩ := isUniquelyDeltaCleanElem_iff.mp hx_uniq
  let d : R := x - e
  have hnil : IsNilpotent x := ⟨2, hx⟩
  have hcomm_1x : Commute (1 + x) e := commute_of_isUniquelyDeltaCleanElem_of_isUnit hx_uniq he hd
    hnil.isUnit_one_add ((commutant x).add_mem (commutant x).one_mem (self_mem_commutant x))
  have hcomm_x : Commute x e := by
    change x * e = e * x
    have h : (1 + x) * e = e * (1 + x) := hcomm_1x.eq
    rw [add_mul, one_mul, mul_add, mul_one] at h
    exact add_left_cancel h
  have hde : d * e = e * d := (hcomm_x.sub_left (Commute.refl e)).eq
  have he_eq : e = -(2 * (e * d) + d * d) := by
    have hx_sum : x = e + d := (add_sub_cancel e x).symm
    have hsum0 : e + (2 * (e * d) + d * d) = 0 := by
      calc e + (2 * (e * d) + d * d)
        _ = (e + d) ^ 2 - (e * e - e) - (d * e - e * d) := by noncomm_ring
        _ = 0 := by rw [← hx_sum, hx, he.eq, hde]; abel
    exact eq_neg_of_add_eq_zero_left hsum0
  have hed_mem : e * d ∈ deltaRadical R := mul_mem_deltaRadical_of_isIdempotentElem_left he hd
  have h2ed_mem : 2 * (e * d) ∈ deltaRadical R :=
    two_mul (e * d) ▸ (deltaRadical R).add_mem hed_mem hed_mem
  have he_mem : e ∈ deltaRadical R := he_eq.symm ▸ (deltaRadical R).neg_mem
    ((deltaRadical R).add_mem h2ed_mem ((deltaRadical R).mul_mem hd hd))
  have he0 : e = 0 := eq_zero_of_mem_deltaRadical_of_isIdempotentElem he_mem he
  simpa only [he0, sub_zero] using hd

/-- Over any uniquely $\Delta$-clean ring `R`, every square-zero element (`x ^ 2 = 0`) belongs to
`deltaRadical R`. -/
theorem mem_deltaRadical_of_sq_eq_zero_of_isUniquelyDeltaCleanRing [IsUniquelyDeltaCleanRing R]
    {x : R} (hx : x ^ 2 = 0) : x ∈ deltaRadical R :=
  mem_deltaRadical_of_sq_eq_zero_of_isUniquelyDeltaCleanElem
    (IsUniquelyDeltaCleanRing.isUniquelyDeltaCleanElem x) hx

/-- Every uniquely $\Delta$-clean ring is abelian (`IsIdempotentCentral R`). -/
theorem IsUniquelyDeltaCleanRing.isIdempotentCentral [IsUniquelyDeltaCleanRing R] :
    IsIdempotentCentral R := by
  refine isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mpr fun e x he ↦ ?_
  have hs_sq : (e * x * (1 - e)) ^ 2 = 0 := by
    calc (e * x * (1 - e)) ^ 2 = e * x * ((1 - e) * e) * x * (1 - e) := by noncomm_ring
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  have hs_mem : e * x * (1 - e) ∈ deltaRadical R :=
    mem_deltaRadical_of_sq_eq_zero_of_isUniquelyDeltaCleanRing hs_sq
  have hef_mem : e - IsIdempotentElem.leftShear e x ∈ deltaRadical R :=
    (show -(e * x * (1 - e)) = e - IsIdempotentElem.leftShear e x by
      rw [IsIdempotentElem.leftShear_def]; abel) ▸ (deltaRadical R).neg_mem hs_mem
  have hfeq : IsIdempotentElem.leftShear e x = e :=
    (isUniquelyDeltaCleanElem_iff.mp (IsUniquelyDeltaCleanRing.isUniquelyDeltaCleanElem e)).unique
      ⟨he.isIdempotentElem_leftShear x, hef_mem⟩
      ⟨he, by rw [sub_self]; exact (deltaRadical R).zero_mem⟩
  rw [IsIdempotentElem.leftShear_def] at hfeq
  exact add_left_cancel (hfeq.trans (add_zero e).symm)

/-- Every uniquely $\Delta$-clean ring is uniquely clean. -/
instance (priority := 100) IsUniquelyDeltaCleanRing.toIsUniqueCleanRing
    [IsUniquelyDeltaCleanRing R] : IsUniqueCleanRing R :=
  @isUniqueCleanRing_of_isIdempotentCentral_of_isDeltaCleanRing R _
    IsUniquelyDeltaCleanRing.isIdempotentCentral
    (isDeltaCleanRing_iff.mpr fun a ↦
      (IsUniquelyDeltaCleanRing.isUniquelyDeltaCleanElem a).isDeltaCleanElem)

/-- Every uniquely clean ring is uniquely $\Delta$-clean. -/
theorem isUniquelyDeltaCleanRing_of_isUniqueCleanRing [IsUniqueCleanRing R] :
    IsUniquelyDeltaCleanRing R := by
  refine isUniquelyDeltaCleanRing_iff.mpr fun a ↦ ?_
  obtain ⟨e, d, he, hd, hsum⟩ := isDeltaCleanElem_iff.mp (IsDeltaCleanRing.isDeltaCleanElem a)
  have hae : a - e = d := (eq_sub_of_add_eq' hsum.symm).symm
  refine isUniquelyDeltaCleanElem_iff.mpr ⟨e, ⟨he, hae.symm ▸ hd⟩, fun f ⟨hf, hdf⟩ ↦ ?_⟩
  have hu_e : IsUnit (a - (1 - e)) :=
    (show (a - e) + (2 * e - 1) = a - (1 - e) by noncomm_ring) ▸
      mem_deltaRadical_iff.mp (hae.symm ▸ hd) (2 * e - 1)
        (isUnit_two_mul_sub_one_of_isIdempotentElem he)
  have hu_f : IsUnit (a - (1 - f)) :=
    (show (a - f) + (2 * f - 1) = a - (1 - f) by noncomm_ring) ▸
      mem_deltaRadical_iff.mp hdf (2 * f - 1) (isUnit_two_mul_sub_one_of_isIdempotentElem hf)
  have h1eq : 1 - f = 1 - e :=
    (isUniqueCleanElem_iff.mp (IsUniqueCleanRing.isUniqueCleanElem a)).unique
      ⟨hf.one_sub, hu_f⟩ ⟨he.one_sub, hu_e⟩
  have key : f - e = (1 - e) - (1 - f) := by abel
  exact sub_eq_zero.mp (by rw [key, h1eq, sub_self])

/-- A ring `R` is uniquely $\Delta$-clean if and only if `R` is uniquely clean. -/
theorem isUniquelyDeltaCleanRing_iff_isUniqueCleanRing :
    IsUniquelyDeltaCleanRing R ↔ IsUniqueCleanRing R :=
  ⟨fun _ ↦ inferInstance, fun h ↦ @isUniquelyDeltaCleanRing_of_isUniqueCleanRing R _ h⟩

/-- Every subsingleton ring is uniquely $\Delta$-clean. -/
theorem isUniquelyDeltaCleanRing_of_subsingleton [Subsingleton R] : IsUniquelyDeltaCleanRing R :=
  isUniquelyDeltaCleanRing_iff.mpr fun a ↦ isUniquelyDeltaCleanElem_iff.mpr
    ⟨0, ⟨IsIdempotentElem.zero, by
      have h0 : a - 0 = 0 := Subsingleton.elim _ _
      rw [h0]; exact (deltaRadical R).zero_mem⟩, fun e _ ↦ Subsingleton.elim e 0⟩

/-- Every subsingleton ring is an instance of `IsUniquelyDeltaCleanRing`. -/
instance (priority := 100) IsUniquelyDeltaCleanRing.ofSubsingleton [Subsingleton R] :
    IsUniquelyDeltaCleanRing R :=
  isUniquelyDeltaCleanRing_of_subsingleton

/-- Every subsingleton ring is uniquely clean. -/
theorem IsUniqueCleanRing.ofSubsingleton [Subsingleton R] :
    IsUniqueCleanRing R :=
  _root_.Ring.IsUniquelyCleanRing.ofSubsingleton

/-- Every subsingleton ring is $\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_of_subsingleton [Subsingleton R] : IsDeltaQuasipolarRing R :=
  @IsJQuasipolarRing.toIsDeltaQuasipolarRing R _
    (@IsUniqueCleanRing.isJQuasipolarRing R _ IsUniqueCleanRing.ofSubsingleton)
end UniquelyDeltaClean

end Ring

/-! ### 5. Ring Isomorphism Transfers -/
namespace RingEquiv
section Transfers
variable {R S : Type*} [Ring R] [Ring S]

private lemma isJCleanRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (τ : A ≃+* B)
    (h : Ring.IsJCleanRing A) : Ring.IsJCleanRing B :=
  Ring.isJCleanRing_iff.mpr fun b ↦ by
    obtain ⟨e, j, he, hj, hsum⟩ := Ring.isJCleanElem_iff.mp (h.isJCleanElem (τ.symm b))
    exact Ring.isJCleanElem_iff.mpr ⟨τ e, τ j, he.map τ, (mem_jacobson_iff τ).mpr hj,
      by rw [← map_add, ← hsum, τ.apply_symm_apply]⟩

/-- Isomorphism invariance of `Ring.IsJCleanRing`. -/
theorem isJCleanRing_iff (σ : R ≃+* S) : Ring.IsJCleanRing R ↔ Ring.IsJCleanRing S :=
  ⟨isJCleanRing_of_ringEquiv σ, isJCleanRing_of_ringEquiv σ.symm⟩

private lemma isStronglyJCleanRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (τ : A ≃+* B)
    (h : Ring.IsStronglyJCleanRing A) : Ring.IsStronglyJCleanRing B :=
  Ring.isStronglyJCleanRing_iff.mpr fun b ↦ by
    obtain ⟨e, j, he, hj, hc, hsum⟩ :=
      Ring.isStronglyJCleanElem_iff.mp (h.isStronglyJCleanElem (τ.symm b))
    exact Ring.isStronglyJCleanElem_iff.mpr ⟨τ e, τ j, he.map τ, (mem_jacobson_iff τ).mpr hj,
      hc.map τ, by rw [← map_add, ← hsum, τ.apply_symm_apply]⟩

/-- Isomorphism invariance of `Ring.IsStronglyJCleanRing`. -/
theorem isStronglyJCleanRing_iff (σ : R ≃+* S) :
    Ring.IsStronglyJCleanRing R ↔ Ring.IsStronglyJCleanRing S :=
  ⟨isStronglyJCleanRing_of_ringEquiv σ, isStronglyJCleanRing_of_ringEquiv σ.symm⟩

/-- Isomorphism invariance of `Ring.IsDeltaCleanRing`. -/
theorem isDeltaCleanRing_iff (σ : R ≃+* S) : Ring.IsDeltaCleanRing R ↔ Ring.IsDeltaCleanRing S :=
  Ring.isDeltaCleanRing_iff_isJCleanRing.trans
    ((isJCleanRing_iff σ).trans Ring.isDeltaCleanRing_iff_isJCleanRing.symm)

/-- Isomorphism invariance of `Ring.IsStronglyDeltaCleanRing`. -/
theorem isStronglyDeltaCleanRing_iff (σ : R ≃+* S) :
    Ring.IsStronglyDeltaCleanRing R ↔ Ring.IsStronglyDeltaCleanRing S :=
  Ring.isStronglyDeltaCleanRing_iff_isStronglyJCleanRing.trans
    ((isStronglyJCleanRing_iff σ).trans Ring.isStronglyDeltaCleanRing_iff_isStronglyJCleanRing.symm)

/-- Isomorphism invariance of `Ring.IsUniqueCleanRing`. -/
theorem isUniqueCleanRing_iff (σ : R ≃+* S) :
    Ring.IsUniqueCleanRing R ↔ Ring.IsUniqueCleanRing S :=
  _root_.RingEquiv.isUniquelyCleanRing_iff σ

/-- Isomorphism invariance of `Ring.IsUniquelyDeltaCleanRing`. -/
theorem isUniquelyDeltaCleanRing_iff (σ : R ≃+* S) :
    Ring.IsUniquelyDeltaCleanRing R ↔ Ring.IsUniquelyDeltaCleanRing S :=
  Ring.isUniquelyDeltaCleanRing_iff_isUniqueCleanRing.trans
    ((isUniqueCleanRing_iff σ).trans Ring.isUniquelyDeltaCleanRing_iff_isUniqueCleanRing.symm)

private lemma isJQuasipolarRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (τ : A ≃+* B)
    (h : Ring.IsJQuasipolarRing A) : Ring.IsJQuasipolarRing B :=
  Ring.isJQuasipolarRing_iff.mpr fun b ↦ by
    obtain ⟨p, hp⟩ := Ring.isJQuasipolarElem_iff.mp (h.isJQuasipolarElem (τ.symm b))
    rcases Ring.isJSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hp_mem⟩
    refine Ring.isJQuasipolarElem_iff.mpr
      ⟨τ p, Ring.isJSpectralIdempotent_iff.mpr ⟨hp_idem.map τ, ?_, ?_⟩⟩
    · simpa only [τ.apply_symm_apply] using
        (mem_doubleCommutant_iff τ (a := τ.symm b) (y := p)).mpr hp_comm
    · simpa only [map_add, τ.apply_symm_apply] using
        (mem_jacobson_iff τ (x := τ.symm b + p)).mpr hp_mem

/-- Isomorphism invariance of `Ring.IsJQuasipolarRing`. -/
theorem isJQuasipolarRing_iff (σ : R ≃+* S) :
    Ring.IsJQuasipolarRing R ↔ Ring.IsJQuasipolarRing S :=
  ⟨isJQuasipolarRing_of_ringEquiv σ, isJQuasipolarRing_of_ringEquiv σ.symm⟩

/-- Isomorphism invariance of `Ring.IsDeltaQuasipolarRing`. -/
theorem isDeltaQuasipolarRing_iff (σ : R ≃+* S) :
    Ring.IsDeltaQuasipolarRing R ↔ Ring.IsDeltaQuasipolarRing S :=
  Ring.isDeltaQuasipolarRing_iff_isJQuasipolarRing.trans
    ((isJQuasipolarRing_iff σ).trans Ring.isDeltaQuasipolarRing_iff_isJQuasipolarRing.symm)

private lemma isQuasipolarRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (τ : A ≃+* B)
    (h : Ring.IsQuasipolarRing A) : Ring.IsQuasipolarRing B :=
  Ring.isQuasipolarRing_iff.mpr fun b ↦ by
    obtain ⟨p, hp⟩ := Ring.isQuasipolarElem_iff.mp (h.isQuasipolarElem (τ.symm b))
    rcases Ring.isSpectralIdempotent_iff.mp hp with ⟨hp_idem, hp_comm, hu, hqnil⟩
    refine Ring.isQuasipolarElem_iff.mpr
      ⟨τ p, Ring.isSpectralIdempotent_iff.mpr ⟨hp_idem.map τ, ?_, ?_, ?_⟩⟩
    · simpa only [τ.apply_symm_apply] using
        (mem_doubleCommutant_iff τ (a := τ.symm b) (y := p)).mpr hp_comm
    · simpa only [map_add, τ.apply_symm_apply] using hu.map τ
    · simpa only [map_mul, τ.apply_symm_apply] using
        (isQuasinilpotent_iff τ (a := τ.symm b * p)).mpr hqnil

/-- Isomorphism invariance of `Ring.IsQuasipolarRing`. -/
theorem isQuasipolarRing_iff (σ : R ≃+* S) :
    Ring.IsQuasipolarRing R ↔ Ring.IsQuasipolarRing S :=
  ⟨isQuasipolarRing_of_ringEquiv σ, isQuasipolarRing_of_ringEquiv σ.symm⟩
end Transfers
end RingEquiv

/-! ### 6. Non-$\Delta$-Clean Polynomial and Matrix Obstructions -/
namespace Ring
section Obstructions
variable {R : Type*} [Ring R]

/-- Over any $\Delta$-clean ring `R`, `x ^ 2 - x ∈ Ring.jacobson R` for every `x : R`. -/
theorem sq_sub_self_mem_jacobson_of_isDeltaCleanRing [IsDeltaCleanRing R] (x : R) :
    x ^ 2 - x ∈ Ring.jacobson R := by
  have hJ : IsJCleanRing R := isDeltaCleanRing_iff_isJCleanRing.mp ‹_›
  obtain ⟨e, j, he, hj, rfl⟩ := isJCleanElem_iff.mp (hJ.isJCleanElem x)
  have hexp : (e + j) ^ 2 - (e + j) = (e * e - e) + (e * j + j * e + j * j - j) := by noncomm_ring
  rw [hexp, he.eq, sub_self, zero_add]
  exact (Ring.jacobson R).sub_mem ((Ring.jacobson R).add_mem ((Ring.jacobson R).add_mem
    ((Ring.jacobson R).mul_mem_left e hj) (Ideal.mul_mem_right e (Ring.jacobson R) hj))
    ((Ring.jacobson R).mul_mem_left j hj)) hj

/-- Over any $\Delta$-clean ring `R`, `x ^ 2 - x ∈ deltaRadical R` for every `x : R`. -/
theorem sq_sub_self_mem_deltaRadical_of_isDeltaCleanRing [IsDeltaCleanRing R] (x : R) :
    x ^ 2 - x ∈ deltaRadical R :=
  mem_deltaRadical_of_mem_jacobson (sq_sub_self_mem_jacobson_of_isDeltaCleanRing x)
end Obstructions
end Ring

namespace Polynomial
open _root_.Polynomial
section NonDeltaClean
variable {R : Type*} [Ring R]

/-- **Moussavi–Danchev–Javan–Hasanzadeh polynomial obstruction**: for every nontrivial unital ring
`R`, the polynomial ring `R[X]` is not $\Delta$-clean. -/
theorem not_isDeltaCleanRing [Nontrivial R] : ¬ Ring.IsDeltaCleanRing R[X] := by
  intro h
  have hX : (Polynomial.X : R[X]) ^ 2 - Polynomial.X ∈ Ring.jacobson R[X] :=
    @Ring.sq_sub_self_mem_jacobson_of_isDeltaCleanRing R[X] _ h Polynomial.X
  obtain ⟨u, hu_eq⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hX 1
  let p : R[X] := ↑u⁻¹
  have hp : (1 - Polynomial.X + Polynomial.X ^ 2) * p = 1 :=
    (show 1 - Polynomial.X + Polynomial.X ^ 2 = (u : R[X]) by rw [hu_eq]; noncomm_ring) ▸ u.mul_inv
  have hcube : p + Polynomial.X * (Polynomial.X * (Polynomial.X * p)) = 1 + Polynomial.X := by
    have hmul : (1 + Polynomial.X) * ((1 - Polynomial.X + Polynomial.X ^ 2) * p) =
        1 + Polynomial.X := by rw [hp, mul_one]
    have hexp : (1 + (Polynomial.X : R[X])) * ((1 - Polynomial.X + Polynomial.X ^ 2) * p) =
        p + Polynomial.X * (Polynomial.X * (Polynomial.X * p)) := by noncomm_ring
    rwa [hexp] at hmul
  have hcoeff (k : ℕ) : p.coeff (3 * k) = (-1 : R) ^ k := by
    induction k with
    | zero =>
      have h0 := congrArg (fun q : R[X] ↦ q.coeff 0) hcube
      simpa only [Nat.mul_zero, pow_zero, coeff_add, coeff_X_mul_zero, add_zero, coeff_one,
        ↓reduceIte, coeff_X_zero] using h0
    | succ k ih =>
      have hk := congrArg (fun q : R[X] ↦ q.coeff (3 * k + 3)) hcube
      have h10 : (1 : R[X]).coeff (3 * k + 3) = 0 := by rw [coeff_one, ite_eq_right (by omega)]
      have hX0 : (Polynomial.X : R[X]).coeff (3 * k + 3) = 0 := by
        rw [coeff_X, ite_eq_right (by omega)]
      simp only [coeff_add, coeff_X_mul, h10, hX0, add_zero] at hk
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, eq_neg_of_add_eq_zero_left hk, ih, pow_succ,
        mul_neg, mul_one]
  have hvanish : p.coeff (3 * (p.natDegree + 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  exact ((isUnit_one.neg : IsUnit (-1 : R)).pow (p.natDegree + 1)).ne_zero
    ((hcoeff (p.natDegree + 1)).symm.trans hvanish)

/-- For every nontrivial ring `R`, `R[X]` is not strongly $\Delta$-clean. -/
theorem not_isStronglyDeltaCleanRing [Nontrivial R] : ¬ Ring.IsStronglyDeltaCleanRing R[X] :=
  fun h ↦ not_isDeltaCleanRing h.toIsDeltaCleanRing

/-- For every nontrivial ring `R`, `R[X]` is not $\Delta$-quasipolar. -/
theorem not_isDeltaQuasipolarRing [Nontrivial R] : ¬ Ring.IsDeltaQuasipolarRing R[X] :=
  fun h ↦ not_isStronglyDeltaCleanRing h.toIsStronglyDeltaCleanRing

/-- For every nontrivial ring `R`, `R[X]` is not $J$-clean. -/
theorem not_isJCleanRing [Nontrivial R] : ¬ Ring.IsJCleanRing R[X] :=
  fun h ↦ not_isDeltaCleanRing h.toIsDeltaCleanRing

/-- For every nontrivial ring `R`, `R[X]` is not strongly $J$-clean. -/
theorem not_isStronglyJCleanRing [Nontrivial R] : ¬ Ring.IsStronglyJCleanRing R[X] :=
  fun h ↦ not_isJCleanRing h.toIsJCleanRing

/-- For every nontrivial ring `R`, `R[X]` is not $J$-quasipolar. -/
theorem not_isJQuasipolarRing [Nontrivial R] : ¬ Ring.IsJQuasipolarRing R[X] :=
  fun h ↦ not_isDeltaQuasipolarRing h.toIsDeltaQuasipolarRing

/-- For every nontrivial ring `R`, `R[X]` is not uniquely clean. -/
theorem not_isUniqueCleanRing [Nontrivial R] : ¬ Ring.IsUniqueCleanRing R[X] :=
  fun h ↦ not_isJQuasipolarRing h.isJQuasipolarRing

/-- For every nontrivial ring `R`, `R[X]` is not uniquely $\Delta$-clean. -/
theorem not_isUniquelyDeltaCleanRing [Nontrivial R] : ¬ Ring.IsUniquelyDeltaCleanRing R[X] :=
  fun h ↦ not_isUniqueCleanRing h.toIsUniqueCleanRing

/-- Sharpness of `[Nontrivial R]`: when `[Subsingleton R]`, `R[X]` is $\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_of_subsingleton [Subsingleton R] :
    Ring.IsDeltaQuasipolarRing R[X] := Ring.isDeltaQuasipolarRing_of_subsingleton
end NonDeltaClean
end Polynomial

namespace Matrix
open _root_.Matrix
section NonDeltaClean

/-- **Moussavi–Danchev–Javan–Hasanzadeh matrix obstruction**: for any finite index type `n` with at
least two elements (`[Nontrivial n]`) and any nontrivial ring `R`, `Matrix n n R` is not
$\Delta$-clean. -/
theorem not_isDeltaCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsDeltaCleanRing (Matrix n n R) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have hsq : (single i j (1 : R) : Matrix n n R) ^ 2 = 0 := by
    rw [pow_two]
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      rw [single_apply_of_ne _ _ _ _ _ (fun h ↦ hij h.1), mul_zero]
    · rw [single_apply_of_ne _ _ _ _ _ (fun h ↦ hjk h.2), zero_mul]
  have hmem_neg : -single i j (1 : R) ∈ Ring.jacobson (Matrix n n R) := by
    simpa only [hsq, zero_sub] using
      @Ring.sq_sub_self_mem_jacobson_of_isDeltaCleanRing (Matrix n n R) _ h (single i j 1)
  have hmem : single i j (1 : R) ∈ Ring.jacobson (Matrix n n R) := by
    simpa only [neg_neg] using (Ring.jacobson (Matrix n n R)).neg_mem hmem_neg
  have hu : IsUnit (1 - single j j (1 : R)) := by
    have h1 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (-single j i 1)
    rwa [neg_mul, single_mul_single_same, one_mul, ← sub_eq_add_neg] at h1
  have hann : (1 - single j j (1 : R)) * single j j 1 = 0 := by
    rw [sub_mul, one_mul, single_mul_single_same, one_mul, sub_self]
  obtain ⟨u, hu_eq⟩ := hu
  have hEjj : single j j (1 : R) = 0 := by
    calc single j j (1 : R) = (↑u⁻¹ * (u : Matrix n n R)) * single j j 1 := by
          rw [u.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((1 - single j j 1) * single j j 1) := by rw [mul_assoc, hu_eq]
      _ = 0 := by rw [hann, mul_zero]
  exact one_ne_zero
    (by simpa only [single_apply_same, Matrix.zero_apply] using congrFun (congrFun hEjj j) j)

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not strongly $\Delta$-clean. -/
theorem not_isStronglyDeltaCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsStronglyDeltaCleanRing (Matrix n n R) :=
  fun h ↦ not_isDeltaCleanRing h.toIsDeltaCleanRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not $\Delta$-quasipolar. -/
theorem not_isDeltaQuasipolarRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsDeltaQuasipolarRing (Matrix n n R) :=
  fun h ↦ not_isStronglyDeltaCleanRing h.toIsStronglyDeltaCleanRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not $J$-clean. -/
theorem not_isJCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsJCleanRing (Matrix n n R) :=
  fun h ↦ not_isDeltaCleanRing h.toIsDeltaCleanRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not strongly $J$-clean. -/
theorem not_isStronglyJCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsStronglyJCleanRing (Matrix n n R) :=
  fun h ↦ not_isJCleanRing h.toIsJCleanRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not $J$-quasipolar. -/
theorem not_isJQuasipolarRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsJQuasipolarRing (Matrix n n R) :=
  fun h ↦ not_isDeltaQuasipolarRing h.toIsDeltaQuasipolarRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not uniquely clean. -/
theorem not_isUniqueCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsUniqueCleanRing (Matrix n n R) :=
  fun h ↦ not_isJQuasipolarRing h.isJQuasipolarRing

/-- For `[Nontrivial n]` and `[Nontrivial R]`, `Matrix n n R` is not uniquely $\Delta$-clean. -/
theorem not_isUniquelyDeltaCleanRing {n R : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
    [Ring R] [Nontrivial R] : ¬ Ring.IsUniquelyDeltaCleanRing (Matrix n n R) :=
  fun h ↦ not_isUniqueCleanRing h.toIsUniqueCleanRing

/-- Sharpness of `[Nontrivial R]`: when `[Subsingleton R]`, `Matrix n n R` is
$\Delta$-quasipolar. -/
theorem isDeltaQuasipolarRing_of_subsingleton {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    [Subsingleton R] : Ring.IsDeltaQuasipolarRing (Matrix n n R) :=
  Ring.isDeltaQuasipolarRing_of_subsingleton
end NonDeltaClean

/-! ### 7. Sharpness Witness `upperTriangularSubring (Fin 2) (ZMod 2)` -/
section UpperTriangularFinTwoZModTwo

/-- An element `A` of `upperTriangularSubring (Fin 2) (ZMod 2)` is a unit iff both main diagonal
entries equal `1`. -/
theorem isUnit_upperTriangularSubring_fin_two_zmod_two_iff
    {A : upperTriangularSubring (Fin 2) (ZMod 2)} :
    IsUnit A ↔ A.val 0 0 = 1 ∧ A.val 1 1 = 1 := by
  refine ⟨fun hA ↦ ?_, fun ⟨h00, h11⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hA
    let U : Matrix (Fin 2) (Fin 2) (ZMod 2) := (u : upperTriangularSubring (Fin 2) (ZMod 2)).val
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := (↑u⁻¹ : upperTriangularSubring (Fin 2) (ZMod 2)).val
    have hU : U.IsUpperTriangular := mem_upperTriangularSubring.mp u.val.property
    have hB : B.IsUpperTriangular := mem_upperTriangularSubring.mp u⁻¹.val.property
    have hmul : U * B = 1 := congrArg Subtype.val u.mul_inv
    have h0 : U 0 0 * B 0 0 = 1 := by
      simpa only [one_apply_eq] using
        (mul_apply_diag_of_isUpperTriangular hU hB 0).symm.trans (congrFun (congrFun hmul 0) 0)
    have h1 : U 1 1 * B 1 1 = 1 := by
      simpa only [one_apply_eq] using
        (mul_apply_diag_of_isUpperTriangular hU hB 1).symm.trans (congrFun (congrFun hmul 1) 1)
    have hunit1 : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
    exact ⟨hunit1 _ _ h0, hunit1 _ _ h1⟩
  · have h10 : A.val 1 0 = 0 :=
      (mem_upperTriangularSubring.mp A.property) (by decide : (0 : Fin 2) < 1)
    have hAA : A * A = 1 := by
      ext i j
      change (A.val * A.val) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, CharTwo.add_self_eq_zero]
    exact isUnit_iff_exists.mpr ⟨A, hAA, hAA⟩

/-- An element `A` of `upperTriangularSubring (Fin 2) (ZMod 2)` belongs to `Ring.jacobson` iff both
main diagonal entries vanish (`A ∈ strictUpperIdeal2 (ZMod 2)`). -/
theorem mem_jacobson_upperTriangularSubring_fin_two_zmod_two_iff
    {A : upperTriangularSubring (Fin 2) (ZMod 2)} :
    A ∈ Ring.jacobson (upperTriangularSubring (Fin 2) (ZMod 2)) ↔
      A.val 0 0 = 0 ∧ A.val 1 1 = 0 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11⟩ B ↦ ?_⟩
  · have h1A : IsUnit (1 + A) := by simpa only [one_mul] using h 1
    obtain ⟨h0, h1⟩ := isUnit_upperTriangularSubring_fin_two_zmod_two_iff.mp h1A
    change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + A.val) 0 0 = 1 at h0
    change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + A.val) 1 1 = 1 at h1
    simp only [Matrix.add_apply, one_apply_eq] at h0 h1
    exact ⟨add_left_cancel (h0.trans (add_zero 1).symm),
      add_left_cancel (h1.trans (add_zero 1).symm)⟩
  · have hA : A.val.IsUpperTriangular := mem_upperTriangularSubring.mp A.property
    have hB : B.val.IsUpperTriangular := mem_upperTriangularSubring.mp B.property
    refine isUnit_upperTriangularSubring_fin_two_zmod_two_iff.mpr ⟨?_, ?_⟩
    · change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + B.val * A.val) 0 0 = 1
      rw [Matrix.add_apply, one_apply_eq, mul_apply_diag_of_isUpperTriangular hB hA 0, h00,
        mul_zero, add_zero]
    · change ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) + B.val * A.val) 1 1 = 1
      rw [Matrix.add_apply, one_apply_eq, mul_apply_diag_of_isUpperTriangular hB hA 1, h11,
        mul_zero, add_zero]

private lemma isIdempotentElem_upperTriangular_of_diag_ne
    {A : upperTriangularSubring (Fin 2) (ZMod 2)}
    (hd : (A.val 0 0 = 1 ∧ A.val 1 1 = 0) ∨ (A.val 0 0 = 0 ∧ A.val 1 1 = 1)) :
    IsIdempotentElem A := by
  have h10 : A.val 1 0 = 0 :=
      (mem_upperTriangularSubring.mp A.property) (by decide : (0 : Fin 2) < 1)
  refine Subtype.ext ?_
  ext i j
  change (A.val * A.val) i j = A.val i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hd with ⟨h00, h11⟩ | ⟨h00, h11⟩ <;>
    (fin_cases i <;> fin_cases j <;> simp [h00, h11, h10])

/-- **Triangular matrix sharpness witness**: `upperTriangularSubring (Fin 2) (ZMod 2)` is
$J$-quasipolar (hence quasipolar, $\Delta$-quasipolar, strongly $J$-clean, and strongly
$\Delta$-clean). -/
instance instIsJQuasipolarRingUpperTriangularFinTwoZModTwo :
    Ring.IsJQuasipolarRing (upperTriangularSubring (Fin 2) (ZMod 2)) := by
  refine Ring.isJQuasipolarRing_iff.mpr fun A ↦ ?_
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hAA0 : A + A = 0 := by ext i j; exact CharTwo.add_self_eq_zero (A.val i j)
  rcases h01 (A.val 0 0) with h00 | h00 <;> rcases h01 (A.val 1 1) with h11 | h11
  · refine Ring.isJQuasipolarElem_iff.mpr ⟨0, Ring.isJSpectralIdempotent_iff.mpr
      ⟨IsIdempotentElem.zero, (Ring.doubleCommutant A).zero_mem, ?_⟩⟩
    rw [add_zero, mem_jacobson_upperTriangularSubring_fin_two_zmod_two_iff]; exact ⟨h00, h11⟩
  · exact Ring.isJQuasipolarElem_iff.mpr ⟨A, Ring.isJSpectralIdempotent_iff.mpr
      ⟨isIdempotentElem_upperTriangular_of_diag_ne (Or.inr ⟨h00, h11⟩),
        Ring.self_mem_doubleCommutant A, hAA0 ▸ (Ring.jacobson _).zero_mem⟩⟩
  · exact Ring.isJQuasipolarElem_iff.mpr ⟨A, Ring.isJSpectralIdempotent_iff.mpr
      ⟨isIdempotentElem_upperTriangular_of_diag_ne (Or.inl ⟨h00, h11⟩),
        Ring.self_mem_doubleCommutant A, hAA0 ▸ (Ring.jacobson _).zero_mem⟩⟩
  · refine Ring.isJQuasipolarElem_iff.mpr ⟨1, Ring.isJSpectralIdempotent_iff.mpr
      ⟨IsIdempotentElem.one, (Ring.doubleCommutant A).one_mem, ?_⟩⟩
    rw [mem_jacobson_upperTriangularSubring_fin_two_zmod_two_iff]
    refine ⟨?_, ?_⟩
    · change (A.val + (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 0 0 = 0
      rw [Matrix.add_apply, h00, one_apply_eq]; decide
    · change (A.val + (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 1 = 0
      rw [Matrix.add_apply, h11, one_apply_eq]; decide

/-- `upperTriangularSubring (Fin 2) (ZMod 2)` has equal $\Delta$-radical and Jacobson radical. -/
theorem deltaRadical_upperTriangularSubring_fin_two_zmod_two :
    Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) =
      Ideal.asNonUnitalSubring (Ring.jacobson (upperTriangularSubring (Fin 2) (ZMod 2))) :=
  Ring.deltaRadical_eq_jacobson_of_isDeltaCleanRing _

/-- Membership in `Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2))` holds iff both main
diagonal entries vanish. -/
theorem mem_deltaRadical_upperTriangularSubring_fin_two_zmod_two_iff
    {A : upperTriangularSubring (Fin 2) (ZMod 2)} :
    A ∈ Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) ↔
      A.val 0 0 = 0 ∧ A.val 1 1 = 0 := by
  rw [deltaRadical_upperTriangularSubring_fin_two_zmod_two, Ideal.mem_asNonUnitalSubring,
    mem_jacobson_upperTriangularSubring_fin_two_zmod_two_iff]

/-- `upperTriangularSubring (Fin 2) (ZMod 2)` is not abelian (`¬ Ring.IsIdempotentCentral`). -/
theorem not_isIdempotentCentral_upperTriangularSubring_fin_two_zmod_two :
    ¬ Ring.IsIdempotentCentral (upperTriangularSubring (Fin 2) (ZMod 2)) := by
  intro hab
  let E₀₀ : upperTriangularSubring (Fin 2) (ZMod 2) :=
    ⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : upperTriangularSubring (Fin 2) (ZMod 2) :=
    ⟨single 0 1 1, single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hE₀₀ : IsIdempotentElem E₀₀ := Subtype.ext <| by
    change single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) * single 0 0 1 = single 0 0 1
    rw [single_mul_single_same, mul_one]
  have hcomm : E₀₀.val * E₀₁.val = E₀₁.val * E₀₀.val := congrArg Subtype.val
    (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem _ _ hab E₀₀ hE₀₀ E₀₁).eq
  have h01 := congrFun (congrFun hcomm 0) 1
  dsimp only [E₀₀, E₀₁] at h01
  rw [single_mul_single_same, one_mul, single_apply_same,
    single_mul_single_of_ne (h := (by decide : (1 : Fin 2) ≠ 0)), Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- `upperTriangularSubring (Fin 2) (ZMod 2)` is not uniquely clean. -/
theorem not_isUniqueCleanRing_upperTriangularSubring_fin_two_zmod_two :
    ¬ Ring.IsUniqueCleanRing (upperTriangularSubring (Fin 2) (ZMod 2)) :=
  fun h ↦ not_isIdempotentCentral_upperTriangularSubring_fin_two_zmod_two h.isIdempotentCentral

/-- `upperTriangularSubring (Fin 2) (ZMod 2)` is not uniquely $\Delta$-clean. -/
theorem not_isUniquelyDeltaCleanRing_upperTriangularSubring_fin_two_zmod_two :
    ¬ Ring.IsUniquelyDeltaCleanRing (upperTriangularSubring (Fin 2) (ZMod 2)) :=
  fun h ↦ not_isUniqueCleanRing_upperTriangularSubring_fin_two_zmod_two h.toIsUniqueCleanRing

/-- Explicit non-uniqueness of $\Delta$-clean decompositions in
`upperTriangularSubring (Fin 2) (ZMod 2)`: `A = E₀₀ + E₀₁` has two distinct $\Delta$-clean
idempotents `A` and `E₀₀`, while `A` is its unique $\Delta$-spectral idempotent. -/
theorem exists_ne_deltaClean_decomp_upperTriangularSubring_fin_two_zmod_two :
    let E₀₀ : upperTriangularSubring (Fin 2) (ZMod 2) :=
      ⟨single 0 0 1, single_mem_upperTriangularSubring le_rfl 1⟩
    let A : upperTriangularSubring (Fin 2) (ZMod 2) :=
      ⟨single 0 0 1 + single 0 1 1,
        (upperTriangularSubring (Fin 2) (ZMod 2)).add_mem
          (single_mem_upperTriangularSubring le_rfl 1)
          (single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1)⟩
    IsIdempotentElem A ∧
      A - A ∈ Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      IsIdempotentElem E₀₀ ∧
      A - E₀₀ ∈ Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) ∧
      A ≠ E₀₀ ∧
      ¬ Ring.IsUniquelyDeltaCleanElem A ∧
      Ring.IsDeltaSpectralIdempotent A A ∧
      ¬ Ring.IsDeltaSpectralIdempotent A E₀₀ := by
  intro E₀₀ A
  have hA00 : A.val 0 0 = 1 := by
    change (single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) +
      single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)) 0 0 = 1
    simp
  have hA11 : A.val 1 1 = 0 := by
    change (single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) +
      single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)) 1 1 = 0
    simp
  have hA_idem : IsIdempotentElem A :=
    isIdempotentElem_upperTriangular_of_diag_ne (Or.inl ⟨hA00, hA11⟩)
  have hE_idem : IsIdempotentElem E₀₀ := Subtype.ext <| by
    change single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) * single 0 0 1 = single 0 0 1
    rw [single_mul_single_same, mul_one]
  have hAA_mem : A - A ∈ Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) := by
    rw [sub_self]; exact (Ring.deltaRadical _).zero_mem
  have hAE_mem : A - E₀₀ ∈ Ring.deltaRadical (upperTriangularSubring (Fin 2) (ZMod 2)) := by
    rw [mem_deltaRadical_upperTriangularSubring_fin_two_zmod_two_iff]
    refine ⟨?_, ?_⟩
    · change (A.val - E₀₀.val) 0 0 = 0
      rw [Matrix.sub_apply, hA00]; dsimp only [E₀₀]; rw [single_apply_same, sub_self]
    · change (A.val - E₀₀.val) 1 1 = 0
      rw [Matrix.sub_apply, hA11]; dsimp only [E₀₀]; simp
  have hne : A ≠ E₀₀ := fun h ↦ by
    have h01 : A.val 0 1 = E₀₀.val 0 1 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    dsimp only [A, E₀₀] at h01
    simp at h01
  have hnot_uniq : ¬ Ring.IsUniquelyDeltaCleanElem A := fun hu ↦
    hne ((Ring.isUniquelyDeltaCleanElem_iff.mp hu).unique ⟨hA_idem, hAA_mem⟩ ⟨hE_idem, hAE_mem⟩)
  have hAA0 : A + A = 0 := by ext i j; exact CharTwo.add_self_eq_zero (A.val i j)
  have hspec_A : Ring.IsDeltaSpectralIdempotent A A :=
    Ring.isDeltaSpectralIdempotent_iff.mpr
      ⟨hA_idem, Ring.self_mem_doubleCommutant A, hAA0 ▸ (Ring.deltaRadical _).zero_mem⟩
  exact ⟨hA_idem, hAA_mem, hE_idem, hAE_mem, hne, hnot_uniq, hspec_A,
    fun hspec ↦ hne (hspec_A.eq hspec)⟩
end UpperTriangularFinTwoZModTwo
end Matrix

end PaperLib

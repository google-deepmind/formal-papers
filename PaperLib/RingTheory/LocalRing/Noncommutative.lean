module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.LocalRing.Residue

import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.LinearCombination

/-!
# Noncommutative Local Rings, Residue Division Rings, and Local Centers

This module develops the noncommutative theory of associative unital local rings, local ring
homomorphisms, functorial residue division rings, and local centers on Mathlib's `IsLocalRing`,
`Ring.jacobson`, `TwoSidedIdeal`, `IsLocalHom`, `Subring.center`, and `TauCeti.IsSemiperfectRing`:

1. **Seven-way characterization and unique maximal ideals**: over an arbitrary associative ring `R`,
   locality (`IsLocalRing R`) is equivalent to additive closure of `nonunits R` under
   `Nontrivial R`, coincidence `(Ring.jacobson R : Set R) = nonunits R` under `Nontrivial R`,
   division-ring invertibility of every nonzero class in a nontrivial radical quotient
   `R ⧸ Ring.jacobson R`, existence of a unique maximal proper left ideal, existence of a unique
   maximal proper right ideal, and idempotent rigidity (`e = 0 ∨ e = 1`) on a nontrivial
   semiperfect ring (`IsLocalRing.noncomm_tfae`). When `R` is local, `Ring.jacobson R` is
   simultaneously the unique maximal proper left ideal, `Ring.jacobson Rᵐᵒᵖ` is the unique maximal
   proper right ideal, and `(Ring.jacobson R).toTwoSided` is the unique maximal proper two-sided
   ideal.
2. **Noncommutative local homomorphisms and residue functoriality**: for associative local rings
   `R` and `S`, unit reflection (`IsLocalHom f`) is equivalent to `f '' J(R) ⊆ J(S)`,
   `J(R) ≤ J(S).comap f`, and `J(S).comap f = J(R)` (`IsLocalRing.noncomm_local_hom_tfae`). Every
   surjective ring homomorphism from an associative local ring onto a nontrivial associative ring
   is automatically a local homomorphism (`IsLocalHom.of_surjective_ring`). Descending local
   homomorphisms modulo Jacobson radicals yields injective division-ring homomorphisms
   `IsLocalRing.QuotientJacobson.map` and ring equivalences
   `IsLocalRing.QuotientJacobson.mapEquiv`.
3. **Locality of the center**: for any associative local ring `R`, the center inclusion
   `(Subring.center R).subtype` reflects units (`Subring.instIsLocalHomCenterSubtype`), making
   `Subring.center R` a commutative local ring (`Subring.instIsLocalRingCenter`) with maximal ideal
   `IsLocalRing.maximalIdeal (Subring.center R) =
     (Ring.jacobson R).comap (Subring.center R).subtype`
   and canonical injective field embedding
   `IsLocalRing.centerResidueToQuotientCenter :
     IsLocalRing.ResidueField (Subring.center R) →+* Subring.center (R ⧸ Ring.jacobson R)`.
4. **Domain-authentic separation witnesses**: Hamilton's real quaternions `Quaternion ℝ` form a
   nontrivial genuinely noncommutative local ring whose center is isomorphic to `ℝ`; `2 × 2`
   rational matrices `Matrix (Fin 2) (Fin 2) ℚ` form a nontrivial semiperfect ring with zero
   Jacobson radical that fails locality via a nontrivial idempotent; and the zero ring `PUnit`
   witnesses the necessity of `Nontrivial R` in the semiperfect idempotent criterion.

## Main declarations

* `DivisionSemiring.instIsLocalRing`: every division semiring (hence every division ring) is a
  local ring.
* `IsLocalRing.of_isLocalRing_quotient_jacobson`, `IsLocalRing.of_divisionRing_quotient_jacobson`,
  `IsLocalRing.of_ringEquiv_divisionRing_quotient_jacobson`, `IsLocalRing.instIsSemiperfectRing`,
  `IsLocalRing.coe_jacobson_eq_nonunits`, `IsLocalRing.instIsMaximalJacobson`,
  `IsLocalRing.le_jacobson_of_ne_top`, `IsLocalRing.isMaximal_leftIdeal_iff_eq_jacobson`,
  `IsLocalRing.isMaximal_rightIdeal_iff_eq_jacobson`,
  `IsLocalRing.existsUnique_isMaximal_leftIdeal`, `IsLocalRing.existsUnique_isMaximal_rightIdeal`,
  `IsLocalRing.isCoatom_jacobson_toTwoSided`, `IsLocalRing.isCoatom_twoSidedIdeal_iff`,
  `IsLocalRing.isLocalRing_iff_existsUnique_isMaximal_leftIdeal`,
  `IsLocalRing.isLocalRing_iff_existsUnique_isMaximal_rightIdeal`,
  `IsLocalRing.isLocalRing_iff_isSemiperfectRing_and_idempotent`,
  `IsLocalRing.noncomm_tfae`: seven-way characterization of noncommutative local rings and
  simultaneous uniqueness of maximal left, right, and two-sided ideals.
* `IsLocalRing.noncomm_local_hom_tfae`, `IsLocalRing.isLocalHom_iff_image_jacobson_subset`,
  `IsLocalRing.isLocalHom_iff_jacobson_le_comap`, `IsLocalRing.isLocalHom_iff_comap_jacobson_eq`,
  `IsLocalRing.comap_jacobson_eq_of_isLocalHom`, `IsLocalRing.jacobson_le_comap_of_isLocalHom`,
  `IsLocalRing.image_jacobson_subset_of_isLocalHom`, `IsLocalHom.of_surjective_ring`,
  `IsLocalRing.QuotientJacobson.map`, `IsLocalRing.QuotientJacobson.mapEquiv`: noncommutative local
  homomorphisms, automatic locality of surjections, and functoriality of `R ⧸ Ring.jacobson R`.
* `Subring.instIsLocalHomCenterSubtype`, `Subring.instIsLocalRingCenter`,
  `Subring.maximalIdeal_center_eq_comap_jacobson`, `Subring.mem_maximalIdeal_center_iff`,
  `IsLocalRing.centerToQuotientCenter`, `IsLocalRing.centerResidueToQuotientCenter`: locality of
  `Subring.center R`, contraction formula for `𝔪_{Z(R)}`, and injective residue field map into
  `Z(R ⧸ Ring.jacobson R)`.
* `Quaternion.mem_center_iff_eq_re`, `Quaternion.centerRingEquiv`,
  `Quaternion.isLocalRing_real`, `Quaternion.exists_mul_ne_mul_real`,
  `Quaternion.isLocalRing_center_real`, `Quaternion.nonempty_center_real_ringEquiv`,
  `IsLocalRing.matrix_fin_two_rat_semiperfect_not_isLocalRing`,
  `IsLocalRing.punit_semiperfect_idempotent_not_isLocalRing`: nontrivial noncommutative and
  semiperfect separation witnesses.
-/

@[expose] public section

universe u v w

/-! ### Division semirings as local rings -/

namespace DivisionSemiring

/-- Every division semiring (and in particular every division ring) is a local ring: if `a + b = 1`,
either `a = 0` so `b = 1` is a unit, or `a ≠ 0` so `a` is a two-sided unit. -/
instance (priority := 100) instIsLocalRing (D : Type u) [DivisionSemiring D] :
    IsLocalRing D where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    by_cases ha : a = 0
    · exact Or.inr (by rw [ha, zero_add] at hab; exact hab ▸ isUnit_one)
    · exact Or.inl (IsUnit.mk0 a ha)

end DivisionSemiring

namespace IsLocalRing

/-! ### Seven-way characterization and unique maximal ideals -/

section NoncommCharacterization

variable {R : Type u} [Ring R]

private lemma isUnit_quotient_jacobson_of_existsUnique_isMaximal
    (h : ∃! I : Ideal R, I.IsMaximal) :
    Nontrivial (R ⧸ Ring.jacobson R) ∧ ∀ q : R ⧸ Ring.jacobson R, q ≠ 0 → IsUnit q := by
  obtain ⟨M, hM, huniq⟩ := h
  have hJM : Ring.jacobson R = M := by
    rw [← Ideal.jacobson_bot]
    refine le_antisymm (sInf_le ⟨bot_le, hM⟩) (le_sInf fun J hJ ↦ ?_)
    rw [huniq J hJ.2]
  have hJmax : (Ring.jacobson R).IsMaximal := hJM ▸ hM
  have hnt : Nontrivial (R ⧸ Ring.jacobson R) := Ideal.Quotient.nontrivial_iff.mpr hJmax.ne_top
  have hleft : ∀ q : R ⧸ Ring.jacobson R, q ≠ 0 → ∃ u, u * q = 1 := by
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have ha : a ∉ Ring.jacobson R := fun ha ↦ hq (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have h1 : (1 : R) ∈ Ring.jacobson R ⊔ Submodule.span R {a} :=
      (Ideal.isMaximal_iff.mp hJmax).2 _ a le_sup_left ha
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
    obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨Ideal.Quotient.mk (Ring.jacobson R) r, ?_⟩
    have hm0 : Ideal.Quotient.mk (Ring.jacobson R) m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    simpa [hm0] using congrArg (Ideal.Quotient.mk (Ring.jacobson R)) hmz
  refine ⟨hnt, fun q hq ↦ ?_⟩
  obtain ⟨u, huq⟩ := hleft q hq
  have hu0 : u ≠ 0 := fun hu0 ↦
    one_ne_zero (α := R ⧸ Ring.jacobson R) (by simpa [hu0] using huq.symm)
  obtain ⟨v, hvu⟩ := hleft u hu0
  have hvq : v = q := by
    calc v = v * (u * q) := by rw [huq, mul_one]
      _ = (v * u) * q := (mul_assoc v u q).symm
      _ = q := by rw [hvu, one_mul]
  exact ⟨⟨q, u, hvq ▸ hvu, huq⟩, rfl⟩

private lemma isUnit_quotient_jacobson_of_semiperfect_idempotent [Nontrivial R]
    [TauCeti.IsSemiperfectRing R] (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Nontrivial (R ⧸ Ring.jacobson R) ∧ ∀ q : R ⧸ Ring.jacobson R, q ≠ 0 → IsUnit q := by
  let D := R ⧸ Ring.jacobson R
  have hidemD : ∀ e : D, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq e he
    rcases hidem f hf with rfl | rfl <;> simp
  refine ⟨inferInstance, fun d hd ↦ ?_⟩
  let I : Submodule D D := Submodule.span D {d}
  obtain ⟨K, hIK⟩ := exists_isCompl I
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Submodule.mem_sup.mp (hIK.sup_eq_top ▸ Submodule.mem_top : (1 : D) ∈ I ⊔ K)
  have hzx : ∀ z ∈ I, z * x = z := by
    intro z hz
    have hmemI : z - z * x ∈ I := sub_mem hz (I.smul_mem z hx)
    have hmemK : z - z * x ∈ K := by
      have hzy : z - z * x = z • y := by
        calc z - z * x = z * (1 - x) := (mul_one_sub z x).symm
          _ = z • y := by rw [← hxy, add_sub_cancel_left]; rfl
      exact hzy ▸ K.smul_mem z hy
    have hbot : z - z * x ∈ (⊥ : Submodule D D) := hIK.inf_eq_bot ▸ ⟨hmemI, hmemK⟩
    exact (sub_eq_zero.mp ((Submodule.mem_bot D (x := z - z * x)).mp hbot)).symm
  have hx1 : x = 1 := (hidemD x (hzx x hx)).resolve_left fun hx0 ↦
    hd (by simpa [hx0] using (hzx d (Submodule.mem_span_singleton_self d)).symm)
  obtain ⟨u, hud⟩ := Submodule.mem_span_singleton.mp (hx1 ▸ hx : (1 : D) ∈ I)
  change u * d = 1 at hud
  have hdu_idem : IsIdempotentElem (d * u) := by
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc u d u, hud, one_mul]
  have hdu : d * u = 1 := (hidemD (d * u) hdu_idem).resolve_left fun h0 ↦ by
    have hu0 : u = 0 := by
      calc u = (u * d) * u := by rw [hud, one_mul]
        _ = u * (d * u) := mul_assoc u d u
        _ = 0 := by rw [h0, mul_zero]
    exact one_ne_zero (α := D) (by simpa [hu0] using hud.symm)
  exact ⟨⟨d, u, hdu, hud⟩, rfl⟩

/-- An associative ring is local as soon as its radical quotient `R ⧸ Ring.jacobson R` is local,
since units lift along the canonical projection `R →+* R ⧸ Ring.jacobson R`. -/
theorem of_isLocalRing_quotient_jacobson [IsLocalRing (R ⧸ Ring.jacobson R)] : IsLocalRing R :=
  (Ideal.Quotient.mk (Ring.jacobson R)).domain_isLocalRing

/-- An associative ring whose Jacobson radical quotient `R ⧸ Ring.jacobson R` is nontrivial and
has every nonzero residue class invertible (i.e. is a division ring for its quotient ring
structure) is a local ring. -/
theorem of_divisionRing_quotient_jacobson [Nontrivial (R ⧸ Ring.jacobson R)]
    (hu : ∀ q : R ⧸ Ring.jacobson R, q ≠ 0 → IsUnit q) : IsLocalRing R := by
  let d : DivisionRing (R ⧸ Ring.jacobson R) :=
    DivisionRing.ofIsUnitOrEqZero fun q ↦ or_iff_not_imp_right.mpr (hu q)
  have : IsLocalRing (R ⧸ Ring.jacobson R) :=
    @DivisionSemiring.instIsLocalRing (R ⧸ Ring.jacobson R) d.toDivisionSemiring
  exact of_isLocalRing_quotient_jacobson

/-- An associative ring whose Jacobson radical quotient `R ⧸ Ring.jacobson R` is ring-isomorphic
to a division ring `D` is a local ring. -/
theorem of_ringEquiv_divisionRing_quotient_jacobson {D : Type v} [DivisionRing D]
    (e : (R ⧸ Ring.jacobson R) ≃+* D) : IsLocalRing R := by
  have : IsLocalRing (R ⧸ Ring.jacobson R) := e.symm.isLocalRing
  exact of_isLocalRing_quotient_jacobson

/-- Every associative local ring is semiperfect: its radical quotient `R ⧸ Ring.jacobson R` is a
division ring (hence semisimple), and every idempotent of a division ring is `0` or `1` and
therefore lifts to `0` or `1` in `R`. -/
instance instIsSemiperfectRing [IsLocalRing R] : TauCeti.IsSemiperfectRing R where
  isSemisimpleRing := inferInstance
  exists_isIdempotentElem_eq e he := by
    rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
    · exact ⟨0, IsIdempotentElem.zero, map_zero _⟩
    · exact ⟨1, IsIdempotentElem.one, map_one _⟩

variable (R) in
/-- In an associative local ring `R`, the Jacobson radical `Ring.jacobson R` coincides as a subset
of `R` with the set `nonunits R` of non-invertible elements. -/
theorem coe_jacobson_eq_nonunits [IsLocalRing R] : (Ring.jacobson R : Set R) = nonunits R :=
  Set.ext fun _ ↦ TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit

/-- Every proper left ideal `I ≠ ⊤` of an associative local ring `R` is contained in
`Ring.jacobson R`. -/
theorem le_jacobson_of_ne_top [IsLocalRing R] {I : Ideal R} (hI : I ≠ ⊤) :
    I ≤ Ring.jacobson R := fun _ hx ↦
  TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu ↦ hI (I.eq_top_of_isUnit_mem hx hu)

/-- In an associative local ring `R`, `Ring.jacobson R` is a maximal proper left ideal. -/
instance instIsMaximalJacobson [IsLocalRing R] : (Ring.jacobson R).IsMaximal :=
  ⟨⟨(Ring.jacobson_lt_top R).ne, fun _ hJI ↦
    by_contra fun hIt ↦ hJI.not_ge (le_jacobson_of_ne_top hIt)⟩⟩

/-- In an associative local ring `R`, a left ideal `I` is maximal if and only if
`I = Ring.jacobson R`. -/
theorem isMaximal_leftIdeal_iff_eq_jacobson [IsLocalRing R] {I : Ideal R} :
    I.IsMaximal ↔ I = Ring.jacobson R :=
  ⟨fun hI ↦ hI.eq_of_le (Ring.jacobson_lt_top R).ne (le_jacobson_of_ne_top hI.ne_top),
    fun h ↦ h ▸ inferInstance⟩

variable (R) in
/-- Every associative local ring possesses a unique maximal proper left ideal, namely
`Ring.jacobson R`. -/
theorem existsUnique_isMaximal_leftIdeal [IsLocalRing R] :
    ∃! I : Ideal R, I.IsMaximal :=
  ⟨Ring.jacobson R, inferInstance, fun _ hI ↦ isMaximal_leftIdeal_iff_eq_jacobson.mp hI⟩

/-- In an associative local ring `R`, a right ideal (modeled as `I : Ideal Rᵐᵒᵖ`) is maximal if and
only if `I = Ring.jacobson Rᵐᵒᵖ`. -/
theorem isMaximal_rightIdeal_iff_eq_jacobson [IsLocalRing R] {I : Ideal Rᵐᵒᵖ} :
    I.IsMaximal ↔ I = Ring.jacobson Rᵐᵒᵖ :=
  isMaximal_leftIdeal_iff_eq_jacobson

variable (R) in
/-- Every associative local ring possesses a unique maximal proper right ideal, namely
`Ring.jacobson Rᵐᵒᵖ`. -/
theorem existsUnique_isMaximal_rightIdeal [IsLocalRing R] :
    ∃! I : Ideal Rᵐᵒᵖ, I.IsMaximal :=
  existsUnique_isMaximal_leftIdeal Rᵐᵒᵖ

private lemma le_jacobson_toTwoSided_of_ne_top [IsLocalRing R] {K : TwoSidedIdeal R}
    (hKt : K ≠ ⊤) : K ≤ (Ring.jacobson R).toTwoSided := by
  intro x hx
  rw [Ideal.mem_toTwoSided]
  refine le_jacobson_of_ne_top (I := K.asIdeal) (fun htop ↦ hKt ?_)
    (TwoSidedIdeal.mem_asIdeal.mpr hx)
  ext r
  simp [← TwoSidedIdeal.mem_asIdeal, htop]

variable (R) in
/-- In an associative local ring `R`, `(Ring.jacobson R).toTwoSided` is a maximal proper two-sided
ideal (`IsCoatom` in `TwoSidedIdeal R`). -/
theorem isCoatom_jacobson_toTwoSided [IsLocalRing R] :
    IsCoatom (Ring.jacobson R).toTwoSided := by
  refine ⟨fun htop ↦ ?_, fun K hJK ↦
    by_contra fun hKt ↦ hJK.not_ge (le_jacobson_toTwoSided_of_ne_top hKt)⟩
  have h1 : (1 : R) ∈ (Ring.jacobson R).toTwoSided := htop ▸ TwoSidedIdeal.mem_top R
  exact (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp (Ideal.mem_toTwoSided.mp h1))
    isUnit_one

/-- In an associative local ring `R`, a two-sided ideal `J : TwoSidedIdeal R` is a maximal proper
two-sided ideal (`IsCoatom J`) if and only if `J = (Ring.jacobson R).toTwoSided`. -/
theorem isCoatom_twoSidedIdeal_iff [IsLocalRing R] {J : TwoSidedIdeal R} :
    IsCoatom J ↔ J = (Ring.jacobson R).toTwoSided := by
  have hco := isCoatom_jacobson_toTwoSided R
  exact ⟨fun hJ ↦ ((hJ.le_iff.mp (le_jacobson_toTwoSided_of_ne_top hJ.1)).resolve_left hco.1).symm,
    fun h ↦ h ▸ hco⟩

variable (R) in
/-- Seven-way characterization of noncommutative local rings: for an associative unital ring `R`,
the following conditions are equivalent:
1. `IsLocalRing R`;
2. `Nontrivial R` and nonunits of `R` are closed under addition;
3. `Nontrivial R` and `(Ring.jacobson R : Set R) = nonunits R`;
4. `R ⧸ Ring.jacobson R` is nontrivial and every nonzero class in `R ⧸ Ring.jacobson R` is a unit;
5. `R` has a unique maximal proper left ideal (`∃! I : Ideal R, I.IsMaximal`);
6. `R` has a unique maximal proper right ideal (`∃! I : Ideal Rᵐᵒᵖ, I.IsMaximal`);
7. `Nontrivial R`, `TauCeti.IsSemiperfectRing R`, and every idempotent in `R` is `0` or `1`. -/
theorem noncomm_tfae :
    List.TFAE
      [IsLocalRing R,
        Nontrivial R ∧ ∀ ⦃a b : R⦄, ¬ IsUnit a → ¬ IsUnit b → ¬ IsUnit (a + b),
        Nontrivial R ∧ (Ring.jacobson R : Set R) = nonunits R,
        Nontrivial (R ⧸ Ring.jacobson R) ∧ ∀ q : R ⧸ Ring.jacobson R, q ≠ 0 → IsUnit q,
        ∃! I : Ideal R, I.IsMaximal,
        ∃! I : Ideal Rᵐᵒᵖ, I.IsMaximal,
        Nontrivial R ∧ TauCeti.IsSemiperfectRing R ∧
          ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.toNontrivial, fun _ _ ha hb ↦ nonunits_add ha hb⟩
  tfae_have 2 → 1 := fun ⟨hnt, hadd⟩ ↦ @of_nonunits_add R _ hnt fun a b ha hb ↦ hadd ha hb
  tfae_have 1 → 3 := fun h ↦ ⟨h.toNontrivial, coe_jacobson_eq_nonunits R⟩
  tfae_have 3 → 4 := fun ⟨hnt, hjac⟩ ↦ by
    refine ⟨TauCeti.Ring.instNontrivialQuotientJacobson R, fun q hq ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx : x ∉ (Ring.jacobson R : Set R) :=
      fun hx ↦ hq (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    rw [hjac, mem_nonunits_iff, not_not] at hx
    exact hx.map _
  tfae_have 4 → 1 := fun ⟨_, hu⟩ ↦ of_divisionRing_quotient_jacobson hu
  tfae_have 1 → 5 := fun _ ↦ existsUnique_isMaximal_leftIdeal R
  tfae_have 5 → 4 := isUnit_quotient_jacobson_of_existsUnique_isMaximal
  tfae_have 1 → 6 := fun _ ↦ existsUnique_isMaximal_rightIdeal R
  tfae_have 6 → 1 := fun h6 ↦ by
    obtain ⟨_, hu⟩ := isUnit_quotient_jacobson_of_existsUnique_isMaximal (R := Rᵐᵒᵖ) h6
    have hlocOp : IsLocalRing Rᵐᵒᵖ := of_divisionRing_quotient_jacobson hu
    exact (RingEquiv.opOp R).symm.isLocalRing
  tfae_have 1 → 7 := fun h ↦
    ⟨h.toNontrivial, inferInstance, fun _ he ↦ he.eq_zero_or_eq_one_of_isLocalRing⟩
  tfae_have 7 → 4 := fun ⟨_, _, hidem⟩ ↦
    isUnit_quotient_jacobson_of_semiperfect_idempotent hidem
  tfae_finish

/-- An associative ring `R` is local if and only if it possesses a unique maximal proper left
ideal. -/
theorem isLocalRing_iff_existsUnique_isMaximal_leftIdeal :
    IsLocalRing R ↔ ∃! I : Ideal R, I.IsMaximal :=
  (noncomm_tfae R).out 1 5

/-- An associative ring `R` is local if and only if it possesses a unique maximal proper right
ideal. -/
theorem isLocalRing_iff_existsUnique_isMaximal_rightIdeal :
    IsLocalRing R ↔ ∃! I : Ideal Rᵐᵒᵖ, I.IsMaximal :=
  (noncomm_tfae R).out 1 6

/-- An associative ring `R` is local if and only if `R` is nontrivial, semiperfect, and has only
the trivial idempotents `0` and `1`. -/
theorem isLocalRing_iff_isSemiperfectRing_and_idempotent :
    IsLocalRing R ↔
      Nontrivial R ∧ TauCeti.IsSemiperfectRing R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (noncomm_tfae R).out 1 7

end NoncommCharacterization

/-! ### Noncommutative local homomorphisms and functoriality of residue division rings -/

section NoncommLocalHom

variable {R : Type u} {S : Type v} {U : Type w}
  [Ring R] [IsLocalRing R] [Ring S] [IsLocalRing S] [Ring U] [IsLocalRing U]

/-- Four-way characterization of local homomorphisms between associative local rings: for a unital
ring homomorphism `f : R →+* S`, unit reflection (`IsLocalHom f`) is equivalent to
`f '' J(R) ⊆ J(S)`, `J(R) ≤ J(S).comap f`, and `J(S).comap f = J(R)`. -/
theorem noncomm_local_hom_tfae (f : R →+* S) :
    List.TFAE
      [IsLocalHom f,
        f '' (Ring.jacobson R : Set R) ⊆ (Ring.jacobson S : Set S),
        Ring.jacobson R ≤ (Ring.jacobson S).comap f,
        (Ring.jacobson S).comap f = Ring.jacobson R] := by
  tfae_have 1 → 2 := by
    rintro hf _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit] at ha ⊢
    exact fun hu ↦ ha (isUnit_of_map_unit f a hu)
  tfae_have 2 → 3 := Set.image_subset_iff.mp
  tfae_have 3 → 4 := fun hle ↦ le_antisymm
    (fun a ha ↦ TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr fun hu ↦
      (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp ha) (hu.map f))
    hle
  tfae_have 4 → 1 := fun heq ↦ ⟨fun a hu ↦ by_contra fun hnu ↦ by
    have hmem : a ∈ (Ring.jacobson S).comap f :=
      heq.symm ▸ TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu
    exact (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hmem) hu⟩
  tfae_finish

/-- Between associative local rings, `IsLocalHom f` holds if and only if `f` maps `Ring.jacobson R`
into `Ring.jacobson S`. -/
theorem isLocalHom_iff_image_jacobson_subset (f : R →+* S) :
    IsLocalHom f ↔ f '' (Ring.jacobson R : Set R) ⊆ (Ring.jacobson S : Set S) :=
  (noncomm_local_hom_tfae f).out 1 2

/-- Between associative local rings, `IsLocalHom f` holds if and only if
`Ring.jacobson R ≤ (Ring.jacobson S).comap f`. -/
theorem isLocalHom_iff_jacobson_le_comap (f : R →+* S) :
    IsLocalHom f ↔ Ring.jacobson R ≤ (Ring.jacobson S).comap f :=
  (noncomm_local_hom_tfae f).out 1 3

/-- Between associative local rings, `IsLocalHom f` holds if and only if
`(Ring.jacobson S).comap f = Ring.jacobson R`. -/
theorem isLocalHom_iff_comap_jacobson_eq (f : R →+* S) :
    IsLocalHom f ↔ (Ring.jacobson S).comap f = Ring.jacobson R :=
  (noncomm_local_hom_tfae f).out 1 4

/-- A local ring homomorphism `f : R →+* S` between associative local rings contracts
`Ring.jacobson S` to `Ring.jacobson R`. -/
theorem comap_jacobson_eq_of_isLocalHom (f : R →+* S) [IsLocalHom f] :
    (Ring.jacobson S).comap f = Ring.jacobson R :=
  (isLocalHom_iff_comap_jacobson_eq f).mp inferInstance

/-- A local ring homomorphism `f : R →+* S` between associative local rings satisfies
`Ring.jacobson R ≤ (Ring.jacobson S).comap f`. -/
theorem jacobson_le_comap_of_isLocalHom (f : R →+* S) [IsLocalHom f] :
    Ring.jacobson R ≤ (Ring.jacobson S).comap f :=
  (comap_jacobson_eq_of_isLocalHom f).symm.le

/-- A local ring homomorphism `f : R →+* S` between associative local rings maps `Ring.jacobson R`
into `Ring.jacobson S`. -/
theorem image_jacobson_subset_of_isLocalHom (f : R →+* S) [IsLocalHom f] :
    f '' (Ring.jacobson R : Set R) ⊆ (Ring.jacobson S : Set S) :=
  (isLocalHom_iff_image_jacobson_subset f).mp inferInstance

/-- Every surjective unital ring homomorphism `g : R →+* T` from an associative local ring `R` onto
a nontrivial associative ring `T` reflects units (`IsLocalHom g`), generalizing
`IsLocalHom.of_surjective` from commutative rings to arbitrary associative rings. -/
theorem _root_.IsLocalHom.of_surjective_ring {T : Type v} [Ring T] [Nontrivial T]
    {g : R →+* T} (hg : Function.Surjective g) : IsLocalHom g where
  map_nonunit a ha := by
    by_contra hna
    obtain ⟨c, hc⟩ := hg (↑ha.unit⁻¹ : T)
    have hca : c * a ∈ Ring.jacobson R :=
      (Ring.jacobson R).mul_mem_left c
        (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hna)
    have hu1 : IsUnit (1 - c * a) := isUnit_one_sub_self_of_mem_nonunits (c * a)
      (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mp hca)
    have h0 : g (1 - c * a) = 0 := by
      rw [map_sub, map_one, map_mul, hc, IsUnit.val_inv_mul, sub_self]
    exact not_isUnit_zero (h0 ▸ hu1.map g)

namespace QuotientJacobson

/-- The residue division-ring homomorphism `R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S` induced by
descending a local homomorphism `f : R →+* S` between associative local rings modulo their Jacobson
radicals. -/
noncomputable def map (f : R →+* S) [IsLocalHom f] :
    R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S :=
  Ideal.Quotient.lift (Ring.jacobson R) ((Ideal.Quotient.mk (Ring.jacobson S)).comp f)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (jacobson_le_comap_of_isLocalHom f ha)

/-- Definitional characterization of `IsLocalRing.QuotientJacobson.map` via
`Ideal.Quotient.lift`. -/
theorem map_def (f : R →+* S) [IsLocalHom f] :
    map f = Ideal.Quotient.lift (Ring.jacobson R) ((Ideal.Quotient.mk (Ring.jacobson S)).comp f)
      fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (jacobson_le_comap_of_isLocalHom f ha) :=
  rfl

/-- `IsLocalRing.QuotientJacobson.map f` sends a residue class `mk r` to `mk (f r)`. -/
@[simp, grind =]
theorem map_mk (f : R →+* S) [IsLocalHom f] (r : R) :
    map f (Ideal.Quotient.mk (Ring.jacobson R) r) = Ideal.Quotient.mk (Ring.jacobson S) (f r) :=
  rfl

/-- Functorial identity law for `IsLocalRing.QuotientJacobson.map`. -/
@[simp]
theorem map_id :
    map (RingHom.id R) = RingHom.id (R ⧸ Ring.jacobson R) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Functoriality of `IsLocalRing.QuotientJacobson.map` under composition of local homomorphisms. -/
theorem map_comp (f : R →+* S) (h : S →+* U) [IsLocalHom f] [IsLocalHom h] :
    map (h.comp f) = (map h).comp (map f) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- Pointwise functoriality of `IsLocalRing.QuotientJacobson.map` under composition of local
homomorphisms. -/
@[simp]
theorem map_map (f : R →+* S) (h : S →+* U) [IsLocalHom f] [IsLocalHom h]
    (q : R ⧸ Ring.jacobson R) :
    map h (map f q) = map (h.comp f) q :=
  congr($((map_comp f h).symm) q)

/-- For any local homomorphism `f : R →+* S` between associative local rings, the induced residue
map `IsLocalRing.QuotientJacobson.map f` is injective because `R ⧸ Ring.jacobson R` is a division
ring and `S ⧸ Ring.jacobson S` is nontrivial. -/
theorem map_injective (f : R →+* S) [IsLocalHom f] :
    Function.Injective (map f) :=
  (map f).injective

/-- A ring isomorphism `e : R ≃+* S` between associative local rings induces a ring isomorphism
`R ⧸ Ring.jacobson R ≃+* S ⧸ Ring.jacobson S` of residue division rings. -/
noncomputable def mapEquiv (e : R ≃+* S) :
    (R ⧸ Ring.jacobson R) ≃+* (S ⧸ Ring.jacobson S) where
  toFun := map (e : R →+* S)
  invFun := map (e.symm : S →+* R)
  left_inv q := by simp only [map_map, RingEquiv.symm_comp, map_id, RingHom.id_apply]
  right_inv q := by simp only [map_map, RingEquiv.comp_symm, map_id, RingHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

/-- Definitional characterization of `IsLocalRing.QuotientJacobson.mapEquiv` on underlying ring
homomorphisms. -/
theorem mapEquiv_def (e : R ≃+* S) :
    (mapEquiv e : R ⧸ Ring.jacobson R →+* S ⧸ Ring.jacobson S) = map (e : R →+* S) :=
  rfl

/-- Applying `IsLocalRing.QuotientJacobson.mapEquiv e` evaluates `map (e : R →+* S)`. -/
@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (q : R ⧸ Ring.jacobson R) :
    mapEquiv e q = map (e : R →+* S) q :=
  rfl

/-- The inverse of `IsLocalRing.QuotientJacobson.mapEquiv e` is `mapEquiv e.symm`. -/
@[simp]
theorem mapEquiv_symm (e : R ≃+* S) :
    (mapEquiv e).symm = mapEquiv e.symm :=
  rfl

/-- `(IsLocalRing.QuotientJacobson.mapEquiv e).symm` evaluates `map (e.symm : S →+* R)`. -/
theorem mapEquiv_symm_apply (e : R ≃+* S) (q : S ⧸ Ring.jacobson S) :
    (mapEquiv e).symm q = map (e.symm : S →+* R) q :=
  rfl

/-- `IsLocalRing.QuotientJacobson.mapEquiv` sends `RingEquiv.refl R` to `RingEquiv.refl _`. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (RingEquiv.refl R) = RingEquiv.refl (R ⧸ Ring.jacobson R) :=
  RingEquiv.toRingHom_injective map_id

/-- `IsLocalRing.QuotientJacobson.mapEquiv` commutes with `RingEquiv.trans`. -/
@[simp]
theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  RingEquiv.toRingHom_injective (map_comp (e₁ : R →+* S) (e₂ : S →+* U))

end QuotientJacobson

end NoncommLocalHom

end IsLocalRing

/-! ### Locality of the center of a noncommutative local ring -/

namespace Subring

section CenterLocal

variable (R : Type u) [Ring R]

/-- For any associative ring `R`, the center inclusion `(Subring.center R).subtype` reflects units
because the two-sided inverse in `R` of a central element commutes with every element of `R`. -/
instance instIsLocalHomCenterSubtype : IsLocalHom (Subring.center R).subtype where
  map_nonunit := by
    rintro z ⟨u, hu⟩
    simp only [Subring.coe_subtype] at hu
    exact ⟨⟨z, ⟨↑u⁻¹, Set.units_inv_mem_center (hu.symm ▸ z.property)⟩,
      Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- The center `Subring.center R` of an associative local ring `R` is a commutative local ring. -/
instance instIsLocalRingCenter [IsLocalRing R] : IsLocalRing (Subring.center R) :=
  (Subring.center R).subtype.domain_isLocalRing

/-- The unique maximal ideal of the center `Subring.center R` of an associative local ring `R` is
the contraction `(Ring.jacobson R).comap (Subring.center R).subtype` of the Jacobson radical. -/
theorem maximalIdeal_center_eq_comap_jacobson [IsLocalRing R] :
    IsLocalRing.maximalIdeal (Subring.center R) =
      (Ring.jacobson R).comap (Subring.center R).subtype := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal,
    IsLocalRing.comap_jacobson_eq_of_isLocalHom (Subring.center R).subtype]

variable {R} in
/-- A central element `z : Subring.center R` of an associative local ring `R` lies in
`IsLocalRing.maximalIdeal (Subring.center R)` if and only if `(z : R) ∈ Ring.jacobson R`. -/
@[grind =]
theorem mem_maximalIdeal_center_iff [IsLocalRing R] {z : Subring.center R} :
    z ∈ IsLocalRing.maximalIdeal (Subring.center R) ↔ (z : R) ∈ Ring.jacobson R := by
  rw [maximalIdeal_center_eq_comap_jacobson, Ideal.mem_comap, Subring.coe_subtype]

end CenterLocal

end Subring

namespace IsLocalRing

section CenterResidue

variable (R : Type u) [Ring R] [IsLocalRing R]

/-- The canonical local ring homomorphism `Z(R) →+* Z(R ⧸ Ring.jacobson R)` sending a central
element `z ∈ Subring.center R` to its residue class in `Subring.center (R ⧸ Ring.jacobson R)`. -/
def centerToQuotientCenter :
    Subring.center R →+* Subring.center (R ⧸ Ring.jacobson R) :=
  ((Ideal.Quotient.mk (Ring.jacobson R)).comp (Subring.center R).subtype).codRestrict
    (Subring.center (R ⧸ Ring.jacobson R)) fun z ↦
      Subring.map_center_le_center Ideal.Quotient.mk_surjective ⟨z, z.property, rfl⟩

/-- Definitional characterization of `IsLocalRing.centerToQuotientCenter` via
`RingHom.codRestrict`. -/
theorem centerToQuotientCenter_def :
    centerToQuotientCenter R =
      ((Ideal.Quotient.mk (Ring.jacobson R)).comp (Subring.center R).subtype).codRestrict
        (Subring.center (R ⧸ Ring.jacobson R)) fun z ↦
          Subring.map_center_le_center Ideal.Quotient.mk_surjective ⟨z, z.property, rfl⟩ :=
  rfl

/-- Evaluation of `IsLocalRing.centerToQuotientCenter` in `Subring.center (R ⧸ Ring.jacobson R)`. -/
@[simp, grind =]
theorem centerToQuotientCenter_apply (z : Subring.center R) :
    centerToQuotientCenter R z =
      ⟨Ideal.Quotient.mk (Ring.jacobson R) z,
        Subring.map_center_le_center Ideal.Quotient.mk_surjective ⟨z, z.property, rfl⟩⟩ :=
  rfl

/-- Underlying class of `IsLocalRing.centerToQuotientCenter R z` in `R ⧸ Ring.jacobson R`. -/
@[grind =]
theorem centerToQuotientCenter_coe_apply (z : Subring.center R) :
    (centerToQuotientCenter R z : R ⧸ Ring.jacobson R) = Ideal.Quotient.mk (Ring.jacobson R) z :=
  rfl

/-- The canonical central projection `Z(R) →+* Z(R ⧸ Ring.jacobson R)` is a local homomorphism. -/
instance instIsLocalHomCenterToQuotientCenter :
    IsLocalHom (centerToQuotientCenter R) := by
  have : IsLocalHom
      ((Subring.center (R ⧸ Ring.jacobson R)).subtype.comp (centerToQuotientCenter R)) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk (Ring.jacobson R)) (Subring.center R).subtype
  exact isLocalHom_of_comp (centerToQuotientCenter R)
    (Subring.center (R ⧸ Ring.jacobson R)).subtype

/-- The canonical injective field homomorphism
`κ(Z(R)) = Z(R) / 𝔪_{Z(R)} →+* Z(R ⧸ Ring.jacobson R)` from the residue field of the center of an
associative local ring `R` into the center of its residue division ring `R ⧸ Ring.jacobson R`. -/
noncomputable def centerResidueToQuotientCenter :
    ResidueField (Subring.center R) →+* Subring.center (R ⧸ Ring.jacobson R) :=
  ResidueField.lift (centerToQuotientCenter R)

/-- Definitional characterization of `IsLocalRing.centerResidueToQuotientCenter` via
`IsLocalRing.ResidueField.lift`. -/
theorem centerResidueToQuotientCenter_def :
    centerResidueToQuotientCenter R = ResidueField.lift (centerToQuotientCenter R) :=
  rfl

/-- `IsLocalRing.centerResidueToQuotientCenter` sends `residue _ z` to the central class of `z`. -/
@[simp, grind =]
theorem centerResidueToQuotientCenter_residue (z : Subring.center R) :
    centerResidueToQuotientCenter R (residue (Subring.center R) z) =
      ⟨Ideal.Quotient.mk (Ring.jacobson R) z,
        Subring.map_center_le_center Ideal.Quotient.mk_surjective ⟨z, z.property, rfl⟩⟩ := by
  rw [centerResidueToQuotientCenter_def, ResidueField.lift_residue_apply,
    centerToQuotientCenter_apply]

/-- Underlying class of `IsLocalRing.centerResidueToQuotientCenter` on `residue _ z`. -/
@[grind =]
theorem centerResidueToQuotientCenter_coe_residue (z : Subring.center R) :
    (centerResidueToQuotientCenter R (residue (Subring.center R) z) : R ⧸ Ring.jacobson R) =
      Ideal.Quotient.mk (Ring.jacobson R) z := by
  rw [centerResidueToQuotientCenter_residue]

/-- The canonical residue homomorphism `κ(Z(R)) →+* Z(R ⧸ Ring.jacobson R)` is injective. -/
theorem centerResidueToQuotientCenter_injective :
    Function.Injective (centerResidueToQuotientCenter R) :=
  (centerResidueToQuotientCenter R).injective

end CenterResidue

end IsLocalRing

/-! ### Domain-authentic noncommutative and semiperfect separation witnesses -/

namespace Quaternion

section Center

variable {R : Type u} [CommRing R] [NoZeroDivisors R] [CharZero R]

/-- Over a characteristic-zero commutative domain `R`, a quaternion `q : Quaternion R` lies in
`Subring.center (Quaternion R)` if and only if `q = q.re`. -/
@[simp, grind =]
theorem mem_center_iff_eq_re {q : Quaternion R} :
    q ∈ Subring.center (Quaternion R) ↔ q = q.re := by
  constructor
  · intro hq
    have hi := Subring.mem_center_iff.mp hq ⟨0, 1, 0, 0⟩
    have hj := Subring.mem_center_iff.mp hq ⟨0, 0, 1, 0⟩
    have h2 : (2 : R) ≠ 0 := two_ne_zero
    have hJ : q.imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hi
      simp only [Quaternion.imK_mul] at h
      exact (mul_eq_zero.mp (show (2 : R) * q.imJ = 0 by linear_combination h)).resolve_left h2
    have hK : q.imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hi
      simp only [Quaternion.imJ_mul] at h
      exact (mul_eq_zero.mp (show (2 : R) * q.imK = 0 by linear_combination -h)).resolve_left h2
    have hI : q.imI = 0 := by
      have h := congrArg QuaternionAlgebra.imK hj
      simp only [Quaternion.imK_mul] at h
      exact (mul_eq_zero.mp (show (2 : R) * q.imI = 0 by linear_combination -h)).resolve_left h2
    ext <;> simp [hI, hJ, hK]
  · intro hq
    rw [Subring.mem_center_iff]
    intro a
    rw [hq]
    exact (Quaternion.coe_commutes q.re a).symm

variable (R) in
/-- Over a characteristic-zero commutative domain `R`, the center `Subring.center (Quaternion R)`
is canonically ring-isomorphic to `R` via the real-part projection. -/
def centerRingEquiv : Subring.center (Quaternion R) ≃+* R where
  toFun z := z.val.re
  invFun r := ⟨(r : Quaternion R), mem_center_iff_eq_re.mpr (by simp)⟩
  left_inv z := Subtype.ext (mem_center_iff_eq_re.mp z.property).symm
  right_inv _ := rfl
  map_mul' a b := by
    have ha := mem_center_iff_eq_re.mp a.property
    have hb := mem_center_iff_eq_re.mp b.property
    conv_lhs => rw [show (a * b).val = a.val * b.val from rfl, ha, hb, ← Quaternion.coe_mul,
      Quaternion.re_coe]
  map_add' _ _ := rfl

/-- `Quaternion.centerRingEquiv R` sends a central quaternion `z` to its real part `z.1.re`. -/
@[simp, grind =]
theorem centerRingEquiv_apply (z : Subring.center (Quaternion R)) :
    centerRingEquiv R z = z.val.re :=
  rfl

/-- Coercing `(Quaternion.centerRingEquiv R).symm r` to `Quaternion R` yields the scalar `r`. -/
@[simp, grind =]
theorem centerRingEquiv_symm_apply_coe (r : R) :
    ((centerRingEquiv R).symm r : Quaternion R) = r :=
  rfl

end Center

/-- Hamilton's real quaternion algebra `Quaternion ℝ` is a local ring. -/
theorem isLocalRing_real : IsLocalRing (Quaternion ℝ) :=
  inferInstance

/-- Hamilton's real quaternion algebra `Quaternion ℝ` is genuinely noncommutative
(`i * j ≠ j * i`). -/
theorem exists_mul_ne_mul_real :
    ∃ q₁ q₂ : Quaternion ℝ, q₁ * q₂ ≠ q₂ * q₁ := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩
  have hk := congrArg QuaternionAlgebra.imK h
  norm_num [Quaternion.imK_mul] at hk

/-- The center `Subring.center (Quaternion ℝ)` of Hamilton's real quaternions is a commutative
local ring. -/
theorem isLocalRing_center_real : IsLocalRing (Subring.center (Quaternion ℝ)) :=
  inferInstance

/-- The center `Subring.center (Quaternion ℝ)` of Hamilton's real quaternions is isomorphic as a
ring to `ℝ`. -/
theorem nonempty_center_real_ringEquiv : Nonempty (Subring.center (Quaternion ℝ) ≃+* ℝ) :=
  ⟨centerRingEquiv ℝ⟩

end Quaternion

namespace IsLocalRing

/-- Separation witness on `Matrix (Fin 2) (Fin 2) ℚ`: the `2 × 2` rational matrix ring is
nontrivial and semiperfect with zero Jacobson radical, yet possesses the nontrivial idempotent
`E₀₀ = Matrix.single 0 0 1` and is therefore not a local ring. -/
theorem matrix_fin_two_rat_semiperfect_not_isLocalRing :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      TauCeti.IsSemiperfectRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.jacobson (Matrix (Fin 2) (Fin 2) ℚ) = ⊥ ∧
      (∃ e : Matrix (Fin 2) (Fin 2) ℚ, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ∧
      ¬ IsLocalRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  have he : IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)) := by
    simp [IsIdempotentElem]
  have he0 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) ≠ 0 := fun h ↦ by
    simpa using congrFun (congrFun h 0) 0
  have he1 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) ≠ 1 := fun h ↦ by
    simpa using congrFun (congrFun h 1) 1
  refine ⟨inferInstance, inferInstance, IsSemisimpleRing.jacobson_eq_bot _,
    ⟨Matrix.single 0 0 1, he, he0, he1⟩, fun _ ↦ ?_⟩
  rcases he.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
  · exact he0 h0
  · exact he1 h1

/-- Sharpness of `Nontrivial R` in the semiperfect idempotent characterization of local rings:
the zero ring `PUnit` is semiperfect and every idempotent in `PUnit` is `0` or `1`, yet `PUnit` is
not a local ring. -/
theorem punit_semiperfect_idempotent_not_isLocalRing :
    TauCeti.IsSemiperfectRing PUnit.{u + 1} ∧
      (∀ e : PUnit.{u + 1}, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      ¬ IsLocalRing PUnit.{u + 1} :=
  ⟨inferInstance, fun e _ ↦ Or.inl (Subsingleton.elim e 0),
    fun _ ↦ false_of_nontrivial_of_subsingleton PUnit.{u + 1}⟩

end IsLocalRing

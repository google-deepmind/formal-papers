module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Semisimple.Homological
public import TauCeti.RingTheory.Jacobson.Quotient

import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Semiregular Rings, Quasi-Duo Rings, and Nilpotent-Kernel Retracts

Nicholson's semiregular rings (`Ring.IsSemiregularRing`), left/right/two-sided quasi-duo semirings
(`Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, `Ring.IsQuasiDuo`), hierarchy bridges, central
idempotent decompositions and nilpotent-power sandwich cancellation, quasi-duo primality and
comaximal span descent, nilpotent-kernel split retracts, and concrete `[Nontrivial]` witnesses.

## Main declarations

* `Ring.IsSemiregularRing`, `Ring.IsLeftQuasiDuo`, `Ring.IsRightQuasiDuo`, `Ring.IsQuasiDuo`.
* `Ring.IsVonNeumannRegular.instIsSemiregularRing`,
  `TauCeti.IsSemiperfectRing.instIsSemiregularRing`, `IsSemiprimaryRing.isSemiregularRing`,
  `Ring.IsVonNeumannRegular.instIsExchangeRing`, `Ring.IsSemiregularRing.instIsExchangeRing`,
  `RingEquiv.quotientJacobsonCongr_symm_mk`,
  `Ring.IsSemiregularRing.exists_central_idempotent_decomp`,
  `Ring.IsSemiregularRing.mul_mem_jacobson_pow_eq_zero_of_sandwich_left`,
  `Ring.IsSemiregularRing.mul_mem_jacobson_pow_eq_zero_of_sandwich_right`.
* `Ring.IsSemiregularRing.instIsQuasiDuo`, `Ideal.Quotient.divisionRingOfIsLeftQuasiDuo`,
  `Ideal.mul_mem_iff_of_isMaximal_of_isLeftQuasiDuo`,
  `Ideal.isTwoSidedPrime_of_isMaximal_of_isLeftQuasiDuo`, `Submodule.opIdeal`,
  `Submodule.opIdealOrderIso`, `Submodule.toIdealOfIsRightQuasiDuo`,
  `Submodule.divisionRingQuotientOfIsRightQuasiDuo`,
  `Ideal.iSup_span_singleton_eq_top_of_twoSided_eq_top`,
  `Submodule.iSup_span_singleton_right_eq_top_of_twoSided_eq_top`.
* `RingHom.ker_le_jacobson_of_isNilpotent_ker`,
  `RingHom.quotientJacobsonEquivOfSurjective_symm_mk_of_comp_eq_id`,
  `RingHom.isSemiregularRing_iff_of_retract_of_isNilpotent_ker`,
  `RingHom.isSemiperfectRing_iff_of_retract_of_isNilpotent_ker`,
  `RingHom.isNilpotent_jacobson_iff_of_retract_of_isNilpotent_ker`,
  `RingHom.isSemiprimaryRing_iff_of_retract_of_isNilpotent_ker`,
  `RingHom.isIdempotentCentral_iff_of_retract_of_isNilpotent_ker`.

## References

* Peter Danchev, M. Zahiri, S. Zahiri, *Skew Generalized Power Series Rings With the McCoy
  Property*, arXiv:2504.19241 (2025) (source licensed under CC BY 4.0).
-/
public section

/-! ### 1. Semiregular Rings and Quasi-Duo Semirings -/
namespace Ring
/-- A ring `R` is *semiregular* (Nicholson) if `R ⧸ Ring.jacobson R` is von Neumann regular and
idempotents lift modulo `Ring.jacobson R`. -/
@[mk_iff] class IsSemiregularRing (R : Type*) [Ring R]
  : Prop where
  /-- The quotient of `R` by its Jacobson radical is von Neumann regular. -/
  isVonNeumannRegular_quotient : Ring.IsVonNeumannRegular (R ⧸ Ring.jacobson R)
  /-- Every idempotent element of `R ⧸ Ring.jacobson R` lifts to an idempotent element of `R`. -/
  exists_isIdempotentElem_eq : ∀ (e : R ⧸ Ring.jacobson R), IsIdempotentElem e →
    ∃ f : R, IsIdempotentElem f ∧ Ideal.Quotient.mk (Ring.jacobson R) f = e
attribute [instance] IsSemiregularRing.isVonNeumannRegular_quotient
attribute [grind =] isSemiregularRing_iff

/-- A unital semiring `R` is *left quasi-duo* if every maximal left ideal of `R` is two-sided. -/
@[mk_iff] class IsLeftQuasiDuo (R : Type*) [Semiring R]
  : Prop where
  /-- Every maximal left ideal `M` of `R` is a two-sided ideal. -/
  isTwoSided_of_isMaximal : ∀ (M : Ideal R) [M.IsMaximal], M.IsTwoSided
attribute [grind =] isLeftQuasiDuo_iff

/-- A unital semiring `R` is *right quasi-duo* if every maximal left ideal of `Rᵐᵒᵖ` is
two-sided. -/
@[mk_iff] class IsRightQuasiDuo (R : Type*) [Semiring R]
  : Prop where
  /-- Every maximal left ideal `M` of `Rᵐᵒᵖ` is a two-sided ideal of `Rᵐᵒᵖ`. -/
  isTwoSided_of_isMaximal_mop : ∀ (M : Ideal Rᵐᵒᵖ) [M.IsMaximal], M.IsTwoSided
attribute [grind =] isRightQuasiDuo_iff

/-- A unital semiring `R` is *quasi-duo* if every maximal left and right ideal is two-sided. -/
@[mk_iff] class IsQuasiDuo (R : Type*) [Semiring R] : Prop extends
  IsLeftQuasiDuo R, IsRightQuasiDuo R
attribute [grind =] isQuasiDuo_iff
end Ring

/-! ### 2. Hierarchy, Symmetry, Isomorphism Invariance, and Sandwich Cancellation -/
section Hierarchy
/-- Every von Neumann regular ring `R` is semiregular (`Ring.jacobson R = ⊥`). -/
instance (priority := 100) Ring.IsVonNeumannRegular.instIsSemiregularRing {R : Type*} [Ring R]
    [Ring.IsVonNeumannRegular R] : Ring.IsSemiregularRing R where
  isVonNeumannRegular_quotient :=
    ((Ideal.quotEquivOfEq Ring.IsVonNeumannRegular.jacobson_eq_bot).trans
      (RingEquiv.quotientBot R)).symm.isVonNeumannRegular_iff.mp ‹_›
  exists_isIdempotentElem_eq e he := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hinj : Function.Injective (Ideal.Quotient.mk (Ring.jacobson R)) :=
      ((Ideal.Quotient.mk_bijective_iff_eq_bot (Ring.jacobson R)).mpr
        Ring.IsVonNeumannRegular.jacobson_eq_bot).1
    exact ⟨f, hinj ((map_mul _ f f).trans he.eq), rfl⟩

/-- Every semiperfect ring is semiregular, since semisimple rings are von Neumann regular. -/
instance (priority := 100) TauCeti.IsSemiperfectRing.instIsSemiregularRing {R : Type*} [Ring R]
    [TauCeti.IsSemiperfectRing R] : Ring.IsSemiregularRing R where
  isVonNeumannRegular_quotient := inferInstance
  exists_isIdempotentElem_eq := TauCeti.IsSemiperfectRing.exists_isIdempotentElem_eq

/-- Every semiprimary ring is semiregular (via `TauCeti.IsSemiperfectRing.of_isSemiprimaryRing`). -/
theorem IsSemiprimaryRing.isSemiregularRing {R : Type*} [Ring R] [IsSemiprimaryRing R] :
    Ring.IsSemiregularRing R := inferInstance

/-- Every von Neumann regular ring is a Nicholson exchange ring (`e = x a + (1 - x a) a`). -/
instance (priority := 100) Ring.IsVonNeumannRegular.instIsExchangeRing {Q : Type*} [Ring Q]
    [Ring.IsVonNeumannRegular Q] : Ring.IsExchangeRing Q where
  isExchangeElem a := by
    obtain ⟨x, haxa⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
    let f : Q := x * a
    have hf : IsIdempotentElem f :=
      show (x * a) * (x * a) = x * a by rw [mul_assoc, ← mul_assoc a x a, haxa]
    have haf : a * f = a := (mul_assoc a x a).symm.trans haxa
    have ha1f : a * (1 - f) = 0 := by rw [mul_sub, mul_one, haf, sub_self]
    let e : Q := f + (1 - f) * a
    have hae : a * e = a := by
      change a * (f + (1 - f) * a) = a
      rw [mul_add, haf, ← mul_assoc, ha1f, zero_mul, add_zero]
    have hfe : f * e = f := by
      change f * (f + (1 - f) * a) = f
      rw [mul_add, hf.eq, ← mul_assoc, hf.mul_one_sub_self, zero_mul, add_zero]
    have he : IsIdempotentElem e := by
      change (f + (1 - f) * a) * e = e; rw [add_mul, hfe, mul_assoc, hae]
    exact Ring.isExchangeElem_iff_exists_mul.mpr ⟨e, x + 1 - f, 1 - f, he,
      show (x + 1 - x * a) * a = x * a + (1 - x * a) * a by noncomm_ring,
      show (1 - f) * (1 - a) = 1 - (f + (1 - f) * a) by noncomm_ring⟩

/-- **Nicholson's semiregular exchange theorem**: every semiregular ring is an exchange ring. -/
instance (priority := 100) Ring.IsSemiregularRing.instIsExchangeRing {R : Type*} [Ring R]
    [Ring.IsSemiregularRing R] : Ring.IsExchangeRing R :=
  (Ring.isExchangeRing_iff_quotient_of_le_jacobson (Ring.jacobson R) le_rfl).mpr
    ⟨inferInstance, Ring.IsSemiregularRing.exists_isIdempotentElem_eq⟩
end Hierarchy

section SymmetryAndEquiv
/-- The inverse of `RingEquiv.quotientJacobsonCongr` sends the class of `s` to the class of
`σ.symm s`. -/
@[simp, grind =] theorem RingEquiv.quotientJacobsonCongr_symm_mk {R S : Type*} [Ring R]
    [Ring S] (σ : R ≃+* S) (s : S) :
    σ.quotientJacobsonCongr.symm (Ideal.Quotient.mk (Ring.jacobson S) s) =
      Ideal.Quotient.mk (Ring.jacobson R) (σ.symm s) :=
  (RingEquiv.symm_apply_eq _).mpr (by rw [quotientJacobsonCongr_mk, σ.apply_symm_apply])

/-- Semiregularity is invariant under ring isomorphism. -/
theorem RingEquiv.isSemiregularRing_iff {R S : Type*} [Ring R] [Ring S] (σ : R ≃+* S) :
    Ring.IsSemiregularRing R ↔ Ring.IsSemiregularRing S := by
  rw [Ring.isSemiregularRing_iff, Ring.isSemiregularRing_iff,
    σ.quotientJacobsonCongr.isVonNeumannRegular_iff]
  refine and_congr_right' ⟨fun hlift e he ↦ ?_, fun hlift e he ↦ ?_⟩
  · obtain ⟨f, hf, hfe⟩ := hlift _ (he.map σ.quotientJacobsonCongr.symm)
    refine ⟨σ f, hf.map σ, ?_⟩
    rw [← σ.quotientJacobsonCongr_mk, hfe, σ.quotientJacobsonCongr.apply_symm_apply]
  · obtain ⟨f, hf, hfe⟩ := hlift _ (he.map σ.quotientJacobsonCongr)
    refine ⟨σ.symm f, hf.map σ.symm, σ.quotientJacobsonCongr.injective ?_⟩
    rw [σ.quotientJacobsonCongr_mk, σ.apply_symm_apply, hfe]

/-- The opposite ring of a von Neumann regular ring is von Neumann regular. -/
instance Ring.IsVonNeumannRegular.mulOpposite {R : Type*} [Ring R] [Ring.IsVonNeumannRegular R] :
    Ring.IsVonNeumannRegular Rᵐᵒᵖ where
  exists_mul_self A := by
    obtain ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self A.unop
    exact ⟨MulOpposite.op x, MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using hx⟩

/-- `Rᵐᵒᵖ` is von Neumann regular if and only if `R` is von Neumann regular. -/
@[simp] theorem Ring.isVonNeumannRegular_mulOpposite_iff {R : Type*} [Ring R] :
    Ring.IsVonNeumannRegular Rᵐᵒᵖ ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ by
    let _ := h
    exact (RingEquiv.opOp R).symm.isVonNeumannRegular_iff.mp
      (inferInstance : Ring.IsVonNeumannRegular Rᵐᵒᵖᵐᵒᵖ), fun _ ↦ inferInstance⟩

/-- The opposite ring of a semiregular ring is semiregular. -/
instance Ring.IsSemiregularRing.mulOpposite {R : Type*} [Ring R] [Ring.IsSemiregularRing R] :
    Ring.IsSemiregularRing Rᵐᵒᵖ where
  isVonNeumannRegular_quotient :=
    (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R).symm.isVonNeumannRegular_iff.mp
      inferInstance
  exists_isIdempotentElem_eq E hE := by
    let eqv := TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R
    obtain ⟨f, hf, hfe⟩ := Ring.IsSemiregularRing.exists_isIdempotentElem_eq (eqv E).unop
      (congrArg MulOpposite.unop (hE.map eqv).eq)
    refine ⟨MulOpposite.op f, hf.op, eqv.injective ?_⟩
    rw [TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv_mk, hfe, MulOpposite.op_unop]

/-- **Left–right symmetry of semiregular rings**: `Rᵐᵒᵖ` is semiregular iff `R` is semiregular. -/
@[simp] theorem Ring.isSemiregularRing_mulOpposite_iff {R : Type*} [Ring R] :
    Ring.IsSemiregularRing Rᵐᵒᵖ ↔ Ring.IsSemiregularRing R :=
  ⟨fun h ↦ by
    let _ := h
    exact (RingEquiv.opOp R).symm.isSemiregularRing_iff.mp
      (inferInstance : Ring.IsSemiregularRing Rᵐᵒᵖᵐᵒᵖ), fun _ ↦ inferInstance⟩

private lemma isLeftQuasiDuo_of_ringEquiv {R S : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S)
    (hR : Ring.IsLeftQuasiDuo R) : Ring.IsLeftQuasiDuo S :=
  ⟨fun M hM ↦ by
    have hmax : (M.comap (σ : R →+* S)).IsMaximal :=
      Ideal.isMaximal_def.mpr ((σ.idealComapOrderIso.isCoatom_iff M).mpr
        (Ideal.isMaximal_def.mp hM))
    have h2 : (M.comap (σ : R →+* S)).IsTwoSided := @hR.isTwoSided_of_isMaximal _ hmax
    refine ⟨fun {a} b ha ↦ ?_⟩
    have ha' : σ.symm a ∈ M.comap (σ : R →+* S) := by
      change σ (σ.symm a) ∈ M; rwa [σ.apply_symm_apply]
    have hmul : σ (σ.symm a * σ.symm b) ∈ M := h2.mul_mem_of_left _ ha'
    rwa [map_mul, σ.apply_symm_apply, σ.apply_symm_apply] at hmul⟩

/-- Being left quasi-duo is invariant under semiring isomorphism. -/
theorem RingEquiv.isLeftQuasiDuo_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsLeftQuasiDuo R ↔ Ring.IsLeftQuasiDuo S :=
  ⟨isLeftQuasiDuo_of_ringEquiv e, isLeftQuasiDuo_of_ringEquiv e.symm⟩

/-- By definition, `R` is right quasi-duo if and only if `Rᵐᵒᵖ` is left quasi-duo. -/
theorem Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop {R : Type*} [Semiring R] :
    Ring.IsRightQuasiDuo R ↔ Ring.IsLeftQuasiDuo Rᵐᵒᵖ := by
  rw [Ring.isRightQuasiDuo_iff, Ring.isLeftQuasiDuo_iff]

/-- `Rᵐᵒᵖ` is left quasi-duo if and only if `R` is right quasi-duo. -/
@[simp] theorem Ring.isLeftQuasiDuo_mop_iff {R : Type*} [Semiring R] :
    Ring.IsLeftQuasiDuo Rᵐᵒᵖ ↔ Ring.IsRightQuasiDuo R :=
  Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop.symm

/-- Being right quasi-duo is invariant under semiring isomorphism. -/
theorem RingEquiv.isRightQuasiDuo_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsRightQuasiDuo R ↔ Ring.IsRightQuasiDuo S := by
  rw [Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop, Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop]
  exact e.op.isLeftQuasiDuo_iff

/-- Being quasi-duo is invariant under semiring isomorphism. -/
theorem RingEquiv.isQuasiDuo_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsQuasiDuo R ↔ Ring.IsQuasiDuo S := by
  rw [Ring.isQuasiDuo_iff, Ring.isQuasiDuo_iff, e.isLeftQuasiDuo_iff, e.isRightQuasiDuo_iff]

/-- `Rᵐᵒᵖ` is right quasi-duo if and only if `R` is left quasi-duo. -/
@[simp] theorem Ring.isRightQuasiDuo_mop_iff {R : Type*} [Semiring R] :
    Ring.IsRightQuasiDuo Rᵐᵒᵖ ↔ Ring.IsLeftQuasiDuo R :=
  Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop.trans (RingEquiv.opOp R).symm.isLeftQuasiDuo_iff

/-- The opposite semiring of a quasi-duo semiring is quasi-duo. -/
instance Ring.instIsQuasiDuoMulOpposite {R : Type*} [Semiring R] [Ring.IsQuasiDuo R] :
    Ring.IsQuasiDuo Rᵐᵒᵖ where
  isTwoSided_of_isMaximal := Ring.IsRightQuasiDuo.isTwoSided_of_isMaximal_mop
  isTwoSided_of_isMaximal_mop :=
    (Ring.isRightQuasiDuo_mop_iff.mpr inferInstance).isTwoSided_of_isMaximal_mop

/-- `Rᵐᵒᵖ` is quasi-duo if and only if `R` is quasi-duo. -/
@[simp] theorem Ring.isQuasiDuo_mop_iff {R : Type*} [Semiring R] :
    Ring.IsQuasiDuo Rᵐᵒᵖ ↔ Ring.IsQuasiDuo R := by
  rw [Ring.isQuasiDuo_iff, Ring.isQuasiDuo_iff, Ring.isLeftQuasiDuo_mop_iff,
    Ring.isRightQuasiDuo_mop_iff, and_comm]
end SymmetryAndEquiv

section AbelianSemiregularSandwich
namespace Ring.IsSemiregularRing
variable {R : Type*} [Ring R] [Ring.IsIdempotentCentral R] [Ring.IsSemiregularRing R]
/-- **Elementwise central-idempotent decomposition in an abelian semiregular ring**. -/
theorem exists_central_idempotent_decomp (a : R) :
    ∃ v e u j : R, IsIdempotentElem e ∧ e ∈ Subring.center R ∧
      u ∈ Ring.jacobson R ∧ j ∈ Ring.jacobson R ∧ v * a = e - u ∧ a = a * e + j := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  obtain ⟨xbar, hxbar⟩ := Ring.IsVonNeumannRegular.exists_mul_self (π a)
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective xbar
  have hfbar : IsIdempotentElem (π (v * a)) := by
    rw [IsIdempotentElem, map_mul, mul_assoc, ← mul_assoc (π a), hxbar]
  obtain ⟨e, he, hπe⟩ := Ring.IsSemiregularRing.exists_isIdempotentElem_eq (π (v * a)) hfbar
  have hu : e - v * a ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπe, sub_self]
  have hj : a - a * e ∈ Ring.jacobson R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hπe, map_mul, ← mul_assoc, hxbar,
      sub_self]
  exact ⟨v, e, e - v * a, a - a * e, he, Ring.IsIdempotentCentral.mem_subring_center he, hu, hj,
    (sub_sub_cancel e (v * a)).symm, (add_sub_cancel (a * e) a).symm⟩

/-- **Left nilpotent-power sandwich cancellation** in an abelian semiregular ring `R`. -/
theorem mul_mem_jacobson_pow_eq_zero_of_sandwich_left {k : ℕ} {a b : R}
    (hb : ∀ y ∈ Ring.jacobson R ^ (k + 1), y * b = 0)
    (h : ∀ w ∈ Ring.jacobson R ^ k, a * w * a * b = 0) :
    (∀ w ∈ Ring.jacobson R ^ k, a * w * b = 0) ∧ (∀ w ∈ Ring.jacobson R ^ k, w * a * b = 0) := by
  obtain ⟨v, e, u, j, -, hec, hu, hj, hva, hae⟩ := exists_central_idempotent_decomp a
  have he_eq : e = v * a + u := sub_eq_iff_eq_add.mp hva.symm
  let J : Ideal R := Ring.jacobson R
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hew : e * w = w * e := (Subring.mem_center_iff.mp hec w).symm
    have hawu : a * w * u ∈ J ^ (k + 1) := by
      rw [Submodule.pow_succ, mul_assoc]
      exact (J ^ k * J).mul_mem_left a (Submodule.mul_mem_mul hw hu)
    have hjw : j * w ∈ J ^ (k + 1) := by
      rw [Ideal.IsTwoSided.pow_succ]; exact Submodule.mul_mem_mul hj hw
    calc a * w * b = (a * e + j) * w * b := by rw [← hae]
      _ = a * (e * w) * b + (j * w) * b := by noncomm_ring
      _ = a * (w * (v * a + u)) * b + (j * w) * b := by rw [hew, he_eq]
      _ = a * (w * v) * a * b + (a * w * u) * b + (j * w) * b := by noncomm_ring
      _ = 0 := by
        rw [h (w * v) (Ideal.mul_mem_right v (J ^ k) hw), hb _ hawu, hb _ hjw, add_zero, add_zero]
  · have hwae : w * (a * e) = e * w * a := by
      rw [← mul_assoc w a e, Subring.mem_center_iff.mp hec (w * a), ← mul_assoc]
    have huwa : u * w * a ∈ J ^ (k + 1) := Ideal.mul_mem_right a (J ^ (k + 1)) <| by
      rw [Ideal.IsTwoSided.pow_succ]; exact Submodule.mul_mem_mul hu hw
    have hwj : w * j ∈ J ^ (k + 1) := by
      rw [Submodule.pow_succ]; exact Submodule.mul_mem_mul hw hj
    calc w * a * b = w * (a * e + j) * b := by rw [← hae]
      _ = (w * (a * e)) * b + (w * j) * b := by noncomm_ring
      _ = ((v * a + u) * w * a) * b + (w * j) * b := by rw [hwae, he_eq]
      _ = v * (a * w * a * b) + (u * w * a) * b + (w * j) * b := by noncomm_ring
      _ = 0 := by rw [h w hw, mul_zero, hb _ huwa, hb _ hwj, add_zero, add_zero]

/-- **Right nilpotent-power sandwich cancellation** in an abelian semiregular ring `R`. -/
theorem mul_mem_jacobson_pow_eq_zero_of_sandwich_right {k : ℕ} {a b : R}
    (ha : ∀ y ∈ Ring.jacobson R ^ (k + 1), a * y = 0)
    (h : ∀ w ∈ Ring.jacobson R ^ k, a * b * w * b = 0) :
    (∀ w ∈ Ring.jacobson R ^ k, a * w * b = 0) ∧ (∀ w ∈ Ring.jacobson R ^ k, a * b * w = 0) := by
  have hop := mul_mem_jacobson_pow_eq_zero_of_sandwich_left (R := Rᵐᵒᵖ) (k := k)
    (a := MulOpposite.op b) (b := MulOpposite.op a)
    (fun Y hY ↦ MulOpposite.unop_injective <| by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
      exact ha Y.unop (TauCeti.Ring.mem_jacobson_mulOpposite_pow_iff.mp hY))
    (fun W hW ↦ MulOpposite.unop_injective <| by
      rw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.unop_zero, ← mul_assoc, ← mul_assoc]
      exact h W.unop (TauCeti.Ring.mem_jacobson_mulOpposite_pow_iff.mp hW))
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc] using
      congrArg MulOpposite.unop
        (hop.1 (MulOpposite.op w) (TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff.mpr hw))
  · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero, mul_assoc] using
      congrArg MulOpposite.unop
        (hop.2 (MulOpposite.op w) (TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff.mpr hw))
end Ring.IsSemiregularRing
end AbelianSemiregularSandwich

/-! ### 3. Quasi-Duo Structure, Right-Ideal Duality, Primality, and Comaximal Descent -/
section QuasiDuoInstances
/-- Every commutative semiring is left quasi-duo. -/
instance Ring.instIsLeftQuasiDuoOfCommSemiring (R : Type*) [CommSemiring R] :
    Ring.IsLeftQuasiDuo R := ⟨fun _ _ ↦ inferInstance⟩

/-- Every commutative semiring is right quasi-duo. -/
instance Ring.instIsRightQuasiDuoOfCommSemiring (R : Type*) [CommSemiring R] :
    Ring.IsRightQuasiDuo R := ⟨fun _ _ ↦ inferInstance⟩

/-- Every commutative semiring is quasi-duo. -/
instance Ring.instIsQuasiDuoOfCommSemiring (R : Type*) [CommSemiring R] : Ring.IsQuasiDuo R where

/-- Every abelian semiregular ring is left quasi-duo. -/
instance (priority := 100) Ring.IsSemiregularRing.instIsLeftQuasiDuo {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] [Ring.IsSemiregularRing R] : Ring.IsLeftQuasiDuo R where
  isTwoSided_of_isMaximal M _ := ⟨fun {a} r ha ↦ by
    have hJM : Ring.jacobson R ≤ M := Ring.jacobson_le_of_isMaximal M
    obtain ⟨v, e, u, j, -, hec, hu, hj, hva, hae⟩ :=
      Ring.IsSemiregularRing.exists_central_idempotent_decomp a
    have heM : e ∈ M := by
      rw [sub_eq_iff_eq_add.mp hva.symm]; exact M.add_mem (M.mul_mem_left v ha) (hJM hu)
    have har : a * r = (a * r) * e + j * r := by
      have her : e * r = r * e := (Subring.mem_center_iff.mp hec r).symm
      calc a * r = (a * e + j) * r := by rw [← hae]
        _ = a * (e * r) + j * r := by noncomm_ring
        _ = (a * r) * e + j * r := by rw [her, mul_assoc]
    rw [har]; exact M.add_mem (M.mul_mem_left (a * r) heM) (hJM (Ideal.mul_mem_right r _ hj))⟩

/-- Every abelian semiregular ring is right quasi-duo. -/
instance (priority := 100) Ring.IsSemiregularRing.instIsRightQuasiDuo {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] [Ring.IsSemiregularRing R] : Ring.IsRightQuasiDuo R :=
  Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop.mpr inferInstance

/-- **Abelian semiregular quasi-duo theorem**: every abelian semiregular ring is quasi-duo. -/
instance (priority := 100) Ring.IsSemiregularRing.instIsQuasiDuo {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] [Ring.IsSemiregularRing R] : Ring.IsQuasiDuo R where
end QuasiDuoInstances

section LeftQuasiDuoPrimality
variable {R : Type*} [Ring R] [Ring.IsLeftQuasiDuo R]
/-- In a left quasi-duo ring `R`, `R ⧸ M` is a division ring for every maximal left ideal `M`. -/
@[instance_reducible]
noncomputable def Ideal.Quotient.divisionRingOfIsLeftQuasiDuo (M : Ideal R) [M.IsMaximal] :
    DivisionRing (R ⧸ M) :=
  let _ : M.IsTwoSided := Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal M
  Ideal.Quotient.divisionRing M

/-- In a left quasi-duo ring `R`, every maximal left ideal `M` is completely prime. -/
theorem Ideal.mul_mem_iff_of_isMaximal_of_isLeftQuasiDuo (M : Ideal R) [M.IsMaximal] {a b : R} :
    a * b ∈ M ↔ a ∈ M ∨ b ∈ M := by
  let _ : M.IsTwoSided := Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal M
  let _ : DivisionRing (R ⧸ M) := Ideal.Quotient.divisionRing M
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun ha ↦ Ideal.mul_mem_right b M ha) (M.mul_mem_left a)⟩
  have h0 : Ideal.Quotient.mk M a * Ideal.Quotient.mk M b = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hab
  exact (mul_eq_zero.mp h0).imp Ideal.Quotient.eq_zero_iff_mem.mp Ideal.Quotient.eq_zero_iff_mem.mp

/-- In a left quasi-duo ring `R`, every maximal left ideal `M` is two-sided prime. -/
theorem Ideal.isTwoSidedPrime_of_isMaximal_of_isLeftQuasiDuo (M : Ideal R) [M.IsMaximal] :
    M.IsTwoSidedPrime := by
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal M, Ideal.IsMaximal.ne_top ‹_›,
    fun a b hab ↦ (Ideal.mul_mem_iff_of_isMaximal_of_isLeftQuasiDuo M).mp ?_⟩
  simpa only [mul_one] using hab 1
end LeftQuasiDuoPrimality

section RightIdealSemiring
variable {R : Type*} [Semiring R]
/-- Canonical left ideal of `Rᵐᵒᵖ` corresponding to a right ideal `M : Submodule Rᵐᵒᵖ R`. -/
def Submodule.opIdeal (M : Submodule Rᵐᵒᵖ R) : Ideal Rᵐᵒᵖ where
  carrier := MulOpposite.unop ⁻¹' (M : Set R)
  add_mem' ha hb := SetLike.mem_coe.mpr (by rw [MulOpposite.unop_add]; exact M.add_mem ha hb)
  zero_mem' := SetLike.mem_coe.mpr (by rw [MulOpposite.unop_zero]; exact M.zero_mem)
  smul_mem' c x hx := SetLike.mem_coe.mpr <| by
    change (c * x).unop ∈ M
    rw [MulOpposite.unop_mul, ← MulOpposite.smul_eq_mul_unop]; exact M.smul_mem c hx

theorem Submodule.coe_opIdeal (M : Submodule Rᵐᵒᵖ R) :
    (M.opIdeal : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' (M : Set R) := by rfl

@[simp, grind =] theorem Submodule.mem_opIdeal_iff {M : Submodule Rᵐᵒᵖ R} {x : Rᵐᵒᵖ} :
    x ∈ M.opIdeal ↔ x.unop ∈ M := by rfl

/-- An `op`-element `MulOpposite.op r` belongs to `M.opIdeal` iff `r ∈ M`. -/
@[grind =] theorem Submodule.op_mem_opIdeal_iff {M : Submodule Rᵐᵒᵖ R} {r : R} :
    MulOpposite.op r ∈ M.opIdeal ↔ r ∈ M := by rfl

variable (R) in
/-- Order isomorphism identifying right ideals `Submodule Rᵐᵒᵖ R` with left ideals `Ideal Rᵐᵒᵖ`. -/
def Submodule.opIdealOrderIso : Submodule Rᵐᵒᵖ R ≃o Ideal Rᵐᵒᵖ where
  toFun := Submodule.opIdeal
  invFun I :=
    { carrier := MulOpposite.op ⁻¹' (I : Set Rᵐᵒᵖ)
      add_mem' ha hb := SetLike.mem_coe.mpr (by rw [MulOpposite.op_add]; exact I.add_mem ha hb)
      zero_mem' := SetLike.mem_coe.mpr (by rw [MulOpposite.op_zero]; exact I.zero_mem)
      smul_mem' c x hx := SetLike.mem_coe.mpr <| by
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, MulOpposite.op_unop]
        exact I.mul_mem_left c hx }
  left_inv M := by ext x; rfl
  right_inv I := by ext x; change MulOpposite.op x.unop ∈ I ↔ x ∈ I; rw [MulOpposite.op_unop]
  map_rel_iff' {M₁ M₂} := ⟨fun h x hx ↦ h (x := MulOpposite.op x) hx, fun h _ hx ↦ h hx⟩

@[simp, grind =] theorem Submodule.opIdealOrderIso_apply (M : Submodule Rᵐᵒᵖ R) :
    Submodule.opIdealOrderIso R M = M.opIdeal := by rfl

@[simp, grind =] theorem Submodule.mem_opIdealOrderIso_symm_iff {I : Ideal Rᵐᵒᵖ} {r : R} :
    r ∈ (Submodule.opIdealOrderIso R).symm I ↔ MulOpposite.op r ∈ I := by rfl

/-- `Submodule.opIdeal M` is maximal in `Rᵐᵒᵖ` if and only if `IsCoatom M` in `Submodule Rᵐᵒᵖ R`. -/
@[simp, grind =] theorem Submodule.isMaximal_opIdeal_iff {M : Submodule Rᵐᵒᵖ R} :
    M.opIdeal.IsMaximal ↔ IsCoatom M :=
  Ideal.isMaximal_def.trans ((Submodule.opIdealOrderIso R).isCoatom_iff M)

/-- In a right quasi-duo semiring `R`, every maximal right ideal `M` satisfies `R M ⊆ M`. -/
theorem Submodule.mul_mem_left_of_isCoatom_of_isRightQuasiDuo [Ring.IsRightQuasiDuo R]
    {M : Submodule Rᵐᵒᵖ R} (hM : IsCoatom M) (r : R) {m : R} (hm : m ∈ M) : r * m ∈ M := by
  have hmax : M.opIdeal.IsMaximal := Submodule.isMaximal_opIdeal_iff.mpr hM
  have h2 : M.opIdeal.IsTwoSided :=
    @Ring.IsRightQuasiDuo.isTwoSided_of_isMaximal_mop R _ _ M.opIdeal hmax
  exact Submodule.op_mem_opIdeal_iff.mp
    (h2.mul_mem_of_left (MulOpposite.op r) (Submodule.op_mem_opIdeal_iff.mpr hm))

/-- Two-sided `Ideal R` induced by a maximal right ideal `M` of a right quasi-duo semiring `R`. -/
def Submodule.toIdealOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R] (M : Submodule Rᵐᵒᵖ R)
    (hM : IsCoatom M) : Ideal R where
  carrier := (M : Set R)
  add_mem' := M.add_mem
  zero_mem' := M.zero_mem
  smul_mem' r _ hm := Submodule.mul_mem_left_of_isCoatom_of_isRightQuasiDuo hM r hm

theorem Submodule.coe_toIdealOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R] (M : Submodule Rᵐᵒᵖ R)
    (hM : IsCoatom M) : (M.toIdealOfIsRightQuasiDuo hM : Set R) = (M : Set R) := by rfl

@[simp, grind =] theorem Submodule.mem_toIdealOfIsRightQuasiDuo_iff [Ring.IsRightQuasiDuo R]
    {M : Submodule Rᵐᵒᵖ R} {hM : IsCoatom M} {x : R} :
    x ∈ M.toIdealOfIsRightQuasiDuo hM ↔ x ∈ M := by rfl

/-- `Submodule.toIdealOfIsRightQuasiDuo M hM` is a two-sided ideal of `R`. -/
instance Submodule.instIsTwoSidedToIdealOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R]
    (M : Submodule Rᵐᵒᵖ R) (hM : IsCoatom M) : (M.toIdealOfIsRightQuasiDuo hM).IsTwoSided :=
  ⟨fun {a} b ha ↦ Submodule.mem_toIdealOfIsRightQuasiDuo_iff.mpr <| by
    have hsmul : MulOpposite.op b • a ∈ M :=
      M.smul_mem (MulOpposite.op b) (Submodule.mem_toIdealOfIsRightQuasiDuo_iff.mp ha)
    rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hsmul⟩
end RightIdealSemiring

section RightIdealRing
variable {R : Type*} [Ring R]
/-- `x ∈ Ring.jacobson R` iff `x` belongs to every maximal right ideal of `R`. -/
theorem Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ M : Submodule Rᵐᵒᵖ R, IsCoatom M → x ∈ M := by
  rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, Ring.jacobson_eq_sInf_isMaximal,
    Submodule.mem_sInf]
  refine ⟨fun h M hM ↦ Submodule.op_mem_opIdeal_iff.mp
      (h M.opIdeal (Submodule.isMaximal_opIdeal_iff.mpr hM)), fun h I hI ↦ ?_⟩
  have hco : IsCoatom ((Submodule.opIdealOrderIso R).symm I) :=
    ((Submodule.opIdealOrderIso R).symm.isCoatom_iff I).mpr (Ideal.isMaximal_def.mp hI)
  exact Submodule.mem_opIdealOrderIso_symm_iff.mp (h _ hco)

private lemma toIdealOfIsRightQuasiDuo_ne_top [Ring.IsRightQuasiDuo R] (M : Submodule Rᵐᵒᵖ R)
    (hM : IsCoatom M) : M.toIdealOfIsRightQuasiDuo hM ≠ ⊤ := fun htop ↦
  hM.1 <| eq_top_iff.mpr fun r _ ↦ by
    have h1I : (1 : R) ∈ M.toIdealOfIsRightQuasiDuo hM := by rw [htop]; exact Submodule.mem_top
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] using
      M.smul_mem (MulOpposite.op r) (Submodule.mem_toIdealOfIsRightQuasiDuo_iff.mp h1I)

/-- In a right quasi-duo ring `R`, `R ⧸ M.toIdealOfIsRightQuasiDuo hM` is a division ring. -/
@[instance_reducible]
noncomputable def Submodule.divisionRingQuotientOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R]
    (M : Submodule Rᵐᵒᵖ R) (hM : IsCoatom M) :
    DivisionRing (R ⧸ M.toIdealOfIsRightQuasiDuo hM) := by
  let I := M.toIdealOfIsRightQuasiDuo hM
  have _ : M.opIdeal.IsMaximal := Submodule.isMaximal_opIdeal_iff.mpr hM
  have _ : M.opIdeal.IsTwoSided := Ring.IsRightQuasiDuo.isTwoSided_of_isMaximal_mop M.opIdeal
  let _ : DivisionRing (Rᵐᵒᵖ ⧸ M.opIdeal) := Ideal.Quotient.divisionRing M.opIdeal
  let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (toIdealOfIsRightQuasiDuo_ne_top M hM)
  refine DivisionRing.ofIsUnitOrEqZero fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  by_cases hx : x ∈ M
  · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_toIdealOfIsRightQuasiDuo_iff.mpr hx))
  · obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr (show Ideal.Quotient.mk M.opIdeal
        (MulOpposite.op x) ≠ 0 by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Submodule.op_mem_opIdeal_iff]; exact hx)
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : Rᵐᵒᵖ ⧸ M.opIdeal)
    have hmk : ∀ a b : R, MulOpposite.op b * MulOpposite.op a - 1 ∈ M.opIdeal →
        Ideal.Quotient.mk I a * Ideal.Quotient.mk I b = 1 := fun a b hmem ↦ by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_toIdealOfIsRightQuasiDuo_iff]
      simpa only [Submodule.mem_opIdeal_iff, MulOpposite.unop_sub, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_one] using hmem
    refine Or.inl (isUnit_iff_exists.mpr ⟨Ideal.Quotient.mk I y.unop,
      hmk x y.unop ?_, hmk y.unop x ?_⟩) <;>
      rw [MulOpposite.op_unop, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu,
        hy]
    · rw [Units.inv_mul, sub_self]
    · rw [Units.mul_inv, sub_self]

/-- In a right quasi-duo ring `R`, every maximal right ideal `M` is completely prime. -/
theorem Submodule.mul_mem_iff_of_isCoatom_of_isRightQuasiDuo [Ring.IsRightQuasiDuo R]
    {M : Submodule Rᵐᵒᵖ R} (hM : IsCoatom M) {a b : R} : a * b ∈ M ↔ a ∈ M ∨ b ∈ M := by
  let _ : Ring.IsLeftQuasiDuo Rᵐᵒᵖ := Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop.mp ‹_›
  have _ : M.opIdeal.IsMaximal := Submodule.isMaximal_opIdeal_iff.mpr hM
  rw [← Submodule.op_mem_opIdeal_iff, MulOpposite.op_mul,
    Ideal.mul_mem_iff_of_isMaximal_of_isLeftQuasiDuo M.opIdeal,
    Submodule.op_mem_opIdeal_iff, Submodule.op_mem_opIdeal_iff, or_comm]

/-- In a right quasi-duo ring `R`, `M.toIdealOfIsRightQuasiDuo hM` is two-sided prime. -/
theorem Submodule.isTwoSidedPrime_toIdealOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R]
    (M : Submodule Rᵐᵒᵖ R) (hM : IsCoatom M) : (M.toIdealOfIsRightQuasiDuo hM).IsTwoSidedPrime := by
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨inferInstance, toIdealOfIsRightQuasiDuo_ne_top M hM, fun a b hab ↦ ?_⟩
  have hab1 : a * b ∈ M :=
    Submodule.mem_toIdealOfIsRightQuasiDuo_iff.mp (by simpa only [mul_one] using hab 1)
  simpa only [Submodule.mem_toIdealOfIsRightQuasiDuo_iff] using
    (Submodule.mul_mem_iff_of_isCoatom_of_isRightQuasiDuo hM).mp hab1

variable (R) in
/-- `Ring.jacobson R` equals the infimum of `M.toIdealOfIsRightQuasiDuo hM` over maximal right
ideals `M` of a right quasi-duo ring `R`. -/
theorem Ring.jacobson_eq_iInf_toIdealOfIsRightQuasiDuo [Ring.IsRightQuasiDuo R] :
    Ring.jacobson R = ⨅ (M : Submodule Rᵐᵒᵖ R) (hM : IsCoatom M), M.toIdealOfIsRightQuasiDuo hM :=
  SetLike.ext fun _ ↦ by
    simp only [Ring.mem_jacobson_iff_forall_isCoatom_rightIdeal, Submodule.mem_iInf,
      Submodule.mem_toIdealOfIsRightQuasiDuo_iff]
end RightIdealRing

section ComaximalSpanDescent
private lemma submodule_sum_eq_iSup_subtype {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] {ι : Type*} (s : Finset ι) (f : ι → Submodule S M) :
    ∑ i ∈ s, f i = ⨆ i : s, f i.val := by
  classical
  have hsup : ∑ i ∈ s, f i = s.sup f := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => rw [Finset.sum_insert has, Finset.sup_insert, Submodule.add_eq_sup, ih]
  rw [hsup, Finset.sup_eq_iSup]
  exact le_antisymm (iSup₂_le fun i hi ↦ le_iSup (fun j : s ↦ f j.val) ⟨i, hi⟩)
    (iSup_le fun j ↦ le_iSup₂ (f := fun i (_ : i ∈ s) ↦ f i) j.val j.property)

private lemma submodule_exists_sum_of_mem_sum {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] {ι : Type*} (s : Finset ι) (f : ι → Submodule S M) {x : M}
    (hx : x ∈ ∑ i ∈ s, f i) : ∃ y : ι → M, (∀ i ∈ s, y i ∈ f i) ∧ ∑ i ∈ s, y i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
    exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _), hx.symm⟩
  | insert a s has ih =>
    rw [Finset.sum_insert has, Submodule.add_eq_sup, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := ih hv
    refine ⟨Function.update y a u, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simpa only [Function.update_self] using hu
      · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem his has)] using hy i his
    · rw [Finset.sum_insert has, Function.update_self,
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi has) u y]

/-- **Two-sided comaximal span descent (left quasi-duo)**: `⨆ i, R (a i) R = ⊤ → ⨆ i, R (a i) = ⊤`.
-/
theorem Ideal.iSup_span_singleton_eq_top_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsLeftQuasiDuo R] {ι : Type*} {a : ι → R}
    (h : (⨆ i, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) : (⨆ i, Ideal.span {a i}) = ⊤ := by
  by_contra hne
  obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal (⨆ i, Ideal.span {a i}) hne
  have h2 : M.IsTwoSided := @Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal R _ _ M hMmax
  have htop_le : (⨆ i, Ideal.span {a i} * (⊤ : Ideal R)) ≤ M :=
    iSup_le fun i ↦ Ideal.mul_le.mpr fun x hx y _ ↦
      h2.mul_mem_of_left y (hleM (le_iSup (fun j ↦ Ideal.span {a j}) i hx))
  rw [h] at htop_le
  exact hMmax.ne_top (top_le_iff.mp htop_le)

/-- Finite-sum form of two-sided comaximal span descent in a left quasi-duo ring `R`. -/
theorem Ideal.sum_span_singleton_eq_top_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsLeftQuasiDuo R] {ι : Type*} (s : Finset ι) {a : ι → R}
    (h : (∑ i ∈ s, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    (∑ i ∈ s, Ideal.span {a i}) = ⊤ := by
  rw [submodule_sum_eq_iSup_subtype] at h ⊢
  exact Ideal.iSup_span_singleton_eq_top_of_twoSided_eq_top h

/-- Elementwise Bézout identity from finite two-sided comaximality in a left quasi-duo ring `R`. -/
theorem Ideal.exists_sum_mul_eq_one_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsLeftQuasiDuo R] {ι : Type*} (s : Finset ι) {a : ι → R}
    (h : (∑ i ∈ s, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    ∃ c : ι → R, ∑ i ∈ s, c i * a i = 1 := by
  have h1 : (1 : R) ∈ ∑ i ∈ s, Ideal.span ({a i} : Set R) := by
    rw [Ideal.sum_span_singleton_eq_top_of_twoSided_eq_top s h]; exact Submodule.mem_top
  obtain ⟨y, hy_mem, hy_sum⟩ := submodule_exists_sum_of_mem_sum s (fun i ↦ Ideal.span {a i}) h1
  classical
  choose c hc using fun i : s ↦ Ideal.mem_span_singleton'.mp (hy_mem i.val i.property)
  refine ⟨fun i ↦ if hi : i ∈ s then c ⟨i, hi⟩ else 0, ?_⟩
  rw [← hy_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceDIte, hc ⟨i, hi⟩]

private lemma opIdeal_span_singleton {R : Type*} [Semiring R] (r : R) :
    (Submodule.span Rᵐᵒᵖ ({r} : Set R)).opIdeal = Ideal.span {MulOpposite.op r} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_opIdeal_iff.mp hx)
    refine Ideal.mem_span_singleton'.mpr ⟨c, MulOpposite.unop_injective ?_⟩
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.smul_eq_mul_unop] using hc
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.op_mem_opIdeal_iff]
    exact Submodule.mem_span_singleton_self r

private lemma iSup_op_span_twoSided_eq_top {R : Type*} [Ring R] {ι : Type*} {a : ι → R}
    (h : (⨆ i, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    (⨆ i, Ideal.span {MulOpposite.op (a i)} * (⊤ : Ideal Rᵐᵒᵖ)) = ⊤ := by
  let L : Ideal Rᵐᵒᵖ := ⨆ i, Ideal.span {MulOpposite.op (a i)} * (⊤ : Ideal Rᵐᵒᵖ)
  have h2L : L.IsTwoSided := by
    have htop2 : (⊤ : Ideal Rᵐᵒᵖ) * ⊤ = ⊤ := le_antisymm le_top fun x _ ↦ by
      rw [← mul_one x]; exact Submodule.mul_mem_mul trivial trivial
    have heq : L * ⊤ = L :=
      (Ideal.iSup_mul _ ⊤).trans (iSup_congr fun i ↦ by rw [mul_assoc, htop2])
    rw [← heq]; infer_instance
  let K : Ideal R :=
    { carrier := MulOpposite.op ⁻¹' (L : Set Rᵐᵒᵖ)
      add_mem' {x y} hx hy := show MulOpposite.op (x + y) ∈ L by
        rw [MulOpposite.op_add]; exact L.add_mem hx hy
      zero_mem' := show MulOpposite.op (0 : R) ∈ L by rw [MulOpposite.op_zero]; exact L.zero_mem
      smul_mem' r x hx := show MulOpposite.op (r * x) ∈ L by
        rw [MulOpposite.op_mul]; exact h2L.mul_mem_of_left (MulOpposite.op r) hx }
  have hleK : (⨆ i, Ideal.span {a i} * (⊤ : Ideal R)) ≤ K :=
    iSup_le fun i ↦ Ideal.mul_le.mpr fun x hx y _ ↦ by
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      change MulOpposite.op (u * a i * y) ∈ L
      have hop : MulOpposite.op (u * a i * y) =
          (MulOpposite.op y * MulOpposite.op (a i)) * MulOpposite.op u := by
        simp only [MulOpposite.op_mul, mul_assoc]
      rw [hop]
      exact le_iSup (fun j ↦ Ideal.span {MulOpposite.op (a j)} * (⊤ : Ideal Rᵐᵒᵖ)) i
        (Submodule.mul_mem_mul (Ideal.mem_span_singleton'.mpr ⟨MulOpposite.op y, rfl⟩) trivial)
  rw [h] at hleK; exact (Ideal.eq_top_iff_one L).mpr (hleK Submodule.mem_top)

/-- **Two-sided comaximal span descent (right quasi-duo)**. -/
theorem Submodule.iSup_span_singleton_right_eq_top_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsRightQuasiDuo R] {ι : Type*} {a : ι → R}
    (h : (⨆ i, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    (⨆ i, Submodule.span Rᵐᵒᵖ ({a i} : Set R)) = ⊤ := by
  let _ : Ring.IsLeftQuasiDuo Rᵐᵒᵖ := Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop.mp ‹_›
  have hop := Ideal.iSup_span_singleton_eq_top_of_twoSided_eq_top (iSup_op_span_twoSided_eq_top h)
  apply (Submodule.opIdealOrderIso R).injective
  rw [(Submodule.opIdealOrderIso R).map_iSup, (Submodule.opIdealOrderIso R).map_top, ← hop]
  exact iSup_congr fun i ↦ opIdeal_span_singleton (a i)

/-- Finite-sum form of two-sided comaximal span descent in a right quasi-duo ring `R`. -/
theorem Submodule.sum_span_singleton_right_eq_top_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsRightQuasiDuo R] {ι : Type*} (s : Finset ι) {a : ι → R}
    (h : (∑ i ∈ s, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    (∑ i ∈ s, Submodule.span Rᵐᵒᵖ ({a i} : Set R)) = ⊤ := by
  rw [submodule_sum_eq_iSup_subtype] at h ⊢
  exact Submodule.iSup_span_singleton_right_eq_top_of_twoSided_eq_top h

/-- Elementwise right Bézout identity from finite two-sided comaximality in a right quasi-duo ring.
-/
theorem Submodule.exists_sum_mul_right_eq_one_of_twoSided_eq_top {R : Type*} [Ring R]
    [Ring.IsRightQuasiDuo R] {ι : Type*} (s : Finset ι) {a : ι → R}
    (h : (∑ i ∈ s, Ideal.span {a i} * (⊤ : Ideal R)) = ⊤) :
    ∃ d : ι → R, ∑ i ∈ s, a i * d i = 1 := by
  have h1 : (1 : R) ∈ ∑ i ∈ s, Submodule.span Rᵐᵒᵖ ({a i} : Set R) := by
    rw [Submodule.sum_span_singleton_right_eq_top_of_twoSided_eq_top s h]; exact Submodule.mem_top
  obtain ⟨y, hy_mem, hy_sum⟩ :=
    submodule_exists_sum_of_mem_sum s (fun i ↦ Submodule.span Rᵐᵒᵖ ({a i} : Set R)) h1
  classical
  choose c hc using fun i : s ↦ Submodule.mem_span_singleton.mp (hy_mem i.val i.property)
  refine ⟨fun i ↦ if hi : i ∈ s then (c ⟨i, hi⟩).unop else 0, ?_⟩
  rw [← hy_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
    simp only [hi, ↓reduceDIte, ← MulOpposite.smul_eq_mul_unop, hc ⟨i, hi⟩]
end ComaximalSpanDescent

/-! ### 4. Nilpotent-Kernel Split-Retract Theorems -/
section NilpotentKernelHelpers
private lemma surjective_of_comp_eq_id {T R : Type*} [Semiring T] [Semiring R] (π : T →+* R)
    (ι : R →+* T) (hπι : π.comp ι = RingHom.id R) : Function.Surjective π :=
  fun r ↦ ⟨ι r, RingHom.congr_fun hπι r⟩

private lemma map_mem_jacobson_pow {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : ∀ a ∈ Ring.jacobson A, φ a ∈ Ring.jacobson B) (k : ℕ) {x : A}
    (hx : x ∈ Ring.jacobson A ^ k) : φ x ∈ Ring.jacobson B ^ k := by
  induction k generalizing x with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [map_mul]; exact Submodule.mul_mem_mul (ih ha) (hφ b hb)
    · rw [map_add]; exact Submodule.add_mem _ hu hv

private lemma ideal_pow_mono {A : Type*} [Semiring A] {I K : Ideal A} (hIK : I ≤ K) (m : ℕ) :
    I ^ m ≤ K ^ m := by
  induction m with
  | zero => rw [Submodule.pow_zero, Submodule.pow_zero]
  | succ m ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ]
    exact Ideal.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul (ih hx) (hIK hy)

private lemma ideal_pow_mul {A : Type*} [Semiring A] (I : Ideal A) [I.IsTwoSided] (n m : ℕ) :
    I ^ (n * m) = (I ^ n) ^ m := by
  induction m with
  | zero => rw [Nat.mul_zero, Submodule.pow_zero, Submodule.pow_zero]
  | succ m ih => rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, ih, Submodule.pow_succ]

/-- For commuting idempotents `E, D` in `T`, `(E - D) ^ (2 * m + 1) = E - D` for all `m : ℕ`. -/
theorem IsIdempotentElem.sub_pow_two_mul_add_one {T : Type*} [Ring T] {E D : T}
    (hE : IsIdempotentElem E) (hD : IsIdempotentElem D) (hcomm : Commute E D) (m : ℕ) :
    (E - D) ^ (2 * m + 1) = E - D := by
  have hsq : (E - D) * (E - D) = E - 2 * (E * D) + D := by
    calc (E - D) * (E - D) = E * E - E * D - D * E + D * D := by noncomm_ring
      _ = E - 2 * (E * D) + D := by rw [hE.eq, hD.eq, hcomm.symm.eq]; noncomm_ring
  have hcube : (E - D) * ((E - D) * (E - D)) = E - D := by
    rw [hsq]
    have hEED : E * (E * D) = E * D := by rw [← mul_assoc, hE.eq]
    have hDED : D * (E * D) = E * D := by rw [← mul_assoc, hcomm.symm.eq, mul_assoc, hD.eq]
    calc (E - D) * (E - 2 * (E * D) + D)
      _ = E * E - 2 * (E * (E * D)) + E * D - D * E + 2 * (D * (E * D)) - D * D := by noncomm_ring
      _ = E - D := by rw [hE.eq, hD.eq, hEED, hDED, hcomm.symm.eq]; noncomm_ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, pow_two, ih, hcube]
end NilpotentKernelHelpers

section NilpotentKernelRetract
variable {T R : Type*} [Ring T] [Ring R] (π : T →+* R)
/-- For any ring homomorphism `π : T →+* R` with nilpotent `RingHom.ker π`,
`RingHom.ker π ≤ Ring.jacobson T`. -/
theorem RingHom.ker_le_jacobson_of_isNilpotent_ker (hker : IsNilpotent (RingHom.ker π)) :
    RingHom.ker π ≤ Ring.jacobson T := by
  obtain ⟨n, hn⟩ := hker
  refine fun x hx ↦ TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨n, ?_⟩
  have hpow : (y * x) ^ n ∈ RingHom.ker π ^ n :=
    Ideal.pow_mem_pow ((RingHom.ker π).mul_mem_left y hx) n
  rwa [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hpow
variable (ι : R →+* T)
/-- For a split surjection `π : T →+* R` (`π.comp ι = RingHom.id R`) whose kernel lies in
`Ring.jacobson T`, the inverse of `RingHom.quotientJacobsonEquivOfSurjective` sends the class of
`r` to the class of `ι r`. -/
theorem RingHom.quotientJacobsonEquivOfSurjective_symm_mk_of_comp_eq_id
    (hπι : π.comp ι = RingHom.id R) (hsurj : Function.Surjective π)
    (hker : RingHom.ker π ≤ Ring.jacobson T) (r : R) :
    (π.quotientJacobsonEquivOfSurjective hsurj hker).symm
        (Ideal.Quotient.mk (Ring.jacobson R) r) = Ideal.Quotient.mk (Ring.jacobson T) (ι r) :=
  (RingEquiv.symm_apply_eq _).mpr <| by
    rw [quotientJacobsonEquivOfSurjective_mk]
    exact congrArg (Ideal.Quotient.mk (Ring.jacobson R)) (RingHom.congr_fun hπι r).symm

/-- **Semiregular invariance along nilpotent-kernel split retracts**. -/
theorem RingHom.isSemiregularRing_iff_of_retract_of_isNilpotent_ker
    (hπι : π.comp ι = RingHom.id R) (hker : IsNilpotent (RingHom.ker π)) :
    Ring.IsSemiregularRing T ↔ Ring.IsSemiregularRing R := by
  have hsurj : Function.Surjective π := surjective_of_comp_eq_id π ι hπι
  have hle : RingHom.ker π ≤ Ring.jacobson T := π.ker_le_jacobson_of_isNilpotent_ker hker
  let eqv := π.quotientJacobsonEquivOfSurjective hsurj hle
  rw [Ring.isSemiregularRing_iff, Ring.isSemiregularRing_iff, eqv.isVonNeumannRegular_iff]
  refine and_congr_right' ⟨fun hlift e he ↦ ?_, fun hlift E hE ↦ ?_⟩
  · obtain ⟨F, hF, hFe⟩ := hlift (eqv.symm e) (he.map eqv.symm)
    refine ⟨π F, hF.map π, ?_⟩
    rw [← π.quotientJacobsonEquivOfSurjective_mk hsurj hle F, hFe, eqv.apply_symm_apply]
  · obtain ⟨f, hf, hfe⟩ := hlift (eqv E) (hE.map eqv)
    refine ⟨ι f, hf.map ι, eqv.injective ?_⟩
    rw [π.quotientJacobsonEquivOfSurjective_mk hsurj hle (ι f),
      show π (ι f) = f from RingHom.congr_fun hπι f, hfe]

/-- **Semiperfect invariance along nilpotent-kernel split retracts**. -/
theorem RingHom.isSemiperfectRing_iff_of_retract_of_isNilpotent_ker
    (hπι : π.comp ι = RingHom.id R) (hker : IsNilpotent (RingHom.ker π)) :
    TauCeti.IsSemiperfectRing T ↔ TauCeti.IsSemiperfectRing R := by
  have hsurj : Function.Surjective π := surjective_of_comp_eq_id π ι hπι
  have hle : RingHom.ker π ≤ Ring.jacobson T := π.ker_le_jacobson_of_isNilpotent_ker hker
  let eqv := π.quotientJacobsonEquivOfSurjective hsurj hle
  refine ⟨fun hT ↦ ?_, fun hR ↦ ?_⟩
  · refine ⟨eqv.isSemisimpleRing_iff.mp hT.isSemisimpleRing, fun e he ↦ ?_⟩
    obtain ⟨F, hF, hFe⟩ := hT.exists_isIdempotentElem_eq (eqv.symm e) (he.map eqv.symm)
    refine ⟨π F, hF.map π, ?_⟩
    rw [← π.quotientJacobsonEquivOfSurjective_mk hsurj hle F, hFe, eqv.apply_symm_apply]
  · refine ⟨eqv.isSemisimpleRing_iff.mpr hR.isSemisimpleRing, fun E hE ↦ ?_⟩
    obtain ⟨f, hf, hfe⟩ := hR.exists_isIdempotentElem_eq (eqv E) (hE.map eqv)
    refine ⟨ι f, hf.map ι, eqv.injective ?_⟩
    rw [π.quotientJacobsonEquivOfSurjective_mk hsurj hle (ι f),
      show π (ι f) = f from RingHom.congr_fun hπι f, hfe]

/-- **Nilpotence of `Ring.jacobson` along nilpotent-kernel split retracts**. -/
theorem RingHom.isNilpotent_jacobson_iff_of_retract_of_isNilpotent_ker
    (hπι : π.comp ι = RingHom.id R) (hker : IsNilpotent (RingHom.ker π)) :
    IsNilpotent (Ring.jacobson T) ↔ IsNilpotent (Ring.jacobson R) := by
  have hcomap := TauCeti.Ring.comap_jacobson_of_ker_le (surjective_of_comp_eq_id π ι hπι)
    (π.ker_le_jacobson_of_isNilpotent_ker hker)
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [Submodule.zero_eq_bot, eq_bot_iff]; intro r hr
    have hι : ∀ a ∈ Ring.jacobson R, ι a ∈ Ring.jacobson T := fun a ha ↦ by
      rw [← hcomap, Ideal.mem_comap, show π (ι a) = a from RingHom.congr_fun hπι a]; exact ha
    have hmem := map_mem_jacobson_pow ι hι n hr
    rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot, ← show π (ι r) = r from RingHom.congr_fun hπι r, hmem, map_zero]
  · obtain ⟨m, hm⟩ := hker
    have hle_ker : Ring.jacobson T ^ n ≤ RingHom.ker π := fun t ht ↦ by
      have hmem := map_mem_jacobson_pow π
        (fun u hu ↦ Ideal.mem_comap.mp (by rwa [hcomap])) n ht
      rwa [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
    refine ⟨n * m, ?_⟩
    rw [Submodule.zero_eq_bot, eq_bot_iff, ideal_pow_mul, ← Submodule.zero_eq_bot, ← hm]
    exact ideal_pow_mono hle_ker m

/-- **Semiprimary invariance along nilpotent-kernel split retracts**. -/
theorem RingHom.isSemiprimaryRing_iff_of_retract_of_isNilpotent_ker
    (hπι : π.comp ι = RingHom.id R) (hker : IsNilpotent (RingHom.ker π)) :
    IsSemiprimaryRing T ↔ IsSemiprimaryRing R := by
  rw [isSemiprimaryRing_iff, isSemiprimaryRing_iff,
    (π.quotientJacobsonEquivOfSurjective (surjective_of_comp_eq_id π ι hπι)
      (π.ker_le_jacobson_of_isNilpotent_ker hker)).isSemisimpleRing_iff,
    π.isNilpotent_jacobson_iff_of_retract_of_isNilpotent_ker ι hπι hker]

/-- **Abelian invariance along center-preserving nilpotent-kernel split retracts**. -/
theorem RingHom.isIdempotentCentral_iff_of_retract_of_isNilpotent_ker
    (hπι : π.comp ι = RingHom.id R) (hker : IsNilpotent (RingHom.ker π))
    (hcentral : ∀ r ∈ Subring.center R, ι r ∈ Subring.center T) :
    Ring.IsIdempotentCentral T ↔ Ring.IsIdempotentCentral R := by
  refine ⟨fun hT ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun x ↦ ?_⟩,
    fun hR ↦ ⟨fun {E} hE ↦ ?_⟩⟩
  · have hcommT : ι x * ι e = ι e * ι x :=
      Subsemiring.mem_center_iff.mp (hT.mem_center_of_isIdempotentElem (he.map ι)) (ι x)
    simpa only [← map_mul, show ∀ y : R, π (ι y) = y from RingHom.congr_fun hπι] using
      congrArg π hcommT
  · obtain ⟨m, hm⟩ := hker
    have hD_cent : ι (π E) ∈ Subring.center T :=
      hcentral (π E) (@Ring.IsIdempotentCentral.mem_subring_center R _ hR _ (hE.map π))
    let D : T := ι (π E)
    have hcomm : Commute E D := Subring.mem_center_iff.mp hD_cent E
    have hsub_ker : E - D ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, show π (ι (π E)) = π E from RingHom.congr_fun hπι (π E),
        sub_self]
    have hpow_zero : (E - D) ^ m = 0 := by
      have hmem : (E - D) ^ m ∈ RingHom.ker π ^ m := Ideal.pow_mem_pow hsub_ker m
      rwa [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
    have hED_eq : E = D := sub_eq_zero.mp <| by
      rw [← hE.sub_pow_two_mul_add_one ((hE.map π).map ι) hcomm m,
        show 2 * m + 1 = m + (m + 1) by omega, pow_add, hpow_zero, zero_mul]
    rw [hED_eq]; exact Subsemiring.mem_center_iff.mpr (Subring.mem_center_iff.mp hD_cent)
end NilpotentKernelRetract

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/
section SeparationWitnesses
/-- The countable product `ℕ → ℚ` is semiregular. -/
theorem Ring.isSemiregularRing_nat_fun_rat : Ring.IsSemiregularRing (ℕ → ℚ) := inferInstance

/-- The countable product `ℕ → ℚ` is quasi-duo. -/
theorem Ring.isQuasiDuo_nat_fun_rat : Ring.IsQuasiDuo (ℕ → ℚ) := inferInstance

/-- The countable product `ℕ → ℚ` is not semiperfect. -/
theorem Ring.not_isSemiperfectRing_nat_fun_rat : ¬ TauCeti.IsSemiperfectRing (ℕ → ℚ) :=
  fun hsp ↦ Ring.not_isSemisimpleRing_nat_fun_rat <|
    (isSemisimpleRing_iff_isSemiperfectRing_and_jacobson_eq_bot (ℕ → ℚ)).mpr
      ⟨hsp, Ring.jacobson_nat_fun_rat_eq_bot⟩

/-- The countable product `ℕ → ℚ` is not semiprimary. -/
theorem Ring.not_isSemiprimaryRing_nat_fun_rat : ¬ IsSemiprimaryRing (ℕ → ℚ) :=
  fun hprim ↦ Ring.not_isSemiperfectRing_nat_fun_rat
    (@TauCeti.IsSemiperfectRing.of_isSemiprimaryRing (ℕ → ℚ) _ hprim)

/-- `[Nontrivial]` witness `ℕ → ℚ`: von Neumann regular and semiregular, not semiperfect. -/
theorem Ring.semiregular_not_semiperfect_witness_nat_fun_rat :
    Nontrivial (ℕ → ℚ) ∧ Ring.IsIdempotentCentral (ℕ → ℚ) ∧ Ring.IsQuasiDuo (ℕ → ℚ) ∧
      Ring.IsVonNeumannRegular (ℕ → ℚ) ∧ Ring.IsSemiregularRing (ℕ → ℚ) ∧
      ¬ TauCeti.IsSemiperfectRing (ℕ → ℚ) ∧ ¬ IsSemiprimaryRing (ℕ → ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Ring.not_isSemiperfectRing_nat_fun_rat, Ring.not_isSemiprimaryRing_nat_fun_rat⟩

/-- The finite ring `ZMod 4` is semiregular. -/
theorem Ring.isSemiregularRing_zmod_four : Ring.IsSemiregularRing (ZMod 4) := inferInstance

/-- The finite ring `ZMod 4` is quasi-duo. -/
theorem Ring.isQuasiDuo_zmod_four : Ring.IsQuasiDuo (ZMod 4) := inferInstance

/-- `[Nontrivial]` witness `ZMod 4`: abelian semiprimary and semiregular, not regular. -/
theorem Ring.semiregular_not_vonNeumannRegular_witness_zmod_four :
    Nontrivial (ZMod 4) ∧ Ring.IsIdempotentCentral (ZMod 4) ∧ Ring.IsQuasiDuo (ZMod 4) ∧
      IsSemiprimaryRing (ZMod 4) ∧ TauCeti.IsSemiperfectRing (ZMod 4) ∧
      Ring.IsSemiregularRing (ZMod 4) ∧ ¬ Ring.IsVonNeumannRegular (ZMod 4) :=
  have : Fact (1 < 4) := ⟨by decide⟩
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Ring.not_isVonNeumannRegular_zmod_four⟩

/-- The ring of integers `ℤ` is quasi-duo. -/
theorem Ring.isQuasiDuo_int : Ring.IsQuasiDuo ℤ := inferInstance

/-- The ring of integers `ℤ` is not semiregular. -/
theorem Int.not_isSemiregularRing : ¬ Ring.IsSemiregularRing ℤ :=
  fun hsr ↦ Int.not_isExchangeRing (@Ring.IsSemiregularRing.instIsExchangeRing ℤ _ hsr)

/-- `[Nontrivial]` witness `ℤ`: commutative and quasi-duo, neither exchange nor semiregular. -/
theorem Ring.quasiDuo_not_semiregular_witness_int :
    Nontrivial ℤ ∧ Ring.IsIdempotentCentral ℤ ∧ Ring.IsQuasiDuo ℤ ∧
      ¬ Ring.IsExchangeRing ℤ ∧ ¬ Ring.IsSemiregularRing ℤ :=
  ⟨inferInstance, inferInstance, inferInstance, Int.not_isExchangeRing, Int.not_isSemiregularRing⟩

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is semiregular. -/
theorem Matrix.isSemiregularRing_fin_two_rat :
    Ring.IsSemiregularRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not left quasi-duo. -/
theorem Matrix.not_isLeftQuasiDuo_fin_two_rat :
    ¬ Ring.IsLeftQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) := fun hlqd ↦ by
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let L : Ideal (Matrix (Fin 2) (Fin 2) ℚ) := Ideal.span {E₀₀}
  have hL_ne_top : L ≠ ⊤ := fun htop ↦ by
    have h1L : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ L := by rw [htop]; exact Submodule.mem_top
    obtain ⟨A, hA⟩ := Ideal.mem_span_singleton'.mp h1L
    have hentry := congrFun (congrFun hA 1) 1
    have hmul0 : (A * E₀₀) 1 1 = 0 := by simp [E₀₀, Matrix.mul_apply]
    rw [hmul0, Matrix.one_apply_eq] at hentry; exact zero_ne_one hentry
  obtain ⟨M, hMmax, hLM⟩ := Ideal.exists_le_maximal L hL_ne_top
  have h2 : M.IsTwoSided := @hlqd.isTwoSided_of_isMaximal M hMmax
  have hE₀₀ : E₀₀ ∈ M := hLM (Ideal.mem_span_singleton_self E₀₀)
  have hE₁₁ : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ M := by
    have heq : (Matrix.single 1 0 (1 : ℚ) * E₀₀) * Matrix.single 0 1 1 = Matrix.single 1 1 1 := by
      dsimp [E₀₀]
      rw [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_same, one_mul]
    rw [← heq]; exact h2.mul_mem_of_left _ (M.mul_mem_left _ hE₀₀)
  have hsum : E₀₀ + Matrix.single 1 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀]
  have h1M : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ M := by rw [← hsum]; exact M.add_mem hE₀₀ hE₁₁
  exact hMmax.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not abelian. -/
theorem Matrix.not_isIdempotentCentral_fin_two_rat :
    ¬ Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun hab ↦ Matrix.not_isLeftQuasiDuo_fin_two_rat
    (@Ring.IsSemiregularRing.instIsLeftQuasiDuo _ _ hab inferInstance)

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not right quasi-duo. -/
theorem Matrix.not_isRightQuasiDuo_fin_two_rat :
    ¬ Ring.IsRightQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [Ring.isRightQuasiDuo_iff_isLeftQuasiDuo_mop,
    ← (Matrix.transposeRingEquiv (Fin 2) ℚ).isLeftQuasiDuo_iff]
  exact Matrix.not_isLeftQuasiDuo_fin_two_rat

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is not quasi-duo. -/
theorem Matrix.not_isQuasiDuo_fin_two_rat : ¬ Ring.IsQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun hqd ↦ Matrix.not_isLeftQuasiDuo_fin_two_rat hqd.toIsLeftQuasiDuo

/-- `[Nontrivial]` witness `Matrix (Fin 2) (Fin 2) ℚ`: semisimple and semiregular, not quasi-duo. -/
theorem Matrix.semisimple_not_quasiDuo_witness_fin_two_rat :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧ IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.IsVonNeumannRegular (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSemiprimaryRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      TauCeti.IsSemiperfectRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Ring.IsSemiregularRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsIdempotentCentral (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsLeftQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsRightQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ¬ Ring.IsQuasiDuo (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance,
    ((isSemisimpleRing_iff_isSemiprimaryRing_and_jacobson_eq_bot _).mp inferInstance).1,
    ((isSemisimpleRing_iff_isSemiperfectRing_and_jacobson_eq_bot _).mp inferInstance).1,
    inferInstance, Matrix.not_isIdempotentCentral_fin_two_rat,
    Matrix.not_isLeftQuasiDuo_fin_two_rat, Matrix.not_isRightQuasiDuo_fin_two_rat,
    Matrix.not_isQuasiDuo_fin_two_rat⟩
end SeparationWitnesses

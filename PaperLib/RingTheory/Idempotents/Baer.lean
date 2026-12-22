module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator

/-!
# Baer, p.p., p.q.-Baer, Semicentral Idempotent, and Property `(a.c.)` Rings

This module develops reusable noncommutative ring-theoretic infrastructure for left and right
semicentral idempotents, Baer rings, right and left p.p. (Rickart) rings, right and left
principally quasi-Baer (p.q.-Baer) rings, and Hong--Kim--Lee--Nielsen Property `(a.c.)` (see
`PaperLib.RingTheory.Idempotents.BaerWitnesses` for concrete matrix, modular, and subring
witnesses):

* **Left and right semicentral idempotents**: `Ring.IsLeftSemicentral` (`e² = e` and
  `∀ r, r * e = e * r * e`) and `Ring.IsRightSemicentral` (`e² = e` and `∀ r, e * r = e * r * e`),
  opposite-ring duality (`Ring.op_isLeftSemicentral_iff`, `Ring.op_isRightSemicentral_iff`),
  centrality bridges (`Ring.IsLeftSemicentral.of_mem_center`,
  `Ring.IsRightSemicentral.of_mem_center`, `Ring.isLeftSemicentral_iff_isIdempotentElem`,
  `Ring.isRightSemicentral_iff_isIdempotentElem`), and Birkenmeier--Kim--Park multiplicative
  closure and principal ideal intersection laws (`Ring.IsLeftSemicentral.mul`,
  `Ring.IsLeftSemicentral.span_op_inf`, `Ring.IsLeftSemicentral.list_prod`,
  `Ring.IsLeftSemicentral.iInf_span_op_list`, and right-sided duals).
* **Baer, p.p., and p.q.-Baer rings**: `Ring.IsBaer`, `Ring.IsRightPP`, `Ring.IsLeftPP`,
  `Ring.IsRightPQBaer`, and `Ring.IsLeftPQBaer`; Kaplansky's left--right symmetry for Baer rings
  (`Ring.isBaer_mulOpposite_iff`, `Ring.IsBaer.exists_isIdempotentElem_leftAnnihilator`) and
  opposite dualities for p.p. and p.q.-Baer rings; semicentral idempotent generators for
  p.q.-Baer rings (`Ring.IsRightPQBaer.exists_isLeftSemicentral`,
  `Ring.IsLeftPQBaer.exists_isRightSemicentral`); hierarchy implications and abelian
  p.p.-to-p.q.-Baer bridges (`Ring.IsRightPP.toIsRightPQBaer_of_isIdempotentCentral`,
  `Ring.IsLeftPP.toIsLeftPQBaer_of_isIdempotentCentral`); `IsDomain` instances; product closure
  (`Ring.isBaer_prod`), Mewborn's idempotent criteria
  (`Ring.isBaer_of_ringHom_injective_of_idempotents`, `Ring.isBaer_of_idempotents_subset`),
  reducedness (`Ring.IsBaer.isReduced`), and commutative annihilator specializations
  (`Ring.isBaer_iff_of_commRing`, `Ring.IsBaer.exists_idempotent_annihilator`,
  `Ring.isBaer_iff_annihilator_of_commRing`,
  `Ring.IsBaer.add_annihilatorIdempotent_mem_nonZeroDivisors`).
* **Property `(a.c.)` and Malki--Louzari criteria**: `Ring.HasRightAnnihilatorCondition` and
  `Ring.HasLeftAnnihilatorCondition`, element-multiple characterizations
  (`Ring.hasRightAnnihilatorCondition_iff_mul_right`,
  `Ring.hasLeftAnnihilatorCondition_iff_mul_left`), opposite duality, Malki--Louzari (2024)
  Propositions 2.1 and 2.3 (`Ring.IsRightPQBaer.toHasRightAnnihilatorCondition`,
  `Ring.IsLeftPQBaer.toHasLeftAnnihilatorCondition`,
  `Ring.IsRightPP.toHasRightAnnihilatorCondition_of_isIdempotentCentral`,
  `Ring.IsLeftPP.toHasLeftAnnihilatorCondition_of_isIdempotentCentral`), and `RingEquiv`
  invariance across all seven ring classes.

## Main declarations

* `Ring.mem_span_singleton_op_iff_mul_eq_self`, `Ring.IsLeftSemicentral`,
  `Ring.IsRightSemicentral`, `Ring.isLeftSemicentral_def`, `Ring.isLeftSemicentral_iff`,
  `Ring.isRightSemicentral_def`, `Ring.isRightSemicentral_iff`,
  `Ring.op_isLeftSemicentral_iff`, `Ring.op_isRightSemicentral_iff`,
  `Ring.IsLeftSemicentral.of_mem_center`, `Ring.IsRightSemicentral.of_mem_center`,
  `Ring.isLeftSemicentral_iff_isIdempotentElem`, `Ring.isRightSemicentral_iff_isIdempotentElem`,
  `Ring.IsLeftSemicentral.mul`, `Ring.IsRightSemicentral.mul`,
  `Ring.IsLeftSemicentral.span_op_inf`, `Ring.IsRightSemicentral.span_inf`,
  `Ring.IsLeftSemicentral.list_prod`, `Ring.IsLeftSemicentral.iInf_span_op_list`,
  `Ring.IsRightSemicentral.list_prod`, `Ring.IsRightSemicentral.iInf_span_list`.
* `Ring.IsBaer`, `Ring.IsRightPP`, `Ring.IsLeftPP`, `Ring.IsRightPQBaer`, `Ring.IsLeftPQBaer`,
  `Ring.isBaer_iff`, `Ring.isRightPP_iff`, `Ring.isLeftPP_iff`, `Ring.isRightPQBaer_iff`,
  `Ring.isLeftPQBaer_iff`, `Ring.IsBaer.exists_isIdempotentElem_rightAnnihilator_all`,
  `Ring.isBaer_mulOpposite_iff`, `Ring.IsBaer.exists_isIdempotentElem_leftAnnihilator`,
  `Ring.isLeftPP_iff_isRightPP_mulOpposite`, `Ring.isLeftPQBaer_iff_isRightPQBaer_mulOpposite`,
  `Ring.IsRightPQBaer.exists_isLeftSemicentral`, `Ring.IsLeftPQBaer.exists_isRightSemicentral`,
  `Ring.IsBaer.toIsRightPQBaer`, `Ring.IsBaer.toIsLeftPQBaer`, `Ring.IsBaer.toIsRightPP`,
  `Ring.IsBaer.toIsLeftPP`, `Ring.IsRightPP.toIsRightPQBaer_of_isIdempotentCentral`,
  `Ring.IsLeftPP.toIsLeftPQBaer_of_isIdempotentCentral`, `Ring.IsBaer.of_isDomain`,
  `Ring.IsRightPP.of_isDomain`, `Ring.IsLeftPP.of_isDomain`,
  `Ring.isBaer_prod`, `Ring.isBaer_of_ringHom_injective_of_idempotents`,
  `Ring.isBaer_of_idempotents_subset`, `Ring.IsBaer.isReduced`,
  `Ring.isBaer_iff_of_commRing`, `Ring.IsBaer.exists_idempotent_annihilator`,
  `Ring.isBaer_iff_annihilator_of_commRing`,
  `Ring.IsBaer.add_annihilatorIdempotent_mem_nonZeroDivisors`,
  `Ring.isBaer_prod_int`, `Ring.not_isDomain_prod_int`,
  `Ring.HasRightAnnihilatorCondition`, `Ring.HasLeftAnnihilatorCondition`,
  `Ring.hasRightAnnihilatorCondition_iff`, `Ring.hasLeftAnnihilatorCondition_iff`,
  `Ring.hasRightAnnihilatorCondition_iff_mul_right`,
  `Ring.hasLeftAnnihilatorCondition_iff_mul_left`,
  `Ring.hasLeftAnnihilatorCondition_iff_hasRightAnnihilatorCondition_mulOpposite`,
  `Ring.IsRightPQBaer.toHasRightAnnihilatorCondition`,
  `Ring.IsLeftPQBaer.toHasLeftAnnihilatorCondition`, `Ring.IsBaer.toHasRightAnnihilatorCondition`,
  `Ring.IsBaer.toHasLeftAnnihilatorCondition`,
  `Ring.IsRightPP.toHasRightAnnihilatorCondition_of_isIdempotentCentral`,
  `Ring.IsLeftPP.toHasLeftAnnihilatorCondition_of_isIdempotentCentral`, `RingEquiv.isBaer_iff`,
  `RingEquiv.isRightPP_iff`, `RingEquiv.isLeftPP_iff`, `RingEquiv.isRightPQBaer_iff`,
  `RingEquiv.isLeftPQBaer_iff`, `RingEquiv.hasRightAnnihilatorCondition_iff`,
  `RingEquiv.hasLeftAnnihilatorCondition_iff`.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Ring

/-! ### Left and Right Semicentral Idempotents -/

section Semicentral

variable {R : Type*} [Ring R]

/-- Membership in the principal right ideal generated by an idempotent `e` is characterized by
left absorption `e * x = x`. -/
theorem mem_span_singleton_op_iff_mul_eq_self {e : R} (he : IsIdempotentElem e) {x : R} :
    x ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) ↔ e * x = x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun hx ↦ ⟨MulOpposite.op x, by simpa using hx⟩⟩
  rintro ⟨q, rfl⟩
  rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, he.eq]

private theorem span_singleton_op_one : Submodule.span Rᵐᵒᵖ ({(1 : R)} : Set R) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    (mem_span_singleton_op_iff_mul_eq_self IsIdempotentElem.one).mpr (one_mul x)

private theorem biInf_cons {α β : Type*} [CompleteLattice α] (a : β) (l : List β) (f : β → α) :
    (⨅ x ∈ a :: l, f x) = f a ⊓ ⨅ x ∈ l, f x := by
  refine le_antisymm (le_inf (iInf₂_le a List.mem_cons_self)
      (le_iInf₂ fun x hx ↦ iInf₂_le x (List.mem_cons_of_mem a hx)))
    (le_iInf₂ fun x hx ↦ ?_)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact inf_le_left
  · exact inf_le_right.trans (iInf₂_le x hx)

/-- An element `e : R` is a **left semicentral idempotent** if `e * e = e` and `r * e = e * r * e`
for every `r : R` (equivalently, `R e ⊆ e R`). -/
@[expose] def IsLeftSemicentral (e : R) : Prop :=
  IsIdempotentElem e ∧ ∀ r : R, r * e = e * r * e

/-- An element `e : R` is a **right semicentral idempotent** if `e * e = e` and `e * r = e * r * e`
for every `r : R` (equivalently, `e R ⊆ R e`). -/
@[expose] def IsRightSemicentral (e : R) : Prop :=
  IsIdempotentElem e ∧ ∀ r : R, e * r = e * r * e

/-- Definitional unfolding of `Ring.IsLeftSemicentral`. -/
theorem isLeftSemicentral_def (e : R) :
    IsLeftSemicentral e = (IsIdempotentElem e ∧ ∀ r : R, r * e = e * r * e) := rfl

/-- Unfolding equivalence for `Ring.IsLeftSemicentral`. -/
@[simp, grind =] theorem isLeftSemicentral_iff {e : R} :
    IsLeftSemicentral e ↔ IsIdempotentElem e ∧ ∀ r : R, r * e = e * r * e := Iff.rfl

/-- Definitional unfolding of `Ring.IsRightSemicentral`. -/
theorem isRightSemicentral_def (e : R) :
    IsRightSemicentral e = (IsIdempotentElem e ∧ ∀ r : R, e * r = e * r * e) := rfl

/-- Unfolding equivalence for `Ring.IsRightSemicentral`. -/
@[simp, grind =] theorem isRightSemicentral_iff {e : R} :
    IsRightSemicentral e ↔ IsIdempotentElem e ∧ ∀ r : R, e * r = e * r * e := Iff.rfl

/-- A left semicentral idempotent is idempotent. -/
theorem IsLeftSemicentral.isIdempotentElem {e : R} (he : IsLeftSemicentral e) :
    IsIdempotentElem e := he.1

/-- Left semicentrality identity `r * e = e * r * e`. -/
theorem IsLeftSemicentral.mul_eq {e : R} (he : IsLeftSemicentral e) (r : R) :
    r * e = e * r * e := he.2 r

/-- A right semicentral idempotent is idempotent. -/
theorem IsRightSemicentral.isIdempotentElem {e : R} (he : IsRightSemicentral e) :
    IsIdempotentElem e := he.1

/-- Right semicentrality identity `e * r = e * r * e`. -/
theorem IsRightSemicentral.mul_eq {e : R} (he : IsRightSemicentral e) (r : R) :
    e * r = e * r * e := he.2 r

/-- `0` is left semicentral. -/
theorem isLeftSemicentral_zero : IsLeftSemicentral (0 : R) :=
  ⟨IsIdempotentElem.zero, fun _ ↦ by simp⟩

/-- `0` is right semicentral. -/
theorem isRightSemicentral_zero : IsRightSemicentral (0 : R) :=
  ⟨IsIdempotentElem.zero, fun _ ↦ by simp⟩

/-- `1` is left semicentral. -/
theorem isLeftSemicentral_one : IsLeftSemicentral (1 : R) :=
  ⟨IsIdempotentElem.one, fun _ ↦ by simp⟩

/-- `1` is right semicentral. -/
theorem isRightSemicentral_one : IsRightSemicentral (1 : R) :=
  ⟨IsIdempotentElem.one, fun _ ↦ by simp⟩

/-- Peirce vanishing characterization of left semicentral idempotents: `e` is left semicentral if
and only if `e` is idempotent and `(1 - e) * r * e = 0` for all `r : R`. -/
theorem isLeftSemicentral_iff_one_sub_mul_eq_zero {e : R} :
    IsLeftSemicentral e ↔ IsIdempotentElem e ∧ ∀ r : R, (1 - e) * r * e = 0 :=
  and_congr_right fun _ ↦ forall_congr' fun r ↦ by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero, eq_comm]

/-- Peirce vanishing characterization of right semicentral idempotents: `e` is right semicentral if
and only if `e` is idempotent and `e * r * (1 - e) = 0` for all `r : R`. -/
theorem isRightSemicentral_iff_mul_one_sub_eq_zero {e : R} :
    IsRightSemicentral e ↔ IsIdempotentElem e ∧ ∀ r : R, e * r * (1 - e) = 0 :=
  and_congr_right fun _ ↦ forall_congr' fun r ↦ by rw [mul_sub, mul_one, sub_eq_zero, eq_comm]

/-- Complement duality: `e` is left semicentral if and only if `1 - e` is right semicentral. -/
theorem isLeftSemicentral_iff_isRightSemicentral_one_sub {e : R} :
    IsLeftSemicentral e ↔ IsRightSemicentral (1 - e) := by
  rw [isLeftSemicentral_iff_one_sub_mul_eq_zero, isRightSemicentral_iff_mul_one_sub_eq_zero,
    sub_sub_cancel]
  exact and_congr ⟨IsIdempotentElem.one_sub, fun h ↦ by simpa using h.one_sub⟩
    (forall_congr' fun r ↦ by rw [mul_assoc])

/-- If `e` is left semicentral, then `1 - e` is right semicentral. -/
theorem IsLeftSemicentral.isRightSemicentral_one_sub {e : R} (he : IsLeftSemicentral e) :
    IsRightSemicentral (1 - e) :=
  isLeftSemicentral_iff_isRightSemicentral_one_sub.mp he

/-- If `e` is right semicentral, then `1 - e` is left semicentral. -/
theorem IsRightSemicentral.isLeftSemicentral_one_sub {e : R} (he : IsRightSemicentral e) :
    IsLeftSemicentral (1 - e) :=
  isLeftSemicentral_iff_isRightSemicentral_one_sub.mpr (by simpa using he)

/-- Opposite-ring duality: `MulOpposite.op e` is left semicentral in `Rᵐᵒᵖ` if and only if `e`
is right semicentral in `R`. -/
theorem op_isLeftSemicentral_iff {e : R} :
    IsLeftSemicentral (MulOpposite.op e) ↔ IsRightSemicentral e := by
  simp only [isLeftSemicentral_iff, isRightSemicentral_iff]
  refine and_congr ⟨fun h ↦ MulOpposite.op_injective h, fun h ↦ congrArg MulOpposite.op h⟩
    ⟨fun h r ↦ MulOpposite.op_injective ?_, fun h r ↦ MulOpposite.unop_injective ?_⟩
  · simpa [← MulOpposite.op_mul, mul_assoc] using h (MulOpposite.op r)
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [← mul_assoc, ← h r.unop]

/-- Opposite-ring duality: `MulOpposite.op e` is right semicentral in `Rᵐᵒᵖ` if and only if `e`
is left semicentral in `R`. -/
theorem op_isRightSemicentral_iff {e : R} :
    IsRightSemicentral (MulOpposite.op e) ↔ IsLeftSemicentral e := by
  simp only [isRightSemicentral_iff, isLeftSemicentral_iff]
  refine and_congr ⟨fun h ↦ MulOpposite.op_injective h, fun h ↦ congrArg MulOpposite.op h⟩
    ⟨fun h r ↦ MulOpposite.op_injective ?_, fun h r ↦ MulOpposite.unop_injective ?_⟩
  · simpa [← MulOpposite.op_mul, mul_assoc] using h (MulOpposite.op r)
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
    rw [← mul_assoc, ← h r.unop]

/-- Every central idempotent is left semicentral. -/
theorem IsLeftSemicentral.of_mem_center {e : R} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center R) : IsLeftSemicentral e :=
  ⟨he, fun r ↦ by
    conv_lhs => rw [Subring.mem_center_iff.mp hc r]
    rw [← Subring.mem_center_iff.mp hc r, mul_assoc, he.eq]⟩

/-- Every central idempotent is right semicentral. -/
theorem IsRightSemicentral.of_mem_center {e : R} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center R) : IsRightSemicentral e :=
  ⟨he, fun r ↦ by
    rw [← Subring.mem_center_iff.mp hc r, mul_assoc, he.eq, Subring.mem_center_iff.mp hc r]⟩

/-- Over an abelian (`Ring.IsIdempotentCentral`) ring, left semicentrality coincides with
idempotence. -/
theorem isLeftSemicentral_iff_isIdempotentElem [Ring.IsIdempotentCentral R] {e : R} :
    IsLeftSemicentral e ↔ IsIdempotentElem e :=
  ⟨fun h ↦ h.isIdempotentElem,
    fun he ↦ IsLeftSemicentral.of_mem_center he (IsIdempotentCentral.mem_subring_center he)⟩

/-- Over an abelian (`Ring.IsIdempotentCentral`) ring, right semicentrality coincides with
idempotence. -/
theorem isRightSemicentral_iff_isIdempotentElem [Ring.IsIdempotentCentral R] {e : R} :
    IsRightSemicentral e ↔ IsIdempotentElem e :=
  ⟨fun h ↦ h.isIdempotentElem,
    fun he ↦ IsRightSemicentral.of_mem_center he (IsIdempotentCentral.mem_subring_center he)⟩

/-- **Birkenmeier--Kim--Park multiplicative closure**: the product `e₁ * e₂` of two left
semicentral idempotents is again a left semicentral idempotent. -/
theorem IsLeftSemicentral.mul {e₁ e₂ : R} (he₁ : IsLeftSemicentral e₁)
    (he₂ : IsLeftSemicentral e₂) : IsLeftSemicentral (e₁ * e₂) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · calc (e₁ * e₂) * (e₁ * e₂) = e₁ * (e₂ * e₁ * e₂) := by simp only [mul_assoc]
      _ = e₁ * (e₁ * e₂) := by rw [← he₂.mul_eq e₁]
      _ = (e₁ * e₁) * e₂ := (mul_assoc e₁ e₁ e₂).symm
      _ = e₁ * e₂ := by rw [he₁.isIdempotentElem.eq]
  · calc r * (e₁ * e₂) = (r * e₁) * e₂ := (mul_assoc r e₁ e₂).symm
      _ = (e₁ * r * e₁) * e₂ := by rw [he₁.mul_eq r]
      _ = e₁ * ((r * e₁) * e₂) := by simp only [mul_assoc]
      _ = e₁ * (e₂ * (r * e₁) * e₂) := by rw [he₂.mul_eq (r * e₁)]
      _ = (e₁ * e₂) * r * (e₁ * e₂) := by simp only [mul_assoc]

/-- **Birkenmeier--Kim--Park multiplicative closure**: the product `e₁ * e₂` of two right
semicentral idempotents is again a right semicentral idempotent. -/
theorem IsRightSemicentral.mul {e₁ e₂ : R} (he₁ : IsRightSemicentral e₁)
    (he₂ : IsRightSemicentral e₂) : IsRightSemicentral (e₁ * e₂) := by
  refine ⟨?_, fun r ↦ ?_⟩
  · calc (e₁ * e₂) * (e₁ * e₂) = (e₁ * e₂ * e₁) * e₂ := by simp only [mul_assoc]
      _ = (e₁ * e₂) * e₂ := by rw [← he₁.mul_eq e₂]
      _ = e₁ * (e₂ * e₂) := mul_assoc e₁ e₂ e₂
      _ = e₁ * e₂ := by rw [he₂.isIdempotentElem.eq]
  · calc (e₁ * e₂) * r = e₁ * (e₂ * r) := mul_assoc e₁ e₂ r
      _ = e₁ * (e₂ * r * e₂) := by conv_lhs => rw [he₂.mul_eq r]
      _ = (e₁ * (e₂ * r)) * e₂ := (mul_assoc e₁ (e₂ * r) e₂).symm
      _ = (e₁ * (e₂ * r) * e₁) * e₂ := by conv_lhs => rw [he₁.mul_eq (e₂ * r)]
      _ = (e₁ * e₂) * r * (e₁ * e₂) := by simp only [mul_assoc]

/-- **Birkenmeier--Kim--Park intersection law** for principal right ideals generated by left
semicentral idempotents: `e₁ R ⊓ e₂ R = (e₁ * e₂) R`. -/
theorem IsLeftSemicentral.span_op_inf {e₁ e₂ : R} (he₁ : IsLeftSemicentral e₁)
    (he₂ : IsLeftSemicentral e₂) :
    (Submodule.span Rᵐᵒᵖ {e₁} ⊓ Submodule.span Rᵐᵒᵖ {e₂} : Submodule Rᵐᵒᵖ R) =
      Submodule.span Rᵐᵒᵖ {e₁ * e₂} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · intro x ⟨hx₁, hx₂⟩
    simp only [SetLike.mem_coe] at hx₁ hx₂ ⊢
    rw [mem_span_singleton_op_iff_mul_eq_self he₁.isIdempotentElem] at hx₁
    rw [mem_span_singleton_op_iff_mul_eq_self he₂.isIdempotentElem] at hx₂
    rw [mem_span_singleton_op_iff_mul_eq_self (he₁.mul he₂).isIdempotentElem, mul_assoc, hx₂, hx₁]
  · simp only [Submodule.mem_inf, SetLike.mem_coe,
      mem_span_singleton_op_iff_mul_eq_self he₁.isIdempotentElem,
      mem_span_singleton_op_iff_mul_eq_self he₂.isIdempotentElem]
    exact ⟨by rw [← mul_assoc, he₁.isIdempotentElem.eq], by rw [← mul_assoc, ← he₂.mul_eq e₁]⟩

/-- **Birkenmeier--Kim--Park intersection law** for principal left ideals generated by right
semicentral idempotents: `R e₁ ⊓ R e₂ = R (e₁ * e₂)`. -/
theorem IsRightSemicentral.span_inf {e₁ e₂ : R} (he₁ : IsRightSemicentral e₁)
    (he₂ : IsRightSemicentral e₂) :
    (Ideal.span {e₁} ⊓ Ideal.span {e₂} : Ideal R) = Ideal.span {e₁ * e₂} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · intro x ⟨hx₁, hx₂⟩
    simp only [SetLike.mem_coe] at hx₁ hx₂ ⊢
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he₁.isIdempotentElem] at hx₁
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self he₂.isIdempotentElem] at hx₂
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self (he₁.mul he₂).isIdempotentElem, ← mul_assoc,
      hx₁, hx₂]
  · simp only [Ideal.mem_inf, SetLike.mem_coe,
      TauCeti.mem_span_singleton_iff_mul_eq_self he₁.isIdempotentElem,
      TauCeti.mem_span_singleton_iff_mul_eq_self he₂.isIdempotentElem]
    exact ⟨(he₁.mul_eq e₂).symm, by rw [mul_assoc, he₂.isIdempotentElem.eq]⟩

/-- Any finite list product of left semicentral idempotents is left semicentral. -/
theorem IsLeftSemicentral.list_prod {l : List R} (hl : ∀ e ∈ l, IsLeftSemicentral e) :
    IsLeftSemicentral l.prod := by
  induction l with
  | nil => exact isLeftSemicentral_one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun e he ↦ hl e (List.mem_cons_of_mem a he))

/-- The infimum of the principal right ideals generated by a finite list of left semicentral
idempotents equals the principal right ideal generated by their list product. -/
theorem IsLeftSemicentral.iInf_span_op_list {l : List R} (hl : ∀ e ∈ l, IsLeftSemicentral e) :
    (⨅ e ∈ l, Submodule.span Rᵐᵒᵖ ({e} : Set R)) = Submodule.span Rᵐᵒᵖ {l.prod} := by
  induction l with
  | nil => simp [span_singleton_op_one]
  | cons a l ih =>
    have hl' : ∀ e ∈ l, IsLeftSemicentral e := fun e he ↦ hl e (List.mem_cons_of_mem a he)
    rw [biInf_cons, ih hl', List.prod_cons]
    exact (hl a List.mem_cons_self).span_op_inf (IsLeftSemicentral.list_prod hl')

/-- Any finite list product of right semicentral idempotents is right semicentral. -/
theorem IsRightSemicentral.list_prod {l : List R} (hl : ∀ e ∈ l, IsRightSemicentral e) :
    IsRightSemicentral l.prod := by
  induction l with
  | nil => exact isRightSemicentral_one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun e he ↦ hl e (List.mem_cons_of_mem a he))

/-- The infimum of the principal left ideals generated by a finite list of right semicentral
idempotents equals the principal left ideal generated by their list product. -/
theorem IsRightSemicentral.iInf_span_list {l : List R} (hl : ∀ e ∈ l, IsRightSemicentral e) :
    (⨅ e ∈ l, (Ideal.span {e} : Ideal R)) = Ideal.span {l.prod} := by
  induction l with
  | nil => simp [Ideal.span_singleton_one]
  | cons a l ih =>
    have hl' : ∀ e ∈ l, IsRightSemicentral e := fun e he ↦ hl e (List.mem_cons_of_mem a he)
    rw [biInf_cons, ih hl', List.prod_cons]
    exact (hl a List.mem_cons_self).span_inf (IsRightSemicentral.list_prod hl')

end Semicentral

/-! ### Baer, Right/Left p.p., and Right/Left p.q.-Baer Rings -/

section BaerHierarchy

/-- A ring `R` is **Baer** (Kaplansky) if the right annihilator of every nonempty subset `S ⊆ R`
is generated as a right ideal by an idempotent of `R`. -/
class IsBaer (R : Type*) [Ring R] : Prop where
  /-- Every nonempty subset `S : Set R` has `rightAnnihilator S = e R` for an idempotent `e`. -/
  exists_isIdempotentElem_rightAnnihilator :
    ∀ S : Set R, S.Nonempty →
      ∃ e : R, IsIdempotentElem e ∧ rightAnnihilator S = Submodule.span Rᵐᵒᵖ {e}

/-- A ring `R` is **right p.p.** (or *right Rickart*) if the right annihilator of every singleton
`{a}` is generated as a right ideal by an idempotent of `R`. -/
class IsRightPP (R : Type*) [Ring R] : Prop where
  /-- Every element `a : R` has `rightAnnihilator {a} = e R` for an idempotent `e`. -/
  exists_isIdempotentElem_rightAnnihilator_singleton :
    ∀ a : R, ∃ e : R, IsIdempotentElem e ∧ rightAnnihilator {a} = Submodule.span Rᵐᵒᵖ {e}

/-- A ring `R` is **left p.p.** (or *left Rickart*) if the left annihilator of every singleton
`{a}` is generated as a left ideal by an idempotent of `R`. -/
class IsLeftPP (R : Type*) [Ring R] : Prop where
  /-- Every element `a : R` has `leftAnnihilator {a} = R e` for an idempotent `e`. -/
  exists_isIdempotentElem_leftAnnihilator_singleton :
    ∀ a : R, ∃ e : R, IsIdempotentElem e ∧ leftAnnihilator {a} = Ideal.span {e}

/-- A ring `R` is **right principally quasi-Baer** (*right p.q.-Baer*, Birkenmeier--Kim--Park) if
the right annihilator of every principal right ideal `a R` is generated as a right ideal by an
idempotent of `R`. -/
class IsRightPQBaer (R : Type*) [Ring R] : Prop where
  /-- Every principal right ideal `a R` has `rightAnnihilator (a R) = e R` for an idempotent
  `e`. -/
  exists_isIdempotentElem_rightAnnihilator_span :
    ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
      rightAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) = Submodule.span Rᵐᵒᵖ {e}

/-- A ring `R` is **left principally quasi-Baer** (*left p.q.-Baer*, Birkenmeier--Kim--Park) if the
left annihilator of every principal left ideal `R a` is generated as a left ideal by an idempotent
of `R`. -/
class IsLeftPQBaer (R : Type*) [Ring R] : Prop where
  /-- Every principal left ideal `R a` has `leftAnnihilator (R a) = R e` for an idempotent `e`. -/
  exists_isIdempotentElem_leftAnnihilator_span :
    ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
      leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {e}

variable {R : Type*} [Ring R]

/-- Unfolding characterization of `Ring.IsBaer`. -/
@[simp, grind =] theorem isBaer_iff :
    IsBaer R ↔ ∀ S : Set R, S.Nonempty →
      ∃ e : R, IsIdempotentElem e ∧ rightAnnihilator S = Submodule.span Rᵐᵒᵖ {e} :=
  ⟨fun h ↦ h.exists_isIdempotentElem_rightAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsRightPP`. -/
@[simp, grind =] theorem isRightPP_iff :
    IsRightPP R ↔
      ∀ a : R, ∃ e : R, IsIdempotentElem e ∧ rightAnnihilator {a} = Submodule.span Rᵐᵒᵖ {e} :=
  ⟨fun h ↦ h.exists_isIdempotentElem_rightAnnihilator_singleton, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsLeftPP`. -/
@[simp, grind =] theorem isLeftPP_iff :
    IsLeftPP R ↔
      ∀ a : R, ∃ e : R, IsIdempotentElem e ∧ leftAnnihilator {a} = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_isIdempotentElem_leftAnnihilator_singleton, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsRightPQBaer`. -/
@[simp, grind =] theorem isRightPQBaer_iff :
    IsRightPQBaer R ↔ ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
      rightAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) = Submodule.span Rᵐᵒᵖ {e} :=
  ⟨fun h ↦ h.exists_isIdempotentElem_rightAnnihilator_span, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.IsLeftPQBaer`. -/
@[simp, grind =] theorem isLeftPQBaer_iff :
    IsLeftPQBaer R ↔ ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
      leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {e} :=
  ⟨fun h ↦ h.exists_isIdempotentElem_leftAnnihilator_span, fun h ↦ ⟨h⟩⟩

/-- In a Baer ring `R`, the right annihilator of *every* subset `S : Set R` (including `∅`, where
`rightAnnihilator ∅ = ⊤ = 1 · R`) is generated by an idempotent. -/
theorem IsBaer.exists_isIdempotentElem_rightAnnihilator_all [IsBaer R] (S : Set R) :
    ∃ e : R, IsIdempotentElem e ∧ rightAnnihilator S = Submodule.span Rᵐᵒᵖ {e} := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1, IsIdempotentElem.one, by rw [rightAnnihilator_empty, span_singleton_op_one]⟩
  · exact IsBaer.exists_isIdempotentElem_rightAnnihilator S hS

/-- **Kaplansky's left--right symmetry** (elementwise form): in a Baer ring `R`, the left
annihilator of every subset `S : Set R` is generated as a left ideal by an idempotent `1 - g`,
where `g` generates `rightAnnihilator (leftAnnihilator S)`. -/
theorem IsBaer.exists_isIdempotentElem_leftAnnihilator [IsBaer R] (S : Set R) :
    ∃ e : R, IsIdempotentElem e ∧ leftAnnihilator S = Ideal.span {e} := by
  have hL : ((leftAnnihilator S : Ideal R) : Set R).Nonempty := ⟨0, (leftAnnihilator S).zero_mem⟩
  obtain ⟨g, hg, hrg⟩ :=
    IsBaer.exists_isIdempotentElem_rightAnnihilator (leftAnnihilator S : Set R) hL
  refine ⟨1 - g, hg.one_sub, le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)⟩
  · have hxg : x * g = 0 :=
      mem_rightAnnihilator.mp (hrg ▸ Submodule.subset_span (Set.mem_singleton g)) x hx
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hg.one_sub, mul_sub, mul_one, hxg, sub_zero]
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_leftAnnihilator]; intro s hs
    have hgs : g * s = s := (mem_span_singleton_op_iff_mul_eq_self hg).mp
      (hrg ▸ subset_rightAnnihilator_leftAnnihilator S hs)
    rw [sub_mul, one_mul, hgs, sub_self]

private theorem mem_span_singleton_op_op_iff (e x : R) :
    MulOpposite.op x ∈ Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ ({MulOpposite.op e} : Set Rᵐᵒᵖ) ↔
      x ∈ (Ideal.span ({e} : Set R) : Ideal R) := by
  rw [Submodule.mem_span_singleton, Ideal.mem_span_singleton']
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.unop.unop, MulOpposite.op_injective (by
      simpa [MulOpposite.smul_eq_mul_unop] using hq)⟩,
    fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op (MulOpposite.op r), MulOpposite.unop_injective (by
      simpa [MulOpposite.smul_eq_mul_unop] using hr)⟩⟩

private theorem mem_span_singleton_op_iff (e x : R) :
    MulOpposite.op x ∈ (Ideal.span ({MulOpposite.op e} : Set Rᵐᵒᵖ) : Ideal Rᵐᵒᵖ) ↔
      x ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
  rw [Ideal.mem_span_singleton', Submodule.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨MulOpposite.op q.unop, MulOpposite.op_injective (by
      simpa [MulOpposite.smul_eq_mul_unop] using hq)⟩,
    fun ⟨q, hq⟩ ↦ ⟨MulOpposite.op q.unop, MulOpposite.unop_injective (by
      simpa [MulOpposite.smul_eq_mul_unop] using hq)⟩⟩

private theorem rightAnnihilator_op_eq_span_iff (S : Set R) (e : R) :
    rightAnnihilator (MulOpposite.op '' S) =
        Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ {MulOpposite.op e} ↔
      leftAnnihilator S = Ideal.span {e} := by
  simp only [SetLike.ext_iff]
  exact ⟨fun h x ↦ by
      have hx := h (MulOpposite.op x)
      rwa [op_mem_rightAnnihilator_iff, mem_span_singleton_op_op_iff] at hx,
    fun h y ↦ by
      rw [← MulOpposite.op_unop y, op_mem_rightAnnihilator_iff, mem_span_singleton_op_op_iff]
      exact h y.unop⟩

private theorem leftAnnihilator_op_eq_span_iff (S : Set R) (e : R) :
    leftAnnihilator (MulOpposite.op '' S) = Ideal.span {MulOpposite.op e} ↔
      rightAnnihilator S = Submodule.span Rᵐᵒᵖ {e} := by
  simp only [SetLike.ext_iff]
  exact ⟨fun h x ↦ by
      have hx := h (MulOpposite.op x)
      rwa [op_mem_leftAnnihilator_iff, mem_span_singleton_op_iff] at hx,
    fun h y ↦ by
      rw [← MulOpposite.op_unop y, op_mem_leftAnnihilator_iff, mem_span_singleton_op_iff]
      exact h y.unop⟩

/-- **Kaplansky's left--right symmetry**: `Rᵐᵒᵖ` is a Baer ring if and only if `R` is a Baer
ring. -/
theorem isBaer_mulOpposite_iff : IsBaer Rᵐᵒᵖ ↔ IsBaer R := by
  refine ⟨fun _ ↦ ⟨fun S _ ↦ ?_⟩, fun _ ↦ ⟨fun T _ ↦ ?_⟩⟩
  · obtain ⟨f, hf, hrf⟩ := IsBaer.exists_isIdempotentElem_leftAnnihilator (MulOpposite.op '' S)
    exact ⟨f.unop, MulOpposite.op_injective (by simpa using hf.eq), by
      rw [← leftAnnihilator_op_eq_span_iff S f.unop, MulOpposite.op_unop]; exact hrf⟩
  · obtain ⟨e, he, hle⟩ := IsBaer.exists_isIdempotentElem_leftAnnihilator (MulOpposite.op ⁻¹' T)
    exact ⟨MulOpposite.op e, he.op, by
      rw [← Set.image_preimage_eq T MulOpposite.op_surjective, rightAnnihilator_op_eq_span_iff]
      exact hle⟩

/-- Opposite-ring duality for p.p. rings: `R` is left p.p. if and only if `Rᵐᵒᵖ` is right
p.p. -/
theorem isLeftPP_iff_isRightPP_mulOpposite : IsLeftPP R ↔ IsRightPP Rᵐᵒᵖ := by
  simp only [isLeftPP_iff, isRightPP_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨e, he, hle⟩ := h b.unop
    exact ⟨MulOpposite.op e, he.op, by
      rw [← MulOpposite.op_unop b, ← Set.image_singleton (f := MulOpposite.op),
        rightAnnihilator_op_eq_span_iff]; exact hle⟩
  · obtain ⟨f, hf, hrf⟩ := h (MulOpposite.op a)
    exact ⟨f.unop, MulOpposite.op_injective (by simpa using hf.eq), by
      rw [← rightAnnihilator_op_eq_span_iff {a} f.unop, Set.image_singleton, MulOpposite.op_unop]
      exact hrf⟩

/-- Opposite-ring duality for p.q.-Baer rings: `R` is left p.q.-Baer if and only if `Rᵐᵒᵖ` is
right p.q.-Baer. -/
theorem isLeftPQBaer_iff_isRightPQBaer_mulOpposite : IsLeftPQBaer R ↔ IsRightPQBaer Rᵐᵒᵖ := by
  simp only [isLeftPQBaer_iff, isRightPQBaer_iff]
  have hspan : ∀ a : R,
      (Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ ({MulOpposite.op a} : Set Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
        MulOpposite.op '' ((Ideal.span ({a} : Set R) : Ideal R) : Set R) := by
    intro a; ext y; rw [← MulOpposite.op_unop y]
    simp only [SetLike.mem_coe, mem_span_singleton_op_op_iff, Set.mem_image]
    exact ⟨fun hy ↦ ⟨y.unop, hy, rfl⟩, fun ⟨x, hx, hxy⟩ ↦ MulOpposite.op_injective hxy ▸ hx⟩
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨e, he, hle⟩ := h b.unop
    refine ⟨MulOpposite.op e, he.op, ?_⟩
    conv_lhs => rw [← MulOpposite.op_unop b]
    rw [hspan b.unop, rightAnnihilator_op_eq_span_iff]; exact hle
  · obtain ⟨f, hf, hrf⟩ := h (MulOpposite.op a)
    refine ⟨f.unop, MulOpposite.op_injective (by simpa using hf.eq), ?_⟩
    rw [hspan a, ← MulOpposite.op_unop f, rightAnnihilator_op_eq_span_iff] at hrf
    exact hrf

/-- In a right p.q.-Baer ring, the right annihilator of every principal right ideal `a R` is
generated by a **left semicentral** idempotent. -/
theorem IsRightPQBaer.exists_isLeftSemicentral [IsRightPQBaer R] (a : R) :
    ∃ e : R, IsLeftSemicentral e ∧
      rightAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) = Submodule.span Rᵐᵒᵖ {e} := by
  obtain ⟨e, he, hre⟩ := IsRightPQBaer.exists_isIdempotentElem_rightAnnihilator_span a
  refine ⟨e, ⟨he, fun r ↦ ?_⟩, hre⟩
  have hre_mem : r * e ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) :=
    hre ▸ mul_mem_left_rightAnnihilator r (hre ▸ Submodule.subset_span (Set.mem_singleton e))
  rw [mem_span_singleton_op_iff_mul_eq_self he, ← mul_assoc] at hre_mem; exact hre_mem.symm

/-- In a left p.q.-Baer ring, the left annihilator of every principal left ideal `R a` is
generated by a **right semicentral** idempotent. -/
theorem IsLeftPQBaer.exists_isRightSemicentral [IsLeftPQBaer R] (a : R) :
    ∃ e : R, IsRightSemicentral e ∧
      leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {e} := by
  obtain ⟨e, he, hle⟩ := IsLeftPQBaer.exists_isIdempotentElem_leftAnnihilator_span a
  refine ⟨e, ⟨he, fun r ↦ ?_⟩, hle⟩
  have her_mem : e * r ∈ (Ideal.span ({e} : Set R) : Ideal R) :=
    hle ▸ Ideal.mul_mem_right r _ (hle ▸ Ideal.subset_span (Set.mem_singleton e))
  exact ((TauCeti.mem_span_singleton_iff_mul_eq_self he).mp her_mem).symm

/-- Every Baer ring is right p.q.-Baer. -/
instance IsBaer.toIsRightPQBaer [IsBaer R] : IsRightPQBaer R where
  exists_isIdempotentElem_rightAnnihilator_span a :=
    IsBaer.exists_isIdempotentElem_rightAnnihilator
      (Submodule.span Rᵐᵒᵖ {a} : Set R) ⟨a, Submodule.subset_span (Set.mem_singleton a)⟩

/-- Every Baer ring is left p.q.-Baer. -/
instance IsBaer.toIsLeftPQBaer [IsBaer R] : IsLeftPQBaer R where
  exists_isIdempotentElem_leftAnnihilator_span a :=
    IsBaer.exists_isIdempotentElem_leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R)

/-- Every Baer ring is right p.p. -/
instance IsBaer.toIsRightPP [IsBaer R] : IsRightPP R where
  exists_isIdempotentElem_rightAnnihilator_singleton a :=
    IsBaer.exists_isIdempotentElem_rightAnnihilator {a} (Set.singleton_nonempty a)

/-- Every Baer ring is left p.p. -/
instance IsBaer.toIsLeftPP [IsBaer R] : IsLeftPP R where
  exists_isIdempotentElem_leftAnnihilator_singleton a :=
    IsBaer.exists_isIdempotentElem_leftAnnihilator {a}

/-- Every abelian (`Ring.IsIdempotentCentral`) right p.p. ring is right p.q.-Baer. -/
theorem IsRightPP.toIsRightPQBaer_of_isIdempotentCentral [IsRightPP R]
    [Ring.IsIdempotentCentral R] : IsRightPQBaer R where
  exists_isIdempotentElem_rightAnnihilator_span a := by
    obtain ⟨e, he, hre⟩ := IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a
    refine ⟨e, he, le_antisymm
      ((rightAnnihilator_anti Submodule.subset_span).trans_eq hre) (fun x hx ↦ ?_)⟩
    have hae : a * e = 0 :=
      mem_rightAnnihilator.mp (hre.symm ▸ Submodule.subset_span (Set.mem_singleton e)) a rfl
    have hex : e * x = x := (mem_span_singleton_op_iff_mul_eq_self he).mp hx
    refine mem_rightAnnihilator.mpr fun s hs ↦ ?_
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [MulOpposite.smul_eq_mul_unop, ← hex, ← mul_assoc (a * q.unop) e x, mul_assoc a q.unop e,
      ← (IsIdempotentCentral.commute_of_isIdempotentElem he q.unop).eq, ← mul_assoc a e q.unop,
      hae, zero_mul, zero_mul]

/-- Every abelian (`Ring.IsIdempotentCentral`) left p.p. ring is left p.q.-Baer. -/
theorem IsLeftPP.toIsLeftPQBaer_of_isIdempotentCentral [IsLeftPP R]
    [Ring.IsIdempotentCentral R] : IsLeftPQBaer R where
  exists_isIdempotentElem_leftAnnihilator_span a := by
    obtain ⟨e, he, hle⟩ := IsLeftPP.exists_isIdempotentElem_leftAnnihilator_singleton a
    refine ⟨e, he, le_antisymm
      ((leftAnnihilator_anti Submodule.subset_span).trans_eq hle) (fun x hx ↦ ?_)⟩
    have hea := mem_leftAnnihilator.mp (hle.symm ▸ Ideal.subset_span (Set.mem_singleton e)) a rfl
    have hxe : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx
    refine mem_leftAnnihilator.mpr fun s hs ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [← hxe, mul_assoc, ← mul_assoc e r a,
      (IsIdempotentCentral.commute_of_isIdempotentElem he r).eq, mul_assoc, hea, mul_zero,
      mul_zero]

/-- Every domain is a Baer ring (annihilator of `{0}` is `1 · R`, and annihilator of any set
containing a nonzero element is `0 · R`). -/
instance IsBaer.of_isDomain {D : Type*} [Ring D] [IsDomain D] : IsBaer D where
  exists_isIdempotentElem_rightAnnihilator S _ := by
    classical
    by_cases h0 : ∀ s ∈ S, s = 0
    · exact ⟨1, IsIdempotentElem.one, by
        rw [span_singleton_op_one, eq_top_iff]; exact fun x _ s hs ↦ by rw [h0 s hs, zero_mul]⟩
    · push Not at h0; obtain ⟨s, hs, hs0⟩ := h0
      exact ⟨0, IsIdempotentElem.zero, by
        rw [Submodule.span_singleton_eq_bot.mpr rfl, eq_bot_iff]
        exact fun x hx ↦ (mul_eq_zero.mp (mem_rightAnnihilator.mp hx s hs)).resolve_left hs0⟩

/-- Every domain is a right p.p. ring. -/
instance IsRightPP.of_isDomain {D : Type*} [Ring D] [IsDomain D] : IsRightPP D :=
  IsBaer.toIsRightPP

/-- Every domain is a left p.p. ring. -/
instance IsLeftPP.of_isDomain {D : Type*} [Ring D] [IsDomain D] : IsLeftPP D :=
  IsBaer.toIsLeftPP

end BaerHierarchy

/-! ### Product Closure, Idempotent Criteria, and Commutative Baer Rings -/

section BaerConstructions

/-- The direct product of two Baer rings is a Baer ring. -/
theorem isBaer_prod {R S : Type*} [Ring R] [Ring S] (hR : IsBaer R) (hS : IsBaer S) :
    IsBaer (R × S) := by
  rw [isBaer_iff]
  intro T ⟨t₀, ht₀⟩
  obtain ⟨e₁, he₁, hre₁⟩ :=
    hR.exists_isIdempotentElem_rightAnnihilator (Prod.fst '' T) ⟨t₀.1, t₀, ht₀, rfl⟩
  obtain ⟨e₂, he₂, hre₂⟩ :=
    hS.exists_isIdempotentElem_rightAnnihilator (Prod.snd '' T) ⟨t₀.2, t₀, ht₀, rfl⟩
  have he : IsIdempotentElem (e₁, e₂) := Prod.ext he₁.eq he₂.eq
  refine ⟨(e₁, e₂), he, le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self he]
    have hx₁ : x.1 ∈ rightAnnihilator (Prod.fst '' T) := mem_rightAnnihilator.mpr (by
      rintro _ ⟨t, ht, rfl⟩; exact congrArg Prod.fst (mem_rightAnnihilator.mp hx t ht))
    have hx₂ : x.2 ∈ rightAnnihilator (Prod.snd '' T) := mem_rightAnnihilator.mpr (by
      rintro _ ⟨t, ht, rfl⟩; exact congrArg Prod.snd (mem_rightAnnihilator.mp hx t ht))
    rw [hre₁, mem_span_singleton_op_iff_mul_eq_self he₁] at hx₁
    rw [hre₂, mem_span_singleton_op_iff_mul_eq_self he₂] at hx₂
    exact Prod.ext hx₁ hx₂
  · rw [mem_span_singleton_op_iff_mul_eq_self he] at hx
    have hx₁ : x.1 ∈ rightAnnihilator (Prod.fst '' T) :=
      hre₁ ▸ (mem_span_singleton_op_iff_mul_eq_self he₁).mpr (congrArg Prod.fst hx)
    have hx₂ : x.2 ∈ rightAnnihilator (Prod.snd '' T) :=
      hre₂ ▸ (mem_span_singleton_op_iff_mul_eq_self he₂).mpr (congrArg Prod.snd hx)
    exact mem_rightAnnihilator.mpr fun t ht ↦
      Prod.ext (mem_rightAnnihilator.mp hx₁ t.1 ⟨t, ht, rfl⟩)
        (mem_rightAnnihilator.mp hx₂ t.2 ⟨t, ht, rfl⟩)

/-- **Mewborn's Baer criterion (noncommutative `RingHom` form)**: any ring `R` admitting an
injective ring homomorphism into a Baer ring `S` whose image contains every idempotent of `S` is
itself a Baer ring. -/
theorem isBaer_of_ringHom_injective_of_idempotents {R S : Type*} [Ring R] [Ring S] [IsBaer S]
    (f : R →+* S) (hinj : Function.Injective f)
    (hidem : ∀ e : S, IsIdempotentElem e → ∃ a : R, f a = e) :
    IsBaer R := by
  rw [isBaer_iff]
  intro T ⟨t₀, ht₀⟩
  obtain ⟨e, he, hre⟩ :=
    IsBaer.exists_isIdempotentElem_rightAnnihilator (f '' T) ⟨f t₀, t₀, ht₀, rfl⟩
  obtain ⟨a, ha⟩ := hidem e he
  have ha_idem : IsIdempotentElem a :=
    hinj (by rw [map_mul, ha, he.eq])
  refine ⟨a, ha_idem, le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self ha_idem]
    have hfx : f x ∈ rightAnnihilator (f '' T) := mem_rightAnnihilator.mpr (by
      rintro _ ⟨t, ht, rfl⟩; rw [← map_mul, mem_rightAnnihilator.mp hx t ht, map_zero])
    rw [hre, mem_span_singleton_op_iff_mul_eq_self he, ← ha, ← map_mul] at hfx
    exact hinj hfx
  · rw [mem_span_singleton_op_iff_mul_eq_self ha_idem] at hx
    have hfx : f x ∈ Submodule.span Sᵐᵒᵖ ({e} : Set S) :=
      (mem_span_singleton_op_iff_mul_eq_self he).mpr (by rw [← ha, ← map_mul, hx])
    rw [← hre, mem_rightAnnihilator] at hfx
    exact mem_rightAnnihilator.mpr fun t ht ↦
      hinj (by rw [map_mul, map_zero]; exact hfx (f t) ⟨t, ht, rfl⟩)

/-- **Mewborn's Baer criterion**: any commutative ring `A` embedding into a commutative Baer ring
`B` such that every idempotent of `B` lies in the image of `A` is itself a Baer ring. -/
theorem isBaer_of_idempotents_subset {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsBaer B] (hinj : Function.Injective (algebraMap A B))
    (hidem : ∀ e : B, IsIdempotentElem e → ∃ a : A, algebraMap A B a = e) :
    IsBaer A :=
  isBaer_of_ringHom_injective_of_idempotents (algebraMap A B) hinj hidem

/-- Every abelian (`Ring.IsIdempotentCentral`) Baer ring (and in particular every commutative Baer
ring) is reduced. -/
theorem IsBaer.isReduced {R : Type*} [Ring R] [IsIdempotentCentral R] [IsBaer R] :
    IsReduced R := by
  rw [isReduced_iff_pow_one_lt 2 (by omega)]
  intro a ha
  obtain ⟨e, he, hre⟩ := IsBaer.exists_isIdempotentElem_rightAnnihilator {a} ⟨a, rfl⟩
  have hae : a * e = 0 :=
    mem_rightAnnihilator.mp (hre.symm ▸ Submodule.subset_span (Set.mem_singleton e)) a rfl
  have hea : e * a = a := (mem_span_singleton_op_iff_mul_eq_self he).mp
    (hre ▸ mem_rightAnnihilator.mpr fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      simpa [sq] using ha)
  rw [← hea, (IsIdempotentCentral.commute_of_isIdempotentElem he a).eq, hae]

/-- Elementwise characterization of `Ring.IsBaer` for commutative rings: `A` is Baer iff for
every subset `S : Set A` there is an idempotent `e : A` with
`(∀ s ∈ S, x * s = 0) ↔ x * e = x` for all `x : A`. -/
theorem isBaer_iff_of_commRing {A : Type*} [CommRing A] :
    IsBaer A ↔ ∀ S : Set A,
      ∃ e : A, IsIdempotentElem e ∧ ∀ x : A, (∀ s ∈ S, x * s = 0) ↔ x * e = x := by
  constructor
  · intro h S
    obtain ⟨e, he, hre⟩ := IsBaer.exists_isIdempotentElem_rightAnnihilator_all S
    refine ⟨e, he, fun x ↦ ?_⟩
    have hx := SetLike.ext_iff.mp hre x
    rw [mem_rightAnnihilator, mem_span_singleton_op_iff_mul_eq_self he] at hx
    exact (forall₂_congr fun s _ ↦ by rw [mul_comm x s]).trans (hx.trans (by rw [mul_comm x e]))
  · intro h
    refine ⟨fun S _ ↦ ?_⟩
    obtain ⟨e, he, hchar⟩ := h S
    refine ⟨e, he, SetLike.ext fun x ↦ ?_⟩
    rw [mem_rightAnnihilator, mem_span_singleton_op_iff_mul_eq_self he]
    exact (forall₂_congr fun s _ ↦ by rw [mul_comm s x]).trans
      ((hchar x).trans (by rw [mul_comm x e]))

/-- Ideal-annihilator characterization of `Ring.IsBaer` for commutative rings: every subset
`S : Set A` has `Ideal.span {e} = Submodule.annihilator (Ideal.span S)` for some idempotent
`e : A`. -/
theorem IsBaer.exists_idempotent_annihilator {A : Type*} [CommRing A] [IsBaer A] (S : Set A) :
    ∃ e : A, IsIdempotentElem e ∧ Ideal.span {e} = Submodule.annihilator (Ideal.span S) := by
  obtain ⟨e, he, hle⟩ := IsBaer.exists_isIdempotentElem_leftAnnihilator S
  exact ⟨e, he, hle.symm.trans (leftAnnihilator_span_eq_annihilator S)⟩

/-- Ideal-annihilator equivalence for `Ring.IsBaer` over a commutative ring. -/
theorem isBaer_iff_annihilator_of_commRing {A : Type*} [CommRing A] :
    IsBaer A ↔ ∀ S : Set A,
      ∃ e : A, IsIdempotentElem e ∧ Ideal.span {e} = Submodule.annihilator (Ideal.span S) := by
  refine ⟨fun _ ↦ IsBaer.exists_idempotent_annihilator, fun h ↦ isBaer_iff_of_commRing.mpr ?_⟩
  intro S
  obtain ⟨e, he, hspan⟩ := h S
  refine ⟨e, he, fun x ↦ ?_⟩
  have hx : x ∈ (Ideal.span {e} : Ideal A) ↔ x ∈ (Ideal.span S).annihilator := by rw [hspan]
  rw [← leftAnnihilator_span_eq_annihilator, mem_leftAnnihilator,
    TauCeti.mem_span_singleton_iff_mul_eq_self he] at hx
  exact hx.symm

/-- In a commutative Baer ring `A`, for every `a : A`, if `e : A` is an idempotent generating
`Ann_A({a})`, then `e * a = 0` and `e + a ∈ nonZeroDivisors A`. -/
theorem IsBaer.add_annihilatorIdempotent_mem_nonZeroDivisors {A : Type*} [CommRing A] [IsBaer A]
    (a : A) :
    ∃ e : A, IsIdempotentElem e ∧ e * a = 0 ∧ e + a ∈ nonZeroDivisors A := by
  obtain ⟨e, he, hchar⟩ := isBaer_iff_of_commRing.mp inferInstance {a}
  have hea : e * a = 0 := (hchar e).mpr he.eq a (Set.mem_singleton a)
  refine ⟨e, he, hea, mem_nonZeroDivisors_iff.mpr ?_⟩
  suffices hleft : ∀ r : A, r * (e + a) = 0 → r = 0 by
    exact ⟨fun r hr ↦ hleft r (by simpa [mul_comm] using hr), hleft⟩
  intro r hmul_eq
  have hre : r * e = 0 := by
    calc r * e = r * (e * e) + r * (e * a) := by rw [he.eq, hea, mul_zero, add_zero]
      _ = (r * e + r * a) * e := by rw [add_mul, mul_assoc, mul_assoc, mul_comm a e]
      _ = r * (e + a) * e := by rw [mul_add]
      _ = 0 := by rw [hmul_eq, zero_mul]
  have hra : r * a = 0 := by simpa [mul_add, hre] using hmul_eq
  have hr_eq : r * e = r := (hchar r).mp fun s hs ↦ by
    rw [Set.mem_singleton_iff.mp hs]
    exact hra
  rw [← hr_eq, hre]

/-- Concrete non-domain witness: the product ring `ℤ × ℤ` is a Baer ring. -/
theorem isBaer_prod_int : IsBaer (ℤ × ℤ) :=
  isBaer_prod IsBaer.of_isDomain IsBaer.of_isDomain

/-- The product ring `ℤ × ℤ` is not an integral domain. -/
theorem not_isDomain_prod_int : ¬ IsDomain (ℤ × ℤ) := by
  intro hdom
  have h0 : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

end BaerConstructions

/-! ### Property `(a.c.)`, Malki--Louzari Propositions 2.1 and 2.3, and Isomorphism Invariance -/

section PropertyAC

/-- A ring `R` satisfies **right Property `(a.c.)`** (Hong--Kim--Lee--Nielsen 2009) if for every
finitely generated right ideal `I` of `R`, there exists `c : R` such that
`rightAnnihilator (I : Set R) = rightAnnihilator (Submodule.span Rᵐᵒᵖ {c} : Set R)`. -/
class HasRightAnnihilatorCondition (R : Type*) [Ring R] : Prop where
  /-- Every finitely generated right ideal shares its right annihilator with a principal right
  ideal `c R`. -/
  exists_rightAnnihilator_eq_span :
    ∀ I : Submodule Rᵐᵒᵖ R, I.FG →
      ∃ c : R, rightAnnihilator (I : Set R) = rightAnnihilator (Submodule.span Rᵐᵒᵖ {c} : Set R)

/-- A ring `R` satisfies **left Property `(a.c.)`** (Hong--Kim--Lee--Nielsen 2009) if for every
finitely generated left ideal `I` of `R`, there exists `c : R` such that
`leftAnnihilator (I : Set R) = leftAnnihilator ((Ideal.span {c} : Ideal R) : Set R)`. -/
class HasLeftAnnihilatorCondition (R : Type*) [Ring R] : Prop where
  /-- Every finitely generated left ideal shares its left annihilator with a principal left ideal
  `R c`. -/
  exists_leftAnnihilator_eq_span :
    ∀ I : Ideal R, I.FG →
      ∃ c : R, leftAnnihilator (I : Set R) = leftAnnihilator ((Ideal.span {c} : Ideal R) : Set R)

variable {R : Type*} [Ring R]

/-- Unfolding characterization of `Ring.HasRightAnnihilatorCondition`. -/
@[simp, grind =] theorem hasRightAnnihilatorCondition_iff :
    HasRightAnnihilatorCondition R ↔
      ∀ I : Submodule Rᵐᵒᵖ R, I.FG →
        ∃ c : R,
          rightAnnihilator (I : Set R) = rightAnnihilator (Submodule.span Rᵐᵒᵖ {c} : Set R) :=
  ⟨fun h ↦ h.exists_rightAnnihilator_eq_span, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Ring.HasLeftAnnihilatorCondition`. -/
@[simp, grind =] theorem hasLeftAnnihilatorCondition_iff :
    HasLeftAnnihilatorCondition R ↔
      ∀ I : Ideal R, I.FG →
        ∃ c : R,
          leftAnnihilator (I : Set R) = leftAnnihilator ((Ideal.span {c} : Ideal R) : Set R) :=
  ⟨fun h ↦ h.exists_leftAnnihilator_eq_span, fun h ↦ ⟨h⟩⟩

private theorem mem_rightAnnihilator_span_finset_iff (s : Finset R) (x : R) :
    x ∈ rightAnnihilator (Submodule.span Rᵐᵒᵖ (s : Set R) : Set R) ↔
      ∀ a ∈ s, ∀ r : R, a * r * x = 0 := by
  rw [mem_rightAnnihilator]
  exact ⟨fun hx a ha r ↦
      hx (a * r) (Submodule.smul_mem _ (MulOpposite.op r) (Submodule.subset_span ha)),
    fun hx y hy ↦ by
      obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hy
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun a ha ↦ by
        simpa [MulOpposite.smul_eq_mul_unop] using hx a ha (f a).unop⟩

private theorem mem_leftAnnihilator_span_finset_iff (s : Finset R) (x : R) :
    x ∈ leftAnnihilator ((Ideal.span (s : Set R) : Ideal R) : Set R) ↔
      ∀ a ∈ s, ∀ r : R, x * r * a = 0 := by
  rw [mem_leftAnnihilator]
  exact ⟨fun hx a ha r ↦ by
      rw [mul_assoc]; exact hx (r * a) (Ideal.mul_mem_left _ r (Ideal.subset_span ha)),
    fun hx y hy ↦ by
      obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.mp hy
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun a ha ↦ by
        simpa [smul_eq_mul, mul_assoc] using hx a ha (f a)⟩

/-- Element-multiple characterization of right Property `(a.c.)`: `R` satisfies right `(a.c.)` if
and only if for every finite subset `s : Finset R`, there exists `c : R` such that
`(∀ a ∈ s, ∀ r : R, a * r * x = 0) ↔ ∀ r : R, c * r * x = 0` for all `x : R`. -/
theorem hasRightAnnihilatorCondition_iff_mul_right :
    HasRightAnnihilatorCondition R ↔
      ∀ s : Finset R, ∃ c : R, ∀ x : R,
        (∀ a ∈ s, ∀ r : R, a * r * x = 0) ↔ ∀ r : R, c * r * x = 0 := by
  rw [hasRightAnnihilatorCondition_iff]
  refine ⟨fun h s ↦ ?_, fun h I hI ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (Submodule.span Rᵐᵒᵖ (s : Set R)) (Submodule.fg_span s.finite_toSet)
    exact ⟨c, fun x ↦ by
      have hx := SetLike.ext_iff.mp hc x
      rw [mem_rightAnnihilator_span_finset_iff, ← Finset.coe_singleton,
        mem_rightAnnihilator_span_finset_iff] at hx
      simpa only [Finset.mem_singleton, forall_eq] using hx⟩
  · obtain ⟨s, rfl⟩ := hI; obtain ⟨c, hc⟩ := h s
    exact ⟨c, SetLike.ext fun x ↦ by
      rw [mem_rightAnnihilator_span_finset_iff, ← Finset.coe_singleton,
        mem_rightAnnihilator_span_finset_iff]
      simpa only [Finset.mem_singleton, forall_eq] using hc x⟩

/-- Element-multiple characterization of left Property `(a.c.)`: `R` satisfies left `(a.c.)` if and
only if for every finite subset `s : Finset R`, there exists `c : R` such that
`(∀ a ∈ s, ∀ r : R, x * r * a = 0) ↔ ∀ r : R, x * r * c = 0` for all `x : R`. -/
theorem hasLeftAnnihilatorCondition_iff_mul_left :
    HasLeftAnnihilatorCondition R ↔
      ∀ s : Finset R, ∃ c : R, ∀ x : R,
        (∀ a ∈ s, ∀ r : R, x * r * a = 0) ↔ ∀ r : R, x * r * c = 0 := by
  rw [hasLeftAnnihilatorCondition_iff]
  refine ⟨fun h s ↦ ?_, fun h I hI ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (Ideal.span (s : Set R)) (Submodule.fg_span s.finite_toSet)
    exact ⟨c, fun x ↦ by
      have hx := SetLike.ext_iff.mp hc x
      rw [mem_leftAnnihilator_span_finset_iff, ← Finset.coe_singleton,
        mem_leftAnnihilator_span_finset_iff] at hx
      simpa only [Finset.mem_singleton, forall_eq] using hx⟩
  · obtain ⟨s, rfl⟩ := hI; obtain ⟨c, hc⟩ := h s
    exact ⟨c, SetLike.ext fun x ↦ by
      rw [mem_leftAnnihilator_span_finset_iff, ← Finset.coe_singleton,
        mem_leftAnnihilator_span_finset_iff]
      simpa only [Finset.mem_singleton, forall_eq] using hc x⟩

private theorem mulOpposite_mul_mul (a r x : Rᵐᵒᵖ) :
    a * r * x = MulOpposite.op (x.unop * r.unop * a.unop) :=
  MulOpposite.unop_injective (by simp [mul_assoc])

/-- Opposite-ring duality for Property `(a.c.)`: `R` satisfies left Property `(a.c.)` if and only
if `Rᵐᵒᵖ` satisfies right Property `(a.c.)`. -/
theorem hasLeftAnnihilatorCondition_iff_hasRightAnnihilatorCondition_mulOpposite :
    HasLeftAnnihilatorCondition R ↔ HasRightAnnihilatorCondition Rᵐᵒᵖ := by
  rw [hasLeftAnnihilatorCondition_iff_mul_left, hasRightAnnihilatorCondition_iff_mul_right]
  let opEmb : R ↪ Rᵐᵒᵖ := ⟨MulOpposite.op, MulOpposite.op_injective⟩
  let unopEmb : Rᵐᵒᵖ ↪ R := ⟨MulOpposite.unop, MulOpposite.unop_injective⟩
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (s.map unopEmb)
    exact ⟨MulOpposite.op c, fun x ↦ by
      have hx := hc x.unop
      simp_rw [mulOpposite_mul_mul, MulOpposite.op_eq_zero_iff, Finset.mem_map] at hx ⊢
      simpa [unopEmb] using hx⟩
  · obtain ⟨c, hc⟩ := h (s.map opEmb)
    exact ⟨c.unop, fun x ↦ by
      have hx := hc (MulOpposite.op x)
      simp_rw [mulOpposite_mul_mul, MulOpposite.op_eq_zero_iff, Finset.mem_map] at hx
      simpa [opEmb] using hx⟩

private theorem rightAnnihilator_span_one_sub_of_isLeftSemicentral {e : R}
    (he : IsLeftSemicentral e) :
    rightAnnihilator (Submodule.span Rᵐᵒᵖ {1 - e} : Set R) = Submodule.span Rᵐᵒᵖ {e} := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_span_singleton_op_iff_mul_eq_self he.isIdempotentElem]
    have h1e : (1 - e) * x = 0 :=
      mem_rightAnnihilator.mp hx (1 - e) (Submodule.subset_span (Set.mem_singleton (1 - e)))
    rw [sub_mul, one_mul, sub_eq_zero] at h1e
    exact h1e.symm
  · rw [mem_span_singleton_op_iff_mul_eq_self he.isIdempotentElem] at hx
    refine mem_rightAnnihilator.mpr fun s hs ↦ ?_
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [MulOpposite.smul_eq_mul_unop, ← hx, ← mul_assoc,
      (isLeftSemicentral_iff_one_sub_mul_eq_zero.mp he).2 q.unop, zero_mul]

private theorem leftAnnihilator_span_one_sub_of_isRightSemicentral {e : R}
    (he : IsRightSemicentral e) :
    leftAnnihilator ((Ideal.span {1 - e} : Ideal R) : Set R) = Ideal.span {e} := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem]
    have h1e : x * (1 - e) = 0 :=
      mem_leftAnnihilator.mp hx (1 - e) (Ideal.subset_span (Set.mem_singleton (1 - e)))
    rw [mul_sub, mul_one, sub_eq_zero] at h1e
    exact h1e.symm
  · rw [TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem] at hx
    refine mem_leftAnnihilator.mpr fun s hs ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [← hx, mul_assoc, ← mul_assoc e r (1 - e),
      (isRightSemicentral_iff_mul_one_sub_eq_zero.mp he).2 r, mul_zero]

/-- **Malki--Louzari (2024), Proposition 2.1 (right)**: every right p.q.-Baer ring satisfies right
Property `(a.c.)`. -/
instance IsRightPQBaer.toHasRightAnnihilatorCondition [IsRightPQBaer R] :
    HasRightAnnihilatorCondition R where
  exists_rightAnnihilator_eq_span I hI := by
    classical
    obtain ⟨s, rfl⟩ := hI
    let pick : R → R := fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose
    have hpick_sc : ∀ a : R, IsLeftSemicentral (pick a) :=
      fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose_spec.1
    have hpick_eq : ∀ a : R,
        rightAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) = Submodule.span Rᵐᵒᵖ {pick a} :=
      fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose_spec.2
    let es : List R := s.toList.map pick
    have hes : ∀ e ∈ es, IsLeftSemicentral e := by
      intro e he; obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; exact hpick_sc a
    refine ⟨1 - es.prod, ?_⟩
    rw [rightAnnihilator_span_one_sub_of_isLeftSemicentral (IsLeftSemicentral.list_prod hes),
      ← IsLeftSemicentral.iInf_span_op_list hes]
    ext x
    simp only [mem_rightAnnihilator_span_finset_iff, Submodule.mem_iInf, es, List.mem_map]
    refine ⟨fun hx e ⟨a, ha, hae⟩ ↦ ?_, fun hx a ha r ↦ ?_⟩
    · rw [← hae, ← hpick_eq a, ← Finset.coe_singleton, mem_rightAnnihilator_span_finset_iff]
      simpa using hx a (s.mem_toList.mp ha)
    · have hx' := hx (pick a) ⟨a, s.mem_toList.mpr ha, rfl⟩
      rw [← hpick_eq a, ← Finset.coe_singleton, mem_rightAnnihilator_span_finset_iff] at hx'
      exact hx' a (Finset.mem_singleton_self a) r

/-- **Malki--Louzari (2024), Proposition 2.1 (left)**: every left p.q.-Baer ring satisfies left
Property `(a.c.)`. -/
instance IsLeftPQBaer.toHasLeftAnnihilatorCondition [IsLeftPQBaer R] :
    HasLeftAnnihilatorCondition R where
  exists_leftAnnihilator_eq_span I hI := by
    classical
    obtain ⟨s, rfl⟩ := hI
    let pick : R → R := fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose
    have hpick_sc : ∀ a : R, IsRightSemicentral (pick a) :=
      fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose_spec.1
    have hpick_eq : ∀ a : R,
        leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {pick a} :=
      fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose_spec.2
    let es : List R := s.toList.map pick
    have hes : ∀ e ∈ es, IsRightSemicentral e := by
      intro e he; obtain ⟨a, _, rfl⟩ := List.mem_map.mp he; exact hpick_sc a
    refine ⟨1 - es.prod, ?_⟩
    rw [leftAnnihilator_span_one_sub_of_isRightSemicentral (IsRightSemicentral.list_prod hes),
      ← IsRightSemicentral.iInf_span_list hes]
    ext x
    simp only [mem_leftAnnihilator_span_finset_iff, Ideal.mem_iInf, es, List.mem_map]
    refine ⟨fun hx e ⟨a, ha, hae⟩ ↦ ?_, fun hx a ha r ↦ ?_⟩
    · rw [← hae, ← hpick_eq a, ← Finset.coe_singleton, mem_leftAnnihilator_span_finset_iff]
      simpa using hx a (s.mem_toList.mp ha)
    · have hx' := hx (pick a) ⟨a, s.mem_toList.mpr ha, rfl⟩
      rw [← hpick_eq a, ← Finset.coe_singleton, mem_leftAnnihilator_span_finset_iff] at hx'
      exact hx' a (Finset.mem_singleton_self a) r

/-- Every Baer ring satisfies right Property `(a.c.)`. -/
theorem IsBaer.toHasRightAnnihilatorCondition [IsBaer R] : HasRightAnnihilatorCondition R :=
  inferInstance

/-- Every Baer ring satisfies left Property `(a.c.)`. -/
theorem IsBaer.toHasLeftAnnihilatorCondition [IsBaer R] : HasLeftAnnihilatorCondition R :=
  inferInstance

/-- **Malki--Louzari (2024), Proposition 2.3 (right)**: every abelian (`Ring.IsIdempotentCentral`)
right p.p. ring satisfies right Property `(a.c.)`. -/
theorem IsRightPP.toHasRightAnnihilatorCondition_of_isIdempotentCentral [IsRightPP R]
    [Ring.IsIdempotentCentral R] : HasRightAnnihilatorCondition R := by
  let _ := IsRightPP.toIsRightPQBaer_of_isIdempotentCentral (R := R)
  exact inferInstance

/-- **Malki--Louzari (2024), Proposition 2.3 (left)**: every abelian (`Ring.IsIdempotentCentral`)
left p.p. ring satisfies left Property `(a.c.)`. -/
theorem IsLeftPP.toHasLeftAnnihilatorCondition_of_isIdempotentCentral [IsLeftPP R]
    [Ring.IsIdempotentCentral R] : HasLeftAnnihilatorCondition R := by
  let _ := IsLeftPP.toIsLeftPQBaer_of_isIdempotentCentral (R := R)
  exact inferInstance

end PropertyAC

end Ring

namespace RingEquiv

open Ring

variable {R S : Type*} [Ring R] [Ring S]

private theorem rightAnnihilator_image_eq_span_iff (σ : R ≃+* S) (T : Set R) (e : R) :
    rightAnnihilator (σ '' T) = Submodule.span Sᵐᵒᵖ {σ e} ↔
      rightAnnihilator T = Submodule.span Rᵐᵒᵖ {e} := by
  simp only [SetLike.ext_iff, mem_rightAnnihilator, Submodule.mem_span_singleton]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (σ x)
    refine ⟨fun hxT ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hx.mp fun s ⟨t, ht, hts⟩ ↦ by
        rw [← hts, ← map_mul, hxT t ht, map_zero]
      refine ⟨MulOpposite.op (σ.symm q.unop), σ.injective ?_⟩
      simpa [MulOpposite.smul_eq_mul_unop] using hq
    · exact fun t ht ↦ σ.injective (by
        simpa using hx.mpr ⟨MulOpposite.op (σ q.unop), by
          simpa [MulOpposite.smul_eq_mul_unop] using congrArg σ hq⟩ (σ t) ⟨t, ht, rfl⟩)
  · have hy := h (σ.symm y)
    refine ⟨fun hyT ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨q, hq⟩ := hy.mp fun t ht ↦ σ.injective (by simpa using hyT (σ t) ⟨t, ht, rfl⟩)
      refine ⟨MulOpposite.op (σ q.unop), σ.symm.injective ?_⟩
      simpa [MulOpposite.smul_eq_mul_unop] using hq
    · exact fun s ⟨t, ht, hts⟩ ↦ hts ▸ σ.symm.injective (by
        simpa using hy.mpr ⟨MulOpposite.op (σ.symm q.unop), by
          simpa [MulOpposite.smul_eq_mul_unop] using congrArg σ.symm hq⟩ t ht)

private theorem isBaer_of_ringEquiv (σ : R ≃+* S) (h : IsBaer R) : IsBaer S where
  exists_isIdempotentElem_rightAnnihilator U hU := by
    obtain ⟨u, hu⟩ := hU
    obtain ⟨e, he, hre⟩ := h.exists_isIdempotentElem_rightAnnihilator (σ ⁻¹' U) ⟨σ.symm u, by simpa⟩
    exact ⟨σ e, he.map σ, by
      rw [← Set.image_preimage_eq U σ.surjective, rightAnnihilator_image_eq_span_iff]; exact hre⟩

/-- Being a Baer ring is invariant under ring isomorphism. -/
theorem isBaer_iff (σ : R ≃+* S) : IsBaer R ↔ IsBaer S :=
  ⟨isBaer_of_ringEquiv σ, isBaer_of_ringEquiv σ.symm⟩

private theorem isRightPP_of_ringEquiv (σ : R ≃+* S) (h : IsRightPP R) : IsRightPP S where
  exists_isIdempotentElem_rightAnnihilator_singleton b := by
    obtain ⟨e, he, hre⟩ := h.exists_isIdempotentElem_rightAnnihilator_singleton (σ.symm b)
    exact ⟨σ e, he.map σ, by
      rw [← σ.apply_symm_apply b, ← Set.image_singleton, rightAnnihilator_image_eq_span_iff]
      exact hre⟩

/-- Being a right p.p. ring is invariant under ring isomorphism. -/
theorem isRightPP_iff (σ : R ≃+* S) : IsRightPP R ↔ IsRightPP S :=
  ⟨isRightPP_of_ringEquiv σ, isRightPP_of_ringEquiv σ.symm⟩

/-- Being a left p.p. ring is invariant under ring isomorphism. -/
theorem isLeftPP_iff (σ : R ≃+* S) : IsLeftPP R ↔ IsLeftPP S :=
  (isLeftPP_iff_isRightPP_mulOpposite.trans (isRightPP_iff σ.op)).trans
    isLeftPP_iff_isRightPP_mulOpposite.symm

private theorem isRightPQBaer_of_ringEquiv (σ : R ≃+* S) (h : IsRightPQBaer R) :
    IsRightPQBaer S where
  exists_isIdempotentElem_rightAnnihilator_span b := by
    obtain ⟨e, he, hre⟩ := h.exists_isIdempotentElem_rightAnnihilator_span (σ.symm b)
    have himg : σ '' (Submodule.span Rᵐᵒᵖ {σ.symm b} : Set R) =
        (Submodule.span Sᵐᵒᵖ {b} : Set S) := by
      ext y; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨fun ⟨x, ⟨q, hq⟩, hxy⟩ ↦ ⟨MulOpposite.op (σ q.unop), by
          simpa [MulOpposite.smul_eq_mul_unop, ← hxy] using congrArg σ hq⟩,
        fun ⟨q, hq⟩ ↦ ⟨σ.symm b * σ.symm q.unop, ⟨MulOpposite.op (σ.symm q.unop), rfl⟩, by
          simpa [MulOpposite.smul_eq_mul_unop] using hq⟩⟩
    exact ⟨σ e, he.map σ, by rw [← himg, rightAnnihilator_image_eq_span_iff]; exact hre⟩

/-- Being a right p.q.-Baer ring is invariant under ring isomorphism. -/
theorem isRightPQBaer_iff (σ : R ≃+* S) : IsRightPQBaer R ↔ IsRightPQBaer S :=
  ⟨isRightPQBaer_of_ringEquiv σ, isRightPQBaer_of_ringEquiv σ.symm⟩

/-- Being a left p.q.-Baer ring is invariant under ring isomorphism. -/
theorem isLeftPQBaer_iff (σ : R ≃+* S) : IsLeftPQBaer R ↔ IsLeftPQBaer S :=
  (isLeftPQBaer_iff_isRightPQBaer_mulOpposite.trans (isRightPQBaer_iff σ.op)).trans
    isLeftPQBaer_iff_isRightPQBaer_mulOpposite.symm

private theorem hasRightAnnihilatorCondition_of_ringEquiv (σ : R ≃+* S)
    (h : HasRightAnnihilatorCondition R) : HasRightAnnihilatorCondition S := by
  rw [hasRightAnnihilatorCondition_iff_mul_right] at h ⊢
  intro s; obtain ⟨c, hc⟩ := h (s.map σ.symm.toEquiv.toEmbedding)
  refine ⟨σ c, fun y ↦ ?_⟩
  have hy := hc (σ.symm y); simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
  refine ⟨fun h1 q ↦ σ.symm.injective ?_, fun h2 b hb q ↦ σ.symm.injective ?_⟩
  · simpa using (hy.mp fun a ⟨b, hb, hab⟩ r ↦
      σ.injective (by simpa [← hab] using h1 b hb (σ r))) (σ.symm q)
  · simpa using (hy.mpr fun r ↦ σ.injective (by simpa using h2 (σ r)))
      (σ.symm b) ⟨b, hb, rfl⟩ (σ.symm q)

/-- Right Property `(a.c.)` is invariant under ring isomorphism. -/
theorem hasRightAnnihilatorCondition_iff (σ : R ≃+* S) :
    HasRightAnnihilatorCondition R ↔ HasRightAnnihilatorCondition S :=
  ⟨hasRightAnnihilatorCondition_of_ringEquiv σ,
    hasRightAnnihilatorCondition_of_ringEquiv σ.symm⟩

/-- Left Property `(a.c.)` is invariant under ring isomorphism. -/
theorem hasLeftAnnihilatorCondition_iff (σ : R ≃+* S) :
    HasLeftAnnihilatorCondition R ↔ HasLeftAnnihilatorCondition S :=
  (hasLeftAnnihilatorCondition_iff_hasRightAnnihilatorCondition_mulOpposite.trans
    (hasRightAnnihilatorCondition_iff σ.op)).trans
    hasLeftAnnihilatorCondition_iff_hasRightAnnihilatorCondition_mulOpposite.symm

end RingEquiv

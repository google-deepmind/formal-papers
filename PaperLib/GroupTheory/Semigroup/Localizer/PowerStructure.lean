module

public import PaperLib.GroupTheory.Semigroup.Localizer.Basic

/-!
# Absorption, Hereditariness, and Idempotent Collapse in Power Semigroup Localizers

This module proves the structural theorems for localizers inside subsemigroups `D` of
`PowerSemigroup S`: left and right absorption (`mul_eq_self_of_mem_lLoc`,
`mul_eq_self_of_mem_rLoc`), hereditariness of left, right, and two-sided localizers
(`isHereditary_lLoc`, `isHereditary_rLoc`, `isHereditary_Loc`, and their total-gauge `_univ`
specializations), right-zero and left-zero idempotent band rigidity (`rightZero_of_mem_lLoc`,
`leftZero_of_mem_rLoc`, and `_univ` specializations), singleton idempotent collapse and uniqueness
(`exists_idempotent_singleton_of_mem_Loc`, `exists_idempotent_singleton_of_mem_Loc_univ`,
`unique_idempotent_singleton_mem_Loc`), and sandwich-product singleton extraction
(`singleton_of_mul_singleton`).

## Main declarations

- `PowerSemigroup.mul_eq_self_of_mem_lLoc`, `PowerSemigroup.mul_eq_self_of_mem_rLoc`.
- `PowerSemigroup.isHereditary_lLoc`, `PowerSemigroup.isHereditary_rLoc`,
  `PowerSemigroup.isHereditary_Loc`, `PowerSemigroup.isHereditary_lLoc_univ`,
  `PowerSemigroup.isHereditary_rLoc_univ`, `PowerSemigroup.isHereditary_Loc_univ`.
- `PowerSemigroup.rightZero_of_mem_lLoc`, `PowerSemigroup.rightZero_of_mem_lLoc_univ`,
  `PowerSemigroup.leftZero_of_mem_rLoc`, `PowerSemigroup.leftZero_of_mem_rLoc_univ`.
- `PowerSemigroup.exists_idempotent_singleton_of_mem_Loc`,
  `PowerSemigroup.exists_idempotent_singleton_of_mem_Loc_univ`,
  `PowerSemigroup.unique_idempotent_singleton_mem_Loc`,
  `PowerSemigroup.singleton_of_mul_singleton`.

## References

* Shuolin Liu, Salvatore Tringali, *Kobayashi's problem for power semigroups of inverse
  semigroups*, arXiv:2610.29525 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace PowerSemigroup

/-- Membership `x ∈ X` yields the order relation `singleton x ≤ X` in `PowerSemigroup S`. -/
lemma singleton_le_of_mem {S : Type*} {X : PowerSemigroup S} {x : S} (hx : x ∈ X) :
    singleton x ≤ X := Set.singleton_subset_iff.mpr hx

section DualityHelpers

variable {S : Type*} [Semigroup S]

private def opSubsemigroup (D : Subsemigroup (PowerSemigroup S)) :
    Subsemigroup (PowerSemigroup Sᵐᵒᵖ) where
  carrier := {W : PowerSemigroup Sᵐᵒᵖ | (opMulEquiv W).unop ∈ D}
  mul_mem' h₁ h₂ := by rw [Set.mem_ofPred_eq, map_mul, MulOpposite.unop_mul]; exact D.mul_mem h₂ h₁

private def opSubsemigroupEquiv (D : Subsemigroup (PowerSemigroup S)) :
    opSubsemigroup D ≃* Dᵐᵒᵖ where
  toFun W := MulOpposite.op ⟨(opMulEquiv W.val).unop, W.property⟩
  invFun Z := ⟨opMulEquiv.symm (MulOpposite.op Z.unop.val), by
    change (opMulEquiv (opMulEquiv.symm (MulOpposite.op Z.unop.val))).unop ∈ D
    rw [opMulEquiv.apply_symm_apply, MulOpposite.unop_op]; exact Z.unop.property⟩
  left_inv W := Subtype.ext (opMulEquiv.symm_apply_apply W.val)
  right_inv Z := MulOpposite.unop_injective (Subtype.ext
    (by simp only [MulOpposite.unop_op, opMulEquiv.apply_symm_apply]))
  map_mul' W₁ W₂ := MulOpposite.unop_injective (Subtype.ext (by
    change (opMulEquiv ((W₁ * W₂ : opSubsemigroup D) : PowerSemigroup Sᵐᵒᵖ)).unop =
      (opMulEquiv (W₂ : PowerSemigroup Sᵐᵒᵖ)).unop * (opMulEquiv (W₁ : PowerSemigroup Sᵐᵒᵖ)).unop
    rw [MulMemClass.coe_mul, map_mul, MulOpposite.unop_mul]))

private def opTheta (D : Subsemigroup (PowerSemigroup S))
    (θ : D → Set D) : opSubsemigroup D → Set (opSubsemigroup D) :=
  fun W ↦ (opSubsemigroupEquiv D).symm '' (MulOpposite.op '' θ (opSubsemigroupEquiv D W).unop)

private lemma coe_opSubsemigroupEquiv_symm (D : Subsemigroup (PowerSemigroup S)) (Z : D) :
    (((opSubsemigroupEquiv D).symm (MulOpposite.op Z) : opSubsemigroup D) :
      PowerSemigroup Sᵐᵒᵖ) = opMulEquiv.symm (MulOpposite.op (Z : PowerSemigroup S)) := rfl

private lemma symm_op_le_iff (D : Subsemigroup (PowerSemigroup S)) (X : PowerSemigroup S) (Z : D) :
    opMulEquiv.symm (MulOpposite.op X) ≤
      ((opSubsemigroupEquiv D).symm (MulOpposite.op Z) : opSubsemigroup D) ↔
      X ≤ (Z : PowerSemigroup S) := by
  rw [← unop_opMulEquiv_le_iff, coe_opSubsemigroupEquiv_symm, opMulEquiv.apply_symm_apply,
    opMulEquiv.apply_symm_apply, MulOpposite.unop_op, MulOpposite.unop_op]

private lemma opTheta_mem_lLoc_iff (D : Subsemigroup (PowerSemigroup S)) (θ : D → Set D)
    (A X : D) :
    (opSubsemigroupEquiv D).symm (MulOpposite.op X) ∈
      Semigroup.lLoc ((opSubsemigroupEquiv D).symm (MulOpposite.op A)) (opTheta D θ) ↔
      X ∈ Semigroup.rLoc A θ :=
  (MulEquiv.mem_lLoc_iff (opSubsemigroupEquiv D).symm).trans Semigroup.op_mem_lLoc_iff_mem_rLoc

private lemma opTheta_isHereditary {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ Z : D, IsHereditary (Subtype.val '' θ Z)) :
    ∀ W : opSubsemigroup D, IsHereditary (Subtype.val '' opTheta D θ W) := by
  rintro W _ U₂ ⟨_, ⟨_, ⟨Z₁, hZ₁, rfl⟩, rfl⟩, rfl⟩ hU₂
  have hle : (opMulEquiv U₂).unop ≤ (Z₁ : PowerSemigroup S) := by
    simpa only [coe_opSubsemigroupEquiv_symm, opMulEquiv.apply_symm_apply, MulOpposite.unop_op]
      using unop_opMulEquiv_le_iff.mpr hU₂
  obtain ⟨Z₂, hZ₂, hZ₂_eq⟩ := hher _ ⟨Z₁, hZ₁, rfl⟩ hle
  exact ⟨(opSubsemigroupEquiv D).symm (MulOpposite.op Z₂), ⟨_, ⟨Z₂, hZ₂, rfl⟩, rfl⟩, by
    rw [coe_opSubsemigroupEquiv_symm, hZ₂_eq, MulOpposite.op_unop, opMulEquiv.symm_apply_apply]⟩

private lemma opTheta_isUnionClosed {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hunion : ∀ Z : D, IsUnionClosed (Subtype.val '' θ Z)) :
    ∀ W : opSubsemigroup D, IsUnionClosed (Subtype.val '' opTheta D θ W) := by
  rintro W _ _ ⟨_, ⟨_, ⟨Z₁, hZ₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨Z₂, hZ₂, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨Z₃, hZ₃, hZ₃_eq⟩ := hunion _ ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩
  refine ⟨(opSubsemigroupEquiv D).symm (MulOpposite.op Z₃), ⟨_, ⟨Z₃, hZ₃, rfl⟩, rfl⟩,
    opMulEquiv.injective (MulOpposite.unop_injective ?_)⟩
  simp only [coe_opSubsemigroupEquiv_symm, hZ₃_eq, opMulEquiv.apply_symm_apply,
    MulOpposite.unop_op, unop_opMulEquiv_union]

private lemma opTheta_refl {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hrefl : ∀ Z : D, Z ∈ θ Z) : ∀ W : opSubsemigroup D, W ∈ opTheta D θ W := fun W ↦
  ⟨MulOpposite.op (opSubsemigroupEquiv D W).unop, ⟨_, hrefl _, rfl⟩,
    by rw [MulOpposite.op_unop, (opSubsemigroupEquiv D).symm_apply_apply]⟩

private lemma opTheta_mono {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hmono : ∀ ⦃Z₁ Z₂ : D⦄, (Z₁ : PowerSemigroup S) ≤ Z₂ → θ Z₁ ⊆ θ Z₂) :
    ∀ ⦃W₁ W₂ : opSubsemigroup D⦄,
      (W₁ : PowerSemigroup Sᵐᵒᵖ) ≤ W₂ → opTheta D θ W₁ ⊆ opTheta D θ W₂ :=
  fun _ _ hW _ ⟨y, hy, hyx⟩ ↦ ⟨y, Set.image_mono (hmono (unop_opMulEquiv_le_iff.mpr hW)) hy, hyx⟩

end DualityHelpers

section LocalizerTheorems

variable {S : Type*} [Semigroup S]

private lemma eq_of_le_of_mul_eq {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D} {A X : D}
    (hθ : IsHereditary (Subtype.val '' θ X)) (hX : X ∈ Semigroup.lLoc A θ)
    {W : PowerSemigroup S} (hWX : W ≤ X) (hAW : (A : PowerSemigroup S) * W = X) : W = X := by
  obtain ⟨Z, hZ, hZW⟩ := hθ ⟨X, hX.1, rfl⟩ hWX
  exact hZW.symm.trans (congrArg Subtype.val (hX.2.2 Z hZ (Subtype.ext (by
    change (A : PowerSemigroup S) * (Z : PowerSemigroup S) = X; rw [hZW, hAW]))))

private lemma exists_left_fix_of_mem_lLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    {A X : D} (hθ : IsHereditary (Subtype.val '' θ X)) (hA : A * A = A)
    (hX : X ∈ Semigroup.lLoc A θ) {x : S} (hx : x ∈ (X : PowerSemigroup S)) :
    ∃ a ∈ (A : PowerSemigroup S), a * x = x := by
  by_contra hnot
  have hAX : (A : PowerSemigroup S) * (X : PowerSemigroup S) = X := congrArg Subtype.val hX.2.1
  have hAA : (A : PowerSemigroup S) * (A : PowerSemigroup S) = A := congrArg Subtype.val hA
  obtain ⟨a₀, ha₀, x₀, hx₀, ha₀x₀⟩ := mem_mul.mp (hAX ▸ hx)
  have hx₀_ne : x₀ ≠ x := fun h ↦ hnot ⟨a₀, ha₀, h ▸ ha₀x₀⟩
  let W : PowerSemigroup S := ⟨(X : Set S) \ {x}, ⟨x₀, hx₀, hx₀_ne⟩⟩
  have hAW : (A : PowerSemigroup S) * W = X := by
    ext w; rw [mem_mul]
    refine ⟨fun ⟨a, ha, u, ⟨huX, _⟩, h⟩ ↦ hAX ▸ mem_mul.mpr ⟨a, ha, u, huX, h⟩, fun hw ↦ ?_⟩
    obtain ⟨a₁, ha₁, x₁, hx₁, rfl⟩ := mem_mul.mp (hAX ▸ hw)
    by_cases hx₁x : x₁ = x
    · subst hx₁x; exact ⟨a₁ * a₀, hAA ▸ mem_mul.mpr ⟨a₁, ha₁, a₀, ha₀, rfl⟩,
        x₀, ⟨hx₀, hx₀_ne⟩, by rw [mul_assoc, ha₀x₀]⟩
    · exact ⟨a₁, ha₁, x₁, ⟨hx₁, hx₁x⟩, rfl⟩
  exact (SetLike.ext_iff.mp (eq_of_le_of_mul_eq hθ hX Set.sdiff_subset hAW) x).mpr hx |>.2 rfl

/-- **Left localizer absorption**: if `A : D` is idempotent, `X ∈ Semigroup.lLoc A θ`, and each
`Subtype.val '' θ Z` is hereditary, then `B * Y = Y` for all `B ≤ A` and `Y ≤ X`. -/
theorem mul_eq_self_of_mem_lLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hθ : ∀ Z : D, IsHereditary (Subtype.val '' θ Z))
    {A X : D} (hA : A * A = A) (hX : X ∈ Semigroup.lLoc A θ)
    {B Y : PowerSemigroup S} (hBA : B ≤ A) (hYX : Y ≤ X) : B * Y = Y := by
  have hAX : (A : PowerSemigroup S) * (X : PowerSemigroup S) = X := congrArg Subtype.val hX.2.1
  have hact : ∀ b ∈ (A : PowerSemigroup S), ∀ x ∈ (X : PowerSemigroup S), b * x = x := by
    intro b hb x hx; by_contra hbx
    set y : S := b * x
    have hyX : y ∈ (X : PowerSemigroup S) := hAX ▸ mem_mul.mpr ⟨b, hb, x, hx, rfl⟩
    let W : PowerSemigroup S := ⟨(X : Set S) \ {y}, ⟨x, hx, fun h ↦ hbx h.symm⟩⟩
    have hAW : (A : PowerSemigroup S) * W = X := by
      ext w; rw [mem_mul]
      refine ⟨fun ⟨a, ha, u, ⟨huX, _⟩, h⟩ ↦ hAX ▸ mem_mul.mpr ⟨a, ha, u, huX, h⟩, fun hw ↦ ?_⟩
      by_cases hwy : w = y
      · subst hwy; exact ⟨b, hb, x, ⟨hx, fun h ↦ hbx h.symm⟩, rfl⟩
      · obtain ⟨a, ha, haw⟩ := exists_left_fix_of_mem_lLoc (hθ X) hA hX hw
        exact ⟨a, ha, w, ⟨hw, hwy⟩, haw⟩
    exact (SetLike.ext_iff.mp (eq_of_le_of_mul_eq (hθ X) hX Set.sdiff_subset hAW) y).mpr
      hyX |>.2 rfl
  ext z; rw [mem_mul]
  refine ⟨fun ⟨b, hb, y, hy, hby⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rwa [← hby, hact b (hBA hb) y (hYX hy)]
  · obtain ⟨b, hb⟩ := B.coe_nonempty; exact ⟨b, hb, z, hz, hact b (hBA hb) z (hYX hz)⟩

/-- **Right localizer absorption**: if `A : D` is idempotent, `X ∈ Semigroup.rLoc A θ`, and each
`Subtype.val '' θ Z` is hereditary, then `Y * B = Y` for all `B ≤ A` and `Y ≤ X`. -/
theorem mul_eq_self_of_mem_rLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hθ : ∀ Z : D, IsHereditary (Subtype.val '' θ Z))
    {A X : D} (hA : A * A = A) (hX : X ∈ Semigroup.rLoc A θ)
    {B Y : PowerSemigroup S} (hBA : B ≤ A) (hYX : Y ≤ X) : Y * B = Y := by
  let A' := (opSubsemigroupEquiv D).symm (MulOpposite.op A)
  have hA' : A' * A' = A' := by rw [← map_mul, ← MulOpposite.op_mul, hA]
  have hmul := congrArg (fun W ↦ (opMulEquiv W).unop)
    (mul_eq_self_of_mem_lLoc (opTheta_isHereditary hθ) hA'
      ((opTheta_mem_lLoc_iff D θ A X).mpr hX)
      ((symm_op_le_iff D B A).mpr hBA) ((symm_op_le_iff D Y X).mpr hYX))
  simpa only [map_mul, MulOpposite.unop_mul, opMulEquiv.apply_symm_apply, MulOpposite.unop_op]
    using hmul

/-- **Hereditariness of left localizers**: under hereditary, union-closed, reflexive, and
monotone hypotheses on `θ`, `Subtype.val '' Semigroup.lLoc A θ` is hereditary for every
idempotent `A : D`. -/
theorem isHereditary_lLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.lLoc A θ) := by
  rintro U₁ U₂ ⟨X, hX, rfl⟩ hU₂
  obtain ⟨hX_mem, hAX, huniq⟩ := Semigroup.mem_lLoc_iff.mp hX
  obtain ⟨Y, _, rfl⟩ := hher X ⟨X, hX_mem, rfl⟩ hU₂
  refine ⟨Y, Semigroup.mem_lLoc_iff.mpr ⟨hrefl Y,
    Subtype.ext (mul_eq_self_of_mem_lLoc hher hA hX le_rfl hU₂), fun Z hZY hAZ ↦ ?_⟩, rfl⟩
  obtain ⟨W, hWX_mem, hW_eq⟩ := hunion X ⟨X, hX_mem, rfl⟩ ⟨Z, hmono hU₂ hZY, rfl⟩
  have hAX' : (A : PowerSemigroup S) * (X : PowerSemigroup S) = X := congrArg Subtype.val hAX
  have hAZ' : (A : PowerSemigroup S) * (Z : PowerSemigroup S) = Y := congrArg Subtype.val hAZ
  have hAW : A * W = X := Subtype.ext <| by
    change (A : PowerSemigroup S) * (W : PowerSemigroup S) = X
    rw [hW_eq, mul_union, hAX', hAZ']
    exact SetLike.coe_injective (Set.union_eq_self_of_subset_right hU₂)
  have hZX_le : (Z : PowerSemigroup S) ≤ X :=
    (hW_eq.symm.trans (congrArg Subtype.val (huniq W hWX_mem hAW))) ▸
      le_union_right (X : PowerSemigroup S) Z
  exact Subtype.ext ((mul_eq_self_of_mem_lLoc hher hA hX le_rfl hZX_le).symm.trans hAZ')

/-- **Hereditariness of right localizers**: under hereditary, union-closed, reflexive, and
monotone hypotheses on `θ`, `Subtype.val '' Semigroup.rLoc A θ` is hereditary for every
idempotent `A : D`. -/
theorem isHereditary_rLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.rLoc A θ) := by
  rintro U₁ U₂ ⟨X, hX, rfl⟩ hU₂
  let A' := (opSubsemigroupEquiv D).symm (MulOpposite.op A)
  have hA' : A' * A' = A' := by rw [← map_mul, ← MulOpposite.op_mul, hA]
  have hher' := isHereditary_lLoc (opTheta_isHereditary hher) (opTheta_isUnionClosed hunion)
    (opTheta_refl hrefl) (opTheta_mono hmono) hA'
  obtain ⟨Y', hY', hY'_eq⟩ := hher'
    ⟨_, (opTheta_mem_lLoc_iff D θ A X).mpr hX, rfl⟩ ((symm_op_le_iff D U₂ X).mpr hU₂)
  let Y : D := (opSubsemigroupEquiv D Y').unop
  refine ⟨Y, (opTheta_mem_lLoc_iff D θ A Y).mp (by
    simpa only [Y, MulOpposite.op_unop, (opSubsemigroupEquiv D).symm_apply_apply] using hY'), ?_⟩
  rw [← MulOpposite.unop_op U₂, ← opMulEquiv.apply_symm_apply (MulOpposite.op U₂), ← hY'_eq]; rfl

/-- **Hereditariness of two-sided localizers**: under hereditary, union-closed, reflexive, and
monotone hypotheses on `θ`, `Subtype.val '' Semigroup.Loc A θ` is hereditary for every
idempotent `A : D`. -/
theorem isHereditary_Loc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.Loc A θ) := by
  rw [Semigroup.Loc_def, Set.image_inter Subtype.val_injective]
  exact (isHereditary_lLoc hher hunion hrefl hmono hA).inter
    (isHereditary_rLoc hher hunion hrefl hmono hA)

private lemma isHereditary_univ_val {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S))) (X : D) :
    IsHereditary (Subtype.val '' (fun _ : D ↦ (Set.univ : Set D)) X) :=
  Subtype.coe_image_univ (D : Set (PowerSemigroup S)) ▸ hher

private lemma isUnionClosed_univ_val {D : Subsemigroup (PowerSemigroup S)}
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S))) (X : D) :
    IsUnionClosed (Subtype.val '' (fun _ : D ↦ (Set.univ : Set D)) X) :=
  Subtype.coe_image_univ (D : Set (PowerSemigroup S)) ▸ hunion

/-- Universal-family specialization of `PowerSemigroup.isHereditary_lLoc`. -/
theorem isHereditary_lLoc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S))) {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.lLoc A (fun _ ↦ Set.univ)) :=
  isHereditary_lLoc (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA

/-- Universal-family specialization of `PowerSemigroup.isHereditary_rLoc`. -/
theorem isHereditary_rLoc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S))) {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.rLoc A (fun _ ↦ Set.univ)) :=
  isHereditary_rLoc (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA

/-- Universal-family specialization of `PowerSemigroup.isHereditary_Loc`. -/
theorem isHereditary_Loc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S))) {A : D} (hA : A * A = A) :
    IsHereditary (Subtype.val '' Semigroup.Loc A (fun _ ↦ Set.univ)) :=
  isHereditary_Loc (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA

/-- **Right-zero idempotent band rigidity for left localizers**: if `A : D` is idempotent and
`E ∈ Semigroup.lLoc A θ` satisfies `(E : PowerSemigroup S) * E ≤ E` and
`Semigroup.lLoc A θ ⊆ Set.range (fun X : D ↦ E * X)`, then `E` is a right-zero semigroup of
idempotents whose left-multiplication range agrees with `singleton e * ·` for every `e ∈ E`. -/
theorem rightZero_of_mem_lLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.lLoc A θ)
    (hrange : Semigroup.lLoc A θ ⊆ Set.range (fun X : D ↦ E * X)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = y) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (E : PowerSemigroup S) * X) =
          Set.range (fun X : D ↦ singleton e * X) := by
  have hrz : ∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = y := by
    intro x hx y hy
    obtain ⟨Y, hY, hY_eq⟩ := isHereditary_lLoc hher hunion hrefl hmono hA
      ⟨E, hE, rfl⟩ (singleton_le_of_mem hy)
    obtain ⟨X, hEX⟩ := hrange hY
    have hEX_set : (E : PowerSemigroup S) * (X : PowerSemigroup S) = singleton y :=
      (congrArg Subtype.val hEX).trans hY_eq
    obtain ⟨z, hz⟩ := (X : PowerSemigroup S).coe_nonempty
    have hxz : x * z = y := mem_singleton_iff.mp (hEX_set ▸ mem_mul.mpr ⟨x, hx, z, hz, rfl⟩)
    have hxxz : (x * x) * z = y := mem_singleton_iff.mp
      (hEX_set ▸ mem_mul.mpr ⟨x * x, hEE (mem_mul.mpr ⟨x, hx, x, hx, rfl⟩), z, hz, rfl⟩)
    exact (congrArg (x * ·) hxz).symm.trans ((mul_assoc x x z).symm.trans hxxz)
  refine ⟨hrz, fun x hx ↦ InverseSemigroup.mem_idempotents_iff.mpr (hrz x hx x hx), fun e he ↦ ?_⟩
  obtain ⟨E_e, -, hEe_eq⟩ := hher E ⟨E, hrefl E, rfl⟩ (singleton_le_of_mem he)
  have hE_se : (E : PowerSemigroup S) * singleton e = singleton e := by
    ext w; rw [mem_mul, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, u, hu, hxu⟩ ↦ hxu ▸ (mem_singleton_iff.mp hu) ▸ hrz x hx e he,
      fun hw ↦ ⟨e, he, e, mem_singleton_iff.mpr rfl, (hrz e he e he).trans hw.symm⟩⟩
  ext U; constructor
  · rintro ⟨X, rfl⟩; refine ⟨E * X, ext fun w ↦ ?_⟩
    simp only [MulMemClass.coe_mul, mem_mul]
    exact ⟨fun ⟨u, hu, z, hz, huz⟩ ↦ by
        obtain ⟨x, hx, v, hv, rfl⟩ := mem_mul.mp hz
        exact ⟨e * x, hEE (mem_mul.mpr ⟨e, he, x, hx, rfl⟩), v, hv,
          by rw [← huz, mem_singleton_iff.mp hu, mul_assoc]⟩,
      fun ⟨x, hx, v, hv, hxv⟩ ↦ ⟨e, mem_singleton_iff.mpr rfl, x * v,
        mem_mul.mpr ⟨x, hx, v, hv, rfl⟩, by rw [← mul_assoc, hrz e he x hx, hxv]⟩⟩
  · rintro ⟨X, rfl⟩; refine ⟨E_e * X, ?_⟩
    change (E : PowerSemigroup S) * ((E_e : PowerSemigroup S) * X) = singleton e * X
    rw [hEe_eq, ← mul_assoc, hE_se]

/-- Universal-family specialization of `PowerSemigroup.rightZero_of_mem_lLoc`. -/
theorem rightZero_of_mem_lLoc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.lLoc A (fun _ ↦ Set.univ))
    (hrange : Semigroup.lLoc A (fun _ ↦ Set.univ) ⊆ Set.range (fun X : D ↦ E * X)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = y) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (E : PowerSemigroup S) * X) =
          Set.range (fun X : D ↦ singleton e * X) :=
  rightZero_of_mem_lLoc (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA hEE hE hrange

/-- **Left-zero idempotent band rigidity for right localizers**: if `A : D` is idempotent and
`E ∈ Semigroup.rLoc A θ` satisfies `(E : PowerSemigroup S) * E ≤ E` and
`Semigroup.rLoc A θ ⊆ Set.range (fun X : D ↦ X * E)`, then `E` is a left-zero semigroup of
idempotents whose right-multiplication range agrees with `· * singleton e` for every `e ∈ E`. -/
theorem leftZero_of_mem_rLoc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.rLoc A θ)
    (hrange : Semigroup.rLoc A θ ⊆ Set.range (fun X : D ↦ X * E)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = x) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (X : PowerSemigroup S) * E) =
          Set.range (fun X : D ↦ X * singleton e) := by
  let A' := (opSubsemigroupEquiv D).symm (MulOpposite.op A)
  let E' := (opSubsemigroupEquiv D).symm (MulOpposite.op E)
  have hE'_eq : (opMulEquiv (E' : PowerSemigroup Sᵐᵒᵖ)).unop = E := by
    rw [coe_opSubsemigroupEquiv_symm, opMulEquiv.apply_symm_apply, MulOpposite.unop_op]
  have hA' : A' * A' = A' := by rw [← map_mul, ← MulOpposite.op_mul, hA]
  have hEE' : (E' : PowerSemigroup Sᵐᵒᵖ) * E' ≤ E' :=
    unop_opMulEquiv_le_iff.mp (by rw [map_mul, MulOpposite.unop_mul, hE'_eq]; exact hEE)
  have hrange' : Semigroup.lLoc A' (opTheta D θ) ⊆
      Set.range (fun X' : opSubsemigroup D ↦ E' * X') := by
    intro Z' hZ'
    let Z : D := (opSubsemigroupEquiv D Z').unop
    obtain ⟨X, hXE⟩ := hrange ((opTheta_mem_lLoc_iff D θ A Z).mp (by
      simpa only [Z, MulOpposite.op_unop, (opSubsemigroupEquiv D).symm_apply_apply] using hZ'))
    have hXE' : X * E = Z := hXE
    refine ⟨(opSubsemigroupEquiv D).symm (MulOpposite.op X), ?_⟩
    change (opSubsemigroupEquiv D).symm (MulOpposite.op E) *
      (opSubsemigroupEquiv D).symm (MulOpposite.op X) = Z'
    rw [← map_mul, ← MulOpposite.op_mul, hXE', MulOpposite.op_unop,
      (opSubsemigroupEquiv D).symm_apply_apply]
  obtain ⟨hlz', hidem', hreg'⟩ := rightZero_of_mem_lLoc (opTheta_isHereditary hher)
    (opTheta_isUnionClosed hunion) (opTheta_refl hrefl) (opTheta_mono hmono)
    hA' hEE' ((opTheta_mem_lLoc_iff D θ A E).mpr hE) hrange'
  have hmemE' : ∀ {x : S}, x ∈ (E : PowerSemigroup S) →
      MulOpposite.op x ∈ (E' : PowerSemigroup Sᵐᵒᵖ) :=
    fun hx ↦ mem_unop_opMulEquiv.mp (hE'_eq.symm ▸ hx)
  refine ⟨fun x hx y hy ↦ MulOpposite.op_injective (hlz' _ (hmemE' hy) _ (hmemE' hx)),
    fun x hx ↦ InverseSemigroup.mem_idempotents_op_iff.mp (hidem' (hmemE' hx)), fun e he ↦ ?_⟩
  have h_range_swap : ∀ (F : PowerSemigroup Sᵐᵒᵖ) (G : PowerSemigroup S),
      (opMulEquiv F).unop = G → Set.range (fun X : D ↦ (X : PowerSemigroup S) * G) =
        {U : PowerSemigroup S | opMulEquiv.symm (MulOpposite.op U) ∈
          Set.range (fun X' : opSubsemigroup D ↦ F * (X' : PowerSemigroup Sᵐᵒᵖ))} := by
    intro F G hFG; ext U; constructor
    · rintro ⟨X, rfl⟩
      refine ⟨(opSubsemigroupEquiv D).symm (MulOpposite.op X),
        opMulEquiv.injective (MulOpposite.unop_injective ?_)⟩
      rw [map_mul, MulOpposite.unop_mul, coe_opSubsemigroupEquiv_symm,
        opMulEquiv.apply_symm_apply, MulOpposite.unop_op, hFG,
        opMulEquiv.apply_symm_apply, MulOpposite.unop_op]
    · rintro ⟨X', hX'⟩; refine ⟨(opSubsemigroupEquiv D X').unop, ?_⟩
      have h1 := congrArg (fun W ↦ (opMulEquiv W).unop) hX'
      rw [map_mul, MulOpposite.unop_mul, hFG, opMulEquiv.apply_symm_apply,
        MulOpposite.unop_op] at h1
      exact h1
  rw [h_range_swap E' E hE'_eq, hreg' (MulOpposite.op e) (hmemE' he),
    ← h_range_swap (singleton (MulOpposite.op e)) (singleton e)
      (by rw [opMulEquiv_singleton, MulOpposite.unop_op, MulOpposite.unop_op])]

/-- Universal-family specialization of `PowerSemigroup.leftZero_of_mem_rLoc`. -/
theorem leftZero_of_mem_rLoc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.rLoc A (fun _ ↦ Set.univ))
    (hrange : Semigroup.rLoc A (fun _ ↦ Set.univ) ⊆ Set.range (fun X : D ↦ X * E)) :
    (∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x * y = x) ∧
      (E : Set S) ⊆ InverseSemigroup.idempotents S ∧
      ∀ e ∈ (E : PowerSemigroup S),
        Set.range (fun X : D ↦ (X : PowerSemigroup S) * E) =
          Set.range (fun X : D ↦ X * singleton e) :=
  leftZero_of_mem_rLoc (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA hEE hE hrange

/-- **Singleton idempotent extraction from two-sided localizers**: if `A : D` is idempotent and
`E ∈ Semigroup.Loc A θ` satisfies `(E : PowerSemigroup S) * E ≤ E` and
`Semigroup.Loc A θ ⊆ Set.range (fun X : D ↦ E * X * E)`, then `(E : PowerSemigroup S)` is a
singleton `{e}` for a unique idempotent `e ∈ InverseSemigroup.idempotents S`. -/
theorem exists_idempotent_singleton_of_mem_Loc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    (hher : ∀ X : D, IsHereditary (Subtype.val '' θ X))
    (hunion : ∀ X : D, IsUnionClosed (Subtype.val '' θ X))
    (hrefl : ∀ X : D, X ∈ θ X)
    (hmono : ∀ ⦃X Y : D⦄, (X : PowerSemigroup S) ≤ Y → θ X ⊆ θ Y)
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.Loc A θ)
    (hrange : Semigroup.Loc A θ ⊆ Set.range fun X : D ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, (E : PowerSemigroup S) = singleton e := by
  have h_subsingleton : ∀ x ∈ (E : PowerSemigroup S), ∀ y ∈ (E : PowerSemigroup S), x = y := by
    intro x hx y hy
    have hLoc_her := isHereditary_Loc hher hunion hrefl hmono hA
    obtain ⟨X₁, hX₁, hX₁_eq⟩ := hLoc_her ⟨E, hE, rfl⟩ (singleton_le_of_mem hx)
    obtain ⟨X₂, hX₂, hX₂_eq⟩ := hLoc_her ⟨E, hE, rfl⟩ (singleton_le_of_mem hy)
    obtain ⟨U, hU⟩ := hrange hX₁; obtain ⟨V, hV⟩ := hrange hX₂
    have hU_set : (E : PowerSemigroup S) * (U : PowerSemigroup S) * E = singleton x :=
      (congrArg Subtype.val hU).trans hX₁_eq
    have hV_set : (E : PowerSemigroup S) * (V : PowerSemigroup S) * E = singleton y :=
      (congrArg Subtype.val hV).trans hX₂_eq
    obtain ⟨u, hu⟩ := (U : PowerSemigroup S).coe_nonempty
    obtain ⟨v, hv⟩ := (V : PowerSemigroup S).coe_nonempty
    have hxuy : x * u * y = x := mem_singleton_iff.mp
      (hU_set ▸ mem_mul.mpr ⟨x * u, mem_mul.mpr ⟨x, hx, u, hu, rfl⟩, y, hy, rfl⟩)
    have hyvx : y * v * x = y := mem_singleton_iff.mp
      (hV_set ▸ mem_mul.mpr ⟨y * v, mem_mul.mpr ⟨y, hy, v, hv, rfl⟩, x, hx, rfl⟩)
    have hxvx : x * v * x = y := mem_singleton_iff.mp
      (hV_set ▸ mem_mul.mpr ⟨x * v, mem_mul.mpr ⟨x, hx, v, hv, rfl⟩, x, hx, rfl⟩)
    calc x = x * u * y := hxuy.symm
      _ = x * u * (y * v * x) := by rw [hyvx]
      _ = (x * u * y) * v * x := by simp only [mul_assoc]
      _ = y := by rw [hxuy, hxvx]
  obtain ⟨e, he⟩ := (E : PowerSemigroup S).coe_nonempty
  have hE_eq : (E : PowerSemigroup S) = singleton e :=
    ext fun x ↦ ⟨fun hx ↦ mem_singleton_iff.mpr (h_subsingleton x hx e he),
      fun hx ↦ (mem_singleton_iff.mp hx) ▸ he⟩
  have hee : e * e = e := mem_singleton_iff.mp
    ((hE_eq ▸ hEE : singleton e * singleton e ≤ singleton e)
      (singleton_mul_singleton e e ▸ mem_singleton_iff.mpr rfl))
  exact ⟨e, InverseSemigroup.mem_idempotents_iff.mpr hee, hE_eq⟩

/-- Universal-family specialization of
`PowerSemigroup.exists_idempotent_singleton_of_mem_Loc`. -/
theorem exists_idempotent_singleton_of_mem_Loc_univ {D : Subsemigroup (PowerSemigroup S)}
    (hher : IsHereditary (D : Set (PowerSemigroup S)))
    (hunion : IsUnionClosed (D : Set (PowerSemigroup S)))
    {A E : D} (hA : A * A = A) (hEE : (E : PowerSemigroup S) * E ≤ E)
    (hE : E ∈ Semigroup.Loc A (fun _ ↦ Set.univ))
    (hrange : Semigroup.Loc A (fun _ ↦ Set.univ) ⊆ Set.range fun X : D ↦ E * X * E) :
    ∃ e ∈ InverseSemigroup.idempotents S, (E : PowerSemigroup S) = singleton e :=
  exists_idempotent_singleton_of_mem_Loc
    (isHereditary_univ_val hher) (isUnionClosed_univ_val hunion)
    (fun _ ↦ trivial) (fun _ _ _ _ h ↦ h) hA hEE hE hrange

/-- **Uniqueness of idempotent singletons in a two-sided localizer**: if `u` and `v` are
idempotents of `S` whose singletons lie in `Semigroup.Loc A θ` and generate `Semigroup.Loc A θ`
by two-sided multiplication in `D`, then `u = v`. -/
theorem unique_idempotent_singleton_mem_Loc {D : Subsemigroup (PowerSemigroup S)} {θ : D → Set D}
    {A : D} (hA : A * A = A)
    {u v : S} (hu : u ∈ InverseSemigroup.idempotents S)
    (hv : v ∈ InverseSemigroup.idempotents S)
    (huD : singleton u ∈ D) (hvD : singleton v ∈ D)
    (hu_mem : (⟨singleton u, huD⟩ : D) ∈ Semigroup.Loc A θ)
    (hu_range : Semigroup.Loc A θ ⊆
      Set.range fun X : D ↦ (⟨singleton u, huD⟩ : D) * X * ⟨singleton u, huD⟩)
    (hv_mem : (⟨singleton v, hvD⟩ : D) ∈ Semigroup.Loc A θ)
    (hv_range : Semigroup.Loc A θ ⊆
      Set.range fun X : D ↦ (⟨singleton v, hvD⟩ : D) * X * ⟨singleton v, hvD⟩) :
    u = v := by
  have hu_idem : u * u = u := InverseSemigroup.mem_idempotents_iff.mp hu
  have hv_idem : v * v = v := InverseSemigroup.mem_idempotents_iff.mp hv
  have hAAU : (A * A) * (⟨singleton u, huD⟩ : D) = ⟨singleton u, huD⟩ := by
    rw [hA]; exact hu_mem.1.2.1
  obtain ⟨X, hX⟩ := hu_range hv_mem; obtain ⟨Y, hY⟩ := hv_range hu_mem
  have hX' : ((A * A) * (⟨singleton u, huD⟩ : D)) * X * ⟨singleton u, huD⟩ =
      ⟨singleton v, hvD⟩ := by rw [hAAU]; exact hX
  have hX_set : singleton u * (X : PowerSemigroup S) * singleton u = singleton v := by
    have h1 := congrArg Subtype.val hX'
    rwa [MulMemClass.coe_mul, MulMemClass.coe_mul, hAAU] at h1
  have hY_set : singleton v * (Y : PowerSemigroup S) * singleton v = singleton u :=
    congrArg Subtype.val hY
  obtain ⟨x, hx⟩ := (X : PowerSemigroup S).coe_nonempty
  obtain ⟨y, hy⟩ := (Y : PowerSemigroup S).coe_nonempty
  have huxu : u * x * u = v := mem_singleton_iff.mp
    (hX_set ▸ mem_mul.mpr ⟨u * x, mem_mul.mpr ⟨u, mem_singleton_iff.mpr rfl, x, hx, rfl⟩,
      u, mem_singleton_iff.mpr rfl, rfl⟩)
  have hvyv : v * y * v = u := mem_singleton_iff.mp
    (hY_set ▸ mem_mul.mpr ⟨v * y, mem_mul.mpr ⟨v, mem_singleton_iff.mpr rfl, y, hy, rfl⟩,
      v, mem_singleton_iff.mpr rfl, rfl⟩)
  have huvu : u * v * u = v := by
    calc u * v * u = u * (u * x * u) * u := by rw [huxu]
      _ = (u * u) * x * (u * u) := by simp only [mul_assoc]
      _ = v := by rw [hu_idem, huxu]
  have hvuv : v * u * v = u := by
    calc v * u * v = v * (v * y * v) * v := by rw [hvyv]
      _ = (v * v) * y * (v * v) := by simp only [mul_assoc]
      _ = u := by rw [hv_idem, hvyv]
  calc u = v * u * v := hvuv.symm
    _ = (v * v) * u * v := by rw [hv_idem]
    _ = v * (v * u * v) := by simp only [mul_assoc]
    _ = v * u := by rw [hvuv]
    _ = (u * v * u) * u := by rw [huvu]
    _ = u * v * (u * u) := mul_assoc _ _ _
    _ = v := by rw [hu_idem, huvu]

/-- **Sandwich product singleton extraction**: if `A, B : PowerSemigroup S` satisfy
`A * B * A = A` and both `A * B` and `B * A` are singletons, then `A` is a singleton. -/
theorem singleton_of_mul_singleton {A B : PowerSemigroup S}
    (hABA : A * B * A = A) (hAB : ∃ x : S, A * B = singleton x)
    (hBA : ∃ y : S, B * A = singleton y) : ∃ z : S, A = singleton z := by
  obtain ⟨a, ha⟩ := A.coe_nonempty; obtain ⟨b, hb⟩ := B.coe_nonempty
  obtain ⟨x, hx⟩ := hAB; obtain ⟨y, hy⟩ := hBA
  have hax : a * b = x := mem_singleton_iff.mp (hx ▸ mem_mul.mpr ⟨a, ha, b, hb, rfl⟩)
  have hby : b * a = y := mem_singleton_iff.mp (hy ▸ mem_mul.mpr ⟨b, hb, a, ha, rfl⟩)
  have hAb : A * singleton b = singleton x := ext fun w ↦ ⟨fun hw ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := mem_mul.mp hw
      exact hx ▸ mem_mul.mpr ⟨u, hu, b, hb, (mem_singleton_iff.mp hv) ▸ huv⟩,
    fun hw ↦ (mem_singleton_iff.mp hw) ▸ hax ▸
      mem_mul.mpr ⟨a, ha, b, mem_singleton_iff.mpr rfl, rfl⟩⟩
  exact ⟨x * a, by
    rw [← hABA, mul_assoc, hy, ← hby, ← singleton_mul_singleton, ← mul_assoc, hAb,
      singleton_mul_singleton]⟩

end LocalizerTheorems

end PowerSemigroup

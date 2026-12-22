module

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Annihilator Ideals, Galois Connection Duality, and Ascending Chain Conditions

Building on the canonical subset annihilators `Ring.leftAnnihilator` and `Ring.rightAnnihilator`
and their antitone Galois connection from `PaperLib.RingTheory.QuasiFrobenius.Annihilator`, this
module develops left and right annihilator ideals (`IsLeftAnnihilatorIdeal`,
`IsRightAnnihilatorIdeal`), double-annihilator characterizations, the order-reversing bijection
between left and right annihilator ideals (`leftRightAnnihilatorIdealOrderIso`), opposite-ring
duality (`rightAnnihilatorIdealOpOrderIso`), ascending chain conditions (`HasLeftAnnihilatorACC`,
`HasRightAnnihilatorACC`), Noetherian and domain specializations, and concrete witnesses on
$\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and $\prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `IsLeftAnnihilatorIdeal`, `IsRightAnnihilatorIdeal`, `HasLeftAnnihilatorACC`,
  `HasRightAnnihilatorACC`: left and right annihilator ideal predicates (defined via
  `Ring.leftAnnihilator` and `Ring.rightAnnihilator` from
  `PaperLib.RingTheory.QuasiFrobenius.Annihilator`) and ascending chain conditions (`_def` and
  `@[simp, grind =]` characterization APIs).
- `isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator`,
  `isRightAnnihilatorIdeal_iff_eq_rightAnnihilator_leftAnnihilator`,
  `leftRightAnnihilatorIdealOrderIso`, `rightAnnihilatorIdealOpOrderIso`,
  `hasLeftAnnihilatorACC_iff_wellFoundedLT_right`, `hasRightAnnihilatorACC_iff_wellFoundedLT_left`,
  `hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite`, `hasLeftAnnihilatorACC_op_op_iff`:
  double-annihilator characterizations, order-reversing bijection between left and right
  annihilator ideals, chain-condition duality, and `MulOpposite` invariance.
- `hasLeftAnnihilatorACC_of_isNoetherianRing`, `hasRightAnnihilatorACC_of_isNoetherian_mulOpposite`,
  `hasRightAnnihilatorACC_of_isNoetherianRing_mulOpposite`,
  `isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top`, `isRightAnnihilatorIdeal_iff_eq_bot_or_eq_top`,
  `hasLeftAnnihilatorACC_of_isDomain`, `hasRightAnnihilatorACC_of_isDomain`,
  `not_hasLeftAnnihilatorACC_pi_nat_zmod_two`, `not_hasRightAnnihilatorACC_pi_nat_zmod_two`:
  Noetherian and domain examples together with concrete witnesses on `ℤ`, `ZMod 4`, and
  `ℕ → ZMod 2`.
-/

@[expose] public section

section AnnihilatorGaloisConnection

open MulOpposite

variable {R : Type*} [Ring R]

variable (R) in
/-- A left ideal $I \le {}_R R$ is a **left annihilator ideal** if $I = \ell_R(S)$ for some subset
$S \subseteq R$. -/
def IsLeftAnnihilatorIdeal (I : Submodule R R) : Prop :=
  ∃ S : Set R, I = Ring.leftAnnihilator S

variable (R) in
/-- Definitional unfolding of `IsLeftAnnihilatorIdeal`. -/
lemma isLeftAnnihilatorIdeal_def (I : Submodule R R) :
    IsLeftAnnihilatorIdeal R I = (∃ S : Set R, I = Ring.leftAnnihilator S) :=
  rfl

/-- Characterization of `IsLeftAnnihilatorIdeal`. -/
@[grind =]
lemma isLeftAnnihilatorIdeal_iff {I : Submodule R R} :
    IsLeftAnnihilatorIdeal R I ↔ ∃ S : Set R, I = Ring.leftAnnihilator S :=
  Iff.rfl

variable (R) in
/-- A right ideal $J \le R_R$ is a **right annihilator ideal** if $J = \rho_R(S)$ for some subset
$S \subseteq R$. -/
def IsRightAnnihilatorIdeal (J : Submodule Rᵐᵒᵖ R) : Prop :=
  ∃ S : Set R, J = Ring.rightAnnihilator S

variable (R) in
/-- Definitional unfolding of `IsRightAnnihilatorIdeal`. -/
lemma isRightAnnihilatorIdeal_def (J : Submodule Rᵐᵒᵖ R) :
    IsRightAnnihilatorIdeal R J = (∃ S : Set R, J = Ring.rightAnnihilator S) :=
  rfl

/-- Characterization of `IsRightAnnihilatorIdeal`. -/
@[grind =]
lemma isRightAnnihilatorIdeal_iff {J : Submodule Rᵐᵒᵖ R} :
    IsRightAnnihilatorIdeal R J ↔ ∃ S : Set R, J = Ring.rightAnnihilator S :=
  Iff.rfl

/-- Double-annihilator characterization of `IsLeftAnnihilatorIdeal`: a left ideal $I$ is a left
annihilator ideal if and only if $\ell_R(\rho_R(I)) = I$. -/
theorem isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator
    {I : Submodule R R} :
    IsLeftAnnihilatorIdeal R I ↔
      Ring.leftAnnihilator (Ring.rightAnnihilator (I : Set R) : Set R) = I := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ ⟨(Ring.rightAnnihilator (I : Set R) : Set R), h.symm⟩⟩
  subst hS
  exact Ring.leftAnnihilator_rightAnnihilator_leftAnnihilator S

/-- Double-annihilator characterization of `IsRightAnnihilatorIdeal`: a right ideal $J$ is a right
annihilator ideal if and only if $\rho_R(\ell_R(J)) = J$. -/
theorem isRightAnnihilatorIdeal_iff_eq_rightAnnihilator_leftAnnihilator
    {J : Submodule Rᵐᵒᵖ R} :
    IsRightAnnihilatorIdeal R J ↔
      Ring.rightAnnihilator (Ring.leftAnnihilator (J : Set R) : Set R) = J := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ ⟨(Ring.leftAnnihilator (J : Set R) : Set R), h.symm⟩⟩
  subst hS
  exact Ring.rightAnnihilator_leftAnnihilator_rightAnnihilator S

variable (R) in
/-- Order isomorphism between the poset of left annihilator ideals of $R$ and the order dual of the
poset of right annihilator ideals of $R$, given by $I \mapsto \rho_R(I)$ and
$J \mapsto \ell_R(J)$. -/
def leftRightAnnihilatorIdealOrderIso :
    {I : Submodule R R // IsLeftAnnihilatorIdeal R I} ≃o
      {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J}ᵒᵈ where
  toFun I := OrderDual.toDual
    ⟨Ring.rightAnnihilator (I.val : Set R), isRightAnnihilatorIdeal_iff.mpr ⟨I.val, rfl⟩⟩
  invFun J := ⟨Ring.leftAnnihilator ((OrderDual.ofDual J).val : Set R),
    isLeftAnnihilatorIdeal_iff.mpr ⟨(OrderDual.ofDual J).val, rfl⟩⟩
  left_inv I := Subtype.ext
    (isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator.mp I.property)
  right_inv J := Subtype.ext
    (isRightAnnihilatorIdeal_iff_eq_rightAnnihilator_leftAnnihilator.mp
      (OrderDual.ofDual J).property)
  map_rel_iff' {I₁ I₂} := by
    simp only [← Subtype.coe_le_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ Ring.rightAnnihilator_anti h⟩
    rw [← isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator.mp I₁.property,
      ← isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator.mp I₂.property]
    exact Ring.leftAnnihilator_anti h

/-- Forward evaluation of `leftRightAnnihilatorIdealOrderIso` as a right annihilator ideal. -/
@[simp]
lemma coe_ofDual_leftRightAnnihilatorIdealOrderIso_apply
    (I : {I : Submodule R R // IsLeftAnnihilatorIdeal R I}) :
    (OrderDual.ofDual (leftRightAnnihilatorIdealOrderIso R I)).val =
      Ring.rightAnnihilator (I.val : Set R) :=
  rfl

/-- Inverse evaluation of `leftRightAnnihilatorIdealOrderIso` as a left annihilator ideal. -/
@[simp]
lemma coe_leftRightAnnihilatorIdealOrderIso_symm_apply
    (J : {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J}ᵒᵈ) :
    ((leftRightAnnihilatorIdealOrderIso R).symm J).val =
      Ring.leftAnnihilator ((OrderDual.ofDual J).val : Set R) :=
  rfl

variable (R) in
/-- Ascending chain condition (`WellFoundedGT`) on left annihilator ideals of $R$. -/
def HasLeftAnnihilatorACC : Prop :=
  WellFoundedGT {I : Submodule R R // IsLeftAnnihilatorIdeal R I}

variable (R) in
/-- Definitional unfolding of `HasLeftAnnihilatorACC`. -/
lemma hasLeftAnnihilatorACC_def :
    HasLeftAnnihilatorACC R = WellFoundedGT {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
  rfl

variable (R) in
/-- Characterization of `HasLeftAnnihilatorACC`. -/
@[simp, grind =]
lemma hasLeftAnnihilatorACC_iff :
    HasLeftAnnihilatorACC R ↔ WellFoundedGT {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
  Iff.rfl

variable (R) in
/-- Ascending chain condition (`WellFoundedGT`) on right annihilator ideals of $R$. -/
def HasRightAnnihilatorACC : Prop :=
  WellFoundedGT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J}

variable (R) in
/-- Definitional unfolding of `HasRightAnnihilatorACC`. -/
lemma hasRightAnnihilatorACC_def :
    HasRightAnnihilatorACC R =
      WellFoundedGT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
  rfl

variable (R) in
/-- Characterization of `HasRightAnnihilatorACC`. -/
@[simp, grind =]
lemma hasRightAnnihilatorACC_iff :
    HasRightAnnihilatorACC R ↔
      WellFoundedGT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} :=
  Iff.rfl

/-- A ring $R$ satisfies the ascending chain condition on left annihilator ideals if and only if
$R$ satisfies the descending chain condition (`WellFoundedLT`) on right annihilator ideals. -/
theorem hasLeftAnnihilatorACC_iff_wellFoundedLT_right :
    HasLeftAnnihilatorACC R ↔
      WellFoundedLT {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} := by
  rw [hasLeftAnnihilatorACC_iff]
  exact ⟨fun _ ↦ (leftRightAnnihilatorIdealOrderIso R).symm.dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (leftRightAnnihilatorIdealOrderIso R).dual.toOrderEmbedding.wellFoundedLT⟩

/-- A ring $R$ satisfies the ascending chain condition on right annihilator ideals if and only if
$R$ satisfies the descending chain condition (`WellFoundedLT`) on left annihilator ideals. -/
theorem hasRightAnnihilatorACC_iff_wellFoundedLT_left :
    HasRightAnnihilatorACC R ↔
      WellFoundedLT {I : Submodule R R // IsLeftAnnihilatorIdeal R I} := by
  rw [hasRightAnnihilatorACC_iff]
  exact ⟨fun _ ↦ (leftRightAnnihilatorIdealOrderIso R).toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (leftRightAnnihilatorIdealOrderIso R).symm.toOrderEmbedding.wellFoundedLT⟩

variable (R) in
/-- Order isomorphism between right annihilator ideals of $R$ and left annihilator ideals of the
opposite ring $R^{\mathrm{op}}$. -/
def rightAnnihilatorIdealOpOrderIso :
    {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J} ≃o
      {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ // IsLeftAnnihilatorIdeal Rᵐᵒᵖ I} where
  toFun J := ⟨J.val.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap, by
    rcases J.property with ⟨S, hJ⟩
    refine ⟨MulOpposite.op '' S, ?_⟩
    rw [hJ]
    ext y
    rcases MulOpposite.op_surjective y with ⟨r, rfl⟩
    simp [← MulOpposite.op_mul]⟩
  invFun I := ⟨I.val.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap, by
    rcases I.property with ⟨T, hI⟩
    refine ⟨MulOpposite.unop '' T, ?_⟩
    rw [hI]
    ext r
    simp only [Submodule.mem_map, Ring.mem_leftAnnihilator, Ring.mem_rightAnnihilator,
      Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨y, hy, hyr⟩ t htT ↦ ?_, fun hr ↦ ⟨MulOpposite.op r, fun t htT ↦ ?_, rfl⟩⟩
    · subst hyr
      simpa [← MulOpposite.op_mul] using congr_arg MulOpposite.unop (hy t htT)
    · exact MulOpposite.unop_injective (by simpa using hr t htT)⟩
  left_inv J := Subtype.ext (by ext r; simp)
  right_inv I := Subtype.ext (by ext y; simp)
  map_rel_iff' {J₁ J₂} :=
    ⟨fun h r hr ↦ by simpa using h ⟨r, hr, rfl⟩, fun h ↦ Submodule.map_mono h⟩

/-- Forward evaluation of `rightAnnihilatorIdealOpOrderIso` via `MulOpposite.opLinearEquiv`. -/
@[simp]
lemma coe_rightAnnihilatorIdealOpOrderIso_apply
    (J : {J : Submodule Rᵐᵒᵖ R // IsRightAnnihilatorIdeal R J}) :
    (rightAnnihilatorIdealOpOrderIso R J).val =
      J.val.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap :=
  rfl

/-- Inverse evaluation of `rightAnnihilatorIdealOpOrderIso` via `MulOpposite.opLinearEquiv`. -/
@[simp]
lemma coe_rightAnnihilatorIdealOpOrderIso_symm_apply
    (I : {I : Submodule Rᵐᵒᵖ Rᵐᵒᵖ // IsLeftAnnihilatorIdeal Rᵐᵒᵖ I}) :
    ((rightAnnihilatorIdealOpOrderIso R).symm I).val =
      I.val.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap :=
  rfl

/-- A ring $R$ satisfies `HasRightAnnihilatorACC` if and only if $R^{\mathrm{op}}$ satisfies
`HasLeftAnnihilatorACC`. -/
theorem hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite :
    HasRightAnnihilatorACC R ↔ HasLeftAnnihilatorACC Rᵐᵒᵖ := by
  rw [hasRightAnnihilatorACC_iff, hasLeftAnnihilatorACC_iff]
  exact ⟨fun _ ↦ (rightAnnihilatorIdealOpOrderIso R).symm.dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (rightAnnihilatorIdealOpOrderIso R).dual.toOrderEmbedding.wellFoundedLT⟩

/-- `HasLeftAnnihilatorACC` is invariant under double opposite $(R^{\mathrm{op}})^{\mathrm{op}}$. -/
theorem hasLeftAnnihilatorACC_op_op_iff :
    HasLeftAnnihilatorACC Rᵐᵒᵖᵐᵒᵖ ↔ HasLeftAnnihilatorACC R := by
  rw [← hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite,
    hasRightAnnihilatorACC_iff_wellFoundedLT_left, hasLeftAnnihilatorACC_iff_wellFoundedLT_right]
  exact ⟨fun _ ↦ (rightAnnihilatorIdealOpOrderIso R).toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (rightAnnihilatorIdealOpOrderIso R).symm.toOrderEmbedding.wellFoundedLT⟩

end AnnihilatorGaloisConnection

section AnnihilatorExamplesAndWitnesses

variable {R : Type*} [Ring R]

/-- Every left Noetherian ring (`IsNoetherianRing R`) satisfies `HasLeftAnnihilatorACC`. -/
theorem hasLeftAnnihilatorACC_of_isNoetherianRing [IsNoetherianRing R] :
    HasLeftAnnihilatorACC R := by
  rw [hasLeftAnnihilatorACC_iff]
  infer_instance

/-- Every right Noetherian ring (`IsNoetherian Rᵐᵒᵖ R`) satisfies `HasRightAnnihilatorACC`. -/
theorem hasRightAnnihilatorACC_of_isNoetherian_mulOpposite [hR : IsNoetherian Rᵐᵒᵖ R] :
    HasRightAnnihilatorACC R := by
  rw [hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite]
  have : IsNoetherianRing Rᵐᵒᵖ := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).isNoetherian_iff.mp hR
  exact hasLeftAnnihilatorACC_of_isNoetherianRing

/-- Every ring whose opposite ring is left Noetherian (`IsNoetherianRing Rᵐᵒᵖ`) satisfies
`HasRightAnnihilatorACC`. -/
theorem hasRightAnnihilatorACC_of_isNoetherianRing_mulOpposite [IsNoetherianRing Rᵐᵒᵖ] :
    HasRightAnnihilatorACC R :=
  hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite.mpr
    hasLeftAnnihilatorACC_of_isNoetherianRing

/-- In a domain $R$, a left ideal $I \le {}_R R$ is a left annihilator ideal if and only if
$I = \bot$ or $I = \top$. -/
theorem isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top [IsDomain R] {I : Submodule R R} :
    IsLeftAnnihilatorIdeal R I ↔ I = ⊥ ∨ I = ⊤ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, rfl⟩
    by_cases hS : ∃ x ∈ S, x ≠ 0
    · rcases hS with ⟨x, hxS, hx0⟩
      exact Or.inl (le_antisymm (fun r hr ↦ (Submodule.mem_bot R).mpr
        ((mul_eq_zero.mp (Ring.mem_leftAnnihilator.mp hr x hxS)).resolve_right hx0)) bot_le)
    · refine Or.inr (top_unique fun r _ ↦ Ring.mem_leftAnnihilator.mpr fun x hxS ↦ ?_)
      have hx0 : x = 0 := by
        by_contra hx0
        exact hS ⟨x, hxS, hx0⟩
      rw [hx0, mul_zero]
  · rintro (rfl | rfl)
    · exact ⟨{(1 : R)}, Ring.leftAnnihilator_singleton_one.symm⟩
    · exact ⟨∅, Ring.leftAnnihilator_empty.symm⟩

/-- In a domain $R$, a right ideal $J \le R_R$ is a right annihilator ideal if and only if
$J = \bot$ or $J = \top$. -/
theorem isRightAnnihilatorIdeal_iff_eq_bot_or_eq_top [IsDomain R] {J : Submodule Rᵐᵒᵖ R} :
    IsRightAnnihilatorIdeal R J ↔ J = ⊥ ∨ J = ⊤ := by
  refine ⟨fun hJ ↦ ?_, ?_⟩
  · have hI : IsLeftAnnihilatorIdeal Rᵐᵒᵖ
        (J.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap) :=
      (rightAnnihilatorIdealOpOrderIso R ⟨J, hJ⟩).property
    rcases isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top.mp hI with hbot | htop
    · exact Or.inl (eq_bot_iff.mpr fun r hr ↦ (Submodule.mem_bot Rᵐᵒᵖ).mpr <|
        MulOpposite.op_injective ((Submodule.mem_bot Rᵐᵒᵖ).mp (hbot ▸ ⟨r, hr, rfl⟩)))
    · refine Or.inr (top_unique fun r _ ↦ ?_)
      rcases (htop ▸ Submodule.mem_top :
        MulOpposite.op r ∈ J.map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap) with ⟨x, hx, hxr⟩
      exact MulOpposite.op_injective hxr ▸ hx
  · rintro (rfl | rfl)
    · exact ⟨{(1 : R)}, Ring.rightAnnihilator_singleton_one.symm⟩
    · exact ⟨∅, Ring.rightAnnihilator_empty.symm⟩

/-- Every domain satisfies `HasLeftAnnihilatorACC`. -/
theorem hasLeftAnnihilatorACC_of_isDomain [IsDomain R] : HasLeftAnnihilatorACC R := by
  rw [hasLeftAnnihilatorACC_iff]
  let f : Bool → {I : Submodule R R // IsLeftAnnihilatorIdeal R I} := fun b ↦
    if b then ⟨⊤, isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top.mpr (Or.inr rfl)⟩
    else ⟨⊥, isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top.mpr (Or.inl rfl)⟩
  have hf : Function.Surjective f := fun ⟨I, hI⟩ ↦ by
    rcases isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top.mp hI with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have : Finite {I : Submodule R R // IsLeftAnnihilatorIdeal R I} := Finite.of_surjective f hf
  exact Finite.to_wellFoundedGT

/-- Every domain satisfies `HasRightAnnihilatorACC`. -/
theorem hasRightAnnihilatorACC_of_isDomain [IsDomain R] : HasRightAnnihilatorACC R :=
  hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite.mpr hasLeftAnnihilatorACC_of_isDomain

/-- In $\mathbb{Z}/4\mathbb{Z}$, the principal ideal $(2)$ is a left annihilator ideal. -/
theorem isLeftAnnihilatorIdeal_span_two_zmod_four :
    IsLeftAnnihilatorIdeal (ZMod 4) (Ideal.span {(2 : ZMod 4)}) := by
  rw [isLeftAnnihilatorIdeal_iff]
  refine ⟨{(2 : ZMod 4)}, ?_⟩
  ext x
  rw [Ideal.mem_span_singleton', Ring.mem_leftAnnihilator]
  simp only [Set.mem_singleton_iff, forall_eq]
  revert x
  decide

/-- In $\mathbb{Z}/4\mathbb{Z}$, the principal right ideal $(2)$ is a right annihilator ideal. -/
theorem isRightAnnihilatorIdeal_span_two_zmod_four :
    IsRightAnnihilatorIdeal (ZMod 4) (Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)}) := by
  rw [isRightAnnihilatorIdeal_iff]
  refine ⟨{(2 : ZMod 4)}, ?_⟩
  ext x
  simp only [Ring.mem_rightAnnihilator, Set.mem_singleton_iff, forall_eq,
    Submodule.mem_span_singleton, MulOpposite.exists, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  revert x
  decide

/-- In $\mathbb{Z}$, the principal ideal $2\mathbb{Z}$ is not a left annihilator ideal. -/
theorem not_isLeftAnnihilatorIdeal_span_two_int :
    ¬ IsLeftAnnihilatorIdeal ℤ (Ideal.span {(2 : ℤ)}) := by
  rw [isLeftAnnihilatorIdeal_iff_eq_bot_or_eq_top]
  refine not_or.mpr ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span rfl
    exact absurd ((Submodule.mem_bot ℤ).mp h2) (by decide)
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega

/-- In $\mathbb{Z}$, the principal right ideal $2\mathbb{Z}$ is not a right annihilator ideal. -/
theorem not_isRightAnnihilatorIdeal_span_two_int :
    ¬ IsRightAnnihilatorIdeal ℤ (Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}) := by
  rw [isRightAnnihilatorIdeal_iff_eq_bot_or_eq_top]
  refine not_or.mpr ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h2 : (2 : ℤ) ∈ (⊥ : Submodule ℤᵐᵒᵖ ℤ) :=
      hbot ▸ Submodule.mem_span_singleton_self 2
    exact absurd ((Submodule.mem_bot ℤᵐᵒᵖ).mp h2) (by decide)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    rw [MulOpposite.smul_eq_mul_unop] at hc
    omega

/-- The infinite product ring $\prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ fails
`HasLeftAnnihilatorACC`. -/
theorem not_hasLeftAnnihilatorACC_pi_nat_zmod_two : ¬ HasLeftAnnihilatorACC (ℕ → ZMod 2) := by
  rw [hasLeftAnnihilatorACC_iff, wellFoundedGT_iff_monotone_chain_condition]
  intro hwf
  let S : ℕ → Set (ℕ → ZMod 2) := fun n ↦ {f | ∀ k < n, f k = 0}
  let chain : ℕ →o {I : Submodule (ℕ → ZMod 2) (ℕ → ZMod 2) //
      IsLeftAnnihilatorIdeal (ℕ → ZMod 2) I} :=
    { toFun := fun n ↦ ⟨Ring.leftAnnihilator (S n), ⟨S n, rfl⟩⟩
      monotone' := fun _ _ hmn ↦
        Ring.leftAnnihilator_anti fun f hf k hk ↦ hf k (lt_of_lt_of_le hk hmn) }
  obtain ⟨n, hn⟩ := hwf chain
  have heq : Ring.leftAnnihilator (S n) = Ring.leftAnnihilator (S (n + 1)) :=
    congr_arg Subtype.val (hn (n + 1) (Nat.le_succ n))
  let g : ℕ → ZMod 2 := fun k ↦ if k = n then 1 else 0
  have hg1 : g ∈ Ring.leftAnnihilator (S (n + 1)) := Ring.mem_leftAnnihilator.mpr fun f hf ↦ by
    ext k
    by_cases hkn : k = n
    · subst hkn
      simp [g, hf k (Nat.lt_succ_self k)]
    · simp [g, hkn]
  have hg0 : g ∈ Ring.leftAnnihilator (S n) := heq.symm ▸ hg1
  have hgu := congr_fun
    (Ring.mem_leftAnnihilator.mp hg0 (fun k ↦ if k < n then 0 else 1) (fun k hk ↦ by simp [hk])) n
  simp [g] at hgu

/-- The infinite product ring $\prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ fails
`HasRightAnnihilatorACC`. -/
theorem not_hasRightAnnihilatorACC_pi_nat_zmod_two : ¬ HasRightAnnihilatorACC (ℕ → ZMod 2) := by
  intro h
  refine not_hasLeftAnnihilatorACC_pi_nat_zmod_two ?_
  have : WellFoundedGT {J : Submodule (ℕ → ZMod 2)ᵐᵒᵖ (ℕ → ZMod 2) //
      IsRightAnnihilatorIdeal (ℕ → ZMod 2) J} := (hasRightAnnihilatorACC_iff _).mp h
  let emb : {I : Submodule (ℕ → ZMod 2) (ℕ → ZMod 2) // IsLeftAnnihilatorIdeal (ℕ → ZMod 2) I} ↪o
      {J : Submodule (ℕ → ZMod 2)ᵐᵒᵖ (ℕ → ZMod 2) // IsRightAnnihilatorIdeal (ℕ → ZMod 2) J} :=
    OrderEmbedding.ofMapLEIff
      (fun I ↦ ⟨Ring.rightAnnihilator (Ring.rightAnnihilator (I.val : Set (ℕ → ZMod 2)) :
          Set (ℕ → ZMod 2)), ⟨_, rfl⟩⟩)
      fun {I₁ I₂} ↦ by
        have hmem : ∀ (I : {I : Submodule (ℕ → ZMod 2) (ℕ → ZMod 2) //
            IsLeftAnnihilatorIdeal (ℕ → ZMod 2) I}) (x : ℕ → ZMod 2),
            x ∈ Ring.rightAnnihilator (Ring.rightAnnihilator (I.val : Set (ℕ → ZMod 2)) :
              Set (ℕ → ZMod 2)) ↔ x ∈ I.val :=
          fun I x ↦ by
            conv_rhs =>
              rw [← isLeftAnnihilatorIdeal_iff_eq_leftAnnihilator_rightAnnihilator.mp I.property]
            exact Ring.mem_rightAnnihilator_iff_mem_leftAnnihilator (R := ℕ → ZMod 2)
        exact ⟨fun hle x hx ↦ (hmem I₂ x).mp (hle ((hmem I₁ x).mpr hx)),
          fun hle x hx ↦ (hmem I₂ x).mpr (hle ((hmem I₁ x).mp hx))⟩
  exact (hasLeftAnnihilatorACC_iff _).mpr emb.dual.wellFoundedLT

/-- Positive non-vacuity witness for `IsLeftAnnihilatorIdeal` on a nontrivial proper nonzero ideal
in `ZMod 4`. -/
theorem exists_isLeftAnnihilatorIdeal :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (I : Submodule R R),
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsLeftAnnihilatorIdeal R I := by
  refine ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide),
    Ideal.span {(2 : ZMod 4)}, ?_, ?_, isLeftAnnihilatorIdeal_span_two_zmod_four⟩
  · intro hbot
    have h2 : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := hbot ▸ Ideal.subset_span rfl
    exact absurd ((Submodule.mem_bot (ZMod 4)).mp h2) (by decide)
  · intro htop
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    revert c
    decide

/-- Negative non-tautology witness for `IsLeftAnnihilatorIdeal` on `ℤ`. -/
theorem exists_not_isLeftAnnihilatorIdeal :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (I : Submodule R R),
      ¬ IsLeftAnnihilatorIdeal R I :=
  ⟨ℤ, inferInstance, inferInstance, Ideal.span {(2 : ℤ)}, not_isLeftAnnihilatorIdeal_span_two_int⟩

/-- Positive non-vacuity witness for `IsRightAnnihilatorIdeal` on a nontrivial ring (`ZMod 4`). -/
theorem exists_isRightAnnihilatorIdeal :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (J : Submodule Rᵐᵒᵖ R),
      J ≠ ⊥ ∧ J ≠ ⊤ ∧ IsRightAnnihilatorIdeal R J := by
  refine ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide),
    Submodule.span (ZMod 4)ᵐᵒᵖ {(2 : ZMod 4)}, ?_, ?_,
    isRightAnnihilatorIdeal_span_two_zmod_four⟩
  · intro hbot
    have h2 : (2 : ZMod 4) ∈ (⊥ : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) :=
      hbot ▸ Submodule.mem_span_singleton_self 2
    exact absurd ((Submodule.mem_bot (ZMod 4)ᵐᵒᵖ).mp h2) (by decide)
  · intro htop
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ZMod 4) ∈ _)
    rcases MulOpposite.op_surjective c with ⟨d, rfl⟩
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hc
    revert d
    decide

/-- Negative non-tautology witness for `IsRightAnnihilatorIdeal` on `ℤ`. -/
theorem exists_not_isRightAnnihilatorIdeal :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (J : Submodule Rᵐᵒᵖ R),
      ¬ IsRightAnnihilatorIdeal R J :=
  ⟨ℤ, inferInstance, inferInstance, Submodule.span ℤᵐᵒᵖ {(2 : ℤ)},
    not_isRightAnnihilatorIdeal_span_two_int⟩

/-- Positive non-vacuity witness for `HasLeftAnnihilatorACC` on a nontrivial ring (`ℤ`). -/
theorem exists_hasLeftAnnihilatorACC :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), HasLeftAnnihilatorACC R :=
  ⟨ℤ, inferInstance, inferInstance, hasLeftAnnihilatorACC_of_isDomain⟩

/-- Negative non-tautology witness for `HasLeftAnnihilatorACC` on a nontrivial ring
(`ℕ → ZMod 2`). -/
theorem exists_not_hasLeftAnnihilatorACC :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ HasLeftAnnihilatorACC R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_hasLeftAnnihilatorACC_pi_nat_zmod_two⟩

/-- Positive non-vacuity witness for `HasRightAnnihilatorACC` on a nontrivial ring (`ℤ`). -/
theorem exists_hasRightAnnihilatorACC :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), HasRightAnnihilatorACC R :=
  ⟨ℤ, inferInstance, inferInstance, hasRightAnnihilatorACC_of_isDomain⟩

/-- Negative non-tautology witness for `HasRightAnnihilatorACC` on a nontrivial ring
(`ℕ → ZMod 2`). -/
theorem exists_not_hasRightAnnihilatorACC :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ HasRightAnnihilatorACC R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_hasRightAnnihilatorACC_pi_nat_zmod_two⟩

end AnnihilatorExamplesAndWitnesses

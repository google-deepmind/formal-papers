module

public import PaperLib.GroupTheory.Semigroup.NormalBand

/-!
# Strong Cones and Normal Categories of Normal Bands

This module develops the theory of strong cones and the Preenu–Rajan–Zeenath characterization of
small normal categories arising as the principal left ideal category `LeftIdealCat B` of a normal
band $B$:

1. **Strong cones and axioms (SC1)–(SC3)** (`Semigroup.IsStrongCone`, `Semigroup.HasUniqueIso`,
   `Semigroup.HasUniqueRetraction`, `Semigroup.HasStrongConeAtEveryObj`): isomorphism-compatible
   cones, uniqueness of isomorphisms, uniqueness of retractions, abundance of strong cones, and
   their invariance under `NormalCatIso`.
2. **Forward direction for normal bands** (`Semigroup.IsNormalBand`): characterization of
   isomorphisms `r(a, a b, b)` and retractions `r(a, a a₀, a₀)` in `LeftIdealCat B`, strongness of
   every principal cone `principalCone x`, and verification of (SC1)–(SC3) and uniqueness of normal
   factorizations for `LeftIdealCat B`.
3. **Converse direction and Preenu–Rajan–Zeenath characterization**: idempotence and right-ideal
   closure of strong cones under (SC1), subobject rigidity under (SC1) and (SC3), uniqueness of
   normal factorizations under (SC1)–(SC3), the strong-cone subsemigroup `strongConeSubsemigroup`,
   its normal band structure under (SC1) and (SC2), the normal category isomorphism
   `strongConeLeftIdealCatNormalCatIso` under (SC1) and (SC3), and the full characterization
   `exists_normalBand_normalCatIso_leftIdealCat_iff`.
4. **Concrete `[Nontrivial]` positive and negative witnesses**: verification of (SC1)–(SC3) and an
   explicit non-idempotent, non-strong cone separating `strongConeSubsemigroup` from `Cone` on
   `LeftIdealCat TwoLevelNormalBand`, together with refutations of (SC1) and (SC2) on
   `NonemptySubCat (Fin 3)`.

## Main declarations

- `Semigroup.IsStrongCone`, `Semigroup.isStrongCone_def`, `Semigroup.isStrongCone_iff`,
  `Semigroup.HasUniqueIso`, `Semigroup.hasUniqueIso_def`, `Semigroup.hasUniqueIso_iff`,
  `Semigroup.HasUniqueRetraction`, `Semigroup.hasUniqueRetraction_def`,
  `Semigroup.hasUniqueRetraction_iff`, `Semigroup.HasStrongConeAtEveryObj`,
  `Semigroup.hasStrongConeAtEveryObj_def`, `Semigroup.hasStrongConeAtEveryObj_iff`,
  `Semigroup.NormalCatIso.isStrongCone_mapCone_iff`, `Semigroup.NormalCatIso.hasUniqueIso_iff`,
  `Semigroup.NormalCatIso.hasUniqueRetraction_iff`,
  `Semigroup.NormalCatIso.hasStrongConeAtEveryObj_iff`.
- `Semigroup.IsNormalBand.isIso_rMor_eq_mul`,
  `Semigroup.IsNormalBand.nonempty_iso_mkObj_iff_greenJ`,
  `Semigroup.IsNormalBand.isIso_rMor_mul_of_iso`,
  `Semigroup.IsNormalBand.hasUniqueIso_leftIdealCat`,
  `Semigroup.IsNormalBand.retraction_mkObj_eq_rMor_mul`,
  `Semigroup.IsNormalBand.hasUniqueRetraction_leftIdealCat`,
  `Semigroup.IsNormalBand.principalCone_app_iso`,
  `Semigroup.IsNormalBand.isStrongCone_principalCone`,
  `Semigroup.IsNormalBand.hasStrongConeAtEveryObj_leftIdealCat`,
  `Semigroup.IsNormalBand.unique_normal_fac_leftIdealCat`.
- `Semigroup.cone_app_vertex_eq_id_of_isStrongCone`, `Semigroup.isIdempotentElem_of_isStrongCone`,
  `Semigroup.isStrongCone_compEpi`, `Semigroup.isStrongCone_mul`, `Semigroup.eq_of_subLE_of_iso`,
  `Semigroup.unique_normal_fac_of_sc`, `Semigroup.strongConeSubsemigroup`,
  `Semigroup.strongConeSubsemigroup_def`, `Semigroup.mem_strongConeSubsemigroup_iff`,
  `Semigroup.isBand_strongConeSubsemigroup`, `Semigroup.isNormalBand_strongConeSubsemigroup`,
  `Semigroup.strongConeLeftIdealObj`, `Semigroup.strongConeLeftIdealCatNormalCatIso`,
  `Semigroup.exists_normalBand_normalCatIso_leftIdealCat_iff`.
- `Semigroup.leftIdealCat_twoLevelNormalBand_sc_witnesses`,
  `Semigroup.exists_not_isStrongCone_twoLevelNormalBand`,
  `Semigroup.not_hasUniqueIso_nonemptySubCat_fin_three`,
  `Semigroup.not_hasUniqueRetraction_nonemptySubCat_fin_three`.

## References

* C S Preenu, A R Rajan, K S Zeenath, *Partial Order in the Normal Category Arising from Normal
  Bands*, arXiv:2105.01135 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Strong Cones, Conditions (SC1)–(SC3), and `NormalCatIso` Invariance -/

section StrongConeDefs

/-- A cone $\gamma \in \widehat{C}$ is *strong* if for every pair of isomorphic objects
$c \cong d$, there exists a unique isomorphism $\alpha : c \to d$ satisfying
$\alpha \gg \gamma(d) = \gamma(c)$. -/
@[expose]
def IsStrongCone {C : Type u} [Category.{v} C] [SubobjectCategory C] (γ : Cone C) : Prop :=
  ∀ ⦃c d : C⦄, Nonempty (c ≅ d) → ∃! α : c ⟶ d, IsIso α ∧ α ≫ γ.app d = γ.app c

/-- Definitional unfolding of `Semigroup.IsStrongCone`. -/
lemma isStrongCone_def {C : Type u} [Category.{v} C] [SubobjectCategory C] (γ : Cone C) :
    IsStrongCone γ =
      ∀ ⦃c d : C⦄, Nonempty (c ≅ d) → ∃! α : c ⟶ d, IsIso α ∧ α ≫ γ.app d = γ.app c := rfl

/-- Equivalence characterization of `Semigroup.IsStrongCone`. -/
theorem isStrongCone_iff {C : Type u} [Category.{v} C] [SubobjectCategory C] {γ : Cone C} :
    IsStrongCone γ ↔
      ∀ ⦃c d : C⦄, Nonempty (c ≅ d) → ∃! α : c ⟶ d, IsIso α ∧ α ≫ γ.app d = γ.app c := Iff.rfl

/-- Condition (SC1): between any two objects $c, d \in C$, there is at most one isomorphism
$c \to d$. -/
@[expose]
def HasUniqueIso (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃c d : C⦄ (α β : c ⟶ d), IsIso α → IsIso β → α = β

/-- Definitional unfolding of `Semigroup.HasUniqueIso`. -/
lemma hasUniqueIso_def (C : Type u) [Category.{v} C] :
    HasUniqueIso C = ∀ ⦃c d : C⦄ (α β : c ⟶ d), IsIso α → IsIso β → α = β := rfl

/-- Equivalence characterization of `Semigroup.HasUniqueIso`. -/
theorem hasUniqueIso_iff (C : Type u) [Category.{v} C] :
    HasUniqueIso C ↔ ∀ ⦃c d : C⦄ (α β : c ⟶ d), IsIso α → IsIso β → α = β := Iff.rfl

/-- Condition (SC2): every inclusion $j(a, b) : a \to b$ in $C$ admits at most one retraction
$q : b \to a$. -/
@[expose]
def HasUniqueRetraction (C : Type u) [Category.{v} C] [SubobjectCategory C] : Prop :=
  ∀ ⦃a b : C⦄ (h : subLE a b) (q₁ q₂ : b ⟶ a),
    incl h ≫ q₁ = 𝟙 a → incl h ≫ q₂ = 𝟙 a → q₁ = q₂

/-- Definitional unfolding of `Semigroup.HasUniqueRetraction`. -/
lemma hasUniqueRetraction_def (C : Type u) [Category.{v} C] [SubobjectCategory C] :
    HasUniqueRetraction C =
      ∀ ⦃a b : C⦄ (h : subLE a b) (q₁ q₂ : b ⟶ a),
        incl h ≫ q₁ = 𝟙 a → incl h ≫ q₂ = 𝟙 a → q₁ = q₂ := rfl

/-- Equivalence characterization of `Semigroup.HasUniqueRetraction`. -/
theorem hasUniqueRetraction_iff (C : Type u) [Category.{v} C] [SubobjectCategory C] :
    HasUniqueRetraction C ↔
      ∀ ⦃a b : C⦄ (h : subLE a b) (q₁ q₂ : b ⟶ a),
        incl h ≫ q₁ = 𝟙 a → incl h ≫ q₂ = 𝟙 a → q₁ = q₂ := Iff.rfl

/-- Condition (SC3): every object of $C$ is the vertex of at least one strong cone. -/
@[expose]
def HasStrongConeAtEveryObj (C : Type u) [Category.{v} C] [SubobjectCategory C] : Prop :=
  ∀ c : C, ∃ γ : Cone C, γ.vertex = c ∧ IsStrongCone γ

/-- Definitional unfolding of `Semigroup.HasStrongConeAtEveryObj`. -/
lemma hasStrongConeAtEveryObj_def (C : Type u) [Category.{v} C] [SubobjectCategory C] :
    HasStrongConeAtEveryObj C = ∀ c : C, ∃ γ : Cone C, γ.vertex = c ∧ IsStrongCone γ := rfl

/-- Equivalence characterization of `Semigroup.HasStrongConeAtEveryObj`. -/
theorem hasStrongConeAtEveryObj_iff (C : Type u) [Category.{v} C] [SubobjectCategory C] :
    HasStrongConeAtEveryObj C ↔ ∀ c : C, ∃ γ : Cone C, γ.vertex = c ∧ IsStrongCone γ := Iff.rfl

end StrongConeDefs

section NormalCatIsoInvariance

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [SubobjectCategory C] [SubobjectCategory D]

private lemma normalCatIso_functor_map_inj (e : NormalCatIso C D) {a b : C} {f g : a ⟶ b}
    (h : e.functor.map f = e.functor.map g) : f = g := by
  rw [← e.inv_map_functor f, ← e.inv_map_functor g, h]

private lemma normalCatIso_inverse_map_inj (e : NormalCatIso C D) {a b : D} {f g : a ⟶ b}
    (h : e.inverse.map f = e.inverse.map g) : f = g :=
  normalCatIso_functor_map_inj e.symm h

private lemma normalCatIso_mapCone_comp_iff (e : NormalCatIso C D) (γ : Cone C)
    {d₁ d₂ : D} (α : d₁ ⟶ d₂) :
    α ≫ (e.mapCone γ).app d₂ = (e.mapCone γ).app d₁ ↔
      e.inverse.map α ≫ γ.app (e.inverse.obj d₂) = γ.app (e.inverse.obj d₁) := by
  change α ≫ (eqToHom (e.functor_obj_inv d₂).symm ≫ e.functor.map (γ.app (e.inverse.obj d₂))) =
      eqToHom (e.functor_obj_inv d₁).symm ≫ e.functor.map (γ.app (e.inverse.obj d₁)) ↔ _
  have hLHS : α ≫ eqToHom (e.functor_obj_inv d₂).symm ≫ e.functor.map (γ.app (e.inverse.obj d₂)) =
      eqToHom (e.functor_obj_inv d₁).symm ≫
        e.functor.map (e.inverse.map α ≫ γ.app (e.inverse.obj d₂)) := by
    conv_lhs => rw [← e.functor_map_inv α]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      e.functor.map_comp]
  rw [hLHS]
  refine ⟨fun h ↦ normalCatIso_functor_map_inj e ((cancel_epi (eqToHom _)).mp h),
    fun h ↦ by rw [h]⟩

private lemma normalCatIso_isStrongCone_mapCone (e : NormalCatIso C D) {γ : Cone C}
    (hγ : IsStrongCone γ) : IsStrongCone (e.mapCone γ) := by
  intro d₁ d₂ ⟨iso⟩
  obtain ⟨β, ⟨hβiso, hβeq⟩, hβuniq⟩ := hγ ⟨e.inverse.mapIso iso⟩
  let α : d₁ ⟶ d₂ :=
    eqToHom (e.functor_obj_inv d₁).symm ≫ e.functor.map β ≫ eqToHom (e.functor_obj_inv d₂)
  have hinvα : e.inverse.map α = β := by
    simp only [α, e.inverse.map_comp, eqToHom_map]
    exact e.inv_map_functor β
  have hαiso : IsIso α := let _ : IsIso β := hβiso; inferInstance
  refine ⟨α, ⟨hαiso, (normalCatIso_mapCone_comp_iff e γ α).mpr (hinvα ▸ hβeq)⟩, ?_⟩
  rintro α' ⟨hα'iso, hα'eq⟩
  have : IsIso α' := hα'iso
  have hinvα' : e.inverse.map α' = β :=
    hβuniq (e.inverse.map α') ⟨inferInstance, (normalCatIso_mapCone_comp_iff e γ α').mp hα'eq⟩
  exact normalCatIso_inverse_map_inj e (hinvα'.trans hinvα.symm)

/-- Normal category isomorphisms preserve and reflect `Semigroup.IsStrongCone` under
`NormalCatIso.mapCone`. -/
theorem NormalCatIso.isStrongCone_mapCone_iff (e : NormalCatIso C D) (γ : Cone C) :
    IsStrongCone (e.mapCone γ) ↔ IsStrongCone γ :=
  ⟨fun h ↦ by simpa [e.symm_mapCone_mapCone] using normalCatIso_isStrongCone_mapCone e.symm h,
   normalCatIso_isStrongCone_mapCone e⟩

private lemma normalCatIso_hasUniqueIso (e : NormalCatIso C D) (hC : HasUniqueIso C) :
    HasUniqueIso D := by
  intro d₁ d₂ α β hα hβ
  have : IsIso α := hα
  have : IsIso β := hβ
  exact normalCatIso_inverse_map_inj e (hC _ _ inferInstance inferInstance)

/-- Condition (SC1) (`Semigroup.HasUniqueIso`) is invariant under `NormalCatIso`. -/
theorem NormalCatIso.hasUniqueIso_iff (e : NormalCatIso C D) :
    HasUniqueIso C ↔ HasUniqueIso D :=
  ⟨normalCatIso_hasUniqueIso e, normalCatIso_hasUniqueIso e.symm⟩

private lemma normalCatIso_hasUniqueRetraction (e : NormalCatIso C D)
    (hC : HasUniqueRetraction C) : HasUniqueRetraction D := by
  intro a b h q₁ q₂ hq₁ hq₂
  have h' : subLE (e.inverse.obj a) (e.inverse.obj b) :=
    e.isInclusionPreserving_inverse.map_subLE h
  have hmap : ∀ q : b ⟶ a, incl h ≫ q = 𝟙 a → incl h' ≫ e.inverse.map q = 𝟙 _ := fun q hq ↦ by
    rw [← e.isInclusionPreserving_inverse.map_incl_eq h, ← e.inverse.map_comp, hq,
      e.inverse.map_id]
  exact normalCatIso_inverse_map_inj e (hC h' _ _ (hmap q₁ hq₁) (hmap q₂ hq₂))

/-- Condition (SC2) (`Semigroup.HasUniqueRetraction`) is invariant under `NormalCatIso`. -/
theorem NormalCatIso.hasUniqueRetraction_iff (e : NormalCatIso C D) :
    HasUniqueRetraction C ↔ HasUniqueRetraction D :=
  ⟨normalCatIso_hasUniqueRetraction e, normalCatIso_hasUniqueRetraction e.symm⟩

private lemma normalCatIso_hasStrongConeAtEveryObj (e : NormalCatIso C D)
    (hC : HasStrongConeAtEveryObj C) : HasStrongConeAtEveryObj D := by
  intro d
  obtain ⟨γ, hγv, hγs⟩ := hC (e.inverse.obj d)
  exact ⟨e.mapCone γ, by simp [hγv, e.functor_obj_inv], (e.isStrongCone_mapCone_iff γ).mpr hγs⟩

/-- Condition (SC3) (`Semigroup.HasStrongConeAtEveryObj`) is invariant under `NormalCatIso`. -/
theorem NormalCatIso.hasStrongConeAtEveryObj_iff (e : NormalCatIso C D) :
    HasStrongConeAtEveryObj C ↔ HasStrongConeAtEveryObj D :=
  ⟨normalCatIso_hasStrongConeAtEveryObj e, normalCatIso_hasStrongConeAtEveryObj e.symm⟩

end NormalCatIsoInvariance

/-! ### 2. Forward Direction: Properties of `LeftIdealCat B` for a Normal Band -/

namespace IsNormalBand

section LeftIdealNormalBand

variable {B : Type u} [Semigroup B] [IsNormalBand B]

private lemma mul_mul_mul_eq (a b : B) : a * (a * b) * b = a * b := by
  rw [← mul_assoc, mul_self, mul_assoc, mul_self]

/-- In `LeftIdealCat B` for a normal band $B$, any isomorphism $r(a, u, b)$ has multiplier
$u = a b$. -/
theorem isIso_rMor_eq_mul {a b u : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hu : a * u * b = u) (hIso : IsIso (LeftIdealCat.rMor ha hb u hu)) : u = a * b := by
  obtain ⟨hRua, hLub⟩ := (LeftIdealCat.isIso_rMor_iff ha hb hu).mp hIso
  exact (isBand.greenR_iff.mp hRua).1.symm.trans (mul_eq_of_greenL a hLub)

/-- In `LeftIdealCat B` for a normal band $B$, two objects $B a$ and $B b$ are isomorphic if and
only if $a \mathrel{\mathcal{J}} b$. -/
theorem nonempty_iso_mkObj_iff_greenJ {a b : B} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) :
    Nonempty (LeftIdealCat.mkObj ha ≅ LeftIdealCat.mkObj hb) ↔ GreenJ a b := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hJ ↦ ?_⟩
  · let u := LeftIdealCat.homVal ha hb e.hom
    have hu := LeftIdealCat.homVal_spec ha hb e.hom
    have hIso : IsIso (LeftIdealCat.rMor ha hb u hu) := by
      rw [LeftIdealCat.rMor_homVal ha hb e.hom]; infer_instance
    obtain ⟨hRua, hLub⟩ := (LeftIdealCat.isIso_rMor_iff ha hb hu).mp hIso
    have hu_eq : u = a * b := isIso_rMor_eq_mul ha hb hu hIso
    have hR2 : u * a = a := (isBand.greenR_iff.mp hRua).2
    have hL2 : b * u = b := (isBand.greenL_iff.mp hLub).2
    refine greenJ_iff.mpr ⟨?_, ?_⟩
    · rwa [hu_eq] at hR2
    · rw [hu_eq, ← mul_assoc] at hL2; exact hL2
  · obtain ⟨haba, hbab⟩ := greenJ_iff.mp hJ
    have hIso : IsIso (LeftIdealCat.rMor ha hb (a * b) (mul_mul_mul_eq a b)) :=
      (LeftIdealCat.isIso_rMor_iff ha hb (mul_mul_mul_eq a b)).mpr
        ⟨isBand.greenR_iff.mpr ⟨by rw [← mul_assoc, mul_self], haba⟩,
         isBand.greenL_iff.mpr ⟨by rw [mul_assoc, mul_self], by rw [← mul_assoc, hbab]⟩⟩
    exact ⟨asIso (LeftIdealCat.rMor ha hb (a * b) (mul_mul_mul_eq a b))⟩

/-- In `LeftIdealCat B` for a normal band $B$, whenever $B a \cong B b$, the morphism
$r(a, a b, b) : B a \to B b$ is an isomorphism. -/
theorem isIso_rMor_mul_of_iso {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hIso : Nonempty (LeftIdealCat.mkObj ha ≅ LeftIdealCat.mkObj hb)) :
    IsIso (LeftIdealCat.rMor ha hb (a * b)
      (by rw [← mul_assoc, mul_self, mul_assoc, mul_self])) := by
  obtain ⟨haba, hbab⟩ := greenJ_iff.mp ((nonempty_iso_mkObj_iff_greenJ ha hb).mp hIso)
  exact (LeftIdealCat.isIso_rMor_iff ha hb _).mpr
    ⟨isBand.greenR_iff.mpr ⟨by rw [← mul_assoc, mul_self], haba⟩,
     isBand.greenL_iff.mpr ⟨by rw [mul_assoc, mul_self], by rw [← mul_assoc, hbab]⟩⟩

/-- For any normal band $B$, `LeftIdealCat B` satisfies (SC1) (`Semigroup.HasUniqueIso`). -/
theorem hasUniqueIso_leftIdealCat : HasUniqueIso (LeftIdealCat B) := by
  intro I J α β hα hβ
  obtain ⟨a, ha, rfl⟩ := I.exists_mkObj; obtain ⟨b, hb, rfl⟩ := J.exists_mkObj
  rw [← LeftIdealCat.rMor_homVal ha hb α] at hα ⊢
  rw [← LeftIdealCat.rMor_homVal ha hb β] at hβ ⊢
  rw [LeftIdealCat.rMor_eq_rMor_same_iff]
  exact (isIso_rMor_eq_mul ha hb _ hα).trans (isIso_rMor_eq_mul ha hb _ hβ).symm

/-- In `LeftIdealCat B` for a normal band $B$, any retraction of an inclusion
$j(B a_0, B a)$ equals $r(a, a a_0, a_0)$. -/
theorem retraction_mkObj_eq_rMor_mul {a₀ a : B} (ha₀ : IsIdempotentElem a₀)
    (ha : IsIdempotentElem a) (h : subLE (LeftIdealCat.mkObj ha₀) (LeftIdealCat.mkObj ha))
    {q : LeftIdealCat.mkObj ha ⟶ LeftIdealCat.mkObj ha₀}
    (hq : incl h ≫ q = 𝟙 (LeftIdealCat.mkObj ha₀)) :
    q = LeftIdealCat.rMor ha ha₀ (a * a₀)
      (by rw [← mul_assoc, mul_self, mul_assoc, mul_self]) := by
  set u := LeftIdealCat.homVal ha ha₀ q
  have hu : a * u * a₀ = u := LeftIdealCat.homVal_spec ha ha₀ q
  have hq_eq := LeftIdealCat.rMor_homVal ha ha₀ q
  rw [← hq_eq, LeftIdealCat.incl_mkObj_eq_rMor ha₀ ha h, LeftIdealCat.rMor_comp_rMor,
    ← LeftIdealCat.rMor_self ha₀, LeftIdealCat.rMor_eq_rMor_same_iff] at hq
  have hau : a * u = u := by
    conv_lhs => rw [← hu]
    rw [← mul_assoc a (a * u) a₀, ← mul_assoc a a u, mul_self, hu]
  have hua₀ : u * a₀ = u := by
    conv_lhs => rw [← hu]
    rw [mul_assoc (a * u) a₀, mul_self, hu]
  rw [← hq_eq, LeftIdealCat.rMor_eq_rMor_same_iff]
  exact hau.symm.trans (mul_eq_of_greenL a (isBand.greenL_iff.mpr ⟨hua₀, hq⟩))

/-- For any normal band $B$, `LeftIdealCat B` satisfies (SC2) (`Semigroup.HasUniqueRetraction`). -/
theorem hasUniqueRetraction_leftIdealCat : HasUniqueRetraction (LeftIdealCat B) := by
  intro I J h q₁ q₂ hq₁ hq₂
  obtain ⟨a₀, ha₀, rfl⟩ := I.exists_mkObj; obtain ⟨a, ha, rfl⟩ := J.exists_mkObj
  exact (retraction_mkObj_eq_rMor_mul ha₀ ha h hq₁).trans
    (retraction_mkObj_eq_rMor_mul ha₀ ha h hq₂).symm

/-- Compatibility of every principal cone `principalCone x` in `LeftIdealCat B` with the canonical
isomorphism $r(a, a b, b)$ between isomorphic objects $B a \cong B b$. -/
theorem principalCone_app_iso (x : B) {a b : B} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (hIso : Nonempty (LeftIdealCat.mkObj ha ≅ LeftIdealCat.mkObj hb)) :
    (principalCone x).app (LeftIdealCat.mkObj ha) =
      LeftIdealCat.rMor ha hb (a * b) (by rw [← mul_assoc, mul_self, mul_assoc, mul_self]) ≫
        (principalCone x).app (LeftIdealCat.mkObj hb) := by
  obtain ⟨haba, _⟩ := greenJ_iff.mp ((nonempty_iso_mkObj_iff_greenJ ha hb).mp hIso)
  refine LeftIdealCat.Hom.ext_val fun y ↦ ?_
  have hy : y.val * a = y.val :=
      ha.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp y.property)
  simp only [LeftIdealCat.comp_toFun, LeftIdealCat.rMor_toFun_coe, principalCone_app_toFun_coe]
  calc y.val * x = (y.val * a) * x := by rw [hy]
    _ = y.val * ((a * b * a) * x) := by rw [haba, mul_assoc]
    _ = y.val * (a * a * b * x) := by rw [mul_middle_comm a b a x]
    _ = y.val * (a * b) * x := by rw [mul_self]; simp only [mul_assoc]

/-- Every principal cone `principalCone x` in `LeftIdealCat B` of a normal band $B$ is a strong
cone. -/
theorem isStrongCone_principalCone (x : B) : IsStrongCone (principalCone x) := by
  intro I J hIso
  obtain ⟨a, ha, rfl⟩ := I.exists_mkObj
  obtain ⟨b, hb, rfl⟩ := J.exists_mkObj
  have hαiso := isIso_rMor_mul_of_iso ha hb hIso
  refine ⟨LeftIdealCat.rMor ha hb (a * b) (mul_mul_mul_eq a b),
    ⟨hαiso, (principalCone_app_iso x ha hb hIso).symm⟩,
    fun β ⟨hβiso, _⟩ ↦ hasUniqueIso_leftIdealCat β _ hβiso hαiso⟩

/-- For any normal band $B$, `LeftIdealCat B` satisfies (SC3)
(`Semigroup.HasStrongConeAtEveryObj`). -/
theorem hasStrongConeAtEveryObj_leftIdealCat : HasStrongConeAtEveryObj (LeftIdealCat B) := by
  intro I
  obtain ⟨x, hx, rfl⟩ := I.exists_mkObj
  exact ⟨principalCone x, rfl, isStrongCone_principalCone x⟩

end LeftIdealNormalBand

end IsNormalBand

/-! ### 3. Converse Direction and the Preenu–Rajan–Zeenath Characterization -/

section SubobjectRigidity

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- Under (SC1), every strong cone $\gamma$ satisfies $\gamma(z_\gamma) = \mathbb{1}_{z_\gamma}$. -/
theorem cone_app_vertex_eq_id_of_isStrongCone (hSC1 : HasUniqueIso C)
    {γ : Cone C} (hγ : IsStrongCone γ) : γ.app γ.vertex = 𝟙 γ.vertex := by
  obtain ⟨d, hd⟩ := γ.exists_isIso
  have : IsIso (γ.app d) := hd
  obtain ⟨α, ⟨hαiso, hαeq⟩, -⟩ := hγ ⟨asIso (γ.app d)⟩
  rw [hSC1 α (γ.app d) hαiso hd] at hαeq
  exact (cancel_epi (γ.app d)).mp (hαeq.trans (Category.comp_id _).symm)

/-- Subobject rigidity under (SC1) and (SC3): isomorphic subobjects of the same object coincide. -/
theorem eq_of_subLE_of_iso (hSC1 : HasUniqueIso C) (hSC3 : HasStrongConeAtEveryObj C)
    {a c₁ c₂ : C} (h₁ : subLE c₁ a) (h₂ : subLE c₂ a) (e : c₁ ≅ c₂) : c₁ = c₂ := by
  obtain ⟨γ, rfl, hγ⟩ := hSC3 a
  have hγid := cone_app_vertex_eq_id_of_isStrongCone hSC1 hγ
  have hγ1 : γ.app c₁ = incl h₁ := by rw [← γ.naturality h₁, hγid, Category.comp_id]
  have hγ2 : γ.app c₂ = incl h₂ := by rw [← γ.naturality h₂, hγid, Category.comp_id]
  obtain ⟨α, ⟨hαiso, hαeq⟩, -⟩ := hγ ⟨e⟩
  have : IsIso α := hαiso
  rw [hγ1, hγ2] at hαeq
  obtain ⟨h12, -⟩ := incl_of_comp h₁ h₂ α hαeq
  have hαinv : inv α ≫ incl h₁ = incl h₂ := by rw [← hαeq, IsIso.inv_hom_id_assoc]
  obtain ⟨h21, -⟩ := incl_of_comp h₂ h₁ (inv α) hαinv
  exact subLE_antisymm h12 h21

end SubobjectRigidity

section ConverseCharacterization

variable {C : Type u} [Category.{v} C] [NormalCategory C]

/-- Under (SC1) in a normal category, every strong cone is idempotent in `Cone C`. -/
theorem isIdempotentElem_of_isStrongCone (hSC1 : HasUniqueIso C)
    {γ : Cone C} (hγ : IsStrongCone γ) : IsIdempotentElem γ :=
  isIdempotentElem_cone_iff.mpr (cone_app_vertex_eq_id_of_isStrongCone hSC1 hγ)

/-- Under (SC1), post-composing a strong cone with an epimorphism yields a strong cone. -/
theorem isStrongCone_compEpi (hSC1 : HasUniqueIso C) {γ : Cone C} (hγ : IsStrongCone γ)
    {z' : C} (f : γ.vertex ⟶ z') [Epi f] : IsStrongCone (γ.compEpi f) := by
  intro c d hiso
  obtain ⟨α, ⟨hαiso, hαeq⟩, -⟩ := hγ hiso
  refine ⟨α, ⟨hαiso, ?_⟩, fun β ⟨hβiso, _⟩ ↦ hSC1 β α hβiso hαiso⟩
  change α ≫ γ.app d ≫ f = γ.app c ≫ f
  rw [← Category.assoc, hαeq]

/-- Under (SC1), right multiplication by any cone preserves `IsStrongCone`. -/
theorem isStrongCone_mul (hSC1 : HasUniqueIso C) {γ δ : Cone C} (hγ : IsStrongCone γ) :
    IsStrongCone (γ * δ) :=
  isStrongCone_compEpi hSC1 hγ (epiPart (δ.app γ.vertex))

/-- Uniqueness of normal factorizations in a normal category satisfying (SC1)–(SC3). -/
theorem unique_normal_fac_of_sc (hSC1 : HasUniqueIso C) (hSC2 : HasUniqueRetraction C)
    (hSC3 : HasStrongConeAtEveryObj C) {a b c₁ c₂ d₁ d₂ : C} {f : a ⟶ b}
    {q₁ : a ⟶ c₁} {u₁ : c₁ ⟶ d₁} {h₁ : subLE d₁ b}
    {q₂ : a ⟶ c₂} {u₂ : c₂ ⟶ d₂} {h₂ : subLE d₂ b}
    (hq₁ : IsRetraction q₁) (hu₁ : IsIso u₁) (hf₁ : f = q₁ ≫ u₁ ≫ incl h₁)
    (hq₂ : IsRetraction q₂) (hu₂ : IsIso u₂) (hf₂ : f = q₂ ≫ u₂ ≫ incl h₂) :
    ∃ (hc : c₁ = c₂) (hd : d₁ = d₂),
      q₁ ≫ eqToHom hc = q₂ ∧ eqToHom hc.symm ≫ u₁ ≫ eqToHom hd = u₂ := by
  have : Epi q₁ := hq₁.epi; have : Epi q₂ := hq₂.epi
  have : IsIso u₁ := hu₁; have : IsIso u₂ := hu₂
  obtain ⟨hd, -⟩ := eq_of_epi_comp_incl (q₁ ≫ u₁) h₁ (q₂ ≫ u₂) h₂
    (by rw [Category.assoc, ← hf₁, hf₂, Category.assoc])
  obtain ⟨hc₁a, hq₁s⟩ := hq₁; obtain ⟨hc₂a, hq₂s⟩ := hq₂
  have hc : c₁ = c₂ :=
    eq_of_subLE_of_iso hSC1 hSC3 hc₁a hc₂a (asIso (u₁ ≫ eqToHom hd ≫ inv u₂))
  refine ⟨hc, hd, ?_, ?_⟩
  · subst hc; subst hd
    simpa only [eqToHom_refl, Category.comp_id] using hSC2 hc₁a q₁ q₂ hq₁s hq₂s
  · subst hc; subst hd
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hSC1 u₁ u₂ hu₁ hu₂

/-- Every morphism in `LeftIdealCat B` of a normal band $B$ admits a unique normal factorization. -/
theorem IsNormalBand.unique_normal_fac_leftIdealCat {B : Type u} [Semigroup B] [IsNormalBand B]
    {a b c₁ c₂ d₁ d₂ : LeftIdealCat B} {f : a ⟶ b}
    {q₁ : a ⟶ c₁} {u₁ : c₁ ⟶ d₁} {h₁ : subLE d₁ b}
    {q₂ : a ⟶ c₂} {u₂ : c₂ ⟶ d₂} {h₂ : subLE d₂ b}
    (hq₁ : IsRetraction q₁) (hu₁ : IsIso u₁) (hf₁ : f = q₁ ≫ u₁ ≫ incl h₁)
    (hq₂ : IsRetraction q₂) (hu₂ : IsIso u₂) (hf₂ : f = q₂ ≫ u₂ ≫ incl h₂) :
    ∃ (hc : c₁ = c₂) (hd : d₁ = d₂),
      q₁ ≫ eqToHom hc = q₂ ∧ eqToHom hc.symm ≫ u₁ ≫ eqToHom hd = u₂ :=
  unique_normal_fac_of_sc hasUniqueIso_leftIdealCat hasUniqueRetraction_leftIdealCat
    hasStrongConeAtEveryObj_leftIdealCat hq₁ hu₁ hf₁ hq₂ hu₂ hf₂

/-- The subsemigroup $T(C) \subseteq \widehat{C}$ of all strong cones in a normal category $C$
satisfying (SC1). -/
@[expose]
noncomputable def strongConeSubsemigroup (hSC1 : HasUniqueIso C) : Subsemigroup (Cone C) where
  carrier := {γ : Cone C | IsStrongCone γ}
  mul_mem' hγ _ := isStrongCone_mul hSC1 hγ

/-- Definitional unfolding of `Semigroup.strongConeSubsemigroup`. -/
lemma strongConeSubsemigroup_def (hSC1 : HasUniqueIso C) :
    (strongConeSubsemigroup hSC1 : Set (Cone C)) = {γ : Cone C | IsStrongCone γ} := rfl

@[simp, grind =]
theorem mem_strongConeSubsemigroup_iff (hSC1 : HasUniqueIso C) {γ : Cone C} :
    γ ∈ strongConeSubsemigroup hSC1 ↔ IsStrongCone γ := Iff.rfl

/-- Under (SC1), the strong-cone subsemigroup `strongConeSubsemigroup hSC1` is a band. -/
theorem isBand_strongConeSubsemigroup (hSC1 : HasUniqueIso C) :
    IsBand (strongConeSubsemigroup hSC1) := fun γ ↦
  Subtype.ext (isIdempotentElem_of_isStrongCone hSC1 γ.property)

private lemma incl_comp_eqToHom_retraction {a₁ a₂ b : C} (ha : a₁ = a₂)
    (h₁ : subLE a₁ b) (h₂ : subLE a₂ b) {q : b ⟶ a₁} (hq : incl h₁ ≫ q = 𝟙 a₁) :
    incl h₂ ≫ (q ≫ eqToHom ha) = 𝟙 a₂ := by
  subst ha; simpa only [eqToHom_refl, Category.comp_id] using hq

private lemma eq_of_rees_le_of_vertex_eq (hSC1 : HasUniqueIso C) (hSC2 : HasUniqueRetraction C)
    {γ θ₁ θ₂ : Cone C} (hγ : IsStrongCone γ) (hθ₁ : IsStrongCone θ₁) (hθ₂ : IsStrongCone θ₂)
    (h1l : θ₁ * γ = θ₁) (h1r : γ * θ₁ = θ₁)
    (h2l : θ₂ * γ = θ₂) (h2r : γ * θ₂ = θ₂)
    (hv : θ₁.vertex = θ₂.vertex) : θ₁ = θ₂ := by
  have hγi := isIdempotentElem_of_isStrongCone hSC1 hγ
  obtain ⟨⟨hsub₁, hq₁⟩, hcomp₁⟩ :=
    (cone_idempotent_naturalLE_iff hγi (isIdempotentElem_of_isStrongCone hSC1 hθ₁)).mp ⟨h1l, h1r⟩
  obtain ⟨⟨hsub₂, hq₂⟩, hcomp₂⟩ :=
    (cone_idempotent_naturalLE_iff hγi (isIdempotentElem_of_isStrongCone hSC1 hθ₂)).mp ⟨h2l, h2r⟩
  have hqeq : θ₁.app γ.vertex ≫ eqToHom hv = θ₂.app γ.vertex :=
    hSC2 hsub₂ _ _ (incl_comp_eqToHom_retraction hv hsub₁ hsub₂ hq₁) hq₂
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  have h1c : θ₁.app c = γ.app c ≫ θ₁.app γ.vertex := by
    simpa using (Cone.ext_iff.mp hcomp₁).2 c
  have h2c : θ₂.app c = γ.app c ≫ θ₂.app γ.vertex := by
    simpa using (Cone.ext_iff.mp hcomp₂).2 c
  rw [h1c, h2c, Category.assoc, hqeq]

private lemma subLE_im_app_of_isStrongCone (hSC1 : HasUniqueIso C)
    {θ : Cone C} (hθ : IsStrongCone θ) {p q r : C}
    (hqp : subLE q p) (hrt : subLE r θ.vertex) (hiso : Nonempty (q ≅ r)) :
    subLE r (im (θ.app p)) := by
  have hθid := cone_app_vertex_eq_id_of_isStrongCone hSC1 hθ
  have hθr : θ.app r = incl hrt := by rw [← θ.naturality hrt, hθid, Category.comp_id]
  obtain ⟨σ, ⟨hσiso, hσeq⟩, -⟩ := hθ hiso
  have : IsIso σ := hσiso
  have hcomp : (inv σ ≫ incl hqp ≫ epiPart (θ.app p)) ≫ incl (im_subLE (θ.app p)) = incl hrt := by
    rw [Category.assoc, Category.assoc, epiPart_comp_incl, θ.naturality hqp, ← hσeq, hθr,
      IsIso.inv_hom_id_assoc]
  exact (incl_of_comp hrt (im_subLE (θ.app p)) _ hcomp).1

private lemma strongCone_quad_vertex_mem_common {γ δ η : Cone C} :
    subLE (γ * δ * η * γ).vertex γ.vertex ∧
      (∃ y : C, subLE y δ.vertex ∧ Nonempty ((γ * δ * η * γ).vertex ≅ y)) ∧
      (∃ z : C, subLE z η.vertex ∧ Nonempty ((γ * δ * η * γ).vertex ≅ z)) := by
  set d₁ := im (δ.app γ.vertex)
  set d₂ := im (η.app d₁)
  set w := im (γ.app d₂)
  obtain ⟨z, w', q₃, u₃, hw'a, ⟨hzd₂, hq₃s⟩, hu₃, hfac₃⟩ := has_normal_fac (γ.app d₂)
  have : Epi q₃ := (isRetraction_iff.mpr ⟨hzd₂, hq₃s⟩).epi; have : IsIso u₃ := hu₃
  have hw_eq : w = w' :=
    im_eq_of_epi_comp_incl (q₃ ≫ u₃) hw'a (by rw [Category.assoc, ← hfac₃])
  have hwz : Nonempty (w ≅ z) := ⟨(asIso (u₃ ≫ eqToHom hw_eq.symm)).symm⟩
  obtain ⟨y₂, d₂', q₂, u₂, hd₂'e, ⟨hy₂d₁, hq₂s⟩, hu₂, hfac₂⟩ := has_normal_fac (η.app d₁)
  have : Epi q₂ := (isRetraction_iff.mpr ⟨hy₂d₁, hq₂s⟩).epi; have : IsIso u₂ := hu₂
  have hd₂_eq : d₂ = d₂' :=
    im_eq_of_epi_comp_incl (q₂ ≫ u₂) hd₂'e (by rw [Category.assoc, ← hfac₂])
  let m : z ⟶ y₂ := incl hzd₂ ≫ eqToHom hd₂_eq ≫ inv u₂
  have : Mono m := mono_comp _ _
  obtain ⟨um, hum, _⟩ := exists_isIso_comp_incl_of_mono m
  have : IsIso um := hum
  have hwy : Nonempty (w ≅ im m) := let ⟨ewz⟩ := hwz; ⟨ewz.trans (asIso um)⟩
  refine ⟨im_subLE (γ.app d₂),
    ⟨im m, subLE_trans (subLE_trans (im_subLE m) hy₂d₁) (im_subLE _), hwy⟩,
    ⟨z, subLE_trans hzd₂ (im_subLE _), hwz⟩⟩

private lemma strongCone_quad_vertex_le (hSC1 : HasUniqueIso C)
    {γ δ η : Cone C} (hγ : IsStrongCone γ) (hδ : IsStrongCone δ) (hη : IsStrongCone η)
    {x y z : C} (hx : subLE x γ.vertex) (hy : subLE y δ.vertex) (hz : subLE z η.vertex)
    (hxy : Nonempty (x ≅ y)) (hxz : Nonempty (x ≅ z)) :
    subLE x (γ * δ * η * γ).vertex := by
  have hy_d₁ := subLE_im_app_of_isStrongCone hSC1 hδ hx hy hxy
  have hz_d₂ := subLE_im_app_of_isStrongCone hSC1 hη hy_d₁ hz
    (let ⟨exy⟩ := hxy; let ⟨exz⟩ := hxz; ⟨exy.symm.trans exz⟩)
  exact subLE_im_app_of_isStrongCone hSC1 hγ hz_d₂ hx (let ⟨exz⟩ := hxz; ⟨exz.symm⟩)

/-- Under (SC1) and (SC2) in a normal category $C$, the strong-cone subsemigroup
`strongConeSubsemigroup hSC1` is a normal band. -/
theorem isNormalBand_strongConeSubsemigroup (hSC1 : HasUniqueIso C)
    (hSC2 : HasUniqueRetraction C) : IsNormalBand (strongConeSubsemigroup hSC1) where
  isBand := isBand_strongConeSubsemigroup hSC1
  mul_normal γ δ η := Subtype.ext <| by
    obtain ⟨hx1, ⟨y1, hy1, hxy1⟩, ⟨z1, hz1, hxz1⟩⟩ :=
      strongCone_quad_vertex_mem_common (γ := γ.val) (δ := δ.val) (η := η.val)
    obtain ⟨hx2, ⟨y2, hy2, hxy2⟩, ⟨z2, hz2, hxz2⟩⟩ :=
      strongCone_quad_vertex_mem_common (γ := γ.val) (δ := η.val) (η := δ.val)
    have hv : (γ.val * δ.val * η.val * γ.val).vertex = (γ.val * η.val * δ.val * γ.val).vertex :=
      subLE_antisymm (strongCone_quad_vertex_le hSC1 γ.property η.property δ.property hx1 hz1 hy1
          hxz1 hxy1)
        (strongCone_quad_vertex_le hSC1 γ.property δ.property η.property hx2 hz2 hy2 hxz2 hxy2)
    have hγi : γ.val * γ.val = γ.val := isIdempotentElem_of_isStrongCone hSC1 γ.property
    have hs1 : IsStrongCone (γ.val * δ.val * η.val * γ.val) :=
      isStrongCone_mul hSC1 (isStrongCone_mul hSC1 (isStrongCone_mul hSC1 γ.property))
    have hs2 : IsStrongCone (γ.val * η.val * δ.val * γ.val) :=
      isStrongCone_mul hSC1 (isStrongCone_mul hSC1 (isStrongCone_mul hSC1 γ.property))
    change γ.val * δ.val * η.val * γ.val = γ.val * η.val * δ.val * γ.val
    exact eq_of_rees_le_of_vertex_eq hSC1 hSC2 γ.property hs1 hs2
      (by rw [mul_assoc (γ.val * δ.val * η.val), hγi]) (by simp only [← mul_assoc, hγi])
      (by rw [mul_assoc (γ.val * η.val * δ.val), hγi]) (by simp only [← mul_assoc, hγi]) hv

private lemma strongCone_greenLLE_iff (hSC1 : HasUniqueIso C)
    {γ δ : strongConeSubsemigroup hSC1} : GreenLLE γ δ ↔ subLE γ.val.vertex δ.val.vertex := by
  rw [(isBand_strongConeSubsemigroup hSC1).greenLLE_iff]
  refine ⟨fun h ↦ cone_greenLLE_iff.mp ((congrArg Subtype.val h) ▸ greenLLE_mul_left γ.val δ.val),
    fun hsub ↦ Subtype.ext ?_⟩
  have hδ : δ.val.app γ.val.vertex = incl hsub := by
    rw [← δ.val.naturality hsub, cone_app_vertex_eq_id_of_isStrongCone hSC1 δ.property,
        Category.comp_id]
  have hfac : (𝟙 γ.val.vertex) ≫ incl hsub = δ.val.app γ.val.vertex :=
    (Category.id_comp _).trans hδ.symm
  have hv : im (δ.val.app γ.val.vertex) = γ.val.vertex := im_eq_of_epi_comp_incl (𝟙 _) hsub hfac
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  change (γ.val.app c ≫ epiPart (δ.val.app γ.val.vertex)) ≫ eqToHom hv = γ.val.app c
  rw [Category.assoc, epiPart_eq_of_epi_comp_incl (𝟙 _) hsub hfac, Category.comp_id]

private lemma strongCone_eqToHom_comp_incl_eq {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : subLE a₁ b₁) (h₂ : subLE a₂ b₂) :
    eqToHom ha ≫ incl h₂ = incl h₁ ≫ eqToHom hb := by subst ha; subst hb; simp

private lemma strongCone_im_eq_of_hom_eq {a b : C} {f₁ f₂ : a ⟶ b} (h : f₁ = f₂) :
    im f₁ = im f₂ := by cases h; rfl

private lemma strongCone_epiPart_eq_of_hom_eq {a b : C} {f₁ f₂ : a ⟶ b} (h : f₁ = f₂) :
    epiPart f₁ ≫ eqToHom (strongCone_im_eq_of_hom_eq h) = epiPart f₂ := by cases h; simp

private lemma strongCone_incl_eq_eqToHom {a b : C} (h : subLE a b) (heq : a = b) :
    incl h = eqToHom heq := by subst heq; simp

private lemma strongCone_app_comp_incl_congr {γ₁ γ₂ : Cone C} (hγ : γ₁ = γ₂) {a b : C}
    (h₁ : subLE γ₁.vertex b) (h₂ : subLE γ₂.vertex b) :
    γ₁.app a ≫ incl h₁ = γ₂.app a ≫ incl h₂ := by subst hγ; rfl

private lemma strongCone_mul_app_comp_incl (γ₁ γ₂ : Cone C) {a b k : C}
    (h₁ : subLE γ₁.vertex b) (h₂ : subLE γ₂.vertex k) (h₁₂ : subLE (γ₁ * γ₂).vertex k) :
    (γ₁ * γ₂).app a ≫ incl h₁₂ = (γ₁.app a ≫ incl h₁) ≫ (γ₂.app b ≫ incl h₂) := by
  have hsub_im : subLE (im (γ₂.app γ₁.vertex)) k := h₁₂
  change (γ₁.app a ≫ epiPart (γ₂.app γ₁.vertex)) ≫ incl hsub_im = _
  rw [show incl hsub_im = incl (im_subLE (γ₂.app γ₁.vertex)) ≫ incl h₂ from (incl_comp _ _).symm,
    Category.assoc, ← Category.assoc (epiPart _), epiPart_comp_incl, ← γ₂.naturality h₁,
    Category.assoc, Category.assoc]

private lemma strongCone_compEpi_epiPart_comp_incl_eq {c₁ c₂ : C} (γ : Cone C)
    (f : γ.vertex ⟶ c₁) (h : subLE c₁ c₂) :
    γ.compEpi (epiPart (f ≫ incl h)) = γ.compEpi (epiPart f) := by
  have hfac : epiPart f ≫ incl (subLE_trans (im_subLE f) h) = f ≫ incl h := by
    rw [← incl_comp (im_subLE f) h, ← Category.assoc, epiPart_comp_incl]
  have him := im_eq_of_epi_comp_incl (epiPart f) _ hfac
  refine Cone.ext_of_vertex_eq him fun d ↦ ?_
  change (γ.app d ≫ epiPart (f ≫ incl h)) ≫ eqToHom him = γ.app d ≫ epiPart f
  rw [Category.assoc, epiPart_eq_of_epi_comp_incl (epiPart f) _ hfac]

/-- Principal left ideal `{γ : strongConeSubsemigroup hSC1 | subLE γ.1.vertex c}` in
`LeftIdealCat (strongConeSubsemigroup hSC1)`. -/
@[expose]
def strongConeLeftIdealObj (hSC1 : HasUniqueIso C) (hSC3 : HasStrongConeAtEveryObj C)
    (c : C) : LeftIdealCat (strongConeSubsemigroup hSC1) where
  carrier := {γ : strongConeSubsemigroup hSC1 | subLE γ.val.vertex c}
  exists_idempotent' := by
    obtain ⟨ε, hεv, hεs⟩ := hSC3 c
    refine ⟨⟨ε, hεs⟩, Subtype.ext (isIdempotentElem_of_isStrongCone hSC1 hεs), Set.ext fun γ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, mem_leftPrincipalIdeal_iff, strongCone_greenLLE_iff, hεv]

@[simp, grind =]
theorem strongConeLeftIdealObj_carrier (hSC1 : HasUniqueIso C)
    (hSC3 : HasStrongConeAtEveryObj C) (c : C) :
    (strongConeLeftIdealObj hSC1 hSC3 c).carrier =
      {γ : strongConeSubsemigroup hSC1 | subLE γ.val.vertex c} := rfl

/-- The chosen idempotent generator of `strongConeLeftIdealObj hSC1 hSC3 c` has vertex `c`. -/
theorem strongConeLeftIdealObj_gen_vertex (hSC1 : HasUniqueIso C)
    (hSC3 : HasStrongConeAtEveryObj C) (c : C) :
    (strongConeLeftIdealObj hSC1 hSC3 c).gen.val.vertex = c := by
  obtain ⟨εc, hεcv, hεcs⟩ := hSC3 c
  have hmem : (⟨εc, hεcs⟩ : strongConeSubsemigroup hSC1) ∈
      (strongConeLeftIdealObj hSC1 hSC3 c).carrier := by
    change subLE εc.vertex c; rw [hεcv]; exact subLE_refl c
  rw [(strongConeLeftIdealObj hSC1 hSC3 c).carrier_eq_gen, mem_leftPrincipalIdeal_iff,
    strongCone_greenLLE_iff, hεcv] at hmem
  exact subLE_antisymm (strongConeLeftIdealObj hSC1 hSC3 c).genMem.property hmem

/-- Every cone belonging to an object `I : LeftIdealCat (strongConeSubsemigroup hSC1)` has vertex
bounded by `I.gen.1.vertex`. -/
theorem mem_strongConeLeftIdeal_subLE_gen {hSC1 : HasUniqueIso C}
    {I : LeftIdealCat (strongConeSubsemigroup hSC1)} (x : I.carrier) :
    subLE x.val.val.vertex I.gen.val.vertex :=
  (strongCone_greenLLE_iff hSC1).mp (mem_leftPrincipalIdeal_iff.mp (I.carrier_eq_gen ▸ x.property))

/-- Under (SC1) and (SC3), any normal category $C$ is isomorphic as a normal category to
`LeftIdealCat (strongConeSubsemigroup hSC1)`. -/
@[expose]
noncomputable def strongConeLeftIdealCatNormalCatIso (hSC1 : HasUniqueIso C)
    (hSC3 : HasStrongConeAtEveryObj C) :
    NormalCatIso C (LeftIdealCat (strongConeSubsemigroup hSC1)) where
  functor :=
    { obj := strongConeLeftIdealObj hSC1 hSC3
      map := fun {c₁ c₂} f ↦
        { toFun := fun x ↦
            ⟨⟨x.val.val.compEpi (epiPart
                (incl x.property ≫ f)), isStrongCone_compEpi hSC1 x.val.property _⟩,
              im_subLE (incl x.property ≫ f)⟩
          exists_mul_right' := by
            obtain ⟨ε₁, hε₁v, hε₁s⟩ := hSC3 c₁
            have hε₁id := cone_app_vertex_eq_id_of_isStrongCone hSC1 hε₁s
            let η : Cone C := ε₁.compEpi (eqToHom hε₁v ≫ epiPart f)
            have hηs : IsStrongCone η := isStrongCone_compEpi hSC1 hε₁s _
            have hηv : subLE η.vertex c₂ := im_subLE f
            refine ⟨⟨η, hηs⟩, fun x ↦ Subtype.ext ?_⟩
            have hγ : subLE x.val.val.vertex c₁ := x.property
            have hε₁_app : ε₁.app x.val.val.vertex ≫ eqToHom hε₁v = incl hγ := by
              subst hε₁v; rw [eqToHom_refl, Category.comp_id, ← ε₁.naturality hγ, hε₁id,
                Category.comp_id]
            have hη_fac : η.app x.val.val.vertex ≫ incl hηv = incl hγ ≫ f := by
              change (ε₁.app x.val.val.vertex ≫ eqToHom hε₁v ≫ epiPart f) ≫ incl (im_subLE f) = _
              rw [← Category.assoc (ε₁.app x.val.val.vertex) (eqToHom hε₁v), hε₁_app,
                Category.assoc, epiPart_comp_incl]
            have hfac_tot : epiPart (η.app x.val.val.vertex) ≫
                incl (subLE_trans (im_subLE (η.app x.val.val.vertex)) hηv) = incl hγ ≫ f := by
              rw [← incl_comp (im_subLE (η.app x.val.val.vertex)) hηv, ← Category.assoc,
                epiPart_comp_incl, hη_fac]
            have hEpi : Epi (epiPart (η.app x.val.val.vertex)) :=
                epi_epiPart (η.app x.val.val.vertex)
            refine Cone.ext_of_vertex_eq
              (@im_eq_of_epi_comp_incl C _ _ _ _ _ _ (epiPart
                  (η.app x.val.val.vertex)) hEpi _ hfac_tot)
              fun d ↦ ?_
            change (x.val.val.app d ≫ epiPart (incl hγ ≫ f)) ≫ eqToHom _ =
              x.val.val.app d ≫ epiPart (η.app x.val.val.vertex)
            rw [Category.assoc,
              @epiPart_eq_of_epi_comp_incl C _ _ _ _ _ _ (epiPart (η.app x.val.val.vertex)) hEpi _
                hfac_tot] }
      map_id := fun c ↦ LeftIdealCat.Hom.ext_val fun x ↦ Subtype.ext <| by
        have hγ : subLE x.val.val.vertex c := x.property
        have hfac : (𝟙 x.val.val.vertex) ≫ incl hγ = incl hγ ≫ 𝟙 c := by simp
        refine Cone.ext_of_vertex_eq (im_eq_of_epi_comp_incl (𝟙 _) hγ hfac) fun d ↦ ?_
        change (x.val.val.app d ≫ epiPart (incl hγ ≫ 𝟙 c)) ≫ eqToHom _ = x.val.val.app d
        rw [Category.assoc, epiPart_eq_of_epi_comp_incl (𝟙 _) hγ hfac, Category.comp_id]
      map_comp := fun {c₁ c₂ c₃} f g ↦ LeftIdealCat.Hom.ext_val fun x ↦ Subtype.ext <| by
        have hγ : subLE x.val.val.vertex c₁ := x.property
        have hassoc : (incl hγ ≫ f) ≫ g = incl hγ ≫ f ≫ g := Category.assoc _ _ _
        have him₁ := im_comp_eq (incl hγ ≫ f) g
        have him₂ := strongCone_im_eq_of_hom_eq hassoc.symm
        have him := him₂.trans him₁
        refine Cone.ext_of_vertex_eq him fun d ↦ ?_
        have hepi : epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him =
            epiPart (incl hγ ≫ f) ≫ epiPart (incl (im_subLE (incl hγ ≫ f)) ≫ g) := by
          calc epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him
              = (epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him₂) ≫ eqToHom him₁ := by
                rw [Category.assoc (epiPart _), eqToHom_trans]
            _ = _ := by
                rw [strongCone_epiPart_eq_of_hom_eq hassoc.symm,
                  epiPart_comp_eq (incl hγ ≫ f) g]
        change (x.val.val.app d ≫ epiPart (incl hγ ≫ f ≫ g)) ≫ eqToHom him =
          (x.val.val.app d ≫ epiPart (incl hγ ≫ f)) ≫ epiPart (incl (im_subLE (incl hγ ≫ f)) ≫ g)
        rw [Category.assoc (x.val.val.app d), hepi, Category.assoc] }
  inverse :=
    { obj := fun I ↦ I.gen.val.vertex
      map := fun {I _} φ ↦
        (φ.toFun I.genMem).val.val.app I.gen.val.vertex ≫
          incl (mem_strongConeLeftIdeal_subLE_gen (φ.toFun I.genMem))
      map_id := fun I ↦ by
        change I.gen.val.app I.gen.val.vertex ≫ incl (subLE_refl I.gen.val.vertex) =
            𝟙 I.gen.val.vertex
        rw [cone_app_vertex_eq_id_of_isStrongCone hSC1 I.gen.property, incl_self, Category.comp_id]
      map_comp := fun {I J _} φ ψ ↦ by
        exact (strongCone_app_comp_incl_congr
          (congrArg Subtype.val (LeftIdealCat.toFun_coe_eq_mul_genMem ψ (φ.toFun I.genMem)))
          (mem_strongConeLeftIdeal_subLE_gen ((φ ≫ ψ).toFun I.genMem))
          (subLE_trans (im_subLE _) (mem_strongConeLeftIdeal_subLE_gen (ψ.toFun J.genMem)))).trans
          (strongCone_mul_app_comp_incl _ _ (mem_strongConeLeftIdeal_subLE_gen (φ.toFun I.genMem))
            (mem_strongConeLeftIdeal_subLE_gen (ψ.toFun J.genMem)) _) }
  inv_obj_functor := strongConeLeftIdealObj_gen_vertex hSC1 hSC3
  functor_obj_inv I := by
    ext γ; rw [I.carrier_eq_gen, mem_leftPrincipalIdeal_iff, strongCone_greenLLE_iff]; rfl
  inv_map_functor {c₁ c₂} f := by
    let ε₁ := (strongConeLeftIdealObj hSC1 hSC3 c₁).gen.val
    have hε₁_id := cone_app_vertex_eq_id_of_isStrongCone hSC1
      (strongConeLeftIdealObj hSC1 hSC3 c₁).gen.property
    have hv₁ := strongConeLeftIdealObj_gen_vertex hSC1 hSC3 c₁
    have hv₂ := strongConeLeftIdealObj_gen_vertex hSC1 hSC3 c₂
    have hε₁_sub : subLE ε₁.vertex c₁ := (strongConeLeftIdealObj hSC1 hSC3 c₁).genMem.property
    have hγ₂ : subLE (im (incl hε₁_sub ≫ f)) (strongConeLeftIdealObj hSC1 hSC3 c₂).gen.val.vertex :=
      hv₂.symm ▸ im_subLE (incl hε₁_sub ≫ f)
    have hincl_eq : incl hγ₂ ≫ eqToHom hv₂ = incl (im_subLE (incl hε₁_sub ≫ f)) := by
      rw [← strongCone_eqToHom_comp_incl_eq rfl hv₂ hγ₂ (im_subLE (incl hε₁_sub ≫ f)),
        eqToHom_refl, Category.id_comp]
    change eqToHom hv₁.symm ≫
      ((ε₁.app ε₁.vertex ≫ epiPart (incl hε₁_sub ≫ f)) ≫ incl hγ₂) ≫ eqToHom hv₂ = f
    rw [hε₁_id, Category.id_comp, Category.assoc, hincl_eq, epiPart_comp_incl,
      strongCone_incl_eq_eqToHom hε₁_sub hv₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  functor_map_inv {I _} φ := LeftIdealCat.Hom.ext_val fun x ↦ Subtype.ext <| by
    let γ : Cone C := (φ.toFun I.genMem).val.val
    have hγ₂ := mem_strongConeLeftIdeal_subLE_gen (φ.toFun I.genMem)
    simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe]
    have hI_eq : I = strongConeLeftIdealObj hSC1 hSC3 I.gen.val.vertex := by
      ext δ; rw [I.carrier_eq_gen, mem_leftPrincipalIdeal_iff, strongCone_greenLLE_iff]; rfl
    have hy_eq : ((eqToHom hI_eq).toFun x).val = x.val := LeftIdealCat.eqToHom_toFun_coe hI_eq x
    generalize ((eqToHom hI_eq).toFun x) = y at hy_eq ⊢
    rcases y with ⟨y₁, hy₂⟩
    dsimp only at hy_eq
    subst hy_eq
    change x.val.val.compEpi (epiPart (incl hy₂ ≫ γ.app I.gen.val.vertex ≫ incl hγ₂)) =
        (φ.toFun x).val.val
    rw [congrArg Subtype.val (LeftIdealCat.toFun_coe_eq_mul_genMem φ x),
      ← Category.assoc (incl hy₂), γ.naturality hy₂]
    exact strongCone_compEpi_epiPart_comp_incl_eq x.val.val (γ.app x.val.val.vertex) hγ₂
  isInclusionPreserving_functor := ⟨fun {c₁ c₂} h ↦ by
    have hsub : subLE (strongConeLeftIdealObj hSC1 hSC3 c₁)
        (strongConeLeftIdealObj hSC1 hSC3 c₂) := fun _ hγ ↦ subLE_trans hγ h
    refine ⟨hsub, LeftIdealCat.Hom.ext_val fun x ↦ Subtype.ext ?_⟩
    have hγ : subLE x.val.val.vertex c₁ := x.property
    have hfac : (𝟙 x.val.val.vertex) ≫ incl (subLE_trans hγ h) = incl hγ ≫ incl h := by
      rw [Category.id_comp, incl_comp]
    refine Cone.ext_of_vertex_eq (im_eq_of_epi_comp_incl (𝟙 _) (subLE_trans hγ h) hfac) fun d ↦ ?_
    change (x.val.val.app d ≫ epiPart (incl hγ ≫ incl h)) ≫ eqToHom _ = x.val.val.app d
    rw [Category.assoc, epiPart_eq_of_epi_comp_incl (𝟙 _) (subLE_trans hγ h) hfac,
      Category.comp_id]⟩
  isInclusionPreserving_inverse := ⟨fun {I _} hIJ ↦ by
    have hsub := mem_strongConeLeftIdeal_subLE_gen ⟨I.gen, hIJ I.genMem.property⟩
    refine ⟨hsub, ?_⟩
    change I.gen.val.app I.gen.val.vertex ≫ incl hsub = incl hsub
    rw [cone_app_vertex_eq_id_of_isStrongCone hSC1 I.gen.property, Category.id_comp]⟩

@[simp]
theorem strongConeLeftIdealCatNormalCatIso_functor_obj (hSC1 : HasUniqueIso C)
    (hSC3 : HasStrongConeAtEveryObj C) (c : C) :
    (strongConeLeftIdealCatNormalCatIso hSC1 hSC3).functor.obj c =
      strongConeLeftIdealObj hSC1 hSC3 c := rfl

@[simp]
theorem strongConeLeftIdealCatNormalCatIso_inverse_obj_mkObj (hSC1 : HasUniqueIso C)
    (hSC3 : HasStrongConeAtEveryObj C) {ε : strongConeSubsemigroup hSC1}
    (hε : IsIdempotentElem ε) :
    (strongConeLeftIdealCatNormalCatIso hSC1 hSC3).inverse.obj (LeftIdealCat.mkObj hε) =
      ε.val.vertex := by
  have hL : GreenL (LeftIdealCat.mkObj hε).gen ε :=
    greenL_iff_leftPrincipalIdeal_eq.mpr (LeftIdealCat.mkObj hε).carrier_eq_gen.symm
  exact subLE_antisymm ((strongCone_greenLLE_iff hSC1).mp hL.1)
    ((strongCone_greenLLE_iff hSC1).mp hL.2)

end ConverseCharacterization

/-- **Preenu–Rajan–Zeenath characterization**: a small normal category $C$ is isomorphic as a normal
category to `LeftIdealCat B` for some normal band $B$ if and only if $C$ satisfies (SC1), (SC2),
and (SC3). -/
theorem exists_normalBand_normalCatIso_leftIdealCat_iff
    (C : Type u) [SmallCategory C] [NormalCategory C] :
    (HasUniqueIso C ∧ HasUniqueRetraction C ∧ HasStrongConeAtEveryObj C) ↔
      ∃ (B : Type u) (_ : Semigroup B),
        IsNormalBand B ∧ Nonempty (NormalCatIso C (LeftIdealCat B)) := by
  constructor
  · rintro ⟨hSC1, hSC2, hSC3⟩
    exact ⟨strongConeSubsemigroup hSC1, inferInstance,
      isNormalBand_strongConeSubsemigroup hSC1 hSC2,
      ⟨strongConeLeftIdealCatNormalCatIso hSC1 hSC3⟩⟩
  · rintro ⟨B, _, hNB, ⟨e⟩⟩
    have : IsNormalBand B := hNB
    exact ⟨e.hasUniqueIso_iff.mpr IsNormalBand.hasUniqueIso_leftIdealCat,
      e.hasUniqueRetraction_iff.mpr IsNormalBand.hasUniqueRetraction_leftIdealCat,
      e.hasStrongConeAtEveryObj_iff.mpr IsNormalBand.hasStrongConeAtEveryObj_leftIdealCat⟩

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private lemma twoLevelNormalBand_cases (x : TwoLevelNormalBand) :
    x = twoLevelTop false ∨ x = twoLevelTop true ∨ ∃ l r : Bool, x = twoLevelBot l r := by
  rcases x with ⟨b, v⟩
  cases b with
  | true =>
    rcases v with ⟨_ | _⟩
    · exact Or.inl (twoLevelTop_def false).symm
    · exact Or.inr (Or.inl (twoLevelTop_def true).symm)
  | false =>
    rcases v with ⟨⟨l⟩, ⟨r⟩⟩
    exact Or.inr (Or.inr ⟨l, r, (twoLevelBot_def l r).symm⟩)

private lemma twoLevelTop_false_ne_true : twoLevelTop false ≠ twoLevelTop true := fun h ↦ by
  rw [twoLevelTop_def, twoLevelTop_def] at h
  exact Bool.false_ne_true
    (congrArg RightZeroSemigroup.val (StrongSemilattice.of_injective twoLevelBundle true h))

private lemma twoLevelTop_ne_twoLevelBot (r l r' : Bool) : twoLevelTop r ≠ twoLevelBot l r' :=
  fun h ↦ by
    rw [twoLevelTop_def, twoLevelBot_def] at h
    exact Bool.false_ne_true.symm (congrArg StrongSemilattice.idx h)

/-- `LeftIdealCat TwoLevelNormalBand` is a nontrivial normal category satisfying (SC1)–(SC3). -/
theorem leftIdealCat_twoLevelNormalBand_sc_witnesses :
    Nontrivial (LeftIdealCat TwoLevelNormalBand) ∧
      HasUniqueIso (LeftIdealCat TwoLevelNormalBand) ∧
      HasUniqueRetraction (LeftIdealCat TwoLevelNormalBand) ∧
      HasStrongConeAtEveryObj (LeftIdealCat TwoLevelNormalBand) := by
  have hr₀ := IsNormalBand.isIdempotentElem (twoLevelTop false)
  have hr₁ := IsNormalBand.isIdempotentElem (twoLevelTop true)
  refine ⟨⟨⟨LeftIdealCat.mkObj hr₀, LeftIdealCat.mkObj hr₁, fun hEq ↦ ?_⟩⟩,
    IsNormalBand.hasUniqueIso_leftIdealCat,
    IsNormalBand.hasUniqueRetraction_leftIdealCat,
    IsNormalBand.hasStrongConeAtEveryObj_leftIdealCat⟩
  have hmul : twoLevelTop false * twoLevelTop true = twoLevelTop false :=
    (IsNormalBand.isBand.greenL_iff.mp ((LeftIdealCat.mkObj_eq_mkObj_iff hr₀ hr₁).mp hEq)).1
  rw [twoLevelTop_mul_twoLevelTop] at hmul
  exact twoLevelTop_false_ne_true hmul.symm

/-- On `LeftIdealCat TwoLevelNormalBand`, there exists a cone that is neither idempotent nor
strong, showing that `strongConeSubsemigroup` is a proper subsemigroup of `Cone`. -/
theorem exists_not_isStrongCone_twoLevelNormalBand :
    ∃ γ : Cone (LeftIdealCat TwoLevelNormalBand),
      ¬ IsIdempotentElem γ ∧ ¬ IsStrongCone γ := by
  classical
  let r₀ := twoLevelTop false; let r₁ := twoLevelTop true; let b₀ := twoLevelBot false false
  have hr₀ : IsIdempotentElem r₀ := IsNormalBand.isIdempotentElem r₀
  have hr₁ : IsIdempotentElem r₁ := IsNormalBand.isIdempotentElem r₁
  let A₀ : LeftIdealCat TwoLevelNormalBand := LeftIdealCat.mkObj hr₀
  let A₁ : LeftIdealCat TwoLevelNormalBand := LeftIdealCat.mkObj hr₁
  let u : LeftIdealCat TwoLevelNormalBand → TwoLevelNormalBand :=
    fun I ↦ if r₀ ∈ I.carrier then b₀ else r₀
  have hu_mul : ∀ I : LeftIdealCat TwoLevelNormalBand, u I * r₀ = u I := fun I ↦ by
    by_cases h : r₀ ∈ I.carrier
    · simp only [u, h, ↓reduceIte, b₀, r₀, twoLevelBot_mul_twoLevelTop]
    · simp only [u, h, ↓reduceIte, r₀, twoLevelTop_mul_twoLevelTop]
  let γ : Cone (LeftIdealCat TwoLevelNormalBand) :=
    { vertex := A₀
      app := fun I ↦
        { toFun := fun x ↦ ⟨x.val * u I, mem_leftPrincipalIdeal_iff.mpr <|
            IsNormalBand.isBand.greenLLE_iff.mpr (by rw [mul_assoc, hu_mul])⟩
          exists_mul_right' := ⟨u I, fun _ ↦ rfl⟩ }
      naturality' := fun {I J} hIJ ↦ LeftIdealCat.Hom.ext_val fun x ↦ by
        change x.val * u J = x.val * u I
        by_cases hI : r₀ ∈ I.carrier
        · simp only [u, hI, hIJ hI, ↓reduceIte]
        · by_cases hJ : r₀ ∈ J.carrier
          · simp only [u, hI, hJ, ↓reduceIte]
            rcases twoLevelNormalBand_cases x.val with hx | hx | ⟨l, r, hx⟩
            · exact False.elim (hI
                (by change twoLevelTop false ∈ I.carrier; rw [← hx]; exact x.property))
            · have hr₁J : r₁ ∈ J.carrier :=
                hIJ (by change twoLevelTop true ∈ I.carrier; rw [← hx]; exact x.property)
              have hm₀ : r₀ * J.gen = r₀ := J.mul_gen_eq ⟨r₀, hJ⟩
              have hm₁ : r₁ * J.gen = r₁ := J.mul_gen_eq ⟨r₁, hr₁J⟩
              rcases twoLevelNormalBand_cases J.gen with hg | hg | ⟨l, r, hg⟩
              · rw [hg] at hm₁; simp only [r₁, twoLevelTop_mul_twoLevelTop] at hm₁
                exact False.elim (twoLevelTop_false_ne_true hm₁)
              · rw [hg] at hm₀; simp only [r₀, twoLevelTop_mul_twoLevelTop] at hm₀
                exact False.elim (twoLevelTop_false_ne_true hm₀.symm)
              · rw [hg] at hm₀; simp only [r₀, twoLevelTop_mul_twoLevelBot] at hm₀
                exact False.elim (twoLevelTop_ne_twoLevelBot false false r hm₀.symm)
            · rw [hx]; rfl
          · simp only [u, hI, hJ, ↓reduceIte]
      exists_isIso' := by
        refine ⟨A₁, ?_⟩
        have hr₀A₁ : r₀ ∉ A₁.carrier := fun hmem ↦ by
          have hL : r₀ * r₁ = r₀ :=
            IsNormalBand.isBand.greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hmem)
          simp only [r₀, r₁, twoLevelTop_mul_twoLevelTop] at hL
          exact twoLevelTop_false_ne_true hL.symm
        have hIsoR := IsNormalBand.isIso_rMor_mul_of_iso hr₁ hr₀
          ((IsNormalBand.nonempty_iso_mkObj_iff_greenJ hr₁ hr₀).mpr
            (IsNormalBand.greenJ_iff.mpr ⟨rfl, rfl⟩))
        have hEq : ({ toFun := fun x : A₁.carrier ↦
                        ⟨x.val * u A₁, mem_leftPrincipalIdeal_iff.mpr <|
                          IsNormalBand.isBand.greenLLE_iff.mpr (by rw [mul_assoc, hu_mul])⟩
                      exists_mul_right' := ⟨u A₁, fun _ ↦ rfl⟩ } : A₁ ⟶ A₀) =
            LeftIdealCat.rMor hr₁ hr₀ (r₁ * r₀)
              (by rw [← mul_assoc, IsNormalBand.mul_self, mul_assoc, IsNormalBand.mul_self]) :=
          LeftIdealCat.Hom.ext_val fun x ↦ by
            simp only [u, hr₀A₁, ↓reduceIte, LeftIdealCat.rMor_toFun_coe, r₁, r₀,
              twoLevelTop_mul_twoLevelTop]
        rw [hEq]; exact hIsoR }
  have hnotIdem : ¬ IsIdempotentElem γ := fun hid ↦ by
    have hr₀A₀ : r₀ ∈ A₀.carrier := mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl r₀)
    have hval := congrArg Subtype.val
      (congrFun (congrArg LeftIdealCat.Hom.toFun (isIdempotentElem_cone_iff.mp hid)) ⟨r₀, hr₀A₀⟩)
    simp only [γ, u, hr₀A₀, ↓reduceIte, LeftIdealCat.id_toFun, r₀, b₀,
      twoLevelTop_mul_twoLevelBot] at hval
    exact twoLevelTop_ne_twoLevelBot false false false hval.symm
  exact ⟨γ, hnotIdem, fun hs ↦
    hnotIdem (isIdempotentElem_of_isStrongCone IsNormalBand.hasUniqueIso_leftIdealCat hs)⟩

/-- Negative witness: `NonemptySubCat (Fin 3)` fails (SC1) (`Semigroup.HasUniqueIso`) via the
transposition swapping `0` and `1` on `{0, 1}`. -/
theorem not_hasUniqueIso_nonemptySubCat_fin_three :
    ¬ HasUniqueIso (NonemptySubCat (Fin 3)) := by
  intro hSC1
  let a : NonemptySubCat (Fin 3) := ⟨{0, 1}, ⟨0, Or.inl rfl⟩⟩
  let τ : a ⟶ a := InducedCategory.homMk (TypeCat.ofHom fun x ↦
    if x.val = 0 then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩)
  have hττ : τ ≫ τ = 𝟙 a := by
    ext ⟨i, hi⟩; fin_cases i
    · simp [τ]
    · simp [τ]
    · exact False.elim (by simp [a] at hi)
  have hEq : τ = 𝟙 a := hSC1 τ (𝟙 a) ⟨⟨τ, hττ, hττ⟩⟩ inferInstance
  have h01 := congrArg (fun f : a ⟶ a ↦ (f.hom ⟨0, Or.inl rfl⟩).val) hEq
  simp [τ] at h01

/-- Negative witness: `NonemptySubCat (Fin 3)` fails (SC2) (`Semigroup.HasUniqueRetraction`) via
two distinct retractions from `{0, 1, 2}` onto `{0, 1}`. -/
theorem not_hasUniqueRetraction_nonemptySubCat_fin_three :
    ¬ HasUniqueRetraction (NonemptySubCat (Fin 3)) := by
  intro hSC2
  let a : NonemptySubCat (Fin 3) := ⟨{0, 1}, ⟨0, Or.inl rfl⟩⟩
  let b : NonemptySubCat (Fin 3) := ⟨Set.univ, ⟨0, Set.mem_univ _⟩⟩
  have hab : subLE a b := fun _ _ ↦ Set.mem_univ _
  let q₀ : b ⟶ a := InducedCategory.homMk (TypeCat.ofHom fun x ↦
    if x.val = 1 then ⟨1, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩)
  let q₁ : b ⟶ a := InducedCategory.homMk (TypeCat.ofHom fun x ↦
    if x.val = 0 then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩)
  have hq₀ : incl hab ≫ q₀ = 𝟙 a := by
    ext ⟨i, hi⟩; fin_cases i
    · rfl
    · rfl
    · exact False.elim (by simp [a] at hi)
  have hq₁ : incl hab ≫ q₁ = 𝟙 a := by
    ext ⟨i, hi⟩; fin_cases i
    · rfl
    · rfl
    · exact False.elim (by simp [a] at hi)
  have hEq : q₀ = q₁ := hSC2 hab q₀ q₁ hq₀ hq₁
  have h2 := congrArg (fun f : b ⟶ a ↦ (f.hom ⟨2, Set.mem_univ 2⟩).val) hEq
  simp [q₀, q₁] at h2

end Witnesses

end Semigroup

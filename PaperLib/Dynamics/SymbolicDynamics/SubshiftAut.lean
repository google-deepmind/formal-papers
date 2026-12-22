module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Isomorphism Pullbacks of Subshifts and Subshift Automorphism Groups

This module develops pullback transport of finite patterns and multiplicative subshifts along
monoid isomorphisms on `SymbolicDynamics.FullShift.MulSubshift A G`, together with the automorphism
group structure on topological self-conjugacies `SymbolicDynamics.FullShift.MulSubshiftEquiv X X`
and the right-translation embedding `G →* MulSubshiftEquiv (⊤ : MulSubshift A G) ⊤`.

Because `Mathlib.Dynamics.SymbolicDynamics.Basic` defines the shift action by left translation
`mulShift g x k = x (g * k)`, right translations `x ↦ (k ↦ x (k * g))` commute with every left
shift `mulShift h` by associativity `h * (k * g) = (h * k) * g` and assemble into a covariant
group homomorphism `G →* MulSubshiftEquiv (⊤ : MulSubshift A G) ⊤` under `(e₁ * e₂) x = e₁ (e₂ x)`.

## Main declarations

* `SymbolicDynamics.FullShift.Pattern.comapEquiv`, `Pattern.comapEquiv_def`,
  `Pattern.comapEquiv_support`, `Pattern.comapEquiv_config`: pullback of finite patterns along an
  equivalence of index types.
* `SymbolicDynamics.FullShift.MulSubshift.comapMulEquiv`, `MulSubshift.comapMulEquiv_def`,
  `MulSubshift.mem_comapMulEquiv_iff`, `MulSubshift.comapMulEquiv_refl`,
  `MulSubshift.comapMulEquiv_trans`, `MulSubshift.comapMulEquiv_symm_comapMulEquiv`,
  `MulSubshift.comapMulEquiv_top`, `MulSubshift.comapMulEquiv_bot`,
  `MulSubshift.comapMulEquiv_nonempty_iff`, `MulSubshift.comapMulEquiv_ofForbidden`,
  `MulSubshift.comapMulEquiv_isOfFiniteType_iff`: contravariant pullback of subshifts along
  multiplicative isomorphisms, forbidden-pattern commutation, and finite-type invariance.
* `SymbolicDynamics.FullShift.MulSubshiftEquiv.instGroup`, `MulSubshiftEquiv.one_def`,
  `MulSubshiftEquiv.mul_def`, `MulSubshiftEquiv.inv_def`, `MulSubshiftEquiv.instFinite`: group
  structure on `MulSubshiftEquiv X X` and finiteness of `MulSubshiftEquiv X Y` over finite
  alphabets and finite monoids.
* `SymbolicDynamics.FullShift.rightMulAut`, `rightMulAut_def`, `coe_rightMulAut_apply`,
  `rightMulAut_injective`: right-translation homomorphism into `MulSubshiftEquiv ⊤ ⊤` and its
  injectivity over nontrivial alphabets.
* `SymbolicDynamics.FullShift.constBoolSubshift`, `constBoolSubshift_def`,
  `mem_constBoolSubshift_iff`, `witness_nontrivial_comapMulEquiv_multiplicative_int`,
  `witness_nontrivial_rightMulAut_zmod2`: constant binary subshift and non-vacuity witnesses.

## References

* Jacob Raymond, *Shifts of Finite Type on Locally Finite Groups*, arXiv:2304.07582 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Set

namespace SymbolicDynamics.FullShift

/-! ### 1. Isomorphism pullback of finite patterns and multiplicative subshifts -/

section ComapMulEquiv

/-- Pullback of a finite pattern `p : Pattern A G₂` along an equivalence `e : G₁ ≃ G₂`. -/
def Pattern.comapEquiv {A G₁ G₂ : Type*} [Inhabited A] (e : G₁ ≃ G₂) (p : Pattern A G₂) :
    Pattern A G₁ where
  config g₁ := p.config (e g₁)
  support := p.support.map e.symm.toEmbedding
  condition g₁ hg₁ :=
    p.condition (e g₁) fun hmem ↦ hg₁ (Finset.mem_map.mpr ⟨e g₁, hmem, e.symm_apply_apply g₁⟩)

/-- Definitional expansion of `Pattern.comapEquiv`. -/
theorem Pattern.comapEquiv_def {A G₁ G₂ : Type*} [Inhabited A] (e : G₁ ≃ G₂) (p : Pattern A G₂) :
    p.comapEquiv e = ⟨fun g₁ ↦ p.config (e g₁), p.support.map e.symm.toEmbedding,
      (p.comapEquiv e).condition⟩ := rfl

@[simp, grind =]
theorem Pattern.comapEquiv_support {A G₁ G₂ : Type*} [Inhabited A] (e : G₁ ≃ G₂)
    (p : Pattern A G₂) : (p.comapEquiv e).support = p.support.map e.symm.toEmbedding := rfl

@[simp, grind =]
theorem Pattern.comapEquiv_config {A G₁ G₂ : Type*} [Inhabited A] (e : G₁ ≃ G₂)
    (p : Pattern A G₂) (g₁ : G₁) : (p.comapEquiv e).config g₁ = p.config (e g₁) := rfl

/-- Transport of a subshift `X : MulSubshift A G₂` along a multiplicative isomorphism
`e : G₁ ≃* G₂`. -/
def MulSubshift.comapMulEquiv {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁] [Monoid G₂]
    (X : MulSubshift A G₂) (e : G₁ ≃* G₂) : MulSubshift A G₁ where
  carrier := {x : G₁ → A | (fun g₂ ↦ x (e.symm g₂)) ∈ X}
  isClosed := X.isClosed.preimage (continuous_pi fun g₂ ↦ continuous_apply (e.symm g₂))
  mapsTo g₁ x hx := by
    have hshift : (fun g₂ ↦ mulShift g₁ x (e.symm g₂)) =
        mulShift (e g₁) (fun g₂ ↦ x (e.symm g₂)) :=
      funext fun g₂ ↦ by simp only [mulShift_apply, map_mul, MulEquiv.symm_apply_apply]
    rw [mem_ofPred_eq, hshift]
    exact X.mapsTo (e g₁) hx

/-- Definitional expansion of `MulSubshift.comapMulEquiv`. -/
theorem MulSubshift.comapMulEquiv_def {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] (X : MulSubshift A G₂) (e : G₁ ≃* G₂) :
    (X.comapMulEquiv e : Set (G₁ → A)) = {x : G₁ → A | (fun g₂ ↦ x (e.symm g₂)) ∈ X} := rfl

@[simp, grind =]
theorem MulSubshift.mem_comapMulEquiv_iff {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] {X : MulSubshift A G₂} {e : G₁ ≃* G₂} {x : G₁ → A} :
    x ∈ X.comapMulEquiv e ↔ (fun g₂ ↦ x (e.symm g₂)) ∈ X := Iff.rfl

/-- Pullback along the identity isomorphism `MulEquiv.refl G` fixes every subshift. -/
@[simp]
theorem MulSubshift.comapMulEquiv_refl {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) : X.comapMulEquiv (MulEquiv.refl G) = X := by ext x; simp

/-- Contravariant functoriality of `MulSubshift.comapMulEquiv` under composition of multiplicative
isomorphisms. -/
theorem MulSubshift.comapMulEquiv_trans {A G₁ G₂ G₃ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] [Monoid G₃] (X : MulSubshift A G₃) (e₁₂ : G₁ ≃* G₂) (e₂₃ : G₂ ≃* G₃) :
    X.comapMulEquiv (e₁₂.trans e₂₃) = (X.comapMulEquiv e₂₃).comapMulEquiv e₁₂ := by ext x; simp

@[simp]
theorem MulSubshift.comapMulEquiv_symm_comapMulEquiv {A G₁ G₂ : Type*} [TopologicalSpace A]
    [Monoid G₁] [Monoid G₂] (X : MulSubshift A G₂) (e : G₁ ≃* G₂) :
    (X.comapMulEquiv e).comapMulEquiv e.symm = X := by ext y; simp

/-- Pullback of the full shift `⊤` along any multiplicative isomorphism is `⊤`. -/
@[simp]
theorem MulSubshift.comapMulEquiv_top {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] (e : G₁ ≃* G₂) : (⊤ : MulSubshift A G₂).comapMulEquiv e = ⊤ := by ext x; simp

/-- Pullback of the empty subshift `⊥` along any multiplicative isomorphism is `⊥`. -/
@[simp]
theorem MulSubshift.comapMulEquiv_bot {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] (e : G₁ ≃* G₂) : (⊥ : MulSubshift A G₂).comapMulEquiv e = ⊥ := by ext x; simp

/-- `X.comapMulEquiv e` is nonempty if and only if `X` is nonempty. -/
theorem MulSubshift.comapMulEquiv_nonempty_iff {A G₁ G₂ : Type*} [TopologicalSpace A] [Monoid G₁]
    [Monoid G₂] {X : MulSubshift A G₂} (e : G₁ ≃* G₂) :
    (X.comapMulEquiv e : Set (G₁ → A)).Nonempty ↔ (X : Set (G₂ → A)).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨fun g₂ ↦ x (e.symm g₂), hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨fun g₁ ↦ y (e g₁), by simpa using hy⟩⟩

/-- `comapMulEquiv` commutes with `MulSubshift.ofForbidden` via `Pattern.comapEquiv`. -/
theorem MulSubshift.comapMulEquiv_ofForbidden {A G₁ G₂ : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] [Monoid G₁] [IsLeftCancelMul G₁] [Monoid G₂]
    [IsLeftCancelMul G₂] (e : G₁ ≃* G₂) (F : Set (Pattern A G₂)) :
    (MulSubshift.ofForbidden F).comapMulEquiv e =
      MulSubshift.ofForbidden (Pattern.comapEquiv e.toEquiv '' F) := by
  ext x
  simp only [mem_comapMulEquiv_iff, mem_ofForbidden_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ ↦ ?_
  refine ⟨fun h g₁ hoc ↦ h (e g₁) fun h₂ hh₂ ↦ ?_, fun h g₂ hoc ↦ h (e.symm g₂) fun h₁ hh₁ ↦ ?_⟩
  · have h1 := hoc (e.symm h₂) (Finset.mem_map.mpr ⟨h₂, hh₂, rfl⟩)
    change x (g₁ * e.symm h₂) = p.config (e (e.symm h₂)) at h1
    rw [e.apply_symm_apply] at h1
    change x (e.symm (e g₁ * h₂)) = p.config h₂
    rwa [map_mul, e.symm_apply_apply]
  · rcases Finset.mem_map.mp hh₁ with ⟨h₂, hh₂, rfl⟩
    have h2 := hoc h₂ hh₂
    change x (e.symm g₂ * e.symm h₂) = p.config (e (e.symm h₂))
    rw [e.apply_symm_apply, ← map_mul]
    exact h2

private theorem comapMulEquiv_isOfFiniteType {A G₁ G₂ : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] [Monoid G₁] [IsLeftCancelMul G₁] [Monoid G₂]
    [IsLeftCancelMul G₂] {X : MulSubshift A G₂} (e : G₁ ≃* G₂) (hX : X.IsOfFiniteType) :
    (X.comapMulEquiv e).IsOfFiniteType := by
  classical
  rcases hX with ⟨F, rfl⟩
  refine ⟨F.image (Pattern.comapEquiv e.toEquiv), ?_⟩
  rw [MulSubshift.comapMulEquiv_ofForbidden, Finset.coe_image]

/-- Multiplicative isomorphism transport preserves `MulSubshift.IsOfFiniteType` in both
directions. -/
theorem MulSubshift.comapMulEquiv_isOfFiniteType_iff {A G₁ G₂ : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] [Monoid G₁] [IsLeftCancelMul G₁] [Monoid G₂]
    [IsLeftCancelMul G₂] {X : MulSubshift A G₂} (e : G₁ ≃* G₂) :
    (X.comapMulEquiv e).IsOfFiniteType ↔ X.IsOfFiniteType :=
  ⟨fun h ↦ X.comapMulEquiv_symm_comapMulEquiv e ▸ comapMulEquiv_isOfFiniteType e.symm h,
    comapMulEquiv_isOfFiniteType e⟩

end ComapMulEquiv

/-! ### 2. Subshift automorphism groups `MulSubshiftEquiv X X` and right translations -/

namespace MulSubshiftEquiv

variable {A B G : Type*} [TopologicalSpace A] [Monoid G]

/-- The **automorphism group** of a multiplicative subshift `X : MulSubshift A G`, with identity
`refl X`, composition `(e₁ * e₂) x = e₁ (e₂ x)` (`e₂.trans e₁`), and inverse `e.symm`. -/
instance instGroup (X : MulSubshift A G) : Group (MulSubshiftEquiv X X) where
  one := refl X
  mul e₁ e₂ := e₂.trans e₁
  inv := symm
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext fun x ↦ e.symm_apply_apply x

/-- Definitional expansion of `1 : MulSubshiftEquiv X X`. -/
theorem one_def (X : MulSubshift A G) : (1 : MulSubshiftEquiv X X) = refl X := rfl

/-- Definitional expansion of multiplication in `MulSubshiftEquiv X X`. -/
theorem mul_def {X : MulSubshift A G} (e₁ e₂ : MulSubshiftEquiv X X) :
    e₁ * e₂ = e₂.trans e₁ := rfl

/-- Definitional expansion of inversion in `MulSubshiftEquiv X X`. -/
theorem inv_def {X : MulSubshift A G} (e : MulSubshiftEquiv X X) : e⁻¹ = e.symm := rfl

@[simp]
theorem one_apply {X : MulSubshift A G} (x : X) : (1 : MulSubshiftEquiv X X) x = x := rfl

@[simp]
theorem mul_apply {X : MulSubshift A G} (e₁ e₂ : MulSubshiftEquiv X X) (x : X) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp]
theorem inv_apply {X : MulSubshift A G} (e : MulSubshiftEquiv X X) (x : X) :
    e⁻¹ x = e.symm x := rfl

/-- Over finite alphabets and a finite monoid `G`, there are only finitely many topological
conjugacies `MulSubshiftEquiv X Y` (and in particular `MulSubshiftEquiv X X` is finite). -/
instance instFinite [TopologicalSpace B] [Finite A] [Finite B] [Finite G]
    (X : MulSubshift A G) (Y : MulSubshift B G) : Finite (MulSubshiftEquiv X Y) :=
  Finite.of_injective (DFunLike.coe : MulSubshiftEquiv X Y → (X → Y)) DFunLike.coe_injective

end MulSubshiftEquiv

section RightMulAut

/-- Right-translation automorphism homomorphism `G →* MulSubshiftEquiv (⊤ : MulSubshift A G) ⊤`,
sending `g : G` to the shift-commuting homeomorphism `x ↦ (k ↦ x (k * g))`. -/
def rightMulAut (A : Type*) [TopologicalSpace A] {G : Type*} [Group G] :
    G →* MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G) where
  toFun g :=
    MulSubshiftEquiv.ofEquiv
      { toFun := fun x ↦ ⟨fun k ↦ x.val (k * g), trivial⟩
        invFun := fun x ↦ ⟨fun k ↦ x.val (k * g⁻¹), trivial⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun k ↦ by simp
        right_inv := fun x ↦ Subtype.ext <| funext fun k ↦ by simp }
      (Continuous.subtype_mk (continuous_pi fun k ↦ (continuous_apply (k * g)).comp
        (continuous_subtypeVal : Continuous (Subtype.val : (⊤ : MulSubshift A G) → G → A))) _)
      (Continuous.subtype_mk (continuous_pi fun k ↦ (continuous_apply (k * g⁻¹)).comp
        (continuous_subtypeVal : Continuous (Subtype.val : (⊤ : MulSubshift A G) → G → A))) _)
      (fun h x ↦ Subtype.ext <| funext fun k ↦ by
        simp only [MulSubshift.coe_restrictShift, mulShift_apply, Equiv.coe_fn_mk, mul_assoc])
  map_one' := MulSubshiftEquiv.ext fun x ↦ Subtype.ext <| funext fun k ↦ by
    simp [MulSubshiftEquiv.ofEquiv_apply]
  map_mul' g₁ g₂ := MulSubshiftEquiv.ext fun x ↦ Subtype.ext <| funext fun k ↦ by
    simp [MulSubshiftEquiv.ofEquiv_apply, mul_assoc]

/-- Definitional expansion of `rightMulAut A g`. -/
theorem rightMulAut_def {A G : Type*} [TopologicalSpace A] [Group G] (g : G)
    (x : (⊤ : MulSubshift A G)) : (rightMulAut A g x : G → A) = fun k ↦ x.val (k * g) := rfl

@[simp, grind =]
theorem coe_rightMulAut_apply {A G : Type*} [TopologicalSpace A] [Group G] (g : G)
    (x : (⊤ : MulSubshift A G)) (k : G) : (rightMulAut A g x : G → A) k = x.val (k * g) := rfl

/-- Over any nontrivial alphabet `A`, the right-translation homomorphism `rightMulAut A` is
injective, embedding `G` into `MulSubshiftEquiv (⊤ : MulSubshift A G) ⊤`. -/
theorem rightMulAut_injective {A G : Type*} [TopologicalSpace A] [Nontrivial A] [Group G] :
    Injective (rightMulAut A (G := G)) := fun g₁ g₂ heq ↦ by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let x : (⊤ : MulSubshift A G) := ⟨fun k ↦ if k = g₁ then a else b, trivial⟩
  have h1 := congrArg (fun e : MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G) ↦
    (e x : G → A) 1) heq
  simp only [coe_rightMulAut_apply, one_mul, x, ↓reduceIte] at h1
  by_contra hne
  exact hab (h1.trans (ite_eq_right (Ne.symm hne)))

end RightMulAut

/-! ### 3. Two-point constant subshift and concrete non-vacuity witnesses -/

section Witnesses

/-- The two-point constant subshift on `K → Bool`, consisting of the all-`false` and all-`true`
configurations. -/
def constBoolSubshift (K : Type*) [Monoid K] : MulSubshift Bool K where
  carrier := {y : K → Bool | ∀ k₁ k₂ : K, y k₁ = y k₂}
  isClosed := by
    have heq : {y : K → Bool | ∀ k₁ k₂ : K, y k₁ = y k₂} =
        ⋂ (k₁ : K) (k₂ : K), {y : K → Bool | y k₁ = y k₂} := by
      ext y; simp only [mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦
      isClosed_eq (continuous_apply k₁) (continuous_apply k₂)
  mapsTo g y hy k₁ k₂ := hy (g * k₁) (g * k₂)

/-- Definitional expansion of `constBoolSubshift`. -/
theorem constBoolSubshift_def (K : Type*) [Monoid K] :
    (constBoolSubshift K : Set (K → Bool)) = {y : K → Bool | ∀ k₁ k₂ : K, y k₁ = y k₂} := rfl

@[simp, grind =]
theorem mem_constBoolSubshift_iff {K : Type*} [Monoid K] {y : K → Bool} :
    y ∈ constBoolSubshift K ↔ ∀ k₁ k₂ : K, y k₁ = y k₂ := Iff.rfl

/-- Concrete nontrivial witness for `MulSubshift.comapMulEquiv`: under the inversion automorphism
`MulEquiv.inv (Multiplicative ℤ)`, the proper nonempty SFT forbidding `true` followed by `false`
along the generator `ofAdd 1` pulls back to a distinct proper nonempty SFT. -/
theorem witness_nontrivial_comapMulEquiv_multiplicative_int :
    ∃ (e : Multiplicative ℤ ≃* Multiplicative ℤ) (X : MulSubshift Bool (Multiplicative ℤ)),
      e ≠ MulEquiv.refl (Multiplicative ℤ) ∧ ⊥ < X ∧ X < ⊤ ∧
        X.IsOfFiniteType ∧ (X.comapMulEquiv e).IsOfFiniteType ∧ X.comapMulEquiv e ≠ X := by
  classical
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let W : Finset (Multiplicative ℤ) := {1, g₁}
  let p : Pattern Bool (Multiplicative ℤ) := Pattern.fromConfig (fun g ↦ decide (g = 1)) W
  let X : MulSubshift Bool (Multiplicative ℤ) := MulSubshift.ofForbidden (↑({p} : Finset _))
  let e : Multiplicative ℤ ≃* Multiplicative ℤ := MulEquiv.inv (Multiplicative ℤ)
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ by simpa [g₁] using congrArg Multiplicative.toAdd h
  have h1W : (1 : Multiplicative ℤ) ∈ W := by simp [W]
  have hg₁W : g₁ ∈ W := by simp [W]
  have he_ne : e ≠ MulEquiv.refl (Multiplicative ℤ) := fun h ↦ by
    have := congrArg (fun f : Multiplicative ℤ ≃* Multiplicative ℤ ↦ Multiplicative.toAdd (f g₁)) h
    simp [e, g₁] at this
  have hbot : ⊥ < X := by
    refine bot_lt_iff_ne_bot.mpr <| MulSubshift.coe_nonempty.mp ⟨fun _ ↦ false, ?_⟩
    rw [SetLike.mem_coe, MulSubshift.mem_ofForbidden_iff]
    rintro q hq _ hoc
    rw [Finset.mem_coe, Finset.mem_singleton] at hq; subst hq
    have h0 := hoc 1 (by simpa [p] using h1W)
    rw [Pattern.fromConfig_config_of_mem _ W h1W] at h0; simp at h0
  have htop : X < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun heq ↦ ?_
    let δ : Multiplicative ℤ → Bool := fun g ↦ decide (g = 1)
    exact MulSubshift.mem_ofForbidden_iff.mp (heq ▸ MulSubshift.mem_top δ) p (by simp) 1
      (Pattern.mulOccursInAt_one_fromConfig δ W)
  have hXsft : X.IsOfFiniteType := ⟨{p}, rfl⟩
  have hne : X.comapMulEquiv e ≠ X := fun heq ↦ by
    let x₀ : Multiplicative ℤ → Bool := fun g ↦ decide (0 ≤ Multiplicative.toAdd g)
    have hx₀ : x₀ ∈ X := by
      rw [MulSubshift.mem_ofForbidden_iff]
      rintro q hq g hoc
      rw [Finset.mem_coe, Finset.mem_singleton] at hq; subst hq
      have ha := hoc 1 (by simpa [p] using h1W)
      have hb := hoc g₁ (by simpa [p] using hg₁W)
      rw [mul_one, Pattern.fromConfig_config_of_mem _ W h1W, decide_eq_true rfl] at ha
      rw [Pattern.fromConfig_config_of_mem _ W hg₁W, decide_eq_false hg₁_ne] at hb
      simp only [x₀, toAdd_mul, g₁, toAdd_ofAdd,
        decide_eq_true_eq, decide_eq_false_iff_not] at ha hb
      omega
    have hx₀_inv : x₀ ∈ X.comapMulEquiv e := heq.symm ▸ hx₀
    have hmem : (fun g ↦ x₀ (e.symm g)) ∈ X := hx₀_inv
    refine MulSubshift.mem_ofForbidden_iff.mp hmem p (by simp) 1 fun u hu ↦ ?_
    rw [Pattern.fromConfig_support] at hu
    rw [one_mul, Pattern.fromConfig_config_of_mem _ W hu]
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp [e, x₀]
    · rw [Finset.mem_singleton.mp hu']; simp [e, x₀, g₁]
  exact ⟨e, X, he_ne, hbot, htop, hXsft, (X.comapMulEquiv_isOfFiniteType_iff e).mpr hXsft, hne⟩

/-- Concrete nontrivial automorphism witness on `Bool` and `Multiplicative (ZMod 2)`: right
translation by the generator of `Multiplicative (ZMod 2)` has exact order `2` in
`MulSubshiftEquiv (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))) ⊤`. -/
theorem witness_nontrivial_rightMulAut_zmod2 :
    ∃ e : MulSubshiftEquiv (⊤ : MulSubshift Bool (Multiplicative (ZMod 2)))
        (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))),
      e ≠ 1 ∧ e * e = 1 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨rightMulAut Bool g, fun h ↦ ?_, ?_⟩
  · have hg : g = 1 := rightMulAut_injective (h.trans (map_one _).symm)
    have h10 : (1 : ZMod 2) = 0 := by simpa [g] using congrArg Multiplicative.toAdd hg
    exact absurd h10 (by decide)
  · rw [← map_mul]
    have hgg : g * g = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_one]
      decide
    rw [hgg, map_one]

end Witnesses

end SymbolicDynamics.FullShift

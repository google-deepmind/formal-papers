module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Profinite.FreeProduct
public import PaperLib.GroupTheory.Pushout.RootSplitting
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import PaperLib.GroupTheory.FreeGroup.SchreierRank
import PaperLib.Meta.Megatheorem
import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
import TauCeti.GroupTheory.FreeGroup.Nielsen.Generators
import TauCeti.GroupTheory.FreeGroup.Nielsen.RankOne
import TauCeti.GroupTheory.FreeGroup.Nielsen.Reduction
import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem
import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple
import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples

/-!
# Free-Factor Measures, Profinite Free Products, and Word Profinite Rigidity

Foundational definitions, base theorems, and negative sharpness witnesses for word measures on
finite groups, uniform subgroup measures, and free profinite factors, together with an
unconditional proof of the Ribes--Zalesskii conjugate intersection theorem (Ribes--Zalesskii,
2010, Theorem 9.1.12) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and three published literature pillars (Parzanchevski--Puder 2015, Hanany--Meiri--Puder 2020, and
Wilton 2021).

## Main definitions

* `PaperLib.FreeGroup.SameWordMeasures`: equality of homomorphism fiber cardinalities on all
  finite groups for words in a finitely generated free group.
* `PaperLib.FreeGroup.IsWordProfinitelyRigid`, `PaperLib.FreeGroup.IsFreeWordProfinitelyRigid`:
  word profinite rigidity in coordinate and intrinsic finitely generated free groups.
* `PaperLib.Subgroup.SameSubgroupMeasures`, `PaperLib.Subgroup.HasUniformSubgroupMeasure`:
  equality and uniformity of restriction fiber cardinalities for subgroups over finite groups.
* `PaperLib.ProfiniteGrp.closedSubgroupIncl`, `PaperLib.ProfiniteGrp.IsFreeProfiniteFactor`:
  canonical closed subgroup inclusions and free profinite factors in `ProfiniteGrp`.

## Main results

* `PaperLib.FreeGroup.isWordProfinitelyRigid_one`,
  `PaperLib.FreeGroup.isWordProfinitelyRigid_of_pow`: profinite rigidity of `1` and of all words
  in rank one, alongside separating negative witnesses `not_sameWordMeasures_pow_two_of` and
  `not_sameWordMeasures_pow_two_one`.
* `PaperLib.Group.IsFreeFactor.hasUniformSubgroupMeasure`,
  `PaperLib.FreeGroup.hasUniformSubgroupMeasure_zpowers_of_zero`,
  `PaperLib.FreeGroup.not_hasUniformSubgroupMeasure_zpowers_sq`: every free factor has uniform
  subgroup measure, with positive and negative cyclic subgroup witnesses in `FreeGroup (Fin 2)`.
* `PaperLib.ProfiniteGrp.ribesZalesskii_inf_conj_freeProduct_eq_bot`,
  `PaperLib.ProfiniteGrp.IsBinaryFreeProCProduct.conj_inf_eq_bot_and_mem`: Ribes--Zalesskii
  conjugate intersection theorem and binary malnormality in free profinite products.
* `PaperLib.FreeGroup.parzanchevskiPuder_isFreeFactor_of_uniform_measure`,
  `PaperLib.FreeGroup.hananyMeiriPuder_commutatorPow_wordProfinitelyRigid`,
  `PaperLib.FreeGroup.wilton_orientableSurfaceWord_wordProfinitelyRigid`: published literature
  pillars.

## References

* O. Parzanchevski and D. Puder, "Measure preserving words are primitive",
  *J. Amer. Math. Soc.* 28(1) (2015), 63--97, Theorem 1.8, doi:10.1090/S0894-0347-2014-00796-7.
* L. Hanany, C. Meiri, and D. Puder, "Some orbits of free words that are determined by measures
  on finite groups", *J. Algebra* 555 (2020), 305--324, Theorem 1.4,
  doi:10.1016/j.jalgebra.2020.03.013.
* H. Wilton, "On the profinite rigidity of surface groups and surface words",
  *C. R. Math. Acad. Sci. Paris* 359(2) (2021), 119--122, Theorem A, doi:10.5802/crmath.121.
* L. Ribes and P. Zalesskii, *Profinite Groups* (2010), 2nd ed., Springer-Verlag, Berlin,
  Theorem 9.1.12, doi:10.1007/978-3-642-01642-4, ISBN 978-3-642-01641-7.
* W. N. Herfort and L. Ribes, "Torsion elements and centralizers in free products of profinite
  groups", *J. Reine Angew. Math.* 358 (1985), 155--161, doi:10.1515/crll.1985.358.155.
* J. S. Wilson, *Profinite Groups* (1998), Clarendon Press, Oxford,
  doi:10.1093/oso/9780198500827.001.0001, ISBN 0-19-850082-3.
* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).

## Tags

free group, word measure, profinite rigidity, free factor, profinite free product, Ribes-Zalesskii
-/

public section

universe u v

/-! ### 1. Word Measures and Word Profinite Rigidity -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup (commutatorWord evalWord evalWord_def isSeparable_of_fg lift of)

/-- Two words `u, w` in a finitely generated free group `FreeGroup α` induce the same word
measures if, for every finite group `G` and every `g : G`, the number of homomorphisms sending
`u` to `g` equals the number of homomorphisms sending `w` to `g`. -/
def SameWordMeasures {α : Type*} [Finite α] (u w : FreeGroup α) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : G),
    let : Finite (FreeGroup α →* G) := Finite.of_equiv (α → G) lift
    let : Fintype { φ : FreeGroup α →* G // φ u = g } := Fintype.ofFinite _
    let : Fintype { φ : FreeGroup α →* G // φ w = g } := Fintype.ofFinite _
    Fintype.card { φ : FreeGroup α →* G // φ u = g } =
      Fintype.card { φ : FreeGroup α →* G // φ w = g }

theorem sameWordMeasures_iff {α : Type*} [Finite α] (u w : FreeGroup α) :
    SameWordMeasures u w ↔
      ∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card { φ : FreeGroup α →* G // φ u = g } =
          Nat.card { φ : FreeGroup α →* G // φ w = g } := by
  constructor <;> intro h G _ _ g <;>
    (have hcard := h G g
     let : Finite (FreeGroup α →* G) := Finite.of_equiv (α → G) lift
     let : Fintype { φ : FreeGroup α →* G // φ u = g } := Fintype.ofFinite _
     let : Fintype { φ : FreeGroup α →* G // φ w = g } := Fintype.ofFinite _
     simpa only [Nat.card_eq_fintype_card] using hcard)

@[refl]
theorem SameWordMeasures.refl {α : Type*} [Finite α] (w : FreeGroup α) :
    SameWordMeasures w w :=
  fun _ _ _ _ ↦ rfl

@[symm]
theorem SameWordMeasures.symm {α : Type*} [Finite α] {u w : FreeGroup α}
    (h : SameWordMeasures u w) : SameWordMeasures w u :=
  fun G _ _ g ↦ (h G g).symm

theorem SameWordMeasures.trans {α : Type*} [Finite α] {u v w : FreeGroup α}
    (h₁ : SameWordMeasures u v) (h₂ : SameWordMeasures v w) : SameWordMeasures u w :=
  fun G _ _ g ↦ (h₁ G g).trans (h₂ G g)

/-- Reformulation of `SameWordMeasures` in terms of word evaluation `FreeGroup.evalWord` on
tuples `α → G`. -/
theorem sameWordMeasures_iff_evalWord {α : Type*} [Finite α] (u w : FreeGroup α) :
    SameWordMeasures u w ↔
      ∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card { f : α → G // evalWord u f = g } =
          Nat.card { f : α → G // evalWord w f = g } := by
  rw [sameWordMeasures_iff]
  have fiberEquiv : ∀ (G : Type) [Group G] (x : FreeGroup α) (g : G),
      { f : α → G // evalWord x f = g } ≃ { φ : FreeGroup α →* G // φ x = g } :=
    fun G _ x g ↦
      { toFun := fun f ↦ ⟨lift f.val, by simpa [evalWord_def] using f.property⟩
        invFun := fun φ ↦ ⟨fun a ↦ φ.val (of a), by
          rw [evalWord_def]
          have h : lift (fun a ↦ φ.val (of a)) = φ.val := by
            ext a
            simp
          rw [h, φ.property]⟩
        left_inv := fun f ↦ by ext a; simp
        right_inv := fun φ ↦ by ext a; simp }
  constructor
  · intro h G _ _ g
    rw [Nat.card_congr (fiberEquiv G u g), Nat.card_congr (fiberEquiv G w g)]
    exact h G g
  · intro h G _ _ g
    rw [← Nat.card_congr (fiberEquiv G u g), ← Nat.card_congr (fiberEquiv G w g)]
    exact h G g

/-- Auxiliary finite carrier in `Type` avoiding pre-existing `Mul` instances on `Fin n`. -/
private structure FinGroupCarrier (n : ℕ) where
  val : Fin n

private instance instFiniteFinGroupCarrier (n : ℕ) : Finite (FinGroupCarrier n) :=
  Finite.of_equiv (Fin n) ⟨FinGroupCarrier.mk, FinGroupCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Homomorphism fibers of a word are preserved under a group isomorphism of the target. -/
private theorem card_hom_fiber_mulEquiv {F : Type*} [Group F] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (w : F) (g : G₁) :
    Nat.card { φ : F →* G₁ // φ w = g } =
      Nat.card { ψ : F →* G₂ // ψ w = e g } :=
  Nat.card_congr
    { toFun := fun φ ↦ ⟨e.toMonoidHom.comp φ.val, by simp [φ.property]⟩
      invFun := fun ψ ↦ ⟨e.symm.toMonoidHom.comp ψ.val, by simp [ψ.property]⟩
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }

/-- Homomorphism fibers of a word are preserved under precomposition by a group isomorphism of
the domain. -/
private theorem card_hom_fiber_comp_mulEquiv {F₁ F₂ G : Type*} [Group F₁] [Group F₂] [Group G]
    (e : F₁ ≃* F₂) (x : F₁) (g : G) :
    Nat.card { φ : F₂ →* G // φ (e x) = g } =
      Nat.card { ψ : F₁ →* G // ψ x = g } :=
  Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.val.comp e.toMonoidHom, φ.property⟩
      invFun := fun ψ ↦ ⟨ψ.val.comp e.symm.toMonoidHom, by simp [ψ.property]⟩
      left_inv := fun φ ↦ by ext y; simp
      right_inv := fun ψ ↦ by ext y; simp }

/-- `SameWordMeasures` holds for finite groups in an arbitrary universe `v`. -/
theorem SameWordMeasures.card_eq_univ {α : Type*} [Finite α] {u w : FreeGroup α}
    (h : SameWordMeasures u w) (G : Type v) [Group G] [Finite G] (g : G) :
    Nat.card { φ : FreeGroup α →* G // φ u = g } =
      Nat.card { φ : FreeGroup α →* G // φ w = g } := by
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G
  let e : G ≃ FinGroupCarrier n :=
    e₀.trans ⟨FinGroupCarrier.mk, FinGroupCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Group (FinGroupCarrier n) :=
    { mul := fun a b ↦ e (e.symm a * e.symm b)
      one := e 1
      inv := fun a ↦ e (e.symm a)⁻¹
      mul_assoc := fun a b c ↦ by
        change e (e.symm (e (e.symm a * e.symm b)) * e.symm c) =
          e (e.symm a * e.symm (e (e.symm b * e.symm c)))
        simp only [Equiv.symm_apply_apply, mul_assoc]
      one_mul := fun a ↦ by
        change e (e.symm (e 1) * e.symm a) = a
        simp only [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
      mul_one := fun a ↦ by
        change e (e.symm a * e.symm (e 1)) = a
        simp only [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]
      inv_mul_cancel := fun a ↦ by
        change e (e.symm (e (e.symm a)⁻¹) * e.symm a) = e 1
        simp only [Equiv.symm_apply_apply, inv_mul_cancel] }
  let eMul : G ≃* FinGroupCarrier n :=
    { toEquiv := e
      map_mul' := fun x y ↦ by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  rw [card_hom_fiber_mulEquiv eMul u g, card_hom_fiber_mulEquiv eMul w g]
  exact (sameWordMeasures_iff u w).1 h (FinGroupCarrier n) (eMul g)

/-- Applying a group isomorphism between finitely generated free groups preserves equality of word
measures. -/
theorem sameWordMeasures_map_mulEquiv {α β : Type*} [Finite α] [Finite β]
    (e : FreeGroup α ≃* FreeGroup β) {u w : FreeGroup α} (h : SameWordMeasures u w) :
    SameWordMeasures (e u) (e w) := by
  rw [sameWordMeasures_iff] at h ⊢
  intro G _ _ g
  rw [card_hom_fiber_comp_mulEquiv e u g, card_hom_fiber_comp_mulEquiv e w g]
  exact h G g

/-- Every automorphism of `FreeGroup α` preserves word measures. -/
theorem sameWordMeasures_of_aut {α : Type*} [Finite α]
    (φ : MulAut (FreeGroup α)) (w : FreeGroup α) :
    SameWordMeasures (φ w) w := by
  rw [sameWordMeasures_iff]
  intro G _ _ g
  exact card_hom_fiber_comp_mulEquiv φ w g

/-- A word `w` in a finitely generated free group `FreeGroup α` is profinitely rigid if every word
inducing the same finite-group word measures lies in its `MulAut (FreeGroup α)`-orbit. -/
def IsWordProfinitelyRigid {α : Type*} [Finite α] (w : FreeGroup α) : Prop :=
  ∀ u : FreeGroup α, SameWordMeasures u w → ∃ φ : MulAut (FreeGroup α), φ w = u

theorem isWordProfinitelyRigid_iff {α : Type*} [Finite α] (w : FreeGroup α) :
    IsWordProfinitelyRigid w ↔
      ∀ u : FreeGroup α, SameWordMeasures u w → ∃ φ : MulAut (FreeGroup α), φ w = u := by
  rw [IsWordProfinitelyRigid]

/-- Word profinite rigidity is invariant under isomorphisms of finitely generated free groups. -/
theorem isWordProfinitelyRigid_map_mulEquiv_iff {α β : Type*} [Finite α] [Finite β]
    (e : FreeGroup α ≃* FreeGroup β) (w : FreeGroup α) :
    IsWordProfinitelyRigid (e w) ↔ IsWordProfinitelyRigid w := by
  constructor
  · intro hw u hu
    obtain ⟨φ, hφ⟩ := hw (e u) (sameWordMeasures_map_mulEquiv e hu)
    exact ⟨(e.trans φ).trans e.symm, by simp [hφ]⟩
  · intro hw u hu
    have hu' : SameWordMeasures (e.symm u) w := by
      simpa using sameWordMeasures_map_mulEquiv e.symm hu
    obtain ⟨φ, hφ⟩ := hw (e.symm u) hu'
    exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩

/-- Word profinite rigidity is invariant under `MulAut (FreeGroup α)`. -/
theorem isWordProfinitelyRigid_of_aut {α : Type*} [Finite α]
    (φ : MulAut (FreeGroup α)) {w : FreeGroup α} (hw : IsWordProfinitelyRigid w) :
    IsWordProfinitelyRigid (φ w) :=
  (isWordProfinitelyRigid_map_mulEquiv_iff φ w).2 hw

/-- Word profinite rigidity formulated intrinsically for an element of any finitely generated free
group `F`. -/
def IsFreeWordProfinitelyRigid {F : Type*} [Group F] [IsFreeGroup F] [Group.FG F] (w : F) :
    Prop :=
  @IsWordProfinitelyRigid (IsFreeGroup.Generators F) IsFreeGroup.finite_generators
    (IsFreeGroup.toFreeGroup F w)

theorem isFreeWordProfinitelyRigid_iff {F : Type*} [Group F] [IsFreeGroup F] [Group.FG F]
    (w : F) :
    IsFreeWordProfinitelyRigid w ↔
      ∀ u : F,
        (∀ (G : Type) [Group G] [Finite G] (g : G),
          Nat.card { φ : F →* G // φ u = g } = Nat.card { φ : F →* G // φ w = g }) →
        ∃ φ : MulAut F, φ w = u := by
  let : Finite (IsFreeGroup.Generators F) := IsFreeGroup.finite_generators
  let e : F ≃* FreeGroup (IsFreeGroup.Generators F) := IsFreeGroup.toFreeGroup F
  rw [IsFreeWordProfinitelyRigid, isWordProfinitelyRigid_iff]
  constructor
  · intro hw u hu
    have hu' : SameWordMeasures (e u) (e w) := (sameWordMeasures_iff (e u) (e w)).2
      (fun G _ _ g ↦ by
        rw [card_hom_fiber_comp_mulEquiv e u g, card_hom_fiber_comp_mulEquiv e w g]
        exact hu G g)
    obtain ⟨φ, hφ⟩ := hw (e u) hu'
    exact ⟨(e.trans φ).trans e.symm, by
      change e.symm (φ (e w)) = u
      rw [hφ, e.symm_apply_apply]⟩
  · intro hw u' hu'
    rw [sameWordMeasures_iff] at hu'
    have hu : ∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card { φ : F →* G // φ (e.symm u') = g } = Nat.card { φ : F →* G // φ w = g } := by
      intro G _ _ g
      rw [← card_hom_fiber_comp_mulEquiv e (e.symm u') g,
        ← card_hom_fiber_comp_mulEquiv e w g, e.apply_symm_apply]
      exact hu' G g
    obtain ⟨φ, hφ⟩ := hw (e.symm u') hu
    exact ⟨(e.symm.trans φ).trans e, by
      change e (φ (e.symm (e w))) = u'
      rw [e.symm_apply_apply, hφ, e.apply_symm_apply]⟩

/-- Intrinsic free-word profinite rigidity coincides with `IsWordProfinitelyRigid` on
`FreeGroup α` for finite `α`. -/
theorem isFreeWordProfinitelyRigid_iff_isWordProfinitelyRigid {α : Type*} [Finite α]
    (w : FreeGroup α) :
    IsFreeWordProfinitelyRigid w ↔ IsWordProfinitelyRigid w := by
  let : Finite (IsFreeGroup.Generators (FreeGroup α)) := IsFreeGroup.finite_generators
  rw [IsFreeWordProfinitelyRigid]
  exact isWordProfinitelyRigid_map_mulEquiv_iff (IsFreeGroup.toFreeGroup (FreeGroup α)) w

/-- Intrinsic free-word profinite rigidity is invariant under group isomorphisms. -/
theorem isFreeWordProfinitelyRigid_map_mulEquiv_iff {F₁ F₂ : Type*}
    [Group F₁] [IsFreeGroup F₁] [Group.FG F₁]
    [Group F₂] [IsFreeGroup F₂] [Group.FG F₂]
    (e : F₁ ≃* F₂) (w : F₁) :
    IsFreeWordProfinitelyRigid (e w) ↔ IsFreeWordProfinitelyRigid w := by
  rw [isFreeWordProfinitelyRigid_iff, isFreeWordProfinitelyRigid_iff]
  constructor
  · intro hw u hu
    obtain ⟨φ, hφ⟩ := hw (e u) (fun G _ _ g ↦ by
      rw [card_hom_fiber_comp_mulEquiv e u g, card_hom_fiber_comp_mulEquiv e w g]
      exact hu G g)
    exact ⟨(e.trans φ).trans e.symm, by simp [hφ]⟩
  · intro hw u hu
    have hu' : ∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card { φ : F₁ →* G // φ (e.symm u) = g } =
          Nat.card { φ : F₁ →* G // φ w = g } := by
      intro G _ _ g
      rw [← card_hom_fiber_comp_mulEquiv e (e.symm u) g,
        ← card_hom_fiber_comp_mulEquiv e w g, e.apply_symm_apply]
      exact hu G g
    obtain ⟨φ, hφ⟩ := hw (e.symm u) hu'
    exact ⟨(e.symm.trans φ).trans e, by simp [hφ]⟩

/-! #### Base and Sharpness Results for Word Measures (Standard Lean Axioms) -/

/-- The identity word `1` is profinitely rigid in every finitely generated free group. -/
theorem isWordProfinitelyRigid_one (α : Type*) [Finite α] :
    IsWordProfinitelyRigid (1 : FreeGroup α) := by
  intro u hu
  suffices h : u = 1 by exact ⟨MulEquiv.refl _, by simp [h]⟩
  by_contra hne
  have hbotFG : (⊥ : Subgroup (FreeGroup α)).FG := by
    refine ⟨{1}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx1 : (⟨x, hx⟩ : (⊥ : Subgroup (FreeGroup α))) = 1 :=
      Subtype.ext (Subgroup.mem_bot.1 hx)
    rw [hx1]
    exact Subsemigroup.subset_closure (by simp)
  have hsep : (⊥ : Subgroup (FreeGroup α)).IsSeparable :=
    FreeGroup.isSeparable_of_fg ⊥ hbotFG
  have hnotmem : u ∉ (⊥ : Subgroup (FreeGroup α)) := by
    simpa [Subgroup.mem_bot] using hne
  obtain ⟨m, φ, hφ⟩ := hsep.exists_perm_fin_hom_notMem_map hnotmem
  have hφu : φ u ≠ 1 := by
    intro h1
    apply hφ
    exact ⟨1, Subgroup.one_mem _, by simpa using h1.symm⟩
  let G := Equiv.Perm (Fin m)
  have : Finite (FreeGroup α →* G) := Finite.of_equiv (α → G) FreeGroup.lift
  have hlt : Nat.card { ψ : FreeGroup α →* G // ψ u = 1 } < Nat.card (FreeGroup α →* G) := by
    have := Fintype.ofFinite (FreeGroup α →* G)
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := φ) hφu
  have heq : Nat.card { ψ : FreeGroup α →* G // ψ 1 = 1 } = Nat.card (FreeGroup α →* G) :=
    Nat.card_congr
      { toFun := Subtype.val
        invFun := fun ψ ↦ ⟨ψ, ψ.map_one⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsame := (sameWordMeasures_iff _ _).1 hu G 1
  omega

/-- The rank-1 free group `FreeGroup (Fin 1)` is isomorphic to `Multiplicative ℤ`. -/
private def freeGroupFinOneEquivInt : FreeGroup (Fin 1) ≃* Multiplicative ℤ where
  toFun := FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ))
  invFun := fun z ↦ FreeGroup.of (0 : Fin 1) ^ Multiplicative.toAdd z
  left_inv := by
    intro w
    let back : Multiplicative ℤ →* FreeGroup (Fin 1) :=
      { toFun := fun z ↦ FreeGroup.of (0 : Fin 1) ^ Multiplicative.toAdd z
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [zpow_add] }
    have hcomp : back.comp (FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ))) =
        MonoidHom.id _ := by
      ext i
      fin_cases i
      simp [back]
    exact DFunLike.congr_fun hcomp w
  right_inv := fun z ↦ by
    rw [MonoidHom.map_zpow]
    simp [← ofAdd_zsmul]
  map_mul' := (FreeGroup.lift (fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ))).map_mul

/-- Every element of `FreeGroup (Fin 1)` is an integer power of the generator `FreeGroup.of 0`. -/
private theorem exists_zpow_eq_freeGroup_finOne (u : FreeGroup (Fin 1)) :
    ∃ k : ℤ, FreeGroup.of (0 : Fin 1) ^ k = u :=
  ⟨Multiplicative.toAdd (freeGroupFinOneEquivInt u), freeGroupFinOneEquivInt.left_inv u⟩

/-- In `FreeGroup (Fin 1)`, every homomorphism into `Multiplicative (ZMod d)` kills `x ^ n` if
and only if `d` divides `n.natAbs`. -/
private theorem card_hom_zmod_pow_eq_iff (d : ℕ) [NeZero d] (n : ℤ) :
    Nat.card { φ : FreeGroup (Fin 1) →* Multiplicative (ZMod d) //
        φ (FreeGroup.of (0 : Fin 1) ^ n) = 1 } = d ↔ d ∣ n.natAbs := by
  let G := Multiplicative (ZMod d)
  let eHom : (FreeGroup (Fin 1) →* G) ≃ ZMod d :=
    { toFun := fun φ ↦ Multiplicative.toAdd (φ (FreeGroup.of 0))
      invFun := fun a ↦ FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd a)
      left_inv := fun φ ↦ by ext i; fin_cases i; simp
      right_inv := fun a ↦ by simp }
  have eFib : { φ : FreeGroup (Fin 1) →* G // φ (FreeGroup.of (0 : Fin 1) ^ n) = 1 } ≃
      { a : ZMod d // (n : ZMod d) * a = 0 } :=
    { toFun := fun φ ↦ ⟨eHom φ.val, by
        have h := congrArg Multiplicative.toAdd φ.property
        rw [MonoidHom.map_zpow, toAdd_zpow, toAdd_one, zsmul_eq_mul] at h
        exact h⟩
      invFun := fun a ↦ ⟨eHom.symm a.val, by
        apply Multiplicative.toAdd.injective
        rw [MonoidHom.map_zpow, toAdd_zpow, toAdd_one, zsmul_eq_mul]
        simpa [eHom] using a.property⟩
      left_inv := fun φ ↦ Subtype.ext (eHom.left_inv φ.val)
      right_inv := fun a ↦ Subtype.ext (eHom.right_inv a.val) }
  rw [Nat.card_congr eFib]
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card (ZMod d) = d := ZMod.card d
  constructor
  · intro h
    have hall : ∀ a : ZMod d, (n : ZMod d) * a = 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨a, ha⟩ := hnot
      have hlt : Fintype.card { a : ZMod d // (n : ZMod d) * a = 0 } < Fintype.card (ZMod d) :=
        Fintype.card_subtype_lt ha
      omega
    have h1 : (n : ZMod d) = 0 := by simpa using hall 1
    exact Int.ofNat_dvd_left.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd n d).1 h1)
  · intro hd
    have hzero : (n : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd n d).2 (Int.ofNat_dvd_left.2 hd)
    have hsub : Fintype.card { a : ZMod d // (n : ZMod d) * a = 0 } = Fintype.card (ZMod d) :=
      Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun a ↦ ⟨a, by simp [hzero]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    omega

/-- Every power `x ^ m` of the generator in the rank-1 free group `FreeGroup (Fin 1)` is
profinitely rigid. -/
theorem isWordProfinitelyRigid_of_pow (m : ℤ) :
    IsWordProfinitelyRigid (FreeGroup.of (0 : Fin 1) ^ m) := by
  intro u hu
  obtain ⟨k, rfl⟩ := exists_zpow_eq_freeGroup_finOne u
  have hdvd : ∀ d : ℕ, d ≠ 0 → (d ∣ k.natAbs ↔ d ∣ m.natAbs) := by
    intro d hd
    have : NeZero d := ⟨hd⟩
    rw [← card_hom_zmod_pow_eq_iff d k, ← card_hom_zmod_pow_eq_iff d m,
      (sameWordMeasures_iff _ _).1 hu (Multiplicative (ZMod d)) 1]
  have habs : k.natAbs = m.natAbs := by
    by_cases hm : m.natAbs = 0
    · have h1 := (hdvd (k.natAbs + 1) (Nat.succ_ne_zero _)).2 (by simp [hm])
      have hk0 : k.natAbs = 0 := by
        by_contra hne
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h1
        omega
      omega
    · by_cases hk : k.natAbs = 0
      · have h1 := (hdvd (m.natAbs + 1) (Nat.succ_ne_zero _)).1 (by simp [hk])
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h1
        omega
      · exact Nat.dvd_antisymm
          ((hdvd k.natAbs hk).1 dvd_rfl)
          ((hdvd m.natAbs hm).2 dvd_rfl)
  rcases Int.natAbs_eq_natAbs_iff.1 habs with rfl | rfl
  · exact ⟨MulEquiv.refl _, rfl⟩
  · refine ⟨TauCeti.FreeGroup.generatorInversion, ?_⟩
    rw [_root_.map_zpow, TauCeti.FreeGroup.generatorInversion_of, inv_zpow, ← zpow_neg]

/-- Negative sharpness witness: `x ^ 2` and `x` do not induce the same word measures in
`FreeGroup (Fin 1)`, separated by `Multiplicative (ZMod 2)`. -/
theorem not_sameWordMeasures_pow_two_of :
    ¬ SameWordMeasures (FreeGroup.of (0 : Fin 1) ^ (2 : ℤ)) (FreeGroup.of (0 : Fin 1)) := by
  intro h
  have h2 : Nat.card { φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) //
      φ (FreeGroup.of (0 : Fin 1) ^ (2 : ℤ)) = 1 } = 2 :=
    (card_hom_zmod_pow_eq_iff 2 2).2 dvd_rfl
  have h1 : Nat.card { φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) //
      φ (FreeGroup.of (0 : Fin 1) ^ (1 : ℤ)) = 1 } ≠ 2 := by
    rw [ne_eq, card_hom_zmod_pow_eq_iff 2 1]
    decide
  have heq := (sameWordMeasures_iff _ _).1 h (Multiplicative (ZMod 2)) 1
  simp only [zpow_one] at h1
  exact h1 (heq.symm.trans h2)

/-- Negative sharpness witness: `x ^ 2` and `1` do not induce the same word measures in
`FreeGroup (Fin 1)`, separated by `Multiplicative (ZMod 3)`. -/
theorem not_sameWordMeasures_pow_two_one :
    ¬ SameWordMeasures (FreeGroup.of (0 : Fin 1) ^ (2 : ℤ)) (1 : FreeGroup (Fin 1)) := by
  intro h
  have h0 : Nat.card { φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 3) //
      φ (FreeGroup.of (0 : Fin 1) ^ (0 : ℤ)) = 1 } = 3 :=
    (card_hom_zmod_pow_eq_iff 3 0).2 (dvd_zero 3)
  have h2 : Nat.card { φ : FreeGroup (Fin 1) →* Multiplicative (ZMod 3) //
      φ (FreeGroup.of (0 : Fin 1) ^ (2 : ℤ)) = 1 } ≠ 3 := by
    rw [ne_eq, card_hom_zmod_pow_eq_iff 3 2]
    decide
  have heq := (sameWordMeasures_iff _ _).1 h (Multiplicative (ZMod 3)) 1
  simp only [zpow_zero] at h0
  exact h2 (heq.trans h0)

end PaperLib.FreeGroup

/-! ### 2. Subgroup Measures and Uniform Subgroup Measure -/

namespace PaperLib.Subgroup

/-- Two subgroups `H₁, H₂ ≤ G` related by an isomorphism `α : H₁ ≃* H₂` induce the same subgroup
measures on finite groups if the restriction fibers over every finite group `K` have matching
cardinalities. -/
def SameSubgroupMeasures {G : Type*} [Group G] {H₁ H₂ : Subgroup G} (α : H₁ ≃* H₂) : Prop :=
  ∀ (K : Type) [Group K] [Finite K] (h : H₂ →* K),
    Nat.card { f : G →* K // f.comp H₂.subtype = h } =
      Nat.card { f : G →* K // f.comp H₁.subtype = h.comp α.toMonoidHom }

theorem sameSubgroupMeasures_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} (α : H₁ ≃* H₂) :
    SameSubgroupMeasures α ↔
      ∀ (K : Type) [Group K] [Finite K] (h : H₂ →* K),
        Nat.card { f : G →* K // f.comp H₂.subtype = h } =
          Nat.card { f : G →* K // f.comp H₁.subtype = h.comp α.toMonoidHom } := by
  rw [SameSubgroupMeasures]

theorem SameSubgroupMeasures.refl {G : Type*} [Group G] (H : Subgroup G) :
    SameSubgroupMeasures (MulEquiv.refl H) :=
  fun _ _ _ _ ↦ rfl

theorem SameSubgroupMeasures.symm {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {α : H₁ ≃* H₂}
    (hα : SameSubgroupMeasures α) : SameSubgroupMeasures α.symm := by
  intro K _ _ h
  have h1 := hα K (h.comp α.symm.toMonoidHom)
  have hcomp : (h.comp α.symm.toMonoidHom).comp α.toMonoidHom = h := by ext x; simp
  rw [hcomp] at h1
  exact h1.symm

theorem SameSubgroupMeasures.trans {G : Type*} [Group G] {H₁ H₂ H₃ : Subgroup G}
    {α : H₁ ≃* H₂} {β : H₂ ≃* H₃}
    (hα : SameSubgroupMeasures α) (hβ : SameSubgroupMeasures β) :
    SameSubgroupMeasures (α.trans β) := by
  intro K _ _ h
  rw [hβ K h, hα K (h.comp β.toMonoidHom)]
  rfl

/-- A subgroup `H ≤ G` has uniform subgroup measure if for every finite group `K`, the restriction
map `(G →* K) → (H →* K)` has fibers of constant cardinality. -/
def HasUniformSubgroupMeasure {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (K : Type) [Group K] [Finite K] (h₁ h₂ : H →* K),
    Nat.card { f : G →* K // f.comp H.subtype = h₁ } =
      Nat.card { f : G →* K // f.comp H.subtype = h₂ }

theorem hasUniformSubgroupMeasure_iff {G : Type*} [Group G] (H : Subgroup G) :
    HasUniformSubgroupMeasure H ↔
      ∀ (K : Type) [Group K] [Finite K] (h₁ h₂ : H →* K),
        Nat.card { f : G →* K // f.comp H.subtype = h₁ } =
          Nat.card { f : G →* K // f.comp H.subtype = h₂ } := by
  rw [HasUniformSubgroupMeasure]

end PaperLib.Subgroup

namespace PaperLib.Group

/-- Every free factor of a group induces uniform subgroup measures on all finite groups. -/
theorem IsFreeFactor.hasUniformSubgroupMeasure {G : Type*} [Group G]
    {H : Subgroup G} (hH : Group.IsFreeFactor G H) :
    PaperLib.Subgroup.HasUniformSubgroupMeasure H := by
  obtain ⟨R, hR⟩ := Group.isFreeFactor_iff.mp hH
  let eR := MulEquiv.ofBijective _ hR
  have hsymL : ∀ x : H, eR.symm (x : G) = Monoid.Coprod.inl x := fun x ↦
    eR.injective (by simp [eR])
  have hsymR : ∀ y : R, eR.symm (y : G) = Monoid.Coprod.inr y := fun y ↦
    eR.injective (by simp [eR])
  intro K _ _ h₁ h₂
  have eFib : ∀ h : H →* K, { f : G →* K // f.comp H.subtype = h } ≃ (R →* K) := fun h ↦
    { toFun := fun f ↦ f.val.comp R.subtype
      invFun := fun g ↦ ⟨(Monoid.Coprod.lift h g).comp eR.symm.toMonoidHom, by
        ext x
        change Monoid.Coprod.lift h g (eR.symm (x : G)) = h x
        rw [hsymL, Monoid.Coprod.lift_apply_inl]⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        apply MonoidHom.ext
        intro x
        have hx := eR.apply_symm_apply x
        rw [← hx]
        generalize eR.symm x = w
        change Monoid.Coprod.lift h (f.val.comp R.subtype) (eR.symm (eR w)) = f.val (eR w)
        rw [eR.symm_apply_apply]
        have hhom : Monoid.Coprod.lift h (f.val.comp R.subtype) =
            f.val.comp eR.toMonoidHom := by
          apply Monoid.Coprod.hom_ext
          · ext a
            change h a = f.val (eR (Monoid.Coprod.inl a))
            have hfa := (DFunLike.congr_fun f.property a).symm
            simpa [eR] using hfa
          · ext b
            change f.val (b : G) = f.val (eR (Monoid.Coprod.inr b))
            simp [eR]
        exact DFunLike.congr_fun hhom w
      right_inv := fun g ↦ by
        ext y
        change Monoid.Coprod.lift h g (eR.symm (y : G)) = g y
        rw [hsymR, Monoid.Coprod.lift_apply_inr] }
  rw [Nat.card_congr (eFib h₁), Nat.card_congr (eFib h₂)]

end PaperLib.Group

namespace PaperLib.FreeGroup

open _root_.FreeGroup (lift of)

/-- Positive witness: the cyclic free factor `⟨x₀⟩ ≤ FreeGroup (Fin 2)` has uniform subgroup
measure on all finite groups. -/
theorem hasUniformSubgroupMeasure_zpowers_of_zero :
    PaperLib.Subgroup.HasUniformSubgroupMeasure (Subgroup.zpowers (of (0 : Fin 2))) := by
  let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (of 0)
  let R : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (of 1)
  have hH : Group.IsFreeFactor (FreeGroup (Fin 2)) H := by
    rw [Group.isFreeFactor_iff]
    refine ⟨R, ?_⟩
    let φ : Monoid.Coprod H R →* FreeGroup (Fin 2) := Monoid.Coprod.lift H.subtype R.subtype
    let ψ : FreeGroup (Fin 2) →* Monoid.Coprod H R :=
      lift (fun i : Fin 2 ↦
        if i = 0 then Monoid.Coprod.inl ⟨of 0, Subgroup.mem_zpowers _⟩
        else Monoid.Coprod.inr ⟨of 1, Subgroup.mem_zpowers _⟩)
    have hφψ : φ.comp ψ = MonoidHom.id _ := by
      ext i
      fin_cases i <;> simp [φ, ψ]
    have hψφ : ψ.comp φ = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext x
        rcases x with ⟨_, k, rfl⟩
        have hpow : (⟨of 0 ^ k, ⟨k, rfl⟩⟩ : H) =
            (⟨of 0, Subgroup.mem_zpowers _⟩ : H) ^ k := Subtype.ext rfl
        have h0 : ψ (φ (Monoid.Coprod.inl ⟨of 0, Subgroup.mem_zpowers _⟩)) =
            Monoid.Coprod.inl ⟨of 0, Subgroup.mem_zpowers _⟩ := by
          simp [φ, ψ]
        change ψ (φ (Monoid.Coprod.inl ⟨of 0 ^ k, _⟩)) = Monoid.Coprod.inl ⟨of 0 ^ k, _⟩
        rw [hpow, map_zpow, map_zpow, map_zpow, h0]
      · ext y
        rcases y with ⟨_, k, rfl⟩
        have hpow : (⟨of 1 ^ k, ⟨k, rfl⟩⟩ : R) =
            (⟨of 1, Subgroup.mem_zpowers _⟩ : R) ^ k := Subtype.ext rfl
        have h1 : ψ (φ (Monoid.Coprod.inr ⟨of 1, Subgroup.mem_zpowers _⟩)) =
            Monoid.Coprod.inr ⟨of 1, Subgroup.mem_zpowers _⟩ := by
          simp [φ, ψ]
        change ψ (φ (Monoid.Coprod.inr ⟨of 1 ^ k, _⟩)) = Monoid.Coprod.inr ⟨of 1 ^ k, _⟩
        rw [hpow, map_zpow, map_zpow, map_zpow, h1]
    exact (MonoidHom.toMulEquiv φ ψ hψφ hφψ).bijective
  exact PaperLib.Group.IsFreeFactor.hasUniformSubgroupMeasure hH

/-- Negative sharpness witness: the cyclic subgroup `⟨x₀²⟩ ≤ FreeGroup (Fin 2)` does not have
uniform subgroup measure (and hence is not a free factor), separated by
`Multiplicative (ZMod 2)`. -/
theorem not_hasUniformSubgroupMeasure_zpowers_sq :
    ¬ PaperLib.Subgroup.HasUniformSubgroupMeasure
        (Subgroup.zpowers (of (0 : Fin 2) ^ (2 : ℤ))) := by
  intro hunif
  let x : FreeGroup (Fin 2) := of 0
  let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (x ^ (2 : ℤ))
  let K := Multiplicative (ZMod 2)
  let p : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    lift (fun i : Fin 2 ↦ if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)
  have hp_even : ∀ y : H, (2 : ℤ) ∣ Multiplicative.toAdd (p y.val) := by
    rintro ⟨_, k, rfl⟩
    refine ⟨k, ?_⟩
    rw [MonoidHom.map_zpow, MonoidHom.map_zpow, toAdd_zpow, toAdd_zpow]
    simp [p, x, mul_comm]
  let h₂ : H →* K :=
    { toFun := fun y ↦ Multiplicative.ofAdd ((Multiplicative.toAdd (p y.val) / 2 : ℤ) : ZMod 2)
      map_one' := by simp
      map_mul' := fun y₁ y₂ ↦ by
        change Multiplicative.ofAdd ((Multiplicative.toAdd (p
            (y₁.val * y₂.val)) / 2 : ℤ) : ZMod 2) =
          Multiplicative.ofAdd ((Multiplicative.toAdd (p y₁.val) / 2 : ℤ) : ZMod 2) *
            Multiplicative.ofAdd ((Multiplicative.toAdd (p y₂.val) / 2 : ℤ) : ZMod 2)
        rw [p.map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hp_even y₁), Int.cast_add, ofAdd_add] }
  have h1_pos : 0 < Nat.card { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = 1 } := by
    have : Finite (FreeGroup (Fin 2) →* K) := Finite.of_equiv (Fin 2 → K) lift
    have : Nonempty { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = 1 } :=
      ⟨⟨1, by ext y; rfl⟩⟩
    exact Nat.card_pos
  have h2_empty : IsEmpty { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = h₂ } := by
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    have hmem : x ^ (2 : ℤ) ∈ H := Subgroup.mem_zpowers (x ^ (2 : ℤ))
    have heval := DFunLike.congr_fun hf ⟨x ^ (2 : ℤ), hmem⟩
    have hlhs : (f.comp H.subtype) ⟨x ^ (2 : ℤ), hmem⟩ = 1 := by
      change f (x ^ (2 : ℤ)) = 1
      apply Multiplicative.toAdd.injective
      rw [f.map_zpow, toAdd_zpow, toAdd_one, zsmul_eq_mul]
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := rfl
      rw [h2z, zero_mul]
    have hrhs : h₂ ⟨x ^ (2 : ℤ), hmem⟩ = Multiplicative.ofAdd (1 : ZMod 2) := by
      apply Multiplicative.toAdd.injective
      change ((Multiplicative.toAdd (p (x ^ (2 : ℤ))) / 2 : ℤ) : ZMod 2) = 1
      have hpx : Multiplicative.toAdd (p (x ^ (2 : ℤ))) = 2 := by
        rw [p.map_zpow, toAdd_zpow]
        simp [p, x]
      rw [hpx]
      norm_num
    rw [hlhs, hrhs] at heval
    have h01 := congrArg Multiplicative.toAdd heval
    simp at h01
  have h2_zero : Nat.card { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = h₂ } = 0 := by
    have := Fintype.ofIsEmpty (α := { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = h₂ })
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have heq : Nat.card { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = 1 } =
      Nat.card { f : FreeGroup (Fin 2) →* K // f.comp H.subtype = h₂ } := hunif K 1 h₂
  omega

end PaperLib.FreeGroup

/-! ### 3. Free Profinite Factors and Base Properties -/

namespace PaperLib.ProfiniteGrp

open CategoryTheory
open _root_.ProfiniteGrp (IsBinaryFreeProCProduct IsProC
  exist_openNormalSubgroup_sub_open_nhds_of_one ofClosedSubgroup ofFiniteGrp ofFiniteGrpHom ofHom
  trivialHom trivialHom_apply)

/-- The canonical continuous inclusion `ProfiniteGrp.ofClosedSubgroup L ⟶ G` of a closed subgroup
of a profinite group. -/
def closedSubgroupIncl {G : ProfiniteGrp.{u}} (L : ClosedSubgroup G) :
    ofClosedSubgroup L ⟶ G :=
  ofHom (X := ofClosedSubgroup L) (Y := G)
    ⟨L.toSubgroup.subtype, continuous_subtypeVal⟩

@[simp, grind =]
theorem closedSubgroupIncl_apply {G : ProfiniteGrp.{u}} (L : ClosedSubgroup G)
    (x : ofClosedSubgroup L) :
    closedSubgroupIncl L x = x.val := by
  rw [closedSubgroupIncl]
  rfl

/-- A closed subgroup `L` of a profinite group `G` is a free profinite factor if there exists a
closed subgroup `M` of `G` such that `G` is the binary free profinite product of `L` and `M`. -/
def IsFreeProfiniteFactor {G : ProfiniteGrp.{u}} (L : ClosedSubgroup G) : Prop :=
  ∃ M : ClosedSubgroup G,
    IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
      (ofClosedSubgroup L) (ofClosedSubgroup M) G
      (closedSubgroupIncl L) (closedSubgroupIncl M)

theorem isFreeProfiniteFactor_iff {G : ProfiniteGrp.{u}} (L : ClosedSubgroup G) :
    IsFreeProfiniteFactor L ↔
      ∃ M : ClosedSubgroup G,
        IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
          (ofClosedSubgroup L) (ofClosedSubgroup M) G
          (closedSubgroupIncl L) (closedSubgroupIncl M) := by
  rw [IsFreeProfiniteFactor]

/-- Every profinite group decomposes as the binary free profinite product of itself and its
trivial subgroup. -/
private theorem isBinaryFreeProCProduct_top_bot (G : ProfiniteGrp.{u}) :
    IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
      (ProfiniteGrp.ofClosedSubgroup (⟨⊤, isClosed_univ⟩ : ClosedSubgroup G))
      (ProfiniteGrp.ofClosedSubgroup (⟨⊥, isClosed_singleton⟩ : ClosedSubgroup G)) G
      (closedSubgroupIncl ⟨⊤, isClosed_univ⟩) (closedSubgroupIncl ⟨⊥, isClosed_singleton⟩) := by
  let L : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩
  let M : ClosedSubgroup G := ⟨⊥, isClosed_singleton⟩
  refine ⟨fun _ ↦ trivial, ?_⟩
  intro H _ f₁ f₂
  let toL : G ⟶ ProfiniteGrp.ofClosedSubgroup L :=
    ProfiniteGrp.ofHom (X := G) (Y := ProfiniteGrp.ofClosedSubgroup L)
      ⟨{ toFun := fun g ↦ ⟨g, trivial⟩
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl }, continuous_id.subtype_mk _⟩
  refine ⟨toL ≫ f₁, ⟨?_, ?_⟩, ?_⟩
  · ext x
    rfl
  · ext ⟨x, hx⟩
    have hx1 : x = 1 := by simpa [M, Subgroup.mem_bot] using hx
    subst hx1
    change f₁ 1 = f₂ 1
    simp
  · intro ψ ⟨hψ₁, _⟩
    ext g
    exact congrArg (fun k : ProfiniteGrp.ofClosedSubgroup L ⟶ H ↦ k ⟨g, trivial⟩) hψ₁

/-- Every profinite group is a free profinite factor of itself, with trivial complement. -/
theorem IsFreeProfiniteFactor.top (G : ProfiniteGrp.{u}) :
    IsFreeProfiniteFactor (⟨⊤, isClosed_univ⟩ : ClosedSubgroup G) :=
  ⟨⟨⊥, isClosed_singleton⟩, isBinaryFreeProCProduct_top_bot G⟩

/-- The trivial closed subgroup is a free profinite factor of every profinite group. -/
theorem IsFreeProfiniteFactor.bot (G : ProfiniteGrp.{u}) :
    IsFreeProfiniteFactor (⟨⊥, isClosed_singleton⟩ : ClosedSubgroup G) :=
  ⟨⟨⊤, isClosed_univ⟩, (isBinaryFreeProCProduct_top_bot G).symm⟩

/-- Induced isomorphism on closed subgroups pushed forward along a `ProfiniteGrp` isomorphism. -/
private def closedSubgroupIsoOfIso {G₁ G₂ : ProfiniteGrp.{u}} (e : G₁ ≅ G₂)
    (L : ClosedSubgroup G₁) :
    ProfiniteGrp.ofClosedSubgroup L ≅
      ProfiniteGrp.ofClosedSubgroup
        (⟨L.toSubgroup.comap e.inv.hom.toMonoidHom,
          L.isClosed'.preimage e.inv.hom.continuous_toFun⟩ : ClosedSubgroup G₂) :=
  let L' : ClosedSubgroup G₂ :=
    ⟨L.toSubgroup.comap e.inv.hom.toMonoidHom, L.isClosed'.preimage e.inv.hom.continuous_toFun⟩
  have hmem : ∀ x : L, e.hom x.val ∈ L'.toSubgroup := fun x ↦ by
    change e.inv (e.hom x.val) ∈ L.toSubgroup
    simp
  { hom := ProfiniteGrp.ofHom (X := ProfiniteGrp.ofClosedSubgroup L)
      (Y := ProfiniteGrp.ofClosedSubgroup L')
      ⟨{ toFun := fun x ↦ ⟨e.hom x.val, hmem x⟩
         map_one' := Subtype.ext (map_one e.hom.hom)
         map_mul' := fun x y ↦ Subtype.ext (map_mul e.hom.hom x.val y.val) },
        (e.hom.hom.continuous_toFun.comp continuous_subtypeVal).subtype_mk hmem⟩
    inv := ProfiniteGrp.ofHom (X := ProfiniteGrp.ofClosedSubgroup L')
      (Y := ProfiniteGrp.ofClosedSubgroup L)
      ⟨{ toFun := fun y ↦ ⟨e.inv y.val, y.property⟩
         map_one' := Subtype.ext (map_one e.inv.hom)
         map_mul' := fun x y ↦ Subtype.ext (map_mul e.inv.hom x.val y.val) },
        (e.inv.hom.continuous_toFun.comp continuous_subtypeVal).subtype_mk (fun y ↦ y.property)⟩
    hom_inv_id := by
      ext x
      exact Subtype.ext (congrArg (fun k : G₁ ⟶ G₁ ↦ k x.val) e.hom_inv_id)
    inv_hom_id := by
      ext y
      exact Subtype.ext (congrArg (fun k : G₂ ⟶ G₂ ↦ k y.val) e.inv_hom_id) }

/-- Pushing forward a closed subgroup along a `ProfiniteGrp` isomorphism preserves being a free
profinite factor. -/
theorem IsFreeProfiniteFactor.of_iso {G₁ G₂ : ProfiniteGrp.{u}} (e : G₁ ≅ G₂)
    {L : ClosedSubgroup G₁} (hL : IsFreeProfiniteFactor L) :
    IsFreeProfiniteFactor
      (⟨L.toSubgroup.comap e.inv.hom.toMonoidHom,
        L.isClosed'.preimage e.inv.hom.continuous_toFun⟩ : ClosedSubgroup G₂) := by
  obtain ⟨M, hM⟩ := hL
  let L' : ClosedSubgroup G₂ :=
    ⟨L.toSubgroup.comap e.inv.hom.toMonoidHom, L.isClosed'.preimage e.inv.hom.continuous_toFun⟩
  let M' : ClosedSubgroup G₂ :=
    ⟨M.toSubgroup.comap e.inv.hom.toMonoidHom, M.isClosed'.preimage e.inv.hom.continuous_toFun⟩
  let eL := closedSubgroupIsoOfIso e L
  let eM := closedSubgroupIsoOfIso e M
  have hsqL : eL.hom ≫ closedSubgroupIncl L' = closedSubgroupIncl L ≫ e.hom := by
    ext x
    change e.hom x.val = e.hom x.val
    rfl
  have hsqM : eM.hom ≫ closedSubgroupIncl M' = closedSubgroupIncl M ≫ e.hom := by
    ext x
    change e.hom x.val = e.hom x.val
    rfl
  refine ⟨M', fun _ ↦ trivial, fun H hH f₁ f₂ ↦ ?_⟩
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, huniq⟩ := hM.2 hH (eL.hom ≫ f₁) (eM.hom ≫ f₂)
  refine ⟨e.inv ≫ φ, ⟨?_, ?_⟩, fun ψ ⟨hψ₁, hψ₂⟩ ↦ ?_⟩
  · rw [← eL.inv_hom_id_assoc (closedSubgroupIncl L' ≫ e.inv ≫ φ),
      ← Category.assoc eL.hom, hsqL, Category.assoc, e.hom_inv_id_assoc, hφ₁,
      eL.inv_hom_id_assoc]
  · rw [← eM.inv_hom_id_assoc (closedSubgroupIncl M' ≫ e.inv ≫ φ),
      ← Category.assoc eM.hom, hsqM, Category.assoc, e.hom_inv_id_assoc, hφ₂,
      eM.inv_hom_id_assoc]
  · have hψeq : e.hom ≫ ψ = φ := huniq (e.hom ≫ ψ)
      ⟨by rw [← Category.assoc, ← hsqL, Category.assoc, hψ₁],
       by rw [← Category.assoc, ← hsqM, Category.assoc, hψ₂]⟩
    rw [← e.inv_hom_id_assoc ψ, hψeq]

/-- Pushing forward a closed subgroup along a continuous group isomorphism preserves being a free
profinite factor. -/
theorem IsFreeProfiniteFactor.of_continuousMulEquiv {G₁ G₂ : ProfiniteGrp.{u}} (e : G₁ ≃ₜ* G₂)
    {L : ClosedSubgroup G₁} (hL : IsFreeProfiniteFactor L) :
    IsFreeProfiniteFactor
      (⟨L.toSubgroup.comap e.symm.toMulEquiv.toMonoidHom,
        L.isClosed'.preimage e.symm.continuous_toFun⟩ : ClosedSubgroup G₂) := by
  let iso : G₁ ≅ G₂ :=
    { hom := ProfiniteGrp.ofHom (X := G₁) (Y := G₂) ⟨e.toMulEquiv.toMonoidHom, e.continuous_toFun⟩
      inv := ProfiniteGrp.ofHom (X := G₂) (Y := G₁)
        ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous_toFun⟩
      hom_inv_id := by ext x; exact e.symm_apply_apply x
      inv_hom_id := by ext y; exact e.apply_symm_apply y }
  exact hL.of_iso iso

/-! #### Ribes--Zalesskii Conjugate Intersection Theorem (Standard Lean Axioms) -/

/-- Any map out of a profinite group factoring through an open normal subgroup is continuous into
any topological space. -/
private lemma continuous_of_factor_quotient {K : ProfiniteGrp.{u}}
    (N : OpenNormalSubgroup K) {Y : Type*} [TopologicalSpace Y]
    (h : K ⧸ N.toSubgroup → Y) :
    Continuous (fun k : K ↦ h (QuotientGroup.mk' N.toSubgroup k)) := by
  rw [continuous_def]
  intro s _
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hU : IsOpen ((fun k : K ↦ x⁻¹ * k) ⁻¹' (N : Set K)) :=
    N.isOpen'.preimage (continuous_const.mul continuous_id)
  have hxU : x ∈ (fun k : K ↦ x⁻¹ * k) ⁻¹' (N : Set K) := by
    change x⁻¹ * x ∈ (N : Set K)
    rw [inv_mul_cancel]
    exact N.one_mem'
  refine Filter.mem_of_superset (hU.mem_nhds hxU) fun k hk ↦ ?_
  have hmk : QuotientGroup.mk' N.toSubgroup k = QuotientGroup.mk' N.toSubgroup x := by
    have h1 : QuotientGroup.mk' N.toSubgroup (x⁻¹ * k) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hk
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  change h (QuotientGroup.mk' N.toSubgroup k) ∈ s
  rw [hmk]
  exact hx

/-- Continuity into a finite `T1Space` follows from continuity after post-composing with an
injective map into a finite `T1Space`. -/
private lemma continuous_of_comp_inj_finite_t1 {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [Finite Z] [T1Space Z]
    {g : Y → Z} (hg : Function.Injective g) {f : X → Y}
    (hcomp : Continuous (fun x ↦ g (f x))) :
    Continuous f := by
  rw [continuous_def]
  intro s _
  have hpre : f ⁻¹' s = (fun x ↦ g (f x)) ⁻¹' (g '' s) := by
    ext x
    simp [hg.eq_iff]
  rw [hpre]
  exact hcomp.isOpen_preimage _ (isClosed_compl_iff.1 (Set.toFinite _).isClosed)

/-- Canonical `MulEquiv` identifying a finite group `X` with `ProfiniteGrp.ofFiniteGrp` of
`FiniteGrp.of X`. -/
private def toOfFiniteGrp (X : Type u) [Group X] [Finite X] :
    X ≃* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of X) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Left regular action of a finite group `Q` on the additive group `Q → ZMod p` written
multiplicatively. -/
private def leftMulAut (Q : Type u) [Group Q] (p : ℕ) :
    Q →* MulAut (Multiplicative (Q → ZMod p)) where
  toFun q :=
    { toFun := fun v ↦ Multiplicative.ofAdd fun r ↦ Multiplicative.toAdd v (q⁻¹ * r)
      invFun := fun v ↦ Multiplicative.ofAdd fun r ↦ Multiplicative.toAdd v (q * r)
      left_inv := fun v ↦ by
        apply Multiplicative.toAdd.injective
        ext r
        simp
      right_inv := fun v ↦ by
        apply Multiplicative.toAdd.injective
        ext r
        simp
      map_mul' := fun u v ↦ by
        apply Multiplicative.toAdd.injective
        ext r
        simp }
  map_one' := by
    ext v : 1
    apply Multiplicative.toAdd.injective
    ext r
    simp
  map_mul' q₁ q₂ := by
    ext v : 1
    apply Multiplicative.toAdd.injective
    ext r
    simp [mul_assoc]

private lemma leftMulAut_apply {Q : Type u} [Group Q] (p : ℕ) (q : Q)
    (v : Multiplicative (Q → ZMod p)) (r : Q) :
    Multiplicative.toAdd (leftMulAut Q p q v) r = Multiplicative.toAdd v (q⁻¹ * r) :=
  rfl

/-- Indicator basis element `δ_x` in `Multiplicative (Q → ZMod p)`. -/
private def basisVec {Q : Type u} [DecidableEq Q] (p : ℕ) (x : Q) :
    Multiplicative (Q → ZMod p) :=
  Multiplicative.ofAdd fun r ↦ if r = x then (1 : ZMod p) else 0

private lemma leftMulAut_basisVec {Q : Type u} [Group Q] [DecidableEq Q] (p : ℕ) (q x : Q) :
    leftMulAut Q p q (basisVec p x) = basisVec p (q * x) := by
  apply Multiplicative.toAdd.injective
  ext r
  simp only [leftMulAut_apply, basisVec, toAdd_ofAdd, inv_mul_eq_iff_eq_mul]

/-- Sum of coordinates of `v : Multiplicative (Q → ZMod p)` over the left coset `r₀ • A₀`. -/
private def cosetSum {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)]
    (v : Multiplicative (Q → ZMod p)) (r₀ : Q) : ZMod p :=
  ∑ r : Q, if r₀⁻¹ * r ∈ A₀ then Multiplicative.toAdd v r else 0

private lemma cosetSum_mul {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)]
    (u v : Multiplicative (Q → ZMod p)) (r₀ : Q) :
    cosetSum p A₀ (u * v) r₀ = cosetSum p A₀ u r₀ + cosetSum p A₀ v r₀ := by
  simp only [cosetSum, toAdd_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

private lemma cosetSum_one {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)] (r₀ : Q) :
    cosetSum p A₀ 1 r₀ = 0 := by
  simp [cosetSum]

private lemma cosetSum_inv {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)]
    (v : Multiplicative (Q → ZMod p)) (r₀ : Q) :
    cosetSum p A₀ v⁻¹ r₀ = -cosetSum p A₀ v r₀ :=
  eq_neg_of_add_eq_zero_left (by rw [← cosetSum_mul, inv_mul_cancel, cosetSum_one])

private lemma cosetSum_act {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)] (q : Q)
    (v : Multiplicative (Q → ZMod p)) (r₀ : Q) :
    cosetSum p A₀ (leftMulAut Q p q v) r₀ = cosetSum p A₀ v (q⁻¹ * r₀) := by
  simp only [cosetSum, leftMulAut_apply]
  refine Fintype.sum_equiv (Equiv.mulLeft q⁻¹)
    (fun r : Q ↦ if r₀⁻¹ * r ∈ A₀ then Multiplicative.toAdd v (q⁻¹ * r) else 0)
    (fun r : Q ↦ if (q⁻¹ * r₀)⁻¹ * r ∈ A₀ then Multiplicative.toAdd v r else 0) fun r ↦ ?_
  dsimp [Equiv.mulLeft]
  simp [mul_assoc]

private lemma cosetSum_basisVec {Q : Type u} [Group Q] [Fintype Q] [DecidableEq Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)] (x r₀ : Q) :
    cosetSum p A₀ (basisVec p x) r₀ = if r₀⁻¹ * x ∈ A₀ then 1 else 0 := by
  simp only [cosetSum, basisVec, toAdd_ofAdd]
  rw [Fintype.sum_eq_single x (fun r hr ↦ by simp [hr])]
  simp

/-- Subgroup of `Multiplicative (Q → ZMod p) ⋊[leftMulAut Q p] Q` of elements whose left part
has zero sum over every left coset of `A₀`. -/
private def cosetZeroSubgroup {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)] :
    Subgroup (Multiplicative (Q → ZMod p) ⋊[leftMulAut Q p] Q) where
  carrier := { x | ∀ r₀ : Q, cosetSum p A₀ x.left r₀ = 0 }
  one_mem' r₀ := cosetSum_one p A₀ r₀
  mul_mem' {a b} ha hb r₀ := by
    simp only [SemidirectProduct.mul_left]
    rw [cosetSum_mul, cosetSum_act, ha r₀, hb (a.right⁻¹ * r₀), zero_add]
  inv_mem' {a} ha r₀ := by
    simp only [SemidirectProduct.inv_left]
    rw [cosetSum_act, cosetSum_inv, inv_inv, ha (a.right * r₀), neg_zero]

/-- If `Z` is invariant under `leftMulAut Q p α₂` with `α₂ ∈ A₀` and `p ∣ orderOf α₂`, then the
sum of `Z` over `A₀` vanishes in `ZMod p`. -/
private lemma cosetSum_one_eq_zero_of_invariant {Q : Type u} [Group Q] [Fintype Q] (p : ℕ)
    (A₀ : Subgroup Q) [DecidablePred (· ∈ A₀)] (α₂ : Q) (hα₂ : α₂ ∈ A₀)
    (hdvd : p ∣ orderOf α₂) (Z : Multiplicative (Q → ZMod p))
    (hZ : leftMulAut Q p α₂ Z = Z) :
    cosetSum p A₀ Z 1 = 0 := by
  let z : Q → ZMod p := Multiplicative.toAdd Z
  have hz_inv : ∀ r : Q, z (α₂⁻¹ * r) = z r := fun r ↦
    congrFun (congrArg Multiplicative.toAdd hZ) r
  have hz_mul : ∀ r : Q, z (α₂ * r) = z r := fun r ↦ by
    simpa using (hz_inv (α₂ * r)).symm
  have hz_zpow : ∀ (k : ℤ) (r : Q), z (α₂ ^ k * r) = z r := by
    intro k
    induction k using Int.induction_on with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [zpow_add_one, mul_assoc, ih (α₂ * r), hz_mul]
    | pred k ih =>
      intro r
      rw [zpow_sub_one, mul_assoc, ih (α₂⁻¹ * r), hz_inv]
  have hsum_A₀ : cosetSum p A₀ Z 1 = ∑ a : A₀, z a.val := by
    simp only [cosetSum, inv_one, one_mul, z]
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.1 hr).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun a _ ↦ ⟨a.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, a.property⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_A₀]
  classical
  let α₂A : A₀ := ⟨α₂, hα₂⟩
  let H₂ : Subgroup A₀ := Subgroup.zpowers α₂A
  let qmap : A₀ → MulAction.orbitRel.Quotient H₂ A₀ :=
    Quotient.mk (MulAction.orbitRel H₂ A₀)
  rw [← Finset.sum_fiberwise Finset.univ qmap (fun a : A₀ ↦ z a.val)]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep ω
  have hfiber : (∑ a ∈ Finset.univ with qmap a = ω, z a.val) = ∑ _h : H₂, z a₀.val := by
    symm
    refine Finset.sum_bij (fun h _ ↦ h • a₀) (fun h _ ↦ ?_) (fun h₁ _ h₂ _ heq ↦ ?_)
      (fun b hb ↦ ?_) (fun h _ ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← ha₀]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)
    · exact Subtype.ext (mul_right_cancel heq)
    · have hq : qmap b = qmap a₀ := (Finset.mem_filter.1 hb).2.trans ha₀.symm
      obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hq)
      exact ⟨h, Finset.mem_univ _, hh⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h.property
      have hact : (h • a₀).val = α₂ ^ k * a₀.val := by
        change (h.val * a₀).val = α₂ ^ k * a₀.val
        rw [Subgroup.coe_mul, ← hk, Subgroup.coe_zpow]
      rw [hact, hz_zpow]
  rw [hfiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card H₂ = orderOf α₂ := by
    rw [Fintype.card_zpowers, ← Subgroup.orderOf_coe α₂A]
  have hzero : (Fintype.card H₂ : ZMod p) = 0 := by
    rw [hcard, ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [hzero, zero_mul]

/-- **Ribes--Zalesskii Conjugate Intersection Theorem** (L. Ribes and P. Zalesskii,
*Profinite Groups*, 2nd ed., Springer, 2010, Theorem 9.1.12; Herfort--Ribes, 1985): in a free
profinite product `K = ∐_{i ∈ ι} A_i` over a finite index set `ι`, if a conjugate of the
`i₁`-th factor intersects the `i₂`-th factor nontrivially, then `i₁ = i₂` and the conjugating
element lies in that factor. -/
theorem ribesZalesskii_inf_conj_freeProduct_eq_bot
    {ι : Type*} [Finite ι] {A : ι → ProfiniteGrp.{u}} {K : ProfiniteGrp.{u}}
    (j : (i : ι) → (A i ⟶ K))
    (hK : IsProC (fun _ : FiniteGrp.{u} ↦ True) K ∧
      ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC (fun _ : FiniteGrp.{u} ↦ True) H →
        ∀ f : (i : ι) → (A i ⟶ H), ∃! φ : K ⟶ H, ∀ i, j i ≫ φ = f i)
    {i₁ i₂ : ι} {g : K}
    (hne : (j i₁).hom.toMonoidHom.range.map (MulAut.conj g).toMonoidHom ⊓
      (j i₂).hom.toMonoidHom.range ≠ ⊥) :
    i₁ = i₂ ∧ g ∈ (j i₁).hom.toMonoidHom.range := by
  have hex : ∃ x ∈ (j i₁).hom.toMonoidHom.range.map (MulAut.conj g).toMonoidHom ⊓
      (j i₂).hom.toMonoidHom.range, x ≠ 1 := by
    by_contra! h
    apply hne
    rw [eq_bot_iff]
    exact fun x hx ↦ Subgroup.mem_bot.2 (h x hx)
  obtain ⟨x, ⟨hx₁, hx₂⟩, hx_ne⟩ := hex
  obtain ⟨y, ⟨a₁, ha₁⟩, hy⟩ := hx₁
  obtain ⟨a₂, ha₂⟩ := hx₂
  have hconj_init : g * j i₁ a₁ * g⁻¹ = j i₂ a₂ := by
    rw [← ha₁] at hy
    exact hy.trans ha₂.symm
  have ha₂_ne : j i₂ a₂ ≠ 1 := by
    change (j i₂).hom.toMonoidHom a₂ ≠ 1
    rw [ha₂]
    exact hx_ne
  have hi_eq : i₁ = i₂ := by
    classical
    by_contra hi
    let f₁ : (i : ι) → (A i ⟶ A i₂) := fun i ↦
      if h : i = i₂ then eqToHom (congrArg A h) else trivialHom (A i) (A i₂)
    obtain ⟨φ, hφ, _⟩ := hK.2 (fun _ ↦ trivial) f₁
    have hφ₁ : φ (j i₁ a₁) = 1 := by
      have hcomp := congrArg (fun k : A i₁ ⟶ A i₂ ↦ k a₁) (hφ i₁)
      simpa [f₁, hi, trivialHom_apply] using hcomp
    have hφ₂ : φ (j i₂ a₂) = a₂ := by
      have hcomp := congrArg (fun k : A i₂ ⟶ A i₂ ↦ k a₂) (hφ i₂)
      simpa [f₁] using hcomp
    have ha₂_one : a₂ = 1 := by
      calc
        a₂ = φ (j i₂ a₂) := hφ₂.symm
        _ = φ (g * j i₁ a₁ * g⁻¹) := by rw [hconj_init]
        _ = φ g * φ (j i₁ a₁) * (φ g)⁻¹ := by simp [map_mul, map_inv]
        _ = 1 := by simp [hφ₁]
    exact ha₂_ne (by simp [ha₂_one])
  refine ⟨hi_eq, ?_⟩
  rcases hi_eq with rfl
  by_contra hg
  have hclosed : IsClosed (Set.range (j i₁)) :=
    (isCompact_range (j i₁).hom.continuous_toFun).isClosed
  let U₁ : Set K := (fun y : K ↦ g * y) ⁻¹' (Set.range (j i₁))ᶜ
  have hU₁_open : IsOpen U₁ :=
    hclosed.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1U₁ : (1 : K) ∈ U₁ := by
    rintro ⟨a, ha⟩
    exact hg ⟨a, by simpa using ha⟩
  obtain ⟨N₁, hN₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU₁_open h1U₁
  have hN₂_ex : ∃ N₂ : OpenNormalSubgroup K, j i₁ a₂ ∉ N₂.toSubgroup := by
    by_contra! hall
    exact ha₂_ne (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall)
  obtain ⟨N₂, hN₂⟩ := hN₂_ex
  let N : OpenNormalSubgroup K := N₁ ⊓ N₂
  let Q₀ := K ⧸ N.toSubgroup
  have : Finite Q₀ := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.isOpen'
  have : Fintype Q₀ := Fintype.ofFinite Q₀
  classical
  let π : K →* Q₀ := QuotientGroup.mk' N.toSubgroup
  let q₀ : Q₀ := π g
  let α₁ : Q₀ := π (j i₁ a₁)
  let α₂ : Q₀ := π (j i₁ a₂)
  let A₀ : Subgroup Q₀ := (π.comp (j i₁).hom.toMonoidHom).range
  have hq_conj : q₀ * α₁ = α₂ * q₀ := by
    have hmul : g * j i₁ a₁ = j i₁ a₂ * g := eq_mul_of_mul_inv_eq hconj_init
    have hπ := congrArg π hmul
    simpa [q₀, α₁, α₂, map_mul] using hπ
  have hα₂_ne : α₂ ≠ 1 := by
    intro h1
    have hmem : j i₁ a₂ ∈ N.toSubgroup := by
      rw [← QuotientGroup.ker_mk' N.toSubgroup, MonoidHom.mem_ker]
      exact h1
    exact hN₂ hmem.2
  have hα₁_mem : α₁ ∈ A₀ := ⟨a₁, rfl⟩
  have hα₂_mem : α₂ ∈ A₀ := ⟨a₂, rfl⟩
  have hq₀_not_mem : q₀ ∉ A₀ := by
    rintro ⟨a, ha⟩
    have hmemN : g⁻¹ * j i₁ a ∈ N.toSubgroup := by
      rw [← QuotientGroup.ker_mk' N.toSubgroup, MonoidHom.mem_ker, map_mul, map_inv]
      have ha' : π (j i₁ a) = π g := ha
      rw [ha', inv_mul_cancel]
    have hmemU : g⁻¹ * j i₁ a ∈ U₁ := hN₁ hmemN.1
    apply hmemU
    exact ⟨a, by simp⟩
  let p : ℕ := (orderOf α₂).minFac
  have hord_ne_one : orderOf α₂ ≠ 1 := mt orderOf_eq_one_iff.1 hα₂_ne
  have hp_prime : Nat.Prime p := Nat.minFac_prime hord_ne_one
  have hp_dvd : p ∣ orderOf α₂ := Nat.minFac_dvd (orderOf α₂)
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let act := leftMulAut Q₀ p
  let V := Multiplicative (Q₀ → ZMod p)
  have hact_b : ∀ q x : Q₀, act q (basisVec p x) = basisVec p (q * x) :=
    leftMulAut_basisVec p
  have : Finite V := Finite.of_equiv (Q₀ → ZMod p) Multiplicative.toAdd.symm
  have : Finite (V ⋊[act] Q₀) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let G₁ : ProfiniteGrp.{u} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (V ⋊[act] Q₀))
  have : Finite G₁ := show Finite (V ⋊[act] Q₀) from inferInstance
  let eG₁ : (V ⋊[act] Q₀) ≃* G₁ := toOfFiniteGrp (V ⋊[act] Q₀)
  let Q₀Grp : ProfiniteGrp.{u} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of Q₀)
  have : Finite Q₀Grp := show Finite Q₀ from inferInstance
  let eQ₀ : Q₀ ≃* Q₀Grp := toOfFiniteGrp Q₀
  let c : V ⋊[act] Q₀ := ⟨basisVec p 1, 1⟩
  let f : (i : ι) → (A i ⟶ G₁) := fun i ↦
    if i = i₁ then
      ProfiniteGrp.ofHom (X := A i) (Y := G₁)
        ⟨eG₁.toMonoidHom.comp ((MulAut.conj c).toMonoidHom.comp
          (SemidirectProduct.inr.comp (π.comp (j i).hom.toMonoidHom))),
          (continuous_of_factor_quotient N (fun q : Q₀ ↦
            eG₁ (MulAut.conj c (SemidirectProduct.inr q)))).comp
            (j i).hom.continuous_toFun⟩
    else
      ProfiniteGrp.ofHom (X := A i) (Y := G₁)
        ⟨eG₁.toMonoidHom.comp
          (SemidirectProduct.inr.comp (π.comp (j i).hom.toMonoidHom)),
          (continuous_of_factor_quotient N (fun q : Q₀ ↦
            eG₁ (SemidirectProduct.inr q))).comp
            (j i).hom.continuous_toFun⟩
  obtain ⟨Φ, hΦ, hΦ_uniq⟩ := hK.2 (fun _ ↦ trivial) f
  let πHom : K ⟶ Q₀Grp :=
    ProfiniteGrp.ofHom (X := K) (Y := Q₀Grp)
      ⟨eQ₀.toMonoidHom.comp π, continuous_of_factor_quotient N (fun q : Q₀ ↦ eQ₀ q)⟩
  let rightPro : G₁ ⟶ Q₀Grp :=
    ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom SemidirectProduct.rightHom)
  have hrightPro : ∀ x : V ⋊[act] Q₀, rightPro (eG₁ x) = eQ₀ x.right := fun _ ↦ rfl
  have hΦ_right_eq : Φ ≫ rightPro = πHom := by
    have h_eq₁ : ∀ i, j i ≫ (Φ ≫ rightPro) = j i ≫ πHom := by
      intro i
      rw [← Category.assoc, hΦ i]
      ext a
      by_cases hi : i = i₁
      · simp [f, hi, πHom, c, hrightPro, MulAut.conj_apply]
      · simp [f, hi, πHom, hrightPro]
    have h_eq₂ : ∀ i, j i ≫ πHom = j i ≫ πHom := fun _ ↦ rfl
    obtain ⟨ψ, _, hψ_uniq⟩ := hK.2 (fun _ ↦ trivial) (fun i ↦ j i ≫ πHom)
    exact (hψ_uniq (Φ ≫ rightPro) h_eq₁).trans (hψ_uniq πHom h_eq₂).symm
  have hΦ_right : ∀ k : K, (eG₁.symm (Φ k)).right = π k := fun k ↦
    congrArg (fun m : K ⟶ Q₀Grp ↦ eQ₀.symm (m k)) hΦ_right_eq
  have : Fintype ι := Fintype.ofFinite ι
  let S : Subgroup (V ⋊[act] Q₀) :=
    Finset.univ.sup (fun i : ι ↦ (eG₁.symm.toMonoidHom.comp (f i).hom.toMonoidHom).range)
  have hS_le : S ≤ cosetZeroSubgroup p A₀ := by
    refine Finset.sup_le fun i _ x ⟨a, ha⟩ ↦ ?_
    rw [← ha]
    intro r₀
    change cosetSum p A₀ (eG₁.symm (f i a)).left r₀ = 0
    by_cases hi : i = i₁
    · subst hi
      have hα_mem : π (j i a) ∈ A₀ := ⟨a, rfl⟩
      have hleft : (eG₁.symm (f i a)).left =
          basisVec p 1 * (basisVec p (π (j i a)))⁻¹ := by
        simp [f, c, eG₁, toOfFiniteGrp, MulAut.conj_apply, hact_b]
      rw [hleft, cosetSum_mul, cosetSum_inv, cosetSum_basisVec, cosetSum_basisVec]
      have hiff : r₀⁻¹ * 1 ∈ A₀ ↔ r₀⁻¹ * π (j i a) ∈ A₀ := by
        rw [mul_one]
        exact (A₀.mul_mem_cancel_right hα_mem).symm
      rw [hiff, add_neg_cancel]
    · have hleft : (eG₁.symm (f i a)).left = 1 := by
        simp [f, hi, eG₁, toOfFiniteGrp]
      rw [hleft, cosetSum_one]
  have : Finite S := Subtype.finite
  let SGrp : ProfiniteGrp.{u} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of S)
  have : Finite SGrp := show Finite S from inferInstance
  let eS : S ≃* SGrp := toOfFiniteGrp S
  have hf_mem_S : ∀ (i : ι) (a : A i), eG₁.symm (f i a) ∈ S := fun i a ↦
    Finset.le_sup (f := fun i : ι ↦ (eG₁.symm.toMonoidHom.comp (f i).hom.toMonoidHom).range)
      (Finset.mem_univ i) ⟨a, rfl⟩
  let SIncl : SGrp ⟶ G₁ := ProfiniteGrp.ofFiniteGrpHom (FiniteGrp.ofHom S.subtype)
  let fS : (i : ι) → (A i ⟶ SGrp) := fun i ↦
    ProfiniteGrp.ofHom (X := A i) (Y := SGrp)
      ⟨eS.toMonoidHom.comp
        { toFun := fun a ↦ ⟨eG₁.symm (f i a), hf_mem_S i a⟩
          map_one' := Subtype.ext (map_one (eG₁.symm.toMonoidHom.comp (f i).hom.toMonoidHom))
          map_mul' := fun x y ↦
            Subtype.ext (map_mul (eG₁.symm.toMonoidHom.comp (f i).hom.toMonoidHom) x y) },
        continuous_of_comp_inj_finite_t1 (g := fun s : SGrp ↦ SIncl s)
          (fun _ _ h ↦ Subtype.ext h) (f i).hom.continuous_toFun⟩
  obtain ⟨ΦS, hΦS, _⟩ := hK.2 (fun _ ↦ trivial) fS
  have hΦ_eq_S : Φ = ΦS ≫ SIncl := by
    have h_eq : ∀ i, j i ≫ (ΦS ≫ SIncl) = f i := fun i ↦ by
      rw [← Category.assoc, hΦS i]
      ext a
      rfl
    exact (hΦ_uniq (ΦS ≫ SIncl) h_eq).symm
  have hΦg_S : eG₁.symm (Φ g) ∈ cosetZeroSubgroup p A₀ := by
    apply hS_le
    have hg_eq : eG₁.symm (Φ g) = (eS.symm (ΦS g)).val :=
      congrArg (fun m : K ⟶ G₁ ↦ eG₁.symm (m g)) hΦ_eq_S
    rw [hg_eq]
    exact (eS.symm (ΦS g)).property
  let v : Multiplicative (Q₀ → ZMod p) := (eG₁.symm (Φ g)).left
  have hv_S : ∀ r₀ : Q₀, cosetSum p A₀ v r₀ = 0 := hΦg_S
  have hΦg_eq : eG₁.symm (Φ g) = ⟨v, q₀⟩ :=
    SemidirectProduct.ext rfl (hΦ_right g)
  have hΦj₁ : eG₁.symm (Φ (j i₁ a₁)) =
      ⟨basisVec p 1 * (basisVec p α₁)⁻¹, α₁⟩ := by
    have hcomp := congrArg (fun m : A i₁ ⟶ G₁ ↦ eG₁.symm (m a₁)) (hΦ i₁)
    change eG₁.symm (Φ (j i₁ a₁)) = eG₁.symm (f i₁ a₁) at hcomp
    rw [hcomp]
    ext <;> simp [f, c, eG₁, toOfFiniteGrp, MulAut.conj_apply, hact_b, α₁]
  have hΦj₂ : eG₁.symm (Φ (j i₁ a₂)) =
      ⟨basisVec p 1 * (basisVec p α₂)⁻¹, α₂⟩ := by
    have hcomp := congrArg (fun m : A i₁ ⟶ G₁ ↦ eG₁.symm (m a₂)) (hΦ i₁)
    change eG₁.symm (Φ (j i₁ a₂)) = eG₁.symm (f i₁ a₂) at hcomp
    rw [hcomp]
    ext <;> simp [f, c, eG₁, toOfFiniteGrp, MulAut.conj_apply, hact_b, α₂]
  have hmul_Φ : eG₁.symm (Φ g) * eG₁.symm (Φ (j i₁ a₁)) =
      eG₁.symm (Φ (j i₁ a₂)) * eG₁.symm (Φ g) := by
    rw [← map_mul eG₁.symm, ← map_mul eG₁.symm, ← map_mul Φ.hom, ← map_mul Φ.hom,
      eq_mul_of_mul_inv_eq hconj_init]
  have hleft_eq := congrArg SemidirectProduct.left hmul_Φ
  rw [hΦg_eq, hΦj₁, hΦj₂] at hleft_eq
  simp only [SemidirectProduct.mul_left, map_mul, map_inv, hact_b, mul_one] at hleft_eq
  let Z : Multiplicative (Q₀ → ZMod p) := v * basisVec p q₀ * (basisVec p 1)⁻¹
  have hZ_eq : act α₂ Z = Z := by
    apply Multiplicative.toAdd.injective
    have hlhs_add := congrArg Multiplicative.toAdd hleft_eq
    have hq_b : basisVec p (q₀ * α₁) = act α₂ (basisVec p q₀) := by
      rw [hq_conj, hact_b]
    have hα₂_b : basisVec p α₂ = act α₂ (basisVec p 1) := by
      rw [hact_b, mul_one]
    have hsub : Multiplicative.toAdd (act α₂ Z) - Multiplicative.toAdd Z =
        -(Multiplicative.toAdd (v * (basisVec p q₀ * (basisVec p (q₀ * α₁))⁻¹)) -
          Multiplicative.toAdd (basisVec p 1 * (basisVec p α₂)⁻¹ * act α₂ v)) := by
      dsimp only [Z]
      simp only [map_mul, map_inv, ← hq_b, ← hα₂_b, toAdd_mul, toAdd_inv]
      abel
    rw [hlhs_add, sub_self, neg_zero] at hsub
    exact sub_eq_zero.1 hsub
  have hZ_zero : cosetSum p A₀ Z 1 = 0 :=
    cosetSum_one_eq_zero_of_invariant p A₀ α₂ hα₂_mem hp_dvd Z hZ_eq
  have hZ_neg_one : cosetSum p A₀ Z 1 = -1 := by
    rw [show Z = v * basisVec p q₀ * (basisVec p 1)⁻¹ from rfl, cosetSum_mul, cosetSum_mul,
      cosetSum_inv, hv_S 1, cosetSum_basisVec, cosetSum_basisVec]
    simp [hq₀_not_mem, A₀.one_mem]
  have hneg1 : (-1 : ZMod p) = 0 := hZ_neg_one.symm.trans hZ_zero
  have h10 : ((1 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.1 hneg1
  rw [CharP.cast_eq_zero_iff (ZMod p) p 1] at h10
  exact hp_prime.not_dvd_one h10

/-- Binary specialization of the Ribes--Zalesskii conjugate intersection theorem: in a binary free
profinite product `G = A ∐ B`, every conjugate of `A` intersects `B` trivially, and `A` is
malnormal in `G`. -/
theorem IsBinaryFreeProCProduct.conj_inf_eq_bot_and_mem
    {A B G : ProfiniteGrp.{u}} {ι₁ : A ⟶ G} {ι₂ : B ⟶ G}
    (hG : IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True) A B G ι₁ ι₂) (g : G) :
    ι₁.hom.toMonoidHom.range.map (MulAut.conj g).toMonoidHom ⊓ ι₂.hom.toMonoidHom.range = ⊥ ∧
      (ι₁.hom.toMonoidHom.range.map (MulAut.conj g).toMonoidHom ⊓
        ι₁.hom.toMonoidHom.range ≠ ⊥ → g ∈ ι₁.hom.toMonoidHom.range) := by
  let fam : Bool → ProfiniteGrp.{u} := fun b ↦ Bool.rec A B b
  let j : (b : Bool) → (fam b ⟶ G) := fun b ↦ Bool.rec ι₁ ι₂ b
  have hK : IsProC (fun _ : FiniteGrp.{u} ↦ True) G ∧
      ∀ ⦃H : ProfiniteGrp.{u}⦄, IsProC (fun _ : FiniteGrp.{u} ↦ True) H →
        ∀ f : (b : Bool) → (fam b ⟶ H), ∃! φ : G ⟶ H, ∀ b, j b ≫ φ = f b := by
    refine ⟨hG.1, fun H hH f ↦ ?_⟩
    obtain ⟨φ, ⟨h₁, h₂⟩, huniq⟩ := hG.2 hH (f false) (f true)
    refine ⟨φ, fun b ↦ by cases b <;> assumption, fun ψ hψ ↦ huniq ψ ⟨hψ false, hψ true⟩⟩
  refine ⟨?_, fun hne ↦ (ribesZalesskii_inf_conj_freeProduct_eq_bot j hK
      (i₁ := false) (i₂ := false) (g := g) hne).2⟩
  by_contra hne
  exact Bool.false_ne_true (ribesZalesskii_inf_conj_freeProduct_eq_bot j hK
    (i₁ := false) (i₂ := true) (g := g) hne).1

end PaperLib.ProfiniteGrp

/-! ### 4. Published Literature Megatheorems -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup (commutatorWord of)

/-- **Parzanchevski--Puder Free-Factor Characterization** (O. Parzanchevski and D. Puder,
"Measure preserving words are primitive", *J. Amer. Math. Soc.* 28(1) (2015), 63--97,
Theorem 1.8, doi:10.1090/S0894-0347-2014-00796-7): a finitely generated subgroup `H` of a
finitely generated free group `F` whose induced measures on `Hom(H, K)` are uniform for every
finite group `K` is a free factor of `F`. -/
megatheorem parzanchevskiPuder_isFreeFactor_of_uniform_measure
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {H : Subgroup F} (hH : H.FG) (hunif : PaperLib.Subgroup.HasUniformSubgroupMeasure H) :
    Group.IsFreeFactor F H

/-- **Hanany--Meiri--Puder Commutator-Power Rigidity** (L. Hanany, C. Meiri, and D. Puder,
"Some orbits of free words that are determined by measures on finite groups", *J. Algebra* 555
(2020), 305--324, Theorem 1.4, doi:10.1016/j.jalgebra.2020.03.013): for every nonzero integer
`d`, the commutator power `[x, y]^d` is profinitely rigid in `F_2`. -/
megatheorem hananyMeiriPuder_commutatorPow_wordProfinitelyRigid
    (d : ℤ) (hd : d ≠ 0) :
    IsWordProfinitelyRigid (commutatorWord ^ d)

/-- **Wilton Orientable Surface-Word Rigidity** (H. Wilton, "On the profinite rigidity of
surface groups and surface words", *C. R. Math. Acad. Sci. Paris* 359(2) (2021), 119--122,
Theorem A, doi:10.5802/crmath.121): for every genus `g ≥ 1`, the standard orientable closed
surface word `∏_{i=1}^g a_i⁻¹ b_i⁻¹ a_i b_i` is profinitely rigid in `F_{2g}`. -/
megatheorem wilton_orientableSurfaceWord_wordProfinitelyRigid
    {g : ℕ} (hg : 1 ≤ g) :
    IsWordProfinitelyRigid (TauCeti.SurfaceGroup.orientableWord
      (fun i : Fin g ↦ of (Sum.inl i))
      (fun i : Fin g ↦ of (Sum.inr i)) Fin.elim0)

end PaperLib.FreeGroup

end

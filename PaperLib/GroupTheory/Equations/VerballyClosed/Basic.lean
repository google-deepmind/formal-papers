module

public import PaperLib.GroupTheory.MarkedGroup.Word
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.GroupAlgGeom.EquationallyNoetherian

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Verbally Closed Subgroups, Relatively Algebraically Closed Subgroups, and Retracts

This module develops the core theory of equation-theoretic closedness for subgroups and group
homomorphisms, strongly verbally closed groups in the sense of Myasnikov–Roman'kov and Mazhuga,
Klyachko–Miroshnichenko–Myasnikov's (KMM) retract criterion, abelianization injectivity, and
normal-complement / semidirect-product characterizations of retracts:

1. **Subgroup closedness predicates and implication chain**:
   * `Subgroup.IsVerballyClosed`: every word equation `w(x₁, …, xₙ) = h` (`w : FreeGroup (Fin n)`,
     `h : H`) solvable in `G` is already solvable in `H` (equivalently `w(G) ∩ H = w(H)`).
   * `Subgroup.IsRelAlgebraicallyClosed`: every finite system `S ⊆ H[Fin n]` solvable in `G` is
     solvable in `H`.
   * `Subgroup.IsInfAlgebraicallyClosed`: every (possibly infinite) system `S ⊆ H[Fin n]` solvable
     in `G` is solvable in `H`.
   * `Subgroup.IsRetract` (with `@[to_additive]` `AddSubgroup.IsRetract`): `H` admits a retract
     homomorphism `r : G →* H` with `r.comp H.subtype = MonoidHom.id H`.
   Together with `IsRetract → IsInfAlgebraicallyClosed → IsRelAlgebraicallyClosed →
   IsVerballyClosed`, the equational Noetherian converse (`IsRelAlgebraicallyClosed ↔
   IsInfAlgebraicallyClosed`), and `IsRelAlgebraicallyClosed ↔ IsRetract` for finite groups.
2. **Homomorphism predicates and `Group.IsStronglyVerballyClosed`**:
   * `MonoidHom.IsVerballyClosed`, `MonoidHom.IsRelAlgebraicallyClosed`,
     `MonoidHom.IsInfAlgebraicallyClosed`, `MonoidHom.IsRetract`, bridging cleanly to `ι.range`.
   * `Group.IsStronglyVerballyClosed`: every injective verbally closed embedding `ι : H →* G`
     into an overgroup `G : Type u` is relatively algebraically closed.
   * `Group.IsStronglyVerballyClosed.isRelAlgebraicallyClosed_of_inj`: downward Löwenheim–Skolem
     transfer to overgroups `G : Type v` in arbitrary universes via `GX H (Fin n) ⧸ (eval ι v).ker`.
3. **KMM's criterion, abelianization injectivity, and retract characterizations**:
   * `Subgroup.IsRelAlgebraicallyClosed.isRetract_of_isEquationallyNoetherian`: KMM's criterion
     for `K = H ⊔ Subgroup.closure (Set.range a)` when `H` is equationally Noetherian.
   * `Subgroup.IsVerballyClosed.comap_commutator_eq` and
     `Subgroup.IsVerballyClosed.abelianization_map_injective`: verbal closedness preserves the
     derived subgroup intersection and induces an injective map `Hᵃᵇ →* Gᵃᵇ`.
   * `Subgroup.isRetract_iff_exists_isCompl_normal`,
     `Subgroup.IsRetract.mulEquivSemidirectProduct`,
     `Subgroup.isRetract_iff_exists_mulEquiv_semidirectProduct`, and
     `AddSubgroup.isRetract_iff_exists_isCompl_normal`: normal-complement and semidirect-product
     characterizations of retracts.

## Main declarations

* `Subgroup.IsVerballyClosed`, `Subgroup.IsRelAlgebraicallyClosed`,
  `Subgroup.IsInfAlgebraicallyClosed`, `Subgroup.IsRetract`, `AddSubgroup.IsRetract`
* `Subgroup.isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_isEquationallyNoetherian`,
  `Subgroup.isRelAlgebraicallyClosed_iff_isRetract_of_finite`
* `MonoidHom.IsVerballyClosed`, `MonoidHom.IsRelAlgebraicallyClosed`,
  `MonoidHom.IsInfAlgebraicallyClosed`, `MonoidHom.IsRetract`
* `Group.IsStronglyVerballyClosed`,
  `Group.IsStronglyVerballyClosed.isRelAlgebraicallyClosed_of_inj`,
  `Group.IsStronglyVerballyClosed.subgroup_isRelAlgebraicallyClosed`,
  `Group.IsStronglyVerballyClosed.of_mulEquiv`
* `Subgroup.IsRelAlgebraicallyClosed.isRetract_of_isEquationallyNoetherian`,
  `Subgroup.IsVerballyClosed.abelianization_map_injective`,
  `Subgroup.isRetract_iff_exists_isCompl_normal`,
  `Subgroup.IsRetract.mulEquivSemidirectProduct`,
  `Subgroup.isRetract_iff_exists_mulEquiv_semidirectProduct`

## References

* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti TauCeti.GroupAlgGeom

universe u v

/-! ### 0. Internal Word and Free-Product Helpers -/

section Helpers

private lemma freeGroup_lift_map {α β G : Type*} [Group G] (g : β → G) (f : α → β)
    (w : FreeGroup α) :
    FreeGroup.lift g (FreeGroup.map f w) = FreeGroup.lift (g ∘ f) w := by
  have h : (FreeGroup.lift g).comp (FreeGroup.map f) = FreeGroup.lift (g ∘ f) :=
    FreeGroup.ext_hom _ _ fun x ↦ by
      simp [FreeGroup.map.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

private lemma freeGroup_map_comp {α β γ : Type*} (g : β → γ) (f : α → β) (w : FreeGroup α) :
    FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w :=
  FreeGroup.map.comp f g w

private lemma freeGroup_map_id {α : Type*} :
    FreeGroup.map (id : α → α) = MonoidHom.id (FreeGroup α) :=
  FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of]

private lemma coprod_map_comp_map {H₁ H₂ H₃ X₁ X₂ X₃ : Type*} [Group H₁] [Group H₂] [Group H₃]
    (f₂ : H₂ →* H₃) (g₂ : X₂ → X₃) (f₁ : H₁ →* H₂) (g₁ : X₁ → X₂) (s : GX H₁ X₁) :
    Monoid.Coprod.map f₂ (FreeGroup.map g₂) (Monoid.Coprod.map f₁ (FreeGroup.map g₁) s) =
      Monoid.Coprod.map (f₂.comp f₁) (FreeGroup.map (g₂ ∘ g₁)) s := by
  have h : (Monoid.Coprod.map f₂ (FreeGroup.map g₂)).comp
        (Monoid.Coprod.map f₁ (FreeGroup.map g₁)) =
      Monoid.Coprod.map (f₂.comp f₁) (FreeGroup.map (g₂ ∘ g₁)) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ rfl)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of])
  exact DFunLike.congr_fun h s

private lemma eval_map_freeGroup {H₁ H₂ G X Y : Type*} [Group H₁] [Group H₂] [Group G]
    (ι : H₂ →* G) (v : Y → G) (φ : H₁ →* H₂) (f : X → Y) (s : GX H₁ X) :
    eval ι v (Monoid.Coprod.map φ (FreeGroup.map f) s) = eval (ι.comp φ) (v ∘ f) s := by
  have h : (eval ι v).comp (Monoid.Coprod.map φ (FreeGroup.map f)) = eval (ι.comp φ) (v ∘ f) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun x ↦ by simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of])
  exact DFunLike.congr_fun h s

private lemma exists_finset_freeGroup_map {X : Type*} (w : FreeGroup X) :
    ∃ (S : Finset X) (w' : FreeGroup S), FreeGroup.map Subtype.val w' = w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, 1, map_one _⟩
  | of x => exact ⟨{x}, FreeGroup.of ⟨x, Finset.mem_singleton_self x⟩, rfl⟩
  | inv_of x => exact ⟨{x}, (FreeGroup.of ⟨x, Finset.mem_singleton_self x⟩)⁻¹, rfl⟩
  | mul u v hu hv =>
    obtain ⟨S₁, u', rfl⟩ := hu
    obtain ⟨S₂, v', rfl⟩ := hv
    refine ⟨S₁ ∪ S₂,
      FreeGroup.map (Set.inclusion Finset.subset_union_left) u' *
        FreeGroup.map (Set.inclusion Finset.subset_union_right) v', ?_⟩
    simp only [map_mul, freeGroup_map_comp]
    rfl

private lemma exists_finset_gx_map {H X : Type*} [Group H] (s : GX H X) :
    ∃ (T : Finset X) (s' : GX H T),
      Monoid.Coprod.map (.id H) (FreeGroup.map Subtype.val) s' = s := by
  classical
  induction s using Monoid.Coprod.induction_on with
  | inl h => exact ⟨∅, Monoid.Coprod.inl h, by simp⟩
  | inr w =>
    obtain ⟨T, w', rfl⟩ := exists_finset_freeGroup_map w
    exact ⟨T, Monoid.Coprod.inr w', by simp⟩
  | mul u v hu hv =>
    obtain ⟨T₁, u', rfl⟩ := hu
    obtain ⟨T₂, v', rfl⟩ := hv
    refine ⟨T₁ ∪ T₂,
      Monoid.Coprod.map (.id H) (FreeGroup.map (Set.inclusion Finset.subset_union_left)) u' *
        Monoid.Coprod.map (.id H) (FreeGroup.map (Set.inclusion Finset.subset_union_right)) v',
      ?_⟩
    simp only [map_mul, coprod_map_comp_map, MonoidHom.id_comp]
    rfl

private lemma coprod_map_mulEquiv_image {H₁ H₂ X : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (S' : Set (GX H₂ X)) :
    Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) ''
        (Monoid.Coprod.map e.symm.toMonoidHom (FreeGroup.map id) '' S') = S' := by
  have hid : Monoid.Coprod.map (e.toMonoidHom.comp e.symm.toMonoidHom) (FreeGroup.map (id ∘ id)) =
      MonoidHom.id (GX H₂ X) :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun x ↦ by simp)
      (FreeGroup.ext_hom _ _ fun x ↦ by simp)
  ext s'
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [coprod_map_comp_map, hid, MonoidHom.id_apply]
    exact hu
  · intro hs'
    refine ⟨Monoid.Coprod.map e.symm.toMonoidHom (FreeGroup.map id) s', ⟨s', hs', rfl⟩, ?_⟩
    rw [coprod_map_comp_map, hid, MonoidHom.id_apply]

private lemma nonempty_V_of_mulEquiv {H₁ H₂ G X : Type*} [Group H₁] [Group H₂] [Group G]
    {ι₁ : H₁ →* G} {ι₂ : H₂ →* G} (e : H₁ ≃* H₂) (hι : ι₂.comp e.toMonoidHom = ι₁)
    (S : Set (GX H₁ X)) :
    ((V ι₁ S).Nonempty → (V (.id H₁) S).Nonempty) ↔
      ((V ι₂ (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) '' S)).Nonempty →
        (V (.id H₂) (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) '' S)).Nonempty) := by
  have hcomp : ∀ (v : X → G) (s : GX H₁ X),
      eval ι₂ v (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) s) = eval ι₁ v s := by
    intro v s
    rw [eval_map_freeGroup, hι]
    rfl
  have hcompId : ∀ (v : X → H₂) (s : GX H₁ X),
      e.symm (eval (.id H₂) v (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) s)) =
        eval (.id H₁) (e.symm ∘ v) s := fun v s ↦ by
    have h : e.symm.toMonoidHom.comp ((eval (.id H₂) v).comp
          (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id))) =
        eval (.id H₁) (e.symm ∘ v) :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun x ↦ by simp)
        (FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of])
    exact DFunLike.congr_fun h s
  constructor
  · rintro h ⟨v, hv⟩
    obtain ⟨v₀, hv₀⟩ := h ⟨v, mem_V.mpr fun s hs ↦ by
      rw [← hcomp v s]; exact mem_V.mp hv _ ⟨s, hs, rfl⟩⟩
    refine ⟨e ∘ v₀, mem_V.mpr ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have heq : eval (.id H₂) (e ∘ v₀) (Monoid.Coprod.map e.toMonoidHom (FreeGroup.map id) s) =
        e (eval (.id H₁) v₀ s) := by
      apply e.symm.injective
      rw [hcompId (e ∘ v₀) s, e.symm_apply_apply]
      rw [show e.symm ∘ (e ∘ v₀) = v₀ from funext fun i ↦ e.symm_apply_apply (v₀ i)]
    rw [heq, mem_V.mp hv₀ s hs, map_one]
  · rintro h ⟨v, hv⟩
    obtain ⟨v₀, hv₀⟩ := h ⟨v, mem_V.mpr (by
      rintro _ ⟨s, hs, rfl⟩; rw [hcomp v s]; exact mem_V.mp hv s hs)⟩
    refine ⟨e.symm ∘ v₀, mem_V.mpr fun s hs ↦ ?_⟩
    rw [← hcompId v₀ s, mem_V.mp hv₀ _ ⟨s, hs, rfl⟩, map_one]

end Helpers

/-! ### 1. Subgroup Closedness Predicates and Implication Chain -/

namespace Subgroup

open scoped commutatorElement

/-- Every element of `_root_.commutator G` is a finite list product of single commutators
`⁅aᵢ, bᵢ⁆`. -/
theorem exists_commutator_list_prod {G : Type*} [Group G] {x : G}
    (hx : x ∈ _root_.commutator G) :
    ∃ (k : ℕ) (p : Fin k → G × G),
      (List.ofFn fun i : Fin k ↦ ⁅(p i).1, (p i).2⁆).prod = x := by
  have hx' : x ∈ Subgroup.closure (commutatorSet G) := commutator_eq_closure G ▸ hx
  let P : G → Prop := fun y ↦ ∃ (k : ℕ) (p : Fin k → G × G),
    (List.ofFn fun i : Fin k ↦ ⁅(p i).1, (p i).2⁆).prod = y
  change P x
  refine Subgroup.closure_induction (p := fun y _ ↦ P y) ?_ ?_ ?_ ?_ hx'
  · intro y hy
    obtain ⟨a, b, rfl⟩ := hy
    exact ⟨1, fun _ ↦ (a, b), by simp⟩
  · exact ⟨0, Fin.elim0, rfl⟩
  · rintro a b _ _ ⟨k₁, p₁, rfl⟩ ⟨k₂, p₂, rfl⟩
    exact ⟨k₁ + k₂, Fin.append p₁ p₂, by simp [List.ofFn_add, Fin.append_right]⟩
  · rintro a _ ⟨k, p, rfl⟩
    refine ⟨k, fun i ↦ ((p i.rev).2, (p i.rev).1), ?_⟩
    have hrev : ∀ L : List G, (L.map (·⁻¹)).reverse.prod = L.prod⁻¹ := by
      intro L; induction L with | nil => simp | cons u L ih => simp [ih]
    have hlist : (List.ofFn fun i : Fin k ↦ ⁅(p i.rev).2, (p i.rev).1⁆) =
        ((List.ofFn fun i : Fin k ↦ ⁅(p i).1, (p i).2⁆).map (·⁻¹)).reverse := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hi : i < k := by simpa using hi₁
        have hk : k - (i + 1) = k - 1 - i := by omega
        simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
          List.length_map, List.length_ofFn, Fin.rev]
        simp only [hk, commutatorElement_inv]
    rw [hlist, hrev]

section Predicates

variable {G : Type u} {G' : Type v} [Group G] [Group G']

/-- A subgroup `H : Subgroup G` is **verbally closed** in `G` if every word equation
`w(x₁, …, xₙ) = h` (`w : FreeGroup (Fin n)`, `h : H`) solvable in `G` is already solvable in
`H`. -/
def IsVerballyClosed (H : Subgroup G) : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
    (∃ g : Fin n → G, FreeGroup.evalWord w g = (h : G)) →
    ∃ g' : Fin n → H, FreeGroup.evalWord w g' = h

/-- Definitional unfolding of `Subgroup.IsVerballyClosed`. -/
theorem isVerballyClosed_def (H : Subgroup G) :
    H.IsVerballyClosed =
      ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
        (∃ g : Fin n → G, FreeGroup.evalWord w g = (h : G)) →
        ∃ g' : Fin n → H, FreeGroup.evalWord w g' = h :=
  rfl

/-- Logical equivalence unfolding `Subgroup.IsVerballyClosed`. -/
@[grind =]
theorem isVerballyClosed_iff {H : Subgroup G} :
    H.IsVerballyClosed ↔
      ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
        (∃ g : Fin n → G, FreeGroup.evalWord w g = (h : G)) →
        ∃ g' : Fin n → H, FreeGroup.evalWord w g' = h :=
  Iff.rfl

/-- Verbal closedness implies solvability of word equations over arbitrary variable alphabets
`X : Type*`. -/
theorem IsVerballyClosed.exists_evalWord_eq {H : Subgroup G} (hH : H.IsVerballyClosed)
    {X : Type*} (w : FreeGroup X) (h : H)
    (hg : ∃ g : X → G, FreeGroup.evalWord w g = (h : G)) :
    ∃ g' : X → H, FreeGroup.evalWord w g' = h := by
  classical
  obtain ⟨S, w', rfl⟩ := exists_finset_freeGroup_map w
  obtain ⟨g, hg⟩ := hg
  let e : S ≃ Fin S.card := S.equivFin
  let w₀ : FreeGroup (Fin S.card) := FreeGroup.map e w'
  have hg₀ : FreeGroup.evalWord w₀ (g ∘ Subtype.val ∘ e.symm) = (h : G) := by
    rw [← hg, FreeGroup.evalWord_def, FreeGroup.evalWord_def]
    dsimp only [w₀]
    rw [freeGroup_lift_map, freeGroup_lift_map]
    congr 1; ext x; simp [Function.comp_def]
  obtain ⟨g₀, hg₀⟩ := hH S.card w₀ h ⟨g ∘ Subtype.val ∘ e.symm, hg₀⟩
  refine ⟨fun x ↦ if hx : x ∈ S then g₀ (e ⟨x, hx⟩) else 1, ?_⟩
  rw [← hg₀, FreeGroup.evalWord_def, FreeGroup.evalWord_def]
  dsimp only [w₀]
  rw [freeGroup_lift_map, freeGroup_lift_map]
  congr 1; ext x; simp [Function.comp_def]

/-- Equivalence between `Subgroup.IsVerballyClosed` and solvability of word equations over
arbitrary variable types `X : Type v`. -/
theorem isVerballyClosed_iff_forall_type {H : Subgroup G} :
    H.IsVerballyClosed ↔
      ∀ (X : Type v) (w : FreeGroup X) (h : H),
        (∃ g : X → G, FreeGroup.evalWord w g = (h : G)) →
        ∃ g' : X → H, FreeGroup.evalWord w g' = h := by
  refine ⟨fun hH _ ↦ hH.exists_evalWord_eq, fun h n w h0 ⟨g, hg⟩ ↦ ?_⟩
  let w' : FreeGroup (ULift.{v} (Fin n)) := FreeGroup.map ULift.up w
  obtain ⟨g', hg'⟩ := h (ULift.{v} (Fin n)) w' h0 ⟨g ∘ ULift.down, by
    rw [FreeGroup.evalWord_def]; dsimp only [w']; rw [freeGroup_lift_map]; exact hg⟩
  refine ⟨g' ∘ ULift.up, ?_⟩
  rw [FreeGroup.evalWord_def] at hg'
  dsimp only [w'] at hg'
  rw [freeGroup_lift_map] at hg'
  exact hg'

/-- Verbal closedness in terms of word-image intersections: `w(G) ∩ H = w(H)` for every word
`w : FreeGroup (Fin n)`. -/
theorem isVerballyClosed_iff_image_inter_eq {H : Subgroup G} :
    H.IsVerballyClosed ↔
      ∀ (n : ℕ) (w : FreeGroup (Fin n)),
        Set.range (FreeGroup.evalWord w : (Fin n → G) → G) ∩ (H : Set G) =
          H.subtype '' Set.range (FreeGroup.evalWord w : (Fin n → H) → H) := by
  constructor
  · intro hH n w
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe, Set.mem_image]
    constructor
    · rintro ⟨⟨g, rfl⟩, hx⟩
      obtain ⟨g', hg'⟩ := hH n w ⟨_, hx⟩ ⟨g, rfl⟩
      exact ⟨_, ⟨g', rfl⟩, congrArg Subtype.val hg'⟩
    · rintro ⟨_, ⟨g', rfl⟩, rfl⟩
      exact ⟨⟨H.subtype ∘ g', (FreeGroup.map_evalWord H.subtype w g').symm⟩,
        (FreeGroup.evalWord w g').property⟩
  · intro h n w ⟨x, hx⟩ ⟨g, hg⟩
    have hx' : x ∈ Set.range (FreeGroup.evalWord w : (Fin n → G) → G) ∩ (H : Set G) :=
      ⟨⟨g, hg⟩, hx⟩
    rw [h n w] at hx'
    obtain ⟨_, ⟨g', rfl⟩, hg'⟩ := hx'
    exact ⟨g', Subtype.ext hg'⟩

/-- If `H` is verbally closed in `G`, then for every set of words `W`, the verbal subgroup of `H`
equals the intersection of the verbal subgroup of `G` with `H`. -/
theorem IsVerballyClosed.verbalSubgroup_inf_eq {H : Subgroup G} (hH : H.IsVerballyClosed)
    {α : Type*} (W : Set (FreeGroup α)) :
    Group.verbalSubgroup G W ⊓ H = (Group.verbalSubgroup H W).map H.subtype := by
  refine le_antisymm ?_ (le_inf (Group.map_verbalSubgroup_le H.subtype W) (map_subtype_le _))
  intro x ⟨hxV, hxH⟩
  have hxV' : x ∈ Subgroup.closure (⋃ w ∈ W, Set.range (FreeGroup.evalWord w : (α → G) → G)) :=
    Group.verbalSubgroup_eq_closure G W ▸ hxV
  have hprod : ∃ (k : ℕ) (ws : Fin k → W) (bs : Fin k → Bool) (gs : Fin k → α → G),
      (List.ofFn fun i : Fin k ↦
        if bs i then FreeGroup.evalWord (ws i).val (gs i)
        else (FreeGroup.evalWord (ws i).val (gs i))⁻¹).prod = x := by
    let P : G → Prop := fun y ↦ ∃ (k : ℕ) (ws : Fin k → W) (bs : Fin k → Bool) (gs : Fin k → α → G),
      (List.ofFn fun i : Fin k ↦
        if bs i then FreeGroup.evalWord (ws i).val (gs i)
        else (FreeGroup.evalWord (ws i).val (gs i))⁻¹).prod = y
    change P x
    refine Subgroup.closure_induction (p := fun y _ ↦ P y) ?_ ?_ ?_ ?_ hxV'
    · intro y hy
      obtain ⟨w, hw, g, rfl⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨1, fun _ ↦ ⟨w, hw⟩, fun _ ↦ true, fun _ ↦ g, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, rfl⟩
    · rintro a b _ _ ⟨k₁, w₁, b₁, g₁, rfl⟩ ⟨k₂, w₂, b₂, g₂, rfl⟩
      exact ⟨k₁ + k₂, Fin.append w₁ w₂, Fin.append b₁ b₂, Fin.append g₁ g₂, by
        simp [List.ofFn_add, Fin.append_right]⟩
    · rintro a _ ⟨k, w, b, g, rfl⟩
      refine ⟨k, w ∘ Fin.rev, (!b ·) ∘ Fin.rev, g ∘ Fin.rev, ?_⟩
      have hrev : ∀ L : List G, (L.map (·⁻¹)).reverse.prod = L.prod⁻¹ := by
        intro L; induction L with | nil => simp | cons u L ih => simp [ih]
      have hlist : (List.ofFn fun i : Fin k ↦
              if ((!b ·) ∘ Fin.rev) i then FreeGroup.evalWord ((w ∘ Fin.rev) i).val
                ((g ∘ Fin.rev) i)
              else (FreeGroup.evalWord ((w ∘ Fin.rev) i).val ((g ∘ Fin.rev) i))⁻¹) =
          ((List.ofFn fun i : Fin k ↦
              if b i then FreeGroup.evalWord (w i).val (g i)
              else (FreeGroup.evalWord (w i).val (g i))⁻¹).map (·⁻¹)).reverse := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          have hi : i < k := by simpa using hi₁
          have hk : k - (i + 1) = k - 1 - i := by omega
          simp only [List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
            List.length_map, List.length_ofFn, Function.comp_apply, Fin.rev]
          simp only [hk]
          cases b ⟨k - 1 - i, by omega⟩ <;> simp
      rw [hlist, hrev]
  obtain ⟨k, ws, bs, gs, hxeq⟩ := hprod
  let U : FreeGroup (Fin k × α) :=
    (List.ofFn fun i : Fin k ↦
      FreeGroup.map (fun a ↦ (i, a)) (if bs i then (ws i).val else (ws i).val⁻¹)).prod
  have hU_eval : ∀ {K : Type u} [Group K] (f : Fin k × α → K),
      FreeGroup.evalWord U f =
        (List.ofFn fun i : Fin k ↦
          if bs i then FreeGroup.evalWord (ws i).val (fun a ↦ f (i, a))
          else (FreeGroup.evalWord (ws i).val (fun a ↦ f (i, a)))⁻¹).prod := by
    intro K _ f
    simp only [U, FreeGroup.evalWord_def, map_list_prod, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    cases hbi : bs i
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte, Function.comp_def, freeGroup_lift_map,
        map_inv]
    · simp only [hbi, ↓reduceIte, Function.comp_def, freeGroup_lift_map]
  obtain ⟨g', hg'⟩ := hH.exists_evalWord_eq U ⟨x, hxH⟩
    ⟨fun p ↦ gs p.1 p.2, (hU_eval (K := G) _).trans hxeq⟩
  refine ⟨⟨x, hxH⟩, ?_, rfl⟩
  rw [← hg', hU_eval (K := H), Group.verbalSubgroup_eq_closure]
  refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  cases hbi : bs i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Subgroup.inv_mem _ (Subgroup.subset_closure ?_)
    rw [Set.mem_iUnion₂]
    exact ⟨(ws i).val, (ws i).property, fun a ↦ g' (i, a), rfl⟩
  · simp only [↓reduceIte]
    refine Subgroup.subset_closure ?_
    rw [Set.mem_iUnion₂]
    exact ⟨(ws i).val, (ws i).property, fun a ↦ g' (i, a), rfl⟩

/-- In a verbally closed subgroup `H ≤ G`, every element of `H` having an `m`-th root in `G`
(`m : ℕ`) already has an `m`-th root in `H`. -/
theorem IsVerballyClosed.exists_pow_eq {H : Subgroup G} (hH : H.IsVerballyClosed)
    (m : ℕ) {h : H} {g : G} (hg : g ^ m = (h : G)) : ∃ h' : H, h' ^ m = h := by
  obtain ⟨g', hg'⟩ := hH 1 (FreeGroup.of 0 ^ m) h ⟨fun _ ↦ g, by simpa using hg⟩
  exact ⟨g' 0, by simpa using hg'⟩

/-- In a verbally closed subgroup `H ≤ G`, every element of `H` having an `m`-th root in `G`
(`m : ℤ`) already has an `m`-th root in `H`. -/
theorem IsVerballyClosed.exists_zpow_eq {H : Subgroup G} (hH : H.IsVerballyClosed)
    (m : ℤ) {h : H} {g : G} (hg : g ^ m = (h : G)) : ∃ h' : H, h' ^ m = h := by
  obtain ⟨g', hg'⟩ := hH 1 (FreeGroup.of 0 ^ m) h ⟨fun _ ↦ g, by simpa using hg⟩
  exact ⟨g' 0, by simpa using hg'⟩

/-- The whole group `⊤` is verbally closed in `G`. -/
theorem isVerballyClosed_top : (⊤ : Subgroup G).IsVerballyClosed := fun _ w _ ⟨g, hg⟩ ↦
  ⟨fun i ↦ ⟨g i, trivial⟩, Subtype.ext (by
    have hmap := FreeGroup.map_evalWord (⊤ : Subgroup G).subtype w (fun i ↦ ⟨g i, trivial⟩)
    simpa [Function.comp_def] using hmap.trans hg)⟩

/-- The trivial subgroup `⊥` is verbally closed in `G`. -/
theorem isVerballyClosed_bot : (⊥ : Subgroup G).IsVerballyClosed := fun _ _ h _ ↦
  ⟨fun _ ↦ 1, Subsingleton.elim _ h⟩

/-- Verbal closedness is transitive along subgroup chains `H ≤ K ≤ G`. -/
theorem IsVerballyClosed.trans {H K : Subgroup G} (hHK : H ≤ K)
    (hH : (H.subgroupOf K).IsVerballyClosed) (hK : K.IsVerballyClosed) :
    H.IsVerballyClosed := by
  intro n w h ⟨g, hg⟩
  obtain ⟨gK, hgK⟩ := hK n w ⟨h.val, hHK h.property⟩ ⟨g, hg⟩
  obtain ⟨gH, hgH⟩ :=
    hH n w ⟨⟨h.val, hHK h.property⟩, h.property⟩ ⟨gK, Subtype.ext (Subtype.ext_iff.mp hgK)⟩
  refine ⟨fun i ↦ ⟨((gH i).val : G), (gH i).property⟩, Subtype.ext ?_⟩
  have h2 := FreeGroup.map_evalWord H.subtype w (fun i ↦ ⟨((gH i).val : G), (gH i).property⟩)
  have h3 := FreeGroup.map_evalWord (K.subtype.comp (H.subgroupOf K).subtype) w gH
  have h4 := congrArg (fun z : H.subgroupOf K ↦ ((z : K) : G)) hgH
  have hsub : H.subtype ∘ (fun i ↦ (⟨((gH i).val : G), (gH i).property⟩ : H)) =
      (K.subtype.comp (H.subgroupOf K).subtype) ∘ gH := by ext i; rfl
  rw [hsub] at h2
  exact h2.trans (h3.symm.trans h4)

/-- Verbal closedness is preserved by group isomorphisms. -/
theorem IsVerballyClosed.map_equiv {H : Subgroup G} (hH : H.IsVerballyClosed) (e : G ≃* G') :
    (H.map e.toMonoidHom).IsVerballyClosed := by
  intro n w ⟨x, hx⟩ ⟨g, hg⟩
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨g', hg'⟩ := hH n w ⟨y, hy⟩ ⟨e.symm ∘ g, by
    apply e.injective
    change e.toMonoidHom (FreeGroup.evalWord w (e.symm ∘ g)) = e y
    rw [FreeGroup.map_evalWord e.toMonoidHom w (e.symm ∘ g)]
    simpa [Function.comp_def] using hg⟩
  refine ⟨fun i ↦ ⟨e (g' i), mem_map_of_mem _ (g' i).property⟩, Subtype.ext ?_⟩
  have h1 := FreeGroup.map_evalWord ((H.map e.toMonoidHom).subtype) w
    (fun i ↦ ⟨e (g' i), mem_map_of_mem _ (g' i).property⟩)
  have h2 := FreeGroup.map_evalWord (e.toMonoidHom.comp H.subtype) w g'
  have h3 := congrArg (fun z : H ↦ e (z : G)) hg'
  have h4 : (e.toMonoidHom.comp H.subtype) ∘ g' =
      ((H.map e.toMonoidHom).subtype) ∘ (fun i ↦ ⟨e (g' i), mem_map_of_mem _ (g' i).property⟩) := by
    ext i; rfl
  rw [h4] at h2
  exact h1.trans (h2.symm.trans h3)

/-- A subgroup `H : Subgroup G` is **relatively algebraically closed** in `G` if every finite
system of equations `S ⊆ H[Fin n]` with coefficients in `H` that has a solution in `G` already
has a solution in `H`. -/
def IsRelAlgebraicallyClosed (H : Subgroup G) : Prop :=
  ∀ (n : ℕ) (S : Set (GX H (Fin n))),
    S.Finite → (V H.subtype S).Nonempty → (V (.id H) S).Nonempty

/-- Definitional unfolding of `Subgroup.IsRelAlgebraicallyClosed`. -/
theorem isRelAlgebraicallyClosed_def (H : Subgroup G) :
    H.IsRelAlgebraicallyClosed =
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        S.Finite → (V H.subtype S).Nonempty → (V (.id H) S).Nonempty :=
  rfl

/-- Logical equivalence unfolding `Subgroup.IsRelAlgebraicallyClosed`. -/
@[grind =]
theorem isRelAlgebraicallyClosed_iff {H : Subgroup G} :
    H.IsRelAlgebraicallyClosed ↔
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        S.Finite → (V H.subtype S).Nonempty → (V (.id H) S).Nonempty :=
  Iff.rfl

/-- Every relatively algebraically closed subgroup solves finite systems over arbitrary variable
types `X : Type*` whenever they are solvable in `G`. -/
theorem IsRelAlgebraicallyClosed.nonempty_V {H : Subgroup G} (hH : H.IsRelAlgebraicallyClosed)
    {X : Type*} {S : Set (GX H X)} (hS : S.Finite) (hv : (V H.subtype S).Nonempty) :
    (V (.id H) S).Nonempty := by
  classical
  choose T_of s'_of hs'_of using fun s : GX H X ↦ exists_finset_gx_map s
  let T : Finset X := hS.toFinset.biUnion T_of
  let e : T ≃ Fin T.card := T.equivFin
  let embed (s : GX H X) (hs : s ∈ hS.toFinset) : GX H (Fin T.card) :=
    Monoid.Coprod.map (.id H)
      (FreeGroup.map (e ∘ Set.inclusion (Finset.subset_biUnion_of_mem T_of hs))) (s'_of s)
  let S₀ : Set (GX H (Fin T.card)) :=
    { u | ∃ (s : GX H X) (hs : s ∈ hS.toFinset), embed s hs = u }
  have hS₀_fin : S₀.Finite := by
    have : S₀ = (fun p : hS.toFinset ↦ embed p.val p.property) '' Set.univ := by ext u; simp [S₀]
    rw [this]; exact Set.finite_univ.image _
  have hcompat : ∀ (s : GX H X) (hs : s ∈ hS.toFinset),
      Monoid.Coprod.map (.id H) (FreeGroup.map (Subtype.val ∘ e.symm)) (embed s hs) = s := by
    intro s hs
    simp only [embed, coprod_map_comp_map, MonoidHom.id_comp]
    have hsub : (Subtype.val ∘ e.symm) ∘ e ∘ Set.inclusion (Finset.subset_biUnion_of_mem T_of hs) =
        Subtype.val := by ext x; simp
    rw [hsub]; exact hs'_of s
  obtain ⟨v, hv⟩ := hv
  have hv₀ : (v ∘ Subtype.val ∘ e.symm) ∈ V H.subtype S₀ := by
    rw [mem_V]
    rintro _ ⟨s, hs, rfl⟩
    have hcomp : eval H.subtype (v ∘ Subtype.val ∘ e.symm) (embed s hs) = eval H.subtype v s := by
      dsimp only [embed]
      rw [eval_map_freeGroup, MonoidHom.comp_id]
      have hfn : (v ∘ Subtype.val ∘ e.symm) ∘
          (e ∘ Set.inclusion (Finset.subset_biUnion_of_mem T_of hs)) = v ∘ Subtype.val := by
        ext y; simp
      rw [hfn]
      conv_rhs => rw [← hs'_of s]
      rw [eval_map_freeGroup, MonoidHom.comp_id]
      rfl
    rw [hcomp]
    exact mem_V.mp hv s (hS.mem_toFinset.mp hs)
  obtain ⟨v₀, hv₀⟩ := hH T.card S₀ hS₀_fin ⟨_, hv₀⟩
  refine ⟨fun x ↦ if hx : x ∈ T then v₀ (e ⟨x, hx⟩) else 1, mem_V.mpr fun s hsS ↦ ?_⟩
  have hs : s ∈ hS.toFinset := hS.mem_toFinset.mpr hsS
  have heval := mem_V.mp hv₀ (embed s hs) ⟨s, hs, rfl⟩
  have hsub : ((fun x ↦ if hx : x ∈ T then v₀ (e ⟨x, hx⟩) else 1) ∘ Subtype.val ∘ e.symm) = v₀ := by
    ext i; simp [Function.comp_def, (e.symm i).property]
  conv_lhs => rw [← hcompat s hs]
  rw [eval_map_freeGroup, MonoidHom.comp_id, hsub]
  exact heval

/-- Relative algebraic closedness implies verbal closedness. -/
theorem IsRelAlgebraicallyClosed.isVerballyClosed {H : Subgroup G}
    (hH : H.IsRelAlgebraicallyClosed) : H.IsVerballyClosed := by
  intro n w h ⟨g, hg⟩
  let eqWord : GX H (Fin n) := Monoid.Coprod.inr w * (Monoid.Coprod.inl h)⁻¹
  have hgS : g ∈ V H.subtype ({eqWord} : Set (GX H (Fin n))) := by
    rw [mem_V]; rintro _ rfl; simp [eqWord, ← FreeGroup.evalWord_def, hg]
  obtain ⟨g', hg'⟩ := hH n {eqWord} (Set.finite_singleton eqWord) ⟨g, hgS⟩
  refine ⟨g', ?_⟩
  have h1 := mem_V.mp hg' eqWord rfl
  simp only [eqWord, map_mul, map_inv, eval_inr, eval_inl, MonoidHom.id_apply] at h1
  exact mul_inv_eq_one.mp h1

/-- The whole group `⊤` is relatively algebraically closed in `G`. -/
theorem isRelAlgebraicallyClosed_top : (⊤ : Subgroup G).IsRelAlgebraicallyClosed := by
  intro n S _ ⟨v, hv⟩
  refine ⟨fun i ↦ ⟨v i, trivial⟩, mem_V.mpr fun s hs ↦ Subtype.ext ?_⟩
  have hcomp : (⊤ : Subgroup G).subtype.comp (eval (.id (⊤ : Subgroup G)) fun i ↦ ⟨v i, trivial⟩) =
      eval (⊤ : Subgroup G).subtype v :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp)
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
  simpa using (DFunLike.congr_fun hcomp s).trans (mem_V.mp hv s hs)

/-- The trivial subgroup `⊥` is relatively algebraically closed in `G`. -/
theorem isRelAlgebraicallyClosed_bot : (⊥ : Subgroup G).IsRelAlgebraicallyClosed :=
  fun _ _ _ _ ↦ ⟨fun _ ↦ 1, mem_V.mpr fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A subgroup `H : Subgroup G` is **infinitely algebraically closed** in `G` if every (possibly
infinite) system of equations `S ⊆ H[Fin n]` with coefficients in `H` solvable in `G` is already
solvable in `H`. -/
def IsInfAlgebraicallyClosed (H : Subgroup G) : Prop :=
  ∀ (n : ℕ) (S : Set (GX H (Fin n))),
    (V H.subtype S).Nonempty → (V (.id H) S).Nonempty

/-- Definitional unfolding of `Subgroup.IsInfAlgebraicallyClosed`. -/
theorem isInfAlgebraicallyClosed_def (H : Subgroup G) :
    H.IsInfAlgebraicallyClosed =
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        (V H.subtype S).Nonempty → (V (.id H) S).Nonempty :=
  rfl

/-- Logical equivalence unfolding `Subgroup.IsInfAlgebraicallyClosed`. -/
@[grind =]
theorem isInfAlgebraicallyClosed_iff {H : Subgroup G} :
    H.IsInfAlgebraicallyClosed ↔
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        (V H.subtype S).Nonempty → (V (.id H) S).Nonempty :=
  Iff.rfl

/-- Infinite algebraic closedness implies relative algebraic closedness. -/
theorem IsInfAlgebraicallyClosed.isRelAlgebraicallyClosed {H : Subgroup G}
    (hH : H.IsInfAlgebraicallyClosed) : H.IsRelAlgebraicallyClosed :=
  fun n S _ hv ↦ hH n S hv

/-- Infinite algebraic closedness implies verbal closedness. -/
theorem IsInfAlgebraicallyClosed.isVerballyClosed {H : Subgroup G}
    (hH : H.IsInfAlgebraicallyClosed) : H.IsVerballyClosed :=
  hH.isRelAlgebraicallyClosed.isVerballyClosed

/-- The whole group `⊤` is infinitely algebraically closed in `G`. -/
theorem isInfAlgebraicallyClosed_top : (⊤ : Subgroup G).IsInfAlgebraicallyClosed := by
  intro n S ⟨v, hv⟩
  refine ⟨fun i ↦ ⟨v i, trivial⟩, mem_V.mpr fun s hs ↦ Subtype.ext ?_⟩
  have hcomp : (⊤ : Subgroup G).subtype.comp (eval (.id (⊤ : Subgroup G)) fun i ↦ ⟨v i, trivial⟩) =
      eval (⊤ : Subgroup G).subtype v :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp)
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
  simpa using (DFunLike.congr_fun hcomp s).trans (mem_V.mp hv s hs)

/-- The trivial subgroup `⊥` is infinitely algebraically closed in `G`. -/
theorem isInfAlgebraicallyClosed_bot : (⊥ : Subgroup G).IsInfAlgebraicallyClosed :=
  fun _ _ _ ↦ ⟨fun _ ↦ 1, mem_V.mpr fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A subgroup `H : Subgroup G` is a **retract** of `G` if there is a group homomorphism
`r : G →* H` left-inverse to the inclusion `H.subtype : H →* G`. -/
@[to_additive /-- An additive subgroup `H : AddSubgroup G` is a **retract** of `G` if there is
an additive homomorphism `r : G →+ H` left-inverse to the inclusion `H.subtype : H →+ G`. -/]
def IsRetract (H : Subgroup G) : Prop :=
  ∃ r : G →* H, r.comp H.subtype = MonoidHom.id H

/-- Definitional unfolding of `Subgroup.IsRetract`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.IsRetract`. -/]
theorem isRetract_def (H : Subgroup G) :
    H.IsRetract = ∃ r : G →* H, r.comp H.subtype = MonoidHom.id H :=
  rfl

/-- Logical equivalence unfolding `Subgroup.IsRetract`. -/
@[to_additive /-- Logical equivalence unfolding `AddSubgroup.IsRetract`. -/, grind =]
theorem isRetract_iff {H : Subgroup G} :
    H.IsRetract ↔ ∃ r : G →* H, r.comp H.subtype = MonoidHom.id H :=
  Iff.rfl

/-- Elementwise characterization of `Subgroup.IsRetract`. -/
@[to_additive /-- Elementwise characterization of `AddSubgroup.IsRetract`. -/]
theorem isRetract_iff_forall {H : Subgroup G} :
    H.IsRetract ↔ ∃ r : G →* H, ∀ h : H, r h = h :=
  exists_congr fun _ ↦ MonoidHom.ext_iff

/-- The whole group `⊤` is a retract of `G`. -/
@[to_additive /-- The whole additive group `⊤` is a retract of `G`. -/]
theorem isRetract_top : (⊤ : Subgroup G).IsRetract :=
  ⟨Subgroup.topEquiv.symm.toMonoidHom, by ext x; rfl⟩

/-- The trivial subgroup `⊥` is a retract of `G`. -/
@[to_additive /-- The trivial additive subgroup `⊥` is a retract of `G`. -/]
theorem isRetract_bot : (⊥ : Subgroup G).IsRetract :=
  ⟨1, by ext ⟨x, hx⟩; exact (Subgroup.mem_bot.mp hx).symm⟩

/-- Retractness is preserved by group isomorphisms. -/
@[to_additive /-- Retractness is preserved by additive group isomorphisms. -/]
theorem IsRetract.map_equiv {H : Subgroup G} (hH : H.IsRetract) (e : G ≃* G') :
    (H.map e.toMonoidHom).IsRetract := by
  obtain ⟨r, hr⟩ := hH
  let eH : H ≃* H.map e.toMonoidHom := MulEquiv.subgroupMap e H
  refine ⟨eH.toMonoidHom.comp (r.comp e.symm.toMonoidHom), ?_⟩
  ext ⟨x, hx⟩
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  have hry : r y = ⟨y, hy⟩ := DFunLike.congr_fun hr ⟨y, hy⟩
  change (eH (r (e.symm (e y))) : G') = e y
  rw [e.symm_apply_apply, hry]
  rfl

/-- Retractness is preserved across subgroup chains `H ≤ K ≤ G`. -/
@[to_additive /-- Retractness is preserved across additive subgroup chains `H ≤ K ≤ G`. -/]
theorem IsRetract.trans {H K : Subgroup G} (hHK : H ≤ K)
    (hH : (H.subgroupOf K).IsRetract) (hK : K.IsRetract) : H.IsRetract := by
  obtain ⟨rH, hrH⟩ := hH
  obtain ⟨rK, hrK⟩ := hK
  let r : G →* H :=
    { toFun := fun g ↦ ⟨(rH (rK g)).val, (rH (rK g)).property⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp }
  refine ⟨r, ?_⟩
  ext ⟨h, hh⟩
  have h1 : rK h = ⟨h, hHK hh⟩ := DFunLike.congr_fun hrK ⟨h, hHK hh⟩
  have h2 : rH ⟨h, hHK hh⟩ = ⟨⟨h, hHK hh⟩, hh⟩ := DFunLike.congr_fun hrH ⟨⟨h, hHK hh⟩, hh⟩
  change (((rH (rK h)).val : G)) = h
  rw [h1, h2]

/-- Every retract solves systems over arbitrary variable alphabets `X : Type*` whenever they are
solvable in `G`. -/
theorem IsRetract.nonempty_V {H : Subgroup G} (hH : H.IsRetract) {X : Type*}
    {S : Set (GX H X)} (hv : (V H.subtype S).Nonempty) : (V (.id H) S).Nonempty := by
  obtain ⟨r, hr⟩ := hH
  obtain ⟨v, hv⟩ := hv
  refine ⟨r ∘ v, mem_V.mpr fun s hs ↦ ?_⟩
  have h1 := DFunLike.congr_fun (MonoidHom.comp_eval r (ι := H.subtype) (v := v)) s
  rw [hr] at h1
  rw [← h1, MonoidHom.comp_apply, mem_V.mp hv s hs, map_one]

/-- Every retract is infinitely algebraically closed. -/
theorem IsRetract.isInfAlgebraicallyClosed {H : Subgroup G} (hH : H.IsRetract) :
    H.IsInfAlgebraicallyClosed :=
  fun _ _ hv ↦ hH.nonempty_V hv

/-- Every retract is relatively algebraically closed. -/
theorem IsRetract.isRelAlgebraicallyClosed {H : Subgroup G} (hH : H.IsRetract) :
    H.IsRelAlgebraicallyClosed :=
  hH.isInfAlgebraicallyClosed.isRelAlgebraicallyClosed

/-- Every retract is verbally closed. -/
theorem IsRetract.isVerballyClosed {H : Subgroup G} (hH : H.IsRetract) :
    H.IsVerballyClosed :=
  hH.isRelAlgebraicallyClosed.isVerballyClosed

/-- When `H` itself is equationally Noetherian (`IsEquationallyNoetherian (MonoidHom.id H)`),
relative algebraic closedness of `H` in `G` implies infinite algebraic closedness of `H` in `G`. -/
theorem IsRelAlgebraicallyClosed.isInfAlgebraicallyClosed_of_isEquationallyNoetherian
    {H : Subgroup G} (hH : H.IsRelAlgebraicallyClosed)
    (hEN : IsEquationallyNoetherian (MonoidHom.id H)) :
    H.IsInfAlgebraicallyClosed := by
  intro n S ⟨v, hv⟩
  obtain ⟨S₀, hS₀sub, hS₀fin, hVeq⟩ := hEN.exists_finite S
  obtain ⟨v₀, hv₀⟩ := hH n S₀ hS₀fin ⟨v, V_antitone H.subtype hS₀sub hv⟩
  exact ⟨v₀, hVeq ▸ hv₀⟩

/-- When `H` is equationally Noetherian over itself, relative algebraic closedness and infinite
algebraic closedness coincide. -/
theorem isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_isEquationallyNoetherian
    {H : Subgroup G} (hEN : IsEquationallyNoetherian (MonoidHom.id H)) :
    H.IsRelAlgebraicallyClosed ↔ H.IsInfAlgebraicallyClosed :=
  ⟨fun h ↦ h.isInfAlgebraicallyClosed_of_isEquationallyNoetherian hEN,
    IsInfAlgebraicallyClosed.isRelAlgebraicallyClosed⟩

/-- When the ambient group `G` is equationally Noetherian (`IsEquationallyNoetherian (.id G)`),
every subgroup `H ≤ G` inherits `IsEquationallyNoetherian (.id H)`, so relative algebraic
closedness and infinite algebraic closedness coincide for every subgroup of `G`. -/
theorem isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_isEquationallyNoetherian_ambient
    {H : Subgroup G} (hEN : IsEquationallyNoetherian (MonoidHom.id G)) :
    H.IsRelAlgebraicallyClosed ↔ H.IsInfAlgebraicallyClosed := by
  have hSub : IsEquationallyNoetherian H.subtype :=
    (hEN.comp H.subtype : IsEquationallyNoetherian ((MonoidHom.id G).comp H.subtype))
  have hH : IsEquationallyNoetherian (MonoidHom.id H) :=
    hSub.of_injective ⟨H.subtype, fun _ ↦ rfl⟩ H.subtype_injective
  exact isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_isEquationallyNoetherian hH

/-- In any commutative group `G`, relative algebraic closedness and infinite algebraic closedness
coincide for every subgroup `H ≤ G`. -/
theorem isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_commGroup
    {A : Type*} [CommGroup A] (H : Subgroup A) :
    H.IsRelAlgebraicallyClosed ↔ H.IsInfAlgebraicallyClosed :=
  isRelAlgebraicallyClosed_iff_isInfAlgebraicallyClosed_of_isEquationallyNoetherian
    (isEquationallyNoetherian_of_commGroup (MonoidHom.id H))

/-- In any finite group `G`, a subgroup `H ≤ G` is relatively algebraically closed if and only if
it is a retract of `G`. -/
theorem isRelAlgebraicallyClosed_iff_isRetract_of_finite [Finite G] (H : Subgroup G) :
    H.IsRelAlgebraicallyClosed ↔ H.IsRetract := by
  refine ⟨fun hH ↦ ?_, IsRetract.isRelAlgebraicallyClosed⟩
  let mulEqs : Set (GX H G) :=
    { s | ∃ a b : G,
      s = Monoid.Coprod.inr (FreeGroup.of a * FreeGroup.of b) *
        (Monoid.Coprod.inr (FreeGroup.of (a * b)))⁻¹ }
  let fixEqs : Set (GX H G) :=
    { s | ∃ h : H, s = Monoid.Coprod.inr (FreeGroup.of (h : G)) * (Monoid.Coprod.inl h)⁻¹ }
  let S : Set (GX H G) := mulEqs ∪ fixEqs
  have hS_fin : S.Finite := by
    refine Set.Finite.union ?_ ?_
    · have : mulEqs = (fun p : G × G ↦
          Monoid.Coprod.inr (FreeGroup.of p.1 * FreeGroup.of p.2) *
            (Monoid.Coprod.inr (FreeGroup.of (p.1 * p.2)))⁻¹) '' Set.univ := by
        ext s
        simp only [mulEqs, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.exists]
        exact exists₂_congr fun _ _ ↦ eq_comm
      rw [this]; exact Set.finite_univ.image _
    · have : fixEqs = (fun h : H ↦
          Monoid.Coprod.inr (FreeGroup.of (h : G)) * (Monoid.Coprod.inl h)⁻¹) '' Set.univ := by
        ext s
        simp only [fixEqs, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
        exact exists_congr fun _ ↦ eq_comm
      rw [this]; exact Set.finite_univ.image _
  have hid : (id : G → G) ∈ V H.subtype S := by
    rw [mem_V]; rintro s (⟨a, b, rfl⟩ | ⟨h, rfl⟩) <;> simp
  obtain ⟨rFun, hrFun⟩ := hH.nonempty_V hS_fin ⟨id, hid⟩
  have hmul : ∀ a b : G, rFun (a * b) = rFun a * rFun b := fun a b ↦ by
    have h1 := mem_V.mp hrFun _ (Or.inl ⟨a, b, rfl⟩)
    simp only [map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of] at h1
    exact (mul_inv_eq_one.mp h1).symm
  have hfix : ∀ h : H, rFun h = h := fun h ↦ by
    have h1 := mem_V.mp hrFun _ (Or.inr ⟨h, rfl⟩)
    simp only [map_mul, map_inv, eval_inr, FreeGroup.lift_apply_of, eval_inl,
      MonoidHom.id_apply] at h1
    exact mul_inv_eq_one.mp h1
  refine ⟨MonoidHom.mk' rFun hmul, ?_⟩
  ext h; exact congrArg Subtype.val (hfix h)

end Predicates

end Subgroup

/-! ### 2. Homomorphism Predicates and Strongly Verbally Closed Groups -/

namespace MonoidHom

section HomPredicates

variable {H G : Type*} [Group H] [Group G]

/-- A group homomorphism `ι : H →* G` is **verbally closed** if every word equation
`w(x₁, …, xₙ) = ι h` (`w : FreeGroup (Fin n)`, `h : H`) solvable in `G` is already solvable in
`H`. -/
def IsVerballyClosed (ι : H →* G) : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
    (∃ g : Fin n → G, FreeGroup.evalWord w g = ι h) →
    ∃ h' : Fin n → H, FreeGroup.evalWord w h' = h

/-- Definitional unfolding of `MonoidHom.IsVerballyClosed`. -/
theorem isVerballyClosed_def (ι : H →* G) :
    ι.IsVerballyClosed =
      ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
        (∃ g : Fin n → G, FreeGroup.evalWord w g = ι h) →
        ∃ h' : Fin n → H, FreeGroup.evalWord w h' = h :=
  rfl

/-- Logical equivalence unfolding `MonoidHom.IsVerballyClosed`. -/
@[grind =]
theorem isVerballyClosed_iff {ι : H →* G} :
    ι.IsVerballyClosed ↔
      ∀ (n : ℕ) (w : FreeGroup (Fin n)) (h : H),
        (∃ g : Fin n → G, FreeGroup.evalWord w g = ι h) →
        ∃ h' : Fin n → H, FreeGroup.evalWord w h' = h :=
  Iff.rfl

/-- A homomorphism `ι : H →* G` is **relatively algebraically closed** if every finite system
`S ⊆ H[Fin n]` solvable in `G` (via `ι`) is already solvable in `H`. -/
def IsRelAlgebraicallyClosed (ι : H →* G) : Prop :=
  ∀ (n : ℕ) (S : Set (GX H (Fin n))),
    S.Finite → (V ι S).Nonempty → (V (.id H) S).Nonempty

/-- Definitional unfolding of `MonoidHom.IsRelAlgebraicallyClosed`. -/
theorem isRelAlgebraicallyClosed_def (ι : H →* G) :
    ι.IsRelAlgebraicallyClosed =
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        S.Finite → (V ι S).Nonempty → (V (.id H) S).Nonempty :=
  rfl

/-- Logical equivalence unfolding `MonoidHom.IsRelAlgebraicallyClosed`. -/
@[grind =]
theorem isRelAlgebraicallyClosed_iff {ι : H →* G} :
    ι.IsRelAlgebraicallyClosed ↔
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        S.Finite → (V ι S).Nonempty → (V (.id H) S).Nonempty :=
  Iff.rfl

/-- A homomorphism `ι : H →* G` is **infinitely algebraically closed** if every (possibly infinite)
system `S ⊆ H[Fin n]` solvable in `G` (via `ι`) is already solvable in `H`. -/
def IsInfAlgebraicallyClosed (ι : H →* G) : Prop :=
  ∀ (n : ℕ) (S : Set (GX H (Fin n))),
    (V ι S).Nonempty → (V (.id H) S).Nonempty

/-- Definitional unfolding of `MonoidHom.IsInfAlgebraicallyClosed`. -/
theorem isInfAlgebraicallyClosed_def (ι : H →* G) :
    ι.IsInfAlgebraicallyClosed =
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        (V ι S).Nonempty → (V (.id H) S).Nonempty :=
  rfl

/-- Logical equivalence unfolding `MonoidHom.IsInfAlgebraicallyClosed`. -/
@[grind =]
theorem isInfAlgebraicallyClosed_iff {ι : H →* G} :
    ι.IsInfAlgebraicallyClosed ↔
      ∀ (n : ℕ) (S : Set (GX H (Fin n))),
        (V ι S).Nonempty → (V (.id H) S).Nonempty :=
  Iff.rfl

/-- A homomorphism `ι : H →* G` is a **retract** (section) if there exists `r : G →* H` with
`r.comp ι = MonoidHom.id H`. -/
def IsRetract (ι : H →* G) : Prop :=
  ∃ r : G →* H, r.comp ι = MonoidHom.id H

/-- Definitional unfolding of `MonoidHom.IsRetract`. -/
theorem isRetract_def (ι : H →* G) :
    ι.IsRetract = ∃ r : G →* H, r.comp ι = MonoidHom.id H :=
  rfl

/-- Logical equivalence unfolding `MonoidHom.IsRetract`. -/
@[grind =]
theorem isRetract_iff {ι : H →* G} :
    ι.IsRetract ↔ ∃ r : G →* H, r.comp ι = MonoidHom.id H :=
  Iff.rfl

/-- Any homomorphism admitting a retraction is injective. -/
theorem IsRetract.injective {ι : H →* G} (hι : ι.IsRetract) : Function.Injective ι := by
  obtain ⟨r, hr⟩ := hι
  exact Function.HasLeftInverse.injective ⟨r, DFunLike.congr_fun hr⟩

/-- An injective homomorphism `ι : H →* G` is verbally closed iff `ι.range` is verbally closed
in `G`. -/
theorem isVerballyClosed_iff_range {ι : H →* G} (hι : Function.Injective ι) :
    ι.IsVerballyClosed ↔ ι.range.IsVerballyClosed := by
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  constructor
  · intro h n w ⟨x, hx⟩ ⟨g, hg⟩
    obtain ⟨h0, rfl⟩ := hx
    obtain ⟨h', hh'⟩ := h n w h0 ⟨g, hg⟩
    refine ⟨fun i ↦ e (h' i), ?_⟩
    have hm := FreeGroup.map_evalWord e.toMonoidHom w h'
    change FreeGroup.evalWord w (e.toMonoidHom ∘ h') = e h0
    rw [← hm, hh']
    rfl
  · intro h n w h0 ⟨g, hg⟩
    have hrg : ι h0 ∈ ι.range := ⟨h0, rfl⟩
    obtain ⟨g', hg'⟩ := h n w ⟨ι h0, hrg⟩ ⟨g, hg⟩
    refine ⟨fun i ↦ e.symm (g' i), ?_⟩
    have hm := FreeGroup.map_evalWord e.symm.toMonoidHom w g'
    have hs : e.symm ⟨ι h0, hrg⟩ = h0 := by apply e.injective; rw [e.apply_symm_apply]; rfl
    simpa [Function.comp_def, hg', hs] using hm.symm

/-- An injective homomorphism `ι : H →* G` is relatively algebraically closed iff `ι.range` is
relatively algebraically closed in `G`. -/
theorem isRelAlgebraicallyClosed_iff_range {ι : H →* G} (hι : Function.Injective ι) :
    ι.IsRelAlgebraicallyClosed ↔ ι.range.IsRelAlgebraicallyClosed := by
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  have hιe : ι.range.subtype.comp e.toMonoidHom = ι := by ext; rfl
  constructor
  · intro h n S' hS'
    rw [← coprod_map_mulEquiv_image e S']
    exact (nonempty_V_of_mulEquiv e hιe _).mp (h n _ (hS'.image _))
  · intro h n S hS
    exact (nonempty_V_of_mulEquiv e hιe S).mpr (h n _ (hS.image _))

/-- An injective homomorphism `ι : H →* G` is infinitely algebraically closed iff `ι.range` is
infinitely algebraically closed in `G`. -/
theorem isInfAlgebraicallyClosed_iff_range {ι : H →* G} (hι : Function.Injective ι) :
    ι.IsInfAlgebraicallyClosed ↔ ι.range.IsInfAlgebraicallyClosed := by
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  have hιe : ι.range.subtype.comp e.toMonoidHom = ι := by ext; rfl
  constructor
  · intro h n S'
    rw [← coprod_map_mulEquiv_image e S']
    exact (nonempty_V_of_mulEquiv e hιe _).mp (h n _)
  · intro h n S
    exact (nonempty_V_of_mulEquiv e hιe S).mpr (h n _)

/-- An injective homomorphism `ι : H →* G` is a retract iff `ι.range` is a retract of `G`. -/
theorem isRetract_iff_range {ι : H →* G} (hι : Function.Injective ι) :
    ι.IsRetract ↔ ι.range.IsRetract := by
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨e.toMonoidHom.comp r, ?_⟩
    ext ⟨y, h, rfl⟩
    have hrh : r (ι h) = h := DFunLike.congr_fun hr h
    change ι (r (ι h)) = ι h
    rw [hrh]
  · rintro ⟨r, hr⟩
    refine ⟨e.symm.toMonoidHom.comp r, ?_⟩
    ext h
    have hrh : r (ι h) = e h := DFunLike.congr_fun hr (e h)
    simp [e, hrh]

/-- `H.subtype : H →* G` is verbally closed iff `H` is verbally closed in `G`. -/
@[simp]
theorem isVerballyClosed_subtype_iff (H : Subgroup G) :
    H.subtype.IsVerballyClosed ↔ H.IsVerballyClosed := by
  rw [isVerballyClosed_iff_range H.subtype_injective, Subgroup.range_subtype]

/-- `H.subtype : H →* G` is relatively algebraically closed iff `H` is relatively
algebraically closed in `G`. -/
@[simp]
theorem isRelAlgebraicallyClosed_subtype_iff (H : Subgroup G) :
    H.subtype.IsRelAlgebraicallyClosed ↔ H.IsRelAlgebraicallyClosed := by
  rw [isRelAlgebraicallyClosed_iff_range H.subtype_injective, Subgroup.range_subtype]

/-- `H.subtype : H →* G` is infinitely algebraically closed iff `H` is infinitely algebraically
closed in `G`. -/
@[simp]
theorem isInfAlgebraicallyClosed_subtype_iff (H : Subgroup G) :
    H.subtype.IsInfAlgebraicallyClosed ↔ H.IsInfAlgebraicallyClosed := by
  rw [isInfAlgebraicallyClosed_iff_range H.subtype_injective, Subgroup.range_subtype]

/-- `H.subtype : H →* G` is a retract iff `H` is a retract of `G`. -/
@[simp]
theorem isRetract_subtype_iff (H : Subgroup G) :
    H.subtype.IsRetract ↔ H.IsRetract := by
  rw [isRetract_iff_range H.subtype_injective, Subgroup.range_subtype]

/-- Implication chain for homomorphisms: `IsRetract → IsInfAlgebraicallyClosed`. -/
theorem IsRetract.isInfAlgebraicallyClosed {ι : H →* G} (hι : ι.IsRetract) :
    ι.IsInfAlgebraicallyClosed :=
  (isInfAlgebraicallyClosed_iff_range hι.injective).mpr
    ((isRetract_iff_range hι.injective).mp hι).isInfAlgebraicallyClosed

/-- Implication chain for homomorphisms: `IsInfAlgebraicallyClosed → IsRelAlgebraicallyClosed`. -/
theorem IsInfAlgebraicallyClosed.isRelAlgebraicallyClosed {ι : H →* G}
    (hι : ι.IsInfAlgebraicallyClosed) : ι.IsRelAlgebraicallyClosed :=
  fun n S _ hv ↦ hι n S hv

/-- Implication chain for homomorphisms: `IsRelAlgebraicallyClosed → IsVerballyClosed`. -/
theorem IsRelAlgebraicallyClosed.isVerballyClosed {ι : H →* G}
    (hι : ι.IsRelAlgebraicallyClosed) : ι.IsVerballyClosed := by
  intro n w h ⟨g, hg⟩
  let eqWord : GX H (Fin n) := Monoid.Coprod.inr w * (Monoid.Coprod.inl h)⁻¹
  have hgS : g ∈ V ι ({eqWord} : Set (GX H (Fin n))) := by
    rw [mem_V]; rintro _ rfl; simp [eqWord, ← FreeGroup.evalWord_def, hg]
  obtain ⟨g', hg'⟩ := hι n {eqWord} (Set.finite_singleton eqWord) ⟨g, hgS⟩
  refine ⟨g', ?_⟩
  have h1 := mem_V.mp hg' eqWord rfl
  simp only [eqWord, map_mul, map_inv, eval_inr, eval_inl, MonoidHom.id_apply] at h1
  exact mul_inv_eq_one.mp h1

/-- Verbal closedness pulls back along left composition: if `f.comp ι` is verbally closed, then
`ι` is verbally closed. -/
theorem IsVerballyClosed.of_comp_left {K : Type*} [Group K] {ι : H →* G} {f : G →* K}
    (hfι : (f.comp ι).IsVerballyClosed) : ι.IsVerballyClosed := by
  intro n w h ⟨g, hg⟩
  refine hfι n w h ⟨f ∘ g, ?_⟩
  rw [← FreeGroup.map_evalWord f w g, hg]
  rfl

end HomPredicates

end MonoidHom

namespace Group

/-- An abstract group `H : Type u` is **strongly verbally closed** (Myasnikov–Roman'kov, Mazhuga)
if for every group `G : Type u` in the same universe and every injective verbally closed
homomorphism `ι : H →* G`, `ι` is relatively algebraically closed. -/
def IsStronglyVerballyClosed (H : Type u) [Group H] : Prop :=
  ∀ (G : Type u) [Group G] (ι : H →* G),
    Function.Injective ι → ι.IsVerballyClosed → ι.IsRelAlgebraicallyClosed

/-- Definitional unfolding of `Group.IsStronglyVerballyClosed`. -/
theorem isStronglyVerballyClosed_def (H : Type u) [Group H] :
    IsStronglyVerballyClosed H =
      ∀ (G : Type u) [Group G] (ι : H →* G),
        Function.Injective ι → ι.IsVerballyClosed → ι.IsRelAlgebraicallyClosed :=
  rfl

/-- Logical equivalence unfolding `Group.IsStronglyVerballyClosed`. -/
@[grind =]
theorem isStronglyVerballyClosed_iff {H : Type u} [Group H] :
    IsStronglyVerballyClosed H ↔
      ∀ (G : Type u) [Group G] (ι : H →* G),
        Function.Injective ι → ι.IsVerballyClosed → ι.IsRelAlgebraicallyClosed :=
  Iff.rfl

/-- Subgroup formulation of `Group.IsStronglyVerballyClosed`: every isomorphic copy `K ≤ G`
(`G : Type u`) that is verbally closed in `G` is relatively algebraically closed in `G`. -/
theorem isStronglyVerballyClosed_iff_subgroup {H : Type u} [Group H] :
    IsStronglyVerballyClosed H ↔
      ∀ (G : Type u) [Group G] (K : Subgroup G),
        Nonempty (H ≃* K) → K.IsVerballyClosed → K.IsRelAlgebraicallyClosed := by
  constructor
  · intro hH G _ K ⟨e⟩ hK
    let ι : H →* G := K.subtype.comp e.toMonoidHom
    have hι : Function.Injective ι := K.subtype_injective.comp e.injective
    have hι_range : ι.range = K := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ e.surjective,
        Subgroup.map_top, Subgroup.range_subtype]
    have hvc : ι.IsVerballyClosed := (MonoidHom.isVerballyClosed_iff_range hι).mpr (hι_range ▸ hK)
    have hrac := hH G ι hι hvc
    rwa [MonoidHom.isRelAlgebraicallyClosed_iff_range hι, hι_range] at hrac
  · intro h G _ ι hι hvc
    rw [MonoidHom.isRelAlgebraicallyClosed_iff_range hι]
    rw [MonoidHom.isVerballyClosed_iff_range hι] at hvc
    exact h G ι.range ⟨MonoidHom.ofInjective hι⟩ hvc

/-- **Downward Löwenheim–Skolem for strongly verbally closed groups**: if `H : Type u` is strongly
verbally closed, then every injective verbally closed embedding `ι : H →* G` into an overgroup
`G : Type v` in *any* universe `v` is relatively algebraically closed, proved via the canonical
finitely generated quotient `GX H (Fin n) ⧸ (eval ι v).ker : Type u`. -/
theorem IsStronglyVerballyClosed.isRelAlgebraicallyClosed_of_inj {H : Type u} [Group H]
    (hH : IsStronglyVerballyClosed H) {G : Type v} [Group G] (ι : H →* G)
    (hι : Function.Injective ι) (hvc : ι.IsVerballyClosed) :
    ι.IsRelAlgebraicallyClosed := by
  intro n S hS ⟨v, hv⟩
  let φ : GX H (Fin n) →* G := eval ι v
  let G₀ : Type u := GX H (Fin n) ⧸ φ.ker
  let π : GX H (Fin n) →* G₀ := QuotientGroup.mk' φ.ker
  let ι₀ : H →* G₀ := π.comp Monoid.Coprod.inl
  let kLift : G₀ →* G := QuotientGroup.kerLift φ
  have hkLift_inj : Function.Injective kLift := QuotientGroup.kerLift_injective φ
  have hkLift_comp : kLift.comp π = φ :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ rfl) (FreeGroup.ext_hom _ _ fun _ ↦ rfl)
  have hkLift_ι₀ : kLift.comp ι₀ = ι := by
    ext h
    simpa [ι₀, φ] using DFunLike.congr_fun hkLift_comp (Monoid.Coprod.inl h)
  have hι₀ : Function.Injective ι₀ := fun a b hab ↦ hι (by
    rw [← DFunLike.congr_fun hkLift_ι₀ a, ← DFunLike.congr_fun hkLift_ι₀ b]
    exact congrArg kLift hab)
  have hι₀_vc : ι₀.IsVerballyClosed := by
    intro k w h ⟨g₀, hg₀⟩
    refine hvc k w h ⟨kLift ∘ g₀, ?_⟩
    rw [← FreeGroup.map_evalWord kLift w g₀, hg₀]
    exact DFunLike.congr_fun hkLift_ι₀ h
  let v₀ : Fin n → G₀ := fun i ↦ π (Monoid.Coprod.inr (FreeGroup.of i))
  have hv₀_lift : kLift ∘ v₀ = v := by
    ext i
    simpa [v₀, φ] using DFunLike.congr_fun hkLift_comp (Monoid.Coprod.inr (FreeGroup.of i))
  have hv₀ : v₀ ∈ V ι₀ S := by
    rw [mem_V]
    intro s hs
    apply hkLift_inj
    rw [map_one]
    have hcomp : kLift.comp (eval ι₀ v₀) = eval ι v := by
      rw [MonoidHom.comp_eval, hkLift_ι₀, hv₀_lift]
    change (kLift.comp (eval ι₀ v₀)) s = 1
    rw [hcomp]
    exact mem_V.mp hv s hs
  exact hH G₀ ι₀ hι₀ hι₀_vc n S hS ⟨v₀, hv₀⟩

/-- Subgroup corollary of downward Löwenheim–Skolem: if `H : Type u` is strongly verbally closed,
then every isomorphic subgroup `K ≤ G` (`G : Type v`) that is verbally closed in `G` is
relatively algebraically closed in `G`. -/
theorem IsStronglyVerballyClosed.subgroup_isRelAlgebraicallyClosed {H : Type u} [Group H]
    (hH : IsStronglyVerballyClosed H) {G : Type v} [Group G] (K : Subgroup G)
    (e : H ≃* K) (hK : K.IsVerballyClosed) : K.IsRelAlgebraicallyClosed := by
  let ι : H →* G := K.subtype.comp e.toMonoidHom
  have hι : Function.Injective ι := K.subtype_injective.comp e.injective
  have hι_range : ι.range = K := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top_of_surjective _ e.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  have hvc : ι.IsVerballyClosed := (MonoidHom.isVerballyClosed_iff_range hι).mpr (hι_range ▸ hK)
  have hrac := hH.isRelAlgebraicallyClosed_of_inj ι hι hvc
  rwa [MonoidHom.isRelAlgebraicallyClosed_iff_range hι, hι_range] at hrac

/-- Transport of `Group.IsStronglyVerballyClosed` across group isomorphisms. -/
theorem IsStronglyVerballyClosed.of_mulEquiv {H : Type u} {H' : Type v} [Group H] [Group H']
    (hH : IsStronglyVerballyClosed H) (e : H ≃* H') : IsStronglyVerballyClosed H' := by
  intro G _ ι hι hvc
  let ι' : H →* G := ι.comp e.toMonoidHom
  have hι' : Function.Injective ι' := hι.comp e.injective
  have hvc' : ι'.IsVerballyClosed := by
    intro n w h ⟨g, hg⟩
    obtain ⟨h', hh'⟩ := hvc n w (e h) ⟨g, hg⟩
    refine ⟨fun i ↦ e.symm (h' i), ?_⟩
    have hm := FreeGroup.map_evalWord e.symm.toMonoidHom w h'
    simpa [Function.comp_def, hh'] using hm.symm
  have hrac' := hH.isRelAlgebraicallyClosed_of_inj ι' hι' hvc'
  intro n S hS ⟨v, hv⟩
  let S' : Set (GX H (Fin n)) := Monoid.Coprod.map e.symm.toMonoidHom (FreeGroup.map id) '' S
  have hιe : ι'.comp e.symm.toMonoidHom = ι := by ext x; simp [ι']
  obtain ⟨v₀, hv₀⟩ := hrac' n S' (hS.image _) ⟨v, mem_V.mpr (by
    rintro _ ⟨s, hs, rfl⟩
    rw [eval_map_freeGroup, hιe]
    exact mem_V.mp hv s hs)⟩
  refine ⟨e ∘ v₀, mem_V.mpr fun s hs ↦ ?_⟩
  have heq : eval (.id H') (e ∘ v₀) s =
      e (eval (.id H) v₀ (Monoid.Coprod.map e.symm.toMonoidHom (FreeGroup.map id) s)) := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have h : e.symm.toMonoidHom.comp (eval (.id H') (e ∘ v₀)) =
        (eval (.id H) v₀).comp (Monoid.Coprod.map e.symm.toMonoidHom (FreeGroup.map id)) :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun x ↦ by simp)
        (FreeGroup.ext_hom _ _ fun x ↦ by simp [FreeGroup.map.of])
    exact DFunLike.congr_fun h s
  rw [heq, mem_V.mp hv₀ _ ⟨s, hs, rfl⟩, map_one]

end Group

namespace Subgroup

/-! ### 3. KMM's Criterion, Abelianization Injectivity, and Retract Characterizations -/

section KMM

variable {G : Type*} [Group G]

/-- **KMM's criterion (Klyachko–Miroshnichenko–Myasnikov / Myasnikov–Roman'kov)**: if `H ≤ G` is
relatively algebraically closed in `G` and equationally Noetherian over itself
(`IsEquationallyNoetherian (.id H)`), then for every finite tuple `a : Fin m → G`, `H` is a
retract of the finitely generated extension `K = H ⊔ Subgroup.closure (Set.range a)`, proved via
`S = (eval H.subtype a).ker`. -/
theorem IsRelAlgebraicallyClosed.isRetract_of_isEquationallyNoetherian {H : Subgroup G}
    (hH : H.IsRelAlgebraicallyClosed) (hEN : IsEquationallyNoetherian (MonoidHom.id H))
    {m : ℕ} (a : Fin m → G) :
    (H.subgroupOf (H ⊔ Subgroup.closure (Set.range a))).IsRetract := by
  let K : Subgroup G := H ⊔ Subgroup.closure (Set.range a)
  let φ : GX H (Fin m) →* G := eval H.subtype a
  have hrange : φ.range = K := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      induction w using Monoid.Coprod.induction_on with
      | inl h => rw [eval_inl]; exact Subgroup.mem_sup_left h.property
      | inr u =>
        refine Subgroup.mem_sup_right ?_
        simp only [φ, eval_inr]
        induction u using FreeGroup.induction_on with
        | one => simp
        | of i =>
          simp only [FreeGroup.lift_apply_of]
          exact Subgroup.subset_closure ⟨i, rfl⟩
        | inv_of i =>
          simp only [map_inv, FreeGroup.lift_apply_of]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
        | mul u₁ u₂ hu₁ hu₂ => simpa only [map_mul] using Subgroup.mul_mem _ hu₁ hu₂
      | mul w₁ w₂ hw₁ hw₂ => simpa only [map_mul] using K.mul_mem hw₁ hw₂
    · refine sup_le (fun x hx ↦ ⟨Monoid.Coprod.inl ⟨x, hx⟩, by simp [φ]⟩) ?_
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Monoid.Coprod.inr (FreeGroup.of i), by simp [φ, FreeGroup.lift_apply_of]⟩
  let S : Set (GX H (Fin m)) := (φ.ker : Set (GX H (Fin m)))
  have ha : a ∈ V H.subtype S := mem_V.mpr fun _ hw ↦ hw
  obtain ⟨S₀, hS₀sub, hS₀fin, hVeq⟩ := hEN.exists_finite S
  obtain ⟨v₀, hv₀⟩ := hH m S₀ hS₀fin ⟨a, V_antitone H.subtype hS₀sub ha⟩
  have hker : φ.ker ≤ (eval (.id H) v₀).ker := fun w hw ↦ mem_V.mp (hVeq ▸ hv₀) w hw
  let φK : GX H (Fin m) →* K := φ.codRestrict K fun w ↦ hrange ▸ ⟨w, rfl⟩
  have hφK_surj : Function.Surjective φK := by
    rintro ⟨x, hx⟩
    rw [← hrange] at hx
    obtain ⟨w, rfl⟩ := hx
    exact ⟨w, rfl⟩
  let qEquiv : (GX H (Fin m) ⧸ φK.ker) ≃* K :=
    QuotientGroup.quotientKerEquivOfSurjective φK hφK_surj
  let qLift : (GX H (Fin m) ⧸ φK.ker) →* H :=
    QuotientGroup.lift φK.ker (eval (.id H) v₀) fun _ hw ↦ hker (Subtype.ext_iff.mp hw)
  let r : K →* H := qLift.comp qEquiv.symm.toMonoidHom
  let e : H.subgroupOf K ≃* H := Subgroup.subgroupOfEquivOfLe le_sup_left
  refine ⟨e.symm.toMonoidHom.comp r, ?_⟩
  ext ⟨⟨x, hxK⟩, hxH⟩
  have hφ_inl : φK (Monoid.Coprod.inl ⟨x, hxH⟩) = ⟨x, hxK⟩ := Subtype.ext (by simp [φK, φ])
  have hq_eq : qEquiv.symm ⟨x, hxK⟩ = QuotientGroup.mk (Monoid.Coprod.inl ⟨x, hxH⟩) := by
    rw [MulEquiv.symm_apply_eq]
    exact hφ_inl.symm
  have hr_inl : r ⟨x, hxK⟩ = ⟨x, hxH⟩ := by
    change qLift (qEquiv.symm ⟨x, hxK⟩) = ⟨x, hxH⟩
    rw [hq_eq]
    simp [qLift]
  change ((e.symm (r ⟨x, hxK⟩) : K) : G) = x
  rw [hr_inl]
  rfl

/-- Corollary of KMM's criterion when `G = H ⊔ Subgroup.closure (Set.range a)` for a finite
tuple `a : Fin m → G`. -/
theorem IsRelAlgebraicallyClosed.isRetract_of_isEquationallyNoetherian_of_sup_closure_eq_top
    {H : Subgroup G} (hH : H.IsRelAlgebraicallyClosed)
    (hEN : IsEquationallyNoetherian (MonoidHom.id H))
    {m : ℕ} {a : Fin m → G} (hK : H ⊔ Subgroup.closure (Set.range a) = ⊤) :
    H.IsRetract := by
  have hret := hH.isRetract_of_isEquationallyNoetherian hEN a
  let eTop : (H ⊔ Subgroup.closure (Set.range a) : Subgroup G) ≃* G :=
    (MulEquiv.subgroupCongr hK).trans Subgroup.topEquiv
  have hmap := hret.map_equiv eTop
  have hEq : (H.subgroupOf (H ⊔ Subgroup.closure (Set.range a))).map eTop.toMonoidHom = H := by
    ext x; rw [Subgroup.mem_map_equiv]; rfl
  rwa [hEq] at hmap

/-- In any finitely generated group `G`, a subgroup `H ≤ G` that is relatively algebraically closed
in `G` and equationally Noetherian over itself (`IsEquationallyNoetherian (.id H)`) is a retract
of `G`. -/
theorem IsRelAlgebraicallyClosed.isRetract_of_isEquationallyNoetherian_of_fg {H : Subgroup G}
    [Group.FG G] (hH : H.IsRelAlgebraicallyClosed)
    (hEN : IsEquationallyNoetherian (MonoidHom.id H)) : H.IsRetract := by
  obtain ⟨s, hs⟩ := Group.isMulFG_iff.mp ‹Group.FG G›
  let e : s ≃ Fin s.card := s.equivFin
  let a : Fin s.card → G := fun i ↦ (e.symm i).val
  have hrange : Set.range a = (s : Set G) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).property, fun hx ↦ ⟨e ⟨x, hx⟩, by simp [a]⟩⟩
  refine hH.isRetract_of_isEquationallyNoetherian_of_sup_closure_eq_top hEN (a := a) ?_
  rw [hrange, hs, sup_top_eq]

end KMM

/-! ### 4. Abelianization Injectivity and Retract / Semidirect Product Characterizations -/

section AbelianizationAndRetract

open scoped commutatorElement

variable {G : Type u} [Group G]

/-- If `H ≤ G` is verbally closed in `G`, then
`(_root_.commutator G).comap H.subtype = _root_.commutator H`. -/
theorem IsVerballyClosed.comap_commutator_eq {H : Subgroup G} (hH : H.IsVerballyClosed) :
    (_root_.commutator G).comap H.subtype = _root_.commutator H := by
  refine le_antisymm ?_ fun h hh ↦ ?_
  · intro h hh
    obtain ⟨k, p, hpeq⟩ := exists_commutator_list_prod hh
    let W : FreeGroup (Fin k × Fin 2) :=
      (List.ofFn fun i : Fin k ↦ ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod
    have hW_eval : ∀ {K : Type u} [Group K] (f : Fin k × Fin 2 → K),
        FreeGroup.evalWord W f = (List.ofFn fun i : Fin k ↦ ⁅f (i, 0), f (i, 1)⁆).prod :=
      fun f ↦ by simp [W, FreeGroup.evalWord_def, map_list_prod, List.map_ofFn, Function.comp_def]
    obtain ⟨g', hg'⟩ := hH.exists_evalWord_eq W h
      ⟨fun q ↦ if q.2 = 0 then (p q.1).1 else (p q.1).2, (hW_eval (K := G) _).trans hpeq⟩
    rw [← hg', hW_eval (K := H), commutator_eq_closure]
    refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact Subgroup.subset_closure ⟨g' (i, 0), g' (i, 1), rfl⟩
  · change (h : G) ∈ _root_.commutator G
    have hle : (_root_.commutator H).map H.subtype ≤ _root_.commutator G := by
      rw [Subgroup.map_subtype_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨h, hh, rfl⟩

/-- If `H ≤ G` is verbally closed in `G`, then
`_root_.commutator G ⊓ H = (_root_.commutator H).map H.subtype`. -/
theorem IsVerballyClosed.commutator_inf_eq {H : Subgroup G} (hH : H.IsVerballyClosed) :
    _root_.commutator G ⊓ H = (_root_.commutator H).map H.subtype := by
  ext x
  constructor
  · rintro ⟨hxC, hxH⟩
    have hmem : (⟨x, hxH⟩ : H) ∈ (_root_.commutator G).comap H.subtype := hxC
    rw [hH.comap_commutator_eq] at hmem
    exact ⟨⟨x, hxH⟩, hmem, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    have hmem : h ∈ (_root_.commutator G).comap H.subtype := by
      rw [hH.comap_commutator_eq]; exact hh
    exact ⟨hmem, h.property⟩

/-- If `H ≤ G` is verbally closed in `G`, then the induced map `Abelianization.map H.subtype`
from `Hᵃᵇ` to `Gᵃᵇ` is injective. -/
theorem IsVerballyClosed.abelianization_map_injective {H : Subgroup G} (hH : H.IsVerballyClosed) :
    Function.Injective (Group.Abelianization.map H.subtype) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  change Group.Abelianization.map H.subtype (Group.Abelianization.of h) = 1 at hx
  rw [Group.Abelianization.map_of, Group.Abelianization.of_eq_one_iff] at hx
  have hmem : h ∈ (_root_.commutator G).comap H.subtype := hx
  rw [hH.comap_commutator_eq] at hmem
  exact (Group.Abelianization.of_eq_one_iff).mpr hmem

/-- A retraction `r : G →* H` induces a complement `r.ker` of `H` in `G`
(`r.ker.IsComplement' H`). -/
theorem ker_isComplement'_of_comp_subtype_eq_id {H : Subgroup G} {r : G →* H}
    (hr : r.comp H.subtype = MonoidHom.id H) : r.ker.IsComplement' H := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff_inf_le]
    intro x ⟨hxKer, hxH⟩
    have hr1 : r x = 1 := hxKer
    have hr2 : r x = ⟨x, hxH⟩ := DFunLike.congr_fun hr ⟨x, hxH⟩
    exact Subtype.ext_iff.mp (hr2.symm.trans hr1)
  · rw [Set.eq_univ_iff_forall]
    intro g
    refine ⟨g * (r g : G)⁻¹, ?_, r g, (r g).property, by simp⟩
    change r (g * (r g : G)⁻¹) = 1
    rw [map_mul, map_inv]
    have hrr : r (r g : G) = r g := DFunLike.congr_fun hr (r g)
    rw [hrr, mul_inv_cancel]

/-- Given a retraction `r : G →* H`, `G` is isomorphic to the semidirect product `r.ker ⋊ H`
under the conjugation action of `H` on the normal subgroup `r.ker`. -/
noncomputable def IsRetract.mulEquivSemidirectProduct {H : Subgroup G} (r : G →* H)
    (hr : r.comp H.subtype = MonoidHom.id H) :
    G ≃* r.ker ⋊[(r.ker.normalizerMonoidHom).comp
      (Subgroup.inclusion (r.ker.normalizer_eq_top ▸ le_top))] H :=
  (SemidirectProduct.mulEquivSubgroup (ker_isComplement'_of_comp_subtype_eq_id hr)).symm

/-- Existence of a normal complement characterizes retracts of `G`. -/
theorem isRetract_iff_exists_isCompl_normal {H : Subgroup G} :
    H.IsRetract ↔ ∃ N : Subgroup G, N.Normal ∧ IsCompl H N := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.ker, r.normal_ker, (ker_isComplement'_of_comp_subtype_eq_id hr).isCompl.symm⟩
  · rintro ⟨N, hN, hHN⟩
    have hNH : N.IsComplement' H := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hHN.disjoint.symm ?_
      rw [← Subgroup.normal_mul N H, hHN.symm.sup_eq_top, Subgroup.coe_top]
    have hHN' : H.IsComplement' N := hNH.symm
    refine ⟨hHN'.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' N), ?_⟩
    ext h
    change (hHN'.QuotientMulEquiv (QuotientGroup.mk' N (h : G)) : G) = h
    have hq : QuotientGroup.mk' N (h : G) = hHN'.QuotientMulEquiv.symm h := rfl
    rw [hq, hHN'.QuotientMulEquiv.apply_symm_apply]

/-- Semidirect product characterization of retracts: `H ≤ G` is a retract iff `G` is isomorphic
to a semidirect product `N ⋊[φ] H` via an isomorphism sending `h : H` to
`SemidirectProduct.inr h`. -/
theorem isRetract_iff_exists_mulEquiv_semidirectProduct {H : Subgroup G} :
    H.IsRetract ↔
      ∃ (N : Type u) (_ : Group N) (φ : H →* MulAut N) (e : G ≃* N ⋊[φ] H),
        ∀ h : H, e h = SemidirectProduct.inr h := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨↥r.ker, inferInstance, _, IsRetract.mulEquivSemidirectProduct r hr, fun h ↦ ?_⟩
    rw [IsRetract.mulEquivSemidirectProduct, MulEquiv.symm_apply_eq]
    simp [SemidirectProduct.mulEquivSubgroup, SemidirectProduct.monoidHomSubgroup]
  · rintro ⟨N, _, φ, e, he⟩
    refine ⟨SemidirectProduct.rightHom.comp e.toMonoidHom, ?_⟩
    ext h; simp [he h]

/-- Existential semidirect-product corollary for `H.IsRetract` with `N = r.ker`. -/
theorem IsRetract.exists_mulEquiv_semidirectProduct {H : Subgroup G} (hH : H.IsRetract) :
    ∃ (N : Subgroup G) (_ : N.Normal) (φ : H →* MulAut N) (e : G ≃* N ⋊[φ] H),
      ∀ h : H, e h = SemidirectProduct.inr h := by
  obtain ⟨r, hr⟩ := hH
  exact ⟨r.ker, r.normal_ker, _, IsRetract.mulEquivSemidirectProduct r hr, fun h ↦ by
    rw [IsRetract.mulEquivSemidirectProduct, MulEquiv.symm_apply_eq]
    simp [SemidirectProduct.mulEquivSubgroup, SemidirectProduct.monoidHomSubgroup]⟩

/-- In a commutative group `G`, a subgroup `H ≤ G` is a retract iff it has a complement. -/
theorem isRetract_iff_exists_isCompl_comm {A : Type*} [CommGroup A] {H : Subgroup A} :
    H.IsRetract ↔ ∃ N : Subgroup A, IsCompl H N := by
  rw [isRetract_iff_exists_isCompl_normal]
  exact ⟨fun ⟨N, _, h⟩ ↦ ⟨N, h⟩, fun ⟨N, h⟩ ↦ ⟨N, inferInstance, h⟩⟩

end AbelianizationAndRetract

end Subgroup

namespace AddSubgroup

/-- An additive subgroup `H : AddSubgroup G` is a retract iff there is a normal complement
`N : AddSubgroup G` with `IsCompl H N`. -/
theorem isRetract_iff_exists_isCompl_normal {G : Type*} [AddGroup G] {H : AddSubgroup G} :
    H.IsRetract ↔ ∃ N : AddSubgroup G, N.Normal ∧ IsCompl H N := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.ker, r.normal_ker, disjoint_iff_inf_le.mpr fun x ⟨hxH, hxKer⟩ ↦ ?_,
      codisjoint_iff_le_sup.mpr fun g _ ↦ ?_⟩
    · have h1 : r x = ⟨x, hxH⟩ := DFunLike.congr_fun hr ⟨x, hxH⟩
      exact Subtype.ext_iff.mp (h1.symm.trans hxKer)
    · have hmem : -(r g : G) + g ∈ r.ker := by
        rw [AddMonoidHom.mem_ker, map_add, map_neg]
        have hrr : r (r g : G) = r g := DFunLike.congr_fun hr (r g)
        rw [hrr, neg_add_cancel]
      have heq : (r g : G) + (-(r g : G) + g) = g := by simp
      rw [← heq]
      exact AddSubgroup.add_mem_sup (r g).property hmem
  · rintro ⟨N, hN, hHN⟩
    have hNc : (N.toSubgroup).Normal := ⟨fun n hn g ↦ hN.conj_mem n hn g⟩
    have hcomp : IsCompl H.toSubgroup N.toSubgroup := ⟨by
      rw [disjoint_iff_inf_le]; exact fun x hx ↦ hHN.disjoint.le_bot hx, by
      rw [codisjoint_iff_le_sup]
      intro x _
      have htop : (⊤ : AddSubgroup G) ≤ (H.toSubgroup ⊔ N.toSubgroup).toAddSubgroup :=
        hHN.codisjoint.top_le.trans (sup_le
          (fun y hy ↦ @Subgroup.mem_sup_left (Multiplicative G) _ H.toSubgroup N.toSubgroup
            (Multiplicative.ofAdd y) hy)
          (fun y hy ↦ @Subgroup.mem_sup_right (Multiplicative G) _ H.toSubgroup N.toSubgroup
            (Multiplicative.ofAdd y) hy))
      exact htop trivial⟩
    obtain ⟨r, hr⟩ := Subgroup.isRetract_iff_exists_isCompl_normal.mpr ⟨N.toSubgroup, hNc, hcomp⟩
    refine ⟨r.toAdditive, ?_⟩
    ext h
    exact congrArg Multiplicative.toAdd (congrArg Subtype.val (DFunLike.congr_fun hr h))

/-- In an additive commutative group `G`, an additive subgroup `H ≤ G` is a retract iff it has
a complement. -/
theorem isRetract_iff_exists_isCompl {G : Type*} [AddCommGroup G] {H : AddSubgroup G} :
    H.IsRetract ↔ ∃ N : AddSubgroup G, IsCompl H N := by
  rw [isRetract_iff_exists_isCompl_normal]
  exact ⟨fun ⟨N, _, h⟩ ↦ ⟨N, h⟩, fun ⟨N, h⟩ ↦ ⟨N, inferInstance, h⟩⟩

end AddSubgroup

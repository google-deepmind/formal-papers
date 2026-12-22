module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Combinatorics.SimpleGraph.Counting
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card

/-!
# Graph Homomorphism Indistinguishability and Distinguishing Closure

This module introduces homomorphism indistinguishability (`SimpleGraph.IsHomIndistinguishable`)
over a class of finite simple graphs (cf. Lovász 1967; Dvořák 2010; Dell–Grohe–Rattan 2018) and
homomorphism-distinguishing closure (`SimpleGraph.IsHomDistinguishingClosed`), proved in Lean with
standard Lean axioms:

1. **Isomorphism invariance of homomorphism counts**:
   - `SimpleGraph.Iso.card_hom_left_eq` and `SimpleGraph.Iso.card_hom_right_eq`: pre- and
     post-composition with a graph isomorphism preserve `Nat.card (F →g G)`.
2. **Homomorphism indistinguishability**:
   - `SimpleGraph.IsHomIndistinguishable`, `SimpleGraph.isHomIndistinguishable_def`,
     `SimpleGraph.isHomIndistinguishable_iff`: equivalence of finite homomorphism counts across a
     graph class `ℱ`.
   - Equivalence relation and invariance API: `.refl`, `.symm`, `.trans`, `.mono`, `.congr_left`,
     `.congr_right`, `.eq_card_of_mem`, `.of_iff`, `SimpleGraph.isHomIndistinguishable_congr`,
     and cross-universe transfer `.of_iso_invariant`.
3. **Homomorphism-distinguishing closure**:
   - `SimpleGraph.IsHomDistinguishingClosed`, `SimpleGraph.isHomDistinguishingClosed_def`,
     `SimpleGraph.isHomDistinguishingClosed_iff`, `.of_iff`,
     `SimpleGraph.isHomDistinguishingClosed_congr`, `.distinguish_of_iso_invariant`, and
     `.of_iso_invariant`.
4. **Concrete base cases and sharpness**:
   - `SimpleGraph.isHomDistinguishingClosed_isEmpty`: the class of empty-vertex graphs is
     homomorphism-distinguishing closed.
   - `SimpleGraph.isHomDistinguishingClosed_bot`: the class of edgeless graphs is
     homomorphism-distinguishing closed.
   - `SimpleGraph.not_isHomDistinguishingClosed_card_eq_one`: the class of one-vertex graphs is
     not homomorphism-distinguishing closed.

## Main declarations

* `SimpleGraph.Iso.card_hom_left_eq`, `SimpleGraph.Iso.card_hom_right_eq`.
* `SimpleGraph.IsHomIndistinguishable`, `SimpleGraph.isHomIndistinguishable_def`,
  `SimpleGraph.isHomIndistinguishable_iff`, `SimpleGraph.IsHomIndistinguishable.refl`,
  `SimpleGraph.IsHomIndistinguishable.symm`, `SimpleGraph.IsHomIndistinguishable.trans`,
  `SimpleGraph.IsHomIndistinguishable.mono`, `SimpleGraph.IsHomIndistinguishable.congr_left`,
  `SimpleGraph.IsHomIndistinguishable.congr_right`,
  `SimpleGraph.IsHomIndistinguishable.eq_card_of_mem`,
  `SimpleGraph.IsHomIndistinguishable.of_iff`, `SimpleGraph.isHomIndistinguishable_congr`,
  `SimpleGraph.IsHomIndistinguishable.of_iso_invariant`.
* `SimpleGraph.IsHomDistinguishingClosed`, `SimpleGraph.isHomDistinguishingClosed_def`,
  `SimpleGraph.isHomDistinguishingClosed_iff`, `SimpleGraph.IsHomDistinguishingClosed.of_iff`,
  `SimpleGraph.isHomDistinguishingClosed_congr`,
  `SimpleGraph.IsHomDistinguishingClosed.distinguish_of_iso_invariant`,
  `SimpleGraph.IsHomDistinguishingClosed.of_iso_invariant`.
* `SimpleGraph.isHomDistinguishingClosed_isEmpty`,
  `SimpleGraph.isHomDistinguishingClosed_bot`,
  `SimpleGraph.not_isHomDistinguishingClosed_card_eq_one`.

## References

* Isolde Adler, Eva Fluck, *Monotonicity of the cops and robber game for bounded depth
  treewidth*, arXiv:2402.09139 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Isomorphism Invariance of Homomorphism Counts -/

section IsoCard

/-- Graph isomorphism on the domain preserves the cardinality of homomorphism spaces. -/
theorem Iso.card_hom_left_eq {U₁ : Type*} {U₂ : Type*} {V : Type*}
    {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂} {G : SimpleGraph V} (e : F₁ ≃g F₂) :
    Nat.card (F₁ →g G) = Nat.card (F₂ →g G) :=
  Nat.card_congr (e.homCongr (Iso.refl : G ≃g G))

/-- Graph isomorphism on the codomain preserves the cardinality of homomorphism spaces. -/
theorem Iso.card_hom_right_eq {U : Type*} {V₁ : Type*} {V₂ : Type*}
    {F : SimpleGraph U} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    Nat.card (F →g G₁) = Nat.card (F →g G₂) :=
  Nat.card_congr ((Iso.refl : F ≃g F).homCongr e)

end IsoCard

/-! ### 2. Homomorphism Indistinguishability -/

section HomIndistinguishable

universe u v w

private lemma exists_iso_ulift_fin {U : Type*} [Finite U] (F : SimpleGraph U) :
    ∃ (U' : Type u) (_ : Finite U') (F' : SimpleGraph U'), Nonempty (F' ≃g F) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let e : ULift.{u} (Fin (Fintype.card U)) ≃ U :=
    Equiv.ulift.trans (Fintype.equivFin U).symm
  exact ⟨ULift.{u} (Fin (Fintype.card U)), inferInstance, F.comap e, ⟨Iso.comap e F⟩⟩

/-- Two simple graphs `G` and `H` are `ℱ`-homomorphism indistinguishable if every finite simple
graph `F` in the class `ℱ` has the same number of homomorphisms into `G` and into `H`. -/
def IsHomIndistinguishable (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    {V : Type v} {W : Type w} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ F →
    Nat.card (F →g G) = Nat.card (F →g H)

/-- Characterization of `SimpleGraph.IsHomIndistinguishable`. -/
@[simp, grind =]
theorem isHomIndistinguishable_iff (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    {V : Type v} {W : Type w} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsHomIndistinguishable ℱ G H ↔
      ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ F →
        Nat.card (F →g G) = Nat.card (F →g H) :=
  Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsHomIndistinguishable`. -/
theorem isHomIndistinguishable_def (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    {V : Type v} {W : Type w} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsHomIndistinguishable ℱ G H =
      ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ F →
        Nat.card (F →g G) = Nat.card (F →g H) :=
  propext (isHomIndistinguishable_iff ℱ G H)

/-- Every simple graph is `ℱ`-homomorphism indistinguishable from itself. -/
@[refl]
theorem IsHomIndistinguishable.refl (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop)
    {V : Type v} (G : SimpleGraph V) : IsHomIndistinguishable ℱ G G :=
  fun _ _ ↦ rfl

/-- `ℱ`-homomorphism indistinguishability is symmetric. -/
@[symm]
theorem IsHomIndistinguishable.symm {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsHomIndistinguishable ℱ G H) : IsHomIndistinguishable ℱ H G :=
  fun F hF ↦ (h F hF).symm

/-- `ℱ`-homomorphism indistinguishability is transitive across arbitrary vertex universes. -/
@[trans]
theorem IsHomIndistinguishable.trans {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {X : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (h₁ : IsHomIndistinguishable ℱ G H) (h₂ : IsHomIndistinguishable ℱ H K) :
    IsHomIndistinguishable ℱ G K :=
  fun F hF ↦ (h₁ F hF).trans (h₂ F hF)

/-- `ℱ`-homomorphism indistinguishability is antitone in the pattern class `ℱ`. -/
theorem IsHomIndistinguishable.mono
    {ℱ₁ ℱ₂ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsHomIndistinguishable ℱ₂ G H)
    (hsub : ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ₁ F → ℱ₂ F) :
    IsHomIndistinguishable ℱ₁ G H :=
  fun F hF ↦ h F (hsub F hF)

/-- Replacing the left graph by an isomorphic graph preserves homomorphism
indistinguishability. -/
theorem IsHomIndistinguishable.congr_left {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {V' : Type*} {W : Type w}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    (h : IsHomIndistinguishable ℱ G H) (e : G ≃g G') :
    IsHomIndistinguishable ℱ G' H := by
  intro U _ F hF
  rw [← e.card_hom_right_eq, h F hF]

/-- Replacing the right graph by an isomorphic graph preserves homomorphism
indistinguishability. -/
theorem IsHomIndistinguishable.congr_right {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {W' : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : IsHomIndistinguishable ℱ G H) (e : H ≃g H') :
    IsHomIndistinguishable ℱ G H' := by
  intro U _ F hF
  rw [← e.card_hom_right_eq, h F hF]

/-- Extracting equal homomorphism counts for a specific member `F` of `ℱ`. -/
theorem IsHomIndistinguishable.eq_card_of_mem {ℱ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsHomIndistinguishable ℱ G H) {U : Type u} [Finite U] {F : SimpleGraph U}
    (hF : ℱ F) : Nat.card (F →g G) = Nat.card (F →g H) :=
  h F hF

/-- Transferring homomorphism indistinguishability along a pointwise equivalence on finite
graphs. -/
theorem IsHomIndistinguishable.of_iff
    {ℱ₁ ℱ₂ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {V : Type v} {W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsHomIndistinguishable ℱ₁ G H)
    (hiff : ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ₁ F ↔ ℱ₂ F) :
    IsHomIndistinguishable ℱ₂ G H :=
  fun F hF ↦ h F ((hiff F).mpr hF)

/-- Homomorphism indistinguishability depends only on the finite graphs satisfying `ℱ`. -/
theorem isHomIndistinguishable_congr
    {ℱ₁ ℱ₂ : ∀ {U : Type u}, SimpleGraph U → Prop}
    (hiff : ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ₁ F ↔ ℱ₂ F)
    {V : Type v} {W : Type w} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsHomIndistinguishable ℱ₁ G H ↔ IsHomIndistinguishable ℱ₂ G H :=
  ⟨fun h ↦ h.of_iff hiff, fun h ↦ h.of_iff fun F ↦ (hiff F).symm⟩

/-- Cross-universe transfer of homomorphism indistinguishability when `ℱ₁` and `ℱ₂` agree up to
graph isomorphism on finite graphs. -/
theorem IsHomIndistinguishable.of_iso_invariant
    {ℱ₁ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {ℱ₂ : ∀ {U : Type v}, SimpleGraph U → Prop}
    {V' : Type*} {W' : Type*} {G : SimpleGraph V'} {H : SimpleGraph W'}
    (h : IsHomIndistinguishable ℱ₁ G H)
    (hiso : ∀ {U₁ : Type u} {U₂ : Type v} [Finite U₁] [Finite U₂]
      {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂},
      F₁ ≃g F₂ → (ℱ₁ F₁ ↔ ℱ₂ F₂)) :
    IsHomIndistinguishable ℱ₂ G H := by
  intro U₂ _ F₂ hF₂
  obtain ⟨U₁, _, F₁, ⟨e⟩⟩ := exists_iso_ulift_fin.{u} F₂
  have hF₁ : ℱ₁ F₁ := (hiso e).mpr hF₂
  rw [← e.card_hom_left_eq, h F₁ hF₁, e.card_hom_left_eq]

end HomIndistinguishable

/-! ### 3. Homomorphism-Distinguishing Closure -/

section HomDistinguishingClosed

universe u v

/-- A class `ℱ` of finite simple graphs is homomorphism-distinguishing closed if every finite
graph `F` outside `ℱ` admits a pair of finite `ℱ`-homomorphism indistinguishable graphs `G` and
`H` that have different numbers of homomorphisms from `F`. -/
def IsHomDistinguishingClosed (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop) : Prop :=
  ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ¬ ℱ F →
    ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      IsHomIndistinguishable ℱ G H ∧ Nat.card (F →g G) ≠ Nat.card (F →g H)

/-- Characterization of `SimpleGraph.IsHomDistinguishingClosed`. -/
@[simp, grind =]
theorem isHomDistinguishingClosed_iff (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop) :
    IsHomDistinguishingClosed ℱ ↔
      ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ¬ ℱ F →
        ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
          IsHomIndistinguishable ℱ G H ∧ Nat.card (F →g G) ≠ Nat.card (F →g H) :=
  Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsHomDistinguishingClosed`. -/
theorem isHomDistinguishingClosed_def (ℱ : ∀ {U : Type u}, SimpleGraph U → Prop) :
    IsHomDistinguishingClosed ℱ =
      ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ¬ ℱ F →
        ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
          IsHomIndistinguishable ℱ G H ∧ Nat.card (F →g G) ≠ Nat.card (F →g H) :=
  propext (isHomDistinguishingClosed_iff ℱ)

/-- Transferring homomorphism-distinguishing closure along a pointwise equivalence on finite
graphs. -/
theorem IsHomDistinguishingClosed.of_iff
    {ℱ₁ ℱ₂ : ∀ {U : Type u}, SimpleGraph U → Prop}
    (h : IsHomDistinguishingClosed ℱ₁)
    (hiff : ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ₁ F ↔ ℱ₂ F) :
    IsHomDistinguishingClosed ℱ₂ := by
  intro U _ F hnF
  have hnF₁ : ¬ ℱ₁ F := fun hF₁ ↦ hnF ((hiff F).mp hF₁)
  obtain ⟨V, W, hV, hW, G, H, hInd, hne⟩ := h F hnF₁
  exact ⟨V, W, hV, hW, G, H, hInd.of_iff hiff, hne⟩

/-- Homomorphism-distinguishing closure depends only on the finite graphs satisfying `ℱ`. -/
theorem isHomDistinguishingClosed_congr
    {ℱ₁ ℱ₂ : ∀ {U : Type u}, SimpleGraph U → Prop}
    (hiff : ∀ {U : Type u} [Finite U] (F : SimpleGraph U), ℱ₁ F ↔ ℱ₂ F) :
    IsHomDistinguishingClosed ℱ₁ ↔ IsHomDistinguishingClosed ℱ₂ :=
  ⟨fun h ↦ h.of_iff hiff, fun h ↦ h.of_iff fun F ↦ (hiff F).symm⟩

/-- Distinguishing a non-member `F` over vertex universe `v` using finite witness graphs in
universe `u`, provided `ℱ₁` and `ℱ₂` agree up to graph isomorphism on finite graphs. -/
theorem IsHomDistinguishingClosed.distinguish_of_iso_invariant
    {ℱ₁ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {ℱ₂ : ∀ {U : Type v}, SimpleGraph U → Prop}
    (hclosed : IsHomDistinguishingClosed ℱ₁)
    (hiso : ∀ {U₁ : Type u} {U₂ : Type v} [Finite U₁] [Finite U₂]
      {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂},
      F₁ ≃g F₂ → (ℱ₁ F₁ ↔ ℱ₂ F₂))
    {U : Type v} [Finite U] (F : SimpleGraph U) (hnF : ¬ ℱ₂ F) :
    ∃ (V W : Type u) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      IsHomIndistinguishable ℱ₂ G H ∧ Nat.card (F →g G) ≠ Nat.card (F →g H) := by
  obtain ⟨U₁, _, F₁, ⟨e⟩⟩ := exists_iso_ulift_fin.{u} F
  have hnF₁ : ¬ ℱ₁ F₁ := fun hF₁ ↦ hnF ((hiso e).mp hF₁)
  obtain ⟨V, W, hV, hW, G, H, hInd, hne⟩ := hclosed F₁ hnF₁
  refine ⟨V, W, hV, hW, G, H, hInd.of_iso_invariant hiso, ?_⟩
  simpa only [← e.card_hom_left_eq] using hne

/-- Cross-universe transfer of homomorphism-distinguishing closure when `ℱ₁` and `ℱ₂` agree up
to graph isomorphism on finite graphs. -/
theorem IsHomDistinguishingClosed.of_iso_invariant
    {ℱ₁ : ∀ {U : Type u}, SimpleGraph U → Prop}
    {ℱ₂ : ∀ {U : Type v}, SimpleGraph U → Prop}
    (hclosed : IsHomDistinguishingClosed ℱ₁)
    (hiso : ∀ {U₁ : Type u} {U₂ : Type v} [Finite U₁] [Finite U₂]
      {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂},
      F₁ ≃g F₂ → (ℱ₁ F₁ ↔ ℱ₂ F₂)) :
    IsHomDistinguishingClosed ℱ₂ := by
  intro U _ F hnF
  obtain ⟨V₀, W₀, _, _, G₀, H₀, hInd, hne⟩ :=
    hclosed.distinguish_of_iso_invariant hiso F hnF
  obtain ⟨V, hV, G, ⟨eG⟩⟩ := exists_iso_ulift_fin.{v} G₀
  obtain ⟨W, hW, H, ⟨eH⟩⟩ := exists_iso_ulift_fin.{v} H₀
  have hInd' : IsHomIndistinguishable ℱ₂ G H :=
    IsHomIndistinguishable.congr_right (IsHomIndistinguishable.congr_left hInd eG.symm) eH.symm
  refine ⟨V, W, hV, hW, G, H, hInd', ?_⟩
  rwa [eG.card_hom_right_eq, eH.card_hom_right_eq]

end HomDistinguishingClosed

/-! ### 4. Elementary Closed Classes and Sharpness Counterexample -/

section Examples

universe u

/-- The class of simple graphs on empty vertex types is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_isEmpty :
    IsHomDistinguishingClosed (fun {U : Type u} (_ : SimpleGraph U) ↦ IsEmpty U) := by
  classical
  intro U _ F hn
  have hneU : Nonempty U := not_isEmpty_iff.mp hn
  obtain ⟨u₀⟩ := hneU
  let _ : Fintype U := Fintype.ofFinite U
  let n : ℕ := max 2 (Fintype.card U)
  let V := ULift.{u} (Fin 1)
  let W := ULift.{u} (Fin n)
  let G : SimpleGraph V := ⊥
  let H : SimpleGraph W := ⊤
  refine ⟨V, W, inferInstance, inferInstance, G, H, ?_, ?_⟩
  · intro U₀ _ F₀ hU₀
    rw [Nat.card_unique, Nat.card_unique]
  · have hle : Nat.card (F →g G) ≤ 1 := by
      by_cases hneG : Nonempty (F →g G)
      · exact Nat.card_unique.le
      · rw [not_nonempty_iff] at hneG
        simp
    let f : U → W := fun x ↦
      ULift.up (Fin.castLE (le_max_right 2 (Fintype.card U)) (Fintype.equivFin U x))
    have hf : Function.Injective f :=
      ULift.up_injective.comp ((Fin.castLE_injective _).comp (Fintype.equivFin U).injective)
    let φ₀ : F →g H := ⟨f, fun {a b} hab ↦ hf.ne hab.ne⟩
    have hw : Nontrivial W := by
      refine ⟨⟨ULift.up ⟨0, by omega⟩, ULift.up ⟨1, by omega⟩, ?_⟩⟩
      intro h
      have h01 := congrArg (fun x : W ↦ x.down.val) h
      simp at h01
    obtain ⟨w₁, hw₁⟩ := exists_ne (φ₀ u₀)
    let σ : W ≃ W := Equiv.swap (φ₀ u₀) w₁
    let φ₁ : F →g H := ⟨σ ∘ φ₀, fun {a b} hab ↦ σ.injective.ne (φ₀.map_adj hab)⟩
    have hφne : φ₁ ≠ φ₀ := by
      intro h
      have hval := congrArg (fun ψ : F →g H ↦ ψ u₀) h
      dsimp [φ₁, σ] at hval
      rw [Equiv.swap_apply_left] at hval
      exact hw₁ hval
    have _ : Nontrivial (F →g H) := ⟨⟨φ₁, φ₀, hφne⟩⟩
    have _ : Fintype (F →g H) := Fintype.ofFinite _
    have hlt : 1 < Nat.card (F →g H) := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega

/-- The class of edgeless simple graphs is homomorphism-distinguishing closed. -/
theorem isHomDistinguishingClosed_bot :
    IsHomDistinguishingClosed (fun {U : Type u} (G : SimpleGraph U) ↦ G = ⊥) := by
  intro U _ F hnF
  have hadj : ∃ a b : U, F.Adj a b := by
    by_contra! h
    apply hnF
    ext a b
    exact iff_false_intro (h a b)
  obtain ⟨a, b, hab⟩ := hadj
  refine ⟨U, U, inferInstance, inferInstance, (⊥ : SimpleGraph U), (⊤ : SimpleGraph U), ?_, ?_⟩
  · intro U₀ _ A hA
    subst hA
    rw [card_bot_hom, card_bot_hom]
  · have hemp : IsEmpty (F →g (⊥ : SimpleGraph U)) :=
      ⟨fun φ ↦ (φ.map_adj hab).elim⟩
    have hne : Nonempty (F →g (⊤ : SimpleGraph U)) := ⟨Hom.ofLE le_top⟩
    have h0 : Nat.card (F →g (⊥ : SimpleGraph U)) = 0 := Nat.card_of_isEmpty
    have hpos : 0 < Nat.card (F →g (⊤ : SimpleGraph U)) := Nat.card_pos
    omega

/-- The class of one-vertex graphs is not homomorphism-distinguishing closed. -/
theorem not_isHomDistinguishingClosed_card_eq_one :
    ¬ IsHomDistinguishingClosed (fun {U : Type u} (_ : SimpleGraph U) ↦ Nat.card U = 1) := by
  intro hclosed
  let U₂ := ULift.{u} (Fin 2)
  let F₂ : SimpleGraph U₂ := ⊥
  have hne_one : Nat.card U₂ ≠ 1 := by
    rw [Nat.card_ulift, Nat.card_fin]
    decide
  obtain ⟨V, W, hV, hW, G, H, hInd, hne⟩ := hclosed F₂ hne_one
  let U₁ := ULift.{u} (Fin 1)
  let F₁ : SimpleGraph U₁ := ⊥
  have h1 : Nat.card U₁ = 1 := by
    rw [Nat.card_ulift, Nat.card_fin]
  have hVW_hom := hInd F₁ h1
  rw [card_bot_hom, card_bot_hom, h1, pow_one, pow_one] at hVW_hom
  have hcard_eq : Nat.card (F₂ →g G) = Nat.card (F₂ →g H) := by
    rw [card_bot_hom, card_bot_hom, hVW_hom]
  exact hne hcard_eq

end Examples

end SimpleGraph

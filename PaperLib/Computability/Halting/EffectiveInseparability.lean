module

public import PaperLib.Computability.Halting.CreativeProductive
public import TauCeti.Computability.Inseparable

import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE

/-!
# Effective Inseparability, Creative Supersets, and Strong Completeness

This module develops Smullyan's theory of effective inseparability for pairs of disjoint sets on
primitive-codable and denumerable carriers under standard Lean axioms, connecting partial and total
effective inseparability witnesses to computable inseparability, productive complements, creative
sets, and many-one and one-one completeness:

1. **Partial and total effective inseparability**: `Set.IsEffectiveInseparabilityPartFun`,
   `Set.IsEffectiveInseparabilityFun`, `Set.EffectivelyInseparable`, symmetry, implication to
   `Set.ComputablyInseparable`, upward monotonicity on disjoint supersets, and pushforward along
   computable maps (`Set.EffectivelyInseparable.of_computable_image`,
   `Set.EffectivelyInseparable.of_computable_mapsTo`,
   `Set.effectivelyInseparable_iff_of_computable_equiv`).
2. **Smullyan's totality upgrade and creative/complete supersets**: parameterized self-reference
   upgrades any partial effective inseparability witness between computably enumerable sets to a
   total computable witness (`Set.EffectivelyInseparable.exists_isEffectiveInseparabilityFun`),
   yielding productivity of complements, creativity, and—on denumerable carriers—one-one and
   many-one completeness of disjoint c.e. supersets
   (`Set.EffectivelyInseparable.isCreative_superset_left`,
   `Set.EffectivelyInseparable.isOneOneComplete_superset_left`,
   `Set.EffectivelyInseparable.isManyOneComplete_superset_left`), while excluding all simple sets
   (`Set.Simple.not_effectivelyInseparable_left`).
3. **Diagonal fibers and sharpness witnesses**: total effective inseparability of distinct diagonal
   fibers `TauCeti.diagonalFiber b` and `TauCeti.diagonalFiber b'` for `b ≠ b'`
   (`Set.exists_isEffectiveInseparabilityFun_diagonalFiber`,
   `Set.effectivelyInseparable_diagonalFiber`), existence of c.e. effectively inseparable pairs on
   every denumerable carrier (`Set.exists_set_effectivelyInseparable`), and negative sharpness
   witnesses (`Set.not_effectivelyInseparable_diagonalFiber_self`,
   `Set.not_effectivelyInseparable_empty_left`,
   `Set.exists_disjoint_rePred_not_effectivelyInseparable`).

## Main declarations

* `Set.IsEffectiveInseparabilityPartFun`, `Set.IsEffectiveInseparabilityFun`,
  `Set.EffectivelyInseparable`: partial and total effective inseparability witnesses and effective
  inseparability on primitive-codable carriers.
* `Set.EffectivelyInseparable.symm`, `Set.EffectivelyInseparable.computablyInseparable`,
  `Set.EffectivelyInseparable.mono`, `Set.EffectivelyInseparable.of_computable_image`,
  `Set.EffectivelyInseparable.of_computable_mapsTo`,
  `Set.effectivelyInseparable_iff_of_computable_equiv`: structural and transfer properties.
* `Set.EffectivelyInseparable.exists_isEffectiveInseparabilityFun`,
  `Set.effectivelyInseparable_iff_exists_isEffectiveInseparabilityFun`: equivalence of partial and
  total effective inseparability for computably enumerable pairs.
* `Set.EffectivelyInseparable.isProductive_compl_left`,
  `Set.EffectivelyInseparable.isCreative_left`,
  `Set.EffectivelyInseparable.isCreative_superset_left`,
  `Set.EffectivelyInseparable.isOneOneComplete_left`,
  `Set.EffectivelyInseparable.isManyOneComplete_left`,
  `Set.EffectivelyInseparable.isOneOneComplete_superset_left`,
  `Set.EffectivelyInseparable.isManyOneComplete_superset_left`,
  `Set.Simple.not_effectivelyInseparable_left`: creativity and strong completeness of disjoint c.e.
  supersets, and disjointness from Post's simple sets.
* `Set.exists_isEffectiveInseparabilityFun_diagonalFiber`,
  `Set.effectivelyInseparable_diagonalFiber`, `Set.exists_effectivelyInseparable_rePred`,
  `Set.exists_set_effectivelyInseparable`, `Set.not_effectivelyInseparable_empty_left`,
  `Set.exists_disjoint_rePred_not_effectivelyInseparable`: canonical diagonal witnesses and
  non-vacuity benchmarks.

## References

* Arthur Azevedo de Amorim, Cheng Zhang, Marco Gaboardi, *Kleene algebra with commutativity
  conditions is undecidable*, arXiv:2411.15979 (2024) (source licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable

namespace Set

/-! ### Partial and Total Effective Inseparability Predicates -/

section Defs

variable {α : Type*} [Primcodable α]

/-- A binary partial map `f : Nat.Partrec.Code → Nat.Partrec.Code →. α` is a **partial effective
inseparability function** for `(A, B)` if `A` and `B` are disjoint, `f` is partial recursive in both
arguments, and whenever `c₁` and `c₀` cut out disjoint c.e. domains containing `A` and `B`
respectively, `f c₁ c₀` halts with a value outside `c₁.domSet ∪ c₀.domSet`. -/
def IsEffectiveInseparabilityPartFun (A B : Set α)
    (f : Nat.Partrec.Code → Nat.Partrec.Code →. α) : Prop :=
  Disjoint A B ∧ Partrec₂ f ∧
    ∀ c₁ c₀ : Nat.Partrec.Code,
      Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
        ∃ a ∈ f c₁ c₀, a ∉ c₁.domSet ∪ c₀.domSet

/-- Definitional unfolding of `Set.IsEffectiveInseparabilityPartFun`. -/
theorem isEffectiveInseparabilityPartFun_def (A B : Set α)
    (f : Nat.Partrec.Code → Nat.Partrec.Code →. α) :
    A.IsEffectiveInseparabilityPartFun B f =
      (Disjoint A B ∧ Partrec₂ f ∧
        ∀ c₁ c₀ : Nat.Partrec.Code,
          Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
            ∃ a ∈ f c₁ c₀, a ∉ c₁.domSet ∪ c₀.domSet) := (rfl)

/-- Characterization of `Set.IsEffectiveInseparabilityPartFun`. -/
theorem isEffectiveInseparabilityPartFun_iff {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α} :
    A.IsEffectiveInseparabilityPartFun B f ↔
      Disjoint A B ∧ Partrec₂ f ∧
        ∀ c₁ c₀ : Nat.Partrec.Code,
          Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
            ∃ a ∈ f c₁ c₀, a ∉ c₁.domSet ∪ c₀.domSet := Iff.rfl

/-- Sets admitting a partial effective inseparability function are disjoint. -/
theorem IsEffectiveInseparabilityPartFun.disjoint {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) : Disjoint A B := hf.1

/-- Every partial effective inseparability function is binary partial recursive. -/
theorem IsEffectiveInseparabilityPartFun.partrec₂ {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) : Partrec₂ f := hf.2.1

/-- Witnessing property of `Set.IsEffectiveInseparabilityPartFun` on disjoint c.e. supersets. -/
theorem IsEffectiveInseparabilityPartFun.exists_notMem_union {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) {c₁ c₀ : Nat.Partrec.Code}
    (hd : Disjoint (c₁.domSet (α := α)) c₀.domSet) (hA : A ⊆ c₁.domSet) (hB : B ⊆ c₀.domSet) :
    ∃ a ∈ f c₁ c₀, a ∉ c₁.domSet ∪ c₀.domSet :=
  hf.2.2 c₁ c₀ hd hA hB

/-- A binary total map `g : Nat.Partrec.Code → Nat.Partrec.Code → α` is a **total effective
inseparability function** for `(A, B)` if `A` and `B` are disjoint, `g` is computable in both
arguments, and whenever `c₁` and `c₀` cut out disjoint c.e. domains containing `A` and `B`
respectively, `g c₁ c₀` lies outside `c₁.domSet ∪ c₀.domSet`. -/
def IsEffectiveInseparabilityFun (A B : Set α)
    (g : Nat.Partrec.Code → Nat.Partrec.Code → α) : Prop :=
  Disjoint A B ∧ Computable₂ g ∧
    ∀ c₁ c₀ : Nat.Partrec.Code,
      Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
        g c₁ c₀ ∉ c₁.domSet ∪ c₀.domSet

/-- Definitional unfolding of `Set.IsEffectiveInseparabilityFun`. -/
theorem isEffectiveInseparabilityFun_def (A B : Set α)
    (g : Nat.Partrec.Code → Nat.Partrec.Code → α) :
    A.IsEffectiveInseparabilityFun B g =
      (Disjoint A B ∧ Computable₂ g ∧
        ∀ c₁ c₀ : Nat.Partrec.Code,
          Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
            g c₁ c₀ ∉ c₁.domSet ∪ c₀.domSet) := (rfl)

/-- Characterization of `Set.IsEffectiveInseparabilityFun`. -/
theorem isEffectiveInseparabilityFun_iff {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α} :
    A.IsEffectiveInseparabilityFun B g ↔
      Disjoint A B ∧ Computable₂ g ∧
        ∀ c₁ c₀ : Nat.Partrec.Code,
          Disjoint (c₁.domSet (α := α)) c₀.domSet → A ⊆ c₁.domSet → B ⊆ c₀.domSet →
            g c₁ c₀ ∉ c₁.domSet ∪ c₀.domSet := Iff.rfl

/-- Sets admitting a total effective inseparability function are disjoint. -/
theorem IsEffectiveInseparabilityFun.disjoint {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) : Disjoint A B := hg.1

/-- Every total effective inseparability function is binary computable. -/
theorem IsEffectiveInseparabilityFun.computable₂ {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) : Computable₂ g := hg.2.1

/-- Witnessing property of `Set.IsEffectiveInseparabilityFun` on disjoint c.e. supersets. -/
theorem IsEffectiveInseparabilityFun.notMem_union {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) {c₁ c₀ : Nat.Partrec.Code}
    (hd : Disjoint (c₁.domSet (α := α)) c₀.domSet) (hA : A ⊆ c₁.domSet) (hB : B ⊆ c₀.domSet) :
    g c₁ c₀ ∉ c₁.domSet ∪ c₀.domSet :=
  hg.2.2 c₁ c₀ hd hA hB

/-- Every total effective inseparability function defines a partial effective inseparability
function via coercion into `Part α`. -/
theorem IsEffectiveInseparabilityFun.isEffectiveInseparabilityPartFun {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) :
    A.IsEffectiveInseparabilityPartFun B fun c₁ ↦ (g c₁ : Nat.Partrec.Code →. α) :=
  ⟨hg.disjoint, hg.computable₂.partrec₂, fun c₁ c₀ hd hA hB ↦
    ⟨g c₁ c₀, by simp, hg.notMem_union hd hA hB⟩⟩

/-- Two subsets `A, B : Set α` of a primitive-codable carrier are **effectively inseparable** if
they admit a partial effective inseparability function. -/
def EffectivelyInseparable (A B : Set α) : Prop :=
  ∃ f : Nat.Partrec.Code → Nat.Partrec.Code →. α, A.IsEffectiveInseparabilityPartFun B f

/-- Definitional unfolding of `Set.EffectivelyInseparable`. -/
theorem effectivelyInseparable_def (A B : Set α) :
    A.EffectivelyInseparable B =
      ∃ f : Nat.Partrec.Code → Nat.Partrec.Code →. α, A.IsEffectiveInseparabilityPartFun B f :=
  (rfl)

/-- Characterization of `Set.EffectivelyInseparable`. -/
theorem effectivelyInseparable_iff {A B : Set α} :
    A.EffectivelyInseparable B ↔
      ∃ f : Nat.Partrec.Code → Nat.Partrec.Code →. α, A.IsEffectiveInseparabilityPartFun B f :=
  Iff.rfl

/-- Any partial effective inseparability function witnesses `Set.EffectivelyInseparable`. -/
theorem IsEffectiveInseparabilityPartFun.effectivelyInseparable {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) : A.EffectivelyInseparable B :=
  ⟨f, hf⟩

/-- Any total effective inseparability function witnesses `Set.EffectivelyInseparable`. -/
theorem IsEffectiveInseparabilityFun.effectivelyInseparable {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) : A.EffectivelyInseparable B :=
  hg.isEffectiveInseparabilityPartFun.effectivelyInseparable

/-! ### Structural and Transfer Properties -/

/-- Effectively inseparable sets are disjoint. -/
theorem EffectivelyInseparable.disjoint {A B : Set α} (h : A.EffectivelyInseparable B) :
    Disjoint A B := by
  obtain ⟨_, hf⟩ := h; exact hf.disjoint

/-- Swapping arguments of a partial effective inseparability function witnesses effective
inseparability in reverse order. -/
theorem IsEffectiveInseparabilityPartFun.symm {A B : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) :
    B.IsEffectiveInseparabilityPartFun A (Function.swap f) := by
  refine ⟨hf.disjoint.symm, (hf.partrec₂.comp Computable.snd Computable.fst).to₂,
    fun c₁ c₀ hd hB hA ↦ ?_⟩
  obtain ⟨a, ha, hnot⟩ := hf.exists_notMem_union hd.symm hA hB
  exact ⟨a, ha, by rwa [Set.union_comm]⟩

/-- Swapping arguments of a total effective inseparability function witnesses total effective
inseparability in reverse order. -/
theorem IsEffectiveInseparabilityFun.symm {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) :
    B.IsEffectiveInseparabilityFun A (Function.swap g) := by
  refine ⟨hg.disjoint.symm, (hg.computable₂.comp Computable.snd Computable.fst).to₂,
    fun c₁ c₀ hd hB hA ↦ ?_⟩
  have hnot := hg.notMem_union hd.symm hA hB
  rwa [Set.union_comm]

/-- Effective inseparability is symmetric. -/
theorem EffectivelyInseparable.symm {A B : Set α} (h : A.EffectivelyInseparable B) :
    B.EffectivelyInseparable A := by
  obtain ⟨f, hf⟩ := h; exact hf.symm.effectivelyInseparable

/-- Symmetry equivalence for `Set.EffectivelyInseparable`. -/
theorem effectivelyInseparable_comm {A B : Set α} :
    A.EffectivelyInseparable B ↔ B.EffectivelyInseparable A :=
  ⟨EffectivelyInseparable.symm, EffectivelyInseparable.symm⟩

/-- **Effective inseparability implies computable inseparability**: if a computable set `C`
separated `A` from `B`, then `C` and `Cᶜ` would be disjoint c.e. supersets whose union covers `α`,
leaving nowhere for an effective inseparability witness to land. -/
theorem EffectivelyInseparable.computablyInseparable {A B : Set α}
    (hab : A.EffectivelyInseparable B) : A.ComputablyInseparable B := by
  refine ⟨hab.disjoint, fun C hC hAC ↦ ?_⟩
  by_contra hCB
  have hBC : B ⊆ Cᶜ := fun x hxB hxC ↦ hCB ⟨x, hxC, hxB⟩
  obtain ⟨c₁, hc₁⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hC.to_re
  obtain ⟨c₀, hc₀⟩ := (Nat.Partrec.Code.rePred_iff_exists_domSet (W := Cᶜ)).1 hC.not.to_re
  obtain ⟨f, hf⟩ := hab
  obtain ⟨a, -, hnot⟩ := hf.exists_notMem_union
    (by rw [hc₁, hc₀]; exact disjoint_compl_right) (hc₁.symm ▸ hAC) (hc₀.symm ▸ hBC)
  by_cases haC : a ∈ C
  · exact hnot (Or.inl (hc₁.symm ▸ haC))
  · exact hnot (Or.inr (hc₀.symm ▸ haC))

/-- Neither component of an effectively inseparable pair has computable membership (left). -/
theorem EffectivelyInseparable.not_computablePred_left {A B : Set α}
    (hab : A.EffectivelyInseparable B) : ¬ ComputablePred (· ∈ A) :=
  hab.computablyInseparable.not_computablePred_left

/-- Neither component of an effectively inseparable pair has computable membership (right). -/
theorem EffectivelyInseparable.not_computablePred_right {A B : Set α}
    (hab : A.EffectivelyInseparable B) : ¬ ComputablePred (· ∈ B) :=
  hab.computablyInseparable.not_computablePred_right

/-- Any partial effective inseparability witness for `(A, B)` also witnesses effective
inseparability for any disjoint supersets `(A', B')` with `A ⊆ A'` and `B ⊆ B'`. -/
theorem IsEffectiveInseparabilityPartFun.mono {A B A' B' : Set α}
    {f : Nat.Partrec.Code → Nat.Partrec.Code →. α}
    (hf : A.IsEffectiveInseparabilityPartFun B f) (hA : A ⊆ A') (hB : B ⊆ B')
    (hd : Disjoint A' B') : A'.IsEffectiveInseparabilityPartFun B' f :=
  ⟨hd, hf.partrec₂, fun _ _ hc hA' hB' ↦
    hf.exists_notMem_union hc (hA.trans hA') (hB.trans hB')⟩

/-- Any total effective inseparability witness for `(A, B)` also witnesses total effective
inseparability for any disjoint supersets `(A', B')` with `A ⊆ A'` and `B ⊆ B'`. -/
theorem IsEffectiveInseparabilityFun.mono {A B A' B' : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α}
    (hg : A.IsEffectiveInseparabilityFun B g) (hA : A ⊆ A') (hB : B ⊆ B')
    (hd : Disjoint A' B') : A'.IsEffectiveInseparabilityFun B' g :=
  ⟨hd, hg.computable₂, fun _ _ hc hA' hB' ↦
    hg.notMem_union hc (hA.trans hA') (hB.trans hB')⟩

/-- Disjoint supersets of effectively inseparable sets are effectively inseparable. -/
theorem EffectivelyInseparable.mono {A B A' B' : Set α} (hab : A.EffectivelyInseparable B)
    (hA : A ⊆ A') (hB : B ⊆ B') (hd : Disjoint A' B') : A'.EffectivelyInseparable B' := by
  obtain ⟨f, hf⟩ := hab; exact (hf.mono hA hB hd).effectivelyInseparable

end Defs

section ImageTransfer

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Pushforward of a partial effective inseparability witness along a computable map `r : α → β`
sending `A` into `A'` and `B` into `B'` for disjoint `A', B' : Set β`. -/
theorem IsEffectiveInseparabilityPartFun.of_computable_image {A B : Set α} {A' B' : Set β}
    {r : α → β} {f : Nat.Partrec.Code → Nat.Partrec.Code →. α} (hr : Computable r)
    (hf : A.IsEffectiveInseparabilityPartFun B f) (hd : Disjoint A' B')
    (hA : r '' A ⊆ A') (hB : r '' B ⊆ B') :
    ∃ f' : Nat.Partrec.Code → Nat.Partrec.Code →. β, A'.IsEffectiveInseparabilityPartFun B' f' := by
  obtain ⟨ψ, hψ, hdom⟩ := Nat.Partrec.Code.exists_primrec_domSet_preimage hr
  let f' : Nat.Partrec.Code → Nat.Partrec.Code →. β := fun c₁ c₀ ↦ (f (ψ c₁) (ψ c₀)).map r
  have hfComp : Partrec fun p : Nat.Partrec.Code × Nat.Partrec.Code ↦ f (ψ p.1) (ψ p.2) :=
    hf.partrec₂.comp (hψ.to_comp.comp Computable.fst) (hψ.to_comp.comp Computable.snd)
  have hf'Part : Partrec₂ f' := (hfComp.map (hr.comp Computable.snd).to₂).to₂
  refine ⟨f', hd, hf'Part, fun c₁ c₀ hc hA' hB' ↦ ?_⟩
  have hcψ : Disjoint ((ψ c₁).domSet (α := α)) (ψ c₀).domSet := by
    rw [hdom c₁, hdom c₀]; exact hc.preimage r
  have hAψ : A ⊆ (ψ c₁).domSet := by
    rw [hdom c₁, ← Set.image_subset_iff]; exact hA.trans hA'
  have hBψ : B ⊆ (ψ c₀).domSet := by
    rw [hdom c₀, ← Set.image_subset_iff]; exact hB.trans hB'
  obtain ⟨a, ha, hnot⟩ := hf.exists_notMem_union hcψ hAψ hBψ
  refine ⟨r a, (Part.mem_map_iff r).2 ⟨a, ha, rfl⟩, fun hmem ↦ hnot ?_⟩
  rcases hmem with hmem₁ | hmem₀
  · exact Or.inl (by rw [hdom c₁]; exact hmem₁)
  · exact Or.inr (by rw [hdom c₀]; exact hmem₀)

/-- Pushforward of a total effective inseparability witness along a computable map `r : α → β`
sending `A` into `A'` and `B` into `B'` for disjoint `A', B' : Set β`. -/
theorem IsEffectiveInseparabilityFun.of_computable_image {A B : Set α} {A' B' : Set β}
    {r : α → β} {g : Nat.Partrec.Code → Nat.Partrec.Code → α} (hr : Computable r)
    (hg : A.IsEffectiveInseparabilityFun B g) (hd : Disjoint A' B')
    (hA : r '' A ⊆ A') (hB : r '' B ⊆ B') :
    ∃ g' : Nat.Partrec.Code → Nat.Partrec.Code → β, A'.IsEffectiveInseparabilityFun B' g' := by
  obtain ⟨ψ, hψ, hdom⟩ := Nat.Partrec.Code.exists_primrec_domSet_preimage hr
  let g' : Nat.Partrec.Code → Nat.Partrec.Code → β := fun c₁ c₀ ↦ r (g (ψ c₁) (ψ c₀))
  have hg'Comp : Computable₂ g' :=
    hr.comp₂ (hg.computable₂.comp₂ (hψ.to_comp.comp Computable.fst).to₂
      (hψ.to_comp.comp Computable.snd).to₂)
  refine ⟨g', hd, hg'Comp, fun c₁ c₀ hc hA' hB' hmem ↦ ?_⟩
  have hcψ : Disjoint ((ψ c₁).domSet (α := α)) (ψ c₀).domSet := by
    rw [hdom c₁, hdom c₀]; exact hc.preimage r
  have hAψ : A ⊆ (ψ c₁).domSet := by
    rw [hdom c₁, ← Set.image_subset_iff]; exact hA.trans hA'
  have hBψ : B ⊆ (ψ c₀).domSet := by
    rw [hdom c₀, ← Set.image_subset_iff]; exact hB.trans hB'
  apply hg.notMem_union hcψ hAψ hBψ
  rcases hmem with hmem₁ | hmem₀
  · exact Or.inl (by rw [hdom c₁]; exact hmem₁)
  · exact Or.inr (by rw [hdom c₀]; exact hmem₀)

/-- **Pushforward of effective inseparability along a computable map**: if `r : α → β` is
computable, `(A, B)` is effectively inseparable, `A'` and `B'` are disjoint, `r '' A ⊆ A'`, and
`r '' B ⊆ B'`, then `(A', B')` is effectively inseparable. -/
theorem EffectivelyInseparable.of_computable_image {A B : Set α} {A' B' : Set β} {r : α → β}
    (hr : Computable r) (hab : A.EffectivelyInseparable B) (hd : Disjoint A' B')
    (hA : r '' A ⊆ A') (hB : r '' B ⊆ B') : A'.EffectivelyInseparable B' := by
  obtain ⟨f, hf⟩ := hab
  obtain ⟨f', hf'⟩ := hf.of_computable_image hr hd hA hB
  exact hf'.effectivelyInseparable

/-- `Set.MapsTo` form of computable pushforward for `Set.EffectivelyInseparable`. -/
theorem EffectivelyInseparable.of_computable_mapsTo {A B : Set α} {A' B' : Set β} {r : α → β}
    (hr : Computable r) (hab : A.EffectivelyInseparable B) (hd : Disjoint A' B')
    (hA : MapsTo r A A') (hB : MapsTo r B B') : A'.EffectivelyInseparable B' :=
  hab.of_computable_image hr hd hA.image_subset hB.image_subset

/-- Computable bijections preserve and reflect effective inseparability. -/
theorem effectivelyInseparable_iff_of_computable_equiv {A B : Set α} {A' B' : Set β}
    {e : α ≃ β} (he : e.Computable) (hA : ∀ x, x ∈ A ↔ e x ∈ A')
    (hB : ∀ x, x ∈ B ↔ e x ∈ B') :
    A.EffectivelyInseparable B ↔ A'.EffectivelyInseparable B' := by
  refine ⟨fun hab ↦ ?_, fun hab' ↦ ?_⟩
  · have hd' : Disjoint A' B' := Set.disjoint_left.2 fun y hyA' hyB' ↦
      Set.disjoint_left.1 hab.disjoint
        ((hA (e.symm y)).2 (by simpa using hyA'))
        ((hB (e.symm y)).2 (by simpa using hyB'))
    exact hab.of_computable_mapsTo he.1 hd' (fun x hx ↦ (hA x).1 hx) (fun x hx ↦ (hB x).1 hx)
  · have hd : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦
      Set.disjoint_left.1 hab'.disjoint ((hA x).1 hxA) ((hB x).1 hxB)
    exact hab'.of_computable_mapsTo he.2 hd
      (fun y hy ↦ (hA (e.symm y)).2 (by simpa using hy))
      (fun y hy ↦ (hB (e.symm y)).2 (by simpa using hy))

end ImageTransfer

/-! ### Smullyan's Totality Upgrade, Creative Supersets, and Strong Completeness -/

section ProductivityAndCompleteness

private theorem rePred_unionDomPred :
    REPred fun q : ℕ ↦
      ((ofNat Nat.Partrec.Code q.unpair.1.unpair.1).eval q.unpair.2).Dom ∨
        ((ofNat Nat.Partrec.Code q.unpair.1.unpair.2).eval q.unpair.2).Dom := by
  have hp₁ : REPred fun q : ℕ ↦
      ((ofNat Nat.Partrec.Code q.unpair.1.unpair.1).eval q.unpair.2).Dom :=
    (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp
        (Computable.unpair.comp (Computable.fst.comp Computable.unpair))))
      (Computable.snd.comp Computable.unpair)).dom_re
  have hp₂ : REPred fun q : ℕ ↦
      ((ofNat Nat.Partrec.Code q.unpair.1.unpair.2).eval q.unpair.2).Dom :=
    (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp (Computable.snd.comp
        (Computable.unpair.comp (Computable.fst.comp Computable.unpair))))
      (Computable.snd.comp Computable.unpair)).dom_re
  exact hp₁.or hp₂

private noncomputable def unionDomBase : Nat.Partrec.Code :=
  (TauCeti.Enumeration.rePred_iff_exists_code.1 rePred_unionDomPred).choose

private noncomputable def unionDom (c d : Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.curry unionDomBase (Nat.pair (encode c) (encode d))

private theorem primrec₂_unionDom : Primrec₂ unionDom :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const unionDomBase) <|
    Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

private theorem computable₂_unionDom : Computable₂ unionDom :=
  primrec₂_unionDom.to_comp

private theorem eval_unionDom_dom (c d : Nat.Partrec.Code) (n : ℕ) :
    ((unionDom c d).eval n).Dom ↔ (c.eval n).Dom ∨ (d.eval n).Dom := by
  have hc := (TauCeti.Enumeration.rePred_iff_exists_code.1 rePred_unionDomPred).choose_spec
    (Nat.pair (Nat.pair (encode c) (encode d)) n)
  rw [unionDom, Nat.Partrec.Code.eval_curry]
  simpa [unionDomBase] using hc.symm

private theorem domSet_unionDom {α : Type*} [Primcodable α] (c d : Nat.Partrec.Code) :
    (unionDom c d).domSet (α := α) = c.domSet ∪ d.domSet := by
  ext x; simp [eval_unionDom_dom]

section Primcodable

variable {α : Type*} [Primcodable α]

/-- **Smullyan's Totality Upgrade**: if `A` and `B` are computably enumerable and effectively
inseparable via a partial witness, then `(A, B)` admits a **total** computable effective
inseparability function `g : Nat.Partrec.Code → Nat.Partrec.Code → α`. -/
theorem EffectivelyInseparable.exists_isEffectiveInseparabilityFun {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    ∃ g : Nat.Partrec.Code → Nat.Partrec.Code → α, A.IsEffectiveInseparabilityFun B g := by
  obtain ⟨f, hdf, hfp, hfs⟩ := hab
  obtain ⟨cA, hcA⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hA
  obtain ⟨cB, hcB⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hB
  let dSelf (k e : ℕ) : Nat.Partrec.Code :=
    Nat.Partrec.Code.curry (ofNat Nat.Partrec.Code e) k
  have hdSelf (k : ℕ) : Primrec (dSelf k) :=
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.ofNat Nat.Partrec.Code) (Primrec.const k)
  let pParam (m : ℕ) : ℕ := m.unpair.1
  let eSelf (m : ℕ) : ℕ := m.unpair.2.unpair.1
  let xArg (m : ℕ) : ℕ := m.unpair.2.unpair.2
  let tagOf (m : ℕ) : ℕ := (xArg m).unpair.1
  let nOf (m : ℕ) : ℕ := (xArg m).unpair.2
  let c₁Of (m : ℕ) : Nat.Partrec.Code := ofNat Nat.Partrec.Code (pParam m).unpair.1
  let c₀Of (m : ℕ) : Nat.Partrec.Code := ofNat Nat.Partrec.Code (pParam m).unpair.2
  have hpParam : Primrec pParam := Primrec.fst.comp Primrec.unpair
  have heSelf : Primrec eSelf :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hxArg : Primrec xArg :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have htagOf : Primrec tagOf := Primrec.fst.comp (Primrec.unpair.comp hxArg)
  have hnOf : Primrec nOf := Primrec.snd.comp (Primrec.unpair.comp hxArg)
  have hc₁Of : Primrec c₁Of :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp (Primrec.unpair.comp hpParam))
  have hc₀Of : Primrec c₀Of :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp (Primrec.unpair.comp hpParam))
  have htag0 : ComputablePred fun m : ℕ ↦ tagOf m = 0 :=
    (Primrec.eq.comp htagOf (Primrec.const 0)).computablePred
  have hcADom : REPred fun m : ℕ ↦ (cA.eval (nOf m)).Dom :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const cA) hnOf.to_comp).dom_re
  have hcBDom : REPred fun m : ℕ ↦ (cB.eval (nOf m)).Dom :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const cB) hnOf.to_comp).dom_re
  have hc₁Dom : REPred fun m : ℕ ↦ ((c₁Of m).eval (nOf m)).Dom :=
    (Nat.Partrec.Code.eval_part.comp hc₁Of.to_comp hnOf.to_comp).dom_re
  have hc₀Dom : REPred fun m : ℕ ↦ ((c₀Of m).eval (nOf m)).Dom :=
    (Nat.Partrec.Code.eval_part.comp hc₀Of.to_comp hnOf.to_comp).dom_re
  have hfDom : REPred fun m : ℕ ↦ (f (dSelf 0 (eSelf m)) (dSelf 1 (eSelf m))).Dom :=
    (hfp.comp ((hdSelf 0).comp heSelf).to_comp ((hdSelf 1).comp heSelf).to_comp).dom_re
  have hMRe : REPred fun m : ℕ ↦
      (tagOf m = 0 ∧ ((cA.eval (nOf m)).Dom ∨
        ((f (dSelf 0 (eSelf m)) (dSelf 1 (eSelf m))).Dom ∧ ((c₁Of m).eval (nOf m)).Dom))) ∨
      (tagOf m ≠ 0 ∧ ((cB.eval (nOf m)).Dom ∨
        ((f (dSelf 0 (eSelf m)) (dSelf 1 (eSelf m))).Dom ∧ ((c₀Of m).eval (nOf m)).Dom))) :=
    (htag0.to_re.and (hcADom.or (hfDom.and hc₁Dom))).or
      (htag0.not.to_re.and (hcBDom.or (hfDom.and hc₀Dom)))
  obtain ⟨cM, hcM⟩ := TauCeti.Enumeration.rePred_iff_exists_code.1 hMRe
  let master (c₁ c₀ : Nat.Partrec.Code) : Nat.Partrec.Code :=
    Nat.Partrec.Code.fixedPointParam cM (Nat.pair (encode c₁) (encode c₀))
  let d₁ (c₁ c₀ : Nat.Partrec.Code) : Nat.Partrec.Code :=
    Nat.Partrec.Code.curry (master c₁ c₀) 0
  let d₀ (c₁ c₀ : Nat.Partrec.Code) : Nat.Partrec.Code :=
    Nat.Partrec.Code.curry (master c₁ c₀) 1
  have hmaster : Primrec₂ master :=
    Nat.Partrec.Code.primrec₂_fixedPointParam.comp (Primrec.const cM) <|
      Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)
  have hd₁ : Computable₂ d₁ :=
    (Nat.Partrec.Code.primrec₂_curry.comp hmaster (Primrec.const 0)).to_comp
  have hd₀ : Computable₂ d₀ :=
    (Nat.Partrec.Code.primrec₂_curry.comp hmaster (Primrec.const 1)).to_comp
  have hdom₁ (c₁ c₀ : Nat.Partrec.Code) (n : ℕ) :
      ((d₁ c₁ c₀).eval n).Dom ↔
        (cA.eval n).Dom ∨ ((f (d₁ c₁ c₀) (d₀ c₁ c₀)).Dom ∧ (c₁.eval n).Dom) := by
    have hm := hcM (Nat.pair (Nat.pair (encode c₁) (encode c₀))
      (Nat.pair (encode (master c₁ c₀)) (Nat.pair 0 n)))
    rw [Nat.Partrec.Code.eval_curry, Nat.Partrec.Code.eval_fixedPointParam]
    simpa [d₁, d₀, dSelf, pParam, eSelf, xArg, tagOf, nOf, c₁Of, c₀Of] using hm.symm
  have hdom₀ (c₁ c₀ : Nat.Partrec.Code) (n : ℕ) :
      ((d₀ c₁ c₀).eval n).Dom ↔
        (cB.eval n).Dom ∨ ((f (d₁ c₁ c₀) (d₀ c₁ c₀)).Dom ∧ (c₀.eval n).Dom) := by
    have hm := hcM (Nat.pair (Nat.pair (encode c₁) (encode c₀))
      (Nat.pair (encode (master c₁ c₀)) (Nat.pair 1 n)))
    rw [Nat.Partrec.Code.eval_curry, Nat.Partrec.Code.eval_fixedPointParam]
    simpa [d₁, d₀, dSelf, pParam, eSelf, xArg, tagOf, nOf, c₁Of, c₀Of] using hm.symm
  have hfTot (c₁ c₀ : Nat.Partrec.Code) : (f (d₁ c₁ c₀) (d₀ c₁ c₀)).Dom := by
    by_contra hnd
    have hset₁ : (d₁ c₁ c₀).domSet = A := by
      rw [← hcA]; ext x; simp [hdom₁, hnd]
    have hset₀ : (d₀ c₁ c₀).domSet = B := by
      rw [← hcB]; ext x; simp [hdom₀, hnd]
    obtain ⟨a, ha, -⟩ := hfs (d₁ c₁ c₀) (d₀ c₁ c₀) (by rwa [hset₁, hset₀])
      hset₁.symm.subset hset₀.symm.subset
    exact hnd (Part.dom_iff_mem.2 ⟨a, ha⟩)
  let g (c₁ c₀ : Nat.Partrec.Code) : α := (f (d₁ c₁ c₀) (d₀ c₁ c₀)).get (hfTot c₁ c₀)
  have hgComp : Computable₂ g :=
    Computable₂.mk <| (hfp.comp₂ hd₁ hd₀).of_eq_tot fun p ↦ Part.get_mem (hfTot p.1 p.2)
  refine ⟨g, hdf, hgComp, fun c₁ c₀ hc hAc₁ hBc₀ ↦ ?_⟩
  have hset₁ : (d₁ c₁ c₀).domSet (α := α) = c₁.domSet := by
    ext x
    simp only [Nat.Partrec.Code.mem_domSet, hdom₁, hfTot c₁ c₀, true_and]
    exact ⟨fun h ↦ h.elim
      (fun hx ↦ Nat.Partrec.Code.mem_domSet.1 (hAc₁ (hcA ▸ Nat.Partrec.Code.mem_domSet.2 hx))) id,
      Or.inr⟩
  have hset₀ : (d₀ c₁ c₀).domSet (α := α) = c₀.domSet := by
    ext x
    simp only [Nat.Partrec.Code.mem_domSet, hdom₀, hfTot c₁ c₀, true_and]
    exact ⟨fun h ↦ h.elim
      (fun hx ↦ Nat.Partrec.Code.mem_domSet.1 (hBc₀ (hcB ▸ Nat.Partrec.Code.mem_domSet.2 hx))) id,
      Or.inr⟩
  obtain ⟨a, ha, hnot⟩ := hfs (d₁ c₁ c₀) (d₀ c₁ c₀) (by rwa [hset₁, hset₀])
    (hset₁.symm ▸ hAc₁) (hset₀.symm ▸ hBc₀)
  have hga : g c₁ c₀ = a := Part.mem_unique (Part.get_mem (hfTot c₁ c₀)) ha
  rwa [hga, ← hset₁, ← hset₀]

/-- For computably enumerable sets `A` and `B`, effective inseparability coincides with the
existence of a total computable effective inseparability function. -/
theorem effectivelyInseparable_iff_exists_isEffectiveInseparabilityFun {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) :
    A.EffectivelyInseparable B ↔
      ∃ g : Nat.Partrec.Code → Nat.Partrec.Code → α, A.IsEffectiveInseparabilityFun B g :=
  ⟨fun hab ↦ hab.exists_isEffectiveInseparabilityFun hA hB,
    fun ⟨_, hg⟩ ↦ hg.effectivelyInseparable⟩

/-- If `(A, B)` admits a total effective inseparability function and `A, B` are c.e., then `Aᶜ` is
productive (witnessed by feeding `cA` and `unionDom cB c` into `g`). -/
theorem IsEffectiveInseparabilityFun.isProductive_compl_left {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B))
    (hg : A.IsEffectiveInseparabilityFun B g) : Aᶜ.IsProductive := by
  obtain ⟨cA, hcA⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hA
  obtain ⟨cB, hcB⟩ := Nat.Partrec.Code.rePred_iff_exists_domSet.1 hB
  refine isProductive_iff.2 ⟨fun c ↦ g cA (unionDom cB c), isProductiveFun_iff.2
    ⟨hg.computable₂.comp (Computable.const cA)
        (computable₂_unionDom.comp (Computable.const cB) Computable.id),
      fun c hc ↦ ?_⟩⟩
  have hdisj : Disjoint (cA.domSet (α := α)) (unionDom cB c).domSet := by
    rw [hcA, domSet_unionDom, hcB]
    exact hg.disjoint.union_right (Set.disjoint_left.2 fun x hxA hxc ↦ hc hxc hxA)
  have hnot := hg.notMem_union hdisj hcA.symm.subset
    (by rw [domSet_unionDom, hcB]; exact Set.subset_union_left)
  rw [hcA, domSet_unionDom, hcB] at hnot
  exact ⟨fun hxA ↦ hnot (Or.inl hxA), fun hxc ↦ hnot (Or.inr (Or.inr hxc))⟩

/-- Right-hand counterpart of `Set.IsEffectiveInseparabilityFun.isProductive_compl_left`. -/
theorem IsEffectiveInseparabilityFun.isProductive_compl_right {A B : Set α}
    {g : Nat.Partrec.Code → Nat.Partrec.Code → α} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B))
    (hg : A.IsEffectiveInseparabilityFun B g) : Bᶜ.IsProductive :=
  hg.symm.isProductive_compl_left hB hA

/-- If `A` and `B` are c.e. and effectively inseparable, then `Aᶜ` is productive. -/
theorem EffectivelyInseparable.isProductive_compl_left {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    Aᶜ.IsProductive := by
  obtain ⟨g, hg⟩ := hab.exists_isEffectiveInseparabilityFun hA hB
  exact hg.isProductive_compl_left hA hB

/-- If `A` and `B` are c.e. and effectively inseparable, then `Bᶜ` is productive. -/
theorem EffectivelyInseparable.isProductive_compl_right {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    Bᶜ.IsProductive :=
  hab.symm.isProductive_compl_left hB hA

/-- **Smullyan's Creativity Theorem (left)**: if `A` and `B` are c.e. and effectively inseparable,
then `A` is creative. -/
theorem EffectivelyInseparable.isCreative_left {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    A.IsCreative :=
  isCreative_iff.2 ⟨hA, hab.isProductive_compl_left hA hB⟩

/-- **Smullyan's Creativity Theorem (right)**: if `A` and `B` are c.e. and effectively inseparable,
then `B` is creative. -/
theorem EffectivelyInseparable.isCreative_right {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    B.IsCreative :=
  hab.symm.isCreative_left hB hA

/-- If `(A, B)` is effectively inseparable and `A ⊆ A'`, `B ⊆ B'` are disjoint c.e. supersets, then
`A'` is creative (even without assuming `A` or `B` themselves to be c.e.). -/
theorem EffectivelyInseparable.isCreative_superset_left {A B A' B' : Set α}
    (hab : A.EffectivelyInseparable B) (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hd : Disjoint A' B')
    (hA' : REPred (· ∈ A')) (hB' : REPred (· ∈ B')) : A'.IsCreative :=
  (hab.mono hAA' hBB' hd).isCreative_left hA' hB'

/-- **No simple set is effectively inseparable from any c.e. set** (left). -/
theorem Simple.not_effectivelyInseparable_left {A B : Set α} (hA : A.Simple)
    (hB : REPred (· ∈ B)) : ¬ A.EffectivelyInseparable B :=
  fun hab ↦ hA.not_isCreative (hab.isCreative_left hA.rePred hB)

/-- **No simple set is effectively inseparable from any c.e. set** (right). -/
theorem Simple.not_effectivelyInseparable_right {A B : Set α} (hA : REPred (· ∈ A))
    (hB : B.Simple) : ¬ A.EffectivelyInseparable B :=
  fun hab ↦ hB.not_effectivelyInseparable_left hA hab.symm

end Primcodable

section Denumerable

variable {α : Type*} [Denumerable α]

/-- On a denumerable carrier, the first component of any c.e. effectively inseparable pair is
one-one complete. -/
theorem EffectivelyInseparable.isOneOneComplete_left {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    REPred.IsOneOneComplete (· ∈ A) :=
  (hab.isCreative_left hA hB).isOneOneComplete

/-- On a denumerable carrier, the second component of any c.e. effectively inseparable pair is
one-one complete. -/
theorem EffectivelyInseparable.isOneOneComplete_right {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    REPred.IsOneOneComplete (· ∈ B) :=
  hab.symm.isOneOneComplete_left hB hA

/-- On a denumerable carrier, the first component of any c.e. effectively inseparable pair is
many-one complete. -/
theorem EffectivelyInseparable.isManyOneComplete_left {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    REPred.IsManyOneComplete (· ∈ A) :=
  (hab.isOneOneComplete_left hA hB).isManyOneComplete

/-- On a denumerable carrier, the second component of any c.e. effectively inseparable pair is
many-one complete. -/
theorem EffectivelyInseparable.isManyOneComplete_right {A B : Set α}
    (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) (hab : A.EffectivelyInseparable B) :
    REPred.IsManyOneComplete (· ∈ B) :=
  hab.symm.isManyOneComplete_left hB hA

/-- **Strong Completeness of Disjoint Computably Enumerable Supersets (`1`-completeness)**: on a
denumerable carrier, if `(A, B)` is effectively inseparable and `A ⊆ A'`, `B ⊆ B'` are disjoint c.e.
supersets, then `A'` is one-one complete. -/
theorem EffectivelyInseparable.isOneOneComplete_superset_left {A B A' B' : Set α}
    (hab : A.EffectivelyInseparable B) (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hd : Disjoint A' B')
    (hA' : REPred (· ∈ A')) (hB' : REPred (· ∈ B')) :
    REPred.IsOneOneComplete (· ∈ A') :=
  (hab.isCreative_superset_left hAA' hBB' hd hA' hB').isOneOneComplete

/-- **Strong Completeness of Disjoint Computably Enumerable Supersets (`m`-completeness)**: on a
denumerable carrier, if `(A, B)` is effectively inseparable and `A ⊆ A'`, `B ⊆ B'` are disjoint c.e.
supersets, then `A'` is many-one complete. -/
theorem EffectivelyInseparable.isManyOneComplete_superset_left {A B A' B' : Set α}
    (hab : A.EffectivelyInseparable B) (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hd : Disjoint A' B')
    (hA' : REPred (· ∈ A')) (hB' : REPred (· ∈ B')) :
    REPred.IsManyOneComplete (· ∈ A') :=
  (hab.isOneOneComplete_superset_left hAA' hBB' hd hA' hB').isManyOneComplete

end Denumerable

end ProductivityAndCompleteness

/-! ### Diagonal Fibers and Sharpness Witnesses -/

section DiagonalAndWitnesses

/-- **Total effective inseparability of distinct diagonal fibers**: for `b ≠ b'`, the diagonal
fibers `TauCeti.diagonalFiber b` and `TauCeti.diagonalFiber b'` admit a total computable effective
inseparability function constructed via parameterized self-reference and bounded-stage dovetailing
of `Nat.Partrec.Code.evaln`. -/
theorem exists_isEffectiveInseparabilityFun_diagonalFiber {b b' : ℕ} (h : b ≠ b') :
    ∃ g : Nat.Partrec.Code → Nat.Partrec.Code → ℕ,
      (TauCeti.diagonalFiber b).IsEffectiveInseparabilityFun (TauCeti.diagonalFiber b') g := by
  let stepOpt (p : (Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) (k : ℕ) : Option ℕ :=
    cond (Nat.Partrec.Code.evaln k p.1.1 p.2).isSome (some b')
      (cond (Nat.Partrec.Code.evaln k p.1.2 p.2).isSome (some b) none)
  have hstepPrim : Primrec fun q : ((Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) × ℕ ↦
      stepOpt q.1 q.2 := by
    have hk : Primrec fun q : ((Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) × ℕ ↦ q.2 :=
      Primrec.snd
    have hc₁ : Primrec fun q : ((Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) × ℕ ↦ q.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hc₀ : Primrec fun q : ((Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) × ℕ ↦ q.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have he : Primrec fun q : ((Nat.Partrec.Code × Nat.Partrec.Code) × ℕ) × ℕ ↦ q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hev₁ := Nat.Partrec.Code.primrec_evaln.comp ((hk.pair hc₁).pair he)
    have hev₀ := Nat.Partrec.Code.primrec_evaln.comp ((hk.pair hc₀).pair he)
    exact Primrec.cond (Primrec.option_isSome.comp hev₁) (Primrec.const (some b'))
      (Primrec.cond (Primrec.option_isSome.comp hev₀) (Primrec.const (some b))
        (Primrec.const none))
  have hsearch : Partrec fun p : (Nat.Partrec.Code × Nat.Partrec.Code) × ℕ ↦
      Nat.rfindOpt (stepOpt p) :=
    Partrec.rfindOpt hstepPrim.to_comp.to₂
  let packIn (m : ℕ) : (Nat.Partrec.Code × Nat.Partrec.Code) × ℕ :=
    ((ofNat Nat.Partrec.Code m.unpair.1.unpair.1, ofNat Nat.Partrec.Code m.unpair.1.unpair.2),
      m.unpair.2.unpair.1)
  have hpack : Primrec packIn :=
    ((Primrec.ofNat Nat.Partrec.Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))) |>.pair <|
      (Primrec.ofNat Nat.Partrec.Code).comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))).pair
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨cH, hcH⟩ := Nat.Partrec.Code.exists_code.1
    (Partrec.nat_iff.1 (hsearch.comp hpack.to_comp))
  let d (c₁ c₀ : Nat.Partrec.Code) : Nat.Partrec.Code :=
    Nat.Partrec.Code.fixedPointParam cH (Nat.pair (encode c₁) (encode c₀))
  let g (c₁ c₀ : Nat.Partrec.Code) : ℕ := encode (d c₁ c₀)
  have hgPrim : Primrec₂ g :=
    Primrec.encode.comp <|
      Nat.Partrec.Code.primrec₂_fixedPointParam.comp (Primrec.const cH) <|
        Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)
  refine ⟨g, TauCeti.disjoint_diagonalFiber h, hgPrim.to_comp, fun c₁ c₀ hc hA hB hmem ↦ ?_⟩
  have heval : (ofNat Nat.Partrec.Code (g c₁ c₀)).eval (g c₁ c₀) =
      Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀)) := by
    dsimp only [g, d]
    rw [ofNat_encode, Nat.Partrec.Code.eval_fixedPointParam, hcH]
    simp [packIn]
  rcases hmem with hmem₁ | hmem₀
  · have hnot₀ : ¬ (c₀.eval (g c₁ c₀)).Dom := by
      simpa using (Nat.Partrec.Code.mem_domSet (α := ℕ) (a := g c₁ c₀)).not.1
        (Set.disjoint_left.1 hc hmem₁)
    have hnone₀ (k : ℕ) : Nat.Partrec.Code.evaln k c₀ (g c₁ c₀) = none := by
      cases heq : Nat.Partrec.Code.evaln k c₀ (g c₁ c₀) with
      | none => rfl
      | some z =>
        exact False.elim
          (hnot₀ (Part.dom_iff_mem.2 ⟨z, Nat.Partrec.Code.evaln_sound (Option.mem_def.2 heq)⟩))
    have hdom₁ : (c₁.eval (g c₁ c₀)).Dom := by
      simpa using (Nat.Partrec.Code.mem_domSet (α := ℕ) (a := g c₁ c₀)).1 hmem₁
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom₁
    obtain ⟨k₀, hk₀⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    have hstep₀ : b' ∈ stepOpt ((c₁, c₀), g c₁ c₀) k₀ := by
      rw [Option.mem_def] at hk₀; simp [stepOpt, hk₀]
    have hrDom : (Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀))).Dom :=
      Nat.rfindOpt_dom.2 ⟨k₀, b', hstep₀⟩
    let v := (Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀))).get hrDom
    have hvMem : v ∈ Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀)) := Part.get_mem hrDom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hvMem
    have hvEq : v = b' := by
      simp only [stepOpt, hnone₀ k, Option.isSome_none, Bool.cond_false] at hk
      cases h₁ : Nat.Partrec.Code.evaln k c₁ (g c₁ c₀) with
      | none => simp [h₁] at hk
      | some _ =>
        simp only [h₁, Option.isSome_some, Bool.cond_true, Option.mem_def,
          Option.some.injEq] at hk
        exact hk.symm
    have hfib : g c₁ c₀ ∈ TauCeti.diagonalFiber b' := by
      rw [TauCeti.mem_diagonalFiber, heval]; exact hvEq ▸ hvMem
    exact Set.disjoint_left.1 hc hmem₁ (hB hfib)
  · have hnot₁ : ¬ (c₁.eval (g c₁ c₀)).Dom := by
      simpa using (Nat.Partrec.Code.mem_domSet (α := ℕ) (a := g c₁ c₀)).not.1
        (Set.disjoint_right.1 hc hmem₀)
    have hnone₁ (k : ℕ) : Nat.Partrec.Code.evaln k c₁ (g c₁ c₀) = none := by
      cases heq : Nat.Partrec.Code.evaln k c₁ (g c₁ c₀) with
      | none => rfl
      | some z =>
        exact False.elim
          (hnot₁ (Part.dom_iff_mem.2 ⟨z, Nat.Partrec.Code.evaln_sound (Option.mem_def.2 heq)⟩))
    have hdom₀ : (c₀.eval (g c₁ c₀)).Dom := by
      simpa using (Nat.Partrec.Code.mem_domSet (α := ℕ) (a := g c₁ c₀)).1 hmem₀
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom₀
    obtain ⟨k₀, hk₀⟩ := Nat.Partrec.Code.evaln_complete.1 hy
    have hstep₀ : b ∈ stepOpt ((c₁, c₀), g c₁ c₀) k₀ := by
      rw [Option.mem_def] at hk₀; simp [stepOpt, hnone₁ k₀, hk₀]
    have hrDom : (Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀))).Dom :=
      Nat.rfindOpt_dom.2 ⟨k₀, b, hstep₀⟩
    let v := (Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀))).get hrDom
    have hvMem : v ∈ Nat.rfindOpt (stepOpt ((c₁, c₀), g c₁ c₀)) := Part.get_mem hrDom
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hvMem
    have hvEq : v = b := by
      simp only [stepOpt, hnone₁ k, Option.isSome_none, Bool.cond_false] at hk
      cases h₀ : Nat.Partrec.Code.evaln k c₀ (g c₁ c₀) with
      | none => simp [h₀] at hk
      | some _ =>
        simp only [h₀, Option.isSome_some, Bool.cond_true, Option.mem_def,
          Option.some.injEq] at hk
        exact hk.symm
    have hfib : g c₁ c₀ ∈ TauCeti.diagonalFiber b := by
      rw [TauCeti.mem_diagonalFiber, heval]; exact hvEq ▸ hvMem
    exact Set.disjoint_right.1 hc hmem₀ (hA hfib)

/-- **Distinct diagonal fibers are effectively inseparable**: for `b ≠ b'`,
`TauCeti.diagonalFiber b` and `TauCeti.diagonalFiber b'` are effectively inseparable. -/
theorem effectivelyInseparable_diagonalFiber {b b' : ℕ} (h : b ≠ b') :
    (TauCeti.diagonalFiber b).EffectivelyInseparable (TauCeti.diagonalFiber b') := by
  obtain ⟨_, hg⟩ := exists_isEffectiveInseparabilityFun_diagonalFiber h
  exact hg.effectivelyInseparable

/-- Sharpness of `b ≠ b'` in `Set.effectivelyInseparable_diagonalFiber`: no diagonal fiber is
effectively inseparable from itself. -/
theorem not_effectivelyInseparable_diagonalFiber_self (b : ℕ) :
    ¬ (TauCeti.diagonalFiber b).EffectivelyInseparable (TauCeti.diagonalFiber b) := by
  intro hab
  have hmem : encode (Nat.Partrec.Code.const b) ∈ TauCeti.diagonalFiber b := by
    simp [TauCeti.mem_diagonalFiber, Nat.Partrec.Code.eval_const]
  exact Set.disjoint_left.1 hab.disjoint hmem hmem

/-- Positive non-vacuity witness on `ℕ`: there exists a pair of c.e. effectively inseparable sets of
natural numbers. -/
theorem exists_effectivelyInseparable_rePred :
    ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧ A.EffectivelyInseparable B :=
  ⟨TauCeti.diagonalFiber 0, TauCeti.diagonalFiber 1,
    TauCeti.rePred_mem_diagonalFiber 0, TauCeti.rePred_mem_diagonalFiber 1,
    effectivelyInseparable_diagonalFiber zero_ne_one⟩

/-- Positive non-vacuity witness on any denumerable carrier `α`: there exists a pair of c.e.
effectively inseparable subsets of `α`. -/
theorem exists_set_effectivelyInseparable (α : Type*) [Denumerable α] :
    ∃ A B : Set α, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧ A.EffectivelyInseparable B := by
  let A : Set α := {x | encode x ∈ TauCeti.diagonalFiber 0}
  let B : Set α := {x | encode x ∈ TauCeti.diagonalFiber 1}
  have hA : REPred (· ∈ A) := (TauCeti.rePred_mem_diagonalFiber 0).comp Computable.encode
  have hB : REPred (· ∈ B) := (TauCeti.rePred_mem_diagonalFiber 1).comp Computable.encode
  have hd : Disjoint A B := (TauCeti.disjoint_diagonalFiber zero_ne_one).preimage encode
  exact ⟨A, B, hA, hB,
    (effectivelyInseparable_diagonalFiber zero_ne_one).of_computable_mapsTo (Computable.ofNat α) hd
      (fun n hn ↦ by simpa [A] using hn) (fun n hn ↦ by simpa [B] using hn)⟩

/-- No computable set is effectively inseparable from any set on the right. -/
theorem not_effectivelyInseparable_of_computablePred_left {α : Type*} [Primcodable α]
    {A B : Set α} (hA : ComputablePred (· ∈ A)) : ¬ A.EffectivelyInseparable B :=
  fun hab ↦ hab.not_computablePred_left hA

/-- No computable set is effectively inseparable from any set on the left. -/
theorem not_effectivelyInseparable_of_computablePred_right {α : Type*} [Primcodable α]
    {A B : Set α} (hB : ComputablePred (· ∈ B)) : ¬ A.EffectivelyInseparable B :=
  fun hab ↦ hab.not_computablePred_right hB

/-- The empty set `∅ : Set α` is not effectively inseparable from any subset `B : Set α`. -/
theorem not_effectivelyInseparable_empty_left {α : Type*} [Primcodable α] (B : Set α) :
    ¬ (∅ : Set α).EffectivelyInseparable B :=
  not_effectivelyInseparable_of_computablePred_left
    ((Computable.computablePred (p := fun _ : α ↦ False) (Computable.const false)).of_eq
      fun _ ↦ by simp)

/-- No subset `A : Set α` is effectively inseparable from the empty set `∅ : Set α`. -/
theorem not_effectivelyInseparable_empty_right {α : Type*} [Primcodable α] (A : Set α) :
    ¬ A.EffectivelyInseparable (∅ : Set α) :=
  fun hab ↦ not_effectivelyInseparable_empty_left A hab.symm

/-- Negative non-tautology witness on `ℕ`: `{0}` and `{1}` are disjoint c.e. subsets of `ℕ` that are
not effectively inseparable. -/
theorem exists_disjoint_rePred_not_effectivelyInseparable :
    ∃ A B : Set ℕ,
      Disjoint A B ∧ REPred (· ∈ A) ∧ REPred (· ∈ B) ∧ ¬ A.EffectivelyInseparable B := by
  have h0 : ComputablePred (· ∈ ({0} : Set ℕ)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
  have h1 : ComputablePred (· ∈ ({1} : Set ℕ)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).computablePred
  exact ⟨{0}, {1}, by simp, h0.to_re, h1.to_re,
    not_effectivelyInseparable_of_computablePred_left h0⟩

end DiagonalAndWitnesses

end Set

end

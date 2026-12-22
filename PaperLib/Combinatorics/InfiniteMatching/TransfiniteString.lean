module

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.WithBotTop
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Order.Filter.AtTopBot.Map

/-!
# Transfinite Strings, Wojciechowski's Margin $\mu$, and Unconditional Soundness

Foundational Layer 3 formalization of ordinal-indexed transfinite strings in $S \oplus T$,
$G$-saturated strings, Wojciechowski's transfinite margin $\mu(f) \in \overline{\mathbb{Z}}$
(`EInt`), invariance under part maps and order isomorphisms across universes, the exact finite
cardinal difference formula below $\omega$, $+\infty$ absorption, limit attainment, minimal
negative prefixes, and unconditional soundness of $\mu$-admissibility (`IsMuAdmissible`).

## Main declarations

- `BipartiteGraph.restrictLe`, `BipartiteGraph.topRange`, `BipartiteGraph.botRange`: prefix
  restrictions and part ranges of ordinal-indexed sequences in $S \oplus T$.
- `BipartiteGraph.IsSaturated`: $G$-saturated ordinal sequences with successor, limit, and
  induced-subgraph APIs (`IsSaturated.map_induce`, `isSaturated_induce_of_isSaturated`).
- `BipartiteGraph.mu`: Wojciechowski's transfinite margin in `EInt`, with recursion, invariance,
  finite-ordinal formula, $+\infty$ absorption, limit attainment, and minimal negative prefix APIs.
- `BipartiteGraph.eintCard`, `BipartiteGraph.eintCard_botRange_diff_le_mu`,
  `BipartiteGraph.IsMuAdmissible`, `BipartiteGraph.IsMuAdmissible.mu_nonneg`,
  `BipartiteGraph.isMuAdmissible_of_exists_isMatching_coversTop_univ`: unconditional soundness.

## References

* J. Pascal Gollin, Attila Joó, *Matching variables to equations in infinite linear equation
  systems*, arXiv:2211.12917 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w w₁ w₂

namespace BipartiteGraph

/-! ### 1. Initial-Segment Restrictions and Part Ranges -/

section Ranges

variable {S : Type u} {T : Type v}

/-- Initial-segment restriction $f \upharpoonright \beta : \mathrm{Iio}\,\beta \to X$ along
$\beta \le \alpha$. -/
def restrictLe {X : Type*} {α : Ordinal.{w}} (f : Set.Iio α → X) {β : Ordinal.{w}}
    (hβ : β ≤ α) : Set.Iio β → X := fun ξ ↦ f ⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩

theorem restrictLe_def {X : Type*} {α : Ordinal.{w}} (f : Set.Iio α → X) {β : Ordinal.{w}}
    (hβ : β ≤ α) : restrictLe f hβ = fun ξ ↦ f ⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩ := rfl

@[simp, grind =] theorem restrictLe_apply {X : Type*} {α : Ordinal.{w}} (f : Set.Iio α → X)
    {β : Ordinal.{w}} (hβ : β ≤ α) (ξ : Set.Iio β) :
    restrictLe f hβ ξ = f ⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩ := rfl

@[simp] theorem restrictLe_rfl {X : Type*} {α : Ordinal.{w}} (f : Set.Iio α → X) :
    restrictLe f (le_refl α) = f := rfl

@[simp] theorem restrictLe_restrictLe {X : Type*} {α β γ : Ordinal.{w}} (f : Set.Iio α → X)
    (hβ : β ≤ α) (hγ : γ ≤ β) :
    restrictLe (restrictLe f hβ) hγ = restrictLe f (hγ.trans hβ) := rfl

/-- Restricting an injective sequence to an initial segment preserves injectivity. -/
theorem injective_restrictLe {X : Type*} {α β : Ordinal.{w}} {f : Set.Iio α → X}
    (hf : Function.Injective f) (hβ : β ≤ α) : Function.Injective (restrictLe f hβ) :=
  fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hf h))

/-- The set of top-part vertices `s : S` appearing as `Sum.inl s` in the range of `f`. -/
def topRange {ι : Sort*} (f : ι → S ⊕ T) : Set S := {s : S | Sum.inl s ∈ Set.range f}

/-- The set of bottom-part vertices `t : T` appearing as `Sum.inr t` in the range of `f`. -/
def botRange {ι : Sort*} (f : ι → S ⊕ T) : Set T := {t : T | Sum.inr t ∈ Set.range f}

theorem topRange_def {ι : Sort*} (f : ι → S ⊕ T) :
    topRange f = {s : S | Sum.inl s ∈ Set.range f} := rfl

theorem botRange_def {ι : Sort*} (f : ι → S ⊕ T) :
    botRange f = {t : T | Sum.inr t ∈ Set.range f} := rfl

@[simp, grind =] theorem mem_topRange_iff {ι : Sort*} {f : ι → S ⊕ T} {s : S} :
    s ∈ topRange f ↔ ∃ i : ι, f i = Sum.inl s := Iff.rfl

@[simp, grind =] theorem mem_botRange_iff {ι : Sort*} {f : ι → S ⊕ T} {t : T} :
    t ∈ botRange f ↔ ∃ i : ι, f i = Sum.inr t := Iff.rfl

theorem topRange_restrictLe_subset {α β : Ordinal.{w}} (f : Set.Iio α → S ⊕ T) (hβ : β ≤ α) :
    topRange (restrictLe f hβ) ⊆ topRange f :=
  fun _ ⟨ξ, hξ⟩ ↦ ⟨⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩, hξ⟩

theorem botRange_restrictLe_subset {α β : Ordinal.{w}} (f : Set.Iio α → S ⊕ T) (hβ : β ≤ α) :
    botRange (restrictLe f hβ) ⊆ botRange f :=
  fun _ ⟨ξ, hξ⟩ ↦ ⟨⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩, hξ⟩

@[simp] theorem topRange_zero (f : Set.Iio (0 : Ordinal.{w}) → S ⊕ T) : topRange f = ∅ := by
  ext s; simp

@[simp] theorem botRange_zero (f : Set.Iio (0 : Ordinal.{w}) → S ⊕ T) : botRange f = ∅ := by
  ext t; simp

/-- Top range of a `(β + 1)`-sequence whose last entry at `β` is `Sum.inl s`. -/
theorem topRange_add_one_inl {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {s : S}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inl s) :
    topRange f = insert s (topRange (restrictLe f (lt_add_one β).le)) := by
  ext x; simp only [mem_topRange_iff, Set.mem_insert_iff, restrictLe_apply]
  refine ⟨fun ⟨⟨ξ, hξ⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (Order.lt_add_one_iff.mp hξ.out).lt_or_eq with hlt | rfl
    · exact Or.inr ⟨⟨ξ, hlt⟩, hx⟩
    · exact Or.inl (Sum.inl.inj (hx.symm.trans hf))
  · exact h.elim (fun hx ↦ ⟨⟨β, lt_add_one β⟩, hx ▸ hf⟩)
      fun ⟨⟨ξ, hlt⟩, hx⟩ ↦ ⟨⟨ξ, lt_of_lt_of_le hlt.out (lt_add_one β).le⟩, hx⟩

/-- Top range of a `(β + 1)`-sequence whose last entry at `β` is `Sum.inr t`. -/
theorem topRange_add_one_inr {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {t : T}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inr t) :
    topRange f = topRange (restrictLe f (lt_add_one β).le) := by
  ext x; simp only [mem_topRange_iff, restrictLe_apply]
  refine ⟨fun ⟨⟨ξ, hξ⟩, hx⟩ ↦ ?_, fun ⟨⟨ξ, hlt⟩, hx⟩ ↦
    ⟨⟨ξ, lt_of_lt_of_le hlt.out (lt_add_one β).le⟩, hx⟩⟩
  rcases (Order.lt_add_one_iff.mp hξ.out).lt_or_eq with hlt | rfl
  · exact ⟨⟨ξ, hlt⟩, hx⟩
  · nomatch hf.symm.trans hx

/-- Bottom range of a `(β + 1)`-sequence whose last entry at `β` is `Sum.inl s`. -/
theorem botRange_add_one_inl {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {s : S}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inl s) :
    botRange f = botRange (restrictLe f (lt_add_one β).le) := by
  ext y; simp only [mem_botRange_iff, restrictLe_apply]
  refine ⟨fun ⟨⟨ξ, hξ⟩, hy⟩ ↦ ?_, fun ⟨⟨ξ, hlt⟩, hy⟩ ↦
    ⟨⟨ξ, lt_of_lt_of_le hlt.out (lt_add_one β).le⟩, hy⟩⟩
  rcases (Order.lt_add_one_iff.mp hξ.out).lt_or_eq with hlt | rfl
  · exact ⟨⟨ξ, hlt⟩, hy⟩
  · nomatch hf.symm.trans hy

/-- Bottom range of a `(β + 1)`-sequence whose last entry at `β` is `Sum.inr t`. -/
theorem botRange_add_one_inr {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {t : T}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inr t) :
    botRange f = insert t (botRange (restrictLe f (lt_add_one β).le)) := by
  ext y; simp only [mem_botRange_iff, Set.mem_insert_iff, restrictLe_apply]
  refine ⟨fun ⟨⟨ξ, hξ⟩, hy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (Order.lt_add_one_iff.mp hξ.out).lt_or_eq with hlt | rfl
    · exact Or.inr ⟨⟨ξ, hlt⟩, hy⟩
    · exact Or.inl (Sum.inr.inj (hy.symm.trans hf))
  · exact h.elim (fun hy ↦ ⟨⟨β, lt_add_one β⟩, hy ▸ hf⟩)
      fun ⟨⟨ξ, hlt⟩, hy⟩ ↦ ⟨⟨ξ, lt_of_lt_of_le hlt.out (lt_add_one β).le⟩, hy⟩

/-- At a limit ordinal `α`, `topRange f` is the union of `topRange` over proper prefixes `β < α`. -/
theorem topRange_limit_eq_iUnion {α : Ordinal.{w}} (hα : Order.IsSuccLimit α)
    (f : Set.Iio α → S ⊕ T) :
    topRange f = ⋃ β : Set.Iio α, topRange (restrictLe f β.property.out.le) := by
  ext s; simp only [Set.mem_iUnion, mem_topRange_iff, restrictLe_apply]
  exact ⟨fun ⟨⟨ξ, hξ⟩, hs⟩ ↦ ⟨⟨ξ + 1, hα.add_one_lt hξ.out⟩, ⟨ξ, lt_add_one ξ⟩, hs⟩,
    fun ⟨β, ⟨ξ, hξ⟩, hs⟩ ↦ ⟨⟨ξ, hξ.out.trans β.property.out⟩, hs⟩⟩

/-- At a limit ordinal `α`, `botRange f` is the union of `botRange` over proper prefixes `β < α`. -/
theorem botRange_limit_eq_iUnion {α : Ordinal.{w}} (hα : Order.IsSuccLimit α)
    (f : Set.Iio α → S ⊕ T) :
    botRange f = ⋃ β : Set.Iio α, botRange (restrictLe f β.property.out.le) := by
  ext t; simp only [Set.mem_iUnion, mem_botRange_iff, restrictLe_apply]
  exact ⟨fun ⟨⟨ξ, hξ⟩, ht⟩ ↦ ⟨⟨ξ + 1, hα.add_one_lt hξ.out⟩, ⟨ξ, lt_add_one ξ⟩, ht⟩,
    fun ⟨β, ⟨ξ, hξ⟩, ht⟩ ↦ ⟨⟨ξ, hξ.out.trans β.property.out⟩, ht⟩⟩

end Ranges

/-! ### 2. Saturated Transfinite Strings -/

section Saturated

variable {S : Type u} {T : Type v}

/-- An ordinal-indexed sequence `f : Set.Iio α → S ⊕ T` is *`G`-saturated* if whenever `f ξ` is a
top vertex `Sum.inl s`, its entire neighborhood `G.topNeighborSet s` has already appeared in
`botRange (restrictLe f ξ.2.out.le)` strictly before `ξ`. -/
def IsSaturated (G : BipartiteGraph S T) {α : Ordinal.{w}} (f : Set.Iio α → S ⊕ T) : Prop :=
  ∀ (ξ : Set.Iio α) (s : S), f ξ = Sum.inl s →
    G.topNeighborSet s ⊆ botRange (restrictLe f ξ.property.out.le)

@[grind =] theorem isSaturated_def (G : BipartiteGraph S T) {α : Ordinal.{w}}
    (f : Set.Iio α → S ⊕ T) :
    G.IsSaturated f ↔ ∀ (ξ : Set.Iio α) (s : S), f ξ = Sum.inl s →
      G.topNeighborSet s ⊆ botRange (restrictLe f ξ.property.out.le) := Iff.rfl

@[simp] theorem isSaturated_zero (G : BipartiteGraph S T)
    (f : Set.Iio (0 : Ordinal.{w}) → S ⊕ T) : G.IsSaturated f :=
  fun ξ ↦ False.elim (not_lt_bot ξ.property.out)

/-- Initial-segment restrictions of a `G`-saturated sequence remain `G`-saturated. -/
theorem IsSaturated.restrictLe {G : BipartiteGraph S T} {α β : Ordinal.{w}}
    {f : Set.Iio α → S ⊕ T} (hf : G.IsSaturated f) (hβ : β ≤ α) :
    G.IsSaturated (BipartiteGraph.restrictLe f hβ) :=
  fun ξ s hξ ↦ hf ⟨ξ.val, lt_of_lt_of_le ξ.property.out hβ⟩ s hξ

/-- Successor characterization of `IsSaturated` at `β + 1`. -/
theorem isSaturated_add_one_iff {G : BipartiteGraph S T} {β : Ordinal.{w}}
    (f : Set.Iio (β + 1) → S ⊕ T) :
    G.IsSaturated f ↔
      G.IsSaturated (restrictLe f (lt_add_one β).le) ∧
        ∀ s : S, f ⟨β, lt_add_one β⟩ = Sum.inl s →
          G.topNeighborSet s ⊆ botRange (restrictLe f (lt_add_one β).le) := by
  refine ⟨fun hf ↦ ⟨hf.restrictLe (lt_add_one β).le, hf ⟨β, lt_add_one β⟩⟩,
    fun ⟨hprev, hlast⟩ ⟨ξ, hξ⟩ s hs ↦ ?_⟩
  rcases (Order.lt_add_one_iff.mp hξ.out).lt_or_eq with hlt | rfl
  · exact hprev ⟨ξ, hlt⟩ s hs
  · exact hlast s hs

/-- Limit characterization of `IsSaturated`: at a limit ordinal `α`, `f` is `G`-saturated iff
every proper initial segment `restrictLe f β.2.out.le` (`β < α`) is `G`-saturated. -/
theorem isSaturated_limit_iff {G : BipartiteGraph S T} {α : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) (f : Set.Iio α → S ⊕ T) :
    G.IsSaturated f ↔ ∀ β : Set.Iio α, G.IsSaturated (restrictLe f β.property.out.le) :=
  ⟨fun hf β ↦ hf.restrictLe β.property.out.le,
    fun h ⟨ξ, hξ⟩ s hs ↦ h ⟨ξ + 1, hα.add_one_lt hξ.out⟩ ⟨ξ, lt_add_one ξ⟩ s hs⟩

/-- Every top vertex appearing in a `G`-saturated sequence has all of its `G`-neighbors in
`botRange f`. -/
theorem IsSaturated.topNeighborSet_subset_botRange {G : BipartiteGraph S T} {α : Ordinal.{w}}
    {f : Set.Iio α → S ⊕ T} (hf : G.IsSaturated f) {s : S} (hs : s ∈ topRange f) :
    G.topNeighborSet s ⊆ botRange f :=
  let ⟨ξ, hξ⟩ := hs; (hf ξ s hξ).trans (botRange_restrictLe_subset f ξ.property.out.le)

/-- Pushing a saturated sequence in `G.induce S' T'` to `G` preserves saturation whenever every
`s ∈ S'` has `G.topNeighborSet s ⊆ T'`. -/
theorem IsSaturated.map_induce {G : BipartiteGraph S T} {S' : Set S} {T' : Set T}
    (hclosed : ∀ s ∈ S', G.topNeighborSet s ⊆ T') {α : Ordinal.{w}}
    {f : Set.Iio α → S' ⊕ T'} (hf : (G.induce S' T').IsSaturated f) :
    G.IsSaturated (Sum.map Subtype.val Subtype.val ∘ f) := by
  intro ξ s hs t ht
  rcases hfx : f ξ with ⟨s', hs'⟩ | ⟨t', ht'⟩
  · simp only [Function.comp_apply, hfx, Sum.map_inl, Sum.inl.injEq] at hs; subst hs
    have htT' : t ∈ T' := hclosed s' hs' ht
    obtain ⟨η, hη⟩ := hf ξ ⟨s', hs'⟩ hfx (show (⟨t, htT'⟩ : T') ∈ _ from ht)
    rw [restrictLe_apply] at hη
    exact ⟨η, by simp [Function.comp_apply, hη]⟩
  · simp [Function.comp_apply, hfx] at hs

/-- Any sequence in `S' ⊕ T'` whose image in `S ⊕ T` is `G`-saturated is
`(G.induce S' T')`-saturated with no extra hypotheses on `(S', T')`. -/
theorem isSaturated_induce_of_isSaturated {G : BipartiteGraph S T} {S' : Set S} {T' : Set T}
    {α : Ordinal.{w}} {f : Set.Iio α → S' ⊕ T'}
    (hf : G.IsSaturated (Sum.map Subtype.val Subtype.val ∘ f)) :
    (G.induce S' T').IsSaturated f := by
  intro ξ s' hs' t' ht'
  have hcomp : (Sum.map Subtype.val Subtype.val ∘ f) ξ = Sum.inl s'.val := by
    simp [Function.comp_apply, hs']
  obtain ⟨η, hη⟩ := hf ξ s'.val hcomp ((induce_adj G S' T' s' t').mp ht')
  rw [restrictLe_apply] at hη
  refine ⟨η, ?_⟩
  rw [restrictLe_apply]
  rcases hfy : f ⟨η.val, lt_of_lt_of_le η.property.out ξ.property.out.le⟩ with a | b
  · simp [Function.comp_apply, hfy] at hη
  · simp only [Function.comp_apply, hfy, Sum.map_inr, Sum.inr.injEq] at hη
    exact congrArg Sum.inr (Subtype.ext hη)

end Saturated

/-! ### 3. Wojciechowski's Transfinite Margin `mu` -/

section Margin

variable {S : Type u} {T : Type v}

/-- Wojciechowski's transfinite margin $\mu(f) \in \overline{\mathbb{Z}}$ (`EInt`) of an
ordinal-indexed sequence `f : Set.Iio α → S ⊕ T`, defined by transfinite recursion on `α`:
`0` at `0`, `prev - 1` at `Sum.inl s`, `prev + 1` at `Sum.inr t`, and `Filter.liminf` along
`Filter.atTop` at limit ordinals. -/
noncomputable def mu {S : Type u} {T : Type v} {α : Ordinal.{w}}
    (f : Set.Iio α → S ⊕ T) : EInt :=
  Ordinal.limitRecOn (motive := fun α ↦ (Set.Iio α → S ⊕ T) → EInt) α
    (fun _ ↦ 0)
    (fun β ih g ↦
      let prev := ih (restrictLe g (lt_add_one β).le)
      match g ⟨β, lt_add_one β⟩ with
      | Sum.inl _ => prev + ((-1 : ℤ) : EInt)
      | Sum.inr _ => prev + ((1 : ℤ) : EInt))
    (fun α _ ih g ↦
      Filter.liminf (fun β : Set.Iio α ↦ ih β.val β.property.out
          (restrictLe g β.property.out.le)) Filter.atTop)
    f

@[simp] theorem mu_zero (f : Set.Iio (0 : Ordinal.{w}) → S ⊕ T) : mu f = 0 := by simp [mu]

/-- Successor recursion equation for `mu` when the entry at `β` lies in `S`. -/
theorem mu_add_one_inl {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {s : S}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inl s) :
    mu f = mu (restrictLe f (lt_add_one β).le) + ((-1 : ℤ) : EInt) := by
  unfold mu; rw [Ordinal.limitRecOn_add_one]; dsimp only; rw [hf]

/-- Successor recursion equation for `mu` when the entry at `β` lies in `T`. -/
theorem mu_add_one_inr {β : Ordinal.{w}} {f : Set.Iio (β + 1) → S ⊕ T} {t : T}
    (hf : f ⟨β, lt_add_one β⟩ = Sum.inr t) :
    mu f = mu (restrictLe f (lt_add_one β).le) + ((1 : ℤ) : EInt) := by
  unfold mu; rw [Ordinal.limitRecOn_add_one]; dsimp only; rw [hf]

/-- Limit recursion equation for `mu` at a limit ordinal `α`. -/
theorem mu_limit {α : Ordinal.{w}} (hα : Order.IsSuccLimit α) (f : Set.Iio α → S ⊕ T) :
    mu f = Filter.liminf (fun β : Set.Iio α ↦ mu
        (restrictLe f β.property.out.le)) Filter.atTop := by
  unfold mu; rw [Ordinal.limitRecOn_limit _ _ _ _ hα]

/-- Explicit `⨆`–`⨅` tail formula for `mu` at a limit ordinal `α`. -/
theorem mu_limit_eq_iSup_iInf {α : Ordinal.{w}} (hα : Order.IsSuccLimit α)
    (f : Set.Iio α → S ⊕ T) :
    mu f = ⨆ γ : Set.Iio α, ⨅ β ∈ Set.Ici γ, mu (restrictLe f β.property.out.le) := by
  have hne : Nonempty (Set.Iio α) := ⟨⟨0, hα.bot_lt⟩⟩
  rw [mu_limit hα f, Filter.atTop_basis.liminf_eq_iSup_iInf]; simp

/-- `mu` is invariant under mapping top and bottom parts via `Sum.map g₁ g₂`. -/
@[simp] theorem mu_comp_sumMap {S₁ T₁ S₂ T₂ : Type*} (g₁ : S₁ → S₂) (g₂ : T₁ → T₂)
    {α : Ordinal.{w}} (f : Set.Iio α → S₁ ⊕ T₁) :
    mu (Sum.map g₁ g₂ ∘ f) = mu f := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rcases hlast : f ⟨β, lt_add_one β⟩ with s | t
    · have hlast' : (Sum.map g₁ g₂ ∘ f) ⟨β, lt_add_one β⟩ = Sum.inl (g₁ s) := by simp [hlast]
      rw [mu_add_one_inl hlast', mu_add_one_inl hlast, ← ih]; rfl
    · have hlast' : (Sum.map g₁ g₂ ∘ f) ⟨β, lt_add_one β⟩ = Sum.inr (g₂ t) := by simp [hlast]
      rw [mu_add_one_inr hlast', mu_add_one_inr hlast, ← ih]; rfl
  | limit α hα ih =>
    rw [mu_limit hα, mu_limit hα]
    congr 1 with β
    exact ih β.val β.property.out (restrictLe f β.property.out.le)

private def iioCongr {a b : Ordinal.{w₂}} (h : a = b) : Set.Iio a ≃o Set.Iio b where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def restrictOrderIsoIio {α₁ : Ordinal.{w₁}} {α₂ : Ordinal.{w₂}}
    (e : Set.Iio α₁ ≃o Set.Iio α₂) (β₁ : Set.Iio α₁) :
    Set.Iio β₁.val ≃o Set.Iio (e β₁).val where
  toFun ξ := ⟨(e ⟨ξ.val, ξ.property.out.trans β₁.property.out⟩).val,
    Subtype.mk_lt_mk.mp (e.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr ξ.property.out))⟩
  invFun η := ⟨(e.symm ⟨η.val, η.property.out.trans (e β₁).property.out⟩).val, by
    have hlt : e.symm ⟨η.val, η.property.out.trans (e β₁).property.out⟩ < e.symm (e β₁) :=
      e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr η.property.out)
    have hEq : e.symm (e β₁) = β₁ := e.symm_apply_apply β₁
    rw [hEq] at hlt; exact Subtype.mk_lt_mk.mp hlt⟩
  left_inv ξ := by
    dsimp only; ext
    exact congrArg (Subtype.val : Set.Iio α₁ →
        _) (e.symm_apply_apply ⟨ξ.val, ξ.property.out.trans β₁.property.out⟩)
  right_inv η := by
    dsimp only; ext
    exact congrArg (Subtype.val : Set.Iio α₂ → _)
      (e.apply_symm_apply ⟨η.val, η.property.out.trans (e β₁).property.out⟩)
  map_rel_iff' {ξ₁ ξ₂} := by simp only [Equiv.coe_fn_mk]; exact e.le_iff_le

/-- `mu` is invariant under precomposition with an order isomorphism `Set.Iio α₁ ≃o Set.Iio α₂`,
even across distinct ordinal universes `w₁` and `w₂`. -/
theorem mu_comp_orderIso {α₁ : Ordinal.{w₁}} {α₂ : Ordinal.{w₂}}
    (f : Set.Iio α₂ → S ⊕ T) (e : Set.Iio α₁ ≃o Set.Iio α₂) :
    mu (f ∘ e) = mu f := by
  induction α₁ using Ordinal.limitRecOn generalizing α₂ with
  | zero =>
    have hα₂ : α₂ = 0 := by
      by_contra hne; exact not_lt_bot (e.symm ⟨0, pos_iff_ne_zero.mpr hne⟩).property.out
    subst hα₂; simp
  | add_one β₁ ih =>
    let top₁ : Set.Iio (β₁ + 1) := ⟨β₁, lt_add_one β₁⟩
    have hmax₂ : ∀ y : Set.Iio α₂, y ≤ e top₁ := fun y ↦ by
      rw [← e.apply_symm_apply y, e.le_iff_le]
      exact Subtype.mk_le_mk.mpr (Order.lt_add_one_iff.mp (e.symm y).property.out)
    obtain ⟨β₂, hβ₂_eq, rfl⟩ : ∃ β₂ : Ordinal.{w₂}, (e top₁).val = β₂ ∧ α₂ = β₂ + 1 := by
      refine ⟨(e top₁).val, rfl, le_antisymm ?_ (Order.add_one_le_of_lt (e top₁).property.out)⟩
      by_contra hnot
      exact (lt_add_one (e top₁).val).not_ge
        (Subtype.mk_le_mk.mp (hmax₂ ⟨(e top₁).val + 1, lt_of_not_ge hnot⟩))
    have htop_eq : e top₁ = ⟨β₂, lt_add_one β₂⟩ := Subtype.ext hβ₂_eq
    let e' : Set.Iio β₁ ≃o Set.Iio β₂ := (restrictOrderIsoIio e top₁).trans (iioCongr hβ₂_eq)
    have hrest : restrictLe (f ∘ e) (lt_add_one β₁).le = restrictLe f (lt_add_one β₂).le ∘ e' := by
      ext ξ; simp [e', restrictOrderIsoIio, iioCongr]
    have hval : (f ∘ e) ⟨β₁, lt_add_one β₁⟩ = f ⟨β₂, lt_add_one β₂⟩ := congrArg f htop_eq
    rcases hlast : f ⟨β₂, lt_add_one β₂⟩ with s | t
    · rw [mu_add_one_inl (hval.trans hlast), mu_add_one_inl hlast, hrest, ih _ e']
    · rw [mu_add_one_inr (hval.trans hlast), mu_add_one_inr hlast, hrest, ih _ e']
  | limit α₁ hα₁ ih =>
    have hα₂ : Order.IsSuccLimit α₂ := by
      rw [Ordinal.isSuccLimit_iff]
      refine ⟨fun h0 ↦ ?_, ?_⟩
      · subst h0; exact not_lt_bot (e ⟨0, hα₁.bot_lt⟩).property.out
      · rw [Order.isSuccPrelimit_iff_succ_lt]
        intro β₂ hβ₂
        have hlt₁ : (e.symm ⟨β₂, hβ₂⟩).val + 1 < α₁ :=
            hα₁.add_one_lt (e.symm ⟨β₂, hβ₂⟩).property.out
        have hlt₂ : e.symm ⟨β₂, hβ₂⟩ < ⟨(e.symm ⟨β₂, hβ₂⟩).val + 1, hlt₁⟩ :=
          Subtype.mk_lt_mk.mpr (lt_add_one _)
        have hlt₃ : (⟨β₂, hβ₂⟩ : Set.Iio α₂) < e ⟨(e.symm ⟨β₂, hβ₂⟩).val + 1, hlt₁⟩ := by
          simpa using e.lt_iff_lt.mpr hlt₂
        exact (Order.succ_le_of_lt (Subtype.mk_lt_mk.mp hlt₃)).trans_lt
          (e ⟨(e.symm ⟨β₂, hβ₂⟩).val + 1, hlt₁⟩).property.out
    rw [mu_limit hα₁, mu_limit hα₂]
    have hstep : (fun β₁ : Set.Iio α₁ ↦ mu (restrictLe (f ∘ e) β₁.property.out.le)) =
        (fun β₂ : Set.Iio α₂ ↦ mu (restrictLe f β₂.property.out.le)) ∘ e := by
      ext β₁
      have hrest : restrictLe (f ∘ e) β₁.property.out.le =
          restrictLe f (e β₁).property.out.le ∘ restrictOrderIsoIio e β₁ := by
        ext ξ; simp [restrictOrderIsoIio]
      rw [Function.comp_apply, hrest, ih β₁.val β₁.property.out _ (restrictOrderIsoIio e β₁)]
    rw [hstep, Filter.liminf_comp, e.map_atTop]

/-- `G`-saturation is invariant under precomposition with an order isomorphism
`Set.Iio α₁ ≃o Set.Iio α₂`. -/
theorem isSaturated_comp_orderIso_iff (G : BipartiteGraph S T)
    {α₁ : Ordinal.{w₁}} {α₂ : Ordinal.{w₂}}
    (f : Set.Iio α₂ → S ⊕ T) (e : Set.Iio α₁ ≃o Set.Iio α₂) :
    G.IsSaturated (f ∘ e) ↔ G.IsSaturated f := by
  have hbot : ∀ ξ : Set.Iio α₁,
      botRange (restrictLe (f ∘ e) ξ.property.out.le) =
          botRange (restrictLe f (e ξ).property.out.le) := by
    intro ξ; ext t; simp only [mem_botRange_iff, restrictLe_apply, Function.comp_apply]
    exact ⟨fun ⟨η, hη⟩ ↦ ⟨restrictOrderIsoIio e ξ η, by simpa [restrictOrderIsoIio] using hη⟩,
      fun ⟨η, hη⟩ ↦ ⟨(restrictOrderIsoIio e ξ).symm η, by simpa [restrictOrderIsoIio] using hη⟩⟩
  refine ⟨fun hsat ξ₂ s hs ↦ ?_, fun hsat ξ₁ s hs ↦ hbot ξ₁ ▸ hsat (e ξ₁) s hs⟩
  obtain ⟨ξ₁, rfl⟩ := e.surjective ξ₂; exact hbot ξ₁ ▸ hsat ξ₁ s hs

/-- For any ordinal `α < ω`, `topRange f` and `botRange f` are finite. -/
theorem finite_topRange_of_lt_omega0 {α : Ordinal.{w}} (hα : α < Ordinal.omega0)
    (f : Set.Iio α → S ⊕ T) : (topRange f).Finite := by
  have hfin : Finite (Set.Iio α) := Set.finite_coe_iff.mpr (Ordinal.finite_Iio_of_lt_omega0 hα)
  exact (Set.finite_range f).preimage Sum.inl_injective.injOn

/-- For any ordinal `α < ω`, `botRange f` is finite. -/
theorem finite_botRange_of_lt_omega0 {α : Ordinal.{w}} (hα : α < Ordinal.omega0)
    (f : Set.Iio α → S ⊕ T) : (botRange f).Finite := by
  have hfin : Finite (Set.Iio α) := Set.finite_coe_iff.mpr (Ordinal.finite_Iio_of_lt_omega0 hα)
  exact (Set.finite_range f).preimage Sum.inr_injective.injOn

/-- Exact finite-ordinal margin formula: for an injective string `f : Set.Iio α → S ⊕ T` of finite
length `α < ω`, `mu f = |botRange f| - |topRange f|`. -/
theorem mu_eq_ncard_sub_of_lt_omega0 {α : Ordinal.{w}} (hα : α < Ordinal.omega0)
    {f : Set.Iio α → S ⊕ T} (hf : Function.Injective f) :
    mu f = ((((botRange f).ncard : ℤ) - ((topRange f).ncard : ℤ) : ℤ) : EInt) := by
  induction α using Ordinal.limitRecOn with
  | zero => simp; rfl
  | add_one β ih =>
    have hlt_β : β < Ordinal.omega0 := (lt_add_one β).trans hα
    have hf' : Function.Injective (restrictLe f (lt_add_one β).le) := injective_restrictLe hf _
    have hnotMem : f ⟨β, lt_add_one β⟩ ∉ Set.range (restrictLe f (lt_add_one β).le) := by
      rintro ⟨ξ, hξ⟩; exact ξ.property.out.ne (Subtype.mk.inj (hf hξ))
    rcases hlast : f ⟨β, lt_add_one β⟩ with s | t
    · have hs_not : s ∉ topRange (restrictLe f (lt_add_one β).le) :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have hfin_top := finite_topRange_of_lt_omega0 hlt_β (restrictLe f (lt_add_one β).le)
      rw [mu_add_one_inl hlast, ih hlt_β hf', topRange_add_one_inl hlast,
        botRange_add_one_inl hlast, Set.ncard_insert_of_notMem hs_not hfin_top]
      change (((((botRange (restrictLe f (lt_add_one β).le)).ncard : ℤ) -
        ((topRange (restrictLe f (lt_add_one β).le)).ncard : ℤ)) + (-1 : ℤ) : ℤ) : EInt) = _
      congr 1; omega
    · have ht_not : t ∉ botRange (restrictLe f (lt_add_one β).le) :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have hfin_bot := finite_botRange_of_lt_omega0 hlt_β (restrictLe f (lt_add_one β).le)
      rw [mu_add_one_inr hlast, ih hlt_β hf', topRange_add_one_inr hlast,
        botRange_add_one_inr hlast, Set.ncard_insert_of_notMem ht_not hfin_bot]
      change (((((botRange (restrictLe f (lt_add_one β).le)).ncard : ℤ) -
        ((topRange (restrictLe f (lt_add_one β).le)).ncard : ℤ)) + (1 : ℤ) : ℤ) : EInt) = _
      congr 1; omega
  | limit α hlim _ =>
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact False.elim (Order.not_isSuccLimit_natCast n hlim)

private lemma top_add_int_coe (k : ℤ) : (⊤ : EInt) + ((k : ℤ) : EInt) = ⊤ := rfl

/-- Absorption of `+∞` (`⊤ : EInt`) along transfinite extensions: if `mu (restrictLe f hγ) = ⊤`
for some `γ ≤ α`, then `mu f = ⊤`. -/
theorem mu_eq_top_of_restrictLe_eq_top {α γ : Ordinal.{w}} {f : Set.Iio α → S ⊕ T}
    (hγ : γ ≤ α) (htop : mu (restrictLe f hγ) = ⊤) : mu f = ⊤ := by
  induction α using Ordinal.limitRecOn with
  | zero => obtain rfl : γ = 0 := nonpos_iff_eq_zero.mp hγ; simpa using htop
  | add_one β ih =>
    rcases hγ.eq_or_lt with rfl | hlt
    · simpa using htop
    · have hprev : mu (restrictLe f (lt_add_one β).le) = ⊤ :=
        ih (Order.lt_add_one_iff.mp hlt) (by simpa using htop)
      rcases hlast : f ⟨β, lt_add_one β⟩ with s | t
      · rw [mu_add_one_inl hlast, hprev, top_add_int_coe]
      · rw [mu_add_one_inr hlast, hprev, top_add_int_coe]
  | limit α hα ih =>
    rcases hγ.eq_or_lt with rfl | hlt
    · simpa using htop
    · rw [mu_limit_eq_iSup_iInf hα f, eq_top_iff]
      exact le_iSup_of_le ⟨γ, hlt⟩ (le_iInf₂ fun β hβ ↦
        (ih β.val β.property.out (Subtype.mk_le_mk.mp hβ) (by simpa using htop)).ge)

private lemma exists_int_of_nonneg_of_ne_top {x : EInt} (h0 : 0 ≤ x) (htop : x ≠ ⊤) :
    ∃ z : ℤ, 0 ≤ z ∧ x = (z : EInt) := by
  induction x using WithBotTop.rec with
  | bot => exact False.elim ((WithBot.bot_lt_coe (0 : WithTop ℤ)).not_ge h0)
  | coe z => exact ⟨z, WithBotTop.coe_le_coe.mp h0, rfl⟩
  | top => exact False.elim (htop rfl)

/-- Unbounded attainment of `mu f` at a limit ordinal `α`: if every proper prefix has finite
non-negative `mu` and `mu f ≠ ⊤`, then `mu f` is a non-negative integer and is attained cofinally
below `α`. -/
theorem exists_lt_mu_restrictLe_eq_of_limit {α : Ordinal.{w}} (hα : Order.IsSuccLimit α)
    {f : Set.Iio α → S ⊕ T}
    (hfin : ∀ β : Set.Iio α, 0 ≤ mu (restrictLe f β.property.out.le) ∧
        mu (restrictLe f β.property.out.le) ≠ ⊤)
    (hmu : mu f ≠ ⊤) :
    (∃ k : ℕ, mu f = ((k : ℤ) : EInt)) ∧
      ∀ γ < α, ∃ (β : Ordinal.{w}) (hβ : β < α), γ ≤ β ∧ mu (restrictLe f hβ.le) = mu f := by
  have h0_le : 0 ≤ mu f := (mu_limit_eq_iSup_iInf hα f).symm ▸
    le_iSup_of_le ⟨0, hα.bot_lt⟩ (le_iInf₂ fun β _ ↦ (hfin β).1)
  obtain ⟨m, hm0, hmu_eq⟩ := exists_int_of_nonneg_of_ne_top h0_le hmu
  refine ⟨⟨m.toNat, by rw [hmu_eq, Int.toNat_of_nonneg hm0]⟩, fun γ hγ ↦ ?_⟩
  have hlt :
      ((m - 1 : ℤ) : EInt) < ⨆ η : Set.Iio α, ⨅ β ∈ Set.Ici η, mu
          (restrictLe f β.property.out.le) := by
    rw [← mu_limit_eq_iSup_iInf hα f, hmu_eq, WithBotTop.coe_lt_coe]; omega
  obtain ⟨η₀, hη₀⟩ := lt_iSup_iff.mp hlt
  let η₁ : Set.Iio α := max ⟨γ, hγ⟩ η₀
  by_contra! hnone
  have hge_succ : ∀ β ∈ Set.Ici η₁, ((m + 1 : ℤ) : EInt) ≤ mu (restrictLe f β.property.out.le) := by
    intro β (hβ_le : η₁ ≤ β)
    have hgt := hη₀.trans_le (iInf₂_le β ((le_max_right _ _).trans hβ_le))
    obtain ⟨z, _, hz⟩ := exists_int_of_nonneg_of_ne_top (hfin β).1 (hfin β).2
    have hne : z ≠ m := fun hzm ↦ hnone β.val β.property.out
      (Subtype.mk_le_mk.mp ((le_max_left _ _).trans hβ_le)) (by rw [hz, hmu_eq, hzm])
    rw [hz, WithBotTop.coe_lt_coe] at hgt; rw [hz, WithBotTop.coe_le_coe]; omega
  have hle_m : ((m + 1 : ℤ) : EInt) ≤ ((m : ℤ) : EInt) := (hmu_eq.symm.trans
    (mu_limit_eq_iSup_iInf hα f)) ▸ le_iSup_of_le η₁ (le_iInf₂ hge_succ)
  rw [WithBotTop.coe_le_coe] at hle_m; omega

/-- Minimal negative prefix extraction: if `mu f < 0`, there exists a least prefix `β ≤ α` with
`mu (restrictLe f hβ) < 0`, and every `γ < β` has finite non-negative `mu`. -/
theorem exists_restrictLe_mu_lt_zero_minimal {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T}
    (hneg : mu f < 0) :
    ∃ (β : Ordinal.{w}) (hβ : β ≤ α), mu (restrictLe f hβ) < 0 ∧ mu (restrictLe f hβ) ≠ ⊤ ∧
      ∀ (γ : Ordinal.{w}) (hγ : γ < β),
        0 ≤ mu (restrictLe f (hγ.le.trans hβ)) ∧ mu (restrictLe f (hγ.le.trans hβ)) ≠ ⊤ := by
  let P : Set Ordinal.{w} := {δ | ∃ hδ : δ ≤ α, mu (restrictLe f hδ) < 0}
  have hne : P.Nonempty := ⟨α, le_rfl, by simpa using hneg⟩
  obtain ⟨hβ, hβ_neg⟩ := wellFounded_lt.min_mem P hne
  have hβ_ne_top : mu (restrictLe f hβ) ≠ ⊤ := (hβ_neg.trans_le le_top).ne
  refine ⟨wellFounded_lt.min P hne, hβ, hβ_neg, hβ_ne_top, fun γ hγ ↦
    ⟨le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min P ⟨hγ.le.trans hβ, hlt⟩ hγ,
      fun htop ↦ hβ_ne_top (mu_eq_top_of_restrictLe_eq_top hγ.le (by simpa using htop))⟩⟩

end Margin

/-! ### 4. Extended Integer Cardinality, Unconditional Soundness, and `IsMuAdmissible` -/

section Soundness

variable {S : Type u} {T : Type v}

/-- Extended integer cardinality of a set `U : Set X` in `EInt`: `((U.ncard : ℤ) : EInt)` when `U`
is finite, and `⊤` (`+∞`) when `U` is infinite. -/
noncomputable def eintCard {X : Type*} (U : Set X) : EInt := by
  classical exact if U.Finite then ((U.ncard : ℤ) : EInt) else ⊤

theorem eintCard_def {X : Type*} (U : Set X) [Decidable U.Finite] :
    eintCard U = if U.Finite then ((U.ncard : ℤ) : EInt) else ⊤ := by unfold eintCard; congr

theorem eintCard_of_finite {X : Type*} {U : Set X} (hU : U.Finite) :
    eintCard U = ((U.ncard : ℤ) : EInt) := by classical unfold eintCard; simp only [hU, ↓reduceIte]

theorem eintCard_of_infinite {X : Type*} {U : Set X} (hU : U.Infinite) :
    eintCard U = ⊤ := by classical unfold eintCard; have hnf : ¬ U.Finite := hU; simp [hnf]

@[simp] theorem eintCard_empty (X : Type*) : eintCard (∅ : Set X) = 0 := by
  rw [eintCard_of_finite Set.finite_empty, Set.ncard_empty]; rfl

theorem eintCard_nonneg {X : Type*} (U : Set X) : 0 ≤ eintCard U := by
  rcases U.finite_or_infinite with hU | hU
  · rw [eintCard_of_finite hU]; exact WithBotTop.coe_le_coe.mpr (Int.natCast_nonneg _)
  · rw [eintCard_of_infinite hU]; exact le_top

theorem eintCard_mono {X : Type*} {U V : Set X} (h : U ⊆ V) : eintCard U ≤ eintCard V := by
  rcases V.finite_or_infinite with hV | hV
  · rw [eintCard_of_finite (hV.subset h), eintCard_of_finite hV, WithBotTop.coe_le_coe]
    exact Int.ofNat_le.mpr (Set.ncard_le_ncard h hV)
  · rw [eintCard_of_infinite hV]; exact le_top

/-- Inserting a fresh element increases `eintCard` by `1` in `EInt`. -/
@[simp] theorem eintCard_insert_of_notMem {X : Type*} {U : Set X} {x : X} (hx : x ∉ U) :
    eintCard (insert x U) = eintCard U + ((1 : ℤ) : EInt) := by
  rcases U.finite_or_infinite with hU | hU
  · rw [eintCard_of_finite (hU.insert x), eintCard_of_finite hU,
      Set.ncard_insert_of_notMem hx hU, Nat.cast_add, Nat.cast_one]; rfl
  · rw [eintCard_of_infinite (hU.mono (Set.subset_insert x U)), eintCard_of_infinite hU,
      top_add_int_coe]

/-- Removing an element that belongs to `U` decreases `eintCard` by `1` in `EInt`. -/
theorem eintCard_diff_singleton_of_mem {X : Type*} {U : Set X} {x : X} (hx : x ∈ U) :
    eintCard (U \ {x}) = eintCard U + ((-1 : ℤ) : EInt) := by
  have hins : insert x (U \ {x}) = U := Set.insert_sdiff_self_of_mem hx
  rcases (U \ {x}).finite_or_infinite with hfin | hinf
  · have hUfin : U.Finite := hins ▸ hfin.insert x
    have hcard : U.ncard = (U \ {x}).ncard + 1 := by
      conv_lhs => rw [← hins]
      exact Set.ncard_insert_of_notMem (fun h ↦ h.2 rfl) hfin
    rw [eintCard_of_finite hfin, eintCard_of_finite hUfin, hcard, Nat.cast_add, Nat.cast_one]
    change (((U \ {x}).ncard : ℤ) : EInt) = (((((U \ {x}).ncard : ℤ) + 1) + (-1 : ℤ) : ℤ) : EInt)
    congr 1; omega
  · rw [eintCard_of_infinite hinf, eintCard_of_infinite (hins ▸ hinf.mono (Set.subset_insert x _)),
      top_add_int_coe]

/-- **Quantitative Unconditional Soundness of `mu`**: for any bipartite graph `G` (with no degree
assumptions), any injective neighbor selection `φ : S → T`, and any injective `G`-saturated string
`f : Set.Iio α → S ⊕ T`, the extended cardinality of unmatched bottom vertices in `botRange f`
is at most `mu f`. -/
theorem eintCard_botRange_diff_le_mu (G : BipartiteGraph S T) {φ : S → T}
    (hφ_inj : Function.Injective φ) (hφ_adj : ∀ s : S, G.Adj s (φ s))
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hf_inj : Function.Injective f)
    (hf_sat : G.IsSaturated f) :
    eintCard (botRange f \ (φ '' topRange f)) ≤ mu f := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    have hf'_inj := injective_restrictLe hf_inj (lt_add_one β).le
    obtain ⟨hf'_sat, hlast_sat⟩ := (isSaturated_add_one_iff f).mp hf_sat
    have hih := ih hf'_inj hf'_sat
    have hnotMem : f ⟨β, lt_add_one β⟩ ∉ Set.range (restrictLe f (lt_add_one β).le) := by
      rintro ⟨ξ, hξ⟩; exact ξ.property.out.ne (Subtype.mk.inj (hf_inj hξ))
    rcases hlast : f ⟨β, lt_add_one β⟩ with s | t
    · have hs_not : s ∉ topRange (restrictLe f (lt_add_one β).le) :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have hφs_mem : φ s ∈ botRange (restrictLe f (lt_add_one β).le) \
          (φ '' topRange (restrictLe f (lt_add_one β).le)) := by
        refine ⟨hlast_sat s hlast (hφ_adj s), ?_⟩
        rintro ⟨s', hs', heq⟩; exact hs_not (hφ_inj heq ▸ hs')
      have hset : botRange f \ (φ '' topRange f) =
          (botRange (restrictLe f (lt_add_one β).le) \
            (φ '' topRange (restrictLe f (lt_add_one β).le))) \ {φ s} := by
        rw [botRange_add_one_inl hlast, topRange_add_one_inl hlast, Set.image_insert_eq]
        ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset, eintCard_diff_singleton_of_mem hφs_mem, mu_add_one_inl hlast]
      exact add_le_add_left hih _
    · have ht_not : t ∉ botRange (restrictLe f (lt_add_one β).le) :=
        fun ⟨ξ, hξ⟩ ↦ hnotMem ⟨ξ, hξ.trans hlast.symm⟩
      have ht_not_img : t ∉ φ '' topRange (restrictLe f (lt_add_one β).le) := by
        rintro ⟨s', hs', rfl⟩
        exact ht_not (hf'_sat.topNeighborSet_subset_botRange hs' (hφ_adj s'))
      have ht_not_diff : t ∉ botRange (restrictLe f (lt_add_one β).le) \
          (φ '' topRange (restrictLe f (lt_add_one β).le)) := fun h ↦ ht_not h.1
      have hset : botRange f \ (φ '' topRange f) =
          insert t (botRange (restrictLe f (lt_add_one β).le) \
            (φ '' topRange (restrictLe f (lt_add_one β).le))) := by
        rw [botRange_add_one_inr hlast, topRange_add_one_inr hlast]
        ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim Or.inl fun hy ↦ Or.inr ⟨hy, h₂⟩,
          fun h ↦ h.elim (fun hy ↦ hy.symm ▸ ⟨Or.inl rfl, ht_not_img⟩)
            fun ⟨hy, h₂⟩ ↦ ⟨Or.inr hy, h₂⟩⟩
      rw [hset, eintCard_insert_of_notMem ht_not_diff, mu_add_one_inr hlast]
      exact add_le_add_left hih _
  | limit α hα ih =>
    classical
    let D := botRange f \ (φ '' topRange f)
    have hfin_bound : ∀ F : Finset T, (F : Set T) ⊆ D → ((F.card : ℤ) : EInt) ≤ mu f := by
      intro F hFD
      have hex_γ : ∃ γ : Set.Iio α, (F : Set T) ⊆ botRange (restrictLe f γ.property.out.le) := by
        induction F using Finset.induction_on with
        | empty => exact ⟨⟨0, hα.bot_lt⟩, by simp⟩
        | @insert t F' _ ihF =>
          rw [Finset.coe_insert] at hFD ⊢
          obtain ⟨γ₁, hγ₁⟩ := ihF ((Set.subset_insert t _).trans hFD)
          have ht_bot : t ∈ botRange f := (hFD (Set.mem_insert t _)).1
          rw [botRange_limit_eq_iUnion hα f, Set.mem_iUnion] at ht_bot
          obtain ⟨γ₂, hγ₂⟩ := ht_bot
          refine ⟨max γ₁ γ₂, Set.insert_subset ?_ ?_⟩
          · exact botRange_restrictLe_subset (restrictLe f (max γ₁ γ₂).property.out.le)
              (Subtype.mk_le_mk.mp (le_max_right γ₁ γ₂)) hγ₂
          · exact hγ₁.trans (botRange_restrictLe_subset (restrictLe f (max γ₁ γ₂).property.out.le)
              (Subtype.mk_le_mk.mp (le_max_left γ₁ γ₂)))
      obtain ⟨γ, hγ⟩ := hex_γ
      rw [mu_limit_eq_iSup_iInf hα f]
      refine le_iSup_of_le γ (le_iInf₂ fun β hβ ↦ ?_)
      have hF_sub : (F : Set T) ⊆
          botRange (restrictLe f β.property.out.le) \ (φ '' topRange
              (restrictLe f β.property.out.le)) :=
        fun y hy ↦ ⟨botRange_restrictLe_subset (restrictLe f β.property.out.le)
          (Subtype.mk_le_mk.mp hβ) (hγ hy),
          fun ⟨s, hs, hEq⟩ ↦ (hFD hy).2 ⟨s, topRange_restrictLe_subset f β.property.out.le hs, hEq⟩⟩
      have hcard_eq : eintCard (F : Set T) = ((F.card : ℤ) : EInt) := by
        rw [eintCard_of_finite F.finite_toSet, Set.ncard_coe_finset]
      exact (hcard_eq ▸ eintCard_mono hF_sub).trans
        (ih β.val β.property.out (injective_restrictLe hf_inj β.property.out.le)
            (hf_sat.restrictLe β.property.out.le))
    rcases D.finite_or_infinite with hD | hD
    · rw [eintCard_of_finite hD, Set.ncard_eq_toFinset_card D hD]
      exact hfin_bound hD.toFinset (by simp)
    · rw [eintCard_of_infinite hD, top_le_iff]
      by_contra hne_top
      obtain ⟨m, _, hmu_eq⟩ := exists_int_of_nonneg_of_ne_top (hfin_bound ∅ (by simp)) hne_top
      obtain ⟨F, hFD, hFcard⟩ := hD.exists_subset_card_eq (m.toNat + 1)
      have hle := hfin_bound F hFD
      rw [hFcard, hmu_eq, WithBotTop.coe_le_coe] at hle; omega

/-- Any injective neighbor selection `φ : S → T` in `G` forces `0 ≤ mu f` for every injective
`G`-saturated transfinite string `f : Set.Iio α → S ⊕ T`. -/
theorem mu_nonneg_of_injective_adj (G : BipartiteGraph S T) {φ : S → T}
    (hφ_inj : Function.Injective φ) (hφ_adj : ∀ s : S, G.Adj s (φ s))
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hf_inj : Function.Injective f)
    (hf_sat : G.IsSaturated f) : 0 ≤ mu f :=
  (eintCard_nonneg _).trans (eintCard_botRange_diff_le_mu G hφ_inj hφ_adj hf_inj hf_sat)

/-- If `G` admits a top-covering matching, then `0 ≤ mu f` for every injective `G`-saturated
transfinite string `f : Set.Iio α → S ⊕ T` in any ordinal universe `w`. -/
theorem mu_nonneg_of_coversTop_univ (G : BipartiteGraph S T)
    (hM : ∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ)
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hf_inj : Function.Injective f)
    (hf_sat : G.IsSaturated f) : 0 ≤ mu f :=
  let ⟨_, hφ_inj, hφ_adj⟩ := (exists_isMatching_coversTop_univ_iff G).mp hM
  mu_nonneg_of_injective_adj G hφ_inj hφ_adj hf_inj hf_sat

/-- A bipartite graph `G : BipartiteGraph S T` (`S : Type u`, `T : Type v`) is *$\mu$-admissible*
if `0 ≤ mu f` for every injective `G`-saturated string `f : Set.Iio α → S ⊕ T` with
`α : Ordinal.{max u v}` (hence in every universe `w` by `IsMuAdmissible.mu_nonneg`). -/
def IsMuAdmissible (G : BipartiteGraph S T) : Prop :=
  ∀ ⦃α : Ordinal.{max u v}⦄ (f : Set.Iio α → S ⊕ T),
    Function.Injective f → G.IsSaturated f → 0 ≤ mu f

@[grind =] theorem isMuAdmissible_def (G : BipartiteGraph S T) :
    G.IsMuAdmissible ↔ ∀ ⦃α : Ordinal.{max u v}⦄ (f : Set.Iio α → S ⊕ T),
      Function.Injective f → G.IsSaturated f → 0 ≤ mu f := Iff.rfl

/-- Universe-polymorphic elimination for `IsMuAdmissible`: `0 ≤ mu f` holds for `α : Ordinal.{w}`
in *any* universe `w`. -/
theorem IsMuAdmissible.mu_nonneg {G : BipartiteGraph S T} (hG : G.IsMuAdmissible)
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hf_inj : Function.Injective f)
    (hf_sat : G.IsSaturated f) : 0 ≤ mu f := by
  let equivRange : Set.Iio α ≃ Set.range f := Equiv.ofInjective f hf_inj
  let r : Set.range f → Set.range f → Prop := equivRange.symm ⁻¹'o (· < ·)
  have hwo : IsWellOrder (Set.range f) r := RelIso.IsWellOrder.preimage (· < ·) equivRange.symm
  let e : Set.Iio (Ordinal.type r) ≃o Set.Iio α :=
    OrderIso.ofRelIsoLT ((Ordinal.enum r).trans (RelIso.preimage equivRange.symm (· < ·)))
  rw [← mu_comp_orderIso f e]
  exact hG (f ∘ e) (hf_inj.comp e.injective) ((isSaturated_comp_orderIso_iff G f e).mpr hf_sat)

/-- **Unconditional Soundness of $\mu$-Admissibility**: every bipartite graph admitting a matching
that covers `S` is `IsMuAdmissible`. -/
theorem isMuAdmissible_of_exists_isMatching_coversTop_univ {G : BipartiteGraph S T}
    (hM : ∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) : G.IsMuAdmissible :=
  fun _ _ hf_inj hf_sat ↦ mu_nonneg_of_coversTop_univ G hM hf_inj hf_sat

end Soundness
end BipartiteGraph

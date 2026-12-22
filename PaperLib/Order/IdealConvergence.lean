module

public import PaperLib.Order.Filter.Stationary
public import Mathlib.Order.Ideal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Ideal Filters, Cofinality Ideals, Trace Ideals, and Ideal Convergence of Nets

This module develops ideal convergence on the canonical duality between order ideals on power
sets (`Order.Ideal (Set α)`) and filters (`Filter α`) from `PaperLib.Order.Filter.Stationary`
(`Order.Ideal.toFilter`, `Filter.toIdeal`, `Order.Ideal.complFilterOrderIso`, factored onto
`Order.Ideal.complFilter`, `Filter.negligibleIdeal`, and `Filter.negligibleIdealOrderIso`),
together with the cofinality ideal `Order.Ideal.cofinal`, $D$-admissible ideals
(`Order.Ideal.IsDAdmissible`), trace ideals on subsets (`Order.Ideal.trace`), ideal convergence
characterizations in topological and pseudometric spaces via `Filter.Tendsto f I.toFilter (𝓝 x)`,
and concrete separation witnesses on $\mathbb{N}$.

## Main declarations

- `Order.Ideal.toFilter`, `Order.Ideal.toFilter_def`, `Order.Ideal.mem_toFilter_iff`,
  `Order.Ideal.toFilter_bot`, `Order.Ideal.toFilter_top`, `Order.Ideal.toFilter_le_toFilter_iff`,
  `Order.Ideal.toFilter_injective`, `Order.Ideal.isProper_iff_neBot_toFilter`,
  `Order.Ideal.IsProper.neBot_toFilter`: the dual filter associated to an order ideal on
  `Set α` (factored onto `Order.Ideal.complFilter`), order-reversal, and properness equivalence
  with `Filter.NeBot`.
- `Filter.toIdeal`, `Filter.toIdeal_def`, `Filter.mem_toIdeal_iff`, `Filter.toIdeal_bot`,
  `Filter.toIdeal_top`, `Filter.toIdeal_toFilter`, `Filter.toFilter_toIdeal`,
  `Filter.toIdeal_le_toIdeal_iff`, `Filter.toIdeal_injective`, `Filter.isProper_toIdeal_iff`,
  `Order.Ideal.complFilterOrderIso`, `Order.Ideal.complFilterOrderIso_apply`,
  `Order.Ideal.complFilterOrderIso_symm_apply`: the dual ideal of a filter (factored onto
  `Filter.negligibleIdeal`) and the order isomorphism `Order.Ideal (Set α) ≃o (Filter α)ᵒᵈ`
  (factored onto `Filter.negligibleIdealOrderIso`).
- `Order.Ideal.IsNontrivial`, `Order.Ideal.isNontrivial_def`, `Order.Ideal.isNontrivial_iff`,
  `Order.Ideal.IsNontrivial.isProper`, `Order.Ideal.IsNontrivial.ne_bot`,
  `Order.Ideal.IsNontrivial.neBot_toFilter`, `Order.Ideal.IsNontrivial.nontrivial`: nontrivial
  ideals on `Set α`.
- `Order.Ideal.cofinal`, `Order.Ideal.cofinal_def`, `Order.Ideal.toFilter_cofinal`,
  `Order.Ideal.mem_cofinal_iff`, `Order.Ideal.isProper_cofinal_iff`,
  `Order.Ideal.isProper_cofinal`, `Order.Ideal.isNontrivial_cofinal`,
  `Order.Ideal.IsDAdmissible`, `Order.Ideal.isDAdmissible_def`, `Order.Ideal.isDAdmissible_iff`,
  `Order.Ideal.isDAdmissible_iff_toFilter_le_atTop`, `Order.Ideal.isDAdmissible_iff_cofinal_le`,
  `Order.Ideal.isDAdmissible_cofinal`, `Order.Ideal.IsDAdmissible.isNontrivial`,
  `Order.Ideal.isDAdmissible_iff_Iio_mem`: cofinality ideals and $D$-admissible ideals on
  preorders and linear orders.
- `Order.Ideal.trace`, `Order.Ideal.trace_def`, `Order.Ideal.mem_trace_iff`,
  `Order.Ideal.trace_mono`, `Order.Ideal.toFilter_trace`, `Filter.toIdeal_comap_val`,
  `Order.Ideal.isProper_trace_iff`, `Order.Ideal.isCofinal_iff_notMem_cofinal`,
  `Order.Ideal.isProper_trace_cofinal_iff`, `Order.Ideal.IsDAdmissible.trace`,
  `Order.Ideal.trace_cofinal_eq_cofinal`: restriction of an ideal to a subset and
  characterization of properness of the trace ideal.
- `Order.Ideal.tendsto_toFilter_iff`, `Order.Ideal.tendsto_toFilter_iff_isOpen`,
  `Order.Ideal.tendsto_toFilter_iff_ball`, `Order.Ideal.tendsto_toFilter_iff_dist`,
  `Order.Ideal.tendsto_cofinal_iff_tendsto_atTop`,
  `Order.Ideal.IsDAdmissible.tendsto_toFilter_of_tendsto_atTop`,
  `Order.Ideal.tendsto_toFilter_unique`, `Order.Ideal.tendsto_toFilter_trace_iff`,
  `Order.Ideal.tendsto_toFilter_trace_of_tendsto`: topological and pseudometric characterizations
  of ideal convergence of nets and Hausdorff uniqueness.
- `Order.Ideal.cofinal_nat_eq_cofinite`, `Order.Ideal.mem_cofinal_nat_iff`,
  `Order.Ideal.isDAdmissible_nat_iff`, `Order.Ideal.evenExtensionIdeal`,
  `Order.Ideal.evenExtensionIdeal_def`, `Order.Ideal.mem_evenExtensionIdeal_iff`,
  `Order.Ideal.isCofinal_range_two_mul`, `Order.Ideal.range_two_mul_mem_evenExtensionIdeal`,
  `Order.Ideal.isNontrivial_evenExtensionIdeal`, `Order.Ideal.isDAdmissible_evenExtensionIdeal`,
  `Order.Ideal.cofinal_lt_evenExtensionIdeal`,
  `Order.Ideal.not_isProper_trace_evenExtensionIdeal_range_two_mul`,
  `Order.Ideal.exists_tendsto_evenExtensionIdeal_not_tendsto_atTop`: cofinite identification on
  $\mathbb{N}$ and separation witnesses for D-admissible ideal convergence and cofinal traces.

## References

* Prasanta Malik, Argha Ghosh, *Convergence of Partial maps via bornology through ideal and its
  Characterization*, arXiv:1611.05166 (2016) (source licensed under CC0 1.0).
-/

public section

open Filter Set Topology

section IdealFilterDuality

variable {α : Type*}

namespace Order.Ideal

/-- The dual filter of `I : Order.Ideal (Set α)`, consisting of all subsets of `α` whose
complements belong to `I` (canonical `Order.Ideal.complFilter`). -/
@[expose] def toFilter (I : Order.Ideal (Set α)) : Filter α :=
  I.complFilter

/-- Definitional formula for the carrier of `Order.Ideal.toFilter`. -/
theorem toFilter_def (I : Order.Ideal (Set α)) :
    I.toFilter.sets = {s : Set α | sᶜ ∈ I} :=
  I.complFilter_def

/-- A set `s` belongs to `I.toFilter` if and only if its complement `sᶜ` belongs to `I`. -/
@[simp, grind =]
theorem mem_toFilter_iff {I : Order.Ideal (Set α)} {s : Set α} :
    s ∈ I.toFilter ↔ sᶜ ∈ I :=
  Order.Ideal.mem_complFilter_iff

/-- The dual filter of the bottom ideal `(⊥ : Order.Ideal (Set α))` is `⊤ : Filter α`. -/
@[simp]
theorem toFilter_bot : (⊥ : Order.Ideal (Set α)).toFilter = ⊤ :=
  complFilter_bot

/-- The dual filter of the top ideal `(⊤ : Order.Ideal (Set α))` is `⊥ : Filter α`. -/
@[simp]
theorem toFilter_top : (⊤ : Order.Ideal (Set α)).toFilter = ⊥ :=
  complFilter_top

/-- Dualization reverses order: `I.toFilter ≤ J.toFilter` if and only if `J ≤ I`. -/
theorem toFilter_le_toFilter_iff {I J : Order.Ideal (Set α)} :
    I.toFilter ≤ J.toFilter ↔ J ≤ I :=
  complFilter_le_iff

/-- `Order.Ideal.toFilter` is injective. -/
theorem toFilter_injective : Function.Injective (toFilter : Order.Ideal (Set α) → Filter α) :=
  complFilter_injective

/-- An ideal `I : Order.Ideal (Set α)` is proper if and only if its dual filter `I.toFilter` is
non-trivial (`Filter.NeBot`). -/
theorem isProper_iff_neBot_toFilter {I : Order.Ideal (Set α)} :
    I.IsProper ↔ I.toFilter.NeBot :=
  isProper_iff_complFilter_neBot

/-- If `I : Order.Ideal (Set α)` is proper, then `I.toFilter` is `Filter.NeBot`. -/
theorem IsProper.neBot_toFilter {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    I.toFilter.NeBot :=
  IsProper.complFilter_neBot hI

end Order.Ideal

namespace Filter

/-- The dual order ideal of `F : Filter α`, consisting of all subsets of `α` whose complements
belong to `F` (canonical `Filter.negligibleIdeal`). -/
@[expose] def toIdeal (F : Filter α) : Order.Ideal (Set α) :=
  F.negligibleIdeal

/-- Definitional formula for the carrier of `Filter.toIdeal`. -/
theorem toIdeal_def (F : Filter α) :
    (F.toIdeal : Set (Set α)) = {A : Set α | Aᶜ ∈ F} :=
  F.negligibleIdeal_def

/-- A set `A` belongs to `F.toIdeal` if and only if its complement `Aᶜ` belongs to `F`. -/
@[simp, grind =]
theorem mem_toIdeal_iff {F : Filter α} {A : Set α} :
    A ∈ F.toIdeal ↔ Aᶜ ∈ F :=
  Filter.mem_negligibleIdeal_iff

/-- The dual ideal of `(⊥ : Filter α)` is `⊤ : Order.Ideal (Set α)`. -/
@[simp]
theorem toIdeal_bot : (⊥ : Filter α).toIdeal = ⊤ :=
  negligibleIdeal_bot

/-- The dual ideal of `(⊤ : Filter α)` is `⊥ : Order.Ideal (Set α)`. -/
@[simp]
theorem toIdeal_top : (⊤ : Filter α).toIdeal = ⊥ :=
  negligibleIdeal_top

/-- Passing from an ideal to its dual filter and back recovers the original ideal. -/
@[simp]
theorem toIdeal_toFilter (I : Order.Ideal (Set α)) : I.toFilter.toIdeal = I :=
  Order.Ideal.negligibleIdeal_complFilter I

/-- Passing from a filter to its dual ideal and back recovers the original filter. -/
@[simp]
theorem toFilter_toIdeal (F : Filter α) : F.toIdeal.toFilter = F :=
  complFilter_negligibleIdeal F

/-- Dualization reverses order: `F.toIdeal ≤ G.toIdeal` if and only if `G ≤ F`. -/
theorem toIdeal_le_toIdeal_iff {F G : Filter α} :
    F.toIdeal ≤ G.toIdeal ↔ G ≤ F :=
  negligibleIdeal_le_iff

/-- `Filter.toIdeal` is injective. -/
theorem toIdeal_injective : Function.Injective (toIdeal : Filter α → Order.Ideal (Set α)) :=
  negligibleIdeal_injective

/-- The dual ideal `F.toIdeal` is proper if and only if `F.NeBot`. -/
theorem isProper_toIdeal_iff {F : Filter α} : F.toIdeal.IsProper ↔ F.NeBot :=
  isProper_negligibleIdeal_iff

end Filter

namespace Order.Ideal

variable (α) in
/-- Complementation yields an order isomorphism `Order.Ideal (Set α) ≃o (Filter α)ᵒᵈ`
(factored onto `Filter.negligibleIdealOrderIso`). -/
@[expose] def complFilterOrderIso : Order.Ideal (Set α) ≃o (Filter α)ᵒᵈ :=
  (Filter.negligibleIdealOrderIso α).symm.dual

/-- Forward evaluation of `Order.Ideal.complFilterOrderIso`. -/
@[simp, grind =]
theorem complFilterOrderIso_apply (I : Order.Ideal (Set α)) :
    complFilterOrderIso α I = OrderDual.toDual I.toFilter :=
  rfl

/-- Inverse evaluation of `Order.Ideal.complFilterOrderIso`. -/
@[simp, grind =]
theorem complFilterOrderIso_symm_apply (F : (Filter α)ᵒᵈ) :
    (complFilterOrderIso α).symm F = (OrderDual.ofDual F).toIdeal :=
  rfl

/-- An ideal `I : Order.Ideal (Set α)` is *nontrivial* if it differs from both `⊥` and `⊤`,
meaning `I ≠ ⊥` and `I.IsProper`. -/
@[expose] def IsNontrivial (I : Order.Ideal (Set α)) : Prop :=
  I ≠ ⊥ ∧ I.IsProper

/-- Definitional unfolding of `Order.Ideal.IsNontrivial`. -/
theorem isNontrivial_def (I : Order.Ideal (Set α)) :
    I.IsNontrivial ↔ I ≠ ⊥ ∧ I.IsProper :=
  Iff.rfl

/-- An ideal `I : Order.Ideal (Set α)` is nontrivial if and only if it contains at least one
nonempty set and does not contain `Set.univ`. -/
@[grind =]
theorem isNontrivial_iff {I : Order.Ideal (Set α)} :
    I.IsNontrivial ↔ (∃ A ∈ I, A.Nonempty) ∧ Set.univ ∉ I := by
  rw [isNontrivial_def, Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ]
  refine and_congr_left' ?_
  rw [ne_eq, eq_bot_iff, ← Order.Ideal.principal_bot, le_iff_mem_imp_mem]
  simp only [Order.Ideal.mem_principal, Set.bot_eq_empty, Set.subset_empty_iff, not_forall,
    exists_prop, Set.ne_empty_iff_nonempty]

/-- Every nontrivial ideal is proper. -/
theorem IsNontrivial.isProper {I : Order.Ideal (Set α)} (hI : I.IsNontrivial) : I.IsProper :=
  hI.2

/-- Every nontrivial ideal is distinct from `⊥`. -/
theorem IsNontrivial.ne_bot {I : Order.Ideal (Set α)} (hI : I.IsNontrivial) : I ≠ ⊥ :=
  hI.1

/-- The dual filter of a nontrivial ideal is `Filter.NeBot`. -/
theorem IsNontrivial.neBot_toFilter {I : Order.Ideal (Set α)} (hI : I.IsNontrivial) :
    I.toFilter.NeBot :=
  hI.isProper.neBot_toFilter

/-- If `Set α` admits a nontrivial order ideal, then `α` has at least two distinct elements. -/
theorem IsNontrivial.nontrivial {I : Order.Ideal (Set α)} (hI : I.IsNontrivial) :
    Nontrivial α := by
  obtain ⟨⟨A, hA, x, hxA⟩, huniv⟩ := isNontrivial_iff.mp hI
  have hne : A ≠ Set.univ := fun h ↦ huniv (h ▸ hA)
  rw [ne_eq, Set.eq_univ_iff_forall] at hne
  push Not at hne
  obtain ⟨y, hy⟩ := hne
  exact ⟨⟨x, y, fun hxy ↦ hy (hxy ▸ hxA)⟩⟩

end Order.Ideal

end IdealFilterDuality

section CofinalityAndDAdmissibility

namespace Order.Ideal

variable {Γ : Type*} [Preorder Γ]

variable (Γ) in
/-- The *cofinality ideal* on a preorder `Γ`, dual to `Filter.atTop`. -/
@[expose] def cofinal : Order.Ideal (Set Γ) :=
  (Filter.atTop : Filter Γ).toIdeal

variable (Γ) in
/-- Definitional unfolding of `Order.Ideal.cofinal`. -/
theorem cofinal_def :
    cofinal Γ = (Filter.atTop : Filter Γ).toIdeal :=
  rfl

/-- The dual filter of `Order.Ideal.cofinal Γ` is `Filter.atTop`. -/
@[simp, grind =]
theorem toFilter_cofinal : (cofinal Γ).toFilter = Filter.atTop :=
  Filter.toFilter_toIdeal _

/-- In a nonempty directed preorder `Γ`, a subset `A` belongs to `cofinal Γ` if and only if it is
bounded away from a terminal ray: `∃ n, ∀ k ≥ n, k ∉ A`. -/
theorem mem_cofinal_iff [IsDirectedOrder Γ] [Nonempty Γ] {A : Set Γ} :
    A ∈ cofinal Γ ↔ ∃ n : Γ, ∀ k, n ≤ k → k ∉ A := by
  rw [cofinal_def, Filter.mem_toIdeal_iff, Filter.mem_atTop_sets]
  rfl

/-- On a preorder `Γ`, `cofinal Γ` is proper if and only if `Γ` is nonempty and upward directed. -/
theorem isProper_cofinal_iff : (cofinal Γ).IsProper ↔ Nonempty Γ ∧ IsDirectedOrder Γ := by
  rw [cofinal_def, Filter.isProper_toIdeal_iff, Filter.atTop_neBot_iff]

/-- On a nonempty directed preorder `Γ`, the cofinality ideal `cofinal Γ` is proper. -/
theorem isProper_cofinal [IsDirectedOrder Γ] [Nonempty Γ] : (cofinal Γ).IsProper :=
  isProper_cofinal_iff.mpr ⟨‹_›, ‹_›⟩

/-- On a nonempty directed preorder `Γ` with no maximal element, `cofinal Γ` is nontrivial. -/
theorem isNontrivial_cofinal [IsDirectedOrder Γ] [Nonempty Γ] [NoMaxOrder Γ] :
    (cofinal Γ).IsNontrivial := by
  obtain ⟨a⟩ := ‹Nonempty Γ›
  refine isNontrivial_iff.mpr ⟨⟨{a}, ?_, Set.singleton_nonempty a⟩, isProper_cofinal.top_notMem⟩
  rw [cofinal_def, Filter.mem_toIdeal_iff]
  have hne : {x : Γ | x ≠ a} ∈ (Filter.atTop : Filter Γ) := Filter.eventually_ne_atTop a
  simpa [Set.compl_singleton_eq] using hne

/-- An ideal `I : Order.Ideal (Set Γ)` on a preorder `Γ` is *$D$-admissible* if every terminal ray
`Set.Ici n` belongs to `I.toFilter`. -/
@[expose] def IsDAdmissible (I : Order.Ideal (Set Γ)) : Prop :=
  ∀ n : Γ, Set.Ici n ∈ I.toFilter

/-- Definitional unfolding of `Order.Ideal.IsDAdmissible`. -/
theorem isDAdmissible_def (I : Order.Ideal (Set Γ)) :
    I.IsDAdmissible ↔ ∀ n : Γ, Set.Ici n ∈ I.toFilter :=
  Iff.rfl

/-- An ideal `I : Order.Ideal (Set Γ)` is $D$-admissible if and only if `(Set.Ici n)ᶜ ∈ I` for
every `n : Γ`. -/
@[grind =]
theorem isDAdmissible_iff {I : Order.Ideal (Set Γ)} :
    I.IsDAdmissible ↔ ∀ n : Γ, (Set.Ici n)ᶜ ∈ I :=
  Iff.rfl

/-- `I.IsDAdmissible` holds if and only if `I.toFilter ≤ Filter.atTop`. -/
theorem isDAdmissible_iff_toFilter_le_atTop {I : Order.Ideal (Set Γ)} :
    I.IsDAdmissible ↔ I.toFilter ≤ Filter.atTop := by
  simp only [isDAdmissible_def, Filter.atTop, le_iInf_iff, Filter.le_principal_iff]

/-- `I.IsDAdmissible` holds if and only if `cofinal Γ ≤ I`. -/
theorem isDAdmissible_iff_cofinal_le {I : Order.Ideal (Set Γ)} :
    I.IsDAdmissible ↔ cofinal Γ ≤ I := by
  rw [isDAdmissible_iff_toFilter_le_atTop, ← toFilter_cofinal, toFilter_le_toFilter_iff]

/-- The cofinality ideal `cofinal Γ` is $D$-admissible. -/
theorem isDAdmissible_cofinal : (cofinal Γ).IsDAdmissible :=
  isDAdmissible_iff_cofinal_le.mpr le_rfl

/-- On a nonempty preorder with no top element, any proper $D$-admissible ideal is nontrivial. -/
theorem IsDAdmissible.isNontrivial [Nonempty Γ] [NoTopOrder Γ] {I : Order.Ideal (Set Γ)}
    (hI : I.IsDAdmissible) (hprop : I.IsProper) : I.IsNontrivial := by
  obtain ⟨a⟩ := ‹Nonempty Γ›
  refine isNontrivial_iff.mpr ⟨⟨{a}, ?_, Set.singleton_nonempty a⟩, hprop.top_notMem⟩
  rw [← compl_compl ({a} : Set Γ), ← mem_toFilter_iff]
  have hne : {x : Γ | x ≠ a} ∈ (Filter.atTop : Filter Γ) := Filter.eventually_ne_atTop a
  exact isDAdmissible_iff_toFilter_le_atTop.mp hI (by simpa [Set.compl_singleton_eq] using hne)

/-- On a linear order `L`, an ideal `I` is $D$-admissible if and only if `Set.Iio n ∈ I` for all
`n : L`. -/
theorem isDAdmissible_iff_Iio_mem {L : Type*} [LinearOrder L] {I : Order.Ideal (Set L)} :
    I.IsDAdmissible ↔ ∀ n : L, Set.Iio n ∈ I := by
  simp [isDAdmissible_iff, Set.compl_Ici]

end Order.Ideal

end CofinalityAndDAdmissibility

section TraceIdeal

variable {α : Type*}

namespace Order.Ideal

/-- The *trace ideal* of `I : Order.Ideal (Set α)` on a subset `S : Set α`, consisting of all
subsets `A : Set S` whose image under `Subtype.val` lies in `I`. -/
@[expose] def trace (I : Order.Ideal (Set α)) (S : Set α) : Order.Ideal (Set S) where
  carrier := {A : Set S | Subtype.val '' A ∈ I}
  lower' _ _ hAB hA := I.lower (Set.image_mono hAB) hA
  nonempty' := ⟨∅, by
    change Subtype.val '' (∅ : Set S) ∈ I
    rw [Set.image_empty, ← Set.bot_eq_empty]
    exact I.bot_mem⟩
  directed' _ hA _ hB :=
    ⟨_ ∪ _, by simpa [Set.image_union] using I.sup_mem hA hB,
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional formula for the carrier of `Order.Ideal.trace`. -/
theorem trace_def (I : Order.Ideal (Set α)) (S : Set α) :
    ((I.trace S : Order.Ideal (Set S)) : Set (Set S)) = {A : Set S | Subtype.val '' A ∈ I} :=
  rfl

/-- A set `A : Set S` belongs to `I.trace S` if and only if `Subtype.val '' A ∈ I`. -/
@[simp, grind =]
theorem mem_trace_iff {I : Order.Ideal (Set α)} {S : Set α} {A : Set S} :
    A ∈ I.trace S ↔ Subtype.val '' A ∈ I :=
  Iff.rfl

/-- Monotonicity of `Order.Ideal.trace` in the ambient ideal. -/
theorem trace_mono {I J : Order.Ideal (Set α)} (hIJ : I ≤ J) (S : Set α) :
    I.trace S ≤ J.trace S :=
  fun _ hA ↦ hIJ hA

/-- The dual filter of `I.trace S` is the comap of `I.toFilter` along `Subtype.val`. -/
theorem toFilter_trace (I : Order.Ideal (Set α)) (S : Set α) :
    (I.trace S).toFilter = Filter.comap Subtype.val I.toFilter := by
  ext U
  rw [mem_toFilter_iff, mem_trace_iff, Filter.mem_comap_iff_compl, mem_toFilter_iff, compl_compl]

/-- The dual ideal of `Filter.comap Subtype.val F` is `F.toIdeal.trace S`. -/
theorem _root_.Filter.toIdeal_comap_val (F : Filter α) (S : Set α) :
    (Filter.comap Subtype.val F).toIdeal = F.toIdeal.trace S := by
  apply toFilter_injective
  rw [Filter.toFilter_toIdeal, toFilter_trace, Filter.toFilter_toIdeal]

/-- The trace ideal `I.trace S` is proper if and only if `S ∉ I`. -/
@[simp, grind =]
theorem isProper_trace_iff {I : Order.Ideal (Set α)} {S : Set α} :
    (I.trace S).IsProper ↔ S ∉ I := by
  rw [Order.Ideal.isProper_iff_top_notMem, Set.top_eq_univ, mem_trace_iff,
    Set.image_univ, Subtype.range_coe]

/-- In a nonempty directed preorder `Γ`, a subset `S : Set Γ` is cofinal if and only if
`S ∉ cofinal Γ`. -/
theorem isCofinal_iff_notMem_cofinal {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {S : Set Γ} : IsCofinal S ↔ S ∉ cofinal Γ := by
  rw [mem_cofinal_iff]
  push Not
  simp only [IsCofinal, and_comm]

/-- In a nonempty directed preorder `Γ`, `(cofinal Γ).trace S` is proper if and only if `S` is
cofinal in `Γ`. -/
theorem isProper_trace_cofinal_iff {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {S : Set Γ} : ((cofinal Γ).trace S).IsProper ↔ IsCofinal S :=
  isProper_trace_iff.trans isCofinal_iff_notMem_cofinal.symm

/-- Every trace of a $D$-admissible ideal on a subset `S` is $D$-admissible on `S`. -/
theorem IsDAdmissible.trace {Γ : Type*} [Preorder Γ] {I : Order.Ideal (Set Γ)}
    (hI : I.IsDAdmissible) (S : Set Γ) : (I.trace S).IsDAdmissible := by
  rw [isDAdmissible_iff_toFilter_le_atTop, toFilter_trace]
  refine le_iInf fun s ↦ ?_
  rw [Filter.le_principal_iff]
  exact ⟨Set.Ici s.val, hI s.val, fun _ h ↦ h⟩

/-- The trace of the cofinality ideal `cofinal Γ` onto any cofinal subset `S : Set Γ` equals
`cofinal S`. -/
theorem trace_cofinal_eq_cofinal {Γ : Type*} [Preorder Γ] {S : Set Γ} (hS : IsCofinal S) :
    (cofinal Γ).trace S = cofinal S := by
  apply toFilter_injective
  rw [toFilter_trace, toFilter_cofinal, toFilter_cofinal]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ ?_
    rw [Filter.le_principal_iff]
    exact ⟨Set.Ici s.val, Filter.Ici_mem_atTop s.val, fun _ h ↦ h⟩
  · simp only [Filter.atTop, Filter.comap_iInf, Filter.comap_principal, le_iInf_iff,
      Filter.le_principal_iff]
    intro a
    obtain ⟨b, hbS, hab⟩ := hS a
    exact Filter.mem_of_superset (Filter.Ici_mem_atTop ⟨b, hbS⟩) fun k hk ↦
      hab.trans (Set.mem_Ici.mp hk)

end Order.Ideal

end TraceIdeal

section IdealConvergence

namespace Order.Ideal

section Topological

variable {α Y : Type*} [TopologicalSpace Y]

/-- A function `f : α → Y` converges to `x : Y` along `I.toFilter` if and only if for every
neighborhood `U ∈ 𝓝 x`, the exception set `{a | f a ∉ U}` belongs to `I`. -/
theorem tendsto_toFilter_iff {I : Order.Ideal (Set α)} {f : α → Y} {x : Y} :
    Filter.Tendsto f I.toFilter (𝓝 x) ↔ ∀ U ∈ 𝓝 x, {a : α | f a ∉ U} ∈ I := by
  simp only [Filter.tendsto_def, mem_toFilter_iff]
  rfl

/-- A function `f : α → Y` converges to `x : Y` along `I.toFilter` if and only if for every open
neighborhood `U` of `x`, `{a | f a ∉ U} ∈ I`. -/
theorem tendsto_toFilter_iff_isOpen {I : Order.Ideal (Set α)} {f : α → Y} {x : Y} :
    Filter.Tendsto f I.toFilter (𝓝 x) ↔ ∀ U, IsOpen U → x ∈ U → {a : α | f a ∉ U} ∈ I := by
  rw [(nhds_basis_opens x).tendsto_right_iff]
  refine ⟨fun h U hUo hxU ↦ mem_toFilter_iff.mp (h U ⟨hxU, hUo⟩),
    fun h U ⟨hxU, hUo⟩ ↦ mem_toFilter_iff.mpr (h U hUo hxU)⟩

/-- In a Hausdorff space `Y`, ideal limits along a proper ideal `I` are unique. -/
theorem tendsto_toFilter_unique [T2Space Y] {I : Order.Ideal (Set α)} (hI : I.IsProper)
    {f : α → Y} {x y : Y} (hx : Filter.Tendsto f I.toFilter (𝓝 x))
    (hy : Filter.Tendsto f I.toFilter (𝓝 y)) : x = y := by
  have := hI.neBot_toFilter
  exact tendsto_nhds_unique hx hy

/-- Ideal convergence of a restricted map `f ∘ Subtype.val` along `I.trace S` is equivalent to
convergence of `f` along `I.toFilter ⊓ 𝓟 S`. -/
theorem tendsto_toFilter_trace_iff {I : Order.Ideal (Set α)} {S : Set α} {f : α → Y} {x : Y} :
    Filter.Tendsto (f ∘ Subtype.val) (I.trace S).toFilter (𝓝 x) ↔
      Filter.Tendsto f (I.toFilter ⊓ 𝓟 S) (𝓝 x) := by
  rw [toFilter_trace, ← Filter.tendsto_map'_iff, Filter.map_comap, Subtype.range_coe]

/-- Restriction of a convergent net `f` along `I.toFilter` to any subset `S` converges along
`I.trace S`. -/
theorem tendsto_toFilter_trace_of_tendsto {I : Order.Ideal (Set α)} {S : Set α} {f : α → Y}
    {x : Y} (hf : Filter.Tendsto f I.toFilter (𝓝 x)) :
    Filter.Tendsto (f ∘ Subtype.val) (I.trace S).toFilter (𝓝 x) := by
  rw [toFilter_trace]
  exact hf.comp Filter.tendsto_comap

end Topological

section PreorderTopological

variable {Γ Y : Type*} [Preorder Γ] [TopologicalSpace Y]

/-- Ideal convergence along `cofinal Γ` coincides with ordinary net convergence along
`Filter.atTop`. -/
theorem tendsto_cofinal_iff_tendsto_atTop {f : Γ → Y} {x : Y} :
    Filter.Tendsto f (cofinal Γ).toFilter (𝓝 x) ↔ Filter.Tendsto f Filter.atTop (𝓝 x) := by
  rw [toFilter_cofinal]

/-- If `I` is $D$-admissible on `Γ`, then every net converging to `x` along `Filter.atTop`
converges to `x` along `I.toFilter`. -/
theorem IsDAdmissible.tendsto_toFilter_of_tendsto_atTop
    {I : Order.Ideal (Set Γ)} (hI : I.IsDAdmissible) {f : Γ → Y} {x : Y}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 x)) :
    Filter.Tendsto f I.toFilter (𝓝 x) :=
  hf.mono_left (isDAdmissible_iff_toFilter_le_atTop.mp hI)

end PreorderTopological

section PseudoMetric

variable {α Y : Type*} [PseudoMetricSpace Y]

/-- In a pseudometric space, `f : α → Y` converges to `x` along `I.toFilter` if and only if for
every `ε > 0`, `{a | f a ∉ Metric.ball x ε} ∈ I`. -/
theorem tendsto_toFilter_iff_ball {I : Order.Ideal (Set α)} {f : α → Y} {x : Y} :
    Filter.Tendsto f I.toFilter (𝓝 x) ↔ ∀ ε > 0, {a : α | f a ∉ Metric.ball x ε} ∈ I := by
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  exact forall₂_congr fun _ _ ↦ mem_toFilter_iff

/-- In a pseudometric space, `f : α → Y` converges to `x` along `I.toFilter` if and only if for
every `ε > 0`, `{a | ε ≤ dist (f a) x} ∈ I`. -/
theorem tendsto_toFilter_iff_dist {I : Order.Ideal (Set α)} {f : α → Y} {x : Y} :
    Filter.Tendsto f I.toFilter (𝓝 x) ↔ ∀ ε > 0, {a : α | ε ≤ dist (f a) x} ∈ I := by
  rw [tendsto_toFilter_iff_ball]
  refine forall₂_congr fun ε _ ↦ ?_
  have hset : {a : α | f a ∉ Metric.ball x ε} = {a : α | ε ≤ dist (f a) x} := by
    ext a
    change f a ∉ Metric.ball x ε ↔ ε ≤ dist (f a) x
    rw [Metric.mem_ball, not_lt]
  rw [hset]

end PseudoMetric

end Order.Ideal

end IdealConvergence

section NatSeparationWitnesses

namespace Order.Ideal

/-- On `ℕ`, the cofinality ideal `cofinal ℕ` equals `Filter.cofinite.toIdeal`. -/
theorem cofinal_nat_eq_cofinite : cofinal ℕ = Filter.cofinite.toIdeal := by
  rw [cofinal_def, Nat.cofinite_eq_atTop]

/-- A subset `A : Set ℕ` belongs to `cofinal ℕ` if and only if `A` is finite. -/
theorem mem_cofinal_nat_iff {A : Set ℕ} : A ∈ cofinal ℕ ↔ A.Finite := by
  rw [cofinal_nat_eq_cofinite, Filter.mem_toIdeal_iff, Filter.mem_cofinite, compl_compl]

/-- An ideal `I` on `Set ℕ` is $D$-admissible if and only if it contains every singleton `{n}`. -/
theorem isDAdmissible_nat_iff {I : Order.Ideal (Set ℕ)} :
    I.IsDAdmissible ↔ ∀ n : ℕ, {n} ∈ I := by
  rw [isDAdmissible_iff_Iio_mem]
  refine ⟨fun h m ↦ I.lower (fun k hk ↦ ?_) (h (m + 1)), fun h m ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at hk
    rw [hk]
    exact Nat.lt_succ_self m
  · induction m with
    | zero =>
      have hempty : (Set.Iio 0 : Set ℕ) = ∅ := Set.ext fun _ ↦ by simp
      rw [hempty, ← Set.bot_eq_empty]
      exact I.bot_mem
    | succ k ih =>
      have hsub : Set.Iio (k + 1) = Set.Iio k ∪ {k} := by
        ext j
        simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]
        omega
      rw [hsub]
      exact I.sup_mem ih (h k)

/-- The order ideal on `Set ℕ` consisting of all sets whose difference from `Set.range (2 * ·)`
is finite. -/
@[expose] def evenExtensionIdeal : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | (A \ Set.range (2 * ·)).Finite}
  lower' _ _ hAB hA := hA.subset (Set.sdiff_subset_sdiff_left hAB)
  nonempty' := ⟨∅, by simp⟩
  directed' _ hA _ hB :=
    ⟨_ ∪ _, by simpa [Set.union_sdiff_distrib] using hA.union hB,
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional formula for the carrier of `Order.Ideal.evenExtensionIdeal`. -/
theorem evenExtensionIdeal_def :
    (evenExtensionIdeal : Set (Set ℕ)) = {A : Set ℕ | (A \ Set.range (2 * ·)).Finite} :=
  rfl

/-- A subset `A : Set ℕ` belongs to `evenExtensionIdeal` if and only if
`(A \ Set.range (2 * ·)).Finite`. -/
@[simp, grind =]
theorem mem_evenExtensionIdeal_iff {A : Set ℕ} :
    A ∈ evenExtensionIdeal ↔ (A \ Set.range (2 * ·)).Finite :=
  Iff.rfl

/-- The set `Set.range (2 * ·)` of even natural numbers is cofinal in `ℕ`. -/
theorem isCofinal_range_two_mul : IsCofinal (Set.range (2 * · : ℕ → ℕ)) :=
  fun n ↦ ⟨2 * n, ⟨n, rfl⟩, by omega⟩

/-- The cofinal subset `Set.range (2 * ·)` belongs to `evenExtensionIdeal`. -/
theorem range_two_mul_mem_evenExtensionIdeal :
    Set.range (2 * · : ℕ → ℕ) ∈ evenExtensionIdeal := by
  simp

/-- `evenExtensionIdeal` is nontrivial on `ℕ`. -/
theorem isNontrivial_evenExtensionIdeal : evenExtensionIdeal.IsNontrivial := by
  refine isNontrivial_iff.mpr ⟨⟨Set.range (2 * ·), range_two_mul_mem_evenExtensionIdeal,
    ⟨0, 0, rfl⟩⟩, ?_⟩
  intro huniv
  rw [mem_evenExtensionIdeal_iff] at huniv
  have hsub : Set.range (fun k : ℕ ↦ 2 * k + 1) ⊆ Set.univ \ Set.range (2 * ·) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro ⟨m, hm⟩
    dsimp only at hm
    omega
  have hinf : (Set.range (fun k : ℕ ↦ 2 * k + 1)).Infinite :=
    Set.infinite_range_of_injective fun _ _ h ↦ by omega
  exact hinf (huniv.subset hsub)

/-- `evenExtensionIdeal` is $D$-admissible on `ℕ`. -/
theorem isDAdmissible_evenExtensionIdeal : evenExtensionIdeal.IsDAdmissible := by
  rw [isDAdmissible_iff_cofinal_le]
  intro A hA
  rw [mem_cofinal_nat_iff] at hA
  exact hA.sdiff

/-- `evenExtensionIdeal` is strictly coarser than `cofinal ℕ`. -/
theorem cofinal_lt_evenExtensionIdeal : cofinal ℕ < evenExtensionIdeal := by
  refine lt_of_le_of_ne (isDAdmissible_iff_cofinal_le.mp isDAdmissible_evenExtensionIdeal) ?_
  intro heq
  have hmem : Set.range (2 * · : ℕ → ℕ) ∈ cofinal ℕ := by
    rw [heq]
    exact range_two_mul_mem_evenExtensionIdeal
  exact (isCofinal_iff_notMem_cofinal.mp isCofinal_range_two_mul) hmem

/-- The trace of `evenExtensionIdeal` onto the cofinal subset `Set.range (2 * ·)` is improper. -/
theorem not_isProper_trace_evenExtensionIdeal_range_two_mul :
    ¬ (evenExtensionIdeal.trace (Set.range (2 * · : ℕ → ℕ))).IsProper := by
  rw [isProper_trace_iff, not_not]
  exact range_two_mul_mem_evenExtensionIdeal

/-- Separation witness: the indicator of even natural numbers converges to `0` along
`evenExtensionIdeal.toFilter` while failing to converge along `Filter.atTop`. -/
theorem exists_tendsto_evenExtensionIdeal_not_tendsto_atTop :
    ∃ f : ℕ → ℝ, Filter.Tendsto f evenExtensionIdeal.toFilter (𝓝 0) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto f Filter.atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun n ↦ if n % 2 = 0 then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · rw [tendsto_toFilter_iff]
    intro U hU
    have hsub : {a : ℕ | f a ∉ U} ⊆ Set.range (2 * · : ℕ → ℕ) := by
      intro a ha
      by_contra hnot
      have hne : a % 2 ≠ 0 := fun hmod ↦ hnot ⟨a / 2, by dsimp only; omega⟩
      have hfa : f a = 0 := by simp [f, hne]
      change f a ∉ U at ha
      rw [hfa] at ha
      exact ha (mem_of_mem_nhds hU)
    exact evenExtensionIdeal.lower hsub range_two_mul_mem_evenExtensionIdeal
  · rintro ⟨L, hL⟩
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
    have heven := hN (2 * N) (Nat.le_mul_of_pos_left N two_pos)
    have hodd := hN (2 * N + 1) (Nat.le_trans (Nat.le_mul_of_pos_left N two_pos) (Nat.le_succ _))
    have hfeven : f (2 * N) = 1 := by simp [f]
    have hfodd : f (2 * N + 1) = 0 := by simp [f, Nat.add_mod]
    rw [hfeven] at heven
    rw [hfodd] at hodd
    have hdist : dist (1 : ℝ) 0 < 1 := by
      calc
        dist (1 : ℝ) 0 ≤ dist (1 : ℝ) L + dist L 0 := dist_triangle 1 L 0
        _ = dist (1 : ℝ) L + dist 0 L := by rw [dist_comm L 0]
        _ < 1 / 2 + 1 / 2 := add_lt_add heven hodd
        _ = 1 := by norm_num
    rw [Real.dist_eq] at hdist
    norm_num at hdist

end Order.Ideal

end NatSeparationWitnesses

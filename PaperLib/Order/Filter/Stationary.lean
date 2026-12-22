module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.PuritzSky
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Ideal

/-!
# Free Filters, Filter-Ideal Duality, and Stationary Convergence

This module develops free (non-principal) filters on general types (`Filter.IsFree`), the canonical
duality between filters on `α` and order ideals on `Set α` (`Filter.negligibleIdeal` and
`Order.Ideal.complFilter`), trace filter properties for `F ⊓ Filter.principal I` on $F$-positive
sets (`Filter.IsPositiveSet`), the `Filter.map (Nat.nth (· ∈ I)) Filter.atTop` identification for
infinite subsets of `ℕ`, and the Cascales–Kadets–Leonov–Aviles stationary convergence
characterization both on arbitrary index types and specialized to `ℕ` below `Filter.atTop`.

## Main declarations

- `Filter.IsFree`, `Filter.isFree_def`, `Filter.isFree_iff`, `Filter.IsFree.neBot`,
  `Filter.IsFree.le_cofinite`, `Filter.IsFree.of_le`, `Filter.IsFree.nat_iff`,
  `Filter.IsFree.le_atTop`, `Filter.isFree_cofinite`, `Filter.isFree_atTop`,
  `Filter.not_isFree_bot`, `Filter.not_isFree_pure`, `Ultrafilter.isFree_iff_coe_isFree`:
  free filters refining `Filter.cofinite`, their `ℕ` specialization at `Filter.atTop`,
  compatibility with `Ultrafilter.IsFree`, and `[Nontrivial]` positive and negative witnesses.
- `Filter.IsFree.isPositiveSet_infinite`, `Filter.map_nat_nth_atTop_eq_inf_principal`:
  infinitude of $F$-positive sets for free filters and pushforward identification of `Nat.nth` on
  infinite subsets of `ℕ`.
- `Filter.negligibleIdeal`, `Order.Ideal.complFilter`, `Filter.negligibleIdealOrderIso`,
  `Filter.negligibleIdeal_bot`, `Filter.negligibleIdeal_top`,
  `Filter.negligibleIdeal_injective`, `Order.Ideal.complFilter_bot`,
  `Order.Ideal.complFilter_top`, `Order.Ideal.complFilter_injective`,
  `Filter.isPositiveSet_iff_notMem_negligibleIdeal`, `Filter.isProper_negligibleIdeal_iff`,
  `Order.Ideal.isProper_iff_complFilter_neBot`, `Order.Ideal.IsProper.complFilter_neBot`,
  `Ultrafilter.isMaximal_negligibleIdeal`, `Filter.negligibleIdeal_isMaximal_iff`:
  antitone order isomorphism between `Filter α` and `Order.Ideal (Set α)`, translating
  $F$-positivity into ideal non-membership, `Filter.NeBot` into `Order.Ideal.IsProper`, and
  ultrafilters into maximal ideals.
- `Filter.IsPositiveSet.neBot_inf_principal`, `Filter.IsFree.inf_principal`: properness and
  freeness of trace filters `F ⊓ Filter.principal I` on $F$-positive sets.
- `Filter.tendsto_isPositiveSet_tfae`, `Filter.tendsto_iff_forall_isPositiveSet_tendsto`,
  `Filter.tendsto_iff_forall_isPositiveSet_clusterPt`,
  `Filter.tendsto_iff_forall_isPositiveSet_tendsto_and_clusterPt`,
  `Filter.tendsto_isPositiveSet_atTop_tfae`,
  `Filter.tendsto_iff_forall_isPositiveSet_clusterPt_atTop_inf_principal`,
  `Filter.tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth`: the
  Cascales–Kadets–Leonov–Aviles stationary convergence theorem on general types (without `NeBot`
  or `IsFree`) and on `ℕ` for filters refining `Filter.atTop`.

## References

* V. Kadets, M. Manskova, *Norms of partial sums operators for a basis with respect to a
  filter*, arXiv:2509.20002 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

section FreeFilters

namespace Filter

variable {α : Type*}

/-- A filter $F$ on $\alpha$ is *free* if it is proper (`Filter.NeBot`) and refines
`Filter.cofinite`. -/
@[expose] def IsFree (F : Filter α) : Prop :=
  F.NeBot ∧ F ≤ Filter.cofinite

/-- Definitional unfolding of `Filter.IsFree`. -/
lemma isFree_def (F : Filter α) : F.IsFree = (F.NeBot ∧ F ≤ Filter.cofinite) :=
  rfl

/-- Logical equivalence unfolding `Filter.IsFree`. -/
@[simp, grind =]
lemma isFree_iff {F : Filter α} : F.IsFree ↔ F.NeBot ∧ F ≤ Filter.cofinite :=
  Iff.rfl

/-- A free filter is proper (`Filter.NeBot`). -/
lemma IsFree.neBot {F : Filter α} (hF : F.IsFree) : F.NeBot :=
  hF.1

/-- A free filter refines `Filter.cofinite`. -/
lemma IsFree.le_cofinite {F : Filter α} (hF : F.IsFree) : F ≤ Filter.cofinite :=
  hF.2

/-- Any proper filter finer than a free filter is free. -/
lemma IsFree.of_le {F G : Filter α} [F.NeBot] (hG : G.IsFree) (hFG : F ≤ G) : F.IsFree :=
  ⟨inferInstance, hFG.trans hG.le_cofinite⟩

/-- A filter on `ℕ` is free if and only if it is proper and refines `Filter.atTop`. -/
lemma IsFree.nat_iff {F : Filter ℕ} : F.IsFree ↔ F.NeBot ∧ F ≤ Filter.atTop := by
  rw [isFree_iff, Nat.cofinite_eq_atTop]

/-- Every free filter on `ℕ` refines `Filter.atTop`. -/
lemma IsFree.le_atTop {F : Filter ℕ} (hF : F.IsFree) : F ≤ Filter.atTop :=
  (IsFree.nat_iff.mp hF).2

/-- On an infinite type `α`, `Filter.cofinite` is free. -/
theorem isFree_cofinite [Infinite α] : (Filter.cofinite : Filter α).IsFree :=
  ⟨Filter.cofinite_neBot, le_rfl⟩

/-- On a nonempty directed preorder with no top element, `Filter.atTop` is free. -/
theorem isFree_atTop [Preorder α] [IsDirectedOrder α] [Nonempty α] [NoTopOrder α] :
    (Filter.atTop : Filter α).IsFree :=
  ⟨Filter.atTop_neBot, Filter.atTop_le_cofinite⟩

/-- Any type admitting a free filter is infinite. -/
lemma IsFree.infinite {F : Filter α} (hF : F.IsFree) : Infinite α := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact hF.neBot.ne (le_bot_iff.mp ((Filter.cofinite_eq_bot (α := α)) ▸ hF.le_cofinite))

/-- The complement of every finite subset belongs to any free filter. -/
lemma IsFree.compl_mem_of_finite {F : Filter α} (hF : F.IsFree) {s : Set α} (hs : s.Finite) :
    sᶜ ∈ F :=
  hF.le_cofinite (Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hs))

/-- No finite subset belongs to a free filter. -/
lemma IsFree.notMem_of_finite {F : Filter α} (hF : F.IsFree) {s : Set α} (hs : s.Finite) :
    s ∉ F := by
  intro hsF
  exact hF.neBot.ne (Filter.empty_mem_iff_bot.mp
    (Set.inter_compl_self s ▸ Filter.inter_mem hsF (hF.compl_mem_of_finite hs)))

/-- The improper filter `⊥` is never free. -/
theorem not_isFree_bot : ¬ (⊥ : Filter α).IsFree :=
  fun h ↦ h.neBot.ne rfl

/-- No principal filter `pure a` is free. -/
theorem not_isFree_pure (a : α) : ¬ (pure a : Filter α).IsFree := by
  intro h
  exact h.notMem_of_finite (Set.finite_singleton a) rfl

/-- An ultrafilter `U` is free (`Ultrafilter.IsFree`) if and only if its underlying filter is free
(`Filter.IsFree`). -/
theorem _root_.Ultrafilter.isFree_iff_coe_isFree (U : Ultrafilter α) :
    U.IsFree ↔ (U : Filter α).IsFree := by
  rw [Ultrafilter.isFree_iff, Filter.isFree_iff]
  exact ⟨fun h ↦ ⟨U.neBot, h⟩, fun h ↦ h.2⟩

/-- Positive witness on `ℕ`: `Filter.cofinite` is free. -/
theorem isFree_cofinite_nat : (Filter.cofinite : Filter ℕ).IsFree :=
  isFree_cofinite

/-- Negative witness on `ℕ`: `pure 0` is not free. -/
theorem not_isFree_pure_zero_nat : ¬ (pure (0 : ℕ) : Filter ℕ).IsFree :=
  not_isFree_pure 0

/-- Negative witness on `ℕ`: `⊥` is not free. -/
theorem not_isFree_bot_nat : ¬ (⊥ : Filter ℕ).IsFree :=
  not_isFree_bot

/-- Nontrivial positive witness for `Filter.IsFree`. -/
theorem exists_nontrivial_filter_isFree :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ F.IsFree :=
  ⟨ℕ, Filter.cofinite, inferInstance, isFree_cofinite⟩

/-- Nontrivial negative witness for `Filter.IsFree`. -/
theorem exists_nontrivial_filter_not_isFree :
    ∃ (α : Type) (F : Filter α), Nontrivial α ∧ ¬ F.IsFree :=
  ⟨ℕ, pure 0, inferInstance, not_isFree_pure 0⟩

/-- For a free filter `F`, every $F$-positive subset `I` is infinite. -/
theorem IsFree.isPositiveSet_infinite {F : Filter α} (hF : F.IsFree) {I : Set α}
    (hI : F.IsPositiveSet I) : I.Infinite := by
  intro hfin
  exact (isPositiveSet_iff.mp hI) (hF.compl_mem_of_finite hfin)

/-- For any infinite subset `I ⊆ ℕ`, pushing `Filter.atTop` forward along the increasing enumeration
`Nat.nth (· ∈ I)` yields `Filter.atTop ⊓ Filter.principal I`. -/
theorem map_nat_nth_atTop_eq_inf_principal {I : Set ℕ} (hI : I.Infinite) :
    Filter.map (Nat.nth (· ∈ I)) Filter.atTop = Filter.atTop ⊓ Filter.principal I := by
  have hI' : (Set.ofPred (fun n : ℕ ↦ n ∈ I)).Infinite := hI
  refine le_antisymm ?_ ?_
  · refine le_inf (Nat.nth_strictMono hI').tendsto_atTop ?_
    exact Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr (Filter.Eventually.of_forall (Nat.nth_mem_of_infinite hI')))
  · intro S hS
    change ∀ᶠ k in Filter.atTop, Nat.nth (· ∈ I) k ∈ S at hS
    rw [Filter.eventually_atTop] at hS
    obtain ⟨K, hK⟩ := hS
    refine Filter.mem_of_superset (Filter.inter_mem
      (Filter.mem_inf_of_left (Filter.mem_atTop (Nat.nth (· ∈ I) K)))
      (Filter.mem_inf_of_right (Filter.mem_principal_self I))) ?_
    rintro n ⟨hn_ge, hn_I⟩
    have hn_range : n ∈ Set.range (Nat.nth (· ∈ I)) := by
      rw [Nat.range_nth_of_infinite hI']
      exact hn_I
    obtain ⟨k, rfl⟩ := hn_range
    exact hK k ((Nat.nth_le_nth hI').mp hn_ge)

end Filter

end FreeFilters

section FilterIdealDuality

variable {α : Type*}

namespace Filter

/-- The order ideal on `Set α` of $F$-negligible sets `{A : Set α | Aᶜ ∈ F}`. -/
@[expose] def negligibleIdeal (F : Filter α) : Order.Ideal (Set α) where
  carrier := {A : Set α | Aᶜ ∈ F}
  lower' := fun {_ _} hAB (hB : _ ∈ F) ↦
    Filter.mem_of_superset hB (Set.compl_subset_compl.mpr hAB)
  nonempty' := ⟨∅, by simpa only [Set.mem_ofPred_eq, Set.compl_empty] using Filter.univ_mem⟩
  directed' := fun A (hA : Aᶜ ∈ F) B (hB : Bᶜ ∈ F) ↦
    ⟨A ∪ B, by simpa only [Set.mem_ofPred_eq, Set.compl_union] using Filter.inter_mem hA hB,
      Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional unfolding of `Filter.negligibleIdeal` as a subset of `Set α`. -/
lemma negligibleIdeal_def (F : Filter α) :
    (F.negligibleIdeal : Set (Set α)) = {A : Set α | Aᶜ ∈ F} :=
  rfl

/-- Membership characterization for `Filter.negligibleIdeal`. -/
@[simp, grind =]
lemma mem_negligibleIdeal_iff {F : Filter α} {A : Set α} :
    A ∈ F.negligibleIdeal ↔ Aᶜ ∈ F :=
  Iff.rfl

end Filter

namespace Order.Ideal

/-- The filter on `α` dual to an order ideal `I : Order.Ideal (Set α)`, consisting of complements of
members of `I`. -/
@[expose] def complFilter (I : Order.Ideal (Set α)) : Filter α where
  sets := {A : Set α | Aᶜ ∈ I}
  univ_sets := by
    change (Set.univ : Set α)ᶜ ∈ I
    rw [Set.compl_univ]
    exact (I.bot_mem : (∅ : Set α) ∈ I)
  sets_of_superset := fun {_ _} (hA : _ ∈ I) hAB ↦
    I.lower (Set.compl_subset_compl.mpr hAB) hA
  inter_sets := fun {A B} (hA : Aᶜ ∈ I) (hB : Bᶜ ∈ I) ↦ by
    change (A ∩ B)ᶜ ∈ I
    rw [Set.compl_inter]
    exact Order.Ideal.sup_mem hA hB

/-- Definitional unfolding of `Order.Ideal.complFilter`. -/
lemma complFilter_def (I : Order.Ideal (Set α)) :
    (I.complFilter : Filter α).sets = {A : Set α | Aᶜ ∈ I} :=
  rfl

/-- Membership characterization for `Order.Ideal.complFilter`. -/
@[simp, grind =]
lemma mem_complFilter_iff {I : Order.Ideal (Set α)} {A : Set α} :
    A ∈ I.complFilter ↔ Aᶜ ∈ I :=
  Iff.rfl

/-- The dual filter of `(⊥ : Order.Ideal (Set α))` is `⊤ : Filter α`. -/
@[simp]
theorem complFilter_bot : (⊥ : Order.Ideal (Set α)).complFilter = ⊤ := by
  ext s
  rw [mem_complFilter_iff, Filter.mem_top, ← Order.Ideal.principal_bot,
    Order.Ideal.mem_principal, Set.bot_eq_empty, Set.subset_empty_iff, Set.compl_empty_iff]

/-- The dual filter of `(⊤ : Order.Ideal (Set α))` is `⊥ : Filter α`. -/
@[simp]
theorem complFilter_top : (⊤ : Order.Ideal (Set α)).complFilter = ⊥ := by
  ext s
  rw [mem_complFilter_iff, ← SetLike.mem_coe, Order.Ideal.coe_top]
  simp

end Order.Ideal

namespace Filter

/-- Round-trip identity: `(F.negligibleIdeal).complFilter = F`. -/
@[simp]
lemma complFilter_negligibleIdeal (F : Filter α) : F.negligibleIdeal.complFilter = F := by
  ext A
  simp

/-- Round-trip identity: `(I.complFilter).negligibleIdeal = I`. -/
@[simp]
lemma _root_.Order.Ideal.negligibleIdeal_complFilter (I : Order.Ideal (Set α)) :
    I.complFilter.negligibleIdeal = I := by
  ext A
  simp

/-- The negligible ideal of `(⊥ : Filter α)` is `⊤ : Order.Ideal (Set α)`. -/
@[simp]
theorem negligibleIdeal_bot : (⊥ : Filter α).negligibleIdeal = ⊤ := by
  ext A
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_negligibleIdeal_iff, ← SetLike.mem_coe,
    Order.Ideal.coe_top]
  simp

/-- The negligible ideal of `(⊤ : Filter α)` is `⊥ : Order.Ideal (Set α)`. -/
@[simp]
theorem negligibleIdeal_top : (⊤ : Filter α).negligibleIdeal = ⊥ := by
  ext A
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_negligibleIdeal_iff, Filter.mem_top,
    ← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
    Set.subset_empty_iff, Set.compl_univ_iff]

/-- `Filter.negligibleIdeal` reverses the filter ordering. -/
lemma negligibleIdeal_le_iff {F G : Filter α} :
    G.negligibleIdeal ≤ F.negligibleIdeal ↔ F ≤ G := by
  refine ⟨fun h A hAG ↦ ?_, fun h A hA ↦ h hA⟩
  have hAc : Aᶜ ∈ G.negligibleIdeal := by
    rw [mem_negligibleIdeal_iff, compl_compl]
    exact hAG
  have hAc' : Aᶜᶜ ∈ F := h hAc
  rwa [compl_compl] at hAc'

/-- `Filter.negligibleIdeal` is injective. -/
theorem negligibleIdeal_injective :
    Function.Injective (negligibleIdeal : Filter α → Order.Ideal (Set α)) :=
  fun F G h ↦ by rw [← complFilter_negligibleIdeal F, h, complFilter_negligibleIdeal G]

/-- `Order.Ideal.complFilter` reverses the ideal ordering. -/
lemma _root_.Order.Ideal.complFilter_le_iff {I J : Order.Ideal (Set α)} :
    J.complFilter ≤ I.complFilter ↔ I ≤ J := by
  refine ⟨fun h A hAI ↦ ?_, fun h A hA ↦ h hA⟩
  have hAc : Aᶜ ∈ I.complFilter := by
    rw [Order.Ideal.mem_complFilter_iff, compl_compl]
    exact hAI
  have hAc' : Aᶜᶜ ∈ J := h hAc
  rwa [compl_compl] at hAc'

/-- `Order.Ideal.complFilter` is injective. -/
theorem _root_.Order.Ideal.complFilter_injective :
    Function.Injective (Order.Ideal.complFilter : Order.Ideal (Set α) → Filter α) :=
  fun I J h ↦ by
    rw [← Order.Ideal.negligibleIdeal_complFilter I, h, Order.Ideal.negligibleIdeal_complFilter J]

variable (α) in
/-- Canonical order isomorphism `Filter α ≃o (Order.Ideal (Set α))ᵒᵈ` between filters on `α` and
the order dual of ideals on `Set α`. -/
@[expose] def negligibleIdealOrderIso : Filter α ≃o (Order.Ideal (Set α))ᵒᵈ where
  toFun F := OrderDual.toDual F.negligibleIdeal
  invFun I := (OrderDual.ofDual I).complFilter
  left_inv := complFilter_negligibleIdeal
  right_inv _ := Order.Ideal.negligibleIdeal_complFilter _
  map_rel_iff' {F G} := negligibleIdeal_le_iff (F := F) (G := G)

@[simp, grind =]
lemma negligibleIdealOrderIso_apply (F : Filter α) :
    negligibleIdealOrderIso α F = OrderDual.toDual F.negligibleIdeal :=
  rfl

@[simp, grind =]
lemma negligibleIdealOrderIso_symm_apply (I : (Order.Ideal (Set α))ᵒᵈ) :
    (negligibleIdealOrderIso α).symm I = (OrderDual.ofDual I).complFilter :=
  rfl

/-- A subset `X` is $F$-positive if and only if `X` does not lie in `F.negligibleIdeal`. -/
theorem isPositiveSet_iff_notMem_negligibleIdeal {F : Filter α} {X : Set α} :
    F.IsPositiveSet X ↔ X ∉ F.negligibleIdeal := by
  rw [isPositiveSet_iff, mem_negligibleIdeal_iff]

/-- The negligible ideal `F.negligibleIdeal` is proper (`Order.Ideal.IsProper`) if and only if `F`
is proper (`Filter.NeBot`). -/
theorem isProper_negligibleIdeal_iff {F : Filter α} :
    F.negligibleIdeal.IsProper ↔ F.NeBot := by
  rw [Order.Ideal.isProper_iff_top_notMem, mem_negligibleIdeal_iff, Set.top_eq_univ,
    Set.compl_univ, Filter.empty_mem_iff_bot, Filter.neBot_iff]

/-- An ideal `I : Order.Ideal (Set α)` is proper if and only if `I.complFilter` is proper
(`Filter.NeBot`). -/
theorem _root_.Order.Ideal.isProper_iff_complFilter_neBot {I : Order.Ideal (Set α)} :
    I.IsProper ↔ I.complFilter.NeBot := by
  rw [← Order.Ideal.negligibleIdeal_complFilter I, isProper_negligibleIdeal_iff,
    Order.Ideal.negligibleIdeal_complFilter]

/-- If `I : Order.Ideal (Set α)` is proper, then `I.complFilter` is `Filter.NeBot`. -/
theorem _root_.Order.Ideal.IsProper.complFilter_neBot {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    I.complFilter.NeBot :=
  Order.Ideal.isProper_iff_complFilter_neBot.mp hI

/-- The negligible ideal of `Filter.cofinite` consists precisely of the finite subsets of `α`. -/
@[grind =]
lemma negligibleIdeal_cofinite {A : Set α} :
    A ∈ (Filter.cofinite : Filter α).negligibleIdeal ↔ A.Finite := by
  simp [Filter.mem_cofinite]

/-- A filter `F` is free if and only if its negligible ideal is proper and contains all finite
subsets (equivalently contains `Filter.cofinite.negligibleIdeal`). -/
theorem isFree_iff_negligibleIdeal {F : Filter α} :
    F.IsFree ↔ F.negligibleIdeal.IsProper ∧
      (Filter.cofinite : Filter α).negligibleIdeal ≤ F.negligibleIdeal := by
  rw [isFree_iff, isProper_negligibleIdeal_iff, negligibleIdeal_le_iff]

/-- For every ultrafilter `U`, `U.negligibleIdeal` is a maximal ideal in `Order.Ideal (Set α)`. -/
theorem _root_.Ultrafilter.isMaximal_negligibleIdeal (U : Ultrafilter α) :
    (U : Filter α).negligibleIdeal.IsMaximal := by
  rw [Order.Ideal.isMaximal_iff_isCoatom]
  refine ⟨(isProper_negligibleIdeal_iff.mpr U.neBot).ne_top, fun J hIJ ↦ ?_⟩
  obtain ⟨A, hAJ, hAI⟩ := exists_mem_notMem_of_lt hIJ
  have hAc_notMem : Aᶜ ∉ (U : Filter α) := fun h ↦ hAI h
  have hA_mem : A ∈ (U : Filter α) := (U.compl_notMem_iff.mp hAc_notMem)
  have hAc_mem_I : Aᶜ ∈ (U : Filter α).negligibleIdeal := by
    simpa only [mem_negligibleIdeal_iff, compl_compl] using hA_mem
  have htop_mem : (⊤ : Set α) ∈ J := by
    have hunion : A ∪ Aᶜ ∈ J := Order.Ideal.sup_mem hAJ (hIJ.le hAc_mem_I)
    simpa only [Set.union_compl_self, Set.top_eq_univ] using hunion
  exact Order.Ideal.top_of_top_mem htop_mem

/-- The negligible ideal `F.negligibleIdeal` is maximal if and only if `F` is an ultrafilter. -/
theorem negligibleIdeal_isMaximal_iff {F : Filter α} :
    F.negligibleIdeal.IsMaximal ↔ ∃ U : Ultrafilter α, (U : Filter α) = F := by
  refine ⟨fun hmax ↦ ?_, fun ⟨U, hU⟩ ↦ hU ▸ U.isMaximal_negligibleIdeal⟩
  have hne : F.NeBot := isProper_negligibleIdeal_iff.mp hmax.toIsProper
  have hcoatom : IsCoatom F.negligibleIdeal := hmax.isCoatom
  have hultra : ∀ A : Set α, Aᶜ ∉ F ↔ A ∈ F := by
    intro A
    refine ⟨fun hAc ↦ ?_, fun hA hAc ↦
      hne.ne (Filter.empty_mem_iff_bot.mp (Set.inter_compl_self A ▸ Filter.inter_mem hA hAc))⟩
    by_contra hA
    have hAc_notI : Aᶜ ∉ F.negligibleIdeal := by
      simpa only [mem_negligibleIdeal_iff, compl_compl] using hA
    have hlt : F.negligibleIdeal < F.negligibleIdeal ⊔ Order.Ideal.principal Aᶜ :=
      Order.Ideal.lt_sup_principal_of_notMem hAc_notI
    have htop : F.negligibleIdeal ⊔ Order.Ideal.principal Aᶜ = ⊤ := hcoatom.2 _ hlt
    have huniv : (Set.univ : Set α) ∈ F.negligibleIdeal ⊔ Order.Ideal.principal Aᶜ := by
      rw [htop]
      trivial
    obtain ⟨B, hBI, C, hCAc, hBC⟩ := Order.Ideal.mem_sup.mp huniv
    have hsub : A ⊆ B := fun a ha ↦ by
      rcases hBC (Set.mem_univ a) with haB | haC
      · exact haB
      · exact (hCAc haC ha).elim
    exact hAc (F.negligibleIdeal.lower hsub hBI)
  exact ⟨Ultrafilter.ofComplNotMemIff F hultra, rfl⟩

end Filter

end FilterIdealDuality

section TraceAndStationaryConvergence

namespace Filter

variable {α : Type*}

/-- Restricting a filter `F` to an $F$-positive subset `I` yields a proper filter
`F ⊓ Filter.principal I`. -/
lemma IsPositiveSet.neBot_inf_principal {F : Filter α} {I : Set α} (hI : F.IsPositiveSet I) :
    (F ⊓ Filter.principal I).NeBot :=
  isPositiveSet_iff_inf_principal_neBot.mp hI

/-- Restricting a free filter `F` to an $F$-positive subset `I` preserves freeness. -/
theorem IsFree.inf_principal {F : Filter α} (hF : F.IsFree) {I : Set α} (hI : F.IsPositiveSet I) :
    (F ⊓ Filter.principal I).IsFree :=
  ⟨hI.neBot_inf_principal, inf_le_left.trans hF.le_cofinite⟩

/-- **Cascales–Kadets–Leonov–Aviles Stationary Convergence Theorem** (general TFAE form):
for an arbitrary filter `F : Filter α` (without `NeBot` or `IsFree`) and any map `seq : α → X` into
a topological space `X`, the following are equivalent:
1. `seq` converges to `x` along `F`;
2. `seq` converges to `x` along every trace filter `F ⊓ Filter.principal I` on an $F$-positive set;
3. `x` is a cluster point of `Filter.map seq (Filter.principal I)` for every $F$-positive set `I`.
-/
theorem tendsto_isPositiveSet_tfae {X : Type*} [TopologicalSpace X] {F : Filter α}
    {seq : α → X} {x : X} :
    List.TFAE
      [Filter.Tendsto seq F (𝓝 x),
       ∀ I : Set α, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x),
       ∀ I : Set α, F.IsPositiveSet I → ClusterPt x (Filter.map seq (Filter.principal I))] := by
  tfae_have 1 → 2 := fun h _ _ ↦ h.mono_left inf_le_left
  tfae_have 2 → 3 := fun h I hI ↦ by
    have : (F ⊓ Filter.principal I).NeBot := hI.neBot_inf_principal
    have hcl : ClusterPt x (Filter.map seq (F ⊓ Filter.principal I)) :=
      Filter.Tendsto.mapClusterPt (h I hI)
    exact hcl.mono (Filter.map_mono inf_le_right)
  tfae_have 3 → 1 := fun h U hU ↦ by
    by_contra hnot
    have hpos : F.IsPositiveSet (seq ⁻¹' U)ᶜ := by
      rw [isPositiveSet_iff, compl_compl]
      exact hnot
    have hcl : ClusterPt x (Filter.map seq (Filter.principal (seq ⁻¹' U)ᶜ)) := h _ hpos
    have hUc : Uᶜ ∈ Filter.map seq (Filter.principal (seq ⁻¹' U)ᶜ) := by
      rw [Filter.mem_map, Filter.mem_principal]
      exact Set.Subset.rfl
    obtain ⟨y, hyU, hyUc⟩ := @Filter.nonempty_of_mem _ _ hcl _
      (Filter.inter_mem (Filter.mem_inf_of_left hU) (Filter.mem_inf_of_right hUc))
    exact hyUc hyU
  tfae_finish

/-- Characterization of filter convergence via convergence along all $F$-positive trace filters. -/
theorem tendsto_iff_forall_isPositiveSet_tendsto {X : Type*} [TopologicalSpace X] {F : Filter α}
    {seq : α → X} {x : X} :
    Filter.Tendsto seq F (𝓝 x) ↔
      ∀ I : Set α, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x) :=
  (tendsto_isPositiveSet_tfae).out 1 2

/-- Characterization of filter convergence via cluster points on all $F$-positive sets. -/
theorem tendsto_iff_forall_isPositiveSet_clusterPt {X : Type*} [TopologicalSpace X] {F : Filter α}
    {seq : α → X} {x : X} :
    Filter.Tendsto seq F (𝓝 x) ↔
      ∀ I : Set α, F.IsPositiveSet I → ClusterPt x (Filter.map seq (Filter.principal I)) :=
  (tendsto_isPositiveSet_tfae).out 1 3

/-- Characterization of filter convergence via simultaneous trace convergence and cluster points on
all $F$-positive sets. -/
theorem tendsto_iff_forall_isPositiveSet_tendsto_and_clusterPt {X : Type*} [TopologicalSpace X]
    {F : Filter α} {seq : α → X} {x : X} :
    Filter.Tendsto seq F (𝓝 x) ↔
      (∀ I : Set α, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x)) ∧
        (∀ I : Set α, F.IsPositiveSet I → ClusterPt x (Filter.map seq (Filter.principal I))) :=
  ⟨fun h ↦ ⟨tendsto_iff_forall_isPositiveSet_tendsto.mp h,
      tendsto_iff_forall_isPositiveSet_clusterPt.mp h⟩,
    fun h ↦ tendsto_iff_forall_isPositiveSet_tendsto.mpr h.1⟩

/-- **Cascales–Kadets–Leonov–Aviles Stationary Convergence Theorem on `ℕ`**: for any filter `F` on
`ℕ` refining `Filter.atTop` (in particular, any free filter on `ℕ`), convergence `seq → x` along
`F` is equivalent to:
1. trace convergence along `F ⊓ Filter.principal I` for every $F$-positive set `I`;
2. `x` being a cluster point of `Filter.map seq (Filter.atTop ⊓ Filter.principal I)` for every
   $F$-positive set `I`;
3. `x` being a cluster point of the increasing subsequence `seq ∘ Nat.nth (· ∈ I)` along
   `Filter.atTop` for every $F$-positive set `I`. -/
theorem tendsto_isPositiveSet_atTop_tfae {X : Type*} [TopologicalSpace X] {F : Filter ℕ}
    (hF : F ≤ Filter.atTop) {seq : ℕ → X} {x : X} :
    List.TFAE
      [Filter.Tendsto seq F (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I → Filter.Tendsto seq (F ⊓ Filter.principal I) (𝓝 x),
       ∀ I : Set ℕ, F.IsPositiveSet I →
         ClusterPt x (Filter.map seq (Filter.atTop ⊓ Filter.principal I)),
       ∀ I : Set ℕ, F.IsPositiveSet I →
         ClusterPt x (Filter.map (seq ∘ Nat.nth (· ∈ I)) Filter.atTop)] := by
  tfae_have 1 → 2 := fun h _ _ ↦ h.mono_left inf_le_left
  tfae_have 2 → 3 := fun h I hI ↦ by
    have : (F ⊓ Filter.principal I).NeBot := hI.neBot_inf_principal
    have hcl : ClusterPt x (Filter.map seq (F ⊓ Filter.principal I)) :=
      Filter.Tendsto.mapClusterPt (h I hI)
    exact hcl.mono (Filter.map_mono (inf_le_inf_right _ hF))
  tfae_have 3 → 4 := fun h I hI ↦ by
    have hF_free : F.IsFree := IsFree.nat_iff.mpr ⟨hI.neBot, hF⟩
    have hI_inf : I.Infinite := hF_free.isPositiveSet_infinite hI
    rw [← Filter.map_map, map_nat_nth_atTop_eq_inf_principal hI_inf]
    exact h I hI
  tfae_have 4 → 3 := fun h I hI ↦ by
    have hF_free : F.IsFree := IsFree.nat_iff.mpr ⟨hI.neBot, hF⟩
    have hI_inf : I.Infinite := hF_free.isPositiveSet_infinite hI
    have hcl := h I hI
    rwa [← Filter.map_map, map_nat_nth_atTop_eq_inf_principal hI_inf] at hcl
  tfae_have 3 → 1 := fun h ↦
    tendsto_iff_forall_isPositiveSet_clusterPt.mpr fun I hI ↦
      (h I hI).mono (Filter.map_mono inf_le_right)
  tfae_finish

/-- Cluster-point characterization on `Filter.atTop ⊓ Filter.principal I` for convergence along a
filter `F ≤ Filter.atTop` on `ℕ`. -/
theorem tendsto_iff_forall_isPositiveSet_clusterPt_atTop_inf_principal {X : Type*}
    [TopologicalSpace X] {F : Filter ℕ} (hF : F ≤ Filter.atTop) {seq : ℕ → X} {x : X} :
    Filter.Tendsto seq F (𝓝 x) ↔
      ∀ I : Set ℕ, F.IsPositiveSet I →
        ClusterPt x (Filter.map seq (Filter.atTop ⊓ Filter.principal I)) :=
  (tendsto_isPositiveSet_atTop_tfae hF).out 1 3

/-- Subsequence cluster-point characterization via `Nat.nth` for convergence along a filter
`F ≤ Filter.atTop` on `ℕ`. -/
theorem tendsto_iff_forall_isPositiveSet_clusterPt_nat_nth {X : Type*} [TopologicalSpace X]
    {F : Filter ℕ} (hF : F ≤ Filter.atTop) {seq : ℕ → X} {x : X} :
    Filter.Tendsto seq F (𝓝 x) ↔
      ∀ I : Set ℕ, F.IsPositiveSet I →
        ClusterPt x (Filter.map (seq ∘ Nat.nth (· ∈ I)) Filter.atTop) :=
  (tendsto_isPositiveSet_atTop_tfae hF).out 1 4

/-- Positive witness for stationary convergence: `n ↦ (n + 1 : ℝ)⁻¹` converges to `0` along every
`Filter.cofinite`-positive subsequence on `ℕ`. -/
theorem tendsto_cofinite_inv_succ_zero_nat :
    ∀ I : Set ℕ, (Filter.cofinite : Filter ℕ).IsPositiveSet I →
      ClusterPt (0 : ℝ) (Filter.map (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹))
        (Filter.atTop ⊓ Filter.principal I)) := by
  refine (tendsto_iff_forall_isPositiveSet_clusterPt_atTop_inf_principal
    (F := (Filter.cofinite : Filter ℕ)) (Nat.cofinite_eq_atTop.le)).mp ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Negative witness for stationary convergence: `n ↦ (-1 : ℝ) ^ n` does not converge to `1` along
`Filter.cofinite`, witnessed by the positive set of odd natural numbers. -/
theorem not_tendsto_cofinite_neg_one_pow_nat :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n) Filter.cofinite (𝓝 (1 : ℝ)) := by
  intro h
  have hodd : (Filter.cofinite : Filter ℕ).IsPositiveSet {n : ℕ | Odd n} :=
    isPositiveSet_cofinite_iff.mpr
      ((Set.infinite_range_of_injective (fun _ _ hij ↦ by dsimp at hij; omega :
        Function.Injective fun k : ℕ ↦ 2 * k + 1)).mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩))
  have hcl := (tendsto_iff_forall_isPositiveSet_clusterPt_atTop_inf_principal
    (F := (Filter.cofinite : Filter ℕ)) Nat.cofinite_eq_atTop.le).mp h {n : ℕ | Odd n} hodd
  have hmem : {(-1 : ℝ)} ∈ Filter.map (fun n : ℕ ↦ (-1 : ℝ) ^ n)
      (Filter.atTop ⊓ Filter.principal {n : ℕ | Odd n}) := by
    rw [Filter.mem_map]
    exact Filter.mem_inf_of_right (Filter.mem_principal.mpr fun n hn ↦ by simp [Odd.neg_one_pow hn])
  obtain ⟨y, hy_ball, hy_eq⟩ := @Filter.nonempty_of_mem _ _ hcl _
    (Filter.inter_mem (Filter.mem_inf_of_left (Metric.ball_mem_nhds (1 : ℝ) one_pos))
      (Filter.mem_inf_of_right hmem))
  simp only [Set.mem_singleton_iff] at hy_eq
  rw [hy_eq, Metric.mem_ball, Real.dist_eq] at hy_ball
  norm_num at hy_ball

end Filter

end TraceAndStationaryConvergence



module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Finset.Max
import Mathlib.Order.FixedPoints

/-!
# Ordered Matroid Dominance, Fleiner's Matroid Kernel Theorem, and Greedy Dominance Optimality

This module develops ordered matroids, closure-based ordered dominance sets, Fleiner's matroid
kernel theorem (proved via Knaster–Tarski fixed points), greedy weight-optimality of dominating
independent sets, and concrete examples including a 3-matroid counterexample:

## Main declarations

- `Matroid.domSet`, `Matroid.domSet_def`, `Matroid.mem_domSet_iff`,
  `Matroid.mem_domSet_iff_exists_subset`, `Matroid.domSet_subset_ground`,
  `Matroid.subset_domSet`, `Matroid.domSet_empty`: ordered dominance set of a subset `K` in `M`
  with respect to an explicit strict relation `lt : α → α → Prop`.
- `Matroid.IsMatroidKernelOn`, `Matroid.isMatroidKernelOn_def`, `Matroid.isMatroidKernelOn_iff`,
  `Matroid.IsMatroidKernelOn.symm`, `Matroid.IsMatroidKernelOn.exists_finset_union_partition`,
  `Matroid.IsMatroidKernel`, `Matroid.isMatroidKernel_def`, `Matroid.isMatroidKernel_iff`,
  `Matroid.IsMatroidKernel.symm`: relative and ambient matroid kernels for pairs of ordered
  matroids `(M₁, lt₁)` and `(M₂, lt₂)` together with covered-subset partition extraction.
- `Matroid.exists_isMatroidKernelOn_finite`, `Matroid.exists_isMatroidKernelOn_finset`,
  `Matroid.exists_isMatroidKernel`: **Fleiner's Matroid Kernel Theorem** via Knaster–Tarski fixed
  points on `OrderHom (Set α) (Set α)`.
- `Matroid.Indep.isBasis_of_subset_domSet`, `Matroid.Indep.card_filter_le_of_subset_domSet`,
  `Matroid.Indep.sum_le_sum_of_subset_domSet`: prefix basis invariance and greedy weight-optimality
  of any `M`-independent set `K ⊆ S` dominating `S` under a weight-nonincreasing strict total order.
- `Matroid.exists_isMatroidKernelOn_fin_three_lt_ne`, `Matroid.exists_not_isMatroidKernelOn`,
  `Matroid.exists_three_matroids_no_common_indep_domSet_cover`: concrete examples on `Fin 3`
  (distinct orders `lt₁ ≠ lt₂`, a non-kernel independent set, and 3-matroid kernel failure).

## References

* Paritosh Garg, Linus Jordan, Ola Svensson, *Semi-Streaming Algorithms for Submodular Matroid
  Intersection*, arXiv:2102.04348 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped BigOperators

namespace Matroid

/-! ### 1. Ordered Dominance Set and Matroid Kernel Predicates -/

section DominanceAndKernel

variable {α : Type*}

/-- The *ordered dominance set* `D_{M, lt}(K)` of a subset `K : Set α` in a matroid `M : Matroid α`
with respect to a strict order relation `lt : α → α → Prop`, consisting of all ground elements
`e ∈ M.E` that either belong to `K` or lie in the closure `M.closure {c ∈ K | lt c e}` of the
`lt`-strictly preceding elements of `K`. -/
@[expose]
def domSet (M : Matroid α) (lt : α → α → Prop) (K : Set α) : Set α :=
  {e ∈ M.E | e ∈ K ∨ e ∈ M.closure {c ∈ K | lt c e}}

/-- Unfolded set-comprehension definition of `Matroid.domSet`. -/
lemma domSet_def (M : Matroid α) (lt : α → α → Prop) (K : Set α) :
    M.domSet lt K = {e ∈ M.E | e ∈ K ∨ e ∈ M.closure {c ∈ K | lt c e}} := rfl

/-- Membership characterization of `Matroid.domSet`. -/
@[simp, grind =]
lemma mem_domSet_iff {M : Matroid α} {lt : α → α → Prop} {K : Set α} {e : α} :
    e ∈ M.domSet lt K ↔ e ∈ M.E ∧ (e ∈ K ∨ e ∈ M.closure {c ∈ K | lt c e}) :=
  Iff.rfl

/-- Existential-subset characterization of `Matroid.domSet`: `e ∈ M.domSet lt K` holds if and only
if `e ∈ M.E` and either `e ∈ K` or `e ∈ M.closure C` for some subset `C ⊆ K` of elements strictly
preceding `e` under `lt`. -/
theorem mem_domSet_iff_exists_subset {M : Matroid α} {lt : α → α → Prop} {K : Set α} {e : α} :
    e ∈ M.domSet lt K ↔
      e ∈ M.E ∧ (e ∈ K ∨ ∃ C ⊆ K, (∀ c ∈ C, lt c e) ∧ e ∈ M.closure C) := by
  rw [mem_domSet_iff]
  refine and_congr_right fun _ ↦ or_congr_right ⟨fun h ↦ ?_, fun ⟨C, hCK, hlt, heC⟩ ↦ ?_⟩
  · exact ⟨{c ∈ K | lt c e}, fun _ hc ↦ hc.1, fun _ hc ↦ hc.2, h⟩
  · refine M.closure_mono ?_ heC
    intro c hc
    exact ⟨hCK hc, hlt c hc⟩

/-- Every element of `M.domSet lt K` belongs to the ground set `M.E`. -/
lemma domSet_subset_ground (M : Matroid α) (lt : α → α → Prop) (K : Set α) :
    M.domSet lt K ⊆ M.E :=
  fun _ he ↦ he.1

/-- Every subset `K ⊆ M.E` is contained in `M.domSet lt K`. -/
lemma subset_domSet {M : Matroid α} (lt : α → α → Prop) {K : Set α} (hK : K ⊆ M.E) :
    K ⊆ M.domSet lt K :=
  fun _ he ↦ ⟨hK he, Or.inl he⟩

/-- The ordered dominance set of `∅` equals `M.closure ∅` (the set of loops of `M`). -/
@[simp, grind =]
lemma domSet_empty (M : Matroid α) (lt : α → α → Prop) :
    M.domSet lt ∅ = M.closure ∅ := by
  ext e
  simp only [mem_domSet_iff, mem_empty_iff_false, false_and, ofPred_false, false_or,
    and_iff_right_iff_imp]
  exact fun he ↦ M.closure_subset_ground ∅ he

/-- Relative matroid kernel predicate: `K` is an `(M₁, lt₁)`–`(M₂, lt₂)` *matroid kernel* on `U`
if `K ⊆ U`, `K` is independent in both `M₁` and `M₂`, and every element of `U` is dominated by `K`
in `(M₁, lt₁)` or in `(M₂, lt₂)`. -/
structure IsMatroidKernelOn (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop) (U K : Set α) : Prop where
  /-- The kernel `K` is contained in the ambient subset `U`. -/
  subset : K ⊆ U
  /-- `K` is independent in the first matroid `M₁`. -/
  indep_left : M₁.Indep K
  /-- `K` is independent in the second matroid `M₂`. -/
  indep_right : M₂.Indep K
  /-- Every element of `U` lies in `M₁.domSet lt₁ K` or `M₂.domSet lt₂ K`. -/
  subset_domSet_union : U ⊆ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K

/-- Unfolded conjunction characterization of `Matroid.IsMatroidKernelOn`. -/
lemma isMatroidKernelOn_def (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop) (U K : Set α) :
    IsMatroidKernelOn M₁ M₂ lt₁ lt₂ U K ↔
      K ⊆ U ∧ M₁.Indep K ∧ M₂.Indep K ∧ U ⊆ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical equivalence characterization of `Matroid.IsMatroidKernelOn`. -/
@[simp, grind =]
lemma isMatroidKernelOn_iff {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop} {U K : Set α} :
    IsMatroidKernelOn M₁ M₂ lt₁ lt₂ U K ↔
      K ⊆ U ∧ M₁.Indep K ∧ M₂.Indep K ∧ U ⊆ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K :=
  isMatroidKernelOn_def M₁ M₂ lt₁ lt₂ U K

/-- Symmetry of `Matroid.IsMatroidKernelOn` under swapping `(M₁, lt₁)` and `(M₂, lt₂)`. -/
theorem IsMatroidKernelOn.symm {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop} {U K : Set α}
    (h : IsMatroidKernelOn M₁ M₂ lt₁ lt₂ U K) :
    IsMatroidKernelOn M₂ M₁ lt₂ lt₁ U K :=
  ⟨h.subset, h.indep_right, h.indep_left, h.subset_domSet_union.trans (union_comm _ _).subset⟩

/-- Covered-subset partition extraction from a relative matroid kernel on a finite set `S`:
if `IsMatroidKernelOn M₁ M₂ lt₁ lt₂ (S : Set α) (K : Set α)`, then `S` splits as `S = S₁ ∪ S₂`
with `K ⊆ S₁`, `K ⊆ S₂`, `(S₁ : Set α) ⊆ M₁.domSet lt₁ K`, and `(S₂ : Set α) ⊆ M₂.domSet lt₂ K`. -/
theorem IsMatroidKernelOn.exists_finset_union_partition [DecidableEq α]
    {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop} {S K : Finset α}
    (h : IsMatroidKernelOn M₁ M₂ lt₁ lt₂ (S : Set α) (K : Set α)) :
    ∃ S₁ S₂ : Finset α,
      S = S₁ ∪ S₂ ∧ K ⊆ S₁ ∧ K ⊆ S₂ ∧
        (S₁ : Set α) ⊆ M₁.domSet lt₁ (K : Set α) ∧
        (S₂ : Set α) ⊆ M₂.domSet lt₂ (K : Set α) := by
  classical
  let S₁ : Finset α := S.filter (· ∈ M₁.domSet lt₁ (K : Set α))
  let S₂ : Finset α := S.filter (· ∈ M₂.domSet lt₂ (K : Set α))
  have hKS : K ⊆ S := Finset.coe_subset.mp h.subset
  have hKdom₁ : (K : Set α) ⊆ M₁.domSet lt₁ (K : Set α) :=
    subset_domSet lt₁ h.indep_left.subset_ground
  have hKdom₂ : (K : Set α) ⊆ M₂.domSet lt₂ (K : Set α) :=
    subset_domSet lt₂ h.indep_right.subset_ground
  refine ⟨S₁, S₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.Subset.antisymm (fun e heS ↦ ?_)
      (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
    rcases h.subset_domSet_union heS with he₁ | he₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heS, he₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heS, he₂⟩)
  · exact fun e heK ↦ Finset.mem_filter.mpr ⟨hKS heK, hKdom₁ heK⟩
  · exact fun e heK ↦ Finset.mem_filter.mpr ⟨hKS heK, hKdom₂ heK⟩
  · intro e he; exact (Finset.mem_filter.mp he).2
  · intro e he; exact (Finset.mem_filter.mp he).2

/-- Global matroid kernel predicate for two ordered matroids `(M₁, lt₁)` and `(M₂, lt₂)` sharing a
common ground set: `M₁.E = M₂.E` and `K` is a relative kernel on `M₁.E` (equivalently,
`M₁.Indep K`, `M₂.Indep K`, and `M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K = M₁.E`). -/
@[expose]
def IsMatroidKernel (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop) (K : Set α) : Prop :=
  M₁.E = M₂.E ∧ IsMatroidKernelOn M₁ M₂ lt₁ lt₂ M₁.E K

/-- Unfolded definition of `Matroid.IsMatroidKernel`. -/
lemma isMatroidKernel_def (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop) (K : Set α) :
    IsMatroidKernel M₁ M₂ lt₁ lt₂ K ↔
      M₁.E = M₂.E ∧ IsMatroidKernelOn M₁ M₂ lt₁ lt₂ M₁.E K :=
  Iff.rfl

/-- Characterization of `Matroid.IsMatroidKernel` via common independence and the exact ground-set
equality `M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K = M₁.E`. -/
@[simp, grind =]
lemma isMatroidKernel_iff {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop} {K : Set α} :
    IsMatroidKernel M₁ M₂ lt₁ lt₂ K ↔
      M₁.E = M₂.E ∧ M₁.Indep K ∧ M₂.Indep K ∧ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K = M₁.E := by
  rw [isMatroidKernel_def, isMatroidKernelOn_iff]
  refine and_congr_right fun hE ↦ ⟨fun ⟨_, h1, h2, hcov⟩ ↦ ⟨h1, h2, Subset.antisymm ?_ hcov⟩,
    fun ⟨h1, h2, heq⟩ ↦ ⟨h1.subset_ground, h1, h2, heq.symm.subset⟩⟩
  exact union_subset (M₁.domSet_subset_ground lt₁ K)
    ((M₂.domSet_subset_ground lt₂ K).trans_eq hE.symm)

/-- Symmetry of `Matroid.IsMatroidKernel` under swapping `(M₁, lt₁)` and `(M₂, lt₂)`. -/
theorem IsMatroidKernel.symm {M₁ M₂ : Matroid α} {lt₁ lt₂ : α → α → Prop} {K : Set α}
    (h : IsMatroidKernel M₁ M₂ lt₁ lt₂ K) :
    IsMatroidKernel M₂ M₁ lt₂ lt₁ K := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1]
  exact h.2.symm

end DominanceAndKernel

/-! ### 2. Fleiner's Matroid Kernel Theorem via Knaster–Tarski Fixed Points -/

section FleinerKernel

variable {α : Type*}

/-- Elements of `U` spanned in `M` by `lt`-strictly preceding elements of `A ∩ U`. -/
private def rejSet (M : Matroid α) (lt : α → α → Prop) (U A : Set α) : Set α :=
  {e ∈ U | e ∈ M.closure {x ∈ A ∩ U | lt x e}}

/-- Elements of `A ∩ U` not rejected by `rejSet M lt U A`. -/
private def selSet (M : Matroid α) (lt : α → α → Prop) (U A : Set α) : Set α :=
  (A ∩ U) \ rejSet M lt U A

private lemma rejSet_mono (M : Matroid α) (lt : α → α → Prop) (U : Set α) :
    Monotone (rejSet M lt U) := by
  intro A B hAB e he
  refine ⟨he.1, M.closure_mono ?_ he.2⟩
  intro x hx
  exact ⟨⟨hAB hx.1.1, hx.1.2⟩, hx.2⟩

/-- Every nonempty finite set admits a `lt`-maximum element under `[IsStrictTotalOrder α lt]`. -/
private lemma exists_max_of_finite (lt : α → α → Prop) [IsStrictTotalOrder α lt]
    {S : Set α} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x = m ∨ lt x m := by
  classical
  let L : LinearOrder α := linearOrderOfSTO lt
  let m : α := @Finset.max' α L hfin.toFinset (hfin.toFinset_nonempty.mpr hne)
  have hmS : m ∈ S := hfin.mem_toFinset.mp (@Finset.max'_mem α L hfin.toFinset _)
  refine ⟨m, hmS, fun x hxS ↦ ?_⟩
  have hle : @LE.le α L.toLE x m :=
    @Finset.le_max' α L hfin.toFinset x (hfin.mem_toFinset.mpr hxS)
  exact hle

/-- Any finite subset `J ⊆ selSet M lt U A` with `U ⊆ M.E` is `M`-independent, proved by peeling
off the `lt`-maximum element of `J`. -/
private lemma selSet_indep {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {U : Set α} (hUfin : U.Finite) (hUE : U ⊆ M.E) (A : Set α) :
    M.Indep (selSet M lt U A) := by
  suffices hmain : ∀ n : ℕ, ∀ J : Set α, J ⊆ selSet M lt U A → J.ncard = n → M.Indep J by
    exact hmain _ (selSet M lt U A) Subset.rfl rfl
  intro n
  induction n with
  | zero =>
    intro J hJ hcard
    have hfinJ : J.Finite := hUfin.subset (hJ.trans (sdiff_subset.trans inter_subset_right))
    rw [(ncard_eq_zero hfinJ).mp hcard]
    exact M.empty_indep
  | succ k ih =>
    intro J hJ hcard
    have hfinJ : J.Finite := hUfin.subset (hJ.trans (sdiff_subset.trans inter_subset_right))
    have hne : J.Nonempty := (ncard_pos hfinJ).mp (by omega)
    obtain ⟨m, hmJ, hmax⟩ := exists_max_of_finite lt hfinJ hne
    have hcard_sdiff : (J \ {m}).ncard = k := by
      have h1 := ncard_sdiff_singleton_add_one hmJ hfinJ
      omega
    have hind_sdiff : M.Indep (J \ {m}) := ih (J \ {m}) (sdiff_subset.trans hJ) hcard_sdiff
    have hm_sel : m ∈ selSet M lt U A := hJ hmJ
    have hmE : m ∈ M.E := hUE hm_sel.1.2
    have hm_not_cl : m ∉ M.closure (J \ {m}) := by
      intro hmcl
      refine hm_sel.2 ⟨hm_sel.1.2, M.closure_mono ?_ hmcl⟩
      rintro x ⟨hxJ, hxm⟩
      exact ⟨(hJ hxJ).1, (hmax x hxJ).resolve_left hxm⟩
    have hins : insert m (J \ {m}) = J := by
      ext x
      simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun hxm ↦ hxm ▸ hmJ) And.left,
        fun hxJ ↦ (eq_or_ne x m).imp_right fun hne' ↦ ⟨hxJ, hne'⟩⟩
    rw [← hins, hind_sdiff.insert_indep_iff_of_notMem (fun h ↦ h.2 rfl)]
    exact ⟨hmE, hm_not_cl⟩

/-- Every `x ∈ A ∩ U` lies in the closure of the `lt`-at-most-`x` elements of `selSet M lt U A`. -/
private lemma mem_closure_selSet_le {M : Matroid α} {lt : α → α → Prop} [IsStrictTotalOrder α lt]
    {U : Set α} (hUfin : U.Finite) (hUE : U ⊆ M.E) (A : Set α) :
    ∀ x ∈ A ∩ U, x ∈ M.closure {c ∈ selSet M lt U A | lt c x ∨ c = x} := by
  suffices hmain : ∀ n : ℕ, ∀ x ∈ A ∩ U, {y ∈ A ∩ U | lt y x}.ncard = n →
      x ∈ M.closure {c ∈ selSet M lt U A | lt c x ∨ c = x} by
    exact fun x hx ↦ hmain _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hcard
    by_cases hrej : x ∈ rejSet M lt U A
    · have hsub : {y ∈ A ∩ U | lt y x} ⊆ M.closure {c ∈ selSet M lt U A | lt c x ∨ c = x} := by
        rintro y ⟨hyAU, hyx⟩
        have hssub : {z ∈ A ∩ U | lt z y} ⊂ {z ∈ A ∩ U | lt z x} := by
          refine ⟨fun z hz ↦ ⟨hz.1, _root_.trans hz.2 hyx⟩, fun hsub' ↦ ?_⟩
          exact irrefl_of lt y (hsub' ⟨hyAU, hyx⟩).2
        have hlt_card : {z ∈ A ∩ U | lt z y}.ncard < n := by
          rw [← hcard]
          exact ncard_lt_ncard hssub (hUfin.subset (fun _ hz ↦ hz.1.2))
        have hycl := ih _ hlt_card y hyAU rfl
        refine M.closure_mono ?_ hycl
        intro c hc
        exact ⟨hc.1, Or.inl (hc.2.elim (fun hcy ↦ _root_.trans hcy hyx) (fun hcy ↦ hcy ▸ hyx))⟩
      exact M.closure_subset_closure_of_subset_closure hsub hrej.2
    · exact M.mem_closure_of_mem' ⟨⟨hx, hrej⟩, Or.inr rfl⟩ (hUE hx.2)

/-- Both `A ∩ U` and `rejSet M lt U A` are dominated by `selSet M lt U A` in `(M, lt)`. -/
private lemma union_rejSet_subset_domSet_selSet {M : Matroid α} {lt : α → α → Prop}
    [IsStrictTotalOrder α lt] {U : Set α} (hUfin : U.Finite) (hUE : U ⊆ M.E) (A : Set α) :
    (A ∩ U) ∪ rejSet M lt U A ⊆ M.domSet lt (selSet M lt U A) := by
  have hcl_lt : ∀ e ∈ U, M.closure {y ∈ A ∩ U | lt y e} ⊆
      M.closure {c ∈ selSet M lt U A | lt c e} := by
    intro e _
    refine M.closure_subset_closure_of_subset_closure fun y ⟨hyAU, hye⟩ ↦ ?_
    refine M.closure_mono ?_ (mem_closure_selSet_le (lt := lt) hUfin hUE A y hyAU)
    intro c hc
    exact ⟨hc.1, hc.2.elim (fun hcy ↦ _root_.trans hcy hye) (fun hcy ↦ hcy ▸ hye)⟩
  rintro e (heAU | herej)
  · by_cases hrej : e ∈ rejSet M lt U A
    · exact ⟨hUE heAU.2, Or.inr (hcl_lt e heAU.2 hrej.2)⟩
    · exact ⟨hUE heAU.2, Or.inl ⟨heAU, hrej⟩⟩
  · exact ⟨hUE herej.1, Or.inr (hcl_lt e herej.1 herej.2)⟩

/-- **Fleiner's Matroid Kernel Theorem (finite subset form)**: for any two matroids `M₁, M₂` on `α`,
any two strict total orders `lt₁, lt₂` on `α`, and any finite common ground subset `U ⊆ M₁.E`,
`U ⊆ M₂.E`, there exists a subset `K ⊆ U` that is a matroid kernel on `U`. -/
theorem exists_isMatroidKernelOn_finite (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂] {U : Set α}
    (hUfin : U.Finite) (hU₁ : U ⊆ M₁.E) (hU₂ : U ⊆ M₂.E) :
    ∃ K : Set α, IsMatroidKernelOn M₁ M₂ lt₁ lt₂ U K := by
  let F : OrderHom (Set α) (Set α) :=
    { toFun := fun A ↦ U \ rejSet M₂ lt₂ U (U \ rejSet M₁ lt₁ U A)
      monotone' := fun A B hAB ↦ sdiff_le_sdiff_left <|
        rejSet_mono M₂ lt₂ U <| sdiff_le_sdiff_left <| rejSet_mono M₁ lt₁ U hAB }
  let A : Set α := OrderHom.lfp F
  have hFA : F A = A := OrderHom.map_lfp F
  have hAU : A ⊆ U := hFA ▸ sdiff_subset
  let B : Set α := U \ rejSet M₁ lt₁ U A
  have hBU : B ⊆ U := sdiff_subset
  have hA_eq : A = U \ rejSet M₂ lt₂ U B := hFA.symm
  let K : Set α := A ∩ B
  have hK_sel₁ : K = selSet M₁ lt₁ U A := by
    ext x
    simp only [K, B, selSet, mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hxA, _, hxR⟩ ↦ ⟨⟨hxA, hAU hxA⟩, hxR⟩, fun ⟨⟨hxA, hxU⟩, hxR⟩ ↦ ⟨hxA, hxU, hxR⟩⟩
  have hK_sel₂ : K = selSet M₂ lt₂ U B := by
    ext x
    simp only [K, hA_eq, selSet, mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨⟨_, hxR⟩, hxB⟩ ↦ ⟨⟨hxB, hBU hxB⟩, hxR⟩, fun ⟨⟨hxB, hxU⟩, hxR⟩ ↦ ⟨⟨hxU, hxR⟩, hxB⟩⟩
  refine ⟨K, inter_subset_left.trans hAU, ?_, ?_, ?_⟩
  · rw [hK_sel₁]; exact selSet_indep hUfin hU₁ A
  · rw [hK_sel₂]; exact selSet_indep hUfin hU₂ B
  · intro e heU
    by_cases heR₁ : e ∈ rejSet M₁ lt₁ U A
    · left
      rw [hK_sel₁]
      exact union_rejSet_subset_domSet_selSet hUfin hU₁ A (Or.inr heR₁)
    · right
      rw [hK_sel₂]
      have heB : e ∈ B := ⟨heU, heR₁⟩
      exact union_rejSet_subset_domSet_selSet hUfin hU₂ B (Or.inl ⟨heB, heU⟩)

/-- **Fleiner's Matroid Kernel Theorem (`Finset` form)**: for any two matroids `M₁, M₂` on `α`,
any two strict total orders `lt₁, lt₂` on `α`, and any `U : Finset α` with `(U : Set α) ⊆ M₁.E` and
`(U : Set α) ⊆ M₂.E`, there exists `K : Finset α` satisfying
`IsMatroidKernelOn M₁ M₂ lt₁ lt₂ (U : Set α) (K : Set α)`. -/
theorem exists_isMatroidKernelOn_finset (M₁ M₂ : Matroid α) (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂] {U : Finset α}
    (hU₁ : (U : Set α) ⊆ M₁.E) (hU₂ : (U : Set α) ⊆ M₂.E) :
    ∃ K : Finset α, IsMatroidKernelOn M₁ M₂ lt₁ lt₂ (U : Set α) (K : Set α) := by
  obtain ⟨K, hK⟩ := exists_isMatroidKernelOn_finite M₁ M₂ lt₁ lt₂ U.finite_toSet hU₁ hU₂
  have hKfin : K.Finite := U.finite_toSet.subset hK.subset
  exact ⟨hKfin.toFinset, by rwa [hKfin.coe_toFinset]⟩

/-- **Fleiner's Matroid Kernel Theorem (ambient ground set form)**: for any finite matroid `M₁`
and matroid `M₂` sharing the same ground set `M₁.E = M₂.E`, and any two strict total orders
`lt₁, lt₂` on `α`, there exists an `(M₁, lt₁)`–`(M₂, lt₂)` matroid kernel `K ⊆ M₁.E`. -/
theorem exists_isMatroidKernel (M₁ M₂ : Matroid α) [M₁.Finite] (lt₁ lt₂ : α → α → Prop)
    [IsStrictTotalOrder α lt₁] [IsStrictTotalOrder α lt₂] (hE : M₁.E = M₂.E) :
    ∃ K : Set α, IsMatroidKernel M₁ M₂ lt₁ lt₂ K := by
  obtain ⟨K, hK⟩ := exists_isMatroidKernelOn_finite M₁ M₂ lt₁ lt₂ M₁.ground_finite
    Subset.rfl hE.subset
  exact ⟨K, hE, hK⟩

end FleinerKernel

/-! ### 3. Greedy Weight-Optimality of Dominating Independent Sets -/

section GreedyOptimality

variable {α : Type*}

/-- If `K ⊆ S` is `M`-independent and dominates `S` under `lt`, then for every downward-closed
subset `P ⊆ S` under `lt` (such as `{x ∈ S | lt x a ∨ x = a}`), `K ∩ P` is an `M`-basis of `P`. -/
theorem Indep.isBasis_of_subset_domSet {M : Matroid α} {lt : α → α → Prop}
    {S K P : Set α} (hK : M.Indep K) (hSdom : S ⊆ M.domSet lt K) (hPS : P ⊆ S)
    (hdown : ∀ x ∈ K, ∀ y ∈ P, lt x y → x ∈ P) :
    M.IsBasis (K ∩ P) P := by
  refine (hK.inter_right P).isBasis_of_subset_of_subset_closure inter_subset_right fun e heP ↦ ?_
  rcases hSdom (hPS heP) with ⟨heE, heK | hecl⟩
  · exact M.mem_closure_of_mem' ⟨heK, heP⟩ heE
  · refine M.closure_mono ?_ hecl
    intro c hc
    exact ⟨hc.1, hdown c hc.1 e heP hc.2⟩

/-- Prefix cardinality dominance: if `K, I ⊆ S` are `M`-independent and `S ⊆ M.domSet lt K`, then
on every `lt`-initial segment of `S` up to any `b : α`, `I` has no more elements than `K`. -/
theorem Indep.card_filter_le_of_subset_domSet [DecidableEq α] {lt : α → α → Prop}
    [IsStrictTotalOrder α lt] [DecidableRel lt] {M : Matroid α} {S K I : Finset α}
    (hKS : K ⊆ S) (hIS : I ⊆ S) (hK : M.Indep (K : Set α)) (hI : M.Indep (I : Set α))
    (hSdom : (S : Set α) ⊆ M.domSet lt (K : Set α)) (b : α) :
    (I.filter (fun x ↦ lt x b ∨ x = b)).card ≤ (K.filter (fun x ↦ lt x b ∨ x = b)).card := by
  let P : Finset α := S.filter (fun x ↦ lt x b ∨ x = b)
  have hPS : (P : Set α) ⊆ (S : Set α) := Finset.coe_subset.mpr (Finset.filter_subset _ S)
  have hdown : ∀ x ∈ (K : Set α), ∀ y ∈ (P : Set α), lt x y → x ∈ (P : Set α) := by
    intro x hxK y hyP hxy
    rcases Finset.mem_filter.mp hyP with ⟨_, hyb | rfl⟩
    · exact Finset.mem_filter.mpr ⟨hKS hxK, Or.inl (_root_.trans hxy hyb)⟩
    · exact Finset.mem_filter.mpr ⟨hKS hxK, Or.inl hxy⟩
  have hbas : M.IsBasis ((K ∩ P : Finset α) : Set α) (P : Set α) := by
    rw [Finset.coe_inter]
    exact hK.isBasis_of_subset_domSet hSdom hPS hdown
  have hIP_ind : M.Indep ((I ∩ P : Finset α) : Set α) :=
    hI.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hIP_sub : ((I ∩ P : Finset α) : Set α) ⊆ (P : Set α) :=
    Finset.coe_subset.mpr Finset.inter_subset_right
  have henc : ((I ∩ P : Finset α) : Set α).encard ≤ ((K ∩ P : Finset α) : Set α).encard :=
    (hIP_ind.encard_le_eRk_of_subset hIP_sub).trans_eq hbas.eRk_eq_encard
  rw [encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard, Nat.cast_le] at henc
  have hIP_eq : I ∩ P = I.filter (fun x ↦ lt x b ∨ x = b) := by
    ext x
    simp only [P, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hxI, _, hxb⟩ ↦ ⟨hxI, hxb⟩, fun ⟨hxI, hxb⟩ ↦ ⟨hxI, hIS hxI, hxb⟩⟩
  have hKP_eq : K ∩ P = K.filter (fun x ↦ lt x b ∨ x = b) := by
    ext x
    simp only [P, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hxK, _, hxb⟩ ↦ ⟨hxK, hxb⟩, fun ⟨hxK, hxb⟩ ↦ ⟨hxK, hKS hxK, hxb⟩⟩
  rwa [hIP_eq, hKP_eq] at henc

/-- Summation by parts on a `LinearOrder` finset `S` by peeling off `S.max'`: if `I, K ⊆ S` satisfy
`(I.filter (· ≤ b)).card ≤ (K.filter (· ≤ b)).card` for all `b ∈ S`, and `w` is nonnegative and
antitone on `S`, then `∑ e ∈ I, w e ≤ ∑ e ∈ K, w e`. -/
private lemma sum_le_sum_of_forall_Iic_card_le {β R : Type*} [LinearOrder β]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] :
    ∀ (n : ℕ) (S K I : Finset β) (w : β → R),
      S.card = n → K ⊆ S → I ⊆ S →
      (∀ e ∈ S, 0 ≤ w e) →
      (∀ x ∈ S, ∀ y ∈ S, x < y → w y ≤ w x) →
      (∀ b ∈ S, (I.filter (· ≤ b)).card ≤ (K.filter (· ≤ b)).card) →
      ∑ e ∈ I, w e ≤ ∑ e ∈ K, w e := by
  intro n
  induction n with
  | zero =>
    intro S K I w hcard hKS hIS _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [Finset.subset_empty.mp hIS, Finset.subset_empty.mp hKS]
  | succ k ih =>
    intro S K I w hcard hKS hIS hw_nonneg hw_anti hpref
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : β := S.max' hne
    have hmS : m ∈ S := S.max'_mem hne
    let S' : Finset β := S.erase m
    let K' : Finset β := K.erase m
    let I' : Finset β := I.erase m
    let w' : β → R := fun x ↦ w x - w m
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      omega
    have hKS' : K' ⊆ S' := Finset.erase_subset_erase m hKS
    have hIS' : I' ⊆ S' := Finset.erase_subset_erase m hIS
    have hw'_nonneg : ∀ e ∈ S', 0 ≤ w' e := by
      intro e he
      have hem : e < m := S.lt_max'_of_mem_erase_max' hne he
      exact sub_nonneg.mpr (hw_anti e (Finset.mem_of_mem_erase he) m hmS hem)
    have hw'_anti : ∀ x ∈ S', ∀ y ∈ S', x < y → w' y ≤ w' x := by
      intro x hx y hy hxy
      exact sub_le_sub_right
        (hw_anti x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy) (w m)
    have hpref' : ∀ b ∈ S', (I'.filter (· ≤ b)).card ≤ (K'.filter (· ≤ b)).card := by
      intro b hb
      have hbm : b < m := S.lt_max'_of_mem_erase_max' hne hb
      have hI_eq : I'.filter (· ≤ b) = I.filter (· ≤ b) := by
        ext x
        simp only [I', Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxI⟩, hxb⟩ ↦ ⟨hxI, hxb⟩,
          fun ⟨hxI, hxb⟩ ↦ ⟨⟨(lt_of_le_of_lt hxb hbm).ne, hxI⟩, hxb⟩⟩
      have hK_eq : K'.filter (· ≤ b) = K.filter (· ≤ b) := by
        ext x
        simp only [K', Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxK⟩, hxb⟩ ↦ ⟨hxK, hxb⟩,
          fun ⟨hxK, hxb⟩ ↦ ⟨⟨(lt_of_le_of_lt hxb hbm).ne, hxK⟩, hxb⟩⟩
      rw [hI_eq, hK_eq]
      exact hpref b (Finset.mem_of_mem_erase hb)
    have hsum' := ih S' K' I' w' hcard' hKS' hIS' hw'_nonneg hw'_anti hpref'
    have hcard_IK : I.card ≤ K.card := by
      have hm_pref := hpref m hmS
      have hI_all : I.filter (· ≤ m) = I :=
        Finset.filter_true_of_mem fun x hx ↦ S.le_max' x (hIS hx)
      have hK_all : K.filter (· ≤ m) = K :=
        Finset.filter_true_of_mem fun x hx ↦ S.le_max' x (hKS hx)
      rwa [hI_all, hK_all] at hm_pref
    have hdecomp : ∀ X : Finset β,
        ∑ e ∈ X, w e = ∑ e ∈ X.erase m, w' e + X.card • w m := by
      intro X
      have herase_zero : ∑ e ∈ X.erase m, w' e = ∑ e ∈ X, w' e := by
        by_cases hmX : m ∈ X
        · rw [← Finset.add_sum_erase X w' hmX]
          simp [w']
        · rw [Finset.erase_eq_of_notMem hmX]
      rw [herase_zero]
      simp only [w', Finset.sum_sub_distrib, Finset.sum_const, sub_add_cancel]
    rw [hdecomp I, hdecomp K]
    exact add_le_add hsum' (nsmul_le_nsmul_left (hw_nonneg m hmS) hcard_IK)

/-- **Greedy Weight-Optimality of Dominating Independent Sets**: if `K ⊆ S` and `I ⊆ S` are
independent in `M`, `(S : Set α) ⊆ M.domSet lt (K : Set α)` for a strict total order `lt`, and
`w : α → R` is nonnegative on `S` and nonincreasing along `lt` on `S`, then
`∑ e ∈ I, w e ≤ ∑ e ∈ K, w e`. -/
theorem Indep.sum_le_sum_of_subset_domSet {lt : α → α → Prop}
    [IsStrictTotalOrder α lt] {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {M : Matroid α} {S K I : Finset α} {w : α → R}
    (hKS : K ⊆ S) (hIS : I ⊆ S) (hK : M.Indep (K : Set α)) (hI : M.Indep (I : Set α))
    (hSdom : (S : Set α) ⊆ M.domSet lt (K : Set α))
    (hw_nonneg : ∀ e ∈ S, 0 ≤ w e)
    (hw_anti : ∀ x ∈ S, ∀ y ∈ S, lt x y → w y ≤ w x) :
    ∑ e ∈ I, w e ≤ ∑ e ∈ K, w e := by
  classical
  let L : LinearOrder α := linearOrderOfSTO lt
  refine @sum_le_sum_of_forall_Iic_card_le α R L _ _ _ S.card S K I w rfl hKS hIS hw_nonneg
    (fun x hx y hy hxy ↦ hw_anti x hx y hy hxy) (fun b _ ↦ ?_)
  have hcard := hK.card_filter_le_of_subset_domSet hKS hIS hI hSdom b
  have hIf : @Finset.filter α (fun x ↦ @LE.le α L.toLE x b) (fun a ↦ L.toDecidableLE a b) I =
      I.filter (fun x ↦ lt x b ∨ x = b) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ (or_comm : x = b ∨ lt x b ↔ lt x b ∨ x = b)
  have hKf : @Finset.filter α (fun x ↦ @LE.le α L.toLE x b) (fun a ↦ L.toDecidableLE a b) K =
      K.filter (fun x ↦ lt x b ∨ x = b) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ (or_comm : x = b ∨ lt x b ↔ lt x b ∨ x = b)
  rwa [hIf, hKf]

end GreedyOptimality

/-! ### 4. Examples and Three-Matroid Counterexample -/

section Witnesses

/-- Rank-`2` matroid on `Fin 3` in which a two-element pair `{a, b}` (`a ≠ b`) is the unique
circuit (equivalently, `I` is independent iff `¬ ({a, b} ⊆ I)`). -/
private def pairCircuitMatroid (a b : Fin 3) : Matroid (Fin 3) :=
  (IndepMatroid.ofFinite finite_univ (fun I ↦ ¬ ({a, b} ⊆ I) ∨ a = b)
    (Or.inl fun hsub ↦ notMem_empty a (hsub (mem_insert a {b})))
    (fun _ _ hJ hIJ ↦ hJ.imp_left fun hn hsub ↦ hn (hsub.trans hIJ))
    (fun {I J} hI hJ hcard ↦ by
      have hJI_ne : (J \ I).Nonempty := by
        by_contra h_emp
        have hsub_JI : J ⊆ I := fun z hzJ ↦
          by_contra fun hzI ↦ h_emp ⟨z, hzJ, hzI⟩
        exact hcard.not_ge (ncard_le_ncard hsub_JI I.toFinite)
      rcases eq_or_ne a b with rfl | hab
      · obtain ⟨e, heJ, heI⟩ := hJI_ne
        exact ⟨e, heJ, heI, Or.inr rfl⟩
      · have hI' : ¬ ({a, b} ⊆ I) := hI.resolve_right hab
        have hJ' : ¬ ({a, b} ⊆ J) := hJ.resolve_right hab
        by_contra! hall
        have hJI_sub : J \ I ⊆ {a, b} := by
          intro e ⟨heJ, heI⟩
          by_contra he_ab
          have hsub := (hall e heJ heI).1
          have ha : a ∈ I := (hsub (mem_insert a {b})).resolve_left
            (fun hae ↦ he_ab (hae ▸ mem_insert a {b}))
          have hb : b ∈ I := (hsub (mem_insert_of_mem a (mem_singleton b))).resolve_left
            (fun hbe ↦ he_ab (hbe ▸ mem_insert_of_mem a (mem_singleton b)))
          exact hI' (insert_subset ha (singleton_subset_iff.mpr hb))
        obtain ⟨x, hxJI⟩ := hJI_ne
        let y : Fin 3 := if x = a then b else a
        have hpair_eq : ({x, y} : Set (Fin 3)) = {a, b} := by
          rcases mem_insert_iff.mp (hJI_sub hxJI) with rfl | hxb
          · simp [y]
          · obtain rfl : x = b := mem_singleton_iff.mp hxb
            have hy : y = a := ite_eq_right_iff.mpr fun hba ↦ (hab hba.symm).elim
            rw [hy, pair_comm]
        have hyJ : y ∉ J := fun hy ↦
          hJ' (hpair_eq ▸ insert_subset hxJI.1 (singleton_subset_iff.mpr hy))
        have hJI_eq : J \ I ⊆ {x} := by
          intro z hz
          have hzab : z ∈ ({x, y} : Set (Fin 3)) := hpair_eq.symm ▸ hJI_sub hz
          exact mem_singleton_iff.mpr ((mem_insert_iff.mp hzab).resolve_right
            (fun hzy ↦ hyJ (hzy ▸ hz.1)))
        have hyI : y ∈ I := by
          by_contra hyI_not
          have hsub := (hall x hxJI.1 hxJI.2).1
          have hy_ins : y ∈ insert x I := hsub (hpair_eq ▸ mem_insert_of_mem x (mem_singleton y))
          rcases mem_insert_iff.mp hy_ins with hyx | hyI'
          · exact hyJ (hyx ▸ hxJI.1)
          · exact hyI_not hyI'
        have hJ_sub : J ⊆ insert x (I \ {y}) := by
          intro z hzJ
          by_cases hzI : z ∈ I
          · exact mem_insert_of_mem x ⟨hzI, fun hzy ↦ hyJ (hzy ▸ hzJ)⟩
          · exact mem_insert_iff.mpr (Or.inl (mem_singleton_iff.mp (hJI_eq ⟨hzJ, hzI⟩)))
        have hle1 : J.ncard ≤ (insert x (I \ {y})).ncard :=
          ncard_le_ncard hJ_sub (insert x (I \ {y})).toFinite
        have hle2 : (insert x (I \ {y})).ncard ≤ (I \ {y}).ncard + 1 := ncard_insert_le x (I \ {y})
        have heq3 : (I \ {y}).ncard + 1 = I.ncard := ncard_sdiff_singleton_add_one hyI I.toFinite
        omega)
    (fun _ _ ↦ subset_univ _)).matroid

private lemma pairCircuitMatroid_indep_iff {a b : Fin 3} (hab : a ≠ b) {I : Set (Fin 3)} :
    (pairCircuitMatroid a b).Indep I ↔ ¬ ({a, b} ⊆ I) := by
  change (¬ ({a, b} ⊆ I) ∨ a = b) ↔ ¬ ({a, b} ⊆ I)
  exact or_iff_left hab

private lemma fin3_eq_zero_or_one_or_two (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  omega

/-- Concrete example on `Fin 3`: there exist two finite matroids `M₁, M₂` on `Fin 3`, two
distinct strict total orders `lt₁ ≠ lt₂` on `Fin 3`, and a nonempty subset `K ⊆ univ` satisfying
`IsMatroidKernelOn M₁ M₂ lt₁ lt₂ univ K`. -/
theorem exists_isMatroidKernelOn_fin_three_lt_ne :
    ∃ (M₁ M₂ : Matroid (Fin 3)) (lt₁ lt₂ : Fin 3 → Fin 3 → Prop)
      (_ : IsStrictTotalOrder (Fin 3) lt₁) (_ : IsStrictTotalOrder (Fin 3) lt₂)
      (K : Set (Fin 3)),
      lt₁ ≠ lt₂ ∧ K.Nonempty ∧ IsMatroidKernelOn M₁ M₂ lt₁ lt₂ univ K := by
  let M₁ : Matroid (Fin 3) := pairCircuitMatroid 0 1
  let p₂ : Fin 3 → ℕ | 0 => 2 | 1 => 1 | 2 => 0
  have hp₂ : Injective p₂ := by decide
  let lt₁ : Fin 3 → Fin 3 → Prop := (· < ·)
  let lt₂ : Fin 3 → Fin 3 → Prop := InvImage (· < ·) p₂
  have hsto₁ : IsStrictTotalOrder (Fin 3) lt₁ := inferInstance
  have hsto₂ : IsStrictTotalOrder (Fin 3) lt₂ := InvImage.isStrictTotalOrder hp₂
  let M₂ : Matroid (Fin 3) := pairCircuitMatroid 1 2
  have hlt_ne : lt₁ ≠ lt₂ := by
    intro h
    have h01 : lt₁ 0 1 := by decide
    rw [h] at h01
    change p₂ 0 < p₂ 1 at h01
    exact absurd h01 (by decide)
  obtain ⟨K, hK⟩ := @exists_isMatroidKernelOn_finite (Fin 3) M₁ M₂ lt₁ lt₂ hsto₁ hsto₂
    univ finite_univ Subset.rfl Subset.rfl
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : (0 : Fin 3) ∈ M₁.domSet lt₁ ∅ ∪ M₂.domSet lt₂ ∅ :=
      hK.subset_domSet_union (mem_univ 0)
    rw [domSet_empty, domSet_empty] at h0
    have h0_ind₁ : M₁.Indep ({0} : Set (Fin 3)) := by
      rw [pairCircuitMatroid_indep_iff (by decide)]
      intro hsub
      have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hsub (mem_insert_of_mem 0 (mem_singleton 1))
      exact absurd (mem_singleton_iff.mp h1) (by decide)
    have h0_ind₂ : M₂.Indep ({0} : Set (Fin 3)) := by
      rw [pairCircuitMatroid_indep_iff (by decide)]
      intro hsub
      have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hsub (mem_insert 1 {2})
      exact absurd (mem_singleton_iff.mp h1) (by decide)
    rcases h0 with h0₁ | h0₂
    · exact (M₁.empty_indep.notMem_closure_iff_of_notMem (notMem_empty 0) (mem_univ 0)).mpr
        (by simpa using h0_ind₁) h0₁
    · exact (M₂.empty_indep.notMem_closure_iff_of_notMem (notMem_empty 0) (mem_univ 0)).mpr
        (by simpa using h0_ind₂) h0₂
  exact ⟨M₁, M₂, lt₁, lt₂, hsto₁, hsto₂, K, hlt_ne, hKne, hK⟩

/-- Example of a common independent subset that is not a matroid kernel: on any nontrivial
carrier `α` with a strict relation `lt`, for two free matroids on a singleton ground set `E`,
the empty set `∅` is common independent yet fails `IsMatroidKernelOn` since `domSet _ ∅ = ∅`. -/
theorem exists_not_isMatroidKernelOn {α : Type*} [Nontrivial α] (lt : α → α → Prop) :
    ∃ (M₁ M₂ : Matroid α) (U K : Set α),
      U.Nonempty ∧ U ⊆ M₁.E ∧ U ⊆ M₂.E ∧ K ⊆ U ∧ M₁.Indep K ∧ M₂.Indep K ∧
        ¬ IsMatroidKernelOn M₁ M₂ lt lt U K := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {a}
  refine ⟨M, M, {a}, ∅, singleton_nonempty a, Subset.rfl, Subset.rfl, empty_subset _,
    M.empty_indep, M.empty_indep, fun hK ↦ ?_⟩
  have ha : a ∈ M.domSet lt ∅ ∪ M.domSet lt ∅ := hK.subset_domSet_union (mem_singleton a)
  rw [union_self, domSet_empty] at ha
  have ha_ind : M.Indep ({a} : Set α) := by simp [M]
  exact (M.empty_indep.notMem_closure_iff_of_notMem (notMem_empty a) (mem_singleton a)).mpr
    (by simpa using ha_ind) ha

/-- **Three-Matroid Kernel Failure**: Fleiner's matroid kernel theorem does not extend from `2`
ordered matroids to `3` ordered matroids. Specifically, on `Fin 3`, there exist three finite
matroids `M₁, M₂, M₃` with common ground set `univ` and three strict total orders `lt₁, lt₂, lt₃`
such that *no* common independent set `K` satisfies
`univ ⊆ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K ∪ M₃.domSet lt₃ K`. -/
theorem exists_three_matroids_no_common_indep_domSet_cover :
    ∃ (M₁ M₂ M₃ : Matroid (Fin 3)) (lt₁ lt₂ lt₃ : Fin 3 → Fin 3 → Prop),
      IsStrictTotalOrder (Fin 3) lt₁ ∧
      IsStrictTotalOrder (Fin 3) lt₂ ∧
      IsStrictTotalOrder (Fin 3) lt₃ ∧
      M₁.E = univ ∧ M₂.E = univ ∧ M₃.E = univ ∧
      ¬ ∃ K : Set (Fin 3),
        M₁.Indep K ∧ M₂.Indep K ∧ M₃.Indep K ∧
          univ ⊆ M₁.domSet lt₁ K ∪ M₂.domSet lt₂ K ∪ M₃.domSet lt₃ K := by
  let M₁ : Matroid (Fin 3) := pairCircuitMatroid 0 1
  let M₂ : Matroid (Fin 3) := pairCircuitMatroid 1 2
  let M₃ : Matroid (Fin 3) := pairCircuitMatroid 2 0
  let p₁ : Fin 3 → ℕ | 0 => 1 | 1 => 0 | 2 => 2
  let p₂ : Fin 3 → ℕ | 0 => 2 | 1 => 1 | 2 => 0
  let p₃ : Fin 3 → ℕ | 0 => 0 | 1 => 2 | 2 => 1
  have hp₁ : Injective p₁ := by decide
  have hp₂ : Injective p₂ := by decide
  have hp₃ : Injective p₃ := by decide
  let lt₁ : Fin 3 → Fin 3 → Prop := InvImage (· < ·) p₁
  let lt₂ : Fin 3 → Fin 3 → Prop := InvImage (· < ·) p₂
  let lt₃ : Fin 3 → Fin 3 → Prop := InvImage (· < ·) p₃
  have hsto₁ : IsStrictTotalOrder (Fin 3) lt₁ := InvImage.isStrictTotalOrder hp₁
  have hsto₂ : IsStrictTotalOrder (Fin 3) lt₂ := InvImage.isStrictTotalOrder hp₂
  have hsto₃ : IsStrictTotalOrder (Fin 3) lt₃ := InvImage.isStrictTotalOrder hp₃
  refine ⟨M₁, M₂, M₃, lt₁, lt₂, lt₃, hsto₁, hsto₂, hsto₃, rfl, rfl, rfl, ?_⟩
  rintro ⟨K, hI₁, hI₂, hI₃, hcov⟩
  rw [pairCircuitMatroid_indep_iff (by decide)] at hI₁
  rw [pairCircuitMatroid_indep_iff (by decide)] at hI₂
  rw [pairCircuitMatroid_indep_iff (by decide)] at hI₃
  have hnot_cl : ∀ (M : Matroid (Fin 3)) (I J : Set (Fin 3)) (e : Fin 3),
      M.E = univ → J ⊆ I → e ∉ I → M.Indep (insert e I) → e ∉ M.closure J := by
    intro M I J e hME hJI heI hins hecl
    have hI : M.Indep I := hins.subset (subset_insert e I)
    have heclI : e ∈ M.closure I := M.closure_mono hJI hecl
    exact (hI.notMem_closure_iff_of_notMem heI (hME ▸ mem_univ e)).mpr hins heclI
  by_cases h0 : (0 : Fin 3) ∈ K
  · have h1not : (1 : Fin 3) ∉ K :=
      fun h1 ↦ hI₁ (insert_subset h0 (singleton_subset_iff.mpr h1))
    have h2not : (2 : Fin 3) ∉ K :=
      fun h2 ↦ hI₃ (insert_subset h2 (singleton_subset_iff.mpr h0))
    have hK_sub : K ⊆ {0} := fun x hx ↦ by
      rcases fin3_eq_zero_or_one_or_two x with rfl | rfl | rfl
      · exact mem_singleton 0
      · exact (h1not hx).elim
      · exact (h2not hx).elim
    have h1_mem := hcov (mem_univ (1 : Fin 3))
    rcases h1_mem with (h1_d1 | h1_d2) | h1_d3
    · rcases h1_d1.2 with h1K | h1cl
      · exact h1not h1K
      · have hemp : {c ∈ K | lt₁ c 1} = ∅ := by
          ext c; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hcK hc1
          have hc0 : c = 0 := mem_singleton_iff.mp (hK_sub hcK)
          subst hc0
          change p₁ 0 < p₁ 1 at hc1
          exact absurd hc1 (by decide)
        rw [hemp] at h1cl
        refine hnot_cl M₁ ∅ ∅ 1 rfl Subset.rfl (notMem_empty 1) ?_ h1cl
        rw [pairCircuitMatroid_indep_iff (by decide)]
        intro hsub
        have h0_in : (0 : Fin 3) ∈ insert (1 : Fin 3) ∅ := hsub (mem_insert 0 {1})
        exact absurd h0_in (by decide)
    · rcases h1_d2.2 with h1K | h1cl
      · exact h1not h1K
      · refine hnot_cl M₂ {0} {c ∈ K | lt₂ c 1} 1 rfl (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h1cl
        rw [pairCircuitMatroid_indep_iff (by decide)]
        intro hsub
        have h2_in : (2 : Fin 3) ∈ ({1, 0} : Set (Fin 3)) :=
          hsub (mem_insert_of_mem 1 (mem_singleton 2))
        exact absurd h2_in (by decide)
    · rcases h1_d3.2 with h1K | h1cl
      · exact h1not h1K
      · refine hnot_cl M₃ {0} {c ∈ K | lt₃ c 1} 1 rfl (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h1cl
        rw [pairCircuitMatroid_indep_iff (by decide)]
        intro hsub
        have h2_in : (2 : Fin 3) ∈ ({1, 0} : Set (Fin 3)) := hsub (mem_insert 2 {0})
        exact absurd h2_in (by decide)
  · by_cases h1 : (1 : Fin 3) ∈ K
    · have h2not : (2 : Fin 3) ∉ K :=
        fun h2 ↦ hI₂ (insert_subset h1 (singleton_subset_iff.mpr h2))
      have hK_sub : K ⊆ {1} := fun x hx ↦ by
        rcases fin3_eq_zero_or_one_or_two x with rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact mem_singleton 1
        · exact (h2not hx).elim
      have h2_mem := hcov (mem_univ (2 : Fin 3))
      rcases h2_mem with (h2_d1 | h2_d2) | h2_d3
      · rcases h2_d1.2 with h2K | h2cl
        · exact h2not h2K
        · refine hnot_cl M₁ {1} {c ∈ K | lt₁ c 2} 2 rfl
            (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h2cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h0_in : (0 : Fin 3) ∈ ({2, 1} : Set (Fin 3)) := hsub (mem_insert 0 {1})
          exact absurd h0_in (by decide)
      · rcases h2_d2.2 with h2K | h2cl
        · exact h2not h2K
        · have hemp : {c ∈ K | lt₂ c 2} = ∅ := by
            ext c; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hcK hc2
            have hc1 : c = 1 := mem_singleton_iff.mp (hK_sub hcK)
            subst hc1
            change p₂ 1 < p₂ 2 at hc2
            exact absurd hc2 (by decide)
          rw [hemp] at h2cl
          refine hnot_cl M₂ ∅ ∅ 2 rfl Subset.rfl (notMem_empty 2) ?_ h2cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h1_in : (1 : Fin 3) ∈ insert (2 : Fin 3) ∅ := hsub (mem_insert 1 {2})
          exact absurd h1_in (by decide)
      · rcases h2_d3.2 with h2K | h2cl
        · exact h2not h2K
        · refine hnot_cl M₃ {1} {c ∈ K | lt₃ c 2} 2 rfl
            (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h2cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h0_in : (0 : Fin 3) ∈ ({2, 1} : Set (Fin 3)) :=
            hsub (mem_insert_of_mem 2 (mem_singleton 0))
          exact absurd h0_in (by decide)
    · have hK_sub : K ⊆ {2} := fun x hx ↦ by
        rcases fin3_eq_zero_or_one_or_two x with rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact (h1 hx).elim
        · exact mem_singleton 2
      have h0_mem := hcov (mem_univ (0 : Fin 3))
      rcases h0_mem with (h0_d1 | h0_d2) | h0_d3
      · rcases h0_d1.2 with h0K | h0cl
        · exact h0 h0K
        · refine hnot_cl M₁ {2} {c ∈ K | lt₁ c 0} 0 rfl
            (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h0cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h1_in : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
            hsub (mem_insert_of_mem 0 (mem_singleton 1))
          exact absurd h1_in (by decide)
      · rcases h0_d2.2 with h0K | h0cl
        · exact h0 h0K
        · refine hnot_cl M₂ {2} {c ∈ K | lt₂ c 0} 0 rfl
            (fun _ hc ↦ hK_sub hc.1) (by decide) ?_ h0cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h1_in : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hsub (mem_insert 1 {2})
          exact absurd h1_in (by decide)
      · rcases h0_d3.2 with h0K | h0cl
        · exact h0 h0K
        · have hemp : {c ∈ K | lt₃ c 0} = ∅ := by
            ext c; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hcK hc0
            have hc2 : c = 2 := mem_singleton_iff.mp (hK_sub hcK)
            subst hc2
            change p₃ 2 < p₃ 0 at hc0
            exact absurd hc0 (by decide)
          rw [hemp] at h0cl
          refine hnot_cl M₃ ∅ ∅ 0 rfl Subset.rfl (notMem_empty 0) ?_ h0cl
          rw [pairCircuitMatroid_indep_iff (by decide)]
          intro hsub
          have h2_in : (2 : Fin 3) ∈ insert (0 : Fin 3) ∅ := hsub (mem_insert 2 {0})
          exact absurd h2_in (by decide)

end Witnesses

end Matroid

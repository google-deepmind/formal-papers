module

public import PaperLib.Combinatorics.CentralSet.JSetPartition
public import PaperLib.Topology.Algebra.UltrafilterAction

import PaperLib.Combinatorics.CentralSet.CommutativeCSet

/-!
# The Dual J-Filter and the Closed Two-Sided Ideal J(S)

This module constructs the dual $J$-filter $\mathcal{K}_J(S)$ and studies the $J$-ultrafilter
subspace $J(S) \subseteq \beta S$ for arbitrary semigroups, building on
`PaperLib.Combinatorics.CentralSet.JSetPartition` and
`PaperLib.Topology.Algebra.UltrafilterAction`:

1. **The dual $J$-filter (`Semigroup.jSetComplementFilter`)**:
   $\mathcal{K}_J(S) = \{ A \subseteq S : A^c \text{ is not a } J \text{ set} \}$ is a proper
   (`NeBot`) filter on any nonempty semigroup $S$ whose coideal equals $\{ A : \mathrm{IsJSet}\, A
   \}$.
2. **The $J$-ultrafilter subspace (`Semigroup.jSetUltrafilters`)**:
   $J(S) = \{ p \in \beta S : \forall A \in p,\; \mathrm{IsJSet}\, A \}$ coincides with
   `Ultrafilter.filterClosed (jSetComplementFilter S)`, is nonempty, closed, and compact in
   `Ultrafilter S`, satisfies $A \in \mathrm{IsJSet} \iff \exists p \in J(S),\; A \in p$, and
   admits coideal extension for intersection-closed families of $J$ sets.
3. **Two-sided ideal and compact subsemigroup structure of $J(S)$**: closure under left and right
   Stone--Čech multiplication, `IsTwoSidedIdeal`, `IsNonemptyIdeal`,
   `Ultrafilter.IsCompactSubsemigroup`,
   inclusion of `smallestIdeal (Ultrafilter S)` and its closure in $J(S)$, and existence of
   idempotents in $J(S)$.
4. **Concrete `[Nontrivial]` witnesses**: on `(ℕ, *)`, `pure 0 ∈ jSetUltrafilters ℕ` while
   `pure 1 ∉ jSetUltrafilters ℕ`; on `Multiplicative ℕ+` (and additively on `ℕ+`),
   `jSetUltrafilters (Multiplicative ℕ+)` is nonempty and contains an idempotent inducing a
   non-principal additive idempotent ultrafilter on `ℕ+`.

## Main declarations

- `Semigroup.jSetComplementFilter`, `Semigroup.jSetComplementFilter_def`,
  `Semigroup.mem_jSetComplementFilter_iff`, `Semigroup.jSetComplementFilter_neBot`,
  `Semigroup.coideal_jSetComplementFilter`, `Semigroup.mem_coideal_jSetComplementFilter_iff`:
  the dual $J$-filter $\mathcal{K}_J(S)$ and its coideal.
- `Semigroup.jSetUltrafilters`, `Semigroup.jSetUltrafilters_def`,
  `Semigroup.mem_jSetUltrafilters_iff`, `Semigroup.jSetUltrafilters_eq_filterClosed`,
  `Semigroup.isClosed_jSetUltrafilters`, `Semigroup.isCompact_jSetUltrafilters`,
  `Semigroup.jSetUltrafilters_nonempty`, `Semigroup.isJSet_iff_exists_mem_jSetUltrafilters`,
  `Semigroup.exists_mem_jSetUltrafilters_of_inter_closed`: the $J$-ultrafilter subspace $J(S)$.
- `Semigroup.mul_mem_jSetUltrafilters_right`, `Semigroup.mul_mem_jSetUltrafilters_left`,
  `Semigroup.isTwoSidedIdeal_jSetUltrafilters`, `Semigroup.isNonemptyIdeal_jSetUltrafilters`,
  `Semigroup.isCompactSubsemigroup_jSetUltrafilters`,
  `Semigroup.smallestIdeal_subset_jSetUltrafilters`,
  `Semigroup.closure_smallestIdeal_subset_jSetUltrafilters`,
  `Semigroup.exists_isIdempotentElem_mem_jSetUltrafilters`: ideal, compact subsemigroup, and
  idempotent structure of $J(S)$.
- `Semigroup.pure_zero_mem_jSetUltrafilters_nat`,
  `Semigroup.pure_one_notMem_jSetUltrafilters_nat`,
  `Semigroup.jSetUltrafilters_multiplicative_pnat_nonempty`,
  `Semigroup.exists_isIdempotentElem_mem_jSetUltrafilters_multiplicative_pnat`,
  `AddSemigroup.exists_isIdempotent_add_jSet_pnat`: concrete `[Nontrivial]` witnesses.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

namespace Semigroup

/-! ### 1. The Dual J-Filter and the J-Ultrafilter Subspace J(S) -/

section FilterAndSpace

/-- The *dual $J$-filter* $\mathcal{K}_J(S) = \{ A \subseteq S : A^c \text{ is not a } J
\text{ set} \}$ on a nonempty semigroup $S$. -/
def jSetComplementFilter (S : Type*) [Semigroup S] [Nonempty S] : Filter S where
  sets := { A : Set S | ¬ IsJSet Aᶜ }
  univ_sets := by
    change ¬ IsJSet (Set.univ : Set S)ᶜ
    rw [Set.compl_univ]
    exact not_isJSet_empty
  sets_of_superset hx hxy := fun h ↦ hx (h.mono (Set.compl_subset_compl.mpr hxy))
  inter_sets hx hy := by
    change ¬ IsJSet (_ ∩ _)ᶜ
    rw [Set.compl_inter]
    intro h
    exact h.mem_or_mem_of_union.elim hx hy

/-- Definitional unfolding of `Semigroup.jSetComplementFilter`. -/
theorem jSetComplementFilter_def (S : Type*) [Semigroup S] [Nonempty S] :
    (jSetComplementFilter S).sets = { A : Set S | ¬ IsJSet Aᶜ } := by rfl

/-- Membership in `Semigroup.jSetComplementFilter S`. -/
@[simp, grind =]
theorem mem_jSetComplementFilter_iff {S : Type*} [Semigroup S] [Nonempty S] {A : Set S} :
    A ∈ jSetComplementFilter S ↔ ¬ IsJSet Aᶜ := by rfl

/-- For every nonempty semigroup $S$, `Semigroup.jSetComplementFilter S` is a proper (`NeBot`)
filter. -/
instance jSetComplementFilter_neBot (S : Type*) [Semigroup S] [Nonempty S] :
    (jSetComplementFilter S).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, mem_jSetComplementFilter_iff,
    Set.compl_empty, not_not]
  exact isJSet_univ

/-- The coideal of `Semigroup.jSetComplementFilter S` equals the family of all $J$ sets in $S$. -/
theorem coideal_jSetComplementFilter (S : Type*) [Semigroup S] [Nonempty S] :
    Ultrafilter.coideal (jSetComplementFilter S) = { A : Set S | IsJSet A } := by
  ext A
  rw [Ultrafilter.mem_coideal_iff, mem_jSetComplementFilter_iff, compl_compl, not_not,
    Set.mem_ofPred_eq]

/-- A subset $A \subseteq S$ belongs to `Ultrafilter.coideal (jSetComplementFilter S)` if and
only if $A$ is a $J$ set. -/
@[grind =]
theorem mem_coideal_jSetComplementFilter_iff {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} : A ∈ Ultrafilter.coideal (jSetComplementFilter S) ↔ IsJSet A := by
  rw [Ultrafilter.mem_coideal_iff, mem_jSetComplementFilter_iff, compl_compl, not_not]

/-- The *$J$-ultrafilter subspace* $J(S) = \{ p \in \beta S : \forall A \in p,\, \mathrm{IsJSet}\,
A \}$ of `Ultrafilter S`. -/
def jSetUltrafilters (S : Type*) [Semigroup S] : Set (Ultrafilter S) :=
  { p : Ultrafilter S | ∀ A ∈ p, IsJSet A }

/-- Definitional unfolding of `Semigroup.jSetUltrafilters`. -/
theorem jSetUltrafilters_def (S : Type*) [Semigroup S] :
    jSetUltrafilters S = { p : Ultrafilter S | ∀ A ∈ p, IsJSet A } := by rfl

/-- Membership in `Semigroup.jSetUltrafilters S`. -/
@[simp, grind =]
theorem mem_jSetUltrafilters_iff {S : Type*} [Semigroup S] {p : Ultrafilter S} :
    p ∈ jSetUltrafilters S ↔ ∀ A ∈ p, IsJSet A := by rfl

/-- In any nonempty semigroup $S$, `Semigroup.jSetUltrafilters S` coincides with the filter closure
`Ultrafilter.filterClosed (jSetComplementFilter S)`. -/
theorem jSetUltrafilters_eq_filterClosed (S : Type*) [Semigroup S] [Nonempty S] :
    jSetUltrafilters S = Ultrafilter.filterClosed (jSetComplementFilter S) := by
  rw [Ultrafilter.filterClosed_eq_subset_coideal]
  ext p
  simp only [mem_jSetUltrafilters_iff, Set.mem_ofPred_eq, mem_coideal_jSetComplementFilter_iff]

/-- `Semigroup.jSetUltrafilters S` is closed in `Ultrafilter S`. -/
theorem isClosed_jSetUltrafilters {S : Type*} [Semigroup S] :
    IsClosed (jSetUltrafilters S) := by
  have heq : jSetUltrafilters S =
      ⋂ (A : Set S) (_ : ¬ IsJSet A), { p : Ultrafilter S | Aᶜ ∈ p } := by
    ext p
    simp only [mem_jSetUltrafilters_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Ultrafilter.compl_mem_iff_notMem]
    exact ⟨fun h A hnot hAp ↦ hnot (h A hAp), fun h A hAp ↦ by_contra fun hnot ↦ h A hnot hAp⟩
  rw [heq]
  exact isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic Aᶜ

/-- `Semigroup.jSetUltrafilters S` is compact in `Ultrafilter S`. -/
theorem isCompact_jSetUltrafilters {S : Type*} [Semigroup S] :
    IsCompact (jSetUltrafilters S) :=
  isClosed_jSetUltrafilters.isCompact

/-- In any nonempty semigroup $S$, `Semigroup.jSetUltrafilters S` is nonempty. -/
theorem jSetUltrafilters_nonempty {S : Type*} [Semigroup S] [Nonempty S] :
    (jSetUltrafilters S).Nonempty := by
  rw [jSetUltrafilters_eq_filterClosed, Ultrafilter.nonempty_filterClosed_iff]
  exact jSetComplementFilter_neBot S

/-- In any nonempty semigroup $S$, a subset $A \subseteq S$ is a $J$ set if and only if $A \in p$
for some $p \in J(S)$. -/
theorem isJSet_iff_exists_mem_jSetUltrafilters {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} : IsJSet A ↔ ∃ p ∈ jSetUltrafilters S, A ∈ p := by
  rw [jSetUltrafilters_eq_filterClosed, ← Ultrafilter.mem_coideal_iff_exists_mem_filterClosed,
    mem_coideal_jSetComplementFilter_iff]

/-- In any nonempty semigroup $S$, every family `ℬ` of $J$ sets closed under binary intersections
extends to an ultrafilter $p \in J(S)$. -/
theorem exists_mem_jSetUltrafilters_of_inter_closed {S : Type*} [Semigroup S] [Nonempty S]
    {ℬ : Set (Set S)} (hℬ : ∀ A ∈ ℬ, IsJSet A) (hinter : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ∩ B ∈ ℬ) :
    ∃ p ∈ jSetUltrafilters S, ℬ ⊆ p.sets := by
  obtain ⟨p, hp, hℬp, _⟩ := Ultrafilter.exists_mem_filterClosed_of_inter_closed
    (K := jSetComplementFilter S)
    (fun A hA ↦ mem_coideal_jSetComplementFilter_iff.mpr (hℬ A hA)) hinter
  exact ⟨p, (jSetUltrafilters_eq_filterClosed S).symm ▸ hp, hℬp⟩

end FilterAndSpace

/-! ### 2. Two-Sided Ideal and Compact Subsemigroup Structure of J(S) -/

section IdealStructure

open scoped PaperLib.UltrafilterSemigroup

variable {S : Type*} [Semigroup S]

/-- `Semigroup.jSetUltrafilters S` is closed under right multiplication in `Ultrafilter S`. -/
theorem mul_mem_jSetUltrafilters_right {p : Ultrafilter S} (hp : p ∈ jSetUltrafilters S)
    (q : Ultrafilter S) : p * q ∈ jSetUltrafilters S := by
  rw [mem_jSetUltrafilters_iff] at hp ⊢
  intro A hApq
  rw [Ultrafilter.mem_mul_iff_preimage] at hApq
  refine isJSet_iff.mpr fun F ↦ ?_
  obtain ⟨m, a, t, hF⟩ := (isJSet_iff.mp (hp _ hApq)) F
  let B : Set S := ⋂ f ∈ (F : Finset (ℕ+ → S)), (combinatorialWord m a t f * ·) ⁻¹' A
  have hBq : B ∈ q :=
    (Filter.biInter_mem (F : Finset (ℕ+ → S)).finite_toSet).mpr fun f hf ↦ hF f hf
  obtain ⟨s, hs⟩ := q.nonempty_of_mem hBq
  rw [Set.mem_iInter₂] at hs
  refine ⟨m, Function.update a (Fin.last (m : ℕ)) (a (Fin.last (m : ℕ)) * s), t, fun f hf ↦ ?_⟩
  rw [← combinatorialWord_mul]
  exact hs f hf

/-- `Semigroup.jSetUltrafilters S` is closed under left multiplication in `Ultrafilter S`. -/
theorem mul_mem_jSetUltrafilters_left (p : Ultrafilter S) {q : Ultrafilter S}
    (hq : q ∈ jSetUltrafilters S) : p * q ∈ jSetUltrafilters S := by
  rw [mem_jSetUltrafilters_iff] at hq ⊢
  intro A hApq
  rw [Ultrafilter.mem_mul_iff_preimage] at hApq
  obtain ⟨s, hs⟩ := p.nonempty_of_mem hApq
  exact (hq _ hs).of_mul_left_preimage

/-- `Semigroup.jSetUltrafilters S` is a two-sided ideal of `Ultrafilter S`. -/
theorem isTwoSidedIdeal_jSetUltrafilters : IsTwoSidedIdeal (jSetUltrafilters S) :=
  ⟨fun p _ hq ↦ mul_mem_jSetUltrafilters_left p hq,
   fun _ q hp ↦ mul_mem_jSetUltrafilters_right hp q⟩

/-- For any nonempty semigroup $S$, `Semigroup.jSetUltrafilters S` is an ideal
(`Semigroup.IsNonemptyIdeal`) of `Ultrafilter S`. -/
theorem isNonemptyIdeal_jSetUltrafilters [Nonempty S] :
    IsNonemptyIdeal (Ultrafilter S) (jSetUltrafilters S) :=
  isNonemptyIdeal_iff.mpr ⟨jSetUltrafilters_nonempty, isTwoSidedIdeal_jSetUltrafilters⟩

/-- For any nonempty semigroup $S$, `Semigroup.jSetUltrafilters S` is a compact subsemigroup of
`Ultrafilter S`. -/
theorem isCompactSubsemigroup_jSetUltrafilters [Nonempty S] :
    Ultrafilter.IsCompactSubsemigroup (jSetUltrafilters S) :=
  Ultrafilter.isCompactSubsemigroup_iff.mpr ⟨jSetUltrafilters_nonempty, isCompact_jSetUltrafilters,
    fun _ hp _ _ ↦ mul_mem_jSetUltrafilters_right hp _⟩

/-- The smallest ideal `Semigroup.smallestIdeal (Ultrafilter S)` is contained in
`Semigroup.jSetUltrafilters S`. -/
theorem smallestIdeal_subset_jSetUltrafilters :
    smallestIdeal (Ultrafilter S) ⊆ jSetUltrafilters S := by
  by_cases hne : Nonempty S
  · exact smallestIdeal_subset_of_isNonemptyIdeal isNonemptyIdeal_jSetUltrafilters
  · intro p _
    exfalso
    obtain ⟨x, _⟩ := p.nonempty_of_mem Filter.univ_mem
    exact hne ⟨x⟩

/-- The topological closure `closure (Semigroup.smallestIdeal (Ultrafilter S))` is contained in
`Semigroup.jSetUltrafilters S`. -/
theorem closure_smallestIdeal_subset_jSetUltrafilters :
    closure (smallestIdeal (Ultrafilter S)) ⊆ jSetUltrafilters S :=
  closure_minimal smallestIdeal_subset_jSetUltrafilters isClosed_jSetUltrafilters

/-- For any nonempty semigroup $S$, `Semigroup.jSetUltrafilters S` contains an idempotent
ultrafilter. -/
theorem exists_isIdempotentElem_mem_jSetUltrafilters [Nonempty S] :
    ∃ p ∈ jSetUltrafilters S, IsIdempotentElem p :=
  isCompactSubsemigroup_jSetUltrafilters.exists_isIdempotentElem

end IdealStructure

end Semigroup

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

namespace Semigroup

/-- Positive `[Nontrivial]` witness: in `Ultrafilter ℕ` under multiplication,
`pure 0 ∈ jSetUltrafilters ℕ`. -/
theorem pure_zero_mem_jSetUltrafilters_nat : (pure 0 : Ultrafilter ℕ) ∈ jSetUltrafilters ℕ := by
  rw [mem_jSetUltrafilters_iff]
  intro A hA
  exact isCSet_singleton_zero_nat_mul.isJSet.mono
    (Set.singleton_subset_iff.mpr (Ultrafilter.mem_pure.mp hA))

/-- Negative `[Nontrivial]` witness: in `Ultrafilter ℕ` under multiplication, the idempotent
`pure 1` does not belong to `jSetUltrafilters ℕ` because `{1}` is not a $J$ set. -/
theorem pure_one_notMem_jSetUltrafilters_nat :
    (pure 1 : Ultrafilter ℕ) ∉ jSetUltrafilters ℕ := by
  intro h
  rw [mem_jSetUltrafilters_iff] at h
  exact not_isJSet_singleton_one_nat_mul (h {1} (Ultrafilter.mem_pure.mpr rfl))

/-- Positive `[Nontrivial]` witness: `jSetUltrafilters (Multiplicative ℕ+)` is nonempty. -/
theorem jSetUltrafilters_multiplicative_pnat_nonempty :
    (jSetUltrafilters (Multiplicative ℕ+)).Nonempty :=
  jSetUltrafilters_nonempty

/-- Positive `[Nontrivial]` witness: `jSetUltrafilters (Multiplicative ℕ+)` contains an
idempotent ultrafilter. -/
theorem exists_isIdempotentElem_mem_jSetUltrafilters_multiplicative_pnat :
    ∃ p ∈ jSetUltrafilters (Multiplicative ℕ+), IsIdempotentElem p :=
  exists_isIdempotentElem_mem_jSetUltrafilters

end Semigroup

namespace AddSemigroup

/-- `[Nontrivial]` additive witness: `Ultrafilter ℕ+` contains a non-principal additive
idempotent `p + p = p` whose members all preimage to combinatorial $J$ sets in
`Multiplicative ℕ+`. -/
theorem exists_isIdempotent_add_jSet_pnat :
    ∃ p : Ultrafilter ℕ+, p + p = p ∧ (∀ n : ℕ+, p ≠ pure n) ∧
      ∀ A ∈ p, Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative ℕ+)) := by
  obtain ⟨q, hqJ, hq_idem⟩ :=
    Semigroup.exists_isIdempotentElem_mem_jSetUltrafilters (S := Multiplicative ℕ+)
  let p : Ultrafilter ℕ+ := (Ultrafilter.multiplicativeHomeomorph ℕ+).symm q
  have hp_idem : p + p = p := by
    rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hq_idem.eq]
  refine ⟨p, hp_idem, fun n hpn ↦ ?_, fun A hAp ↦
    (Semigroup.mem_jSetUltrafilters_iff.mp hqJ) (Multiplicative.toAdd ⁻¹' A) hAp⟩
  have hadd : (pure n : Ultrafilter ℕ+) + pure n = pure n := by rwa [← hpn]
  rw [Ultrafilter.pure_add_pure] at hadd
  have hneq : n + n = n := Ultrafilter.pure_injective hadd
  have hval : (n : ℕ) + (n : ℕ) = (n : ℕ) :=
    (PNat.add_coe n n).symm.trans (congrArg PNat.val hneq)
  have hpos : 0 < (n : ℕ) := n.pos
  omega

end AddSemigroup

end Witnesses

end

module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.GroupTheory.Perm.Support.NoncommProd
import Mathlib.Tactic.FinCases

/-!
# Concrete Cycles, Prescribed-Cycle Stirling Enumeration, and Permutation Matchings

This module models the disjoint cycle decomposition of a finite permutation `π : Equiv.Perm α` as a
finite set `PaperLib.Equiv.Perm.concreteCycles π : Finset (ConcreteCycle α)` of *concrete cycles*,
recording each fixed point `x` (`π x = x`) as `ConcreteCycle.singleton x` alongside each nontrivial
cycle factor `ConcreteCycle.ofIsCycle c hc` (`c ∈ π.cycleFactorsFinset`).

Equipping each concrete cycle `b` with `b.toPerm` and nonempty `b.support` gives the unified
membership criterion `b ∈ concreteCycles π ↔ ∀ x ∈ b.support, π x = b.toPerm x`, the orbit-count
identity `#(concreteCycles π) = TauCeti.orbitCount π`, an exact support partition of `Finset.univ`,
and injectivity `concreteCycles π₁ = concreteCycles π₂ ↔ π₁ = π₂`. On the `k`-cycle shell
`PaperLib.Equiv.Perm.permsWithCycles α k`, we prove prescribed-cycle Stirling enumeration and
develop `PaperLib.Equiv.Perm.IsCycleIntersecting`, `PaperLib.Equiv.Perm.IsPermMatching`,
`PaperLib.Equiv.Perm.permMatchingNum`, and `PaperLib.Equiv.Perm.permMatchingExtremal` via injective
set-matching transfer.

## Main declarations

- `PaperLib.Equiv.Perm.ConcreteCycle`, `PaperLib.Equiv.Perm.ConcreteCycle.equivSum`,
  `PaperLib.Equiv.Perm.ConcreteCycle.toPerm`, `PaperLib.Equiv.Perm.ConcreteCycle.support`: concrete
  cycles on `α`, sum equivalence, associated permutation, and nonempty support dichotomy.
- `PaperLib.Equiv.Perm.concreteCycles`, `PaperLib.Equiv.Perm.mem_concreteCycles_iff`,
  `PaperLib.Equiv.Perm.card_concreteCycles`,
  `PaperLib.Equiv.Perm.pairwiseDisjoint_support_concreteCycles`,
  `PaperLib.Equiv.Perm.biUnion_support_concreteCycles`,
  `PaperLib.Equiv.Perm.concreteCycles_injective`: concrete cycle decomposition, orbit count, support
  partition, and injectivity.
- `PaperLib.Equiv.Perm.permsWithCycles`, `PaperLib.Equiv.Perm.card_permsWithCycles`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_eq_signedStirlingFirst`: fixed-cycle permutation shell
  and unsigned/signed Stirling cardinality.
- `PaperLib.Equiv.Perm.permsWithCycles_superset_eq_empty_of_not_pairwiseDisjoint`,
  `PaperLib.Equiv.Perm.permsWithCycles_superset_eq_empty_of_lt_card`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_superset_of_pairwiseDisjoint`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_mem`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_mem_pair_le`,
  `PaperLib.Equiv.Perm.card_permsWithCycles_two_mem_pair_le_one`: prescribed-cycle Stirling
  enumeration and single-cycle / pairwise codegree bounds.
- `PaperLib.Equiv.Perm.IsCycleIntersecting`, `PaperLib.Equiv.Perm.IsPermMatching`,
  `PaperLib.Equiv.Perm.permMatchingNum`, `PaperLib.Equiv.Perm.permMatchingExtremal`: cycle
  intersection, permutation matchings, matching number, and extremal function.

## References

- M. Bóna, *Combinatorics of Permutations*, CRC Press, 2022, DOI `10.1201/9780429274107`.
- R. Arratia, A. D. Barbour, and S. Tavaré, *Logarithmic Combinatorial Structures: A Probabilistic
  Approach*, EMS Monographs in Mathematics, EMS Press, 2003, DOI `10.4171/000`.
- P. J. Cameron and C. Y. Ku, *Intersecting families of permutations*, European Journal of
  Combinatorics (2003), DOI `10.1016/s0195-6698(03)00078-7`.
- D. Ellis, E. Friedgut, and H. Pilpel, *Intersecting families of permutations*, Journal of the
  American Mathematical Society (2011), DOI `10.1090/s0894-0347-2011-00690-5`.
* Cheng Yeaw Ku, Kok Bin Wong, *An analogue of the Erd{\H o}s Matching Conjecture for
  permutations with fixed number of cycles*, arXiv:2508.17683 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

/-! ### Concrete Cycles and Support Dichotomy -/

/-- A concrete cycle on `α`: either a fixed-point `1`-cycle `ConcreteCycle.singleton x` (`x : α`)
or a nontrivial cyclic permutation `ConcreteCycle.ofIsCycle c hc` (`c.IsCycle`). -/
inductive ConcreteCycle (α : Type*) : Type _
  /-- The `1`-cycle at a fixed point `point : α`. -/
  | singleton (point : α) : ConcreteCycle α
  /-- A nontrivial cyclic permutation `perm : Equiv.Perm α` witnessing `perm.IsCycle`. -/
  | ofIsCycle (perm : Equiv.Perm α) (isCycle : perm.IsCycle) : ConcreteCycle α

namespace ConcreteCycle
section Basic
variable {α : Type*}

/-- Canonical equivalence between `ConcreteCycle α` and `α ⊕ {c : Equiv.Perm α // c.IsCycle}`. -/
def equivSum (α : Type*) : ConcreteCycle α ≃ α ⊕ {c : Equiv.Perm α // c.IsCycle} where
  toFun | .singleton x => Sum.inl x | .ofIsCycle c hc => Sum.inr ⟨c, hc⟩
  invFun | Sum.inl x => .singleton x | Sum.inr c => .ofIsCycle c.val c.property
  left_inv | .singleton _ => rfl | .ofIsCycle _ _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl

@[simp, grind =] theorem equivSum_singleton (x : α) :
    equivSum α (.singleton x) = Sum.inl x := by rfl

@[simp, grind =] theorem equivSum_ofIsCycle (c : Equiv.Perm α) (hc : c.IsCycle) :
    equivSum α (.ofIsCycle c hc) = Sum.inr ⟨c, hc⟩ := by rfl

@[simp, grind =] theorem equivSum_symm_inl (x : α) :
    (equivSum α).symm (Sum.inl x) = .singleton x := by rfl

@[simp, grind =] theorem equivSum_symm_inr (c : {c : Equiv.Perm α // c.IsCycle}) :
    (equivSum α).symm (Sum.inr c) = .ofIsCycle c.val c.property := by rfl

/-- Decidable equality on `ConcreteCycle α` induced via `ConcreteCycle.equivSum`. -/
instance instDecidableEq [DecidableEq α] [DecidableEq (Equiv.Perm α)] :
    DecidableEq (ConcreteCycle α) := (equivSum α).decidableEq

/-- Finiteness of `ConcreteCycle α` on any finite type `α`. -/
instance instFinite [Finite α] : Finite (ConcreteCycle α) := Finite.of_equiv _ (equivSum α).symm

/-- Associated permutation of a concrete cycle: `1` on `singleton` and `c` on `ofIsCycle c hc`. -/
def toPerm (b : ConcreteCycle α) : Equiv.Perm α :=
  match b with | .singleton _ => 1 | .ofIsCycle c _ => c

theorem toPerm_def (b : ConcreteCycle α) :
    b.toPerm = match b with | .singleton _ => 1 | .ofIsCycle c _ => c := by rfl

@[simp, grind =] theorem toPerm_singleton (x : α) : (singleton x).toPerm = 1 := by rfl

@[simp, grind =] theorem toPerm_ofIsCycle (c : Equiv.Perm α) (hc : c.IsCycle) :
    (ofIsCycle c hc).toPerm = c := by rfl

end Basic
section Support
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The support $N(b)$ of a concrete cycle `b`: `{x}` for `singleton x` and `c.support` for
`ofIsCycle c hc`. -/
def support (b : ConcreteCycle α) : Finset α :=
  match b with | .singleton x => {x} | .ofIsCycle c _ => c.supportFinset

theorem support_def (b : ConcreteCycle α) :
    b.support = match b with | .singleton x => {x} | .ofIsCycle c _ => c.supportFinset := by rfl

@[simp, grind =] theorem support_singleton (x : α) : (singleton x).support = {x} := by rfl

@[simp, grind =] theorem support_ofIsCycle (c : Equiv.Perm α) (hc : c.IsCycle) :
    (ofIsCycle c hc).support = c.supportFinset := by rfl

/-- Every concrete cycle has nonempty support. -/
@[simp] theorem support_nonempty (b : ConcreteCycle α) : b.support.Nonempty := by
  cases b with
  | singleton x => exact Finset.singleton_nonempty x
  | ofIsCycle _ hc => exact hc.nonempty_supportFinset

/-- Every concrete cycle has support of cardinality at least `1`. -/
theorem one_le_card_support (b : ConcreteCycle α) : 1 ≤ #b.support :=
  Finset.card_pos.mpr b.support_nonempty

/-- A concrete cycle has support of cardinality `1` if and only if it is a singleton `1`-cycle. -/
theorem card_support_eq_one_iff {b : ConcreteCycle α} :
    #b.support = 1 ↔ ∃ x, b = singleton x := by
  cases b with
  | singleton x => simp
  | ofIsCycle c hc =>
    have h2 : 2 ≤ #c.supportFinset := hc.two_le_card_supportFinset
    simp only [support_ofIsCycle, reduceCtorEq, exists_false, iff_false]; omega

/-- A concrete cycle has support of cardinality at least `2` if and only if it is `ofIsCycle`. -/
theorem two_le_card_support_iff {b : ConcreteCycle α} :
    2 ≤ #b.support ↔ ∃ c hc, b = ofIsCycle c hc := by
  cases b with
  | singleton x => simp
  | ofIsCycle c hc => exact ⟨fun _ ↦ ⟨c, hc, rfl⟩, fun _ ↦ hc.two_le_card_supportFinset⟩

/-- `b.toPerm` preserves `b.support` (`b.toPerm x ∈ b.support ↔ x ∈ b.support`). -/
@[simp] theorem toPerm_apply_mem_support {b : ConcreteCycle α} {x : α} :
    b.toPerm x ∈ b.support ↔ x ∈ b.support := by
  cases b with | singleton _ => simp | ofIsCycle c _ => exact c.apply_mem_supportFinset

/-- Outside `b.support`, `b.toPerm` fixes every point of `α`. -/
theorem toPerm_eq_self_of_notMem_support {b : ConcreteCycle α} {x : α} (hx : x ∉ b.support) :
    b.toPerm x = x := by
  cases b with | singleton _ => rfl | ofIsCycle _ _ => exact notMem_supportFinset_iff.mp hx

private lemma support_toPerm_subset (b : ConcreteCycle α) : b.toPerm.supportFinset ⊆ b.support :=
  fun _ hx ↦ by_contra fun hnot ↦ mem_supportFinset_iff.mp hx
      (b.toPerm_eq_self_of_notMem_support hnot)

end Support
end ConcreteCycle

/-! ### Concrete Cycle Decomposition of a Permutation -/

section ConcreteCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite set $M(\pi)$ of concrete cycles of `π : Equiv.Perm α`: the disjoint union of its
nontrivial cycle factors and its singleton fixed-point cycles. -/
def concreteCycles (π : Equiv.Perm α) : Finset (ConcreteCycle α) :=
  (π.cycleFactorsFinset.attach.map
    ⟨fun c ↦ ConcreteCycle.ofIsCycle c.val (mem_cycleFactorsFinset_iff.mp c.property).1,
      fun _ _ h ↦ Subtype.ext (ConcreteCycle.ofIsCycle.inj h)⟩).disjUnion
    ((Finset.univ.filter (fun x ↦ π x = x)).map
      ⟨ConcreteCycle.singleton, fun _ _ h ↦ ConcreteCycle.singleton.inj h⟩)
    (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, hEq⟩; cases hEq)

theorem concreteCycles_def (π : Equiv.Perm α) :
    concreteCycles π =
      (π.cycleFactorsFinset.attach.map
        ⟨fun c ↦ ConcreteCycle.ofIsCycle c.val (mem_cycleFactorsFinset_iff.mp c.property).1,
          fun _ _ h ↦ Subtype.ext (ConcreteCycle.ofIsCycle.inj h)⟩).disjUnion
        ((Finset.univ.filter (fun x ↦ π x = x)).map
          ⟨ConcreteCycle.singleton, fun _ _ h ↦ ConcreteCycle.singleton.inj h⟩)
        (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, hEq⟩; cases hEq) := by rfl

@[simp, grind =] theorem singleton_mem_concreteCycles_iff {π : Equiv.Perm α} {x : α} :
    ConcreteCycle.singleton x ∈ concreteCycles π ↔ π x = x := by
  rw [concreteCycles_def, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  exact ⟨by rintro (⟨_, _, h⟩ | ⟨y, hy, h⟩); exacts [(by cases h),
      ConcreteCycle.singleton.inj h ▸ (Finset.mem_filter.mp hy).2],
    fun hx ↦ Or.inr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩⟩

@[simp, grind =] theorem ofIsCycle_mem_concreteCycles_iff {π c : Equiv.Perm α} {hc : c.IsCycle} :
    ConcreteCycle.ofIsCycle c hc ∈ concreteCycles π ↔ c ∈ π.cycleFactorsFinset := by
  rw [concreteCycles_def, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
  exact ⟨by rintro (⟨⟨c', hc'⟩, _, h⟩ | ⟨_, _, h⟩); exacts [
      ConcreteCycle.ofIsCycle.inj h ▸ hc', (by cases h)],
    fun hc' ↦ Or.inl ⟨⟨c, hc'⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Unified membership characterization: `b ∈ concreteCycles π` if and only if `π` agrees with
`b.toPerm` on `b.support`. -/
theorem mem_concreteCycles_iff {π : Equiv.Perm α} {b : ConcreteCycle α} :
    b ∈ concreteCycles π ↔ ∀ x ∈ b.support, π x = b.toPerm x := by
  cases b with
  | singleton x => simp
  | ofIsCycle c hc =>
    rw [ofIsCycle_mem_concreteCycles_iff, mem_cycleFactorsFinset_iff,
      ConcreteCycle.support_ofIsCycle, ConcreteCycle.toPerm_ofIsCycle]
    exact ⟨fun ⟨_, h⟩ x hx ↦ (h x hx).symm, fun h ↦ ⟨hc, fun x hx ↦ (h x hx).symm⟩⟩

/-- The number of concrete cycles of `π` equals `TauCeti.orbitCount π`. -/
@[simp] theorem card_concreteCycles (π : Equiv.Perm α) :
    #(concreteCycles π) = TauCeti.orbitCount π := by
  have hfix : #(Finset.univ.filter (fun x : α ↦ π x = x)) = Fintype.card α - #π.supportFinset := by
    rw [← Finset.card_compl]; congr 1; ext x; simp [mem_supportFinset_iff]
  have hcyc : #π.cycleFactorsFinset = Multiset.card π.cycleType := by
    rw [cycleType_def, Multiset.card_map, Finset.card_def]
  rw [concreteCycles_def, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    Finset.card_attach, hfix, hcyc, ← card_parts_partition, orbitCount_eq_card_parts_partition]

/-- On a nonempty finite type, every permutation has at least one concrete cycle. -/
theorem concreteCycles_nonempty [Nonempty α] (π : Equiv.Perm α) : (concreteCycles π).Nonempty := by
  rw [← Finset.card_pos, card_concreteCycles]; exact π.orbitCount_pos

/-- Distinct concrete cycles of `π` have disjoint supports. -/
theorem pairwiseDisjoint_support_concreteCycles (π : Equiv.Perm α) :
    (concreteCycles π : Set (ConcreteCycle α)).PairwiseDisjoint ConcreteCycle.support := by
  intro b₁ hb₁ b₂ hb₂ hne
  change _root_.Disjoint b₁.support b₂.support
  rcases b₁ with x | ⟨c₁, hc₁⟩ <;> rcases b₂ with y | ⟨c₂, hc₂⟩
  · exact Finset.disjoint_singleton.mpr fun hxy ↦ hne (congrArg ConcreteCycle.singleton hxy)
  · rw [Finset.mem_coe, singleton_mem_concreteCycles_iff] at hb₁
    rw [Finset.mem_coe, ofIsCycle_mem_concreteCycles_iff] at hb₂
    exact Finset.disjoint_singleton_left.mpr fun hx ↦
      notMem_supportFinset_iff.mpr hb₁ (mem_cycleFactorsFinset_supportFinset_le hb₂ hx)
  · rw [Finset.mem_coe, ofIsCycle_mem_concreteCycles_iff] at hb₁
    rw [Finset.mem_coe, singleton_mem_concreteCycles_iff] at hb₂
    exact Finset.disjoint_singleton_right.mpr fun hx ↦
      notMem_supportFinset_iff.mpr hb₂ (mem_cycleFactorsFinset_supportFinset_le hb₁ hx)
  · rw [Finset.mem_coe, ofIsCycle_mem_concreteCycles_iff] at hb₁ hb₂
    exact disjoint_iff_disjoint_supportFinset.mp
      (π.cycleFactorsFinset_pairwise_disjoint hb₁ hb₂ (fun h ↦ by subst h; exact hne rfl))

/-- The supports of the concrete cycles in `concreteCycles π` cover `Finset.univ`. -/
theorem biUnion_support_concreteCycles (π : Equiv.Perm α) :
    (concreteCycles π).biUnion ConcreteCycle.support = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun x ↦ Finset.mem_biUnion.mpr ?_
  by_cases hx : π x = x
  · exact ⟨ConcreteCycle.singleton x, singleton_mem_concreteCycles_iff.mpr hx,
      Finset.mem_singleton_self x⟩
  · obtain ⟨c, hc, hxc⟩ :=
      mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp
          (mem_supportFinset_iff.mpr hx)
    exact ⟨ConcreteCycle.ofIsCycle c (mem_cycleFactorsFinset_iff.mp hc).1,
      ofIsCycle_mem_concreteCycles_iff.mpr hc, hxc⟩

/-- The support cardinalities over `concreteCycles π` sum to `Fintype.card α`. -/
theorem sum_card_support_concreteCycles (π : Equiv.Perm α) :
    ∑ b ∈ concreteCycles π, #b.support = Fintype.card α := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_support_concreteCycles π),
    biUnion_support_concreteCycles, Finset.card_univ]

/-- A finite permutation is uniquely determined by its set of concrete cycles. -/
theorem concreteCycles_injective : Function.Injective (concreteCycles (α := α)) := by
  intro π₁ π₂ h; ext x
  have hx : x ∈ (concreteCycles π₁).biUnion ConcreteCycle.support := by
    rw [biUnion_support_concreteCycles]; exact Finset.mem_univ x
  obtain ⟨b, hb₁, hxb⟩ := Finset.mem_biUnion.mp hx
  have hb₂ : b ∈ concreteCycles π₂ := h ▸ hb₁
  rw [mem_concreteCycles_iff.mp hb₁ x hxb, mem_concreteCycles_iff.mp hb₂ x hxb]

/-- Two permutations have equal concrete cycle sets if and only if they are equal. -/
@[simp] theorem concreteCycles_eq_iff {π₁ π₂ : Equiv.Perm α} :
    concreteCycles π₁ = concreteCycles π₂ ↔ π₁ = π₂ := concreteCycles_injective.eq_iff

end ConcreteCycles

/-! ### Fixed-Cycle Permutation Shell -/

section PermsWithCycles

/-- The finite shell $S_{\alpha, k}$ of permutations on `α` having `k` concrete cycles. -/
def permsWithCycles (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun π : Equiv.Perm α ↦ #(concreteCycles π) = k)

theorem permsWithCycles_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    permsWithCycles α k = Finset.univ.filter (fun π : Equiv.Perm α ↦ TauCeti.orbitCount π = k) := by
  ext π; simp [permsWithCycles]

@[simp, grind =] theorem mem_permsWithCycles_iff {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {π : Equiv.Perm α} : π ∈ permsWithCycles α k ↔ TauCeti.orbitCount π = k := by
  simp only [permsWithCycles_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_permsWithCycles_iff_card_concreteCycles {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {π : Equiv.Perm α} : π ∈ permsWithCycles α k ↔ #(concreteCycles π) = k := by
  simp [permsWithCycles]

/-- The cardinality of `permsWithCycles α k` equals `(Fintype.card α).stirlingFirst k`. -/
@[simp] theorem card_permsWithCycles (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    #(permsWithCycles α k) = (Fintype.card α).stirlingFirst k := by
  rw [permsWithCycles_def, card_filter_orbitCount_eq]

/-- For `k ≤ Fintype.card α`, `#(permsWithCycles α k)` equals
`(-1)^(Fintype.card α - k) * Nat.signedStirlingFirst (Fintype.card α) k` in `ℤ`. -/
theorem card_permsWithCycles_eq_signedStirlingFirst {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : k ≤ Fintype.card α) :
    (#(permsWithCycles α k) : ℤ) =
      (-1 : ℤ) ^ (Fintype.card α - k) * Nat.signedStirlingFirst (Fintype.card α) k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  rw [card_permsWithCycles, Nat.signedStirlingFirst_def, hd, Nat.add_sub_cancel_left, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end PermsWithCycles

/-! ### Prescribed-Cycle Stirling Enumeration -/

section PrescribedCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma stirlingFirst_mono_left {m n r : ℕ} (hmn : m ≤ n) (hr : 1 ≤ r) :
    m.stirlingFirst r ≤ n.stirlingFirst r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 r']
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    refine ih.trans ?_
    cases t with
    | zero => simp
    | succ t' =>
      rw [Nat.stirlingFirst_succ_succ]
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos t')).trans (Nat.le_add_right _ _)

private def liftSubtypeCycle {p : α → Prop} [DecidablePred p] :
    ConcreteCycle (Subtype p) ↪ ConcreteCycle α where
  toFun
    | .singleton y => .singleton y.val
    | .ofIsCycle c hc => .ofIsCycle (ofSubtype c)
        (card_cycleType_eq_one.mp (by rw [cycleType_ofSubtype]; exact card_cycleType_eq_one.mpr hc))
  inj' := by
    rintro (y₁ | ⟨c₁, _⟩) (y₂ | ⟨c₂, _⟩) h
    · exact congrArg ConcreteCycle.singleton (Subtype.ext (ConcreteCycle.singleton.inj h))
    · cases h
    · cases h
    · obtain rfl := ofSubtype_injective (ConcreteCycle.ofIsCycle.inj h); rfl

private lemma support_liftSubtypeCycle {p : α → Prop} [DecidablePred p]
    (d : ConcreteCycle (Subtype p)) :
    (liftSubtypeCycle d).support = d.support.map (Function.Embedding.subtype p) := by
  cases d with | singleton _ => rfl | ofIsCycle c _ => exact supportFinset_ofSubtype c

private lemma toPerm_liftSubtypeCycle_of_mem {p : α → Prop} [DecidablePred p]
    (d : ConcreteCycle (Subtype p)) {x : α} (hx : p x) :
    (liftSubtypeCycle d).toPerm x = (d.toPerm ⟨x, hx⟩).val := by
  cases d with | singleton _ => rfl | ofIsCycle c _ => exact ofSubtype_apply_of_mem c hx

private lemma noncommProd_toPerm_apply_of_mem {B : Finset (ConcreteCycle α)}
    (comm : (B : Set (ConcreteCycle α)).Pairwise (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm))
    (hB : (B : Set (ConcreteCycle α)).PairwiseDisjoint ConcreteCycle.support)
    {b : ConcreteCycle α} (hb : b ∈ B) {x : α} (hx : x ∈ b.support) :
    B.noncommProd ConcreteCycle.toPerm comm x = b.toPerm x := by
  have herase_fix : (B.erase b).noncommProd ConcreteCycle.toPerm
      (comm.mono (Finset.erase_subset b B)) x = x := by
    by_contra hne
    obtain ⟨b', hb', hxb'⟩ :=
      mem_supportFinset_of_mem_noncommProd_supportFinset (mem_supportFinset_iff.mpr hne)
    obtain ⟨hb'ne, hb'B⟩ := Finset.mem_erase.mp hb'
    exact Finset.disjoint_left.mp (hB hb hb'B hb'ne.symm) hx (b'.support_toPerm_subset hxb')
  have comm_ins : (↑(insert b (B.erase b)) : Set (ConcreteCycle α)).Pairwise
      (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm) := by rwa [Finset.insert_erase hb]
  have hprod : B.noncommProd ConcreteCycle.toPerm comm =
      b.toPerm * (B.erase b).noncommProd ConcreteCycle.toPerm
        (comm.mono (Finset.erase_subset b B)) :=
    (Finset.noncommProd_congr (Finset.insert_erase hb) (fun _ _ ↦ rfl) comm_ins).symm.trans
      (Finset.noncommProd_insert_of_notMem (B.erase b) b ConcreteCycle.toPerm comm_ins
        (Finset.notMem_erase b B))
  rw [hprod, _root_.Equiv.Perm.mul_apply, herase_fix]

private lemma noncommProd_toPerm_apply_of_notMem {B : Finset (ConcreteCycle α)}
    (comm : (B : Set (ConcreteCycle α)).Pairwise (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm))
    {x : α} (hx : x ∉ B.biUnion ConcreteCycle.support) :
    B.noncommProd ConcreteCycle.toPerm comm x = x := by
  by_contra hne
  obtain ⟨b, hbB, hxb⟩ :=
    mem_supportFinset_of_mem_noncommProd_supportFinset (mem_supportFinset_iff.mpr hne)
  exact hx (Finset.mem_biUnion.mpr ⟨b, hbB, b.support_toPerm_subset hxb⟩)

/-- If the concrete cycles in `B` do not have pairwise disjoint supports, no permutation in
`permsWithCycles α k` contains `B` in its concrete cycle decomposition. -/
theorem permsWithCycles_superset_eq_empty_of_not_pairwiseDisjoint {B : Finset (ConcreteCycle α)}
    (hB : ¬ (B : Set (ConcreteCycle α)).PairwiseDisjoint ConcreteCycle.support) (k : ℕ) :
    {π ∈ permsWithCycles α k | B ⊆ concreteCycles π} = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun π _ hsub ↦
    hB ((pairwiseDisjoint_support_concreteCycles π).subset hsub)

/-- If `k < #B`, no permutation in `permsWithCycles α k` contains `B` in its concrete cycle
decomposition. -/
theorem permsWithCycles_superset_eq_empty_of_lt_card {B : Finset (ConcreteCycle α)} {k : ℕ}
    (hk : k < #B) : {π ∈ permsWithCycles α k | B ⊆ concreteCycles π} = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun π hπ hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [mem_permsWithCycles_iff_card_concreteCycles.mp hπ] at hle; omega

/-- Exact prescribed-cycle Stirling enumeration: for any pairwise support-disjoint set `B` of
concrete cycles on `α` with `#B ≤ k`, the number of permutations in `permsWithCycles α k`
containing `B` equals `(Fintype.card α - ∑ b ∈ B, #b.support).stirlingFirst (k - #B)`. -/
theorem card_permsWithCycles_superset_of_pairwiseDisjoint {B : Finset (ConcreteCycle α)} {k : ℕ}
    (hB : (B : Set (ConcreteCycle α)).PairwiseDisjoint ConcreteCycle.support) (hk : #B ≤ k) :
    #{π ∈ permsWithCycles α k | B ⊆ concreteCycles π} =
      (Fintype.card α - ∑ b ∈ B, #b.support).stirlingFirst (k - #B) := by
  let U : Finset α := B.biUnion ConcreteCycle.support
  let Y := {x : α // x ∉ U}
  have hY_card : Fintype.card Y = Fintype.card α - ∑ b ∈ B, #b.support := by
    rw [← Finset.card_biUnion hB, ← Finset.card_compl,
      Fintype.card_of_subtype Uᶜ (fun _ ↦ Finset.mem_compl)]
  have commB : (B : Set (ConcreteCycle α)).Pairwise (fun b₁ b₂ ↦ Commute b₁.toPerm b₂.toPerm) :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ Disjoint.commute <| disjoint_iff_disjoint_supportFinset.mpr <|
      (hB hb₁ hb₂ hne).mono b₁.support_toPerm_subset b₂.support_toPerm_subset
  let πB : Equiv.Perm α := B.noncommProd ConcreteCycle.toPerm commB
  let extPerm : Equiv.Perm Y → Equiv.Perm α := fun σ ↦ πB * ofSubtype σ
  have hext_mem_B (σ : Equiv.Perm Y) {b : ConcreteCycle α} (hb : b ∈ B) {x : α}
      (hx : x ∈ b.support) : extPerm σ x = b.toPerm x := by
    have hnot : ¬ (x ∉ U) := not_not.mpr (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩)
    change πB (ofSubtype σ x) = b.toPerm x
    rw [ofSubtype_apply_of_not_mem σ hnot]
    exact noncommProd_toPerm_apply_of_mem commB hB hb hx
  have hext_notMem_U (σ : Equiv.Perm Y) {x : α} (hx : x ∉ U) : extPerm σ x = (σ ⟨x, hx⟩).val := by
    change πB (ofSubtype σ x) = (σ ⟨x, hx⟩).val
    rw [ofSubtype_apply_of_mem σ hx]
    exact noncommProd_toPerm_apply_of_notMem commB (σ ⟨x, hx⟩).property
  have hcycles_ext (σ : Equiv.Perm Y) :
      concreteCycles (extPerm σ) = B ∪ (concreteCycles σ).map liftSubtypeCycle := by
    have hsub : B ∪ (concreteCycles σ).map liftSubtypeCycle ⊆ concreteCycles (extPerm σ) := by
      refine Finset.union_subset (fun b hb ↦ mem_concreteCycles_iff.mpr fun x hx ↦
        hext_mem_B σ hb hx) fun e he ↦ ?_
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
      refine mem_concreteCycles_iff.mpr fun x hx ↦ ?_
      rw [support_liftSubtypeCycle, Finset.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      simp only [Function.Embedding.coe_subtype]
      rw [hext_notMem_U σ y.property, toPerm_liftSubtypeCycle_of_mem d y.property,
        mem_concreteCycles_iff.mp hd y hy]
    refine Finset.Subset.antisymm (fun e he ↦ ?_) hsub
    obtain ⟨x, hx⟩ := e.support_nonempty
    by_cases hxU : x ∈ U
    · obtain ⟨b, hbB, hxb⟩ := Finset.mem_biUnion.mp hxU
      have hb_mem : b ∈ concreteCycles (extPerm σ) := hsub (Finset.mem_union_left _ hbB)
      have hbe : b = e := by_contra fun hne ↦ Finset.disjoint_left.mp
        (pairwiseDisjoint_support_concreteCycles (extPerm σ) hb_mem he hne) hxb hx
      exact hbe ▸ Finset.mem_union_left _ hbB
    · have hy_univ : (⟨x, hxU⟩ : Y) ∈ (concreteCycles σ).biUnion ConcreteCycle.support := by
        rw [biUnion_support_concreteCycles]; exact Finset.mem_univ _
      obtain ⟨d, hd, hyd⟩ := Finset.mem_biUnion.mp hy_univ
      have hd_union : liftSubtypeCycle d ∈ B ∪ (concreteCycles σ).map liftSubtypeCycle :=
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
      have hxd : x ∈ (liftSubtypeCycle d).support := by
        rw [support_liftSubtypeCycle]; exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, hyd, rfl⟩
      have hde : liftSubtypeCycle d = e := by_contra fun hne ↦ Finset.disjoint_left.mp
        (pairwiseDisjoint_support_concreteCycles (extPerm σ) (hsub hd_union) he hne) hxd hx
      exact hde ▸ hd_union
  have hdisj_B (σ : Equiv.Perm Y) :
      _root_.Disjoint B ((concreteCycles σ).map liftSubtypeCycle) := by
    rw [Finset.disjoint_left]; intro b hb he
    obtain ⟨d, _, hd_eq⟩ := Finset.mem_map.mp he; subst hd_eq
    obtain ⟨x, hx⟩ := (liftSubtypeCycle d).support_nonempty
    have hxB : x ∈ U := Finset.mem_biUnion.mpr ⟨liftSubtypeCycle d, hb, hx⟩
    rw [support_liftSubtypeCycle, Finset.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx
    exact y.property hxB
  rw [← hY_card, ← card_permsWithCycles Y (k - #B)]; symm
  refine Finset.card_bij (fun σ _ ↦ extPerm σ) ?_
    (fun _ _ _ _ hEq ↦ ofSubtype_injective (mul_left_cancel hEq)) ?_
  · intro σ hσ
    rw [Finset.mem_filter, mem_permsWithCycles_iff_card_concreteCycles, hcycles_ext σ,
      Finset.card_union_of_disjoint (hdisj_B σ), Finset.card_map,
      mem_permsWithCycles_iff_card_concreteCycles.mp hσ]
    exact ⟨by omega, Finset.subset_union_left⟩
  · intro π hπ
    obtain ⟨hπk, hBπ⟩ := Finset.mem_filter.mp hπ
    have hinv : ∀ x : α, π x ∉ U ↔ x ∉ U := fun x ↦ not_iff_not.mpr ⟨fun hπxU ↦ by
      obtain ⟨b, hbB, hπxb⟩ := Finset.mem_biUnion.mp hπxU
      let z : α := b.toPerm⁻¹ (π x)
      have hzb : z ∈ b.support := by rw [← b.toPerm_apply_mem_support]; simpa [z] using hπxb
      have hπz : π z = π x := by rw [mem_concreteCycles_iff.mp (hBπ hbB) z hzb]; simp [z]
      exact Finset.mem_biUnion.mpr ⟨b, hbB, π.injective hπz ▸ hzb⟩, fun hxU ↦ by
      obtain ⟨b, hbB, hxb⟩ := Finset.mem_biUnion.mp hxU
      rw [mem_concreteCycles_iff.mp (hBπ hbB) x hxb]
      exact Finset.mem_biUnion.mpr ⟨b, hbB, b.toPerm_apply_mem_support.mpr hxb⟩⟩
    let σ : Equiv.Perm Y := π.subtypePerm hinv
    have hext_eq : extPerm σ = π := Equiv.ext fun x ↦ by
      by_cases hxU : x ∈ U
      · obtain ⟨b, hbB, hxb⟩ := Finset.mem_biUnion.mp hxU
        rw [hext_mem_B σ hbB hxb, mem_concreteCycles_iff.mp (hBπ hbB) x hxb]
      · rw [hext_notMem_U σ hxU]; rfl
    refine ⟨σ, mem_permsWithCycles_iff_card_concreteCycles.mpr ?_, hext_eq⟩
    have hcard_eq : #(concreteCycles (extPerm σ)) = k :=
      hext_eq ▸ mem_permsWithCycles_iff_card_concreteCycles.mp hπk
    rw [hcycles_ext σ, Finset.card_union_of_disjoint (hdisj_B σ), Finset.card_map] at hcard_eq
    omega

/-- Single-cycle degree in `permsWithCycles α k`: for `1 ≤ k`, the number of permutations in
`permsWithCycles α k` containing `b` is `(Fintype.card α - #b.support).stirlingFirst (k - 1)`. -/
theorem card_permsWithCycles_mem {k : ℕ} (hk : 1 ≤ k) (b : ConcreteCycle α) :
    #{π ∈ permsWithCycles α k | b ∈ concreteCycles π} =
      (Fintype.card α - #b.support).stirlingFirst (k - 1) := by
  have hfilter : {π ∈ permsWithCycles α k | b ∈ concreteCycles π} =
      {π ∈ permsWithCycles α k | ({b} : Finset (ConcreteCycle α)) ⊆ concreteCycles π} := by
    ext π; simp
  rw [hfilter, card_permsWithCycles_superset_of_pairwiseDisjoint
    (by simp [Set.pairwiseDisjoint_singleton]) (by simpa using hk)]; simp

/-- Pairwise codegree bound for `3 ≤ k`: for distinct concrete cycles `b` and `c` (`c ≠ b`), at
most `(Fintype.card α - 2).stirlingFirst (k - 2)` permutations in `permsWithCycles α k` contain
both `b` and `c`. -/
theorem card_permsWithCycles_mem_pair_le {k : ℕ} (hk : 3 ≤ k) {b c : ConcreteCycle α}
    (hcb : c ≠ b) :
    #{π ∈ permsWithCycles α k | b ∈ concreteCycles π ∧ c ∈ concreteCycles π} ≤
      (Fintype.card α - 2).stirlingFirst (k - 2) := by
  have hfilter : {π ∈ permsWithCycles α k | b ∈ concreteCycles π ∧ c ∈ concreteCycles π} =
      {π ∈ permsWithCycles α k | ({b, c} : Finset (ConcreteCycle α)) ⊆ concreteCycles π} := by
    ext π; simp [Finset.insert_subset_iff]
  rw [hfilter]
  by_cases hdisj : (↑({b, c} : Finset (ConcreteCycle α)) : Set (ConcreteCycle α)).PairwiseDisjoint
      ConcreteCycle.support
  · have hpair : #({b, c} : Finset (ConcreteCycle α)) = 2 := Finset.card_pair hcb.symm
    rw [card_permsWithCycles_superset_of_pairwiseDisjoint hdisj (by omega), hpair,
      Finset.sum_pair hcb.symm]
    have hb1 := b.one_le_card_support; have hc1 := c.one_le_card_support
    exact stirlingFirst_mono_left (by omega) (by omega)
  · rw [permsWithCycles_superset_eq_empty_of_not_pairwiseDisjoint hdisj, Finset.card_empty]
    exact Nat.zero_le _

/-- Pairwise codegree bound on `permsWithCycles α 2`: any two distinct concrete cycles `b` and `c`
(`c ≠ b`) occur together in at most one `2`-cycle permutation of `α`. -/
theorem card_permsWithCycles_two_mem_pair_le_one {b c : ConcreteCycle α} (hcb : c ≠ b) :
    #{π ∈ permsWithCycles α 2 | b ∈ concreteCycles π ∧ c ∈ concreteCycles π} ≤ 1 := by
  have hfilter : {π ∈ permsWithCycles α 2 | b ∈ concreteCycles π ∧ c ∈ concreteCycles π} =
      {π ∈ permsWithCycles α 2 | ({b, c} : Finset (ConcreteCycle α)) ⊆ concreteCycles π} := by
    ext π; simp [Finset.insert_subset_iff]
  rw [hfilter]
  by_cases hdisj : (↑({b, c} : Finset (ConcreteCycle α)) : Set (ConcreteCycle α)).PairwiseDisjoint
      ConcreteCycle.support
  · have hpair : #({b, c} : Finset (ConcreteCycle α)) = 2 := Finset.card_pair hcb.symm
    rw [card_permsWithCycles_superset_of_pairwiseDisjoint hdisj (by omega), hpair, Nat.sub_self]
    cases Fintype.card α - ∑ x ∈ ({b, c} : Finset (ConcreteCycle α)), #x.support <;> simp
  · rw [permsWithCycles_superset_eq_empty_of_not_pairwiseDisjoint hdisj, Finset.card_empty]
    exact Nat.zero_le _

end PrescribedCycles

/-! ### Cycle-Intersecting Families, Permutation Matchings, and Extremal Function -/

section PermMatching
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite family `𝒜` of permutations on `α` is *cycle-intersecting* if any two permutations in
`𝒜` share at least one concrete cycle. -/
def IsCycleIntersecting (𝒜 : Finset (Equiv.Perm α)) : Prop :=
  ∀ π₁ ∈ 𝒜, ∀ π₂ ∈ 𝒜, (concreteCycles π₁ ∩ concreteCycles π₂).Nonempty

theorem isCycleIntersecting_def (𝒜 : Finset (Equiv.Perm α)) :
    IsCycleIntersecting 𝒜 =
      (∀ π₁ ∈ 𝒜, ∀ π₂ ∈ 𝒜, (concreteCycles π₁ ∩ concreteCycles π₂).Nonempty) := by rfl

@[grind =] theorem isCycleIntersecting_iff {𝒜 : Finset (Equiv.Perm α)} :
    IsCycleIntersecting 𝒜 ↔
      ∀ π₁ ∈ 𝒜, ∀ π₂ ∈ 𝒜, (concreteCycles π₁ ∩ concreteCycles π₂).Nonempty := Iff.rfl

/-- A subcollection `H ⊆ 𝒜` is a *permutation cycle matching* in `𝒜` if distinct permutations in
`H` have disjoint concrete cycle sets. -/
def IsPermMatching (H 𝒜 : Finset (Equiv.Perm α)) : Prop :=
  H ⊆ 𝒜 ∧ (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles

theorem isPermMatching_def (H 𝒜 : Finset (Equiv.Perm α)) :
    IsPermMatching H 𝒜 ↔ H ⊆ 𝒜 ∧ (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles := Iff.rfl

theorem isPermMatching_iff {H 𝒜 : Finset (Equiv.Perm α)} :
    IsPermMatching H 𝒜 ↔
      H ⊆ 𝒜 ∧ ∀ π₁ ∈ H, ∀ π₂ ∈ H, π₁ ≠ π₂ →
        _root_.Disjoint (concreteCycles π₁) (concreteCycles π₂) :=
  Iff.rfl

@[simp] theorem isPermMatching_empty_left (𝒜 : Finset (Equiv.Perm α)) : IsPermMatching ∅ 𝒜 := by
  rw [isPermMatching_def, Finset.coe_empty]
  exact ⟨Finset.empty_subset 𝒜, Set.pairwiseDisjoint_empty⟩

@[simp] theorem isPermMatching_singleton_iff {π : Equiv.Perm α} {𝒜 : Finset (Equiv.Perm α)} :
    IsPermMatching {π} 𝒜 ↔ π ∈ 𝒜 := by simp [isPermMatching_def, Set.pairwiseDisjoint_singleton]

theorem IsPermMatching.mono_right {H 𝒜 ℬ : Finset (Equiv.Perm α)}
    (hH : IsPermMatching H 𝒜) (h𝒜ℬ : 𝒜 ⊆ ℬ) : IsPermMatching H ℬ := ⟨hH.1.trans h𝒜ℬ, hH.2⟩

theorem IsPermMatching.subset {H' H 𝒜 : Finset (Equiv.Perm α)}
    (hH : IsPermMatching H 𝒜) (hH' : H' ⊆ H) : IsPermMatching H' 𝒜 :=
  ⟨hH'.trans hH.1, hH.2.subset hH'⟩

/-- Via injectivity of `concreteCycles`, `H` is a permutation matching in `𝒜` if and only if
`H.image concreteCycles` is a set matching in `𝒜.image concreteCycles`. -/
theorem isPermMatching_iff_isSetMatching_image {H 𝒜 : Finset (Equiv.Perm α)} :
    IsPermMatching H 𝒜 ↔
      Finset.IsSetMatching (H.image concreteCycles) (𝒜.image concreteCycles) := by
  rw [isPermMatching_def, Finset.isSetMatching_def,
    Finset.image_subset_image_iff concreteCycles_injective, Finset.coe_image]
  refine and_congr_right fun _ ↦ ⟨fun h A hA B hB hAB ↦ ?_, fun h π₁ hπ₁ π₂ hπ₂ hne ↦
    h (Set.mem_image_of_mem _ hπ₁) (Set.mem_image_of_mem _ hπ₂) (concreteCycles_injective.ne hne)⟩
  obtain ⟨π₁, hπ₁, rfl⟩ := hA; obtain ⟨π₂, hπ₂, rfl⟩ := hB
  exact h hπ₁ hπ₂ (fun hEq ↦ hAB (congrArg concreteCycles hEq))

/-- For a permutation matching `H` in `𝒜 ⊆ permsWithCycles α k`, the union of concrete cycles
across `H` has cardinality `#H * k`. -/
theorem card_biUnion_concreteCycles_of_isPermMatching {H 𝒜 : Finset (Equiv.Perm α)} {k : ℕ}
    (hH : IsPermMatching H 𝒜) (h𝒜 : 𝒜 ⊆ permsWithCycles α k) :
    #(H.biUnion concreteCycles) = #H * k := by
  rw [Finset.card_biUnion hH.2]
  calc
    ∑ π ∈ H, #(concreteCycles π) = ∑ _π ∈ H, k := Finset.sum_congr rfl fun π hπ ↦
      mem_permsWithCycles_iff_card_concreteCycles.mp (h𝒜 (hH.1 hπ))
    _ = #H * k := by simp

/-- The permutation matching number $\nu_p(\mathcal{A})$: the maximum cardinality of a permutation
matching `H` in `𝒜`. -/
noncomputable def permMatchingNum (𝒜 : Finset (Equiv.Perm α)) : ℕ := by
  classical
  exact (𝒜.powerset.filter (fun H : Finset (Equiv.Perm α) ↦
    (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles)).sup Finset.card

theorem permMatchingNum_def
    [DecidablePred fun H : Finset (Equiv.Perm α) ↦
      (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles]
    (𝒜 : Finset (Equiv.Perm α)) :
    permMatchingNum 𝒜 = (𝒜.powerset.filter (fun H : Finset (Equiv.Perm α) ↦
      (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles)).sup Finset.card := by
  unfold permMatchingNum; congr

/-- Every permutation matching `H` in `𝒜` has cardinality at most `permMatchingNum 𝒜`. -/
theorem le_permMatchingNum_of_isPermMatching {H 𝒜 : Finset (Equiv.Perm α)}
    (hH : IsPermMatching H 𝒜) : #H ≤ permMatchingNum 𝒜 := by
  classical
  rw [permMatchingNum_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH.1, hH.2⟩)

/-- Upper-bound characterization of `permMatchingNum 𝒜 ≤ s`. -/
theorem permMatchingNum_le_iff {𝒜 : Finset (Equiv.Perm α)} {s : ℕ} :
    permMatchingNum 𝒜 ≤ s ↔ ∀ H : Finset (Equiv.Perm α), IsPermMatching H 𝒜 → #H ≤ s := by
  classical
  refine ⟨fun h H hH ↦ (le_permMatchingNum_of_isPermMatching hH).trans h, fun h ↦ ?_⟩
  rw [permMatchingNum_def]
  exact Finset.sup_le fun H hH ↦ h H ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1,
    (Finset.mem_filter.mp hH).2⟩

/-- There exists a permutation matching `H` in `𝒜` attaining `#H = permMatchingNum 𝒜`. -/
theorem exists_isPermMatching_card_eq_permMatchingNum (𝒜 : Finset (Equiv.Perm α)) :
    ∃ H, IsPermMatching H 𝒜 ∧ #H = permMatchingNum 𝒜 := by
  classical
  have hne : (𝒜.powerset.filter (fun H : Finset (Equiv.Perm α) ↦
      (H : Set (Equiv.Perm α)).PairwiseDisjoint concreteCycles)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hH; exact ⟨H, hH, hmax.symm⟩

/-- Set-matching transfer identity: `permMatchingNum 𝒜` equals
`Finset.setMatchingNum (𝒜.image concreteCycles)`. -/
theorem permMatchingNum_eq_setMatchingNum_image (𝒜 : Finset (Equiv.Perm α)) :
    permMatchingNum 𝒜 = Finset.setMatchingNum (𝒜.image concreteCycles) := by
  refine le_antisymm (permMatchingNum_le_iff.mpr fun H hH ↦ ?_)
    (Finset.setMatchingNum_le_iff.mpr fun M hM ↦ ?_)
  · rw [← Finset.card_image_of_injective H concreteCycles_injective]
    exact Finset.le_setMatchingNum_of_isSetMatching (isPermMatching_iff_isSetMatching_image.mp hH)
  · let H : Finset (Equiv.Perm α) := 𝒜.filter (fun π ↦ concreteCycles π ∈ M)
    have hHM : H.image concreteCycles = M := Finset.ext fun C ↦ by
      simp only [H, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hπM⟩, hEq⟩ ↦ hEq ▸ hπM, fun hCM ↦ ?_⟩
      obtain ⟨π, hπ𝒜, rfl⟩ := Finset.mem_image.mp (hM.1 hCM); exact ⟨π, ⟨hπ𝒜, hCM⟩, rfl⟩
    rw [← hHM, Finset.card_image_of_injective H concreteCycles_injective]
    exact le_permMatchingNum_of_isPermMatching
      (isPermMatching_iff_isSetMatching_image.mpr (hHM.symm ▸ hM))

@[simp] theorem permMatchingNum_empty : permMatchingNum (∅ : Finset (Equiv.Perm α)) = 0 := by
  rw [permMatchingNum_eq_setMatchingNum_image, Finset.image_empty, Finset.setMatchingNum_empty]

/-- The permutation matching number of `𝒜` vanishes if and only if `𝒜 = ∅`. -/
@[simp] theorem permMatchingNum_eq_zero_iff {𝒜 : Finset (Equiv.Perm α)} :
    permMatchingNum 𝒜 = 0 ↔ 𝒜 = ∅ := by
  rw [permMatchingNum_eq_setMatchingNum_image, Finset.setMatchingNum_eq_zero_iff,
    Finset.image_eq_empty]

/-- Monotonicity of `permMatchingNum` with respect to subset inclusion. -/
theorem permMatchingNum_mono {𝒜 ℬ : Finset (Equiv.Perm α)} (h𝒜ℬ : 𝒜 ⊆ ℬ) :
    permMatchingNum 𝒜 ≤ permMatchingNum ℬ := by
  rw [permMatchingNum_eq_setMatchingNum_image, permMatchingNum_eq_setMatchingNum_image]
  exact Finset.setMatchingNum_mono (Finset.image_subset_image h𝒜ℬ)

/-- For `1 ≤ k` and `𝒜 ⊆ permsWithCycles α k`, `permMatchingNum 𝒜 ≤ 1` if and only if `𝒜` is
cycle-intersecting. -/
theorem permMatchingNum_le_one_iff_isCycleIntersecting {k : ℕ} (hk : 1 ≤ k)
    {𝒜 : Finset (Equiv.Perm α)} (h𝒜 : 𝒜 ⊆ permsWithCycles α k) :
    permMatchingNum 𝒜 ≤ 1 ↔ IsCycleIntersecting 𝒜 := by
  have hsz : (↑(𝒜.image concreteCycles) : Set (Finset (ConcreteCycle α))).Sized k := fun C hC ↦ by
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
    exact mem_permsWithCycles_iff_card_concreteCycles.mp (h𝒜 hπ)
  rw [permMatchingNum_eq_setMatchingNum_image,
    Finset.setMatchingNum_le_one_iff_intersecting_of_sized hk hsz]
  simp only [Set.Intersecting, Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.not_disjoint_iff_nonempty_inter, isCycleIntersecting_iff]

/-- For `1 ≤ k` and `𝒜 ⊆ permsWithCycles α k`, `permMatchingNum 𝒜 ≤ 1` implies
`IsCycleIntersecting 𝒜`. -/
theorem isCycleIntersecting_of_permMatchingNum_le_one {k : ℕ} (hk : 1 ≤ k)
    {𝒜 : Finset (Equiv.Perm α)} (h𝒜 : 𝒜 ⊆ permsWithCycles α k) (hm : permMatchingNum 𝒜 ≤ 1) :
    IsCycleIntersecting 𝒜 :=
  (permMatchingNum_le_one_iff_isCycleIntersecting hk h𝒜).mp hm

/-- Maximal-matching hitting property: on a nonempty type `α`, if `H` is a permutation matching in
`𝒜` attaining `#H = permMatchingNum 𝒜`, every `π ∈ 𝒜` shares a concrete cycle with some `σ ∈ H`. -/
theorem exists_mem_concreteCycles_inter_of_card_eq_permMatchingNum [Nonempty α]
    {H 𝒜 : Finset (Equiv.Perm α)} (hH : IsPermMatching H 𝒜) (hcard : #H = permMatchingNum 𝒜)
    {π : Equiv.Perm α} (hπ : π ∈ 𝒜) :
    ∃ σ ∈ H, (concreteCycles π ∩ concreteCycles σ).Nonempty := by
  by_contra hnone; push Not at hnone
  have hdisj : ∀ σ ∈ H, _root_.Disjoint (concreteCycles π) (concreteCycles σ) := fun σ hσ ↦
    Finset.disjoint_iff_inter_eq_empty.mpr (hnone σ hσ)
  have hπH : π ∉ H := fun hmem ↦
    (concreteCycles_nonempty π).ne_empty (_root_.disjoint_self.mp (hdisj π hmem))
  have hH' : IsPermMatching (insert π H) 𝒜 := ⟨Finset.insert_subset hπ hH.1,
    (by rw [Finset.coe_insert]; exact hH.2.insert fun σ hσ _ ↦ hdisj σ hσ)⟩
  have hle := le_permMatchingNum_of_isPermMatching hH'
  rw [Finset.card_insert_of_notMem hπH, hcard] at hle; omega

end PermMatching

/-! ### Extremal Permutation Matching Function -/

section Extremal

private lemma isCycle_permCongr {α β : Type*} (e : α ≃ β) {c : Equiv.Perm α} (hc : c.IsCycle) :
    (e.permCongr c).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hc
  refine ⟨e x, fun h ↦ hx (e.injective (by simpa using h)), fun y hy ↦ ?_⟩
  have hy' : c (e.symm y) ≠ e.symm y := fun h ↦ hy (by simp [Equiv.permCongr_apply, h])
  obtain ⟨m, hm⟩ := hsame hy'
  have hz : e.permCongr (c ^ m) = (e.permCongr c) ^ m := by
    simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom c m
  exact ⟨m, by rw [← hz, Equiv.permCongr_apply, e.symm_apply_apply, hm, e.apply_symm_apply]⟩

private def mapConcreteCycle {α β : Type*} (e : α ≃ β) : ConcreteCycle α ≃ ConcreteCycle β where
  toFun | .singleton x => .singleton (e x)
        | .ofIsCycle c hc => .ofIsCycle (e.permCongr c) (isCycle_permCongr e hc)
  invFun | .singleton y => .singleton (e.symm y)
         | .ofIsCycle d hd => .ofIsCycle (e.symm.permCongr d) (isCycle_permCongr e.symm hd)
  left_inv
    | .singleton _ => by simp
    | .ofIsCycle c _ => by
      have h : e.symm.permCongr (e.permCongr c) = c := by ext x; simp [Equiv.permCongr_apply]
      simp only [h]
  right_inv
    | .singleton _ => by simp
    | .ofIsCycle d _ => by
      have h : e.permCongr (e.symm.permCongr d) = d := by ext y; simp [Equiv.permCongr_apply]
      simp only [h]

private lemma concreteCycles_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (π : Equiv.Perm α) :
    concreteCycles (e.permCongr π) = (concreteCycles π).map (mapConcreteCycle e).toEmbedding := by
  ext d; obtain ⟨b, rfl⟩ := (mapConcreteCycle e).surjective d
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  cases b with
  | singleton x =>
    change ConcreteCycle.singleton (e x) ∈ concreteCycles (e.permCongr π) ↔
      ConcreteCycle.singleton x ∈ concreteCycles π
    simp [Equiv.permCongr_apply, e.injective.eq_iff]
  | ofIsCycle c hc =>
    change ConcreteCycle.ofIsCycle (e.permCongr c) (isCycle_permCongr e hc) ∈
        concreteCycles (e.permCongr π) ↔ ConcreteCycle.ofIsCycle c hc ∈ concreteCycles π
    simp only [ofIsCycle_mem_concreteCycles_iff, mem_cycleFactorsFinset_iff, hc,
      isCycle_permCongr e hc, true_and]
    refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
    · have hea : e a ∈ (e.permCongr c).supportFinset := mem_supportFinset_iff.mpr fun hfix ↦
        mem_supportFinset_iff.mp ha (e.injective (by simpa [Equiv.permCongr_apply] using hfix))
      have heq := h (e a) hea
      simp only [Equiv.permCongr_apply, e.symm_apply_apply] at heq; exact e.injective heq
    · have hay : e.symm y ∈ c.supportFinset :=
        mem_supportFinset_iff.mpr fun hfix ↦ mem_supportFinset_iff.mp hy
            (by simp [Equiv.permCongr_apply, hfix])
      simp [Equiv.permCongr_apply, h (e.symm y) hay]

private lemma permMatchingNum_map_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (𝒜 : Finset (Equiv.Perm α)) :
    permMatchingNum (𝒜.map (Equiv.permCongr e).toEmbedding) = permMatchingNum 𝒜 := by
  rw [permMatchingNum_eq_setMatchingNum_image, permMatchingNum_eq_setMatchingNum_image,
    ← Finset.setMatchingNum_image_equiv (mapConcreteCycle e)]
  congr 1; ext S; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨π, hπ, rfl⟩, hS⟩ ↦
      ⟨concreteCycles π, ⟨π, hπ, rfl⟩, (concreteCycles_permCongr e π).symm.trans hS⟩,
    fun ⟨_, ⟨π, hπ, rfl⟩, hS⟩ ↦
      ⟨e.permCongr π, ⟨π, hπ, rfl⟩, (concreteCycles_permCongr e π).trans hS⟩⟩

/-- The permutation matching extremal function $\mathrm{EMC}_p(n, k, s)$: the maximum cardinality
of a family `𝒜 ⊆ permsWithCycles (Fin n) k` with `permMatchingNum 𝒜 ≤ s`. -/
noncomputable def permMatchingExtremal (n k s : ℕ) : ℕ :=
  ((permsWithCycles (Fin n) k).powerset.filter
    (fun 𝒜 : Finset (Equiv.Perm (Fin n)) ↦ permMatchingNum 𝒜 ≤ s)).sup Finset.card

theorem permMatchingExtremal_def (n k s : ℕ) :
    permMatchingExtremal n k s =
      ((permsWithCycles (Fin n) k).powerset.filter
        (fun 𝒜 : Finset (Equiv.Perm (Fin n)) ↦ permMatchingNum 𝒜 ≤ s)).sup Finset.card := by rfl

/-- Any family `𝒜 ⊆ permsWithCycles (Fin n) k` with `permMatchingNum 𝒜 ≤ s` has cardinality at most
`permMatchingExtremal n k s`. -/
theorem card_le_permMatchingExtremal_fin {n k s : ℕ} {𝒜 : Finset (Equiv.Perm (Fin n))}
    (h𝒜 : 𝒜 ⊆ permsWithCycles (Fin n) k) (hm : permMatchingNum 𝒜 ≤ s) :
    #𝒜 ≤ permMatchingExtremal n k s :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h𝒜, hm⟩)

/-- Any family `𝒜 ⊆ permsWithCycles α k` on a finite type `α` of cardinality `n` with
`permMatchingNum 𝒜 ≤ s` has cardinality at most `permMatchingExtremal n k s`. -/
theorem card_le_permMatchingExtremal {α : Type*} [Fintype α] [DecidableEq α] {n k s : ℕ}
    (hn : Fintype.card α = n) {𝒜 : Finset (Equiv.Perm α)}
    (h𝒜 : 𝒜 ⊆ permsWithCycles α k) (hm : permMatchingNum 𝒜 ≤ s) :
    #𝒜 ≤ permMatchingExtremal n k s := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let ℬ : Finset (Equiv.Perm (Fin n)) := 𝒜.map (Equiv.permCongr e).toEmbedding
  have hℬ : ℬ ⊆ permsWithCycles (Fin n) k := fun σ hσ ↦ by
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_map.mp hσ
    simpa [Equiv.orbitCount_permCongr] using h𝒜 hπ
  have hmℬ : permMatchingNum ℬ ≤ s := by rwa [permMatchingNum_map_permCongr]
  exact (Finset.card_map _).symm.trans_le (card_le_permMatchingExtremal_fin hℬ hmℬ)

/-- Attainment of `permMatchingExtremal n k s` on `permsWithCycles (Fin n) k`. -/
theorem exists_eq_permMatchingExtremal (n k s : ℕ) :
    ∃ 𝒜 : Finset (Equiv.Perm (Fin n)),
      𝒜 ⊆ permsWithCycles (Fin n) k ∧ permMatchingNum 𝒜 ≤ s ∧ #𝒜 = permMatchingExtremal n k s := by
  have hne : ((permsWithCycles (Fin n) k).powerset.filter
      (fun 𝒜 : Finset (Equiv.Perm (Fin n)) ↦ permMatchingNum 𝒜 ≤ s)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨𝒜, h𝒜, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at h𝒜; exact ⟨𝒜, h𝒜.1, h𝒜.2, hmax.symm⟩

/-- Upper bound `permMatchingExtremal n k s ≤ n.stirlingFirst k`. -/
theorem permMatchingExtremal_le_stirlingFirst (n k s : ℕ) :
    permMatchingExtremal n k s ≤ n.stirlingFirst k := by
  obtain ⟨𝒜, h𝒜, _, hcard⟩ := exists_eq_permMatchingExtremal n k s
  calc
    permMatchingExtremal n k s = #𝒜 := hcard.symm
    _ ≤ #(permsWithCycles (Fin n) k) := Finset.card_le_card h𝒜
    _ = n.stirlingFirst k := by rw [card_permsWithCycles, Fintype.card_fin]

/-- Boundary evaluation `permMatchingExtremal n k 0 = 0`. -/
@[simp] theorem permMatchingExtremal_zero_right (n k : ℕ) : permMatchingExtremal n k 0 = 0 := by
  obtain ⟨𝒜, _, hm, hcard⟩ := exists_eq_permMatchingExtremal n k 0
  rw [← hcard, permMatchingNum_eq_zero_iff.mp (Nat.le_zero.mp hm), Finset.card_empty]

end Extremal

/-! ### Concrete Benchmark Witnesses on `Fin 4` -/

/-- Concrete benchmark witnesses on `Fin 4` verifying shell cardinalities (`6, 11, 6, 1`),
fixed-point vs transposition single-cycle degrees (`2` vs `1` in `permsWithCycles (Fin 4) 2`),
a cycle-intersecting fixed-point star of matching number `1`, and a non-cycle-intersecting
matching `{swap 0 1, swap 2 3}` of size `2` in `permsWithCycles (Fin 4) 3`. -/
private theorem concreteCycle_fin_four_witnesses :
    Nontrivial (Fin 4) ∧
      #(permsWithCycles (Fin 4) 1) = 6 ∧ #(permsWithCycles (Fin 4) 2) = 11 ∧
      #(permsWithCycles (Fin 4) 3) = 6 ∧ #(permsWithCycles (Fin 4) 4) = 1 ∧
      #{π ∈ permsWithCycles (Fin 4) 2 |
          ConcreteCycle.singleton (0 : Fin 4) ∈ concreteCycles π} = 2 ∧
      #{π ∈ permsWithCycles (Fin 4) 2 |
          ConcreteCycle.ofIsCycle (Equiv.swap (0 : Fin 4) 1)
            (isCycle_swap (by decide)) ∈ concreteCycles π} = 1 ∧
      IsCycleIntersecting {π ∈ permsWithCycles (Fin 4) 2 |
          ConcreteCycle.singleton (0 : Fin 4) ∈ concreteCycles π} ∧
      permMatchingNum {π ∈ permsWithCycles (Fin 4) 2 |
          ConcreteCycle.singleton (0 : Fin 4) ∈ concreteCycles π} = 1 ∧
      IsPermMatching {Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3}
        (permsWithCycles (Fin 4) 3) ∧
      ¬ IsCycleIntersecting {Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3} ∧
      permMatchingNum {Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3} = 2 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  let star0 : Finset (Equiv.Perm (Fin 4)) :=
    {π ∈ permsWithCycles (Fin 4) 2 | ConcreteCycle.singleton (0 : Fin 4) ∈ concreteCycles π}
  have hstar_card : #star0 = 2 := by
    rw [card_permsWithCycles_mem (by decide), ConcreteCycle.support_singleton,
      Finset.card_singleton, Fintype.card_fin]; decide
  have hstar_int : IsCycleIntersecting star0 := fun _ h₁ _ h₂ ↦
    ⟨ConcreteCycle.singleton 0, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩⟩
  have hstar_num : permMatchingNum star0 = 1 := by
    have hle : permMatchingNum star0 ≤ 1 :=
      (permMatchingNum_le_one_iff_isCycleIntersecting (by decide)
        (Finset.filter_subset _ _)).mpr hstar_int
    have hne : star0 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
    have hpos : 0 < permMatchingNum star0 :=
      Nat.pos_of_ne_zero (permMatchingNum_eq_zero_iff.not.mpr hne)
    omega
  let pairH : Finset (Equiv.Perm (Fin 4)) := {Equiv.swap 0 1, Equiv.swap 2 3}
  have hne_swaps : (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 2 3 := by decide
  have hdisj_swaps : _root_.Disjoint (concreteCycles (Equiv.swap (0 : Fin 4) 1))
      (concreteCycles (Equiv.swap (2 : Fin 4) 3)) := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
    cases b with
    | singleton x =>
      have hx₁ := singleton_mem_concreteCycles_iff.mp hb₁
      have hx₂ := singleton_mem_concreteCycles_iff.mp hb₂
      fin_cases x <;> revert hx₁ hx₂ <;> decide
    | ofIsCycle c _ =>
      have hc₁ : c = Equiv.swap 0 1 := by
        have hm := ofIsCycle_mem_concreteCycles_iff.mp hb₁
        rwa [(isCycle_swap h01).cycleFactorsFinset_eq_singleton, Finset.mem_singleton] at hm
      have hc₂ : c = Equiv.swap 2 3 := by
        have hm := ofIsCycle_mem_concreteCycles_iff.mp hb₂
        rwa [(isCycle_swap h23).cycleFactorsFinset_eq_singleton, Finset.mem_singleton] at hm
      exact hne_swaps (hc₁.symm.trans hc₂)
  have hpair_sub : pairH ⊆ permsWithCycles (Fin 4) 3 := fun π hπ ↦ by
    rw [mem_permsWithCycles_iff, orbitCount_eq_card_parts_partition]
    rcases Finset.mem_insert.mp hπ with rfl | hπ2
    · rw [parts_partition_swap h01, Fintype.card_fin]; decide
    · rw [Finset.mem_singleton.mp hπ2, parts_partition_swap h23, Fintype.card_fin]; decide
  have hpair_match : IsPermMatching pairH (permsWithCycles (Fin 4) 3) :=
    isPermMatching_iff.mpr ⟨hpair_sub, fun π₁ h₁ π₂ h₂ hne ↦ by
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp h₂']; exact hdisj_swaps
      · rw [Finset.mem_singleton.mp h₁']; exact hdisj_swaps.symm
      · exact (hne ((Finset.mem_singleton.mp h₁').trans (Finset.mem_singleton.mp h₂').symm)).elim⟩
  have hpair_not_int : ¬ IsCycleIntersecting pairH := fun hint ↦
    (hint (Equiv.swap 0 1) (Finset.mem_insert_self _ _) (Equiv.swap 2 3)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).ne_empty
      (Finset.disjoint_iff_inter_eq_empty.mp hdisj_swaps)
  have hpair_num : permMatchingNum pairH = 2 :=
    le_antisymm (permMatchingNum_le_iff.mpr fun H hH ↦
        (Finset.card_le_card hH.1).trans_eq (Finset.card_pair hne_swaps))
      ((Finset.card_pair hne_swaps).symm.trans_le
        (le_permMatchingNum_of_isPermMatching ⟨Finset.Subset.rfl, hpair_match.2⟩))
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, hstar_card, ?_, hstar_int, hstar_num,
    hpair_match, hpair_not_int, hpair_num⟩
  · rw [card_permsWithCycles, Fintype.card_fin]; decide
  · rw [card_permsWithCycles, Fintype.card_fin]; decide
  · rw [card_permsWithCycles, Fintype.card_fin]; decide
  · rw [card_permsWithCycles, Fintype.card_fin]; decide
  · rw [card_permsWithCycles_mem (by decide), ConcreteCycle.support_ofIsCycle,
      card_supportFinset_swap h01, Fintype.card_fin]; decide

end PaperLib.Equiv.Perm

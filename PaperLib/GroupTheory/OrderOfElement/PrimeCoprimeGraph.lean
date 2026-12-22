module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Prime-Coprime Graphs of Groups

This module develops the foundational theory of the prime-coprime graph (also known as the
coprime order graph) `PaperLib.Group.primeCoprimeGraph G` of a group `G`, together with the set
`PaperLib.Group.primeIdentitySet G` of elements of order `1` or prime order:

1. **Prime-coprime graph (`PaperLib.Group.primeCoprimeGraph`)**: for any `[Group G]`, two distinct
   elements `u, v : G` are adjacent if and only if `gcd (orderOf u) (orderOf v)` is either `1` or
   a prime. Establishes identity adjacency, diameter-`2` connectedness
   (`PaperLib.Group.connected_primeCoprimeGraph`), and functorial graph isomorphisms from group
   isomorphisms (`PaperLib.MulEquiv.primeCoprimeGraphIso`).
2. **Prime-order and identity set (`PaperLib.Group.primeIdentitySet`)**: defines
   $P(G) = \{g \in G \mid \mathrm{ord}(g) = 1 \text{ or } \mathrm{ord}(g) \text{ is prime}\}$,
   connects it to prime factors of $|G|$ for finite groups, proves every element of $P(G)$ is a
   universal vertex of `primeCoprimeGraph G`
   (`PaperLib.Group.isUniversal_of_mem_primeIdentitySet`) and hence $P(G)$ induces a clique
   (`PaperLib.Group.isClique_primeCoprimeGraph_primeIdentitySet`).
3. **Completeness characterization (Adhikari–Banerjee)**: proves that `primeCoprimeGraph G = ⊤`
   if and only if every element of `G` belongs to `primeIdentitySet G`
   (`PaperLib.Group.primeCoprimeGraph_eq_top_iff`), and specializes to finite groups without
   elements of composite order (`PaperLib.Group.primeCoprimeGraph_eq_top_iff_no_composite_order`),
   alongside concrete nontrivial witnesses on `Multiplicative (ZMod 3)`, `Multiplicative (ZMod 4)`,
   and `Multiplicative (ZMod 6)`.

## Main declarations

- `PaperLib.Group.primeCoprimeGraph`, `PaperLib.Group.primeCoprimeGraph_def`,
  `PaperLib.Group.primeCoprimeGraph_adj`, `PaperLib.Group.primeCoprimeGraph_adj_one_left`,
  `PaperLib.Group.primeCoprimeGraph_adj_one_right`, `PaperLib.Group.connected_primeCoprimeGraph`.
- `PaperLib.MulEquiv.primeCoprimeGraphIso`, `PaperLib.MulEquiv.primeCoprimeGraphIso_apply`,
  `PaperLib.MulEquiv.primeCoprimeGraphIso_symm_apply`,
  `PaperLib.MulEquiv.primeCoprimeGraphIso_refl`, `PaperLib.MulEquiv.primeCoprimeGraphIso_symm`,
  `PaperLib.MulEquiv.primeCoprimeGraphIso_trans`.
- `PaperLib.Group.primeIdentitySet`, `PaperLib.Group.primeIdentitySet_def`,
  `PaperLib.Group.mem_primeIdentitySet_iff`, `PaperLib.Group.one_mem_primeIdentitySet`,
  `PaperLib.Group.mem_primeIdentitySet_iff_mem_primeFactors`,
  `PaperLib.Group.mem_primeIdentitySet_map_iff`,
  `PaperLib.Group.isUniversal_of_mem_primeIdentitySet`,
  `PaperLib.Group.isClique_primeCoprimeGraph_primeIdentitySet`.
- `PaperLib.Group.primeCoprimeGraph_eq_top_iff`,
  `PaperLib.Group.primeCoprimeGraph_eq_top_iff_no_composite_order`,
  `PaperLib.Group.primeCoprimeGraph_zmod_three_eq_top`,
  `PaperLib.Group.primeCoprimeGraph_zmod_four_ne_top`,
  `PaperLib.Group.mem_primeIdentitySet_zmod_six`,
  `PaperLib.Group.not_mem_primeIdentitySet_zmod_four`.

## References

* Ravi Ranjan, Shubh Narayan Singh, Surbhi Kumari, Shidra Jamil, *On the Independence Number of
  the Prime-Coprime Graph of a Finite Group*, arXiv:2604.18475 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.Group

/-! ### Prime-Coprime Graph Definition and Basic Properties -/

section PrimeCoprimeGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The **prime-coprime graph** (or **coprime order graph**) of a group `G`: distinct elements
`u, v : G` are adjacent if and only if `Nat.gcd (orderOf u) (orderOf v)` is either `1` or a prime.
-/
@[expose] def primeCoprimeGraph : SimpleGraph G where
  Adj u v :=
    u ≠ v ∧ (Nat.gcd (orderOf u) (orderOf v) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf v)))
  symm := ⟨fun u v h ↦ ⟨h.1.symm, Nat.gcd_comm (orderOf u) (orderOf v) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
/-- Definitional expansion of `PaperLib.Group.primeCoprimeGraph`. -/
lemma primeCoprimeGraph_def :
    primeCoprimeGraph G =
      { Adj := fun u v ↦ u ≠ v ∧
          (Nat.gcd (orderOf u) (orderOf v) = 1 ∨ Nat.Prime (Nat.gcd (orderOf u) (orderOf v)))
        symm := ⟨fun u v h ↦ ⟨h.1.symm, Nat.gcd_comm (orderOf u) (orderOf v) ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

-- `@[simp]` omitted so `primeCoprimeGraph_adj_one_left/right` remain in `simpNF`.
/-- Adjacency characterization of `PaperLib.Group.primeCoprimeGraph`. -/
@[grind =]
theorem primeCoprimeGraph_adj {u v : G} :
    (primeCoprimeGraph G).Adj u v ↔
      u ≠ v ∧ (Nat.gcd (orderOf u) (orderOf v) = 1 ∨
        Nat.Prime (Nat.gcd (orderOf u) (orderOf v))) :=
  Iff.rfl

/-- In `PaperLib.Group.primeCoprimeGraph G`, the identity `1` is adjacent to `u` if and only if
`u ≠ 1`. -/
@[simp, grind =]
theorem primeCoprimeGraph_adj_one_left {u : G} : (primeCoprimeGraph G).Adj 1 u ↔ u ≠ 1 := by
  simp [primeCoprimeGraph_adj, ne_comm]

/-- In `PaperLib.Group.primeCoprimeGraph G`, `u` is adjacent to the identity `1` if and only if
`u ≠ 1`. -/
@[simp, grind =]
theorem primeCoprimeGraph_adj_one_right {u : G} : (primeCoprimeGraph G).Adj u 1 ↔ u ≠ 1 := by
  simp [primeCoprimeGraph_adj]

variable (G) in
/-- The prime-coprime graph of any group `G` is connected (every element is reachable from `1` in
at most one step). -/
theorem connected_primeCoprimeGraph : (primeCoprimeGraph G).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hu : (primeCoprimeGraph G).Reachable u 1 := by
    by_cases h : u = 1
    · subst h; exact SimpleGraph.Reachable.refl 1
    · exact (primeCoprimeGraph_adj_one_right.mpr h).reachable
  have hv : (primeCoprimeGraph G).Reachable 1 v := by
    by_cases h : v = 1
    · subst h; exact SimpleGraph.Reachable.refl 1
    · exact (primeCoprimeGraph_adj_one_left.mpr h).reachable
  exact hu.trans hv

end PrimeCoprimeGraph

end PaperLib.Group

/-! ### Functorial Graph Isomorphisms from Group Isomorphisms -/

namespace PaperLib.MulEquiv

section GraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`PaperLib.Group.primeCoprimeGraph G` and `PaperLib.Group.primeCoprimeGraph H`. -/
@[expose] def primeCoprimeGraphIso (e : G ≃* H) :
    PaperLib.Group.primeCoprimeGraph G ≃g PaperLib.Group.primeCoprimeGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    have ho (x : G) : orderOf (e x) = orderOf x :=
      orderOf_injective e.toMonoidHom e.injective x
    simp only [_root_.MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      PaperLib.Group.primeCoprimeGraph_adj, ne_eq, e.injective.eq_iff, ho]

/-- Definitional expansion of `PaperLib.MulEquiv.primeCoprimeGraphIso`. -/
lemma primeCoprimeGraphIso_def (e : G ≃* H) :
    (primeCoprimeGraphIso e : G → H) = e := rfl

@[simp, grind =]
theorem primeCoprimeGraphIso_apply (e : G ≃* H) (x : G) : primeCoprimeGraphIso e x = e x := rfl

@[simp, grind =]
theorem primeCoprimeGraphIso_symm_apply (e : G ≃* H) (y : H) :
    (primeCoprimeGraphIso e).symm y = e.symm y := rfl

@[simp]
theorem primeCoprimeGraphIso_refl :
    primeCoprimeGraphIso (_root_.MulEquiv.refl G) = SimpleGraph.Iso.refl := rfl

@[simp]
theorem primeCoprimeGraphIso_symm (e : G ≃* H) :
    primeCoprimeGraphIso e.symm = (primeCoprimeGraphIso e).symm := rfl

@[simp]
theorem primeCoprimeGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    primeCoprimeGraphIso (e₁.trans e₂) =
      (primeCoprimeGraphIso e₁).trans (primeCoprimeGraphIso e₂) := rfl

end GraphIso

end PaperLib.MulEquiv

namespace PaperLib.Group

/-! ### The Prime-Order and Identity Set `P(G)` and Completeness -/

section PrimeIdentityAndCompleteness

variable {G H : Type*} [Group G] [Group H]

variable (G) in
/-- The set `P(G)` of elements of `G` whose order is `1` or prime. -/
@[expose] def primeIdentitySet : Set G := {g : G | orderOf g = 1 ∨ Nat.Prime (orderOf g)}

variable (G) in
/-- Definitional expansion of `PaperLib.Group.primeIdentitySet`. -/
lemma primeIdentitySet_def :
    primeIdentitySet G = {g : G | orderOf g = 1 ∨ Nat.Prime (orderOf g)} := rfl

-- `@[simp]` omitted so `one_mem_primeIdentitySet` and `mem_primeIdentitySet_map_iff` stay in
-- `simpNF`.
/-- Membership characterization for `PaperLib.Group.primeIdentitySet`. -/
@[grind =]
theorem mem_primeIdentitySet_iff {g : G} :
    g ∈ primeIdentitySet G ↔ orderOf g = 1 ∨ Nat.Prime (orderOf g) :=
  Iff.rfl

/-- The identity element belongs to `PaperLib.Group.primeIdentitySet G`. -/
@[simp]
theorem one_mem_primeIdentitySet : (1 : G) ∈ primeIdentitySet G := Or.inl orderOf_one

/-- For a finite group `G`, an element lies in `primeIdentitySet G` if and only if its order is `1`
or belongs to the prime factors of `Nat.card G`. -/
theorem mem_primeIdentitySet_iff_mem_primeFactors [Finite G] {g : G} :
    g ∈ primeIdentitySet G ↔ orderOf g = 1 ∨ orderOf g ∈ (Nat.card G).primeFactors := by
  refine or_congr_right ⟨fun hp ↦ ?_, Nat.prime_of_mem_primeFactors⟩
  exact Nat.mem_primeFactors.mpr ⟨hp, orderOf_dvd_natCard g, Nat.card_pos.ne'⟩

/-- Group isomorphisms preserve membership in `PaperLib.Group.primeIdentitySet`. -/
@[simp]
theorem mem_primeIdentitySet_map_iff (e : G ≃* H) {g : G} :
    e g ∈ primeIdentitySet H ↔ g ∈ primeIdentitySet G := by
  have ho : orderOf (e g) = orderOf g := orderOf_injective e.toMonoidHom e.injective g
  simp only [mem_primeIdentitySet_iff, ho]

/-- Every element of `PaperLib.Group.primeIdentitySet G` is a universal (dominating) vertex of
`PaperLib.Group.primeCoprimeGraph G`. -/
theorem isUniversal_of_mem_primeIdentitySet {g : G} (hg : g ∈ primeIdentitySet G) :
    (primeCoprimeGraph G).IsUniversal g := by
  intro v hne
  refine ⟨hne, ?_⟩
  rcases hg with h1 | hp
  · left; simp [h1]
  · have hdvd : Nat.gcd (orderOf g) (orderOf v) ∣ orderOf g := Nat.gcd_dvd_left _ _
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact hp)

/-- The set `PaperLib.Group.primeIdentitySet G` induces a clique in
`PaperLib.Group.primeCoprimeGraph G`. -/
theorem isClique_primeCoprimeGraph_primeIdentitySet :
    (primeCoprimeGraph G).IsClique (primeIdentitySet G) :=
  fun _ hu _ _ hne ↦ isUniversal_of_mem_primeIdentitySet hu hne

/-- **Completeness criterion for the prime-coprime graph**: `PaperLib.Group.primeCoprimeGraph G` is
complete if and only if every element of `G` has order `1` or prime order. -/
theorem primeCoprimeGraph_eq_top_iff :
    primeCoprimeGraph G = ⊤ ↔ ∀ g : G, g ∈ primeIdentitySet G := by
  refine ⟨fun htop g ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hsq : g ^ 2 = 1
    · by_cases hg1 : g = 1
      · exact hg1 ▸ one_mem_primeIdentitySet
      · exact Or.inr (by rw [orderOf_eq_prime hsq hg1]; exact Nat.prime_two)
    · have hne : g ≠ g⁻¹ := fun hinv ↦
        hsq (by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel g)
      have hadj : (primeCoprimeGraph G).Adj g g⁻¹ := by rw [htop]; exact hne
      simpa [mem_primeIdentitySet_iff, orderOf_inv] using hadj.2
  · ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun hne ↦ isUniversal_of_mem_primeIdentitySet (hall u) hne⟩

/-- **Adhikari–Banerjee Completeness Theorem**: for any finite group `G`,
`PaperLib.Group.primeCoprimeGraph G` is complete if and only if `G` contains no element of
composite order. -/
theorem primeCoprimeGraph_eq_top_iff_no_composite_order [Finite G] :
    primeCoprimeGraph G = ⊤ ↔ ∀ g : G, ¬ (1 < orderOf g ∧ ¬ Nat.Prime (orderOf g)) := by
  rw [primeCoprimeGraph_eq_top_iff]
  refine forall_congr' fun g ↦ ?_
  have hpos : 0 < orderOf g := orderOf_pos g
  rw [mem_primeIdentitySet_iff]
  constructor
  · rintro (h1 | hp) ⟨hlt, hnp⟩
    · omega
    · exact hnp hp
  · intro h
    by_cases h1 : orderOf g = 1
    · exact Or.inl h1
    · exact Or.inr (by_contra fun hnp ↦ h ⟨by omega, hnp⟩)

end PrimeIdentityAndCompleteness

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma orderOf_multiplicative_ofAdd_zmod {n : ℕ} [NeZero n] (k : ZMod n) :
    orderOf (Multiplicative.ofAdd k) = n / Nat.gcd n k.val := by
  change addOrderOf k = n / Nat.gcd n k.val
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact ZMod.addOrderOf_coe k.val (NeZero.ne n)

/-- `PaperLib.Group.primeCoprimeGraph (Multiplicative (ZMod 3))` is complete, since every nonzero
element of $\mathbb{Z}/3\mathbb{Z}$ has prime order `3`. -/
theorem primeCoprimeGraph_zmod_three_eq_top :
    primeCoprimeGraph (Multiplicative (ZMod 3)) = ⊤ := by
  rw [primeCoprimeGraph_eq_top_iff]
  intro g
  rcases Multiplicative.ofAdd.surjective g with ⟨k, rfl⟩
  rw [mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
  fin_cases k <;> decide

/-- `PaperLib.Group.primeCoprimeGraph (Multiplicative (ZMod 4))` is not complete, as elements of
order `4` are non-adjacent to their inverses. -/
theorem primeCoprimeGraph_zmod_four_ne_top :
    primeCoprimeGraph (Multiplicative (ZMod 4)) ≠ ⊤ := by
  intro htop
  have hadj : (primeCoprimeGraph (Multiplicative (ZMod 4))).Adj
      (Multiplicative.ofAdd (1 : ZMod 4)) (Multiplicative.ofAdd (3 : ZMod 4)) := by
    rw [htop]
    decide
  rw [primeCoprimeGraph_adj, orderOf_multiplicative_ofAdd_zmod,
    orderOf_multiplicative_ofAdd_zmod] at hadj
  revert hadj
  decide

/-- In `Multiplicative (ZMod 6)`, `ofAdd 2` has prime order `3` and hence belongs to
`PaperLib.Group.primeIdentitySet`. -/
theorem mem_primeIdentitySet_zmod_six :
    Multiplicative.ofAdd (2 : ZMod 6) ∈ primeIdentitySet (Multiplicative (ZMod 6)) := by
  rw [mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
  decide

/-- In `Multiplicative (ZMod 4)`, `ofAdd 1` has composite order `4` and hence does not belong to
`PaperLib.Group.primeIdentitySet`. -/
theorem not_mem_primeIdentitySet_zmod_four :
    Multiplicative.ofAdd (1 : ZMod 4) ∉ primeIdentitySet (Multiplicative (ZMod 4)) := by
  rw [mem_primeIdentitySet_iff, orderOf_multiplicative_ofAdd_zmod]
  decide

end Witnesses

end PaperLib.Group

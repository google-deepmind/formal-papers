module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian.Perm

import Mathlib.GroupTheory.Perm.Basic

/-!
# Permutation Cycle Merging and Four-Cycle Splicing

Permutation cycle merging and 4-cycle splicing for simple graphs, bridging `Equiv.Perm.IsCycleOn`
and `List.formPerm` with `SimpleGraph.IsHamiltonian`.

## Main declarations

- **Permutation splicing**: `Equiv.Perm.mul_swap_apply_left`, `Equiv.Perm.mul_swap_apply_right`,
  `Equiv.Perm.mul_swap_apply_mem_left`, `Equiv.Perm.mul_swap_apply_mem_right`,
  `Equiv.Perm.mul_swap_apply_notMem`, `Equiv.Perm.mul_swap_support_subset`,
  `Equiv.Perm.isCycleOn_mul_swap_of_disjoint`,
  `Equiv.Perm.isCycleOn_mul_swap_of_disjoint_support`, `Equiv.Perm.isCycle_mul_swap_of_disjoint`.
- **Cycle factors & lists**: `SimpleGraph.IsCycleFactorOn`, `SimpleGraph.HasCycleEdge`,
  `SimpleGraph.isCycleFactorOn_formPerm_of_list`, `SimpleGraph.hasCycleEdge_formPerm_of_mem_zip`,
  `SimpleGraph.hasCycleEdge_formPerm_of_mem_zip_rotate`,
  `SimpleGraph.IsCycleFactorOn.isHamiltonian`.
- **Four-cycle merging**: `SimpleGraph.mergePerm`, `SimpleGraph.IsCycleFactorOn.merge`,
  `SimpleGraph.exists_isCycleFactorOn_union_of_fourCycle`, and edge-preservation lemmas.
- **Witnesses**: `SimpleGraph.triangularPrismSixGraph`,
  `SimpleGraph.isHamiltonian_triangularPrismSixGraph`,
  `SimpleGraph.not_isCycleFactorOn_mergePerm_overlap_fin4`, `SimpleGraph.barbellTwoTrianglesGraph`,
  `SimpleGraph.not_isHamiltonian_and_mergePerm_barbellTwoTrianglesGraph`.

## References

* Lorenzo Mella, *A solution to the 7-prince's tour problem*, arXiv:2307.16868 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm
section MulSwap
variable {V : Type*} [DecidableEq V]

/-- Splicing `(τ₁ * τ₂) * swap u₁ v₂` maps `u₁` to `τ₂ v₂`. -/
theorem mul_swap_apply_left {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (h₂ : τ₂.IsCycleOn (S₂ : Set V)) (hfix₁ : ∀ x ∉ S₁, τ₁ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hv₂ : v₂ ∈ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂) u₁ = τ₂ v₂ := by
  simp [mul_apply, hfix₁ _ (Finset.disjoint_right.mp hdisj (h₂.apply_mem_iff.mpr hv₂))]

/-- Splicing `(τ₁ * τ₂) * swap u₁ v₂` maps `v₂` to `τ₁ u₁`. -/
theorem mul_swap_apply_right {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (hfix₂ : ∀ x ∉ S₂, τ₂ x = x) (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂) v₂ = τ₁ u₁ := by
  simp [mul_apply, hfix₂ _ (Finset.disjoint_left.mp hdisj hu₁)]

/-- On `S₁ \ {u₁}`, `(τ₁ * τ₂) * swap u₁ v₂` agrees with `τ₁`. -/
theorem mul_swap_apply_mem_left {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ x : V}
    (hfix₂ : ∀ x ∉ S₂, τ₂ x = x) (hdisj : _root_.Disjoint S₁ S₂) (hv₂ : v₂ ∈ S₂)
    (hx : x ∈ S₁) (hxu : x ≠ u₁) : ((τ₁ * τ₂) * Equiv.swap u₁ v₂) x = τ₁ x := by
  have hxv : x ≠ v₂ := fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hv₂)
  simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv,
    hfix₂ _ (Finset.disjoint_left.mp hdisj hx)]

/-- On `S₂ \ {v₂}`, `(τ₁ * τ₂) * swap u₁ v₂` agrees with `τ₂`. -/
theorem mul_swap_apply_mem_right {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ x : V}
    (h₂ : τ₂.IsCycleOn (S₂ : Set V)) (hfix₁ : ∀ x ∉ S₁, τ₁ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hx : x ∈ S₂) (hxv : x ≠ v₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂) x = τ₂ x := by
  have hxu : x ≠ u₁ := fun h ↦ Finset.disjoint_right.mp hdisj hx (h ▸ hu₁)
  simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv,
    hfix₁ _ (Finset.disjoint_right.mp hdisj (h₂.apply_mem_iff.mpr hx))]

/-- Outside `S₁ ∪ S₂`, `(τ₁ * τ₂) * swap u₁ v₂` acts as the identity. -/
theorem mul_swap_apply_notMem {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ x : V}
    (hfix₁ : ∀ x ∉ S₁, τ₁ x = x) (hfix₂ : ∀ x ∉ S₂, τ₂ x = x)
    (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) (hx : x ∉ S₁ ∪ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂) x = x := by
  rw [Finset.mem_union, not_or] at hx
  have hxu : x ≠ u₁ := fun h ↦ hx.1 (h ▸ hu₁)
  have hxv : x ≠ v₂ := fun h ↦ hx.2 (h ▸ hv₂)
  simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv, hfix₂ _ hx.2, hfix₁ _ hx.1]

/-- Support of `(τ₁ * τ₂) * swap u₁ v₂` is contained in `S₁ ∪ S₂`. -/
theorem mul_swap_support_subset [Fintype V] {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (hsupp₁ : τ₁.supportFinset ⊆ S₁) (hsupp₂ : τ₂.supportFinset ⊆ S₂) (hu₁ : u₁ ∈ S₁)
      (hv₂ : v₂ ∈ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂).supportFinset ⊆ S₁ ∪ S₂ := fun _ hx ↦ by
  by_contra hnot; exact (mem_supportFinset_iff.mp hx) (mul_swap_apply_notMem
    (fun _ h ↦ notMem_supportFinset_iff.mp fun hm ↦ h (hsupp₁ hm))
    (fun _ h ↦ notMem_supportFinset_iff.mp fun hm ↦ h (hsupp₂ hm)) hu₁ hv₂ hnot)

private lemma mul_swap_pow_right {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (h₁ : τ₁.IsCycleOn (S₁ : Set V)) (hfix₂ : ∀ x ∉ S₂, τ₂ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    ∀ k : ℕ, 1 ≤ k → k ≤ S₁.card → (((τ₁ * τ₂) * Equiv.swap u₁ v₂) ^ k) v₂ = (τ₁ ^ k) u₁
  | 0, hk, _ => by omega
  | 1, _, _ => by simp [mul_swap_apply_right hfix₂ hdisj hu₁]
  | k + 2, _, _ => by
    have hne : (τ₁ ^ (k + 1)) u₁ ≠ u₁ := by
      rw [ne_eq, h₁.pow_apply_eq hu₁]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [pow_succ', mul_apply, mul_swap_pow_right h₁ hfix₂ hdisj hu₁ hv₂ (k + 1) (by omega)
      (by omega), mul_swap_apply_mem_left hfix₂ hdisj hv₂
      (by simpa using Set.MapsTo.perm_pow h₁.1.1 (k + 1) hu₁) hne, ← mul_apply, ← pow_succ']

private lemma mul_swap_pow_left {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (h₂ : τ₂.IsCycleOn (S₂ : Set V)) (hfix₁ : ∀ x ∉ S₁, τ₁ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    ∀ k : ℕ, 1 ≤ k → k ≤ S₂.card → (((τ₁ * τ₂) * Equiv.swap u₁ v₂) ^ k) u₁ = (τ₂ ^ k) v₂
  | 0, hk, _ => by omega
  | 1, _, _ => by simp [mul_swap_apply_left h₂ hfix₁ hdisj hv₂]
  | k + 2, _, _ => by
    have hne : (τ₂ ^ (k + 1)) v₂ ≠ v₂ := by
      rw [ne_eq, h₂.pow_apply_eq hv₂]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [pow_succ', mul_apply, mul_swap_pow_left h₂ hfix₁ hdisj hu₁ hv₂ (k + 1) (by omega)
      (by omega), mul_swap_apply_mem_right h₂ hfix₁ hdisj hu₁
      (by simpa using Set.MapsTo.perm_pow h₂.1.1 (k + 1) hv₂) hne, ← mul_apply, ← pow_succ']

/-- Splicing two vertex-disjoint cycles `τ₁` on `S₁` and `τ₂` on `S₂` via `Equiv.swap u₁ v₂`
produces a single cycle on `S₁ ∪ S₂`. -/
theorem isCycleOn_mul_swap_of_disjoint {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (h₁ : τ₁.IsCycleOn (S₁ : Set V)) (h₂ : τ₂.IsCycleOn (S₂ : Set V))
    (hfix₁ : ∀ x ∉ S₁, τ₁ x = x) (hfix₂ : ∀ x ∉ S₂, τ₂ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂).IsCycleOn ((S₁ ∪ S₂ : Finset V) : Set V) := by
  let τ := (τ₁ * τ₂) * Equiv.swap u₁ v₂
  have hlink : τ.SameCycle u₁ v₂ := ⟨(S₂.card : ℤ), by
    rw [zpow_natCast, mul_swap_pow_left h₂ hfix₁ hdisj hu₁ hv₂ S₂.card
      (Finset.card_pos.mpr ⟨v₂, hv₂⟩) le_rfl, h₂.pow_card_apply hv₂]⟩
  have hreach : ∀ x ∈ S₁ ∪ S₂, τ.SameCycle u₁ x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · obtain ⟨k, hk_lt, rfl⟩ := h₁.exists_pow_eq hu₁ hx₁
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact SameCycle.rfl
      · exact hlink.trans ⟨(k : ℤ), by
          rw [zpow_natCast, mul_swap_pow_right h₁ hfix₂ hdisj hu₁ hv₂ k hk_pos hk_lt.le]⟩
    · obtain ⟨k, hk_lt, rfl⟩ := h₂.exists_pow_eq hv₂ hx₂
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hlink
      · exact ⟨(k : ℤ), by
          rw [zpow_natCast, mul_swap_pow_left h₂ hfix₁ hdisj hu₁ hv₂ k hk_pos hk_lt.le]⟩
  refine ⟨τ.bijOn fun x ↦ ⟨fun hx ↦ by
    by_contra hnot; exact hnot ((mul_swap_apply_notMem hfix₁ hfix₂ hu₁ hv₂ hnot) ▸ hx),
    fun hx ↦ ?_⟩, fun x hx y hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂ <;>
    rw [Finset.mem_coe, Finset.mem_union]
  · by_cases hxu : x = u₁
    · subst hxu; rw [mul_swap_apply_left h₂ hfix₁ hdisj hv₂]
      exact Or.inr (h₂.apply_mem_iff.mpr hv₂)
    · rw [mul_swap_apply_mem_left hfix₂ hdisj hv₂ hx₁ hxu]
      exact Or.inl (h₁.apply_mem_iff.mpr hx₁)
  · by_cases hxv : x = v₂
    · subst hxv; rw [mul_swap_apply_right hfix₂ hdisj hu₁]
      exact Or.inl (h₁.apply_mem_iff.mpr hu₁)
    · rw [mul_swap_apply_mem_right h₂ hfix₁ hdisj hu₁ hx₂ hxv]
      exact Or.inr (h₂.apply_mem_iff.mpr hx₂)

/-- Support-based variant of `Equiv.Perm.isCycleOn_mul_swap_of_disjoint`. -/
theorem isCycleOn_mul_swap_of_disjoint_support [Fintype V] {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V}
    {u₁ v₂ : V} (h₁ : τ₁.IsCycleOn (S₁ : Set V)) (h₂ : τ₂.IsCycleOn (S₂ : Set V))
    (hsupp₁ : τ₁.supportFinset ⊆ S₁) (hsupp₂ : τ₂.supportFinset ⊆ S₂)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂).IsCycleOn ((S₁ ∪ S₂ : Finset V) : Set V) :=
  isCycleOn_mul_swap_of_disjoint h₁ h₂ (fun _ h ↦ notMem_supportFinset_iff.mp fun hm ↦
    h (hsupp₁ hm))
    (fun _ h ↦ notMem_supportFinset_iff.mp fun hm ↦ h (hsupp₂ hm)) hdisj hu₁ hv₂

/-- Splicing two vertex-disjoint cycles produces a single cycle permutation `IsCycle`. -/
theorem isCycle_mul_swap_of_disjoint {τ₁ τ₂ : Perm V} {S₁ S₂ : Finset V} {u₁ v₂ : V}
    (h₁ : τ₁.IsCycleOn (S₁ : Set V)) (h₂ : τ₂.IsCycleOn (S₂ : Set V))
    (hfix₁ : ∀ x ∉ S₁, τ₁ x = x) (hfix₂ : ∀ x ∉ S₂, τ₂ x = x)
    (hdisj : _root_.Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    ((τ₁ * τ₂) * Equiv.swap u₁ v₂).IsCycle := by
  refine isCycle_iff_exists_isCycleOn.mpr ⟨((S₁ ∪ S₂ : Finset V) : Set V),
    ⟨u₁, by simp [hu₁], v₂, by simp [hv₂], fun h ↦ Finset.disjoint_left.mp hdisj hu₁ (h ▸ hv₂)⟩,
    isCycleOn_mul_swap_of_disjoint h₁ h₂ hfix₁ hfix₂ hdisj hu₁ hv₂, fun x hx ↦ ?_⟩
  by_contra hnot; exact hx (mul_swap_apply_notMem hfix₁ hfix₂ hu₁ hv₂ hnot)

end MulSwap
end Equiv.Perm

namespace SimpleGraph
section CycleFactors
variable {V : Type*}

/-- A permutation `σ` is a *cycle factor* of `G` on `S : Finset V` if `σ` is a single cycle on
`S`, fixes vertices outside `S`, and sends every `v ∈ S` to a neighbor in `G`. -/
def IsCycleFactorOn (G : SimpleGraph V) (S : Finset V) (σ : Equiv.Perm V) : Prop :=
  σ.IsCycleOn (S : Set V) ∧ (∀ v, v ∉ S → σ v = v) ∧ ∀ v ∈ S, G.Adj v (σ v)

/-- Definitional unfolding of `SimpleGraph.IsCycleFactorOn`. -/
theorem isCycleFactorOn_def (G : SimpleGraph V) (S : Finset V) (σ : Equiv.Perm V) :
    G.IsCycleFactorOn S σ =
      (σ.IsCycleOn (S : Set V) ∧ (∀ v, v ∉ S → σ v = v) ∧ ∀ v ∈ S, G.Adj v (σ v)) := by rfl

/-- Logical equivalence unfolding `SimpleGraph.IsCycleFactorOn`. -/
theorem isCycleFactorOn_iff {G : SimpleGraph V} {S : Finset V} {σ : Equiv.Perm V} :
    G.IsCycleFactorOn S σ ↔
      σ.IsCycleOn (S : Set V) ∧ (∀ v, v ∉ S → σ v = v) ∧ ∀ v ∈ S, G.Adj v (σ v) := by rfl

/-- Support-inclusion formulation of `SimpleGraph.IsCycleFactorOn` on finite graphs. -/
theorem isCycleFactorOn_iff_support [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (σ : Equiv.Perm V) :
    G.IsCycleFactorOn S σ ↔
      σ.IsCycleOn (S : Set V) ∧ σ.supportFinset ⊆ S ∧ ∀ v ∈ S, G.Adj v (σ v) := by
  simp only [isCycleFactorOn_iff, Finset.subset_iff, Equiv.Perm.mem_supportFinset_iff]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun x hx ↦ not_imp_comm.mp (h₂ x) hx, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun x hx ↦ Classical.byContradiction fun h ↦ hx (h₂ h), h₃⟩⟩

/-- Undirected *cycle edge* relation `σ a = b ∨ σ b = a`. -/
def HasCycleEdge (σ : Equiv.Perm V) (a b : V) : Prop := σ a = b ∨ σ b = a

/-- Definitional unfolding of `SimpleGraph.HasCycleEdge`. -/
theorem hasCycleEdge_def (σ : Equiv.Perm V) (a b : V) :
    HasCycleEdge σ a b = (σ a = b ∨ σ b = a) := by rfl

/-- Logical equivalence unfolding `SimpleGraph.HasCycleEdge`. -/
@[simp, grind =] theorem hasCycleEdge_iff {σ : Equiv.Perm V} {a b : V} :
    HasCycleEdge σ a b ↔ σ a = b ∨ σ b = a := by rfl

/-- Symmetry of `SimpleGraph.HasCycleEdge`. -/
@[symm] theorem HasCycleEdge.symm {σ : Equiv.Perm V} {a b : V} (h : HasCycleEdge σ a b) :
    HasCycleEdge σ b a := hasCycleEdge_iff.mpr (Or.symm (hasCycleEdge_iff.mp h))

/-- Equivalence commuting the endpoints of `SimpleGraph.HasCycleEdge`. -/
theorem hasCycleEdge_symm (σ : Equiv.Perm V) (a b : V) :
    HasCycleEdge σ a b ↔ HasCycleEdge σ b a := ⟨HasCycleEdge.symm, HasCycleEdge.symm⟩

/-- Inverting a permutation preserves `SimpleGraph.HasCycleEdge`. -/
theorem hasCycleEdge_inv (σ : Equiv.Perm V) (a b : V) :
    HasCycleEdge σ⁻¹ a b ↔ HasCycleEdge σ a b := by
  rw [hasCycleEdge_iff, hasCycleEdge_iff, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq,
    eq_comm (a := a), eq_comm (a := b)]; exact or_comm

section BasicAPI
variable {G : SimpleGraph V} {S : Finset V} {σ : Equiv.Perm V}

/-- A cycle factor acts as a single cycle on `S`. -/
theorem IsCycleFactorOn.isCycleOn (h : G.IsCycleFactorOn S σ) : σ.IsCycleOn (S : Set V) :=
  (isCycleFactorOn_iff.mp h).1

/-- A cycle factor on `S` fixes every vertex outside `S`. -/
theorem IsCycleFactorOn.apply_eq_of_notMem (h : G.IsCycleFactorOn S σ) {v : V} (hv : v ∉ S) :
    σ v = v := (isCycleFactorOn_iff.mp h).2.1 v hv

/-- On a finite vertex type, the support of a cycle factor on `S` lies in `S`. -/
theorem IsCycleFactorOn.support_subset [Fintype V] [DecidableEq V] (h : G.IsCycleFactorOn S σ) :
    σ.supportFinset ⊆ S := fun _ hv ↦ by
  by_contra hnot; exact (Equiv.Perm.mem_supportFinset_iff.mp hv) (h.apply_eq_of_notMem hnot)

/-- Every vertex `v ∈ S` is adjacent in `G` to `σ v`. -/
theorem IsCycleFactorOn.adj (h : G.IsCycleFactorOn S σ) {v : V} (hv : v ∈ S) : G.Adj v (σ v) :=
  (isCycleFactorOn_iff.mp h).2.2 v hv

/-- Membership in `S` is invariant under `σ`. -/
theorem IsCycleFactorOn.apply_mem_iff (h : G.IsCycleFactorOn S σ) {v : V} : σ v ∈ S ↔ v ∈ S :=
  h.isCycleOn.apply_mem_iff

/-- Membership in `S` is invariant under `σ⁻¹`. -/
theorem IsCycleFactorOn.symm_apply_mem_iff (h : G.IsCycleFactorOn S σ) {v : V} :
    σ⁻¹ v ∈ S ↔ v ∈ S := by simpa using h.isCycleOn.inv.apply_mem_iff (x := v)

/-- Every vertex `v ∈ S` has `σ v ≠ v`. -/
theorem IsCycleFactorOn.apply_ne_self (h : G.IsCycleFactorOn S σ) {v : V} (hv : v ∈ S) :
    σ v ≠ v := (G.ne_of_adj (h.adj hv)).symm

/-- Inverting a cycle factor yields a cycle factor on the same set `S`. -/
theorem IsCycleFactorOn.inv (h : G.IsCycleFactorOn S σ) : G.IsCycleFactorOn S σ⁻¹ := by
  refine isCycleFactorOn_iff.mpr ⟨h.isCycleOn.inv, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Equiv.Perm.inv_eq_iff_eq]; exact (h.apply_eq_of_notMem hv).symm
  · simpa using (h.adj (h.symm_apply_mem_iff.mpr hv)).symm

/-- Any nonempty cycle factor covers at least two vertices. -/
theorem IsCycleFactorOn.two_le_card (h : G.IsCycleFactorOn S σ) (hne : S.Nonempty) : 2 ≤ S.card :=
  have ⟨v, hv⟩ := hne
  Finset.one_lt_card.mpr ⟨v, hv, σ v, h.apply_mem_iff.mpr hv, (h.apply_ne_self hv).symm⟩

/-- Any cycle edge incident to `a ∈ S` has its other endpoint in `S`. -/
theorem IsCycleFactorOn.mem_of_hasCycleEdge_left (h : G.IsCycleFactorOn S σ) {a b : V}
    (ha : a ∈ S) (hab : HasCycleEdge σ a b) : b ∈ S := by
  rcases hasCycleEdge_iff.mp hab with rfl | rfl
  exacts [h.apply_mem_iff.mpr ha, h.apply_mem_iff.mp ha]

/-- Every cycle edge of a cycle factor on `S` with `a ∈ S` is an edge of `G`. -/
theorem IsCycleFactorOn.adj_of_hasCycleEdge (h : G.IsCycleFactorOn S σ) {a b : V} (ha : a ∈ S)
    (hab : HasCycleEdge σ a b) : G.Adj a b := by
  rcases hasCycleEdge_iff.mp hab with rfl | rfl
  exacts [h.adj ha, (h.adj (h.apply_mem_iff.mp ha)).symm]

/-- Any nonempty cycle factor permutation is a single cycle `Equiv.Perm.IsCycle`. -/
theorem IsCycleFactorOn.isCycle (h : G.IsCycleFactorOn S σ) (hne : S.Nonempty) : σ.IsCycle := by
  refine Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr ⟨(S : Set V),
    Finset.one_lt_card.mp (h.two_le_card hne), h.isCycleOn, fun x hx ↦ ?_⟩
  by_contra hnot; exact hx (h.apply_eq_of_notMem hnot)

/-- A spanning cycle factor yields a single-cycle permutation traversing `G`. -/
theorem IsCycleFactorOn.exists_isCycle_perm [Fintype V] (h : G.IsCycleFactorOn Finset.univ σ)
    (hcard : 2 ≤ Fintype.card V) : ∃ τ : Equiv.Perm V, τ.IsCycle ∧ ∀ v, G.Adj v (τ v) :=
  ⟨σ, h.isCycle (by rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega),
    fun v ↦ h.adj (Finset.mem_univ v)⟩

/-- A spanning cycle factor on `3 ≤ Fintype.card V` certifies that `G` is Hamiltonian. -/
theorem IsCycleFactorOn.isHamiltonian [Fintype V] [DecidableEq V]
    (h : G.IsCycleFactorOn Finset.univ σ) (hcard : 3 ≤ Fintype.card V) : G.IsHamiltonian :=
  have ⟨_, hτ, hadj⟩ := h.exists_isCycle_perm (by omega)
  IsHamiltonian.of_perm hτ hadj hcard

end BasicAPI
end CycleFactors

section ListFormPerm
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- A duplicate-free list with cyclic edges in `G` induces a cycle factor via `List.formPerm`. -/
theorem isCycleFactorOn_formPerm_of_list {l : List V} (hl : l.Nodup)
    (hadj : ∀ (i : ℕ) (hi : i < l.length),
      G.Adj l[i] (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))) :
    G.IsCycleFactorOn l.toFinset l.formPerm := by
  refine isCycleFactorOn_iff.mpr ⟨?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · convert hl.isCycleOn_formPerm using 1; ext x; simp
  · exact List.formPerm_apply_of_notMem (by simpa using hv)
  · rw [List.mem_toFinset] at hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [List.formPerm_apply_getElem l hl i hi]; exact hadj i hi

/-- Consecutive pairs in `l.zip l.tail` form cycle edges of `l.formPerm`. -/
theorem hasCycleEdge_formPerm_of_mem_zip {l : List V} (hl : l.Nodup) {a b : V}
    (hmem : (a, b) ∈ l.zip l.tail) : HasCycleEdge l.formPerm a b := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hit : i < l.tail.length := by
    rw [List.length_zip] at hi; exact lt_of_lt_of_le hi (min_le_right _ _)
  have hi1 : i + 1 < l.length := by rw [List.length_tail] at hit; omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [List.getElem_zip] using hget :
    (l[i], l.tail[i]) = (a, b))
  rw [show l.tail[i] = l[i + 1] by simp [List.getElem_tail], hasCycleEdge_iff]
  exact Or.inl (List.formPerm_apply_lt_getElem l hl i hi1)

/-- Consecutive cyclic pairs in `l.zip (l.rotate 1)` form cycle edges of `l.formPerm`. -/
theorem hasCycleEdge_formPerm_of_mem_zip_rotate {l : List V} (hl : l.Nodup) {a b : V}
    (hmem : (a, b) ∈ l.zip (l.rotate 1)) : HasCycleEdge l.formPerm a b := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hil : i < l.length := by
    rw [List.length_zip] at hi; exact lt_of_lt_of_le hi (min_le_left _ _)
  have hir : i < (l.rotate 1).length := by simpa using hil
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [List.getElem_zip] using hget :
    (l[i], (l.rotate 1)[i]) = (a, b))
  have hrot : (l.rotate 1)[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hil)) := by
    simp [List.getElem_rotate]
  rw [hrot, hasCycleEdge_iff]; exact Or.inl (List.formPerm_apply_getElem l hl i hil)

/-- Index characterization of `HasCycleEdge l.formPerm a b` for `a ∈ l`. -/
theorem hasCycleEdge_formPerm_iff_getElem {l : List V} (hl : l.Nodup) {a b : V} (ha : a ∈ l) :
    HasCycleEdge l.formPerm a b ↔ ∃ (i : ℕ) (hi : i < l.length),
      (l[i] = a ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = b) ∨
        (l[i] = b ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = a) := by
  refine ⟨fun hab ↦ ?_, ?_⟩
  · rcases hasCycleEdge_iff.mp hab with hfab | hfba
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨i, hi, Or.inl ⟨rfl, by rw [← hfab, List.formPerm_apply_getElem l hl i hi]⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.formPerm_mem_iff_mem.mp (hfba.symm ▸ ha))
      exact ⟨i, hi, Or.inr ⟨rfl, by rw [← hfba, List.formPerm_apply_getElem l hl i hi]⟩⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [hasCycleEdge_iff]
    exacts [Or.inl (List.formPerm_apply_getElem l hl i hi),
      Or.inr (List.formPerm_apply_getElem l hl i hi)]

/-- Membership characterization of `HasCycleEdge l.formPerm a b` via `l.zip (l.rotate 1)`. -/
theorem hasCycleEdge_formPerm_iff_mem_zip_rotate {l : List V} (hl : l.Nodup) {a b : V}
    (ha : a ∈ l) :
    HasCycleEdge l.formPerm a b ↔ (a, b) ∈ l.zip (l.rotate 1) ∨ (b, a) ∈ l.zip (l.rotate 1) := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (hasCycleEdge_formPerm_of_mem_zip_rotate hl)
    fun h' ↦ (hasCycleEdge_formPerm_of_mem_zip_rotate hl h').symm⟩
  obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hasCycleEdge_formPerm_iff_getElem hl ha).mp hab
  · exact Or.inl (List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip] using hi,
      by simp [List.getElem_zip, List.getElem_rotate, h1, h2]⟩)
  · exact Or.inr (List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip] using hi,
      by simp [List.getElem_zip, List.getElem_rotate, h1, h2]⟩)

end ListFormPerm

section Merging
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- Canonical permutation merging two cycle factors `σ₁` and `σ₂` across `(u₁, v₁, v₂, u₂)`. -/
def mergePerm (σ₁ σ₂ : Equiv.Perm V) (u₁ v₁ u₂ v₂ : V) : Equiv.Perm V :=
  ((if σ₁ u₁ = v₁ then σ₁ else σ₁⁻¹) * (if σ₂ v₂ = u₂ then σ₂ else σ₂⁻¹)) * Equiv.swap u₁ v₂

/-- Definitional unfolding of `SimpleGraph.mergePerm`. -/
theorem mergePerm_def (σ₁ σ₂ : Equiv.Perm V) (u₁ v₁ u₂ v₂ : V) :
    mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂ = ((if σ₁ u₁ = v₁ then σ₁ else σ₁⁻¹) *
      (if σ₂ v₂ = u₂ then σ₂ else σ₂⁻¹)) * Equiv.swap u₁ v₂ := by rfl

/-- Pointwise evaluation formula for `SimpleGraph.mergePerm`. -/
@[simp, grind =] theorem mergePerm_apply (σ₁ σ₂ : Equiv.Perm V) (u₁ v₁ u₂ v₂ x : V) :
    mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂ x = (if σ₁ u₁ = v₁ then σ₁ else σ₁⁻¹)
      ((if σ₂ v₂ = u₂ then σ₂ else σ₂⁻¹) (Equiv.swap u₁ v₂ x)) := by rfl

private lemma orient_eq (σ : Equiv.Perm V) {u v : V} (h : HasCycleEdge σ u v) :
    (if σ u = v then σ else σ⁻¹) u = v := by
  split_ifs with hdir
  · exact hdir
  · rcases hasCycleEdge_iff.mp h with heq | heq
    exacts [(hdir heq).elim, Equiv.Perm.inv_eq_iff_eq.mpr heq.symm]

private lemma orient_factor {S : Finset V} {σ : Equiv.Perm V}
    (h : G.IsCycleFactorOn S σ) (u v : V) :
    G.IsCycleFactorOn S (if σ u = v then σ else σ⁻¹) := by split_ifs; exacts [h, h.inv]

private lemma hasCycleEdge_orient {σ : Equiv.Perm V} {u v a b : V} (h : HasCycleEdge σ a b) :
    HasCycleEdge (if σ u = v then σ else σ⁻¹) a b := by
  split_ifs; exacts [h, (hasCycleEdge_inv σ a b).mpr h]

/-- `mergePerm` sends `u₁` across the bridge to `u₂`. -/
theorem mergePerm_apply_left {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V} (u₁ v₁ u₂ v₂ : V)
    (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂) (hdisj : Disjoint S₁ S₂)
    (hu₂ : u₂ ∈ S₂) (hedge₂ : HasCycleEdge σ₂ u₂ v₂) :
    mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂ u₁ = u₂ := by
  rw [mergePerm_def, Equiv.Perm.mul_swap_apply_left (orient_factor h₂ v₂ u₂).isCycleOn
    (fun _ hx ↦ (orient_factor h₁ u₁ v₁).apply_eq_of_notMem hx) hdisj
    (h₂.mem_of_hasCycleEdge_left hu₂ hedge₂), orient_eq σ₂ hedge₂.symm]

/-- `mergePerm` sends `v₂` across the bridge to `v₁`. -/
theorem mergePerm_apply_right {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V} (u₁ v₁ u₂ v₂ : V)
    (h₂ : G.IsCycleFactorOn S₂ σ₂) (hdisj : Disjoint S₁ S₂)
    (hu₁ : u₁ ∈ S₁) (hedge₁ : HasCycleEdge σ₁ u₁ v₁) :
    mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂ v₂ = v₁ := by
  rw [mergePerm_def, Equiv.Perm.mul_swap_apply_right
    (fun _ hx ↦ (orient_factor h₂ v₂ u₂).apply_eq_of_notMem hx) hdisj hu₁, orient_eq σ₁ hedge₁]

/-- `mergePerm` contains the first bridge edge `(u₁, u₂)`. -/
theorem hasCycleEdge_mergePerm_fst {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V} (u₁ v₁ u₂ v₂ : V)
    (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂) (hdisj : Disjoint S₁ S₂)
    (hu₂ : u₂ ∈ S₂) (hedge₂ : HasCycleEdge σ₂ u₂ v₂) :
    HasCycleEdge (mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂) u₁ u₂ :=
  hasCycleEdge_iff.mpr (Or.inl (mergePerm_apply_left u₁ v₁ u₂ v₂ h₁ h₂ hdisj hu₂ hedge₂))

/-- `mergePerm` contains the second bridge edge `(v₁, v₂)`. -/
theorem hasCycleEdge_mergePerm_snd {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V} (u₁ v₁ u₂ v₂ : V)
    (h₂ : G.IsCycleFactorOn S₂ σ₂) (hdisj : Disjoint S₁ S₂)
    (hu₁ : u₁ ∈ S₁) (hedge₁ : HasCycleEdge σ₁ u₁ v₁) :
    HasCycleEdge (mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂) v₁ v₂ :=
  hasCycleEdge_iff.mpr (Or.inr (mergePerm_apply_right u₁ v₁ u₂ v₂ h₂ hdisj hu₁ hedge₁))

/-- Every edge of `σ₁` in `S₁` other than `s(u₁, v₁)` is preserved by `mergePerm`. -/
theorem hasCycleEdge_mergePerm_of_left {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V}
    (u₁ v₁ u₂ v₂ : V) {a b : V} (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂)
    (hdisj : Disjoint S₁ S₂) (hedge₁ : HasCycleEdge σ₁ u₁ v₁) (hu₂ : u₂ ∈ S₂)
    (hedge₂ : HasCycleEdge σ₂ u₂ v₂) (ha : a ∈ S₁) (hab : HasCycleEdge σ₁ a b)
    (hne : s(a, b) ≠ s(u₁, v₁)) : HasCycleEdge (mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂) a b := by
  have hv₂ := h₂.mem_of_hasCycleEdge_left hu₂ hedge₂
  have hb := h₁.mem_of_hasCycleEdge_left ha hab; have hτ₂ := orient_factor h₂ v₂ u₂
  rw [hasCycleEdge_iff, mergePerm_def]
  rcases hasCycleEdge_iff.mp (hasCycleEdge_orient (u := u₁) (v := v₁) hab) with htab | htba
  · exact Or.inl ((Equiv.Perm.mul_swap_apply_mem_left (fun _ hx ↦ hτ₂.apply_eq_of_notMem hx)
      hdisj hv₂ ha (by rintro rfl; exact hne (by rw [← htab, orient_eq σ₁ hedge₁]))).trans htab)
  · exact Or.inr ((Equiv.Perm.mul_swap_apply_mem_left (fun _ hx ↦ hτ₂.apply_eq_of_notMem hx)
      hdisj hv₂ hb (by
        rintro rfl; exact hne (by rw [← htba, orient_eq σ₁ hedge₁, Sym2.eq_swap]))).trans htba)

/-- Every edge of `σ₂` in `S₂` other than `s(u₂, v₂)` is preserved by `mergePerm`. -/
theorem hasCycleEdge_mergePerm_of_right {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V}
    (u₁ v₁ u₂ v₂ : V) {a b : V} (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂)
    (hdisj : Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hedge₂ : HasCycleEdge σ₂ u₂ v₂) (ha : a ∈ S₂)
    (hab : HasCycleEdge σ₂ a b) (hne : s(a, b) ≠ s(u₂, v₂)) :
    HasCycleEdge (mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂) a b := by
  have hb := h₂.mem_of_hasCycleEdge_left ha hab
  have hτ₁ := orient_factor h₁ u₁ v₁; have hτ₂ := orient_factor h₂ v₂ u₂
  rw [hasCycleEdge_iff, mergePerm_def]
  rcases hasCycleEdge_iff.mp (hasCycleEdge_orient (u := v₂) (v := u₂) hab) with htab | htba
  · exact Or.inl ((Equiv.Perm.mul_swap_apply_mem_right hτ₂.isCycleOn
      (fun _ hx ↦ hτ₁.apply_eq_of_notMem hx) hdisj hu₁ ha (by
        rintro rfl
        exact hne (by rw [← htab, orient_eq σ₂ hedge₂.symm, Sym2.eq_swap]))).trans htab)
  · exact Or.inr ((Equiv.Perm.mul_swap_apply_mem_right hτ₂.isCycleOn
      (fun _ hx ↦ hτ₁.apply_eq_of_notMem hx) hdisj hu₁ hb
      (by rintro rfl; exact hne (by rw [← htba, orient_eq σ₂ hedge₂.symm]))).trans htba)

/-- Merging two disjoint cycle factors across a 4-cycle `(u₁, v₁, v₂, u₂)` yields a cycle
factor on `S₁ ∪ S₂`. -/
theorem IsCycleFactorOn.merge {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V} (u₁ v₁ u₂ v₂ : V)
    (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂) (hdisj : Disjoint S₁ S₂)
    (hu₁ : u₁ ∈ S₁) (hedge₁ : HasCycleEdge σ₁ u₁ v₁) (hu₂ : u₂ ∈ S₂)
    (hedge₂ : HasCycleEdge σ₂ u₂ v₂) (hadj₁ : G.Adj u₁ u₂) (hadj₂ : G.Adj v₁ v₂) :
    G.IsCycleFactorOn (S₁ ∪ S₂) (mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂) := by
  have hv₂ := h₂.mem_of_hasCycleEdge_left hu₂ hedge₂
  have hτ₁ := orient_factor h₁ u₁ v₁; have hτ₂ := orient_factor h₂ v₂ u₂
  refine isCycleFactorOn_iff.mpr ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mergePerm_def]; exact Equiv.Perm.isCycleOn_mul_swap_of_disjoint hτ₁.isCycleOn
      hτ₂.isCycleOn (fun _ hm ↦ hτ₁.apply_eq_of_notMem hm)
      (fun _ hm ↦ hτ₂.apply_eq_of_notMem hm) hdisj hu₁ hv₂
  · rw [mergePerm_def]; exact Equiv.Perm.mul_swap_apply_notMem
      (fun _ hm ↦ hτ₁.apply_eq_of_notMem hm) (fun _ hm ↦ hτ₂.apply_eq_of_notMem hm) hu₁ hv₂ hx
  · rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · by_cases hxu : x = u₁
      · rw [hxu, mergePerm_apply_left u₁ v₁ u₂ v₂ h₁ h₂ hdisj hu₂ hedge₂]; exact hadj₁
      · rw [mergePerm_def, Equiv.Perm.mul_swap_apply_mem_left
          (fun _ hm ↦ hτ₂.apply_eq_of_notMem hm) hdisj hv₂ hx₁ hxu]; exact hτ₁.adj hx₁
    · by_cases hxv : x = v₂
      · rw [hxv, mergePerm_apply_right u₁ v₁ u₂ v₂ h₂ hdisj hu₁ hedge₁]; exact hadj₂.symm
      · rw [mergePerm_def, Equiv.Perm.mul_swap_apply_mem_right hτ₂.isCycleOn
          (fun _ hm ↦ hτ₁.apply_eq_of_notMem hm) hdisj hu₁ hx₂ hxv]; exact hτ₂.adj hx₂

/-- Four-cycle merging theorem packaging the merged cycle factor, bridge edges, and preservation
of all non-replaced cycle edges in `S₁` and `S₂`. -/
theorem exists_isCycleFactorOn_union_of_fourCycle {S₁ S₂ : Finset V} {σ₁ σ₂ : Equiv.Perm V}
    (u₁ v₁ u₂ v₂ : V) (h₁ : G.IsCycleFactorOn S₁ σ₁) (h₂ : G.IsCycleFactorOn S₂ σ₂)
    (hdisj : Disjoint S₁ S₂) (hu₁ : u₁ ∈ S₁) (hedge₁ : HasCycleEdge σ₁ u₁ v₁)
    (hu₂ : u₂ ∈ S₂) (hedge₂ : HasCycleEdge σ₂ u₂ v₂)
    (hadj₁ : G.Adj u₁ u₂) (hadj₂ : G.Adj v₁ v₂) :
    ∃ τ : Equiv.Perm V,
      G.IsCycleFactorOn (S₁ ∪ S₂) τ ∧ HasCycleEdge τ u₁ u₂ ∧ HasCycleEdge τ v₁ v₂ ∧
        (∀ ⦃a b : V⦄, a ∈ S₁ → b ∈ S₁ → HasCycleEdge σ₁ a b →
          s(a, b) ≠ s(u₁, v₁) → HasCycleEdge τ a b) ∧
        (∀ ⦃a b : V⦄, a ∈ S₂ → b ∈ S₂ → HasCycleEdge σ₂ a b →
          s(a, b) ≠ s(u₂, v₂) → HasCycleEdge τ a b) :=
  ⟨mergePerm σ₁ σ₂ u₁ v₁ u₂ v₂, h₁.merge u₁ v₁ u₂ v₂ h₂ hdisj hu₁ hedge₁ hu₂ hedge₂ hadj₁ hadj₂,
    hasCycleEdge_mergePerm_fst u₁ v₁ u₂ v₂ h₁ h₂ hdisj hu₂ hedge₂,
    hasCycleEdge_mergePerm_snd u₁ v₁ u₂ v₂ h₂ hdisj hu₁ hedge₁,
    fun _ _ ha _ hab hne ↦
      hasCycleEdge_mergePerm_of_left u₁ v₁ u₂ v₂ h₁ h₂ hdisj hedge₁ hu₂ hedge₂ ha hab hne,
    fun _ _ ha _ hab hne ↦
      hasCycleEdge_mergePerm_of_right u₁ v₁ u₂ v₂ h₁ h₂ hdisj hu₁ hedge₂ ha hab hne⟩

end Merging

section Witnesses

private lemma isCycleFactorOn_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (hnd : [a, b, c].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.IsCycleFactorOn [a, b, c].toFinset [a, b, c].formPerm :=
  isCycleFactorOn_formPerm_of_list hnd fun i hi ↦ by
    dsimp at hi; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [hab, hbc, by simpa using hca]

/-- The 6-vertex triangular prism graph on `Fin 6`. -/
def triangularPrismSixGraph : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) ∨
    a.val + 3 = b.val ∨ b.val + 3 = a.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.triangularPrismSixGraph`. -/
@[simp] theorem triangularPrismSixGraph_adj (a b : Fin 6) :
    triangularPrismSixGraph.Adj a b ↔ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨
      (3 ≤ a.val ∧ 3 ≤ b.val) ∨ a.val + 3 = b.val ∨ b.val + 3 = a.val) := by rfl

/-- Positive witness: merging `[0, 1, 2]` and `[3, 4, 5]` certifies Hamiltonicity of
`triangularPrismSixGraph`. -/
theorem isHamiltonian_triangularPrismSixGraph :
    triangularPrismSixGraph.IsHamiltonian ∧
      ∃ τ : Equiv.Perm (Fin 6), triangularPrismSixGraph.IsCycleFactorOn Finset.univ τ ∧
        HasCycleEdge τ 0 3 ∧ HasCycleEdge τ 1 4 ∧ HasCycleEdge τ 1 2 ∧
        HasCycleEdge τ 2 0 ∧ HasCycleEdge τ 4 5 ∧ HasCycleEdge τ 5 3 := by
  have hnd₁ : ([0, 1, 2] : List (Fin 6)).Nodup := by decide
  have hnd₂ : ([3, 4, 5] : List (Fin 6)).Nodup := by decide
  have hf₁ := isCycleFactorOn_three hnd₁ (by simp : triangularPrismSixGraph.Adj 0 1)
    (by simp) (by simp)
  have hf₂ := isCycleFactorOn_three hnd₂ (by simp : triangularPrismSixGraph.Adj 3 4)
    (by simp) (by simp)
  obtain ⟨τ, hτ, h03, h14, hL, hR⟩ := exists_isCycleFactorOn_union_of_fourCycle (0 : Fin 6) 1 3 4
    hf₁ hf₂ (by decide) (by decide) (hasCycleEdge_formPerm_of_mem_zip hnd₁ (by decide))
    (by decide) (hasCycleEdge_formPerm_of_mem_zip hnd₂ (by decide)) (by simp) (by simp)
  rw [show ([0, 1, 2] : List (Fin 6)).toFinset ∪ ([3, 4, 5] : List (Fin 6)).toFinset =
    Finset.univ by decide] at hτ
  refine ⟨hτ.isHamiltonian (by decide), τ, hτ, h03, h14,
    hL (by decide) (by decide) (hasCycleEdge_formPerm_of_mem_zip hnd₁ (by decide)) (by decide),
    hL (by decide) (by decide) (hasCycleEdge_formPerm_of_mem_zip_rotate hnd₁ (by decide))
      (by decide),
    hR (by decide) (by decide) (hasCycleEdge_formPerm_of_mem_zip hnd₂ (by decide)) (by decide),
    hR (by decide) (by decide) (hasCycleEdge_formPerm_of_mem_zip_rotate hnd₂ (by decide))
      (by decide)⟩

/-- Sharpness witness (overlap): overlapping `{0, 1, 2}` and `{0, 3}` on `K₄` breaks
`mergePerm`. -/
theorem not_isCycleFactorOn_mergePerm_overlap_fin4 :
    let S₁ : Finset (Fin 4) := {0, 1, 2}; let S₂ : Finset (Fin 4) := {0, 3}
    let σ₁ := ([0, 1, 2] : List (Fin 4)).formPerm; let σ₂ := ([0, 3] : List (Fin 4)).formPerm
    (⊤ : SimpleGraph (Fin 4)).IsCycleFactorOn S₁ σ₁ ∧
      (⊤ : SimpleGraph (Fin 4)).IsCycleFactorOn S₂ σ₂ ∧ ¬ Disjoint S₁ S₂ ∧
      HasCycleEdge σ₁ 1 2 ∧ HasCycleEdge σ₂ 0 3 ∧ mergePerm σ₁ σ₂ 1 2 0 3 1 = 1 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsCycleFactorOn (S₁ ∪ S₂) (mergePerm σ₁ σ₂ 1 2 0 3) := by
  intro S₁ S₂ σ₁ σ₂
  have hnd₁ : ([0, 1, 2] : List (Fin 4)).Nodup := by decide
  have hnd₂ : ([0, 3] : List (Fin 4)).Nodup := by decide
  have h₁ : (⊤ : SimpleGraph (Fin 4)).IsCycleFactorOn S₁ σ₁ := by
    convert isCycleFactorOn_three hnd₁ (by simp : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
      (by simp) (by simp); decide
  have h₂ : (⊤ : SimpleGraph (Fin 4)).IsCycleFactorOn S₂ σ₂ := by
    convert isCycleFactorOn_formPerm_of_list (G := (⊤ : SimpleGraph (Fin 4))) hnd₂ fun i hi ↦ ?_
    · decide
    · dsimp at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  have hfix : mergePerm σ₁ σ₂ 1 2 0 3 1 = 1 := by decide
  refine ⟨h₁, h₂, by decide, hasCycleEdge_formPerm_of_mem_zip hnd₁ (by decide),
    hasCycleEdge_formPerm_of_mem_zip hnd₂ (by decide), hfix,
    fun hm ↦ hm.apply_ne_self (by decide) hfix⟩

/-- Two disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the single bridge `{0, 3}`. -/
def barbellTwoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val) ∨
    (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h | h | h | h <;> simp_all⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.barbellTwoTrianglesGraph`. -/
@[simp] theorem barbellTwoTrianglesGraph_adj (a b : Fin 6) :
    barbellTwoTrianglesGraph.Adj a b ↔ a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨
      (3 ≤ a.val ∧ 3 ≤ b.val) ∨ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) := by rfl

/-- Sharpness witness (missing cross-edge): on `barbellTwoTrianglesGraph`, `mergePerm` fails
and `{0, 3}` is a bridge, so the graph is not Hamiltonian. -/
theorem not_isHamiltonian_and_mergePerm_barbellTwoTrianglesGraph :
    let l₁ : List (Fin 6) := [0, 1, 2]; let l₂ : List (Fin 6) := [3, 4, 5]
    barbellTwoTrianglesGraph.IsCycleFactorOn l₁.toFinset l₁.formPerm ∧
      barbellTwoTrianglesGraph.IsCycleFactorOn l₂.toFinset l₂.formPerm ∧
      ¬ barbellTwoTrianglesGraph.Adj 1 4 ∧
      ¬ barbellTwoTrianglesGraph.IsCycleFactorOn Finset.univ
        (mergePerm l₁.formPerm l₂.formPerm 0 1 3 4) ∧
      ¬ barbellTwoTrianglesGraph.IsHamiltonian := by
  intro l₁ l₂
  have h₁ := isCycleFactorOn_three (by decide : ([0, 1, 2] : List (Fin 6)).Nodup)
    (by simp : barbellTwoTrianglesGraph.Adj 0 1) (by simp) (by simp)
  have h₂ := isCycleFactorOn_three (by decide : ([3, 4, 5] : List (Fin 6)).Nodup)
    (by simp : barbellTwoTrianglesGraph.Adj 3 4) (by simp) (by simp)
  have hbridge : barbellTwoTrianglesGraph.IsBridge s((0 : Fin 6), 3) := by
    rw [isBridge_iff]; intro ⟨w⟩
    suffices hwalk : ∀ u v : Fin 6,
        (barbellTwoTrianglesGraph.deleteEdges {s(0, 3)}).Walk u v → u.val < 3 → v.val < 3 from
      absurd (hwalk 0 3 w (by decide)) (by decide)
    intro u v p hu; induction p with
    | nil => exact hu
    | @cons a b c hadj _ ih =>
      rw [deleteEdges_adj, barbellTwoTrianglesGraph_adj] at hadj
      rcases hadj.1.2 with ⟨_, hc⟩ | ⟨h3, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ih hc, by omega, (hadj.2 rfl).elim, ih (by omega)]
  refine ⟨h₁, h₂, by simp, fun hm ↦ ?_, hbridge.not_isHamiltonian⟩
  have h4 : mergePerm l₁.formPerm l₂.formPerm 0 1 3 4 4 = 1 := by dsimp [l₁, l₂]; decide
  have hadj := hm.adj (Finset.mem_univ 4); rw [h4] at hadj; exact absurd hadj (by simp)

end Witnesses
end SimpleGraph

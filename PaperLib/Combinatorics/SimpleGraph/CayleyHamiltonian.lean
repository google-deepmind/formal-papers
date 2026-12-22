module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Automorphisms, Regularity, Connectedness, and Hamiltonicity of Cayley Graphs

This module extends `Mathlib.Combinatorics.SimpleGraph.Cayley` with structural symmetry, degree,
connectivity, and Hamiltonicity theorems for Cayley graphs `SimpleGraph.mulCayley` and
`SimpleGraph.addCayley`:

1. **Translation automorphisms and regularity**: left multiplication/addition defines graph
   automorphisms `SimpleGraph.mulCayleyMulLeftIso` and `SimpleGraph.addCayleyAddLeftIso`, and
   right multiplication/addition defines automorphisms `SimpleGraph.mulCayleyMulRightIso` and
   `SimpleGraph.addCayleyAddRightIso` on commutative groups. Every finite Cayley graph is regular
   (`SimpleGraph.degree_mulCayley_eq_card`, `SimpleGraph.isRegularOfDegree_mulCayley`), with
   degree `s.ncard` when `1 ∉ s` and `s⁻¹ = s`.
2. **Connectedness and bounded-length walk criteria**: reachability is governed by subgroup
   membership (`SimpleGraph.reachable_mulCayley_iff`), connectedness holds if and only if the
   generators generate the group (`SimpleGraph.connected_mulCayley_iff_closure_eq_top`), and
   walks of length at most `m` correspond to generator products/sums of length at most `m`
   (`SimpleGraph.exists_walk_length_le_mulCayley_iff`,
   `SimpleGraph.forall_nonempty_walk_length_le_addCayley_iff`).
3. **Marušič's theorem for finite abelian groups**: every connected Cayley graph on a finite
   abelian group of order at least `3` is Hamiltonian
   (`SimpleGraph.addCayley_isHamiltonian_of_connected`,
   `SimpleGraph.mulCayley_isHamiltonian_of_connected`).
4. **Non-vacuity and sharpness witnesses**: concrete connected Hamiltonian Cayley graphs on
   `ZMod 4`, `ZMod 2 × ZMod 2`, and `ZMod 3 × ZMod 3`, together with sharpness counterexamples on
   `ZMod 2` (order `< 3`) and `ZMod 4` with generator `{2}` (disconnected).

## Main declarations

* `SimpleGraph.mulCayleyMulLeftIso`, `SimpleGraph.addCayleyAddLeftIso`,
  `SimpleGraph.mulCayleyMulLeftIso_def`, `SimpleGraph.addCayleyAddLeftIso_def`,
  `SimpleGraph.mulCayleyMulLeftIso_apply`, `SimpleGraph.addCayleyAddLeftIso_apply`,
  `SimpleGraph.mulCayleyMulLeftIso_symm_apply`, `SimpleGraph.addCayleyAddLeftIso_symm_apply`,
  `SimpleGraph.mulCayleyMulLeftIso_one`, `SimpleGraph.addCayleyAddLeftIso_zero`,
  `SimpleGraph.mulCayleyMulLeftIso_mul`, `SimpleGraph.addCayleyAddLeftIso_add`.
* `SimpleGraph.mulCayleyMulRightIso`, `SimpleGraph.addCayleyAddRightIso`,
  `SimpleGraph.mulCayley_adj_mul_iff_left`, `SimpleGraph.addCayley_adj_add_iff_left`,
  `SimpleGraph.mulCayleyMulRightIso_def`, `SimpleGraph.addCayleyAddRightIso_def`,
  `SimpleGraph.mulCayleyMulRightIso_apply`, `SimpleGraph.addCayleyAddRightIso_apply`,
  `SimpleGraph.mulCayleyMulRightIso_symm_apply`, `SimpleGraph.addCayleyAddRightIso_symm_apply`,
  `SimpleGraph.mulCayleyMulRightIso_one`, `SimpleGraph.addCayleyAddRightIso_zero`,
  `SimpleGraph.mulCayleyMulRightIso_mul`, `SimpleGraph.addCayleyAddRightIso_add`.
* `SimpleGraph.degree_mulCayley_eq_card`, `SimpleGraph.degree_addCayley_eq_card`,
  `SimpleGraph.isRegularOfDegree_mulCayley`, `SimpleGraph.isRegularOfDegree_addCayley`,
  `SimpleGraph.isRegularOfDegree_mulCayley_of_inv_eq`,
  `SimpleGraph.isRegularOfDegree_addCayley_of_neg_eq`,
  `SimpleGraph.isRegularOfDegree_mulCayley_ncard`,
  `SimpleGraph.isRegularOfDegree_addCayley_ncard`.
* `SimpleGraph.reachable_mulCayley_iff`, `SimpleGraph.reachable_addCayley_iff`,
  `SimpleGraph.connected_mulCayley_iff_closure_eq_top`,
  `SimpleGraph.connected_addCayley_iff_closure_eq_top`,
  `SimpleGraph.exists_walk_length_le_mulCayley_iff`,
  `SimpleGraph.exists_walk_length_le_addCayley_iff`,
  `SimpleGraph.exists_walk_length_le_mulCayley_iff_mem`,
  `SimpleGraph.exists_walk_length_le_addCayley_iff_mem`,
  `SimpleGraph.nonempty_walk_length_le_addCayley_iff_sub`,
  `SimpleGraph.forall_nonempty_walk_length_le_addCayley_iff`.
* `SimpleGraph.Iso.isHamiltonian_iff`,
  `SimpleGraph.addCayley_isHamiltonian_of_connected`,
  `SimpleGraph.mulCayley_isHamiltonian_of_connected`.
* `SimpleGraph.connected_addCayley_zmod_four`,
  `SimpleGraph.isHamiltonian_addCayley_zmod_four`,
  `SimpleGraph.connected_addCayley_zmod_two_prod`,
  `SimpleGraph.isHamiltonian_addCayley_zmod_two_prod`,
  `SimpleGraph.connected_addCayley_zmod_three_prod`,
  `SimpleGraph.isHamiltonian_addCayley_zmod_three_prod`,
  `SimpleGraph.connected_addCayley_zmod_two`,
  `SimpleGraph.not_isHamiltonian_addCayley_zmod_two`,
  `SimpleGraph.not_connected_addCayley_zmod_four_two`,
  `SimpleGraph.not_isHamiltonian_addCayley_zmod_four_two`.

## References

* Dung Nguyen, Tung T. Nguyen, *On gcd-graphs over matrix rings*, arXiv:2606.00836 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Cayley Graph Automorphisms, Degrees, and Regularity -/

section Automorphisms

section Group

variable {M : Type*} [Group M]

/-- Left multiplication by `a` as a graph automorphism of `SimpleGraph.mulCayley s`. -/
@[to_additive
  /-- Left addition by `a` as a graph automorphism of `SimpleGraph.addCayley s`. -/]
def mulCayleyMulLeftIso (s : Set M) (a : M) : mulCayley s ≃g mulCayley s where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv := inv_mul_cancel_left a
  right_inv := mul_inv_cancel_left a
  map_rel_iff' := mulCayley_adj_mul_iff_right

/-- Definitional unfolding of `SimpleGraph.mulCayleyMulLeftIso`. -/
@[to_additive
  /-- Definitional unfolding of `SimpleGraph.addCayleyAddLeftIso`. -/]
theorem mulCayleyMulLeftIso_def (s : Set M) (a : M) :
    mulCayleyMulLeftIso s a =
      { toFun := fun x ↦ a * x
        invFun := fun x ↦ a⁻¹ * x
        left_inv := inv_mul_cancel_left a
        right_inv := mul_inv_cancel_left a
        map_rel_iff' := mulCayley_adj_mul_iff_right } :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem mulCayleyMulLeftIso_apply (s : Set M) (a x : M) :
    mulCayleyMulLeftIso s a x = a * x :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem mulCayleyMulLeftIso_symm_apply (s : Set M) (a x : M) :
    (mulCayleyMulLeftIso s a).symm x = a⁻¹ * x :=
  rfl

/-- Left multiplication by `1` induces the identity automorphism of `SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp)
  /-- Left addition by `0` induces the identity automorphism of `SimpleGraph.addCayley s`. -/]
theorem mulCayleyMulLeftIso_one (s : Set M) :
    mulCayleyMulLeftIso s 1 = Iso.refl := by
  ext x
  simp

/-- Left-multiplication Cayley graph automorphisms compose via `a * b ↦ L_a ∘ L_b`. -/
@[to_additive
  /-- Left-addition Cayley graph automorphisms compose via `a + b ↦ L_a ∘ L_b`. -/]
theorem mulCayleyMulLeftIso_mul (s : Set M) (a b : M) :
    mulCayleyMulLeftIso s (a * b) =
      (mulCayleyMulLeftIso s a).comp (mulCayleyMulLeftIso s b) := by
  ext x
  simp [mul_assoc]

end Group

section CommGroup

variable {M : Type*} [CommGroup M]

/-- Right multiplication in a commutative group preserves and reflects adjacency in
`SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp)
  /-- Right addition in an additive commutative group preserves and reflects adjacency in
  `SimpleGraph.addCayley s`. -/]
theorem mulCayley_adj_mul_iff_left {s : Set M} {u v a : M} :
    (mulCayley s).Adj (u * a) (v * a) ↔ (mulCayley s).Adj u v := by
  simp only [mulCayley_adj, ne_eq, mul_left_inj]
  have cancel_comm (x y : M) : (x * a)⁻¹ * (y * a) = x⁻¹ * y := by
    calc
      (x * a)⁻¹ * (y * a) = a⁻¹ * (x⁻¹ * y * a) := by rw [mul_inv_rev, mul_assoc, mul_assoc]
      _ = a⁻¹ * (a * (x⁻¹ * y)) := by rw [mul_comm (x⁻¹ * y) a]
      _ = x⁻¹ * y := inv_mul_cancel_left a (x⁻¹ * y)
  rw [cancel_comm u v, cancel_comm v u]

/-- Right multiplication by `a` as a graph automorphism of `SimpleGraph.mulCayley s` when `M` is
commutative. -/
@[to_additive
  /-- Right addition by `a` as a graph automorphism of `SimpleGraph.addCayley s` when `M` is
  commutative. -/]
def mulCayleyMulRightIso (s : Set M) (a : M) : mulCayley s ≃g mulCayley s where
  toFun x := x * a
  invFun x := x * a⁻¹
  left_inv x := mul_inv_cancel_right x a
  right_inv x := inv_mul_cancel_right x a
  map_rel_iff' := mulCayley_adj_mul_iff_left

/-- Definitional unfolding of `SimpleGraph.mulCayleyMulRightIso`. -/
@[to_additive
  /-- Definitional unfolding of `SimpleGraph.addCayleyAddRightIso`. -/]
theorem mulCayleyMulRightIso_def (s : Set M) (a : M) :
    mulCayleyMulRightIso s a =
      { toFun := fun x ↦ x * a
        invFun := fun x ↦ x * a⁻¹
        left_inv := fun x ↦ mul_inv_cancel_right x a
        right_inv := fun x ↦ inv_mul_cancel_right x a
        map_rel_iff' := mulCayley_adj_mul_iff_left } :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem mulCayleyMulRightIso_apply (s : Set M) (a x : M) :
    mulCayleyMulRightIso s a x = x * a :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem mulCayleyMulRightIso_symm_apply (s : Set M) (a x : M) :
    (mulCayleyMulRightIso s a).symm x = x * a⁻¹ :=
  rfl

/-- Right multiplication by `1` induces the identity automorphism of `SimpleGraph.mulCayley s`. -/
@[to_additive (attr := simp)
  /-- Right addition by `0` induces the identity automorphism of `SimpleGraph.addCayley s`. -/]
theorem mulCayleyMulRightIso_one (s : Set M) :
    mulCayleyMulRightIso s 1 = Iso.refl := by
  ext x
  simp

/-- Right-multiplication Cayley graph automorphisms compose via `a * b ↦ R_b ∘ R_a`. -/
@[to_additive
  /-- Right-addition Cayley graph automorphisms compose via `a + b ↦ R_b ∘ R_a`. -/]
theorem mulCayleyMulRightIso_mul (s : Set M) (a b : M) :
    mulCayleyMulRightIso s (a * b) =
      (mulCayleyMulRightIso s b).comp (mulCayleyMulRightIso s a) := by
  ext x
  simp [mul_assoc]

end CommGroup

section Regularity

variable {M : Type*} [Group M] [Fintype M] [DecidableEq M]

/-- Every vertex in `SimpleGraph.mulCayley s` has degree equal to the cardinality of
`{g : M | g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)}`. -/
@[to_additive
  /-- Every vertex in `SimpleGraph.addCayley s` has degree equal to the cardinality of
  `{g : M | g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)}`. -/]
theorem degree_mulCayley_eq_card (s : Set M) [DecidablePred (· ∈ s)] (x : M) :
    (mulCayley s).degree x =
      (Finset.univ.filter fun g : M ↦ g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)).card := by
  rw [degree]
  refine Finset.card_bij (fun y _ ↦ x⁻¹ * y) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset, mulCayley_adj] at hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      apply hy.1
      rw [← mul_inv_cancel_left x y, heq]
      simp
    · rcases hy.2 with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ?_
        simpa [mul_inv_rev] using h2
  · intro y₁ _ y₂ _ h
    exact mul_left_cancel h
  · intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨x * g, ?_, inv_mul_cancel_left x g⟩
    rw [mem_neighborFinset, mulCayley_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      apply hg.2.1
      calc
        g = x⁻¹ * (x * g) := (inv_mul_cancel_left x g).symm
        _ = x⁻¹ * x := by rw [← heq]
        _ = 1 := inv_mul_cancel x
    · rcases hg.2.2 with h1 | h2
      · exact Or.inl (by simpa [inv_mul_cancel_left] using h1)
      · exact Or.inr (by simpa [mul_inv_rev] using h2)

/-- Every finite Cayley graph `SimpleGraph.mulCayley s` is regular of degree
`#{g : M | g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)}`. -/
@[to_additive isRegularOfDegree_addCayley
  /-- Every finite additive Cayley graph `SimpleGraph.addCayley s` is regular of degree
  `#{g : M | g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)}`. -/]
theorem isRegularOfDegree_mulCayley (s : Set M) [DecidablePred (· ∈ s)] :
    (mulCayley s).IsRegularOfDegree
      (Finset.univ.filter fun g : M ↦ g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)).card :=
  degree_mulCayley_eq_card s

/-- When `1 ∉ s` and `s⁻¹ = s`, `SimpleGraph.mulCayley s` is regular of degree
`(Finset.univ.filter (· ∈ s)).card`. -/
@[to_additive isRegularOfDegree_addCayley_of_neg_eq
  /-- When `0 ∉ s` and `-s = s`, `SimpleGraph.addCayley s` is regular of degree
  `(Finset.univ.filter (· ∈ s)).card`. -/]
theorem isRegularOfDegree_mulCayley_of_inv_eq {s : Set M} [DecidablePred (· ∈ s)]
    (h1 : (1 : M) ∉ s) (hs : s⁻¹ = s) :
    (mulCayley s).IsRegularOfDegree (Finset.univ.filter (· ∈ s)).card := by
  intro x
  rw [degree_mulCayley_eq_card]
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hg⟩ ↦ ?_, fun hg ↦ ⟨fun h ↦ h1 (h ▸ hg), Or.inl hg⟩⟩
  rcases hg with h | h
  · exact h
  · have hmem : g ∈ s⁻¹ := Set.mem_inv.mpr h
    rwa [hs] at hmem

/-- When `1 ∉ s` and `s⁻¹ = s`, `SimpleGraph.mulCayley s` is regular of degree `s.ncard`. -/
@[to_additive isRegularOfDegree_addCayley_ncard
  /-- When `0 ∉ s` and `-s = s`, `SimpleGraph.addCayley s` is regular of degree `s.ncard`. -/]
theorem isRegularOfDegree_mulCayley_ncard {s : Set M} [DecidablePred (· ∈ s)]
    (h1 : (1 : M) ∉ s) (hs : s⁻¹ = s) :
    (mulCayley s).IsRegularOfDegree s.ncard := by
  intro x
  rw [isRegularOfDegree_mulCayley_of_inv_eq h1 hs x, Set.ncard_eq_toFinset_card']
  congr 1
  ext g
  simp

end Regularity

end Automorphisms

/-! ### 2. Connectedness and Bounded-Length Walk Criteria -/

section Connectivity

section Group

variable {M : Type*} [Group M]

@[to_additive]
private lemma prod_mem_closure_of_walk {s : Set M} {u v : M} (p : (mulCayley s).Walk u v) :
    u⁻¹ * v ∈ Subgroup.closure s := by
  induction p with
  | nil => simp
  | @cons u w v hadj _ ih =>
    have huw : u⁻¹ * w ∈ Subgroup.closure s := by
      rcases (mulCayley_adj s u w).mp hadj with ⟨_, h1 | h2⟩
      · exact Subgroup.subset_closure h1
      · simpa [mul_inv_rev] using Subgroup.inv_mem _ (Subgroup.subset_closure h2)
    simpa [mul_assoc] using Subgroup.mul_mem _ huw ih

@[to_additive]
private lemma reachable_one_of_mem_closure {s : Set M} {g : M}
    (hg : g ∈ Subgroup.closure s) : (mulCayley s).Reachable 1 g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    by_cases hx1 : x = 1
    · subst hx1; exact Reachable.refl 1
    · exact ((mulCayley_adj s 1 x).mpr ⟨Ne.symm hx1, Or.inl (by simpa using hx)⟩).reachable
  | one => exact Reachable.refl 1
  | mul x y _ _ hx hy =>
    have hxy : (mulCayley s).Reachable (mulCayleyMulLeftIso s x 1)
        (mulCayleyMulLeftIso s x y) :=
      hy.map (mulCayleyMulLeftIso s x).toHom
    rw [mulCayleyMulLeftIso_apply, mulCayleyMulLeftIso_apply, mul_one] at hxy
    exact hx.trans hxy
  | inv x _ hx =>
    have hx' : (mulCayley s).Reachable (mulCayleyMulLeftIso s x⁻¹ 1)
        (mulCayleyMulLeftIso s x⁻¹ x) :=
      hx.map (mulCayleyMulLeftIso s x⁻¹).toHom
    rw [mulCayleyMulLeftIso_apply, mulCayleyMulLeftIso_apply, mul_one, inv_mul_cancel] at hx'
    exact hx'.symm

/-- Two vertices `u` and `v` are reachable in `SimpleGraph.mulCayley s` if and only if
`u⁻¹ * v ∈ Subgroup.closure s`. -/
@[to_additive
  /-- Two vertices `u` and `v` are reachable in `SimpleGraph.addCayley s` if and only if
  `-u + v ∈ AddSubgroup.closure s`. -/]
theorem reachable_mulCayley_iff {s : Set M} {u v : M} :
    (mulCayley s).Reachable u v ↔ u⁻¹ * v ∈ Subgroup.closure s := by
  refine ⟨fun ⟨p⟩ ↦ prod_mem_closure_of_walk p, fun hmem ↦ ?_⟩
  have h1 := reachable_one_of_mem_closure hmem
  have huv := h1.map (mulCayleyMulLeftIso s u).toHom
  simpa using huv

/-- `SimpleGraph.mulCayley s` is connected if and only if `Subgroup.closure s = ⊤`. -/
@[to_additive
  /-- `SimpleGraph.addCayley s` is connected if and only if `AddSubgroup.closure s = ⊤`. -/]
theorem connected_mulCayley_iff_closure_eq_top (s : Set M) :
    (mulCayley s).Connected ↔ Subgroup.closure s = ⊤ := by
  refine ⟨fun hconn ↦ ?_, fun htop ↦ ⟨fun u v ↦ reachable_mulCayley_iff.mpr ?_⟩⟩
  · rw [Subgroup.eq_top_iff']
    intro g
    simpa using reachable_mulCayley_iff.mp (hconn 1 g)
  · rw [htop]
    exact Subgroup.mem_top _

@[to_additive]
private lemma exists_list_of_walk_mulCayley {s : Set M} {u v : M}
    (p : (mulCayley s).Walk u v) :
    ∃ L : List M, L.length = p.length ∧
      (∀ g ∈ L, g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)) ∧ L.prod = u⁻¹ * v := by
  induction p with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons u w v hadj q ih =>
    obtain ⟨L, hlen, hmem, hprod⟩ := ih
    rw [mulCayley_adj] at hadj
    refine ⟨(u⁻¹ * w) :: L, by simp [hlen], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine ⟨fun h1 ↦ hadj.1 ?_, ?_⟩
        · rw [← mul_inv_cancel_left u w, h1, mul_one]
        · rcases hadj.2 with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [mul_inv_rev] using h)
      · exact hmem g hg
    · simp [List.prod_cons, hprod, mul_assoc]

@[to_additive]
private lemma exists_walk_mulCayley_of_list {s : Set M} :
    ∀ (L : List M) (u v : M),
      (∀ g ∈ L, g ∈ s ∨ g⁻¹ ∈ s) → L.prod = u⁻¹ * v →
      ∃ p : (mulCayley s).Walk u v, p.length ≤ L.length
  | [], u, v, _, hprod => by
    have huv : u = v := by
      have h : u⁻¹ * v = 1 := hprod.symm
      exact (by simpa using congrArg (u * ·) h.symm)
    subst huv
    exact ⟨Walk.nil, by simp⟩
  | g :: L, u, v, hmem, hprod => by
    have hrest : L.prod = (u * g)⁻¹ * v := by
      rw [List.prod_cons] at hprod
      rw [mul_inv_rev, mul_assoc, ← hprod, inv_mul_cancel_left]
    obtain ⟨q, hq⟩ := exists_walk_mulCayley_of_list L (u * g) v
      (fun x hx ↦ hmem x (List.mem_cons_of_mem g hx)) hrest
    by_cases hg1 : g = 1
    · subst hg1
      have hlen : (q.copy (mul_one u) rfl).length ≤ (1 :: L).length := by
        simpa using hq.trans (Nat.le_succ _)
      exact ⟨q.copy (mul_one u) rfl, hlen⟩
    · have hadj : (mulCayley s).Adj u (u * g) := by
        rw [mulCayley_adj]
        refine ⟨fun heq ↦ hg1 ?_, ?_⟩
        · calc
            g = u⁻¹ * (u * g) := (inv_mul_cancel_left u g).symm
            _ = u⁻¹ * u := by rw [← heq]
            _ = 1 := inv_mul_cancel u
        · rcases hmem g (List.mem_cons_self) with h | h
          · exact Or.inl (by simpa [inv_mul_cancel_left] using h)
          · exact Or.inr (by simpa [mul_inv_rev] using h)
      exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- There exists a walk of length at most `m` from `u` to `v` in `SimpleGraph.mulCayley s` if and
only if `u⁻¹ * v` is a product of at most `m` elements of `{g | g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)}`. -/
@[to_additive
  /-- There exists a walk of length at most `m` from `u` to `v` in `SimpleGraph.addCayley s` if
  and only if `-u + v` is a sum of at most `m` elements of `{g | g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)}`. -/]
theorem exists_walk_length_le_mulCayley_iff (s : Set M) {u v : M} {m : ℕ} :
    (∃ p : (mulCayley s).Walk u v, p.length ≤ m) ↔
      ∃ L : List M, L.length ≤ m ∧ (∀ g ∈ L, g ≠ 1 ∧ (g ∈ s ∨ g⁻¹ ∈ s)) ∧
        L.prod = u⁻¹ * v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨L, hlen, hmem, hprod⟩ ↦ ?_⟩
  · obtain ⟨L, hlen, hmem, hprod⟩ := exists_list_of_walk_mulCayley p
    exact ⟨L, hlen.symm ▸ hp, hmem, hprod⟩
  · obtain ⟨p, hp⟩ := exists_walk_mulCayley_of_list L u v (fun g hg ↦ (hmem g hg).2) hprod
    exact ⟨p, hp.trans hlen⟩

/-- There exists a walk of length at most `m` from `u` to `v` in `SimpleGraph.mulCayley s` if and
only if `u⁻¹ * v` is a product of at most `m` elements of `s ∪ s⁻¹`. -/
@[to_additive
  /-- There exists a walk of length at most `m` from `u` to `v` in `SimpleGraph.addCayley s` if
  and only if `-u + v` is a sum of at most `m` elements of `s ∪ (-s)`. -/]
theorem exists_walk_length_le_mulCayley_iff_mem (s : Set M) {u v : M} {m : ℕ} :
    (∃ p : (mulCayley s).Walk u v, p.length ≤ m) ↔
      ∃ L : List M, L.length ≤ m ∧ (∀ g ∈ L, g ∈ s ∨ g⁻¹ ∈ s) ∧ L.prod = u⁻¹ * v := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hlen, hmem, hprod⟩ ↦ ?_⟩
  · obtain ⟨L, hlen, hmem, hprod⟩ := (exists_walk_length_le_mulCayley_iff s).mp h
    exact ⟨L, hlen, fun g hg ↦ (hmem g hg).2, hprod⟩
  · obtain ⟨p, hp⟩ := exists_walk_mulCayley_of_list L u v hmem hprod
    exact ⟨p, hp.trans hlen⟩

end Group

section AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- In an additive abelian group `A`, there is a walk of length at most `m` from `x` to `y` in
`SimpleGraph.addCayley s` if and only if `y - x` is a sum of at most `m` nonzero elements of
`s ∪ (-s)`. -/
theorem nonempty_walk_length_le_addCayley_iff_sub (s : Set A) {x y : A} {m : ℕ} :
    Nonempty {p : (addCayley s).Walk x y // p.length ≤ m} ↔
      ∃ L : List A, L.length ≤ m ∧ (∀ g ∈ L, g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)) ∧
        L.sum = y - x := by
  rw [nonempty_subtype, exists_walk_length_le_addCayley_iff, sub_eq_neg_add]

/-- Every pair of vertices in `SimpleGraph.addCayley s` is joined by a walk of length at most `m`
if and only if every difference `y - x` is a sum of at most `m` nonzero elements of `s ∪ (-s)`. -/
theorem forall_nonempty_walk_length_le_addCayley_iff (s : Set A) (m : ℕ) :
    (∀ x y : A, Nonempty {p : (addCayley s).Walk x y // p.length ≤ m}) ↔
      ∀ x y : A, ∃ L : List A, L.length ≤ m ∧ (∀ g ∈ L, g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)) ∧
        L.sum = y - x :=
  forall₂_congr fun _ _ ↦ nonempty_walk_length_le_addCayley_iff_sub s

end AddCommGroup

end Connectivity

/-! ### 3. Marušič's Theorem for Finite Abelian Groups -/

section Marusic

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsHamiltonian`. -/
theorem Iso.isHamiltonian_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHamiltonian ↔ H.IsHamiltonian := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨fun hG hw ↦ ?_, fun hH hv ↦ ?_⟩
  · obtain ⟨a, p, hp⟩ := hG (hcard.symm ▸ hw)
    exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩
  · obtain ⟨b, p, hp⟩ := hH (hcard ▸ hv)
    exact ⟨e.symm b, p.map e.symm.toHom, hp.map e.symm.bijective⟩

private lemma isHamiltonian_of_fin_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {N : ℕ} [NeZero N] (hN : Fintype.card V = N) (h3 : 3 ≤ N)
    (e : Fin N ≃ V) (hadj : ∀ i : Fin N, G.Adj (e i) (e (i + 1))) :
    G.IsHamiltonian := by
  subst hN
  rw [isHamiltonian_iff_cycleGraph_isContained h3]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h3
  have hm' : Fintype.card V = (m + 1) + 2 := by omega
  let e' : Fin ((m + 1) + 2) ≃ V := (finCongr hm').symm.trans e
  have hadj' : ∀ i : Fin ((m + 1) + 2), G.Adj (e' i) (e' (i + 1)) := by
    intro i
    have h1 : (finCongr hm').symm (i + 1) = (finCongr hm').symm i + 1 := by
      apply Fin.ext
      have h1lt : 1 < (m + 1) + 2 := by omega
      simp [Fin.val_add, Nat.mod_eq_of_lt h1lt, hm']
    change G.Adj (e ((finCongr hm').symm i)) (e ((finCongr hm').symm (i + 1)))
    rw [h1]
    exact hadj ((finCongr hm').symm i)
  let f : cycleGraph ((m + 1) + 2) →g G :=
    ⟨e', fun {u v} huv ↦ by
      rw [cycleGraph_adj] at huv
      rcases huv with huv | hvu
      · rw [sub_eq_iff_eq_add'.mp huv]
        exact (hadj' v).symm
      · rw [sub_eq_iff_eq_add'.mp hvu]
        exact hadj' u⟩
  have hcopy : Copy (cycleGraph ((m + 1) + 2)) G := ⟨f, e'.injective⟩
  have hcont : cycleGraph ((m + 1) + 2) ⊑ G := ⟨hcopy⟩
  exact hm' ▸ hcont

private lemma exists_minimal_symm_generating_finset_aux {A : Type*} [AddCommGroup A]
    [DecidableEq A] :
    ∀ (n : ℕ) (S : Finset A), S.card = n → (0 : A) ∉ S → (∀ x ∈ S, -x ∈ S) →
      AddSubgroup.closure (S : Set A) = ⊤ →
      ∃ S₀ : Finset A, S₀ ⊆ S ∧ (0 : A) ∉ S₀ ∧ (∀ x ∈ S₀, -x ∈ S₀) ∧
        AddSubgroup.closure (S₀ : Set A) = ⊤ ∧
        ∀ t ∈ S₀, AddSubgroup.closure (((S₀.erase t).erase (-t)) : Set A) ≠ ⊤
  | n, S, hcard, h0, hsymm, hgen => by
    classical
    by_cases hmin : ∀ t ∈ S, AddSubgroup.closure (((S.erase t).erase (-t)) : Set A) ≠ ⊤
    · exact ⟨S, Finset.Subset.rfl, h0, hsymm, hgen, hmin⟩
    · push Not at hmin
      obtain ⟨t, htS, htgen⟩ := hmin
      let S' : Finset A := (S.erase t).erase (-t)
      have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hlt : S'.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨hsub, fun h ↦ ?_⟩
        exact Finset.notMem_erase t _ (Finset.mem_of_mem_erase (h htS))
      have h0' : (0 : A) ∉ S' := fun h ↦ h0 (hsub h)
      have hsymm' : ∀ x ∈ S', -x ∈ S' := by
        intro x hx
        have hxS : x ∈ S := hsub hx
        have hxt : x ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxnt : x ≠ -t := Finset.ne_of_mem_erase hx
        refine Finset.mem_erase.mpr ⟨fun h ↦ hxt (neg_injective (by simpa using h)), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h ↦ hxnt ?_, hsymm x hxS⟩
        calc
          x = -(-x) := (neg_neg x).symm
          _ = -t := by rw [h]
      obtain ⟨S₀, hS₀sub, hS₀0, hS₀symm, hS₀gen, hS₀min⟩ :=
        exists_minimal_symm_generating_finset_aux S'.card S' rfl h0' hsymm' htgen
      exact ⟨S₀, hS₀sub.trans hsub, hS₀0, hS₀symm, hS₀gen, hS₀min⟩
  termination_by n => n

private def rowMap (m q : ℕ) : ℕ :=
  if Even m then q else m - 1 - q

private def colMap (k q r : ℕ) : ℕ :=
  if Even q then 1 + r else k - 1 - r

private lemma rowMap_lt {m q : ℕ} (hq : q < m) : rowMap m q < m := by
  dsimp [rowMap]
  split_ifs <;> omega

private lemma colMap_lt {k q r : ℕ} (hk : 3 ≤ k) (hr : r < k - 1) : colMap k q r < k := by
  dsimp [colMap]
  split_ifs <;> omega

private lemma colMap_pos {k q r : ℕ} (hk : 3 ≤ k) (hr : r < k - 1) : 0 < colMap k q r := by
  dsimp [colMap]
  split_ifs <;> omega

private def tourGrid (m k : ℕ) (hk : 3 ≤ k) (i : Fin (m * k)) :
    Fin m × Fin k :=
  if hi : i.val < m then
    (⟨m - 1 - rowMap m i.val, by have := rowMap_lt hi; omega⟩, ⟨0, by omega⟩)
  else
    let p := i.val - m
    let q := p / (k - 1)
    let r := p % (k - 1)
    have hkp : 0 < k - 1 := by omega
    have hp : p < m * (k - 1) := by
      have hi2 : i.val < m * k := i.isLt
      have hmul : m * k = m * (k - 1) + m := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))]
      omega
    have hq : q < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : r < k - 1 := Nat.mod_lt p hkp
    (⟨rowMap m q, rowMap_lt hq⟩, ⟨colMap k q r, colMap_lt hk hr⟩)

private lemma tourGrid_injective (m k : ℕ) (hk : 3 ≤ k) :
    Function.Injective (tourGrid m k hk) := by
  intro i₁ i₂ heq
  dsimp only [tourGrid] at heq
  split_ifs at heq with h₁ h₂
  · have hrow : m - 1 - rowMap m i₁.val = m - 1 - rowMap m i₂.val :=
      congrArg (fun p ↦ p.1.val) heq
    have hr₁ := rowMap_lt h₁
    have hr₂ := rowMap_lt h₂
    dsimp only [rowMap] at hrow
    apply Fin.ext
    split_ifs at hrow <;> omega
  · exfalso
    have hkp : 0 < k - 1 := by omega
    have hr₂ : (i₂.val - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hcol : 0 = colMap k ((i₂.val - m) / (k - 1)) ((i₂.val - m) % (k - 1)) :=
      congrArg (fun p ↦ p.2.val) heq
    have hpos := colMap_pos hk (q := (i₂.val - m) / (k - 1)) hr₂
    omega
  · exfalso
    have hkp : 0 < k - 1 := by omega
    have hr₁ : (i₁.val - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hcol : colMap k ((i₁.val - m) / (k - 1)) ((i₁.val - m) % (k - 1)) = 0 :=
      congrArg (fun p ↦ p.2.val) heq
    have hpos := colMap_pos hk (q := (i₁.val - m) / (k - 1)) hr₁
    omega
  · have hrow : rowMap m ((i₁.val - m) / (k - 1)) = rowMap m ((i₂.val - m) / (k - 1)) :=
      congrArg (fun p ↦ p.1.val) heq
    have hcol : colMap k ((i₁.val - m) / (k - 1)) ((i₁.val - m) % (k - 1)) =
        colMap k ((i₂.val - m) / (k - 1)) ((i₂.val - m) % (k - 1)) :=
      congrArg (fun p ↦ p.2.val) heq
    have hkp : 0 < k - 1 := by omega
    have hmul : m * k = m * (k - 1) + m := by
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))]
    have hp₁ : i₁.val - m < (k - 1) * m := by
      have hi1 := i₁.isLt
      have hmc : m * (k - 1) = (k - 1) * m := Nat.mul_comm m (k - 1)
      omega
    have hp₂ : i₂.val - m < (k - 1) * m := by
      have hi2 := i₂.isLt
      have hmc : m * (k - 1) = (k - 1) * m := Nat.mul_comm m (k - 1)
      omega
    have hq₁ : (i₁.val - m) / (k - 1) < m := Nat.div_lt_of_lt_mul hp₁
    have hq₂ : (i₂.val - m) / (k - 1) < m := Nat.div_lt_of_lt_mul hp₂
    have hqeq : (i₁.val - m) / (k - 1) = (i₂.val - m) / (k - 1) := by
      dsimp only [rowMap] at hrow
      split_ifs at hrow <;> omega
    rw [hqeq] at hcol
    have hr₁ : (i₁.val - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hr₂ : (i₂.val - m) % (k - 1) < k - 1 := Nat.mod_lt _ hkp
    have hreq : (i₁.val - m) % (k - 1) = (i₂.val - m) % (k - 1) := by
      dsimp only [colMap] at hcol
      split_ifs at hcol <;> omega
    have hd₁ : i₁.val - m = (k - 1) * ((i₁.val - m) / (k - 1)) + (i₁.val - m) % (k - 1) :=
      (Nat.div_add_mod _ _).symm
    have hd₂ : i₂.val - m = (k - 1) * ((i₂.val - m) / (k - 1)) + (i₂.val - m) % (k - 1) :=
      (Nat.div_add_mod _ _).symm
    have hsub : i₁.val - m = i₂.val - m := by
      rw [hd₁, hd₂, hqeq, hreq]
    apply Fin.ext
    omega

private noncomputable def tourGridEquiv (m k : ℕ) (hk : 3 ≤ k) :
    Fin (m * k) ≃ Fin m × Fin k :=
  Equiv.ofBijective (tourGrid m k hk)
    ((Fintype.bijective_iff_injective_and_card (tourGrid m k hk)).mpr
      ⟨tourGrid_injective m k hk, by simp⟩)

private def GridAdj {m k : ℕ} (a b : Fin m × Fin k) : Prop :=
  ((a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) ∧ a.2 = b.2) ∨
    (a.1 = b.1 ∧ ((a.2.val + 1) % k = b.2.val ∨ (b.2.val + 1) % k = a.2.val))

private lemma div_mod_succ_lt {p d : ℕ} (hr : p % d + 1 < d) :
    (p + 1) / d = p / d ∧ (p + 1) % d = p % d + 1 := by
  have hd : 0 < d := by omega
  have h0 := Nat.div_add_mod p d
  have h1 : p + 1 = d * (p / d) + (p % d + 1) := by omega
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1]
    rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
  · conv_lhs => rw [h1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma div_mod_succ_eq {p d : ℕ} (hd : 0 < d) (hr : p % d + 1 = d) :
    (p + 1) / d = p / d + 1 ∧ (p + 1) % d = 0 := by
  have h0 := Nat.div_add_mod p d
  have h1 : p + 1 = d * (p / d + 1) + 0 := by
    rw [Nat.mul_add, mul_one]
    omega
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [h1]
    simp [hd]
  · conv_lhs => rw [h1]
    simp

private lemma tourGrid_lt {m k : ℕ} (hk : 3 ≤ k) {i : Fin (m * k)} (hi : i.val < m) :
    (tourGrid m k hk i).1.val = m - 1 - rowMap m i.val ∧ (tourGrid m k hk i).2.val = 0 := by
  simp [tourGrid, hi]

private lemma tourGrid_ge {m k : ℕ} (hk : 3 ≤ k) {i : Fin (m * k)} (hi : ¬ i.val < m) :
    (tourGrid m k hk i).1.val = rowMap m ((i.val - m) / (k - 1)) ∧
      (tourGrid m k hk i).2.val = colMap k ((i.val - m) / (k - 1)) ((i.val - m) % (k - 1)) := by
  simp [tourGrid, hi]

private lemma gridAdj_of_row {m k : ℕ} {a b : Fin m × Fin k}
    (hrow : a.1.val + 1 = b.1.val ∨
      b.1.val + 1 = a.1.val) (hcol : a.2.val = b.2.val) : GridAdj a b :=
  Or.inl ⟨hrow, Fin.ext hcol⟩

private lemma gridAdj_of_col {m k : ℕ} {a b : Fin m × Fin k}
    (hrow : a.1.val = b.1.val)
    (hcol : (a.2.val + 1) % k = b.2.val ∨ (b.2.val + 1) % k = a.2.val) : GridAdj a b :=
  Or.inr ⟨Fin.ext hrow, hcol⟩

private lemma tourGrid_step (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) (i : Fin (m * k)) :
    GridAdj (tourGrid m k hk i)
      (tourGrid m k hk (i + ⟨1, by have := Nat.mul_le_mul hm hk; omega⟩)) := by
  have hmk : 6 ≤ m * k := Nat.mul_le_mul hm hk
  have h1lt : 1 < m * k := by omega
  have hk1lt : 1 < k := by omega
  let oneFin : Fin (m * k) := ⟨1, h1lt⟩
  have hsucc : (i + oneFin).val = (i.val + 1) % (m * k) := rfl
  by_cases hi_last : i.val + 1 = m * k
  · have h2m : 2 * m ≤ m * k := by
      rw [mul_comm 2 m]
      exact Nat.mul_le_mul_left m (show 2 ≤ k by omega)
    have hi_m : ¬ i.val < m := by omega
    have h0_val : (i + oneFin).val = 0 := by rw [hsucc, hi_last, Nat.mod_self]
    have h0_m : (i + oneFin).val < m := by rw [h0_val]; omega
    have hkp : 0 < k - 1 := by omega
    have hp_eq : i.val - m = (k - 1) * (m - 1) + (k - 2) := by
      have hmul : m * k = (k - 1) * (m - 1) + m + (k - 1) := by
        calc
          m * k = m * (k - 1 + 1) := by congr 1; omega
          _ = m * (k - 1) + m := by rw [Nat.mul_add, mul_one]
          _ = (k - 1) * m + m := by rw [mul_comm m (k - 1)]
          _ = (k - 1) * ((m - 1) + 1) + m := by congr 2; omega
          _ = (k - 1) * (m - 1) + (k - 1) + m := by rw [Nat.mul_add, mul_one]
          _ = (k - 1) * (m - 1) + m + (k - 1) := by omega
      omega
    have hq_eq : (i.val - m) / (k - 1) = m - 1 := by
      rw [hp_eq, Nat.mul_add_div hkp, Nat.div_eq_of_lt (by omega : k - 2 < k - 1), add_zero]
    have hr_eq : (i.val - m) % (k - 1) = k - 2 := by
      rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 2 < k - 1)]
    obtain ⟨hr1, hc1⟩ := tourGrid_ge hk hi_m
    obtain ⟨hr2, hc2⟩ := tourGrid_lt hk h0_m
    rw [hq_eq] at hr1 hc1
    rw [hr_eq] at hc1
    rw [h0_val] at hr2
    refine gridAdj_of_col ?_ ?_
    · rw [hr1, hr2]
      dsimp only [rowMap]
      by_cases hev : Even m <;> simp [hev]
    · rw [hc1, hc2]
      by_cases hev : Even m
      · have hnot : ¬ Even (m - 1) := by
          rw [Nat.even_sub (by omega : 1 ≤ m)]
          simp [hev]
        right
        simp [colMap, hnot, Nat.mod_eq_of_lt hk1lt]
        omega
      · have hev1 : Even (m - 1) := by
          rw [Nat.even_sub (by omega : 1 ≤ m)]
          simp [hev]
        left
        simp [colMap, hev1, show 1 + (k - 2) + 1 = k by omega]
  · have hval : (i + oneFin).val = i.val + 1 := by
      rw [hsucc, Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : i.val + 1 < m
    · have hi_m : i.val < m := by omega
      have hsucc_m : (i + oneFin).val < m := by rw [hval]; exact h1
      obtain ⟨hr1, hc1⟩ := tourGrid_lt hk hi_m
      obtain ⟨hr2, hc2⟩ := tourGrid_lt hk hsucc_m
      rw [hval] at hr2
      refine gridAdj_of_row ?_ (hc1.trans hc2.symm)
      rw [hr1, hr2]
      dsimp only [rowMap]
      split_ifs <;> omega
    · by_cases h2 : i.val + 1 = m
      · have hi_m : i.val < m := by omega
        have hsucc_m : ¬ (i + oneFin).val < m := by rw [hval, h2]; omega
        obtain ⟨hr1, hc1⟩ := tourGrid_lt hk hi_m
        obtain ⟨hr2, hc2⟩ := tourGrid_ge hk hsucc_m
        rw [hval, h2, Nat.sub_self, Nat.zero_div] at hr2 hc2
        rw [Nat.zero_mod] at hc2
        refine gridAdj_of_col ?_ ?_
        · rw [hr1, hr2]
          dsimp only [rowMap]
          by_cases hev : Even m <;> simp [hev] <;> omega
        · left
          rw [hc1, hc2]
          simp [colMap, Nat.mod_eq_of_lt hk1lt]
      · have hi_m : ¬ i.val < m := by omega
        have hsucc_m : ¬ (i + oneFin).val < m := by rw [hval]; omega
        have hkp : 0 < k - 1 := by omega
        have hp_succ : (i + oneFin).val - m = (i.val - m) + 1 := by rw [hval]; omega
        obtain ⟨hr1, hc1⟩ := tourGrid_ge hk hi_m
        obtain ⟨hr2, hc2⟩ := tourGrid_ge hk hsucc_m
        rw [hp_succ] at hr2 hc2
        by_cases hmod : (i.val - m) % (k - 1) + 1 < k - 1
        · obtain ⟨hq_eq, hr_eq⟩ := div_mod_succ_lt hmod
          rw [hq_eq] at hr2 hc2
          rw [hr_eq] at hc2
          refine gridAdj_of_col (hr1.trans hr2.symm) ?_
          rw [hc1, hc2]
          dsimp only [colMap]
          by_cases hevq : Even ((i.val - m) / (k - 1))
          · left
            simp only [hevq, ↓reduceIte]
            have hlt : 1 + (i.val - m) % (k - 1) + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
          · right
            simp only [hevq, ↓reduceIte]
            have hlt : k - 1 - ((i.val - m) % (k - 1) + 1) + 1 < k := by omega
            rw [Nat.mod_eq_of_lt hlt]
            omega
        · have hr_eq_d : (i.val - m) % (k - 1) + 1 = k - 1 := by
            have := Nat.mod_lt (i.val - m) hkp
            omega
          obtain ⟨hq_eq, hr_eq⟩ := div_mod_succ_eq hkp hr_eq_d
          rw [hq_eq] at hr2 hc2
          rw [hr_eq] at hc2
          refine gridAdj_of_row ?_ ?_
          · rw [hr1, hr2]
            dsimp only [rowMap]
            have hp_lt : (i.val - m) + 1 < (k - 1) * m := by
              have hi2 : i.val + 1 < m * k := by omega
              have hmul : m * k = m * (k - 1) + m := by
                rw [Nat.mul_sub_left_distrib, mul_one,
                  Nat.sub_add_cancel (Nat.le_mul_of_pos_right m (by omega))]
              have hmc : m * (k - 1) = (k - 1) * m := Nat.mul_comm m (k - 1)
              omega
            have hq1_lt : (i.val - m) / (k - 1) + 1 < m := by
              rw [← hq_eq]
              exact Nat.div_lt_of_lt_mul hp_lt
            split_ifs <;> omega
          · rw [hc1, hc2]
            dsimp only [colMap]
            simp only [Nat.even_add_one]
            split_ifs <;> omega

private lemma addCayley_finset_case_one {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {S : Finset A} {N m : ℕ} (hN : 3 ≤ N) (hcardA : Fintype.card A = N) (hmN : m = N)
    {t : A} (htS : t ∈ S) (h0 : (0 : A) ∉ S) {K : AddSubgroup A} [Fintype K]
    (hK1 : Fintype.card K = 1) (φEquiv : Fin m × K ≃ A)
    (hφ : ∀ p : Fin m × K, φEquiv p = p.1.val • t + p.2.val) (hmtK : m • t ∈ K) :
    (addCayley (S : Set A)).IsHamiltonian := by
  have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ htS)
  have hadj_t : ∀ a : A, (addCayley (S : Set A)).Adj a (a + t) := fun a ↦
    (addCayley_adj _ _ _).mpr ⟨fun h ↦ ht0 (by simpa using h.symm), Or.inl (by simpa using htS)⟩
  have hKsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hmt0 : m • t = 0 := by
    have h : (⟨m • t, hmtK⟩ : K) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val h
  have _ : NeZero m := ⟨by omega⟩
  let e1 : Fin m ≃ A :=
    { toFun := fun r ↦ φEquiv (r, 0)
      invFun := fun a ↦ (φEquiv.symm a).1
      left_inv := fun r ↦ by simp
      right_inv := fun a ↦ by
        have h0eq : (φEquiv.symm a).2 = 0 := Subsingleton.elim _ _
        have hsymm_eq : ((φEquiv.symm a).1, (0 : K)) = φEquiv.symm a := Prod.ext rfl h0eq.symm
        change φEquiv ((φEquiv.symm a).1, 0) = a
        rw [hsymm_eq, φEquiv.apply_symm_apply] }
  refine isHamiltonian_of_fin_equiv (hcardA.trans hmN.symm) (hmN.symm ▸ hN) e1 ?_
  intro r
  change (addCayley (S : Set A)).Adj (φEquiv (r, 0)) (φEquiv (r + 1, 0))
  rw [hφ, hφ]
  simp only [AddSubgroup.coe_zero, add_zero]
  by_cases hr : r.val + 1 < m
  · have hval : (r + 1).val = r.val + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hr]
    rw [hval, add_nsmul, one_nsmul]
    exact hadj_t (r.val • t)
  · have hr_eq : r.val + 1 = m := by omega
    have hval : (r + 1).val = 0 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m), hr_eq]
    rw [hval, zero_nsmul]
    have hstep : (r.val • t) + t = 0 := by
      calc
        r.val • t + t = (r.val + 1) • t := by rw [add_nsmul, one_nsmul]
        _ = m • t := by rw [hr_eq]
        _ = 0 := hmt0
    simpa [hstep] using hadj_t (r.val • t)

private lemma addCayley_finset_case_two {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {S S' : Finset A} {N m : ℕ} (hN : 3 ≤ N) (hcardA : Fintype.card A = N) (hm2 : 2 ≤ m)
    (hN2 : N = 2 * m) {t : A} (htS : t ∈ S) (h0 : (0 : A) ∉ S) (hS'_sub : S' ⊆ S)
    {K : AddSubgroup A} (hS'_K : ∀ x ∈ S', x ∈ K) (hS'_ne : S'.Nonempty) [Fintype K]
    (hK2 : Fintype.card K = 2) (φEquiv : Fin m × K ≃ A)
    (hφ : ∀ p : Fin m × K, φEquiv p = p.1.val • t + p.2.val) :
    (addCayley (S : Set A)).IsHamiltonian := by
  obtain ⟨u, huS'⟩ := hS'_ne
  have huK : u ∈ K := hS'_K u huS'
  have huS : u ∈ S := hS'_sub huS'
  have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ htS)
  have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ huS)
  have hadj_t : ∀ a : A, (addCayley (S : Set A)).Adj a (a + t) := fun a ↦
    (addCayley_adj _ _ _).mpr ⟨fun h ↦ ht0 (by simpa using h.symm), Or.inl (by simpa using htS)⟩
  have hadj_u : ∀ a : A, (addCayley (S : Set A)).Adj a (a + u) := fun a ↦
    (addCayley_adj _ _ _).mpr ⟨fun h ↦ hu0 (by simpa using h.symm), Or.inl (by simpa using huS)⟩
  let v2 : Fin 2 → K := fun j ↦ if j = 0 then 0 else ⟨u, huK⟩
  have hv2_inj : Function.Injective v2 := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (congrArg Subtype.val h) hu0.symm
    · exact absurd (congrArg Subtype.val h) hu0
    · rfl
  let v2Equiv : Fin 2 ≃ K :=
    Equiv.ofBijective v2 ((Fintype.bijective_iff_injective_and_card v2).mpr
      ⟨hv2_inj, by simp [hK2]⟩)
  let tour2 : Fin (2 * m) → Fin m × Fin 2 := fun i ↦
    if hi : i.val < m then (⟨i.val, hi⟩, 0) else (⟨2 * m - 1 - i.val, by omega⟩, 1)
  have htour2_inj : Function.Injective tour2 := by
    intro i₁ i₂ heq
    dsimp only [tour2] at heq
    split_ifs at heq with h₁ h₂
    · exact Fin.ext (congrArg (fun p ↦ p.1.val) heq)
    · have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd heq
      exact absurd h01 (by decide)
    · have h10 : (1 : Fin 2) = 0 := congrArg Prod.snd heq
      exact absurd h10 (by decide)
    · have hrow : 2 * m - 1 - i₁.val = 2 * m - 1 - i₂.val := congrArg (fun p ↦ p.1.val) heq
      apply Fin.ext
      omega
  let tour2Equiv : Fin (2 * m) ≃ Fin m × Fin 2 :=
    Equiv.ofBijective tour2 ((Fintype.bijective_iff_injective_and_card tour2).mpr
      ⟨htour2_inj, by simp [mul_comm]⟩)
  let e2 : Fin (2 * m) ≃ A :=
    tour2Equiv.trans ((Equiv.prodCongr (Equiv.refl (Fin m)) v2Equiv).trans φEquiv)
  have he2_lt : ∀ j : Fin (2 * m), j.val < m → e2 j = j.val • t := by
    intro j hj
    change φEquiv ((tour2 j).1, v2Equiv (tour2 j).2) = j.val • t
    rw [hφ]
    simp [tour2, hj, v2Equiv, v2]
  have he2_ge : ∀ j : Fin (2 * m), ¬ j.val < m → e2 j = (2 * m - 1 - j.val) • t + u := by
    intro j hj
    change φEquiv ((tour2 j).1, v2Equiv (tour2 j).2) = (2 * m - 1 - j.val) • t + u
    rw [hφ]
    simp [tour2, hj, v2Equiv, v2]
  have _ : NeZero (2 * m) := ⟨by omega⟩
  refine isHamiltonian_of_fin_equiv (hcardA.trans hN2) (hN2 ▸ hN) e2 ?_
  intro i
  have h1lt : 1 < 2 * m := by omega
  have hsucc : (i + 1).val = (i.val + 1) % (2 * m) := by
    simp [Fin.val_add, Nat.mod_eq_of_lt h1lt]
  by_cases hlast : i.val + 1 = 2 * m
  · have hi_m : ¬ i.val < m := by omega
    have h0_val : (i + 1).val = 0 := by rw [hsucc, hlast, Nat.mod_self]
    have h0_m : (i + 1).val < m := by omega
    have hi_val : 2 * m - 1 - i.val = 0 := by omega
    simp only [he2_ge i hi_m, he2_lt (i + 1) h0_m, h0_val, hi_val, zero_smul, zero_add]
    simpa using (hadj_u 0).symm
  · have hval : (i + 1).val = i.val + 1 := by rw [hsucc, Nat.mod_eq_of_lt (by omega)]
    by_cases hltm : i.val + 1 < m
    · have hi_m : i.val < m := by omega
      have hsucc_m : (i + 1).val < m := by rw [hval]; exact hltm
      rw [he2_lt i hi_m, he2_lt (i + 1) hsucc_m, hval, add_nsmul, one_nsmul]
      exact hadj_t (i.val • t)
    · by_cases heqm : i.val + 1 = m
      · have hi_m : i.val < m := by omega
        have hsucc_m : ¬ (i + 1).val < m := by rw [hval, heqm]; omega
        have hrow : 2 * m - 1 - (i + 1).val = i.val := by rw [hval]; omega
        rw [he2_lt i hi_m, he2_ge (i + 1) hsucc_m, hrow]
        exact hadj_u (i.val • t)
      · have hi_m : ¬ i.val < m := by omega
        have hsucc_m : ¬ (i + 1).val < m := by rw [hval]; omega
        have hrow : 2 * m - 1 - i.val = (2 * m - 1 - (i + 1).val) + 1 := by rw [hval]; omega
        rw [he2_ge i hi_m, he2_ge (i + 1) hsucc_m, hrow, add_nsmul, one_nsmul, add_right_comm _ t u]
        exact (hadj_t ((2 * m - 1 - (i + 1).val) • t + u)).symm

private lemma addCayley_finset_case_ge_three {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] {S S' : Finset A} {N m k : ℕ} (hcardA : Fintype.card A = N)
    (hm2 : 2 ≤ m) (hk3 : 3 ≤ k) (hmkN : m * k = N) {t : A} (htS : t ∈ S) (h0 : (0 : A) ∉ S)
    (hS'_sub : S' ⊆ S) {K : AddSubgroup A} [DecidablePred (· ∈ K)]
    (φEquiv : Fin m × K ≃ A) (hφ : ∀ p : Fin m × K, φEquiv p = p.1.val • t + p.2.val)
    (vK : Fin k ≃ K) [NeZero k]
    (hvK_adj : ∀ c : Fin k,
      (addCayley ((S'.subtype (· ∈ K) : Finset K) : Set K)).Adj (vK c) (vK (c + 1))) :
    (addCayley (S : Set A)).IsHamiltonian := by
  have ht0 : t ≠ 0 := fun h ↦ h0 (h ▸ htS)
  have hadj_t : ∀ a : A, (addCayley (S : Set A)).Adj a (a + t) := fun a ↦
    (addCayley_adj _ _ _).mpr ⟨fun h ↦ ht0 (by simpa using h.symm), Or.inl (by simpa using htS)⟩
  let e3 : Fin (m * k) ≃ A :=
    (tourGridEquiv m k hk3).trans ((Equiv.prodCongr (Equiv.refl (Fin m)) vK).trans φEquiv)
  have _ : NeZero (m * k) := ⟨by have := Nat.mul_le_mul hm2 hk3; omega⟩
  have hmk3 : 3 ≤ m * k := by have := Nat.mul_le_mul hm2 hk3; omega
  refine isHamiltonian_of_fin_equiv (hcardA.trans hmkN.symm) hmk3 e3 ?_
  intro i
  have hmk6 : 6 ≤ m * k := Nat.mul_le_mul hm2 hk3
  have h1lt : 1 < m * k := by omega
  have hone : (⟨1, h1lt⟩ : Fin (m * k)) = 1 := Fin.ext (Nat.mod_eq_of_lt h1lt).symm
  have hstep := hone ▸ tourGrid_step m k hm2 hk3 i
  have he3_eq : ∀ j : Fin (m * k),
      e3 j = (tourGrid m k hk3 j).1.val • t + (vK (tourGrid m k hk3 j).2).val := by
    intro j
    change φEquiv ((tourGrid m k hk3 j).1, vK (tourGrid m k hk3 j).2) = _
    exact hφ _
  rw [he3_eq i, he3_eq (i + 1)]
  rcases hstep with ⟨(hrow | hrow), hcol⟩ | ⟨hrow, hcol⟩
  · rw [hcol, ← hrow, add_nsmul, one_nsmul, add_right_comm _ t]
    exact hadj_t _
  · rw [hcol, ← hrow, add_nsmul, one_nsmul, add_right_comm _ t]
    exact (hadj_t _).symm
  · rw [hrow]
    have hK_adj_to_A : ∀ {c₁ c₂ : Fin k},
        (addCayley ((S'.subtype (· ∈ K) : Finset K) : Set K)).Adj (vK c₁) (vK c₂) →
        (addCayley (S : Set A)).Adj
          ((tourGrid m k hk3 (i + 1)).1.val • t + (vK c₁).val)
          ((tourGrid m k hk3 (i + 1)).1.val • t + (vK c₂).val) := by
      intro c₁ c₂ hadjK
      rw [addCayley_adj] at hadjK
      rw [← addCayleyAddLeftIso_apply (S : Set A) ((tourGrid m k hk3 (i + 1)).1.val • t),
        ← addCayleyAddLeftIso_apply (S : Set A) ((tourGrid m k hk3 (i + 1)).1.val • t),
        (addCayleyAddLeftIso (S : Set A) _).map_rel_iff, addCayley_adj]
      refine ⟨fun h ↦ hadjK.1 (Subtype.ext h), ?_⟩
      rcases hadjK.2 with hmem | hmem
      · simp only [Finset.mem_coe, Finset.mem_subtype] at hmem
        exact Or.inl (hS'_sub hmem)
      · simp only [Finset.mem_coe, Finset.mem_subtype] at hmem
        exact Or.inr (hS'_sub hmem)
    have h1k : 1 < k := by omega
    rcases hcol with hcol | hcol
    · have hc : (tourGrid m k hk3 i).2 + 1 = (tourGrid m k hk3 (i + 1)).2 :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt h1k, hcol])
      rw [← hc]
      exact hK_adj_to_A (hvK_adj _)
    · have hc : (tourGrid m k hk3 (i + 1)).2 + 1 = (tourGrid m k hk3 i).2 :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt h1k, hcol])
      rw [← hc]
      exact (hK_adj_to_A (hvK_adj _)).symm

private lemma quotient_zmultiples_eq_top {A : Type*} [AddCommGroup A] [DecidableEq A]
    (S : Finset A) (hgen : AddSubgroup.closure (S : Set A) = ⊤) (t : A) :
    AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      A ⧸ AddSubgroup.closure (((S.erase t).erase (-t)) : Set A)) = ⊤ := by
  classical
  let S' : Finset A := (S.erase t).erase (-t)
  let K : AddSubgroup A := AddSubgroup.closure (S' : Set A)
  let q : A ⧸ K := QuotientAddGroup.mk t
  let Q : AddSubgroup A :=
    AddSubgroup.comap (QuotientAddGroup.mk' K) (AddSubgroup.zmultiples q)
  have hSQ : (S : Set A) ⊆ Q := by
    intro x hx
    change QuotientAddGroup.mk' K x ∈ AddSubgroup.zmultiples q
    by_cases hxt : x = t
    · subst hxt; exact AddSubgroup.mem_zmultiples q
    · by_cases hxnt : x = -t
      · subst hxnt
        rw [map_neg]
        exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples q)
      · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxnt, Finset.mem_erase.mpr ⟨hxt, hx⟩⟩
        have hker : QuotientAddGroup.mk' K x = 0 :=
          (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure hxS')
        rw [hker]
        exact AddSubgroup.zero_mem _
  have htopQ : Q = ⊤ := eq_top_iff.mpr (hgen ▸ (AddSubgroup.closure_le Q).mpr hSQ)
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have ha : a ∈ Q := htopQ ▸ AddSubgroup.mem_top a
  exact ha

private lemma addCayley_finset_isHamiltonian :
    ∀ (N : ℕ), 3 ≤ N →
      ∀ (A : Type _) [AddCommGroup A] [Fintype A] [DecidableEq A],
        Fintype.card A = N →
        ∀ S : Finset A, (0 : A) ∉ S → (∀ x ∈ S, -x ∈ S) →
          AddSubgroup.closure (S : Set A) = ⊤ →
          (addCayley (S : Set A)).IsHamiltonian := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N IH =>
    intro hN A _ _ _ hcardA S_init h0_init hsymm_init hgen_init
    classical
    obtain ⟨S, hS_sub, h0, hsymm, hgen, hmin⟩ :=
      exists_minimal_symm_generating_finset_aux S_init.card S_init rfl h0_init hsymm_init hgen_init
    suffices hHam : (addCayley (S : Set A)).IsHamiltonian from
      hHam.mono (addCayley_mono (Finset.coe_subset.mpr hS_sub))
    have hSne : S.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hSempty
      rw [hSempty, Finset.coe_empty, AddSubgroup.closure_empty] at hgen
      have hcard1 : Fintype.card A ≤ 1 := by
        have : Subsingleton A := ⟨fun x y ↦ by
          have hx : x ∈ (⊥ : AddSubgroup A) := hgen ▸ AddSubgroup.mem_top x
          have hy : y ∈ (⊥ : AddSubgroup A) := hgen ▸ AddSubgroup.mem_top y
          rw [AddSubgroup.mem_bot] at hx hy
          exact hx.trans hy.symm⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    obtain ⟨t, htS⟩ := hSne
    let S' : Finset A := (S.erase t).erase (-t)
    let K : AddSubgroup A := AddSubgroup.closure (S' : Set A)
    have hK_ne : K ≠ ⊤ := hmin t htS
    have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hS'_symm : ∀ x ∈ S', -x ∈ S' := by
      intro x hx
      have hxt : x ≠ t := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hxnt : x ≠ -t := Finset.ne_of_mem_erase hx
      refine Finset.mem_erase.mpr ⟨fun h ↦ hxt (neg_injective (by simpa using h)), ?_⟩
      refine Finset.mem_erase.mpr ⟨fun h ↦ hxnt ?_, hsymm x (hS'_sub hx)⟩
      calc
        x = -(-x) := (neg_neg x).symm
        _ = -t := by rw [h]
    have hS'_K : ∀ x ∈ S', x ∈ K := fun _ hx ↦ AddSubgroup.subset_closure hx
    let m : ℕ := K.index
    let k : ℕ := Nat.card K
    have hfinQ : Finite (A ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
    have hm_ge : 2 ≤ m := AddSubgroup.one_lt_index_of_ne_top hK_ne
    have hkm : k * m = N := by
      rw [← hcardA, ← Nat.card_eq_fintype_card]
      exact AddSubgroup.card_mul_index K
    have hk_pos : 0 < k := Nat.card_pos
    have hk_lt : k < N := by
      calc
        k = k * 1 := (mul_one k).symm
        _ < k * m := Nat.mul_lt_mul_of_pos_left hm_ge hk_pos
        _ = N := hkm
    let q : A ⧸ K := QuotientAddGroup.mk t
    have hq_gen : AddSubgroup.zmultiples q = ⊤ := quotient_zmultiples_eq_top S hgen t
    have hord_q : addOrderOf q = m := by
      have h1 : Nat.card (AddSubgroup.zmultiples q) = addOrderOf q := Nat.card_zmultiples q
      have h2 : Nat.card (AddSubgroup.zmultiples q) = Nat.card (A ⧸ K) := by
        rw [hq_gen]
        exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
      exact h1.symm.trans h2
    have hq_fin : IsOfFinAddOrder q := addOrderOf_pos_iff.mp (by omega)
    let φ : Fin m × K → A := fun p ↦ p.1.val • t + p.2.val
    have hφ_inj : Function.Injective φ := by
      intro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ heq
      dsimp only [φ] at heq
      have hmk_eq := congrArg (QuotientAddGroup.mk' K) heq
      simp only [map_add, map_nsmul, QuotientAddGroup.mk'_apply] at hmk_eq
      have hx₁ : (x₁.val : A ⧸ K) = 0 := (QuotientAddGroup.eq_zero_iff x₁.val).mpr x₁.property
      have hx₂ : (x₂.val : A ⧸ K) = 0 := (QuotientAddGroup.eq_zero_iff x₂.val).mpr x₂.property
      rw [hx₁, hx₂, add_zero, add_zero] at hmk_eq
      have hmod : j₁.val % addOrderOf q = j₂.val % addOrderOf q :=
        hq_fin.nsmul_inj_mod.mp hmk_eq
      rw [hord_q, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
      have hj : j₁ = j₂ := Fin.ext hmod
      subst hj
      have hx : x₁ = x₂ := Subtype.ext (add_left_cancel heq)
      simp [hx]
    have hK_card : Fintype.card K = k := (Nat.card_eq_fintype_card (α := K)).symm
    let φEquiv : Fin m × K ≃ A :=
      Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by simp [hK_card, mul_comm m k, hkm, hcardA]⟩)
    have hφ : ∀ p : Fin m × K, φEquiv p = p.1.val • t + p.2.val := fun _ ↦ rfl
    have hmtK : m • t ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' K (m • t) = 0
      rw [map_nsmul, QuotientAddGroup.mk'_apply, ← hord_q, addOrderOf_nsmul_eq_zero]
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with hk1 | hk2 | hk3
    · exact addCayley_finset_case_one hN hcardA (by rw [← hkm, hk1, one_mul]) htS h0
        (hK_card.trans hk1) φEquiv hφ hmtK
    · have hS'ne : S'.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hS'empty
        have : K = ⊥ := by simp [K, hS'empty]
        have hk1' : k = 1 := by simp [k, this]
        omega
      exact addCayley_finset_case_two hN hcardA hm_ge (by rw [← hkm, hk2]) htS h0 hS'_sub hS'_K
        hS'ne (hK_card.trans hk2) φEquiv hφ
    · let S_K : Finset K := S'.subtype (· ∈ K)
      have hS_K_0 : (0 : K) ∉ S_K := fun h ↦ by
        simp only [S_K, Finset.mem_subtype] at h
        exact h0 (hS'_sub h)
      have hS_K_symm : ∀ x ∈ S_K, -x ∈ S_K := by
        intro x hx
        simp only [S_K, Finset.mem_subtype] at hx ⊢
        exact hS'_symm x.val hx
      have hS_K_gen : AddSubgroup.closure (S_K : Set K) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hle : AddSubgroup.closure (S' : Set A) ≤
            (AddSubgroup.closure (S_K : Set K)).map K.subtype := by
          rw [AddSubgroup.closure_le]
          intro y hy
          exact ⟨⟨y, hS'_K y hy⟩, AddSubgroup.subset_closure (by simpa [S_K] using hy), rfl⟩
        obtain ⟨z, hz, hzx⟩ := hle x.property
        exact (Subtype.ext hzx) ▸ hz
      have hHamK := IH k hk_lt hk3 K hK_card S_K hS_K_0 hS_K_symm hS_K_gen
      rw [isHamiltonian_iff_cycleGraph_isContained (hK_card ▸ hk3)] at hHamK
      obtain ⟨f⟩ := hHamK
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hK_card]⟩
      let vK : Fin k ≃ K := (finCongr hK_card.symm).trans (Equiv.ofBijective f hf_bij)
      have _ : NeZero k := ⟨by omega⟩
      have hvK_adj : ∀ c : Fin k, (addCayley (S_K : Set K)).Adj (vK c) (vK (c + 1)) := by
        intro c
        have hc_adj : (cycleGraph (Fintype.card K)).Adj
            ((finCongr hK_card.symm) c) ((finCongr hK_card.symm) (c + 1)) := by
          have _ : NeZero (Fintype.card K) := ⟨by omega⟩
          have heq : (finCongr hK_card.symm) (c + 1) = (finCongr hK_card.symm) c + 1 := by
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k), hK_card]
          rw [heq, cycleGraph_adj']
          right
          rw [add_sub_cancel_left]
          simp [Nat.mod_eq_of_lt (by omega : 1 < Fintype.card K)]
        exact f.toHom.map_adj hc_adj
      exact addCayley_finset_case_ge_three hcardA hm_ge hk3 (by rw [mul_comm, hkm])
        htS h0 hS'_sub φEquiv hφ vK hvK_adj

/-- **Marušič's Theorem (1983)**: every connected Cayley graph on a finite abelian group `A` of
order at least `3` is Hamiltonian. -/
theorem addCayley_isHamiltonian_of_connected {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (hcard : 3 ≤ Fintype.card A) {s : Set A}
    (hconn : (addCayley s).Connected) : (addCayley s).IsHamiltonian := by
  classical
  have hgen : AddSubgroup.closure s = ⊤ :=
    (connected_addCayley_iff_closure_eq_top s).mp hconn
  let S : Finset A := Finset.univ.filter fun g : A ↦ g ≠ 0 ∧ (g ∈ s ∨ -g ∈ s)
  have h0 : (0 : A) ∉ S := by simp [S]
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨neg_ne_zero.mpr hx.1, hx.2.elim (fun h ↦ Or.inr (by simpa using h)) Or.inl⟩
  have hgenS : AddSubgroup.closure (S : Set A) = ⊤ := by
    rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
    intro g hg
    by_cases hg0 : g = 0
    · subst hg0; exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure (by simp [S, hg0, hg])
  have hle : addCayley (S : Set A) ≤ addCayley s := by
    intro u v huv
    rw [addCayley_adj] at huv ⊢
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h1 | h2
    · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1
      rcases h1.2 with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [neg_add_rev] using h)
    · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h2
      rcases h2.2 with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa [neg_add_rev] using h)
  exact (addCayley_finset_isHamiltonian (Fintype.card A) hcard A rfl S h0 hsymm hgenS).mono hle

/-- **Marušič's Theorem (1983, multiplicative form)**: every connected Cayley graph on a finite
abelian group `M` of order at least `3` is Hamiltonian. -/
@[to_additive existing]
theorem mulCayley_isHamiltonian_of_connected {M : Type*} [CommGroup M] [Fintype M]
    [DecidableEq M] (hcard : 3 ≤ Fintype.card M) {s : Set M}
    (hconn : (mulCayley s).Connected) : (mulCayley s).IsHamiltonian := by
  let _ : Fintype (Additive M) := Fintype.ofEquiv M Additive.ofMul
  let _ : DecidableEq (Additive M) := Additive.ofMul.symm.decidableEq
  let e : mulCayley s ≃g addCayley (Additive.ofMul '' s) :=
    { toFun := Additive.ofMul
      invFun := Additive.toMul
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        simp only [addCayley_adj, mulCayley_adj, ne_eq]
        simp [Additive.ofMul.injective.eq_iff, ← ofMul_inv, ← ofMul_mul] }
  have hconnA : (addCayley (Additive.ofMul '' s)).Connected :=
    ⟨hconn.preconnected.map e.toHom e.surjective⟩
  have hcardA : 3 ≤ Fintype.card (Additive M) := by
    simpa [Fintype.card_congr Additive.ofMul] using hcard
  exact (Iso.isHamiltonian_iff e).mpr (addCayley_isHamiltonian_of_connected hcardA hconnA)

end Marusic

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `SimpleGraph.addCayley {1, 3}` on `ZMod 4` is connected. -/
theorem connected_addCayley_zmod_four :
    (addCayley ({1, 3} : Set (ZMod 4))).Connected := by
  rw [connected_addCayley_iff_closure_eq_top, AddSubgroup.eq_top_iff']
  have h1 : (1 : ZMod 4) ∈ AddSubgroup.closure ({1, 3} : Set (ZMod 4)) :=
    AddSubgroup.subset_closure (Or.inl rfl)
  intro x
  fin_cases x
  · exact AddSubgroup.zero_mem _
  · exact h1
  · change (1 + 1 : ZMod 4) ∈ AddSubgroup.closure ({1, 3} : Set (ZMod 4))
    exact AddSubgroup.add_mem _ h1 h1
  · exact AddSubgroup.subset_closure (Or.inr rfl)

/-- Positive witness: `SimpleGraph.addCayley {1, 3}` on `ZMod 4` is Hamiltonian. -/
theorem isHamiltonian_addCayley_zmod_four :
    (addCayley ({1, 3} : Set (ZMod 4))).IsHamiltonian :=
  addCayley_isHamiltonian_of_connected (by simp) connected_addCayley_zmod_four

/-- Positive witness: `SimpleGraph.addCayley {(1, 0), (0, 1)}` on `ZMod 2 × ZMod 2` is
connected. -/
theorem connected_addCayley_zmod_two_prod :
    (addCayley ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2))).Connected := by
  rw [connected_addCayley_iff_closure_eq_top, AddSubgroup.eq_top_iff']
  have h1 : ((1, 0) : ZMod 2 × ZMod 2) ∈
      AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)) :=
    AddSubgroup.subset_closure (Or.inl rfl)
  have h2 : ((0, 1) : ZMod 2 × ZMod 2) ∈
      AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2)) :=
    AddSubgroup.subset_closure (Or.inr rfl)
  intro x
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact AddSubgroup.zero_mem _
  · exact h2
  · exact h1
  · change ((1, 0) + (0, 1) : ZMod 2 × ZMod 2) ∈
      AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2))
    exact AddSubgroup.add_mem _ h1 h2

/-- Positive witness: `SimpleGraph.addCayley {(1, 0), (0, 1)}` on `ZMod 2 × ZMod 2` is
Hamiltonian. -/
theorem isHamiltonian_addCayley_zmod_two_prod :
    (addCayley ({(1, 0), (0, 1)} : Set (ZMod 2 × ZMod 2))).IsHamiltonian :=
  addCayley_isHamiltonian_of_connected (by simp) connected_addCayley_zmod_two_prod

/-- Positive witness: `SimpleGraph.addCayley {(1, 0), (2, 0), (0, 1), (0, 2)}` on
`ZMod 3 × ZMod 3` is connected. -/
theorem connected_addCayley_zmod_three_prod :
    (addCayley ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set (ZMod 3 × ZMod 3))).Connected := by
  rw [connected_addCayley_iff_closure_eq_top, AddSubgroup.eq_top_iff']
  have h1 : ((1, 0) : ZMod 3 × ZMod 3) ∈
      AddSubgroup.closure ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set (ZMod 3 × ZMod 3)) :=
    AddSubgroup.subset_closure (by simp)
  have h2 : ((0, 1) : ZMod 3 × ZMod 3) ∈
      AddSubgroup.closure ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set (ZMod 3 × ZMod 3)) :=
    AddSubgroup.subset_closure (by simp)
  intro x
  rcases x with ⟨a, b⟩
  have hsum : (a, b) = a.val • ((1, 0) : ZMod 3 × ZMod 3) + b.val • ((0, 1) : ZMod 3 × ZMod 3) := by
    ext <;> simp
  rw [hsum]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h1 a.val)
    (AddSubgroup.nsmul_mem _ h2 b.val)

/-- Positive witness: `SimpleGraph.addCayley {(1, 0), (2, 0), (0, 1), (0, 2)}` on
`ZMod 3 × ZMod 3` is Hamiltonian. -/
theorem isHamiltonian_addCayley_zmod_three_prod :
    (addCayley ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set (ZMod 3 × ZMod 3))).IsHamiltonian :=
  addCayley_isHamiltonian_of_connected (by simp) connected_addCayley_zmod_three_prod

/-- Sharpness witness (order `< 3`): `SimpleGraph.addCayley {1}` on `ZMod 2` is connected. -/
theorem connected_addCayley_zmod_two :
    (addCayley ({1} : Set (ZMod 2))).Connected := by
  rw [connected_addCayley_iff_closure_eq_top, AddSubgroup.eq_top_iff']
  intro x
  fin_cases x
  · exact AddSubgroup.zero_mem _
  · exact AddSubgroup.subset_closure rfl

/-- Sharpness witness (order `< 3`): `SimpleGraph.addCayley {1}` on `ZMod 2` is connected yet
not Hamiltonian. -/
theorem not_isHamiltonian_addCayley_zmod_two :
    ¬ (addCayley ({1} : Set (ZMod 2))).IsHamiltonian :=
  not_isHamiltonian_of_card_eq_two (ZMod.card 2)

/-- Sharpness witness (disconnectedness): `SimpleGraph.addCayley {2}` on `ZMod 4` is not
connected. -/
theorem not_connected_addCayley_zmod_four_two :
    ¬ (addCayley ({2} : Set (ZMod 4))).Connected := by
  rw [connected_addCayley_iff_closure_eq_top]
  let H : AddSubgroup (ZMod 4) :=
    { carrier := {x : ZMod 4 | x = 0 ∨ x = 2}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      neg_mem' := by
        intro a ha
        rcases ha with rfl | rfl <;> decide }
  intro htop
  have hle : AddSubgroup.closure ({2} : Set (ZMod 4)) ≤ H :=
    (AddSubgroup.closure_le H).mpr (fun x hx ↦ Or.inr (Set.mem_singleton_iff.mp hx))
  have h1 : (1 : ZMod 4) ∈ H := hle (htop ▸ AddSubgroup.mem_top 1)
  rcases h1 with h | h <;> revert h <;> decide

/-- Sharpness witness (disconnectedness): `SimpleGraph.addCayley {2}` on `ZMod 4` is not
Hamiltonian even though `Fintype.card (ZMod 4) = 4 ≥ 3`. -/
theorem not_isHamiltonian_addCayley_zmod_four_two :
    ¬ (addCayley ({2} : Set (ZMod 4))).IsHamiltonian :=
  fun h ↦ not_connected_addCayley_zmod_four_two h.connected

end Witnesses

end SimpleGraph

module

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph

import PaperLib.GroupTheory.Artin.RightAngledArtin.OuterAut.ToinetPresentation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NoncommProd

/-!
# Day--Wade Isomorphism for Acyclic Support Graphs

For a finite simple graph `Γ : SimpleGraph V` whose support graphs `supportGraph Γ v` are all
acyclic (forests), this module constructs an explicit group isomorphism
`dayWadeEquiv Γ hacyc : pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup`
under standard Lean axioms.

## Proof outline

1. **Forest cut-basis (`ForestCutBasis`)**: For any finite acyclic graph `F` on `α`, pick a root
   vertex in each connected component and orient each edge `e` away from the root of its component
   using the unique path to the root. Defining the branch indicator `χ_e(a) = 1_{e ∈ path(a)}` for
   edges `e` and component indicators `χ_i(a) = 1_{a ∈ K_{i+1}}` for non-zero components, together
   with the coboundary coefficients `ε_e(a) = 1_{a = d_e} - 1_{a = u_e}` and
   `ε_i(a) = 1_{a = r_{i+1}} - 1_{a = r_0}`, we obtain exact matrix-inversion identities modulo the
   all-ones vector via a darts-telescoping identity on paths.
2. **Inner-automorphism relations in `PSO(A(Γ))`**: For every vertex `v`, the product of all
   partial conjugations `P_v^A` over `A ∈ π₀(Γ - st(v))` equals the inner automorphism
   `MulAut.conj (Γ.raagGen v)` and hence vanishes in `PSO(A(Γ))`.
3. **Mutual-inverse homomorphisms**:
   - `dayWadeToPSO : A(Θ(Γ)) →* PSO(A(Γ))` sends each Type I vertex `α_e^v` to the product of
     `[P_v^A]` over the branch of `e`, and each Type II vertex `β_i^v` to the product over the
     `(i + 1)`-th component of `S_v^Γ`. Adjacency commutation uses the complementation trick
     (avoiding `[w]_v` and `[v]_w`) together with `deletedStarComponentSet_cases_of_not_adj`.
   - `psoToDayWade : PSO(A(Γ)) →* A(Θ(Γ))` is defined on Toinet's presentation of `PSA(A(Γ))` via
     the coboundary coefficients `ε` (where `(R1)` follows from non-obstruction and `(R2)` cancels
     the separating edge `s([w]_v, L_v)`), and descends to `PSO(A(Γ))` because the row sums of `ε`
     vanish.

## Main results

- `PaperLib.RightAngledArtinGroup.dayWadeEquiv`: explicit group isomorphism
  `pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup` when `V` is finite and
  every `supportGraph Γ v` is acyclic.
- `PaperLib.RightAngledArtinGroup.pureSymmetricOuterSubgroup_equiv_dayWade_of_isAcyclic`
  (existence form):
  `Nonempty (pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup)`.

## References

- M. B. Day and R. D. Wade, *Subspace arrangements, BNS invariants, and pure symmetric outer
  automorphisms of right-angled Artin groups*, Groups Geom. Dyn. **12** (2018), no. 1, 173--206.
-/

public section

noncomputable section

namespace PaperLib.RightAngledArtinGroup

open _root_.SimpleGraph hiding support
open _root_.SimpleGraph.RightAngledArtinGroup

/-! ### 1. Pairwise-Commuting Products over Finite Index Types -/

section CommVecHom

private lemma pairwise_comm {ι G : Type*} [Group G] {s : Set ι} {f : ι → G}
    (h : ∀ i j, Commute (f i) (f j)) :
    s.Pairwise (Function.onFun Commute f) :=
  fun i _ j _ _ ↦ h i j

private lemma commute_noncommProd_right {ι G : Type*} [Group G] (s : Finset ι) (f : ι → G)
    (hf : ∀ i j, Commute (f i) (f j)) {x : G} (hx : ∀ i ∈ s, Commute x (f i)) :
    Commute x (s.noncommProd f (pairwise_comm hf)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    exact (hx a (Finset.mem_insert_self a s)).mul_right
      (ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))

private lemma commute_noncommProd_left {ι G : Type*} [Group G] (s : Finset ι) (f : ι → G)
    (hf : ∀ i j, Commute (f i) (f j)) {y : G} (hy : ∀ i ∈ s, Commute (f i) y) :
    Commute (s.noncommProd f (pairwise_comm hf)) y :=
  (commute_noncommProd_right s f hf fun i hi ↦ (hy i hi).symm).symm

private lemma map_noncommProd_comm {ι G H : Type*} [Group G] [Group H] (φ : G →* H)
    (s : Finset ι) (f : ι → G) (hf : ∀ i j, Commute (f i) (f j)) :
    φ (s.noncommProd f (pairwise_comm hf)) =
      s.noncommProd (fun i ↦ φ (f i)) (pairwise_comm fun i j ↦ (hf i j).map φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, map_mul, ih]

private lemma noncommProd_zpow_zero {ι G : Type*} [Group G] (g : ι → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) (s : Finset ι) :
    s.noncommProd (fun i ↦ g i ^ (0 : ℤ))
      (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow 0 0) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Finset.noncommProd_empty (fun i ↦ g i ^ (0 : ℤ)) _
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, zpow_zero, one_mul, ih]

private lemma noncommProd_zpow_add {ι G : Type*} [Group G] (g : ι → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) (s : Finset ι) (a b : ι → ℤ) :
    s.noncommProd (fun i ↦ g i ^ (a i + b i))
      (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) =
      s.noncommProd (fun i ↦ g i ^ a i)
        (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) *
      s.noncommProd (fun i ↦ g i ^ b i)
        (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hx,
      zpow_add, ih]
    set pa := s.noncommProd (fun i ↦ g i ^ a i)
      (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _)
    set pb := s.noncommProd (fun i ↦ g i ^ b i)
      (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _)
    have hc : Commute (g x ^ b x) pa :=
      commute_noncommProd_right s (fun i ↦ g i ^ a i)
        (fun i j ↦ (hcomm i j).zpow_zpow _ _) fun i _ ↦ (hcomm x i).zpow_zpow _ _
    calc g x ^ a x * g x ^ b x * (pa * pb)
        = g x ^ a x * (g x ^ b x * pa) * pb := by group
      _ = g x ^ a x * (pa * g x ^ b x) * pb := by rw [hc.eq]
      _ = g x ^ a x * pa * (g x ^ b x * pb) := by group

private def commVecHom {ι G : Type*} [Fintype ι] [Group G] (g : ι → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) :
    Multiplicative (ι → ℤ) →* G where
  toFun c := Finset.univ.noncommProd (fun i ↦ g i ^ c.toAdd i)
    (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _)
  map_one' := by simpa using noncommProd_zpow_zero g hcomm Finset.univ
  map_mul' a b := by
    simpa [toAdd_mul] using noncommProd_zpow_add g hcomm Finset.univ a.toAdd b.toAdd

private lemma commVecHom_apply {ι G : Type*} [Fintype ι] [Group G] (g : ι → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) (c : Multiplicative (ι → ℤ)) :
    commVecHom g hcomm c =
      Finset.univ.noncommProd (fun i ↦ g i ^ c.toAdd i)
        (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) := rfl

private lemma commVecHom_ofAdd_single {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    (g : ι → G) (hcomm : ∀ i j, Commute (g i) (g j)) (i₀ : ι) (n : ℤ) :
    commVecHom g hcomm (Multiplicative.ofAdd (Pi.single i₀ n)) = g i₀ ^ n := by
  rw [commVecHom_apply]
  have h1 : Finset.univ = insert i₀ (Finset.univ.erase i₀) :=
    (Finset.insert_erase (Finset.mem_univ i₀)).symm
  have h2 : ∀ s : Finset ι, i₀ ∉ s →
      s.noncommProd (fun i ↦ g i ^ (Pi.single i₀ n : ι → ℤ) i)
        (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) = 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hne : a ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self a s)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Pi.single_eq_of_ne hne, zpow_zero, one_mul]
      exact ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
  calc Finset.univ.noncommProd (fun i ↦ g i ^ (Pi.single i₀ n : ι → ℤ) i)
        (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _)
      = (insert i₀ (Finset.univ.erase i₀)).noncommProd
          (fun i ↦ g i ^ (Pi.single i₀ n : ι → ℤ) i)
          (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) := by
          congr 1
    _ = g i₀ ^ n * (Finset.univ.erase i₀).noncommProd
          (fun i ↦ g i ^ (Pi.single i₀ n : ι → ℤ) i)
          (pairwise_comm fun i j ↦ (hcomm i j).zpow_zpow _ _) := by
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i₀ _),
            Pi.single_eq_same]
    _ = g i₀ ^ n := by rw [h2 _ (Finset.notMem_erase i₀ _), mul_one]

private lemma map_commVecHom {ι G H : Type*} [Fintype ι] [Group G] [Group H]
    (f : G →* H) (g : ι → G) (hcomm : ∀ i j, Commute (g i) (g j))
    (c : Multiplicative (ι → ℤ)) :
    f (commVecHom g hcomm c) =
      commVecHom (fun i ↦ f (g i)) (fun i j ↦ (hcomm i j).map f) c := by
  rw [commVecHom_apply, commVecHom_apply,
    map_noncommProd_comm f Finset.univ (fun i ↦ g i ^ c.toAdd i)
      (fun i j ↦ (hcomm i j).zpow_zpow _ _)]
  refine Finset.noncommProd_congr rfl (fun i _ ↦ map_zpow f (g i) (c.toAdd i)) _

private lemma commute_commVecHom {ι₁ ι₂ G : Type*} [Fintype ι₁] [Fintype ι₂] [Group G]
    (g₁ : ι₁ → G) (h₁ : ∀ i j, Commute (g₁ i) (g₁ j))
    (g₂ : ι₂ → G) (h₂ : ∀ i j, Commute (g₂ i) (g₂ j))
    (c₁ : ι₁ → ℤ) (c₂ : ι₂ → ℤ)
    (h : ∀ i j, c₁ i ≠ 0 → c₂ j ≠ 0 → Commute (g₁ i) (g₂ j)) :
    Commute (commVecHom g₁ h₁ (Multiplicative.ofAdd c₁))
      (commVecHom g₂ h₂ (Multiplicative.ofAdd c₂)) := by
  rw [commVecHom_apply, commVecHom_apply]
  refine commute_noncommProd_left Finset.univ (fun i ↦ g₁ i ^ c₁ i)
    (fun i j ↦ (h₁ i j).zpow_zpow _ _) fun i _ ↦ ?_
  refine commute_noncommProd_right Finset.univ (fun j ↦ g₂ j ^ c₂ j)
    (fun i j ↦ (h₂ i j).zpow_zpow _ _) fun j _ ↦ ?_
  by_cases hi : c₁ i = 0
  · simp [hi]
  · by_cases hj : c₂ j = 0
    · simp [hj]
    · exact (h i j hi hj).zpow_zpow _ _

private lemma commVecHom_ofAdd_sum {ι κ G : Type*} [Fintype ι] [Fintype κ] [Group G]
    (g : ι → G) (hcomm : ∀ i j, Commute (g i) (g j)) (c : κ → ι → ℤ) :
    Finset.univ.noncommProd (fun k ↦ commVecHom g hcomm (Multiplicative.ofAdd (c k)))
      (pairwise_comm fun k₁ k₂ ↦ commute_commVecHom g hcomm g hcomm (c k₁) (c k₂)
        (fun i j _ _ ↦ hcomm i j)) =
      commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ ∑ k : κ, c k i)) := by
  classical
  have hgen : ∀ s : Finset κ,
      s.noncommProd (fun k ↦ commVecHom g hcomm (Multiplicative.ofAdd (c k)))
        (pairwise_comm fun k₁ k₂ ↦ commute_commVecHom g hcomm g hcomm (c k₁) (c k₂)
          (fun i j _ _ ↦ hcomm i j)) =
        commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ ∑ k ∈ s, c k i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.noncommProd_empty, Finset.sum_empty]
      exact (map_one (commVecHom g hcomm)).symm
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, ← map_mul, ← ofAdd_add]
      congr 1; ext i; simp [Finset.sum_insert ha]
  exact hgen Finset.univ

private lemma commVecHom_ofAdd_sum_smul {ι κ G : Type*} [Fintype ι] [Fintype κ] [Group G]
    (g : ι → G) (hcomm : ∀ i j, Commute (g i) (g j)) (w : κ → ℤ) (c : κ → ι → ℤ) :
    Finset.univ.noncommProd
      (fun k ↦ commVecHom g hcomm (Multiplicative.ofAdd (c k)) ^ w k)
      (pairwise_comm fun k₁ k₂ ↦ (commute_commVecHom g hcomm g hcomm (c k₁) (c k₂)
        (fun i j _ _ ↦ hcomm i j)).zpow_zpow _ _) =
      commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ ∑ k : κ, w k * c k i)) := by
  have h1 : ∀ k, commVecHom g hcomm (Multiplicative.ofAdd (c k)) ^ w k =
      commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ w k * c k i)) := fun k ↦ by
    rw [← map_zpow]
    congr 1
  calc _ = Finset.univ.noncommProd
        (fun k ↦ commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ w k * c k i)))
        (pairwise_comm fun k₁ k₂ ↦ commute_commVecHom g hcomm g hcomm _ _
          (fun i j _ _ ↦ hcomm i j)) :=
        Finset.noncommProd_congr rfl (fun k _ ↦ h1 k) _
    _ = commVecHom g hcomm (Multiplicative.ofAdd (fun i ↦ ∑ k : κ, w k * c k i)) :=
        commVecHom_ofAdd_sum g hcomm (fun k i ↦ w k * c k i)

end CommVecHom

/-! ### 2. Forest Cut-Basis for Finite Acyclic Graphs -/

section ForestCutBasis

variable {α : Type*}

private def forestRoot {F : SimpleGraph α} (K : F.ConnectedComponent) : α :=
  K.nonempty_supp.some

private lemma forestRoot_mem {F : SimpleGraph α} (K : F.ConnectedComponent) :
    F.connectedComponentMk (forestRoot K) = K :=
  K.nonempty_supp.some_mem

private lemma forestRoot_reachable (F : SimpleGraph α) (a : α) :
    F.Reachable (forestRoot (F.connectedComponentMk a)) a :=
  ConnectedComponent.exact (forestRoot_mem (F.connectedComponentMk a))

private def forestPath (F : SimpleGraph α) (a : α) :
    F.Path (forestRoot (F.connectedComponentMk a)) a := by
  classical
  exact (forestRoot_reachable F a).some.toPath

private lemma forestPath_eq {F : SimpleGraph α} (hF : F.IsAcyclic) (a : α)
    (p : F.Path (forestRoot (F.connectedComponentMk a)) a) :
    p = forestPath F a :=
  (hF.subsingleton_path _ _).elim p (forestPath F a)

private lemma forestPath_edges_root {F : SimpleGraph α} (hF : F.IsAcyclic)
    (K : F.ConnectedComponent) :
    (forestPath F (forestRoot K)).val.edges = [] := by
  have hmk : F.connectedComponentMk (forestRoot K) = K := forestRoot_mem K
  let p : F.Path (forestRoot (F.connectedComponentMk (forestRoot K))) (forestRoot K) :=
    ⟨Walk.nil.copy (congrArg forestRoot hmk).symm rfl, by simp⟩
  have heq := congrArg (fun q : F.Path _ _ ↦ q.val.edges) (forestPath_eq hF (forestRoot K) p)
  simpa [p] using heq.symm

private def forestBranch {F : SimpleGraph α} (e : F.edgeSet) : Set α :=
  { a | e.val ∈ (forestPath F a).val.edges }

private lemma mem_forestBranch_iff {F : SimpleGraph α} (e : F.edgeSet) (a : α) :
    a ∈ forestBranch e ↔ e.val ∈ (forestPath F a).val.edges := Iff.rfl

private lemma forestRoot_notMem_forestBranch {F : SimpleGraph α} (hF : F.IsAcyclic)
    (e : F.edgeSet) (K : F.ConnectedComponent) :
    forestRoot K ∉ forestBranch e := by
  rw [mem_forestBranch_iff, forestPath_edges_root hF K]
  simp

private lemma forestPath_edges_of_adj {F : SimpleGraph α} (hF : F.IsAcyclic) {x y : α}
    (hadj : F.Adj x y) :
    ((forestPath F y).val.edges = (forestPath F x).val.edges ++ [s(x, y)] ∧
      s(x, y) ∉ (forestPath F x).val.edges) ∨
    ((forestPath F x).val.edges = (forestPath F y).val.edges ++ [s(y, x)] ∧
      s(y, x) ∉ (forestPath F y).val.edges) := by
  have hc : F.connectedComponentMk x = F.connectedComponentMk y :=
    ConnectedComponent.sound hadj.reachable
  set r := forestRoot (F.connectedComponentMk x)
  let px : F.Path r x := forestPath F x
  let py : F.Path r y :=
    ⟨(forestPath F y).val.copy (congrArg forestRoot hc.symm) rfl, by simp⟩
  have hpy_edges : py.val.edges = (forestPath F y).val.edges := by simp [py]
  by_cases hx : x ∈ py.val.support
  · left
    have hcat : py.val = px.val.concat hadj := hF.path_concat px.property py.property hadj hx
    have hedges : (forestPath F y).val.edges = (forestPath F x).val.edges ++ [s(x, y)] := by
      rw [← hpy_edges, hcat, Walk.edges_concat, List.concat_eq_append]
    have hnodup : ((forestPath F x).val.edges ++ [s(x, y)]).Nodup := by
      rw [← hedges]; exact (forestPath F y).property.edges_nodup
    have hnotmem : s(x, y) ∉ (forestPath F x).val.edges := fun hm ↦
      (List.nodup_append.mp hnodup).2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl
    exact ⟨hedges, hnotmem⟩
  · right
    have hy : y ∈ px.val.support :=
      hF.mem_support_of_ne_mem_support_of_adj_of_isPath px.property py.property hadj hx
    have hcat : px.val = py.val.concat hadj.symm :=
        hF.path_concat py.property px.property hadj.symm hy
    have hedges : (forestPath F x).val.edges = (forestPath F y).val.edges ++ [s(y, x)] := by
      rw [← hpy_edges]
      exact (congrArg Walk.edges hcat).trans ((Walk.edges_concat _ _).trans (List.concat_eq_append))
    have hnodup : ((forestPath F y).val.edges ++ [s(y, x)]).Nodup := by
      rw [← hedges]; exact (forestPath F x).property.edges_nodup
    have hnotmem : s(y, x) ∉ (forestPath F y).val.edges := fun hm ↦
      (List.nodup_append.mp hnodup).2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl
    exact ⟨hedges, hnotmem⟩

private lemma mem_forestBranch_iff_of_adj {F : SimpleGraph α} (hF : F.IsAcyclic)
    (e : F.edgeSet) {x y : α} (hadj : F.Adj x y) (hne : e.val ≠ s(x, y)) :
    x ∈ forestBranch e ↔ y ∈ forestBranch e := by
  simp only [mem_forestBranch_iff]
  rcases forestPath_edges_of_adj hF hadj with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h' ↦ h'.resolve_right hne⟩
  · rw [h, List.mem_append, List.mem_singleton, Sym2.eq_swap]
    exact ⟨fun h' ↦ h'.resolve_right hne, Or.inl⟩

private lemma exists_oriented_edge {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) :
    ∃ u d : α, e.val = s(u, d) ∧ u ∉ forestBranch e ∧ d ∈ forestBranch e := by
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ x y =>
    have hadj : F.Adj x y := he₀
    rcases forestPath_edges_of_adj hF hadj with ⟨h, hnot⟩ | ⟨h, hnot⟩
    · refine ⟨x, y, rfl, hnot, ?_⟩
      change s(x, y) ∈ (forestPath F y).val.edges; rw [h]; simp
    · refine ⟨y, x, Sym2.eq_swap, by simpa [mem_forestBranch_iff, Sym2.eq_swap] using hnot, ?_⟩
      change s(x, y) ∈ (forestPath F x).val.edges; rw [h, Sym2.eq_swap]; simp

private def edgeParent {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) : α :=
  (exists_oriented_edge hF e).choose

private def edgeChild {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) : α :=
  (exists_oriented_edge hF e).choose_spec.choose

private lemma edge_eq_mk_parent_child {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) :
    e.val = s(edgeParent hF e, edgeChild hF e) :=
  (exists_oriented_edge hF e).choose_spec.choose_spec.1

private lemma edgeParent_notMem_forestBranch {F : SimpleGraph α} (hF : F.IsAcyclic)
    (e : F.edgeSet) : edgeParent hF e ∉ forestBranch e :=
  (exists_oriented_edge hF e).choose_spec.choose_spec.2.1

private lemma edgeChild_mem_forestBranch {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) :
    edgeChild hF e ∈ forestBranch e := (exists_oriented_edge hF e).choose_spec.choose_spec.2.2

private lemma edgeParent_adj_edgeChild {F : SimpleGraph α} (hF : F.IsAcyclic) (e : F.edgeSet) :
    F.Adj (edgeParent hF e) (edgeChild hF e) := by
  have hm := e.property; rw [edge_eq_mk_parent_child hF e] at hm; exact hm

private lemma eq_edgeParent_and_edgeChild {F : SimpleGraph α} (hF : F.IsAcyclic)
    (e : F.edgeSet) {u d : α} (he : e.val = s(u, d))
    (hu : u ∉ forestBranch e) (hd : d ∈ forestBranch e) :
    u = edgeParent hF e ∧ d = edgeChild hF e := by
  rcases Sym2.eq_iff.mp (he.symm.trans (edge_eq_mk_parent_child hF e)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (edgeParent_notMem_forestBranch hF e hd).elim

private def dartEdge {F : SimpleGraph α} (d : F.Dart) : F.edgeSet :=
  ⟨d.edge, F.mem_edgeSet.mpr d.adj⟩

private lemma darts_oriented_of_path_from_root {F : SimpleGraph α} (hF : F.IsAcyclic)
    {r b : α} (p : F.Walk r b) (hp : p.IsPath)
    (hr : r = forestRoot (F.connectedComponentMk r)) :
    ∀ d ∈ p.darts,
      d.fst = edgeParent hF (dartEdge d) ∧ d.snd = edgeChild hF (dartEdge d) := by
  suffices ∀ n : ℕ, ∀ {b : α} (p : F.Walk r b), p.length = n → p.IsPath →
      ∀ d ∈ p.darts,
        d.fst = edgeParent hF (dartEdge d) ∧ d.snd = edgeChild hF (dartEdge d) from
    this p.length p rfl hp
  intro n
  induction n with
  | zero =>
    intro b p hlen _ d hd
    cases p with
    | nil => simp at hd
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro b p hlen hp
    have hnil : ¬ p.Nil := by intro h; cases h; simp at hlen
    let q : F.Walk r p.penultimate := p.dropLast
    have hadj : F.Adj p.penultimate b := p.adj_penultimate hnil
    have hcat : q.concat hadj = p := p.concat_dropLast hadj
    have hq_len : q.length = m := by
      have := congrArg Walk.length hcat; rw [Walk.length_concat] at this; omega
    have hq_path : q.IsPath := by rw [← hcat] at hp; exact hp.of_append_left
    have hrb : F.connectedComponentMk r = F.connectedComponentMk b :=
      ConnectedComponent.sound p.reachable
    have hrp : F.connectedComponentMk r = F.connectedComponentMk p.penultimate :=
      ConnectedComponent.sound q.reachable
    have hp_eq : (forestPath F b).val.edges = p.edges := by
      let p' : F.Path (forestRoot (F.connectedComponentMk b)) b :=
        ⟨p.copy (hr.trans (congrArg forestRoot hrb)) rfl, by simpa using hp⟩
      simpa [p'] using (congrArg (fun w : F.Path _ _ ↦ w.val.edges) (forestPath_eq hF b p')).symm
    have hq_eq : (forestPath F p.penultimate).val.edges = q.edges := by
      let q' : F.Path (forestRoot (F.connectedComponentMk p.penultimate)) p.penultimate :=
        ⟨q.copy (hr.trans (congrArg forestRoot hrp)) rfl, by simpa using hq_path⟩
      simpa [q'] using
        (congrArg (fun w : F.Path _ _ ↦ w.val.edges) (forestPath_eq hF p.penultimate q')).symm
    intro d hd
    rw [← hcat, Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
    rcases hd with hdq | rfl
    · exact ih q hq_len hq_path d hdq
    · have hpe : p.edges = q.edges ++ [s(p.penultimate, b)] :=
        (congrArg Walk.edges hcat.symm).trans
          ((Walk.edges_concat q hadj).trans List.concat_eq_append)
      refine eq_edgeParent_and_edgeChild hF (dartEdge ⟨(p.penultimate, b), hadj⟩) rfl ?_ ?_
      · rw [mem_forestBranch_iff, hq_eq]
        intro hm
        have hnd : (q.edges ++ [s(p.penultimate, b)]).Nodup := hpe ▸ hp.edges_nodup
        exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl
      · rw [mem_forestBranch_iff, hp_eq, hpe]
        simp [dartEdge]

private lemma sum_darts_sub {F : SimpleGraph α} {u v : α} (p : F.Walk u v) (f : α → ℤ) :
    (p.darts.map fun d ↦ f d.snd - f d.fst).sum = f v - f u := by
  induction p with
  | nil => simp
  | cons hadj q ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

private def epsTypeI {F : SimpleGraph α} [DecidableEq α] (hF : F.IsAcyclic)
    (e : F.edgeSet) (a : α) : ℤ :=
  (if a = edgeChild hF e then 1 else 0) - (if a = edgeParent hF e then 1 else 0)

private def chiTypeI {F : SimpleGraph α} (e : F.edgeSet) (a : α) : ℤ := by
  classical exact if a ∈ forestBranch e then 1 else 0

private lemma sum_epsTypeI_eq_zero {F : SimpleGraph α} [Fintype α] [DecidableEq α]
    (hF : F.IsAcyclic) (e : F.edgeSet) : ∑ a : α, epsTypeI hF e a = 0 := by
  simp [epsTypeI, Finset.sum_sub_distrib]

private lemma sum_chiTypeI_mul_epsTypeI {F : SimpleGraph α} [Fintype α] [DecidableEq α]
    (hF : F.IsAcyclic) (e₀ e : F.edgeSet) :
    ∑ a : α, chiTypeI e₀ a * epsTypeI hF e a = if e = e₀ then 1 else 0 := by
  have h1 : ∑ a : α, chiTypeI e₀ a * epsTypeI hF e a =
      chiTypeI e₀ (edgeChild hF e) - chiTypeI e₀ (edgeParent hF e) := by
    simp [epsTypeI, mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  by_cases heq : e = e₀
  · subst heq; classical
    simp [chiTypeI, edgeChild_mem_forestBranch hF e, edgeParent_notMem_forestBranch hF e]
  · have hne : e₀.val ≠ s(edgeParent hF e, edgeChild hF e) := by
      rw [← edge_eq_mk_parent_child hF e]; exact fun h ↦ heq (Subtype.ext h.symm)
    have hiff := mem_forestBranch_iff_of_adj hF e₀ (edgeParent_adj_edgeChild hF e) hne
    classical simp [chiTypeI, heq, hiff]

private lemma sum_epsTypeI_mul_chiTypeI {F : SimpleGraph α} [DecidableEq α]
    [Fintype F.edgeSet] (hF : F.IsAcyclic) (a b : α) :
    ∑ e : F.edgeSet, epsTypeI hF e a * chiTypeI e b =
      (if a = b then 1 else 0) -
        (if a = forestRoot (F.connectedComponentMk b) then 1 else 0) := by
  classical
  let p := forestPath F b
  have hr : forestRoot (F.connectedComponentMk b) =
      forestRoot (F.connectedComponentMk (forestRoot (F.connectedComponentMk b))) := by
    rw [forestRoot_mem]
  have horient := darts_oriented_of_path_from_root hF p.val p.property hr
  let L : List F.edgeSet := p.val.darts.map dartEdge
  have hL_nodup : L.Nodup := by
    have hmap : L.map Subtype.val = p.val.edges := by simp [L, dartEdge, Walk.edges]
    exact List.Nodup.of_map Subtype.val (hmap ▸ p.property.edges_nodup)
  have hmem_L : ∀ e : F.edgeSet, e ∈ L ↔ b ∈ forestBranch e := by
    intro e
    simp only [L, List.mem_map, mem_forestBranch_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact List.mem_map_of_mem hd
    · intro he
      rw [Walk.edges] at he
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
      exact ⟨d, hd, Subtype.ext hde⟩
  have h1 : ∑ e : F.edgeSet, epsTypeI hF e a * chiTypeI e b =
      ∑ e ∈ Finset.univ.filter (fun e : F.edgeSet ↦ b ∈ forestBranch e), epsTypeI hF e a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [chiTypeI]
  have hfilt : Finset.univ.filter (fun e : F.edgeSet ↦ b ∈ forestBranch e) = L.toFinset := by
    ext e; simp [hmem_L]
  rw [h1, hfilt, List.sum_toFinset _ hL_nodup, List.map_map]
  have hmap_eq : p.val.darts.map (fun d ↦ epsTypeI hF (dartEdge d) a) =
      p.val.darts.map (fun d ↦ (if a = d.snd then (1 : ℤ) else 0) -
        (if a = d.fst then 1 else 0)) := by
    refine List.map_congr_left fun d hd ↦ ?_
    obtain ⟨h1, h2⟩ := horient d hd
    simp only [epsTypeI, ← h1, ← h2]
  rw [show (fun x ↦ epsTypeI hF x a) ∘ dartEdge = fun d ↦ epsTypeI hF (dartEdge d) a from rfl,
    hmap_eq]
  exact sum_darts_sub p.val (fun x ↦ if a = x then 1 else 0)

/-! #### Component Enumeration and Type II Basis Coefficients -/

private def compEquiv (F : SimpleGraph α) [Fintype α] :
    F.ConnectedComponent ≃ Fin (Nat.card F.ConnectedComponent) := by
  classical
  let _ : Fintype F.ConnectedComponent := Fintype.ofFinite _
  exact (Fintype.equivFin F.ConnectedComponent).trans
    (finCongr (Nat.card_eq_fintype_card (α := F.ConnectedComponent)).symm)

private def compZero (F : SimpleGraph α) [Fintype α] (h : 0 < Nat.card F.ConnectedComponent) :
    F.ConnectedComponent :=
  (compEquiv F).symm ⟨0, h⟩

private def compSucc (F : SimpleGraph α) [Fintype α]
    (i : Fin (Nat.card F.ConnectedComponent - 1)) :
    F.ConnectedComponent :=
  (compEquiv F).symm ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma compSucc_ne_compZero (F : SimpleGraph α) [Fintype α]
    (i : Fin (Nat.card F.ConnectedComponent - 1)) :
    compSucc F i ≠ compZero F (by have := i.isLt; omega) := by
  intro h
  have h1 := (compEquiv F).symm.injective h
  have h2 := congrArg Fin.val h1
  simp at h2

private lemma compSucc_injective (F : SimpleGraph α) [Fintype α] :
    Function.Injective (compSucc F) := by
  intro i j h
  have h1 := (compEquiv F).symm.injective h
  have h2 := congrArg Fin.val h1
  exact Fin.ext (by simp at h2; omega)

private def epsTypeII (F : SimpleGraph α) [Fintype α] [DecidableEq α]
    (i : Fin (Nat.card F.ConnectedComponent - 1)) (a : α) : ℤ :=
  (if a = forestRoot (compSucc F i) then 1 else 0) -
    (if a = forestRoot (compZero F (by have := i.isLt; omega)) then 1 else 0)

private def chiTypeII (F : SimpleGraph α) [Fintype α]
    (i : Fin (Nat.card F.ConnectedComponent - 1)) (a : α) : ℤ := by
  classical
  exact if F.connectedComponentMk a = compSucc F i then 1 else 0

private lemma sum_epsTypeII_eq_zero (F : SimpleGraph α) [Fintype α] [DecidableEq α]
    (i : Fin (Nat.card F.ConnectedComponent - 1)) :
    ∑ a : α, epsTypeII F i a = 0 := by
  simp [epsTypeII, Finset.sum_sub_distrib]

private lemma sum_chiTypeI_mul_epsTypeII {F : SimpleGraph α} [Fintype α] [DecidableEq α]
    (hF : F.IsAcyclic) (e : F.edgeSet) (i : Fin (Nat.card F.ConnectedComponent - 1)) :
    ∑ a : α, chiTypeI e a * epsTypeII F i a = 0 := by
  have h1 : ∑ a : α, chiTypeI e a * epsTypeII F i a =
      chiTypeI e (forestRoot (compSucc F i)) -
        chiTypeI e (forestRoot (compZero F (by have := i.isLt; omega))) := by
    simp [epsTypeII, mul_sub, Finset.sum_sub_distrib]
  classical
  rw [h1]
  simp [chiTypeI, forestRoot_notMem_forestBranch hF e]

private lemma sum_chiTypeII_mul_epsTypeI {F : SimpleGraph α} [Fintype α] [DecidableEq α]
    (hF : F.IsAcyclic) (j : Fin (Nat.card F.ConnectedComponent - 1)) (e : F.edgeSet) :
    ∑ a : α, chiTypeII F j a * epsTypeI hF e a = 0 := by
  have h1 : ∑ a : α, chiTypeII F j a * epsTypeI hF e a =
      chiTypeII F j (edgeChild hF e) - chiTypeII F j (edgeParent hF e) := by
    simp [epsTypeI, mul_sub, Finset.sum_sub_distrib]
  have hcomp : F.connectedComponentMk (edgeChild hF e) =
      F.connectedComponentMk (edgeParent hF e) :=
    ConnectedComponent.sound (edgeParent_adj_edgeChild hF e).symm.reachable
  classical
  rw [h1]
  simp [chiTypeII, hcomp]

private lemma sum_chiTypeII_mul_epsTypeII (F : SimpleGraph α) [Fintype α] [DecidableEq α]
    (j i : Fin (Nat.card F.ConnectedComponent - 1)) :
    ∑ a : α, chiTypeII F j a * epsTypeII F i a = if i = j then 1 else 0 := by
  have h1 : ∑ a : α, chiTypeII F j a * epsTypeII F i a =
      chiTypeII F j (forestRoot (compSucc F i)) -
        chiTypeII F j (forestRoot (compZero F (by have := i.isLt; omega))) := by
    simp [epsTypeII, mul_sub, Finset.sum_sub_distrib]
  classical
  rw [h1]
  simp [chiTypeII, forestRoot_mem, (compSucc_injective F).eq_iff,
    (compSucc_ne_compZero F j).symm]

private lemma sum_epsTypeII_mul_chiTypeII (F : SimpleGraph α) [Fintype α] [DecidableEq α]
    (a b : α) :
    ∑ i : Fin (Nat.card F.ConnectedComponent - 1), epsTypeII F i a * chiTypeII F i b =
      (if a = forestRoot (F.connectedComponentMk b) then 1 else 0) -
        (if a = forestRoot (compZero F (Nat.card_pos_iff.mpr ⟨⟨F.connectedComponentMk b⟩,
          Finite.of_fintype _⟩)) then 1 else 0) := by
  classical
  have hpos : 0 < Nat.card F.ConnectedComponent :=
    Nat.card_pos_iff.mpr ⟨⟨F.connectedComponentMk b⟩, Finite.of_fintype _⟩
  set k := compEquiv F (F.connectedComponentMk b) with hk_def
  by_cases hk : k.val = 0
  · have hK0 : F.connectedComponentMk b = compZero F hpos := by
      apply (compEquiv F).injective
      simp only [compZero, Equiv.apply_symm_apply, ← hk_def]
      exact Fin.ext hk
    rw [hK0, sub_self]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [chiTypeII, hK0, (compSucc_ne_compZero F i).symm]
  · let j : Fin (Nat.card F.ConnectedComponent - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hKj : F.connectedComponentMk b = compSucc F j := by
      apply (compEquiv F).injective
      simp only [compSucc, Equiv.apply_symm_apply, ← hk_def]
      exact Fin.ext (by dsimp [j]; omega)
    rw [hKj]
    have hterm : ∀ i : Fin (Nat.card F.ConnectedComponent - 1),
        epsTypeII F i a * chiTypeII F i b =
          if i = j then epsTypeII F j a else 0 := by
      intro i
      simp only [chiTypeII, hKj, eq_comm (a := compSucc F j),
        (compSucc_injective F).eq_iff]
      split_ifs with hij
      · subst hij; exact mul_one _
      · exact mul_zero _
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp [epsTypeII]

end ForestCutBasis

/-! ### 3. Inner Automorphism Relations and Descent to `PSO(A(Γ))` -/

section InnerAndDescent

variable {V : Type*}

private def psaToPso (Γ : SimpleGraph V) :
    pureSymmetricAutSubgroup Γ →* pureSymmetricOuterSubgroup Γ where
  toFun φ := ⟨MulAut.outAutMk Γ.RightAngledArtinGroup φ.val,
    outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr φ.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private lemma psaToPso_surjective (Γ : SimpleGraph V) :
    Function.Surjective (psaToPso Γ) := by
  rintro ⟨x, hx⟩
  obtain ⟨φ, hφ, rfl⟩ := hx
  exact ⟨⟨φ, hφ⟩, rfl⟩

private def psoGen (Γ : SimpleGraph V) (v : V) (A : (deletedStar Γ v).ConnectedComponent) :
    pureSymmetricOuterSubgroup Γ :=
  psaToPso Γ (pconjSub Γ v A)

private lemma commute_pconjSub_same_vert (Γ : SimpleGraph V) (v : V)
    (A B : (deletedStar Γ v).ConnectedComponent) :
    Commute (pconjSub Γ v A) (pconjSub Γ v B) :=
  commute_pconjSub_of_isToinetCommPair ((isToinetCommPair_iff Γ ⟨v, A⟩ ⟨v, B⟩).mpr (Or.inl rfl))

private lemma commute_partialConj_same_vert (Γ : SimpleGraph V) (v : V)
    (A B : (deletedStar Γ v).ConnectedComponent) :
    Commute (partialConj Γ v A) (partialConj Γ v B) := by
  simpa using (commute_pconjSub_same_vert Γ v A B).map (pureSymmetricAutSubgroup Γ).subtype

private lemma commute_psoGen_same_vert (Γ : SimpleGraph V) (v : V)
    (A B : (deletedStar Γ v).ConnectedComponent) :
    Commute (psoGen Γ v A) (psoGen Γ v B) :=
  (commute_pconjSub_same_vert Γ v A B).map (psaToPso Γ)

private lemma noncommProd_partialConj_raagGen (Γ : SimpleGraph V) (v : V)
    (s : Finset (deletedStar Γ v).ConnectedComponent) (u : V) :
    (s.noncommProd (fun A ↦ partialConj Γ v A)
      (pairwise_comm (commute_partialConj_same_vert Γ v))) (Γ.raagGen u) =
      by
        classical
        exact if ∃ A ∈ s, u ∈ deletedStarComponentSet Γ v A then
          Γ.raagGen v * Γ.raagGen u * (Γ.raagGen v)⁻¹
        else Γ.raagGen u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert A s hAs ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hAs, MulAut.mul_apply, ih]
    have hvA : v ∉ deletedStarComponentSet Γ v A :=
      fun hv ↦ notMem_closedStar_of_mem_deletedStarComponentSet hv (self_mem_closedStar Γ v)
    by_cases huA : u ∈ deletedStarComponentSet Γ v A
    · have hnotS : ¬ ∃ B ∈ s, u ∈ deletedStarComponentSet Γ v B := by
        rintro ⟨B, hBs, huB⟩
        have hAB : A = B := huA.2.symm.trans huB.2
        exact hAs (hAB ▸ hBs)
      have hex : ∃ B ∈ insert A s, u ∈ deletedStarComponentSet Γ v B :=
        ⟨A, Finset.mem_insert_self A s, huA⟩
      simp only [hnotS, hex, ↓reduceIte]
      exact partialConj_raagGen_of_mem Γ v A huA
    · have hequiv : (∃ B ∈ insert A s, u ∈ deletedStarComponentSet Γ v B) ↔
          ∃ B ∈ s, u ∈ deletedStarComponentSet Γ v B := by
        constructor
        · rintro ⟨B, hB, huB⟩
          rcases Finset.mem_insert.mp hB with rfl | hBs
          · exact (huA huB).elim
          · exact ⟨B, hBs, huB⟩
        · rintro ⟨B, hBs, huB⟩
          exact ⟨B, Finset.mem_insert_of_mem hBs, huB⟩
      simp only [hequiv]
      split_ifs
      · simp only [map_mul, map_inv, partialConj_raagGen_of_notMem Γ v A hvA,
          partialConj_raagGen_of_notMem Γ v A huA]
      · exact partialConj_raagGen_of_notMem Γ v A huA

private lemma commVecHom_pconjSub_ones_eq_conj (Γ : SimpleGraph V) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent] :
    (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))).val = MulAut.conj (Γ.raagGen v) := by
  apply MulEquiv.toMonoidHom_injective
  refine Γ.raag_hom_ext fun u ↦ ?_
  have hval : (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))).val =
      Finset.univ.noncommProd (fun A ↦ partialConj Γ v A)
        (pairwise_comm (commute_partialConj_same_vert Γ v)) := by
    rw [commVecHom_apply]
    have h1 := map_noncommProd_comm (pureSymmetricAutSubgroup Γ).subtype Finset.univ
      (fun A ↦ pconjSub Γ v A ^ (1 : ℤ))
      (fun A B ↦ (commute_pconjSub_same_vert Γ v A B).zpow_zpow 1 1)
    refine h1.trans (Finset.noncommProd_congr rfl (fun A _ ↦ ?_) _)
    simp
  change (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))).val (Γ.raagGen u) =
    Γ.raagGen v * Γ.raagGen u * (Γ.raagGen v)⁻¹
  rw [hval, noncommProd_partialConj_raagGen]
  classical
  by_cases hu : u ∈ closedStar Γ v
  · have hno : ¬ ∃ A ∈ (Finset.univ : Finset (deletedStar Γ v).ConnectedComponent),
        u ∈ deletedStarComponentSet Γ v A := by
      rintro ⟨A, _, huA⟩; exact notMem_closedStar_of_mem_deletedStarComponentSet huA hu
    simp only [hno, ↓reduceIte]
    rcases mem_closedStar_iff.mp hu with rfl | hadj
    · group
    · rw [(Γ.commute_raagGen_of_adj hadj).eq]; group
  · have hex : ∃ A ∈ (Finset.univ : Finset (deletedStar Γ v).ConnectedComponent),
        u ∈ deletedStarComponentSet Γ v A :=
      ⟨deletedStarComponent Γ v hu, Finset.mem_univ _, mem_deletedStarComponentSet_self Γ v hu⟩
    simp only [hex, ↓reduceIte]

private lemma commVecHom_psoGen_ones (Γ : SimpleGraph V) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent] :
    commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1)) = 1 := by
  have hmap : psaToPso Γ (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))) =
      commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
        (Multiplicative.ofAdd (fun _ ↦ 1)) :=
    map_commVecHom (psaToPso Γ) (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))
  rw [← hmap]
  apply Subtype.ext
  change MulAut.outAutMk Γ.RightAngledArtinGroup
    (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))).val = 1
  rw [commVecHom_pconjSub_ones_eq_conj Γ v]
  exact MulAut.outAutMk_conj (Γ.raagGen v)

private lemma eq_one_of_mem_innerAut [Finite V] {H : Type*} [Group H] (Γ : SimpleGraph V)
    (f : pureSymmetricAutSubgroup Γ →* H)
    (hinner : ∀ (v : V) [Fintype (deletedStar Γ v).ConnectedComponent],
      f (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
        (Multiplicative.ofAdd (fun _ ↦ 1))) = 1)
    {φ : pureSymmetricAutSubgroup Γ}
    (hmem : φ.val ∈ MulAut.innerAut Γ.RightAngledArtinGroup) :
    f φ = 1 := by
  obtain ⟨g, hg⟩ := hmem
  let conjSub : Γ.RightAngledArtinGroup →* pureSymmetricAutSubgroup Γ :=
    { toFun := fun x ↦ ⟨MulAut.conj x, innerAut_le_pureSymmetricAutSubgroup Γ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y) }
  have hcomp : f.comp conjSub = 1 := by
    refine Γ.raag_hom_ext fun v ↦ ?_
    change f (conjSub (Γ.raagGen v)) = 1
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    have heq : conjSub (Γ.raagGen v) =
        commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
          (Multiplicative.ofAdd (fun _ ↦ 1)) :=
      Subtype.ext (commVecHom_pconjSub_ones_eq_conj Γ v).symm
    rw [heq]
    exact hinner v
  have hφ : φ = conjSub g := Subtype.ext hg.symm
  rw [hφ]
  exact congrArg (fun h : Γ.RightAngledArtinGroup →* H ↦ h g) hcomp

private def descendPsaToPso [Finite V] {H : Type*} [Group H] (Γ : SimpleGraph V)
    (f : pureSymmetricAutSubgroup Γ →* H)
    (hinner : ∀ (v : V) [Fintype (deletedStar Γ v).ConnectedComponent],
      f (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
        (Multiplicative.ofAdd (fun _ ↦ 1))) = 1) :
    pureSymmetricOuterSubgroup Γ →* H where
  toFun x := f (psaToPso_surjective Γ x).choose
  map_one' := by
    have hspec := (psaToPso_surjective Γ 1).choose_spec
    have hmem : (psaToPso_surjective Γ 1).choose.val ∈ MulAut.innerAut Γ.RightAngledArtinGroup :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hspec)
    exact eq_one_of_mem_innerAut Γ f hinner hmem
  map_mul' x y := by
    set a := (psaToPso_surjective Γ x).choose
    set b := (psaToPso_surjective Γ y).choose
    set c := (psaToPso_surjective Γ (x * y)).choose
    have ha : psaToPso Γ a = x := (psaToPso_surjective Γ x).choose_spec
    have hb : psaToPso Γ b = y := (psaToPso_surjective Γ y).choose_spec
    have hc : psaToPso Γ c = x * y := (psaToPso_surjective Γ (x * y)).choose_spec
    have hquot : psaToPso Γ ((a * b)⁻¹ * c) = 1 := by
      rw [map_mul, map_inv, map_mul, ha, hb, hc, inv_mul_cancel]
    have hmem : ((a * b)⁻¹ * c).val ∈ MulAut.innerAut Γ.RightAngledArtinGroup :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hquot)
    have h1 := eq_one_of_mem_innerAut Γ f hinner hmem
    rw [map_mul, map_inv, map_mul] at h1
    calc f c = (f a * f b) * ((f a * f b)⁻¹ * f c) := by group
      _ = f a * f b := by rw [h1, mul_one]

private lemma descendPsaToPso_psaToPso [Finite V] {H : Type*} [Group H] (Γ : SimpleGraph V)
    (f : pureSymmetricAutSubgroup Γ →* H)
    (hinner : ∀ (v : V) [Fintype (deletedStar Γ v).ConnectedComponent],
      f (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
        (Multiplicative.ofAdd (fun _ ↦ 1))) = 1)
    (φ : pureSymmetricAutSubgroup Γ) :
    descendPsaToPso Γ f hinner (psaToPso Γ φ) = f φ := by
  set ψ := (psaToPso_surjective Γ (psaToPso Γ φ)).choose
  have hψ : psaToPso Γ ψ = psaToPso Γ φ := (psaToPso_surjective Γ (psaToPso Γ φ)).choose_spec
  have hquot : psaToPso Γ (φ⁻¹ * ψ) = 1 := by
    rw [map_mul, map_inv, hψ, inv_mul_cancel]
  have hmem : (φ⁻¹ * ψ).val ∈ MulAut.innerAut Γ.RightAngledArtinGroup :=
    (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hquot)
  have h1 := eq_one_of_mem_innerAut Γ f hinner hmem
  rw [map_mul, map_inv] at h1
  change f ψ = f φ
  calc f ψ = f φ * ((f φ)⁻¹ * f ψ) := by group
    _ = f φ := by rw [h1, mul_one]

end InnerAndDescent

/-! ### 4. The Mutual-Inverse Homomorphisms and Day--Wade Isomorphism -/

section DayWadeIsomorphism

variable {V : Type*}

private abbrev DayWadeVertexAt (Γ : SimpleGraph V) (v : V) : Type _ :=
  (supportGraph Γ v).edgeSet ⊕ Fin (supportGraphComponentCount Γ v - 1)

private def embedDayWadeVertexAt (Γ : SimpleGraph V) (v : V) :
    DayWadeVertexAt Γ v → DayWadeVertex Γ
  | Sum.inl e => .typeI v e
  | Sum.inr i => .typeII v i

private lemma commute_raagGen_dayWadeVertexAt (Γ : SimpleGraph V) (v : V)
    (x y : DayWadeVertexAt Γ v) :
    Commute ((dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v x))
      ((dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v y)) := by
  by_cases hxy : embedDayWadeVertexAt Γ v x = embedDayWadeVertexAt Γ v y
  · rw [hxy]
  · refine (dayWadeGraph Γ).commute_raagGen_of_adj ?_
    rcases x with e | i <;> rcases y with f | j
    · refine ⟨hxy, ?_⟩
      rintro ⟨hne, _⟩
      exact hne rfl
    · exact dayWadeGraph_adj_typeII_right.mpr hxy
    · exact dayWadeGraph_adj_typeII_left.mpr hxy
    · exact dayWadeGraph_adj_typeII_left.mpr hxy

private def prodDayWadeAt [Finite V] (Γ : SimpleGraph V) (v : V) :
    Multiplicative (DayWadeVertexAt Γ v → ℤ) →* (dayWadeGraph Γ).RightAngledArtinGroup :=
  let _ : Fintype (DayWadeVertexAt Γ v) := Fintype.ofFinite _
  commVecHom (fun x ↦ (dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v x))
    (commute_raagGen_dayWadeVertexAt Γ v)

private lemma prodDayWadeAt_eq [Finite V] (Γ : SimpleGraph V) (v : V)
    [Fintype (DayWadeVertexAt Γ v)]
    (c : Multiplicative (DayWadeVertexAt Γ v → ℤ)) :
    prodDayWadeAt Γ v c =
      commVecHom (fun x ↦ (dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v x))
        (commute_raagGen_dayWadeVertexAt Γ v) c := by
  unfold prodDayWadeAt
  congr!

private def epsVec [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    (v : V) (A : (deletedStar Γ v).ConnectedComponent) : DayWadeVertexAt Γ v → ℤ := by
  classical
  let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
  exact fun x ↦ match x with
    | Sum.inl e => epsTypeI (hacyc v) e A
    | Sum.inr i => epsTypeII (supportGraph Γ v) i A

private def chiVec [Finite V] (Γ : SimpleGraph V) (v : V)
    (x : DayWadeVertexAt Γ v) : (deletedStar Γ v).ConnectedComponent → ℤ := by
  let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
  exact match x with
    | Sum.inl e => chiTypeI e
    | Sum.inr i => chiTypeII (supportGraph Γ v) i

private def toPSOGen [Finite V] (Γ : SimpleGraph V) (x : DayWadeVertex Γ) :
    pureSymmetricOuterSubgroup Γ :=
  match x with
  | .typeI v e =>
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
      (Multiplicative.ofAdd (chiVec Γ v (Sum.inl e)))
  | .typeII v i =>
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
      (Multiplicative.ofAdd (chiVec Γ v (Sum.inr i)))

private lemma toPSOGen_embed [Finite V] (Γ : SimpleGraph V) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent] (x : DayWadeVertexAt Γ v) :
    toPSOGen Γ (embedDayWadeVertexAt Γ v x) =
      commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
        (Multiplicative.ofAdd (chiVec Γ v x)) := by
  cases x <;> (unfold toPSOGen embedDayWadeVertexAt; congr!)

private lemma commVecHom_psoGen_compl (Γ : SimpleGraph V) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent]
    (c : (deletedStar Γ v).ConnectedComponent → ℤ) :
    commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
      (Multiplicative.ofAdd (fun A ↦ 1 - c A)) =
      (commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v) (Multiplicative.ofAdd c))⁻¹ := by
  have hmul : commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
      (Multiplicative.ofAdd (fun A ↦ 1 - c A)) *
      commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v) (Multiplicative.ofAdd c) = 1 := by
    rw [← map_mul, ← ofAdd_add]
    have hfun : (fun A ↦ 1 - c A) + c = fun _ ↦ 1 := by ext A; simp
    rw [hfun]
    exact commVecHom_psoGen_ones Γ v
  exact eq_inv_of_mul_eq_one_left hmul

private lemma commute_toPSOGen_of_adj [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    {x y : DayWadeVertex Γ} (hadj : (dayWadeGraph Γ).Adj x y) :
    Commute (toPSOGen Γ x) (toPSOGen Γ y) := by
  classical
  have hbase : ∀ (v w : V) (xv : DayWadeVertexAt Γ v) (yw : DayWadeVertexAt Γ w),
      (dayWadeGraph Γ).Adj (embedDayWadeVertexAt Γ v xv) (embedDayWadeVertexAt Γ w yw) →
      Commute (toPSOGen Γ (embedDayWadeVertexAt Γ v xv))
        (toPSOGen Γ (embedDayWadeVertexAt Γ w yw)) := by
    intro v w xv yw hxy
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype (deletedStar Γ w).ConnectedComponent := Fintype.ofFinite _
    rw [toPSOGen_embed, toPSOGen_embed]
    by_cases hvw : v = w
    · subst hvw
      exact commute_commVecHom _ _ _ _ _ _ (fun A B _ _ ↦ commute_psoGen_same_vert Γ v A B)
    · by_cases hΓadj : Γ.Adj v w
      · exact commute_commVecHom _ _ _ _ _ _ fun A B _ _ ↦
          (commute_pconjSub_of_isToinetCommPair
            ((isToinetCommPair_iff Γ ⟨v, A⟩ ⟨w, B⟩).mpr (Or.inr (Or.inl hΓadj)))).map (psaToPso Γ)
      · have hw_out : w ∉ closedStar Γ v :=
          fun h ↦ (mem_closedStar_iff.mp h).elim (Ne.symm hvw) hΓadj
        have hv_out : v ∉ closedStar Γ w :=
          fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hΓadj h'.symm)
        let C_w := deletedStarComponent Γ v hw_out
        let D_v := deletedStarComponent Γ w hv_out
        let c₁ : (deletedStar Γ v).ConnectedComponent → ℤ :=
          if chiVec Γ v xv C_w = 0 then chiVec Γ v xv else fun A ↦ 1 - chiVec Γ v xv A
        let c₂ : (deletedStar Γ w).ConnectedComponent → ℤ :=
          if chiVec Γ w yw D_v = 0 then chiVec Γ w yw else fun B ↦ 1 - chiVec Γ w yw B
        have hc₁_zero : c₁ C_w = 0 := by
          dsimp only [c₁]
          split_ifs with h
          · exact h
          · cases xv with
            | inl e => simp only [chiVec, chiTypeI] at h ⊢; split_ifs at h ⊢ <;> omega
            | inr i => simp only [chiVec, chiTypeII] at h ⊢; split_ifs at h ⊢ <;> omega
        have hc₂_zero : c₂ D_v = 0 := by
          dsimp only [c₂]
          split_ifs with h
          · exact h
          · cases yw with
            | inl f => simp only [chiVec, chiTypeI] at h ⊢; split_ifs at h ⊢ <;> omega
            | inr j => simp only [chiVec, chiTypeII] at h ⊢; split_ifs at h ⊢ <;> omega
        have hcomm_c : Commute
            (commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v) (Multiplicative.ofAdd c₁))
            (commVecHom (psoGen Γ w) (commute_psoGen_same_vert Γ w) (Multiplicative.ofAdd c₂)) := by
          refine commute_commVecHom _ _ _ _ _ _ fun A B hA hB ↦ ?_
          have hACw : A ≠ C_w := fun h ↦ hA (h ▸ hc₁_zero)
          have hBDv : B ≠ D_v := fun h ↦ hB (h ▸ hc₂_zero)
          have hwA : w ∉ deletedStarComponentSet Γ v A := fun hw ↦ hACw hw.2.symm
          have hvB : v ∉ deletedStarComponentSet Γ w B := fun hv ↦ hBDv hv.2.symm
          rcases deletedStarComponentSet_cases_of_not_adj hΓadj A B with
            hpair | hEq | ⟨_, hwA', _, _, _⟩ | ⟨_, hvB', _, _, _⟩ | ⟨hwA', _⟩
          · exact (commute_pconjSub_of_isToinetCommPair hpair).map (psaToPso Γ)
          · exfalso
            have hadj_v : (supportGraph Γ v).Adj C_w A := by
              refine ⟨hACw.symm, Or.inr ⟨w, mem_deletedStarComponentSet_self Γ v hw_out, B,
                hEq.symm⟩⟩
            have hadj_w : (supportGraph Γ w).Adj D_v B := by
              refine ⟨hBDv.symm, Or.inr ⟨v, mem_deletedStarComponentSet_self Γ w hv_out, A, hEq⟩⟩
            have hchi_ne_v : chiVec Γ v xv A ≠ chiVec Γ v xv C_w := by
              dsimp only [c₁] at hA
              split_ifs at hA with h0
              · rw [h0]; exact hA
              · intro heq; dsimp only at hA; rw [heq] at hA
                cases xv with
                | inl e => simp only [chiVec, chiTypeI] at h0 hA; split_ifs at h0 hA <;> omega
                | inr i => simp only [chiVec, chiTypeII] at h0 hA; split_ifs at h0 hA <;> omega
            have hchi_ne_w : chiVec Γ w yw B ≠ chiVec Γ w yw D_v := by
              dsimp only [c₂] at hB
              split_ifs at hB with h0
              · rw [h0]; exact hB
              · intro heq; dsimp only at hB; rw [heq] at hB
                cases yw with
                | inl f => simp only [chiVec, chiTypeI] at h0 hB; split_ifs at h0 hB <;> omega
                | inr j => simp only [chiVec, chiTypeII] at h0 hB; split_ifs at h0 hB <;> omega
            cases xv with
            | inr i =>
              have hcomp : (supportGraph Γ v).connectedComponentMk A =
                  (supportGraph Γ v).connectedComponentMk C_w :=
                ConnectedComponent.sound hadj_v.symm.reachable
              exact hchi_ne_v (by simp [chiVec, chiTypeII, hcomp])
            | inl e =>
              cases yw with
              | inr j =>
                have hcomp : (supportGraph Γ w).connectedComponentMk B =
                    (supportGraph Γ w).connectedComponentMk D_v :=
                  ConnectedComponent.sound hadj_w.symm.reachable
                exact hchi_ne_w (by simp [chiVec, chiTypeII, hcomp])
              | inl f =>
                have he_eq : e.val = s(C_w, A) := by
                  by_contra hne
                  have hiff := mem_forestBranch_iff_of_adj (hacyc v) e hadj_v hne
                  exact hchi_ne_v (by simp [chiVec, chiTypeI, hiff])
                have hf_eq : f.val = s(D_v, B) := by
                  by_contra hne
                  have hiff := mem_forestBranch_iff_of_adj (hacyc w) f hadj_w hne
                  exact hchi_ne_w (by simp [chiVec, chiTypeI, hiff])
                have hsil : IsSILPair Γ v w :=
                  isSILPair_iff_exists_common_deletedStarComponentSet.mpr
                    ⟨hvw, hΓadj, A, B, hEq⟩
                have hobs : IsDayWadeSILObstruction Γ v e w f :=
                  ⟨hvw, hΓadj, hsil, A, B, hEq, he_eq, hf_eq⟩
                exact (dayWadeGraph_adj_typeI_typeI.mp hxy).2 hobs
          · exact (hwA hwA').elim
          · exact (hvB hvB').elim
          · exact (hwA hwA').elim
        have h_c₁ : commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
              (Multiplicative.ofAdd c₁) =
            commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
              (Multiplicative.ofAdd (chiVec Γ v xv)) ∨
            commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
              (Multiplicative.ofAdd c₁) =
            (commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
              (Multiplicative.ofAdd (chiVec Γ v xv)))⁻¹ := by
          dsimp only [c₁]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr (commVecHom_psoGen_compl Γ v _)
        have h_c₂ : commVecHom (psoGen Γ w) (commute_psoGen_same_vert Γ w)
              (Multiplicative.ofAdd c₂) =
            commVecHom (psoGen Γ w) (commute_psoGen_same_vert Γ w)
              (Multiplicative.ofAdd (chiVec Γ w yw)) ∨
            commVecHom (psoGen Γ w) (commute_psoGen_same_vert Γ w)
              (Multiplicative.ofAdd c₂) =
            (commVecHom (psoGen Γ w) (commute_psoGen_same_vert Γ w)
              (Multiplicative.ofAdd (chiVec Γ w yw)))⁻¹ := by
          dsimp only [c₂]
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr (commVecHom_psoGen_compl Γ w _)
        rcases h_c₁ with h1 | h1 <;> rcases h_c₂ with h2 | h2
        · rwa [h1, h2] at hcomm_c
        · rw [h1, h2] at hcomm_c; exact Commute.inv_right_iff.mp hcomm_c
        · rw [h1, h2] at hcomm_c; exact Commute.inv_left_iff.mp hcomm_c
        · rw [h1, h2] at hcomm_c
          exact Commute.inv_right_iff.mp (Commute.inv_left_iff.mp hcomm_c)
  rcases x with ⟨v, e⟩ | ⟨v, i⟩ <;> rcases y with ⟨w, f⟩ | ⟨w, j⟩
  · exact hbase v w (Sum.inl e) (Sum.inl f) hadj
  · exact hbase v w (Sum.inl e) (Sum.inr j) hadj
  · exact hbase v w (Sum.inr i) (Sum.inl f) hadj
  · exact hbase v w (Sum.inr i) (Sum.inr j) hadj

private def dayWadeToPSO [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    (dayWadeGraph Γ).RightAngledArtinGroup →* pureSymmetricOuterSubgroup Γ :=
  (dayWadeGraph Γ).raagLift (toPSOGen Γ) (fun hadj ↦ commute_toPSOGen_of_adj Γ hacyc hadj)

private lemma dayWadeToPSO_raagGen [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) (x : DayWadeVertex Γ) :
    dayWadeToPSO Γ hacyc ((dayWadeGraph Γ).raagGen x) = toPSOGen Γ x :=
  (dayWadeGraph Γ).raagLift_raagGen _ _ x

private def fromToinetGen [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) (p : PartialConjGen Γ) :
    (dayWadeGraph Γ).RightAngledArtinGroup :=
  prodDayWadeAt Γ p.1 (Multiplicative.ofAdd (epsVec Γ hacyc p.1 p.2))

private lemma mem_edge_of_epsTypeI_ne_zero {α : Type*} [DecidableEq α] {F : SimpleGraph α}
    (hF : F.IsAcyclic) (e : F.edgeSet) {a : α} (h : epsTypeI hF e a ≠ 0) :
    a ∈ e.val := by
  rw [edge_eq_mk_parent_child hF e, Sym2.mem_iff]
  unfold epsTypeI at h
  by_cases h1 : a = edgeChild hF e
  · exact Or.inr h1
  · by_cases h2 : a = edgeParent hF e
    · exact Or.inl h2
    · simp [h1, h2] at h

private lemma commute_prodDayWadeAt_of_no_obstruction [Finite V] (Γ : SimpleGraph V)
    (v w : V) (c₁ : DayWadeVertexAt Γ v → ℤ) (c₂ : DayWadeVertexAt Γ w → ℤ)
    (hno : ∀ (e : (supportGraph Γ v).edgeSet) (f : (supportGraph Γ w).edgeSet),
      c₁ (Sum.inl e) ≠ 0 → c₂ (Sum.inl f) ≠ 0 → ¬ IsDayWadeSILObstruction Γ v e w f) :
    Commute (prodDayWadeAt Γ v (Multiplicative.ofAdd c₁))
      (prodDayWadeAt Γ w (Multiplicative.ofAdd c₂)) := by
  let _ : Fintype (DayWadeVertexAt Γ v) := Fintype.ofFinite _
  let _ : Fintype (DayWadeVertexAt Γ w) := Fintype.ofFinite _
  rw [prodDayWadeAt_eq, prodDayWadeAt_eq]
  refine commute_commVecHom _ _ _ _ c₁ c₂ fun x y hx hy ↦ ?_
  by_cases heq : embedDayWadeVertexAt Γ v x = embedDayWadeVertexAt Γ w y
  · rw [heq]
  · refine (dayWadeGraph Γ).commute_raagGen_of_adj ?_
    rcases x with e | i <;> rcases y with f | j
    · exact dayWadeGraph_adj_typeI_typeI.mpr ⟨heq, hno e f hx hy⟩
    · exact dayWadeGraph_adj_typeII_right.mpr heq
    · exact dayWadeGraph_adj_typeII_left.mpr heq
    · exact dayWadeGraph_adj_typeII_left.mpr heq

private lemma commute_fromToinetGen_of_r1 [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) {p q : PartialConjGen Γ}
    (hpair : IsToinetCommPair Γ p q) :
    Commute (fromToinetGen Γ hacyc p) (fromToinetGen Γ hacyc q) := by
  refine commute_prodDayWadeAt_of_no_obstruction Γ p.1 q.1 _ _ fun e f he hf hobs ↦ ?_
  classical
  have hp_mem : p.2 ∈ e.val := mem_edge_of_epsTypeI_ne_zero (hacyc p.1) e he
  have hq_mem : q.2 ∈ f.val := mem_edge_of_epsTypeI_ne_zero (hacyc q.1) f hf
  rcases hobs with ⟨hvw, hnadj, _, L_v, L_w, hL, he_eq, hf_eq⟩
  rw [he_eq, Sym2.mem_iff] at hp_mem
  rw [hf_eq, Sym2.mem_iff] at hq_mem
  rw [isToinetCommPair_iff] at hpair
  rcases hpair with h1 | h2 | ⟨hdisj, hp_out, hq_out⟩ | ⟨hsub, hp_in⟩ | ⟨hsub, hq_in⟩
  · exact hvw h1
  · exact hnadj h2
  · have hpL : p.2 = L_v := hp_mem.resolve_left fun h ↦
      hq_out (h ▸ mem_deletedStarComponentSet_self Γ p.1 _)
    have hqL : q.2 = L_w := hq_mem.resolve_left fun h ↦
      hp_out (h ▸ mem_deletedStarComponentSet_self Γ q.1 _)
    obtain ⟨u, hu⟩ := deletedStarComponentSet_nonempty Γ p.1 L_v
    exact Set.disjoint_left.mp hdisj (hpL ▸ hu) (hqL ▸ hL ▸ hu)
  · rcases hp_mem with hpC | hpL
    · have hw_in_p : q.1 ∈ deletedStarComponentSet Γ p.1 p.2 :=
        hpC ▸ mem_deletedStarComponentSet_self Γ p.1 _
      exact notMem_closedStar_of_mem_deletedStarComponentSet (hsub hw_in_p)
        (self_mem_closedStar Γ q.1)
    · obtain ⟨u, hu⟩ := deletedStarComponentSet_nonempty Γ p.1 L_v
      have hu_w : u ∈ deletedStarComponentSet Γ q.1 L_w := hL ▸ hu
      have hu_q : u ∈ deletedStarComponentSet Γ q.1 q.2 := hsub (hpL ▸ hu)
      have hLw_eq : L_w = q.2 := hu_w.2.symm.trans hu_q.2
      have hp_in_Lw : p.1 ∈ deletedStarComponentSet Γ q.1 L_w := hLw_eq ▸ hp_in
      exact notMem_closedStar_of_mem_deletedStarComponentSet (hL.symm ▸ hp_in_Lw)
        (self_mem_closedStar Γ p.1)
  · rcases hq_mem with hqD | hqL
    · have hv_in_q : p.1 ∈ deletedStarComponentSet Γ q.1 q.2 :=
        hqD ▸ mem_deletedStarComponentSet_self Γ q.1 _
      exact notMem_closedStar_of_mem_deletedStarComponentSet (hsub hv_in_q)
        (self_mem_closedStar Γ p.1)
    · obtain ⟨u, hu⟩ := deletedStarComponentSet_nonempty Γ q.1 L_w
      have hu_v : u ∈ deletedStarComponentSet Γ p.1 L_v := hL.symm ▸ hu
      have hu_p : u ∈ deletedStarComponentSet Γ p.1 p.2 := hsub (hqL ▸ hu)
      have hLv_eq : L_v = p.2 := hu_v.2.symm.trans hu_p.2
      have hq_in_Lv : q.1 ∈ deletedStarComponentSet Γ p.1 L_v := hLv_eq ▸ hq_in
      exact notMem_closedStar_of_mem_deletedStarComponentSet (hL ▸ hq_in_Lv)
        (self_mem_closedStar Γ q.1)

private lemma commute_fromToinetGen_of_r2 [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    {v w : V} (hvw : v ≠ w) (hnadj : ¬ Γ.Adj v w)
    {L_v : (deletedStar Γ v).ConnectedComponent}
    {L_w : (deletedStar Γ w).ConnectedComponent}
    (hL : deletedStarComponentSet Γ v L_v = deletedStarComponentSet Γ w L_w) :
    Commute
      (fromToinetGen Γ hacyc ⟨v, L_v⟩ *
        fromToinetGen Γ hacyc ⟨v, deletedStarComponent Γ v
          (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)⟩)
      (fromToinetGen Γ hacyc ⟨w, L_w⟩) := by
  classical
  set C_w := deletedStarComponent Γ v (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hnadj)
  have hprod : fromToinetGen Γ hacyc ⟨v, L_v⟩ * fromToinetGen Γ hacyc ⟨v, C_w⟩ =
      prodDayWadeAt Γ v (Multiplicative.ofAdd (epsVec Γ hacyc v L_v + epsVec Γ hacyc v C_w)) := by
    simp only [fromToinetGen, ← map_mul, ← ofAdd_add]
  rw [hprod]
  refine commute_prodDayWadeAt_of_no_obstruction Γ v w _ _ fun e f he hf hobs ↦ ?_
  have hf_mem : L_w ∈ f.val := mem_edge_of_epsTypeI_ne_zero (hacyc w) f hf
  rcases hobs with ⟨_, _, _, L_v', L_w', hL', he_eq, hf_eq⟩
  rw [hf_eq, Sym2.mem_iff] at hf_mem
  have hLw_ne_Dv : L_w ≠ deletedStarComponent Γ w
      (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun h' ↦ hnadj h'.symm)) := by
    intro h
    have hv_in : v ∈ deletedStarComponentSet Γ w L_w :=
      h ▸ mem_deletedStarComponentSet_self Γ w _
    exact notMem_closedStar_of_mem_deletedStarComponentSet (hL.symm ▸ hv_in)
      (self_mem_closedStar Γ v)
  have hLw_eq : L_w = L_w' := hf_mem.resolve_left hLw_ne_Dv
  have hLv_eq : L_v = L_v' :=
    deletedStarComponentSet_eq_iff.mp (hL.trans ((hLw_eq ▸ hL').symm))
  have he_cancel : e.val = s(C_w, L_v) := by rw [he_eq, hLv_eq]
  have hpair_eq : s(edgeParent (hacyc v) e, edgeChild (hacyc v) e) = s(C_w, L_v) :=
    (edge_eq_mk_parent_child (hacyc v) e).symm.trans he_cancel
  have hCw_ne_Lv : C_w ≠ L_v := by
    intro h
    have hw_in : w ∈ deletedStarComponentSet Γ v L_v :=
      h ▸ mem_deletedStarComponentSet_self Γ v _
    exact notMem_closedStar_of_mem_deletedStarComponentSet (hL ▸ hw_in)
      (self_mem_closedStar Γ w)
  have hsum_zero : (epsVec Γ hacyc v L_v + epsVec Γ hacyc v C_w) (Sum.inl e) = 0 := by
    simp only [Pi.add_apply, epsVec, epsTypeI]
    rcases Sym2.eq_iff.mp hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp [hCw_ne_Lv, hCw_ne_Lv.symm]
    · rw [h1, h2]; simp [hCw_ne_Lv, hCw_ne_Lv.symm]
  exact he hsum_zero

private def fromToinetHom [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    PresentedGroup (toinetRelators Γ) →* (dayWadeGraph Γ).RightAngledArtinGroup :=
  PresentedGroup.toGroup (f := fromToinetGen Γ hacyc) fun r hr ↦ by
    have hr' : r ∈ toinetRelators Γ := hr
    rw [toinetRelators_def] at hr'
    rcases hr' with ⟨p, q, hpair, rfl⟩ | ⟨v, w, hvw, hnadj, L_v, L_w, hL, rfl⟩
    · have hc := commute_fromToinetGen_of_r1 Γ hacyc hpair
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hc.eq]; group
    · have hc := commute_fromToinetGen_of_r2 Γ hacyc hvw hnadj hL
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hc.eq]; group

private def fromPSA [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    pureSymmetricAutSubgroup Γ →* (dayWadeGraph Γ).RightAngledArtinGroup :=
  (fromToinetHom Γ hacyc).comp (toinetEquiv Γ).symm.toMonoidHom

private lemma fromPSA_pconjSub [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    (v : V) (A : (deletedStar Γ v).ConnectedComponent) :
    fromPSA Γ hacyc (pconjSub Γ v A) =
      prodDayWadeAt Γ v (Multiplicative.ofAdd (epsVec Γ hacyc v A)) := by
  change fromToinetHom Γ hacyc ((toinetEquiv Γ).symm (pconjSub Γ v A)) = _
  rw [toinetEquiv_symm_pconjSub]
  exact PresentedGroup.toGroup.of _

private lemma epsVec_inl [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    (v : V) [DecidableEq (deletedStar Γ v).ConnectedComponent]
    (A : (deletedStar Γ v).ConnectedComponent) (e : (supportGraph Γ v).edgeSet) :
    epsVec Γ hacyc v A (Sum.inl e) = epsTypeI (hacyc v) e A := by
  unfold epsVec; congr!

private lemma epsVec_inr [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    (v : V) [instF : Fintype (deletedStar Γ v).ConnectedComponent]
    [instD : DecidableEq (deletedStar Γ v).ConnectedComponent]
    (A : (deletedStar Γ v).ConnectedComponent)
    (i : Fin (supportGraphComponentCount Γ v - 1)) :
    epsVec Γ hacyc v A (Sum.inr i) = epsTypeII (supportGraph Γ v) i A := by
  unfold epsVec; dsimp only
  have h1 : instF = Fintype.ofFinite (deletedStar Γ v).ConnectedComponent := Subsingleton.elim _ _
  have h2 : instD = Classical.decEq (deletedStar Γ v).ConnectedComponent := Subsingleton.elim _ _
  subst h1; subst h2; rfl

private lemma chiVec_inl [Finite V] (Γ : SimpleGraph V) (v : V)
    (e : (supportGraph Γ v).edgeSet) (A : (deletedStar Γ v).ConnectedComponent) :
    chiVec Γ v (Sum.inl e) A = chiTypeI e A := rfl

private lemma chiVec_inr [Finite V] (Γ : SimpleGraph V) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent]
    (i : Fin (supportGraphComponentCount Γ v - 1)) (A : (deletedStar Γ v).ConnectedComponent) :
    chiVec Γ v (Sum.inr i) A = chiTypeII (supportGraph Γ v) i A := by
  unfold chiVec; congr!

private lemma fromPSA_commVecHom_ones [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) (v : V)
    [Fintype (deletedStar Γ v).ConnectedComponent] :
    fromPSA Γ hacyc (commVecHom (pconjSub Γ v) (commute_pconjSub_same_vert Γ v)
      (Multiplicative.ofAdd (fun _ ↦ 1))) = 1 := by
  classical
  let _ : Fintype (DayWadeVertexAt Γ v) := Fintype.ofFinite _
  rw [map_commVecHom]
  have h1 : commVecHom (fun A ↦ fromPSA Γ hacyc (pconjSub Γ v A))
      (fun A B ↦ (commute_pconjSub_same_vert Γ v A B).map _)
      (Multiplicative.ofAdd (fun _ ↦ 1)) =
      Finset.univ.noncommProd
        (fun A ↦ commVecHom (fun x ↦ (dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v x))
          (commute_raagGen_dayWadeVertexAt Γ v) (Multiplicative.ofAdd (epsVec Γ hacyc v A)))
        (pairwise_comm fun A B ↦ commute_commVecHom _ _ _ _ _ _
          (fun x y _ _ ↦ commute_raagGen_dayWadeVertexAt Γ v x y)) := by
    rw [commVecHom_apply]
    refine Finset.noncommProd_congr rfl (fun A _ ↦ ?_) _
    simp [fromPSA_pconjSub, prodDayWadeAt_eq]
  rw [h1, commVecHom_ofAdd_sum]
  have hzero : (fun x : DayWadeVertexAt Γ v ↦ ∑ A : (deletedStar Γ v).ConnectedComponent,
      epsVec Γ hacyc v A x) = 0 := by
    ext x
    cases x with
    | inl e =>
      simp only [epsVec_inl, Pi.zero_apply]
      exact sum_epsTypeI_eq_zero (hacyc v) e
    | inr i =>
      simp only [epsVec_inr, Pi.zero_apply]
      exact sum_epsTypeII_eq_zero (supportGraph Γ v) i
  rw [hzero]
  exact map_one _

private def psoToDayWade [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    pureSymmetricOuterSubgroup Γ →* (dayWadeGraph Γ).RightAngledArtinGroup :=
  descendPsaToPso Γ (fromPSA Γ hacyc) (fun v ↦ fromPSA_commVecHom_ones Γ hacyc v)

private lemma psoToDayWade_psoGen [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic)
    (v : V) (A : (deletedStar Γ v).ConnectedComponent) :
    psoToDayWade Γ hacyc (psoGen Γ v A) =
      prodDayWadeAt Γ v (Multiplicative.ofAdd (epsVec Γ hacyc v A)) := by
  rw [psoGen, psoToDayWade, descendPsaToPso_psaToPso, fromPSA_pconjSub]

private lemma psoToDayWade_dayWadeToPSO [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    (psoToDayWade Γ hacyc).comp (dayWadeToPSO Γ hacyc) =
      MonoidHom.id (dayWadeGraph Γ).RightAngledArtinGroup := by
  classical
  refine (dayWadeGraph Γ).raag_hom_ext fun x ↦ ?_
  have hbase : ∀ (v : V) (xv : DayWadeVertexAt Γ v),
      psoToDayWade Γ hacyc (dayWadeToPSO Γ hacyc
        ((dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v xv))) =
        (dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v xv) := by
    intro v xv
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype (DayWadeVertexAt Γ v) := Fintype.ofFinite _
    rw [dayWadeToPSO_raagGen, toPSOGen_embed, map_commVecHom, commVecHom_apply]
    dsimp only [toAdd_ofAdd]
    have hcongr : Finset.univ.noncommProd
        (fun A ↦ psoToDayWade Γ hacyc (psoGen Γ v A) ^ chiVec Γ v xv A)
        (pairwise_comm fun A B ↦ ((commute_psoGen_same_vert Γ v A B).map _).zpow_zpow _ _) =
        Finset.univ.noncommProd
          (fun A ↦ commVecHom (fun y ↦ (dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v y))
            (commute_raagGen_dayWadeVertexAt Γ v) (Multiplicative.ofAdd (epsVec Γ hacyc v A)) ^
            chiVec Γ v xv A)
          (pairwise_comm fun A B ↦ (commute_commVecHom _ _ _ _ _ _
            (fun a b _ _ ↦ commute_raagGen_dayWadeVertexAt Γ v a b)).zpow_zpow _ _) :=
      Finset.noncommProd_congr rfl (fun A _ ↦ by rw [psoToDayWade_psoGen, prodDayWadeAt_eq]) _
    rw [hcongr, commVecHom_ofAdd_sum_smul]
    have hsingle : (fun y : DayWadeVertexAt Γ v ↦
        ∑ A : (deletedStar Γ v).ConnectedComponent, chiVec Γ v xv A * epsVec Γ hacyc v A y) =
        Pi.single xv 1 := by
      ext y
      cases xv with
      | inl e₀ =>
        cases y with
        | inl e =>
          simp only [chiVec_inl, epsVec_inl, Pi.single_apply, Sum.inl.injEq]
          exact sum_chiTypeI_mul_epsTypeI (hacyc v) e₀ e
        | inr i =>
          simp only [chiVec_inl, epsVec_inr, Pi.single_apply, reduceCtorEq, ↓reduceIte]
          exact sum_chiTypeI_mul_epsTypeII (hacyc v) e₀ i
      | inr j =>
        cases y with
        | inl e =>
          simp only [chiVec_inr, epsVec_inl, Pi.single_apply, reduceCtorEq, ↓reduceIte]
          exact sum_chiTypeII_mul_epsTypeI (hacyc v) j e
        | inr i =>
          simp only [chiVec_inr, epsVec_inr, Pi.single_apply, Sum.inr.injEq]
          exact sum_chiTypeII_mul_epsTypeII (supportGraph Γ v) j i
    rw [hsingle, commVecHom_ofAdd_single, zpow_one]
  rcases x with ⟨v, e⟩ | ⟨v, i⟩
  · exact hbase v (Sum.inl e)
  · exact hbase v (Sum.inr i)

private lemma dayWadeToPSO_psoToDayWade [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    (dayWadeToPSO Γ hacyc).comp (psoToDayWade Γ hacyc) =
      MonoidHom.id (pureSymmetricOuterSubgroup Γ) := by
  classical
  have hgen : ∀ (v : V) (A : (deletedStar Γ v).ConnectedComponent),
      dayWadeToPSO Γ hacyc (psoToDayWade Γ hacyc (psoGen Γ v A)) = psoGen Γ v A := by
    intro v A
    let _ : Fintype (deletedStar Γ v).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype (supportGraph Γ v).edgeSet := Fintype.ofFinite _
    rw [psoToDayWade_psoGen, prodDayWadeAt_eq, map_commVecHom, commVecHom_apply]
    dsimp only [toAdd_ofAdd]
    have hcongr : Finset.univ.noncommProd
        (fun x : DayWadeVertexAt Γ v ↦
          dayWadeToPSO Γ hacyc ((dayWadeGraph Γ).raagGen (embedDayWadeVertexAt Γ v x)) ^
            epsVec Γ hacyc v A x)
        (pairwise_comm fun x y ↦ ((commute_raagGen_dayWadeVertexAt Γ v x y).map _).zpow_zpow _ _) =
        Finset.univ.noncommProd
          (fun x : DayWadeVertexAt Γ v ↦
            commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
              (Multiplicative.ofAdd (chiVec Γ v x)) ^ epsVec Γ hacyc v A x)
          (pairwise_comm fun x y ↦ (commute_commVecHom _ _ _ _ _ _
            (fun a b _ _ ↦ commute_psoGen_same_vert Γ v a b)).zpow_zpow _ _) :=
      Finset.noncommProd_congr rfl (fun x _ ↦ by rw [dayWadeToPSO_raagGen, toPSOGen_embed]) _
    rw [hcongr, commVecHom_ofAdd_sum_smul]
    have hpos : 0 < Nat.card (supportGraph Γ v).ConnectedComponent :=
      Nat.card_pos_iff.mpr ⟨⟨(supportGraph Γ v).connectedComponentMk A⟩, Finite.of_fintype _⟩
    let k₀ : ℤ := if A = forestRoot (compZero (supportGraph Γ v) hpos) then 1 else 0
    have hvec : (fun B : (deletedStar Γ v).ConnectedComponent ↦
        ∑ x : DayWadeVertexAt Γ v, epsVec Γ hacyc v A x * chiVec Γ v x B) =
        Pi.single A 1 + (fun _ ↦ -k₀) := by
      ext B
      rw [Fintype.sum_sum_type]
      have h1 : ∑ e : (supportGraph Γ v).edgeSet,
          epsVec Γ hacyc v A (Sum.inl e) * chiVec Γ v (Sum.inl e) B =
          (if A = B then 1 else 0) -
            (if A = forestRoot ((supportGraph Γ v).connectedComponentMk B) then 1 else 0) := by
        simp only [epsVec_inl, chiVec_inl]
        exact sum_epsTypeI_mul_chiTypeI (hacyc v) A B
      have h2 : ∑ i : Fin (supportGraphComponentCount Γ v - 1),
          epsVec Γ hacyc v A (Sum.inr i) * chiVec Γ v (Sum.inr i) B =
          (if A = forestRoot ((supportGraph Γ v).connectedComponentMk B) then 1 else 0) - k₀ := by
        simp only [epsVec_inr, chiVec_inr]
        exact sum_epsTypeII_mul_chiTypeII (supportGraph Γ v) A B
      rw [h1, h2, Pi.add_apply, Pi.single_apply]
      by_cases hAB : B = A
      · subst hAB; simp; ring
      · simp [hAB, Ne.symm hAB]; ring
    rw [hvec, ofAdd_add, map_mul, commVecHom_ofAdd_single, zpow_one]
    have hconst : commVecHom (psoGen Γ v) (commute_psoGen_same_vert Γ v)
        (Multiplicative.ofAdd (fun _ ↦ -k₀)) = 1 := by
      have heq : (fun _ : (deletedStar Γ v).ConnectedComponent ↦ -k₀) =
          (-k₀) • (fun _ ↦ (1 : ℤ)) := by ext _; simp
      rw [heq, ofAdd_zsmul, map_zpow, commVecHom_psoGen_ones Γ v, one_zpow]
    rw [hconst, mul_one]
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := psaToPso_surjective Γ x
  obtain ⟨g, rfl⟩ := (toinetEquiv Γ).surjective φ
  change dayWadeToPSO Γ hacyc (psoToDayWade Γ hacyc (psaToPso Γ (toinetEquiv Γ g))) =
    psaToPso Γ (toinetEquiv Γ g)
  induction g using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | one => simp
    | of p =>
      have hmk : PresentedGroup.mk (toinetRelators Γ) (FreeGroup.of p) = PresentedGroup.of p := rfl
      rw [hmk, toinetEquiv_of]
      exact hgen p.1 p.2
    | inv_of p =>
      have hmk : PresentedGroup.mk (toinetRelators Γ) (FreeGroup.of p)⁻¹ =
          (PresentedGroup.of (rels := toinetRelators Γ) p)⁻¹ := map_inv _ _
      rw [hmk]
      simp only [map_inv, toinetEquiv_of]
      exact congrArg Inv.inv (hgen p.1 p.2)
    | mul a b iha ihb =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, iha, ihb]

/-- **Day--Wade Isomorphism (Sufficiency)**: for any finite simple graph `Γ` whose support graphs
`supportGraph Γ v` are all acyclic, `PSO(A(Γ))` is canonically isomorphic to the right-angled Artin
group `(dayWadeGraph Γ).RightAngledArtinGroup` under standard Lean axioms. -/
def dayWadeEquiv [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup :=
  MonoidHom.toMulEquiv (psoToDayWade Γ hacyc) (dayWadeToPSO Γ hacyc)
    (dayWadeToPSO_psoToDayWade Γ hacyc) (psoToDayWade_dayWadeToPSO Γ hacyc)

/-- Existence form of the Day--Wade isomorphism for finite simple graphs with acyclic support
graphs. -/
theorem pureSymmetricOuterSubgroup_equiv_dayWade_of_isAcyclic [Finite V] (Γ : SimpleGraph V)
    (hacyc : ∀ v : V, (supportGraph Γ v).IsAcyclic) :
    Nonempty (pureSymmetricOuterSubgroup Γ ≃* (dayWadeGraph Γ).RightAngledArtinGroup) :=
  ⟨dayWadeEquiv Γ hacyc⟩

end DayWadeIsomorphism

end PaperLib.RightAngledArtinGroup

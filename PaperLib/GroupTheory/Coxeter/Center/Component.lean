module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Irreducible Coxeter Matrices, Connected-Component Parabolics, and Normal Splittings

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system with simple reflections indexed by `B`
and Coxeter graph `M.graph`. Without any finiteness hypothesis on `B` or `W`, this module develops:

1. **Irreducible Coxeter matrices and graph functoriality**:
   `CoxeterMatrix.IsIrreducible` (`M.graph.Connected`), subset-splitting and generator-commutation
   characterizations, invariance under `CoxeterMatrix.reindex`, and pullback of `M.graph` under
   `CoxeterMatrix.comap`.
2. **Off-diagonal bilinear form nonvanishing on Coxeter-graph edges**:
   `CoxeterMatrix.geometricForm_single_single_neg_of_adj` and
   `CoxeterMatrix.geometricForm_single_single_ne_zero_of_adj`.
3. **Connected-component parabolic subgroups**:
   `CoxeterSystem.componentParabolic` together with irreducibility of the restricted Coxeter matrix
   on each component support (`CoxeterMatrix.isIrreducible_comap_supp`).
4. **Normal standard parabolics and orthogonal complement splittings**:
   `cs.parabolic J` is normal in `W` if and only if no edge of `M.graph` crosses between `J` and
   `Jᶜ` (equivalently, `J` is a union of connected components of `M.graph`). In that case `W` and
   `Subgroup.center W` decompose as direct products
   `cs.parabolic J × cs.parabolic Jᶜ ≃* W` and
   `Subgroup.center (cs.parabolic J) × Subgroup.center (cs.parabolic Jᶜ) ≃* Subgroup.center W`.

## Main declarations

* `CoxeterMatrix.IsIrreducible`, `CoxeterMatrix.isIrreducible_iff_nonempty_and_forall_eq_two`,
  `CoxeterSystem.isIrreducible_iff_nonempty_and_forall_commute_simple`: irreducibility of Coxeter
  matrices and systems via graph connectivity, matrix block-splitting, and simple-reflection
  commutation.
* `CoxeterMatrix.graphReindexIso`, `CoxeterMatrix.isIrreducible_comap_supp`: graph functoriality
  under reindexing and restriction to connected components.
* `CoxeterMatrix.geometricForm_single_single_neg_of_adj`,
  `CoxeterMatrix.geometricForm_single_single_ne_zero_of_adj`: negativity and nonvanishing of the
  canonical bilinear form on adjacent simple roots.
* `CoxeterSystem.componentParabolic`: standard parabolic subgroups attached to connected components
  of `M.graph`.
* `CoxeterSystem.normal_parabolic_iff`, `CoxeterSystem.parabolicComplMulEquiv`,
  `CoxeterSystem.centerParabolicComplMulEquiv`: boundary-edge normality criterion and direct-product
  splittings of `W` and `Subgroup.center W`.
-/

public section

/-! ### Irreducible Coxeter matrices and graph functoriality -/

namespace CoxeterMatrix

section Irreducible

variable {B B' : Type*}

/-- A Coxeter matrix `M : CoxeterMatrix B` is irreducible if its Coxeter graph `M.graph` is
connected (in particular, `B` is nonempty and every pair of vertices is joined by a walk). -/
def IsIrreducible (M : CoxeterMatrix B) : Prop :=
  M.graph.Connected

theorem isIrreducible_def (M : CoxeterMatrix B) :
    M.IsIrreducible = M.graph.Connected := (rfl)

@[simp, grind =]
theorem isIrreducible_iff {M : CoxeterMatrix B} :
    M.IsIrreducible ↔ M.graph.Connected := Iff.rfl

/-- The Coxeter graph of an irreducible Coxeter matrix is preconnected. -/
theorem IsIrreducible.preconnected {M : CoxeterMatrix B} (hM : M.IsIrreducible) :
    M.graph.Preconnected :=
  SimpleGraph.Connected.preconnected hM

/-- An irreducible Coxeter matrix has a nonempty index type. -/
theorem IsIrreducible.nonempty {M : CoxeterMatrix B} (hM : M.IsIrreducible) :
    Nonempty B :=
  (SimpleGraph.connected_iff M.graph).mp hM |>.2

/-- Every pair of indices of an irreducible Coxeter matrix is reachable in `M.graph`. -/
theorem IsIrreducible.reachable {M : CoxeterMatrix B} (hM : M.IsIrreducible) (i j : B) :
    M.graph.Reachable i j :=
  hM.preconnected i j

/-- A Coxeter matrix is irreducible if and only if its Coxeter graph has exactly one connected
component. -/
theorem isIrreducible_iff_natCard_connectedComponent_eq_one {M : CoxeterMatrix B} :
    M.IsIrreducible ↔ Nat.card M.graph.ConnectedComponent = 1 :=
  M.graph.card_connectedComponent_eq_one_iff.symm

private lemma walk_mem_of_forall_not_adj {M : CoxeterMatrix B} {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) :
    ∀ {u v : B}, M.graph.Walk u v → u ∈ J → v ∈ J
  | _, _, .nil, hu => hu
  | _, _, .cons hadj p, hu =>
    walk_mem_of_forall_not_adj hJ p (by_contra fun hw ↦ hJ _ hu _ hw hadj)

/-- Subset-separation characterization of irreducibility in terms of `M.graph`: `M` is irreducible
if and only if `B` is nonempty and the only subsets `J : Set B` without crossing edges to `Jᶜ` are
`∅` and `Set.univ`. -/
theorem isIrreducible_iff_nonempty_and_forall_not_adj {M : CoxeterMatrix B} :
    M.IsIrreducible ↔
      Nonempty B ∧
        ∀ J : Set B, (∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) → J = ∅ ∨ J = Set.univ := by
  refine ⟨fun hM ↦ ⟨hM.nonempty, fun J hJ ↦ ?_⟩, fun ⟨⟨b₀⟩, hsplit⟩ ↦ ?_⟩
  · by_cases hemp : J = ∅
    · exact Or.inl hemp
    · obtain ⟨i₀, hi₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
      refine Or.inr (Set.eq_univ_of_forall fun j ↦ ?_)
      obtain ⟨p⟩ := hM.reachable i₀ j
      exact walk_mem_of_forall_not_adj hJ p hi₀
  · refine (SimpleGraph.connected_iff M.graph).mpr ⟨fun u v ↦ ?_, ⟨b₀⟩⟩
    let J : Set B := {x : B | M.graph.Reachable u x}
    have hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j :=
      fun _ hi _ hj hadj ↦ hj (hi.trans hadj.reachable)
    have huJ : u ∈ J := SimpleGraph.Reachable.refl u
    rcases hsplit J hJ with hemp | huniv
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp u huJ)
    · have hvJ : v ∈ J := huniv ▸ Set.mem_univ v
      exact hvJ

/-- Matrix-entry characterization of irreducibility: `M` is irreducible if and only if `B` is
nonempty and every subset `J : Set B` satisfying `M i j = 2` for all `i ∈ J` and `j ∉ J` is either
`∅` or `Set.univ`. -/
theorem isIrreducible_iff_nonempty_and_forall_eq_two {M : CoxeterMatrix B} :
    M.IsIrreducible ↔
      Nonempty B ∧ ∀ J : Set B, (∀ i ∈ J, ∀ j ∉ J, M i j = 2) → J = ∅ ∨ J = Set.univ := by
  rw [isIrreducible_iff_nonempty_and_forall_not_adj]
  refine and_congr_right' (forall_congr' fun J ↦ imp_congr_left ?_)
  refine forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  rw [M.graph_adj, not_and, not_not]
  exact ⟨fun h ↦ h hij, fun h _ ↦ h⟩

/-- Reindexing a Coxeter matrix along a bijection `e : B ≃ B'` induces an isomorphism of Coxeter
graphs `M.graph ≃g (M.reindex e).graph`. -/
def graphReindexIso (M : CoxeterMatrix B) (e : B ≃ B') : M.graph ≃g (M.reindex e).graph :=
  M.graphIso e fun i j ↦ by
    rw [CoxeterMatrix.reindex_apply, e.symm_apply_apply, e.symm_apply_apply]

@[simp, grind =]
theorem graphReindexIso_apply (M : CoxeterMatrix B) (e : B ≃ B') (i : B) :
    M.graphReindexIso e i = e i :=
  M.graphIso_apply e _ i

@[simp, grind =]
theorem graphReindexIso_symm_apply (M : CoxeterMatrix B) (e : B ≃ B') (i' : B') :
    (M.graphReindexIso e).symm i' = e.symm i' :=
  M.graphIso_symm_apply e _ i'

/-- Irreducibility of a Coxeter matrix is preserved under reindexing along an equivalence. -/
theorem IsIrreducible.reindex {M : CoxeterMatrix B} (hM : M.IsIrreducible) (e : B ≃ B') :
    (M.reindex e).IsIrreducible :=
  (M.graphReindexIso e).connected_iff.mp hM

/-- Reindexing a Coxeter matrix preserves and reflects irreducibility. -/
theorem isIrreducible_reindex_iff (M : CoxeterMatrix B) (e : B ≃ B') :
    (M.reindex e).IsIrreducible ↔ M.IsIrreducible :=
  (M.graphReindexIso e).connected_iff.symm

/-- Pulling back a Coxeter matrix along an injective map pulls back its Coxeter graph. -/
@[simp]
theorem graph_comap (M : CoxeterMatrix B) {f : B' → B} (hf : Function.Injective f) :
    (M.comap hf).graph = M.graph.comap f := by
  ext i j
  rw [CoxeterMatrix.graph_adj, SimpleGraph.comap_adj, CoxeterMatrix.graph_adj,
    CoxeterMatrix.comap_apply, hf.ne_iff]

/-- Restricting a Coxeter matrix to a subset `J : Set B` induces the subgraph `M.graph.induce J`. -/
theorem graph_comap_subtype (M : CoxeterMatrix B) (J : Set B) :
    (M.comap (f := (Subtype.val : J → B)) Subtype.val_injective).graph = M.graph.induce J :=
  M.graph_comap Subtype.val_injective

/-- For every connected component `C` of `M.graph`, the restricted Coxeter matrix on `C.supp` is
irreducible. -/
theorem isIrreducible_comap_supp (M : CoxeterMatrix B) (C : M.graph.ConnectedComponent) :
    (M.comap (f := (Subtype.val : C.supp → B)) Subtype.val_injective).IsIrreducible := by
  rw [isIrreducible_iff, M.graph_comap_subtype]
  exact C.connected_toSimpleGraph

end Irreducible

/-! ### Off-diagonal bilinear form nonvanishing on Coxeter-graph edges -/

section GeometricForm

variable {B : Type*} (M : CoxeterMatrix B)

/-- Whenever `i` and `j` are adjacent in `M.graph`, the canonical bilinear form takes a strictly
negative value on the corresponding pair of simple roots. -/
theorem geometricForm_single_single_neg_of_adj {i j : B} (hadj : M.graph.Adj i j) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) < 0 := by
  obtain ⟨hij, hM2⟩ := M.graph_adj.mp hadj
  have hM1 : M i j ≠ 1 := M.off_diagonal i j hij
  rw [M.geometricForm_single_single, one_mul, one_mul, Left.neg_neg_iff]
  rcases eq_or_ne (M i j) 0 with h0 | hne0
  · simp [h0]
  · have hgt2 : (2 : ℝ) < (M i j : ℝ) := by exact_mod_cast (by omega : 2 < M i j)
    exact TauCeti.cos_pi_div_pos hgt2

/-- Whenever `i` and `j` are adjacent in `M.graph`, the canonical bilinear form on the simple roots
`αᵢ` and `αⱼ` is nonzero. -/
theorem geometricForm_single_single_ne_zero_of_adj {i j : B} (hadj : M.graph.Adj i j) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) ≠ 0 :=
  (M.geometricForm_single_single_neg_of_adj hadj).ne

end GeometricForm

end CoxeterMatrix

namespace CoxeterSystem

/-! ### Simple-reflection commutativity, irreducibility, and connected-component parabolics -/

section ComponentParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Two simple reflections commute if and only if their indices are not adjacent in the Coxeter
graph `M.graph`. -/
theorem commute_simple_iff_not_adj {i j : B} :
    Commute (cs.simple i) (cs.simple j) ↔ ¬ M.graph.Adj i j := by
  refine ⟨fun hcomm hadj ↦ ?_, cs.commute_simple_of_not_adj⟩
  obtain ⟨hij, hM2⟩ := M.graph_adj.mp hadj
  have hsq : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [pow_two, mul_assoc, ← mul_assoc (cs.simple j), ← hcomm.eq, mul_assoc,
      cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
  have hdvd : M i j ∣ 2 := (cs.simple_mul_simple_pow_eq_one_iff i j 2).mp hsq
  have hle : M i j ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
  have hpos : 0 < M i j := Nat.pos_of_dvd_of_pos hdvd zero_lt_two
  have hM1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

/-- Two distinct simple reflections commute if and only if their Coxeter-matrix entry equals `2`. -/
theorem commute_simple_iff_eq_two_of_ne {i j : B} (hij : i ≠ j) :
    Commute (cs.simple i) (cs.simple j) ↔ M i j = 2 := by
  rw [cs.commute_simple_iff_not_adj, M.graph_adj, not_and, not_not]
  exact ⟨fun h ↦ h hij, fun h _ ↦ h⟩

/-- Generator-commutation characterization of irreducibility for a Coxeter system: `M` is
irreducible if and only if `B` is nonempty and every subset `J : Set B` whose simple reflections
commute with all simple reflections outside `J` equals `∅` or `Set.univ`. -/
theorem isIrreducible_iff_nonempty_and_forall_commute_simple :
    M.IsIrreducible ↔
      Nonempty B ∧
        ∀ J : Set B,
          (∀ i ∈ J, ∀ j ∉ J, Commute (cs.simple i) (cs.simple j)) → J = ∅ ∨ J = Set.univ := by
  rw [M.isIrreducible_iff_nonempty_and_forall_not_adj]
  refine and_congr_right' (forall_congr' fun J ↦ imp_congr_left ?_)
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ cs.commute_simple_iff_not_adj.symm

/-- The connected-component standard parabolic subgroup `W_C ≤ W` attached to a connected component
`C` of the Coxeter graph `M.graph`. -/
def componentParabolic (C : M.graph.ConnectedComponent) : Subgroup W :=
  cs.parabolic C.supp

theorem componentParabolic_def (C : M.graph.ConnectedComponent) :
    cs.componentParabolic C = cs.parabolic C.supp := (rfl)

/-- Membership in `cs.componentParabolic C` is membership in `cs.parabolic C.supp`. -/
theorem mem_componentParabolic_iff {C : M.graph.ConnectedComponent} {w : W} :
    w ∈ cs.componentParabolic C ↔ w ∈ cs.parabolic C.supp := Iff.rfl

/-- An element `w : W` lies in `cs.componentParabolic C` if and only if its parabolic support is
contained in `C.supp`. -/
theorem mem_componentParabolic_iff_support_subset {C : M.graph.ConnectedComponent} {w : W} :
    w ∈ cs.componentParabolic C ↔ cs.support w ⊆ C.supp :=
  cs.mem_parabolic_iff_support_subset

@[simp, grind =]
theorem simple_mem_componentParabolic_iff {C : M.graph.ConnectedComponent} {i : B} :
    cs.simple i ∈ cs.componentParabolic C ↔ i ∈ C.supp :=
  cs.simple_mem_parabolic_iff

@[simp, grind =]
theorem componentParabolic_inj {C C' : M.graph.ConnectedComponent} :
    cs.componentParabolic C = cs.componentParabolic C' ↔ C = C' := by
  rw [componentParabolic_def, componentParabolic_def, cs.parabolic_inj,
    SimpleGraph.ConnectedComponent.supp_inj]

/-- The connected-component parabolic subgroups generate the entire Coxeter group `W`. -/
theorem iSup_componentParabolic :
    (⨆ C : M.graph.ConnectedComponent, cs.componentParabolic C) = ⊤ := by
  simp only [componentParabolic_def, ← cs.parabolic_iSup,
    M.graph.iUnion_connectedComponentSupp, cs.parabolic_univ]

end ComponentParabolic

/-! ### Normal standard parabolic subgroups and orthogonal complement splittings -/

section NormalParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Sharp normality criterion for standard parabolic subgroups: `cs.parabolic J` is normal in `W`
if and only if no edge of `M.graph` connects `J` to `Jᶜ`. -/
theorem normal_parabolic_iff {J : Set B} :
    (cs.parabolic J).Normal ↔ ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j := by
  refine ⟨fun hN i hi j hj hadj ↦ ?_, fun hadj ↦ ⟨fun x hx g ↦ ?_⟩⟩
  · obtain ⟨hij, hM2⟩ := M.graph_adj.mp hadj
    set w : W := cs.simple j * cs.simple i * cs.simple j
    have hwJ : w ∈ cs.parabolic J := by
      simpa [w, cs.inv_simple] using hN.conj_mem (cs.simple i) (cs.simple_mem_parabolic hi)
        (cs.simple j)
    have hword : cs.wordProd [j, i, j] = w := by
      simp [w, cs.wordProd_cons, mul_assoc]
    have hji_len : cs.length (cs.simple j * cs.simple i) = 2 := by
      rcases cs.length_mul_simple (cs.simple j) i with h | h
      · rw [cs.length_simple] at h
        exact h
      · rw [cs.length_simple, Nat.add_eq_right] at h
        have heq : cs.simple j = cs.simple i :=
          (mul_eq_one_iff_eq_inv.mp (cs.length_eq_zero_iff.mp h)).trans (cs.inv_simple i)
        exact False.elim (hij (cs.simple_injective heq).symm)
    rcases cs.length_mul_simple (cs.simple j * cs.simple i) j with hlen3 | hlen1
    · have hred : cs.IsReduced [j, i, j] := by
        rw [IsReduced, hword, hlen3, hji_len]
        rfl
      have hj_supp : j ∈ cs.support w := by
        rw [← hword, cs.mem_support_iff_of_isReduced hred]
        simp
      exact hj (cs.mem_parabolic_iff_support_subset.mp hwJ hj_supp)
    · have hwlen1 : cs.length w = 1 := by
        change cs.length w + 1 = cs.length (cs.simple j * cs.simple i) at hlen1
        omega
      obtain ⟨ω, hred, hωJ, hωw⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hwJ
      have hωlen : ω.length = 1 := by rw [← hred.eq, hωw, hwlen1]
      obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hωlen
      rw [cs.wordProd_singleton] at hωw
      have hkJ : k ∈ J := hωJ k (List.mem_singleton_self k)
      have hwij : w ∈ cs.parabolic ({i, j} : Set B) := by
        rw [← hword]
        exact cs.wordProd_mem_parabolic (by simp)
      have hk_ij : k ∈ ({i, j} : Set B) := cs.simple_mem_parabolic_iff.mp (hωw ▸ hwij)
      have hki : k = i := by
        rcases hk_ij with rfl | hkj
        · rfl
        · exact False.elim (hj (hkj ▸ hkJ))
      subst k
      have hsq : (cs.simple j * cs.simple i) ^ 2 = 1 := by
        calc
          (cs.simple j * cs.simple i) ^ 2
              = w * cs.simple i := by simp [w, pow_two, mul_assoc]
          _ = cs.simple i * cs.simple i := by rw [← hωw]
          _ = 1 := cs.simple_mul_simple_self i
      have hdvd : M i j ∣ 2 :=
        M.symmetric j i ▸ (cs.simple_mul_simple_pow_eq_one_iff j i 2).mp hsq
      have hle : M i j ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
      have hpos : 0 < M i j := Nat.pos_of_dvd_of_pos hdvd zero_lt_two
      have hM1 : M i j ≠ 1 := M.off_diagonal i j hij
      omega
  · suffices ∀ g : W, ∀ y ∈ cs.parabolic J, g * y * g⁻¹ ∈ cs.parabolic J from this g x hx
    intro g'
    induction g' using cs.simple_induction with
    | one => intro y hy; simpa using hy
    | simple k =>
      intro y hy
      by_cases hk : k ∈ J
      · exact mul_mem (mul_mem (cs.simple_mem_parabolic hk) hy)
          (inv_mem (cs.simple_mem_parabolic hk))
      · have hcomm : Commute y (cs.simple k) :=
          cs.commute_of_mem_parabolic (J := Jᶜ) hadj hy (cs.simple_mem_parabolic hk)
        rw [← hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
        exact hy
    | mul g₁ g₂ ih₁ ih₂ =>
      intro y hy
      have hconj : (g₁ * g₂) * y * (g₁ * g₂)⁻¹ = g₁ * (g₂ * y * g₂⁻¹) * g₁⁻¹ := by group
      rw [hconj]
      exact ih₁ _ (ih₂ y hy)

/-- Matrix-entry form of `CoxeterSystem.normal_parabolic_iff`: `cs.parabolic J` is normal in `W`
if and only if `M i j = 2` for all `i ∈ J` and `j ∉ J`. -/
theorem normal_parabolic_iff_forall_eq_two {J : Set B} :
    (cs.parabolic J).Normal ↔ ∀ i ∈ J, ∀ j ∉ J, M i j = 2 := by
  rw [cs.normal_parabolic_iff]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  rw [M.graph_adj, not_and, not_not]
  exact ⟨fun h ↦ h hij, fun h _ ↦ h⟩

/-- Component-union form of `CoxeterSystem.normal_parabolic_iff`: `cs.parabolic J` is normal in `W`
if and only if `J` is a union of connected components of `M.graph`. -/
theorem normal_parabolic_iff_eq_biUnion_supp {J : Set B} :
    (cs.parabolic J).Normal ↔
      ∃ S : Set M.graph.ConnectedComponent, J = ⋃ C ∈ S, C.supp := by
  rw [cs.normal_parabolic_iff]
  refine ⟨fun hadj ↦ ⟨{C | (C.supp ∩ J).Nonempty}, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun hxJ ↦ ⟨M.graph.connectedComponentMk x,
      ⟨x, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hxJ⟩,
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩, ?_⟩
    rintro ⟨C, ⟨y, hyC, hyJ⟩, hxC⟩
    obtain ⟨p⟩ := C.reachable_of_mem_supp hyC hxC
    exact CoxeterMatrix.walk_mem_of_forall_not_adj hadj p hyJ
  · rintro ⟨S, rfl⟩ i hi j hj hadj
    simp only [Set.mem_iUnion] at hi hj
    obtain ⟨C, hCS, hiC⟩ := hi
    exact hj ⟨C, hCS, C.mem_supp_of_adj_mem_supp hiC hadj⟩

/-- Complement symmetry of parabolic normality: `cs.parabolic Jᶜ` is normal if and only if
`cs.parabolic J` is normal. -/
theorem normal_parabolic_compl_iff {J : Set B} :
    (cs.parabolic Jᶜ).Normal ↔ (cs.parabolic J).Normal := by
  rw [cs.normal_parabolic_iff, cs.normal_parabolic_iff]
  refine ⟨fun h i hi j hj hadj ↦ h j hj i (not_not.mpr hi) hadj.symm,
    fun h i hi j hj hadj ↦ h j (Set.notMem_compl_iff.mp hj) i hi hadj.symm⟩

/-- Every connected-component parabolic subgroup `cs.componentParabolic C` is normal in `W`. -/
instance normal_componentParabolic (C : M.graph.ConnectedComponent) :
    (cs.componentParabolic C).Normal :=
  cs.normal_parabolic_iff.mpr fun _ hi _ hj hadj ↦ hj (C.mem_supp_of_adj_mem_supp hi hadj)

/-- Elements from distinct connected-component parabolic subgroups commute elementwise. -/
theorem commute_of_mem_componentParabolic {C C' : M.graph.ConnectedComponent} (hCC' : C ≠ C')
    {u v : W} (hu : u ∈ cs.componentParabolic C) (hv : v ∈ cs.componentParabolic C') :
    Commute u v :=
  cs.commute_of_mem_parabolic
    (fun _ hi _ hj hadj ↦ hCC' (C.eq_of_common_vertex (C.mem_supp_of_adj_mem_supp hi hadj) hj))
    hu hv

/-- Distinct connected-component parabolic subgroups intersect trivially. -/
theorem componentParabolic_inf_eq_bot_of_ne {C C' : M.graph.ConnectedComponent} (hCC' : C ≠ C') :
    cs.componentParabolic C ⊓ cs.componentParabolic C' = ⊥ :=
  cs.parabolic_inf_eq_bot_of_disjoint (M.graph.pairwise_disjoint_supp_connectedComponent hCC')

/-- When no edge of `M.graph` crosses between `J` and `Jᶜ`, elements of `cs.parabolic J` and
`cs.parabolic Jᶜ` commute elementwise. -/
theorem commute_of_mem_parabolic_compl {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j)
    {u v : W} (hu : u ∈ cs.parabolic J) (hv : v ∈ cs.parabolic Jᶜ) :
    Commute u v :=
  cs.commute_of_mem_parabolic hJ hu hv

/-- Coxeter length is additive across `cs.parabolic J` and `cs.parabolic Jᶜ`. -/
theorem length_mul_of_mem_parabolic_compl {J : Set B} {u v : W}
    (hu : u ∈ cs.parabolic J) (hv : v ∈ cs.parabolic Jᶜ) :
    cs.length (u * v) = cs.length u + cs.length v :=
  cs.length_mul_of_mem_parabolic_disjoint disjoint_compl_right hu hv

/-- Direct-product decomposition of a Coxeter group along a boundary-free index subset `J : Set B`:
multiplication `(u, v) ↦ u * v` defines a group isomorphism
`cs.parabolic J × cs.parabolic Jᶜ ≃* W`. -/
noncomputable def parabolicComplMulEquiv {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) :
    cs.parabolic J × cs.parabolic Jᶜ ≃* W :=
  (cs.parabolicDisjointMulEquiv disjoint_compl_right hJ).trans
    ((MulEquiv.subgroupCongr (by rw [Set.union_compl_self, cs.parabolic_univ])).trans
      Subgroup.topEquiv)

@[simp, grind =]
theorem parabolicComplMulEquiv_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j)
    (p : cs.parabolic J × cs.parabolic Jᶜ) :
    cs.parabolicComplMulEquiv hJ p = p.1.val * p.2.val := by
  simp [parabolicComplMulEquiv]

@[simp, grind =]
theorem fst_parabolicComplMulEquiv_symm_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (w : W) :
    (((cs.parabolicComplMulEquiv hJ).symm w).1 : W) = cs.minimalCosetRep Jᶜ w := by
  simp [parabolicComplMulEquiv]

@[simp, grind =]
theorem snd_parabolicComplMulEquiv_symm_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (w : W) :
    (((cs.parabolicComplMulEquiv hJ).symm w).2 : W) = cs.minimalCosetRep J w := by
  simp [parabolicComplMulEquiv]

/-- Explicit formula for the inverse of `CoxeterSystem.parabolicComplMulEquiv` in terms of minimal
coset representatives. -/
theorem parabolicComplMulEquiv_symm_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (w : W) :
    (cs.parabolicComplMulEquiv hJ).symm w =
      (⟨cs.minimalCosetRep Jᶜ w,
        cs.minimalCosetRep_mem_parabolic_of_mem_union disjoint_compl_right hJ
          (by rw [Set.union_compl_self, cs.parabolic_univ]; exact Subgroup.mem_top w)⟩,
       ⟨cs.minimalCosetRep J w,
        cs.minimalCosetRep_mem_parabolic_of_mem_union disjoint_compl_left
          (fun _ hj _ hi h ↦ hJ _ hi _ hj h.symm)
          (by rw [Set.compl_union_self, cs.parabolic_univ]; exact Subgroup.mem_top w)⟩) :=
  Prod.ext (Subtype.ext (cs.fst_parabolicComplMulEquiv_symm_apply hJ w))
    (Subtype.ext (cs.snd_parabolicComplMulEquiv_symm_apply hJ w))

private lemma mul_mem_center_of_mem_center_parabolic {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j)
    (u : Subgroup.center (cs.parabolic J)) (v : Subgroup.center (cs.parabolic Jᶜ)) :
    u.val.val * v.val.val ∈ Subgroup.center W := by
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  set p := (cs.parabolicComplMulEquiv hJ).symm g
  have hg : g = p.1.val * p.2.val :=
    ((cs.parabolicComplMulEquiv hJ).apply_symm_apply g).symm.trans
      (cs.parabolicComplMulEquiv_apply hJ p)
  have hu : p.1.val * u.val.val = u.val.val * p.1.val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp u.property p.1)
  have hv : p.2.val * v.val.val = v.val.val * p.2.val :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp v.property p.2)
  have hpu : p.2.val * u.val.val = u.val.val * p.2.val :=
    (cs.commute_of_mem_parabolic hJ u.val.property p.2.property).symm.eq
  have hpv : p.1.val * v.val.val = v.val.val * p.1.val :=
    (cs.commute_of_mem_parabolic hJ p.1.property v.val.property).eq
  rw [hg]
  calc (p.1.val * p.2.val) * (u.val.val * v.val.val)
      = p.1.val * (p.2.val * u.val.val) * v.val.val := by group
    _ = p.1.val * (u.val.val * p.2.val) * v.val.val := by rw [hpu]
    _ = (p.1.val * u.val.val) * (p.2.val * v.val.val) := by group
    _ = (u.val.val * p.1.val) * (v.val.val * p.2.val) := by rw [hu, hv]
    _ = u.val.val * (p.1.val * v.val.val) * p.2.val := by group
    _ = u.val.val * (v.val.val * p.1.val) * p.2.val := by rw [hpv]
    _ = (u.val.val * v.val.val) * (p.1.val * p.2.val) := by group

private lemma fst_symm_mem_center_parabolic {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (z : Subgroup.center W) :
    ((cs.parabolicComplMulEquiv hJ).symm z.val).1 ∈ Subgroup.center (cs.parabolic J) := by
  set q := (cs.parabolicComplMulEquiv hJ).symm z.val
  have hz : z.val = q.1.val * q.2.val :=
    ((cs.parabolicComplMulEquiv hJ).apply_symm_apply z.val).symm.trans
      (cs.parabolicComplMulEquiv_apply hJ q)
  refine Subgroup.mem_center_iff.mpr fun u ↦ Subtype.ext ?_
  change u.val * q.1.val = q.1.val * u.val
  have hcz : u.val * z.val = z.val * u.val := Subgroup.mem_center_iff.mp z.property u.val
  have hcomm : q.2.val * u.val = u.val * q.2.val :=
    (cs.commute_of_mem_parabolic hJ u.property q.2.property).symm.eq
  have h1 : (u.val * q.1.val) * q.2.val = (q.1.val * u.val) * q.2.val := by
    calc (u.val * q.1.val) * q.2.val
        = u.val * (q.1.val * q.2.val) := mul_assoc _ _ _
      _ = (q.1.val * q.2.val) * u.val := by rw [← hz, hcz]
      _ = q.1.val * (q.2.val * u.val) := mul_assoc _ _ _
      _ = q.1.val * (u.val * q.2.val) := by rw [hcomm]
      _ = (q.1.val * u.val) * q.2.val := (mul_assoc _ _ _).symm
  exact mul_right_cancel h1

private lemma snd_symm_mem_center_parabolic {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (z : Subgroup.center W) :
    ((cs.parabolicComplMulEquiv hJ).symm z.val).2 ∈ Subgroup.center (cs.parabolic Jᶜ) := by
  set q := (cs.parabolicComplMulEquiv hJ).symm z.val
  have hz : z.val = q.1.val * q.2.val :=
    ((cs.parabolicComplMulEquiv hJ).apply_symm_apply z.val).symm.trans
      (cs.parabolicComplMulEquiv_apply hJ q)
  refine Subgroup.mem_center_iff.mpr fun v ↦ Subtype.ext ?_
  change v.val * q.2.val = q.2.val * v.val
  have hcz : v.val * z.val = z.val * v.val := Subgroup.mem_center_iff.mp z.property v.val
  have hcomm : v.val * q.1.val = q.1.val * v.val :=
    (cs.commute_of_mem_parabolic hJ q.1.property v.property).symm.eq
  have h1 : q.1.val * (v.val * q.2.val) = q.1.val * (q.2.val * v.val) := by
    calc q.1.val * (v.val * q.2.val)
        = (q.1.val * v.val) * q.2.val := (mul_assoc _ _ _).symm
      _ = (v.val * q.1.val) * q.2.val := by rw [hcomm]
      _ = v.val * (q.1.val * q.2.val) := mul_assoc _ _ _
      _ = (q.1.val * q.2.val) * v.val := by rw [← hz, hcz]
      _ = q.1.val * (q.2.val * v.val) := mul_assoc _ _ _
  exact mul_left_cancel h1

/-- Center decomposition along a boundary-free index subset `J : Set B`: restricting
`cs.parabolicComplMulEquiv hJ` to centers yields a group isomorphism
`Subgroup.center (cs.parabolic J) × Subgroup.center (cs.parabolic Jᶜ) ≃* Subgroup.center W`. -/
noncomputable def centerParabolicComplMulEquiv {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) :
    Subgroup.center (cs.parabolic J) × Subgroup.center (cs.parabolic Jᶜ) ≃*
      Subgroup.center W where
  toFun p := ⟨p.1.val.val * p.2.val.val, mul_mem_center_of_mem_center_parabolic cs hJ p.1 p.2⟩
  invFun z :=
    (⟨((cs.parabolicComplMulEquiv hJ).symm z.val).1, fst_symm_mem_center_parabolic cs hJ z⟩,
     ⟨((cs.parabolicComplMulEquiv hJ).symm z.val).2, snd_symm_mem_center_parabolic cs hJ z⟩)
  left_inv p := by
    have hsymm : (cs.parabolicComplMulEquiv hJ).symm (p.1.val.val * p.2.val.val) =
        (p.1.val, p.2.val) := by
      rw [← cs.parabolicComplMulEquiv_apply hJ (p.1.val, p.2.val)]
      exact (cs.parabolicComplMulEquiv hJ).symm_apply_apply (p.1.val, p.2.val)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hsymm))
      (Subtype.ext (congrArg Prod.snd hsymm))
  right_inv z := Subtype.ext <|
    (cs.parabolicComplMulEquiv_apply hJ ((cs.parabolicComplMulEquiv hJ).symm z.val)).symm.trans
      ((cs.parabolicComplMulEquiv hJ).apply_symm_apply z.val)
  map_mul' p₁ p₂ := Subtype.ext <| by
    have hcomm := (cs.commute_of_mem_parabolic hJ p₂.1.val.property p₁.2.val.property).eq
    change p₁.1.val.val * p₂.1.val.val * (p₁.2.val.val * p₂.2.val.val) =
      p₁.1.val.val * p₁.2.val.val * (p₂.1.val.val * p₂.2.val.val)
    calc p₁.1.val.val * p₂.1.val.val * (p₁.2.val.val * p₂.2.val.val)
        = p₁.1.val.val * (p₂.1.val.val * p₁.2.val.val) * p₂.2.val.val := by group
      _ = p₁.1.val.val * (p₁.2.val.val * p₂.1.val.val) * p₂.2.val.val := by rw [hcomm]
      _ = p₁.1.val.val * p₁.2.val.val * (p₂.1.val.val * p₂.2.val.val) := by group

@[simp, grind =]
theorem centerParabolicComplMulEquiv_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j)
    (p : Subgroup.center (cs.parabolic J) × Subgroup.center (cs.parabolic Jᶜ)) :
    (cs.centerParabolicComplMulEquiv hJ p : W) = p.1.val.val * p.2.val.val := (rfl)

@[simp, grind =]
theorem fst_centerParabolicComplMulEquiv_symm_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (z : Subgroup.center W) :
    ((((cs.centerParabolicComplMulEquiv hJ).symm z).1 : cs.parabolic J) : W) =
      cs.minimalCosetRep Jᶜ z.val :=
  cs.fst_parabolicComplMulEquiv_symm_apply hJ z.val

@[simp, grind =]
theorem snd_centerParabolicComplMulEquiv_symm_apply {J : Set B}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, ¬ M.graph.Adj i j) (z : Subgroup.center W) :
    ((((cs.centerParabolicComplMulEquiv hJ).symm z).2 : cs.parabolic Jᶜ) : W) =
      cs.minimalCosetRep J z.val :=
  cs.snd_parabolicComplMulEquiv_symm_apply hJ z.val

end NormalParabolic

end CoxeterSystem

end

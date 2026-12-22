module

public import Mathlib.Topology.Sets.VietorisTopology
public import TauCeti.Topology.Sets.Compacts

import Mathlib.Topology.Instances.Rat

/-!
# Vietoris Hit-and-Miss Calculus, Bases, Lattices, and Incidence

This module develops the set-theoretic hit-and-miss calculus of upper, lower, basic, and split
Vietoris families on `Set (Set X)` together with their restriction, lattice, decomposition, basis,
functoriality, pushforward-density, and Hausdorff incidence / singleton characterizations on
Mathlib's canonical hyperspaces `TopologicalSpace.Compacts X` and
`TopologicalSpace.NonemptyCompacts X` (extending `Mathlib.Topology.Sets.VietorisTopology` and
`TauCeti.Topology.Sets.Compacts`).

## Main declarations

- `Set.vietorisUpper`, `Set.vietorisLower`, `Set.vietorisBasic`, `Set.vietorisBasic_zero`,
  `Set.vietorisSplit`, `Set.vietorisSplit_zero`, `Set.vietorisSplit_univ_singleton`: set-theoretic
  upper ($\mathcal{V}^+(U)$), lower ($\mathcal{V}^-(U)$), basic ($\langle U_1, \dots, U_k \rangle$),
  and split ($\langle U_0; U_1, \dots, U_k \rangle$) Vietoris families on `Set (Set X)`, with
  complementation duality, lattice laws, `Fin.append` split intersections, refinement inclusion,
  and `Set.image` / `Set.singleton` preimage formulas (`Set.preimage_singleton_vietorisSplit`,
  `Set.preimage_singleton_vietorisBasic_of_pos`, `Set.preimage_singleton_vietorisBasic_zero`).
- `TopologicalSpace.Compacts.instCompleteLattice`, `TopologicalSpace.Compacts.coe_sSup`,
  `TopologicalSpace.Compacts.coe_sInf`, `TopologicalSpace.Compacts.homeomorphSumNonemptyCompacts`:
  complete lattice structure on `Compacts X` for compact Hausdorff `X` and the clopen sum
  decomposition `PUnit ⊕ NonemptyCompacts X ≃ₜ Compacts X` for arbitrary topological spaces `X`.
- `TopologicalSpace.Compacts.vietorisUpper`, `TopologicalSpace.Compacts.vietorisLower`,
  `TopologicalSpace.Compacts.vietorisBasicOpen`, `TopologicalSpace.Compacts.vietorisSplitBasis`,
  `TopologicalSpace.Compacts.isTopologicalBasis_vietorisSplitBasis`: indexed Vietoris upper, lower,
  and split basic sets and the `Fin`-indexed split topological basis on `Compacts X`.
- `TopologicalSpace.NonemptyCompacts.vietorisUpper`,
  `TopologicalSpace.NonemptyCompacts.vietorisLower`,
  `TopologicalSpace.NonemptyCompacts.vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.vietorisUpper_eq_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.vietorisLower_eq_vietorisBasic`,
  `TopologicalSpace.NonemptyCompacts.preimage_toCompacts_vietorisBasicOpen_eq_cons`,
  `TopologicalSpace.NonemptyCompacts.vietorisBasic_inter`,
  `TopologicalSpace.NonemptyCompacts.vietorisBasicBasis`,
  `TopologicalSpace.NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis`: indexed Vietoris
  sets, restriction/intersection laws, and `Fin`-indexed (`1 ≤ k`) basis on `NonemptyCompacts X`.
- `TopologicalSpace.Compacts.mapHomeomorph`, `TopologicalSpace.NonemptyCompacts.equiv`,
  `TopologicalSpace.NonemptyCompacts.mapHomeomorph`, `TopologicalSpace.Compacts.denseRange_map_iff`,
  `TopologicalSpace.NonemptyCompacts.denseRange_map_iff`: functorial homeomorphisms induced by
  `X ≃ₜ Y`, pushforward preimage/range formulas, and two-way pushforward density equivalences.
- `TopologicalSpace.Compacts.incidenceSet`, `TopologicalSpace.NonemptyCompacts.incidenceSet`,
  `TopologicalSpace.Compacts.isClosed_incidenceSet_iff`,
  `TopologicalSpace.Compacts.isClosed_incidenceSet_swap_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosed_incidenceSet_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosed_incidenceSet_swap_iff`,
  `TopologicalSpace.Compacts.isClosed_range_singleton_iff`,
  `TopologicalSpace.Compacts.isClosedEmbedding_singleton_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosed_range_singleton_iff`,
  `TopologicalSpace.NonemptyCompacts.isClosedEmbedding_singleton_iff`,
  `TopologicalSpace.Compacts.tfae_t2Space`: incidence relations and `T2Space X` equivalences.
-/

@[expose] public section

open Set Topology TopologicalSpace

/-! ### Part 1: Set-Theoretic Vietoris Hit-and-Miss Families -/

namespace Set

section VietorisSetFamilies
variable {X Y : Type*} {k m n : ℕ}

/-- Upper Vietoris family $\mathcal{V}^+(U) = \{A \subseteq X \mid A \subseteq U\}$. -/
def vietorisUpper (U : Set X) : Set (Set X) := {A : Set X | A ⊆ U}

/-- Definitional unfolding of `Set.vietorisUpper`. -/
lemma vietorisUpper_def (U : Set X) : vietorisUpper U = {A : Set X | A ⊆ U} := rfl

/-- Membership characterization for `Set.vietorisUpper`. -/
@[simp, grind =] lemma mem_vietorisUpper_iff {U A : Set X} : A ∈ vietorisUpper U ↔ A ⊆ U := Iff.rfl

/-- Lower Vietoris family $\mathcal{V}^-(U) = \{A \subseteq X \mid (A \cap U)\text{ nonempty}\}$. -/
def vietorisLower (U : Set X) : Set (Set X) := {A : Set X | (A ∩ U).Nonempty}

/-- Definitional unfolding of `Set.vietorisLower`. -/
lemma vietorisLower_def (U : Set X) : vietorisLower U = {A : Set X | (A ∩ U).Nonempty} := rfl

/-- Membership characterization for `Set.vietorisLower`. -/
@[simp, grind =] lemma mem_vietorisLower_iff {U A : Set X} :
    A ∈ vietorisLower U ↔ (A ∩ U).Nonempty := Iff.rfl

/-- Basic Vietoris family of subsets $A \subseteq \bigcup_j U_j$ meeting every $U_j$. -/
def vietorisBasic (U : Fin k → Set X) : Set (Set X) :=
  vietorisUpper (⋃ j, U j) ∩ ⋂ j, vietorisLower (U j)

/-- Definitional unfolding of `Set.vietorisBasic`. -/
lemma vietorisBasic_def (U : Fin k → Set X) :
    vietorisBasic U = vietorisUpper (⋃ j, U j) ∩ ⋂ j, vietorisLower (U j) := rfl

/-- Membership characterization for `Set.vietorisBasic`. -/
@[simp, grind =] lemma mem_vietorisBasic_iff {U : Fin k → Set X} {A : Set X} :
    A ∈ vietorisBasic U ↔ A ⊆ (⋃ j, U j) ∧ ∀ j, (A ∩ U j).Nonempty := by simp [vietorisBasic]

/-- The empty-tuple basic Vietoris family (`k = 0`) consists solely of `∅`. -/
@[simp, grind =] lemma vietorisBasic_zero (U : Fin 0 → Set X) : vietorisBasic U = {∅} := by
  ext A; simp

/-- Split basic Vietoris family of subsets $A \subseteq U_0$ meeting every $U_j$. -/
def vietorisSplit (U₀ : Set X) (U : Fin k → Set X) : Set (Set X) :=
  vietorisUpper U₀ ∩ ⋂ j, vietorisLower (U j)

/-- Definitional unfolding of `Set.vietorisSplit`. -/
lemma vietorisSplit_def (U₀ : Set X) (U : Fin k → Set X) :
    vietorisSplit U₀ U = vietorisUpper U₀ ∩ ⋂ j, vietorisLower (U j) := rfl

/-- Membership characterization for `Set.vietorisSplit`. -/
@[simp, grind =] lemma mem_vietorisSplit_iff {U₀ : Set X} {U : Fin k → Set X} {A : Set X} :
    A ∈ vietorisSplit U₀ U ↔ A ⊆ U₀ ∧ ∀ j, (A ∩ U j).Nonempty := by simp [vietorisSplit]

/-- A split Vietoris family with zero hit sets (`k = 0`) equals `Set.vietorisUpper U₀`. -/
@[simp, grind =] lemma vietorisSplit_zero (U₀ : Set X) (U : Fin 0 → Set X) :
    vietorisSplit U₀ U = vietorisUpper U₀ := by ext A; simp

/-- A split Vietoris family with upper bound `Set.univ` and one hit set equals `vietorisLower`. -/
@[simp, grind =] lemma vietorisSplit_univ_singleton (U₁ : Set X) :
    vietorisSplit Set.univ ![U₁] = vietorisLower U₁ := by ext A; simp

/-- Every basic Vietoris family `Set.vietorisBasic U` equals `Set.vietorisSplit (⋃ j, U j) U`. -/
lemma vietorisBasic_eq_vietorisSplit (U : Fin k → Set X) :
    vietorisBasic U = vietorisSplit (⋃ j, U j) U := rfl

/-- Complementation duality: $(\mathcal{V}^+(U))^{\mathrm{c}} = \mathcal{V}^-(U^{\mathrm{c}})$. -/
@[simp, grind =] lemma compl_vietorisUpper (U : Set X) :
    (vietorisUpper U)ᶜ = vietorisLower Uᶜ := by ext A; simp [Set.not_subset, Set.Nonempty]

/-- Complementation duality: $(\mathcal{V}^-(U))^{\mathrm{c}} = \mathcal{V}^+(U^{\mathrm{c}})$. -/
@[simp, grind =] lemma compl_vietorisLower (U : Set X) :
    (vietorisLower U)ᶜ = vietorisUpper Uᶜ := by ext A; simp [Set.Nonempty, Set.subset_def]

/-- Monotonicity of `Set.vietorisUpper` with respect to subset inclusion. -/
lemma vietorisUpper_mono {U V : Set X} (hUV : U ⊆ V) : vietorisUpper U ⊆ vietorisUpper V :=
  fun _ hA ↦ hA.trans hUV

/-- Monotonicity of `Set.vietorisLower` with respect to subset inclusion. -/
lemma vietorisLower_mono {U V : Set X} (hUV : U ⊆ V) : vietorisLower U ⊆ vietorisLower V :=
  fun A hA ↦ hA.mono (Set.inter_subset_inter_right A hUV)

/-- Upper Vietoris boundary identity at `Set.univ`. -/
@[simp, grind =] lemma vietorisUpper_univ : vietorisUpper (Set.univ : Set X) = Set.univ := by
  ext A; simp

/-- Upper Vietoris boundary identity at `∅`. -/
@[simp, grind =] lemma vietorisUpper_empty : vietorisUpper (∅ : Set X) = {∅} := by ext A; simp

/-- Lower Vietoris boundary identity at `∅`. -/
@[simp, grind =] lemma vietorisLower_empty : vietorisLower (∅ : Set X) = ∅ := by ext A; simp

/-- Lower Vietoris boundary identity at `Set.univ`. -/
@[simp, grind =] lemma vietorisLower_univ : vietorisLower (Set.univ : Set X) = {∅}ᶜ := by
  ext A
  rw [mem_vietorisLower_iff, Set.inter_univ, Set.mem_compl_iff, Set.mem_singleton_iff,
    ← ne_eq, Set.ne_empty_iff_nonempty]

/-- `Set.vietorisUpper` preserves binary intersections. -/
@[simp, grind =] lemma vietorisUpper_inter (U V : Set X) :
    vietorisUpper (U ∩ V) = vietorisUpper U ∩ vietorisUpper V := by ext A; exact subset_inter_iff

/-- `Set.vietorisLower` preserves binary unions. -/
@[simp, grind =] lemma vietorisLower_union (U V : Set X) :
    vietorisLower (U ∪ V) = vietorisLower U ∪ vietorisLower V := by
  ext A; simp [Set.inter_union_distrib_left, Set.union_nonempty]

/-- Binary intersection of split Vietoris families via intersected upper set and `Fin.append`. -/
@[simp, grind =] lemma vietorisSplit_inter (U₀ V₀ : Set X) (U : Fin m → Set X) (V : Fin n → Set X) :
    vietorisSplit U₀ U ∩ vietorisSplit V₀ V = vietorisSplit (U₀ ∩ V₀) (Fin.append U V) := by
  ext A; simp only [vietorisSplit, mem_inter_iff, mem_iInter, vietorisUpper_inter,
    Fin.forall_fin_add, Fin.append_left, Fin.append_right]; tauto

/-- Refinement inclusion criterion for basic Vietoris families. -/
lemma vietorisBasic_subset {U : Fin m → Set X} {V : Fin n → Set X}
    (hsub : ∀ i, U i ⊆ ⋃ j, V j) (hinter : ∀ j, ∃ i, U i ⊆ V j) :
    vietorisBasic U ⊆ vietorisBasic V := by
  intro A hA; rw [mem_vietorisBasic_iff] at hA ⊢
  exact ⟨hA.1.trans (iUnion_subset hsub),
    fun j ↦ let ⟨i, hi⟩ := hinter j; (hA.2 i).mono (inter_subset_inter_right A hi)⟩

/-- Direct-image preimage of `Set.vietorisUpper`. -/
@[simp, grind =] lemma preimage_image_vietorisUpper (f : X → Y) (V : Set Y) :
    Set.image f ⁻¹' vietorisUpper V = vietorisUpper (f ⁻¹' V) := by ext A; simp [image_subset_iff]

/-- Direct-image preimage of `Set.vietorisLower`. -/
@[simp, grind =] lemma preimage_image_vietorisLower (f : X → Y) (V : Set Y) :
    Set.image f ⁻¹' vietorisLower V = vietorisLower (f ⁻¹' V) := by ext A; simp [Set.Nonempty]

/-- Direct-image preimage of `Set.vietorisBasic`. -/
@[simp, grind =] lemma preimage_image_vietorisBasic (f : X → Y) (V : Fin k → Set Y) :
    Set.image f ⁻¹' vietorisBasic V = vietorisBasic (fun j ↦ f ⁻¹' V j) := by
  ext A; simp [image_subset_iff, preimage_iUnion, Set.Nonempty]

/-- Direct-image preimage of `Set.vietorisSplit`. -/
@[simp, grind =] lemma preimage_image_vietorisSplit (f : X → Y) (V₀ : Set Y) (V : Fin k → Set Y) :
    Set.image f ⁻¹' vietorisSplit V₀ V = vietorisSplit (f ⁻¹' V₀) (fun j ↦ f ⁻¹' V j) := by
  ext A; simp [image_subset_iff, Set.Nonempty]

/-- Preimage of `Set.vietorisUpper` along `Set.singleton`. -/
@[simp, grind =] lemma preimage_singleton_vietorisUpper (U : Set X) :
    (Set.singleton : X → Set X) ⁻¹' vietorisUpper U = U := by
  ext x; change ({x} : Set X) ⊆ U ↔ x ∈ U; simp

/-- Preimage of `Set.vietorisLower` along `Set.singleton`. -/
@[simp, grind =] lemma preimage_singleton_vietorisLower (U : Set X) :
    (Set.singleton : X → Set X) ⁻¹' vietorisLower U = U := by
  ext x; change (({x} : Set X) ∩ U).Nonempty ↔ x ∈ U; simp

/-- Preimage of `Set.vietorisSplit U₀ U` along `Set.singleton` equals $U_0 \cap \bigcap_j U_j$. -/
@[simp, grind =] lemma preimage_singleton_vietorisSplit (U₀ : Set X) (U : Fin k → Set X) :
    (Set.singleton : X → Set X) ⁻¹' vietorisSplit U₀ U = U₀ ∩ ⋂ j, U j := by
  rw [vietorisSplit_def, preimage_inter, preimage_iInter, preimage_singleton_vietorisUpper]
  simp_rw [preimage_singleton_vietorisLower]

/-- For `1 ≤ k`, the preimage of `Set.vietorisBasic U` along `Set.singleton` is $\bigcap_j U_j$. -/
lemma preimage_singleton_vietorisBasic_of_pos {k : ℕ} (hk : 1 ≤ k) (U : Fin k → Set X) :
    (Set.singleton : X → Set X) ⁻¹' vietorisBasic U = ⋂ j, U j := by
  rw [vietorisBasic_eq_vietorisSplit, preimage_singleton_vietorisSplit, inter_eq_right]
  exact (iInter_subset U ⟨0, hk⟩).trans (subset_iUnion U ⟨0, hk⟩)

/-- For `k = 0`, the preimage of `Set.vietorisBasic U` along `Set.singleton` is empty. -/
@[grind =] lemma preimage_singleton_vietorisBasic_zero (U : Fin 0 → Set X) :
    (Set.singleton : X → Set X) ⁻¹' vietorisBasic U = ∅ := by
  ext x; change ({x} : Set X) ∈ vietorisBasic U ↔ False; simp

end VietorisSetFamilies
end Set

/-! ### Part 2: Complete Lattice & Clopen Sum Decomposition on `Compacts X` -/

namespace TopologicalSpace

section CompleteLattice
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

namespace Compacts

/-- On a compact Hausdorff space $X$, `Compacts X` forms a complete lattice under subset inclusion,
extending `DistribLattice` and `BoundedOrder` with closures of unions and intersections. -/
noncomputable instance instCompleteLattice : CompleteLattice (Compacts X) where
  __ := (inferInstance : DistribLattice (Compacts X))
  __ := (inferInstance : BoundedOrder (Compacts X))
  sSup S := ⟨closure (⋃ K ∈ S, (K : Set X)), isClosed_closure.isCompact⟩
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (subset_biUnion_of_mem hK).trans subset_closure,
      fun K hK ↦ K.isCompact.isClosed.closure_subset_iff.mpr (iUnion₂_subset hK)⟩
  sInf S := ⟨⋂ K ∈ S, (K : Set X), (isClosed_biInter fun K _ ↦ K.isCompact.isClosed).isCompact⟩
  isGLB_sInf _ := ⟨fun _ hK ↦ biInter_subset_of_mem hK, fun _ hK ↦ subset_iInter₂ hK⟩

end Compacts

/-- In a compact Hausdorff space $X$, `↑(sSup S)` in `Compacts X` is `closure (⋃ K ∈ S, K)`. -/
@[simp, norm_cast] theorem Compacts.coe_sSup (S : Set (Compacts X)) :
    (↑(sSup S) : Set X) = closure (⋃ K ∈ S, (K : Set X)) := rfl

/-- In a compact Hausdorff space $X$, `↑(sInf S)` in `Compacts X` is $\bigcap_{K \in S} K$. -/
@[simp, norm_cast] theorem Compacts.coe_sInf (S : Set (Compacts X)) :
    (↑(sInf S) : Set X) = ⋂ K ∈ S, (K : Set X) := rfl

end CompleteLattice

section ClopenSum
variable {X : Type*} [TopologicalSpace X]

/-- For any topological space $X$ (without separation assumptions), `Compacts X` decomposes
homeomorphically as `PUnit ⊕ NonemptyCompacts X` via `⊥` and `NonemptyCompacts.toCompacts`. -/
noncomputable def Compacts.homeomorphSumNonemptyCompacts :
    PUnit ⊕ NonemptyCompacts X ≃ₜ Compacts X :=
  Equiv.toHomeomorphOfContinuousOpen
    { toFun := Sum.elim (fun _ ↦ ⊥) NonemptyCompacts.toCompacts
      invFun := fun K ↦ @dite _ (K : Set X).Nonempty (Classical.propDecidable _)
        (fun h ↦ Sum.inr ⟨K, h⟩) (fun _ ↦ Sum.inl PUnit.unit)
      left_inv := fun | .inl _ => by simp | .inr K => by simp [K.nonempty]
      right_inv := fun K ↦ by
        classical
        by_cases h : (K : Set X).Nonempty
        · simp [h]
        · simp only [dite_eq_right_iff.mpr fun h' ↦ False.elim (h h'), Sum.elim_inl]
          exact (Compacts.coe_eq_empty.mp (not_nonempty_iff_eq_empty.mp h)).symm }
    (continuous_bot.sumElim NonemptyCompacts.continuous_toCompacts)
    (fun s hs ↦ by
      rw [isOpen_sum_iff] at hs
      change IsOpen (Sum.elim (fun _ ↦ (⊥ : Compacts X)) NonemptyCompacts.toCompacts '' s)
      have himg : Sum.elim (fun _ ↦ (⊥ : Compacts X)) NonemptyCompacts.toCompacts '' s =
          ((fun _ ↦ (⊥ : Compacts X)) '' (Sum.inl ⁻¹' s)) ∪
            (NonemptyCompacts.toCompacts '' (Sum.inr ⁻¹' s)) := by
        ext K; simp only [mem_image, Sum.exists, Sum.elim_inl, Sum.elim_inr,
          mem_union, mem_preimage]
      rw [himg]
      refine IsOpen.union ?_ (NonemptyCompacts.isOpenEmbedding_toCompacts.isOpenMap _ hs.2)
      rcases eq_empty_or_nonempty (Sum.inl ⁻¹' s) with h0 | ⟨u, hu⟩
      · rw [h0, image_empty]; exact isOpen_empty
      · have h_sub : Sum.inl ⁻¹' s = univ := eq_univ_of_forall fun v ↦ Subsingleton.elim u v ▸ hu
        rw [h_sub, image_univ, range_const]
        exact Compacts.isClopen_singleton_bot.isOpen)

/-- Definitional unfolding of the forward map of `Compacts.homeomorphSumNonemptyCompacts`. -/
lemma Compacts.homeomorphSumNonemptyCompacts_def :
    (Compacts.homeomorphSumNonemptyCompacts : PUnit ⊕ NonemptyCompacts X → Compacts X) =
      Sum.elim (fun _ ↦ ⊥) NonemptyCompacts.toCompacts := rfl

/-- Evaluating `Compacts.homeomorphSumNonemptyCompacts` on the left summand yields `⊥`. -/
@[simp, grind =] lemma Compacts.homeomorphSumNonemptyCompacts_apply_inl (u : PUnit) :
    Compacts.homeomorphSumNonemptyCompacts (X := X) (Sum.inl u) = ⊥ := rfl

/-- Evaluating `Compacts.homeomorphSumNonemptyCompacts` on `Sum.inr K` yields `K.toCompacts`. -/
@[simp, grind =] lemma Compacts.homeomorphSumNonemptyCompacts_apply_inr (K : NonemptyCompacts X) :
    Compacts.homeomorphSumNonemptyCompacts (Sum.inr K) = K.toCompacts := rfl

/-- The inverse of `Compacts.homeomorphSumNonemptyCompacts` sends `⊥` to `Sum.inl PUnit.unit`. -/
@[simp, grind =] lemma Compacts.homeomorphSumNonemptyCompacts_symm_bot :
    (Compacts.homeomorphSumNonemptyCompacts (X := X)).symm ⊥ = Sum.inl PUnit.unit :=
  Compacts.homeomorphSumNonemptyCompacts.injective (by simp)

/-- The inverse of `Compacts.homeomorphSumNonemptyCompacts` sends `K.toCompacts` to `Sum.inr K`. -/
@[simp, grind =] lemma Compacts.homeomorphSumNonemptyCompacts_symm_toCompacts
    (K : NonemptyCompacts X) :
    (Compacts.homeomorphSumNonemptyCompacts (X := X)).symm K.toCompacts = Sum.inr K :=
  Compacts.homeomorphSumNonemptyCompacts.injective (by simp)

end ClopenSum

/-! ### Part 3: Indexed Vietoris Bases on `Compacts X` and `NonemptyCompacts X` -/

namespace Compacts
section VietorisBasis
variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- Upper Vietoris set $U^+ \subseteq \mathcal{K}(X)$ of compact subsets $K \subseteq U$. -/
def vietorisUpper (U : Set X) : Set (Compacts X) := SetLike.coe ⁻¹' Set.vietorisUpper U

/-- Definitional unfolding of `Compacts.vietorisUpper`. -/
lemma vietorisUpper_def (U : Set X) :
    vietorisUpper U = (SetLike.coe : Compacts X → Set X) ⁻¹' Set.vietorisUpper U := rfl

/-- Membership characterization for `Compacts.vietorisUpper`. -/
@[simp, grind =] lemma mem_vietorisUpper_iff {U : Set X} {K : Compacts X} :
    K ∈ vietorisUpper U ↔ (K : Set X) ⊆ U := Iff.rfl

/-- Preimage of `Set.vietorisUpper U` along coercion `Compacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisUpper (U : Set X) :
    (SetLike.coe : Compacts X → Set X) ⁻¹' Set.vietorisUpper U = vietorisUpper U := rfl

/-- Lower Vietoris set $U^- \subseteq \mathcal{K}(X)$ of compact subsets $K$ meeting $U$. -/
def vietorisLower (U : Set X) : Set (Compacts X) := SetLike.coe ⁻¹' Set.vietorisLower U

/-- Definitional unfolding of `Compacts.vietorisLower`. -/
lemma vietorisLower_def (U : Set X) :
    vietorisLower U = (SetLike.coe : Compacts X → Set X) ⁻¹' Set.vietorisLower U := rfl

/-- Membership characterization for `Compacts.vietorisLower`. -/
@[simp, grind =] lemma mem_vietorisLower_iff {U : Set X} {K : Compacts X} :
    K ∈ vietorisLower U ↔ ((K : Set X) ∩ U).Nonempty := Iff.rfl

/-- Preimage of `Set.vietorisLower U` along coercion `Compacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisLower (U : Set X) :
    (SetLike.coe : Compacts X → Set X) ⁻¹' Set.vietorisLower U = vietorisLower U := rfl

/-- Complementation duality on `Compacts X`: `(vietorisUpper U)ᶜ = vietorisLower Uᶜ`. -/
@[simp, grind =] lemma compl_vietorisUpper (U : Set X) : (vietorisUpper U)ᶜ = vietorisLower Uᶜ := by
  rw [vietorisUpper_def, ← preimage_compl, Set.compl_vietorisUpper, preimage_coe_vietorisLower]

/-- Complementation duality on `Compacts X`: `(vietorisLower U)ᶜ = vietorisUpper Uᶜ`. -/
@[simp, grind =] lemma compl_vietorisLower (U : Set X) : (vietorisLower U)ᶜ = vietorisUpper Uᶜ := by
  rw [vietorisLower_def, ← preimage_compl, Set.compl_vietorisLower, preimage_coe_vietorisUpper]

/-- Monotonicity of `Compacts.vietorisUpper` under subset inclusion. -/
lemma vietorisUpper_mono {U V : Set X} (hUV : U ⊆ V) : vietorisUpper U ⊆ vietorisUpper V :=
  preimage_mono (Set.vietorisUpper_mono hUV)

/-- Monotonicity of `Compacts.vietorisLower` under subset inclusion. -/
lemma vietorisLower_mono {U V : Set X} (hUV : U ⊆ V) : vietorisLower U ⊆ vietorisLower V :=
  preimage_mono (Set.vietorisLower_mono hUV)

/-- `Compacts.vietorisUpper Set.univ` is the whole hyperspace. -/
@[simp, grind =] lemma vietorisUpper_univ : vietorisUpper (Set.univ : Set X) = Set.univ := by
  ext K; simp

/-- `Compacts.vietorisUpper ∅` consists solely of `⊥`. -/
@[simp, grind =] lemma vietorisUpper_empty : vietorisUpper (∅ : Set X) = {⊥} := by ext K; simp

/-- `Compacts.vietorisLower ∅` is empty. -/
@[simp, grind =] lemma vietorisLower_empty : vietorisLower (∅ : Set X) = ∅ := by ext K; simp

/-- `Compacts.vietorisLower Set.univ` is the complement of `{⊥}`. -/
@[simp, grind =] lemma vietorisLower_univ : vietorisLower (Set.univ : Set X) = {⊥}ᶜ := by
  ext K; simp

/-- `Compacts.vietorisUpper` preserves binary intersections. -/
@[simp, grind =] lemma vietorisUpper_inter (U V : Set X) :
    vietorisUpper (U ∩ V) = vietorisUpper U ∩ vietorisUpper V := by
  rw [vietorisUpper_def, Set.vietorisUpper_inter, preimage_inter]; rfl

/-- `Compacts.vietorisLower` preserves binary unions. -/
@[simp, grind =] lemma vietorisLower_union (U V : Set X) :
    vietorisLower (U ∪ V) = vietorisLower U ∪ vietorisLower V := by
  rw [vietorisLower_def, Set.vietorisLower_union, preimage_union]; rfl

/-- If $U$ is open in $X$, then `Compacts.vietorisUpper U` is open in `Compacts X`. -/
lemma isOpen_vietorisUpper {U : Set X} (hU : IsOpen U) : IsOpen (vietorisUpper U) :=
  isOpen_subsets_of_isOpen hU

/-- If $F$ is closed in $X$, then `Compacts.vietorisUpper F` is closed in `Compacts X`. -/
lemma isClosed_vietorisUpper {F : Set X} (hF : IsClosed F) : IsClosed (vietorisUpper F) :=
  isClosed_subsets_of_isClosed hF

/-- If $K$ is compact in $X$, then `Compacts.vietorisUpper K` is compact in `Compacts X`. -/
lemma isCompact_vietorisUpper {K : Set X} (hK : IsCompact K) : IsCompact (vietorisUpper K) :=
  isCompact_subsets_of_isCompact hK

/-- If $U$ is open in $X$, then `Compacts.vietorisLower U` is open in `Compacts X`. -/
lemma isOpen_vietorisLower {U : Set X} (hU : IsOpen U) : IsOpen (vietorisLower U) :=
  isOpen_inter_nonempty_of_isOpen hU

/-- If $F$ is closed in $X$, then `Compacts.vietorisLower F` is closed in `Compacts X`. -/
lemma isClosed_vietorisLower {F : Set X} (hF : IsClosed F) : IsClosed (vietorisLower F) :=
  isClosed_inter_nonempty_of_isClosed hF

/-- Split basic Vietoris set in `Compacts X` of compact subsets $K \subseteq U_0$ meeting each
$U_i$. -/
def vietorisBasicOpen (U₀ : Set X) (U : Fin n → Set X) : Set (Compacts X) :=
  vietorisUpper U₀ ∩ ⋂ i, vietorisLower (U i)

/-- Definitional unfolding of `Compacts.vietorisBasicOpen`. -/
lemma vietorisBasicOpen_def (U₀ : Set X) (U : Fin n → Set X) :
    vietorisBasicOpen U₀ U = vietorisUpper U₀ ∩ ⋂ i, vietorisLower (U i) := rfl

/-- Membership characterization for `Compacts.vietorisBasicOpen`. -/
@[simp, grind =] lemma mem_vietorisBasicOpen_iff {U₀ : Set X} {U : Fin n → Set X} {K : Compacts X} :
    K ∈ vietorisBasicOpen U₀ U ↔ (K : Set X) ⊆ U₀ ∧ ∀ i, ((K : Set X) ∩ U i).Nonempty := by
  simp [vietorisBasicOpen]

/-- Preimage of `Set.vietorisSplit U₀ U` along coercion `Compacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisSplit (U₀ : Set X) (U : Fin n → Set X) :
    (SetLike.coe : Compacts X → Set X) ⁻¹' Set.vietorisSplit U₀ U = vietorisBasicOpen U₀ U := by
  rw [Set.vietorisSplit_def, preimage_inter, preimage_iInter, preimage_coe_vietorisUpper]
  simp_rw [preimage_coe_vietorisLower]; rfl

/-- Binary intersection of `Compacts.vietorisBasicOpen` sets via `Fin.append`. -/
@[simp, grind =] lemma vietorisBasicOpen_inter (U₀ V₀ : Set X)
    (U : Fin m → Set X) (V : Fin n → Set X) :
    vietorisBasicOpen U₀ U ∩ vietorisBasicOpen V₀ V =
      vietorisBasicOpen (U₀ ∩ V₀) (Fin.append U V) := by
  rw [← preimage_coe_vietorisSplit U₀ U, ← preimage_coe_vietorisSplit V₀ V, ← preimage_inter,
    Set.vietorisSplit_inter, preimage_coe_vietorisSplit]

/-- `Compacts.vietorisBasicOpen U₀ U` is open whenever $U_0$ and each $U_i$ are open in $X$. -/
lemma isOpen_vietorisBasicOpen {U₀ : Set X} {U : Fin n → Set X}
    (hU₀ : IsOpen U₀) (hU : ∀ i, IsOpen (U i)) : IsOpen (vietorisBasicOpen U₀ U) :=
  (isOpen_vietorisUpper hU₀).inter (isOpen_iInter_of_finite fun i ↦ isOpen_vietorisLower (hU i))

variable (X) in
/-- The `Fin`-indexed split Vietoris basis on `Compacts X` of sets `vietorisBasicOpen U₀ U` with
$U_0$ and each $U_i$ open in $X$. -/
def vietorisSplitBasis : Set (Set (Compacts X)) :=
  {B | ∃ (k : ℕ) (U₀ : Set X) (U : Fin k → Set X),
    IsOpen U₀ ∧ (∀ i, IsOpen (U i)) ∧ B = vietorisBasicOpen U₀ U}

variable (X) in
/-- Definitional unfolding of `Compacts.vietorisSplitBasis`. -/
lemma vietorisSplitBasis_def :
    vietorisSplitBasis X = {B | ∃ (k : ℕ) (U₀ : Set X) (U : Fin k → Set X),
      IsOpen U₀ ∧ (∀ i, IsOpen (U i)) ∧ B = vietorisBasicOpen U₀ U} := rfl

/-- Membership characterization for `Compacts.vietorisSplitBasis`. -/
@[grind =] lemma mem_vietorisSplitBasis_iff {B : Set (Compacts X)} :
    B ∈ vietorisSplitBasis X ↔ ∃ (k : ℕ) (U₀ : Set X) (U : Fin k → Set X),
      IsOpen U₀ ∧ (∀ i, IsOpen (U i)) ∧ B = vietorisBasicOpen U₀ U := Iff.rfl

/-- `Compacts.vietorisSplitBasis X` is a topological basis for the Vietoris topology on
`Compacts X`. -/
theorem isTopologicalBasis_vietorisSplitBasis :
    IsTopologicalBasis (vietorisSplitBasis X) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨_, _, _, hU₀, hU, hB⟩ ↦ hB ▸ isOpen_vietorisBasicOpen hU₀ hU) fun K W hKW hW ↦ ?_
  obtain ⟨B, ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩, hKB, hBW⟩ :=
    Compacts.isTopologicalBasis.exists_subset_of_mem_open hKW hW
  obtain ⟨k, f, -, rfl⟩ := hu_fin.fin_param
  refine ⟨vietorisBasicOpen (⋃ i, f i) f,
    ⟨k, ⋃ i, f i, f, isOpen_iUnion fun i ↦ hu_open (f i) (mem_range_self i),
      fun i ↦ hu_open (f i) (mem_range_self i), rfl⟩, ?_, fun L hL ↦ ?_⟩
  · exact mem_vietorisBasicOpen_iff.mpr
      ⟨by simpa [sUnion_range] using hKB.1, fun i ↦ hKB.2 (f i) (mem_range_self i)⟩
  · rw [mem_vietorisBasicOpen_iff] at hL
    exact hBW ⟨by simpa [sUnion_range] using hL.1, fun _ ⟨i, hfi⟩ ↦ hfi ▸ hL.2 i⟩

/-- Preimage of `Compacts.vietorisUpper U` along the singleton embedding `X → Compacts X`. -/
@[simp, grind =] lemma preimage_singleton_vietorisUpper (U : Set X) :
    ({·} : X → Compacts X) ⁻¹' vietorisUpper U = U := by ext x; simp

/-- Preimage of `Compacts.vietorisLower U` along the singleton embedding `X → Compacts X`. -/
@[simp, grind =] lemma preimage_singleton_vietorisLower (U : Set X) :
    ({·} : X → Compacts X) ⁻¹' vietorisLower U = U := by ext x; simp

end VietorisBasis
end Compacts

namespace NonemptyCompacts
section VietorisBasis
variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- Upper Vietoris set $U^+$ in `NonemptyCompacts X` of nonempty compact subsets $K \subseteq U$. -/
def vietorisUpper (U : Set X) : Set (NonemptyCompacts X) := SetLike.coe ⁻¹' Set.vietorisUpper U

/-- Definitional unfolding of `NonemptyCompacts.vietorisUpper`. -/
lemma vietorisUpper_def (U : Set X) :
    vietorisUpper U = (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisUpper U := rfl

/-- Membership characterization for `NonemptyCompacts.vietorisUpper`. -/
@[simp, grind =] lemma mem_vietorisUpper_iff {U : Set X} {K : NonemptyCompacts X} :
    K ∈ vietorisUpper U ↔ (K : Set X) ⊆ U := Iff.rfl

/-- Preimage of `Set.vietorisUpper U` along coercion `NonemptyCompacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisUpper (U : Set X) :
    (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisUpper U = vietorisUpper U := rfl

/-- Preimage of `Compacts.vietorisUpper U` along `NonemptyCompacts.toCompacts`. -/
@[simp, grind =] lemma preimage_toCompacts_vietorisUpper (U : Set X) :
    toCompacts ⁻¹' Compacts.vietorisUpper U = vietorisUpper U := rfl

/-- Lower Vietoris set $U^-$ in `NonemptyCompacts X` of nonempty compact subsets $K$ meeting $U$. -/
def vietorisLower (U : Set X) : Set (NonemptyCompacts X) := SetLike.coe ⁻¹' Set.vietorisLower U

/-- Definitional unfolding of `NonemptyCompacts.vietorisLower`. -/
lemma vietorisLower_def (U : Set X) :
    vietorisLower U = (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisLower U := rfl

/-- Membership characterization for `NonemptyCompacts.vietorisLower`. -/
@[simp, grind =] lemma mem_vietorisLower_iff {U : Set X} {K : NonemptyCompacts X} :
    K ∈ vietorisLower U ↔ ((K : Set X) ∩ U).Nonempty := Iff.rfl

/-- Preimage of `Set.vietorisLower U` along coercion `NonemptyCompacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisLower (U : Set X) :
    (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisLower U = vietorisLower U := rfl

/-- Preimage of `Compacts.vietorisLower U` along `NonemptyCompacts.toCompacts`. -/
@[simp, grind =] lemma preimage_toCompacts_vietorisLower (U : Set X) :
    toCompacts ⁻¹' Compacts.vietorisLower U = vietorisLower U := rfl

/-- Basic Vietoris set in `NonemptyCompacts X` of nonempty compact subsets $K \subseteq \bigcup U_j$
meeting every $U_j$. -/
def vietorisBasic (U : Fin k → Set X) : Set (NonemptyCompacts X) :=
  SetLike.coe ⁻¹' Set.vietorisBasic U

/-- Definitional unfolding of `NonemptyCompacts.vietorisBasic`. -/
lemma vietorisBasic_def (U : Fin k → Set X) :
    vietorisBasic U = (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisBasic U := rfl

/-- Membership characterization for `NonemptyCompacts.vietorisBasic`. -/
@[simp, grind =] lemma mem_vietorisBasic_iff {U : Fin k → Set X} {K : NonemptyCompacts X} :
    K ∈ vietorisBasic U ↔ (K : Set X) ⊆ (⋃ j, U j) ∧ ∀ j, ((K : Set X) ∩ U j).Nonempty := by
  simp [vietorisBasic]

/-- Preimage of `Set.vietorisBasic U` along coercion `NonemptyCompacts X → Set X`. -/
@[simp, grind =] lemma preimage_coe_vietorisBasic (U : Fin k → Set X) :
    (SetLike.coe : NonemptyCompacts X → Set X) ⁻¹' Set.vietorisBasic U = vietorisBasic U := rfl

/-- Preimage of `Compacts.vietorisBasicOpen (⋃ j, U j) U` along `NonemptyCompacts.toCompacts`. -/
@[simp, grind =] lemma preimage_toCompacts_vietorisBasicOpen (U : Fin k → Set X) :
    toCompacts ⁻¹' Compacts.vietorisBasicOpen (⋃ j, U j) U = vietorisBasic U := by ext K; simp

/-- On `NonemptyCompacts X`, `vietorisUpper U` equals `vietorisBasic ![U]`. -/
lemma vietorisUpper_eq_vietorisBasic (U : Set X) : vietorisUpper U = vietorisBasic ![U] := by
  ext K; simp only [mem_vietorisUpper_iff, mem_vietorisBasic_iff, Fin.forall_fin_one,
    Matrix.cons_val_zero]
  exact ⟨fun h ↦ ⟨fun _ hx ↦ mem_iUnion.mpr ⟨0, h hx⟩, K.nonempty.mono (subset_inter Subset.rfl h)⟩,
    fun h ↦ h.1.trans (iUnion_subset <| Fin.forall_fin_one.mpr Subset.rfl)⟩

/-- On `NonemptyCompacts X`, `vietorisLower U` equals `vietorisBasic ![Set.univ, U]`. -/
lemma vietorisLower_eq_vietorisBasic (U : Set X) :
    vietorisLower U = vietorisBasic ![Set.univ, U] := by
  ext K; simp only [mem_vietorisLower_iff, mem_vietorisBasic_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inter_univ]
  exact ⟨fun h ↦ ⟨fun _ _ ↦ mem_iUnion.mpr ⟨0, trivial⟩, K.nonempty, h⟩, fun h ↦ h.2.2⟩

/-- Pulling back `Compacts.vietorisBasicOpen U₀ U` along `toCompacts` gives `vietorisBasic` of
`Fin.cons U₀ (fun i ↦ U₀ ∩ U i)`. -/
lemma preimage_toCompacts_vietorisBasicOpen_eq_cons {m : ℕ} (U₀ : Set X) (U : Fin m → Set X) :
    toCompacts ⁻¹' Compacts.vietorisBasicOpen U₀ U =
      vietorisBasic (Fin.cons U₀ (fun i ↦ U₀ ∩ U i)) := by
  ext K; simp only [mem_preimage, Compacts.mem_vietorisBasicOpen_iff, coe_toCompacts,
    mem_vietorisBasic_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  refine ⟨fun ⟨hU₀, hU⟩ ↦ ⟨fun _ hx ↦ mem_iUnion.mpr ⟨0, hU₀ hx⟩,
      K.nonempty.mono (subset_inter Subset.rfl hU₀), fun i ↦ (hU i).mono
        (subset_inter inter_subset_left (subset_inter (inter_subset_left.trans hU₀)
          inter_subset_right))⟩, ?_⟩
  rintro ⟨hsub, -, hU⟩
  exact ⟨hsub.trans (iUnion_subset <|
      Fin.forall_fin_succ.mpr ⟨Subset.rfl, fun _ ↦ inter_subset_left⟩),
    fun i ↦ (hU i).mono (inter_subset_inter_right _ inter_subset_right)⟩

/-- Binary intersection of `NonemptyCompacts.vietorisBasic` families via common union restriction
and `Fin.append`. -/
lemma vietorisBasic_inter {m n : ℕ} (U : Fin m → Set X) (V : Fin n → Set X) :
    vietorisBasic U ∩ vietorisBasic V =
      vietorisBasic (Fin.append (fun i ↦ ((⋃ a, U a) ∩ (⋃ b, V b)) ∩ U i)
        (fun j ↦ ((⋃ a, U a) ∩ (⋃ b, V b)) ∩ V j)) := by
  ext K; simp only [mem_inter_iff, mem_vietorisBasic_iff, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right]
  constructor
  · rintro ⟨⟨hU_sub, hU_hit⟩, ⟨hV_sub, hV_hit⟩⟩
    have hW : (K : Set X) ⊆ (⋃ a, U a) ∩ (⋃ b, V b) := subset_inter hU_sub hV_sub
    refine ⟨fun x hx ↦ ?_,
      fun i ↦ (hU_hit i).mono (subset_inter inter_subset_left
        (subset_inter (inter_subset_left.trans hW) inter_subset_right)),
      fun j ↦ (hV_hit j).mono (subset_inter inter_subset_left
        (subset_inter (inter_subset_left.trans hW) inter_subset_right))⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hU_sub hx)
    exact mem_iUnion.mpr ⟨Fin.castAdd n a, by simp [Fin.append_left, hW hx, ha]⟩
  · rintro ⟨hsub, hU_hit, hV_hit⟩
    have hW : (K : Set X) ⊆ (⋃ a, U a) ∩ (⋃ b, V b) := hsub.trans <| iUnion_subset <|
      Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])
    exact ⟨⟨hW.trans inter_subset_left,
        fun i ↦ (hU_hit i).mono (inter_subset_inter_right _ inter_subset_right)⟩,
      ⟨hW.trans inter_subset_right,
        fun j ↦ (hV_hit j).mono (inter_subset_inter_right _ inter_subset_right)⟩⟩

/-- Complementation duality on `NonemptyCompacts X`: `(vietorisUpper U)ᶜ = vietorisLower Uᶜ`. -/
@[simp, grind =] lemma compl_vietorisUpper (U : Set X) : (vietorisUpper U)ᶜ = vietorisLower Uᶜ := by
  rw [vietorisUpper_def, ← preimage_compl, Set.compl_vietorisUpper, preimage_coe_vietorisLower]

/-- Complementation duality on `NonemptyCompacts X`: `(vietorisLower U)ᶜ = vietorisUpper Uᶜ`. -/
@[simp, grind =] lemma compl_vietorisLower (U : Set X) : (vietorisLower U)ᶜ = vietorisUpper Uᶜ := by
  rw [vietorisLower_def, ← preimage_compl, Set.compl_vietorisLower, preimage_coe_vietorisUpper]

/-- Monotonicity of `NonemptyCompacts.vietorisUpper` under subset inclusion. -/
lemma vietorisUpper_mono {U V : Set X} (hUV : U ⊆ V) : vietorisUpper U ⊆ vietorisUpper V :=
  preimage_mono (Set.vietorisUpper_mono hUV)

/-- Monotonicity of `NonemptyCompacts.vietorisLower` under subset inclusion. -/
lemma vietorisLower_mono {U V : Set X} (hUV : U ⊆ V) : vietorisLower U ⊆ vietorisLower V :=
  preimage_mono (Set.vietorisLower_mono hUV)

/-- If $U$ is open in $X$, then `NonemptyCompacts.vietorisUpper U` is open. -/
lemma isOpen_vietorisUpper {U : Set X} (hU : IsOpen U) : IsOpen (vietorisUpper U) :=
  isOpen_subsets_of_isOpen hU

/-- If $F$ is closed in $X$, then `NonemptyCompacts.vietorisUpper F` is closed. -/
lemma isClosed_vietorisUpper {F : Set X} (hF : IsClosed F) : IsClosed (vietorisUpper F) :=
  isClosed_subsets_of_isClosed hF

/-- If $U$ is open in $X$, then `NonemptyCompacts.vietorisLower U` is open. -/
lemma isOpen_vietorisLower {U : Set X} (hU : IsOpen U) : IsOpen (vietorisLower U) :=
  isOpen_inter_nonempty_of_isOpen hU

/-- If $F$ is closed in $X$, then `NonemptyCompacts.vietorisLower F` is closed. -/
lemma isClosed_vietorisLower {F : Set X} (hF : IsClosed F) : IsClosed (vietorisLower F) :=
  isClosed_inter_nonempty_of_isClosed hF

/-- `NonemptyCompacts.vietorisBasic U` is open whenever each $U_i$ is open in $X$. -/
lemma isOpen_vietorisBasic {U : Fin k → Set X} (hU : ∀ i, IsOpen (U i)) :
    IsOpen (vietorisBasic U) := by
  rw [← preimage_toCompacts_vietorisBasicOpen]
  exact (Compacts.isOpen_vietorisBasicOpen (isOpen_iUnion hU) hU).preimage continuous_toCompacts

variable (X) in
/-- The `Fin`-indexed (`1 ≤ k`) basic Vietoris basis on `NonemptyCompacts X` of sets
`vietorisBasic U` with $1 \le k$ and each $U_i$ open in $X$. -/
def vietorisBasicBasis : Set (Set (NonemptyCompacts X)) :=
  {B | ∃ (k : ℕ) (_ : 1 ≤ k) (U : Fin k → Set X), (∀ i, IsOpen (U i)) ∧ B = vietorisBasic U}

variable (X) in
/-- Definitional unfolding of `NonemptyCompacts.vietorisBasicBasis`. -/
lemma vietorisBasicBasis_def :
    vietorisBasicBasis X = {B | ∃ (k : ℕ) (_ : 1 ≤ k) (U : Fin k → Set X),
      (∀ i, IsOpen (U i)) ∧ B = vietorisBasic U} := rfl

/-- Membership characterization for `NonemptyCompacts.vietorisBasicBasis`. -/
@[grind =] lemma mem_vietorisBasicBasis_iff {B : Set (NonemptyCompacts X)} :
    B ∈ vietorisBasicBasis X ↔ ∃ (k : ℕ) (_ : 1 ≤ k) (U : Fin k → Set X),
      (∀ i, IsOpen (U i)) ∧ B = vietorisBasic U := Iff.rfl

/-- `NonemptyCompacts.vietorisBasicBasis X` is a topological basis for the Vietoris topology on
`NonemptyCompacts X`. -/
theorem isTopologicalBasis_vietorisBasicBasis :
    IsTopologicalBasis (vietorisBasicBasis X) := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨_, -, _, hU, rfl⟩; exact isOpen_vietorisBasic hU) fun K W hKW hW ↦ ?_
  obtain ⟨B, ⟨u, ⟨hu_fin, hu_ne, hu_open⟩, rfl⟩, hKB, hBW⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_subset_of_mem_open hKW hW
  obtain ⟨k, f, -, rfl⟩ := hu_fin.fin_param
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hu_ne)
  refine ⟨vietorisBasic f, ⟨k, hk, f, fun i ↦ hu_open (f i) (mem_range_self i), rfl⟩, ?_,
    fun L hL ↦ ?_⟩
  · exact mem_vietorisBasic_iff.mpr
      ⟨by simpa [sUnion_range] using hKB.1, fun i ↦ hKB.2 (f i) (mem_range_self i)⟩
  · rw [mem_vietorisBasic_iff] at hL
    exact hBW ⟨by simpa [sUnion_range] using hL.1, fun _ ⟨i, hfi⟩ ↦ hfi ▸ hL.2 i⟩

/-- Preimage of `NonemptyCompacts.vietorisUpper U` along the singleton embedding. -/
@[simp, grind =] lemma preimage_singleton_vietorisUpper (U : Set X) :
    ({·} : X → NonemptyCompacts X) ⁻¹' vietorisUpper U = U := by ext x; simp

/-- Preimage of `NonemptyCompacts.vietorisLower U` along the singleton embedding. -/
@[simp, grind =] lemma preimage_singleton_vietorisLower (U : Set X) :
    ({·} : X → NonemptyCompacts X) ⁻¹' vietorisLower U = U := by ext x; simp

end VietorisBasis
end NonemptyCompacts

/-! ### Part 4: Functorial Homeomorphisms, Pushforward Density, and Hausdorff Characterizations -/

namespace Compacts
section FunctorialAndIncidence
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- Canonical homeomorphism `Compacts X ≃ₜ Compacts Y` induced by $e : X \simeq_t Y$. -/
def mapHomeomorph (e : X ≃ₜ Y) : Compacts X ≃ₜ Compacts Y where
  toEquiv := Compacts.equiv e
  continuous_toFun := e.continuous.compacts_map
  continuous_invFun := e.symm.continuous.compacts_map

/-- Definitional unfolding of the forward map of `Compacts.mapHomeomorph`. -/
lemma mapHomeomorph_def (e : X ≃ₜ Y) :
    (mapHomeomorph e : Compacts X → Compacts Y) = Compacts.map e e.continuous := rfl

/-- Evaluating `Compacts.mapHomeomorph e` equals `Compacts.map e e.continuous`. -/
@[simp, grind =] lemma mapHomeomorph_apply (e : X ≃ₜ Y) (K : Compacts X) :
    mapHomeomorph e K = Compacts.map e e.continuous K := rfl

/-- Evaluating `(Compacts.mapHomeomorph e).symm` equals `Compacts.map e.symm e.symm.continuous`. -/
@[simp, grind =] lemma mapHomeomorph_symm_apply (e : X ≃ₜ Y) (L : Compacts Y) :
    (mapHomeomorph e).symm L = Compacts.map e.symm e.symm.continuous L := rfl

/-- `Compacts.mapHomeomorph` preserves the identity homeomorphism. -/
@[simp, grind =] lemma mapHomeomorph_refl :
    mapHomeomorph (Homeomorph.refl X) = Homeomorph.refl (Compacts X) := by ext K : 1; exact map_id K

/-- `Compacts.mapHomeomorph` commutes with taking inverses. -/
@[simp, grind =] lemma mapHomeomorph_symm (e : X ≃ₜ Y) :
    mapHomeomorph e.symm = (mapHomeomorph e).symm := rfl

/-- `Compacts.mapHomeomorph` is functorial with respect to composition. -/
@[simp, grind =] lemma mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (e₁.trans e₂) = (mapHomeomorph e₁).trans (mapHomeomorph e₂) := by
  ext K : 1; exact map_comp e₂ e₁ e₂.continuous e₁.continuous K

/-- The underlying equivalence of `Compacts.mapHomeomorph e` is `Compacts.equiv e`. -/
@[simp, grind =] lemma toEquiv_mapHomeomorph (e : X ≃ₜ Y) :
    (mapHomeomorph e).toEquiv = Compacts.equiv e := rfl

/-- Preimage of `Compacts.vietorisUpper V` along `Compacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisUpper (f : X → Y) (hf : Continuous f) (V : Set Y) :
    Compacts.map f hf ⁻¹' vietorisUpper V = vietorisUpper (f ⁻¹' V) := by
  ext K; simp [image_subset_iff]

/-- Preimage of `Compacts.vietorisLower V` along `Compacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisLower (f : X → Y) (hf : Continuous f) (V : Set Y) :
    Compacts.map f hf ⁻¹' vietorisLower V = vietorisLower (f ⁻¹' V) := by ext K; simp [Set.Nonempty]

/-- Preimage of `Compacts.vietorisBasicOpen V₀ V` along `Compacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisBasicOpen (f : X → Y) (hf : Continuous f)
    (V₀ : Set Y) (V : Fin n → Set Y) :
    Compacts.map f hf ⁻¹' vietorisBasicOpen V₀ V =
      vietorisBasicOpen (f ⁻¹' V₀) (fun i ↦ f ⁻¹' V i) := by
  ext K; simp [image_subset_iff, Set.Nonempty]

/-- For a topology-inducing map $f : X \to Y$, `Set.range (Compacts.map f hf.continuous)` equals
`vietorisUpper (Set.range f)`. -/
theorem range_map_eq_vietorisUpper {f : X → Y} (hf : Topology.IsInducing f) :
    Set.range (Compacts.map f hf.continuous) = vietorisUpper (Set.range f) := Compacts.range_map hf

/-- For any continuous map $f : X \to Y$, `Compacts.map f hf` has dense range in `Compacts Y` if
and only if $f$ has dense range in $Y$. -/
theorem denseRange_map_iff {f : X → Y} (hf : Continuous f) :
    DenseRange (Compacts.map f hf) ↔ DenseRange f := by
  constructor
  · intro hd; rw [DenseRange, dense_iff_inter_open]; intro U hU ⟨y, hyU⟩
    obtain ⟨_, ⟨-, hL_hit⟩, ⟨_, rfl⟩⟩ := hd.inter_open_nonempty _
      ((isOpen_vietorisUpper hU).inter (isOpen_vietorisLower hU)) ⟨{y}, by simp [hyU]⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hzU⟩ := hL_hit
    exact ⟨f x, hzU, mem_range_self x⟩
  · intro hd; rw [DenseRange, (isTopologicalBasis_vietorisSplitBasis (X := Y)).dense_iff]
    rintro B ⟨k, U₀, U, hU₀, hU, rfl⟩ ⟨L, hLB⟩
    rw [mem_vietorisBasicOpen_iff] at hLB
    have h_ex : ∀ i : Fin k, ∃ x : X, f x ∈ U₀ ∧ f x ∈ U i := fun i ↦ by
      obtain ⟨y, hyL, hyUi⟩ := hLB.2 i
      obtain ⟨_, ⟨hzU₀, hzUi⟩, ⟨x, rfl⟩⟩ :=
        hd.inter_open_nonempty (U₀ ∩ U i) (hU₀.inter (hU i)) ⟨y, hLB.1 hyL, hyUi⟩
      exact ⟨x, hzU₀, hzUi⟩
    choose x hxU₀ hxU using h_ex
    let K : Compacts X := ⟨Set.range x, (finite_range x).isCompact⟩
    refine ⟨Compacts.map f hf K, mem_vietorisBasicOpen_iff.mpr ⟨?_, ?_⟩, ⟨K, rfl⟩⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hxU₀ i
    · exact fun i ↦ ⟨f (x i), ⟨x i, mem_range_self i, rfl⟩, hxU i⟩

variable (X) in
/-- Incidence set $\{(K, x) \in \mathcal{K}(X) \times X \mid x \in K\}$ on `Compacts X × X`. -/
def incidenceSet : Set (Compacts X × X) := {p | p.2 ∈ p.1}

variable (X) in
/-- Definitional unfolding of `Compacts.incidenceSet`. -/
lemma incidenceSet_def : incidenceSet X = {p : Compacts X × X | p.2 ∈ p.1} := rfl

/-- Membership characterization for `Compacts.incidenceSet`. -/
@[simp, grind =] lemma mem_incidenceSet_iff {p : Compacts X × X} :
    p ∈ incidenceSet X ↔ p.2 ∈ p.1 := Iff.rfl

/-- In any Hausdorff space $X$, `Compacts.incidenceSet X` is closed in `Compacts X × X`. -/
theorem isClosed_incidenceSet [T2Space X] : IsClosed (incidenceSet X) := by
  have h_eq : incidenceSet X =
      (fun p : Compacts X × X ↦ (p.1, ({p.2} : Compacts X))) ⁻¹'
        {q : Compacts X × Compacts X | Disjoint (q.1 : Set X) q.2}ᶜ := by ext ⟨K, x⟩; simp
  exact h_eq ▸ isOpen_setOfPred_disjoint_coe.isClosed_compl.preimage
    (continuous_fst.prodMk (continuous_singleton.comp continuous_snd))

/-- In any Hausdorff space $X$, $\{(x, K) \mid x \in K\}$ is closed in `X × Compacts X`. -/
theorem isClosed_incidenceSet_swap [T2Space X] : IsClosed {p : X × Compacts X | p.1 ∈ p.2} :=
  isClosed_incidenceSet.preimage continuous_swap

/-- `Compacts.incidenceSet X` is closed in `Compacts X × X` iff $X$ is Hausdorff (`T2Space X`). -/
theorem isClosed_incidenceSet_iff : IsClosed (incidenceSet X) ↔ T2Space X := by
  refine ⟨fun hI ↦ ?_, fun _ ↦ isClosed_incidenceSet⟩
  rw [t2_iff_isClosed_diagonal]
  have h_diag : diagonal X = (fun p : X × X ↦ (({p.1} : Compacts X), p.2)) ⁻¹' incidenceSet X := by
    ext ⟨x, y⟩; simp [eq_comm]
  exact h_diag ▸ hI.preimage ((continuous_singleton.comp continuous_fst).prodMk continuous_snd)

/-- Transposed incidence set $\{(x, K) \mid x \in K\}$ is closed in `X × Compacts X` iff $X$ is
Hausdorff (`T2Space X`). -/
theorem isClosed_incidenceSet_swap_iff : IsClosed {p : X × Compacts X | p.1 ∈ p.2} ↔ T2Space X :=
  ⟨fun h ↦ isClosed_incidenceSet_iff.mp (h.preimage continuous_swap),
    fun _ ↦ isClosed_incidenceSet_swap⟩

/-- `Set.range ({·} : X → Compacts X)` is closed in `Compacts X` iff $X$ is Hausdorff. -/
theorem isClosed_range_singleton_iff :
    IsClosed (Set.range ({·} : X → Compacts X)) ↔ T2Space X := by
  refine ⟨fun hR ↦ ?_, fun _ ↦ Compacts.isClosedEmbedding_singleton.isClosed_range⟩
  rw [t2_iff_isClosed_diagonal]
  have h_diag : diagonal X =
      (fun p : X × X ↦ ({p.1} : Compacts X) ⊔ {p.2}) ⁻¹' Set.range ({·} : X → Compacts X) := by
    ext ⟨x, y⟩; simp only [mem_diagonal_iff, mem_preimage, mem_range]
    refine ⟨fun h ↦ ⟨x, h ▸ by ext z; simp⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    have hx : x ∈ ({z} : Compacts X) := hz ▸ (Or.inl rfl : x ∈ ({x} : Set X) ∪ {y})
    have hy : y ∈ ({z} : Compacts X) := hz ▸ (Or.inr rfl : y ∈ ({x} : Set X) ∪ {y})
    exact (mem_singleton x z |>.mp hx).trans (mem_singleton y z |>.mp hy).symm
  exact h_diag ▸ hR.preimage
    ((continuous_singleton.comp continuous_fst).sup (continuous_singleton.comp continuous_snd))

/-- `{·} : X → Compacts X` is a closed embedding iff $X$ is Hausdorff (`T2Space X`). -/
theorem isClosedEmbedding_singleton_iff :
    Topology.IsClosedEmbedding ({·} : X → Compacts X) ↔ T2Space X := by
  rw [← isClosed_range_singleton_iff]
  exact ⟨fun h ↦ h.isClosed_range, fun h ↦ ⟨isEmbedding_singleton, h⟩⟩

end FunctorialAndIncidence
end Compacts

namespace NonemptyCompacts
section FunctorialAndIncidence
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ}

/-- Direct-image equivalence `NonemptyCompacts X ≃ NonemptyCompacts Y` from $e : X \simeq_t Y$. -/
protected def equiv (e : X ≃ₜ Y) : NonemptyCompacts X ≃ NonemptyCompacts Y where
  toFun := NonemptyCompacts.map e e.continuous
  invFun := NonemptyCompacts.map e.symm e.symm.continuous
  left_inv K := by ext1; simp only [coe_map, ← image_comp, e.symm_comp_self, image_id]
  right_inv L := by ext1; simp only [coe_map, ← image_comp, e.self_comp_symm, image_id]

/-- Definitional unfolding of the forward map of `NonemptyCompacts.equiv`. -/
lemma equiv_def (e : X ≃ₜ Y) :
    (NonemptyCompacts.equiv e : NonemptyCompacts X → NonemptyCompacts Y) =
      NonemptyCompacts.map e e.continuous := rfl

/-- Evaluating `NonemptyCompacts.equiv e` equals `NonemptyCompacts.map e e.continuous`. -/
@[simp, grind =] lemma equiv_apply (e : X ≃ₜ Y) (K : NonemptyCompacts X) :
    NonemptyCompacts.equiv e K = NonemptyCompacts.map e e.continuous K := rfl

/-- Evaluating `(NonemptyCompacts.equiv e).symm` equals `NonemptyCompacts.map e.symm`. -/
@[simp, grind =] lemma equiv_symm_apply (e : X ≃ₜ Y) (L : NonemptyCompacts Y) :
    (NonemptyCompacts.equiv e).symm L = NonemptyCompacts.map e.symm e.symm.continuous L := rfl

/-- `NonemptyCompacts.equiv` preserves the identity homeomorphism. -/
@[simp, grind =] lemma equiv_refl :
    NonemptyCompacts.equiv (Homeomorph.refl X) = Equiv.refl (NonemptyCompacts X) :=
  Equiv.ext map_id

/-- `NonemptyCompacts.equiv` commutes with taking inverses. -/
@[simp, grind =] lemma equiv_symm (e : X ≃ₜ Y) :
    NonemptyCompacts.equiv e.symm = (NonemptyCompacts.equiv e).symm := rfl

/-- `NonemptyCompacts.equiv` is functorial with respect to composition. -/
@[simp, grind =] lemma equiv_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    NonemptyCompacts.equiv (e₁.trans e₂) =
      (NonemptyCompacts.equiv e₁).trans (NonemptyCompacts.equiv e₂) :=
  Equiv.ext <| map_comp e₂ e₁ e₂.continuous e₁.continuous

/-- Homeomorphism `NonemptyCompacts X ≃ₜ NonemptyCompacts Y` induced by $e : X \simeq_t Y$. -/
def mapHomeomorph (e : X ≃ₜ Y) : NonemptyCompacts X ≃ₜ NonemptyCompacts Y where
  toEquiv := NonemptyCompacts.equiv e
  continuous_toFun := e.continuous.nonemptyCompacts_map
  continuous_invFun := e.symm.continuous.nonemptyCompacts_map

/-- Definitional unfolding of the forward map of `NonemptyCompacts.mapHomeomorph`. -/
lemma mapHomeomorph_def (e : X ≃ₜ Y) :
    (mapHomeomorph e : NonemptyCompacts X → NonemptyCompacts Y) =
      NonemptyCompacts.map e e.continuous := rfl

/-- Evaluating `NonemptyCompacts.mapHomeomorph e` equals `NonemptyCompacts.map e e.continuous`. -/
@[simp, grind =] lemma mapHomeomorph_apply (e : X ≃ₜ Y) (K : NonemptyCompacts X) :
    mapHomeomorph e K = NonemptyCompacts.map e e.continuous K := rfl

/-- Evaluating `(NonemptyCompacts.mapHomeomorph e).symm` equals `NonemptyCompacts.map e.symm`. -/
@[simp, grind =] lemma mapHomeomorph_symm_apply (e : X ≃ₜ Y) (L : NonemptyCompacts Y) :
    (mapHomeomorph e).symm L = NonemptyCompacts.map e.symm e.symm.continuous L := rfl

/-- `NonemptyCompacts.mapHomeomorph` preserves the identity homeomorphism. -/
@[simp, grind =] lemma mapHomeomorph_refl :
    mapHomeomorph (Homeomorph.refl X) = Homeomorph.refl (NonemptyCompacts X) := by
  ext K : 1; exact map_id K

/-- `NonemptyCompacts.mapHomeomorph` commutes with taking inverses. -/
@[simp, grind =] lemma mapHomeomorph_symm (e : X ≃ₜ Y) :
    mapHomeomorph e.symm = (mapHomeomorph e).symm := rfl

/-- `NonemptyCompacts.mapHomeomorph` is functorial with respect to composition. -/
@[simp, grind =] lemma mapHomeomorph_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    mapHomeomorph (e₁.trans e₂) = (mapHomeomorph e₁).trans (mapHomeomorph e₂) := by
  ext K : 1; exact map_comp e₂ e₁ e₂.continuous e₁.continuous K

/-- The underlying equivalence of `NonemptyCompacts.mapHomeomorph e` is
`NonemptyCompacts.equiv e`. -/
@[simp, grind =] lemma toEquiv_mapHomeomorph (e : X ≃ₜ Y) :
    (mapHomeomorph e).toEquiv = NonemptyCompacts.equiv e := rfl

/-- Preimage of `NonemptyCompacts.vietorisUpper V` along `NonemptyCompacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisUpper (f : X → Y) (hf : Continuous f) (V : Set Y) :
    NonemptyCompacts.map f hf ⁻¹' vietorisUpper V = vietorisUpper (f ⁻¹' V) := by
  ext K; simp [image_subset_iff]

/-- Preimage of `NonemptyCompacts.vietorisLower V` along `NonemptyCompacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisLower (f : X → Y) (hf : Continuous f) (V : Set Y) :
    NonemptyCompacts.map f hf ⁻¹' vietorisLower V = vietorisLower (f ⁻¹' V) := by
  ext K; simp [Set.Nonempty]

/-- Preimage of `NonemptyCompacts.vietorisBasic V` along `NonemptyCompacts.map f hf`. -/
@[simp, grind =] lemma preimage_map_vietorisBasic (f : X → Y) (hf : Continuous f)
    (V : Fin k → Set Y) :
    NonemptyCompacts.map f hf ⁻¹' vietorisBasic V = vietorisBasic (fun j ↦ f ⁻¹' V j) := by
  ext K; simp [image_subset_iff, preimage_iUnion, Set.Nonempty]

/-- For a topology-inducing map $f : X \to Y$, `Set.range (NonemptyCompacts.map f hf.continuous)`
equals `vietorisUpper (Set.range f)`. -/
theorem range_map_eq_vietorisUpper {f : X → Y} (hf : Topology.IsInducing f) :
    Set.range (NonemptyCompacts.map f hf.continuous) = vietorisUpper (Set.range f) :=
  NonemptyCompacts.range_map hf

/-- For any continuous map $f : X \to Y$, `NonemptyCompacts.map f hf` has dense range in
`NonemptyCompacts Y` if and only if $f$ has dense range in $Y$. -/
theorem denseRange_map_iff {f : X → Y} (hf : Continuous f) :
    DenseRange (NonemptyCompacts.map f hf) ↔ DenseRange f := by
  constructor
  · intro hd; rw [DenseRange, dense_iff_inter_open]; intro U hU ⟨y, hyU⟩
    obtain ⟨_, ⟨-, hL_hit⟩, ⟨_, rfl⟩⟩ := hd.inter_open_nonempty _
      ((isOpen_vietorisUpper hU).inter (isOpen_vietorisLower hU)) ⟨{y}, by simp [hyU]⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hzU⟩ := hL_hit
    exact ⟨f x, hzU, mem_range_self x⟩
  · intro hd
    have hdC : DenseRange (Compacts.map f hf) := (Compacts.denseRange_map_iff hf).mpr hd
    rw [DenseRange, dense_iff_inter_open]; intro W hW ⟨L, hLW⟩
    obtain ⟨M, ⟨L', hL'W, hL'M⟩, ⟨K, rfl⟩⟩ := hdC.inter_open_nonempty (toCompacts '' W)
      (isOpenEmbedding_toCompacts.isOpenMap W hW) ⟨L.toCompacts, mem_image_of_mem _ hLW⟩
    have hK_ne : (K : Set X).Nonempty := by
      have himg_ne : (f '' (K : Set X)).Nonempty := by
        change (Compacts.map f hf K : Set Y).Nonempty; rw [← hL'M]; exact L'.nonempty
      exact himg_ne.of_image
    exact ⟨L', hL'W, ⟨⟨K, hK_ne⟩, toCompacts_injective (by simpa using hL'M.symm)⟩⟩

variable (X) in
/-- Incidence set $\{(K, x) \mid x \in K\}$ on `NonemptyCompacts X × X`. -/
def incidenceSet : Set (NonemptyCompacts X × X) := {p | p.2 ∈ p.1}

variable (X) in
/-- Definitional unfolding of `NonemptyCompacts.incidenceSet`. -/
lemma incidenceSet_def : incidenceSet X = {p : NonemptyCompacts X × X | p.2 ∈ p.1} := rfl

/-- Membership characterization for `NonemptyCompacts.incidenceSet`. -/
@[simp, grind =] lemma mem_incidenceSet_iff {p : NonemptyCompacts X × X} :
    p ∈ incidenceSet X ↔ p.2 ∈ p.1 := Iff.rfl

/-- In any Hausdorff space $X$, `NonemptyCompacts.incidenceSet X` is closed. -/
theorem isClosed_incidenceSet [T2Space X] : IsClosed (incidenceSet X) :=
  Compacts.isClosed_incidenceSet.preimage (continuous_toCompacts.prodMap continuous_id)

/-- In any Hausdorff space $X$, $\{(x, K) \mid x \in K\}$ is closed in `X × NonemptyCompacts X`. -/
theorem isClosed_incidenceSet_swap [T2Space X] :
    IsClosed {p : X × NonemptyCompacts X | p.1 ∈ p.2} :=
  isClosed_incidenceSet.preimage continuous_swap

/-- `NonemptyCompacts.incidenceSet X` is closed iff $X$ is Hausdorff (`T2Space X`). -/
theorem isClosed_incidenceSet_iff : IsClosed (incidenceSet X) ↔ T2Space X := by
  refine ⟨fun hI ↦ ?_, fun _ ↦ isClosed_incidenceSet⟩
  rw [t2_iff_isClosed_diagonal]
  have h_diag : diagonal X =
      (fun p : X × X ↦ (({p.1} : NonemptyCompacts X), p.2)) ⁻¹' incidenceSet X := by
    ext ⟨x, y⟩; simp [eq_comm]
  exact h_diag ▸ hI.preimage ((continuous_singleton.comp continuous_fst).prodMk continuous_snd)

/-- Transposed incidence set $\{(x, K) \mid x \in K\}$ is closed in `X × NonemptyCompacts X` iff
$X$ is Hausdorff (`T2Space X`). -/
theorem isClosed_incidenceSet_swap_iff :
    IsClosed {p : X × NonemptyCompacts X | p.1 ∈ p.2} ↔ T2Space X :=
  ⟨fun h ↦ isClosed_incidenceSet_iff.mp (h.preimage continuous_swap),
    fun _ ↦ isClosed_incidenceSet_swap⟩

/-- `Set.range ({·} : X → NonemptyCompacts X)` is closed iff $X$ is Hausdorff (`T2Space X`). -/
theorem isClosed_range_singleton_iff :
    IsClosed (Set.range ({·} : X → NonemptyCompacts X)) ↔ T2Space X := by
  rw [← Compacts.isClosed_range_singleton_iff]
  have h_img : toCompacts '' Set.range ({·} : X → NonemptyCompacts X) =
      Set.range ({·} : X → Compacts X) := by ext K; simp
  exact h_img ▸ isClosedEmbedding_toCompacts.isClosed_iff_image_isClosed

/-- `{·} : X → NonemptyCompacts X` is a closed embedding iff $X$ is Hausdorff (`T2Space X`). -/
theorem isClosedEmbedding_singleton_iff :
    Topology.IsClosedEmbedding ({·} : X → NonemptyCompacts X) ↔ T2Space X := by
  rw [← isClosed_range_singleton_iff]
  exact ⟨fun h ↦ h.isClosed_range, fun h ↦ ⟨isEmbedding_singleton, h⟩⟩

end FunctorialAndIncidence
end NonemptyCompacts

/-- Five-way Hausdorff equivalence for Vietoris compact hyperspaces: $X$ is $T_2$ iff either
singleton map has closed range iff either incidence relation is closed. -/
theorem Compacts.tfae_t2Space {X : Type*} [TopologicalSpace X] :
    List.TFAE [T2Space X, IsClosed (Set.range ({·} : X → Compacts X)),
      IsClosed (Set.range ({·} : X → NonemptyCompacts X)),
      IsClosed (Compacts.incidenceSet X), IsClosed (NonemptyCompacts.incidenceSet X)] := by
  rw [Compacts.isClosed_range_singleton_iff, NonemptyCompacts.isClosed_range_singleton_iff,
    Compacts.isClosed_incidenceSet_iff, NonemptyCompacts.isClosed_incidenceSet_iff]
  rintro _ h₁ _ h₂; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h₁ h₂
  rw [h₁, h₂]

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section VietorisWitnesses

/-- Positive non-vacuity witness on $\mathbb{Q}$: $\{0, 1\} \in$ `Set.vietorisBasic` of
$(\{0\}, \{1\})$. -/
theorem exists_nontrivial_mem_setVietorisBasic :
    ∃ (X : Type) (_ : Nontrivial X) (U : Fin 2 → Set X) (A : Set X),
      A ∈ Set.vietorisBasic U := by
  refine ⟨ℚ, inferInstance, ![{(0 : ℚ)}, {(1 : ℚ)}], {(0 : ℚ), 1},
    Set.mem_vietorisBasic_iff.mpr ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩⟩
  · rintro x (rfl | rfl)
    · exact mem_iUnion.mpr ⟨0, rfl⟩
    · exact mem_iUnion.mpr ⟨1, rfl⟩
  · match j with | 0 => exact ⟨0, Or.inl rfl, rfl⟩ | 1 => exact ⟨1, Or.inr rfl, rfl⟩

/-- Negative non-tautology witness on $\mathbb{Q}$: $\{2, 3\} \notin$ `Set.vietorisBasic` of
$(\{0\}, \{1\})$. -/
theorem exists_nontrivial_notMem_setVietorisBasic :
    ∃ (X : Type) (_ : Nontrivial X) (U : Fin 2 → Set X) (B : Set X),
      B ∉ Set.vietorisBasic U := by
  refine ⟨ℚ, inferInstance, ![{(0 : ℚ)}, {(1 : ℚ)}], {(2 : ℚ), 3}, fun hB ↦ ?_⟩
  obtain ⟨_, hxB, hxU⟩ := (Set.mem_vietorisBasic_iff.mp hB).2 0
  rcases hxB with rfl | rfl <;> norm_num at hxU

/-- Positive non-vacuity witness on $\mathbb{Q}$: $\{0, 1\} \in$ `Compacts.vietorisBasicOpen` of
$(-1, 3)$ and $((-1, 1), (0, 2))$. -/
theorem exists_nontrivial_mem_vietorisBasicOpen :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U₀ : Set X)
      (_ : IsOpen U₀) (U : Fin 2 → Set X) (_ : ∀ i, IsOpen (U i)) (K : Compacts X),
      K ∈ Compacts.vietorisBasicOpen U₀ U := by
  refine ⟨ℚ, inferInstance, inferInstance, Set.Ioo (-1) 3, isOpen_Ioo,
    ![Set.Ioo (-1) 1, Set.Ioo 0 2], Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩,
    ({0} : Compacts ℚ) ⊔ {1}, ?_⟩
  rw [Compacts.mem_vietorisBasicOpen_iff, Compacts.coe_sup, Compacts.coe_singleton,
    Compacts.coe_singleton]
  refine ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num, fun ⟨i, hi⟩ ↦ ?_⟩
  match i with | 0 => exact ⟨0, Or.inl rfl, by norm_num⟩ | 1 => exact ⟨1, Or.inr rfl, by norm_num⟩

/-- Negative non-tautology witness on $\mathbb{Q}$: $\{3, 4\} \notin$ `Compacts.vietorisBasicOpen`
of $(-1, 3)$ and $((-1, 1), (0, 2))$. -/
theorem exists_nontrivial_notMem_vietorisBasicOpen :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (U₀ : Set X)
      (_ : IsOpen U₀) (U : Fin 2 → Set X) (_ : ∀ i, IsOpen (U i)) (L : Compacts X),
      L ∉ Compacts.vietorisBasicOpen U₀ U := by
  refine ⟨ℚ, inferInstance, inferInstance, Set.Ioo (-1) 3, isOpen_Ioo,
    ![Set.Ioo (-1) 1, Set.Ioo 0 2], Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩,
    ({3} : Compacts ℚ) ⊔ {4}, fun hL ↦ ?_⟩
  have hsub := (Compacts.mem_vietorisBasicOpen_iff.mp hL).1 (Or.inl (Set.mem_singleton (3 : ℚ)))
  norm_num at hsub

/-- Positive non-vacuity witness on $\mathbb{Q}$: $\mathcal{B}((-1, 3); (-1, 1), (0, 2))$ belongs
to `Compacts.vietorisSplitBasis ℚ`. -/
theorem exists_nontrivial_mem_vietorisSplitBasis :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (B : Set (Compacts X)),
      B ∈ Compacts.vietorisSplitBasis X :=
  ⟨ℚ, inferInstance, inferInstance,
    Compacts.vietorisBasicOpen (Set.Ioo (-1) 3) ![Set.Ioo (-1) 1, Set.Ioo 0 2],
    2, Set.Ioo (-1) 3, ![Set.Ioo (-1) 1, Set.Ioo 0 2], isOpen_Ioo,
    Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩, rfl⟩

/-- Negative non-tautology witness on $\mathbb{Q}$: $\{0\}^+ \notin$ `Compacts.vietorisSplitBasis ℚ`
because $\{0\}$ is not open in $\mathbb{Q}$. -/
theorem exists_nontrivial_notMem_vietorisSplitBasis :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (B : Set (Compacts X)),
      B ∉ Compacts.vietorisSplitBasis X := by
  refine ⟨ℚ, inferInstance, inferInstance, Compacts.vietorisUpper {(0 : ℚ)}, fun hB ↦ ?_⟩
  have hopen : IsOpen ({(0 : ℚ)} : Set ℚ) := by
    rw [← Compacts.preimage_singleton_vietorisUpper {(0 : ℚ)}]
    exact ((Compacts.isTopologicalBasis_vietorisSplitBasis (X := ℚ)).isOpen hB).preimage
      Compacts.continuous_singleton
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds rfl)
  have hmid : b / 2 ∈ ({(0 : ℚ)} : Set ℚ) := hsub ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩
  simp only [Set.mem_singleton_iff] at hmid; linarith [hab.2]

/-- Positive and negative membership witnesses for `Compacts.incidenceSet` on $\mathbb{Q}$, together
with closedness of `Compacts.incidenceSet ℚ`. -/
theorem exists_nontrivial_mem_and_notMem_incidenceSet :
    ∃ (X : Type) (t : TopologicalSpace X) (_ : Nontrivial X) (p q : @Compacts X t × X),
      p ∈ @Compacts.incidenceSet X t ∧ q ∉ @Compacts.incidenceSet X t ∧
        @IsClosed _ (@instTopologicalSpaceProd _ _ (@Compacts.topology X t) t)
          (@Compacts.incidenceSet X t) :=
  ⟨ℚ, inferInstance, inferInstance, ({0}, 0), ({0}, 1),
    by simp, by simp, Compacts.isClosed_incidenceSet⟩

/-- On the nontrivial indiscrete space `(Bool, ⊤)`, `Compacts.incidenceSet Bool` is not closed,
witnessing non-tautology of closedness of the incidence relation without `T2Space`. -/
theorem not_isClosed_incidenceSet_bool_top :
    ¬ @IsClosed _ (@instTopologicalSpaceProd _ _ (@Compacts.topology Bool ⊤) ⊤)
        (@Compacts.incidenceSet Bool ⊤) := by
  let _ : TopologicalSpace Bool := ⊤
  change ¬ IsClosed (Compacts.incidenceSet Bool)
  rw [Compacts.isClosed_incidenceSet_iff]; intro hT2
  obtain ⟨U, V, hU, -, htU, hfV, hdisj⟩ := @t2_separation Bool ⊤ hT2 true false (by decide)
  have hU_top : IsOpen[⊤] U := hU
  rw [TopologicalSpace.isOpen_top_iff] at hU_top; rcases hU_top with rfl | rfl
  · exact htU
  · exact Set.disjoint_left.mp hdisj (Set.mem_univ false) hfV

end VietorisWitnesses

end TopologicalSpace

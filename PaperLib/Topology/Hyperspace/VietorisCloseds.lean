module

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import Mathlib.Topology.Instances.Nat

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The Full Vietoris Hyperspace of Nonempty Closed Subsets

This module develops, under standard Lean axioms, the topological theory of Vietoris subspaces
`TopologicalSpace.NonemptyCloseds.VietorisSubspace Δ` and the full Vietoris hyperspace
`TopologicalSpace.VietorisCloseds X` ($\exp X = (\mathrm{CL}(X), \mathbf{V})$, defined as the
canonical `VietorisSubspace` over `Set.univ : Set (NonemptyCloseds X)`):

1. **Subspace embedding, hit-and-miss sets, filter convergence, and separation on
   `VietorisSubspace Δ`**: order structure by inclusion, embedding of the carrier coercion into
   `TopologicalSpace.vietoris X` (`VietorisSubspace.isEmbedding_coe`), upper, lower, and split
   Vietoris open/closed families (`upperOpen`, `lowerOpen`, `splitOpen`), neighborhood and filter
   convergence characterizations (`VietorisSubspace.mem_nhds_iff`, `VietorisSubspace.tendsto_iff`),
   subfamily inclusion embeddings (`VietorisSubspace.isEmbedding_inclusion`), $T_0$ separation over
   $T_1$ spaces (`VietorisSubspace.instT0Space`), and Hausdorff separation over regular spaces
   (`VietorisSubspace.instT2Space`).
2. **Lattice, order-top, and subspace identification on `VietorisCloseds X`**: canonical constructor
   `VietorisCloseds.ofNonemptyCloseds`, order isomorphism `VietorisCloseds.orderIsoNonemptyCloseds`,
   subtype homeomorphism `VietorisCloseds.subspaceHomeomorph`, continuous binary-union
   join-semilattice (`VietorisCloseds.instSemilatticeSup`, `VietorisCloseds.instContinuousSup`), and
   top/inhabited structure (`VietorisCloseds.instOrderTop`, `VietorisCloseds.instInhabited`).
3. **Singletons, finite subsets, density, and $T_2 \iff \text{Regular}$ on `VietorisCloseds X`**:
   closed singletons (`VietorisCloseds.singleton`) with topological and closed embedding theorems
   (`isEmbedding_singleton`, `isClosedEmbedding_singleton`), finite nonempty subsets
   (`VietorisCloseds.finset`), isolated finite sets of isolated points
   (`isOpen_singleton_finset_of_forall_isOpen_singleton`), density of finite subsets over $T_1$
   spaces (`dense_setOfPred_finite`), and the $T_1$ equivalence
   `T2Space (VietorisCloseds X) ↔ RegularSpace X` (`VietorisCloseds.t2Space_iff`).
4. **Concrete witnesses on `ℕ` and `ℝ`**: isolated finite subsets of `ℕ`, non-isolated top element
   `⊤` on `ℕ`, non-discreteness of `VietorisCloseds ℕ`, Hausdorffness on `ℕ` and `ℝ`, and
   Vietoris convergence $[0, 1/(n+1)] \to \{0\}$ in `VietorisCloseds ℝ`.

## Main declarations

- `TopologicalSpace.NonemptyCloseds.VietorisSubspace.isEmbedding_coe`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.upperOpen`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.lowerOpen`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.splitOpen`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.mem_nhds_iff`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.tendsto_iff`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.isEmbedding_inclusion`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.instT0Space`,
  `TopologicalSpace.NonemptyCloseds.VietorisSubspace.instT2Space`
- `TopologicalSpace.VietorisCloseds`,
  `TopologicalSpace.VietorisCloseds.ofNonemptyCloseds`,
  `TopologicalSpace.VietorisCloseds.orderIsoNonemptyCloseds`,
  `TopologicalSpace.VietorisCloseds.subspaceHomeomorph`,
  `TopologicalSpace.VietorisCloseds.instSemilatticeSup`,
  `TopologicalSpace.VietorisCloseds.instContinuousSup`,
  `TopologicalSpace.VietorisCloseds.instOrderTop`,
  `TopologicalSpace.VietorisCloseds.instInhabited`
- `TopologicalSpace.VietorisCloseds.singleton`,
  `TopologicalSpace.VietorisCloseds.isEmbedding_singleton`,
  `TopologicalSpace.VietorisCloseds.isClosedEmbedding_singleton`,
  `TopologicalSpace.VietorisCloseds.finset`,
  `TopologicalSpace.VietorisCloseds.isOpen_singleton_finset_of_forall_isOpen_singleton`,
  `TopologicalSpace.VietorisCloseds.dense_setOfPred_finite`,
  `TopologicalSpace.VietorisCloseds.t2Space_iff`
- `TopologicalSpace.VietorisCloseds.isOpen_singleton_finset_nat`,
  `TopologicalSpace.VietorisCloseds.discreteTopology_finiteSubsets_nat`,
  `TopologicalSpace.VietorisCloseds.not_isOpen_singleton_top_nat`,
  `TopologicalSpace.VietorisCloseds.not_discreteTopology_nat`,
  `TopologicalSpace.VietorisCloseds.t2Space_nat`,
  `TopologicalSpace.VietorisCloseds.t2Space_real`,
  `TopologicalSpace.VietorisCloseds.tendsto_Icc_inv_singleton_zero`

## References

* Vinicius de Oliveira Rodrigues, Paul Jan Szeptycki, Artur Hideyuki Tomita, *Countable
  compactness in powers of topological groups and Ramsey theoretic variations of compactness*,
  arXiv:2608.08943 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

namespace TopologicalSpace

/-! ### Part 1: Vietoris Subspace Embedding, Convergence, and Separation -/

namespace NonemptyCloseds.VietorisSubspace

section OrderAndCarrier

variable {X : Type*} [TopologicalSpace X] {Δ : Set (NonemptyCloseds X)}

/-- Partial order on `VietorisSubspace Δ` induced by subset inclusion of closed carriers. -/
instance instPartialOrder : PartialOrder (VietorisSubspace Δ) :=
  PartialOrder.ofSetLike (VietorisSubspace Δ)

/-- Subset-inclusion characterization of `≤` on `VietorisSubspace Δ`. -/
theorem le_iff {A B : VietorisSubspace Δ} : A ≤ B ↔ (A : Set X) ⊆ B :=
  Iff.rfl

/-- Every point of `VietorisSubspace Δ` is a closed subset of $X$. -/
theorem isClosed (A : VietorisSubspace Δ) : IsClosed (A : Set X) :=
  A.val.isClosed

/-- Every point of `VietorisSubspace Δ` is a nonempty subset of $X$. -/
theorem nonempty (A : VietorisSubspace Δ) : (A : Set X).Nonempty :=
  A.val.nonempty

/-- Every point of `VietorisSubspace Δ` is distinct from `∅`. -/
theorem coe_ne_empty (A : VietorisSubspace Δ) : (A : Set X) ≠ ∅ :=
  A.val.coe_ne_empty

/-- Carrier coercion `(↑) : VietorisSubspace Δ → Set X` is injective. -/
theorem coe_injective : Injective ((↑) : VietorisSubspace Δ → Set X) :=
  SetLike.coe_injective

/-- Two points of `VietorisSubspace Δ` coincide iff their carrier sets coincide. -/
theorem coe_inj {A B : VietorisSubspace Δ} : (A : Set X) = B ↔ A = B :=
  SetLike.coe_set_eq

/-- Projection `VietorisSubspace.val : VietorisSubspace Δ → NonemptyCloseds X` is injective. -/
theorem val_injective : Injective (VietorisSubspace.val : VietorisSubspace Δ → NonemptyCloseds X) :=
  fun _ _ h ↦ VietorisSubspace.ext h

end OrderAndCarrier

section VietorisEmbedding

variable {X : Type*} [TopologicalSpace X] {Δ : Set (NonemptyCloseds X)}

attribute [local instance] TopologicalSpace.vietoris

/-- Carrier coercion `(↑) : VietorisSubspace Δ → Set X` is a topological embedding into
`TopologicalSpace.vietoris X`. -/
theorem isEmbedding_coe : IsEmbedding ((↑) : VietorisSubspace Δ → Set X) where
  injective := SetLike.coe_injective
  eq_induced := rfl

/-- Carrier coercion `(↑) : VietorisSubspace Δ → Set X` is continuous into
`TopologicalSpace.vietoris X`. -/
theorem continuous_coe : Continuous ((↑) : VietorisSubspace Δ → Set X) :=
  isEmbedding_coe.continuous

/-- Over any $T_1$ space $X$, `VietorisSubspace Δ` is a $T_0$ space. -/
instance instT0Space [T1Space X] : T0Space (VietorisSubspace Δ) :=
  isEmbedding_coe.t0Space

end VietorisEmbedding

section HitMissAndConvergence

variable {X : Type*} [TopologicalSpace X] {Δ : Set (NonemptyCloseds X)}

/-- Upper Vietoris subset $U^+ \cap \Delta = \{A \in \Delta \mid A \subseteq U\}$ in
`VietorisSubspace Δ`. -/
def upperOpen (U : Set X) : Set (VietorisSubspace Δ) :=
  {A | (A : Set X) ⊆ U}

/-- Definitional unfolding of `VietorisSubspace.upperOpen`. -/
theorem upperOpen_def (U : Set X) :
    upperOpen (Δ := Δ) U = {A : VietorisSubspace Δ | (A : Set X) ⊆ U} :=
  rfl

@[simp, grind =]
theorem mem_upperOpen_iff {U : Set X} {A : VietorisSubspace Δ} :
    A ∈ upperOpen U ↔ (A : Set X) ⊆ U :=
  Iff.rfl

/-- Lower (hit) Vietoris subset $U^- \cap \Delta = \{A \in \Delta \mid
(A \cap U).\mathrm{Nonempty}\}$ in `VietorisSubspace Δ`. -/
def lowerOpen (U : Set X) : Set (VietorisSubspace Δ) :=
  {A | ((A : Set X) ∩ U).Nonempty}

/-- Definitional unfolding of `VietorisSubspace.lowerOpen`. -/
theorem lowerOpen_def (U : Set X) :
    lowerOpen (Δ := Δ) U = {A : VietorisSubspace Δ | ((A : Set X) ∩ U).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_lowerOpen_iff {U : Set X} {A : VietorisSubspace Δ} :
    A ∈ lowerOpen U ↔ ((A : Set X) ∩ U).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem compl_upperOpen (U : Set X) :
    (upperOpen (Δ := Δ) U)ᶜ = lowerOpen (Δ := Δ) Uᶜ := by
  ext A
  simp [Set.not_subset, Set.Nonempty]

@[simp, grind =]
theorem compl_lowerOpen (U : Set X) :
    (lowerOpen (Δ := Δ) U)ᶜ = upperOpen (Δ := Δ) Uᶜ := by
  ext A
  simp [Set.Nonempty, Set.subset_def]

/-- Monotonicity of `VietorisSubspace.upperOpen` with respect to subset inclusion. -/
theorem upperOpen_mono {U V : Set X} (hUV : U ⊆ V) :
    upperOpen (Δ := Δ) U ⊆ upperOpen (Δ := Δ) V :=
  fun _ hA ↦ hA.trans hUV

/-- Monotonicity of `VietorisSubspace.lowerOpen` with respect to subset inclusion. -/
theorem lowerOpen_mono {U V : Set X} (hUV : U ⊆ V) :
    lowerOpen (Δ := Δ) U ⊆ lowerOpen (Δ := Δ) V :=
  fun _ hA ↦ hA.mono (inter_subset_inter_right _ hUV)

/-- If $U \subseteq X$ is open, then `upperOpen U` is open in `VietorisSubspace Δ`. -/
theorem isOpen_upperOpen {U : Set X} (hU : IsOpen U) : IsOpen (upperOpen (Δ := Δ) U) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact hU.powerset_vietoris.preimage continuous_coe

/-- If $F \subseteq X$ is closed, then `upperOpen F` is closed in `VietorisSubspace Δ`. -/
theorem isClosed_upperOpen {F : Set X} (hF : IsClosed F) : IsClosed (upperOpen (Δ := Δ) F) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact hF.powerset_vietoris.preimage continuous_coe

/-- If $U \subseteq X$ is open, then `lowerOpen U` is open in `VietorisSubspace Δ`. -/
theorem isOpen_lowerOpen {U : Set X} (hU : IsOpen U) : IsOpen (lowerOpen (Δ := Δ) U) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact (vietoris.isOpen_inter_nonempty_of_isOpen hU).preimage continuous_coe

/-- If $F \subseteq X$ is closed, then `lowerOpen F` is closed in `VietorisSubspace Δ`. -/
theorem isClosed_lowerOpen {F : Set X} (hF : IsClosed F) : IsClosed (lowerOpen (Δ := Δ) F) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact (vietoris.isClosed_inter_nonempty_of_isClosed hF).preimage continuous_coe

/-- Split basic Vietoris set $\langle U_0; U_1, \dots, U_k \rangle \cap \Delta$ in
`VietorisSubspace Δ`. -/
def splitOpen {k : ℕ} (U₀ : Set X) (U : Fin k → Set X) : Set (VietorisSubspace Δ) :=
  upperOpen U₀ ∩ ⋂ i, lowerOpen (U i)

/-- Definitional unfolding of `VietorisSubspace.splitOpen`. -/
theorem splitOpen_def {k : ℕ} (U₀ : Set X) (U : Fin k → Set X) :
    splitOpen (Δ := Δ) U₀ U = upperOpen U₀ ∩ ⋂ i, lowerOpen (U i) :=
  rfl

@[simp, grind =]
theorem mem_splitOpen_iff {k : ℕ} {U₀ : Set X} {U : Fin k → Set X} {A : VietorisSubspace Δ} :
    A ∈ splitOpen U₀ U ↔ (A : Set X) ⊆ U₀ ∧ ∀ i, ((A : Set X) ∩ U i).Nonempty := by
  simp [splitOpen]

/-- Every `splitOpen U₀ U` with `U₀` and each `U i` open in $X$ is open in `VietorisSubspace Δ`. -/
theorem isOpen_splitOpen {k : ℕ} {U₀ : Set X} {U : Fin k → Set X} (hU₀ : IsOpen U₀)
    (hU : ∀ i, IsOpen (U i)) : IsOpen (splitOpen (Δ := Δ) U₀ U) :=
  (isOpen_upperOpen hU₀).inter (isOpen_iInter_of_finite fun i ↦ isOpen_lowerOpen (hU i))

/-- Every split Vietoris set in `VietorisSubspace Δ` equals a `basicOpen` of length `k + 1`. -/
theorem splitOpen_eq_basicOpen {k : ℕ} (U₀ : Set X) (U : Fin k → Set X) :
    splitOpen (Δ := Δ) U₀ U = basicOpen (Fin.cons U₀ (fun i ↦ U₀ ∩ U i)) := by
  ext A
  simp only [mem_splitOpen_iff, mem_basicOpen_iff, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  refine ⟨fun ⟨hU₀, hU⟩ ↦ ⟨fun _ hx ↦ mem_iUnion.mpr ⟨0, hU₀ hx⟩,
      A.nonempty.mono (subset_inter Subset.rfl hU₀),
      fun i ↦ (hU i).mono
        (subset_inter inter_subset_left (subset_inter (inter_subset_left.trans hU₀)
          inter_subset_right))⟩, ?_⟩
  rintro ⟨hsub, -, hU⟩
  exact ⟨hsub.trans (iUnion_subset <|
      Fin.forall_fin_succ.mpr ⟨Subset.rfl, fun _ ↦ inter_subset_left⟩),
    fun i ↦ (hU i).mono (inter_subset_inter_right _ inter_subset_right)⟩

/-- Split Vietoris sets `splitOpen U₀ U` with `U₀` and each `U i` open form a topological basis for
`VietorisSubspace Δ`. -/
theorem isTopologicalBasis_splitOpen :
    IsTopologicalBasis
      {B : Set (VietorisSubspace Δ) |
        ∃ (k : ℕ) (U₀ : Set X) (U : Fin k → Set X),
          IsOpen U₀ ∧ (∀ i, IsOpen (U i)) ∧ B = splitOpen U₀ U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨_, _, _, hU₀, hU, rfl⟩; exact isOpen_splitOpen hU₀ hU) fun A W hAW hW ↦ ?_
  obtain ⟨_, ⟨n, V, hV, rfl⟩, hAV, hVW⟩ :=
    (isTopologicalBasis_basicOpen (Δ := Δ)).exists_subset_of_mem_open hAW hW
  refine ⟨splitOpen (⋃ i, V i) V, ⟨n + 1, ⋃ i, V i, V, isOpen_iUnion hV, hV, rfl⟩, ?_, ?_⟩
  · exact mem_splitOpen_iff.mpr ((mem_basicOpen_iff (A := A)).mp hAV)
  · intro B hB
    exact hVW ((mem_basicOpen_iff (A := B)).mpr (mem_splitOpen_iff.mp hB))

/-- Neighborhood characterization in `VietorisSubspace Δ` via split Vietoris basic sets. -/
theorem mem_nhds_iff {L : VietorisSubspace Δ} {W : Set (VietorisSubspace Δ)} :
    W ∈ 𝓝 L ↔
      ∃ (k : ℕ) (U₀ : Set X) (U : Fin k → Set X),
        IsOpen U₀ ∧ (∀ i, IsOpen (U i)) ∧ L ∈ splitOpen U₀ U ∧ splitOpen U₀ U ⊆ W := by
  rw [isTopologicalBasis_splitOpen.mem_nhds_iff]
  exact ⟨fun ⟨_, ⟨k, U₀, U, hU₀, hU, rfl⟩, hL, hW⟩ ↦ ⟨k, U₀, U, hU₀, hU, hL, hW⟩,
    fun ⟨k, U₀, U, hU₀, hU, hL, hW⟩ ↦ ⟨splitOpen U₀ U, ⟨k, U₀, U, hU₀, hU, rfl⟩, hL, hW⟩⟩

/-- Filter convergence characterization in `VietorisSubspace Δ`: `F` tends to `L` along `l` if and
only if `F` is eventually contained in every open superset of `L` and eventually meets every open
set meeting `L`. -/
theorem tendsto_iff {ι : Type*} {F : ι → VietorisSubspace Δ} {l : Filter ι}
    {L : VietorisSubspace Δ} :
    Filter.Tendsto F l (𝓝 L) ↔
      (∀ U : Set X, IsOpen U → (L : Set X) ⊆ U → ∀ᶠ i in l, (F i : Set X) ⊆ U) ∧
      (∀ V : Set X, IsOpen V → ((L : Set X) ∩ V).Nonempty →
        ∀ᶠ i in l, ((F i : Set X) ∩ V).Nonempty) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  rw [isEmbedding_coe.tendsto_nhds_iff]
  change Tendsto (fun i ↦ (F i : Set X)) l
    (@nhds (Set X) (.generateFrom _) (L : Set X)) ↔ _
  rw [tendsto_nhds_generateFrom_iff]
  constructor
  · intro h
    exact ⟨fun U hU hLU ↦ h U.powerset (Or.inl ⟨U, hU, rfl⟩) hLU,
      fun V hV hLV ↦ h {s | (s ∩ V).Nonempty} (Or.inr ⟨V, hV, rfl⟩) hLV⟩
  · rintro ⟨h1, h2⟩ S (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) hLS
    · exact h1 U hU hLS
    · exact h2 V hV hLS

/-- Canonical inclusion map `VietorisSubspace Δ₁ → VietorisSubspace Δ₂` induced by `Δ₁ ⊆ Δ₂`. -/
def inclusion {Δ₁ Δ₂ : Set (NonemptyCloseds X)} (h : Δ₁ ⊆ Δ₂) (A : VietorisSubspace Δ₁) :
    VietorisSubspace Δ₂ :=
  ⟨A.val, h A.property⟩

/-- Definitional unfolding of `VietorisSubspace.inclusion`. -/
theorem inclusion_def {Δ₁ Δ₂ : Set (NonemptyCloseds X)} (h : Δ₁ ⊆ Δ₂)
    (A : VietorisSubspace Δ₁) : inclusion h A = ⟨A.val, h A.property⟩ :=
  rfl

@[simp, grind =]
theorem coe_inclusion {Δ₁ Δ₂ : Set (NonemptyCloseds X)} (h : Δ₁ ⊆ Δ₂)
    (A : VietorisSubspace Δ₁) : (inclusion h A : Set X) = A :=
  rfl

/-- Subfamily inclusion `VietorisSubspace.inclusion h` is a topological embedding. -/
theorem isEmbedding_inclusion {Δ₁ Δ₂ : Set (NonemptyCloseds X)} (h : Δ₁ ⊆ Δ₂) :
    IsEmbedding (inclusion h) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact (isEmbedding_coe (Δ := Δ₂)).of_comp_iff.mp (isEmbedding_coe (Δ := Δ₁))

/-- Over any regular space $X$ (without assuming $T_1$ or compactness), `VietorisSubspace Δ` is
Hausdorff (`T2Space`). -/
instance instT2Space [RegularSpace X] : T2Space (VietorisSubspace Δ) := by
  rw [t2Space_iff_disjoint_nhds]
  have hsep : ∀ {A B : VietorisSubspace Δ}, ¬ A ≤ B → Disjoint (𝓝 A) (𝓝 B) := by
    intro A B hAB
    rw [le_iff, not_subset] at hAB
    obtain ⟨x, hxA, hxB⟩ := hAB
    have hreg : Disjoint (𝓝ˢ (B : Set X)) (𝓝 x) := RegularSpace.regular B.isClosed hxB
    obtain ⟨U, ⟨hUo, hBU⟩, V, ⟨hxV, hVo⟩, hUV⟩ :=
      ((hasBasis_nhdsSet (B : Set X)).disjoint_iff (nhds_basis_opens x)).mp hreg
    refine Filter.disjoint_iff.mpr
      ⟨lowerOpen V, (isOpen_lowerOpen hVo).mem_nhds ⟨x, hxA, hxV⟩,
        upperOpen U, (isOpen_upperOpen hUo).mem_nhds hBU,
        Set.disjoint_left.mpr fun C ⟨y, hyC, hyV⟩ hCU ↦
          Set.disjoint_left.mp hUV (hCU hyC) hyV⟩
  intro A B hne
  by_cases hAB : A ≤ B
  · exact (hsep fun hBA ↦ hne (le_antisymm hAB hBA)).symm
  · exact hsep hAB

end HitMissAndConvergence

end NonemptyCloseds.VietorisSubspace

/-! ### Part 2: The Full Vietoris Hyperspace `VietorisCloseds X` -/

/-- The full Vietoris hyperspace $\exp X = (\mathrm{CL}(X), \mathbf{V})$ of all nonempty closed
subsets of $X$, defined as the canonical `NonemptyCloseds.VietorisSubspace` over
`Set.univ : Set (NonemptyCloseds X)`. -/
abbrev VietorisCloseds (X : Type*) [TopologicalSpace X] : Type _ :=
  NonemptyCloseds.VietorisSubspace (Set.univ : Set (NonemptyCloseds X))

namespace VietorisCloseds

section OrderAndEquiv

variable {X : Type*} [TopologicalSpace X]

/-- Canonical constructor embedding `NonemptyCloseds X` onto `VietorisCloseds X`. -/
def ofNonemptyCloseds (A : NonemptyCloseds X) : VietorisCloseds X :=
  ⟨A, Set.mem_univ A⟩

/-- Definitional unfolding of `VietorisCloseds.ofNonemptyCloseds`. -/
theorem ofNonemptyCloseds_def (A : NonemptyCloseds X) :
    ofNonemptyCloseds A = ⟨A, Set.mem_univ A⟩ :=
  rfl

@[simp, grind =]
theorem val_ofNonemptyCloseds (A : NonemptyCloseds X) :
    (ofNonemptyCloseds A).val = A :=
  rfl

@[simp, grind =]
theorem coe_ofNonemptyCloseds (A : NonemptyCloseds X) :
    (ofNonemptyCloseds A : Set X) = A :=
  rfl

@[simp, grind =]
theorem mem_ofNonemptyCloseds {A : NonemptyCloseds X} {x : X} :
    x ∈ ofNonemptyCloseds A ↔ x ∈ A :=
  Iff.rfl

/-- `ofNonemptyCloseds` is injective. -/
theorem ofNonemptyCloseds_injective :
    Injective (ofNonemptyCloseds : NonemptyCloseds X → VietorisCloseds X) :=
  fun _ _ h ↦ congr_arg NonemptyCloseds.VietorisSubspace.val h

/-- `ofNonemptyCloseds` is surjective. -/
theorem ofNonemptyCloseds_surjective :
    Surjective (ofNonemptyCloseds : NonemptyCloseds X → VietorisCloseds X) :=
  fun A ↦ ⟨A.val, NonemptyCloseds.VietorisSubspace.ext rfl⟩

/-- `ofNonemptyCloseds` is bijective. -/
theorem ofNonemptyCloseds_bijective :
    Bijective (ofNonemptyCloseds : NonemptyCloseds X → VietorisCloseds X) :=
  ⟨ofNonemptyCloseds_injective, ofNonemptyCloseds_surjective⟩

/-- Canonical order isomorphism between `VietorisCloseds X` and `NonemptyCloseds X`. -/
def orderIsoNonemptyCloseds : VietorisCloseds X ≃o NonemptyCloseds X where
  toFun A := A.val
  invFun := ofNonemptyCloseds
  left_inv _ := NonemptyCloseds.VietorisSubspace.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem orderIsoNonemptyCloseds_apply (A : VietorisCloseds X) :
    orderIsoNonemptyCloseds A = A.val :=
  rfl

@[simp, grind =]
theorem orderIsoNonemptyCloseds_symm_apply (A : NonemptyCloseds X) :
    orderIsoNonemptyCloseds.symm A = ofNonemptyCloseds A :=
  rfl

/-- Canonical homeomorphism between the subtype `{A : VietorisCloseds X // A.val ∈ Δ}` of the full
Vietoris hyperspace and `NonemptyCloseds.VietorisSubspace Δ`. -/
def subspaceHomeomorph (Δ : Set (NonemptyCloseds X)) :
    {A : VietorisCloseds X // A.val ∈ Δ} ≃ₜ NonemptyCloseds.VietorisSubspace Δ where
  toFun A := ⟨A.val.val, A.property⟩
  invFun B := ⟨ofNonemptyCloseds B.val, B.property⟩
  left_inv _ := Subtype.ext (NonemptyCloseds.VietorisSubspace.ext rfl)
  right_inv _ := NonemptyCloseds.VietorisSubspace.ext rfl
  continuous_toFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    rw [(NonemptyCloseds.VietorisSubspace.isEmbedding_coe (Δ := Δ)).isInducing.continuous_iff]
    exact (NonemptyCloseds.VietorisSubspace.continuous_coe
      (Δ := (Set.univ : Set (NonemptyCloseds X)))).comp continuous_subtypeVal
  continuous_invFun := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    refine Continuous.subtype_mk ?_ _
    rw [(NonemptyCloseds.VietorisSubspace.isEmbedding_coe
      (Δ := (Set.univ : Set (NonemptyCloseds X)))).isInducing.continuous_iff]
    exact NonemptyCloseds.VietorisSubspace.continuous_coe (Δ := Δ)

@[simp, grind =]
theorem coe_subspaceHomeomorph {Δ : Set (NonemptyCloseds X)}
    (A : {A : VietorisCloseds X // A.val ∈ Δ}) :
    (subspaceHomeomorph Δ A : Set X) = (A.val : Set X) :=
  rfl

@[simp, grind =]
theorem coe_subspaceHomeomorph_symm {Δ : Set (NonemptyCloseds X)}
    (B : NonemptyCloseds.VietorisSubspace Δ) :
    (((subspaceHomeomorph Δ).symm B).val : Set X) = B :=
  rfl

/-- Join-semilattice structure on `VietorisCloseds X` given by binary union. -/
instance instSemilatticeSup : SemilatticeSup (VietorisCloseds X) where
  sup A B := ofNonemptyCloseds (A.val ⊔ B.val)
  le_sup_left A B := subset_union_left (s := (A : Set X)) (t := (B : Set X))
  le_sup_right A B := subset_union_right (s := (A : Set X)) (t := (B : Set X))
  sup_le _ _ _ hA hB := union_subset hA hB

/-- Carrier coercion of binary union in `VietorisCloseds X` is set union. -/
theorem coe_sup (A B : VietorisCloseds X) :
    ((A ⊔ B : VietorisCloseds X) : Set X) = (A : Set X) ∪ B :=
  rfl

/-- Binary union on `VietorisCloseds X` is continuous in the Vietoris topology. -/
instance instContinuousSup : ContinuousSup (VietorisCloseds X) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  constructor
  rw [(NonemptyCloseds.VietorisSubspace.isEmbedding_coe
    (Δ := (Set.univ : Set (NonemptyCloseds X)))).continuous_iff]
  change Continuous (fun p : VietorisCloseds X × VietorisCloseds X ↦ (p.1 : Set X) ∪ p.2)
  exact vietoris.continuous_union.comp
    ((NonemptyCloseds.VietorisSubspace.continuous_coe
      (Δ := (Set.univ : Set (NonemptyCloseds X)))).prodMap
      (NonemptyCloseds.VietorisSubspace.continuous_coe
        (Δ := (Set.univ : Set (NonemptyCloseds X)))))

/-- Top element `Set.univ` of `VietorisCloseds X` when $X$ is nonempty. -/
instance instOrderTop [Nonempty X] : OrderTop (VietorisCloseds X) where
  top := ofNonemptyCloseds ⊤
  le_top _ := subset_univ _

/-- Carrier coercion of `⊤ : VietorisCloseds X` is `Set.univ`. -/
theorem coe_top [Nonempty X] : ((⊤ : VietorisCloseds X) : Set X) = Set.univ :=
  rfl

/-- Default element `⊤` of `VietorisCloseds X` when $X$ is nonempty. -/
instance instInhabited [Nonempty X] : Inhabited (VietorisCloseds X) :=
  ⟨⊤⟩

/-- Over an empty space $X$, `VietorisCloseds X` is empty. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (VietorisCloseds X) :=
  ⟨fun A ↦ not_isEmpty_iff.mpr A.nonempty.to_type ‹IsEmpty X›⟩

/-- `VietorisCloseds X` is empty if and only if $X$ is empty. -/
theorem isEmpty_iff : IsEmpty (VietorisCloseds X) ↔ IsEmpty X :=
  ⟨fun _ ↦ by
    by_contra h
    rw [not_isEmpty_iff] at h
    exact IsEmpty.false (⊤ : VietorisCloseds X),
   fun _ ↦ inferInstance⟩

/-- `VietorisCloseds X` is nonempty if and only if $X$ is nonempty. -/
theorem nonempty_iff : Nonempty (VietorisCloseds X) ↔ Nonempty X := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_iff]

end OrderAndEquiv

/-! ### Part 3: Singletons, Finite Subsets, Density, and $T_2 \iff \text{Regular}$ -/

section SingletonsFinsetsAndSeparation

variable {X : Type*} [TopologicalSpace X]

/-- Closed singleton `{x}` in `VietorisCloseds X` over a $T_1$ space. -/
def singleton [T1Space X] (x : X) : VietorisCloseds X :=
  ⟨NonemptyCloseds.singleton x, Set.mem_univ _⟩

/-- Definitional unfolding of `VietorisCloseds.singleton`. -/
theorem singleton_def [T1Space X] (x : X) :
    singleton x = ⟨NonemptyCloseds.singleton x, Set.mem_univ _⟩ :=
  rfl

@[simp, grind =]
theorem coe_singleton [T1Space X] (x : X) : (singleton x : Set X) = {x} :=
  rfl

@[simp, grind =]
theorem mem_singleton [T1Space X] {x y : X} : y ∈ singleton x ↔ y = x :=
  Iff.rfl

/-- `VietorisCloseds.singleton` is injective on every $T_1$ space. -/
theorem singleton_injective [T1Space X] : Injective (singleton : X → VietorisCloseds X) :=
  fun _ _ h ↦ Set.singleton_injective (congr_arg SetLike.coe h)

@[simp, grind =]
theorem singleton_inj [T1Space X] {x y : X} : singleton x = singleton y ↔ x = y :=
  singleton_injective.eq_iff

/-- `VietorisCloseds.singleton` is a topological embedding for every $T_1$ space $X$. -/
theorem isEmbedding_singleton [T1Space X] : IsEmbedding (singleton : X → VietorisCloseds X) := by
  let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  exact (NonemptyCloseds.VietorisSubspace.isEmbedding_coe
    (Δ := (Set.univ : Set (NonemptyCloseds X)))).of_comp_iff.mp vietoris.isEmbedding_singleton

/-- `VietorisCloseds.singleton` is continuous for every $T_1$ space $X$. -/
theorem continuous_singleton [T1Space X] : Continuous (singleton : X → VietorisCloseds X) :=
  isEmbedding_singleton.continuous

/-- `VietorisCloseds.singleton` is a closed embedding whenever $X$ is Hausdorff (`T2Space`). -/
theorem isClosedEmbedding_singleton [T2Space X] :
    Topology.IsClosedEmbedding (singleton : X → VietorisCloseds X) where
  __ := isEmbedding_singleton
  isClosed_range := by
    let _ : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
    have hr : range (singleton : X → VietorisCloseds X) =
        ((↑) : VietorisCloseds X → Set X) ⁻¹' range ({·} : X → Set X) := by
      ext A
      simp only [mem_range, mem_preimage, ← SetLike.coe_set_eq, coe_singleton]
    rw [hr]
    exact vietoris.isClosedEmbedding_singleton.isClosed_range.preimage
      (NonemptyCloseds.VietorisSubspace.continuous_coe
        (Δ := (Set.univ : Set (NonemptyCloseds X))))

/-- A nonempty finite subset `s : Finset X` viewed as a point of `VietorisCloseds X` over a $T_1$
space. -/
def finset [T1Space X] (s : Finset X) (hs : s.Nonempty) : VietorisCloseds X :=
  ⟨NonemptyCloseds.ofFinite s.finite_toSet (Finset.coe_nonempty.mpr hs), Set.mem_univ _⟩

/-- Definitional unfolding of `VietorisCloseds.finset`. -/
theorem finset_def [T1Space X] (s : Finset X) (hs : s.Nonempty) :
    finset s hs =
      ⟨NonemptyCloseds.ofFinite s.finite_toSet (Finset.coe_nonempty.mpr hs), Set.mem_univ _⟩ :=
  rfl

@[simp, grind =]
theorem coe_finset [T1Space X] (s : Finset X) (hs : s.Nonempty) :
    (finset s hs : Set X) = s :=
  rfl

@[simp, grind =]
theorem mem_finset [T1Space X] {s : Finset X} {hs : s.Nonempty} {x : X} :
    x ∈ finset s hs ↔ x ∈ s :=
  Iff.rfl

@[simp, grind =]
theorem finset_inj [T1Space X] {s t : Finset X} {hs : s.Nonempty} {ht : t.Nonempty} :
    finset s hs = finset t ht ↔ s = t := by
  rw [← SetLike.coe_set_eq, coe_finset, coe_finset, Finset.coe_inj]

/-- Compatibility between `VietorisCloseds.finset` on `{x}` and `VietorisCloseds.singleton x`. -/
theorem finset_singleton [T1Space X] (x : X) :
    finset {x} (Finset.singleton_nonempty x) = singleton x := by
  ext y
  simp

/-- If every point of a nonempty finite subset `s : Finset X` has an open singleton `{x}` in $X$,
then `{finset s hs}` is an open singleton (isolated point) in `VietorisCloseds X`. -/
theorem isOpen_singleton_finset_of_forall_isOpen_singleton [T1Space X] {s : Finset X}
    (hs : s.Nonempty) (hiso : ∀ x ∈ s, IsOpen ({x} : Set X)) :
    IsOpen ({finset s hs} : Set (VietorisCloseds X)) := by
  have hs_open : IsOpen (s : Set X) := by
    have hs_eq : (s : Set X) = ⋃ x ∈ s, ({x} : Set X) := by ext y; simp
    rw [hs_eq]
    exact isOpen_biUnion fun x hx ↦ hiso x hx
  have heq : ({finset s hs} : Set (VietorisCloseds X)) =
      NonemptyCloseds.VietorisSubspace.upperOpen (s : Set X) ∩
        ⋂ x ∈ s, NonemptyCloseds.VietorisSubspace.lowerOpen ({x} : Set X) := by
    ext A
    simp only [mem_singleton_iff, mem_inter_iff,
      NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff, mem_iInter,
      NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff, inter_singleton_nonempty,
      SetLike.mem_coe]
    refine ⟨fun h ↦ ?_,
      fun ⟨hsub, hsup⟩ ↦ SetLike.coe_injective (subset_antisymm hsub fun x hx ↦ hsup x hx)⟩
    subst h
    exact ⟨Subset.rfl, fun x hx ↦ hx⟩
  rw [heq]
  exact (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen hs_open).inter
    (s.finite_toSet.isOpen_biInter fun x hx ↦
      NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen (hiso x hx))

/-- If `{x}` is open in a $T_1$ space $X$, then `{singleton x}` is open in `VietorisCloseds X`. -/
theorem isOpen_singleton_of_isOpen_singleton [T1Space X] {x : X} (hx : IsOpen ({x} : Set X)) :
    IsOpen ({singleton x} : Set (VietorisCloseds X)) := by
  rw [← finset_singleton x]
  exact isOpen_singleton_finset_of_forall_isOpen_singleton (Finset.singleton_nonempty x)
    fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hx

private lemma exists_finset_mem_basicOpen [T1Space X] {n : ℕ} {V : Fin (n + 1) → Set X}
    {A : VietorisCloseds X} (hA : A ∈ NonemptyCloseds.VietorisSubspace.basicOpen V) :
    ∃ (s : Finset X) (hs : s.Nonempty),
      finset s hs ∈ NonemptyCloseds.VietorisSubspace.basicOpen V := by
  classical
  rw [NonemptyCloseds.VietorisSubspace.mem_basicOpen_iff] at hA
  choose x _ hxV using hA.2
  let s : Finset X := Finset.univ.image x
  have hs : s.Nonempty := Finset.univ_nonempty.image x
  refine ⟨s, hs, NonemptyCloseds.VietorisSubspace.mem_basicOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · intro y hy
    rw [coe_finset, Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact mem_iUnion.mpr ⟨i, hxV i⟩
  · exact ⟨x i, Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i)), hxV i⟩

/-- Nonempty finite subsets are dense in `VietorisCloseds X` for every $T_1$ space $X$. -/
theorem dense_setOfPred_finite [T1Space X] :
    Dense {A : VietorisCloseds X | (A : Set X).Finite} := by
  rw [(NonemptyCloseds.VietorisSubspace.isTopologicalBasis_basicOpen
    (Δ := (Set.univ : Set (NonemptyCloseds X)))).dense_iff]
  rintro B ⟨n, V, -, rfl⟩ ⟨A, hA⟩
  obtain ⟨s, hs, hmem⟩ := exists_finset_mem_basicOpen hA
  exact ⟨finset s hs, hmem, s.finite_toSet⟩

/-- Over any $T_1$ space $X$, the full Vietoris hyperspace `VietorisCloseds X` is Hausdorff if and
only if $X$ is regular. -/
theorem t2Space_iff [T1Space X] : T2Space (VietorisCloseds X) ↔ RegularSpace X := by
  refine ⟨fun hT2 ↦ ⟨fun {F x} hF hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  let K : VietorisCloseds X := ofNonemptyCloseds ⟨⟨F, hF⟩, hFne⟩
  let Kx : VietorisCloseds X := K ⊔ singleton x
  have hne : K ≠ Kx := fun h ↦ hx (by
    have hmem : x ∈ (Kx : Set X) := Or.inr rfl
    rw [← h] at hmem
    exact hmem)
  obtain ⟨W₁, W₂, hW₁, hW₂, hKW₁, hKxW₂, hdisj⟩ := t2_separation hne
  obtain ⟨m, U₀, U, hU₀, hU, hKU, hUW₁⟩ :=
    NonemptyCloseds.VietorisSubspace.mem_nhds_iff.mp (hW₁.mem_nhds hKW₁)
  obtain ⟨n, V₀, V, hV₀, hV, hKxV, hVW₂⟩ :=
    NonemptyCloseds.VietorisSubspace.mem_nhds_iff.mp (hW₂.mem_nhds hKxW₂)
  rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff] at hKU hKxV
  let V' : Set X := V₀ ∩ ⋂ (j : Fin n) (_ : x ∈ V j), V j
  have hV'o : IsOpen V' :=
    hV₀.inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ hV j)
  have hxV' : x ∈ V' := ⟨hKxV.1 (Or.inr rfl), mem_iInter₂.mpr fun _ hj ↦ hj⟩
  have hdisjUV' : Disjoint U₀ V' := by
    rw [Set.disjoint_left]
    intro z hzU₀ hzV'
    let K' : VietorisCloseds X := K ⊔ singleton z
    have hK'₁ : K' ∈ NonemptyCloseds.VietorisSubspace.splitOpen U₀ U := by
      refine NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff.mpr
        ⟨union_subset hKU.1 (singleton_subset_iff.mpr hzU₀), fun i ↦ ?_⟩
      exact (hKU.2 i).mono (inter_subset_inter_left _ subset_union_left)
    have hK'₂ : K' ∈ NonemptyCloseds.VietorisSubspace.splitOpen V₀ V := by
      refine NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff.mpr
        ⟨union_subset (fun y hy ↦ hKxV.1 (Or.inl hy)) (singleton_subset_iff.mpr hzV'.1),
        fun j ↦ ?_⟩
      by_cases hxj : x ∈ V j
      · exact ⟨z, Or.inr rfl, mem_iInter₂.mp hzV'.2 j hxj⟩
      · obtain ⟨y, hyKx, hyVj⟩ := hKxV.2 j
        rcases hyKx with hyK | rfl
        · exact ⟨y, Or.inl hyK, hyVj⟩
        · exact absurd hyVj hxj
    exact Set.disjoint_left.mp hdisj (hUW₁ hK'₁) (hVW₂ hK'₂)
  exact Filter.disjoint_iff.mpr
    ⟨U₀, hU₀.mem_nhdsSet.mpr hKU.1, V', hV'o.mem_nhds hxV', hdisjUV'⟩

end SingletonsFinsetsAndSeparation

/-! ### Part 4: Concrete Positive and Negative Witnesses on `ℕ` and `ℝ` -/

section ConcreteWitnesses

/-- Positive witness: every nonempty finite subset of `ℕ` is an isolated point of
`VietorisCloseds ℕ`. -/
theorem isOpen_singleton_finset_nat (s : Finset ℕ) (hs : s.Nonempty) :
    IsOpen ({finset s hs} : Set (VietorisCloseds ℕ)) :=
  isOpen_singleton_finset_of_forall_isOpen_singleton hs fun x _ ↦ isOpen_discrete {x}

/-- Positive witness: the subspace of nonempty finite subsets inside `VietorisCloseds ℕ` carries
the discrete topology. -/
theorem discreteTopology_finiteSubsets_nat :
    DiscreteTopology {A : VietorisCloseds ℕ | (A : Set ℕ).Finite} := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨A, hA⟩
  have hAne : hA.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := A.nonempty
    exact ⟨x, hA.mem_toFinset.mpr hx⟩
  have hAeq : A = finset hA.toFinset hAne := by
    ext x
    simp
  have hopen : IsOpen ({A} : Set (VietorisCloseds ℕ)) :=
    hAeq ▸ isOpen_singleton_finset_nat _ hAne
  convert hopen.preimage continuous_subtypeVal
  ext ⟨B, _⟩
  simp

/-- Negative witness: the top element `⊤ = Set.univ` is not isolated in `VietorisCloseds ℕ`. -/
theorem not_isOpen_singleton_top_nat :
    ¬ IsOpen ({(⊤ : VietorisCloseds ℕ)} : Set (VietorisCloseds ℕ)) := by
  intro hopen
  obtain ⟨_, ⟨n, V, -, rfl⟩, htop, hsub⟩ :=
    (NonemptyCloseds.VietorisSubspace.isTopologicalBasis_basicOpen
      (Δ := (Set.univ : Set (NonemptyCloseds ℕ)))).exists_subset_of_mem_open
      (Set.mem_singleton (⊤ : VietorisCloseds ℕ)) hopen
  obtain ⟨s, hs, hmem⟩ := exists_finset_mem_basicOpen htop
  have hs_eq : finset s hs = (⊤ : VietorisCloseds ℕ) := mem_singleton_iff.mp (hsub hmem)
  have huniv : (Set.univ : Set ℕ).Finite := by
    rw [← coe_top, ← hs_eq, coe_finset]
    exact s.finite_toSet
  exact Set.infinite_univ huniv

/-- Negative witness: `VietorisCloseds ℕ` does not carry the discrete topology, even though `ℕ` is
discrete. -/
theorem not_discreteTopology_nat : ¬ DiscreteTopology (VietorisCloseds ℕ) :=
  fun _ ↦ not_isOpen_singleton_top_nat (isOpen_discrete _)

/-- Positive witness: `VietorisCloseds ℕ` is Hausdorff. -/
theorem t2Space_nat : T2Space (VietorisCloseds ℕ) :=
  inferInstance

/-- Positive witness: `VietorisCloseds ℝ` is Hausdorff. -/
theorem t2Space_real : T2Space (VietorisCloseds ℝ) :=
  inferInstance

/-- Positive convergence witness: the shrinking closed intervals `[0, 1 / (n + 1)]` converge to
`singleton 0` in `VietorisCloseds ℝ`. -/
theorem tendsto_Icc_inv_singleton_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        ofNonemptyCloseds
          ⟨⟨Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ)), isClosed_Icc⟩,
            ⟨0, left_mem_Icc.mpr (by positivity)⟩⟩)
      Filter.atTop (𝓝 (singleton (0 : ℝ))) := by
  rw [NonemptyCloseds.VietorisSubspace.tendsto_iff]
  refine ⟨fun U hU h0U ↦ ?_, fun V _ h0V ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 (h0U (by simp))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ hball ?_⟩
    change x ∈ Set.Icc (0 : ℝ) (1 / (n + 1 : ℝ)) at hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact hx.2.trans_lt (hle.trans_lt hN)
  · obtain ⟨x, hx0, hxV⟩ := h0V
    rw [coe_singleton, mem_singleton_iff] at hx0
    subst hx0
    exact Filter.Eventually.of_forall fun n ↦ ⟨0, left_mem_Icc.mpr (by positivity), hxV⟩

end ConcreteWitnesses

end VietorisCloseds

end TopologicalSpace

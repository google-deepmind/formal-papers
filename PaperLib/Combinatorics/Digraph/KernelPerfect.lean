module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.QuasiKernel
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Kernels, Kernel-Perfect Digraphs, Richardson's Theorem, and Quasi-Kernel Localization

This module develops directed kernels (`Digraph.IsKernelSet`), kernel-perfect digraphs and sets
(`Digraph.IsKernelPerfect`, `Digraph.IsKernelPerfectSet`), Richardson's odd-dicycle theorem,
bipartite kernel-perfection, and the kernel-perfect quasi-kernel localization lemma on arbitrary
and finite vertex types, building on `PaperLib.Combinatorics.Digraph.{Components,
QuasiKernel}` and `Mathlib.Combinatorics.SimpleGraph.Bipartite`:

1. **Kernels and kernel-perfect sets**: `Digraph.isoInduceUniv`, `Digraph.IsKernelSet`,
   `Digraph.IsKernelPerfect`, and `Digraph.IsKernelPerfectSet`, with hereditary closure,
   isomorphism transport, sink-insertion stability (`Digraph.IsKernelPerfectSet.insert_no_outAdj`),
   independence and finite-acyclicity sufficiency, tournament singleton-sink characterization, and
   nonexistence of kernels on `cycTournamentFinThree`.
2. **Richardson's theorem and bipartite unions**: cycle-parity reduction of closed walks along
   `TauCeti.ArrowWalk` (`Digraph.even_length_of_forall_isCycle_even`), strongly connected
   odd-dicycle-free kernel construction, finite SCC-reduction proofs of
   `Digraph.exists_isKernelSet_of_forall_isCycle_even` and
   `Digraph.isKernelPerfect_of_forall_isCycle_even`, kernel-perfection of unions of two independent
   sets (`Digraph.isKernelPerfectSet_union_of_isIndepSet`), and bipartite loopless kernel-perfection
   (`SimpleGraph.IsBipartite.isKernelPerfect_of_isLoopless`).
3. **Maximal kernel-perfect quasi-kernel localization**: every finite loopless digraph with a
   kernel-perfect set `P` admits a quasi-kernel `Q` satisfying `P ⊆ D.closedInNeighborSet Q` and
   `Disjoint Q (D.openInNeighborSet P)`
   (`Digraph.IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet`).
4. **Domain-authentic witnesses and boundaries**: non-acyclic bipartite kernel-perfect directed
   `4`-cycle on `Fin 4`, non-kernel-perfect cyclic `3`-tournament on `Fin 3`, and self-loop
   failure on `Fin 1`.

## Main declarations

- `Digraph.isoInduceUniv`, `Digraph.IsKernelSet`, `Digraph.IsKernelPerfect`,
  `Digraph.IsKernelPerfectSet`, `Digraph.IsKernelPerfectSet.insert_no_outAdj`,
  `Digraph.IsAcyclic.isKernelPerfect`, `Digraph.not_exists_isKernelSet_cycTournamentFinThree`
- `Digraph.even_length_of_forall_isCycle_even`,
  `Digraph.exists_isKernelSet_of_isStronglyConnected_of_forall_isCycle_even`,
  `Digraph.exists_isKernelSet_of_forall_isCycle_even`,
  `Digraph.isKernelPerfect_of_forall_isCycle_even`,
  `Digraph.isKernelPerfectSet_union_of_isIndepSet`,
  `SimpleGraph.IsBipartite.isKernelPerfect_of_isLoopless`
- `Digraph.IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet`
- `Digraph.exists_fin_four_cycle_isKernelPerfect`,
  `Digraph.not_isKernelPerfect_cycTournamentFinThree`,
  `Digraph.exists_fin_one_not_isLoopless_not_isKernelPerfect`

## References

* Jiangdong Ai, Xiangzhou Liu, Fei Peng, *A variable version of the quasi-kernel conjecture*,
  arXiv:2406.04887 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation TauCeti

namespace Digraph

/-! ### 1. Kernels and Kernel-Perfect Sets -/

section Kernels
variable {V W : Type*}

/-- Canonical isomorphism between `D.induce Set.univ` and `D`. -/
def isoInduceUniv (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun v := v.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {_ _} ↦ induce_adj.symm

@[simp] theorem isoInduceUniv_apply (D : Digraph V) (v : (Set.univ : Set V)) :
    D.isoInduceUniv v = v.val := rfl

@[simp] theorem isoInduceUniv_symm_apply (D : Digraph V) (v : V) :
    D.isoInduceUniv.symm v = ⟨v, Set.mem_univ v⟩ := rfl

/-- Canonical isomorphism between `(D.induce S).induce T` and `D.induce (Subtype.val '' T)`. -/
noncomputable def isoInduceInduce (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y :=
    let x := Classical.choose y.property
    let hx := Classical.choose_spec y.property
    have hxS : y.val ∈ S := hx.2 ▸ x.property
    have heq : x = ⟨y.val, hxS⟩ := Subtype.ext hx.2
    ⟨⟨y.val, hxS⟩, heq ▸ hx.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; simp only [induce_adj]; rfl

/-- Induced subdigraph isomorphism along a graph isomorphism `φ : D.Iso E`. -/
def Iso.induceImage {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    (D.induce S).Iso (E.induce (φ '' S)) where
  toFun x := ⟨φ x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨φ.symm y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, φ.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_rel_iff' := by intro _ _; simp only [induce_adj]; exact φ.map_rel_iff

/-- A vertex subset `K : Set V` is a kernel of `D` if `K` is independent and every vertex in `V`
lies in `D.closedInNeighborSet K` (either in `K` or having an out-neighbor in `K`). -/
def IsKernelSet (D : Digraph V) (K : Set V) : Prop :=
  D.IsIndepSet K ∧ D.closedInNeighborSet K = Set.univ

lemma isKernelSet_def (D : Digraph V) (K : Set V) :
    D.IsKernelSet K = (D.IsIndepSet K ∧ D.closedInNeighborSet K = Set.univ) := rfl

@[grind =] theorem isKernelSet_iff {D : Digraph V} {K : Set V} :
    D.IsKernelSet K ↔ D.IsIndepSet K ∧ D.closedInNeighborSet K = Set.univ := .rfl

/-- Pointwise characterization of `Digraph.IsKernelSet`. -/
theorem isKernelSet_iff_forall {D : Digraph V} {K : Set V} :
    D.IsKernelSet K ↔ D.IsIndepSet K ∧ ∀ u : V, u ∈ K ∨ ∃ v ∈ K, D.Adj u v := by
  simp only [isKernelSet_def, Set.eq_univ_iff_forall, mem_closedInNeighborSet_iff]

/-- Complement characterization of `Digraph.IsKernelSet`. -/
theorem isKernelSet_iff_sdiff {D : Digraph V} {K : Set V} :
    D.IsKernelSet K ↔ D.IsIndepSet K ∧ ∀ u : V, u ∉ K → ∃ v ∈ K, D.Adj u v := by
  rw [isKernelSet_iff_forall]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [or_iff_not_imp_left]

/-- Every kernel of `D` is an independent set of `D`. -/
theorem IsKernelSet.isIndepSet {D : Digraph V} {K : Set V} (h : D.IsKernelSet K) :
    D.IsIndepSet K := h.1

/-- Every kernel of `D` is a quasi-kernel of `D`. -/
theorem IsKernelSet.isQuasiKernel {D : Digraph V} {K : Set V} (h : D.IsKernelSet K) :
    D.IsQuasiKernel K :=
  (isQuasiKernel_iff).mpr
    ⟨h.1, Set.eq_univ_of_univ_subset
      (h.2 ▸ D.closedInNeighborSet_subset_closedTwoStepInNeighborSet K)⟩

/-- Every vertex of `D` belongs to the closed in-neighborhood of any kernel `K` of `D`. -/
theorem IsKernelSet.mem_closedInNeighborSet {D : Digraph V} {K : Set V} (h : D.IsKernelSet K)
    (u : V) : u ∈ D.closedInNeighborSet K :=
  h.2 ▸ Set.mem_univ u

@[simp] theorem isKernelSet_empty_iff {D : Digraph V} : D.IsKernelSet ∅ ↔ IsEmpty V := by
  simp [isKernelSet_iff, Set.eq_univ_iff_forall, isEmpty_iff]

/-- Every kernel of a digraph on a nonempty vertex type is nonempty. -/
theorem IsKernelSet.nonempty [Nonempty V] {D : Digraph V} {K : Set V} (h : D.IsKernelSet K) :
    K.Nonempty := h.isQuasiKernel.nonempty

/-- Every sink of `D` belongs to every kernel of `D`. -/
theorem IsKernelSet.isSink_mem {D : Digraph V} {K : Set V} (hK : D.IsKernelSet K) {v : V}
    (hv : D.IsSink v) : v ∈ K :=
  hK.isQuasiKernel.isSink_mem hv

/-- Digraph isomorphisms preserve and reflect kernels. -/
theorem Iso.isKernelSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {K : Set V} :
    E.IsKernelSet (φ '' K) ↔ D.IsKernelSet K := by
  rw [isKernelSet_iff, isKernelSet_iff, φ.isIndepSet_image_iff, φ.closedInNeighborSet_image]
  refine and_congr_right' ?_
  rw [← Set.image_univ_of_surjective φ.surjective, Set.image_eq_image φ.injective]

/-- Lifting a kernel of `D[(D.closedInNeighborSet {v})ᶜ]` together with a loopless sink `v`. -/
theorem IsKernelSet.insert_isSink {D : Digraph V} {v : V} (hv_loop : ¬ D.Adj v v)
    (hv : D.IsSink v) {K : Set ((D.closedInNeighborSet {v})ᶜ : Set V)}
    (hK : (D.induce (D.closedInNeighborSet {v})ᶜ).IsKernelSet K) :
    D.IsKernelSet (insert v (Subtype.val '' K)) := by
  rw [isKernelSet_iff_forall]
  refine ⟨?_, fun u ↦ ?_⟩
  · rw [isIndepSet_insert_iff]
    refine ⟨hv_loop, IsIndepSet.induce_iff.mp hK.isIndepSet, fun w ⟨y, _, hyw⟩ ↦ ?_⟩
    exact ⟨fun hvw ↦ hv w hvw, fun hwv ↦ y.property (hyw ▸ (closedInNeighborSet_singleton_eq D v ▸
      mem_closedInNeighborhood_of_adj hwv))⟩
  · by_cases hu : u ∈ D.closedInNeighborSet {v}
    · rw [mem_closedInNeighborSet_iff] at hu
      rcases hu with huv | ⟨w, hw, huw⟩
      · exact .inl (.inl (Set.mem_singleton_iff.mp huv))
      · exact .inr ⟨v, .inl rfl, (Set.mem_singleton_iff.mp hw) ▸ huw⟩
    · rcases (isKernelSet_iff_forall.mp hK).2 ⟨u, hu⟩ with h1 | ⟨y, hy, huy⟩
      · exact .inl (.inr ⟨⟨u, hu⟩, h1, rfl⟩)
      · exact .inr ⟨y.val, .inr ⟨y, hy, rfl⟩, induce_adj.mp huy⟩

/-- Every tournament kernel is a singleton `{q}` whose member has no outgoing arcs (`D.IsSink q`).
-/
theorem IsTournament.isKernelSet_iff_exists_singleton [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) {K : Set V} :
    D.IsKernelSet K ↔ ∃ q : V, K = {q} ∧ D.IsSink q := by
  constructor
  · intro hK
    have hsub := hD.isIndepSet_iff_subsingleton.mp hK.isIndepSet
    rcases hsub.eq_empty_or_singleton with rfl | ⟨q, rfl⟩
    · exact ((not_isEmpty_of_nonempty V) (isKernelSet_empty_iff.mp hK)).elim
    · refine ⟨q, rfl, fun w hqw ↦ ?_⟩
      rcases (isKernelSet_iff_forall.mp hK).2 w with hwq | ⟨v, hv, hwv⟩
      · rw [Set.mem_singleton_iff.mp hwq] at hqw; exact hD.isLoopless q hqw
      · rw [Set.mem_singleton_iff.mp hv] at hwv; exact hD.isOriented.not_adj_symm hqw hwv
  · rintro ⟨q, rfl, hq⟩
    refine isKernelSet_iff_sdiff.mpr ⟨hD.isLoopless.isIndepSet_singleton q, fun u hu ↦ ?_⟩
    exact ⟨q, rfl, (hD.adj_or_adj hu).resolve_right (hq u)⟩

/-- The cyclic `3`-tournament `cycTournamentFinThree` has no kernel. -/
theorem not_exists_isKernelSet_cycTournamentFinThree :
    ¬ ∃ K : Set (Fin 3), cycTournamentFinThree.IsKernelSet K := by
  rintro ⟨K, hK⟩
  obtain ⟨q, -, hq⟩ := isTournament_cycTournamentFinThree.isKernelSet_iff_exists_singleton.mp hK
  fin_cases q
  · exact hq 1 (by decide)
  · exact hq 2 (by decide)
  · exact hq 0 (by decide)

/-- A digraph `D` is kernel-perfect if every induced subdigraph `D.induce S` possesses a kernel. -/
def IsKernelPerfect (D : Digraph V) : Prop :=
  ∀ S : Set V, ∃ K : Set S, (D.induce S).IsKernelSet K

lemma isKernelPerfect_def (D : Digraph V) :
    D.IsKernelPerfect = ∀ S : Set V, ∃ K : Set S, (D.induce S).IsKernelSet K := rfl

@[grind =] theorem isKernelPerfect_iff {D : Digraph V} :
    D.IsKernelPerfect ↔ ∀ S : Set V, ∃ K : Set S, (D.induce S).IsKernelSet K := .rfl

/-- Every kernel-perfect digraph possesses a kernel on the whole vertex set. -/
theorem IsKernelPerfect.exists_isKernelSet {D : Digraph V} (h : D.IsKernelPerfect) :
    ∃ K : Set V, D.IsKernelSet K := by
  obtain ⟨K, hK⟩ := h Set.univ
  exact ⟨D.isoInduceUniv '' K, (D.isoInduceUniv.isKernelSet_image_iff).mpr hK⟩

/-- Every kernel-perfect digraph is loopless. -/
theorem IsKernelPerfect.isLoopless {D : Digraph V} (h : D.IsKernelPerfect) : D.IsLoopless := by
  intro v hv
  obtain ⟨K, hK⟩ := h {v}
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  obtain ⟨x, hx⟩ := hK.nonempty
  have hx' : v = x.val := x.property.symm
  rw [hx'] at hv
  exact hK.isIndepSet.not_adj_self hx (induce_adj.mpr hv)

/-- Kernel-perfection is hereditary under induced subdigraphs. -/
theorem IsKernelPerfect.induce {D : Digraph V} (h : D.IsKernelPerfect) (S : Set V) :
    (D.induce S).IsKernelPerfect := fun T ↦ by
  obtain ⟨K, hK⟩ := h (Subtype.val '' T)
  let φ : ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) := D.isoInduceInduce S T
  exact ⟨φ.symm '' K, (Iso.isKernelSet_image_iff (φ := φ.symm)).mpr hK⟩

/-- Digraph isomorphisms preserve and reflect kernel-perfection. -/
theorem Iso.isKernelPerfect_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsKernelPerfect ↔ E.IsKernelPerfect := by
  refine ⟨fun hD T ↦ ?_, fun hE S ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hD (φ.symm '' T)
    let ψ : (E.induce T).Iso (D.induce (φ.symm '' T)) :=
      Iso.induceImage (D := E) (E := D) φ.symm T
    exact ⟨ψ.symm '' K, (Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK⟩
  · obtain ⟨K, hK⟩ := hE (φ '' S)
    let ψ : (D.induce S).Iso (E.induce (φ '' S)) := φ.induceImage S
    exact ⟨ψ.symm '' K, (Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK⟩

/-- Every finite acyclic digraph has a kernel. -/
theorem IsAcyclic.exists_isKernelSet [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ K : Set V, D.IsKernelSet K := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V D with
  | ind n ih =>
    by_cases hem : IsEmpty V
    · exact ⟨∅, isKernelSet_empty_iff.mpr hem⟩
    · rw [not_isEmpty_iff] at hem
      obtain ⟨v, hv⟩ := hD.exists_isSink
      let U : Set V := (D.closedInNeighborSet {v})ᶜ
      have hvU : v ∉ U := by
        simp only [U, Set.mem_compl_iff, not_not, closedInNeighborSet_singleton_eq]
        exact D.self_mem_closedInNeighborhood v
      have hcard : Nat.card U < n := by
        subst hn
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hU ↦ hvU (hU ▸ Set.mem_univ v))
      obtain ⟨K_U, hK_U⟩ := ih (Nat.card U) hcard (hD.induce U) rfl
      exact ⟨insert v (Subtype.val '' K_U), hK_U.insert_isSink (hD.isLoopless v) hv⟩

/-- Every finite acyclic digraph is kernel-perfect. -/
theorem IsAcyclic.isKernelPerfect [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsKernelPerfect := fun S ↦ (hD.induce S).exists_isKernelSet

/-- Every independent set induces a kernel-perfect digraph (`Set.univ` is a kernel of every
induced subset). -/
theorem IsIndepSet.isKernelPerfect_induce {D : Digraph V} {I : Set V} (hI : D.IsIndepSet I) :
    (D.induce I).IsKernelPerfect := fun _ ↦ by
  refine ⟨Set.univ, isKernelSet_iff_sdiff.mpr ⟨?_, fun u hu ↦ (hu (Set.mem_univ u)).elim⟩⟩
  intro x _ y _ hadj
  exact hI x.val.property y.val.property (induce_adj.mp (induce_adj.mp hadj))

/-- A vertex subset `P : Set V` is a kernel-perfect set in `D` if `D.induce P` is kernel-perfect.
-/
def IsKernelPerfectSet (D : Digraph V) (P : Set V) : Prop :=
  (D.induce P).IsKernelPerfect

lemma isKernelPerfectSet_def (D : Digraph V) (P : Set V) :
    D.IsKernelPerfectSet P = (D.induce P).IsKernelPerfect := rfl

@[grind =] theorem isKernelPerfectSet_iff {D : Digraph V} {P : Set V} :
    D.IsKernelPerfectSet P ↔ (D.induce P).IsKernelPerfect := .rfl

@[simp] theorem isKernelPerfectSet_univ_iff {D : Digraph V} :
    D.IsKernelPerfectSet Set.univ ↔ D.IsKernelPerfect :=
  D.isoInduceUniv.isKernelPerfect_iff

@[simp] theorem isKernelPerfectSet_empty (D : Digraph V) : D.IsKernelPerfectSet ∅ := fun _ ↦
  ⟨∅, isKernelSet_empty_iff.mpr ⟨fun x ↦ isEmptyElim x.val⟩⟩

/-- Subsets of kernel-perfect sets are kernel-perfect. -/
theorem IsKernelPerfectSet.mono {D : Digraph V} {P₁ P₂ : Set V} (hsub : P₁ ⊆ P₂)
    (h : D.IsKernelPerfectSet P₂) : D.IsKernelPerfectSet P₁ := by
  let φ : (D.induce P₁).Iso ((D.induce P₂).induce {x : P₂ | x.val ∈ P₁}) :=
    { toFun := fun x ↦ ⟨⟨x.val, hsub x.property⟩, x.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp only [induce_adj]; rfl }
  exact φ.isKernelPerfect_iff.mpr (h.induce _)

/-- No vertex belonging to a kernel-perfect set `P` in `D` has a self-loop. -/
theorem IsKernelPerfectSet.not_adj_self {D : Digraph V} {P : Set V} (h : D.IsKernelPerfectSet P)
    {v : V} (hv : v ∈ P) : ¬ D.Adj v v :=
  induce_adj.not.mp (h.isLoopless ⟨v, hv⟩)

/-- Every independent set in `D` is a kernel-perfect set in `D`. -/
theorem IsIndepSet.isKernelPerfectSet {D : Digraph V} {I : Set V} (h : D.IsIndepSet I) :
    D.IsKernelPerfectSet I := h.isKernelPerfect_induce

/-- On a finite vertex type, every vertex set inducing an acyclic subdigraph is kernel-perfect. -/
theorem IsAcyclic.isKernelPerfectSet_induce [Finite V] {D : Digraph V} {P : Set V}
    (h : (D.induce P).IsAcyclic) : D.IsKernelPerfectSet P := h.isKernelPerfect

/-- Every kernel-perfect set `P` in `D` admits a kernel in the induced subdigraph `D.induce P`. -/
theorem IsKernelPerfectSet.exists_isKernelSet {D : Digraph V} {P : Set V}
    (h : D.IsKernelPerfectSet P) : ∃ K : Set P, (D.induce P).IsKernelSet K :=
  IsKernelPerfect.exists_isKernelSet h

/-- Adjoining a vertex `v` with no loop and no out-neighbors in `P` to a kernel-perfect set `P`
preserves kernel-perfection. -/
theorem IsKernelPerfectSet.insert_no_outAdj {D : Digraph V} {P : Set V}
    (hP : D.IsKernelPerfectSet P) {v : V} (hv_loop : ¬ D.Adj v v)
    (hno : ∀ w ∈ P, ¬ D.Adj v w) : D.IsKernelPerfectSet (insert v P) := by
  intro T
  by_cases hvT : v ∈ Subtype.val '' T
  · obtain ⟨vT, hvT_mem, hvT_val⟩ := hvT
    have hv_ins : (⟨v, Set.mem_insert v P⟩ : ↑(insert v P)) ∈ T := by
      have heq : vT = ⟨v, Set.mem_insert v P⟩ := Subtype.ext hvT_val
      exact heq ▸ hvT_mem
    let v₀ : T := ⟨⟨v, Set.mem_insert v P⟩, hv_ins⟩
    have hv₀_loop : ¬ ((D.induce (insert v P)).induce T).Adj v₀ v₀ := by
      simpa only [induce_adj] using hv_loop
    have hv₀_sink : ((D.induce (insert v P)).induce T).IsSink v₀ := by
      intro x hx
      rw [induce_adj, induce_adj] at hx
      rcases x.val.property with hxEq | hxP
      · rw [hxEq] at hx; exact hv_loop hx
      · exact hno x.val.val hxP hx
    let U : Set T := (((D.induce (insert v P)).induce T).closedInNeighborSet {v₀})ᶜ
    have hU_sub : Subtype.val '' (Subtype.val '' U) ⊆ P := by
      rintro z ⟨⟨y, hyP⟩, ⟨⟨⟨w, hw⟩, hwT⟩, hwU, hwy⟩, hyz⟩
      have hne : w ≠ v := fun h ↦ hwU (by
        have heq : (⟨⟨w, hw⟩, hwT⟩ : T) = v₀ := Subtype.ext (Subtype.ext h)
        rw [heq, mem_closedInNeighborSet_iff]; exact .inl rfl)
      have hz_eq : z = w := hyz.symm.trans (congrArg Subtype.val hwy.symm)
      subst hz_eq
      exact hw.resolve_left hne
    have hU_kp : D.IsKernelPerfectSet (Subtype.val '' (Subtype.val '' U)) := hP.mono hU_sub
    let ψ : (((D.induce (insert v P)).induce T).induce U).Iso
        (D.induce (Subtype.val '' (Subtype.val '' U))) :=
      ((D.induce (insert v P)).isoInduceInduce T U).trans
        (D.isoInduceInduce (insert v P) (Subtype.val '' U))
    obtain ⟨K_U, hK_U⟩ := hU_kp.exists_isKernelSet
    exact ⟨insert v₀ (Subtype.val '' (ψ.symm '' K_U)),
      ((Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK_U).insert_isSink hv₀_loop hv₀_sink⟩
  · have hT_sub : Subtype.val '' T ⊆ P := by
      rintro z ⟨x, hxT, rfl⟩
      exact x.property.resolve_left fun hzx ↦ hvT ⟨x, hxT, hzx⟩
    have hT_kp : D.IsKernelPerfectSet (Subtype.val '' T) := hP.mono hT_sub
    let ψ : ((D.induce (insert v P)).induce T).Iso (D.induce (Subtype.val '' T)) :=
      D.isoInduceInduce (insert v P) T
    obtain ⟨K_T, hK_T⟩ := hT_kp.exists_isKernelSet
    exact ⟨ψ.symm '' K_T, (Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK_T⟩

theorem Iso.isKernelPerfectSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {P : Set V} : E.IsKernelPerfectSet (φ '' P) ↔ D.IsKernelPerfectSet P :=
  (φ.induceImage P).isKernelPerfect_iff.symm

/-- `T : Set S` is kernel-perfect in `D.induce S` if and only if `Subtype.val '' T` is
kernel-perfect in `D`. -/
theorem IsKernelPerfectSet.induce_iff {D : Digraph V} {S : Set V} {T : Set S} :
    (D.induce S).IsKernelPerfectSet T ↔ D.IsKernelPerfectSet (Subtype.val '' T) :=
  isKernelPerfectSet_iff.trans (D.isoInduceInduce S T).isKernelPerfect_iff

/-- Preimage of a kernel-perfect subset under `Subtype.val` into `D.induce S` is kernel-perfect. -/
theorem IsKernelPerfectSet.preimage_val {D : Digraph V} {P : Set V} (hP : D.IsKernelPerfectSet P)
    (S : Set V) : (D.induce S).IsKernelPerfectSet (Subtype.val ⁻¹' P) :=
  IsKernelPerfectSet.induce_iff.mpr (hP.mono (Set.image_preimage_subset Subtype.val P))

end Kernels

/-! ### 2. Richardson's Theorem and Bipartite Unions -/

section RichardsonAndBipartite
variable {V : Type*}

/-- Any directed walk along `Q` that is not a simple path splits off a positive-length closed
subwalk strictly decreasing the residual walk length. -/
private theorem exists_shorter_and_closed_of_not_isPath {Q : V → V → Type*} {s t : V}
    (q : ArrowWalk Q s t) (hq : ¬ ArrowWalk.IsPath q) :
    ∃ (p' : ArrowWalk Q s t) (x : V) (c : ArrowWalk Q x x),
      0 < ArrowWalk.length c ∧ ArrowWalk.length p' + ArrowWalk.length c = ArrowWalk.length q := by
  let _ : Quiver V := ⟨Q⟩
  induction q with
  | nil => exact (hq (ArrowWalk.isPath_nil s)).elim
  | @cons z w q e ih =>
    by_cases hq' : ArrowWalk.IsPath q
    · have hzw : w ∈ ArrowWalk.vertices q := by
        rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.nodup_append] at hq
        by_contra hw
        exact hq ⟨(ArrowWalk.isPath_def q).mp hq', List.nodup_singleton w, fun a ha b hb hab ↦
          hw ((List.mem_singleton.mp hb ▸ hab) ▸ ha)⟩
      obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ s z q w hzw
      have hp' : q = ArrowWalk.comp (Q := Q) p₁ p₂ := hp
      have hlen : ArrowWalk.length p₁ + ArrowWalk.length p₂ = ArrowWalk.length q := by
        rw [hp']
        exact (@Quiver.Path.length_comp V ⟨Q⟩ _ _ p₁ _ p₂).symm
      refine ⟨p₁, w, ArrowWalk.cons p₂ e, ?_, ?_⟩
      · change 0 < ArrowWalk.length p₂ + 1
        omega
      · change ArrowWalk.length p₁ + (ArrowWalk.length p₂ + 1) = ArrowWalk.length q + 1
        omega
    · obtain ⟨p', x, c, hcpos, hlen⟩ := ih hq'
      exact ⟨ArrowWalk.cons p' e, x, c, hcpos, by
        change (ArrowWalk.length p' + 1) + ArrowWalk.length c = ArrowWalk.length q + 1
        omega⟩

/-- If every directed cycle of `D` has even length, then every closed directed walk in `D` has
even length. -/
theorem even_length_of_forall_isCycle_even {D : Digraph V}
    (heven : ∀ s : V, ∀ c : ArrowWalk D.AdjHom s s, ArrowWalk.IsCycle c → Even (ArrowWalk.length c))
    {v : V} (p : ArrowWalk D.AdjHom v v) : Even (ArrowWalk.length p) := by
  induction hn : ArrowWalk.length p using Nat.strong_induction_on generalizing v p with
  | ind n ih =>
    cases p with
    | nil =>
      rw [← hn]
      exact ⟨0, rfl⟩
    | @cons w _ q e =>
      by_cases hq : ArrowWalk.IsPath (Q := D.AdjHom) q
      · rw [← hn]
        exact heven v (ArrowWalk.cons q e) (ArrowWalk.IsPath.isCycle_cons hq e)
      · obtain ⟨q', x, c, hcpos, hlen⟩ := exists_shorter_and_closed_of_not_isPath q hq
        have h1 : ArrowWalk.length (ArrowWalk.cons q' e) < n := by
          subst hn
          change ArrowWalk.length q' + 1 < ArrowWalk.length q + 1
          omega
        have h2 : ArrowWalk.length c < n := by
          subst hn
          change ArrowWalk.length c < ArrowWalk.length q + 1
          omega
        have he1 : Even (ArrowWalk.length (ArrowWalk.cons q' e)) := ih _ h1 _ rfl
        have he2 : Even (ArrowWalk.length c) := ih _ h2 c rfl
        have hsum : ArrowWalk.length (ArrowWalk.cons (Q := D.AdjHom) q e) =
            ArrowWalk.length (ArrowWalk.cons q' e) + ArrowWalk.length c := by
          change ArrowWalk.length q + 1 = (ArrowWalk.length q' + 1) + ArrowWalk.length c
          omega
        rw [← hn, hsum]
        exact he1.add he2

private theorem even_length_of_hom_injective {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Hom E) (hφ : Injective φ)
    (heven : ∀ s : W, ∀ c : ArrowWalk E.AdjHom s s,
      ArrowWalk.IsCycle c → Even (ArrowWalk.length c)) :
    ∀ s : V, ∀ c : ArrowWalk D.AdjHom s s, ArrowWalk.IsCycle c → Even (ArrowWalk.length c) := by
  intro s c hc
  have hmap : ArrowWalk.IsCycle (φ.mapArrowWalk c) := by
    rw [ArrowWalk.isCycle_def] at hc ⊢
    refine ⟨?_, ?_⟩
    · rw [φ.length_mapArrowWalk]
      exact hc.1
    · rw [φ.vertices_mapArrowWalk, ← List.map_tail]
      exact hc.2.map hφ
  simpa [φ.length_mapArrowWalk] using heven (φ s) (φ.mapArrowWalk c) hmap

/-- In a nonempty strongly connected digraph whose directed cycles all have even length, fixing
a root `r` and taking all vertices reachable from `r` by even-length walks yields a kernel. -/
theorem exists_isKernelSet_of_isStronglyConnected_of_forall_isCycle_even [Nonempty V]
    {D : Digraph V} (hsc : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩)
    (heven : ∀ s : V, ∀ c : ArrowWalk D.AdjHom s s,
      ArrowWalk.IsCycle c → Even (ArrowWalk.length c)) :
    ∃ K : Set V, D.IsKernelSet K := by
  let r : V := Classical.arbitrary V
  let K : Set V := {u : V | ∃ p : ArrowWalk D.AdjHom r u, Even (ArrowWalk.length p)}
  have hparity : ∀ {u : V} (p q : ArrowWalk D.AdjHom r u),
      Even (ArrowWalk.length p) ↔ Even (ArrowWalk.length q) := by
    intro u p q
    obtain ⟨back⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr ((isStronglyConnected_iff.mp hsc) u r)
    have hp := even_length_of_forall_isCycle_even heven (ArrowWalk.comp p back)
    have hq := even_length_of_forall_isCycle_even heven (ArrowWalk.comp q back)
    have hlenp : ArrowWalk.length (ArrowWalk.comp p back) =
        ArrowWalk.length p + ArrowWalk.length back :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ p _ back
    have hlenq : ArrowWalk.length (ArrowWalk.comp q back) =
        ArrowWalk.length q + ArrowWalk.length back :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ _ _ q _ back
    rw [hlenp, Nat.even_add] at hp
    rw [hlenq, Nat.even_add] at hq
    exact hp.trans hq.symm
  refine ⟨K, isKernelSet_iff_forall.mpr ⟨fun u ⟨p, hp⟩ v ⟨q, hq⟩ huv ↦ ?_, fun u ↦ ?_⟩⟩
  · have hev : Even (ArrowWalk.length (ArrowWalk.cons p ⟨huv⟩)) :=
      (hparity (ArrowWalk.cons p ⟨huv⟩) q).mpr hq
    change Even (ArrowWalk.length p + 1) at hev
    rw [Nat.even_add_one] at hev
    exact hev hp
  · by_cases hu : u ∈ K
    · exact .inl hu
    · have hreach : ReflTransGen D.Adj u r := (isStronglyConnected_iff.mp hsc) u r
      rcases ReflTransGen.cases_head hreach with rfl | ⟨w, huw, _⟩
      · exact (hu ⟨ArrowWalk.nil _, by change Even 0; decide⟩).elim
      · obtain ⟨pu⟩ :=
          nonempty_arrowWalk_iff_reflTransGen.mpr ((isStronglyConnected_iff.mp hsc) r u)
        have hodd : Odd (ArrowWalk.length pu) := Nat.not_even_iff_odd.mp fun hev ↦ hu ⟨pu, hev⟩
        exact .inr ⟨w, ⟨ArrowWalk.cons pu ⟨huw⟩, by
          change Even (ArrowWalk.length pu + 1)
          exact hodd.add_one⟩, huw⟩

/-- **Richardson's Theorem (1946)**: every finite digraph having no directed cycle of odd length
admits a kernel. -/
theorem exists_isKernelSet_of_forall_isCycle_even [Finite V] {D : Digraph V}
    (heven : ∀ s : V, ∀ c : ArrowWalk D.AdjHom s s,
      ArrowWalk.IsCycle c → Even (ArrowWalk.length c)) :
    ∃ K : Set V, D.IsKernelSet K := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V D with
  | ind n ih =>
    by_cases hem : IsEmpty V
    · exact ⟨∅, isKernelSet_empty_iff.mpr hem⟩
    · rw [not_isEmpty_iff] at hem
      obtain ⟨v₀⟩ := hem
      obtain ⟨S, hS_sink, -⟩ := D.exists_isSink_le (D.toSCC v₀)
      let φS : (D.induce S.carrier).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
      have hevenS := even_length_of_hom_injective φS Subtype.val_injective heven
      have : Nonempty S.carrier := ⟨⟨_, S.carrier_nonempty.some_mem⟩⟩
      obtain ⟨KS, hKS⟩ := exists_isKernelSet_of_isStronglyConnected_of_forall_isCycle_even
        (isStronglyConnected_iff_quiver.mp (isStronglyConnected_induce_scc S)) hevenS
      let K₁ : Set V := Subtype.val '' KS
      let U : Set V := (D.closedInNeighborSet K₁)ᶜ
      have hSU : Disjoint S.carrier U := by
        refine Set.disjoint_left.mpr fun x hxS hxU ↦ hxU ?_
        rw [mem_closedInNeighborSet_iff]
        rcases (isKernelSet_iff_forall.mp hKS).2 ⟨x, hxS⟩ with hxK | ⟨y, hyK, hxy⟩
        · exact .inl ⟨⟨x, hxS⟩, hxK, rfl⟩
        · exact .inr ⟨y.val, ⟨y, hyK, rfl⟩, induce_adj.mp hxy⟩
      have hcard : Nat.card U < n := by
        subst hn
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        obtain ⟨k₀, hk₀⟩ := hKS.nonempty
        have hk₁ : k₀.val ∉ U := fun h ↦ Set.disjoint_left.mp hSU k₀.property h
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hU ↦ hk₁ (hU ▸ Set.mem_univ k₀.val))
      let φU : (D.induce U).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
      have hevenU := even_length_of_hom_injective φU Subtype.val_injective heven
      obtain ⟨KU, hKU⟩ := ih (Nat.card U) hcard hevenU rfl
      refine ⟨K₁ ∪ Subtype.val '' KU, isKernelSet_iff_forall.mpr ⟨?_, fun u ↦ ?_⟩⟩
      · intro x hx y hy hxy
        rcases hx with hx₁ | ⟨x', hx', rfl⟩ <;> rcases hy with hy₁ | ⟨y', hy', rfl⟩
        · exact (IsIndepSet.induce_iff.mp hKS.isIndepSet) hx₁ hy₁ hxy
        · obtain ⟨x₀, -, rfl⟩ := hx₁
          exact Set.disjoint_left.mp hSU (hS_sink.mem_carrier_of_adj x₀.property hxy) y'.property
        · exact x'.property (mem_closedInNeighborSet_iff.mpr (.inr ⟨y, hy₁, hxy⟩))
        · exact (IsIndepSet.induce_iff.mp hKU.isIndepSet) ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩ hxy
      · by_cases hu : u ∈ D.closedInNeighborSet K₁
        · rw [mem_closedInNeighborSet_iff] at hu
          rcases hu with hu₁ | ⟨v, hv, huv⟩
          · exact .inl (.inl hu₁)
          · exact .inr ⟨v, .inl hv, huv⟩
        · rcases (isKernelSet_iff_forall.mp hKU).2 ⟨u, hu⟩ with huU | ⟨y, hy, huy⟩
          · exact .inl (.inr ⟨⟨u, hu⟩, huU, rfl⟩)
          · exact .inr ⟨y.val, .inr ⟨y, hy, rfl⟩, induce_adj.mp huy⟩

/-- **Richardson's Theorem (hereditary form)**: every finite digraph without odd directed cycles
is kernel-perfect. -/
theorem isKernelPerfect_of_forall_isCycle_even [Finite V] {D : Digraph V}
    (heven : ∀ s : V, ∀ c : ArrowWalk D.AdjHom s s,
      ArrowWalk.IsCycle c → Even (ArrowWalk.length c)) :
    D.IsKernelPerfect := fun S ↦ by
  let φ : (D.induce S).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
  exact exists_isKernelSet_of_forall_isCycle_even
    (even_length_of_hom_injective φ Subtype.val_injective heven)

private theorem even_closed_walk_of_two_coloring {D : Digraph V} (g : V → Bool)
    (hg : ∀ ⦃u v : V⦄, D.Adj u v → g u ≠ g v) {s : V} (p : ArrowWalk D.AdjHom s s) :
    Even (ArrowWalk.length p) := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  have hcongr : ∀ {a b : V} (w : ArrowWalk D.AdjHom a b),
      Even (ArrowWalk.length w) ↔ (g a = g b) := by
    intro a b w
    induction w with
    | nil =>
      change Even 0 ↔ g a = g a
      exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl⟩⟩
    | @cons x y q e ih =>
      have he : g x ≠ g y := hg e.down
      change Even (ArrowWalk.length q + 1) ↔ (g a = g y)
      rw [Nat.even_add_one, ih]
      revert he
      cases g a <;> cases g x <;> cases g y <;> simp
  exact (hcongr p).mpr rfl

/-- The union of any two independent sets in a finite digraph is a kernel-perfect set. -/
theorem isKernelPerfectSet_union_of_isIndepSet [Finite V] {D : Digraph V} {I₁ I₂ : Set V}
    (h₁ : D.IsIndepSet I₁) (h₂ : D.IsIndepSet I₂) : D.IsKernelPerfectSet (I₁ ∪ I₂) := by
  classical
  refine isKernelPerfect_of_forall_isCycle_even fun s c _ ↦
    even_closed_walk_of_two_coloring (fun x ↦ decide (x.val ∈ I₁)) (fun u v huv ↦ ?_) c
  rw [induce_adj] at huv
  by_cases hu : u.val ∈ I₁ <;> by_cases hv : v.val ∈ I₁
  · exact (h₁ hu hv huv).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (h₂ (u.property.resolve_left hu) (v.property.resolve_left hv) huv).elim

end RichardsonAndBipartite

end Digraph

namespace SimpleGraph

/-- Every finite loopless digraph whose underlying simple graph is bipartite is kernel-perfect. -/
theorem IsBipartite.isKernelPerfect_of_isLoopless {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (hbip : D.toSimpleGraphInclusive.IsBipartite) : D.IsKernelPerfect := by
  obtain ⟨c⟩ := hbip
  classical
  exact Digraph.isKernelPerfect_of_forall_isCycle_even fun s p _ ↦
    Digraph.even_closed_walk_of_two_coloring (fun v ↦ decide ((c v).val = 0)) (fun u v huv ↦ by
      have hne : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (c.valid ⟨hD.ne_of_adj huv, .inl huv⟩)
      have hu : (c u).val < 2 := (c u).isLt
      have hv : (c v).val < 2 := (c v).isLt
      simp only [ne_eq, decide_eq_decide]
      omega) p

end SimpleGraph

namespace Digraph

/-! ### 3. Kernel-Perfect Quasi-Kernel Localization -/

section KernelPerfectQuasiKernel
variable {V : Type*}

/-- **Kernel-perfect localization lemma**: in any finite loopless digraph
`D`, every kernel-perfect set `P` admits a quasi-kernel `Q` of `D` such that
`P ⊆ D.closedInNeighborSet Q` and `Disjoint Q (D.openInNeighborSet P)`. -/
theorem IsLoopless.exists_isQuasiKernel_of_isKernelPerfectSet [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {P : Set V} (hP : D.IsKernelPerfectSet P) :
    ∃ Q : Set V, D.IsQuasiKernel Q ∧ P ⊆ D.closedInNeighborSet Q ∧
      Disjoint Q (D.openInNeighborSet P) := by
  classical
  cases nonempty_fintype V
  let U₀ : Set V := (D.openInNeighborSet P)ᶜ
  let D' : Digraph U₀ := D.induce U₀
  have hPU₀ : P ⊆ U₀ := Set.subset_compl_iff_disjoint_right.mpr (D.disjoint_openInNeighborSet P)
  let P₀ : Set U₀ := Subtype.val ⁻¹' P
  have hP₀_kp : D'.IsKernelPerfectSet P₀ := by
    let φ : (D'.induce P₀).Iso (D.induce P) :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, hPU₀ y.property⟩, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro _ _; dsimp only [D']; simp only [induce_adj]; rfl }
    exact φ.isKernelPerfect_iff.mpr hP
  let family : Finset (Finset U₀) :=
    Finset.univ.filter fun F ↦ P₀ ⊆ (F : Set U₀) ∧ D'.IsKernelPerfectSet (F : Set U₀)
  have hfam : family.Nonempty := by
    obtain ⟨F₀, hF₀⟩ := P₀.toFinite.exists_finset_coe
    exact ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₀ ▸ Set.Subset.rfl, hF₀ ▸ hP₀_kp⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image family Finset.card hfam
  rw [Finset.mem_filter] at hF
  rcases hF with ⟨-, hsubF, hkpF⟩
  have hcovF : D'.closedInNeighborSet (F : Set U₀) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    by_contra hx
    have hno : ∀ w ∈ (F : Set U₀), ¬ D'.Adj x w := fun w hw hxw ↦
      hx (mem_closedInNeighborSet_iff.mpr (.inr ⟨w, hw, hxw⟩))
    have hxF : x ∉ F := fun h ↦ hx (mem_closedInNeighborSet_iff.mpr (.inl h))
    have hkp_ins : D'.IsKernelPerfectSet (insert x F : Finset U₀) := by
      rw [Finset.coe_insert]
      exact hkpF.insert_no_outAdj (induce_adj.not.mpr (hD x.val)) hno
    have hmem_ins : insert x F ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsubF.trans (by simp [Finset.coe_insert]), hkp_ins⟩
    have hcard_lt : F.card < (insert x F).card := by simp [Finset.card_insert_of_notMem hxF]
    exact (Nat.not_lt_of_ge (hmax (insert x F) hmem_ins)) hcard_lt
  obtain ⟨Q_F, hQ_F⟩ := hkpF.exists_isKernelSet
  let Q : Set V := Subtype.val '' (Subtype.val '' Q_F)
  have hQF_sub : Q ⊆ U₀ := by
    rintro _ ⟨x, ⟨_, -, _⟩, rfl⟩
    exact x.property
  have hPF_mem : ∀ z ∈ (F : Set U₀), z.val ∈ D.closedInNeighborSet Q := fun z hz ↦ by
    rcases (isKernelSet_iff_forall.mp hQ_F).2 ⟨z, hz⟩ with hzQ | ⟨w, hwQ, hzw⟩
    · exact mem_closedInNeighborSet_iff.mpr (.inl ⟨z, ⟨⟨z, hz⟩, hzQ, rfl⟩, rfl⟩)
    · exact mem_closedInNeighborSet_iff.mpr
        (.inr ⟨w.val.val, ⟨w.val, ⟨w, hwQ, rfl⟩, rfl⟩, induce_adj.mp (induce_adj.mp hzw)⟩)
  refine ⟨Q, isQuasiKernel_iff_forall.mpr ⟨?_, fun u ↦ ?_⟩, fun p hp ↦ ?_,
    Set.disjoint_left.mpr fun q hq hqN ↦ hQF_sub hq hqN⟩
  · have hQ_F_indep : D'.IsIndepSet (Subtype.val '' Q_F) :=
      IsIndepSet.induce_iff.mp hQ_F.isIndepSet
    exact IsIndepSet.induce_iff.mp hQ_F_indep
  · by_cases hu : u ∈ U₀
    · have hu_mem := hcovF ▸ Set.mem_univ (⟨u, hu⟩ : U₀)
      rw [mem_closedInNeighborSet_iff] at hu_mem
      rcases hu_mem with huF | ⟨z, hzF, huz⟩
      · have hzu := hPF_mem ⟨u, hu⟩ huF
        rw [mem_closedInNeighborSet_iff] at hzu
        dsimp only at hzu
        exact hzu.imp id .inl
      · have hzQ := hPF_mem z hzF
        rw [mem_closedInNeighborSet_iff] at hzQ
        rcases hzQ with hzQ' | ⟨w, hwQ, hzw⟩
        · exact .inr (.inl ⟨z.val, hzQ', induce_adj.mp huz⟩)
        · exact .inr (.inr ⟨z.val, induce_adj.mp huz, w, hwQ, hzw⟩)
    · simp only [U₀, Set.mem_compl_iff, not_not, mem_openInNeighborSet_iff] at hu
      obtain ⟨-, p, hpP, hup⟩ := hu
      have hpF : (⟨p, hPU₀ hpP⟩ : U₀) ∈ (F : Set U₀) := hsubF hpP
      have hpQ := hPF_mem ⟨p, hPU₀ hpP⟩ hpF
      rw [mem_closedInNeighborSet_iff] at hpQ
      rcases hpQ with hpQ' | ⟨w, hwQ, hpw⟩
      · exact .inr (.inl ⟨p, hpQ', hup⟩)
      · exact .inr (.inr ⟨p, hup, w, hwQ, hpw⟩)
  · exact hPF_mem ⟨p, hPU₀ hp⟩ (hsubF hp)

end KernelPerfectQuasiKernel

/-! ### 4. Domain-Authentic Witnesses and Boundaries -/

section Witnesses

/-- Non-acyclic kernel-perfect witness on `Fin 4`: the directed `4`-cycle is loopless, not
acyclic, bipartite, and kernel-perfect. -/
theorem exists_fin_four_cycle_isKernelPerfect :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ ¬ D.IsAcyclic ∧ D.IsKernelPerfect := by
  let D : Digraph (Fin 4) := ⟨fun u v ↦ (u.val + 1) % 4 = v.val⟩
  have hloop : D.IsLoopless := fun v hv ↦ by fin_cases v <;> simp [D] at hv
  have hnot_acyc : ¬ D.IsAcyclic := fun ha ↦ ha 0 <|
    (((TransGen.single (by decide : D.Adj 0 1)).tail (by decide : D.Adj 1 2)).tail
      (by decide : D.Adj 2 3)).tail (by decide : D.Adj 3 0)
  have hbip : D.toSimpleGraphInclusive.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u : Fin 4 ↦ ⟨u.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      fun {u v} huv hEq ↦ ?_⟩
    rcases huv.2 with h | h <;> fin_cases u <;> fin_cases v <;> simp_all [D]
  exact ⟨D, hloop, hnot_acyc, hbip.isKernelPerfect_of_isLoopless hloop⟩

/-- The cyclic `3`-tournament `cycTournamentFinThree` is a loopless tournament that is not
kernel-perfect. -/
theorem not_isKernelPerfect_cycTournamentFinThree : ¬ cycTournamentFinThree.IsKernelPerfect :=
  fun h ↦ not_exists_isKernelSet_cycTournamentFinThree h.exists_isKernelSet

/-- Sharpness of looplessness: a single vertex with a self-loop is not kernel-perfect. -/
theorem exists_fin_one_not_isLoopless_not_isKernelPerfect :
    ∃ D : Digraph (Fin 1), ¬ D.IsLoopless ∧ ¬ D.IsKernelPerfect :=
  ⟨⊤, fun h ↦ h 0 trivial, fun h ↦ h.isLoopless 0 trivial⟩

end Witnesses

end Digraph

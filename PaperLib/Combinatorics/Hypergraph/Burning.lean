module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.Hypergraph.Component

import PaperLib.Combinatorics.Hypergraph.ListColoring

/-!
# Hypergraph Burning, Lazy Burning, and Levi Incidence Zero Forcing

This module develops lazy hypergraph burning (`Hypergraph.lazyBurnStep`,
`Hypergraph.lazyBurnClosure`, `Hypergraph.IsLazyBurningSet`, `Hypergraph.lazyBurningNumber`),
round-by-round hypergraph burning (`Hypergraph.nonSingletonBurnStep`, `Hypergraph.burnRoundSet`,
`Hypergraph.IsBurningSeq`, `Hypergraph.burningNumber`), the fundamental inequality
`Hypergraph.lazyBurningNumber_le_burningNumber`, the characterization of lazy burning sets as zero
forcing sets of the Levi incidence graph `H.leviGraph` via `Hypergraph.leviLift`, connected
component decomposition of lazy burning, exact values on single-full-edge, `2`-uniform, and
edgeless hypergraphs, and concrete `[Nontrivial]` separation witnesses.

## Main declarations

- **Lazy hypergraph burning**: `Hypergraph.lazyBurnStep`, `Hypergraph.lazyBurnClosure`,
  `Hypergraph.IsLazyBurningSet`, `Hypergraph.lazyBurningNumber`,
  `Hypergraph.nonSingletonBurnStep`, `Hypergraph.lazyBurnStep_iterate_order_eq_lazyBurnClosure`,
  `Hypergraph.isLazyBurningSet_iff_closure_eq`, `Hypergraph.nonSingletonBurnStep_eq_lazyBurnStep`.
- **Round-by-round hypergraph burning**: `Hypergraph.burnRoundSet`, `Hypergraph.IsBurningSeq`,
  `Hypergraph.burningNumber`, `Hypergraph.burnRoundSet_subset_lazyBurnStep_iterate`,
  `Hypergraph.IsBurningSeq.isLazyBurningSet_range`, `Hypergraph.exists_isBurningSeq_le_order`,
  `Hypergraph.exists_isBurningSeq_burningNumber`, `Hypergraph.burningNumber_le_order`,
  `Hypergraph.lazyBurningNumber_le_burningNumber`.
- **Levi incidence zero forcing**: `Hypergraph.leviLift`, `Hypergraph.ncard_leviLift`,
  `Hypergraph.zeroForcingStep_leviLift`, `Hypergraph.zeroForcingStep_iterate_leviLift`,
  `Hypergraph.isLazyBurningSet_iff_isZeroForcingSet_leviGraph`,
  `Hypergraph.zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size`.
- **Connected-component decomposition**: `Hypergraph.subset_of_mem_components_of_mem_edgeSet`,
  `Hypergraph.lazyBurnStep_inter_component`, `Hypergraph.lazyBurnClosure_inter_component`,
  `Hypergraph.isLazyBurningSet_iff_forall_mem_components`,
  `Hypergraph.lazyBurningNumber_eq_sum_components`,
  `Hypergraph.lazyBurningNumber_eq_finsum_components`.
- **Exact evaluations & witnesses**:
  `Hypergraph.lazyBurningNumber_eq_order_sub_one_of_edgeSet_eq_singleton`,
  `Hypergraph.IsConnected.lazyBurningNumber_eq_one_of_isUniform_two`,
  `Hypergraph.IsUniform.lazyBurningNumber_eq_componentCount`,
  `Hypergraph.trivialOn_lazyBurningNumber`,
  `Hypergraph.exists_lazyBurningNumber_eq_one_fin_four`,
  `Hypergraph.exists_singleton_edge_lazyBurning_fin_two`.

## References

* Aida Abiad, Pax Mallee, *Propagation processes on (hyper)graphs: where zero forcing and
  burning meet*, arXiv:2602.13149 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### 1. Lazy Hypergraph Burning -/

section LazyBurning

variable {V : Type*}

/-- One synchronous step of the lazy hypergraph burning process from `S`: a vertex becomes burned if
it already belongs to `S` or is the unique unburned vertex of some hyperedge `e ∈ E(H)`. -/
def lazyBurnStep (H : Hypergraph V) (S : Set V) : Set V :=
  S ∪ {v : V | ∃ e ∈ E(H), v ∈ e ∧ e \ {v} ⊆ S}

/-- Definitional unfolding of `Hypergraph.lazyBurnStep`. -/
lemma lazyBurnStep_def (H : Hypergraph V) (S : Set V) :
    H.lazyBurnStep S = S ∪ {v : V | ∃ e ∈ E(H), v ∈ e ∧ e \ {v} ⊆ S} := rfl

/-- Membership characterization for `Hypergraph.lazyBurnStep`. -/
@[simp, grind =]
theorem mem_lazyBurnStep {H : Hypergraph V} {S : Set V} {v : V} :
    v ∈ H.lazyBurnStep S ↔ v ∈ S ∨ ∃ e ∈ E(H), v ∈ e ∧ e \ {v} ⊆ S := Iff.rfl

/-- Every set `S` is contained in `H.lazyBurnStep S`. -/
theorem subset_lazyBurnStep (H : Hypergraph V) (S : Set V) : S ⊆ H.lazyBurnStep S :=
  fun _ hv ↦ Or.inl hv

/-- Monotonicity of `Hypergraph.lazyBurnStep`. -/
theorem lazyBurnStep_mono {H : Hypergraph V} {S T : Set V} (hST : S ⊆ T) :
    H.lazyBurnStep S ⊆ H.lazyBurnStep T := by
  intro v hv
  rcases mem_lazyBurnStep.mp hv with hvS | ⟨e, he, hve, heS⟩
  · exact mem_lazyBurnStep.mpr (Or.inl (hST hvS))
  · exact mem_lazyBurnStep.mpr (Or.inr ⟨e, he, hve, heS.trans hST⟩)

/-- If `S ⊆ V(H)`, then `H.lazyBurnStep S ⊆ V(H)`. -/
theorem lazyBurnStep_subset_vertexSet {H : Hypergraph V} {S : Set V} (hS : S ⊆ V(H)) :
    H.lazyBurnStep S ⊆ V(H) := by
  intro v hv
  rcases mem_lazyBurnStep.mp hv with hvS | ⟨e, he, hve, -⟩
  · exact hS hvS
  · exact H.mem_vertexSet_of_mem_edgeSet he hve

/-- The full vertex set `V(H)` is fixed by `Hypergraph.lazyBurnStep`. -/
@[simp]
theorem lazyBurnStep_vertexSet (H : Hypergraph V) : H.lazyBurnStep V(H) = V(H) :=
  Set.Subset.antisymm (H.lazyBurnStep_subset_vertexSet Set.Subset.rfl)
    (H.subset_lazyBurnStep V(H))

/-- In the empty hypergraph `⊥`, `lazyBurnStep` is the identity. -/
@[simp]
theorem bot_lazyBurnStep (S : Set V) : (⊥ : Hypergraph V).lazyBurnStep S = S := by
  ext v
  simp

/-- In the edgeless hypergraph `trivialOn s`, `lazyBurnStep` is the identity. -/
@[simp]
theorem trivialOn_lazyBurnStep (s S : Set V) : (trivialOn s).lazyBurnStep S = S := by
  ext v
  simp

private lemma lazyBurnStep_iterate_mono (H : Hypergraph V) (B : Set V) {m n : ℕ} (hmn : m ≤ n) :
    (H.lazyBurnStep)^[m] B ⊆ (H.lazyBurnStep)^[n] B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (H.subset_lazyBurnStep _)

private lemma lazyBurnStep_iterate_subset_vertexSet {H : Hypergraph V} {B : Set V}
    (hB : B ⊆ V(H)) (n : ℕ) : (H.lazyBurnStep)^[n] B ⊆ V(H) := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact H.lazyBurnStep_subset_vertexSet ih

/-- The **lazy burning closure** of `B` in `H`: the union of all finite iterates of
`Hypergraph.lazyBurnStep`. -/
def lazyBurnClosure (H : Hypergraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (H.lazyBurnStep)^[n] B

/-- Definitional unfolding of `Hypergraph.lazyBurnClosure`. -/
lemma lazyBurnClosure_def (H : Hypergraph V) (B : Set V) :
    H.lazyBurnClosure B = ⋃ n : ℕ, (H.lazyBurnStep)^[n] B := rfl

/-- Membership characterization for `Hypergraph.lazyBurnClosure`. -/
@[simp, grind =]
theorem mem_lazyBurnClosure {H : Hypergraph V} {B : Set V} {v : V} :
    v ∈ H.lazyBurnClosure B ↔ ∃ n : ℕ, v ∈ (H.lazyBurnStep)^[n] B :=
  Set.mem_iUnion

/-- Every initial set `B` is contained in its lazy burning closure. -/
theorem subset_lazyBurnClosure (H : Hypergraph V) (B : Set V) : B ⊆ H.lazyBurnClosure B :=
  Set.subset_iUnion (fun n ↦ (H.lazyBurnStep)^[n] B) 0

/-- Monotonicity of `Hypergraph.lazyBurnClosure`. -/
theorem lazyBurnClosure_mono {H : Hypergraph V} {B C : Set V} (hBC : B ⊆ C) :
    H.lazyBurnClosure B ⊆ H.lazyBurnClosure C :=
  Set.iUnion_mono fun n ↦ Nat.rec hBC (fun _ ih ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lazyBurnStep_mono ih) n

/-- One lazy burning step is contained in the lazy burning closure. -/
theorem lazyBurnStep_subset_lazyBurnClosure (H : Hypergraph V) (B : Set V) :
    H.lazyBurnStep B ⊆ H.lazyBurnClosure B :=
  Set.subset_iUnion (fun n ↦ (H.lazyBurnStep)^[n] B) 1

/-- Every iterate `(H.lazyBurnStep)^[n] B` is contained in `H.lazyBurnClosure B`. -/
theorem lazyBurnStep_iterate_subset_lazyBurnClosure (H : Hypergraph V) (B : Set V) (n : ℕ) :
    (H.lazyBurnStep)^[n] B ⊆ H.lazyBurnClosure B :=
  Set.subset_iUnion (fun m ↦ (H.lazyBurnStep)^[m] B) n

/-- If `B ⊆ V(H)`, then `H.lazyBurnClosure B ⊆ V(H)`. -/
theorem lazyBurnClosure_subset_vertexSet {H : Hypergraph V} {B : Set V} (hB : B ⊆ V(H)) :
    H.lazyBurnClosure B ⊆ V(H) :=
  Set.iUnion_subset fun n ↦ H.lazyBurnStep_iterate_subset_vertexSet hB n

/-- When `V(H)` is finite and `B ⊆ V(H)`, the lazy burning process stabilizes in at most
`H.order` rounds. -/
theorem lazyBurnStep_iterate_order_eq_lazyBurnClosure {H : Hypergraph V} (hV : V(H).Finite)
    {B : Set V} (hB : B ⊆ V(H)) : (H.lazyBurnStep)^[H.order] B = H.lazyBurnClosure B := by
  refine Set.Subset.antisymm (H.lazyBurnStep_iterate_subset_lazyBurnClosure B H.order) ?_
  by_cases hstab : ∃ k < H.order, (H.lazyBurnStep)^[k + 1] B = (H.lazyBurnStep)^[k] B
  · obtain ⟨k, hklt, hk⟩ := hstab
    have hconst : ∀ {m}, k ≤ m → (H.lazyBurnStep)^[m] B = (H.lazyBurnStep)^[k] B := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa [Function.iterate_succ_apply'] using hk
    rw [hconst hklt.le]
    exact Set.iUnion_subset fun n ↦
      (le_total n k).elim (H.lazyBurnStep_iterate_mono B) fun hkn ↦ (hconst hkn).subset
  · push Not at hstab
    have hgrow : ∀ k ≤ H.order, k ≤ ((H.lazyBurnStep)^[k] B).ncard := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hsub : (H.lazyBurnStep)^[k] B ⊆ (H.lazyBurnStep)^[k + 1] B :=
          (Function.iterate_succ_apply' H.lazyBurnStep k B).symm ▸ H.subset_lazyBurnStep _
        have hfin : ((H.lazyBurnStep)^[k + 1] B).Finite :=
          hV.subset (H.lazyBurnStep_iterate_subset_vertexSet hB (k + 1))
        have hlt := Set.ncard_lt_ncard (hsub.ssubset_of_ne (Ne.symm (hstab k hk))) hfin
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt hlt)
    have heqV : (H.lazyBurnStep)^[H.order] B = V(H) :=
      Set.eq_of_subset_of_ncard_le (H.lazyBurnStep_iterate_subset_vertexSet hB H.order)
        (by simpa [order_def] using hgrow H.order le_rfl) hV
    rw [heqV]
    exact H.lazyBurnClosure_subset_vertexSet hB

/-- For finite `V(H)` and `B ⊆ V(H)`, `H.lazyBurnClosure B` is a fixed point of
`Hypergraph.lazyBurnStep`. -/
theorem lazyBurnStep_lazyBurnClosure {H : Hypergraph V} (hV : V(H).Finite) {B : Set V}
    (hB : B ⊆ V(H)) : H.lazyBurnStep (H.lazyBurnClosure B) = H.lazyBurnClosure B := by
  refine Set.Subset.antisymm ?_ (H.subset_lazyBurnStep _)
  conv_lhs =>
    rw [← H.lazyBurnStep_iterate_order_eq_lazyBurnClosure hV hB,
      ← Function.iterate_succ_apply' H.lazyBurnStep H.order B]
  exact H.lazyBurnStep_iterate_subset_lazyBurnClosure B (H.order + 1)

/-- A subset `B` is a **lazy burning set** of `H` if `B ⊆ V(H)` and its lazy burning closure
covers `V(H)`. -/
def IsLazyBurningSet (H : Hypergraph V) (B : Set V) : Prop :=
  B ⊆ V(H) ∧ V(H) ⊆ H.lazyBurnClosure B

/-- Definitional unfolding of `Hypergraph.IsLazyBurningSet`. -/
lemma isLazyBurningSet_def (H : Hypergraph V) (B : Set V) :
    H.IsLazyBurningSet B ↔ B ⊆ V(H) ∧ V(H) ⊆ H.lazyBurnClosure B := Iff.rfl

/-- Characterization of `Hypergraph.IsLazyBurningSet`. -/
@[simp, grind =]
theorem isLazyBurningSet_iff {H : Hypergraph V} {B : Set V} :
    H.IsLazyBurningSet B ↔ B ⊆ V(H) ∧ V(H) ⊆ H.lazyBurnClosure B := Iff.rfl

/-- Every lazy burning set of `H` is a subset of `V(H)`. -/
theorem IsLazyBurningSet.subset_vertexSet {H : Hypergraph V} {B : Set V}
    (hB : H.IsLazyBurningSet B) : B ⊆ V(H) :=
  hB.1

/-- The lazy burning closure of any lazy burning set covers `V(H)`. -/
theorem IsLazyBurningSet.vertexSet_subset {H : Hypergraph V} {B : Set V}
    (hB : H.IsLazyBurningSet B) : V(H) ⊆ H.lazyBurnClosure B :=
  hB.2

/-- For `B ⊆ V(H)`, `B` is a lazy burning set of `H` iff `H.lazyBurnClosure B = V(H)`. -/
theorem isLazyBurningSet_iff_closure_eq {H : Hypergraph V} {B : Set V} (hB : B ⊆ V(H)) :
    H.IsLazyBurningSet B ↔ H.lazyBurnClosure B = V(H) := by
  rw [isLazyBurningSet_iff]
  exact ⟨fun ⟨_, hV⟩ ↦ Set.Subset.antisymm (H.lazyBurnClosure_subset_vertexSet hB) hV,
    fun heq ↦ ⟨hB, heq.symm.subset⟩⟩

/-- The entire vertex set `V(H)` is always a lazy burning set of `H`. -/
theorem isLazyBurningSet_vertexSet (H : Hypergraph V) : H.IsLazyBurningSet V(H) :=
  ⟨Set.Subset.rfl, H.subset_lazyBurnClosure V(H)⟩

/-- Upward monotonicity of `Hypergraph.IsLazyBurningSet` inside `V(H)`. -/
theorem IsLazyBurningSet.mono {H : Hypergraph V} {B C : Set V} (hB : H.IsLazyBurningSet B)
    (hBC : B ⊆ C) (hCV : C ⊆ V(H)) : H.IsLazyBurningSet C :=
  ⟨hCV, hB.vertexSet_subset.trans (H.lazyBurnClosure_mono hBC)⟩

/-- The **lazy burning number** of `H`: the minimum `ncard` of a lazy burning set of `H`. -/
noncomputable def lazyBurningNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, H.IsLazyBurningSet B ∧ B.ncard = k}

/-- Definitional unfolding of `Hypergraph.lazyBurningNumber`. -/
lemma lazyBurningNumber_def (H : Hypergraph V) :
    H.lazyBurningNumber = sInf {k : ℕ | ∃ B : Set V, H.IsLazyBurningSet B ∧ B.ncard = k} := rfl

/-- Every hypergraph admits a lazy burning set attaining `Hypergraph.lazyBurningNumber`. -/
theorem exists_isLazyBurningSet_ncard_eq (H : Hypergraph V) :
    ∃ B : Set V, H.IsLazyBurningSet B ∧ B.ncard = H.lazyBurningNumber :=
  Nat.sInf_mem (s := {k : ℕ | ∃ B : Set V, H.IsLazyBurningSet B ∧ B.ncard = k})
    ⟨H.order, V(H), H.isLazyBurningSet_vertexSet, rfl⟩

/-- Any lazy burning set yields an upper bound on `Hypergraph.lazyBurningNumber`. -/
theorem lazyBurningNumber_le_of_isLazyBurningSet {H : Hypergraph V} {B : Set V}
    (hB : H.IsLazyBurningSet B) : H.lazyBurningNumber ≤ B.ncard :=
  Nat.sInf_le ⟨B, hB, rfl⟩

/-- Lower-bound characterization of `Hypergraph.lazyBurningNumber`. -/
theorem le_lazyBurningNumber_iff {H : Hypergraph V} {k : ℕ} :
    k ≤ H.lazyBurningNumber ↔ ∀ B : Set V, H.IsLazyBurningSet B → k ≤ B.ncard := by
  refine ⟨fun hk B hB ↦ hk.trans (H.lazyBurningNumber_le_of_isLazyBurningSet hB), fun h ↦ ?_⟩
  obtain ⟨B, hB, hcard⟩ := H.exists_isLazyBurningSet_ncard_eq
  exact hcard ▸ h B hB

/-- The lazy burning number of `H` is at most `H.order`. -/
theorem lazyBurningNumber_le_order (H : Hypergraph V) : H.lazyBurningNumber ≤ H.order :=
  (H.lazyBurningNumber_le_of_isLazyBurningSet H.isLazyBurningSet_vertexSet).trans_eq rfl

/-- The empty hypergraph `⊥` has lazy burning number `0`. -/
@[simp]
theorem lazyBurningNumber_bot : (⊥ : Hypergraph V).lazyBurningNumber = 0 :=
  Nat.eq_zero_of_le_zero ((⊥ : Hypergraph V).lazyBurningNumber_le_order.trans_eq bot_order)

/-- One synchronous propagation step along non-singleton hyperedges only: a vertex becomes burned
if it already lies in `S` or is the unique unburned vertex of a nontrivial hyperedge `e ∈ E(H)`. -/
def nonSingletonBurnStep (H : Hypergraph V) (S : Set V) : Set V :=
  S ∪ {v : V | ∃ e ∈ E(H), e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ S}

/-- Definitional unfolding of `Hypergraph.nonSingletonBurnStep`. -/
lemma nonSingletonBurnStep_def (H : Hypergraph V) (S : Set V) :
    H.nonSingletonBurnStep S =
      S ∪ {v : V | ∃ e ∈ E(H), e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ S} := rfl

/-- Membership characterization for `Hypergraph.nonSingletonBurnStep`. -/
@[simp, grind =]
theorem mem_nonSingletonBurnStep {H : Hypergraph V} {S : Set V} {v : V} :
    v ∈ H.nonSingletonBurnStep S ↔
      v ∈ S ∨ ∃ e ∈ E(H), e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ S := Iff.rfl

/-- Starting from `∅`, `nonSingletonBurnStep` adds no vertices. -/
@[simp]
theorem nonSingletonBurnStep_empty (H : Hypergraph V) : H.nonSingletonBurnStep ∅ = ∅ := by
  ext v
  simp only [mem_nonSingletonBurnStep, Set.mem_empty_iff_false, false_or, iff_false, not_exists,
    not_and]
  rintro e _ ⟨x, hx, y, hy, hxy⟩ hv hsub
  rcases eq_or_ne x v with rfl | hxv
  · exact hsub ⟨hy, hxy.symm⟩
  · exact hsub ⟨hx, hxv⟩

/-- Every set `S` is contained in `H.nonSingletonBurnStep S`. -/
theorem subset_nonSingletonBurnStep (H : Hypergraph V) (S : Set V) :
    S ⊆ H.nonSingletonBurnStep S :=
  fun _ hv ↦ Or.inl hv

/-- Monotonicity of `Hypergraph.nonSingletonBurnStep`. -/
theorem nonSingletonBurnStep_mono {H : Hypergraph V} {S T : Set V} (hST : S ⊆ T) :
    H.nonSingletonBurnStep S ⊆ H.nonSingletonBurnStep T := by
  intro v hv
  rcases mem_nonSingletonBurnStep.mp hv with hvS | ⟨e, he, hnt, hve, heS⟩
  · exact mem_nonSingletonBurnStep.mpr (Or.inl (hST hvS))
  · exact mem_nonSingletonBurnStep.mpr (Or.inr ⟨e, he, hnt, hve, heS.trans hST⟩)

/-- Every non-singleton burning step is contained in `H.lazyBurnStep S`. -/
theorem nonSingletonBurnStep_subset_lazyBurnStep (H : Hypergraph V) (S : Set V) :
    H.nonSingletonBurnStep S ⊆ H.lazyBurnStep S := by
  intro v hv
  rcases mem_nonSingletonBurnStep.mp hv with hvS | ⟨e, he, -, hve, heS⟩
  · exact mem_lazyBurnStep.mpr (Or.inl hvS)
  · exact mem_lazyBurnStep.mpr (Or.inr ⟨e, he, hve, heS⟩)

/-- If `S ⊆ V(H)`, then `H.nonSingletonBurnStep S ⊆ V(H)`. -/
theorem nonSingletonBurnStep_subset_vertexSet {H : Hypergraph V} {S : Set V} (hS : S ⊆ V(H)) :
    H.nonSingletonBurnStep S ⊆ V(H) :=
  (H.nonSingletonBurnStep_subset_lazyBurnStep S).trans (H.lazyBurnStep_subset_vertexSet hS)

/-- When every nonempty hyperedge of `H` is nontrivial, `nonSingletonBurnStep` and `lazyBurnStep`
coincide. -/
theorem nonSingletonBurnStep_eq_lazyBurnStep {H : Hypergraph V}
    (hns : ∀ e ∈ E(H), e.Nonempty → e.Nontrivial) (S : Set V) :
    H.nonSingletonBurnStep S = H.lazyBurnStep S := by
  refine Set.Subset.antisymm (H.nonSingletonBurnStep_subset_lazyBurnStep S) ?_
  intro v hv
  rcases mem_lazyBurnStep.mp hv with hvS | ⟨e, he, hve, heS⟩
  · exact mem_nonSingletonBurnStep.mpr (Or.inl hvS)
  · exact mem_nonSingletonBurnStep.mpr (Or.inr ⟨e, he, hns e he ⟨v, hve⟩, hve, heS⟩)

/-- When no hyperedge of `H` is a subsingleton, `nonSingletonBurnStep` and `lazyBurnStep`
coincide. -/
theorem nonSingletonBurnStep_eq_lazyBurnStep_of_not_subsingleton {H : Hypergraph V}
    (hns : ∀ e ∈ E(H), ¬ e.Subsingleton) (S : Set V) :
    H.nonSingletonBurnStep S = H.lazyBurnStep S :=
  H.nonSingletonBurnStep_eq_lazyBurnStep
    (fun e he _ ↦ Set.not_subsingleton_iff.mp (hns e he)) S

/-- If `V(H)` is finite and nonempty and every nonempty hyperedge is nontrivial, then
`1 ≤ H.lazyBurningNumber`. -/
theorem one_le_lazyBurningNumber_of_nontrivial_edges {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) (hns : ∀ e ∈ E(H), e.Nonempty → e.Nontrivial) :
    1 ≤ H.lazyBurningNumber := by
  refine H.le_lazyBurningNumber_iff.mpr fun B hB ↦ ?_
  have h0 : H.lazyBurnStep ∅ = ∅ := by
    rw [← H.nonSingletonBurnStep_eq_lazyBurnStep hns, H.nonSingletonBurnStep_empty]
  have hcl0 : H.lazyBurnClosure ∅ = ∅ := Set.iUnion_eq_empty.mpr fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, h0]) n
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hVsub := hB.vertexSet_subset
    rw [hemp, hcl0] at hVsub
    exact hne.ne_empty (Set.subset_empty_iff.mp hVsub)
  exact (Set.ncard_pos (hV.subset hB.subset_vertexSet)).mpr hBne

end LazyBurning

/-! ### 2. Round-by-Round Hypergraph Burning -/

section RoundBurning

variable {V : Type*}

/-- The set of vertices burned after `t` rounds of hypergraph burning with source sequence
`x : Fin k → V`. Round `0` starts with `∅`, and round `t + 1` adds the source `x t` (if `t < k`)
and propagates from `H.burnRoundSet x t` via `H.nonSingletonBurnStep`. -/
def burnRoundSet (H : Hypergraph V) {k : ℕ} (x : Fin k → V) : ℕ → Set V
  | 0 => ∅
  | t + 1 => (if h : t < k then {x ⟨t, h⟩} else ∅) ∪ H.nonSingletonBurnStep (H.burnRoundSet x t)

/-- Round `0` of `Hypergraph.burnRoundSet` is `∅`. -/
@[simp]
theorem burnRoundSet_zero (H : Hypergraph V) {k : ℕ} (x : Fin k → V) :
    H.burnRoundSet x 0 = ∅ := rfl

/-- Step recurrence for `Hypergraph.burnRoundSet`. -/
@[simp]
theorem burnRoundSet_succ (H : Hypergraph V) {k : ℕ} (x : Fin k → V) (t : ℕ) :
    H.burnRoundSet x (t + 1) =
      (if h : t < k then {x ⟨t, h⟩} else ∅) ∪ H.nonSingletonBurnStep (H.burnRoundSet x t) := rfl

/-- Each round of `Hypergraph.burnRoundSet` contains the previous round. -/
theorem burnRoundSet_subset_succ (H : Hypergraph V) {k : ℕ} (x : Fin k → V) (t : ℕ) :
    H.burnRoundSet x t ⊆ H.burnRoundSet x (t + 1) := by
  rw [burnRoundSet_succ]
  exact (H.subset_nonSingletonBurnStep _).trans Set.subset_union_right

/-- Monotonicity of `Hypergraph.burnRoundSet` in the round index. -/
theorem burnRoundSet_mono (H : Hypergraph V) {k : ℕ} (x : Fin k → V) {m n : ℕ} (hmn : m ≤ n) :
    H.burnRoundSet x m ⊆ H.burnRoundSet x n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (H.burnRoundSet_subset_succ x _)

/-- If every source lies in `V(H)`, then `H.burnRoundSet x t ⊆ V(H)` for every `t`. -/
theorem burnRoundSet_subset_vertexSet {H : Hypergraph V} {k : ℕ} {x : Fin k → V}
    (hx : ∀ t : Fin k, x t ∈ V(H)) (t : ℕ) : H.burnRoundSet x t ⊆ V(H) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [burnRoundSet_succ]
    refine Set.union_subset ?_ (H.nonSingletonBurnStep_subset_vertexSet ih)
    split_ifs with h
    · exact Set.singleton_subset_iff.mpr (hx ⟨t, h⟩)
    · exact Set.empty_subset _

/-- Every round `H.burnRoundSet x t` is contained in `(H.lazyBurnStep)^[t] (Set.range x)`. -/
theorem burnRoundSet_subset_lazyBurnStep_iterate (H : Hypergraph V) {k : ℕ} (x : Fin k → V)
    (t : ℕ) : H.burnRoundSet x t ⊆ (H.lazyBurnStep)^[t] (Set.range x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [burnRoundSet_succ, Function.iterate_succ_apply']
    refine Set.union_subset ?_ ?_
    · split_ifs with h
      · exact Set.singleton_subset_iff.mpr
          (H.subset_lazyBurnStep _ (H.lazyBurnStep_iterate_mono (Set.range x) (Nat.zero_le t)
            (Set.mem_range_self (⟨t, h⟩ : Fin k))))
      · exact Set.empty_subset _
    · exact (H.nonSingletonBurnStep_subset_lazyBurnStep _).trans (lazyBurnStep_mono ih)

/-- Every round `H.burnRoundSet x t` is contained in `H.lazyBurnClosure (Set.range x)`. -/
theorem burnRoundSet_subset_lazyBurnClosure (H : Hypergraph V) {k : ℕ} (x : Fin k → V)
    (t : ℕ) : H.burnRoundSet x t ⊆ H.lazyBurnClosure (Set.range x) :=
  (H.burnRoundSet_subset_lazyBurnStep_iterate x t).trans
    (H.lazyBurnStep_iterate_subset_lazyBurnClosure (Set.range x) t)

/-- A sequence `x : Fin k → V` is a **burning sequence** of length `k` for `H` if each source
`x t` belongs to `V(H)` and is unburned before round `t + 1`, and `H.burnRoundSet x k` covers
`V(H)`. -/
def IsBurningSeq (H : Hypergraph V) (k : ℕ) (x : Fin k → V) : Prop :=
  (∀ t : Fin k, x t ∈ V(H) ∧ x t ∉ H.burnRoundSet x t.val) ∧ V(H) ⊆ H.burnRoundSet x k

/-- Definitional unfolding of `Hypergraph.IsBurningSeq`. -/
lemma isBurningSeq_def (H : Hypergraph V) (k : ℕ) (x : Fin k → V) :
    H.IsBurningSeq k x ↔
      (∀ t : Fin k, x t ∈ V(H) ∧ x t ∉ H.burnRoundSet x t.val) ∧ V(H) ⊆ H.burnRoundSet x k :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsBurningSeq`. -/
@[simp, grind =]
theorem isBurningSeq_iff {H : Hypergraph V} {k : ℕ} {x : Fin k → V} :
    H.IsBurningSeq k x ↔
      (∀ t : Fin k, x t ∈ V(H) ∧ x t ∉ H.burnRoundSet x t.val) ∧ V(H) ⊆ H.burnRoundSet x k :=
  Iff.rfl

/-- The range of any burning sequence is a lazy burning set of `H`. -/
theorem IsBurningSeq.isLazyBurningSet_range {H : Hypergraph V} {k : ℕ} {x : Fin k → V}
    (hx : H.IsBurningSeq k x) : H.IsLazyBurningSet (Set.range x) := by
  refine ⟨Set.range_subset_iff.mpr fun t ↦ (hx.1 t).1, ?_⟩
  exact hx.2.trans (H.burnRoundSet_subset_lazyBurnClosure x k)

/-- The **burning number** of `H`: the minimum length of a burning sequence for `H`. -/
noncomputable def burningNumber (H : Hypergraph V) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin k → V, H.IsBurningSeq k x}

/-- Definitional unfolding of `Hypergraph.burningNumber`. -/
lemma burningNumber_def (H : Hypergraph V) :
    H.burningNumber = sInf {k : ℕ | ∃ x : Fin k → V, H.IsBurningSeq k x} := rfl

private lemma exists_isBurningSeq_extend {H : Hypergraph V} (hV : V(H).Finite) :
    ∀ m : ℕ, ∀ (k : ℕ) (x : Fin k → V),
      (∀ t : Fin k, x t ∈ V(H) ∧ x t ∉ H.burnRoundSet x t.val) →
      (V(H) \ H.burnRoundSet x k).ncard = m →
      ∃ k' ≤ k + m, ∃ x' : Fin k' → V, H.IsBurningSeq k' x' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k x hx hm
    by_cases hemp : (V(H) \ H.burnRoundSet x k) = ∅
    · refine ⟨k, Nat.le_add_right k m, x, hx, ?_⟩
      exact Set.sdiff_eq_empty.mp hemp
    · obtain ⟨v, hvV, hvn⟩ := Set.ne_empty_iff_nonempty.mp hemp
      let x' : Fin (k + 1) → V := fun i ↦ if h : i.val < k then x ⟨i.val, h⟩ else v
      have hprefix : ∀ t ≤ k, H.burnRoundSet x' t = H.burnRoundSet x t := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
          have htk : t < k := ht
          have htk1 : t < k + 1 := Nat.lt_succ_of_lt htk
          rw [burnRoundSet_succ, burnRoundSet_succ]
          simp only [htk, htk1, ↓reduceDIte, x', iht htk.le]
      have hx' : ∀ t : Fin (k + 1), x' t ∈ V(H) ∧ x' t ∉ H.burnRoundSet x' t.val := by
        intro t
        by_cases htk : t.val < k
        · have hx't : x' t = x ⟨t.val, htk⟩ := by simp [x', htk]
          rw [hx't, hprefix t.val htk.le]
          exact hx ⟨t.val, htk⟩
        · have hteq : t.val = k := Nat.eq_of_lt_succ_of_not_lt t.isLt htk
          have hx't : x' t = v := by simp [x', htk]
          rw [hx't, hteq, hprefix k le_rfl]
          exact ⟨hvV, hvn⟩
      have hv_mem : v ∈ H.burnRoundSet x' (k + 1) := by
        rw [burnRoundSet_succ]
        refine Or.inl ?_
        simp [x']
      have hsub : V(H) \ H.burnRoundSet x' (k + 1) ⊂ V(H) \ H.burnRoundSet x k := by
        refine (Set.sdiff_subset_sdiff_right ?_).ssubset_of_ne ?_
        · rw [← hprefix k le_rfl]
          exact H.burnRoundSet_subset_succ x' k
        · intro heq
          have hv_in : v ∈ V(H) \ H.burnRoundSet x' (k + 1) := heq.symm ▸ ⟨hvV, hvn⟩
          exact hv_in.2 hv_mem
      have hlt : (V(H) \ H.burnRoundSet x' (k + 1)).ncard < m :=
        hm ▸ Set.ncard_lt_ncard hsub hV.sdiff
      obtain ⟨k', hk'le, x'', hx''⟩ :=
        ih _ hlt (k + 1) x' hx' rfl
      exact ⟨k', by omega, x'', hx''⟩

/-- When `V(H)` is finite, `H` admits a burning sequence of length at most `H.order`. -/
theorem exists_isBurningSeq_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ k ≤ H.order, ∃ x : Fin k → V, H.IsBurningSeq k x := by
  have h := exists_isBurningSeq_extend hV H.order 0 Fin.elim0
    (fun t ↦ Fin.elim0 t) (by simp [order_def])
  simpa using h

/-- When `V(H)` is finite, `H` admits a burning sequence attaining `H.burningNumber`. -/
theorem exists_isBurningSeq_burningNumber {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ x : Fin H.burningNumber → V, H.IsBurningSeq H.burningNumber x := by
  obtain ⟨k, -, x, hx⟩ := H.exists_isBurningSeq_le_order hV
  exact Nat.sInf_mem (s := {n : ℕ | ∃ y : Fin n → V, H.IsBurningSeq n y}) ⟨k, x, hx⟩

/-- Any burning sequence yields an upper bound on `Hypergraph.burningNumber`. -/
theorem burningNumber_le_of_isBurningSeq {H : Hypergraph V} {k : ℕ} {x : Fin k → V}
    (hx : H.IsBurningSeq k x) : H.burningNumber ≤ k :=
  Nat.sInf_le ⟨x, hx⟩

/-- When `V(H)` is finite, `H.burningNumber ≤ H.order`. -/
theorem burningNumber_le_order {H : Hypergraph V} (hV : V(H).Finite) :
    H.burningNumber ≤ H.order := by
  obtain ⟨k, hk, x, hx⟩ := H.exists_isBurningSeq_le_order hV
  exact (H.burningNumber_le_of_isBurningSeq hx).trans hk

/-- The empty hypergraph `⊥` has burning number `0`. -/
@[simp]
theorem burningNumber_bot : (⊥ : Hypergraph V).burningNumber = 0 :=
  Nat.eq_zero_of_le_zero (((⊥ : Hypergraph V).burningNumber_le_order Set.finite_empty).trans_eq
    bot_order)

/-- **Fundamental burning inequality:** for any hypergraph `H` with finite vertex set,
`H.lazyBurningNumber ≤ H.burningNumber`. -/
theorem lazyBurningNumber_le_burningNumber {H : Hypergraph V} (hV : V(H).Finite) :
    H.lazyBurningNumber ≤ H.burningNumber := by
  obtain ⟨x, hx⟩ := H.exists_isBurningSeq_burningNumber hV
  have hle := H.lazyBurningNumber_le_of_isLazyBurningSet hx.isLazyBurningSet_range
  have hrange : (Set.range x).ncard ≤ H.burningNumber := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (by simp)
  exact hle.trans hrange

end RoundBurning

/-! ### 3. Levi Incidence Graph Zero Forcing Characterization -/

section LeviZeroForcing

variable {V : Type*}

/-- The canonical lift of a vertex subset `B : Set V` to the vertex set `V(H) ⊕ E(H)` of the
Levi incidence graph `H.leviGraph`, retaining `B ∩ V(H)` on the vertex side and coloring all
hyperedge nodes on the hyperedge side. -/
def leviLift (H : Hypergraph V) (B : Set V) : Set (V(H) ⊕ E(H)) :=
  (Sum.inl '' (Subtype.val ⁻¹' B)) ∪ (Sum.inr '' Set.univ)

/-- Definitional unfolding of `Hypergraph.leviLift`. -/
lemma leviLift_def (H : Hypergraph V) (B : Set V) :
    H.leviLift B = (Sum.inl '' (Subtype.val ⁻¹' B)) ∪ (Sum.inr '' Set.univ) := rfl

/-- Membership characterization for vertex nodes `Sum.inl v` in `H.leviLift B`. -/
@[simp, grind =]
theorem mem_leviLift_inl {H : Hypergraph V} {B : Set V} {v : V(H)} :
    Sum.inl v ∈ H.leviLift B ↔ (v : V) ∈ B := by
  simp [leviLift_def]

/-- Every hyperedge node `Sum.inr e` belongs to `H.leviLift B`. -/
@[simp]
theorem mem_leviLift_inr {H : Hypergraph V} {B : Set V} {e : E(H)} :
    Sum.inr e ∈ H.leviLift B := by
  simp [leviLift_def]

/-- When `V(H)` is finite and `B ⊆ V(H)`, `(H.leviLift B).ncard = B.ncard + H.size`. -/
theorem ncard_leviLift {H : Hypergraph V} (hV : V(H).Finite) {B : Set V} (hB : B ⊆ V(H)) :
    (H.leviLift B).ncard = B.ncard + H.size := by
  have hdisj : Disjoint (Sum.inl '' (Subtype.val ⁻¹' B) : Set (V(H) ⊕ E(H)))
      (Sum.inr '' Set.univ) := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨v, _, rfl⟩, ⟨e, _, h⟩⟩
    cases h
  have hfinV : Finite V(H) := hV.to_subtype
  have hfinE : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  rw [leviLift_def, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  have hinj_val : Function.Injective (Subtype.val : V(H) → V) := Subtype.val_injective
  have himgB : (Subtype.val : V(H) → V) '' (Subtype.val ⁻¹' B) = B := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hB hx, hx⟩⟩
  have hBcard : (Subtype.val ⁻¹' B : Set V(H)).ncard = B.ncard :=
    (Set.ncard_image_of_injective _ hinj_val).symm.trans (congrArg Set.ncard himgB)
  have hEcard : (Set.univ : Set E(H)).ncard = H.size := by
    rw [Set.ncard_univ, Nat.card_coe_set_eq, size_def]
  rw [hBcard, hEcard]

/-- Synchronous commutation between zero forcing on `H.leviGraph` and `H.lazyBurnStep` via
`H.leviLift`. -/
theorem zeroForcingStep_leviLift (H : Hypergraph V) (B : Set V) :
    H.leviGraph.zeroForcingStep (H.leviLift B) = H.leviLift (H.lazyBurnStep B) := by
  ext x
  rcases x with v | e
  · simp only [SimpleGraph.mem_zeroForcingStep, mem_leviLift_inl, mem_lazyBurnStep]
    constructor
    · rintro (hvB | ⟨u, hu⟩)
      · exact Or.inl hvB
      · rcases u with w | e
        · exfalso
          exact H.not_leviGraph_adj_inl_inl
            ((SimpleGraph.zeroForces_iff H.leviGraph (H.leviLift B) _ _).mp hu).2.2.1
        · obtain ⟨-, -, hadj, huniq⟩ :=
            (SimpleGraph.zeroForces_iff H.leviGraph (H.leviLift B) _ _).mp hu
          refine Or.inr ⟨(e : Set V), e.property, H.leviGraph_adj_inr_inl.mp hadj, fun z ⟨hz, hzv⟩
              ↦ ?_⟩
          by_contra hzB
          have hzV : z ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.property hz
          have hzw := huniq (Sum.inl ⟨z, hzV⟩) (H.leviGraph_adj_inr_inl.mpr hz) (by simpa)
          exact hzv (congrArg Subtype.val (Sum.inl.inj hzw))
    · rintro (hvB | ⟨e, he, hve, heB⟩)
      · exact Or.inl hvB
      · by_cases hvB' : (v : V) ∈ B
        · exact Or.inl hvB'
        · refine Or.inr ⟨Sum.inr ⟨e, he⟩,
            (SimpleGraph.zeroForces_iff H.leviGraph (H.leviLift B) _ _).mpr
              ⟨mem_leviLift_inr, by simpa, H.leviGraph_adj_inr_inl.mpr hve, fun w hw hwL ↦ ?_⟩⟩
          rcases w with w' | f
          · have hw'e : (w' : V) ∈ e := H.leviGraph_adj_inr_inl.mp hw
            have hw'nB : (w' : V) ∉ B := by simpa using hwL
            have hw'eq : (w' : V) = (v : V) := by
              by_contra hne
              exact hw'nB (heB ⟨hw'e, hne⟩)
            exact congrArg Sum.inl (Subtype.ext hw'eq)
          · exact (H.not_leviGraph_adj_inr_inr hw).elim
  · simp [SimpleGraph.mem_zeroForcingStep]

/-- Iterated commutation between zero forcing on `H.leviGraph` and `H.lazyBurnStep`. -/
theorem zeroForcingStep_iterate_leviLift (H : Hypergraph V) (B : Set V) (n : ℕ) :
    (H.leviGraph.zeroForcingStep)^[n] (H.leviLift B) =
      H.leviLift ((H.lazyBurnStep)^[n] B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, zeroForcingStep_leviLift]

/-- `H.leviLift B` is a zero forcing set of `H.leviGraph` iff `V(H) ⊆ H.lazyBurnClosure B`. -/
theorem isZeroForcingSet_leviLift_iff (H : Hypergraph V) (B : Set V) :
    H.leviGraph.IsZeroForcingSet (H.leviLift B) ↔ V(H) ⊆ H.lazyBurnClosure B := by
  rw [SimpleGraph.isZeroForcingSet_iff, Set.eq_univ_iff_forall]
  constructor
  · intro h v hv
    obtain ⟨n, hn⟩ :=
      (SimpleGraph.mem_zeroForcingClosure H.leviGraph (H.leviLift B) (Sum.inl ⟨v, hv⟩)).mp
        (h (Sum.inl ⟨v, hv⟩))
    rw [zeroForcingStep_iterate_leviLift, mem_leviLift_inl] at hn
    exact mem_lazyBurnClosure.mpr ⟨n, hn⟩
  · intro h x
    rcases x with v | e
    · obtain ⟨n, hn⟩ := mem_lazyBurnClosure.mp (h v.property)
      refine (SimpleGraph.mem_zeroForcingClosure H.leviGraph (H.leviLift B) (Sum.inl v)).mpr
        ⟨n, ?_⟩
      rw [zeroForcingStep_iterate_leviLift, mem_leviLift_inl]
      exact hn
    · exact SimpleGraph.subset_zeroForcingClosure _ _ mem_leviLift_inr

/-- **Levi incidence characterization of lazy burning:** for `B ⊆ V(H)`, `B` is a lazy burning set
of `H` iff `H.leviLift B` is a zero forcing set of `H.leviGraph`. -/
theorem isLazyBurningSet_iff_isZeroForcingSet_leviGraph {H : Hypergraph V} {B : Set V}
    (hB : B ⊆ V(H)) : H.IsLazyBurningSet B ↔ H.leviGraph.IsZeroForcingSet (H.leviLift B) := by
  rw [isLazyBurningSet_iff, isZeroForcingSet_leviLift_iff]
  exact and_iff_right hB

/-- Upper bound on the zero forcing number of the Levi incidence graph `H.leviGraph` in terms of
`H.lazyBurningNumber` and `H.size`. -/
theorem zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size {H : Hypergraph V}
    (hV : V(H).Finite) : H.leviGraph.zeroForcingNumber ≤ H.lazyBurningNumber + H.size := by
  obtain ⟨B, hB, hBcard⟩ := H.exists_isLazyBurningSet_ncard_eq
  have hzf : H.leviGraph.IsZeroForcingSet (H.leviLift B) :=
    (isLazyBurningSet_iff_isZeroForcingSet_leviGraph hB.subset_vertexSet).mp hB
  calc
    H.leviGraph.zeroForcingNumber ≤ (H.leviLift B).ncard :=
      H.leviGraph.zeroForcingNumber_le_of_isZeroForcingSet hzf
    _ = B.ncard + H.size := H.ncard_leviLift hV hB.subset_vertexSet
    _ = H.lazyBurningNumber + H.size := by rw [hBcard]

end LeviZeroForcing

/-! ### 4. Connected-Component Decomposition -/

section ComponentDecomposition

variable {V : Type*}

/-- Any hyperedge meeting a connected component `C ∈ H.components` is wholly contained in `C`. -/
theorem subset_of_mem_components_of_mem_edgeSet {H : Hypergraph V} {C e : Set V}
    (hC : C ∈ H.components) (he : e ∈ E(H)) {u : V} (huC : u ∈ C) (hue : u ∈ e) : e ⊆ C := by
  rw [← H.componentOf_eq_of_mem_components hC huC]
  exact H.subset_componentOf_of_mem_edgeSet he hue

/-- Restricting `H.lazyBurnStep` to a connected component `C ∈ H.components` coincides with
`lazyBurnStep` on `H.induce C`. -/
theorem lazyBurnStep_inter_component {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components)
    (S : Set V) : H.lazyBurnStep S ∩ C = (H.induce C).lazyBurnStep (S ∩ C) := by
  ext v
  simp only [Set.mem_inter_iff, mem_lazyBurnStep, mem_induce_edgeSet_iff]
  constructor
  · rintro ⟨hvS | ⟨e, he, hve, heS⟩, hvC⟩
    · exact Or.inl ⟨hvS, hvC⟩
    · have heC : e ⊆ C := H.subset_of_mem_components_of_mem_edgeSet hC he hvC hve
      exact Or.inr ⟨e, ⟨he, heC⟩, hve, fun w hw ↦ ⟨heS hw, heC hw.1⟩⟩
  · rintro (⟨hvS, hvC⟩ | ⟨e, ⟨he, heC⟩, hve, heSC⟩)
    · exact ⟨Or.inl hvS, hvC⟩
    · exact ⟨Or.inr ⟨e, he, hve, fun w hw ↦ (heSC hw).1⟩, heC hve⟩

/-- Restricting `H.lazyBurnClosure` to a connected component `C ∈ H.components` coincides with
`lazyBurnClosure` on `H.induce C`. -/
theorem lazyBurnClosure_inter_component {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components)
    (B : Set V) : H.lazyBurnClosure B ∩ C = (H.induce C).lazyBurnClosure (B ∩ C) := by
  have hiter : ∀ n : ℕ,
      (H.lazyBurnStep)^[n] B ∩ C = ((H.induce C).lazyBurnStep)^[n] (B ∩ C) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        H.lazyBurnStep_inter_component hC, ih]
  ext v
  simp [mem_lazyBurnClosure, ← hiter]

/-- For `B ⊆ V(H)`, `B` is a lazy burning set of `H` iff `B ∩ C` is a lazy burning set of
`H.induce C` for every connected component `C ∈ H.components`. -/
theorem isLazyBurningSet_iff_forall_mem_components {H : Hypergraph V} {B : Set V}
    (hB : B ⊆ V(H)) :
    H.IsLazyBurningSet B ↔ ∀ C ∈ H.components, (H.induce C).IsLazyBurningSet (B ∩ C) := by
  constructor
  · intro hLB C hC
    refine ⟨by rw [induce_vertexSet]; exact Set.inter_subset_inter_left C hB, ?_⟩
    rw [induce_vertexSet, ← H.lazyBurnClosure_inter_component hC B]
    exact Set.inter_subset_inter_left C hLB.vertexSet_subset
  · intro hall
    refine ⟨hB, fun v hv ↦ ?_⟩
    obtain ⟨C, hC, hvC⟩ := Set.mem_sUnion.mp (H.sUnion_components ▸ hv)
    have hv_cl : v ∈ (H.induce C).lazyBurnClosure (B ∩ C) :=
      (hall C hC).vertexSet_subset (by simp [hv, hvC])
    rw [← H.lazyBurnClosure_inter_component hC B] at hv_cl
    exact hv_cl.1

private lemma ncard_eq_sum_inter_components {H : Hypergraph V} (hV : V(H).Finite)
    {B : Set V} (hB : B ⊆ V(H)) :
    B.ncard = ∑ C ∈ (H.finite_components hV).toFinset, (B ∩ C).ncard := by
  classical
  let ℱ := (H.finite_components hV).toFinset
  have hBfin : B.Finite := hV.subset hB
  let f : Set V → Finset V := fun C ↦ (hBfin.inter_of_left C).toFinset
  have hdisj : (ℱ : Set (Set V)).PairwiseDisjoint f := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint (f C₁) (f C₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 : v ∈ B ∩ C₁ := by simpa [f] using hv₁
    have h2 : v ∈ B ∩ C₂ := by simpa [f] using hv₂
    have h1' : C₁ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₁
    have h2' : C₂ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₂
    exact Set.disjoint_left.mp (H.pairwiseDisjoint_components h1' h2' hne) h1.2 h2.2
  have hbiUnion : hBfin.toFinset = ℱ.biUnion f := by
    ext v
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, f]
    constructor
    · intro hvB
      obtain ⟨C, hC, hvC⟩ := Set.mem_sUnion.mp (H.sUnion_components ▸ hB hvB)
      exact ⟨C, (Set.Finite.mem_toFinset _).mpr hC, hvB, hvC⟩
    · rintro ⟨C, -, hvB, -⟩
      exact hvB
  rw [Set.ncard_eq_toFinset_card B hBfin, hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card (B ∩ C) (hBfin.inter_of_left C)]

/-- **Component additivity (`Finset.sum`):** for finite `V(H)`, `H.lazyBurningNumber` equals the
sum of `(H.induce C).lazyBurningNumber` over all connected components `C ∈ H.components`. -/
theorem lazyBurningNumber_eq_sum_components {H : Hypergraph V} (hV : V(H).Finite) :
    H.lazyBurningNumber =
      ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).lazyBurningNumber := by
  classical
  let ℱ := (H.finite_components hV).toFinset
  refine le_antisymm ?_ ?_
  · let choiceB : Set V → Set V :=
      fun C ↦ Classical.choose (H.induce C).exists_isLazyBurningSet_ncard_eq
    have hchoice : ∀ C : Set V, (H.induce C).IsLazyBurningSet (choiceB C) ∧
        (choiceB C).ncard = (H.induce C).lazyBurningNumber :=
      fun C ↦ Classical.choose_spec (H.induce C).exists_isLazyBurningSet_ncard_eq
    let B : Set V := ⋃ C ∈ H.components, choiceB C
    have hBV : B ⊆ V(H) := by
      refine Set.iUnion₂_subset fun C hC ↦ ?_
      exact (hchoice C).1.subset_vertexSet.trans (by simp)
    have hB_inter : ∀ C ∈ H.components, B ∩ C = choiceB C := by
      intro C hC
      ext v
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, B]
      refine ⟨?_, fun hv ↦ ⟨⟨C, hC, hv⟩, ?_⟩⟩
      · rintro ⟨⟨C', hC', hvC'⟩, hvC⟩
        have hvC'_mem : v ∈ C' := by
          have hv_ind := (hchoice C').1.subset_vertexSet hvC'
          rw [induce_vertexSet] at hv_ind
          exact hv_ind.2
        have heq : C' = C := by
          by_contra hne
          exact Set.disjoint_left.mp (H.pairwiseDisjoint_components hC' hC hne) hvC'_mem hvC
        exact heq ▸ hvC'
      · have hv_ind := (hchoice C).1.subset_vertexSet hv
        rw [induce_vertexSet] at hv_ind
        exact hv_ind.2
    have hLB : H.IsLazyBurningSet B :=
      (H.isLazyBurningSet_iff_forall_mem_components hBV).mpr fun C hC ↦ by
        rw [hB_inter C hC]
        exact (hchoice C).1
    calc
      H.lazyBurningNumber ≤ B.ncard := H.lazyBurningNumber_le_of_isLazyBurningSet hLB
      _ = ∑ C ∈ ℱ, (B ∩ C).ncard := ncard_eq_sum_inter_components hV hBV
      _ = ∑ C ∈ ℱ, (H.induce C).lazyBurningNumber := by
        refine Finset.sum_congr rfl fun C hC ↦ ?_
        have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
        rw [hB_inter C hC', (hchoice C).2]
  · obtain ⟨B, hB, hBcard⟩ := H.exists_isLazyBurningSet_ncard_eq
    calc
      ∑ C ∈ ℱ, (H.induce C).lazyBurningNumber ≤ ∑ C ∈ ℱ, (B ∩ C).ncard := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
        exact (H.induce C).lazyBurningNumber_le_of_isLazyBurningSet
          ((H.isLazyBurningSet_iff_forall_mem_components hB.subset_vertexSet).mp hB C hC')
      _ = B.ncard := (ncard_eq_sum_inter_components hV hB.subset_vertexSet).symm
      _ = H.lazyBurningNumber := hBcard

/-- **Component additivity (`finsum`):** for finite `V(H)`, `H.lazyBurningNumber` equals the
finite sum of `(H.induce C).lazyBurningNumber` over `C ∈ H.components`. -/
theorem lazyBurningNumber_eq_finsum_components {H : Hypergraph V} (hV : V(H).Finite) :
    H.lazyBurningNumber = ∑ᶠ C ∈ H.components, (H.induce C).lazyBurningNumber := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (H.finite_components hV),
    H.lazyBurningNumber_eq_sum_components hV]

end ComponentDecomposition

/-! ### 5. Exact Lazy Burning Numbers for Key Classes -/

section Evaluations

variable {V : Type*}

/-- If `V(H)` is finite and nonempty and `E(H) = {V(H)}`, then
`H.lazyBurningNumber = H.order - 1`. -/
theorem lazyBurningNumber_eq_order_sub_one_of_edgeSet_eq_singleton {H : Hypergraph V}
    (hV : V(H).Finite) (hne : V(H).Nonempty) (hE : E(H) = {V(H)}) :
    H.lazyBurningNumber = H.order - 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, hv₀⟩ := hne
    have hLB : H.IsLazyBurningSet (V(H) \ {v₀}) := by
      refine ⟨Set.sdiff_subset, fun w hw ↦ ?_⟩
      by_cases hwv : w = v₀
      · subst hwv
        refine H.lazyBurnStep_subset_lazyBurnClosure _ ?_
        exact mem_lazyBurnStep.mpr (Or.inr ⟨V(H), hE ▸ Set.mem_singleton V(H), hw, Set.Subset.rfl⟩)
      · exact H.subset_lazyBurnClosure _ ⟨hw, hwv⟩
    have hle := H.lazyBurningNumber_le_of_isLazyBurningSet hLB
    rwa [Set.ncard_sdiff_singleton_of_mem hv₀, ← order_def] at hle
  · refine H.le_lazyBurningNumber_iff.mpr fun B hB ↦ ?_
    have hsub : (V(H) \ B).Subsingleton := by
      by_contra hnss
      have hfix : H.lazyBurnStep B = B := by
        refine Set.Subset.antisymm (fun v hv ↦ ?_) (H.subset_lazyBurnStep B)
        rcases mem_lazyBurnStep.mp hv with hvB | ⟨e, he, hve, heB⟩
        · exact hvB
        · have heq : e = V(H) := by rwa [hE, Set.mem_singleton_iff] at he
          subst heq
          exfalso
          apply hnss
          intro x hx y hy
          have hx_eq : x = v := by_contra fun hxv ↦ hx.2 (heB ⟨hx.1, hxv⟩)
          have hy_eq : y = v := by_contra fun hyv ↦ hy.2 (heB ⟨hy.1, hyv⟩)
          exact hx_eq.trans hy_eq.symm
      have hiter : ∀ n : ℕ, (H.lazyBurnStep)^[n] B = B := fun n ↦
        Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
      have hcl : H.lazyBurnClosure B = B := by
        ext v
        simp [mem_lazyBurnClosure, hiter]
      have hemp : V(H) \ B = ∅ := Set.sdiff_eq_empty.mpr (hcl ▸ hB.vertexSet_subset)
      exact hnss (hemp ▸ Set.subsingleton_empty)
    have hle1 : (V(H) \ B).ncard ≤ 1 := (Set.ncard_le_one hV.sdiff).mpr hsub
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hB.subset_vertexSet hV
    rw [← order_def] at hadd
    omega

/-- In a connected `2`-uniform hypergraph `H`, every singleton `{u₀}` (`u₀ ∈ V(H)`) is a lazy
burning set of `H`. -/
theorem IsConnected.isLazyBurningSet_singleton_of_isUniform_two {H : Hypergraph V}
    (hconn : H.IsConnected) (hu : H.IsUniform 2) {u₀ : V} (hu₀ : u₀ ∈ V(H)) :
    H.IsLazyBurningSet {u₀} := by
  refine ⟨Set.singleton_subset_iff.mpr hu₀, fun v hv ↦ ?_⟩
  have hreach := (isConnected_def H).mp hconn |>.2 hu₀ hv
  have key : ∀ {w : V}, Relation.ReflTransGen H.Adj u₀ w → w ∈ H.lazyBurnClosure {u₀} := by
    intro w hr
    induction hr with
    | refl => exact H.subset_lazyBurnClosure {u₀} (Set.mem_singleton u₀)
    | @tail x y _ hadj ih =>
      obtain ⟨n, hn⟩ := mem_lazyBurnClosure.mp ih
      obtain ⟨hxy, e, he, hxe, hye⟩ := hadj
      have hef : e.Finite := hu.finite_of_mem he
      have he2 : e.ncard = 2 := hu.ncard_eq he
      have hpair : ({x, y} : Set V) ⊆ e := Set.pair_subset hxe hye
      have hpair_card : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
      have heq : {x, y} = e := Set.eq_of_subset_of_ncard_le hpair (by omega) hef
      refine mem_lazyBurnClosure.mpr ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      refine mem_lazyBurnStep.mpr (Or.inr ⟨e, he, hye, fun z hz ↦ ?_⟩)
      have hz_pair : z ∈ ({x, y} : Set V) := heq ▸ hz.1
      rcases hz_pair with rfl | rfl
      · exact hn
      · exact absurd rfl hz.2
  exact key hreach.2.2

/-- Every connected `2`-uniform hypergraph with finite vertex set has lazy burning number `1`. -/
theorem IsConnected.lazyBurningNumber_eq_one_of_isUniform_two {H : Hypergraph V}
    (hV : V(H).Finite) (hconn : H.IsConnected) (hu : H.IsUniform 2) :
    H.lazyBurningNumber = 1 := by
  obtain ⟨u₀, hu₀⟩ := (isConnected_def H).mp hconn |>.1
  refine le_antisymm ?_ ?_
  · exact (H.lazyBurningNumber_le_of_isLazyBurningSet
      (hconn.isLazyBurningSet_singleton_of_isUniform_two hu hu₀)).trans_eq
      (Set.ncard_singleton u₀)
  · refine H.one_le_lazyBurningNumber_of_nontrivial_edges hV ⟨u₀, hu₀⟩ fun e he _ ↦ ?_
    exact (Set.one_lt_ncard (hu.finite_of_mem he)).mp (by rw [hu.ncard_eq he]; omega)

/-- Every `2`-uniform hypergraph with finite vertex set satisfies
`H.lazyBurningNumber = H.componentCount`. -/
theorem IsUniform.lazyBurningNumber_eq_componentCount {H : Hypergraph V} (hV : V(H).Finite)
    (hu : H.IsUniform 2) : H.lazyBurningNumber = H.componentCount := by
  rw [H.lazyBurningNumber_eq_sum_components hV]
  have hsum : ∀ C ∈ (H.finite_components hV).toFinset, (H.induce C).lazyBurningNumber = 1 := by
    intro C hC
    have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
    have hVC : V(H.induce C).Finite := by
      rw [induce_vertexSet]
      exact hV.subset Set.inter_subset_left
    have hconnC : (H.induce C).IsConnected := H.isConnected_induce_of_mem_components hC'
    have huC : (H.induce C).IsUniform 2 := fun e he ↦ hu e (mem_induce_edgeSet_iff.mp he).1
    exact hconnC.lazyBurningNumber_eq_one_of_isUniform_two hVC huC
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one, componentCount_def,
    Set.ncard_eq_toFinset_card H.components (H.finite_components hV)]

/-- In the edgeless hypergraph `trivialOn s`, the lazy burning closure of `B` is `B`. -/
@[simp]
theorem trivialOn_lazyBurnClosure (s B : Set V) : (trivialOn s).lazyBurnClosure B = B := by
  have hiter : ∀ n : ℕ, ((trivialOn s).lazyBurnStep)^[n] B = B := fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, trivialOn_lazyBurnStep]) n
  ext v
  simp [mem_lazyBurnClosure, hiter]

/-- A subset `B` is a lazy burning set of `trivialOn s` iff `B = s`. -/
theorem isLazyBurningSet_trivialOn_iff {s B : Set V} :
    (trivialOn s).IsLazyBurningSet B ↔ B = s := by
  simp [Set.Subset.antisymm_iff]

/-- The edgeless hypergraph `trivialOn s` has lazy burning number `s.ncard`. -/
@[simp]
theorem trivialOn_lazyBurningNumber (s : Set V) :
    (trivialOn s).lazyBurningNumber = s.ncard := by
  rw [lazyBurningNumber_def]
  have hset : {k : ℕ | ∃ B : Set V, (trivialOn s).IsLazyBurningSet B ∧ B.ncard = k} =
      {s.ncard} := by
    ext k
    simp only [Set.mem_ofPred_eq, isLazyBurningSet_trivialOn_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨B, hBs, hk⟩ ↦ hBs ▸ hk.symm, fun hk ↦ ⟨s, rfl, hk.symm⟩⟩
  rw [hset, csInf_singleton]

end Evaluations

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section NonVacuityWitnesses

/-- `[Nontrivial]` witness on `Fin 4` with hyperedges `{{0, 1, 2}, {1, 3}, {2, 3}}`: `{1}` is a
lazy burning set (and `H.leviLift {1}` is a zero forcing set of `H.leviGraph`), whereas `∅` is not
(and `H.leviLift ∅` is not a zero forcing set), giving `H.lazyBurningNumber = 1`. -/
theorem exists_lazyBurningNumber_eq_one_fin_four :
    ∃ H : Hypergraph (Fin 4),
      H.IsLazyBurningSet {1} ∧ ¬ H.IsLazyBurningSet ∅ ∧ H.lazyBurningNumber = 1 ∧
        H.leviGraph.IsZeroForcingSet (H.leviLift {1}) ∧
        ¬ H.leviGraph.IsZeroForcingSet (H.leviLift ∅) := by
  let e₁ : Set (Fin 4) := {0, 1, 2}
  let e₂ : Set (Fin 4) := {1, 3}
  let e₃ : Set (Fin 4) := {2, 3}
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e₁, e₂, e₃}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have h1 : (1 : Fin 4) ∈ H.lazyBurnClosure {1} :=
    H.subset_lazyBurnClosure {1} (Set.mem_singleton 1)
  have h3 : (3 : Fin 4) ∈ (H.lazyBurnStep)^[1] {1} := by
    refine mem_lazyBurnStep.mpr (Or.inr ⟨e₂, Or.inr (Or.inl rfl), by simp [e₂], fun x hx ↦ ?_⟩)
    rcases hx with ⟨hxmem, hxne⟩
    rcases hxmem with rfl | rfl
    · exact rfl
    · exact absurd rfl hxne
  have h2 : (2 : Fin 4) ∈ (H.lazyBurnStep)^[2] {1} := by
    rw [Function.iterate_succ_apply']
    refine mem_lazyBurnStep.mpr (Or.inr ⟨e₃, Or.inr (Or.inr rfl), by simp [e₃], fun x hx ↦ ?_⟩)
    rcases hx with ⟨hxmem, hxne⟩
    rcases hxmem with rfl | rfl
    · exact absurd rfl hxne
    · exact h3
  have h0 : (0 : Fin 4) ∈ (H.lazyBurnStep)^[3] {1} := by
    rw [Function.iterate_succ_apply']
    refine mem_lazyBurnStep.mpr (Or.inr ⟨e₁, Or.inl rfl, by simp [e₁], fun x hx ↦ ?_⟩)
    rcases hx with ⟨hxmem, hxne⟩
    rcases hxmem with rfl | rfl | rfl
    · exact absurd rfl hxne
    · exact H.subset_lazyBurnStep _ (H.subset_lazyBurnStep _ (Set.mem_singleton 1))
    · exact h2
  have hLB1 : H.IsLazyBurningSet {1} := by
    refine ⟨Set.subset_univ _, fun v _ ↦ ?_⟩
    fin_cases v
    · exact H.lazyBurnStep_iterate_subset_lazyBurnClosure {1} 3 h0
    · exact h1
    · exact H.lazyBurnStep_iterate_subset_lazyBurnClosure {1} 2 h2
    · exact H.lazyBurnStep_iterate_subset_lazyBurnClosure {1} 1 h3
  have hns : ∀ e ∈ E(H), e.Nonempty → e.Nontrivial := by
    rintro e (rfl | rfl | rfl) _
    · exact ⟨0, by simp [e₁], 1, by simp [e₁], by decide⟩
    · exact ⟨1, by simp [e₂], 3, by simp [e₂], by decide⟩
    · exact ⟨2, by simp [e₃], 3, by simp [e₃], by decide⟩
  have hge1 : 1 ≤ H.lazyBurningNumber :=
    H.one_le_lazyBurningNumber_of_nontrivial_edges (Set.toFinite _) ⟨0, Set.mem_univ 0⟩ hns
  have hle1 : H.lazyBurningNumber ≤ 1 :=
    (H.lazyBurningNumber_le_of_isLazyBurningSet hLB1).trans_eq (Set.ncard_singleton (1 : Fin 4))
  have hnum1 : H.lazyBurningNumber = 1 := le_antisymm hle1 hge1
  have hnot0 : ¬ H.IsLazyBurningSet ∅ := fun h0 ↦ by
    have hle := H.le_lazyBurningNumber_iff.mp hge1 ∅ h0
    simp at hle
  refine ⟨H, hLB1, hnot0, hnum1,
    (isLazyBurningSet_iff_isZeroForcingSet_leviGraph (Set.subset_univ _)).mp hLB1, ?_⟩
  rwa [← isLazyBurningSet_iff_isZeroForcingSet_leviGraph (Set.empty_subset _)]

/-- `[Nontrivial]` singleton-hyperedge witness on `Fin 2` with `E = {{0}, {0, 1}}`: `∅` is a lazy
burning set under `lazyBurnStep` (and `H.leviLift ∅` is a zero forcing set of `H.leviGraph`),
giving `H.lazyBurningNumber = 0`, whereas `H.nonSingletonBurnStep ∅ = ∅` and
`H.burningNumber = 2`. -/
theorem exists_singleton_edge_lazyBurning_fin_two :
    ∃ H : Hypergraph (Fin 2),
      H.IsLazyBurningSet ∅ ∧ H.lazyBurningNumber = 0 ∧
        H.leviGraph.IsZeroForcingSet (H.leviLift ∅) ∧
        H.nonSingletonBurnStep ∅ = ∅ ∧ H.burningNumber = 2 := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {{0}, {0, 1}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have h0_1 : (0 : Fin 2) ∈ (H.lazyBurnStep)^[1] ∅ := by
    refine mem_lazyBurnStep.mpr (Or.inr ⟨{0}, Or.inl rfl, Set.mem_singleton 0, ?_⟩)
    simp
  have h1_2 : (1 : Fin 2) ∈ (H.lazyBurnStep)^[2] ∅ := by
    rw [Function.iterate_succ_apply']
    refine mem_lazyBurnStep.mpr (Or.inr ⟨{0, 1}, Or.inr rfl, by simp, fun x hx ↦ ?_⟩)
    rcases hx with ⟨rfl | rfl, hxne⟩
    · exact h0_1
    · exact absurd rfl hxne
  have hLB0 : H.IsLazyBurningSet ∅ := by
    refine ⟨Set.empty_subset _, fun v _ ↦ ?_⟩
    fin_cases v
    · exact H.lazyBurnStep_iterate_subset_lazyBurnClosure ∅ 1 h0_1
    · exact H.lazyBurnStep_iterate_subset_lazyBurnClosure ∅ 2 h1_2
  have hnum0 : H.lazyBurningNumber = 0 :=
    Nat.eq_zero_of_le_zero ((H.lazyBurningNumber_le_of_isLazyBurningSet hLB0).trans_eq
      (Set.ncard_empty (Fin 2)))
  let x : Fin 2 → Fin 2 := ![0, 1]
  have hx1 : H.burnRoundSet x 1 = {0} := by
    rw [burnRoundSet_succ, burnRoundSet_zero, nonSingletonBurnStep_empty, Set.union_empty]
    simp [x]
  have hx2 : H.burnRoundSet x 2 = {0, 1} := by
    rw [burnRoundSet_succ, hx1]
    ext v
    fin_cases v <;> simp [x, H]
  have hseq2 : H.IsBurningSeq 2 x := by
    refine ⟨fun t ↦ ⟨Set.mem_univ _, ?_⟩, fun v _ ↦ ?_⟩
    · fin_cases t
      · simp [x]
      · rw [hx1]
        simp [x]
    · rw [hx2]
      fin_cases v <;> simp
  have hble2 : H.burningNumber ≤ 2 := H.burningNumber_le_of_isBurningSeq hseq2
  have hbge2 : 2 ≤ H.burningNumber := by
    rw [burningNumber_def]
    refine le_csInf ?_ ?_
    · exact ⟨2, x, hseq2⟩
    · rintro k ⟨y, hy⟩
      by_contra hlt
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · have h0 := hy.2 (Set.mem_univ 0)
        simp at h0
      · have hy1 : H.burnRoundSet y 1 = {y 0} := by
          rw [burnRoundSet_succ, burnRoundSet_zero, nonSingletonBurnStep_empty, Set.union_empty]
          simp
        have h0 := hy.2 (Set.mem_univ 0)
        have h1 := hy.2 (Set.mem_univ 1)
        rw [hy1, Set.mem_singleton_iff] at h0 h1
        have h01 : (0 : Fin 2) = 1 := h0.trans h1.symm
        exact absurd h01 (by decide)
  exact ⟨H, hLB0, hnum0, (isLazyBurningSet_iff_isZeroForcingSet_leviGraph
    (Set.empty_subset _)).mp hLB0, H.nonSingletonBurnStep_empty, le_antisymm hble2 hbge2⟩

end NonVacuityWitnesses

end Hypergraph

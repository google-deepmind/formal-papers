module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability

/-!
# Basis Exchange Graph and Basis Exchange Walk on Matroids

This module develops the basis carrier `Matroid.BasisSet M`, the basis exchange graph
`Matroid.BasisSet.basisExchangeGraph M`, up-step neighborhoods `Matroid.upNeighbors`, and the
down-up (basis exchange) Markov kernel `Matroid.basisExchangeWalk M hrk` on finite positive-rank
matroids, together with the equivalence between positive `t`-step iterated kernel transition
probabilities and shortest-path distance at most `t` in the basis exchange graph.

## Main declarations

- `Matroid.BasisSet`, `Matroid.BasisSet.toSet`, `Matroid.BasisSet.isBase`,
  `Matroid.BasisSet.subset_ground`, `Matroid.BasisSet.ext`, `Matroid.BasisSet.mk`,
  `Matroid.BasisSet.encard_eq_eRank`, `Matroid.BasisSet.ncard_eq_rank`,
  `Matroid.BasisSet.toFinset`, `Matroid.instNonemptyBasisSet`, `Matroid.instFiniteBasisSet`,
  `Matroid.instFintypeBasisSet`, `Matroid.instMeasurableSpaceBasisSet`,
  `Matroid.instDiscreteMeasurableSpaceBasisSet`: basis carrier on `Set α` and canonical instances.
- `Matroid.BasisSet.basisExchangeGraph`, `Matroid.BasisSet.basisExchangeGraph_adj_iff`,
  `Matroid.BasisSet.basisExchangeGraph_adj_iff_ncard`,
  `Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj`,
  `Matroid.BasisSet.basisExchangeGraph_reachable`,
  `Matroid.BasisSet.basisExchangeGraph_connected`, `Matroid.BasisSet.basisExchangeGraph_dist_eq`,
  `Matroid.BasisSet.basisExchangeGraph_dist_triangle`: basis exchange graph, single-element
  exchange adjacency, connectedness, and shortest-path distance `dist S T = (S \ T).ncard`.
- `Matroid.upNeighbors`, `Matroid.mem_upNeighbors_iff`, `Matroid.upNeighbors_subset_ground`,
  `Matroid.finite_upNeighbors`, `Matroid.upNeighborsFinset`, `Matroid.mem_upNeighbors_self`,
  `Matroid.disjoint_upNeighbors_sdiff`, `Matroid.ncard_upNeighbors_pos`,
  `Matroid.ncard_upNeighbors_add_rank_sub_one_le`, `Matroid.ncard_upNeighbors_le`: up-step
  exchange neighborhoods and cardinality bounds.
- `Matroid.basisExchangeWeight`, `Matroid.basisExchangeWeight_sum_eq_one`,
  `Matroid.basisExchangePMF`, `Matroid.basisExchangeWalk`,
  `Matroid.instIsMarkovKernelBasisExchangeWalk`, `Matroid.basisExchangeWalk_apply_singleton`,
  `Matroid.basisExchangeWalk_apply_singleton_toReal`, `Matroid.basisExchangeWalk_apply_self`,
  `Matroid.basisExchangeWalk_apply_of_adj`,
  `Matroid.basisExchangeWalk_apply_eq_zero_of_two_le_dist`,
  `Matroid.basisExchangeWalk_apply_pos_iff`, `Matroid.basisExchangeWalk_pow_apply_pos_iff`,
  `Matroid.basisExchangeGraph_dist_eq_sInf`, `Matroid.basisExchangeWalk_reaches`,
  `Matroid.isIrreducible_count_basisExchangeWalk`,
  `Matroid.exists_unif_two_four_basisExchangeWalk_witness`: basis exchange Markov kernel,
  closed-form transition laws, `t`-step iterated kernel path metric identity, irreducibility,
  and uniform matroid `Matroid.unif 2 4` witness.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Matroid

/-! ### 1. Basis Vertex Carrier and Canonical Instances -/

section BasisSetCarrier

variable {α : Type*}

/-- The subtype of bases `B : Set α` of a matroid `M : Matroid α`. -/
@[expose] def BasisSet (M : Matroid α) : Type _ := { B : Set α // M.IsBase B }

namespace BasisSet

/-- Underlying `Set α` of a basis `B : BasisSet M`. -/
def toSet {M : Matroid α} (B : BasisSet M) : Set α := B.val

/-- Definitional formula for `Matroid.BasisSet.toSet`. -/
theorem toSet_def {M : Matroid α} (B : BasisSet M) : B.toSet = B.val := by rfl

/-- `B.toSet` coincides with `B.val`. -/
@[simp] theorem toSet_eq_val {M : Matroid α} (B : BasisSet M) : B.toSet = B.val := by rfl

/-- Every `B : BasisSet M` is a base of `M`. -/
theorem isBase {M : Matroid α} (B : BasisSet M) : M.IsBase B.val := B.property

/-- Every `B : BasisSet M` is contained in the ground set `M.E`. -/
theorem subset_ground {M : Matroid α} (B : BasisSet M) : B.val ⊆ M.E := B.isBase.subset_ground

/-- Extensionality for `Matroid.BasisSet M`. -/
@[ext] theorem ext {M : Matroid α} {S T : BasisSet M} (h : S.val = T.val) : S = T := Subtype.ext h

/-- Construct a `BasisSet M` from a subset `B : Set α` and a proof that `B` is a base of `M`. -/
def mk {M : Matroid α} (B : Set α) (hB : M.IsBase B) : BasisSet M := ⟨B, hB⟩

/-- Definitional formula for `Matroid.BasisSet.mk`. -/
theorem mk_def {M : Matroid α} (B : Set α) (hB : M.IsBase B) : mk B hB = ⟨B, hB⟩ := by rfl

/-- Underlying set of `BasisSet.mk B hB`. -/
@[simp] theorem val_mk {M : Matroid α} (B : Set α) (hB : M.IsBase B) : (mk B hB).val = B := by rfl

/-- `toSet` applied to `BasisSet.mk B hB` recovers `B`. -/
theorem toSet_mk {M : Matroid α} (B : Set α) (hB : M.IsBase B) : (mk B hB).toSet = B := by
  rfl

/-- Every basis `B : BasisSet M` has extended cardinality `M.eRank`. -/
@[simp, grind =] theorem encard_eq_eRank {M : Matroid α} (B : BasisSet M) :
    B.val.encard = M.eRank := B.isBase.encard_eq_eRank

/-- Every basis `B : BasisSet M` has natural cardinality `M.rank`. -/
@[simp, grind =] theorem ncard_eq_rank {M : Matroid α} (B : BasisSet M) : B.val.ncard = M.rank :=
  B.isBase.ncard_eq_rank

/-- Finite-set view `B.toFinset : Finset α` of a basis `B` on a finite-rank matroid. -/
noncomputable def toFinset {M : Matroid α} [M.RankFinite] (B : BasisSet M) : Finset α :=
  B.isBase.finite.toFinset

/-- Definitional formula for `Matroid.BasisSet.toFinset`. -/
theorem toFinset_def {M : Matroid α} [M.RankFinite] (B : BasisSet M) :
    B.toFinset = B.isBase.finite.toFinset := by rfl

/-- Coercion of `B.toFinset` to `Set α` recovers `B.val`. -/
@[simp] theorem coe_toFinset {M : Matroid α} [M.RankFinite] (B : BasisSet M) :
    (B.toFinset : Set α) = B.val := by rw [toFinset_def, Set.Finite.coe_toFinset]

/-- Membership in `B.toFinset` agrees with membership in `B.val`. -/
@[simp] theorem mem_toFinset {M : Matroid α} [M.RankFinite] (B : BasisSet M) {x : α} :
    x ∈ B.toFinset ↔ x ∈ B.val := by rw [toFinset_def, Set.Finite.mem_toFinset]

/-- Cardinality of `B.toFinset` equals `M.rank`. -/
@[simp, grind =] theorem card_toFinset {M : Matroid α} [M.RankFinite] (B : BasisSet M) :
    B.toFinset.card = M.rank := by rw [← Set.ncard_coe_finset, coe_toFinset, B.ncard_eq_rank]

end BasisSet

/-- Every matroid admits at least one basis, so `BasisSet M` is nonempty. -/
instance instNonemptyBasisSet (M : Matroid α) : Nonempty (BasisSet M) :=
  let ⟨B, hB⟩ := M.exists_isBase; ⟨⟨B, hB⟩⟩

/-- Finite instance on `BasisSet M` whenever `M` has finite ground set. -/
instance instFiniteBasisSet (M : Matroid α) [M.Finite] : Finite (BasisSet M) := by
  let _ : Finite ↑(𝒫 M.E) := M.ground_finite.powerset.to_subtype
  exact Finite.of_injective (fun B : BasisSet M ↦ (⟨B.val, B.subset_ground⟩ : ↑(𝒫 M.E)))
    fun S T h ↦ BasisSet.ext (congrArg (Subtype.val : ↑(𝒫 M.E) → Set α) h)

/-- `Fintype` instance on `BasisSet M` whenever `M` has finite ground set. -/
noncomputable instance instFintypeBasisSet (M : Matroid α) [M.Finite] : Fintype (BasisSet M) :=
  Fintype.ofFinite (BasisSet M)

/-- Discrete measurable space on `BasisSet M`. -/
instance instMeasurableSpaceBasisSet (M : Matroid α) : MeasurableSpace (BasisSet M) := ⊤

/-- Every subset of `BasisSet M` is measurable. -/
instance instDiscreteMeasurableSpaceBasisSet (M : Matroid α) :
    DiscreteMeasurableSpace (BasisSet M) := ⟨fun _ ↦ trivial⟩

end BasisSetCarrier

/-! ### 2. Basis Exchange Graph and Shortest-Path Metric -/

section BasisExchangeGraph

variable {α : Type*}

namespace BasisSet

/-- The **basis exchange graph** on `BasisSet M`, in which two bases `S` and `T` are adjacent
iff `(S.val \ T.val).encard = 1`. -/
def basisExchangeGraph (M : Matroid α) : SimpleGraph (BasisSet M) :=
  SimpleGraph.fromRel fun S T ↦ (S.val \ T.val).encard = 1

/-- Definitional formula for `Matroid.BasisSet.basisExchangeGraph`. -/
theorem basisExchangeGraph_def (M : Matroid α) :
    basisExchangeGraph M = SimpleGraph.fromRel fun S T ↦ (S.val \ T.val).encard = 1 := by rfl

/-- Adjacency in `basisExchangeGraph M` holds iff `(S.val \ T.val).encard = 1`. -/
@[simp, grind =] theorem basisExchangeGraph_adj_iff (M : Matroid α) (S T : BasisSet M) :
    (basisExchangeGraph M).Adj S T ↔ (S.val \ T.val).encard = 1 := by
  rw [basisExchangeGraph_def, SimpleGraph.fromRel_adj,
    T.isBase.encard_sdiff_eq S.isBase, or_self]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩; rintro rfl; simp at h

/-- Natural-cardinality characterization of adjacency in `basisExchangeGraph M`. -/
theorem basisExchangeGraph_adj_iff_ncard (M : Matroid α) (S T : BasisSet M) :
    (basisExchangeGraph M).Adj S T ↔ (S.val \ T.val).ncard = 1 := by
  rw [basisExchangeGraph_adj_iff, Set.encard_eq_one, Set.ncard_eq_one]

/-- Adjacent bases `S` and `T` in `basisExchangeGraph M` differ by a single element swap. -/
theorem exists_sdiff_eq_of_basisExchangeGraph_adj {M : Matroid α} {S T : BasisSet M}
    (hadj : (basisExchangeGraph M).Adj S T) :
    ∃ s t : α, s ∈ S.val ∧ s ∉ T.val ∧ t ∈ T.val ∧ t ∉ S.val ∧
      s ≠ t ∧ S.val \ T.val = {s} ∧ T.val \ S.val = {t} ∧ S.val \ {s} = T.val \ {t} := by
  have h1 : (S.val \ T.val).encard = 1 := (basisExchangeGraph_adj_iff M S T).mp hadj
  have h2 : (T.val \ S.val).encard = 1 := (S.isBase.encard_sdiff_eq T.isBase).symm.trans h1
  obtain ⟨s, hs⟩ := Set.encard_eq_one.mp h1; obtain ⟨t, ht⟩ := Set.encard_eq_one.mp h2
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  refine ⟨s, t, hs_mem.1, hs_mem.2, ht_mem.1, ht_mem.2,
    fun h ↦ hs_mem.2 (h ▸ ht_mem.1), hs, ht, ?_⟩
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxS, hxs⟩ ↦ ⟨by_contra fun hxT ↦ hxs (Set.mem_singleton_iff.mp (hs ▸ ⟨hxS, hxT⟩)),
      fun hxt ↦ ht_mem.2 (hxt ▸ hxS)⟩,
    fun ⟨hxT, hxt⟩ ↦ ⟨by_contra fun hxS ↦ hxt (Set.mem_singleton_iff.mp (ht ▸ ⟨hxT, hxS⟩)),
      fun hxs ↦ hs_mem.2 (hxs ▸ hxT)⟩⟩

private lemma exists_walk_length_eq_ncard_sdiff (M : Matroid α) [M.RankFinite] :
    ∀ n : ℕ, ∀ S T : BasisSet M, (S.val \ T.val).ncard = n →
      ∃ p : (basisExchangeGraph M).Walk S T, p.length = n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S T hn
    have hfin : (S.val \ T.val).Finite := S.isBase.finite.sdiff
    cases n with
    | zero =>
      have hsdiff : S.val \ T.val = ∅ := (Set.ncard_eq_zero hfin).mp hn
      have heq : S = T :=
        BasisSet.ext (S.isBase.eq_of_subset_isBase T.isBase (Set.sdiff_eq_empty.mp hsdiff))
      subst heq; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ m =>
      obtain ⟨s, hs⟩ := (Set.ncard_pos hfin).mp (hn ▸ Nat.succ_pos m)
      obtain ⟨t, ht, hB₁, _⟩ := S.isBase.symmetric_exchange T.isBase hs
      have hts : t ≠ s := fun h ↦ ht.2 (h ▸ hs.1)
      let S' : BasisSet M := ⟨insert t (S.val \ {s}), hB₁⟩
      have hadj : (basisExchangeGraph M).Adj S S' := by
        rw [basisExchangeGraph_adj_iff]
        have hsdiff : S.val \ S'.val = {s} := by
          ext x; simp only [S', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨hxS, hx_not⟩ ↦ by_contra fun hxs ↦ hx_not (Or.inr ⟨hxS, hxs⟩), ?_⟩
          rintro rfl; exact ⟨hs.1, fun h' ↦ h'.elim hts.symm fun h'' ↦ h''.2 rfl⟩
        rw [hsdiff, Set.encard_singleton]
      have hsdiff' : S'.val \ T.val = (S.val \ T.val) \ {s} := by
        ext x; simp only [S', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hxS', hxT⟩ ↦ hxS'.elim (fun h ↦ (hxT (h ▸ ht.1)).elim)
          fun ⟨hxS, hxs⟩ ↦ ⟨⟨hxS, hxT⟩, hxs⟩,
          fun ⟨⟨hxS, hxT⟩, hxs⟩ ↦ ⟨Or.inr ⟨hxS, hxs⟩, hxT⟩⟩
      have hcard' : (S'.val \ T.val).ncard = m := by
        have hstep := Set.ncard_sdiff_singleton_add_one hs hfin; rw [hsdiff']; omega
      obtain ⟨q, hq⟩ := ih m (Nat.lt_succ_self m) S' T hcard'
      exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- Every two bases of a finite-rank matroid are reachable in `basisExchangeGraph M`. -/
theorem basisExchangeGraph_reachable (M : Matroid α) [M.RankFinite] (S T : BasisSet M) :
    (basisExchangeGraph M).Reachable S T :=
  (exists_walk_length_eq_ncard_sdiff M (S.val \ T.val).ncard S T rfl).elim fun p _ ↦ p.reachable

/-- On any finite-rank matroid `M`, `Matroid.BasisSet.basisExchangeGraph M` is connected. -/
theorem basisExchangeGraph_connected (M : Matroid α) [M.RankFinite] :
    (basisExchangeGraph M).Connected := ⟨basisExchangeGraph_reachable M⟩

private lemma ncard_sdiff_le_walk_length {M : Matroid α} [M.RankFinite] {S T : BasisSet M}
    (p : (basisExchangeGraph M).Walk S T) : (S.val \ T.val).ncard ≤ p.length := by
  induction p with
  | nil => simp
  | @cons A B C hadj q ih =>
    obtain ⟨s, _, _, _, _, _, _, hs, _, _⟩ := exists_sdiff_eq_of_basisExchangeGraph_adj hadj
    have hsub : A.val \ C.val ⊆ insert s (B.val \ C.val) := fun x hx ↦
      by_cases (fun hxB : x ∈ B.val ↦ Or.inr ⟨hxB, hx.2⟩)
        (fun hxB ↦ Or.inl (Set.mem_singleton_iff.mp (hs ▸ ⟨hx.1, hxB⟩)))
    calc (A.val \ C.val).ncard
        ≤ (insert s (B.val \ C.val)).ncard :=
          Set.ncard_le_ncard hsub (B.isBase.finite.sdiff.insert s)
      _ ≤ (B.val \ C.val).ncard + 1 := Set.ncard_insert_le s (B.val \ C.val)
      _ ≤ q.length + 1 := Nat.add_le_add_right ih 1
      _ = (SimpleGraph.Walk.cons hadj q).length := rfl

/-- Exact shortest-path distance in `basisExchangeGraph M`: `dist S T = (S \ T).ncard`. -/
theorem basisExchangeGraph_dist_eq (M : Matroid α) [M.RankFinite] (S T : BasisSet M) :
    (basisExchangeGraph M).dist S T = (S.val \ T.val).ncard := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_ncard_sdiff M (S.val \ T.val).ncard S T rfl
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (basisExchangeGraph_reachable M S T).exists_walk_length_eq_edist
    rw [← (basisExchangeGraph_reachable M S T).coe_dist_eq_edist, Nat.cast_inj] at hp
    exact (ncard_sdiff_le_walk_length p).trans_eq hp

/-- Triangle inequality for shortest-path distance in `basisExchangeGraph M`. -/
theorem basisExchangeGraph_dist_triangle (M : Matroid α) [M.RankFinite]
    (S U T : BasisSet M) : (basisExchangeGraph M).dist S T ≤
      (basisExchangeGraph M).dist S U + (basisExchangeGraph M).dist U T := by
  rw [basisExchangeGraph_dist_eq, basisExchangeGraph_dist_eq, basisExchangeGraph_dist_eq]
  have hsub : S.val \ T.val ⊆ (S.val \ U.val) ∪ (U.val \ T.val) := fun x hx ↦
    by_cases (fun hxU : x ∈ U.val ↦ Or.inr ⟨hxU, hx.2⟩) (fun hxU ↦ Or.inl ⟨hx.1, hxU⟩)
  exact (Set.ncard_le_ncard hsub (S.isBase.finite.sdiff.union U.isBase.finite.sdiff)).trans
    (Set.ncard_union_le _ _)

end BasisSet
end BasisExchangeGraph

/-! ### 3. Up-Step Neighborhoods -/

section UpNeighbors

variable {α : Type*}

/-- Up-step neighborhood `{x : insert x (B \ {u}) is a base of M}`. -/
def upNeighbors (M : Matroid α) (B : Set α) (u : α) : Set α :=
  { x | M.IsBase (insert x (B \ {u})) }

/-- Definitional formula for `Matroid.upNeighbors`. -/
theorem upNeighbors_def (M : Matroid α) (B : Set α) (u : α) :
    M.upNeighbors B u = { x | M.IsBase (insert x (B \ {u})) } := by rfl

/-- Membership characterization for `Matroid.upNeighbors`. -/
@[simp, grind =] theorem mem_upNeighbors_iff (M : Matroid α) (B : Set α) (u x : α) :
    x ∈ M.upNeighbors B u ↔ M.IsBase (insert x (B \ {u})) := by rfl

/-- Every element of `M.upNeighbors B u` lies in the ground set `M.E`. -/
theorem upNeighbors_subset_ground (M : Matroid α) (B : Set α) (u : α) :
    M.upNeighbors B u ⊆ M.E :=
  fun x hx ↦ ((mem_upNeighbors_iff M B u x).mp hx).subset_ground (Set.mem_insert x _)

/-- On a finite matroid `M`, every up-step neighborhood `M.upNeighbors B u` is finite. -/
theorem finite_upNeighbors (M : Matroid α) [M.Finite] (B : Set α) (u : α) :
    (M.upNeighbors B u).Finite :=
  M.ground_finite.subset (M.upNeighbors_subset_ground B u)

/-- Finite-set view `M.upNeighborsFinset B u` of `M.upNeighbors B u` on a finite matroid. -/
noncomputable def upNeighborsFinset (M : Matroid α) [M.Finite] (B : Set α) (u : α) : Finset α :=
  (M.finite_upNeighbors B u).toFinset

/-- Definitional formula for `Matroid.upNeighborsFinset`. -/
theorem upNeighborsFinset_def (M : Matroid α) [M.Finite] (B : Set α) (u : α) :
    M.upNeighborsFinset B u = (M.finite_upNeighbors B u).toFinset := by rfl

/-- Coercion of `M.upNeighborsFinset B u` to `Set α` recovers `M.upNeighbors B u`. -/
@[simp] theorem coe_upNeighborsFinset (M : Matroid α) [M.Finite] (B : Set α) (u : α) :
    (M.upNeighborsFinset B u : Set α) = M.upNeighbors B u := by
  rw [upNeighborsFinset_def, Set.Finite.coe_toFinset]

/-- Membership in `M.upNeighborsFinset B u` agrees with membership in `M.upNeighbors B u`. -/
@[simp] theorem mem_upNeighborsFinset (M : Matroid α) [M.Finite] (B : Set α) (u x : α) :
    x ∈ M.upNeighborsFinset B u ↔ x ∈ M.upNeighbors B u := by
  rw [upNeighborsFinset_def, Set.Finite.mem_toFinset]

/-- Cardinality of `M.upNeighborsFinset B u` equals `(M.upNeighbors B u).ncard`. -/
@[simp] theorem card_upNeighborsFinset (M : Matroid α) [M.Finite] (B : Set α) (u : α) :
    (M.upNeighborsFinset B u).card = (M.upNeighbors B u).ncard := by
  rw [← Set.ncard_coe_finset, coe_upNeighborsFinset]

/-- Every element `u ∈ B` of a base `B` belongs to `M.upNeighbors B u`. -/
theorem mem_upNeighbors_self {M : Matroid α} {B : Set α} (hB : M.IsBase B) {u : α} (hu : u ∈ B) :
    u ∈ M.upNeighbors B u := by
  rw [mem_upNeighbors_iff, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hu]; exact hB

/-- For any base `B` and `u ∈ B`, `M.upNeighbors B u` is disjoint from `B \ {u}`. -/
theorem disjoint_upNeighbors_sdiff {M : Matroid α} {B : Set α} (hB : M.IsBase B) {u : α}
    (hu : u ∈ B) : Disjoint (M.upNeighbors B u) (B \ {u}) := by
  rw [Set.disjoint_left]; intro x hxN hxB
  rw [mem_upNeighbors_iff, Set.insert_eq_of_mem hxB] at hxN
  exact (Set.mem_sdiff_singleton.mp ((hxN.eq_of_subset_isBase hB Set.sdiff_subset).symm ▸ hu)).2 rfl

/-- On a finite matroid `M`, `(M.upNeighbors B u).ncard` is positive for `u ∈ B`. -/
theorem ncard_upNeighbors_pos {M : Matroid α} [M.Finite] {B : Set α} (hB : M.IsBase B)
    {u : α} (hu : u ∈ B) : 0 < (M.upNeighbors B u).ncard :=
  (Set.ncard_pos (M.finite_upNeighbors B u)).mpr ⟨u, mem_upNeighbors_self hB hu⟩

/-- Upper bound `(M.upNeighbors B u).ncard + (M.rank - 1) ≤ M.E.ncard` for `u ∈ B`. -/
theorem ncard_upNeighbors_add_rank_sub_one_le {M : Matroid α} [M.Finite] {B : Set α}
    (hB : M.IsBase B) {u : α} (hu : u ∈ B) :
    (M.upNeighbors B u).ncard + (M.rank - 1) ≤ M.E.ncard := by
  have hsub : M.upNeighbors B u ∪ (B \ {u}) ⊆ M.E :=
    Set.union_subset (M.upNeighbors_subset_ground B u) (Set.sdiff_subset.trans hB.subset_ground)
  have hunion : (M.upNeighbors B u).ncard + (B \ {u}).ncard ≤ M.E.ncard := by
    rw [← Set.ncard_union_eq (disjoint_upNeighbors_sdiff hB hu)
      (M.finite_upNeighbors B u) hB.finite.sdiff]
    exact Set.ncard_le_ncard hsub M.ground_finite
  have hsdiff : (B \ {u}).ncard = M.rank - 1 := by
    have hstep := Set.ncard_sdiff_singleton_add_one hu hB.finite
    rw [hB.ncard_eq_rank] at hstep; omega
  rwa [hsdiff] at hunion

/-- Upper bound `(M.upNeighbors B u).ncard ≤ M.E.ncard - M.rank + 1` for `u ∈ B`. -/
theorem ncard_upNeighbors_le {M : Matroid α} [M.Finite] {B : Set α} (hB : M.IsBase B)
    {u : α} (hu : u ∈ B) : (M.upNeighbors B u).ncard ≤ M.E.ncard - M.rank + 1 := by
  have h := ncard_upNeighbors_add_rank_sub_one_le hB hu
  have hrk : 0 < M.rank := hB.ncard_eq_rank ▸ (Set.ncard_pos hB.finite).mpr ⟨u, hu⟩
  have hrkE : M.rank ≤ M.E.ncard :=
    hB.ncard_eq_rank ▸ Set.ncard_le_ncard hB.subset_ground M.ground_finite
  omega

end UpNeighbors

/-! ### 4. Basis Exchange Walk Markov Kernel and Induced Path Metric -/

section BasisExchangeWalk

variable {α : Type*}

/-- One-step transition weight `P(S, {T})` in `ℝ≥0∞` for the basis exchange walk on `M`. -/
noncomputable def basisExchangeWeight (M : Matroid α) [M.Finite] (S T : BasisSet M) : ℝ≥0∞ :=
  ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u, ({T.val} : Set (Set α)).indicator
    (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
    (insert x (S.val \ {u}))

/-- Definitional formula for `Matroid.basisExchangeWeight`. -/
theorem basisExchangeWeight_def (M : Matroid α) [M.Finite] (S T : BasisSet M) :
    basisExchangeWeight M S T =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u, ({T.val} : Set (Set α)).indicator
        (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
        (insert x (S.val \ {u})) := by rfl

/-- Row-sum normalization of `Matroid.basisExchangeWeight` on a finite positive-rank matroid. -/
theorem basisExchangeWeight_sum_eq_one (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S : BasisSet M) : ∑ T : BasisSet M, basisExchangeWeight M S T = 1 := by
  classical
  simp_rw [basisExchangeWeight_def, Set.indicator_apply, Set.mem_singleton_iff]
  rw [Finset.sum_comm]
  have houter : ∀ u ∈ S.toFinset, (∑ T : BasisSet M, ∑ x ∈ M.upNeighborsFinset S.val u,
      if insert x (S.val \ {u}) = T.val then
        ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹
      else 0) = (M.rank : ℝ≥0∞)⁻¹ := fun u hu ↦ by
    have huS : u ∈ S.val := S.mem_toFinset.mp hu; rw [Finset.sum_comm]
    have hinner : ∀ x ∈ M.upNeighborsFinset S.val u, (∑ T : BasisSet M,
        if insert x (S.val \ {u}) = T.val then
          ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹
        else 0) = ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹ := fun x hx ↦ by
      have hxN : M.IsBase (insert x (S.val \ {u})) :=
        (M.mem_upNeighbors_iff S.val u x).mp ((M.mem_upNeighborsFinset S.val u x).mp hx)
      let T₀ : BasisSet M := ⟨insert x (S.val \ {u}), hxN⟩
      have hiff : ∀ T : BasisSet M, insert x (S.val \ {u}) = T.val ↔ T = T₀ := fun T ↦
        ⟨fun h ↦ BasisSet.ext h.symm, fun h ↦ h ▸ rfl⟩
      simp_rw [hiff, Finset.sum_ite_eq' Finset.univ T₀,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ T₀)).elim]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, M.card_upNeighborsFinset, nsmul_eq_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, mul_comm ((M.upNeighbors S.val u).ncard : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ncard_upNeighbors_pos S.isBase huS).ne')
        (ENNReal.natCast_ne_top _), mul_one]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, S.card_toFinset, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hrk.ne') (ENNReal.natCast_ne_top _)]

/-- One-step transition PMF of the basis exchange walk starting at `S`. -/
noncomputable def basisExchangePMF (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S : BasisSet M) : PMF (BasisSet M) :=
  PMF.ofFintype (basisExchangeWeight M S) (basisExchangeWeight_sum_eq_one M hrk S)

/-- Definitional formula for `Matroid.basisExchangePMF`. -/
theorem basisExchangePMF_def (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) (S : BasisSet M) :
    basisExchangePMF M hrk S =
      PMF.ofFintype (basisExchangeWeight M S) (basisExchangeWeight_sum_eq_one M hrk S) := by rfl

/-- Evaluation of `Matroid.basisExchangePMF` at target basis `T`. -/
@[simp] theorem basisExchangePMF_apply (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) : basisExchangePMF M hrk S T =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u, ({T.val} : Set (Set α)).indicator
        (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
        (insert x (S.val \ {u})) := by
  rw [basisExchangePMF_def, PMF.ofFintype_apply, basisExchangeWeight_def]

/-- The **basis exchange walk** (down-up walk) Markov kernel on `BasisSet M`. -/
noncomputable def basisExchangeWalk (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    ProbabilityTheory.Kernel (BasisSet M) (BasisSet M) :=
  ProbabilityTheory.Kernel.ofPMF (basisExchangePMF M hrk)

/-- Definitional formula for `Matroid.basisExchangeWalk`. -/
theorem basisExchangeWalk_def (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    M.basisExchangeWalk hrk = ProbabilityTheory.Kernel.ofPMF (basisExchangePMF M hrk) := by rfl

/-- `Matroid.basisExchangeWalk M hrk` is a Markov kernel. -/
instance instIsMarkovKernelBasisExchangeWalk (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    ProbabilityTheory.IsMarkovKernel (M.basisExchangeWalk hrk) := by
  rw [basisExchangeWalk_def]; infer_instance

/-- Singleton transition mass of `Matroid.basisExchangeWalk`. -/
@[simp] theorem basisExchangeWalk_apply_singleton (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) : M.basisExchangeWalk hrk S {T} =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u, ({T.val} : Set (Set α)).indicator
        (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
        (insert x (S.val \ {u})) := by
  rw [basisExchangeWalk_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton,
    basisExchangePMF_apply]

/-- Real-valued singleton transition probability of `Matroid.basisExchangeWalk`. -/
theorem basisExchangeWalk_apply_singleton_toReal (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) : (M.basisExchangeWalk hrk S {T}).toReal =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u, ({T.val} : Set (Set α)).indicator
        (fun _ ↦ ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹)
        (insert x (S.val \ {u})) := by
  classical
  have hterm_ne : ∀ u ∈ S.toFinset, ∀ x : α, (({T.val} : Set (Set α)).indicator
      (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
      (insert x (S.val \ {u}))) ≠ ⊤ := fun u hu x ↦ by
    have huS : u ∈ S.val := S.mem_toFinset.mp hu
    rw [Set.indicator_apply]; split_ifs
    · exact ENNReal.inv_ne_top.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hrk.ne')
        (Nat.cast_ne_zero.mpr (ncard_upNeighbors_pos S.isBase huS).ne'))
    · exact ENNReal.zero_ne_top
  rw [basisExchangeWalk_apply_singleton,
    ENNReal.toReal_sum fun u hu ↦ ENNReal.sum_ne_top.mpr fun x _ ↦ hterm_ne u hu x]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [ENNReal.toReal_sum fun x _ ↦ hterm_ne u hu x]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.indicator_apply]; split_ifs <;> simp

/-- Self-transition probability of `Matroid.basisExchangeWalk`. -/
theorem basisExchangeWalk_apply_self (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S : BasisSet M) : M.basisExchangeWalk hrk S {S} =
      (M.rank : ℝ≥0∞)⁻¹ * ∑ u ∈ S.toFinset, ((M.upNeighbors S.val u).ncard : ℝ≥0∞)⁻¹ := by
  classical
  rw [basisExchangeWalk_apply_singleton, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huS : u ∈ S.val := S.mem_toFinset.mp hu
  have hinner : ∀ x ∈ M.upNeighborsFinset S.val u, (({S.val} : Set (Set α)).indicator
      (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
      (insert x (S.val \ {u}))) =
      if x = u then ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹
      else 0 := fun x hx ↦ by
    have hx_not : x ∉ S.val \ {u} := Set.disjoint_left.mp
      (disjoint_upNeighbors_sdiff S.isBase huS) ((M.mem_upNeighborsFinset S.val u x).mp hx)
    have hiff : insert x (S.val \ {u}) = S.val ↔ x = u := by
      refine ⟨fun heq ↦ by_contra fun hxu ↦ hx_not ⟨heq ▸ Set.mem_insert x _, hxu⟩, ?_⟩
      rintro rfl; rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huS]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, hiff]
  have huN : u ∈ M.upNeighborsFinset S.val u :=
    (M.mem_upNeighborsFinset S.val u u).mpr (mem_upNeighbors_self S.isBase huS)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ u,
    ite_eq_left_iff.mpr fun h ↦ (h huN).elim,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

private lemma insert_sdiff_eq_adj_iff {M : Matroid α} {S T : BasisSet M} {s t : α}
    (hsS : s ∈ S.val) (hsT : s ∉ T.val) (htT : t ∈ T.val) (htS : t ∉ S.val)
    (hst : S.val \ {s} = T.val \ {t}) {u x : α} :
    insert x (S.val \ {u}) = T.val ↔ u = s ∧ x = t := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hs_not : s ∉ insert x (S.val \ {u}) := heq ▸ hsT
    have hus : u = s := by_contra fun hne ↦
      hs_not (Set.mem_insert_of_mem x (⟨hsS, Ne.symm hne⟩ : s ∈ S.val \ {u}))
    subst hus
    rcases Set.mem_insert_iff.mp (heq.symm ▸ htT) with htx | ht_diff
    · exact ⟨rfl, htx.symm⟩
    · exact (htS ht_diff.1).elim
  · rintro ⟨rfl, rfl⟩; rw [hst, Set.insert_sdiff_singleton, Set.insert_eq_of_mem htT]

/-- Adjacent-basis transition probability of `Matroid.basisExchangeWalk` when `S \ T = {s}`. -/
theorem basisExchangeWalk_apply_of_adj {M : Matroid α} [M.Finite] (hrk : 0 < M.rank)
    {S T : BasisSet M} {s : α} (hs : S.val \ T.val = {s}) : M.basisExchangeWalk hrk S {T} =
      ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val s).ncard : ℝ≥0∞))⁻¹ := by
  classical
  have hadj : (BasisSet.basisExchangeGraph M).Adj S T := by
    rw [BasisSet.basisExchangeGraph_adj_iff, hs, Set.encard_singleton]
  obtain ⟨s', t, hs'S, hs'T, htT, htS, _, hs', _, hst⟩ :=
    BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hss' : s = s' := Set.singleton_eq_singleton_iff.mp (hs.symm.trans hs')
  subst hss'
  have hs_fin : s ∈ S.toFinset := S.mem_toFinset.mpr hs'S
  have ht_fin : t ∈ M.upNeighborsFinset S.val s := by
    rw [M.mem_upNeighborsFinset, M.mem_upNeighbors_iff, hst,
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem htT]; exact T.isBase
  rw [basisExchangeWalk_apply_singleton]
  have houter : ∀ u ∈ S.toFinset, (∑ x ∈ M.upNeighborsFinset S.val u,
      ({T.val} : Set (Set α)).indicator
        (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
        (insert x (S.val \ {u}))) =
      if u = s then ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val s).ncard : ℝ≥0∞))⁻¹
      else 0 := fun u _ ↦ by
    by_cases hus : u = s
    · subst hus; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hinner : ∀ x ∈ M.upNeighborsFinset S.val u, (({T.val} : Set (Set α)).indicator
          (fun _ ↦ ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹)
          (insert x (S.val \ {u}))) =
          if x = t then ((M.rank : ℝ≥0∞) * ((M.upNeighbors S.val u).ncard : ℝ≥0∞))⁻¹
          else 0 := fun x _ ↦ by
        simp only [Set.indicator_apply, Set.mem_singleton_iff,
          insert_sdiff_eq_adj_iff hs'S hs'T htT htS hst (u := u) (x := x), true_and]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ t,
        ite_eq_left_iff.mpr fun h ↦ (h ht_fin).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hus h).elim]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Set.indicator_of_notMem]
      exact fun hmem ↦ hus ((insert_sdiff_eq_adj_iff hs'S hs'T htT htS hst).mp
        (Set.mem_singleton_iff.mp hmem)).1
  rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' _ s,
    ite_eq_left_iff.mpr fun h ↦ (h hs_fin).elim]

/-- Single steps of `Matroid.basisExchangeWalk` vanish on bases at graph distance at least `2`. -/
theorem basisExchangeWalk_apply_eq_zero_of_two_le_dist {M : Matroid α} [M.Finite]
    (hrk : 0 < M.rank) {S T : BasisSet M}
    (hdist : 2 ≤ (BasisSet.basisExchangeGraph M).dist S T) :
    M.basisExchangeWalk hrk S {T} = 0 := by
  rw [BasisSet.basisExchangeGraph_dist_eq] at hdist; rw [basisExchangeWalk_apply_singleton]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Set.indicator_of_notMem]; intro hmem
  have heq : insert x (S.val \ {u}) = T.val := Set.mem_singleton_iff.mp hmem
  have hsub : S.val \ T.val ⊆ {u} := fun z hz ↦ by
    rw [Set.mem_sdiff, ← heq, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      not_or, not_and] at hz
    exact Set.mem_singleton_iff.mpr (by_contra fun hzu ↦ hz.2.2 hz.1 hzu)
  have hle : (S.val \ T.val).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton u)).trans_eq (Set.ncard_singleton u)
  omega

/-- One-step transition positivity: `0 < M.basisExchangeWalk hrk S {T} ↔ dist S T ≤ 1`. -/
theorem basisExchangeWalk_apply_pos_iff (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) :
    0 < M.basisExchangeWalk hrk S {T} ↔ (BasisSet.basisExchangeGraph M).dist S T ≤ 1 := by
  refine ⟨fun hpos ↦ by_contra fun hgt ↦
    hpos.ne' (basisExchangeWalk_apply_eq_zero_of_two_le_dist hrk (by omega)), fun hle ↦ ?_⟩
  rw [BasisSet.basisExchangeGraph_dist_eq] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hsdiff : S.val \ T.val = ∅ := (Set.ncard_eq_zero S.isBase.finite.sdiff).mp h0
    have hST : S = T :=
      BasisSet.ext (S.isBase.eq_of_subset_isBase T.isBase (Set.sdiff_eq_empty.mp hsdiff))
    subst hST; rw [basisExchangeWalk_apply_self]
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (S.card_toFinset ▸ hrk)
    have hsum_pos : 0 < ∑ u ∈ S.toFinset, ((M.upNeighbors S.val u).ncard : ℝ≥0∞)⁻¹ :=
      lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
        (Finset.single_le_sum (f := fun u ↦ ((M.upNeighbors S.val u).ncard : ℝ≥0∞)⁻¹)
          (fun _ _ ↦ zero_le) hu₀)
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne' hsum_pos.ne'
  · obtain ⟨s, hs⟩ := Set.ncard_eq_one.mp h1
    rw [basisExchangeWalk_apply_of_adj hrk hs]
    exact ENNReal.inv_pos.mpr
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))

/-- Multi-step transition positivity: `0 < (M.basisExchangeWalk hrk ^ t) S {T} ↔ dist S T ≤ t`. -/
theorem basisExchangeWalk_pow_apply_pos_iff (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (t : ℕ) (S T : BasisSet M) :
    0 < (M.basisExchangeWalk hrk ^ t) S {T} ↔ (BasisSet.basisExchangeGraph M).dist S T ≤ t := by
  induction t generalizing S T with
  | zero =>
    have h0 : (M.basisExchangeWalk hrk ^ 0 : Kernel (BasisSet M) (BasisSet M)) = Kernel.id := rfl
    rw [h0, Kernel.id_apply, Nat.le_zero, BasisSet.basisExchangeGraph_dist_eq]
    by_cases hST : S = T
    · subst hST; simp
    · have hne_sdiff : (S.val \ T.val).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hST (BasisSet.ext
          (S.isBase.eq_of_subset_isBase T.isBase (Set.sdiff_eq_empty.mp hemp)))
      have hpos_ncard : 0 < (S.val \ T.val).ncard :=
        (Set.ncard_pos S.isBase.finite.sdiff).mpr hne_sdiff
      have hnotMem : S ∉ ({T} : Set (BasisSet M)) := fun h ↦ hST (Set.mem_singleton_iff.mp h)
      rw [Measure.dirac_apply' S (measurableSet_singleton T), Set.indicator_of_notMem hnotMem]
      exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hpos_ncard.ne' h).elim⟩
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega,
      ProbabilityTheory.Kernel.pow_add_apply_eq_tsum (M.basisExchangeWalk hrk) 1 n S {T},
      pow_one, tsum_fintype]
    refine ⟨fun hpos ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨U, _, hU_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hd1 := (basisExchangeWalk_apply_pos_iff M hrk S U).mp
        (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hU_ne))
      have hdn := (ih U T).mp (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hU_ne))
      have htri := BasisSet.basisExchangeGraph_dist_triangle M S U T; omega
    · by_cases hle_n : (BasisSet.basisExchangeGraph M).dist S T ≤ n
      · have hSS := (basisExchangeWalk_apply_pos_iff M hrk S S).mpr (by simp)
        have hST := (ih S T).mpr hle_n
        exact lt_of_lt_of_le (ENNReal.mul_pos hSS.ne' hST.ne')
          (Finset.single_le_sum
            (f := fun b ↦ M.basisExchangeWalk hrk S {b} * (M.basisExchangeWalk hrk ^ n) b {T})
            (fun _ _ ↦ zero_le) (Finset.mem_univ S))
      · have heq : (S.val \ T.val).ncard = n + 1 := by
          have hd := BasisSet.basisExchangeGraph_dist_eq M S T; omega
        obtain ⟨p, hp⟩ := BasisSet.exists_walk_length_eq_ncard_sdiff M (n + 1) S T heq
        cases p with
        | nil => simp at hp
        | @cons _ U _ hadj q =>
          simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hp
          have hSU_dist : (BasisSet.basisExchangeGraph M).dist S U ≤ 1 := by
            rw [BasisSet.basisExchangeGraph_dist_eq,
              (BasisSet.basisExchangeGraph_adj_iff_ncard M S U).mp hadj]
          have hSU := (basisExchangeWalk_apply_pos_iff M hrk S U).mpr hSU_dist
          have hUT := (ih U T).mpr ((SimpleGraph.dist_le q).trans_eq hp)
          exact lt_of_lt_of_le (ENNReal.mul_pos hSU.ne' hUT.ne')
            (Finset.single_le_sum
              (f := fun b ↦ M.basisExchangeWalk hrk S {b} * (M.basisExchangeWalk hrk ^ n) b {T})
              (fun _ _ ↦ zero_le) (Finset.mem_univ U))

/-- Path metric identity: `dist S T = sInf { t | 0 < (M.basisExchangeWalk hrk ^ t) S {T} }`. -/
theorem basisExchangeGraph_dist_eq_sInf (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) : (BasisSet.basisExchangeGraph M).dist S T =
      sInf { t : ℕ | 0 < (M.basisExchangeWalk hrk ^ t) S {T} } := by
  simp_rw [basisExchangeWalk_pow_apply_pos_iff]; exact csInf_Ici.symm

/-- Every basis reaches every other basis under `Matroid.basisExchangeWalk`. -/
theorem basisExchangeWalk_reaches (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : BasisSet M) : (M.basisExchangeWalk hrk).Reaches S T :=
  (ProbabilityTheory.Kernel.reaches_def S T).mpr
    ⟨(BasisSet.basisExchangeGraph M).dist S T,
      (basisExchangeWalk_pow_apply_pos_iff M hrk _ S T).mpr le_rfl⟩

/-- `Matroid.basisExchangeWalk M hrk` is irreducible with respect to counting measure. -/
theorem isIrreducible_count_basisExchangeWalk (M : Matroid α) [M.Finite] (hrk : 0 < M.rank) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count (M.basisExchangeWalk hrk) :=
  ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches.mpr
    (basisExchangeWalk_reaches M hrk)

end BasisExchangeWalk

/-! ### 5. Non-Vacuity Witness on Uniform Matroid `U_{2,4}` -/

section Witness

/-- Concrete non-vacuity check on `Matroid.unif 2 4` exhibiting distances `1` and `2`, transition
probability `1 / 6`, vanishing `1`-step mass, positive `2`-step mass, and path metric `2`. -/
theorem exists_unif_two_four_basisExchangeWalk_witness :
    ∃ (hrk : 0 < (unif 2 4).rank) (S₀ S₁ S₂ : BasisSet (unif 2 4)),
      (BasisSet.basisExchangeGraph (unif 2 4)).dist S₀ S₁ = 1 ∧
      (BasisSet.basisExchangeGraph (unif 2 4)).dist S₀ S₂ = 2 ∧
      (unif 2 4).basisExchangeWalk hrk S₀ {S₁} = (6 : ℝ≥0∞)⁻¹ ∧
      (unif 2 4).basisExchangeWalk hrk S₀ {S₂} = 0 ∧
      0 < ((unif 2 4).basisExchangeWalk hrk ^ 2) S₀ {S₂} ∧
      sInf { t : ℕ | 0 < ((unif 2 4).basisExchangeWalk hrk ^ t) S₀ {S₂} } = 2 := by
  have hrk : 0 < (unif 2 4).rank := by simp
  have hB₀ : (unif 2 4).IsBase ({0, 1} : Set (Fin 4)) := by
    rw [unif_isBase_iff (by omega), Set.encard_pair (by decide)]; rfl
  have hB₁ : (unif 2 4).IsBase ({1, 2} : Set (Fin 4)) := by
    rw [unif_isBase_iff (by omega), Set.encard_pair (by decide)]; rfl
  have hB₂ : (unif 2 4).IsBase ({2, 3} : Set (Fin 4)) := by
    rw [unif_isBase_iff (by omega), Set.encard_pair (by decide)]; rfl
  let S₀ : BasisSet (unif 2 4) := ⟨{0, 1}, hB₀⟩
  let S₁ : BasisSet (unif 2 4) := ⟨{1, 2}, hB₁⟩
  let S₂ : BasisSet (unif 2 4) := ⟨{2, 3}, hB₂⟩
  have hs01 : S₀.val \ S₁.val = {(0 : Fin 4)} := by ext x; fin_cases x <;> simp [S₀, S₁]
  have hs02 : S₀.val \ S₂.val = ({0, 1} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [S₀, S₂]
  have hd01 : (BasisSet.basisExchangeGraph (unif 2 4)).dist S₀ S₁ = 1 := by
    rw [BasisSet.basisExchangeGraph_dist_eq, hs01, Set.ncard_singleton]
  have hd02 : (BasisSet.basisExchangeGraph (unif 2 4)).dist S₀ S₂ = 2 := by
    rw [BasisSet.basisExchangeGraph_dist_eq, hs02, Set.ncard_pair (by decide)]
  have hup : (unif 2 4).upNeighbors S₀.val 0 = ({0, 2, 3} : Set (Fin 4)) := by
    ext x; rw [mem_upNeighbors_iff, unif_isBase_iff (by omega)]
    have hdiff : S₀.val \ {(0 : Fin 4)} = {(1 : Fin 4)} := by ext y; fin_cases y <;> simp [S₀]
    rw [hdiff]; fin_cases x <;> simp [Set.encard_pair]
  have hup_ncard : ((unif 2 4).upNeighbors S₀.val 0).ncard = 3 := by
    rw [hup, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  have hP01 : (unif 2 4).basisExchangeWalk hrk S₀ {S₁} = (6 : ℝ≥0∞)⁻¹ := by
    rw [basisExchangeWalk_apply_of_adj hrk hs01, unif_rank_eq, hup_ncard]; norm_num
  have hP02 : (unif 2 4).basisExchangeWalk hrk S₀ {S₂} = 0 :=
    basisExchangeWalk_apply_eq_zero_of_two_le_dist hrk hd02.ge
  have hP2_pos : 0 < ((unif 2 4).basisExchangeWalk hrk ^ 2) S₀ {S₂} :=
    (basisExchangeWalk_pow_apply_pos_iff (unif 2 4) hrk 2 S₀ S₂).mpr hd02.le
  have hsInf : sInf { t : ℕ | 0 < ((unif 2 4).basisExchangeWalk hrk ^ t) S₀ {S₂} } = 2 := by
    rw [← basisExchangeGraph_dist_eq_sInf, hd02]
  exact ⟨hrk, S₀, S₁, S₂, hd01, hd02, hP01, hP02, hP2_pos, hsInf⟩

end Witness

end Matroid

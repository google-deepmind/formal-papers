module

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.Digraph

/-!
# Spectral Digraphs, Weak Irreducibility, Slice Sums, and Digirth of Hypergraphs

This module bridges hypergraph spectral tensors (`Hypergraph.adjTensor`, `Hypergraph.degTensor`,
`Hypergraph.signlessLapTensor` from `PaperLib.Combinatorics.Hypergraph.SpectralTensor`) with
the associated-digraph, weak-irreducibility, slice-sum, and extended-digirth theories from
`PaperLib.LinearAlgebra.NonnegativeTensor.Digraph` and `PaperLib.Combinatorics.Digraph`:

1. **Pearson–Zhang weak irreducibility and strong connectivity equivalences**:
   for an `r`-uniform hypergraph `H` (`2 ≤ r`) on a nonempty vertex type `V` with `V(H) = Set.univ`,
   weak irreducibility of `H.adjTensor r` (respectively `H.signlessLapTensor r`) and strong
   connectivity of `(H.adjTensor r).digraph` (respectively `(H.signlessLapTensor r).digraph`)
   are each equivalent to hypergraph connectedness `H.IsConnected`.
2. **Slice sums of spectral tensors**:
   for `1 ≤ r` and finite `V`, the `i`-th slice sum of `H.adjTensor r` (when `H.IsUniform r`) and
   of `H.degTensor r` both equal `H.degree i`, while `(H.signlessLapTensor r).sliceSum i =
   2 * H.degree i`.
3. **Positive degrees, symmetry, looplessness, and exact digirths**:
   connectedness on finite nontrivial `V` with `V(H) = Set.univ` implies positive vertex degrees
   `0 < H.degree v`; `(H.adjTensor r).digraph` is always loopless and symmetric (yielding exact
   extended digirth `2` when connected and `r`-uniform on nontrivial `V` for `2 ≤ r`), whereas
   `(H.signlessLapTensor r).digraph` is symmetric and carries a self-loop at every vertex when
   connected on finite nontrivial `V` (`2 ≤ r`), giving exact extended digirth `1`.
4. **Non-vacuity and separation witnesses**:
   explicit witnesses on `Fin 3` separating connected and disconnected `2`-uniform hypergraphs via
   `IsWeaklyIrreducible` and `IsStronglyConnected`, and a connected non-regular `3`-uniform
   hypergraph on `Fin 4` realizing `egirth ((H.adjTensor 3).digraph) = 2`,
   `egirth ((H.signlessLapTensor 3).digraph) = 1`, and exact non-constant slice sums.

## Main declarations

- `Hypergraph.isWeaklyIrreducible_adjTensor_iff`,
  `Hypergraph.isWeaklyIrreducible_signlessLapTensor_iff`,
  `Hypergraph.isStronglyConnected_digraph_adjTensor_iff`,
  `Hypergraph.isStronglyConnected_digraph_signlessLapTensor_iff`
- `Hypergraph.sliceSum_adjTensor`, `Hypergraph.sliceSum_degTensor`,
  `Hypergraph.sliceSum_signlessLapTensor`
- `Hypergraph.degree_pos_of_isConnected`, `Hypergraph.isLoopless_digraph_adjTensor`,
  `Hypergraph.isSymmetric_digraph_adjTensor`, `Hypergraph.isSymmetric_digraph_signlessLapTensor`,
  `Hypergraph.exists_adj_digraph_adjTensor`, `Hypergraph.egirth_digraph_adjTensor`,
  `Hypergraph.adj_self_digraph_signlessLapTensor`, `Hypergraph.egirth_digraph_signlessLapTensor`
- `Hypergraph.exists_isWeaklyIrreducible_and_not_isWeaklyIrreducible_adjTensor`,
  `Hypergraph.exists_fin_four_threeUniform_spectralDigraph_witness`

## References

* Lizhu Sun, Baodong Zheng, Yimin Wei, Changjiang Bu, *Characterizations of the spectral radius
  of nonnegative weakly irreducible tensors via digraph*, arXiv:1507.07460 (2015) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### Section 1: Pearson–Zhang weak irreducibility and strong connectivity equivalences -/

section WeakIrreducibilityAndConnectivity

variable {V : Type*}

/-- **Pearson–Zhang weak irreducibility criterion for `H.adjTensor r`**: on a nonempty vertex
type `V` with `V(H) = Set.univ`, the adjacency tensor `H.adjTensor r` (`2 ≤ r`) of an
`r`-uniform hypergraph `H` is weakly irreducible if and only if `H` is connected. -/
theorem isWeaklyIrreducible_adjTensor_iff [Nonempty V] {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    (H.adjTensor r).IsWeaklyIrreducible ↔ H.IsConnected := by
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega),
    ← H.isConnected_iff_forall_cut_adjTensor_pos hr hV hU]

/-- **Pearson–Zhang weak irreducibility criterion for `H.signlessLapTensor r`**: on a nonempty
vertex type `V` with `V(H) = Set.univ`, the signless Laplacian tensor `H.signlessLapTensor r`
(`2 ≤ r`) of an `r`-uniform hypergraph `H` is weakly irreducible if and only if `H` is connected. -/
theorem isWeaklyIrreducible_signlessLapTensor_iff [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    (H.signlessLapTensor r).IsWeaklyIrreducible ↔ H.IsConnected := by
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega),
    ← H.isConnected_iff_forall_cut_signlessLapTensor_pos hr hV hU]

/-- Strong connectivity of `(H.adjTensor r).digraph` is equivalent to connectedness of `H` when
`2 ≤ r`, `V(H) = Set.univ`, and `H` is `r`-uniform on a nonempty vertex type `V`. -/
theorem isStronglyConnected_digraph_adjTensor_iff [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    (H.adjTensor r).digraph.IsStronglyConnected ↔ H.IsConnected := by
  rw [Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible hr (H.isNonneg_adjTensor r),
    H.isWeaklyIrreducible_adjTensor_iff hr hV hU]

/-- Strong connectivity of `(H.signlessLapTensor r).digraph` is equivalent to connectedness of `H`
when `2 ≤ r`, `V(H) = Set.univ`, and `H` is `r`-uniform on a nonempty vertex type `V`. -/
theorem isStronglyConnected_digraph_signlessLapTensor_iff [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    (H.signlessLapTensor r).digraph.IsStronglyConnected ↔ H.IsConnected := by
  rw [Hypermatrix.isStronglyConnected_digraph_iff_isWeaklyIrreducible hr
    (H.isNonneg_signlessLapTensor r), H.isWeaklyIrreducible_signlessLapTensor_iff hr hV hU]

end WeakIrreducibilityAndConnectivity

/-! ### Section 2: Slice sums of spectral hypergraph tensors -/

section SliceSums

variable {V : Type*} [Fintype V]

/-- For an `r`-uniform hypergraph `H` (`1 ≤ r`) on a finite vertex type `V`, the `i`-th slice sum
of `H.adjTensor r` equals the degree `H.degree i`. -/
theorem sliceSum_adjTensor {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) (i : V) :
    (H.adjTensor r).sliceSum i = (H.degree i : ℝ) := by
  rw [Hypermatrix.sliceSum_apply, H.contract_adjTensor_one hr hU i]

/-- For any hypergraph `H` on a finite vertex type `V` and `1 ≤ r`, the `i`-th slice sum of
`H.degTensor r` equals the degree `H.degree i`. -/
theorem sliceSum_degTensor {r : ℕ} (hr : 1 ≤ r) (H : Hypergraph V) (i : V) :
    (H.degTensor r).sliceSum i = (H.degree i : ℝ) := by
  rw [Hypermatrix.sliceSum_apply, H.contract_degTensor_apply hr]
  simp

/-- For an `r`-uniform hypergraph `H` (`1 ≤ r`) on a finite vertex type `V`, the `i`-th slice sum
of `H.signlessLapTensor r` equals `2 * H.degree i`. -/
theorem sliceSum_signlessLapTensor {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r)
    (i : V) : (H.signlessLapTensor r).sliceSum i = 2 * (H.degree i : ℝ) := by
  rw [signlessLapTensor_def, Hypermatrix.sliceSum_add, Pi.add_apply,
    H.sliceSum_degTensor hr i, H.sliceSum_adjTensor hr hU i, two_mul]

end SliceSums

/-! ### Section 3: Connectivity-implied positive degrees and exact digirths -/

section DegreeAndDigirth

variable {V : Type*}

/-- On a finite nontrivial vertex type `V`, every vertex of a connected hypergraph `H` with
`V(H) = Set.univ` has strictly positive degree. -/
theorem degree_pos_of_isConnected [Finite V] [Nontrivial V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hConn : H.IsConnected) (v : V) : 0 < H.degree v := by
  have key : ∀ {u w : V}, u ≠ w → H.Walk u w → 0 < H.degree u := by
    intro u w hne p
    cases p with
    | nil _ => exact (hne rfl).elim
    | cons e he hu _ _ _ => exact H.degree_pos_of_mem_edge (Set.toFinite V(H)) he hu
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := (H.isConnected_iff_exists_walk.mp hConn).2 (by simp [hV]) (by simp [hV])
  exact key hne.symm p

/-- The associated digraph `(H.adjTensor r).digraph` of any `r`-uniform hypergraph `H` is
loopless. -/
theorem isLoopless_digraph_adjTensor {r : ℕ} {H : Hypergraph V} (hU : H.IsUniform r) :
    (H.adjTensor r).digraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hadj
  rw [Hypermatrix.digraph_adj] at hadj
  obtain ⟨m, hm_ne, ⟨h0, hm0⟩, ⟨k, hk1, hmk⟩⟩ := hadj
  rw [adjTensor_apply] at hm_ne
  have he : Set.range m ∈ E(H) := by
    by_contra hnot
    simp [hnot] at hm_ne
  have hcard : (Set.range m).ncard = r := hU.ncard_eq he
  have hkne : k ≠ ⟨0, h0⟩ := fun h ↦ by
    have : k.val = 0 := congrArg Fin.val h
    omega
  classical
  have hrange : Set.range m = ((Finset.univ.erase k).image m : Finset V) := by
    ext x
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
    rintro ⟨j, rfl⟩
    by_cases hjk : j = k
    · subst hjk
      exact ⟨⟨0, h0⟩, hkne.symm, hm0.trans hmk.symm⟩
    · exact ⟨j, hjk, rfl⟩
  have hle : (Set.range m).ncard ≤ r - 1 := by
    rw [hrange, Set.ncard_coe_finset]
    calc #((Finset.univ.erase k).image m) ≤ #(Finset.univ.erase k) := Finset.card_image_le
      _ = r - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  omega

/-- The associated digraph `(H.adjTensor r).digraph` of any hypergraph `H` is symmetric. -/
theorem isSymmetric_digraph_adjTensor (r : ℕ) (H : Hypergraph V) :
    (H.adjTensor r).digraph.IsSymmetric :=
  Hypermatrix.isSymmetric_digraph_of_isSymmetric (H.isSymmetric_adjTensor r)

/-- The associated digraph `(H.signlessLapTensor r).digraph` of any hypergraph `H` is symmetric. -/
theorem isSymmetric_digraph_signlessLapTensor (r : ℕ) (H : Hypergraph V) :
    (H.signlessLapTensor r).digraph.IsSymmetric :=
  Hypermatrix.isSymmetric_digraph_of_isSymmetric (H.isSymmetric_signlessLapTensor r)

/-- A connected `r`-uniform hypergraph (`2 ≤ r`) on a nontrivial vertex type `V` with
`V(H) = Set.univ` induces at least one directed arc in `(H.adjTensor r).digraph`. -/
theorem exists_adj_digraph_adjTensor [Nontrivial V] {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform r) (hConn : H.IsConnected) :
    ∃ u v : V, (H.adjTensor r).digraph.Adj u v := by
  have hIrr := (H.isWeaklyIrreducible_adjTensor_iff hr hV hU).mpr hConn
  let u : V := Classical.arbitrary V
  obtain ⟨v, hv⟩ := hIrr.outNeighborSet_digraph_nonempty hr (H.isNonneg_adjTensor r)
    (.inl ‹Nontrivial V›) u
  exact ⟨u, v, (Digraph.mem_outNeighborSet_iff).mp hv⟩

/-- For any connected `r`-uniform hypergraph `H` (`2 ≤ r`) on a nontrivial vertex type `V` with
`V(H) = Set.univ`, the extended digirth of `(H.adjTensor r).digraph` equals `2`. -/
theorem egirth_digraph_adjTensor [Nontrivial V] {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform r) (hConn : H.IsConnected) :
    (H.adjTensor r).digraph.egirth = 2 := by
  have hloop := H.isLoopless_digraph_adjTensor hU
  have hsym := H.isSymmetric_digraph_adjTensor r
  obtain ⟨u, v, huv⟩ := H.exists_adj_digraph_adjTensor hr hV hU hConn
  have hvu : (H.adjTensor r).digraph.Adj v u := hsym huv
  refine le_antisymm ?_ hloop.two_le_egirth
  exact (Digraph.egirth_le_one_add_edist_of_adj huv).trans
    (add_le_add le_rfl (Digraph.edist_le_of_adj hvu))

/-- For any connected hypergraph `H` with `V(H) = Set.univ` on a finite nontrivial vertex type `V`
and `2 ≤ r`, every vertex `v : V` carries a self-loop in `(H.signlessLapTensor r).digraph`. -/
theorem adj_self_digraph_signlessLapTensor [Finite V] [Nontrivial V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected) (v : V) :
    (H.signlessLapTensor r).digraph.Adj v v := by
  rw [Hypermatrix.digraph_adj_iff_pos (H.isNonneg_signlessLapTensor r)]
  refine ⟨fun _ ↦ v, ?_, ⟨by omega, rfl⟩, ⟨⟨1, by omega⟩, by simp, rfl⟩⟩
  have hr0 : 0 < r := by omega
  have hdeg : (0 : ℝ) < (H.degree v : ℝ) :=
    Nat.cast_pos.mpr (H.degree_pos_of_isConnected hV hConn v)
  have hdeg_pos : 0 < H.degTensor r (fun _ ↦ v) := by
    classical rw [H.degTensor_apply_of_pos hr0]; simpa using hdeg
  rw [signlessLapTensor_apply]
  exact add_pos_of_pos_of_nonneg hdeg_pos (H.isNonneg_adjTensor r _)

/-- For any connected hypergraph `H` with `V(H) = Set.univ` on a finite nontrivial vertex type `V`
and `2 ≤ r`, the extended digirth of `(H.signlessLapTensor r).digraph` equals `1`. -/
theorem egirth_digraph_signlessLapTensor [Finite V] [Nontrivial V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hConn : H.IsConnected) :
    (H.signlessLapTensor r).digraph.egirth = 1 := by
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have hloop : (H.signlessLapTensor r).digraph.Adj v v :=
    H.adj_self_digraph_signlessLapTensor hr hV hConn v
  refine le_antisymm ?_ (Digraph.one_le_egirth _)
  have hle := Digraph.egirth_le_one_add_edist_of_adj hloop
  rwa [Digraph.edist_self, add_zero] at hle

end DegreeAndDigirth

/-! ### Section 4: `[Nontrivial]` non-vacuity and separation witnesses -/

section NonVacuityWitnesses

private lemma isConnected_of_two_edges_center {V : Type*} {H : Hypergraph V}
    (hV : V(H) = Set.univ) {e₁ e₂ : Set V} (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) {c : V}
    (hc₁ : c ∈ e₁) (hc₂ : c ∈ e₂) (hcov : ∀ v : V, v ∈ e₁ ∨ v ∈ e₂) : H.IsConnected := by
  refine ⟨⟨c, hV ▸ Set.mem_univ c⟩, fun u _ v _ ↦ ?_⟩
  have hcu : ∀ x : V, H.VertReachable c x := fun x ↦
    (hcov x).elim (fun hx ↦ VertReachable.of_mem_edgeSet he₁ hc₁ hx)
      (fun hx ↦ VertReachable.of_mem_edgeSet he₂ hc₂ hx)
  exact (hcu u).symm.trans (hcu v)

private lemma degree_of_edgeSet_pair {V : Type*} [Finite V] [DecidableEq V] (H : Hypergraph V)
    {e₁ e₂ : Finset V} (hE : E(H) = {(e₁ : Set V), (e₂ : Set V)}) (hne : e₁ ≠ e₂) (v : V) :
    H.degree v = (if v ∈ e₁ then 1 else 0) + (if v ∈ e₂ then 1 else 0) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← H.card_incEdgeFinset v]
  have hinc : H.incEdgeFinset v = ({e₁, e₂} : Finset (Finset V)).filter (v ∈ ·) := by
    ext s
    simp only [mem_incEdgeFinset, hE, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_inj,
      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  rw [hinc, Finset.card_filter, Finset.sum_pair hne]

/-- `[Nontrivial]` separation witnesses on `Fin 3`: the connected `2`-uniform path
`{{0, 1}, {1, 2}}` induces weakly irreducible `adjTensor 2` and `signlessLapTensor 2` with
strongly connected associated digraphs, whereas the disconnected `2`-uniform single-edge hypergraph
`{{0, 1}}` fails all four properties. -/
theorem exists_isWeaklyIrreducible_and_not_isWeaklyIrreducible_adjTensor :
    (∃ H : Hypergraph (Fin 3), H.IsUniform 2 ∧
      (H.adjTensor 2).IsWeaklyIrreducible ∧
      (H.signlessLapTensor 2).IsWeaklyIrreducible ∧
      (H.adjTensor 2).digraph.IsStronglyConnected ∧
      (H.signlessLapTensor 2).digraph.IsStronglyConnected) ∧
    (∃ H : Hypergraph (Fin 3), H.IsUniform 2 ∧
      ¬ (H.adjTensor 2).IsWeaklyIrreducible ∧
      ¬ (H.signlessLapTensor 2).IsWeaklyIrreducible ∧
      ¬ (H.adjTensor 2).digraph.IsStronglyConnected ∧
      ¬ (H.signlessLapTensor 2).digraph.IsStronglyConnected) := by
  let H₁ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1}, {1, 2}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hU₁ : H₁.IsUniform 2 := by
    rintro e (rfl | rfl) <;> exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
  have hConn₁ : H₁.IsConnected :=
    isConnected_of_two_edges_center (H := H₁) rfl (Or.inl rfl) (Or.inr rfl) (c := 1)
      (by simp) (by simp) fun v ↦ by fin_cases v <;> simp
  let H₂ : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hU₂ : H₂.IsUniform 2 := by
    rintro e rfl; exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩
  have hNotConn₂ : ¬ H₂.IsConnected := by
    intro hConn
    have h02 : H₂.VertReachable 0 2 :=
      (H₂.isConnected_iff_exists_walk.mp hConn).2 (Set.mem_univ 0) (Set.mem_univ 2) |>
        (H₂.vertReachable_iff_exists_walk).mpr
    obtain ⟨-, -, hrel⟩ := h02
    have hmem : ∀ {x y : Fin 3}, Relation.ReflTransGen H₂.Adj x y →
        x ∈ ({0, 1} : Set (Fin 3)) → y ∈ ({0, 1} : Set (Fin 3)) := by
      intro x y hr hx
      induction hr with
      | refl => exact hx
      | tail _ hadj _ =>
        obtain ⟨-, e, he, -, hy⟩ := hadj
        have heq : e = {0, 1} := he
        exact heq ▸ hy
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hmem hrel (by simp)
    simp at h2
  refine ⟨⟨H₁, hU₁,
    (H₁.isWeaklyIrreducible_adjTensor_iff (by decide) rfl hU₁).mpr hConn₁,
    (H₁.isWeaklyIrreducible_signlessLapTensor_iff (by decide) rfl hU₁).mpr hConn₁,
    (H₁.isStronglyConnected_digraph_adjTensor_iff (by decide) rfl hU₁).mpr hConn₁,
    (H₁.isStronglyConnected_digraph_signlessLapTensor_iff (by decide) rfl hU₁).mpr hConn₁⟩,
    ⟨H₂, hU₂,
      fun h ↦ hNotConn₂ ((H₂.isWeaklyIrreducible_adjTensor_iff (by decide) rfl hU₂).mp h),
      fun h ↦ hNotConn₂ ((H₂.isWeaklyIrreducible_signlessLapTensor_iff (by decide) rfl hU₂).mp h),
      fun h ↦ hNotConn₂ ((H₂.isStronglyConnected_digraph_adjTensor_iff (by decide) rfl hU₂).mp h),
      fun h ↦ hNotConn₂
        ((H₂.isStronglyConnected_digraph_signlessLapTensor_iff (by decide) rfl hU₂).mp h)⟩⟩

/-- Concrete connected non-regular `3`-uniform hypergraph witness on `Fin 4` with edge set
`{{0, 1, 2}, {1, 2, 3}}`, realizing `egirth ((H.adjTensor 3).digraph) = 2`,
`egirth ((H.signlessLapTensor 3).digraph) = 1`, weak irreducibility of both tensors, and exact
slice sums at vertices `0` (degree `1`) and `1` (degree `2`). -/
theorem exists_fin_four_threeUniform_spectralDigraph_witness :
    ∃ H : Hypergraph (Fin 4),
      V(H) = Set.univ ∧ H.IsUniform 3 ∧ H.IsConnected ∧
      (H.adjTensor 3).IsWeaklyIrreducible ∧
      (H.signlessLapTensor 3).IsWeaklyIrreducible ∧
      (H.adjTensor 3).digraph.IsLoopless ∧
      (H.adjTensor 3).digraph.IsSymmetric ∧
      (H.signlessLapTensor 3).digraph.IsSymmetric ∧
      (H.adjTensor 3).digraph.egirth = 2 ∧
      (H.signlessLapTensor 3).digraph.egirth = 1 ∧
      (H.adjTensor 3).sliceSum 0 = 1 ∧
      (H.adjTensor 3).sliceSum 1 = 2 ∧
      (H.degTensor 3).sliceSum 0 = 1 ∧
      (H.degTensor 3).sliceSum 1 = 2 ∧
      (H.signlessLapTensor 3).sliceSum 0 = 2 ∧
      (H.signlessLapTensor 3).sliceSum 1 = 4 := by
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ, edgeSet := {{0, 1, 2}, {1, 2, 3}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hU : H.IsUniform 3 := by
    rintro e (rfl | rfl)
    · exact ⟨Set.toFinite _, by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩
    · exact ⟨Set.toFinite _, by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]⟩
  have hConn : H.IsConnected :=
    isConnected_of_two_edges_center (H := H) rfl (Or.inl rfl) (Or.inr rfl) (c := 1)
      (by simp) (by simp) fun v ↦ by fin_cases v <;> simp
  have hE : E(H) = {(({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)),
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4))} := by
    ext e; simp [H]
  have hd0 : H.degree 0 = 1 := by
    rw [degree_of_edgeSet_pair H hE (by decide) 0]; decide
  have hd1 : H.degree 1 = 2 := by
    rw [degree_of_edgeSet_pair H hE (by decide) 1]; decide
  refine ⟨H, rfl, hU, hConn,
    (H.isWeaklyIrreducible_adjTensor_iff (by decide) rfl hU).mpr hConn,
    (H.isWeaklyIrreducible_signlessLapTensor_iff (by decide) rfl hU).mpr hConn,
    H.isLoopless_digraph_adjTensor hU,
    H.isSymmetric_digraph_adjTensor 3,
    H.isSymmetric_digraph_signlessLapTensor 3,
    H.egirth_digraph_adjTensor (by decide) rfl hU hConn,
    H.egirth_digraph_signlessLapTensor (by decide) rfl hConn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.sliceSum_adjTensor (by decide) hU 0, hd0, Nat.cast_one]
  · rw [H.sliceSum_adjTensor (by decide) hU 1, hd1, Nat.cast_ofNat]
  · rw [H.sliceSum_degTensor (by decide) 0, hd0, Nat.cast_one]
  · rw [H.sliceSum_degTensor (by decide) 1, hd1, Nat.cast_ofNat]
  · rw [H.sliceSum_signlessLapTensor (by decide) hU 0, hd0]; norm_num
  · rw [H.sliceSum_signlessLapTensor (by decide) hU 1, hd1]; norm_num

end NonVacuityWitnesses

end Hypergraph

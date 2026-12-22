module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Dually Chordal Graphs and Maximum Neighborhood Orderings

Theory of dually chordal simple graphs on arbitrary vertex types via maximum neighborhood
orderings (Brandstädt, Dragan, Chepoi, and Voloshin, 1998), their compatible spanning trees,
external triangle extension in `2`-vertex-connected dually chordal graphs under standard Lean
axioms, and separations against chordal, Berge perfect, and universal-vertex graphs.

## Main declarations

- `SimpleGraph.IsMaxNeighbor`, `SimpleGraph.IsMaxNeighborhoodOrdering`,
  `SimpleGraph.IsDuallyChordal`
- `SimpleGraph.isDuallyChordal_bot`, `SimpleGraph.isDuallyChordal_top`,
  `SimpleGraph.IsUniversal.isDuallyChordal`, `SimpleGraph.isDuallyChordal_wheelGraph`,
  `SimpleGraph.IsAcyclic.isDuallyChordal`, `SimpleGraph.IsTree.isDuallyChordal`,
  `SimpleGraph.isDuallyChordal_pathGraph`
- `SimpleGraph.IsDuallyChordal.exists_isTree_le_closedNeighborSet_connected`,
  `SimpleGraph.IsDuallyChordal.exists_adj_mem_notMem_of_isVertexConnected_two`,
  `SimpleGraph.IsDuallyChordal.eq_univ_of_isVertexConnected_two_of_triangle_closed`
- `SimpleGraph.not_isChordal_wheelGraph_four`, `SimpleGraph.not_isDuallyChordal_cycleGraph_four`,
  `SimpleGraph.not_isPerfect_wheelGraph_five`,
  `SimpleGraph.isDuallyChordal_pathGraph_four_not_exists_isUniversal`

## References

* Bijo S. Anand, Manoj Changat, Mitre C. Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla,
  *Partitions and covers in $Δ$ convexity*, arXiv:2501.16960 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

private lemma mem_closedNeighborSet_comm {V : Type*} (G : SimpleGraph V) {x y : V} :
    y ∈ G.closedNeighborSet x ↔ x ∈ G.closedNeighborSet y := by
  simp only [mem_closedNeighborSet, eq_comm, adj_comm]

private lemma adj_of_mem_closedNeighborSet_ne {V : Type*} {G : SimpleGraph V} {x y : V}
    (h : y ∈ G.closedNeighborSet x) (hne : y ≠ x) : G.Adj x y :=
  ((G.mem_closedNeighborSet x y).mp h).resolve_left hne

private lemma mem_closedNeighborSet_induce_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : S} : y ∈ (G.induce S).closedNeighborSet x ↔ y.val ∈ G.closedNeighborSet x.val := by
  simp [mem_closedNeighborSet, Subtype.ext_iff]

private lemma image_Ici_zero {α : Type*} {n : ℕ} (σ : Fin (n + 1) ≃ α) :
    σ '' {k : Fin (n + 1) | (0 : Fin (n + 1)) ≤ k} = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨σ.symm x, Fin.zero_le _, σ.apply_symm_apply x⟩⟩

section Definitions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `m` is a **maximum neighbor** of `u` in `G` relative to `S ⊆ V` if `m` lies in
`S ∩ N_G[u]` and its induced closed neighborhood `S ∩ N_G[m]` contains `S ∩ N_G[w]` for every
`w ∈ S ∩ N_G[u]`. -/
def IsMaxNeighbor (G : SimpleGraph V) (S : Set V) (u m : V) : Prop :=
  m ∈ S ∩ G.closedNeighborSet u ∧
    ∀ w ∈ S ∩ G.closedNeighborSet u, S ∩ G.closedNeighborSet w ⊆ S ∩ G.closedNeighborSet m

lemma isMaxNeighbor_def (G : SimpleGraph V) (S : Set V) (u m : V) :
    G.IsMaxNeighbor S u m =
      (m ∈ S ∩ G.closedNeighborSet u ∧
        ∀ w ∈ S ∩ G.closedNeighborSet u,
          S ∩ G.closedNeighborSet w ⊆ S ∩ G.closedNeighborSet m) := propext Iff.rfl

@[simp, grind =]
theorem isMaxNeighbor_iff {S : Set V} {u m : V} :
    G.IsMaxNeighbor S u m ↔
      m ∈ S ∩ G.closedNeighborSet u ∧
        ∀ w ∈ S ∩ G.closedNeighborSet u,
          S ∩ G.closedNeighborSet w ⊆ S ∩ G.closedNeighborSet m := Iff.rfl

theorem IsMaxNeighbor.mem_set {S : Set V} {u m : V} (h : G.IsMaxNeighbor S u m) : m ∈ S := h.1.1

theorem IsMaxNeighbor.mem_closedNeighborSet {S : Set V} {u m : V} (h : G.IsMaxNeighbor S u m) :
    m ∈ G.closedNeighborSet u := h.1.2

theorem IsMaxNeighbor.adj_of_ne {S : Set V} {u m : V} (h : G.IsMaxNeighbor S u m) (hne : m ≠ u) :
    G.Adj u m := adj_of_mem_closedNeighborSet_ne h.1.2 hne

theorem IsMaxNeighbor.subset {S : Set V} {u m w : V} (h : G.IsMaxNeighbor S u m)
    (hw : w ∈ S ∩ G.closedNeighborSet u) :
    S ∩ G.closedNeighborSet w ⊆ S ∩ G.closedNeighborSet m := h.2 w hw

theorem isMaxNeighbor_univ_iff {u m : V} :
    G.IsMaxNeighbor Set.univ u m ↔
      m ∈ G.closedNeighborSet u ∧
        ∀ w ∈ G.closedNeighborSet u, G.closedNeighborSet w ⊆ G.closedNeighborSet m := by
  simp [IsMaxNeighbor]

private lemma isMaxNeighbor_iff_of_image {α β : Type*} {K : SimpleGraph α} {L : SimpleGraph β}
    {f : α → β} (hf : Function.Injective f) {T : Set α}
    (himg : ∀ x : α, f '' (T ∩ K.closedNeighborSet x) = (f '' T) ∩ L.closedNeighborSet (f x))
    (u m : α) : L.IsMaxNeighbor (f '' T) (f u) (f m) ↔ K.IsMaxNeighbor T u m := by
  rw [isMaxNeighbor_iff, isMaxNeighbor_iff]
  refine ⟨fun ⟨hm, hsub⟩ ↦ ⟨?_, fun w hw ↦ ?_⟩,
    fun ⟨hm, hsub⟩ ↦ ⟨by rw [← himg u]; exact Set.mem_image_of_mem f hm, fun w' hw' ↦ ?_⟩⟩
  · rw [← himg u] at hm
    exact (Set.mem_image f _ _).mp hm |>.elim fun _ ⟨h1, h2⟩ ↦ hf h2 ▸ h1
  · have h1 := hsub (f w) (by rw [← himg u]; exact Set.mem_image_of_mem f hw)
    rw [← himg w, ← himg m] at h1; exact (Set.image_subset_image_iff hf).mp h1
  · rw [← himg u] at hw'; rcases hw' with ⟨w, hw, rfl⟩
    rw [← himg w, ← himg m]; exact Set.image_mono (hsub w hw)

/-- Maximum neighbors in an induced subgraph `G.induce S` correspond to maximum neighbors in `G`
relative to `Subtype.val '' T`. -/
theorem isMaxNeighbor_induce_iff {S : Set V} {T : Set S} {u m : S} :
    (G.induce S).IsMaxNeighbor T u m ↔ G.IsMaxNeighbor (Subtype.val '' T) u.val m.val := by
  refine (isMaxNeighbor_iff_of_image Subtype.val_injective (fun x ↦ ?_) u m).symm
  ext y
  exact ⟨fun ⟨z, ⟨hzT, hzx⟩, hzy⟩ ↦
      ⟨⟨z, hzT, hzy⟩, hzy ▸ mem_closedNeighborSet_induce_iff.mp hzx⟩,
    fun ⟨⟨z, hzT, hzy⟩, hzx⟩ ↦
      ⟨z, ⟨hzT, mem_closedNeighborSet_induce_iff.mpr (hzy.symm ▸ hzx)⟩, hzy⟩⟩

theorem isMaxNeighbor_induce_univ_iff {S : Set V} {u m : S} :
    (G.induce S).IsMaxNeighbor Set.univ u m ↔ G.IsMaxNeighbor S u.val m.val := by
  rw [isMaxNeighbor_induce_iff, Set.image_univ, Subtype.range_coe]

/-- Graph isomorphisms preserve and reflect maximum neighbors. -/
theorem Iso.isMaxNeighbor_image_iff (e : G ≃g H) (S : Set V) (u m : V) :
    H.IsMaxNeighbor (e '' S) (e u) (e m) ↔ G.IsMaxNeighbor S u m :=
  isMaxNeighbor_iff_of_image e.injective
    (fun x ↦ by rw [Set.image_inter e.injective, e.image_closedNeighborSet]) u m

/-- A bijection `σ : Fin n ≃ V` is a **maximum neighborhood ordering** of `G` if every `σ i`
possesses a maximum neighbor `σ m` with `i ≤ m` inside the suffix `σ '' {j | i ≤ j}`. -/
def IsMaxNeighborhoodOrdering (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ∃ m : Fin n, i ≤ m ∧ G.IsMaxNeighbor (σ '' {j : Fin n | i ≤ j}) (σ i) (σ m)

lemma isMaxNeighborhoodOrdering_def (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.IsMaxNeighborhoodOrdering σ =
      ∀ i : Fin n, ∃ m : Fin n, i ≤ m ∧ G.IsMaxNeighbor (σ '' {j : Fin n | i ≤ j}) (σ i) (σ m) :=
  propext Iff.rfl

@[simp, grind =]
theorem isMaxNeighborhoodOrdering_iff {n : ℕ} {σ : Fin n ≃ V} :
    G.IsMaxNeighborhoodOrdering σ ↔
      ∀ i : Fin n, ∃ m : Fin n, i ≤ m ∧ G.IsMaxNeighbor (σ '' {j : Fin n | i ≤ j}) (σ i) (σ m) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect maximum neighborhood orderings. -/
theorem Iso.isMaxNeighborhoodOrdering_iff (e : G ≃g H) {n : ℕ} (σ : Fin n ≃ V) :
    H.IsMaxNeighborhoodOrdering (σ.trans e.toEquiv) ↔ G.IsMaxNeighborhoodOrdering σ := by
  rw [SimpleGraph.isMaxNeighborhoodOrdering_iff, SimpleGraph.isMaxNeighborhoodOrdering_iff]
  refine forall_congr' fun i ↦ exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  have himg : (σ.trans e.toEquiv) '' {j : Fin n | i ≤ j} = e '' (σ '' {j : Fin n | i ≤ j}) := by
    ext y
    exact ⟨fun ⟨j, hj, hy⟩ ↦ ⟨σ j, ⟨j, hj, rfl⟩, hy⟩, fun ⟨_, ⟨j, hj, rfl⟩, hy⟩ ↦ ⟨j, hj, hy⟩⟩
  rw [himg]; exact e.isMaxNeighbor_image_iff _ (σ i) (σ m)

/-- Eliminating the initial vertex `σ 0` of a maximum neighborhood ordering yields a maximum
neighborhood ordering on the complementary induced subgraph `G.induce ({σ 0}ᶜ)`. -/
theorem IsMaxNeighborhoodOrdering.induce_compl_zero {n : ℕ} {σ : Fin (n + 1) ≃ V}
    (hσ : G.IsMaxNeighborhoodOrdering σ) :
    ∃ τ : Fin n ≃ ({σ 0}ᶜ : Set V), (G.induce ({σ 0}ᶜ)).IsMaxNeighborhoodOrdering τ := by
  classical
  let τ : Fin n ≃ ({σ 0}ᶜ : Set V) :=
    { toFun := fun j ↦ ⟨σ j.succ, fun h ↦ Fin.succ_ne_zero j (σ.injective h)⟩
      invFun := fun x ↦ (σ.symm x.val).pred (fun h ↦ x.property (by simpa using congrArg σ h))
      left_inv := fun j ↦ by simp
      right_inv := fun x ↦ by ext; simp }
  refine ⟨τ, fun i ↦ ?_⟩
  obtain ⟨m, him, hmax⟩ := hσ i.succ
  have hm0 : m ≠ 0 := fun h ↦ by subst h; exact absurd him (Nat.not_lt.mpr (Nat.zero_le _))
  let m' : Fin n := m.pred hm0
  have hm_eq : m'.succ = m := Fin.succ_pred m hm0
  refine ⟨m', by rw [← Fin.succ_le_succ_iff, hm_eq]; exact him, ?_⟩
  rw [isMaxNeighbor_induce_iff]
  have hset : Subtype.val '' (τ '' {j : Fin n | i ≤ j}) =
      σ '' {k : Fin (n + 1) | i.succ ≤ k} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, τ, Equiv.coe_fn_mk]
    refine ⟨by rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j.succ, Fin.succ_le_succ_iff.mpr hj, rfl⟩,
      ?_⟩
    rintro ⟨k, hk, rfl⟩
    have hk0 : k ≠ 0 := fun h ↦ by subst h; exact absurd hk (Nat.not_lt.mpr (Nat.zero_le _))
    exact ⟨⟨σ k, fun h ↦ hk0 (σ.injective h)⟩, ⟨k.pred hk0,
      by rw [← Fin.succ_le_succ_iff, Fin.succ_pred]; exact hk,
      by ext; simp [Fin.succ_pred]⟩, rfl⟩
  rw [hset]; simpa [τ, hm_eq] using hmax

/-- A simple graph `G` is **dually chordal** if its vertex type admits a finite maximum
neighborhood ordering. -/
def IsDuallyChordal (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ V), G.IsMaxNeighborhoodOrdering σ

lemma isDuallyChordal_def (G : SimpleGraph V) :
    G.IsDuallyChordal = ∃ (n : ℕ) (σ : Fin n ≃ V), G.IsMaxNeighborhoodOrdering σ :=
  propext Iff.rfl

@[simp, grind =]
theorem isDuallyChordal_iff :
    G.IsDuallyChordal ↔ ∃ (n : ℕ) (σ : Fin n ≃ V), G.IsMaxNeighborhoodOrdering σ := Iff.rfl

/-- Every dually chordal graph has a finite vertex type. -/
theorem IsDuallyChordal.finite (hG : G.IsDuallyChordal) : Finite V :=
  let ⟨n, σ, _⟩ := hG; Finite.of_equiv (Fin n) σ

/-- Graph isomorphisms preserve and reflect dual chordality. -/
theorem Iso.isDuallyChordal_iff (e : G ≃g H) : G.IsDuallyChordal ↔ H.IsDuallyChordal :=
  ⟨fun ⟨n, σ, hσ⟩ ↦ ⟨n, σ.trans e.toEquiv, (e.isMaxNeighborhoodOrdering_iff σ).mpr hσ⟩,
   fun ⟨n, τ, hτ⟩ ↦ ⟨n, τ.trans e.symm.toEquiv, (e.symm.isMaxNeighborhoodOrdering_iff τ).mpr hτ⟩⟩

end Definitions

section Families

variable {V : Type*} {G : SimpleGraph V}

/-- Any graph on an empty vertex type is dually chordal. -/
theorem isDuallyChordal_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.IsDuallyChordal :=
  ⟨0, Equiv.equivOfIsEmpty (Fin 0) V, fun i ↦ Fin.elim0 i⟩

/-- Any graph on a subsingleton vertex type is dually chordal. -/
theorem isDuallyChordal_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.IsDuallyChordal := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    have : Unique V := ⟨⟨v⟩, fun x ↦ Subsingleton.elim x v⟩
    refine ⟨1, Equiv.ofUnique (Fin 1) V, fun i ↦ ⟨i, le_rfl, ?_⟩⟩
    rw [isMaxNeighbor_iff]
    refine ⟨⟨⟨i, show i ≤ i from le_rfl, rfl⟩, G.self_mem_closedNeighborSet _⟩, fun w _ ↦ ?_⟩
    rw [Subsingleton.elim w (Equiv.ofUnique (Fin 1) V i)]
  · have : IsEmpty V := not_nonempty_iff.mp hV; exact isDuallyChordal_of_isEmpty G

/-- Every finite edgeless graph `⊥` is dually chordal. -/
theorem isDuallyChordal_bot [Finite V] : (⊥ : SimpleGraph V).IsDuallyChordal := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, (Fintype.equivFin V).symm, fun i ↦ ⟨i, le_rfl, ?_⟩⟩
  rw [isMaxNeighbor_iff]
  refine ⟨⟨⟨i, show i ≤ i from le_rfl, rfl⟩, self_mem_closedNeighborSet _ _⟩, fun w hw ↦ ?_⟩
  rw [show w = (Fintype.equivFin V).symm i by simpa [closedNeighborSet_bot] using hw.2]

/-- Every finite complete graph `⊤` is dually chordal. -/
theorem isDuallyChordal_top [Finite V] : (⊤ : SimpleGraph V).IsDuallyChordal := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, (Fintype.equivFin V).symm, fun i ↦ ⟨i, le_rfl, ?_⟩⟩
  rw [isMaxNeighbor_iff]; simp [closedNeighborSet_top]

/-- Every finite graph possessing a universal vertex is dually chordal, witnessed by placing the
universal vertex last in any vertex ordering. -/
theorem IsUniversal.isDuallyChordal [Finite V] {u : V} (hu : G.IsUniversal u) :
    G.IsDuallyChordal := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := ⟨u⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  let e : Fin (m + 1) ≃ V := (finCongr hm.symm).trans (Fintype.equivFin V).symm
  let σ : Fin (m + 1) ≃ V := (Equiv.swap (e.symm u) (Fin.last m)).trans e
  have hlast : σ (Fin.last m) = u := by simp [σ]
  have huniv : G.closedNeighborSet u = Set.univ := by
    rw [closedNeighborSet_def]; exact insert_neighborSet_eq_univ.mpr hu
  refine ⟨m + 1, σ, fun i ↦ ⟨Fin.last m, Fin.le_last i, ?_⟩⟩
  rw [isMaxNeighbor_iff, hlast, huniv]
  refine ⟨⟨⟨Fin.last m, Fin.le_last i, hlast⟩, ?_⟩, fun _ _ ↦ by simp⟩
  rw [mem_closedNeighborSet]
  exact if hiu : u = σ i then Or.inl hiu else Or.inr (hu hiu).symm

private theorem isUniversal_wheelGraph_none (n : ℕ) : (wheelGraph n).IsUniversal none
  | none, h => False.elim (h rfl)
  | some i, _ => wheelGraph_adj_none_some n i

/-- Every wheel graph `wheelGraph n` is dually chordal. -/
theorem isDuallyChordal_wheelGraph (n : ℕ) : (wheelGraph n).IsDuallyChordal :=
  (isUniversal_wheelGraph_none n).isDuallyChordal

private noncomputable def consComplEquiv {v : V} {n : ℕ}
    (τ : Fin n ≃ ({v}ᶜ : Set V)) : Fin (n + 1) ≃ V := by
  classical
  exact { toFun := Fin.cases v (fun j ↦ (τ j).val)
          invFun := fun x ↦ if hx : x = v then 0 else (τ.symm ⟨x, hx⟩).succ
          left_inv := fun i ↦ Fin.cases (by simp)
            (fun j ↦ by have hj : (τ j).val ≠ v := (τ j).property; simp [hj]) i
          right_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx] }

private lemma consComplEquiv_zero {v : V} {n : ℕ} (τ : Fin n ≃ ({v}ᶜ : Set V)) :
    consComplEquiv τ 0 = v := rfl

private lemma consComplEquiv_succ {v : V} {n : ℕ} (τ : Fin n ≃ ({v}ᶜ : Set V)) (j : Fin n) :
    consComplEquiv τ j.succ = (τ j).val := rfl

private lemma isMaxNeighbor_consComplEquiv_succ {v : V} {n : ℕ} {τ : Fin n ≃ ({v}ᶜ : Set V)}
    (hτ : (G.induce ({v}ᶜ)).IsMaxNeighborhoodOrdering τ) (j : Fin n) :
    ∃ m : Fin (n + 1), j.succ ≤ m ∧
      G.IsMaxNeighbor (consComplEquiv τ '' {k : Fin (n + 1) | j.succ ≤ k})
        (consComplEquiv τ j.succ) (consComplEquiv τ m) := by
  obtain ⟨m', hjm', hmax'⟩ := hτ j
  refine ⟨m'.succ, Fin.succ_le_succ_iff.mpr hjm', ?_⟩
  have himg : consComplEquiv τ '' {k : Fin (n + 1) | j.succ ≤ k} =
      Subtype.val '' (τ '' {r : Fin n | j ≤ r}) := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨_, ⟨r, hr, hrx⟩, hx⟩ ↦
      ⟨r.succ, Fin.succ_le_succ_iff.mpr hr, by rw [consComplEquiv_succ, hrx, hx]⟩⟩
    rintro ⟨k, hk, rfl⟩
    have hk0 : k ≠ 0 := fun h ↦ by subst h; exact absurd hk (Nat.not_lt.mpr (Nat.zero_le _))
    exact ⟨τ (k.pred hk0), ⟨k.pred hk0,
      by rw [← Fin.succ_le_succ_iff, Fin.succ_pred]; exact hk, rfl⟩,
      by rw [← consComplEquiv_succ τ (k.pred hk0), Fin.succ_pred]⟩
  rw [himg, consComplEquiv_succ, consComplEquiv_succ, ← isMaxNeighbor_induce_iff]; exact hmax'

/-- Prepending an isolated vertex `v` preserves dual chordality. -/
theorem IsDuallyChordal.of_isIsolated_induce_compl {v : V} (hiso : G.IsIsolated v)
    (hcompl : (G.induce ({v}ᶜ)).IsDuallyChordal) : G.IsDuallyChordal := by
  obtain ⟨n, τ, hτ⟩ := hcompl
  refine ⟨n + 1, consComplEquiv τ, Fin.cases ⟨0, le_rfl, ?_⟩
    (isMaxNeighbor_consComplEquiv_succ hτ)⟩
  have hclosed : G.closedNeighborSet v = {v} := by
    ext x; simp only [mem_closedNeighborSet, Set.mem_singleton_iff, or_iff_left_iff_imp]
    exact fun hadj ↦ False.elim (hiso x hadj)
  rw [image_Ici_zero, isMaxNeighbor_univ_iff, consComplEquiv_zero, hclosed]
  exact ⟨rfl, fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw, hclosed]⟩

/-- Prepending a vertex `v` that possesses a strict maximum neighbor `m ≠ v` in `G` preserves
dual chordality. -/
theorem IsDuallyChordal.of_isMaxNeighbor_univ_induce_compl {v m : V} (hmv : m ≠ v)
    (hmax : G.IsMaxNeighbor Set.univ v m) (hcompl : (G.induce ({v}ᶜ)).IsDuallyChordal) :
    G.IsDuallyChordal := by
  obtain ⟨n, τ, hτ⟩ := hcompl
  refine ⟨n + 1, consComplEquiv τ, Fin.cases ?_ (isMaxNeighbor_consComplEquiv_succ hτ)⟩
  let r : Fin n := τ.symm ⟨m, hmv⟩
  have hmr : consComplEquiv τ r.succ = m := by simp [consComplEquiv_succ, r]
  exact ⟨r.succ, Fin.zero_le _, by rw [image_Ici_zero, consComplEquiv_zero, hmr]; exact hmax⟩

private lemma isDuallyChordal_of_isAcyclic_aux :
    ∀ k : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = k → H.IsAcyclic → H.IsDuallyChordal
  | 0, W, _, H, hk, _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hk; isDuallyChordal_of_isEmpty H
  | k + 1, W, _, H, hk, hH => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hdeg⟩ := hH.exists_degree_le_one
    let U : Set W := {v}ᶜ
    have hcardU : Fintype.card U = k := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v} : Set W)
      omega
    let emb : H.induce U ↪g H := Embedding.induce U
    have hIH := isDuallyChordal_of_isAcyclic_aux k (H.induce U) hcardU
      (fun _ c hc ↦ hH (c.map emb.toHom) (hc.map emb.injective))
    by_cases h0 : H.degree v = 0
    · refine IsDuallyChordal.of_isIsolated_induce_compl (fun w hadj ↦ ?_) hIH
      have hw : w ∈ H.neighborFinset v := (mem_neighborFinset H v w).mpr hadj
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0; simp [h0] at hw
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
        (by rw [card_neighborFinset_eq_degree]; omega : (H.neighborFinset v).card = 1)
      have huv : H.Adj v u :=
        (mem_neighborFinset H v u).mp (by rw [hu]; exact Finset.mem_singleton_self u)
      refine IsDuallyChordal.of_isMaxNeighbor_univ_induce_compl (H.ne_of_adj huv).symm ?_ hIH
      have hclosed : H.closedNeighborSet v = {v, u} := by
        ext x; rw [mem_closedNeighborSet, ← mem_neighborFinset, hu, Finset.mem_singleton]; simp
      rw [isMaxNeighbor_univ_iff, hclosed]
      refine ⟨Or.inr rfl, fun w hw ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hw with hwv | hwu
      · rw [hwv, hclosed]; intro z hz
        rcases Set.mem_insert_iff.mp hz with hzv | hzu
        · rw [hzv]; exact (H.mem_closedNeighborSet u v).mpr (Or.inr huv.symm)
        · rw [Set.mem_singleton_iff.mp hzu]; exact H.self_mem_closedNeighborSet u
      · rw [Set.mem_singleton_iff.mp hwu]

/-- Every finite acyclic simple graph (forest) is dually chordal. -/
theorem IsAcyclic.isDuallyChordal [Finite V] (hG : G.IsAcyclic) : G.IsDuallyChordal := by
  cases nonempty_fintype V; exact isDuallyChordal_of_isAcyclic_aux (Fintype.card V) G rfl hG

/-- Every finite tree is dually chordal. -/
theorem IsTree.isDuallyChordal [Finite V] (hG : G.IsTree) : G.IsDuallyChordal :=
  hG.isAcyclic.isDuallyChordal

/-- Every path graph `pathGraph n` is dually chordal. -/
theorem isDuallyChordal_pathGraph (n : ℕ) : (pathGraph n).IsDuallyChordal :=
  (isAcyclic_pathGraph n).isDuallyChordal

end Families

section SpanningTree

variable {V : Type*} {G : SimpleGraph V}

private def parentGraph {W : Type*} (r₀ : W) (f : W → ℕ) (p : W → W)
    (hfp : ∀ z, z ≠ r₀ → f (p z) < f z) : SimpleGraph W where
  Adj a b := (a ≠ r₀ ∧ b = p a) ∨ (b ≠ r₀ ∧ a = p b)
  symm.symm _ _ h := h.symm
  loopless.irrefl a h := by
    rcases h with ⟨ha, heq⟩ | ⟨ha, heq⟩ <;>
      · have hlt := hfp a ha; rw [← heq] at hlt; exact lt_irrefl _ hlt

private lemma isTree_parentGraph {W : Type*} (r₀ : W) (f : W → ℕ) (p : W → W)
    (hf0 : ∀ z, f z = 0 ↔ z = r₀) (hfp : ∀ z, z ≠ r₀ → f (p z) < f z) :
    (parentGraph r₀ f p hfp).IsTree := by
  let T := parentGraph r₀ f p hfp
  have hacyc : T.IsAcyclic := by
    refine isAcyclic_of_forall_adj_le_eq f fun v u w huv hvw hfuv hfwv ↦ ?_
    have hpar : ∀ {x : W}, T.Adj v x → f x ≤ f v → x = p v := by
      rintro x (⟨_, rfl⟩ | ⟨hx, rfl⟩) hle
      · rfl
      · exact False.elim ((not_lt_of_ge hle) (hfp x hx))
    exact (hpar huv hfuv).trans (hpar hvw hfwv).symm
  have hreach : ∀ k : ℕ, ∀ z : W, f z ≤ k → T.Reachable z r₀ := by
    intro k; induction k with
    | zero => intro z hz; rw [(hf0 z).mp (Nat.eq_zero_of_le_zero hz)]
    | succ k ih =>
      intro z hz
      by_cases hzr : z = r₀
      · rw [hzr]
      · have hadj : T.Adj z (p z) := Or.inl ⟨hzr, rfl⟩
        have hlt := hfp z hzr; exact hadj.reachable.trans (ih (p z) (by omega))
  have : Nonempty W := ⟨r₀⟩
  exact ⟨⟨fun a b ↦ (hreach (f a) a le_rfl).trans (hreach (f b) b le_rfl).symm⟩, hacyc⟩

private lemma connected_induce_parentGraph {W : Type*} (r₀ : W) (f : W → ℕ) (p : W → W)
    (hfp : ∀ z, z ≠ r₀ → f (p z) < f z) {S : Set W} {r : W} (hr : r ∈ S)
    (hclosed : ∀ z ∈ S, z ≠ r → z ≠ r₀ ∧ p z ∈ S) :
    ((parentGraph r₀ f p hfp).induce S).Connected := by
  let T := parentGraph r₀ f p hfp
  have hreach : ∀ k : ℕ, ∀ z : S, f z.val ≤ k → (T.induce S).Reachable z ⟨r, hr⟩ := by
    intro k; induction k with
    | zero =>
      intro z hz
      by_cases hzr : z.val = r
      · have hzr' : z = ⟨r, hr⟩ := Subtype.ext hzr; rw [hzr']
      · obtain ⟨hz0, _⟩ := hclosed z.val z.property hzr; have hlt := hfp z.val hz0; omega
    | succ k ih =>
      intro z hz
      by_cases hzr : z.val = r
      · have hzr' : z = ⟨r, hr⟩ := Subtype.ext hzr; rw [hzr']
      · obtain ⟨hz0, hpS⟩ := hclosed z.val z.property hzr
        have hadj : (T.induce S).Adj z ⟨p z.val, hpS⟩ := Or.inl ⟨hz0, rfl⟩
        have hlt : f (⟨p z.val, hpS⟩ : S).val < f z.val := hfp z.val hz0
        exact hadj.reachable.trans (ih ⟨p z.val, hpS⟩ (by omega))
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b ↦ (hreach (f a.val) a le_rfl).trans (hreach (f b.val) b le_rfl).symm⟩

private lemma mem_support_and_treeParent_of_sector {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {o z x y : W} (w : T.Walk x y)
    (hx : x ∈ hT.sector o z) (hy : y ∉ hT.sector o z) :
    z ∈ w.support ∧ hT.treeParent o z ∈ w.support := by
  induction w with
  | nil => exact False.elim (hy hx)
  | @cons a b _ hadj w' ih =>
    by_cases hb : b ∈ hT.sector o z
    · obtain ⟨h1, h2⟩ := ih hb hy; exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · rcases (hT.adj_iff_isChild_or_isChild).mp hadj with hc | hc
      · exact False.elim (hb ((hT.mem_sector_iff).mpr
          (hT.isAncestor_trans ((hT.mem_sector_iff).mp hx) hc.isAncestor)))
      · have hpa : hT.treeParent o a = b := hT.isAncestor_treeParent_of_isChild hc
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hc.ne_root).mp
            ((hT.mem_sector_iff).mp hx) with rfl | hanc
        · refine ⟨Walk.start_mem_support _, ?_⟩
          rw [hpa]; exact List.mem_cons_of_mem z (Walk.start_mem_support w')
        · rw [hpa] at hanc; exact False.elim (hb ((hT.mem_sector_iff).mpr hanc))

private lemma exists_min_parent_closed_of_induce_connected {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (o : W) {S : Set W} (hconn : (T.induce S).Connected) :
    ∃ r ∈ S, ∀ z ∈ S, z ≠ r → z ≠ o ∧ hT.treeParent o z ∈ S := by
  obtain ⟨⟨s₀, hs₀⟩⟩ := hconn.nonempty
  have hne_img : (T.vertexLength o '' S).Nonempty := ⟨T.vertexLength o s₀, s₀, hs₀, rfl⟩
  obtain ⟨k, ⟨r, hrS, hkr⟩, hmin⟩ :=
    WellFounded.has_min Nat.lt_wfRel.wf (T.vertexLength o '' S) hne_img
  have hr_le : ∀ y ∈ S, T.vertexLength o r ≤ T.vertexLength o y := fun y hy ↦ by
    have hnot : ¬ T.vertexLength o y < k := hmin _ ⟨y, hy, rfl⟩; omega
  refine ⟨r, hrS, fun z hzS hzr ↦ ?_⟩
  have hzo : z ≠ o := fun h ↦ by
    subst h
    have h0 : T.vertexLength z r ≤ 0 := by simpa [vertexLength_self] using hr_le z hzS
    exact hzr ((hT.vertexLength_eq_zero_iff).mp (Nat.eq_zero_of_le_zero h0)).symm
  have hr_not_sec : r ∉ hT.sector o z := fun hsec ↦
    (not_lt_of_ge (hr_le z hzS)) (hT.vertexLength_lt_of_isAncestor_ne
      ((hT.mem_sector_iff).mp hsec) hzr)
  obtain ⟨w_S⟩ := hconn.preconnected ⟨z, hzS⟩ ⟨r, hrS⟩
  let emb : T.induce S ↪g T := Embedding.induce S
  have hmem := (mem_support_and_treeParent_of_sector hT (w_S.map emb.toHom)
    (hT.self_mem_sector o z) hr_not_sec).2
  rw [Walk.support_map] at hmem; rcases List.mem_map.mp hmem with ⟨x, _, hval⟩
  exact ⟨hzo, hval ▸ x.property⟩

private lemma exists_star_spanning_tree {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    {v₀ : W} (hv₀ : H.IsMaxNeighbor Set.univ v₀ v₀) :
    ∃ T : SimpleGraph W, T ≤ H ∧ T.IsTree ∧
      ∀ x : W, (T.induce (H.closedNeighborSet x)).Connected := by
  classical
  rw [isMaxNeighbor_univ_iff] at hv₀
  have huniv : ∀ y : W, y ∈ H.closedNeighborSet v₀ := fun y ↦ by
    obtain ⟨w⟩ := hconn.preconnected v₀ y
    have hwalk : ∀ {a b : W}, H.Walk a b →
        a ∈ H.closedNeighborSet v₀ → b ∈ H.closedNeighborSet v₀ := by
      intro a b q; induction q with
      | nil => exact id
      | @cons x z _ hadj _ ih =>
        exact fun hx ↦ ih (hv₀.2 x hx ((H.mem_closedNeighborSet x z).mpr (Or.inr hadj)))
    exact hwalk w (H.self_mem_closedNeighborSet v₀)
  have hf0 : ∀ z : W, (if z = v₀ then 0 else 1) = 0 ↔ z = v₀ := fun z ↦ by
    split_ifs with h <;> simp [h]
  have hfp : ∀ z : W, z ≠ v₀ →
      (if v₀ = v₀ then 0 else 1) < (if z = v₀ then 0 else 1) := fun z hz ↦ by simp [hz]
  let T := parentGraph v₀ (fun z ↦ if z = v₀ then 0 else 1) (fun _ ↦ v₀) hfp
  have hTle : T ≤ H := fun a b hadj ↦ by
    rcases hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · exact (adj_of_mem_closedNeighborSet_ne (huniv a) ha).symm
    · exact adj_of_mem_closedNeighborSet_ne (huniv b) hb
  refine ⟨T, hTle, isTree_parentGraph v₀ _ _ hf0 hfp, fun x ↦ ?_⟩
  have hv₀x : v₀ ∈ H.closedNeighborSet x := (mem_closedNeighborSet_comm H).mp (huniv x)
  exact connected_induce_parentGraph v₀ _ _ hfp hv₀x fun z _ hzv ↦ ⟨hzv, hv₀x⟩

private lemma exists_spanning_tree_of_mno :
    ∀ n : ℕ, ∀ {W : Type*} (H : SimpleGraph W) (σ : Fin n ≃ W),
      H.Connected → H.IsMaxNeighborhoodOrdering σ →
        ∃ T : SimpleGraph W, T ≤ H ∧ T.IsTree ∧
          ∀ x : W, (T.induce (H.closedNeighborSet x)).Connected
  | 0, _, _, σ, hconn, _ => False.elim (Fin.elim0 (σ.symm hconn.nonempty.some))
  | 1, W, H, σ, _, _ => by
    have : Unique W := ⟨⟨σ 0⟩, fun x ↦ σ.symm_apply_eq.mp (Subsingleton.elim _ _)⟩
    refine ⟨⊥, bot_le, ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩, isAcyclic_bot⟩,
      fun x ↦ ?_⟩
    have : Nonempty (H.closedNeighborSet x) := ⟨⟨x, H.self_mem_closedNeighborSet x⟩⟩
    exact ⟨fun a b ↦ Subsingleton.elim a b ▸ Reachable.refl a⟩
  | k + 2, W, H, σ, hconn, hσ => by
    classical
    let v₀ : W := σ 0
    by_cases hstrict : ∃ m : Fin (k + 2), m ≠ 0 ∧ H.IsMaxNeighbor Set.univ v₀ (σ m)
    · obtain ⟨m, hm0, hmax⟩ := hstrict
      let u₀ : W := σ m
      have hu₀ : u₀ ≠ v₀ := fun h ↦ hm0 (σ.injective h)
      let U : Set W := {v₀}ᶜ
      let u₀' : U := ⟨u₀, hu₀⟩
      have hmax_sub : ∀ {w : W}, w ∈ H.closedNeighborSet v₀ →
          H.closedNeighborSet w ⊆ H.closedNeighborSet u₀ :=
        fun hw ↦ (isMaxNeighbor_univ_iff.mp hmax).2 _ hw
      have hU_conn : (H.induce U).Connected := by
        let ret : W → U := fun z ↦ if hz : z = v₀ then u₀' else ⟨z, hz⟩
        have hbase {b : W} (hb : b ≠ v₀) (hadj : H.Adj v₀ b) :
            (H.induce U).Reachable u₀' ⟨b, hb⟩ := by
          rcases (H.mem_closedNeighborSet u₀ b).mp
              (hmax_sub ((H.mem_closedNeighborSet v₀ b).mpr (Or.inr hadj))
                (H.self_mem_closedNeighborSet b)) with rfl | hub
          · exact Reachable.refl _
          · exact Adj.reachable (G := H.induce U) (u := u₀') (v := ⟨b, hb⟩) hub
        have hstep : ∀ {a b : W}, H.Adj a b → (H.induce U).Reachable (ret a) (ret b) := by
          intro a b hadj
          by_cases ha : a = v₀
          · subst ha; have hb : b ≠ v₀ := (H.ne_of_adj hadj).symm
            simp only [ret, ↓reduceDIte, hb]; exact hbase hb hadj
          · by_cases hb : b = v₀
            · subst hb; simp only [ret, ↓reduceDIte, ha]; exact (hbase ha hadj.symm).symm
            · simp only [ret, ↓reduceDIte, ha, hb]
              exact Adj.reachable (G := H.induce U) (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hadj
        have hwalk : ∀ {a b : W}, H.Walk a b → (H.induce U).Reachable (ret a) (ret b) := by
          intro a b w; induction w with
          | nil => exact Reachable.refl _
          | cons hadj _ ih => exact (hstep hadj).trans ih
        have : Nonempty U := ⟨u₀'⟩
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨w⟩ := hconn.preconnected x.val y.val
        simpa [ret, show x.val ≠ v₀ from x.property, show y.val ≠ v₀ from y.property] using hwalk w
      obtain ⟨τ, hτ⟩ := hσ.induce_compl_zero
      obtain ⟨T', hT'le, hT'tree, hT'closed⟩ :=
        exists_spanning_tree_of_mno (k + 1) (H.induce U) τ hU_conn hτ
      let rnk : W → ℕ := fun z ↦ if hz : z = v₀ then 1 else T'.vertexLength u₀' ⟨z, hz⟩
      let par : W → W := fun z ↦
        if hz : z = v₀ then u₀
        else if z ∈ H.closedNeighborSet v₀ ∧
            (hT'tree.treeParent u₀' ⟨z, hz⟩).val ∉ H.closedNeighborSet v₀ then u₀
        else (hT'tree.treeParent u₀' ⟨z, hz⟩).val
      have hrnk : ∀ x : U, rnk x.val = T'.vertexLength u₀' x := fun x ↦ by
        dsimp only [rnk]; split
        · next h => exact False.elim (x.property h)
        · rfl
      have hpar_U : ∀ x : U, par x.val =
          if x.val ∈ H.closedNeighborSet v₀ ∧
              (hT'tree.treeParent u₀' x).val ∉ H.closedNeighborSet v₀ then u₀
          else (hT'tree.treeParent u₀' x).val := fun x ↦ by
        dsimp only [par]; split
        · next h => exact False.elim (x.property h)
        · rfl
      have hf0 : ∀ z, rnk z = 0 ↔ z = u₀ := fun z ↦ by
        by_cases hz : z = v₀
        · subst hz; simp [rnk, hu₀.symm]
        · rw [hrnk ⟨z, hz⟩, hT'tree.vertexLength_eq_zero_iff, Subtype.ext_iff]
      have hfp : ∀ z, z ≠ u₀ → rnk (par z) < rnk z ∧ H.Adj z (par z) := by
        intro z hzu
        by_cases hzv : z = v₀
        · subst hzv
          have hpv : par v₀ = u₀ := by simp [par]
          have hrv : rnk v₀ = 1 := by simp [rnk]
          rw [hpv, hrv, hrnk u₀', vertexLength_self]
          exact ⟨Nat.zero_lt_one, hmax.adj_of_ne hu₀⟩
        · let z' : U := ⟨z, hzv⟩
          have hzu' : z' ≠ u₀' := fun h ↦ hzu (congrArg Subtype.val h)
          rw [hpar_U z', hrnk z']
          split_ifs with hcond
          · rw [hrnk u₀', vertexLength_self]
            have hzu_mem : z ∈ H.closedNeighborSet u₀ :=
              hmax_sub hcond.1 (H.self_mem_closedNeighborSet z)
            exact ⟨hT'tree.vertexLength_pos_of_ne hzu',
              (adj_of_mem_closedNeighborSet_ne hzu_mem hzu).symm⟩
          · rw [hrnk (hT'tree.treeParent u₀' z')]
            have hlen := hT'tree.vertexLength_treeParent_add_one hzu'
            exact ⟨by omega, (hT'le (hT'tree.adj_treeParent hzu')).symm⟩
      let T := parentGraph u₀ rnk par (fun z hz ↦ (hfp z hz).1)
      have hTle : T ≤ H := fun a b hadj ↦ by
        rcases hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · exact (hfp a ha).2
        · exact ((hfp b hb).2).symm
      refine ⟨T, hTle, isTree_parentGraph u₀ _ _ hf0 (fun z hz ↦ (hfp z hz).1), fun x ↦ ?_⟩
      by_cases hxv : x = v₀
      · subst hxv
        have hu₀_mem : u₀ ∈ H.closedNeighborSet v₀ := hmax.mem_closedNeighborSet
        refine connected_induce_parentGraph u₀ _ _ (fun z hz ↦ (hfp z hz).1) hu₀_mem
          fun z hz hzu ↦ ⟨hzu, ?_⟩
        by_cases hzv : z = v₀
        · subst hzv; simp [par, hu₀_mem]
        · simp only [par, hzv, ↓reduceDIte]
          split_ifs with hcond
          · exact hu₀_mem
          · push Not at hcond; exact hcond hz
      · obtain ⟨r', hr'S, hr'closed⟩ :=
          exists_min_parent_closed_of_induce_connected hT'tree u₀' (hT'closed ⟨x, hxv⟩)
        refine connected_induce_parentGraph u₀ _ _ (fun z hz ↦ (hfp z hz).1)
          (mem_closedNeighborSet_induce_iff.mp hr'S) fun z hzx hzr ↦ ?_
        by_cases hzv : z = v₀
        · subst hzv; simp only [par, ↓reduceDIte]
          exact ⟨hu₀.symm, (mem_closedNeighborSet_comm H).mp
            (hmax_sub ((mem_closedNeighborSet_comm H).mp hzx) (H.self_mem_closedNeighborSet x))⟩
        · obtain ⟨hz'u₀, hpz'S⟩ := hr'closed ⟨z, hzv⟩
            (mem_closedNeighborSet_induce_iff.mpr hzx) (fun h ↦ hzr (congrArg Subtype.val h))
          refine ⟨fun h ↦ hz'u₀ (Subtype.ext h), ?_⟩
          simp only [par, hzv, ↓reduceDIte]
          split_ifs with hcond
          · exact (mem_closedNeighborSet_comm H).mp
              (hmax_sub hcond.1 ((mem_closedNeighborSet_comm H).mp hzx))
          · exact mem_closedNeighborSet_induce_iff.mp hpz'S
    · push Not at hstrict
      obtain ⟨m, _, hmax0⟩ := hσ 0
      rw [image_Ici_zero] at hmax0
      have hm0 : m = 0 := by by_contra hne; exact hstrict m hne hmax0
      subst hm0; exact exists_star_spanning_tree hconn hmax0

/-- **Brandstädt–Dragan–Chepoi–Voloshin Spanning-Tree Theorem**: every connected dually chordal
graph admits a spanning tree `T ≤ G` in which every closed neighborhood `G.closedNeighborSet v`
induces a connected subtree. -/
theorem IsDuallyChordal.exists_isTree_le_closedNeighborSet_connected
    (hG : G.IsDuallyChordal) (hconn : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ v : V, (T.induce (G.closedNeighborSet v)).Connected :=
  let ⟨n, σ, hσ⟩ := hG; exists_spanning_tree_of_mno n G σ hconn hσ

end SpanningTree

section TwoConnectedTriangle

variable {V : Type*} {G : SimpleGraph V}

private lemma uniquePath_support_subset_of_induce_connected {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS : (T.induce S).Connected) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ z ∈ (hT.uniquePath x y).support, z ∈ S := by
  obtain ⟨p_S, hp_S⟩ := (hS.preconnected ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  let emb : T.induce S ↪g T := Embedding.induce S
  let p : T.Walk x y := p_S.map emb.toHom
  have heq : p = hT.uniquePath x y := hT.uniquePath_eq_of_isPath (hp_S.map emb.injective)
  intro z hz
  have hz' : z ∈ (p_S.map emb.toHom).support := by change z ∈ p.support; rw [heq]; exact hz
  rw [Walk.support_map] at hz'; rcases List.mem_map.mp hz' with ⟨w, _, rfl⟩; exact w.property

private lemma exists_crossing_edge_of_preconnected {W : Type*} {K : SimpleGraph W}
    (hpre : K.Preconnected) {R : Set W} {x y : W} (hx : x ∈ R) (hy : y ∉ R) :
    ∃ p ∈ R, ∃ q ∉ R, K.Adj p q := by
  classical
  obtain ⟨w⟩ := hpre x y
  have hwalk : ∀ {a b : W}, K.Walk a b → a ∈ R → b ∉ R → ∃ p ∈ R, ∃ q ∉ R, K.Adj p q := by
    intro a b q_walk; induction q_walk with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons u v _ hadj _ ih =>
      exact fun hu hc ↦ if hv : v ∈ R then ih hv hc else ⟨u, hu, v, hv, hadj⟩
  exact hwalk w hx hy

private lemma reachable_induce_of_support_subset {K : SimpleGraph V} {S : Set V}
    {a b : V} (p : K.Walk a b) (hsub : ∀ z ∈ p.support, z ∈ S) :
    (K.induce S).Reachable ⟨a, hsub a (Walk.start_mem_support p)⟩
      ⟨b, hsub b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y _ hadj rest ih =>
    exact (Adj.reachable (G := K.induce S) (u := ⟨x, hsub x (Walk.start_mem_support _)⟩)
      (v := ⟨y, hsub y (List.mem_cons_of_mem x (Walk.start_mem_support rest))⟩) hadj).trans
      (ih fun z hz ↦ hsub z (List.mem_cons_of_mem x hz))

/-- In a `2`-vertex-connected dually chordal graph, every proper subset `H ≠ Set.univ` containing
at least one edge of `G` admits an edge `u ~ v` in `H` and an external common neighbor `w ∉ H`
forming a triangle in `G`. -/
theorem IsDuallyChordal.exists_adj_mem_notMem_of_isVertexConnected_two
    (hG : G.IsDuallyChordal) (h2 : G.IsVertexConnected 2)
    {H : Set V} (hxy : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y) (hH : H ≠ Set.univ) :
    ∃ u ∈ H, ∃ v ∈ H, ∃ w ∉ H, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
  by_contra hno; push Not at hno
  have hclosed : ∀ ⦃u v w : V⦄, u ∈ H → v ∈ H → G.Adj u v → G.Adj u w → G.Adj v w → w ∈ H := by
    intro u v w hu hv huv huw hvw; by_contra hw; exact hno u hu v hv w hw huv huw hvw
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hxy
  let H₀ : Set V := {z : V | ∃ hz : z ∈ H, (G.induce H).Reachable ⟨x₀, hx₀⟩ ⟨z, hz⟩}
  have hx₀₀ : x₀ ∈ H₀ := ⟨hx₀, Reachable.refl _⟩
  have hy₀₀ : y₀ ∈ H₀ :=
    ⟨hy₀, Adj.reachable (G := G.induce H) (u := ⟨x₀, hx₀⟩) (v := ⟨y₀, hy₀⟩) hxy₀⟩
  have hH₀_ne : H₀ ≠ Set.univ :=
    fun heq ↦ hH (Set.eq_univ_of_subset (fun _ hz ↦ hz.1 : H₀ ⊆ H) heq)
  have hH₀_closed : ∀ ⦃u v w : V⦄,
      u ∈ H₀ → v ∈ H₀ → G.Adj u v → G.Adj u w → G.Adj v w → w ∈ H₀ := by
    intro u v w ⟨hu, hru⟩ ⟨hv, _⟩ huv huw hvw
    have hwH : w ∈ H := hclosed hu hv huv huw hvw
    exact ⟨hwH, hru.trans (Adj.reachable (G := G.induce H) (u := ⟨u, hu⟩) (v := ⟨w, hwH⟩) huw)⟩
  have hGH₀_conn : (G.induce H₀).Connected := by
    have : Nonempty H₀ := ⟨⟨x₀, hx₀₀⟩⟩
    have hlift : ∀ {a b : H}, (G.induce H).Walk a b → ∀ ha₀ : a.val ∈ H₀,
        ∃ hb₀ : b.val ∈ H₀, (G.induce H₀).Reachable ⟨a.val, ha₀⟩ ⟨b.val, hb₀⟩ := by
      intro a b p; induction p with
      | nil => exact fun ha₀ ↦ ⟨ha₀, Reachable.refl _⟩
      | @cons u v _ hadj _ ih =>
        intro hu₀; have hv₀ : v.val ∈ H₀ := ⟨v.property, hu₀.2.trans (Adj.reachable hadj)⟩
        obtain ⟨hc₀, hrc⟩ := ih hv₀
        exact ⟨hc₀,
          (Adj.reachable (G := G.induce H₀) (u := ⟨u.val, hu₀⟩) (v := ⟨v.val, hv₀⟩) hadj).trans hrc⟩
    exact ⟨fun ⟨_, _, ⟨wa⟩⟩ ⟨_, _, ⟨wb⟩⟩ ↦ (hlift wa hx₀₀).2.symm.trans (hlift wb hx₀₀).2⟩
  obtain ⟨T, hTle, hTtree, hTclosed⟩ :=
    hG.exists_isTree_le_closedNeighborSet_connected (h2.connected (by decide))
  have hTH₀_conn : (T.induce H₀).Connected := by
    have hstep : ∀ {u v : H₀}, (G.induce H₀).Adj u v → (T.induce H₀).Reachable u v := by
      intro u v huv
      have hsub : ∀ z ∈ (hTtree.uniquePath u.val v.val).support, z ∈ H₀ := fun z hz ↦ by
        have hzu := uniquePath_support_subset_of_induce_connected hTtree (hTclosed u.val)
          (G.self_mem_closedNeighborSet u.val) ((G.mem_closedNeighborSet u.val v.val).mpr
              (Or.inr huv))
          z hz
        have hzv := uniquePath_support_subset_of_induce_connected hTtree (hTclosed v.val)
          ((G.mem_closedNeighborSet v.val u.val).mpr (Or.inr huv.symm))
          (G.self_mem_closedNeighborSet v.val) z hz
        rcases (G.mem_closedNeighborSet u.val z).mp hzu with rfl | h_uz
        · exact u.property
        · rcases (G.mem_closedNeighborSet v.val z).mp hzv with rfl | h_vz
          · exact v.property
          · exact hH₀_closed u.property v.property huv h_uz h_vz
      exact reachable_induce_of_support_subset (hTtree.uniquePath u.val v.val) hsub
    have hwalkG : ∀ {u v : H₀}, (G.induce H₀).Walk u v → (T.induce H₀).Reachable u v := by
      intro u v w; induction w with
      | nil => exact Reachable.refl _
      | cons h _ ih => exact (hstep h).trans ih
    have : Nonempty H₀ := ⟨⟨x₀, hx₀₀⟩⟩
    exact ⟨fun u v ↦ let ⟨w⟩ := hGH₀_conn.preconnected u v; hwalkG w⟩
  obtain ⟨z_out, -, hz_out⟩ := Set.not_subset.mp fun h ↦ hH₀_ne (Set.eq_univ_of_univ_subset h)
  obtain ⟨a, haH₀, b, hbH₀, habT⟩ :=
    exists_crossing_edge_of_preconnected hTtree.connected.preconnected hx₀₀ hz_out
  let U : Set V := {a}ᶜ
  let R : Set U := {u : U | ∃ c : V, hTtree.IsChild a a c ∧ c ∈ H₀ ∧ u.val ∈ hTtree.sector a c}
  have mem_R_of_mem_H₀ : ∀ {y : V} (hyH₀ : y ∈ H₀) (hya : y ≠ a), (⟨y, hya⟩ : U) ∈ R := by
    intro y hyH₀ hya
    obtain ⟨c, ⟨hc_child, h_in_sec⟩, _⟩ := (hTtree.mem_sector_ne_iff_existsUnique_child).mp
      ⟨by rw [hTtree.sector_root]; trivial, hya⟩
    exact ⟨c, hc_child, uniquePath_support_subset_of_induce_connected hTtree hTH₀_conn haH₀ hyH₀ c
      ((hTtree.isAncestor_def a c y).mp ((hTtree.mem_sector_iff).mp h_in_sec)), h_in_sec⟩
  obtain ⟨h_other, hh_other_H₀, hh_other_ne⟩ : ∃ h ∈ H₀, h ≠ a := by
    by_cases hxa : x₀ = a
    · exact ⟨y₀, hy₀₀, fun hya ↦ (G.ne_of_adj hxy₀) (hxa.trans hya.symm)⟩
    · exact ⟨x₀, hx₀₀, hxa⟩
  have hba : b ≠ a := fun h ↦ hbH₀ (h ▸ haH₀)
  have hb_child : hTtree.IsChild a a b :=
    (hTtree.isChild_def a a b).mpr ⟨habT, hTtree.isAncestor_root a b⟩
  have hb_not_R : (⟨b, hba⟩ : U) ∉ R := by
    rintro ⟨c, hc_child, hcH₀, hb_sec⟩
    have hcb : c = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hTtree.disjoint_sector_of_isChild_ne hc_child hb_child hne)
        hb_sec (hTtree.self_mem_sector a b)
    exact hbH₀ (hcb ▸ hcH₀)
  have hU_pre : (G.induce U).Preconnected :=
    (isVertexConnected_iff.mp h2).2 (by simp : ({a} : Set V).encard < (2 : ℕ))
  obtain ⟨p, ⟨c_p, hc_p_child, hc_p_H₀, hp_sec⟩, q, hq_not_R, hpq_adj⟩ :=
    exists_crossing_edge_of_preconnected hU_pre (mem_R_of_mem_H₀ hh_other_H₀ hh_other_ne) hb_not_R
  obtain ⟨hcp_supp, ha_supp⟩ := mem_support_and_treeParent_of_sector hTtree
    (hTtree.uniquePath p.val q.val) hp_sec (fun hsec ↦ hq_not_R ⟨c_p, hc_p_child, hc_p_H₀, hsec⟩)
  rw [hTtree.isAncestor_treeParent_of_isChild hc_p_child] at ha_supp
  have hpq_G : G.Adj p.val q.val := hpq_adj
  have ha_Np := uniquePath_support_subset_of_induce_connected hTtree (hTclosed p.val)
    (G.self_mem_closedNeighborSet p.val) ((G.mem_closedNeighborSet p.val q.val).mpr (Or.inr hpq_G))
    a ha_supp
  have hcp_Np := uniquePath_support_subset_of_induce_connected hTtree (hTclosed p.val)
    (G.self_mem_closedNeighborSet p.val) ((G.mem_closedNeighborSet p.val q.val).mpr (Or.inr hpq_G))
    c_p hcp_supp
  have ha_Nq := uniquePath_support_subset_of_induce_connected hTtree (hTclosed q.val)
    ((G.mem_closedNeighborSet q.val p.val).mpr (Or.inr hpq_G.symm))
        (G.self_mem_closedNeighborSet q.val)
    a ha_supp
  have hap_G : G.Adj a p.val :=
    (adj_of_mem_closedNeighborSet_ne ha_Np (fun h : a = p.val ↦ p.property h.symm)).symm
  have haq_G : G.Adj a q.val :=
    (adj_of_mem_closedNeighborSet_ne ha_Nq (fun h : a = q.val ↦ q.property h.symm)).symm
  by_cases hpH₀ : p.val ∈ H₀
  · exact (fun hqH₀ : q.val ∈ H₀ ↦ hq_not_R (mem_R_of_mem_H₀ hqH₀ q.property))
      (hH₀_closed haH₀ hpH₀ hap_G haq_G hpq_G)
  · have hcp_p_G : G.Adj c_p p.val :=
      (adj_of_mem_closedNeighborSet_ne hcp_Np (fun h ↦ hpH₀ (h ▸ hc_p_H₀))).symm
    exact hpH₀ (hH₀_closed haH₀ hc_p_H₀ (hTle hc_p_child.adj) hap_G hcp_p_G)

/-- **Triangle-Closure Theorem for `2`-Connected Dually Chordal Graphs**: any subset `H ⊆ V`
containing at least one edge of `G` and closed under common neighbors of adjacent vertices equals
`Set.univ`. -/
theorem IsDuallyChordal.eq_univ_of_isVertexConnected_two_of_triangle_closed
    (hG : G.IsDuallyChordal) (h2 : G.IsVertexConnected 2)
    {H : Set V} (hxy : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y)
    (hclosed : ∀ ⦃u v w : V⦄, u ∈ H → v ∈ H → G.Adj u v → G.Adj u w → G.Adj v w → w ∈ H) :
    H = Set.univ := by
  by_contra hne
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :=
    hG.exists_adj_mem_notMem_of_isVertexConnected_two h2 hxy hne
  exact hw (hclosed hu hv huv huw hvw)

end TwoConnectedTriangle

section Separations

/-- The `4`-spoke wheel graph `wheelGraph 4` is not chordal (its rim embeds `cycleGraph 4`),
separating `IsDuallyChordal` from `IsChordal`. -/
theorem not_isChordal_wheelGraph_four : ¬ (wheelGraph 4).IsChordal :=
  fun h ↦ not_isChordal_cycleGraph_four ((Embedding.wheelGraphRim 4).isChordal h)

private lemma not_isMaxNeighbor_cycleGraph_four (u v : Fin 4) :
    ¬ (cycleGraph 4).IsMaxNeighbor Set.univ u v := by
  rw [isMaxNeighbor_univ_iff]; rintro ⟨_, hsub⟩
  have hadj_succ : ∀ x : Fin 4, (cycleGraph 4).Adj x (x + 1) := by decide
  have hu1 : u + 1 ∈ (cycleGraph 4).closedNeighborSet u :=
    (mem_closedNeighborSet _ u (u + 1)).mpr (Or.inr (hadj_succ u))
  have hu2 : u + 2 ∈ (cycleGraph 4).closedNeighborSet (u + 1) := by
    have heq : (u + 1) + 1 = u + 2 := by fin_cases u <;> decide
    exact (mem_closedNeighborSet _ _ _).mpr (Or.inr (heq ▸ hadj_succ (u + 1)))
  have hu3 : u + 3 ∈ (cycleGraph 4).closedNeighborSet u := by
    have heq : (u + 3) + 1 = u := by fin_cases u <;> decide
    have hadj := hadj_succ (u + 3); rw [heq] at hadj
    exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hadj.symm)
  have hcover : ∀ a b : Fin 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 := by decide
  have hv2 : v + 2 ∈ (cycleGraph 4).closedNeighborSet v := by
    rcases hcover u (v + 2) with h | h | h | h <;> rw [h]
    · exact hsub u ((cycleGraph 4).self_mem_closedNeighborSet u)
        ((cycleGraph 4).self_mem_closedNeighborSet u)
    · exact hsub u ((cycleGraph 4).self_mem_closedNeighborSet u) hu1
    · exact hsub (u + 1) hu1 hu2
    · exact hsub u ((cycleGraph 4).self_mem_closedNeighborSet u) hu3
  have hv_opp : ¬ (v + 2 ∈ (cycleGraph 4).closedNeighborSet v) := by
    rw [mem_closedNeighborSet]; fin_cases v <;> decide
  exact hv_opp hv2

/-- The `4`-cycle `cycleGraph 4` is not dually chordal; since `cycleGraph 4` embeds as an induced
subgraph into `wheelGraph 4` and is Berge perfect, dual chordality is neither hereditary under
induced subgraphs nor implied by perfection. -/
theorem not_isDuallyChordal_cycleGraph_four : ¬ (cycleGraph 4).IsDuallyChordal := by
  rintro ⟨n, σ, hσ⟩
  have hn : n = 4 := by simpa using Fintype.card_congr σ
  subst hn; obtain ⟨m, _, hmax⟩ := hσ 0; rw [image_Ici_zero] at hmax
  exact not_isMaxNeighbor_cycleGraph_four (σ 0) (σ m) hmax

/-- The `5`-spoke wheel graph `wheelGraph 5` is not Berge perfect (its rim embeds `cycleGraph 5`),
showing that dually chordal graphs need not be perfect. -/
theorem not_isPerfect_wheelGraph_five : ¬ (wheelGraph 5).IsPerfect :=
  fun h ↦ not_isPerfect_cycleGraph_five ((Embedding.wheelGraphRim 5).isPerfect h)

/-- The `4`-vertex path graph `pathGraph 4` is connected and dually chordal yet possesses no
universal vertex. -/
theorem isDuallyChordal_pathGraph_four_not_exists_isUniversal :
    (pathGraph 4).Connected ∧ (pathGraph 4).IsDuallyChordal ∧
      ¬ ∃ u : Fin 4, (pathGraph 4).IsUniversal u := by
  refine ⟨connected_pathGraph.mpr (by decide), isDuallyChordal_pathGraph 4, ?_⟩
  rintro ⟨u, hu⟩; fin_cases u
  · exact absurd (hu (w := 2) (by decide)) (by decide)
  · exact absurd (hu (w := 3) (by decide)) (by decide)
  · exact absurd (hu (w := 0) (by decide)) (by decide)
  · exact absurd (hu (w := 1) (by decide)) (by decide)

end Separations

end SimpleGraph

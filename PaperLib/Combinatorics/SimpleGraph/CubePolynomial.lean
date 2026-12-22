module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median

/-!
# Cube Polynomials and Hypercube Median Closures

This module develops induced hypercube counts, subcube classifications inside hypercubes, the
Brešar–Klavžar–Škrekovski cube polynomial of a finite simple graph, and Mulder's isometric
majority-closure criterion for median graphs:

1. **Induced hypercube subsets and counts**: `SimpleGraph.IsInducedHypercube`, finite subset
   enumeration `SimpleGraph.inducedCubeFinset` (without decidability assumptions on vertices or
   adjacency), natural cardinal counts `SimpleGraph.inducedCubeCount`, low-dimensional evaluations
   $c_0(G) = |V(G)|$ and $c_1(G) = |E(G)|$, cardinality vanishing bounds, bridges to Mathlib's
   induced subgraph containment `⊴` (`SimpleGraph.IsIndContained`), and isomorphism invariance.
2. **Classification of induced hypercubes in $Q_n$**: coordinate-flipping induction on Hamming
   weight showing that every induced copy of $Q_m$ inside $Q_n$ is the vertex set of an
   $m$-dimensional subcube (`Subcube (Fin n)`), whence $c_m(Q_n) = \binom{n}{m} 2^{n - m}$.
3. **Cube polynomial**: `SimpleGraph.cubePolynomial` $C_R(G, X) = \sum_{m=0}^{|V|} c_m(G) X^m$ over
   any semiring $R$, unconditional coefficient extraction for all $m \in \mathbb{N}$, semiring map
   functoriality, isomorphism invariance, and closed evaluations on edgeless graphs, $Q_n$
   ($C_R(Q_n, X) = (2 + X)^n$), and $K_3$ ($C_R(K_3, X) = 3 + 3X$).
4. **Median graph transport and Mulder's hypercube median closure theorem**: isomorphism invariance
   of `PaperLib.SimpleGraph.IsMedian` and `PaperLib.SimpleGraph.IsMedianGraph`, coordinatewise
   `Bool.median3` characterization of medians in `indexedHypercubeGraph` and `hypercubeGraph`,
   Mulder's theorem that any nonempty graph admitting a majority-closed isometric embedding into a
   finite hypercube is a median graph, and non-hypercube / hypothesis-sharpness witnesses on
   $P_3 \subset Q_2$, `Empty`, and $C_6 \subset Q_3$.

## Main declarations

* `SimpleGraph.IsInducedHypercube`, `SimpleGraph.inducedCubeFinset`,
  `SimpleGraph.inducedCubeCount`, `SimpleGraph.inducedCubeCount_zero`,
  `SimpleGraph.inducedCubeCount_one`, `SimpleGraph.inducedCubeCount_eq_zero_of_natCard_lt`,
  `SimpleGraph.isIndContained_hypercubeGraph_iff_exists_isInducedHypercube`,
  `SimpleGraph.isIndContained_hypercubeGraph_iff_inducedCubeCount_pos`,
  `SimpleGraph.Iso.inducedCubeCount_eq`.
* `SimpleGraph.exists_coord_inj_of_embedding_hypercubeGraph`,
  `SimpleGraph.isInducedHypercube_hypercubeGraph_iff`,
  `SimpleGraph.isInducedHypercube_hypercubeGraph_iff_exists_finset`,
  `SimpleGraph.inducedCubeCount_hypercubeGraph`.
* `SimpleGraph.cubePolynomial`, `SimpleGraph.coeff_cubePolynomial`,
  `SimpleGraph.map_cubePolynomial`, `SimpleGraph.Iso.cubePolynomial_eq`,
  `SimpleGraph.cubePolynomial_bot`, `SimpleGraph.cubePolynomial_hypercubeGraph`,
  `SimpleGraph.cubePolynomial_completeGraph_fin_three`.
* `SimpleGraph.Iso.isMedian_iff`, `SimpleGraph.Iso.isMedianGraph_iff`,
  `SimpleGraph.isMedian_indexedHypercubeGraph_iff`, `SimpleGraph.isMedian_hypercubeGraph_iff`,
  `SimpleGraph.isMedianGraph_indexedHypercubeGraph`, `SimpleGraph.isMedianGraph_hypercubeGraph`,
  `SimpleGraph.isMedianGraph_of_isometric_indexedHypercubeGraph`,
  `SimpleGraph.isMedianGraph_of_isometric_hypercubeGraph`,
  `SimpleGraph.Connected.isMedianGraph_of_dist_indexedHypercubeGraph`,
  `SimpleGraph.Connected.isMedianGraph_of_dist_hypercubeGraph`.

## References

* Vesna Iršič Chenoweth, Sandi Klavžar, Gregor Rus, Elif Tan, *Weighted Padovan graphs*,
  arXiv:2409.17318 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped SimpleGraph

namespace SimpleGraph

/-! ### 1. Induced Hypercube Subsets and Induced Cube Counts -/

section InducedCubes

/-- A subset `s : Set V` of vertices of `G` is an induced `m`-dimensional hypercube if the induced
subgraph `G.induce s` is isomorphic to `SimpleGraph.hypercubeGraph m`. -/
def IsInducedHypercube {V : Type*} (G : SimpleGraph V) (m : ℕ) (s : Set V) : Prop :=
  Nonempty (G.induce s ≃g hypercubeGraph m)

/-- Definitional expansion of `SimpleGraph.IsInducedHypercube`. -/
theorem isInducedHypercube_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (s : Set V) :
    G.IsInducedHypercube m s = Nonempty (G.induce s ≃g hypercubeGraph m) := rfl

/-- Logical characterization of `SimpleGraph.IsInducedHypercube`. -/
@[grind =]
theorem isInducedHypercube_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Set V} :
    G.IsInducedHypercube m s ↔ Nonempty (G.induce s ≃g hypercubeGraph m) := Iff.rfl

/-- Every induced `m`-hypercube subset is nonempty. -/
theorem IsInducedHypercube.nonempty {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Set V}
    (h : G.IsInducedHypercube m s) : s.Nonempty := by
  obtain ⟨e⟩ := h
  exact ⟨(e.symm (fun _ ↦ false)).val, (e.symm (fun _ ↦ false)).property⟩

/-- Every induced `m`-hypercube subset is finite. -/
theorem IsInducedHypercube.finite {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Set V}
    (h : G.IsInducedHypercube m s) : s.Finite := by
  obtain ⟨e⟩ := h
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.toEquiv.symm)

/-- Every induced `m`-hypercube subset has natural cardinality `2 ^ m`. -/
theorem IsInducedHypercube.ncard_eq {V : Type*} {G : SimpleGraph V} {m : ℕ} {s : Set V}
    (h : G.IsInducedHypercube m s) : s.ncard = 2 ^ m := by
  obtain ⟨e⟩ := h
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- A subset `s` induces a `0`-dimensional hypercube if and only if `s` is a singleton `{v}`. -/
theorem isInducedHypercube_zero_iff {V : Type*} {G : SimpleGraph V} {s : Set V} :
    G.IsInducedHypercube 0 s ↔ ∃ v : V, s = {v} := by
  constructor
  · rintro ⟨e⟩
    let z₀ : Fin 0 → Bool := Fin.elim0
    refine ⟨(e.symm z₀).val, Set.ext fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩⟩
    · have hsub : e ⟨u, hu⟩ = z₀ := Subsingleton.elim _ _
      exact Set.mem_singleton_iff.mpr
        (congrArg Subtype.val (e.toEquiv.symm_apply_eq.mpr hsub.symm).symm)
    · exact Set.mem_singleton_iff.mp hu ▸ (e.symm z₀).property
  · rintro ⟨v, rfl⟩
    refine ⟨{
      toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨v, Set.mem_singleton v⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hu).symm
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, induce_adj, hypercubeGraph_adj, IsEmpty.exists_iff, false_iff]
        rw [Set.mem_singleton_iff.mp a.property, Set.mem_singleton_iff.mp b.property]
        exact G.loopless.irrefl v }⟩

/-- A subset `s` induces a `1`-dimensional hypercube if and only if `s = {u, v}` for an adjacent
pair `G.Adj u v`. -/
theorem isInducedHypercube_one_iff {V : Type*} {G : SimpleGraph V} {s : Set V} :
    G.IsInducedHypercube 1 s ↔ ∃ u v : V, G.Adj u v ∧ s = {u, v} := by
  constructor
  · rintro ⟨e⟩
    let f₀ : Fin 1 → Bool := fun _ ↦ false
    let f₁ : Fin 1 → Bool := fun _ ↦ true
    have hadj_f : (hypercubeGraph 1).Adj f₀ f₁ :=
      ⟨0, Bool.false_ne_true, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩
    let u := e.symm f₀
    let v := e.symm f₁
    refine ⟨u.val, v.val, e.symm.map_rel_iff.mpr hadj_f, Set.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
    · cases hb : e ⟨w, hw⟩ 0
      · have heq : (⟨w, hw⟩ : s) = u :=
          e.toEquiv.eq_symm_apply.mpr (funext fun i ↦ Subsingleton.elim i 0 ▸ hb)
        exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val heq))
      · have heq : (⟨w, hw⟩ : s) = v :=
          e.toEquiv.eq_symm_apply.mpr (funext fun i ↦ Subsingleton.elim i 0 ▸ hb)
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (congrArg Subtype.val heq)))
    · rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact u.property
      · exact Set.mem_singleton_iff.mp hw' ▸ v.property
  · rintro ⟨u, v, huv, rfl⟩
    classical
    have hne : u ≠ v := huv.ne
    refine ⟨{
      toFun := fun x _ ↦ decide (x.val = v)
      invFun := fun f ↦
        if f 0 then ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
        else ⟨u, Set.mem_insert u {v}⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · simp [hne]
        · obtain rfl := Set.mem_singleton_iff.mp hx'; simp
      right_inv := fun f ↦ funext fun i ↦ by
        rw [Subsingleton.elim i 0]
        cases hf0 : f 0 <;> simp [hf0, hne]
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        simp only [Equiv.coe_fn_mk, induce_adj, hypercubeGraph_adj_iff_existsUnique]
        rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · exact ⟨fun ⟨_, h, _⟩ ↦ (h rfl).elim, fun h ↦ (G.loopless.irrefl _ h).elim⟩
        · obtain rfl := Set.mem_singleton_iff.mp hb'
          exact ⟨fun _ ↦ huv, fun _ ↦ ⟨0, by simp [hne], fun j _ ↦ Subsingleton.elim j 0⟩⟩
        · obtain rfl := Set.mem_singleton_iff.mp ha'
          exact ⟨fun _ ↦ huv.symm, fun _ ↦ ⟨0, by simp [hne], fun j _ ↦ Subsingleton.elim j 0⟩⟩
        · obtain rfl := Set.mem_singleton_iff.mp ha'
          obtain rfl := Set.mem_singleton_iff.mp hb'
          exact ⟨fun ⟨_, h, _⟩ ↦ (h rfl).elim, fun h ↦ (G.loopless.irrefl _ h).elim⟩ }⟩

private noncomputable def induceImageIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Set V) : G.induce s ≃g H.induce (e '' s) where
  toEquiv := Equiv.Set.image e s e.injective
  map_rel_iff' := e.map_rel_iff

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsInducedHypercube` along set images. -/
@[simp]
theorem Iso.isInducedHypercube_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} {s : Set V} :
    H.IsInducedHypercube m (e '' s) ↔ G.IsInducedHypercube m s :=
  ⟨fun ⟨f⟩ ↦ ⟨f.comp (induceImageIso e s)⟩, fun ⟨f⟩ ↦ ⟨f.comp (induceImageIso e s).symm⟩⟩

/-- Over a finite vertex type `V`, the `Finset` of all finite vertex subsets `s : Finset V` that
induce an `m`-dimensional hypercube in `G` (defined without decidability assumptions on `V` or
`G.Adj`). -/
noncomputable def inducedCubeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    Finset (Finset V) :=
  @Finset.filter (Finset V) (fun s ↦ G.IsInducedHypercube m (s : Set V))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `SimpleGraph.inducedCubeFinset`. -/
theorem inducedCubeFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    G.inducedCubeFinset m =
      @Finset.filter (Finset V) (fun s ↦ G.IsInducedHypercube m (s : Set V))
        (Classical.decPred _) Finset.univ := rfl

/-- A finite subset `s : Finset V` belongs to `G.inducedCubeFinset m` if and only if `(s : Set V)`
is an induced `m`-hypercube in `G`. -/
@[simp, grind =]
theorem mem_inducedCubeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {s : Finset V} :
    s ∈ G.inducedCubeFinset m ↔ G.IsInducedHypercube m (s : Set V) := by
  rw [inducedCubeFinset_def]
  exact (@Finset.mem_filter (Finset V) _ (Classical.decPred _) Finset.univ s).trans
    (and_iff_right (Finset.mem_univ s))

/-- The number $c_m(G)$ of induced `m`-dimensional hypercube subsets of `G`, defined as the natural
cardinality of `{s : Set V // G.IsInducedHypercube m s}`. -/
noncomputable def inducedCubeCount {V : Type*} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  Nat.card {s : Set V // G.IsInducedHypercube m s}

/-- Definitional expansion of `SimpleGraph.inducedCubeCount`. -/
theorem inducedCubeCount_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    G.inducedCubeCount m = Nat.card {s : Set V // G.IsInducedHypercube m s} := rfl

/-- Over `[Fintype V]`, the cardinality of `G.inducedCubeFinset m` coincides with
`G.inducedCubeCount m`. -/
@[simp]
theorem card_inducedCubeFinset_eq_inducedCubeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m : ℕ) : (G.inducedCubeFinset m).card = G.inducedCubeCount m := by
  classical
  let eqv : {s : Finset V // s ∈ G.inducedCubeFinset m} ≃
      {s : Set V // G.IsInducedHypercube m s} :=
    { toFun := fun s ↦ ⟨(s.val : Set V), mem_inducedCubeFinset_iff.mp s.property⟩
      invFun := fun s ↦ ⟨s.val.toFinset, mem_inducedCubeFinset_iff.mpr (by simpa using s.property)⟩
      left_inv := fun s ↦ Subtype.ext (by ext x; simp)
      right_inv := fun s ↦ Subtype.ext (Set.coe_toFinset s.val) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, inducedCubeCount_def]
  exact Nat.card_congr eqv

/-- The number of induced `0`-cubes in `G` equals the vertex count `Nat.card V`. -/
@[simp]
theorem inducedCubeCount_zero {V : Type*} (G : SimpleGraph V) :
    G.inducedCubeCount 0 = Nat.card V := by
  let eqv : {s : Set V // G.IsInducedHypercube 0 s} ≃ V :=
    { toFun := fun s ↦ (isInducedHypercube_zero_iff.mp s.property).choose
      invFun := fun v ↦ ⟨{v}, isInducedHypercube_zero_iff.mpr ⟨v, rfl⟩⟩
      left_inv := fun s ↦ Subtype.ext (isInducedHypercube_zero_iff.mp s.property).choose_spec.symm
      right_inv := fun v ↦ by
        have h : G.IsInducedHypercube 0 ({v} : Set V) := isInducedHypercube_zero_iff.mpr ⟨v, rfl⟩
        exact Set.singleton_eq_singleton_iff.mp
          (isInducedHypercube_zero_iff.mp h).choose_spec.symm }
  exact Nat.card_congr eqv

private lemma sym2_eq_of_pair_eq {V : Type*} {u v u' v' : V} (huv : u ≠ v)
    (hset : ({u, v} : Set V) = {u', v'}) : s(u, v) = s(u', v') := by
  have hu : u ∈ ({u', v'} : Set V) := hset ▸ Set.mem_insert u {v}
  have hv : v ∈ ({u', v'} : Set V) := hset ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  rcases Set.mem_insert_iff.mp hu with rfl | hu'
  · rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact (huv rfl).elim
    · rw [Set.mem_singleton_iff.mp hv']
  · obtain rfl := Set.mem_singleton_iff.mp hu'
    rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact Sym2.eq_swap
    · exact (huv (Set.mem_singleton_iff.mp hv').symm).elim

/-- The number of induced `1`-cubes in `G` equals the edge count `Nat.card G.edgeSet`. -/
@[simp]
theorem inducedCubeCount_one {V : Type*} (G : SimpleGraph V) :
    G.inducedCubeCount 1 = Nat.card G.edgeSet := by
  let toEdge : {s : Set V // G.IsInducedHypercube 1 s} → G.edgeSet := fun s ↦
    let h := isInducedHypercube_one_iff.mp s.property
    ⟨s(h.choose, h.choose_spec.choose), (G.mem_edgeSet).mpr h.choose_spec.choose_spec.1⟩
  let fromEdge : G.edgeSet → {s : Set V // G.IsInducedHypercube 1 s} := fun e ↦
    ⟨{x : V | x ∈ e.val}, by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.inductionOn with
      | mk u v =>
        exact isInducedHypercube_one_iff.mpr ⟨u, v, (G.mem_edgeSet).mp he, by ext x; simp⟩⟩
  have hleft : Function.LeftInverse fromEdge toEdge := fun s ↦ Subtype.ext <| by
    refine Eq.trans ?_ (isInducedHypercube_one_iff.mp s.property).choose_spec.choose_spec.2.symm
    ext x; simp [fromEdge, toEdge]
  have hright : Function.RightInverse fromEdge toEdge := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    induction e using Sym2.inductionOn with
    | mk u v =>
      have hspec :=
        (isInducedHypercube_one_iff.mp (fromEdge ⟨s(u, v), he⟩).property).choose_spec.choose_spec
      have hset : ({u, v} : Set V) =
          {(isInducedHypercube_one_iff.mp (fromEdge ⟨s(u, v), he⟩).property).choose,
           (isInducedHypercube_one_iff.mp
             (fromEdge ⟨s(u, v), he⟩).property).choose_spec.choose} := by
        ext x; simpa [fromEdge] using Set.ext_iff.mp hspec.2 x
      exact (sym2_eq_of_pair_eq ((G.mem_edgeSet).mp he).ne hset).symm
  exact Nat.card_congr ⟨toEdge, fromEdge, hleft, hright⟩

/-- Over `[Fintype V]` and `[DecidableRel G.Adj]`, `G.inducedCubeCount 1` equals `#G.edgeFinset`. -/
theorem inducedCubeCount_one_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.inducedCubeCount 1 = #G.edgeFinset := by
  rw [inducedCubeCount_one, Nat.card_eq_fintype_card, card_edgeSet]

/-- On a finite vertex type `V`, if `Nat.card V < 2 ^ m`, then `G.inducedCubeCount m = 0`. -/
theorem inducedCubeCount_eq_zero_of_natCard_lt {V : Type*} [Finite V] (G : SimpleGraph V) {m : ℕ}
    (h : Nat.card V < 2 ^ m) : G.inducedCubeCount m = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨s, hs⟩ ↦ ?_⟩)
  have hle := Set.ncard_le_ncard (Set.subset_univ s) Set.finite_univ
  rw [hs.ncard_eq, Set.ncard_univ] at hle
  omega

/-- `hypercubeGraph m` is contained as an induced subgraph in `G` (`hypercubeGraph m ⊴ G`) if and
only if `G` possesses an induced `m`-hypercube subset. -/
theorem isIndContained_hypercubeGraph_iff_exists_isInducedHypercube {V : Type*}
    (G : SimpleGraph V) (m : ℕ) :
    (hypercubeGraph m ⊴ G) ↔ ∃ s : Set V, G.IsInducedHypercube m s := by
  rw [isIndContained_iff_exists_iso_induce]
  exact exists_congr fun s ↦ ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- Over `[Finite V]`, `hypercubeGraph m ⊴ G` holds if and only if `0 < G.inducedCubeCount m`. -/
theorem isIndContained_hypercubeGraph_iff_inducedCubeCount_pos {V : Type*} [Finite V]
    (G : SimpleGraph V) (m : ℕ) :
    (hypercubeGraph m ⊴ G) ↔ 0 < G.inducedCubeCount m := by
  rw [isIndContained_hypercubeGraph_iff_exists_isInducedHypercube, inducedCubeCount_def,
    Nat.card_pos_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨⟨⟨s, hs⟩⟩, inferInstance⟩, fun ⟨⟨s, hs⟩, _⟩ ↦ ⟨s, hs⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.inducedCubeCount` in every dimension `m`. -/
theorem Iso.inducedCubeCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) : G.inducedCubeCount m = H.inducedCubeCount m := by
  let eqv : {s : Set V // G.IsInducedHypercube m s} ≃ {t : Set W // H.IsInducedHypercube m t} :=
    { toFun := fun s ↦ ⟨e '' s.val, e.isInducedHypercube_image_iff.mpr s.property⟩
      invFun := fun t ↦ ⟨e.symm '' t.val, e.symm.isInducedHypercube_image_iff.mpr t.property⟩
      left_inv := fun s ↦ Subtype.ext (by dsimp only; rw [Set.image_image]; simp)
      right_inv := fun t ↦ Subtype.ext (by dsimp only; rw [Set.image_image]; simp) }
  exact Nat.card_congr eqv

/-- The edgeless graph `⊥ : SimpleGraph V` has no induced `(m + 1)`-cubes. -/
@[simp]
theorem not_isInducedHypercube_bot_succ {V : Type*} {m : ℕ} {s : Set V} :
    ¬ (⊥ : SimpleGraph V).IsInducedHypercube (m + 1) s := fun ⟨e⟩ ↦
  e.symm.map_rel_iff.mpr (adj_hypercubeGraph_update (fun _ ↦ false) 0 Bool.false_ne_true.symm)

/-- On the edgeless graph `⊥ : SimpleGraph V`, `inducedCubeCount 0` equals `Nat.card V`. -/
theorem inducedCubeCount_bot_zero (V : Type*) :
    (⊥ : SimpleGraph V).inducedCubeCount 0 = Nat.card V := inducedCubeCount_zero ⊥

/-- On the edgeless graph `⊥ : SimpleGraph V`, `inducedCubeCount (m + 1)` vanishes for every
`m : ℕ`. -/
@[simp]
theorem inducedCubeCount_bot_succ (V : Type*) (m : ℕ) :
    (⊥ : SimpleGraph V).inducedCubeCount (m + 1) = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hs⟩ ↦ not_isInducedHypercube_bot_succ hs⟩)

end InducedCubes

/-! ### 2. Classification and Enumeration of Induced Cubes in the Hypercube -/

section HypercubeSubcubes

/-- In `SimpleGraph.hypercubeGraph n`, if `p ≠ q` are distinct coordinates, the only common
neighbors of `Function.update a q (!a q)` and `Function.update a p (!a p)` are `a` and the double
coordinate flip `Function.update (Function.update a q (!a q)) p (!a p)`. -/
theorem eq_or_eq_of_adj_update_not_hypercubeGraph {n : ℕ} (a : Fin n → Bool) {p q : Fin n}
    (hpq : p ≠ q) {v : Fin n → Bool}
    (h₁ : (hypercubeGraph n).Adj (Function.update a q (!a q)) v)
    (h₂ : (hypercubeGraph n).Adj (Function.update a p (!a p)) v) :
    v = a ∨ v = Function.update (Function.update a q (!a q)) p (!a p) := by
  obtain ⟨r, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h₁
  obtain ⟨s, hs⟩ := hypercubeGraph_adj_iff_exists_update_not.mp h₂
  by_cases hrq : r = q
  · subst hrq
    exact Or.inl (funext fun k ↦ by by_cases hkq : k = r <;> simp [hkq])
  · refine Or.inr ?_
    have hrp : r = p := by
      by_contra hne_rp
      have hsq : s = q := by
        by_contra hne_sq
        have hq := congrFun hs q
        rw [Function.update_of_ne (Ne.symm hrq), Function.update_self,
          Function.update_of_ne (Ne.symm hne_sq), Function.update_of_ne hpq.symm] at hq
        exact Bool.not_ne_self (a q) hq
      subst hsq
      have hp := congrFun hs p
      rw [Function.update_of_ne (Ne.symm hne_rp), Function.update_of_ne hpq,
        Function.update_of_ne hpq, Function.update_self] at hp
      exact Bool.not_ne_self (a p) hp.symm
    subst hrp
    simp [Function.update_of_ne hpq]

private def coordFlipMap {m n : ℕ} (b₀ : Fin n → Bool) (f : Fin m → Fin n)
    (x : Fin m → Bool) (k : Fin n) : Bool :=
  if ∃ i : Fin m, f i = k ∧ x i = true then !b₀ k else b₀ k

private lemma coordFlipMap_zero {m n : ℕ} (b₀ : Fin n → Bool) (f : Fin m → Fin n) :
    coordFlipMap b₀ f (fun _ ↦ false) = b₀ := by ext k; simp [coordFlipMap]

private lemma coordFlipMap_update_not {m n : ℕ} (b₀ : Fin n → Bool) {f : Fin m → Fin n}
    (hf : Function.Injective f) (x : Fin m → Bool) (i : Fin m) :
    coordFlipMap b₀ f (Function.update x i (!x i)) =
      Function.update (coordFlipMap b₀ f x) (f i) (!(coordFlipMap b₀ f x (f i))) := by
  ext k
  by_cases hkf : k = f i
  · subst hkf
    simp only [coordFlipMap, Function.update_self, hf.eq_iff, exists_eq_left]
    cases x i <;> simp
  · simp only [Function.update_of_ne hkf, coordFlipMap]
    have hiff : (∃ j : Fin m, f j = k ∧ Function.update x i (!x i) j = true) ↔
        (∃ j : Fin m, f j = k ∧ x j = true) :=
      exists_congr fun j ↦ and_congr_right fun hfj ↦ by
        rw [Function.update_of_ne (fun h : j = i ↦ hkf (h ▸ hfj.symm))]
    by_cases hex : ∃ j : Fin m, f j = k ∧ x j = true
    · rw [ite_eq_left (hiff.mpr hex), ite_eq_left hex]
    · rw [ite_eq_right (mt hiff.mp hex), ite_eq_right hex]

private lemma card_filter_update_false_add_one {m : ℕ} {x : Fin m → Bool} {i : Fin m}
    (hxi : x i = true) :
    #(Finset.univ.filter fun r : Fin m ↦ Function.update x i false r = true) + 1 =
      #(Finset.univ.filter fun r : Fin m ↦ x r = true) := by
  have herase : (Finset.univ.filter fun r : Fin m ↦ Function.update x i false r = true) =
      (Finset.univ.filter fun r : Fin m ↦ x r = true).erase i := by
    ext r; by_cases hri : r = i <;> simp [hri]
  rw [herase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)

/-- Every induced graph embedding `φ : hypercubeGraph m ↪g hypercubeGraph n` determines an
injective coordinate map `f : Fin m → Fin n` such that `φ x` negates `φ (fun _ ↦ false)` precisely
at the coordinates `f i` with `x i = true`. -/
theorem exists_coord_inj_of_embedding_hypercubeGraph {m n : ℕ}
    (φ : hypercubeGraph m ↪g hypercubeGraph n) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ (x : Fin m → Bool) (k : Fin n),
        φ x k =
          if ∃ i : Fin m, f i = k ∧ x i = true then !φ (fun _ ↦ false) k
          else φ (fun _ ↦ false) k := by
  let z₀ : Fin m → Bool := fun _ ↦ false
  let b₀ : Fin n → Bool := φ z₀
  have hunit : ∀ i : Fin m, ∃ k : Fin n,
      φ (Function.update z₀ i true) = Function.update b₀ k (!b₀ k) := fun i ↦
    hypercubeGraph_adj_iff_exists_update_not.mp
      (φ.map_rel_iff.mpr (adj_hypercubeGraph_update z₀ i Bool.false_ne_true.symm))
  let f : Fin m → Fin n := fun i ↦ (hunit i).choose
  have hf_spec : ∀ i : Fin m,
      φ (Function.update z₀ i true) = Function.update b₀ (f i) (!b₀ (f i)) :=
    fun i ↦ (hunit i).choose_spec
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have heq := φ.injective ((hf_spec i).trans (hij ▸ (hf_spec j).symm))
    by_contra hne
    have hi := congrFun heq i
    simp [z₀, Function.update_self, Function.update_of_ne hne] at hi
  have hmain : ∀ w : ℕ, ∀ x : Fin m → Bool,
      #(Finset.univ.filter fun i : Fin m ↦ x i = true) = w → φ x = coordFlipMap b₀ f x := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro x hwx
      rcases w with _ | _ | w
      · have hx : x = z₀ := funext fun i ↦ by
          cases hxi : x i
          · rfl
          · have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
            rw [Finset.card_eq_zero.mp hwx] at hmem
            exact (Finset.notMem_empty i hmem).elim
        rw [hx, coordFlipMap_zero]
      · obtain ⟨i, hi_set⟩ := Finset.card_eq_one.mp hwx
        have hx : x = Function.update z₀ i true := funext fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hj_mem : j ∈ Finset.univ.filter (fun r : Fin m ↦ x r = true) :=
              hi_set ▸ Finset.mem_singleton_self j
            simpa using (Finset.mem_filter.mp hj_mem).2
          · cases hxj : x j
            · simp [z₀, hji]
            · have hmem : j ∈ ({i} : Finset (Fin m)) :=
                hi_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
              exact (hji (Finset.mem_singleton.mp hmem)).elim
        have hupd : Function.update z₀ i true = Function.update z₀ i (!z₀ i) := rfl
        rw [hx, hf_spec i, hupd, coordFlipMap_update_not b₀ hf_inj z₀ i, coordFlipMap_zero]
      · have hgt1 : 1 < #(Finset.univ.filter fun r : Fin m ↦ x r = true) := by omega
        obtain ⟨i, hi_mem, j, hj_mem, hij⟩ := Finset.one_lt_card.mp hgt1
        have hxi : x i = true := (Finset.mem_filter.mp hi_mem).2
        have hxj : x j = true := (Finset.mem_filter.mp hj_mem).2
        let y₁ := Function.update x i false
        let y₂ := Function.update x j false
        let z := Function.update y₁ j false
        have hy₁_card : #(Finset.univ.filter fun r : Fin m ↦ y₁ r = true) = w + 1 := by
          have hc := card_filter_update_false_add_one hxi; dsimp only [y₁]; omega
        have hy₂_card : #(Finset.univ.filter fun r : Fin m ↦ y₂ r = true) = w + 1 := by
          have hc := card_filter_update_false_add_one hxj; dsimp only [y₂]; omega
        have hy₁j : y₁ j = true := by simp [y₁, hij.symm, hxj]
        have hz_card : #(Finset.univ.filter fun r : Fin m ↦ z r = true) = w := by
          have hc := card_filter_update_false_add_one hy₁j; dsimp only [z]; omega
        have hφ_y₁ : φ y₁ = coordFlipMap b₀ f y₁ := ih (w + 1) (by omega) y₁ hy₁_card
        have hφ_y₂ : φ y₂ = coordFlipMap b₀ f y₂ := ih (w + 1) (by omega) y₂ hy₂_card
        have hφ_z : φ z = coordFlipMap b₀ f z := ih w (by omega) z hz_card
        have hy₁_from_z : y₁ = Function.update z j (!z j) := by
          ext r; by_cases hrj : r = j <;> simp [z, y₁, hrj, hij.symm, hxj]
        have hy₂_from_z : y₂ = Function.update z i (!z i) := by
          ext r; by_cases hri : r = i
          · subst hri; simp [z, y₁, y₂, hij, hxi]
          · by_cases hrj : r = j
            · subst hrj; simp [z, y₂, hij.symm]
            · simp [z, y₁, y₂, hri, hrj]
        have hx_from_y₁ : x = Function.update y₁ i (!y₁ i) := by
          ext r; by_cases hri : r = i <;> simp [y₁, hri, hxi]
        have hx_from_y₂ : x = Function.update y₂ j (!y₂ j) := by
          ext r; by_cases hrj : r = j <;> simp [y₂, hrj, hxj]
        have hadj₁ : (hypercubeGraph n).Adj (φ y₁) (φ x) :=
          φ.map_rel_iff.mpr (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, hx_from_y₁⟩)
        have hadj₂ : (hypercubeGraph n).Adj (φ y₂) (φ x) :=
          φ.map_rel_iff.mpr (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, hx_from_y₂⟩)
        have hpsi_y₁ : coordFlipMap b₀ f y₁ =
            Function.update (coordFlipMap b₀ f z) (f j) (!(coordFlipMap b₀ f z (f j))) := by
          rw [hy₁_from_z, coordFlipMap_update_not b₀ hf_inj z j]
        have hpsi_y₂ : coordFlipMap b₀ f y₂ =
            Function.update (coordFlipMap b₀ f z) (f i) (!(coordFlipMap b₀ f z (f i))) := by
          rw [hy₂_from_z, coordFlipMap_update_not b₀ hf_inj z i]
        rw [hφ_y₁, hpsi_y₁] at hadj₁
        rw [hφ_y₂, hpsi_y₂] at hadj₂
        rcases eq_or_eq_of_adj_update_not_hypercubeGraph (coordFlipMap b₀ f z)
            (hf_inj.ne hij) hadj₁ hadj₂ with heq_z | heq_upd
        · have hxi' := congrFun (φ.injective (heq_z.trans hφ_z.symm)) i
          simp [z, y₁, hij, hxi] at hxi'
        · rw [heq_upd, ← hpsi_y₁]
          have hfi_eq : coordFlipMap b₀ f y₁ (f i) = coordFlipMap b₀ f z (f i) := by
            rw [hpsi_y₁, Function.update_of_ne (hf_inj.ne hij)]
          rw [← hfi_eq, ← coordFlipMap_update_not b₀ hf_inj y₁ i, ← hx_from_y₁]
  exact ⟨f, hf_inj, fun x k ↦ congrFun (hmain _ x rfl) k⟩

private noncomputable def subcubeVertsIsoHypercubeGraph {n m : ℕ} (c : Subcube (Fin n))
    (hdim : c.dim = m) : (hypercubeGraph n).induce c.verts ≃g hypercubeGraph m := by
  classical
  let hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hcard : Fintype.card hc.freeFinset = Fintype.card (Fin m) := by
    rw [Fintype.card_coe, hc.card_freeFinset, hdim, Fintype.card_fin]
  let σ : hc.freeFinset ≃ Fin m := Fintype.equivOfCardEq hcard
  let toFun : c.verts → (Fin m → Bool) := fun y i ↦ y.val (σ.symm i).val
  let invFun : (Fin m → Bool) → c.verts := fun x ↦
    ⟨fun k ↦ if hk : k ∈ hc.freeFinset then x (σ ⟨k, hk⟩) else c.lowerVertex k, fun k b hck ↦ by
      have hnk : k ∉ hc.freeFinset := by simp [Subcube.mem_freeFinset_iff, hck]
      simp [hnk, hck]⟩
  have hmem_free : ∀ {y₁ y₂ : c.verts} {k : Fin n}, y₁.val k ≠ y₂.val k → k ∈ hc.freeFinset :=
    fun {y₁ y₂ k} hk ↦ by
      by_contra hnk
      cases hck : c k with
      | none => exact hnk ((Subcube.mem_freeFinset_iff hc).mpr hck)
      | some b => exact hk ((y₁.property k b hck).trans (y₂.property k b hck).symm)
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only [toFun, invFun]
        split_ifs with hk
        · simp
        · cases hck : c k with
          | none => exact (hk ((Subcube.mem_freeFinset_iff hc).mpr hck)).elim
          | some b => rw [Subcube.lowerVertex_apply, hck, Option.getD_some, y.property k b hck]
      right_inv := fun x ↦ funext fun i ↦ by dsimp only [toFun, invFun]; simp [(σ.symm i).property]
      map_rel_iff' := fun {y₁ y₂} ↦ by
        simp only [Equiv.coe_fn_mk, induce_adj, hypercubeGraph_adj_iff_existsUnique]
        constructor
        · rintro ⟨i, hne, huniq⟩
          refine ⟨(σ.symm i).val, hne, fun k hk ↦ ?_⟩
          have hσ := huniq (σ ⟨k, hmem_free hk⟩) (by simpa [toFun] using hk)
          have hsub : (⟨k, hmem_free hk⟩ : hc.freeFinset) = σ.symm i := by
            rw [← hσ, σ.symm_apply_apply]
          exact congrArg Subtype.val hsub
        · rintro ⟨k, hne, huniq⟩
          refine ⟨σ ⟨k, hmem_free hne⟩, by simpa [toFun] using hne, fun j hj ↦ ?_⟩
          have hsub : σ.symm j = ⟨k, hmem_free hne⟩ := Subtype.ext (huniq (σ.symm j).val hj)
          rw [← hsub, σ.apply_symm_apply] }

/-- A subset `s : Set (Fin n → Bool)` is an induced `m`-hypercube in `hypercubeGraph n` if and only
if `s` is the vertex set `c.verts` of an `m`-dimensional subcube `c : Subcube (Fin n)`. -/
theorem isInducedHypercube_hypercubeGraph_iff {n m : ℕ} {s : Set (Fin n → Bool)} :
    (hypercubeGraph n).IsInducedHypercube m s ↔
      ∃ c : Subcube (Fin n), c.dim = m ∧ c.verts = s := by
  constructor
  · rintro ⟨e⟩
    let φ : hypercubeGraph m ↪g hypercubeGraph n := (Embedding.induce s).comp e.symm.toEmbedding
    obtain ⟨f, hf_inj, hφ⟩ := exists_coord_inj_of_embedding_hypercubeGraph φ
    let b₀ : Fin n → Bool := φ (fun _ ↦ false)
    let F : Finset (Fin n) := Finset.univ.image f
    have hdim : (Subcube.ofVertexFinset b₀ F).dim = m := by
      rw [Subcube.dim_ofVertexFinset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
        Fintype.card_fin]
    refine ⟨Subcube.ofVertexFinset b₀ F, hdim, Set.ext fun y ↦ ?_⟩
    rw [Subcube.mem_verts_ofVertexFinset_iff]
    have hrange : Set.range φ = s := Set.ext fun z ↦
      ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e.symm x).property,
       fun hz ↦ ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩⟩
    rw [← hrange, Set.mem_range]
    constructor
    · intro hy
      refine ⟨fun i ↦ decide (y (f i) ≠ b₀ (f i)), funext fun k ↦ ?_⟩
      rw [hφ]
      by_cases hkF : k ∈ F
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hkF
        simp only [hf_inj.eq_iff, exists_eq_left, decide_eq_true_eq]
        change (if y (f i) ≠ b₀ (f i) then !b₀ (f i) else b₀ (f i)) = y (f i)
        cases y (f i) <;> cases b₀ (f i) <;> simp
      · have hno : ¬ ∃ i : Fin m, f i = k ∧ decide (y (f i) ≠ b₀ (f i)) = true :=
          fun ⟨i, hk, _⟩ ↦ hkF (hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
        rw [ite_eq_right hno, hy k hkF]
    · rintro ⟨x, rfl⟩ k hkF
      rw [hφ]
      exact ite_eq_right fun ⟨i, hk, _⟩ ↦ hkF (hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
  · rintro ⟨c, hdim, rfl⟩
    exact ⟨subcubeVertsIsoHypercubeGraph c hdim⟩

/-- Coordinate-finset form of the subcube classification: `s` is an induced `m`-cube in
`hypercubeGraph n` if and only if `s` consists of all tuples agreeing with a base tuple `x₀`
outside an `m`-element set `F : Finset (Fin n)` of free coordinates. -/
theorem isInducedHypercube_hypercubeGraph_iff_exists_finset {n m : ℕ} {s : Set (Fin n → Bool)} :
    (hypercubeGraph n).IsInducedHypercube m s ↔
      ∃ (F : Finset (Fin n)) (x₀ : Fin n → Bool),
        #F = m ∧ s = {y : Fin n → Bool | ∀ k ∉ F, y k = x₀ k} := by
  rw [isInducedHypercube_hypercubeGraph_iff]
  constructor
  · rintro ⟨c, hdim, rfl⟩
    let hc : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    refine ⟨hc.freeFinset, c.lowerVertex, hc.card_freeFinset.trans hdim, ?_⟩
    conv_lhs => rw [← Subcube.ofVertexFinset_lowerVertex_freeFinset hc]
    exact Set.ext fun _ ↦ Subcube.mem_verts_ofVertexFinset_iff
  · rintro ⟨F, x₀, hcard, rfl⟩
    exact ⟨Subcube.ofVertexFinset x₀ F, (Subcube.dim_ofVertexFinset x₀ F).trans hcard,
      Set.ext fun _ ↦ Subcube.mem_verts_ofVertexFinset_iff⟩

/-- Exact induced `m`-cube count in the `n`-dimensional hypercube:
$c_m(Q_n) = \binom{n}{m} 2^{n - m}$. -/
@[simp]
theorem inducedCubeCount_hypercubeGraph (n m : ℕ) :
    (hypercubeGraph n).inducedCubeCount m = n.choose m * 2 ^ (n - m) := by
  classical
  have hbij : Function.Bijective
      (fun c : {c : Subcube (Fin n) // c.dim = m} ↦
        (⟨c.val.verts, isInducedHypercube_hypercubeGraph_iff.mpr ⟨c.val, c.property, rfl⟩⟩ :
          {s : Set (Fin n → Bool) // (hypercubeGraph n).IsInducedHypercube m s})) :=
    ⟨fun _ _ h ↦ Subtype.ext (Subcube.verts_injective (congrArg Subtype.val h)),
     fun ⟨_, hs⟩ ↦ let ⟨c, hd, hv⟩ := isInducedHypercube_hypercubeGraph_iff.mp hs
       ⟨⟨c, hd⟩, Subtype.ext hv⟩⟩
  rw [inducedCubeCount_def, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Subcube.card_filter_dim_eq, Fintype.card_fin]

end HypercubeSubcubes

/-! ### 3. The Cube Polynomial of a Finite Simple Graph -/

section CubePolynomial

/-- The **cube polynomial** $C_R(G, X) = \sum_{m = 0}^{|V|} c_m(G) X^m \in R[X]$ of a simple
graph `G` with coefficients in a semiring `R`. -/
noncomputable def cubePolynomial (R : Type*) [Semiring R] {V : Type*}
    (G : SimpleGraph V) : Polynomial R :=
  ∑ m ∈ Finset.range (Nat.card V + 1), Polynomial.C (G.inducedCubeCount m : R) * Polynomial.X ^ m

/-- Definitional expansion of `SimpleGraph.cubePolynomial`. -/
theorem cubePolynomial_def (R : Type*) [Semiring R] {V : Type*} (G : SimpleGraph V) :
    G.cubePolynomial R =
      ∑ m ∈ Finset.range (Nat.card V + 1),
        Polynomial.C (G.inducedCubeCount m : R) * Polynomial.X ^ m := rfl

/-- Unconditional coefficient extraction: for every `m : ℕ`, the degree-`m` coefficient of
`G.cubePolynomial R` equals `(G.inducedCubeCount m : R)`. -/
@[simp, grind =]
theorem coeff_cubePolynomial (R : Type*) [Semiring R] {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) : (G.cubePolynomial R).coeff m = (G.inducedCubeCount m : R) := by
  rw [cubePolynomial_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < Nat.card V + 1
  · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hm)]
  · rw [Finset.sum_ite_eq, ite_eq_right (Finset.mem_range.not.mpr hm)]
    rw [G.inducedCubeCount_eq_zero_of_natCard_lt (lt_of_le_of_lt (by omega) m.lt_two_pow_self),
      Nat.cast_zero]

/-- The constant coefficient of `G.cubePolynomial R` equals `(Nat.card V : R)`. -/
theorem coeff_zero_cubePolynomial (R : Type*) [Semiring R] {V : Type*} [Finite V]
    (G : SimpleGraph V) : (G.cubePolynomial R).coeff 0 = (Nat.card V : R) := by simp

/-- The linear coefficient of `G.cubePolynomial R` equals `(Nat.card G.edgeSet : R)`. -/
theorem coeff_one_cubePolynomial (R : Type*) [Semiring R] {V : Type*} [Finite V]
    (G : SimpleGraph V) : (G.cubePolynomial R).coeff 1 = (Nat.card G.edgeSet : R) := by simp

/-- Evaluating `G.cubePolynomial R` at `0` recovers `(Nat.card V : R)`. -/
@[simp]
theorem eval_zero_cubePolynomial (R : Type*) [Semiring R] {V : Type*} [Finite V]
    (G : SimpleGraph V) : (G.cubePolynomial R).eval 0 = (Nat.card V : R) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_cubePolynomial]

/-- Any semiring homomorphism `f : R →+* S` maps `G.cubePolynomial R` to `G.cubePolynomial S`. -/
@[simp]
theorem map_cubePolynomial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.cubePolynomial R).map f = G.cubePolynomial S := by ext m; simp

/-- The natural degree of `G.cubePolynomial R` is at most `Nat.card V`. -/
theorem natDegree_cubePolynomial_le (R : Type*) [Semiring R] {V : Type*} [Finite V]
    (G : SimpleGraph V) : (G.cubePolynomial R).natDegree ≤ Nat.card V :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [coeff_cubePolynomial,
      G.inducedCubeCount_eq_zero_of_natCard_lt (lt_trans hm m.lt_two_pow_self), Nat.cast_zero]

/-- Graph isomorphisms preserve `SimpleGraph.cubePolynomial`. -/
theorem Iso.cubePolynomial_eq (R : Type*) [Semiring R] {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cubePolynomial R = H.cubePolynomial R := by ext m; simp [e.inducedCubeCount_eq m]

/-- The cube polynomial of the edgeless graph `⊥ : SimpleGraph V` is the constant polynomial
`Polynomial.C (Nat.card V : R)`. -/
@[simp]
theorem cubePolynomial_bot (R : Type*) [Semiring R] (V : Type*) [Finite V] :
    (⊥ : SimpleGraph V).cubePolynomial R = Polynomial.C (Nat.card V : R) := by
  ext m; rcases m with _ | m <;> simp

/-- Over any commutative semiring `R`, the cube polynomial of the `n`-dimensional hypercube is
$(2 + X)^n$. -/
@[simp]
theorem cubePolynomial_hypercubeGraph (R : Type*) [CommSemiring R] (n : ℕ) :
    (hypercubeGraph n).cubePolynomial R = (Polynomial.C 2 + Polynomial.X) ^ n := by
  ext m
  rw [coeff_cubePolynomial, inducedCubeCount_hypercubeGraph, add_comm (Polynomial.C (2 : R)),
    add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      (Polynomial.X ^ k * Polynomial.C (2 : R) ^ (n - k) * (n.choose k : Polynomial R)).coeff m =
        if m = k then ((n.choose k * 2 ^ (n - k) : ℕ) : R) else 0 := fun k ↦ by
    have hrew : Polynomial.X ^ k * Polynomial.C (2 : R) ^ (n - k) * (n.choose k : Polynomial R) =
        Polynomial.C ((n.choose k * 2 ^ (n - k) : ℕ) : R) * Polynomial.X ^ k := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_mul,
        mul_comm (Polynomial.X ^ k), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_comm ((2 : R) ^ (n - k))]
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hm : m < n + 1
  · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hm)]
  · rw [Finset.sum_ite_eq, ite_eq_right (Finset.mem_range.not.mpr hm),
      Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]

/-- On the triangle $K_3$, the cube polynomial over any semiring `R` is $3 + 3 X$. -/
theorem cubePolynomial_completeGraph_fin_three (R : Type*) [Semiring R] :
    (completeGraph (Fin 3)).cubePolynomial R =
      Polynomial.C 3 + Polynomial.C 3 * Polynomial.X := by
  ext m
  rcases m with _ | _ | m
  · simp
  · rw [coeff_cubePolynomial, inducedCubeCount_one_eq_card_edgeFinset]
    have hcard : #(completeGraph (Fin 3)).edgeFinset = 3 := by decide
    rw [hcard]; simp
  · have hlt : Nat.card (Fin 3) < 2 ^ (m + 2) := by
      rw [Nat.card_fin]
      exact lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [coeff_cubePolynomial, (completeGraph (Fin 3)).inducedCubeCount_eq_zero_of_natCard_lt hlt]
    simp

end CubePolynomial

/-! ### 4. Median Graph Transport and Mulder's Hypercube Median Closure Theorem -/

section MulderMedianClosure

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsMedian`. -/
@[simp]
theorem Iso.isMedian_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {u v w x : V} :
    PaperLib.SimpleGraph.IsMedian H (e u) (e v) (e w) (e x) ↔
      PaperLib.SimpleGraph.IsMedian G u v w x := by
  simp only [PaperLib.SimpleGraph.isMedian_iff, e.dist_eq]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsMedianGraph`. -/
theorem Iso.isMedianGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    PaperLib.SimpleGraph.IsMedianGraph G ↔ PaperLib.SimpleGraph.IsMedianGraph H := by
  rw [PaperLib.SimpleGraph.isMedianGraph_iff, PaperLib.SimpleGraph.isMedianGraph_iff,
    e.connected_iff]
  refine and_congr_right' ⟨fun h x y z ↦ ?_, fun h u v w ↦ ?_⟩
  · obtain ⟨m, hm, huniq⟩ := h (e.symm x) (e.symm y) (e.symm z)
    refine ⟨e m, by simpa using e.isMedian_iff.mpr hm, fun m' hm' ↦ ?_⟩
    exact (e.toEquiv.eq_symm_apply.mp (huniq (e.symm m') (e.symm.isMedian_iff.mpr hm')).symm).symm
  · obtain ⟨m, hm, huniq⟩ := h (e u) (e v) (e w)
    refine ⟨e.symm m, by simpa using e.symm.isMedian_iff.mpr hm, fun m' hm' ↦ ?_⟩
    exact (e.toEquiv.symm_apply_eq.mpr (huniq (e m') (e.isMedian_iff.mpr hm')).symm).symm

/-- Over a finite index type `ι`, extended shortest-path distance in `indexedHypercubeGraph ι`
equals `hammingDist`. -/
@[simp, grind =]
theorem edist_indexedHypercubeGraph {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (indexedHypercubeGraph ι).edist x y = hammingDist x y := by
  rw [indexedHypercubeGraph_eq_hammingGraph, edist_hammingGraph]

/-- Over a finite index type `ι`, shortest-path distance in `indexedHypercubeGraph ι` equals
`hammingDist`. -/
@[simp, grind =]
theorem dist_indexedHypercubeGraph {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (indexedHypercubeGraph ι).dist x y = hammingDist x y := by
  rw [indexedHypercubeGraph_eq_hammingGraph, dist_hammingGraph]

/-- Over any finite index type `ι`, `SimpleGraph.indexedHypercubeGraph ι` is connected. -/
theorem connected_indexedHypercubeGraph (ι : Type*) [Finite ι] :
    (indexedHypercubeGraph ι).Connected := by
  rw [indexedHypercubeGraph_eq_hammingGraph]; exact connected_hammingGraph

/-- Over `[Finite ι]`, a tuple `m` is a metric median of `(u, v, w)` in `indexedHypercubeGraph ι`
if and only if `m` equals `Bool.median3 (u i) (v i) (w i)` at every coordinate `i`. -/
@[simp]
theorem isMedian_indexedHypercubeGraph_iff {ι : Type*} [Finite ι] {u v w m : ι → Bool} :
    PaperLib.SimpleGraph.IsMedian (indexedHypercubeGraph ι) u v w m ↔
      ∀ i, m i = Bool.median3 (u i) (v i) (w i) := by
  let _ := Fintype.ofFinite ι
  rw [PaperLib.SimpleGraph.isMedian_iff, dist_indexedHypercubeGraph, dist_indexedHypercubeGraph,
    dist_indexedHypercubeGraph, dist_indexedHypercubeGraph, dist_indexedHypercubeGraph,
    dist_indexedHypercubeGraph, dist_indexedHypercubeGraph, dist_indexedHypercubeGraph,
    dist_indexedHypercubeGraph, ← Subcube.mem_hammingInterval_iff,
    ← Subcube.mem_hammingInterval_iff, ← Subcube.mem_hammingInterval_iff,
    Subcube.mem_hammingInterval_inter_iff_eq_median, funext_iff]
  simp only [Subcube.median_apply]

/-- A tuple `m` is a metric median of `(u, v, w)` in `hypercubeGraph n` if and only if
`m i = Bool.median3 (u i) (v i) (w i)` for all `i : Fin n`. -/
@[simp]
theorem isMedian_hypercubeGraph_iff {n : ℕ} {u v w m : Fin n → Bool} :
    PaperLib.SimpleGraph.IsMedian (hypercubeGraph n) u v w m ↔
      ∀ i, m i = Bool.median3 (u i) (v i) (w i) := by
  rw [hypercubeGraph_eq_indexedHypercubeGraph, isMedian_indexedHypercubeGraph_iff]

/-- For every finite index type `ι`, `SimpleGraph.indexedHypercubeGraph ι` is a median graph. -/
theorem isMedianGraph_indexedHypercubeGraph (ι : Type*) [Finite ι] :
    PaperLib.SimpleGraph.IsMedianGraph (indexedHypercubeGraph ι) := by
  rw [PaperLib.SimpleGraph.isMedianGraph_iff]
  refine ⟨connected_indexedHypercubeGraph ι, fun u v w ↦ ⟨Subcube.median u v w, ?_, ?_⟩⟩
  · dsimp only; rw [isMedian_indexedHypercubeGraph_iff]; exact Subcube.median_apply u v w
  · intro m hm; ext i; rw [isMedian_indexedHypercubeGraph_iff.mp hm i, Subcube.median_apply]

/-- Every `n`-dimensional hypercube graph `SimpleGraph.hypercubeGraph n` is a median graph. -/
theorem isMedianGraph_hypercubeGraph (n : ℕ) :
    PaperLib.SimpleGraph.IsMedianGraph (hypercubeGraph n) := by
  rw [hypercubeGraph_eq_indexedHypercubeGraph]; exact isMedianGraph_indexedHypercubeGraph (Fin n)

/-- **Mulder's Hypercube Median Closure Theorem** (`indexedHypercubeGraph` form): any nonempty
simple graph `G` admitting an extended-distance isometric map `φ : V → (ι → Bool)` into a finite
hypercube `indexedHypercubeGraph ι` whose image is closed under coordinatewise `Bool.median3` is a
median graph. -/
theorem isMedianGraph_of_isometric_indexedHypercubeGraph {V ι : Type*} [Nonempty V] [Finite ι]
    {G : SimpleGraph V} (φ : V → ι → Bool)
    (hiso : ∀ u v : V, G.edist u v = (indexedHypercubeGraph ι).edist (φ u) (φ v))
    (hmed : ∀ u v w : V, ∃ m : V, ∀ i, φ m i = Bool.median3 (φ u i) (φ v i) (φ w i)) :
    PaperLib.SimpleGraph.IsMedianGraph G := by
  let _ := Fintype.ofFinite ι
  have hpre : G.Preconnected := fun u v ↦ reachable_of_edist_ne_top <| by
    rw [hiso u v, edist_indexedHypercubeGraph]; exact ENat.natCast_ne_top _
  have hinj : Function.Injective φ := fun u v huv ↦
    edist_eq_zero_iff.mp (by rw [hiso u v, huv, edist_self])
  have hdist : ∀ u v : V, G.dist u v = (indexedHypercubeGraph ι).dist (φ u) (φ v) := fun u v ↦
    congrArg ENat.toNat (hiso u v)
  have hmed_iff : ∀ u v w m : V,
      PaperLib.SimpleGraph.IsMedian G u v w m ↔
        ∀ i, φ m i = Bool.median3 (φ u i) (φ v i) (φ w i) := fun u v w m ↦ by
    rw [PaperLib.SimpleGraph.isMedian_iff, hdist u v, hdist u m, hdist m v, hdist v w, hdist v m,
      hdist m w, hdist w u, hdist w m, hdist m u, ← PaperLib.SimpleGraph.isMedian_iff,
      isMedian_indexedHypercubeGraph_iff]
  rw [PaperLib.SimpleGraph.isMedianGraph_iff]
  refine ⟨⟨hpre⟩, fun u v w ↦ ?_⟩
  obtain ⟨m, hm⟩ := hmed u v w
  refine ⟨m, (hmed_iff u v w m).mpr hm, fun m' hm' ↦ hinj (funext fun i ↦ ?_)⟩
  rw [(hmed_iff u v w m').mp hm' i, hm i]

/-- Variant of `SimpleGraph.isMedianGraph_of_isometric_indexedHypercubeGraph` phrased with
`Subcube.IsMedianClosed (Set.range φ)`. -/
theorem isMedianGraph_of_isometric_indexedHypercubeGraph_of_isMedianClosed {V ι : Type*}
    [Nonempty V] [Finite ι] {G : SimpleGraph V} (φ : V → ι → Bool)
    (hiso : ∀ u v : V, G.edist u v = (indexedHypercubeGraph ι).edist (φ u) (φ v))
    (hmed : Subcube.IsMedianClosed (Set.range φ)) :
    PaperLib.SimpleGraph.IsMedianGraph G := by
  refine isMedianGraph_of_isometric_indexedHypercubeGraph φ hiso fun u v w ↦ ?_
  obtain ⟨m, hm⟩ := hmed (Set.mem_range_self u) (Set.mem_range_self v) (Set.mem_range_self w)
  exact ⟨m, fun i ↦ (congrFun hm i).trans (Subcube.median_apply (φ u) (φ v) (φ w) i)⟩

/-- Connected integer-distance form of Mulder's theorem on `indexedHypercubeGraph ι`: if `G` is
connected and `φ : V → (ι → Bool)` preserves `SimpleGraph.dist` with coordinatewise `Bool.median3`
closure, then `G` is a median graph. -/
theorem Connected.isMedianGraph_of_dist_indexedHypercubeGraph {V ι : Type*} [Finite ι]
    {G : SimpleGraph V} (hG : G.Connected) (φ : V → ι → Bool)
    (hdist : ∀ u v : V, G.dist u v = (indexedHypercubeGraph ι).dist (φ u) (φ v))
    (hmed : ∀ u v w : V, ∃ m : V, ∀ i, φ m i = Bool.median3 (φ u i) (φ v i) (φ w i)) :
    PaperLib.SimpleGraph.IsMedianGraph G := by
  let _ : Nonempty V := hG.nonempty
  refine isMedianGraph_of_isometric_indexedHypercubeGraph φ (fun u v ↦ ?_) hmed
  rw [← (hG u v).coe_dist_eq_edist, hdist u v,
    ((connected_indexedHypercubeGraph ι) (φ u) (φ v)).coe_dist_eq_edist]

/-- **Mulder's Hypercube Median Closure Theorem** (`hypercubeGraph n` form): any nonempty simple
graph `G` admitting an extended-distance isometric map `φ : V → (Fin n → Bool)` into
`hypercubeGraph n` whose image is closed under coordinatewise `Bool.median3` is a median graph. -/
theorem isMedianGraph_of_isometric_hypercubeGraph {V : Type*} [Nonempty V] {n : ℕ}
    {G : SimpleGraph V} (φ : V → Fin n → Bool)
    (hiso : ∀ u v : V, G.edist u v = (hypercubeGraph n).edist (φ u) (φ v))
    (hmed : ∀ u v w : V, ∃ m : V, ∀ i, φ m i = Bool.median3 (φ u i) (φ v i) (φ w i)) :
    PaperLib.SimpleGraph.IsMedianGraph G :=
  isMedianGraph_of_isometric_indexedHypercubeGraph φ hiso hmed

/-- Connected integer-distance form of Mulder's theorem on `hypercubeGraph n`: if `G` is connected
and `φ : V → (Fin n → Bool)` preserves `SimpleGraph.dist` into `hypercubeGraph n` with
coordinatewise `Bool.median3` closure, then `G` is a median graph. -/
theorem Connected.isMedianGraph_of_dist_hypercubeGraph {V : Type*} {n : ℕ} {G : SimpleGraph V}
    (hG : G.Connected) (φ : V → Fin n → Bool)
    (hdist : ∀ u v : V, G.dist u v = (hypercubeGraph n).dist (φ u) (φ v))
    (hmed : ∀ u v w : V, ∃ m : V, ∀ i, φ m i = Bool.median3 (φ u i) (φ v i) (φ w i)) :
    PaperLib.SimpleGraph.IsMedianGraph G :=
  hG.isMedianGraph_of_dist_indexedHypercubeGraph φ hdist hmed

end MulderMedianClosure

/-! ### 5. Non-Hypercube Witness and Sharpness of Mulder's Hypotheses -/

section Witnesses

/-- Three-vertex corner subset `{(false, false), (true, false), (true, true)}` of `Fin 2 → Bool`,
whose induced subgraph in `hypercubeGraph 2` is the length-`2` path $P_3$. -/
def cornerPathSet : Set (Fin 2 → Bool) := {x | x 0 = true ∨ x 1 = false}

/-- `cornerPathSet` does not induce a hypercube of any dimension `m` in `hypercubeGraph 2` (its
cardinality is `3`, which is not a power of `2`). -/
theorem not_isInducedHypercube_cornerPathSet (m : ℕ) :
    ¬ (hypercubeGraph 2).IsInducedHypercube m cornerPathSet := by
  intro h
  have hcoe : cornerPathSet =
      ((Finset.univ.filter fun x : Fin 2 → Bool ↦ x 0 = true ∨ x 1 = false) : Set _) := by
    ext x; simp [cornerPathSet]
  have hncard : cornerPathSet.ncard = 3 := by rw [hcoe, Set.ncard_coe_finset]; decide
  have hpow := h.ncard_eq; rw [hncard] at hpow
  rcases m with _ | _ | m
  · omega
  · omega
  · have hge : 4 ≤ 2 ^ (m + 2) :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

private lemma cornerPath_dist_two :
    ∀ u v : Fin 2 → Bool,
      (u 0 = true ∨ u 1 = false) → (v 0 = true ∨ v 1 = false) →
      u ≠ v → hammingDist u v ≠ 1 →
      hammingDist u (fun i ↦ decide (i = 0)) = 1 ∧
        hammingDist (fun i ↦ decide (i = 0)) v = 1 ∧
        hammingDist u v = 2 := by decide

/-- Inclusion `Subtype.val : cornerPathSet → (Fin 2 → Bool)` is an extended-distance isometry from
`(hypercubeGraph 2).induce cornerPathSet` into `hypercubeGraph 2`. -/
theorem edist_induce_cornerPathSet_eq (u v : cornerPathSet) :
    ((hypercubeGraph 2).induce cornerPathSet).edist u v = (hypercubeGraph 2).edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce cornerPathSet).toHom.edist_le u v)
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (hypercubeGraph 2).Adj u.val v.val
    · have hadj_ind : ((hypercubeGraph 2).induce cornerPathSet).Adj u v := hadj
      rw [edist_eq_one_iff_adj.mpr hadj_ind, edist_eq_one_iff_adj.mpr hadj]
    · obtain ⟨h₁, h₂, hd2⟩ := cornerPath_dist_two u.val v.val u.property v.property
        (fun h ↦ huv (Subtype.ext h)) (mt hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hadj)
      let mid : cornerPathSet := ⟨fun i ↦ decide (i = 0), Or.inl rfl⟩
      have hadj_u : ((hypercubeGraph 2).induce cornerPathSet).Adj u mid :=
        hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h₁
      have hadj_v : ((hypercubeGraph 2).induce cornerPathSet).Adj mid v :=
        hypercubeGraph_adj_iff_hammingDist_eq_one.mpr h₂
      rw [edist_hypercubeGraph, hd2]
      exact edist_le (Walk.cons hadj_u (Walk.cons hadj_v .nil))

/-- `cornerPathSet` is closed under coordinatewise Boolean majority (`Subcube.IsMedianClosed`). -/
theorem isMedianClosed_cornerPathSet : Subcube.IsMedianClosed cornerPathSet := by
  intro x y z hx hy hz
  simp only [cornerPathSet, Set.mem_ofPred_eq, Subcube.median_apply] at hx hy hz ⊢
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp_all

/-- Non-hypercube application of Mulder's theorem: the $3$-vertex corner path
`(hypercubeGraph 2).induce cornerPathSet` is a median graph. -/
theorem isMedianGraph_induce_cornerPathSet :
    PaperLib.SimpleGraph.IsMedianGraph ((hypercubeGraph 2).induce cornerPathSet) := by
  let _ : Nonempty cornerPathSet := ⟨⟨fun _ ↦ false, Or.inr rfl⟩⟩
  refine isMedianGraph_of_isometric_indexedHypercubeGraph_of_isMedianClosed Subtype.val
    edist_induce_cornerPathSet_eq ?_
  rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact isMedianClosed_cornerPathSet

/-- Sharpness of `[Nonempty V]` in Mulder's theorem: `(⊥ : SimpleGraph Empty)` vacuously satisfies
extended-distance isometry and majority closure into `hypercubeGraph 0`, yet is not a median
graph. -/
theorem not_isMedianGraph_empty :
    (∀ u v : Empty,
      (⊥ : SimpleGraph Empty).edist u v = (hypercubeGraph 0).edist u.elim u.elim) ∧
    Subcube.IsMedianClosed (Set.range (Empty.elim : Empty → Fin 0 → Bool)) ∧
    ¬ PaperLib.SimpleGraph.IsMedianGraph (⊥ : SimpleGraph Empty) := by
  refine ⟨fun u ↦ u.elim, ?_, fun h ↦ h.connected.nonempty.elim Empty.elim⟩
  rw [Set.range_eq_empty]; exact Subcube.isMedianClosed_empty

/-- Six-vertex punctured hypercube subset `(Fin 3 → Bool) \ {0^3, 1^3}` inducing $C_6$ inside
`hypercubeGraph 3`. -/
def puncturedCubeSixSet : Set (Fin 3 → Bool) :=
  {x | x ≠ (fun _ ↦ false) ∧ x ≠ (fun _ ↦ true)}

private lemma puncturedCubeSix_dist_two :
    ∀ u ∈ (Finset.univ : Finset (Fin 3 → Bool)),
    ∀ v ∈ (Finset.univ : Finset (Fin 3 → Bool)),
      (u ≠ (fun _ ↦ false) ∧ u ≠ (fun _ ↦ true)) →
      (v ≠ (fun _ ↦ false) ∧ v ≠ (fun _ ↦ true)) →
      hammingDist u v = 2 →
      ∃ m ∈ (Finset.univ : Finset (Fin 3 → Bool)),
        (m ≠ (fun _ ↦ false) ∧ m ≠ (fun _ ↦ true)) ∧
        hammingDist u m = 1 ∧ hammingDist m v = 1 := by decide

private lemma puncturedCubeSix_dist_three :
    ∀ u ∈ (Finset.univ : Finset (Fin 3 → Bool)),
    ∀ v ∈ (Finset.univ : Finset (Fin 3 → Bool)),
      (u ≠ (fun _ ↦ false) ∧ u ≠ (fun _ ↦ true)) →
      (v ≠ (fun _ ↦ false) ∧ v ≠ (fun _ ↦ true)) →
      hammingDist u v = 3 →
      ∃ a ∈ (Finset.univ : Finset (Fin 3 → Bool)),
      ∃ b ∈ (Finset.univ : Finset (Fin 3 → Bool)),
        (a ≠ (fun _ ↦ false) ∧ a ≠ (fun _ ↦ true)) ∧
        (b ≠ (fun _ ↦ false) ∧ b ≠ (fun _ ↦ true)) ∧
        hammingDist u a = 1 ∧ hammingDist a b = 1 ∧ hammingDist b v = 1 := by decide

/-- Inclusion `Subtype.val : puncturedCubeSixSet → (Fin 3 → Bool)` is an extended-distance isometry
into `hypercubeGraph 3`. -/
theorem edist_induce_puncturedCubeSixSet_eq (u v : puncturedCubeSixSet) :
    ((hypercubeGraph 3).induce puncturedCubeSixSet).edist u v =
      (hypercubeGraph 3).edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce puncturedCubeSixSet).toHom.edist_le u v)
  rw [edist_hypercubeGraph]
  have hex : ∃ w : ((hypercubeGraph 3).induce puncturedCubeSixSet).Walk u v,
      w.length = hammingDist u.val v.val := by
    obtain ⟨u, hu⟩ := u; obtain ⟨v, hv⟩ := v
    by_cases huv : u = v
    · subst huv; exact ⟨.nil, by simp⟩
    · by_cases hd1 : hammingDist u v = 1
      · have hadj : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hd1
        exact ⟨.cons hadj .nil, by simp [hd1]⟩
      · by_cases hd2 : hammingDist u v = 2
        · obtain ⟨m, -, hm, hum, hmv⟩ :=
            puncturedCubeSix_dist_two u (Finset.mem_univ u) v (Finset.mem_univ v) hu hv hd2
          have h₁ : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨u, hu⟩ ⟨m, hm⟩ :=
            hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hum
          have h₂ : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨m, hm⟩ ⟨v, hv⟩ :=
            hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hmv
          exact ⟨.cons h₁ (.cons h₂ .nil), by simp [hd2]⟩
        · have hd3 : hammingDist u v = 3 := by
            have hnot0 : hammingDist u v ≠ 0 := mt hammingDist_eq_zero.mp huv
            have hle3 : hammingDist u v ≤ 3 := by
              simpa using hammingDist_le_card_fintype (x := u) (y := v)
            omega
          obtain ⟨a, -, b, -, ha, hb, hua, hab, hbv⟩ :=
            puncturedCubeSix_dist_three u (Finset.mem_univ u) v (Finset.mem_univ v) hu hv hd3
          have h₁ : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨u, hu⟩ ⟨a, ha⟩ :=
            hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hua
          have h₂ : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
            hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hab
          have h₃ : ((hypercubeGraph 3).induce puncturedCubeSixSet).Adj ⟨b, hb⟩ ⟨v, hv⟩ :=
            hypercubeGraph_adj_iff_hammingDist_eq_one.mpr hbv
          exact ⟨.cons h₁ (.cons h₂ (.cons h₃ .nil)), by simp [hd3]⟩
  obtain ⟨w, hw⟩ := hex
  exact (edist_le w).trans_eq (by simp [hw])

private def unitThree (j : Fin 3) : puncturedCubeSixSet :=
  ⟨fun i ↦ decide (i = j), by
    fin_cases j
    · exact ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 1⟩
    · exact ⟨fun h ↦ by simpa using congrFun h 1, fun h ↦ by simpa using congrFun h 0⟩
    · exact ⟨fun h ↦ by simpa using congrFun h 2, fun h ↦ by simpa using congrFun h 0⟩⟩

private lemma median_unitThree :
    Subcube.median (unitThree 0).val (unitThree 1).val (unitThree 2).val = fun _ ↦ false := by
  ext i; fin_cases i <;> rfl

/-- Sharpness of majority closure in Mulder's theorem: `puncturedCubeSixSet` is not closed under
coordinatewise `Bool.median3`. -/
theorem not_isMedianClosed_puncturedCubeSixSet :
    ¬ Subcube.IsMedianClosed puncturedCubeSixSet := fun hclosed ↦
  (hclosed (unitThree 0).property (unitThree 1).property (unitThree 2).property).1 median_unitThree

/-- Sharpness of majority closure in Mulder's theorem: despite embedding isometrically into
`hypercubeGraph 3`, `(hypercubeGraph 3).induce puncturedCubeSixSet` ($C_6$) is not a median
graph. -/
theorem not_isMedianGraph_induce_puncturedCubeSixSet :
    ¬ PaperLib.SimpleGraph.IsMedianGraph ((hypercubeGraph 3).induce puncturedCubeSixSet) := by
  intro hG
  obtain ⟨m, hm, -⟩ :=
    (PaperLib.SimpleGraph.isMedianGraph_iff _).mp hG |>.2 (unitThree 0) (unitThree 1) (unitThree 2)
  have hdist : ∀ a b : puncturedCubeSixSet,
      ((hypercubeGraph 3).induce puncturedCubeSixSet).dist a b = hammingDist a.val b.val :=
          fun a b ↦ by
    have hed := edist_induce_puncturedCubeSixSet_eq a b
    rw [edist_hypercubeGraph] at hed
    exact (congrArg ENat.toNat hed).trans (ENat.toNat_natCast _)
  rw [PaperLib.SimpleGraph.isMedian_iff, hdist, hdist, hdist, hdist, hdist, hdist, hdist, hdist,
    hdist, ← Subcube.mem_hammingInterval_iff, ← Subcube.mem_hammingInterval_iff,
    ← Subcube.mem_hammingInterval_iff, Subcube.mem_hammingInterval_inter_iff_eq_median] at hm
  exact m.property.1 (hm.trans median_unitThree)

end Witnesses

end SimpleGraph

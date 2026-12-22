module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Graded Digraphs, Layer In-Degrees, Grid Digraphs, and Oriented Hypercubes

Combinatorial foundations for graded directed graphs (`Digraph.IsGradedWith`, `Digraph.IsGraded`),
maximum total degree (`Digraph.maxTotalDegree`), consecutive-layer maximum in-degree
(`Digraph.layerMaxInDegree`), $d$-dimensional $k$-ary grid digraphs (`Digraph.gridDigraph`), and
$d$-dimensional oriented hypercubes (`Digraph.orientedHypercube`):
1. Maximum total degree (`Digraph.maxTotalDegree`), simple-graph degree agreement, and
   non-emptiness equivalences (`ne_bot_iff_one_le_*`).
2. Graded partitions and digraphs (`Digraph.IsGradedWith`, `Digraph.IsGraded`), acyclicity, level
   maps, component uniqueness (`level_sub_eq`), prefix/suffix gradings, and splitting.
3. Consecutive-layer maximum in-degrees (`Digraph.layerMaxInDegree`) and prefix/suffix agreement.
4. Grid digraphs (`Digraph.gridDigraph`) and oriented hypercubes (`Digraph.orientedHypercube`).
5. Nontrivial positive and negative witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `Digraph.maxTotalDegree`, `Digraph.IsOriented.totalDegree_eq_degree_toSimpleGraphInclusive`,
  `Digraph.IsOriented.maxTotalDegree_eq_maxDegree_toSimpleGraphInclusive`,
  `Digraph.ne_bot_iff_one_le_maxInDegree`, `Digraph.ne_bot_iff_one_le_maxOutDegree`,
  `Digraph.ne_bot_iff_one_le_maxTotalDegree`
- `Digraph.IsGradedWith`, `Digraph.IsGraded`, `Digraph.IsGradedWith.isAcyclic`,
  `Digraph.isGradedWith_iff_exists_level`, `Digraph.IsGradedWith.level`,
  `Digraph.IsGradedWith.level_sub_eq`, `Digraph.IsGradedWith.induce_prefix`,
  `Digraph.IsGradedWith.induce_suffix`, `Digraph.IsGradedWith.iso_sum_of_no_adj_between`,
  `Digraph.Iso.isGraded_iff`
- `Digraph.layerMaxInDegree`, `Digraph.layerMaxInDegree_le_maxInDegree`,
  `Digraph.IsGradedWith.inDegree_le_layerMaxInDegree`,
  `Digraph.IsGradedWith.layerMaxInDegree_eq_zero_iff`,
  `Digraph.layerMaxInDegree_induce_prefix`, `Digraph.IsGradedWith.layerMaxInDegree_induce_suffix`
- `Digraph.gridDigraph`, `Digraph.gridLayer`, `Digraph.isGradedWith_gridDigraph`,
  `Digraph.maxInDegree_gridDigraph_eq`, `Digraph.maxOutDegree_gridDigraph_eq`,
  `Digraph.gridDigraph_ne_bot_iff`
- `Digraph.orientedHypercube`, `Digraph.orientedHypercubeIsoGridDigraphTwo`,
  `Digraph.toSimpleGraphInclusive_orientedHypercube`, `Digraph.hypercubeLayer`,
  `Digraph.isGradedWith_orientedHypercube`, `Digraph.ncard_hypercubeLayer`,
  `Digraph.layerMaxInDegree_orientedHypercube_le`, `Digraph.maxInDegree_orientedHypercube`,
  `Digraph.maxOutDegree_orientedHypercube`, `Digraph.maxTotalDegree_orientedHypercube`,
  `Digraph.orientedHypercube_ne_bot_iff`

## References

* Patryk Morawski, Yuval Wigderson, *Oriented Ramsey numbers of graded digraphs*,
  arXiv:2405.01069 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Maximum Total Degree and Underlying Simple-Graph Degrees -/

section MaxTotalDegree
variable {V W : Type*} [Fintype V]

/-- The maximum total degree `Finset.univ.sup D.totalDegree` of a finite digraph `D`. -/
noncomputable def maxTotalDegree (D : Digraph V) : ℕ := Finset.univ.sup D.totalDegree

lemma maxTotalDegree_def (D : Digraph V) : D.maxTotalDegree = Finset.univ.sup D.totalDegree := rfl

/-- Every vertex total degree is bounded above by `D.maxTotalDegree`. -/
theorem totalDegree_le_maxTotalDegree (D : Digraph V) (v : V) :
    D.totalDegree v ≤ D.maxTotalDegree :=
  Finset.le_sup (f := D.totalDegree) (Finset.mem_univ v)

/-- Characterization of `D.maxTotalDegree ≤ k` as a uniform vertexwise total-degree bound. -/
@[grind =] theorem maxTotalDegree_le_iff {D : Digraph V} {k : ℕ} :
    D.maxTotalDegree ≤ k ↔ ∀ v : V, D.totalDegree v ≤ k := by simp [maxTotalDegree_def]

/-- The maximum indegree of `D` is at most its maximum total degree. -/
theorem maxInDegree_le_maxTotalDegree (D : Digraph V) : D.maxInDegree ≤ D.maxTotalDegree :=
  maxInDegree_le_iff.mpr fun v ↦
    (Nat.le_add_left _ _).trans (totalDegree_def D v ▸ D.totalDegree_le_maxTotalDegree v)

/-- The maximum outdegree of `D` is at most its maximum total degree. -/
theorem maxOutDegree_le_maxTotalDegree (D : Digraph V) : D.maxOutDegree ≤ D.maxTotalDegree :=
  maxOutDegree_le_iff.mpr fun v ↦
    (Nat.le_add_right _ _).trans (totalDegree_def D v ▸ D.totalDegree_le_maxTotalDegree v)

@[simp, grind =] theorem maxTotalDegree_reverse (D : Digraph V) :
    D.reverse.maxTotalDegree = D.maxTotalDegree :=
  Finset.sup_congr rfl fun v _ ↦ D.totalDegree_reverse v

@[simp] theorem maxTotalDegree_bot : (⊥ : Digraph V).maxTotalDegree = 0 := by
  simp [maxTotalDegree_def]

/-- Maximum total degree is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem maxTotalDegree_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.maxTotalDegree ≤ D₂.maxTotalDegree :=
  maxTotalDegree_le_iff.mpr fun v ↦
    (totalDegree_mono h v).trans (D₂.totalDegree_le_maxTotalDegree v)

/-- Digraph isomorphisms preserve vertex total degrees on finite vertex types. -/
theorem Iso.totalDegree_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    E.totalDegree (φ v) = D.totalDegree v := by
  rw [totalDegree_def, totalDegree_def, φ.outDegree_eq v, φ.inDegree_eq v]

/-- Digraph isomorphisms preserve maximum total degree. -/
theorem Iso.maxTotalDegree_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.maxTotalDegree = D.maxTotalDegree := by
  refine le_antisymm (maxTotalDegree_le_iff.mpr fun w ↦ ?_)
    (maxTotalDegree_le_iff.mpr fun v ↦ ?_)
  · obtain ⟨v, rfl⟩ := φ.surjective w; rw [φ.totalDegree_eq v]
    exact D.totalDegree_le_maxTotalDegree v
  · rw [← φ.totalDegree_eq v]; exact E.totalDegree_le_maxTotalDegree (φ v)

/-- In an oriented finite digraph `D`, `D.totalDegree v` equals `D.toSimpleGraphInclusive.degree v`.
-/
theorem IsOriented.totalDegree_eq_degree_toSimpleGraphInclusive {D : Digraph V} (h : D.IsOriented)
    (v : V) [DecidableRel D.toSimpleGraphInclusive.Adj] :
    D.totalDegree v = D.toSimpleGraphInclusive.degree v := by
  have horient : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨h, rfl⟩
  rw [totalDegree_def, horient.outDegree_add_inDegree v]

/-- In an oriented finite digraph `D`, `D.maxTotalDegree` equals
`D.toSimpleGraphInclusive.maxDegree`. -/
theorem IsOriented.maxTotalDegree_eq_maxDegree_toSimpleGraphInclusive {D : Digraph V}
    (h : D.IsOriented) [DecidableRel D.toSimpleGraphInclusive.Adj] :
    D.maxTotalDegree = D.toSimpleGraphInclusive.maxDegree := by
  refine le_antisymm (maxTotalDegree_le_iff.mpr fun v ↦ ?_) ?_
  · rw [h.totalDegree_eq_degree_toSimpleGraphInclusive v]
    exact D.toSimpleGraphInclusive.degree_le_maxDegree v
  · exact D.toSimpleGraphInclusive.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      rw [← h.totalDegree_eq_degree_toSimpleGraphInclusive v]
      exact D.totalDegree_le_maxTotalDegree v

/-- A finite digraph `D` is non-empty (`D ≠ ⊥`) if and only if `1 ≤ D.maxInDegree`. -/
theorem ne_bot_iff_one_le_maxInDegree {D : Digraph V} : D ≠ ⊥ ↔ 1 ≤ D.maxInDegree := by
  rw [ne_eq, ← arcCount_eq_zero_iff, ← ne_eq, ← Nat.pos_iff_ne_zero, arcCount_pos_iff]
  constructor
  · rintro ⟨u, v, huv⟩
    exact (inDegree_pos_iff.mpr ⟨u, huv⟩).trans_le (D.inDegree_le_maxInDegree v)
  · intro hle; by_contra hno; push Not at hno
    have hzero : D.maxInDegree ≤ 0 := maxInDegree_le_iff.mpr fun v ↦ by
      rw [Nat.le_zero, inDegree_eq_zero_iff]; exact fun u ↦ hno u v
    omega

/-- A finite digraph `D` is non-empty (`D ≠ ⊥`) if and only if `1 ≤ D.maxOutDegree`. -/
theorem ne_bot_iff_one_le_maxOutDegree {D : Digraph V} : D ≠ ⊥ ↔ 1 ≤ D.maxOutDegree := by
  rw [← maxInDegree_reverse, ← ne_bot_iff_one_le_maxInDegree]
  exact not_congr ⟨fun h ↦ by rw [h, reverse_bot],
    fun h ↦ by rw [← reverse_reverse D, h, reverse_bot]⟩

/-- A finite digraph `D` is non-empty (`D ≠ ⊥`) if and only if `1 ≤ D.maxTotalDegree`. -/
theorem ne_bot_iff_one_le_maxTotalDegree {D : Digraph V} : D ≠ ⊥ ↔ 1 ≤ D.maxTotalDegree := by
  refine ⟨fun h ↦ (ne_bot_iff_one_le_maxInDegree.mp h).trans D.maxInDegree_le_maxTotalDegree,
    fun h hbot ↦ ?_⟩
  rw [hbot, maxTotalDegree_bot] at h; omega

end MaxTotalDegree

/-! ### 2. Graded Partitions, Graded Digraphs, Level Functions, and Splitting -/

section GradedDigraphs
variable {V W : Type*}

/-- A digraph `D` is graded with partition `part : Fin h → Set V` if `part` is a pairwise
disjoint cover of `Set.univ` and every arc of `D` runs from `part i` to `part (i + 1)` for some
`i` with `i + 1 < h`. -/
def IsGradedWith {h : ℕ} (D : Digraph V) (part : Fin h → Set V) : Prop :=
  Pairwise (Disjoint on part) ∧ (⋃ i, part i) = Set.univ ∧
    ∀ ⦃u v : V⦄, D.Adj u v →
        ∃ i : Fin h, ∃ hi : i.val + 1 < h, u ∈ part i ∧ v ∈ part ⟨i.val + 1, hi⟩

lemma isGradedWith_def {h : ℕ} (D : Digraph V) (part : Fin h → Set V) :
    D.IsGradedWith part = (Pairwise (Disjoint on part) ∧ (⋃ i, part i) = Set.univ ∧
      ∀ ⦃u v : V⦄, D.Adj u v →
        ∃ i : Fin h, ∃ hi : i.val + 1 < h, u ∈ part i ∧ v ∈ part ⟨i.val + 1, hi⟩) := rfl

@[grind =] theorem isGradedWith_iff {h : ℕ} {D : Digraph V} {part : Fin h → Set V} :
    D.IsGradedWith part ↔ Pairwise (Disjoint on part) ∧ (⋃ i, part i) = Set.univ ∧
      ∀ ⦃u v : V⦄, D.Adj u v →
        ∃ i : Fin h, ∃ hi : i.val + 1 < h, u ∈ part i ∧ v ∈ part ⟨i.val + 1, hi⟩ := .rfl

/-- A digraph `D` is graded if it admits a graded partition `part : Fin h → Set V` for some
height `h : ℕ`. -/
def IsGraded (D : Digraph V) : Prop := ∃ h : ℕ, ∃ part : Fin h → Set V, D.IsGradedWith part

lemma isGraded_def (D : Digraph V) :
    D.IsGraded = ∃ h : ℕ, ∃ part : Fin h → Set V, D.IsGradedWith part := rfl

@[grind =] theorem isGraded_iff {D : Digraph V} :
    D.IsGraded ↔ ∃ h : ℕ, ∃ part : Fin h → Set V, D.IsGradedWith part := .rfl

/-- In a graded partition, membership in both `part i` and `part j` forces `i = j`. -/
theorem IsGradedWith.eq_of_mem {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {v : V} {i j : Fin h} (hi : v ∈ part i) (hj : v ∈ part j) :
    i = j := by
  by_contra hne; exact Set.disjoint_left.mp (hg.1 hne) hi hj

/-- Every vertex belongs to a unique part of a graded partition. -/
theorem IsGradedWith.existsUnique_mem {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (v : V) : ∃! i : Fin h, v ∈ part i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hg.2.1 ▸ Set.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ hg.eq_of_mem hj hi⟩

/-- Characterization of `IsGradedWith` via a level map `ℓ : V → Fin h` whose fibers are `part i`
and along which every directed arc increases the level by `1`. -/
theorem isGradedWith_iff_exists_level {h : ℕ} {D : Digraph V} {part : Fin h → Set V} :
    D.IsGradedWith part ↔
      ∃ ℓ : V → Fin h, (∀ i : Fin h, part i = {v | ℓ v = i}) ∧
        ∀ ⦃u v : V⦄, D.Adj u v → (ℓ v : ℕ) = (ℓ u : ℕ) + 1 := by
  classical
  constructor
  · intro hg
    choose ℓ hℓ using fun v : V ↦ (hg.existsUnique_mem v).exists
    refine ⟨ℓ, fun i ↦ Set.ext fun v ↦ ⟨fun hv ↦ hg.eq_of_mem (hℓ v) hv, fun hv ↦ hv ▸ hℓ v⟩,
      fun u v huv ↦ ?_⟩
    obtain ⟨i, hi, hu, hv⟩ := hg.2.2 huv
    rw [hg.eq_of_mem (hℓ u) hu, hg.eq_of_mem (hℓ v) hv]
  · rintro ⟨ℓ, hpart, hadj⟩
    refine ⟨fun i j hne ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ⟨ℓ v, ?_⟩, fun u v huv ↦ ?_⟩
    · rw [hpart i] at hvi; rw [hpart j] at hvj; exact hne (hvi.symm.trans hvj)
    · rw [hpart (ℓ v)]; rfl
    · have hstep := hadj huv; have hi : (ℓ u).val + 1 < h := hstep ▸ (ℓ v).isLt
      refine ⟨ℓ u, hi, ?_, ?_⟩
      · rw [hpart (ℓ u)]; rfl
      · rw [hpart ⟨(ℓ u).val + 1, hi⟩]; exact Fin.ext hstep

/-- The unique layer index `hg.level v : Fin h` of a vertex `v` in a graded partition. -/
noncomputable def IsGradedWith.level {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (v : V) : Fin h :=
  Classical.choose (hg.existsUnique_mem v).exists

theorem IsGradedWith.mem_part_level {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (v : V) : v ∈ part (hg.level v) :=
  Classical.choose_spec (hg.existsUnique_mem v).exists

@[simp] theorem IsGradedWith.level_eq_iff {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {v : V} {i : Fin h} : hg.level v = i ↔ v ∈ part i :=
  ⟨fun hEq ↦ hEq ▸ hg.mem_part_level v, fun hv ↦ hg.eq_of_mem (hg.mem_part_level v) hv⟩

/-- Every arc `(u, v)` increases `hg.level` by exactly `1`. -/
theorem IsGradedWith.level_adj {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {u v : V} (huv : D.Adj u v) :
    (hg.level v : ℕ) = (hg.level u : ℕ) + 1 := by
  obtain ⟨i, hi, hu, hv⟩ := hg.2.2 huv
  rw [hg.level_eq_iff.mpr hu, hg.level_eq_iff.mpr hv]

/-- **Connected-component grading uniqueness**: along any undirected walk between `u` and `v` in
`D.toSimpleGraphInclusive`, any two gradings of `D` have identical integer level difference. -/
theorem IsGradedWith.level_sub_eq {h₁ h₂ : ℕ} {D : Digraph V} {part₁ : Fin h₁ → Set V}
    {part₂ : Fin h₂ → Set V} (hg₁ : D.IsGradedWith part₁) (hg₂ : D.IsGradedWith part₂)
    {u v : V} (hreach : D.toSimpleGraphInclusive.Reachable u v) :
    (hg₁.level v : ℤ) - (hg₁.level u : ℤ) = (hg₂.level v : ℤ) - (hg₂.level u : ℤ) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    rcases hadj.2 with hxy | hyx
    · have h1 := hg₁.level_adj hxy; have h2 := hg₂.level_adj hxy; omega
    · have h1 := hg₁.level_adj hyx; have h2 := hg₂.level_adj hyx; omega

/-- Every graded digraph (`IsGradedWith`) is acyclic. -/
theorem IsGradedWith.isAcyclic {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) : D.IsAcyclic := by
  intro v hv
  have hlt : ∀ {x y : V}, TransGen D.Adj x y → (hg.level x : ℕ) < (hg.level y : ℕ) := by
    intro x y hxy; induction hxy with
    | single hadj => have := hg.level_adj hadj; omega
    | tail _ hadj ih => have := hg.level_adj hadj; omega
  exact Nat.lt_irrefl _ (hlt hv)

/-- Every graded digraph (`IsGradedWith`) is oriented (asymmetric). -/
theorem IsGradedWith.isOriented {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) : D.IsOriented := hg.isAcyclic.isOriented

/-- Every graded digraph (`IsGradedWith`) is loopless. -/
theorem IsGradedWith.isLoopless {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) : D.IsLoopless := hg.isAcyclic.isLoopless

/-- Reversing all arcs reverses the layer order of a graded partition via `Fin.rev`. -/
theorem IsGradedWith.reverse {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) : D.reverse.IsGradedWith (fun i ↦ part i.rev) := by
  refine ⟨fun i j hne ↦ hg.1 (Fin.rev_injective.ne hne), ?_, fun u v huv ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(hg.level v).rev, by simpa using hg.mem_part_level v⟩
  · obtain ⟨i, hi, hv, hu⟩ := hg.2.2 huv
    let j : Fin h := (⟨i.val + 1, hi⟩ : Fin h).rev
    have hj_val : j.val = h - (i.val + 2) := by simp [j]
    have hj : j.val + 1 < h := by omega
    have hrev_j : j.rev = ⟨i.val + 1, hi⟩ := by simp [j]
    have hrev_succ : (⟨j.val + 1, hj⟩ : Fin h).rev = i := by
      ext; simp only [Fin.val_rev]; omega
    exact ⟨j, hj, by simpa [hrev_j] using hu, by simpa [hrev_succ] using hv⟩

@[simp] theorem isGradedWith_reverse_iff {h : ℕ} {D : Digraph V} {part : Fin h → Set V} :
    D.reverse.IsGradedWith part ↔ D.IsGradedWith (fun i ↦ part i.rev) :=
  ⟨fun hg ↦ by simpa using hg.reverse, fun hg ↦ by simpa using hg.reverse⟩

/-- Being graded with partition `part` is downward closed under spanning subdigraph inclusion. -/
theorem IsGradedWith.anti {h : ℕ} {D₁ D₂ : Digraph V} {part : Fin h → Set V} (hle : D₁ ≤ D₂)
    (hg : D₂.IsGradedWith part) : D₁.IsGradedWith part :=
  ⟨hg.1, hg.2.1, fun _ _ huv ↦ hg.2.2 (hle huv)⟩

/-- The empty digraph `⊥` is graded with respect to any partition of `Set.univ`. -/
theorem isGradedWith_bot {h : ℕ} {part : Fin h → Set V} (hdisj : Pairwise (Disjoint on part))
    (huniv : (⋃ i, part i) = Set.univ) : (⊥ : Digraph V).IsGradedWith part :=
  ⟨hdisj, huniv, fun _ _ h ↦ h.elim⟩

@[simp] theorem isGradedWith_bot_iff {h : ℕ} {part : Fin h → Set V} :
    (⊥ : Digraph V).IsGradedWith part ↔ Pairwise (Disjoint on part) ∧ (⋃ i, part i) = Set.univ :=
  ⟨fun hg ↦ ⟨hg.1, hg.2.1⟩, fun h ↦ isGradedWith_bot h.1 h.2⟩

/-- Restricting a graded digraph to any vertex subset preserves grading with the same height. -/
theorem IsGradedWith.induce {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (S : Set V) :
    (D.induce S).IsGradedWith (fun i ↦ Subtype.val ⁻¹' part i) := by
  refine ⟨fun i j hne ↦ (hg.1 hne).preimage Subtype.val, ?_, fun u v huv ↦ ?_⟩
  · rw [← Set.preimage_iUnion, hg.2.1, Set.preimage_univ]
  · obtain ⟨i, hi, hu, hv⟩ := hg.2.2 (induce_adj.mp huv); exact ⟨i, hi, hu, hv⟩

/-- Restricting a graded digraph to a prefix of layers `⋃ j ≤ i, part j` yields a graded digraph
of height `i.1 + 1`. -/
theorem IsGradedWith.induce_prefix {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (i : Fin h) :
    (D.induce (⋃ j ≤ i, part j)).IsGradedWith
      (fun j : Fin (i.val + 1) ↦ Subtype.val ⁻¹' part (Fin.castLE i.isLt j)) := by
  refine ⟨fun a b hne ↦ (hg.1 fun hEq ↦ hne (Fin.ext (by
      have := congrArg Fin.val hEq; simpa using this))).preimage _, ?_, fun u v huv ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp x.property
    exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, by simpa using hxj⟩
  · obtain ⟨a, ha, hu, hv⟩ := hg.2.2 (induce_adj.mp huv)
    obtain ⟨b, hb, hvb⟩ := Set.mem_iUnion₂.mp v.property
    have hval : a.val + 1 = b.val := congrArg Fin.val (hg.eq_of_mem hv hvb)
    have hlt : a.val + 1 < i.val + 1 := Nat.lt_succ_of_le (hval ▸ hb)
    exact ⟨⟨a.val, Nat.lt_of_succ_lt hlt⟩, hlt, hu, hv⟩

/-- Restricting a graded digraph to the complementary suffix `(⋃ j ≤ i, part j)ᶜ` yields a graded
digraph of height `h - (i.1 + 1)`. -/
theorem IsGradedWith.induce_suffix {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (i : Fin h) :
    (D.induce (⋃ j ≤ i, part j)ᶜ).IsGradedWith
      (fun j : Fin (h - (i.val + 1)) ↦ Subtype.val ⁻¹' part ⟨i.val + 1 + j.val, by omega⟩) := by
  refine ⟨fun a b hne ↦ (hg.1 fun hEq ↦ hne (Fin.ext (by
      have hval := congrArg Fin.val hEq; dsimp at hval; omega))).preimage _, ?_, fun u v huv ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hge : i.val + 1 ≤ (hg.level x.val).val := by
      by_contra hlt
      exact x.property (Set.mem_iUnion₂.mpr ⟨hg.level x.val, Nat.lt_succ_iff.mp (Nat.not_le.mp hlt),
        hg.mem_part_level x.val⟩)
    refine ⟨⟨(hg.level x.val).val - (i.val + 1), by omega⟩, ?_⟩
    rw [← hg.level_eq_iff]; ext; dsimp; omega
  · obtain ⟨a, ha, hu, hv⟩ := hg.2.2 (induce_adj.mp huv)
    have hge : i.val + 1 ≤ a.val := by
      by_contra hlt
      exact u.property (Set.mem_iUnion₂.mpr ⟨a, Nat.lt_succ_iff.mp (Nat.not_le.mp hlt), hu⟩)
    have hlt : (a.val - (i.val + 1)) + 1 < h - (i.val + 1) := by omega
    refine ⟨⟨a.val - (i.val + 1), by omega⟩, hlt, ?_, ?_⟩
    · rw [Set.mem_preimage, ← hg.level_eq_iff, hg.level_eq_iff.mpr hu]; ext; dsimp; omega
    · rw [Set.mem_preimage, ← hg.level_eq_iff, hg.level_eq_iff.mpr hv]; ext; dsimp; omega

/-- **Disconnected-layer splitting**: if `i.1 + 1 < h` and no arc runs from `part i` to
`part ⟨i.1 + 1, hi⟩`, then `D` is isomorphic to the disjoint union
`(D.induce S).sum (D.induce Sᶜ)` where `S = ⋃ j ≤ i, part j`. -/
theorem IsGradedWith.iso_sum_of_no_adj_between {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {i : Fin h} (hi : i.val + 1 < h)
    (hno : ∀ u ∈ part i, ∀ v ∈ part ⟨i.val + 1, hi⟩, ¬ D.Adj u v) :
    Nonempty (D.Iso ((D.induce (⋃ j ≤ i, part j)).sum (D.induce (⋃ j ≤ i, part j)ᶜ))) := by
  classical
  let S : Set V := ⋃ j ≤ i, part j
  let toFun : V → S ⊕ ↑Sᶜ := fun v ↦ if hv : v ∈ S then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
  let invFun : S ⊕ ↑Sᶜ → V := Sum.elim Subtype.val Subtype.val
  refine ⟨⟨⟨toFun, invFun, fun v ↦ ?_, fun z ↦ ?_⟩, fun {u v} ↦ ?_⟩⟩
  · dsimp only [toFun]; split_ifs <;> rfl
  · rcases z with ⟨v, hv⟩ | ⟨v, hv⟩ <;>
      · dsimp only [invFun, Sum.elim_inl, Sum.elim_inr, toFun]
        split_ifs <;> first | rfl | contradiction
  · simp only [Equiv.coe_fn_mk, toFun]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [hu, hv]
    · simp only [hu, ↓reduceDIte, hv, sum_adj_inl_inr, false_iff]
      intro huv; obtain ⟨a, ha, hua, hva⟩ := hg.2.2 huv
      obtain ⟨b, hb, hub⟩ := Set.mem_iUnion₂.mp hu
      have hab : a = b := hg.eq_of_mem hua hub
      have hnot_le : ¬ (⟨a.val + 1, ha⟩ : Fin h) ≤ i := fun hle ↦
        hv (Set.mem_iUnion₂.mpr ⟨⟨a.val + 1, ha⟩, hle, hva⟩)
      have hai : a = i := Fin.ext (Nat.le_antisymm (hab ▸ hb) (by
        change ¬ a.val + 1 ≤ i.val at hnot_le; omega))
      exact hno u (hai ▸ hua) v (by convert hva; exact Fin.ext (by simp [hai])) huv
    · simp only [hu, ↓reduceDIte, hv, sum_adj_inr_inl, false_iff]
      intro huv; obtain ⟨a, ha, hua, hva⟩ := hg.2.2 huv
      obtain ⟨b, hb, hvb⟩ := Set.mem_iUnion₂.mp hv
      have hval : a.val + 1 = b.val := congrArg Fin.val (hg.eq_of_mem hva hvb)
      have hb' : b.val ≤ i.val := hb
      have hai : a ≤ i := Fin.le_def.mpr (by omega)
      exact hu (Set.mem_iUnion₂.mpr ⟨a, hai, hua⟩)
    · simp [hu, hv]

/-- Digraph isomorphisms transport `IsGradedWith` by pushing parts forward along `φ`. -/
theorem Iso.isGradedWith_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {h : ℕ}
    {part : Fin h → Set V} : D.IsGradedWith part ↔ E.IsGradedWith (fun i ↦ φ '' part i) := by
  refine ⟨fun hg ↦ ⟨fun i j hne ↦ Set.disjoint_left.mpr fun _ ⟨u, hu, h1⟩ ⟨v, hv, h2⟩ ↦
      Set.disjoint_left.mp (hg.1 hne) hu (φ.injective (h1.trans h2.symm) ▸ hv),
    ?_, fun x y hxy ↦ ?_⟩, fun hg ↦ ⟨fun i j hne ↦ ?_, ?_, fun u v huv ↦ ?_⟩⟩
  · rw [← Set.image_iUnion, hg.2.1, Set.image_univ_of_surjective φ.surjective]
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    obtain ⟨i, hi, hu, hv⟩ := hg.2.2 (φ.map_rel_iff.mp hxy)
    exact ⟨i, hi, Set.mem_image_of_mem φ hu, Set.mem_image_of_mem φ hv⟩
  · exact ((hg.1 hne).preimage φ).mono (Set.preimage_image_eq _ φ.injective).ge
      (Set.preimage_image_eq _ φ.injective).ge
  · have himg : φ '' (⋃ i, part i) = Set.univ := by rw [Set.image_iUnion, hg.2.1]
    simpa [Set.preimage_image_eq _ φ.injective] using congrArg (fun s : Set W ↦ φ ⁻¹' s) himg
  · obtain ⟨i, hi, ⟨u', hu', huEq⟩, ⟨v', hv', hvEq⟩⟩ := hg.2.2 (φ.map_rel_iff.mpr huv)
    exact ⟨i, hi, φ.injective huEq ▸ hu', φ.injective hvEq ▸ hv'⟩

/-- Characterization of `D.IsGraded` via a level map increasing by `1` along every arc. -/
theorem isGraded_iff_exists_level {D : Digraph V} :
    D.IsGraded ↔ ∃ (h : ℕ) (ℓ : V → Fin h), ∀ ⦃u v : V⦄, D.Adj u v → (ℓ v : ℕ) = (ℓ u : ℕ) + 1 :=
  ⟨fun ⟨h, _, hg⟩ ↦ let ⟨ℓ, _, hstep⟩ := isGradedWith_iff_exists_level.mp hg; ⟨h, ℓ, hstep⟩,
    fun ⟨h, ℓ, hstep⟩ ↦ ⟨h, fun i ↦ {v | ℓ v = i},
      isGradedWith_iff_exists_level.mpr ⟨ℓ, fun _ ↦ rfl, hstep⟩⟩⟩

/-- Every graded digraph is acyclic. -/
theorem IsGraded.isAcyclic {D : Digraph V} (hg : D.IsGraded) : D.IsAcyclic :=
  let ⟨_, _, hg⟩ := hg; hg.isAcyclic

/-- Every graded digraph is oriented (asymmetric). -/
theorem IsGraded.isOriented {D : Digraph V} (hg : D.IsGraded) : D.IsOriented :=
  hg.isAcyclic.isOriented

/-- Every graded digraph is loopless. -/
theorem IsGraded.isLoopless {D : Digraph V} (hg : D.IsGraded) : D.IsLoopless :=
  hg.isAcyclic.isLoopless

@[simp] theorem isGraded_reverse_iff {D : Digraph V} : D.reverse.IsGraded ↔ D.IsGraded :=
  ⟨fun ⟨h, part, hg⟩ ↦ ⟨h, fun i ↦ part i.rev, hg.reverse⟩,
    fun ⟨h, part, hg⟩ ↦ ⟨h, fun i ↦ part i.rev, hg.reverse⟩⟩

/-- The converse `D.reverse` of a graded digraph `D` is graded. -/
theorem IsGraded.reverse {D : Digraph V} (hg : D.IsGraded) : D.reverse.IsGraded :=
  isGraded_reverse_iff.mpr hg

/-- Gradedness is downward closed under spanning subdigraph inclusion. -/
theorem IsGraded.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (hg : D₂.IsGraded) : D₁.IsGraded :=
  let ⟨h, part, hg⟩ := hg; ⟨h, part, hg.anti hle⟩

/-- The empty digraph `⊥` is graded. -/
@[simp] theorem isGraded_bot : (⊥ : Digraph V).IsGraded :=
  ⟨1, fun _ ↦ Set.univ, isGradedWith_bot (fun i j hne ↦ (hne (Subsingleton.elim i j)).elim)
    (Set.iUnion_const Set.univ)⟩

/-- Every induced subdigraph `D.induce S` of a graded digraph `D` is graded. -/
theorem IsGraded.induce {D : Digraph V} (hg : D.IsGraded) (S : Set V) : (D.induce S).IsGraded :=
  let ⟨h, _, hg⟩ := hg; ⟨h, _, hg.induce S⟩

/-- Digraph isomorphisms preserve and reflect gradedness. -/
theorem Iso.isGraded_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsGraded ↔ E.IsGraded :=
  ⟨fun ⟨h, _, hg⟩ ↦ ⟨h, _, φ.isGradedWith_iff.mp hg⟩,
    fun ⟨h, _, hg⟩ ↦ ⟨h, _, (Iso.isGradedWith_iff φ.symm).mp hg⟩⟩

/-- A disjoint union `G₁.sum G₂` is graded if and only if both summands are graded. -/
theorem isGraded_sum_iff {U : Type*} {G₁ : Digraph U} {G₂ : Digraph V} :
    (G₁.sum G₂).IsGraded ↔ G₁.IsGraded ∧ G₂.IsGraded := by
  constructor
  · rintro ⟨h, _, hg⟩
    let φ₁ : G₁.Iso ((G₁.sum G₂).induce (Set.range Sum.inl)) :=
      { toFun := fun u ↦ ⟨.inl u, u, rfl⟩
        invFun := fun x ↦ Classical.choose (Set.mem_range.mp x.property)
        left_inv := fun u ↦ Sum.inl_injective (Classical.choose_spec (Set.mem_range.mp ⟨u, rfl⟩))
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Set.mem_range.mp x.property))
        map_rel_iff' := by simp }
    let φ₂ : G₂.Iso ((G₁.sum G₂).induce (Set.range Sum.inr)) :=
      { toFun := fun v ↦ ⟨.inr v, v, rfl⟩
        invFun := fun x ↦ Classical.choose (Set.mem_range.mp x.property)
        left_inv := fun v ↦ Sum.inr_injective (Classical.choose_spec (Set.mem_range.mp ⟨v, rfl⟩))
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Set.mem_range.mp x.property))
        map_rel_iff' := by simp }
    exact ⟨φ₁.isGraded_iff.mpr ⟨h, _, hg.induce _⟩, φ₂.isGraded_iff.mpr ⟨h, _, hg.induce _⟩⟩
  · rintro ⟨hg₁, hg₂⟩
    obtain ⟨h₁, ℓ₁, hstep₁⟩ := isGraded_iff_exists_level.mp hg₁
    obtain ⟨h₂, ℓ₂, hstep₂⟩ := isGraded_iff_exists_level.mp hg₂
    refine isGraded_iff_exists_level.mpr ⟨max h₁ h₂,
      Sum.elim (Fin.castLE (le_max_left _ _) ∘ ℓ₁) (Fin.castLE (le_max_right _ _) ∘ ℓ₂), ?_⟩
    rintro (u | u) (v | v) huv
    exacts [hstep₁ huv, False.elim huv, False.elim huv, hstep₂ huv]

end GradedDigraphs

/-! ### 3. Consecutive-Layer Maximum In-Degrees -/

section LayerMaxInDegree
variable {V W : Type*} [Fintype V]

/-- The maximum indegree in the induced subdigraph on consecutive parts
`part i ∪ part (i + 1)` when `i + 1 < h`, and `0` otherwise. -/
noncomputable def layerMaxInDegree (D : Digraph V) {h : ℕ} (part : Fin h → Set V) (i : ℕ) : ℕ :=
  if hi : i + 1 < h then
    @maxInDegree _ (Fintype.ofFinite _)
      (D.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩))
  else 0

lemma layerMaxInDegree_def (D : Digraph V) {h : ℕ} (part : Fin h → Set V) (i : ℕ) :
    D.layerMaxInDegree part i =
      if hi : i + 1 < h then
        @maxInDegree _ (Fintype.ofFinite _)
          (D.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩))
      else 0 := rfl

/-- When `i + 1 < h`, `D.layerMaxInDegree part i` equals `maxInDegree` of the induced subdigraph
on `part i ∪ part (i + 1)` under any `Fintype` instance on that subtype. -/
theorem layerMaxInDegree_eq_maxInDegree (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    {i : ℕ} (hi : i + 1 < h)
    [inst : Fintype ↑(part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)] :
    D.layerMaxInDegree part i =
      (D.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)).maxInDegree := by
  rw [layerMaxInDegree_def]; split_ifs
  exact congrArg (fun x ↦ @maxInDegree _ x _) (Subsingleton.elim _ inst)

/-- Outside valid consecutive layer pairs (`h ≤ i + 1`), `D.layerMaxInDegree part i` is `0`. -/
theorem layerMaxInDegree_eq_zero_of_le (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    {i : ℕ} (hi : h ≤ i + 1) : D.layerMaxInDegree part i = 0 := by
  rw [layerMaxInDegree_def]; split_ifs with hlt
  · omega
  · rfl

@[simp] theorem layerMaxInDegree_bot {h : ℕ} (part : Fin h → Set V) (i : ℕ) :
    (⊥ : Digraph V).layerMaxInDegree part i = 0 := by
  by_cases hi : i + 1 < h
  · classical
    rw [layerMaxInDegree_eq_maxInDegree _ _ hi, ← Nat.le_zero, maxInDegree_le_iff]
    intro v; simp [inDegree_eq_zero_iff]
  · exact layerMaxInDegree_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

/-- Consecutive-layer maximum indegree is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem layerMaxInDegree_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {h : ℕ}
    (part : Fin h → Set V) (i : ℕ) :
    D₁.layerMaxInDegree part i ≤ D₂.layerMaxInDegree part i := by
  by_cases hi : i + 1 < h
  · classical
    rw [layerMaxInDegree_eq_maxInDegree _ _ hi, layerMaxInDegree_eq_maxInDegree _ _ hi]
    refine maxInDegree_le_iff.mpr fun v ↦ ?_
    exact (inDegree_mono (D₁ := D₁.induce _) (D₂ := D₂.induce _)
      (fun _ _ hadj ↦ induce_adj.mpr (hle (induce_adj.mp hadj))) v).trans
      ((D₂.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)).inDegree_le_maxInDegree v)
  · simp [layerMaxInDegree_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]

/-- Every induced subdigraph has maximum indegree at most `D.maxInDegree`. -/
theorem maxInDegree_induce_le (D : Digraph V) (S : Set V) [Fintype ↑S] :
    (D.induce S).maxInDegree ≤ D.maxInDegree := by
  refine maxInDegree_le_iff.mpr fun v ↦ ?_
  have hle : (D.induce S).inDegree v ≤ D.inDegree v.val := by
    rw [inDegree_def, inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact induce_adj.mp hu) (Set.toFinite _)
  exact hle.trans (D.inDegree_le_maxInDegree v.val)

/-- Every consecutive-layer maximum indegree is bounded above by `D.maxInDegree`. -/
theorem layerMaxInDegree_le_maxInDegree (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    (i : ℕ) : D.layerMaxInDegree part i ≤ D.maxInDegree := by
  by_cases hi : i + 1 < h
  · classical rw [layerMaxInDegree_eq_maxInDegree _ _ hi]; exact D.maxInDegree_induce_le _
  · simp [layerMaxInDegree_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]

/-- Vertices in the initial layer `0` of a graded partition have indegree `0`. -/
theorem IsGradedWith.inDegree_eq_zero_of_mem_zero {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) (hh : 0 < h) {v : V} (hv : v ∈ part ⟨0, hh⟩) :
    D.inDegree v = 0 := by
  rw [inDegree_eq_zero_iff]; intro u huv
  obtain ⟨i, hi, _, hv'⟩ := hg.2.2 huv
  have hEq := congrArg Fin.val (hg.eq_of_mem hv hv'); simp at hEq

private lemma inDegree_induce_consecutive_eq {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {i : ℕ} (hi : i + 1 < h) {v : V} (hv : v ∈ part ⟨i + 1, hi⟩)
    [Fintype ↑(part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)] :
    (D.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)).inDegree
        ⟨v, Set.mem_union_right _ hv⟩ = D.inDegree v := by
  rw [inDegree_def, inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext u
  simp only [Set.mem_image, mem_inNeighborSet_iff, induce_adj, Subtype.exists]
  refine ⟨fun ⟨a, _, ha, haEq⟩ ↦ haEq ▸ ha, fun huv ↦ ?_⟩
  obtain ⟨j, hj, huj, hvj⟩ := hg.2.2 huv
  have hjEq : j = ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    Fin.ext (by have h1 := congrArg Fin.val (hg.eq_of_mem hvj hv); simpa using h1)
  exact ⟨u, Set.mem_union_left _ (hjEq ▸ huj), huv, rfl⟩

/-- In a graded digraph `D.IsGradedWith part`, every vertex in `part ⟨i + 1, hi⟩` has indegree
at most `D.layerMaxInDegree part i`. -/
theorem IsGradedWith.inDegree_le_layerMaxInDegree {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {i : ℕ} (hi : i + 1 < h) {v : V} (hv : v ∈ part ⟨i + 1, hi⟩) :
    D.inDegree v ≤ D.layerMaxInDegree part i := by
  classical
  rw [layerMaxInDegree_eq_maxInDegree _ _ hi, ← inDegree_induce_consecutive_eq hg hi hv]
  exact maxInDegree_le_iff.mp le_rfl _

/-- Uniform layerwise indegree bound `D.inDegree v ≤ if 0 < i.1 then layerMaxInDegree (i.1 - 1)
else 0` for any vertex `v ∈ part i`. -/
theorem IsGradedWith.inDegree_le_ite_layerMaxInDegree {h : ℕ} {D : Digraph V}
    {part : Fin h → Set V} (hg : D.IsGradedWith part) {i : Fin h} {v : V} (hv : v ∈ part i) :
    D.inDegree v ≤ if 0 < i.val then D.layerMaxInDegree part (i.val - 1) else 0 := by
  split_ifs with hi
  · have hlt : (i.val - 1) + 1 < h := by omega
    have hv' : v ∈ part ⟨(i.val - 1) + 1, hlt⟩ :=
      (Fin.ext (by dsimp; omega) : i = ⟨(i.val - 1) + 1, hlt⟩) ▸ hv
    exact hg.inDegree_le_layerMaxInDegree hlt hv'
  · have hi0 : i = ⟨0, i.pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos hi)
    rw [hg.inDegree_eq_zero_of_mem_zero i.pos (hi0 ▸ hv)]

/-- In a graded digraph `D.IsGradedWith part`, the global maximum indegree equals the supremum of
consecutive-layer maximum indegrees. -/
theorem IsGradedWith.maxInDegree_eq_sup_layerMaxInDegree {h : ℕ} {D : Digraph V}
    {part : Fin h → Set V} (hg : D.IsGradedWith part) :
    D.maxInDegree = Finset.univ.sup (fun i : Fin h ↦ D.layerMaxInDegree part i.val) := by
  refine le_antisymm (maxInDegree_le_iff.mpr fun v ↦ ?_)
    (Finset.sup_le fun i _ ↦ D.layerMaxInDegree_le_maxInDegree part i.val)
  let lvl := hg.level v
  rcases Nat.eq_zero_or_pos lvl.val with h0 | hpos
  · have hv0 : v ∈ part ⟨0, lvl.pos⟩ := (Fin.ext h0 : lvl = ⟨0, lvl.pos⟩) ▸ hg.mem_part_level v
    rw [hg.inDegree_eq_zero_of_mem_zero lvl.pos hv0]; exact Nat.zero_le _
  · have hlt : (lvl.val - 1) + 1 < h := by omega
    have hv' : v ∈ part ⟨(lvl.val - 1) + 1, hlt⟩ := by convert hg.mem_part_level v; omega
    exact (hg.inDegree_le_layerMaxInDegree hlt hv').trans
      (Finset.le_sup (f := fun i : Fin h ↦ D.layerMaxInDegree part i.val)
        (Finset.mem_univ ⟨lvl.val - 1, Nat.lt_of_succ_lt hlt⟩))

/-- In a graded digraph `D.IsGradedWith part`, for `hi : i + 1 < h`,
`D.layerMaxInDegree part i = 0` holds if and only if no arc goes from `part i` to
`part ⟨i + 1, hi⟩`. -/
theorem IsGradedWith.layerMaxInDegree_eq_zero_iff {h : ℕ} {D : Digraph V} {part : Fin h → Set V}
    (hg : D.IsGradedWith part) {i : ℕ} (hi : i + 1 < h) :
    D.layerMaxInDegree part i = 0 ↔
      ∀ u ∈ part ⟨i, Nat.lt_of_succ_lt hi⟩, ∀ v ∈ part ⟨i + 1, hi⟩, ¬ D.Adj u v := by
  classical
  rw [layerMaxInDegree_eq_maxInDegree _ _ hi, ← Nat.le_zero, maxInDegree_le_iff]
  constructor
  · intro hzero u hu v hv huv
    have hin : (D.induce (part ⟨i, Nat.lt_of_succ_lt hi⟩ ∪ part ⟨i + 1, hi⟩)).inDegree
        ⟨v, Set.mem_union_right _ hv⟩ = 0 := Nat.eq_zero_of_le_zero (hzero _)
    rw [inDegree_induce_consecutive_eq hg hi hv, inDegree_eq_zero_iff] at hin
    exact hin u huv
  · intro hno x; rw [Nat.le_zero, inDegree_eq_zero_iff]; rintro y hyx
    have hadj : D.Adj y.val x.val := induce_adj.mp hyx
    obtain ⟨j, hj, hyj, hxj⟩ := hg.2.2 hadj
    rcases x.property with hx1 | hx2
    · have hEq := congrArg Fin.val (hg.eq_of_mem hxj hx1); dsimp at hEq
      rcases y.property with hy1 | hy2
      · have hEqy := congrArg Fin.val (hg.eq_of_mem hyj hy1); dsimp at hEqy; omega
      · have hEqy := congrArg Fin.val (hg.eq_of_mem hyj hy2); dsimp at hEqy; omega
    · have hEq := congrArg Fin.val (hg.eq_of_mem hxj hx2); dsimp at hEq
      have hjEq : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext (by dsimp; omega)
      exact hno y.val (hjEq ▸ hyj) x.val hx2 hadj

omit [Fintype V] in
private lemma maxInDegree_induce_union_preimage_eq {D : Digraph V} {T S₁ S₂ : Set V}
    (hsub : S₁ ∪ S₂ ⊆ T)
    [Fintype ↑(Subtype.val ⁻¹' S₁ ∪ Subtype.val ⁻¹' S₂ : Set ↑T)]
    [Fintype ↑(S₁ ∪ S₂)] :
    ((D.induce T).induce (Subtype.val ⁻¹' S₁ ∪ Subtype.val ⁻¹' S₂)).maxInDegree =
      (D.induce (S₁ ∪ S₂)).maxInDegree := by
  let φ : ((D.induce T).induce (Subtype.val ⁻¹' S₁ ∪ Subtype.val ⁻¹' S₂)).Iso
      (D.induce (S₁ ∪ S₂)) :=
    { toFun := fun x ↦ ⟨x.val.val, x.property.elim (fun hx ↦ .inl hx) fun hx ↦ .inr hx⟩
      invFun := fun y ↦ ⟨⟨y.val, hsub y.property⟩, y.property.elim
          (fun hy ↦ .inl hy) fun hy ↦ .inr hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by simp [induce_adj] }
  exact φ.maxInDegree_eq.symm

/-- Agreement of `layerMaxInDegree` on the prefix `⋃ j ≤ i, part j` for `k < i.1`. -/
theorem layerMaxInDegree_induce_prefix_of_lt (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    (i : Fin h) [Fintype ↑(⋃ j ≤ i, part j)] {k : ℕ} (hk : k < i.val) :
    (D.induce (⋃ j ≤ i, part j)).layerMaxInDegree
        (fun j : Fin (i.val + 1) ↦ Subtype.val ⁻¹' part (Fin.castLE i.isLt j)) k =
      D.layerMaxInDegree part k := by
  classical
  have hk1 : k + 1 < i.val + 1 := Nat.succ_lt_succ hk
  have hk2 : k + 1 < h := hk1.trans_le i.isLt
  rw [layerMaxInDegree_eq_maxInDegree _ _ hk1, layerMaxInDegree_eq_maxInDegree _ _ hk2]
  exact maxInDegree_induce_union_preimage_eq (by
    rintro x (hx | hx)
    · exact Set.mem_iUnion₂.mpr ⟨⟨k, Nat.lt_of_succ_lt hk2⟩, Nat.le_of_lt hk, hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨⟨k + 1, hk2⟩, Nat.lt_succ_iff.mp hk1, hx⟩)

omit [Fintype V] in
/-- Above `i.1`, `layerMaxInDegree` on the prefix of height `i.1 + 1` vanishes. -/
theorem layerMaxInDegree_induce_prefix_of_le (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    (i : Fin h) [Fintype ↑(⋃ j ≤ i, part j)] {k : ℕ} (hk : i.val ≤ k) :
    (D.induce (⋃ j ≤ i, part j)).layerMaxInDegree
        (fun j : Fin (i.val + 1) ↦ Subtype.val ⁻¹' part (Fin.castLE i.isLt j)) k = 0 :=
  layerMaxInDegree_eq_zero_of_le _ _ (Nat.succ_le_succ hk)

/-- Full agreement formula for `layerMaxInDegree` under `induce_prefix`. -/
theorem layerMaxInDegree_induce_prefix (D : Digraph V) {h : ℕ} (part : Fin h → Set V)
    (i : Fin h) [Fintype ↑(⋃ j ≤ i, part j)] (k : ℕ) :
    (D.induce (⋃ j ≤ i, part j)).layerMaxInDegree
        (fun j : Fin (i.val + 1) ↦ Subtype.val ⁻¹' part (Fin.castLE i.isLt j)) k =
      if k < i.val then D.layerMaxInDegree part k else 0 := by
  split_ifs with hk
  · exact D.layerMaxInDegree_induce_prefix_of_lt part i hk
  · exact D.layerMaxInDegree_induce_prefix_of_le part i (Nat.not_lt.mp hk)

/-- Agreement formula for `layerMaxInDegree` under `induce_suffix`. -/
theorem IsGradedWith.layerMaxInDegree_induce_suffix {h : ℕ} {D : Digraph V}
    {part : Fin h → Set V} (hg : D.IsGradedWith part) (i : Fin h)
    [Fintype ↑(⋃ j ≤ i, part j)ᶜ] (k : ℕ) :
    (D.induce (⋃ j ≤ i, part j)ᶜ).layerMaxInDegree
        (fun j : Fin (h - (i.val + 1)) ↦ Subtype.val ⁻¹' part ⟨i.val + 1 + j.val, by omega⟩) k =
      D.layerMaxInDegree part (i.val + 1 + k) := by
  classical
  by_cases hk : k + 1 < h - (i.val + 1)
  · have hk' : (i.val + 1 + k) + 1 < h := by omega
    rw [layerMaxInDegree_eq_maxInDegree _ _ hk, layerMaxInDegree_eq_maxInDegree _ _ hk']
    exact maxInDegree_induce_union_preimage_eq (by
      intro x hx hmem; obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hmem
      rcases hx with hx1 | hx2
      · have hEq := congrArg Fin.val (hg.eq_of_mem hx1 hxb); dsimp at hEq; omega
      · have hEq := congrArg Fin.val (hg.eq_of_mem hx2 hxb); dsimp at hEq; omega)
  · have hk' : h ≤ (i.val + 1 + k) + 1 := by have := i.isLt; omega
    rw [layerMaxInDegree_eq_zero_of_le _ _ (Nat.not_lt.mp hk),
      layerMaxInDegree_eq_zero_of_le _ _ hk']

end LayerMaxInDegree

/-! ### 4. Grid Digraphs and Oriented Hypercubes -/

section GridAndHypercube

/-- The $d$-dimensional $k$-ary grid digraph on `Fin d → Fin k`, with arcs from `x` to `y`
whenever `y` increments a single coordinate of `x` by `1` while keeping all others fixed. -/
def gridDigraph (d k : ℕ) : Digraph (Fin d → Fin k) where
  Adj x y := ∃ i : Fin d, (y i : ℕ) = (x i : ℕ) + 1 ∧ ∀ j, j ≠ i → y j = x j

lemma gridDigraph_def (d k : ℕ) :
    gridDigraph d k =
      ⟨fun x y ↦ ∃ i : Fin d, (y i : ℕ) = (x i : ℕ) + 1 ∧ ∀ j, j ≠ i → y j = x j⟩ := rfl

@[simp, grind =] theorem gridDigraph_adj (d k : ℕ) (x y : Fin d → Fin k) :
    (gridDigraph d k).Adj x y ↔
      ∃ i : Fin d, (y i : ℕ) = (x i : ℕ) + 1 ∧ ∀ j, j ≠ i → y j = x j := .rfl

/-- Decidable adjacency instance for `Digraph.gridDigraph`. -/
instance instDecidableRelGridDigraphAdj (d k : ℕ) : DecidableRel (gridDigraph d k).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ i : Fin d, (y i : ℕ) = (x i : ℕ) + 1 ∧ ∀ j, j ≠ i → y j = x j))

/-- The $i$-th coordinate-sum layer of `Fin d → Fin k`. -/
def gridLayer (d k : ℕ) : Fin (d * (k - 1) + 1) → Set (Fin d → Fin k) :=
  fun i ↦ {x : Fin d → Fin k | ∑ j : Fin d, (x j : ℕ) = i.val}

lemma gridLayer_def (d k : ℕ) (i : Fin (d * (k - 1) + 1)) :
    gridLayer d k i = {x : Fin d → Fin k | ∑ j : Fin d, (x j : ℕ) = i.val} := rfl

@[simp, grind =] theorem mem_gridLayer_iff {d k : ℕ} {i : Fin (d * (k - 1) + 1)}
    {x : Fin d → Fin k} :
    x ∈ gridLayer d k i ↔ ∑ j : Fin d, (x j : ℕ) = i.val := .rfl

/-- The coordinate-sum partition `gridLayer d k` makes `gridDigraph d k` a graded digraph. -/
theorem isGradedWith_gridDigraph (d k : ℕ) :
    (gridDigraph d k).IsGradedWith (gridLayer d k) := by
  have hsum_le : ∀ x : Fin d → Fin k, ∑ j : Fin d, (x j : ℕ) ≤ d * (k - 1) := fun x ↦ by
    calc
      ∑ j : Fin d, (x j : ℕ) ≤ ∑ _j : Fin d, (k - 1) :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_pred_of_lt (x j).isLt
      _ = d * (k - 1) := by simp
  refine ⟨fun i j hne ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hne (Fin.ext (hxi.symm.trans hxj)),
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr
      ⟨⟨∑ j : Fin d, (x j : ℕ), Nat.lt_succ_of_le (hsum_le x)⟩, rfl⟩,
    fun x y ⟨i, hyi, heq⟩ ↦ ?_⟩
  have hsum_step : ∑ j : Fin d, (y j : ℕ) = (∑ j : Fin d, (x j : ℕ)) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (y j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (x j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (heq j (Finset.ne_of_mem_erase hj))
    rw [hrest, hyi]; ring
  have hy_lt : ∑ j : Fin d, (y j : ℕ) < d * (k - 1) + 1 := Nat.lt_succ_of_le (hsum_le y)
  have hx_lt : ∑ j : Fin d, (x j : ℕ) < d * (k - 1) + 1 := by omega
  exact ⟨⟨∑ j : Fin d, (x j : ℕ), hx_lt⟩, hsum_step ▸ hy_lt, rfl, hsum_step⟩

/-- Every grid digraph `gridDigraph d k` is graded. -/
theorem isGraded_gridDigraph (d k : ℕ) : (gridDigraph d k).IsGraded :=
  ⟨d * (k - 1) + 1, gridLayer d k, isGradedWith_gridDigraph d k⟩

/-- Every grid digraph `gridDigraph d k` is acyclic. -/
theorem isAcyclic_gridDigraph (d k : ℕ) : (gridDigraph d k).IsAcyclic :=
  (isGraded_gridDigraph d k).isAcyclic

/-- Self-duality of `gridDigraph d k` under arc reversal, via coordinatewise `Fin.rev`. -/
def gridDigraphReverseIso (d k : ℕ) : (gridDigraph d k).reverse.Iso (gridDigraph d k) where
  toFun x j := (x j).rev
  invFun x j := (x j).rev
  left_inv _ := funext fun _ ↦ Fin.rev_rev _
  right_inv _ := funext fun _ ↦ Fin.rev_rev _
  map_rel_iff' {x y} := by
    simp only [reverse_adj, gridDigraph_adj, Equiv.coe_fn_mk]
    refine ⟨fun ⟨i, hyi, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩, fun ⟨i, hyi, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
    · have hxlt := (x i).isLt; have hylt := (y i).isLt
      simp only [Fin.val_rev] at hyi; omega
    · exact (Fin.rev_inj.mp (heq j hj)).symm
    · have hxlt := (x i).isLt; have hylt := (y i).isLt
      simp only [Fin.val_rev]; omega
    · exact congrArg Fin.rev (heq j hj).symm

/-- Every vertex of `gridDigraph d k` has indegree at most `d`. -/
theorem inDegree_gridDigraph_le (d k : ℕ) (x : Fin d → Fin k) :
    (gridDigraph d k).inDegree x ≤ d := by
  classical
  have hinj : Injective (fun u : (gridDigraph d k).inNeighborSet x ↦
      Classical.choose ((gridDigraph_adj d k u.val x).mp u.property)) := by
    intro u v hEq
    have hu := Classical.choose_spec ((gridDigraph_adj d k u.val x).mp u.property)
    have hv := Classical.choose_spec ((gridDigraph_adj d k v.val x).mp v.property)
    set i₁ := Classical.choose ((gridDigraph_adj d k u.val x).mp u.property)
    set i₂ := Classical.choose ((gridDigraph_adj d k v.val x).mp v.property)
    have hi : i₁ = i₂ := hEq
    have hu_eq : (x i₂ : ℕ) = (u.val i₂ : ℕ) + 1 := hi ▸ hu.1
    have hu_rest : ∀ j, j ≠ i₂ → x j = u.val j := hi ▸ hu.2
    apply Subtype.ext; funext j
    by_cases hj : j = i₂
    · subst hj; exact Fin.ext (by have := hv.1; omega)
    · exact (hu_rest j hj).symm.trans (hv.2 j hj)
  rw [inDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin d)

/-- Every vertex of `gridDigraph d k` has outdegree at most `d`. -/
theorem outDegree_gridDigraph_le (d k : ℕ) (x : Fin d → Fin k) :
    (gridDigraph d k).outDegree x ≤ d := by
  have h := (gridDigraphReverseIso d k).inDegree_eq x
  rw [inDegree_reverse] at h; exact h ▸ inDegree_gridDigraph_le d k _

/-- The maximum indegree of `gridDigraph d k` is at most `d`. -/
theorem maxInDegree_gridDigraph_le (d k : ℕ) : (gridDigraph d k).maxInDegree ≤ d :=
  maxInDegree_le_iff.mpr (inDegree_gridDigraph_le d k)

/-- The maximum outdegree of `gridDigraph d k` is at most `d`. -/
theorem maxOutDegree_gridDigraph_le (d k : ℕ) : (gridDigraph d k).maxOutDegree ≤ d :=
  maxOutDegree_le_iff.mpr (outDegree_gridDigraph_le d k)

/-- The maximum total degree of `gridDigraph d k` is at most `2 * d`. -/
theorem maxTotalDegree_gridDigraph_le (d k : ℕ) : (gridDigraph d k).maxTotalDegree ≤ 2 * d :=
  maxTotalDegree_le_iff.mpr fun x ↦ by
    rw [totalDegree_def, two_mul]
    exact Nat.add_le_add (outDegree_gridDigraph_le d k x) (inDegree_gridDigraph_le d k x)

/-- For `2 ≤ k`, the maximum indegree of `gridDigraph d k` equals `d`. -/
theorem maxInDegree_gridDigraph_eq (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (gridDigraph d k).maxInDegree = d := by
  classical
  refine le_antisymm (maxInDegree_gridDigraph_le d k) ?_
  let x : Fin d → Fin k := fun _ ↦ ⟨1, hk⟩
  let f : Fin d → Fin d → Fin k := fun i ↦ Function.update x i ⟨0, by omega⟩
  have hfinj : Injective f := fun i j hEq ↦ by
    by_contra hne
    have hval := congrArg Fin.val (congrFun hEq j)
    simp only [f, x, Function.update_self, Function.update_of_ne (Ne.symm hne),
      Fin.val_mk] at hval
    omega
  have hadj : ∀ i : Fin d, f i ∈ (gridDigraph d k).inNeighborSet x := fun i ↦
    ⟨i, by simp [f, x], fun j hj ↦ by simp [f, hj]⟩
  have hle : d ≤ (gridDigraph d k).inDegree x := by
    rw [inDegree_def]
    calc
      d = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ ((gridDigraph d k).inNeighborSet x).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.mpr hadj) (Set.toFinite _)
  exact hle.trans ((gridDigraph d k).inDegree_le_maxInDegree x)

/-- For `2 ≤ k`, the maximum outdegree of `gridDigraph d k` equals `d`. -/
theorem maxOutDegree_gridDigraph_eq (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (gridDigraph d k).maxOutDegree = d := by
  rw [← maxInDegree_reverse, ← (gridDigraphReverseIso d k).maxInDegree_eq]
  exact maxInDegree_gridDigraph_eq d hk

/-- For `k ≤ 1`, `gridDigraph d k` is empty (`⊥`). -/
theorem gridDigraph_eq_bot_of_le_one (d : ℕ) {k : ℕ} (hk : k ≤ 1) : gridDigraph d k = ⊥ := by
  ext x y; simp only [gridDigraph_adj, bot_adj, iff_false, not_exists, not_and]
  intro i hyi _; have := (y i).isLt; omega

/-- The grid digraph `gridDigraph d k` has at least one arc if and only if `1 ≤ d ∧ 2 ≤ k`. -/
theorem gridDigraph_ne_bot_iff {d k : ℕ} : gridDigraph d k ≠ ⊥ ↔ 1 ≤ d ∧ 2 ≤ k := by
  constructor
  · intro hne; by_contra hnot
    rw [ne_eq, ← arcCount_eq_zero_iff, ← ne_eq, ← Nat.pos_iff_ne_zero, arcCount_pos_iff] at hne
    obtain ⟨x, y, i, hyi, _⟩ := hne
    have hlt : (y i : ℕ) < k := (y i).isLt
    exact hnot ⟨Nat.succ_le_of_lt i.pos, by omega⟩
  · rintro ⟨hd, hk⟩ hbot
    let x : Fin d → Fin k := fun _ ↦ ⟨0, by omega⟩
    let i₀ : Fin d := ⟨0, hd⟩
    let y : Fin d → Fin k := Function.update x i₀ ⟨1, hk⟩
    have hadj : (gridDigraph d k).Adj x y := ⟨i₀, by simp [x, y], fun j hj ↦ by simp [y, hj]⟩
    rw [hbot] at hadj; exact hadj

/-- The $d$-dimensional oriented hypercube digraph `orientedHypercube d` on `Fin d → Bool`,
directing every edge of `SimpleGraph.hypercubeGraph d` from `false` to `true`. -/
def orientedHypercube (d : ℕ) : Digraph (Fin d → Bool) where
  Adj x y := ∃ i : Fin d, x i = false ∧ y i = true ∧ ∀ j, j ≠ i → y j = x j

lemma orientedHypercube_def (d : ℕ) :
    orientedHypercube d =
      ⟨fun x y ↦ ∃ i : Fin d, x i = false ∧ y i = true ∧ ∀ j, j ≠ i → y j = x j⟩ := rfl

@[simp, grind =] theorem orientedHypercube_adj (d : ℕ) (x y : Fin d → Bool) :
    (orientedHypercube d).Adj x y ↔
      ∃ i : Fin d, x i = false ∧ y i = true ∧ ∀ j, j ≠ i → y j = x j := .rfl

/-- Decidable adjacency instance for `Digraph.orientedHypercube`. -/
instance instDecidableRelOrientedHypercubeAdj (d : ℕ) :
    DecidableRel (orientedHypercube d).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ i : Fin d, x i = false ∧ y i = true ∧ ∀ j, j ≠ i → y j = x j))

/-- Canonical isomorphism identifying `orientedHypercube d` with `gridDigraph d 2`. -/
def orientedHypercubeIsoGridDigraphTwo (d : ℕ) :
    (orientedHypercube d).Iso (gridDigraph d 2) where
  toEquiv := Equiv.arrowCongr (Equiv.refl (Fin d)) finTwoEquiv.symm
  map_rel_iff' {x y} := by
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, comp_apply,
      gridDigraph_adj, orientedHypercube_adj]
    refine ⟨fun ⟨i, hyi, heq⟩ ↦
      ⟨i, ?_, ?_, fun j hj ↦ finTwoEquiv.symm.injective (heq j hj)⟩,
      fun ⟨i, hxi, hyi, heq⟩ ↦
        ⟨i, by simp [hxi, hyi, finTwoEquiv], fun j hj ↦ congrArg _ (heq j hj)⟩⟩
    · cases hxi : x i <;> cases hyi' : y i <;> simp_all [finTwoEquiv]
    · cases hxi : x i <;> cases hyi' : y i <;> simp_all [finTwoEquiv]

@[simp] theorem orientedHypercubeIsoGridDigraphTwo_apply (d : ℕ) (x : Fin d → Bool) :
    orientedHypercubeIsoGridDigraphTwo d x = fun i ↦ finTwoEquiv.symm (x i) := rfl

@[simp] theorem orientedHypercubeIsoGridDigraphTwo_symm_apply (d : ℕ) (y : Fin d → Fin 2) :
    (orientedHypercubeIsoGridDigraphTwo d).symm y = fun i ↦ finTwoEquiv (y i) := rfl

/-- The inclusive underlying simple graph of `orientedHypercube d` is
`SimpleGraph.hypercubeGraph d`. -/
theorem toSimpleGraphInclusive_orientedHypercube (d : ℕ) :
    (orientedHypercube d).toSimpleGraphInclusive = SimpleGraph.hypercubeGraph d := by
  ext x y
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, orientedHypercube_adj,
    SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨_, ⟨i, hxi, hyi, heq⟩ | ⟨i, hyi, hxi, heq⟩⟩
    · exact ⟨i, by simp [hxi, hyi], fun j hj ↦ (heq j hj).symm⟩
    · exact ⟨i, by simp [hxi, hyi], fun j hj ↦ heq j hj⟩
  · rintro ⟨i, hne, heq⟩; refine ⟨fun hEq ↦ hne (congrFun hEq i), ?_⟩
    cases hxi : x i <;> cases hyi : y i
    · exact absurd (hxi.trans hyi.symm) hne
    · exact .inl ⟨i, hxi, hyi, fun j hj ↦ (heq j hj).symm⟩
    · exact .inr ⟨i, hyi, hxi, fun j hj ↦ heq j hj⟩
    · exact absurd (hxi.trans hyi.symm) hne

/-- The Hamming-weight layers `hypercubeLayer d i` of `Fin d → Bool`. -/
def hypercubeLayer (d : ℕ) : Fin (d + 1) → Set (Fin d → Bool) :=
  fun i ↦ {x : Fin d → Bool | #{j : Fin d | x j = true} = i.val}

lemma hypercubeLayer_def (d : ℕ) (i : Fin (d + 1)) :
    hypercubeLayer d i = {x : Fin d → Bool | #{j : Fin d | x j = true} = i.val} := rfl

@[simp, grind =] theorem mem_hypercubeLayer_iff {d : ℕ} {i : Fin (d + 1)} {x : Fin d → Bool} :
    x ∈ hypercubeLayer d i ↔ #{j : Fin d | x j = true} = i.val := .rfl

/-- The Hamming-weight partition `hypercubeLayer d` makes `orientedHypercube d` a graded digraph.
-/
theorem isGradedWith_orientedHypercube (d : ℕ) :
    (orientedHypercube d).IsGradedWith (hypercubeLayer d) := by
  have hcard_le : ∀ x : Fin d → Bool, #{j : Fin d | x j = true} ≤ d := fun x ↦
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)
  refine ⟨fun i j hne ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hne (Fin.ext (hxi.symm.trans hxj)),
    Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr
      ⟨⟨#{j : Fin d | x j = true}, Nat.lt_succ_of_le (hcard_le x)⟩, rfl⟩,
    fun x y ⟨i, hxi, hyi, heq⟩ ↦ ?_⟩
  have hfilter : (Finset.univ.filter fun j : Fin d ↦ y j = true) =
      insert i (Finset.univ.filter fun j : Fin d ↦ x j = true) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hyi]
    · simp [heq j hji, hji]
  have hnot : i ∉ Finset.univ.filter fun j : Fin d ↦ x j = true := by simp [hxi]
  have hstep : #{j : Fin d | y j = true} = #{j : Fin d | x j = true} + 1 := by
    rw [hfilter, Finset.card_insert_of_notMem hnot, add_comm]
  have hy_lt : #{j : Fin d | y j = true} < d + 1 := Nat.lt_succ_of_le (hcard_le y)
  have hx_lt : #{j : Fin d | x j = true} < d + 1 := by omega
  exact ⟨⟨#{j : Fin d | x j = true}, hx_lt⟩, hstep ▸ hy_lt, rfl, hstep⟩

/-- Every oriented hypercube `orientedHypercube d` is graded. -/
theorem isGraded_orientedHypercube (d : ℕ) : (orientedHypercube d).IsGraded :=
  ⟨d + 1, hypercubeLayer d, isGradedWith_orientedHypercube d⟩

/-- Every oriented hypercube `orientedHypercube d` is acyclic. -/
theorem isAcyclic_orientedHypercube (d : ℕ) : (orientedHypercube d).IsAcyclic :=
  (isGraded_orientedHypercube d).isAcyclic

/-- `orientedHypercube d` is an orientation of `SimpleGraph.hypercubeGraph d`. -/
theorem isOrientationOf_orientedHypercube (d : ℕ) :
    (orientedHypercube d).IsOrientationOf (SimpleGraph.hypercubeGraph d) :=
  ⟨(isGraded_orientedHypercube d).isOriented, toSimpleGraphInclusive_orientedHypercube d⟩

/-- Exact cardinality of the `i`-th Hamming-weight layer:
`(hypercubeLayer d i).ncard = d.choose i.1`. -/
theorem ncard_hypercubeLayer (d : ℕ) (i : Fin (d + 1)) :
    (hypercubeLayer d i).ncard = d.choose i.val := by
  have hset : hypercubeLayer d i =
      (TauCeti.hammingSphere (fun _ : Fin d ↦ false) i.val : Set (Fin d → Bool)) := by
    ext x
    have hfilt : (Finset.univ.filter fun j : Fin d ↦ x j = true) =
        Finset.univ.filter fun j : Fin d ↦ false ≠ x j := by
      ext j; cases x j <;> simp
    simp only [mem_hypercubeLayer_iff, Finset.mem_coe, TauCeti.mem_hammingSphere, hammingDist]
    rw [hfilt]
  rw [hset, Set.ncard_coe_finset, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
  simp

/-- Exact indegree formula in `orientedHypercube d`: `inDegree x = #{j | x j = true}`. -/
theorem inDegree_orientedHypercube (d : ℕ) (x : Fin d → Bool) :
    (orientedHypercube d).inDegree x = #{j : Fin d | x j = true} := by
  classical
  rw [inDegree_eq_card_filter]
  refine Finset.card_bij
    (fun u hu ↦ Classical.choose ((orientedHypercube_adj d u x).mp (Finset.mem_filter.mp hu).2))
    (fun u hu ↦ by
      have hx := (Classical.choose_spec
        ((orientedHypercube_adj d u x).mp (Finset.mem_filter.mp hu).2)).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    (fun u₁ hu₁ u₂ hu₂ hEq ↦ by
      have h1 := Classical.choose_spec
        ((orientedHypercube_adj d u₁ x).mp (Finset.mem_filter.mp hu₁).2)
      have h2 := Classical.choose_spec
        ((orientedHypercube_adj d u₂ x).mp (Finset.mem_filter.mp hu₂).2)
      set i := Classical.choose ((orientedHypercube_adj d u₂ x).mp (Finset.mem_filter.mp hu₂).2)
      have h1f : u₁ i = false := hEq ▸ h1.1
      have h1rest : ∀ j, j ≠ i → x j = u₁ j := hEq ▸ h1.2.2
      ext j; by_cases hj : j = i
      · subst hj; exact h1f.trans h2.1.symm
      · exact (h1rest j hj).symm.trans (h2.2.2 j hj))
    (fun i hi ↦ by
      have hxi : x i = true := (Finset.mem_filter.mp hi).2
      let u : Fin d → Bool := Function.update x i false
      have hadj : (orientedHypercube d).Adj u x :=
        ⟨i, by simp [u], hxi, fun j hj ↦ by simp [u, hj]⟩
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have hspec := Classical.choose_spec ((orientedHypercube_adj d u x).mp hadj)
      by_contra hne
      have hxu := hspec.2.2 i (Ne.symm hne)
      simp [u, hxi] at hxu)

/-- Exact outdegree formula in `orientedHypercube d`: `outDegree x = #{j | x j = false}`. -/
theorem outDegree_orientedHypercube (d : ℕ) (x : Fin d → Bool) :
    (orientedHypercube d).outDegree x = #{j : Fin d | x j = false} := by
  classical
  have hsum : (orientedHypercube d).outDegree x + (orientedHypercube d).inDegree x = d := by
    rw [(isOrientationOf_orientedHypercube d).outDegree_add_inDegree x,
      SimpleGraph.degree_hypercubeGraph]
  have hpart : #{j : Fin d | x j = false} + #{j : Fin d | x j = true} = d := by
    have hnot : (Finset.univ.filter fun j : Fin d ↦ x j = true) =
        Finset.univ.filter fun j : Fin d ↦ ¬ (x j = false) := by ext j; simp
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  rw [inDegree_orientedHypercube] at hsum; omega

/-- Exact consecutive-layer maximum indegree in `orientedHypercube d`. -/
theorem layerMaxInDegree_orientedHypercube_eq (d i : ℕ) :
    (orientedHypercube d).layerMaxInDegree (hypercubeLayer d) i = if i < d then i + 1 else 0 := by
  classical
  have hg := isGradedWith_orientedHypercube d
  split_ifs with hi
  · have hi' : i + 1 < d + 1 := Nat.succ_lt_succ hi
    refine le_antisymm ?_ ?_
    · rw [layerMaxInDegree_eq_maxInDegree _ _ hi', maxInDegree_le_iff]
      rintro ⟨v, hv⟩
      have hle : ((orientedHypercube d).induce _).inDegree ⟨v, hv⟩ ≤
          (orientedHypercube d).inDegree v := by
        rw [inDegree_def, inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact induce_adj.mp hu)
          (Set.toFinite _)
      refine hle.trans ?_
      rw [inDegree_orientedHypercube]
      rcases hv with hv0 | hv1
      · rw [mem_hypercubeLayer_iff] at hv0; dsimp at hv0; omega
      · rw [mem_hypercubeLayer_iff] at hv1; dsimp at hv1; omega
    · let x : Fin d → Bool := fun j ↦ decide (j.val < i + 1)
      have hx : x ∈ hypercubeLayer d ⟨i + 1, hi'⟩ := by
        rw [mem_hypercubeLayer_iff]; dsimp
        have hcard : #{j : Fin d | x j = true} = #(Finset.range (i + 1)) :=
          Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, x,
              decide_eq_true_eq] at hj; exact Finset.mem_range.mpr hj)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hi⟩,
              by simp [x, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)], rfl⟩)
        rw [hcard, Finset.card_range]
      calc
        i + 1 = (orientedHypercube d).inDegree x := by
          rw [inDegree_orientedHypercube]; exact (mem_hypercubeLayer_iff.mp hx).symm
        _ ≤ (orientedHypercube d).layerMaxInDegree (hypercubeLayer d) i :=
          hg.inDegree_le_layerMaxInDegree hi' hx
  · exact layerMaxInDegree_eq_zero_of_le _ _ (by omega)

/-- Upper bound `(orientedHypercube d).layerMaxInDegree (hypercubeLayer d) i ≤ i + 1`. -/
theorem layerMaxInDegree_orientedHypercube_le (d i : ℕ) :
    (orientedHypercube d).layerMaxInDegree (hypercubeLayer d) i ≤ i + 1 := by
  rw [layerMaxInDegree_orientedHypercube_eq]; split_ifs <;> omega

/-- The maximum indegree of `orientedHypercube d` equals `d`. -/
@[simp] theorem maxInDegree_orientedHypercube (d : ℕ) : (orientedHypercube d).maxInDegree = d := by
  rw [← (orientedHypercubeIsoGridDigraphTwo d).maxInDegree_eq]
  exact maxInDegree_gridDigraph_eq d le_rfl

/-- The maximum outdegree of `orientedHypercube d` equals `d`. -/
@[simp] theorem maxOutDegree_orientedHypercube (d : ℕ) :
    (orientedHypercube d).maxOutDegree = d := by
  rw [← (orientedHypercubeIsoGridDigraphTwo d).maxOutDegree_eq]
  exact maxOutDegree_gridDigraph_eq d le_rfl

/-- The maximum total degree of `orientedHypercube d` equals `d`. -/
@[simp] theorem maxTotalDegree_orientedHypercube (d : ℕ) :
    (orientedHypercube d).maxTotalDegree = d := by
  classical
  rw [(isGraded_orientedHypercube d).isOriented.maxTotalDegree_eq_maxDegree_toSimpleGraphInclusive,
    toSimpleGraphInclusive_orientedHypercube]
  convert SimpleGraph.maxDegree_hypercubeGraph d

/-- `orientedHypercube d` has at least one arc if and only if `1 ≤ d`. -/
theorem orientedHypercube_ne_bot_iff {d : ℕ} : orientedHypercube d ≠ ⊥ ↔ 1 ≤ d := by
  rw [ne_bot_iff_one_le_maxInDegree, maxInDegree_orientedHypercube]

end GridAndHypercube

/-! ### 5. Nontrivial Positive and Negative Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- The directed 2-arc path `0 → 1 → 2` on `Fin 3` is non-empty and graded. -/
theorem exists_fin_three_ne_bot_and_isGraded :
    ∃ D : Digraph (Fin 3), D ≠ ⊥ ∧ D.IsGraded := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  refine ⟨D, fun h ↦ ?_, isGraded_iff_exists_level.mpr ⟨3, id, fun _ _ h ↦ h.symm⟩⟩
  have hadj : D.Adj 0 1 := rfl; rw [h] at hadj; exact hadj

/-- The transitive 3-tournament on `Fin 3` is acyclic yet not graded. -/
theorem exists_fin_three_isAcyclic_and_not_isGraded :
    ∃ D : Digraph (Fin 3), D.IsAcyclic ∧ ¬ D.IsGraded := by
  let D : Digraph (Fin 3) := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  refine ⟨D, (isTournament_ofLinearOrder _).isTrans_iff_irrefl_transGen.mp
    (isTrans_ofLinearOrder _), fun hg ↦ ?_⟩
  obtain ⟨h, ℓ, hstep⟩ := isGraded_iff_exists_level.mp hg
  have h01 := hstep (ofLinearOrder_adj _ 0 1 |>.mpr (by decide))
  have h12 := hstep (ofLinearOrder_adj _ 1 2 |>.mpr (by decide))
  have h02 := hstep (ofLinearOrder_adj _ 0 2 |>.mpr (by decide))
  omega

/-- The cyclic 3-tournament `cycTournamentFinThree` is neither acyclic nor graded. -/
theorem not_isAcyclic_and_not_isGraded_cycTournamentFinThree :
    ¬ cycTournamentFinThree.IsAcyclic ∧ ¬ cycTournamentFinThree.IsGraded := by
  have hnot_acyc : ¬ cycTournamentFinThree.IsAcyclic := fun h ↦
    h 0 (((TransGen.single (show cycTournamentFinThree.Adj 0 1 from by decide)).tail
      (show cycTournamentFinThree.Adj 1 2 from by decide)).tail
      (show cycTournamentFinThree.Adj 2 0 from by decide))
  exact ⟨hnot_acyc, fun hg ↦ hnot_acyc hg.isAcyclic⟩

/-- On `Fin 2`, `singleArc` is non-empty and graded, whereas `⊤` is not graded. -/
theorem exists_fin_two_isGraded_and_not_isGraded :
    (singleArc ≠ ⊥ ∧ singleArc.IsGraded) ∧ ¬ (⊤ : Digraph (Fin 2)).IsGraded := by
  refine ⟨⟨fun h ↦ ?_, isGraded_iff_exists_level.mpr ⟨2, id, ?_⟩⟩,
    fun hg ↦ hg.isAcyclic 0 (TransGen.single trivial)⟩
  · have hadj : singleArc.Adj 0 1 := ⟨rfl, rfl⟩; rw [h] at hadj; exact hadj
  · rintro _ _ ⟨rfl, rfl⟩; rfl

/-- The 1-dimensional oriented hypercube is non-empty, whereas the 0-dimensional hypercube and
`gridDigraph 2 1` are empty. -/
theorem orientedHypercube_one_ne_bot_and_empty_witnesses :
    orientedHypercube 1 ≠ ⊥ ∧ orientedHypercube 0 = ⊥ ∧ gridDigraph 2 1 = ⊥ :=
  ⟨orientedHypercube_ne_bot_iff.mpr le_rfl,
    not_ne_iff.mp (mt orientedHypercube_ne_bot_iff.mp (by omega)),
    gridDigraph_eq_bot_of_le_one 2 le_rfl⟩

end Witnesses

end Digraph

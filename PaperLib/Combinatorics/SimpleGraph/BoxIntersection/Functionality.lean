module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian

/-!
# Twins, Graph Functionality, and Symmetric Difference

General twin vertices, vertex and hereditary graph functionality, distinguishing sets, pairwise
and hereditary symmetric difference on `SimpleGraph`, invariance/monotonicity and degree/degeneracy
bounds, `GraphClass` boundedness predicates, and hereditary-class criteria.

## Main declarations

- **Twins & functionality**: `PaperLib.SimpleGraph.AreWeakTwins`,
  `PaperLib.SimpleGraph.areWeakTwins_iff_forall_ne`,
  `PaperLib.SimpleGraph.areWeakTwins_iff_closedNeighborSet`,
  `PaperLib.SimpleGraph.areWeakTwins_iff_areTrueTwins_or_areFalseTwins`,
  `PaperLib.SimpleGraph.areTrueTwins_iff_closedNeighborSet_eq_of_ne`,
  `PaperLib.SimpleGraph.areFalseTwins_iff_neighborSet_eq`,
  `PaperLib.SimpleGraph.not_areTrueTwins_and_areFalseTwins`,
  `PaperLib.SimpleGraph.IsVertexFunctionOf`, `PaperLib.SimpleGraph.IsVertexFunctionOfSet`,
  `PaperLib.SimpleGraph.isVertexFunctionOf_iff_isVertexFunctionOfSet_range`,
  `PaperLib.SimpleGraph.isVertexFunctionOfSet_iff_exists_boolFun`,
  `PaperLib.SimpleGraph.vertexFunctionality`,
  `PaperLib.SimpleGraph.vertexFunctionality_eq_sInf_ncard`, `PaperLib.SimpleGraph.functionality`,
  `PaperLib.SimpleGraph.functionality_le_iff`, `PaperLib.SimpleGraph.functionality_eq_sup_inf`.
- **Symmetric difference, bounds & classes**: `PaperLib.SimpleGraph.distinguishingSet`,
  `PaperLib.SimpleGraph.distinguishingSet_eq_symmDiff_neighborSet_sdiff`,
  `PaperLib.SimpleGraph.distinguishingSet_eq_symmDiff_closedNeighborSet_sdiff`,
  `PaperLib.SimpleGraph.distinguishingSet_induce_image`,
  `PaperLib.SimpleGraph.distinguishingSet_compl`, `PaperLib.SimpleGraph.vertexSymmDiff`,
  `PaperLib.SimpleGraph.vertexSymmDiff_induce_le`, `PaperLib.SimpleGraph.symmDiffParam`,
  `PaperLib.SimpleGraph.symmDiffParam_le_iff`,
  `PaperLib.SimpleGraph.vertexFunctionality_le_min_degree`,
  `PaperLib.SimpleGraph.functionality_le_natCard_sub_one_div_two`,
  `PaperLib.SimpleGraph.functionality_le_degeneracy`,
  `PaperLib.SimpleGraph.functionality_le_symmDiffParam_add_one`,
  `PaperLib.SimpleGraph.GraphClass.HasBoundedFunctionality`,
  `PaperLib.SimpleGraph.GraphClass.HasBoundedSymmDiff`,
  `PaperLib.SimpleGraph.GraphClass.HasBoundedDegeneracy`,
  `PaperLib.SimpleGraph.IsHereditaryGraphClass.functionality_le_forall_iff`,
  `PaperLib.SimpleGraph.IsHereditaryGraphClass.symmDiffParam_le_forall_iff`.

## References

- R. Diestel, *Graph Theory*, Springer, 2025, DOI:10.1007/978-3-662-70107-2.
- B. Alecu, A. Atminas, and V. Lozin, *Graph functionality*, J. Combin. Theory Ser. B (2020),
  DOI:10.1016/j.jctb.2020.11.002.
- D. G. Corneil, H. Lerchs, and L. Stewart Burlingham, *Complement reducible graphs*, Discrete
  Appl. Math. (1981), DOI:10.1016/0166-218x(81)90013-5.
* Clément Dallard, Vadim Lozin, Martin Milanič, Kenny Štorgel, Viktor Zamaraev, *Functionality
  of box intersection graphs*, arXiv:2301.09493 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. General Twins -/

section Twins

variable {V W : Type*}

private lemma mem_neighborSet_sdiff_singleton {G : SimpleGraph V} {x y z : V} :
    z ∈ G.neighborSet x \ {y} ↔ z ≠ x ∧ z ≠ y ∧ G.Adj x z :=
  ⟨fun ⟨hx, hy⟩ ↦ ⟨(G.ne_of_adj hx).symm, hy, hx⟩, fun ⟨_, hy, hx⟩ ↦ ⟨hx, hy⟩⟩

private lemma mem_closedNeighborSet_sdiff_pair {G : SimpleGraph V} {x y z : V} :
    z ∈ G.closedNeighborSet x \ {x, y} ↔ z ≠ x ∧ z ≠ y ∧ G.Adj x z := by
  simp only [Set.mem_sdiff, mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or]
  tauto

/-- Vertices `x` and `y` of `G` are **weak twins** if
$N(x) \setminus \{y\} = N(y) \setminus \{x\}$. -/
@[expose] def AreWeakTwins (G : SimpleGraph V) (x y : V) : Prop :=
  G.neighborSet x \ {y} = G.neighborSet y \ {x}

theorem areWeakTwins_def (G : SimpleGraph V) (x y : V) :
    AreWeakTwins G x y = (G.neighborSet x \ {y} = G.neighborSet y \ {x}) := rfl

@[simp, grind =] theorem areWeakTwins_iff {G : SimpleGraph V} {x y : V} :
    AreWeakTwins G x y ↔ G.neighborSet x \ {y} = G.neighborSet y \ {x} := Iff.rfl

/-- `PaperLib.SimpleGraph.AreWeakTwins` is symmetric. -/
theorem AreWeakTwins.symm {G : SimpleGraph V} {x y : V} (h : AreWeakTwins G x y) :
    AreWeakTwins G y x :=
  Eq.symm h

/-- Symmetry equivalence for `PaperLib.SimpleGraph.AreWeakTwins`. -/
theorem areWeakTwins_comm {G : SimpleGraph V} {x y : V} :
    AreWeakTwins G x y ↔ AreWeakTwins G y x :=
  ⟨AreWeakTwins.symm, AreWeakTwins.symm⟩

/-- Every vertex is a weak twin of itself (`by simp` also closes `AreWeakTwins G x x`). -/
@[refl] theorem areWeakTwins_self (G : SimpleGraph V) (x : V) : AreWeakTwins G x x := rfl

/-- Outside-vertex characterization: `x` and `y` are weak twins iff every `z ∉ {x, y}` has
`G.Adj x z ↔ G.Adj y z`. -/
theorem areWeakTwins_iff_forall_ne {G : SimpleGraph V} {x y : V} :
    AreWeakTwins G x y ↔ ∀ z : V, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z) := by
  rw [areWeakTwins_iff, Set.ext_iff]
  simp only [mem_neighborSet_sdiff_singleton]
  exact ⟨fun h z hzx hzy ↦ by simpa [hzx, hzy] using h z,
    fun h z ↦ by by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, h]⟩

/-- Closed-neighborhood characterization: $N[x] \setminus \{x, y\} = N[y] \setminus \{x, y\}$. -/
theorem areWeakTwins_iff_closedNeighborSet {G : SimpleGraph V} {x y : V} :
    AreWeakTwins G x y ↔ G.closedNeighborSet x \ {x, y} = G.closedNeighborSet y \ {x, y} := by
  rw [areWeakTwins_iff, show G.closedNeighborSet y \ {x, y} = G.closedNeighborSet y \ {y, x} by
    rw [Set.pair_comm]]
  simp only [Set.ext_iff, mem_neighborSet_sdiff_singleton, mem_closedNeighborSet_sdiff_pair]

/-- Two vertices `x` and `y` are weak twins in `G` iff they are true twins or false twins. -/
theorem areWeakTwins_iff_areTrueTwins_or_areFalseTwins {G : SimpleGraph V} {x y : V} :
    AreWeakTwins G x y ↔ G.AreTrueTwins x y ∨ G.AreFalseTwins x y := by
  rw [areWeakTwins_iff_forall_ne, areTrueTwins_iff, areFalseTwins_iff]
  by_cases hadj : G.Adj x y
  · simp [hadj]
  · simp only [hadj, false_and, not_false_eq_true, true_and, false_or]
    refine ⟨fun h w ↦ ?_, fun h z _ _ ↦ h z⟩
    rcases eq_or_ne w x with rfl | hwx
    · have hnyx : ¬ G.Adj y w := fun hyx ↦ hadj hyx.symm
      simp [hnyx]
    · rcases eq_or_ne w y with rfl | hwy
      · simp [hadj]
      · exact h w hwx hwy

/-- Distinct vertices `x ≠ y` are true twins iff `G.closedNeighborSet x = G.closedNeighborSet y`. -/
theorem areTrueTwins_iff_closedNeighborSet_eq_of_ne {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    G.AreTrueTwins x y ↔ G.closedNeighborSet x = G.closedNeighborSet y := by
  rw [areTrueTwins_iff, Set.ext_iff]
  refine ⟨fun ⟨hadj, h⟩ z ↦ ?_, fun h ↦ ⟨?_, fun w hwx hwy ↦ ?_⟩⟩
  · simp only [mem_closedNeighborSet]
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, hadj, hadj.symm, h]
  · have hy : y ∈ G.closedNeighborSet x := (h y).mpr (G.self_mem_closedNeighborSet y)
    exact ((G.mem_closedNeighborSet x y).mp hy).resolve_left hxy.symm
  · simpa [mem_closedNeighborSet, hwx, hwy] using h w

/-- Vertices `x` and `y` are false twins iff `G.neighborSet x = G.neighborSet y`. -/
theorem areFalseTwins_iff_neighborSet_eq {G : SimpleGraph V} {x y : V} :
    G.AreFalseTwins x y ↔ G.neighborSet x = G.neighborSet y := by
  rw [areFalseTwins_iff, Set.ext_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hadj ↦ G.loopless.irrefl y ((h y).mp hadj), h⟩⟩

/-- No pair of vertices can be both true twins and false twins. -/
theorem not_areTrueTwins_and_areFalseTwins {G : SimpleGraph V} {x y : V} :
    ¬ (G.AreTrueTwins x y ∧ G.AreFalseTwins x y) :=
  fun ⟨ht, hf⟩ ↦ hf.not_adj ht.adj

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.AreWeakTwins`. -/
theorem Iso.areWeakTwins_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {x y : V} :
    AreWeakTwins H (e x) (e y) ↔ AreWeakTwins G x y := by
  rw [areWeakTwins_iff_forall_ne, areWeakTwins_iff_forall_ne]
  refine ⟨fun h z hzx hzy ↦ ?_, fun h w hwx hwy ↦ ?_⟩
  · simpa [e.map_adj_iff] using h (e z) (e.injective.ne hzx) (e.injective.ne hzy)
  · rw [← e.apply_symm_apply w, e.map_adj_iff, e.map_adj_iff]
    exact h (e.symm w) (fun heq ↦ hwx (by simpa using congrArg e heq))
      (fun heq ↦ hwy (by simpa using congrArg e heq))

/-- Graph complementation preserves and reflects `PaperLib.SimpleGraph.AreWeakTwins`. -/
theorem areWeakTwins_compl_iff {G : SimpleGraph V} {x y : V} :
    AreWeakTwins Gᶜ x y ↔ AreWeakTwins G x y := by
  simp only [areWeakTwins_iff_forall_ne, compl_adj]
  exact forall_congr' fun z ↦ imp_congr_right fun hzx ↦ imp_congr_right fun hzy ↦
    by simp [Ne.symm hzx, Ne.symm hzy, not_iff_not]

end Twins

/-! ### 2. Vertex Functionality and Hereditary Graph Functionality -/

section Functionality

variable {V W : Type*}

/-- A vertex `y` is a **function of** `x : Fin k → V` in `G` if each `x i ≠ y` and a Boolean
function `f : (Fin k → Bool) → Bool` determines `G.Adj y z` for all `z ∉ {y} ∪ range x`. -/
@[expose] def IsVertexFunctionOf (G : SimpleGraph V) (y : V) {k : ℕ} (x : Fin k → V) : Prop :=
  (∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
    ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
      (∀ i, b i = true ↔ G.Adj z (x i)) → (G.Adj y z ↔ f b = true)

theorem isVertexFunctionOf_def (G : SimpleGraph V) (y : V) {k : ℕ} (x : Fin k → V) :
    IsVertexFunctionOf G y x =
      ((∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
        ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
          (∀ i, b i = true ↔ G.Adj z (x i)) → (G.Adj y z ↔ f b = true)) := rfl

@[grind =] theorem isVertexFunctionOf_iff {G : SimpleGraph V} {y : V} {k : ℕ}
    {x : Fin k → V} : IsVertexFunctionOf G y x ↔
      (∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool,
        ∀ (z : V) (b : Fin k → Bool), z ≠ y → (∀ i, z ≠ x i) →
          (∀ i, b i = true ↔ G.Adj z (x i)) → (G.Adj y z ↔ f b = true) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsVertexFunctionOf` via `decide` when `G.Adj` is
decidable. -/
theorem isVertexFunctionOf_iff_decide {G : SimpleGraph V} [DecidableRel G.Adj] {y : V} {k : ℕ}
    {x : Fin k → V} : IsVertexFunctionOf G y x ↔
      (∀ i, x i ≠ y) ∧ ∃ f : (Fin k → Bool) → Bool, ∀ z : V, z ≠ y → (∀ i, z ≠ x i) →
        (G.Adj y z ↔ f (fun i ↦ decide (G.Adj z (x i))) = true) := by
  rw [isVertexFunctionOf_iff]
  refine and_congr_right' ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun z hzy hzx ↦ hf z _ hzy hzx fun i ↦ by simp⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun z b hzy hzx hb ↦ ?_⟩⟩
  exact (funext fun i ↦ Bool.eq_iff_iff.mpr
    ((hb i).trans (decide_eq_true_iff (p := G.Adj z (x i))).symm) : b = _) ▸ hf z hzy hzx

/-- Combinatorial characterization of `PaperLib.SimpleGraph.IsVertexFunctionOf` via
undistinguished pairs. -/
theorem isVertexFunctionOf_iff_forall_undistinguished {G : SimpleGraph V} {y : V} {k : ℕ}
    {x : Fin k → V} : IsVertexFunctionOf G y x ↔ (∀ i, x i ≠ y) ∧
      ∀ z₁ z₂ : V, z₁ ≠ y → (∀ i, z₁ ≠ x i) → z₂ ≠ y → (∀ i, z₂ ≠ x i) →
        (∀ i, G.Adj z₁ (x i) ↔ G.Adj z₂ (x i)) → (G.Adj y z₁ ↔ G.Adj y z₂) := by
  classical
  rw [isVertexFunctionOf_iff_decide]
  refine and_congr_right' ⟨fun ⟨f, hf⟩ z₁ z₂ hz₁y hz₁x hz₂y hz₂x hund ↦ ?_, fun hund ↦ ?_⟩
  · have hfeq : (fun i ↦ decide (G.Adj z₁ (x i))) = fun i ↦ decide (G.Adj z₂ (x i)) :=
      funext fun i ↦ decide_eq_decide.mpr (hund i)
    rw [hf z₁ hz₁y hz₁x, hf z₂ hz₂y hz₂x, hfeq]
  · refine ⟨fun b ↦ decide (∃ w : V, w ≠ y ∧ (∀ i, w ≠ x i) ∧
        (fun i ↦ decide (G.Adj w (x i))) = b ∧ G.Adj y w), fun z hzy hzx ↦ ?_⟩
    rw [decide_eq_true_iff]
    exact ⟨fun hadj ↦ ⟨z, hzy, hzx, rfl, hadj⟩, fun ⟨w, hwy, hwx, hpat, hadj⟩ ↦
      (hund z w hzy hzx hwy hwx fun i ↦ decide_eq_decide.mp (congrFun hpat i).symm).mpr hadj⟩

/-- Set-level vertex functionality predicate: `y` is determined by `S : Set V` if `y ∉ S` and
outside vertices having the same neighborhood in `S` have the same adjacency to `y`. -/
@[expose] def IsVertexFunctionOfSet (G : SimpleGraph V) (y : V) (S : Set V) : Prop :=
  y ∉ S ∧ ∀ z₁ z₂ : V, z₁ ≠ y → z₁ ∉ S → z₂ ≠ y → z₂ ∉ S →
    (∀ s ∈ S, G.Adj z₁ s ↔ G.Adj z₂ s) → (G.Adj y z₁ ↔ G.Adj y z₂)

theorem isVertexFunctionOfSet_def (G : SimpleGraph V) (y : V) (S : Set V) :
    IsVertexFunctionOfSet G y S = (y ∉ S ∧ ∀ z₁ z₂ : V, z₁ ≠ y → z₁ ∉ S → z₂ ≠ y → z₂ ∉ S →
      (∀ s ∈ S, G.Adj z₁ s ↔ G.Adj z₂ s) → (G.Adj y z₁ ↔ G.Adj y z₂)) := rfl

@[grind =] theorem isVertexFunctionOfSet_iff {G : SimpleGraph V} {y : V} {S : Set V} :
    IsVertexFunctionOfSet G y S ↔ y ∉ S ∧ ∀ z₁ z₂ : V, z₁ ≠ y → z₁ ∉ S → z₂ ≠ y → z₂ ∉ S →
      (∀ s ∈ S, G.Adj z₁ s ↔ G.Adj z₂ s) → (G.Adj y z₁ ↔ G.Adj y z₂) := Iff.rfl

/-- `IsVertexFunctionOf G y x` holds iff `IsVertexFunctionOfSet G y (Set.range x)`. -/
theorem isVertexFunctionOf_iff_isVertexFunctionOfSet_range {G : SimpleGraph V} {y : V} {k : ℕ}
    {x : Fin k → V} : IsVertexFunctionOf G y x ↔ IsVertexFunctionOfSet G y (Set.range x) := by
  rw [isVertexFunctionOf_iff_forall_undistinguished, isVertexFunctionOfSet_iff]
  refine ⟨fun ⟨hxy, hund⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ hxy i hi, fun z₁ z₂ hz₁y hz₁r hz₂y hz₂r hr ↦
    hund z₁ z₂ hz₁y (fun i h ↦ hz₁r ⟨i, h.symm⟩) hz₂y (fun i h ↦ hz₂r ⟨i, h.symm⟩)
      fun i ↦ hr (x i) ⟨i, rfl⟩⟩, fun ⟨hyr, hund⟩ ↦ ⟨fun i hi ↦ hyr ⟨i, hi⟩,
    fun z₁ z₂ hz₁y hz₁x hz₂y hz₂x hi ↦ hund z₁ z₂ hz₁y (fun ⟨i, h⟩ ↦ hz₁x i h.symm)
      hz₂y (fun ⟨i, h⟩ ↦ hz₂x i h.symm) fun s ⟨i, hs⟩ ↦ hs ▸ hi i⟩⟩

/-- Boolean-function characterization of `PaperLib.SimpleGraph.IsVertexFunctionOfSet`. -/
theorem isVertexFunctionOfSet_iff_exists_boolFun {G : SimpleGraph V} {y : V} {S : Set V} :
    IsVertexFunctionOfSet G y S ↔ y ∉ S ∧ ∃ g : (S → Bool) → Bool,
      ∀ (z : V) (b : S → Bool), z ≠ y → z ∉ S →
        (∀ s : S, b s = true ↔ G.Adj z s.val) → (G.Adj y z ↔ g b = true) := by
  classical
  rw [isVertexFunctionOfSet_iff]
  refine and_congr_right' ⟨fun hund ↦ ?_, fun ⟨g, hg⟩ z₁ z₂ hz₁y hz₁S hz₂y hz₂S hs ↦ ?_⟩
  · refine ⟨fun b ↦ decide (∃ w : V, w ≠ y ∧ w ∉ S ∧ (∀ s : S, b s = true ↔ G.Adj w s.val) ∧
        G.Adj y w), fun z b hzy hzS hb ↦ ?_⟩
    rw [decide_eq_true_iff]
    exact ⟨fun hadj ↦ ⟨z, hzy, hzS, hb, hadj⟩, fun ⟨w, hwy, hwS, hwb, hadjw⟩ ↦
      (hund z w hzy hzS hwy hwS fun s hs ↦ (hb ⟨s, hs⟩).symm.trans (hwb ⟨s, hs⟩)).mpr hadjw⟩
  · let b : S → Bool := fun s ↦ decide (G.Adj z₁ s.val)
    exact (hg z₁ b hz₁y hz₁S fun _ ↦ decide_eq_true_iff).trans
      (hg z₂ b hz₂y hz₂S fun s ↦ decide_eq_true_iff.trans (hs s.val s.property)).symm

/-- Upward monotonicity of `PaperLib.SimpleGraph.IsVertexFunctionOfSet` in subsets avoiding `y`. -/
theorem IsVertexFunctionOfSet.mono {G : SimpleGraph V} {y : V} {S T : Set V} (hST : S ⊆ T)
    (hyT : y ∉ T) (hS : IsVertexFunctionOfSet G y S) : IsVertexFunctionOfSet G y T :=
  ⟨hyT, fun z₁ z₂ hz₁y hz₁T hz₂y hz₂T hT ↦
    hS.2 z₁ z₂ hz₁y (fun h ↦ hz₁T (hST h)) hz₂y (fun h ↦ hz₂T (hST h)) fun s hs ↦ hT s (hST hs)⟩

/-- Every vertex `y` is a function of its open neighborhood `G.neighborSet y`. -/
theorem isVertexFunctionOfSet_neighborSet (G : SimpleGraph V) (y : V) :
    IsVertexFunctionOfSet G y (G.neighborSet y) :=
  ⟨G.loopless.irrefl y, fun _ _ _ hz₁ _ hz₂ _ ↦ ⟨fun h ↦ (hz₁ h).elim, fun h ↦ (hz₂ h).elim⟩⟩

/-- Every vertex `y` is a function of its non-neighbors `(G.closedNeighborSet y)ᶜ`. -/
theorem isVertexFunctionOfSet_compl_closedNeighborSet (G : SimpleGraph V) (y : V) :
    IsVertexFunctionOfSet G y (G.closedNeighborSet y)ᶜ := by
  refine ⟨fun hy ↦ hy (G.self_mem_closedNeighborSet y), fun z₁ z₂ hz₁y hz₁ hz₂y hz₂ _ ↦ ?_⟩
  have h1 := ((G.mem_closedNeighborSet y z₁).mp (Set.notMem_compl_iff.mp hz₁)).resolve_left hz₁y
  have h2 := ((G.mem_closedNeighborSet y z₂).mp (Set.notMem_compl_iff.mp hz₂)).resolve_left hz₂y
  exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- The **vertex functionality** $\mathrm{fun}_G(y)$ of `y` in `G`, defined as the least `k : ℕ`
such that `y` is a function of `k` vertices in `G`. -/
@[expose] noncomputable def vertexFunctionality (G : SimpleGraph V) (y : V) : ℕ :=
  sInf {k : ℕ | ∃ x : Fin k → V, IsVertexFunctionOf G y x}

theorem vertexFunctionality_def (G : SimpleGraph V) (y : V) :
    vertexFunctionality G y = sInf {k : ℕ | ∃ x : Fin k → V, IsVertexFunctionOf G y x} := rfl

/-- Any witness `IsVertexFunctionOf G y x` bounds `vertexFunctionality G y` above by `k`. -/
theorem IsVertexFunctionOf.vertexFunctionality_le {G : SimpleGraph V} {y : V} {k : ℕ}
    {x : Fin k → V} (h : IsVertexFunctionOf G y x) : vertexFunctionality G y ≤ k :=
  Nat.sInf_le ⟨x, h⟩

private lemma IsVertexFunctionOfSet.exists_isVertexFunctionOf_of_finite {G : SimpleGraph V}
    {y : V} {S : Set V} (hfin : S.Finite) (h : IsVertexFunctionOfSet G y S) :
    ∃ x : Fin S.ncard → V, IsVertexFunctionOf G y x := by
  have : Finite S := hfin.to_subtype
  let e : Fin S.ncard ≃ S :=
    (Fin.castOrderIso (Set.ncard_def S)).toEquiv.trans (Finite.equivFin S).symm
  refine ⟨fun i ↦ (e i).val, isVertexFunctionOf_iff_forall_undistinguished.mpr
    ⟨fun i hxy ↦ h.1 (hxy ▸ (e i).property), fun z₁ z₂ hz₁y hz₁x hz₂y hz₂x hund ↦ ?_⟩⟩
  refine h.2 z₁ z₂ hz₁y (fun hz ↦ hz₁x (e.symm ⟨z₁, hz⟩) (by simp))
    hz₂y (fun hz ↦ hz₂x (e.symm ⟨z₂, hz⟩) (by simp)) fun s hs ↦ ?_
  simpa using hund (e.symm ⟨s, hs⟩)

/-- On a finite vertex type, every vertex `y` is a function of some finite tuple of vertices. -/
theorem exists_isVertexFunctionOf_of_finite [Finite V] (G : SimpleGraph V) (y : V) :
    ∃ k : ℕ, ∃ x : Fin k → V, IsVertexFunctionOf G y x :=
  ⟨(G.neighborSet y).ncard,
    (isVertexFunctionOfSet_neighborSet G y).exists_isVertexFunctionOf_of_finite (Set.toFinite _)⟩

/-- On a finite vertex type, `vertexFunctionality G y` is attained by a tuple of that length. -/
theorem exists_isVertexFunctionOf_vertexFunctionality [Finite V] (G : SimpleGraph V) (y : V) :
    ∃ x : Fin (vertexFunctionality G y) → V, IsVertexFunctionOf G y x :=
  let ⟨k, hk⟩ := exists_isVertexFunctionOf_of_finite G y
  Nat.sInf_mem (s := {m : ℕ | ∃ x : Fin m → V, IsVertexFunctionOf G y x}) ⟨k, hk⟩

/-- If `IsVertexFunctionOfSet G y S` on finite `V`, then `vertexFunctionality G y ≤ S.ncard`. -/
theorem IsVertexFunctionOfSet.vertexFunctionality_le [Finite V] {G : SimpleGraph V} {y : V}
    {S : Set V} (h : IsVertexFunctionOfSet G y S) : vertexFunctionality G y ≤ S.ncard :=
  (h.exists_isVertexFunctionOf_of_finite (Set.toFinite S)).choose_spec.vertexFunctionality_le

/-- On finite `V`, `vertexFunctionality G y` is the minimum size of `S` determining `y`. -/
theorem vertexFunctionality_eq_sInf_ncard [Finite V] (G : SimpleGraph V) (y : V) :
    vertexFunctionality G y =
      sInf {m : ℕ | ∃ S : Set V, IsVertexFunctionOfSet G y S ∧ S.ncard = m} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem
      (s := {m : ℕ | ∃ S : Set V, IsVertexFunctionOfSet G y S ∧ S.ncard = m})
      ⟨_, G.neighborSet y, isVertexFunctionOfSet_neighborSet G y, rfl⟩
    exact hS.vertexFunctionality_le.trans_eq hcard
  · obtain ⟨x, hx⟩ := exists_isVertexFunctionOf_vertexFunctionality G y
    have hsInf : sInf {m : ℕ | ∃ S : Set V, IsVertexFunctionOfSet G y S ∧ S.ncard = m} ≤
        (Set.range x).ncard :=
      Nat.sInf_le ⟨Set.range x, isVertexFunctionOf_iff_isVertexFunctionOfSet_range.mp hx, rfl⟩
    refine hsInf.trans ?_
    rw [Set.ncard_def]
    exact (Nat.card_le_card_of_surjective (Set.rangeFactorization x)
      Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

/-- On finite `V`, `vertexFunctionality G y ≤ k` iff some `m ≤ k` tuple determines `y`. -/
theorem vertexFunctionality_le_iff_exists_le [Finite V] {G : SimpleGraph V} {y : V} {k : ℕ} :
    vertexFunctionality G y ≤ k ↔
      ∃ (m : ℕ) (x : Fin m → V), m ≤ k ∧ IsVertexFunctionOf G y x :=
  ⟨fun h ↦ let ⟨x, hx⟩ := exists_isVertexFunctionOf_vertexFunctionality G y
    ⟨vertexFunctionality G y, x, h, hx⟩, fun ⟨_, _, hmk, hx⟩ ↦ hx.vertexFunctionality_le.trans hmk⟩

/-- On finite nontrivial `V`, `vertexFunctionality G y ≤ k` gives a `k`-tuple witness. -/
theorem exists_isVertexFunctionOf_of_vertexFunctionality_le [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {y : V} {k : ℕ} (h : vertexFunctionality G y ≤ k) :
    ∃ x : Fin k → V, IsVertexFunctionOf G y x := by
  obtain ⟨m, x₀, hmk, hx₀⟩ := vertexFunctionality_le_iff_exists_le.mp h
  obtain ⟨v₀, hv₀⟩ := exists_ne y
  obtain ⟨hx₀_ne, hx₀_und⟩ := isVertexFunctionOf_iff_forall_undistinguished.mp hx₀
  refine ⟨fun i ↦ if hi : i.val < m then x₀ ⟨i.val, hi⟩ else v₀,
    isVertexFunctionOf_iff_forall_undistinguished.mpr ⟨fun i ↦ ?_,
      fun z₁ z₂ hz₁y hz₁x hz₂y hz₂x hund ↦ ?_⟩⟩
  · split_ifs with hi
    exacts [hx₀_ne ⟨i.val, hi⟩, hv₀]
  · exact hx₀_und z₁ z₂ hz₁y (fun j ↦ by simpa [j.isLt] using hz₁x ⟨j.val, j.isLt.trans_le hmk⟩)
      hz₂y (fun j ↦ by simpa [j.isLt] using hz₂x ⟨j.val, j.isLt.trans_le hmk⟩)
      (fun j ↦ by simpa [j.isLt] using hund ⟨j.val, j.isLt.trans_le hmk⟩)

private lemma Iso.isVertexFunctionOf_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {y : V} {k : ℕ} {x : Fin k → V} (h : IsVertexFunctionOf G y x) :
    IsVertexFunctionOf H (e y) (e ∘ x) := by
  rw [isVertexFunctionOf_iff_forall_undistinguished] at h ⊢
  refine ⟨fun i ↦ e.injective.ne (h.1 i), fun w₁ w₂ hw₁y hw₁x hw₂y hw₂x hu ↦ ?_⟩
  rw [← e.apply_symm_apply w₁, ← e.apply_symm_apply w₂, e.map_adj_iff, e.map_adj_iff]
  exact h.2 (e.symm w₁) (e.symm w₂) (fun heq ↦ hw₁y (by simpa using congrArg e heq))
    (fun i heq ↦ hw₁x i (by simpa using congrArg e heq))
    (fun heq ↦ hw₂y (by simpa using congrArg e heq))
    (fun i heq ↦ hw₂x i (by simpa using congrArg e heq)) fun i ↦ by
      rw [← e.map_adj_iff, ← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      exact hu i

private lemma Iso.isVertexFunctionOf_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {y : V} {k : ℕ} {x : Fin k → V} :
    IsVertexFunctionOf H (e y) (e ∘ x) ↔ IsVertexFunctionOf G y x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using Iso.isVertexFunctionOf_imp e.symm h,
    Iso.isVertexFunctionOf_imp e⟩

/-- Graph isomorphisms preserve vertex functionality. -/
theorem Iso.vertexFunctionality_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (y : V) :
    vertexFunctionality H (e y) = vertexFunctionality G y := by
  simp only [vertexFunctionality_def]
  exact congrArg sInf <| Set.ext fun k ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm ∘ x, (Iso.isVertexFunctionOf_iff e (x := e.symm ∘ x)).mp
      (by simpa [Function.comp_def] using hx)⟩,
      fun ⟨x, hx⟩ ↦ ⟨e ∘ x, (Iso.isVertexFunctionOf_iff e).mpr hx⟩⟩

private lemma isVertexFunctionOf_compl_iff {G : SimpleGraph V} {y : V} {k : ℕ} {x : Fin k → V} :
    IsVertexFunctionOf Gᶜ y x ↔ IsVertexFunctionOf G y x := by
  simp only [isVertexFunctionOf_iff_forall_undistinguished, compl_adj]
  refine and_congr_right' (forall₂_congr fun z₁ z₂ ↦ imp_congr_right fun hz₁y ↦
    imp_congr_right fun hz₁x ↦ imp_congr_right fun hz₂y ↦ imp_congr_right fun hz₂x ↦ ?_)
  simp [Ne.symm hz₁y, Ne.symm hz₂y, hz₁x, hz₂x, not_iff_not]

/-- Graph complementation preserves vertex functionality. -/
@[simp] theorem vertexFunctionality_compl (G : SimpleGraph V) (y : V) :
    vertexFunctionality Gᶜ y = vertexFunctionality G y := by
  simp only [vertexFunctionality_def, isVertexFunctionOf_compl_iff]

/-- The **hereditary functionality** $\mathrm{fun}(G)$ of `G`, defined as the supremum over all
finite nonempty induced subgraphs `G.induce s` of $\min_{y \in s} \mathrm{fun}_{G[s]}(y)$. -/
@[expose] noncomputable def functionality (G : SimpleGraph V) : ℕ :=
  sSup ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : s.Nonempty),
    ∀ y : s, m ≤ vertexFunctionality (G.induce s) y})

theorem functionality_def (G : SimpleGraph V) :
    functionality G = sSup ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : s.Nonempty),
      ∀ y : s, m ≤ vertexFunctionality (G.induce s) y}) := rfl

private lemma ncard_subtype_le_natCard [Finite V] {s : Set V} (t : Set s) :
    t.ncard ≤ Nat.card V :=
  (Set.ncard_def t).trans_le ((Nat.card_le_card_of_injective Subtype.val
    Subtype.val_injective).trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))

private lemma csSup_union_zero_le_iff {S : Set ℕ} (hb : BddAbove ({0} ∪ S)) {k : ℕ} :
    sSup ({0} ∪ S) ≤ k ↔ ∀ m ∈ S, m ≤ k :=
  (csSup_le_iff hb ⟨0, Or.inl rfl⟩).trans
    ⟨fun h m hm ↦ h m (Or.inr hm), fun h m hm ↦ hm.elim (fun h0 ↦ h0 ▸ Nat.zero_le k) (h m)⟩

/-- On finite `V`, the supremum set of `PaperLib.SimpleGraph.functionality` is bounded above. -/
theorem bddAbove_functionalitySet_of_finite [Finite V] (G : SimpleGraph V) :
    BddAbove ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : s.Nonempty),
      ∀ y : s, m ≤ vertexFunctionality (G.induce s) y}) :=
  ⟨Nat.card V, fun _ h ↦ h.elim (fun h0 ↦ h0 ▸ Nat.zero_le _) fun ⟨s, _, ⟨v, hv⟩, hm⟩ ↦
    (hm ⟨v, hv⟩).trans (((isVertexFunctionOfSet_neighborSet (G.induce s)
      ⟨v, hv⟩).vertexFunctionality_le).trans (ncard_subtype_le_natCard _))⟩

/-- On finite `V`, `functionality G ≤ k` iff every nonempty `s` has `y : s` of fun `≤ k`. -/
theorem functionality_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    functionality G ≤ k ↔
      ∀ (s : Set V), s.Nonempty → ∃ y : s, vertexFunctionality (G.induce s) y ≤ k := by
  rw [functionality_def, csSup_union_zero_le_iff (bddAbove_functionalitySet_of_finite G)]
  refine ⟨fun hm s hs ↦ ?_, fun hall m ⟨s, _, hs, hms⟩ ↦ ?_⟩
  · by_contra! hgt
    exact absurd (hm (k + 1) ⟨s, s.toFinite, hs, fun y ↦ hgt y⟩) (by omega)
  · obtain ⟨y, hy⟩ := hall s hs
    exact (hms y).trans hy

/-- Every graph on a subsingleton vertex type has functionality `0`. -/
@[simp] theorem functionality_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    functionality G = 0 := by
  refine Nat.eq_zero_of_le_zero (functionality_le_iff.mpr fun s ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩, ?_⟩)
  have hempty : (G.induce s).neighborSet ⟨v, hv⟩ = ∅ := by
    ext w
    simp [Subsingleton.elim (⟨v, hv⟩ : s) w]
  have hle := (isVertexFunctionOfSet_neighborSet (G.induce s) ⟨v, hv⟩).vertexFunctionality_le
  rwa [hempty, Set.ncard_empty] at hle

private def induceUnivIso' (G : SimpleGraph V) : G.induce (Set.univ : Set V) ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

/-- Every finite nonempty graph contains a vertex of functionality at most `functionality G`. -/
theorem exists_vertexFunctionality_le_functionality [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ y : V, vertexFunctionality G y ≤ functionality G :=
  let ⟨y, hy⟩ := (functionality_le_iff (G := G).mp le_rfl) Set.univ Set.univ_nonempty
  ⟨y.val, (Iso.vertexFunctionality_eq (induceUnivIso' G) y).trans_le hy⟩

/-- Lower-bound criterion for `PaperLib.SimpleGraph.functionality` via a nonempty induced
subgraph. -/
theorem le_functionality_of_forall_induce [Finite V] {G : SimpleGraph V} {s : Set V}
    (hs : s.Nonempty) {m : ℕ} (hm : ∀ y : s, m ≤ vertexFunctionality (G.induce s) y) :
    m ≤ functionality G :=
  le_csSup (bddAbove_functionalitySet_of_finite G) (Or.inr ⟨s, s.toFinite, hs, hm⟩)

/-- `Finset.sup` / `Finset.inf'` formula for `PaperLib.SimpleGraph.functionality`. -/
theorem functionality_eq_sup_inf [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    functionality G =
      ((Finset.univ : Finset (Finset V)).erase ∅).attach.sup fun ⟨S, hS⟩ ↦
        S.attach.inf' (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1).attach
          fun y ↦ vertexFunctionality (G.induce (S : Set V)) y := by
  let f (p : {T : Finset V // T ∈ (Finset.univ : Finset (Finset V)).erase ∅}) : ℕ :=
    p.val.attach.inf' (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp p.property).1).attach
      fun z ↦ vertexFunctionality (G.induce (p.val : Set V)) z
  refine le_antisymm (functionality_le_iff.mpr fun s hs ↦ ?_)
    (Finset.sup_le fun ⟨S, hS⟩ _ ↦ le_functionality_of_forall_induce (s := (S : Set V))
      (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1) fun y ↦
        Finset.inf'_le _ (Finset.mem_attach S y))
  let S : Finset V := s.toFinite.toFinset
  have hSne : S.Nonempty := (Set.Finite.toFinset_nonempty s.toFinite).mpr hs
  obtain ⟨y, _, hy_eq⟩ := Finset.exists_mem_eq_inf' hSne.attach
    (fun y : {x // x ∈ S} ↦ vertexFunctionality (G.induce (S : Set V)) y)
  rw [← s.toFinite.coe_toFinset]
  exact ⟨y, hy_eq ▸ Finset.le_sup (f := f) (Finset.mem_attach _
    ⟨S, Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr hSne, Finset.mem_univ S⟩⟩)⟩

end Functionality

/-! ### 3. Distinguishing Sets and Symmetric Difference -/

section SymmDiff

variable {V W : Type*}

/-- Vertices outside `{x, y}` adjacent to exactly one of `x` and `y`. -/
@[expose] def distinguishingSet (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)}

theorem distinguishingSet_def (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y = {z : V | z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z)} := rfl

@[simp, grind =] theorem mem_distinguishingSet {G : SimpleGraph V} {x y z : V} :
    z ∈ distinguishingSet G x y ↔ z ≠ x ∧ z ≠ y ∧ (G.Adj x z ↔ ¬ G.Adj y z) := Iff.rfl

/-- `PaperLib.SimpleGraph.distinguishingSet` is symmetric in `x` and `y`. -/
theorem distinguishingSet_comm (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y = distinguishingSet G y x :=
  Set.ext fun _ ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, iff_not_comm.mp h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, iff_not_comm.mp h3⟩⟩

@[simp] theorem distinguishingSet_self (G : SimpleGraph V) (x : V) :
    distinguishingSet G x x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hd⟩ ↦ by tauto

/-- `distinguishingSet G x y = ∅` if and only if `x` and `y` are weak twins in `G`. -/
theorem distinguishingSet_eq_empty_iff_areWeakTwins {G : SimpleGraph V} {x y : V} :
    distinguishingSet G x y = ∅ ↔ AreWeakTwins G x y := by
  rw [Set.eq_empty_iff_forall_notMem, areWeakTwins_iff_forall_ne]
  refine forall_congr' fun z ↦ ?_
  simp only [mem_distinguishingSet]
  tauto

/-- Open-neighborhood formula: `distinguishingSet G x y = (N(x) ∆ N(y)) \ {x, y}`. -/
theorem distinguishingSet_eq_symmDiff_neighborSet_sdiff (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y = symmDiff (G.neighborSet x) (G.neighborSet y) \ {x, y} := by
  ext z
  simp only [mem_distinguishingSet, Set.mem_sdiff, Set.mem_symmDiff, mem_neighborSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  tauto

/-- Closed-neighborhood formula: `distinguishingSet G x y = (N[x] ∆ N[y]) \ {x, y}`. -/
theorem distinguishingSet_eq_symmDiff_closedNeighborSet_sdiff (G : SimpleGraph V) (x y : V) :
    distinguishingSet G x y =
      symmDiff (G.closedNeighborSet x) (G.closedNeighborSet y) \ {x, y} := by
  ext z
  simp only [mem_distinguishingSet, Set.mem_sdiff, Set.mem_symmDiff, mem_closedNeighborSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
  tauto

/-- For non-adjacent `x` and `y`, `distinguishingSet G x y = N(x) ∆ N(y)`. -/
theorem distinguishingSet_eq_symmDiff_neighborSet_of_not_adj {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) :
    distinguishingSet G x y = symmDiff (G.neighborSet x) (G.neighborSet y) := by
  rw [distinguishingSet_eq_symmDiff_neighborSet_sdiff G x y, sdiff_eq_left, Set.disjoint_right]
  have hyx : ¬ G.Adj y x := fun hxy ↦ h hxy.symm
  rintro _ (rfl | rfl)
  · simp [Set.mem_symmDiff, hyx]
  · simp [Set.mem_symmDiff, h]

/-- For adjacent `x` and `y`, `distinguishingSet G x y = N[x] ∆ N[y]`. -/
theorem distinguishingSet_eq_symmDiff_closedNeighborSet_of_adj {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) :
    distinguishingSet G x y = symmDiff (G.closedNeighborSet x) (G.closedNeighborSet y) := by
  rw [distinguishingSet_eq_symmDiff_closedNeighborSet_sdiff G x y, sdiff_eq_left,
    Set.disjoint_right]
  rintro z (rfl | rfl) <;> simp [Set.mem_symmDiff, h, h.symm]

/-- Induced-subgraph distinguishing sets restrict by intersection with `s`. -/
theorem distinguishingSet_induce_image (G : SimpleGraph V) (s : Set V) (x y : s) :
    Subtype.val '' (distinguishingSet (G.induce s) x y) = distinguishingSet G x.val y.val ∩ s := by
  ext z
  exact ⟨fun ⟨w, ⟨hwx, hwy, hadj⟩, hwz⟩ ↦
      hwz ▸ ⟨⟨Subtype.coe_injective.ne hwx, Subtype.coe_injective.ne hwy, hadj⟩, w.property⟩,
    fun ⟨⟨hzx, hzy, hadj⟩, hzs⟩ ↦ ⟨⟨z, hzs⟩,
      ⟨fun h ↦ hzx (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h), hadj⟩, rfl⟩⟩

/-- Graph complementation preserves `PaperLib.SimpleGraph.distinguishingSet`. -/
@[simp] theorem distinguishingSet_compl (G : SimpleGraph V) (x y : V) :
    distinguishingSet Gᶜ x y = distinguishingSet G x y := by
  ext z
  simp only [mem_distinguishingSet, compl_adj]
  by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy, ne_comm]
  tauto

/-- The **pairwise symmetric difference** $\mathrm{sd}_G(x, y) = |Z_G(x, y)|$ of `x` and `y`. -/
@[expose] noncomputable def vertexSymmDiff (G : SimpleGraph V) (x y : V) : ℕ :=
  (distinguishingSet G x y).ncard

theorem vertexSymmDiff_def (G : SimpleGraph V) (x y : V) :
    vertexSymmDiff G x y = (distinguishingSet G x y).ncard := rfl

/-- `PaperLib.SimpleGraph.vertexSymmDiff` is symmetric in `x` and `y`. -/
theorem vertexSymmDiff_comm (G : SimpleGraph V) (x y : V) :
    vertexSymmDiff G x y = vertexSymmDiff G y x :=
  congrArg Set.ncard (distinguishingSet_comm G x y)

@[simp] theorem vertexSymmDiff_self (G : SimpleGraph V) (x : V) : vertexSymmDiff G x x = 0 :=
  (congrArg Set.ncard (distinguishingSet_self G x)).trans (Set.ncard_empty V)

/-- On a finite vertex type, `vertexSymmDiff G x y = 0` iff `x` and `y` are weak twins in `G`. -/
theorem vertexSymmDiff_eq_zero_iff_areWeakTwins [Finite V] {G : SimpleGraph V} {x y : V} :
    vertexSymmDiff G x y = 0 ↔ AreWeakTwins G x y := by
  rw [vertexSymmDiff_def, Set.ncard_eq_zero (s := distinguishingSet G x y),
    distinguishingSet_eq_empty_iff_areWeakTwins]

/-- For non-adjacent `x` and `y`, `vertexSymmDiff G x y = (N(x) ∆ N(y)).ncard`. -/
theorem vertexSymmDiff_eq_ncard_symmDiff_neighborSet_of_not_adj {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) :
    vertexSymmDiff G x y = (symmDiff (G.neighborSet x) (G.neighborSet y)).ncard :=
  congrArg Set.ncard (distinguishingSet_eq_symmDiff_neighborSet_of_not_adj h)

/-- For adjacent `x` and `y`, `vertexSymmDiff G x y = (N[x] ∆ N[y]).ncard`. -/
theorem vertexSymmDiff_eq_ncard_symmDiff_closedNeighborSet_of_adj {G : SimpleGraph V} {x y : V}
    (h : G.Adj x y) :
    vertexSymmDiff G x y = (symmDiff (G.closedNeighborSet x) (G.closedNeighborSet y)).ncard :=
  congrArg Set.ncard (distinguishingSet_eq_symmDiff_closedNeighborSet_of_adj h)

/-- Passing to an induced subgraph does not increase `PaperLib.SimpleGraph.vertexSymmDiff`. -/
theorem vertexSymmDiff_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) (x y : s) :
    vertexSymmDiff (G.induce s) x y ≤ vertexSymmDiff G x.val y.val := by
  rw [vertexSymmDiff_def, vertexSymmDiff_def,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, distinguishingSet_induce_image]
  exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.vertexSymmDiff`. -/
theorem Iso.vertexSymmDiff_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    vertexSymmDiff H (e x) (e y) = vertexSymmDiff G x y := by
  rw [vertexSymmDiff_def, vertexSymmDiff_def, show distinguishingSet H (e x) (e y) =
      e '' distinguishingSet G x y from Set.ext fun w ↦
    ⟨fun ⟨hwx, hwy, hd⟩ ↦ ⟨e.symm w, ⟨fun h ↦ hwx (by simpa using congrArg e h),
      fun h ↦ hwy (by simpa using congrArg e h),
      by rwa [← e.map_adj_iff, ← e.map_adj_iff, e.apply_symm_apply]⟩, e.apply_symm_apply w⟩,
      fun ⟨_, ⟨hzx, hzy, hd⟩, hz⟩ ↦ hz ▸ ⟨e.injective.ne hzx, e.injective.ne hzy,
        by simpa [e.map_adj_iff] using hd⟩⟩, Set.ncard_image_of_injective _ e.injective]

/-- Graph complementation preserves `PaperLib.SimpleGraph.vertexSymmDiff`. -/
@[simp] theorem vertexSymmDiff_compl (G : SimpleGraph V) (x y : V) :
    vertexSymmDiff Gᶜ x y = vertexSymmDiff G x y :=
  congrArg Set.ncard (distinguishingSet_compl G x y)

/-- Hereditary symmetric-difference parameter $\mathrm{sd}(G)$ of `G`. -/
@[expose] noncomputable def symmDiffParam (G : SimpleGraph V) : ℕ :=
  sSup ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : Nontrivial s),
    ∀ x y : s, x ≠ y → m ≤ vertexSymmDiff (G.induce s) x y})

theorem symmDiffParam_def (G : SimpleGraph V) :
    symmDiffParam G = sSup ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : Nontrivial s),
      ∀ x y : s, x ≠ y → m ≤ vertexSymmDiff (G.induce s) x y}) := rfl

/-- On finite `V`, the supremum set of `PaperLib.SimpleGraph.symmDiffParam` is bounded above. -/
theorem bddAbove_symmDiffParamSet_of_finite [Finite V] (G : SimpleGraph V) :
    BddAbove ({0} ∪ {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : Nontrivial s),
      ∀ x y : s, x ≠ y → m ≤ vertexSymmDiff (G.induce s) x y}) :=
  ⟨Nat.card V, fun _ h ↦ h.elim (fun h0 ↦ h0 ▸ Nat.zero_le _) fun ⟨_, _, ⟨x, y, hxy⟩, hm⟩ ↦
    (hm x y hxy).trans (ncard_subtype_le_natCard _)⟩

/-- On finite `V`, `symmDiffParam G ≤ k` iff every nontrivial `s` has `x ≠ y` with `sd ≤ k`. -/
theorem symmDiffParam_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    symmDiffParam G ≤ k ↔
      ∀ (s : Set V) [Nontrivial s], ∃ x y : s, x ≠ y ∧ vertexSymmDiff (G.induce s) x y ≤ k := by
  rw [symmDiffParam_def, csSup_union_zero_le_iff (bddAbove_symmDiffParamSet_of_finite G)]
  refine ⟨fun hm s hnt ↦ ?_, fun hall m ⟨s, _, hnt, hms⟩ ↦ ?_⟩
  · by_contra! hgt
    exact absurd (hm (k + 1) ⟨s, s.toFinite, hnt, fun x y hxy ↦ hgt x y hxy⟩) (by omega)
  · obtain ⟨x, y, hxy, hle⟩ := @hall s hnt
    exact (hms x y hxy).trans hle

/-- Every graph on a subsingleton vertex type has symmetric difference parameter `0`. -/
@[simp] theorem symmDiffParam_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    symmDiffParam G = 0 :=
  Nat.eq_zero_of_le_zero (symmDiffParam_le_iff.mpr fun _ ⟨x, y, hxy⟩ ↦
    absurd (Subtype.ext (Subsingleton.elim x.val y.val)) hxy)

/-- Lower-bound criterion for `PaperLib.SimpleGraph.symmDiffParam` on a finite nontrivial vertex
type. -/
theorem le_symmDiffParam_of_forall_ne [Finite V] [Nontrivial V] {G : SimpleGraph V} {m : ℕ}
    (h : ∀ x y : V, x ≠ y → m ≤ vertexSymmDiff G x y) : m ≤ symmDiffParam G :=
  le_csSup (bddAbove_symmDiffParamSet_of_finite G)
    (Or.inr ⟨Set.univ, Set.finite_univ, (Equiv.Set.univ V).nontrivial, fun x y hxy ↦
      (h x.val y.val (Subtype.coe_injective.ne hxy)).trans_eq
        (Iso.vertexSymmDiff_eq (induceUnivIso' G) x y)⟩)

/-- Every finite nontrivial graph contains `x ≠ y` with
`vertexSymmDiff G x y ≤ symmDiffParam G`. -/
theorem exists_ne_vertexSymmDiff_le_symmDiffParam [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    ∃ x y : V, x ≠ y ∧ vertexSymmDiff G x y ≤ symmDiffParam G := by
  have : Nontrivial (Set.univ : Set V) := (Equiv.Set.univ V).nontrivial
  obtain ⟨x, y, hxy, hle⟩ := (symmDiffParam_le_iff (G := G).mp le_rfl) Set.univ
  exact ⟨x.val, y.val, Subtype.coe_injective.ne hxy,
    (Iso.vertexSymmDiff_eq (induceUnivIso' G) x y).trans_le hle⟩

end SymmDiff

/-! ### 4. Bounds, Monotonicity, and Class-Level Predicates -/

section Bounds

variable {V W : Type*}

private noncomputable def Embedding.induceImageIso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (s : Set V) : G.induce s ≃g H.induce (f '' s) where
  toEquiv := Equiv.Set.image f s f.injective
  map_rel_iff' := f.map_adj_iff

private lemma Iso.functionalitySet_subset {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : s.Nonempty),
      ∀ y : s, m ≤ vertexFunctionality (G.induce s) y} ⊆
    {m : ℕ | ∃ (t : Set W) (_ : t.Finite) (_ : t.Nonempty),
      ∀ z : t, m ≤ vertexFunctionality (H.induce t) z} := by
  rintro m ⟨s, hsf, hsn, hm⟩
  let iso := Embedding.induceImageIso e.toEmbedding s
  exact ⟨e.toEmbedding '' s, hsf.image e.toEmbedding, hsn.image e.toEmbedding, fun z ↦ by
    simpa [iso.apply_symm_apply] using
      (hm (iso.symm z)).trans_eq (Iso.vertexFunctionality_eq iso (iso.symm z)).symm⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.functionality`. -/
theorem Iso.functionality_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    functionality G = functionality H := by
  rw [functionality_def, functionality_def,
    Set.Subset.antisymm (Iso.functionalitySet_subset e) (Iso.functionalitySet_subset e.symm)]

/-- Induced graph embeddings into a finite graph do not increase
`PaperLib.SimpleGraph.functionality`. -/
theorem Embedding.functionality_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : functionality G ≤ functionality H := by
  have : Finite V := Finite.of_injective f f.injective
  refine functionality_le_iff.mpr fun s hs ↦ ?_
  obtain ⟨z, hz⟩ := (functionality_le_iff (G := H).mp le_rfl) (f '' s) (hs.image f)
  let iso := Embedding.induceImageIso f s
  exact ⟨iso.symm z, by
    rw [← Iso.vertexFunctionality_eq iso, iso.apply_symm_apply]
    exact hz⟩

/-- Induced subgraphs of a finite graph do not increase `PaperLib.SimpleGraph.functionality`. -/
theorem functionality_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    functionality (G.induce s) ≤ functionality G :=
  Embedding.functionality_le (Embedding.induce s)

private lemma induce_compl_eq (G : SimpleGraph V) (s : Set V) : Gᶜ.induce s = (G.induce s)ᶜ :=
  _root_.SimpleGraph.ext <| funext fun _ ↦ funext fun _ ↦ propext <| by simp

/-- Graph complementation preserves `PaperLib.SimpleGraph.functionality`. -/
@[simp] theorem functionality_compl (G : SimpleGraph V) : functionality Gᶜ = functionality G := by
  simp only [functionality_def, induce_compl_eq, vertexFunctionality_compl]

private lemma Iso.symmDiffParamSet_subset {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    {m : ℕ | ∃ (s : Set V) (_ : s.Finite) (_ : Nontrivial s),
      ∀ x y : s, x ≠ y → m ≤ vertexSymmDiff (G.induce s) x y} ⊆
    {m : ℕ | ∃ (t : Set W) (_ : t.Finite) (_ : Nontrivial t),
      ∀ x y : t, x ≠ y → m ≤ vertexSymmDiff (H.induce t) x y} := by
  rintro m ⟨s, hsf, _, hm⟩
  let iso := Embedding.induceImageIso e.toEmbedding s
  exact ⟨e.toEmbedding '' s, hsf.image e.toEmbedding, iso.symm.toEquiv.nontrivial, fun x y hxy ↦ by
    simpa [iso.apply_symm_apply] using
      (hm (iso.symm x) (iso.symm y) (iso.symm.injective.ne hxy)).trans_eq
        (Iso.vertexSymmDiff_eq iso (iso.symm x) (iso.symm y)).symm⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.symmDiffParam`. -/
theorem Iso.symmDiffParam_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    symmDiffParam G = symmDiffParam H := by
  rw [symmDiffParam_def, symmDiffParam_def,
    Set.Subset.antisymm (Iso.symmDiffParamSet_subset e) (Iso.symmDiffParamSet_subset e.symm)]

/-- Induced graph embeddings into a finite graph do not increase
`PaperLib.SimpleGraph.symmDiffParam`. -/
theorem Embedding.symmDiffParam_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : symmDiffParam G ≤ symmDiffParam H := by
  have : Finite V := Finite.of_injective f f.injective
  refine symmDiffParam_le_iff.mpr fun s _ ↦ ?_
  let iso := Embedding.induceImageIso f s
  have : Nontrivial (f '' s) := iso.symm.toEquiv.nontrivial
  obtain ⟨x, y, hxy, hle⟩ := (symmDiffParam_le_iff (G := H).mp le_rfl) (f '' s)
  exact ⟨iso.symm x, iso.symm y, iso.symm.injective.ne hxy, by
    rw [← Iso.vertexSymmDiff_eq iso, iso.apply_symm_apply, iso.apply_symm_apply]
    exact hle⟩

/-- Induced subgraphs of a finite graph do not increase `PaperLib.SimpleGraph.symmDiffParam`. -/
theorem symmDiffParam_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    symmDiffParam (G.induce s) ≤ symmDiffParam G :=
  Embedding.symmDiffParam_le (Embedding.induce s)

/-- Graph complementation preserves `PaperLib.SimpleGraph.symmDiffParam`. -/
@[simp] theorem symmDiffParam_compl (G : SimpleGraph V) : symmDiffParam Gᶜ = symmDiffParam G := by
  simp only [symmDiffParam_def, induce_compl_eq, vertexSymmDiff_compl]

/-- Every vertex has functionality at most its degree in `G`. -/
theorem vertexFunctionality_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V) : vertexFunctionality G y ≤ G.degree y := by
  have hnc : (G.neighborSet y).ncard = G.degree y :=
    (congrArg Set.ncard (G.coe_neighborFinset y).symm).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree y))
  exact hnc ▸ (isVertexFunctionOfSet_neighborSet G y).vertexFunctionality_le

/-- Every vertex has functionality at most its non-degree `|V| - 1 - deg(y)` in `G`. -/
theorem vertexFunctionality_le_card_sub_one_sub_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V) : vertexFunctionality G y ≤ Fintype.card V - 1 - G.degree y := by
  classical
  have hnc : (G.closedNeighborSet y)ᶜ.ncard = Fintype.card V - 1 - G.degree y := by
    rw [← coe_closedNeighborFinset, ← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl,
      closedNeighborFinset_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self y),
      G.card_neighborFinset_eq_degree]
    omega
  exact hnc ▸ (isVertexFunctionOfSet_compl_closedNeighborSet G y).vertexFunctionality_le

/-- Every vertex has functionality at most `min (G.degree y) (Fintype.card V - 1 - G.degree y)`. -/
theorem vertexFunctionality_le_min_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V) : vertexFunctionality G y ≤ min (G.degree y) (Fintype.card V - 1 - G.degree y) :=
  le_min (vertexFunctionality_le_degree G y) (vertexFunctionality_le_card_sub_one_sub_degree G y)

/-- Every vertex in a finite graph has vertex functionality at most `(Nat.card V - 1) / 2`. -/
theorem vertexFunctionality_le_natCard_sub_one_div_two [Finite V] (G : SimpleGraph V) (y : V) :
    vertexFunctionality G y ≤ (Nat.card V - 1) / 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hmin := vertexFunctionality_le_min_degree G y
  have hlt := G.degree_lt_card_verts y
  rw [Nat.card_eq_fintype_card]
  omega

/-- Every finite graph has functionality at most `(Nat.card V - 1) / 2`. -/
theorem functionality_le_natCard_sub_one_div_two [Finite V] (G : SimpleGraph V) :
    functionality G ≤ (Nat.card V - 1) / 2 :=
  functionality_le_iff.mpr fun s ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩,
    (vertexFunctionality_le_natCard_sub_one_div_two (G.induce s) ⟨v, hv⟩).trans
      (Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) 1))⟩

/-- Every vertex in a finite graph has vertex functionality at most `Nat.card V - 1`. -/
theorem vertexFunctionality_le_natCard_sub_one [Finite V] (G : SimpleGraph V) (y : V) :
    vertexFunctionality G y ≤ Nat.card V - 1 :=
  (vertexFunctionality_le_natCard_sub_one_div_two G y).trans (Nat.div_le_self _ 2)

/-- Every finite graph has functionality at most `Nat.card V - 1`. -/
theorem functionality_le_natCard_sub_one [Finite V] (G : SimpleGraph V) :
    functionality G ≤ Nat.card V - 1 :=
  (functionality_le_natCard_sub_one_div_two G).trans (Nat.div_le_self _ 2)

/-- The functionality of a finite graph is bounded above by its degeneracy. -/
theorem functionality_le_degeneracy [Finite V] (G : SimpleGraph V) :
    functionality G ≤ G.degeneracy := by
  refine functionality_le_iff.mpr fun s hs ↦ ?_
  obtain ⟨v, hvs, hcard⟩ :=
    isSubgraphDegenerate_iff.mp G.isSubgraphDegenerate_degeneracy_of_finite s s.toFinite hs
  have himg : Subtype.val '' (G.induce s).neighborSet ⟨v, hvs⟩ = {w ∈ s | G.Adj v w} := by
    ext w
    exact ⟨fun ⟨⟨_, hu⟩, hadj, rfl⟩ ↦ ⟨hu, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  exact ⟨⟨v, hvs⟩, ((isVertexFunctionOfSet_neighborSet (G.induce s)
    ⟨v, hvs⟩).vertexFunctionality_le).trans hcard⟩

private lemma isVertexFunctionOfSet_insert_distinguishingSet {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) : IsVertexFunctionOfSet G x (insert y (distinguishingSet G x y)) := by
  refine ⟨fun hx ↦ hx.elim hxy fun hxd ↦ hxd.1 rfl, fun z₁ z₂ hz₁x hz₁s hz₂x hz₂s hs ↦ ?_⟩
  have hmem : ∀ z, z ≠ x → z ∉ insert y (distinguishingSet G x y) → (G.Adj x z ↔ G.Adj y z) :=
    fun z hzx hzs ↦ by
      have hzy : z ≠ y := fun h ↦ hzs (h ▸ Set.mem_insert _ _)
      have hzd : z ∉ distinguishingSet G x y := fun h ↦ hzs (Set.mem_insert_of_mem y h)
      rw [mem_distinguishingSet] at hzd
      tauto
  have hy : G.Adj y z₁ ↔ G.Adj y z₂ := by rw [adj_comm, hs y (Set.mem_insert y _), adj_comm]
  exact (hmem z₁ hz₁x hz₁s).trans (hy.trans (hmem z₂ hz₂x hz₂s).symm)

/-- For distinct `x ≠ y` in a finite graph, $\mathrm{fun}_G(x) \le \mathrm{sd}_G(x, y) + 1$. -/
theorem vertexFunctionality_le_vertexSymmDiff_add_one [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) : vertexFunctionality G x ≤ vertexSymmDiff G x y + 1 :=
  (isVertexFunctionOfSet_insert_distinguishingSet hxy).vertexFunctionality_le.trans_eq (by
    rw [Set.ncard_insert_of_notMem (show y ∉ distinguishingSet G x y from fun h ↦ h.2.1 rfl),
      vertexSymmDiff_def])

/-- Distinct weak twins in a finite graph have vertex functionality at most `1`. -/
theorem AreWeakTwins.vertexFunctionality_le_one [Finite V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (h : AreWeakTwins G x y) : vertexFunctionality G x ≤ 1 :=
  (vertexFunctionality_le_vertexSymmDiff_add_one hxy).trans_eq
    (by rw [vertexSymmDiff_eq_zero_iff_areWeakTwins.mpr h, zero_add])

/-- For every finite graph `G`, $\mathrm{fun}(G) \le \mathrm{sd}(G) + 1$. -/
theorem functionality_le_symmDiffParam_add_one [Finite V] (G : SimpleGraph V) :
    functionality G ≤ symmDiffParam G + 1 := by
  refine functionality_le_iff.mpr fun s hs ↦ ?_
  by_cases hsub : Subsingleton s
  · obtain ⟨v, hv⟩ := hs
    have : Unique s := ⟨⟨⟨v, hv⟩⟩, fun w ↦ Subsingleton.elim w ⟨v, hv⟩⟩
    exact ⟨⟨v, hv⟩, (vertexFunctionality_le_natCard_sub_one (G.induce s) ⟨v, hv⟩).trans
      (by simp)⟩
  · have : Nontrivial s := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x, y, hxy, hsd⟩ := (symmDiffParam_le_iff (G := G).mp le_rfl) s
    exact ⟨x, (vertexFunctionality_le_vertexSymmDiff_add_one hxy).trans
      (Nat.add_le_add_right hsd 1)⟩

namespace GraphClass

open _root_.SimpleGraph.GraphClass

private lemma forall_lt_iff_not_exists_le {X : GraphClass}
    {inv : ∀ ⦃V : Type⦄, SimpleGraph V → ℕ} :
    (∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < inv G) ↔
      ¬ ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → inv G ≤ k := by
  refine ⟨fun hunb ⟨k, hk⟩ ↦ ?_, fun hnb k ↦ ?_⟩
  · obtain ⟨V, hfin, G, hG, hgt⟩ := hunb k
    exact not_lt_of_ge (@hk V hfin G hG) hgt
  · by_contra! hle
    exact hnb ⟨k, fun V hfin G hG ↦ hle V hfin G hG⟩

/-- `X` has **bounded functionality** if `functionality G` is uniformly bounded on `X`. -/
@[expose] def HasBoundedFunctionality (X : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → functionality G ≤ k

theorem hasBoundedFunctionality_def (X : GraphClass) : HasBoundedFunctionality X =
    ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → functionality G ≤ k := rfl

/-- `X` has **unbounded functionality** if `functionality G` takes arbitrarily large values. -/
@[expose] def HasUnboundedFunctionality (X : GraphClass) : Prop :=
  ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < functionality G

theorem hasUnboundedFunctionality_def (X : GraphClass) : HasUnboundedFunctionality X =
    ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < functionality G := rfl

/-- `X` has unbounded functionality iff `X` does not have bounded functionality. -/
theorem hasUnboundedFunctionality_iff_not_hasBoundedFunctionality {X : GraphClass} :
    HasUnboundedFunctionality X ↔ ¬ HasBoundedFunctionality X :=
  forall_lt_iff_not_exists_le

/-- `X` has **bounded symmetric difference** if `symmDiffParam G` is uniformly bounded on `X`. -/
@[expose] def HasBoundedSymmDiff (X : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → symmDiffParam G ≤ k

theorem hasBoundedSymmDiff_def (X : GraphClass) : HasBoundedSymmDiff X =
    ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → symmDiffParam G ≤ k := rfl

/-- `X` has **unbounded symmetric difference** if `symmDiffParam G` is unbounded on `X`. -/
@[expose] def HasUnboundedSymmDiff (X : GraphClass) : Prop :=
  ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < symmDiffParam G

theorem hasUnboundedSymmDiff_def (X : GraphClass) : HasUnboundedSymmDiff X =
    ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < symmDiffParam G := rfl

/-- `X` has unbounded symmetric difference iff `X` does not have bounded symmetric difference. -/
theorem hasUnboundedSymmDiff_iff_not_hasBoundedSymmDiff {X : GraphClass} :
    HasUnboundedSymmDiff X ↔ ¬ HasBoundedSymmDiff X :=
  forall_lt_iff_not_exists_le

/-- `X` has **bounded degeneracy** if `G.degeneracy` is uniformly bounded on `X`. -/
@[expose] def HasBoundedDegeneracy (X : GraphClass) : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → G.degeneracy ≤ k

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphClass.HasBoundedDegeneracy`. -/
theorem hasBoundedDegeneracy_def (X : GraphClass) : HasBoundedDegeneracy X =
    ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → G.degeneracy ≤ k := rfl

/-- `X` has **unbounded degeneracy** if `G.degeneracy` takes arbitrarily large values on `X`. -/
@[expose] def HasUnboundedDegeneracy (X : GraphClass) : Prop :=
  ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < G.degeneracy

/-- Definitional expansion of `PaperLib.SimpleGraph.GraphClass.HasUnboundedDegeneracy`. -/
theorem hasUnboundedDegeneracy_def (X : GraphClass) : HasUnboundedDegeneracy X =
    ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), X G ∧ k < G.degeneracy := rfl

/-- `X` has unbounded degeneracy iff `X` does not have bounded degeneracy. -/
theorem hasUnboundedDegeneracy_iff_not_hasBoundedDegeneracy {X : GraphClass} :
    HasUnboundedDegeneracy X ↔ ¬ HasBoundedDegeneracy X :=
  forall_lt_iff_not_exists_le

/-- Bounded functionality passes downward to subclasses. -/
theorem Subset.hasBoundedFunctionality {X Y : GraphClass} (hXY : X.Subset Y)
    (hY : HasBoundedFunctionality Y) : HasBoundedFunctionality X :=
  ⟨hY.choose, fun V _ G hG ↦ hY.choose_spec V G ((subset_def X Y).mp hXY G hG)⟩

/-- Unbounded functionality passes upward to superclasses. -/
theorem Subset.hasUnboundedFunctionality {X Y : GraphClass} (hXY : X.Subset Y)
    (hX : HasUnboundedFunctionality X) : HasUnboundedFunctionality Y := fun k ↦
  let ⟨V, hfin, G, hG, hgt⟩ := hX k
  ⟨V, hfin, G, (subset_def X Y).mp hXY G hG, hgt⟩

/-- Bounded symmetric difference passes downward to subclasses. -/
theorem Subset.hasBoundedSymmDiff {X Y : GraphClass} (hXY : X.Subset Y)
    (hY : HasBoundedSymmDiff Y) : HasBoundedSymmDiff X :=
  ⟨hY.choose, fun V _ G hG ↦ hY.choose_spec V G ((subset_def X Y).mp hXY G hG)⟩

/-- Unbounded symmetric difference passes upward to superclasses. -/
theorem Subset.hasUnboundedSymmDiff {X Y : GraphClass} (hXY : X.Subset Y)
    (hX : HasUnboundedSymmDiff X) : HasUnboundedSymmDiff Y := fun k ↦
  let ⟨V, hfin, G, hG, hgt⟩ := hX k
  ⟨V, hfin, G, (subset_def X Y).mp hXY G hG, hgt⟩

/-- Every graph class of bounded symmetric difference has bounded functionality. -/
theorem HasBoundedSymmDiff.hasBoundedFunctionality {X : GraphClass} (hX : HasBoundedSymmDiff X) :
    HasBoundedFunctionality X :=
  ⟨hX.choose + 1, fun V _ G hG ↦
    (functionality_le_symmDiffParam_add_one G).trans
      (Nat.add_le_add_right (hX.choose_spec V G hG) 1)⟩

/-- Every graph class of unbounded functionality has unbounded symmetric difference. -/
theorem HasUnboundedFunctionality.hasUnboundedSymmDiff {X : GraphClass}
    (hX : HasUnboundedFunctionality X) : HasUnboundedSymmDiff X :=
  hasUnboundedSymmDiff_iff_not_hasBoundedSymmDiff.mpr fun hbsd ↦
    (hasUnboundedFunctionality_iff_not_hasBoundedFunctionality.mp hX) hbsd.hasBoundedFunctionality

/-- Every graph class of bounded degeneracy has bounded functionality. -/
theorem HasBoundedDegeneracy.hasBoundedFunctionality {X : GraphClass}
    (hX : HasBoundedDegeneracy X) : HasBoundedFunctionality X :=
  ⟨hX.choose, fun V _ G hG ↦ (functionality_le_degeneracy G).trans (hX.choose_spec V G hG)⟩

/-- Every graph class of unbounded functionality has unbounded degeneracy. -/
theorem HasUnboundedFunctionality.hasUnboundedDegeneracy {X : GraphClass}
    (hX : HasUnboundedFunctionality X) : HasUnboundedDegeneracy X :=
  hasUnboundedDegeneracy_iff_not_hasBoundedDegeneracy.mpr fun hbd ↦
    (hasUnboundedFunctionality_iff_not_hasBoundedFunctionality.mp hX) hbd.hasBoundedFunctionality

end GraphClass

/-- For a hereditary graph class `X`, `functionality G ≤ M` for all finite `G` in `X` iff every
finite nonempty `G` in `X` has a vertex of functionality at most `M`. -/
theorem IsHereditaryGraphClass.functionality_le_forall_iff {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (M : ℕ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → functionality G ≤ M) ↔
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        X G → ∃ y : V, vertexFunctionality G y ≤ M := by
  refine ⟨fun h V _ _ G hG ↦
    (exists_vertexFunctionality_le_functionality G).elim fun y hy ↦ ⟨y, hy.trans (h V G hG)⟩,
    fun h _ _ G hG ↦ functionality_le_iff.mpr fun s hs ↦
      @h s (Fintype.ofFinite s) hs.to_subtype (G.induce s) (hX.induce G s hG)⟩

/-- For a hereditary graph class `X`, `symmDiffParam G ≤ M` for all finite `G` in `X` iff every
finite nontrivial `G` in `X` has distinct vertices `x ≠ y` with `vertexSymmDiff G x y ≤ M`. -/
theorem IsHereditaryGraphClass.symmDiffParam_le_forall_iff {X : GraphClass}
    (hX : IsHereditaryGraphClass X) (M : ℕ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), X G → symmDiffParam G ≤ M) ↔
      ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V),
        X G → ∃ x y : V, x ≠ y ∧ vertexSymmDiff G x y ≤ M :=
  ⟨fun h V _ _ G hG ↦ let ⟨x, y, hxy, hsd⟩ := exists_ne_vertexSymmDiff_le_symmDiffParam G
      ⟨x, y, hxy, hsd.trans (h V G hG)⟩,
    fun h _ _ G hG ↦ symmDiffParam_le_iff.mpr fun s _ ↦
      @h s (Fintype.ofFinite s) inferInstance (G.induce s) (hX.induce G s hG)⟩

end Bounds

end PaperLib.SimpleGraph

module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SpectralGraph.SignedHypercubeMatrix
public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.NullityBound

/-!
# Twisted Hypercubes and Exact Zero Forcing Bounds

This module defines the twisted join operation and the inductive family of $n$-dimensional twisted
hypercubes, establishes their $n$-regularity, connectedness, unique cross-layer twins, and
zero-forcing upper bound $Z(G) \le 2^{n-1}$, evaluates the exact zero forcing number
$Z(Q_n) = 2^{n-1}$ of the $n$-dimensional hypercube graph $Q_n$ for $n \ge 1$ via Hao Huang's
signed hypercube matrix `PaperLib.Matrix.huangMatrix`, and constructs a non-bipartite twisted
$3$-cube witnessing strict separation from $Q_3$ with tight zero forcing number $4$.

## Main declarations

- **Twisted join**: `PaperLib.SimpleGraph.twistJoin`, `PaperLib.SimpleGraph.twistJoin_def`,
  `PaperLib.SimpleGraph.twistJoin_adj`, `PaperLib.SimpleGraph.instDecidableRelTwistJoinAdj`,
  `PaperLib.SimpleGraph.twistJoin_adj_snoc_false`,
  `PaperLib.SimpleGraph.twistJoin_adj_snoc_true`,
  `PaperLib.SimpleGraph.twistJoin_adj_snoc_false_true`,
  `PaperLib.SimpleGraph.twistJoin_adj_snoc_true_false`,
  `PaperLib.SimpleGraph.twistJoinEmbFalse`, `PaperLib.SimpleGraph.twistJoinEmbTrue`,
  `PaperLib.SimpleGraph.twistJoinEmbFalse_apply`, `PaperLib.SimpleGraph.twistJoinEmbTrue_apply`,
  `PaperLib.SimpleGraph.twistJoin_refl_hypercubeGraph`,
  `PaperLib.SimpleGraph.neighborSet_twistJoin_of_last_false`,
  `PaperLib.SimpleGraph.neighborSet_twistJoin_of_last_true`,
  `PaperLib.SimpleGraph.ncard_neighborSet_twistJoin_of_last_false`,
  `PaperLib.SimpleGraph.ncard_neighborSet_twistJoin_of_last_true`,
  `PaperLib.SimpleGraph.degree_twistJoin_of_last_false`,
  `PaperLib.SimpleGraph.degree_twistJoin_of_last_true`,
  `PaperLib.SimpleGraph.isRegularOfDegree_twistJoin`,
  `PaperLib.SimpleGraph.connected_twistJoin`,
  `PaperLib.SimpleGraph.existsUnique_twin_twistJoin`,
  `PaperLib.SimpleGraph.isZeroForcingSet_twistJoin_copy_false`,
  `PaperLib.SimpleGraph.isZeroForcingSet_twistJoin_copy_true`.
- **Twisted hypercubes**: `PaperLib.SimpleGraph.IsTwistedHypercube`,
  `PaperLib.SimpleGraph.isTwistedHypercube_zero_def`,
  `PaperLib.SimpleGraph.isTwistedHypercube_succ_def`,
  `PaperLib.SimpleGraph.isTwistedHypercube_zero_iff`,
  `PaperLib.SimpleGraph.isTwistedHypercube_succ_iff`,
  `PaperLib.SimpleGraph.isTwistedHypercube_twistJoin`,
  `PaperLib.SimpleGraph.isTwistedHypercube_hypercubeGraph`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.ncard_neighborSet`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.isRegularOfDegree`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.ncard_edgeSet`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.card_edgeFinset`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.connected`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.existsUnique_twin`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.isZeroForcingSet_copy_false`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.isZeroForcingSet_copy_true`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.zeroForcingNumber_le`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.le_zGrundyDominationNumber`,
  `PaperLib.SimpleGraph.IsTwistedHypercube.cliqueFree_three`.
- **Exact hypercube zero forcing number**: `PaperLib.SimpleGraph.huangMatrix_mem_symmPattern`,
  `PaperLib.SimpleGraph.huangMatrix_sub_sqrt_mem_symmPattern`,
  `PaperLib.SimpleGraph.le_finrank_ker_huangMatrix_sub_sqrt`,
  `PaperLib.SimpleGraph.le_maxNullity_hypercubeGraph`,
  `PaperLib.SimpleGraph.zeroForcingNumber_hypercubeGraph`,
  `PaperLib.SimpleGraph.maxNullity_hypercubeGraph_real`,
  `PaperLib.SimpleGraph.minRank_hypercubeGraph_real`,
  `PaperLib.SimpleGraph.zGrundyDominationNumber_hypercubeGraph`,
  `PaperLib.SimpleGraph.zeroForcingNumber_hypercubeGraph_zero`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.twistedThreeCube`,
  `PaperLib.SimpleGraph.twistedThreeCube_def`,
  `PaperLib.SimpleGraph.instDecidableRelTwistedThreeCubeAdj`,
  `PaperLib.SimpleGraph.isTwistedHypercube_twistedThreeCube`,
  `PaperLib.SimpleGraph.isRegularOfDegree_twistedThreeCube`,
  `PaperLib.SimpleGraph.connected_twistedThreeCube`,
  `PaperLib.SimpleGraph.not_isBipartite_twistedThreeCube`,
  `PaperLib.SimpleGraph.twistedThreeCube_ne_hypercubeGraph`,
  `PaperLib.SimpleGraph.isEmpty_iso_twistedThreeCube_hypercubeGraph`,
  `PaperLib.SimpleGraph.zeroForcingNumber_twistedThreeCube`,
  `PaperLib.SimpleGraph.not_isTwistedHypercube_bot_two`.

## References

* Peter Collier, Jeannette Janssen, *The Zero Forcing Number of Twisted Hypercubes*,
  arXiv:2505.01872 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Twisted Join Construction -/

section TwistJoin

/-- The **twisted join** of two graphs `G₀ G₁ : SimpleGraph (Fin n → Bool)` along a bijection
`μ : (Fin n → Bool) ≃ (Fin n → Bool)`, on `(Fin (n + 1) → Bool)`: the `false`-copy on the last
coordinate induces `G₀`, the `true`-copy induces `G₁`, and cross-edges form the perfect matching
`Fin.snoc u false ~ Fin.snoc (μ u) true`. -/
@[expose]
def twistJoin {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) : SimpleGraph (Fin (n + 1) → Bool) where
  Adj x y :=
    (x (Fin.last n) = false ∧ y (Fin.last n) = false ∧ G₀.Adj (Fin.init x) (Fin.init y)) ∨
    (x (Fin.last n) = true ∧ y (Fin.last n) = true ∧ G₁.Adj (Fin.init x) (Fin.init y)) ∨
    (x (Fin.last n) = false ∧ y (Fin.last n) = true ∧ Fin.init y = μ (Fin.init x)) ∨
    (x (Fin.last n) = true ∧ y (Fin.last n) = false ∧ Fin.init x = μ (Fin.init y))
  symm := ⟨by
    rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · exact Or.inr (Or.inl ⟨hy, hx, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h⟩))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨hx, hx', _⟩ | ⟨hx, hx', _⟩
    · exact G₀.loopless.irrefl _ h
    · exact G₁.loopless.irrefl _ h
    · exact Bool.false_ne_true (hx.symm.trans hx')
    · exact Bool.false_ne_true (hx'.symm.trans hx)⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.twistJoin`. -/
theorem twistJoin_def {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    twistJoin G₀ G₁ μ =
      { Adj := fun x y ↦
          (x (Fin.last n) = false ∧ y (Fin.last n) = false ∧ G₀.Adj (Fin.init x) (Fin.init y)) ∨
          (x (Fin.last n) = true ∧ y (Fin.last n) = true ∧ G₁.Adj (Fin.init x) (Fin.init y)) ∨
          (x (Fin.last n) = false ∧ y (Fin.last n) = true ∧ Fin.init y = μ (Fin.init x)) ∨
          (x (Fin.last n) = true ∧ y (Fin.last n) = false ∧ Fin.init x = μ (Fin.init y))
        symm := (twistJoin G₀ G₁ μ).symm
        loopless := (twistJoin G₀ G₁ μ).loopless } :=
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.twistJoin`. -/
@[simp, grind =]
theorem twistJoin_adj {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) {x y : Fin (n + 1) → Bool} :
    (twistJoin G₀ G₁ μ).Adj x y ↔
      (x (Fin.last n) = false ∧ y (Fin.last n) = false ∧ G₀.Adj (Fin.init x) (Fin.init y)) ∨
      (x (Fin.last n) = true ∧ y (Fin.last n) = true ∧ G₁.Adj (Fin.init x) (Fin.init y)) ∨
      (x (Fin.last n) = false ∧ y (Fin.last n) = true ∧ Fin.init y = μ (Fin.init x)) ∨
      (x (Fin.last n) = true ∧ y (Fin.last n) = false ∧ Fin.init x = μ (Fin.init y)) :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.twistJoin` when both base graphs have
decidable adjacency. -/
instance instDecidableRelTwistJoinAdj {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (μ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    DecidableRel (twistJoin G₀ G₁ μ).Adj := fun x y ↦
  decidable_of_iff _ (twistJoin_adj G₀ G₁ μ (x := x) (y := y)).symm

/-- Adjacency inside the `false`-layer of `PaperLib.SimpleGraph.twistJoin` matches `G₀`. -/
theorem twistJoin_adj_snoc_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u v : Fin n → Bool) :
    (twistJoin G₀ G₁ μ).Adj (Fin.snoc u false) (Fin.snoc v false) ↔ G₀.Adj u v := by
  simp

/-- Adjacency inside the `true`-layer of `PaperLib.SimpleGraph.twistJoin` matches `G₁`. -/
theorem twistJoin_adj_snoc_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u v : Fin n → Bool) :
    (twistJoin G₀ G₁ μ).Adj (Fin.snoc u true) (Fin.snoc v true) ↔ G₁.Adj u v := by
  simp

/-- Cross-layer adjacency in `PaperLib.SimpleGraph.twistJoin` from the `false`-layer to the
`true`-layer. -/
theorem twistJoin_adj_snoc_false_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u v : Fin n → Bool) :
    (twistJoin G₀ G₁ μ).Adj (Fin.snoc u false) (Fin.snoc v true) ↔ v = μ u := by
  simp

/-- Cross-layer adjacency in `PaperLib.SimpleGraph.twistJoin` from the `true`-layer to the
`false`-layer. -/
theorem twistJoin_adj_snoc_true_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u v : Fin n → Bool) :
    (twistJoin G₀ G₁ μ).Adj (Fin.snoc u true) (Fin.snoc v false) ↔ u = μ v := by
  simp

/-- Canonical induced embedding of `G₀` as the `false`-layer of `twistJoin G₀ G₁ μ`. -/
@[expose]
def twistJoinEmbFalse {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) : G₀ ↪g twistJoin G₀ G₁ μ where
  toFun u := Fin.snoc u false
  inj' := Fin.snoc_left_injective (α := fun _ ↦ Bool) false
  map_rel_iff' := twistJoin_adj_snoc_false G₀ G₁ μ _ _

@[simp, grind =]
theorem twistJoinEmbFalse_apply {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u : Fin n → Bool) :
    twistJoinEmbFalse G₀ G₁ μ u = Fin.snoc u false :=
  rfl

/-- Canonical induced embedding of `G₁` as the `true`-layer of `twistJoin G₀ G₁ μ`. -/
@[expose]
def twistJoinEmbTrue {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) : G₁ ↪g twistJoin G₀ G₁ μ where
  toFun u := Fin.snoc u true
  inj' := Fin.snoc_left_injective (α := fun _ ↦ Bool) true
  map_rel_iff' := twistJoin_adj_snoc_true G₀ G₁ μ _ _

@[simp, grind =]
theorem twistJoinEmbTrue_apply {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (u : Fin n → Bool) :
    twistJoinEmbTrue G₀ G₁ μ u = Fin.snoc u true :=
  rfl

/-- Untwisted join (`Equiv.refl _`) of two $n$-dimensional hypercube graphs `hypercubeGraph n`
yields `hypercubeGraph (n + 1)`. -/
theorem twistJoin_refl_hypercubeGraph (n : ℕ) :
    twistJoin (hypercubeGraph n) (hypercubeGraph n) (Equiv.refl _) = hypercubeGraph (n + 1) := by
  ext x y
  rw [twistJoin_adj, hypercubeGraph_adj]
  constructor
  · rintro (⟨hxf, hyf, i, hne, heq⟩ | ⟨hxt, hyt, i, hne, heq⟩ |
        ⟨hxf, hyt, hinit⟩ | ⟨hxt, hyf, hinit⟩)
    · refine ⟨i.castSucc, by simpa [Fin.init] using hne, fun j hj ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact hxf.trans hyf.symm
      | cast k =>
        have hki : k ≠ i := fun h ↦ hj (congrArg Fin.castSucc h)
        simpa [Fin.init] using heq k hki
    · refine ⟨i.castSucc, by simpa [Fin.init] using hne, fun j hj ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact hxt.trans hyt.symm
      | cast k =>
        have hki : k ≠ i := fun h ↦ hj (congrArg Fin.castSucc h)
        simpa [Fin.init] using heq k hki
    · refine ⟨Fin.last n, by simp [hxf, hyt], fun j hj ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast k => simpa [Fin.init] using (congrFun hinit k).symm
    · refine ⟨Fin.last n, by simp [hxt, hyf], fun j hj ↦ ?_⟩
      cases j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast k => simpa [Fin.init] using congrFun hinit k
  · rintro ⟨i, hne, heq⟩
    cases i using Fin.lastCases with
    | last =>
      have hinit : Fin.init x = Fin.init y := funext fun k ↦ heq k.castSucc (Fin.castSucc_ne_last k)
      cases hxl : x (Fin.last n) <;> cases hyl : y (Fin.last n)
      · exact absurd (hxl.trans hyl.symm) hne
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simpa using hinit.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simpa using hinit⟩))
      · exact absurd (hxl.trans hyl.symm) hne
    | cast k =>
      have hlast : x (Fin.last n) = y (Fin.last n) := heq (Fin.last n) (Fin.castSucc_ne_last k).symm
      have hadj : (hypercubeGraph n).Adj (Fin.init x) (Fin.init y) := by
        rw [hypercubeGraph_adj]
        refine ⟨k, by simpa [Fin.init] using hne, fun j hj ↦ ?_⟩
        exact heq j.castSucc (fun h ↦ hj (Fin.castSucc_injective n h))
      cases hxl : x (Fin.last n)
      · exact Or.inl ⟨rfl, hxl ▸ hlast.symm, hadj⟩
      · exact Or.inr (Or.inl ⟨rfl, hxl ▸ hlast.symm, hadj⟩)

/-- Neighbor set of a `false`-layer vertex in `PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem neighborSet_twistJoin_of_last_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = false) :
    (twistJoin G₀ G₁ μ).neighborSet x =
      insert (Fin.snoc (μ (Fin.init x)) true)
        ((fun v ↦ (Fin.snoc v false : Fin (n + 1) → Bool)) '' G₀.neighborSet (Fin.init x)) := by
  ext y
  rw [mem_neighborSet, twistJoin_adj, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro (⟨_, hyf, hG₀⟩ | ⟨hxt, _, _⟩ | ⟨_, hyt, hμ⟩ | ⟨hxt, _, _⟩)
    · exact Or.inr ⟨Fin.init y, hG₀, by simp [← hyf]⟩
    · exact absurd (hx.symm.trans hxt) Bool.false_ne_true
    · exact Or.inl (by simpa [← hyt, hμ] using (Fin.snoc_init_self y).symm)
    · exact absurd (hx.symm.trans hxt) Bool.false_ne_true
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, Fin.snoc_last _ _, by simp⟩))
    · exact Or.inl ⟨hx, Fin.snoc_last _ _, by simpa using hv⟩

/-- Neighbor set of a `true`-layer vertex in `PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem neighborSet_twistJoin_of_last_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = true) :
    (twistJoin G₀ G₁ μ).neighborSet x =
      insert (Fin.snoc (μ.symm (Fin.init x)) false)
        ((fun v ↦ (Fin.snoc v true : Fin (n + 1) → Bool)) '' G₁.neighborSet (Fin.init x)) := by
  ext y
  rw [mem_neighborSet, twistJoin_adj, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro (⟨hxf, _, _⟩ | ⟨_, hyt, hG₁⟩ | ⟨hxf, _, _⟩ | ⟨_, hyf, hμ⟩)
    · exact absurd (hxf.symm.trans hx) Bool.false_ne_true
    · exact Or.inr ⟨Fin.init y, hG₁, by simp [← hyt]⟩
    · exact absurd (hxf.symm.trans hx) Bool.false_ne_true
    · have hinit : Fin.init y = μ.symm (Fin.init x) :=
        ((Equiv.symm_apply_eq μ).mpr hμ).symm
      exact Or.inl (by simpa [← hyf, hinit] using (Fin.snoc_init_self y).symm)
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hx, Fin.snoc_last _ _, by simp⟩))
    · exact Or.inr (Or.inl ⟨hx, Fin.snoc_last _ _, by simpa using hv⟩)

/-- Neighborhood cardinality of a `false`-layer vertex in
`PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem ncard_neighborSet_twistJoin_of_last_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = false) :
    ((twistJoin G₀ G₁ μ).neighborSet x).ncard = (G₀.neighborSet (Fin.init x)).ncard + 1 := by
  rw [neighborSet_twistJoin_of_last_false G₀ G₁ μ hx]
  have hnotmem :
      (Fin.snoc (μ (Fin.init x)) true : Fin (n + 1) → Bool) ∉
        (fun v ↦ (Fin.snoc v false : Fin (n + 1) → Bool)) '' G₀.neighborSet (Fin.init x) := by
    rintro ⟨v, _, hv⟩
    have hlast := congrFun hv (Fin.last n)
    simp at hlast
  rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
    Set.ncard_image_of_injective _ (Fin.snoc_left_injective (α := fun _ ↦ Bool) false)]

/-- Neighborhood cardinality of a `true`-layer vertex in
`PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem ncard_neighborSet_twistJoin_of_last_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = true) :
    ((twistJoin G₀ G₁ μ).neighborSet x).ncard = (G₁.neighborSet (Fin.init x)).ncard + 1 := by
  rw [neighborSet_twistJoin_of_last_true G₀ G₁ μ hx]
  have hnotmem :
      (Fin.snoc (μ.symm (Fin.init x)) false : Fin (n + 1) → Bool) ∉
        (fun v ↦ (Fin.snoc v true : Fin (n + 1) → Bool)) '' G₁.neighborSet (Fin.init x) := by
    rintro ⟨v, _, hv⟩
    have hlast := congrFun hv (Fin.last n)
    simp at hlast
  rw [Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
    Set.ncard_image_of_injective _ (Fin.snoc_left_injective (α := fun _ ↦ Bool) true)]

/-- Degree of a `false`-layer vertex in `PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem degree_twistJoin_of_last_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) [(twistJoin G₀ G₁ μ).LocallyFinite] [G₀.LocallyFinite]
    {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = false) :
    (twistJoin G₀ G₁ μ).degree x = G₀.degree (Fin.init x) + 1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet,
    ncard_neighborSet_twistJoin_of_last_false G₀ G₁ μ hx]

/-- Degree of a `true`-layer vertex in `PaperLib.SimpleGraph.twistJoin G₀ G₁ μ`. -/
theorem degree_twistJoin_of_last_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) [(twistJoin G₀ G₁ μ).LocallyFinite] [G₁.LocallyFinite]
    {x : Fin (n + 1) → Bool} (hx : x (Fin.last n) = true) :
    (twistJoin G₀ G₁ μ).degree x = G₁.degree (Fin.init x) + 1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet,
    ncard_neighborSet_twistJoin_of_last_true G₀ G₁ μ hx]

/-- The twisted join of two `d`-regular graphs is `(d + 1)`-regular. -/
theorem isRegularOfDegree_twistJoin {n d : ℕ} {G₀ G₁ : SimpleGraph (Fin n → Bool)}
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) [G₀.LocallyFinite] [G₁.LocallyFinite]
    [(twistJoin G₀ G₁ μ).LocallyFinite] (h₀ : G₀.IsRegularOfDegree d)
    (h₁ : G₁.IsRegularOfDegree d) :
    (twistJoin G₀ G₁ μ).IsRegularOfDegree (d + 1) := by
  intro x
  cases hx : x (Fin.last n)
  · rw [degree_twistJoin_of_last_false G₀ G₁ μ hx, h₀ (Fin.init x)]
  · rw [degree_twistJoin_of_last_true G₀ G₁ μ hx, h₁ (Fin.init x)]

/-- The twisted join `twistJoin G₀ G₁ μ` is connected whenever `G₀` is connected (every vertex
in the `true`-layer has a cross-edge into the `false`-layer via `μ.symm`). -/
theorem connected_twistJoin {n : ℕ} {G₀ G₁ : SimpleGraph (Fin n → Bool)}
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (h₀ : G₀.Connected) :
    (twistJoin G₀ G₁ μ).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  have htoFalse : ∀ z : Fin (n + 1) → Bool,
      ∃ u : Fin n → Bool, (twistJoin G₀ G₁ μ).Reachable z (Fin.snoc u false) := by
    intro z
    cases hz : z (Fin.last n)
    · refine ⟨Fin.init z, ?_⟩
      rw [show (Fin.snoc (Fin.init z) false : Fin (n + 1) → Bool) = z by simp [← hz]]
    · refine ⟨μ.symm (Fin.init z), Adj.reachable ?_⟩
      rw [twistJoin_adj]
      exact Or.inr (Or.inr (Or.inr ⟨hz, Fin.snoc_last _ _, by simp⟩))
  obtain ⟨u, hxu⟩ := htoFalse x
  obtain ⟨v, hyv⟩ := htoFalse y
  have huv : (twistJoin G₀ G₁ μ).Reachable (Fin.snoc u false) (Fin.snoc v false) := by
    simpa using (h₀ u v).map (twistJoinEmbFalse G₀ G₁ μ).toHom
  exact (hxu.trans huv).trans hyv.symm

/-- Every vertex `x` in `twistJoin G₀ G₁ μ` has a unique neighbor whose last coordinate differs
from `x (Fin.last n)`. -/
theorem existsUnique_twin_twistJoin {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (x : Fin (n + 1) → Bool) :
    ∃! y, (twistJoin G₀ G₁ μ).Adj x y ∧ y (Fin.last n) ≠ x (Fin.last n) := by
  cases hx : x (Fin.last n)
  · refine ⟨Fin.snoc (μ (Fin.init x)) true,
      ⟨(twistJoin_adj G₀ G₁ μ).mpr (Or.inr (Or.inr (Or.inl ⟨hx, Fin.snoc_last _ _, by simp⟩))),
        by simp⟩, ?_⟩
    rintro y ⟨hadj, hne⟩
    have hy : y (Fin.last n) = true := by cases hyl : y (Fin.last n) <;> simp_all
    rw [twistJoin_adj] at hadj
    rcases hadj with ⟨_, hyf, _⟩ | ⟨hxt, _, _⟩ | ⟨_, _, hinit⟩ | ⟨hxt, _, _⟩
    · exact absurd (hyf.symm.trans hy) Bool.false_ne_true
    · exact absurd (hx.symm.trans hxt) Bool.false_ne_true
    · simpa [← hy, hinit] using (Fin.snoc_init_self y).symm
    · exact absurd (hx.symm.trans hxt) Bool.false_ne_true
  · refine ⟨Fin.snoc (μ.symm (Fin.init x)) false,
      ⟨(twistJoin_adj G₀ G₁ μ).mpr (Or.inr (Or.inr (Or.inr ⟨hx, Fin.snoc_last _ _, by simp⟩))),
        by simp⟩, ?_⟩
    rintro y ⟨hadj, hne⟩
    have hy : y (Fin.last n) = false := by cases hyl : y (Fin.last n) <;> simp_all
    rw [twistJoin_adj] at hadj
    rcases hadj with ⟨hxf, _, _⟩ | ⟨_, hyt, _⟩ | ⟨hxf, _, _⟩ | ⟨_, _, hinit⟩
    · exact absurd (hxf.symm.trans hx) Bool.false_ne_true
    · exact absurd (hy.symm.trans hyt) Bool.false_ne_true
    · exact absurd (hxf.symm.trans hx) Bool.false_ne_true
    · have hinit' : Fin.init y = μ.symm (Fin.init x) :=
        ((Equiv.symm_apply_eq μ).mpr hinit).symm
      simpa [← hy, hinit'] using (Fin.snoc_init_self y).symm

/-- The `false`-layer `{x | x (Fin.last n) = false}` is a zero forcing set of
`twistJoin G₀ G₁ μ` (forcing the entire `true`-layer in a single synchronous step). -/
theorem isZeroForcingSet_twistJoin_copy_false {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (twistJoin G₀ G₁ μ).IsZeroForcingSet {x | x (Fin.last n) = false} := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  refine (twistJoin G₀ G₁ μ).zeroForcingStep_subset_zeroForcingClosure _ ?_
  rw [mem_zeroForcingStep]
  by_cases hy : y (Fin.last n) = false
  · exact Or.inl hy
  · right
    have hyt : y (Fin.last n) = true := by cases hyl : y (Fin.last n) <;> simp_all
    let x : Fin (n + 1) → Bool := Fin.snoc (μ.symm (Fin.init y)) false
    refine ⟨x, ((twistJoin G₀ G₁ μ).zeroForces_iff _ x y).mpr ⟨by simp [x], hy, ?_, ?_⟩⟩
    · rw [twistJoin_adj]
      exact Or.inr (Or.inr (Or.inl ⟨by simp [x], hyt, by simp [x]⟩))
    · intro w hadj hw
      have hne : w (Fin.last n) ≠ x (Fin.last n) := by
        cases hwl : w (Fin.last n) <;> simp_all [x]
      obtain ⟨_, _, huniq⟩ := existsUnique_twin_twistJoin G₀ G₁ μ x
      have hy_adj : (twistJoin G₀ G₁ μ).Adj x y := by
        rw [twistJoin_adj]
        exact Or.inr (Or.inr (Or.inl ⟨by simp [x], hyt, by simp [x]⟩))
      have hy_ne : y (Fin.last n) ≠ x (Fin.last n) := by simp [x, hyt]
      exact (huniq w ⟨hadj, hne⟩).trans (huniq y ⟨hy_adj, hy_ne⟩).symm

/-- The `true`-layer `{x | x (Fin.last n) = true}` is also a zero forcing set of
`twistJoin G₀ G₁ μ`. -/
theorem isZeroForcingSet_twistJoin_copy_true {n : ℕ} (G₀ G₁ : SimpleGraph (Fin n → Bool))
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (twistJoin G₀ G₁ μ).IsZeroForcingSet {x | x (Fin.last n) = true} := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  refine (twistJoin G₀ G₁ μ).zeroForcingStep_subset_zeroForcingClosure _ ?_
  rw [mem_zeroForcingStep]
  by_cases hy : y (Fin.last n) = true
  · exact Or.inl hy
  · right
    have hyf : y (Fin.last n) = false := by cases hyl : y (Fin.last n) <;> simp_all
    let x : Fin (n + 1) → Bool := Fin.snoc (μ (Fin.init y)) true
    refine ⟨x, ((twistJoin G₀ G₁ μ).zeroForces_iff _ x y).mpr ⟨by simp [x], hy, ?_, ?_⟩⟩
    · rw [twistJoin_adj]
      exact Or.inr (Or.inr (Or.inr ⟨by simp [x], hyf, by simp [x]⟩))
    · intro w hadj hw
      have hne : w (Fin.last n) ≠ x (Fin.last n) := by
        cases hwl : w (Fin.last n) <;> simp_all [x]
      obtain ⟨_, _, huniq⟩ := existsUnique_twin_twistJoin G₀ G₁ μ x
      have hy_adj : (twistJoin G₀ G₁ μ).Adj x y := by
        rw [twistJoin_adj]
        exact Or.inr (Or.inr (Or.inr ⟨by simp [x], hyf, by simp [x]⟩))
      have hy_ne : y (Fin.last n) ≠ x (Fin.last n) := by simp [x, hyf]
      exact (huniq w ⟨hadj, hne⟩).trans (huniq y ⟨hy_adj, hy_ne⟩).symm

end TwistJoin

/-! ### 2. Twisted Hypercubes -/

section TwistedHypercubes

/-- A graph `G : SimpleGraph (Fin n → Bool)` is an **$n$-dimensional twisted hypercube** if
for `n = 0` it equals `⊥`, and for `n + 1` it is a twisted join `twistJoin G₀ G₁ μ` of two
`n`-dimensional twisted hypercubes `G₀` and `G₁`. -/
@[expose]
def IsTwistedHypercube : ∀ {n : ℕ}, SimpleGraph (Fin n → Bool) → Prop
  | 0, G => G = ⊥
  | _ + 1, G => ∃ G₀ G₁ μ, IsTwistedHypercube G₀ ∧ IsTwistedHypercube G₁ ∧ G = twistJoin G₀ G₁ μ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTwistedHypercube` at dimension `0`. -/
theorem isTwistedHypercube_zero_def (G : SimpleGraph (Fin 0 → Bool)) :
    IsTwistedHypercube G = (G = ⊥) :=
  rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTwistedHypercube` at successor dimension
`n + 1`. -/
theorem isTwistedHypercube_succ_def {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    IsTwistedHypercube G =
      (∃ G₀ G₁ μ, IsTwistedHypercube G₀ ∧ IsTwistedHypercube G₁ ∧ G = twistJoin G₀ G₁ μ) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTwistedHypercube` in dimension `0`. -/
@[simp]
theorem isTwistedHypercube_zero_iff (G : SimpleGraph (Fin 0 → Bool)) :
    IsTwistedHypercube G ↔ G = ⊥ :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTwistedHypercube` in dimension `n + 1`. -/
theorem isTwistedHypercube_succ_iff {n : ℕ} (G : SimpleGraph (Fin (n + 1) → Bool)) :
    IsTwistedHypercube G ↔
      ∃ G₀ G₁ μ, IsTwistedHypercube G₀ ∧ IsTwistedHypercube G₁ ∧ G = twistJoin G₀ G₁ μ :=
  Iff.rfl

/-- Constructor lemma: the twisted join of two `n`-dimensional twisted hypercubes is an
`(n + 1)`-dimensional twisted hypercube. -/
theorem isTwistedHypercube_twistJoin {n : ℕ} {G₀ G₁ : SimpleGraph (Fin n → Bool)}
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (h₀ : IsTwistedHypercube G₀)
    (h₁ : IsTwistedHypercube G₁) :
    IsTwistedHypercube (twistJoin G₀ G₁ μ) :=
  ⟨G₀, G₁, μ, h₀, h₁, rfl⟩

/-- Every hypercube graph `SimpleGraph.hypercubeGraph n` is a twisted hypercube. -/
theorem isTwistedHypercube_hypercubeGraph (n : ℕ) :
    IsTwistedHypercube (hypercubeGraph n) := by
  induction n with
  | zero => exact (isTwistedHypercube_zero_iff _).mpr (hypercubeGraph_eq_bot_iff.mpr rfl)
  | succ n ih =>
    rw [← twistJoin_refl_hypercubeGraph n]
    exact isTwistedHypercube_twistJoin (Equiv.refl _) ih ih

/-- Every vertex in an `n`-dimensional twisted hypercube has neighborhood cardinality `n`. -/
theorem IsTwistedHypercube.ncard_neighborSet :
    ∀ {n : ℕ} {G : SimpleGraph (Fin n → Bool)},
      IsTwistedHypercube G → ∀ x : Fin n → Bool, (G.neighborSet x).ncard = n
  | 0, G, hG, x => by
    rw [(isTwistedHypercube_zero_iff G).mp hG]
    simp
  | n + 1, G, hG, x => by
    obtain ⟨G₀, G₁, μ, h₀, h₁, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
    cases hx : x (Fin.last n)
    · rw [ncard_neighborSet_twistJoin_of_last_false G₀ G₁ μ hx,
        IsTwistedHypercube.ncard_neighborSet h₀ (Fin.init x)]
    · rw [ncard_neighborSet_twistJoin_of_last_true G₀ G₁ μ hx,
        IsTwistedHypercube.ncard_neighborSet h₁ (Fin.init x)]

/-- Every `n`-dimensional twisted hypercube is `n`-regular. -/
theorem IsTwistedHypercube.isRegularOfDegree {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    [G.LocallyFinite] (hG : IsTwistedHypercube G) :
    G.IsRegularOfDegree n := fun x ↦ by
  rw [← G.ncard_neighborSet]
  exact hG.ncard_neighborSet x

/-- Every `n`-dimensional twisted hypercube has edge set cardinality `n * 2 ^ (n - 1)`. -/
theorem IsTwistedHypercube.ncard_edgeSet {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) :
    G.edgeSet.ncard = n * 2 ^ (n - 1) := by
  classical
  have htwo : 2 * #G.edgeFinset = 2 ^ n * n := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hG.isRegularOfDegree.degree_eq]
  rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard] at htwo
  cases n with
  | zero => omega
  | succ m =>
    have hpow : 2 ^ (m + 1) * (m + 1) = 2 * ((m + 1) * 2 ^ m) := by ring
    simp only [Nat.add_sub_cancel]
    omega

/-- Every `n`-dimensional twisted hypercube has exactly `n * 2 ^ (n - 1)` edges. -/
theorem IsTwistedHypercube.card_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    [Fintype G.edgeSet] (hG : IsTwistedHypercube G) :
    #G.edgeFinset = n * 2 ^ (n - 1) := by
  rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  exact hG.ncard_edgeSet

/-- Every twisted hypercube is connected. -/
theorem IsTwistedHypercube.connected :
    ∀ {n : ℕ} {G : SimpleGraph (Fin n → Bool)}, IsTwistedHypercube G → G.Connected
  | 0, _, _ => Connected.of_subsingleton
  | _ + 1, G, hG => by
    obtain ⟨G₀, G₁, μ, h₀, _, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
    exact connected_twistJoin μ (IsTwistedHypercube.connected h₀)

/-- Every vertex in an `(n + 1)`-dimensional twisted hypercube has a unique neighbor with opposite
last coordinate. -/
theorem IsTwistedHypercube.existsUnique_twin {n : ℕ} {G : SimpleGraph (Fin (n + 1) → Bool)}
    (hG : IsTwistedHypercube G) (x : Fin (n + 1) → Bool) :
    ∃! y, G.Adj x y ∧ y (Fin.last n) ≠ x (Fin.last n) := by
  obtain ⟨G₀, G₁, μ, _, _, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
  exact existsUnique_twin_twistJoin G₀ G₁ μ x

/-- The `false`-layer `{x | x (Fin.last n) = false}` is a zero forcing set of every
`(n + 1)`-dimensional twisted hypercube. -/
theorem IsTwistedHypercube.isZeroForcingSet_copy_false {n : ℕ}
    {G : SimpleGraph (Fin (n + 1) → Bool)} (hG : IsTwistedHypercube G) :
    G.IsZeroForcingSet {x | x (Fin.last n) = false} := by
  obtain ⟨G₀, G₁, μ, _, _, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
  exact isZeroForcingSet_twistJoin_copy_false G₀ G₁ μ

/-- The `true`-layer `{x | x (Fin.last n) = true}` is a zero forcing set of every
`(n + 1)`-dimensional twisted hypercube. -/
theorem IsTwistedHypercube.isZeroForcingSet_copy_true {n : ℕ}
    {G : SimpleGraph (Fin (n + 1) → Bool)} (hG : IsTwistedHypercube G) :
    G.IsZeroForcingSet {x | x (Fin.last n) = true} := by
  obtain ⟨G₀, G₁, μ, _, _, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
  exact isZeroForcingSet_twistJoin_copy_true G₀ G₁ μ

/-- Every `n`-dimensional twisted hypercube with `1 ≤ n` satisfies
`G.zeroForcingNumber ≤ 2 ^ (n - 1)`. -/
theorem IsTwistedHypercube.zeroForcingNumber_le {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) :
    G.zeroForcingNumber ≤ 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hzf : G.IsZeroForcingSet {x : Fin (m + 1) → Bool | x (Fin.last m) = false} :=
      hG.isZeroForcingSet_copy_false
    let f : (Fin m → Bool) → (Fin (m + 1) → Bool) := fun u ↦ Fin.snoc u false
    have hrange : {x : Fin (m + 1) → Bool | x (Fin.last m) = false} = Set.range f := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_range, f]
      exact ⟨fun hx ↦ ⟨Fin.init x, by simp [← hx]⟩, fun ⟨u, hu⟩ ↦ by simp [← hu]⟩
    have hinj : Function.Injective f := Fin.snoc_left_injective (α := fun _ ↦ Bool) false
    have hcard : ({x : Fin (m + 1) → Bool | x (Fin.last m) = false}).ncard = 2 ^ m := by
      rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      simp
    simpa [hcard] using G.zeroForcingNumber_le_of_isZeroForcingSet hzf

private lemma card_fin_bool_eq_two_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin n → Bool) = 2 * 2 ^ (n - 1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin]
  cases n with
  | zero => omega
  | succ m => simp [pow_succ']

/-- Dual lower bound on the Z-Grundy domination number of an `n`-dimensional twisted hypercube:
`2 ^ (n - 1) ≤ G.zGrundyDominationNumber` for `1 ≤ n`. -/
theorem IsTwistedHypercube.le_zGrundyDominationNumber {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) :
    2 ^ (n - 1) ≤ G.zGrundyDominationNumber := by
  have hdual := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  have hzf := hG.zeroForcingNumber_le hn
  have hcard := card_fin_bool_eq_two_mul_pow hn
  omega

end TwistedHypercubes

/-! ### 3. Exact Zero Forcing Number of the Hypercube Graph $Q_n$ -/

section HypercubeZeroForcing

/-- Hao Huang's signed hypercube matrix `PaperLib.Matrix.huangMatrix n` belongs to
`(hypercubeGraph n).symmPattern ℝ`. -/
theorem huangMatrix_mem_symmPattern (n : ℕ) :
    PaperLib.Matrix.huangMatrix n ∈ (hypercubeGraph n).symmPattern ℝ := by
  rw [mem_symmPattern_iff]
  refine ⟨PaperLib.Matrix.isSymm_huangMatrix n, fun x y _ ↦ ?_⟩
  rw [← abs_ne_zero, PaperLib.Matrix.abs_huangMatrix_apply, _root_.SimpleGraph.adjMatrix_apply]
  split_ifs with hadj
  · exact ⟨fun _ ↦ hadj, fun _ ↦ one_ne_zero⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hadj⟩

/-- Shifting `PaperLib.Matrix.huangMatrix n` by `Real.sqrt n • 1` preserves membership in
`(hypercubeGraph n).symmPattern ℝ`. -/
theorem huangMatrix_sub_sqrt_mem_symmPattern (n : ℕ) :
    PaperLib.Matrix.huangMatrix n - Real.sqrt n • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) ∈
      (hypercubeGraph n).symmPattern ℝ := by
  rw [Matrix.smul_one_eq_diagonal]
  exact sub_diagonal_mem_symmPattern (hypercubeGraph n) ℝ
    (huangMatrix_mem_symmPattern n) (fun _ ↦ Real.sqrt n)

/-- For `1 ≤ n`, the kernel of `(PaperLib.Matrix.huangMatrix n - Real.sqrt n • 1).mulVecLin` has
dimension at least `2 ^ (n - 1)`. -/
theorem le_finrank_ker_huangMatrix_sub_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤
      Module.finrank ℝ
        (LinearMap.ker
          (PaperLib.Matrix.huangMatrix n -
            Real.sqrt n • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)).mulVecLin) := by
  let V := Fin n → Bool
  let A := PaperLib.Matrix.huangMatrix n
  let M : Matrix V V ℝ := A - Real.sqrt n • (1 : Matrix V V ℝ)
  let hA : A.IsHermitian := PaperLib.Matrix.isHermitian_huangMatrix n
  have hcard : Fintype.card V = 2 * 2 ^ (n - 1) := card_fin_bool_eq_two_mul_pow hn
  have hle_card : 2 ^ (n - 1) ≤ Fintype.card V := by omega
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (2 ^ (n - 1)) → V := fun j ↦ e (Fin.castLE hle_card j)
  have hidx_inj : Function.Injective idx := e.injective.comp (Fin.castLE_injective hle_card)
  let v : Fin (2 ^ (n - 1)) → V → ℝ := fun j ↦ ⇑(hA.eigenvectorBasis (idx j))
  have hv_mem : ∀ j, v j ∈ LinearMap.ker M.mulVecLin := by
    intro j
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have heig : hA.eigenvalues (idx j) = Real.sqrt n := by
      have hk : hA.eigenvalues (e (Fin.castLE hle_card j)) =
          hA.eigenvalues₀ (Fin.castLE hle_card j) := by
        change hA.eigenvalues₀ (e.symm (e (Fin.castLE hle_card j))) =
          hA.eigenvalues₀ (Fin.castLE hle_card j)
        rw [Equiv.symm_apply_apply]
      rw [show idx j = e (Fin.castLE hle_card j) from rfl, hk,
        PaperLib.Matrix.eigenvalues₀_huangMatrix hn (Fin.castLE hle_card j)]
      simp [Fin.val_castLE, j.isLt]
    have hmul : A *ᵥ (v j) = Real.sqrt n • (v j) := by
      simpa [v, heig] using hA.mulVec_eigenvectorBasis (idx j)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]
  have hv_indep : LinearIndependent ℝ v := by
    have hbasis : LinearIndependent ℝ (fun i : V ↦ hA.eigenvectorBasis i) :=
      hA.eigenvectorBasis.toBasis.linearIndependent
    have hcomp : LinearIndependent ℝ (fun j : Fin (2 ^ (n - 1)) ↦ hA.eigenvectorBasis (idx j)) :=
      hbasis.comp idx hidx_inj
    have hmap : LinearIndependent ℝ
        (fun j ↦ (WithLp.linearEquiv 2 ℝ (V → ℝ)) (hA.eigenvectorBasis (idx j))) :=
      hcomp.map' (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap (LinearEquiv.ker _)
    exact hmap
  let u : Fin (2 ^ (n - 1)) → LinearMap.ker M.mulVecLin := fun j ↦ ⟨v j, hv_mem j⟩
  have hu_indep : LinearIndependent ℝ u :=
    LinearIndependent.of_comp (LinearMap.ker M.mulVecLin).subtype hv_indep
  simpa [Fintype.card_fin] using hu_indep.fintype_card_le_finrank

/-- For `1 ≤ n`, the real maximum nullity of `hypercubeGraph n` is at least `2 ^ (n - 1)`. -/
theorem le_maxNullity_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ PaperLib.SimpleGraph.maxNullity (hypercubeGraph n) ℝ :=
  (le_finrank_ker_huangMatrix_sub_sqrt hn).trans
    (PaperLib.SimpleGraph.le_maxNullity (huangMatrix_sub_sqrt_mem_symmPattern n))

/-- **Exact zero forcing number of the $n$-dimensional hypercube graph**: for every `1 ≤ n`,
$Z(Q_n) = 2^{n-1}$. -/
@[simp]
theorem zeroForcingNumber_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).zeroForcingNumber = 2 ^ (n - 1) := by
  refine le_antisymm
    ((isTwistedHypercube_hypercubeGraph n).zeroForcingNumber_le hn) ?_
  exact (le_maxNullity_hypercubeGraph hn).trans
    (PaperLib.SimpleGraph.maxNullity_le_zeroForcingNumber (hypercubeGraph n) ℝ)

/-- Exact real maximum nullity of `hypercubeGraph n` for `1 ≤ n`: $M(Q_n; \mathbb{R}) = 2^{n-1}$. -/
@[simp]
theorem maxNullity_hypercubeGraph_real {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.SimpleGraph.maxNullity (hypercubeGraph n) ℝ = 2 ^ (n - 1) := by
  refine le_antisymm ?_ (le_maxNullity_hypercubeGraph hn)
  exact (PaperLib.SimpleGraph.maxNullity_le_zeroForcingNumber (hypercubeGraph n) ℝ).trans_eq
    (zeroForcingNumber_hypercubeGraph hn)

/-- Exact real minimum rank of `hypercubeGraph n` for `1 ≤ n`:
$\mathrm{mr}(Q_n; \mathbb{R}) = 2^{n-1}$. -/
@[simp]
theorem minRank_hypercubeGraph_real {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).minRank ℝ = 2 ^ (n - 1) := by
  have hrn := PaperLib.SimpleGraph.minRank_add_maxNullity_eq_card (hypercubeGraph n) ℝ
  rw [maxNullity_hypercubeGraph_real hn] at hrn
  have hcard := card_fin_bool_eq_two_mul_pow hn
  omega

/-- Exact Z-Grundy domination number of `hypercubeGraph n` for `1 ≤ n`:
$\gamma_{\mathrm{gr}}^Z(Q_n) = 2^{n-1}$. -/
@[simp]
theorem zGrundyDominationNumber_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).zGrundyDominationNumber = 2 ^ (n - 1) := by
  have hdual := (hypercubeGraph n).zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  rw [zeroForcingNumber_hypercubeGraph hn] at hdual
  have hcard := card_fin_bool_eq_two_mul_pow hn
  omega

/-- Base evaluation at `n = 0`: `(hypercubeGraph 0).zeroForcingNumber = 1`. -/
@[simp]
theorem zeroForcingNumber_hypercubeGraph_zero :
    (hypercubeGraph 0).zeroForcingNumber = 1 := by
  rw [hypercubeGraph_eq_bot_iff.mpr rfl, zeroForcingNumber_bot]
  simp [Nat.card_eq_fintype_card]

end HypercubeZeroForcing

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- A concrete twisted $3$-cube formed by swapping the cross-matching of two $2$-cubes along the
adjacent pair `(false, false)` and `(false, true)`. -/
@[expose]
def twistedThreeCube : SimpleGraph (Fin 3 → Bool) :=
  twistJoin (hypercubeGraph 2) (hypercubeGraph 2)
    (Equiv.swap (fun _ ↦ false) (fun i ↦ decide (i = 1)))

/-- Definitional expansion of `PaperLib.SimpleGraph.twistedThreeCube`. -/
theorem twistedThreeCube_def :
    twistedThreeCube =
      twistJoin (hypercubeGraph 2) (hypercubeGraph 2)
        (Equiv.swap (fun _ ↦ false) (fun i ↦ decide (i = 1))) :=
  rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.twistedThreeCube`. -/
instance instDecidableRelTwistedThreeCubeAdj : DecidableRel twistedThreeCube.Adj :=
  instDecidableRelTwistJoinAdj (hypercubeGraph 2) (hypercubeGraph 2) _

/-- `PaperLib.SimpleGraph.twistedThreeCube` is a $3$-dimensional twisted hypercube. -/
theorem isTwistedHypercube_twistedThreeCube : IsTwistedHypercube twistedThreeCube :=
  isTwistedHypercube_twistJoin _
    (isTwistedHypercube_hypercubeGraph 2) (isTwistedHypercube_hypercubeGraph 2)

/-- `PaperLib.SimpleGraph.twistedThreeCube` is $3$-regular. -/
theorem isRegularOfDegree_twistedThreeCube : twistedThreeCube.IsRegularOfDegree 3 :=
  isTwistedHypercube_twistedThreeCube.isRegularOfDegree

/-- `PaperLib.SimpleGraph.twistedThreeCube` is connected. -/
theorem connected_twistedThreeCube : twistedThreeCube.Connected :=
  isTwistedHypercube_twistedThreeCube.connected

/-- `PaperLib.SimpleGraph.twistedThreeCube` contains an odd ($5$-)cycle and is therefore not
bipartite. -/
theorem not_isBipartite_twistedThreeCube : ¬ twistedThreeCube.IsBipartite := by
  rintro ⟨c⟩
  let u₀₀ : Fin 2 → Bool := fun _ ↦ false
  let u₀₁ : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let u₁₀ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let v₀ : Fin 3 → Bool := Fin.snoc u₀₀ false
  let v₁ : Fin 3 → Bool := Fin.snoc u₀₁ false
  let v₂ : Fin 3 → Bool := Fin.snoc u₀₀ true
  let v₃ : Fin 3 → Bool := Fin.snoc u₁₀ true
  let v₄ : Fin 3 → Bool := Fin.snoc u₁₀ false
  have hadj₀₁ : twistedThreeCube.Adj v₀ v₁ := by
    rw [twistedThreeCube_def, twistJoin_adj_snoc_false, hypercubeGraph_adj]
    refine ⟨1, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [u₀₀, u₀₁]
  have hadj₁₂ : twistedThreeCube.Adj v₁ v₂ := by
    rw [twistedThreeCube_def, twistJoin_adj_snoc_false_true]
    change u₀₀ = Equiv.swap u₀₀ u₀₁ u₀₁
    simp
  have hadj₂₃ : twistedThreeCube.Adj v₂ v₃ := by
    rw [twistedThreeCube_def, twistJoin_adj_snoc_true, hypercubeGraph_adj]
    refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [u₀₀, u₁₀]
  have hadj₃₄ : twistedThreeCube.Adj v₃ v₄ := by
    rw [twistedThreeCube_def, twistJoin_adj_snoc_true_false]
    change u₁₀ = Equiv.swap u₀₀ u₀₁ u₁₀
    have hne₀ : u₁₀ ≠ u₀₀ := fun h ↦ absurd (congrFun h 0) (by decide)
    have hne₁ : u₁₀ ≠ u₀₁ := fun h ↦ absurd (congrFun h 0) (by decide)
    exact (Equiv.swap_apply_of_ne_of_ne hne₀ hne₁).symm
  have hadj₄₀ : twistedThreeCube.Adj v₄ v₀ := by
    rw [twistedThreeCube_def, twistJoin_adj_snoc_false, hypercubeGraph_adj]
    refine ⟨0, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> simp_all [u₁₀, u₀₀]
  have h01 : c v₀ ≠ c v₁ := c.valid hadj₀₁
  have h12 : c v₁ ≠ c v₂ := c.valid hadj₁₂
  have h23 : c v₂ ≠ c v₃ := c.valid hadj₂₃
  have h34 : c v₃ ≠ c v₄ := c.valid hadj₃₄
  have h40 : c v₄ ≠ c v₀ := c.valid hadj₄₀
  have hc : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases hc (c v₀) with h0 | h0 <;>
    rcases hc (c v₁) with h1 | h1 <;>
    rcases hc (c v₂) with h2 | h2 <;>
    rcases hc (c v₃) with h3 | h3 <;>
    rcases hc (c v₄) with h4 | h4 <;>
    simp_all

/-- `PaperLib.SimpleGraph.twistedThreeCube` is not equal to `hypercubeGraph 3`. -/
theorem twistedThreeCube_ne_hypercubeGraph : twistedThreeCube ≠ hypercubeGraph 3 :=
  fun h ↦ not_isBipartite_twistedThreeCube (h ▸ isBipartite_hypercubeGraph 3)

/-- `PaperLib.SimpleGraph.twistedThreeCube` is not even isomorphic to `hypercubeGraph 3`. -/
theorem isEmpty_iso_twistedThreeCube_hypercubeGraph :
    IsEmpty (twistedThreeCube ≃g hypercubeGraph 3) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨c⟩ := isBipartite_hypercubeGraph 3
  exact not_isBipartite_twistedThreeCube ⟨c.comp e.toHom⟩

private lemma isNClique_three_of_adj {α : Type*} [DecidableEq α] {H : SimpleGraph α}
    {a b c : α} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    H.IsNClique 3 {a, b, c} := by
  refine ⟨?_, Finset.card_eq_three.mpr
    ⟨a, b, c, H.ne_of_adj hab, H.ne_of_adj hac, H.ne_of_adj hbc, rfl⟩⟩
  intro u hu v hv huv
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | exact hab | exact hab.symm | exact hac |
      exact hac.symm | exact hbc | exact hbc.symm

private lemma twistJoin_adj_diff_last_unique {n : ℕ} {G₀ G₁ : SimpleGraph (Fin n → Bool)}
    {μ : (Fin n → Bool) ≃ (Fin n → Bool)} {x y z : Fin (n + 1) → Bool}
    (hxy : (twistJoin G₀ G₁ μ).Adj x y) (hxz : (twistJoin G₀ G₁ μ).Adj x z)
    (hy : y (Fin.last n) ≠ x (Fin.last n)) (hz : z (Fin.last n) ≠ x (Fin.last n)) :
    y = z := by
  obtain ⟨_, _, huniq⟩ := existsUnique_twin_twistJoin G₀ G₁ μ x
  exact (huniq y ⟨hxy, hy⟩).trans (huniq z ⟨hxz, hz⟩).symm

private lemma triangle_free_twistJoin {n : ℕ} {G₀ G₁ : SimpleGraph (Fin n → Bool)}
    (μ : (Fin n → Bool) ≃ (Fin n → Bool)) (h₀ : G₀.CliqueFree 3) (h₁ : G₁.CliqueFree 3) :
    (twistJoin G₀ G₁ μ).CliqueFree 3 := by
  classical
  intro s hs
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hclique : ∀ {u v}, u ∈ ({a, b, c} : Finset _) → v ∈ ({a, b, c} : Finset _) → u ≠ v →
      (twistJoin G₀ G₁ μ).Adj u v := fun hu hv hne ↦ hs.isClique hu hv hne
  have hab_adj := hclique (by simp) (by simp) hab
  have hac_adj := hclique (by simp) (by simp) hac
  have hbc_adj := hclique (by simp) (by simp) hbc
  cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> cases hc : c (Fin.last n)
  · exact h₀ {Fin.init a, Fin.init b, Fin.init c}
      (isNClique_three_of_adj (by simpa [ha, hb] using hab_adj)
        (by simpa [ha, hc] using hac_adj) (by simpa [hb, hc] using hbc_adj))
  · exact hab (twistJoin_adj_diff_last_unique hac_adj.symm hbc_adj.symm (by simp [ha, hc])
      (by simp [hb, hc]))
  · exact hac (twistJoin_adj_diff_last_unique hab_adj.symm hbc_adj (by simp [ha, hb])
      (by simp [hc, hb]))
  · exact hbc (twistJoin_adj_diff_last_unique hab_adj hac_adj (by simp [hb, ha])
      (by simp [hc, ha]))
  · exact hbc (twistJoin_adj_diff_last_unique hab_adj hac_adj (by simp [hb, ha])
      (by simp [hc, ha]))
  · exact hac (twistJoin_adj_diff_last_unique hab_adj.symm hbc_adj (by simp [ha, hb])
      (by simp [hc, hb]))
  · exact hab (twistJoin_adj_diff_last_unique hac_adj.symm hbc_adj.symm (by simp [ha, hc])
      (by simp [hb, hc]))
  · exact h₁ {Fin.init a, Fin.init b, Fin.init c}
      (isNClique_three_of_adj (by simpa [ha, hb] using hab_adj)
        (by simpa [ha, hc] using hac_adj) (by simpa [hb, hc] using hbc_adj))

/-- Every twisted hypercube is triangle-free (`CliqueFree 3`). -/
theorem IsTwistedHypercube.cliqueFree_three :
    ∀ {n : ℕ} {G : SimpleGraph (Fin n → Bool)}, IsTwistedHypercube G → G.CliqueFree 3
  | 0, _, _ => fun s hs ↦ by
    have hle : s.card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ s
    have hcard : Fintype.card (Fin 0 → Bool) = 1 := by simp
    have hs3 := hs.card_eq
    omega
  | _ + 1, G, hG => by
    obtain ⟨G₀, G₁, μ, h₀, h₁, rfl⟩ := (isTwistedHypercube_succ_iff G).mp hG
    exact triangle_free_twistJoin μ
      (IsTwistedHypercube.cliqueFree_three h₀) (IsTwistedHypercube.cliqueFree_three h₁)

private lemma twistedThreeCube_zeroForces_eq_insert {B : Set (Fin 3 → Bool)} {u v : Fin 3 → Bool}
    (hzf : twistedThreeCube.ZeroForces B u v) (hBle : B.ncard ≤ 3) :
    insert u (twistedThreeCube.neighborSet u \ {v}) = B ∧ B.ncard = 3 := by
  obtain ⟨huB, _, huv, huniq⟩ := (twistedThreeCube.zeroForces_iff B u v).mp hzf
  have hdeg_u : (twistedThreeCube.neighborSet u).ncard = 3 :=
    isTwistedHypercube_twistedThreeCube.ncard_neighborSet u
  have hsub_B : twistedThreeCube.neighborSet u \ {v} ⊆ B := by
    intro x hx
    by_contra hxB
    exact hx.2 (Set.mem_singleton_iff.mpr (huniq x hx.1 hxB))
  have hdiff_card : (twistedThreeCube.neighborSet u \ {v}).ncard = 2 := by
    have h1 : (insert v (twistedThreeCube.neighborSet u \ {v})).ncard =
        (twistedThreeCube.neighborSet u \ {v}).ncard + 1 :=
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem huv, hdeg_u] at h1
    omega
  have hu_nmem : u ∉ twistedThreeCube.neighborSet u \ {v} := fun h ↦
    twistedThreeCube.loopless.irrefl u h.1
  have hBge : 3 ≤ B.ncard := by
    have hle := Set.ncard_le_ncard (Set.insert_subset huB hsub_B) (Set.toFinite B)
    rw [Set.ncard_insert_of_notMem hu_nmem (Set.toFinite _), hdiff_card] at hle
    exact hle
  refine ⟨Set.eq_of_subset_of_ncard_le (Set.insert_subset huB hsub_B) ?_ (Set.toFinite B), by omega⟩
  rw [Set.ncard_insert_of_notMem hu_nmem (Set.toFinite _), hdiff_card]
  exact hBle

private lemma zeroForcingClosure_eq_of_step_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hfix : G.zeroForcingStep S = S) : G.zeroForcingClosure S = S := by
  rw [← G.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure S]
  have hiter : ∀ k, (G.zeroForcingStep)^[k] S = S := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  rw [hiter]

/-- Tightness witness on a non-hypercube twisted $3$-cube:
`twistedThreeCube.zeroForcingNumber = 4`. -/
theorem zeroForcingNumber_twistedThreeCube : twistedThreeCube.zeroForcingNumber = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using isTwistedHypercube_twistedThreeCube.zeroForcingNumber_le (by decide)
  · rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    have hBle : B.ncard ≤ 3 := by omega
    have htri := isTwistedHypercube_twistedThreeCube.cliqueFree_three
    have huniv : (Set.univ : Set (Fin 3 → Bool)).ncard = 8 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      simp
    have hstep1 : twistedThreeCube.zeroForcingStep B ≠ B := by
      intro hfix
      have hcl := zeroForcingClosure_eq_of_step_eq hfix
      rw [(twistedThreeCube.isZeroForcingSet_iff B).mp hB] at hcl
      rw [hcl] at huniv
      omega
    have hmem_step : ∃ v u, twistedThreeCube.ZeroForces B u v := by
      by_contra hnone
      push Not at hnone
      apply hstep1
      ext v
      rw [mem_zeroForcingStep]
      exact ⟨fun hv ↦ hv.elim id fun ⟨u, hu⟩ ↦ absurd hu (hnone v u), Or.inl⟩
    obtain ⟨v, u, hzf⟩ := hmem_step
    obtain ⟨hB_eq, hBeq⟩ := twistedThreeCube_zeroForces_eq_insert hzf hBle
    obtain ⟨huB, hvB, huv, _⟩ := (twistedThreeCube.zeroForces_iff B u v).mp hzf
    let C : Set (Fin 3 → Bool) := insert v B
    have hC_eq : C = insert u (twistedThreeCube.neighborSet u) := by
      rw [show C = insert v B from rfl, ← hB_eq]
      ext y
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet]
      constructor
      · rintro (rfl | rfl | ⟨hyu, _⟩)
        · exact Or.inr huv
        · exact Or.inl rfl
        · exact Or.inr hyu
      · rintro (rfl | hyu)
        · exact Or.inr (Or.inl rfl)
        · by_cases hy : y = v
          · exact Or.inl hy
          · exact Or.inr (Or.inr ⟨hyu, hy⟩)
    have hCcard : C.ncard = 4 := by
      rw [show C = insert v B from rfl, Set.ncard_insert_of_notMem hvB (Set.toFinite _), hBeq]
    have hCstep : twistedThreeCube.zeroForcingStep C = C := by
      ext w
      rw [mem_zeroForcingStep]
      refine ⟨fun hw ↦ hw.elim id fun ⟨z, hzC, hwC, hzw, huniq_z⟩ ↦ ?_, Or.inl⟩
      exfalso
      have hz_adj_le : (twistedThreeCube.neighborSet z ∩ C).ncard ≤ 1 := by
        have hzu : z = u ∨ z ∈ twistedThreeCube.neighborSet u := by simpa [hC_eq] using hzC
        rcases hzu with rfl | hzu
        · have hnone : twistedThreeCube.neighborSet z \ C = ∅ :=
            Set.sdiff_eq_empty.mpr fun y hy ↦ by rw [hC_eq]; exact Or.inr hy
          have hzw' : w ∈ twistedThreeCube.neighborSet z \ C := ⟨hzw, hwC⟩
          rw [hnone] at hzw'
          exact hzw'.elim
        · have hsub_z : twistedThreeCube.neighborSet z ∩ C ⊆ {u} := by
            intro y ⟨hyz, hyC⟩
            have hyu : y = u ∨ y ∈ twistedThreeCube.neighborSet u := by simpa [hC_eq] using hyC
            rcases hyu with rfl | hyu
            · exact Set.mem_singleton _
            · exact absurd (isNClique_three_of_adj hzu hyu hyz) (htri {u, z, y})
          exact (Set.ncard_le_ncard hsub_z (Set.toFinite _)).trans_eq (Set.ncard_singleton u)
      have hdeg_z : (twistedThreeCube.neighborSet z).ncard = 3 :=
        isTwistedHypercube_twistedThreeCube.ncard_neighborSet z
      have hdiff_z : twistedThreeCube.neighborSet z \ C ⊆ {w} := fun y ⟨hyz, hyC⟩ ↦
        Set.mem_singleton_iff.mpr (huniq_z y hyz hyC)
      have hsplit : (twistedThreeCube.neighborSet z ∩ C).ncard +
          (twistedThreeCube.neighborSet z \ C).ncard = (twistedThreeCube.neighborSet z).ncard :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)
      have hdiff_le : (twistedThreeCube.neighborSet z \ C).ncard ≤ 1 :=
        (Set.ncard_le_ncard hdiff_z (Set.toFinite _)).trans_eq (Set.ncard_singleton w)
      omega
    have hBclosure : twistedThreeCube.zeroForcingClosure B ⊆ C :=
      (zeroForcingClosure_mono (Set.subset_insert v B)).trans_eq
        (zeroForcingClosure_eq_of_step_eq hCstep)
    rw [(twistedThreeCube.isZeroForcingSet_iff B).mp hB] at hBclosure
    have huniv_le : (Set.univ : Set (Fin 3 → Bool)).ncard ≤ C.ncard :=
      Set.ncard_le_ncard hBclosure (Set.toFinite C)
    omega

/-- Negative witness: the edgeless graph `⊥ : SimpleGraph (Fin 2 → Bool)` is not a twisted
hypercube. -/
theorem not_isTwistedHypercube_bot_two :
    ¬ IsTwistedHypercube (⊥ : SimpleGraph (Fin 2 → Bool)) := fun h ↦
  not_connected_bot h.connected

end Witnesses

end PaperLib.SimpleGraph

module

public import PaperLib.MeasureTheory.EuclideanConfiguration.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Ou–Taylor Pinned Tree Edge-Length Dimension Threshold Theorem

Euclidean edge-length vectors of finite simple graphs realized in $\mathbb{R}^2$, pinned tree
edge-length sets in planar subsets, and a fixed-tree form of the Ou–Taylor dimension threshold
(`EuclideanGeometry.ou_taylor_pinned_tree_positive_measure`, declared via `megatheorem`), paired
with an uncountability corollary (`@[megatheorem_corollary]`), unconditional positive-measure base
cases on the planar unit cube, and finite-set hypothesis-sharpness counterexamples proved under
standard Lean axioms.

## Main declarations

- `EuclideanGeometry.edgeLengthMap`, `EuclideanGeometry.edgeLengthMap_def`,
  `EuclideanGeometry.edgeLengthMap_apply`, `EuclideanGeometry.edgeLengthMap_mk`,
  `EuclideanGeometry.edgeLengthMap_nonneg`, `EuclideanGeometry.edgeLengthMap_pos_of_injective`,
  `EuclideanGeometry.edgeLengthMap_comp_isometry`:
  Euclidean edge-length vector in $\mathbb{R}^{E(T)}$ associated to a vertex map
  $\psi : V \to \mathbb{R}^2$.
- `EuclideanGeometry.pinnedTreeEdgeLengthSet`, `EuclideanGeometry.pinnedTreeEdgeLengthSet_def`,
  `EuclideanGeometry.mem_pinnedTreeEdgeLengthSet_iff`,
  `EuclideanGeometry.pinnedTreeEdgeLengthSet_mono`,
  `EuclideanGeometry.pinnedTreeEdgeLengthSet_eq_empty_of_notMem`,
  `EuclideanGeometry.pinnedTreeEdgeLengthSet_empty`,
  `EuclideanGeometry.pinnedTreeEdgeLengthSet_image_isometryEquiv`:
  set of Euclidean edge-length vectors of injective realizations of $T$ in
  $A \subseteq \mathbb{R}^2$ pinning $v \in V$ to $x \in \mathbb{R}^2$.
- `EuclideanGeometry.ou_taylor_pinned_tree_positive_measure` (`megatheorem`):
  for every finite tree $T$ with at least one edge, every vertex $v$, and every compact subset
  $A \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(A) > 5/4$, existence of a pin $x \in A$ whose
  pinned tree edge-length set in $A$ has positive Lebesgue measure in $\mathbb{R}^{E(T)}$.
- `EuclideanGeometry.ou_taylor_pinned_tree_not_countable` (`@[megatheorem_corollary]`):
  existence of a pin $x \in A$ with uncountably many distinct pinned tree edge-length vectors.
- `EuclideanGeometry.dimH_closedCube`, `EuclideanGeometry.dimH_closedCube_two_gt`,
  `EuclideanGeometry.isTree_top_fin_two`, `EuclideanGeometry.card_edgeFinset_top_fin_two`,
  `EuclideanGeometry.volume_pinnedTreeEdgeLengthSet_top_fin_two_closedCube_pos`:
  joint hypothesis satisfaction and unconditional positive-volume proof for the single-edge tree on
  $[-1, 1]^2$ under standard Lean axioms.
- `EuclideanGeometry.volume_pinnedTreeEdgeLengthSet_eq_zero_of_finite`,
  `EuclideanGeometry.exists_compact_nonempty_pinnedTreeEdgeLengthSet_volume_zero`:
  hypothesis-sharpness counterexamples under standard Lean axioms showing that dropping
  $\dim_{\mathcal{H}}(A) > 5/4$ permits compact sets (even with nonempty pinned realizations) whose
  pinned edge-length sets have zero Lebesgue measure at every pin.

## References

* Yumeng Ou and Krystal Taylor, *Finite point configurations and the regular value theorem in a
  fractal setting*, Indiana Univ. Math. J. 71 (2022), no. 4, 1707–1761, Theorem 1.1.
* Thang Pham, Steven Senger, Dung The Tran, *The Erdos-Falconer distance problem in the tree
  setting*, arXiv:2203.10423 (2022) (source licensed under CC BY 4.0); published as
  *Distribution of pinned distance trees in the plane* $\mathbb{F}_p^2$, Discrete Math. 346 (2023),
  no. 12, article 113613, Theorem 1.1.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace EuclideanGeometry

/-! ### Euclidean edge-length maps and pinned tree edge-length sets in $\mathbb{R}^2$ -/

/-- The Euclidean edge-length vector in $\mathbb{R}^{E(T)}$ of a vertex map
$\psi : V \to \mathbb{R}^2$ along the edges of a finite simple graph $T$. -/
noncomputable def edgeLengthMap {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) : T.edgeFinset → ℝ :=
  fun e ↦ e.val.lift ⟨fun a b ↦ dist (ψ a) (ψ b), fun _ _ ↦ dist_comm _ _⟩

/-- Definitional equality for `EuclideanGeometry.edgeLengthMap`. -/
theorem edgeLengthMap_def {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) :
    edgeLengthMap T ψ =
      fun e ↦ e.val.lift ⟨fun a b ↦ dist (ψ a) (ψ b), fun _ _ ↦ dist_comm _ _⟩ := by
  rfl

@[simp, grind =]
theorem edgeLengthMap_apply {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) (e : T.edgeFinset) :
    edgeLengthMap T ψ e =
      e.val.lift ⟨fun a b ↦ dist (ψ a) (ψ b), fun _ _ ↦ dist_comm _ _⟩ := by
  rfl

/-- Evaluation of `EuclideanGeometry.edgeLengthMap` on an explicit unordered edge `s(a, b)`. -/
theorem edgeLengthMap_mk {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) {a b : V}
    (hab : s(a, b) ∈ T.edgeFinset) :
    edgeLengthMap T ψ ⟨s(a, b), hab⟩ = dist (ψ a) (ψ b) := by
  rfl

/-- Every coordinate of `EuclideanGeometry.edgeLengthMap` is nonnegative. -/
theorem edgeLengthMap_nonneg {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2)) (e : T.edgeFinset) :
    0 ≤ edgeLengthMap T ψ e := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.ind (fun a b he ↦ ?_) e
  rw [edgeLengthMap_mk]
  exact dist_nonneg

/-- For an injective vertex map $\psi : V \to \mathbb{R}^2$, every edge length in
`EuclideanGeometry.edgeLengthMap` is strictly positive. -/
theorem edgeLengthMap_pos_of_injective {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    {ψ : V → EuclideanSpace ℝ (Fin 2)} (hψ : Function.Injective ψ)
    (e : T.edgeFinset) :
    0 < edgeLengthMap T ψ e := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.ind (fun a b he ↦ ?_) e
  rw [edgeLengthMap_mk]
  exact dist_pos.mpr (hψ.ne (T.ne_of_adj (T.mem_edgeFinset.mp he)))

/-- `EuclideanGeometry.edgeLengthMap` is invariant under post-composition with any planar
isometry. -/
theorem edgeLengthMap_comp_isometry {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (ψ : V → EuclideanSpace ℝ (Fin 2))
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : Isometry f) :
    edgeLengthMap T (f ∘ ψ) = edgeLengthMap T ψ := by
  ext ⟨e, he⟩
  revert he
  refine Sym2.ind (fun a b he ↦ ?_) e
  rw [edgeLengthMap_mk, edgeLengthMap_mk]
  exact hf.dist_eq (ψ a) (ψ b)

/-- The set of Euclidean edge-length vectors in $\mathbb{R}^{E(T)}$ of injective realizations
$\psi : V \hookrightarrow \mathbb{R}^2$ of a finite simple graph $T$ with vertices in
$A \subseteq \mathbb{R}^2$ pinning $v \in V$ to $x \in \mathbb{R}^2$. -/
def pinnedTreeEdgeLengthSet {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (T.edgeFinset → ℝ) :=
  {L | ∃ ψ : V ↪ EuclideanSpace ℝ (Fin 2),
    ψ v = x ∧ (∀ w : V, ψ w ∈ A) ∧ edgeLengthMap T ψ = L}

/-- Definitional equality for `EuclideanGeometry.pinnedTreeEdgeLengthSet`. -/
theorem pinnedTreeEdgeLengthSet_def {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    pinnedTreeEdgeLengthSet T v x A =
      {L | ∃ ψ : V ↪ EuclideanSpace ℝ (Fin 2),
        ψ v = x ∧ (∀ w : V, ψ w ∈ A) ∧ edgeLengthMap T ψ = L} := by
  rfl

@[simp, grind =]
theorem mem_pinnedTreeEdgeLengthSet_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {v : V}
    {x : EuclideanSpace ℝ (Fin 2)} {A : Set (EuclideanSpace ℝ (Fin 2))}
    {L : T.edgeFinset → ℝ} :
    L ∈ pinnedTreeEdgeLengthSet T v x A ↔
      ∃ ψ : V ↪ EuclideanSpace ℝ (Fin 2),
        ψ v = x ∧ (∀ w : V, ψ w ∈ A) ∧ edgeLengthMap T ψ = L := by
  rfl

/-- `EuclideanGeometry.pinnedTreeEdgeLengthSet` is monotone with respect to subset inclusion in
$A \subseteq \mathbb{R}^2$. -/
theorem pinnedTreeEdgeLengthSet_mono {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2))
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))} (hA : A₁ ⊆ A₂) :
    pinnedTreeEdgeLengthSet T v x A₁ ⊆ pinnedTreeEdgeLengthSet T v x A₂ := by
  rintro L ⟨ψ, hψv, hψA, rfl⟩
  exact ⟨ψ, hψv, fun w ↦ hA (hψA w), rfl⟩

/-- Whenever the pin $x$ lies outside $A$, `EuclideanGeometry.pinnedTreeEdgeLengthSet` is empty. -/
theorem pinnedTreeEdgeLengthSet_eq_empty_of_notMem {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    {x : EuclideanSpace ℝ (Fin 2)} {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hx : x ∉ A) :
    pinnedTreeEdgeLengthSet T v x A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro L ⟨ψ, rfl, hψA, -⟩
  exact hx (hψA v)

@[simp, grind =]
theorem pinnedTreeEdgeLengthSet_empty {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pinnedTreeEdgeLengthSet T v x ∅ = ∅ :=
  pinnedTreeEdgeLengthSet_eq_empty_of_notMem T v (Set.notMem_empty x)

/-- `EuclideanGeometry.pinnedTreeEdgeLengthSet` is invariant under simultaneous application of a
planar isometric equivalence to the pin $x$ and the set $A$. -/
@[simp]
theorem pinnedTreeEdgeLengthSet_image_isometryEquiv {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v : V)
    (x : EuclideanSpace ℝ (Fin 2)) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    pinnedTreeEdgeLengthSet T v (f x) (f '' A) = pinnedTreeEdgeLengthSet T v x A := by
  ext L
  simp only [mem_pinnedTreeEdgeLengthSet_iff]
  constructor
  · rintro ⟨ψ, hψv, hψA, rfl⟩
    refine ⟨ψ.trans f.symm.toEquiv.toEmbedding, ?_, ?_, ?_⟩
    · change f.symm (ψ v) = x
      rw [hψv]
      exact f.symm_apply_apply x
    · intro w
      rcases hψA w with ⟨y, hyA, hy⟩
      change f.symm (ψ w) ∈ A
      rw [← hy, f.symm_apply_apply]
      exact hyA
    · exact edgeLengthMap_comp_isometry T ψ f.symm.isometry
  · rintro ⟨ψ, rfl, hψA, rfl⟩
    refine ⟨ψ.trans f.toEquiv.toEmbedding, rfl, ?_, ?_⟩
    · intro w
      exact ⟨ψ w, hψA w, rfl⟩
    · exact edgeLengthMap_comp_isometry T ψ f.isometry

/-! ### Ou–Taylor Hausdorff-dimension threshold megatheorem and uncountability corollary -/

/-- **Fixed-tree form of the Ou–Taylor pinned tree theorem**, as stated in Theorem 1.1 of
Pham–Senger–Tran: fix a finite tree $T$ with $k \ge 1$ edges and a vertex $v$. If a compact planar
set $A$ has Hausdorff dimension greater than $5/4$, then some $x \in A$ gives a positive-measure
set of edge-length vectors of injective realizations of $T$ in $A$ pinning $v$ to $x$.

Here $x$ may depend on $T$ and $v$. Ou–Taylor's Theorem 1.1 gives a single pin for all rooted
trees with $k \ge 2$ edges; the one-edge pinned distance case is due to Guth–Iosevich–Ou–Wang. -/
megatheorem ou_taylor_pinned_tree_positive_measure {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : IsCompact A)
    (hdim : ENNReal.ofReal (5 / 4 : ℝ) < dimH A) :
    ∃ x ∈ A, 0 < MeasureTheory.volume (pinnedTreeEdgeLengthSet T v x A)

private lemma volume_eq_zero_of_countable_edgeFinset {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hk : 1 ≤ T.edgeFinset.card)
    {S : Set (T.edgeFinset → ℝ)} (hS : S.Countable) :
    MeasureTheory.volume S = 0 := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hk
  have hsingle :
      ∀ L : T.edgeFinset → ℝ, MeasureTheory.volume ({L} : Set (T.edgeFinset → ℝ)) = 0 := by
    intro L
    have heq : ({L} : Set (T.edgeFinset → ℝ)) = Set.univ.pi (fun e : T.edgeFinset ↦ {L e}) := by
      ext f
      simp [funext_iff]
    rw [heq, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨e₀, he₀⟩) (by simp)
  rw [← Set.biUnion_of_singleton S]
  exact (MeasureTheory.measure_biUnion_null_iff hS).mpr fun L _ ↦ hsingle L

/-- Under the hypotheses of the Ou–Taylor pinned tree theorem, there exists a pin $x \in A$ at
which $A$ realizes uncountably many distinct Euclidean edge-length vectors of $T$. -/
@[megatheorem_corollary]
theorem ou_taylor_pinned_tree_not_countable {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : IsCompact A)
    (hdim : ENNReal.ofReal (5 / 4 : ℝ) < dimH A) :
    ∃ x ∈ A, ¬ (pinnedTreeEdgeLengthSet T v x A).Countable := by
  obtain ⟨x, hxA, hpos⟩ := ou_taylor_pinned_tree_positive_measure T hT hk v A hA hdim
  refine ⟨x, hxA, fun hcount ↦ ?_⟩
  exact hpos.ne' (volume_eq_zero_of_countable_edgeFinset T hk hcount)

/-! ### Unconditional base case and joint hypothesis checks under standard Lean axioms -/

/-- Every axis-aligned closed cube $[-R, R]^d$ of positive half-side $R > 0$ has full Hausdorff
dimension $d$. -/
theorem dimH_closedCube (d : ℕ) {R : ℝ} (hR : 0 < R) :
    dimH (MeasureTheory.closedCube d R) = (d : ℝ≥0∞) := by
  have hnhds : MeasureTheory.closedCube d R ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
    refine Metric.mem_nhds_iff.mpr ⟨R, hR, fun x hx ↦ ?_⟩
    rw [MeasureTheory.mem_closedCube]
    intro i
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxR : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp hx
    exact abs_le.mp (hxi.trans hxR.le)
  rw [Real.dimH_of_mem_nhds hnhds, finrank_euclideanSpace_fin]

/-- The planar unit closed cube $[-1, 1]^2$ satisfies $\dim_{\mathcal{H}}([-1, 1]^2) > 5 / 4$. -/
theorem dimH_closedCube_two_gt :
    ENNReal.ofReal (5 / 4 : ℝ) < dimH (MeasureTheory.closedCube 2 1) := by
  rw [dimH_closedCube 2 one_pos, Nat.cast_ofNat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- The complete graph on two vertices $\mathrm{Fin}\,2$ is a tree. -/
theorem isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable hab
  · intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hcard : c.support.tail.length ≤ Fintype.card (Fin 2) :=
      List.Nodup.length_le_card hc.support_nodup
    have htail : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    rw [htail, Fintype.card_fin] at hcard
    omega

/-- The complete graph on $\mathrm{Fin}\,2$ has exactly one edge. -/
theorem card_edgeFinset_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Unconditional single-edge base case on $[-1, 1]^2$ under standard Lean axioms: $[-1, 1]^2$ is
compact, contains the origin $0$, and realizes a set of pinned edge lengths for the single-edge
tree $K_2$ at $0$ of positive one-dimensional Lebesgue measure. -/
theorem volume_pinnedTreeEdgeLengthSet_top_fin_two_closedCube_pos :
    IsCompact (MeasureTheory.closedCube 2 1) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ MeasureTheory.closedCube 2 1 ∧
      0 < MeasureTheory.volume
        (pinnedTreeEdgeLengthSet (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) 0
          (MeasureTheory.closedCube 2 1)) := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ MeasureTheory.closedCube 2 1 := by
    rw [MeasureTheory.mem_closedCube]
    intro _
    simp
  refine ⟨MeasureTheory.isCompact_closedCube 2 1, hzero, ?_⟩
  let T₀ : SimpleGraph (Fin 2) := ⊤
  have he₀_mem : s((0 : Fin 2), (1 : Fin 2)) ∈ T₀.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact (show T₀.Adj 0 1 by decide)
  let e₀ : T₀.edgeFinset := ⟨s(0, 1), he₀_mem⟩
  have he_unique : ∀ e : T₀.edgeFinset, e = e₀ := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    revert he
    refine Sym2.ind (fun a b he ↦ ?_) e
    have hne : a ≠ b := T₀.ne_of_adj (T₀.mem_edgeFinset.mp he)
    fin_cases a <;> fin_cases b
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim
  let B : Set (T₀.edgeFinset → ℝ) := Set.univ.pi fun _ : T₀.edgeFinset ↦ Set.Ioc (0 : ℝ) 1
  have hsub : B ⊆ pinnedTreeEdgeLengthSet T₀ 0 0 (MeasureTheory.closedCube 2 1) := by
    intro L hL
    have hr : L e₀ ∈ Set.Ioc (0 : ℝ) 1 := hL e₀ trivial
    let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ψfun : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ if i = 0 then 0 else (L e₀) • u₀
    have hinj : Function.Injective ψfun := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
        exact hr.1.ne (by simpa [ψfun, u₀] using h0)
      · exfalso
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
        exact hr.1.ne' (by simpa [ψfun, u₀] using h0)
      · rfl
    let ψ : Fin 2 ↪ EuclideanSpace ℝ (Fin 2) := ⟨ψfun, hinj⟩
    refine ⟨ψ, rfl, ?_, ?_⟩
    · intro w
      fin_cases w
      · exact hzero
      · rw [MeasureTheory.mem_closedCube]
        intro j
        fin_cases j
        · suffices L e₀ ∈ Set.Icc (-1) 1 by simpa [ψ, ψfun, u₀]
          exact ⟨by linarith [hr.1], hr.2⟩
        · simp [ψ, ψfun, u₀]
    · ext e
      rw [he_unique e]
      have hed : edgeLengthMap T₀ ψ e₀ = dist (ψfun 0) (ψfun 1) := by
        exact edgeLengthMap_mk T₀ ψ he₀_mem
      rw [hed]
      simp [ψfun, u₀, dist_zero_left, norm_smul, abs_of_pos hr.1]
  have hvolB : MeasureTheory.volume B = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioc]
  exact lt_of_lt_of_le (by simp [hvolB]) (MeasureTheory.measure_mono hsub)

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

/-- Sharpness of the positive-dimension hypothesis under standard Lean axioms: for every finite
simple graph $T$ with at least one edge, every vertex $v$, and every finite subset
$A \subset \mathbb{R}^2$, the set $A$ is compact with $\dim_{\mathcal{H}}(A) = 0$, yet every pin
$x \in A$ yields a pinned edge-length set of zero Lebesgue measure. -/
theorem volume_pinnedTreeEdgeLengthSet_eq_zero_of_finite {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hk : 1 ≤ T.edgeFinset.card)
    (v : V) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A.Finite) :
    IsCompact A ∧ dimH A = 0 ∧
      ∀ x ∈ A, MeasureTheory.volume (pinnedTreeEdgeLengthSet T v x A) = 0 := by
  refine ⟨hA.isCompact, hA.dimH_zero, fun x _ ↦ ?_⟩
  let F : Set (V → EuclideanSpace ℝ (Fin 2)) := Set.univ.pi fun _ : V ↦ A
  have hF : F.Finite := Set.Finite.pi fun _ ↦ hA
  have hsub : pinnedTreeEdgeLengthSet T v x A ⊆ edgeLengthMap T '' F := by
    rintro L ⟨ψ, -, hψA, rfl⟩
    exact ⟨ψ, fun w _ ↦ hψA w, rfl⟩
  have hfin : (pinnedTreeEdgeLengthSet T v x A).Finite :=
    (hF.image (edgeLengthMap T)).subset hsub
  exact volume_eq_zero_of_countable_edgeFinset T hk hfin.countable

/-- Concrete non-vacuous finite sharpness witness on the single-edge tree $K_2$: the two-point
compact set $A = \{0, e_0\} \subset \mathbb{R}^2$ has $\dim_{\mathcal{H}}(A) = 0$, admits a
nonempty pinned realization of $K_2$ at $0$, and nevertheless has zero one-dimensional Lebesgue
measure of pinned edge lengths at every pin $x \in A$. -/
theorem exists_compact_nonempty_pinnedTreeEdgeLengthSet_volume_zero :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ dimH A = 0 ∧
        (∃ x ∈ A,
          (pinnedTreeEdgeLengthSet (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) x A).Nonempty) ∧
        ∀ x ∈ A,
          MeasureTheory.volume
            (pinnedTreeEdgeLengthSet (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) x A) = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {0, u₀}
  have hfin : A.Finite := (Set.finite_singleton u₀).insert 0
  obtain ⟨hcomp, hdim, hzero⟩ :=
    volume_pinnedTreeEdgeLengthSet_eq_zero_of_finite (⊤ : SimpleGraph (Fin 2))
      (by rw [card_edgeFinset_top_fin_two]) (0 : Fin 2) hfin
  refine ⟨A, hcomp, hdim, ⟨0, Set.mem_insert 0 {u₀}, ?_⟩, hzero⟩
  let ψfun : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then 0 else u₀
  have hinj : Function.Injective ψfun := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [ψfun, u₀] at h0
    · exfalso
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
      simp [ψfun, u₀] at h0
    · rfl
  let ψ : Fin 2 ↪ EuclideanSpace ℝ (Fin 2) := ⟨ψfun, hinj⟩
  refine ⟨edgeLengthMap (⊤ : SimpleGraph (Fin 2)) ψ, ψ, rfl, ?_, rfl⟩
  intro w
  fin_cases w
  · exact Set.mem_insert 0 {u₀}
  · exact Set.mem_insert_of_mem 0 rfl

end EuclideanGeometry

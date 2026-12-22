module

public import PaperLib.Combinatorics.SimpleGraph.WeisfeilerLehman
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Message-Passing Neural Networks and 1-WL Expressive Power

This module formalizes graph message-passing neural networks (`NeuralNetwork.MPNN`) with
layerwise message and update functions over finite simple graphs, graph-level sum and average
readouts (`sumReadout`, `avgReadout`, `multisetSumReadout`, `multisetAvgReadout`), exact
1-Weisfeiler--Lehman (1-WL) equivalence (`MPNN.IsWLEquivalent`), and the fundamental expressive
power theorem of Morris et al. (2019), Theorem 1, proved directly under standard Lean axioms.

## Main declarations

- `NeuralNetwork.MPNN`, `NeuralNetwork.MPNN.nodeEmbed`, `NeuralNetwork.MPNN.nodeEmbedMultiset`:
  layerwise message-passing neural networks, recursive vertex embeddings, and embedding multisets.
- `NeuralNetwork.sumReadout`, `NeuralNetwork.avgReadout`, `NeuralNetwork.multisetSumReadout`,
  `NeuralNetwork.multisetAvgReadout`, `NeuralNetwork.multisetSumReadout_map_eq`,
  `NeuralNetwork.multisetAvgReadout_map_eq`: graph-level and multiset-level readout operations.
- `NeuralNetwork.MPNN.IsWLEquivalent`, `NeuralNetwork.mpnn_wl_refines`: exact 1-WL equivalence
  predicate and the upper-bound theorem showing that 1-WL colors always refine MPNN embeddings.
- `NeuralNetwork.exists_linear_injOn`, `NeuralNetwork.exists_relu_ann_eqOn`,
  `NeuralNetwork.exists_relu_ann_vec_eqOn`: exact finite-set realization by depth-2 ReLU ANNs.
- `NeuralNetwork.multiset_eq_of_sum_pow_eq`, `NeuralNetwork.exists_relu_mpnn_equiv_wlColor`,
  `NeuralNetwork.exists_mpnn_equiv_wlColor`: base-`B` multiset uniqueness and constructive
  realization of 1-WL-equivalent depth-2 ReLU MPNNs on any finite family of attributed graphs.
- `NeuralNetwork.MPNN.sumReadout_eq_of_wlColorMultiset_eq`,
  `NeuralNetwork.MPNN.avgReadout_eq_of_wlColorMultiset_eq`,
  `NeuralNetwork.MPNN.readout_eq_of_colorFeatureVec_eq`: readout invariance under equal 1-WL
  color multisets and color-count feature vectors.

## References

* Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin, *PAGE: Prototype-Based Model-Level Explanations for
  Graph Neural Networks*, arXiv:2210.17159 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### MPNN Architecture, Embeddings, and Readouts -/

section Architecture

universe u v w

/-- Message-passing neural network (MPNN) with layerwise node-embedding dimensions `dim p`
and message dimensions `msgDim p`, parameterized by message functions `msgFn` and update
functions `updateFn`. -/
@[ext]
structure MPNN (dim msgDim : ℕ → ℕ) where
  /-- Layer-`p` message function combining center and neighbor node embeddings. -/
  msgFn : (p : ℕ) → (Fin (dim p) → ℝ) → (Fin (dim p) → ℝ) → (Fin (msgDim p) → ℝ)
  /-- Layer-`p` update function combining the current node embedding with the aggregated
  neighbor message sum. -/
  updateFn : (p : ℕ) → (Fin (dim p) → ℝ) → (Fin (msgDim p) → ℝ) → (Fin (dim (p + 1)) → ℝ)

namespace MPNN

/-- Recursive `p`-round node embedding computed by an `MPNN` on a finite simple graph `G` with
initial vertex features `x : V → (Fin (dim 0) → ℝ)`. -/
def nodeEmbed {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) : (p : ℕ) → V → (Fin (dim p) → ℝ)
  | 0 => x
  | p + 1 => fun v ↦
      net.updateFn p (net.nodeEmbed G x p v)
        (∑ v' ∈ G.neighborFinset v,
          net.msgFn p (net.nodeEmbed G x p v) (net.nodeEmbed G x p v'))

lemma nodeEmbed_def {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) :
    net.nodeEmbed G x = fun p ↦ match p with
      | 0 => x
      | p + 1 => fun v ↦
          net.updateFn p (net.nodeEmbed G x p v)
            (∑ v' ∈ G.neighborFinset v,
              net.msgFn p (net.nodeEmbed G x p v) (net.nodeEmbed G x p v')) := by
  funext p; cases p <;> rfl

@[simp, grind =]
lemma nodeEmbed_zero {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) (v : V) :
    net.nodeEmbed G x 0 v = x v := by
  rw [nodeEmbed.eq_1]

@[simp, grind =]
lemma nodeEmbed_succ {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) (p : ℕ) (v : V) :
    net.nodeEmbed G x (p + 1) v =
      net.updateFn p (net.nodeEmbed G x p v)
        (∑ v' ∈ G.neighborFinset v,
          net.msgFn p (net.nodeEmbed G x p v) (net.nodeEmbed G x p v')) := by
  rw [nodeEmbed.eq_2]

/-- Multiset of `p`-round node embeddings produced by `net` across all vertices of `G`. -/
def nodeEmbedMultiset {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) (p : ℕ) : Multiset (Fin (dim p) → ℝ) :=
  Finset.univ.val.map (net.nodeEmbed G x p)

lemma nodeEmbedMultiset_def {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) (p : ℕ) :
    net.nodeEmbedMultiset G x p = Finset.univ.val.map (net.nodeEmbed G x p) := by
  unfold nodeEmbedMultiset; rfl

@[simp, grind =]
lemma card_nodeEmbedMultiset {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : V → (Fin (dim 0) → ℝ)) (p : ℕ) :
    (net.nodeEmbedMultiset G x p).card = Fintype.card V := by
  simp [nodeEmbedMultiset_def]

end MPNN

/-- Graph-level sum readout `∑ v, f v` over a finite vertex type `V`. -/
def sumReadout {V : Type u} [Fintype V] {E : Type v} [AddCommMonoid E] (f : V → E) : E :=
  ∑ v : V, f v

lemma sumReadout_def {V : Type u} [Fintype V] {E : Type v} [AddCommMonoid E] (f : V → E) :
    sumReadout f = ∑ v : V, f v := by
  unfold sumReadout; rfl

/-- Graph-level average readout `(|V| : ℝ)⁻¹ • ∑ v, f v` over a finite vertex type `V`. -/
noncomputable def avgReadout {V : Type u} [Fintype V] {E : Type v} [AddCommMonoid E] [Module ℝ E]
    (f : V → E) : E :=
  (Fintype.card V : ℝ)⁻¹ • ∑ v : V, f v

lemma avgReadout_def {V : Type u} [Fintype V] {E : Type v} [AddCommMonoid E] [Module ℝ E]
    (f : V → E) :
    avgReadout f = (Fintype.card V : ℝ)⁻¹ • ∑ v : V, f v := by
  unfold avgReadout; rfl

/-- Multiset-level sum readout `m.sum`. -/
def multisetSumReadout {E : Type v} [AddCommMonoid E] (m : Multiset E) : E :=
  m.sum

lemma multisetSumReadout_def {E : Type v} [AddCommMonoid E] (m : Multiset E) :
    multisetSumReadout m = m.sum := by
  unfold multisetSumReadout; rfl

/-- Multiset-level average readout `(m.card : ℝ)⁻¹ • m.sum`. -/
noncomputable def multisetAvgReadout {E : Type v} [AddCommMonoid E] [Module ℝ E]
    (m : Multiset E) : E :=
  (m.card : ℝ)⁻¹ • m.sum

lemma multisetAvgReadout_def {E : Type v} [AddCommMonoid E] [Module ℝ E] (m : Multiset E) :
    multisetAvgReadout m = (m.card : ℝ)⁻¹ • m.sum := by
  unfold multisetAvgReadout; rfl

/-- Applying `multisetSumReadout` to the vertex image multiset equals `sumReadout`. -/
@[simp, grind =]
theorem multisetSumReadout_map_eq {V : Type u} [Fintype V] {E : Type v} [AddCommMonoid E]
    (f : V → E) :
    multisetSumReadout (Finset.univ.val.map f) = sumReadout f := by
  rw [multisetSumReadout_def, sumReadout_def]
  rfl

/-- Applying `multisetAvgReadout` to the vertex image multiset equals `avgReadout`. -/
@[simp, grind =]
theorem multisetAvgReadout_map_eq {V : Type u} [Fintype V] {E : Type v}
    [AddCommMonoid E] [Module ℝ E] (f : V → E) :
    multisetAvgReadout (Finset.univ.val.map f) = avgReadout f := by
  rw [multisetAvgReadout_def, avgReadout_def, Multiset.card_map]
  rfl

end Architecture

/-! ### 1-WL Equivalence and Refinement Upper Bound -/

section Refinement

universe u v w

private lemma multiset_map_eq_of_rel {A : Type*} {B : Type*} {X : Type*} {Y : Type*}
    {t₁ : Multiset A} {t₂ : Multiset B} {f₁ : A → X} {f₂ : B → X}
    {g₁ : A → Y} {g₂ : B → Y}
    (himp : ∀ a b, f₁ a = f₂ b → g₁ a = g₂ b) (hmap : t₁.map f₁ = t₂.map f₂) :
    t₁.map g₁ = t₂.map g₂ := by
  classical
  induction t₁ using Multiset.induction_on generalizing t₂ with
  | empty =>
      rw [Multiset.map_zero] at hmap
      have hzero : t₂.map f₂ = 0 := hmap.symm
      rw [Multiset.map_eq_zero] at hzero
      subst hzero
      simp
  | cons a t₁ ih =>
      rw [Multiset.map_cons] at hmap
      have hmem : f₁ a ∈ t₂.map f₂ := by rw [← hmap]; simp
      obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hmem
      obtain ⟨t₂', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at hmap
      rw [Multiset.map_cons, Multiset.map_cons, himp a b hfb.symm, ih hmap]

private lemma multiset_map_eq_iff_of_rel {A : Type*} {B : Type*} {X : Type*} {Y : Type*}
    {s₁ : Multiset A} {s₂ : Multiset B} {f₁ : A → X} {f₂ : B → X}
    {g₁ : A → Y} {g₂ : B → Y}
    (hrel : ∀ a b, f₁ a = f₂ b ↔ g₁ a = g₂ b) :
    s₁.map f₁ = s₂.map f₂ ↔ s₁.map g₁ = s₂.map g₂ :=
  ⟨multiset_map_eq_of_rel (fun a b h ↦ (hrel a b).mp h),
   multiset_map_eq_of_rel (fun a b h ↦ (hrel a b).mpr h)⟩

/-- Predicate asserting that an MPNN `net` has the exact same vertex distinguishing power as
1-WL color refinement across a family of attributed simple graphs `(G i, x i)` at every round
`p : ℕ`. -/
def MPNN.IsWLEquivalent {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {ι : Type w} {V : ι → Type u}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (x : ∀ i : ι, V i → (Fin (dim 0) → ℝ)) : Prop :=
  ∀ (p : ℕ) (i j : ι) (u : V i) (v : V j),
    net.nodeEmbed (G i) (x i) p u = net.nodeEmbed (G j) (x j) p v ↔
      SimpleGraph.wlColor (G i) (x i) p u = SimpleGraph.wlColor (G j) (x j) p v

lemma MPNN.isWLEquivalent_def {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {ι : Type w} {V : ι → Type u}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (x : ∀ i : ι, V i → (Fin (dim 0) → ℝ)) :
    net.IsWLEquivalent G x =
      (∀ (p : ℕ) (i j : ι) (u : V i) (v : V j),
        net.nodeEmbed (G i) (x i) p u = net.nodeEmbed (G j) (x j) p v ↔
          SimpleGraph.wlColor (G i) (x i) p u = SimpleGraph.wlColor (G j) (x j) p v) := by
  unfold MPNN.IsWLEquivalent; rfl

lemma MPNN.isWLEquivalent_iff {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {ι : Type w} {V : ι → Type u}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (x : ∀ i : ι, V i → (Fin (dim 0) → ℝ)) :
    net.IsWLEquivalent G x ↔
      ∀ (p : ℕ) (i j : ι) (u : V i) (v : V j),
        net.nodeEmbed (G i) (x i) p u = net.nodeEmbed (G j) (x j) p v ↔
          SimpleGraph.wlColor (G i) (x i) p u = SimpleGraph.wlColor (G j) (x j) p v := by
  rw [MPNN.isWLEquivalent_def]

/-- An MPNN satisfies `IsWLEquivalent` iff its node embeddings form an abstract injective-hash
1-WL coloring sequence (`SimpleGraph.IsWLColoring`). -/
theorem MPNN.isWLEquivalent_iff_isWLColoring {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {ι : Type w} {V : ι → Type u}
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, Fintype (V i)] [∀ i, DecidableRel (G i).Adj]
    (x : ∀ i : ι, V i → (Fin (dim 0) → ℝ)) :
    net.IsWLEquivalent G x ↔
      SimpleGraph.IsWLColoring G x (fun p i ↦ net.nodeEmbed (G i) (x i) p) := by
  constructor
  · intro h
    rw [SimpleGraph.isWLColoring_iff]
    refine ⟨fun i j u v ↦ ?_, fun p i j u v ↦ ?_⟩
    · rw [h 0 i j u v, SimpleGraph.wlColor_zero_eq_iff]
    · rw [h (p + 1) i j u v, SimpleGraph.wlColor_succ_eq_iff, h p i j u v]
      rw [multiset_map_eq_iff_of_rel (h p i j)]
  · intro hc p i j u v
    exact SimpleGraph.IsWLColoring.eq_iff_wlColor_eq hc p i j u v

/-- Upper bound (Morris et al., 2019, Theorem 1): for every MPNN, equality of `p`-round 1-WL
colors implies equality of `p`-round MPNN node embeddings. -/
theorem mpnn_wl_refines {dim msgDim : ℕ → ℕ} (net : MPNN dim msgDim)
    {V₁ : Type u} {V₂ : Type v}
    {G₁ : SimpleGraph V₁} [Fintype V₁] [DecidableRel G₁.Adj] {x₁ : V₁ → (Fin (dim 0) → ℝ)}
    {G₂ : SimpleGraph V₂} [Fintype V₂] [DecidableRel G₂.Adj] {x₂ : V₂ → (Fin (dim 0) → ℝ)}
    {p : ℕ} {u : V₁} {v : V₂}
    (h : SimpleGraph.wlColor G₁ x₁ p u = SimpleGraph.wlColor G₂ x₂ p v) :
    net.nodeEmbed G₁ x₁ p u = net.nodeEmbed G₂ x₂ p v := by
  induction p generalizing u v with
  | zero =>
      rw [SimpleGraph.wlColor_zero_eq_iff] at h
      simpa [MPNN.nodeEmbed_zero] using h
  | succ p ih =>
      rw [SimpleGraph.wlColor_succ_eq_iff] at h
      rcases h with ⟨hp, hms⟩
      rw [MPNN.nodeEmbed_succ, MPNN.nodeEmbed_succ, ih hp]
      congr 1
      have hmsg :
          ((G₁.neighborFinset u).val.map
              fun w₁ ↦ net.msgFn p (net.nodeEmbed G₂ x₂ p v) (net.nodeEmbed G₁ x₁ p w₁)) =
            ((G₂.neighborFinset v).val.map
              fun w₂ ↦ net.msgFn p (net.nodeEmbed G₂ x₂ p v) (net.nodeEmbed G₂ x₂ p w₂)) := by
        refine multiset_map_eq_of_rel (fun w₁ w₂ hw ↦ ?_) hms
        rw [ih hw]
      exact congrArg Multiset.sum hmsg

end Refinement

/-! ### Finite-Set Exact Realization by Depth-2 ReLU ANNs -/

section ReluFiniteRealization

/-- Any finite subset `A ⊆ ℝ^m` admits a linear functional `z ↦ ∑ j, w j * z j` that is
injective on `A`. -/
theorem exists_linear_injOn {m : ℕ} (A : Finset (Fin m → ℝ)) :
    ∃ w : Fin m → ℝ,
      Set.InjOn (fun z : Fin m → ℝ ↦ ∑ j : Fin m, w j * z j) (A : Set (Fin m → ℝ)) := by
  classical
  induction m with
  | zero =>
      refine ⟨0, fun a _ b _ _ ↦ Subsingleton.elim a b⟩
  | succ m ih =>
      obtain ⟨w', hw'⟩ := ih (A.image Fin.tail)
      let bad : Finset ℝ :=
        (A ×ˢ A).image fun p ↦
          (∑ j : Fin m, w' j * (Fin.tail p.2 j - Fin.tail p.1 j)) / (p.1 0 - p.2 0)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨Fin.cons c w', fun a ha b hb hab ↦ ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hab
      by_cases h0 : a 0 = b 0
      · have htail_eq :
            (∑ j : Fin m, w' j * Fin.tail a j) = ∑ j : Fin m, w' j * Fin.tail b j := by
          have hab' : c * a 0 + ∑ j : Fin m, w' j * Fin.tail a j =
              c * b 0 + ∑ j : Fin m, w' j * Fin.tail b j := hab
          linarith [congrArg (c * ·) h0]
        have htail : Fin.tail a = Fin.tail b :=
          hw' (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) htail_eq
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        simpa [Fin.tail] using congrFun htail j
      · have hne : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr h0
        have hdiff :
            c * (a 0 - b 0) =
              ∑ j : Fin m, w' j * (Fin.tail b j - Fin.tail a j) := by
          have hab' : c * a 0 + ∑ j : Fin m, w' j * Fin.tail a j =
              c * b 0 + ∑ j : Fin m, w' j * Fin.tail b j := hab
          have h1 :
              c * a 0 - c * b 0 =
                (∑ j : Fin m, w' j * Fin.tail b j) - ∑ j : Fin m, w' j * Fin.tail a j := by
            linarith
          rw [mul_sub, h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hc_eq :
            c = (∑ j : Fin m, w' j * (Fin.tail b j - Fin.tail a j)) / (a 0 - b 0) :=
          eq_div_of_mul_eq hne hdiff
        exfalso
        apply hc
        rw [hc_eq]
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Every function `f : ℝ → ℝ^k` agrees on any finite set `T : Finset ℝ` with the realization
of a depth-2 ReLU artificial neural network. -/
theorem exists_relu_ann_eqOn (T : Finset ℝ) {k : ℕ} (f : ℝ → (Fin k → ℝ)) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = k),
      Φ.length = 2 ∧ ∀ t ∈ T, Φ.realizeAt relu hin hout ![t] = f t := by
  classical
  by_cases hT : T.card ≤ 1
  · let ts : Fin T.card ≃o T := T.orderIsoOfFin rfl
    let B₂ : Fin k → ℝ := fun r ↦ if h : 0 < T.card then f (ts ⟨0, h⟩).val r else 0
    let L₁ : AffineLayer 1 1 := ⟨0, 0⟩
    let L₂ : AffineLayer 1 k := ⟨0, B₂⟩
    let Φ : ANN := ANN.mk 1 k (ANNChain.cons L₁ (ANNChain.single L₂))
    refine ⟨Φ, rfl, rfl, rfl, fun t ht ↦ ?_⟩
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t, ht⟩
    have hts : (ts ⟨0, hpos⟩).val = t := by
      let idx₀ := ts.symm ⟨t, ht⟩
      have hidx₀ : idx₀ = ⟨0, hpos⟩ := Fin.ext (by have := idx₀.isLt; omega)
      calc (ts ⟨0, hpos⟩).val = (ts idx₀).val := by rw [hidx₀]
        _ = t := by simp [idx₀]
    ext r
    simp [Φ, L₁, L₂, B₂, hpos, hts, ANN.realize_mk, ANNChain.realize_cons,
      ANNChain.realize_single, AffineLayer.eval_def]
  · have hn : 2 ≤ T.card := Nat.lt_of_not_ge hT
    let n : ℕ := T.card
    let m : ℕ := n - 1
    let ts : Fin n ≃o T := T.orderIsoOfFin rfl
    let tOf : ℕ → ℝ := fun i ↦ if h : i < n then (ts ⟨i, h⟩).val else 0
    have htOf_lt : ∀ {i j : ℕ}, i < j → j < n → tOf i < tOf j := by
      intro i j hij hj
      have hi : i < n := Nat.lt_trans hij hj
      simp only [tOf, hi, hj, ↓reduceDIte]
      exact Subtype.coe_lt_coe.mpr (ts.strictMono (Fin.mk_lt_mk.mpr hij))
    have htOf_le : ∀ {i j : ℕ}, i ≤ j → j < n → tOf i ≤ tOf j := by
      intro i j hij hj
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (htOf_lt hlt hj)
    let slope : Fin m → (Fin k → ℝ) := fun j r ↦
      (f (tOf (j.val + 1)) r - f (tOf j.val) r) / (tOf (j.val + 1) - tOf j.val)
    let c : Fin m → (Fin k → ℝ) := fun j r ↦
      if hj : j.val = 0 then slope j r else slope j r - slope ⟨j.val - 1, by omega⟩ r
    let L₁ : AffineLayer 1 m := ⟨Matrix.of fun _ _ ↦ 1, fun j ↦ -tOf j.val⟩
    let L₂ : AffineLayer m k := ⟨Matrix.of fun r j ↦ c j r, f (tOf 0)⟩
    let Φ : ANN := ANN.mk 1 k (ANNChain.cons L₁ (ANNChain.single L₂))
    have hreal : ∀ (t : ℝ) (r : Fin k),
        Φ.realizeAt relu rfl rfl ![t] r =
          (∑ j : Fin m, c j r * relu (t - tOf j.val)) + f (tOf 0) r := by
      intro t r
      simp [Φ, L₁, L₂, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
        AffineLayer.eval_def, Matrix.mulVec, dotProduct, sub_eq_add_neg]
    have hpref : ∀ (r : Fin k) (i : ℕ) (hi : i < m),
        (∑ j : Fin m, if j.val ≤ i then c j r else 0) = slope ⟨i, hi⟩ r := by
      intro r i hi
      induction i with
      | zero =>
          rw [Finset.sum_eq_single ⟨0, hi⟩]
          · simp [c]
          · intro j _ hj0
            have hj_ne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [show ¬ j.val ≤ 0 by omega]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      | succ i ih =>
          have hi' : i < m := by omega
          have hsplit : ∀ j : Fin m,
              (if j.val ≤ i + 1 then c j r else 0) =
                (if j.val ≤ i then c j r else 0) + (if j.val = i + 1 then c j r else 0) := by
            intro j; split_ifs <;> first | omega | ring
          simp_rw [hsplit, Finset.sum_add_distrib, ih hi']
          rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
          · simp [c]
          · intro j _ hj
            simp [show j.val ≠ i + 1 by exact fun h ↦ hj (Fin.ext h)]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hstep : ∀ (r : Fin k) (i : ℕ) (hi : i + 1 < n),
        Φ.realizeAt relu rfl rfl ![tOf (i + 1)] r - Φ.realizeAt relu rfl rfl ![tOf i] r =
          f (tOf (i + 1)) r - f (tOf i) r := by
      intro r i hi
      have him : i < m := by omega
      rw [hreal, hreal, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      have hsub :
          (∑ j : Fin m,
              (c j r * relu (tOf (i + 1) - tOf j.val) - c j r * relu (tOf i - tOf j.val))) =
            (tOf (i + 1) - tOf i) * ∑ j : Fin m, if j.val ≤ i then c j r else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val ≤ i
        · have hle₁ : tOf j.val ≤ tOf i := htOf_le hj (by omega)
          have hle₂ : tOf j.val ≤ tOf (i + 1) := htOf_le (by omega) hi
          simp only [hj, ↓reduceIte, relu_eq_self_of_nonneg (sub_nonneg.mpr hle₂),
            relu_eq_self_of_nonneg (sub_nonneg.mpr hle₁)]
          ring
        · have hle₁ : tOf (i + 1) ≤ tOf j.val := htOf_le (by omega) (by omega)
          have hle₂ : tOf i ≤ tOf j.val := htOf_le (by omega) (by omega)
          simp only [hj, ↓reduceIte, relu_eq_zero_of_nonpos (sub_nonpos.mpr hle₁),
            relu_eq_zero_of_nonpos (sub_nonpos.mpr hle₂)]
          ring
      rw [hsub, hpref r i him]
      have hne : tOf (i + 1) - tOf i ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt (htOf_lt (Nat.lt_succ_self i) hi))
      simp only [slope]
      field_simp [hne]
    have hval : ∀ (r : Fin k) (i : ℕ) (hi : i < n),
        Φ.realizeAt relu rfl rfl ![tOf i] r = f (tOf i) r := by
      intro r i hi
      induction i with
      | zero =>
          rw [hreal]
          have hzero : (∑ j : Fin m, c j r * relu (tOf 0 - tOf j.val)) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hle : tOf 0 ≤ tOf j.val := htOf_le (Nat.zero_le _) (by omega)
            rw [relu_eq_zero_of_nonpos (sub_nonpos.mpr hle), mul_zero]
          rw [hzero, zero_add]
      | succ i ih =>
          have hs := hstep r i hi
          have hi' := ih (by omega)
          linarith
    refine ⟨Φ, rfl, rfl, rfl, fun t ht ↦ ?_⟩
    let idx := ts.symm ⟨t, ht⟩
    have ht_eq : tOf idx.val = t := by simp [tOf, idx]
    ext r
    have hv := hval r idx.val idx.isLt
    rwa [ht_eq] at hv

/-- Every function `f : (Fin m → ℝ) → (Fin k → ℝ)` agrees on any finite set
`A : Finset (Fin m → ℝ)` with the realization of a depth-2 ReLU artificial neural network. -/
theorem exists_relu_ann_vec_eqOn {m k : ℕ} (A : Finset (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin k → ℝ)) :
    ∃ (Φ : ANN) (hin : Φ.inDim = m) (hout : Φ.outDim = k),
      Φ.length = 2 ∧ ∀ z ∈ A, Φ.realizeAt relu hin hout z = f z := by
  classical
  obtain ⟨w, hw⟩ := exists_linear_injOn A
  let lin : (Fin m → ℝ) → ℝ := fun z ↦ ∑ j : Fin m, w j * z j
  let T : Finset ℝ := A.image lin
  let g : ℝ → (Fin k → ℝ) := fun t ↦
    if ht : t ∈ T then f (Classical.choose (Finset.mem_image.mp ht)) else 0
  have hg : ∀ z ∈ A, g (lin z) = f z := by
    intro z hz
    have hmem : lin z ∈ T := Finset.mem_image_of_mem lin hz
    have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
    have hdif : g (lin z) = f (Classical.choose (Finset.mem_image.mp hmem)) := by
      simp [g, hmem]
    rw [hdif, hw hspec.1 hz hspec.2]
  obtain ⟨Ψ, hΨin, hΨout, hΨlen, hΨeq⟩ := exists_relu_ann_eqOn T g
  let W : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ w j
  let Φ : ANN := Ψ.comp (ANN.matrixANN W) (hΨin.trans (ANN.outDim_matrixANN W).symm)
  have hΦlen : Φ.length = 2 := by
    rw [ANN.length_comp, ANN.length_matrixANN, hΨlen]
  refine ⟨Φ, rfl, hΨout, hΦlen, fun z hz ↦ ?_⟩
  have hcomp := ANN.realizeAt_comp Ψ (ANN.matrixANN W)
    (hΨin.trans (ANN.outDim_matrixANN W).symm) relu
    (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) hΨin hΨout z
  have hmul : (ANN.matrixANN W).realizeAt relu (ANN.inDim_matrixANN W) (ANN.outDim_matrixANN W) z =
      ![lin z] := by
    ext i
    fin_cases i
    simp [ANN.realize_matrixANN, Matrix.mulVec, dotProduct, W, lin]
  rw [hcomp, hmul, hΨeq (lin z) (Finset.mem_image_of_mem lin hz), hg z hz]

end ReluFiniteRealization

/-! ### Base-`B` Multiset Uniqueness and 1-WL Expressiveness of ReLU MPNNs -/

section Expressiveness

universe u w

private lemma mem_le_fold_max (s : Multiset ℕ) {x : ℕ} (hx : x ∈ s) : x ≤ s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => simp at hx
  | cons a t ih =>
      rw [Multiset.fold_cons_left]
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (ih hx') (le_max_right _ _)

private lemma sum_pow_eq_sum_count {N B : ℕ} (s : Multiset ℕ) (hs : ∀ a ∈ s, a < N) :
    (s.map fun a ↦ B ^ a).sum = ∑ i ∈ Finset.range N, s.count i * B ^ i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : a < N := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ x ∈ s, x < N := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.map_cons, Multiset.sum_cons, ih hs']
      have hcnt : ∑ i ∈ Finset.range N, (a ::ₘ s).count i * B ^ i =
          (∑ i ∈ Finset.range N, s.count i * B ^ i) + B ^ a := by
        have hterm : ∀ i, (a ::ₘ s).count i * B ^ i =
            s.count i * B ^ i + (if i = a then B ^ i else 0) := by
          intro i
          rw [Multiset.count_cons]
          split_ifs with h
          · simp [add_mul]
          · simp
        simp_rw [hterm, Finset.sum_add_distrib]
        simp [ha]
      rw [hcnt, add_comm]

private lemma count_eq_of_sum_range_pow_eq {B N : ℕ} (c₁ c₂ : ℕ → ℕ)
    (hc₁ : ∀ i < N, c₁ i < B) (hc₂ : ∀ i < N, c₂ i < B)
    (heq : ∑ i ∈ Finset.range N, c₁ i * B ^ i = ∑ i ∈ Finset.range N, c₂ i * B ^ i) :
    ∀ i < N, c₁ i = c₂ i := by
  induction N generalizing c₁ c₂ with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ N ih =>
      have hrew : ∀ c : ℕ → ℕ,
          ∑ i ∈ Finset.range (N + 1), c i * B ^ i =
            c 0 + B * ∑ i ∈ Finset.range N, c (i + 1) * B ^ i := by
        intro c
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hrew c₁, hrew c₂] at heq
      have h0₁ : c₁ 0 < B := hc₁ 0 (Nat.zero_lt_succ N)
      have h0₂ : c₂ 0 < B := hc₂ 0 (Nat.zero_lt_succ N)
      have hc0 : c₁ 0 = c₂ 0 := by
        have hmod := congrArg (· % B) heq
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h0₁, Nat.mod_eq_of_lt h0₂] at hmod
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0₁
      have hmul :
          B * ∑ i ∈ Finset.range N, c₁ (i + 1) * B ^ i =
            B * ∑ i ∈ Finset.range N, c₂ (i + 1) * B ^ i := by
        omega
      have htail := Nat.eq_of_mul_eq_mul_left hB hmul
      have hih := ih (fun i ↦ c₁ (i + 1)) (fun i ↦ c₂ (i + 1))
        (fun i hi ↦ hc₁ (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ hc₂ (i + 1) (Nat.succ_lt_succ hi))
        htail
      intro i hi
      cases i with
      | zero => exact hc0
      | succ i => exact hih i (Nat.succ_lt_succ_iff.mp hi)

/-- Base-`B` multiset uniqueness lemma: two finite multisets of natural numbers whose
multiplicities are all strictly below `B` are equal whenever their base-`B` exponential sums
`(s.map (fun a ↦ (B : ℝ) ^ a)).sum` agree. -/
theorem multiset_eq_of_sum_pow_eq {B : ℕ} {s₁ s₂ : Multiset ℕ}
    (hc₁ : ∀ a, s₁.count a < B) (hc₂ : ∀ a, s₂.count a < B)
    (heq : (s₁.map fun a ↦ (B : ℝ) ^ a).sum = (s₂.map fun a ↦ (B : ℝ) ^ a).sum) :
    s₁ = s₂ := by
  have hcast : ∀ s : Multiset ℕ,
      (s.map fun a ↦ (B : ℝ) ^ a).sum = ((s.map fun a ↦ B ^ a).sum : ℝ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons,
          Nat.cast_add, Nat.cast_pow]
  rw [hcast, hcast] at heq
  have heqNat : (s₁.map fun a ↦ B ^ a).sum = (s₂.map fun a ↦ B ^ a).sum := Nat.cast_inj.mp heq
  let N : ℕ := (s₁ + s₂).fold max 0 + 1
  have hs₁_lt : ∀ a ∈ s₁, a < N := fun a ha ↦
    Nat.lt_succ_of_le (mem_le_fold_max (s₁ + s₂) (Multiset.mem_add.mpr (Or.inl ha)))
  have hs₂_lt : ∀ a ∈ s₂, a < N := fun a ha ↦
    Nat.lt_succ_of_le (mem_le_fold_max (s₁ + s₂) (Multiset.mem_add.mpr (Or.inr ha)))
  rw [sum_pow_eq_sum_count s₁ hs₁_lt, sum_pow_eq_sum_count s₂ hs₂_lt] at heqNat
  have hcnt := count_eq_of_sum_range_pow_eq s₁.count s₂.count
    (fun i _ ↦ hc₁ i) (fun i _ ↦ hc₂ i) heqNat
  refine Multiset.ext.mpr fun a ↦ ?_
  by_cases ha : a < N
  · exact hcnt a ha
  · have hn₁ : a ∉ s₁ := fun hm ↦ ha (hs₁_lt a hm)
    have hn₂ : a ∉ s₂ := fun hm ↦ ha (hs₂_lt a hm)
    rw [Multiset.count_eq_zero.mpr hn₁, Multiset.count_eq_zero.mpr hn₂]

private lemma multiset_eq_of_map_injOn {X Y : Type*} (E : Finset X) (idx : X → Y)
    (hinj : Set.InjOn idx E) {s₁ s₂ : Multiset X}
    (hs₁ : ∀ x ∈ s₁, x ∈ E) (hs₂ : ∀ x ∈ s₂, x ∈ E)
    (heq : s₁.map idx = s₂.map idx) :
    s₁ = s₂ := by
  classical
  induction s₁ using Multiset.induction_on generalizing s₂ with
  | empty =>
      rw [Multiset.map_zero] at heq
      have h0 : s₂.map idx = 0 := heq.symm
      rw [Multiset.map_eq_zero] at h0
      exact h0.symm
  | cons a s₁ ih =>
      rw [Multiset.map_cons] at heq
      have hmem : idx a ∈ s₂.map idx := by rw [← heq]; simp
      obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hmem
      obtain ⟨s₂', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at heq
      have haE : a ∈ E := hs₁ a (Multiset.mem_cons_self a s₁)
      have hbE : b ∈ E := hs₂ b (Multiset.mem_cons_self b s₂')
      have hab : a = b := (hinj hbE haE hfb).symm
      subst hab
      congr 1
      exact ih (fun x hx ↦ hs₁ x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hs₂ x (Multiset.mem_cons_of_mem hx)) heq

private lemma fin_append_right {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (j : Fin n) :
    Fin.append u v (Fin.natAdd m j) = v j := by
  simp

private lemma fin_append_inj {m n : ℕ} {u₁ u₂ : Fin m → ℝ} {v₁ v₂ : Fin n → ℝ}
    (h : Fin.append u₁ v₁ = Fin.append u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · simpa using congrFun h (Fin.castAdd n i)
  · simpa using congrFun h (Fin.natAdd m j)

private lemma exists_relu_layer_step
    {ι : Type w} [Finite ι] {V : ι → Type u} [∀ i, Fintype (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {m b : ℕ} (hb : 1 ≤ b)
    (u : ∀ i : ι, V i → (Fin m → ℝ)) :
    ∃ (msg : (Fin m → ℝ) → (Fin m → ℝ) → (Fin b → ℝ))
      (upd : (Fin m → ℝ) → (Fin b → ℝ) → (Fin b → ℝ))
      (Φmsg Φupd : ANN)
      (hin_msg : Φmsg.inDim = m + m) (hout_msg : Φmsg.outDim = b)
      (hin_upd : Φupd.inDim = m + b) (hout_upd : Φupd.outDim = b),
      Φmsg.length = 2 ∧ Φupd.length = 2 ∧
      (∀ a₁ a₂, msg a₁ a₂ = Φmsg.realizeAt relu hin_msg hout_msg (Fin.append a₁ a₂)) ∧
      (∀ a₁ a₂, upd a₁ a₂ = Φupd.realizeAt relu hin_upd hout_upd (Fin.append a₁ a₂)) ∧
      ∀ (i₁ i₂ : ι) (v₁ : V i₁) (v₂ : V i₂),
        upd (u i₁ v₁) (∑ w₁ ∈ (G i₁).neighborFinset v₁, msg (u i₁ v₁) (u i₁ w₁)) =
          upd (u i₂ v₂) (∑ w₂ ∈ (G i₂).neighborFinset v₂, msg (u i₂ v₂) (u i₂ w₂)) ↔
          u i₁ v₁ = u i₂ v₂ ∧
            ((G i₁).neighborFinset v₁).val.map (u i₁) =
              ((G i₂).neighborFinset v₂).val.map (u i₂) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let E : Finset (Fin m → ℝ) := Finset.univ.image (fun z : Σ i : ι, V i ↦ u z.1 z.2)
  let enum : E ≃ Fin E.card := E.equivFin
  let idx : (Fin m → ℝ) → ℕ := fun y ↦ if hy : y ∈ E then (enum ⟨y, hy⟩).val else 0
  have hidx_inj : Set.InjOn idx E := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ E := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ E := Finset.mem_coe.mp hy₂
    have h1 : idx y₁ = (enum ⟨y₁, hy₁'⟩).val := by simp [idx, hy₁']
    have h2 : idx y₂ = (enum ⟨y₂, hy₂'⟩).val := by simp [idx, hy₂']
    rw [h1, h2] at heq
    exact congrArg Subtype.val (enum.injective (Fin.ext heq))
  have hu_mem : ∀ (i : ι) (v : V i), u i v ∈ E :=
    fun i v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, v⟩ : Σ i : ι, V i))
  let B : ℕ := (∑ i : ι, Fintype.card (V i)) + 2
  have hcard_lt : ∀ (i : ι) (v : V i), ((G i).neighborFinset v).card < B := by
    intro i v
    have h1 : ((G i).neighborFinset v).card ≤ Fintype.card (V i) := Finset.card_le_univ _
    have h2 : Fintype.card (V i) ≤ ∑ j : ι, Fintype.card (V j) :=
      Finset.single_le_sum (f := fun j ↦ Fintype.card (V j)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  let Amsg : Finset (Fin (m + m) → ℝ) := (E ×ˢ E).image fun p ↦ Fin.append p.1 p.2
  let fmsg : (Fin (m + m) → ℝ) → (Fin b → ℝ) := fun z r ↦
    if r.val = 0 then (B : ℝ) ^ idx (fun j ↦ z (Fin.natAdd m j)) else 0
  obtain ⟨Φmsg, hin_msg, hout_msg, hlen_msg, hΦmsg⟩ := exists_relu_ann_vec_eqOn Amsg fmsg
  let msg : (Fin m → ℝ) → (Fin m → ℝ) → (Fin b → ℝ) := fun a₁ a₂ ↦
    Φmsg.realizeAt relu hin_msg hout_msg (Fin.append a₁ a₂)
  have hmsg_eq : ∀ (i : ι) (v w : V i),
      msg (u i v) (u i w) = fun r : Fin b ↦ if r.val = 0 then (B : ℝ) ^ idx (u i w) else 0 := by
    intro i v w
    have hmem : Fin.append (u i v) (u i w) ∈ Amsg :=
      Finset.mem_image.mpr ⟨(u i v, u i w), Finset.mem_product.mpr ⟨hu_mem i v, hu_mem i w⟩, rfl⟩
    rw [show msg (u i v) (u i w) = fmsg (Fin.append (u i v) (u i w)) from hΦmsg _ hmem]
    have hr : (fun j : Fin m ↦ Fin.append (u i v) (u i w) (Fin.natAdd m j)) = u i w :=
      funext fun j ↦ fin_append_right _ _ j
    dsimp only [fmsg]
    rw [hr]
  let agg : ∀ i : ι, V i → (Fin b → ℝ) := fun i v ↦
    ∑ w ∈ (G i).neighborFinset v, msg (u i v) (u i w)
  have hagg_iff : ∀ (i₁ i₂ : ι) (v₁ : V i₁) (v₂ : V i₂),
      agg i₁ v₁ = agg i₂ v₂ ↔
        ((G i₁).neighborFinset v₁).val.map (u i₁) =
          ((G i₂).neighborFinset v₂).val.map (u i₂) := by
    intro i₁ i₂ v₁ v₂
    constructor
    · intro hagg
      have h0 := congrFun hagg ⟨0, hb⟩
      have hsum_eq : ∀ (i : ι) (v : V i),
          agg i v ⟨0, hb⟩ =
            ((((G i).neighborFinset v).val.map (u i)).map idx |>.map
              fun a ↦ (B : ℝ) ^ a).sum := by
        intro i v
        dsimp only [agg]
        rw [Finset.sum_apply, Finset.sum_eq_multiset_sum]
        have hmp :
            (((G i).neighborFinset v).val.map fun w ↦ msg (u i v) (u i w) ⟨0, hb⟩) =
              ((((G i).neighborFinset v).val.map (u i)).map idx).map (fun a ↦ (B : ℝ) ^ a) := by
          rw [Multiset.map_map, Multiset.map_map]
          refine Multiset.map_congr rfl fun w _ ↦ ?_
          simp [hmsg_eq i v w]
        exact congrArg Multiset.sum hmp
      rw [hsum_eq i₁ v₁, hsum_eq i₂ v₂] at h0
      have hc_lt : ∀ (i : ι) (v : V i) (a : ℕ),
          ((((G i).neighborFinset v).val.map (u i)).map idx).count a < B := fun i v a ↦ by
        calc ((((G i).neighborFinset v).val.map (u i)).map idx).count a
            ≤ ((((G i).neighborFinset v).val.map (u i)).map idx).card :=
              Multiset.count_le_card _ _
          _ = ((G i).neighborFinset v).card := by simp
          _ < B := hcard_lt i v
      have hidx_ms := multiset_eq_of_sum_pow_eq (hc_lt i₁ v₁) (hc_lt i₂ v₂) h0
      refine multiset_eq_of_map_injOn E idx hidx_inj ?_ ?_ hidx_ms
      · intro y hy; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy; exact hu_mem i₁ w
      · intro y hy; obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy; exact hu_mem i₂ w
    · intro hms
      have hrewrite : ∀ (i : ι) (v : V i),
          agg i v =
            ((((G i).neighborFinset v).val.map (u i)).map
              (fun y (r : Fin b) ↦ if r.val = 0 then (B : ℝ) ^ idx y else 0)).sum := by
        intro i v
        dsimp only [agg]
        rw [Finset.sum_eq_multiset_sum, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl fun w _ ↦ hmsg_eq i v w
      rw [hrewrite i₁ v₁, hrewrite i₂ v₂, hms]
  let Aupd : Finset (Fin (m + b) → ℝ) :=
    Finset.univ.image fun z : Σ i : ι, V i ↦ Fin.append (u z.1 z.2) (agg z.1 z.2)
  let enumUpd : Aupd ≃ Fin Aupd.card := Aupd.equivFin
  let idxUpd : (Fin (m + b) → ℝ) → ℕ :=
    fun z ↦ if hz : z ∈ Aupd then (enumUpd ⟨z, hz⟩).val else 0
  have hidxUpd_inj : Set.InjOn idxUpd Aupd := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁' : z₁ ∈ Aupd := Finset.mem_coe.mp hz₁
    have hz₂' : z₂ ∈ Aupd := Finset.mem_coe.mp hz₂
    have h1 : idxUpd z₁ = (enumUpd ⟨z₁, hz₁'⟩).val := by simp [idxUpd, hz₁']
    have h2 : idxUpd z₂ = (enumUpd ⟨z₂, hz₂'⟩).val := by simp [idxUpd, hz₂']
    rw [h1, h2] at heq
    exact congrArg Subtype.val (enumUpd.injective (Fin.ext heq))
  let fupd : (Fin (m + b) → ℝ) → (Fin b → ℝ) := fun z r ↦
    if r.val = 0 then (idxUpd z : ℝ) else 0
  obtain ⟨Φupd, hin_upd, hout_upd, hlen_upd, hΦupd⟩ := exists_relu_ann_vec_eqOn Aupd fupd
  let upd : (Fin m → ℝ) → (Fin b → ℝ) → (Fin b → ℝ) := fun a₁ a₂ ↦
    Φupd.realizeAt relu hin_upd hout_upd (Fin.append a₁ a₂)
  refine ⟨msg, upd, Φmsg, Φupd, hin_msg, hout_msg, hin_upd, hout_upd, hlen_msg, hlen_upd,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i₁ i₂ v₁ v₂ ↦ ?_⟩
  have hm₁ : Fin.append (u i₁ v₁) (agg i₁ v₁) ∈ Aupd :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i₁, v₁⟩ : Σ i : ι, V i))
  have hm₂ : Fin.append (u i₂ v₂) (agg i₂ v₂) ∈ Aupd :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i₂, v₂⟩ : Σ i : ι, V i))
  have hupd₁ : upd (u i₁ v₁) (agg i₁ v₁) = fupd (Fin.append (u i₁ v₁) (agg i₁ v₁)) :=
    hΦupd _ hm₁
  have hupd₂ : upd (u i₂ v₂) (agg i₂ v₂) = fupd (Fin.append (u i₂ v₂) (agg i₂ v₂)) :=
    hΦupd _ hm₂
  change upd (u i₁ v₁) (agg i₁ v₁) = upd (u i₂ v₂) (agg i₂ v₂) ↔ _
  rw [hupd₁, hupd₂]
  constructor
  · intro heq
    have h0 := congrFun heq ⟨0, hb⟩
    simp only [fupd, ↓reduceIte] at h0
    have happ := hidxUpd_inj hm₁ hm₂ (Nat.cast_inj.mp h0)
    rcases fin_append_inj happ with ⟨hu_eq, hagg_eq⟩
    exact ⟨hu_eq, (hagg_iff i₁ i₂ v₁ v₂).mp hagg_eq⟩
  · rintro ⟨hu_eq, hms⟩
    rw [hu_eq, (hagg_iff i₁ i₂ v₁ v₂).mpr hms]

/-- Morris et al. (2019), Theorem 1 (ReLU realization): for every finite family of attributed
simple graphs `(G i, x i)` with `d`-dimensional initial features and any hidden embedding
dimension `b ≥ 1`, there exists an MPNN whose message and update functions at every layer are
realized by depth-2 ReLU artificial neural networks (`ANN.realizeAt relu`) and which is
1-WL equivalent on `(G, x)`. -/
theorem exists_relu_mpnn_equiv_wlColor
    {ι : Type w} [Finite ι] {V : ι → Type u} [∀ i, Fintype (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {d b : ℕ} (hb : 1 ≤ b) (x : ∀ i : ι, V i → (Fin d → ℝ)) :
    ∃ net : MPNN (fun | 0 => d | _ + 1 => b) (fun _ ↦ b),
      (∀ p : ℕ, ∃ (Φmsg Φupd : ANN)
        (hin_msg : Φmsg.inDim =
          (fun | 0 => d | _ + 1 => b) p + (fun | 0 => d | _ + 1 => b) p)
        (hout_msg : Φmsg.outDim = b)
        (hin_upd : Φupd.inDim = (fun | 0 => d | _ + 1 => b) p + b)
        (hout_upd : Φupd.outDim = b),
        Φmsg.length = 2 ∧ Φupd.length = 2 ∧
        (∀ u w, net.msgFn p u w = Φmsg.realizeAt relu hin_msg hout_msg (Fin.append u w)) ∧
        (∀ u agg, net.updateFn p u agg =
          Φupd.realizeAt relu hin_upd hout_upd (Fin.append u agg))) ∧
      net.IsWLEquivalent G x := by
  classical
  let state : (p : ℕ) →
      { emb : ∀ i : ι, V i → (Fin ((fun | 0 => d | _ + 1 => b) p) → ℝ) //
        ∀ i j (v : V i) (w : V j),
          emb i v = emb j w ↔
            SimpleGraph.wlColor (G i) (x i) p v = SimpleGraph.wlColor (G j) (x j) p w } :=
    Nat.rec
      ⟨x, fun i j v w ↦ (SimpleGraph.wlColor_zero_eq_iff (G i) (x i) (G j) (x j) v w).symm⟩
      fun p prev ↦
        let step := exists_relu_layer_step G hb prev.val
        let msg := Classical.choose step
        let upd := Classical.choose (Classical.choose_spec step)
        ⟨fun i v ↦ upd (prev.val i v)
            (∑ w ∈ (G i).neighborFinset v, msg (prev.val i v) (prev.val i w)),
          fun i j v w ↦ by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hiff⟩ :=
              Classical.choose_spec (Classical.choose_spec step)
            rw [hiff i j v w, SimpleGraph.wlColor_succ_eq_iff, prev.property i j v w]
            rw [multiset_map_eq_iff_of_rel (prev.property i j)]⟩
  let msgFn : (p : ℕ) → (Fin ((fun | 0 => d | _ + 1 => b) p) → ℝ) →
      (Fin ((fun | 0 => d | _ + 1 => b) p) → ℝ) → (Fin b → ℝ) := fun p ↦
    Classical.choose (exists_relu_layer_step G hb (state p).val)
  let updateFn : (p : ℕ) → (Fin ((fun | 0 => d | _ + 1 => b) p) → ℝ) →
      (Fin b → ℝ) → (Fin ((fun | 0 => d | _ + 1 => b) (p + 1)) → ℝ) := fun p ↦
    Classical.choose (Classical.choose_spec (exists_relu_layer_step G hb (state p).val))
  let net : MPNN (fun | 0 => d | _ + 1 => b) (fun _ ↦ b) := ⟨msgFn, updateFn⟩
  have hemb : ∀ (p : ℕ) (i : ι) (v : V i),
      net.nodeEmbed (G i) (x i) p v = (state p).val i v := by
    intro p
    induction p with
    | zero => intro i v; rfl
    | succ p ih =>
        intro i v
        rw [MPNN.nodeEmbed_succ]
        have hi : net.nodeEmbed (G i) (x i) p = (state p).val i := funext (ih i)
        simp only [hi, net, msgFn, updateFn]
        rfl
  refine ⟨net, fun p ↦ ?_, (MPNN.isWLEquivalent_iff net G x).mpr fun p i j v w ↦ ?_⟩
  · have hspec := Classical.choose_spec (Classical.choose_spec
      (exists_relu_layer_step G hb (state p).val))
    obtain ⟨Φmsg, Φupd, hin_msg, hout_msg, hin_upd, hout_upd, hlm, hlu, hm, hu, _⟩ := hspec
    exact ⟨Φmsg, Φupd, hin_msg, hout_msg, hin_upd, hout_upd, hlm, hlu, hm, hu⟩
  · rw [hemb p i v, hemb p j w]
    exact (state p).property i j v w

/-- Existence of a 1-WL-equivalent MPNN on any finite family of attributed simple graphs
`(G i, x i)` for any hidden embedding dimension `b ≥ 1`. -/
theorem exists_mpnn_equiv_wlColor
    {ι : Type w} [Finite ι] {V : ι → Type u} [∀ i, Fintype (V i)]
    (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {d b : ℕ} (hb : 1 ≤ b) (x : ∀ i : ι, V i → (Fin d → ℝ)) :
    ∃ net : MPNN (fun | 0 => d | _ + 1 => b) (fun _ ↦ b),
      net.IsWLEquivalent G x := by
  obtain ⟨net, _, h⟩ := exists_relu_mpnn_equiv_wlColor G hb x
  exact ⟨net, h⟩

end Expressiveness

/-! ### Graph-Level Readout Invariance -/

section ReadoutInvariance

universe u v w

/-- If two attributed graphs have identical `p`-round 1-WL color multisets, then every MPNN
produces identical `p`-round node-embedding multisets on them. -/
theorem MPNN.nodeEmbedMultiset_eq_of_wlColorMultiset_eq {dim msgDim : ℕ → ℕ}
    (net : MPNN dim msgDim) {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (x₁ : V₁ → (Fin (dim 0) → ℝ))
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (x₂ : V₂ → (Fin (dim 0) → ℝ))
    {p : ℕ}
    (h : SimpleGraph.wlColorMultiset G₁ x₁ p = SimpleGraph.wlColorMultiset G₂ x₂ p) :
    net.nodeEmbedMultiset G₁ x₁ p = net.nodeEmbedMultiset G₂ x₂ p := by
  rw [nodeEmbedMultiset_def, nodeEmbedMultiset_def]
  rw [SimpleGraph.wlColorMultiset_def, SimpleGraph.wlColorMultiset_def] at h
  exact multiset_map_eq_of_rel (fun u v huv ↦ mpnn_wl_refines net huv) h

/-- Sum readout invariance under equal `p`-round 1-WL color multisets. -/
theorem MPNN.sumReadout_eq_of_wlColorMultiset_eq {dim msgDim : ℕ → ℕ}
    (net : MPNN dim msgDim) {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (x₁ : V₁ → (Fin (dim 0) → ℝ))
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (x₂ : V₂ → (Fin (dim 0) → ℝ))
    {p : ℕ} {E : Type w} [AddCommMonoid E] (readout : (Fin (dim p) → ℝ) → E)
    (h : SimpleGraph.wlColorMultiset G₁ x₁ p = SimpleGraph.wlColorMultiset G₂ x₂ p) :
    sumReadout (fun u ↦ readout (net.nodeEmbed G₁ x₁ p u)) =
      sumReadout (fun v ↦ readout (net.nodeEmbed G₂ x₂ p v)) := by
  rw [← multisetSumReadout_map_eq, ← multisetSumReadout_map_eq]
  have hm := congrArg (Multiset.map readout)
    (net.nodeEmbedMultiset_eq_of_wlColorMultiset_eq G₁ x₁ G₂ x₂ h)
  simp only [nodeEmbedMultiset_def, Multiset.map_map, Function.comp_def] at hm
  rw [hm]

/-- Average readout invariance under equal `p`-round 1-WL color multisets. -/
theorem MPNN.avgReadout_eq_of_wlColorMultiset_eq {dim msgDim : ℕ → ℕ}
    (net : MPNN dim msgDim) {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (x₁ : V₁ → (Fin (dim 0) → ℝ))
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (x₂ : V₂ → (Fin (dim 0) → ℝ))
    {p : ℕ} {E : Type w} [AddCommMonoid E] [Module ℝ E] (readout : (Fin (dim p) → ℝ) → E)
    (h : SimpleGraph.wlColorMultiset G₁ x₁ p = SimpleGraph.wlColorMultiset G₂ x₂ p) :
    avgReadout (fun u ↦ readout (net.nodeEmbed G₁ x₁ p u)) =
      avgReadout (fun v ↦ readout (net.nodeEmbed G₂ x₂ p v)) := by
  rw [← multisetAvgReadout_map_eq, ← multisetAvgReadout_map_eq]
  have hm := congrArg (Multiset.map readout)
    (net.nodeEmbedMultiset_eq_of_wlColorMultiset_eq G₁ x₁ G₂ x₂ h)
  simp only [nodeEmbedMultiset_def, Multiset.map_map, Function.comp_def] at hm
  rw [hm]

/-- Both sum and average readouts of any MPNN agree on graphs with identical covering 1-WL
color-count feature vectors. -/
theorem MPNN.readout_eq_of_colorFeatureVec_eq {dim msgDim : ℕ → ℕ}
    (net : MPNN dim msgDim) {V₁ : Type u} {V₂ : Type v}
    (G₁ : SimpleGraph V₁) [Fintype V₁] [DecidableRel G₁.Adj] (x₁ : V₁ → (Fin (dim 0) → ℝ))
    (G₂ : SimpleGraph V₂) [Fintype V₂] [DecidableRel G₂.Adj] (x₂ : V₂ → (Fin (dim 0) → ℝ))
    {p s : ℕ} [DecidableEq (SimpleGraph.WLColorAt (Fin (dim 0) → ℝ) p)]
    (dict : Fin s → SimpleGraph.WLColorAt (Fin (dim 0) → ℝ) p)
    (hcov₁ : ∀ u : V₁, SimpleGraph.wlColor G₁ x₁ p u ∈ Set.range dict)
    (hcov₂ : ∀ v : V₂, SimpleGraph.wlColor G₂ x₂ p v ∈ Set.range dict)
    (heq : SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G₁ x₁ p) dict =
      SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G₂ x₂ p) dict)
    {E : Type w} [AddCommMonoid E] [Module ℝ E] (readout : (Fin (dim p) → ℝ) → E) :
    sumReadout (fun u ↦ readout (net.nodeEmbed G₁ x₁ p u)) =
        sumReadout (fun v ↦ readout (net.nodeEmbed G₂ x₂ p v)) ∧
      avgReadout (fun u ↦ readout (net.nodeEmbed G₁ x₁ p u)) =
        avgReadout (fun v ↦ readout (net.nodeEmbed G₂ x₂ p v)) := by
  have hms : SimpleGraph.wlColorMultiset G₁ x₁ p = SimpleGraph.wlColorMultiset G₂ x₂ p := by
    rw [SimpleGraph.wlColorMultiset_def, SimpleGraph.wlColorMultiset_def]
    exact SimpleGraph.multiset_map_eq_of_colorFeatureVec_eq hcov₁ hcov₂ heq
  exact ⟨net.sumReadout_eq_of_wlColorMultiset_eq G₁ x₁ G₂ x₂ readout hms,
    net.avgReadout_eq_of_wlColorMultiset_eq G₁ x₁ G₂ x₂ readout hms⟩

end ReadoutInvariance

end NeuralNetwork

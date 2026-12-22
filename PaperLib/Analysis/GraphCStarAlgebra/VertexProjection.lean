module

public import PaperLib.Analysis.GraphCStarAlgebra.MultiplierCorner
public import PaperLib.Analysis.GraphCStarAlgebra.Universal
public import TauCeti.Analysis.CStarAlgebra.Action.Equivariant
public import TauCeti.Analysis.CStarAlgebra.Action.Multiplier

/-!
# Vertex-Subset Multiplier Projections in Graph $C^*$-Algebras

For any row-finite directed graph $E = (E^0, E^1, r, s)$ and any subset of vertices
$V \subseteq E^0$, this module constructs the canonical vertex-subset $*$-projection
$P_V = \sum_{v \in V} p_v \in M(C^*(E))$ (`DirectedGraph.vertexProj`) in the multiplier algebra
`𝓜(ℂ, E.CStarAlgebra)` by extending finite orthogonal vertex-projection sums from the dense
$*$-algebraic core `E.coreSpan` via `DoubleCentralizer.ofAdjoint`.

We establish:
1. Existence, $*$-projection structure, left/right centralizer evaluation on path elements and
   spanning products $s_\mu s_\nu^*$, corner compression formulas on $P_V C^*(E) P_V$, uniqueness,
   and agreement with finite sums $\sum_{v \in F} p_v$ inside $C^*(E)$.
2. Boolean algebra laws ($P_\varnothing = 0$, $P_{E^0} = 1$, disjoint-union additivity, mutual
   orthogonality, and complementary multiplier projections for vertex partitions).
3. Invariance of $P_V$ under every weighted circle gauge action $\gamma^{E,f}$ and the induced
   restricted continuous circle action on the multiplier corner $P_V C^*(E) P_V$
   (`DirectedGraph.cornerWeightedGaugeAction`).
4. Commutation of $P_V$ with every element of the commutative diagonal $C^*$-subalgebra
   $\mathcal{D}(E)$ (`DirectedGraph.diagonal`), stability of $\mathcal{D}(E)$ under $P_V$, and
   coincidence of $\{P_V d : d \in \mathcal{D}(E)\}$ with $\{P_V d P_V : d \in \mathcal{D}(E)\}$.
5. Generator membership and fullness criteria for $P_V$ in $M(C^*(E))$, together with a concrete
   benchmark on `DirectedGraph.twoVertexEdgelessGraph` contrasting complementary proper non-full
   projections $P_{\{\mathrm{true}\}}$ and $P_{\{\mathrm{false}\}}$ with the full identity
   projection $P_{E^0} = 1$.

## Main declarations

- `DirectedGraph.vertexProj`, `DirectedGraph.vertexProj_of_not_isRowFinite`,
  `DirectedGraph.isStarProjection_vertexProj`: canonical vertex-subset multiplier projection
  $P_V \in M(C^*(E))$ and its $*$-projection property for row-finite graphs.
- `DirectedGraph.vertexProj_fst_pathElem`, `DirectedGraph.vertexProj_snd_pathElem`,
  `DirectedGraph.vertexProj_fst_pathElem_mul_star`,
  `DirectedGraph.vertexProj_snd_pathElem_mul_star`, `DirectedGraph.vertexProj_fst_p`,
  `DirectedGraph.vertexProj_snd_p`, `DirectedGraph.vertexProj_fst_s`,
  `DirectedGraph.vertexProj_snd_s`, `DirectedGraph.compressCLM_vertexProj_pathElem_mul_star`,
  `DirectedGraph.eq_vertexProj_of_fst_pathElem_mul_star`, `DirectedGraph.vertexProj_finset`,
  `DirectedGraph.vertexProj_singleton`: centralizer action on generators and path products, corner
  compression formula, uniqueness, and finite-subset agreement.
- `DirectedGraph.vertexProj_empty`, `DirectedGraph.vertexProj_univ`,
  `DirectedGraph.vertexProj_union_of_disjoint`,
  `DirectedGraph.vertexProj_mul_vertexProj_of_disjoint`,
  `DirectedGraph.areComplementaryProjections_vertexProj`: Boolean algebra identities and
  complementary projections.
- `DirectedGraph.weightedGaugeAction_vertexProj_fst`,
  `DirectedGraph.weightedGaugeAction_vertexProj_snd`,
  `DirectedGraph.multiplier_weightedGaugeAction_vertexProj`,
  `DirectedGraph.isInvariant_multiplierCorner_vertexProj`,
  `DirectedGraph.cornerWeightedGaugeAction`,
  `DirectedGraph.coe_cornerWeightedGaugeAction_apply`,
  `DirectedGraph.isEquivariant_subtype_cornerWeightedGaugeAction`: gauge invariance of $P_V$ and
  restricted circle action on $P_V C^*(E) P_V$.
- `DirectedGraph.vertexProj_fst_eq_snd_of_mem_diagonal`,
  `DirectedGraph.compressCLM_vertexProj_eq_fst_of_mem_diagonal`,
  `DirectedGraph.vertexProj_fst_mem_diagonal`,
  `DirectedGraph.vertexProj_fst_image_diagonal_eq_compressCLM`: commutation with and preservation of
  $\mathcal{D}(E)$.
- `DirectedGraph.p_mem_idealGen_vertexProj_of_mem`,
  `DirectedGraph.isFullProjection_vertexProj_of_forall_p_mem`,
  `DirectedGraph.isFullProjection_vertexProj_iff`,
  `DirectedGraph.twoVertexEdgelessGraph_vertexProj_witness`: ideal fullness criterion and
  disconnected two-vertex benchmark.

## References

* Kevin Aguyar Brix, Pete Gautam, *On strong shift equivalence for row-finite graphs and
  C*-algebras*, arXiv:2212.05481 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped CStarAlgebra MultiplierAlgebra

namespace DirectedGraph

universe u

/-! ### 1. Construction, Centralizer Formulas, Corner Compression, and Uniqueness -/

section Construction

private lemma p_range_mul_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path) :
    E.p μ.range * E.pathElem μ = E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.range_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h _ =>
    rw [Path.range_cons, E.pathElem_cons, ← mul_assoc,
      (E.isCuntzKriegerFamily_p_s hE).p_range_mul_s hE e]

private lemma pathElem_mul_p_source {E : DirectedGraph.{u}} (μ : E.Path) :
    E.pathElem μ * E.p μ.source = E.pathElem μ := by
  induction μ using Path.inductionOn with
  | vertex v =>
    rw [Path.source_vertex, E.pathElem_vertex, (E.isStarProjection_p v).isIdempotentElem.eq]
  | cons e μ' h ih =>
    rw [Path.source_cons, E.pathElem_cons, mul_assoc, ih]

private lemma p_mul_pathElem_of_ne {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {v : E.Vertex}
    {μ : E.Path} (hne : v ≠ μ.range) : E.p v * E.pathElem μ = 0 := by
  rw [← p_range_mul_pathElem hE μ, ← mul_assoc, E.p_mul_p_of_ne hne, zero_mul]

private noncomputable def finsetIndicatorSum (E : DirectedGraph.{u}) (V : Set E.Vertex)
    (F : Finset E.Vertex) : E.CStarAlgebra :=
  ∑ v ∈ F, V.indicator E.p v

private lemma indicator_p_mul_indicator_p_of_ne {E : DirectedGraph.{u}} (V : Set E.Vertex)
    {v w : E.Vertex} (hvw : v ≠ w) : V.indicator E.p v * V.indicator E.p w = 0 := by
  by_cases hv : v ∈ V <;> by_cases hw : w ∈ V <;> simp [hv, hw, E.p_mul_p_of_ne hvw]

private lemma isStarProjection_indicator_p (E : DirectedGraph.{u}) (V : Set E.Vertex)
    (v : E.Vertex) : IsStarProjection (V.indicator E.p v) := by
  by_cases hv : v ∈ V
  · rw [Set.indicator_of_mem hv]
    exact E.isStarProjection_p v
  · rw [Set.indicator_of_notMem hv]
    exact IsStarProjection.zero E.CStarAlgebra

private lemma isStarProjection_finsetIndicatorSum (E : DirectedGraph.{u}) (V : Set E.Vertex)
    (F : Finset E.Vertex) : IsStarProjection (finsetIndicatorSum E V F) := by
  induction F using Finset.cons_induction with
  | empty =>
    rw [finsetIndicatorSum, Finset.sum_empty]
    exact IsStarProjection.zero E.CStarAlgebra
  | cons a s has ih =>
    rw [finsetIndicatorSum, Finset.sum_cons]
    change IsStarProjection (V.indicator E.p a + finsetIndicatorSum E V s)
    have ha := isStarProjection_indicator_p E V a
    have hmul₁ : V.indicator E.p a * finsetIndicatorSum E V s = 0 := by
      rw [finsetIndicatorSum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun v hv ↦
        indicator_p_mul_indicator_p_of_ne V (ne_of_mem_of_not_mem hv has).symm
    have hmul₂ : finsetIndicatorSum E V s * V.indicator E.p a = 0 := by
      rw [finsetIndicatorSum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun v hv ↦
        indicator_p_mul_indicator_p_of_ne V (ne_of_mem_of_not_mem hv has)
    refine ⟨?_, ha.isSelfAdjoint.add ih.isSelfAdjoint⟩
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, ha.isIdempotentElem.eq,
      ih.isIdempotentElem.eq, hmul₁, hmul₂, add_zero, zero_add]

private lemma exists_finset_leftSupport {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {x : E.CStarAlgebra} (hx : x ∈ E.coreSpan) :
    ∃ F : Finset E.Vertex, ∀ v ∉ F, E.p v * x = 0 := by
  classical
  rw [E.coreSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨μ, ν, _, rfl⟩
    refine ⟨{μ.range}, fun v hv ↦ ?_⟩
    rw [Finset.mem_singleton] at hv
    rw [← mul_assoc, p_mul_pathElem_of_ne hE hv, zero_mul]
  | zero => exact ⟨∅, fun _ _ ↦ mul_zero _⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨F₁, hF₁⟩
    rcases ih₂ with ⟨F₂, hF₂⟩
    refine ⟨F₁ ∪ F₂, fun v hv ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hv
    rw [mul_add, hF₁ v hv.1, hF₂ v hv.2, add_zero]
  | smul c x₁ _ ih =>
    rcases ih with ⟨F, hF⟩
    exact ⟨F, fun v hv ↦ by rw [mul_smul_comm, hF v hv, smul_zero]⟩

private lemma finsetIndicatorSum_mul_eq_of_subset {E : DirectedGraph.{u}} (V : Set E.Vertex)
    {F₁ F₂ : Finset E.Vertex} (hsub : F₁ ⊆ F₂) {x : E.CStarAlgebra}
    (hF₁ : ∀ v ∉ F₁, E.p v * x = 0) :
    finsetIndicatorSum E V F₂ * x = finsetIndicatorSum E V F₁ * x := by
  classical
  rw [← Finset.sdiff_union_of_subset hsub, finsetIndicatorSum,
    Finset.sum_union Finset.sdiff_disjoint, add_mul]
  have hzero : (∑ v ∈ F₂ \ F₁, V.indicator E.p v) * x = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv₁ : v ∉ F₁ := (Finset.mem_sdiff.mp hv).2
    by_cases hvV : v ∈ V <;> simp [hvV, hF₁ v hv₁]
  rw [hzero, zero_add]
  rfl

private lemma finsetIndicatorSum_mul_eq_of_leftSupport {E : DirectedGraph.{u}} (V : Set E.Vertex)
    {F₁ F₂ : Finset E.Vertex} {x : E.CStarAlgebra}
    (h₁ : ∀ v ∉ F₁, E.p v * x = 0) (h₂ : ∀ v ∉ F₂, E.p v * x = 0) :
    finsetIndicatorSum E V F₁ * x = finsetIndicatorSum E V F₂ * x := by
  classical
  rw [← finsetIndicatorSum_mul_eq_of_subset V Finset.subset_union_left h₁,
    ← finsetIndicatorSum_mul_eq_of_subset V Finset.subset_union_right h₂]

private noncomputable def coreLeftFun {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (x : E.coreSpan) : E.CStarAlgebra :=
  finsetIndicatorSum E V (exists_finset_leftSupport hE x.property).choose * x.val

private lemma coreLeftFun_eq_of_leftSupport {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (x : E.coreSpan) {F : Finset E.Vertex}
    (hF : ∀ v ∉ F, E.p v * x.val = 0) :
    coreLeftFun hE V x = finsetIndicatorSum E V F * x.val :=
  finsetIndicatorSum_mul_eq_of_leftSupport V
      (exists_finset_leftSupport hE x.property).choose_spec hF

private noncomputable def coreLeftCLM {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) : E.coreSpan →L[ℂ] E.CStarAlgebra :=
  LinearMap.mkContinuous
    { toFun := coreLeftFun hE V
      map_add' := fun x y ↦ by
        classical
        obtain ⟨F₁, hF₁⟩ := exists_finset_leftSupport hE x.property
        obtain ⟨F₂, hF₂⟩ := exists_finset_leftSupport hE y.property
        have h₁ : ∀ v ∉ F₁ ∪ F₂, E.p v * x.val = 0 :=
          fun v hv ↦ hF₁ v fun h ↦ hv (Finset.mem_union_left F₂ h)
        have h₂ : ∀ v ∉ F₁ ∪ F₂, E.p v * y.val = 0 :=
          fun v hv ↦ hF₂ v fun h ↦ hv (Finset.mem_union_right F₁ h)
        have hxy : ∀ v ∉ F₁ ∪ F₂, E.p v * (x + y).val = 0 := fun v hv ↦ by
          change E.p v * (x.val + y.val) = 0
          rw [mul_add, h₁ v hv, h₂ v hv, add_zero]
        rw [coreLeftFun_eq_of_leftSupport hE V (x + y) hxy,
          coreLeftFun_eq_of_leftSupport hE V x h₁,
          coreLeftFun_eq_of_leftSupport hE V y h₂]
        exact mul_add _ x.val y.val
      map_smul' := fun c x ↦ by
        obtain ⟨F, hF⟩ := exists_finset_leftSupport hE x.property
        have hcx : ∀ v ∉ F, E.p v * (c • x).val = 0 := fun v hv ↦ by
          change E.p v * (c • x.val) = 0
          rw [mul_smul_comm, hF v hv, smul_zero]
        rw [coreLeftFun_eq_of_leftSupport hE V (c • x) hcx,
          coreLeftFun_eq_of_leftSupport hE V x hF, RingHom.id_apply]
        exact mul_smul_comm c _ x.val }
    1 fun x ↦ by
      let F := (exists_finset_leftSupport hE x.property).choose
      calc ‖coreLeftFun hE V x‖
          = ‖finsetIndicatorSum E V F * x.val‖ := rfl
        _ ≤ ‖finsetIndicatorSum E V F‖ * ‖x.val‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
            (isStarProjection_finsetIndicatorSum E V F).norm_le (norm_nonneg x)

private lemma denseRange_coreSpan_subtypeL {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    DenseRange (E.coreSpan.subtypeL : E.coreSpan →L[ℂ] E.CStarAlgebra) := by
  change Dense (Set.range (Subtype.val : E.coreSpan → E.CStarAlgebra))
  rw [Subtype.range_coe]
  exact E.dense_coreSpan hE

private noncomputable def rowFiniteLeftCentralizer {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) : E.CStarAlgebra →L[ℂ] E.CStarAlgebra :=
  (coreLeftCLM hE V).extend E.coreSpan.subtypeL

private lemma rowFiniteLeftCentralizer_coe {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (x : E.coreSpan) :
    rowFiniteLeftCentralizer hE V x.val = coreLeftFun hE V x :=
  (coreLeftCLM hE V).extend_eq (denseRange_coreSpan_subtypeL hE)
    isUniformEmbedding_subtypeVal.isUniformInducing x

private lemma star_rowFiniteLeftCentralizer_mul {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (x y : E.CStarAlgebra) :
    star (rowFiniteLeftCentralizer hE V x) * y =
      star x * rowFiniteLeftCentralizer hE V y := by
  have hd := denseRange_coreSpan_subtypeL hE
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine hd.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun w ↦ ?_
  classical
  obtain ⟨F₁, hF₁⟩ := exists_finset_leftSupport hE u.property
  obtain ⟨F₂, hF₂⟩ := exists_finset_leftSupport hE w.property
  have hu : ∀ v ∉ F₁ ∪ F₂, E.p v * u.val = 0 :=
    fun v hv ↦ hF₁ v fun h ↦ hv (Finset.mem_union_left F₂ h)
  have hw : ∀ v ∉ F₁ ∪ F₂, E.p v * w.val = 0 :=
    fun v hv ↦ hF₂ v fun h ↦ hv (Finset.mem_union_right F₁ h)
  change star (rowFiniteLeftCentralizer hE V u.val) * w.val =
    star u.val * rowFiniteLeftCentralizer hE V w.val
  rw [rowFiniteLeftCentralizer_coe hE V u, rowFiniteLeftCentralizer_coe hE V w,
    coreLeftFun_eq_of_leftSupport hE V u hu, coreLeftFun_eq_of_leftSupport hE V w hw,
    star_mul, (isStarProjection_finsetIndicatorSum E V (F₁ ∪ F₂)).isSelfAdjoint.star_eq,
    mul_assoc]

/-- For any directed graph `E` and vertex subset `V ⊆ E⁰`, the canonical vertex-subset multiplier
projection $P_V = \sum_{v \in V} p_v \in M(C^*(E))$ when `E` is row-finite (and `0` otherwise). -/
noncomputable def vertexProj (E : DirectedGraph.{u}) (V : Set E.Vertex) :
    𝓜(ℂ, E.CStarAlgebra) :=
  @dite _ E.IsRowFinite (Classical.propDecidable _)
    (fun hE ↦ DoubleCentralizer.ofAdjoint (rowFiniteLeftCentralizer hE V)
      (rowFiniteLeftCentralizer hE V) (star_rowFiniteLeftCentralizer_mul hE V))
    (fun _ ↦ 0)

/-- When `E` is not row-finite, `E.vertexProj V` defaults to `0`. -/
theorem vertexProj_of_not_isRowFinite {E : DirectedGraph.{u}} (hE : ¬ E.IsRowFinite)
    (V : Set E.Vertex) : E.vertexProj V = 0 := by
  rw [vertexProj, dite_eq_right hE]

private lemma vertexProj_eq_ofAdjoint {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) :
    E.vertexProj V =
      DoubleCentralizer.ofAdjoint (rowFiniteLeftCentralizer hE V) (rowFiniteLeftCentralizer hE V)
        (star_rowFiniteLeftCentralizer_mul hE V) := by
  rw [vertexProj, dite_eq_left hE]

private lemma vertexProj_snd_eq_star_fst_star {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (x : E.CStarAlgebra) :
    (E.vertexProj V).snd x = star ((E.vertexProj V).fst (star x)) := by
  rw [vertexProj_eq_ofAdjoint hE V, DoubleCentralizer.ofAdjoint_snd_apply,
    DoubleCentralizer.ofAdjoint_fst]

private lemma vertexProj_fst_pathElem_mul_star_of_source_eq {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) (V : Set E.Vertex) (μ ν : E.Path) [Decidable (μ.range ∈ V)]
    (h : μ.source = ν.source) :
    (E.vertexProj V).fst (E.pathElem μ * star (E.pathElem ν)) =
      if μ.range ∈ V then E.pathElem μ * star (E.pathElem ν) else 0 := by
  let z : E.coreSpan := ⟨E.pathElem μ * star (E.pathElem ν), E.pathElem_mul_star_mem_coreSpan h⟩
  have hsupp : ∀ v ∉ ({μ.range} : Finset E.Vertex), E.p v * z.val = 0 := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (p_mul_pathElem_of_ne hE hv)).trans
      (zero_mul _))
  rw [vertexProj_eq_ofAdjoint hE V, DoubleCentralizer.ofAdjoint_fst]
  change rowFiniteLeftCentralizer hE V z.val = _
  rw [rowFiniteLeftCentralizer_coe hE V z, coreLeftFun_eq_of_leftSupport hE V z hsupp,
    finsetIndicatorSum, Finset.sum_singleton]
  change V.indicator E.p μ.range * (E.pathElem μ * star (E.pathElem ν)) = _
  by_cases hμ : μ.range ∈ V
  · rw [Set.indicator_of_mem hμ, ite_eq_left hμ, ← mul_assoc, p_range_mul_pathElem hE μ]
  · rw [Set.indicator_of_notMem hμ, ite_eq_right hμ, zero_mul]

/-- Left centralizer action of `E.vertexProj V` on any path element `E.pathElem μ`. -/
@[simp, grind =]
theorem vertexProj_fst_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (μ : E.Path) [Decidable (μ.range ∈ V)] :
    (E.vertexProj V).fst (E.pathElem μ) = if μ.range ∈ V then E.pathElem μ else 0 := by
  have heq : E.pathElem μ = E.pathElem μ * star (E.pathElem (.vertex μ.source)) := by
    rw [E.pathElem_vertex, (E.isStarProjection_p μ.source).isSelfAdjoint.star_eq,
      pathElem_mul_p_source μ]
  nth_rw 1 [heq]
  rw [vertexProj_fst_pathElem_mul_star_of_source_eq hE V μ (.vertex μ.source) rfl, ← heq]

/-- Left centralizer action of `E.vertexProj V` on $s_\mu s_\nu^*$. -/
@[simp, grind =]
theorem vertexProj_fst_pathElem_mul_star {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (μ ν : E.Path) [Decidable (μ.range ∈ V)] :
    (E.vertexProj V).fst (E.pathElem μ * star (E.pathElem ν)) =
      if μ.range ∈ V then E.pathElem μ * star (E.pathElem ν) else 0 := by
  rw [DoubleCentralizer.fst_mul, E.vertexProj_fst_pathElem hE V μ]
  by_cases hμ : μ.range ∈ V <;> simp [hμ]

/-- Right centralizer action of `E.vertexProj V` on $s_\mu s_\nu^*$. -/
@[simp, grind =]
theorem vertexProj_snd_pathElem_mul_star {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (μ ν : E.Path) [Decidable (ν.range ∈ V)] :
    (E.vertexProj V).snd (E.pathElem μ * star (E.pathElem ν)) =
      if ν.range ∈ V then E.pathElem μ * star (E.pathElem ν) else 0 := by
  rw [vertexProj_snd_eq_star_fst_star hE V, star_mul, star_star,
    E.vertexProj_fst_pathElem_mul_star hE V ν μ]
  by_cases hν : ν.range ∈ V <;> simp [hν]

/-- Right centralizer action of `E.vertexProj V` on any path element `E.pathElem μ`. -/
@[simp, grind =]
theorem vertexProj_snd_pathElem {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (μ : E.Path) [Decidable (μ.source ∈ V)] :
    (E.vertexProj V).snd (E.pathElem μ) = if μ.source ∈ V then E.pathElem μ else 0 := by
  classical
  have heq : E.pathElem μ = E.pathElem μ * star (E.pathElem (.vertex μ.source)) := by
    rw [E.pathElem_vertex, (E.isStarProjection_p μ.source).isSelfAdjoint.star_eq,
      pathElem_mul_p_source μ]
  nth_rw 1 [heq]
  rw [E.vertexProj_snd_pathElem_mul_star hE V μ (.vertex μ.source), ← heq]
  by_cases hμ : μ.source ∈ V <;> simp [hμ]

@[simp, grind =]
theorem vertexProj_fst_p {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (V : Set E.Vertex)
    (v : E.Vertex) [Decidable (v ∈ V)] :
    (E.vertexProj V).fst (E.p v) = if v ∈ V then E.p v else 0 := by
  classical
  rw [← E.pathElem_vertex v, E.vertexProj_fst_pathElem hE V (.vertex v)]
  by_cases hv : v ∈ V <;> simp [hv]

@[simp, grind =]
theorem vertexProj_snd_p {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (V : Set E.Vertex)
    (v : E.Vertex) [Decidable (v ∈ V)] :
    (E.vertexProj V).snd (E.p v) = if v ∈ V then E.p v else 0 := by
  classical
  rw [← E.pathElem_vertex v, E.vertexProj_snd_pathElem hE V (.vertex v)]
  by_cases hv : v ∈ V <;> simp [hv]

@[simp, grind =]
theorem vertexProj_fst_s {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (V : Set E.Vertex)
    (e : E.Edge) [Decidable (E.range e ∈ V)] :
    (E.vertexProj V).fst (E.s e) = if E.range e ∈ V then E.s e else 0 := by
  classical
  rw [← E.pathElem_single e, E.vertexProj_fst_pathElem hE V (.single e)]
  by_cases he : E.range e ∈ V <;> simp [he]

@[simp, grind =]
theorem vertexProj_snd_s {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (V : Set E.Vertex)
    (e : E.Edge) [Decidable (E.source e ∈ V)] :
    (E.vertexProj V).snd (E.s e) = if E.source e ∈ V then E.s e else 0 := by
  classical
  rw [← E.pathElem_single e, E.vertexProj_snd_pathElem hE V (.single e)]
  by_cases he : E.source e ∈ V <;> simp [he]

private lemma clm_eq_of_eq_on_coreSpan {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T₁ T₂ : E.CStarAlgebra →L[ℂ] F}
    (h : ∀ (μ ν : E.Path), μ.source = ν.source →
      T₁ (E.pathElem μ * star (E.pathElem ν)) = T₂ (E.pathElem μ * star (E.pathElem ν))) :
    T₁ = T₂ := by
  ext x
  have hcore : ∀ y ∈ E.coreSpan, T₁ y = T₂ y := fun y hy ↦ by
    rw [E.coreSpan_def] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨μ, ν, hμν, rfl⟩
      exact h μ ν hμν
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | smul c _ _ ih => rw [map_smul, map_smul, ih]
  exact (isClosed_eq T₁.continuous T₂.continuous).closure_subset_iff.mpr hcore
    ((E.dense_coreSpan hE).closure_eq ▸ Set.mem_univ x)

private lemma multiplier_ext_coreSpan {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {M₁ M₂ : 𝓜(ℂ, E.CStarAlgebra)}
    (h : ∀ (μ ν : E.Path), μ.source = ν.source →
      M₁.fst (E.pathElem μ * star (E.pathElem ν)) =
        M₂.fst (E.pathElem μ * star (E.pathElem ν))) :
    M₁ = M₂ :=
  DoubleCentralizer.ext_fst <| DFunLike.congr_fun (clm_eq_of_eq_on_coreSpan hE h)

private lemma mul_fst_apply {C : Type*} [NonUnitalCStarAlgebra C] (M₁ M₂ : 𝓜(ℂ, C)) (c : C) :
    (M₁ * M₂).fst c = M₁.fst (M₂.fst c) := by
  apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
  rw [← DoubleCentralizer.mul_coe_eq_coe_fst, mul_assoc, DoubleCentralizer.mul_coe_eq_coe_fst,
    DoubleCentralizer.mul_coe_eq_coe_fst]

private lemma add_fst_apply {C : Type*} [NonUnitalCStarAlgebra C] (M₁ M₂ : 𝓜(ℂ, C)) (c : C) :
    (M₁ + M₂).fst c = M₁.fst c + M₂.fst c := by
  apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
  rw [← DoubleCentralizer.mul_coe_eq_coe_fst, add_mul, DoubleCentralizer.mul_coe_eq_coe_fst,
    DoubleCentralizer.mul_coe_eq_coe_fst, DoubleCentralizer.coe_add]

/-- For any row-finite directed graph `E` and subset `V ⊆ E⁰`, `E.vertexProj V` is a
$*$-projection in `𝓜(ℂ, E.CStarAlgebra)`. -/
theorem isStarProjection_vertexProj {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) : IsStarProjection (E.vertexProj V) := by
  classical
  refine ⟨?_, ?_⟩
  · refine multiplier_ext_coreSpan hE fun μ ν _ ↦ ?_
    rw [mul_fst_apply, E.vertexProj_fst_pathElem_mul_star hE V μ ν]
    by_cases hμ : μ.range ∈ V <;> simp [hμ, hE]
  · rw [IsSelfAdjoint, vertexProj_eq_ofAdjoint hE V, DoubleCentralizer.star_ofAdjoint]

/-- Corner compression formula on spanning elements: compressing $s_\mu s_\nu^*$ by $P_V$ yields
$s_\mu s_\nu^*$ when both $r(\mu) \in V$ and $r(\nu) \in V$, and $0$ otherwise. -/
theorem compressCLM_vertexProj_pathElem_mul_star {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) (μ ν : E.Path) [Decidable (μ.range ∈ V ∧ ν.range ∈ V)] :
    (E.isStarProjection_vertexProj hE V).compressCLM (E.pathElem μ * star (E.pathElem ν)) =
      if μ.range ∈ V ∧ ν.range ∈ V then E.pathElem μ * star (E.pathElem ν) else 0 := by
  classical
  rw [IsStarProjection.compressCLM_apply, E.vertexProj_snd_pathElem_mul_star hE V μ ν]
  by_cases hν : ν.range ∈ V
  · by_cases hμ : μ.range ∈ V <;> simp [hμ, hν, hE]
  · simp [hν]

/-- Uniqueness of $P_V \in M(C^*(E))$: any multiplier whose left centralizer acts on spanning
products $s_\mu s_\nu^*$ ($s(\mu) = s(\nu)$) as the indicator of $r(\mu) \in V$ coincides with
`E.vertexProj V`. -/
theorem eq_vertexProj_of_fst_pathElem_mul_star {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) [DecidablePred (· ∈ V)] {M : 𝓜(ℂ, E.CStarAlgebra)}
    (hM : ∀ (μ ν : E.Path), μ.source = ν.source →
      M.fst (E.pathElem μ * star (E.pathElem ν)) =
        if μ.range ∈ V then E.pathElem μ * star (E.pathElem ν) else 0) :
    M = E.vertexProj V :=
  multiplier_ext_coreSpan hE fun μ ν h ↦
    (hM μ ν h).trans (E.vertexProj_fst_pathElem_mul_star hE V μ ν).symm

/-- For any finite subset `F : Finset E.Vertex` in a row-finite graph `E`, the multiplier
projection `E.vertexProj (F : Set E.Vertex)` coincides with the image of $\sum_{v \in F} p_v \in
C^*(E)$ in $M(C^*(E))$. -/
theorem vertexProj_finset {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (F : Finset E.Vertex) :
    E.vertexProj (F : Set E.Vertex) =
      ((∑ v ∈ F, E.p v : E.CStarAlgebra) : 𝓜(ℂ, E.CStarAlgebra)) := by
  classical
  symm
  refine eq_vertexProj_of_fst_pathElem_mul_star hE (F : Set E.Vertex) fun μ ν _ ↦ ?_
  change (∑ v ∈ F, E.p v) * (E.pathElem μ * star (E.pathElem ν)) = _
  rw [Finset.sum_mul]
  by_cases hμ : μ.range ∈ F
  · rw [ite_eq_left (Finset.mem_coe.mpr hμ), Finset.sum_eq_single μ.range]
    · rw [← mul_assoc, p_range_mul_pathElem hE μ]
    · intro v _ hv
      rw [← mul_assoc, p_mul_pathElem_of_ne hE hv, zero_mul]
    · intro hnot
      exact absurd hμ hnot
  · rw [ite_eq_right (by simpa using hμ)]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hne : v ≠ μ.range := fun heq ↦ hμ (heq ▸ hv)
    rw [← mul_assoc, p_mul_pathElem_of_ne hE hne, zero_mul]

/-- For a single vertex `v ∈ E⁰` in a row-finite graph `E`, `E.vertexProj {v}` coincides with
`(E.p v : 𝓜(ℂ, E.CStarAlgebra))`. -/
theorem vertexProj_singleton {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (v : E.Vertex) :
    E.vertexProj {v} = (E.p v : 𝓜(ℂ, E.CStarAlgebra)) := by
  simpa using E.vertexProj_finset hE {v}

end Construction

/-! ### 2. Boolean Algebra Identities and Complementary Projections -/

section BooleanAlgebra

/-- For a row-finite graph `E`, the empty vertex subset gives the zero multiplier $P_\varnothing =
0$. -/
@[simp, grind =]
theorem vertexProj_empty {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    E.vertexProj ∅ = 0 := by
  classical
  exact (eq_vertexProj_of_fst_pathElem_mul_star hE ∅ (M := 0) fun _ _ _ ↦ by simp).symm

/-- For a row-finite graph `E`, the full vertex set gives the identity multiplier $P_{E^0} = 1$. -/
@[simp, grind =]
theorem vertexProj_univ {E : DirectedGraph.{u}} (hE : E.IsRowFinite) :
    E.vertexProj Set.univ = 1 := by
  classical
  exact (eq_vertexProj_of_fst_pathElem_mul_star hE Set.univ (M := 1) fun _ _ _ ↦ by simp).symm

/-- Disjoint additivity of vertex-subset multiplier projections: $P_{V_1 \cup V_2} = P_{V_1} +
P_{V_2}$ whenever $V_1 \cap V_2 = \varnothing$. -/
theorem vertexProj_union_of_disjoint {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V₁ V₂ : Set E.Vertex} (hd : Disjoint V₁ V₂) :
    E.vertexProj (V₁ ∪ V₂) = E.vertexProj V₁ + E.vertexProj V₂ := by
  classical
  symm
  refine eq_vertexProj_of_fst_pathElem_mul_star hE (V₁ ∪ V₂) fun μ ν _ ↦ ?_
  rw [add_fst_apply, E.vertexProj_fst_pathElem_mul_star hE V₁ μ ν,
    E.vertexProj_fst_pathElem_mul_star hE V₂ μ ν]
  by_cases h₁ : μ.range ∈ V₁
  · have h₂ : μ.range ∉ V₂ := Set.disjoint_left.mp hd h₁
    simp [h₁, h₂]
  · by_cases h₂ : μ.range ∈ V₂ <;> simp [h₁, h₂]

/-- Disjoint vertex subsets yield mutually orthogonal multiplier projections:
$P_{V_1} P_{V_2} = 0$ whenever $V_1 \cap V_2 = \varnothing$. -/
theorem vertexProj_mul_vertexProj_of_disjoint {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V₁ V₂ : Set E.Vertex} (hd : Disjoint V₁ V₂) :
    E.vertexProj V₁ * E.vertexProj V₂ = 0 := by
  classical
  refine multiplier_ext_coreSpan hE fun μ ν _ ↦ ?_
  rw [mul_fst_apply, E.vertexProj_fst_pathElem_mul_star hE V₂ μ ν]
  by_cases h₂ : μ.range ∈ V₂
  · have h₁ : μ.range ∉ V₁ := Set.disjoint_right.mp hd h₂
    simp [h₁, h₂, hE]
  · simp [h₂]

/-- Any partition $E^0 = V_1 \sqcup V_2$ of the vertex set of a row-finite graph `E` yields
complementary $*$-projections $P_{V_1}, P_{V_2} \in M(C^*(E))$. -/
theorem areComplementaryProjections_vertexProj {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V₁ V₂ : Set E.Vertex} (hd : Disjoint V₁ V₂) (hu : V₁ ∪ V₂ = Set.univ) :
    DoubleCentralizer.AreComplementaryProjections (E.vertexProj V₁) (E.vertexProj V₂) := by
  refine ⟨E.isStarProjection_vertexProj hE V₁, E.isStarProjection_vertexProj hE V₂, ?_⟩
  rw [← E.vertexProj_union_of_disjoint hE hd, hu, E.vertexProj_univ hE]

end BooleanAlgebra

/-! ### 3. Gauge Invariance and Restricted Circle Action on $P_V C^*(E) P_V$ -/

section GaugeInvariance

/-- Every weighted circle gauge action $\gamma^{E,f}$ commutes with the left centralizer of
`E.vertexProj V`: $\gamma_z^{E,f}(P_V x) = P_V \gamma_z^{E,f}(x)$. -/
theorem weightedGaugeAction_vertexProj_fst {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) (z : Circle) (x : E.CStarAlgebra) :
    E.weightedGaugeAction f z ((E.vertexProj V).fst x) =
      (E.vertexProj V).fst (E.weightedGaugeAction f z x) := by
  classical
  let αz := (E.weightedGaugeAction f).toContinuousLinearMap z
  have hclm : αz.comp (E.vertexProj V).fst = (E.vertexProj V).fst.comp αz := by
    refine clm_eq_of_eq_on_coreSpan hE fun μ ν _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, TauCeti.CStarAction.toContinuousLinearMap_apply, αz]
    have hact : E.weightedGaugeAction f z (E.pathElem μ * star (E.pathElem ν)) =
        (((z ^ μ.weight f : Circle) : ℂ) * star ((z ^ ν.weight f : Circle) : ℂ)) •
          (E.pathElem μ * star (E.pathElem ν)) := by
      rw [map_mul, map_star, E.weightedGaugeAction_pathElem, E.weightedGaugeAction_pathElem,
        Circle.smul_def, Circle.smul_def, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hact, map_smul, E.vertexProj_fst_pathElem_mul_star hE V μ ν]
    by_cases hμ : μ.range ∈ V
    · rw [ite_eq_left hμ, hact]
    · rw [ite_eq_right hμ, map_zero, smul_zero]
  simpa only [ContinuousLinearMap.comp_apply, TauCeti.CStarAction.toContinuousLinearMap_apply,
    αz] using DFunLike.congr_fun hclm x

/-- Every weighted circle gauge action $\gamma^{E,f}$ commutes with the right centralizer of
`E.vertexProj V`: $\gamma_z^{E,f}(x P_V) = \gamma_z^{E,f}(x) P_V$. -/
theorem weightedGaugeAction_vertexProj_snd {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) (z : Circle) (x : E.CStarAlgebra) :
    E.weightedGaugeAction f z ((E.vertexProj V).snd x) =
      (E.vertexProj V).snd (E.weightedGaugeAction f z x) := by
  rw [vertexProj_snd_eq_star_fst_star hE V x, map_star (E.weightedGaugeAction f z),
    E.weightedGaugeAction_vertexProj_fst hE f V z (star x),
    map_star (E.weightedGaugeAction f z) x, ← vertexProj_snd_eq_star_fst_star hE V]

/-- Every weighted circle gauge action $\gamma^{E,f}$ fixes $P_V$ under the induced action on
$M(C^*(E))$. -/
@[simp]
theorem multiplier_weightedGaugeAction_vertexProj {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) (z : Circle) :
    (E.weightedGaugeAction f).multiplier z (E.vertexProj V) = E.vertexProj V := by
  refine DoubleCentralizer.ext_fst fun x ↦ ?_
  rw [TauCeti.CStarAction.multiplier_apply_fst, E.weightedGaugeAction_vertexProj_fst hE f V z,
    TauCeti.CStarAction.apply_inv_apply]

/-- The multiplier corner $P_V C^*(E) P_V$ is invariant under every weighted circle gauge action
$\gamma^{E,f}$. -/
theorem isInvariant_multiplierCorner_vertexProj {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) :
    IsInvariant (fun z a ↦ E.weightedGaugeAction f z a)
      ((E.isStarProjection_vertexProj hE V).multiplierCorner : Set E.CStarAlgebra) := by
  intro z a ha
  rw [SetLike.mem_coe, IsStarProjection.mem_multiplierCorner_iff] at ha ⊢
  refine ⟨?_, ?_⟩
  · rw [← E.weightedGaugeAction_vertexProj_fst hE f V z a, ha.1]
  · rw [← E.weightedGaugeAction_vertexProj_snd hE f V z a, ha.2]

/-- The restricted point-norm continuous circle action of $\gamma^{E,f}$ on the multiplier corner
$P_V C^*(E) P_V$. -/
noncomputable def cornerWeightedGaugeAction {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) :
    TauCeti.CStarAction Circle (E.isStarProjection_vertexProj hE V).multiplierCorner :=
  (E.weightedGaugeAction f).restrict (E.isStarProjection_vertexProj hE V).multiplierCorner
    (E.isInvariant_multiplierCorner_vertexProj hE f V)

/-- Definitional unfolding of `DirectedGraph.cornerWeightedGaugeAction`. -/
theorem cornerWeightedGaugeAction_def {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) :
    E.cornerWeightedGaugeAction hE f V =
      (E.weightedGaugeAction f).restrict (E.isStarProjection_vertexProj hE V).multiplierCorner
        (E.isInvariant_multiplierCorner_vertexProj hE f V) := by
  rfl

@[simp, grind =]
theorem coe_cornerWeightedGaugeAction_apply {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (f : E.Edge → ℤ) (V : Set E.Vertex) (z : Circle)
    (x : (E.isStarProjection_vertexProj hE V).multiplierCorner) :
    ((E.cornerWeightedGaugeAction hE f V z x :
      (E.isStarProjection_vertexProj hE V).multiplierCorner) : E.CStarAlgebra) =
      E.weightedGaugeAction f z x := by
  rw [cornerWeightedGaugeAction_def]
  exact (E.weightedGaugeAction f).coe_restrict_apply _ _ z x

/-- The canonical inclusion $P_V C^*(E) P_V \hookrightarrow C^*(E)$ is equivariant with respect to
`E.cornerWeightedGaugeAction hE f V` and `E.weightedGaugeAction f`. -/
theorem isEquivariant_subtype_cornerWeightedGaugeAction {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) (f : E.Edge → ℤ) (V : Set E.Vertex) :
    (E.cornerWeightedGaugeAction hE f V).IsEquivariant (E.weightedGaugeAction f)
      (NonUnitalStarSubalgebraClass.subtype
        (E.isStarProjection_vertexProj hE V).multiplierCorner) :=
  (E.weightedGaugeAction f).isEquivariant_subtype
    (E.isStarProjection_vertexProj hE V).multiplierCorner
    (E.isInvariant_multiplierCorner_vertexProj hE f V)

end GaugeInvariance

/-! ### 4. Commutation with the Diagonal Subalgebra $\mathcal{D}(E)$ -/

section DiagonalCommutation

/-- Every vertex-subset multiplier projection $P_V$ commutes with every element $d \in
\mathcal{D}(E)$: $P_V d = d P_V$. -/
theorem vertexProj_fst_eq_snd_of_mem_diagonal {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) {d : E.CStarAlgebra} (hd : d ∈ E.diagonal) :
    (E.vertexProj V).fst d = (E.vertexProj V).snd d := by
  classical
  have hd' : d ∈ closure (Submodule.span ℂ
      (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)) : Set E.CStarAlgebra) := by
    rwa [← E.coe_diagonal_eq_closure_span hE]
  have hspan : ∀ x ∈ Submodule.span ℂ
      (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)),
      (E.vertexProj V).fst x = (E.vertexProj V).snd x := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨μ, rfl⟩
      rw [E.vertexProj_fst_pathElem_mul_star hE V μ μ, E.vertexProj_snd_pathElem_mul_star hE V μ μ]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | smul c _ _ ih => rw [map_smul, map_smul, ih]
  exact (isClosed_eq (E.vertexProj V).fst.continuous
    (E.vertexProj V).snd.continuous).closure_subset_iff.mpr hspan hd'

/-- On the diagonal subalgebra $\mathcal{D}(E)$, two-sided compression $P_V d P_V$ coincides with
one-sided multiplication $P_V d$. -/
theorem compressCLM_vertexProj_eq_fst_of_mem_diagonal {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) {d : E.CStarAlgebra} (hd : d ∈ E.diagonal) :
    (E.isStarProjection_vertexProj hE V).compressCLM d = (E.vertexProj V).fst d := by
  rw [IsStarProjection.compressCLM_apply, ← E.vertexProj_fst_eq_snd_of_mem_diagonal hE V hd,
    (E.isStarProjection_vertexProj hE V).fst_fst_apply]

/-- The diagonal subalgebra $\mathcal{D}(E)$ is stable under left multiplication by $P_V$. -/
theorem vertexProj_fst_mem_diagonal {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) {d : E.CStarAlgebra} (hd : d ∈ E.diagonal) :
    (E.vertexProj V).fst d ∈ E.diagonal := by
  classical
  have hd' : d ∈ closure (Submodule.span ℂ
      (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)) : Set E.CStarAlgebra) := by
    rwa [← E.coe_diagonal_eq_closure_span hE]
  have hspan : ∀ x ∈ Submodule.span ℂ
      (Set.range fun μ : E.Path ↦ E.pathElem μ * star (E.pathElem μ)),
      (E.vertexProj V).fst x ∈ E.diagonal := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨μ, rfl⟩
      rw [E.vertexProj_fst_pathElem_mul_star hE V μ μ]
      by_cases hμ : μ.range ∈ V
      · rw [ite_eq_left hμ]
        exact E.pathElem_mul_star_mem_diagonal μ
      · rw [ite_eq_right hμ]
        exact E.diagonal.zero_mem
    | zero =>
      rw [map_zero]
      exact E.diagonal.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact E.diagonal.add_mem ih₁ ih₂
    | smul c _ _ ih =>
      rw [map_smul]
      exact SMulMemClass.smul_mem c ih
  exact (E.isClosed_diagonal.preimage (E.vertexProj V).fst.continuous).closure_subset_iff.mpr
    hspan hd'

/-- The image $\{P_V d : d \in \mathcal{D}(E)\}$ coincides with the compressed image
$\{P_V d P_V : d \in \mathcal{D}(E)\}$. -/
theorem vertexProj_fst_image_diagonal_eq_compressCLM {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (V : Set E.Vertex) :
    (E.vertexProj V).fst '' (E.diagonal : Set E.CStarAlgebra) =
      (E.isStarProjection_vertexProj hE V).compressCLM '' (E.diagonal : Set E.CStarAlgebra) :=
  Set.image_congr fun _ hd ↦ (E.compressCLM_vertexProj_eq_fst_of_mem_diagonal hE V hd).symm

end DiagonalCommutation

/-! ### 5. Fullness Criterion and Disconnected Two-Vertex Benchmark -/

section FullnessAndBenchmarks

/-- Every vertex projection $p_v$ with $v \in V$ belongs to the closed two-sided ideal generated by
$P_V$ in $C^*(E)$. -/
theorem p_mem_idealGen_vertexProj_of_mem {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V : Set E.Vertex} {v : E.Vertex} (hv : v ∈ V) :
    E.p v ∈ (E.vertexProj V).idealGen := by
  classical
  have hmem := (E.vertexProj V).mul_fst_mem_idealGen (E.p v) (E.p v)
  rwa [E.vertexProj_fst_p hE V v, ite_eq_left hv,
    (E.isStarProjection_p v).isIdempotentElem.eq] at hmem

/-- Fullness criterion for $P_V \in M(C^*(E))$: if every vertex generator $p_w$ ($w \in E^0$) lies
in the closed two-sided ideal generated by $P_V$, then $P_V$ is a full $*$-projection. -/
theorem isFullProjection_vertexProj_of_forall_p_mem {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V : Set E.Vertex} (hfull : ∀ w : E.Vertex, E.p w ∈ (E.vertexProj V).idealGen) :
    (E.vertexProj V).IsFullProjection := by
  rw [DoubleCentralizer.isFullProjection_def]
  refine ⟨E.isStarProjection_vertexProj hE V, ?_⟩
  let I := (E.vertexProj V).idealGen
  have hadj : NonUnitalStarAlgebra.adjoin ℂ (Set.range E.p ∪ Set.range E.s) ≤
      I.toNonUnitalStarSubalgebra := by
    rw [NonUnitalStarAlgebra.adjoin_le_iff]
    rintro _ (⟨w, rfl⟩ | ⟨e, rfl⟩)
    · exact I.mem_toNonUnitalStarSubalgebra.mpr (hfull w)
    · rw [← (E.isCuntzKriegerFamily_p_s hE).p_range_mul_s hE e]
      exact I.mem_toNonUnitalStarSubalgebra.mpr
        (I.mul_mem_right (E.p (E.range e)) (E.s e) (hfull (E.range e)))
  have hI_coe : (I.toNonUnitalStarSubalgebra : Set E.CStarAlgebra) = (I : Set E.CStarAlgebra) :=
    Set.ext fun _ ↦ I.mem_toNonUnitalStarSubalgebra
  have hI_closed : IsClosed (I.toNonUnitalStarSubalgebra : Set E.CStarAlgebra) :=
    hI_coe ▸ DoubleCentralizer.isClosed_idealGen (E.vertexProj V)
  have hclos : (NonUnitalStarAlgebra.adjoin ℂ
      (Set.range E.p ∪ Set.range E.s)).topologicalClosure ≤ I.toNonUnitalStarSubalgebra :=
    fun _ hx ↦ hI_closed.closure_subset_iff.mpr hadj hx
  rw [E.topologicalClosure_adjoin_p_s] at hclos
  exact top_unique fun x _ ↦ I.mem_toNonUnitalStarSubalgebra.mp (hclos trivial)

/-- Characterization of fullness for $P_V \in M(C^*(E))$ in a row-finite directed graph: $P_V$ is a
full $*$-projection if and only if every vertex projection $p_w$ ($w \in E^0$) belongs to
`(E.vertexProj V).idealGen`. -/
theorem isFullProjection_vertexProj_iff {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {V : Set E.Vertex} :
    (E.vertexProj V).IsFullProjection ↔ ∀ w : E.Vertex, E.p w ∈ (E.vertexProj V).idealGen :=
  ⟨fun h w ↦ by rw [h.idealGen_eq_top]; exact Set.mem_univ (E.p w),
    E.isFullProjection_vertexProj_of_forall_p_mem hE⟩

private lemma not_isFullProjection_twoVertexEdgelessGraph_singleton (b : Bool) :
    ¬ (twoVertexEdgelessGraph.vertexProj
        ({(b : twoVertexEdgelessGraph.Vertex)} :
          Set twoVertexEdgelessGraph.Vertex)).IsFullProjection := by
  let vb : twoVertexEdgelessGraph.Vertex := b
  let vnot : twoVertexEdgelessGraph.Vertex := !b
  have hne_b : vb ≠ vnot := show b ≠ !b by cases b <;> decide
  have hrf := twoVertexEdgelessGraph_isRowFinite
  intro hfull
  let P : twoVertexEdgelessGraph.Vertex → ℂ := fun v ↦ if v = vnot then 1 else 0
  let S : twoVertexEdgelessGraph.Edge → ℂ := Empty.elim
  have hCK : twoVertexEdgelessGraph.IsCuntzKriegerFamily P S := by
    rw [isCuntzKriegerFamily_def]
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun e ↦ e.elim,
      fun v hv ↦ absurd (twoVertexEdgelessGraph_isSource v) hv⟩
    · dsimp only [P]
      by_cases hv : v = vnot
      · rw [ite_eq_left hv]
        exact IsStarProjection.one ℂ
      · rw [ite_eq_right hv]
        exact IsStarProjection.zero ℂ
    · dsimp only [P]
      by_cases hv : v = vnot
      · have hw : w ≠ vnot := fun h ↦ hvw (hv.trans h.symm)
        simp [hv, hw]
      · simp [hv]
  let π := twoVertexEdgelessGraph.liftCK hrf hCK
  let K : TwoSidedIdeal twoVertexEdgelessGraph.CStarAlgebra := TwoSidedIdeal.ker π
  have hK_set : (K : Set twoVertexEdgelessGraph.CStarAlgebra) = π ⁻¹' {0} :=
    Set.ext fun _ ↦ TwoSidedIdeal.mem_ker π
  have hK_closed : IsClosed (K : Set twoVertexEdgelessGraph.CStarAlgebra) :=
    hK_set ▸ isClosed_singleton.preimage (StarAlgebra.continuous_starHom π)
  have hle : (twoVertexEdgelessGraph.vertexProj {vb}).idealGen ≤ K := by
    rw [DoubleCentralizer.idealGen_def]
    refine TwoSidedIdeal.closedSpan_minimal hK_closed ?_
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker,
      twoVertexEdgelessGraph.vertexProj_singleton hrf vb]
    change π (x * (twoVertexEdgelessGraph.p vb * y)) = 0
    rw [map_mul, map_mul, twoVertexEdgelessGraph.liftCK_p]
    have hPb : P vb = 0 := ite_eq_right hne_b
    rw [hPb, zero_mul, mul_zero]
  have hmem : twoVertexEdgelessGraph.p vnot ∈ K :=
    hle ((twoVertexEdgelessGraph.isFullProjection_vertexProj_iff hrf).mp hfull vnot)
  rw [TwoSidedIdeal.mem_ker, twoVertexEdgelessGraph.liftCK_p] at hmem
  have hPnot : P vnot = 1 := ite_eq_left rfl
  exact one_ne_zero (hPnot ▸ hmem)

/-- Concrete benchmark on `twoVertexEdgelessGraph`: the singleton subsets `{true}` and `{false}`
define nonzero, distinct, complementary multiplier $*$-projections whose individual ideals are
proper (neither is full), whereas their union `Set.univ` gives the full identity projection `1`. -/
theorem twoVertexEdgelessGraph_vertexProj_witness :
    let vt : twoVertexEdgelessGraph.Vertex := true
    let vf : twoVertexEdgelessGraph.Vertex := false
    DoubleCentralizer.AreComplementaryProjections
        (twoVertexEdgelessGraph.vertexProj {vt})
        (twoVertexEdgelessGraph.vertexProj {vf}) ∧
      twoVertexEdgelessGraph.vertexProj {vt} ≠ 0 ∧
      twoVertexEdgelessGraph.vertexProj {vf} ≠ 0 ∧
      twoVertexEdgelessGraph.vertexProj {vt} ≠ twoVertexEdgelessGraph.vertexProj {vf} ∧
      ¬ (twoVertexEdgelessGraph.vertexProj {vt}).IsFullProjection ∧
      ¬ (twoVertexEdgelessGraph.vertexProj {vf}).IsFullProjection ∧
      (twoVertexEdgelessGraph.vertexProj Set.univ).IsFullProjection := by
  classical
  let vt : twoVertexEdgelessGraph.Vertex := true
  let vf : twoVertexEdgelessGraph.Vertex := false
  have htf : vt ≠ vf := show true ≠ false by decide
  have hrf := twoVertexEdgelessGraph_isRowFinite
  have hd : Disjoint ({vt} : Set twoVertexEdgelessGraph.Vertex) {vf} :=
    Set.disjoint_singleton.mpr htf
  have hu : ({vt} : Set twoVertexEdgelessGraph.Vertex) ∪ {vf} = Set.univ := by
    refine Set.eq_univ_of_forall fun (b : Bool) ↦ ?_
    cases b with
    | false => exact Or.inr (Set.mem_singleton vf)
    | true => exact Or.inl (Set.mem_singleton vt)
  refine ⟨twoVertexEdgelessGraph.areComplementaryProjections_vertexProj hrf hd hu,
    ?_, ?_, ?_, not_isFullProjection_twoVertexEdgelessGraph_singleton true,
    not_isFullProjection_twoVertexEdgelessGraph_singleton false, ?_⟩
  · intro h0
    have h1 := congrArg (fun M : 𝓜(ℂ, twoVertexEdgelessGraph.CStarAlgebra) ↦
      M.fst (twoVertexEdgelessGraph.p vt)) h0
    rw [twoVertexEdgelessGraph.vertexProj_fst_p hrf {vt} vt, ite_eq_left (Set.mem_singleton vt),
      DoubleCentralizer.zero_fst, zero_apply] at h1
    exact twoVertexEdgelessGraph.p_ne_zero hrf vt h1
  · intro h0
    have h1 := congrArg (fun M : 𝓜(ℂ, twoVertexEdgelessGraph.CStarAlgebra) ↦
      M.fst (twoVertexEdgelessGraph.p vf)) h0
    rw [twoVertexEdgelessGraph.vertexProj_fst_p hrf {vf} vf, ite_eq_left (Set.mem_singleton vf),
      DoubleCentralizer.zero_fst, zero_apply] at h1
    exact twoVertexEdgelessGraph.p_ne_zero hrf vf h1
  · intro heq
    have h1 := congrArg (fun M : 𝓜(ℂ, twoVertexEdgelessGraph.CStarAlgebra) ↦
      M.fst (twoVertexEdgelessGraph.p vt)) heq
    rw [twoVertexEdgelessGraph.vertexProj_fst_p hrf {vt} vt, ite_eq_left (Set.mem_singleton vt),
      twoVertexEdgelessGraph.vertexProj_fst_p hrf {vf} vt,
      ite_eq_right (Set.mem_singleton_iff.not.mpr htf)] at h1
    exact twoVertexEdgelessGraph.p_ne_zero hrf vt h1
  · rw [twoVertexEdgelessGraph.vertexProj_univ hrf]
    exact DoubleCentralizer.isFullProjection_one

end FullnessAndBenchmarks

end DirectedGraph

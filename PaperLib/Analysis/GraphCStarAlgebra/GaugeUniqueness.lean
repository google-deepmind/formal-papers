module

public import PaperLib.Analysis.GraphCStarAlgebra.CircleAverage
public import PaperLib.Analysis.GraphCStarAlgebra.Universal
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Raeburn's Gauge-Invariant Uniqueness Theorem and Finite Acyclic Matrix Decomposition

For a row-finite directed graph $E = (E^0, E^1, r, s)$ with universal graph $C^*$-algebra $C^*(E)$
and canonical circle gauge action $\gamma^E : \mathbb{T} \curvearrowright C^*(E)$, this module
analyzes the gauge-invariant fixed-point core $C^*(E)^{\gamma^E}$ via finite-dimensional
matrix-unit $C^*$-subalgebras indexed by prefix-free cut path families, proves Raeburn's
gauge-invariant uniqueness theorem, establishes the finite acyclic direct-sum matrix decomposition
\[
  \bigoplus_{v \in S(E)} M_{E^*_v}(\mathbb{C}) \xrightarrow{\;\sim\;} C^*(E),
\]
and constructs concrete sharpness counterexamples showing that neither gauge equivariance nor
nonvanishing on vertex projections can be omitted.

## Main declarations

- `DirectedGraph.gaugeAction_pathElem_mul_star`,
  `DirectedGraph.circleAverage_gaugeAction_pathElem_mul_star`, `DirectedGraph.balancedCoreSpan`,
  `DirectedGraph.coe_fixedSubalgebra_gaugeAction`: homogeneous degree formula, circle averaging,
  and identification of $C^*(E)^{\gamma^E}$ with $\overline{\mathcal{C}_0(E)}$.
- `DirectedGraph.cutPaths`, `DirectedGraph.eq_of_mem_cutPaths_of_isPrefix`,
  `DirectedGraph.star_pathElem_mul_pathElem_eq_zero_of_mem_cutPaths`: prefix-free level-$N$ cut
  path families $\mathcal{A}_N$ and Cuntz–Krieger orthogonality.
- `DirectedGraph.injective_of_gauge_equivariant`, `DirectedGraph.norm_map_of_gauge_equivariant`,
  `DirectedGraph.starAlgEquivOfGaugeEquivariantSurjective`: Raeburn's gauge-invariant uniqueness
  theorem, isometricity, and promotion of surjective gauge-equivariant representations.
- `DirectedGraph.sourceFinset`, `DirectedGraph.sourcePathFinset`,
  `DirectedGraph.acyclicMatrixEquiv`, `DirectedGraph.acyclicMatrixEquiv_symm_entry_smul_p`,
  `DirectedGraph.singleVertexGraphCStarEquiv`, `DirectedGraph.singleVertexGraph_cstarAlgebra_equiv`,
  `DirectedGraph.acyclicSingleSourceMatrixEquiv`, `DirectedGraph.acyclicTwoSourceMatrixEquiv`,
  `DirectedGraph.twoVertexEdgelessGraphCStarEquiv`: finite acyclic matrix decomposition and
  single-vertex, single-source, and two-source specializations.
- `DirectedGraph.exists_noninjective_non_gauge_equivariant_singleLoopGraph`,
  `DirectedGraph.exists_noninjective_gauge_equivariant_twoVertexEdgelessGraph`: sharpness
  counterexamples for both hypotheses of the gauge-invariant uniqueness theorem.

## References

* Kevin Aguyar Brix, Pete Gautam, *On strong shift equivalence for row-finite graphs and
  C*-algebras*, arXiv:2212.05481 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace DirectedGraph

universe u w

/-! ### 1. Path Element Identities and Balanced Gauge-Invariant Core -/

section BalancedCore

private lemma pathElem_eq_ckPath (E : DirectedGraph.{u}) (μ : E.Path) :
    E.pathElem μ = E.ckPath E.p E.s μ := by
  induction μ using Path.inductionOn with
  | vertex v => rw [pathElem_vertex, ckPath_vertex]
  | cons e μ' h ih => rw [pathElem_cons, ckPath_cons, ih]

private lemma pathElem_mul_p_source {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path) :
    E.pathElem μ * E.p μ.source = E.pathElem μ := by
  rw [pathElem_eq_ckPath]; exact (E.isCuntzKriegerFamily_p_s hE).ckPath_mul_p_source μ

private lemma pathElem_append {E : DirectedGraph.{u}} (hE : E.IsRowFinite) {μ ν : E.Path}
    (h : μ.source = ν.range) :
    E.pathElem (μ.append ν h) = E.pathElem μ * E.pathElem ν := by
  rw [pathElem_eq_ckPath, pathElem_eq_ckPath, pathElem_eq_ckPath]
  exact (E.isCuntzKriegerFamily_p_s hE).ckPath_append hE h

private lemma pathElem_snoc {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (μ : E.Path)
    (e : E.Edge) (h : μ.source = E.range e) :
    E.pathElem (μ.snoc e h) = E.pathElem μ * E.s e := by
  rw [Path.snoc_def, E.pathElem_append hE, E.pathElem_single]

private lemma star_pathElem_mul_pathElem_self {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (μ : E.Path) : star (E.pathElem μ) * E.pathElem μ = E.p μ.source := by
  rw [pathElem_eq_ckPath]; exact (E.isCuntzKriegerFamily_p_s hE).star_ckPath_mul_ckPath_self hE μ

private lemma star_pathElem_mul_pathElem_eq_zero_of_not_isPrefix {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {μ ν : E.Path} (h₁ : ¬ μ.IsPrefix ν) (h₂ : ¬ ν.IsPrefix μ) :
    star (E.pathElem μ) * E.pathElem ν = 0 := by
  rw [pathElem_eq_ckPath, pathElem_eq_ckPath]
  exact (E.isCuntzKriegerFamily_p_s hE).star_ckPath_mul_ckPath_eq_zero_of_not_isPrefix hE h₁ h₂

private lemma pathElem_mul_star_eq_sum_snoc {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {μ ν : E.Path} (hsrc : μ.source = ν.source) (hns : ¬ E.IsSource μ.source) :
    E.pathElem μ * star (E.pathElem ν) =
      ∑ e ∈ (E.inFinset hE μ.source).attach,
        E.pathElem (μ.snoc e.val (mem_inFinset_iff.mp e.property).symm) *
          star (E.pathElem (ν.snoc e.val (hsrc.symm.trans
              (mem_inFinset_iff.mp e.property).symm))) := by
  have hck := E.isCuntzKriegerFamily_p_s hE
  calc E.pathElem μ * star (E.pathElem ν)
      = (E.pathElem μ * E.p μ.source) * star (E.pathElem ν) := by rw [E.pathElem_mul_p_source hE μ]
    _ = E.pathElem μ * (∑ e ∈ E.inFinset hE μ.source, E.s e * star (E.s e)) *
          star (E.pathElem ν) := by rw [hck.p_eq_sum_inFinset hE hns]
    _ = ∑ e ∈ E.inFinset hE μ.source,
          (E.pathElem μ * E.s e) * star (E.pathElem ν * E.s e) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [star_mul]; noncomm_ring
    _ = _ := by
        rw [← Finset.sum_attach (E.inFinset hE μ.source)]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [E.pathElem_snoc hE, E.pathElem_snoc hE]

/-- Under the canonical gauge action $\gamma^E$, every spanning product $s_\mu s_\nu^*$ transforms
with homogeneous integer degree $|\mu| - |\nu|$:
$\gamma_z^E(s_\mu s_\nu^*) = z^{|\mu| - |\nu|} \cdot s_\mu s_\nu^*$. -/
theorem gaugeAction_pathElem_mul_star (E : DirectedGraph.{u}) (z : Circle) (μ ν : E.Path) :
    E.gaugeAction z (E.pathElem μ * star (E.pathElem ν)) =
      (z ^ ((μ.length : ℤ) - (ν.length : ℤ))) • (E.pathElem μ * star (E.pathElem ν)) := by
  rw [map_mul, map_star, E.gaugeAction_pathElem z μ, E.gaugeAction_pathElem z ν,
    ← zpow_natCast z μ.length, ← zpow_natCast z ν.length, sub_eq_add_neg, zpow_add, zpow_neg,
    Circle.smul_def, Circle.smul_def, Circle.smul_def, star_smul, Complex.star_def,
    ← Circle.coe_inv_eq_conj, smul_mul_assoc, mul_smul_comm, smul_smul, ← Circle.coe_mul]

/-- Bochner circle average of $s_\mu s_\nu^*$ under $\gamma^E$: $\Phi_{\gamma^E}(s_\mu s_\nu^*)$
equals $s_\mu s_\nu^*$ when $|\mu| = |\nu|$ and vanishes when $|\mu| \ne |\nu|$. -/
theorem circleAverage_gaugeAction_pathElem_mul_star (E : DirectedGraph.{u}) (μ ν : E.Path) :
    E.gaugeAction.circleAverage (E.pathElem μ * star (E.pathElem ν)) =
      if μ.length = ν.length then E.pathElem μ * star (E.pathElem ν) else 0 := by
  rw [TauCeti.CStarAction.circleAverage_of_zpow_smul
    (fun z ↦ E.gaugeAction_pathElem_mul_star z μ ν)]
  have hiff : ((μ.length : ℤ) - (ν.length : ℤ) = 0) ↔ μ.length = ν.length := by
    rw [sub_eq_zero, Nat.cast_inj]
  by_cases h : μ.length = ν.length <;> simp [hiff, h]

/-- The balanced algebraic core
$\mathcal{C}_0(E) = \mathrm{span}_{\mathbb{C}}\{s_\mu s_\nu^* : \mu, \nu \in E^*,\,
|\mu| = |\nu|,\, s(\mu) = s(\nu)\}$ inside $C^*(E)$. -/
noncomputable def balancedCoreSpan (E : DirectedGraph.{u}) : Submodule ℂ E.CStarAlgebra :=
  Submodule.span ℂ
    {x : E.CStarAlgebra | ∃ (μ ν : E.Path),
      μ.length = ν.length ∧ μ.source = ν.source ∧ E.pathElem μ * star (E.pathElem ν) = x}

/-- Definitional characterization of `DirectedGraph.balancedCoreSpan`. -/
theorem balancedCoreSpan_def (E : DirectedGraph.{u}) :
    E.balancedCoreSpan = Submodule.span ℂ
      {x : E.CStarAlgebra | ∃ (μ ν : E.Path),
        μ.length = ν.length ∧ μ.source = ν.source ∧
          E.pathElem μ * star (E.pathElem ν) = x} := by rfl

/-- Every equal-length source-matched spanning product $s_\mu s_\nu^*$ belongs to
`E.balancedCoreSpan`. -/
theorem pathElem_mul_star_mem_balancedCoreSpan (E : DirectedGraph.{u}) {μ ν : E.Path}
    (hlen : μ.length = ν.length) (hsrc : μ.source = ν.source) :
    E.pathElem μ * star (E.pathElem ν) ∈ E.balancedCoreSpan :=
  Submodule.subset_span ⟨μ, ν, hlen, hsrc, rfl⟩

private lemma balancedCoreSpan_le_fixedSubalgebra (E : DirectedGraph.{u}) :
    E.balancedCoreSpan ≤ E.gaugeAction.fixedSubalgebra.toSubmodule := by
  rw [balancedCoreSpan_def, Submodule.span_le]
  rintro _ ⟨μ, ν, hlen, _, rfl⟩
  change E.pathElem μ * star (E.pathElem ν) ∈ E.gaugeAction.fixedSubalgebra
  exact TauCeti.CStarAction.mem_fixedSubalgebra_iff.mpr fun z ↦ by
    rw [E.gaugeAction_pathElem_mul_star, hlen, sub_self, zpow_zero, one_smul]

private lemma circleAverage_mem_balancedCoreSpan_of_mem_coreSpan (E : DirectedGraph.{u})
    {x : E.CStarAlgebra} (hx : x ∈ E.coreSpan) :
    E.gaugeAction.circleAverage x ∈ E.balancedCoreSpan := by
  rw [coreSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨μ, ν, hsrc, rfl⟩
    rw [E.circleAverage_gaugeAction_pathElem_mul_star]
    split_ifs with hlen
    · exact E.pathElem_mul_star_mem_balancedCoreSpan hlen hsrc
    · exact E.balancedCoreSpan.zero_mem
  | zero => rw [map_zero]; exact E.balancedCoreSpan.zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact E.balancedCoreSpan.add_mem ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact E.balancedCoreSpan.smul_mem c ih

/-- For a row-finite directed graph `E`, the gauge-invariant fixed-point subalgebra
$C^*(E)^{\gamma^E}$ coincides with the norm closure of `E.balancedCoreSpan`. -/
theorem coe_fixedSubalgebra_gaugeAction (E : DirectedGraph.{u}) (hE : E.IsRowFinite) :
    (E.gaugeAction.fixedSubalgebra : Set E.CStarAlgebra) =
      closure (E.balancedCoreSpan : Set E.CStarAlgebra) := by
  apply Set.Subset.antisymm
  · intro a ha
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hdist⟩ :=
      Metric.mem_closure_iff.mp ((E.dense_coreSpan hE).closure_eq ▸ Set.mem_univ a) ε hε
    refine ⟨E.gaugeAction.circleAverage y,
      E.circleAverage_mem_balancedCoreSpan_of_mem_coreSpan hy, ?_⟩
    have ha_avg : E.gaugeAction.circleAverage a = a :=
      TauCeti.CStarAction.circleAverage_eq_self_of_mem_fixedSubalgebra ha
    calc dist a (E.gaugeAction.circleAverage y)
        = ‖E.gaugeAction.circleAverage (a - y)‖ := by rw [dist_eq_norm, map_sub, ha_avg]
      _ ≤ ‖a - y‖ := E.gaugeAction.norm_circleAverage_le (a - y)
      _ = dist a y := (dist_eq_norm a y).symm
      _ < ε := hdist
  · exact E.gaugeAction.isClosed_fixedSubalgebra.closure_subset_iff.mpr fun x hx ↦
      E.balancedCoreSpan_le_fixedSubalgebra hx

end BalancedCore

/-! ### 2. Prefix-Free Path Families and Matrix-Unit $*$-Homomorphisms -/

section MatrixUnits

/-- The level-`N` prefix-free cut family
$\mathcal{A}_N = \{\lambda \in E^* : |\lambda| = N \text{ or } (|\lambda| < N \text{ and }
s(\lambda) \text{ is a source in } E)\}$. -/
def cutPaths (E : DirectedGraph.{u}) (N : ℕ) : Set E.Path :=
  {μ : E.Path | μ.length = N ∨ (μ.length < N ∧ E.IsSource μ.source)}

/-- Definitional characterization of `DirectedGraph.cutPaths`. -/
theorem cutPaths_def (E : DirectedGraph.{u}) (N : ℕ) :
    E.cutPaths N = {μ : E.Path | μ.length = N ∨ (μ.length < N ∧ E.IsSource μ.source)} := by rfl

@[simp, grind =]
theorem mem_cutPaths_iff {E : DirectedGraph.{u}} {N : ℕ} {μ : E.Path} :
    μ ∈ E.cutPaths N ↔ μ.length = N ∨ (μ.length < N ∧ E.IsSource μ.source) := Iff.rfl

/-- No path in `E.cutPaths N` is a proper prefix of another path in `E.cutPaths N`. -/
theorem eq_of_mem_cutPaths_of_isPrefix {E : DirectedGraph.{u}} {N : ℕ} {α β : E.Path}
    (hα : α ∈ E.cutPaths N) (hβ : β ∈ E.cutPaths N) (hpre : α.IsPrefix β) : α = β := by
  rcases hα with hlenα | ⟨_, hsrcα⟩
  · have hle : β.length ≤ N := by rcases hβ with hlenβ | ⟨hltβ, _⟩ <;> omega
    exact Path.eq_of_isPrefix_of_length_eq hpre
      (Nat.le_antisymm hpre.length_le (hle.trans_eq hlenα.symm))
  · exact Path.eq_of_isPrefix_of_isSource hsrcα hpre

/-- Distinct paths in `E.cutPaths N` have orthogonal path elements: $s_\alpha^* s_\beta = 0$. -/
theorem star_pathElem_mul_pathElem_eq_zero_of_mem_cutPaths {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {N : ℕ} {α β : E.Path} (hα : α ∈ E.cutPaths N)
    (hβ : β ∈ E.cutPaths N) (hne : α ≠ β) :
    star (E.pathElem α) * E.pathElem β = 0 :=
  E.star_pathElem_mul_pathElem_eq_zero_of_not_isPrefix hE
    (fun h ↦ hne (eq_of_mem_cutPaths_of_isPrefix hα hβ h))
    (fun h ↦ hne (eq_of_mem_cutPaths_of_isPrefix hβ hα h).symm)

private noncomputable def vertexMatrixMap {E : DirectedGraph.{u}} (Q : Finset E.Path)
    (A : CStarMatrix Q Q ℂ) : E.CStarAlgebra :=
  ∑ μ : Q, ∑ ν : Q, (A μ ν) • (E.pathElem μ.val * star (E.pathElem ν.val))

private lemma vertexMatrixMap_zero {E : DirectedGraph.{u}} (Q : Finset E.Path) :
    vertexMatrixMap Q 0 = 0 := by simp [vertexMatrixMap]

private lemma vertexMatrixMap_add {E : DirectedGraph.{u}} (Q : Finset E.Path)
    (A B : CStarMatrix Q Q ℂ) :
    vertexMatrixMap Q (A + B) = vertexMatrixMap Q A + vertexMatrixMap Q B := by
  simp only [vertexMatrixMap, CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]

private lemma vertexMatrixMap_smul {E : DirectedGraph.{u}} (Q : Finset E.Path)
    (c : ℂ) (A : CStarMatrix Q Q ℂ) :
    vertexMatrixMap Q (c • A) = c • vertexMatrixMap Q A := by
  simp only [vertexMatrixMap, CStarMatrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

private lemma vertexMatrixMap_star {E : DirectedGraph.{u}} (Q : Finset E.Path)
    (A : CStarMatrix Q Q ℂ) :
    vertexMatrixMap Q (star A) = star (vertexMatrixMap Q A) := by
  simp only [vertexMatrixMap, star_sum, star_smul, star_mul, star_star, CStarMatrix.star_apply]
  exact Finset.sum_comm

private lemma star_pathElem_mul_of_prefixFree {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α)
    {v w : F} {μ : P v.val} {α : P w.val} (hne : μ.val ≠ α.val) :
    star (E.pathElem μ.val) * E.pathElem α.val = 0 :=
  E.star_pathElem_mul_pathElem_eq_zero_of_not_isPrefix hE
    (fun h ↦ hne (hpf v.property μ.property w.property α.property h)) (fun h ↦ hne
        (hpf w.property α.property v.property μ.property h).symm)

private lemma spanProd_mul_eq_zero_of_ne {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α)
    {v w : F} (μ : P v.val) {ν : P v.val} {α : P w.val} (β : P w.val) (hne : ν.val ≠ α.val) :
    (E.pathElem μ.val * star (E.pathElem ν.val)) * (E.pathElem α.val * star
        (E.pathElem β.val)) = 0 := by
  calc (E.pathElem μ.val * star (E.pathElem ν.val)) * (E.pathElem α.val * star (E.pathElem β.val))
      = E.pathElem μ.val * (star (E.pathElem ν.val) * E.pathElem α.val) *
          star (E.pathElem β.val) := by noncomm_ring
    _ = 0 := by rw [star_pathElem_mul_of_prefixFree hE hpf hne, mul_zero, zero_mul]

private lemma spanProd_mul_self {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v) {v : F} (μ ν β : P v.val) :
    (E.pathElem μ.val * star (E.pathElem ν.val)) * (E.pathElem ν.val * star (E.pathElem β.val)) =
      E.pathElem μ.val * star (E.pathElem β.val) := by
  have hνμ : ν.val.source = μ.val.source :=
      (hsrc v.val v.property ν.val ν.property).trans (hsrc v.val v.property μ.val μ.property).symm
  calc (E.pathElem μ.val * star (E.pathElem ν.val)) * (E.pathElem ν.val * star (E.pathElem β.val))
      = (E.pathElem μ.val * (star (E.pathElem ν.val) * E.pathElem ν.val)) *
          star (E.pathElem β.val) := by noncomm_ring
    _ = (E.pathElem μ.val * E.p μ.val.source) * star (E.pathElem β.val) := by
        rw [E.star_pathElem_mul_pathElem_self hE ν.val, hνμ]
    _ = E.pathElem μ.val * star (E.pathElem β.val) := by rw [E.pathElem_mul_p_source hE μ.val]

private lemma vertexMatrixMap_mul_of_ne {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path} (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α)
    {v w : F} (hvw : v ≠ w) (A : CStarMatrix (P v.val) (P v.val) ℂ)
    (B : CStarMatrix (P w.val) (P w.val) ℂ) :
    vertexMatrixMap (P v.val) A * vertexMatrixMap (P w.val) B = 0 := by
  rw [vertexMatrixMap, vertexMatrixMap, Finset.sum_mul]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hne : ν.val ≠ α.val := fun h ↦ hvw <| Subtype.ext <| by
    rw [← hsrc v.val v.property ν.val ν.property, h, hsrc w.val w.property α.val α.property]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, spanProd_mul_eq_zero_of_ne hE hpf μ β hne,
    smul_zero]

private lemma vertexMatrixMap_mul_self {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w →
      μ.IsPrefix α → μ = α)
    (v : F) (A B : CStarMatrix (P v.val) (P v.val) ℂ) :
    vertexMatrixMap (P v.val) A * vertexMatrixMap (P v.val) B =
        vertexMatrixMap (P v.val) (A * B) := by
  rw [vertexMatrixMap, vertexMatrixMap, vertexMatrixMap, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_mul]
  have hinner : ∀ ν : P v.val,
      ((A μ ν) • (E.pathElem μ.val * star (E.pathElem ν.val))) *
        (∑ α : P v.val, ∑ β : P v.val, (B α β) • (E.pathElem α.val * star (E.pathElem β.val))) =
        ∑ β : P v.val, (A μ ν * B ν β) • (E.pathElem μ.val * star (E.pathElem β.val)) := fun ν ↦ by
    rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, spanProd_mul_self hE hsrc μ ν β]
    · intro α _ hαν
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hne : ν.val ≠ α.val := fun h ↦ hαν (Subtype.ext h.symm)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, spanProd_mul_eq_zero_of_ne hE hpf μ β hne,
        smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ ν) hmem
  rw [Finset.sum_congr rfl fun ν _ ↦ hinner ν, Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [CStarMatrix.mul_apply, Finset.sum_smul]

private noncomputable def prefixFreeMatrixHom {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    (F : Finset E.Vertex) (P : E.Vertex → Finset E.Path)
    (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w →
      μ.IsPrefix α → μ = α) :
    (∀ v : F, CStarMatrix (P v.val) (P v.val) ℂ) →⋆ₙₐ[ℂ] E.CStarAlgebra where
  toFun M := ∑ v : F, vertexMatrixMap (P v.val) (M v)
  map_zero' := by simp [vertexMatrixMap_zero]
  map_add' M N := by simp [vertexMatrixMap_add, Finset.sum_add_distrib]
  map_smul' c M := by simp [vertexMatrixMap_smul, Finset.smul_sum]
  map_star' M := by simp [vertexMatrixMap_star, star_sum]
  map_mul' M N := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single v]
    · exact (vertexMatrixMap_mul_self hE hsrc hpf v (M v) (N v)).symm
    · intro w _ hvw; exact vertexMatrixMap_mul_of_ne hE hsrc hpf hvw.symm (M v) (N w)
    · intro hmem; exact absurd (Finset.mem_univ v) hmem

private lemma star_mul_spanProd_mul_reassoc {A : Type*} [NonUnitalRing A] (x y z w : A) :
    x * (y * z) * w = (x * y) * (z * w) := by noncomm_ring

private lemma star_pathElem_mul_prefixFreeMatrixHom_mul_pathElem {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w →
      μ.IsPrefix α → μ = α)
    (M : ∀ v : F, CStarMatrix (P v.val) (P v.val) ℂ) (v₀ : F) (μ₀ ν₀ : P v₀.val) :
    star (E.pathElem μ₀.val) * prefixFreeMatrixHom hE F P hsrc hpf M * E.pathElem ν₀.val =
      (M v₀ μ₀ ν₀) • E.p v₀.val := by
  change star (E.pathElem μ₀.val) * (∑ v : F, vertexMatrixMap (P v.val)
      (M v)) * E.pathElem ν₀.val = _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single v₀]
  · simp only [vertexMatrixMap, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single μ₀]
    · rw [Finset.sum_eq_single ν₀]
      · rw [mul_smul_comm, smul_mul_assoc, star_mul_spanProd_mul_reassoc,
          E.star_pathElem_mul_pathElem_self hE μ₀.val, E.star_pathElem_mul_pathElem_self hE ν₀.val,
          hsrc v₀.val v₀.property μ₀.val μ₀.property, hsrc v₀.val v₀.property ν₀.val ν₀.property,
          (E.isStarProjection_p v₀.val).isIdempotentElem.eq]
      · intro ν _ hν
        have hne : ν.val ≠ ν₀.val := fun h ↦ hν (Subtype.ext h)
        rw [mul_smul_comm, smul_mul_assoc, star_mul_spanProd_mul_reassoc,
          star_pathElem_mul_of_prefixFree hE hpf hne, mul_zero, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ ν₀) hmem
    · intro μ _ hμ
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have hne : μ₀.val ≠ μ.val := fun h ↦ hμ (Subtype.ext h.symm)
      rw [mul_smul_comm, smul_mul_assoc, star_mul_spanProd_mul_reassoc,
        star_pathElem_mul_of_prefixFree hE hpf hne, zero_mul, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ μ₀) hmem
  · intro v _ hvv₀
    simp only [vertexMatrixMap, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
    have hne : μ₀.val ≠ μ.val := fun h ↦ hvv₀ <| Subtype.ext <| by
      rw [← hsrc v.val v.property μ.val μ.property, ← h, hsrc v₀.val v₀.property μ₀.val μ₀.property]
    rw [mul_smul_comm, smul_mul_assoc, star_mul_spanProd_mul_reassoc,
      star_pathElem_mul_of_prefixFree hE hpf hne, zero_mul, smul_zero]
  · intro hmem; exact absurd (Finset.mem_univ v₀) hmem

private lemma comp_prefixFreeMatrixHom_injective {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path} (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α)
    {B : Type w} [NonUnitalCStarAlgebra B] (φ : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (hφ : ∀ v ∈ F, φ (E.p v) ≠ 0) :
    Function.Injective (φ.comp (prefixFreeMatrixHom hE F P hsrc hpf)) := by
  rw [injective_iff_map_eq_zero]; intro M hM0; funext v₀; ext μ₀ ν₀
  have hcomp : φ (star (E.pathElem μ₀.val) *
      prefixFreeMatrixHom hE F P hsrc hpf M * E.pathElem ν₀.val) = 0 := by
    rw [map_mul, map_mul]
    change φ (star (E.pathElem μ₀.val)) *
      (φ.comp (prefixFreeMatrixHom hE F P hsrc hpf) M) * φ (E.pathElem ν₀.val) = 0
    rw [hM0, mul_zero, zero_mul]
  rw [star_pathElem_mul_prefixFreeMatrixHom_mul_pathElem hE hsrc hpf M v₀ μ₀ ν₀,
    map_smul, smul_eq_zero] at hcomp
  exact hcomp.resolve_right (hφ v₀.val v₀.property)

private lemma pathElem_mul_star_mem_range_prefixFreeMatrixHom {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {F : Finset E.Vertex} {P : E.Vertex → Finset E.Path}
    (hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v)
    (hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α)
    (v₀ : F) (μ₀ ν₀ : P v₀.val) :
    E.pathElem μ₀.val * star (E.pathElem ν₀.val) ∈ (prefixFreeMatrixHom hE F P hsrc hpf).range := by
  classical
  let M : ∀ v : F, CStarMatrix (P v.val) (P v.val) ℂ :=
    Pi.single v₀ (CStarMatrix.ofMatrix (Matrix.single μ₀ ν₀ 1))
  refine ⟨M, ?_⟩
  change ∑ v : F, vertexMatrixMap (P v.val) (M v) = _
  rw [Finset.sum_eq_single v₀]
  · simp only [M, Pi.single_eq_same, vertexMatrixMap, CStarMatrix.ofMatrix_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single μ₀]
    · rw [Finset.sum_eq_single ν₀]
      · simp
      · intro ν _ hν; simp [hν.symm]
      · intro hmem; exact absurd (Finset.mem_univ ν₀) hmem
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ.symm]
    · intro hmem; exact absurd (Finset.mem_univ μ₀) hmem
  · intro v _ hv; simp [M, Pi.single_eq_of_ne hv, vertexMatrixMap_zero]
  · intro hmem; exact absurd (Finset.mem_univ v₀) hmem

end MatrixUnits

/-! ### 3. Raeburn's Gauge-Invariant Uniqueness Theorem -/

section GaugeUniqueness

private noncomputable def cutSpan (E : DirectedGraph.{u}) (S : Finset E.Path) :
    Submodule ℂ E.CStarAlgebra :=
  Submodule.span ℂ
    {x | ∃ α ∈ S, ∃ β ∈ S, α.source = β.source ∧ E.pathElem α * star (E.pathElem β) = x}

private lemma cutSpan_mono {E : DirectedGraph.{u}} {S T : Finset E.Path} (hST : S ⊆ T) :
    cutSpan E S ≤ cutSpan E T :=
  Submodule.span_mono fun _ ⟨α, hα, β, hβ, hsrc, hx⟩ ↦ ⟨α, hST hα, β, hST hβ, hsrc, hx⟩

private lemma exists_cutSpan_of_length_eq {E : DirectedGraph.{u}} (hE : E.IsRowFinite) (N : ℕ) :
    ∀ (k : ℕ) {μ ν : E.Path}, μ.length = ν.length → μ.length ≤ N → N ≤ μ.length + k →
      μ.source = ν.source → ∃ S : Finset E.Path,
        (↑S : Set E.Path) ⊆ E.cutPaths N ∧ E.pathElem μ * star (E.pathElem ν) ∈ cutSpan E S := by
  classical
  intro k; induction k with
  | zero =>
    intro μ ν hlen hle hge hsrc
    refine ⟨{μ, ν}, fun γ hγ ↦ ?_, Submodule.subset_span ⟨μ, by simp, ν, by simp, hsrc, rfl⟩⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> exact Or.inl (by omega)
  | succ k ih =>
    intro μ ν hlen hle hge hsrc
    by_cases hterm : μ.length = N ∨ (μ.length < N ∧ E.IsSource μ.source)
    · have hν_cut : ν ∈ E.cutPaths N := hterm.elim (fun hN ↦ Or.inl (hlen.symm.trans hN))
        fun ⟨hlt, hsrcμ⟩ ↦ Or.inr ⟨hlen ▸ hlt, hsrc ▸ hsrcμ⟩
      refine ⟨{μ, ν}, fun γ hγ ↦ ?_, Submodule.subset_span ⟨μ, by simp, ν, by simp, hsrc, rfl⟩⟩
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl; exacts [hterm, hν_cut]
    · have hlt : μ.length < N := Nat.lt_of_le_of_ne hle fun hN ↦ hterm (Or.inl hN)
      have hns : ¬ E.IsSource μ.source := fun hs ↦ hterm (Or.inr ⟨hlt, hs⟩)
      have hstep : ∀ e : {x : E.Edge // x ∈ E.inFinset hE μ.source},
          ∃ S : Finset E.Path, (↑S : Set E.Path) ⊆ E.cutPaths N ∧
            E.pathElem (μ.snoc e.val (mem_inFinset_iff.mp e.property).symm) *
              star (E.pathElem (ν.snoc e.val (hsrc.symm.trans
                  (mem_inFinset_iff.mp e.property).symm))) ∈
              cutSpan E S := fun e ↦
        ih (by simp [hlen]) (by rw [Path.length_snoc]; omega)
          (by rw [Path.length_snoc]; omega) (by simp)
      let S_of (e : {x : E.Edge // x ∈ E.inFinset hE μ.source}) : Finset E.Path := (hstep e).choose
      let S_all : Finset E.Path := (E.inFinset hE μ.source).attach.biUnion S_of
      refine ⟨S_all, fun γ hγ ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_biUnion] at hγ
        obtain ⟨e, _, heγ⟩ := hγ; exact (hstep e).choose_spec.1 heγ
      · rw [E.pathElem_mul_star_eq_sum_snoc hE hsrc hns]
        exact (cutSpan E S_all).sum_mem fun e he ↦
          cutSpan_mono (Finset.subset_biUnion_of_mem S_of he) (hstep e).choose_spec.2

private lemma exists_cutSpan_of_mem_balancedCoreSpan {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {x : E.CStarAlgebra} (hx : x ∈ E.balancedCoreSpan) :
    ∃ (N : ℕ) (S : Finset E.Path), (↑S : Set E.Path) ⊆ E.cutPaths N ∧ x ∈ cutSpan E S := by
  classical
  let bddGens (N : ℕ) : Set E.CStarAlgebra :=
    {y | ∃ μ ν : E.Path, μ.length = ν.length ∧ μ.length ≤ N ∧ μ.source = ν.source ∧
      E.pathElem μ * star (E.pathElem ν) = y}
  have hbdd : ∃ N : ℕ, x ∈ Submodule.span ℂ (bddGens N) := by
    rw [balancedCoreSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨μ, ν, hlen, hsrc, rfl⟩
      exact ⟨μ.length, Submodule.subset_span ⟨μ, ν, hlen, le_rfl, hsrc, rfl⟩⟩
    | zero => exact ⟨0, (Submodule.span ℂ (bddGens 0)).zero_mem⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨N₁, h₁⟩ := ih₁; obtain ⟨N₂, h₂⟩ := ih₂
      refine ⟨max N₁ N₂, (Submodule.span ℂ (bddGens (max N₁ N₂))).add_mem ?_ ?_⟩
      · refine Submodule.span_mono ?_ h₁
        rintro _ ⟨μ, ν, hl, hle, hs, hy⟩; exact ⟨μ, ν, hl, hle.trans (le_max_left _ _), hs, hy⟩
      · refine Submodule.span_mono ?_ h₂
        rintro _ ⟨μ, ν, hl, hle, hs, hy⟩; exact ⟨μ, ν, hl, hle.trans (le_max_right _ _), hs, hy⟩
    | smul c _ _ ih => obtain ⟨N, hN⟩ := ih; exact ⟨N, (Submodule.span ℂ (bddGens N)).smul_mem c hN⟩
  obtain ⟨N, hxN⟩ := hbdd; clear hx; refine ⟨N, ?_⟩
  induction hxN using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨μ, ν, hlen, hle, hsrc, rfl⟩
    exact exists_cutSpan_of_length_eq hE N N hlen hle (by omega) hsrc
  | zero => refine ⟨∅, ?_, (cutSpan E ∅).zero_mem⟩; rw [Finset.coe_empty]; exact Set.empty_subset _
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, hx₁⟩ := ih₁; obtain ⟨S₂, hS₂, hx₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, ?_, (cutSpan E (S₁ ∪ S₂)).add_mem
      (cutSpan_mono Finset.subset_union_left hx₁) (cutSpan_mono Finset.subset_union_right hx₂)⟩
    rw [Finset.coe_union]; exact Set.union_subset hS₁ hS₂
  | smul c _ _ ih => obtain ⟨S, hS, hxS⟩ := ih; exact ⟨S, hS, (cutSpan E S).smul_mem c hxS⟩

private lemma norm_map_eq_on_balancedCoreSpan {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] (π : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (h_p : ∀ v : E.Vertex, π (E.p v) ≠ 0) {x : E.CStarAlgebra} (hx : x ∈ E.balancedCoreSpan) :
    ‖π x‖ = ‖x‖ := by
  classical
  obtain ⟨N, S, hS_cut, hxS⟩ := exists_cutSpan_of_mem_balancedCoreSpan hE hx
  let F : Finset E.Vertex := S.image Path.source
  let P (v : E.Vertex) : Finset E.Path := S.filter (fun μ ↦ μ.source = v)
  have hsrc : ∀ v ∈ F, ∀ μ ∈ P v, μ.source = v := fun _ _ _ hμ ↦ (Finset.mem_filter.mp hμ).2
  have hpf : ∀ ⦃v⦄, v ∈ F → ∀ ⦃μ⦄, μ ∈ P v → ∀ ⦃w⦄, w ∈ F → ∀ ⦃α⦄, α ∈ P w → μ.IsPrefix α → μ = α :=
    fun _ _ _ hμ _ _ _ hα hpre ↦ eq_of_mem_cutPaths_of_isPrefix
      (hS_cut (Finset.mem_filter.mp hμ).1) (hS_cut (Finset.mem_filter.mp hα).1) hpre
  let Ψ := prefixFreeMatrixHom hE F P hsrc hpf
  have hle : cutSpan E S ≤ Ψ.range.toSubmodule := by
    rw [cutSpan, Submodule.span_le]; rintro _ ⟨α, hα, β, hβ, hαβ, rfl⟩
    exact pathElem_mul_star_mem_range_prefixFreeMatrixHom hE hsrc hpf
      ⟨α.source, Finset.mem_image_of_mem Path.source hα⟩
      ⟨α, Finset.mem_filter.mpr ⟨hα, rfl⟩⟩ ⟨β, Finset.mem_filter.mpr ⟨hβ, hαβ.symm⟩⟩
  obtain ⟨M, rfl⟩ := hle hxS
  have hΨ_inj : Function.Injective Ψ := by
    simpa using comp_prefixFreeMatrixHom_injective hE hsrc hpf
      (NonUnitalStarAlgHom.id ℂ E.CStarAlgebra) (fun v _ ↦ E.p_ne_zero hE v)
  have hπΨ_inj : Function.Injective (π.comp Ψ) :=
    comp_prefixFreeMatrixHom_injective hE hsrc hpf π (fun v _ ↦ h_p v)
  calc ‖π (Ψ M)‖ = ‖(π.comp Ψ) M‖ := rfl
    _ = ‖M‖ := NonUnitalStarAlgHom.norm_map (π.comp Ψ) hπΨ_inj M
    _ = ‖Ψ M‖ := (NonUnitalStarAlgHom.norm_map Ψ hΨ_inj M).symm

/-- **Raeburn's Gauge-Invariant Uniqueness Theorem**: for a row-finite directed graph `E`, any
nonunital $*$-homomorphism $\pi : C^*(E) \to B$ into a $C^*$-algebra $B$ that intertwines the
canonical gauge action $\gamma^E$ with a continuous circle action $\beta : \mathbb{T}
\curvearrowright B$ and satisfies $\pi(p_v) \ne 0$ for every vertex $v \in E^0$ is injective. -/
theorem injective_of_gauge_equivariant {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] (β : TauCeti.CStarAction Circle B)
    (π : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (h_equiv : TauCeti.CStarAction.IsEquivariant E.gaugeAction β π)
    (h_p : ∀ v : E.Vertex, π (E.p v) ≠ 0) :
    Function.Injective π := by
  have hnorm_fixed : ∀ x ∈ E.gaugeAction.fixedSubalgebra, ‖π x‖ = ‖x‖ := by
    have hclosed : IsClosed {x : E.CStarAlgebra | ‖π x‖ = ‖x‖} :=
      isClosed_eq (map_continuous π).norm continuous_norm
    intro x hx
    have hx_cl : x ∈ closure (E.balancedCoreSpan : Set E.CStarAlgebra) := by
      rwa [← E.coe_fixedSubalgebra_gaugeAction hE]
    exact hclosed.closure_subset_iff.mpr
      (fun y hy ↦ norm_map_eq_on_balancedCoreSpan hE π h_p hy) hx_cl
  rw [injective_iff_map_eq_zero]
  intro y hy0
  have havg_mem : E.gaugeAction.circleAverage (star y * y) ∈ E.gaugeAction.fixedSubalgebra :=
    E.gaugeAction.circleAverage_mem_fixedSubalgebra (star y * y)
  have hπ_avg : π (E.gaugeAction.circleAverage (star y * y)) = 0 := by
    rw [TauCeti.CStarAction.map_circleAverage_of_isEquivariant h_equiv,
      map_mul, hy0, mul_zero, map_zero]
  have havg0 : E.gaugeAction.circleAverage (star y * y) = 0 := by
    rw [← norm_eq_zero, ← hnorm_fixed _ havg_mem, hπ_avg, norm_zero]
  exact (E.gaugeAction.circleAverage_star_mul_self_eq_zero_iff y).mp havg0

/-- Any gauge-equivariant $*$-homomorphism $\pi : C^*(E) \to B$ on a row-finite graph `E` with
$\pi(p_v) \ne 0$ for every vertex $v \in E^0$ is isometric. -/
theorem norm_map_of_gauge_equivariant {E : DirectedGraph.{u}} (hE : E.IsRowFinite)
    {B : Type w} [NonUnitalCStarAlgebra B] (β : TauCeti.CStarAction Circle B)
    (π : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (h_equiv : TauCeti.CStarAction.IsEquivariant E.gaugeAction β π)
    (h_p : ∀ v : E.Vertex, π (E.p v) ≠ 0) (x : E.CStarAlgebra) :
    ‖π x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map π (injective_of_gauge_equivariant hE β π h_equiv h_p) x

/-- A surjective gauge-equivariant $*$-homomorphism $\pi : C^*(E) \to B$ on a row-finite graph `E`
with $\pi(p_v) \ne 0$ for all $v \in E^0$ promotes to a $*$-isomorphism
`E.CStarAlgebra ≃⋆ₐ[ℂ] B`. -/
noncomputable def starAlgEquivOfGaugeEquivariantSurjective {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {B : Type w} [NonUnitalCStarAlgebra B]
    (β : TauCeti.CStarAction Circle B) (π : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (h_equiv : TauCeti.CStarAction.IsEquivariant E.gaugeAction β π)
    (h_p : ∀ v : E.Vertex, π (E.p v) ≠ 0) (h_surj : Function.Surjective π) :
    E.CStarAlgebra ≃⋆ₐ[ℂ] B :=
  StarAlgEquiv.ofBijective π ⟨injective_of_gauge_equivariant hE β π h_equiv h_p, h_surj⟩

@[simp, grind =]
theorem starAlgEquivOfGaugeEquivariantSurjective_apply {E : DirectedGraph.{u}}
    (hE : E.IsRowFinite) {B : Type w} [NonUnitalCStarAlgebra B]
    (β : TauCeti.CStarAction Circle B) (π : E.CStarAlgebra →⋆ₙₐ[ℂ] B)
    (h_equiv : TauCeti.CStarAction.IsEquivariant E.gaugeAction β π)
    (h_p : ∀ v : E.Vertex, π (E.p v) ≠ 0) (h_surj : Function.Surjective π)
    (x : E.CStarAlgebra) :
    starAlgEquivOfGaugeEquivariantSurjective hE β π h_equiv h_p h_surj x = π x := by rfl

end GaugeUniqueness

/-! ### 4. Finite Acyclic Matrix Decomposition -/

section FiniteAcyclic

/-- The `Finset` of source vertices $S(E) = \{v \in E^0 : r^{-1}(\{v\}) = \varnothing\}$ of a
directed graph with finitely many vertices. -/
noncomputable def sourceFinset (E : DirectedGraph.{u}) [Finite E.Vertex] : Finset E.Vertex :=
  (Set.toFinite {v : E.Vertex | E.IsSource v}).toFinset

/-- Definitional characterization of `DirectedGraph.sourceFinset`. -/
theorem sourceFinset_def (E : DirectedGraph.{u}) [Finite E.Vertex] :
    E.sourceFinset = (Set.toFinite {v : E.Vertex | E.IsSource v}).toFinset := by rfl

@[simp, grind =]
theorem mem_sourceFinset_iff {E : DirectedGraph.{u}} [Finite E.Vertex] {v : E.Vertex} :
    v ∈ E.sourceFinset ↔ E.IsSource v := by
  rw [sourceFinset_def, Set.Finite.mem_toFinset]; rfl

/-- The `Finset` of finite paths $E^*_v = \{\mu \in E^* : s(\mu) = v\}$ ending at vertex `v` in a
finite directed graph whose paths have bounded length. -/
noncomputable def sourcePathFinset {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) (v : E.Vertex) : Finset E.Path :=
  have : Finite E.Path := Path.finite_path_of_length_le hN.choose hN.choose_spec
  (Set.toFinite {μ : E.Path | μ.source = v}).toFinset

/-- Definitional characterization of `DirectedGraph.sourcePathFinset`. -/
theorem sourcePathFinset_def {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) (v : E.Vertex) :
    E.sourcePathFinset hN v =
      (have : Finite E.Path := Path.finite_path_of_length_le hN.choose hN.choose_spec
       (Set.toFinite {μ : E.Path | μ.source = v}).toFinset) := by rfl

@[simp, grind =]
theorem mem_sourcePathFinset_iff {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    {hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N} {v : E.Vertex} {μ : E.Path} :
    μ ∈ E.sourcePathFinset hN v ↔ μ.source = v := by
  rw [sourcePathFinset_def, Set.Finite.mem_toFinset]; rfl

/-- For every vertex `v`, `E.sourcePathFinset hN v` is nonempty (witnessed by `Path.vertex v`). -/
theorem sourcePathFinset_nonempty {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) (v : E.Vertex) :
    (E.sourcePathFinset hN v).Nonempty := ⟨Path.vertex v, by simp⟩

/-- Typeclass nonemptiness of the subtype `E.sourcePathFinset hN v`. -/
instance instNonemptySourcePathFinset {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) (v : E.Vertex) :
    Nonempty (E.sourcePathFinset hN v) := (E.sourcePathFinset_nonempty hN v).to_subtype

private noncomputable def acyclicMatrixHom {E : DirectedGraph.{u}} [Finite E.Vertex]
    [Finite E.Edge] (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) :
    (∀ v : E.sourceFinset,
      CStarMatrix (E.sourcePathFinset hN v.val) (E.sourcePathFinset hN v.val) ℂ) →⋆ₙₐ[ℂ]
      E.CStarAlgebra :=
  prefixFreeMatrixHom isRowFinite_of_finite E.sourceFinset (E.sourcePathFinset hN)
    (fun _ _ _ hμ ↦ mem_sourcePathFinset_iff.mp hμ)
    (fun _ hv _ hμ _ _ _ _ hpre ↦
      Path.eq_of_isPrefix_of_isSource
        ((mem_sourcePathFinset_iff.mp hμ).symm ▸ mem_sourceFinset_iff.mp hv) hpre)

private lemma pathElem_mul_star_mem_range_acyclicMatrixHom {E : DirectedGraph.{u}}
    [Finite E.Vertex] [Finite E.Edge] (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) :
    ∀ (k : ℕ) {μ ν : E.Path}, hN.choose ≤ μ.length + k → μ.source = ν.source →
      E.pathElem μ * star (E.pathElem ν) ∈ (acyclicMatrixHom hN).range := by
  intro k
  induction k with
  | zero =>
    intro μ ν hge hsrc
    have hsrc_v : E.IsSource μ.source := by
      rw [isSource_iff]; intro e he
      have hlen_snoc := hN.choose_spec (μ.snoc e he.symm)
      rw [Path.length_snoc] at hlen_snoc; omega
    exact pathElem_mul_star_mem_range_prefixFreeMatrixHom isRowFinite_of_finite _ _
      ⟨μ.source, mem_sourceFinset_iff.mpr hsrc_v⟩
      ⟨μ, mem_sourcePathFinset_iff.mpr rfl⟩ ⟨ν, mem_sourcePathFinset_iff.mpr hsrc.symm⟩
  | succ k ih =>
    intro μ ν hge hsrc
    by_cases hsrc_v : E.IsSource μ.source
    · exact pathElem_mul_star_mem_range_prefixFreeMatrixHom isRowFinite_of_finite _ _
        ⟨μ.source, mem_sourceFinset_iff.mpr hsrc_v⟩
        ⟨μ, mem_sourcePathFinset_iff.mpr rfl⟩ ⟨ν, mem_sourcePathFinset_iff.mpr hsrc.symm⟩
    · rw [E.pathElem_mul_star_eq_sum_snoc isRowFinite_of_finite hsrc hsrc_v]
      exact (acyclicMatrixHom hN).range.toSubmodule.sum_mem fun e _ ↦
        ih (by rw [Path.length_snoc]; omega) (by simp)

/-- Finite acyclic matrix decomposition: for any finite directed graph `E` whose paths have bounded
length, the matrix-unit map
$\Psi_E : \bigoplus_{v \in S(E)} M_{E^*_v}(\mathbb{C}) \to C^*(E)$ is a $*$-isomorphism of
$C^*$-algebras. -/
noncomputable def acyclicMatrixEquiv {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) :
    (∀ v : E.sourceFinset,
      CStarMatrix (E.sourcePathFinset hN v.val) (E.sourcePathFinset hN v.val) ℂ) ≃⋆ₐ[ℂ]
      E.CStarAlgebra :=
  StarAlgEquiv.ofBijective (acyclicMatrixHom hN) <| by
    refine ⟨?_, ?_⟩
    · simpa [acyclicMatrixHom] using
        comp_prefixFreeMatrixHom_injective isRowFinite_of_finite _ _
          (NonUnitalStarAlgHom.id ℂ E.CStarAlgebra)
          (fun v _ ↦ E.p_ne_zero isRowFinite_of_finite v)
    · refine NonUnitalStarAlgHom.surjective_of_denseRange
        ((E.dense_coreSpan isRowFinite_of_finite).mono ?_)
      have hle : E.coreSpan ≤ (acyclicMatrixHom hN).range.toSubmodule := by
        rw [coreSpan_def, Submodule.span_le]
        rintro _ ⟨μ, ν, hsrc, rfl⟩
        exact pathElem_mul_star_mem_range_acyclicMatrixHom hN hN.choose (by omega) hsrc
      exact fun x hx ↦ hle hx

@[simp, grind =]
theorem acyclicMatrixEquiv_apply {E : DirectedGraph.{u}} [Finite E.Vertex] [Finite E.Edge]
    (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N)
    (M : ∀ v : E.sourceFinset,
      CStarMatrix (E.sourcePathFinset hN v.val) (E.sourcePathFinset hN v.val) ℂ) :
    E.acyclicMatrixEquiv hN M =
      ∑ v : E.sourceFinset, ∑ μ : E.sourcePathFinset hN v.val,
        ∑ ν : E.sourcePathFinset hN v.val,
          (M v μ ν) • (E.pathElem μ.val * star (E.pathElem ν.val)) := by rfl

/-- Entry extraction for the inverse of `acyclicMatrixEquiv`: for any `x : E.CStarAlgebra`,
`v : E.sourceFinset`, and `μ, ν : E.sourcePathFinset hN v.1`,
`((E.acyclicMatrixEquiv hN).symm x v μ ν) • E.p v.1 = star (E.pathElem μ.1) * x * E.pathElem ν.1`.
-/
theorem acyclicMatrixEquiv_symm_entry_smul_p {E : DirectedGraph.{u}} [Finite E.Vertex]
    [Finite E.Edge] (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) (x : E.CStarAlgebra)
    (v : E.sourceFinset) (μ ν : E.sourcePathFinset hN v.val) :
    ((E.acyclicMatrixEquiv hN).symm x v μ ν) • E.p v.val =
      star (E.pathElem μ.val) * x * E.pathElem ν.val := by
  let M := (E.acyclicMatrixEquiv hN).symm x
  have hM : acyclicMatrixHom hN M = x := (E.acyclicMatrixEquiv hN).apply_symm_apply x
  nth_rw 2 [← hM]
  exact (star_pathElem_mul_prefixFreeMatrixHom_mul_pathElem isRowFinite_of_finite _ _ M v μ ν).symm

private noncomputable def piUniqueStarAlgEquiv {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, Star (A i)] [∀ i, Module ℂ (A i)]
    (i₀ : ι) (hi₀ : ∀ i : ι, i = i₀) : (∀ i : ι, A i) ≃⋆ₐ[ℂ] A i₀ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun f ↦ f i₀, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
       map_star' := fun _ ↦ rfl } : (∀ i : ι, A i) →⋆ₙₐ[ℂ] A i₀)
    ⟨fun _ _ hfg ↦ funext fun i ↦ by cases hi₀ i; exact hfg, fun x ↦ ⟨fun i ↦ hi₀ i ▸ x, rfl⟩⟩

private noncomputable def piPairStarAlgEquiv {ι : Type*} (A : ι → Type*)
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, Star (A i)] [∀ i, Module ℂ (A i)]
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hall : ∀ i : ι, i = i₁ ∨ i = i₂) :
    (∀ i : ι, A i) ≃⋆ₐ[ℂ] A i₁ × A i₂ :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun f ↦ (f i₁, f i₂), map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
       map_star' := fun _ ↦ rfl } : (∀ i : ι, A i) →⋆ₙₐ[ℂ] A i₁ × A i₂)
    ⟨fun _ _ hfg ↦ funext fun i ↦ (hall i).elim
       (fun h ↦ h ▸ congrArg Prod.fst hfg) (fun h ↦ h ▸ congrArg Prod.snd hfg),
     fun ⟨x₁, x₂⟩ ↦ by
       classical
       exact ⟨fun i ↦ if h : i = i₁ then h ▸ x₁ else ((hall i).resolve_left h) ▸ x₂,
         Prod.ext (dite_eq_left rfl) (dite_eq_right hne.symm)⟩⟩

private noncomputable def prodCongrStarAlgEquiv {A₁ A₂ B₁ B₂ : Type*}
    [NonUnitalNonAssocSemiring A₁] [Star A₁] [Module ℂ A₁]
    [NonUnitalNonAssocSemiring A₂] [Star A₂] [Module ℂ A₂]
    [NonUnitalNonAssocSemiring B₁] [Star B₁] [Module ℂ B₁]
    [NonUnitalNonAssocSemiring B₂] [Star B₂] [Module ℂ B₂]
    (e₁ : A₁ ≃⋆ₐ[ℂ] B₁) (e₂ : A₂ ≃⋆ₐ[ℂ] B₂) : (A₁ × A₂) ≃⋆ₐ[ℂ] B₁ × B₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p q := Prod.ext (map_add e₁ p.1 q.1) (map_add e₂ p.2 q.2)
  map_mul' p q := Prod.ext (map_mul e₁ p.1 q.1) (map_mul e₂ p.2 q.2)
  map_smul' c p := Prod.ext (map_smul e₁ c p.1) (map_smul e₂ c p.2)
  map_star' p := Prod.ext (map_star e₁ p.1) (map_star e₂ p.2)

/-- Single-source finite acyclic matrix decomposition: if `E` is a finite directed graph with
bounded path lengths, unique source vertex `v₀`, and `{μ : E.Path // μ.source = v₀} ≃ Fin n`, then
$C^*(E) \cong M_n(\mathbb{C})$. -/
noncomputable def acyclicSingleSourceMatrixEquiv {E : DirectedGraph.{u}}
    [Finite E.Vertex] [Finite E.Edge] (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N) {v₀ : E.Vertex}
    (hsrc : {v : E.Vertex | E.IsSource v} = {v₀}) {n : ℕ}
    (e : {μ : E.Path // μ.source = v₀} ≃ Fin n) :
    E.CStarAlgebra ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ := by
  have hv₀ : v₀ ∈ E.sourceFinset := mem_sourceFinset_iff.mpr (by
    change v₀ ∈ {v : E.Vertex | E.IsSource v}; rw [hsrc, Set.mem_singleton_iff])
  let u₀ : E.sourceFinset := ⟨v₀, hv₀⟩
  have hu₀ : ∀ u : E.sourceFinset, u = u₀ := fun u ↦ Subtype.ext <| by
    have hu : u.val ∈ {v : E.Vertex | E.IsSource v} := mem_sourceFinset_iff.mp u.property
    rwa [hsrc, Set.mem_singleton_iff] at hu
  exact (E.acyclicMatrixEquiv hN).symm.trans ((piUniqueStarAlgEquiv
    (fun u : E.sourceFinset ↦ CStarMatrix (E.sourcePathFinset hN u.val)
      (E.sourcePathFinset hN u.val) ℂ) u₀ hu₀).trans
    (CStarMatrix.reindexₐ ℂ ℂ ((Equiv.subtypeEquivRight fun μ ↦ mem_sourcePathFinset_iff).trans e)))

/-- Two-source finite acyclic matrix decomposition: if `E` is a finite directed graph with bounded
path lengths, exactly two distinct sources `v₁ ≠ v₂`, `{μ : E.Path // μ.source = v₁} ≃ Fin n₁`,
and `{μ : E.Path // μ.source = v₂} ≃ Fin n₂`, then
$C^*(E) \cong M_{n_1}(\mathbb{C}) \times M_{n_2}(\mathbb{C})$. -/
noncomputable def acyclicTwoSourceMatrixEquiv {E : DirectedGraph.{u}}
    [Finite E.Vertex] [Finite E.Edge] (hN : ∃ N : ℕ, ∀ μ : E.Path, μ.length ≤ N)
    {v₁ v₂ : E.Vertex} (hne : v₁ ≠ v₂) (hsrc : {v : E.Vertex | E.IsSource v} = {v₁, v₂})
    {n₁ n₂ : ℕ} (e₁ : {μ : E.Path // μ.source = v₁} ≃ Fin n₁)
    (e₂ : {μ : E.Path // μ.source = v₂} ≃ Fin n₂) :
    E.CStarAlgebra ≃⋆ₐ[ℂ] CStarMatrix (Fin n₁) (Fin n₁) ℂ × CStarMatrix (Fin n₂) (Fin n₂) ℂ := by
  have hv₁ : v₁ ∈ E.sourceFinset := mem_sourceFinset_iff.mpr (by
    change v₁ ∈ {v : E.Vertex | E.IsSource v}; rw [hsrc]; exact Set.mem_insert v₁ {v₂})
  have hv₂ : v₂ ∈ E.sourceFinset := mem_sourceFinset_iff.mpr (by
    change v₂ ∈ {v : E.Vertex | E.IsSource v}; rw [hsrc]
    exact Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂))
  let u₁ : E.sourceFinset := ⟨v₁, hv₁⟩
  let u₂ : E.sourceFinset := ⟨v₂, hv₂⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg Subtype.val h)
  have hu_all : ∀ u : E.sourceFinset, u = u₁ ∨ u = u₂ := fun u ↦ by
    have hu : u.val ∈ {v : E.Vertex | E.IsSource v} := mem_sourceFinset_iff.mp u.property
    rw [hsrc, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    exact hu.imp Subtype.ext Subtype.ext
  exact (E.acyclicMatrixEquiv hN).symm.trans ((piPairStarAlgEquiv
    (fun u : E.sourceFinset ↦ CStarMatrix (E.sourcePathFinset hN u.val)
      (E.sourcePathFinset hN u.val) ℂ) hu_ne hu_all).trans (prodCongrStarAlgEquiv
    (CStarMatrix.reindexₐ ℂ ℂ ((Equiv.subtypeEquivRight fun _ ↦ mem_sourcePathFinset_iff).trans e₁))
    (CStarMatrix.reindexₐ ℂ ℂ
      ((Equiv.subtypeEquivRight fun _ ↦ mem_sourcePathFinset_iff).trans e₂))))

/-- Canonical $*$-isomorphism $C^*(\{\bullet\}, \varnothing) \simeq \mathbb{C}$ for the
single-vertex edgeless graph `singleVertexGraph`. -/
noncomputable def singleVertexGraphCStarEquiv : singleVertexGraph.CStarAlgebra ≃⋆ₐ[ℂ] ℂ :=
  (singleVertexGraph.acyclicSingleSourceMatrixEquiv
    ⟨0, fun μ ↦ (singleVertexGraph_path_length μ).le⟩
    (Set.ext fun v ↦ ⟨fun _ ↦ Subsingleton.elim v (), fun _ ↦ singleVertexGraph_isSource v⟩)
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨Path.vertex (), rfl⟩,
      left_inv := fun ⟨μ, _⟩ ↦ Subtype.ext <| by
        obtain ⟨v, rfl⟩ := Path.exists_eq_vertex_of_length_eq_zero (singleVertexGraph_path_length μ)
        exact congrArg Path.vertex (Subsingleton.elim v ()),
      right_inv := fun i ↦ Subsingleton.elim _ i }).trans
    (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm

@[simp, grind =]
theorem singleVertexGraphCStarEquiv_p (v : singleVertexGraph.Vertex) :
    singleVertexGraphCStarEquiv (singleVertexGraph.p v) = 1 := by
  let z : ℂ := singleVertexGraphCStarEquiv (singleVertexGraph.p v)
  have hz_ne : z ≠ 0 := fun h0 ↦
    singleVertexGraph.p_ne_zero singleVertexGraph_isRowFinite v
      (singleVertexGraphCStarEquiv.injective (h0.trans (map_zero _).symm))
  have hz_idem : z * z = z := by
    dsimp [z]; rw [← map_mul, (singleVertexGraph.isStarProjection_p v).isIdempotentElem.eq]
  exact mul_left_cancel₀ hz_ne (hz_idem.trans (mul_one z).symm)

@[simp, grind =]
theorem singleVertexGraphCStarEquiv_symm_one :
    singleVertexGraphCStarEquiv.symm 1 = singleVertexGraph.p () :=
  singleVertexGraphCStarEquiv.symm_apply_eq.mpr (singleVertexGraphCStarEquiv_p ()).symm

/-- The universal graph $C^*$-algebra of `singleVertexGraph` is $*$-isomorphic to $\mathbb{C}$. -/
theorem singleVertexGraph_cstarAlgebra_equiv :
    Nonempty (singleVertexGraph.CStarAlgebra ≃⋆ₐ[ℂ] ℂ) := ⟨singleVertexGraphCStarEquiv⟩

/-- Canonical $*$-isomorphism $C^*(\{v_1, v_2\}, \varnothing) \simeq \mathbb{C} \times \mathbb{C}$
for the two-vertex edgeless graph `twoVertexEdgelessGraph`. -/
noncomputable def twoVertexEdgelessGraphCStarEquiv :
    twoVertexEdgelessGraph.CStarAlgebra ≃⋆ₐ[ℂ] ℂ × ℂ := by
  let v₁ : twoVertexEdgelessGraph.Vertex := false
  let v₂ : twoVertexEdgelessGraph.Vertex := true
  have hsrc : {v : twoVertexEdgelessGraph.Vertex | twoVertexEdgelessGraph.IsSource v} = {v₁, v₂} :=
    Set.ext fun v ↦ ⟨fun _ ↦ by cases v with
       | false => exact Set.mem_insert v₁ {v₂}
       | true => exact Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂),
     fun _ ↦ twoVertexEdgelessGraph_isSource v⟩
  have hpath (b : twoVertexEdgelessGraph.Vertex) :
      {μ : twoVertexEdgelessGraph.Path // μ.source = b} ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨Path.vertex b, rfl⟩,
      left_inv := fun ⟨μ, hμ⟩ ↦ Subtype.ext <| by
        obtain ⟨v, rfl⟩ :=
          Path.exists_eq_vertex_of_length_eq_zero (twoVertexEdgelessGraph_path_length μ)
        exact congrArg Path.vertex hμ.symm,
      right_inv := fun i ↦ Subsingleton.elim _ i }
  exact (twoVertexEdgelessGraph.acyclicTwoSourceMatrixEquiv
    ⟨0, fun μ ↦ (twoVertexEdgelessGraph_path_length μ).le⟩ Bool.false_ne_true hsrc
    (hpath v₁) (hpath v₂)).trans (prodCongrStarAlgEquiv
    (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm)

end FiniteAcyclic

/-! ### 5. Hypothesis-Sharpness Counterexamples for Gauge-Invariant Uniqueness -/

section Sharpness

private lemma isCuntzKriegerFamily_singleLoopGraph_circle (ζ : Circle) :
    singleLoopGraph.IsCuntzKriegerFamily (fun _ ↦ (1 : ℂ)) (fun _ ↦ (ζ : ℂ)) := by
  rw [isCuntzKriegerFamily_iff_inFinset singleLoopGraph_isRowFinite]
  have hconj : (ζ : ℂ) * star (ζ : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one]
  refine ⟨fun _ ↦ IsStarProjection.one ℂ, fun v w hvw ↦ absurd (Subsingleton.elim v w) hvw,
    fun _ ↦ by rw [mul_comm]; exact hconj, fun v _ ↦ ?_⟩
  have hsum : ∑ e ∈ singleLoopGraph.inFinset singleLoopGraph_isRowFinite v,
      (ζ : ℂ) * star (ζ : ℂ) = (ζ : ℂ) * star (ζ : ℂ) :=
    Finset.sum_eq_single (() : singleLoopGraph.Edge)
      (fun e _ he ↦ absurd (Subsingleton.elim e ()) he)
      (fun h ↦ absurd ((mem_inFinset_iff (E := singleLoopGraph)).mpr (Subsingleton.elim _ _)) h)
  exact hconj.symm.trans hsum.symm

/-- Sharpness of gauge equivariance in `injective_of_gauge_equivariant`: on `singleLoopGraph`,
evaluation at $1 \in \mathbb{T}$ defines a $*$-homomorphism $\pi : C^*(L_1) \to \mathbb{C}$
satisfying $\pi(p_v) \ne 0$ for every vertex $v$, yet $\pi$ is not injective (annihilating the
nonzero element $s_e - p_v$). -/
theorem exists_noninjective_non_gauge_equivariant_singleLoopGraph :
    ∃ π : singleLoopGraph.CStarAlgebra →⋆ₙₐ[ℂ] ℂ,
      (∀ v, π (singleLoopGraph.p v) ≠ 0) ∧ ¬ Function.Injective π := by
  let hCK₁ := isCuntzKriegerFamily_singleLoopGraph_circle 1
  let hCK_neg := isCuntzKriegerFamily_singleLoopGraph_circle (-1)
  let π₁ := singleLoopGraph.liftCK singleLoopGraph_isRowFinite hCK₁
  let π_neg := singleLoopGraph.liftCK singleLoopGraph_isRowFinite hCK_neg
  refine ⟨π₁, fun v ↦ by rw [singleLoopGraph.liftCK_p]; exact one_ne_zero, fun hinj ↦ ?_⟩
  let e₀ : singleLoopGraph.Edge := ()
  let v₀ : singleLoopGraph.Vertex := ()
  let x : singleLoopGraph.CStarAlgebra := singleLoopGraph.s e₀ - singleLoopGraph.p v₀
  have hx0 : x = 0 := hinj <| by
    change singleLoopGraph.liftCK singleLoopGraph_isRowFinite hCK₁
      (singleLoopGraph.s e₀ - singleLoopGraph.p v₀) = _
    rw [map_sub, map_zero, singleLoopGraph.liftCK_s, singleLoopGraph.liftCK_p,
      Circle.coe_one, sub_self]
  have hneg : π_neg x = -2 := by
    change singleLoopGraph.liftCK singleLoopGraph_isRowFinite hCK_neg
      (singleLoopGraph.s e₀ - singleLoopGraph.p v₀) = -2
    rw [map_sub, singleLoopGraph.liftCK_s, singleLoopGraph.liftCK_p, Circle.coe_neg, Circle.coe_one]
    norm_num
  rw [hx0, map_zero] at hneg; norm_num at hneg

/-- Sharpness of vertex-projection nonvanishing in `injective_of_gauge_equivariant`: on
`twoVertexEdgelessGraph`, projection onto the first vertex summand defines a gauge-equivariant
$*$-homomorphism $\pi : C^*(E) \to \mathbb{C}$ that is not injective (annihilating
$p_{\mathrm{true}} \ne 0$). -/
theorem exists_noninjective_gauge_equivariant_twoVertexEdgelessGraph :
    ∃ (β : TauCeti.CStarAction Circle ℂ)
      (π : twoVertexEdgelessGraph.CStarAlgebra →⋆ₙₐ[ℂ] ℂ),
      TauCeti.CStarAction.IsEquivariant twoVertexEdgelessGraph.gaugeAction β π ∧
        ¬ Function.Injective π := by
  let P : twoVertexEdgelessGraph.Vertex → ℂ := fun v ↦ Bool.rec 1 0 v
  let S : twoVertexEdgelessGraph.Edge → ℂ := isEmptyElim
  have hCK : twoVertexEdgelessGraph.IsCuntzKriegerFamily P S := by
    rw [isCuntzKriegerFamily_iff_inFinset twoVertexEdgelessGraph_isRowFinite]
    refine ⟨fun v ↦ ?_, fun v w hvw ↦ ?_, fun e ↦ isEmptyElim e,
      fun v hv ↦ absurd (twoVertexEdgelessGraph_isSource v) hv⟩
    · cases v; exacts [IsStarProjection.one ℂ, IsStarProjection.zero ℂ]
    · cases v <;> cases w
      · exact absurd rfl hvw
      · exact mul_zero 1
      · exact zero_mul 1
      · exact zero_mul 0
  let π := twoVertexEdgelessGraph.liftCK twoVertexEdgelessGraph_isRowFinite hCK
  let β : TauCeti.CStarAction Circle ℂ := TauCeti.CStarAction.trivial
  refine ⟨β, π, ?_, fun hinj ↦ ?_⟩
  · rw [TauCeti.CStarAction.isEquivariant_iff]
    intro z
    have hcomm : π.comp (twoVertexEdgelessGraph.gaugeAction z).toNonUnitalStarAlgHom =
        (β z).toNonUnitalStarAlgHom.comp π := by
      refine cstarAlgebra_hom_ext (fun v ↦ ?_) (fun e ↦ isEmptyElim e)
      change π (twoVertexEdgelessGraph.gaugeAction z (twoVertexEdgelessGraph.p v)) =
        β z (π (twoVertexEdgelessGraph.p v))
      rw [twoVertexEdgelessGraph.gaugeAction_p, TauCeti.CStarAction.trivial_apply]
    exact fun x ↦ DFunLike.congr_fun hcomm x
  · let v₂ : twoVertexEdgelessGraph.Vertex := true
    have h0 : π (twoVertexEdgelessGraph.p v₂) = π 0 := by
      change twoVertexEdgelessGraph.liftCK twoVertexEdgelessGraph_isRowFinite hCK
        (twoVertexEdgelessGraph.p v₂) = _
      rw [twoVertexEdgelessGraph.liftCK_p, map_zero]
    exact twoVertexEdgelessGraph.p_ne_zero twoVertexEdgelessGraph_isRowFinite v₂ (hinj h0)

end Sharpness

end DirectedGraph

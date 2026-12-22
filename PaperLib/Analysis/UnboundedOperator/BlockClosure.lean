/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import PaperLib.Analysis.UnboundedOperator.Multiplication
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization

/-!
# Frobenius–Schur Factorization and Closure of $2 \times 2$ Block Operator Matrices

Theory of the $2 \times 2$ Frobenius–Schur triangular factorization and operator closure for
skew-adjointly coupled unbounded block operator matrices
$$\mathcal{M} =
  \begin{pmatrix} \mathcal{A} & \mathcal{B} \\ -\mathcal{B}^* & \mathcal{C} \end{pmatrix}$$
acting on the Hilbert direct sum `WithLp 2 (G × H₁)` over any `RCLike` scalar field `𝕜` (covering
both `ℝ` and `ℂ`), following Atkinson–Langer–Mennicken–Shkalikov.

When `(0 : 𝕜) ∈ 𝒞.continuousResolventSet` (so `𝒞` is closed and boundedly invertible with inverse
`-𝒞.resolvent 0 : H₁ →L[𝕜] H₁`), `𝒞.domain ≤ ℬ.domain` with `ℬ` relatively `𝒞`-bounded via
`E = ℬ ∘ 𝒞⁻¹ : H₁ →L[𝕜] G`, and `-𝒞.resolvent 0 ∘ ℬ.adjoint` admits a bounded extension
`F : G →L[𝕜] H₁`, the operator matrix `blockSkewMatrix 𝒜 ℬ 𝒞` factors **exactly** (prior to
taking closures) as
$$\mathcal{M} = \begin{pmatrix} I & E \\ 0 & I \end{pmatrix}
  \begin{pmatrix} \mathcal{A} + E\mathcal{B}^* & 0 \\ 0 & \mathcal{C} \end{pmatrix}
  \begin{pmatrix} I & 0 \\ -F & I \end{pmatrix}$$
via two `ContinuousLinearEquiv`s `upperBlockCLE E` and `lowerBlockCLE F` surrounding the diagonal
block operator `(schurSum 𝒜 ℬ E).withLpProdMap 2 𝒞`, expressed using `LinearPMap.arrowCongr`.
Because `LinearPMap.arrowCongr` along continuous linear equivalences transports operator graphs
by homeomorphisms and `𝒞` is already closed, closedness and closability of `blockSkewMatrix 𝒜 ℬ 𝒞`
reduce to those of the Schur complement sum `schurSum 𝒜 ℬ E`, and when closable its closure has
the coupled domain `{(u, v) | u ∈ D(closure(schurSum 𝒜 ℬ E)) ∧ -F u + v ∈ D(𝒞)}`.

## Main declarations

* `LinearPMap.neg_resolvent_zero_mem_domain`, `LinearPMap.apply_neg_resolvent_zero`,
  `LinearPMap.neg_resolvent_zero_apply`,
  `LinearPMap.surjective_of_zero_mem_continuousResolventSet`:
  two-sided inverse identities for `-𝒞.resolvent 0` when `(0 : 𝕜) ∈ 𝒞.continuousResolventSet`.
* `LinearPMap.withLpProdMap_mono`, `LinearPMap.isClosed_withLpProdMap_iff_of_isClosed`,
  `LinearPMap.mem_topologicalClosure_graph_withLpProdMap_iff`,
  `LinearPMap.isClosable_withLpProdMap_iff`,
  `LinearPMap.isClosable_withLpProdMap_iff_of_isClosed`,
  `LinearPMap.closure_withLpProdMap`, `LinearPMap.closure_withLpProdMap_of_isClosed`,
  `LinearPMap.upperBlockCLE`, `LinearPMap.lowerBlockCLE`: extension monotonicity, closability, and
  closure laws for `LinearPMap.withLpProdMap`, together with upper/lower triangular block
  `ContinuousLinearEquiv`s on `WithLp 2 (G × H₁)`.
* `LinearPMap.unique_clm_comp_eq_of_zero_mem_continuousResolventSet`,
  `LinearPMap.exists_clm_comp_eq_iff_graph_norm_bound`,
  `LinearPMap.exists_clm_comp_eq_iff_isRelativelyBounded`,
  `LinearPMap.unique_clm_extend_neg_resolvent_adjoint_of_dense`,
  `LinearPMap.unique_clm_extend_neg_resolvent_adjoint_of_isClosable`,
  `LinearPMap.existsUnique_clm_extend_neg_resolvent_adjoint_of_bound`,
  `LinearPMap.exists_clm_extend_neg_resolvent_adjoint_iff_norm_bound`: equivalence between bounded
  factorization `E ∘ 𝒞 = ℬ` and `𝒞`-graph-norm bounds on `ℬ`, plus uniqueness and norm-bound
  criteria for the bounded extension `F` of `-𝒞.resolvent 0 ∘ ℬ.adjoint`.
* `LinearPMap.blockSkewMatrix`, `LinearPMap.schurSum`,
  `LinearPMap.blockSkewMatrix_eq_arrowCongr`, `LinearPMap.isClosed_blockSkewMatrix_iff`,
  `LinearPMap.isClosable_blockSkewMatrix_iff`, `LinearPMap.closure_blockSkewMatrix`,
  `LinearPMap.mem_closure_blockSkewMatrix_domain_iff`,
  `LinearPMap.toLp_mem_closure_blockSkewMatrix_domain_iff`,
  `LinearPMap.closure_blockSkewMatrix_apply_toLp`: the Atkinson–Langer–Mennicken–Shkalikov
  Frobenius–Schur factorization, closedness/closability equivalences, exact closure factorization,
  coupled closure domain formula, and closure evaluation law.
* `LinearPMap.exists_isClosed_blockSkewMatrix_unbounded_l2`,
  `LinearPMap.exists_isClosable_not_isClosed_blockSkewMatrix_coupled_l2`,
  `LinearPMap.exists_isClosable_not_isClosed_blockSkewMatrix_finSupp_l2`: concrete nontrivial
  witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` exhibiting closed and closable-but-not-closed block operator
  matrices with unbounded diagonal entries and off-diagonal domain coupling.

## References

* F. V. Atkinson, H. Langer, R. Mennicken, and A. A. Shkalikov, *The essential spectrum of some
  matrix operators*, Math. Nachr. **167** (1994), 5–20, Theorem 2.2.
* C. Tretter, *Spectral Theory of Block Operator Matrices and Applications*, Imperial College
  Press (2008), Section 2.2.
* Kaïs Ammari, Farhat Shel, Zhuangyi Liu, *Note on stability of an abstract coupled
  hyperbolic-parabolic system: singular case*, arXiv:2211.15821 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### 1. Zero-resolvent inverse identities -/

section ZeroResolvent

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  {𝒞 : X →ₗ.[𝕜] X}

/-- When `0 ∈ 𝒞.continuousResolventSet`, the negated resolvent `-𝒞.resolvent 0` maps `X` into
`𝒞.domain`. -/
theorem neg_resolvent_zero_mem_domain (hC : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (w : X) :
    -𝒞.resolvent 0 w ∈ 𝒞.domain :=
  𝒞.domain.neg_mem (resolvent_mem_domain hC w)

/-- Right-inverse identity `𝒞 (-𝒞.resolvent 0 w) = w` for `0 ∈ 𝒞.continuousResolventSet`. -/
@[simp, grind =]
theorem apply_neg_resolvent_zero (hC : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (w : X) :
    𝒞 ⟨-𝒞.resolvent 0 w, neg_resolvent_zero_mem_domain hC w⟩ = w := by
  have hsub : (⟨-𝒞.resolvent 0 w, neg_resolvent_zero_mem_domain hC w⟩ : 𝒞.domain) =
      -⟨𝒞.resolvent 0 w, resolvent_mem_domain hC w⟩ := rfl
  rw [hsub, 𝒞.map_neg]
  have h0 := smul_sub_apply_resolvent hC w
  rwa [zero_smul, zero_sub] at h0

/-- Left-inverse identity `-𝒞.resolvent 0 (𝒞 v) = v` on `𝒞.domain` for
`0 ∈ 𝒞.continuousResolventSet`. -/
@[simp, grind =]
theorem neg_resolvent_zero_apply (hC : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (v : 𝒞.domain) :
    -𝒞.resolvent 0 (𝒞 v) = (v : X) := by
  have h0 := resolvent_smul_sub_apply hC v
  rwa [zero_smul, zero_sub, ContinuousLinearMap.map_neg] at h0

/-- Every operator with `0` in its continuous resolvent set is surjective onto the ambient space. -/
theorem surjective_of_zero_mem_continuousResolventSet (hC : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) :
    Function.Surjective 𝒞 :=
  fun w ↦ ⟨⟨-𝒞.resolvent 0 w, neg_resolvent_zero_mem_domain hC w⟩, apply_neg_resolvent_zero hC w⟩

end ZeroResolvent

/-! ### 2. Closure laws for `withLpProdMap` and triangular `ContinuousLinearEquiv`s -/

section DiagAndTriangularBlocks

section DiagBlockAlgebra

variable {𝕜 G G' H₁ H₁' : Type*} {p : ℝ≥0∞} [Ring 𝕜]
  [AddCommGroup G] [Module 𝕜 G] [AddCommGroup G'] [Module 𝕜 G']
  [AddCommGroup H₁] [Module 𝕜 H₁] [AddCommGroup H₁'] [Module 𝕜 H₁']

/-- Extension monotonicity of `withLpProdMap` in both diagonal blocks. -/
theorem withLpProdMap_mono {S₁ S₂ : G →ₗ.[𝕜] G'} {T₁ T₂ : H₁ →ₗ.[𝕜] H₁'}
    (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) :
    S₁.withLpProdMap p T₁ ≤ S₂.withLpProdMap p T₂ := by
  refine ⟨fun x hx ↦ mem_withLpProdMap_domain.mpr
    ⟨hS.1 (mem_withLpProdMap_domain.mp hx).1,
     hT.1 (mem_withLpProdMap_domain.mp hx).2⟩, fun x y hxy ↦ ?_⟩
  refine WithLp.ofLp_injective p (Prod.ext ?_ ?_) <;> simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  · rw [withLpProdMap_apply_fst, withLpProdMap_apply_fst]
    exact hS.2 (congrArg WithLp.fst hxy)
  · rw [withLpProdMap_apply_snd, withLpProdMap_apply_snd]
    exact hT.2 (congrArg WithLp.snd hxy)

end DiagBlockAlgebra

section DiagBlockTopology

variable {𝕜 G G' H₁ H₁' : Type*} {p : ℝ≥0∞} [CommRing 𝕜]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]
  [AddCommGroup G'] [TopologicalSpace G'] [Module 𝕜 G']
  [AddCommGroup H₁] [TopologicalSpace H₁] [Module 𝕜 H₁]
  [AddCommGroup H₁'] [TopologicalSpace H₁'] [Module 𝕜 H₁']

/-- When `T` is closed, `S.withLpProdMap p T` is closed if and only if `S` is closed. -/
theorem isClosed_withLpProdMap_iff_of_isClosed (S : G →ₗ.[𝕜] G') {T : H₁ →ₗ.[𝕜] H₁'}
    (hT : T.IsClosed) :
    (S.withLpProdMap p T).IsClosed ↔ S.IsClosed := by
  rw [isClosed_withLpProdMap_iff, and_iff_left hT]

end DiagBlockTopology

section DiagBlockClosure

variable {𝕜 G H₁ : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]

/-- Topological closure of the graph of `S.withLpProdMap 2 T` splits as the product of the graph
closures of `S` and `T`. -/
theorem mem_topologicalClosure_graph_withLpProdMap_iff {S : G →ₗ.[𝕜] G} {T : H₁ →ₗ.[𝕜] H₁}
    {z : WithLp 2 (G × H₁) × WithLp 2 (G × H₁)} :
    z ∈ (S.withLpProdMap 2 T).graph.topologicalClosure ↔
      (z.1.fst, z.2.fst) ∈ S.graph.topologicalClosure ∧
        (z.1.snd, z.2.snd) ∈ T.graph.topologicalClosure := by
  let Φ : WithLp 2 (G × H₁) × WithLp 2 (G × H₁) ≃ₜ (G × G) × (H₁ × H₁) :=
    ((WithLp.homeomorphProd 2 G H₁).prodCongr (WithLp.homeomorphProd 2 G H₁)).trans
      (Homeomorph.prodProdProdComm G H₁ G H₁)
  have hgraph : ((S.withLpProdMap 2 T).graph : Set (WithLp 2 (G × H₁) × WithLp 2 (G × H₁))) =
      Φ ⁻¹' ((S.graph : Set (G × G)) ×ˢ (T.graph : Set (H₁ × H₁))) := by
    ext p
    rw [SetLike.mem_coe, mem_graph_withLpProdMap_iff, Set.mem_preimage]
    simp only [Φ, Homeomorph.trans_apply, Homeomorph.coe_prodCongr]
    simp [← Homeomorph.coe_toEquiv, Homeomorph.prodProdProdComm]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hgraph, ← Φ.preimage_closure,
    closure_prod_eq, Set.mem_preimage]
  simp only [Φ, Homeomorph.trans_apply, Homeomorph.coe_prodCongr, Set.mem_prod,
    ← Submodule.topologicalClosure_coe, SetLike.mem_coe]
  simp [← Homeomorph.coe_toEquiv, Homeomorph.prodProdProdComm]

/-- `S.withLpProdMap 2 T` is closable if and only if both `S` and `T` are closable. -/
@[simp]
theorem isClosable_withLpProdMap_iff (S : G →ₗ.[𝕜] G) (T : H₁ →ₗ.[𝕜] H₁) :
    (S.withLpProdMap 2 T).IsClosable ↔ S.IsClosable ∧ T.IsClosable := by
  refine ⟨fun hST ↦ ⟨?_, ?_⟩, fun ⟨hS, hT⟩ ↦ ?_⟩
  · refine ⟨S.graph.topologicalClosure.toLinearPMap,
      (S.graph.topologicalClosure.toLinearPMap_graph_eq fun p hp hp0 ↦ ?_).symm⟩
    rcases p with ⟨u, y⟩; dsimp only at hp0; subst hp0
    have hmem : (WithLp.toLp 2 (0, 0), WithLp.toLp 2 (y, 0)) ∈
        (S.withLpProdMap 2 T).closure.graph := by
      rw [← hST.graph_closure_eq_closure_graph, mem_topologicalClosure_graph_withLpProdMap_iff]
      exact ⟨hp, T.graph.le_topologicalClosure T.graph.zero_mem⟩
    exact congrArg WithLp.fst
      ((S.withLpProdMap 2 T).closure.graph_fst_eq_zero_snd hmem (WithLp.toLp_zero 2))
  · refine ⟨T.graph.topologicalClosure.toLinearPMap,
      (T.graph.topologicalClosure.toLinearPMap_graph_eq fun q hq hq0 ↦ ?_).symm⟩
    rcases q with ⟨v, w⟩; dsimp only at hq0; subst hq0
    have hmem : (WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, w)) ∈
        (S.withLpProdMap 2 T).closure.graph := by
      rw [← hST.graph_closure_eq_closure_graph, mem_topologicalClosure_graph_withLpProdMap_iff]
      exact ⟨S.graph.le_topologicalClosure S.graph.zero_mem, hq⟩
    exact congrArg WithLp.snd
      ((S.withLpProdMap 2 T).closure.graph_fst_eq_zero_snd hmem (WithLp.toLp_zero 2))
  · exact isClosable_iff_exists_closed_extension.mpr
      ⟨S.closure.withLpProdMap 2 T.closure,
        isClosed_withLpProdMap_iff.mpr ⟨hS.closure_isClosed, hT.closure_isClosed⟩,
        withLpProdMap_mono S.le_closure T.le_closure⟩

/-- When `T` is closed, `S.withLpProdMap 2 T` is closable if and only if `S` is closable. -/
theorem isClosable_withLpProdMap_iff_of_isClosed (S : G →ₗ.[𝕜] G) {T : H₁ →ₗ.[𝕜] H₁}
    (hT : T.IsClosed) :
    (S.withLpProdMap 2 T).IsClosable ↔ S.IsClosable := by
  rw [isClosable_withLpProdMap_iff, and_iff_left hT.isClosable]

/-- For closable operators `S` and `T`, the closure of `S.withLpProdMap 2 T` is
`S.closure.withLpProdMap 2 T.closure`. -/
theorem closure_withLpProdMap {S : G →ₗ.[𝕜] G} {T : H₁ →ₗ.[𝕜] H₁}
    (hS : S.IsClosable) (hT : T.IsClosable) :
    (S.withLpProdMap 2 T).closure = S.closure.withLpProdMap 2 T.closure := by
  have hST : (S.withLpProdMap 2 T).IsClosable := (isClosable_withLpProdMap_iff S T).mpr ⟨hS, hT⟩
  apply eq_of_eq_graph; ext z
  rw [← hST.graph_closure_eq_closure_graph, mem_topologicalClosure_graph_withLpProdMap_iff,
    hS.graph_closure_eq_closure_graph, hT.graph_closure_eq_closure_graph,
    mem_graph_withLpProdMap_iff]

/-- When `T` is closed, `(S.withLpProdMap 2 T).closure = S.closure.withLpProdMap 2 T`. -/
theorem closure_withLpProdMap_of_isClosed (S : G →ₗ.[𝕜] G) {T : H₁ →ₗ.[𝕜] H₁} (hT : T.IsClosed) :
    (S.withLpProdMap 2 T).closure = S.closure.withLpProdMap 2 T := by
  by_cases hS : S.IsClosable
  · rw [closure_withLpProdMap hS hT.isClosable, hT.closure_eq]
  · have hST : ¬ (S.withLpProdMap 2 T).IsClosable := by
      rwa [isClosable_withLpProdMap_iff_of_isClosed S hT]
    rw [closure_def' hST, closure_def' hS]

end DiagBlockClosure

section TriangularCLE

variable {𝕜 G H₁ : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]

/-- Upper-triangular $2 \times 2$ block `ContinuousLinearEquiv`
$\begin{pmatrix} I & E \\ 0 & I \end{pmatrix}$ on `WithLp 2 (G × H₁)` sending
`(g, h) ↦ (g + E h, h)` with inverse `(g, h) ↦ (g - E h, h)`. -/
def upperBlockCLE (E : H₁ →L[𝕜] G) : WithLp 2 (G × H₁) ≃L[𝕜] WithLp 2 (G × H₁) :=
  let mkU (B : H₁ →L[𝕜] G) : WithLp 2 (G × H₁) →L[𝕜] WithLp 2 (G × H₁) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 G H₁).symm.toContinuousLinearMap.comp
      ((WithLp.fstL 2 𝕜 G H₁ + B.comp (WithLp.sndL 2 𝕜 G H₁)).prod (WithLp.sndL 2 𝕜 G H₁))
  ContinuousLinearEquiv.ofContinuousLinearMap (mkU E) (mkU (-E))
    (ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (by
      change (x.fst + (-E) x.snd) + E x.snd = x.fst; simp) rfl))
    (ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (by
      change (x.fst + E x.snd) + (-E) x.snd = x.fst; simp) rfl))

theorem upperBlockCLE_def (E : H₁ →L[𝕜] G) (x : WithLp 2 (G × H₁)) :
    upperBlockCLE E x = WithLp.toLp 2 (x.fst + E x.snd, x.snd) := by rfl

@[simp, grind =]
theorem upperBlockCLE_apply_fst (E : H₁ →L[𝕜] G) (x : WithLp 2 (G × H₁)) :
    (upperBlockCLE E x).fst = x.fst + E x.snd := by rfl

@[simp, grind =]
theorem upperBlockCLE_apply_snd (E : H₁ →L[𝕜] G) (x : WithLp 2 (G × H₁)) :
    (upperBlockCLE E x).snd = x.snd := by rfl

@[simp, grind =]
theorem upperBlockCLE_apply_toLp (E : H₁ →L[𝕜] G) (g : G) (h : H₁) :
    upperBlockCLE E (WithLp.toLp 2 (g, h)) = WithLp.toLp 2 (g + E h, h) := by rfl

@[simp, grind =]
theorem upperBlockCLE_symm_apply_fst (E : H₁ →L[𝕜] G) (x : WithLp 2 (G × H₁)) :
    ((upperBlockCLE E).symm x).fst = x.fst - E x.snd := by
  change x.fst + (-E) x.snd = x.fst - E x.snd
  rw [_root_.neg_apply, sub_eq_add_neg]

@[simp, grind =]
theorem upperBlockCLE_symm_apply_snd (E : H₁ →L[𝕜] G) (x : WithLp 2 (G × H₁)) :
    ((upperBlockCLE E).symm x).snd = x.snd := by rfl

@[simp, grind =]
theorem upperBlockCLE_symm_apply_toLp (E : H₁ →L[𝕜] G) (g : G) (h : H₁) :
    (upperBlockCLE E).symm (WithLp.toLp 2 (g, h)) = WithLp.toLp 2 (g - E h, h) :=
  WithLp.ofLp_injective 2 (Prod.ext (upperBlockCLE_symm_apply_fst E (WithLp.toLp 2 (g, h))) rfl)

/-- The inverse of `upperBlockCLE E` is `upperBlockCLE (-E)`. -/
theorem upperBlockCLE_symm (E : H₁ →L[𝕜] G) : (upperBlockCLE E).symm = upperBlockCLE (-E) := by
  ext x; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [WithLp.ofLp_fst, WithLp.ofLp_snd, sub_eq_add_neg]

/-- Lower-triangular $2 \times 2$ block `ContinuousLinearEquiv`
$\begin{pmatrix} I & 0 \\ -F & I \end{pmatrix}$ on `WithLp 2 (G × H₁)` sending
`(g, h) ↦ (g, -F g + h)` with inverse `(g, h) ↦ (g, F g + h)`. -/
def lowerBlockCLE (F : G →L[𝕜] H₁) : WithLp 2 (G × H₁) ≃L[𝕜] WithLp 2 (G × H₁) :=
  let mkL (B : G →L[𝕜] H₁) : WithLp 2 (G × H₁) →L[𝕜] WithLp 2 (G × H₁) :=
    (WithLp.prodContinuousLinearEquiv 2 𝕜 G H₁).symm.toContinuousLinearMap.comp
      ((WithLp.fstL 2 𝕜 G H₁).prod ((-B).comp (WithLp.fstL 2 𝕜 G H₁) + WithLp.sndL 2 𝕜 G H₁))
  ContinuousLinearEquiv.ofContinuousLinearMap (mkL F) (mkL (-F))
    (ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by
      change (-F) x.fst + ((-(-F)) x.fst + x.snd) = x.snd; simp)))
    (ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by
      change (-(-F)) x.fst + ((-F) x.fst + x.snd) = x.snd; simp)))

theorem lowerBlockCLE_def (F : G →L[𝕜] H₁) (x : WithLp 2 (G × H₁)) :
    lowerBlockCLE F x = WithLp.toLp 2 (x.fst, -F x.fst + x.snd) := by rfl

@[simp, grind =]
theorem lowerBlockCLE_apply_fst (F : G →L[𝕜] H₁) (x : WithLp 2 (G × H₁)) :
    (lowerBlockCLE F x).fst = x.fst := by rfl

@[simp, grind =]
theorem lowerBlockCLE_apply_snd (F : G →L[𝕜] H₁) (x : WithLp 2 (G × H₁)) :
    (lowerBlockCLE F x).snd = -F x.fst + x.snd := by rfl

@[simp, grind =]
theorem lowerBlockCLE_apply_toLp (F : G →L[𝕜] H₁) (g : G) (h : H₁) :
    lowerBlockCLE F (WithLp.toLp 2 (g, h)) = WithLp.toLp 2 (g, -F g + h) := by rfl

@[simp, grind =]
theorem lowerBlockCLE_symm_apply_fst (F : G →L[𝕜] H₁) (x : WithLp 2 (G × H₁)) :
    ((lowerBlockCLE F).symm x).fst = x.fst := by rfl

@[simp, grind =]
theorem lowerBlockCLE_symm_apply_snd (F : G →L[𝕜] H₁) (x : WithLp 2 (G × H₁)) :
    ((lowerBlockCLE F).symm x).snd = F x.fst + x.snd := by
  change (-(-F)) x.fst + x.snd = F x.fst + x.snd; rw [neg_neg]

@[simp, grind =]
theorem lowerBlockCLE_symm_apply_toLp (F : G →L[𝕜] H₁) (g : G) (h : H₁) :
    (lowerBlockCLE F).symm (WithLp.toLp 2 (g, h)) = WithLp.toLp 2 (g, F g + h) :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (lowerBlockCLE_symm_apply_snd F (WithLp.toLp 2 (g, h))))

/-- The inverse of `lowerBlockCLE F` is `lowerBlockCLE (-F)`. -/
theorem lowerBlockCLE_symm (F : G →L[𝕜] H₁) : (lowerBlockCLE F).symm = lowerBlockCLE (-F) := by
  ext x; refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [WithLp.ofLp_fst, WithLp.ofLp_snd]

end TriangularCLE

end DiagAndTriangularBlocks

/-! ### 3. Relative `𝒞`-boundedness of `ℬ` and bounded extension of `𝒞⁻¹ ℬ*` -/

section RelativeBoundAndExtension

section GraphNormBound

variable {𝕜 G H₁ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]

/-- When `0 ∈ 𝒞.continuousResolventSet` and `𝒞.domain ≤ ℬ.domain`, a continuous linear operator
`E : H₁ →L[𝕜] G` satisfying `E (𝒞 v) = ℬ v` on `𝒞.domain` is uniquely determined. -/
theorem unique_clm_comp_eq_of_zero_mem_continuousResolventSet {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E₁ E₂ : H₁ →L[𝕜] G}
    (hE₁ : ∀ v : 𝒞.domain, E₁ (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    (hE₂ : ∀ v : 𝒞.domain, E₂ (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩) :
    E₁ = E₂ := by
  ext w
  obtain ⟨v, rfl⟩ := surjective_of_zero_mem_continuousResolventSet hC_inv w
  exact (hE₁ v).trans (hE₂ v).symm

/-- **Equivalence between boundedness of `ℬ ∘ 𝒞⁻¹` and `𝒞`-graph-norm boundedness of `ℬ`.**
When `0 ∈ 𝒞.continuousResolventSet` and `𝒞.domain ≤ ℬ.domain`, there exists `E : H₁ →L[𝕜] G`
satisfying `E (𝒞 v) = ℬ v` for all `v ∈ D(𝒞)` if and only if `ℬ` is bounded with respect to the
graph norm `v ↦ ‖v‖ + ‖𝒞 v‖` on `D(𝒞)`. -/
theorem exists_clm_comp_eq_iff_graph_norm_bound {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain) :
    (∃ E : H₁ →L[𝕜] G, ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩) ↔
      ∃ C ≥ 0, ∀ v : 𝒞.domain, ‖ℬ ⟨(v : H₁), hCB_dom v.property⟩‖ ≤ C * (‖(v : H₁)‖ + ‖𝒞 v‖) := by
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨‖E‖, norm_nonneg E, fun v ↦ ?_⟩
    rw [← hE v]
    exact (E.le_opNorm (𝒞 v)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (v : H₁))) (norm_nonneg E))
  · rintro ⟨C, _, hbound⟩
    let invDom : H₁ →ₗ[𝕜] ℬ.domain :=
      ((-𝒞.resolvent 0 : H₁ →L[𝕜] H₁).toLinearMap).codRestrict ℬ.domain
        (fun w ↦ hCB_dom (neg_resolvent_zero_mem_domain hC_inv w))
    let E₀ : H₁ →ₗ[𝕜] G := ℬ.toFun.comp invDom
    have hE₀_bound : ∀ w : H₁, ‖E₀ w‖ ≤ (C * (‖𝒞.resolvent 0‖ + 1)) * ‖w‖ := fun w ↦ by
      let v₀ : 𝒞.domain := ⟨-𝒞.resolvent 0 w, neg_resolvent_zero_mem_domain hC_inv w⟩
      have hCv₀ : 𝒞 v₀ = w := apply_neg_resolvent_zero hC_inv w
      have hv₀_norm : ‖(v₀ : H₁)‖ ≤ ‖𝒞.resolvent 0‖ * ‖w‖ := by
        change ‖-𝒞.resolvent 0 w‖ ≤ ‖𝒞.resolvent 0‖ * ‖w‖
        rw [norm_neg]; exact (𝒞.resolvent 0).le_opNorm w
      calc ‖ℬ ⟨(v₀ : H₁), hCB_dom v₀.property⟩‖
          ≤ C * (‖(v₀ : H₁)‖ + ‖𝒞 v₀‖) := hbound v₀
        _ = C * (‖(v₀ : H₁)‖ + ‖w‖) := by rw [hCv₀]
        _ ≤ C * (‖𝒞.resolvent 0‖ * ‖w‖ + ‖w‖) := by gcongr
        _ = (C * (‖𝒞.resolvent 0‖ + 1)) * ‖w‖ := by ring
    refine ⟨E₀.mkContinuous (C * (‖𝒞.resolvent 0‖ + 1)) hE₀_bound, fun v ↦ ?_⟩
    exact congrArg ℬ (Subtype.ext (neg_resolvent_zero_apply hC_inv v))

/-- Equivalence between boundedness of `ℬ ∘ 𝒞⁻¹` and `LinearPMap.IsRelativelyBounded ℬ 𝒞`. -/
theorem exists_clm_comp_eq_iff_isRelativelyBounded {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain) :
    (∃ E : H₁ →L[𝕜] G, ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩) ↔
      ∃ a ≥ 0, ∃ b ≥ 0, ℬ.IsRelativelyBounded 𝒞 a b := by
  rw [exists_clm_comp_eq_iff_graph_norm_bound hC_inv hCB_dom]
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, C, hC, ⟨hCB_dom, fun v ↦ by simpa [mul_add] using hb v⟩⟩,
    fun ⟨a, ha, b, hb, hrel⟩ ↦ ⟨a + b, add_nonneg ha hb, fun v ↦ ?_⟩⟩
  have ha_le : a ≤ a + b := le_add_of_nonneg_right hb
  have hb_le : b ≤ a + b := le_add_of_nonneg_left ha
  calc ‖ℬ ⟨(v : H₁), hCB_dom v.property⟩‖
      ≤ a * ‖(v : H₁)‖ + b * ‖𝒞 v‖ := hrel.norm_apply_le v
    _ ≤ (a + b) * ‖(v : H₁)‖ + (a + b) * ‖𝒞 v‖ := by gcongr
    _ = (a + b) * (‖(v : H₁)‖ + ‖𝒞 v‖) := by ring

end GraphNormBound

section AdjointExtension

variable {𝕜 G H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]

/-- When `ℬ.adjoint.domain` is dense in `G`, a bounded extension `F : G →L[𝕜] H₁` of
`-𝒞.resolvent 0 ∘ ℬ.adjoint` is unique. -/
theorem unique_clm_extend_neg_resolvent_adjoint_of_dense {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hdense : Dense (ℬ.adjoint.domain : Set G)) {F₁ F₂ : G →L[𝕜] H₁}
    (hF₁ : ∀ u : ℬ.adjoint.domain, F₁ (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hF₂ : ∀ u : ℬ.adjoint.domain, F₂ (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) :
    F₁ = F₂ := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  have hsub : (ℬ.adjoint.domain : Set G) ⊆ {x : G | F₁ x = F₂ x} :=
    fun u hu ↦ (hF₁ ⟨u, hu⟩).trans (hF₂ ⟨u, hu⟩).symm
  exact closure_minimal hsub (isClosed_eq F₁.continuous F₂.continuous)
    (by rw [hdense.closure_eq]; exact Set.mem_univ g)

/-- When `ℬ` is closable between Hilbert spaces, `ℬ.adjoint.domain` is dense in `G` by von
Neumann's theorem, so any bounded extension `F : G →L[𝕜] H₁` of `-𝒞.resolvent 0 ∘ ℬ.adjoint` is
unique. -/
theorem unique_clm_extend_neg_resolvent_adjoint_of_isClosable [CompleteSpace G]
    {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hclosB : ℬ.IsClosable) {F₁ F₂ : G →L[𝕜] H₁}
    (hF₁ : ∀ u : ℬ.adjoint.domain, F₁ (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hF₂ : ∀ u : ℬ.adjoint.domain, F₂ (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) :
    F₁ = F₂ :=
  unique_clm_extend_neg_resolvent_adjoint_of_dense (dense_adjoint_domain hclosB) hF₁ hF₂

/-- Under `Dense (ℬ.adjoint.domain : Set G)`, a norm bound
`‖-𝒞.resolvent 0 (ℬ.adjoint u)‖ ≤ M * ‖u‖` on `ℬ.adjoint.domain` yields a unique continuous
linear extension `F : G →L[𝕜] H₁` of `-𝒞.resolvent 0 ∘ ℬ.adjoint`. -/
theorem existsUnique_clm_extend_neg_resolvent_adjoint_of_bound
    {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁} (hdense : Dense (ℬ.adjoint.domain : Set G)) {M : ℝ}
    (hbound : ∀ u : ℬ.adjoint.domain, ‖-𝒞.resolvent 0 (ℬ.adjoint u)‖ ≤ M * ‖(u : G)‖) :
    ∃! F : G →L[𝕜] H₁, ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u) := by
  let fCLM : ℬ.adjoint.domain →L[𝕜] H₁ :=
    (((-𝒞.resolvent 0 : H₁ →L[𝕜] H₁).toLinearMap).comp ℬ.adjoint.toFun).mkContinuous M hbound
  let F : G →L[𝕜] H₁ := fCLM.extend ℬ.adjoint.domain.subtypeL
  have hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u) := fun u ↦
    fCLM.extend_eq hdense.denseRange_subtypeVal isUniformEmbedding_subtypeVal.isUniformInducing u
  exact ⟨F, hF, fun F' hF' ↦ unique_clm_extend_neg_resolvent_adjoint_of_dense hdense hF' hF⟩

/-- Under `Dense (ℬ.adjoint.domain : Set G)`, `-𝒞.resolvent 0 ∘ ℬ.adjoint` extends to a bounded
operator `F : G →L[𝕜] H₁` if and only if it is bounded in the `G`-norm on `ℬ.adjoint.domain`. -/
theorem exists_clm_extend_neg_resolvent_adjoint_iff_norm_bound
    {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁} (hdense : Dense (ℬ.adjoint.domain : Set G)) :
    (∃ F : G →L[𝕜] H₁, ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) ↔
      ∃ M ≥ 0, ∀ u : ℬ.adjoint.domain, ‖-𝒞.resolvent 0 (ℬ.adjoint u)‖ ≤ M * ‖(u : G)‖ :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨‖F‖, norm_nonneg F, fun u ↦ (hF u).symm ▸ F.le_opNorm (u : G)⟩,
    fun ⟨_, _, hb⟩ ↦ (existsUnique_clm_extend_neg_resolvent_adjoint_of_bound hdense hb).exists⟩

end AdjointExtension

end RelativeBoundAndExtension

/-! ### 4. `blockSkewMatrix`, `schurSum`, and Frobenius–Schur closure theorems -/

section BlockSkewMatrix

variable {𝕜 G H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]

/-- The $2 \times 2$ skew-coupled block operator matrix
$$\mathcal{M} =
  \begin{pmatrix} \mathcal{A} & \mathcal{B} \\ -\mathcal{B}^* & \mathcal{C} \end{pmatrix}$$
on `WithLp 2 (G × H₁)` with domain `(D(𝒜) ∩ D(ℬ†)) × (D(ℬ) ∩ D(𝒞))`, acting on `(u, v)` by
`(𝒜 u + ℬ v, -ℬ† u + 𝒞 v)`. -/
def blockSkewMatrix (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (𝒞 : H₁ →ₗ.[𝕜] H₁) :
    WithLp 2 (G × H₁) →ₗ.[𝕜] WithLp 2 (G × H₁) where
  domain := ((𝒜.domain ⊓ ℬ.adjoint.domain).prod (ℬ.domain ⊓ 𝒞.domain)).comap
    (WithLp.linearEquiv 2 𝕜 (G × H₁)).toLinearMap
  toFun :=
    let D := ((𝒜.domain ⊓ ℬ.adjoint.domain).prod (ℬ.domain ⊓ 𝒞.domain)).comap
      (WithLp.linearEquiv 2 𝕜 (G × H₁)).toLinearMap
    let uA : D →ₗ[𝕜] 𝒜.domain :=
      ((WithLp.fstₗ 2 𝕜 G H₁).comp D.subtype).codRestrict 𝒜.domain
        fun x ↦ (Submodule.mem_inf.mp x.property.1).1
    let uB : D →ₗ[𝕜] ℬ.adjoint.domain :=
      ((WithLp.fstₗ 2 𝕜 G H₁).comp D.subtype).codRestrict ℬ.adjoint.domain
        fun x ↦ (Submodule.mem_inf.mp x.property.1).2
    let vB : D →ₗ[𝕜] ℬ.domain :=
      ((WithLp.sndₗ 2 𝕜 G H₁).comp D.subtype).codRestrict ℬ.domain
        fun x ↦ (Submodule.mem_inf.mp x.property.2).1
    let vC : D →ₗ[𝕜] 𝒞.domain :=
      ((WithLp.sndₗ 2 𝕜 G H₁).comp D.subtype).codRestrict 𝒞.domain
        fun x ↦ (Submodule.mem_inf.mp x.property.2).2
    (WithLp.linearEquiv 2 𝕜 (G × H₁)).symm.toLinearMap.comp
      ((𝒜.toFun.comp uA + ℬ.toFun.comp vB).prod (-ℬ.adjoint.toFun.comp uB + 𝒞.toFun.comp vC))

theorem blockSkewMatrix_domain (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (𝒞 : H₁ →ₗ.[𝕜] H₁) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).domain =
      ((𝒜.domain ⊓ ℬ.adjoint.domain).prod (ℬ.domain ⊓ 𝒞.domain)).comap
        (WithLp.linearEquiv 2 𝕜 (G × H₁)).toLinearMap := by rfl

@[simp, grind =]
theorem mem_blockSkewMatrix_domain_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    {x : WithLp 2 (G × H₁)} :
    x ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).domain ↔
      (x.fst ∈ 𝒜.domain ∧ x.fst ∈ ℬ.adjoint.domain) ∧
        (x.snd ∈ ℬ.domain ∧ x.snd ∈ 𝒞.domain) := by
  simp only [blockSkewMatrix_domain, Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_inf]
  rfl

theorem toLp_mem_blockSkewMatrix_domain_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} {u : G} {v : H₁} :
    WithLp.toLp 2 (u, v) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).domain ↔
      u ∈ 𝒜.domain ⊓ ℬ.adjoint.domain ∧ v ∈ ℬ.domain ⊓ 𝒞.domain := by
  simp only [blockSkewMatrix_domain, Submodule.mem_comap, Submodule.mem_prod]
  rfl

@[simp, grind =]
theorem blockSkewMatrix_apply_fst (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (𝒞 : H₁ →ₗ.[𝕜] H₁)
    (x : (blockSkewMatrix 𝒜 ℬ 𝒞).domain) :
    (blockSkewMatrix 𝒜 ℬ 𝒞 x).fst =
      𝒜 ⟨(x : WithLp 2 (G × H₁)).fst, (mem_blockSkewMatrix_domain_iff.mp x.property).1.1⟩ +
        ℬ ⟨(x : WithLp 2 (G × H₁)).snd, (mem_blockSkewMatrix_domain_iff.mp x.property).2.1⟩ := by
            rfl

@[simp, grind =]
theorem blockSkewMatrix_apply_snd (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (𝒞 : H₁ →ₗ.[𝕜] H₁)
    (x : (blockSkewMatrix 𝒜 ℬ 𝒞).domain) :
    (blockSkewMatrix 𝒜 ℬ 𝒞 x).snd =
      -ℬ.adjoint ⟨(x : WithLp 2 (G × H₁)).fst, (mem_blockSkewMatrix_domain_iff.mp x.property).1.2⟩ +
        𝒞 ⟨(x : WithLp 2 (G × H₁)).snd, (mem_blockSkewMatrix_domain_iff.mp x.property).2.2⟩ := by
            rfl

/-- Explicit structural characterization of `LinearPMap.blockSkewMatrix`. -/
theorem blockSkewMatrix_def (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (𝒞 : H₁ →ₗ.[𝕜] H₁) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).domain =
      ((𝒜.domain ⊓ ℬ.adjoint.domain).prod (ℬ.domain ⊓ 𝒞.domain)).comap
        (WithLp.linearEquiv 2 𝕜 (G × H₁)).toLinearMap ∧
    ∀ x : (blockSkewMatrix 𝒜 ℬ 𝒞).domain,
      blockSkewMatrix 𝒜 ℬ 𝒞 x = WithLp.toLp 2
        (𝒜 ⟨(x : WithLp 2 (G × H₁)).fst, (mem_blockSkewMatrix_domain_iff.mp x.property).1.1⟩ +
          ℬ ⟨(x : WithLp 2 (G × H₁)).snd, (mem_blockSkewMatrix_domain_iff.mp x.property).2.1⟩,
         -ℬ.adjoint ⟨(x : WithLp 2 (G × H₁)).fst,
             (mem_blockSkewMatrix_domain_iff.mp x.property).1.2⟩ +
          𝒞 ⟨(x : WithLp 2 (G × H₁)).snd, (mem_blockSkewMatrix_domain_iff.mp x.property).2.2⟩) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- Evaluation of `blockSkewMatrix 𝒜 ℬ 𝒞` on `WithLp.toLp 2 (u, v)`. -/
theorem blockSkewMatrix_apply_toLp {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    {u : G} {v : H₁} (huv : WithLp.toLp 2 (u, v) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).domain) :
    blockSkewMatrix 𝒜 ℬ 𝒞 ⟨WithLp.toLp 2 (u, v), huv⟩ =
      WithLp.toLp 2
        (𝒜 ⟨u, (mem_blockSkewMatrix_domain_iff.mp huv).1.1⟩ +
          ℬ ⟨v, (mem_blockSkewMatrix_domain_iff.mp huv).2.1⟩,
         -ℬ.adjoint ⟨u, (mem_blockSkewMatrix_domain_iff.mp huv).1.2⟩ +
          𝒞 ⟨v, (mem_blockSkewMatrix_domain_iff.mp huv).2.2⟩) := by rfl

/-- The Schur complement sum `𝒜 + E ∘ ℬ†` on domain `𝒜.domain ⊓ ℬ.adjoint.domain`, representing
$\mathcal{A} + \mathcal{B}\mathcal{C}^{-1}\mathcal{B}^*$ when `E = ℬ ∘ 𝒞⁻¹`. -/
@[expose]
def schurSum (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (E : H₁ →L[𝕜] G) : G →ₗ.[𝕜] G where
  domain := 𝒜.domain ⊓ ℬ.adjoint.domain
  toFun :=
    𝒜.toFun.comp (Submodule.inclusion inf_le_left) +
      E.toLinearMap.comp (ℬ.adjoint.toFun.comp (Submodule.inclusion inf_le_right))

@[simp, grind =]
theorem schurSum_domain (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (E : H₁ →L[𝕜] G) :
    (schurSum 𝒜 ℬ E).domain = 𝒜.domain ⊓ ℬ.adjoint.domain := rfl

theorem mem_schurSum_domain_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {E : H₁ →L[𝕜] G} {u : G} :
    u ∈ (schurSum 𝒜 ℬ E).domain ↔ u ∈ 𝒜.domain ∧ u ∈ ℬ.adjoint.domain := Submodule.mem_inf

@[simp, grind =]
theorem schurSum_apply (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (E : H₁ →L[𝕜] G)
    (u : (schurSum 𝒜 ℬ E).domain) :
    schurSum 𝒜 ℬ E u =
      𝒜 ⟨(u : G), (Submodule.mem_inf.mp u.property).1⟩ +
        E (ℬ.adjoint ⟨(u : G), (Submodule.mem_inf.mp u.property).2⟩) := rfl

/-- Explicit structural characterization of `LinearPMap.schurSum`. -/
theorem schurSum_def (𝒜 : G →ₗ.[𝕜] G) (ℬ : H₁ →ₗ.[𝕜] G) (E : H₁ →L[𝕜] G) :
    (schurSum 𝒜 ℬ E).domain = 𝒜.domain ⊓ ℬ.adjoint.domain ∧
      ∀ u : (schurSum 𝒜 ℬ E).domain,
        schurSum 𝒜 ℬ E u =
          𝒜 ⟨(u : G), (Submodule.mem_inf.mp u.property).1⟩ +
            E (ℬ.adjoint ⟨(u : G), (Submodule.mem_inf.mp u.property).2⟩) := ⟨rfl, fun _ ↦ rfl⟩

/-- When `0 ∈ 𝒞.continuousResolventSet` and `E (𝒞 v) = ℬ v` on `𝒞.domain`, `schurSum 𝒜 ℬ E` acts
directly as `𝒜 u + ℬ (-𝒞.resolvent 0 (ℬ† u))` on `D(𝒜) ∩ D(ℬ†)`. -/
theorem schurSum_apply_eq_add_apply_neg_resolvent {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    (u : (schurSum 𝒜 ℬ E).domain) :
    schurSum 𝒜 ℬ E u =
      𝒜 ⟨(u : G), (Submodule.mem_inf.mp u.property).1⟩ +
        ℬ ⟨-𝒞.resolvent 0 (ℬ.adjoint ⟨(u : G), (Submodule.mem_inf.mp u.property).2⟩),
          hCB_dom (neg_resolvent_zero_mem_domain hC_inv _)⟩ := by
  rw [schurSum_apply]
  let v₀ : 𝒞.domain :=
    ⟨-𝒞.resolvent 0 (ℬ.adjoint ⟨(u : G), (Submodule.mem_inf.mp u.property).2⟩),
      neg_resolvent_zero_mem_domain hC_inv _⟩
  have hCv₀ : 𝒞 v₀ = ℬ.adjoint ⟨(u : G), (Submodule.mem_inf.mp u.property).2⟩ :=
    apply_neg_resolvent_zero hC_inv _
  exact congrArg (𝒜 ⟨(u : G), (Submodule.mem_inf.mp u.property).1⟩ + ·)
    ((congrArg E hCv₀.symm).trans (hE v₀))

/-- **Exact pre-closure Frobenius–Schur factorization.** Under `0 ∈ 𝒞.continuousResolventSet`,
`𝒞.domain ≤ ℬ.domain`, `E ∘ 𝒞 = ℬ` on `𝒞.domain`, and `F = -𝒞.resolvent 0 ∘ ℬ†` on `D(ℬ†)`, the
block operator matrix `blockSkewMatrix 𝒜 ℬ 𝒞` equals the two-sided triangular transport
`((schurSum 𝒜 ℬ E).withLpProdMap 2 𝒞).arrowCongr (lowerBlockCLE F).symm.toLinearEquiv
(upperBlockCLE E).toLinearEquiv` with exact equality of operator domains and actions. -/
theorem blockSkewMatrix_eq_arrowCongr {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) :
    blockSkewMatrix 𝒜 ℬ 𝒞 =
      ((schurSum 𝒜 ℬ E).withLpProdMap 2 𝒞).arrowCongr
        (lowerBlockCLE F).symm.toLinearEquiv (upperBlockCLE E).toLinearEquiv := by
  have hFu_mem : ∀ {u : G} (hu : u ∈ ℬ.adjoint.domain), F u ∈ 𝒞.domain := fun {u} hu ↦ by
    rw [hF ⟨u, hu⟩]; exact neg_resolvent_zero_mem_domain hC_inv (ℬ.adjoint ⟨u, hu⟩)
  have hCFu : ∀ {u : G} (hu : u ∈ ℬ.adjoint.domain), 𝒞 ⟨F u, hFu_mem hu⟩ = ℬ.adjoint ⟨u, hu⟩ :=
    fun {u} hu ↦ by
      have hsub : (⟨F u, hFu_mem hu⟩ : 𝒞.domain) =
          ⟨-𝒞.resolvent 0 (ℬ.adjoint ⟨u, hu⟩), neg_resolvent_zero_mem_domain hC_inv _⟩ :=
        Subtype.ext (hF ⟨u, hu⟩)
      rw [hsub]; exact apply_neg_resolvent_zero hC_inv (ℬ.adjoint ⟨u, hu⟩)
  refine LinearPMap.ext ?_ fun x hxM hxR ↦ ?_
  · ext x
    simp only [mem_blockSkewMatrix_domain_iff, mem_arrowCongr_domain_iff,
      mem_withLpProdMap_domain, ContinuousLinearEquiv.toLinearEquiv_symm,
      LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
      lowerBlockCLE_apply_fst, lowerBlockCLE_apply_snd, schurSum_domain, Submodule.mem_inf]
    refine and_congr_right fun ⟨_, hu₂⟩ ↦ ?_
    refine ⟨fun ⟨_, hvC⟩ ↦ 𝒞.domain.add_mem (𝒞.domain.neg_mem (hFu_mem hu₂)) hvC, fun hwC ↦ ?_⟩
    have hvC : x.snd ∈ 𝒞.domain := by
      simpa only [add_neg_cancel_left] using 𝒞.domain.add_mem (hFu_mem hu₂) hwC
    exact ⟨hCB_dom hvC, hvC⟩
  · have hxM' := mem_blockSkewMatrix_domain_iff.mp hxM
    have hu₁ : x.fst ∈ 𝒜.domain := hxM'.1.1
    have hu₂ : x.fst ∈ ℬ.adjoint.domain := hxM'.1.2
    have hvB : x.snd ∈ ℬ.domain := hxM'.2.1
    have hvC : x.snd ∈ 𝒞.domain := hxM'.2.2
    have hwC : -F x.fst + x.snd ∈ 𝒞.domain :=
      (mem_withLpProdMap_domain.mp (mem_arrowCongr_domain_iff.mp hxR)).2
    have hCw : 𝒞 ⟨-F x.fst + x.snd, hwC⟩ = -ℬ.adjoint ⟨x.fst, hu₂⟩ + 𝒞 ⟨x.snd, hvC⟩ := by
      have hsplit : (⟨-F x.fst + x.snd, hwC⟩ : 𝒞.domain) =
          -⟨F x.fst, hFu_mem hu₂⟩ + ⟨x.snd, hvC⟩ := rfl
      rw [hsplit, map_add, map_neg, hCFu hu₂]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
    · rw [blockSkewMatrix_apply_fst, arrowCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        upperBlockCLE_apply_fst, withLpProdMap_apply_fst, withLpProdMap_apply_snd, schurSum_apply]
      change 𝒜 ⟨x.fst, hu₁⟩ + ℬ ⟨x.snd, hvB⟩ =
        (𝒜 ⟨x.fst, hu₁⟩ + E (ℬ.adjoint ⟨x.fst, hu₂⟩)) + E (𝒞 ⟨-F x.fst + x.snd, hwC⟩)
      rw [hCw, ContinuousLinearMap.map_add, ContinuousLinearMap.map_neg, hE ⟨x.snd, hvC⟩]; abel
    · rw [blockSkewMatrix_apply_snd, arrowCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        upperBlockCLE_apply_snd, withLpProdMap_apply_snd]
      exact hCw.symm

/-- **Frobenius–Schur closedness equivalence.** Under the Frobenius–Schur factorization hypotheses,
`blockSkewMatrix 𝒜 ℬ 𝒞` is closed if and only if the Schur complement sum `schurSum 𝒜 ℬ E` is
closed. -/
theorem isClosed_blockSkewMatrix_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosed ↔ (schurSum 𝒜 ℬ E).IsClosed := by
  rw [blockSkewMatrix_eq_arrowCongr hC_inv hCB_dom hE hF,
    isClosed_arrowCongr_iff (lowerBlockCLE F).symm (upperBlockCLE E),
    isClosed_withLpProdMap_iff_of_isClosed _ (isClosed_of_mem_continuousResolventSet hC_inv)]

/-- **Frobenius–Schur closability equivalence.** Under the Frobenius–Schur factorization hypotheses,
`blockSkewMatrix 𝒜 ℬ 𝒞` is closable if and only if the Schur complement sum `schurSum 𝒜 ℬ E` is
closable. -/
theorem isClosable_blockSkewMatrix_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u)) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosable ↔ (schurSum 𝒜 ℬ E).IsClosable := by
  rw [blockSkewMatrix_eq_arrowCongr hC_inv hCB_dom hE hF,
    isClosable_arrowCongr_iff (lowerBlockCLE F).symm (upperBlockCLE E),
    isClosable_withLpProdMap_iff_of_isClosed _ (isClosed_of_mem_continuousResolventSet hC_inv)]

/-- **Exact Frobenius–Schur closure factorization.** When `schurSum 𝒜 ℬ E` is closable, the closure
of `blockSkewMatrix 𝒜 ℬ 𝒞` factors as
`((schurSum 𝒜 ℬ E).closure.withLpProdMap 2 𝒞).arrowCongr (lowerBlockCLE F).symm.toLinearEquiv
(upperBlockCLE E).toLinearEquiv`. -/
theorem closure_blockSkewMatrix {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G} {𝒞 : H₁ →ₗ.[𝕜] H₁}
    (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet) (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hS : (schurSum 𝒜 ℬ E).IsClosable) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).closure =
      ((schurSum 𝒜 ℬ E).closure.withLpProdMap 2 𝒞).arrowCongr
        (lowerBlockCLE F).symm.toLinearEquiv (upperBlockCLE E).toLinearEquiv := by
  have hC_cl : 𝒞.IsClosed := isClosed_of_mem_continuousResolventSet hC_inv
  rw [blockSkewMatrix_eq_arrowCongr hC_inv hCB_dom hE hF,
    closure_arrowCongr (lowerBlockCLE F).symm (upperBlockCLE E),
    closure_withLpProdMap hS hC_cl.isClosable, hC_cl.closure_eq]

/-- Variant of `closure_blockSkewMatrix` taking `(blockSkewMatrix 𝒜 ℬ 𝒞).IsClosable` as hypothesis.
-/
theorem closure_blockSkewMatrix_of_isClosable {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet)
    (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hM : (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosable) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).closure =
      ((schurSum 𝒜 ℬ E).closure.withLpProdMap 2 𝒞).arrowCongr
        (lowerBlockCLE F).symm.toLinearEquiv (upperBlockCLE E).toLinearEquiv :=
  closure_blockSkewMatrix hC_inv hCB_dom hE hF
    ((isClosable_blockSkewMatrix_iff hC_inv hCB_dom hE hF).mp hM)

/-- **Coupled closure-domain formula (vector form).** When `schurSum 𝒜 ℬ E` is closable, a vector
`x : WithLp 2 (G × H₁)` lies in `(blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain` if and only if
`x.fst ∈ (schurSum 𝒜 ℬ E).closure.domain` and `-F x.fst + x.snd ∈ 𝒞.domain`. -/
theorem mem_closure_blockSkewMatrix_domain_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet)
    (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hS : (schurSum 𝒜 ℬ E).IsClosable) {x : WithLp 2 (G × H₁)} :
    x ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain ↔
      x.fst ∈ (schurSum 𝒜 ℬ E).closure.domain ∧ -F x.fst + x.snd ∈ 𝒞.domain := by
  rw [closure_blockSkewMatrix hC_inv hCB_dom hE hF hS, mem_arrowCongr_domain_iff,
    mem_withLpProdMap_domain]
  simp only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, lowerBlockCLE_apply_fst, lowerBlockCLE_apply_snd]

/-- **Coupled closure-domain formula (`WithLp.toLp 2` pair form).** When `schurSum 𝒜 ℬ E` is
closable, `WithLp.toLp 2 (u, v) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain` holds if and only if
`u ∈ (schurSum 𝒜 ℬ E).closure.domain` and `-F u + v ∈ 𝒞.domain`. -/
theorem toLp_mem_closure_blockSkewMatrix_domain_iff {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet)
    (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hS : (schurSum 𝒜 ℬ E).IsClosable) {u : G} {v : H₁} :
    WithLp.toLp 2 (u, v) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain ↔
      u ∈ (schurSum 𝒜 ℬ E).closure.domain ∧ -F u + v ∈ 𝒞.domain :=
  mem_closure_blockSkewMatrix_domain_iff hC_inv hCB_dom hE hF hS (x := WithLp.toLp 2 (u, v))

/-- **Explicit action formula for `(blockSkewMatrix 𝒜 ℬ 𝒞).closure`.** On the coupled closure
domain `u ∈ (schurSum 𝒜 ℬ E).closure.domain` and `-F u + v ∈ 𝒞.domain`,
`(blockSkewMatrix 𝒜 ℬ 𝒞).closure` evaluates to
`((schurSum 𝒜 ℬ E).closure u + E (𝒞 (-F u + v)), 𝒞 (-F u + v))`. -/
theorem closure_blockSkewMatrix_apply_toLp {𝒜 : G →ₗ.[𝕜] G} {ℬ : H₁ →ₗ.[𝕜] G}
    {𝒞 : H₁ →ₗ.[𝕜] H₁} (hC_inv : (0 : 𝕜) ∈ 𝒞.continuousResolventSet)
    (hCB_dom : 𝒞.domain ≤ ℬ.domain)
    {E : H₁ →L[𝕜] G} (hE : ∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : H₁), hCB_dom v.property⟩)
    {F : G →L[𝕜] H₁} (hF : ∀ u : ℬ.adjoint.domain, F (u : G) = -𝒞.resolvent 0 (ℬ.adjoint u))
    (hS : (schurSum 𝒜 ℬ E).IsClosable) {u : G} {v : H₁}
    (huv : WithLp.toLp 2 (u, v) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain)
    (hu : u ∈ (schurSum 𝒜 ℬ E).closure.domain :=
      (toLp_mem_closure_blockSkewMatrix_domain_iff hC_inv hCB_dom hE hF hS).mp huv |>.1)
    (hv : -F u + v ∈ 𝒞.domain :=
      (toLp_mem_closure_blockSkewMatrix_domain_iff hC_inv hCB_dom hE hF hS).mp huv |>.2) :
    (blockSkewMatrix 𝒜 ℬ 𝒞).closure ⟨WithLp.toLp 2 (u, v), huv⟩ =
      WithLp.toLp 2 ((schurSum 𝒜 ℬ E).closure ⟨u, hu⟩ + E (𝒞 ⟨-F u + v, hv⟩),
        𝒞 ⟨-F u + v, hv⟩) := by
  have heq := closure_blockSkewMatrix hC_inv hCB_dom hE hF hS
  have huv' : WithLp.toLp 2 (u, v) ∈
      (((schurSum 𝒜 ℬ E).closure.withLpProdMap 2 𝒞).arrowCongr
        (lowerBlockCLE F).symm.toLinearEquiv (upperBlockCLE E).toLinearEquiv).domain := heq ▸ huv
  have hval : (blockSkewMatrix 𝒜 ℬ 𝒞).closure ⟨WithLp.toLp 2 (u, v), huv⟩ =
      (((schurSum 𝒜 ℬ E).closure.withLpProdMap 2 𝒞).arrowCongr
        (lowerBlockCLE F).symm.toLinearEquiv (upperBlockCLE E).toLinearEquiv)
        ⟨WithLp.toLp 2 (u, v), huv'⟩ := heq.le.2 rfl
  rw [hval, arrowCongr_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
  · rw [upperBlockCLE_apply_fst, withLpProdMap_apply_fst, withLpProdMap_apply_snd]; rfl
  · rw [upperBlockCLE_apply_snd, withLpProdMap_apply_snd]; rfl

end BlockSkewMatrix

/-! ### 5. Concrete nontrivial witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section Witnesses

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

private theorem norm_half_pow_le_one (n : ℕ) : ‖((1 / 2 : ℂ) ^ n)‖ ≤ 1 := by
  rw [norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem memℓp_half_pow_mul (x : l2Nat) :
    Memℓp (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * x n) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  refine ((lp.memℓp x).summable hpos).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_half_pow_le_one n)

private def halfPowDiagCLM : l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (1 / 2 : ℂ) ^ n * x n, memℓp_half_pow_mul x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add _ (x n) (y n))
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ mul_left_comm _ c (x n)) }
    1 fun x ↦ by
      rw [one_mul]; refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
      change ‖(1 / 2 : ℂ) ^ n * x n‖ ≤ ‖x n‖
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_half_pow_le_one n)

private def twoPowDiagOp : l2Nat →ₗ.[ℂ] l2Nat :=
  MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ (2 : ℂ) ^ n)

private theorem isResolventAt_twoPowDiagOp_zero :
    IsResolventAt twoPowDiagOp 0 (-halfPowDiagCLM) where
  mem_domain y := by
    dsimp only [twoPowDiagOp]
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
    have heq : (fun i : ℕ ↦ (2 : ℂ) ^ i * ((-halfPowDiagCLM) y) i) = fun i ↦ -(y i) := by
      funext i
      rw [_root_.neg_apply, FunLike.coe_neg, Pi.neg_apply]
      change (2 : ℂ) ^ i * -((1 / 2 : ℂ) ^ i * y i) = -(y i)
      rw [mul_neg, ← mul_assoc, ← mul_pow]; norm_num
    rw [heq]; exact lp.memℓp (-y)
  smul_sub_apply y := by
    refine lp.ext (funext fun n ↦ ?_)
    dsimp only [twoPowDiagOp]
    rw [zero_smul, zero_sub, FunLike.coe_neg, Pi.neg_apply, MeasureTheory.lpDiagonalOp_apply]
    change -((2 : ℂ) ^ n * ((-halfPowDiagCLM) y) n) = y n
    rw [_root_.neg_apply, FunLike.coe_neg, Pi.neg_apply]
    change -((2 : ℂ) ^ n * -((1 / 2 : ℂ) ^ n * y n)) = y n
    rw [mul_neg, neg_neg, ← mul_assoc, ← mul_pow]; norm_num
  apply_smul_sub v := by
    rw [zero_smul, zero_sub, _root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
    refine lp.ext (funext fun n ↦ ?_)
    dsimp only [twoPowDiagOp]
    change (1 / 2 : ℂ) ^ n * ((2 : ℂ) ^ n * (v : l2Nat) n) = (v : l2Nat) n
    rw [← mul_assoc, ← mul_pow]; norm_num

private theorem zero_mem_continuousResolventSet_twoPowDiagOp :
    (0 : ℂ) ∈ twoPowDiagOp.continuousResolventSet :=
  isResolventAt_twoPowDiagOp_zero.mem_continuousResolventSet

private theorem isSelfAdjoint_twoPowDiagOp : IsSelfAdjoint twoPowDiagOp := by
  dsimp only [twoPowDiagOp]
  rw [MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff]
  intro n
  rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

private theorem memℓp_geomHalf : Memℓp (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  have heq : (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
      fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
    funext n
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [heq]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private def geomHalfSeq : l2Nat := ⟨fun n ↦ (1 / 2 : ℂ) ^ n, memℓp_geomHalf⟩

private theorem geomHalfSeq_notMem_twoPowDiagOp_domain : geomHalfSeq ∉ twoPowDiagOp.domain := by
  dsimp only [twoPowDiagOp]
  rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have heq : (fun n : ℕ ↦ ‖(2 : ℂ) ^ n * geomHalfSeq n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ : ℕ ↦ 1 := by
    funext n
    change ‖(2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n‖ ^ (2 : ℝ≥0∞).toReal = 1
    rw [← mul_pow]; norm_num
  rw [heq]; intro hsum
  exact absurd (tendsto_nhds_unique hsum.tendsto_atTop_zero tendsto_const_nhds) zero_ne_one

private theorem twoPowDiagOp_domain_ne_top : twoPowDiagOp.domain ≠ ⊤ := fun htop ↦
  geomHalfSeq_notMem_twoPowDiagOp_domain (htop ▸ Submodule.mem_top)

private theorem zero_toPMap_closure_eq_zero {S : Submodule ℂ l2Nat}
    (hdense : Dense (S : Set l2Nat)) :
    ((0 : l2Nat →ₗ[ℂ] l2Nat).toPMap S).IsClosable ∧
      ((0 : l2Nat →ₗ[ℂ] l2Nat).toPMap S).closure = (0 : l2Nat →ₗ.[ℂ] l2Nat) := by
  let Z₀ : l2Nat →ₗ.[ℂ] l2Nat := (0 : l2Nat →ₗ[ℂ] l2Nat).toPMap S
  have h0_cl : (0 : l2Nat →ₗ.[ℂ] l2Nat).IsClosed := by
    have hgraph : ((0 : l2Nat →ₗ.[ℂ] l2Nat).graph : Set (l2Nat × l2Nat)) =
        Prod.snd ⁻¹' ({0} : Set l2Nat) := by ext ⟨x, y⟩; simp [mem_graph_iff, eq_comm]
    rw [IsClosed, hgraph]; exact isClosed_singleton.preimage continuous_snd
  have hle : Z₀ ≤ (0 : l2Nat →ₗ.[ℂ] l2Nat) := ⟨fun _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ rfl⟩
  have hclos : Z₀.IsClosable := isClosable_iff_exists_closed_extension.mpr ⟨0, h0_cl, hle⟩
  have hcl_le : Z₀.closure ≤ (0 : l2Nat →ₗ.[ℂ] l2Nat) := by
    simpa only [h0_cl.closure_eq] using h0_cl.isClosable.closure_mono hle
  refine ⟨hclos, le_antisymm hcl_le ⟨fun u _ ↦ ?_, fun x y hxy ↦ (hcl_le.2 hxy.symm).symm⟩⟩
  let ι0 : l2Nat → l2Nat × l2Nat := fun v ↦ (v, 0)
  have hsub : (S : Set l2Nat) ⊆ ι0 ⁻¹' _root_.closure (Z₀.graph : Set (l2Nat × l2Nat)) :=
    fun v hv ↦ subset_closure (Z₀.mem_graph ⟨v, hv⟩)
  have hall := closure_minimal hsub
    (isClosed_closure.preimage (continuous_id.prodMk continuous_const))
    (by rw [hdense.closure_eq]; exact Set.mem_univ u)
  rw [Set.mem_preimage, ← Submodule.topologicalClosure_coe, hclos.graph_closure_eq_closure_graph]
    at hall
  exact mem_domain_of_mem_graph hall

/-- **Closed unbounded witness on `ℓ²(ℕ, ℂ)`.** Taking `𝒜 = 0` and
`ℬ = 𝒞 = lpDiagonalOp (n ↦ 2^n)` produces a genuinely unbounded `blockSkewMatrix`
(`𝒞.domain ≠ ⊤` and `(blockSkewMatrix 𝒜 ℬ 𝒞).domain ≠ ⊤`) that is closed because its Schur
complement sum equals the closed operator `𝒞`. -/
theorem exists_isClosed_blockSkewMatrix_unbounded_l2 :
    ∃ 𝒜 ℬ 𝒞 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Dense (ℬ.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ 𝒞.domain ≠ ⊤ ∧
      (0 : ℂ) ∈ 𝒞.continuousResolventSet ∧ 𝒞.domain ≤ ℬ.domain ∧
      (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosed ∧ (blockSkewMatrix 𝒜 ℬ 𝒞).domain ≠ ⊤ := by
  let E : l2Nat →L[ℂ] l2Nat := ContinuousLinearMap.id ℂ l2Nat
  let F : l2Nat →L[ℂ] l2Nat := ContinuousLinearMap.id ℂ l2Nat
  have hBj : twoPowDiagOp.adjoint = twoPowDiagOp := isSelfAdjoint_twoPowDiagOp
  have hE : ∀ v : twoPowDiagOp.domain, E (twoPowDiagOp v) =
      twoPowDiagOp ⟨(v : l2Nat), v.property⟩ :=
    fun _ ↦ rfl
  have hBj_dom : twoPowDiagOp.adjoint.domain = twoPowDiagOp.domain :=
    congrArg LinearPMap.domain hBj
  have hF : ∀ u : twoPowDiagOp.adjoint.domain,
      F (u : l2Nat) = -twoPowDiagOp.resolvent 0 (twoPowDiagOp.adjoint u) := fun u ↦ by
    have hu' : (u : l2Nat) ∈ twoPowDiagOp.domain := by rw [← hBj_dom]; exact u.property
    have hval : twoPowDiagOp.adjoint u = twoPowDiagOp ⟨(u : l2Nat), hu'⟩ := hBj.le.2 rfl
    rw [hval,
      neg_resolvent_zero_apply zero_mem_continuousResolventSet_twoPowDiagOp ⟨(u : l2Nat), hu'⟩]
    rfl
  have hschur : schurSum (0 : l2Nat →ₗ.[ℂ] l2Nat) twoPowDiagOp E = twoPowDiagOp := by
    refine LinearPMap.ext (by rw [schurSum_domain, zero_domain, top_inf_eq, hBj]) fun u hu₁ hu₂ ↦ ?_
    rw [schurSum_apply]
    change 0 + twoPowDiagOp.adjoint ⟨(u : l2Nat), (Submodule.mem_inf.mp hu₁).2⟩ =
      twoPowDiagOp ⟨(u : l2Nat), hu₂⟩
    rw [zero_add]; exact hBj.le.2 rfl
  refine ⟨0, twoPowDiagOp, twoPowDiagOp, MeasureTheory.lpDiagonalOp_denseDomain _,
    twoPowDiagOp_domain_ne_top, zero_mem_continuousResolventSet_twoPowDiagOp, le_rfl, ?_, ?_⟩
  · rw [isClosed_blockSkewMatrix_iff zero_mem_continuousResolventSet_twoPowDiagOp le_rfl hE hF,
      hschur]
    exact MeasureTheory.lpDiagonalOp_isClosed _
  · intro htop
    have hmem : WithLp.toLp 2 ((0 : l2Nat), geomHalfSeq) ∈
        (blockSkewMatrix (0 : l2Nat →ₗ.[ℂ] l2Nat) twoPowDiagOp twoPowDiagOp).domain :=
      htop ▸ Submodule.mem_top
    exact geomHalfSeq_notMem_twoPowDiagOp_domain (mem_blockSkewMatrix_domain_iff.mp hmem).2.2

/-- **Closable-but-not-closed coupled witness on `ℓ²(ℕ, ℂ)`.** Taking `𝒜 = -𝒞` and
`ℬ = 𝒞 = lpDiagonalOp (n ↦ 2^n)` cancels the unbounded Schur complement sum on the proper dense
domain `𝒞.domain`, making `blockSkewMatrix 𝒜 ℬ 𝒞` closable and not closed, with
`(schurSum 𝒜 ℬ E).closure.domain = ⊤` and a concrete vector `w ∉ 𝒞.domain` whose diagonal pair
`(w, w)` lies outside `(blockSkewMatrix 𝒜 ℬ 𝒞).domain` yet inside
`(blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain` by off-diagonal cancellation `-F w + w = 0 ∈ 𝒞.domain`. -/
theorem exists_isClosable_not_isClosed_blockSkewMatrix_coupled_l2 :
    ∃ (𝒜 ℬ 𝒞 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (E F : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (w : lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (ℬ.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ 𝒞.domain ≠ ⊤ ∧
      (0 : ℂ) ∈ 𝒞.continuousResolventSet ∧
      ∃ hCB : 𝒞.domain ≤ ℬ.domain,
        (∀ v : 𝒞.domain, E (𝒞 v) = ℬ ⟨(v : lp (fun _ : ℕ ↦ ℂ) 2), hCB v.property⟩) ∧
        (∀ u : ℬ.adjoint.domain, F (u : lp (fun _ : ℕ ↦ ℂ) 2) = -𝒞.resolvent 0 (ℬ.adjoint u)) ∧
        (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosable ∧ ¬ (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosed ∧
        (schurSum 𝒜 ℬ E).closure.domain = ⊤ ∧ w ∉ 𝒞.domain ∧
        WithLp.toLp 2 (w, w) ∉ (blockSkewMatrix 𝒜 ℬ 𝒞).domain ∧
        WithLp.toLp 2 (w, w) ∈ (blockSkewMatrix 𝒜 ℬ 𝒞).closure.domain := by
  let E : l2Nat →L[ℂ] l2Nat := ContinuousLinearMap.id ℂ l2Nat
  let F : l2Nat →L[ℂ] l2Nat := ContinuousLinearMap.id ℂ l2Nat
  have hBj : twoPowDiagOp.adjoint = twoPowDiagOp := isSelfAdjoint_twoPowDiagOp
  have hE : ∀ v : twoPowDiagOp.domain, E (twoPowDiagOp v) =
      twoPowDiagOp ⟨(v : l2Nat), v.property⟩ :=
    fun _ ↦ rfl
  have hBj_dom : twoPowDiagOp.adjoint.domain = twoPowDiagOp.domain :=
    congrArg LinearPMap.domain hBj
  have hF : ∀ u : twoPowDiagOp.adjoint.domain,
      F (u : l2Nat) = -twoPowDiagOp.resolvent 0 (twoPowDiagOp.adjoint u) := fun u ↦ by
    have hu' : (u : l2Nat) ∈ twoPowDiagOp.domain := by rw [← hBj_dom]; exact u.property
    have hval : twoPowDiagOp.adjoint u = twoPowDiagOp ⟨(u : l2Nat), hu'⟩ := hBj.le.2 rfl
    rw [hval,
      neg_resolvent_zero_apply zero_mem_continuousResolventSet_twoPowDiagOp ⟨(u : l2Nat), hu'⟩]
    rfl
  have hschur : schurSum (-twoPowDiagOp) twoPowDiagOp E =
      (0 : l2Nat →ₗ[ℂ] l2Nat).toPMap twoPowDiagOp.domain := by
    refine LinearPMap.ext
      (by rw [schurSum_domain, neg_domain, hBj, inf_idem, LinearMap.toPMap_domain])
      fun u hu₁ _ ↦ ?_
    rw [schurSum_apply]
    change -twoPowDiagOp ⟨(u : l2Nat), (Submodule.mem_inf.mp hu₁).1⟩ +
      twoPowDiagOp.adjoint ⟨(u : l2Nat), (Submodule.mem_inf.mp hu₁).2⟩ = 0
    have hadj : twoPowDiagOp.adjoint ⟨(u : l2Nat), (Submodule.mem_inf.mp hu₁).2⟩ =
        twoPowDiagOp ⟨(u : l2Nat), (Submodule.mem_inf.mp hu₁).1⟩ := hBj.le.2 rfl
    rw [hadj, neg_add_cancel]
  have hZ := zero_toPMap_closure_eq_zero
    (MeasureTheory.lpDiagonalOp_denseDomain (fun n : ℕ ↦ (2 : ℂ) ^ n))
  have hS_clos : (schurSum (-twoPowDiagOp) twoPowDiagOp E).IsClosable := by rw [hschur]; exact hZ.1
  have hS_cl_eq : (schurSum (-twoPowDiagOp) twoPowDiagOp E).closure = 0 := by
    rw [hschur]; exact hZ.2
  have hS_not_cl : ¬ (schurSum (-twoPowDiagOp) twoPowDiagOp E).IsClosed := fun hcl ↦
    twoPowDiagOp_domain_ne_top <| by
      simpa only [hschur, LinearMap.toPMap_domain, zero_domain] using
        congrArg LinearPMap.domain (hcl.closure_eq.symm.trans hS_cl_eq)
  refine ⟨-twoPowDiagOp, twoPowDiagOp, twoPowDiagOp, E, F, geomHalfSeq,
    MeasureTheory.lpDiagonalOp_denseDomain _, twoPowDiagOp_domain_ne_top,
    zero_mem_continuousResolventSet_twoPowDiagOp, le_rfl, hE, hF,
    (isClosable_blockSkewMatrix_iff zero_mem_continuousResolventSet_twoPowDiagOp
      le_rfl hE hF).mpr hS_clos,
    mt (isClosed_blockSkewMatrix_iff zero_mem_continuousResolventSet_twoPowDiagOp
      le_rfl hE hF).mp hS_not_cl,
    by rw [hS_cl_eq, zero_domain], geomHalfSeq_notMem_twoPowDiagOp_domain,
    fun hmem ↦ geomHalfSeq_notMem_twoPowDiagOp_domain (mem_blockSkewMatrix_domain_iff.mp hmem).2.2,
    ?_⟩
  rw [toLp_mem_closure_blockSkewMatrix_domain_iff zero_mem_continuousResolventSet_twoPowDiagOp
    le_rfl hE hF hS_clos, hS_cl_eq, zero_domain]
  refine ⟨Submodule.mem_top, ?_⟩
  change -geomHalfSeq + geomHalfSeq ∈ twoPowDiagOp.domain
  rw [neg_add_cancel]; exact twoPowDiagOp.domain.zero_mem

private def finSuppSubmoduleL2 : Submodule ℂ l2Nat where
  carrier := {x : l2Nat | (Function.support (x : ℕ → ℂ)).Finite}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, FunLike.coe_zero, Function.support_zero]; exact Set.finite_empty
  add_mem' hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [FunLike.coe_add]; exact (hx.union hy).subset (Function.support_add _ _)
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hx.subset fun n hn hxn ↦ hn (by simp [hxn])

private theorem dense_finSuppSubmoduleL2 : Dense (finSuppSubmoduleL2 : Set l2Nat) := fun f ↦ by
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f)
    (Filter.Eventually.of_forall fun s ↦ finSuppSubmoduleL2.sum_mem fun i _ ↦ ?_)
  change (Function.support (Pi.single (M := fun _ : ℕ ↦ ℂ) i (f i))).Finite
  refine (Set.finite_singleton i).subset fun j hj ↦ ?_
  by_contra hji
  exact hj (Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℂ) hji (f i))

private theorem finSuppSubmoduleL2_ne_top : finSuppSubmoduleL2 ≠ ⊤ := fun htop ↦ by
  have hmem : (Function.support (geomHalfSeq : ℕ → ℂ)).Finite :=
    (htop ▸ Submodule.mem_top : geomHalfSeq ∈ finSuppSubmoduleL2)
  have huniv : Function.support (geomHalfSeq : ℕ → ℂ) = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ pow_ne_zero n (by norm_num)
  exact Set.infinite_univ (huniv ▸ hmem)

/-- **Finitely-supported domain witness on `ℓ²(ℕ, ℂ)`.** Restricting `𝒜 = 0` to the proper dense
subspace of finitely supported sequences in `lp (fun _ : ℕ ↦ ℂ) 2` with `ℬ = 0` and `𝒞 = I`
yields a closable, non-closed `blockSkewMatrix` whose Schur complement sum is non-closed with
closure domain `⊤`. -/
theorem exists_isClosable_not_isClosed_blockSkewMatrix_finSupp_l2 :
    ∃ (𝒜 ℬ 𝒞 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (E : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (𝒜.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧ 𝒜.domain ≠ ⊤ ∧
      (0 : ℂ) ∈ 𝒞.continuousResolventSet ∧ ¬ (schurSum 𝒜 ℬ E).IsClosed ∧
      (schurSum 𝒜 ℬ E).closure.domain = ⊤ ∧
      (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosable ∧ ¬ (blockSkewMatrix 𝒜 ℬ 𝒞).IsClosed := by
  let 𝒜 : l2Nat →ₗ.[ℂ] l2Nat := (0 : l2Nat →ₗ[ℂ] l2Nat).toPMap finSuppSubmoduleL2
  let ℬ : l2Nat →ₗ.[ℂ] l2Nat := 0
  let idCLM : l2Nat →L[ℂ] l2Nat := ContinuousLinearMap.id ℂ l2Nat
  let 𝒞 : l2Nat →ₗ.[ℂ] l2Nat := (idCLM : l2Nat →ₗ[ℂ] l2Nat).toPMap ⊤
  have hC_res : IsResolventAt 𝒞 0 (-idCLM) :=
    { mem_domain := fun _ ↦ Submodule.mem_top
      smul_sub_apply := fun y ↦ by
        change (0 : ℂ) • (-idCLM) y - (-idCLM) y = y; simp [idCLM]
      apply_smul_sub := fun x ↦ by
        change (-idCLM) ((0 : ℂ) • (x : l2Nat) - (x : l2Nat)) = (x : l2Nat); simp [idCLM] }
  have hC_inv : (0 : ℂ) ∈ 𝒞.continuousResolventSet := hC_res.mem_continuousResolventSet
  have hBj_dom : ℬ.adjoint.domain = ⊤ := by
    ext u
    simp only [Submodule.mem_top, iff_true, mem_adjoint_domain_iff]
    have h0 : ((innerₛₗ ℂ u).comp ℬ.toFun : ℬ.domain → ℂ) = 0 := by
      ext x; change ⟪u, (0 : l2Nat →ₗ.[ℂ] l2Nat) x⟫_ℂ = 0; simp
    rw [h0]; exact continuous_zero
  have hBj_zero : ∀ u : ℬ.adjoint.domain, ℬ.adjoint u = 0 := fun u ↦ by
    have hdense0 : Dense (ℬ.domain : Set l2Nat) := by
      change Dense ((⊤ : Submodule ℂ l2Nat) : Set l2Nat); rw [Submodule.top_coe]; exact dense_univ
    exact adjoint_apply_eq hdense0 u fun x ↦ by
      change ⟪(0 : l2Nat), (x : l2Nat)⟫_ℂ = ⟪(u : l2Nat), (0 : l2Nat →ₗ.[ℂ] l2Nat) x⟫_ℂ; simp
  have hE : ∀ v : 𝒞.domain,
      (0 : l2Nat →L[ℂ] l2Nat) (𝒞 v) = ℬ ⟨(v : l2Nat), Submodule.mem_top⟩ := fun _ ↦ rfl
  have hF : ∀ u : ℬ.adjoint.domain,
      (0 : l2Nat →L[ℂ] l2Nat) (u : l2Nat) = -𝒞.resolvent 0 (ℬ.adjoint u) := fun u ↦ by
    rw [hBj_zero u]; simp
  have hschur : schurSum 𝒜 ℬ 0 = 𝒜 := by
    refine LinearPMap.ext (by rw [schurSum_domain, hBj_dom, inf_top_eq]) fun u hu₁ hu₂ ↦ ?_
    rw [schurSum_apply]; change (0 : l2Nat) + 0 = 0; simp
  have hZ := zero_toPMap_closure_eq_zero dense_finSuppSubmoduleL2
  have hS_clos : (schurSum 𝒜 ℬ 0).IsClosable := by rw [hschur]; exact hZ.1
  have hS_cl : (schurSum 𝒜 ℬ 0).closure = 0 := by rw [hschur]; exact hZ.2
  have hS_not_cl : ¬ (schurSum 𝒜 ℬ 0).IsClosed := fun hcl ↦
    finSuppSubmoduleL2_ne_top <| by
      have heq : 𝒜 = 0 := by simpa only [hschur] using hcl.closure_eq.symm.trans hS_cl
      exact congrArg LinearPMap.domain heq
  exact ⟨𝒜, ℬ, 𝒞, 0, dense_finSuppSubmoduleL2, finSuppSubmoduleL2_ne_top, hC_inv, hS_not_cl,
    by rw [hS_cl, zero_domain],
    (isClosable_blockSkewMatrix_iff hC_inv (fun _ _ ↦ Submodule.mem_top) hE hF).mpr hS_clos,
    mt (isClosed_blockSkewMatrix_iff hC_inv (fun _ _ ↦ Submodule.mem_top) hE hF).mp hS_not_cl⟩

end Witnesses

end LinearPMap

end

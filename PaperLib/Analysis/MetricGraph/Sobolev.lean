module

public import PaperLib.Analysis.MetricGraph.Gluing
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Sobolev and $L^2$ Spaces on Compact Metric Multigraphs

This module develops the real Hilbert spaces $L^2(\Gamma; \mathbb{R})$ and the mixed
Dirichlet/continuous Sobolev form domain $\mathcal{Q}_D(\Gamma) \subset \bigoplus_e H^1(0, \ell_e)$
on a rayless finite-edge metric multigraph `G : MetricGraph V BEdge Empty` with arbitrary Dirichlet
vertex set `D : Set V` (recovering the global continuous Sobolev space $H^1(\Gamma)$ at `D = ∅`):

1. **Edgewise $L^2$ Hilbert space (`MetricGraph.GraphL2`)**: total metric length `G.totalLen`,
   maximal reciprocal edge length `G.maxInvEdgeLen`, canonical $L^2$ direct sum `G.GraphL2`,
   embedding of edgewise continuous functions `G.graphL2OfContinuousOn`, inner-product and squared
   norm sum formulas, $L^1$ norm Cauchy--Schwarz bound, and infinite-dimensionality when
   `[Nonempty BEdge]`.
2. **Edgewise $H^1$ direct sum and mixed-Dirichlet Sobolev form domain (`MetricGraph.EdgeH1`,
   `MetricGraph.GraphH1`, `MetricGraph.FormDomain`)**: closed Hilbert submodule
   `G.formDomainSubmodule D` cut out by continuous endpoint traces matching at shared vertices and
   vanishing on `D`, continuous linear value and weak-derivative projections `FormDomain.toL2` and
   `FormDomain.toDerivL2`, continuous edge representatives `FormDomain.edgeRep`, continuous vertex
   evaluation `FormDomain.vertexVal`, global continuous graph representative
   `FormDomain.toPointFun`, uniform supremum norm `FormDomain.supNorm`, and squared-$L^2$ map
   `FormDomain.sqToL2`.
3. **Morrey $1/2$-Hölder continuity, trace interpolation, compactness, injectivity, and density**:
   edgewise fundamental theorem of calculus and $1/2$-Hölder Morrey estimate, quantitative Young
   $L^\infty$ trace interpolation, Arzelà--Ascoli uniform and weak subsequential compactness of
   bounded sequences in `G.FormDomain D`, compactness of `FormDomain.toL2` (`IsCompactOperator`),
   relative compactness of unit-ball squares in `G.GraphL2`, injectivity and dense range of
   `FormDomain.toL2`, infinite-dimensionality of `G.FormDomain D`, and explicit positive and
   negative witnesses on `segmentGraph 1`.

## Main declarations

- `MetricGraph.totalLen`, `MetricGraph.maxInvEdgeLen`, `MetricGraph.GraphL2`,
  `MetricGraph.graphL2OfContinuousOn`, `MetricGraph.inner_graphL2_eq_sum`,
  `MetricGraph.norm_sq_graphL2_eq_sum`, `MetricGraph.not_finiteDimensional_graphL2`
- `MetricGraph.EdgeH1`, `MetricGraph.GraphH1`, `MetricGraph.edgeH1RepMap`,
  `MetricGraph.graphH1ToL2`, `MetricGraph.graphH1ToDerivL2`,
  `MetricGraph.formDomainSubmodule`, `MetricGraph.FormDomain`
- `MetricGraph.FormDomain.toL2`, `MetricGraph.FormDomain.toDerivL2`,
  `MetricGraph.FormDomain.edgeRepMap`, `MetricGraph.FormDomain.edgeRep`,
  `MetricGraph.FormDomain.vertexValL`, `MetricGraph.FormDomain.vertexVal`,
  `MetricGraph.FormDomain.toPointFun`, `MetricGraph.FormDomain.supNorm`,
  `MetricGraph.FormDomain.sqToL2`
- `MetricGraph.FormDomain.abs_edgeRep_sub_le`, `MetricGraph.FormDomain.sq_supNorm_le`,
  `MetricGraph.FormDomain.exists_subseq_weak_and_uniform_tendsto`,
  `MetricGraph.FormDomain.isCompactOperator_toL2`,
  `MetricGraph.FormDomain.isCompact_closure_image_sqToL2_closedBall`,
  `MetricGraph.FormDomain.injective_toL2`, `MetricGraph.FormDomain.denseRange_toL2`,
  `MetricGraph.FormDomain.not_finiteDimensional`
- `MetricGraph.exists_segmentGraph_formDomain_witnesses`
-/

@[expose] public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Total length, maximal inverse edge length, and edgewise $L^2(\Gamma; \mathbb{R})$ -/

section GraphL2Basic

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Edgewise real $L^2$ Hilbert space $\bigoplus_{e \in \mathcal{E}_{\mathrm{b}}}^{\ell^2}
L^2(0, \ell_e; \mathbb{R})$ on a rayless metric multigraph `G`. -/
abbrev GraphL2 : Type _ :=
  PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))

/-- Every edge component `f e` of `f : G.GraphL2` is integrable on `(0, G.edgeLen e)`. -/
theorem integrableOn_graphL2 {G : MetricGraph V BEdge Empty} (f : G.GraphL2) (e : BEdge) :
    IntegrableOn (f e) (Ioo 0 (G.edgeLen e)) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  exact (Lp.memLp (f e)).integrable one_le_two

/-- A family of functions continuous on each closed interval `[0, G.edgeLen e]` belongs to
`L^2(0, G.edgeLen e)` on each bounded edge. -/
lemma memLp_two_of_continuousOn {G : MetricGraph V BEdge Empty} {f : BEdge → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) (e : BEdge) :
    MemLp (f e) 2 (volume.restrict (Ioo 0 (G.edgeLen e))) :=
  (hf e).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Canonical embedding into `G.GraphL2` of an edgewise family `f : BEdge → ℝ → ℝ` that is
continuous on each closed edge interval `[0, G.edgeLen e]`. -/
noncomputable def graphL2OfContinuousOn {f : BEdge → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) : G.GraphL2 :=
  WithLp.toLp 2 fun e ↦ (memLp_two_of_continuousOn hf e).toLp (f e)

lemma graphL2OfContinuousOn_def {f : BEdge → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) :
    G.graphL2OfContinuousOn hf =
      WithLp.toLp 2 fun e ↦ (memLp_two_of_continuousOn hf e).toLp (f e) := rfl

/-- On each open edge `(0, G.edgeLen e)`, `G.graphL2OfContinuousOn hf e` agrees almost everywhere
with `f e`. -/
theorem graphL2OfContinuousOn_ae_eq {G : MetricGraph V BEdge Empty} {f : BEdge → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) (e : BEdge) :
    (G.graphL2OfContinuousOn hf e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] f e :=
  (memLp_two_of_continuousOn hf e).coeFn_toLp

/-- On any rayless metric multigraph with at least one bounded edge, `G.GraphL2` is
infinite-dimensional. -/
theorem not_finiteDimensional_graphL2 [Nonempty BEdge] :
    ¬ FiniteDimensional ℝ G.GraphL2 := by
  obtain ⟨e₀⟩ := ‹Nonempty BEdge›
  intro hfin
  let proj : G.GraphL2 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e₀))) :=
    PiLp.projₗ 2 _ e₀
  have hrange : LinearMap.range proj = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
    classical
    exact ⟨PiLp.single 2 e₀ y, by simp [proj]⟩
  have : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e₀)))) :=
    proj.finiteDimensional_of_surjective hrange
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) isOpen_Ioo
    (nonempty_Ioo.mpr (G.edgeLen_pos e₀)) inferInstance

end GraphL2Basic

section GraphL2Fintype

variable {V BEdge : Type*} [Fintype BEdge] (G : MetricGraph V BEdge Empty)

/-- Total metric length $L = \sum_{e \in \mathcal{E}_{\mathrm{b}}} \ell_e$ of a finite-edge rayless
metric multigraph `G`. -/
noncomputable def totalLen : ℝ :=
  ∑ e : BEdge, G.edgeLen e

lemma totalLen_def : G.totalLen = ∑ e : BEdge, G.edgeLen e := rfl

lemma totalLen_nonneg : 0 ≤ G.totalLen :=
  Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e

/-- When `G` has at least one bounded edge, its total length `G.totalLen` is strictly positive. -/
theorem totalLen_pos [Nonempty BEdge] : 0 < G.totalLen :=
  Finset.sum_pos (fun e _ ↦ G.edgeLen_pos e) Finset.univ_nonempty

lemma edgeLen_le_totalLen (e : BEdge) : G.edgeLen e ≤ G.totalLen :=
  Finset.single_le_sum (fun e' _ ↦ G.edgeLen_nonneg e') (Finset.mem_univ e)

/-- Maximal reciprocal edge length $\max_{e \in \mathcal{E}_{\mathrm{b}}} \ell_e^{-1}$ on `G`
(`0` when `BEdge` is empty). -/
noncomputable def maxInvEdgeLen : ℝ :=
  if h : (Finset.univ : Finset BEdge).Nonempty then
    Finset.univ.sup' h fun e ↦ (G.edgeLen e)⁻¹
  else 0

lemma maxInvEdgeLen_def :
    G.maxInvEdgeLen =
      if h : (Finset.univ : Finset BEdge).Nonempty then
        Finset.univ.sup' h fun e ↦ (G.edgeLen e)⁻¹
      else 0 := rfl

lemma inv_edgeLen_le_maxInvEdgeLen (e : BEdge) :
    (G.edgeLen e)⁻¹ ≤ G.maxInvEdgeLen := by
  have hne : (Finset.univ : Finset BEdge).Nonempty := ⟨e, Finset.mem_univ e⟩
  rw [maxInvEdgeLen_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun e' ↦ (G.edgeLen e')⁻¹) (Finset.mem_univ e)

lemma maxInvEdgeLen_nonneg : 0 ≤ G.maxInvEdgeLen := by
  rw [maxInvEdgeLen_def]
  split_ifs with hne
  · obtain ⟨e, he⟩ := hne
    exact (inv_nonneg.2 (G.edgeLen_nonneg e)).trans
      (Finset.le_sup' (fun e' ↦ (G.edgeLen e')⁻¹) he)
  · exact le_rfl

/-- When `G` has at least one bounded edge, `G.maxInvEdgeLen` is strictly positive. -/
theorem maxInvEdgeLen_pos [Nonempty BEdge] : 0 < G.maxInvEdgeLen := by
  obtain ⟨e⟩ := ‹Nonempty BEdge›
  exact (inv_pos.2 (G.edgeLen_pos e)).trans_le (G.inv_edgeLen_le_maxInvEdgeLen e)

/-- On a finite-edge rayless metric multigraph, the inner product on `G.GraphL2` is the sum of
edgewise integrals over `(0, G.edgeLen e)`. -/
theorem inner_graphL2_eq_sum {G : MetricGraph V BEdge Empty} (f g : G.GraphL2) :
    ⟪f, g⟫_ℝ = ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * g e x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- On a finite-edge rayless metric multigraph, the squared norm on `G.GraphL2` is the sum of
edgewise integrals of squares over `(0, G.edgeLen e)`. -/
theorem norm_sq_graphL2_eq_sum {G : MetricGraph V BEdge Empty} (f : G.GraphL2) :
    ‖f‖ ^ 2 = ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (f e x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (f e)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Cauchy--Schwarz $L^1$ bound on `G.GraphL2`: the sum of edgewise $L^1$ norms of `q` is at most
`√(G.totalLen) * ‖q‖`. -/
theorem sum_integral_abs_le_sqrt_totalLen_mul_norm {G : MetricGraph V BEdge Empty}
    (q : G.GraphL2) :
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |q e x|) ≤ Real.sqrt G.totalLen * ‖q‖ := by
  have hedge (e : BEdge) :
      ∫ x in Ioo 0 (G.edgeLen e), |q e x| ≤ Real.sqrt (G.edgeLen e) * ‖q e‖ := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    have h := Lp.integral_norm_le_mul_norm (q e)
    simp only [Real.norm_eq_abs, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofNat] at h
    have hexp : (ENNReal.ofReal (G.edgeLen e) ^ (1 - 1 / (2 : ℝ))).toReal =
        Real.sqrt (G.edgeLen e) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (G.edgeLen_nonneg e), Real.sqrt_eq_rpow]
    rwa [hexp] at h
  calc
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |q e x|)
      ≤ ∑ e : BEdge, Real.sqrt (G.edgeLen e) * ‖q e‖ :=
        Finset.sum_le_sum fun e _ ↦ hedge e
    _ ≤ Real.sqrt (∑ e : BEdge, Real.sqrt (G.edgeLen e) ^ 2) *
          Real.sqrt (∑ e : BEdge, ‖q e‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Real.sqrt G.totalLen * ‖q‖ := by
        rw [show (∑ e : BEdge, Real.sqrt (G.edgeLen e) ^ 2) = G.totalLen from by
              rw [totalLen_def]; exact Finset.sum_congr rfl fun e _ ↦
                Real.sq_sqrt (G.edgeLen_nonneg e),
          ← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg q)]

/-- Uniform-to-$L^2$ norm bound: if `|f e x| ≤ M` on `[0, G.edgeLen e]` for every edge `e` (with
`0 ≤ M`), then `‖G.graphL2OfContinuousOn hf‖ ≤ √(G.totalLen) * M`. -/
theorem norm_graphL2OfContinuousOn_le {G : MetricGraph V BEdge Empty} {f : BEdge → ℝ → ℝ}
    (hf : ∀ e, ContinuousOn (f e) (Icc 0 (G.edgeLen e))) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ e, ∀ x ∈ Icc 0 (G.edgeLen e), |f e x| ≤ M) :
    ‖G.graphL2OfContinuousOn hf‖ ≤ Real.sqrt G.totalLen * M := by
  have hsq : ‖G.graphL2OfContinuousOn hf‖ ^ 2 ≤ (Real.sqrt G.totalLen * M) ^ 2 := by
    rw [norm_sq_graphL2_eq_sum, mul_pow, Real.sq_sqrt G.totalLen_nonneg, totalLen_def,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [integral_congr_ae ((G.graphL2OfContinuousOn_ae_eq hf e).mono fun _ h ↦ congrArg (· ^ 2) h)]
    have hle : ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e)), (f e x) ^ 2 ≤ M ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact sq_le_sq.mpr ((hbound e x (Ioo_subset_Icc_self hx)).trans_eq (abs_of_nonneg hM).symm)
    calc
      ∫ x in Ioo 0 (G.edgeLen e), (f e x) ^ 2
        ≤ ∫ _ in Ioo 0 (G.edgeLen e), M ^ 2 :=
          integral_mono_ae ((memLp_two_of_continuousOn hf e).integrable_sq)
            (integrableOn_const (by simp)) hle
      _ = G.edgeLen e * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
            max_eq_left (G.edgeLen_nonneg e)]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM)

end GraphL2Fintype

/-! ### 2. Edgewise $H^1$ direct sum and mixed-Dirichlet Sobolev form domain -/

section EdgeH1AndFormDomain

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty)

/-- Edgewise first-order real Sobolev Hilbert space $H^1(0, \ell_e) = W^{1,2}(0, \ell_e)$ on bounded
edge `e` of `G`. -/
abbrev EdgeH1 (e : BEdge) : Type :=
  TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2

/-- Ambient edgewise $H^1$ Hilbert direct sum $\bigoplus_{e \in \mathcal{E}_{\mathrm{b}}}^{\ell^2}
H^1(0, \ell_e)$ on a rayless metric multigraph `G`. -/
abbrev GraphH1 : Type _ :=
  PiLp 2 G.EdgeH1

/-- Continuous linear map from `G.EdgeH1 e` to the continuous functions on `[0, G.edgeLen e]`. -/
noncomputable def edgeH1RepMap (e : BEdge) : G.EdgeH1 e →L[ℝ] C(Icc 0 (G.edgeLen e), ℝ) :=
  TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)

lemma edgeH1RepMap_def (e : BEdge) :
    G.edgeH1RepMap e = TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) := rfl

/-- Evaluation of the continuous representative of `w : G.EdgeH1 e` along an incident half-edge at
vertex `v` (`0` for an outgoing edge, `G.edgeLen e` for an incoming edge). -/
noncomputable def halfEdgeTraceL {v : V} : G.IncidHalfEdge v → (G.GraphH1 →L[ℝ] ℝ)
  | .outEdge e _ =>
      (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ :
        Icc 0 (G.edgeLen e))).comp ((G.edgeH1RepMap e).comp
          (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e))
  | .inEdge e _ =>
      (ContinuousMap.evalCLM ℝ (⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ :
        Icc 0 (G.edgeLen e))).comp ((G.edgeH1RepMap e).comp
          (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e))
  | .ray r _ => r.elim

@[simp, grind =]
lemma halfEdgeTraceL_outEdge {G : MetricGraph V BEdge Empty} {v : V} (e : BEdge)
    (he : G.src e = v) (u : G.GraphH1) :
    G.halfEdgeTraceL (.outEdge e he) u =
      G.edgeH1RepMap e (u e) ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl

@[simp, grind =]
lemma halfEdgeTraceL_inEdge {G : MetricGraph V BEdge Empty} {v : V} (e : BEdge)
    (he : G.tgt e = v) (u : G.GraphH1) :
    G.halfEdgeTraceL (.inEdge e he) u =
      G.edgeH1RepMap e (u e) ⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl

/-- Closed Hilbert submodule $\mathcal{Q}_D(\Gamma) \le \bigoplus_e H^1(0, \ell_e)$ cut out by
vertex continuity across all incident half-edges at every vertex `v` and homogeneous Dirichlet
boundary conditions at every `v ∈ D`. -/
noncomputable def formDomainSubmodule (D : Set V) : Submodule ℝ G.GraphH1 :=
  (⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
      LinearMap.ker ((G.halfEdgeTraceL h₁ - G.halfEdgeTraceL h₂ : G.GraphH1 →L[ℝ] ℝ) :
        G.GraphH1 →ₗ[ℝ] ℝ)) ⊓
    (⨅ (v : V) (_ : v ∈ D) (h : G.IncidHalfEdge v),
      LinearMap.ker ((G.halfEdgeTraceL h : G.GraphH1 →L[ℝ] ℝ) : G.GraphH1 →ₗ[ℝ] ℝ))

lemma formDomainSubmodule_def (D : Set V) :
    G.formDomainSubmodule D =
      (⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
          LinearMap.ker ((G.halfEdgeTraceL h₁ - G.halfEdgeTraceL h₂ : G.GraphH1 →L[ℝ] ℝ) :
            G.GraphH1 →ₗ[ℝ] ℝ)) ⊓
        (⨅ (v : V) (_ : v ∈ D) (h : G.IncidHalfEdge v),
          LinearMap.ker ((G.halfEdgeTraceL h : G.GraphH1 →L[ℝ] ℝ) : G.GraphH1 →ₗ[ℝ] ℝ)) := rfl

/-- Characterization of membership in `G.formDomainSubmodule D` via half-edge trace agreement at
every vertex and vanishing on `D`. -/
@[simp, grind =]
theorem mem_formDomainSubmodule_iff {G : MetricGraph V BEdge Empty} {D : Set V} {u : G.GraphH1} :
    u ∈ G.formDomainSubmodule D ↔
      (∀ (v : V) (h₁ h₂ : G.IncidHalfEdge v),
        G.halfEdgeTraceL h₁ u = G.halfEdgeTraceL h₂ u) ∧
      (∀ v ∈ D, ∀ h : G.IncidHalfEdge v, G.halfEdgeTraceL h u = 0) := by
  simp [formDomainSubmodule_def, sub_eq_zero]

/-- The submodule `G.formDomainSubmodule D` is norm-closed in `G.GraphH1`. -/
theorem isClosed_formDomainSubmodule (D : Set V) :
    IsClosed (G.formDomainSubmodule D : Set G.GraphH1) := by
  rw [formDomainSubmodule_def, Submodule.coe_inf]
  refine IsClosed.inter ?_ ?_
  · simp_rw [Submodule.coe_iInf]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
      (G.halfEdgeTraceL h₁ - G.halfEdgeTraceL h₂).isClosed_ker
  · simp_rw [Submodule.coe_iInf]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun h ↦
      (G.halfEdgeTraceL h).isClosed_ker

/-- Mixed-Dirichlet Sobolev form domain $\mathcal{Q}_D(\Gamma)$ on a rayless metric multigraph `G`
with Dirichlet vertex set `D : Set V` (recovering $H^1(\Gamma)$ when `D = ∅`). -/
abbrev FormDomain (D : Set V) : Type _ :=
  G.formDomainSubmodule D

/-- `G.FormDomain D` is complete as a closed submodule of the complete space `G.GraphH1`. -/
instance instCompleteSpaceFormDomain (D : Set V) : CompleteSpace (G.FormDomain D) :=
  (G.isClosed_formDomainSubmodule D).completeSpace_coe

/-- Antitonicity of `G.formDomainSubmodule D` in the Dirichlet vertex set `D`. -/
theorem formDomainSubmodule_antitone {D₁ D₂ : Set V} (hD : D₁ ⊆ D₂) :
    G.formDomainSubmodule D₂ ≤ G.formDomainSubmodule D₁ := fun _ hu ↦ by
  rw [mem_formDomainSubmodule_iff] at hu ⊢
  exact ⟨hu.1, fun v hv h ↦ hu.2 v (hD hv) h⟩

/-- Continuous linear value projection $\bigoplus_e H^1(0, \ell_e) \to L^2(\Gamma; \mathbb{R})$. -/
noncomputable def graphH1ToL2 : G.GraphH1 →L[ℝ] G.GraphL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e ↦
      TauCeti.W1p.value.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e))

lemma graphH1ToL2_def :
    G.graphH1ToL2 =
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e ↦
          TauCeti.W1p.value.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e)) := rfl

@[simp, grind =]
lemma graphH1ToL2_apply {G : MetricGraph V BEdge Empty} (u : G.GraphH1) (e : BEdge) :
    G.graphH1ToL2 u e = TauCeti.W1p.value (u e) := by
  simp only [graphH1ToL2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply]
  rfl

/-- Continuous linear weak-derivative projection $\bigoplus_e H^1(0, \ell_e) \to
L^2(\Gamma; \mathbb{R})$. -/
noncomputable def graphH1ToDerivL2 : G.GraphH1 →L[ℝ] G.GraphL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e ↦
      TauCeti.W1p.gradient.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e))

lemma graphH1ToDerivL2_def :
    G.graphH1ToDerivL2 =
      (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e ↦
          TauCeti.W1p.gradient.comp (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e)) := rfl

@[simp, grind =]
lemma graphH1ToDerivL2_apply {G : MetricGraph V BEdge Empty} (u : G.GraphH1) (e : BEdge) :
    G.graphH1ToDerivL2 u e = TauCeti.W1p.gradient (u e) := by
  simp only [graphH1ToDerivL2_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply]
  rfl

end EdgeH1AndFormDomain

section GraphH1ProjectionsFintype

variable {V BEdge : Type*} [Fintype BEdge]

/-- Exact Hilbert graph-norm identity on `G.GraphH1`:
`‖u‖ ^ 2 = ‖G.graphH1ToL2 u‖ ^ 2 + ‖G.graphH1ToDerivL2 u‖ ^ 2`. -/
theorem norm_sq_graphH1_eq_add {G : MetricGraph V BEdge Empty} (u : G.GraphH1) :
    ‖u‖ ^ 2 = ‖G.graphH1ToL2 u‖ ^ 2 + ‖G.graphH1ToDerivL2 u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [graphH1ToL2_apply, graphH1ToDerivL2_apply]
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u e)

/-- Exact Hilbert inner-product identity on `G.GraphH1`:
`⟪u, w⟫_ℝ = ⟪G.graphH1ToL2 u, G.graphH1ToL2 w⟫_ℝ +
  ⟪G.graphH1ToDerivL2 u, G.graphH1ToDerivL2 w⟫_ℝ`. -/
theorem inner_graphH1_eq_add {G : MetricGraph V BEdge Empty} (u w : G.GraphH1) :
    ⟪u, w⟫_ℝ =
      ⟪G.graphH1ToL2 u, G.graphH1ToL2 w⟫_ℝ + ⟪G.graphH1ToDerivL2 u, G.graphH1ToDerivL2 w⟫_ℝ := by
  have h1 := norm_sq_graphH1_eq_add (u + w)
  have h2 := norm_sq_graphH1_eq_add u
  have h3 := norm_sq_graphH1_eq_add w
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  linarith

end GraphH1ProjectionsFintype

/-! ### 3. Continuous representatives, vertex traces, supremum norm, and squared $L^2$ map -/

namespace FormDomain

section BasicAPI

variable {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {D : Set V}

/-- Continuous linear inclusion $J : \mathcal{Q}_D(\Gamma) \to L^2(\Gamma; \mathbb{R})$. -/
noncomputable def toL2 : G.FormDomain D →L[ℝ] G.GraphL2 :=
  G.graphH1ToL2.comp (G.formDomainSubmodule D).subtypeL

lemma toL2_def :
    (toL2 (G := G) (D := D)) = G.graphH1ToL2.comp (G.formDomainSubmodule D).subtypeL := rfl

@[simp, grind =]
lemma toL2_apply (u : G.FormDomain D) (e : BEdge) :
    toL2 u e = TauCeti.W1p.value (u.val e) :=
  G.graphH1ToL2_apply u.val e

/-- Continuous linear weak-derivative map $\mathcal{Q}_D(\Gamma) \to L^2(\Gamma; \mathbb{R})$. -/
noncomputable def toDerivL2 : G.FormDomain D →L[ℝ] G.GraphL2 :=
  G.graphH1ToDerivL2.comp (G.formDomainSubmodule D).subtypeL

lemma toDerivL2_def :
    (toDerivL2 (G := G) (D := D)) =
      G.graphH1ToDerivL2.comp (G.formDomainSubmodule D).subtypeL := rfl

@[simp, grind =]
lemma toDerivL2_apply (u : G.FormDomain D) (e : BEdge) :
    toDerivL2 u e = TauCeti.W1p.gradient (u.val e) :=
  G.graphH1ToDerivL2_apply u.val e

/-- Continuous linear map from `G.FormDomain D` to `C([0, G.edgeLen e], ℝ)`. -/
noncomputable def edgeRepMap (e : BEdge) :
    G.FormDomain D →L[ℝ] C(Icc 0 (G.edgeLen e), ℝ) :=
  (G.edgeH1RepMap e).comp
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e).comp
      (G.formDomainSubmodule D).subtypeL)

lemma edgeRepMap_def (e : BEdge) :
    edgeRepMap (G := G) (D := D) e =
      (G.edgeH1RepMap e).comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.EdgeH1) e).comp
          (G.formDomainSubmodule D).subtypeL) := rfl

@[simp, grind =]
lemma edgeRepMap_apply (u : G.FormDomain D) (e : BEdge) :
    edgeRepMap e u = G.edgeH1RepMap e (u.val e) := rfl

/-- Continuous edge representative on `ℝ` (clamped outside `[0, G.edgeLen e]`) of
`u : G.FormDomain D` along bounded edge `e`. -/
noncomputable def edgeRep (u : G.FormDomain D) (e : BEdge) (x : ℝ) : ℝ :=
  edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x)

lemma edgeRep_def (u : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep u e x = edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := rfl

/-- `edgeRep u e` is continuous on all of `ℝ`. -/
theorem continuous_edgeRep (u : G.FormDomain D) (e : BEdge) :
    Continuous (edgeRep u e) :=
  (edgeRepMap e u).continuous.comp continuous_projIcc

lemma continuousOn_edgeRep (u : G.FormDomain D) (e : BEdge) :
    ContinuousOn (edgeRep u e) (Icc 0 (G.edgeLen e)) :=
  (continuous_edgeRep u e).continuousOn

@[simp, grind =]
lemma edgeRep_zero (e : BEdge) (x : ℝ) : edgeRep (0 : G.FormDomain D) e x = 0 := by
  simp [edgeRep_def]

@[simp, grind =]
lemma edgeRep_add (u w : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (u + w) e x = edgeRep u e x + edgeRep w e x := by simp [edgeRep_def]

@[simp, grind =]
lemma edgeRep_sub (u w : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (u - w) e x = edgeRep u e x - edgeRep w e x := by simp [edgeRep_def]

@[simp, grind =]
lemma edgeRep_neg (u : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (-u) e x = -edgeRep u e x := by simp [edgeRep_def]

@[simp, grind =]
lemma edgeRep_smul (c : ℝ) (u : G.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (c • u) e x = c * edgeRep u e x := by simp [edgeRep_def]

/-- `toL2 u e` agrees almost everywhere on `(0, G.edgeLen e)` with `edgeRep u e`. -/
theorem toL2_ae_eq_edgeRep (u : G.FormDomain D) (e : BEdge) :
    (toL2 u e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] edgeRep u e := by
  rw [toL2_apply]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.val e)

/-- Fundamental theorem of calculus along bounded edge `e` for `u : G.FormDomain D`:
for all `x, y ∈ [0, G.edgeLen e]`,
`edgeRep u e x - edgeRep u e y = ∫ t in y..x, (toDerivL2 u e) t`. -/
theorem edgeRep_sub_eq_intervalIntegral (u : G.FormDomain D) (e : BEdge)
    {x y : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) (hy : y ∈ Icc 0 (G.edgeLen e)) :
    edgeRep u e x - edgeRep u e y = ∫ t in y..x, (toDerivL2 u e) t := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (G.edgeLen_pos e)
    (u.val e) ⟨y, hy⟩ ⟨x, hx⟩
  simpa [edgeRep_def, edgeRepMap_apply, edgeH1RepMap_def, projIcc_of_mem (G.edgeLen_nonneg e) hx,
    projIcc_of_mem (G.edgeLen_nonneg e) hy, toDerivL2_apply] using h.symm

/-- Continuous linear vertex-evaluation functional on `G.FormDomain D` at vertex `v` (`0` when `v`
is an isolated vertex with no incident half-edges). -/
noncomputable def vertexValL (v : V) : G.FormDomain D →L[ℝ] ℝ :=
  @dite _ (Nonempty (G.IncidHalfEdge v)) (Classical.dec _)
    (fun h ↦ (G.halfEdgeTraceL (Classical.choice h)).comp (G.formDomainSubmodule D).subtypeL)
    (fun _ ↦ 0)

/-- Continuous vertex evaluation $u(v)$ for `u : G.FormDomain D` (`0` on isolated vertices). -/
noncomputable def vertexVal (u : G.FormDomain D) (v : V) : ℝ :=
  vertexValL v u

lemma vertexVal_def (u : G.FormDomain D) (v : V) : vertexVal u v = vertexValL v u := rfl

@[simp, grind =]
lemma vertexValL_apply (v : V) (u : G.FormDomain D) : vertexValL v u = vertexVal u v := rfl

/-- Along any incident half-edge `h : G.IncidHalfEdge v`, `vertexVal u v` equals the half-edge
trace `G.halfEdgeTraceL h u.1`. -/
theorem vertexVal_eq_halfEdgeTraceL (u : G.FormDomain D) {v : V} (h : G.IncidHalfEdge v) :
    vertexVal u v = G.halfEdgeTraceL h u.val := by
  have hne : Nonempty (G.IncidHalfEdge v) := ⟨h⟩
  rw [vertexVal_def, vertexValL, dite_eq_left_of_eq_true (eq_true hne)]
  exact (mem_formDomainSubmodule_iff.mp u.property).1 v (Classical.choice hne) h

/-- At the source endpoint of edge `e`, `edgeRep u e 0 = vertexVal u (G.src e)`. -/
@[simp, grind =]
theorem edgeRep_at_zero (u : G.FormDomain D) (e : BEdge) :
    edgeRep u e 0 = vertexVal u (G.src e) := by
  rw [vertexVal_eq_halfEdgeTraceL u (.outEdge e rfl), halfEdgeTraceL_outEdge]
  simp [edgeRep_def, projIcc_left]

/-- At the target endpoint of edge `e`, `edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e)`. -/
@[simp, grind =]
theorem edgeRep_at_edgeLen (u : G.FormDomain D) (e : BEdge) :
    edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e) := by
  rw [vertexVal_eq_halfEdgeTraceL u (.inEdge e rfl), halfEdgeTraceL_inEdge]
  simp [edgeRep_def, projIcc_right]

/-- Homogeneous Dirichlet condition: `vertexVal u v = 0` for every Dirichlet vertex `v ∈ D`. -/
@[simp, grind =]
theorem vertexVal_eq_zero_of_mem (u : G.FormDomain D) {v : V} (hv : v ∈ D) :
    vertexVal u v = 0 := by
  rw [vertexVal_def, vertexValL]
  split_ifs with hne
  · exact (mem_formDomainSubmodule_iff.mp u.property).2 v hv (Classical.choice hne)
  · rfl

/-- Global point-carrier representative $u : G.\mathrm{Point} \to \mathbb{R}$ assembled from
`vertexVal u` and `edgeRep u`. -/
noncomputable def toPointFun (u : G.FormDomain D) : G.Point → ℝ :=
  G.mkFun (vertexVal u) (edgeRep u) (fun r _ ↦ r.elim)

lemma toPointFun_def (u : G.FormDomain D) :
    toPointFun u = G.mkFun (vertexVal u) (edgeRep u) (fun r _ ↦ r.elim) := rfl

@[simp, grind =]
lemma toPointFun_vertex (u : G.FormDomain D) (v : V) :
    toPointFun u (.vertex v) = vertexVal u v := rfl

@[simp, grind =]
lemma toPointFun_edgeMap (u : G.FormDomain D) (e : BEdge) {t : ℝ}
    (ht : t ∈ Icc 0 (G.edgeLen e)) :
    toPointFun u (G.edgeMap e t) = edgeRep u e t :=
  G.mkFun_edgeMap (vertexVal u) (edgeRep u) (fun r _ ↦ r.elim) e
    (edgeRep_at_zero u e) (edgeRep_at_edgeLen u e) ht

/-- The squared function $u^2 \in L^2(\Gamma; \mathbb{R})$ associated to `u : G.FormDomain D`. -/
noncomputable def sqToL2 (u : G.FormDomain D) : G.GraphL2 :=
  G.graphL2OfContinuousOn (fun e ↦ (continuousOn_edgeRep u e).pow 2)

lemma sqToL2_def (u : G.FormDomain D) :
    sqToL2 u = G.graphL2OfContinuousOn (fun e ↦ (continuousOn_edgeRep u e).pow 2) := rfl

/-- On each open edge `(0, G.edgeLen e)`, `sqToL2 u e` agrees almost everywhere with
`(edgeRep u e) ^ 2`. -/
theorem sqToL2_ae_eq (u : G.FormDomain D) (e : BEdge) :
    (sqToL2 u e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] fun x ↦ (edgeRep u e x) ^ 2 :=
  G.graphL2OfContinuousOn_ae_eq (fun e' ↦ (continuousOn_edgeRep u e').pow 2) e

/-- `FormDomain.toL2` is injective: two form-domain elements with identical $L^2$ images agree
everywhere as Sobolev elements. -/
theorem injective_toL2 : Function.Injective (toL2 (G := G) (D := D)) := by
  intro u w h
  apply Subtype.ext
  apply PiLp.ext
  intro e
  apply TauCeti.W1p.ext_value
  simpa only [toL2_apply] using congrArg (fun f : G.GraphL2 ↦ f e) h

/-- **Morrey $1/2$-Hölder bound on each edge**: for all `x, y ∈ [0, G.edgeLen e]`,
`|edgeRep u e x - edgeRep u e y| ≤ √|x - y| * ‖toDerivL2 u e‖`. -/
theorem abs_edgeRep_sub_le (u : G.FormDomain D) (e : BEdge)
    {x y : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) (hy : y ∈ Icc 0 (G.edgeLen e)) :
    |edgeRep u e x - edgeRep u e y| ≤ Real.sqrt |x - y| * ‖toDerivL2 u e‖ := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm (edgeRep u e x), abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hle)
  rw [edgeRep_sub_eq_intervalIntegral u e hx hy, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, abs_of_nonneg (sub_nonneg.2 hle)]
  have hsub : Ioo y x ⊆ Ioo 0 (G.edgeLen e) := Ioo_subset_Ioo hy.1 hx.2
  have hmem : MemLp (toDerivL2 u e) 2 (volume.restrict (Ioo y x)) :=
    (Lp.memLp (toDerivL2 u e)).mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Ioo y x)) := Real.isFiniteMeasure_restrict_Ioo y x
  have hL1 := hmem.integral_norm_le_mul_eLpNorm one_le_two
  simp only [Real.norm_eq_abs, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofNat] at hL1
  have hexp : (ENNReal.ofReal (x - y) ^ (1 - 1 / (2 : ℝ))).toReal = Real.sqrt (x - y) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.2 hle), Real.sqrt_eq_rpow]
  have hmono : (eLpNorm (toDerivL2 u e) 2 (volume.restrict (Ioo y x))).toReal ≤
      ‖toDerivL2 u e‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  calc
    |∫ t in Ioo y x, (toDerivL2 u e) t|
      ≤ ∫ t in Ioo y x, |(toDerivL2 u e) t| := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (x - y) * (eLpNorm (toDerivL2 u e) 2 (volume.restrict (Ioo y x))).toReal := by
        rwa [hexp] at hL1
    _ ≤ Real.sqrt (x - y) * ‖toDerivL2 u e‖ :=
        mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg _)

/-- **Edgewise Young $L^\infty$ trace interpolation**: for every `η > 0`, bounded edge `e`,
and `x ∈ [0, G.edgeLen e]`,
`(edgeRep u e x)^2 ≤ η * ‖toDerivL2 u e‖^2 + ((G.edgeLen e)⁻¹ + η⁻¹) * ‖toL2 u e‖^2`. -/
theorem edgeRep_sq_le_young (u : G.FormDomain D) (e : BEdge) {η : ℝ} (hη : 0 < η)
    {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) :
    (edgeRep u e x) ^ 2 ≤
      η * ‖toDerivL2 u e‖ ^ 2 + ((G.edgeLen e)⁻¹ + η⁻¹) * ‖toL2 u e‖ ^ 2 := by
  have hlen : 0 < G.edgeLen e := G.edgeLen_pos e
  have hint_u : ∫ t in Ioo 0 (G.edgeLen e), (edgeRep u e t) ^ 2 = ‖toL2 u e‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (toL2 u e)]
    exact integral_congr_ae ((toL2_ae_eq_edgeRep u e).mono fun _ h ↦ by
      simp only [h, Real.norm_eq_abs, sq_abs])
  obtain ⟨y, hy, hymin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hlen.le) ((continuousOn_edgeRep u e).pow 2)
  have hy_sq : (edgeRep u e y) ^ 2 ≤ (G.edgeLen e)⁻¹ * ‖toL2 u e‖ ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀' hlen, ← hint_u]
    calc
      G.edgeLen e * (edgeRep u e y) ^ 2
        = ∫ _ in Ioo 0 (G.edgeLen e), (edgeRep u e y) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
              max_eq_left hlen.le]
      _ ≤ ∫ t in Ioo 0 (G.edgeLen e), (edgeRep u e t) ^ 2 :=
            integral_mono_ae (integrableOn_const (by simp))
              ((memLp_two_of_continuousOn (continuousOn_edgeRep u) e).integrable_sq)
              ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ hymin (Ioo_subset_Icc_self ht))
  have hdiff : (edgeRep u e x) ^ 2 - (edgeRep u e y) ^ 2 =
      2 * ∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t := by
    have hac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hlen (u.val e)
    have hderiv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hlen (u.val e)
    have hsub_uIcc : uIcc y x ⊆ uIcc 0 (G.edgeLen e) :=
      uIcc_subset_uIcc (by rwa [uIcc_of_le hlen.le]) (by rwa [uIcc_of_le hlen.le])
    have hac_sub : AbsolutelyContinuousOnInterval (edgeRep u e) y x := hac.mono hsub_uIcc
    have hderiv_sub : ∀ᵐ t, t ∈ uIoc y x → HasDerivAt (edgeRep u e) ((toDerivL2 u e) t) t := by
      filter_upwards [hderiv] with t ht htmem
      have hsub_uIoc : uIoc y x ⊆ uIoc 0 (G.edgeLen e) := by
        rw [uIoc, uIoc_of_le hlen.le]
        exact Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2)
      rw [toDerivL2_apply]
      exact ht (hsub_uIoc htmem)
    have hmul := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hac_sub hac_sub hderiv_sub hderiv_sub
    have hcomm : ∫ t in y..x, (toDerivL2 u e) t * edgeRep u e t =
        ∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    rw [hcomm] at hmul
    linarith [sq (edgeRep u e x), sq (edgeRep u e y)]
  have habs_int : |∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t| ≤
      ‖toL2 u e‖ * ‖toDerivL2 u e‖ := by
    have h1 : |∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t| ≤
        ∫ t in uIoo y x, |edgeRep u e t| * |(toDerivL2 u e) t| := by
      have hab : |∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t| ≤
          ∫ t in uIoc y x, |edgeRep u e t * (toDerivL2 u e) t| := by
        rcases le_total y x with hle | hle
        · rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
          exact abs_integral_le_integral_abs
        · rw [intervalIntegral.integral_of_ge hle, abs_neg, uIoc_of_ge hle]
          exact abs_integral_le_integral_abs
      refine hab.trans_eq ?_
      rw [uIoc, uIoo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ abs_mul _ _
    have hsub : uIoo y x ⊆ Ioo 0 (G.edgeLen e) :=
      Ioo_subset_Ioo (le_min hy.1 hx.1) (max_le hy.2 hx.2)
    have hint_all : IntegrableOn (fun t ↦ |edgeRep u e t| * |(toDerivL2 u e) t|)
        (Ioo 0 (G.edgeLen e)) volume :=
      (memLp_two_of_continuousOn (continuousOn_edgeRep u) e).abs.integrable_mul
        (Lp.memLp (toDerivL2 u e)).abs
    have h2 := setIntegral_mono_set hint_all
      (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hsub.eventuallySubset
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioo 0 (G.edgeLen e)))
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun t ↦ abs_nonneg (edgeRep u e t))
      (Eventually.of_forall fun t ↦ abs_nonneg ((toDerivL2 u e) t))
      (by
        rw [ENNReal.ofReal_ofNat]
        exact (memLp_two_of_continuousOn (continuousOn_edgeRep u) e).abs)
      (by rw [ENNReal.ofReal_ofNat]; exact (Lp.memLp (toDerivL2 u e)).abs)
    have hL2_u : (∫ t in Ioo 0 (G.edgeLen e), |edgeRep u e t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ‖toL2 u e‖ := by
      have : ∫ t in Ioo 0 (G.edgeLen e), |edgeRep u e t| ^ (2 : ℝ) = ‖toL2 u e‖ ^ 2 := by
        rw [← hint_u]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          simp only [Real.rpow_two, sq_abs])
      rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    have hL2_d : (∫ t in Ioo 0 (G.edgeLen e), |(toDerivL2 u e) t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ‖toDerivL2 u e‖ := by
      have : ∫ t in Ioo 0 (G.edgeLen e), |(toDerivL2 u e) t| ^ (2 : ℝ) = ‖toDerivL2 u e‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (toDerivL2 u e)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          simp only [Real.norm_eq_abs, Real.rpow_two])
      rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    rw [hL2_u, hL2_d] at hcs
    exact (h1.trans h2).trans hcs
  have hyoung : 2 * (‖toL2 u e‖ * ‖toDerivL2 u e‖) ≤
      η * ‖toDerivL2 u e‖ ^ 2 + η⁻¹ * ‖toL2 u e‖ ^ 2 := by
    have h1 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
    have h2 : ((Real.sqrt η)⁻¹) ^ 2 = η⁻¹ := by rw [inv_pow, h1]
    have h3 : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hη).ne'
    have hsq : 0 ≤ (Real.sqrt η * ‖toDerivL2 u e‖ - (Real.sqrt η)⁻¹ * ‖toL2 u e‖) ^ 2 :=
      sq_nonneg _
    have hexp : (Real.sqrt η * ‖toDerivL2 u e‖ - (Real.sqrt η)⁻¹ * ‖toL2 u e‖) ^ 2 =
        η * ‖toDerivL2 u e‖ ^ 2 + η⁻¹ * ‖toL2 u e‖ ^ 2 - 2 * (‖toL2 u e‖ * ‖toDerivL2 u e‖) := by
      linear_combination ‖toDerivL2 u e‖ ^ 2 * h1 + ‖toL2 u e‖ ^ 2 * h2 -
        2 * ‖toDerivL2 u e‖ * ‖toL2 u e‖ * h3
    linarith
  linarith [le_abs_self (∫ t in y..x, edgeRep u e t * (toDerivL2 u e) t)]

end BasicAPI

section FintypeAPI

variable {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V}

/-- Exact Hilbert norm identity on `G.FormDomain D`:
`‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2`. -/
theorem norm_sq_eq_add (u : G.FormDomain D) :
    ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2 :=
  norm_sq_graphH1_eq_add u.val

/-- Exact Hilbert inner-product identity on `G.FormDomain D`:
`⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ`. -/
theorem inner_eq_add (u w : G.FormDomain D) :
    ⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ :=
  inner_graphH1_eq_add u.val w.val

lemma norm_toL2_le (u : G.FormDomain D) : ‖toL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toDerivL2 u‖]) (norm_nonneg u)

lemma norm_toDerivL2_le (u : G.FormDomain D) : ‖toDerivL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toL2 u‖]) (norm_nonneg u)

/-- Uniform supremum norm $\|u\|_{C(\Gamma)} = \max_e \|u_e\|_\infty$ on `G.FormDomain D`
(`0` when `BEdge` is empty). -/
noncomputable def supNorm (u : G.FormDomain D) : ℝ :=
  if h : (Finset.univ : Finset BEdge).Nonempty then
    Finset.univ.sup' h fun e ↦ ‖edgeRepMap e u‖
  else 0

lemma supNorm_def (u : G.FormDomain D) :
    supNorm u =
      if h : (Finset.univ : Finset BEdge).Nonempty then
        Finset.univ.sup' h fun e ↦ ‖edgeRepMap e u‖
      else 0 := rfl

lemma supNorm_nonneg (u : G.FormDomain D) : 0 ≤ supNorm u := by
  rw [supNorm_def]
  split_ifs with hne
  · obtain ⟨e, he⟩ := hne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun e' ↦ ‖edgeRepMap e' u‖) he)
  · exact le_rfl

lemma norm_edgeRepMap_le_supNorm (u : G.FormDomain D) (e : BEdge) :
    ‖edgeRepMap e u‖ ≤ supNorm u := by
  have hne : (Finset.univ : Finset BEdge).Nonempty := ⟨e, Finset.mem_univ e⟩
  rw [supNorm_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun e' ↦ ‖edgeRepMap e' u‖) (Finset.mem_univ e)

lemma supNorm_le_iff {u : G.FormDomain D} {C : ℝ} (hC : 0 ≤ C) :
    supNorm u ≤ C ↔ ∀ e : BEdge, ∀ x ∈ Icc 0 (G.edgeLen e), |edgeRep u e x| ≤ C := by
  constructor
  · intro h e x hx
    have h1 := (edgeRepMap e u).norm_coe_le_norm ⟨x, hx⟩
    rw [Real.norm_eq_abs] at h1
    simpa [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) hx] using
      h1.trans ((norm_edgeRepMap_le_supNorm u e).trans h)
  · intro h
    rw [supNorm_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun e _ ↦ (ContinuousMap.norm_le _ hC).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs]
      simpa [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) t.property] using h e t.val t.property
    · exact hC

@[simp, grind =]
lemma supNorm_zero : supNorm (0 : G.FormDomain D) = 0 :=
  le_antisymm ((supNorm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (supNorm_nonneg _)

/-- Pointwise edge bound `|edgeRep u e x| ≤ supNorm u` for all `x ∈ [0, G.edgeLen e]`. -/
theorem abs_edgeRep_le_supNorm (u : G.FormDomain D) (e : BEdge)
    {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) :
    |edgeRep u e x| ≤ supNorm u :=
  (supNorm_le_iff (supNorm_nonneg u)).mp le_rfl e x hx

/-- Pointwise vertex bound `|vertexVal u v| ≤ supNorm u` for every vertex `v`. -/
theorem abs_vertexVal_le_supNorm (u : G.FormDomain D) (v : V) :
    |vertexVal u v| ≤ supNorm u := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · rcases Classical.choice hne with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r, _⟩
    · have h0 := abs_edgeRep_le_supNorm u e (left_mem_Icc.mpr (G.edgeLen_nonneg e))
      rwa [edgeRep_at_zero, he] at h0
    · have h1 := abs_edgeRep_le_supNorm u e (right_mem_Icc.mpr (G.edgeLen_nonneg e))
      rwa [edgeRep_at_edgeLen, he] at h1
    · exact r.elim
  · rw [vertexVal_def, vertexValL, dite_eq_right_of_eq_false (eq_false hne)]
    simpa using supNorm_nonneg u

lemma supNorm_add_le (u w : G.FormDomain D) :
    supNorm (u + w) ≤ supNorm u + supNorm w :=
  (supNorm_le_iff (add_nonneg (supNorm_nonneg u) (supNorm_nonneg w))).mpr fun e x hx ↦ by
    rw [edgeRep_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_edgeRep_le_supNorm u e hx)
      (abs_edgeRep_le_supNorm w e hx))

lemma supNorm_sub_comm (u w : G.FormDomain D) :
    supNorm (u - w) = supNorm (w - u) :=
  le_antisymm
    ((supNorm_le_iff (supNorm_nonneg _)).mpr fun e x hx ↦ by
      rw [edgeRep_sub, abs_sub_comm, ← edgeRep_sub]; exact abs_edgeRep_le_supNorm _ e hx)
    ((supNorm_le_iff (supNorm_nonneg _)).mpr fun e x hx ↦ by
      rw [edgeRep_sub, abs_sub_comm, ← edgeRep_sub]; exact abs_edgeRep_le_supNorm _ e hx)

lemma supNorm_smul (c : ℝ) (u : G.FormDomain D) :
    supNorm (c • u) = |c| * supNorm u := by
  apply le_antisymm
  · refine (supNorm_le_iff (mul_nonneg (abs_nonneg c) (supNorm_nonneg u))).mpr fun e x hx ↦ ?_
    rw [edgeRep_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_edgeRep_le_supNorm u e hx) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
    · rw [← hc0, zero_mul]; exact supNorm_nonneg _
    · rw [← le_div_iff₀' hcpos, supNorm_le_iff (div_nonneg (supNorm_nonneg _) hcpos.le)]
      intro e x hx
      rw [le_div_iff₀' hcpos, ← abs_mul, ← edgeRep_smul]
      exact abs_edgeRep_le_supNorm (c • u) e hx

/-- **Quantitative $L^\infty$ trace / Gagliardo--Nirenberg interpolation inequality**:
for every `η > 0` and `u : G.FormDomain D`,
`(supNorm u) ^ 2 ≤ η * ‖toDerivL2 u‖ ^ 2 + (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2`. -/
theorem sq_supNorm_le (u : G.FormDomain D) {η : ℝ} (hη : 0 < η) :
    (supNorm u) ^ 2 ≤
      η * ‖toDerivL2 u‖ ^ 2 + (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2 := by
  have hrhs : 0 ≤ η * ‖toDerivL2 u‖ ^ 2 + (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2 :=
    add_nonneg (mul_nonneg hη.le (sq_nonneg _))
      (mul_nonneg (add_nonneg G.maxInvEdgeLen_nonneg (inv_nonneg.2 hη.le)) (sq_nonneg _))
  have hsup : supNorm u ≤ Real.sqrt (η * ‖toDerivL2 u‖ ^ 2 +
      (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2) := by
    rw [supNorm_le_iff (Real.sqrt_nonneg _)]
    intro e x hx
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt hrhs]
    have h2 : ‖toDerivL2 u e‖ ^ 2 ≤ ‖toDerivL2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun e' _ ↦ sq_nonneg ‖toDerivL2 u e'‖) (Finset.mem_univ e)
    have h3 : ‖toL2 u e‖ ^ 2 ≤ ‖toL2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun e' _ ↦ sq_nonneg ‖toL2 u e'‖) (Finset.mem_univ e)
    refine (edgeRep_sq_le_young u e hη hx).trans (add_le_add (mul_le_mul_of_nonneg_left h2 hη.le)
      (mul_le_mul ?_ h3 (sq_nonneg _) (add_nonneg G.maxInvEdgeLen_nonneg (inv_nonneg.2 hη.le))))
    gcongr
    exact G.inv_edgeLen_le_maxInvEdgeLen e
  calc
    (supNorm u) ^ 2
      ≤ (Real.sqrt (η * ‖toDerivL2 u‖ ^ 2 +
          (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (supNorm_nonneg u) hsup 2
    _ = η * ‖toDerivL2 u‖ ^ 2 + (G.maxInvEdgeLen + η⁻¹) * ‖toL2 u‖ ^ 2 :=
        Real.sq_sqrt hrhs

/-- Explicit linear uniform bound `supNorm u ≤ √(G.maxInvEdgeLen + 1) * ‖u‖` obtained by setting
`η = 1` in `sq_supNorm_le`. -/
theorem supNorm_le_mul_norm (u : G.FormDomain D) :
    supNorm u ≤ Real.sqrt (G.maxInvEdgeLen + 1) * ‖u‖ := by
  have h1 := sq_supNorm_le u zero_lt_one
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  rw [mul_pow, Real.sq_sqrt (by linarith [G.maxInvEdgeLen_nonneg]), norm_sq_eq_add]
  nlinarith [G.maxInvEdgeLen_nonneg, sq_nonneg ‖toDerivL2 u‖, sq_nonneg ‖toL2 u‖]

/-- Uniform-to-$L^2$ norm bound on `G.FormDomain D`:
`‖toL2 u‖ ≤ √(G.totalLen) * supNorm u`. -/
theorem norm_toL2_le_sqrt_totalLen_mul_supNorm (u : G.FormDomain D) :
    ‖toL2 u‖ ≤ Real.sqrt G.totalLen * supNorm u := by
  have heq : toL2 u = G.graphL2OfContinuousOn (continuousOn_edgeRep u) := by
    ext e
    exact (toL2_ae_eq_edgeRep u e).trans
      (G.graphL2OfContinuousOn_ae_eq (continuousOn_edgeRep u) e).symm
  rw [heq]
  exact norm_graphL2OfContinuousOn_le (continuousOn_edgeRep u) (supNorm_nonneg u)
    fun e x hx ↦ abs_edgeRep_le_supNorm u e hx

/-- Pairing any `q : G.GraphL2` with `sqToL2 u` equals the edgewise sum
`∑ e, ∫ x in Ioo 0 (G.edgeLen e), q e x * (edgeRep u e x) ^ 2`. -/
theorem inner_sqToL2_eq_sum (q : G.GraphL2) (u : G.FormDomain D) :
    ⟪q, sqToL2 u⟫_ℝ = ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), q e x * (edgeRep u e x) ^ 2 := by
  rw [inner_graphL2_eq_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    integral_congr_ae ((sqToL2_ae_eq u e).mono fun _ hx ↦ by simp only [hx])

/-- Quantitative Lipschitz-like estimate for `sqToL2` in terms of `supNorm`:
`‖sqToL2 u - sqToL2 w‖ ≤ √(G.totalLen) * (supNorm u + supNorm w) * supNorm (u - w)`. -/
theorem norm_sqToL2_sub_le (u w : G.FormDomain D) :
    ‖sqToL2 u - sqToL2 w‖ ≤
      Real.sqrt G.totalLen * (supNorm u + supNorm w) * supNorm (u - w) := by
  have hf : ∀ e, ContinuousOn (fun x ↦ (edgeRep u e x) ^ 2 - (edgeRep w e x) ^ 2)
      (Icc 0 (G.edgeLen e)) :=
    fun e ↦ ((continuousOn_edgeRep u e).pow 2).sub ((continuousOn_edgeRep w e).pow 2)
  have heq : sqToL2 u - sqToL2 w = G.graphL2OfContinuousOn hf := by
    ext e
    filter_upwards [Lp.coeFn_sub (sqToL2 u e) (sqToL2 w e), sqToL2_ae_eq u e, sqToL2_ae_eq w e,
      G.graphL2OfContinuousOn_ae_eq hf e] with x hsub hu hw hdiff
    change (sqToL2 u e - sqToL2 w e) x = _
    rw [hsub, Pi.sub_apply, hu, hw, hdiff]
  rw [heq, mul_assoc]
  refine norm_graphL2OfContinuousOn_le hf
    (mul_nonneg (add_nonneg (supNorm_nonneg u) (supNorm_nonneg w)) (supNorm_nonneg (u - w)))
    fun e x hx ↦ ?_
  have hfac : (edgeRep u e x) ^ 2 - (edgeRep w e x) ^ 2 =
      (edgeRep u e x + edgeRep w e x) * (edgeRep u e x - edgeRep w e x) := by ring
  rw [hfac, abs_mul, ← edgeRep_sub]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (abs_edgeRep_le_supNorm u e hx)
    (abs_edgeRep_le_supNorm w e hx))) (abs_edgeRep_le_supNorm (u - w) e hx) (abs_nonneg _)
    (add_nonneg (supNorm_nonneg u) (supNorm_nonneg w))

/-! ### 4. Rellich--Kondrachov compactness, compact squares, density, and witnesses -/

/-- **Subsequential weak $H^1$ and uniform $C(\Gamma)$ compactness**: every bounded sequence
`(u n)` in `G.FormDomain D` admits a strictly increasing subsequence `φ` and a limit
`v : G.FormDomain D` such that `u (φ n) ⇀ v` weakly in `G.FormDomain D`,
`supNorm (u (φ n) - v) → 0` (uniform convergence on every closed edge), and
`toL2 (u (φ n)) → toL2 v` strongly in `G.GraphL2`. -/
theorem exists_subseq_weak_and_uniform_tendsto {u : ℕ → G.FormDomain D} {R : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : G.FormDomain D), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (G.FormDomain D) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (G.FormDomain D) v)) ∧
      Tendsto (fun n ↦ supNorm (u (φ n) - v)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ toL2 (u (φ n))) atTop (𝓝 (toL2 v)) := by
  have hrefl := TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    (𝕜 := ℝ) (E := G.FormDomain D)
  obtain ⟨-, ⟨v, -, rfl⟩, ψ, hψ_mono, hψ_weak⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R))
      (x := fun n ↦ toWeakSpace ℝ (G.FormDomain D) (u n))
      fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu n))
  have hcomp_cpt (e : BEdge) :
      IsCompact (closure (Set.range fun n ↦ edgeRepMap e (u (ψ n)))) := by
    have hequi : Equicontinuous fun n ↦ ⇑(edgeRepMap e (u (ψ n))) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ Real.sqrt |t| * R) ?_ _ ?_
      · have hc : Continuous (fun t : ℝ ↦ Real.sqrt |t| * R) :=
          (Real.continuous_sqrt.comp continuous_abs).mul continuous_const
        simpa using hc.tendsto (0 : ℝ)
      · intro s t n
        rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_abs]
        have hd : ‖toDerivL2 (u (ψ n)) e‖ ≤ R :=
          (PiLp.norm_apply_le _ e).trans ((norm_toDerivL2_le _).trans (hu (ψ n)))
        have hmor := (abs_edgeRep_sub_le (u (ψ n)) e s.property t.property).trans
          (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
        simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) s.property,
          projIcc_of_mem (G.edgeLen_nonneg e) t.property, Subtype.coe_eta] using hmor
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Icc (-(Real.sqrt (G.maxInvEdgeLen + 1) * R)) (Real.sqrt (G.maxInvEdgeLen + 1) * R),
        isCompact_Icc, fun n ↦ ?_⟩
    rw [mem_Icc, ← abs_le]
    simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) t.property, Subtype.coe_eta] using
      (abs_edgeRep_le_supNorm (u (ψ n)) e t.property).trans
        ((supNorm_le_mul_norm (u (ψ n))).trans
          (mul_le_mul_of_nonneg_left (hu (ψ n)) (Real.sqrt_nonneg _)))
  obtain ⟨g, -, τ, hτ_mono, hg_lim⟩ := (isCompact_univ_pi hcomp_cpt).tendsto_subseq
    (x := fun n (e : BEdge) ↦ edgeRepMap e (u (ψ n)))
    fun n e _ ↦ subset_closure (mem_range_self n)
  let φ : ℕ → ℕ := ψ ∘ τ
  have hφ_weak : Tendsto (fun n ↦ toWeakSpace ℝ (G.FormDomain D) (u (φ n))) atTop
      (𝓝 (toWeakSpace ℝ (G.FormDomain D) v)) := hψ_weak.comp hτ_mono.tendsto_atTop
  have hg_eq (e : BEdge) : g e = edgeRepMap e v := by
    ext t
    exact tendsto_nhds_unique
      ((((ContinuousMap.evalCLM ℝ t).continuous.comp (continuous_apply e)).tendsto g).comp hg_lim)
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_weak
        ((ContinuousMap.evalCLM ℝ t).comp (edgeRepMap e)))
  have hsup_lim : Tendsto (fun n ↦ supNorm (u (φ n) - v)) atTop (𝓝 0) := by
    have hcomp_lim (e : BEdge) : Tendsto (fun n ↦ ‖edgeRepMap e (u (φ n) - v)‖) atTop (𝓝 0) := by
      have hne : Tendsto (fun n ↦ edgeRepMap e (u (φ n))) atTop (𝓝 (edgeRepMap e v)) := by
        simpa only [φ, Function.comp_def, hg_eq e] using
          ((continuous_apply e).tendsto g).comp hg_lim
      simpa only [map_sub] using tendsto_iff_norm_sub_tendsto_zero.mp hne
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∀ e : BEdge, ∃ N : ℕ, ∀ n ≥ N, ‖edgeRepMap e (u (φ n) - v)‖ < ε := fun e ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hcomp_lim e)) ε hε
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn⟩
    choose N hN using hex
    refine ⟨Finset.univ.sup N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _), supNorm_def]
    split_ifs with hne
    · rw [Finset.sup'_lt_iff]
      exact fun e _ ↦ hN e n ((Finset.le_sup (f := N) (Finset.mem_univ e)).trans hn)
    · exact hε
  have hL2_lim : Tendsto (fun n ↦ toL2 (u (φ n))) atTop (𝓝 (toL2 v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hsup_lim.const_mul (Real.sqrt G.totalLen))
    simpa only [map_sub] using norm_toL2_le_sqrt_totalLen_mul_supNorm (u (φ n) - v)
  exact ⟨φ, v, hψ_mono.comp hτ_mono, hφ_weak, hsup_lim, hL2_lim⟩

private lemma isCompact_closure_image_closedBall_of_subseq (F : G.FormDomain D → G.GraphL2)
    (hsub : ∀ u : ℕ → G.FormDomain D, (∀ n, ‖u n‖ ≤ 1) →
      ∃ (φ : ℕ → ℕ) (v : G.FormDomain D), StrictMono φ ∧
        Tendsto (fun n ↦ F (u (φ n))) atTop (𝓝 (F v))) :
    IsCompact (closure (F '' Metric.closedBall (0 : G.FormDomain D) 1)) := by
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  have happrox (n : ℕ) :
      ∃ u : G.FormDomain D, ‖u‖ ≤ 1 ∧ ‖F u - y n‖ < (n + 1 : ℝ)⁻¹ := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hzy⟩ :=
      Metric.mem_closure_iff.mp (hy n) (n + 1 : ℝ)⁻¹ (by positivity)
    exact ⟨u, mem_closedBall_zero_iff.mp hu, by rwa [dist_comm, dist_eq_norm] at hzy⟩
  choose u hu hdist using happrox
  obtain ⟨φ, v, hφ_mono, hF⟩ := hsub u hu
  refine ⟨F v, isClosed_closure.mem_of_tendsto hF (Eventually.of_forall fun n ↦
      subset_closure ⟨u (φ n), mem_closedBall_zero_iff.mpr (hu (φ n)), rfl⟩),
    φ, hφ_mono, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF ⊢
  have hinv : Tendsto (fun n ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).congr fun _ ↦ by
      simp [one_div]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using hinv.add hF)
  calc
    ‖y (φ n) - F v‖
      = ‖(y (φ n) - F (u (φ n))) + (F (u (φ n)) - F v)‖ := by abel_nf
    _ ≤ ‖F (u (φ n)) - y (φ n)‖ + ‖F (u (φ n)) - F v‖ := by
        rw [norm_sub_rev (F (u (φ n)))]; exact norm_add_le _ _
    _ ≤ ((φ n : ℝ) + 1)⁻¹ + ‖F (u (φ n)) - F v‖ := by gcongr; exact (hdist (φ n)).le

/-- **Relative compactness of unit-ball squares in `G.GraphL2`**: the image of the closed unit ball
of `G.FormDomain D` under `u ↦ u^2` (`sqToL2`) has compact closure in `G.GraphL2`. -/
theorem isCompact_closure_image_sqToL2_closedBall :
    IsCompact (closure (sqToL2 '' Metric.closedBall (0 : G.FormDomain D) 1)) :=
  isCompact_closure_image_closedBall_of_subseq sqToL2 fun u hu ↦ by
    obtain ⟨φ, v, hφ, -, hsup, -⟩ := exists_subseq_weak_and_uniform_tendsto hu
    refine ⟨φ, v, hφ, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C := Real.sqrt G.totalLen * (Real.sqrt (G.maxInvEdgeLen + 1) + supNorm v)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hsup.const_mul C)
    have hu_sup : supNorm (u (φ n)) ≤ Real.sqrt (G.maxInvEdgeLen + 1) := by
      simpa only [mul_one] using (supNorm_le_mul_norm (u (φ n))).trans
        (mul_le_mul_of_nonneg_left (hu (φ n)) (Real.sqrt_nonneg _))
    refine (norm_sqToL2_sub_le (u (φ n)) v).trans ?_
    have hadd : supNorm (u (φ n)) + supNorm v ≤ Real.sqrt (G.maxInvEdgeLen + 1) + supNorm v := by
      gcongr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hadd (Real.sqrt_nonneg _)) (supNorm_nonneg _)

end FintypeAPI

section FiniteAPI

variable {V BEdge : Type*} [Finite BEdge] {G : MetricGraph V BEdge Empty} {D : Set V}

/-- **Rellich--Kondrachov compactness**: the canonical inclusion
`FormDomain.toL2 : G.FormDomain D →L[ℝ] G.GraphL2` is a compact operator. -/
theorem isCompactOperator_toL2 :
    IsCompactOperator (toL2 (G := G) (D := D)) := by
  cases nonempty_fintype BEdge
  change IsCompactOperator (toL2 (G := G) (D := D)).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (toL2 (G := G) (D := D)).toLinearMap zero_lt_one]
  exact isCompact_closure_image_closedBall_of_subseq toL2 fun u hu ↦ by
    obtain ⟨φ, v, hφ, -, -, hL2⟩ := exists_subseq_weak_and_uniform_tendsto hu
    exact ⟨φ, v, hφ, hL2⟩

/-- Embedding a single-edge zero-boundary function `w ∈ W^{1,2}_0(0, \ell_e)` into
`G.FormDomain D` by extending it by `0` on all other edges. -/
noncomputable def ofEdgeW1p0 (e : BEdge)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    G.FormDomain D := by
  classical
  refine ⟨PiLp.single 2 e (w : G.EdgeH1 e), ?_⟩
  have htr (v : V) (h : G.IncidHalfEdge v) :
      G.halfEdgeTraceL h (PiLp.single 2 e (w : G.EdgeH1 e)) = 0 := by
    have htrace0 :=
        TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (G.edgeLen_pos e) w.property
    rw [TauCeti.W1p.intervalTraceL_apply] at htrace0
    cases h with
    | outEdge e' _ =>
        rw [halfEdgeTraceL_outEdge]
        by_cases heq : e' = e
        · subst heq; simpa [edgeH1RepMap_def] using congrArg Prod.fst htrace0
        · simp [heq]
    | inEdge e' _ =>
        rw [halfEdgeTraceL_inEdge]
        by_cases heq : e' = e
        · subst heq; simpa [edgeH1RepMap_def] using congrArg Prod.snd htrace0
        · simp [heq]
    | ray r _ => exact r.elim
  rw [mem_formDomainSubmodule_iff]
  exact ⟨fun v h₁ h₂ ↦ (htr v h₁).trans (htr v h₂).symm, fun v _ h ↦ htr v h⟩

/-- **Density of `FormDomain.toL2`**: for any Dirichlet vertex set `D : Set V`, the range of
`FormDomain.toL2 : G.FormDomain D →L[ℝ] G.GraphL2` is dense in `G.GraphL2` (because edgewise
zero-boundary Sobolev functions `W^{1,2}_0(0, \ell_e)` vanish at all vertices). -/
theorem denseRange_toL2 : DenseRange (toL2 (G := G) (D := D)) := by
  classical
  cases nonempty_fintype BEdge
  have hlin : (LinearMap.range (toL2 (G := G) (D := D)).toLinearMap : Set G.GraphL2) =
      Set.range (toL2 (G := G) (D := D)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hlin, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply PiLp.ext
  intro e
  have horth (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
      ⟪TauCeti.W1p0.valueL w, f e⟫_ℝ = 0 := by
    have h0 := hf (toL2 (ofEdgeW1p0 (G := G) (D := D) e w)) ⟨ofEdgeW1p0 e w, rfl⟩
    rw [PiLp.inner_apply, Finset.sum_eq_single e] at h0
    · have he : toL2 (ofEdgeW1p0 (G := G) (D := D) e w) e = TauCeti.W1p0.valueL w := by
        rw [toL2_apply, TauCeti.W1p0.valueL_apply]
        simp [ofEdgeW1p0]
      rwa [he] at h0
    · intro e' _ hne
      have hv : toL2 (ofEdgeW1p0 (G := G) (D := D) e w) e' = 0 := by
        rw [toL2_apply]; simp [ofEdgeW1p0, hne]
      rw [hv, inner_zero_left]
    · exact fun h ↦ (h (Finset.mem_univ e)).elim
  have hmem : f e ∈ (LinearMap.range
      (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
        (Omega := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (p := 2)).toLinearMap)ᗮ := by
    rintro _ ⟨w, rfl⟩; exact horth w
  have htop : (LinearMap.range
      (TauCeti.W1p0.valueL (mu := (volume : Measure ℝ))
        (Omega := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (p := 2)).toLinearMap).topologicalClosure =
      ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range,
      ContinuousLinearMap.coe_coe]
    exact TauCeti.W1p0.denseRange_valueL_two
  rw [Submodule.topologicalClosure_eq_top_iff.mp htop, Submodule.mem_bot] at hmem
  exact hmem

/-- On any rayless finite-edge metric multigraph with at least one bounded edge, `G.FormDomain D`
is infinite-dimensional for every Dirichlet vertex set `D : Set V`. -/
theorem not_finiteDimensional [Nonempty BEdge] :
    ¬ FiniteDimensional ℝ (G.FormDomain D) := by
  cases nonempty_fintype BEdge
  intro hfin
  have hrange_fin : FiniteDimensional ℝ (LinearMap.range (toL2 (G := G) (D := D)).toLinearMap) :=
    LinearMap.finiteDimensional_range _
  have hclosed : IsClosed
      ((LinearMap.range (toL2 (G := G) (D := D)).toLinearMap : Submodule ℝ G.GraphL2) :
        Set G.GraphL2) :=
    Submodule.isClosed_of_finiteDimensional _
  have htop : LinearMap.range (toL2 (G := G) (D := D)).toLinearMap = ⊤ := by
    have hdense := denseRange_toL2 (G := G) (D := D)
    rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range] at hdense
    ext x
    simpa [hclosed.closure_eq] using hdense x
  exact G.not_finiteDimensional_graphL2
    ((toL2 (G := G) (D := D)).toLinearMap.finiteDimensional_of_surjective htop)

end FiniteAPI

end FormDomain

/-! ### 5. Non-vacuity and sharpness witnesses on `segmentGraph 1` -/

/-- Explicit positive and negative witnesses for `FormDomain` on `segmentGraph 1 zero_lt_one` with
Dirichlet set `D = {false}`:
1. The coordinate function `x ↦ x` defines a nonzero element `u ∈ FormDomain {false}` with
   `vertexVal u false = 0`, `vertexVal u true = 1 ≠ 0`, and `toL2 u ≠ 0`.
2. The constant function `x ↦ 1` lies in `GraphH1` (and `FormDomain ∅`) yet fails membership in
   `FormDomain {false}` because its trace at `false` is `1 ≠ 0`. -/
theorem exists_segmentGraph_formDomain_witnesses :
    let G := segmentGraph 1 zero_lt_one
    let D : Set Bool := {false}
    (∃ u : G.FormDomain D,
      FormDomain.vertexVal u false = 0 ∧ FormDomain.vertexVal u true = 1 ∧
      FormDomain.toL2 u ≠ 0) ∧
    (∃ w : G.GraphH1, w ∈ G.formDomainSubmodule ∅ ∧ w ∉ G.formDomainSubmodule D) := by
  let G := segmentGraph 1 zero_lt_one
  let D : Set Bool := {false}
  have h1 : (0 : ℝ) < G.edgeLen () := G.edgeLen_pos ()
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen ())
  have huniq : ∀ (v : Bool) (h₁ h₂ : G.IncidHalfEdge v), h₁ = h₂ := by
    rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩)
    · rfl
    · exact absurd (he₁.trans he₂.symm) (by decide)
    · exact r.elim
    · exact absurd (he₁.trans he₂.symm) (by decide)
    · rfl
    · exact r.elim
    · exact r.elim
    · exact r.elim
    · exact r.elim
  let u0 : G.GraphH1 := WithLp.toLp 2 fun _ ↦
    TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ()) (p := 2)
  have hu0_mem : u0 ∈ G.formDomainSubmodule D := by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun v hv h ↦ ?_⟩
    rw [mem_singleton_iff] at hv; subst hv
    cases h with
    | outEdge e _ =>
        cases e
        rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        exact TauCeti.W1p.intervalRepresentativeL_intervalCoord h1 ⟨0, left_mem_Icc.mpr h1.le⟩
    | inEdge e he => cases e; exact absurd he (by decide)
    | ray r _ => exact r.elim
  let u : G.FormDomain D := ⟨u0, hu0_mem⟩
  have hu_false : FormDomain.vertexVal u false = 0 :=
    FormDomain.vertexVal_eq_zero_of_mem u (mem_singleton false)
  have hu_true : FormDomain.vertexVal u true = 1 := by
    have htgt : G.tgt () = true := rfl
    rw [FormDomain.vertexVal_eq_halfEdgeTraceL u (.inEdge () htgt), halfEdgeTraceL_inEdge,
      edgeH1RepMap_def]
    exact TauCeti.W1p.intervalRepresentativeL_intervalCoord h1
      ⟨G.edgeLen (), right_mem_Icc.mpr h1.le⟩
  have hu_ne : FormDomain.toL2 u ≠ 0 := fun h0 ↦ by
    have hzero : u = 0 := FormDomain.injective_toL2 (h0.trans (map_zero _).symm)
    have hval : FormDomain.vertexVal u true = 0 := by rw [hzero, FormDomain.vertexVal_def, map_zero]
    linarith
  let w : G.GraphH1 := WithLp.toLp 2 fun _ ↦
    TauCeti.W1p.const (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩) (p := 2) 1
  have hw_empty : w ∈ G.formDomainSubmodule ∅ :=
    mem_formDomainSubmodule_iff.mpr ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun _ hv ↦ hv.elim⟩
  have hw_not_D : w ∉ G.formDomainSubmodule D := fun hmem ↦ by
    have hsrc : G.src () = false := rfl
    have h0 := (mem_formDomainSubmodule_iff.mp hmem).2 false (mem_singleton false)
      (.outEdge () hsrc)
    rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def] at h0
    have h1eq : TauCeti.W1p.intervalRepresentativeL (p := 2) h1 (w ())
        ⟨0, left_mem_Icc.mpr h1.le⟩ = 1 := by
      change TauCeti.W1p.intervalRepresentativeL (p := 2) h1 (TauCeti.W1p.const 1) _ = 1
      rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) h1 1]
      rfl
    linarith
  exact ⟨⟨u, hu_false, hu_true, hu_ne⟩, ⟨w, hw_empty, hw_not_D⟩⟩

end MetricGraph

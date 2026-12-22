module

public import PaperLib.Analysis.MetricGraph.CycleBasis
public import PaperLib.Analysis.MetricGraph.DirichletInterval
public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt

/-!
# Kirchhoff Spectrum, Weyl Asymptotics, and Spectral Distribution on Metric Graphs

This module develops the variational spectral theory of the pure Kirchhoff (Neumann--Kirchhoff)
Laplacian (`D = ∅`, `α = 0`, `q = 0`) and its comparison against the fully decoupled Dirichlet
Laplacian (`D = Set.univ`, `α = 0`, `q = 0`) on compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Euler characteristic and combinatorial Betti bridge**: `MetricGraph.eulerChar`
   ($\chi(\mathcal{G}) = |\mathcal{V}| - |\mathcal{E}_{\mathrm{b}}| \in \mathbb{Z}$), the connected
   identity $\beta_1(\mathcal{G}) = 1 - \chi(\mathcal{G})$, and evaluations on `segmentGraph`,
   `cycleGraph`, and `bouquetGraph`.
2. **Kirchhoff and Dirichlet eigenvalues and eigenfrequencies**: `MetricGraph.kirchhoffEigval`,
   `MetricGraph.dirichletEigval`, and `MetricGraph.kirchhoffEigenfreq`
   ($k_j = \sqrt{\lambda_j^{\mathrm{K}}}$), with nonnegativity, monotonicity, divergence to
   $+\infty$, and ground mode $k_0 = \lambda_0^{\mathrm{K}} = 0$.
3. **Constant Kirchhoff modes and simplicity of $\lambda_0^{\mathrm{K}} = 0$**:
   `MetricGraph.constKirchhoffFormDomain`, classification of zero-energy Kirchhoff modes on
   connected graphs (`MetricGraph.eq_constKirchhoffFormDomain_of_schrodingerForm_eq_zero`), strict
   spectral gap $0 < \lambda_1^{\mathrm{K}}$ (`MetricGraph.kirchhoffEigval_one_pos`), and
   `MetricGraph.kirchhoffEigenfreq_pos_iff` ($0 < k_j \iff 1 \le j$).
4. **Codimension-$|\mathcal{V}|$ Dirichlet--Kirchhoff bracketing and Weyl's law**:
   $\lambda_k^{\mathrm{K}} \le \lambda_k^{\mathrm{D}} \le \lambda_{k + |\mathcal{V}|}^{\mathrm{K}}$,
   explicit non-asymptotic two-sided Weyl bounds on $k_j$, positivity for $j \ge |\mathcal{V}|$, and
   Weyl asymptotics $k_j / j \to \pi / \mathcal{L}$ and
   $\lambda_j^{\mathrm{K}} / j^2 \to \pi^2 / \mathcal{L}^2$.
5. **Kirchhoff spectral distribution**: quadratic resolvent-type summability
   $\sum_{j=0}^\infty (1 + k_j^2)^{-1} < \infty$, absolute Schwartz summability, and the continuous
   linear tempered distribution `MetricGraph.kirchhoffSpectralDist : 𝓢(ℝ, ℂ) →L[ℂ] ℂ`
   representing $2\delta_0 + \sum_{k_j > 0} (\delta_{k_j} + \delta_{-k_j})$.

## Main declarations

- `MetricGraph.eulerChar`, `MetricGraph.bettiNumber_eq_one_sub_eulerChar`,
  `MetricGraph.eulerChar_eq_one_sub_bettiNumber`, `MetricGraph.eulerChar_segmentGraph`,
  `MetricGraph.eulerChar_cycleGraph`, `MetricGraph.eulerChar_bouquetGraph`
- `MetricGraph.kirchhoffEigval`, `MetricGraph.dirichletEigval`,
  `MetricGraph.kirchhoffEigenfreq`, `MetricGraph.kirchhoffEigval_zero`,
  `MetricGraph.kirchhoffEigenfreq_zero`
- `MetricGraph.constKirchhoffFormDomain`,
  `MetricGraph.eq_constKirchhoffFormDomain_of_schrodingerForm_eq_zero`,
  `MetricGraph.kirchhoffEigval_one_pos`, `MetricGraph.kirchhoffEigenfreq_one_pos`,
  `MetricGraph.kirchhoffEigenfreq_pos_iff`
- `MetricGraph.kirchhoffEigval_le_dirichletEigval`,
  `MetricGraph.dirichletEigval_le_kirchhoffEigval_add_card`,
  `MetricGraph.weyl_lower_kirchhoffEigenfreq`, `MetricGraph.weyl_upper_kirchhoffEigenfreq`,
  `MetricGraph.kirchhoffEigenfreq_pos_of_card_le`,
  `MetricGraph.tendsto_kirchhoffEigenfreq_div_atTop`,
  `MetricGraph.tendsto_kirchhoffEigval_div_sq_atTop`
- `MetricGraph.summable_inv_one_add_kirchhoffEigenfreq_sq`,
  `MetricGraph.summable_kirchhoffSpectralTerm`, `MetricGraph.kirchhoffSpectralDist`,
  `MetricGraph.kirchhoffSpectralDist_apply`,
  `MetricGraph.kirchhoffSpectralDist_apply_of_isConnected`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace SchwartzMap Topology

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainKirchhoff
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainKirchhoff
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Combinatorial Euler characteristic and first Betti bridge -/

section EulerCharacteristic

variable {V BEdge : Type*}

/-- Combinatorial Euler characteristic
$\chi(\mathcal{G}) := |\mathcal{V}| - |\mathcal{E}_{\mathrm{b}}| \in \mathbb{Z}$ of a finite
rayless metric multigraph `G : MetricGraph V BEdge Empty`. -/
def eulerChar [Fintype V] [Fintype BEdge] (_ : MetricGraph V BEdge Empty) : ℤ :=
  (Fintype.card V : ℤ) - (Fintype.card BEdge : ℤ)

/-- Definitional unfolding of `MetricGraph.eulerChar`. -/
theorem eulerChar_def [Fintype V] [Fintype BEdge] (G : MetricGraph V BEdge Empty) :
    G.eulerChar = (Fintype.card V : ℤ) - (Fintype.card BEdge : ℤ) := by rfl

/-- On any connected finite rayless metric multigraph, the combinatorial first Betti number
satisfies $(\beta_1(\mathcal{G}) : \mathbb{Z}) = 1 - \chi(\mathcal{G})$. -/
theorem bettiNumber_eq_one_sub_eulerChar [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) :
    (G.bettiNumber : ℤ) = 1 - G.eulerChar := by
  have h := G.bettiNumber_add_card_vertex_eq hG
  rw [eulerChar_def]
  omega

/-- On any connected finite rayless metric multigraph,
$\chi(\mathcal{G}) = 1 - \beta_1(\mathcal{G})$. -/
theorem eulerChar_eq_one_sub_bettiNumber [Fintype V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (hG : G.IsConnected) :
    G.eulerChar = 1 - (G.bettiNumber : ℤ) := by
  have h := G.bettiNumber_eq_one_sub_eulerChar hG
  omega

/-- The single-segment metric graph $\mathcal{I}_L$ ($L > 0$) has Euler characteristic $1$. -/
@[simp, grind =]
theorem eulerChar_segmentGraph (L : ℝ) (hL : 0 < L) :
    (segmentGraph L hL).eulerChar = 1 := by
  rw [eulerChar_def, Fintype.card_bool, Fintype.card_punit]
  norm_num

/-- The single-loop metric graph $\mathcal{C}_L$ ($L > 0$) has Euler characteristic $0$. -/
@[simp, grind =]
theorem eulerChar_cycleGraph (L : ℝ) (hL : 0 < L) :
    (cycleGraph L hL).eulerChar = 0 := by
  rw [eulerChar_def, Fintype.card_punit, Fintype.card_fin]
  norm_num

/-- The $m$-loop bouquet metric graph $\mathcal{B}_m(\ell)$ has Euler characteristic $1 - m$. -/
@[simp, grind =]
theorem eulerChar_bouquetGraph {m : ℕ} (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    (bouquetGraph m ℓ hℓ).eulerChar = 1 - (m : ℤ) := by
  rw [eulerChar_def, Fintype.card_punit, Fintype.card_fin]
  omega

end EulerCharacteristic

/-! ### 2. Kirchhoff and Dirichlet eigenvalues and Kirchhoff eigenfrequencies -/

section EigenvaluesAndFrequencies

variable {V BEdge : Type*} [Fintype BEdge]

/-- Ordered `0`-indexed variational eigenvalues $\lambda_j^{\mathrm{K}}(\mathcal{G})$ of the pure
Kirchhoff Laplacian (`D = ∅`, `α = 0`, `q = 0`) on `G`. -/
noncomputable def kirchhoffEigval [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) : ℝ :=
  G.schrodingerEigval ∅ 0 0 j

/-- Definitional unfolding of `MetricGraph.kirchhoffEigval`. -/
theorem kirchhoffEigval_def [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) :
    G.kirchhoffEigval j = G.schrodingerEigval ∅ 0 0 j := by rfl

/-- Ordered `0`-indexed variational eigenvalues $\lambda_j^{\mathrm{D}}(\mathcal{G})$ of the fully
decoupled Dirichlet Laplacian (`D = Set.univ`, `α = 0`, `q = 0`) on `G`. -/
noncomputable def dirichletEigval [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) : ℝ :=
  G.schrodingerEigval Set.univ 0 0 j

/-- Definitional unfolding of `MetricGraph.dirichletEigval`. -/
theorem dirichletEigval_def [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) :
    G.dirichletEigval j = G.schrodingerEigval Set.univ 0 0 j := by rfl

/-- Ordered `0`-indexed Kirchhoff eigenfrequencies
$k_j(\mathcal{G}) := \sqrt{\lambda_j^{\mathrm{K}}(\mathcal{G})} \ge 0$ on `G`. -/
noncomputable def kirchhoffEigenfreq [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) : ℝ :=
  Real.sqrt (G.kirchhoffEigval j)

/-- Definitional unfolding of `MetricGraph.kirchhoffEigenfreq`. -/
theorem kirchhoffEigenfreq_def [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) :
    G.kirchhoffEigenfreq j = Real.sqrt (G.kirchhoffEigval j) := by rfl

/-- Every Kirchhoff eigenfrequency $k_j(\mathcal{G})$ is nonnegative. -/
theorem kirchhoffEigenfreq_nonneg [Finite V] (G : MetricGraph V BEdge Empty) (j : ℕ) :
    0 ≤ G.kirchhoffEigenfreq j :=
  Real.sqrt_nonneg _

private lemma schrodingerEigval_zero_nonneg [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (j : ℕ) :
    0 ≤ G.schrodingerEigval D 0 0 j := by
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis D 0 0
  have hnorm : ‖FormDomain.toL2 (eigvec j)‖ = 1 := by
    rw [hJ j]
    exact basis.orthonormal.1 j
  have hform := heig j (eigvec j)
  rw [G.schrodingerForm_zero_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hnorm, one_pow, mul_one] at hform
  linarith [sq_nonneg ‖FormDomain.toDerivL2 (eigvec j)‖]

/-- Every Kirchhoff eigenvalue $\lambda_j^{\mathrm{K}}(\mathcal{G})$ is nonnegative. -/
theorem kirchhoffEigval_nonneg [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (j : ℕ) :
    0 ≤ G.kirchhoffEigval j :=
  schrodingerEigval_zero_nonneg G ∅ j

/-- Every Dirichlet eigenvalue $\lambda_j^{\mathrm{D}}(\mathcal{G})$ is nonnegative. -/
theorem dirichletEigval_nonneg [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (j : ℕ) :
    0 ≤ G.dirichletEigval j :=
  schrodingerEigval_zero_nonneg G Set.univ j

/-- Squaring the $j$-th Kirchhoff eigenfrequency recovers $\lambda_j^{\mathrm{K}}(\mathcal{G})$. -/
@[simp, grind =]
theorem sq_kirchhoffEigenfreq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (j : ℕ) :
    G.kirchhoffEigenfreq j ^ 2 = G.kirchhoffEigval j := by
  rw [kirchhoffEigenfreq_def, Real.sq_sqrt (G.kirchhoffEigval_nonneg j)]

/-- The Kirchhoff eigenvalue sequence $j \mapsto \lambda_j^{\mathrm{K}}(\mathcal{G})$ is
nondecreasing. -/
theorem monotone_kirchhoffEigval [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Monotone G.kirchhoffEigval :=
  G.monotone_schrodingerEigval ∅ 0 0

/-- The Dirichlet eigenvalue sequence $j \mapsto \lambda_j^{\mathrm{D}}(\mathcal{G})$ is
nondecreasing. -/
theorem monotone_dirichletEigval [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Monotone G.dirichletEigval :=
  G.monotone_schrodingerEigval Set.univ 0 0

/-- The Kirchhoff eigenfrequency sequence $j \mapsto k_j(\mathcal{G})$ is nondecreasing. -/
theorem monotone_kirchhoffEigenfreq [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Monotone G.kirchhoffEigenfreq := fun _ _ hij ↦
  Real.sqrt_le_sqrt (G.monotone_kirchhoffEigval hij)

/-- The Kirchhoff eigenvalue sequence diverges to $+\infty$ as $j \to \infty$. -/
theorem tendsto_kirchhoffEigval_atTop [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    Tendsto G.kirchhoffEigval atTop atTop :=
  G.tendsto_schrodingerEigval_atTop ∅ 0 0

/-- The Kirchhoff eigenfrequency sequence diverges to $+\infty$ as $j \to \infty$. -/
theorem tendsto_kirchhoffEigenfreq_atTop [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    Tendsto G.kirchhoffEigenfreq atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (G.tendsto_kirchhoffEigval_atTop)

/-- Ground Kirchhoff eigenvalue identity: $\lambda_0^{\mathrm{K}}(\mathcal{G}) = 0$. -/
@[simp, grind =]
theorem kirchhoffEigval_zero [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    G.kirchhoffEigval 0 = 0 :=
  G.schrodingerEigval_empty_zero_zero

/-- Ground Kirchhoff eigenfrequency identity: $k_0(\mathcal{G}) = 0$. -/
@[simp, grind =]
theorem kirchhoffEigenfreq_zero [Finite V] [Nonempty BEdge] (G : MetricGraph V BEdge Empty) :
    G.kirchhoffEigenfreq 0 = 0 := by
  rw [kirchhoffEigenfreq_def, G.kirchhoffEigval_zero, Real.sqrt_zero]

end EigenvaluesAndFrequencies

/-! ### 3. Constant Kirchhoff modes and simplicity of $\lambda_0^{\mathrm{K}} = 0$ -/

section ConstantModesAndSimplicity

variable {V BEdge : Type*}

private noncomputable def constGraphH1 (G : MetricGraph V BEdge Empty) (c : ℝ) : G.GraphH1 :=
  WithLp.toLp 2 fun e ↦
    have : IsFiniteMeasure (volume.restrict
        ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
    TauCeti.W1p.const (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (p := 2) c

private lemma halfEdgeTraceL_constGraphH1 (G : MetricGraph V BEdge Empty) (c : ℝ) (v : V)
    (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h (constGraphH1 G c) = c := by
  cases h with
  | outEdge e _ =>
      have : IsFiniteMeasure (volume.restrict
          ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
        Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
      rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
      change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e)
        (TauCeti.W1p.const c) _ = c
      rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) c]
      rfl
  | inEdge e _ =>
      have : IsFiniteMeasure (volume.restrict
          ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
        Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
      rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
      change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e)
        (TauCeti.W1p.const c) _ = c
      rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) c]
      rfl
  | ray r _ => exact r.elim

/-- Constant Sobolev function of value `c : ℝ` across all bounded edges in the pure Kirchhoff form
domain `G.FormDomain ∅`. -/
noncomputable def constKirchhoffFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    G.FormDomain ∅ :=
  ⟨constGraphH1 G c, G.mem_formDomainSubmodule_iff.mpr
    ⟨fun v h₁ h₂ ↦ (halfEdgeTraceL_constGraphH1 G c v h₁).trans
      (halfEdgeTraceL_constGraphH1 G c v h₂).symm,
      fun _ hv ↦ hv.elim⟩⟩

/-- Continuous edge representative of `G.constKirchhoffFormDomain c`: identically `c` on every
bounded edge. -/
@[simp, grind =]
theorem edgeRep_constKirchhoffFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) (e : BEdge)
    (x : ℝ) :
    FormDomain.edgeRep (G.constKirchhoffFormDomain c) e x = c := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
  change TauCeti.W1p.intervalRepresentativeL (p := 2) (G.edgeLen_pos e)
    (TauCeti.W1p.const c) _ = c
  rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) (G.edgeLen_pos e) c]
  rfl

/-- Weak edgewise derivative of `G.constKirchhoffFormDomain c` vanishes in `G.GraphL2`. -/
@[simp, grind =]
theorem toDerivL2_constKirchhoffFormDomain (G : MetricGraph V BEdge Empty) (c : ℝ) :
    FormDomain.toDerivL2 (G.constKirchhoffFormDomain c) = 0 := by
  apply PiLp.ext
  intro e
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  rw [FormDomain.toDerivL2_apply, PiLp.zero_apply]
  exact TauCeti.W1p.gradient_const c

variable [Fintype BEdge]

private lemma inner_toL2_constKirchhoffFormDomain (G : MetricGraph V BEdge Empty) (c₁ c₂ : ℝ) :
    ⟪FormDomain.toL2 (G.constKirchhoffFormDomain c₁),
      FormDomain.toL2 (G.constKirchhoffFormDomain c₂)⟫_ℝ = c₁ * c₂ * G.totalLen := by
  rw [G.inner_graphL2_eq_sum, G.totalLen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hae : (fun x ↦ FormDomain.toL2 (G.constKirchhoffFormDomain c₁) e x *
        FormDomain.toL2 (G.constKirchhoffFormDomain c₂) e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ c₁ * c₂ := by
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep (G.constKirchhoffFormDomain c₁) e,
      FormDomain.toL2_ae_eq_edgeRep (G.constKirchhoffFormDomain c₂) e] with x hx₁ hx₂
    rw [hx₁, hx₂, edgeRep_constKirchhoffFormDomain, edgeRep_constKirchhoffFormDomain]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (G.edgeLen_nonneg e)]
  ring

/-- Squared $L^2(\mathcal{G})$ norm of the constant Kirchhoff mode
`G.constKirchhoffFormDomain c`. -/
@[simp, grind =]
theorem norm_toL2_constKirchhoffFormDomain_sq (G : MetricGraph V BEdge Empty) (c : ℝ) :
    ‖FormDomain.toL2 (G.constKirchhoffFormDomain c)‖ ^ 2 = c ^ 2 * G.totalLen := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2_constKirchhoffFormDomain, sq]

/-- Every constant Kirchhoff mode has zero pairing under the pure Kirchhoff energy form. -/
@[simp, grind =]
theorem schrodingerForm_constKirchhoffFormDomain [Finite V] (G : MetricGraph V BEdge Empty)
    (c : ℝ) (w : G.FormDomain ∅) :
    G.schrodingerForm ∅ 0 0 (G.constKirchhoffFormDomain c) w = 0 := by
  rw [G.schrodingerForm_zero_apply, toDerivL2_constKirchhoffFormDomain, inner_zero_left]

omit [Fintype BEdge] in
private lemma vertexVal_eq_of_walk {G : MetricGraph V BEdge Empty} {u : G.FormDomain ∅}
    (hstep : ∀ e : BEdge, FormDomain.vertexVal u (G.tgt e) = FormDomain.vertexVal u (G.src e)) :
    ∀ {v w : V}, G.Walk v w → FormDomain.vertexVal u v = FormDomain.vertexVal u w
  | _, _, .nil _ => rfl
  | _, _, .consFwd e hs ht p => by
      rw [← hs, ← hstep e, ht]
      exact vertexVal_eq_of_walk hstep p
  | _, _, .consBwd e ht hs p => by
      rw [← ht, hstep e, hs]
      exact vertexVal_eq_of_walk hstep p

/-- **Characterization of the Kirchhoff kernel on connected metric graphs**: any element
`u : G.FormDomain ∅` with vanishing pure Kirchhoff energy `G.schrodingerForm ∅ 0 0 u u = 0` on a
connected finite-vertex rayless metric multigraph is globally equal to
`G.constKirchhoffFormDomain c` for some constant `c : ℝ`. -/
theorem eq_constKirchhoffFormDomain_of_schrodingerForm_eq_zero [Finite V]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {u : G.FormDomain ∅}
    (hu : G.schrodingerForm ∅ 0 0 u u = 0) :
    ∃ c : ℝ, u = G.constKirchhoffFormDomain c := by
  rw [G.schrodingerForm_zero_apply, real_inner_self_eq_norm_sq] at hu
  have hderiv0 : FormDomain.toDerivL2 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
  have hedge (e : BEdge) {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) :
      FormDomain.edgeRep u e x = FormDomain.edgeRep u e 0 := by
    have hlip := FormDomain.abs_edgeRep_sub_le u e hx (left_mem_Icc.mpr (G.edgeLen_nonneg e))
    have hd0 : ‖FormDomain.toDerivL2 u e‖ = 0 := by rw [hderiv0, PiLp.zero_apply, norm_zero]
    rw [hd0, mul_zero] at hlip
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
  have hstep (e : BEdge) : FormDomain.vertexVal u (G.tgt e) = FormDomain.vertexVal u (G.src e) := by
    rw [← FormDomain.edgeRep_at_edgeLen u e, ← FormDomain.edgeRep_at_zero u e]
    exact hedge e (right_mem_Icc.mpr (G.edgeLen_nonneg e))
  obtain ⟨v₀⟩ := hG.1
  let c : ℝ := FormDomain.vertexVal u v₀
  have hval (v : V) : FormDomain.vertexVal u v = c := by
    obtain ⟨p⟩ := hG.2 v v₀
    exact vertexVal_eq_of_walk hstep p
  refine ⟨c, FormDomain.injective_toL2 ?_⟩
  apply PiLp.ext
  intro e
  apply Lp.ext
  filter_upwards [FormDomain.toL2_ae_eq_edgeRep u e,
    FormDomain.toL2_ae_eq_edgeRep (G.constKirchhoffFormDomain c) e,
    ae_restrict_mem measurableSet_Ioo] with x hxu hxc hxIoo
  rw [hxu, hxc, hedge e (Ioo_subset_Icc_self hxIoo), FormDomain.edgeRep_at_zero, hval,
    edgeRep_constKirchhoffFormDomain]

/-- **Strict positivity of the first excited Kirchhoff eigenvalue**: on any connected compact
rayless metric multigraph with at least one bounded edge, $0 < \lambda_1^{\mathrm{K}}(\mathcal{G})$
(equivalently, $\lambda_0^{\mathrm{K}}(\mathcal{G}) = 0$ is simple). -/
theorem kirchhoffEigval_one_pos [Finite V] [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) :
    0 < G.kirchhoffEigval 1 := by
  obtain ⟨basis, eigvec, -, -, hJ, heig⟩ := G.exists_schrodinger_eigenbasis ∅ 0 0
  refine lt_of_le_of_ne (G.kirchhoffEigval_nonneg 1) fun h0 ↦ ?_
  have hf0 : G.schrodingerForm ∅ 0 0 (eigvec 0) (eigvec 0) = 0 := by
    have h := heig 0 (eigvec 0)
    rwa [← kirchhoffEigval_def, G.kirchhoffEigval_zero, zero_mul] at h
  have hf1 : G.schrodingerForm ∅ 0 0 (eigvec 1) (eigvec 1) = 0 := by
    have h := heig 1 (eigvec 1)
    rwa [← kirchhoffEigval_def, ← h0, zero_mul] at h
  obtain ⟨c₀, hc₀⟩ := eq_constKirchhoffFormDomain_of_schrodingerForm_eq_zero hG hf0
  obtain ⟨c₁, hc₁⟩ := eq_constKirchhoffFormDomain_of_schrodingerForm_eq_zero hG hf1
  have hn0 : c₀ ^ 2 * G.totalLen = 1 := by
    rw [← norm_toL2_constKirchhoffFormDomain_sq, ← hc₀, hJ 0, basis.orthonormal.1 0, one_pow]
  have hn1 : c₁ ^ 2 * G.totalLen = 1 := by
    rw [← norm_toL2_constKirchhoffFormDomain_sq, ← hc₁, hJ 1, basis.orthonormal.1 1, one_pow]
  have horth : c₀ * c₁ * G.totalLen = 0 := by
    rw [← inner_toL2_constKirchhoffFormDomain, ← hc₀, ← hc₁, hJ 0, hJ 1]
    exact basis.orthonormal.2 (by decide)
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero, zero_mul] at hn0; norm_num at hn0
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by rw [h, zero_pow two_ne_zero, zero_mul] at hn1; norm_num at hn1
  exact mul_ne_zero (mul_ne_zero hc₀_ne hc₁_ne) G.totalLen_pos.ne' horth

/-- On any connected compact rayless metric multigraph with `[Nonempty BEdge]`, the first excited
Kirchhoff eigenfrequency is strictly positive: $0 < k_1(\mathcal{G})$. -/
theorem kirchhoffEigenfreq_one_pos [Finite V] [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) :
    0 < G.kirchhoffEigenfreq 1 :=
  Real.sqrt_pos.mpr (kirchhoffEigval_one_pos hG)

/-- On any connected compact rayless metric multigraph with `[Nonempty BEdge]`,
$0 < k_j(\mathcal{G}) \iff 1 \le j$. -/
theorem kirchhoffEigenfreq_pos_iff [Finite V] [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) (j : ℕ) :
    0 < G.kirchhoffEigenfreq j ↔ 1 ≤ j := by
  rcases j with _ | m
  · simp [G.kirchhoffEigenfreq_zero]
  · refine ⟨fun _ ↦ Nat.succ_pos m, fun hj ↦ ?_⟩
    exact (kirchhoffEigenfreq_one_pos hG).trans_le (G.monotone_kirchhoffEigenfreq hj)

end ConstantModesAndSimplicity

/-! ### 4. Codimension-$|\mathcal{V}|$ Dirichlet--Kirchhoff bracketing and Weyl's law -/

section BracketingAndWeyl

variable {V BEdge : Type*} [Fintype BEdge]

private lemma exists_mem_ne_zero_of_finrank_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {k : ℕ} (hfin : Module.finrank ℝ S = k + 1) :
    ∃ u ∈ S, u ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega

private lemma nonempty_cf_set [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (k : ℕ) :
    { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } }.Nonempty := by
  obtain ⟨basis, eigvec, -, -, hJ, -⟩ := G.exists_schrodinger_eigenbasis D 0 0
  let v : Fin (k + 1) → G.FormDomain D := fun j ↦ eigvec j.val
  have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show v i = eigvec i.val from rfl, show v j = eigvec j.val from rfl, hJ, hJ,
      orthonormal_iff_ite.mp basis.orthonormal i.val j.val]
    simp [Fin.ext_iff]
  have hlin : LinearIndependent ℝ v :=
    horth.linearIndependent.of_comp (FormDomain.toL2 (G := G) (D := D)).toLinearMap
  exact ⟨_, Submodule.span ℝ (Set.range v),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩

private lemma bddBelow_cf_set [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (k : ℕ) :
    BddBelow { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G.schrodingerForm D 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_succ E hfinE
  have hq0 : 0 ≤ G.schrodingerForm D 0 0 u₀ u₀ / ‖FormDomain.toL2 u₀‖ ^ 2 := by
    rw [G.schrodingerForm_zero_apply, real_inner_self_eq_norm_sq]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact hq0.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u₀, hu₀_mem, hu₀_ne, rfl⟩)

private lemma rayleigh_eq_of_coe_eq [Finite V] {G : MetricGraph V BEdge Empty}
    {D₁ D₂ : Set V} {u₁ : G.FormDomain D₁} {u₂ : G.FormDomain D₂} (h : u₁.val = u₂.val) :
    G.schrodingerForm D₁ 0 0 u₁ u₁ / ‖FormDomain.toL2 u₁‖ ^ 2 =
      G.schrodingerForm D₂ 0 0 u₂ u₂ / ‖FormDomain.toL2 u₂‖ ^ 2 := by
  have hL2 : FormDomain.toL2 u₁ = FormDomain.toL2 u₂ := by
    apply PiLp.ext; intro e; simp [FormDomain.toL2_apply, h]
  have hD : FormDomain.toDerivL2 u₁ = FormDomain.toDerivL2 u₂ := by
    apply PiLp.ext; intro e; simp [FormDomain.toDerivL2_apply, h]
  rw [G.schrodingerForm_zero_apply, G.schrodingerForm_zero_apply, hL2, hD]

/-- **Lower Dirichlet--Kirchhoff variational bracketing**: $\lambda_k^{\mathrm{K}}(\mathcal{G})
\le \lambda_k^{\mathrm{D}}(\mathcal{G})$ for every $k \in \mathbb{N}$. -/
theorem kirchhoffEigval_le_dirichletEigval [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    G.kirchhoffEigval k ≤ G.dirichletEigval k := by
  rw [kirchhoffEigval_def, dirichletEigval_def, schrodingerEigval_def, schrodingerEigval_def]
  refine le_csInf (nonempty_cf_set G Set.univ k) ?_
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let ι : G.FormDomain Set.univ →ₗ[ℝ] G.FormDomain ∅ :=
    Submodule.inclusion (G.formDomainSubmodule_antitone (Set.empty_subset Set.univ))
  have hι : Function.Injective ι := Submodule.inclusion_injective _
  let E' : Submodule ℝ (G.FormDomain ∅) := E.map ι
  have hιE : Function.Injective (ι.domRestrict E) := fun _ _ h ↦ Subtype.ext (hι h)
  have hfinE' : Module.finrank ℝ E' = k + 1 := by
    rw [show E' = (ι.domRestrict E).range from (LinearMap.range_domRestrict E ι).symm,
      LinearMap.finrank_range_of_inj hιE, hfinE]
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_succ E' hfinE'
  refine (csInf_le (bddBelow_cf_set G ∅ k) ⟨E', hfinE', rfl⟩).trans ?_
  refine csSup_le ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩ ?_
  rintro _ ⟨w, hwE', hw_ne, rfl⟩
  obtain ⟨u, huE, rfl⟩ := Submodule.mem_map.mp hwE'
  have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (by rw [h0, map_zero])
  rw [rayleigh_eq_of_coe_eq (u₁ := ι u) (u₂ := u) rfl]
  exact le_csSup (bddAbove_rayleigh_on_finiteDimensional E) ⟨u, huE, hu_ne, rfl⟩

/-- **Upper codimension-$|\mathcal{V}|$ Dirichlet--Kirchhoff bracketing**:
$\lambda_k^{\mathrm{D}}(\mathcal{G}) \le \lambda_{k + |\mathcal{V}|}^{\mathrm{K}}(\mathcal{G})$
for every $k \in \mathbb{N}$. -/
theorem dirichletEigval_le_kirchhoffEigval_add_card [Fintype V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    G.dirichletEigval k ≤ G.kirchhoffEigval (k + Fintype.card V) := by
  rw [dirichletEigval_def, kirchhoffEigval_def, schrodingerEigval_def, schrodingerEigval_def]
  refine le_csInf (nonempty_cf_set G ∅ (k + Fintype.card V)) ?_
  rintro _ ⟨E, hfinE, rfl⟩
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let T : E →ₗ[ℝ] (V → ℝ) :=
    (LinearMap.pi fun v : V ↦ (FormDomain.vertexValL (G := G) (D := ∅) v).toLinearMap).domRestrict E
  let K₀ : Submodule ℝ E := LinearMap.ker T
  have hk_le : k + 1 ≤ Module.finrank ℝ K₀ := by
    have hrn : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ K₀ =
        k + Fintype.card V + 1 :=
      (LinearMap.finrank_range_add_finrank_ker T).trans hfinE
    have hrng : Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card V :=
      (Submodule.finrank_le (LinearMap.range T)).trans_eq (Module.finrank_pi ℝ)
    omega
  let b := Module.finBasis ℝ K₀
  let v : Fin (k + 1) → K₀ := fun i ↦ b (Fin.castLE hk_le i)
  have hlin_v : LinearIndependent ℝ v :=
    b.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
  let F₁ : Submodule ℝ K₀ := Submodule.span ℝ (Set.range v)
  have hfinF₁ : Module.finrank ℝ F₁ = k + 1 := by
    rw [finrank_span_eq_card hlin_v, Fintype.card_fin]
  have hmem_univ (z : K₀) : ((z : E) : G.FormDomain ∅).val ∈ G.formDomainSubmodule Set.univ := by
    rw [G.mem_formDomainSubmodule_iff]
    refine ⟨(G.mem_formDomainSubmodule_iff.mp
        ((z : E) : G.FormDomain ∅).property).1, fun w _ h ↦ ?_⟩
    rw [← FormDomain.vertexVal_eq_halfEdgeTraceL ((z : E) : G.FormDomain ∅) h]
    exact congrFun (LinearMap.mem_ker.mp z.property) w
  let liftDir : K₀ →ₗ[ℝ] G.FormDomain Set.univ :=
    { toFun := fun z ↦ ⟨((z : E) : G.FormDomain ∅).val, hmem_univ z⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hlift_inj : Function.Injective liftDir := fun x y hxy ↦ by
    have hval : (liftDir x).val = (liftDir y).val := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext (Subtype.ext hval))
  let E_D : Submodule ℝ (G.FormDomain Set.univ) := F₁.map liftDir
  have hliftF₁ : Function.Injective (liftDir.domRestrict F₁) :=
    fun _ _ h ↦ Subtype.ext (hlift_inj h)
  have hfinE_D : Module.finrank ℝ E_D = k + 1 := by
    rw [show E_D = (liftDir.domRestrict F₁).range from
      (LinearMap.range_domRestrict F₁ liftDir).symm,
      LinearMap.finrank_range_of_inj hliftF₁, hfinF₁]
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_mem_ne_zero_of_finrank_succ E_D hfinE_D
  refine (csInf_le (bddBelow_cf_set G Set.univ k) ⟨E_D, hfinE_D, rfl⟩).trans ?_
  refine csSup_le ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩ ?_
  rintro _ ⟨w, hwE_D, hw_ne, rfl⟩
  obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hwE_D
  have hz_ne : ((z : E) : G.FormDomain ∅) ≠ 0 := fun h0 ↦ by
    have hval : ((z : E) : G.FormDomain ∅).val = 0 := congrArg Subtype.val h0
    exact hw_ne (Subtype.ext hval)
  rw [rayleigh_eq_of_coe_eq (u₁ := liftDir z) (u₂ := ((z : E) : G.FormDomain ∅)) rfl]
  exact le_csSup (bddAbove_rayleigh_on_finiteDimensional E)
    ⟨((z : E) : G.FormDomain ∅), (z : E).property, hz_ne, rfl⟩

/-- **Non-asymptotic Weyl lower bound for Kirchhoff eigenfrequencies**:
$((j + 1 - |\mathcal{V}|)\pi) / \mathcal{L} \le k_j(\mathcal{G})$ for every $j \in \mathbb{N}$. -/
theorem weyl_lower_kirchhoffEigenfreq [Fintype V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (j : ℕ) :
    ((j : ℝ) + 1 - (Fintype.card V : ℝ)) * Real.pi / G.totalLen ≤ G.kirchhoffEigenfreq j := by
  have htot : 0 < G.totalLen := G.totalLen_pos
  by_cases hj : j < Fintype.card V
  · have hle0 : (j : ℝ) + 1 - (Fintype.card V : ℝ) ≤ 0 := by
      have hj1 : j + 1 ≤ Fintype.card V := hj
      have hjr : ((j + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hj1
      push_cast at hjr
      linarith
    have hneg : ((j : ℝ) + 1 - (Fintype.card V : ℝ)) * Real.pi / G.totalLen ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle0 Real.pi_pos.le) htot.le
    exact hneg.trans (G.kirchhoffEigenfreq_nonneg j)
  · push Not at hj
    let k : ℕ := j - Fintype.card V
    have hjk : j = k + Fintype.card V := (Nat.sub_add_cancel hj).symm
    let K : ℝ := ((k : ℝ) + 1) * Real.pi / G.totalLen
    have hK_eq : K = ((j : ℝ) + 1 - (Fintype.card V : ℝ)) * Real.pi / G.totalLen := by
      dsimp only [K]
      congr 2
      have hcast : (j : ℝ) = (k : ℝ) + (Fintype.card V : ℝ) := by exact_mod_cast hjk
      linarith
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hdir_ge : K ^ 2 ≤ G.dirichletEigval k := by
      rw [dirichletEigval_def]
      refine not_lt.mp fun hlt ↦ ?_
      rw [G.dirichlet_schrodingerEigval_lt_iff hK_pos.le k] at hlt
      have hterm (e : BEdge) :
          ((Nat.ceil (K * G.edgeLen e / Real.pi) - 1 : ℕ) : ℝ) <
            K * G.edgeLen e / Real.pi := by
        have hx : 0 < K * G.edgeLen e / Real.pi :=
          div_pos (mul_pos hK_pos (G.edgeLen_pos e)) Real.pi_pos
        have h1 : 1 ≤ Nat.ceil (K * G.edgeLen e / Real.pi) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
        rw [Nat.cast_sub h1, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hx.le]
      have hsum_lt :
          ((∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1) : ℕ) : ℝ) <
            (k : ℝ) + 1 := by
        rw [Nat.cast_sum]
        calc
          ∑ e : BEdge, ((Nat.ceil (K * G.edgeLen e / Real.pi) - 1 : ℕ) : ℝ)
            < ∑ e : BEdge, (K * G.edgeLen e / Real.pi) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun e _ ↦ hterm e
          _ = (K / Real.pi) * ∑ e : BEdge, G.edgeLen e := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ = (K / Real.pi) * G.totalLen := by rw [G.totalLen_def]
          _ = (k : ℝ) + 1 := by
              dsimp only [K]
              field_simp [Real.pi_ne_zero, htot.ne']
      have hle_sum : (k : ℝ) + 1 ≤
          ((∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_add_one]
        exact Nat.cast_le.mpr hlt
      linarith
    have hkirch_ge : K ^ 2 ≤ G.kirchhoffEigval j := by
      rw [hjk]
      exact hdir_ge.trans (G.dirichletEigval_le_kirchhoffEigval_add_card k)
    rw [← hK_eq, kirchhoffEigenfreq_def, ← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_le_sqrt hkirch_ge

/-- **Non-asymptotic Weyl upper bound for Kirchhoff eigenfrequencies**:
$k_j(\mathcal{G}) \le ((j + 1 + |\mathcal{E}_{\mathrm{b}}|)\pi) / \mathcal{L}$ for every
$j \in \mathbb{N}$. -/
theorem weyl_upper_kirchhoffEigenfreq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (j : ℕ) :
    G.kirchhoffEigenfreq j ≤ ((j : ℝ) + 1 + (Fintype.card BEdge : ℝ)) * Real.pi / G.totalLen := by
  have htot : 0 < G.totalLen := G.totalLen_pos
  let K : ℝ := ((j : ℝ) + 1 + (Fintype.card BEdge : ℝ)) * Real.pi / G.totalLen
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hdir_le : G.dirichletEigval j ≤ K ^ 2 := by
    rw [dirichletEigval_def, G.dirichlet_schrodingerEigval_le_iff hK_pos.le j]
    have hsum_gt : (j : ℝ) + 1 <
        ((∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (j : ℝ) + 1
          = (K / Real.pi) * G.totalLen - (Fintype.card BEdge : ℝ) := by
              dsimp only [K]
              field_simp [Real.pi_ne_zero, htot.ne']
              ring
        _ = ∑ e : BEdge, (K * G.edgeLen e / Real.pi - 1) := by
              rw [G.totalLen_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_one, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun e _ ↦ by ring
        _ < ∑ e : BEdge, (Nat.floor (K * G.edgeLen e / Real.pi) : ℝ) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun e _ ↦
                Nat.sub_one_lt_floor _
    have hj_lt : (j : ℝ) < ((∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi) : ℕ) : ℝ) := by
      linarith
    exact Nat.cast_lt.mp hj_lt
  have hkirch_le : G.kirchhoffEigval j ≤ K ^ 2 :=
    (G.kirchhoffEigval_le_dirichletEigval j).trans hdir_le
  change G.kirchhoffEigenfreq j ≤ K
  rw [kirchhoffEigenfreq_def, ← Real.sqrt_sq hK_pos.le]
  exact Real.sqrt_le_sqrt hkirch_le

/-- Every Kirchhoff eigenfrequency of index $j \ge |\mathcal{V}|$ is strictly positive, even on
disconnected metric graphs. -/
theorem kirchhoffEigenfreq_pos_of_card_le [Fintype V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {j : ℕ} (hj : Fintype.card V ≤ j) :
    0 < G.kirchhoffEigenfreq j := by
  have hsub : 0 < (j : ℝ) + 1 - (Fintype.card V : ℝ) := by
    have hjr : (Fintype.card V : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hpos : 0 < ((j : ℝ) + 1 - (Fintype.card V : ℝ)) * Real.pi / G.totalLen :=
    div_pos (mul_pos hsub Real.pi_pos) G.totalLen_pos
  exact hpos.trans_le (G.weyl_lower_kirchhoffEigenfreq j)

/-- **Weyl's law for Kirchhoff eigenfrequencies**:
$k_j(\mathcal{G}) / j \to \pi / \mathcal{L}$ as $j \to \infty$. -/
theorem tendsto_kirchhoffEigenfreq_div_atTop [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    Tendsto (fun j : ℕ ↦ G.kirchhoffEigenfreq j / (j : ℝ)) atTop
      (nhds (Real.pi / G.totalLen)) := by
  let _ := Fintype.ofFinite V
  have hinv : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let low : ℕ → ℝ := fun j ↦
    Real.pi / G.totalLen + (1 - (Fintype.card V : ℝ)) * (Real.pi / G.totalLen) * (j : ℝ)⁻¹
  let upp : ℕ → ℝ := fun j ↦
    Real.pi / G.totalLen + (1 + (Fintype.card BEdge : ℝ)) * (Real.pi / G.totalLen) * (j : ℝ)⁻¹
  have hlow : Tendsto low atTop (nhds (Real.pi / G.totalLen)) := by
    simpa [low] using tendsto_const_nhds.add (hinv.const_mul _)
  have hupp : Tendsto upp atTop (nhds (Real.pi / G.totalLen)) := by
    simpa [upp] using tendsto_const_nhds.add (hinv.const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
    (eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩)
  · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have h := div_le_div_of_nonneg_right (G.weyl_lower_kirchhoffEigenfreq j) hj_pos.le
    refine (le_of_eq ?_).trans h
    dsimp only [low]
    field_simp [hj_pos.ne', G.totalLen_pos.ne']
    ring
  · have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have h := div_le_div_of_nonneg_right (G.weyl_upper_kirchhoffEigenfreq j) hj_pos.le
    refine h.trans (le_of_eq ?_)
    dsimp only [upp]
    field_simp [hj_pos.ne', G.totalLen_pos.ne']
    ring

/-- **Weyl's law for Kirchhoff eigenvalues**:
$\lambda_j^{\mathrm{K}}(\mathcal{G}) / j^2 \to \pi^2 / \mathcal{L}^2$ as $j \to \infty$. -/
theorem tendsto_kirchhoffEigval_div_sq_atTop [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    Tendsto (fun j : ℕ ↦ G.kirchhoffEigval j / (j : ℝ) ^ 2) atTop
      (nhds (Real.pi ^ 2 / G.totalLen ^ 2)) := by
  have hpow := (G.tendsto_kirchhoffEigenfreq_div_atTop).pow 2
  rw [div_pow] at hpow
  refine hpow.congr fun j ↦ ?_
  rw [div_pow, G.sq_kirchhoffEigenfreq]

end BracketingAndWeyl

/-! ### 5. Kirchhoff spectral distribution on Schwartz space -/

section SpectralDistribution

variable {V BEdge : Type*} [Finite V] [Fintype BEdge]

/-- Quadratic resolvent-type summability of Kirchhoff eigenfrequencies:
$\sum_{j=0}^\infty (1 + k_j(\mathcal{G})^2)^{-1} < \infty$. -/
theorem summable_inv_one_add_kirchhoffEigenfreq_sq [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) :
    Summable (fun j : ℕ ↦ (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹) := by
  let _ := Fintype.ofFinite V
  rw [← summable_nat_add_iff (Fintype.card V)]
  have hp2 : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (hp2.mul_left ((G.totalLen / Real.pi) ^ 2))
  have hw := G.weyl_lower_kirchhoffEigenfreq (m + Fintype.card V)
  have hcast : ((m + Fintype.card V : ℕ) : ℝ) + 1 - (Fintype.card V : ℝ) =
      ((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast] at hw
  have hpos_lhs : 0 < ((m + 1 : ℕ) : ℝ) * Real.pi / G.totalLen :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) Real.pi_pos) G.totalLen_pos
  have hsq : (((m + 1 : ℕ) : ℝ) * Real.pi / G.totalLen) ^ 2 ≤
      1 + G.kirchhoffEigenfreq (m + Fintype.card V) ^ 2 := by
    have h1 : (((m + 1 : ℕ) : ℝ) * Real.pi / G.totalLen) ^ 2 ≤
        G.kirchhoffEigenfreq (m + Fintype.card V) ^ 2 :=
      pow_le_pow_left₀ hpos_lhs.le hw 2
    linarith
  have hinv := inv_anti₀ (sq_pos_of_pos hpos_lhs) hsq
  refine hinv.trans (le_of_eq ?_)
  field_simp [Real.pi_ne_zero, G.totalLen_pos.ne',
    (Nat.cast_pos.mpr (Nat.succ_pos m) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)).ne']

private lemma norm_apply_le_seminorm_mul_inv_one_add_sq (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖ψ x‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) * (1 + x ^ 2)⁻¹ := by
  have h0 : ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := SchwartzMap.norm_le_seminorm ℂ ψ x
  have h2 : x ^ 2 * ‖ψ x‖ ≤ SchwartzMap.seminorm ℂ 2 0 ψ := by
    simpa [Real.norm_eq_abs, sq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ ψ 2 x
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc
    ‖ψ x‖ * (1 + x ^ 2) = ‖ψ x‖ + x ^ 2 * ‖ψ x‖ := by ring
    _ ≤ SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ := add_le_add h0 h2

private lemma norm_kirchhoffSpectralTerm_le (G : MetricGraph V BEdge Empty) (ψ : 𝓢(ℝ, ℂ))
    (j : ℕ) :
    ‖if 0 < G.kirchhoffEigenfreq j then
        ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
      else 0‖ ≤
      2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
        (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ := by
  have hsem_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  split_ifs with hpos
  · have hplus := norm_apply_le_seminorm_mul_inv_one_add_sq ψ (G.kirchhoffEigenfreq j)
    have hminus := norm_apply_le_seminorm_mul_inv_one_add_sq ψ (-G.kirchhoffEigenfreq j)
    rw [neg_sq] at hminus
    calc
      ‖ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)‖
        ≤ ‖ψ (G.kirchhoffEigenfreq j)‖ + ‖ψ (-G.kirchhoffEigenfreq j)‖ := norm_add_le _ _
      _ ≤ 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
            (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ := by linarith
  · rw [norm_zero]
    positivity

variable [Nonempty BEdge]

/-- Absolute summability of the symmetric Kirchhoff eigenfrequency series for any Schwartz test
function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem summable_norm_kirchhoffSpectralTerm (G : MetricGraph V BEdge Empty) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun j : ℕ ↦
      ‖if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
        else 0‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_kirchhoffSpectralTerm_le G ψ)
    ((summable_inv_one_add_kirchhoffEigenfreq_sq G).mul_left _)

/-- Summability of the symmetric Kirchhoff eigenfrequency series in `ℂ` for any Schwartz test
function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem summable_kirchhoffSpectralTerm (G : MetricGraph V BEdge Empty) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun j : ℕ ↦
      if 0 < G.kirchhoffEigenfreq j then
        ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
      else 0) :=
  (summable_norm_kirchhoffSpectralTerm G ψ).of_norm

/-- **Kirchhoff spectral distribution** $T_{\mathcal{G}} = 2\delta_0 + \sum_{k_j > 0}
(\delta_{k_j} + \delta_{-k_j}) \in \mathcal{S}'(\mathbb{R})$ as a continuous `ℂ`-linear functional
`𝓢(ℝ, ℂ) →L[ℂ] ℂ`. -/
noncomputable def kirchhoffSpectralDist (G : MetricGraph V BEdge Empty) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun ψ : 𝓢(ℝ, ℂ) ↦
      2 * ψ 0 + ∑' j : ℕ,
        if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
        else 0)
    (fun ψ₁ ψ₂ ↦ by
      have hcongr : (fun j : ℕ ↦
          if 0 < G.kirchhoffEigenfreq j then
            (ψ₁ + ψ₂) (G.kirchhoffEigenfreq j) + (ψ₁ + ψ₂) (-G.kirchhoffEigenfreq j)
          else 0) =
          fun j : ℕ ↦
            (if 0 < G.kirchhoffEigenfreq j then
              ψ₁ (G.kirchhoffEigenfreq j) + ψ₁ (-G.kirchhoffEigenfreq j) else 0) +
            (if 0 < G.kirchhoffEigenfreq j then
              ψ₂ (G.kirchhoffEigenfreq j) + ψ₂ (-G.kirchhoffEigenfreq j) else 0) := by
        ext j
        split_ifs
        · simp only [add_apply]; ring
        · simp
      rw [hcongr, (summable_kirchhoffSpectralTerm G ψ₁).tsum_add
        (summable_kirchhoffSpectralTerm G ψ₂), add_apply]
      ring)
    (fun c ψ ↦ by
      have hcongr : (fun j : ℕ ↦
          if 0 < G.kirchhoffEigenfreq j then
            (c • ψ) (G.kirchhoffEigenfreq j) + (c • ψ) (-G.kirchhoffEigenfreq j)
          else 0) =
          fun j : ℕ ↦ c •
            (if 0 < G.kirchhoffEigenfreq j then
              ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j) else 0) := by
        ext j
        split_ifs
        · simp only [smul_apply, smul_eq_mul]; ring
        · simp
      rw [hcongr, (summable_kirchhoffSpectralTerm G ψ).tsum_const_smul c]
      simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
      ring)
    (by
      let s : Finset (ℕ × ℕ) := {(0, 0), (2, 0)}
      let S : ℝ := ∑' j : ℕ, (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹
      have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      refine ⟨s, 2 + 4 * S, by positivity, fun ψ ↦ ?_⟩
      let M : ℝ := s.sup (schwartzSeminormFamily ℂ ℝ ℂ) ψ
      have hp0 : SchwartzMap.seminorm ℂ 0 0 ψ ≤ M :=
        Seminorm.le_def.mp
          (Finset.le_sup (s := s) (f := schwartzSeminormFamily ℂ ℝ ℂ) (b := (0, 0))
            (by simp [s])) ψ
      have hp2 : SchwartzMap.seminorm ℂ 2 0 ψ ≤ M :=
        Seminorm.le_def.mp
          (Finset.le_sup (s := s) (f := schwartzSeminormFamily ℂ ℝ ℂ) (b := (2, 0))
            (by simp [s])) ψ
      have h0 : ‖2 * ψ 0‖ ≤ 2 * M := by
        rw [norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℂ ψ 0).trans hp0)
          zero_le_two
      have htsum : ‖∑' j : ℕ,
          if 0 < G.kirchhoffEigenfreq j then
            ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
          else 0‖ ≤ 4 * S * M := by
        refine (norm_tsum_le_tsum_norm (summable_norm_kirchhoffSpectralTerm G ψ)).trans ?_
        calc
          ∑' j : ℕ, ‖if 0 < G.kirchhoffEigenfreq j then
              ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j) else 0‖
            ≤ ∑' j : ℕ, 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) *
                (1 + G.kirchhoffEigenfreq j ^ 2)⁻¹ :=
              (summable_norm_kirchhoffSpectralTerm G ψ).tsum_le_tsum
                (norm_kirchhoffSpectralTerm_le G ψ)
                ((summable_inv_one_add_kirchhoffEigenfreq_sq G).mul_left _)
          _ = 2 * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ 2 0 ψ) * S :=
              tsum_mul_left
          _ ≤ 2 * (M + M) * S :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (add_le_add hp0 hp2) zero_le_two) hS_nn
          _ = 4 * S * M := by ring
      exact (norm_add_le _ _).trans ((add_le_add h0 htsum).trans_eq (by ring)))

/-- Pointwise evaluation formula for `MetricGraph.kirchhoffSpectralDist` on `ψ : 𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem kirchhoffSpectralDist_apply (G : MetricGraph V BEdge Empty) (ψ : 𝓢(ℝ, ℂ)) :
    G.kirchhoffSpectralDist ψ =
      2 * ψ 0 + ∑' j : ℕ,
        if 0 < G.kirchhoffEigenfreq j then
          ψ (G.kirchhoffEigenfreq j) + ψ (-G.kirchhoffEigenfreq j)
        else 0 := by rfl

/-- On a connected compact rayless metric multigraph, the positive-mode series
$m \mapsto \psi(k_{m+1}) + \psi(-k_{m+1})$ is summable in `ℂ` for every `ψ : 𝓢(ℝ, ℂ)`. -/
theorem summable_kirchhoffSpectralTerm_succ_of_isConnected {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    Summable (fun m : ℕ ↦
      ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))) := by
  have hshift := (summable_nat_add_iff 1).mpr (summable_kirchhoffSpectralTerm G ψ)
  refine hshift.congr fun m ↦ ?_
  have hpos : 0 < G.kirchhoffEigenfreq (m + 1) :=
    (kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.le_add_left 1 m)
  exact ite_eq_left_iff.mpr fun h ↦ (h hpos).elim

/-- On a connected compact rayless metric multigraph, $k_0 = 0$ is the unique zero eigenfrequency
and `G.kirchhoffSpectralDist ψ` simplifies to
$2\psi(0) + \sum_{m=0}^\infty (\psi(k_{m+1}) + \psi(-k_{m+1}))$. -/
theorem kirchhoffSpectralDist_apply_of_isConnected {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) (ψ : 𝓢(ℝ, ℂ)) :
    G.kirchhoffSpectralDist ψ =
      2 * ψ 0 + ∑' m : ℕ,
        (ψ (G.kirchhoffEigenfreq (m + 1)) + ψ (-G.kirchhoffEigenfreq (m + 1))) := by
  rw [kirchhoffSpectralDist_apply, (summable_kirchhoffSpectralTerm G ψ).tsum_eq_zero_add]
  simp only [G.kirchhoffEigenfreq_zero, lt_irrefl, ↓reduceIte, zero_add]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hpos : 0 < G.kirchhoffEigenfreq (m + 1) :=
    (kirchhoffEigenfreq_pos_iff hG (m + 1)).mpr (Nat.le_add_left 1 m)
  exact ite_eq_left_iff.mpr fun h ↦ (h hpos).elim

end SpectralDistribution

end MetricGraph

module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# Grisvard's Polyhedral $H^2$ Identity, Open-Facet Regularity, and Box Presentations

This module proves Grisvard's classical $L^2$ Hessian--Laplacian identity on bounded open convex
polyhedra, establishes local $H^2$ elliptic regularity up to every open facet away from the
codimension-two ridge locus, and formulates open orthogonal polyhedral boxes together with their
canonical $2|\iota|$-facet unit-normal half-space presentations:

1. **Grisvard's classical $L^2$ Hessian--Laplacian identity on polyhedra**: on a bounded open convex
   polyhedron $\Omega(\nu, c)$ in a finite-dimensional real Hilbert space $F$ with pairwise distinct
   unit outer normals, every $u \in C^3(F; \mathbb{R})$ constant or normal-derivative-free on each
   open facet $\Gamma_i^\circ(\nu, c)$ satisfies
   $\int_{\Omega(\nu, c)} \lVert D(\nabla u) \rVert_{\mathrm{HS}}^2 =
   \int_{\Omega(\nu, c)} (\Delta u)^2$.
2. **Local $H^2$ regularity up to every open facet**: away from the codimension-two ridge locus
   $\Sigma(\nu, c)$, every weak Dirichlet solution $u \in H^1_0(\Omega)$ of a uniformly elliptic
   second-order PDE with Lipschitz principal part restricts to $W^{2,2}(\Omega \cap V)$.
3. **Orthogonal polyhedral boxes**: `TauCeti.polyhedronBox a b` and its canonical signed-coordinate
   unit-normal presentation `(TauCeti.polyhedronBoxNormal, TauCeti.polyhedronBoxThreshold a b)`.

## Main declarations

* `TauCeti.setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_sq_laplacian`,
  `TauCeti.setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_of_eq_zero_on_facets`.
* `TauCeti.openPolyhedron_sdiff_polyhedronRidgeLocus`,
  `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_openPolyhedron`,
  `TauCeti.PDE.exists_lowerOrder_eq_restrictL_openPolyhedron_laplacian`.
* `TauCeti.polyhedronBox`, `TauCeti.polyhedronBox_def`, `TauCeti.coe_polyhedronBox`,
  `TauCeti.mem_polyhedronBox_iff`, `TauCeti.isBounded_polyhedronBox`,
  `TauCeti.nonempty_polyhedronBox`, `TauCeti.polyhedronBoxNormal`,
  `TauCeti.polyhedronBoxNormal_def`, `TauCeti.polyhedronBoxThreshold`,
  `TauCeti.polyhedronBoxThreshold_def`, `TauCeti.openPolyhedron_polyhedronBox`,
  `TauCeti.openPolyhedronOpens_polyhedronBox`.

## References

* Xiaofeng Xu, Lian Zhang, Yin Shi, Long-Qing Chen, Jinchao Xu, *Integral boundary conditions in
  phase field models*, arXiv:2108.06769 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Real RealInnerProductSpace Topology

namespace TauCeti

/-! ### Part (a): Grisvard's classical $L^2$ Hessian--Laplacian identity on polyhedra -/

section GrisvardClassicalIdentity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Finite ι]

/-- **Grisvard's classical $L^2$ Hessian--Laplacian identity on bounded open convex polyhedra.**
Let `(ν, c)` be a finite unit-normal half-space presentation on `F` with pairwise distinct outer
normals cutting out a bounded open convex polyhedron `openPolyhedron ν c`. For every `u ∈ C³(F; ℝ)`
such that on each open facet `openPolyhedronFacet ν c i` either `u` is constant or
`⟪∇ u x, ν i⟫ = 0`, the integrated squared Hilbert--Schmidt norm of the Hessian equals the
integrated squared Laplacian:
`∫_{openPolyhedron ν c} ‖iteratedGradientChain u 1 x‖_HS^2 = ∫_{openPolyhedron ν c} (Δ u x)^2`. -/
theorem setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_sq_laplacian {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℝ} (hu : ContDiff ℝ 3 u)
    (hbc : ∀ i : ι, (∃ c₀ : ℝ, ∀ x ∈ openPolyhedronFacet ν c i, u x = c₀) ∨
      (∀ x ∈ openPolyhedronFacet ν c i, ⟪∇ u x, ν i⟫ = 0)) :
    ∫ x in openPolyhedron ν c, (iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2 =
      ∫ x in openPolyhedron ν c, (Δ u x) ^ 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd
    (contDiff_bochnerReillyField hu)
  simp_rw [fun x ↦ trace_fderiv_bochnerReillyField (x := x) hu.contDiffAt] at hgg
  let b := stdOrthonormalBasis ℝ F
  have hH_cont : Continuous (iteratedGradientChain u 1) :=
    (contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_iteratedGradientChain (x := x) (m := 0) (j := 1)
      hu.contDiffAt (by norm_num) : ContDiff ℝ 0 (iteratedGradientChain u 1)).continuous
  have hint_on : ∀ {g : F → ℝ}, Continuous g → IntegrableOn g (openPolyhedron ν c) :=
    fun hg ↦ (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hΔ_cont : Continuous (Δ u) := by
    have heq : Δ u = fun x ↦ ∑ k, ⟪b k, iteratedGradientChain u 1 x (b k)⟫ := by
      ext x; rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    rw [heq]; fun_prop
  have hHS_cont : Continuous (fun x ↦ (iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2) := by
    rw [funext fun x ↦ sq_hilbertSchmidtNorm_eq_sum (iteratedGradientChain u 1 x) b]; fun_prop
  rw [integral_sub (hint_on (g := fun x ↦ (Δ u x) ^ 2) (hΔ_cont.pow 2)) (hint_on hHS_cont)] at hgg
  have hrhs0 : ∀ i : ι,
      ∫ x in polyhedronFacet ν c i, ⟪bochnerReillyField u x, ν i⟫ ∂μHE[finrank ℝ F - 1] = 0 := by
    intro i
    have hdiff := euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
    have hopen_rest : IsOpen (⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val}) :=
      isOpen_iInter_of_finite fun j ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hmeas_open : MeasurableSet (openPolyhedronFacet ν c i) := by
      rw [show openPolyhedronFacet ν c i =
          polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} by
        ext z; simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff,
          mem_iInter, mem_ofPred_eq, Subtype.forall, and_assoc]]
      exact (measurableSet_polyhedronFacet ν c i).inter hopen_rest.measurableSet
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_polyhedronFacet ν c i).nullMeasurableSet
      (show openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i from fun x hx ↦ ⟨hx.1, hx.2.1⟩)
      (measure_eq_zero_iff_ae_notMem.1 hdiff |>.mono fun x hx hxs ↦ absurd hxs hx)]
    refine (setIntegral_congr_fun hmeas_open (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans (by simp)
    obtain ⟨δ, hδ, -, hfr_ball⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hx
    set U_x : Set F := ball x δ ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val}
    have hUx_sub : U_x ∩ {z : F | ⟪z, ν i⟫ = c i} ⊆ openPolyhedronFacet ν c i :=
      fun z ⟨⟨hz_b, hz_r⟩, hzi⟩ ↦
        ⟨(hfr_ball.symm.subset ⟨hzi, hz_b⟩).1, hzi, fun j hji ↦ mem_iInter.1 hz_r ⟨j, hji⟩⟩
    exact inner_bochnerReillyField_eq_zero_on_hyperplane (hν i) (isOpen_ball.inter hopen_rest)
      ⟨mem_ball_self hδ, mem_iInter.2 fun ⟨j, hji⟩ ↦ hx.2.2 j hji⟩ hx.2.1
      (hu.of_le (by norm_num)).contDiffAt
      ((hbc i).imp (fun ⟨c₀, hc₀⟩ z hz ↦ (hc₀ z (hUx_sub hz)).trans (hc₀ x hx).symm)
        fun hneu z hz ↦ hneu z (hUx_sub hz))
  simp_rw [hrhs0, Finset.sum_const_zero] at hgg
  linarith

/-- Homogeneous Dirichlet specialization of Grisvard's $L^2$ Hessian--Laplacian identity when `u`
vanishes on every facet `polyhedronFacet ν c i`. -/
theorem setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_of_eq_zero_on_facets
    {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℝ} (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ i : ι, ∀ x ∈ polyhedronFacet ν c i, u x = 0) :
    ∫ x in openPolyhedron ν c, (iteratedGradientChain u 1 x).hilbertSchmidtNorm ^ 2 =
      ∫ x in openPolyhedron ν c, (Δ u x) ^ 2 :=
  setIntegral_openPolyhedron_sq_hilbertSchmidtNorm_eq_sq_laplacian hν hdist c hbdd hu
    fun i ↦ Or.inl ⟨0, fun x hx ↦ hu0 i x ⟨hx.1, hx.2.1⟩⟩

end GrisvardClassicalIdentity

/-! ### Part (b): Local $H^2$ regularity up to every open facet of a polyhedron -/

section RidgeSdiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {κ : Type*} [Finite κ]

/-- Because `polyhedronRidgeLocus ν c` lies in `frontier (openPolyhedron ν c)` and
`openPolyhedron ν c` is open, removing the singular ridge locus leaves `openPolyhedron ν c`
unchanged. -/
@[simp]
theorem openPolyhedron_sdiff_polyhedronRidgeLocus (ν : κ → F) (c : κ → ℝ) :
    openPolyhedron ν c \ polyhedronRidgeLocus ν c = openPolyhedron ν c := by
  refine sdiff_eq_left.2 (disjoint_left.2 fun x hxΩ hxr ↦ ?_)
  obtain ⟨i, j, -, ⟨hx_fr, -⟩, -⟩ := mem_polyhedronRidgeLocus_iff.1 hxr
  rw [(isOpen_openPolyhedron ν c).frontier_eq] at hx_fr
  exact hx_fr.2 hxΩ

end RidgeSdiff

namespace PDE

section FacetRegularityHelpers

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private lemma exists_smul_mem_w1p0 {Omega : Opens (EuclideanSpace ℝ ι)} (u : W1p0 mu Omega 2)
    (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ v : W1p0 mu Omega 2,
      W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
        fun z ↦ ψ z * W1p.value (u : W1p mu Omega 2) z := by
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hψM' : ∀ z ∈ Omega, |ψ z| ≤ M := fun z _ ↦ hψM z
  have hgM' : ∀ z ∈ Omega, ‖∇ ψ z‖ ≤ M := fun z _ ↦ hgM z
  have hmem : W1p.contDiffSMul ψ hψ hM hψM' hgM' (u : W1p mu Omega 2) ∈
      w1p0Submodule mu Omega 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule hψ hM hψM' hgM' u.property
  refine ⟨⟨W1p.contDiffSMul ψ hψ hM hψM' hgM' (u : W1p mu Omega 2),
    (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hmem⟩, ?_⟩
  filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM' hgM' (u : W1p mu Omega 2)] with z hz
  exact hz.trans (smul_eq_mul _ _)

private lemma exists_w22_empty {Omega B : Opens (EuclideanSpace ℝ ι)}
    (hempty : ((Omega ⊓ B : Opens _) : Set (EuclideanSpace ℝ ι)) = ∅)
    (u : W1p mu Omega 2) :
    ∃ Wx : Wkp mu (Omega ⊓ B) 2 2,
      Wkp.lowerOrder 1 Wx = W1p.restrictL (inf_le_left : Omega ⊓ B ≤ Omega) u := by
  refine ⟨0, ?_⟩
  apply W1p.ext_value
  apply Lp.ext
  have hbot : ae (mu.restrict ((Omega ⊓ B : Opens _) : Set _)) = ⊥ :=
    ae_eq_bot.2 (by rw [hempty, Measure.restrict_empty])
  rw [hbot]
  exact eventually_bot

private lemma exists_w22_glue_of_pointwise
    {Omega V : Opens (EuclideanSpace ℝ ι)} {u : W1p mu Omega 2}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hpt : ∀ x ∈ closure (V : Set (EuclideanSpace ℝ ι)),
      ∃ r > 0, ∃ Wx : Wkp mu (Omega ⊓ ⟨ball x r, isOpen_ball⟩) 2 2,
        Wkp.lowerOrder 1 Wx =
          W1p.restrictL (inf_le_left : Omega ⊓ ⟨ball x r, isOpen_ball⟩ ≤ Omega) u) :
    ∃ W : Wkp mu (Omega ⊓ V) 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u := by
  choose r hr Wx hWx using hpt
  obtain ⟨s, hs_cov⟩ := hV.elim_nhds_subcover' (fun x hx ↦ ball x (r x hx))
    fun x hx ↦ Metric.ball_mem_nhds x (hr x hx)
  let U_i : s → Opens (EuclideanSpace ℝ ι) :=
    fun i ↦ Omega ⊓ V ⊓ ⟨ball i.val.val (r i.val.val i.val.property), isOpen_ball⟩
  have hle : ∀ i : s, U_i i ≤ Omega ⊓ V := fun _ ↦ inf_le_left
  have hle_ball : ∀ i : s, U_i i ≤
      Omega ⊓ ⟨ball i.val.val (r i.val.val i.val.property), isOpen_ball⟩ :=
    fun _ z ⟨⟨hzΩ, _⟩, hzb⟩ ↦ ⟨hzΩ, hzb⟩
  have hcov : Omega ⊓ V ≤ ⨆ i : s, U_i i := by
    rw [Opens.le_iSup_iff_subset_iUnion]
    intro x ⟨hxΩ, hxV⟩
    obtain ⟨p, hp_s, hxp⟩ := mem_iUnion₂.1 (hs_cov (subset_closure hxV))
    exact mem_iUnion.2 ⟨⟨p, hp_s⟩, ⟨hxΩ, hxV⟩, hxp⟩
  let w : ∀ i : s, Wkp mu (U_i i) 2 2 :=
      fun i ↦ Wkp.restrictL (hle_ball i) 2 (Wx i.val.val i.val.property)
  have hw_low : ∀ i : s, Wkp.lowerOrder 1 (w i) =
      W1p.restrictL ((hle i).trans inf_le_left) u := by
    intro i
    dsimp only [w]
    rw [Wkp.lowerOrder_restrictL, hWx i.val.val i.val.property, Wkp.restrictL_one]
    exact W1p.restrictL_restrictL inf_le_left (hle_ball i) u
  have hcompat : ∀ i j : s,
      Wkp.restrictL (inf_le_left : U_i i ⊓ U_i j ≤ U_i i) 2 (w i) =
        Wkp.restrictL (inf_le_right : U_i i ⊓ U_i j ≤ U_i j) 2 (w j) := by
    intro i j
    apply Wkp.ext_lowerOrder 1
    rw [Wkp.lowerOrder_restrictL (inf_le_left : U_i i ⊓ U_i j ≤ U_i i) 1 (w i),
      Wkp.lowerOrder_restrictL (inf_le_right : U_i i ⊓ U_i j ≤ U_i j) 1 (w j),
      hw_low i, hw_low j, Wkp.restrictL_one, Wkp.restrictL_one]
    exact (W1p.restrictL_restrictL ((hle i).trans inf_le_left) inf_le_left u).trans
      (W1p.restrictL_restrictL ((hle j).trans inf_le_left) inf_le_right u).symm
  obtain ⟨W, hW_res, -⟩ := Wkp.exists_glue_of_restrictL_eq hle hcov 2 w hcompat
  refine ⟨W, ?_⟩
  refine Wkp.ext_of_restrictL_eq hle hcov 1 fun i ↦ ?_
  rw [← Wkp.lowerOrder_restrictL, hW_res i, hw_low i, Wkp.restrictL_one]
  exact (W1p.restrictL_restrictL inf_le_left (hle i) u).symm

end FacetRegularityHelpers

section FacetRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Finite κ]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

private lemma exists_w22_interior_ball
    {Omega : Opens (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} {δ : ℝ}
    (hδ : 0 < δ) (hball : ball x δ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun z ↦ matrixBilinearForm (a z))
      (Omega : Set (EuclideanSpace ℝ ι)))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc₀ : MemLp c₀ ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu_eq : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c₀ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ z in Omega, f z * W1p.value (v : W1p mu Omega 2) z ∂mu) :
    ∃ Wx : Wkp mu (Omega ⊓ ⟨ball x (δ / 2), isOpen_ball⟩) 2 2,
      Wkp.lowerOrder 1 Wx =
        W1p.restrictL (inf_le_left : Omega ⊓ ⟨ball x (δ / 2), isOpen_ball⟩ ≤ Omega)
          (u : W1p mu Omega 2) := by
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (δ / 2), isOpen_ball⟩
  have hBcl : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hδ)).trans hball)
  have hlocK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      (fun z ↦ matrixBilinearForm (a z)) :=
    fun _ _ ↦ ⟨K, Omega, self_mem_nhdsWithin, hK⟩
  obtain ⟨U, hU⟩ := ha.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn hlocK hb hc₀ hu_eq
    ((isCompact_closedBall x (δ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall) hBcl
  refine ⟨Wkp.restrictL (inf_le_right : Omega ⊓ B ≤ B) 2 U, ?_⟩
  rw [Wkp.lowerOrder_restrictL, hU, Wkp.restrictL_one]
  exact W1p.restrictL_restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hBcl))
    (inf_le_right : Omega ⊓ B ≤ B) (u : W1p mu Omega 2)

private lemma exists_w22_facet_ball
    {Omega : Opens (EuclideanSpace ℝ ι)} {x ν₀ : EuclideanSpace ℝ ι} {c_val δ : ℝ}
    (hδ : 0 < δ) (hν₀ : ‖ν₀‖ = 1)
    (hΩ_ball : (Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x δ =
      {z : EuclideanSpace ℝ ι | ⟪z, ν₀⟫ < c_val} ∩ ball x δ)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun z ↦ matrixBilinearForm (a z))
      (Omega : Set (EuclideanSpace ℝ ι)))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc₀ : MemLp c₀ ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    (hu_eq : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a b c₀ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
      ∫ z in Omega, f z * W1p.value (v : W1p mu Omega 2) z ∂mu) :
    ∃ Wx : Wkp mu (Omega ⊓ ⟨ball x (δ / 2), isOpen_ball⟩) 2 2,
      Wkp.lowerOrder 1 Wx =
        W1p.restrictL (inf_le_left : Omega ⊓ ⟨ball x (δ / 2), isOpen_ball⟩ ≤ Omega)
          (u : W1p mu Omega 2) := by
  let U_ball : Opens (EuclideanSpace ℝ ι) := ⟨ball x δ, isOpen_ball⟩
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (δ / 2), isOpen_ball⟩
  let H : Opens (EuclideanSpace ℝ ι) :=
    ⟨{z | -c_val < ⟪z, -ν₀⟫},
      isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  have hν_ne : -ν₀ ≠ 0 := neg_ne_zero.2 (norm_ne_zero_iff.1 (hν₀ ▸ one_ne_zero))
  have hH_mem : ∀ z, z ∈ H ↔ -c_val < ⟪z, -ν₀⟫ := fun _ ↦ Iff.rfl
  have hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U_ball =
      (H : Set (EuclideanSpace ℝ ι)) ∩ U_ball := by
    change (Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x δ =
      {z | -c_val < ⟪z, -ν₀⟫} ∩ ball x δ
    refine hΩ_ball.trans ?_
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, inner_neg_right, neg_lt_neg_iff]
  have hB_cpt : IsCompact (closure (B : Set (EuclideanSpace ℝ ι))) :=
    (isCompact_closedBall x (δ / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hBU : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ U_ball :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hδ))
  exact (ha.mono_set inter_subset_left).exists_lowerOrder_eq_restrictL_of_halfSpace
    hν_ne hH_mem hΩU (hK.mono inter_subset_left) hb hc₀ hu_eq
    (fun ψ hψ hψc _ ↦ exists_smul_mem_w1p0 u ψ hψ hψc) hB_cpt hBU

/-- **Local $H^2$ regularity up to every open facet of a polyhedron.** Let `(ν, c)` be a finite
unit-normal half-space presentation on `EuclideanSpace ℝ ι` with `Ω = openPolyhedronOpens ν c`.
Let `a` be uniformly elliptic and Lipschitz on `openPolyhedron ν c \ polyhedronRidgeLocus ν c`
(`= openPolyhedron ν c`), let `b, c₀ ∈ L^∞(Ω)`, and let `u ∈ W^{1,2}_0(Ω)` be a weak Dirichlet
solution of `-div(a ∇u) + ⟨b, ∇u⟩ + c₀ u = f` with `f ∈ L^2(Ω)`. Then for every open set `V` with
compact closure disjoint from `polyhedronRidgeLocus ν c` (allowing `closure V` to meet all open
facets freely), the restriction `u|_{Ω ⊓ V}` is the first-order part of an element of
`W^{2,2}(Ω ⊓ V)`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_openPolyhedron
    {ν : κ → EuclideanSpace ℝ ι} (hν : ∀ k, ‖ν k‖ = 1) {c : κ → ℝ}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : UniformlyEllipticOn (openPolyhedron ν c \ polyhedronRidgeLocus ν c) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      (openPolyhedron ν c \ polyhedronRidgeLocus ν c))
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c₀ : EuclideanSpace ℝ ι → ℝ}
    (hb : MemLp b ⊤ (mu.restrict (openPolyhedronOpens ν c)))
    (hc₀ : MemLp c₀ ⊤ (mu.restrict (openPolyhedronOpens ν c)))
    {f : Lp ℝ 2 (mu.restrict (openPolyhedronOpens ν c))}
    {u : W1p0 mu (openPolyhedronOpens ν c) 2}
    (hu : IsWeakSolutionDirichlet a b c₀ f u)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hV_disj : Disjoint (closure (V : Set (EuclideanSpace ℝ ι))) (polyhedronRidgeLocus ν c)) :
    ∃ W : Wkp mu (openPolyhedronOpens ν c ⊓ V) 2 2,
      Wkp.lowerOrder 1 W =
        W1p.restrictL (inf_le_left : openPolyhedronOpens ν c ⊓ V ≤ openPolyhedronOpens ν c)
          (u : W1p mu (openPolyhedronOpens ν c) 2) := by
  rw [openPolyhedron_sdiff_polyhedronRidgeLocus] at ha hK
  have hu_eq := (isWeakSolutionDirichlet_iff f u).1 hu
  refine exists_w22_glue_of_pointwise hV fun x hxV ↦ ?_
  by_cases hxΩ : x ∈ openPolyhedron ν c
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_openPolyhedron ν c) x hxΩ
    exact ⟨δ / 2, half_pos hδ,
      exists_w22_interior_ball (Omega := openPolyhedronOpens ν c) hδ hball ha hK hb hc₀ hu_eq⟩
  · by_cases hxcl : x ∈ closure (openPolyhedron ν c)
    · have hxfr : x ∈ frontier (openPolyhedron ν c) := by
        rw [(isOpen_openPolyhedron ν c).frontier_eq]
        exact ⟨hxcl, hxΩ⟩
      rcases (frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus ν c).subset
          hxfr with hfacet | hridge
      · obtain ⟨k, hxk⟩ := mem_iUnion.1 hfacet
        obtain ⟨δ, hδ, hΩ_ball, -⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hxk
        exact ⟨δ / 2, half_pos hδ,
          exists_w22_facet_ball (Omega := openPolyhedronOpens ν c) hδ (hν k) hΩ_ball ha hK hb hc₀
            hu_eq⟩
      · exact absurd hridge (disjoint_left.1 hV_disj hxV)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hxcl
      refine ⟨r, hr, exists_w22_empty ?_ (u : W1p mu (openPolyhedronOpens ν c) 2)⟩
      ext z
      simp only [Opens.coe_inf, coe_openPolyhedronOpens, mem_inter_iff, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hzΩ hzB ↦ hball hzB (subset_closure hzΩ)

/-- Specialization of local polyhedral facet regularity to the homogeneous Dirichlet Poisson
problem `-Δ u = f` (`a ≡ 1`, `b = 0`, `c₀ = 0`). -/
theorem exists_lowerOrder_eq_restrictL_openPolyhedron_laplacian
    {ν : κ → EuclideanSpace ℝ ι} (hν : ∀ k, ‖ν k‖ = 1) {c : κ → ℝ}
    {f : Lp ℝ 2 (mu.restrict (openPolyhedronOpens ν c))}
    {u : W1p0 mu (openPolyhedronOpens ν c) 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {V : Opens (EuclideanSpace ℝ ι)} (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hV_disj : Disjoint (closure (V : Set (EuclideanSpace ℝ ι))) (polyhedronRidgeLocus ν c)) :
    ∃ W : Wkp mu (openPolyhedronOpens ν c ⊓ V) 2 2,
      Wkp.lowerOrder 1 W =
        W1p.restrictL (inf_le_left : openPolyhedronOpens ν c ⊓ V ≤ openPolyhedronOpens ν c)
          (u : W1p mu (openPolyhedronOpens ν c) 2) :=
  (uniformlyEllipticOn_const_one_one _).exists_lowerOrder_eq_restrictL_openPolyhedron hν
    ((LipschitzWith.const _).lipschitzOnWith (K := 0)) MemLp.zero MemLp.zero hu hV
    hV_disj

end FacetRegularity

end PDE

/-! ### Part (c): Orthogonal polyhedral boxes and global $H^2$ regularity -/

section PolyhedronBox

variable {ι : Type*} [Fintype ι]

/-- The open orthogonal polyhedral box `{x ∈ EuclideanSpace ℝ ι | ∀ m, a m < x m ∧ x m < b m}`
associated with coordinate bounds `a b : ι → ℝ`. -/
@[expose]
def polyhedronBox (a b : ι → ℝ) : Opens (EuclideanSpace ℝ ι) :=
  ⟨{x | ∀ m, a m < x m ∧ x m < b m},
    by
      have heq : {x : EuclideanSpace ℝ ι | ∀ m, a m < x m ∧ x m < b m} =
          ⋂ m : ι, {x : EuclideanSpace ℝ ι | a m < x m ∧ x m < b m} := by ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun m ↦
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ m)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ m) continuous_const)⟩

/-- Explicit definition of `TauCeti.polyhedronBox`. -/
theorem polyhedronBox_def (a b : ι → ℝ) :
    polyhedronBox a b = ⟨{x | ∀ m, a m < x m ∧ x m < b m}, (polyhedronBox a b).isOpen⟩ :=
  rfl

/-- Coercion of `TauCeti.polyhedronBox` to `Set (EuclideanSpace ℝ ι)`. -/
@[simp, grind =]
theorem coe_polyhedronBox (a b : ι → ℝ) :
    (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) = {x | ∀ m, a m < x m ∧ x m < b m} :=
  rfl

/-- Pointwise coordinate membership in `TauCeti.polyhedronBox`. -/
@[simp, grind =]
theorem mem_polyhedronBox_iff {a b : ι → ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ polyhedronBox a b ↔ ∀ m, a m < x m ∧ x m < b m :=
  Iff.rfl

/-- Every orthogonal box `polyhedronBox a b` is bounded in `EuclideanSpace ℝ ι`. -/
theorem isBounded_polyhedronBox (a b : ι → ℝ) :
    IsBounded (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) := by
  set M := ∑ m : ι, (|a m| + |b m|) ^ 2
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt M, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ ↦ ?_)
  have hxm := hx m
  have habs : |x m| ≤ |a m| + |b m| := abs_le.2
    ⟨by linarith [neg_abs_le (a m), abs_nonneg (b m), hxm.1],
     by linarith [abs_nonneg (a m), le_abs_self (b m), hxm.2]⟩
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- When `a m < b m` for every `m`, `polyhedronBox a b` is nonempty (witnessed by the midpoint
`m ↦ (a m + b m) / 2`). -/
theorem nonempty_polyhedronBox {a b : ι → ℝ} (hab : ∀ m, a m < b m) :
    (polyhedronBox a b : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨WithLp.toLp 2 fun m ↦ (a m + b m) / 2, fun m ↦ by
    change a m < (a m + b m) / 2 ∧ (a m + b m) / 2 < b m
    constructor <;> linarith [hab m]⟩

end PolyhedronBox

section PolyhedronBoxPresentation

variable {ι : Type*}

/-- Signed coordinate outer unit normals `± e_m` indexing the `2|ι|` half-spaces of an orthogonal
box in `EuclideanSpace ℝ ι`. -/
@[expose]
def polyhedronBoxNormal [DecidableEq ι] : ι ⊕ ι → EuclideanSpace ℝ ι
  | Sum.inl m => EuclideanSpace.single m 1
  | Sum.inr m => -EuclideanSpace.single m 1

/-- Explicit definition of `TauCeti.polyhedronBoxNormal`. -/
theorem polyhedronBoxNormal_def [DecidableEq ι] :
    polyhedronBoxNormal (ι := ι) =
      Sum.elim (fun m ↦ EuclideanSpace.single m 1) (fun m ↦ -EuclideanSpace.single m 1) := by
  ext i m; cases i <;> rfl

/-- Half-space thresholds (`b m` on `+e_m`, `-a m` on `-e_m`) cutting out `polyhedronBox a b`. -/
@[expose]
def polyhedronBoxThreshold (a b : ι → ℝ) : ι ⊕ ι → ℝ
  | Sum.inl m => b m
  | Sum.inr m => -a m

/-- Explicit definition of `TauCeti.polyhedronBoxThreshold`. -/
theorem polyhedronBoxThreshold_def (a b : ι → ℝ) :
    polyhedronBoxThreshold a b = Sum.elim b (-a) := by
  ext i; cases i <;> rfl

/-- On `Sum.inl m`, `polyhedronBoxNormal` returns the `+m`-th standard basis unit vector. -/
@[simp, grind =]
theorem polyhedronBoxNormal_inl [DecidableEq ι] (m : ι) :
    polyhedronBoxNormal (Sum.inl m) = EuclideanSpace.single m 1 :=
  rfl

/-- On `Sum.inr m`, `polyhedronBoxNormal` returns the negated `m`-th standard basis unit vector. -/
@[simp, grind =]
theorem polyhedronBoxNormal_inr [DecidableEq ι] (m : ι) :
    polyhedronBoxNormal (Sum.inr m) = -EuclideanSpace.single m 1 :=
  rfl

/-- On `Sum.inl m`, `polyhedronBoxThreshold a b` returns the upper bound `b m`. -/
@[simp, grind =]
theorem polyhedronBoxThreshold_inl (a b : ι → ℝ) (m : ι) :
    polyhedronBoxThreshold a b (Sum.inl m) = b m :=
  rfl

/-- On `Sum.inr m`, `polyhedronBoxThreshold a b` returns the negated lower bound `-a m`. -/
@[simp, grind =]
theorem polyhedronBoxThreshold_inr (a b : ι → ℝ) (m : ι) :
    polyhedronBoxThreshold a b (Sum.inr m) = -a m :=
  rfl

/-- Every signed coordinate normal `polyhedronBoxNormal i` has Euclidean norm `1`. -/
@[simp]
theorem norm_polyhedronBoxNormal [Fintype ι] [DecidableEq ι] (i : ι ⊕ ι) :
    ‖polyhedronBoxNormal i‖ = 1 := by
  cases i <;> simp

/-- The `2|ι|` signed coordinate normals `polyhedronBoxNormal` are pairwise distinct. -/
theorem pairwise_ne_polyhedronBoxNormal [DecidableEq ι] :
    Pairwise fun i j : ι ⊕ ι ↦ polyhedronBoxNormal i ≠ polyhedronBoxNormal j := by
  rintro (k | k) (m | m) hij h_eq
  · have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) h_eq
    simp [polyhedronBoxNormal, show k ≠ m from fun h ↦ hij (congrArg Sum.inl h)] at this
  · have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) h_eq
    by_cases hkm : k = m
    · subst hkm; simp [polyhedronBoxNormal] at this; norm_num at this
    · simp [polyhedronBoxNormal, hkm] at this
  · have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) h_eq
    by_cases hkm : k = m
    · subst hkm; simp [polyhedronBoxNormal] at this; norm_num at this
    · simp [polyhedronBoxNormal, hkm] at this
  · have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) h_eq
    simp [polyhedronBoxNormal, show k ≠ m from fun h ↦ hij (congrArg Sum.inr h)] at this

/-- The half-space presentation `(polyhedronBoxNormal, polyhedronBoxThreshold a b)` cuts out
`polyhedronBox a b`. -/
theorem openPolyhedron_polyhedronBox [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    openPolyhedron (polyhedronBoxNormal (ι := ι)) (polyhedronBoxThreshold a b) =
      (polyhedronBox a b : Set (EuclideanSpace ℝ ι)) := by
  ext x
  simp only [mem_openPolyhedron_iff, Sum.forall, polyhedronBoxNormal_inl, polyhedronBoxNormal_inr,
    polyhedronBoxThreshold_inl, polyhedronBoxThreshold_inr, EuclideanSpace.inner_single_right,
    inner_neg_right, one_mul, neg_lt_neg_iff, coe_polyhedronBox, mem_ofPred_eq]
  exact ⟨fun ⟨hb, ha⟩ m ↦ ⟨ha m, hb m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩

/-- Bundled `Opens` equality identifying `polyhedronBox a b` with
`openPolyhedronOpens polyhedronBoxNormal (polyhedronBoxThreshold a b)`. -/
theorem openPolyhedronOpens_polyhedronBox [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    openPolyhedronOpens (polyhedronBoxNormal (ι := ι)) (polyhedronBoxThreshold a b) =
      polyhedronBox a b :=
  SetLike.ext' (openPolyhedron_polyhedronBox a b)

end PolyhedronBoxPresentation

end TauCeti

end

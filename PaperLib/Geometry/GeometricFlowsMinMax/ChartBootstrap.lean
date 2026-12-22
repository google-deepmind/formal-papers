/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CoordinateLimits
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chart-Level `C^∞` Bootstrap along Exponentially Decaying Metric Flows

Given a smooth 1-parameter family of Riemannian metrics `g(τ)` with `∂_τ g(τ) = h(τ)` on
`Ioi τ_open` (`τ_open < τ₀`) and exponential decay of all covariant derivatives
`|∇^k_{g(τ)} h(τ)|²_{g(τ)} ≤ C_k exp(-δ_k τ)` for `τ ≥ τ₀`, this module proves by induction on
derivative order `m : ℕ` that on every compact subset `K ⊆ (extChartAt I x₀).target`:
1. all coordinate derivatives `D_z^m g_{ij}(τ, z)` are uniformly bounded on `[τ₀, ∞) × K`,
2. all coordinate derivatives `D_z^m (∇^k h)_σ(τ, z)` decay exponentially on `[τ₀, ∞) × K`,
3. consequently `iteratedFDeriv ℝ m (g_{ij}(τ))` converges uniformly on `K` as `τ → ∞`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Nat RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 2. Chart-Level `C^∞` Bootstrap on Compact Subsets -/

section ChartInduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Smoothness of a chart component of a smooth `(0, p+1)`-form on `(extChartAt I x₀).target`. -/
theorem contDiffOn_covForm_chart_comp [I.Boundaryless]
    {ι : Type*} (b : Module.Basis ι ℝ E) (x₀ : M)
    {p : ℕ} {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (σ : Fin (p + 1) → ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    ContDiffOn ℝ ∞
      (fun w : E ↦ evalCov I M p (T (y w)) (fun k ↦ e.localFrame b (σ k) (y w)))
      (extChartAt I x₀).target := by
  intro e y
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  have hy_src : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hy_base : y z ∈ e.baseSet := by simpa [e] using hy_src
  have hcomp : ContMDiffAt I 𝓘(ℝ) ∞
      (fun q ↦ evalCov I M p (T q) (fun k ↦ e.localFrame b (σ k) q)) (y z) :=
    contMDiffAt_evalCov_of_contMDiffAt (hT (y z)) fun k ↦
      (e.contMDiffOn_localFrame_baseSet ∞ b (σ k)).contMDiffAt
        (e.open_baseSet.mem_nhds hy_base)
  exact (hcomp.comp z ((contMDiffOn_extChartAt_symm x₀ z hz).contMDiffAt
    (hV_open.mem_nhds hz))).contMDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- Joint `C^∞` smoothness in `(τ, z)` of chart metric components `g_{ij}(τ, z)` on
`s ×ˢ (extChartAt I x₀).target`, extracted from joint manifold smoothness of `(τ, x) ↦ g(τ)_x`. -/
theorem contDiffOn_chartMetric_joint [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s : Set ℝ} (hs : IsOpen s)
    (hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (s ×ˢ Set.univ))
    {ι : Type*} (b : Module.Basis ι ℝ E) (x₀ : M) (i j : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ (g p.1).inner (y p.2) (e.localFrame b i (y p.2))
        (e.localFrame b j (y p.2)))
      (s ×ˢ (extChartAt I x₀).target) := by
  intro e y
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  rw [← contMDiffOn_iff_contDiffOn]
  intro p hp
  have hbase : y p.2 ∈ e.baseSet := by simpa [e, y] using (extChartAt I x₀).map_target hp.2
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ Prod.fst p :=
    (contDiff_fst.contDiffAt).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ Prod.snd p :=
    (contDiff_snd.contDiffAt).contMDiffAt
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × E ↦ (q.1, y q.2)) p :=
    hfst.prodMk
      (((contMDiffOn_extChartAt_symm x₀ p.2 hp.2).contMDiffAt
        (hV_open.mem_nhds hp.2)).comp p hsnd)
  have hG_at : ContMDiffAt 𝓘(ℝ, ℝ × E) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (y q.2) ((g q.1).inner (y q.2))) p :=
    (hg_sm.contMDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)).comp p hmap
  have hfr (a : ι) : ContMDiffAt 𝓘(ℝ, ℝ × E) I.tangent ∞
      (fun q : ℝ × E ↦ TotalSpace.mk' E (y q.2) (e.localFrame b a (y q.2))) p :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b a).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).comp p
      (((contMDiffOn_extChartAt_symm x₀ p.2 hp.2).contMDiffAt
        (hV_open.mem_nhds hp.2)).comp p hsnd)
  have h1 := hG_at.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (hfr i)
  have h2 := h1.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
    (E₂ := Bundle.Trivial M ℝ) (hfr j)
  have h3 := ((contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)).1 h2).2
  exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).contMDiffWithinAt

/-- Uniform upper bound on frame vector norms and uniform positive lower bound on the metric
Gram determinant on a compact subset `K ⊆ (extChartAt I x₀).target`, for all `τ ≥ τ₀`. -/
theorem chart_metric_uniform_bounds_on_compact [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, CovForm I M 1 x} {τ₀ C₀ δ₀ : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀)
    (hderiv : ∀ τ ≥ τ₀, ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v) (h τ x u v) τ)
    (hbd0 : ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) 1 (h τ) x ≤ C₀ * Real.exp (-δ₀ * τ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (x₀ : M) {K : Set E} (hKV : K ⊆ (extChartAt I x₀).target) (hK : IsCompact K) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    let G (τ : ℝ) (i j : ι) (w : E) : ℝ :=
      (g τ).inner (y w) (e.localFrame b i (y w)) (e.localFrame b j (y w))
    ∃ C_frame > 0, ∃ c_det > 0, c_det ≤ 1 ∧
      (∀ τ ≥ τ₀, ∀ z ∈ K, ∀ i : ι, G τ i i z ≤ C_frame ^ 2) ∧
      (∀ τ ≥ τ₀, ∀ z ∈ K, c_det ≤ (Matrix.of fun i j ↦ G τ i j z).det) ∧
      (∀ τ ≥ τ₀, ∀ w ∈ (extChartAt I x₀).target,
        0 < (Matrix.of fun i j ↦ G τ i j w).det) := by
  intro e y G
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  let L : ℝ := (2 * Real.sqrt C₀ / δ₀) * Real.exp (-(δ₀ / 2) * τ₀)
  have hequiv (τ : ℝ) (hτ : τ₀ ≤ τ) (x : M) (v : TangentSpace I x) :
      Real.exp (-L) * (g τ₀).inner x v v ≤ (g τ).inner x v v ∧
      (g τ).inner x v v ≤ Real.exp L * (g τ₀).inner x v v :=
    metric_equiv_of_exp_decay_deriv hC₀ hδ₀ hderiv hbd0 hτ x v
  have hG_sm (τ : ℝ) (i j : ι) : ContDiffOn ℝ ∞ (G τ i j) (extChartAt I x₀).target := by
    have h := contDiffOn_covForm_chart_comp (I := I) (M := M) b x₀ (p := 1)
      (T := (g τ).inner) (g τ).contMDiff ![i, j]
    refine h.congr fun w _ ↦ ?_
    dsimp only [G]
    rw [evalCov_succ, evalCov_zero]; rfl
  have hG_symm (τ : ℝ) (w : E) : (Matrix.of fun i j ↦ G τ i j w).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, G]
    exact (g τ).symm (y w) _ _
  have hquad_pos (τ : ℝ) {w : E} (hw : w ∈ (extChartAt I x₀).target) (v : ι → ℝ) (hv : v ≠ 0) :
      0 < v ⬝ᵥ ((Matrix.of fun i j ↦ G τ i j w) *ᵥ v) := by
    have hbase : y w ∈ e.baseSet := by simpa [e, y] using (extChartAt I x₀).map_target hw
    let u : TangentSpace I (y w) := ∑ i : ι, v i • e.localFrame b i (y w)
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hv; ext i
      have hlin : ∑ j : ι, v j • (e.basisAt b hbase) j = 0 := by
        simpa only [u, ← e.localFrame_apply_of_mem_baseSet b hbase] using hu0
      exact Fintype.linearIndependent_iff.mp (e.basisAt b hbase).linearIndependent v hlin i
    have hdot : v ⬝ᵥ ((Matrix.of fun i j ↦ G τ i j w) *ᵥ v) = (g τ).inner (y w) u u := by
      simp only [u, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec, Matrix.of_apply, G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(g τ).symm (y w) (e.localFrame b j (y w)) (e.localFrame b i (y w))]; ring
    rw [hdot]; exact (g τ).pos (y w) u hu_ne
  have hdet_pos_V (τ : ℝ) (_ : τ₀ ≤ τ) (w : E) (hw : w ∈ (extChartAt I x₀).target) :
      0 < (Matrix.of fun i j ↦ G τ i j w).det := by
    let A := Matrix.of fun i j ↦ G τ i j w
    have hsym := hG_symm τ w
    rw [hsym.det_eq_prod_eigenvalues]
    refine Finset.prod_pos fun i _ ↦ ?_
    let u := hsym.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hsym.eigenvectorBasis.orthonormal.1 i
    have hu_ne : u.ofLp ≠ 0 := by
      intro h0
      have : ‖u‖ = 0 := by simp [show u = 0 from WithLp.ofLp_injective 2 h0]
      linarith
    have hdot : (u.ofLp) ⬝ᵥ (u.ofLp) = 1 := by
      have h1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [star_trivial, dotProduct_comm] using h1
    have hq := hquad_pos τ hw u.ofLp hu_ne
    rw [hsym.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hdot, mul_one] at hq
    exact hq
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, le_rfl, fun _ _ _ hz ↦ hz.elim, fun _ _ _ hz ↦ hz.elim,
      hdet_pos_V⟩
  have hframe_bd : ∃ M > 0, ∀ z ∈ K, ∀ i : ι, G τ₀ i i z ≤ M := by
    have hcont (i : ι) : ContinuousOn (G τ₀ i i) K := (hG_sm τ₀ i i).continuousOn.mono hKV
    have hbdd : ∀ i : ι, ∃ M_i : ℝ, ∀ z ∈ K, G τ₀ i i z ≤ M_i := fun i ↦ by
      obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne (hcont i)
      exact ⟨G τ₀ i i z₀, fun z hz ↦ hz₀ hz⟩
    choose Mi hMi using hbdd
    refine ⟨1 + ∑ i : ι, max (Mi i) 0, by
      have hnn : 0 ≤ ∑ i : ι, max (Mi i) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      linarith, fun z hz i ↦ ?_⟩
    have h1 : G τ₀ i i z ≤ max (Mi i) 0 := le_trans (hMi i z hz) (le_max_left _ _)
    have h2 : max (Mi i) 0 ≤ ∑ j : ι, max (Mi j) 0 :=
      Finset.single_le_sum (f := fun j ↦ max (Mi j) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_univ i)
    linarith
  obtain ⟨M_fr, hM_fr_pos, hM_fr⟩ := hframe_bd
  let C_frame : ℝ := Real.sqrt (Real.exp L * M_fr)
  have hC_frame_pos : 0 < C_frame := Real.sqrt_pos.mpr (by positivity)
  have hG_upper (τ : ℝ) (hτ : τ₀ ≤ τ) (z : E) (hz : z ∈ K) (i : ι) :
      G τ i i z ≤ C_frame ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact le_trans (hequiv τ hτ (y z) (e.localFrame b i (y z))).2
      (mul_le_mul_of_nonneg_left (hM_fr z hz i) (Real.exp_pos L).le)
  by_cases hι : IsEmpty ι
  · refine ⟨C_frame, hC_frame_pos, 1, one_pos, le_rfl, hG_upper, fun τ _ z _ ↦ ?_, hdet_pos_V⟩
    simp [Matrix.det_isEmpty]
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_⟩
    simp [S]
  let Q : EuclideanSpace ℝ ι × E → ℝ :=
    fun p ↦ (p.1.ofLp) ⬝ᵥ ((Matrix.of fun i j ↦ G τ₀ i j p.2) *ᵥ p.1.ofLp)
  have hQ_cont : ContinuousOn Q (S ×ˢ K) := by
    have hsum_cont (s : Finset ι) (f : ι → EuclideanSpace ℝ ι × E → ℝ)
        (hf : ∀ a ∈ s, ContinuousOn (f a) (S ×ˢ K)) :
        ContinuousOn (fun p ↦ ∑ a ∈ s, f a p) (S ×ˢ K) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a t ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a t)).add
            (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    have heq : Q = fun p ↦ ∑ i : ι, ∑ j : ι, p.1.ofLp i * (G τ₀ i j p.2 * p.1.ofLp j) := by
      ext p; simp only [Q, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    rw [heq]
    refine hsum_cont Finset.univ
      (fun i p ↦ ∑ j : ι, p.1.ofLp i * (G τ₀ i j p.2 * p.1.ofLp j)) fun i _ ↦
      hsum_cont Finset.univ
        (fun j p ↦ p.1.ofLp i * (G τ₀ i j p.2 * p.1.ofLp j)) fun j _ ↦ ?_
    have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ ι × E ↦ p.1.ofLp i) (S ×ˢ K) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn
    have hc2 : ContinuousOn (fun p : EuclideanSpace ℝ ι × E ↦ p.1.ofLp j) (S ×ˢ K) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_fst).continuousOn
    have hcG : ContinuousOn (fun p : EuclideanSpace ℝ ι × E ↦ G τ₀ i j p.2) (S ×ˢ K) :=
      ((hG_sm τ₀ i j).continuousOn.mono hKV).comp continuousOn_snd (fun _ hp ↦ hp.2)
    exact hc1.mul (hcG.mul hc2)
  obtain ⟨⟨u₀, z₀⟩, ⟨hu₀, hz₀⟩, hmin⟩ := (hS_comp.prod hK).exists_isMinOn (hS_ne.prod hKne) hQ_cont
  have hu₀_ne : u₀.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖u₀‖ = 1 := by simpa [S] using hu₀
    have : ‖u₀‖ = 0 := by simp [show u₀ = 0 from WithLp.ofLp_injective 2 h0]
    linarith
  have hc_low_pos : 0 < Q (u₀, z₀) := hquad_pos τ₀ (hKV hz₀) u₀.ofLp hu₀_ne
  let c_low : ℝ := Q (u₀, z₀)
  have hquad_τ₀ (z : E) (hz : z ∈ K) (v : ι → ℝ) :
      c_low * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Matrix.of fun i j ↦ G τ₀ i j z) *ᵥ v) := by
    let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    by_cases hw0 : w = 0
    · have hv0 : v = 0 := by
        have := congrArg WithLp.ofLp hw0; simpa [w] using this
      subst hv0; simp
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
      have huS : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hwn.ne']
      have hle : c_low ≤ Q (u, z) := hmin ⟨huS, hz⟩
      have hdot_w : v ⬝ᵥ v = ‖w‖ ^ 2 := by
        have h1 : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa only [w, star_trivial, dotProduct_comm] using h1
      have hQ_scale : Q (u, z) = (‖w‖ ^ 2)⁻¹ * (v ⬝ᵥ ((Matrix.of fun i j ↦ G τ₀ i j z) *ᵥ v)) := by
        simp only [Q, u, WithLp.ofLp_smul, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct,
          smul_eq_mul, w]
        rw [← mul_assoc, ← mul_inv, sq]
      rw [hQ_scale, ← hdot_w] at hle
      have hvv_pos : 0 < v ⬝ᵥ v := by rw [hdot_w]; positivity
      have hmul := mul_le_mul_of_nonneg_left hle hvv_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hvv_pos.ne', one_mul] at hmul
      linarith
  have hquad_τ (τ : ℝ) (hτ : τ₀ ≤ τ) (z : E) (hz : z ∈ K) (v : ι → ℝ) :
      (Real.exp (-L) * c_low) * (v ⬝ᵥ v) ≤
        v ⬝ᵥ ((Matrix.of fun i j ↦ G τ i j z) *ᵥ v) := by
    let u : TangentSpace I (y z) := ∑ i : ι, v i • e.localFrame b i (y z)
    have hdot (s : ℝ) : v ⬝ᵥ ((Matrix.of fun i j ↦ G s i j z) *ᵥ v) = (g s).inner (y z) u u := by
      simp only [u, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec, Matrix.of_apply, G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(g s).symm (y z) (e.localFrame b j (y z)) (e.localFrame b i (y z))]; ring
    rw [hdot τ]
    have h1 := (hequiv τ hτ (y z) u).1
    rw [← hdot τ₀] at h1
    have h2 := mul_le_mul_of_nonneg_left (hquad_τ₀ z hz v) (Real.exp_pos (-L)).le
    linarith
  let c_det : ℝ := min 1 ((Real.exp (-L) * c_low) ^ Fintype.card ι)
  have hc_det_pos : 0 < c_det := lt_min one_pos (by positivity)
  refine ⟨C_frame, hC_frame_pos, c_det, hc_det_pos, min_le_left _ _, hG_upper, ?_, hdet_pos_V⟩
  intro τ hτ z hz
  exact le_trans (min_le_right _ _)
    (det_ge_pow_of_quadratic_ge (hG_symm τ z) (by positivity) (hquad_τ τ hτ z hz))

/-- Private helper: combine finitely many positive exponential bounds on `[τ₀, ∞)` into one. -/
private theorem exp_combine_fin {τ₀ : ℝ} {n : ℕ} (A α : Fin n → ℝ)
    (hA : ∀ q, 0 < A q) (hα : ∀ q, 0 < α q) :
    ∃ A_tot > 0, ∃ α_tot > 0, ∀ (q : Fin n) (τ : ℝ), τ₀ ≤ τ →
      A q * Real.exp (-α q * τ) ≤ A_tot * Real.exp (-α_tot * τ) := by
  cases n with
  | zero => exact ⟨1, one_pos, 1, one_pos, fun q ↦ q.elim0⟩
  | succ n =>
      let α_min : ℝ := Finset.univ.inf' Finset.univ_nonempty α
      have hα_pos : 0 < α_min := by
        rw [Finset.lt_inf'_iff]; exact fun q _ ↦ hα q
      have hα_le (q : Fin (n + 1)) : α_min ≤ α q := Finset.inf'_le α (Finset.mem_univ q)
      let A_tot : ℝ := ∑ q : Fin (n + 1), A q * Real.exp ((α_min - α q) * τ₀)
      have hA_tot_pos : 0 < A_tot :=
        Finset.sum_pos (fun q _ ↦ mul_pos (hA q) (Real.exp_pos _)) Finset.univ_nonempty
      refine ⟨A_tot, hA_tot_pos, α_min, hα_pos, fun q τ hτ ↦ ?_⟩
      have hexp : Real.exp (-α q * τ) ≤
          Real.exp ((α_min - α q) * τ₀) * Real.exp (-α_min * τ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hα_le q])
      have h1 : A q * Real.exp (-α q * τ) ≤
          (A q * Real.exp ((α_min - α q) * τ₀)) * Real.exp (-α_min * τ) := by
        calc A q * Real.exp (-α q * τ)
            ≤ A q * (Real.exp ((α_min - α q) * τ₀) * Real.exp (-α_min * τ)) :=
              mul_le_mul_of_nonneg_left hexp (hA q).le
          _ = _ := by ring
      have h2 : A q * Real.exp ((α_min - α q) * τ₀) ≤ A_tot :=
        Finset.single_le_sum (f := fun r ↦ A r * Real.exp ((α_min - α r) * τ₀))
          (fun r _ ↦ mul_nonneg (hA r).le (Real.exp_pos _).le) (Finset.mem_univ q)
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)

/-- Private helper: one inductive derivative step bounding `‖D^{m+1} (Hcov τ k σ) z‖` from
`D^m` bounds on `Hcov τ (k + 1)`, `D^r` (`r ≤ m`) bounds on `Hcov τ k`, and `D^r` (`r ≤ m`)
bounds on the Christoffel symbols `Γ`. -/
private theorem chart_step_hcov_bound
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {V K : Set E} (hV_open : IsOpen V) (hKV : K ⊆ V) {τ₀ : ℝ}
    {Hcov : ℝ → (k : ℕ) → (Fin ((1 + k) + 1) → ι) → E → ℝ}
    {Γ : ℝ → ι → ι → ι → E → ℝ}
    (hHcov_sm : ∀ τ ≥ τ₀, ∀ (k : ℕ) (σ : Fin ((1 + k) + 1) → ι), ContDiffOn ℝ ∞ (Hcov τ k σ) V)
    (hΓ_sm : ∀ τ ≥ τ₀, ∀ i j k : ι, ContDiffOn ℝ ∞ (Γ τ i j k) V)
    (hfderiv_Hcov : ∀ τ ≥ τ₀, ∀ (k : ℕ) (q : ι) (σ : Fin ((1 + k) + 1) → ι),
      ∀ {w : E}, w ∈ V →
        fderiv ℝ (Hcov τ k σ) w (b q) =
          Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ) w +
          ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
            Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w)
    (m k : ℕ) (A_up α_up : ℝ) (A_lo α_lo : Fin (m + 1) → ℝ)
    (hA_up : 0 < A_up) (hα_up : 0 < α_up)
    (hA_lo : ∀ r, 0 < A_lo r) (hα_lo : ∀ r, 0 < α_lo r)
    (hbd_up : ∀ σ : Fin ((1 + (k + 1)) + 1) → ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (Hcov τ (k + 1) σ) z‖ ≤ A_up * Real.exp (-α_up * τ))
    (hbd_lo : ∀ (r : Fin (m + 1)) (σ : Fin ((1 + k) + 1) → ι), ∀ τ ≥ τ₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r.val (Hcov τ k σ) z‖ ≤ A_lo r * Real.exp (-α_lo r * τ))
    (C_Γ0 C_Γ1 : ℝ) (S : ℝ → E → ℝ) (hC0 : 0 ≤ C_Γ0) (hC1 : 0 ≤ C_Γ1)
    (hS_nn : ∀ τ z, 0 ≤ S τ z)
    (hΓ_lt : ∀ r < m, ∀ i j l : ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ r (Γ τ i j l) z‖ ≤ C_Γ0)
    (hΓ_eq : ∀ i j l : ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (Γ τ i j l) z‖ ≤ C_Γ0 + C_Γ1 * S τ z) :
    ∃ A_a > 0, ∃ α_a > 0, ∃ A_b ≥ 0, ∃ α_b > 0,
      ∀ (σ : Fin ((1 + k) + 1) → ι), ∀ τ ≥ τ₀, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ (m + 1) (Hcov τ k σ) z‖ ≤
          A_a * Real.exp (-α_a * τ) + A_b * Real.exp (-α_b * τ) * S τ z := by
  classical
  let M_coord : ℝ := ∑ q : ι, ‖(b.coord q).toContinuousLinearMap‖
  have hM_coord_nn : 0 ≤ M_coord := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨A_lo_tot, hAlo_pos, α_lo_tot, hαlo_pos, hlo_comb⟩ :=
    exp_combine_fin (τ₀ := τ₀) A_lo α_lo hA_lo hα_lo
  let α_min : ℝ := min α_up α_lo_tot
  have hα_min_pos : 0 < α_min := lt_min hα_up hαlo_pos
  let A_up' : ℝ := A_up * Real.exp ((α_min - α_up) * τ₀)
  let A_lo' : ℝ := A_lo_tot * Real.exp ((α_min - α_lo_tot) * τ₀)
  have hA_up'_pos : 0 < A_up' := mul_pos hA_up (Real.exp_pos _)
  have hA_lo'_pos : 0 < A_lo' := mul_pos hAlo_pos (Real.exp_pos _)
  let C_fac : ℝ := (((1 + k) + 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ)
  let A_a : ℝ := 1 + M_coord * (A_up' + C_fac * (2 : ℝ) ^ m * C_Γ0 * A_lo')
  let A_b : ℝ := M_coord * C_fac * C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩
  have hA_a_pos : 0 < A_a := by dsimp only [A_a, C_fac]; positivity
  have hA_b_nn : 0 ≤ A_b := by
    dsimp only [A_b, C_fac]
    have := (hA_lo ⟨0, Nat.zero_lt_succ m⟩).le
    positivity
  refine ⟨A_a, hA_a_pos, α_min, hα_min_pos, A_b, hA_b_nn,
    α_lo ⟨0, Nat.zero_lt_succ m⟩, hα_lo ⟨0, Nat.zero_lt_succ m⟩, fun σ τ hτ z hz ↦ ?_⟩
  have hbasis := norm_iteratedFDeriv_succ_le_sum_basis b hV_open (hHcov_sm τ hτ k σ) m (hKV hz)
  have hup_τ (σ' : Fin ((1 + (k + 1)) + 1) → ι) :
      ‖iteratedFDeriv ℝ m (Hcov τ (k + 1) σ') z‖ ≤ A_up' * Real.exp (-α_min * τ) := by
    have h1 := hbd_up σ' τ hτ z hz
    have hexp : Real.exp (-α_up * τ) ≤
        Real.exp ((α_min - α_up) * τ₀) * Real.exp (-α_min * τ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [min_le_left α_up α_lo_tot])
    calc _ ≤ A_up * Real.exp (-α_up * τ) := h1
      _ ≤ A_up * (Real.exp ((α_min - α_up) * τ₀) * Real.exp (-α_min * τ)) :=
          mul_le_mul_of_nonneg_left hexp hA_up.le
      _ = A_up' * Real.exp (-α_min * τ) := by dsimp only [A_up']; ring
  have hlo_τ (r : ℕ) (hr : r ≤ m) (σ' : Fin ((1 + k) + 1) → ι) :
      ‖iteratedFDeriv ℝ r (Hcov τ k σ') z‖ ≤ A_lo' * Real.exp (-α_min * τ) := by
    have h1 := hbd_lo ⟨r, Nat.lt_succ_of_le hr⟩ σ' τ hτ z hz
    have h2 := hlo_comb ⟨r, Nat.lt_succ_of_le hr⟩ τ hτ
    have hexp : Real.exp (-α_lo_tot * τ) ≤
        Real.exp ((α_min - α_lo_tot) * τ₀) * Real.exp (-α_min * τ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [min_le_right α_up α_lo_tot])
    calc _ ≤ A_lo_tot * Real.exp (-α_lo_tot * τ) := le_trans h1 h2
      _ ≤ A_lo_tot * (Real.exp ((α_min - α_lo_tot) * τ₀) * Real.exp (-α_min * τ)) :=
          mul_le_mul_of_nonneg_left hexp hAlo_pos.le
      _ = A_lo' * Real.exp (-α_min * τ) := by dsimp only [A_lo']; ring
  have hq_bd (q : ι) :
      ‖iteratedFDeriv ℝ m (fun w ↦ fderiv ℝ (Hcov τ k σ) w (b q)) z‖ ≤
        (A_up' + C_fac * (2 : ℝ) ^ m * C_Γ0 * A_lo') * Real.exp (-α_min * τ) +
        C_fac * C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
          Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z := by
    have hev : (fun w ↦ fderiv ℝ (Hcov τ k σ) w (b q)) =ᶠ[𝓝 z]
        fun w ↦ Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ) w +
          ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
            Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w :=
      eventually_of_mem (hV_open.mem_nhds (hKV hz)) fun w hw ↦ hfderiv_Hcov τ hτ k q σ hw
    rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
    have hf1 : ContDiffOn ℝ ∞ (Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ)) V :=
      hHcov_sm τ hτ (k + 1) _
    have hf2 : ContDiffOn ℝ ∞ (fun w ↦ ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
        Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w) V :=
      ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun a _ ↦
        (hΓ_sm τ hτ q (σ s) a).mul (hHcov_sm τ hτ k _)
    have hadd : iteratedFDeriv ℝ m
        (fun w ↦ Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ) w +
          ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
            Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w) z =
        iteratedFDeriv ℝ m (Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ)) z +
        iteratedFDeriv ℝ m (fun w ↦ ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
          Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w) z := by
      have hca1 := (hf1.contDiffAt (hV_open.mem_nhds (hKV hz))).of_le (m := (m : ℕ∞)) (by simp)
      have hca2 := (hf2.contDiffAt (hV_open.mem_nhds (hKV hz))).of_le (m := (m : ℕ∞)) (by simp)
      exact iteratedFDeriv_add_apply hca1 hca2
    rw [hadd]
    have hprod_bd (s : Fin ((1 + k) + 1)) (a : ι) :
        ‖iteratedFDeriv ℝ m (fun w ↦ Γ τ q (σ s) a w *
            Hcov τ k (Function.update σ s a) w) z‖ ≤
          (2 : ℝ) ^ m * C_Γ0 * A_lo' * Real.exp (-α_min * τ) +
          C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
            Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z := by
      have hmul := norm_iteratedFDeriv_mul_le_of_isOpen hV_open (hΓ_sm τ hτ q (σ s) a)
        (hHcov_sm τ hτ k (Function.update σ s a)) (hKV hz) m
      rw [Finset.sum_range_succ] at hmul
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at hmul
      have hsub0 : m - m = 0 := Nat.sub_self m
      rw [hsub0] at hmul
      have hlast :
          ‖iteratedFDeriv ℝ m (Γ τ q (σ s) a) z‖ *
            ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ ≤
          C_Γ0 * A_lo' * Real.exp (-α_min * τ) +
          C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
            Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z := by
        have h1 := hΓ_eq q (σ s) a τ hτ z hz
        have h2 := hlo_τ 0 (Nat.zero_le m) (Function.update σ s a)
        have h2' := hbd_lo ⟨0, Nat.zero_lt_succ m⟩ (Function.update σ s a) τ hτ z hz
        have hnn : 0 ≤ ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ :=
          norm_nonneg _
        have hsplit : ‖iteratedFDeriv ℝ m (Γ τ q (σ s) a) z‖ *
            ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ ≤
            C_Γ0 * ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ +
            (C_Γ1 * S τ z) * ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ := by
          nlinarith
        have ha1 : C_Γ0 * ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ ≤
            C_Γ0 * (A_lo' * Real.exp (-α_min * τ)) := mul_le_mul_of_nonneg_left h2 hC0
        have ha2 : (C_Γ1 * S τ z) *
            ‖iteratedFDeriv ℝ 0 (Hcov τ k (Function.update σ s a)) z‖ ≤
            (C_Γ1 * S τ z) * (A_lo ⟨0, Nat.zero_lt_succ m⟩ *
              Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ)) :=
          mul_le_mul_of_nonneg_left h2' (mul_nonneg hC1 (hS_nn τ z))
        linarith
      have hprev :
          ∑ p ∈ Finset.range m, (m.choose p : ℝ) *
            ‖iteratedFDeriv ℝ p (Γ τ q (σ s) a) z‖ *
            ‖iteratedFDeriv ℝ (m - p) (Hcov τ k (Function.update σ s a)) z‖ ≤
          (2 : ℝ) ^ m * C_Γ0 * A_lo' * Real.exp (-α_min * τ) -
            C_Γ0 * A_lo' * Real.exp (-α_min * τ) := by
        have hstep : ∑ p ∈ Finset.range m, (m.choose p : ℝ) *
              ‖iteratedFDeriv ℝ p (Γ τ q (σ s) a) z‖ *
              ‖iteratedFDeriv ℝ (m - p) (Hcov τ k (Function.update σ s a)) z‖ ≤
            ∑ p ∈ Finset.range m, (m.choose p : ℝ) *
              (C_Γ0 * A_lo' * Real.exp (-α_min * τ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpm : p < m := Finset.mem_range.mp hp
          have h1 := hΓ_lt p hpm q (σ s) a τ hτ z hz
          have h2 := hlo_τ (m - p) (Nat.sub_le m p) (Function.update σ s a)
          calc (m.choose p : ℝ) * ‖iteratedFDeriv ℝ p (Γ τ q (σ s) a) z‖ *
                ‖iteratedFDeriv ℝ (m - p) (Hcov τ k (Function.update σ s a)) z‖
              ≤ (m.choose p : ℝ) * C_Γ0 * (A_lo' * Real.exp (-α_min * τ)) := by gcongr
            _ = (m.choose p : ℝ) * (C_Γ0 * A_lo' * Real.exp (-α_min * τ)) := by ring
        have hsum_ch : ∑ p ∈ Finset.range m, (m.choose p : ℝ) = (2 : ℝ) ^ m - 1 := by
          have htot : ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at htot
          linarith
        rw [← Finset.sum_mul, hsum_ch] at hstep
        calc _ ≤ ((2 : ℝ) ^ m - 1) * (C_Γ0 * A_lo' * Real.exp (-α_min * τ)) := hstep
          _ = _ := by ring
      linarith
    have hsum_bd : ‖iteratedFDeriv ℝ m (fun w ↦ ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
          Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w) z‖ ≤
        C_fac * ((2 : ℝ) ^ m * C_Γ0 * A_lo' * Real.exp (-α_min * τ) +
          C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
            Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z) := by
      have h1 := norm_iteratedFDeriv_sum_le_of_isOpen (Finset.univ : Finset (Fin ((1 + k) + 1)))
        hV_open
        (f := fun s w ↦ ∑ a : ι, Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w)
        (fun s _ ↦ ContDiffOn.sum fun a _ ↦
          (hΓ_sm τ hτ q (σ s) a).mul (hHcov_sm τ hτ k (Function.update σ s a)))
        (hKV hz) m
      have h2 (s : Fin ((1 + k) + 1)) :=
        norm_iteratedFDeriv_sum_le_of_isOpen (Finset.univ : Finset ι) hV_open
          (f := fun a w ↦ Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w)
          (fun a _ ↦ (hΓ_sm τ hτ q (σ s) a).mul (hHcov_sm τ hτ k (Function.update σ s a)))
          (hKV hz) m
      calc _ ≤ ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
              ‖iteratedFDeriv ℝ m (fun w ↦ Γ τ q (σ s) a w *
                Hcov τ k (Function.update σ s a) w) z‖ :=
            le_trans h1 (Finset.sum_le_sum fun s _ ↦ h2 s)
        _ ≤ ∑ _ : Fin ((1 + k) + 1), ∑ _ : ι,
              ((2 : ℝ) ^ m * C_Γ0 * A_lo' * Real.exp (-α_min * τ) +
                C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
                  Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ hprod_bd s a
        _ = C_fac * _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              C_fac]; ring
    have htri := norm_add_le
      (iteratedFDeriv ℝ m (Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ)) z)
      (iteratedFDeriv ℝ m (fun w ↦ ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
        Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w) z)
    have hu := hup_τ (Fin.cons (α := fun _ ↦ ι) q σ)
    linarith
  have hsum_b : ∑ q : ι, ‖(b.coord q).toContinuousLinearMap‖ *
      ‖iteratedFDeriv ℝ m (fun w ↦ fderiv ℝ (Hcov τ k σ) w (b q)) z‖ ≤
      M_coord * ((A_up' + C_fac * (2 : ℝ) ^ m * C_Γ0 * A_lo') * Real.exp (-α_min * τ) +
        C_fac * C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
          Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z) := by
    calc _ ≤ ∑ q : ι, ‖(b.coord q).toContinuousLinearMap‖ *
            ((A_up' + C_fac * (2 : ℝ) ^ m * C_Γ0 * A_lo') * Real.exp (-α_min * τ) +
              C_fac * C_Γ1 * A_lo ⟨0, Nat.zero_lt_succ m⟩ *
                Real.exp (-α_lo ⟨0, Nat.zero_lt_succ m⟩ * τ) * S τ z) :=
          Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hq_bd q) (norm_nonneg _)
      _ = M_coord * _ := by rw [← Finset.sum_mul]
  have hexp_pos : 0 < Real.exp (-α_min * τ) := Real.exp_pos _
  have hle := le_trans hbasis hsum_b
  dsimp only [A_a, A_b]
  linarith

/-- **Chart-Level `C^∞` Bootstrap Induction**:
given a smooth metric family `g(τ)` with `∂_τ g(τ) = h(τ)` on `Ioi τ_open` (`τ_open < τ₀`)
and exponential decay of `|∇^k_{g(τ)} h(τ)|²_{g(τ)}` for all `k : ℕ` on `[τ₀, ∞)`,
on every compact subset `K ⊆ (extChartAt I x₀).target`, for EVERY derivative order `m : ℕ`:
1. `‖D_z^j g_{il}(τ, z)‖ ≤ B_m` uniformly on `[τ₀, ∞) × K` for all `j ≤ m`, and
2. `‖D_z^r (∇^k h)_σ(τ, z)‖ ≤ A exp(-α τ)` uniformly on `[τ₀, ∞) × K` for all `r ≤ m` and `k`. -/
theorem chart_bootstrap_exp_decay_on_compact [I.Boundaryless] [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, CovForm I M 1 x} {τ_open τ₀ : ℝ} (hτ_open : τ_open < τ₀)
    (hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (Ioi τ_open ×ˢ Set.univ))
    (hderiv : ∀ τ > τ_open, ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v) (h τ x u v) τ)
    (hh_sm : ∀ τ ≥ τ₀, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h τ)))
    (hh_exp : ∀ k : ℕ, ∃ Ck > 0, ∃ δk > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ)) x ≤
        Ck * Real.exp (-δk * τ))
    {ι : Type*} (b : Module.Basis ι ℝ E)
    (x₀ : M) {K : Set E} (hKV : K ⊆ (extChartAt I x₀).target) (hK : IsCompact K) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    let G (τ : ℝ) (i j : ι) (w : E) : ℝ :=
      (g τ).inner (y w) (e.localFrame b i (y w)) (e.localFrame b j (y w))
    let Hcov (τ : ℝ) (k : ℕ) (σ : Fin ((1 + k) + 1) → ι) (w : E) : ℝ :=
      evalCov I M (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ) (y w))
        (fun q ↦ e.localFrame b (σ q) (y w))
    ∀ m : ℕ,
      (∃ B ≥ 1, ∀ j ≤ m, ∀ i l : ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ j (G τ i l) z‖ ≤ B) ∧
      (∀ r ≤ m, ∀ k : ℕ, ∃ A > 0, ∃ α > 0, ∀ σ : Fin ((1 + k) + 1) → ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r (Hcov τ k σ) z‖ ≤ A * Real.exp (-α * τ)) := by
  classical
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  intro e y G Hcov
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd0⟩ := hh_exp 0
  have hbd0' : ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) 1 (h τ) x ≤ C₀ * Real.exp (-δ₀ * τ) := fun τ hτ x ↦ by
    simpa only [Nat.add_zero, metricIteratedCovDeriv_zero] using hbd0 τ hτ x
  obtain ⟨C_fr, hC_fr_pos, c_det, hc_det_pos, hc_det_le1, hG_diag_le, hdet_ge, hdet_pos_V⟩ :=
    chart_metric_uniform_bounds_on_compact hC₀ hδ₀
      (fun τ hτ ↦ hderiv τ (lt_of_lt_of_le hτ_open hτ)) hbd0' b x₀ hKV hK
  have hG_joint (i l : ι) :
      ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 i l p.2)
        (Ioi τ_open ×ˢ (extChartAt I x₀).target) :=
    contDiffOn_chartMetric_joint isOpen_Ioi hg_sm b x₀ i l
  have hG_sm (τ : ℝ) (hτ : τ₀ ≤ τ) (i l : ι) :
      ContDiffOn ℝ ∞ (G τ i l) (extChartAt I x₀).target :=
    (hG_joint i l).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun w hw ↦ ⟨lt_of_lt_of_le hτ_open hτ, hw⟩)
  have hHcov_sm (τ : ℝ) (hτ : τ₀ ≤ τ) (k : ℕ) (σ : Fin ((1 + k) + 1) → ι) :
      ContDiffOn ℝ ∞ (Hcov τ k σ) (extChartAt I x₀).target :=
    contDiffOn_covForm_chart_comp (I := I) (M := M) b x₀ (p := 1 + k)
      (contMDiff_metricIteratedCovDeriv (g τ) 1 (hh_sm τ hτ) k) σ
  let Gmat (τ : ℝ) (w : E) : Matrix ι ι ℝ := Matrix.of fun i j ↦ G τ i j w
  let Γ (τ : ℝ) (i j k : ι) (w : E) : ℝ :=
    christoffelOfJet (Gmat τ w) (fun q u v ↦ fderiv ℝ (G τ u v) w (b q)) i j k
  have hΓ_eq_lc (τ : ℝ) (hτ : τ₀ ≤ τ) {w : E} (hw : w ∈ (extChartAt I x₀).target) (i j k : ι) :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ).toRiemannianMetric⟩
      christoffelSymbol I b e (leviCivitaConnection I M) i j k (y w) = Γ τ i j k w := by
    dsimp only
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ).toRiemannianMetric⟩
    have hy_src : y w ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hw
    have hw_eq : extChartAt I x₀ (y w) = w := (extChartAt I x₀).right_inv hw
    have hint : extChartAt I x₀ (y w) ∈ interior (range I) := by
      rw [I.range_eq_univ, interior_univ]; trivial
    have hlc : (g τ).toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection I M) :=
      (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
        fun x v₁ v₂ ↦ ((g τ).toNondegenerateMetric_apply x v₁ v₂).trans
          ((g τ).inner_riemannianBundle x v₁ v₂).symm).2
        (isLeviCivitaConnection_leviCivitaConnection I)
    change christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀)
      (leviCivitaConnection I M) i j k (y w) = Γ τ i j k w
    rw [hlc.christoffelSymbol_eq_christoffelOfJet b hy_src hint i j k, hw_eq]
    have hcm_eq (u v : ι) :
        (fun z ↦ (g τ).toNondegenerateMetric.chartMetric x₀ z (b u) (b v)) =ᶠ[𝓝 w] G τ u v := by
      filter_upwards [hV_open.mem_nhds hw] with z hz
      have hzs : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
      have hzr : extChartAt I x₀ (y z) = z := (extChartAt I x₀).right_inv hz
      have h1 := (g τ).toNondegenerateMetric.chartMetric_extChartAt_apply_basis b hzs u v
      rw [hzr] at h1
      exact h1.trans ((g τ).toNondegenerateMetric_apply (y z) _ _)
    have hmat : LinearMap.toMatrix₂ b b
        ((g τ).toNondegenerateMetric.chartMetric x₀ w).toBilinForm = Gmat τ w := by
      ext u v
      simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, Gmat,
        Matrix.of_apply]
      exact (hcm_eq u v).self_of_nhds
    have hdg : (fun q u v ↦ fderiv ℝ (fun z ↦
          (g τ).toNondegenerateMetric.chartMetric x₀ z (b u) (b v)) w (b q)) =
        (fun q u v ↦ fderiv ℝ (G τ u v) w (b q)) := by
      ext q u v
      rw [(hcm_eq u v).fderiv_eq]
    rw [hmat, hdg]
  have hΓ_sm (τ : ℝ) (hτ : τ₀ ≤ τ) (i j k : ι) :
      ContDiffOn ℝ ∞ (Γ τ i j k) (extChartAt I x₀).target := by
    have hdet_sm : ContDiffOn ℝ ∞ (fun w ↦ (Gmat τ w).det) (extChartAt I x₀).target := by
      have heq : (fun w ↦ (Gmat τ w).det) =
          fun w ↦ ∑ ρ : Equiv.Perm ι, (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, G τ (ρ q) q w := by
        ext w; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun ρ _ ↦ by simp [Gmat, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun ρ _ ↦
        contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun q _ ↦ hG_sm τ hτ (ρ q) q)
    have hinv_sm (u v : ι) : ContDiffOn ℝ ∞ (fun w ↦ (Gmat τ w)⁻¹ u v)
        (extChartAt I x₀).target := by
      have hadj : ContDiffOn ℝ ∞ (fun w ↦ (Gmat τ w).adjugate u v)
          (extChartAt I x₀).target := by
        let A : ι → ι → E → ℝ :=
          fun a c w ↦ if a = v then Pi.single (M := fun _ ↦ ℝ) u (1 : ℝ) c else G τ a c w
        have hA_eq : (fun w ↦ (Gmat τ w).adjugate u v) =
            fun w ↦ ∑ ρ : Equiv.Perm ι, (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, A (ρ q) q w := by
          ext w; rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          simp only [Units.smul_def, zsmul_eq_mul]
          congr 1; refine Finset.prod_congr rfl fun q _ ↦ ?_
          by_cases hρ : ρ q = v
          · simp [A, hρ]
          · simp [A, hρ, Gmat]
        rw [hA_eq]
        refine ContDiffOn.sum fun ρ _ ↦ contDiffOn_const.mul
          (contDiffOn_finset_prod Finset.univ fun q _ ↦ ?_)
        by_cases hρ : ρ q = v
        · simp only [A, hρ, ↓reduceIte]; exact contDiffOn_const
        · simp only [A, hρ, ↓reduceIte]; exact hG_sm τ hτ (ρ q) q
      refine ((hdet_sm.inv fun w hw ↦ (hdet_pos_V τ hτ w hw).ne').mul hadj).congr fun w _ ↦ ?_
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; rfl
    have hcomb_sm (l : ι) : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (G τ j l) w (b i) +
        fderiv ℝ (G τ i l) w (b j) - fderiv ℝ (G τ i j) w (b l)) (extChartAt I x₀).target :=
      ((((hG_sm τ hτ j l).fderiv_of_isOpen (m := ∞) hV_open (by simp)).clm_apply
        (contDiffOn_const (c := b i))).add
        (((hG_sm τ hτ i l).fderiv_of_isOpen (m := ∞) hV_open (by simp)).clm_apply
          (contDiffOn_const (c := b j)))).sub
        (((hG_sm τ hτ i j).fderiv_of_isOpen (m := ∞) hV_open (by simp)).clm_apply
          (contDiffOn_const (c := b l)))
    have hΓeq : Γ τ i j k = fun w ↦ (2⁻¹ : ℝ) * ∑ l : ι, (Gmat τ w)⁻¹ k l *
        (fderiv ℝ (G τ j l) w (b i) + fderiv ℝ (G τ i l) w (b j) -
          fderiv ℝ (G τ i j) w (b l)) := funext fun w ↦ by
      simp only [Γ, christoffelOfJet_def]
    rw [hΓeq]
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦ (hinv_sm k l).mul (hcomb_sm l))
  have hfderiv_Hcov (τ : ℝ) (hτ : τ₀ ≤ τ) (k : ℕ) (q : ι) (σ : Fin ((1 + k) + 1) → ι)
      {w : E} (hw : w ∈ (extChartAt I x₀).target) :
      fderiv ℝ (Hcov τ k σ) w (b q) =
        Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ) w +
        ∑ s : Fin ((1 + k) + 1), ∑ a : ι,
          Γ τ q (σ s) a w * Hcov τ k (Function.update σ s a) w := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ).toRiemannianMetric⟩
    have hT_sm := contMDiff_metricIteratedCovDeriv (g τ) 1 (hh_sm τ hτ) k
    have hfc := fderiv_covForm_chart_comp (I := I) (M := M) b x₀ (p := 1 + k) hT_sm hw q σ
    rw [show Hcov τ k σ = fun w' ↦ evalCov I M (1 + k)
      (metricIteratedCovDeriv (g τ) 1 k (h τ) (y w'))
      (fun r ↦ e.localFrame b (σ r) (y w')) from rfl, hfc]
    have hnext_eq : metricIteratedCovDeriv (g τ) 1 (k + 1) (h τ) (y w) =
        covFormDeriv I M (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ)) (y w) := by
      rw [metricIteratedCovDeriv_succ]
      exact metricCovFormDeriv_eq_covFormDeriv (g τ) (fun _ _ _ ↦ rfl) (1 + k) hT_sm (y w)
    have hterm1 :
        evalCov I M ((1 + k) + 1)
          (covFormDeriv I M (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ)) (y w))
          (fun r ↦ e.localFrame b (Fin.cons (α := fun _ ↦ ι) q σ r) (y w)) =
        Hcov τ (k + 1) (Fin.cons (α := fun _ ↦ ι) q σ) w := by
      dsimp only [Hcov]; rw [hnext_eq]; rfl
    rw [hterm1]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hΓ_eq_lc τ hτ hw q (σ s) a]
  have hHcov_zero_exp (k : ℕ) : ∃ A > 0, ∃ α > 0,
      ∀ σ : Fin ((1 + k) + 1) → ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ 0 (Hcov τ k σ) z‖ ≤ A * Real.exp (-α * τ) := by
    obtain ⟨Ck, hCk, δk, hδk, hbd_k⟩ := hh_exp k
    refine ⟨Real.sqrt Ck * C_fr ^ ((1 + k) + 1), by positivity, δk / 2, half_pos hδk,
      fun σ τ hτ z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ).toRiemannianMetric⟩
    have hcs := abs_evalCov_le (1 + k)
      (metricIteratedCovDeriv (g τ) 1 k (h τ) (y z))
      (fun q : Fin ((1 + k) + 1) ↦ e.localFrame b (σ q) (y z))
    have hsq : Real.sqrt (covFormNormSq I M (1 + k)
        (metricIteratedCovDeriv (g τ) 1 k (h τ) (y z))) ≤
        Real.sqrt Ck * Real.exp (-(δk / 2) * τ) := by
      have h1 := hbd_k τ hτ (y z)
      rw [metricCovFormNormSq_eq] at h1
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul hCk.le, ← Real.exp_half] at h2
      have harg : -δk * τ / 2 = -(δk / 2) * τ := by ring
      rwa [harg] at h2
    have hprod : ∏ q : Fin ((1 + k) + 1),
        ‖e.localFrame b (σ q) (y z)‖ ≤ C_fr ^ ((1 + k) + 1) := by
      have h1 (q : Fin ((1 + k) + 1)) : ‖e.localFrame b (σ q) (y z)‖ ≤ C_fr := by
        have hle := hG_diag_le τ hτ z hz (σ q)
        have hnsq : ‖e.localFrame b (σ q) (y z)‖ ^ 2 = G τ (σ q) (σ q) z := by
          rw [← real_inner_self_eq_norm_sq]; rfl
        have hle' : ‖e.localFrame b (σ q) (y z)‖ ^ 2 ≤ C_fr ^ 2 := by
          rw [hnsq]; exact hle
        have h2 := Real.sqrt_le_sqrt hle'
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hC_fr_pos.le] at h2
      calc ∏ q : Fin ((1 + k) + 1), ‖e.localFrame b (σ q) (y z)‖
          ≤ ∏ _ : Fin ((1 + k) + 1), C_fr := by
            gcongr with q _; exact h1 q
        _ = C_fr ^ ((1 + k) + 1) := by simp
    calc |Hcov τ k σ z|
        ≤ Real.sqrt (covFormNormSq I M (1 + k)
            (metricIteratedCovDeriv (g τ) 1 k (h τ) (y z))) *
          ∏ q : Fin ((1 + k) + 1), ‖e.localFrame b (σ q) (y z)‖ := hcs
      _ ≤ (Real.sqrt Ck * Real.exp (-(δk / 2) * τ)) * C_fr ^ ((1 + k) + 1) := by gcongr
      _ = Real.sqrt Ck * C_fr ^ ((1 + k) + 1) * Real.exp (-(δk / 2) * τ) := by ring
  intro m
  induction m with
  | zero =>
      refine ⟨⟨max 1 (C_fr ^ 2), le_max_left _ _, fun j hj i l τ hτ z hz ↦ ?_⟩,
        fun r hr k ↦ ?_⟩
      · have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ).toRiemannianMetric⟩
        have hcs : |G τ i l z| ≤ ‖e.localFrame b i (y z)‖ * ‖e.localFrame b l (y z)‖ := by
          change |inner ℝ (e.localFrame b i (y z)) (e.localFrame b l (y z))| ≤ _
          exact abs_real_inner_le_norm _ _
        have hni (q : ι) : ‖e.localFrame b q (y z)‖ ≤ C_fr := by
          have h1 := hG_diag_le τ hτ z hz q
          have hsq : ‖e.localFrame b q (y z)‖ ^ 2 = G τ q q z := by
            rw [← real_inner_self_eq_norm_sq]; rfl
          have h1' : ‖e.localFrame b q (y z)‖ ^ 2 ≤ C_fr ^ 2 := by rw [hsq]; exact h1
          have h2 := Real.sqrt_le_sqrt h1'
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hC_fr_pos.le] at h2
        calc |G τ i l z| ≤ ‖e.localFrame b i (y z)‖ * ‖e.localFrame b l (y z)‖ := hcs
          _ ≤ C_fr * C_fr := mul_le_mul (hni i) (hni l) (norm_nonneg _) hC_fr_pos.le
          _ = C_fr ^ 2 := (sq C_fr).symm
          _ ≤ max 1 (C_fr ^ 2) := le_max_right _ _
      · have hr0 : r = 0 := Nat.le_zero.mp hr
        subst hr0
        exact hHcov_zero_exp k
  | succ m ih =>
      obtain ⟨⟨B_m, hB_m_ge1, hG_bd_m⟩, hH_bd_m⟩ := ih
      let M_b : ℝ := 1 + ∑ q : ι, ‖b q‖
      let B_det : ℝ :=
        max 1 ((Fintype.card (Equiv.Perm ι) : ℝ) * (max (Fintype.card ι) 1 : ℝ) ^ m *
          B_m ^ Fintype.card ι)
      let B_inv : ℝ := ((m ! : ℝ) ^ 2 * B_det ^ m / c_det ^ (m + 1))
      let B_ginv : ℝ := (2 : ℝ) ^ m * B_inv * B_det
      let C_Γ0 : ℝ := (Fintype.card ι : ℝ) * (2 : ℝ) ^ m * B_ginv * (3 * M_b * B_m)
      let C_Γ1 : ℝ := (2 + (Fintype.card ι : ℝ)) * B_ginv * M_b
      have hMb_pos : 0 < M_b := by
        have hnn : 0 ≤ ∑ q : ι, ‖b q‖ := Finset.sum_nonneg fun q _ ↦ norm_nonneg (b q)
        dsimp only [M_b]; linarith
      have hCΓ0_nn : 0 ≤ C_Γ0 := by
        have hBdet_pos : 0 < B_det := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        dsimp only [C_Γ0, B_ginv, B_inv]; positivity
      have hCΓ1_nn : 0 ≤ C_Γ1 := by
        have hBdet_pos : 0 < B_det := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        dsimp only [C_Γ1, B_ginv, B_inv]; positivity
      let S_G (τ : ℝ) (z : E) : ℝ :=
        ∑ u : ι, ∑ v : ι, ‖iteratedFDeriv ℝ (m + 1) (G τ u v) z‖
      have hS_nn (τ : ℝ) (z : E) : 0 ≤ S_G τ z :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hΓ_bds (τ : ℝ) (hτ : τ₀ ≤ τ) (z : E) (hz : z ∈ K) :=
        christoffel_jet_deriv_bounds b hV_open (hG_sm τ hτ) (hKV hz) hc_det_pos hc_det_le1
          hB_m_ge1 (hdet_ge τ hτ z hz) (hdet_pos_V τ hτ) m
          (fun j hj i l ↦ hG_bd_m j hj i l τ hτ z hz)
      obtain ⟨A_up, hA_up, α_up, hα_up, hbd_up⟩ := hH_bd_m m le_rfl 1
      have hlo_ex : ∀ r : Fin (m + 1), ∃ A > 0, ∃ α > 0, ∀ σ : Fin ((1 + 0) + 1) → ι, ∀ τ ≥ τ₀,
          ∀ z ∈ K, ‖iteratedFDeriv ℝ r.val (Hcov τ 0 σ) z‖ ≤ A * Real.exp (-α * τ) :=
        fun r ↦ hH_bd_m r.val (Nat.lt_succ_iff.mp r.isLt) 0
      choose A_lo hA_lo α_lo hα_lo hbd_lo using hlo_ex
      obtain ⟨A_a, hA_a, α_a, hα_a, A_b, hA_b, α_b, hα_b, hH0_step⟩ :=
        chart_step_hcov_bound b hV_open hKV hHcov_sm hΓ_sm hfderiv_Hcov
          m 0 A_up α_up A_lo α_lo hA_up hα_up hA_lo hα_lo hbd_up hbd_lo
          C_Γ0 C_Γ1 S_G hCΓ0_nn hCΓ1_nn hS_nn
          (fun r hr i j l τ hτ z hz ↦ (hΓ_bds τ hτ z hz).2.1 r hr i j l)
          (fun i j l τ hτ z hz ↦ (hΓ_bds τ hτ z hz).2.2 i j l)
      let W := (ι × ι) → (E [×(m + 1)]→L[ℝ] ℝ)
      let Fvec (z : E) (τ : ℝ) : W := fun p ↦ iteratedFDeriv ℝ (m + 1) (G τ p.1 p.2) z
      let Fvec' (z : E) (τ : ℝ) : W :=
        fun p ↦ iteratedFDeriv ℝ (m + 1) (Hcov τ 0 ![p.1, p.2]) z
      have hFvec_deriv (z : E) (hz : z ∈ K) (τ : ℝ) (hτ : τ₀ ≤ τ) :
          HasDerivAt (Fvec z) (Fvec' z τ) τ := by
        rw [hasDerivAt_pi]
        rintro ⟨i, l⟩
        have hd_pt : ∀ t ∈ Ioi τ_open, ∀ w ∈ (extChartAt I x₀).target,
            HasDerivAt (fun s ↦ G s i l w) (Hcov t 0 ![i, l] w) t := by
          intro t ht w _
          have heq : Hcov t 0 ![i, l] w =
              h t (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w)) := by
            dsimp only [Hcov]; rw [metricIteratedCovDeriv_zero, evalCov_succ, evalCov_zero]; rfl
          rw [heq]
          exact hderiv t ht (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w))
        exact hasDerivAt_iteratedFDeriv_prod_right isOpen_Ioi hV_open (hG_joint i l)
          (H := fun p ↦ Hcov p.1 0 ![i, l] p.2) hd_pt
          (m + 1) (lt_of_lt_of_le hτ_open hτ) (hKV hz)
      let b_gron : ℝ := A_b * ((Fintype.card ι : ℝ) ^ 2)
      have hb_gron_nn : 0 ≤ b_gron := by dsimp only [b_gron]; positivity
      have hFvec_bd (z : E) (hz : z ∈ K) (τ : ℝ) (hτ : τ₀ ≤ τ) :
          ‖Fvec' z τ‖ ≤ A_a * Real.exp (-α_a * τ) + b_gron * Real.exp (-α_b * τ) * ‖Fvec z τ‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        rintro ⟨i, l⟩
        have hS_le : S_G τ z ≤ ((Fintype.card ι : ℝ) ^ 2) * ‖Fvec z τ‖ := by
          calc S_G τ z = ∑ u : ι, ∑ v : ι, ‖Fvec z τ (u, v)‖ := rfl
            _ ≤ ∑ _ : ι, ∑ _ : ι, ‖Fvec z τ‖ :=
                Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
                  norm_le_pi_norm (Fvec z τ) (u, v)
            _ = ((Fintype.card ι : ℝ) ^ 2) * ‖Fvec z τ‖ := by
                simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
        have h1 := hH0_step ![i, l] τ hτ z hz
        calc ‖Fvec' z τ (i, l)‖
            ≤ A_a * Real.exp (-α_a * τ) + A_b * Real.exp (-α_b * τ) * S_G τ z := h1
          _ ≤ A_a * Real.exp (-α_a * τ) +
              A_b * Real.exp (-α_b * τ) * (((Fintype.card ι : ℝ) ^ 2) * ‖Fvec z τ‖) := by
              gcongr
          _ = A_a * Real.exp (-α_a * τ) + b_gron * Real.exp (-α_b * τ) * ‖Fvec z τ‖ := by
              dsimp only [b_gron]; ring
      have hinit_bd : ∃ M₀ ≥ 0, ∀ z ∈ K, ‖Fvec z τ₀‖ ≤ M₀ := by
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · exact ⟨0, le_rfl, fun _ hz ↦ hz.elim⟩
        have hcont : ContinuousOn (fun z ↦ ‖Fvec z τ₀‖) K := by
          refine ContinuousOn.norm (continuousOn_pi.mpr fun p ↦ ?_)
          have hDm : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ (m + 1) (G τ₀ p.1 p.2))
              (extChartAt I x₀).target := fun w hw ↦
            (((hG_sm τ₀ le_rfl p.1 p.2).contDiffAt (hV_open.mem_nhds hw)).iteratedFDeriv_right
              (m := ∞) (by simp)).contDiffWithinAt
          exact hDm.continuousOn.mono hKV
        obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hcont
        exact ⟨‖Fvec z₀ τ₀‖, norm_nonneg _, fun z hz ↦ hz₀ hz⟩
      obtain ⟨M₀, hM₀_nn, hM₀⟩ := hinit_bd
      let γ : ℝ := min α_a α_b
      let K_gr : ℝ := b_gron * Real.exp (-(α_b - γ) * τ₀)
      let ε_gr : ℝ := A_a * Real.exp (-(α_a - γ) * τ₀)
      let s_gr : ℝ := γ⁻¹ * Real.exp (-γ * τ₀)
      let B_succ : ℝ := max B_m (gronwallBound M₀ K_gr ε_gr s_gr)
      have hB_succ_ge1 : 1 ≤ B_succ := le_trans hB_m_ge1 (le_max_left _ _)
      have hG_bd_succ : ∀ j ≤ m + 1, ∀ i l : ι, ∀ τ ≥ τ₀, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ j (G τ i l) z‖ ≤ B_succ := by
        intro j hj i l τ hτ z hz
        rcases Nat.of_le_succ hj with hjm | rfl
        · exact le_trans (hG_bd_m j hjm i l τ hτ z hz) (le_max_left _ _)
        · have hgr := norm_le_of_norm_deriv_le_exp hA_a.le hb_gron_nn hα_a hα_b
            (hFvec_deriv z hz) (hFvec_bd z hz) hτ
          have hK_nn : 0 ≤ K_gr := by dsimp only [K_gr]; positivity
          have hs_nn : 0 ≤ s_gr := by
            have hγ : 0 < γ := lt_min hα_a hα_b
            dsimp only [s_gr]; positivity
          have hgr_mono : gronwallBound ‖Fvec z τ₀‖ K_gr ε_gr s_gr ≤
              gronwallBound M₀ K_gr ε_gr s_gr := by
            rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
            · rw [← hK0, gronwallBound_K0, gronwallBound_K0]
              linarith [hM₀ z hz]
            · rw [gronwallBound_of_K_ne_0 hKpos.ne', gronwallBound_of_K_ne_0 hKpos.ne']
              have hexp : 0 ≤ Real.exp (K_gr * s_gr) := (Real.exp_pos _).le
              nlinarith [hM₀ z hz]
          have hle : ‖iteratedFDeriv ℝ (m + 1) (G τ i l) z‖ ≤ ‖Fvec z τ‖ :=
            norm_le_pi_norm (Fvec z τ) (i, l)
          exact le_trans (le_trans hle (le_trans hgr hgr_mono)) (le_max_right _ _)
      refine ⟨⟨B_succ, hB_succ_ge1, hG_bd_succ⟩, fun r hr k ↦ ?_⟩
      rcases Nat.of_le_succ hr with hrm | rfl
      · exact hH_bd_m r hrm k
      · obtain ⟨A_up_k, hA_up_k, α_up_k, hα_up_k, hbd_up_k⟩ := hH_bd_m m le_rfl (k + 1)
        have hlo_k_ex : ∀ q : Fin (m + 1), ∃ A > 0, ∃ α > 0, ∀ σ : Fin ((1 + k) + 1) → ι,
            ∀ τ ≥ τ₀, ∀ z ∈ K, ‖iteratedFDeriv ℝ q.val (Hcov τ k σ) z‖ ≤ A * Real.exp (-α * τ) :=
          fun q ↦ hH_bd_m q.val (Nat.lt_succ_iff.mp q.isLt) k
        choose A_lo_k hA_lo_k α_lo_k hα_lo_k hbd_lo_k using hlo_k_ex
        let C_Γ_tot : ℝ := C_Γ0 + C_Γ1 * ((Fintype.card ι : ℝ) ^ 2 * B_succ)
        have hCΓtot_nn : 0 ≤ C_Γ_tot := by
          have hB_nn : 0 ≤ B_succ := le_trans zero_le_one hB_succ_ge1
          dsimp only [C_Γ_tot]; positivity
        have hΓ_unif (i j l : ι) (τ : ℝ) (hτ : τ₀ ≤ τ) (z : E) (hz : z ∈ K) :
            ‖iteratedFDeriv ℝ m (Γ τ i j l) z‖ ≤ C_Γ_tot + 0 * (0 : ℝ) := by
          rw [mul_zero, add_zero]
          have h1 := (hΓ_bds τ hτ z hz).2.2 i j l
          have hS_bd : S_G τ z ≤ (Fintype.card ι : ℝ) ^ 2 * B_succ := by
            calc S_G τ z ≤ ∑ _ : ι, ∑ _ : ι, B_succ :=
                  Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
                    hG_bd_succ (m + 1) le_rfl u v τ hτ z hz
              _ = (Fintype.card ι : ℝ) ^ 2 * B_succ := by
                  simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
          have h2 : C_Γ1 * S_G τ z ≤ C_Γ1 * ((Fintype.card ι : ℝ) ^ 2 * B_succ) :=
            mul_le_mul_of_nonneg_left hS_bd hCΓ1_nn
          dsimp only [C_Γ_tot]; linarith
        have hΓ_lt_unif (q : ℕ) (hq : q < m) (i j l : ι) (τ : ℝ) (hτ : τ₀ ≤ τ)
            (z : E) (hz : z ∈ K) :
            ‖iteratedFDeriv ℝ q (Γ τ i j l) z‖ ≤ C_Γ_tot := by
          have h1 := (hΓ_bds τ hτ z hz).2.1 q hq i j l
          have hB_nn : 0 ≤ B_succ := le_trans zero_le_one hB_succ_ge1
          have hnn : 0 ≤ C_Γ1 * ((Fintype.card ι : ℝ) ^ 2 * B_succ) := by positivity
          dsimp only [C_Γ_tot]; linarith
        obtain ⟨Aa, hAa, αa, hαa, Ab, _, αb, _, hstep_k⟩ :=
          chart_step_hcov_bound b hV_open hKV hHcov_sm hΓ_sm hfderiv_Hcov
            m k A_up_k α_up_k A_lo_k α_lo_k hA_up_k hα_up_k hA_lo_k hα_lo_k
            hbd_up_k hbd_lo_k C_Γ_tot 0 (fun _ _ ↦ 0) hCΓtot_nn le_rfl (fun _ _ ↦ le_rfl)
            hΓ_lt_unif hΓ_unif
        refine ⟨Aa, hAa, αa, hαa, fun σ τ hτ z hz ↦ ?_⟩
        simpa only [mul_zero, add_zero] using hstep_k σ τ hτ z hz

/-- Corollary of `chart_bootstrap_exp_decay_on_compact`: for every derivative order `m`, basis
indices `i, l`, and compact `K ⊆ (extChartAt I x₀).target`, `iteratedFDeriv ℝ m (G τ i l)`
converges uniformly on `K` as `τ → ∞`. -/
theorem chart_tendstoUniformlyOn_iteratedFDeriv [I.Boundaryless] [T2Space M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, CovForm I M 1 x} {τ_open τ₀ : ℝ} (hτ_open : τ_open < τ₀)
    (hg_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (Ioi τ_open ×ˢ Set.univ))
    (hderiv : ∀ τ > τ_open, ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v) (h τ x u v) τ)
    (hh_sm : ∀ τ ≥ τ₀, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h τ)))
    (hh_exp : ∀ k : ℕ, ∃ Ck > 0, ∃ δk > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) (1 + k) (metricIteratedCovDeriv (g τ) 1 k (h τ)) x ≤
        Ck * Real.exp (-δk * τ))
    {ι : Type*} (b : Module.Basis ι ℝ E)
    (x₀ : M) {K : Set E} (hKV : K ⊆ (extChartAt I x₀).target) (hK : IsCompact K)
    (m : ℕ) (i l : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    let G (τ : ℝ) (w : E) : ℝ :=
      (g τ).inner (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w))
    ∃ L : E → (E [×m]→L[ℝ] ℝ),
      TendstoUniformlyOn (fun τ ↦ iteratedFDeriv ℝ m (G τ)) L atTop K := by
  intro e y G
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hG_joint : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2)
      (Ioi τ_open ×ˢ (extChartAt I x₀).target) :=
    contDiffOn_chartMetric_joint isOpen_Ioi hg_sm b x₀ i l
  have hboot := chart_bootstrap_exp_decay_on_compact hτ_open hg_sm hderiv hh_sm hh_exp b x₀ hKV hK m
  obtain ⟨A, hA, α, hα, hH_bd⟩ := hboot.2 m le_rfl 0
  let H₀ (τ : ℝ) (w : E) : ℝ := h τ (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w))
  have hH₀_eq (τ : ℝ) : H₀ τ = fun w ↦ evalCov I M (1 + 0)
      (metricIteratedCovDeriv (g τ) 1 0 (h τ) (y w))
      (fun q : Fin ((1 + 0) + 1) ↦ e.localFrame b (![i, l] q) (y w)) := by
    ext w; dsimp only [H₀]; rw [metricIteratedCovDeriv_zero, evalCov_succ, evalCov_zero]; rfl
  refine tendstoUniformlyOn_of_norm_deriv_le_exp (τ₀ := τ₀)
    (F' := fun τ ↦ iteratedFDeriv ℝ m (H₀ τ)) hA.le hα (fun z hz τ hτ ↦ ?_)
    (fun z hz τ hτ ↦ ?_)
  · exact hasDerivAt_iteratedFDeriv_prod_right isOpen_Ioi hV_open hG_joint
      (H := fun p ↦ H₀ p.1 p.2)
      (fun t ht w _ ↦ hderiv t ht (y w) (e.localFrame b i (y w)) (e.localFrame b l (y w)))
      m (lt_of_lt_of_le hτ_open hτ) (hKV hz)
  · rw [hH₀_eq τ]
    exact hH_bd ![i, l] τ hτ z hz

end ChartInduction

end TauCeti.Manifold

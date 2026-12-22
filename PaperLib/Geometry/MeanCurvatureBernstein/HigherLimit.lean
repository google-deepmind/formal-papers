module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

import PaperLib.Geometry.MeanCurvatureBernstein.HigherBarrier
import PaperLib.Geometry.MeanCurvatureBernstein.HigherBootstrap
import PaperLib.Geometry.MeanCurvatureBernstein.HigherDirichlet
import PaperLib.Geometry.MinimalSurface.HigherGradient
import PaperLib.Geometry.MeanCurvatureBernstein.HigherRegularity

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Entire Non-Affine Minimal Graph on `ℝ⁸` via Exhaustion and Compactness

Constructs the Bombieri–De Giorgi–Giusti entire smooth non-affine minimal graph on `ℝ⁸` by passing
to a locally `C²`-convergent diagonal subsequence of the Dirichlet solutions `u_k` on `B_{k+1}`
produced in `HigherDirichlet.lean`.

## Proof outline
1. For every `k : ℕ`, let `u_k` be the Dirichlet minimal graph on `B_{k+1}` with
   `barrierSub ≤ u_k ≤ barrierSuper` on `closedBall 0 (k + 1) ∩ barrierClosedSector` and cubic
   growth `|u_k z| ≤ ‖z‖³ + 30 ‖z‖² + 500 ‖z‖`.
2. On every fixed ball `B_{N+1}`, for `k ≥ 8 (N + 1)`, the Bombieri–De Giorgi–Miranda interior
   gradient estimate (`HigherGradient.lean`) and the interior `C^{2,α}` Schauder estimate
   (`HigherRegularity.lean`) give uniform `C^{2,α}` bounds on `(u_k, D u_k, D² u_k)` on
   `closedBall 0 (N + 1)`.
3. Arzelà–Ascoli on the compact ball `closedBall 0 (N + 1)` followed by Cantor diagonalization
   extracts a strictly monotone subsequence `diag : ℕ → ℕ` along which `(u_{diag n}, D u_{diag n},
   D² u_{diag n})` converges uniformly on every `closedBall 0 (N + 1)` to continuous limits.
4. Term-by-term differentiation gives a global `C²` function `u : ℝ⁸ → ℝ` solving
   `graphMeanCurvature u = 0` everywhere; elliptic bootstrapping (`HigherBootstrap.lean`) promotes
   `u` to `ContDiff ℝ ∞ u`.
5. Pointwise passage of `barrierSub ≤ u_{diag n}` yields `barrierSub z ≤ u z` on the entire closed
   sector `{halfSqB z ≤ halfSqA z}`. Since `barrierSub (t • e₀)` grows like `t³ / (8 √2)` as
   `t → +∞`, `u` cannot be affine.

## Main declarations
- `TauCeti.exists_nonAffine_entire_minimal_graph_fin_eight`: pure-proof under standard Lean axioms
  of the Bombieri–De
  Giorgi–Giusti counterexample theorem on `ℝ⁸`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace TauCeti

private abbrev E8 := EuclideanSpace ℝ (Fin 8)

private abbrev Jet2 := ℝ × (E8 →L[ℝ] ℝ) × (E8 →L[ℝ] E8 →L[ℝ] ℝ)

/-! ### Part 1: Sequential Arzelà–Ascoli for bounded Hölder sequences on `closedBall 0 R` -/

private theorem exists_uniform_subseq_compact {P : Type*} [NormedAddCommGroup P]
    [ProperSpace P] (K : Set E8) [CompactSpace K] {F : ℕ → E8 → P} {C L α : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L)
    (hbd : ∀ n, ∀ x ∈ K, ‖F n x‖ ≤ C)
    (hhol : ∀ n, ∀ x ∈ K, ∀ y ∈ K, ‖F n x - F n y‖ ≤ L * ‖x - y‖ ^ α) :
    ∃ (g : E8 → P) (ψ : ℕ → ℕ),
      ContinuousOn g K ∧ StrictMono ψ ∧ TendstoUniformlyOn (fun n ↦ F (ψ n)) g atTop K := by
  classical
  have hcont (n : ℕ) : Continuous (fun x : K ↦ F n x.val) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let δ : ℝ := (ε / (L + 1)) ^ α⁻¹
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hxy : ‖y.val - x.val‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    have hpow : ‖y.val - x.val‖ ^ α ≤ δ ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hxy.le hα.le
    have hδpow : δ ^ α = ε / (L + 1) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rw [dist_eq_norm]
    calc ‖F n y.val - F n x.val‖ ≤ L * ‖y.val - x.val‖ ^ α :=
        hhol n y.val y.property x.val x.property
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (hδpow ▸ hpow) hL
      _ = ε * (L / (L + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hε
      _ = ε := mul_one ε
  let f (n : ℕ) : BoundedContinuousFunction K P :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ F n x.val, hcont n⟩
  let A : Set (BoundedContinuousFunction K P) := range f
  have hin : ∀ h : BoundedContinuousFunction K P, ∀ x : K, h ∈ A → h x ∈ closedBall (0 : P) C := by
    rintro _ x ⟨n, rfl⟩
    simpa [f, mem_closedBall_zero_iff] using hbd n x.val x.property
  have heq : Equicontinuous (fun (h : A) (x : K) ↦ h.val x) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let δ : ℝ := (ε / (L + 1)) ^ α⁻¹ / 2
    have hδ : 0 < δ := by positivity
    refine ⟨Metric.ball x₀ δ, Metric.ball_mem_nhds x₀ hδ, fun x hx y hy ⟨_, n, rfl⟩ ↦ ?_⟩
    have hxy : ‖x.val - y.val‖ < (ε / (L + 1)) ^ α⁻¹ := by
      have hx' : dist x x₀ < δ := hx
      have hy' : dist y x₀ < δ := hy
      have htri : dist x y < 2 * δ := by
        have := dist_triangle_right x y x₀
        linarith
      have h2 : 2 * δ = (ε / (L + 1)) ^ α⁻¹ := by dsimp only [δ]; ring
      simpa [Subtype.dist_eq, dist_eq_norm, h2] using htri
    have hpow : ‖x.val - y.val‖ ^ α ≤ ((ε / (L + 1)) ^ α⁻¹) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) hxy.le hα.le
    have hδpow : ((ε / (L + 1)) ^ α⁻¹) ^ α = ε / (L + 1) := by
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
    change dist (F n x.val) (F n y.val) < ε
    rw [dist_eq_norm]
    calc ‖F n x.val - F n y.val‖ ≤ L * ‖x.val - y.val‖ ^ α :=
        hhol n x.val x.property y.val y.property
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (hδpow ▸ hpow) hL
      _ = ε * (L / (L + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith)) hε
      _ = ε := mul_one ε
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : P) C) (isCompact_closedBall 0 C)
      A hin heq
  have hf_mem (n : ℕ) : f n ∈ closure A := subset_closure ⟨n, rfl⟩
  obtain ⟨gK, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.isSeqCompact hf_mem
  let g : E8 → P := fun x ↦ if hx : x ∈ K then gK ⟨x, hx⟩ else 0
  have hunif : TendstoUniformlyOn (fun n ↦ F (ψ n)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hψ_lim
    obtain ⟨N, hN⟩ := hψ_lim ε hε
    refine eventually_atTop.2 ⟨N, fun n hn x hx ↦ ?_⟩
    have hgx : g x = gK ⟨x, hx⟩ := dite_eq_left hx
    rw [hgx, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x, hx⟩).trans_lt (hN n hn)
  have hg_cont : ContinuousOn g K := by
    have hcont_on (n : ℕ) : ContinuousOn (F (ψ n)) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcont (ψ n)
    exact hunif.continuousOn (Eventually.of_forall hcont_on).frequently
  exact ⟨g, ψ, hg_cont, hψ_mono, hunif⟩

private theorem exists_uniform_subseq_closedBall {P : Type*} [NormedAddCommGroup P]
    [ProperSpace P] {R : ℝ} {F : ℕ → E8 → P} {C L α : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L)
    (hbd : ∀ n, ∀ x ∈ closedBall (0 : E8) R, ‖F n x‖ ≤ C)
    (hhol : ∀ n, ∀ x ∈ closedBall (0 : E8) R, ∀ y ∈ closedBall (0 : E8) R,
      ‖F n x - F n y‖ ≤ L * ‖x - y‖ ^ α) :
    ∃ (g : E8 → P) (ψ : ℕ → ℕ),
      ContinuousOn g (closedBall (0 : E8) R) ∧ StrictMono ψ ∧
      TendstoUniformlyOn (fun n ↦ F (ψ n)) g atTop (closedBall (0 : E8) R) := by
  have hcomp : CompactSpace (closedBall (0 : E8) R) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : E8) R)
  exact @exists_uniform_subseq_compact P _ _ (closedBall (0 : E8) R) hcomp F C L α
    hα hL hbd hhol

/-! ### Part 2: Uniform `C^{2,α}` bounds on `closedBall 0 (N + 1)` for the Dirichlet sequence -/

private theorem norm_fderiv_le_norm_gradient (u : E8 → ℝ) (x : E8) :
    ‖fderiv ℝ u x‖ ≤ ‖∇ u x‖ := by
  have hfd : fderiv ℝ u x = innerSL ℝ (∇ u x) := by
    ext v; simp [inner_gradient_left]
  rw [hfd]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    simpa [Real.norm_eq_abs, innerSL_apply_apply] using abs_real_inner_le_norm (∇ u x) v

private theorem uniform_jet2_bounds_on_ball
    (uSeq : ℕ → E8 → ℝ)
    (hinf : ∀ k : ℕ, ContDiffOn ℝ ∞ (uSeq k) (ball (0 : E8) ((k : ℝ) + 1)))
    (hH0 : ∀ k : ℕ, ∀ z ∈ ball (0 : E8) ((k : ℝ) + 1), graphMeanCurvature (uSeq k) z = 0)
    (hpoly : ∀ k : ℕ, ∀ z ∈ closedBall (0 : E8) ((k : ℝ) + 1),
      |uSeq k z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖)
    (N : ℕ) :
    ∃ (C L α : ℝ), 0 < α ∧ 0 ≤ L ∧
      ∀ k ≥ 8 * (N + 1),
        (∀ x ∈ closedBall (0 : E8) ((N : ℝ) + 1),
          ‖(uSeq k x, fderiv ℝ (uSeq k) x, fderiv ℝ (fderiv ℝ (uSeq k)) x)‖ ≤ C) ∧
        (∀ x ∈ closedBall (0 : E8) ((N : ℝ) + 1), ∀ y ∈ closedBall (0 : E8) ((N : ℝ) + 1),
          ‖(uSeq k x, fderiv ℝ (uSeq k) x, fderiv ℝ (fderiv ℝ (uSeq k)) x) -
            (uSeq k y, fderiv ℝ (uSeq k) y, fderiv ℝ (fderiv ℝ (uSeq k)) y)‖ ≤
            L * ‖x - y‖ ^ α) := by
  let R₀ : ℝ := (N : ℝ) + 1
  have hR₀ : 0 < R₀ := by positivity
  let K : ℝ := (8 * R₀) ^ 3 + 30 * (8 * R₀) ^ 2 + 500 * (8 * R₀)
  have hK : 0 < K := by positivity
  let M : ℝ := (Real.exp (2048 * K ^ 2 / (4 * R₀) ^ 2) + 1) * max 2 (48 * K / (4 * R₀))
  have hM : 0 ≤ M := by positivity
  open PaperLib.Geometry.MeanCurvatureBernstein in
  obtain ⟨α₀, C_hess, K_hess, hα₀_pos, hα₀_lt1, hChess_nn, hreg⟩ :=
    exists_hessian_bound_and_holder_of_graphMeanCurvature_eq_zero (n := 7) M (4 * R₀)
      (by positivity)
  have hα_pos : 0 < (α₀ : ℝ) := NNReal.coe_pos.2 hα₀_pos
  have hα_lt1 : (α₀ : ℝ) < 1 := by exact_mod_cast hα₀_lt1
  let C : ℝ := max K (max M C_hess)
  let A : ℝ := (2 * R₀ + 1) ^ (1 - (α₀ : ℝ))
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  let L : ℝ := max (M * A) (max (C_hess * A) (K_hess : ℝ))
  refine ⟨C, L, (α₀ : ℝ), hα_pos, le_trans (by positivity) (le_max_left _ _), fun k hk ↦ ?_⟩
  have h8R_le : 8 * R₀ ≤ (k : ℝ) + 1 := by
    have hk' : (8 * (N + 1) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [R₀]; linarith
  have hsub8 : ball (0 : E8) (8 * R₀) ⊆ ball (0 : E8) ((k : ℝ) + 1) :=
    ball_subset_ball h8R_le
  have hsub4 : ball (0 : E8) (4 * R₀) ⊆ ball (0 : E8) ((k : ℝ) + 1) :=
    (ball_subset_ball (by linarith : 4 * R₀ ≤ 8 * R₀)).trans hsub8
  have hcl_sub4 : closedBall (0 : E8) R₀ ⊆ ball (0 : E8) (4 * R₀) :=
    closedBall_subset_ball (by linarith)
  have hbd8 : ∀ z ∈ ball (0 : E8) (8 * R₀), |uSeq k z| ≤ K := by
    intro z hz
    have hz_norm : ‖z‖ ≤ 8 * R₀ := le_of_lt (by simpa [mem_ball_zero_iff] using hz)
    have hz_cl : z ∈ closedBall (0 : E8) ((k : ℝ) + 1) := ball_subset_closedBall (hsub8 hz)
    have hp := hpoly k z hz_cl
    have h1 : ‖z‖ ^ 3 ≤ (8 * R₀) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 3
    have h2 : ‖z‖ ^ 2 ≤ (8 * R₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    dsimp only [K]; linarith
  have hgrad4 : ∀ x₀ ∈ ball (0 : E8) (4 * R₀), ‖∇ (uSeq k) x₀‖ ≤ M := by
    intro x₀ hx₀
    have hball_sub : ball x₀ (4 * R₀) ⊆ ball (0 : E8) (8 * R₀) := by
      intro z hz
      simp only [mem_ball, dist_eq_norm, sub_zero] at hx₀ hz ⊢
      calc ‖z‖ = ‖(z - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 4 * R₀ + 4 * R₀ := add_lt_add hz hx₀
        _ = 8 * R₀ := by ring
    have hgrad_x₀ :=
      PaperLib.Geometry.MinimalSurface.norm_gradient_le_of_graphMeanCurvature_eq_zero
        (by positivity) hK
        ((hinf k).of_le (by simp) |>.mono (hball_sub.trans hsub8))
        (fun z hz ↦ hH0 k z (hsub8 (hball_sub hz)))
        (fun z hz ↦ hbd8 z (hball_sub hz))
    have hconst : (256 : ℝ) * ((8 : ℕ) : ℝ) = 2048 := by norm_num
    rw [hconst] at hgrad_x₀
    exact hgrad_x₀
  have hhess_and_hol := hreg 0 (uSeq k)
    ((hinf k).of_le (by simp) |>.mono hsub4)
    (fun x hx ↦ hH0 k x (hsub4 hx))
    hgrad4
  have h4div4 : 4 * R₀ / 4 = R₀ := by ring
  rw [h4div4] at hhess_and_hol
  have hdiff1 : ∀ x ∈ closedBall (0 : E8) R₀, DifferentiableAt ℝ (uSeq k) x := fun x hx ↦
    ((hinf k).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (hsub4 (hcl_sub4 hx)))
  have hdiff2 : ∀ x ∈ closedBall (0 : E8) R₀, DifferentiableAt ℝ (fderiv ℝ (uSeq k)) x := by
    intro x hx
    have h2 : ContDiffOn ℝ 2 (uSeq k) (ball (0 : E8) ((k : ℝ) + 1)) := (hinf k).of_le (by simp)
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ (uSeq k)) (ball (0 : E8) ((k : ℝ) + 1)) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 1)).1 h2 |>.2.2
    exact (hfd_c1.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (hsub4 (hcl_sub4 hx)))
  have hfd_bd : ∀ x ∈ closedBall (0 : E8) R₀, ‖fderiv ℝ (uSeq k) x‖ ≤ M := fun x hx ↦
    (norm_fderiv_le_norm_gradient (uSeq k) x).trans (hgrad4 x (hcl_sub4 hx))
  have hlip_to_hol : ∀ x ∈ closedBall (0 : E8) R₀, ∀ y ∈ closedBall (0 : E8) R₀,
      ‖x - y‖ ≤ A * ‖x - y‖ ^ (α₀ : ℝ) := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy, hα_pos.ne']
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hle2R : ‖x - y‖ ≤ 2 * R₀ + 1 := by
        have hx' : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hx
        have hy' : ‖y‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hy
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ R₀ + R₀ := add_le_add hx' hy'
          _ ≤ 2 * R₀ + 1 := by linarith
      have hpow1 : ‖x - y‖ ^ (1 - (α₀ : ℝ)) ≤ A :=
        Real.rpow_le_rpow hpos.le hle2R (by linarith)
      have hmul : ‖x - y‖ = ‖x - y‖ ^ (1 - (α₀ : ℝ)) * ‖x - y‖ ^ (α₀ : ℝ) := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - (α₀ : ℝ)) * ‖x - y‖ ^ (α₀ : ℝ) := hmul
        _ ≤ A * ‖x - y‖ ^ (α₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg hpos.le _)
  constructor
  · intro x hx
    rw [Prod.norm_def, Prod.norm_def]
    dsimp only [C]
    refine max_le ?_ (max_le ?_ ?_)
    · have hx8 : x ∈ ball (0 : E8) (8 * R₀) :=
        ball_subset_ball (by linarith) (hcl_sub4 hx)
      exact le_max_of_le_left (by rw [Real.norm_eq_abs]; exact hbd8 x hx8)
    · exact le_max_of_le_right (le_max_of_le_left (hfd_bd x hx))
    · exact le_max_of_le_right (le_max_of_le_right (hhess_and_hol.1 x hx))
  · intro x hx y hy
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def]
    dsimp only [L]
    have h1 : ‖uSeq k x - uSeq k y‖ ≤ (M * A) * ‖x - y‖ ^ (α₀ : ℝ) := by
      have hlip := (convex_closedBall (0 : E8) R₀).norm_image_sub_le_of_norm_fderiv_le
        hdiff1 hfd_bd hy hx
      calc ‖uSeq k x - uSeq k y‖ ≤ M * ‖x - y‖ := hlip
        _ ≤ M * (A * ‖x - y‖ ^ (α₀ : ℝ)) := mul_le_mul_of_nonneg_left (hlip_to_hol x hx y hy) hM
        _ = (M * A) * ‖x - y‖ ^ (α₀ : ℝ) := by ring
    have h2 : ‖fderiv ℝ (uSeq k) x - fderiv ℝ (uSeq k) y‖ ≤
        (C_hess * A) * ‖x - y‖ ^ (α₀ : ℝ) := by
      have hlip := (convex_closedBall (0 : E8) R₀).norm_image_sub_le_of_norm_fderiv_le
        hdiff2 hhess_and_hol.1 hy hx
      calc ‖fderiv ℝ (uSeq k) x - fderiv ℝ (uSeq k) y‖ ≤ C_hess * ‖x - y‖ := hlip
        _ ≤ C_hess * (A * ‖x - y‖ ^ (α₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlip_to_hol x hx y hy) hChess_nn
        _ = (C_hess * A) * ‖x - y‖ ^ (α₀ : ℝ) := by ring
    have h3 : ‖fderiv ℝ (fderiv ℝ (uSeq k)) x - fderiv ℝ (fderiv ℝ (uSeq k)) y‖ ≤
        (K_hess : ℝ) * ‖x - y‖ ^ (α₀ : ℝ) := by
      simpa [dist_eq_norm] using hhess_and_hol.2.dist_le hx hy
    have hrpow_nn : 0 ≤ ‖x - y‖ ^ (α₀ : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    refine max_le ?_ (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn)
    · exact h2.trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) hrpow_nn)
    · exact h3.trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_right _ _)) hrpow_nn)

/-! ### Part 3: Cantor diagonal extraction across all radii `N + 1` -/

private theorem exists_diagonal_c2_limit
    (uSeq : ℕ → E8 → ℝ)
    (hinf : ∀ k : ℕ, ContDiffOn ℝ ∞ (uSeq k) (ball (0 : E8) ((k : ℝ) + 1)))
    (hH0 : ∀ k : ℕ, ∀ z ∈ ball (0 : E8) ((k : ℝ) + 1), graphMeanCurvature (uSeq k) z = 0)
    (hpoly : ∀ k : ℕ, ∀ z ∈ closedBall (0 : E8) ((k : ℝ) + 1),
      |uSeq k z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖) :
    ∃ (diag : ℕ → ℕ) (u : E8 → ℝ) (du : E8 → E8 →L[ℝ] ℝ)
      (d2u : E8 → E8 →L[ℝ] E8 →L[ℝ] ℝ),
      StrictMono diag ∧ Continuous d2u ∧
      ∀ N : ℕ,
        TendstoUniformlyOn (fun n ↦ uSeq (diag n)) u atTop (closedBall (0 : E8) ((N : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun n ↦ fderiv ℝ (uSeq (diag n))) du atTop
          (closedBall (0 : E8) ((N : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun n ↦ fderiv ℝ (fderiv ℝ (uSeq (diag n)))) d2u atTop
          (closedBall (0 : E8) ((N : ℝ) + 1)) := by
  let jet (k : ℕ) (x : E8) : Jet2 :=
    (uSeq k x, fderiv ℝ (uSeq k) x, fderiv ℝ (fderiv ℝ (uSeq k)) x)
  have hstep (N : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ (ψ : ℕ → ℕ) (g : E8 → Jet2),
        StrictMono ψ ∧ ContinuousOn g (closedBall (0 : E8) ((N : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun n ↦ jet (φ (ψ n))) g atTop
          (closedBall (0 : E8) ((N : ℝ) + 1)) := by
    obtain ⟨C, L, α, hα, hL, hbd⟩ := uniform_jet2_bounds_on_ball uSeq hinf hH0 hpoly N
    let shift : ℕ → ℕ := fun n ↦ n + 8 * (N + 1)
    have hshift : StrictMono shift := fun a b hab ↦ Nat.add_lt_add_right hab _
    have hge (n : ℕ) : 8 * (N + 1) ≤ φ (shift n) :=
      le_trans (Nat.le_add_left _ n) (hφ.id_le (shift n))
    obtain ⟨g, χ, hg, hχ, hunif⟩ := exists_uniform_subseq_closedBall
      (R := (N : ℝ) + 1) (F := fun n ↦ jet (φ (shift n))) (C := C) (L := L) (α := α) hα hL
      (fun n x hx ↦ (hbd _ (hge n)).1 x hx)
      (fun n x hx y hy ↦ (hbd _ (hge n)).2 x hx y hy)
    exact ⟨shift ∘ χ, g, hshift.comp hχ, hg, hunif⟩
  -- Build nested subsequences `sub N` converging uniformly on `closedBall 0 N` (for `N ≥ 1`).
  let nextSub (N : ℕ) (p : {φ : ℕ → ℕ // StrictMono φ}) : {φ : ℕ → ℕ // StrictMono φ} :=
    let h := Classical.choose_spec (hstep N p.val p.property)
    ⟨p.val ∘ Classical.choose (hstep N p.val p.property), p.property.comp
        (Classical.choose_spec h).1⟩
  let seqRec : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun N p ↦ nextSub N p
  have hsub_unif (N : ℕ) : ∃ g : E8 → Jet2,
      ContinuousOn g (closedBall (0 : E8) ((N : ℝ) + 1)) ∧
      TendstoUniformlyOn (fun n ↦ jet ((seqRec (N + 1)).val n)) g atTop
        (closedBall (0 : E8) ((N : ℝ) + 1)) := by
    have h := Classical.choose_spec (hstep N (seqRec N).val (seqRec N).property)
    exact ⟨Classical.choose h, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  choose gBall hgBall_cont hgBall_unif using hsub_unif
  have hnest : ∀ j k, j ≤ k → ∃ f : ℕ → ℕ, StrictMono f ∧ (seqRec k).val = (seqRec j).val ∘ f := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ m hjm ih =>
      obtain ⟨f, hf, heq⟩ := ih
      let stepF := Classical.choose (hstep m (seqRec m).val (seqRec m).property)
      have hstep_mono : StrictMono stepF :=
        (Classical.choose_spec (Classical.choose_spec (hstep m (seqRec m).val
            (seqRec m).property))).1
      refine ⟨f ∘ stepF, hf.comp hstep_mono, ?_⟩
      change (seqRec m).val ∘ stepF = (seqRec j).val ∘ (f ∘ stepF)
      rw [heq]; rfl
  let diag : ℕ → ℕ := fun n ↦ (seqRec n).val n
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let stepF := Classical.choose (hstep n (seqRec n).val (seqRec n).property)
    have hstep_mono : StrictMono stepF :=
      (Classical.choose_spec (Classical.choose_spec (hstep n (seqRec n).val (seqRec n).property))).1
    have h1 : n + 1 ≤ stepF (n + 1) := hstep_mono.id_le (n + 1)
    have h2 : n < stepF (n + 1) := Nat.lt_of_succ_le h1
    exact (seqRec n).property h2
  have hdiag_unif (N : ℕ) :
      TendstoUniformlyOn (fun n ↦ jet (diag n)) (gBall N) atTop
        (closedBall (0 : E8) ((N : ℝ) + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu := (Metric.tendstoUniformlyOn_iff.1 (hgBall_unif N)) ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hu
    refine eventually_atTop.2 ⟨max (N + 1) M₀, fun n hn x hx ↦ ?_⟩
    obtain ⟨f, hf_mono, heq⟩ := hnest (N + 1) n (le_of_max_le_left hn)
    have hdiag_eq : diag n = (seqRec (N + 1)).val (f n) := congrFun heq n
    rw [hdiag_eq]
    exact hM₀ (f n) (le_trans (le_of_max_le_right hn) (hf_mono.id_le n)) x hx
  -- Glue the local limits `gBall N` into a single global continuous limit `gLim : E8 → Jet2`.
  let idx (x : E8) : ℕ := ⌊‖x‖⌋₊
  have hx_mem (x : E8) : x ∈ closedBall (0 : E8) ((idx x : ℝ) + 1) := by
    simp only [mem_closedBall_zero_iff]
    exact (Nat.lt_floor_add_one ‖x‖).le
  let gLim : E8 → Jet2 := fun x ↦ gBall (idx x) x
  have hgLim_eq (N : ℕ) : EqOn gLim (gBall N) (closedBall (0 : E8) ((N : ℝ) + 1)) := by
    intro x hx
    have h1 : Tendsto (fun n ↦ jet (diag n) x) atTop (𝓝 (gBall (idx x) x)) :=
      (hdiag_unif (idx x)).tendsto_at (hx_mem x)
    have h2 : Tendsto (fun n ↦ jet (diag n) x) atTop (𝓝 (gBall N x)) :=
      (hdiag_unif N).tendsto_at hx
    exact tendsto_nhds_unique h1 h2
  have hgLim_unif (N : ℕ) :
      TendstoUniformlyOn (fun n ↦ jet (diag n)) gLim atTop
        (closedBall (0 : E8) ((N : ℝ) + 1)) :=
    (hdiag_unif N).congr_right fun x hx ↦ (hgLim_eq N hx).symm
  have hgLim_cont : Continuous gLim := by
    rw [continuous_iff_continuousAt]
    intro x
    have hmem : x ∈ ball (0 : E8) ((idx x : ℝ) + 1) := by
      simp only [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖x‖
    have hcon : ContinuousOn gLim (ball (0 : E8) ((idx x : ℝ) + 1)) :=
      ((hgBall_cont (idx x)).congr (hgLim_eq (idx x))).mono ball_subset_closedBall
    exact hcon.continuousAt (isOpen_ball.mem_nhds hmem)
  refine ⟨diag, fun x ↦ (gLim x).1, fun x ↦ (gLim x).2.1, fun x ↦ (gLim x).2.2,
    hdiag_mono, continuous_snd.comp (continuous_snd.comp hgLim_cont), fun N ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hgLim_unif N) ε hε] with n hn x hx
    exact (le_max_left _ _).trans_lt (hn x hx)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hgLim_unif N) ε hε] with n hn x hx
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hn x hx)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hgLim_unif N) ε hε] with n hn x hx
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hn x hx)

/-! ### Part 4: Passage of `ContDiff ℝ ∞`, `graphMeanCurvature = 0`, and non-affinity -/

private theorem tendsto_sum_fin8 {f : ℕ → Fin 8 → ℝ} {a : Fin 8 → ℝ}
    (h : ∀ i : Fin 8, Tendsto (fun n ↦ f n i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i : Fin 8, f n i) atTop (𝓝 (∑ i : Fin 8, a i)) := by
  simp only [Fin.sum_univ_eight]
  exact (((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).add (h 5)).add (h 6)).add (h 7)

private theorem graphMeanCurvature_tendsto_of_jet_tendsto {x : E8}
    {uSeq : ℕ → E8 → ℝ} {u : E8 → ℝ}
    (hu_c2 : ContDiffAt ℝ 2 u x)
    (hseq_c2 : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (uSeq n) x)
    (hdu : Tendsto (fun n ↦ fderiv ℝ (uSeq n) x) atTop (𝓝 (fderiv ℝ u x)))
    (hd2u : Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (uSeq n)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ u) x))) :
    Tendsto (fun n ↦ graphMeanCurvature (uSeq n) x) atTop (𝓝 (graphMeanCurvature u x)) := by
  have hgrad : Tendsto (fun n ↦ ∇ (uSeq n) x) atTop (𝓝 (∇ u x)) :=
    ((InnerProductSpace.toDual ℝ E8).symm.continuous.tendsto _).comp hdu
  have hW_cont : Continuous (fun p : E8 ↦ (√(1 + ‖p‖ ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_norm.pow 2))) fun p ↦ ?_
    exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hW : Tendsto (fun n ↦ (graphAreaElement (uSeq n) x)⁻¹) atTop
      (𝓝 (graphAreaElement u x)⁻¹) := by
    simp only [graphAreaElement_apply]
    exact (hW_cont.tendsto (∇ u x)).comp hgrad
  have hA_cont (i j : Fin 8) : Continuous (fun p : E8 ↦ invGraphMetricMatrix p i j) := by
    simp only [invGraphMetricMatrix_apply]
    refine continuous_const.sub (Continuous.div ?_ ?_ fun p ↦ by positivity)
    · exact ((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous)
    · exact continuous_const.add (continuous_norm.pow 2)
  have hH_entry (i j : Fin 8) :
      Tendsto (fun n ↦ fderiv ℝ (fderiv ℝ (uSeq n)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
    have h1 := ((ContinuousLinearMap.apply ℝ (E8 →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp hd2u
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single j (1 : ℝ))).continuous.tendsto _).comp h1
  have hsum : Tendsto (fun n ↦ (graphAreaElement (uSeq n) x)⁻¹ *
      ∑ i : Fin 8, ∑ j : Fin 8, invGraphMetricMatrix (∇ (uSeq n) x) i j *
        fderiv ℝ (fderiv ℝ (uSeq n)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) atTop
      (𝓝 ((graphAreaElement u x)⁻¹ *
        ∑ i : Fin 8, ∑ j : Fin 8, invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
    refine hW.mul (tendsto_sum_fin8 fun i ↦ tendsto_sum_fin8 fun j ↦ ?_)
    exact ((hA_cont i j).tendsto (∇ u x) |>.comp hgrad).mul (hH_entry i j)
  rw [← graphMeanCurvature_eq_sum hu_c2] at hsum
  refine hsum.congr' ?_
  filter_upwards [hseq_c2] with n hn
  exact (graphMeanCurvature_eq_sum hn).symm

private theorem not_isAffineGraphFun_of_barrierSub_le {u : E8 → ℝ}
    (hle : ∀ z ∈ barrierClosedSector, barrierSub z ≤ u z) :
    ¬ IsAffineGraphFun u := by
  rw [isAffineGraphFun_iff]
  rintro ⟨a, c, haff⟩
  let e₀ : E8 := EuclideanSpace.single (0 : Fin 8) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := max 2 (16 * (|a| + ‖c‖ + 1))
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht16 : 16 * (|a| + ‖c‖ + 1) ≤ t := le_max_right _ _
  have ht_pos : 0 < t := by linarith
  have hA : halfSqA (t • e₀) = t ^ 2 := by
    rw [halfSqA_def]
    simp [e₀, PiLp.smul_apply]
  have hB : halfSqB (t • e₀) = 0 := by
    rw [halfSqB_def]
    simp [e₀, PiLp.smul_apply]
  have hsec : t • e₀ ∈ barrierClosedSector := by
    change halfSqB (t • e₀) ≤ halfSqA (t • e₀)
    rw [hA, hB]; positivity
  have hsub_val : barrierSub (t • e₀) = t ^ 3 / 4 := by
    have hnorm : ‖t • e₀‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
    rw [barrierSub_on_sphere ht_pos.le hnorm, hA, hB]
    ring
  have hbar : t ^ 3 / 4 ≤ u (t • e₀) := hsub_val ▸ hle (t • e₀) hsec
  have hup : u (t • e₀) ≤ t * (|a| + ‖c‖ + 1) := by
    rw [haff (t • e₀), inner_smul_right]
    have hca : a ≤ |a| := le_abs_self a
    have hce : ⟪c, e₀⟫_ℝ ≤ ‖c‖ := by
      have h1 := (abs_le.1 (abs_real_inner_le_norm c e₀)).2
      rwa [he₀_norm, mul_one] at h1
    nlinarith [abs_nonneg a, norm_nonneg c]
  have hlow : t * (|a| + ‖c‖ + 1) < t ^ 3 / 4 := by
    have hpos_sum : 0 < |a| + ‖c‖ + 1 := by positivity
    nlinarith
  linarith

private theorem tendstoUniformlyOn_shift {P : Type*} [PseudoMetricSpace P] {F : ℕ → E8 → P}
    {g : E8 → P} {s : Set E8} (k : ℕ) (h : TendstoUniformlyOn F g atTop s) :
    TendstoUniformlyOn (fun n ↦ F (n + k)) g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h ε hε)
  exact eventually_atTop.2 ⟨M, fun n hn x hx ↦ hM (n + k) (le_trans hn (Nat.le_add_right n k)) x hx⟩

/-- **Bombieri–De Giorgi–Giusti Counterexample Theorem on `ℝ⁸` (under standard Lean axioms).**
There exists an entire `C^∞` minimal graph `u : ℝ⁸ → ℝ` (`graphMeanCurvature u ≡ 0`) which is
not globally affine. -/
theorem exists_nonAffine_entire_minimal_graph_fin_eight :
    ∃ u : EuclideanSpace ℝ (Fin 8) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x : EuclideanSpace ℝ (Fin 8), graphMeanCurvature u x = 0) ∧
      ¬ IsAffineGraphFun u := by
  have hex (k : ℕ) := exists_bdg_dirichlet_minimal_graph (R := (k : ℝ) + 1) (by linarith)
  choose uSeq hinf _ hH0 _ hsec hpoly using hex
  obtain ⟨diag, u, du, d2u, hdiag_mono, hd2u_cont, hunif⟩ :=
    exists_diagonal_c2_limit uSeq hinf hH0 hpoly
  -- Step 1: Term-by-term differentiation shows `fderiv ℝ u = du` and `fderiv ℝ (fderiv ℝ u) = d2u`.
  have hfd_u : ∀ x : E8, HasFDerivAt u (du x) x := by
    intro x
    let N : ℕ := ⌊‖x‖⌋₊
    have hxB : x ∈ ball (0 : E8) ((N : ℝ) + 1) := by
      simp only [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖x‖
    let shift (n : ℕ) : ℕ := n + (N + 1)
    have hshift_tend : Tendsto shift atTop atTop := tendsto_add_atTop_nat (N + 1)
    have hdu_unif : TendstoUniformlyOn (fun n ↦ fderiv ℝ (uSeq (diag (shift n)))) du atTop
        (ball (0 : E8) ((N : ℝ) + 1)) :=
      tendstoUniformlyOn_shift (N + 1) ((hunif N).2.1.mono ball_subset_closedBall)
    have hu_pt : ∀ y ∈ ball (0 : E8) ((N : ℝ) + 1),
        Tendsto (fun n ↦ uSeq (diag (shift n)) y) atTop (𝓝 (u y)) := fun y hy ↦
      (((hunif N).1.tendsto_at (ball_subset_closedBall hy)).comp hshift_tend)
    have hdiff_n : ∀ n, ∀ y ∈ ball (0 : E8) ((N : ℝ) + 1),
        HasFDerivAt (uSeq (diag (shift n))) (fderiv ℝ (uSeq (diag (shift n))) y) y := by
      intro n y hy
      have hsub : ball (0 : E8) ((N : ℝ) + 1) ⊆ ball (0 : E8) ((diag (shift n) : ℝ) + 1) := by
        refine ball_subset_ball ?_
        have h1 : N + 1 ≤ diag (shift n) := le_trans (Nat.le_add_left _ n) (hdiag_mono.id_le _)
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ (diag (shift n) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      exact (((hinf (diag (shift n))).differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hy))).hasFDerivAt
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hdu_unif hdiff_n hu_pt hxB
  have hdu_eq : fderiv ℝ u = du := funext fun x ↦ (hfd_u x).fderiv
  have hfd_du : ∀ x : E8, HasFDerivAt (fderiv ℝ u) (d2u x) x := by
    intro x
    rw [hdu_eq]
    let N : ℕ := ⌊‖x‖⌋₊
    have hxB : x ∈ ball (0 : E8) ((N : ℝ) + 1) := by
      simp only [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖x‖
    let shift (n : ℕ) : ℕ := n + (N + 1)
    have hshift_tend : Tendsto shift atTop atTop := tendsto_add_atTop_nat (N + 1)
    have hd2u_unif : TendstoUniformlyOn (fun n ↦ fderiv ℝ (fderiv ℝ (uSeq (diag (shift n))))) d2u
        atTop (ball (0 : E8) ((N : ℝ) + 1)) :=
      tendstoUniformlyOn_shift (N + 1) ((hunif N).2.2.mono ball_subset_closedBall)
    have hdu_pt : ∀ y ∈ ball (0 : E8) ((N : ℝ) + 1),
        Tendsto (fun n ↦ fderiv ℝ (uSeq (diag (shift n))) y) atTop (𝓝 (du y)) := fun y hy ↦
      (((hunif N).2.1.tendsto_at (ball_subset_closedBall hy)).comp hshift_tend)
    have hdiff_n : ∀ n, ∀ y ∈ ball (0 : E8) ((N : ℝ) + 1),
        HasFDerivAt (fderiv ℝ (uSeq (diag (shift n))))
          (fderiv ℝ (fderiv ℝ (uSeq (diag (shift n)))) y) y := by
      intro n y hy
      have hsub : ball (0 : E8) ((N : ℝ) + 1) ⊆ ball (0 : E8) ((diag (shift n) : ℝ) + 1) := by
        refine ball_subset_ball ?_
        have h1 : N + 1 ≤ diag (shift n) := le_trans (Nat.le_add_left _ n) (hdiag_mono.id_le _)
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ (diag (shift n) : ℝ) := by exact_mod_cast h1
        push_cast at h2; linarith
      have h2 : ContDiffOn ℝ 2 (uSeq (diag (shift n))) (ball (0 : E8) ((diag (shift n) : ℝ) + 1)) :=
        (hinf (diag (shift n))).of_le (by simp)
      have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (uSeq (diag (shift n))))
          (ball (0 : E8) ((diag (shift n) : ℝ) + 1)) :=
        (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 1)).1 h2 |>.2.2
      exact ((hc1.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (hsub hy))).hasFDerivAt
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd2u_unif hdiff_n hdu_pt hxB
  have hd2u_eq : fderiv ℝ (fderiv ℝ u) = d2u := funext fun x ↦ (hfd_du x).fderiv
  have hu_c2 : ContDiff ℝ 2 u := by
    have h2eq : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2eq, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hfd_u x).differentiableAt, by simp, ?_⟩
    change ContDiff ℝ 1 (fderiv ℝ u)
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hfd_du x).differentiableAt, ?_⟩
    rw [hd2u_eq]
    exact hd2u_cont
  -- Step 2: `graphMeanCurvature u x = 0` everywhere, hence `ContDiff ℝ ∞ u`.
  have hu_H0 : ∀ x : E8, graphMeanCurvature u x = 0 := by
    intro x
    let N : ℕ := ⌊‖x‖⌋₊
    have hxB : x ∈ ball (0 : E8) ((N : ℝ) + 1) := by
      simp only [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖x‖
    have hx_cl : x ∈ closedBall (0 : E8) ((N : ℝ) + 1) := ball_subset_closedBall hxB
    have hball_ev : ∀ᶠ n in atTop, x ∈ ball (0 : E8) ((diag n : ℝ) + 1) := by
      refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
      have h1 : N + 1 ≤ diag n := le_trans hn (hdiag_mono.id_le n)
      have h2 : ((N + 1 : ℕ) : ℝ) ≤ (diag n : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact ball_subset_ball (by linarith) hxB
    have hseq_c2 : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (uSeq (diag n)) x := by
      filter_upwards [hball_ev] with n hn
      exact ((hinf (diag n)).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hn)
    have hlim_H := graphMeanCurvature_tendsto_of_jet_tendsto (uSeq := fun n ↦ uSeq (diag n))
      hu_c2.contDiffAt hseq_c2
      (hdu_eq.symm ▸ (hunif N).2.1.tendsto_at hx_cl)
      (hd2u_eq.symm ▸ (hunif N).2.2.tendsto_at hx_cl)
    have hzero : Tendsto (fun n ↦ graphMeanCurvature (uSeq (diag n)) x) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hball_ev] with n hn
      exact (hH0 (diag n) x hn).symm
    exact tendsto_nhds_unique hlim_H hzero
  have hu_inf : ContDiff ℝ ∞ u := contDiff_infty_of_graphMeanCurvature_eq_zero hu_c2 hu_H0
  -- Step 3: `barrierSub z ≤ u z` on `barrierClosedSector`, hence `¬ IsAffineGraphFun u`.
  have hbar_le : ∀ z ∈ barrierClosedSector, barrierSub z ≤ u z := by
    intro z hz
    let N : ℕ := ⌊‖z‖⌋₊
    have hz_cl : z ∈ closedBall (0 : E8) ((N : ℝ) + 1) := by
      simp only [mem_closedBall_zero_iff]; exact (Nat.lt_floor_add_one ‖z‖).le
    have hlim : Tendsto (fun n ↦ uSeq (diag n) z) atTop (𝓝 (u z)) :=
      (hunif N).1.tendsto_at hz_cl
    refine ge_of_tendsto hlim ?_
    refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
    have h1 : N + 1 ≤ diag n := le_trans hn (hdiag_mono.id_le n)
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ (diag n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact (hsec (diag n) z ⟨closedBall_subset_closedBall (by linarith) hz_cl, hz⟩).1
  exact ⟨u, hu_inf, hu_H0, not_isAffineGraphFun_of_barrierSub_le hbar_le⟩

end TauCeti

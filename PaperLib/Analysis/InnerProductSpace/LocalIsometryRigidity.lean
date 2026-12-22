module

public import PaperLib.Dynamics.FixedPoints.OstrowskiLinearRate
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local Polarization and $C^1$ Isometric Rigidity in Real Inner Product Spaces

Local polarization of distance-preserving maps on open balls in real inner product spaces and
the classical Liouville / Dacorogna–Marcellini–Paolini $C^1$ local isometric rigidity theorem
(following J. Liouville, *Note VI* in G. Monge, *Application de l'analyse à la géométrie*,
5th ed., Bachelier, 1850, and B. Dacorogna, *Direct Methods in the Calculus of Variations*,
2nd ed., Springer, 2008):

1. **Local polarization on open balls (`namespace InnerProductSpace`)**: a map `h : E → F`
   fixing `0` and preserving pairwise distances on `Metric.ball 0 r` (`r > 0`) preserves real
   inner products and linear combinations `a • x + b • y` remaining in `Metric.ball 0 r`.
2. **$C^1$ local isometric rigidity (`namespace InnerProductSpace`)**: on a connected open
   subset `U` of a complete real inner product space `E`, any `ContDiffOn ℝ 1` map `f : E → F`
   whose Fréchet derivative at every `x ∈ U` arises from a surjective linear isometry
   `E ≃ₗᵢ[ℝ] F` has constant derivative and agrees on `U` with a global `E ≃ᵃⁱ[ℝ] F`.
3. **Euclidean orthogonal-Jacobian specialization (`namespace InnerProductSpace`)**: when
   `EuclideanSpace.jacobianMatrix f x ∈ Matrix.orthogonalGroup ι ℝ` on a connected open
   `U ⊆ EuclideanSpace ℝ ι`, `f` agrees on `U` with `x ↦ R.toEuclideanLin x + c` for a single
   `R ∈ Matrix.orthogonalGroup ι ℝ` and `c : EuclideanSpace ℝ ι`.
4. **Sharpness counterexamples (`namespace InnerProductSpace`)**: `x ↦ |x|` on
   `(-∞, 0) ∪ (0, ∞)` shows sharpness of connectedness of `U`, and `t ↦ (cos t, sin t)` from
   `ℝ` into `EuclideanSpace ℝ (Fin 2)` shows sharpness of derivative surjectivity.

All declarations in this module are proved strictly under standard Lean axioms.

## Main declarations

- `InnerProductSpace.inner_eq_of_norm_sub_eq_on_ball`,
  `InnerProductSpace.linear_comb_on_ball_of_norm_sub_eq`: local polarization and linear
  combinations on open balls.
- `InnerProductSpace.exists_affineIsometryEquiv_eqOn_of_contDiffOn_fderiv_linearIsometryEquiv`:
  $C^1$ local isometric rigidity on connected open subsets of complete real inner product spaces.
- `InnerProductSpace.exists_orthogonal_affine_eqOn_of_contDiffOn_jacobianMatrix`:
  finite-dimensional Euclidean orthogonal-Jacobian specialization.
- `InnerProductSpace.exists_disconnected_contDiffOn_isometric_not_single_affine`,
  `InnerProductSpace.exists_circle_embedding_isometry_fderiv_not_affine`: sharpness of
  connectedness and of surjectivity of the isometric derivative.

## References

* Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb, *Deep Network Trainability via
  Persistent Subspace Orthogonality*, arXiv:2508.02882 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Local Polarization and Linear Combinations on Open Balls -/

/-- **Local polarization on an open ball**: if `h : E → F` between real inner product spaces maps
`0` to `0` and preserves pairwise norm differences on `Metric.ball 0 r` (`r > 0`), then `h`
preserves real inner products on `Metric.ball 0 r`. -/
theorem inner_eq_of_norm_sub_eq_on_ball {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F} {r : ℝ} (hr : 0 < r) (h0 : h 0 = 0)
    (hdist : ∀ x ∈ Metric.ball (0 : E) r, ∀ y ∈ Metric.ball (0 : E) r,
      ‖h x - h y‖ = ‖x - y‖)
    {x y : E} (hx : x ∈ Metric.ball (0 : E) r) (hy : y ∈ Metric.ball (0 : E) r) :
    ⟪h x, h y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) r := Metric.mem_ball_self hr
  have hx_norm : ‖h x‖ = ‖x‖ := by simpa [h0] using hdist x hx 0 h0_mem
  have hy_norm : ‖h y‖ = ‖y‖ := by simpa [h0] using hdist y hy 0 h0_mem
  have hsub_sq : ‖h x - h y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [hdist x hx y hy]
  rw [norm_sub_sq_real, norm_sub_sq_real, hx_norm, hy_norm] at hsub_sq
  linarith

/-- **Local linear-combination preservation on an open ball**: if `h : E → F` between real inner
product spaces maps `0` to `0` and preserves pairwise norm differences on `Metric.ball 0 r`
(`r > 0`), then `h (a • x + b • y) = a • h x + b • h y` whenever `x`, `y`, and `a • x + b • y` all
lie in `Metric.ball 0 r`. -/
theorem linear_comb_on_ball_of_norm_sub_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {h : E → F} {r : ℝ} (hr : 0 < r) (h0 : h 0 = 0)
    (hdist : ∀ x ∈ Metric.ball (0 : E) r, ∀ y ∈ Metric.ball (0 : E) r,
      ‖h x - h y‖ = ‖x - y‖)
    {a b : ℝ} {x y : E} (hx : x ∈ Metric.ball (0 : E) r)
    (hy : y ∈ Metric.ball (0 : E) r)
    (hxy : a • x + b • y ∈ Metric.ball (0 : E) r) :
    h (a • x + b • y) = a • h x + b • h y := by
  set w : E := a • x + b • y
  suffices ⟪h w - (a • h x + b • h y), h w - (a • h x + b • h y)⟫_ℝ = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp this)
  have hip {u v : E} (hu : u ∈ Metric.ball (0 : E) r) (hv : v ∈ Metric.ball (0 : E) r) :
      ⟪h u, h v⟫_ℝ = ⟪u, v⟫_ℝ :=
    inner_eq_of_norm_sub_eq_on_ball hr h0 hdist hu hv
  calc ⟪h w - (a • h x + b • h y), h w - (a • h x + b • h y)⟫_ℝ
      = ⟪w - (a • x + b • y), w - (a • x + b • y)⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right,
          hip hxy hxy, hip hxy hx, hip hxy hy,
          hip hx hxy, hip hx hx, hip hx hy,
          hip hy hxy, hip hy hx, hip hy hy]
    _ = 0 := by simp [w]

/-! ### 2. $C^1$ Local Isometric Rigidity in Real Inner Product Spaces -/

private lemma opNorm_toContinuousLinearMap_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗᵢ[ℝ] F) :
    ‖L.toContinuousLinearMap‖ ≤ 1 :=
  L.toContinuousLinearMap.opNorm_le_bound zero_le_one fun v ↦ by simp

private lemma opNorm_symm_toContinuousLinearMap_le_one {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) :
    ‖(L.toContinuousLinearEquiv.symm : F →L[ℝ] E)‖ ≤ 1 :=
  (L.toContinuousLinearEquiv.symm : F →L[ℝ] E).opNorm_le_bound zero_le_one fun v ↦ by
    change ‖L.symm v‖ ≤ 1 * ‖v‖
    simp

private lemma toContinuousLinearEquiv_coe_eq {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) :
    (L.toContinuousLinearEquiv : E →L[ℝ] F) = L.toLinearIsometry.toContinuousLinearMap := by
  ext v
  rfl

private lemma exists_ball_norm_sub_eq_of_contDiffOn_fderiv_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set E} {f : E → F} (hUo : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hiso : ∀ x ∈ U, ∃ L : E ≃ₗᵢ[ℝ] F,
      fderiv ℝ f x = L.toLinearIsometry.toContinuousLinearMap)
    {p : E} (hp : p ∈ U) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧
      ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, ‖f x - f y‖ = ‖x - y‖ := by
  have hdiffU : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (hUo.mem_nhds hz)).differentiableAt one_ne_zero
  have hnormU : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ 1 := fun z hz ↦ by
    obtain ⟨Lz, hLz⟩ := hiso z hz
    rw [hLz]
    exact opNorm_toContinuousLinearMap_le_one Lz.toLinearIsometry
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hUo p hp
  have hupper : ∀ x ∈ Metric.ball p r₁, ∀ y ∈ Metric.ball p r₁, ‖f x - f y‖ ≤ ‖x - y‖ :=
    fun x hx y hy ↦ by
      simpa using (convex_ball p r₁).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hdiffU z (hr₁_sub hz)) (fun z hz ↦ hnormU z (hr₁_sub hz)) hy hx
  obtain ⟨Lp, hLp⟩ := hiso p hp
  have hfp_cont : ContDiffAt ℝ 1 f p := hf.contDiffAt (hUo.mem_nhds hp)
  have hfp_deriv : HasFDerivAt f (Lp.toContinuousLinearEquiv : E →L[ℝ] F) p := by
    rw [toContinuousLinearEquiv_coe_eq]
    exact hLp ▸ (hdiffU p hp).hasFDerivAt
  have hfp_strict : HasStrictFDerivAt f (Lp.toContinuousLinearEquiv : E →L[ℝ] F) p :=
    hfp_cont.hasStrictFDerivAt hfp_deriv one_ne_zero
  let φ : OpenPartialHomeomorph E F := hfp_strict.toOpenPartialHomeomorph f
  have hp_src : p ∈ φ.source := hfp_strict.mem_toOpenPartialHomeomorph_source
  have hfp_tgt : f p ∈ φ.target := hfp_strict.image_mem_toOpenPartialHomeomorph_target
  have hnhds_fp : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (f p) :=
    Filter.inter_mem (φ.open_target.mem_nhds hfp_tgt)
      ((φ.continuousAt_symm hfp_tgt).preimage_mem_nhds
        (by rw [show f p = φ p from rfl, φ.left_inv hp_src]; exact hUo.mem_nhds hp))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds_fp
  have hsymm_deriv : ∀ w ∈ Metric.ball (f p) δ,
      DifferentiableAt ℝ φ.symm w ∧ ‖fderiv ℝ φ.symm w‖ ≤ 1 := fun w hw ↦ by
    have hw_tgt : w ∈ φ.target := (hδ_sub hw).1
    have hw_U : φ.symm w ∈ U := (hδ_sub hw).2
    obtain ⟨Lw, hLw⟩ := hiso (φ.symm w) hw_U
    have hfw : HasFDerivAt φ (Lw.toContinuousLinearEquiv : E →L[ℝ] F) (φ.symm w) := by
      change HasFDerivAt f (Lw.toContinuousLinearEquiv : E →L[ℝ] F) (φ.symm w)
      rw [toContinuousLinearEquiv_coe_eq]
      exact hLw ▸ (hdiffU (φ.symm w) hw_U).hasFDerivAt
    have hsymm_w : HasFDerivAt φ.symm (Lw.toContinuousLinearEquiv.symm : F →L[ℝ] E) w :=
      φ.hasFDerivAt_symm hw_tgt hfw
    exact ⟨hsymm_w.differentiableAt,
      hsymm_w.fderiv ▸ opNorm_symm_toContinuousLinearMap_le_one Lw⟩
  have hlower_symm : ∀ w₁ ∈ Metric.ball (f p) δ, ∀ w₂ ∈ Metric.ball (f p) δ,
      ‖φ.symm w₁ - φ.symm w₂‖ ≤ ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦ by
    simpa using (convex_ball (f p) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hsymm_deriv w hw).1) (fun w hw ↦ (hsymm_deriv w hw).2) hw₂ hw₁
  obtain ⟨r₂, hr₂_pos, hr₂_src⟩ := Metric.isOpen_iff.mp φ.open_source p hp_src
  let r : ℝ := min r₁ (min r₂ δ)
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hδ_pos)
  refine ⟨r, hr_pos,
    fun x hx ↦ hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hx),
    fun x hx y hy ↦ ?_⟩
  have hx_r₁ : x ∈ Metric.ball p r₁ := Metric.ball_subset_ball (min_le_left _ _) hx
  have hy_r₁ : y ∈ Metric.ball p r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
  have hp_r₁ : p ∈ Metric.ball p r₁ := Metric.mem_ball_self hr₁_pos
  have hx_src : x ∈ φ.source :=
    hr₂_src (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)
  have hy_src : y ∈ φ.source :=
    hr₂_src (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy)
  have hfx_δ : f x ∈ Metric.ball (f p) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hxp : ‖x - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact (hupper x hx_r₁ p hp_r₁).trans_lt
      (hxp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hfy_δ : f y ∈ Metric.ball (f p) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hyp : ‖y - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact (hupper y hy_r₁ p hp_r₁).trans_lt
      (hyp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  apply le_antisymm (hupper x hx_r₁ y hy_r₁)
  calc ‖x - y‖
      = ‖φ.symm (f x) - φ.symm (f y)‖ := by
        rw [show f x = φ x from rfl, show f y = φ y from rfl,
          φ.left_inv hx_src, φ.left_inv hy_src]
    _ ≤ ‖f x - f y‖ := hlower_symm (f x) hfx_δ (f y) hfy_δ

private lemma fderiv_eq_on_half_ball_of_norm_sub_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {p : E} {r : ℝ} (hr : 0 < r)
    (hdiff : ∀ z ∈ Metric.ball p r, DifferentiableAt ℝ f z)
    (hdist : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r, ‖f x - f y‖ = ‖x - y‖)
    {x : E} (hx : x ∈ Metric.ball p (r / 2)) :
    fderiv ℝ f x = fderiv ℝ f p := by
  let h : E → F := fun w ↦ f (p + w) - f p
  have h0 : h 0 = 0 := by simp [h]
  have hmem_add : ∀ w ∈ Metric.ball (0 : E) r, p + w ∈ Metric.ball p r := fun w hw ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hdist_h : ∀ w₁ ∈ Metric.ball (0 : E) r, ∀ w₂ ∈ Metric.ball (0 : E) r,
      ‖h w₁ - h w₂‖ = ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦ by
    have hsub_f : h w₁ - h w₂ = f (p + w₁) - f (p + w₂) := by dsimp [h]; abel
    have hsub_p : (p + w₁) - (p + w₂) = w₁ - w₂ := by abel
    rw [hsub_f, hdist (p + w₁) (hmem_add w₁ hw₁) (p + w₂) (hmem_add w₂ hw₂), hsub_p]
  have hev : f =ᶠ[𝓝 x] fun y ↦ f (y + (p - x)) + (f x - f p) := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
    have hu_lt : ‖x - p‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hz_lt : ‖y - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hu_ball : x - p ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hz_ball : y - x ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have huz_ball : (1 : ℝ) • (x - p) + (1 : ℝ) • (y - x) ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, one_smul, one_smul]
      exact (norm_add_le (x - p) (y - x)).trans_lt (by linarith)
    have hlin := linear_comb_on_ball_of_norm_sub_eq hr h0 hdist_h hu_ball hz_ball huz_ball
    simp only [one_smul, h] at hlin
    have hpux : p + (x - p) = x := by abel
    have hpuz : p + (x - p + (y - x)) = y := by abel
    have hpzx : p + (y - x) = y + (p - x) := by abel
    rw [hpux, hpuz, hpzx] at hlin
    calc f y = (f y - f p) + f p := by abel
      _ = ((f x - f p) + (f (y + (p - x)) - f p)) + f p := by rw [hlin]
      _ = f (y + (p - x)) + (f x - f p) := by abel
  have hfp : HasFDerivAt f (fderiv ℝ f p) (x + (p - x)) := by
    rw [show x + (p - x) = p by abel]
    exact (hdiff p (Metric.mem_ball_self hr)).hasFDerivAt
  have hshift : HasFDerivAt (fun y : E ↦ y + (p - x)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const (p - x)
  have hcomp : HasFDerivAt (fun y ↦ f (y + (p - x)) + (f x - f p)) (fderiv ℝ f p) x := by
    simpa using (hfp.comp x hshift).add_const (f x - f p)
  exact (hcomp.congr_of_eventuallyEq hev).fderiv

private lemma eqOn_of_locally_const_on_isOpen {X α : Type*} [MetricSpace X] {U : Set X}
    (hUo : IsOpen U) (hUp : IsPreconnected U) {g : X → α}
    (hloc : ∀ p ∈ U, ∃ ρ > 0, ∀ x ∈ Metric.ball p ρ, g x = g p)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) : g x = g y := by
  let S₁ : Set X := {z ∈ U | g z = g x}
  let S₂ : Set X := {z ∈ U | g z ≠ g x}
  have hS₁ : IsOpen S₁ := Metric.isOpen_iff.mpr fun z ⟨hzU, hgz⟩ ↦ by
    obtain ⟨ρ₁, hρ₁, hU₁⟩ := Metric.isOpen_iff.mp hUo z hzU
    obtain ⟨ρ₂, hρ₂, hloc_z⟩ := hloc z hzU
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun w hw ↦ ⟨hU₁ (Metric.ball_subset_ball
      (min_le_left _ _) hw), ?_⟩⟩
    rw [hloc_z w (Metric.ball_subset_ball (min_le_right _ _) hw), hgz]
  have hS₂ : IsOpen S₂ := Metric.isOpen_iff.mpr fun z ⟨hzU, hgz⟩ ↦ by
    obtain ⟨ρ₁, hρ₁, hU₁⟩ := Metric.isOpen_iff.mp hUo z hzU
    obtain ⟨ρ₂, hρ₂, hloc_z⟩ := hloc z hzU
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun w hw ↦ ⟨hU₁ (Metric.ball_subset_ball
      (min_le_left _ _) hw), ?_⟩⟩
    rw [hloc_z w (Metric.ball_subset_ball (min_le_right _ _) hw)]
    exact hgz
  by_contra hne
  have hcov : U ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    rcases eq_or_ne (g z) (g x) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  obtain ⟨z, _, hz₁, hz₂⟩ :=
    hUp S₁ S₂ hS₁ hS₂ hcov ⟨x, hx, hx, rfl⟩ ⟨y, hy, hy, fun h ↦ hne h.symm⟩
  exact hz₂.2 hz₁.2

/-- **Liouville / Dacorogna–Marcellini–Paolini $C^1$ local isometric rigidity theorem**: let `U`
be a connected open subset of a complete real inner product space `E`, and let `f : E → F` into
a real inner product space `F` be `ContDiffOn ℝ 1` on `U`. If at every `x ∈ U` the derivative
`fderiv ℝ f x` arises from a surjective linear isometry `E ≃ₗᵢ[ℝ] F`, then `f` agrees on `U`
with a global `A : E ≃ᵃⁱ[ℝ] F` whose linear part represents `fderiv ℝ f` throughout `U`. -/
theorem exists_affineIsometryEquiv_eqOn_of_contDiffOn_fderiv_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set E} {f : E → F} (hUo : IsOpen U) (hUc : IsConnected U)
    (hf : ContDiffOn ℝ 1 f U)
    (hiso : ∀ x ∈ U, ∃ L : E ≃ₗᵢ[ℝ] F,
      fderiv ℝ f x = L.toLinearIsometry.toContinuousLinearMap) :
    ∃ A : E ≃ᵃⁱ[ℝ] F, Set.EqOn f A U ∧
      ∀ x ∈ U, fderiv ℝ f x = A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap := by
  have hdiffU : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (hUo.mem_nhds hz)).differentiableAt one_ne_zero
  have hloc_const : ∀ p ∈ U, ∃ ρ > 0, ∀ x ∈ Metric.ball p ρ, fderiv ℝ f x = fderiv ℝ f p :=
    fun p hp ↦ by
      obtain ⟨r, hr_pos, hr_sub, hdist⟩ :=
        exists_ball_norm_sub_eq_of_contDiffOn_fderiv_linearIsometryEquiv hUo hf hiso hp
      exact ⟨r / 2, half_pos hr_pos, fun x hx ↦
        fderiv_eq_on_half_ball_of_norm_sub_eq hr_pos (fun z hz ↦ hdiffU z (hr_sub hz)) hdist hx⟩
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  obtain ⟨L₀, hL₀⟩ := hiso x₀ hx₀
  let T₀ : E →L[ℝ] F := L₀.toLinearIsometry.toContinuousLinearMap
  have hfderiv_const : ∀ x ∈ U, fderiv ℝ f x = T₀ := fun x hx ↦ by
    rw [eqOn_of_locally_const_on_isOpen hUo hUc.isPreconnected hloc_const hx hx₀, hL₀]
  have hf_diffOn : DifferentiableOn ℝ f U := fun x hx ↦ (hdiffU x hx).differentiableWithinAt
  obtain ⟨c, hc⟩ := hUo.exists_eq_add_of_fderiv_eq hUc.isPreconnected hf_diffOn
    T₀.differentiable.differentiableOn fun x hx ↦ by rw [hfderiv_const x hx, T₀.fderiv]
  let A : E ≃ᵃⁱ[ℝ] F := AffineIsometryEquiv.mk' (fun x ↦ L₀ x + c) L₀ 0 fun x ↦ by
    simp [vadd_eq_add]
  refine ⟨A, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [A, T₀] using hc hx
  · simpa [A, T₀] using hfderiv_const x hx

/-! ### 3. Finite-Dimensional Euclidean Orthogonal-Jacobian Specialization -/

/-- **Orthogonal-Jacobian $C^1$ rigidity on `EuclideanSpace ℝ ι`**: if `U ⊆ EuclideanSpace ℝ ι` is
open and connected, `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` is `ContDiffOn ℝ 1` on `U`, and
`EuclideanSpace.jacobianMatrix f x ∈ Matrix.orthogonalGroup ι ℝ` for all `x ∈ U`, then there exist
`R ∈ Matrix.orthogonalGroup ι ℝ` and `c : EuclideanSpace ℝ ι` with `f x = R.toEuclideanLin x + c`
for every `x ∈ U`. -/
theorem exists_orthogonal_affine_eqOn_of_contDiffOn_jacobianMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hUo : IsOpen U) (hUc : IsConnected U) (hf : ContDiffOn ℝ 1 f U)
    (horth : ∀ x ∈ U, EuclideanSpace.jacobianMatrix f x ∈ Matrix.orthogonalGroup ι ℝ) :
    ∃ R ∈ Matrix.orthogonalGroup ι ℝ, ∃ c : EuclideanSpace ℝ ι,
      ∀ x ∈ U, f x = R.toEuclideanLin x + c := by
  have hiso : ∀ x ∈ U, ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      fderiv ℝ f x = L.toLinearIsometry.toContinuousLinearMap := fun x hx ↦ by
    let Jx : Matrix.unitaryGroup ι ℝ := ⟨EuclideanSpace.jacobianMatrix f x, horth x hx⟩
    refine ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv Jx, ?_⟩
    ext v i
    change (fderiv ℝ f x v) i =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv Jx v) i
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      EuclideanSpace.toLp_jacobianMatrix_mulVec]
  obtain ⟨A, hEqOn, hfderiv⟩ :=
    exists_affineIsometryEquiv_eqOn_of_contDiffOn_fderiv_linearIsometryEquiv hUo hUc hf hiso
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  let R : Matrix ι ι ℝ := EuclideanSpace.jacobianMatrix f x₀
  refine ⟨R, horth x₀ hx₀, A 0, fun x hx ↦ ?_⟩
  have hlin : A.linearIsometryEquiv x = R.toEuclideanLin x := by
    change A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap x = R.toEuclideanLin x
    rw [← hfderiv x₀ hx₀, ← EuclideanSpace.toEuclideanLin_jacobianMatrix]
  calc f x = A x := hEqOn hx
    _ = A (x +ᵥ (0 : EuclideanSpace ℝ ι)) := by simp
    _ = A.linearIsometryEquiv x + A 0 := by simpa [vadd_eq_add] using A.map_vadd 0 x
    _ = R.toEuclideanLin x + A 0 := by rw [hlin]

/-! ### 4. Sharpness of Domain Connectedness and Derivative Surjectivity -/

private lemma norm_cos_sin_fin_two (a b : ℝ) :
    ‖a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      b • EuclideanSpace.single 1 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply, EuclideanSpace.single]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, he₀, he₁, horth]
  ring_nf
  rw [sq_abs, sq_abs]

/-- **Sharpness of connectedness**: on the disconnected open set
`U = (-∞, 0) ∪ (0, ∞) ⊆ ℝ`, the function `f x = |x|` is `ContDiffOn ℝ 1` and its Fréchet
derivative at every `x ∈ U` arises from a surjective linear isometry `ℝ ≃ₗᵢ[ℝ] ℝ`, yet no single
affine isometric equivalence `A : ℝ ≃ᵃⁱ[ℝ] ℝ` agrees with `f` on `U`. -/
theorem exists_disconnected_contDiffOn_isometric_not_single_affine :
    ∃ (U : Set ℝ) (f : ℝ → ℝ),
      IsOpen U ∧ U.Nonempty ∧ ¬ IsConnected U ∧ ContDiffOn ℝ 1 f U ∧
      (∀ x ∈ U, ∃ L : ℝ ≃ₗᵢ[ℝ] ℝ,
        fderiv ℝ f x = L.toLinearIsometry.toContinuousLinearMap) ∧
      ¬ ∃ A : ℝ ≃ᵃⁱ[ℝ] ℝ, Set.EqOn f A U := by
  let U : Set ℝ := Set.Iio 0 ∪ Set.Ioi 0
  have hUo : IsOpen U := isOpen_Iio.union isOpen_Ioi
  have hUn : U.Nonempty := ⟨1, Or.inr zero_lt_one⟩
  have hUnc : ¬ IsConnected U := fun hconn ↦ by
    obtain ⟨z, _, hz_lt, hz_gt⟩ := hconn.isPreconnected (Set.Iio 0) (Set.Ioi 0)
      isOpen_Iio isOpen_Ioi Set.Subset.rfl
      ⟨-1, Or.inl (by norm_num), by norm_num⟩ ⟨1, Or.inr (by norm_num), by norm_num⟩
    exact lt_asymm hz_lt hz_gt
  have hlocal : ∀ x ∈ U, ContDiffAt ℝ 1 (abs : ℝ → ℝ) x ∧
      ∃ L : ℝ ≃ₗᵢ[ℝ] ℝ, fderiv ℝ (abs : ℝ → ℝ) x =
        L.toLinearIsometry.toContinuousLinearMap := fun x hx ↦ by
    rcases hx with hx_neg | hx_pos
    · have hev : (abs : ℝ → ℝ) =ᶠ[𝓝 x] fun y : ℝ ↦ -y := by
        filter_upwards [isOpen_Iio.mem_nhds hx_neg] with y hy using abs_of_neg hy
      refine ⟨contDiff_neg.contDiffAt.congr_of_eventuallyEq hev, LinearIsometryEquiv.neg ℝ, ?_⟩
      have hd : HasFDerivAt (abs : ℝ → ℝ) (-ContinuousLinearMap.id ℝ ℝ) x :=
        ((hasFDerivAt_id x).neg).congr_of_eventuallyEq hev
      ext
      simp [hd.fderiv]
    · have hev : (abs : ℝ → ℝ) =ᶠ[𝓝 x] fun y : ℝ ↦ y := by
        filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y hy using abs_of_pos hy
      refine ⟨contDiff_id.contDiffAt.congr_of_eventuallyEq hev, LinearIsometryEquiv.refl ℝ ℝ, ?_⟩
      have hd : HasFDerivAt (abs : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).congr_of_eventuallyEq hev
      ext
      simp [hd.fderiv]
  refine ⟨U, abs, hUo, hUn, hUnc, fun x hx ↦ (hlocal x hx).1.contDiffWithinAt,
    fun x hx ↦ (hlocal x hx).2, ?_⟩
  rintro ⟨A, hA⟩
  have hm1 : (-1 : ℝ) ∈ U := Or.inl (by norm_num)
  have hp1 : (1 : ℝ) ∈ U := Or.inr (by norm_num)
  have heq : A (-1) = A 1 := by
    rw [← hA hm1, ← hA hp1]
    norm_num
  linarith [A.injective heq]

/-- **Sharpness of derivative surjectivity**: the smooth unit-circle parametrization
`g : ℝ → EuclideanSpace ℝ (Fin 2)` given by `t ↦ (cos t, sin t)` satisfies `ContDiff ℝ 1 g`,
`‖g t‖ = 1`, and has an isometric (non-surjective) Fréchet derivative
`L_t : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` at every `t ∈ ℝ` (`‖fderiv ℝ g t v‖ = ‖v‖`), yet `g`
does not agree on `ℝ` with any affine map `ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_circle_embedding_isometry_fderiv_not_affine :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 g ∧
      (∀ t : ℝ, ‖g t‖ = 1) ∧
      (∀ t : ℝ, ∃ L : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        fderiv ℝ g t = L.toContinuousLinearMap) ∧
      (∀ t v : ℝ, ‖fderiv ℝ g t v‖ = ‖v‖) ∧
      ¬ ∃ A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, g t = A t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
  have hg_smooth : ContDiff ℝ 1 g :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hg_norm : ∀ t : ℝ, ‖g t‖ = 1 := fun t ↦ by
    have hsq : ‖g t‖ ^ 2 = 1 := by
      dsimp [g, e₀, e₁]
      rw [norm_cos_sin_fin_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (g t)]
  have hg_iso : ∀ t : ℝ, ∃ L : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      fderiv ℝ g t = L.toContinuousLinearMap := fun t ↦ by
    let u : EuclideanSpace ℝ (Fin 2) := -Real.sin t • e₀ + Real.cos t • e₁
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        have h1 : u = (-Real.sin t) • e₀ + Real.cos t • e₁ := by simp [u]
        rw [h1, norm_cos_sin_fin_two]
        nlinarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg u]
    have hderiv : HasDerivAt g u t :=
      (((Real.hasDerivAt_cos t).smul_const e₀).add ((Real.hasDerivAt_sin t).smul_const e₁))
    let L : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toLinearMap := LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 2)) u
        norm_map' := fun v ↦ by simp [LinearMap.toSpanSingleton_apply, norm_smul, hu_norm] }
    refine ⟨L, ?_⟩
    ext i
    simp [hderiv.hasFDerivAt.fderiv, L, LinearMap.toSpanSingleton_apply]
  have hg_fderiv_norm : ∀ t v : ℝ, ‖fderiv ℝ g t v‖ = ‖v‖ := fun t v ↦ by
    obtain ⟨L, hL⟩ := hg_iso t
    rw [hL]
    exact L.norm_map v
  refine ⟨g, hg_smooth, hg_norm, hg_iso, hg_fderiv_norm, ?_⟩
  rintro ⟨A, hA⟩
  have hg0 : g 0 = e₀ := by simp [g]
  have hgpi : g Real.pi = -e₀ := by simp [g]
  have hmid : g (midpoint ℝ 0 Real.pi) = 0 := by
    rw [hA (midpoint ℝ 0 Real.pi), A.map_midpoint 0 Real.pi, ← hA 0, ← hA Real.pi, hg0, hgpi,
      midpoint_self_neg]
  have h1 : ‖g (midpoint ℝ 0 Real.pi)‖ = 1 := hg_norm (midpoint ℝ 0 Real.pi)
  rw [hmid, norm_zero] at h1
  norm_num at h1

end InnerProductSpace

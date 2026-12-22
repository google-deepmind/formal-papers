module

public import PaperLib.Geometry.Finsler.RandersSpray
public import PaperLib.Geometry.Finsler.ProjectiveFlatness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Riemann and Ricci Curvature of Closed-Drift Randers Metrics

Closed-form projective-change decomposition of the Finsler Riemann curvature endomorphism
(`riemannCurvature_randersMetric_of_closed`) and Ricci curvature
(`ricciCurvature_randersMetric_of_closed`) for a smooth Randers metric
`F = α + β` whose `1`-form `β(x, ξ) = ⟪b x, ξ⟫` is closed (`IsClosedOneFormOn b U`).

## Main declarations

- `riemannCurvature_randersMetric_of_closed`: Riemann curvature endomorphism of a closed-drift
  Randers metric.
- `ricciCurvature_randersMetric_of_closed`: Ricci curvature of a closed-drift Randers metric.

## References

* Ashok Kumar, Hemangi Madhusudan Shah, Bankteshwar Tiwari, *The Funk-Finsler Structure in the
  Constant Curvature Spaces*, arXiv:2502.16149 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

section Helpers

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev basisVec (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

private lemma eq_sum_basisVec (v : Euc n) : v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma basisVec_diag (i : Fin n) : basisVec i i = 1 := by
  simp [basisVec, EuclideanSpace.single]

private lemma inner_eq_dotProduct (u v : Euc n) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma matrix_symm_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

private lemma inner_mulVecCLM {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (u v : Euc n) :
    ⟪WithLp.toLp 2 (A *ᵥ u.ofLp), v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [inner_eq_dotProduct, WithLp.ofLp_toLp, dotProduct_mulVec, ← mulVec_transpose,
    matrix_symm_eq hA, dotProduct_comm]

private lemma fderiv_eval {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G →L[ℝ] H} {x : E} (hf : DifferentiableAt ℝ f x) (u : G) (v : E) :
    fderiv ℝ (fun z ↦ f z u) x v = fderiv ℝ f x v u :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

private lemma fderiv_clm_apply_val {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G →L[ℝ] H} {g : E → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun z ↦ f z (g z)) x v = f x (fderiv ℝ g x v) + fderiv ℝ f x v (g x) := by
  simpa [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
    DFunLike.congr_fun (hf.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv v

private lemma hasFDerivAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w)) ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma fderiv_mixed_pair {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : ContDiffAt ℝ 2 g (x, y)) (u v : E) :
    fderiv ℝ (fun y' ↦ fderiv ℝ g (x, y') (u, 0)) y v =
      fderiv ℝ (fun z ↦ fderiv ℝ g (z, y) (0, v)) x u := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let e₁ := ContinuousLinearMap.apply ℝ G (u, (0 : E))
  let e₂ := ContinuousLinearMap.apply ℝ G ((0 : E), v)
  have h1 :=
    DFunLike.congr_fun (hasFDerivAt_pair_right (e₁.differentiableAt.comp (x, y) hd)).fderiv v
  have h2 :=
    DFunLike.congr_fun (hasFDerivAt_pair_left (e₂.differentiableAt.comp (x, y) hd)).fderiv u
  rw [(e₁.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h1
  rw [(e₂.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h2
  exact h1.trans (((hg.isSymmSndFDerivAt (by simp)).eq (0, v) (u, 0)).trans h2.symm)

private lemma diffAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} (hU : IsOpen U) {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (fun z ↦ g z y) x :=
  ((hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ ⟨hz, hy⟩).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma diffAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set E} {g : E → E → G}
    (hg : ContDiffOn ℝ ∞ (fun p : E × E ↦ g p.1 p.2) (U ×ˢ ({(0 : E)}ᶜ : Set E)))
    {x y : E} (hx : x ∈ U) (hy : y ≠ 0) : DifferentiableAt ℝ (g x) y :=
  ((hg.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hw ↦ ⟨hx, hw⟩).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

private lemma contDiffOn_pair_deriv_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set (E × E)} (hS : IsOpen S) {g : E × E → G}
    (hg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ (fun w ↦ g (p.1, w)) p.2) S :=
  (((ContinuousLinearMap.compL ℝ E (E × E) G).flip (ContinuousLinearMap.inr ℝ E E)).contDiff
    |>.comp_contDiffOn (hg.fderiv_of_isOpen hS (m := ∞) (by simp))).congr fun p hp ↦
    (hasFDerivAt_pair_right ((hg.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).fderiv

private lemma covDerivOneForm_symm_of_closed
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hb_cl : IsClosedOneFormOn b U) {z : Euc n} (hz : z ∈ U) (u v : Euc n) :
    covDerivOneForm A b z u v = covDerivOneForm A b z v u := by
  simp only [covDerivOneForm_apply, hb_cl z hz u v, riemannianChristoffel_symm A z u v]

private lemma contDiffOn_covDerivOneForm_basis
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) (u v : Euc n) :
    ContDiffOn ℝ ∞ (fun z ↦ covDerivOneForm A b z u v) U := by
  have hDb : ContDiffOn ℝ ∞ (fderiv ℝ b) U := hb_cd.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hΓ : ContDiffOn ℝ ∞ (riemannianChristoffel A) U :=
    contDiffOn_riemannianChristoffel hU hA_cd hA_pd
  have h1 : ContDiffOn ℝ ∞ (fun z ↦ ⟪fderiv ℝ b z v, u⟫) U :=
    ((ContinuousLinearMap.apply ℝ (Euc n) v).contDiff.comp_contDiffOn hDb).inner ℝ
      contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun z ↦ ⟪b z, riemannianChristoffel A z u v⟫) U := by
    let evΓ : (Euc n →L[ℝ] Euc n →L[ℝ] Euc n) →L[ℝ] Euc n :=
      (ContinuousLinearMap.apply ℝ (Euc n) v).comp
        (ContinuousLinearMap.apply ℝ (Euc n →L[ℝ] Euc n) u)
    exact hb_cd.inner ℝ (evΓ.contDiff.comp_contDiffOn hΓ)
  exact (h1.sub h2).congr fun _ _ ↦ rfl

private lemma covDerivOneForm_expand (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (b : Euc n → Euc n) (z u v : Euc n) :
    covDerivOneForm A b z u v =
      ∑ i : Fin n, ∑ j : Fin n, u i * v j * covDerivOneForm A b z (basisVec i) (basisVec j) := by
  conv_lhs => rw [eq_sum_basisVec u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; arg 2; rw [eq_sum_basisVec v]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contDiffOn_covDerivOneForm_quad
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ covDerivOneForm A b p.1 p.2 p.2)
      (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) := by
  let S : Set (Euc n × Euc n) := U ×ˢ ({(0 : Euc n)}ᶜ : Set _)
  have heq : (fun p : Euc n × Euc n ↦ covDerivOneForm A b p.1 p.2 p.2) =
      fun p ↦ ∑ i : Fin n, ∑ j : Fin n,
        p.2 i * p.2 j * covDerivOneForm A b p.1 (basisVec i) (basisVec j) :=
    funext fun p ↦ covDerivOneForm_expand A b p.1 p.2 p.2
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  have hi : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ p.2 i) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
  have hj : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ p.2 j) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).contDiffOn
  have hbij : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦
      covDerivOneForm A b p.1 (basisVec i) (basisVec j)) S :=
    (contDiffOn_covDerivOneForm_basis hU hA_cd hb_cd hA_pd (basisVec i) (basisVec j)).comp
      contDiffOn_fst fun _ hp ↦ hp.1
  exact (hi.mul hj).mul hbij

private lemma fderiv_riemannianNorm_pos_eq
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    {z w : Euc n} (hz : z ∈ U) (hw : w ≠ 0) (v : Euc n) :
    fderiv ℝ (fun z' ↦ riemannianNorm (A z') w) z v =
      fderiv ℝ (riemannianNorm (A z)) w (riemannianChristoffel A z w v) := by
  have hAz := hA_pd z hz
  have hα_pos : 0 < riemannianNorm (A z) w := riemannianNorm_pos hAz hw
  let q : Euc n → ℝ := fun z' ↦ w.ofLp ⬝ᵥ (A z' *ᵥ w.ofLp)
  have hq_pos : 0 < q z := by
    simpa only [q, star_trivial] using hAz.dotProduct_mulVec_pos (hw <| WithLp.ofLp_injective 2 ·)
  have hA_entry : ∀ i j, DifferentiableAt ℝ (fun z' ↦ A z' i j) z := by
    let evA (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact fun i j ↦
      (((evA i j).contDiff.comp_contDiffOn hA_cd).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)
  have hq_diff : DifferentiableAt ℝ q z := by
    rw [show q = fun z' ↦ ∑ i : Fin n, ∑ j : Fin n, w i * w j * A z' i j from funext fun z' ↦ by
      simp only [q, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      (hA_entry i j).const_mul _
  have hsqrt := (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt z hq_diff.hasFDerivAt
  rw [show (fun x ↦ Real.sqrt x) ∘ q = fun z' ↦ riemannianNorm (A z') w from rfl] at hsqrt
  rw [hsqrt.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hmc := metricCompat_riemannianChristoffel hU hA_cd hA_pd hz w w v
  have hsym : (riemannianChristoffel A z w v).ofLp ⬝ᵥ (A z *ᵥ w.ofLp) =
      w.ofLp ⬝ᵥ (A z *ᵥ (riemannianChristoffel A z w v).ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, matrix_symm_eq hAz, dotProduct_comm]
  have hq_mc : fderiv ℝ q z v = 2 * (w.ofLp ⬝ᵥ (A z *ᵥ (riemannianChristoffel A z w v).ofLp)) := by
    change fderiv ℝ (fun z' ↦ w.ofLp ⬝ᵥ (A z' *ᵥ w.ofLp)) z v = _; rw [hmc, hsym]; ring
  have hfd_w := (hasFDerivAt_riemannianNorm hAz hw).fderiv
  rw [hfd_w]
  simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul, inner_mulVecCLM hAz]
  have hqr : Real.sqrt (q z) = riemannianNorm (A z) w := rfl
  rw [hq_mc, hqr]; field_simp [hα_pos.ne']

private lemma fderiv_randers_mixed_zero
    {A : Euc n → Matrix (Fin n) (Fin n) ℝ} {b : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U) (hb_cd : ContDiffOn ℝ ∞ b U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_cl : IsClosedOneFormOn b U) {x ξ : Euc n} (hx : x ∈ U) (hξ : ξ ≠ 0) (u : Euc n) :
    let F := randersMetric A b
    fderiv ℝ (fun z ↦ fderiv ℝ (F z) ξ u) x ξ -
        fderiv ℝ (fun w ↦ fderiv ℝ (F x) w u) ξ (riemannianChristoffel A x ξ ξ) -
        fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ u) =
      covDerivOneForm A b x ξ u := by
  intro F
  let α : Euc n → Euc n → ℝ := fun z w ↦ riemannianNorm (A z) w
  have hα := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  let S : Set (Euc n × Euc n) := U ×ˢ ({(0 : Euc n)}ᶜ : Set _)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hα_cd : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ α p.1 p.2) S := hα.1
  have hxξ : (x, ξ) ∈ S := ⟨hx, hξ⟩
  have hα2 : ContDiffAt ℝ 2 (fun p : Euc n × Euc n ↦ α p.1 p.2) (x, ξ) :=
    (hα_cd.contDiffAt (hS.mem_nhds hxξ)).of_le (by simp)
  have hα_x2 : ContDiffAt ℝ 2 (α x) ξ :=
    ((hα.2 x hx).contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).of_le (by simp)
  have hd_α_bil : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2)
      (z, ξ) (0, u)) x := by
    have hd := (hα2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hpair : DifferentiableAt ℝ (fun z : Euc n ↦ (z, ξ)) x :=
      differentiableAt_id.prodMk (differentiableAt_const ξ)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc n), u)).differentiableAt.comp (x, ξ)
      hd).comp x hpair
  have hbd : DifferentiableAt ℝ b x :=
    (hb_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hF_d_eq : ∀ {z w}, z ∈ U → w ≠ 0 → ∀ v,
      fderiv ℝ (F z) w v = fderiv ℝ (α z) w v + ⟪b z, v⟫ := fun {z w} hz hw v ↦ by
    have hα_fd : HasFDerivAt (fun v' ↦ α z v') (fderiv ℝ (α z) w) w :=
      (((hα.2 z hz).contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hw)).differentiableAt
        (by simp)).hasFDerivAt
    have hsum := hα_fd.add ((innerSL ℝ (b z)).hasFDerivAt (x := w))
    rw [show F z = (fun v' ↦ α z v') + innerSL ℝ (b z) from funext fun _ ↦ rfl, hsum.fderiv]
    simp
  have hα_part : fderiv ℝ (fun z ↦ fderiv ℝ (α z) ξ u) x ξ =
      fderiv ℝ (fun w ↦ fderiv ℝ (α x) w u) ξ (riemannianChristoffel A x ξ ξ) +
        fderiv ℝ (α x) ξ (riemannianChristoffel A x ξ u) := by
    have hlhs : (fun z ↦ fderiv ℝ (α z) ξ u) =ᶠ[𝓝 x]
        fun z ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (z, ξ) (0, u) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hdz := (hα_cd.contDiffAt (hS.mem_nhds (show (z, ξ) ∈ S from ⟨hz, hξ⟩))).differentiableAt
        (by simp)
      have hdz' : HasFDerivAt (α z)
          ((fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (z, ξ)).comp
            (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))) ξ :=
        hasFDerivAt_pair_right hdz
      exact DFunLike.congr_fun hdz'.fderiv u
    have hmix : fderiv ℝ (fun z ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (z, ξ) (0, u)) x ξ =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (x, w) (ξ, 0)) ξ u :=
      (fderiv_mixed_pair hα2 ξ u).symm
    have heq_w : (fun w ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (x, w) (ξ, 0)) =ᶠ[𝓝 ξ]
        fun w ↦ fderiv ℝ (α x) w (riemannianChristoffel A x w ξ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with w hw
      have hdw := (hα_cd.contDiffAt (hS.mem_nhds (show (x, w) ∈ S from ⟨hx, hw⟩))).differentiableAt
        (by simp)
      have hpair := DFunLike.congr_fun (hasFDerivAt_pair_left hdw).fderiv ξ
      change fderiv ℝ (fun z ↦ α z w) x ξ =
        fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (x, w) (ξ, 0) at hpair
      rw [← hpair]
      exact fderiv_riemannianNorm_pos_eq hU hA_cd hA_pd hx hw ξ
    have hDα_d : DifferentiableAt ℝ (fderiv ℝ (α x)) ξ :=
      (hα_x2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hΓ_d : DifferentiableAt ℝ (fun w ↦ riemannianChristoffel A x w ξ) ξ :=
      ((ContinuousLinearMap.apply ℝ (Euc n) ξ).comp (riemannianChristoffel A x)).differentiableAt
    have hΓ_f : fderiv ℝ (fun w ↦ riemannianChristoffel A x w ξ) ξ u =
        riemannianChristoffel A x u ξ := by
      have hc : (fun w ↦ riemannianChristoffel A x w ξ) =
          (ContinuousLinearMap.apply ℝ (Euc n) ξ).comp (riemannianChristoffel A x) := rfl
      rw [hc, ContinuousLinearMap.fderiv]; rfl
    have hsym2 : fderiv ℝ (fderiv ℝ (α x)) ξ u (riemannianChristoffel A x ξ ξ) =
        fderiv ℝ (fun w ↦ fderiv ℝ (α x) w u) ξ (riemannianChristoffel A x ξ ξ) :=
      ((hα_x2.isSymmSndFDerivAt (by simp)).eq u (riemannianChristoffel A x ξ ξ)).trans
        (fderiv_eval hDα_d u (riemannianChristoffel A x ξ ξ)).symm
    rw [hlhs.fderiv_eq, hmix, heq_w.fderiv_eq, fderiv_clm_apply_val hDα_d hΓ_d u, hΓ_f,
      riemannianChristoffel_symm A x u ξ, hsym2, add_comm]
  have ht1 : fderiv ℝ (fun z ↦ fderiv ℝ (F z) ξ u) x ξ =
      fderiv ℝ (fun z ↦ fderiv ℝ (α z) ξ u) x ξ + ⟪fderiv ℝ b x ξ, u⟫ := by
    have hev : (fun z ↦ fderiv ℝ (F z) ξ u) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ (α z) ξ u + ⟪u, b z⟫ := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [hF_d_eq hz hξ u, real_inner_comm]
    have hd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (α z) ξ u) x := by
      have hev1 : (fun z ↦ fderiv ℝ (α z) ξ u) =ᶠ[𝓝 x]
          fun z ↦ fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (z, ξ) (0, u) := by
        filter_upwards [hU.mem_nhds hx] with z hz
        have hdz :=
          (hα_cd.contDiffAt (hS.mem_nhds (show (z, ξ) ∈ S from ⟨hz, hξ⟩))).differentiableAt
            (by simp)
        have hdz' : HasFDerivAt (α z)
            ((fderiv ℝ (fun p : Euc n × Euc n ↦ α p.1 p.2) (z, ξ)).comp
              (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))) ξ :=
          hasFDerivAt_pair_right hdz
        exact DFunLike.congr_fun hdz'.fderiv u
      exact hev1.differentiableAt_iff.mpr hd_α_bil
    have hd2 : HasFDerivAt (fun z ↦ ⟪u, b z⟫) ((innerSL ℝ u).comp (fderiv ℝ b x)) x :=
      (innerSL ℝ u).hasFDerivAt.comp x hbd.hasFDerivAt
    have hsum : HasFDerivAt (fun z ↦ fderiv ℝ (α z) ξ u + ⟪u, b z⟫)
        (fderiv ℝ (fun z ↦ fderiv ℝ (α z) ξ u) x + (innerSL ℝ u).comp (fderiv ℝ b x)) x :=
      hd1.hasFDerivAt.add hd2
    rw [hev.fderiv_eq, hsum.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ,
      real_inner_comm u]
  have ht2 : fderiv ℝ (fun w ↦ fderiv ℝ (F x) w u) ξ (riemannianChristoffel A x ξ ξ) =
      fderiv ℝ (fun w ↦ fderiv ℝ (α x) w u) ξ (riemannianChristoffel A x ξ ξ) := by
    have hev : (fun w ↦ fderiv ℝ (F x) w u) =ᶠ[𝓝 ξ] fun w ↦ fderiv ℝ (α x) w u + ⟪b x, u⟫ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with w hw
      exact hF_d_eq hx hw u
    rw [hev.fderiv_eq, fderiv_add_const]
  rw [ht1, ht2, hF_d_eq hx hξ (riemannianChristoffel A x ξ u), hα_part, covDerivOneForm_apply,
    hb_cl x hx u ξ]
  ring

private lemma fderiv_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) :
    fderiv ℝ (fun z ↦ f z / g z) x =
      (g x)⁻¹ • fderiv ℝ f x - (f x / g x ^ 2) • fderiv ℝ g x := by
  have hinv : HasFDerivAt (fun z ↦ (g z)⁻¹) (-((g x) ^ 2)⁻¹ • fderiv ℝ g x) x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
  have hmul : HasFDerivAt (fun z ↦ f z * (g z)⁻¹)
      (f x • (-((g x) ^ 2)⁻¹ • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hinv
  rw [show (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    hmul.fderiv]
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun z ↦ f z / g z) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun z ↦ (g z)⁻¹) (-((g x) ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun z ↦ f z * (g z)⁻¹)
      (f x • (-((g x) ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x :=
    hf.mul hinv
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

end Helpers

/-! ## Riemann and Ricci Curvature of Closed-Drift Randers Metrics -/

section ClosedDriftCurvature

variable {n : ℕ}

/-- **Closed-Drift Randers Riemann Curvature Formula.**
For a smooth Randers metric `F = α + β` on open `U` with closed `1`-form `β`
(`hb_cl : IsClosedOneFormOn b U`), at every `x ∈ U`, `ξ ≠ 0`, and `u : ℝⁿ`:
`riemannCurvature F x ξ u = riemannCurvature α x ξ u +`
`(3 (φ / (2 F))² - ψ / (2 F)) (u - (D_ξ F(u) / F) ξ) + τ ξ`,
where `φ = b_{i|j} ξ^i ξ^j`, `ψ = b_{i|j|k} ξ^i ξ^j ξ^k`, and
`τ = F⁻¹ (b_{i|j|k} - b_{i|k|j}) ξ^i ξ^j u^k`. -/
theorem riemannCurvature_randersMetric_of_closed
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) (hb_cl : IsClosedOneFormOn b U)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    let F := randersMetric A b
    let α := fun z w ↦ riemannianNorm (A z) w
    let φ := covDerivOneForm A b x ξ ξ
    let ψ := randersCovDeriv2 A b x ξ ξ ξ
    let τ := (F x ξ)⁻¹ * (randersCovDeriv2 A b x ξ ξ u - randersCovDeriv2 A b x ξ u ξ)
    riemannCurvature F x ξ u =
      riemannCurvature α x ξ u +
        (3 * (φ / (2 * F x ξ)) ^ 2 - ψ / (2 * F x ξ)) •
          (u - (fderiv ℝ (F x) ξ u / F x ξ) • ξ) +
        τ • ξ := by
  intro F α φ ψ τ
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hα := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  have hS : IsOpen (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) := hU.prod isOpen_compl_singleton
  let φfn : Euc n → Euc n → ℝ := fun z w ↦ covDerivOneForm A b z w w
  let P : Euc n → Euc n → ℝ := fun z w ↦ φfn z w / (2 * F z w)
  have hF_pos_on : ∀ z ∈ U, ∀ w ≠ 0, 0 < F z w := fun z hz w hw ↦ (hF.2 z hz).pos_of_ne_zero hw
  have hF_pos := hF_pos_on x hx ξ hξ
  have hφ_cd : ContDiffOn ℝ ∞ (Function.uncurry φfn) (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) :=
    contDiffOn_covDerivOneForm_quad hU hA_cd hb_cd hA_pd
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry P) (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) :=
    hφ_cd.div (contDiffOn_const.mul hF.1) fun p hp ↦
      mul_ne_zero two_ne_zero (hF_pos_on p.1 hp.1 p.2 hp.2).ne'
  have hP_hom : ∀ z ∈ U, LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : Euc n)}ᶜ : Set _) (P z) := by
    intro z hz w hw t ht
    have hFt : F z (t • w) = t * F z w := (hF.2 z hz).smul_pos ht w
    dsimp only [P, φfn]
    simp only [map_smul, smul_apply, smul_eq_mul, hFt, Real.rpow_one]
    field_simp [ht.ne', (hF_pos_on z hz w hw).ne']
  have hS_zero : ∀ z ∈ U, ∀ u₁ u₂ : Euc n, randersS A b z u₁ u₂ = 0 :=
    (isClosedOneFormOn_iff_randersS_eq_zero A).mp hb_cl
  have hG : ∀ z ∈ U, ∀ w ≠ 0, sprayCoeff F z w = sprayCoeff α z w + P z w • w := by
    intro z hz w hw
    have hsp := sprayCoeff_randersMetric hU hA_cd hb_cd hA_pd hb_lt hz hw
    dsimp only at hsp
    have hss : randersSSharp A b z w = 0 := by
      ext i; simp [randersSSharp_apply, hS_zero z hz]
    have hsv : randersSVec A b z = 0 := by
      ext i; simp [randersSVec_apply, hS_zero z hz]
    have he : randersE A b z w w = φfn z w := by
      rw [randersE_apply, hsv, inner_zero_left, mul_zero, add_zero, add_zero, randersR_apply]
      dsimp only [φfn]; ring
    rw [hsp, he, hsv, inner_zero_left, sub_zero, hss, smul_zero, add_zero]
  have hrc := riemannCurvature_of_spray_add_smul hU hα hF hP_cd hP_hom hG hx hξ u
  have hN0_eq : ∀ v : Euc n, nonlinearConn α x ξ v = riemannianChristoffel A x ξ v := fun v ↦ by
    rw [nonlinearConn_riemannianMetric hU hA_cd hA_pd hx hξ]
  have hφ_y : ∀ z ∈ U, ∀ w : Euc n, fderiv ℝ (φfn z) w = (2 : ℝ) • covDerivOneForm A b z w := by
    intro z hz w
    have hfd := ((covDerivOneForm A b z).hasFDerivAt (x := w)).clm_apply (hasFDerivAt_id w)
    rw [show φfn z = fun v ↦ covDerivOneForm A b z v (id v) from rfl, hfd.fderiv]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, id_eq,
      covDerivOneForm_symm_of_closed hb_cl hz v w]
    ring
  have hF_x_d : ∀ {w}, w ≠ 0 → DifferentiableAt ℝ (fun z ↦ F z w) x := fun hw ↦
    diffAt_pair_left hU (g := F) hF.1 hx hw
  have hF_y_d : ∀ {z}, z ∈ U → ∀ {w}, w ≠ 0 → DifferentiableAt ℝ (F z) w := fun hz _ hw ↦
    diffAt_pair_right (g := F) hF.1 hz hw
  have hφ_x_d : ∀ v₁ v₂ : Euc n, DifferentiableAt ℝ (fun z ↦ covDerivOneForm A b z v₁ v₂) x :=
    fun v₁ v₂ ↦
      ((contDiffOn_covDerivOneForm_basis hU hA_cd hb_cd hA_pd v₁ v₂).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
  have hF_horiz : ∀ v : Euc n, fderiv ℝ (fun z ↦ F z ξ) x v =
      fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ v) + covDerivOneForm A b x ξ v := fun v ↦ by
    have h1 : fderiv ℝ (fun z ↦ F z ξ) x v =
        fderiv ℝ (fun z ↦ α z ξ) x v + ⟪fderiv ℝ b x v, ξ⟫ := by
      have hα_d := diffAt_pair_left hU (g := α) hα.1 hx hξ
      have hbd := (hb_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have heq : (fun z ↦ F z ξ) = (fun z ↦ α z ξ) + (innerSL ℝ ξ) ∘ b := funext fun z ↦ by
        simp [F, α, randersMetric_apply, randersNorm_apply, real_inner_comm]
      rw [heq, (hα_d.hasFDerivAt.add ((innerSL ℝ ξ).hasFDerivAt.comp x hbd.hasFDerivAt)).fderiv]
      simp [real_inner_comm ξ]
    have h2 : fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ v) =
        fderiv ℝ (α x) ξ (riemannianChristoffel A x ξ v) +
          ⟪b x, riemannianChristoffel A x ξ v⟫ := by
      have hα_d := diffAt_pair_right (g := α) hα.1 hx hξ
      have heq : F x = α x + innerSL ℝ (b x) := funext fun _ ↦ rfl
      rw [heq, (hα_d.hasFDerivAt.add (innerSL ℝ (b x)).hasFDerivAt).fderiv]
      simp
    rw [h1, h2, fderiv_riemannianNorm_pos_eq hU hA_cd hA_pd hx hξ v, covDerivOneForm_apply]; ring
  have hP_x : ∀ v : Euc n, fderiv ℝ (fun z ↦ P z ξ) x v =
      (2 * F x ξ)⁻¹ * fderiv ℝ (fun z ↦ φfn z ξ) x v -
        φ / (2 * F x ξ ^ 2) * fderiv ℝ (fun z ↦ F z ξ) x v := fun v ↦ by
    have hfd := fderiv_div_real (hφ_x_d ξ ξ : DifferentiableAt ℝ (fun z ↦ φfn z ξ) x)
      ((hF_x_d hξ).const_mul 2) (mul_ne_zero two_ne_zero hF_pos.ne')
    have hfdP := DFunLike.congr_fun hfd v
    change fderiv ℝ (fun z ↦ P z ξ) x v = _ at hfdP
    rw [hfdP, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_const_mul (hF_x_d hξ), smul_apply, smul_eq_mul]
    dsimp only [φ, φfn]
    field_simp [hF_pos.ne']
  have hP_y_raw : ∀ z ∈ U, ∀ w ≠ 0, ∀ v : Euc n, fderiv ℝ (P z) w v =
      (2 * F z w)⁻¹ * fderiv ℝ (φfn z) w v -
        φfn z w / (2 * F z w ^ 2) * fderiv ℝ (F z) w v := by
    intro z hz w hw v
    have hFz_pos := hF_pos_on z hz w hw
    have hφ_d : DifferentiableAt ℝ (φfn z) w :=
      ((hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ ⟨hz, hv⟩).contDiffAt
        (isOpen_compl_singleton.mem_nhds hw)).differentiableAt (by simp)
    have hfd := fderiv_div_real hφ_d ((hF_y_d hz hw).const_mul 2)
      (mul_ne_zero two_ne_zero hFz_pos.ne')
    have hfdP := DFunLike.congr_fun hfd v
    change fderiv ℝ (P z) w v = _ at hfdP
    rw [hfdP, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_const_mul (hF_y_d hz hw), smul_apply, smul_eq_mul]
    field_simp [hFz_pos.ne']
  have hP_horiz_self : fderiv ℝ (fun z ↦ P z ξ) x ξ -
      fderiv ℝ (P x) ξ (riemannianChristoffel A x ξ ξ) =
      ψ / (2 * F x ξ) - 2 * (φ / (2 * F x ξ)) ^ 2 := by
    have hPy := hP_y_raw x hx ξ hξ (riemannianChristoffel A x ξ ξ)
    have hφ_diff : fderiv ℝ (fun z ↦ φfn z ξ) x ξ -
        fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ) = ψ := by
      rw [hφ_y x hx ξ, smul_apply, smul_eq_mul]
      dsimp only [φfn, ψ]
      rw [randersCovDeriv2_apply, covDerivOneForm_symm_of_closed hb_cl hx
        (riemannianChristoffel A x ξ ξ) ξ]
      ring
    rw [hP_x ξ, hPy]
    have hmul_sub : (2 * F x ξ)⁻¹ * fderiv ℝ (fun z ↦ φfn z ξ) x ξ -
        φ / (2 * F x ξ ^ 2) * fderiv ℝ (fun z ↦ F z ξ) x ξ -
        ((2 * F x ξ)⁻¹ * fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ) -
          φfn x ξ / (2 * F x ξ ^ 2) * fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ ξ)) =
        (2 * F x ξ)⁻¹ * (fderiv ℝ (fun z ↦ φfn z ξ) x ξ -
          fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ)) -
          φ / (2 * F x ξ ^ 2) * (fderiv ℝ (fun z ↦ F z ξ) x ξ -
            fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ ξ)) := by
      dsimp only [φ, φfn]; ring
    rw [hmul_sub, hφ_diff, hF_horiz ξ, add_sub_cancel_left]
    change (2 * F x ξ)⁻¹ * ψ - φ / (2 * F x ξ ^ 2) * φ = _
    field_simp [hF_pos.ne']
  have hP_y_eq : ∀ z ∈ U, ∀ w ≠ 0, ∀ v : Euc n, fderiv ℝ (P z) w v =
      covDerivOneForm A b z w v / F z w - φfn z w * fderiv ℝ (F z) w v / (2 * F z w ^ 2) := by
    intro z hz w hw v
    rw [hP_y_raw z hz w hw v, hφ_y z hz w, smul_apply, smul_eq_mul]
    field_simp [(hF_pos_on z hz w hw).ne']
  let dFu : Euc n → Euc n → ℝ := fun z w ↦ fderiv ℝ (F z) w u
  have hdFu_cd : ContDiffOn ℝ ∞ (Function.uncurry dFu) (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) := by
    have h := contDiffOn_pair_deriv_right hS hF.1
    exact ((ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp_contDiffOn h).congr fun p _ ↦ rfl
  have hc_cd : ContDiffOn ℝ ∞ (fun p : Euc n × Euc n ↦ covDerivOneForm A b p.1 p.2 u)
      (U ×ˢ ({(0 : Euc n)}ᶜ : Set _)) := by
    rw [show (fun p : Euc n × Euc n ↦ covDerivOneForm A b p.1 p.2 u) =
        fun p ↦ ∑ i : Fin n, p.2 i * covDerivOneForm A b p.1 (basisVec i) u from funext fun p ↦ by
      conv_lhs => arg 1; arg 2; rw [eq_sum_basisVec p.2]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]]
    exact ContDiffOn.sum fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn).mul
        ((contDiffOn_covDerivOneForm_basis hU hA_cd hb_cd hA_pd (basisVec i) u).comp
          contDiffOn_fst fun _ hp ↦ hp.1)
  have hdFu_x_d : DifferentiableAt ℝ (fun z ↦ dFu z ξ) x := diffAt_pair_left hU hdFu_cd hx hξ
  have hdFu_y_d : DifferentiableAt ℝ (dFu x) ξ := diffAt_pair_right hdFu_cd hx hξ
  have hP_yu_x : fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ =
      (F x ξ * fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ u) x ξ -
        covDerivOneForm A b x ξ u * fderiv ℝ (fun z ↦ F z ξ) x ξ) / (F x ξ ^ 2) -
      ((fderiv ℝ (fun z ↦ φfn z ξ) x ξ * dFu x ξ +
          φ * fderiv ℝ (fun z ↦ dFu z ξ) x ξ) * (2 * F x ξ ^ 2) -
        φ * dFu x ξ * (4 * F x ξ * fderiv ℝ (fun z ↦ F z ξ) x ξ)) / (4 * F x ξ ^ 4) := by
    have hev : (fun z ↦ fderiv ℝ (P z) ξ u) =ᶠ[𝓝 x]
        fun z ↦ covDerivOneForm A b z ξ u / F z ξ - φfn z ξ * dFu z ξ / (2 * F z ξ ^ 2) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact hP_y_eq z hz ξ hξ u
    have hf₁_d : DifferentiableAt ℝ (fun z ↦ covDerivOneForm A b z ξ u) x := hφ_x_d ξ u
    have hg₁_d : DifferentiableAt ℝ (fun z ↦ F z ξ) x := hF_x_d hξ
    have hφx_d : DifferentiableAt ℝ (fun z ↦ φfn z ξ) x := hφ_x_d ξ ξ
    have hf₂_d : DifferentiableAt ℝ (fun z ↦ φfn z ξ * dFu z ξ) x := hφx_d.mul hdFu_x_d
    have hg₂_d : DifferentiableAt ℝ (fun z ↦ 2 * F z ξ ^ 2) x := (hg₁_d.pow 2).const_mul 2
    have h1 := hasFDerivAt_div_real hf₁_d.hasFDerivAt hg₁_d.hasFDerivAt hF_pos.ne'
    have h2 := hasFDerivAt_div_real hf₂_d.hasFDerivAt hg₂_d.hasFDerivAt
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hF_pos.ne'))
    have hsub' : HasFDerivAt
        (fun z ↦ covDerivOneForm A b z ξ u / F z ξ - φfn z ξ * dFu z ξ / (2 * F z ξ ^ 2))
        ((F x ξ)⁻¹ • fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ u) x -
          (covDerivOneForm A b x ξ u / F x ξ ^ 2) • fderiv ℝ (fun z ↦ F z ξ) x -
          ((2 * F x ξ ^ 2)⁻¹ • fderiv ℝ (fun z ↦ φfn z ξ * dFu z ξ) x -
            (φfn x ξ * dFu x ξ / (2 * F x ξ ^ 2) ^ 2) • fderiv ℝ (fun z ↦ 2 * F z ξ ^ 2) x)) x :=
      h1.sub h2
    have hmul_φd : HasFDerivAt (fun z ↦ φfn z ξ * dFu z ξ)
        (φfn x ξ • fderiv ℝ (fun z ↦ dFu z ξ) x +
          dFu x ξ • fderiv ℝ (fun z ↦ φfn z ξ) x) x :=
      hφx_d.hasFDerivAt.mul hdFu_x_d.hasFDerivAt
    have hmul_F2 : HasFDerivAt (fun z ↦ 2 * F z ξ ^ 2)
        ((2 : ℝ) • (((2 : ℕ) • F x ξ ^ (2 - 1)) • fderiv ℝ (fun z ↦ F z ξ) x)) x :=
      (hg₁_d.hasFDerivAt.pow 2).const_mul 2
    rw [hev.fderiv_eq, DFunLike.congr_fun hsub'.fderiv ξ, sub_apply, sub_apply, sub_apply,
      smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hmul_φd.fderiv, hmul_F2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show F x ξ ^ (2 - 1) = F x ξ from pow_one _]
    dsimp only [φ, φfn]
    field_simp [hF_pos.ne']; ring
  have hP_yu_y : fderiv ℝ (fun w ↦ fderiv ℝ (P x) w u) ξ (riemannianChristoffel A x ξ ξ) =
      (F x ξ * covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) u -
        covDerivOneForm A b x ξ u * fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ ξ)) /
        (F x ξ ^ 2) -
      ((fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ) * dFu x ξ +
          φ * fderiv ℝ (dFu x) ξ (riemannianChristoffel A x ξ ξ)) * (2 * F x ξ ^ 2) -
        φ * dFu x ξ * (4 * F x ξ * fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ ξ))) /
        (4 * F x ξ ^ 4) := by
    have hev : (fun w ↦ fderiv ℝ (P x) w u) =ᶠ[𝓝 ξ]
        fun w ↦ covDerivOneForm A b x w u / F x w - φfn x w * dFu x w / (2 * F x w ^ 2) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with w hw
      exact hP_y_eq x hx w hw u
    have hcx_d : HasFDerivAt (fun w ↦ covDerivOneForm A b x w u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (covDerivOneForm A b x)) ξ :=
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (covDerivOneForm A b x)).hasFDerivAt
    have hφ_d : DifferentiableAt ℝ (φfn x) ξ :=
      ((hφ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ ⟨hx, hv⟩).contDiffAt
        (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
    have hg₁_d : DifferentiableAt ℝ (F x) ξ := hF_y_d hx hξ
    have hf₂_d : DifferentiableAt ℝ (fun w ↦ φfn x w * dFu x w) ξ := hφ_d.mul hdFu_y_d
    have hg₂_d : DifferentiableAt ℝ (fun w ↦ 2 * F x w ^ 2) ξ := (hg₁_d.pow 2).const_mul 2
    have h1 := hasFDerivAt_div_real hcx_d hg₁_d.hasFDerivAt hF_pos.ne'
    have h2 := hasFDerivAt_div_real hf₂_d.hasFDerivAt hg₂_d.hasFDerivAt
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hF_pos.ne'))
    have hsub' : HasFDerivAt
        (fun w ↦ covDerivOneForm A b x w u / F x w - φfn x w * dFu x w / (2 * F x w ^ 2))
        ((F x ξ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℝ u).comp (covDerivOneForm A b x)) -
          (covDerivOneForm A b x ξ u / F x ξ ^ 2) • fderiv ℝ (F x) ξ -
          ((2 * F x ξ ^ 2)⁻¹ • fderiv ℝ (fun w ↦ φfn x w * dFu x w) ξ -
            (φfn x ξ * dFu x ξ / (2 * F x ξ ^ 2) ^ 2) • fderiv ℝ (fun w ↦ 2 * F x w ^ 2) ξ))
        ξ :=
      h1.sub h2
    let Γ₀ := riemannianChristoffel A x ξ ξ
    have hmul_φd : HasFDerivAt (fun w ↦ φfn x w * dFu x w)
        (φfn x ξ • fderiv ℝ (dFu x) ξ + dFu x ξ • fderiv ℝ (φfn x) ξ) ξ :=
      hφ_d.hasFDerivAt.mul hdFu_y_d.hasFDerivAt
    have hmul_F2 : HasFDerivAt (fun w ↦ 2 * F x w ^ 2)
        ((2 : ℝ) • (((2 : ℕ) • F x ξ ^ (2 - 1)) • fderiv ℝ (F x) ξ)) ξ :=
      (hg₁_d.hasFDerivAt.pow 2).const_mul 2
    rw [hev.fderiv_eq, DFunLike.congr_fun hsub'.fderiv Γ₀, sub_apply, sub_apply, sub_apply,
      smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hmul_φd.fderiv, hmul_F2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [show F x ξ ^ (2 - 1) = F x ξ from pow_one _]
    dsimp only [φ, φfn, Γ₀]
    field_simp [hF_pos.ne']; ring
  have hP_x_u : fderiv ℝ (fun z ↦ P z ξ) x u -
      fderiv ℝ (P x) ξ (riemannianChristoffel A x ξ u) =
      randersCovDeriv2 A b x ξ ξ u / (2 * F x ξ) -
        φ * covDerivOneForm A b x ξ u / (2 * F x ξ ^ 2) := by
    have hPy := hP_y_raw x hx ξ hξ (riemannianChristoffel A x ξ u)
    have hφ_diff : fderiv ℝ (fun z ↦ φfn z ξ) x u -
        fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ u) = randersCovDeriv2 A b x ξ ξ u := by
      rw [hφ_y x hx ξ, smul_apply, smul_eq_mul]
      dsimp only [φfn]
      rw [randersCovDeriv2_apply,
        covDerivOneForm_symm_of_closed hb_cl hx (riemannianChristoffel A x ξ u) ξ]
      ring
    rw [hP_x u, hPy]
    have hsub : (2 * F x ξ)⁻¹ * fderiv ℝ (fun z ↦ φfn z ξ) x u -
        φ / (2 * F x ξ ^ 2) * fderiv ℝ (fun z ↦ F z ξ) x u -
        ((2 * F x ξ)⁻¹ * fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ u) -
          φfn x ξ / (2 * F x ξ ^ 2) * fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ u)) =
        (2 * F x ξ)⁻¹ * (fderiv ℝ (fun z ↦ φfn z ξ) x u -
          fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ u)) -
          φ / (2 * F x ξ ^ 2) * (fderiv ℝ (fun z ↦ F z ξ) x u -
            fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ u)) := by
      dsimp only [φ, φfn]; ring
    rw [hsub, hφ_diff, hF_horiz u, add_sub_cancel_left]
    field_simp [hF_pos.ne']
  have hdFu_mix := fderiv_randers_mixed_zero hU hA_cd hb_cd hA_pd hb_cl hx hξ u
  have hP_coeff : P x ξ ^ 2 - (fderiv ℝ (fun z ↦ P z ξ) x ξ -
      fderiv ℝ (P x) ξ (nonlinearConn α x ξ ξ)) =
      3 * (φ / (2 * F x ξ)) ^ 2 - ψ / (2 * F x ξ) := by
    rw [hN0_eq, hP_horiz_self]; dsimp only [P, φfn, φ]; ring
  have hξ_coeff : 2 * (fderiv ℝ (fun z ↦ P z ξ) x u - fderiv ℝ (P x) ξ (nonlinearConn α x ξ u)) -
      (fderiv ℝ (fun z ↦ fderiv ℝ (P z) ξ u) x ξ -
        fderiv ℝ (fun w ↦ fderiv ℝ (P x) w u) ξ (nonlinearConn α x ξ ξ) -
        fderiv ℝ (P x) ξ (nonlinearConn α x ξ u)) - P x ξ * fderiv ℝ (P x) ξ u =
      -((3 * (φ / (2 * F x ξ)) ^ 2 - ψ / (2 * F x ξ)) * (fderiv ℝ (F x) ξ u / F x ξ)) + τ := by
    rw [hN0_eq, hN0_eq, hP_x_u, hP_yu_x, hP_yu_y, hP_y_eq x hx ξ hξ (riemannianChristoffel A x ξ u),
      hP_y_eq x hx ξ hξ u]
    have hF_0 := hF_horiz ξ
    have hdFu_rel : fderiv ℝ (fun z ↦ dFu z ξ) x ξ -
        fderiv ℝ (dFu x) ξ (riemannianChristoffel A x ξ ξ) =
        fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ u) + covDerivOneForm A b x ξ u := by
      dsimp only [dFu]; linarith [hdFu_mix]
    have hφ_x_rel : fderiv ℝ (fun z ↦ φfn z ξ) x ξ -
        fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ) = ψ := by
      rw [hφ_y x hx ξ, smul_apply, smul_eq_mul]
      dsimp only [φfn, ψ]
      rw [randersCovDeriv2_apply, covDerivOneForm_symm_of_closed hb_cl hx
        (riemannianChristoffel A x ξ ξ) ξ]
      ring
    have hc_rel : fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ u) x ξ -
        covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) u -
        covDerivOneForm A b x ξ (riemannianChristoffel A x ξ u) =
        randersCovDeriv2 A b x ξ u ξ := by
      rw [randersCovDeriv2_apply, riemannianChristoffel_symm A x u ξ]
    have hP_def : P x ξ = φ / (2 * F x ξ) := rfl
    have hFu_def : fderiv ℝ (F x) ξ u = dFu x ξ := rfl
    rw [hP_def, hFu_def]
    have hdFu_sub : fderiv ℝ (fun z ↦ dFu z ξ) x ξ =
        fderiv ℝ (dFu x) ξ (riemannianChristoffel A x ξ ξ) +
          fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ u) + covDerivOneForm A b x ξ u := by
      linarith [hdFu_rel]
    have hφ_sub : fderiv ℝ (fun z ↦ φfn z ξ) x ξ =
        fderiv ℝ (φfn x) ξ (riemannianChristoffel A x ξ ξ) + ψ := by
      linarith [hφ_x_rel]
    have hc_sub : fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ u) x ξ =
        randersCovDeriv2 A b x ξ u ξ +
          covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) u +
          covDerivOneForm A b x ξ (riemannianChristoffel A x ξ u) := by
      linarith [hc_rel]
    have hF_sub : fderiv ℝ (fun z ↦ F z ξ) x ξ =
        fderiv ℝ (F x) ξ (riemannianChristoffel A x ξ ξ) + φ := by
      simpa [φ] using hF_0
    rw [hdFu_sub, hφ_sub, hc_sub, hF_sub]
    dsimp only [τ, φfn]
    simp only [inv_eq_one_div]
    field_simp [hF_pos.ne']
    ring
  have hrc' := eq_add_of_sub_eq' hrc
  rw [hrc', hP_coeff, hξ_coeff]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Closed-Drift Randers Ricci Curvature Formula.**
For a smooth Randers metric `F = α + β` on open `U` with closed `1`-form `β`
(`hb_cl : IsClosedOneFormOn b U`), at every `x ∈ U` and `ξ ≠ 0`:
`ricciCurvature F x ξ = ricciCurvature α x ξ + (n - 1) * (3 (φ / (2 F))² - ψ / (2 F))`. -/
theorem ricciCurvature_randersMetric_of_closed
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hb_cd : ContDiffOn ℝ ∞ b U) (hA_pd : ∀ x ∈ U, (A x).PosDef)
    (hb_lt : ∀ x ∈ U, covectorNormSq (A x) (b x) < 1) (hb_cl : IsClosedOneFormOn b U)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hξ : ξ ≠ 0) :
    let F := randersMetric A b
    let α := fun z w ↦ riemannianNorm (A z) w
    let φ := covDerivOneForm A b x ξ ξ
    let ψ := randersCovDeriv2 A b x ξ ξ ξ
    ricciCurvature F x ξ =
      ricciCurvature α x ξ + ((n : ℝ) - 1) * (3 * (φ / (2 * F x ξ)) ^ 2 - ψ / (2 * F x ξ)) := by
  intro F α φ ψ
  have hF := isSmoothFinslerMetricOn_randersMetric hA_cd hb_cd hA_pd hb_lt
  have hFx := hF.2 x hx
  have hF_pos := hFx.pos_of_ne_zero hξ
  have hFeuler : fderiv ℝ (F x) ξ ξ = F x ξ :=
    (hFx.isPosHomogeneousOn.fderiv_apply_self_real hξ
      ((hFx.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt
        (by simp))).trans (one_mul _)
  have hsum_F : ∑ i : Fin n, fderiv ℝ (F x) ξ (basisVec i) * ξ i = F x ξ := by
    rw [← hFeuler]
    conv_rhs => arg 2; rw [eq_sum_basisVec ξ]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hΓ_sum : riemannianChristoffel A x ξ ξ =
      ∑ i : Fin n, ξ i • riemannianChristoffel A x ξ (basisVec i) := by
    calc riemannianChristoffel A x ξ ξ
        = riemannianChristoffel A x ξ (∑ i : Fin n, ξ i • basisVec i) := by
            rw [← eq_sum_basisVec ξ]
      _ = ∑ i : Fin n, ξ i • riemannianChristoffel A x ξ (basisVec i) := by
            simp only [map_sum, map_smul]
  have hΓ_sum_left : riemannianChristoffel A x ξ ξ =
      ∑ i : Fin n, ξ i • riemannianChristoffel A x (basisVec i) ξ := by
    calc riemannianChristoffel A x ξ ξ
        = riemannianChristoffel A x (∑ i : Fin n, ξ i • basisVec i) ξ := by
            rw [← eq_sum_basisVec ξ]
      _ = ∑ i : Fin n, ξ i • riemannianChristoffel A x (basisVec i) ξ := by
            simp only [map_sum, map_smul, sum_apply, smul_apply]
  have hsum_cov1 : ∑ i : Fin n, randersCovDeriv2 A b x ξ ξ (basisVec i) * ξ i = ψ := by
    have hlin : ∀ i : Fin n, randersCovDeriv2 A b x ξ ξ (basisVec i) * ξ i =
        ξ i * fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ ξ) x (basisVec i) -
        ξ i * covDerivOneForm A b x (riemannianChristoffel A x ξ (basisVec i)) ξ -
        ξ i * covDerivOneForm A b x ξ (riemannianChristoffel A x ξ (basisVec i)) := fun i ↦ by
      rw [randersCovDeriv2_apply]; ring
    simp_rw [hlin, Finset.sum_sub_distrib]
    have hs1 : ∑ i : Fin n, ξ i * fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ ξ) x (basisVec i) =
        fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ ξ) x ξ := by
      conv_rhs => arg 2; rw [eq_sum_basisVec ξ]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hs2 : ∑ i : Fin n,
        ξ i * covDerivOneForm A b x (riemannianChristoffel A x ξ (basisVec i)) ξ =
        covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) ξ := by
      conv_rhs => rw [hΓ_sum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hs3 : ∑ i : Fin n,
        ξ i * covDerivOneForm A b x ξ (riemannianChristoffel A x ξ (basisVec i)) =
        covDerivOneForm A b x ξ (riemannianChristoffel A x ξ ξ) := by
      conv_rhs => rw [hΓ_sum]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hs1, hs2, hs3, ← randersCovDeriv2_apply]
  have hsum_cov2 : ∑ i : Fin n, randersCovDeriv2 A b x ξ (basisVec i) ξ * ξ i = ψ := by
    have heq : (fun z ↦ covDerivOneForm A b z ξ ξ) =
        fun z ↦ ∑ i : Fin n, ξ i * covDerivOneForm A b z ξ (basisVec i) := funext fun z ↦ by
      conv_lhs => arg 2; rw [eq_sum_basisVec ξ]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ covDerivOneForm A b z ξ (basisVec i)) x :=
      fun i ↦ ((contDiffOn_covDerivOneForm_basis hU hA_cd hb_cd hA_pd ξ (basisVec i)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    have hfd_sum : fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ ξ) x ξ =
        ∑ i : Fin n, ξ i * fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ (basisVec i)) x ξ := by
      rw [heq, (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (hdiff i).hasFDerivAt.const_mul (ξ i)).fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul]
    have hlin : ∀ i : Fin n, randersCovDeriv2 A b x ξ (basisVec i) ξ * ξ i =
        ξ i * fderiv ℝ (fun z ↦ covDerivOneForm A b z ξ (basisVec i)) x ξ -
        ξ i * covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) (basisVec i) -
        ξ i * covDerivOneForm A b x ξ (riemannianChristoffel A x (basisVec i) ξ) := fun i ↦ by
      rw [randersCovDeriv2_apply]; ring
    simp_rw [hlin, Finset.sum_sub_distrib]
    have hs2 : ∑ i : Fin n,
        ξ i * covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) (basisVec i) =
        covDerivOneForm A b x (riemannianChristoffel A x ξ ξ) ξ := by
      conv_rhs => arg 2; rw [eq_sum_basisVec ξ]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hs3 : ∑ i : Fin n,
        ξ i * covDerivOneForm A b x ξ (riemannianChristoffel A x (basisVec i) ξ) =
        covDerivOneForm A b x ξ (riemannianChristoffel A x ξ ξ) := by
      conv_rhs => rw [hΓ_sum_left]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [← hfd_sum, hs2, hs3, ← randersCovDeriv2_apply]
  rw [ricciCurvature_eq_sum, ricciCurvature_eq_sum]
  have hrc_i : ∀ i : Fin n, riemannCurvature F x ξ (basisVec i) =
      riemannCurvature α x ξ (basisVec i) +
        (3 * (φ / (2 * F x ξ)) ^ 2 - ψ / (2 * F x ξ)) •
          (basisVec i - (fderiv ℝ (F x) ξ (basisVec i) / F x ξ) • ξ) +
        ((F x ξ)⁻¹ * (randersCovDeriv2 A b x ξ ξ (basisVec i) -
          randersCovDeriv2 A b x ξ (basisVec i) ξ)) • ξ :=
    fun i ↦ riemannCurvature_randersMetric_of_closed hU hA_cd hb_cd hA_pd hb_lt hb_cl hx hξ
      (basisVec i)
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrc_i i]]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisVec_diag]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hsum_τ : ∑ i : Fin n, (F x ξ)⁻¹ *
      (randersCovDeriv2 A b x ξ ξ (basisVec i) - randersCovDeriv2 A b x ξ (basisVec i) ξ) * ξ i =
      0 := by
    rw [show ∑ i : Fin n, (F x ξ)⁻¹ *
        (randersCovDeriv2 A b x ξ ξ (basisVec i) - randersCovDeriv2 A b x ξ (basisVec i) ξ) * ξ i =
        (F x ξ)⁻¹ * (∑ i : Fin n, randersCovDeriv2 A b x ξ ξ (basisVec i) * ξ i -
          ∑ i : Fin n, randersCovDeriv2 A b x ξ (basisVec i) ξ * ξ i) by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    rw [hsum_cov1, hsum_cov2, sub_self, mul_zero]
  have hsum_F_div : ∑ i : Fin n, fderiv ℝ (F x) ξ (basisVec i) / F x ξ * ξ i = 1 := by
    rw [show ∑ i : Fin n, fderiv ℝ (F x) ξ (basisVec i) / F x ξ * ξ i =
        (∑ i : Fin n, fderiv ℝ (F x) ξ (basisVec i) * ξ i) / F x ξ by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hsum_F, div_self hF_pos.ne']
  rw [hsum_τ, add_zero, hsum_F_div, mul_one]
  ring

end ClosedDriftCurvature

end FinslerGeometry

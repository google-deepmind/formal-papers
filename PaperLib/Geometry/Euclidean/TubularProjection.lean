module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Geometry.Euclidean.ReachEstimates
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.InnerProductSpace.ShapeOperator

/-!
# Tubular Regularity and Spectral Bounds of Nearest-Point Projections

For a closed nonempty $C^2$ embedded submanifold $M \subseteq V$ of positive Federer reach
$\tau > 0$ in a finite-dimensional real inner product space $V$, this module establishes the
differential-geometric structure of the nearest-point projection $\pi_M$ (`Metric.nearestPointProj`)
and squared distance $d(\cdot, M)^2$ on the open $\tau$-tubular neighborhood
$\{y \in V \mid d(y, M) < \tau\}$ (Federer 1959, *Trans. Amer. Math. Soc.* 93, Theorem 4.8;
Leobacher and Steinicke 2021, *Ann. Global Anal. Geom.* 60, Theorems 2 and C; Aamari et al. 2019,
*Ann. Statist.* 47):

1. **Bilateral tangent subspaces and normal cones of embedded submanifolds**: for any $C^r$
   ($r \ge 1$) embedded submanifold $M \subseteq V$ and $p \in M$, the intrinsic tangent subspace
   `Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p` is a bilateral tangent subspace in Federer's
   sense (`Metric.isBilateralTangentSubspace_submanifoldTangentSubspace`), and Federer's normal
   cone $N(M, p)$ equals its orthogonal complement
   (`Metric.federerNormalCone_eq_orthogonal_submanifoldTangentSubspace`).
2. **$C^1$ regularity of $\pi_M$ and $C^2$ regularity of $d(\cdot, M)^2$**: on the open tube
   $\{y \in V \mid d(y, M) < \tau\}$, $\pi_M$ is $C^1$
   (`Metric.contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold`,
   `Metric.contDiffOn_nearestPointProj_of_isEmbeddedSubmanifold`,
   `Metric.differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold`) and $z \mapsto d(z, M)^2$
   is $C^2$ (`Metric.contDiffAt_infDist_sq_of_isEmbeddedSubmanifold`,
   `Metric.contDiffOn_infDist_sq_of_isEmbeddedSubmanifold`).
3. **Tangent-normal splitting and self-adjointness of $D\pi_M(y)$**: at every point $y$ with
   $d(y, M) < \tau$ and $p = \pi_M(y)$, $D\pi_M(y)$ vanishes on $T_p M^\perp$
   (`Metric.fderiv_nearestPointProj_apply_of_mem_orthogonal`), is self-adjoint
   (`Metric.isSymmetric_fderiv_nearestPointProj`), maps $V$ into $T_p M$
   (`Metric.fderiv_nearestPointProj_mem_submanifoldTangentSubspace`,
   `Metric.range_fderiv_nearestPointProj_le`), and equals orthogonal projection onto $T_p M$ at
   every $p \in M$ (`Metric.fderiv_nearestPointProj_of_mem`).
4. **Weingarten principal-curvature and operator-norm bounds**: setting $r = d(y, M) < \tau$, on
   $T_p M$ the quadratic form of $D\pi_M(y)$ is sandwiched between $\frac{\tau}{\tau + r}$ and
   $\frac{\tau}{\tau - r}$ (`Metric.inner_fderiv_nearestPointProj_ge_of_mem_tangent`,
   `Metric.inner_fderiv_nearestPointProj_le_of_mem_tangent`), yielding sharp coercivity bounds for
   $I - D\pi_M(y)$ (`Metric.inner_sub_fderiv_nearestPointProj_ge`,
   `Metric.neg_div_mul_norm_sq_le_inner_sub_fderiv_nearestPointProj`) and operator-norm bounds
   $\|D\pi_M(y)\| \le \frac{\tau}{\tau - r}$ (`Metric.opNorm_fderiv_nearestPointProj_le`),
   $\|D\pi_M(y) - I\| \le \max\bigl(1, \frac{r}{\tau - r}\bigr)$
   (`Metric.opNorm_fderiv_nearestPointProj_sub_id_le`), and $\|D\pi_M(y) - I\| \le 1$ on the
   half-reach tube $d(y, M) \le \tau / 2$
   (`Metric.opNorm_fderiv_nearestPointProj_sub_id_le_one`).
5. **Canonical geometric witnesses**: affine subspaces and Euclidean spheres as smooth embedded
   submanifolds with $C^1$ tubular nearest-point projections
   (`Metric.isEmbeddedSubmanifold_affineSubspace`,
   `Metric.contDiffOn_nearestPointProj_affineSubspace`,
   `Metric.isEmbeddedSubmanifold_sphere`,
   `Metric.contDiffOn_nearestPointProj_sphere`).

## Main declarations

- `Metric.isBilateralTangentSubspace_submanifoldTangentSubspace`,
  `Metric.federerNormalCone_eq_orthogonal_submanifoldTangentSubspace`.
- `Metric.contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold`,
  `Metric.contDiffOn_nearestPointProj_of_isEmbeddedSubmanifold`,
  `Metric.differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold`,
  `Metric.contDiffAt_infDist_sq_of_isEmbeddedSubmanifold`,
  `Metric.contDiffOn_infDist_sq_of_isEmbeddedSubmanifold`.
- `Metric.fderiv_nearestPointProj_apply_of_mem_orthogonal`,
  `Metric.isSymmetric_fderiv_nearestPointProj`,
  `Metric.fderiv_nearestPointProj_mem_submanifoldTangentSubspace`,
  `Metric.range_fderiv_nearestPointProj_le`,
  `Metric.fderiv_nearestPointProj_of_mem`.
- `Metric.inner_fderiv_nearestPointProj_ge_of_mem_tangent`,
  `Metric.inner_fderiv_nearestPointProj_le_of_mem_tangent`,
  `Metric.inner_sub_fderiv_nearestPointProj_ge`,
  `Metric.neg_div_mul_norm_sq_le_inner_sub_fderiv_nearestPointProj`,
  `Metric.opNorm_fderiv_nearestPointProj_le`,
  `Metric.opNorm_fderiv_nearestPointProj_sub_id_le`,
  `Metric.opNorm_fderiv_nearestPointProj_sub_id_le_one`.
- `Metric.isEmbeddedSubmanifold_affineSubspace`,
  `Metric.contDiffOn_nearestPointProj_affineSubspace`,
  `Metric.isEmbeddedSubmanifold_sphere`,
  `Metric.contDiffOn_nearestPointProj_sphere`.

## References

* Jialin Liu, Lisang Ding, Stanley Osher, Wotao Yin, *Expressive Power of Implicit Models: Rich
  Equilibria and Test-Time Scaling*, arXiv:2510.03638 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

namespace Metric

/-! ### Slice parametrizations, bilateral tangent subspaces, and normal cones -/

section TangentAndNormal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem exists_sliceParametrization {M : Set V} {r : ℕ∞ω} {k : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r k M) {p₀ : V} (hp₀ : p₀ ∈ M) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin k))) (V₀ : Set V) (u₀ : EuclideanSpace ℝ (Fin k))
      (g : EuclideanSpace ℝ (Fin k) → V) (ψ : V → EuclideanSpace ℝ (Fin k)),
      IsOpen W ∧ u₀ ∈ W ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      ContDiffOn ℝ r g W ∧ ContDiffOn ℝ r ψ V₀ ∧
      g u₀ = p₀ ∧ ψ p₀ = u₀ ∧
      (∀ u ∈ W, g u ∈ M ∩ V₀ ∧ ψ (g u) = u) ∧
      (∀ z ∈ M ∩ V₀, ψ z ∈ W ∧ g (ψ z) = z) ∧
      Injective (fderiv ℝ g u₀) ∧
      (fderiv ℝ g u₀).range = Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p₀ := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let F := EuclideanSpace ℝ (Fin k)
  let G := Fin (Module.finrank ℝ V - k) → ℝ
  have hd : Module.finrank ℝ F = k := finrank_euclideanSpace_fin
  have hdim : Module.finrank ℝ F + Module.finrank ℝ G = Module.finrank ℝ V := by
    rw [hd, Module.finrank_fin_fun]
    exact Nat.add_sub_of_le ((Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, V) r k M).mp hM).1
  obtain ⟨e, hp₀_src, hslice, he_md, hesymm_md⟩ :=
    (Manifold.isEmbeddedSubmanifold_iff_of_finrank (I := 𝓘(ℝ, V)) hd hdim).mp hM p₀ hp₀
  have he : ContDiffOn ℝ r e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm : ContDiffOn ℝ r e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let W : Set F := {u : F | (u, (0 : G)) ∈ e.target}
  let u₀ : F := (e p₀).1
  let g : F → V := fun u ↦ e.symm (u, 0)
  let ψ : V → F := fun z ↦ (e z).1
  have hW_open : IsOpen W := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hep₀_snd : (e p₀).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hslice.mem_iff hp₀_src).mp hp₀
  have hep₀_eq : (u₀, (0 : G)) = e p₀ := Prod.ext rfl hep₀_snd.symm
  have hu₀_W : u₀ ∈ W := by
    change (u₀, (0 : G)) ∈ e.target
    rw [hep₀_eq]
    exact e.map_source hp₀_src
  have hg_cd : ContDiffOn ℝ r g W :=
    hesymm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hu ↦ hu
  have hψ_cd : ContDiffOn ℝ r ψ e.source := contDiff_fst.comp_contDiffOn he
  have hgu₀ : g u₀ = p₀ := by dsimp [g]; rw [hep₀_eq]; exact e.left_inv hp₀_src
  have hg_mem : ∀ u ∈ W, g u ∈ M ∩ e.source ∧ ψ (g u) = u := fun u hu ↦ by
    have hsrc : g u ∈ e.source := e.map_target hu
    have hegu : e (g u) = (u, 0) := e.right_inv hu
    refine ⟨⟨(hslice.mem_iff hsrc).mpr (by simp [hegu]), hsrc⟩, ?_⟩
    dsimp [ψ]; rw [hegu]
  have hψ_mem : ∀ z ∈ M ∩ e.source, ψ z ∈ W ∧ g (ψ z) = z := fun z ⟨hzM, hzsrc⟩ ↦ by
    have hez_snd : (e z).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hslice.mem_iff hzsrc).mp hzM
    have hez_eq : (ψ z, (0 : G)) = e z := Prod.ext rfl hez_snd.symm
    refine ⟨by change (ψ z, (0 : G)) ∈ e.target; rw [hez_eq]; exact e.map_source hzsrc, ?_⟩
    dsimp [g]; rw [hez_eq]; exact e.left_inv hzsrc
  have hg_diff : DifferentiableAt ℝ g u₀ :=
    (hg_cd.contDiffAt (hW_open.mem_nhds hu₀_W)).differentiableAt hr0
  have hψ_diff : DifferentiableAt ℝ ψ p₀ :=
    (hψ_cd.contDiffAt (e.open_source.mem_nhds hp₀_src)).differentiableAt hr0
  have hψg_ev : ψ ∘ g =ᶠ[𝓝 u₀] id := by
    filter_upwards [hW_open.mem_nhds hu₀_W] with u hu using (hg_mem u hu).2
  have hleft_inv : (fderiv ℝ ψ p₀).comp (fderiv ℝ g u₀) = ContinuousLinearMap.id ℝ F := by
    have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ p₀) (g u₀) := by rw [hgu₀]; exact hψ_diff.hasFDerivAt
    have h1 : HasFDerivAt (ψ ∘ g) ((fderiv ℝ ψ p₀).comp (fderiv ℝ g u₀)) u₀ :=
      hψ_at.comp u₀ hg_diff.hasFDerivAt
    exact h1.unique ((hasFDerivAt_id u₀).congr_of_eventuallyEq hψg_ev)
  have hg_inj : Injective (fderiv ℝ g u₀) :=
    HasLeftInverse.injective ⟨fderiv ℝ ψ p₀, fun x ↦ DFunLike.congr_fun hleft_inv x⟩
  have hrange : (fderiv ℝ g u₀).range = Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p₀ := by
    rw [Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hp₀_src hp₀ hslice he_md
      hesymm_md]
    have he_diff : DifferentiableAt ℝ e p₀ :=
      (he.contDiffAt (e.open_source.mem_nhds hp₀_src)).differentiableAt hr0
    have hesymm_diff : DifferentiableAt ℝ e.symm (e p₀) :=
      (hesymm.contDiffAt (e.open_target.mem_nhds (e.map_source hp₀_src))).differentiableAt hr0
    have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F × G) e p₀ = fderiv ℝ e p₀ :=
      mfderiv_eq_fderiv
    rw [hmf]
    have heg_ev : e ∘ g =ᶠ[𝓝 u₀] ContinuousLinearMap.inl ℝ F G := by
      filter_upwards [hW_open.mem_nhds hu₀_W] with u hu using e.right_inv hu
    have he_at : HasFDerivAt e (fderiv ℝ e p₀) (g u₀) := by rw [hgu₀]; exact he_diff.hasFDerivAt
    have heg_fderiv : (fderiv ℝ e p₀).comp (fderiv ℝ g u₀) = ContinuousLinearMap.inl ℝ F G :=
      (he_at.comp u₀ hg_diff.hasFDerivAt).unique
        ((ContinuousLinearMap.inl ℝ F G).hasFDerivAt.congr_of_eventuallyEq heg_ev)
    have hesymm_e_ev : e.symm ∘ e =ᶠ[𝓝 p₀] id := by
      filter_upwards [e.open_source.mem_nhds hp₀_src] with z hz using e.left_inv hz
    have hesymm_e : (fderiv ℝ e.symm (e p₀)).comp (fderiv ℝ e p₀) = ContinuousLinearMap.id ℝ V :=
      (hesymm_diff.hasFDerivAt.comp p₀ he_diff.hasFDerivAt).unique
        ((hasFDerivAt_id p₀).congr_of_eventuallyEq hesymm_e_ev)
    have hg_eq : g = e.symm ∘ ContinuousLinearMap.inl ℝ F G := rfl
    have hesymm_at : HasFDerivAt e.symm (fderiv ℝ e.symm (e p₀))
        (ContinuousLinearMap.inl ℝ F G u₀) := by
      change HasFDerivAt e.symm (fderiv ℝ e.symm (e p₀)) (u₀, 0)
      rw [hep₀_eq]
      exact hesymm_diff.hasFDerivAt
    have hg_fderiv : fderiv ℝ g u₀ =
        (fderiv ℝ e.symm (e p₀)).comp (ContinuousLinearMap.inl ℝ F G) := by
      rw [hg_eq]
      exact (hesymm_at.comp u₀ (ContinuousLinearMap.inl ℝ F G).hasFDerivAt).fderiv
    ext v
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      have hx : ((fderiv ℝ e p₀) ((fderiv ℝ g u₀) x)).2 = 0 := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
          congrArg Prod.snd (DFunLike.congr_fun heg_fderiv x)
      exact hx
    · have hv2 : ((fderiv ℝ e p₀) v).2 = 0 := hv
      refine ⟨((fderiv ℝ e p₀) v).1, ?_⟩
      change (fderiv ℝ g u₀) (((fderiv ℝ e p₀) v).1) = v
      rw [hg_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      have hpair : (((fderiv ℝ e p₀) v).1, (0 : G)) = (fderiv ℝ e p₀) v := Prod.ext rfl hv2.symm
      rw [hpair]
      exact DFunLike.congr_fun hesymm_e v
  exact ⟨W, e.source, u₀, g, ψ, hW_open, hu₀_W, e.open_source, hp₀_src, hg_cd, hψ_cd, hgu₀, rfl,
    hg_mem, hψ_mem, hg_inj, hrange⟩

/-- At every point `p ∈ M` of a `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ V` in a real inner
product space, the intrinsic tangent subspace `Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p` is
a bilateral tangent subspace to `M` in Federer's sense (`Tan⁺(M, p) = T_p M`). -/
theorem isBilateralTangentSubspace_submanifoldTangentSubspace
    {M : Set V} {r : ℕ∞ω} {k : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r k M) {p : V} (hp : p ∈ M) :
    IsBilateralTangentSubspace M p (Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨W, V₀, u₀, g, ψ, hW_open, hu₀, hV₀_open, hpV₀, hg_cd, hψ_cd, hgu₀, hψp, hg_mem,
    hψ_mem, -, hrange⟩ := exists_sliceParametrization hr hM hp
  have hg_diff := ((hg_cd.contDiffAt (hW_open.mem_nhds hu₀)).differentiableAt hr0).hasFDerivAt
  have hψ_diff := ((hψ_cd.contDiffAt (hV₀_open.mem_nhds hpV₀)).differentiableAt hr0).hasFDerivAt
  have hmem_ev : ∀ᶠ u in 𝓝 u₀, g u ∈ M := by
    filter_upwards [hW_open.mem_nhds hu₀] with u hu using (hg_mem u hu).1.1
  rw [← hrange]
  exact isBilateralTangentSubspace_of_hasFDerivAt_retraction hg_diff hgu₀ hmem_ev hψ_diff hψp
    (hV₀_open.mem_nhds hpV₀) fun z hz ↦ (hψ_mem z hz).2

/-- For every `C^r` (`1 ≤ r`) embedded submanifold `M ⊆ V` and `p ∈ M`, Federer's normal cone
`N(M, p)` equals the orthogonal complement of `Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p`. -/
theorem federerNormalCone_eq_orthogonal_submanifoldTangentSubspace
    {M : Set V} {r : ℕ∞ω} {k : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r k M) {p : V} (hp : p ∈ M) :
    federerNormalCone M p =
      (Submodule.orthogonal (E := V) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p) : Set V) :=
  (isBilateralTangentSubspace_submanifoldTangentSubspace hr hM hp).federerNormalCone_eq

end TangentAndNormal

/-! ### Reach curvature bound and local implicit solution for `nearestPointProj` -/

section LocalImplicit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma iteratedDeriv_two_nonneg_of_isLocalMin {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hmin : IsLocalMin φ 0) :
    0 ≤ iteratedDeriv 2 φ 0 := by
  have h0 : deriv φ 0 = 0 := hmin.deriv_eq_zero
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := by
    have hφ' : ContDiffAt ℝ ((1 : ℕ) + 1) φ 0 := hφ
    obtain ⟨f', ⟨u, hu_nhds, hf'_on⟩, hf'_cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hφ'
    have hderiv_ev : deriv φ =ᶠ[𝓝 0] fun x ↦ f' x 1 :=
      Filter.eventually_of_mem hu_nhds fun x hx ↦ (hf'_on x hx).hasDerivAt.deriv
    have hcd1 : ContDiffAt ℝ 1 (fun x ↦ f' x 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hf'_cd
    exact ((hcd1.congr_of_eventuallyEq hderiv_ev).differentiableAt one_ne_zero).hasDerivAt
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t :=
    ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ ht ↦
      ht.differentiableAt one_ne_zero
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hmin.and hdiff_ev)
  have hpos_deriv : ∀ t ∈ Ioo 0 δ, ∃ s ∈ Ioo 0 t, 0 ≤ deriv φ s := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ ball (0 : ℝ) δ := fun x hx ↦ by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2, ht.2]
    have hcont : ContinuousOn φ (Icc 0 t) := fun x hx ↦
      (hball x (hsub hx)).2.continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ φ (Ioo 0 t) := fun x hx ↦
      (hball x (hsub (Ioo_subset_Icc_self hx))).2.differentiableWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope φ ht.1 hcont hdiff_on
    refine ⟨s, hs, ?_⟩
    rw [hslope]
    exact div_nonneg (sub_nonneg.mpr (hball t (hsub (right_mem_Icc.mpr ht.1.le))).1)
      (by linarith [ht.1])
  let tSeq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have ht_mem : ∀ n : ℕ, tSeq n ∈ Ioo 0 δ := fun n ↦
    ⟨div_pos hδ_pos (by positivity),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  choose sSeq hs_mem hs_nonneg using fun n ↦ hpos_deriv (tSeq n) (ht_mem n)
  have hs_tend0 : Tendsto sSeq atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hs_mem n).1.le) (fun n ↦ (hs_mem n).2.le) ?_
    have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ δ * (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using h1.const_mul δ
    refine h2.congr fun n ↦ ?_
    dsimp [tSeq]
    push_cast
    ring
  have hs_nhdsNE : Tendsto sSeq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs_tend0, Eventually.of_forall fun n ↦ (hs_mem n).1.ne'⟩
  have hslope_tend := hd2.tendsto_slope_zero.comp hs_nhdsNE
  have hslope_nonneg : ∀ n : ℕ,
      0 ≤ ((fun t : ℝ ↦ t⁻¹ • (deriv φ (0 + t) - deriv φ 0)) ∘ sSeq) n := fun n ↦ by
    simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hs_mem n).1.le) (hs_nonneg n)
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    ge_of_tendsto hslope_tend (Eventually.of_forall hslope_nonneg)

private lemma fderiv_fderiv_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : E → ℝ} {u₀ : E} (hρ : ContDiffAt ℝ 2 ρ u₀) (hmin : IsLocalMin ρ u₀)
    (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ ρ) u₀ v v := by
  let γ : ℝ → E := fun t ↦ u₀ + t • v
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ0 : γ 0 = u₀ := by simp [γ]
  have hγ_tend : Tendsto γ (𝓝 0) (𝓝 u₀) := by rw [← hγ0]; exact hγ.continuous.continuousAt
  have hmin_γ : IsLocalMin (ρ ∘ γ) 0 := by
    filter_upwards [hγ_tend.eventually hmin] with t ht
    simpa only [Function.comp_apply, hγ0] using ht
  have hρ_γ : ContDiffAt ℝ 2 ρ (γ 0) := by rw [hγ0]; exact hρ
  have hnonneg := iteratedDeriv_two_nonneg_of_isLocalMin (hρ_γ.comp 0 hγ.contDiffAt) hmin_γ
  have hdγ : deriv γ 0 = v := by
    have hd : HasDerivAt γ v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀
    exact hd.deriv
  have hf0 : fderiv ℝ ρ u₀ = 0 := hmin.fderiv_eq_zero
  rw [TauCeti.iteratedDeriv_two_comp hρ_γ hγ.contDiffAt, hγ0, hdγ, hf0,
    zero_apply, add_zero] at hnonneg
  exact hnonneg

omit [FiniteDimensional ℝ V] in
private lemma abs_inner_secondFundamentalForm_le_of_reach {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Set V} {τ : ℝ} (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M) {W : Set E} {u₀ : E} {g : E → V} {p₀ : V}
    (hW_open : IsOpen W) (hu₀ : u₀ ∈ W) (hg : ContDiffAt ℝ 2 g u₀) (hgu₀ : g u₀ = p₀)
    (hg_mem : ∀ u ∈ W, g u ∈ M) (hg_inj : Injective (fderiv ℝ g u₀))
    (hcone : ((fderiv ℝ g u₀).rangeᗮ : Set V) ⊆ federerNormalCone M p₀)
    {ν : V} (hν : ν ∈ (fderiv ℝ g u₀).rangeᗮ) (v : E) :
    |⟪ν, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫| ≤
      (‖ν‖ / τ) * ‖fderiv ℝ g u₀ v‖ ^ 2 := by
  have hp₀ : p₀ ∈ M := hgu₀ ▸ hg_mem u₀ hu₀
  have hupper : ∀ w ∈ (fderiv ℝ g u₀).rangeᗮ,
      ⟪w, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫ ≤ (‖w‖ / τ) * ‖fderiv ℝ g u₀ v‖ ^ 2 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set u : V := ‖w‖⁻¹ • w
    have hu_orth : u ∈ (fderiv ℝ g u₀).rangeᗮ := Submodule.smul_mem _ _ hw
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hw0
    have hfor_s : ∀ s ∈ Ioo 0 τ,
        s * ⟪u, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫ ≤ ‖fderiv ℝ g u₀ v‖ ^ 2 := by
      rintro s ⟨hs_pos, hs_lt⟩
      set a : V := p₀ + s • u
      have hsu_cone : s • u ∈ federerNormalCone M p₀ :=
        hcone (Submodule.smul_mem _ s hu_orth)
      have hsu_norm : ‖s • u‖ < τ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]; exact hs_lt
      have hproj := metricProjSet_add_eq_singleton_of_le_federerReachEdist hτ hReach hp₀ hsu_cone
        hsu_norm
      have hp₀_proj : p₀ ∈ metricProjSet M a := by rw [hproj]; exact mem_singleton p₀
      have hmin : IsLocalMin (fun u' ↦ ‖g u' - a‖ ^ 2) u₀ := by
        filter_upwards [hW_open.mem_nhds hu₀] with u' hu'
        have hle := (mem_metricProjSet_iff_norm.mp hp₀_proj).2 (g u') (hg_mem u' hu')
        rw [norm_sub_rev a p₀, norm_sub_rev a (g u'), ← hgu₀] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hhess := fderiv_fderiv_nonneg_of_isLocalMin
        ((hg.sub contDiffAt_const).norm_sq ℝ) hmin v
      have ha_orth : g u₀ - a ∈ (fderiv ℝ g u₀).rangeᗮ := by
        rw [hgu₀, show p₀ - (p₀ + s • u) = -(s • u) by abel]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ s hu_orth)
      rw [TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply_eq_inner_shapeOperator hg hg_inj ha_orth,
        map_sub, inner_sub_left, real_inner_self_eq_norm_sq,
        TauCeti.inner_fderiv_shapeOperator_apply hg_inj, hgu₀, add_sub_cancel_left,
        real_inner_smul_left] at hhess
      linarith
    let sSeq : ℕ → ℝ := fun n ↦ τ * (1 - (((n + 1 : ℕ) : ℝ) + 1)⁻¹)
    have hs_mem : ∀ n : ℕ, sSeq n ∈ Ioo 0 τ := fun n ↦ by
      set m : ℝ := ((n + 1 : ℕ) : ℝ) + 1
      have hm : 1 < m := by simp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨mul_pos hτ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)),
        by nlinarith [inv_pos.mpr (zero_lt_one.trans hm)]⟩
    have hs_tend : Tendsto sSeq atTop (𝓝 τ) := by
      have ht : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [sSeq, sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).const_mul τ
    have hτ_le : τ * ⟪u, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫ ≤ ‖fderiv ℝ g u₀ v‖ ^ 2 :=
      le_of_tendsto (hs_tend.mul tendsto_const_nhds)
        (Eventually.of_forall fun n ↦ hfor_s (sSeq n) (hs_mem n))
    have hmul := mul_le_mul_of_nonneg_left hτ_le (div_nonneg hwn.le hτ.le)
    have hlhs : (‖w‖ / τ) * (τ * ⟪u, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫) =
        ⟪w, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫ := by
      dsimp [u]; rw [real_inner_smul_left]; field_simp [hτ.ne', hwn.ne']
    linarith
  refine abs_le.mpr ⟨?_, hupper ν hν⟩
  have hneg := hupper (-ν) (Submodule.neg_mem _ hν)
  rw [inner_neg_left, norm_neg] at hneg
  linarith

private theorem exists_local_implicit_nearestPointProj
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y₀ : V} (hy₀ : infDist y₀ M < τ) :
    let p₀ := nearestPointProj M y₀
    ∃ (u₀ : EuclideanSpace ℝ (Fin k)) (g : EuclideanSpace ℝ (Fin k) → V)
      (ũ : V → EuclideanSpace ℝ (Fin k)),
      ContDiffAt ℝ 2 g u₀ ∧ g u₀ = p₀ ∧ Injective (fderiv ℝ g u₀) ∧
      (fderiv ℝ g u₀).range = Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p₀ ∧
      ũ y₀ = u₀ ∧ ContDiffAt ℝ 1 ũ y₀ ∧
      nearestPointProj M =ᶠ[𝓝 y₀] g ∘ ũ ∧
      (∀ v : EuclideanSpace ℝ (Fin k),
        |⟪y₀ - p₀, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫| ≤
          (infDist y₀ M / τ) * ‖fderiv ℝ g u₀ v‖ ^ 2) ∧
      (∀ h : V, ∀ v : EuclideanSpace ℝ (Fin k),
        fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ (fderiv ℝ ũ y₀ h) v =
          2 * ⟪h, fderiv ℝ g u₀ v⟫) := by
  intro p₀
  have hy₀_unp : y₀ ∈ unpSet M := infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed
    hReach hy₀
  have hp₀_proj : p₀ ∈ metricProjSet M y₀ := nearestPointProj_mem_metricProjSet_of_mem_unpSet
    hy₀_unp
  have hp₀_M : p₀ ∈ M := nearestPointProj_mem_of_mem_unpSet hy₀_unp
  have hr_eq : ‖y₀ - p₀‖ = infDist y₀ M := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hy₀_unp
  obtain ⟨W, V₀, u₀, g, ψ, hW_open, hu₀_W, hV₀_open, hp₀_V₀, hg_cd, hψ_cd, hgu₀, hψp₀,
    hg_mem, hψ_mem, hg_inj, hrange⟩ := exists_sliceParametrization one_le_two hM hp₀_M
  have hg_at : ContDiffAt ℝ 2 g u₀ := hg_cd.contDiffAt (hW_open.mem_nhds hu₀_W)
  have hcone_eq := federerNormalCone_eq_orthogonal_submanifoldTangentSubspace one_le_two hM hp₀_M
  let T₀ : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p₀
  have hrange_V : (fderiv ℝ g u₀).range = T₀ := hrange
  have hcone_sub : ((fderiv ℝ g u₀).rangeᗮ : Set V) ⊆ federerNormalCone M p₀ := by
    rw [hrange_V, hcone_eq]
  have hy₀_orth : y₀ - p₀ ∈ (fderiv ℝ g u₀).rangeᗮ := by
    have hmem := sub_mem_federerNormalCone_of_mem_metricProjSet hp₀_proj
    rw [hcone_eq] at hmem
    rwa [hrange_V]
  have hsff_bound : ∀ v : EuclideanSpace ℝ (Fin k),
      |⟪y₀ - p₀, TauCeti.secondFundamentalForm ℝ g u₀ v v⟫| ≤
        (infDist y₀ M / τ) * ‖fderiv ℝ g u₀ v‖ ^ 2 := fun v ↦ by
    rw [← hr_eq]
    exact abs_inner_secondFundamentalForm_le_of_reach hτ hReach hW_open hu₀_W hg_at hgu₀
      (fun u hu ↦ (hg_mem u hu).1.1) hg_inj hcone_sub hy₀_orth v
  let F := EuclideanSpace ℝ (Fin k)
  let Ψ : V × F → (F →L[ℝ] ℝ) :=
    fun p ↦ (2 : ℝ) • (innerSL ℝ (g p.2 - p.1)).comp (fderiv ℝ g p.2)
  have hΨ_cd : ContDiffAt ℝ 1 Ψ (y₀, u₀) := by
    have h1 : ContDiffAt ℝ 1 (fun p : V × F ↦ g p.2 - p.1) (y₀, u₀) :=
      ((hg_at.of_le one_le_two).comp (y₀, u₀) contDiffAt_snd).sub contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun p : V × F ↦ innerSL ℝ (g p.2 - p.1)) (y₀, u₀) :=
      (innerSL ℝ (E := V)).contDiff.contDiffAt.comp (y₀, u₀) h1
    have h3 : ContDiffAt ℝ 1 (fun p : V × F ↦ fderiv ℝ g p.2) (y₀, u₀) :=
      (hg_at.fderiv_right (m := 1) le_rfl).comp (y₀, u₀) contDiffAt_snd
    exact (h2.clm_comp h3).const_smul (2 : ℝ)
  have hΨ_base : Ψ (y₀, u₀) = 0 := by
    ext v
    simp only [Ψ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, zero_apply, hgu₀]
    have hv := hy₀_orth (fderiv ℝ g u₀ v) ⟨v, rfl⟩
    rw [real_inner_comm] at hv
    rw [show p₀ - y₀ = -(y₀ - p₀) by abel, inner_neg_left, hv]; ring
  have hΨ_slice_eq : (fun u ↦ Ψ (y₀, u)) =ᶠ[𝓝 u₀] fderiv ℝ (fun u' ↦ ‖g u' - y₀‖ ^ 2) := by
    filter_upwards [hW_open.mem_nhds hu₀_W] with u hu
    have hdu : DifferentiableAt ℝ g u :=
      (hg_cd.contDiffAt (hW_open.mem_nhds hu)).differentiableAt (by norm_num)
    ext w
    rw [TauCeti.fderiv_norm_sq_sub_comp (a := y₀) hdu]
    simp only [Ψ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hQ_eq : fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F =
      fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ := by
    have hdiffΨ : DifferentiableAt ℝ Ψ (y₀, u₀) := hΨ_cd.differentiableAt one_ne_zero
    have hinr : HasFDerivAt (fun u : F ↦ (y₀, u)) (ContinuousLinearMap.inr ℝ V F) u₀ :=
      (hasFDerivAt_const y₀ u₀).prodMk (hasFDerivAt_id u₀)
    have hcomp := (hdiffΨ.hasFDerivAt.comp u₀ hinr).fderiv
    change fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F = _
    rw [← hcomp]
    exact hΨ_slice_eq.fderiv_eq
  have hQ_coerc : ∀ v : F,
      2 * (1 - infDist y₀ M / τ) * ‖fderiv ℝ g u₀ v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ v v := fun v ↦ by
    have hgu₀_orth : g u₀ - y₀ ∈ (fderiv ℝ g u₀).rangeᗮ := by
      rw [hgu₀, show p₀ - y₀ = -(y₀ - p₀) by abel]
      exact Submodule.neg_mem _ hy₀_orth
    rw [TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply_eq_inner_shapeOperator hg_at hg_inj
      hgu₀_orth, map_sub, inner_sub_left, real_inner_self_eq_norm_sq,
      TauCeti.inner_fderiv_shapeOperator_apply hg_inj, hgu₀]
    linarith [(abs_le.mp (hsff_bound v)).2]
  have hQ_inj : Injective (fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F) := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero]
    set v : F := v₁ - v₂
    have hv_zero : (fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F) v = 0 := by
      rw [map_sub, hv, sub_self]
    rw [hQ_eq] at hv_zero
    have hv0 : fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ v v = 0 := by rw [hv_zero]; simp
    have hle := hQ_coerc v
    rw [hv0] at hle
    have hpos : 0 < 2 * (1 - infDist y₀ M / τ) :=
      mul_pos two_pos (sub_pos.mpr ((div_lt_one hτ).mpr hy₀))
    have hsq0 : ‖fderiv ℝ g u₀ v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
    have hLv0 : ‖fderiv ℝ g u₀ v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact hg_inj (by rw [norm_eq_zero.mp hLv0, map_zero])
  have hQ_inv : (fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F).IsInvertible := by
    let R : (F →L[ℝ] ℝ) ≃L[ℝ] F :=
      (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv
    let E_endo : F →ₗ[ℝ] F :=
      (R.toContinuousLinearMap ∘L
        (fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F)).toLinearMap
    have hE_inj : Injective E_endo := R.injective.comp hQ_inj
    let E_equiv : F ≃L[ℝ] F := (LinearEquiv.ofInjectiveEndo E_endo hE_inj).toContinuousLinearEquiv
    refine ⟨E_equiv.trans R.symm, ?_⟩
    ext v w
    change (R.symm (R ((fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F) v))) w = _
    rw [R.symm_apply_apply]
  let ũ : V → F := hΨ_cd.implicitFunction one_ne_zero hQ_inv
  have hũ_self : ũ y₀ = u₀ := hΨ_cd.implicitFunction_apply_self one_ne_zero hQ_inv
  have hũ_cd : ContDiffAt ℝ 1 ũ y₀ := hΨ_cd.contDiffAt_implicitFunction one_ne_zero hQ_inv
  have hproj_eq : nearestPointProj M =ᶠ[𝓝 y₀] g ∘ ũ := by
    have hcont_p : ContinuousAt (nearestPointProj M) y₀ :=
      continuousAt_nearestPointProj hNe hClosed hy₀_unp
    have hcont_ψ : ContinuousAt ψ p₀ :=
      (hψ_cd.contDiffAt (hV₀_open.mem_nhds hp₀_V₀)).continuousAt
    have hpair_cont : ContinuousAt (fun y : V ↦ (y, ψ (nearestPointProj M y))) y₀ :=
      continuousAt_id.prodMk (hcont_ψ.comp hcont_p)
    have hpair_tend : Tendsto (fun y : V ↦ (y, ψ (nearestPointProj M y))) (𝓝 y₀) (𝓝 (y₀, u₀)) := by
      have hpair_y₀ : (y₀, ψ (nearestPointProj M y₀)) = (y₀, u₀) := Prod.ext rfl hψp₀
      rw [← hpair_y₀]
      exact hpair_cont
    have himpl_iff := hpair_tend.eventually
      (hΨ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hQ_inv)
    have htube_open : IsOpen {y : V | infDist y M < τ} :=
      isOpen_lt (continuous_infDist_pt M) continuous_const
    filter_upwards [himpl_iff, htube_open.mem_nhds hy₀,
      hcont_p.eventually (hV₀_open.mem_nhds hp₀_V₀)] with y hy_iff hy_tube hy_V₀
    have hy_unp : y ∈ unpSet M :=
      infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hReach hy_tube
    have hpy_proj : nearestPointProj M y ∈ metricProjSet M y :=
      nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
    have hpy_M : nearestPointProj M y ∈ M := nearestPointProj_mem_of_mem_unpSet hy_unp
    obtain ⟨huy_W, hguy⟩ := hψ_mem (nearestPointProj M y) ⟨hpy_M, hy_V₀⟩
    have hmin_y : IsLocalMin (fun u' ↦ ‖g u' - y‖ ^ 2) (ψ (nearestPointProj M y)) := by
      filter_upwards [hW_open.mem_nhds huy_W] with u' hu'
      have hle := (mem_metricProjSet_iff_norm.mp hpy_proj).2 (g u') (hg_mem u' hu').1.1
      rw [norm_sub_rev y (nearestPointProj M y), norm_sub_rev y (g u'), ← hguy] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hduy : DifferentiableAt ℝ g (ψ (nearestPointProj M y)) :=
      (hg_cd.contDiffAt (hW_open.mem_nhds huy_W)).differentiableAt (by norm_num)
    have hΨy_zero : Ψ (y, ψ (nearestPointProj M y)) = 0 := by
      have hf0 := hmin_y.fderiv_eq_zero
      rw [TauCeti.fderiv_norm_sq_sub_comp (a := y) hduy] at hf0
      ext w
      have hw0 := DFunLike.congr_fun hf0 w
      simpa only [Ψ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, zero_apply] using hw0
    have hũy_eq : ũ y = ψ (nearestPointProj M y) := hy_iff.mp (hΨy_zero.trans hΨ_base.symm)
    simp only [Function.comp_apply, hũy_eq, hguy]
  have hDũ_eq : ∀ h : V, ∀ v : F,
      fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ (fderiv ℝ ũ y₀ h) v =
        2 * ⟪h, fderiv ℝ g u₀ v⟫ := by
    have hev_zero : (Ψ ∘ fun y : V ↦ (y, ũ y)) =ᶠ[𝓝 y₀] fun _ ↦ 0 := by
      filter_upwards [hΨ_cd.eventually_apply_implicitFunction one_ne_zero hQ_inv] with y hy
      exact hy.trans hΨ_base
    have hdiffΨ : DifferentiableAt ℝ Ψ (y₀, u₀) := hΨ_cd.differentiableAt one_ne_zero
    have hdiffũ : DifferentiableAt ℝ ũ y₀ := hũ_cd.differentiableAt one_ne_zero
    have hpair : HasFDerivAt (fun y : V ↦ (y, ũ y))
        ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ ũ y₀)) y₀ :=
      (hasFDerivAt_id y₀).prodMk hdiffũ.hasFDerivAt
    have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ (y₀, u₀)) (y₀, ũ y₀) := by
      rw [hũ_self]; exact hdiffΨ.hasFDerivAt
    have hcomp0 : (fderiv ℝ Ψ (y₀, u₀)).comp
        ((ContinuousLinearMap.id ℝ V).prod (fderiv ℝ ũ y₀)) = 0 :=
      (hΨ_at.comp y₀ hpair).unique
        ((hasFDerivAt_const (0 : F →L[ℝ] ℝ) y₀).congr_of_eventuallyEq hev_zero)
    intro h v
    have hsum := DFunLike.congr_fun (DFunLike.congr_fun hcomp0 h) v
    have hsplit : (h, fderiv ℝ ũ y₀ h) =
        ContinuousLinearMap.inl ℝ V F h + ContinuousLinearMap.inr ℝ V F (fderiv ℝ ũ y₀ h) := by
      simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hsum
    rw [hsplit, map_add, add_apply] at hsum
    have hleft : (fderiv ℝ Ψ (y₀, u₀) (ContinuousLinearMap.inl ℝ V F h)) v =
        -2 * ⟪h, fderiv ℝ g u₀ v⟫ := by
      let ev_v : (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hγ : HasDerivAt (fun t : ℝ ↦ (y₀ + t • h, u₀))
          (ContinuousLinearMap.inl ℝ V F h) 0 := by
        have hγ1 : HasDerivAt (fun t : ℝ ↦ y₀ + t • h) h 0 := by
          simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y₀
        exact hγ1.prodMk (hasDerivAt_const (0 : ℝ) u₀)
      have hΨ_γ : HasDerivAt (fun t : ℝ ↦ Ψ (y₀ + t • h, u₀))
          (fderiv ℝ Ψ (y₀, u₀) (ContinuousLinearMap.inl ℝ V F h)) 0 := by
        have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (y₀, u₀)) (y₀ + (0 : ℝ) • h, u₀) := by
          rw [zero_smul, add_zero]; exact hdiffΨ.hasFDerivAt
        exact hΨ0.comp_hasDerivAt 0 hγ
      have h1 := (ev_v.hasFDerivAt (x := Ψ (y₀ + (0 : ℝ) • h, u₀))).comp_hasDerivAt 0 hΨ_γ
      have hfun_eq : (ev_v ∘ fun t : ℝ ↦ Ψ (y₀ + t • h, u₀)) =
          fun t : ℝ ↦ 2 * ⟪g u₀ - y₀, fderiv ℝ g u₀ v⟫ + t * (-2 * ⟪h, fderiv ℝ g u₀ v⟫) := by
        ext t
        simp only [Function.comp_apply, ev_v, ContinuousLinearMap.apply_apply, Ψ,
          FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [show g u₀ - (y₀ + t • h) = (g u₀ - y₀) - t • h by abel,
          inner_sub_left, inner_smul_left]
        simp only [conj_trivial]
        ring
      have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (-2 * ⟪h, fderiv ℝ g u₀ v⟫)).const_add
        (2 * ⟪g u₀ - y₀, fderiv ℝ g u₀ v⟫)).congr_of_eventuallyEq
        (Filter.EventuallyEq.of_eq hfun_eq)
      simpa only [ev_v, ContinuousLinearMap.apply_apply, id_eq, one_mul, zero_add] using
        h1.unique h2
    have hright : (fderiv ℝ Ψ (y₀, u₀) (ContinuousLinearMap.inr ℝ V F (fderiv ℝ ũ y₀ h))) v =
        fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y₀‖ ^ 2) u₀ (fderiv ℝ ũ y₀ h) v := by
      change ((fderiv ℝ Ψ (y₀, u₀) ∘L ContinuousLinearMap.inr ℝ V F) (fderiv ℝ ũ y₀ h)) v = _
      rw [hQ_eq]
    linarith
  exact ⟨u₀, g, ũ, hg_at, hgu₀, hg_inj, hrange, hũ_self, hũ_cd, hproj_eq, hsff_bound, hDũ_eq⟩

end LocalImplicit

/-! ### $C^1$ regularity of `nearestPointProj` and $C^2$ regularity of `infDist · M ^ 2` -/

section TubularRegularity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a closed nonempty `C^2` embedded submanifold `M ⊆ V` with Federer reach at least `τ > 0`,
the nearest-point projection `Metric.nearestPointProj M` is `C^1` at every point `y` satisfying
`Metric.infDist y M < τ`. -/
theorem contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    ContDiffAt ℝ 1 (nearestPointProj M) y := by
  obtain ⟨u₀, g, ũ, hg_at, -, -, -, hũ_self, hũ_cd, hproj_eq, -, -⟩ :=
    exists_local_implicit_nearestPointProj hM hClosed hNe hτ hReach hy
  exact ((hũ_self ▸ hg_at.of_le one_le_two).comp y hũ_cd).congr_of_eventuallyEq hproj_eq

/-- For a closed nonempty `C^2` embedded submanifold `M ⊆ V` with Federer reach at least `τ > 0`,
`Metric.nearestPointProj M` is `C^1` on the open tubular neighborhood
`{y : V | Metric.infDist y M < τ}`. -/
theorem contDiffOn_nearestPointProj_of_isEmbeddedSubmanifold
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M) :
    ContDiffOn ℝ 1 (nearestPointProj M) {y : V | infDist y M < τ} :=
  fun _ hy ↦
    (contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ hReach
      hy).contDiffWithinAt

/-- Under the hypotheses of `contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold`,
`Metric.nearestPointProj M` is Fréchet differentiable at every `y` with
`Metric.infDist y M < τ`. -/
theorem differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    DifferentiableAt ℝ (nearestPointProj M) y :=
  (contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ hReach
    hy).differentiableAt one_ne_zero

/-- For a closed nonempty `C^2` embedded submanifold `M ⊆ V` with Federer reach at least `τ > 0`,
the squared distance `z ↦ Metric.infDist z M ^ 2` is `C^2` at every point `y` satisfying
`Metric.infDist y M < τ`. -/
theorem contDiffAt_infDist_sq_of_isEmbeddedSubmanifold
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    ContDiffAt ℝ 2 (fun z : V ↦ infDist z M ^ 2) y := by
  change ContDiffAt ℝ ((1 : ℕ) + 1) (fun z : V ↦ infDist z M ^ 2) y
  rw [contDiffAt_succ_iff_hasFDerivAt]
  have htube_open : IsOpen {z : V | infDist z M < τ} :=
    isOpen_lt (continuous_infDist_pt M) continuous_const
  refine ⟨fun z ↦ (2 : ℝ) • innerSL ℝ (z - nearestPointProj M z),
    ⟨{z : V | infDist z M < τ}, htube_open.mem_nhds hy, fun z hz ↦
      hasFDerivAt_infDist_sq hNe hClosed
        (infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hReach hz)⟩, ?_⟩
  have hp_cd := contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ hReach hy
  exact ((innerSL ℝ (E := V)).contDiff.contDiffAt.comp y (contDiffAt_id.sub hp_cd)).const_smul
    (2 : ℝ)

/-- For a closed nonempty `C^2` embedded submanifold `M ⊆ V` with Federer reach at least `τ > 0`,
`z ↦ Metric.infDist z M ^ 2` is `C^2` on `{y : V | Metric.infDist y M < τ}`. -/
theorem contDiffOn_infDist_sq_of_isEmbeddedSubmanifold
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M) :
    ContDiffOn ℝ 2 (fun z : V ↦ infDist z M ^ 2) {y : V | infDist y M < τ} :=
  fun _ hy ↦
    (contDiffAt_infDist_sq_of_isEmbeddedSubmanifold hM hClosed hNe hτ hReach hy).contDiffWithinAt

end TubularRegularity

/-! ### Tangent-normal splitting and self-adjointness of `fderiv ℝ (nearestPointProj M) y` -/

section FDerivSplitting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At any `y` with `Metric.infDist y M < τ`, the Fréchet derivative of `Metric.nearestPointProj M`
vanishes on the normal space `T_{\pi_M(y)} M^\perp`. -/
theorem fderiv_nearestPointProj_apply_of_mem_orthogonal
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) {w : V}
    (hw : w ∈ Submodule.orthogonal (E := V)
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y))) :
    fderiv ℝ (nearestPointProj M) y w = 0 := by
  set p := nearestPointProj M y
  have hy_unp : y ∈ unpSet M := infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed
    hReach hy
  have hp_proj : p ∈ metricProjSet M y := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hp_M : p ∈ M := nearestPointProj_mem_of_mem_unpSet hy_unp
  have hr_lt : ‖y - p‖ < τ := by
    rwa [← dist_eq_norm, dist_nearestPointProj_of_mem_unpSet hy_unp]
  have hcone_eq := federerNormalCone_eq_orthogonal_submanifoldTangentSubspace one_le_two hM hp_M
  have hyp_orth : y - p ∈
      Submodule.orthogonal (E := V) (Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p) := by
    have hmem := sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
    rwa [hcone_eq] at hmem
  have hnorm_ev : ∀ᶠ t : ℝ in 𝓝 0, ‖(y - p) + t • w‖ < τ :=
    ((continuous_const.add (continuous_id.smul continuous_const)).norm.tendsto 0).eventually
      (gt_mem_nhds (by simpa using hr_lt))
  have hconst_ev : (fun t : ℝ ↦ nearestPointProj M (y + t • w)) =ᶠ[𝓝 0] fun _ ↦ p := by
    filter_upwards [hnorm_ev] with t ht
    have hmem_cone : (y - p) + t • w ∈ federerNormalCone M p := by
      rw [hcone_eq]
      exact Submodule.add_mem _ hyp_orth (Submodule.smul_mem _ t hw)
    have hsingle := metricProjSet_add_eq_singleton_of_le_federerReachEdist hτ hReach hp_M
      hmem_cone ht
    have hrew : p + ((y - p) + t • w) = y + t • w := by abel
    rw [hrew] at hsingle
    have hunp_t : y + t • w ∈ unpSet M := by
      rw [mem_unpSet_iff, hasUniqueNearestPoint_iff, hsingle]
      exact ⟨p, mem_singleton p, fun _ hq ↦ mem_singleton_iff.mp hq⟩
    exact (eq_nearestPointProj_of_mem_unpSet hunp_t (hsingle ▸ mem_singleton p)).symm
  have hdiff := differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ
    hReach hy
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ nearestPointProj M (y + t • w))
      (fderiv ℝ (nearestPointProj M) y w) 0 := by
    have hp_at : HasFDerivAt (nearestPointProj M) (fderiv ℝ (nearestPointProj M) y)
        (y + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact hdiff.hasFDerivAt
    exact hp_at.comp_hasDerivAt 0 hγ
  exact hcomp.unique ((hasDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hconst_ev)

/-- On `{y : V | Metric.infDist y M < τ}`, the Fréchet derivative of `Metric.nearestPointProj M`
is symmetric (self-adjoint) with respect to the ambient inner product. -/
theorem isSymmetric_fderiv_nearestPointProj
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    LinearMap.IsSymmetric (fderiv ℝ (nearestPointProj M) y : V →ₗ[ℝ] V) := by
  let F : V → ℝ := fun z ↦ infDist z M ^ 2
  have hF2 : ContDiffAt ℝ 2 F y :=
    contDiffAt_infDist_sq_of_isEmbeddedSubmanifold hM hClosed hNe hτ hReach hy
  have htube_open : IsOpen {z : V | infDist z M < τ} :=
    isOpen_lt (continuous_infDist_pt M) continuous_const
  have hfderiv_ev : fderiv ℝ F =ᶠ[𝓝 y]
      fun z ↦ (2 : ℝ) • innerSL ℝ (z - nearestPointProj M z) := by
    filter_upwards [htube_open.mem_nhds hy] with z hz
    exact (hasFDerivAt_infDist_sq hNe hClosed
      (infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed hReach hz)).fderiv
  have hp_diff := differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ
    hReach hy
  have h2nd : HasFDerivAt (fun z ↦ (2 : ℝ) • innerSL ℝ (z - nearestPointProj M z))
      ((2 : ℝ) • (innerSL ℝ (E := V)).comp
        (ContinuousLinearMap.id ℝ V - fderiv ℝ (nearestPointProj M) y)) y :=
    (((innerSL ℝ (E := V)).hasFDerivAt (x := y - nearestPointProj M y)).comp y
      ((hasFDerivAt_id y).sub hp_diff.hasFDerivAt)).const_smul (2 : ℝ)
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ F) y =
      (2 : ℝ) • (innerSL ℝ (E := V)).comp
        (ContinuousLinearMap.id ℝ V - fderiv ℝ (nearestPointProj M) y) := by
    rw [hfderiv_ev.fderiv_eq, h2nd.fderiv]
  intro u v
  have hsym := (hF2.isSymmSndFDerivAt (by simp)).eq u v
  rw [hfderiv2_eq] at hsym
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, inner_sub_left] at hsym
  have hcomm1 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
  have hcomm2 : ⟪(fderiv ℝ (nearestPointProj M) y) v, u⟫ =
      ⟪u, (fderiv ℝ (nearestPointProj M) y) v⟫ :=
    real_inner_comm u ((fderiv ℝ (nearestPointProj M) y) v)
  change ⟪(fderiv ℝ (nearestPointProj M) y) u, v⟫ = ⟪u, (fderiv ℝ (nearestPointProj M) y) v⟫
  linarith

/-- For every `y` with `Metric.infDist y M < τ` and every `v : V`,
`fderiv ℝ (Metric.nearestPointProj M) y v` belongs to
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (Metric.nearestPointProj M y)`. -/
theorem fderiv_nearestPointProj_mem_submanifoldTangentSubspace
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) (v : V) :
    fderiv ℝ (nearestPointProj M) y v ∈
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y) := by
  let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)
  change fderiv ℝ (nearestPointProj M) y v ∈ T
  rw [← T.orthogonal_orthogonal]
  intro w hw
  have hsym := isSymmetric_fderiv_nearestPointProj hM hClosed hNe hτ hReach hy v w
  have hw0 := fderiv_nearestPointProj_apply_of_mem_orthogonal hM hClosed hNe hτ hReach hy hw
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [real_inner_comm, hsym, hw0, inner_zero_right]

/-- The range of `fderiv ℝ (Metric.nearestPointProj M) y` is contained in
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (Metric.nearestPointProj M y)`. -/
theorem range_fderiv_nearestPointProj_le
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    LinearMap.range (fderiv ℝ (nearestPointProj M) y : V →ₗ[ℝ] V) ≤
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y) := by
  rintro _ ⟨v, rfl⟩
  exact fderiv_nearestPointProj_mem_submanifoldTangentSubspace hM hClosed hNe hτ hReach hy v

/-- At any point `p ∈ M`, the Fréchet derivative of `Metric.nearestPointProj M` equals the
orthogonal projection onto `T_p M`. -/
theorem fderiv_nearestPointProj_of_mem
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {p : V} (hp : p ∈ M) :
    let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p
    fderiv ℝ (nearestPointProj M) p = T.starProjection := by
  intro T
  have hp_dist : infDist p M < τ := by rwa [infDist_zero_of_mem hp]
  have hp_self : nearestPointProj M p = p := nearestPointProj_of_mem hp
  obtain ⟨W, _, u₀, g, _, hW_open, hu₀, -, -, hg_cd, -, hgu₀, -, hg_mem, -, -, hrange⟩ :=
    exists_sliceParametrization one_le_two hM hp
  have hg_diff : DifferentiableAt ℝ g u₀ :=
    (hg_cd.contDiffAt (hW_open.mem_nhds hu₀)).differentiableAt (by norm_num)
  have hp_diff := differentiableAt_nearestPointProj_of_isEmbeddedSubmanifold hM hClosed hNe hτ
    hReach hp_dist
  have hpg_ev : nearestPointProj M ∘ g =ᶠ[𝓝 u₀] g := by
    filter_upwards [hW_open.mem_nhds hu₀] with u hu
    exact nearestPointProj_of_mem (hg_mem u hu).1.1
  have hp_at : HasFDerivAt (nearestPointProj M) (fderiv ℝ (nearestPointProj M) p) (g u₀) := by
    rw [hgu₀]; exact hp_diff.hasFDerivAt
  have hcomp_eq : (fderiv ℝ (nearestPointProj M) p).comp (fderiv ℝ g u₀) = fderiv ℝ g u₀ :=
    (hp_at.comp u₀ hg_diff.hasFDerivAt).unique
      (hg_diff.hasFDerivAt.congr_of_eventuallyEq hpg_ev)
  have hid_on_T : ∀ w ∈ T, fderiv ℝ (nearestPointProj M) p w = w := by
    intro w hw
    change w ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p at hw
    rw [← hrange] at hw
    obtain ⟨x, rfl⟩ := hw
    exact DFunLike.congr_fun hcomp_eq x
  ext v
  have hv_split : v = T.starProjection v + (v - T.starProjection v) := by abel
  conv_lhs => rw [hv_split]
  rw [map_add, hid_on_T (T.starProjection v) (T.starProjection_apply_mem v)]
  have hw_orth : v - T.starProjection v ∈ Submodule.orthogonal (E := V)
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M p)) := by
    rw [hp_self]; exact T.sub_starProjection_mem_orthogonal v
  rw [fderiv_nearestPointProj_apply_of_mem_orthogonal hM hClosed hNe hτ hReach hp_dist hw_orth,
    add_zero]

end FDerivSplitting

/-! ### Weingarten principal-curvature quadratic and operator-norm bounds -/

section SpectralBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma opNorm_le_of_isSymmetric_inner_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : E →L[ℝ] E}
    (hS : LinearMap.IsSymmetric (S : E →ₗ[ℝ] E)) {a b : ℝ} (hab : a ≤ b)
    (hbounds : ∀ x : E, a * ‖x‖ ^ 2 ≤ ⟪x, S x⟫ ∧ ⟪x, S x⟫ ≤ b * ‖x‖ ^ 2) :
    ‖S‖ ≤ max (-a) b := by
  set C : ℝ := max (-a) b
  have hC_nonneg : 0 ≤ C := by
    have : 0 ≤ (-a) + b := by linarith
    linarith [le_max_left (-a) b, le_max_right (-a) b]
  let n := Module.finrank ℝ E
  let b_eig : OrthonormalBasis (Fin n) ℝ E := hS.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hS.eigenvalues rfl
  have hμ_abs : ∀ i : Fin n, |μ i| ≤ C := fun i ↦ by
    have hei_norm : ‖b_eig i‖ = 1 := b_eig.orthonormal.1 i
    have hei_apply : S (b_eig i) = μ i • b_eig i := hS.apply_eigenvectorBasis rfl i
    have hbi := hbounds (b_eig i)
    rw [hei_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hei_norm, one_pow] at hbi
    exact abs_le.mpr ⟨by linarith [le_max_left (-a) b, hbi.1],
      by linarith [le_max_right (-a) b, hbi.2]⟩
  refine ContinuousLinearMap.opNorm_le_bound S hC_nonneg fun x ↦ ?_
  have hSx_sq : ‖S x‖ ^ 2 = ∑ i : Fin n, (μ i * b_eig.repr x i) ^ 2 := by
    rw [← b_eig.repr.norm_map (S x), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) (hS.eigenvectorBasis_apply_self_apply rfl x i)
  have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin n, (b_eig.repr x i) ^ 2 := by
    rw [← b_eig.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsum_le : ∑ i : Fin n, (μ i * b_eig.repr x i) ^ 2 ≤
      C ^ 2 * ∑ i : Fin n, (b_eig.repr x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have hsq_μ : (μ i) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (μ i), ← sq_abs C]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg hC_nonneg]; exact hμ_abs i) 2
    exact mul_le_mul_of_nonneg_right hsq_μ (sq_nonneg _)
  have hsq : ‖S x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hSx_sq, mul_pow, hx_sq]; exact hsum_le
  nlinarith [norm_nonneg (S x), mul_nonneg hC_nonneg (norm_nonneg x)]

private theorem inner_fderiv_nearestPointProj_bounds_of_mem_tangent
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) {h : V}
    (hh : h ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)) :
    (τ / (τ + infDist y M)) * ‖h‖ ^ 2 ≤ ⟪h, fderiv ℝ (nearestPointProj M) y h⟫ ∧
      ⟪h, fderiv ℝ (nearestPointProj M) y h⟫ ≤ (τ / (τ - infDist y M)) * ‖h‖ ^ 2 := by
  set p := nearestPointProj M y
  set r := infDist y M
  have hr_nonneg : 0 ≤ r := infDist_nonneg
  have hτ_sub_pos : 0 < τ - r := sub_pos.mpr hy
  have hτ_add_pos : 0 < τ + r := by linarith
  let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M p
  obtain ⟨u₀, g, ũ, hg_at, hgu₀, hg_inj, hrange, hũ_self, hũ_cd, hproj_eq, hsff_bound,
    hDũ_eq⟩ := exists_local_implicit_nearestPointProj hM hClosed hNe hτ hReach hy
  have hg_diff : DifferentiableAt ℝ g u₀ := hg_at.differentiableAt (by norm_num)
  have hũ_diff : DifferentiableAt ℝ ũ y := hũ_cd.differentiableAt one_ne_zero
  have hDp_eq : fderiv ℝ (nearestPointProj M) y = (fderiv ℝ g u₀).comp (fderiv ℝ ũ y) := by
    have hg_at_ũ : HasFDerivAt g (fderiv ℝ g u₀) (ũ y) := by
      rw [hũ_self]; exact hg_diff.hasFDerivAt
    have hcomp := hg_at_ũ.comp y hũ_diff.hasFDerivAt
    exact (hcomp.congr_of_eventuallyEq hproj_eq).fderiv
  have hy_unp : y ∈ unpSet M := infDist_lt_subset_unpSet_of_le_federerReachEdist hNe hClosed
    hReach hy
  have hp_proj : p ∈ metricProjSet M y := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hp_M : p ∈ M := nearestPointProj_mem_of_mem_unpSet hy_unp
  have hcone_eq := federerNormalCone_eq_orthogonal_submanifoldTangentSubspace one_le_two hM hp_M
  have hrange_V : (fderiv ℝ g u₀).range = T := hrange
  have hy_orth : g u₀ - y ∈ (fderiv ℝ g u₀).rangeᗮ := by
    have hmem := sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj
    rw [hcone_eq] at hmem
    rw [hrange_V, hgu₀, show p - y = -(y - p) by abel]
    exact Submodule.neg_mem _ hmem
  have hQ_quad : ∀ z : EuclideanSpace ℝ (Fin k),
      2 * ((τ - r) / τ) * ‖fderiv ℝ g u₀ z‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y‖ ^ 2) u₀ z z ∧
      fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y‖ ^ 2) u₀ z z ≤
        2 * ((τ + r) / τ) * ‖fderiv ℝ g u₀ z‖ ^ 2 := fun z ↦ by
    rw [TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply_eq_inner_shapeOperator hg_at hg_inj hy_orth,
      map_sub, inner_sub_left, real_inner_self_eq_norm_sq,
      TauCeti.inner_fderiv_shapeOperator_apply hg_inj, hgu₀]
    have habs := abs_le.mp (hsff_bound z)
    have h1 : 1 - r / τ = (τ - r) / τ := by field_simp [hτ.ne']
    have h2 : 1 + r / τ = (τ + r) / τ := by field_simp [hτ.ne']
    constructor <;> nlinarith
  let P_T : T →ₗ[ℝ] T :=
    { toFun := fun x ↦ ⟨fderiv ℝ (nearestPointProj M) y x.val,
        fderiv_nearestPointProj_mem_submanifoldTangentSubspace hM hClosed hNe hτ hReach hy x.val⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add _ x₁.val x₂.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.val) }
  have hPT_sym : P_T.IsSymmetric := fun (x₁ x₂ : T) ↦
    isSymmetric_fderiv_nearestPointProj hM hClosed hNe hτ hReach hy x₁.val x₂.val
  let d := Module.finrank ℝ T
  let b_T : OrthonormalBasis (Fin d) ℝ T := hPT_sym.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hPT_sym.eigenvalues rfl
  have hlam_bounds : ∀ i : Fin d, τ / (τ + r) ≤ lam i ∧ lam i ≤ τ / (τ - r) := fun i ↦ by
    let e_i : V := (b_T i : V)
    have hei_T : e_i ∈ T := (b_T i).property
    have hei_norm : ‖e_i‖ = 1 :=
      (Submodule.norm_coe (b_T i)).trans (b_T.orthonormal.1 i)
    have hei_apply : fderiv ℝ (nearestPointProj M) y e_i = lam i • e_i :=
      congrArg Subtype.val (hPT_sym.apply_eigenvectorBasis rfl i)
    let z_i : EuclideanSpace ℝ (Fin k) := fderiv ℝ ũ y e_i
    have hLz_i : fderiv ℝ g u₀ z_i = lam i • e_i := by
      rw [← ContinuousLinearMap.comp_apply, ← hDp_eq, hei_apply]
    have hLz_norm_sq : ‖fderiv ℝ g u₀ z_i‖ ^ 2 = (lam i) ^ 2 := by
      rw [hLz_i, norm_smul, Real.norm_eq_abs, hei_norm, mul_one, sq_abs]
    have hQ_zi : fderiv ℝ (fderiv ℝ fun u' ↦ ‖g u' - y‖ ^ 2) u₀ z_i z_i = 2 * lam i := by
      rw [hDũ_eq e_i z_i, hLz_i, real_inner_smul_right, real_inner_self_eq_norm_sq, hei_norm,
        one_pow, mul_one]
    have hzi_ne : z_i ≠ 0 := by
      intro hz0
      have hei_range : e_i ∈ (fderiv ℝ g u₀).range := by rwa [hrange_V]
      obtain ⟨v, hv⟩ := hei_range
      have hv' : fderiv ℝ g u₀ v = e_i := hv
      have h0 := hDũ_eq e_i v
      rw [show fderiv ℝ ũ y e_i = z_i from rfl, hz0, map_zero, zero_apply,
        hv', real_inner_self_eq_norm_sq, hei_norm] at h0
      linarith
    have hLzi_pos : 0 < ‖fderiv ℝ g u₀ z_i‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hzi_ne (hg_inj (by rw [h0, map_zero])))
    have hqb := hQ_quad z_i
    rw [hQ_zi, hLz_norm_sq] at hqb
    have hlam_sq_pos : 0 < (lam i) ^ 2 := by rwa [← hLz_norm_sq]
    have hlam_pos : 0 < lam i := by
      have hpos_coeff : 0 < (τ - r) / τ := div_pos hτ_sub_pos hτ
      nlinarith [mul_pos hpos_coeff hlam_sq_pos]
    constructor
    · rw [div_le_iff₀ hτ_add_pos]
      have hmul := mul_le_mul_of_nonneg_left hqb.2 hτ.le
      have hrew : τ * (2 * ((τ + r) / τ) * (lam i) ^ 2) = 2 * (lam i * ((τ + r) * lam i)) := by
        field_simp [hτ.ne']
      nlinarith
    · rw [le_div_iff₀ hτ_sub_pos]
      have hmul := mul_le_mul_of_nonneg_left hqb.1 hτ.le
      have hrew : τ * (2 * ((τ - r) / τ) * (lam i) ^ 2) = 2 * (lam i * (lam i * (τ - r))) := by
        field_simp [hτ.ne']
      nlinarith
  let x : T := ⟨h, hh⟩
  have hinner_expand : ⟪h, fderiv ℝ (nearestPointProj M) y h⟫ =
      ∑ i : Fin d, lam i * (b_T.repr x i) ^ 2 := by
    change ⟪x, P_T x⟫ = _
    rw [← b_T.repr.inner_map_map x (P_T x), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hPT_sym.eigenvectorBasis_apply_self_apply rfl x i]
    change lam i * b_T.repr x i * b_T.repr x i = _
    ring
  have hnorm_expand : ‖h‖ ^ 2 = ∑ i : Fin d, (b_T.repr x i) ^ 2 := by
    change ‖x‖ ^ 2 = _
    rw [← b_T.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hinner_expand, hnorm_expand, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hlam_bounds i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hlam_bounds i).2 (sq_nonneg _)⟩

/-- Lower Weingarten quadratic bound on `T_p M`: for `h ∈ T_{\pi_M(y)} M` and
`Metric.infDist y M < τ`,
`(τ / (τ + infDist y M)) * ‖h‖ ^ 2 ≤ ⟪h, fderiv ℝ (nearestPointProj M) y h⟫`. -/
theorem inner_fderiv_nearestPointProj_ge_of_mem_tangent
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) {h : V}
    (hh : h ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)) :
    (τ / (τ + infDist y M)) * ‖h‖ ^ 2 ≤ ⟪h, fderiv ℝ (nearestPointProj M) y h⟫ :=
  (inner_fderiv_nearestPointProj_bounds_of_mem_tangent hM hClosed hNe hτ hReach hy hh).1

/-- Upper Weingarten quadratic bound on `T_p M`: for `h ∈ T_{\pi_M(y)} M` and
`Metric.infDist y M < τ`,
`⟪h, fderiv ℝ (nearestPointProj M) y h⟫ ≤ (τ / (τ - infDist y M)) * ‖h‖ ^ 2`. -/
theorem inner_fderiv_nearestPointProj_le_of_mem_tangent
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) {h : V}
    (hh : h ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)) :
    ⟪h, fderiv ℝ (nearestPointProj M) y h⟫ ≤ (τ / (τ - infDist y M)) * ‖h‖ ^ 2 :=
  (inner_fderiv_nearestPointProj_bounds_of_mem_tangent hM hClosed hNe hτ hReach hy hh).2

/-- Sharp tangent-normal coercivity bound for `id - fderiv ℝ (nearestPointProj M) y`:
decomposing `h = h_T + h_N` along `T_{\pi_M(y)} M ⊕ T_{\pi_M(y)} M^\perp`,
`‖h_N‖ ^ 2 - (r / (τ - r)) * ‖h_T‖ ^ 2 ≤ ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫`. -/
theorem inner_sub_fderiv_nearestPointProj_ge
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) (h : V) :
    let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)
    ‖Tᗮ.starProjection h‖ ^ 2 - (infDist y M / (τ - infDist y M)) * ‖T.starProjection h‖ ^ 2 ≤
      ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫ := by
  intro T
  let hT : V := T.starProjection h
  let hN : V := Tᗮ.starProjection h
  have hhN_eq : hN = h - hT := T.starProjection_orthogonal_val h
  have hh_split : h = hT + hN := by rw [hhN_eq]; abel
  have hhT_mem : hT ∈ T := T.starProjection_apply_mem h
  have hhN_mem : hN ∈ Tᗮ := Tᗮ.starProjection_apply_mem h
  have hDp_hN : fderiv ℝ (nearestPointProj M) y hN = 0 :=
    fderiv_nearestPointProj_apply_of_mem_orthogonal hM hClosed hNe hτ hReach hy hhN_mem
  have hDp_h : fderiv ℝ (nearestPointProj M) y h = fderiv ℝ (nearestPointProj M) y hT := by
    conv_lhs => rw [hh_split]
    rw [map_add, hDp_hN, add_zero]
  have hDp_hT_mem : fderiv ℝ (nearestPointProj M) y hT ∈ T :=
    fderiv_nearestPointProj_mem_submanifoldTangentSubspace hM hClosed hNe hτ hReach hy hT
  have horth1 : ⟪hT, hN⟫ = 0 := hhN_mem hT hhT_mem
  have horth2 : ⟪hN, hT - fderiv ℝ (nearestPointProj M) y hT⟫ = 0 := by
    rw [real_inner_comm]; exact hhN_mem _ (T.sub_mem hhT_mem hDp_hT_mem)
  have hexp : ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫ =
      ‖hT‖ ^ 2 - ⟪hT, fderiv ℝ (nearestPointProj M) y hT⟫ + ‖hN‖ ^ 2 := by
    rw [hDp_h, show h - fderiv ℝ (nearestPointProj M) y hT =
      (hT - fderiv ℝ (nearestPointProj M) y hT) + hN by rw [hh_split]; abel]
    conv_lhs => rw [hh_split]
    rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hle := inner_fderiv_nearestPointProj_le_of_mem_tangent hM hClosed hNe hτ hReach hy hhT_mem
  have hτr_ne : τ - infDist y M ≠ 0 := (sub_pos.mpr hy).ne'
  have halg : 1 - τ / (τ - infDist y M) = -(infDist y M / (τ - infDist y M)) := by
    field_simp [hτr_ne]; ring
  rw [hexp]
  change ‖hN‖ ^ 2 - (infDist y M / (τ - infDist y M)) * ‖hT‖ ^ 2 ≤ _
  linarith [show ‖hT‖ ^ 2 - (τ / (τ - infDist y M)) * ‖hT‖ ^ 2 =
    -(infDist y M / (τ - infDist y M)) * ‖hT‖ ^ 2 by nlinarith [halg]]

/-- Uniform lower quadratic bound for `id - fderiv ℝ (nearestPointProj M) y` on all of `V`:
`-(infDist y M / (τ - infDist y M)) * ‖h‖ ^ 2 ≤ ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫`. -/
theorem neg_div_mul_norm_sq_le_inner_sub_fderiv_nearestPointProj
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) (h : V) :
    -(infDist y M / (τ - infDist y M)) * ‖h‖ ^ 2 ≤
      ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫ := by
  let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)
  have hcoerc := inner_sub_fderiv_nearestPointProj_ge hM hClosed hNe hτ hReach hy h
  have hpyth : ‖h‖ ^ 2 = ‖T.starProjection h‖ ^ 2 + ‖Tᗮ.starProjection h‖ ^ 2 := by
    have hsplit : h = T.starProjection h + Tᗮ.starProjection h := by
      rw [T.starProjection_orthogonal_val]; abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, (Tᗮ.starProjection_apply_mem h) _ (T.starProjection_apply_mem h)]
    ring
  have hc_nonneg : 0 ≤ infDist y M / (τ - infDist y M) :=
    div_nonneg infDist_nonneg (sub_pos.mpr hy).le
  change ‖Tᗮ.starProjection h‖ ^ 2 - (infDist y M / (τ - infDist y M)) * ‖T.starProjection h‖ ^ 2 ≤
    ⟪h, h - fderiv ℝ (nearestPointProj M) y h⟫ at hcoerc
  nlinarith [sq_nonneg ‖Tᗮ.starProjection h‖,
    mul_nonneg hc_nonneg (sq_nonneg ‖Tᗮ.starProjection h‖)]

/-- Operator-norm bound for `fderiv ℝ (Metric.nearestPointProj M) y` on the open `τ`-tube:
`‖fderiv ℝ (nearestPointProj M) y‖ ≤ τ / (τ - infDist y M)`. -/
theorem opNorm_fderiv_nearestPointProj_le
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    ‖fderiv ℝ (nearestPointProj M) y‖ ≤ τ / (τ - infDist y M) := by
  have hC_pos : 0 < τ / (τ - infDist y M) := div_pos hτ (sub_pos.mpr hy)
  have hsym := isSymmetric_fderiv_nearestPointProj hM hClosed hNe hτ hReach hy
  have hmax : max (-(0 : ℝ)) (τ / (τ - infDist y M)) = τ / (τ - infDist y M) := by
    rw [neg_zero, max_eq_right hC_pos.le]
  rw [← hmax]
  refine opNorm_le_of_isSymmetric_inner_bounds hsym hC_pos.le fun v ↦ ?_
  let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)
  let vT := T.starProjection v
  let vN := Tᗮ.starProjection v
  have hv_split : v = vT + vN := by dsimp [vT, vN]; rw [T.starProjection_orthogonal_val]; abel
  have hvT_mem : vT ∈ T := T.starProjection_apply_mem v
  have hvN_mem : vN ∈ Tᗮ := Tᗮ.starProjection_apply_mem v
  have hDp_vN : fderiv ℝ (nearestPointProj M) y vN = 0 :=
    fderiv_nearestPointProj_apply_of_mem_orthogonal hM hClosed hNe hτ hReach hy hvN_mem
  have hDp_vT_mem : fderiv ℝ (nearestPointProj M) y vT ∈ T :=
    fderiv_nearestPointProj_mem_submanifoldTangentSubspace hM hClosed hNe hτ hReach hy vT
  have hinner_eq : ⟪v, fderiv ℝ (nearestPointProj M) y v⟫ =
      ⟪vT, fderiv ℝ (nearestPointProj M) y vT⟫ := by
    conv_lhs => rw [hv_split]
    rw [map_add, hDp_vN, add_zero, inner_add_left]
    have horth : ⟪vN, fderiv ℝ (nearestPointProj M) y vT⟫ = 0 := by
      rw [real_inner_comm]; exact hvN_mem _ hDp_vT_mem
    rw [horth, add_zero]
  have hpyth : ‖vT‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have : ‖v‖ ^ 2 = ‖vT‖ ^ 2 + ‖vN‖ ^ 2 := by
      conv_lhs => rw [hv_split]
      rw [norm_add_sq_real, hvN_mem vT hvT_mem]; ring
    nlinarith [sq_nonneg ‖vN‖]
  have hbT := inner_fderiv_nearestPointProj_bounds_of_mem_tangent hM hClosed hNe hτ hReach hy
    hvT_mem
  have hlow_pos : 0 ≤ (τ / (τ + infDist y M)) * ‖vT‖ ^ 2 :=
    mul_nonneg (div_nonneg hτ.le (by linarith [infDist_nonneg (x := y) (s := M)])) (sq_nonneg _)
  rw [hinner_eq, zero_mul]
  exact ⟨hlow_pos.trans hbT.1, hbT.2.trans (mul_le_mul_of_nonneg_left hpyth hC_pos.le)⟩

/-- Operator-norm bound for `fderiv ℝ (Metric.nearestPointProj M) y - id` on the open `τ`-tube:
`‖fderiv ℝ (nearestPointProj M) y - id‖ ≤ max 1 (infDist y M / (τ - infDist y M))`. -/
theorem opNorm_fderiv_nearestPointProj_sub_id_le
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M < τ) :
    ‖fderiv ℝ (nearestPointProj M) y - ContinuousLinearMap.id ℝ V‖ ≤
      max 1 (infDist y M / (τ - infDist y M)) := by
  let S := fderiv ℝ (nearestPointProj M) y - ContinuousLinearMap.id ℝ V
  have hsym_Dp := isSymmetric_fderiv_nearestPointProj hM hClosed hNe hτ hReach hy
  have hsym_S : LinearMap.IsSymmetric (S : V →ₗ[ℝ] V) := fun u v ↦ by
    simp only [S, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
      ContinuousLinearMap.coe_id, LinearMap.id_coe, id_eq, inner_sub_left, inner_sub_right]
    linarith [hsym_Dp u v]
  have hc_nonneg : 0 ≤ infDist y M / (τ - infDist y M) :=
    div_nonneg infDist_nonneg (sub_pos.mpr hy).le
  have hab : (-1 : ℝ) ≤ infDist y M / (τ - infDist y M) := by linarith
  have hmax : max (-(-1 : ℝ)) (infDist y M / (τ - infDist y M)) =
      max 1 (infDist y M / (τ - infDist y M)) := by ring_nf
  rw [← hmax]
  refine opNorm_le_of_isSymmetric_inner_bounds hsym_S hab fun v ↦ ?_
  have hupper_from_coerc := neg_div_mul_norm_sq_le_inner_sub_fderiv_nearestPointProj hM hClosed
    hNe hτ hReach hy v
  have hSv_eq : ⟪v, S v⟫ = -⟪v, v - fderiv ℝ (nearestPointProj M) y v⟫ := by
    simp only [S, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply]
    rw [show fderiv ℝ (nearestPointProj M) y v - v = -(v - fderiv ℝ (nearestPointProj M) y v) by
      abel, inner_neg_right]
  let T : Submodule ℝ V := Manifold.submanifoldTangentSubspace 𝓘(ℝ, V) M (nearestPointProj M y)
  let vT := T.starProjection v
  let vN := Tᗮ.starProjection v
  have hv_split : v = vT + vN := by dsimp [vT, vN]; rw [T.starProjection_orthogonal_val]; abel
  have hvT_mem : vT ∈ T := T.starProjection_apply_mem v
  have hvN_mem : vN ∈ Tᗮ := Tᗮ.starProjection_apply_mem v
  have hDp_vN : fderiv ℝ (nearestPointProj M) y vN = 0 :=
    fderiv_nearestPointProj_apply_of_mem_orthogonal hM hClosed hNe hτ hReach hy hvN_mem
  have hDp_vT_mem : fderiv ℝ (nearestPointProj M) y vT ∈ T :=
    fderiv_nearestPointProj_mem_submanifoldTangentSubspace hM hClosed hNe hτ hReach hy vT
  have hDp_nonneg : 0 ≤ ⟪v, fderiv ℝ (nearestPointProj M) y v⟫ := by
    have hinner_eq : ⟪v, fderiv ℝ (nearestPointProj M) y v⟫ =
        ⟪vT, fderiv ℝ (nearestPointProj M) y vT⟫ := by
      conv_lhs => rw [hv_split]
      rw [map_add, hDp_vN, add_zero, inner_add_left]
      have horth : ⟪vN, fderiv ℝ (nearestPointProj M) y vT⟫ = 0 := by
        rw [real_inner_comm]; exact hvN_mem _ hDp_vT_mem
      rw [horth, add_zero]
    rw [hinner_eq]
    exact (mul_nonneg (div_nonneg hτ.le (by linarith [infDist_nonneg (x := y) (s := M)]))
      (sq_nonneg _)).trans
      (inner_fderiv_nearestPointProj_ge_of_mem_tangent hM hClosed hNe hτ hReach hy hvT_mem)
  have hlow : (-1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, S v⟫ := by
    simp only [S, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  exact ⟨hlow, by linarith [hSv_eq, hupper_from_coerc]⟩

/-- On the half-reach tube `Metric.infDist y M ≤ τ / 2`, the complementary projection derivative
`fderiv ℝ (Metric.nearestPointProj M) y - id` is a contraction (`‖Dp(y) - I‖ ≤ 1`). -/
theorem opNorm_fderiv_nearestPointProj_sub_id_le_one
    {M : Set V} {k : ℕ} {τ : ℝ}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) 2 k M)
    (hClosed : IsClosed M) (hNe : M.Nonempty) (hτ : 0 < τ)
    (hReach : ENNReal.ofReal τ ≤ federerReachEdist M)
    {y : V} (hy : infDist y M ≤ τ / 2) :
    ‖fderiv ℝ (nearestPointProj M) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 := by
  have hy_lt : infDist y M < τ := hy.trans_lt (half_lt_self hτ)
  have hbound := opNorm_fderiv_nearestPointProj_sub_id_le hM hClosed hNe hτ hReach hy_lt
  have hdiv_le : infDist y M / (τ - infDist y M) ≤ 1 :=
    (div_le_one (sub_pos.mpr hy_lt)).mpr (by linarith)
  exact hbound.trans (max_le le_rfl hdiv_le)

end SpectralBounds

/-! ### Canonical geometric witnesses: affine subspaces and spheres -/

section Witnesses

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every affine subspace `A ⊆ V` of a finite-dimensional real inner product space is a `C^r`
embedded submanifold of dimension `Module.finrank ℝ A.direction` for every `r : ℕ∞ω`. -/
theorem isEmbeddedSubmanifold_affineSubspace (r : ℕ∞ω) (A : AffineSubspace ℝ V) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r (Module.finrank ℝ A.direction) (A : Set V) := by
  let K : Submodule ℝ V := A.direction
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := K) (G := Kᗮ) rfl
    (Submodule.finrank_add_finrank_orthogonal K) fun p₀ hp₀ ↦ ?_
  let φ : V ≃ₜ (K × Kᗮ) :=
    { toFun := fun z ↦ (K.orthogonalProjectionOnto (z - p₀), Kᗮ.orthogonalProjectionOnto (z - p₀))
      invFun := fun q ↦ p₀ + (q.1 : V) + (q.2 : V)
      left_inv := fun z ↦ by
        simp only [Submodule.coe_orthogonalProjectionOnto_apply,
          K.starProjection_orthogonal_val]
        abel
      right_inv := fun q ↦ by
        have hsub : p₀ + (q.1 : V) + (q.2 : V) - p₀ = (q.1 : V) + (q.2 : V) := by abel
        apply Prod.ext
        · dsimp only
          rw [hsub, map_add, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr q.2.property,
              add_zero]
          exact Subtype.ext (by
            rw [Submodule.coe_orthogonalProjectionOnto_apply,
              Submodule.starProjection_eq_self_iff.mpr q.1.property])
        · dsimp only
          rw [hsub, map_add]
          have hq1_orth : (q.1 : V) ∈ Kᗮᗮ := by
            rw [Submodule.orthogonal_orthogonal]; exact q.1.property
          rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hq1_orth, zero_add]
          exact Subtype.ext (by
            rw [Submodule.coe_orthogonalProjectionOnto_apply,
              Submodule.starProjection_eq_self_iff.mpr q.2.property])
      continuous_toFun :=
        (K.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)).prodMk
          (Kᗮ.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))
      continuous_invFun :=
        (continuous_const.add continuous_subtypeVal.fst').add continuous_subtypeVal.snd' }
  have hφ_cd : ContDiff ℝ r φ :=
    (K.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
      (Kᗮ.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const))
  have hφ_symm_cd : ContDiff ℝ r φ.symm :=
    (contDiff_const.add (K.subtypeL.contDiff.comp contDiff_fst)).add
      (Kᗮ.subtypeL.contDiff.comp contDiff_snd)
  refine ⟨φ.toOpenPartialHomeomorph, mem_univ p₀, ?_,
    contMDiffOn_iff_contDiffOn.mpr hφ_cd.contDiffOn,
    contMDiffOn_iff_contDiffOn.mpr hφ_symm_cd.contDiffOn⟩
  refine TauCeti.isSliceChart_iff.mpr fun z _ ↦ ?_
  change z ∈ (A : Set V) ↔
    (K.orthogonalProjectionOnto (z - p₀), Kᗮ.orthogonalProjectionOnto (z - p₀)) ∈
      Set.univ ×ˢ ({0} : Set Kᗮ)
  simp only [mem_prod, mem_univ, mem_singleton_iff, true_and,
    Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀, vsub_eq_sub]

/-- For every nonempty affine subspace `A ⊆ V` of a finite-dimensional real inner product space,
`Metric.nearestPointProj (A : Set V)` is `C^1` on `Set.univ`. -/
theorem contDiffOn_nearestPointProj_affineSubspace (A : AffineSubspace ℝ V)
    (hA : (A : Set V).Nonempty) :
    ContDiffOn ℝ 1 (nearestPointProj (A : Set V)) Set.univ := by
  intro y _
  set τ : ℝ := infDist y (A : Set V) + 1
  have hτ : 0 < τ := by linarith [infDist_nonneg (x := y) (s := (A : Set V))]
  have hReach : ENNReal.ofReal τ ≤ federerReachEdist (A : Set V) := by
    rw [federerReachEdist_affineSubspace]; exact le_top
  exact (contDiffAt_nearestPointProj_of_isEmbeddedSubmanifold
    (isEmbeddedSubmanifold_affineSubspace 2 A) A.isClosed_of_finiteDimensional hA hτ hReach
    (by dsimp [τ]; linarith)).contDiffWithinAt

/-- Every Euclidean sphere `Metric.sphere c R` (`R > 0`) in a nontrivial finite-dimensional real
inner product space `V` is a `C^r` embedded submanifold of codimension `1` for every `r : ℕ∞ω`. -/
theorem isEmbeddedSubmanifold_sphere [Nontrivial V] (r : ℕ∞ω) (c : V) {R : ℝ} (hR : 0 < R) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) r (Module.finrank ℝ V - 1) (sphere c R) := by
  have hM_top : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, V) ⊤ (Module.finrank ℝ V - 1) (sphere c R) := by
    let f : V → ℝ := fun x ↦ ⟪x - c, x - c⟫
    have hf_eq : ∀ x : V, f x = ‖x - c‖ ^ 2 := fun x ↦ real_inner_self_eq_norm_sq (x - c)
    have hset : sphere c R = f ⁻¹' {R ^ 2} := by
      ext x
      simp only [mem_sphere, dist_eq_norm, mem_preimage, mem_singleton_iff, hf_eq]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩
    have hf_cd : ContDiff ℝ ⊤ f :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V)).contDiff.comp
        ((contDiff_id.sub contDiff_const).prodMk (contDiff_id.sub contDiff_const))
    have hf_md : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ⊤ f := contMDiff_iff_contDiff.mpr hf_cd
    have hc_int : (𝓘(ℝ, ℝ)).IsInteriorPoint (R ^ 2) := by
      simp [ModelWithCorners.IsInteriorPoint]
    have hreg : TauCeti.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f (R ^ 2) := by
      rw [TauCeti.isRegularValue_iff]
      intro x hx
      rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
      have hx_sq : ‖x - c‖ ^ 2 = R ^ 2 := by rw [← hf_eq x, hx]
      have hxc_ne : R ^ 2 ≠ 0 := (sq_pos_of_pos hR).ne'
      have hf_fun : f = fun z : V ↦ ‖z - c‖ ^ 2 := funext hf_eq
      have hfderiv := TauCeti.fderiv_norm_sq_sub_comp (a := c) (differentiableAt_id (x := x))
      change fderiv ℝ (fun z : V ↦ ‖z - c‖ ^ 2) x = _ at hfderiv
      rw [← hf_fun] at hfderiv
      intro s
      let v : V := (s / (2 * R ^ 2)) • (x - c)
      refine ⟨v, ?_⟩
      rw [hfderiv, id_eq, two_nsmul, add_apply,
        ContinuousLinearMap.comp_apply, (hasFDerivAt_id x).fderiv,
        ContinuousLinearMap.id_apply, innerSL_apply_apply]
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx_sq]
      field_simp [hxc_ne]
      ring
    have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ V := by
      rw [Module.finrank_self]; exact Module.finrank_pos
    rw [hset, show Module.finrank ℝ V - 1 = Module.finrank ℝ V - Module.finrank ℝ ℝ by
      rw [Module.finrank_self]]
    exact Manifold.isEmbeddedSubmanifold_preimage_regularValue (by simp) hf_md hc_int hreg hdim
  exact Manifold.isEmbeddedSubmanifold_mono_regularity le_top hM_top

/-- For every sphere `Metric.sphere c R` (`R > 0`) in a nontrivial finite-dimensional real inner
product space `V`, `Metric.nearestPointProj (Metric.sphere c R)` is `C^1` on the open tubular
neighborhood `{y : V | Metric.infDist y (Metric.sphere c R) < R}`. -/
theorem contDiffOn_nearestPointProj_sphere [Nontrivial V] (c : V) {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (nearestPointProj (sphere c R)) {y : V | infDist y (sphere c R) < R} := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hne : (sphere c R).Nonempty := ⟨c + R • (‖w‖⁻¹ • w), by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), mul_one]⟩
  have hReach : ENNReal.ofReal R ≤ federerReachEdist (sphere c R) := by
    rw [federerReachEdist_sphere c hR]
  exact contDiffOn_nearestPointProj_of_isEmbeddedSubmanifold
    (isEmbeddedSubmanifold_sphere 2 c hR) isClosed_sphere hne hR hReach

end Witnesses

end Metric

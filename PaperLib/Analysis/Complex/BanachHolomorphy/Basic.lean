module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic Mappings and Homogeneous Polynomial Expansions on Complex Banach Spaces

Infinite-dimensional complex analysis for mappings $F : X \to Y$ from an arbitrary complex normed
space $X$ into a complex Banach space $Y$. Starting from mixed-derivative Cauchy bounds on
finite-dimensional polydiscs and Osgood smoothness of finite-dimensional complex slices, we prove
the Hartogs–Mujica analyticity theorem equating complex Fréchet differentiability on open domains
with complex analyticity, develop the homogeneous Taylor polynomials
$P_s(F)(z) = (s!)^{-1} D^s F(0)(z, \dots, z)$ with global unconditional convergence on open balls
$B_X(0, R)$, Cauchy's homogeneous estimates, geometric majorant and remainder bounds, and uniform
convergence on concentric subballs $B_X(0, rR)$, establish nonemptiness and convexity of the
Hahn–Banach unit norming set $T(x) \subseteq X^*$, and prove that every positive-degree scalar
$m$-homogeneous polynomial on a complex normed space of dimension greater than $1$ vanishes at some
unit vector on the sphere $\partial B_X(0, 1)$.

## Main declarations

- `Complex.analyticOnNhd_iff_differentiableOn_of_completeSpace`,
  `Differentiable.analyticAt_of_completeSpace`, `Differentiable.analyticOnNhd_of_completeSpace`,
  `Differentiable.contDiff_of_completeSpace`.
- `Complex.homogeneousTerm`, `Complex.homogeneousTerm_smul`,
  `ContinuousLinearMap.map_homogeneousTerm`, `Complex.homogeneousTerm_pi_apply`,
  `Complex.inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm`.
- `Complex.hasSum_homogeneousTerm_on_ball`, `Complex.tsum_homogeneousTerm_eq_on_ball`,
  `Complex.norm_homogeneousTerm_le_of_norm_le`, `Complex.summable_norm_homogeneousTerm_on_ball`,
  `Complex.tsum_norm_homogeneousTerm_le`, `Complex.norm_sub_sum_homogeneousTerm_le`,
  `Complex.tendstoUniformlyOn_sum_homogeneousTerm`,
  `Complex.hasSum_homogeneousTerm_of_differentiable`,
  `Complex.homogeneousTerm_eq_zero_of_differentiable_of_norm_le`.
- `Complex.unitNormingSet`, `Complex.unitNormingSet_nonempty`, `Complex.convex_unitNormingSet`,
  `Complex.exists_mem_sphere_multilinear_diag_eq_zero`,
  `Complex.exists_mem_sphere_homogeneousTerm_eq_zero`.

## References

* Vasudevarao Allu, Raju Biswas, Rajib Mandal, Hiroshi Yanagihara, *Bohr phenomenon for certain
  integral operators and transforms in complex Banach spaces*, arXiv:2603.16369 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

/-! ### Local composition helpers and finite-dimensional polydisc Cauchy bounds -/

section PolydiscAndHartogs

private lemma iteratedFDeriv_comp_clm_right_of_contDiffAt
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g : G →L[ℂ] E) {f : E → F} {n : WithTop ℕ∞} {x : G}
    (hf : ContDiffAt ℂ n f (g x)) {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℂ i (f ∘ g) x =
      (iteratedFDeriv ℂ i f (g x)).compContinuousLinearMap fun _ ↦ g := by
  rcases hf.contDiffOn hi (by simp) with ⟨u, hu, hfu⟩
  rcases _root_.mem_nhds_iff.mp hu with ⟨U, hUu, hUopen, hxU⟩
  have hfU : ContDiffOn ℂ i f U := hfu.mono hUu
  have hpreOpen : IsOpen (g ⁻¹' U) := hUopen.preimage g.continuous
  have hxpre : x ∈ g ⁻¹' U := hxU
  rw [← iteratedFDerivWithin_of_isOpen i hpreOpen hxpre,
    ← iteratedFDerivWithin_of_isOpen i hUopen hxU]
  exact g.iteratedFDerivWithin_comp_right hfU hUopen.uniqueDiffOn hpreOpen.uniqueDiffOn hxU le_rfl

namespace Complex

/-- Mixed-derivative Cauchy estimate on a finite-dimensional polydisc: if `G : (Fin m → ℂ) → Y`
is complex differentiable on `{t | ∀ i, ‖t i‖ < ρ}` with `1 < ρ` and satisfies `‖G t‖ ≤ M` on
the closed unit polydisc `{t | ∀ i, ‖t i‖ ≤ 1}`, then its `m`-th iterated Fréchet derivative at `0`
evaluated along the standard basis vectors has norm at most `M`. -/
theorem norm_iteratedFDeriv_basis_le_of_polydisc
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (m : ℕ) {ρ M : ℝ} (hρ : 1 < ρ) {G : (Fin m → ℂ) → Y}
    (hd : DifferentiableOn ℂ G {t | ∀ i, ‖t i‖ < ρ})
    (hb : ∀ t : Fin m → ℂ, (∀ i, ‖t i‖ ≤ 1) → ‖G t‖ ≤ M) :
    ‖iteratedFDeriv ℂ m G 0 (fun i : Fin m ↦ Pi.single i (1 : ℂ))‖ ≤ M := by
  induction m with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    exact hb 0 (fun i ↦ Fin.elim0 i)
  | succ m ih =>
    let P : Set (Fin (m + 1) → ℂ) := {t | ∀ i, ‖t i‖ < ρ}
    have hPopen : IsOpen P := by
      have hPeq : P = ⋂ i : Fin (m + 1), (fun t : Fin (m + 1) → ℂ ↦ t i) ⁻¹' Metric.ball 0 ρ := by
        ext t; simp [P]
      rw [hPeq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_ball.preimage (continuous_apply i)
    have hGsmooth : ContDiffOn ℂ ⊤ G P := hd.contDiffOn_of_finiteDimensional hPopen
    let e_all : Fin (m + 1) → (Fin (m + 1) → ℂ) := fun i ↦ Pi.single i (1 : ℂ)
    let w_tail : Fin m → (Fin (m + 1) → ℂ) := Fin.tail e_all
    let ι₀ : ℂ →L[ℂ] (Fin (m + 1) → ℂ) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single (0 : Fin (m + 1)) (1 : ℂ))
    have hι₀_apply : ∀ ζ : ℂ, ι₀ ζ = Fin.cons ζ (0 : Fin m → ℂ) := fun ζ ↦ by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ι₀]
    let ev_tail : ((Fin (m + 1) → ℂ) [×m]→L[ℂ] Y) →L[ℂ] Y :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin m ↦ Fin (m + 1) → ℂ) Y w_tail
    let g : ℂ → Y := fun ζ ↦ ev_tail (iteratedFDeriv ℂ m G (ι₀ ζ))
    have hmemP : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ, ι₀ ζ ∈ P := fun ζ hζ i ↦ by
      rw [hι₀_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [mem_ball_zero_iff] using hζ
      · simp; linarith
    have hg_hasDeriv : ∀ ζ ∈ Metric.ball (0 : ℂ) ρ,
        HasDerivAt g (ev_tail (fderiv ℂ (iteratedFDeriv ℂ m G) (ι₀ ζ) (ι₀ 1))) ζ := by
      intro ζ hζ
      have hc : ContDiffAt ℂ ⊤ G (ι₀ ζ) :=
        hGsmooth.contDiffAt (hPopen.mem_nhds (hmemP ζ hζ))
      have hd_iter : DifferentiableAt ℂ (iteratedFDeriv ℂ m G) (ι₀ ζ) :=
        hc.differentiableAt_iteratedFDeriv (by simp)
      have h1 : HasDerivAt (fun z : ℂ ↦ ι₀ z) (ι₀ 1) ζ := by
        simpa using ι₀.hasFDerivAt.hasDerivAt
      exact ev_tail.hasFDerivAt.comp_hasDerivAt ζ
        (hd_iter.hasFDerivAt.comp_hasDerivAt ζ h1)
    have hg_diff_ρ : DifferentiableOn ℂ g (Metric.ball 0 ρ) := fun ζ hζ ↦
      (hg_hasDeriv ζ hζ).differentiableAt.differentiableWithinAt
    have hg_diffCont : DiffContOnCl ℂ g (Metric.ball 0 1) :=
      (hg_diff_ρ.mono (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact closedBall_subset_ball hρ))
        |>.diffContOnCl
    have hg_deriv0 : deriv g 0 = iteratedFDeriv ℂ (m + 1) G 0 e_all := by
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := mem_ball_self (zero_lt_one.trans hρ)
      rw [(hg_hasDeriv 0 h0).deriv]
      simp only [map_zero, ev_tail, ContinuousMultilinearMap.apply_apply, ι₀,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      rw [iteratedFDeriv_succ_apply_left]
    have hg_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖g ζ‖ ≤ M := by
      intro ζ hζ
      have hζnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      let J : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
        ContinuousLinearMap.pi fun i ↦
          Fin.cases (0 : (Fin m → ℂ) →L[ℂ] ℂ) (fun j ↦ ContinuousLinearMap.proj j) i
      have hJ_apply : ∀ s : Fin m → ℂ, J s = Fin.cons 0 s := fun s ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [J]
      have hJ_single : ∀ j : Fin m, J (Pi.single j 1) = w_tail j := fun j ↦ by
        ext i
        rw [hJ_apply]
        refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp [w_tail, e_all, Fin.tail]
        · simp [w_tail, e_all, Fin.tail, Pi.single_apply]
      let Gζ : (Fin m → ℂ) → Y := fun s ↦ G (ι₀ ζ + J s)
      have hcons_eq : ∀ s : Fin m → ℂ, ι₀ ζ + J s = Fin.cons ζ s := fun s ↦ by
        ext i; rw [Pi.add_apply, hι₀_apply, hJ_apply]
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      have hGζ_diff : DifferentiableOn ℂ Gζ {s | ∀ j, ‖s j‖ < ρ} := by
        refine hd.comp ((differentiable_const (ι₀ ζ)).add J.differentiable).differentiableOn ?_
        intro s hs i
        dsimp only
        rw [hcons_eq]
        refine Fin.cases ?_ (fun j ↦ hs j) i
        simp [hζnorm, hρ]
      have hGζ_bound : ∀ s : Fin m → ℂ, (∀ j, ‖s j‖ ≤ 1) → ‖Gζ s‖ ≤ M := by
        intro s hs
        refine hb (ι₀ ζ + J s) fun i ↦ ?_
        rw [hcons_eq]
        refine Fin.cases ?_ (fun j ↦ hs j) i
        simp [hζnorm]
      have hcζ : ContDiffAt ℂ ⊤ (fun x ↦ G (ι₀ ζ + x)) (J 0) := by
        have hmem : ι₀ ζ + J 0 ∈ P := by
          rw [map_zero, add_zero]
          exact hmemP ζ (mem_ball_zero_iff.mpr (hζnorm.trans_lt hρ))
        exact (hGsmooth.contDiffAt (hPopen.mem_nhds hmem)).comp (J 0)
          (contDiff_const.add contDiff_id).contDiffAt
      have hGζ_deriv : iteratedFDeriv ℂ m Gζ 0 (fun j : Fin m ↦ Pi.single j (1 : ℂ)) = g ζ := by
        have hcomp := iteratedFDeriv_comp_clm_right_of_contDiffAt J hcζ (i := m) le_top
        have h1 := DFunLike.congr_fun hcomp (fun j : Fin m ↦ Pi.single j (1 : ℂ))
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
          iteratedFDeriv_comp_add_left, add_zero, hJ_single] at h1
        exact h1
      rw [← hGζ_deriv]
      exact ih hGζ_diff hGζ_bound
    have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
      hg_diffCont hg_sphere
    simpa [hg_deriv0, div_one] using hbound

end Complex

section HartogsMujica

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

private noncomputable def finiteSliceLin {k : ℕ} (v : Fin k → X) : (Fin k → ℂ) →L[ℂ] X :=
  ∑ i : Fin k, (ContinuousLinearMap.proj i).smulRight (v i)

private lemma finiteSliceLin_apply {k : ℕ} (v : Fin k → X) (t : Fin k → ℂ) :
    finiteSliceLin v t = ∑ i : Fin k, t i • v i := by
  simp [finiteSliceLin]

private lemma contDiffAt_finiteSlice {F : X → Y} {x₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ)) {k : ℕ} (v : Fin k → X) :
    ContDiffAt ℂ ⊤ (fun t : Fin k → ℂ ↦ F (x₀ + finiteSliceLin v t)) 0 := by
  let U : Set (Fin k → ℂ) := (fun t : Fin k → ℂ ↦ x₀ + finiteSliceLin v t) ⁻¹' Metric.ball x₀ δ
  have hUopen : IsOpen U :=
    isOpen_ball.preimage (continuous_const.add (finiteSliceLin v).continuous)
  have h0U : (0 : Fin k → ℂ) ∈ U := by simp [U, mem_ball_self hδ]
  have hdiffU : DifferentiableOn ℂ (fun t : Fin k → ℂ ↦ F (x₀ + finiteSliceLin v t)) U :=
    hFball.comp ((differentiable_const x₀).add (finiteSliceLin v).differentiable).differentiableOn
      (mapsTo_preimage _ _)
  exact (hdiffU.contDiffOn_of_finiteDimensional hUopen).contDiffAt (hUopen.mem_nhds h0U)

private noncomputable def finiteSliceRaw (F : X → Y) (x₀ : X) (k : ℕ) (v : Fin k → X) : Y :=
  iteratedFDeriv ℂ k (fun t : Fin k → ℂ ↦ F (x₀ + finiteSliceLin v t)) 0
    (fun i : Fin k ↦ Pi.single i (1 : ℂ))

private lemma finiteSliceRaw_update_smul {F : X → Y} {x₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ)) (k : ℕ) (v : Fin k → X) (i₀ : Fin k)
    (c : ℂ) (x₁ : X) :
    finiteSliceRaw F x₀ k (Function.update v i₀ (c • x₁)) =
      c • finiteSliceRaw F x₀ k (Function.update v i₀ x₁) := by
  let e_std : Fin k → (Fin k → ℂ) := fun i ↦ Pi.single i (1 : ℂ)
  let v₁ := Function.update v i₀ x₁
  let vc := Function.update v i₀ (c • x₁)
  let Sc : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun j ↦
      if j = i₀ then c • ContinuousLinearMap.proj j else ContinuousLinearMap.proj j
  have hH_eq : (fun t ↦ F (x₀ + finiteSliceLin vc t)) =
      (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) ∘ Sc := by
    ext t
    simp only [Function.comp_apply, finiteSliceLin_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simp [Sc, vc, v₁, smul_smul, mul_comm]
    · simp [Sc, vc, v₁, hj]
  have hSc_std : (fun j : Fin k ↦ Sc (e_std j)) =
      Function.update e_std i₀ (c • e_std i₀) := by
    ext j m
    by_cases hj : j = i₀
    · subst hj; by_cases hm : m = j <;> simp [Sc, e_std, hm]
    · by_cases hm : m = i₀
      · subst hm; simp [Sc, e_std, hj]
      · simp [Sc, e_std, hj, hm]
  have hc0 : ContDiffAt ℂ ⊤ (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) (Sc 0) := by
    simpa only [map_zero] using contDiffAt_finiteSlice hδ hFball v₁
  have h1 := DFunLike.congr_fun
    (iteratedFDeriv_comp_clm_right_of_contDiffAt Sc hc0 (i := k) le_top) e_std
  change iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin vc t)) 0 e_std =
    c • iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) 0 e_std
  rw [hH_eq, h1, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hSc_std,
    (iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) 0).map_update_smul,
    Function.update_eq_self]

private lemma finiteSliceRaw_update_add {F : X → Y} {x₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ)) (k : ℕ) (v : Fin k → X) (i₀ : Fin k)
    (x₁ x₂ : X) :
    finiteSliceRaw F x₀ k (Function.update v i₀ (x₁ + x₂)) =
      finiteSliceRaw F x₀ k (Function.update v i₀ x₁) +
        finiteSliceRaw F x₀ k (Function.update v i₀ x₂) := by
  let e_std : Fin k → (Fin k → ℂ) := fun i ↦ Pi.single i (1 : ℂ)
  let v₁ := Function.update v i₀ x₁
  let v₂ := Function.update v i₀ x₂
  let v₁₂ := Function.update v i₀ (x₁ + x₂)
  let Φ : ((Fin k → ℂ) × ℂ) →L[ℂ] X :=
    (finiteSliceLin v₁).comp (ContinuousLinearMap.fst ℂ (Fin k → ℂ) ℂ) +
      (ContinuousLinearMap.snd ℂ (Fin k → ℂ) ℂ).smulRight x₂
  let Ψ : ((Fin k → ℂ) × ℂ) → Y := fun p ↦ F (x₀ + Φ p)
  have hΨ_smooth : ContDiffAt ℂ ⊤ Ψ 0 := by
    let U : Set ((Fin k → ℂ) × ℂ) := (fun p ↦ x₀ + Φ p) ⁻¹' Metric.ball x₀ δ
    have hUopen : IsOpen U := isOpen_ball.preimage (continuous_const.add Φ.continuous)
    have h0U : (0 : (Fin k → ℂ) × ℂ) ∈ U := by simp [U, mem_ball_self hδ]
    have hdiffU : DifferentiableOn ℂ Ψ U :=
      hFball.comp ((differentiable_const x₀).add Φ.differentiable).differentiableOn
        (mapsTo_preimage _ _)
    exact (hdiffU.contDiffOn_of_finiteDimensional hUopen).contDiffAt (hUopen.mem_nhds h0U)
  let B₁ : (Fin k → ℂ) →L[ℂ] ((Fin k → ℂ) × ℂ) :=
    (ContinuousLinearMap.id ℂ (Fin k → ℂ)).prod 0
  let π_drop : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ if j = i₀ then 0 else ContinuousLinearMap.proj j
  let B₂ : (Fin k → ℂ) →L[ℂ] ((Fin k → ℂ) × ℂ) :=
    π_drop.prod (ContinuousLinearMap.proj i₀)
  let B₁₂ : (Fin k → ℂ) →L[ℂ] ((Fin k → ℂ) × ℂ) :=
    (ContinuousLinearMap.id ℂ (Fin k → ℂ)).prod (ContinuousLinearMap.proj i₀)
  have hΨ₁ : (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) = Ψ ∘ B₁ := by
    ext t; simp [Ψ, Φ, B₁]
  have hΨ₂ : (fun t ↦ F (x₀ + finiteSliceLin v₂ t)) = Ψ ∘ B₂ := by
    ext t
    change F (x₀ + finiteSliceLin v₂ t) = F (x₀ + (finiteSliceLin v₁ (π_drop t) + t i₀ • x₂))
    congr 2
    rw [finiteSliceLin_apply, finiteSliceLin_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    have herase : ∑ x ∈ Finset.univ.erase i₀, t x • v₂ x =
        ∑ x ∈ Finset.univ.erase i₀, π_drop t x • v₁ x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [π_drop, v₁, v₂, Finset.ne_of_mem_erase hj]
    have hi₀ : π_drop t i₀ • v₁ i₀ = 0 := by simp [π_drop]
    rw [herase, hi₀, add_zero]
    simp [v₂]
  have hΨ₁₂ : (fun t ↦ F (x₀ + finiteSliceLin v₁₂ t)) = Ψ ∘ B₁₂ := by
    ext t
    change F (x₀ + finiteSliceLin v₁₂ t) = F (x₀ + (finiteSliceLin v₁ t + t i₀ • x₂))
    congr 2
    rw [finiteSliceLin_apply, finiteSliceLin_apply,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
      ← Finset.sum_erase_add Finset.univ (fun i ↦ t i • v₁ i) (Finset.mem_univ i₀)]
    have herase : ∑ x ∈ Finset.univ.erase i₀, t x • v₁₂ x =
        ∑ x ∈ Finset.univ.erase i₀, t x • v₁ x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [v₁₂, v₁, Finset.ne_of_mem_erase hj]
    rw [herase]
    simp only [v₁₂, v₁, Function.update_self, smul_add]
    abel
  let w₀ : Fin k → ((Fin k → ℂ) × ℂ) := fun j ↦ (e_std j, 0)
  have hB₁_vec : (fun j ↦ B₁ (e_std j)) = Function.update w₀ i₀ (e_std i₀, 0) := by
    funext j; refine Prod.ext ?_ ?_ <;> by_cases hj : j = i₀ <;> simp [B₁, w₀, hj]
  have hB₂_vec : (fun j ↦ B₂ (e_std j)) = Function.update w₀ i₀ (0, 1) := by
    funext j; refine Prod.ext ?_ ?_
    · ext m
      by_cases hj : j = i₀
      · subst hj; by_cases hm : m = j <;> simp [B₂, π_drop, w₀, e_std, hm]
      · by_cases hm : m = i₀
        · subst hm; simp [B₂, π_drop, w₀, e_std, hj]
        · simp [B₂, π_drop, w₀, hj, hm]
    · by_cases hj : j = i₀
      · subst hj; simp [B₂, w₀, e_std]
      · simp [B₂, w₀, e_std, hj]
  have hB₁₂_vec : (fun j ↦ B₁₂ (e_std j)) =
      Function.update w₀ i₀ ((e_std i₀, (0 : ℂ)) + (0, 1)) := by
    funext j; refine Prod.ext ?_ ?_
    · by_cases hj : j = i₀ <;> simp [B₁₂, w₀, hj]
    · by_cases hj : j = i₀
      · subst hj; simp [B₁₂, w₀, e_std]
      · simp [B₁₂, w₀, e_std, hj]
  have hc₁ : ContDiffAt ℂ ⊤ Ψ (B₁ 0) := by simpa only [map_zero] using hΨ_smooth
  have hc₂ : ContDiffAt ℂ ⊤ Ψ (B₂ 0) := by simpa only [map_zero] using hΨ_smooth
  have hc₁₂ : ContDiffAt ℂ ⊤ Ψ (B₁₂ 0) := by simpa only [map_zero] using hΨ_smooth
  have h1 := DFunLike.congr_fun
    (iteratedFDeriv_comp_clm_right_of_contDiffAt B₁ hc₁ (i := k) le_top) e_std
  have h2 := DFunLike.congr_fun
    (iteratedFDeriv_comp_clm_right_of_contDiffAt B₂ hc₂ (i := k) le_top) e_std
  have h12 := DFunLike.congr_fun
    (iteratedFDeriv_comp_clm_right_of_contDiffAt B₁₂ hc₁₂ (i := k) le_top) e_std
  change iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin v₁₂ t)) 0 e_std =
    iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin v₁ t)) 0 e_std +
      iteratedFDeriv ℂ k (fun t ↦ F (x₀ + finiteSliceLin v₂ t)) 0 e_std
  rw [hΨ₁₂, hΨ₁, hΨ₂, h12, h1, h2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    hB₁_vec, hB₂_vec, hB₁₂_vec]
  exact (iteratedFDeriv ℂ k Ψ 0).map_update_add w₀ i₀ (e_std i₀, 0) (0, 1)

private noncomputable def finiteSliceML {F : X → Y} {x₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ)) (k : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k ↦ X) Y where
  toFun := finiteSliceRaw F x₀ k
  map_update_add' {_inst} v i x₁ x₂ := by
    convert finiteSliceRaw_update_add hδ hFball k v i x₁ x₂
  map_update_smul' {_inst} v i c x₁ := by
    convert finiteSliceRaw_update_smul hδ hFball k v i c x₁

private lemma norm_finiteSliceML_le {F : X → Y} {x₀ : X} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ))
    (hFbound : ∀ x ∈ Metric.ball x₀ δ, ‖F x‖ ≤ M) (k : ℕ) (v : Fin k → X) :
    ‖finiteSliceML hδ hFball k v‖ ≤
      M * ((k + 1 : ℝ) / (δ / 2)) ^ k * ∏ i : Fin k, ‖v i‖ := by
  let R : ℝ := δ / 2
  have hRpos : 0 < R := half_pos hδ
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [finiteSliceML, MultilinearMap.coe_mk, finiteSliceRaw, pow_zero, mul_one,
      Finset.univ_eq_empty, Finset.prod_empty, iteratedFDeriv_zero_apply, map_zero, add_zero]
    exact hFbound x₀ (mem_ball_self hδ)
  · by_cases hzero : ∃ i : Fin k, v i = 0
    · rcases hzero with ⟨i₀, hi₀⟩
      rw [(finiteSliceML hδ hFball k).map_coord_zero i₀ hi₀, norm_zero]
      positivity
    · push Not at hzero
      have hvpos : ∀ i : Fin k, 0 < ‖v i‖ := fun i ↦ norm_pos_iff.mpr (hzero i)
      let r₀ : ℝ := R / (k + 1)
      have hr₀ : 0 < r₀ := by positivity
      let ρ : ℝ := (k + 1 : ℝ) / k
      have hρ1 : 1 < ρ := by
        have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
        rw [one_lt_div hkR]; linarith
      let c : Fin k → ℂ := fun i ↦ ((r₀ / ‖v i‖ : ℝ) : ℂ)
      let w : Fin k → X := fun i ↦ c i • v i
      have hw_norm : ∀ i : Fin k, ‖w i‖ = r₀ := fun i ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact div_mul_cancel₀ r₀ (hvpos i).ne'
      have hLw_ball : ∀ t : Fin k → ℂ, (∀ i, ‖t i‖ < ρ) →
          x₀ + finiteSliceLin w t ∈ Metric.ball x₀ δ := by
        intro t ht
        rw [mem_ball_iff_norm, add_sub_cancel_left, finiteSliceLin_apply]
        have hsum : ‖∑ i : Fin k, t i • w i‖ ≤ R := by
          calc
            ‖∑ i : Fin k, t i • w i‖ ≤ ∑ i : Fin k, ‖t i • w i‖ := norm_sum_le _ _
            _ = ∑ i : Fin k, ‖t i‖ * r₀ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, hw_norm]
            _ ≤ ∑ _i : Fin k, ρ * r₀ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ht i).le hr₀.le
            _ = (k : ℝ) * (ρ * r₀) := by simp
            _ = R := by
              have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
              have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
              dsimp [ρ, r₀]; field_simp
        exact hsum.trans_lt (by dsimp [R]; linarith)
      have hHw_diff : DifferentiableOn ℂ (fun t ↦ F (x₀ + finiteSliceLin w t))
          {t | ∀ i, ‖t i‖ < ρ} :=
        hFball.comp
          ((differentiable_const x₀).add (finiteSliceLin w).differentiable).differentiableOn
          fun t ht ↦ hLw_ball t ht
      have hHw_bound : ∀ t : Fin k → ℂ, (∀ i, ‖t i‖ ≤ 1) →
          ‖F (x₀ + finiteSliceLin w t)‖ ≤ M := fun t ht ↦
        hFbound _ (hLw_ball t fun i ↦ (ht i).trans_lt hρ1)
      have huw : ‖finiteSliceML hδ hFball k w‖ ≤ M :=
        Complex.norm_iteratedFDeriv_basis_le_of_polydisc k hρ1 hHw_diff hHw_bound
      have hsmul_eq : finiteSliceML hδ hFball k w =
          (∏ i : Fin k, c i) • finiteSliceML hδ hFball k v :=
        (finiteSliceML hδ hFball k).map_smul_univ c v
      have hprod_norm : ‖∏ i : Fin k, c i‖ = r₀ ^ k / ∏ i : Fin k, ‖v i‖ := by
        rw [norm_prod]
        have hc_norm : ∀ i : Fin k, ‖c i‖ = r₀ / ‖v i‖ := fun i ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        simp_rw [hc_norm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      have hprod_pos : 0 < ∏ i : Fin k, ‖v i‖ := Finset.prod_pos fun i _ ↦ hvpos i
      have hr₀_pow_pos : 0 < r₀ ^ k := pow_pos hr₀ k
      have hineq : (r₀ ^ k / ∏ i : Fin k, ‖v i‖) * ‖finiteSliceML hδ hFball k v‖ ≤ M := by
        rwa [hsmul_eq, norm_smul, hprod_norm] at huw
      have hinv_eq : ((k + 1 : ℝ) / R) ^ k = (r₀ ^ k)⁻¹ := by
        rw [← inv_pow]; congr 1; dsimp [r₀]; rw [inv_div]
      change ‖finiteSliceML hδ hFball k v‖ ≤ M * ((k + 1 : ℝ) / R) ^ k * ∏ i : Fin k, ‖v i‖
      rw [hinv_eq]
      calc
        ‖finiteSliceML hδ hFball k v‖
          = ((r₀ ^ k / ∏ i : Fin k, ‖v i‖) * ‖finiteSliceML hδ hFball k v‖) *
              ((r₀ ^ k)⁻¹ * ∏ i : Fin k, ‖v i‖) := by
            field_simp [hr₀_pow_pos.ne', hprod_pos.ne']
        _ ≤ M * ((r₀ ^ k)⁻¹ * ∏ i : Fin k, ‖v i‖) :=
            mul_le_mul_of_nonneg_right hineq (by positivity)
        _ = M * (r₀ ^ k)⁻¹ * ∏ i : Fin k, ‖v i‖ := by ring

/-- **Infinite-dimensional Hartogs–Mujica local analyticity theorem**: a mapping `F : X → Y` from a
complex normed space `X` into a complex Banach space `Y` that is complex Fréchet differentiable on a
neighborhood `s` of `x₀` is complex analytic at `x₀`. -/
private theorem differentiableOn_analyticAt_of_completeSpace {F : X → Y} {s : Set X} {x₀ : X}
    (hd : DifferentiableOn ℂ F s) (hs : s ∈ 𝓝 x₀) : AnalyticAt ℂ F x₀ := by
  have hd0 : DifferentiableAt ℂ F x₀ := hd.differentiableAt hs
  have hnhds : interior s ∩ F ⁻¹' Metric.ball (F x₀) 1 ∈ 𝓝 x₀ :=
    Filter.inter_mem (interior_mem_nhds.mpr hs)
      (hd0.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F x₀) zero_lt_one))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  let M : ℝ := ‖F x₀‖ + 1
  have hMpos : 0 < M := by positivity
  have hFball : DifferentiableOn ℂ F (Metric.ball x₀ δ) :=
    hd.mono fun x hx ↦ interior_subset (hball hx).1
  have hFbound : ∀ x ∈ Metric.ball x₀ δ, ‖F x‖ ≤ M := fun x hx ↦ by
    have hlt : ‖F x - F x₀‖ < 1 := mem_ball_iff_norm.mp (hball hx).2
    calc
      ‖F x‖ = ‖F x₀ + (F x - F x₀)‖ := by abel_nf
      _ ≤ ‖F x₀‖ + ‖F x - F x₀‖ := norm_add_le _ _
      _ ≤ ‖F x₀‖ + 1 := by linarith
  let R : ℝ := δ / 2
  have hRpos : 0 < R := half_pos hδ
  let u_clm : ∀ k : ℕ, X [×k]→L[ℂ] Y := fun k ↦
    (finiteSliceML hδ hFball k).mkContinuous (M * ((k + 1 : ℝ) / R) ^ k)
      (norm_finiteSliceML_le hδ hMpos.le hFball hFbound k)
  let p : FormalMultilinearSeries ℂ X Y := fun k ↦ (k.factorial : ℂ)⁻¹ • u_clm k
  let r_rad : ℝ≥0 := ⟨R / Real.exp 1, by positivity⟩
  have hr_coe : (r_rad : ℝ) = R / Real.exp 1 := rfl
  have hr_pos : (0 : ℝ≥0∞) < r_rad := by
    exact_mod_cast (div_pos hRpos (Real.exp_pos 1))
  have hr_le : (r_rad : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (M * Real.exp 1) fun k ↦ ?_
    have hnorm_uk : ‖u_clm k‖ ≤ M * ((k + 1 : ℝ) / R) ^ k :=
      MultilinearMap.mkContinuous_norm_le _ (by positivity)
        (norm_finiteSliceML_le hδ hMpos.le hFball hFbound k)
    have hexp : (k + 1 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 * (Real.exp 1) ^ k := by
      calc
        (k + 1 : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k + 1) :=
          Real.pow_div_factorial_le_exp (x := (k + 1 : ℝ)) (by positivity) k
        _ = Real.exp k * Real.exp 1 := Real.exp_add k 1
        _ = (Real.exp 1) ^ k * Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_one]
        _ = Real.exp 1 * (Real.exp 1) ^ k := mul_comm _ _
    have hexp_div : (k + 1 : ℝ) ^ k / ((k.factorial : ℝ) * (Real.exp 1) ^ k) ≤ Real.exp 1 := by
      have he_pow : 0 < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
      rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr k.factorial_pos) he_pow)]
      have h1 := (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mp hexp
      linarith
    rw [hr_coe]
    have hpk_norm : ‖p k‖ = (k.factorial : ℝ)⁻¹ * ‖u_clm k‖ := by
      simp [p, norm_smul, norm_inv]
    rw [hpk_norm]
    calc
      ((k.factorial : ℝ)⁻¹ * ‖u_clm k‖) * (R / Real.exp 1) ^ k
        ≤ ((k.factorial : ℝ)⁻¹ * (M * ((k + 1 : ℝ) / R) ^ k)) * (R / Real.exp 1) ^ k := by
          gcongr
      _ = M * ((k + 1 : ℝ) ^ k / ((k.factorial : ℝ) * (Real.exp 1) ^ k)) := by
          have hcancel : ((k + 1 : ℝ) / R) ^ k * (R / Real.exp 1) ^ k =
              ((k + 1 : ℝ) / Real.exp 1) ^ k := by
            rw [← mul_pow, div_mul_div_cancel₀ hRpos.ne']
          rw [mul_assoc, mul_assoc, hcancel, div_pow]
          ring
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_div hMpos.le
  have hfps : HasFPowerSeriesOnBall F p x₀ r_rad := by
    refine ⟨hr_le, hr_pos, fun {h} hh ↦ ?_⟩
    have hh_lt : ‖h‖ < R / Real.exp 1 := by
      rw [Metric.eball_coe, mem_ball_zero_iff, hr_coe] at hh
      exact hh
    have hh_lt_R : ‖h‖ < R :=
      hh_lt.trans (div_lt_self hRpos (Real.one_lt_exp_iff.mpr zero_lt_one))
    let γ : ℂ → Y := fun ζ ↦ F (x₀ + ζ • h)
    have hγ_diff : DifferentiableOn ℂ γ (Metric.ball 0 2) := by
      refine hFball.comp
        ((differentiable_const x₀).add
          (differentiable_id.smul (differentiable_const h))).differentiableOn ?_
      intro ζ hζ
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      have hζ2 : ‖ζ‖ < 2 := mem_ball_zero_iff.mp hζ
      calc
        ‖ζ‖ * ‖h‖ ≤ ‖ζ‖ * R := mul_le_mul_of_nonneg_left hh_lt_R.le (norm_nonneg ζ)
        _ < 2 * R := mul_lt_mul_of_pos_right hζ2 hRpos
        _ = δ := by dsimp [R]; ring
    have hγ_smooth : ContDiffAt ℂ ⊤ γ 0 :=
      (hγ_diff.contDiffOn isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 two_pos)
    have hsum_γ : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • iteratedDeriv k γ 0) (F (x₀ + h)) := by
      have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
        rw [mem_ball_zero_iff]; norm_num
      simpa [γ] using Complex.hasSum_taylorSeries_on_ball hγ_diff h1mem
    refine hsum_γ.congr_fun fun k ↦ ?_
    let S_sum : (Fin k → ℂ) →L[ℂ] ℂ := ∑ i : Fin k, ContinuousLinearMap.proj i
    have hH_diag : (fun t : Fin k → ℂ ↦ F (x₀ + finiteSliceLin (fun _ : Fin k ↦ h) t)) =
        γ ∘ S_sum := by
      ext t
      simp [γ, S_sum, finiteSliceLin_apply, Finset.sum_smul]
    have hS_std : (fun j : Fin k ↦ S_sum (Pi.single j (1 : ℂ))) = fun _ : Fin k ↦ (1 : ℂ) := by
      ext j; simp [S_sum]
    have hcγ : ContDiffAt ℂ ⊤ γ (S_sum 0) := by simpa only [map_zero] using hγ_smooth
    have hcomp := DFunLike.congr_fun
      (iteratedFDeriv_comp_clm_right_of_contDiffAt S_sum hcγ (i := k) le_top)
      (fun i : Fin k ↦ Pi.single i (1 : ℂ))
    have hdiag_eq : u_clm k (fun _ : Fin k ↦ h) = iteratedDeriv k γ 0 := by
      change finiteSliceRaw F x₀ k (fun _ : Fin k ↦ h) = iteratedDeriv k γ 0
      simp only [finiteSliceRaw, hH_diag]
      rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, hS_std,
        iteratedDeriv_eq_iteratedFDeriv]
    simp [p, hdiag_eq]
  exact ⟨p, r_rad, hfps⟩

/-- A mapping from a complex normed space into a complex Banach space that is complex Fréchet
differentiable on an open set `s` is complex analytic on `s`. -/
private theorem differentiableOn_analyticOnNhd_of_completeSpace {F : X → Y} {s : Set X}
    (hd : DifferentiableOn ℂ F s) (hs : IsOpen s) : AnalyticOnNhd ℂ F s :=
  fun _x hx ↦ differentiableOn_analyticAt_of_completeSpace hd (hs.mem_nhds hx)

/-- A mapping from a complex normed space into a complex Banach space that is complex Fréchet
differentiable on an open set `s` is `C^n` on `s` for every smoothness order `n` (including `∞`
and `ω`). -/
private theorem differentiableOn_contDiffOn_of_completeSpace {F : X → Y} {s : Set X}
    {n : WithTop ℕ∞} (hd : DifferentiableOn ℂ F s) (hs : IsOpen s) : ContDiffOn ℂ n F s :=
  (differentiableOn_analyticOnNhd_of_completeSpace hd hs).contDiffOn_of_completeSpace

/-- On an open subset of a complex normed space, a Banach-valued mapping is complex analytic if
and only if it is complex Fréchet differentiable. -/
theorem Complex.analyticOnNhd_iff_differentiableOn_of_completeSpace {F : X → Y} {s : Set X}
    (hs : IsOpen s) : AnalyticOnNhd ℂ F s ↔ DifferentiableOn ℂ F s :=
  ⟨AnalyticOnNhd.differentiableOn,
    fun hd ↦ differentiableOn_analyticOnNhd_of_completeSpace hd hs⟩

/-- An entire mapping from a complex normed space into a complex Banach space is complex analytic
at every point. -/
theorem _root_.Differentiable.analyticAt_of_completeSpace {F : X → Y}
    (hd : Differentiable ℂ F) (x₀ : X) : AnalyticAt ℂ F x₀ :=
  differentiableOn_analyticAt_of_completeSpace hd.differentiableOn univ_mem

/-- An entire mapping from a complex normed space into a complex Banach space is complex analytic
on every subset `s`. -/
theorem _root_.Differentiable.analyticOnNhd_of_completeSpace {F : X → Y} {s : Set X}
    (hd : Differentiable ℂ F) : AnalyticOnNhd ℂ F s :=
  fun x _ ↦ hd.analyticAt_of_completeSpace x

/-- An entire mapping from a complex normed space into a complex Banach space is `C^n` of every
order `n` (including `∞` and `ω`). -/
theorem _root_.Differentiable.contDiff_of_completeSpace {F : X → Y} {n : WithTop ℕ∞}
    (hd : Differentiable ℂ F) : ContDiff ℂ n F :=
  contDiffOn_univ.mp (differentiableOn_contDiffOn_of_completeSpace hd.differentiableOn isOpen_univ)

end HartogsMujica

end PolydiscAndHartogs

/-! ### Homogeneous Taylor polynomials and global ball expansion -/

namespace Complex

section HomogeneousCalculus

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The `s`-th homogeneous Taylor polynomial term of `F : X → Y` at the origin,
$P_s(F)(z) = (s!)^{-1} D^s F(0)(z, \dots, z)$. -/
noncomputable def homogeneousTerm (F : X → Y) (s : ℕ) (z : X) : Y :=
  (s.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ s F 0 (fun _ : Fin s ↦ z)

/-- Explicit formula for `Complex.homogeneousTerm`. -/
theorem homogeneousTerm_def (F : X → Y) (s : ℕ) (z : X) :
    homogeneousTerm F s z =
      (s.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ s F 0 (fun _ : Fin s ↦ z) := by rfl

@[simp, grind =]
theorem homogeneousTerm_zero (F : X → Y) (z : X) :
    homogeneousTerm F 0 z = F 0 := by
  rw [homogeneousTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_zero_apply]

@[simp, grind =]
theorem homogeneousTerm_one (F : X → Y) (z : X) :
    homogeneousTerm F 1 z = fderiv ℂ F 0 z := by
  rw [homogeneousTerm_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    iteratedFDeriv_one_apply]

/-- Positive-degree homogeneous Taylor terms vanish at the origin. -/
theorem homogeneousTerm_map_zero {F : X → Y} {s : ℕ} (hs : 1 ≤ s) :
    homogeneousTerm F s 0 = 0 := by
  rw [homogeneousTerm_def, (iteratedFDeriv ℂ s F 0).map_coord_zero ⟨0, hs⟩ rfl, smul_zero]

/-- `Complex.homogeneousTerm F s` is `s`-homogeneous with respect to complex scalar
multiplication. -/
theorem homogeneousTerm_smul (F : X → Y) (s : ℕ) (c : ℂ) (z : X) :
    homogeneousTerm F s (c • z) = c ^ s • homogeneousTerm F s z := by
  rw [homogeneousTerm_def, homogeneousTerm_def,
    (iteratedFDeriv ℂ s F 0).map_smul_univ (fun _ : Fin s ↦ c) (fun _ : Fin s ↦ z),
    Finset.prod_const, Finset.card_fin, smul_comm]

/-- Norm scaling identity `‖P_s(F)(c • z)‖ = ‖c‖ ^ s * ‖P_s(F)(z)‖`. -/
theorem norm_homogeneousTerm_smul (F : X → Y) (s : ℕ) (c : ℂ) (z : X) :
    ‖homogeneousTerm F s (c • z)‖ = ‖c‖ ^ s * ‖homogeneousTerm F s z‖ := by
  rw [homogeneousTerm_smul, norm_smul, norm_pow]

/-- Continuous complex-linear maps commute with `Complex.homogeneousTerm` whenever `F` is `C^s` at
the origin. -/
theorem _root_.ContinuousLinearMap.map_homogeneousTerm (L : Y →L[ℂ] Z) {F : X → Y} {s : ℕ}
    (hf : ContDiffAt ℂ s F 0) (z : X) :
    L (homogeneousTerm F s z) = homogeneousTerm (L ∘ F) s z := by
  rw [homogeneousTerm_def, homogeneousTerm_def, L.iteratedFDeriv_comp_left hf le_rfl, map_smul,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- Continuous complex-linear maps commute with `Complex.homogeneousTerm` for Banach-valued
mappings that are complex differentiable on a neighborhood of the origin. -/
theorem _root_.ContinuousLinearMap.map_homogeneousTerm_of_differentiableOn [CompleteSpace Y]
    (L : Y →L[ℂ] Z) {F : X → Y} {U : Set X} (hd : DifferentiableOn ℂ F U) (hU : U ∈ 𝓝 (0 : X))
    (s : ℕ) (z : X) :
    L (homogeneousTerm F s z) = homogeneousTerm (L ∘ F) s z :=
  L.map_homogeneousTerm
    ((differentiableOn_analyticAt_of_completeSpace hd hU).contDiffAt.of_le le_top) z

/-- Coordinatewise evaluation of `Complex.homogeneousTerm` for finite product spaces under
`ContDiffAt ℂ s F 0`. -/
theorem homogeneousTerm_pi_apply_of_contDiffAt {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {F : X → ∀ i, E i} {s : ℕ} (hf : ContDiffAt ℂ s F 0) (z : X) (j : ι) :
    homogeneousTerm F s z j = homogeneousTerm (fun x ↦ F x j) s z :=
  (ContinuousLinearMap.proj j).map_homogeneousTerm hf z

/-- Coordinatewise evaluation of `Complex.homogeneousTerm` for mappings `F : X → (ι → ℂ)` into a
finite product of copies of `ℂ` that are complex differentiable on a neighborhood of `0`. -/
theorem homogeneousTerm_pi_apply {ι : Type*} [Fintype ι] {F : X → ι → ℂ} {U : Set X}
    (hd : DifferentiableOn ℂ F U) (hU : U ∈ 𝓝 (0 : X)) (s : ℕ) (z : X) (j : ι) :
    homogeneousTerm F s z j = homogeneousTerm (fun x ↦ F x j) s z :=
  (ContinuousLinearMap.proj j).map_homogeneousTerm_of_differentiableOn hd hU s z

/-- Along any complex ray `t ↦ F (t • z)`, `(s!)⁻¹ • iteratedDeriv s (fun t ↦ F (t • z)) 0`
coincides with `Complex.homogeneousTerm F s z` whenever `F` is `C^s` at `0`. -/
theorem inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm_of_contDiffAt
    {F : X → Y} {s : ℕ} (hf : ContDiffAt ℂ s F 0) (z : X) :
    (s.factorial : ℂ)⁻¹ • iteratedDeriv s (fun t : ℂ ↦ F (t • z)) 0 =
      homogeneousTerm F s z := by
  let Λ : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hΛ0 : ContDiffAt ℂ (s : WithTop ℕ∞) F (Λ 0) := by simpa [Λ] using hf
  have hcomp := DFunLike.congr_fun
    (iteratedFDeriv_comp_clm_right_of_contDiffAt Λ hΛ0 (i := s) le_rfl)
    (fun _ : Fin s ↦ (1 : ℂ))
  have hray : (fun t : ℂ ↦ F (t • z)) = F ∘ Λ := by ext t; simp [Λ]
  rw [hray, iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [Λ, homogeneousTerm_def]

/-- Along any complex ray `t ↦ F (t • z)` of a Banach-valued mapping `F` that is complex
differentiable on a neighborhood of `0`, `(s!)⁻¹ • iteratedDeriv s (fun t ↦ F (t • z)) 0` equals
`Complex.homogeneousTerm F s z`. -/
theorem inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm [CompleteSpace Y]
    {F : X → Y} {U : Set X} (hd : DifferentiableOn ℂ F U) (hU : U ∈ 𝓝 (0 : X))
    (s : ℕ) (z : X) :
    (s.factorial : ℂ)⁻¹ • iteratedDeriv s (fun t : ℂ ↦ F (t • z)) 0 =
      homogeneousTerm F s z :=
  inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm_of_contDiffAt
    ((differentiableOn_analyticAt_of_completeSpace hd hU).contDiffAt.of_le le_top) z

/-- Scalar complex ray Taylor coefficient identification
`(s!)⁻¹ * iteratedDeriv s (fun t ↦ φ (t • z)) 0 = Complex.homogeneousTerm φ s z`. -/
theorem inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm
    {φ : X → ℂ} {U : Set X} (hd : DifferentiableOn ℂ φ U) (hU : U ∈ 𝓝 (0 : X))
    (s : ℕ) (z : X) :
    (s.factorial : ℂ)⁻¹ * iteratedDeriv s (fun t : ℂ ↦ φ (t • z)) 0 =
      homogeneousTerm φ s z := by
  simpa only [smul_eq_mul] using
    inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm hd hU s z

end HomogeneousCalculus

section BallExpansion

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Global homogeneous Taylor convergence on open balls**: if `F : X → Y` is complex Fréchet
differentiable on `Metric.ball (0 : X) R` (`0 < R`) with `Y` complete, then for every
`z ∈ Metric.ball (0 : X) R` the series `∑ s, homogeneousTerm F s z` sums unconditionally to
`F z`. -/
theorem hasSum_homogeneousTerm_on_ball {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {z : X}
    (hz : z ∈ Metric.ball (0 : X) R) :
    HasSum (fun s : ℕ ↦ homogeneousTerm F s z) (F z) := by
  obtain ⟨r', hzr', hr'R⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hr'pos : 0 < r' := (norm_nonneg z).trans_lt hzr'
  let ρ : ℝ := R / r'
  have hρ1 : 1 < ρ := (one_lt_div hr'pos).mpr hr'R
  let g : ℂ → Y := fun t ↦ F (t • z)
  have hg : DifferentiableOn ℂ g (Metric.ball 0 ρ) := by
    refine hF.comp (differentiable_id.smul (differentiable_const z)).differentiableOn ?_
    intro t ht
    rw [mem_ball_zero_iff, norm_smul]
    have htρ : ‖t‖ < ρ := mem_ball_zero_iff.mp ht
    calc
      ‖t‖ * ‖z‖ ≤ ‖t‖ * r' := mul_le_mul_of_nonneg_left hzr'.le (norm_nonneg t)
      _ < ρ * r' := mul_lt_mul_of_pos_right htρ hr'pos
      _ = R := div_mul_cancel₀ R hr'pos.ne'
  have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]
    simpa using hρ1
  have hsum := Complex.hasSum_taylorSeries_on_ball hg h1mem
  have h1g : g 1 = F z := by simp [g]
  rw [h1g] at hsum
  refine hsum.congr_fun fun s ↦ ?_
  simpa [g] using
    (inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm hF (Metric.ball_mem_nhds 0 hR)
      s z).symm

/-- Pointwise `tsum` identity `∑' s, homogeneousTerm F s z = F z` on `Metric.ball (0 : X) R`. -/
theorem tsum_homogeneousTerm_eq_on_ball {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {z : X}
    (hz : z ∈ Metric.ball (0 : X) R) :
    ∑' s : ℕ, homogeneousTerm F s z = F z :=
  (hasSum_homogeneousTerm_on_ball hR hF hz).tsum_eq

/-- **Cauchy's homogeneous polynomial estimate**: if `F : X → Y` (`Y` complete) is complex Fréchet
differentiable on `Metric.ball (0 : X) R` (`0 < R`) and bounded in norm there by `M ≥ 0`, then
`‖homogeneousTerm F s z‖ ≤ M * (‖z‖ / R) ^ s` for all `s : ℕ` and `z : X`. -/
theorem norm_homogeneousTerm_le_of_norm_le {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.ball (0 : X) R, ‖F w‖ ≤ M) (s : ℕ) (z : X) :
    ‖homogeneousTerm F s z‖ ≤ M * (‖z‖ / R) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using hb 0 (mem_ball_self hR)
  · by_cases hz0 : z = 0
    · subst hz0
      rw [homogeneousTerm_map_zero hs, norm_zero]
      positivity
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let B : ℝ := R / ‖z‖
      have hBpos : 0 < B := div_pos hR hzpos
      let g : ℂ → Y := fun t ↦ F (t • z)
      have hg_ball : ∀ t ∈ Metric.ball (0 : ℂ) B, t • z ∈ Metric.ball (0 : X) R := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_smul]
        exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp ht) hzpos).trans_eq
          (div_mul_cancel₀ R hzpos.ne')
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 B) :=
        hF.comp (differentiable_id.smul (differentiable_const z)).differentiableOn hg_ball
      have hρ_bound : ∀ ρ ∈ Set.Ioo (0 : ℝ) B,
          ‖homogeneousTerm F s z‖ ≤ M * (ρ⁻¹) ^ s := by
        intro ρ hρ
        have hg_dc : DiffContOnCl ℂ g (Metric.ball 0 ρ) :=
          (hg_diff.mono (by rw [closure_ball (0 : ℂ) hρ.1.ne']; exact closedBall_subset_ball hρ.2))
            |>.diffContOnCl
        have hg_sp : ∀ t ∈ Metric.sphere (0 : ℂ) ρ, ‖g t‖ ≤ M := fun t ht ↦
          hb (t • z) (hg_ball t (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp ht).trans_lt
            hρ.2)))
        have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hρ.1
          hg_dc hg_sp
        have hray := inv_factorial_smul_iteratedDeriv_ray_eq_homogeneousTerm hF
          (Metric.ball_mem_nhds 0 hR) s z
        rw [← hray, norm_smul, norm_inv, Complex.norm_natCast]
        have hfact_pos : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr s.factorial_pos
        calc
          (s.factorial : ℝ)⁻¹ * ‖iteratedDeriv s g 0‖
            ≤ (s.factorial : ℝ)⁻¹ * ((s.factorial : ℝ) * M / ρ ^ s) :=
              mul_le_mul_of_nonneg_left hcauchy (by positivity)
          _ = M * (ρ⁻¹) ^ s := by
              rw [inv_pow]
              field_simp [hfact_pos.ne']
      have htend : Tendsto (fun ρ : ℝ ↦ M * (ρ⁻¹) ^ s) (𝓝[<] B) (𝓝 (M * (B⁻¹) ^ s)) := by
        refine Tendsto.const_mul M (Tendsto.pow ?_ s)
        exact (tendsto_inv₀ hBpos.ne').mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ ρ in 𝓝[<] B, ‖homogeneousTerm F s z‖ ≤ M * (ρ⁻¹) ^ s := by
        filter_upwards [Ioo_mem_nhdsLT hBpos] with ρ hρ
        exact hρ_bound ρ hρ
      have hlim := ge_of_tendsto htend hev
      have hBinv : B⁻¹ = ‖z‖ / R := by dsimp [B]; rw [inv_div]
      rwa [hBinv] at hlim

/-- For a bounded holomorphic mapping `F` on `Metric.ball (0 : X) R`, the norm series
`∑ s, ‖homogeneousTerm F s z‖` is summable at every `z ∈ Metric.ball (0 : X) R`. -/
theorem summable_norm_homogeneousTerm_on_ball {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {M : ℝ}
    (hb : ∀ w ∈ Metric.ball (0 : X) R, ‖F w‖ ≤ M) {z : X}
    (hz : z ∈ Metric.ball (0 : X) R) :
    Summable (fun s : ℕ ↦ ‖homogeneousTerm F s z‖) := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hb 0 (mem_ball_self hR))
  have hq0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
  have hq1 : ‖z‖ / R < 1 := (div_lt_one hR).mpr (mem_ball_zero_iff.mp hz)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun s ↦ norm_homogeneousTerm_le_of_norm_le hR hF hM hb s z)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)

/-- Geometric majorant bound `∑' s, ‖homogeneousTerm F s z‖ ≤ M / (1 - ‖z‖ / R)` on
`Metric.ball (0 : X) R`. -/
theorem tsum_norm_homogeneousTerm_le {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {M : ℝ}
    (hb : ∀ w ∈ Metric.ball (0 : X) R, ‖F w‖ ≤ M) {z : X}
    (hz : z ∈ Metric.ball (0 : X) R) :
    ∑' s : ℕ, ‖homogeneousTerm F s z‖ ≤ M / (1 - ‖z‖ / R) := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hb 0 (mem_ball_self hR))
  have hq0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
  have hq1 : ‖z‖ / R < 1 := (div_lt_one hR).mpr (mem_ball_zero_iff.mp hz)
  have hgeom : HasSum (fun s : ℕ ↦ M * (‖z‖ / R) ^ s) (M / (1 - ‖z‖ / R)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left M
  exact hasSum_le (fun s ↦ norm_homogeneousTerm_le_of_norm_le hR hF hM hb s z)
    (summable_norm_homogeneousTerm_on_ball hR hF hb hz).hasSum hgeom

/-- Tail remainder estimate `‖F z - ∑ s ∈ range N, homogeneousTerm F s z‖ ≤ M * (‖z‖ / R) ^ N /
(1 - ‖z‖ / R)` on `Metric.ball (0 : X) R`. -/
theorem norm_sub_sum_homogeneousTerm_le {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {M : ℝ}
    (hb : ∀ w ∈ Metric.ball (0 : X) R, ‖F w‖ ≤ M) {z : X}
    (hz : z ∈ Metric.ball (0 : X) R) (N : ℕ) :
    ‖F z - ∑ s ∈ Finset.range N, homogeneousTerm F s z‖ ≤
      M * (‖z‖ / R) ^ N / (1 - ‖z‖ / R) := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hb 0 (mem_ball_self hR))
  have hq0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
  have hq1 : ‖z‖ / R < 1 := (div_lt_one hR).mpr (mem_ball_zero_iff.mp hz)
  have htail : HasSum (fun k : ℕ ↦ homogeneousTerm F (k + N) z)
      (F z - ∑ s ∈ Finset.range N, homogeneousTerm F s z) :=
    (hasSum_nat_add_iff' N).mpr (hasSum_homogeneousTerm_on_ball hR hF hz)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖homogeneousTerm F (k + N) z‖) :=
    (summable_nat_add_iff N).mpr (summable_norm_homogeneousTerm_on_ball hR hF hb hz)
  have hmajor : HasSum (fun k : ℕ ↦ M * (‖z‖ / R) ^ N * (‖z‖ / R) ^ k)
      (M * (‖z‖ / R) ^ N / (1 - ‖z‖ / R)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * (‖z‖ / R) ^ N)
  have hle_maj : ∑' k : ℕ, ‖homogeneousTerm F (k + N) z‖ ≤
      M * (‖z‖ / R) ^ N / (1 - ‖z‖ / R) :=
    hasSum_le (fun k ↦ by
      calc
        ‖homogeneousTerm F (k + N) z‖ ≤ M * (‖z‖ / R) ^ (k + N) :=
          norm_homogeneousTerm_le_of_norm_le hR hF hM hb (k + N) z
        _ = M * (‖z‖ / R) ^ N * (‖z‖ / R) ^ k := by rw [pow_add]; ring)
      hnorm_sum.hasSum hmajor
  rw [← htail.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans hle_maj

/-- **Uniform convergence on concentric subballs**: if `F : X → Y` (`Y` complete) is complex Fréchet
differentiable and bounded in norm by `M` on `Metric.ball (0 : X) R` (`0 < R`), then for every
`r ∈ (0, 1)` the partial sums `∑ s ∈ range N, homogeneousTerm F s z` converge uniformly to `F` on
`Metric.ball (0 : X) (r * R)`. -/
theorem tendstoUniformlyOn_sum_homogeneousTerm {R : ℝ} (hR : 0 < R) {F : X → Y}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) R)) {M : ℝ}
    (hb : ∀ w ∈ Metric.ball (0 : X) R, ‖F w‖ ≤ M) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    TendstoUniformlyOn (fun N z ↦ ∑ s ∈ Finset.range N, homogeneousTerm F s z) F
      Filter.atTop (Metric.ball (0 : X) (r * R)) := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hb 0 (mem_ball_self hR))
  have hsum_maj : Summable (fun s : ℕ ↦ M * r ^ s) :=
    (summable_geometric_of_lt_one hr.1.le hr.2).mul_left M
  have hunif := tendstoUniformlyOn_tsum_nat hsum_maj
    (f := fun s z ↦ homogeneousTerm F s z) (s := Metric.ball (0 : X) (r * R)) fun s z hz ↦ by
      have hzr : ‖z‖ / R ≤ r := (div_le_iff₀ hR).mpr (mem_ball_zero_iff.mp hz).le
      exact (norm_homogeneousTerm_le_of_norm_le hR hF hM hb s z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hR.le) hzr s) hM)
  refine hunif.congr_right fun z hz ↦ ?_
  have hzR : z ∈ Metric.ball (0 : X) R := by
    rw [mem_ball_zero_iff] at hz ⊢
    exact hz.trans (mul_lt_of_lt_one_left hR hr.2)
  exact tsum_homogeneousTerm_eq_on_ball hR hF hzR

/-- Global homogeneous Taylor expansion for an entire Banach-valued mapping `F : X → Y`. -/
theorem hasSum_homogeneousTerm_of_differentiable {F : X → Y} (hF : Differentiable ℂ F) (z : X) :
    HasSum (fun s : ℕ ↦ homogeneousTerm F s z) (F z) := by
  have hR : 0 < ‖z‖ + 1 := by positivity
  exact hasSum_homogeneousTerm_on_ball hR hF.differentiableOn
    (mem_ball_zero_iff.mpr (lt_add_one ‖z‖))

/-- Global `tsum` homogeneous Taylor identity for an entire Banach-valued mapping `F : X → Y`. -/
theorem tsum_homogeneousTerm_eq_of_differentiable {F : X → Y} (hF : Differentiable ℂ F) (z : X) :
    ∑' s : ℕ, homogeneousTerm F s z = F z :=
  (hasSum_homogeneousTerm_of_differentiable hF z).tsum_eq

/-- Liouville vanishing of positive-degree homogeneous Taylor terms: if an entire mapping
`F : X → Y` (`Y` complete) is globally bounded in norm by `M`, then `homogeneousTerm F s z = 0`
for every `s ≥ 1` and `z : X`. -/
theorem homogeneousTerm_eq_zero_of_differentiable_of_norm_le {F : X → Y}
    (hF : Differentiable ℂ F) {M : ℝ} (hb : ∀ w : X, ‖F w‖ ≤ M) {s : ℕ} (hs : 1 ≤ s) (z : X) :
    homogeneousTerm F s z = 0 := by
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hb 0)
  refine norm_le_zero_iff.mp ?_
  have hs0 : s ≠ 0 := Nat.ne_of_gt hs
  have htend : Tendsto (fun R : ℝ ↦ M * (‖z‖ / R) ^ s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ ‖z‖ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [zero_pow hs0] using (h0.pow s).const_mul M
  have hev : ∀ᶠ R : ℝ in atTop, ‖homogeneousTerm F s z‖ ≤ M * (‖z‖ / R) ^ s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact norm_homogeneousTerm_le_of_norm_le hR hF.differentiableOn hM (fun w _ ↦ hb w) s z
  exact ge_of_tendsto htend hev

end BallExpansion

/-! ### Hahn–Banach unit norming functional set and projective sphere zero locus -/

section UnitNormingAndSphereZeros

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Hahn–Banach unit norming functional set
$T(x) = \{\ell \in X^* : \ell(x) = \|x\| \text{ and } \|\ell\| = 1\}$. -/
def unitNormingSet (x : X) : Set (X →L[ℂ] ℂ) :=
  {l | l x = (‖x‖ : ℂ) ∧ ‖l‖ = 1}

/-- Explicit formula for `Complex.unitNormingSet`. -/
theorem unitNormingSet_def (x : X) :
    unitNormingSet x = {l | l x = (‖x‖ : ℂ) ∧ ‖l‖ = 1} := by rfl

@[simp, grind =]
theorem mem_unitNormingSet_iff {x : X} {l : X →L[ℂ] ℂ} :
    l ∈ unitNormingSet x ↔ l x = (‖x‖ : ℂ) ∧ ‖l‖ = 1 := by rfl

/-- Every functional `l ∈ Complex.unitNormingSet x` is contractive (`‖l y‖ ≤ ‖y‖`). -/
theorem norm_apply_le_of_mem_unitNormingSet {x : X} {l : X →L[ℂ] ℂ}
    (hl : l ∈ unitNormingSet x) (y : X) : ‖l y‖ ≤ ‖y‖ := by
  rw [mem_unitNormingSet_iff] at hl
  simpa [hl.2] using l.le_opNorm y

/-- **Hahn–Banach nonemptiness of the unit norming set**: for every `x ≠ 0` in a complex normed
space `X`, there exists a continuous linear functional `l : X →L[ℂ] ℂ` with `l x = ‖x‖` and
`‖l‖ = 1`. -/
theorem unitNormingSet_nonempty {x : X} (hx : x ≠ 0) : (unitNormingSet x).Nonempty := by
  rcases exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx) with ⟨l, hl_norm, hl_apply⟩
  exact ⟨l, by rw [mem_unitNormingSet_iff]; exact ⟨hl_apply, hl_norm⟩⟩

/-- Unimodular rotational equivariance of `Complex.unitNormingSet`: if `l ∈ unitNormingSet x` and
`‖c‖ = 1`, then `c⁻¹ • l ∈ unitNormingSet (c • x)`. -/
theorem mem_unitNormingSet_smul_of_norm_eq_one {x : X} {l : X →L[ℂ] ℂ}
    (hl : l ∈ unitNormingSet x) {c : ℂ} (hc : ‖c‖ = 1) :
    c⁻¹ • l ∈ unitNormingSet (c • x) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  rw [mem_unitNormingSet_iff] at hl ⊢
  refine ⟨?_, ?_⟩
  · rw [smul_apply, map_smul, hl.1, norm_smul, hc, one_mul, smul_eq_mul,
      smul_eq_mul, inv_mul_cancel_left₀ hc0]
  · rw [norm_smul, norm_inv, hc, inv_one, hl.2, one_mul]

/-- For every nonzero vector `x ≠ 0`, `Complex.unitNormingSet x` is convex over `ℝ`. -/
theorem convex_unitNormingSet {x : X} (hx : x ≠ 0) : Convex ℝ (unitNormingSet x) := by
  intro l₁ hl₁ l₂ hl₂ a b ha hb hab
  rw [mem_unitNormingSet_iff] at hl₁ hl₂ ⊢
  have happly : (a • l₁ + b • l₂) x = (‖x‖ : ℂ) := by
    calc
      (a • l₁ + b • l₂) x = (a : ℂ) * l₁ x + (b : ℂ) * l₂ x := by
        simp [Complex.real_smul]
      _ = ((a : ℂ) + (b : ℂ)) * (‖x‖ : ℂ) := by rw [hl₁.1, hl₂.1, add_mul]
      _ = ((a + b : ℝ) : ℂ) * (‖x‖ : ℂ) := by push_cast; rfl
      _ = (‖x‖ : ℂ) := by rw [hab, Complex.ofReal_one, one_mul]
  refine ⟨happly, le_antisymm ?_ ?_⟩
  · calc
      ‖a • l₁ + b • l₂‖ ≤ ‖a • l₁‖ + ‖b • l₂‖ := norm_add_le _ _
      _ = a * ‖l₁‖ + b * ‖l₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by rw [hl₁.2, hl₂.2, mul_one, mul_one, hab]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle := (a • l₁ + b • l₂).le_opNorm x
    rw [happly, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)] at hle
    exact one_le_of_le_mul_right₀ hxpos hle

/-- Sharpness of `x ≠ 0` in `Complex.unitNormingSet_nonempty`: on a trivial normed space, the unit
norming set at `0` is empty. -/
theorem unitNormingSet_zero_eq_empty [Subsingleton X] :
    unitNormingSet (0 : X) = ∅ := by
  ext l
  simp [Subsingleton.elim l 0]

/-- **Projective sphere zero locus for multilinear forms along a linearly independent pair**: if
`1 ≤ m` and `e₁, e₂ : X` are linearly independent over `ℂ`, then every `m`-linear form
`u : (Fin m → X) →ₘₗ[ℂ] ℂ` vanishes on the diagonal at some unit vector
`z₀ ∈ Metric.sphere (0 : X) 1`. -/
theorem exists_mem_sphere_multilinear_diag_eq_zero_of_linearIndependent {m : ℕ} (hm : 1 ≤ m)
    (u : (Fin m → X) →ₘₗ[ℂ] ℂ) {e₁ e₂ : X}
    (hli : LinearIndependent ℂ ![e₁, e₂]) :
    ∃ z₀ ∈ Metric.sphere (0 : X) 1, u (fun _ : Fin m ↦ z₀) = 0 := by
  have he₁_ne : e₁ ≠ 0 := by
    simpa using hli.ne_zero (0 : Fin 2)
  by_cases hu₁ : u (fun _ : Fin m ↦ e₁) = 0
  · have hn : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁_ne
    let c : ℂ := ((‖e₁‖ : ℂ))⁻¹
    refine ⟨c • e₁, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
    · rw [u.map_smul_univ (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ e₁), hu₁, smul_zero]
  · let vS : Finset (Fin m) → (Fin m → X) :=
      fun S ↦ S.piecewise (fun _ : Fin m ↦ e₁) (fun _ : Fin m ↦ e₂)
    let Q : Polynomial ℂ := ∑ S : Finset (Fin m), Polynomial.monomial S.card (u (vS S))
    have hQ_eval : ∀ t : ℂ, Q.eval t = u (fun _ : Fin m ↦ t • e₁ + e₂) := by
      intro t
      have hadd := u.map_add_univ (fun _ : Fin m ↦ t • e₁) (fun _ : Fin m ↦ e₂)
      have hlhs : ((fun _ : Fin m ↦ t • e₁) + (fun _ : Fin m ↦ e₂)) =
          (fun _ : Fin m ↦ t • e₁ + e₂) := rfl
      rw [hlhs] at hadd
      have heval_sum : Q.eval t =
          ∑ S : Finset (Fin m), (Polynomial.monomial S.card (u (vS S))).eval t := by
        simpa only [Polynomial.coe_evalRingHom] using
          map_sum (Polynomial.evalRingHom t)
            (fun S : Finset (Fin m) ↦ Polynomial.monomial S.card (u (vS S))) Finset.univ
      rw [hadd, heval_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Polynomial.eval_monomial]
      have hpw : S.piecewise (fun _ : Fin m ↦ t • e₁) (fun _ : Fin m ↦ e₂) =
          fun i : Fin m ↦ (if i ∈ S then t else 1) • vS S i := by
        ext i; by_cases hi : i ∈ S <;> simp [vS, hi]
      rw [hpw, u.map_smul_univ]
      simp_rw [RingHom.id_apply]
      have hprod : (∏ x : Fin m, if x ∈ S then t else 1) = t ^ S.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.prod_const]
      rw [hprod, smul_eq_mul, mul_comm]
    have hQ_coeff : Q.coeff m = u (fun _ : Fin m ↦ e₁) := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
      have hcard : ∀ S : Finset (Fin m), m = S.card ↔ S = Finset.univ := fun S ↦ by
        rw [eq_comm]
        simpa using Finset.card_eq_iff_eq_univ S
      simp_rw [hcard]
      rw [Finset.sum_ite_eq' Finset.univ]
      simp [vS]
    have hdeg_pos : 0 < Q.degree := by
      refine Polynomial.natDegree_pos_iff_degree_pos.mp ?_
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
        (Polynomial.le_natDegree_of_ne_zero (hQ_coeff.symm ▸ hu₁))
    obtain ⟨t₀, ht₀⟩ := Complex.exists_root hdeg_pos
    let w : X := t₀ • e₁ + e₂
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hcomb : ∑ i : Fin 2, (![t₀, (1 : ℂ)] i) • (![e₁, e₂] i) = 0 := by
        simpa [Fin.sum_univ_two, w] using hw0
      have h10 := Fintype.linearIndependent_iff.mp hli ![t₀, (1 : ℂ)] hcomb 1
      exact one_ne_zero h10
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let c : ℂ := ((‖w‖ : ℂ))⁻¹
    refine ⟨c • w, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hwnorm.le, inv_mul_cancel₀ hwnorm.ne']
    · have huw : u (fun _ : Fin m ↦ w) = 0 := by
        rw [← hQ_eval t₀]
        exact ht₀
      rw [u.map_smul_univ (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ w), huw, smul_zero]

/-- **Projective sphere zero locus for multilinear forms**: on any complex normed space `X` with
`1 < Module.rank ℂ X`, every positive-degree `m`-linear form (`1 ≤ m`) vanishes on the diagonal at
some unit vector `z₀ ∈ Metric.sphere (0 : X) 1`. -/
theorem exists_mem_sphere_multilinear_diag_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (hX : 1 < Module.rank ℂ X) (u : (Fin m → X) →ₘₗ[ℂ] ℂ) :
    ∃ z₀ ∈ Metric.sphere (0 : X) 1, u (fun _ : Fin m ↦ z₀) = 0 := by
  have h2 : ((2 : ℕ) : Cardinal) ≤ Module.rank ℂ X := by
    have h1 : ((1 : ℕ) : Cardinal) < Module.rank ℂ X := by simpa using hX
    have h12 : ((2 : ℕ) : Cardinal) = ((1 : ℕ) : Cardinal) + 1 := by norm_num
    rw [h12]
    exact Cardinal.natCast_add_one_le_iff.mpr h1
  obtain ⟨v, hv⟩ := (Module.le_rank_iff (R := ℂ) (M := X) (n := 2)).mp h2
  have hv_eq : ![v 0, v 1] = v := by
    ext i; fin_cases i <;> rfl
  exact exists_mem_sphere_multilinear_diag_eq_zero_of_linearIndependent hm u (hv_eq.symm ▸ hv)

/-- Every positive-degree homogeneous Taylor term `Complex.homogeneousTerm φ m` (`1 ≤ m`) of a
scalar mapping `φ : X → ℂ` vanishes at some unit vector `z₀ ∈ Metric.sphere (0 : X) 1` whenever
`e₁, e₂ : X` are linearly independent over `ℂ`. -/
theorem exists_mem_sphere_homogeneousTerm_eq_zero_of_linearIndependent {m : ℕ} (hm : 1 ≤ m)
    (φ : X → ℂ) {e₁ e₂ : X} (hli : LinearIndependent ℂ ![e₁, e₂]) :
    ∃ z₀ ∈ Metric.sphere (0 : X) 1, homogeneousTerm φ m z₀ = 0 := by
  obtain ⟨z₀, hz₀, hzero⟩ := exists_mem_sphere_multilinear_diag_eq_zero_of_linearIndependent hm
    (iteratedFDeriv ℂ m φ 0).toMultilinearMap hli
  refine ⟨z₀, hz₀, ?_⟩
  rw [homogeneousTerm_def]
  change (m.factorial : ℂ)⁻¹ • (iteratedFDeriv ℂ m φ 0).toMultilinearMap (fun _ ↦ z₀) = 0
  rw [hzero, smul_zero]

/-- **Projective sphere zero locus of positive-degree homogeneous Taylor polynomials**: on any
complex normed space `X` with `1 < Module.rank ℂ X`, for every `1 ≤ m` and every scalar mapping
`φ : X → ℂ` there exists a unit vector `z₀ ∈ Metric.sphere (0 : X) 1` such that
`Complex.homogeneousTerm φ m z₀ = 0`. -/
theorem exists_mem_sphere_homogeneousTerm_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (hX : 1 < Module.rank ℂ X) (φ : X → ℂ) :
    ∃ z₀ ∈ Metric.sphere (0 : X) 1, homogeneousTerm φ m z₀ = 0 := by
  obtain ⟨z₀, hz₀, hzero⟩ := exists_mem_sphere_multilinear_diag_eq_zero hm hX
    (iteratedFDeriv ℂ m φ 0).toMultilinearMap
  refine ⟨z₀, hz₀, ?_⟩
  rw [homogeneousTerm_def]
  change (m.factorial : ℂ)⁻¹ • (iteratedFDeriv ℂ m φ 0).toMultilinearMap (fun _ ↦ z₀) = 0
  rw [hzero, smul_zero]

end UnitNormingAndSphereZeros

/-! ### Infinite-dimensional Hilbert-space benchmarks and sharpness counterexamples -/

section Benchmarks

private noncomputable def lpTwoEvalLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma lpTwoEvalLM_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpTwoEvalLM i x = x i := rfl

private noncomputable def lpTwoEvalCLM (i : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
  (lpTwoEvalLM i).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x i

/-- Canonical non-constant quadratic entire map $Q(x) = x_0^2 + x_1^2$ on the infinite-dimensional
complex Hilbert space $\ell^2(\mathbb{N}; \mathbb{C})$. -/
noncomputable def hilbertQuadPoly (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℂ :=
  (x 0) ^ 2 + (x 1) ^ 2

/-- Explicit formula for `Complex.hilbertQuadPoly`. -/
theorem hilbertQuadPoly_def (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    hilbertQuadPoly x = (x 0) ^ 2 + (x 1) ^ 2 := by rfl

@[simp, grind =]
theorem hilbertQuadPoly_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    hilbertQuadPoly x = (x 0) ^ 2 + (x 1) ^ 2 := by rfl

/-- `Complex.hilbertQuadPoly` is complex Fréchet differentiable everywhere on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem differentiable_hilbertQuadPoly : Differentiable ℂ hilbertQuadPoly := by
  have heq : hilbertQuadPoly = fun x ↦ (lpTwoEvalCLM 0 x) ^ 2 + (lpTwoEvalCLM 1 x) ^ 2 := rfl
  rw [heq]
  exact ((lpTwoEvalCLM 0).differentiable.pow 2).add ((lpTwoEvalCLM 1).differentiable.pow 2)

/-- `Complex.hilbertQuadPoly` is complex analytic on all of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem analyticOnNhd_hilbertQuadPoly :
    AnalyticOnNhd ℂ hilbertQuadPoly Set.univ :=
  differentiable_hilbertQuadPoly.analyticOnNhd_of_completeSpace

/-- Value of `Complex.hilbertQuadPoly` at `0`. -/
theorem hilbertQuadPoly_zero : hilbertQuadPoly 0 = 0 := by
  simp [hilbertQuadPoly_apply]

/-- Non-constancy witness: `Complex.hilbertQuadPoly` takes value `1` at the first standard unit
basis vector of `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem hilbertQuadPoly_single_zero :
    hilbertQuadPoly (lp.single 2 0 (1 : ℂ)) = 1 := by
  simp [hilbertQuadPoly_apply]

/-- `Complex.hilbertQuadPoly` is bounded in modulus by `2` on the open unit ball of
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem norm_hilbertQuadPoly_le_two_on_ball {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) :
    ‖hilbertQuadPoly x‖ ≤ 2 := by
  rw [hilbertQuadPoly_apply]
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  have h0 : ‖x 0‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num) x 0).trans hx1
  have h1 : ‖x 1‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num) x 1).trans hx1
  calc
    ‖(x 0) ^ 2 + (x 1) ^ 2‖ ≤ ‖(x 0) ^ 2‖ + ‖(x 1) ^ 2‖ := norm_add_le _ _
    _ = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [norm_pow, norm_pow]
    _ ≤ 1 ^ 2 + 1 ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h0 2)
        (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    _ = 2 := by norm_num

/-- The degree-`2` homogeneous Taylor term of `Complex.hilbertQuadPoly` recovers
`Complex.hilbertQuadPoly` everywhere on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem homogeneousTerm_two_hilbertQuadPoly (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    homogeneousTerm hilbertQuadPoly 2 x = hilbertQuadPoly x := by
  rw [← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm
    differentiable_hilbertQuadPoly.differentiableOn univ_mem 2 x]
  have hray : (fun t : ℂ ↦ hilbertQuadPoly (t • x)) = fun t : ℂ ↦ hilbertQuadPoly x * t ^ 2 := by
    ext t; simp [hilbertQuadPoly_apply]; ring
  rw [hray, iteratedDeriv_const_mul_field]
  have hderiv : iteratedDeriv 2 (fun t : ℂ ↦ t ^ 2) 0 = 2 := by
    simp
  rw [hderiv, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- The sequence space `lp (fun _ : ℕ ↦ ℂ) 2` has complex rank strictly greater than `1`. -/
theorem one_lt_rank_lp_two_nat :
    1 < Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
  have hli : LinearIndependent ℂ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have h0 := congr_arg (lpTwoEvalLM 0) hc
      rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul] at h0
      simpa [e₀, e₁] using h0
    · have h1 := congr_arg (lpTwoEvalLM 1) hc
      rw [map_sum, map_zero, Fin.sum_univ_two, map_smul, map_smul] at h1
      simpa [e₀, e₁] using h1
  have hle : ((2 : ℕ) : Cardinal) ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    (Module.le_rank_iff (R := ℂ) (M := lp (fun _ : ℕ ↦ ℂ) 2) (n := 2)).mpr ⟨![e₀, e₁], hli⟩
  exact lt_of_lt_of_le (by norm_num) hle

/-- Projective sphere zero witness on `lp (fun _ : ℕ ↦ ℂ) 2`: `Complex.hilbertQuadPoly` vanishes
at some unit vector on `Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1`. -/
theorem exists_mem_sphere_hilbertQuadPoly_eq_zero :
    ∃ z₀ ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1, hilbertQuadPoly z₀ = 0 := by
  obtain ⟨z₀, hz₀, h0⟩ :=
    exists_mem_sphere_homogeneousTerm_eq_zero (m := 2) (by omega) one_lt_rank_lp_two_nat
      hilbertQuadPoly
  exact ⟨z₀, hz₀, (homogeneousTerm_two_hilbertQuadPoly z₀) ▸ h0⟩

/-- Complex conjugation `starRingEnd ℂ` is smooth of all orders over `ℝ`. -/
theorem contDiff_real_conj : ContDiff ℝ (⊤ : WithTop ℕ∞) (starRingEnd ℂ) :=
  Complex.conjCLE.contDiff

/-- Negative non-tautology benchmark: complex conjugation `starRingEnd ℂ` is not complex
differentiable at `0`. -/
theorem not_differentiableAt_conj_zero : ¬ DifferentiableAt ℂ (starRingEnd ℂ) 0 := by
  intro hd
  let L : ℂ →L[ℂ] ℂ := fderiv ℂ (starRingEnd ℂ) 0
  have hR1 : HasFDerivAt (starRingEnd ℂ) (L.restrictScalars ℝ) 0 :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hR2 : HasFDerivAt (starRingEnd ℂ) Complex.conjCLE.toContinuousLinearMap 0 :=
    Complex.conjCLE.hasFDerivAt
  have heq : L.restrictScalars ℝ = Complex.conjCLE.toContinuousLinearMap := hR1.unique hR2
  have h1 : L 1 = 1 := by
    have := DFunLike.congr_fun heq 1
    simpa using this
  have hI : L Complex.I = -Complex.I := by
    have := DFunLike.congr_fun heq Complex.I
    simpa using this
  have hI_lin : L Complex.I = Complex.I := by
    have hsmul : L (Complex.I • (1 : ℂ)) = Complex.I • L 1 := L.map_smul Complex.I 1
    simpa [h1] using hsmul
  have hcontra : (1 : ℂ) = -1 := by
    have h2 : Complex.I * 1 = Complex.I * (-1) := by
      simpa using hI_lin.symm.trans hI
    exact mul_left_cancel₀ Complex.I_ne_zero h2
  norm_num at hcontra

/-- Negative non-tautology benchmark: complex conjugation `starRingEnd ℂ` is not complex analytic
at `0`. -/
theorem not_analyticAt_conj_zero : ¬ AnalyticAt ℂ (starRingEnd ℂ) 0 :=
  fun ha ↦ not_differentiableAt_conj_zero ha.differentiableAt

/-- For every `m : ℕ`, the `m`-th homogeneous Taylor term of `fun z : ℂ ↦ z ^ m` is `z ^ m`. -/
theorem homogeneousTerm_monomial_self (m : ℕ) (z : ℂ) :
    homogeneousTerm (fun w : ℂ ↦ w ^ m) m z = z ^ m := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ m) Set.univ := fun w _ ↦
    (differentiableAt_id.pow m).differentiableWithinAt
  rw [← inv_factorial_mul_iteratedDeriv_ray_eq_homogeneousTerm hdiff univ_mem m z]
  have hray : (fun t : ℂ ↦ (t • z) ^ m) = fun t : ℂ ↦ z ^ m * t ^ m := by
    ext t; simp [mul_pow, mul_comm]
  rw [hray, iteratedDeriv_const_mul_field]
  have hderiv : iteratedDeriv m (fun t : ℂ ↦ t ^ m) 0 = (m.factorial : ℂ) := by
    simpa using (iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := m) (m := m))
  have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [hderiv]
  field_simp [hfact]

/-- Sharpness of `1 < Module.rank ℂ X` in `Complex.exists_mem_sphere_homogeneousTerm_eq_zero`: on
`ℂ` (complex dimension `1`), `homogeneousTerm (fun w : ℂ ↦ w ^ m) m z ≠ 0` for every `z` on the
unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem homogeneousTerm_monomial_ne_zero_on_sphere (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    homogeneousTerm (fun w : ℂ ↦ w ^ m) m z ≠ 0 := by
  rw [homogeneousTerm_monomial_self]
  exact pow_ne_zero m (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ one_ne_zero))

end Benchmarks

end Complex

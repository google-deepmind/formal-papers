/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.ConvexInterpolation.Classes

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Taylor–Hendrickx–Glineur Convex Interpolation and Ball–Halfspace Intersection

Constructive proof under standard Lean axioms of the Taylor–Hendrickx–Glineur interpolation
theorem for `PaperLib.Optimization.IsSmoothStronglyConvex` ($\mathcal{F}_{\mu, L}(H)$ across
$0 \le \mu < L \le \infty$), together with the two-point minimizer–subgradient interpolation
equivalence for `PaperLib.Optimization.IsSmoothStronglyConvexMin` ($\mathcal{M}_{\mu, L}(x^\star)$),
its Euclidean ball reformulation for finite $L$, and finite-family ball-sum and ball–halfspace
intersection characterizations on real inner product spaces.

## Main definitions

- `PaperLib.Optimization.thgInterpolable`: Taylor–Hendrickx–Glineur quadratic interpolation
  predicate on finite sample families.
- `PaperLib.Optimization.interpolableMinCond`: minimizer–subgradient interpolation condition.

## Main results

- **Taylor–Hendrickx–Glineur interpolation**: `PaperLib.Optimization.thgInterpolable_def`,
  `PaperLib.Optimization.thgInterpolable_top_iff`,
  `PaperLib.Optimization.thgInterpolable_coe_iff`,
  `PaperLib.Optimization.exists_isSmoothStronglyConvex_interpolant_iff`.
- **Minimizer–subgradient interpolation**: `PaperLib.Optimization.interpolableMinCond_def`,
  `PaperLib.Optimization.interpolableMinCond_top_iff`,
  `PaperLib.Optimization.interpolableMinCond_coe_iff`,
  `PaperLib.Optimization.interpolableMinCond_coe_iff_ball`,
  `PaperLib.Optimization.exists_isSmoothStronglyConvexMin_mem_subdifferential_iff`,
  `PaperLib.Optimization.exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball`.
- **Finite ball-sum and ball–halfspace intersection**:
  `PaperLib.Optimization.exists_sum_eq_zero_ball_iff`,
  `PaperLib.Optimization.exists_mem_ball_pair_iff`,
  `PaperLib.Optimization.exists_ball_sum_halfspace_iff`,
  `PaperLib.Optimization.exists_mem_ball_halfspace_iff`.

## References

- A. B. Taylor, J. M. Hendrickx, F. Glineur, *Smooth strongly convex interpolation and exact
  worst-case performance of first-order methods*, Math. Program. **161** (2017), 307–345,
  doi:10.1007/s10107-016-1009-3.
- Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer (2018),
  doi:10.1007/978-3-319-91578-4.
- A. Beck, *First-Order Methods in Optimization*, SIAM (2017), doi:10.1137/1.9781611974997.
* Moslem Zamani, François Glineur, Julien M. Hendrickx, *On the Set of Possible Minimizers of a
  Sum of Convex Functions*, arXiv:2403.05467 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Taylor–Hendrickx–Glineur interpolation conditions -/

section THGInterpolation

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Taylor–Hendrickx–Glineur necessary and sufficient quadratic interpolation conditions on a
finite family `{(x i, g i, f i)}_{i ∈ s}` for the class
`PaperLib.Optimization.IsSmoothStronglyConvex μ L` (`0 ≤ μ < L ≤ ∞`). -/
@[expose] def thgInterpolable (s : Finset ι) (μ : ℝ) (L : WithTop ℝ)
    (x g : ι → H) (f : ι → ℝ) : Prop :=
  match L with
  | ⊤ => ∀ i ∈ s, ∀ j ∈ s, (μ / 2) * ‖x i - x j‖ ^ 2 ≤ f i - f j - ⟪g j, x i - x j⟫_ℝ
  | (L₀ : ℝ) =>
      ∀ i ∈ s, ∀ j ∈ s,
        (1 - μ / L₀)⁻¹ *
            (‖g i - g j‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x i - x j‖ ^ 2 -
              (μ / L₀) * ⟪g i - g j, x i - x j⟫_ℝ) ≤
          f i - f j - ⟪g j, x i - x j⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.thgInterpolable`. -/
theorem thgInterpolable_def (s : Finset ι) (μ : ℝ) (L : WithTop ℝ)
    (x g : ι → H) (f : ι → ℝ) :
    thgInterpolable s μ L x g f =
      match L with
      | ⊤ => ∀ i ∈ s, ∀ j ∈ s, (μ / 2) * ‖x i - x j‖ ^ 2 ≤ f i - f j - ⟪g j, x i - x j⟫_ℝ
      | (L₀ : ℝ) =>
          ∀ i ∈ s, ∀ j ∈ s,
            (1 - μ / L₀)⁻¹ *
                (‖g i - g j‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x i - x j‖ ^ 2 -
                  (μ / L₀) * ⟪g i - g j, x i - x j⟫_ℝ) ≤
              f i - f j - ⟪g j, x i - x j⟫_ℝ := rfl

/-- Characterization of `PaperLib.Optimization.thgInterpolable` at `L = ⊤`. -/
@[grind =]
theorem thgInterpolable_top_iff {s : Finset ι} {μ : ℝ} {x g : ι → H} {f : ι → ℝ} :
    thgInterpolable s μ ⊤ x g f ↔
      ∀ i ∈ s, ∀ j ∈ s, (μ / 2) * ‖x i - x j‖ ^ 2 ≤ f i - f j - ⟪g j, x i - x j⟫_ℝ := Iff.rfl

/-- Characterization of `PaperLib.Optimization.thgInterpolable` at a finite `L₀ : ℝ`. -/
@[grind =]
theorem thgInterpolable_coe_iff {s : Finset ι} {μ L₀ : ℝ} {x g : ι → H} {f : ι → ℝ} :
    thgInterpolable s μ (L₀ : WithTop ℝ) x g f ↔
      ∀ i ∈ s, ∀ j ∈ s,
        (1 - μ / L₀)⁻¹ *
            (‖g i - g j‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x i - x j‖ ^ 2 -
              (μ / L₀) * ⟪g i - g j, x i - x j⟫_ℝ) ≤
          f i - f j - ⟪g j, x i - x j⟫_ℝ := Iff.rfl

private lemma thg_quad_identity {μ L₀ : ℝ} (hL₀ : L₀ ≠ 0) (hM : L₀ - μ ≠ 0)
    (dx dg : H) :
    (1 - μ / L₀)⁻¹ *
        (‖dg‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖dx‖ ^ 2 - (μ / L₀) * ⟪dg, dx⟫_ℝ) =
      (2 * (L₀ - μ))⁻¹ * ‖dg - μ • dx‖ ^ 2 + (μ / 2) * ‖dx‖ ^ 2 := by
  rw [norm_sub_sq_real dg (μ • dx), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hL₀, hM]
  ring

private lemma thg_shift_identity (μ : ℝ) (xi xj _ gj : H) (fi fj : ℝ) :
    (fi - (μ / 2) * ‖xi‖ ^ 2) - (fj - (μ / 2) * ‖xj‖ ^ 2) -
        ⟪gj - μ • xj, xi - xj⟫_ℝ =
      fi - fj - ⟪gj, xi - xj⟫_ℝ - (μ / 2) * ‖xi - xj‖ ^ 2 := by
  have h1 : ⟪gj - μ • xj, xi - xj⟫_ℝ =
      ⟪gj, xi - xj⟫_ℝ - μ * (⟪xj, xi⟫_ℝ - ‖xj‖ ^ 2) := by
    simp_rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h2 : ‖xi - xj‖ ^ 2 = ‖xi‖ ^ 2 - 2 * ⟪xi, xj⟫_ℝ + ‖xj‖ ^ 2 := norm_sub_sq_real xi xj
  rw [h1, h2, real_inner_comm xi xj]
  ring

private lemma cocoercive_of_convexOn_hasLipschitzGrad
    {ψ : H → ℝ} {g : H → H} {M : ℝ} (hM : 0 < M)
    (hconv : ConvexOn ℝ Set.univ ψ) (hLip : TauCeti.HasLipschitzGrad M ψ g)
    (x y : H) :
    (2 * M)⁻¹ * ‖g x - g y‖ ^ 2 ≤ ψ x - ψ y - ⟪g y, x - y⟫_ℝ := by
  let z : H := x - M⁻¹ • (g x - g y)
  have hsub : g y ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (ψ w : EReal)) y :=
    (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      hconv (hLip.hasFDerivAt y)).mpr rfl
  have hlow : ψ y + ⟪g y, z - y⟫_ℝ ≤ ψ z := by
    have h := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) ψ).1 hsub z
    simpa only [innerₗ_apply_apply, real_inner_comm] using h
  have hupp : ψ z ≤ ψ x + ⟪g x, z - x⟫_ℝ + (M / 2) * ‖z - x‖ ^ 2 :=
    hLip.apply_le_add_inner_add_div_norm_sq x z
  have hzx : z - x = -(M⁻¹ • (g x - g y)) := by
    dsimp only [z]
    abel
  have hzy : z - y = (x - y) - M⁻¹ • (g x - g y) := by
    dsimp only [z]
    abel
  have hid1 : ⟪g y, z - y⟫_ℝ = ⟪g y, x - y⟫_ℝ - M⁻¹ * ⟪g y, g x - g y⟫_ℝ := by
    rw [hzy, inner_sub_right, real_inner_smul_right]
  have hid2 : ⟪g x, z - x⟫_ℝ = -(M⁻¹ * ⟪g x, g x - g y⟫_ℝ) := by
    rw [hzx, inner_neg_right, real_inner_smul_right]
  have hid3 : ‖z - x‖ ^ 2 = M⁻¹ ^ 2 * ‖g x - g y‖ ^ 2 := by
    rw [hzx, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), mul_pow]
  have hid4 : ⟪g x, g x - g y⟫_ℝ - ⟪g y, g x - g y⟫_ℝ = ‖g x - g y‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hid5 : M⁻¹ * ⟪g x, g x - g y⟫_ℝ - M⁻¹ * ⟪g y, g x - g y⟫_ℝ = M⁻¹ * ‖g x - g y‖ ^ 2 := by
    rw [← mul_sub, hid4]
  have hcomb : (M⁻¹ - (M / 2) * M⁻¹ ^ 2) * ‖g x - g y‖ ^ 2 ≤ ψ x - ψ y - ⟪g y, x - y⟫_ℝ := by
    calc (M⁻¹ - (M / 2) * M⁻¹ ^ 2) * ‖g x - g y‖ ^ 2 =
          M⁻¹ * ‖g x - g y‖ ^ 2 - (M / 2) * (M⁻¹ ^ 2 * ‖g x - g y‖ ^ 2) := by ring
      _ = (M⁻¹ * ⟪g x, g x - g y⟫_ℝ - M⁻¹ * ⟪g y, g x - g y⟫_ℝ) - (M / 2) * ‖z - x‖ ^ 2 := by
          rw [← hid3, ← hid5]
      _ ≤ ψ x - ψ y - ⟪g y, x - y⟫_ℝ := by linarith
  have hcoeff : M⁻¹ - (M / 2) * M⁻¹ ^ 2 = (2 * M)⁻¹ := by
    field_simp [hM.ne']
    ring
  rwa [hcoeff] at hcomb

private lemma interpolable_of_isSmoothStronglyConvex
    [CompleteSpace H] {s : Finset ι} {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ)
    (hμL : (μ : WithTop ℝ) < L) {x g : ι → H} {f : ι → ℝ} {φ : H → EReal}
    (hφ : IsSmoothStronglyConvex μ L φ)
    (hval : ∀ i ∈ s, φ (x i) = (f i : EReal))
    (hsub : ∀ i ∈ s, g i ∈ TauCeti.subdifferential (innerₗ H) φ (x i)) :
    thgInterpolable s μ L x g f := by
  rcases eq_or_ne L ⊤ with rfl | hL_ne
  · rw [thgInterpolable_top_iff]
    intro i hi j hj
    have hsc := hφ.stronglyConvex.toReal_add_inner_add_sq_le (hsub j hj)
      (by rw [hval i hi]; exact EReal.coe_ne_top _)
    rw [hval i hi, hval j hj, EReal.toReal_coe, EReal.toReal_coe, real_inner_comm] at hsc
    linarith
  · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
    have hμL₀ : μ < L₀ := WithTop.coe_lt_coe.mp hμL
    have hL₀_pos : 0 < L₀ := hμ.trans_lt hμL₀
    have hM_pos : 0 < L₀ - μ := sub_pos.mpr hμL₀
    obtain ⟨hsc, hfin, gφ, hLip⟩ :=
      (isSmoothStronglyConvex_coe_iff_hasLipschitzGrad hμ hL₀_pos.le).mp hφ
    have hdom : {z : H | φ z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun z ↦ (hfin z).2
    have hφ_conv : ConvexOn ℝ Set.univ (fun z ↦ (φ z).toReal) :=
      hdom ▸ TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
    let ψ : H → ℝ := fun z ↦ (φ z).toReal - (μ / 2) * ‖z‖ ^ 2
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      have hsc_on := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hφ.ne_bot).mp hsc
      rw [hdom] at hsc_on
      exact strongConvexOn_iff_convex.mp hsc_on
    have hquad_fd : ∀ z : H,
        HasFDerivAt (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) (innerSL ℝ (μ • z)) z := fun z ↦ by
      have hsq : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
        simpa using (hasFDerivAt_id z).norm_sq
      convert hsq.const_mul (μ / 2) using 1
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      ring
    have hψ_Lip : TauCeti.HasLipschitzGrad (L₀ - μ) ψ (fun z ↦ gφ z - μ • z) := by
      refine ⟨hM_pos.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · convert (hLip.hasFDerivAt z).sub (hquad_fd z) using 1
        ext v
        simp [innerSL_apply_apply]
      · have hsm : VariationalAnalysis.IsStronglySmoothWith L₀ φ :=
          VariationalAnalysis.isStronglySmoothWith_of_hasLipschitzGrad hfin hLip
        have hsm_ψ : VariationalAnalysis.IsStronglySmoothWith (L₀ - μ)
            (fun w ↦ (ψ w : EReal)) := by
          rw [VariationalAnalysis.isStronglySmoothWith_iff]
          refine ⟨fun w ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ?_⟩
          have hfun_eq : (fun w : H ↦ ((L₀ - μ) / 2) * ‖w‖ ^ 2 - ((ψ w : EReal)).toReal) =
              fun w : H ↦ (L₀ / 2) * ‖w‖ ^ 2 - (φ w).toReal := by
            ext w
            dsimp only [ψ]
            rw [EReal.toReal_coe]
            ring
          rw [hfun_eq]
          exact hsm.2
        have hprop_ψ : VariationalAnalysis.IsProperPotential (fun w ↦ (ψ w : EReal)) :=
          ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
        have hg0_ψ := TauCeti.inGamma0_coe_of_convexOn hψ_conv
          (hLip.continuous.sub ((continuous_const).mul (continuous_norm.pow 2)))
        obtain ⟨_, gψ, hLipψ⟩ :=
          ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg
            hprop_ψ hg0_ψ.convex_epigraph hg0_ψ.lowerSemicontinuous hM_pos.le).out 1 2).mp hsm_ψ
        have heq : ∀ z : H, gφ z - μ • z = gψ z := fun z ↦ by
          have hs : gφ z - μ • z ∈ TauCeti.subdifferential (innerₗ H)
              (fun w ↦ (ψ w : EReal)) z :=
            (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
              (g := fun w ↦ gφ w - μ • w) hψ_conv (by
                convert (hLip.hasFDerivAt z).sub (hquad_fd z) using 1
                ext v
                simp [innerSL_apply_apply])).mpr rfl
          exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
            hψ_conv (hLipψ.hasFDerivAt z)).mp hs
        simpa only [heq] using hLipψ.lipschitz z₁ z₂
    have hφ_eq : φ = fun z ↦ ((φ z).toReal : EReal) :=
      funext fun z ↦ (EReal.coe_toReal (hfin z).2 (hfin z).1).symm
    have hg_eq : ∀ i ∈ s, g i = gφ (x i) := fun i hi ↦ by
      have hsi := hsub i hi
      rw [hφ_eq] at hsi
      exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        hφ_conv (hLip.hasFDerivAt (x i))).mp hsi
    rw [thgInterpolable_coe_iff]
    intro i hi j hj
    have hc := cocoercive_of_convexOn_hasLipschitzGrad hM_pos hψ_conv hψ_Lip (x i) (x j)
    have hfi : (φ (x i)).toReal = f i := by rw [hval i hi, EReal.toReal_coe]
    have hfj : (φ (x j)).toReal = f j := by rw [hval j hj, EReal.toReal_coe]
    have hgi : gφ (x i) = g i := (hg_eq i hi).symm
    have hgj : gφ (x j) = g j := (hg_eq j hj).symm
    dsimp only [ψ] at hc
    rw [hfi, hfj, hgi, hgj,
      show (g i - μ • x i) - (g j - μ • x j) = (g i - g j) - μ • (x i - x j) by module,
      thg_shift_identity μ (x i) (x j) (g i) (g j) (f i) (f j)] at hc
    rw [thg_quad_identity hL₀_pos.ne' hM_pos.ne' (x i - x j) (g i - g j)]
    linarith

private lemma interpolant_of_thgInterpolable
    [CompleteSpace H] {s : Finset ι} {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ)
    (hμL : (μ : WithTop ℝ) < L) {x g : ι → H} {f : ι → ℝ}
    (hint : thgInterpolable s μ L x g f) :
    ∃ φ : H → EReal, IsSmoothStronglyConvex μ L φ ∧
      ∀ i ∈ s, φ (x i) = (f i : EReal) ∧ g i ∈ TauCeti.subdifferential (innerₗ H) φ (x i) := by
  by_cases hne : s.Nonempty
  · have hquad_fderiv : ∀ z : H,
        HasFDerivAt (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) (innerSL ℝ (μ • z)) z := fun z ↦ by
      have hsq : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
        simpa using (hasFDerivAt_id z).norm_sq
      convert hsq.const_mul (μ / 2) using 1
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
      ring
    have hquad_conv : ConvexOn ℝ Set.univ (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) := by
      have hsc : StrongConvexOn Set.univ μ (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2) := by
        rw [strongConvexOn_iff_convex]
        have hzero : (fun w : H ↦ (μ / 2) * ‖w‖ ^ 2 - μ / 2 * ‖w‖ ^ 2) = fun _ ↦ 0 := by
          ext w; ring
        rw [hzero]
        exact convexOn_const 0 convex_univ
      exact hsc.convexOn (fun r ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg r))
    rcases eq_or_ne L ⊤ with rfl | hL_ne
    · rw [thgInterpolable_top_iff] at hint
      let fh : ι → ℝ := fun j ↦ f j - (μ / 2) * ‖x j‖ ^ 2
      let gh : ι → H := fun j ↦ g j - μ • x j
      have hfeas : ∀ i ∈ s, ∀ j ∈ s, fh j + ⟪gh j, x i - x j⟫_ℝ ≤ fh i := fun i hi j hj ↦ by
        have hij := hint i hi j hj
        dsimp only [fh, gh]
        linarith [thg_shift_identity μ (x i) (x j) (g i) (g j) (f i) (f j)]
      let h : H → ℝ := TauCeti.maxAffineFun s hne fh gh x
      let φreal : H → ℝ := fun z ↦ h z + (μ / 2) * ‖z‖ ^ 2
      let φ : H → EReal := fun z ↦ (φreal z : EReal)
      have hφ_conv : ConvexOn ℝ Set.univ φreal :=
        (TauCeti.convexOn_maxAffineFun hne fh gh x).add hquad_conv
      have hφ_cont : Continuous φreal :=
        (TauCeti.continuous_maxAffineFun hne fh gh x).add
          (continuous_const.mul (continuous_norm.pow 2))
      have hφ_ssc : IsSmoothStronglyConvex μ ⊤ φ := by
        refine ⟨TauCeti.inGamma0_coe_of_convexOn hφ_conv hφ_cont, ?_,
          isSubgradLipschitz_top_iff.mpr trivial⟩
        rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
        have hsub_eq : (fun z : H ↦ φreal z - μ / 2 * ‖z‖ ^ 2) = h := by
          ext z; dsimp only [φreal]; ring
        rw [hsub_eq]
        exact TauCeti.convexOn_maxAffineFun hne fh gh x
      refine ⟨φ, hφ_ssc, fun i hi ↦ ⟨?_, ?_⟩⟩
      · have hhi : h (x i) = fh i :=
          TauCeti.maxAffineFun_eq_of_forall_add_inner_le hne hfeas hi
        dsimp only [φ, φreal]
        rw [hhi]
        dsimp only [fh]
        ring_nf
      · have hi_act : i ∈ TauCeti.activeMaxAffineSet s hne fh gh x (x i) :=
          (TauCeti.mem_activeMaxAffineSet_iff hne fh gh x).2
            ⟨hi, by rw [TauCeti.maxAffineFun_eq_of_forall_add_inner_le hne hfeas hi,
              sub_self, inner_zero_right, add_zero]⟩
        have hgh_sub := TauCeti.mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet
          hne fh gh x hi_act
        have hq_sub : μ • x i ∈ TauCeti.subdifferential (innerₗ H)
            (fun w : H ↦ (((μ / 2) * ‖w‖ ^ 2 : ℝ) : EReal)) (x i) :=
          (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
            hquad_conv (hquad_fderiv (x i))).mpr rfl
        rw [TauCeti.mem_subdifferential_coe_iff] at hgh_sub hq_sub ⊢
        intro y
        have h1 := hgh_sub y
        have h2 := hq_sub y
        dsimp only [φreal, h, gh] at h1 h2 ⊢
        rw [innerₗ_apply_apply] at h1 h2 ⊢
        rw [inner_sub_right] at h1
        linarith
    · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
      have hμL₀ : μ < L₀ := WithTop.coe_lt_coe.mp hμL
      have hL₀_pos : 0 < L₀ := hμ.trans_lt hμL₀
      have hM_pos : 0 < L₀ - μ := sub_pos.mpr hμL₀
      rw [thgInterpolable_coe_iff] at hint
      let M : ℝ := L₀ - μ
      let τ : ℝ≥0 := Real.toNNReal M⁻¹
      have hτ_coe : (τ : ℝ) = M⁻¹ := Real.coe_toNNReal M⁻¹ (inv_nonneg.2 hM_pos.le)
      have hτ_pos : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hM_pos)
      let gh : ι → H := fun j ↦ g j - μ • x j
      let xt : ι → H := fun j ↦ x j - M⁻¹ • gh j
      let ft : ι → ℝ := fun j ↦ f j - (μ / 2) * ‖x j‖ ^ 2 - (2 * M)⁻¹ * ‖gh j‖ ^ 2
      have hfeas : ∀ i ∈ s, ∀ j ∈ s, ft j + ⟪gh j, xt i - xt j⟫_ℝ ≤ ft i := fun i hi j hj ↦ by
        have hij := hint i hi j hj
        rw [thg_quad_identity hL₀_pos.ne' hM_pos.ne' (x i - x j) (g i - g j)] at hij
        have hdiff_gh : (g i - g j) - μ • (x i - x j) = gh i - gh j := by
          dsimp only [gh]; module
        have hdiff_xt : xt i - xt j = (x i - x j) - M⁻¹ • (gh i - gh j) := by
          dsimp only [xt]; module
        have hinner_xt : ⟪gh j, xt i - xt j⟫_ℝ =
            ⟪gh j, x i - x j⟫_ℝ - M⁻¹ * ⟪gh j, gh i - gh j⟫_ℝ := by
          rw [hdiff_xt, inner_sub_right, real_inner_smul_right]
        have hnorm_gh : ‖gh i - gh j‖ ^ 2 =
            ‖gh i‖ ^ 2 - 2 * ⟪gh j, gh i - gh j⟫_ℝ - ‖gh j‖ ^ 2 := by
          have hid : ‖gh i‖ ^ 2 = ‖gh j + (gh i - gh j)‖ ^ 2 := by
            rw [add_sub_cancel]
          rw [hid, norm_add_sq_real]
          ring
        have hsh := thg_shift_identity μ (x i) (x j) (g i) (g j) (f i) (f j)
        rw [hdiff_gh, hnorm_gh] at hij
        dsimp only [ft]
        rw [hinner_xt]
        have halg : (2 * M)⁻¹ * (‖gh i‖ ^ 2 - 2 * ⟪gh j, gh i - gh j⟫_ℝ - ‖gh j‖ ^ 2) =
            (2 * M)⁻¹ * ‖gh i‖ ^ 2 - M⁻¹ * ⟪gh j, gh i - gh j⟫_ℝ - (2 * M)⁻¹ * ‖gh j‖ ^ 2 := by
          field_simp [hM_pos.ne']
        linarith
      let h : H → ℝ := TauCeti.maxAffineFun s hne ft gh xt
      let hcoe : H → EReal := fun z ↦ (h z : EReal)
      have hh_conv : ConvexOn ℝ Set.univ h := TauCeti.convexOn_maxAffineFun hne ft gh xt
      have hh_cont : Continuous h := TauCeti.continuous_maxAffineFun hne ft gh xt
      have hh_g0 : TauCeti.InGamma0 hcoe := TauCeti.inGamma0_coe_of_convexOn hh_conv hh_cont
      have hh_prop : VariationalAnalysis.IsProperPotential hcoe :=
        ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      let ψ : H → ℝ := fun z ↦ (TauCeti.moreauYosida hcoe τ z).toReal
      let gψ : H → H := fun z ↦ (τ : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp hcoe τ z)
      have hψ_conv : ConvexOn ℝ Set.univ ψ :=
        VariationalAnalysis.convexOn_toReal_moreauYosida
          hh_prop hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hτ_pos
      have hψ_grad : ∀ z : H, HasGradientAt ψ (gψ z) z :=
        VariationalAnalysis.hasGradientAt_toReal_moreauYosida
          hh_prop hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hτ_pos
      have hψ_lip : LipschitzWith τ⁻¹ gψ := by
        have h := VariationalAnalysis.lipschitzWith_gradient_toReal_moreauYosida
          hh_prop hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hτ_pos
        rwa [show gradient ψ = gψ from funext fun z ↦ (hψ_grad z).gradient] at h
      let φreal : H → ℝ := fun z ↦ ψ z + (μ / 2) * ‖z‖ ^ 2
      let gφ : H → H := fun z ↦ gψ z + μ • z
      let φ : H → EReal := fun z ↦ (φreal z : EReal)
      have hφ_conv : ConvexOn ℝ Set.univ φreal := hψ_conv.add hquad_conv
      have hφ_sc : StrongConvexOn Set.univ μ φreal := by
        rw [strongConvexOn_iff_convex]
        have hsub : (fun z : H ↦ φreal z - μ / 2 * ‖z‖ ^ 2) = ψ := by
          ext z; dsimp only [φreal]; ring
        rwa [hsub]
      have hφ_Lip : TauCeti.HasLipschitzGrad L₀ φreal gφ := by
        refine ⟨hL₀_pos.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
        · convert (hψ_grad z).hasFDerivAt.add (hquad_fderiv z) using 1
          ext v
          simp [gφ, innerSL_apply_apply]
        · have h1 : ‖gψ z₁ - gψ z₂‖ ≤ M * ‖z₁ - z₂‖ := by
            have h := hψ_lip.norm_sub_le z₁ z₂
            rw [NNReal.coe_inv, hτ_coe, inv_inv] at h
            exact h
          have h2 : ‖μ • z₁ - μ • z₂‖ = μ * ‖z₁ - z₂‖ := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ]
          calc ‖gφ z₁ - gφ z₂‖ = ‖(gψ z₁ - gψ z₂) + (μ • z₁ - μ • z₂)‖ := by
                dsimp only [gφ]; congr 1; abel
            _ ≤ ‖gψ z₁ - gψ z₂‖ + ‖μ • z₁ - μ • z₂‖ := norm_add_le _ _
            _ ≤ M * ‖z₁ - z₂‖ + μ * ‖z₁ - z₂‖ := add_le_add h1 h2.le
            _ = L₀ * ‖z₁ - z₂‖ := by dsimp only [M]; ring
      have hφ_ssc : IsSmoothStronglyConvex μ (L₀ : WithTop ℝ) φ :=
        isSmoothStronglyConvex_coe_of_hasLipschitzGrad hμ hφ_sc hφ_Lip
      refine ⟨φ, hφ_ssc, fun i hi ↦ ?_⟩
      have hprox_i : VariationalAnalysis.proximalOp hcoe τ (x i) = xt i := by
        symm
        rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
          hh_prop hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hτ_pos]
        have hsmul_eq : (τ : ℝ)⁻¹ • (x i - xt i) = gh i := by
          rw [hτ_coe, inv_inv]
          dsimp only [xt]
          rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
        rw [hsmul_eq]
        have hi_act : i ∈ TauCeti.activeMaxAffineSet s hne ft gh xt (xt i) :=
          (TauCeti.mem_activeMaxAffineSet_iff hne ft gh xt).2
            ⟨hi, by rw [TauCeti.maxAffineFun_eq_of_forall_add_inner_le hne hfeas hi,
              sub_self, inner_zero_right, add_zero]⟩
        exact TauCeti.mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet
          hne ft gh xt hi_act
      have hval_i : φ (x i) = (f i : EReal) := by
        have hψi := VariationalAnalysis.toReal_moreauYosida_eq
          hh_prop hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hτ_pos (x i)
        change ψ (x i) = h (VariationalAnalysis.proximalOp hcoe τ (x i)) +
          ‖x i - VariationalAnalysis.proximalOp hcoe τ (x i)‖ ^ 2 / (2 * (τ : ℝ)) at hψi
        have hxt_i : h (xt i) = ft i :=
          TauCeti.maxAffineFun_eq_of_forall_add_inner_le hne hfeas hi
        rw [hprox_i, hxt_i, hτ_coe] at hψi
        have hnorm_xi : ‖x i - xt i‖ ^ 2 = (M⁻¹) ^ 2 * ‖gh i‖ ^ 2 := by
          dsimp only [xt]
          rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le), mul_pow]
        dsimp only [φ, φreal]
        rw [hψi, hnorm_xi]
        dsimp only [ft]
        have halg : (M⁻¹) ^ 2 * ‖gh i‖ ^ 2 / (2 * M⁻¹) = (2 * M)⁻¹ * ‖gh i‖ ^ 2 := by
          field_simp [hM_pos.ne']
        congr 1
        linarith
      have hsub_i : g i ∈ TauCeti.subdifferential (innerₗ H) φ (x i) := by
        rw [TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
          hφ_conv (hφ_Lip.hasFDerivAt (x i))]
        dsimp only [gφ, gψ]
        rw [hprox_i, hτ_coe, inv_inv]
        dsimp only [xt]
        rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
        dsimp only [gh]
        abel
      exact ⟨hval_i, hsub_i⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hq_sc := isSmoothStronglyConvexMin_quadMinFun μ hμ (0 : H)
    exact ⟨quadMinFun μ 0, hq_sc.toIsSmoothStronglyConvex.mono le_rfl hμL.le,
      fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩

/-- **Taylor–Hendrickx–Glineur interpolation theorem**: for `0 ≤ μ` and `(μ : WithTop ℝ) < L`, a
finite family `{(x i, g i, f i)}_{i ∈ s}` is interpolated by some `φ` in
`PaperLib.Optimization.IsSmoothStronglyConvex μ L` if and only if
`PaperLib.Optimization.thgInterpolable s μ L x g f` holds. -/
theorem exists_isSmoothStronglyConvex_interpolant_iff
    [CompleteSpace H]
    {s : Finset ι} {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) < L)
    {x g : ι → H} {f : ι → ℝ} :
    (∃ φ : H → EReal, IsSmoothStronglyConvex μ L φ ∧
      ∀ i ∈ s, φ (x i) = (f i : EReal) ∧ g i ∈ TauCeti.subdifferential (innerₗ H) φ (x i)) ↔
      thgInterpolable s μ L x g f :=
  ⟨fun ⟨_, hφ, hval⟩ ↦
      interpolable_of_isSmoothStronglyConvex hμ hμL hφ
        (fun i hi ↦ (hval i hi).1) (fun i hi ↦ (hval i hi).2),
    interpolant_of_thgInterpolable hμ hμL⟩

end THGInterpolation

/-! ### Minimizer–subgradient interpolation equivalence -/

section MinimizerInterpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Necessary and sufficient condition for a point–subgradient pair `(x, g)` to be consistent
with some `φ ∈ PaperLib.Optimization.IsSmoothStronglyConvexMin μ L xStar`. -/
@[expose] def interpolableMinCond (μ : ℝ) (L : WithTop ℝ) (x xStar g : H) : Prop :=
  match L with
  | ⊤ => μ * ‖x - xStar‖ ^ 2 ≤ ⟪g, x - xStar⟫_ℝ
  | (L₀ : ℝ) =>
      (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) ≤ ⟪g, x - xStar⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.interpolableMinCond`. -/
theorem interpolableMinCond_def (μ : ℝ) (L : WithTop ℝ) (x xStar g : H) :
    interpolableMinCond μ L x xStar g =
      match L with
      | ⊤ => μ * ‖x - xStar‖ ^ 2 ≤ ⟪g, x - xStar⟫_ℝ
      | (L₀ : ℝ) =>
          (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) ≤ ⟪g, x - xStar⟫_ℝ := rfl

/-- Characterization of `PaperLib.Optimization.interpolableMinCond` at `L = ⊤`. -/
@[simp, grind =]
theorem interpolableMinCond_top_iff {μ : ℝ} {x xStar g : H} :
    interpolableMinCond μ ⊤ x xStar g ↔ μ * ‖x - xStar‖ ^ 2 ≤ ⟪g, x - xStar⟫_ℝ := Iff.rfl

/-- Characterization of `PaperLib.Optimization.interpolableMinCond` at finite `L₀ : ℝ`. -/
@[simp, grind =]
theorem interpolableMinCond_coe_iff {μ L₀ : ℝ} {x xStar g : H} :
    interpolableMinCond μ (L₀ : WithTop ℝ) x xStar g ↔
      (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) ≤ ⟪g, x - xStar⟫_ℝ := Iff.rfl

/-- Geometric Euclidean ball reformulation of `PaperLib.Optimization.interpolableMinCond` for
finite `L₀` (`0 ≤ μ < L₀`): `g` lies in the closed ball centered at `((L₀ + μ) / 2) • (x - xStar)`
with radius `((L₀ - μ) / 2) * ‖x - xStar‖`. -/
theorem interpolableMinCond_coe_iff_ball {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L₀)
    (x xStar g : H) :
    interpolableMinCond μ (L₀ : WithTop ℝ) x xStar g ↔
      ‖g - ((L₀ + μ) / 2) • (x - xStar)‖ ≤ ((L₀ - μ) / 2) * ‖x - xStar‖ := by
  have hL₀ : 0 < L₀ := hμ.trans_lt hμL
  have hLμ : 0 < L₀ + μ := by linarith
  have hrad_nn : 0 ≤ ((L₀ - μ) / 2) * ‖x - xStar‖ :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hμL.le) (by norm_num)) (norm_nonneg _)
  rw [interpolableMinCond_coe_iff, ← sq_le_sq₀ (norm_nonneg _) hrad_nn,
    norm_sub_sq_real g (((L₀ + μ) / 2) • (x - xStar)), real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg (div_nonneg hLμ.le (by norm_num)), mul_pow, mul_pow]
  have hid1 : (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) =
      (‖g‖ ^ 2 + μ * L₀ * ‖x - xStar‖ ^ 2) / (L₀ + μ) := by
    field_simp [hL₀.ne', hLμ.ne']
  rw [hid1, div_le_iff₀ hLμ]
  have hid2 : (((L₀ + μ) / 2) ^ 2 * ‖x - xStar‖ ^ 2 -
      ((L₀ - μ) / 2) ^ 2 * ‖x - xStar‖ ^ 2) = μ * L₀ * ‖x - xStar‖ ^ 2 := by ring
  have hid3 : 2 * (((L₀ + μ) / 2) * ⟪g, x - xStar⟫_ℝ) = (L₀ + μ) * ⟪g, x - xStar⟫_ℝ := by ring
  constructor <;> intro h <;> linarith

/-- **Minimizer–subgradient interpolation equivalence**: for `0 ≤ μ` and `(μ : WithTop ℝ) < L`,
there exists `φ ∈ PaperLib.Optimization.IsSmoothStronglyConvexMin μ L xStar` with `g ∈ ∂φ(x)` if
and only if `PaperLib.Optimization.interpolableMinCond μ L x xStar g` holds. -/
theorem exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
    [CompleteSpace H] {μ : ℝ} {L : WithTop ℝ} (hμ : 0 ≤ μ) (hμL : (μ : WithTop ℝ) < L)
    (x xStar g : H) :
    (∃ φ : H → EReal, IsSmoothStronglyConvexMin μ L xStar φ ∧
      g ∈ TauCeti.subdifferential (innerₗ H) φ x) ↔
      interpolableMinCond μ L x xStar g := by
  let xs : Bool → H := fun b ↦ bif b then x else xStar
  let gs : Bool → H := fun b ↦ bif b then g else 0
  constructor
  · rintro ⟨φ, hφ, hg⟩
    have hxStar_nt : φ xStar ≠ ⊤ := hφ.ne_top_at
    have hx_nt : φ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hg
    let fs : Bool → ℝ := fun b ↦ bif b then (φ x).toReal else (φ xStar).toReal
    have hint := (exists_isSmoothStronglyConvex_interpolant_iff
      (s := Finset.univ) hμ hμL (x := xs) (g := gs) (f := fs)).1
      ⟨φ, hφ.toIsSmoothStronglyConvex, fun b _ ↦ by
        cases b
        · exact ⟨(EReal.coe_toReal hxStar_nt (hφ.ne_bot xStar)).symm,
            hφ.zero_mem_subdifferential⟩
        · exact ⟨(EReal.coe_toReal hx_nt (hφ.ne_bot x)).symm, hg⟩⟩
    rcases eq_or_ne L ⊤ with rfl | hL_ne
    · rw [thgInterpolable_top_iff] at hint
      have h01 := hint true (Finset.mem_univ true) false (Finset.mem_univ false)
      have h10 := hint false (Finset.mem_univ false) true (Finset.mem_univ true)
      simp only [xs, gs, fs, Bool.cond_true, Bool.cond_false, inner_zero_left, sub_zero,
        show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at h01 h10
      rw [interpolableMinCond_top_iff]
      linarith
    · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
      have hμL₀ : μ < L₀ := WithTop.coe_lt_coe.mp hμL
      have hL₀_pos : 0 < L₀ := hμ.trans_lt hμL₀
      have hLμ_pos : 0 < L₀ + μ := by linarith
      have hM_pos : 0 < L₀ - μ := sub_pos.mpr hμL₀
      rw [thgInterpolable_coe_iff] at hint
      have h01 := hint true (Finset.mem_univ true) false (Finset.mem_univ false)
      have h10 := hint false (Finset.mem_univ false) true (Finset.mem_univ true)
      simp only [xs, gs, fs, Bool.cond_true, Bool.cond_false, sub_zero, inner_zero_left,
        show (0 : H) - g = -g by abel, show xStar - x = -(x - xStar) by abel,
        inner_neg_left, inner_neg_right, neg_neg, norm_neg] at h01 h10
      rw [interpolableMinCond_coe_iff]
      have hsum : 2 * ((1 - μ / L₀)⁻¹ *
          (‖g‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x - xStar‖ ^ 2 - (μ / L₀) * ⟪g, x - xStar⟫_ℝ)) ≤
          ⟪g, x - xStar⟫_ℝ := by linarith
      have halg1 : 2 * ((1 - μ / L₀)⁻¹ *
          (‖g‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x - xStar‖ ^ 2 - (μ / L₀) * ⟪g, x - xStar⟫_ℝ)) =
          (‖g‖ ^ 2 + μ * L₀ * ‖x - xStar‖ ^ 2 - 2 * μ * ⟪g, x - xStar⟫_ℝ) / (L₀ - μ) := by
        field_simp [hL₀_pos.ne', hM_pos.ne']
      have halg2 : (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) =
          (‖g‖ ^ 2 + μ * L₀ * ‖x - xStar‖ ^ 2) / (L₀ + μ) := by
        field_simp [hL₀_pos.ne', hLμ_pos.ne']
      rw [halg1, div_le_iff₀ hM_pos] at hsum
      rw [halg2, div_le_iff₀ hLμ_pos]
      linarith
  · intro hcond
    rcases eq_or_ne L ⊤ with rfl | hL_ne
    · rw [interpolableMinCond_top_iff] at hcond
      let E : ℝ := (μ / 2) * ‖x - xStar‖ ^ 2
      let fs : Bool → ℝ := fun b ↦ bif b then E else 0
      have hint : thgInterpolable (Finset.univ : Finset Bool) μ ⊤ xs gs fs := by
        rw [thgInterpolable_top_iff]
        intro i _ j _
        cases i <;> cases j
        · simp [xs, fs]
        · simp only [xs, gs, fs, Bool.cond_false, Bool.cond_true, zero_sub, norm_neg,
            show xStar - x = -(x - xStar) by abel, inner_neg_right]
          dsimp only [E]
          linarith
        · simp [xs, gs, fs, E]
        · simp [xs, fs]
      obtain ⟨φ, hφ_ssc, hinterp⟩ :=
        (exists_isSmoothStronglyConvex_interpolant_iff hμ hμL).2 hint
      have hxStar_sub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xStar :=
        (hinterp false (Finset.mem_univ false)).2
      have hmin : IsMinOn φ Set.univ xStar :=
        (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
          ⟨hφ_ssc.ne_bot, hφ_ssc.exists_ne_top⟩).1 hxStar_sub
      exact ⟨φ, { toIsSmoothStronglyConvex := hφ_ssc, isMinOn := hmin },
        (hinterp true (Finset.mem_univ true)).2⟩
    · obtain ⟨L₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hL_ne
      have hμL₀ : μ < L₀ := WithTop.coe_lt_coe.mp hμL
      have hL₀_pos : 0 < L₀ := hμ.trans_lt hμL₀
      have hLμ_pos : 0 < L₀ + μ := by linarith
      have hM_pos : 0 < L₀ - μ := sub_pos.mpr hμL₀
      rw [interpolableMinCond_coe_iff] at hcond
      let E : ℝ := (1 - μ / L₀)⁻¹ *
        (‖g‖ ^ 2 / (2 * L₀) + (μ / 2) * ‖x - xStar‖ ^ 2 - (μ / L₀) * ⟪g, x - xStar⟫_ℝ)
      have h2E : 2 * E ≤ ⟪g, x - xStar⟫_ℝ := by
        have halg1 : 2 * E =
            (‖g‖ ^ 2 + μ * L₀ * ‖x - xStar‖ ^ 2 - 2 * μ * ⟪g, x - xStar⟫_ℝ) / (L₀ - μ) := by
          dsimp only [E]
          field_simp [hL₀_pos.ne', hM_pos.ne']
        have halg2 : (1 + μ / L₀)⁻¹ * (‖g‖ ^ 2 / L₀ + μ * ‖x - xStar‖ ^ 2) =
            (‖g‖ ^ 2 + μ * L₀ * ‖x - xStar‖ ^ 2) / (L₀ + μ) := by
          field_simp [hL₀_pos.ne', hLμ_pos.ne']
        rw [halg2, div_le_iff₀ hLμ_pos] at hcond
        rw [halg1, div_le_iff₀ hM_pos]
        linarith
      let fs : Bool → ℝ := fun b ↦ bif b then E else 0
      have hint : thgInterpolable (Finset.univ : Finset Bool) μ (L₀ : WithTop ℝ) xs gs fs := by
        rw [thgInterpolable_coe_iff]
        intro i _ j _
        cases i <;> cases j
        · simp [xs, gs, fs]
        · simp only [xs, gs, fs, Bool.cond_false, Bool.cond_true, zero_sub, norm_neg,
            show xStar - x = -(x - xStar) by abel, inner_neg_left, inner_neg_right, neg_neg]
          dsimp only [E] at h2E ⊢
          linarith
        · simp [xs, gs, fs, E]
        · simp [xs, gs, fs]
      obtain ⟨φ, hφ_ssc, hinterp⟩ :=
        (exists_isSmoothStronglyConvex_interpolant_iff hμ hμL).2 hint
      have hxStar_sub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) φ xStar :=
        (hinterp false (Finset.mem_univ false)).2
      have hmin : IsMinOn φ Set.univ xStar :=
        (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
          ⟨hφ_ssc.ne_bot, hφ_ssc.exists_ne_top⟩).1 hxStar_sub
      exact ⟨φ, { toIsSmoothStronglyConvex := hφ_ssc, isMinOn := hmin },
        (hinterp true (Finset.mem_univ true)).2⟩

/-- Geometric Euclidean ball characterization of minimizer–subgradient interpolation for finite
`L₀` (`0 ≤ μ < L₀`): there exists `φ ∈ PaperLib.Optimization.IsSmoothStronglyConvexMin μ ↑L₀ xStar`
with `g ∈ ∂φ(x)` if and only if
`‖g - ((L₀ + μ) / 2) • (x - xStar)‖ ≤ ((L₀ - μ) / 2) * ‖x - xStar‖`. -/
theorem exists_isSmoothStronglyConvexMin_mem_subdifferential_iff_ball
    [CompleteSpace H] {μ L₀ : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L₀) (x xStar g : H) :
    (∃ φ : H → EReal, IsSmoothStronglyConvexMin μ (L₀ : WithTop ℝ) xStar φ ∧
      g ∈ TauCeti.subdifferential (innerₗ H) φ x) ↔
      ‖g - ((L₀ + μ) / 2) • (x - xStar)‖ ≤ ((L₀ - μ) / 2) * ‖x - xStar‖ :=
  (exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
    hμ (WithTop.coe_lt_coe.mpr hμL) x xStar g).trans
    (interpolableMinCond_coe_iff_ball hμ hμL x xStar g)

end MinimizerInterpolation

/-! ### Finite ball-sum and ball–halfspace intersection lemmas -/

section BallHalfspaceIntersection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite ball-sum intersection characterization: for nonnegative radii `r i ≥ 0` (`i ∈ s`),
there exist vectors `g i` with `‖g i - c i‖ ≤ r i` and `∑ i ∈ s, g i = 0` if and only if
`‖∑ i ∈ s, c i‖ ≤ ∑ i ∈ s, r i`. -/
theorem exists_sum_eq_zero_ball_iff {s : Finset ι} {c : ι → H} {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∃ g : ι → H, (∀ i ∈ s, ‖g i - c i‖ ≤ r i) ∧ ∑ i ∈ s, g i = 0) ↔
      ‖∑ i ∈ s, c i‖ ≤ ∑ i ∈ s, r i := by
  constructor
  · rintro ⟨g, hg, hsum⟩
    have hsub : ∑ i ∈ s, c i = ∑ i ∈ s, (c i - g i) := by
      simp only [Finset.sum_sub_distrib, hsum, sub_zero]
    rw [hsub]
    calc ‖∑ i ∈ s, (c i - g i)‖ ≤ ∑ i ∈ s, ‖c i - g i‖ := norm_sum_le s (fun i ↦ c i - g i)
      _ = ∑ i ∈ s, ‖g i - c i‖ := Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (c i) (g i)
      _ ≤ ∑ i ∈ s, r i := Finset.sum_le_sum hg
  · intro hle
    set R : ℝ := ∑ i ∈ s, r i
    set C : H := ∑ i ∈ s, c i
    have hR_nn : 0 ≤ R := Finset.sum_nonneg hr
    rcases hR_nn.eq_or_lt with hR0 | hR_pos
    · have hC0 : C = 0 := norm_le_zero_iff.mp (hle.trans_eq hR0.symm)
      refine ⟨c, fun i hi ↦ ?_, hC0⟩
      rw [sub_self, norm_zero]
      exact hr i hi
    · refine ⟨fun i ↦ c i - (r i / R) • C, fun i hi ↦ ?_, ?_⟩
      · rw [sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg (hr i hi) hR_pos.le)]
        calc (r i / R) * ‖C‖ ≤ (r i / R) * R :=
              mul_le_mul_of_nonneg_left hle (div_nonneg (hr i hi) hR_pos.le)
          _ = r i := div_mul_cancel₀ (r i) hR_pos.ne'
      · simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div]
        change C - (R / R) • C = 0
        rw [div_self hR_pos.ne', one_smul, sub_self]

/-- Pairwise ball intersection characterization: for `r₁, r₂ ≥ 0`, the closed balls `B(c₁, r₁)` and
`B(c₂, r₂)` intersect if and only if `‖c₁ - c₂‖ ≤ r₁ + r₂`. -/
theorem exists_mem_ball_pair_iff {c₁ c₂ : H} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (∃ g : H, ‖g - c₁‖ ≤ r₁ ∧ ‖g - c₂‖ ≤ r₂) ↔ ‖c₁ - c₂‖ ≤ r₁ + r₂ := by
  have hiff := exists_sum_eq_zero_ball_iff
    (s := (Finset.univ : Finset Bool)) (c := fun b ↦ bif b then c₁ else -c₂)
    (r := fun b ↦ bif b then r₁ else r₂)
    (fun b _ ↦ by cases b <;> assumption)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← sub_eq_add_neg] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨g, hg₁, hg₂⟩
    refine ⟨fun b ↦ bif b then g else -g, fun b _ ↦ ?_, by simp⟩
    cases b
    · simp only [Bool.cond_false]
      rw [show -g - -c₂ = -(g - c₂) by abel, norm_neg]
      exact hg₂
    · exact hg₁
  · rintro ⟨g, hg, hsum⟩
    have hg0 : ‖g true - c₁‖ ≤ r₁ := hg true (Finset.mem_univ true)
    have hg1 : ‖g false - -c₂‖ ≤ r₂ := hg false (Finset.mem_univ false)
    have hneg : g false = -g true := eq_neg_of_add_eq_zero_right hsum
    rw [hneg, show -g true - -c₂ = -(g true - c₂) by abel, norm_neg] at hg1
    exact ⟨g true, hg0, hg1⟩

/-- Finite ball-sum and halfspace intersection characterization: for `r i ≥ 0` (`i ∈ s`), there
exist `g i` with `‖g i - c i‖ ≤ r i` and `b ≤ ⟪-(∑ i ∈ s, g i), v⟫_ℝ` if and only if
`b + ⟪∑ i ∈ s, c i, v⟫_ℝ ≤ (∑ i ∈ s, r i) * ‖v‖`. -/
theorem exists_ball_sum_halfspace_iff {s : Finset ι} {c : ι → H} {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (v : H) (b : ℝ) :
    (∃ g : ι → H, (∀ i ∈ s, ‖g i - c i‖ ≤ r i) ∧ b ≤ ⟪-(∑ i ∈ s, g i), v⟫_ℝ) ↔
      b + ⟪∑ i ∈ s, c i, v⟫_ℝ ≤ (∑ i ∈ s, r i) * ‖v‖ := by
  constructor
  · rintro ⟨g, hg, hb⟩
    have hdiff : b + ⟪∑ i ∈ s, c i, v⟫_ℝ ≤ ∑ i ∈ s, ⟪c i - g i, v⟫_ℝ := by
      have hid : ∑ i ∈ s, ⟪c i - g i, v⟫_ℝ = ⟪∑ i ∈ s, c i, v⟫_ℝ + ⟪-(∑ i ∈ s, g i), v⟫_ℝ := by
        simp only [Finset.sum_sub_distrib, inner_sub_left, inner_neg_left, ← sum_inner]
        ring
      linarith
    calc b + ⟪∑ i ∈ s, c i, v⟫_ℝ ≤ ∑ i ∈ s, ⟪c i - g i, v⟫_ℝ := hdiff
      _ ≤ ∑ i ∈ s, ‖c i - g i‖ * ‖v‖ :=
          Finset.sum_le_sum fun i _ ↦ real_inner_le_norm (c i - g i) v
      _ = (∑ i ∈ s, ‖g i - c i‖) * ‖v‖ := by
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (c i) (g i)
      _ ≤ (∑ i ∈ s, r i) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hg) (norm_nonneg v)
  · intro hle
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [inner_zero_right, add_zero, norm_zero, mul_zero] at hle ⊢
      exact ⟨c, fun i hi ↦ by rw [sub_self, norm_zero]; exact hr i hi, hle⟩
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨fun i ↦ c i - (r i / ‖v‖) • v, fun i hi ↦ ?_, ?_⟩
      · rw [sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg (hr i hi) hv_pos.le),
          div_mul_cancel₀ (r i) hv_pos.ne']
      · have hid : ⟪-(∑ i ∈ s, (c i - (r i / ‖v‖) • v)), v⟫_ℝ =
            -⟪∑ i ∈ s, c i, v⟫_ℝ + (∑ i ∈ s, r i) * ‖v‖ := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_div,
            neg_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          have hdiv : (∑ i ∈ s, r i) / ‖v‖ * ‖v‖ ^ 2 = (∑ i ∈ s, r i) * ‖v‖ := by
            field_simp [hv_pos.ne']
          linarith
        linarith

/-- Single ball and halfspace intersection characterization: for `r ≥ 0`, there exists `g` with
`‖g - c‖ ≤ r` and `b ≤ ⟪-g, v⟫_ℝ` if and only if `b + ⟪c, v⟫_ℝ ≤ r * ‖v‖`. -/
theorem exists_mem_ball_halfspace_iff {c v : H} {r b : ℝ} (hr : 0 ≤ r) :
    (∃ g : H, ‖g - c‖ ≤ r ∧ b ≤ ⟪-g, v⟫_ℝ) ↔ b + ⟪c, v⟫_ℝ ≤ r * ‖v‖ := by
  have hiff := exists_ball_sum_halfspace_iff
    (s := ({()} : Finset Unit)) (c := fun _ ↦ c) (r := fun _ ↦ r) (fun _ _ ↦ hr) v b
  simp only [Finset.sum_singleton] at hiff
  rw [← hiff]
  exact ⟨fun ⟨g, hg, hb⟩ ↦ ⟨fun _ ↦ g, fun _ _ ↦ hg, hb⟩,
    fun ⟨g, hg, hb⟩ ↦ ⟨g (), hg () (Finset.mem_singleton_self ()), hb⟩⟩

end BallHalfspaceIntersection

/-! ### Nontrivial interpolability and non-interpolability witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for
`PaperLib.Optimization.exists_isSmoothStronglyConvex_interpolant_iff`: on any nontrivial real
Hilbert space `H`, distinct points `x₀ ≠ x₁` with quadratic data are interpolated by
`PaperLib.Optimization.quadMinFun 1 x₀` in `PaperLib.Optimization.IsSmoothStronglyConvexMin 1 2 x₀`.
-/
private theorem exists_nontrivial_interpolant_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (x₀ x₁ g₁ : H), x₀ ≠ x₁ ∧
      (∃ φ : H → EReal, IsSmoothStronglyConvexMin 1 (2 : WithTop ℝ) x₀ φ ∧
        g₁ ∈ TauCeti.subdifferential (innerₗ H) φ x₁) := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne H
  refine ⟨x₀, x₁, x₁ - x₀, hne, quadMinFun 1 x₀,
    (isSmoothStronglyConvexMin_quadMinFun 1 zero_le_one x₀).mono le_rfl
      (WithTop.coe_le_coe.mpr (by norm_num)), ?_⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  simp only [quadMinFun_apply, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hid : ‖y - x₀‖ ^ 2 - ‖x₁ - x₀‖ ^ 2 - 2 * ⟪x₁ - x₀, y - x₁⟫_ℝ = ‖y - x₁‖ ^ 2 := by
    rw [show y - x₀ = (y - x₁) + (x₁ - x₀) by abel, norm_add_sq_real,
      real_inner_comm (y - x₁) (x₁ - x₀)]
    ring
  linarith [sq_nonneg ‖y - x₁‖]

/-- Negative `[Nontrivial]` witness for `PaperLib.Optimization.interpolableMinCond`: on any
nontrivial real Hilbert space `H`, opposite-pointing gradient `g = -(x₁ - x₀)` at `x₁ ≠ x₀` cannot
be realized by any `φ ∈ PaperLib.Optimization.IsSmoothStronglyConvexMin 1 2 x₀`. -/
private theorem exists_nontrivial_noninterpolable_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (x₀ x₁ g₁ : H), x₀ ≠ x₁ ∧
      ¬ ∃ φ : H → EReal, IsSmoothStronglyConvexMin 1 (2 : WithTop ℝ) x₀ φ ∧
        g₁ ∈ TauCeti.subdifferential (innerₗ H) φ x₁ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne H
  refine ⟨x₀, x₁, -(x₁ - x₀), hne, ?_⟩
  have hiff' := exists_isSmoothStronglyConvexMin_mem_subdifferential_iff
    (L := ((2 : ℝ) : WithTop ℝ)) zero_le_one
    (WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℝ) < 2)) x₁ x₀ (-(x₁ - x₀))
  change ¬ ∃ φ : H → EReal, IsSmoothStronglyConvexMin 1 ((2 : ℝ) : WithTop ℝ) x₀ φ ∧
    -(x₁ - x₀) ∈ TauCeti.subdifferential (innerₗ H) φ x₁
  rw [hiff', interpolableMinCond_coe_iff]
  push Not
  rw [inner_neg_left, real_inner_self_eq_norm_sq, norm_neg]
  have hpos : 0 < ‖x₁ - x₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
  nlinarith

end Witnesses

end PaperLib.Optimization

end

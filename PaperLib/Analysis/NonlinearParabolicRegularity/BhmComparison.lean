/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FermiAtlas

import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Unbounded-Cylinder Weak Parabolic Comparison and Weighted Sup Bounds

This module establishes the weak parabolic maximum, comparison, weighted `C⁰` Picard contraction,
and uniqueness principles on unbounded smooth cylinders `D(Ω) = cylDomain Ω ⊆ ℝⁿ` (`n ≥ 2`,
`Ω ⊆ ℝⁿ⁻¹` smooth bounded).

## Main declarations

* `TauCeti.PDE.cyl_weak_minimum_active`: active-locus unbounded-cylinder weak parabolic minimum
  principle for `(∂_t + L_k + Λ) w ≥ 0` on `{w < 0}`, using the global smooth boundary barrier
  `A.barrier` from `FermiAtlas` plus quadratic axial coercivity `(axialCoord x)²`.
* `TauCeti.PDE.cyl_picard_weighted_sup_bound`: weighted `C⁰` bound `|w| ≤ M / (α + Λ) e^{α(t - t₀)}`
  for linear cylindrical Neumann IBVPs with `w(t₀) = 0`.
* `TauCeti.PDE.cyl_weak_uniqueness_linear`: uniqueness for bounded linear cylindrical Neumann IBVPs
  on any closed slab `[t₀, t₁]`.
-/

public section
noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ContDiff NNReal Laplacian

namespace TauCeti.PDE

section WeakCylindricalComparison

variable {n : ℕ}

/-- Smooth cylindrical super-barrier `1 + (axialCoord x)² + A.barrier (cylCrossProj x) + C_ρ`. -/
private def cylBarrierFun {hn : 2 ≤ n} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (A : FermiAtlas (show 0 < n - 1 by omega) Ω) (C_ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + (axialCoord x) ^ 2 + (A.barrier (cylCrossProj x) + C_ρ)

private lemma hasFDerivAt_axialCoord (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (axialCoord (n := n))
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
        (cylSplitEquiv hn).toContinuousLinearMap) x := by
  have heq : axialCoord (n := n) = fun w ↦ (cylSplitEquiv hn w).2 := funext fun _ ↦ by simp
  rw [heq]
  exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).hasFDerivAt.comp x
    (cylSplitEquiv hn).toContinuousLinearMap.hasFDerivAt

private lemma hasFDerivAt_cylCrossProj (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (cylCrossProj (n := n))
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
        (cylSplitEquiv hn).toContinuousLinearMap) x := by
  have heq : cylCrossProj (n := n) = fun w ↦ (cylSplitEquiv hn w).1 := funext fun _ ↦ by simp
  rw [heq]
  exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).hasFDerivAt.comp x
    (cylSplitEquiv hn).toContinuousLinearMap.hasFDerivAt

private lemma gradient_axialCoord_sq (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w : EuclideanSpace ℝ (Fin n) ↦ (axialCoord w) ^ 2) x =
      (2 * axialCoord x) • cylCoordInsert 0 1 := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (axialCoord w) ^ 2)
      ((2 * axialCoord x) •
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
          (cylSplitEquiv hn).toContinuousLinearMap)) x := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * axialCoord x) (axialCoord x) := by
      simpa [pow_one] using hasDerivAt_pow 2 (axialCoord x)
    exact hsq.comp_hasFDerivAt x (hasFDerivAt_axialCoord hn x)
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply, smul_eq_mul, inner_smul_left, conj_trivial]
  have hin : inner ℝ (cylCoordInsert (n := n) 0 1) v = axialCoord v := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v]
    rw [inner_cylCoordInsert hn, inner_zero_left, zero_add, one_mul]
  rw [hin]

private lemma laplacian_axialCoord_sq (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun w : EuclideanSpace ℝ (Fin n) ↦ (axialCoord w) ^ 2) x = 2 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
      (cylSplitEquiv hn).toContinuousLinearMap
  have hf1 : ∀ w, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) w =
      (2 * axialCoord w) • L := fun w ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * axialCoord w) (axialCoord w) := by
      simpa [pow_one] using hasDerivAt_pow 2 (axialCoord w)
    exact (hsq.comp_hasFDerivAt w (hasFDerivAt_axialCoord hn w)).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2)) x =
      ((2 : ℝ) • L).smulRight L := by
    have hEq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) =
        fun w ↦ (2 * axialCoord w) • L := funext hf1
    rw [hEq]
    have hsc : HasFDerivAt (fun w ↦ 2 * axialCoord w) ((2 : ℝ) • L) x :=
      (hasFDerivAt_axialCoord hn x).const_mul (2 : ℝ)
    exact (hsc.smul_const L).fderiv
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ)) x]
  have hterm : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (axialCoord y) ^ 2) x
        ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] =
        if i = ⟨0, hn⟩ then 2 else 0 := fun i ↦ by
    rw [iteratedFDeriv_two_apply, h2]
    have hb : EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i (1 : ℝ) := by
      simp [EuclideanSpace.basisFun_apply]
    rw [hb]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply, L]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [axialCoord_of_pos hn, EuclideanSpace.single]
    · simp [axialCoord_of_pos hn, EuclideanSpace.single, hi, Ne.symm hi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private lemma gradient_comp_cylCrossProj (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (cylCrossProj x)) :
    gradient (fun w : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj w)) x =
      cylLiftNormal (gradient g (cylCrossProj x)) := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj w))
      ((fderiv ℝ g (cylCrossProj x)).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
          (cylSplitEquiv hn).toContinuousLinearMap)) x :=
    hg.hasFDerivAt.comp x (hasFDerivAt_cylCrossProj hn x)
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply]
  rw [cylLiftNormal_def]
  conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn v]
  rw [inner_cylCoordInsert hn, zero_mul, add_zero, gradient, InnerProductSpace.toDual_symm_apply]

private lemma laplacian_comp_cylCrossProj (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun w : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj w)) x = Δ g (cylCrossProj x) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
      (cylSplitEquiv hn).toContinuousLinearMap
  have hP_eq : cylCrossProj (n := n) = P := funext fun w ↦ by simp [P]
  have h1 : ∀ w, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj y)) w =
      (fderiv ℝ g (P w)).comp P := fun w ↦ by
    rw [hP_eq]
    exact ((hg.differentiable (by norm_num) (P w)).hasFDerivAt.comp w P.hasFDerivAt).fderiv
  have h2 : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj y))) x v v =
        fderiv ℝ (fderiv ℝ g) (P x) (P v) (P v) := fun v ↦ by
    let Q := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n - 1))) ℝ).flip P
    have hEq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g (cylCrossProj y)) =
        (Q ∘ fderiv ℝ g) ∘ P := funext fun w ↦ by
      rw [h1 w]; rfl
    rw [hEq]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (P x) :=
      ((hg.fderiv_right (by norm_num)).differentiable one_ne_zero (P x))
    have hcomp := (Q.hasFDerivAt.comp (P x) hfd_diff.hasFDerivAt).comp x P.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)) x,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
      (EuclideanSpace.basisFun (Fin (n - 1)) ℝ)) (cylCrossProj x)]
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have h0 : iteratedFDeriv ℝ 2 (fun y ↦ g (cylCrossProj y)) x
      ![EuclideanSpace.basisFun (Fin n) ℝ (e 0),
        EuclideanSpace.basisFun (Fin n) ℝ (e 0)] = 0 := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h2]
    have he0 : P (EuclideanSpace.basisFun (Fin n) ℝ (e 0)) = 0 := by
      have hidx : e 0 = ⟨0, hn⟩ := Fin.ext rfl
      rw [hidx, EuclideanSpace.basisFun_apply]
      ext j
      simp [P, cylCrossProj_def, hn, EuclideanSpace.single]
    rw [he0]; simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h2]
  have hPj : P (EuclideanSpace.basisFun (Fin n) ℝ (e j.succ)) =
      EuclideanSpace.basisFun (Fin (n - 1)) ℝ j := by
    have hidx : e j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
    rw [hidx, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
    ext i
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearEquiv.coe_coe, cylSplitEquiv_apply, cylCrossProj_def, hn, ↓reduceDIte,
      EuclideanSpace.single, WithLp.ofLp_toLp]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hij, hne]
  rw [hPj, ← hP_eq]

/-- Existence of a globally smooth, coercive, Neumann-strict cylindrical super-barrier `ψ` on
`ℝⁿ` satisfying `ψ(x) ≥ 2 + (axialCoord x)²`, `⟪∇ψ x, cylLiftNormal ν'⟫ = -1` on
`cylLateralBoundary Ω`, and `μ * ψ(x) + L_k ψ(x) > 0` on `cylDomain Ω`. -/
private lemma exists_cylSuperBarrier (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k) :
    ∃ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ),
      0 < μ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, 2 + (axialCoord x) ^ 2 ≤ ψ x) ∧
      (∀ x ∈ cylLateralBoundary Ω, ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient ψ x) (cylLiftNormal ν') = -1) ∧
      (∀ x ∈ cylDomain Ω, 0 < μ * ψ x + stationaryDriftOp k ψ x) := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  obtain ⟨A⟩ := exists_fermiAtlas hd hΩ
  obtain ⟨B₀, hB₀⟩ := A.hasCompactSupport_barrier.exists_bound_of_continuous
    A.contDiff_barrier.continuous
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  let C_ρ : ℝ := B₀ + 1
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := cylBarrierFun (hn := hn) A C_ρ
  have hax_cd : ContDiff ℝ ∞ (axialCoord (n := n)) := by
    have heq : axialCoord (n := n) = fun w ↦ (cylSplitEquiv hn0 w).2 := funext fun _ ↦ by simp
    rw [heq]; exact contDiff_snd.comp (cylSplitEquiv hn0).contDiff
  have hproj_cd : ContDiff ℝ ∞ (cylCrossProj (n := n)) := by
    have heq : cylCrossProj (n := n) = fun w ↦ (cylSplitEquiv hn0 w).1 := funext fun _ ↦ by simp
    rw [heq]; exact contDiff_fst.comp (cylSplitEquiv hn0).contDiff
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (contDiff_const.add (hax_cd.pow 2)).add ((A.contDiff_barrier.comp hproj_cd).add contDiff_const)
  have hψ_low : ∀ x, 2 + (axialCoord x) ^ 2 ≤ ψ x := fun x ↦ by
    have hb : |A.barrier (cylCrossProj x)| ≤ B₀ := by
      simpa [Real.norm_eq_abs] using hB₀ (cylCrossProj x)
    have hge : 1 ≤ A.barrier (cylCrossProj x) + C_ρ := by linarith [(abs_le.mp hb).1]
    dsimp only [ψ, cylBarrierFun]; linarith
  have hgrad_ψ : ∀ x, gradient ψ x =
      (2 * axialCoord x) • cylCoordInsert 0 1 +
        cylLiftNormal (gradient A.barrier (cylCrossProj x)) := fun x ↦ by
    have hd1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin n) ↦ (axialCoord w) ^ 2) x :=
      (hax_cd.pow 2).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ
        (fun w : EuclideanSpace ℝ (Fin n) ↦ A.barrier (cylCrossProj w)) x :=
      (A.contDiff_barrier.comp hproj_cd).differentiable (by simp) x
    have hfd : HasFDerivAt ψ
        (fderiv ℝ (fun w ↦ (axialCoord w) ^ 2) x +
          fderiv ℝ (fun w ↦ A.barrier (cylCrossProj w)) x) x := by
      have ha : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) + (axialCoord w) ^ 2)
          (fderiv ℝ (fun w ↦ (axialCoord w) ^ 2) x) x := by
        simpa using (hasFDerivAt_const (1 : ℝ) x).fun_add hd1.hasFDerivAt
      have hb : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin n) ↦ A.barrier (cylCrossProj w) + C_ρ)
          (fderiv ℝ (fun w ↦ A.barrier (cylCrossProj w)) x) x := by
        simpa using hd2.hasFDerivAt.fun_add (hasFDerivAt_const C_ρ x)
      exact ha.fun_add hb
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv, add_apply, inner_add_left,
      ← gradient_axialCoord_sq hn0 x,
      ← gradient_comp_cylCrossProj hn0 (A.contDiff_barrier.differentiable (by simp) _),
      gradient, gradient, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
  have hbc : ∀ x ∈ cylLateralBoundary Ω, ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
      inner ℝ (gradient ψ x) (cylLiftNormal ν') = -1 := fun x hx ν' hν' ↦ by
    rw [hgrad_ψ x, inner_add_left, inner_smul_left, conj_trivial]
    have horth : inner ℝ (cylCoordInsert (n := n) 0 1) (cylLiftNormal ν') = 0 := by
      rw [cylLiftNormal_def, inner_cylCoordInsert hn0, inner_zero_left, mul_zero, add_zero]
    have hlift : inner ℝ (cylLiftNormal (gradient A.barrier (cylCrossProj x)))
        (cylLiftNormal ν') = inner ℝ (gradient A.barrier (cylCrossProj x)) ν' := by
      rw [cylLiftNormal_def, cylLiftNormal_def, inner_cylCoordInsert hn0, mul_zero, add_zero]
    rw [horth, mul_zero, zero_add, hlift]
    exact A.barrier_normal_deriv (cylCrossProj x) (mem_cylLateralBoundary_iff.mp hx).2 ν' hν'
  -- Bound `|Δψ|` and `‖∇ψ‖` on `ℝⁿ`.
  have hlap_eq_sum : Δ A.barrier = fun y ↦
      ∑ i : Fin (n - 1), iteratedFDeriv ℝ 2 A.barrier y
        ![EuclideanSpace.basisFun (Fin (n - 1)) ℝ i,
          EuclideanSpace.basisFun (Fin (n - 1)) ℝ i] :=
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis A.barrier
      (EuclideanSpace.basisFun (Fin (n - 1)) ℝ)
  have hlap_cs : HasCompactSupport (Δ A.barrier) := by
    refine A.hasCompactSupport_barrier.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
    by_contra hnot
    have h0 : A.barrier =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_closure hne)
    apply hy
    rw [hlap_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(h0.iteratedFDeriv ℝ 2).eq_of_nhds]
    simp
  have hlap_cont : Continuous (Δ A.barrier) := by
    rw [hlap_eq_sum]
    have hcd2 : Continuous (iteratedFDeriv ℝ 2 A.barrier) :=
      A.contDiff_barrier.continuous_iteratedFDeriv (by simp)
    have hterm_cont : ∀ i : Fin (n - 1), Continuous fun y ↦
        iteratedFDeriv ℝ 2 A.barrier y
          ![EuclideanSpace.basisFun (Fin (n - 1)) ℝ i,
            EuclideanSpace.basisFun (Fin (n - 1)) ℝ i] := fun i ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (n - 1))) ℝ
        ![EuclideanSpace.basisFun (Fin (n - 1)) ℝ i,
          EuclideanSpace.basisFun (Fin (n - 1)) ℝ i]).continuous.comp hcd2
    have hsum : ∀ s : Finset (Fin (n - 1)), Continuous fun y ↦
        ∑ i ∈ s, iteratedFDeriv ℝ 2 A.barrier y
          ![EuclideanSpace.basisFun (Fin (n - 1)) ℝ i,
            EuclideanSpace.basisFun (Fin (n - 1)) ℝ i] := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simpa only [Finset.sum_cons] using (hterm_cont a).fun_add ih
    exact hsum Finset.univ
  obtain ⟨M_Δ, hM_Δ⟩ := hlap_cs.exists_bound_of_continuous hlap_cont
  have hM_Δ_nn : 0 ≤ M_Δ := (norm_nonneg _).trans (hM_Δ 0)
  have hgrad_cs : HasCompactSupport (gradient A.barrier) := by
    refine A.hasCompactSupport_barrier.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
    by_contra hnot
    have h0 : A.barrier =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      by_contra hne; exact hw (subset_closure hne)
    exact hy (by simp [gradient, h0.fderiv_eq])
  have hgrad_cont : Continuous (gradient A.barrier) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((A.contDiff_barrier.of_le (by simp)).continuous_fderiv one_ne_zero)
  obtain ⟨M_g, hM_g⟩ := hgrad_cs.exists_bound_of_continuous hgrad_cont
  have hM_g_nn : 0 ≤ M_g := (norm_nonneg _).trans (hM_g 0)
  let μ : ℝ := 2 + M_Δ + M_k * (2 + M_g) + 1
  have hμ_pos : 0 < μ := by positivity
  refine ⟨ψ, μ, hμ_pos, hψ_cd, hψ_low, hbc, fun x hx ↦ ?_⟩
  have hlap_ψ : Δ ψ x = 2 + Δ A.barrier (cylCrossProj x) := by
    let f1 : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (1 : ℝ) + (axialCoord w) ^ 2
    let f2 : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ A.barrier (cylCrossProj w) + C_ρ
    have hc1 : ContDiffAt ℝ 2 f1 x :=
      ((contDiff_const.add (hax_cd.pow 2)).of_le (by simp)).contDiffAt
    have hc2 : ContDiffAt ℝ 2 f2 x :=
      (((A.contDiff_barrier.comp hproj_cd).add contDiff_const).of_le (by simp)).contDiffAt
    have hc_ax : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦ (axialCoord w) ^ 2) x :=
      ((hax_cd.pow 2).of_le (by simp)).contDiffAt
    have hc_bar : ContDiffAt ℝ 2
        (fun w : EuclideanSpace ℝ (Fin n) ↦ A.barrier (cylCrossProj w)) x :=
      ((A.contDiff_barrier.comp hproj_cd).of_le (by simp)).contDiffAt
    have hψ_add : ψ = f1 + f2 := rfl
    have hf1_add : f1 = (fun _ ↦ (1 : ℝ)) + (fun w ↦ (axialCoord w) ^ 2) := rfl
    have hf2_add : f2 = (fun w ↦ A.barrier (cylCrossProj w)) + (fun _ ↦ C_ρ) := rfl
    rw [hψ_add, hc1.laplacian_add hc2, hf1_add, contDiffAt_const.laplacian_add hc_ax,
      hf2_add, hc_bar.laplacian_add contDiffAt_const]
    have hlc1 : Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x = 0 := by
      rw [InnerProductSpace.laplacian_const]; rfl
    have hlc2 : Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ C_ρ) x = 0 := by
      rw [InnerProductSpace.laplacian_const]; rfl
    rw [hlc1, hlc2, zero_add, add_zero, laplacian_axialCoord_sq hn0 x,
      laplacian_comp_cylCrossProj hn0 (A.contDiff_barrier.of_le (by simp)) x]
  have hΔ_le : Δ ψ x ≤ 2 + M_Δ := by
    rw [hlap_ψ]
    have h1 : |Δ A.barrier (cylCrossProj x)| ≤ M_Δ := by
      simpa [Real.norm_eq_abs] using hM_Δ (cylCrossProj x)
    linarith [(abs_le.mp h1).2]
  have hgnorm : ‖gradient ψ x‖ ≤ 2 * |axialCoord x| + M_g := by
    rw [hgrad_ψ x]
    have h1 : ‖cylCoordInsert (n := n) 0 1‖ = 1 := by
      have hsq : ‖cylCoordInsert (n := n) 0 1‖ ^ 2 = 1 ^ 2 := by
        rw [norm_cylCoordInsert_sq hn0]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    calc ‖(2 * axialCoord x) • cylCoordInsert 0 1 +
            cylLiftNormal (gradient A.barrier (cylCrossProj x))‖
        ≤ ‖(2 * axialCoord x) • cylCoordInsert 0 1‖ +
            ‖cylLiftNormal (gradient A.barrier (cylCrossProj x))‖ := norm_add_le _ _
      _ = |2 * axialCoord x| * 1 + ‖gradient A.barrier (cylCrossProj x)‖ := by
          rw [norm_smul, Real.norm_eq_abs, h1, norm_cylLiftNormal hn0]
      _ ≤ 2 * |axialCoord x| + M_g := by
          rw [abs_mul, abs_of_pos two_pos, mul_one]; linarith [hM_g (cylCrossProj x)]
  have hdrift : |inner ℝ (k x) (gradient ψ x)| ≤ M_k * (2 + M_g) * (1 + (axialCoord x) ^ 2) := by
    have hcs : |inner ℝ (k x) (gradient ψ x)| ≤ ‖k x‖ * ‖gradient ψ x‖ :=
      abs_real_inner_le_norm _ _
    have h2ax : 2 * |axialCoord x| ≤ 1 + (axialCoord x) ^ 2 := by
      nlinarith [sq_nonneg (|axialCoord x| - 1), sq_abs (axialCoord x)]
    calc |inner ℝ (k x) (gradient ψ x)|
        ≤ M_k * (2 * |axialCoord x| + M_g) := by
          calc |inner ℝ (k x) (gradient ψ x)|
              ≤ ‖k x‖ * ‖gradient ψ x‖ := hcs
            _ ≤ M_k * (2 * |axialCoord x| + M_g) := by
                gcongr; exact hk_bdd x hx
      _ ≤ M_k * ((1 + (axialCoord x) ^ 2) + M_g * (1 + (axialCoord x) ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (axialCoord x)]
      _ ≤ M_k * (2 + M_g) * (1 + (axialCoord x) ^ 2) := by
          nlinarith [sq_nonneg (axialCoord x)]
  have hψ_ge : 1 + (axialCoord x) ^ 2 ≤ ψ x := by linarith [hψ_low x]
  have h1_le : 1 ≤ 1 + (axialCoord x) ^ 2 := by nlinarith [sq_nonneg (axialCoord x)]
  rw [stationaryDriftOp_apply]
  have hdr_low : -(M_k * (2 + M_g) * (1 + (axialCoord x) ^ 2)) ≤
      inner ℝ (k x) (gradient ψ x) := (abs_le.mp hdrift).1
  nlinarith [hψ_low x]

/-- Core `Λ = 0` unbounded-cylinder active-locus weak parabolic minimum principle. -/
private lemma cyl_weak_minimum_active_zero (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k)
    {t₀ t₁ : ℝ} (_ht : t₀ < t₁) {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)))
    (hlow : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), -B ≤ w t x)
    (hdt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc1 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (w t) x)
    (hc2 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (w t) x)
    (hinit : ∀ x ∈ closure (cylDomain Ω), 0 ≤ w t₀ x)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, w t x < 0 →
      0 ≤ deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x)
    (hbc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, w t x < 0 →
      ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (w t) x) (cylLiftNormal ν') ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), 0 ≤ w t x := by
  have hn0 : 0 < n := by omega
  have hd : 0 < n - 1 := by omega
  obtain ⟨B₀, hB₀⟩ := hlow
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), -B ≤ w t x := fun t ht x hx ↦
    (neg_le_neg (le_max_left B₀ 0)).trans (hB₀ t ht x hx)
  obtain ⟨ψ, μ, hμ_pos, hψ_cd, hψ_low, hψ_bc, hψ_pde⟩ :=
    exists_cylSuperBarrier hn hΩ hMk hk_bdd
  intro t_tgt ht_tgt x_tgt hx_tgt
  suffices hε : ∀ ε : ℝ, 0 < ε →
      0 ≤ w t_tgt x_tgt + ε * Real.exp (μ * (t_tgt - t₀)) * ψ x_tgt by
    by_contra hlt
    push Not at hlt
    have hP_pos : 0 < Real.exp (μ * (t_tgt - t₀)) * ψ x_tgt :=
      mul_pos (Real.exp_pos _) (by nlinarith [hψ_low x_tgt, sq_nonneg (axialCoord x_tgt)])
    have hψ_pos : 0 < ψ x_tgt := by nlinarith [hψ_low x_tgt, sq_nonneg (axialCoord x_tgt)]
    let ε : ℝ := (-w t_tgt x_tgt) / (2 * (Real.exp (μ * (t_tgt - t₀)) * ψ x_tgt))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hval := hε ε hε_pos
    have hcalc : ε * Real.exp (μ * (t_tgt - t₀)) * ψ x_tgt = (-w t_tgt x_tgt) / 2 := by
      rw [mul_assoc]; dsimp only [ε]
      field_simp [(Real.exp_pos (μ * (t_tgt - t₀))).ne', hψ_pos.ne']
    linarith
  intro ε hε
  by_contra hneg
  push Not at hneg
  let P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ Real.exp (μ * (s - t₀)) * ψ x
  let v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ w s x + ε * P s x
  have hP_ge : ∀ s ∈ Icc t₀ t₁, ∀ x, 2 + (axialCoord x) ^ 2 ≤ P s x := fun s hs x ↦ by
    have hexp : 1 ≤ Real.exp (μ * (s - t₀)) :=
      Real.one_le_exp (mul_nonneg hμ_pos.le (by linarith [hs.1]))
    have hψp : 0 ≤ 2 + (axialCoord x) ^ 2 := by positivity
    calc 2 + (axialCoord x) ^ 2 = 1 * (2 + (axialCoord x) ^ 2) := (one_mul _).symm
      _ ≤ Real.exp (μ * (s - t₀)) * ψ x := mul_le_mul hexp (hψ_low x) hψp (Real.exp_pos _).le
  let R : ℝ := max (|axialCoord x_tgt| + 1) (Real.sqrt (B / ε + 1) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hfar : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), R ≤ |axialCoord x| → 0 < v s x := by
    intro s hs x hx hax
    have hsq1 : B / ε + 1 ≤ (axialCoord x) ^ 2 := by
      have h1 : Real.sqrt (B / ε + 1) ≤ |axialCoord x| := by
        linarith [le_max_right (|axialCoord x_tgt| + 1) (Real.sqrt (B / ε + 1) + 1)]
      have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (B / ε + 1)]) h1
      rw [Real.sq_sqrt (by positivity), sq_abs] at h2
      exact h2
    have h3 : B + ε ≤ ε * (axialCoord x) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq1 hε.le
      have hdiv : ε * (B / ε + 1) = B + ε := by field_simp [hε.ne']
      linarith
    have h4 := hB s hs x hx
    have h5 := hP_ge s hs x
    dsimp only [v]
    nlinarith
  let K_sp : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ closure (cylDomain Ω) ∧ |axialCoord x| ≤ R}
  have hK_sp_compact : IsCompact K_sp := by
    have hEq : K_sp = (cylSplitEquiv hn0).symm '' (closure Ω ×ˢ Icc (-R) R) := by
      ext x; constructor
      · rintro ⟨hx_cl, hax⟩
        rw [closure_cylDomain hn0, mem_preimage] at hx_cl
        exact ⟨(cylCrossProj x, axialCoord x), ⟨hx_cl, abs_le.mp hax⟩, by
          simp [cylCoordInsert_cylCrossProj_axialCoord hn0]⟩
      · rintro ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [closure_cylDomain hn0, mem_preimage, cylSplitEquiv_symm_apply,
            cylCrossProj_cylCoordInsert hn0]; exact hy
        · rw [cylSplitEquiv_symm_apply, axialCoord_cylCoordInsert hn0]; exact abs_le.mpr hs
    rw [hEq]
    exact (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn0).symm.continuous
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ t₁ ×ˢ K_sp) := by
    have hP_cont : Continuous (Function.uncurry P) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))).mul
        (hψ_cd.continuous.comp continuous_snd)
    have hw_sub : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ K_sp) :=
      hcont.mono (prod_mono Subset.rfl fun _ hx ↦ hx.1)
    exact ContinuousOn.add hw_sub (continuousOn_const.mul hP_cont.continuousOn)
  have htgt_mem : (t_tgt, x_tgt) ∈ Icc t₀ t₁ ×ˢ K_sp :=
    ⟨ht_tgt, hx_tgt, by linarith [le_max_left (|axialCoord x_tgt| + 1) (Real.sqrt (B / ε + 1) + 1)]⟩
  obtain ⟨⟨t_m, x_m⟩, hmem_m, hmin_m⟩ :=
    (isCompact_Icc.prod hK_sp_compact).exists_isMinOn ⟨(t_tgt, x_tgt), htgt_mem⟩ hv_cont
  have hv_m_neg : v t_m x_m < 0 := by
    have hle : v t_m x_m ≤ v t_tgt x_tgt := isMinOn_iff.mp hmin_m (t_tgt, x_tgt) htgt_mem
    have hvt : v t_tgt x_tgt < 0 := by dsimp only [v, P]; linarith
    exact lt_of_le_of_lt hle hvt
  have hv_glob : ∀ s ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), v t_m x_m ≤ v s x := by
    intro s hs x hx
    by_cases hax : |axialCoord x| ≤ R
    · exact isMinOn_iff.mp hmin_m (s, x) ⟨hs, hx, hax⟩
    · exact le_of_lt (hv_m_neg.trans (hfar s hs x hx (le_of_not_ge hax)))
  have hw_m_neg : w t_m x_m < 0 := by
    have hPm : 0 < P t_m x_m := lt_of_lt_of_le (by positivity) (hP_ge t_m hmem_m.1 x_m)
    dsimp only [v] at hv_m_neg
    nlinarith
  have htm_gt : t₀ < t_m := by
    rcases eq_or_lt_of_le hmem_m.1.1 with heq | hlt
    · exfalso
      dsimp only at heq
      have h0 := hinit x_m hmem_m.2.1
      have hPm : 0 < P t_m x_m := lt_of_lt_of_le (by positivity) (hP_ge t_m hmem_m.1 x_m)
      rw [heq] at h0
      dsimp only [v] at hv_m_neg
      nlinarith
    · exact hlt
  have htm_Ioc : t_m ∈ Ioc t₀ t₁ := ⟨htm_gt, hmem_m.1.2⟩
  -- Rule out boundary minimum `x_m ∈ cylLateralBoundary Ω`.
  have hxm_dom : x_m ∈ cylDomain Ω := by
    by_contra hnot
    have hxm_fr : x_m ∈ cylLateralBoundary Ω := by
      rw [← frontier_cylDomain, frontier, (isOpen_cylDomain hΩ.isOpen).interior_eq]
      exact ⟨hmem_m.2.1, hnot⟩
    obtain ⟨ν', hν'⟩ := exists_hasInwardUnitNormalAt_of_isSmoothBoundedDomain hΩ
      (mem_cylLateralBoundary_iff.mp hxm_fr).2
    have hν_cyl : HasInwardUnitNormalAt (cylDomain Ω) (cylLiftNormal ν') x_m := by
      have h1 := hasInwardUnitNormalAt_cylLiftNormal hn0 hν' (axialCoord x_m)
      rwa [cylCoordInsert_cylCrossProj_axialCoord hn0] at h1
    obtain ⟨-, -, ⟨δ, hδ_pos, hray⟩, -⟩ := hasInwardUnitNormalAt_iff.mp hν_cyl
    have hv_c1 : DifferentiableAt ℝ (v t_m) x_m :=
      ((hc1 t_m htm_Ioc x_m hxm_fr).differentiableAt one_ne_zero).add
        (((hψ_cd.differentiable (by simp) x_m).const_mul _).const_mul ε)
    have hcurve : HasDerivAt (fun r : ℝ ↦ x_m + r • cylLiftNormal ν') (cylLiftNormal ν') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cylLiftNormal ν')).const_add x_m
    have hray_d : HasDerivAt (fun r : ℝ ↦ v t_m (x_m + r • cylLiftNormal ν'))
        (fderiv ℝ (v t_m) x_m (cylLiftNormal ν')) 0 := by
      have hf : HasFDerivAt (v t_m) (fderiv ℝ (v t_m) x_m)
          ((fun r : ℝ ↦ x_m + r • cylLiftNormal ν') 0) := by
        simpa using hv_c1.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hcurve
    have hmin_ray : IsLocalMinOn (fun r : ℝ ↦ v t_m (x_m + r • cylLiftNormal ν')) (Ici 0) 0 := by
      refine Filter.eventually_of_mem (Ico_mem_nhdsGE hδ_pos) fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp
      · simpa using hv_glob t_m hmem_m.1 (x_m + r • cylLiftNormal ν')
          (subset_closure (hray r ⟨hr_pos, hr.2⟩))
    have hderiv_nn : 0 ≤ fderiv ℝ (v t_m) x_m (cylLiftNormal ν') :=
      hmin_ray.hasDerivWithinAt_Ici_nonneg hray_d.hasDerivWithinAt
    have hfd_v : fderiv ℝ (v t_m) x_m (cylLiftNormal ν') =
        inner ℝ (gradient (w t_m) x_m) (cylLiftNormal ν') +
          ε * Real.exp (μ * (t_m - t₀)) * inner ℝ (gradient ψ x_m) (cylLiftNormal ν') := by
      have hw_d := (hc1 t_m htm_Ioc x_m hxm_fr).differentiableAt one_ne_zero
      have hψ_d := hψ_cd.differentiable (by simp) x_m
      have hP_d : HasFDerivAt (fun y ↦ ε * P t_m y)
          ((ε * Real.exp (μ * (t_m - t₀))) • fderiv ℝ ψ x_m) x_m := by
        have hEq : (fun y ↦ ε * P t_m y) = fun y ↦ (ε * Real.exp (μ * (t_m - t₀))) * ψ y :=
          funext fun y ↦ by dsimp only [P]; ring
        rw [hEq]; exact hψ_d.hasFDerivAt.const_mul _
      rw [(hw_d.hasFDerivAt.fun_add hP_d).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, gradient, InnerProductSpace.toDual_symm_apply]
    have h1 := hbc t_m htm_Ioc x_m hxm_fr hw_m_neg ν' hν'
    have h2 := hψ_bc x_m hxm_fr ν' hν'
    rw [h2] at hfd_v
    have hpos : 0 < ε * Real.exp (μ * (t_m - t₀)) := mul_pos hε (Real.exp_pos _)
    linarith
  -- Interior minimum `(t_m, x_m) ∈ (t₀, t₁] × cylDomain Ω`: contradict strict super-barrier PDE.
  have hdt_v : HasDerivAt (fun s ↦ v s x_m)
      (deriv (fun s ↦ w s x_m) t_m + ε * μ * Real.exp (μ * (t_m - t₀)) * ψ x_m) t_m := by
    have h1 := (hdt t_m htm_Ioc x_m hxm_dom).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ Real.exp (μ * (s - t₀)))
        (μ * Real.exp (μ * (t_m - t₀))) t_m := by
      have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s - t₀)) μ t_m := by
        simpa using ((hasDerivAt_id t_m).sub_const t₀).const_mul μ
      exact hlin.exp.congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ ε * P s x_m)
        (ε * μ * Real.exp (μ * (t_m - t₀)) * ψ x_m) t_m := by
      have hEq : (fun s ↦ ε * P s x_m) = fun s ↦ (ε * ψ x_m) * Real.exp (μ * (s - t₀)) :=
        funext fun s ↦ by dsimp only [P]; ring
      rw [hEq]
      exact (h2.const_mul (ε * ψ x_m)).congr_deriv (by ring)
    exact h1.fun_add h3
  have hmin_t : IsLocalMinOn (fun s ↦ v s x_m) (Iic t_m) t_m :=
    Filter.mem_of_superset (Icc_mem_nhdsLE htm_gt) fun s hs ↦
      hv_glob s ⟨hs.1, hs.2.trans hmem_m.1.2⟩ x_m hmem_m.2.1
  have hdt_le : deriv (fun s ↦ w s x_m) t_m + ε * μ * Real.exp (μ * (t_m - t₀)) * ψ x_m ≤ 0 :=
    hmin_t.hasDerivWithinAt_Iic_nonpos hdt_v.hasDerivWithinAt
  have hlocmin_x : IsLocalMin (v t_m) x_m :=
    Filter.eventually_of_mem ((isOpen_cylDomain hΩ.isOpen).mem_nhds hxm_dom) fun y hy ↦
      hv_glob t_m hmem_m.1 y (subset_closure hy)
  have hψ_c2 : ContDiffAt ℝ 2 ψ x_m := (hψ_cd.of_le (by simp)).contDiffAt
  have hEq_v : v t_m = w t_m + (ε * Real.exp (μ * (t_m - t₀))) • ψ :=
    funext fun y ↦ by simp only [v, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hc_mul : ContDiffAt ℝ 2 ((ε * Real.exp (μ * (t_m - t₀))) • ψ) x_m :=
    contDiffAt_const.smul hψ_c2
  have hvc2 : ContDiffAt ℝ 2 (v t_m) x_m := by
    rw [hEq_v]; exact (hc2 t_m htm_Ioc x_m hxm_dom).add hc_mul
  have hlap_v_nn : 0 ≤ Δ (v t_m) x_m := TauCeti.laplacian_nonneg_of_isLocalMin hvc2 hlocmin_x
  have hgrad_v_0 : gradient (v t_m) x_m = 0 := by
    rw [gradient, hlocmin_x.fderiv_eq_zero, map_zero]
  have hL_v_le : stationaryDriftOp k (v t_m) x_m ≤ 0 := by
    rw [stationaryDriftOp_apply, hgrad_v_0, inner_zero_right, add_zero]
    linarith
  have hL_v_eq : stationaryDriftOp k (v t_m) x_m =
      stationaryDriftOp k (w t_m) x_m +
        ε * Real.exp (μ * (t_m - t₀)) * stationaryDriftOp k ψ x_m := by
    have hw_c2 := hc2 t_m htm_Ioc x_m hxm_dom
    have hlap_eq : Δ (v t_m) x_m =
        Δ (w t_m) x_m + (ε * Real.exp (μ * (t_m - t₀))) * Δ ψ x_m := by
      rw [hEq_v, hw_c2.laplacian_add hc_mul,
        InnerProductSpace.laplacian_smul (ε * Real.exp (μ * (t_m - t₀))) hψ_c2, smul_eq_mul]
    have hfd_eq : fderiv ℝ (v t_m) x_m =
        fderiv ℝ (w t_m) x_m + (ε * Real.exp (μ * (t_m - t₀))) • fderiv ℝ ψ x_m := by
      rw [hEq_v]
      exact ((hw_c2.differentiableAt (by norm_num)).hasFDerivAt.add
        ((hψ_c2.differentiableAt (by norm_num)).hasFDerivAt.const_smul _)).fderiv
    have hgr_eq : inner ℝ (k x_m) (gradient (v t_m) x_m) =
        inner ℝ (k x_m) (gradient (w t_m) x_m) +
          (ε * Real.exp (μ * (t_m - t₀))) * inner ℝ (k x_m) (gradient ψ x_m) := by
      rw [real_inner_comm (gradient (v t_m) x_m) (k x_m),
        real_inner_comm (gradient (w t_m) x_m) (k x_m),
        real_inner_comm (gradient ψ x_m) (k x_m),
        gradient, gradient, gradient, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, hfd_eq,
        add_apply, smul_apply, smul_eq_mul]
    rw [stationaryDriftOp_apply, stationaryDriftOp_apply, stationaryDriftOp_apply,
      hlap_eq, hgr_eq]
    ring
  have h1 := hpde t_m htm_Ioc x_m hxm_dom hw_m_neg
  have h2 := hψ_pde x_m hxm_dom
  have hexp_pos : 0 < Real.exp (μ * (t_m - t₀)) := Real.exp_pos _
  have h3 : 0 < ε * Real.exp (μ * (t_m - t₀)) * (μ * ψ x_m + stationaryDriftOp k ψ x_m) :=
    mul_pos (mul_pos hε hexp_pos) h2
  linarith

/-- **Active-locus unbounded-cylinder weak parabolic minimum principle:** for `n ≥ 2`, a smooth
bounded cross-section `Ω`, a bounded drift `‖k x‖ ≤ M_k` on `cylDomain Ω`, `t₀ < t₁`, and arbitrary
`Λ : ℝ`, any bounded-below continuous function `w` on `[t₀, t₁] × closure (cylDomain Ω)` with
`0 ≤ w t₀` that satisfies `0 ≤ ∂_t w + L_k w + Λ w` on `{w < 0} ∩ ((t₀, t₁] × cylDomain Ω)` and
`⟪∇w, cylLiftNormal ν'⟫ ≤ 0` on `{w < 0} ∩ ((t₀, t₁] × cylLateralBoundary Ω)` is nonnegative on
`[t₀, t₁] × closure (cylDomain Ω)`. -/
theorem cyl_weak_minimum_active (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (Λ : ℝ) {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)))
    (hlow : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), -B ≤ w t x)
    (hdt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc1 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (w t) x)
    (hc2 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (w t) x)
    (hinit : ∀ x ∈ closure (cylDomain Ω), 0 ≤ w t₀ x)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, w t x < 0 →
      0 ≤ deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x + Λ * w t x)
    (hbc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, w t x < 0 →
      ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (w t) x) (cylLiftNormal ν') ≤ 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), 0 ≤ w t x := by
  let wt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ Real.exp (Λ * (t - t₀)) * w t x
  obtain ⟨B₀, hB₀⟩ := hlow
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hwt_nn : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), 0 ≤ wt t x := by
    refine cyl_weak_minimum_active_zero hn hΩ hMk hk_bdd ht (w := wt) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn.mul hcont
    · refine ⟨Real.exp (|Λ| * (t₁ - t₀)) * B, fun t ht' x hx ↦ ?_⟩
      have hexp_le : Real.exp (Λ * (t - t₀)) ≤ Real.exp (|Λ| * (t₁ - t₀)) :=
        Real.exp_le_exp.mpr (by
          calc Λ * (t - t₀) ≤ |Λ| * (t - t₀) :=
                mul_le_mul_of_nonneg_right (le_abs_self Λ) (by linarith [ht'.1])
            _ ≤ |Λ| * (t₁ - t₀) :=
                mul_le_mul_of_nonneg_left (by linarith [ht'.2]) (abs_nonneg Λ))
      have hw_ge : -B ≤ w t x := (neg_le_neg (le_max_left B₀ 0)).trans (hB₀ t ht' x hx)
      dsimp only [wt]
      nlinarith [Real.exp_pos (Λ * (t - t₀))]
    · intro t ht' x hx
      have he : DifferentiableAt ℝ (fun s ↦ Real.exp (Λ * (s - t₀))) t :=
        ((differentiableAt_id.sub_const t₀).const_mul Λ).exp
      exact he.mul (hdt t ht' x hx)
    · intro t ht' x hx
      exact contDiffAt_const.mul (hc1 t ht' x hx)
    · intro t ht' x hx
      exact contDiffAt_const.mul (hc2 t ht' x hx)
    · intro x hx; simp [wt, hinit x hx]
    · intro t ht' x hx hwt_neg
      have hexp_pos : 0 < Real.exp (Λ * (t - t₀)) := Real.exp_pos _
      have hw_neg : w t x < 0 := by dsimp only [wt] at hwt_neg; nlinarith
      have hlin : HasDerivAt (fun s : ℝ ↦ Λ * (s - t₀)) Λ t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul Λ
      have he : HasDerivAt (fun s ↦ Real.exp (Λ * (s - t₀)))
          (Λ * Real.exp (Λ * (t - t₀))) t := hlin.exp.congr_deriv (by ring)
      have hdt_wt : deriv (fun s ↦ wt s x) t =
          Real.exp (Λ * (t - t₀)) * (deriv (fun s ↦ w s x) t + Λ * w t x) := by
        have hmul := he.fun_mul (hdt t ht' x hx).hasDerivAt
        rw [hmul.deriv]; ring
      have hw_c2 := hc2 t ht' x hx
      have hlap_wt : Δ (wt t) x = Real.exp (Λ * (t - t₀)) * Δ (w t) x := by
        have hEq : wt t = Real.exp (Λ * (t - t₀)) • w t := rfl
        rw [hEq, InnerProductSpace.laplacian_smul (Real.exp (Λ * (t - t₀))) hw_c2, smul_eq_mul]
      have hgr_wt : gradient (wt t) x = Real.exp (Λ * (t - t₀)) • gradient (w t) x := by
        have h1 := ((hw_c2.differentiableAt (by norm_num)).hasFDerivAt.const_mul
          (Real.exp (Λ * (t - t₀)))).fderiv
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (wt t) x) = _
        rw [show fderiv ℝ (wt t) x = Real.exp (Λ * (t - t₀)) • fderiv ℝ (w t) x from h1,
          map_smul]; rfl
      rw [hdt_wt, stationaryDriftOp_apply, hlap_wt, hgr_wt, inner_smul_right]
      have h0 := hpde t ht' x hx hw_neg
      rw [stationaryDriftOp_apply] at h0
      nlinarith
    · intro t ht' x hx hwt_neg ν' hν'
      have hexp_pos : 0 < Real.exp (Λ * (t - t₀)) := Real.exp_pos _
      have hw_neg : w t x < 0 := by dsimp only [wt] at hwt_neg; nlinarith
      have hgr_wt : gradient (wt t) x = Real.exp (Λ * (t - t₀)) • gradient (w t) x := by
        have h1 := (((hc1 t ht' x hx).differentiableAt one_ne_zero).hasFDerivAt.const_mul
          (Real.exp (Λ * (t - t₀)))).fderiv
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (wt t) x) = _
        rw [show fderiv ℝ (wt t) x = Real.exp (Λ * (t - t₀)) • fderiv ℝ (w t) x from h1,
          map_smul]; rfl
      rw [hgr_wt, inner_smul_left, conj_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (hbc t ht' x hx hw_neg ν' hν')
  intro t ht' x hx
  have h0 := hwt_nn t ht' x hx
  dsimp only [wt] at h0
  exact nonneg_of_mul_nonneg_right h0 (Real.exp_pos _)

/-- **Weighted `C⁰` bound for linear cylindrical Neumann IBVPs:** for `n ≥ 2`, a smooth bounded
cross-section `Ω`, a bounded drift `‖k x‖ ≤ M_k` on `cylDomain Ω`, `t₀ < t₁`, `Λ ≥ 0`, `α > 0`, and
`M ≥ 0`, any bounded classical homogeneous Neumann solution `w` on
`[t₀, t₁] × closure (cylDomain Ω)` with `w t₀ = 0` and
`|∂_t w + L_k w + Λ w| ≤ M e^{α (t - t₀)}` satisfies
`|w t x| ≤ (M / (α + Λ)) e^{α (t - t₀)}` on `[t₀, t₁] × closure (cylDomain Ω)`. -/
theorem cyl_picard_weighted_sup_bound (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {Λ α M : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 < α) (hM : 0 ≤ M)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)))
    (hbdd : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), |w t x| ≤ B)
    (hdt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hc1 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (w t) x)
    (hc2 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (w t) x)
    (hinit : ∀ x ∈ closure (cylDomain Ω), w t₀ x = 0)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω,
      |deriv (fun s ↦ w s x) t + stationaryDriftOp k (w t) x + Λ * w t x| ≤
        M * Real.exp (α * (t - t₀)))
    (hbc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω,
      ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (w t) x) (cylLiftNormal ν') = 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω),
      |w t x| ≤ (M / (α + Λ)) * Real.exp (α * (t - t₀)) := by
  obtain ⟨B, hB⟩ := hbdd
  have hαΛ : 0 < α + Λ := by linarith
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t _ ↦ (M / (α + Λ)) * Real.exp (α * (t - t₀))
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const)))
  have hΦ_dt : ∀ t x, HasDerivAt (fun s ↦ Φ s x)
      ((α * M / (α + Λ)) * Real.exp (α * (t - t₀))) t := fun t x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α * (s - t₀)) α t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul α
    have he : HasDerivAt (fun s ↦ Real.exp (α * (s - t₀)))
        (α * Real.exp (α * (t - t₀))) t := hlin.exp.congr_deriv (by ring)
    exact (he.const_mul (M / (α + Λ))).congr_deriv (by ring)
  have hΦ_pde : ∀ t x, deriv (fun s ↦ Φ s x) t + stationaryDriftOp k (Φ t) x + Λ * Φ t x =
      M * Real.exp (α * (t - t₀)) := fun t x ↦ by
    rw [(hΦ_dt t x).deriv, stationaryDriftOp_apply]
    have hlap : Δ (Φ t) x = 0 := by rw [InnerProductSpace.laplacian_const]; rfl
    have hgr : gradient (Φ t) x = 0 := by simp [gradient, Φ]
    rw [hlap, hgr, inner_zero_right, neg_zero, add_zero]
    dsimp only [Φ]; field_simp [hαΛ.ne']; ring
  have haux : ∀ sgn : ℝ, |sgn| = 1 → ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω),
      0 ≤ Φ t x + sgn * w t x := fun sgn hsgn ↦ by
    refine cyl_weak_minimum_active hn hΩ hMk hk_bdd ht Λ
      (w := fun t x ↦ Φ t x + sgn * w t x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hΦ_cont.continuousOn.add (continuousOn_const.mul hcont)
    · refine ⟨max B 0, fun t ht' x hx ↦ ?_⟩
      have h1 : 0 ≤ Φ t x := mul_nonneg (div_nonneg hM hαΛ.le) (Real.exp_pos _).le
      have h2 : |sgn * w t x| ≤ B := by rw [abs_mul, hsgn, one_mul]; exact hB t ht' x hx
      linarith [(abs_le.mp h2).1, le_max_left B 0]
    · intro t ht' x hx
      exact (hΦ_dt t x).differentiableAt.add ((hdt t ht' x hx).const_mul sgn)
    · intro t ht' x hx; exact contDiffAt_const.add (contDiffAt_const.mul (hc1 t ht' x hx))
    · intro t ht' x hx; exact contDiffAt_const.add (contDiffAt_const.mul (hc2 t ht' x hx))
    · intro x hx
      rw [hinit x hx, mul_zero, add_zero]
      exact mul_nonneg (div_nonneg hM hαΛ.le) (Real.exp_pos _).le
    · intro t ht' x hx _
      have hw_c2 := hc2 t ht' x hx
      have hdt_sum : deriv (fun s ↦ Φ s x + sgn * w s x) t =
          deriv (fun s ↦ Φ s x) t + sgn * deriv (fun s ↦ w s x) t := by
        exact ((hΦ_dt t x).fun_add ((hdt t ht' x hx).hasDerivAt.const_mul sgn)).deriv.trans
          (by rw [(hΦ_dt t x).deriv])
      have hlap_sum : Δ (fun y ↦ Φ t y + sgn * w t y) x = sgn * Δ (w t) x := by
        have hEq : (fun y ↦ Φ t y + sgn * w t y) = Φ t + sgn • w t := rfl
        have hsm : ContDiffAt ℝ 2 (sgn • w t) x := contDiffAt_const.smul hw_c2
        have h1 : Δ (Φ t + sgn • w t) x = Δ (Φ t) x + Δ (sgn • w t) x :=
          contDiffAt_const.laplacian_add hsm
        have h2 : Δ (Φ t) x = 0 := by rw [InnerProductSpace.laplacian_const]; rfl
        rw [hEq, h1, h2, zero_add, InnerProductSpace.laplacian_smul sgn hw_c2, smul_eq_mul]
      have hgr_sum : gradient (fun y ↦ Φ t y + sgn * w t y) x = sgn • gradient (w t) x := by
        have hfd := (hasFDerivAt_const (Φ t x) x).fun_add
          ((hw_c2.differentiableAt (by norm_num)).hasFDerivAt.const_mul sgn)
        change (InnerProductSpace.toDual ℝ _).symm
          (fderiv ℝ (fun y ↦ Φ t x + sgn * w t y) x) = _
        rw [hfd.fderiv, zero_add, map_smul]; rfl
      rw [hdt_sum, stationaryDriftOp_apply, hlap_sum, hgr_sum, inner_smul_right]
      have hΦp := hΦ_pde t x
      rw [stationaryDriftOp_apply] at hΦp
      have hlapΦ : Δ (Φ t) x = 0 := by rw [InnerProductSpace.laplacian_const]; rfl
      have hgrΦ : gradient (Φ t) x = 0 := by simp [gradient, Φ]
      rw [hlapΦ, hgrΦ, inner_zero_right, neg_zero, add_zero] at hΦp
      have hbound := hpde t ht' x hx
      rw [stationaryDriftOp_apply] at hbound
      have hsgn_bd : |sgn * (deriv (fun s ↦ w s x) t +
          (-Δ (w t) x + inner ℝ (k x) (gradient (w t) x)) + Λ * w t x)| ≤
          M * Real.exp (α * (t - t₀)) := by
        rwa [abs_mul, hsgn, one_mul]
      linarith [(abs_le.mp hsgn_bd).1]
    · intro t ht' x hx _ ν' hν'
      have hfd := (hasFDerivAt_const (Φ t x) x).fun_add
        (((hc1 t ht' x hx).differentiableAt one_ne_zero).hasFDerivAt.const_mul sgn)
      have hgr : gradient (fun y ↦ Φ t y + sgn * w t y) x = sgn • gradient (w t) x := by
        change (InnerProductSpace.toDual ℝ _).symm
          (fderiv ℝ (fun y ↦ Φ t x + sgn * w t y) x) = _
        rw [hfd.fderiv, zero_add, map_smul]; rfl
      rw [hgr, inner_smul_left, conj_trivial, hbc t ht' x hx ν' hν', mul_zero]
  intro t ht' x hx
  have hpos := haux (-1) (by norm_num) t ht' x hx
  have hneg := haux 1 (by norm_num) t ht' x hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniqueness for bounded linear cylindrical Neumann IBVPs** on `[t₀, t₁]`: for `n ≥ 2`, a smooth
bounded cross-section `Ω`, a bounded drift `‖k x‖ ≤ M_k` on `cylDomain Ω`, `t₀ < t₁`, and arbitrary
`Λ : ℝ`, any two bounded classical solutions `u, v` on `[t₀, t₁] × closure (cylDomain Ω)` with
matching initial data at `t₀`, matching residuals `(∂_t + L_k + Λ) u = (∂_t + L_k + Λ) v` on
`(t₀, t₁] × cylDomain Ω`, and matching lateral inward normal derivatives coincide everywhere on
`[t₀, t₁] × closure (cylDomain Ω)`. -/
theorem cyl_weak_uniqueness_linear (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M_k : ℝ}
    (hMk : 0 ≤ M_k) (hk_bdd : ∀ x ∈ cylDomain Ω, ‖k x‖ ≤ M_k)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (Λ : ℝ) {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)))
    (hu_bdd : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), |u t x| ≤ B)
    (hv_bdd : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), |v t x| ≤ B)
    (hu_dt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_dt : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hu_c1 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (u t) x)
    (hv_c1 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (v t) x)
    (hu_c2 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x)
    (hv_c2 : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (v t) x)
    (hinit : ∀ x ∈ closure (cylDomain Ω), u t₀ x = v t₀ x)
    (hpde : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω,
      deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x + Λ * u t x =
        deriv (fun s ↦ v s x) t + stationaryDriftOp k (v t) x + Λ * v t x)
    (hbc : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω,
      ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
        inner ℝ (gradient (u t) x) (cylLiftNormal ν') =
          inner ℝ (gradient (v t) x) (cylLiftNormal ν')) :
    ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), u t x = v t x := by
  obtain ⟨Bu, hBu⟩ := hu_bdd
  obtain ⟨Bv, hBv⟩ := hv_bdd
  have hle : ∀ (a b : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn (Function.uncurry a) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)) →
      ContinuousOn (Function.uncurry b) (Icc t₀ t₁ ×ˢ closure (cylDomain Ω)) →
      (∃ B, ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), -B ≤ a t x - b t x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ a s x) t) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ b s x) t) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (a t) x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (b t) x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (a t) x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (b t) x) →
      (∀ x ∈ closure (cylDomain Ω), b t₀ x ≤ a t₀ x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylDomain Ω,
        deriv (fun s ↦ b s x) t + stationaryDriftOp k (b t) x + Λ * b t x ≤
          deriv (fun s ↦ a s x) t + stationaryDriftOp k (a t) x + Λ * a t x) →
      (∀ t ∈ Ioc t₀ t₁, ∀ x ∈ cylLateralBoundary Ω,
        ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          inner ℝ (gradient (a t) x) (cylLiftNormal ν') ≤
            inner ℝ (gradient (b t) x) (cylLiftNormal ν')) →
      ∀ t ∈ Icc t₀ t₁, ∀ x ∈ closure (cylDomain Ω), b t x ≤ a t x := by
    intro a b ha_c hb_c hab_l ha_dt hb_dt ha_c1 hb_c1 ha_c2 hb_c2 h0 hp hb t ht' x hx
    have hnn := cyl_weak_minimum_active hn hΩ hMk hk_bdd ht Λ
      (w := fun s y ↦ a s y - b s y) (ha_c.sub hb_c) hab_l
      (fun s hs y hy ↦ (ha_dt s hs y hy).sub (hb_dt s hs y hy))
      (fun s hs y hy ↦ (ha_c1 s hs y hy).sub (hb_c1 s hs y hy))
      (fun s hs y hy ↦ (ha_c2 s hs y hy).sub (hb_c2 s hs y hy))
      (fun y hy ↦ sub_nonneg.mpr (h0 y hy))
      (fun s hs y hy _ ↦ by
        have hdt' : deriv (fun r ↦ a r y - b r y) s =
            deriv (fun r ↦ a r y) s - deriv (fun r ↦ b r y) s :=
          ((ha_dt s hs y hy).hasDerivAt.fun_sub (hb_dt s hs y hy).hasDerivAt).deriv
        have hlap' : Δ (fun z ↦ a s z - b s z) y = Δ (a s) y - Δ (b s) y :=
          (ha_c2 s hs y hy).laplacian_sub (hb_c2 s hs y hy)
        have hgr' : gradient (fun z ↦ a s z - b s z) y =
            gradient (a s) y - gradient (b s) y := by
          have hfd := ((ha_c2 s hs y hy).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
            ((hb_c2 s hs y hy).differentiableAt (by norm_num)).hasFDerivAt
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ a s z - b s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hdt', stationaryDriftOp_apply, hlap', hgr', inner_sub_right]
        have hpi := hp s hs y hy
        rw [stationaryDriftOp_apply, stationaryDriftOp_apply] at hpi
        linarith)
      (fun s hs y hy _ ν' hν' ↦ by
        have hfd := ((ha_c1 s hs y hy).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
          ((hb_c1 s hs y hy).differentiableAt one_ne_zero).hasFDerivAt
        have hgr' : gradient (fun z ↦ a s z - b s z) y =
            gradient (a s) y - gradient (b s) y := by
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun z ↦ a s z - b s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hgr', inner_sub_left]
        linarith [hb s hs y hy ν' hν']) t ht' x hx
    linarith
  intro t ht' x hx
  have h1 := hle u v hu_cont hv_cont ⟨Bu + Bv, fun s hs y hy ↦ by
      linarith [(abs_le.mp (hBu s hs y hy)).1, (abs_le.mp (hBv s hs y hy)).2]⟩
    hu_dt hv_dt hu_c1 hv_c1 hu_c2 hv_c2 (fun y hy ↦ (hinit y hy).ge)
    (fun s hs y hy ↦ (hpde s hs y hy).ge) (fun s hs y hy ν' hν' ↦ (hbc s hs y hy ν' hν').le)
    t ht' x hx
  have h2 := hle v u hv_cont hu_cont ⟨Bu + Bv, fun s hs y hy ↦ by
      linarith [(abs_le.mp (hBv s hs y hy)).1, (abs_le.mp (hBu s hs y hy)).2]⟩
    hv_dt hu_dt hv_c1 hu_c1 hv_c2 hu_c2 (fun y hy ↦ (hinit y hy).le)
    (fun s hs y hy ↦ (hpde s hs y hy).le) (fun s hs y hy ν' hν' ↦ (hbc s hs y hy ν' hν').ge)
    t ht' x hx
  linarith

end WeakCylindricalComparison

end TauCeti.PDE

end

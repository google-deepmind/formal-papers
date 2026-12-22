/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeSobolev
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Elliptic Regularity for the Hodge Laplacian

This module proves global smooth regularity for weak `H¹` solutions of the Hodge Laplacian
equation `Δ α = η` on a compact oriented boundaryless smooth Riemannian manifold `(M, g, o)`
modelled on `Euc m` (`m ≥ 1`):

* `TauCeti.HodgeSobolev.exists_smooth_of_weak_laplacian`: if `w : FormH1 o hkl` satisfies
  `dirichletForm o hkl w v = ⟪ofSmoothL2 o hkl η, toL2 o hkl v⟫_ℝ` for all `v : FormH1 o hkl`
  with smooth `η`, then there exists a smooth `k`-form `α` with `w = ofSmoothH1 o hkl α` and
  `SmoothForm.hodgeLaplacian o hkl α = η`.

## Proof architecture

1. **Local uniform ellipticity**: in every `HodgeChart c`, conjugating `c.gInv` by the orthogonal
   frame matrix of `stdBasis m` yields a smooth, uniformly elliptic matrix field `aMat c` on
   `Metric.ball 0 R` (`uniformlyEllipticOn_aMat`).
2. **Local weak PDE identity**: extending `c.integral_inner_hodgeLaplacian_testForm` from smooth
   forms to `FormH1 o hkl` by density (`induction_on_H1`) expresses `dirichletForm w (testForm I φ)`
   as `PDE.energyFormH1 (aMat c) 0 0 (chartCoordH1 ... I w) (ofTestFunctionₗ φ)` plus smooth
   lower-order terms (`dirichletForm_testForm_eq`).
3. **Elliptic regularity bootstrap**: simultaneous induction on Sobolev order `n` on concentric
   shrinking balls `r n = 1 / 2 + 1 / 2 ^ (n + 2)` upgrades every chart coordinate `u_I` from `H¹`
   to `W^{n+1,2}` via
   `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`,
   yielding smooth local representatives `g_I` on `Metric.ball 0 (1 / 2)` via
   `TauCeti.exists_contDiffOn_ae_eq_of_forall_wkp`.
4. **Partition-of-unity gluing**: pasting `ρ_i · g_{i,I}` across a finite `HodgeChart` cover
   produces a global smooth `k`-form `α` with `ofSmoothL2 o hkl α = toL2 o hkl w`, hence
   `w = ofSmoothH1 o hkl α` and `Δ α = η`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix
open scoped RealInnerProductSpace Topology

namespace TauCeti

namespace HodgeSobolev

open HodgeLocal

section PrincipalMatrix

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]

/-! ### Section 1: Uniformly Elliptic Principal Coefficient Matrix -/

/-- Orthogonal frame matrix whose `p`-th column is the vector `stdBasis m p` in `Euc m`. -/
private def basisMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r p ↦ stdBasis m p r

/-- Principal elliptic matrix field `Q * c.gInv x * Qᵀ` in standard coordinates on `Euc m`. -/
private def aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M} (c : HodgeChart o p)
    (x : Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  basisMat m * c.gInv x * (basisMat m)ᵀ

private theorem aMat_apply {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) (x : Euc m) (r s : Fin m) :
    aMat c x r s = ∑ a : Fin m, ∑ b : Fin m,
      c.gInv x a b * stdBasis m a r * stdBasis m b s := by
  simp only [aMat, basisMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private theorem contDiff_aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) (r s : Fin m) :
    ContDiff ℝ ∞ (fun x ↦ aMat c x r s) := by
  have heq : (fun x ↦ aMat c x r s) =
      fun x ↦ ∑ a : Fin m, ∑ b : Fin m, c.gInv x a b * stdBasis m a r * stdBasis m b s :=
    funext fun x ↦ aMat_apply c x r s
  rw [heq]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    ((c.contDiff_gInv a b).mul contDiff_const).mul contDiff_const

private theorem continuous_aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) : Continuous (aMat c) :=
  continuous_pi fun r ↦ continuous_pi fun s ↦ (contDiff_aMat c r s).continuous

private theorem matrixBilinearForm_aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) (x : Euc m) (η ξ : Euc m) :
    PDE.matrixBilinearForm (aMat c x) η ξ =
      ∑ a : Fin m, ∑ b : Fin m,
        c.gInv x a b * ⟪ξ, stdBasis m b⟫_ℝ * ⟪η, stdBasis m a⟫_ℝ := by
  rw [PDE.matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, aMat_apply, Finset.mul_sum, Finset.sum_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ r : Fin m, ∑ s : Fin m, ∑ a : Fin m, ∑ b : Fin m,
        η r * (c.gInv x a b * stdBasis m a r * stdBasis m b s * ξ s)
      = ∑ r : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ s : Fin m,
          η r * (c.gInv x a b * stdBasis m a r * stdBasis m b s * ξ s) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin m, ∑ s : Fin m,
          η r * (c.gInv x a b * stdBasis m a r * stdBasis m b s * ξ s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin m, ∑ s : Fin m,
          c.gInv x a b * (stdBasis m b s * ξ s) * (stdBasis m a r * η r) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private theorem uniformlyEllipticOn_aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) (R : ℝ) :
    ∃ lam Lam : ℝ, PDE.UniformlyEllipticOn (Metric.ball (0 : Euc m) R) (aMat c) lam Lam := by
  let K : Set (Euc m) := Metric.closedBall (0 : Euc m) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  obtain ⟨lam, hlam, hlow⟩ := exists_pos_forall_posDef_quadratic_bound hK
    (fun a b ↦ (c.contDiff_gInv a b).continuous) (fun x ↦ c.gInv_posDef x)
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_forall_abs_le hK
    (f := fun t : Fin m × Fin m ↦ fun x ↦ c.gInv x t.1 t.2)
    (fun t ↦ (c.contDiff_gInv t.1 t.2).continuous)
  let Lam : ℝ := max lam ((m : ℝ) * (m : ℝ) * M)
  refine ⟨lam, Lam, PDE.uniformlyEllipticOn_iff.mpr
    ⟨hlam, le_max_left _ _, fun {x} hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
  · have hxK : x ∈ K := ball_subset_closedBall hx
    rw [← PDE.matrixBilinearForm_self, matrixBilinearForm_aMat]
    have hnorm : ‖ξ‖ ^ 2 = ∑ a : Fin m, ⟪ξ, stdBasis m a⟫_ℝ ^ 2 := by
      have h := (stdBasis m).sum_sq_inner_right ξ
      rw [← h]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_comm]
    rw [hnorm]
    have hq := hlow x hxK (fun a ↦ ⟪ξ, stdBasis m a⟫_ℝ)
    refine hq.trans_eq ?_
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · have hxK : x ∈ K := ball_subset_closedBall hx
    rw [← PDE.matrixBilinearForm_apply, matrixBilinearForm_aMat]
    have hstep1 :
        |∑ a : Fin m, ∑ b : Fin m, c.gInv x a b * ⟪ξ, stdBasis m b⟫_ℝ * ⟪η, stdBasis m a⟫_ℝ| ≤
          ∑ a : Fin m, ∑ b : Fin m, M * ‖ξ‖ * ‖η‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hab : |c.gInv x a b| ≤ M := hM (a, b) x hxK
      have hξb : |⟪ξ, stdBasis m b⟫_ℝ| ≤ ‖ξ‖ := by
        calc |⟪ξ, stdBasis m b⟫_ℝ| ≤ ‖ξ‖ * ‖stdBasis m b‖ := abs_real_inner_le_norm _ _
          _ = ‖ξ‖ := by rw [(stdBasis m).orthonormal.1 b, mul_one]
      have hηa : |⟪η, stdBasis m a⟫_ℝ| ≤ ‖η‖ := by
        calc |⟪η, stdBasis m a⟫_ℝ| ≤ ‖η‖ * ‖stdBasis m a‖ := abs_real_inner_le_norm _ _
          _ = ‖η‖ := by rw [(stdBasis m).orthonormal.1 a, mul_one]
      exact mul_le_mul (mul_le_mul hab hξb (abs_nonneg _) hM0) hηa (abs_nonneg _) (by positivity)
    calc |∑ a : Fin m, ∑ b : Fin m, c.gInv x a b * ⟪ξ, stdBasis m b⟫_ℝ * ⟪η, stdBasis m a⟫_ℝ|
        ≤ ∑ a : Fin m, ∑ b : Fin m, M * ‖ξ‖ * ‖η‖ := hstep1
      _ = ((m : ℝ) * (m : ℝ) * M) * ‖η‖ * ‖ξ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
        have hle : (m : ℝ) * (m : ℝ) * M ≤ Lam := le_max_right _ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (norm_nonneg η)) (norm_nonneg ξ)

private theorem memLp_energyIntegrand_aMat {o : Manifold.Orientation (𝓡 m) M (Fin m)} {p : M}
    (c : HodgeChart o p) (R : ℝ) :
    MemLp (fun x : Euc m ↦ PDE.energyIntegrand (aMat c x) ((0 : Euc m → Euc m) x)
        ((0 : Euc m → ℝ) x)) ⊤
      (volume.restrict (ballOpen m R : Set (Euc m))) := by
  have hcl_cpt : IsCompact (closure (ballOpen m R : Set (Euc m))) :=
    (isCompact_closedBall (0 : Euc m) R).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  exact PDE.memLp_energyIntegrand_of_continuousOn hcl_cpt (continuous_aMat c).continuousOn
    continuousOn_const continuousOn_const

/-! ### Section 2: Local Weak PDE Identity on a `HodgeChart` -/

/-- Bundle a compactly supported test function on `ballOpen m R` as a smooth function on `Euc m`. -/
private def testFunToSmooth {R : ℝ} (φ : 𝓓(ballOpen m R, ℝ)) : C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
  ⟨φ, φ.contDiff.contMDiff⟩

private theorem fderiv_testFun_eq_zero_of_notMem {R : ℝ} (φ : 𝓓(ballOpen m R, ℝ))
    {x : Euc m} (hx : x ∉ Metric.ball (0 : Euc m) R) :
    fderiv ℝ (φ : Euc m → ℝ) x = 0 := by
  have hx_not_ts : x ∉ tsupport (φ : Euc m → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
  have hev : (φ : Euc m → ℝ) =ᶠ[𝓝 x] fun _ : Euc m ↦ (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport (φ : Euc m → ℝ)).isOpen_compl.mem_nhds hx_not_ts] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq]
  exact fderiv_const_apply 0

private theorem memLp_coeffB_testFun {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) (R : ℝ)
    (I J : MultiIdx m k) (q : Fin m) (φ : 𝓓(ballOpen m R, ℝ)) :
    MemLp (fun x : Euc m ↦ (c.coeffB hkl x I J q * φ x) • stdBasis m q) 2
      (volume.restrict (ballOpen m R : Set (Euc m))) := by
  have hcont : Continuous (fun x : Euc m ↦ (c.coeffB hkl x I J q * φ x) • stdBasis m q) :=
    (((c.contDiff_coeffB hkl I J q).continuous.mul φ.continuous).smul continuous_const)
  exact hcont.continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall (0 : Euc m) R) measurableSet_ball ball_subset_closedBall 2

private theorem memLp_coeffC_testFun {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ}
    (hkl : k + l = m) {p : M} (c : HodgeChart o p) (R : ℝ)
    (I J : MultiIdx m k) (φ : 𝓓(ballOpen m R, ℝ)) :
    MemLp (fun x : Euc m ↦ c.coeffC hkl x I J * φ x) 2
      (volume.restrict (ballOpen m R : Set (Euc m))) := by
  have hcont : Continuous (fun x : Euc m ↦ c.coeffC hkl x I J * φ x) :=
    (c.contDiff_coeffC hkl I J).continuous.mul φ.continuous
  exact hcont.continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall (0 : Euc m) R) measurableSet_ball ball_subset_closedBall 2

end PrincipalMatrix

section Regularity

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  [NeZero m]

/-- Smooth case of the local weak PDE identity: for any smooth `k`-form `α`, pairing `α` against
`c.testForm I φ` under `dirichletForm` equals the chart PDE energy form plus lower-order terms. -/
private theorem dirichletForm_testForm_ofSmoothH1 {o : Manifold.Orientation (𝓡 m) M (Fin m)}
    {k l : ℕ} (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R)
    (α : SmoothForm (𝓡 m) M ℝ k) (I : MultiIdx m k) (φ : 𝓓(ballOpen m R, ℝ)) :
    dirichletForm o hkl (ofSmoothH1 o hkl α)
        (ofSmoothH1 o hkl (c.testForm I (testFunToSmooth φ) φ.hasCompactSupport)) =
      PDE.energyFormH1 (aMat c) 0 0 (chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α))
        (W1p.ofTestFunctionₗ volume (ballOpen m R) 2 φ) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        ∫ x in (ballOpen m R : Set (Euc m)),
          (c.coeffB hkl x I J q * φ x) *
            ⟪W1p.gradient (chartCoordH1 hkl c hR J (ofSmoothH1 o hkl α)) x, stdBasis m q⟫_ℝ) +
      (∑ J : MultiIdx m k,
        ∫ x in (ballOpen m R : Set (Euc m)),
          (c.coeffC hkl x I J * φ x) *
            W1p.value (chartCoordH1 hkl c hR J (ofSmoothH1 o hkl α)) x) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let φW : W1p volume (ballOpen m R) 2 := W1p.ofTestFunctionₗ volume (ballOpen m R) 2 φ
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral, dirichletForm_ofSmoothH1,
    c.integral_inner_hodgeLaplacian_testForm hm hkl α I
      (testFunToSmooth φ) φ.hasCompactSupport]
  -- Restrict the whole-space integral to `ballOpen m R`, since `tsupport φ ⊆ ball 0 R`.
  have hrestrict :
      ∫ x : Euc m,
        ((∑ a : Fin m, ∑ b : Fin m,
          c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
            fderiv ℝ (testFunToSmooth φ : Euc m → ℝ) x (stdBasis m a)) +
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) +
         ∑ J : MultiIdx m k,
          c.coeffC hkl x I J * c.coord α J x) * (testFunToSmooth φ : Euc m → ℝ) x) =
      ∫ x in (ballOpen m R : Set (Euc m)),
        ((∑ a : Fin m, ∑ b : Fin m,
          c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
            fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a)) +
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) +
         ∑ J : MultiIdx m k,
          c.coeffC hkl x I J * c.coord α J x) * φ x) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hφ0 : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h))
    have hdφ0 : fderiv ℝ (φ : Euc m → ℝ) x = 0 := fderiv_testFun_eq_zero_of_notMem φ hx
    change (∑ a : Fin m, ∑ b : Fin m,
        c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a)) + _ * φ x = 0
    simp [hφ0, hdφ0]
  rw [hrestrict]
  -- Match each of the three pieces a.e. on `ball 0 R` using smooth coordinate representatives.
  have hE_eq :
      ∫ x in (ballOpen m R : Set (Euc m)),
        PDE.matrixBilinearForm (aMat c x) (W1p.gradient φW x)
          (W1p.gradient (chartCoordH1 hkl c hR I (ofSmoothH1 o hkl α)) x) =
      ∫ x in (ballOpen m R : Set (Euc m)),
        ∑ a : Fin m, ∑ b : Fin m,
          c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
            fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a) := by
    refine integral_congr_ae ?_
    have hgradφ : (W1p.gradient φW : Euc m → Euc m) =ᵐ[volume.restrict (ballOpen m R : Set (Euc m))]
        ∇ (φ : Euc m → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    filter_upwards [hgradφ, chartCoordH1_ofSmoothH1_gradient_ae hkl c hR I α] with x hxφ hxu
    rw [hxφ, hxu, matrixBilinearForm_aMat]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_gradient_left, inner_gradient_left]
  have hB_smooth : ∀ J : MultiIdx m k, ∀ q : Fin m,
      ∫ x in (ballOpen m R : Set (Euc m)),
        (c.coeffB hkl x I J q * φ x) *
          ⟪W1p.gradient (chartCoordH1 hkl c hR J (ofSmoothH1 o hkl α)) x, stdBasis m q⟫_ℝ =
      ∫ x in (ballOpen m R : Set (Euc m)),
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x := by
    intro J q
    refine integral_congr_ae ?_
    filter_upwards [chartCoordH1_ofSmoothH1_gradient_ae hkl c hR J α] with x hx
    rw [hx, inner_gradient_left]
    ring
  have hC_smooth : ∀ J : MultiIdx m k,
      ∫ x in (ballOpen m R : Set (Euc m)),
        (c.coeffC hkl x I J * φ x) * W1p.value (chartCoordH1 hkl c hR J (ofSmoothH1 o hkl α)) x =
      ∫ x in (ballOpen m R : Set (Euc m)),
        c.coeffC hkl x I J * c.coord α J x * φ x := by
    intro J
    refine integral_congr_ae ?_
    filter_upwards [chartCoordH1_ofSmoothH1_value_ae hkl c hR J α] with x hx
    rw [hx]
    ring
  rw [hE_eq]
  simp_rw [hB_smooth, hC_smooth]
  -- Integrability on `ball 0 R` of each continuous summand.
  have hint_E : IntegrableOn (fun x : Euc m ↦ ∑ a : Fin m, ∑ b : Fin m,
      c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
        fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a)) (ballOpen m R : Set (Euc m)) := by
    have hcont : Continuous fun x : Euc m ↦ ∑ a : Fin m, ∑ b : Fin m,
        c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a) :=
      continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
        (((c.contDiff_gInv a b).continuous.mul
          (((c.contDiff_coord α I).continuous_fderiv (by simp)).clm_apply continuous_const)).mul
          ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc m) R)).mono_set ball_subset_closedBall
  have hint_B : ∀ J : MultiIdx m k, ∀ q : Fin m,
      IntegrableOn (fun x : Euc m ↦
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x)
        (ballOpen m R : Set (Euc m)) := fun J q ↦ by
    have hcont : Continuous fun x : Euc m ↦
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x :=
      ((c.contDiff_coeffB hkl I J q).continuous.mul
        (((c.contDiff_coord α J).continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        φ.continuous
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc m) R)).mono_set ball_subset_closedBall
  have hint_C : ∀ J : MultiIdx m k,
      IntegrableOn (fun x : Euc m ↦ c.coeffC hkl x I J * c.coord α J x * φ x)
        (ballOpen m R : Set (Euc m)) := fun J ↦ by
    have hcont : Continuous fun x : Euc m ↦ c.coeffC hkl x I J * c.coord α J x * φ x :=
      ((c.contDiff_coeffC hkl I J).continuous.mul (c.contDiff_coord α J).continuous).mul
        φ.continuous
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc m) R)).mono_set ball_subset_closedBall
  have hsum_B : ∑ J : MultiIdx m k, ∑ q : Fin m,
      ∫ x in (ballOpen m R : Set (Euc m)),
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x =
      ∫ x in (ballOpen m R : Set (Euc m)),
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q)) * φ x := by
    have h1 : ∀ J : MultiIdx m k,
        ∑ q : Fin m, ∫ x in (ballOpen m R : Set (Euc m)),
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x =
        ∫ x in (ballOpen m R : Set (Euc m)),
          ∑ q : Fin m, c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x :=
      fun J ↦ (integral_finsetSum _ fun q _ ↦ hint_B J q).symm
    simp_rw [h1]
    rw [← integral_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun q _ ↦ hint_B J q]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    simp only [Finset.sum_mul]
  have hsum_C : ∑ J : MultiIdx m k,
      ∫ x in (ballOpen m R : Set (Euc m)), c.coeffC hkl x I J * c.coord α J x * φ x =
      ∫ x in (ballOpen m R : Set (Euc m)),
        (∑ J : MultiIdx m k, c.coeffC hkl x I J * c.coord α J x) * φ x := by
    rw [← integral_finsetSum _ fun J _ ↦ hint_C J]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    simp only [Finset.sum_mul]
  rw [hsum_B, hsum_C]
  have hint_Bsum : IntegrableOn (fun x : Euc m ↦
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q)) * φ x)
      (ballOpen m R : Set (Euc m)) := by
    have heq : (fun x : Euc m ↦
        (∑ J : MultiIdx m k, ∑ q : Fin m,
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q)) * φ x) =
        fun x ↦ ∑ J : MultiIdx m k, ∑ q : Fin m,
          c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q) * φ x :=
      funext fun x ↦ by simp only [Finset.sum_mul]
    rw [heq]
    exact integrable_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun q _ ↦ hint_B J q
  have hint_Csum : IntegrableOn (fun x : Euc m ↦
      (∑ J : MultiIdx m k, c.coeffC hkl x I J * c.coord α J x) * φ x)
      (ballOpen m R : Set (Euc m)) := by
    have heq : (fun x : Euc m ↦
        (∑ J : MultiIdx m k, c.coeffC hkl x I J * c.coord α J x) * φ x) =
        fun x ↦ ∑ J : MultiIdx m k, c.coeffC hkl x I J * c.coord α J x * φ x :=
      funext fun x ↦ by simp only [Finset.sum_mul]
    rw [heq]
    exact integrable_finsetSum _ fun J _ ↦ hint_C J
  have hint_EB : IntegrableOn (fun x : Euc m ↦
      (∑ a : Fin m, ∑ b : Fin m,
        c.gInv x a b * fderiv ℝ (c.coord α I) x (stdBasis m b) *
          fderiv ℝ (φ : Euc m → ℝ) x (stdBasis m a)) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        c.coeffB hkl x I J q * fderiv ℝ (c.coord α J) x (stdBasis m q)) * φ x)
      (ballOpen m R : Set (Euc m)) := hint_E.add hint_Bsum
  rw [← integral_add hint_E hint_Bsum, ← integral_add hint_EB hint_Csum]
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  ring

/-- Local weak PDE identity for any `w : FormH1 o hkl` tested against a chart test form
`c.testForm I φ`. -/
private theorem dirichletForm_testForm_eq {o : Manifold.Orientation (𝓡 m) M (Fin m)}
    {k l : ℕ} (hkl : k + l = m) {p : M} (c : HodgeChart o p) {R : ℝ} (hR : 0 < R)
    (w : FormH1 o hkl) (I : MultiIdx m k) (φ : 𝓓(ballOpen m R, ℝ)) :
    dirichletForm o hkl w
        (ofSmoothH1 o hkl (c.testForm I (testFunToSmooth φ) φ.hasCompactSupport)) =
      PDE.energyFormH1 (aMat c) 0 0 (chartCoordH1 hkl c hR I w)
        (W1p.ofTestFunctionₗ volume (ballOpen m R) 2 φ) +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        ∫ x in (ballOpen m R : Set (Euc m)),
          (c.coeffB hkl x I J q * φ x) *
            ⟪W1p.gradient (chartCoordH1 hkl c hR J w) x, stdBasis m q⟫_ℝ) +
      (∑ J : MultiIdx m k,
        ∫ x in (ballOpen m R : Set (Euc m)),
          (c.coeffC hkl x I J * φ x) *
            W1p.value (chartCoordH1 hkl c hR J w) x) := by
  let vTest : FormH1 o hkl :=
    ofSmoothH1 o hkl (c.testForm I (testFunToSmooth φ) φ.hasCompactSupport)
  let φW : W1p volume (ballOpen m R) 2 := W1p.ofTestFunctionₗ volume (ballOpen m R) 2 φ
  have hcoeff := memLp_energyIntegrand_aMat c R
  let gB : MultiIdx m k → Fin m → Lp (Euc m) 2 (volume.restrict (ballOpen m R : Set (Euc m))) :=
    fun J q ↦ (memLp_coeffB_testFun hkl c R I J q φ).toLp _
  let gC : MultiIdx m k → Lp ℝ 2 (volume.restrict (ballOpen m R : Set (Euc m))) :=
    fun J ↦ (memLp_coeffC_testFun hkl c R I J φ).toLp _
  have hB_eq : ∀ (u : FormH1 o hkl) (J : MultiIdx m k) (q : Fin m),
      ∫ x in (ballOpen m R : Set (Euc m)),
        (c.coeffB hkl x I J q * φ x) *
          ⟪W1p.gradient (chartCoordH1 hkl c hR J u) x, stdBasis m q⟫_ℝ =
      ⟪gB J q, W1p.gradient (chartCoordH1 hkl c hR J u)⟫_ℝ := fun u J q ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coeffB_testFun hkl c R I J q φ).coeFn_toLp] with x hx
    rw [hx, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have hC_eq : ∀ (u : FormH1 o hkl) (J : MultiIdx m k),
      ∫ x in (ballOpen m R : Set (Euc m)),
        (c.coeffC hkl x I J * φ x) * W1p.value (chartCoordH1 hkl c hR J u) x =
      ⟪gC J, W1p.value (chartCoordH1 hkl c hR J u)⟫_ℝ := fun u J ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_coeffC_testFun hkl c R I J φ).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  suffices h : dirichletForm o hkl w vTest =
      PDE.energyFormH1L hcoeff (chartCoordH1 hkl c hR I w) φW +
      (∑ J : MultiIdx m k, ∑ q : Fin m,
        ⟪gB J q, W1p.gradient (chartCoordH1 hkl c hR J w)⟫_ℝ) +
      (∑ J : MultiIdx m k, ⟪gC J, W1p.value (chartCoordH1 hkl c hR J w)⟫_ℝ) by
    rw [PDE.energyFormH1L_apply] at h
    simpa only [hB_eq, hC_eq] using h
  refine induction_on_H1 w (isClosed_eq
    ((dirichletForm o hkl).flip vTest).continuous
    (((((PDE.energyFormH1L hcoeff).flip φW).comp (chartCoordH1 hkl c hR I)).continuous.add
      (continuous_finsetSum _ fun J _ ↦ continuous_finsetSum _ fun q _ ↦
        ((innerSL ℝ (gB J q)).comp
          (W1p.gradient.comp (chartCoordH1 hkl c hR J))).continuous)).add
      (continuous_finsetSum _ fun J _ ↦
        ((innerSL ℝ (gC J)).comp
          (W1p.value.comp (chartCoordH1 hkl c hR J))).continuous))) fun α ↦ ?_
  rw [PDE.energyFormH1L_apply]
  simp_rw [← hB_eq, ← hC_eq]
  exact dirichletForm_testForm_ofSmoothH1 hkl c hR α I φ

/-! ### Section 3: Elliptic Regularity Bootstrap in a Chart -/

/-- Concentric shrinking radii converging down to `1 / 2`. -/
private def shrinkRadius (n : ℕ) : ℝ :=
  1 / 2 + 1 / (2 : ℝ) ^ (n + 2)

private theorem shrinkRadius_pos (n : ℕ) : 0 < shrinkRadius n := by
  dsimp only [shrinkRadius]
  positivity

private theorem half_lt_shrinkRadius (n : ℕ) : (1 / 2 : ℝ) < shrinkRadius n := by
  dsimp only [shrinkRadius]
  have h : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 2) := by positivity
  linarith

private theorem shrinkRadius_succ_lt (n : ℕ) : shrinkRadius (n + 1) < shrinkRadius n := by
  dsimp only [shrinkRadius]
  have h1 : (2 : ℝ) ^ (n + 2) < (2 : ℝ) ^ (n + 3) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    rw [pow_succ (2 : ℝ) (n + 2)]
    linarith
  have h2 : 1 / (2 : ℝ) ^ (n + 3) < 1 / (2 : ℝ) ^ (n + 2) :=
    one_div_lt_one_div_of_lt (by positivity) h1
  linarith

/-- Simultaneous `W^{n+1, 2}` elliptic regularity bootstrap across all form components in a chart.
-/
private theorem exists_wkp_of_weak_laplacian {o : Manifold.Orientation (𝓡 m) M (Fin m)}
    {k l : ℕ} (hkl : k + l = m) {p : M} (c : HodgeChart o p)
    (w : FormH1 o hkl) (η : SmoothForm (𝓡 m) M ℝ k)
    (hw : ∀ v : FormH1 o hkl,
      dirichletForm o hkl w v = ⟪ofSmoothL2 o hkl η, toL2 o hkl v⟫_ℝ) :
    ∀ (n : ℕ) (I : MultiIdx m k),
      ∃ U : Wkp volume (ballOpen m (shrinkRadius n)) 2 (n + 1),
        Wkp.value (n + 1) U = W1p.value (chartCoordH1 hkl c (shrinkRadius_pos n) I w) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  intro n
  induction n with
  | zero =>
    intro I
    exact ⟨chartCoordH1 hkl c (shrinkRadius_pos 0) I w, Wkp.value_one _⟩
  | succ n ih =>
    let Ωn : Opens (Euc m) := ballOpen m (shrinkRadius n)
    let Ωnext : Opens (Euc m) := ballOpen m (shrinkRadius (n + 1))
    let u : MultiIdx m k → W1p volume Ωn 2 :=
      fun J ↦ chartCoordH1 hkl c (shrinkRadius_pos n) J w
    choose U hU using ih
    have hΩn_cpt : IsCompact (closure (Ωn : Set (Euc m))) :=
      (isCompact_closedBall (0 : Euc m) (shrinkRadius n)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    have hΩnext_cpt : IsCompact (closure (Ωnext : Set (Euc m))) :=
      (isCompact_closedBall (0 : Euc m) (shrinkRadius (n + 1))).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    have hΩnext_sub : closure (Ωnext : Set (Euc m)) ⊆ (Ωn : Set (Euc m)) :=
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (shrinkRadius_succ_lt n))
    have hD_ex : ∀ (J : MultiIdx m k) (q : Fin m),
        ∃ D : Wkp volume Ωn 2 n,
          (Wkp.value n D : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
            fun x ↦ ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ := fun J q ↦ by
      obtain ⟨D, hD⟩ := Wkp.exists_hasWeakLineDerivOn_value n (U J) (stdBasis m q)
      have hW1 := (W1p.hasWeakFDerivOn (u J)).hasWeakLineDerivOn (stdBasis m q)
      rw [← hU J] at hW1
      refine ⟨D, ?_⟩
      filter_upwards [hD.ae_eq hW1] with x hx
      simpa only [innerSL_apply_apply] using hx
    choose D hD using hD_ex
    intro I
    -- Assemble the forcing term `F ∈ W^{n,2}(Ωn)`.
    obtain ⟨H, hH⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := Ωn) (p := 2) n isOpen_univ
      ((c.contDiff_coord η I).of_le (by simp)).contDiffOn
      (isCompact_closedBall (0 : Euc m) (shrinkRadius n)) ball_subset_closedBall (subset_univ _)
    let Bterm : MultiIdx m k → Fin m → Wkp volume Ωn 2 n := fun J q ↦
      Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩn_cpt (subset_univ _) n
        (c.contDiff_coeffB hkl I J q).contDiffOn (D J q)
    let Cterm : MultiIdx m k → Wkp volume Ωn 2 n := fun J ↦
      Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩn_cpt (subset_univ _) n
        (c.contDiff_coeffC hkl I J).contDiffOn (Wkp.lowerOrder n (U J))
    let F : Wkp volume Ωn 2 n :=
      H - ((∑ J : MultiIdx m k, ∑ q : Fin m, Bterm J q) + ∑ J : MultiIdx m k, Cterm J)
    have hB_ae : ∀ J q,
        (Wkp.value n (Bterm J q) : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
          fun x ↦ c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ := fun J q ↦ by
      filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩn_cpt (subset_univ _) n
        (c.contDiff_coeffB hkl I J q).contDiffOn (D J q), hD J q] with x hx1 hx2
      rw [hx1, hx2]
    have hC_ae : ∀ J,
        (Wkp.value n (Cterm J) : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
          fun x ↦ c.coeffC hkl x I J * W1p.value (u J) x := fun J ↦ by
      filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩn_cpt (subset_univ _) n
        (c.contDiff_coeffC hkl I J).contDiffOn (Wkp.lowerOrder n (U J))] with x hx
      rw [hx, ← Wkp.value_succ, hU J]
    have hF_ae : (Wkp.value n F : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
        fun x ↦ c.coord η I x -
          ((∑ J : MultiIdx m k, ∑ q : Fin m,
              c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) +
           ∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) := by
      let SB : Wkp volume Ωn 2 n := ∑ J : MultiIdx m k, ∑ q : Fin m, Bterm J q
      let SC : Wkp volume Ωn 2 n := ∑ J : MultiIdx m k, Cterm J
      have hval_sub : Wkp.value n F = Wkp.value n H - (Wkp.value n SB + Wkp.value n SC) := by
        simp only [F, SB, SC, ← Wkp.valueL_apply, map_sub, map_add]
      have hSB_ae : (Wkp.value n SB : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
          fun x ↦ ∑ J : MultiIdx m k, ∑ q : Fin m,
            c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ := by
        have hallB : ∀ᵐ x ∂volume.restrict (Ωn : Set (Euc m)),
            ∀ J : MultiIdx m k, ∀ q : Fin m,
              Wkp.value n (Bterm J q) x =
                c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ :=
          ae_all_iff.mpr fun J ↦ ae_all_iff.mpr fun q ↦ hB_ae J q
        have hallJ : ∀ᵐ x ∂volume.restrict (Ωn : Set (Euc m)),
            ∀ J : MultiIdx m k,
              Wkp.value n (∑ q : Fin m, Bterm J q) x =
                ∑ q : Fin m, Wkp.value n (Bterm J q) x :=
          ae_all_iff.mpr fun J ↦ Wkp.value_finsetSum_ae n Finset.univ (fun q ↦ Bterm J q)
        filter_upwards [Wkp.value_finsetSum_ae n Finset.univ (fun J ↦ ∑ q : Fin m, Bterm J q),
          hallJ, hallB] with x hx1 hx2 hx3
        rw [hx1]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [hx2 J]
        exact Finset.sum_congr rfl fun q _ ↦ hx3 J q
      have hSC_ae : (Wkp.value n SC : Euc m → ℝ) =ᵐ[volume.restrict (Ωn : Set (Euc m))]
          fun x ↦ ∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x := by
        have hallC : ∀ᵐ x ∂volume.restrict (Ωn : Set (Euc m)),
            ∀ J : MultiIdx m k,
              Wkp.value n (Cterm J) x = c.coeffC hkl x I J * W1p.value (u J) x :=
          ae_all_iff.mpr fun J ↦ hC_ae J
        filter_upwards [Wkp.value_finsetSum_ae n Finset.univ Cterm, hallC] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun J _ ↦ hx2 J
      filter_upwards [Lp.coeFn_sub (Wkp.value n H) (Wkp.value n SB + Wkp.value n SC),
        Lp.coeFn_add (Wkp.value n SB) (Wkp.value n SC), hH, hSB_ae, hSC_ae]
        with x hsub hadd hxH hxSB hxSC
      rw [hval_sub, hsub, Pi.sub_apply, hadd, Pi.add_apply, hxH, hxSB, hxSC]
    -- Verify the weak PDE for `u I` with forcing `F` against every test function `φ : 𝓓(Ωn, ℝ)`.
    have htest : ∀ φ : 𝓓(Ωn, ℝ),
        PDE.energyFormH1 (aMat c) 0 0 (u I) (W1p.ofTestFunctionₗ volume Ωn 2 φ) =
          ∫ x in (Ωn : Set (Euc m)), Wkp.value n F x * φ x := by
      intro φ
      have hweak := hw (ofSmoothH1 o hkl (c.testForm I (testFunToSmooth φ) φ.hasCompactSupport))
      rw [dirichletForm_testForm_eq hkl c (shrinkRadius_pos n) w I φ, toL2_ofSmoothH1,
        inner_ofSmoothL2, c.integral_inner_testForm hm hkl η I (testFunToSmooth φ)
          φ.hasCompactSupport] at hweak
      have hη_res : ∫ x : Euc m, c.coord η I x * (testFunToSmooth φ : Euc m → ℝ) x =
          ∫ x in (Ωn : Set (Euc m)), c.coord η I x * φ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          change c.coord η I x * φ x = 0
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), mul_zero]).symm
      rw [hη_res] at hweak
      have hint_η : IntegrableOn (fun x : Euc m ↦ c.coord η I x * φ x) (Ωn : Set (Euc m)) :=
        (((c.contDiff_coord η I).continuous.mul φ.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc m) (shrinkRadius n))).mono_set ball_subset_closedBall
      have hint_B : ∀ J q, IntegrableOn (fun x : Euc m ↦
          (c.coeffB hkl x I J q * φ x) * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ)
          (Ωn : Set (Euc m)) := fun J q ↦ by
        have h1 : Integrable (fun x : Euc m ↦
            ⟪((memLp_coeffB_testFun hkl c (shrinkRadius n) I J q φ).toLp _) x,
              W1p.gradient (u J) x⟫_ℝ) (volume.restrict (Ωn : Set (Euc m))) :=
          L2.integrable_inner _ _
        refine h1.congr ?_
        filter_upwards [(memLp_coeffB_testFun hkl c (shrinkRadius n) I J q φ).coeFn_toLp]
          with x hx
        rw [hx, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      have hint_C : ∀ J, IntegrableOn (fun x : Euc m ↦
          (c.coeffC hkl x I J * φ x) * W1p.value (u J) x) (Ωn : Set (Euc m)) := fun J ↦ by
        have h1 : Integrable (fun x : Euc m ↦
            ⟪((memLp_coeffC_testFun hkl c (shrinkRadius n) I J φ).toLp _) x,
              W1p.value (u J) x⟫_ℝ) (volume.restrict (Ωn : Set (Euc m))) :=
          L2.integrable_inner _ _
        refine h1.congr ?_
        filter_upwards [(memLp_coeffC_testFun hkl c (shrinkRadius n) I J φ).coeFn_toLp]
          with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      have hB_int : ∑ J : MultiIdx m k, ∑ q : Fin m,
          ∫ x in (Ωn : Set (Euc m)),
            (c.coeffB hkl x I J q * φ x) * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ =
          ∫ x in (Ωn : Set (Euc m)),
            (∑ J : MultiIdx m k, ∑ q : Fin m,
              c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) * φ x := by
        have h1 : ∀ J, ∑ q : Fin m,
            ∫ x in (Ωn : Set (Euc m)),
              (c.coeffB hkl x I J q * φ x) * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ =
            ∫ x in (Ωn : Set (Euc m)),
              ∑ q : Fin m,
                (c.coeffB hkl x I J q * φ x) * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ :=
          fun J ↦ (integral_finsetSum _ fun q _ ↦ hint_B J q).symm
        simp_rw [h1]
        rw [← integral_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun q _ ↦ hint_B J q]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hC_int : ∑ J : MultiIdx m k,
          ∫ x in (Ωn : Set (Euc m)), (c.coeffC hkl x I J * φ x) * W1p.value (u J) x =
          ∫ x in (Ωn : Set (Euc m)),
            (∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) * φ x := by
        rw [← integral_finsetSum _ fun J _ ↦ hint_C J]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ ↦ by ring
      have hint_Bsum : IntegrableOn (fun x : Euc m ↦
          (∑ J : MultiIdx m k, ∑ q : Fin m,
            c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) * φ x)
          (Ωn : Set (Euc m)) := by
        have heq : (fun x : Euc m ↦
            (∑ J : MultiIdx m k, ∑ q : Fin m,
              c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) * φ x) =
            fun x ↦ ∑ J : MultiIdx m k, ∑ q : Fin m,
              (c.coeffB hkl x I J q * φ x) * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ :=
          funext fun x ↦ by
            simp only [Finset.sum_mul]
            exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        rw [heq]
        exact integrable_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun q _ ↦ hint_B J q
      have hint_Csum : IntegrableOn (fun x : Euc m ↦
          (∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) * φ x)
          (Ωn : Set (Euc m)) := by
        have heq : (fun x : Euc m ↦
            (∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) * φ x) =
            fun x ↦ ∑ J : MultiIdx m k, (c.coeffC hkl x I J * φ x) * W1p.value (u J) x :=
          funext fun x ↦ by
            simp only [Finset.sum_mul]
            exact Finset.sum_congr rfl fun J _ ↦ by ring
        rw [heq]
        exact integrable_finsetSum _ fun J _ ↦ hint_C J
      have hF_int : ∫ x in (Ωn : Set (Euc m)), Wkp.value n F x * φ x =
          (∫ x in (Ωn : Set (Euc m)), c.coord η I x * φ x) -
            ((∫ x in (Ωn : Set (Euc m)),
                (∑ J : MultiIdx m k, ∑ q : Fin m,
                  c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) * φ x) +
             ∫ x in (Ωn : Set (Euc m)),
                (∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) * φ x) := by
        have hint_BC : IntegrableOn (fun x : Euc m ↦
            (∑ J : MultiIdx m k, ∑ q : Fin m,
              c.coeffB hkl x I J q * ⟪W1p.gradient (u J) x, stdBasis m q⟫_ℝ) * φ x +
            (∑ J : MultiIdx m k, c.coeffC hkl x I J * W1p.value (u J) x) * φ x)
            (Ωn : Set (Euc m)) := hint_Bsum.add hint_Csum
        rw [← integral_add hint_Bsum hint_Csum, ← integral_sub hint_η hint_BC]
        refine integral_congr_ae ?_
        filter_upwards [hF_ae] with x hx
        rw [hx]
        ring
      rw [hF_int, ← hB_int, ← hC_int]
      linarith
    -- Upgrade from `𝓓(Ωn, ℝ)` to `W1p0 volume Ωn 2` and apply interior `H^{n+2}` regularity.
    have hu0 : ∀ v : W1p0 volume Ωn 2,
        PDE.energyFormH1 (aMat c) 0 0 (u I) (v : W1p volume Ωn 2) =
          ∫ x in (Ωn : Set (Euc m)), Wkp.value n F x * W1p.value (v : W1p volume Ωn 2) x :=
      (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
        (memLp_energyIntegrand_aMat c (shrinkRadius n)) (Wkp.value n F) (u I)).mpr htest
    obtain ⟨lam, Lam, ha⟩ := uniformlyEllipticOn_aMat c (shrinkRadius n)
    obtain ⟨Unext, hUnext⟩ := ha.exists_value_eq_value_restrictL_of_contDiffOn n
      (fun r s ↦ ((contDiff_aMat c r s).of_le (by simp)).contDiffOn)
      contDiffOn_const contDiffOn_const hu0 hΩnext_cpt hΩnext_sub
    refine ⟨Unext, ?_⟩
    rw [hUnext, restrictL_chartCoordH1 hkl c (shrinkRadius_pos (n + 1)) (shrinkRadius_pos n)
      (shrinkRadius_succ_lt n).le I w]

/-- Every chart coordinate of a weak solution of `Δ w = η` agrees a.e. on `ball 0 (1 / 2)` with a
smooth function `g`. -/
private theorem exists_smooth_coord_of_weak_laplacian {o : Manifold.Orientation (𝓡 m) M (Fin m)}
    {k l : ℕ} (hkl : k + l = m) {p : M} (c : HodgeChart o p)
    (w : FormH1 o hkl) (η : SmoothForm (𝓡 m) M ℝ k)
    (hw : ∀ v : FormH1 o hkl,
      dirichletForm o hkl w v = ⟪ofSmoothL2 o hkl η, toL2 o hkl v⟫_ℝ)
    (I : MultiIdx m k) :
    ∃ g : Euc m → ℝ, ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc m) (1 / 2)) ∧
      (chartCoordL2 hkl c (by norm_num : (0 : ℝ) < 1 / 2) I (toL2 o hkl w) : Euc m → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : Euc m) (1 / 2))] g := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hboot := exists_wkp_of_weak_laplacian hkl c w η hw
  have hall : ∀ n : ℕ, ∃ U : Wkp (volume : Measure (Euc m)) (ballOpen m (1 / 2)) 2 n,
      (Wkp.value n U : Euc m → ℝ) =ᵐ[volume.restrict (ballOpen m (1 / 2) : Set (Euc m))]
        (chartCoordL2 hkl c hhalf I (toL2 o hkl w) : Euc m → ℝ) := by
    intro n
    obtain ⟨Un, hUn⟩ := hboot n I
    have hsub : ballOpen m (1 / 2) ≤ ballOpen m (shrinkRadius n) :=
      Metric.ball_subset_ball (half_lt_shrinkRadius n).le
    refine ⟨Wkp.lowerOrder n (Wkp.restrictL hsub (n + 1) Un), ?_⟩
    rw [← Wkp.value_succ]
    have hres_wkp := Wkp.value_restrictL_ae hsub (n + 1) Un
    have hres_w1p := W1p.value_restrictL_ae hsub
      (chartCoordH1 hkl c (shrinkRadius_pos n) I w)
    rw [restrictL_chartCoordH1 hkl c hhalf (shrinkRadius_pos n) (half_lt_shrinkRadius n).le I w,
      value_chartCoordH1] at hres_w1p
    filter_upwards [hres_wkp, hres_w1p] with x hx1 hx2
    rw [hx1, hUn, ← hx2]
  exact exists_contDiffOn_ae_eq_of_forall_wkp hall

/-! ### Section 4: Partition-of-Unity Gluing to a Global Smooth Solution -/

omit [BoundarylessManifold (𝓡 m) M] in
/-- Pairing any `L²` form `z` against a smooth form `γ` supported in `c.e '' ball 0 (1 / 4)` in
chart coordinates on `ball 0 (1 / 2)`. -/
private theorem inner_ofSmoothL2_eq_integral_chartCoordL2
    {o : Manifold.Orientation (𝓡 m) M (Fin m)} {k l : ℕ} (hkl : k + l = m)
    {p : M} (c : HodgeChart o p) (z : FormL2 o hkl) (γ : SmoothForm (𝓡 m) M ℝ k)
    (hγ : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) γ.val ⊆
      c.e '' Metric.ball (0 : Euc m) (1 / 4)) :
    ⟪z, ofSmoothL2 o hkl γ⟫_ℝ =
      ∫ x in Metric.ball (0 : Euc m) (1 / 2),
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          c.formWeight k x I J *
            (chartCoordL2 hkl c (by norm_num : (0 : ℝ) < 1 / 2) I z x) *
            c.coord γ J x := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hmemW : ∀ I : MultiIdx m k,
      MemLp (fun x : Euc m ↦ ∑ J : MultiIdx m k, c.formWeight k x I J * c.coord γ J x) 2
        (volume.restrict (Metric.ball (0 : Euc m) (1 / 2))) := fun I ↦ by
    have hcont : Continuous fun x : Euc m ↦
        ∑ J : MultiIdx m k, c.formWeight k x I J * c.coord γ J x :=
      continuous_finsetSum _ fun J _ ↦
        (c.contDiff_formWeight k I J).continuous.mul (c.contDiff_coord γ J).continuous
    exact hcont.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall (0 : Euc m) (1 / 2)) measurableSet_ball ball_subset_closedBall 2
  let fW : MultiIdx m k → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Euc m) (1 / 2))) :=
    fun I ↦ (hmemW I).toLp _
  have hsum_eq : ∀ u : FormL2 o hkl,
      ∫ x in Metric.ball (0 : Euc m) (1 / 2),
        ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          c.formWeight k x I J * (chartCoordL2 hkl c hhalf I u x) * c.coord γ J x =
      ∑ I : MultiIdx m k, ⟪chartCoordL2 hkl c hhalf I u, fW I⟫_ℝ := fun u ↦ by
    have hI : ∀ I : MultiIdx m k,
        ⟪chartCoordL2 hkl c hhalf I u, fW I⟫_ℝ =
          ∫ x in Metric.ball (0 : Euc m) (1 / 2),
            ∑ J : MultiIdx m k,
              c.formWeight k x I J * (chartCoordL2 hkl c hhalf I u x) * c.coord γ J x := fun I ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmemW I).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ ↦ by ring
    simp_rw [hI]
    have hintI : ∀ I ∈ (Finset.univ : Finset (MultiIdx m k)),
        Integrable (fun x : Euc m ↦ ∑ J : MultiIdx m k,
          c.formWeight k x I J * (chartCoordL2 hkl c hhalf I u x) * c.coord γ J x)
          (volume.restrict (Metric.ball (0 : Euc m) (1 / 2))) := fun I _ ↦ by
      have hint1 : Integrable (fun x : Euc m ↦
          ⟪(chartCoordL2 hkl c hhalf I u) x, (fW I) x⟫_ℝ)
          (volume.restrict (Metric.ball (0 : Euc m) (1 / 2))) :=
        L2.integrable_inner _ _
      refine hint1.congr ?_
      filter_upwards [(hmemW I).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ ↦ by ring
    exact integral_finsetSum Finset.univ hintI
  rw [hsum_eq z]
  refine induction_on_L2 z (isClosed_eq
    (continuous_inner.comp (continuous_id.prodMk continuous_const))
    (continuous_finsetSum _ fun I _ ↦
      continuous_inner.comp ((chartCoordL2 hkl c hhalf I).continuous.prodMk continuous_const)))
    fun δ ↦ ?_
  rw [← hsum_eq (ofSmoothL2 o hkl δ), inner_ofSmoothL2]
  have hcomp_γ : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) γ.val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hrange_γ : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) γ.val ⊆ Set.range c.e :=
    hγ.trans (image_subset_range _ _)
  rw [c.integral_inner_eq_integral_formWeight hm hkl δ γ (.inr ⟨hcomp_γ, hrange_γ⟩)]
  have hres :
      ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
        c.formWeight k x I J * c.coord δ I x * c.coord γ J x =
      ∫ x in Metric.ball (0 : Euc m) (1 / 2), ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
        c.formWeight k x I J * c.coord δ I x * c.coord γ J x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hγ0 : ∀ J : MultiIdx m k, c.coord γ J x = 0 := fun J ↦ by
      have hnot : c.e x ∉ _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) γ.val := by
        intro hmem
        obtain ⟨y, hy, hyx⟩ := hγ hmem
        have hxy : y = x := c.openEmbedding.injective hyx
        exact hx (Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (hxy ▸ hy))
      have hval0 : γ.val (c.e x) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hpull0 : (c.pullForm k γ).val x = 0 := by
        ext v
        rw [c.coe_pullForm, mpullback_apply, hval0]
        rfl
      rw [c.coord_eq, hpull0, tangentFormCoord_zero]
    simp [hγ0]
  rw [hres]
  refine integral_congr_ae ?_
  have hall : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc m) (1 / 2)),
      ∀ I : MultiIdx m k,
        (chartCoordL2 hkl c hhalf I (ofSmoothL2 o hkl δ) : Euc m → ℝ) x = c.coord δ I x :=
    ae_all_iff.mpr fun I ↦ chartCoordL2_ofSmoothL2_ae hkl c hhalf I δ
  filter_upwards [hall] with x hx
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hx I]

/-- **Global elliptic regularity for the Hodge Laplacian**: every weak `H¹` solution of
`Δ w = η` with smooth right-hand side `η` is represented by a smooth `k`-form `α` satisfying
`SmoothForm.hodgeLaplacian o hkl α = η`. -/
theorem exists_smooth_of_weak_laplacian (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + l = m) (w : FormH1 o hkl) (η : SmoothForm (𝓡 m) M ℝ k)
    (hw : ∀ v : FormH1 o hkl,
      dirichletForm o hkl w v = ⟪ofSmoothL2 o hkl η, toL2 o hkl v⟫_ℝ) :
    ∃ α : SmoothForm (𝓡 m) M ℝ k,
      w = ofSmoothH1 o hkl α ∧ SmoothForm.hodgeLaplacian o hkl α = η := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  -- Cover compact `M` by finitely many `HodgeChart`s with `1 / 4`-balls.
  have hchart_all : ∀ p : M, Nonempty (HodgeChart o p) := fun p ↦
    let ⟨c⟩ := exists_hodgeChart hm o p
    ⟨c⟩
  let cAll : (p : M) → HodgeChart o p := fun p ↦ (hchart_all p).some
  let UAll : M → Set M := fun p ↦ (cAll p).e '' Metric.ball (0 : Euc m) (1 / 4)
  have hUAll_open : ∀ p : M, IsOpen (UAll p) := fun p ↦
    (cAll p).openEmbedding.isOpenMap _ isOpen_ball
  have hUAll_cover : (Set.univ : Set M) ⊆ ⋃ p : M, UAll p := fun x _ ↦
    mem_iUnion.mpr ⟨x, ⟨0, Metric.mem_ball_self (by norm_num), (cAll x).e_zero⟩⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover UAll hUAll_open hUAll_cover
  let N : ℕ := Fintype.card t
  let eFin : Fin N ≃ t := (Fintype.equivFin t).symm
  let c : Fin N → (p : M) × HodgeChart o p := fun i ↦ ⟨(eFin i).val, cAll (eFin i).val⟩
  let U : Fin N → Set M := fun i ↦ (c i).2.e '' Metric.ball (0 : Euc m) (1 / 4)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (c i).2.openEmbedding.isOpenMap _ isOpen_ball
  have hU_cover : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U i := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨eFin.symm ⟨p, hp⟩, ?_⟩
    change x ∈ UAll (eFin (eFin.symm ⟨p, hp⟩)).val
    rw [Equiv.apply_symm_apply]
    exact hxp
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 m)
    isClosed_univ U hU_open hU_cover
  -- Local smooth representatives `g i I` on `ball 0 (1 / 2)` for every chart and multi-index.
  have hg_all : ∀ (i : Fin N) (I : MultiIdx m k),
      ∃ g : Euc m → ℝ, ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc m) (1 / 2)) ∧
        (chartCoordL2 hkl (c i).2 hhalf I (toL2 o hkl w) : Euc m → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : Euc m) (1 / 2))] g :=
    fun i I ↦ exists_smooth_coord_of_weak_laplacian hkl (c i).2 w η hw I
  choose g hg_smooth hg_ae using hg_all
  -- Multiply by `ρ i ∘ (c i).2.e` and extend by `0` outside `ball 0 (1 / 2)`.
  let hFun : Fin N → MultiIdx m k → Euc m → ℝ := fun i I x ↦
    if x ∈ Metric.ball (0 : Euc m) (1 / 2) then ρ i ((c i).2.e x) * g i I x else 0
  have hρ_zero : ∀ (i : Fin N) (x : Euc m),
      x ∉ Metric.ball (0 : Euc m) (1 / 4) → ρ i ((c i).2.e x) = 0 := by
    intro i x hx
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hρ_sub i hmem
    exact hx (((c i).2.openEmbedding.injective hyx) ▸ hy)
  have hh_smooth : ∀ i I, ContDiff ℝ ∞ (hFun i I) := by
    intro i I
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Euc m) (1 / 2)
    · have hρe : ContDiffAt ℝ ∞ (fun y : Euc m ↦ ρ i ((c i).2.e y)) x :=
        contMDiffAt_iff_contDiffAt.mp
          (((ρ i).contMDiff.comp (c i).2.localDiffeo.contMDiff) x)
      have hge : ContDiffAt ℝ ∞ (g i I) x := (hg_smooth i I).contDiffAt (isOpen_ball.mem_nhds hx)
      refine (hρe.mul hge).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [hFun, hy, ↓reduceIte]
    · have hx_out : x ∉ Metric.closedBall (0 : Euc m) (1 / 4) := fun hmem ↦
        hx (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2) hmem)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closedBall (x := (0 : Euc m)) (ε := 1 / 4)).isOpen_compl.mem_nhds
        hx_out] with y hy
      simp only [hFun]
      split_ifs with hyb
      · rw [hρ_zero i y (fun h ↦ hy (ball_subset_closedBall h)), zero_mul]
      · rfl
  let hSmooth : Fin N → MultiIdx m k → C^∞⟮𝓡 m, Euc m; ℝ⟯ :=
    fun i I ↦ ⟨hFun i I, (hh_smooth i I).contMDiff⟩
  let βLoc : Fin N → SmoothForm (𝓡 m) (Euc m) ℝ k := fun i ↦
    ∑ I : MultiIdx m k, SmoothForm.funSMulₗ (hSmooth i I) (stdBasisSmoothForm m k I)
  have hβLoc_tsupp : ∀ i : Fin N,
      _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (βLoc i).val ⊆
        Metric.closedBall (0 : Euc m) (1 / 4) := fun i ↦ by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    by_contra hx_not
    apply hx
    have h0 : ∀ I : MultiIdx m k, hFun i I x = 0 := fun I ↦ by
      simp only [hFun]
      split_ifs with hxb
      · rw [hρ_zero i x (fun h ↦ hx_not (ball_subset_closedBall h)), zero_mul]
      · rfl
    change (∑ I : MultiIdx m k, SmoothForm.funSMulₗ (hSmooth i I) (stdBasisSmoothForm m k I)).val x
      = 0
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    rw [congrFun (SmoothForm.coe_funSMulₗ (hSmooth i I) (stdBasisSmoothForm m k I)) x]
    change hFun i I x • (stdBasisSmoothForm m k I).val x = 0
    rw [h0 I, zero_smul]
  have hβLoc_comp : ∀ i : Fin N,
      IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (βLoc i).val) := fun i ↦
    (isCompact_closedBall (0 : Euc m) (1 / 4)).of_isClosed_subset
      (isClosed_tsupport _) (hβLoc_tsupp i)
  let αPart : Fin N → SmoothForm (𝓡 m) M ℝ k := fun i ↦
    (c i).2.pushForm (βLoc i) (hβLoc_comp i)
  let α : SmoothForm (𝓡 m) M ℝ k := ∑ i : Fin N, αPart i
  -- Show `ofSmoothL2 o hkl α = toL2 o hkl w` by testing against every smooth form `β`.
  have hL2_eq : ofSmoothL2 o hkl α = toL2 o hkl w := by
    refine ext_inner_right ℝ fun z ↦ ?_
    refine induction_on_L2 z (isClosed_eq
      ((innerSL ℝ (ofSmoothL2 o hkl α)).continuous)
      ((innerSL ℝ (toL2 o hkl w)).continuous)) fun β ↦ ?_
    have hβ_sum : β = ∑ i : Fin N, SmoothForm.funSMulₗ (ρ i) β := by
      apply Subtype.ext
      funext y
      rw [Submodule.coe_sum, Finset.sum_apply]
      have h1 : ∑ i : Fin N, ρ i y = 1 := by
        have h := ρ.sum_eq_one (mem_univ y)
        rwa [finsum_eq_sum_of_fintype] at h
      calc β.val y = (1 : ℝ) • β.val y := (one_smul ℝ _).symm
        _ = (∑ i : Fin N, ρ i y) • β.val y := by rw [h1]
        _ = ∑ i : Fin N, ρ i y • β.val y := Finset.sum_smul
        _ = ∑ i : Fin N, (SmoothForm.funSMulₗ (ρ i) β).val y :=
          Finset.sum_congr rfl fun i _ ↦ (congrFun (SmoothForm.coe_funSMulₗ (ρ i) β) y).symm
    have hLHS : ⟪ofSmoothL2 o hkl α, ofSmoothL2 o hkl β⟫_ℝ =
        ∑ i : Fin N, ⟪ofSmoothL2 o hkl (αPart i), ofSmoothL2 o hkl β⟫_ℝ := by
      simp only [α, map_sum, sum_inner]
    have hRHS : ⟪toL2 o hkl w, ofSmoothL2 o hkl β⟫_ℝ =
        ∑ i : Fin N, ⟪toL2 o hkl w, ofSmoothL2 o hkl (SmoothForm.funSMulₗ (ρ i) β)⟫_ℝ := by
      conv_lhs => rw [hβ_sum]
      simp only [map_sum, inner_sum]
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    -- Compute the `i`-th term on both sides in chart `(c i).2`.
    have hcomp_αi : IsCompact (_root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (αPart i).val) :=
      (c i).2.isCompact_tsupport_pushForm (βLoc i) (hβLoc_comp i)
    have hrange_αi : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ) (αPart i).val ⊆
        Set.range (c i).2.e :=
      ((c i).2.tsupport_pushForm_subset (βLoc i) (hβLoc_comp i)).trans (image_subset_range _ _)
    have hcoord_αi : ∀ (I : MultiIdx m k) (x : Euc m),
        (c i).2.coord (αPart i) I x = hFun i I x := fun I x ↦ by
      rw [(c i).2.coord_eq, (c i).2.pullForm_pushForm (βLoc i) (hβLoc_comp i)]
      change tangentFormCoord ((∑ J : MultiIdx m k,
        SmoothForm.funSMulₗ (hSmooth i J) (stdBasisSmoothForm m k J)).val x) I = hFun i I x
      rw [Submodule.coe_sum, Finset.sum_apply, tangentFormCoord_sum]
      have hterm : ∀ J : MultiIdx m k,
          tangentFormCoord ((SmoothForm.funSMulₗ (hSmooth i J)
              (stdBasisSmoothForm m k J)).val x) I =
            if J = I then hFun i I x else 0 := fun J ↦ by
        rw [congrFun (SmoothForm.coe_funSMulₗ (hSmooth i J) (stdBasisSmoothForm m k J)) x]
        change tangentFormCoord (hFun i J x • (stdBasisSmoothForm m k J).val x) I = _
        rw [tangentFormCoord_smul, tangentFormCoord_stdBasisSmoothForm]
        split_ifs with hJI
        · subst hJI; simp
        · simp
      simp_rw [hterm]
      simp
    have hsupp_ρβ : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
        (SmoothForm.funSMulₗ (ρ i) β).val ⊆ U i := by
      have h1 : _root_.tsupport (α := Euc m [⋀^Fin k]→L[ℝ] ℝ)
          (SmoothForm.funSMulₗ (ρ i) β).val ⊆ tsupport (ρ i : M → ℝ) :=
        closure_minimal (fun y hy ↦ subset_closure fun h0 ↦ hy (by
          rw [congrFun (SmoothForm.coe_funSMulₗ (ρ i) β) y]
          change (ρ i y) • β.val y = 0
          rw [h0, zero_smul])) (isClosed_tsupport _)
      exact h1.trans (hρ_sub i)
    rw [inner_ofSmoothL2, (c i).2.integral_inner_eq_integral_formWeight hm hkl (αPart i) β
      (.inl ⟨hcomp_αi, hrange_αi⟩),
      inner_ofSmoothL2_eq_integral_chartCoordL2 hkl (c i).2 (toL2 o hkl w)
        (SmoothForm.funSMulₗ (ρ i) β) hsupp_ρβ]
    have hres_lhs :
        ∫ x : Euc m, ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          (c i).2.formWeight k x I J * (c i).2.coord (αPart i) I x * (c i).2.coord β J x =
        ∫ x in Metric.ball (0 : Euc m) (1 / 2), ∑ I : MultiIdx m k, ∑ J : MultiIdx m k,
          (c i).2.formWeight k x I J * (c i).2.coord (αPart i) I x * (c i).2.coord β J x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have h0 : ∀ I : MultiIdx m k, (c i).2.coord (αPart i) I x = 0 := fun I ↦ by
        rw [hcoord_αi I x]
        simp only [hFun, hx, ↓reduceIte]
      simp [h0]
    rw [hres_lhs]
    refine integral_congr_ae ?_
    have hall_g : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc m) (1 / 2)),
        ∀ I : MultiIdx m k,
          (chartCoordL2 hkl (c i).2 hhalf I (toL2 o hkl w) : Euc m → ℝ) x = g i I x :=
      ae_all_iff.mpr fun I ↦ hg_ae i I
    filter_upwards [ae_restrict_mem measurableSet_ball, hall_g] with x hx hx_g
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    rw [hcoord_αi I x, hx_g I, (c i).2.coord_funSMul]
    simp only [hFun, hx, ↓reduceIte]
    ring
  -- Conclude `w = ofSmoothH1 o hkl α` and `SmoothForm.hodgeLaplacian o hkl α = η`.
  have hw_eq : w = ofSmoothH1 o hkl α :=
    toL2_injective o hkl (by rw [toL2_ofSmoothH1, hL2_eq])
  refine ⟨α, hw_eq, ?_⟩
  apply ofSmoothL2_injective o hkl
  refine ext_inner_right ℝ fun z ↦ ?_
  refine induction_on_L2 z (isClosed_eq
    ((innerSL ℝ (ofSmoothL2 o hkl (SmoothForm.hodgeLaplacian o hkl α))).continuous)
    ((innerSL ℝ (ofSmoothL2 o hkl η)).continuous)) fun φ ↦ ?_
  rw [inner_ofSmoothL2, ← dirichletForm_ofSmoothH1, ← hw_eq, hw, toL2_ofSmoothH1]

end Regularity

end HodgeSobolev

end TauCeti

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerEllipticPde
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# Kähler Smooth Poisson Solver and Global `∂∂̄`-Lemma

Connects top-form integration against the Kähler volume form `σⁿ` with the Riemannian volume
measure `riemannianVolume` via `TauCeti.integralTopForm_smul_riemannianVolumeForm`, deduces a
global smooth solver for `Δ_{g_σ} u = f` when `∫ f σⁿ = 0`, and proves the global `i∂∂̄`-lemma
under standard Lean axioms for smooth `d`-exact `J`-invariant two-forms on compact connected
Kähler manifolds.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.exists_smooth_kahlerLaplacian_eq`:
  global smooth Poisson solver for `Δ_{g_σ} u = f` when `∫ f σⁿ = 0`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_eq_realIDelDelBar_of_exact`: proved in Lean with standard
  axioms, global `∂∂̄`-lemma: every smooth `d`-exact `J`-invariant two-form on a compact
  connected Kähler manifold equals `i∂∂̄ F` for some smooth `F : M → ℝ`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
  TauCeti.Manifold TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  RealInnerProductSpace TauCeti.ComplexManifold Topology

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Kähler volume form bridge and smooth Poisson solver for `Δ_{g_σ} u = f` -/

section KahlerVolumeForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Given an `I`-invariant real two-form `η` that tames `I` on `E` with `finrank ℂ E = n`, there
exists a `ℂ`-basis `b` of `E` in which `η` equals the standard Kähler form `stdFormOfBasis b 1`. -/
private lemma exists_unitary_basis_of_tames {n : ℕ} (hn : Module.finrank ℂ E = n)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hη_inv : ∀ u v : E, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (hη_tame : ∀ v : E, v ≠ 0 → 0 < η ![v, Complex.I • v]) :
    ∃ b : Basis (Fin n) ℂ E, η = stdFormOfBasis b (fun _ ↦ 1) := by
  let b₀ : Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
  have hpos : (hermMatrixOfForm b₀ η).PosDef := hermMatrixOfForm_posDef b₀ hη_inv hη_tame
  obtain ⟨P, _, hP_unit, hP1, -⟩ := exists_simultaneous_diag hpos hpos.isHermitian
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  let A_lin : E →ₗ[ℂ] E := Matrix.toLin b₀ b₀ P
  let B_lin : E →ₗ[ℂ] E := Matrix.toLin b₀ b₀ P⁻¹
  have hAB : ∀ v : E, A_lin (B_lin v) = v := fun v ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b₀ b₀ b₀, Matrix.mul_nonsing_inv P hP_det,
      Matrix.toLin_one, LinearMap.id_apply]
  have hBA : ∀ v : E, B_lin (A_lin v) = v := fun v ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul b₀ b₀ b₀, Matrix.nonsing_inv_mul P hP_det,
      Matrix.toLin_one, LinearMap.id_apply]
  let eA : E ≃ₗ[ℂ] E := LinearEquiv.ofLinearMap A_lin B_lin
    (LinearMap.ext hAB) (LinearMap.ext hBA)
  let A : E →L[ℂ] E := A_lin.toContinuousLinearMap
  let b : Basis (Fin n) ℂ E := b₀.map eA
  refine ⟨b, eq_of_hermMatrixOfForm_eq b hη_inv (stdFormOfBasis_invariant b _) ?_⟩
  have hb_eq : ∀ i : Fin n, b i = A (b₀ i) := fun i ↦ by
    simp [b, eA, A]
  have hH_eq : hermMatrixOfForm b η =
      hermMatrixOfForm b₀ (η.compContinuousLinearMap (A.restrictScalars ℝ)) := by
    ext i j
    simp only [hermMatrixOfForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def, ContinuousLinearMap.coe_restrictScalars']
    have h1 : (fun r : Fin 2 ↦ A (![b₀ i, Complex.I • b₀ j] r)) = ![b i, Complex.I • b j] := by
      ext r; fin_cases r <;> simp [hb_eq]
    have h2 : (fun r : Fin 2 ↦ A (![b₀ i, b₀ j] r)) = ![b i, b j] := by
      ext r; fin_cases r <;> simp [hb_eq]
    rw [h1, h2]
  rw [hH_eq, hermMatrixOfForm_compCLM b₀ hη_inv A,
    show LinearMap.toMatrix b₀ b₀ A.toLinearMap = P by simp [A, A_lin], hP1,
    hermMatrixOfForm_stdFormOfBasis]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Pointwise taming inequality for a Kähler form evaluated on `E`. -/
private lemma kahler_tames_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x : M) {v : E} (hv : v ≠ 0) : 0 < (σ.val x) ![v, Complex.I • v] := by
  let v' : TangentSpace 𝓘(ℝ, E) x := v
  have h := SmoothTwoForm.tames_iff.mp hσ.tames x v' hv
  have hL : σ.eval₂ x v' (SmoothAlmostComplexStructure.ofComplexManifold E M x v') =
      (σ.val x) ![v, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply σ x]
    congr 1; ext i; fin_cases i
    · rfl
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL ▸ h

/-- Pointwise Kähler volume-form identity: `(σ^n)_x = n! • dV_{g_σ}(x)` at every `x : M`. -/
private lemma wedgePow_eq_factorial_smul_riemannianVolumeForm
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x : M) :
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let g := hσ.toContMDiffRiemannianMetric
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨g.toRiemannianMetric⟩
    let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    (σ.wedgePow n).val x = (n.factorial : ℝ) • riemannianVolumeForm o x := by
  dsimp only
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ.val x
  obtain ⟨b, hσ_eq⟩ := exists_unitary_basis_of_tames hn (η := σx)
    (eval_I_smul_eq_of_invariant hσ.invariant x) (fun v hv ↦ kahler_tames_apply hσ x hv)
  -- Build the reindexed real basis `br` of `TangentSpace 𝓘(ℝ, E) x = E`.
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let brE : Basis (Fin (2 * n)) ℝ E := b.complexToReal.reindex eIdx
  let br : Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) := brE
  have hbr_apply (k : Fin (2 * n)) : (br k : E) = b.complexToReal (eIdx.symm k) :=
    Basis.reindex_apply b.complexToReal eIdx k
  -- `br` is orthonormal for `g_σ`.
  have hbr_orth : Orthonormal ℝ br := by
    have hinner_eq (u v : E) :
        @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ u v = σx ![u, Complex.I • v] := by
      let u' : TangentSpace 𝓘(ℝ, E) x := u
      let v' : TangentSpace 𝓘(ℝ, E) x := v
      change g.inner x u' v' = _
      rw [hσ.toContMDiffRiemannianMetric_inner x u' v', SmoothBundleForm.eval₂_apply]
      change σx ![u, SmoothAlmostComplexStructure.ofComplexManifold E M x v] = _
      rw [SmoothAlmostComplexStructure.ofComplexManifold_apply]
    have hH1 : hermMatrixOfForm b (stdFormOfBasis b (fun _ ↦ 1)) = 1 := by
      rw [hermMatrixOfForm_stdFormOfBasis]
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
    have hre (i j : Fin n) :
        stdFormOfBasis b (fun _ ↦ 1) ![b i, Complex.I • b j] = if i = j then 1 else 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hH1 i) j)
      by_cases hij : i = j <;> simpa [hermMatrixOfForm_apply, Matrix.one_apply, hij] using h
    have him (i j : Fin n) :
        stdFormOfBasis b (fun _ ↦ 1) ![b i, b j] = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hH1 i) j)
      by_cases hij : i = j <;> simpa [hermMatrixOfForm_apply, Matrix.one_apply, hij] using h
    have hinv_std := stdFormOfBasis_invariant b (fun _ ↦ (1 : ℝ))
    have hinner_cr (p q : Fin n × Fin 2) :
        @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _ (b.complexToReal p) (b.complexToReal q) =
          if p = q then 1 else 0 := by
      rw [hinner_eq, hσ_eq]
      rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
      fin_cases r <;> fin_cases s
      · simpa [Basis.complexToReal_apply] using hre i j
      · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte]
        have h0 : b.complexToReal (i, 0) = b i := by simp [Basis.complexToReal_apply]
        have h1 : b.complexToReal (j, 1) = Complex.I • b j := by simp [Basis.complexToReal_apply]
        rw [h0, h1, smul_smul, Complex.I_mul_I, neg_one_smul]
        have hneg : ![b i, -(b j)] = Function.update ![b i, b j] 1 ((-1 : ℝ) • b j) := by
          ext k; fin_cases k <;> simp
        rw [hneg]
        change (stdFormOfBasis b (fun _ ↦ 1)).toContinuousMultilinearMap
            (Function.update ![b i, b j] 1 ((-1 : ℝ) • b j)) = 0
        rw [ContinuousMultilinearMap.map_update_smul,
          show Function.update ![b i, b j] 1 (b j) = ![b i, b j] by ext k; fin_cases k <;> rfl]
        change (-1 : ℝ) * stdFormOfBasis b (fun _ ↦ 1) ![b i, b j] = 0
        rw [him i j, mul_zero]
      · simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, one_ne_zero, and_false, ↓reduceIte]
        have h0 : b.complexToReal (i, 1) = Complex.I • b i := by simp [Basis.complexToReal_apply]
        have h1 : b.complexToReal (j, 0) = b j := by simp [Basis.complexToReal_apply]
        rw [h0, h1, hinv_std (b i) (b j), him i j]
      · simp only [Fin.mk_one, Prod.mk.injEq, and_true]
        have h0 : b.complexToReal (i, 1) = Complex.I • b i := by simp [Basis.complexToReal_apply]
        have h1 : b.complexToReal (j, 1) = Complex.I • b j := by simp [Basis.complexToReal_apply]
        rw [h0, h1, hinv_std (b i) (Complex.I • b j), hre i j]
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : br i = b.complexToReal (eIdx.symm i) := hbr_apply i
    have h2 : br j = b.complexToReal (eIdx.symm j) := hbr_apply j
    rw [h1, h2]
    change @inner ℝ (TangentSpace 𝓘(ℝ, E) x) _
        (b.complexToReal (eIdx.symm i)) (b.complexToReal (eIdx.symm j)) = _
    simp [hinner_cr]
  let ob : OrthonormalBasis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    br.toOrthonormalBasis hbr_orth
  have hob_toBasis : ob.toBasis = br := br.toBasis_toOrthonormalBasis hbr_orth
  -- `ob` is positively oriented for `o.orientationAt x`.
  have hob_or : ob.toBasis.orientation = o.orientationAt x := by
    dsimp only [o]
    rw [hob_toBasis, Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    have heq_idx : eIdx = complexRealIndexEquiv n := by
      ext ⟨i, r⟩; simp [eIdx]; omega
    change brE.orientation =
      (_root_.Orientation.reindex ℝ E (finCongr (congrArg (2 * ·) hn))) (complexOrientation E)
    rw [show brE = b.complexToReal.reindex eIdx from rfl, Basis.orientation_reindex, heq_idx]
    exact b.complexOrientation_eq_reindex hn.symm
  -- Evaluate `(n!)⁻¹ • (σ^n)_x` on `ob` to get `1`.
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have heval : ((n.factorial : ℝ)⁻¹ • (σ.wedgePow n).val x) ob = 1 := by
    let ωx : E [⋀^Fin (2 * n)]→L[ℝ] ℝ := (σ.wedgePow n).val x
    let obE : Fin (2 * n) → E := ob
    have hpow : ωx = (stdFormOfBasis b (fun _ ↦ 1)).wedgePow n := by
      rw [show ωx = σx.wedgePow n from SmoothForm.wedgePow_apply σ n x, hσ_eq]
    have hval_b : ((stdFormOfBasis b (fun _ ↦ 1)).wedgePow n) obE = (n.factorial : ℝ) := by
      have hob_eq : obE = fun k ↦
          (fun ik : Fin n × Fin 2 ↦ if ik.2 = 0 then b ik.1 else Complex.I • b ik.1)
            (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) k)) := by
        funext k
        have hbk : obE k = b.complexToReal (eIdx.symm k) := by
          change (ob k : E) = _
          rw [show (ob k : E) = br k from congrFun (br.coe_toOrthonormalBasis hbr_orth) k]
          exact hbr_apply k
        rw [hbk]
        have hidx : eIdx.symm k = finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) k) := rfl
        rw [hidx]
        rcases hpair : finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) k) with ⟨i, r⟩
        fin_cases r <;> simp [Basis.complexToReal_apply]
      rw [hob_eq]
      exact stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv b
    change (n.factorial : ℝ)⁻¹ * ωx obE = 1
    rw [hpow, hval_b, inv_mul_cancel₀ hfact_pos.ne']
  have hEq := eq_riemannianVolumeForm_of_apply_orthonormal o x
    ((n.factorial : ℝ)⁻¹ • (σ.wedgePow n).val x) ob hob_or heval
  rw [← hEq, smul_smul, mul_inv_cancel₀ hfact_pos.ne', one_smul]

/-- Kähler top-form integration equals `n!` times Riemannian volume integration for any
continuous function `f : M → ℝ`. -/
private lemma integralTopForm_funSMul_wedgePow_eq [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) {f : M → ℝ} (hf : Continuous f) :
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let g := hσ.toContMDiffRiemannianMetric
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    integralTopForm o (fun x ↦ f x • (σ.wedgePow n).val x) =
      (n.factorial : ℝ) * ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M := by
  dsimp only
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hfun : (fun x : M ↦ f x • (σ.wedgePow n).val x) =
      fun x : M ↦ ((n.factorial : ℝ) * f x) • riemannianVolumeForm o x := by
    funext x
    have hw := wedgePow_eq_factorial_smul_riemannianVolumeForm hσ hn x
    dsimp only at hw
    rw [hw, smul_smul, mul_comm (f x)]
  have hbridge := TauCeti.integralTopForm_smul_riemannianVolumeForm o
    (f := fun x ↦ (n.factorial : ℝ) * f x) (continuous_const.mul hf)
    (HasCompactSupport.of_compactSpace _)
  rw [hfun, hbridge, integral_const_mul]

/-- **Global smooth Poisson solver for `Δ_{g_σ} u = f`**: if `∫_M f σⁿ = 0` on a compact
connected Kähler manifold, there exists a smooth `u : M → ℝ` with `Δ_{g_σ} u = f`. -/
theorem exists_smooth_kahlerLaplacian_eq [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (_hn1 : 1 ≤ n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : integralTopForm
      ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (fun x ↦ f x • (σ.wedgePow n).val x) = 0) :
    ∃ u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M, hσ.kahlerLaplacian u x = f x := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have hint_zero : ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    have hbridge := integralTopForm_funSMul_wedgePow_eq hσ hn (map_continuous f)
    dsimp only at hbridge
    rw [hf] at hbridge
    have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hbridge.symm).resolve_left hfact
  let V0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun _ ↦ (0 : ℝ), contMDiff_const⟩
  let negf : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ -(f x), f.contMDiff.neg⟩
  let flp : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E) M) :=
    ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, E) M) ℝ negf.toContinuousMap
  have hflp_ae : flp =ᵐ[riemannianVolume 𝓘(ℝ, E) M] negf :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ negf.toContinuousMap
  have hflp_int : ∫ x, flp x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [integral_congr_ae hflp_ae]
    change ∫ x, -(f x) ∂riemannianVolume 𝓘(ℝ, E) M = 0
    rw [integral_neg, hint_zero, neg_zero]
  obtain ⟨w, ⟨-, hw⟩, -⟩ :=
    SobolevH1.existsUnique_dirichletForm_eq (I := 𝓘(ℝ, E)) (M := M) flp hflp_int
  have hw' : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v =
        ∫ x, (negf x - V0 x * SobolevH1.toLp w x) *
          SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M := by
    intro v
    rw [hw v]
    refine integral_congr_ae ?_
    filter_upwards [hflp_ae] with x hx
    simp [hx, V0]
  obtain ⟨u, -, hu⟩ :=
    PaperLib.Geometry.Riemannian.exists_smooth_of_weak_elliptic (I := 𝓘(ℝ, E)) V0 negf w hw'
  refine ⟨u, fun x ↦ ?_⟩
  have hx := hu x
  rw [← hσ.kahlerLaplacian_eq_laplaceBeltrami u x] at hx
  dsimp only [V0, negf, ContMDiffMap.coeFn_mk] at hx
  linarith

end KahlerVolumeForm

/-! ### Part 2: standard Lean axioms Global `∂∂̄`-Lemma -/

section GlobalDDbarLemma

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Evaluation of the smooth real wedge equals the pointwise `ContinuousAlternatingMap.wedge`
on `E`. -/
private lemma smoothWedge_apply_eq_wedge {k l : ℕ}
    (φ : SmoothForm 𝓘(ℝ, E) M ℝ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℝ l) (x : M) :
    ((φ.wedge ψ).val x : E [⋀^Fin (k + l)]→L[ℝ] ℝ) =
      ContinuousAlternatingMap.wedge (E := E) (φ.val x) (ψ.val x) := by
  ext v
  let φx : E [⋀^Fin k]→L[ℝ] ℝ := φ.val x
  let ψx : E [⋀^Fin l]→L[ℝ] ℝ := ψ.val x
  let vE : Fin (k + l) → E := v
  have hL := SmoothForm.wedge_apply φ ψ x v
  have hR : (φx.wedge ψx) vE =
      (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          (φx (fun i ↦ vE (σ (Fin.castAdd l i))) * ψx (fun j ↦ vE (σ (Fin.natAdd k j)))) := by
    rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
    simp only [ContinuousLinearMap.mul_apply']
  exact hL.trans hR.symm

/-- **Under standard Lean axioms, global `∂∂̄`-lemma** on a compact connected Kähler manifold:
every smooth
`d`-exact `J`-invariant real two-form `η` equals `realIDelDelBar E F` for some smooth
`F : M → ℝ`. -/
theorem exists_eq_realIDelDelBar_of_exact {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hη_exact : ∃ α : SmoothForm 𝓘(ℝ, E) M ℝ 1, mextDeriv α.val = η.val)
    (hη_inv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    ∃ F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, η = realIDelDelBar E F := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ E) with hn0 | hn_pos
  · -- Complex dimension 0: `E` is subsingleton, so every 2-form vanishes identically.
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    refine ⟨0, SmoothBundleForm.ext fun x v ↦ ?_⟩
    let _ : Subsingleton (TangentSpace 𝓘(ℝ, E) x) := hsub
    have hv0 : v 0 = v 1 := Subsingleton.elim _ _
    let z0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := 0
    rw [(η.val x).map_eq_zero_of_eq v hv0 (by decide : (0 : Fin 2) ≠ 1),
      ((realIDelDelBar E z0).val x).map_eq_zero_of_eq v hv0 (by decide : (0 : Fin 2) ≠ 1)]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hn : Module.finrank ℂ E = k + 1 := hk
    have hn1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    let b : Basis (Fin (k + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hn
    let o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    have : NeZero (2 * (k + 1)) := ⟨by omega⟩
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    have hnR : Module.finrank ℝ E = 2 * (k + 1) :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
    -- Pointwise `J`-invariance and taming predicates on `E`.
    have hσ_inv (x : M) := eval_I_smul_eq_of_invariant hσ.invariant x
    have hσ_tame (x : M) (v : E) (hv : v ≠ 0) : 0 < σ.val x ![v, Complex.I • v] :=
      kahler_tames_apply hσ x hv
    have hη_inv' (x : M) := eval_I_smul_eq_of_invariant hη_inv x
    -- Define the trace function `tr_η(x) = Re(tr(H_σ(x)⁻¹ H_η(x)))`.
    let trη : M → ℝ := fun x ↦
      (((hermMatrixOfForm b (σ.val x))⁻¹ * hermMatrixOfForm b (η.val x)).trace).re
    -- Pointwise wedge identity: `(k + 1) • (σ^k ∧ η) = trη • σ^{k+1}`.
    let ω_top : SmoothForm 𝓘(ℝ, E) M ℝ (2 * k + 2) := (σ.wedgePow k).wedge η
    have hwedge_pt (x : M) :
        ((k + 1 : ℕ) : ℝ) • ω_top.val x = trη x • (σ.wedgePow (k + 1)).val x := by
      have h := pairedWedge_wedgePow_eq_trace_smul b (hσ_inv x) (hσ_tame x) (hη_inv' x)
      change ((k + 1 : ℕ) : ℝ) • (((σ.wedgePow k).wedge η).val x : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ) =
        trη x • ((σ.wedgePow (k + 1)).val x : E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ)
      rw [smoothWedge_apply_eq_wedge, SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
      exact h
    -- Smoothness of `trη`: locally express `trη` as a ratio of top-form chart coefficients.
    have htrη_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ trη := by
      intro x₀
      have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
        simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
      let bR : Basis (Fin (2 * (k + 1))) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
      let ev : (E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2 * k + 2) ↦ E) ℝ bR).comp
          (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)
      let num : E → ℝ := fun z ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) ω_top.val x₀ z bR
      let den : E → ℝ := fun z ↦ RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ.wedgePow (k + 1)).val x₀ z bR
      have hnum_cd : ContDiffOn ℝ ∞ num (extChartAt 𝓘(ℝ, E) x₀).target := by
        have hform := ω_top.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
        rw [(isOpen_extChartAt_target x₀).interior_eq] at hform
        exact ev.contDiff.comp_contDiffOn hform
      have hden_cd : ContDiffOn ℝ ∞ den (extChartAt 𝓘(ℝ, E) x₀).target := by
        have hform := (σ.wedgePow (k + 1)).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
        rw [(isOpen_extChartAt_target x₀).interior_eq] at hform
        exact ev.contDiff.comp_contDiffOn hform
      have hden_ne : den (extChartAt 𝓘(ℝ, E) x₀ x₀) ≠ 0 := by
        have hne_form : ((σ.wedgePow (k + 1)).val x₀ : E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ) ≠ 0 := by
          obtain ⟨b0, hσ0⟩ := exists_unitary_basis_of_tames hn (hσ_inv x₀) (hσ_tame x₀)
          intro h0
          have hev := stdFormOfBasis_one_wedgePow_apply_finProdFinEquiv b0
          dsimp only at hev
          have hpow : ((σ.wedgePow (k + 1)).val x₀ : E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ) =
              (stdFormOfBasis b0 (fun _ ↦ 1)).wedgePow (k + 1) := by
            rw [SmoothForm.wedgePow_apply, hσ0]
            rfl
          rw [h0] at hpow
          have : (0 : ℝ) = ((k + 1).factorial : ℝ) := by
            rw [← hev, ← hpow]; rfl
          exact (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))).ne this
        intro hzero
        apply hne_form
        let ω₀ : E [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ := (σ.wedgePow (k + 1)).val x₀
        have h2 : ω₀ bR = 0 := by
          change RoughForm.inChartAt (I := 𝓘(ℝ, E)) (σ.wedgePow (k + 1)).val x₀
            (extChartAt 𝓘(ℝ, E) x₀ x₀) bR = 0 at hzero
          rwa [RoughForm.inChartAt_extChartAt_self] at hzero
        refine ContinuousAlternatingMap.ext fun (v : Fin (2 * (k + 1)) → E) ↦ ?_
        have hdet := ContinuousAlternatingMap.apply_eq_det_mul ω₀ bR v
        change ω₀ v = 0
        rw [hdet, h2, mul_zero]
      have hratio_cd : ContDiffAt ℝ ∞ (fun z ↦ ((k + 1 : ℕ) : ℝ) * num z / den z)
          (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
        (contDiffAt_const.mul (hnum_cd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
          ((extChartAt 𝓘(ℝ, E) x₀).map_source (mem_extChartAt_source x₀))))).div
          (hden_cd.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
            ((extChartAt 𝓘(ℝ, E) x₀).map_source (mem_extChartAt_source x₀)))) hden_ne
      have hden_ev : ∀ᶠ y in 𝓝 x₀, den (extChartAt 𝓘(ℝ, E) x₀ y) ≠ 0 := by
        have hcont : ContinuousAt (fun y ↦ den (extChartAt 𝓘(ℝ, E) x₀ y)) x₀ :=
          (hden_cd.continuousOn.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds
            ((extChartAt 𝓘(ℝ, E) x₀).map_source (mem_extChartAt_source x₀)))).comp
            ((continuousOn_extChartAt x₀).continuousAt (extChartAt_source_mem_nhds x₀))
        exact hcont.eventually_ne hden_ne
      have heq_ev : trη =ᶠ[𝓝 x₀]
          fun y ↦ ((k + 1 : ℕ) : ℝ) * num (extChartAt 𝓘(ℝ, E) x₀ y) /
            den (extChartAt 𝓘(ℝ, E) x₀ y) := by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀, hden_ev] with y hy hdy
        have hw_in : ((k + 1 : ℕ) : ℝ) * num (extChartAt 𝓘(ℝ, E) x₀ y) =
            trη y * den (extChartAt 𝓘(ℝ, E) x₀ y) := by
          dsimp only [num, den]
          rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
          let u : Fin (2 * k + 2) → E := fun i ↦
            mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
              (extChartAt 𝓘(ℝ, E) x₀ y) (bR i)
          have hcast1 : ∀ (y' : M), y' = y → ω_top.val y' u = ω_top.val y u := by
            intro y' hy'; subst hy'; rfl
          have hcast2 : ∀ (y' : M), y' = y →
              (σ.wedgePow (k + 1)).val y' u = (σ.wedgePow (k + 1)).val y u := by
            intro y' hy'; subst hy'; rfl
          change ((k + 1 : ℕ) : ℝ) *
              ω_top.val ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ y)) u =
            trη y * (σ.wedgePow (k + 1)).val
              ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ y)) u
          rw [hcast1 _ ((extChartAt 𝓘(ℝ, E) x₀).left_inv hy),
            hcast2 _ ((extChartAt 𝓘(ℝ, E) x₀).left_inv hy)]
          let ωy : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ := ω_top.val y
          let σy : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ := (σ.wedgePow (k + 1)).val y
          have h := congrArg (fun A : E [⋀^Fin (2 * k + 2)]→L[ℝ] ℝ ↦ A u)
            (show ((k + 1 : ℕ) : ℝ) • ωy = trη y • σy from hwedge_pt y)
          exact h
        rw [hw_in, mul_div_cancel_right₀ _ hdy]
      exact (hratio_cd.contMDiffAt.comp x₀
        (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)))).congr_of_eventuallyEq heq_ev
    -- Step 1: `∫ trη σ^{k+1} = 0` by Stokes' theorem on `σ^k ∧ η = d(σ^k ∧ α)`.
    obtain ⟨α, hα⟩ := hη_exact
    have hσ_closed : mextDeriv σ.val = 0 := (SmoothForm.isClosed_def _).mp hσ.isClosed
    have hclosed_pow (j : ℕ) : mextDeriv (σ.wedgePow j).val = 0 := by
      have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      exact (mem_closedForms 𝓘(ℝ, E) _).mp
        (SmoothForm.wedgePow_mem_closedForms ((mem_closedForms 𝓘(ℝ, E) σ).mpr hσ_closed) j)
    have hω_exact : mextDeriv ((σ.wedgePow k).wedge α).val = ω_top.val := by
      ext x v
      rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hclosed_pow k, hα,
        RoughForm.wedge_zero_left]
      have hzero_l : (0 : RoughForm 𝓘(ℝ, E) M ℝ (2 * k + 1 + 1)) x
          (v ∘ Fin.cast (show 2 * k + 1 + 1 = 2 * k + 1 + 1 by omega)) = 0 := rfl
      rw [hzero_l, zero_add]
      rw [show ((-1 : ℝ) ^ (2 * k)) = 1 by rw [pow_mul]; norm_num, one_smul]
      have hcast_v : v ∘ Fin.cast (show 2 * k + (1 + 1) = 2 * k + 1 + 1 by omega) = v := by
        funext i; exact congrArg v (Fin.ext rfl)
      rw [hcast_v, ← SmoothForm.coe_wedge]
    have hint_ω : integralTopForm o ω_top.val = 0 := by
      rw [← hω_exact]
      exact integralTopForm_mextDeriv_eq_zero o (((σ.wedgePow k).wedge α).isSmoothForm.of_le
        (by simp)) (isClosed_tsupport _).isCompact
    have hint_trη :
        integralTopForm o (fun x ↦ (2 * trη x) • (σ.wedgePow (k + 1)).val x) = 0 := by
      have hfun : (fun x : M ↦ (2 * trη x) • (σ.wedgePow (k + 1)).val x) =
          (2 * ((k + 1 : ℕ) : ℝ)) • ω_top.val := by
        funext x
        rw [Pi.smul_apply, mul_smul, ← hwedge_pt x, smul_smul]
      rw [hfun, integralTopForm_smul, hint_ω, mul_zero]
    -- Step 2: Solve smooth Poisson `Δ_{g_σ} F = 2 trη`.
    let f_rhs : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ 2 * trη x, contMDiff_const.mul htrη_cd⟩
    obtain ⟨F, hF⟩ := exists_smooth_kahlerLaplacian_eq hσ hn hn1 f_rhs hint_trη
    -- Step 3: Set `β = η - realIDelDelBar E F`; it is `d`-exact, `J`-invariant, `tr_σ β = 0`.
    let β : SmoothTwoForm 𝓘(ℝ, E) M := η - realIDelDelBar E F
    have hβ_exact : mextDeriv (α - realHalfDC E F).val = β.val := by
      have hlin := map_sub (mextDerivₗ 𝓘(ℝ, E) 1) α (realHalfDC E F)
      have h1 := congrArg Subtype.val hlin
      simp only [mextDerivₗ_apply, Submodule.coe_sub] at h1
      rw [show (α - realHalfDC E F).val = α.val - (realHalfDC E F).val from rfl,
        h1, hα, ← mextDerivₗ_apply, ← realIDelDelBar_def]
      rfl
    have hβ_inv (x : M) (u v : E) :
        β.val x ![Complex.I • u, Complex.I • v] = β.val x ![u, v] := by
      have h1 := hη_inv' x u v
      have h2 := eval_I_smul_eq_of_invariant (invariant_realIDelDelBar F) x u v
      change η.val x ![Complex.I • u, Complex.I • v] -
          (realIDelDelBar E F).val x ![Complex.I • u, Complex.I • v] =
        η.val x ![u, v] - (realIDelDelBar E F).val x ![u, v]
      rw [h1, h2]
    have hβ_tr (x : M) :
        (((hermMatrixOfForm b (σ.val x))⁻¹ * hermMatrixOfForm b (β.val x)).trace).re = 0 := by
      have hF_tr := kahlerLaplacian_eq_two_mul_trace b hσ F x (mem_extChartAt_source x)
      dsimp only at hF_tr
      rw [chartHerm_self b σ x, chartHerm_self b (realIDelDelBar E F) x] at hF_tr
      have hFx := hF x
      dsimp only [f_rhs, ContMDiffMap.coeFn_mk] at hFx
      have hH_sub : hermMatrixOfForm b (β.val x) =
          hermMatrixOfForm b (η.val x) - hermMatrixOfForm b ((realIDelDelBar E F).val x) := by
        let βx : E [⋀^Fin 2]→L[ℝ] ℝ := β.val x
        let ηx : E [⋀^Fin 2]→L[ℝ] ℝ := η.val x
        let fx : E [⋀^Fin 2]→L[ℝ] ℝ := (realIDelDelBar E F).val x
        change hermMatrixOfForm b βx = hermMatrixOfForm b ηx - hermMatrixOfForm b fx
        ext i j
        rw [Matrix.sub_apply, hermMatrixOfForm_apply, hermMatrixOfForm_apply,
          hermMatrixOfForm_apply]
        change (↑(ηx ![b i, Complex.I • b j] - fx ![b i, Complex.I • b j])
            - Complex.I * ↑(ηx ![b i, b j] - fx ![b i, b j]) : ℂ) = _
        push_cast
        ring
      rw [hH_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have htr_F : (((hermMatrixOfForm b (σ.val x))⁻¹ *
          hermMatrixOfForm b ((realIDelDelBar E F).val x)).trace).re = trη x := by
        linarith
      rw [htr_F]
      exact sub_self _
    -- Step 4: Show `β = 0` by splitting `k = 0` (dim 1) vs `k = m + 1` (dim ≥ 2).
    have hβ_zero : β = 0 := by
      cases k with
      | zero =>
        refine Subtype.ext (funext fun x ↦ ?_)
        -- In complex dimension 1, `1 × 1` trace zero with `H_σ > 0` gives `H_β = 0`.
        let σx : E [⋀^Fin 2]→L[ℝ] ℝ := σ.val x
        let βx : E [⋀^Fin 2]→L[ℝ] ℝ := β.val x
        have htr0 : (((hermMatrixOfForm b σx)⁻¹ * hermMatrixOfForm b βx).trace).re = 0 := hβ_tr x
        have hHσ_pos : 0 < (hermMatrixOfForm b σx 0 0).re := by
          have h := hσ_tame x (b 0) (b.ne_zero 0)
          change 0 < σx ![b 0, Complex.I • b 0] at h
          simpa [hermMatrixOfForm_apply] using h
        have hHσ_im : (hermMatrixOfForm b σx 0 0).im = 0 := by
          have hH := hermMatrixOfForm_isHermitian b (hσ_inv x)
          exact Complex.conj_eq_iff_im.mp
            (by simpa [Matrix.IsHermitian] using congrFun (congrFun hH 0) 0)
        have hHβ_im : (hermMatrixOfForm b βx 0 0).im = 0 := by
          have hH := hermMatrixOfForm_isHermitian b (hβ_inv x)
          exact Complex.conj_eq_iff_im.mp
            (by simpa [Matrix.IsHermitian] using congrFun (congrFun hH 0) 0)
        have hHσ_ne : hermMatrixOfForm b σx 0 0 ≠ 0 := by
          intro h0; rw [h0, Complex.zero_re] at hHσ_pos; exact lt_irrefl 0 hHσ_pos
        have hfin0 : ∀ i : Fin (0 + 1), i = 0 := fun i ↦ Fin.ext (by omega)
        have hsum0 : ∀ g : Fin (0 + 1) → ℂ, ∑ i, g i = g 0 := fun g ↦
          Finset.sum_eq_single 0 (fun i _ hi ↦ absurd (hfin0 i) hi)
            (fun h ↦ absurd (Finset.mem_univ 0) h)
        have hdet0 : (hermMatrixOfForm b σx).det = hermMatrixOfForm b σx 0 0 := by
          rw [Matrix.det_apply]
          have huniq : ∀ p : Equiv.Perm (Fin (0 + 1)), p = 1 := fun p ↦ by
            ext i; rw [hfin0 (p i), hfin0 i]; rfl
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + 1)))
            (fun p _ hp ↦ absurd (huniq p) hp) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
          exact Finset.prod_eq_single 0 (fun i _ hi ↦ absurd (hfin0 i) hi)
            (fun h ↦ absurd (Finset.mem_univ 0) h)
        have hinv00 :
            (hermMatrixOfForm b σx)⁻¹ 0 0 = (hermMatrixOfForm b σx 0 0)⁻¹ := by
          have hmul := Matrix.mul_nonsing_inv (hermMatrixOfForm b σx) (by
            rw [hdet0]; exact isUnit_iff_ne_zero.mpr hHσ_ne)
          have h00 := congrFun (congrFun hmul 0) 0
          rw [Matrix.mul_apply, hsum0, Matrix.one_apply_eq] at h00
          exact eq_inv_of_mul_eq_one_right h00
        rw [Matrix.trace, hsum0, Matrix.diag_apply, Matrix.mul_apply, hsum0, hinv00] at htr0
        have hre_prod :
            ((hermMatrixOfForm b σx 0 0)⁻¹ * hermMatrixOfForm b βx 0 0).re =
              ((hermMatrixOfForm b σx 0 0).re)⁻¹ * (hermMatrixOfForm b βx 0 0).re := by
          have h1 : hermMatrixOfForm b σx 0 0 = ((hermMatrixOfForm b σx 0 0).re : ℂ) :=
            Complex.ext rfl (by simp [hHσ_im])
          have h2 : hermMatrixOfForm b βx 0 0 = ((hermMatrixOfForm b βx 0 0).re : ℂ) :=
            Complex.ext rfl (by simp [hHβ_im])
          conv_lhs => rw [h1, h2]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre_prod] at htr0
        have hβ_re0 : (hermMatrixOfForm b βx 0 0).re = 0 :=
          (mul_eq_zero.mp htr0).resolve_left (inv_ne_zero hHσ_pos.ne')
        have hHβ_zero : hermMatrixOfForm b βx = 0 := by
          ext i j
          rw [hfin0 i, hfin0 j]
          exact Complex.ext hβ_re0 hHβ_im
        let z0 : E [⋀^Fin 2]→L[ℝ] ℝ := 0
        exact eq_of_hermMatrixOfForm_eq b (hβ_inv x) (fun _ _ ↦ rfl) (by
          rw [hHβ_zero]
          ext i j
          change (0 : ℂ) = hermMatrixOfForm b z0 i j
          rw [hermMatrixOfForm_apply]
          simp [z0])
      | succ m =>
        -- Complex dimension `m + 2 ≥ 2`: primitive Hodge–Riemann inequality + Stokes.
        let ψ_top : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 2)) :=
          ((σ.wedgePow m).wedge β).wedge β
        have hψ_exact : mextDeriv (((σ.wedgePow m).wedge β).wedge (α - realHalfDC E F)).val =
            ψ_top.val := by
          have hβ_closed : mextDeriv β.val = 0 := by
            rw [← hβ_exact]
            exact SmoothForm.mextDeriv_mextDeriv (α - realHalfDC E F)
          have hclosed_left : mextDeriv ((σ.wedgePow m).wedge β).val = 0 := by
            ext x v
            rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hclosed_pow m, hβ_closed,
              RoughForm.wedge_zero_left, RoughForm.wedge_zero_right]
            simp
          ext x v
          rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hclosed_left, hβ_exact,
            RoughForm.wedge_zero_left]
          have hzero_l : (0 : RoughForm 𝓘(ℝ, E) M ℝ (2 * m + 2 + 1 + 1)) x
              (v ∘ Fin.cast (show 2 * m + 2 + 1 + 1 = 2 * m + 2 + 1 + 1 by omega)) = 0 := rfl
          rw [hzero_l, zero_add]
          rw [show ((-1 : ℝ) ^ (2 * m + 2)) = 1 by
            rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num, one_smul]
          have hcast_v :
              v ∘ Fin.cast (show 2 * m + 2 + (1 + 1) = 2 * m + 2 + 1 + 1 by omega) = v := by
            funext i; exact congrArg v (Fin.ext rfl)
          rw [hcast_v, ← SmoothForm.coe_wedge]
        have hint_ψ : integralTopForm o ψ_top.val = 0 := by
          rw [← hψ_exact]
          exact integralTopForm_mextDeriv_eq_zero o
            ((((σ.wedgePow m).wedge β).wedge (α - realHalfDC E F)).isSmoothForm.of_le (by simp))
            (isClosed_tsupport _).isCompact
        have hint_neg : integralTopForm o (-ψ_top.val) = 0 := by
          have hneg : (-ψ_top.val : RoughForm 𝓘(ℝ, E) M ℝ (2 * (m + 2))) =
              (-1 : ℝ) • ψ_top.val := by
            ext x v; simp
          rw [hneg, integralTopForm_smul, hint_ψ, mul_zero]
        -- Pointwise nonpositivity of `ψ_top` relative to `σ^{m+2}`.
        have hpt_hr (x : M) : ∃ c : ℝ, c ≤ 0 ∧ (c = 0 ↔ β.val x = 0) ∧
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) • ψ_top.val x =
              c • (σ.wedgePow (m + 2)).val x := by
          obtain ⟨c, hceq, hcond⟩ :=
            pairedWedge_pairedWedge_wedgePow_eq_smul b (hσ_inv x) (hσ_tame x) (hβ_inv x)
          obtain ⟨hle, hiff⟩ := hcond (hβ_tr x)
          refine ⟨c, hle, hiff, ?_⟩
          change (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) •
            ((((σ.wedgePow m).wedge β).wedge β).val x : E [⋀^Fin (2 * (m + 2))]→L[ℝ] ℝ) =
            c • ((σ.wedgePow (m + 2)).val x : E [⋀^Fin (2 * (m + 2))]→L[ℝ] ℝ)
          rw [smoothWedge_apply_eq_wedge, smoothWedge_apply_eq_wedge,
            SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
          exact hceq
        have hpos_vol (x : M) (cB : Basis (Fin (2 * (m + 2))) ℝ (TangentSpace 𝓘(ℝ, E) x))
            (hcB : cB.orientation = o.orientationAt x) : 0 < (σ.wedgePow (m + 2)).val x cB := by
          let g := hσ.toContMDiffRiemannianMetric
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
          let _ := o.fact_finrank_tangentSpace x
          have hw := wedgePow_eq_factorial_smul_riemannianVolumeForm hσ hn x
          dsimp only at hw
          rw [hw, smul_apply, smul_eq_mul, riemannianVolumeForm_apply,
            (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram cB hcB]
          have hfact : (0 : ℝ) < ((m + 2).factorial : ℝ) := by positivity
          have hgram_pos : (Matrix.gram ℝ cB).PosDef :=
            Matrix.posDef_gram_iff_linearIndependent.mpr cB.linearIndependent
          exact mul_pos hfact (Real.sqrt_pos.mpr hgram_pos.det_pos)
        have hnn (x : M) (cB : Basis (Fin (2 * (m + 2))) ℝ (TangentSpace 𝓘(ℝ, E) x))
            (hcB : cB.orientation = o.orientationAt x) : 0 ≤ (-ψ_top.val) x cB := by
          obtain ⟨c, hc_le, -, hceq⟩ := hpt_hr x
          have hcoeff_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            positivity
          have hev := congrArg
            (fun A : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * (m + 2))]→L[ℝ] ℝ ↦ A cB) hceq
          simp only [smul_apply, smul_eq_mul] at hev
          have hψ_le : ψ_top.val x cB ≤ 0 := by
            have hmul : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * ψ_top.val x cB ≤ 0 := by
              rw [hev]
              exact mul_nonpos_of_nonpos_of_nonneg hc_le (hpos_vol x cB hcB).le
            exact nonpos_of_mul_nonpos_right hmul hcoeff_pos
          change -(ψ_top.val x cB) ≥ 0
          linarith
        refine Subtype.ext (funext fun x₀ ↦ ?_)
        by_contra hne
        obtain ⟨c₀, hc₀_le, hc₀_iff, hceq₀⟩ := hpt_hr x₀
        have hc₀_neg : c₀ < 0 := lt_of_le_of_ne hc₀_le (mt hc₀_iff.mp hne)
        let bE : Basis (Fin (2 * (m + 2))) ℝ E := Module.finBasisOfFinrankEq ℝ E hnR
        let b₀ : Basis (Fin (2 * (m + 2))) ℝ (TangentSpace 𝓘(ℝ, E) x₀) :=
          bE.adjustToOrientation (o.orientationAt x₀)
        have hb₀ : b₀.orientation = o.orientationAt x₀ := bE.orientation_adjustToOrientation _
        have hpos₀ : 0 < (-ψ_top.val) x₀ b₀ := by
          have hcoeff_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            positivity
          have hev := congrArg
            (fun A : TangentSpace 𝓘(ℝ, E) x₀ [⋀^Fin (2 * (m + 2))]→L[ℝ] ℝ ↦ A b₀)
            hceq₀
          simp only [smul_apply, smul_eq_mul] at hev
          have hmul : (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * ψ_top.val x₀ b₀ < 0 := by
            rw [hev]
            exact mul_neg_of_neg_of_pos hc₀_neg (hpos_vol x₀ b₀ hb₀)
          have hψ_neg : ψ_top.val x₀ b₀ < 0 := neg_of_mul_neg_right hmul hcoeff_pos.le
          change 0 < -(ψ_top.val x₀ b₀)
          linarith
        have hstrict := integralTopForm_pos o (ψ_top.isSmoothForm.neg.of_le bot_le)
          (isClosed_tsupport _).isCompact hnn ⟨x₀, b₀, hb₀, hpos₀⟩
        linarith
    exact ⟨F, sub_eq_zero.mp hβ_zero⟩

end GlobalDDbarLemma

end SmoothTwoForm.IsKahler
end TauCeti

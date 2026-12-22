/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejWirtinger
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-! # Smooth Poisson Solvability and Kähler–Laplacian Bridge
Under standard Lean axioms, elliptic regularity and Kähler–Laplacian foundations for the
linearized complex Monge–Ampère operator on compact Kähler manifolds:
1. **Smooth Riemannian Poisson solvability** (`existsUnique_smooth_laplaceBeltrami_eq`): on a
   compact connected Hausdorff smooth boundaryless Riemannian manifold `(M, g)`, every smooth
   zero-mean function `f` admits a unique smooth zero-mean solution `u` of `Δ_g u = f`.
2. **Kähler Laplacian and Hermitian matrix bridge** (`kahlerLaplacian`, `kahlerHermMat`,
   `existsUnique_smooth_kahlerLaplacian_eq`, `kahlerLaplacian_eq_two_mul_trace_leviMat`): for any
   `C²` function `u` on a Kähler manifold `(M, τ)`, the Riemannian Laplace–Beltrami operator of
   `g_τ` satisfies `Δ_τ u(x) = 2 Re tr(H_τ(z)⁻¹ leviMat(u ∘ chart⁻¹ ∘ e)(z))` in every holomorphic
   chart, with zero first-order drift. -/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Module Set
open TauCeti.Manifold TauCeti.YauCalc TopologicalSpace VectorField
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Smooth Riemannian Poisson solvability -/

section RiemannianPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth Riemannian Poisson solvability.** On a compact connected Hausdorff smooth boundaryless
Riemannian manifold `(M, g)`, every smooth zero-mean function `f` admits a unique smooth zero-mean
solution `u` of `Δ_g u = f`. -/
theorem existsUnique_smooth_laplaceBeltrami_eq
    [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃! u : C^∞⟮I, M; ℝ⟯,
      ∫ x, u x ∂riemannianVolume I M = 0 ∧ ∀ x, laplaceBeltrami I u x = f x := by
  let μM := riemannianVolume I M
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨u, hu_mean, hu_neg⟩ := SobolevH1.exists_neg_laplaceBeltrami_eq (I := I)
    (f := fun x ↦ -f x) f.contMDiff.neg (by rw [integral_neg, hf, neg_zero])
  have hu_pde : ∀ x, laplaceBeltrami I u x = f x := fun x ↦ neg_inj.mp (hu_neg x)
  refine ⟨u, ⟨hu_mean, hu_pde⟩, fun v ⟨hv_mean, hv_pde⟩ ↦ ?_⟩
  have hdiff_harm : ∀ x, laplaceBeltrami I (v - u) x = 0 := fun x ↦ by
    change laplaceBeltrami I (⇑v - ⇑u) x = 0
    rw [laplaceBeltrami_sub I (v.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp)) x,
      hv_pde x, hu_pde x, sub_self]
  ext x
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y, v y - u y = c :=
    ⟨v x - u x, fun y ↦ apply_eq_of_laplaceBeltrami_eq_zero
      ((v.contMDiff.sub u.contMDiff).of_le (by simp)) hdiff_harm y x⟩
  have hvol_pos : 0 < μM.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μM Set.univ_nonempty).ne' (measure_ne_top μM univ)
  have hint_c : ∫ y, (v y - u y) ∂μM = 0 := by
    have hvi : Integrable v μM :=
      v.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hui : Integrable u μM :=
      u.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hvi hui, hv_mean, hu_mean, sub_self]
  have hc0 : c = 0 := (mul_eq_zero.mp (by
    calc c * μM.real univ = ∫ _ : M, c ∂μM := by rw [integral_const, smul_eq_mul, mul_comm]
      _ = ∫ y, (v y - u y) ∂μM :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hc y).symm)
      _ = 0 := hint_c)).resolve_right hvol_pos.ne'
  exact sub_eq_zero.mp ((hc x).trans hc0)

end RiemannianPoisson

/-! ### Part 2: Kähler Hermitian matrices, `kahlerLaplacian`, and Kähler Poisson solvability -/

section KahlerLaplacian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Hermitian matrix of a real alternating `2`-form `α` on `E` in a complex frame
`e : (Fin n → ℂ) ≃L[ℂ] E`: `H i j = (1/2) (α(e_i, I e_j) + I α(e_i, e_j))`. -/
def kahlerHermMat {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (α : E [⋀^Fin 2]→L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ (2 : ℂ)⁻¹ *
    ((α ![e (eVec i), Complex.I • e (eVec j)] : ℂ) +
      Complex.I * (α ![e (eVec i), e (eVec j)] : ℂ))

omit [FiniteDimensional ℂ E] in
private lemma alt_swap (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![b, a] = -α ![a, b] := by
  have h := α.toAlternatingMap.map_perm ![a, b] (Equiv.swap (0 : Fin 2) 1)
  rw [show ![a, b] ∘ (Equiv.swap (0 : Fin 2) 1) = ![b, a] by ext i; fin_cases i <;> rfl,
    Equiv.Perm.sign_swap (by decide)] at h; simpa using h
omit [FiniteDimensional ℂ E] in
private lemma alt_neg_right (α : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) : α ![a, -b] = -α ![a, b] := by
  have h := α.map_update_smul ![a, b] 1 (-1 : ℝ) b
  rw [show Function.update ![a, b] 1 ((-1 : ℝ) • b) = ![a, -b] by ext i; fin_cases i <;> simp,
    show Function.update ![a, b] 1 b = ![a, b] by ext i; fin_cases i <;> rfl] at h; simpa using h
omit [FiniteDimensional ℂ E] in
private lemma alt_I_symm {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (v w : E) :
    α ![v, Complex.I • w] = α ![w, Complex.I • v] := by
  have h1 := hinv w (Complex.I • v)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, alt_neg_right] at h1
  linarith [alt_swap α v (Complex.I • w)]
/-- The coordinate expression of a Kähler form in a holomorphic chart is `I`-invariant. -/
theorem inChartAt_kahler_invariant {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (a b : E) :
    RoughForm.inChartAt τ.val x₀ z ![Complex.I • a, Complex.I • b] =
      RoughForm.inChartAt τ.val x₀ z ![a, b] := by
  rw [RoughForm.inChartAt_apply, RoughForm.inChartAt_apply]
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
  let u : TangentSpace 𝓘(ℝ, E) x :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z a
  let v : TangentSpace 𝓘(ℝ, E) x :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z b
  have h1 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![Complex.I • a, Complex.I • b] i)) =
      ![SmoothAlmostComplexStructure.ofComplexManifold E M x u,
        SmoothAlmostComplexStructure.ofComplexManifold E M x v] := by
    ext k; fin_cases k <;> exact (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ)
      hz Complex.I _).trans (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x _).symm
  have h2 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![a, b] i)) = ![u, v] := by ext k; fin_cases k <;> rfl
  change τ.val x _ = τ.val x _; rw [h1, h2]
  simpa [SmoothBundleForm.eval₂_apply] using SmoothTwoForm.invariant_iff.mp hτ.invariant x u v

omit [FiniteDimensional ℂ E] in
/-- The Hermitian matrix of a `J`-invariant `2`-form is Hermitian. -/
theorem kahlerHermMat_isHermitian {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) :
    (kahlerHermMat e α).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kahlerHermMat, star_mul', star_add, star_inv₀,
    star_ofNat, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [alt_swap α (e (eVec i)) (e (eVec j)), alt_I_symm hinv (e (eVec j)) (e (eVec i)),
    Complex.ofReal_neg]; ring

omit [FiniteDimensional ℂ E] in
/-- Sesquilinear evaluation identity:
`2 * (star u ⬝ᵥ (kahlerHermMat e α *ᵥ v)) = α(e u, I e v) + I α(e u, e v)`. -/
theorem kahlerHermMat_eval {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {α : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ v w : E, α ![Complex.I • v, Complex.I • w] = α ![v, w]) (u v : Fin n → ℂ) :
    2 * (star u ⬝ᵥ (kahlerHermMat e α *ᵥ v)) =
      (α ![e u, Complex.I • e v] : ℂ) + Complex.I * (α ![e u, e v] : ℂ) := by
  have hexp (z : Fin n → ℂ) :
      e z = ∑ i : Fin n, ((z i).re • e (eVec i) + (z i).im • (Complex.I • e (eVec i))) := by
    have hz : z = ∑ i : Fin n, ((z i).re • eVec i + (z i).im • (Complex.I • eVec i)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eVec_def, Pi.single_apply,
        smul_eq_mul, Complex.real_smul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
      simp [Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [map_sum]
    have hsm (r : ℝ) (x : Fin n → ℂ) : e (r • x) = r • e x :=
      map_smul (e.toContinuousLinearMap.restrictScalars ℝ) r x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, hsm, hsm, map_smul]
  have hbilinR (a : E) (z : Fin n → ℂ) :
      (α ![a, e z] : ℂ) = ∑ j : Fin n, (((z j).re : ℂ) * (α ![a, e (eVec j)] : ℂ) +
        ((z j).im : ℂ) * (α ![a, Complex.I • e (eVec j)] : ℂ)) := by
    rw [hexp z]
    let fR : E →ₗ[ℝ] ℝ :=
      { toFun := fun b ↦ α ![a, b]
        map_add' := fun b₁ b₂ ↦ by
          simpa only [show Function.update ![a, b₁] 1 (b₁ + b₂) = ![a, b₁ + b₂] by
              ext k; fin_cases k <;> rfl,
            show Function.update ![a, b₁] 1 b₁ = ![a, b₁] by ext k; fin_cases k <;> rfl,
            show Function.update ![a, b₁] 1 b₂ = ![a, b₂] by ext k; fin_cases k <;> rfl] using
            α.map_update_add ![a, b₁] 1 b₁ b₂
        map_smul' := fun r b ↦ by
          simpa only [RingHom.id_apply,
            show Function.update ![a, b] 1 (r • b) = ![a, r • b] by ext k; fin_cases k <;> rfl,
            show Function.update ![a, b] 1 b = ![a, b] by ext k; fin_cases k <;> rfl] using
            α.map_update_smul ![a, b] 1 r b }
    change (fR (∑ j : Fin n, ((z j).re • e (eVec j) + (z j).im • (Complex.I • e (eVec j)))) : ℂ) = _
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, fR.map_smul, fR.map_smul, smul_eq_mul, smul_eq_mul]; push_cast; rfl
  have hbilinC (a : E) (z : Fin n → ℂ) :
      (α ![a, Complex.I • e z] : ℂ) + Complex.I * (α ![a, e z] : ℂ) =
        ∑ j : Fin n, z j * ((α ![a, Complex.I • e (eVec j)] : ℂ) +
          Complex.I * (α ![a, e (eVec j)] : ℂ)) := by
    rw [← map_smul e Complex.I z, hbilinR a (Complex.I • z), hbilinR a z, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.mul_im, zero_mul, one_mul, zero_sub, zero_add]
    have hz := (Complex.re_add_im (z j)).symm
    push_cast; rw [hz]; ring_nf; simp [Complex.I_sq]; ring
  have hbilinL (z : Fin n → ℂ) (b : E) :
      (α ![e z, Complex.I • b] : ℂ) + Complex.I * (α ![e z, b] : ℂ) =
        ∑ i : Fin n, star (z i) * ((α ![e (eVec i), Complex.I • b] : ℂ) +
          Complex.I * (α ![e (eVec i), b] : ℂ)) := by
    rw [alt_I_symm hinv (e z) b, alt_swap α b (e z), Complex.ofReal_neg]
    have hconj := congrArg star (hbilinC b z)
    simp only [star_add, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I] at hconj
    rw [show (α ![b, Complex.I • e z] : ℂ) + Complex.I * -(α ![b, e z] : ℂ) =
      (α ![b, Complex.I • e z] : ℂ) + -Complex.I * (α ![b, e z] : ℂ) by ring]
    rw [show (α ![b, Complex.I • e z] : ℂ) + -Complex.I * (α ![b, e z] : ℂ) =
      ∑ i : Fin n, (starRingEnd ℂ) (z i) * ((α ![b, Complex.I • e (eVec i)] : ℂ) +
        -Complex.I * (α ![b, e (eVec i)] : ℂ)) by
      simpa only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I] using hconj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alt_I_symm hinv b (e (eVec i)), alt_swap α (e (eVec i)) b, Complex.ofReal_neg,
      Complex.star_def]; ring
  rw [hbilinC (e u) v, Finset.sum_congr rfl fun j _ ↦ by rw [hbilinL u (e (eVec j))]]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, kahlerHermMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- For a Kähler form `τ`, `kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z)` is positive definite
on the chart target. -/
theorem kahlerHermMat_inChartAt_posDef {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ z)).PosDef := by
  have hinv := inChartAt_kahler_invariant hτ x₀ hz
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨kahlerHermMat_isHermitian e hinv, fun v hv ↦ ?_⟩
  have hev := kahlerHermMat_eval e hinv v v
  have halt : RoughForm.inChartAt τ.val x₀ z ![e v, e v] = 0 :=
    (RoughForm.inChartAt τ.val x₀ z).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [halt, Complex.ofReal_zero, mul_zero, add_zero] at hev
  have hpos : 0 < RoughForm.inChartAt τ.val x₀ z ![e v, Complex.I • e v] := by
    rw [RoughForm.inChartAt_apply]
    let x := (extChartAt 𝓘(ℝ, E) x₀).symm z
    let vT : TangentSpace 𝓘(ℝ, E) x :=
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z (e v)
    have hvec : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (![e v, Complex.I • e v] i)) =
        ![vT, SmoothAlmostComplexStructure.ofComplexManifold E M x vT] := by
      ext k; fin_cases k
      · rfl
      · exact (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I (e v)).trans
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x vT).symm
    have hne : vT ≠ 0 := fun h0 ↦ by
      have hxs : x ∈ (chartAt E x₀).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact (extChartAt 𝓘(ℝ, E) x₀).map_target hz
      have hxb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
        rwa [TangentBundle.trivializationAt_baseSet]
      have hvT_eq : vT = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x (e v) := by
        rw [TangentBundle.symmL_trivializationAt hxs, (extChartAt 𝓘(ℝ, E) x₀).right_inv hz]; rfl
      have h2 := congrArg
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt ℝ x)
        (hvT_eq.symm.trans h0)
      rw [Trivialization.continuousLinearMapAt_symmL _ hxb, map_zero] at h2
      exact hv (e.injective (h2.trans (map_zero e).symm))
    change 0 < τ.val x (fun i ↦ _); rw [hvec]
    simpa [SmoothBundleForm.eval₂_apply] using SmoothTwoForm.tames_iff.mp hτ.tames x vT hne
  have hre : (star v ⬝ᵥ (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ z) *ᵥ v)).re =
      (2 : ℝ)⁻¹ * RoughForm.inChartAt τ.val x₀ z ![e v, Complex.I • e v] := by
    have h := congrArg Complex.re hev
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re] at h; linarith
  have him : (star v ⬝ᵥ (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ z) *ᵥ v)).im = 0 := by
    have h := congrArg Complex.im hev
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.ofReal_im] at h; linarith
  rw [Complex.lt_def]
  exact ⟨by rw [Complex.zero_re, hre]; positivity, by rw [Complex.zero_im, him]⟩

omit [FiniteDimensional ℂ E] in
/-- In any holomorphic preferred chart at `x₀`, `kahlerHermMat` of `realIDelDelBar E φ` equals
`leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z)))`. -/
theorem kahlerHermMat_inChartAt_realIDelDelBar {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerHermMat e (RoughForm.inChartAt (realIDelDelBar E φ).val x₀ (e y)) =
      leviMat (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y := by
  ext i j
  rw [kahlerHermMat, leviMat_def, realIDelDelBar_inChartAt_eval_I φ x₀ hy,
    realIDelDelBar_inChartAt_eval φ x₀ hy]
  have hsm : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) :=
    ((contMDiffOn_iff_contDiffOn.mp
      (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).of_le (by simp)
  have hL := leviForm_comp_apply hsm (e.toContinuousLinearMap.contDiff (n := 2)).contDiffAt
    (eVec i) (eVec j)
  rw [show (⇑e : (Fin n → ℂ) → E) = ⇑e.toContinuousLinearMap from rfl,
    ContinuousLinearMap.fderiv] at hL
  have hcomp : leviForm (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y (eVec i) (eVec j) =
      leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (e y) (e (eVec i)) (e (eVec j)) := hL
  rw [hcomp]; apply Complex.ext <;> simp

private abbrev kahlerRiem {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
private abbrev kahlerSmooth {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) :=
  Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
omit [FiniteDimensional ℂ E] in
private lemma kahlerRiem_c1 [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
/-- The Riemannian Laplace–Beltrami operator `Δ_τ = div_{g_τ} ∘ grad_{g_τ}` associated to a
Kähler form `τ`. -/
def kahlerLaplacian {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) (f : M → ℝ) (x : M) : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hτ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) f x
/-- The Kähler Laplacian of a constant function vanishes. -/
theorem kahlerLaplacian_const {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (c : ℝ) (x : M) :
    kahlerLaplacian hτ (fun _ ↦ c) x = 0 :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_const 𝓘(ℝ, E) c x
/-- Additivity of `kahlerLaplacian` on `C²` functions. -/
theorem kahlerLaplacian_add {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u v : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 v) (x : M) :
    kahlerLaplacian hτ (u + v) x = kahlerLaplacian hτ u x + kahlerLaplacian hτ v x :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_add 𝓘(ℝ, E) hu hv x
/-- Scaling linearity of `kahlerLaplacian` on `C²` functions. -/
theorem kahlerLaplacian_smul {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (c : ℝ) (x : M) :
    kahlerLaplacian hτ (c • u) x = c * kahlerLaplacian hτ u x :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  laplaceBeltrami_smul 𝓘(ℝ, E) c hu x
/-- A `C²` function with vanishing `kahlerLaplacian` on a compact connected Hausdorff Kähler
manifold is constant. -/
theorem apply_eq_of_kahlerLaplacian_eq_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (hΔ : ∀ x, kahlerLaplacian hτ u x = 0)
    (x y : M) : u x = u y :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  apply_eq_of_laplaceBeltrami_eq_zero (I := 𝓘(ℝ, E)) hu hΔ x y
/-- The integral of `kahlerLaplacian hτ u` against `hτ.kahlerVolMeasure` vanishes for every `C²`
function `u` on a compact Hausdorff Kähler manifold. -/
theorem integral_kahlerLaplacian_eq_zero [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    ∫ x, kahlerLaplacian hτ u x ∂hτ.kahlerVolMeasure = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContinuousRiemannianBundle
      hτ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  have hvol : hτ.kahlerVolMeasure = riemannianVolume 𝓘(ℝ, E) M :=
    hτ.kahlerVolMeasure_eq_riemannianVolume
  rw [hvol]
  exact integral_laplaceBeltrami_eq_zero (I := 𝓘(ℝ, E)) hu (HasCompactSupport.of_compactSpace u)
/-- **Smooth Kähler Poisson solvability.** On a compact connected Hausdorff Kähler manifold
`(M, τ)`, every smooth `τ`-zero-mean function `f` admits a unique smooth `τ`-zero-mean solution `u`
of `kahlerLaplacian hτ u = f`. -/
theorem existsUnique_smooth_kahlerLaplacian_eq [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : ∫ x, f x ∂hτ.kahlerVolMeasure = 0) :
    ∃! u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∫ x, u x ∂hτ.kahlerVolMeasure = 0 ∧ ∀ x, kahlerLaplacian hτ u x = f x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContinuousRiemannianBundle
      hτ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  rw [hτ.kahlerVolMeasure_eq_riemannianVolume] at hf ⊢
  exact existsUnique_smooth_laplaceBeltrami_eq (I := 𝓘(ℝ, E)) f hf

/-! ### Part 3: Exact Kähler Laplacian = `2 Re tr(H_τ⁻¹ leviMat)` -/

/-- On a Kähler manifold, for any `C²` function `f` and tangent vector `u` at `x`,
`Hess_{g_τ} f(u, u) + Hess_{g_τ} f(J u, J u) = 4 Re (leviForm (f ∘ extChartAt⁻¹)(x)(u, u))`. -/
private theorem kahler_hessian_pair_eq_four_mul_re_leviForm {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {f : M → ℝ} {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (u : TangentSpace 𝓘(ℝ, E) x) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
    hessian 𝓘(ℝ, E) f x u u +
        hessian 𝓘(ℝ, E) f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
          (SmoothAlmostComplexStructure.ofComplexManifold E M x u) =
      4 * (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (u : E) (u : E)).re := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  dsimp only
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let nab := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
  have hHerm : J.IsRiemannianHermitian := fun y v w ↦ by
    change hτ.toContMDiffRiemannianMetric.inner y _ _ = hτ.toContMDiffRiemannianMetric.inner y v w
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hτ.invariant y v _
  have hK : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm,
      show J.fundamentalTwoForm = τ from SmoothBundleForm.ext_eval₂ fun y v w ↦ by
        rw [hHerm.fundamentalTwoForm_eval₂_eq]
        change hτ.toContMDiffRiemannianMetric.inner y _ w = τ.eval₂ y v w
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
        exact SmoothTwoForm.invariant_iff.mp hτ.invariant y v w]
    exact hτ
  set X : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E u
  set Y : (y : M) → TangentSpace 𝓘(ℝ, E) y := FiberBundle.extend E (J x u)
  have hchart_id : fderiv ℝ ((chartAt E x) ∘ (chartAt E x).symm) (chartAt E x x) =
      ContinuousLinearMap.id ℝ E := by
    have hev : ((chartAt E x) ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id :=
      Filter.eventually_of_mem ((chartAt E x).open_target.mem_nhds
        ((chartAt E x).map_source (mem_chart_source E x))) fun w hw ↦ (chartAt E x).right_inv hw
    rw [hev.fderiv_eq, fderiv_id]
  have hExt (v : TangentSpace 𝓘(ℝ, E) x) : FiberBundle.extend E v =
      fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y v := by
    funext y
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x ⟨x, v⟩).2) = _
    simp [TangentBundle.trivializationAt_apply, hchart_id]; rfl
  have hY_eq_JX : Y =ᶠ[𝓝 x] fun y ↦ J y (X y) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds
      (mem_extChartAt_source x)] with y hy
    have hy' : y ∈ (chartAt E x).source := by rwa [extChartAt_source] at hy
    have hyb : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    simp only [X, Y, hExt]
    let uE : E := u; let JuE : E := J x u
    have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y uE =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y uE :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply hyb uE).symm
    have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y JuE =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y JuE :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL_apply hyb JuE).symm
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y JuE =
      J y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symm y uE)
    rw [h1, h2, TangentBundle.symmL_trivializationAt hy',
      show JuE = Complex.I • uE from
        SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u]
    exact (mfderivWithin_extChartAt_symm_smul (x := x) ℝ (𝕜' := ℂ)
      ((extChartAt 𝓘(ℝ, E) x).map_source hy) Complex.I uE).trans
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).symm
  have hX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% X) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% Y) x :=
    FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E (J x u)
  have hbr : mlieBracket 𝓘(ℝ, E) X Y x = 0 := by
    simp only [X, Y, hExt]
    exact mlieBracket_symm_trivializationAt (I := 𝓘(ℝ, E)) x (mem_extChartAt_source x) u (J x u)
  have hnabY (v : TangentSpace 𝓘(ℝ, E) x) : nab Y x v = J x (nab X x v) := by
    have h1 : nab Y x = nab (fun y ↦ J y (X y)) x :=
      nab.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY_md
        (J.mdifferentiableAt_apply hX_md) univ_mem hY_eq_JX
    have hh := nab.hom_apply nab (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)) hX_md v
    rw [hK.leviCivita_hom_eq_zero x v (X x)] at hh
    rw [h1]; exact sub_eq_zero.mp hh.symm
  have htor : nab Y x u - nab X x (J x u) = 0 := by
    have ht : nab.IsTorsionFree :=
      (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero nab).mpr
        (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
    simpa only [X, Y, FiberBundle.extend_apply_self, hbr] using
      (CovariantDerivative.isTorsionFree_iff nab).mp ht hX_md hY_md
  have hsum_zero : nab X x u + nab Y x (J x u) = 0 := by
    have h1 := congrArg (J.toEndomorphism x) htor
    rw [map_sub, map_zero] at h1
    change J x (nab Y x u) - J x (nab X x (J x u)) = 0 at h1
    rw [hnabY u, J.apply_apply, ← hnabY (J x u)] at h1
    exact neg_eq_zero.mp (by rw [← h1]; abel)
  rw [hessian_eq_criticalHessian_sub hf BoundarylessManifold.isInteriorPoint u u,
    hessian_eq_criticalHessian_sub hf BoundarylessManifold.isInteriorPoint (J x u) (J x u)]
  have hcorr : mvfderiv 𝓘(ℝ, E) f x (nab X x u) + mvfderiv 𝓘(ℝ, E) f x (nab Y x (J x u)) = 0 := by
    rw [← map_add, hsum_zero, map_zero]
  let uE : E := u
  have hcrit1 : criticalHessian 𝓘(ℝ, E) f x u u =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x) uE uE :=
    (fderiv_fderiv_comp_chartAt_symm uE uE).symm
  have hcrit2 : criticalHessian 𝓘(ℝ, E) f x (J x u) (J x u) =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x)
        (Complex.I • uE) (Complex.I • uE) := by
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u]
    exact (fderiv_fderiv_comp_chartAt_symm (Complex.I • uE) (Complex.I • uE)).symm
  have hre : (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) uE uE).re =
      (fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x) uE uE +
        fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x)
          (Complex.I • uE) (Complex.I • uE)) / 4 := re_leviForm_apply ..
  change criticalHessian 𝓘(ℝ, E) f x u u - mvfderiv 𝓘(ℝ, E) f x (nab X x u) +
      (criticalHessian 𝓘(ℝ, E) f x (J x u) (J x u) - mvfderiv 𝓘(ℝ, E) f x (nab Y x (J x u))) =
      4 * (leviForm (f ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) uE uE).re
  rw [hcrit1, hcrit2, hre]; linarith

/-- **Exact Kähler Laplacian coordinate identity.** For any Kähler form `τ`, complex frame
`e : (Fin n → ℂ) ≃L[ℂ] E`, `C²` function `u : M → ℝ`, and chart `x₀`, at every point
`x = (extChartAt 𝓘(ℂ, E) x₀).symm (e y)` with `e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target`:
`kahlerLaplacian hτ u x = 2 * ((H_τ(y))⁻¹ * leviMat (u ∘ chart⁻¹ ∘ e) y).trace.re`. -/
theorem kahlerLaplacian_eq_two_mul_trace_leviMat {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) (x₀ : M) {y : Fin n → ℂ}
    (hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerLaplacian hτ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e y)) =
      2 * ((kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)))⁻¹ *
        leviMat (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y).trace.re := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ := kahlerRiem hτ; let _ := kahlerSmooth hτ; let _ := kahlerRiem_c1 (E := E) (M := M)
  set x : M := (extChartAt 𝓘(ℂ, E) x₀).symm (e y)
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hτ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hτ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hnC : Module.finrank ℂ E = n := by
    simpa [Module.finrank_fin_fun] using e.toLinearEquiv.finrank_eq.symm
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    have h2' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hnC)
    omega
  let bC : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr hfinC)
  let vPair : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun p ↦
    match p.2 with | 0 => bC p.1 | 1 => J x (bC p.1)
  have hinner_00 (i j : Fin n) : inner ℝ (bC i) (bC j) = if i = j then 1 else 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (bC i) (bC j) = _
    rw [← kahlerTangentInnerProductSpace_re_inner hτ x]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [ite_eq_right h, bC.orthonormal.2 h]; simp
  have hinner_01 (i j : Fin n) : inner ℝ (bC i) (J x (bC j)) = 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) = 0
    rw [← kahlerTangentInnerProductSpace_re_inner hτ x,
      ← kahlerTangentInnerProductSpace_I_smul hτ x, inner_smul_right]
    by_cases h : i = j
    · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
    · rw [bC.orthonormal.2 h]; simp
  have hinner_11 (i j : Fin n) : inner ℝ (J x (bC i)) (J x (bC j)) = if i = j then 1 else 0 := by
    change hτ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (J x (bC j)) = _
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
      SmoothTwoForm.invariant_iff.mp hτ.invariant x (bC i) _,
      ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ]
    exact hinner_00 i j
  have horthPair : Orthonormal ℝ vPair := by
    rw [orthonormal_iff_ite]; rintro ⟨i, a⟩ ⟨j, b⟩
    fin_cases a <;> fin_cases b
    · simpa [vPair] using hinner_00 i j
    · simpa [vPair] using hinner_01 i j
    · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
        Fin.zero_ne_one.symm, and_false, ↓reduceIte]
      rw [real_inner_comm]; exact hinner_01 j i
    · simpa [vPair] using hinner_11 i j
  have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    have hnR : Module.finrank ℝ E = 2 * n :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hnC)
    simp [hnR, mul_comm]
  let bPair : OrthonormalBasis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (Module.Basis.mk horthPair.linearIndependent
      (Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card horthPair.linearIndependent).trans hcard)).ge).toOrthonormalBasis
      (by simpa using horthPair)
  have hΔ_sum : kahlerLaplacian hτ u x = 4 * ∑ k : Fin n,
      (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (bC k : E) (bC k : E)).re := by
    change laplaceBeltrami 𝓘(ℝ, E) u x = _
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x bPair, Fintype.sum_prod_type]
    have hterm (k : Fin n) : hessian 𝓘(ℝ, E) u x (bPair (k, 0)) (bPair (k, 0)) +
        hessian 𝓘(ℝ, E) u x (bPair (k, 1)) (bPair (k, 1)) = 4 *
          (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
            (bC k : E) (bC k : E)).re := by
      simp only [bPair, Module.Basis.coe_toOrthonormalBasis, Module.Basis.coe_mk, vPair]
      exact kahler_hessian_pair_eq_four_mul_re_leviForm hτ (hu x) (bC k)
    simp_rw [Fin.sum_univ_two, hterm]; rw [Finset.mul_sum]
  have hx_s0 : x ∈ (extChartAt 𝓘(ℂ, E) x₀).source := (extChartAt 𝓘(ℂ, E) x₀).map_target hy
  set dΦ : E →L[ℂ] E :=
    fderiv ℂ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
  have hΦ_diff : ContDiffAt ℂ 2 ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)
      (extChartAt 𝓘(ℂ, E) x x) := by
    have hx_c0 : x ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hx_s0
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x₀)
        ((extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x x)) := by
      simpa [extChartAt_to_inv] using contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) hx_c0
    have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    exact (contMDiffAt_iff_contDiffAt.mp (h1.comp (extChartAt 𝓘(ℂ, E) x x) h2)).of_le (by simp)
  set Q : Matrix (Fin n) (Fin n) ℂ := fun i k ↦ e.symm (dΦ (bC k : E)) i
  have hτ_inv_y := inChartAt_kahler_invariant hτ x₀ hy
  have hopen_x : IsOpen ((extChartAt 𝓘(ℂ, E) x).target ∩
      (extChartAt 𝓘(ℂ, E) x).symm ⁻¹' (extChartAt 𝓘(ℂ, E) x₀).source) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (isOpen_extChartAt_source x₀)
  have hd_inv (v : E) :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y) (dΦ v) =
        v := by
    have hmd_symm : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) (e y) := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x₀) hy
    have hcomp_id : (((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘
        ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
        id := Filter.eventually_of_mem (hopen_x.mem_nhds ⟨mem_extChartAt_target x,
          by simpa [mem_preimage] using hx_s0⟩) fun w hw ↦ by
      simp only [Function.comp_apply, id_eq]
      have h1 : (extChartAt 𝓘(ℝ, E) x₀).symm ((extChartAt 𝓘(ℝ, E) x₀)
          ((extChartAt 𝓘(ℝ, E) x).symm w)) = (extChartAt 𝓘(ℝ, E) x).symm w :=
        (extChartAt 𝓘(ℂ, E) x₀).left_inv hw.2
      rw [h1]; exact (extChartAt 𝓘(ℂ, E) x).right_inv hw.1
    have hval_pt : ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) = e y := by
      simp only [Function.comp_apply, extChartAt_to_inv]
      exact (extChartAt 𝓘(ℂ, E) x₀).right_inv hy
    have hΨ_diff : DifferentiableAt ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (e y) := by
      have hopenΨ : IsOpen ((extChartAt 𝓘(ℝ, E) x₀).target ∩
          (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x).source) :=
        (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
          (isOpen_extChartAt_source x)
      have hcmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
          ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
          ((extChartAt 𝓘(ℝ, E) x₀).target ∩
            (extChartAt 𝓘(ℝ, E) x₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x).source) :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).mono inter_subset_left)
          (fun _ hw ↦ by simpa [extChartAt_source] using hw.2)
      have hx_s : (extChartAt 𝓘(ℝ, E) x₀).symm (e y) ∈ (extChartAt 𝓘(ℝ, E) x).source :=
        mem_extChartAt_source x
      exact ((contMDiffOn_iff_contDiffOn.mp hcmd).contDiffAt
        (hopenΨ.mem_nhds ⟨hy, hx_s⟩)).differentiableAt (by simp)
    have hΦ_diffR : DifferentiableAt ℝ ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) := (hΦ_diff.restrict_scalars ℝ).differentiableAt (by simp)
    have hfd_R : fderiv ℝ ((extChartAt 𝓘(ℝ, E) x₀) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x x) = dΦ.restrictScalars ℝ :=
      ((hΦ_diff.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
    have hch := fderiv_comp (extChartAt 𝓘(ℝ, E) x x) (hval_pt.symm ▸ hΨ_diff) hΦ_diffR
    rw [hcomp_id.fderiv_eq, fderiv_id, hval_pt, hfd_R] at hch
    have hpt : fderiv ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (e y) (dΦ v) =
        v := by simpa using congrArg (fun L : E →L[ℝ] E ↦ L v) hch.symm
    have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y) =
        fderiv ℝ ((extChartAt 𝓘(ℝ, E) x) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (e y) := by
      classical
      rw [mfderivWithin, ite_eq_left_iff.mpr (fun h ↦ (h hmd_symm).elim)]
      simp only [ModelWithCorners.Boundaryless.range_eq_univ, preimage_univ, univ_inter,
        fderivWithin_univ, writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, Function.comp_id, id_eq]; rfl
    exact congr($hmf (dΦ v)).trans hpt
  have hQHQ : Qᴴ * kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)) * Q =
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext j k
    have hmul : (Qᴴ * kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)) * Q) j k =
        star (Q *ᵥ eVec j) ⬝ᵥ
          (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)) *ᵥ (Q *ᵥ eVec k)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, eVec_def, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hQe (m : Fin n) : e (Q *ᵥ eVec m) = dΦ (bC m : E) := by
      rw [show Q *ᵥ eVec m = e.symm (dΦ (bC m : E)) by
        ext p; simp [Matrix.mulVec, dotProduct, Q, Pi.single_apply], e.apply_symm_apply]
    have hev := kahlerHermMat_eval e hτ_inv_y (Q *ᵥ eVec j) (Q *ᵥ eVec k)
    rw [hQe j, hQe k] at hev
    have hpull1 : RoughForm.inChartAt τ.val x₀ (e y) ![dΦ (bC j : E), Complex.I • dΦ (bC k : E)] =
        τ.val x ![bC j, J x (bC k)] := by
      rw [RoughForm.inChartAt_apply]; change τ.val x (fun r ↦ _) = _
      congr 1; ext r; fin_cases r
      · exact hd_inv (bC j : E)
      · let bk : E := bC k
        rw [show dΦ (bC k : E) = dΦ bk from rfl, ← map_smul dΦ Complex.I bk]
        exact (hd_inv (Complex.I • bk)).trans
          (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (bC k)).symm
    have hpull2 : RoughForm.inChartAt τ.val x₀ (e y) ![dΦ (bC j : E), dΦ (bC k : E)] =
        τ.val x ![bC j, bC k] := by
      rw [RoughForm.inChartAt_apply]; change τ.val x (fun r ↦ _) = _
      congr 1; ext r; fin_cases r <;> exact hd_inv _
    have hτ1 : τ.val x ![bC j, J x (bC k)] = if j = k then 1 else 0 := by
      rw [show τ.val x ![bC j, J x (bC k)] = hτ.toContMDiffRiemannianMetric.inner x (bC j) (bC k) by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
          SmoothBundleForm.eval₂_apply]]; exact hinner_00 j k
    have hτ2 : τ.val x ![bC j, bC k] = 0 := by
      rw [show τ.val x ![bC j, bC k] =
          -hτ.toContMDiffRiemannianMetric.inner x (bC j) (J x (bC k)) by
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ, J.apply_apply,
          SmoothBundleForm.eval₂_neg_right, neg_neg, SmoothBundleForm.eval₂_apply],
        show hτ.toContMDiffRiemannianMetric.inner x (bC j) (J x (bC k)) = 0 from hinner_01 j k,
        neg_zero]
    rw [hpull1, hpull2, hτ1, hτ2, Complex.ofReal_zero, mul_zero, add_zero] at hev
    rw [hmul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h2 := congrArg ((2 : ℂ)⁻¹ * ·) hev
    simp only [← mul_assoc, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_mul] at h2
    rw [h2]; split_ifs <;> simp
  have hH_inv : (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)))⁻¹ = (2 : ℂ) • (Q * Qᴴ) := by
    have hdetQ : Q.det ≠ 0 := fun h0 ↦ by
      have h1 := congrArg Matrix.det hQHQ
      simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, h0,
        mul_zero] at h1
      exact (pow_ne_zero n (inv_ne_zero (two_ne_zero (α := ℂ)))) h1.symm
    have hQHu : IsUnit Qᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdetQ)
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Qᴴ * (kahlerHermMat e (RoughForm.inChartAt τ.val x₀ (e y)) * ((2 : ℂ) • (Q * Qᴴ))) =
        Qᴴ := by
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hQHQ, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, mul_inv_cancel₀ (two_ne_zero (α := ℂ)), one_smul]
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQHu] using congrArg ((Qᴴ)⁻¹ * ·) h1
  rw [hH_inv, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm Q]
  set Lmat := leviMat (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y
  have hdiag (k : Fin n) : ((Qᴴ * Lmat * Q) k k).re =
      (leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x)
        (bC k : E) (bC k : E)).re := by
    have hu_c2 : ContDiffAt ℝ 2 (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y :=
      ((contMDiffOn_iff_contDiffOn.mp
        (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).comp y
        ((e.toContinuousLinearMap.contDiff (n := 2)).restrict_scalars ℝ).contDiffAt
    have hcomp_eq : (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
        (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) ∘
          (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)) :=
      Filter.eventually_of_mem (hopen_x.mem_nhds ⟨mem_extChartAt_target x,
        by simpa [mem_preimage] using hx_s0⟩) fun w hw ↦ by
        simp only [Function.comp_apply, e.apply_symm_apply, (extChartAt 𝓘(ℂ, E) x₀).left_inv hw.2]
    have hpt_e : (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) = y := by
      simp only [Function.comp_apply, extChartAt_to_inv]
      rw [show (extChartAt 𝓘(ℂ, E) x₀) x = e y from (extChartAt 𝓘(ℂ, E) x₀).right_inv hy,
        e.symm_apply_apply]
    have hlevi_congr :
        leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) (bC k : E) (bC k : E) =
        leviForm ((fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) ∘
          (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm)))
          (extChartAt 𝓘(ℂ, E) x x) (bC k : E) (bC k : E) := by
      have hfd2 := (hcomp_eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ); simp only [leviForm_def, hfd2]
    have hmap_cd : ContDiffAt ℂ 2 (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) :=
      (e.symm.toContinuousLinearMap.contDiff (n := 2)).contDiffAt.comp _ hΦ_diff
    have hch := leviForm_comp_apply (hpt_e.symm ▸ hu_c2) hmap_cd (bC k : E) (bC k : E)
    have hfd_map : fderiv ℂ (e.symm ∘ ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) (bC k : E) = Q *ᵥ eVec k := by
      let bk : E := bC k
      change fderiv ℂ (⇑e.symm.toContinuousLinearMap ∘
        ((extChartAt 𝓘(ℂ, E) x₀) ∘ (extChartAt 𝓘(ℂ, E) x).symm))
        (extChartAt 𝓘(ℂ, E) x x) bk = Q *ᵥ eVec k
      rw [fderiv_comp _ e.symm.toContinuousLinearMap.differentiableAt
        (hΦ_diff.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.fderiv]
      ext p; simp [Matrix.mulVec, dotProduct, Q, dΦ, bk, Pi.single_apply]
    rw [hlevi_congr, hch, hpt_e, hfd_map]
    set v := Q *ᵥ eVec k
    have hquad : leviForm (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e z))) y v v =
        (Qᴴ * Lmat * Q) k k := by
      conv_lhs => rw [show v = ∑ i : Fin n, v i • eVec i by
        ext p; simp [Finset.sum_apply, eVec_def, Pi.single_apply]]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
        RingHom.id_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Lmat,
        leviMat_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show v i = Q i k by simp [v], show v j = Q j k by simp [v]]; ring
    rw [hquad]
  rw [hΔ_sum]
  simp only [Matrix.trace, Matrix.diag, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.re_sum]
  simp_rw [hdiag]; ring

end KahlerLaplacian

end TauCeti

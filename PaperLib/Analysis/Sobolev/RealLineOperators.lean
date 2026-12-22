/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLineH2

/-!
# First-Order Constant-Coefficient Operators on `H¹(ℝ)`

Hilbert-space theory of the constant-coefficient first-order differential operators
`D₊ = d/dx + I` and `D₋ = d/dx - I` on the whole-line Sobolev space
`H¹(ℝ) = TauCeti.W1p (volume : Measure ℝ) ⊤ 2`:

1. **First-order operators**: `realLineAddDerivL` (`u ↦ u' + u`) and `realLineSubDerivL`
   (`u ↦ u' - u`) from `H¹(ℝ)` to `L²(ℝ)`.
2. **Hilbert isometries**: `inner_h1DerivL_h1ValueL_self` (`⟪u', u⟫_{L²} = 0`),
   `norm_realLineAddDerivL`, and `norm_realLineSubDerivL` (`‖D_± u‖_{L²} = ‖u‖_{H¹}`).
3. **Orthogonal complement and isometric equivalences**: `(range D_±)ᗮ = ⊥`, surjectivity, and
   bundled linear isometric equivalences `realLineAddDerivEquiv` and `realLineSubDerivEquiv`
   (`H¹(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)`), plus smooth `C¹` Sobolev constructor `h1OfContDiff`.

## Main declarations

* `RealLineSobolev.h1OfContDiff`, `RealLineSobolev.h1ValueL_h1OfContDiff_ae`,
  `RealLineSobolev.h1DerivL_h1OfContDiff_ae`
* `RealLineSobolev.realLineAddDerivL`, `RealLineSobolev.realLineSubDerivL`,
  `RealLineSobolev.inner_h1DerivL_h1ValueL_self`, `RealLineSobolev.norm_realLineAddDerivL`,
  `RealLineSobolev.norm_realLineSubDerivL`, `RealLineSobolev.realLineAddDerivL_injective`,
  `RealLineSobolev.realLineSubDerivL_injective`
* `RealLineSobolev.orthogonal_range_realLineAddDerivL`,
  `RealLineSobolev.orthogonal_range_realLineSubDerivL`,
  `RealLineSobolev.surjective_realLineAddDerivL`, `RealLineSobolev.surjective_realLineSubDerivL`,
  `RealLineSobolev.realLineAddDerivEquiv`, `RealLineSobolev.realLineSubDerivEquiv`

## References

* Urs Frauenfelder, *V-shaped action functional with delay*, arXiv:2206.06735 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace RealLineSobolev

local instance instFactOneLeTwoRealLineOperators : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private lemma restrict_top_volume_eq :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma h1ValueL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) :=
  (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono fun x hx ↦ by
    rw [coeFn_h1ValueL, hx]

private lemma h1DerivL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) :=
  (W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ).mono
    fun x hx ↦ by
    rw [coeFn_h1DerivL, hx, gradient_eq_deriv']

/-- Construct an element of `H¹(ℝ)` from a `C¹` function `g` with `g, deriv g ∈ L²(ℝ)`. -/
def h1OfContDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    W1p (volume : Measure ℝ) ⊤ 2 :=
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  W1p.mk (hg0'.toLp g) (hg1'.toLp (deriv g)) <| by
    have hw := hasWeakFDerivOn_of_differentiableOn (μ := (volume : Measure ℝ)) (Ω := ⊤)
      ((hg.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      (fun x _ ↦ hg.differentiable one_ne_zero x)
    refine (hw.congr_ae hg0'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1'.coeFn_toLp] with x hx
    rw [hx]; ext; simp

/-- The value representative of `h1OfContDiff hg hg0 hg1` agrees almost everywhere with `g`. -/
theorem h1ValueL_h1OfContDiff_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1ValueL (h1OfContDiff hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] g := by
  have hg0' : MemLp g 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg0'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1ValueL, h1OfContDiff, W1p.value_mk]; exact hx

/-- Applying `h1OfContDiff` to the zero function yields `0 : H¹(ℝ)`. -/
@[simp, grind =] theorem h1OfContDiff_zero :
    h1OfContDiff (contDiff_zero_fun : ContDiff ℝ 1 (0 : ℝ → ℝ)) MemLp.zero
      (by simp) = 0 := by
  apply h1ValueL_injective
  rw [map_zero]
  apply Lp.ext
  exact (h1ValueL_h1OfContDiff_ae _ _ _).trans (Lp.coeFn_zero ℝ 2 volume).symm

/-- The weak derivative representative of `h1OfContDiff hg hg0 hg1` agrees almost everywhere with
`deriv g`. -/
theorem h1DerivL_h1OfContDiff_ae {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : MemLp g 2 (volume : Measure ℝ)) (hg1 : MemLp (deriv g) 2 (volume : Measure ℝ)) :
    (h1DerivL (h1OfContDiff hg hg0 hg1) : ℝ → ℝ) =ᵐ[volume] deriv g := by
  have hg1' : MemLp (deriv g) 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rwa [restrict_top_volume_eq]
  filter_upwards [hg1'.coeFn_toLp.filter_mono (ae_mono restrict_top_volume_eq.ge)] with x hx
  rw [coeFn_h1DerivL, h1OfContDiff, W1p.gradient_mk]; exact hx

/-- First-order constant-coefficient differential operator `u ↦ u' + u` from `H¹(ℝ)` to
`L²(ℝ)`. -/
def realLineAddDerivL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1DerivL + h1ValueL

/-- Definitional formula for `realLineAddDerivL`. -/
theorem realLineAddDerivL_def : realLineAddDerivL = h1DerivL + h1ValueL := (rfl)

@[grind =] theorem realLineAddDerivL_apply (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivL u = h1DerivL u + h1ValueL u := (rfl)

/-- First-order constant-coefficient differential operator `u ↦ u' - u` from `H¹(ℝ)` to
`L²(ℝ)`. -/
def realLineSubDerivL : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  h1DerivL - h1ValueL

/-- Definitional formula for `realLineSubDerivL`. -/
theorem realLineSubDerivL_def : realLineSubDerivL = h1DerivL - h1ValueL := (rfl)

@[grind =] theorem realLineSubDerivL_apply (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivL u = h1DerivL u - h1ValueL u := (rfl)

/-- Skew-symmetry of differentiation implies `⟪u', u⟫_{L²} = 0` for every `u ∈ H¹(ℝ)`. -/
theorem inner_h1DerivL_h1ValueL_self (u : W1p (volume : Measure ℝ) ⊤ 2) :
    inner ℝ (h1DerivL u) (h1ValueL u) = 0 := by
  have hc := real_inner_comm (h1DerivL u) (h1ValueL u)
  linarith [inner_h1DerivL_eq_neg_inner u u, hc]

/-- Exact Hilbert isometry identity `‖u' + u‖_{L²} = ‖u‖_{H¹}` on `H¹(ℝ)`. -/
theorem norm_realLineAddDerivL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖realLineAddDerivL u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [realLineAddDerivL_apply, norm_add_sq_real, inner_h1DerivL_h1ValueL_self, mul_zero, add_zero,
    add_comm, ← norm_sq_h1_eq]

/-- Exact Hilbert isometry identity `‖u' - u‖_{L²} = ‖u‖_{H¹}` on `H¹(ℝ)`. -/
theorem norm_realLineSubDerivL (u : W1p (volume : Measure ℝ) ⊤ 2) :
    ‖realLineSubDerivL u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [realLineSubDerivL_apply, norm_sub_sq_real, inner_h1DerivL_h1ValueL_self, mul_zero, sub_zero,
    add_comm, ← norm_sq_h1_eq]

/-- Injectivity of `realLineAddDerivL`. -/
theorem realLineAddDerivL_injective : Function.Injective realLineAddDerivL :=
  AddMonoidHomClass.isometry_of_norm realLineAddDerivL norm_realLineAddDerivL |>.injective

/-- Injectivity of `realLineSubDerivL`. -/
theorem realLineSubDerivL_injective : Function.Injective realLineSubDerivL :=
  AddMonoidHomClass.isometry_of_norm realLineSubDerivL norm_realLineSubDerivL |>.injective

private lemma exists_h1_of_ortho_testFunction (σ : ℝ) (g : Lp ℝ 2 (volume : Measure ℝ))
    (hg : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      inner ℝ (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) +
        σ • h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) g = 0) :
    ∃ u : W1p (volume : Measure ℝ) ⊤ 2, h1ValueL u = g ∧ h1DerivL u = σ • g := by
  let e := castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) restrict_top_volume_eq
  have hg_loc : LocallyIntegrableOn (g : ℝ → ℝ) (⊤ : Opens ℝ) (volume : Measure ℝ) :=
    ((Lp.memLp g).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hsg_loc : LocallyIntegrableOn ((σ • g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ)
      (⊤ : Opens ℝ) (volume : Measure ℝ) :=
    ((Lp.memLp (σ • g)).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hline : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (g : ℝ → ℝ)
      ((σ • g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hg_loc, hsg_loc, fun φ ↦ ?_⟩
    have hu := hg φ
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, L2.inner_def, L2.inner_def] at hu
    have h1 : ∫ x, inner ℝ (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) (g x) =
        ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • g x :=
      integral_congr_ae ((h1DerivL_ofTestFunction_ae φ).mono fun x hx ↦ by
        dsimp only
        rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          fderiv_apply_one_eq_deriv, RCLike.inner_apply, conj_trivial, hx, smul_eq_mul, mul_comm])
    have h2 : ∫ x, inner ℝ (h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) x) (g x) =
        ∫ x, (φ : ℝ → ℝ) x * g x :=
      integral_congr_ae ((h1ValueL_ofTestFunction_ae φ).mono fun x hx ↦ by
        simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])
    have h3 : ∫ x, (φ : ℝ → ℝ) x • (σ • g : Lp ℝ 2 (volume : Measure ℝ)) x =
        σ * ∫ x, (φ : ℝ → ℝ) x * g x := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae ((Lp.coeFn_smul σ g).mono fun x hx ↦ ?_)
      simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, h2] at hu; rw [h3]; linarith
  have hfderiv : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (e.symm g)
      (fun x ↦ innerSL ℝ ((e.symm (σ • g)) x)) := by
    refine hasWeakFDerivOn_iff.mpr fun t ↦ ?_
    have hs : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (g : ℝ → ℝ)
        (t • ((σ • g : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ)) t := by
      simpa only [smul_eq_mul, mul_one] using hline.smul_direction t
    refine (hs.congr_ae ?_).congr_ae_deriv ?_
    · exact Eventually.of_forall fun x ↦ by dsimp only [e]; rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ]
    · exact Eventually.of_forall fun x ↦ by
        dsimp only [e]; rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ]
        simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
          conj_trivial]
  refine ⟨W1p.mk (e.symm g) (e.symm (σ • g)) hfderiv, ?_, ?_⟩
  · rw [h1ValueL_def, comp_apply, W1p.value_mk]; exact e.apply_symm_apply g
  · rw [h1DerivL_def, comp_apply, W1p.gradient_mk]
    exact e.apply_symm_apply (σ • g)

/-- Orthogonal complement of the range of `realLineAddDerivL` is trivial (`(range D₊)ᗮ = ⊥`). -/
theorem orthogonal_range_realLineAddDerivL :
    (LinearMap.range (realLineAddDerivL :
      W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      inner ℝ (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) +
        (1 : ℝ) • h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) g = 0 := fun φ ↦ by
    have hmem : realLineAddDerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) ∈
        LinearMap.range (realLineAddDerivL :
          W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :=
      ⟨W1p.ofTestFunctionₗ volume ⊤ 2 φ, rfl⟩
    simpa only [one_smul, realLineAddDerivL_apply] using
      (Submodule.mem_orthogonal _ g).mp hg _ hmem
  obtain ⟨u, hu1, hu2⟩ := exists_h1_of_ortho_testFunction 1 g htest
  rw [one_smul] at hu2
  have hsq : ‖g‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [← hu2]
    rw [← hu1, inner_h1DerivL_h1ValueL_self u]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Orthogonal complement of the range of `realLineSubDerivL` is trivial (`(range D₋)ᗮ = ⊥`). -/
theorem orthogonal_range_realLineSubDerivL :
    (LinearMap.range (realLineSubDerivL :
      W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      inner ℝ (h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) +
        (-1 : ℝ) • h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) g = 0 := fun φ ↦ by
    have hmem : realLineSubDerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) ∈
        LinearMap.range (realLineSubDerivL :
          W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :=
      ⟨W1p.ofTestFunctionₗ volume ⊤ 2 φ, rfl⟩
    simpa only [neg_one_smul, ← sub_eq_add_neg, realLineSubDerivL_apply] using
      (Submodule.mem_orthogonal _ g).mp hg _ hmem
  obtain ⟨u, hu1, hu2⟩ := exists_h1_of_ortho_testFunction (-1) g htest
  rw [neg_one_smul] at hu2
  have hsq : ‖g‖ ^ 2 = 0 := by
    have h0 := inner_h1DerivL_h1ValueL_self u
    rw [hu2, hu1, inner_neg_left, real_inner_self_eq_norm_sq, neg_eq_zero] at h0; exact h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma surjective_of_isometry_orthogonal_eq_bot
    (T : W1p (volume : Measure ℝ) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hnorm : ∀ u, ‖T u‖ = ‖u‖)
    (hortho : (LinearMap.range (T :
      W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)))ᗮ = ⊥) :
    Function.Surjective T := by
  have hisom : Isometry T := AddMonoidHomClass.isometry_of_norm T hnorm
  let K := LinearMap.range (T : W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ))
  have hclosed : IsClosed (K : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    simpa [K, LinearMap.coe_range] using hisom.antilipschitzWith.isClosed_range T.uniformContinuous
  have htop : K = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff, hortho]
  intro y
  have hy : y ∈ K := htop ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

/-- Surjectivity of `realLineAddDerivL : H¹(ℝ) → L²(ℝ)`. -/
theorem surjective_realLineAddDerivL : Function.Surjective realLineAddDerivL :=
  surjective_of_isometry_orthogonal_eq_bot realLineAddDerivL norm_realLineAddDerivL
    orthogonal_range_realLineAddDerivL

/-- Surjectivity of `realLineSubDerivL : H¹(ℝ) → L²(ℝ)`. -/
theorem surjective_realLineSubDerivL : Function.Surjective realLineSubDerivL :=
  surjective_of_isometry_orthogonal_eq_bot realLineSubDerivL norm_realLineSubDerivL
    orthogonal_range_realLineSubDerivL

/-- Bundled Hilbert isometric isomorphism `u ↦ u' + u : H¹(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)`. -/
def realLineAddDerivEquiv :
    W1p (volume : Measure ℝ) ⊤ 2 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := realLineAddDerivL.toLinearMap, norm_map' := norm_realLineAddDerivL }
    surjective_realLineAddDerivL

/-- Bundled Hilbert isometric isomorphism `u ↦ u' - u : H¹(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)`. -/
def realLineSubDerivEquiv :
    W1p (volume : Measure ℝ) ⊤ 2 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := realLineSubDerivL.toLinearMap, norm_map' := norm_realLineSubDerivL }
    surjective_realLineSubDerivL

@[simp] theorem realLineAddDerivEquiv_toContinuousLinearMap :
    realLineAddDerivEquiv.toLinearIsometry.toContinuousLinearMap = realLineAddDerivL :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp] theorem realLineSubDerivEquiv_toContinuousLinearMap :
    realLineSubDerivEquiv.toLinearIsometry.toContinuousLinearMap = realLineSubDerivL :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[grind =] theorem realLineAddDerivEquiv_eq_realLineAddDerivL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivEquiv u = realLineAddDerivL u := (rfl)

@[grind =] theorem realLineSubDerivEquiv_eq_realLineSubDerivL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivEquiv u = realLineSubDerivL u := (rfl)

@[grind =] theorem realLineAddDerivEquiv_apply (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivEquiv u = h1DerivL u + h1ValueL u := (rfl)

@[grind =] theorem realLineSubDerivEquiv_apply (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivEquiv u = h1DerivL u - h1ValueL u := (rfl)

@[grind =] theorem h1DerivL_add_h1ValueL_realLineAddDerivEquiv_symm
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    h1DerivL (realLineAddDerivEquiv.symm f) + h1ValueL (realLineAddDerivEquiv.symm f) = f := by
  simpa only [realLineAddDerivEquiv_apply] using realLineAddDerivEquiv.apply_symm_apply f

@[grind =] theorem h1DerivL_sub_h1ValueL_realLineSubDerivEquiv_symm
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    h1DerivL (realLineSubDerivEquiv.symm f) - h1ValueL (realLineSubDerivEquiv.symm f) = f := by
  simpa only [realLineSubDerivEquiv_apply] using realLineSubDerivEquiv.apply_symm_apply f

@[grind =] theorem realLineAddDerivL_realLineAddDerivEquiv_symm
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realLineAddDerivL (realLineAddDerivEquiv.symm f) = f :=
  h1DerivL_add_h1ValueL_realLineAddDerivEquiv_symm f

@[grind =] theorem realLineSubDerivL_realLineSubDerivEquiv_symm
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realLineSubDerivL (realLineSubDerivEquiv.symm f) = f :=
  h1DerivL_sub_h1ValueL_realLineSubDerivEquiv_symm f

@[grind =] theorem realLineAddDerivEquiv_symm_h1DerivL_add_h1ValueL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivEquiv.symm (h1DerivL u + h1ValueL u) = u := by
  simpa only [realLineAddDerivEquiv_apply] using realLineAddDerivEquiv.symm_apply_apply u

@[grind =] theorem realLineSubDerivEquiv_symm_h1DerivL_sub_h1ValueL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivEquiv.symm (h1DerivL u - h1ValueL u) = u := by
  simpa only [realLineSubDerivEquiv_apply] using realLineSubDerivEquiv.symm_apply_apply u

@[grind =] theorem realLineAddDerivEquiv_symm_realLineAddDerivL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivEquiv.symm (realLineAddDerivL u) = u :=
  realLineAddDerivEquiv_symm_h1DerivL_add_h1ValueL u

@[grind =] theorem realLineSubDerivEquiv_symm_realLineSubDerivL
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivEquiv.symm (realLineSubDerivL u) = u :=
  realLineSubDerivEquiv_symm_h1DerivL_sub_h1ValueL u

theorem realLineAddDerivEquiv_symm_apply_eq_iff (f : Lp ℝ 2 (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineAddDerivEquiv.symm f = u ↔ h1DerivL u + h1ValueL u = f :=
  realLineAddDerivEquiv.symm_apply_eq.trans eq_comm

theorem realLineSubDerivEquiv_symm_apply_eq_iff (f : Lp ℝ 2 (volume : Measure ℝ))
    (u : W1p (volume : Measure ℝ) ⊤ 2) :
    realLineSubDerivEquiv.symm f = u ↔ h1DerivL u - h1ValueL u = f :=
  realLineSubDerivEquiv.symm_apply_eq.trans eq_comm

end RealLineSobolev

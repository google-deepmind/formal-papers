module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicComposition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hyperplane Gluing and Seeley Half-Space Extension

Provides `C^K` gluing across closed hyperplanes and Seeley's half-space reflection extending a
smooth function vanishing to order `K` at `t = 0` on `{y_{n-1} ≥ 0}` to a `C^K` function vanishing
for `t ≤ 0`:
* `contDiffOn_if_hyperplane`: `C^K` gluing of two `C^K` functions across `{ℓ x = 0}`.
* `seeleyCoeffs`, `seeleySpaceCLM`, `seeleySpaceEquiv`, `seeleySTEquiv`,
  `seeley_halfSpace_extend_zero`: Vandermonde Seeley reflection and zero-extension across `t = 0`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff NNReal

variable {n : ℕ}

/-! ### Section 1: `C^K` gluing across a hyperplane -/

section HyperplaneGluing

universe u

/-- If two `C^K` functions on an open set `U` have identical `iteratedFDeriv ℝ m` for all `m ≤ K`
along the hyperplane `U ∩ {x | ℓ x = 0}`, then gluing them across `{x | 0 ≤ ℓ x}` yields a `C^K`
function on `U`. -/
theorem contDiffOn_if_hyperplane {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (ℓ : E →L[ℝ] ℝ) {f g : E → F} {K : ℕ}
    (hf : ContDiffOn ℝ K f U) (hg : ContDiffOn ℝ K g U)
    (hmatch : ∀ m ≤ K, ∀ x ∈ U, ℓ x = 0 →
      iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x) :
    ContDiffOn ℝ K (fun x ↦ if 0 ≤ ℓ x then f x else g x) U := by
  induction K generalizing F f g with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    have hcf : ContinuousOn f U := contDiffOn_zero.mp hf
    have hcg : ContinuousOn g U := contDiffOn_zero.mp hg
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy (ℓ x) 0 with hlt | heq | hgt
    · have hev : (fun y ↦ if 0 ≤ ℓ y then f y else g y) =ᶠ[𝓝 x] g := by
        filter_upwards [(ℓ.continuous.continuousAt.eventually (Iio_mem_nhds hlt))] with y hy
        simp only [not_le.mpr hy, ↓reduceIte]
      exact (hcg.continuousAt (hU.mem_nhds hx)).congr hev.symm
    · have hfg : f x = g x := by
        have h0 := congrArg (fun M ↦ M ![]) (hmatch 0 le_rfl x hx heq)
        simpa only [iteratedFDeriv_zero_apply] using h0
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hfε⟩ := Metric.continuousAt_iff.mp (hcf.continuousAt (hU.mem_nhds hx)) ε hε
      obtain ⟨δ₂, hδ₂, hgε⟩ := Metric.continuousAt_iff.mp (hcg.continuousAt (hU.mem_nhds hx)) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      simp only [heq, le_refl, ↓reduceIte]
      split_ifs
      · exact hfε (lt_of_lt_of_le hy (min_le_left _ _))
      · rw [hfg]; exact hgε (lt_of_lt_of_le hy (min_le_right _ _))
    · have hev : (fun y ↦ if 0 ≤ ℓ y then f y else g y) =ᶠ[𝓝 x] f := by
        filter_upwards [(ℓ.continuous.continuousAt.eventually (Ioi_mem_nhds hgt))] with y hy
        simp only [le_of_lt hy, ↓reduceIte]
      exact (hcf.continuousAt (hU.mem_nhds hx)).congr hev.symm
  | succ K ih =>
    have hcast : ((K + 1 : ℕ) : WithTop ℕ∞) = ((K : WithTop ℕ∞) + 1) := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hf hg
    let h : E → F := fun x ↦ if 0 ≤ ℓ x then f x else g x
    let h' : E → E →L[ℝ] F := fun x ↦ if 0 ≤ ℓ x then fderiv ℝ f x else fderiv ℝ g x
    have hderiv : ∀ x ∈ U, HasFDerivAt h (h' x) x := by
      intro x hx
      have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
        (hf.1.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
      have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
        (hg.1.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
      rcases lt_trichotomy (ℓ x) 0 with hlt | heq | hgt
      · have hev : h =ᶠ[𝓝 x] g := by
          filter_upwards [(ℓ.continuous.continuousAt.eventually (Iio_mem_nhds hlt))] with y hy
          simp only [h, not_le.mpr hy, ↓reduceIte]
        have hh' : h' x = fderiv ℝ g x := by simp only [h', not_le.mpr hlt, ↓reduceIte]
        rw [hh']; exact hdg.congr_of_eventuallyEq hev
      · have hfg : f x = g x := by
          have h0 := congrArg (fun M ↦ M ![]) (hmatch 0 (Nat.zero_le _) x hx heq)
          simpa only [iteratedFDeriv_zero_apply] using h0
        have hdfg : fderiv ℝ f x = fderiv ℝ g x := by
          ext v
          have h1 := congrArg (fun M ↦ M ![v]) (hmatch 1 (by omega) x hx heq)
          simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using h1
        have hh' : h' x = fderiv ℝ f x := by simp only [h', heq, le_refl, ↓reduceIte]
        rw [hh', hasFDerivAt_iff_isLittleO]
        rw [hasFDerivAt_iff_isLittleO] at hdf hdg
        rw [Asymptotics.isLittleO_iff] at hdf hdg ⊢
        intro c hc
        filter_upwards [hdf hc, hdg hc] with y hyf hyg
        simp only [h, heq, le_refl, ↓reduceIte]
        split_ifs
        · exact hyf
        · rwa [hfg, hdfg]
      · have hev : h =ᶠ[𝓝 x] f := by
          filter_upwards [(ℓ.continuous.continuousAt.eventually (Ioi_mem_nhds hgt))] with y hy
          simp only [h, le_of_lt hy, ↓reduceIte]
        have hh' : h' x = fderiv ℝ f x := by simp only [h', le_of_lt hgt, ↓reduceIte]
        rw [hh']; exact hdf.congr_of_eventuallyEq hev
    refine ⟨fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcongr : EqOn (fderiv ℝ h) h' U := fun x hx ↦ (hderiv x hx).fderiv
    refine (ih hf.2.2 hg.2.2 ?_).congr hcongr
    intro m hm x hx hℓ
    have hsucc := hmatch (m + 1) (by omega) x hx hℓ
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right] at hsucc
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.injective hsucc

end HyperplaneGluing

/-! ### Section 2: Seeley half-space reflection and zero-extension across `t = 0` -/

section SeeleyReflection

/-- Vandermonde reflection nodes `-1, -2, ..., -(K + 1)` for `C^K` Seeley reflection. -/
@[expose] def seeleyScale {K : ℕ} (j : Fin (K + 1)) : ℝ := -((j : ℝ) + 1)

@[simp] lemma seeleyScale_apply {K : ℕ} (j : Fin (K + 1)) :
    seeleyScale j = -((j : ℝ) + 1) := rfl

lemma seeleyScale_ne_zero {K : ℕ} (j : Fin (K + 1)) : seeleyScale j ≠ 0 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  dsimp only [seeleyScale]; linarith

lemma seeleyScale_neg {K : ℕ} (j : Fin (K + 1)) : seeleyScale j < 0 := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  dsimp only [seeleyScale]; linarith

lemma abs_seeleyScale_le {K : ℕ} (j : Fin (K + 1)) : |seeleyScale j| ≤ (K + 1 : ℝ) := by
  have hj : (j : ℝ) + 1 ≤ (K + 1 : ℝ) := by exact_mod_cast j.isLt
  have hpos : 0 ≤ (j : ℝ) + 1 := by positivity
  dsimp only [seeleyScale]
  rw [abs_neg, abs_of_nonneg hpos]
  exact hj

lemma seeleyScale_injective (K : ℕ) : Function.Injective (@seeleyScale K) := by
  intro i j h
  dsimp only [seeleyScale] at h
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hcast)

/-- Seeley reflection coefficients `c_0, ..., c_K` solving `∑ j, c_j * (-(j + 1))^m = 1` for
all `0 ≤ m ≤ K`. -/
@[expose] def seeleyCoeffs (K : ℕ) : Fin (K + 1) → ℝ :=
  ((Matrix.vandermonde (@seeleyScale K))ᵀ)⁻¹.mulVec (fun _ ↦ (1 : ℝ))

@[simp] lemma seeleyCoeffs_def (K : ℕ) :
    seeleyCoeffs K = ((Matrix.vandermonde (@seeleyScale K))ᵀ)⁻¹.mulVec (fun _ ↦ (1 : ℝ)) := rfl

lemma seeleyCoeffs_sum_pow (K : ℕ) {m : ℕ} (hm : m ≤ K) :
    ∑ j : Fin (K + 1), seeleyCoeffs K j * seeleyScale j ^ m = 1 := by
  let V := Matrix.vandermonde (@seeleyScale K)
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (seeleyScale_injective K)
  have hunit : IsUnit Vᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  have hmul : Vᵀ.mulVec (seeleyCoeffs K) = fun _ ↦ (1 : ℝ) := by
    dsimp only [seeleyCoeffs, V]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hrow := congrFun hmul ⟨m, Nat.lt_succ_of_le hm⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, V] at hrow
  simpa only [mul_comm] using hrow

/-- Spatial linear scaling of coordinate `i_last` by `s` while fixing all other coordinates. -/
@[expose] def seeleySpaceCLM (i_last : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ +
    (s - 1) • ((EuclideanSpace.proj i_last).smulRight (EuclideanSpace.single i_last (1 : ℝ)))

@[simp] lemma seeleySpaceCLM_apply (i_last : Fin n) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    seeleySpaceCLM i_last s x k = if k = i_last then s * x i_last else x k := by
  change (x + (s - 1) • (x i_last • EuclideanSpace.single i_last (1 : ℝ))) k = _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hk
  · subst hk; ring
  · ring

lemma seeleySpaceCLM_comp (i_last : Fin n) (s₁ s₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    seeleySpaceCLM i_last s₁ (seeleySpaceCLM i_last s₂ x) = seeleySpaceCLM i_last (s₁ * s₂) x := by
  ext k
  simp only [seeleySpaceCLM_apply]
  split_ifs with hk
  · subst hk; ring
  · rfl

lemma seeleySpaceCLM_one (i_last : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    seeleySpaceCLM i_last 1 x = x := by
  ext k
  simp only [seeleySpaceCLM_apply, one_mul]
  split_ifs with hk
  · subst hk; rfl
  · rfl

lemma norm_seeleySpaceCLM_le (i_last : Fin n) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖seeleySpaceCLM i_last s x‖ ≤ max 1 |s| * ‖x‖ := by
  have hM_nn : 0 ≤ max 1 |s| := le_trans zero_le_one (le_max_left _ _)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin n, ‖seeleySpaceCLM i_last s x k‖ ^ 2 ≤
      (max 1 |s|) ^ 2 * ∑ k : Fin n, ‖x k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [seeleySpaceCLM_apply, Real.norm_eq_abs]
    split_ifs with hk
    · subst hk
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
    · have h1 : (1 : ℝ) ^ 2 ≤ (max 1 |s|) ^ 2 :=
        pow_le_pow_left₀ zero_le_one (le_max_left _ _) 2
      nlinarith [sq_nonneg |x k|]
  calc Real.sqrt (∑ k : Fin n, ‖seeleySpaceCLM i_last s x k‖ ^ 2)
      ≤ Real.sqrt ((max 1 |s|) ^ 2 * ∑ k : Fin n, ‖x k‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = max 1 |s| * Real.sqrt (∑ k : Fin n, ‖x k‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]

/-- Invertible spatial scaling `seeleySpaceCLM i_last s` (`s ≠ 0`) as a `ContinuousLinearEquiv`. -/
@[expose] def seeleySpaceEquiv (i_last : Fin n) {s : ℝ} (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (seeleySpaceCLM i_last s) (seeleySpaceCLM i_last s⁻¹)
    (ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, seeleySpaceCLM_comp, mul_inv_cancel₀ hs,
        seeleySpaceCLM_one, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, seeleySpaceCLM_comp, inv_mul_cancel₀ hs,
        seeleySpaceCLM_one, ContinuousLinearMap.id_apply])

@[simp] lemma seeleySpaceEquiv_apply (i_last : Fin n) {s : ℝ} (hs : s ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    seeleySpaceEquiv i_last hs x = seeleySpaceCLM i_last s x := rfl

/-- Space-time Seeley scaling equivalence `(x, t) ↦ (seeleySpaceCLM i_last s x, t)`. -/
@[expose] def seeleySTEquiv (i_last : Fin n) {s : ℝ} (hs : s ≠ 0) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (seeleySpaceEquiv i_last hs).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] lemma seeleySTEquiv_apply (i_last : Fin n) {s : ℝ} (hs : s ≠ 0)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    seeleySTEquiv i_last hs z = (seeleySpaceCLM i_last s z.1, z.2) := rfl

lemma seeleySTEquiv_fix_hyperplane (i_last : Fin n) {s : ℝ} (hs : s ≠ 0)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z.1 i_last = 0) :
    seeleySTEquiv i_last hs z = z := by
  ext k
  · simp only [seeleySTEquiv_apply, seeleySpaceCLM_apply]
    split_ifs with hk
    · subst hk; simp [hz]
    · rfl
  · rfl

lemma seeleySTEquiv_dirVec (i_last : Fin n) {s : ℝ} (hs : s ≠ 0) (d : Option (Fin n)) :
    seeleySTEquiv i_last hs (dirVec d) =
      (if d = some i_last then s else 1) • dirVec d := by
  cases d with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, one_smul, dirVec_none]
    ext k
    · simp
    · rfl
  | some j =>
    by_cases hj : j = i_last
    · subst hj
      simp only [↓reduceIte, dirVec_some]
      ext k
      · simp only [seeleySTEquiv_apply, seeleySpaceCLM_apply, Prod.smul_fst,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs <;> ring
      · simp
    · simp only [Option.some.injEq, hj, ↓reduceIte, one_smul, dirVec_some]
      ext k
      · simp only [seeleySTEquiv_apply, seeleySpaceCLM_apply, PiLp.single_apply]
        by_cases hk : k = i_last
        · subst hk
          have hkj : ¬ k = j := fun h ↦ hj h.symm
          simp only [↓reduceIte, hkj, mul_zero]
        · simp only [hk, ↓reduceIte]
      · rfl

/-- The `y_{i_last} < 0` branch of the `C^K` Seeley reflection across `{y | y i_last = 0}`. -/
@[expose] def seeleyNegBranch (K : ℕ) (i_last : Fin n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  ∑ j : Fin (K + 1), seeleyCoeffs K j *
    uncurry v (seeleySTEquiv i_last (seeleyScale_ne_zero j) z)

@[simp] lemma seeleyNegBranch_apply (K : ℕ) (i_last : Fin n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n) × ℝ) :
    seeleyNegBranch K i_last v z =
      ∑ j : Fin (K + 1), seeleyCoeffs K j *
        uncurry v (seeleySTEquiv i_last (seeleyScale_ne_zero j) z) := rfl

private lemma iteratedFDeriv_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E ≃L[ℝ] E) (f : E → F) (x : E) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ g) x =
      (iteratedFDeriv ℝ m f (g x)).compContinuousLinearMap (fun _ ↦ (g : E →L[ℝ] E)) := by
  have h := g.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (g x)) m
  simpa only [preimage_univ, iteratedFDerivWithin_univ] using h

private lemma iteratedFDeriv_seeleyNegBranch_eq_sum {K m : ℕ} (hm : m ≤ K) (i_last : Fin n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hv : ∀ j : Fin (K + 1),
      ContDiffAt ℝ K (uncurry v) (seeleySTEquiv i_last (seeleyScale_ne_zero j) z)) :
    iteratedFDeriv ℝ m (seeleyNegBranch K i_last v) z =
      ∑ j : Fin (K + 1), seeleyCoeffs K j •
        ((iteratedFDeriv ℝ m (uncurry v)
          (seeleySTEquiv i_last (seeleyScale_ne_zero j) z)).compContinuousLinearMap
          (fun _ ↦ (seeleySTEquiv i_last (seeleyScale_ne_zero j) :
            EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ))) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (K + 1))),
      ContDiffAt ℝ m
        (seeleyCoeffs K j • (uncurry v ∘ seeleySTEquiv i_last (seeleyScale_ne_zero j))) z := by
    intro j _
    have hcomp : ContDiffAt ℝ K (uncurry v ∘ seeleySTEquiv i_last (seeleyScale_ne_zero j)) z :=
      (hv j).comp z (seeleySTEquiv i_last (seeleyScale_ne_zero j)).contDiff.contDiffAt
    exact (hcomp.of_le (by exact_mod_cast hm)).const_smul (seeleyCoeffs K j)
  have hfun : seeleyNegBranch K i_last v = fun w ↦ ∑ j : Fin (K + 1),
      (seeleyCoeffs K j • (uncurry v ∘ seeleySTEquiv i_last (seeleyScale_ne_zero j))) w := by
    ext w; simp [seeleyNegBranch, smul_eq_mul]
  rw [hfun, iteratedFDeriv_fun_sum_apply hterm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : ContDiffAt ℝ m (uncurry v ∘ seeleySTEquiv i_last (seeleyScale_ne_zero j)) z :=
    ((hv j).comp z (seeleySTEquiv i_last (seeleyScale_ne_zero j)).contDiff.contDiffAt).of_le
      (by exact_mod_cast hm)
  rw [iteratedFDeriv_const_smul_apply hcomp, iteratedFDeriv_comp_cle]

private lemma iteratedFDeriv_seeleyNegBranch_on_hyperplane {K m : ℕ} (hm : m ≤ K)
    (i_last : Fin n) {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z.1 i_last = 0)
    (hv : ContDiffAt ℝ K (uncurry v) z) :
    iteratedFDeriv ℝ m (seeleyNegBranch K i_last v) z = iteratedFDeriv ℝ m (uncurry v) z := by
  have hvj : ∀ j : Fin (K + 1),
      ContDiffAt ℝ K (uncurry v) (seeleySTEquiv i_last (seeleyScale_ne_zero j) z) := fun j ↦ by
    rwa [seeleySTEquiv_fix_hyperplane i_last (seeleyScale_ne_zero j) hz]
  rw [iteratedFDeriv_seeleyNegBranch_eq_sum hm i_last hvj]
  ext w
  have hw : w = fun k ↦ ∑ d : Option (Fin n), dirCoeff (w k) d • dirVec d := by
    funext k; exact dirVec_sum_decomp (w k)
  rw [hw]
  simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.map_sum, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let r : ℕ := (Finset.univ.filter fun k : Fin m ↦ σ k = some i_last).card
  have hr_le : r ≤ K := (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hm)
  have hbasis : ∀ j : Fin (K + 1),
      iteratedFDeriv ℝ m (uncurry v) (seeleySTEquiv i_last (seeleyScale_ne_zero j) z)
        (fun k ↦ (seeleySTEquiv i_last (seeleyScale_ne_zero j))
          (dirCoeff (w k) (σ k) • dirVec (σ k))) =
      seeleyScale j ^ r *
        iteratedFDeriv ℝ m (uncurry v) z
          (fun k ↦ dirCoeff (w k) (σ k) • dirVec (σ k)) := fun j ↦ by
    rw [seeleySTEquiv_fix_hyperplane i_last (seeleyScale_ne_zero j) hz]
    have harg : (fun k ↦ (seeleySTEquiv i_last (seeleyScale_ne_zero j))
          (dirCoeff (w k) (σ k) • dirVec (σ k))) =
        (fun k ↦ (if σ k = some i_last then seeleyScale j else 1) •
          (dirCoeff (w k) (σ k) • dirVec (σ k))) := by
      funext k
      rw [map_smul, seeleySTEquiv_dirVec, smul_comm]
    rw [harg, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc ∑ j : Fin (K + 1), seeleyCoeffs K j *
        iteratedFDeriv ℝ m (uncurry v) (seeleySTEquiv i_last (seeleyScale_ne_zero j) z)
          (fun k ↦ (seeleySTEquiv i_last (seeleyScale_ne_zero j))
            (dirCoeff (w k) (σ k) • dirVec (σ k)))
      = ∑ j : Fin (K + 1), (seeleyCoeffs K j * seeleyScale j ^ r) *
          iteratedFDeriv ℝ m (uncurry v) z
            (fun k ↦ dirCoeff (w k) (σ k) • dirVec (σ k)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hbasis j, mul_assoc]
    _ = (∑ j : Fin (K + 1), seeleyCoeffs K j * seeleyScale j ^ r) *
          iteratedFDeriv ℝ m (uncurry v) z
            (fun k ↦ dirCoeff (w k) (σ k) • dirVec (σ k)) := (Finset.sum_mul _ _ _).symm
    _ = iteratedFDeriv ℝ m (uncurry v) z
          (fun k ↦ dirCoeff (w k) (σ k) • dirVec (σ k)) := by
        rw [seeleyCoeffs_sum_pow K hr_le, one_mul]

/-- The `C^K` reflected function across `{y | y i_last = 0}`. -/
private def seeleyReflect (K : ℕ) (i_last : Fin n) (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  if 0 ≤ y i_last then v y t else seeleyNegBranch K i_last v (y, t)

private lemma seeleyReflect_contDiffOn {K : ℕ} (i_last : Fin n) {r R T ε : ℝ}
    (hr : 0 < r) (hrR : ((K + 1 : ℕ) : ℝ) * r ≤ R)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ux : Set (EuclideanSpace ℝ (Fin n))} {Ut : Set ℝ}
    (hKx_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last} ⊆ Ux)
    (hIoo_sub : Ioo (-ε) (T + ε) ⊆ Ut)
    (hprod_sub : ∀ z ∈ Ux ×ˢ Ut, ContDiffAt ℝ K (uncurry v) z) :
    ContDiffOn ℝ K (uncurry (seeleyReflect K i_last v))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-ε) (T + ε)) := by
  have hscale_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, y i_last ≤ 0 →
      ∀ j : Fin (K + 1), seeleySpaceCLM i_last (seeleyScale j) y ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last} := by
    intro y hy hy_le j
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · have hnorm_y : ‖y‖ < r := mem_ball_zero_iff.mp hy
      have hM : max 1 |seeleyScale j| ≤ ((K + 1 : ℕ) : ℝ) :=
        max_le (by exact_mod_cast Nat.succ_pos K) (by simpa using abs_seeleyScale_le j)
      calc ‖seeleySpaceCLM i_last (seeleyScale j) y‖
          ≤ max 1 |seeleyScale j| * ‖y‖ := norm_seeleySpaceCLM_le i_last _ y
        _ ≤ ((K + 1 : ℕ) : ℝ) * r :=
            mul_le_mul hM hnorm_y.le (norm_nonneg y) (by positivity)
        _ ≤ R := hrR
    · simp only [Set.mem_ofPred_eq, seeleySpaceCLM_apply, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (seeleyScale_neg j).le hy_le
  have hball_le_R : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro y hy
    have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    exact mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hy).le.trans (by nlinarith))
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_trichotomy (z.1 i_last) 0 with hlt | heq | hgt
  · have hopen_neg : IsOpen
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {y | y i_last < 0}) ×ˢ Ioo (-ε) (T + ε)) :=
      (isOpen_ball.inter
        (isOpen_lt (EuclideanSpace.proj i_last).continuous continuous_const)).prod isOpen_Ioo
    have hev : uncurry (seeleyReflect K i_last v) =ᶠ[𝓝 z] seeleyNegBranch K i_last v := by
      filter_upwards [hopen_neg.mem_nhds ⟨⟨hz.1, hlt⟩, hz.2⟩] with w hw
      have hwlt : w.1 i_last < 0 := Set.mem_ofPred_eq.mp hw.1.2
      simp only [uncurry, seeleyReflect, not_le.mpr hwlt, ↓reduceIte]
    have hcd_neg : ContDiffAt ℝ K (seeleyNegBranch K i_last v) z := by
      have hsum : seeleyNegBranch K i_last v = fun w ↦ ∑ j : Fin (K + 1),
          seeleyCoeffs K j * uncurry v (seeleySTEquiv i_last (seeleyScale_ne_zero j) w) := rfl
      rw [hsum]
      refine ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_
      have hmemW : ContDiffAt ℝ K (uncurry v)
          (seeleySTEquiv i_last (seeleyScale_ne_zero j) z) :=
        hprod_sub _ ⟨hKx_sub (hscale_mem z.1 hz.1 hlt.le j), hIoo_sub hz.2⟩
      exact hmemW.comp z (seeleySTEquiv i_last (seeleyScale_ne_zero j)).contDiff.contDiffAt
    exact hcd_neg.congr_of_eventuallyEq hev
  · have hzW : ContDiffAt ℝ K (uncurry v) z :=
      hprod_sub z ⟨hKx_sub ⟨hball_le_R z.1 hz.1, heq.ge⟩, hIoo_sub hz.2⟩
    let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {w | ContDiffAt ℝ (K : ℕ) (uncurry v) w}
    have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun w hw ↦ hw.eventually (by simp)
    let O : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      W ∩ ⋂ j : Fin (K + 1), (seeleySTEquiv i_last (seeleyScale_ne_zero j)) ⁻¹' W
    have hO_open : IsOpen O := hW_open.inter (isOpen_iInter_of_finite fun j ↦
      hW_open.preimage (seeleySTEquiv i_last (seeleyScale_ne_zero j)).continuous)
    have hzO : z ∈ O := ⟨hzW, mem_iInter.mpr fun j ↦ by
      rw [mem_preimage, seeleySTEquiv_fix_hyperplane i_last (seeleyScale_ne_zero j) heq]
      exact hzW⟩
    have hfO : ContDiffOn ℝ K (uncurry v) O := fun w hw ↦ hw.1.contDiffWithinAt
    have hgO : ContDiffOn ℝ K (seeleyNegBranch K i_last v) O := by
      intro w hw
      refine ContDiffAt.contDiffWithinAt ?_
      have hsum : seeleyNegBranch K i_last v = fun p ↦ ∑ j : Fin (K + 1),
          seeleyCoeffs K j * uncurry v (seeleySTEquiv i_last (seeleyScale_ne_zero j) p) := rfl
      rw [hsum]
      refine ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_
      have hwj : ContDiffAt ℝ K (uncurry v)
          (seeleySTEquiv i_last (seeleyScale_ne_zero j) w) := mem_iInter.mp hw.2 j
      exact hwj.comp w (seeleySTEquiv i_last (seeleyScale_ne_zero j)).contDiff.contDiffAt
    let ℓ : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ :=
      (EuclideanSpace.proj i_last).comp (ContinuousLinearMap.fst ℝ _ ℝ)
    have hgl : ContDiffOn ℝ K (fun w ↦ if 0 ≤ ℓ w then uncurry v w else
        seeleyNegBranch K i_last v w) O :=
      contDiffOn_if_hyperplane hO_open ℓ hfO hgO fun m hm w hw hℓ ↦
        (iteratedFDeriv_seeleyNegBranch_on_hyperplane hm i_last hℓ hw.1).symm
    exact hgl.contDiffAt (hO_open.mem_nhds hzO)
  · have hzW : ContDiffAt ℝ K (uncurry v) z :=
      hprod_sub z ⟨hKx_sub ⟨hball_le_R z.1 hz.1, hgt.le⟩, hIoo_sub hz.2⟩
    have hopen_pos : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | 0 < w.1 i_last} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj i_last).continuous.comp continuous_fst)
    have hev : uncurry (seeleyReflect K i_last v) =ᶠ[𝓝 z] uncurry v := by
      filter_upwards [hopen_pos.mem_nhds hgt] with w hw
      have hwgt : 0 < w.1 i_last := Set.mem_ofPred_eq.mp hw
      simp only [uncurry, seeleyReflect, hwgt.le, ↓reduceIte]
    exact hzW.congr_of_eventuallyEq hev

private lemma seeleyReflect_iteratedFDeriv_zero {K : ℕ} (i_last : Fin n) {r R T ε : ℝ}
    (hr : 0 < r) (hrR : ((K + 1 : ℕ) : ℝ) * r ≤ R) (hT : 0 < T) (hε_pos : 0 < ε)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ux : Set (EuclideanSpace ℝ (Fin n))} {Ut : Set ℝ}
    (hKx_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last} ⊆ Ux)
    (hIoo_sub : Ioo (-ε) (T + ε) ⊆ Ut)
    (hprod_sub : ∀ z ∈ Ux ×ˢ Ut, ContDiffAt ℝ K (uncurry v) z)
    (hv_zero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, 0 ≤ y i_last →
      ∀ m ≤ K, iteratedFDeriv ℝ m (uncurry v) (y, 0) = 0)
    (href_cd : ContDiffOn ℝ K (uncurry (seeleyReflect K i_last v))
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-ε) (T + ε))) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ m ≤ K,
      iteratedFDeriv ℝ m (uncurry (seeleyReflect K i_last v)) (y, 0) = 0 := by
  have hscale_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, y i_last ≤ 0 →
      ∀ j : Fin (K + 1), seeleySpaceCLM i_last (seeleyScale j) y ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last} := by
    intro y hy hy_le j
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · have hnorm_y : ‖y‖ < r := mem_ball_zero_iff.mp hy
      have hM : max 1 |seeleyScale j| ≤ ((K + 1 : ℕ) : ℝ) :=
        max_le (by exact_mod_cast Nat.succ_pos K) (by simpa using abs_seeleyScale_le j)
      calc ‖seeleySpaceCLM i_last (seeleyScale j) y‖
          ≤ max 1 |seeleyScale j| * ‖y‖ := norm_seeleySpaceCLM_le i_last _ y
        _ ≤ ((K + 1 : ℕ) : ℝ) * r :=
            mul_le_mul hM hnorm_y.le (norm_nonneg y) (by positivity)
        _ ≤ R := hrR
    · simp only [Set.mem_ofPred_eq, seeleySpaceCLM_apply, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (seeleyScale_neg j).le hy_le
  have hball_le_R : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro y hy
    have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    exact mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hy).le.trans (by nlinarith))
  intro y hy m hm
  rcases lt_trichotomy (y i_last) 0 with hlt | heq | hgt
  · have hopen_neg : IsOpen
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | x i_last < 0}) ×ˢ Ioo (-ε) (T + ε)) :=
      (isOpen_ball.inter
        (isOpen_lt (EuclideanSpace.proj i_last).continuous continuous_const)).prod isOpen_Ioo
    have hev : uncurry (seeleyReflect K i_last v) =ᶠ[𝓝 (y, (0 : ℝ))]
        seeleyNegBranch K i_last v := by
      filter_upwards [hopen_neg.mem_nhds ⟨⟨hy, hlt⟩, ⟨by linarith, by linarith⟩⟩] with w hw
      have hwlt : w.1 i_last < 0 := Set.mem_ofPred_eq.mp hw.1.2
      simp only [uncurry, seeleyReflect, not_le.mpr hwlt, ↓reduceIte]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    have hvj : ∀ j : Fin (K + 1), ContDiffAt ℝ K (uncurry v)
        (seeleySTEquiv i_last (seeleyScale_ne_zero j) (y, (0 : ℝ))) := fun j ↦ by
      refine hprod_sub _ ⟨hKx_sub (hscale_mem y hy hlt.le j), ?_⟩
      simp only [seeleySTEquiv_apply]
      exact hIoo_sub ⟨by linarith, by linarith⟩
    rw [iteratedFDeriv_seeleyNegBranch_eq_sum hm i_last hvj]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmemj := hscale_mem y hy hlt.le j
    have hzj : iteratedFDeriv ℝ m (uncurry v)
        (seeleySTEquiv i_last (seeleyScale_ne_zero j) (y, (0 : ℝ))) = 0 :=
      hv_zero _ hmemj.1 hmemj.2 m hm
    rw [hzj]
    ext w; simp
  · have hcd0 : ContDiffAt ℝ K (uncurry (seeleyReflect K i_last v)) (y, (0 : ℝ)) :=
      href_cd.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy, ⟨by linarith, by linarith⟩⟩)
    have hle0 : ((0 : WithTop ℕ∞) + (m : WithTop ℕ∞)) ≤ (K : WithTop ℕ∞) := by
      rw [zero_add]; exact_mod_cast hm
    have hcont : ContinuousAt (iteratedFDeriv ℝ m (uncurry (seeleyReflect K i_last v)))
        (y, (0 : ℝ)) :=
      (hcd0.iteratedFDeriv_right (m := 0) (i := m) hle0).continuousAt
    have hopen_pos : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | 0 < w.1 i_last} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj i_last).continuous.comp continuous_fst)
    let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ :=
      fun k ↦ (y + ((k + 1 : ℝ)⁻¹) • EuclideanSpace.single i_last (1 : ℝ), 0)
    have htend : Tendsto seq atTop (𝓝 (y, (0 : ℝ))) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k ↦ by simp)
      have h1 : Tendsto (fun k : ℕ ↦ y + ((k + 1 : ℝ)⁻¹) •
          EuclideanSpace.single i_last (1 : ℝ)) atTop (𝓝 y) := by
        simpa only [zero_smul, add_zero] using
          (tendsto_const_nhds (x := y)).add
            (hinv.smul (tendsto_const_nhds (x := EuclideanSpace.single i_last (1 : ℝ))))
      exact h1.prodMk_nhds tendsto_const_nhds
    have hseq_zero : ∀ᶠ k in atTop,
        iteratedFDeriv ℝ m (uncurry (seeleyReflect K i_last v)) (seq k) = 0 := by
      have hmem_ball : ∀ᶠ k in atTop, (seq k).1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r :=
        (continuous_fst.continuousAt.tendsto.comp htend).eventually (isOpen_ball.mem_nhds hy)
      filter_upwards [hmem_ball] with k hk
      have hpos : 0 < (seq k).1 i_last := by
        simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ↓reduceIte, mul_one, heq, zero_add]
        positivity
      have hev : uncurry (seeleyReflect K i_last v) =ᶠ[𝓝 (seq k)] uncurry v := by
        filter_upwards [hopen_pos.mem_nhds hpos] with w hw
        have hwgt : 0 < w.1 i_last := Set.mem_ofPred_eq.mp hw
        simp only [uncurry, seeleyReflect, hwgt.le, ↓reduceIte]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
      exact hv_zero (seq k).1 (hball_le_R _ hk) hpos.le m hm
    exact tendsto_nhds_unique (hcont.tendsto.comp htend)
      (tendsto_const_nhds.congr' (hseq_zero.mono fun _ h ↦ h.symm))
  · have hopen_pos : IsOpen {w : EuclideanSpace ℝ (Fin n) × ℝ | 0 < w.1 i_last} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj i_last).continuous.comp continuous_fst)
    have hev : uncurry (seeleyReflect K i_last v) =ᶠ[𝓝 (y, (0 : ℝ))] uncurry v := by
      filter_upwards [hopen_pos.mem_nhds hgt] with w hw
      have hwgt : 0 < w.1 i_last := Set.mem_ofPred_eq.mp hw
      simp only [uncurry, seeleyReflect, hwgt.le, ↓reduceIte]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hv_zero y (hball_le_R y hy) hgt.le m hm

/-- **Seeley half-space reflection and zero-extension across `t = 0`**: given `v` smooth on
`(closedBall 0 R ∩ {y | 0 ≤ y i_last}) × [0, T]` whose `iteratedFDeriv ℝ m` (`m ≤ K`) vanishes
at `(y, 0)` for all `y ∈ closedBall 0 R` with `0 ≤ y i_last`, the reflected zero-extension
`v_ext` equals `v` on `{y i_last ≥ 0} × [0, T]`, vanishes on `t < 0`, and is `ContDiffAt ℝ K` at
every point of `ball 0 r × Iic T` (`0 < r`, `(K + 1) * r ≤ R`). -/
theorem seeley_halfSpace_extend_zero {K : ℕ} (i_last : Fin n) {r R T : ℝ}
    (hr : 0 < r) (hrR : ((K + 1 : ℕ) : ℝ) * r ≤ R) (hT : 0 < T)
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
      ContDiffAt ℝ ∞ (uncurry v) z)
    (hv_zero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, 0 ≤ y i_last →
      ∀ m ≤ K, iteratedFDeriv ℝ m (uncurry v) (y, 0) = 0) :
    ∃ v_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ y, 0 ≤ y i_last → ∀ t, 0 ≤ t → v_ext y t = v y t) ∧
      (∀ y t, t < 0 → v_ext y t = 0) ∧
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Iic T,
        ContDiffAt ℝ K (uncurry v_ext) z := by
  let v_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ if 0 ≤ t then seeleyReflect K i_last v y t else 0
  refine ⟨v_ext, fun y hy t ht ↦ ?_, fun y t ht ↦ ?_, ?_⟩
  · simp only [v_ext, seeleyReflect, ht, hy, ↓reduceIte]
  · simp only [v_ext, not_le.mpr ht, ↓reduceIte]
  let K_half : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ {y | 0 ≤ y i_last}
  have hK_half_comp : IsCompact K_half :=
    (isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj i_last).continuous)
  let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {z | ContDiffAt ℝ (K : ℕ) (uncurry v) z}
  have hW_open : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz ↦ hz.eventually (by simp)
  have hW_sub : K_half ×ˢ Icc 0 T ⊆ W := fun z hz ↦ by
    change ContDiffAt ℝ (K : ℕ) (uncurry v) z
    exact (hv_cd z hz).of_le (by simp)
  obtain ⟨Ux, Ut, _, hUt_open, hKx_sub, hKt_sub, hprod_sub⟩ :=
    generalized_tube_lemma hK_half_comp isCompact_Icc hW_open hW_sub
  obtain ⟨ε, hε_pos, hthick⟩ :=
    isCompact_Icc.exists_thickening_subset_open hUt_open hKt_sub
  have hIoo_sub : Ioo (-ε) (T + ε) ⊆ Ut := by
    intro t ht
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    by_cases ht0 : t < 0
    · exact ⟨0, ⟨le_rfl, hT.le⟩, by rw [Real.dist_eq, sub_zero, abs_of_neg ht0]; linarith [ht.1]⟩
    · by_cases htT : T < t
      · exact ⟨T, ⟨hT.le, le_rfl⟩, by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]; linarith [ht.2]⟩
      · push Not at ht0 htT
        exact ⟨t, ⟨ht0, htT⟩, by simpa using hε_pos⟩
  have href_cd := seeleyReflect_contDiffOn i_last hr hrR hKx_sub hIoo_sub hprod_sub
  have href_zero := seeleyReflect_iteratedFDeriv_zero i_last hr hrR hT hε_pos hKx_sub hIoo_sub
    hprod_sub hv_zero href_cd
  have hext_mid : ContDiffOn ℝ K (uncurry v_ext)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-ε) (T + ε)) := by
    let ℓ_t : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ ℝ
    have h0 : ContDiffOn ℝ K (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (0 : ℝ))
        (ball (0 : EuclideanSpace ℝ (Fin n)) r ×ˢ Ioo (-ε) (T + ε)) := contDiffOn_const
    refine contDiffOn_if_hyperplane (isOpen_ball.prod isOpen_Ioo) ℓ_t href_cd h0 ?_
    intro m hm z hz hℓ
    have hzeq : z = (z.1, 0) := Prod.ext rfl hℓ
    rw [hzeq]
    change iteratedFDeriv ℝ m (uncurry (seeleyReflect K i_last v)) (z.1, 0) = _
    rw [href_zero z.1 hz.1 m hm]
    cases m with
    | zero => ext; simp
    | succ m => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; rfl
  intro z hz
  by_cases ht : -ε < z.2
  · exact hext_mid.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨hz.1, ⟨ht, lt_of_le_of_lt hz.2 (by linarith)⟩⟩)
  · push Not at ht
    have hneg : z.2 < 0 := lt_of_le_of_lt ht (by linarith)
    have hev : uncurry v_ext =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(continuous_snd.continuousAt.eventually (Iio_mem_nhds hneg))] with w hw
      have hwlt : w.2 < 0 := mem_Iio.mp hw
      simp only [uncurry, v_ext, not_le.mpr hwlt, ↓reduceIte]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end SeeleyReflection

end TauCeti.PDE

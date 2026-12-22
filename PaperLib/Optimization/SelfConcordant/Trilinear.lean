module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetric Trilinear Polarization for Self-Concordant Functions

Symmetric continuous real trilinear forms, symmetry of third iterated Fréchet derivatives of `C^3`
scalar functions, Banach's symmetric trilinear polarization theorem on finite-dimensional real
inner product spaces via unit-sphere compactness, positive-definite Hessian-metric specialization
on `EuclideanSpace ℝ ι`, and positive/sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Symmetric trilinear forms & `C^3` bridge: `Optimization.IsSymmTrilinear`,
  `Optimization.isSymmTrilinear_def`, `Optimization.isSymmTrilinear_iff`,
  `Optimization.isSymmTrilinear_iff_swap`, `Optimization.isSymmTrilinear_zero`,
  `Optimization.IsSymmTrilinear.add`, `Optimization.IsSymmTrilinear.neg`,
  `Optimization.IsSymmTrilinear.sub`, `Optimization.IsSymmTrilinear.smul`,
  `Optimization.IsSymmTrilinear.compContinuousLinearMap`,
  `Optimization.IsSymmTrilinear.apply_swap_01`, `Optimization.IsSymmTrilinear.apply_swap_12`,
  `Optimization.IsSymmTrilinear.apply_swap_02`,
  `Optimization.isSymmTrilinear_iteratedFDeriv_three`.
- Banach's symmetric trilinear polarization: `Optimization.abs_apply_trilinear_le_of_diag`,
  `Optimization.IsSymmTrilinear.opNorm_le_of_diag`,
  `Optimization.abs_apply_trilinear_le_of_posDef_diag`.
- Concrete 2D witnesses: `Optimization.harmonicCubicTrilinear`,
  `Optimization.harmonicCubicTrilinear_def`, `Optimization.harmonicCubicTrilinear_apply`,
  `Optimization.isSymmTrilinear_harmonicCubicTrilinear`,
  `Optimization.abs_harmonicCubicTrilinear_diag_le`,
  `Optimization.exists_noncollinear_harmonicCubicTrilinear_eq_one`,
  `Optimization.skewCubicTrilinear`, `Optimization.skewCubicTrilinear_def`,
  `Optimization.skewCubicTrilinear_apply`, `Optimization.skewCubicTrilinear_diag_eq_zero`,
  `Optimization.not_isSymmTrilinear_skewCubicTrilinear`,
  `Optimization.exists_unit_skewCubicTrilinear_eq_one`.

## References

* Nick Tsipinakis, Panos Parpas, *Convergence rates of Newton's method for strongly
  self-concordant minimization*, arXiv:2507.23558 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Optimization

/-! ### 1. Symmetric Trilinear Predicate and `iteratedFDeriv` Bridge -/

section SymmTrilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predicate that a continuous real trilinear form `T : E [×3]→L[ℝ] ℝ` is invariant under all
permutations of its three arguments. -/
def IsSymmTrilinear (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E), T (m ∘ σ) = T m

theorem isSymmTrilinear_def (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) :
    IsSymmTrilinear T = ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E), T (m ∘ σ) = T m := by rfl

theorem isSymmTrilinear_iff {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ} :
    IsSymmTrilinear T ↔ ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → E), T (m ∘ σ) = T m := Iff.rfl

@[simp, grind =]
theorem isSymmTrilinear_zero :
    IsSymmTrilinear (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ) := fun _ _ ↦ rfl

namespace IsSymmTrilinear

/-- Sum of two symmetric continuous trilinear forms is symmetric. -/
theorem add {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h₁ : IsSymmTrilinear T₁) (h₂ : IsSymmTrilinear T₂) : IsSymmTrilinear (T₁ + T₂) :=
  fun σ m ↦ by simp [h₁ σ m, h₂ σ m]

/-- Negation of a symmetric continuous trilinear form is symmetric. -/
theorem neg {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ} (h : IsSymmTrilinear T) :
    IsSymmTrilinear (-T) := fun σ m ↦ by simp [h σ m]

/-- Difference of two symmetric continuous trilinear forms is symmetric. -/
theorem sub {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h₁ : IsSymmTrilinear T₁) (h₂ : IsSymmTrilinear T₂) : IsSymmTrilinear (T₁ - T₂) :=
  fun σ m ↦ by simp [h₁ σ m, h₂ σ m]

/-- Scalar multiple of a symmetric continuous trilinear form is symmetric. -/
theorem smul {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h : IsSymmTrilinear T) (c : ℝ) : IsSymmTrilinear (c • T) := fun σ m ↦ by simp [h σ m]

/-- Diagonal pullback of a symmetric continuous trilinear form along a continuous linear map is
symmetric. -/
theorem compContinuousLinearMap {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h : IsSymmTrilinear T) (L : F →L[ℝ] E) :
    IsSymmTrilinear (T.compContinuousLinearMap (fun _ : Fin 3 ↦ L)) := fun σ m ↦ by
  change T ((L ∘ m) ∘ σ) = T (L ∘ m); exact h σ (L ∘ m)

/-- Swapping the first two arguments of `T ![u, v, w]` preserves `T` when `T` is symmetric. -/
theorem apply_swap_01 {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h : IsSymmTrilinear T) (u v w : E) : T ![u, v, w] = T ![v, u, w] := by
  rw [show (![u, v, w] : Fin 3 → E) = ![v, u, w] ∘ Equiv.swap 0 1 from by
    ext i; fin_cases i <;> rfl, h]

/-- Swapping the last two arguments of `T ![u, v, w]` preserves `T` when `T` is symmetric. -/
theorem apply_swap_12 {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h : IsSymmTrilinear T) (u v w : E) : T ![u, v, w] = T ![u, w, v] := by
  rw [show (![u, v, w] : Fin 3 → E) = ![u, w, v] ∘ Equiv.swap 1 2 from by
    ext i; fin_cases i <;> rfl, h]

/-- Swapping the first and third arguments of `T ![u, v, w]` preserves `T` when `T` is symmetric. -/
theorem apply_swap_02 {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (h : IsSymmTrilinear T) (u v w : E) : T ![u, v, w] = T ![w, v, u] := by
  rw [show (![u, v, w] : Fin 3 → E) = ![w, v, u] ∘ Equiv.swap 0 2 from by
    ext i; fin_cases i <;> rfl, h]

end IsSymmTrilinear

/-- A continuous trilinear form is symmetric under all permutations of `Fin 3` if and only if it is
invariant under swapping coordinates `(0, 1)` and `(1, 2)`. -/
theorem isSymmTrilinear_iff_swap {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ} :
    IsSymmTrilinear T ↔
      (∀ u v w : E, T ![u, v, w] = T ![v, u, w]) ∧
        (∀ u v w : E, T ![u, v, w] = T ![u, w, v]) := by
  refine ⟨fun h ↦ ⟨h.apply_swap_01, h.apply_swap_12⟩, fun ⟨h01, h12⟩ ↦ ?_⟩
  have h02 : ∀ u v w : E, T ![u, v, w] = T ![w, v, u] := fun u v w ↦
    (h01 u v w).trans ((h12 v u w).trans (h01 v w u))
  have hswap : ∀ (i j : Fin 3) (g : Fin 3 → E), T (g ∘ Equiv.swap i j) = T g := fun i j g ↦ by
    have hg : g = ![g 0, g 1, g 2] := by ext k; fin_cases k <;> rfl
    have hgσ : g ∘ Equiv.swap i j =
        ![g (Equiv.swap i j 0), g (Equiv.swap i j 1), g (Equiv.swap i j 2)] := by
      ext k; fin_cases k <;> rfl
    rw [hgσ]; nth_rw 4 [hg]
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact h01 _ _ _ | exact h12 _ _ _ | exact h02 _ _ _
  intro σ m
  induction σ using Equiv.Perm.swap_induction_on generalizing m with
  | one => rfl
  | swap_mul τ i j _ ih =>
    change T ((m ∘ Equiv.swap i j) ∘ τ) = T m
    rw [ih (m ∘ Equiv.swap i j), hswap i j m]

/-- For a real-valued function `f : E → ℝ` that is `C^3` at `x`, the third iterated Fréchet
derivative `iteratedFDeriv ℝ 3 f x` is a symmetric trilinear form. -/
theorem isSymmTrilinear_iteratedFDeriv_three {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    IsSymmTrilinear (iteratedFDeriv ℝ 3 f x) := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU_mem
  have hV : ContDiffOn ℝ 3 f V := hU_cd.mono hVU
  have h3_eval : ∀ u v w : E, iteratedFDeriv ℝ 3 f x ![u, v, w] =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w]) x u := fun u v w ↦ by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, w]
    have hd2 := hf.differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
    have hcomp : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w])
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) x)) x := ev.hasFDerivAt.comp x hd2.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      show (![u, v, w] : Fin 3 → E) = Fin.cons u ![v, w] from by ext i; fin_cases i <;> rfl,
      iteratedFDeriv_succ_apply_left]; simp
  have h2_eval : ∀ {y : E}, y ∈ V → ∀ v w : E, iteratedFDeriv ℝ 2 f y ![v, w] =
      fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 1 f z ![w]) y v := fun {y} hy v w ↦ by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ ![w]
    have hd1 := (hV.contDiffAt (hVopen.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by norm_num : (1 : WithTop ℕ∞) < 3)
    have hcomp : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ 1 f z ![w])
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 1 f) y)) y := ev.hasFDerivAt.comp y hd1.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      show (![v, w] : Fin 2 → E) = Fin.cons v ![w] from by ext i; fin_cases i <;> rfl,
      iteratedFDeriv_succ_apply_left]; simp
  rw [isSymmTrilinear_iff_swap]
  refine ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · set g : E → ℝ := fun z ↦ iteratedFDeriv ℝ 1 f z ![w]
    let ev₁ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ ![w]
    have hgx : ContDiffAt ℝ 2 g x :=
      ev₁.contDiff.contDiffAt.comp x (hf.iteratedFDeriv_right (m := 2) (i := 1) (by norm_num))
    have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev_v : (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w]) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y v :=
      Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun y hy ↦ h2_eval hy v w
    have hev_u : (fun y ↦ iteratedFDeriv ℝ 2 f y ![u, w]) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y u :=
      Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun y hy ↦ h2_eval hy u w
    have hclm : ∀ dir : E, fderiv ℝ (fun y ↦ fderiv ℝ g y dir) x =
        (ContinuousLinearMap.apply ℝ ℝ dir).comp (fderiv ℝ (fderiv ℝ g) x) := fun dir ↦
      ((ContinuousLinearMap.apply ℝ ℝ dir).hasFDerivAt.comp x hdg.hasFDerivAt).fderiv
    rw [h3_eval u v w, h3_eval v u w, hev_v.fderiv_eq, hev_u.fderiv_eq, hclm v, hclm u]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact hgx.isSymmSndFDerivAt (by simp) u v
  · have hev : (fun y ↦ iteratedFDeriv ℝ 2 f y ![v, w]) =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ 2 f y ![w, v] :=
      Filter.eventually_of_mem (hVopen.mem_nhds hxV) fun y hy ↦ by
        have hcy : ContDiffAt ℝ 2 f y := (hV.contDiffAt (hVopen.mem_nhds hy)).of_le (by norm_num)
        have hsym := isSymmSndFDerivAt_iff_iteratedFDeriv.mp (hcy.isSymmSndFDerivAt (by simp))
        have happ : iteratedFDeriv ℝ 2 f y (fun i ↦ (![w, v] : Fin 2 → E) (Fin.revPerm i)) =
            iteratedFDeriv ℝ 2 f y ![w, v] := by
          simpa only [ContinuousMultilinearMap.domDomCongr_apply] using
            congrArg (fun M ↦ M ![w, v]) hsym
        rwa [show (fun i ↦ (![w, v] : Fin 2 → E) (Fin.revPerm i)) = ![v, w] from by
          ext i; fin_cases i <;> rfl] at happ
    rw [h3_eval u v w, h3_eval u w v, hev.fderiv_eq]

end SymmTrilinear

/-! ### 2. Banach's Symmetric Trilinear Polarization Theorem -/

section BanachTrilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma trilinear_add_0 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (x₁ x₂ y z : E) : T ![x₁ + x₂, y, z] = T ![x₁, y, z] + T ![x₂, y, z] := by
  simpa only [show Function.update ![x₁, y, z] 0 (x₁ + x₂) = ![x₁ + x₂, y, z] from by
      ext i; fin_cases i <;> rfl,
    show Function.update ![x₁, y, z] 0 x₁ = ![x₁, y, z] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x₁, y, z] 0 x₂ = ![x₂, y, z] from by ext i; fin_cases i <;> rfl] using
    T.map_update_add ![x₁, y, z] 0 x₁ x₂

private lemma trilinear_add_1 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (x y₁ y₂ z : E) : T ![x, y₁ + y₂, z] = T ![x, y₁, z] + T ![x, y₂, z] := by
  simpa only [show Function.update ![x, y₁, z] 1 (y₁ + y₂) = ![x, y₁ + y₂, z] from by
      ext i; fin_cases i <;> rfl,
    show Function.update ![x, y₁, z] 1 y₁ = ![x, y₁, z] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x, y₁, z] 1 y₂ = ![x, y₂, z] from by ext i; fin_cases i <;> rfl] using
    T.map_update_add ![x, y₁, z] 1 y₁ y₂

private lemma trilinear_add_2 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (x y z₁ z₂ : E) : T ![x, y, z₁ + z₂] = T ![x, y, z₁] + T ![x, y, z₂] := by
  simpa only [show Function.update ![x, y, z₁] 2 (z₁ + z₂) = ![x, y, z₁ + z₂] from by
      ext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z₁] 2 z₁ = ![x, y, z₁] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z₁] 2 z₂ = ![x, y, z₂] from by ext i; fin_cases i <;> rfl] using
    T.map_update_add ![x, y, z₁] 2 z₁ z₂

private lemma trilinear_smul_0 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (r : ℝ) (x y z : E) : T ![r • x, y, z] = r * T ![x, y, z] := by
  simpa only [smul_eq_mul,
    show Function.update ![x, y, z] 0 (r • x) = ![r • x, y, z] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z] 0 x = ![x, y, z] from by ext i; fin_cases i <;> rfl] using
    T.map_update_smul ![x, y, z] 0 r x

private lemma trilinear_smul_1 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (r : ℝ) (x y z : E) : T ![x, r • y, z] = r * T ![x, y, z] := by
  simpa only [smul_eq_mul,
    show Function.update ![x, y, z] 1 (r • y) = ![x, r • y, z] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z] 1 y = ![x, y, z] from by ext i; fin_cases i <;> rfl] using
    T.map_update_smul ![x, y, z] 1 r y

private lemma trilinear_smul_2 (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (r : ℝ) (x y z : E) : T ![x, y, r • z] = r * T ![x, y, z] := by
  simpa only [smul_eq_mul,
    show Function.update ![x, y, z] 2 (r • z) = ![x, y, r • z] from by ext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z] 2 z = ![x, y, z] from by ext i; fin_cases i <;> rfl] using
    T.map_update_smul ![x, y, z] 2 r z

private lemma exists_unit_smul {v : E} (hv : v ≠ 0) : ∃ e : E, ‖e‖ = 1 ∧ v = ‖v‖ • e := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'],
    by simp [smul_smul, mul_inv_cancel₀ hn.ne']⟩

private lemma norm_orthonormal_comb {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0)
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • e + b • f‖ = 1 := by
  have hsq : ‖a • e + b • f‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hf, mul_one, mul_one,
      inner_smul_left, inner_smul_right, hef]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.conj_to_real, mul_zero, add_zero]
    exact hab
  nlinarith [norm_nonneg (a • e + b • f)]

private lemma eq_zero_of_mul_le_sq_mul {A M : ℝ} (hM : 0 < M)
    (h : ∀ t : ℝ, t * A ≤ t ^ 2 * M) : A = 0 := by
  have h1 := h (A / (2 * M))
  have h2M : (2 * M) ≠ 0 := by positivity
  rw [show (A / (2 * M)) * A = 2 * A ^ 2 / (4 * M) by field_simp [h2M]; ring,
    show (A / (2 * M)) ^ 2 * M = A ^ 2 / (4 * M) by field_simp [h2M]; ring,
    div_le_div_iff_of_pos_right (by positivity)] at h1
  nlinarith

private lemma eq_zero_of_cubic_circle_perturbation {B K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (h : ∀ t : ℝ, 4 * t * (1 - t ^ 2) * B ≤ 4 * t ^ 2 * K₀) : B = 0 := by
  by_contra hB
  have habs : 0 < |B| := abs_pos.mpr hB
  set K₁ : ℝ := K₀ + 1
  set δ : ℝ := min (1 / 2) (|B| / (4 * K₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : 4 * K₁ * δ ≤ |B| := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  set t : ℝ := if 0 ≤ B then δ else -δ
  have ht_sq : t ^ 2 = δ ^ 2 := by simp only [t]; split_ifs <;> ring
  have htB : t * B = δ * |B| := by
    simp only [t]; split_ifs with h0
    · rw [abs_of_nonneg h0]
    · push Not at h0; rw [abs_of_neg h0]; ring
  have hlhs : 2 * (δ * |B|) ≤ 4 * t * (1 - t ^ 2) * B := by
    have hsub : 1 / 2 ≤ 1 - δ ^ 2 := by nlinarith
    rw [show 4 * t * (1 - t ^ 2) * B = 4 * (t * B) * (1 - t ^ 2) by ring, htB, ht_sq]
    nlinarith [mul_pos hδ_pos habs]
  have hrhs : 4 * t ^ 2 * K₀ ≤ δ * |B| := by
    rw [ht_sq]
    calc 4 * δ ^ 2 * K₀ ≤ 4 * δ ^ 2 * K₁ := by gcongr; linarith [show K₁ = K₀ + 1 from rfl]
      _ = δ * (4 * K₁ * δ) := by ring
      _ ≤ δ * |B| := mul_le_mul_of_nonneg_left hδ_bound hδ_pos.le
  linarith [h t, mul_pos hδ_pos habs]

private lemma le_of_three_angle_diag_bound {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (hSymm : IsSymmTrilinear T) {C M γ s : ℝ} (hs_pos : 0 < s) (hγs : γ ^ 2 + s ^ 2 = 1)
    (hdiag : ∀ u : E, ‖u‖ = 1 → |T ![u, u, u]| ≤ C)
    {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (hxw : ⟪x, w⟫ = 0)
    (hT_xxx : T ![x, x, x] = γ * M) (hT_xxw : T ![x, x, w] = s * M)
    (hT_xww : T ![x, w, w] = -γ * M) : M ≤ C := by
  set α : ℝ := Real.arccos γ
  have hcos_α : Real.cos α = γ :=
    Real.cos_arccos (by nlinarith [sq_nonneg s]) (by nlinarith [sq_nonneg s])
  have hsin_α : Real.sin α = s := by
    rw [Real.sin_arccos, show 1 - γ ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs_pos.le]
  set D : ℝ := Real.sin α * M + T ![w, w, w]
  have hv_bound : ∀ θ : ℝ, M * Real.cos (3 * θ - α) + Real.sin θ ^ 3 * D ≤ C := fun θ ↦ by
    obtain ⟨v, hv_def⟩ : ∃ v : E, v = Real.cos θ • x + Real.sin θ • w := ⟨_, rfl⟩
    have hv_le : T ![v, v, v] ≤ C :=
      (abs_le.mp (hdiag v (hv_def ▸ norm_orthonormal_comb hx hw hxw (Real.cos_sq_add_sin_sq θ)))).2
    have hv_exp : T ![v, v, v] =
        Real.cos θ ^ 3 * T ![x, x, x] + 3 * Real.cos θ ^ 2 * Real.sin θ * T ![x, x, w] +
          3 * Real.cos θ * Real.sin θ ^ 2 * T ![x, w, w] + Real.sin θ ^ 3 * T ![w, w, w] := by
      rw [hv_def]
      simp only [trilinear_add_0, trilinear_add_1, trilinear_add_2,
        trilinear_smul_0, trilinear_smul_1, trilinear_smul_2]
      rw [hSymm.apply_swap_12 x w x, hSymm.apply_swap_01 w x x, hSymm.apply_swap_12 x x w,
        hSymm.apply_swap_01 w x w, hSymm.apply_swap_02 w w x]; ring
    have htrig : Real.cos (3 * θ - α) =
        Real.cos θ ^ 3 * Real.cos α + 3 * Real.cos θ ^ 2 * Real.sin θ * Real.sin α -
          3 * Real.cos θ * Real.sin θ ^ 2 * Real.cos α - Real.sin θ ^ 3 * Real.sin α := by
      have hc3 : Real.cos (3 * θ) = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by
        rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul', Real.sin_two_mul]; ring
      have hs3 : Real.sin (3 * θ) = 3 * Real.cos θ ^ 2 * Real.sin θ - Real.sin θ ^ 3 := by
        rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.cos_two_mul', Real.sin_two_mul]; ring
      rw [Real.cos_sub, hc3, hs3]; ring
    have heq : T ![v, v, v] = M * Real.cos (3 * θ - α) + Real.sin θ ^ 3 * D := by
      rw [hv_exp, hT_xxx, hT_xxw, hT_xww, ← hcos_α, ← hsin_α, htrig]; simp only [D]; ring
    rwa [heq] at hv_le
  set θ₀ : ℝ := α / 3
  set θ₁ : ℝ := (α + 2 * Real.pi) / 3
  set θ₂ : ℝ := (α + 4 * Real.pi) / 3
  have hb0 : M + Real.sin θ₀ ^ 3 * D ≤ C := by
    simpa [θ₀, show 3 * (α / 3) - α = 0 by ring] using hv_bound θ₀
  have hb1 : M + Real.sin θ₁ ^ 3 * D ≤ C := by
    simpa [θ₁, show 3 * ((α + 2 * Real.pi) / 3) - α = 2 * Real.pi by ring] using hv_bound θ₁
  have hb2 : M + Real.sin θ₂ ^ 3 * D ≤ C := by
    have hc4 : Real.cos (4 * Real.pi) = 1 := by
      simpa [show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] using Real.cos_nat_mul_two_pi 2
    simpa [θ₂, show 3 * ((α + 4 * Real.pi) / 3) - α = 4 * Real.pi by ring, hc4] using hv_bound θ₂
  have hsum : Real.sin θ₀ + Real.sin θ₁ + Real.sin θ₂ = 0 := by
    have h1 : θ₁ = θ₀ + 2 * Real.pi / 3 := by simp only [θ₀, θ₁]; ring
    have h2 : Real.sin θ₂ = Real.sin (θ₀ - 2 * Real.pi / 3) := by
      rw [show θ₂ = (θ₀ - 2 * Real.pi / 3) + 2 * Real.pi by simp only [θ₀, θ₂]; ring]
      exact Real.sin_add_two_pi _
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    linarith [congrArg (Real.sin θ₀ * ·) hcos]
  rcases le_or_gt 0 D with hD | hD
  · by_cases hs0 : 0 ≤ Real.sin θ₀
    · linarith [mul_nonneg (pow_nonneg hs0 3) hD]
    · by_cases hs1 : 0 ≤ Real.sin θ₁
      · linarith [mul_nonneg (pow_nonneg hs1 3) hD]
      · linarith [mul_nonneg (pow_nonneg (show 0 ≤ Real.sin θ₂ by linarith) 3) hD]
  · have hcube : ∀ r : ℝ, r ≤ 0 → r ^ 3 ≤ 0 := fun r hr ↦ by nlinarith [sq_nonneg r]
    by_cases hs0 : Real.sin θ₀ ≤ 0
    · linarith [mul_nonneg_of_nonpos_of_nonpos (hcube _ hs0) hD.le]
    · by_cases hs1 : Real.sin θ₁ ≤ 0
      · linarith [mul_nonneg_of_nonpos_of_nonpos (hcube _ hs1) hD.le]
      · linarith [mul_nonneg_of_nonpos_of_nonpos (hcube _ (by linarith)) hD.le]

/-- Step 1 of Banach's trilinear polarization: a unit-sphere maximizer `(a₀, b₀, c₀)` of `T` can
be replaced by a pair `(x, x, c)` on the unit sphere achieving the same value `M`. -/
private lemma exists_unit_pair_eq_max {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (hSymm : IsSymmTrilinear T) {M : ℝ}
    (hmax : ∀ x y z : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → T ![x, y, z] ≤ M)
    {a₀ b₀ c₀ : E} (ha₀ : ‖a₀‖ = 1) (hb₀ : ‖b₀‖ = 1) (hc₀ : ‖c₀‖ = 1)
    (hM_eq : T ![a₀, b₀, c₀] = M) : ∃ x c : E, ‖x‖ = 1 ∧ ‖c‖ = 1 ∧ T ![x, x, c] = M := by
  by_cases hp0 : a₀ + b₀ = 0
  · refine ⟨b₀, -c₀, hb₀, by rw [norm_neg, hc₀], ?_⟩
    have ha_eq : b₀ = -a₀ := eq_neg_of_add_eq_zero_right hp0
    conv_lhs => rw [show ![b₀, b₀, -c₀] = ![(-1 : ℝ) • a₀, b₀, (-1 : ℝ) • c₀] from by
      rw [neg_one_smul, neg_one_smul, ← ha_eq]]
    rw [trilinear_smul_0, trilinear_smul_2, hM_eq]; ring
  · set p : E := a₀ + b₀
    set q : E := a₀ - b₀
    obtain ⟨x, hx, hp_smul⟩ := exists_unit_smul hp0
    refine ⟨x, c₀, hx, hc₀, ?_⟩
    have hpol : T ![p, p, c₀] - T ![q, q, c₀] = 4 * M := by
      have hp_exp : T ![p, p, c₀] = T ![a₀, a₀, c₀] + 2 * T ![a₀, b₀, c₀] + T ![b₀, b₀, c₀] := by
        simp only [p]; rw [trilinear_add_0, trilinear_add_1, trilinear_add_1,
          hSymm.apply_swap_01 b₀ a₀ c₀]; ring
      have hq_exp : T ![q, q, c₀] = T ![a₀, a₀, c₀] - 2 * T ![a₀, b₀, c₀] + T ![b₀, b₀, c₀] := by
        rw [show q = a₀ + (-1 : ℝ) • b₀ by simp [q, sub_eq_add_neg], trilinear_add_0,
          trilinear_add_1, trilinear_add_1, trilinear_smul_1, trilinear_smul_0, trilinear_smul_0,
          trilinear_smul_1, hSymm.apply_swap_01 b₀ a₀ c₀]; ring
      linarith [hM_eq]
    have hpar : ‖p‖ ^ 2 + ‖q‖ ^ 2 = 4 := by
      have h1 := norm_add_sq_real a₀ b₀; have h2 := norm_sub_sq_real a₀ b₀
      rw [ha₀, hb₀] at h1 h2; linarith
    have hp_val : T ![p, p, c₀] = ‖p‖ ^ 2 * T ![x, x, c₀] := by
      conv_lhs => rw [hp_smul]
      rw [trilinear_smul_0, trilinear_smul_1]; ring
    have hq_bound : -T ![q, q, c₀] ≤ ‖q‖ ^ 2 * M := by
      by_cases hq0 : q = 0
      · rw [hq0, norm_zero, T.map_coord_zero (0 : Fin 3) rfl]; norm_num
      · obtain ⟨y, hy, hq_smul⟩ := exists_unit_smul hq0
        have hneg : -T ![q, q, c₀] = ‖q‖ ^ 2 * T ![y, y, -c₀] := by
          conv_lhs => rw [hq_smul]
          rw [show -c₀ = (-1 : ℝ) • c₀ from (neg_one_smul ℝ c₀).symm, trilinear_smul_0,
            trilinear_smul_1, trilinear_smul_2]; ring
        rw [hneg]
        exact mul_le_mul_of_nonneg_left (hmax y y (-c₀) hy hy (by rw [norm_neg, hc₀])) (sq_nonneg _)
    have hsq_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
    have hqm : ‖q‖ ^ 2 * M = 4 * M - ‖p‖ ^ 2 * M := by linear_combination M * hpar
    exact le_antisymm (hmax x x c₀ hx hx hc₀)
      ((mul_le_mul_iff_right₀ hsq_pos).mp (by linarith [hpol, hp_val, hq_bound, hqm]))

/-- Step 2 of Banach's trilinear polarization: a unit-sphere pair `(x, x, c)` achieving positive
maximum `M` satisfies `M ≤ C` whenever `|T ![u, u, u]| ≤ C` on the unit sphere. -/
private lemma max_le_of_unit_pair {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ}
    (hSymm : IsSymmTrilinear T) {C M : ℝ} (hM_pos : 0 < M)
    (hdiag : ∀ u : E, ‖u‖ = 1 → |T ![u, u, u]| ≤ C)
    (hmax : ∀ u v z : E, ‖u‖ = 1 → ‖v‖ = 1 → ‖z‖ = 1 → T ![u, v, z] ≤ M)
    {x c : E} (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) (hM_eq : T ![x, x, c] = M) : M ≤ C := by
  set γ : ℝ := ⟪x, c⟫
  set w₀ : E := c - γ • x
  have hxw₀ : ⟪x, w₀⟫ = 0 := by
    simp only [w₀, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow,
      mul_one, γ, sub_self]
  have hw₀_sq : γ ^ 2 + ‖w₀‖ ^ 2 = 1 := by
    have h1 : ‖c‖ ^ 2 = 1 := by rw [hc, one_pow]
    rw [show c = γ • x + w₀ by simp [w₀], norm_add_sq_real, norm_smul, hx, mul_one,
      Real.norm_eq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real, hxw₀, mul_zero, mul_zero,
      add_zero] at h1
    exact h1
  by_cases hw₀ : w₀ = 0
  · have hc_col : c = γ • x := sub_eq_zero.mp hw₀
    have hγ_abs : |γ| = 1 := by
      have hγ_sq : γ ^ 2 = 1 := by rw [hw₀, norm_zero] at hw₀_sq; linarith
      nlinarith [sq_abs γ, abs_nonneg γ]
    have hM_abs : M = |T ![x, x, x]| := by
      have h1 : M = γ * T ![x, x, x] := by rw [← hM_eq, hc_col, trilinear_smul_2]
      rw [← abs_of_pos hM_pos, h1, abs_mul, hγ_abs, one_mul]
    rw [hM_abs]; exact hdiag x hx
  · set s : ℝ := ‖w₀‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hw₀
    obtain ⟨w, hw, hxw_raw⟩ := exists_unit_smul hw₀
    have hxw : ⟪x, w⟫ = 0 := by
      have h0 : ⟪x, s • w⟫ = 0 := hxw_raw ▸ hxw₀
      rw [inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left hs_pos.ne'
    have hc_decomp : c = γ • x + s • w := by rw [← hxw_raw]; simp [w₀]
    obtain ⟨c_perp, hc_perp_def⟩ : ∃ c_perp : E, c_perp = (-s) • x + γ • w := ⟨_, rfl⟩
    have hc_perp_norm : ‖c_perp‖ = 1 :=
      hc_perp_def ▸ norm_orthonormal_comb hx hw hxw (by linarith [hw₀_sq])
    have hcc_perp : ⟪c, c_perp⟫ = 0 := by
      rw [hc_decomp, hc_perp_def]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm x w, hx, hw, hxw]
      ring
    have hT_cperp : T ![x, x, c_perp] = 0 := by
      refine eq_zero_of_mul_le_sq_mul hM_pos fun t ↦ ?_
      have hden : 0 < 1 + t ^ 2 := by positivity
      set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2); set b : ℝ := 2 * t / (1 + t ^ 2)
      have hab : a ^ 2 + b ^ 2 = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
      have hle := hmax x x (a • c + b • c_perp) hx hx
        (norm_orthonormal_comb hc hc_perp_norm hcc_perp hab)
      rw [trilinear_add_2, trilinear_smul_2, trilinear_smul_2, hM_eq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hden.le
      have hcalc : (1 + t ^ 2) * (a * M + b * T ![x, x, c_perp]) =
          (1 - t ^ 2) * M + 2 * t * T ![x, x, c_perp] := by simp only [a, b]; field_simp [hden.ne']
      linarith
    have hlin1 : γ * T ![x, x, x] + s * T ![x, x, w] = M := by
      rw [← hM_eq, hc_decomp, trilinear_add_2, trilinear_smul_2, trilinear_smul_2]
    have hlin2 : -s * T ![x, x, x] + γ * T ![x, x, w] = 0 := by
      rwa [hc_perp_def, trilinear_add_2, trilinear_smul_2, trilinear_smul_2] at hT_cperp
    have hT_xxx : T ![x, x, x] = γ * M := by
      linear_combination -T ![x, x, x] * hw₀_sq + γ * hlin1 - s * hlin2
    have hT_xxw : T ![x, x, w] = s * M := by
      linear_combination -T ![x, x, w] * hw₀_sq + s * hlin1 + γ * hlin2
    have hT_xwc : T ![x, w, c] = 0 := by
      refine eq_zero_of_cubic_circle_perturbation (sub_nonneg.mpr (hmax w w c hw hw hc)) fun t ↦ ?_
      have hden : 0 < 1 + t ^ 2 := by positivity
      set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2); set b : ℝ := 2 * t / (1 + t ^ 2)
      have hab : a ^ 2 + b ^ 2 = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
      have hunit : ‖a • x + b • w‖ = 1 := norm_orthonormal_comb hx hw hxw hab
      have hle := hmax (a • x + b • w) (a • x + b • w) c hunit hunit hc
      rw [trilinear_add_0, trilinear_add_1, trilinear_add_1, trilinear_smul_0, trilinear_smul_1,
        trilinear_smul_0, trilinear_smul_1, trilinear_smul_0, trilinear_smul_1, trilinear_smul_0,
        trilinear_smul_1, hSymm.apply_swap_01 w x c, hM_eq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 + t ^ 2))
      have hcalc : (1 + t ^ 2) ^ 2 *
          (a * (a * M) + a * (b * T ![x, w, c]) + (b * (a * T ![x, w, c]) +
            b * (b * T ![w, w, c]))) =
          (1 - t ^ 2) ^ 2 * M + 4 * t * (1 - t ^ 2) * T ![x, w, c] +
            4 * t ^ 2 * T ![w, w, c] := by simp only [a, b]; field_simp [hden.ne']; ring
      linarith [show (1 + t ^ 2) ^ 2 * M - (1 - t ^ 2) ^ 2 * M = 4 * t ^ 2 * M by ring]
    have hT_xww : T ![x, w, w] = -γ * M := by
      have hstep : γ * T ![x, w, x] + s * T ![x, w, w] = 0 := by
        simpa only [hc_decomp, trilinear_add_2, trilinear_smul_2] using hT_xwc
      rw [← hSymm.apply_swap_12 x x w, hT_xxw] at hstep
      rcases mul_eq_zero.mp (show s * (T ![x, w, w] + γ * M) = 0 by linarith) with hs0 | h0
      · exact absurd hs0 hs_pos.ne'
      · linarith
    exact le_of_three_angle_diag_bound hSymm hs_pos hw₀_sq hdiag hx hw hxw hT_xxx hT_xxw hT_xww

/-- **Banach's symmetric trilinear polarization theorem** on finite-dimensional real inner product
spaces: if a symmetric continuous trilinear form `T` satisfies `|T ![u, u, u]| ≤ C * ‖u‖ ^ 3`
for all `u : E` (with `0 ≤ C`), then `|T ![u₁, u₂, u₃]| ≤ C * ‖u₁‖ * ‖u₂‖ * ‖u₃‖` for all
`u₁ u₂ u₃ : E`. -/
theorem abs_apply_trilinear_le_of_diag [FiniteDimensional ℝ E]
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ} (hSymm : IsSymmTrilinear T)
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ u : E, |T ![u, u, u]| ≤ C * ‖u‖ ^ 3)
    (u₁ u₂ u₃ : E) :
    |T ![u₁, u₂, u₃]| ≤ C * ‖u₁‖ * ‖u₂‖ * ‖u₃‖ := by
  by_cases hu₁ : u₁ = 0
  · subst hu₁; rw [T.map_coord_zero (0 : Fin 3) rfl, abs_zero, norm_zero]; ring_nf; rfl
  by_cases hu₂ : u₂ = 0
  · subst hu₂; rw [T.map_coord_zero (1 : Fin 3) rfl, abs_zero, norm_zero]; ring_nf; rfl
  by_cases hu₃ : u₃ = 0
  · subst hu₃; rw [T.map_coord_zero (2 : Fin 3) rfl, abs_zero, norm_zero]; ring_nf; rfl
  obtain ⟨e₁, he₁, hs1⟩ := exists_unit_smul hu₁
  obtain ⟨e₂, he₂, hs2⟩ := exists_unit_smul hu₂
  obtain ⟨e₃, he₃, hs3⟩ := exists_unit_smul hu₃
  set S : Set E := Metric.sphere 0 1
  set K : Set (E × E × E) := S ×ˢ (S ×ˢ S)
  have hmem_S : ∀ {v : E}, ‖v‖ = 1 → v ∈ S := fun hv ↦ by simp [S, hv]
  have hK_compact : IsCompact K :=
    (isCompact_sphere 0 1).prod ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1))
  have hφ_cont : Continuous (fun p : E × E × E ↦ T ![p.1, p.2.1, p.2.2]) := by
    refine T.cont.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  obtain ⟨⟨a₀, b₀, c₀⟩, ⟨ha₀S, hb₀S, hc₀S⟩, hmax_K⟩ :=
    hK_compact.exists_isMaxOn ⟨(e₁, e₂, e₃), hmem_S he₁, hmem_S he₂, hmem_S he₃⟩
      hφ_cont.continuousOn
  set M : ℝ := T ![a₀, b₀, c₀]
  have hmax : ∀ x y z : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → T ![x, y, z] ≤ M :=
    fun x y z hx hy hz ↦ isMaxOn_iff.mp hmax_K (x, y, z) ⟨hmem_S hx, hmem_S hy, hmem_S hz⟩
  have hM_le_C : M ≤ C := by
    rcases le_or_gt M 0 with hM0 | hM_pos
    · exact hM0.trans hC
    · obtain ⟨x, c, hx, hc, hxc⟩ := exists_unit_pair_eq_max hSymm hmax
        (by simpa [S] using ha₀S) (by simpa [S] using hb₀S) (by simpa [S] using hc₀S) rfl
      exact max_le_of_unit_pair hSymm hM_pos (fun u hu ↦ by simpa [hu] using hdiag u)
        hmax hx hc hxc
  have he_abs : |T ![e₁, e₂, e₃]| ≤ C := by
    rw [abs_le]
    refine ⟨?_, (hmax e₁ e₂ e₃ he₁ he₂ he₃).trans hM_le_C⟩
    have hneg : -T ![e₁, e₂, e₃] = T ![-e₁, e₂, e₃] := by
      rw [show -e₁ = (-1 : ℝ) • e₁ from (neg_one_smul ℝ e₁).symm, trilinear_smul_0]; ring
    linarith [(hmax (-e₁) e₂ e₃ (by rw [norm_neg, he₁]) he₂ he₃).trans hM_le_C]
  have hscale : T ![u₁, u₂, u₃] = ‖u₁‖ * ‖u₂‖ * ‖u₃‖ * T ![e₁, e₂, e₃] := by
    conv_lhs => rw [hs1, hs2, hs3]
    rw [trilinear_smul_0, trilinear_smul_1, trilinear_smul_2]; ring
  have hprod_pos : 0 < ‖u₁‖ * ‖u₂‖ * ‖u₃‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hu₂)) (norm_pos_iff.mpr hu₃)
  rw [hscale, abs_mul, abs_of_pos hprod_pos]
  exact (mul_le_mul_of_nonneg_left he_abs hprod_pos.le).trans_eq (by ring)

/-- Operator-norm form of Banach's symmetric trilinear polarization theorem on finite-dimensional
real inner product spaces: `‖T‖ ≤ C` whenever `|T ![u, u, u]| ≤ C * ‖u‖ ^ 3`. -/
theorem IsSymmTrilinear.opNorm_le_of_diag [FiniteDimensional ℝ E]
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ} (hSymm : IsSymmTrilinear T)
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ u : E, |T ![u, u, u]| ≤ C * ‖u‖ ^ 3) : ‖T‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m ↦ ?_
  rw [Real.norm_eq_abs, Fin.prod_univ_three]
  conv_lhs => rw [show m = ![m 0, m 1, m 2] from by ext i; fin_cases i <;> rfl]
  exact (abs_apply_trilinear_le_of_diag hSymm hC hdiag (m 0) (m 1) (m 2)).trans_eq (by ring)

end BanachTrilinear

/-! ### 3. Positive-Definite Hessian-Metric Specialization -/

section PosDefMetric

/-- Polarization of a symmetric continuous trilinear form `T` on `EuclideanSpace ℝ ι` with respect
to the local inner-product norm induced by a positive-definite matrix `H`: if
`|T ![u, u, u]| ≤ C * (uᵀ H u) ^ (3 / 2)` for all `u`, then
`|T ![u₁, u₂, u₃]| ≤ C * √(u₁ᵀ H u₁) * √(u₂ᵀ H u₂) * √(u₃ᵀ H u₃)`. -/
theorem abs_apply_trilinear_le_of_posDef_diag {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ ι) ℝ}
    (hSymm : IsSymmTrilinear T) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ u : EuclideanSpace ℝ ι,
      |T ![u, u, u]| ≤ C * (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2))
    (u₁ u₂ u₃ : EuclideanSpace ℝ ι) :
    |T ![u₁, u₂, u₃]| ≤
      C * Real.sqrt (u₁.ofLp ⬝ᵥ (H *ᵥ u₁.ofLp)) *
        Real.sqrt (u₂.ofLp ⬝ᵥ (H *ᵥ u₂.ofLp)) *
        Real.sqrt (u₃.ofLp ⬝ᵥ (H *ᵥ u₃.ofLp)) := by
  classical
  set b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hH.isHermitian.eigenvectorBasis
  set lam : ι → ℝ := hH.isHermitian.eigenvalues
  have hlam_pos : ∀ i : ι, 0 < lam i := hH.eigenvalues_pos
  have hsqrt_pos : ∀ i : ι, 0 < Real.sqrt (lam i) := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    ∑ i : ι, (Real.sqrt (lam i))⁻¹ • (innerSL ℝ (b i)).smulRight (b i)
  have hL_apply : ∀ v : EuclideanSpace ℝ ι,
      L v = ∑ i : ι, ((Real.sqrt (lam i))⁻¹ * ⟪b i, v⟫) • b i := fun v ↦ by simp [L, smul_smul]
  have hL_basis : ∀ j : ι, L (b j) = (Real.sqrt (lam j))⁻¹ • b j := fun j ↦ by
    rw [hL_apply]; simp [b.inner_eq_ite]
  let S_map : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun u ↦ ∑ j : ι, (Real.sqrt (lam j) * ⟪b j, u⟫) • b j
  have hLS : ∀ u : EuclideanSpace ℝ ι, L (S_map u) = u := fun u ↦ by
    simp only [S_map, map_sum, map_smul, hL_basis, smul_smul]
    have hcancel : ∀ j : ι, Real.sqrt (lam j) * ⟪b j, u⟫ * (Real.sqrt (lam j))⁻¹ = ⟪b j, u⟫ :=
      fun j ↦ by field_simp [(hsqrt_pos j).ne']
    simp_rw [hcancel]; exact b.sum_repr' u
  have hquad_L : ∀ v : EuclideanSpace ℝ ι, (L v).ofLp ⬝ᵥ (H *ᵥ (L v).ofLp) = ‖v‖ ^ 2 := fun v ↦ by
    set c : ι → ℝ := fun i ↦ (Real.sqrt (lam i))⁻¹ * ⟪b i, v⟫
    have hLv : L v = ∑ i : ι, c i • b i := hL_apply v
    have hLv_ofLp : (L v).ofLp = ∑ i : ι, c i • (b i).ofLp := by
      rw [hLv]; ext k; simp [Finset.sum_apply]
    have hmulVec : H *ᵥ (L v).ofLp = ∑ i : ι, (c i * lam i) • (b i).ofLp := by
      rw [hLv_ofLp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hH.isHermitian.mulVec_eigenvectorBasis i, smul_smul]
    rw [show (L v).ofLp ⬝ᵥ (H *ᵥ (L v).ofLp) = ⟪L v, WithLp.toLp 2 (H *ᵥ (L v).ofLp)⟫ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
      hmulVec, WithLp.toLp_sum]
    simp only [WithLp.toLp_smul, WithLp.toLp_ofLp]
    rw [hLv, sum_inner]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_sq_inner_right v)
    rw [inner_sum]
    have hinner : ∑ j : ι, ⟪c i • b i, (c j * lam j) • b j⟫ = c i * (c i * lam i) := by
      simp [inner_smul_left, inner_smul_right, b.inner_eq_ite]; ring
    rw [hinner]
    simp only [c]
    have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_pos i).le
    field_simp [(hsqrt_pos i).ne']; nlinarith [hsq]
  set T' : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ ι) ℝ :=
    T.compContinuousLinearMap (fun _ : Fin 3 ↦ L)
  have hT'_apply : ∀ x y z : EuclideanSpace ℝ ι, T' ![x, y, z] = T ![L x, L y, L z] :=
    fun x y z ↦ by
      change T (fun k ↦ L (![x, y, z] k)) = T ![L x, L y, L z]
      congr 1; ext k; fin_cases k <;> rfl
  have hT'_diag : ∀ v : EuclideanSpace ℝ ι, |T' ![v, v, v]| ≤ C * ‖v‖ ^ 3 := fun v ↦ by
    rw [hT'_apply]
    refine (hdiag (L v)).trans_eq ?_
    rw [hquad_L v, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg v),
      show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hnorm_S : ∀ u : EuclideanSpace ℝ ι,
      ‖S_map u‖ = Real.sqrt (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) := fun u ↦ by
    have hq := hquad_L (S_map u); rw [hLS u] at hq
    rw [hq, Real.sqrt_sq (norm_nonneg (S_map u))]
  have hmain := abs_apply_trilinear_le_of_diag (hSymm.compContinuousLinearMap L) hC hT'_diag
    (S_map u₁) (S_map u₂) (S_map u₃)
  rwa [hT'_apply, hLS u₁, hLS u₂, hLS u₃, hnorm_S u₁, hnorm_S u₂, hnorm_S u₃] at hmain

end PosDefMetric

/-! ### 4. Concrete 2D Witnesses (Harmonic Attainment & Non-Symmetric Counterexample) -/

section Witnesses

private lemma mkPiAlgebraFin_comp_proj_apply (i j k : Fin 2)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
      ![EuclideanSpace.proj i, EuclideanSpace.proj j, EuclideanSpace.proj k]) ![u, v, w] =
      u i * v j * w k := by
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, EuclideanSpace.coe_proj]
  ring

/-- The symmetric harmonic cubic trilinear form on `EuclideanSpace ℝ (Fin 2)` polarizing
`u ↦ u₀³ - 3 u₀ u₁²` (`Re(z₁ z₂ z₃)` under `ℝ² ≅ ℂ`). -/
noncomputable def harmonicCubicTrilinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
    ![EuclideanSpace.proj 0, EuclideanSpace.proj 0, EuclideanSpace.proj 0] -
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 1] +
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 1, EuclideanSpace.proj 0, EuclideanSpace.proj 1] +
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 1, EuclideanSpace.proj 1, EuclideanSpace.proj 0])

theorem harmonicCubicTrilinear_def :
    harmonicCubicTrilinear =
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 0, EuclideanSpace.proj 0, EuclideanSpace.proj 0] -
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
          ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 1] +
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
          ![EuclideanSpace.proj 1, EuclideanSpace.proj 0, EuclideanSpace.proj 1] +
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
          ![EuclideanSpace.proj 1, EuclideanSpace.proj 1, EuclideanSpace.proj 0]) := by rfl

@[simp, grind =]
theorem harmonicCubicTrilinear_apply (u v w : EuclideanSpace ℝ (Fin 2)) :
    harmonicCubicTrilinear ![u, v, w] =
      u 0 * v 0 * w 0 - (u 0 * v 1 * w 1 + u 1 * v 0 * w 1 + u 1 * v 1 * w 0) := by
  simp only [harmonicCubicTrilinear, sub_apply, add_apply, mkPiAlgebraFin_comp_proj_apply]

/-- `Optimization.harmonicCubicTrilinear` is a symmetric continuous trilinear form. -/
theorem isSymmTrilinear_harmonicCubicTrilinear : IsSymmTrilinear harmonicCubicTrilinear := by
  rw [isSymmTrilinear_iff_swap]
  exact ⟨fun u v w ↦ by simp only [harmonicCubicTrilinear_apply]; ring,
    fun u v w ↦ by simp only [harmonicCubicTrilinear_apply]; ring⟩

/-- Sharp diagonal bound `|harmonicCubicTrilinear ![u, u, u]| ≤ ‖u‖ ^ 3` (`u₀³ - 3 u₀ u₁²`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem abs_harmonicCubicTrilinear_diag_le (u : EuclideanSpace ℝ (Fin 2)) :
    |harmonicCubicTrilinear ![u, u, u]| ≤ ‖u‖ ^ 3 := by
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hpow : |harmonicCubicTrilinear ![u, u, u]| ^ 2 ≤ (‖u‖ ^ 3) ^ 2 := by
    rw [sq_abs, harmonicCubicTrilinear_apply, show (‖u‖ ^ 3) ^ 2 = (‖u‖ ^ 2) ^ 3 by ring, hnorm_sq]
    nlinarith [sq_nonneg (u 1 * (3 * u 0 ^ 2 - u 1 ^ 2))]
  exact (sq_le_sq₀ (abs_nonneg _) (pow_nonneg (norm_nonneg u) 3)).mp hpow

/-- Positive attainment witness: `Optimization.harmonicCubicTrilinear` satisfies
`|T ![u, u, u]| ≤ ‖u‖ ^ 3` everywhere and attains equality `T ![u₁, u₂, u₃] = 1` at three pairwise
non-collinear unit vectors `u₁ = (1, 0)`, `u₂ = (3/5, 4/5)`, `u₃ = (3/5, -4/5)`. -/
theorem exists_noncollinear_harmonicCubicTrilinear_eq_one :
    IsSymmTrilinear harmonicCubicTrilinear ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), |harmonicCubicTrilinear ![u, u, u]| ≤ ‖u‖ ^ 3) ∧
      ∃ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2),
        ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
        (∀ c : ℝ, u₁ ≠ c • u₂ ∧ u₁ ≠ c • u₃ ∧ u₂ ≠ c • u₃) ∧
        harmonicCubicTrilinear ![u₁, u₂, u₃] = 1 := by
  refine ⟨isSymmTrilinear_harmonicCubicTrilinear, abs_harmonicCubicTrilinear_diag_le, ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let u₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -(4 / 5)]
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 ^ 2 + v 1 ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using hv
    nlinarith [norm_nonneg v]
  refine ⟨u₁, u₂, u₃, hnorm u₁ (by simp [u₁]), hnorm u₂ (by simp [u₂]; norm_num),
    hnorm u₃ (by simp [u₃]; norm_num), fun c ↦ ⟨?_, ?_, ?_⟩,
    by simp [harmonicCubicTrilinear_apply, u₁, u₂, u₃]; norm_num⟩
  · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u₁, u₂] at h0 h1; linarith
  · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u₁, u₃] at h0 h1; linarith
  · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [u₂, u₃] at h0 h1; linarith

/-- Non-symmetric continuous trilinear form `T ![u, v, w] = u₀ v₁ w₀ - u₁ v₀ w₀` on
`EuclideanSpace ℝ (Fin 2)` whose diagonal `T ![u, u, u]` vanishes identically. -/
noncomputable def skewCubicTrilinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
    ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 0] -
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
    ![EuclideanSpace.proj 1, EuclideanSpace.proj 0, EuclideanSpace.proj 0]

theorem skewCubicTrilinear_def :
    skewCubicTrilinear =
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 0] -
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 ℝ).compContinuousLinearMap
        ![EuclideanSpace.proj 1, EuclideanSpace.proj 0, EuclideanSpace.proj 0] := by rfl

@[simp, grind =]
theorem skewCubicTrilinear_apply (u v w : EuclideanSpace ℝ (Fin 2)) :
    skewCubicTrilinear ![u, v, w] = u 0 * v 1 * w 0 - u 1 * v 0 * w 0 := by
  simp only [skewCubicTrilinear, sub_apply, mkPiAlgebraFin_comp_proj_apply]

/-- `Optimization.skewCubicTrilinear` vanishes identically along the diagonal `(u, u, u)`. -/
@[grind =]
theorem skewCubicTrilinear_diag_eq_zero (u : EuclideanSpace ℝ (Fin 2)) :
    skewCubicTrilinear ![u, u, u] = 0 := by
  simp only [skewCubicTrilinear_apply]; ring

/-- `Optimization.skewCubicTrilinear` is not symmetric. -/
theorem not_isSymmTrilinear_skewCubicTrilinear : ¬ IsSymmTrilinear skewCubicTrilinear := by
  intro hSymm
  have h := hSymm.apply_swap_01 (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1])
    (WithLp.toLp 2 ![1, 0])
  simp [skewCubicTrilinear_apply] at h; norm_num at h

/-- Symmetry-sharpness counterexample: `Optimization.skewCubicTrilinear` has identically zero
diagonal (`C = 0`), fails `IsSymmTrilinear`, and evaluates to `1` on unit vectors `(e₀, e₁, e₀)`. -/
theorem exists_unit_skewCubicTrilinear_eq_one :
    (∀ u : EuclideanSpace ℝ (Fin 2), skewCubicTrilinear ![u, u, u] = 0) ∧
      ¬ IsSymmTrilinear skewCubicTrilinear ∧
      ∃ e₀ e₁ : EuclideanSpace ℝ (Fin 2),
        ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ skewCubicTrilinear ![e₀, e₁, e₀] = 1 := by
  refine ⟨skewCubicTrilinear_diag_eq_zero, not_isSymmTrilinear_skewCubicTrilinear, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  exact ⟨e₀, e₁, he₀, he₁, by simp [skewCubicTrilinear_apply, e₀, e₁]⟩

end Witnesses

end Optimization

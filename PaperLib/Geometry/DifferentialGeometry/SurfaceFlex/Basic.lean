module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Higher-Order Infinitesimal Flexes and Rembs's Differential System

This module develops the classical Rembs (1932) and Efimov (1948) theory of higher-order
infinitesimal flexes of smooth boundaryless immersed submanifolds in a real inner product space,
proving the equivalence between the geometric curve-length $o(t^n)$ condition and Rembs's
hierarchy of quadratic partial differential equations:

1. **Polynomial deformations (`Manifold.polyDeformation`)**:
   $x_t(p) = x(p) + \sum_{k=0}^{n-1} 2 t^{k+1} \xi_k(p)$, low-order specializations, smoothness
   (`Manifold.contMDiff_polyDeformation`), and differential linearity
   (`Manifold.mfderiv_polyDeformation`).
2. **Curve arc length and `Manifold.pathELength` bridge (`Manifold.curveArcLength`)**:
   Bochner arc length on `[a, b]`, interior-derivative representation
   (`Manifold.curveArcLength_eq_integral_deriv`), $C^1$ integrability
   (`Manifold.integrableOn_norm_derivWithin_Icc`), finiteness
   (`Manifold.pathELength_ne_top_of_contDiffOn`), and agreement with
   `(Manifold.pathELength 𝓘(ℝ, V) γ a b).toReal` (`Manifold.curveArcLength_eq_toReal_pathELength`).
3. **Geometric $n$-th order flexes and Rembs's system (`Manifold.IsNthOrderFlex`,
   `Manifold.rembsJetQuad`, `Manifold.IsNthOrderFlexDiffEq`)**:
   arc-length stationarity $o(t^n)$, Rembs's quadratic jet forms, and equivalence with first
   fundamental form variation $o(t^n)$
   (`Manifold.isNthOrderFlexDiffEq_iff_firstFundForm_isLittleO`).
4. **Rembs's Equivalence Theorem and coordinate PDEs (`Manifold.isNthOrderFlex_iff_diffEq`,
   `Manifold.isFirstOrderFlex_iff_coordPDE`)**:
   `IsNthOrderFlex I x ξ ↔ IsNthOrderFlexDiffEq I x ξ` for smooth immersions of finite-dimensional
   boundaryless manifolds, sufficiency of globally smooth curves
   (`Manifold.isNthOrderFlex_iff_forall_contMDiff`), truncation (`Manifold.IsNthOrderFlex.take`),
   first- and second-order flex APIs, polarization, and 2D Euclidean coordinate PDEs.

## Main declarations

- `Manifold.polyDeformation`, `Manifold.polyDeformation_def`, `Manifold.polyDeformation_apply`,
  `Manifold.polyDeformation_zero_time`, `Manifold.polyDeformation_fin_zero`,
  `Manifold.polyDeformation_fin_one`, `Manifold.polyDeformation_fin_two`,
  `Manifold.contMDiff_polyDeformation`, `Manifold.mfderiv_polyDeformation`.
- `Manifold.curveArcLength`, `Manifold.curveArcLength_def`, `Manifold.curveArcLength_self`,
  `Manifold.curveArcLength_of_lt`, `Manifold.curveArcLength_nonneg`,
  `Manifold.curveArcLength_eq_integral_deriv`, `Manifold.integrableOn_norm_derivWithin_Icc`,
  `Manifold.pathELength_ne_top_of_contDiffOn`, `Manifold.curveArcLength_eq_toReal_pathELength`.
- `Manifold.IsNthOrderFlex`, `Manifold.isNthOrderFlex_def`, `Manifold.isNthOrderFlex_iff`,
  `Manifold.IsNthOrderFlex.contMDiff`, `Manifold.IsNthOrderFlex.take`.
- `Manifold.rembsJetQuad`, `Manifold.rembsJetQuad_def`, `Manifold.rembsJetQuad_fin_one`,
  `Manifold.rembsJetQuad_fin_two_zero`, `Manifold.rembsJetQuad_fin_two_one`,
  `Manifold.IsNthOrderFlexDiffEq`, `Manifold.isNthOrderFlexDiffEq_def`,
  `Manifold.isNthOrderFlexDiffEq_iff`,
  `Manifold.isNthOrderFlexDiffEq_iff_firstFundForm_isLittleO`.
- `Manifold.isNthOrderFlex_iff_diffEq`, `Manifold.isNthOrderFlex_iff_forall_contMDiff`,
  `Manifold.isNthOrderFlex_iff_firstFundForm_isLittleO`.
- `Manifold.IsFirstOrderFlex`, `Manifold.isFirstOrderFlex_def`, `Manifold.isFirstOrderFlex_iff`,
  `Manifold.IsFirstOrderFlex.contMDiff`, `Manifold.IsSecondOrderFlex`,
  `Manifold.isSecondOrderFlex_def`, `Manifold.isSecondOrderFlex_iff`,
  `Manifold.IsSecondOrderFlex.contMDiff_left`, `Manifold.IsSecondOrderFlex.contMDiff_right`,
  `Manifold.IsSecondOrderFlex.isFirstOrderFlex`, `Manifold.ExtendsToSecondOrderFlex`,
  `Manifold.extendsToSecondOrderFlex_def`, `Manifold.extendsToSecondOrderFlex_iff`,
  `Manifold.IsSecondOrderFlex.extendsToSecondOrderFlex`,
  `Manifold.isFirstOrderFlex_iff_inner_mfderiv_eq_zero`,
  `Manifold.isFirstOrderFlex_iff_symm_inner_mfderiv_eq_zero`,
  `Manifold.isSecondOrderFlex_iff_inner_mfderiv_eq_zero`,
  `Manifold.isFirstOrderFlex_iff_coordPDE`.

## References

* Victor Alexandrov, *A note on the first-order flexes of smooth surfaces which are tangent to
  the set of all nonrigid surfaces*, arXiv:2109.03503 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeasureTheory Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace Manifold

/-! ### Polynomial deformations -/

section PolyDeformation

/-- The $n$-th order polynomial deformation
$x_t(p) = x(p) + \sum_{k=0}^{n-1} 2 t^{k+1} \xi_k(p)$ associated with `x : M → V` and
`ξ : Fin n → M → V`. -/
def polyDeformation {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V) {n : ℕ}
    (ξ : Fin n → M → V) (t : ℝ) (p : M) : V :=
  x p + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • ξ k p

/-- Definitional unfolding of `Manifold.polyDeformation`. -/
theorem polyDeformation_def {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V) {n : ℕ}
    (ξ : Fin n → M → V) (t : ℝ) (p : M) :
    polyDeformation x ξ t p = x p + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • ξ k p := rfl

@[simp, grind =]
theorem polyDeformation_apply {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V) {n : ℕ}
    (ξ : Fin n → M → V) (t : ℝ) (p : M) :
    polyDeformation x ξ t p = x p + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • ξ k p := rfl

@[simp]
theorem polyDeformation_zero_time {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V)
    {n : ℕ} (ξ : Fin n → M → V) : polyDeformation x ξ 0 = x := by funext p; simp

@[simp]
theorem polyDeformation_fin_zero {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V)
    (ξ : Fin 0 → M → V) (t : ℝ) : polyDeformation x ξ t = x := by funext p; simp

@[simp]
theorem polyDeformation_fin_one {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V)
    (ξ : Fin 1 → M → V) (t : ℝ) :
    polyDeformation x ξ t = fun p ↦ x p + (2 * t) • ξ 0 p := by funext p; simp

@[simp]
theorem polyDeformation_fin_two {M V : Type*} [AddCommMonoid V] [Module ℝ V] (x : M → V)
    (ξ : Fin 2 → M → V) (t : ℝ) :
    polyDeformation x ξ t = fun p ↦ x p + (2 * t) • ξ 0 p + (2 * t ^ 2) • ξ 1 p := by
  funext p; simp [Fin.sum_univ_two, add_assoc]

end PolyDeformation

section PolyDeformationCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `x` and every `ξ k` are `C^r`, then `polyDeformation x ξ t` is `C^r` for every `t : ℝ`. -/
theorem contMDiff_polyDeformation {r : ℕ∞ω} {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : ContMDiff I 𝓘(ℝ, V) r x) (hξ : ∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) r (ξ k)) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, V) r (polyDeformation x ξ t) := by
  have heq : polyDeformation x ξ t =
      fun p ↦ x p + ∑ k ∈ Finset.univ, ((fun w : V ↦ (2 * t ^ (k.val + 1)) • w) ∘ ξ k) p := rfl
  rw [heq]
  exact hx.add (ContMDiff.sum fun k _ ↦
    (contMDiff_iff_contDiff.mpr (contDiff_const_smul (2 * t ^ (k.val + 1)))).comp (hξ k))

/-- Linearity of the manifold differential across `polyDeformation`:
$d(x_t)_p(v) = dx_p(v) + \sum_{k=0}^{n-1} 2 t^{k+1} d(\xi_k)_p(v)$. -/
theorem mfderiv_polyDeformation {x : M → V} {n : ℕ} {ξ : Fin n → M → V} {p : M}
    (hx : MDifferentiableAt I 𝓘(ℝ, V) x p)
    (hξ : ∀ k : Fin n, MDifferentiableAt I 𝓘(ℝ, V) (ξ k) p) (t : ℝ) (v : TangentSpace I p) :
    (by exact mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p v) =
      (by exact mfderiv I 𝓘(ℝ, V) x p v) +
        ∑ k : Fin n, (2 * t ^ (k.val + 1)) • (mfderiv I 𝓘(ℝ, V) (ξ k) p v : V) := by
  have heq : polyDeformation x ξ t = x + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • ξ k := by
    funext q; simp [Finset.sum_apply]
  let Lx : TangentSpace I p →L[ℝ] V := mfderiv I 𝓘(ℝ, V) x p
  let Lξ : Fin n → TangentSpace I p →L[ℝ] V := fun k ↦ mfderiv I 𝓘(ℝ, V) (ξ k) p
  let Lp : TangentSpace I p →L[ℝ] V := mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p
  have hd : HasMFDerivAt I 𝓘(ℝ, V) (polyDeformation x ξ t) p
      (Lx + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • Lξ k) := by
    rw [heq]
    exact hx.hasMFDerivAt.add
      (HasMFDerivAt.sum fun k _ ↦ (hξ k).hasMFDerivAt.const_smul (2 * t ^ (k.val + 1)))
  have hmf : Lp = Lx + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • Lξ k := hd.mfderiv
  have hv := DFunLike.congr_fun hmf v
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply] at hv
  exact hv

end PolyDeformationCalculus

/-! ### Curve arc length and bridge to `Manifold.pathELength` -/

section CurveArcLength

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real-valued Bochner arc length $\int_{s \in [a, b]} \|\gamma'_{[a,b]}(s)\|$ of a curve
`γ : ℝ → V` over `[a, b]`. -/
noncomputable def curveArcLength (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ s in Set.Icc a b, ‖derivWithin γ (Set.Icc a b) s‖

/-- Definitional unfolding of `Manifold.curveArcLength`. -/
theorem curveArcLength_def (γ : ℝ → V) (a b : ℝ) :
    curveArcLength γ a b = ∫ s in Set.Icc a b, ‖derivWithin γ (Set.Icc a b) s‖ := rfl

@[simp]
theorem curveArcLength_self (γ : ℝ → V) (a : ℝ) : curveArcLength γ a a = 0 := by
  simp [curveArcLength_def]

/-- When `b < a`, the interval `[a, b]` is empty and `curveArcLength γ a b = 0`. -/
theorem curveArcLength_of_lt (γ : ℝ → V) {a b : ℝ} (hab : b < a) :
    curveArcLength γ a b = 0 := by
  rw [curveArcLength_def, Set.Icc_eq_empty hab.not_ge, MeasureTheory.setIntegral_empty]

/-- Curve arc length is always nonnegative. -/
theorem curveArcLength_nonneg (γ : ℝ → V) (a b : ℝ) : 0 ≤ curveArcLength γ a b :=
  MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _

/-- Because `{a, b}` has measure zero and `[a, b]` is a neighborhood of every `s ∈ (a, b)`,
`curveArcLength` equals `∫ s in Set.Icc a b, ‖deriv γ s‖`. -/
theorem curveArcLength_eq_integral_deriv (γ : ℝ → V) (a b : ℝ) :
    curveArcLength γ a b = ∫ s in Set.Icc a b, ‖deriv γ s‖ := by
  rw [curveArcLength_def, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    congrArg norm (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))

/-- For `γ : ℝ → V` that is `C¹` on `[a, b]`, `s ↦ ‖derivWithin γ (Icc a b) s‖` is integrable on
`[a, b]`. -/
theorem integrableOn_norm_derivWithin_Icc {γ : ℝ → V} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    IntegrableOn (fun s ↦ ‖derivWithin γ (Set.Icc a b) s‖) (Set.Icc a b) := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [Set.Icc_eq_empty hba.not_ge]; exact integrableOn_empty
  · rw [Set.Icc_self]; exact integrableOn_singleton (hx := by simp)
  · exact (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_Icc

private theorem integrableOn_norm_deriv_Ioo {γ : ℝ → V} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    IntegrableOn (fun s ↦ ‖deriv γ s‖) (Set.Ioo a b) := by
  have h1 : IntegrableOn (fun s ↦ ‖derivWithin γ (Set.Icc a b) s‖) (Set.Ioo a b) := by
    simpa only [IntegrableOn, MeasureTheory.restrict_Ioo_eq_restrict_Icc] using
      integrableOn_norm_derivWithin_Icc hγ
  exact h1.congr_fun (fun s hs ↦
    congrArg norm (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))) measurableSet_Ioo

end CurveArcLength

section PathELengthBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem pathELength_eq_lintegral_enorm_derivWithin (γ : ℝ → V) (a b : ℝ) :
    Manifold.pathELength 𝓘(ℝ, V) γ a b =
      ∫⁻ s in Set.Icc a b, ‖derivWithin γ (Set.Icc a b) s‖ₑ := by
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin, eNorm_tangentSpace_vectorSpace]
  refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  change ‖(fderivWithin ℝ γ (Set.Icc a b) s : ℝ → V) 1‖ₑ = ‖derivWithin γ (Set.Icc a b) s‖ₑ
  rw [fderivWithin_derivWithin]

/-- A `C¹` curve on `[a, b]` into a real inner product space has finite `Manifold.pathELength`. -/
theorem pathELength_ne_top_of_contDiffOn {γ : ℝ → V} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    Manifold.pathELength 𝓘(ℝ, V) γ a b ≠ ⊤ := by
  rw [pathELength_eq_lintegral_enorm_derivWithin]
  have hint := (integrableOn_norm_derivWithin_Icc hγ).2
  rw [hasFiniteIntegral_iff_eNorm] at hint
  simpa only [eNorm_norm] using hint.ne

/-- For a `C¹` curve on `[a, b]` into a real inner product space, `curveArcLength` agrees with
`(Manifold.pathELength 𝓘(ℝ, V) γ a b).toReal`. -/
theorem curveArcLength_eq_toReal_pathELength {γ : ℝ → V} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    curveArcLength γ a b = (Manifold.pathELength 𝓘(ℝ, V) γ a b).toReal := by
  rw [curveArcLength_def, pathELength_eq_lintegral_enorm_derivWithin,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_norm_derivWithin_Icc hγ).aestronglyMeasurable]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by rw [← ofReal_norm]

end PathELengthBridge

/-! ### Inner-product polynomial expansion helpers -/

section VectorExpansion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def vecRembsQuad (v₀ : V) {n : ℕ} (w : Fin n → V) (m : Fin n) : ℝ :=
  ⟪v₀, w m⟫_ℝ + ∑ j : Fin m.val, ⟪w ⟨j.val, j.isLt.trans m.isLt⟩, w ⟨m.val - 1 - j.val, by omega⟩⟫_ℝ

private theorem isLittleO_pow_of_abs_le_mul_pow {f : ℝ → ℝ} {m : ℕ} {C : ℝ}
    (hf : ∀ᶠ t in 𝓝 0, |f t| ≤ C * |t| ^ (m + 1)) : f =o[𝓝 0] (fun t ↦ t ^ m) := by
  have hO : f =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) :=
    IsBigO.of_bound C (by filter_upwards [hf] with t ht; simpa [Real.norm_eq_abs, abs_pow] using ht)
  exact hO.trans_isLittleO (by
    simpa [pow_succ'] using
      (isLittleO_id_one : (fun t : ℝ ↦ t) =o[𝓝 0] fun _ : ℝ ↦ (1 : ℝ)).mul_isBigO
        (isBigO_refl (fun t : ℝ ↦ t ^ m) (𝓝 0)))

private theorem tendsto_div_pow_nhdsNE_zero_of_isLittleO {f : ℝ → ℝ} {n m : ℕ} (hm : m < n)
    (ho : f =o[𝓝 0] (fun t ↦ t ^ n)) :
    Tendsto (fun t : ℝ ↦ f t / t ^ (m + 1)) (𝓝[≠] 0) (𝓝 0) := by
  have ho' : Tendsto (fun t : ℝ ↦ f t / t ^ n) (𝓝[≠] 0) (𝓝 0) :=
    ho.tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hmul := ho'.mul (((continuous_pow (n - (m + 1))).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ)))
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have hpow : t ^ n = t ^ (m + 1) * t ^ (n - (m + 1)) := by rw [← pow_add]; congr 1; omega
  rw [hpow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ ht0)]

private theorem norm_sq_add_poly_sum_sub (v₀ : V) {n : ℕ} (w : Fin n → V) (t : ℝ) :
    ‖v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ ^ 2 - ‖v₀‖ ^ 2 =
      (∑ m : Fin n, 4 * t ^ (m.val + 1) * vecRembsQuad v₀ w m) +
        t ^ (n + 1) *
          ∑ q ∈ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
              (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1),
            4 * t ^ (q.1.val + q.2.val + 1 - n) * ⟪w q.1, w q.2⟫_ℝ := by
  rw [norm_add_sq_real, add_assoc, add_sub_cancel_left]
  have hlin : 2 * ⟪v₀, ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k⟫_ℝ =
      ∑ m : Fin n, 4 * t ^ (m.val + 1) * ⟪v₀, w m⟫_ℝ := by
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_smul_right]; ring
  have hquad : ‖∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ ^ 2 =
      ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
        4 * t ^ (q.1.val + q.2.val + 2) * ⟪w q.1, w q.2⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]; rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    have hpow : t ^ (q.1.val + 1) * t ^ (q.2.val + 1) = t ^ (q.1.val + q.2.val + 2) := by
      rw [← pow_add]; congr 1; omega
    linear_combination 4 * ⟪w q.1, w q.2⟫_ℝ * hpow
  rw [hlin, hquad, ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
    (fun q : Fin n × Fin n ↦ q.1.val + q.2.val + 1 < n)]
  have hlow : (∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin n × Fin n ↦ q.1.val + q.2.val + 1 < n),
          4 * t ^ (q.1.val + q.2.val + 2) * ⟪w q.1, w q.2⟫_ℝ) =
      ∑ m : Fin n, 4 * t ^ (m.val + 1) *
        ∑ j : Fin m.val, ⟪w ⟨j.val, j.isLt.trans m.isLt⟩, w ⟨m.val - 1 - j.val, by omega⟩⟫_ℝ := by
    symm; simp_rw [Finset.mul_sum]
    refine (Finset.sum_sigma (Finset.univ : Finset (Fin n))
      (fun m : Fin n ↦ (Finset.univ : Finset (Fin m.val)))
      (fun x ↦ 4 * t ^ (x.1.val + 1) *
        ⟪w ⟨x.2.val, x.2.isLt.trans x.1.isLt⟩, w ⟨x.1.val - 1 -
          x.2.val, by omega⟩⟫_ℝ)).symm.trans ?_
    refine Finset.sum_bij
      (fun x _ ↦ (⟨x.2.val, x.2.isLt.trans x.1.isLt⟩, ⟨x.1.val - 1 - x.2.val, by omega⟩))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, by dsimp; have := x.2.isLt; have := x.1.isLt; omega⟩)
      (fun x₁ _ x₂ _ h ↦ by
        have h1 : x₁.2.val = x₂.2.val := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h
        have h2 : x₁.1.val - 1 - x₁.2.val = x₂.1.val - 1 - x₂.2.val :=
          congrArg (fun q : Fin n × Fin n ↦ q.2.val) h
        have := x₁.2.isLt; have := x₂.2.isLt
        have hm : x₁.1 = x₂.1 := Fin.ext (by omega)
        cases x₁; cases x₂; cases hm
        exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext h1)⟩)
      (fun q hq ↦ by
        have hlt : q.1.val + q.2.val + 1 < n := (Finset.mem_filter.mp hq).2
        refine ⟨⟨⟨q.1.val + q.2.val + 1, hlt⟩, ⟨q.1.val, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        refine Prod.ext (Fin.ext rfl) (Fin.ext ?_); dsimp; omega)
      (fun x _ ↦ by
        have := x.2.isLt
        rw [show x.1.val + 1 = x.2.val + (x.1.val - 1 - x.2.val) + 2 by omega])
  have hhigh : (∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin n × Fin n ↦ ¬ q.1.val + q.2.val + 1 < n),
          4 * t ^ (q.1.val + q.2.val + 2) * ⟪w q.1, w q.2⟫_ℝ) =
      t ^ (n + 1) *
        ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1),
          4 * t ^ (q.1.val + q.2.val + 1 - n) * ⟪w q.1, w q.2⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext q; simp [not_lt]) fun q hq ↦ ?_
    have hle : n ≤ q.1.val + q.2.val + 1 := (Finset.mem_filter.mp hq).2
    have hpow : t ^ (n + 1) * t ^ (q.1.val + q.2.val + 1 - n) = t ^ (q.1.val + q.2.val + 2) := by
      rw [← pow_add]; congr 1; omega
    linear_combination 4 * ⟪w q.1, w q.2⟫_ℝ * hpow.symm
  rw [hlow, hhigh, ← add_assoc, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [vecRembsQuad]; ring

private theorem coeff_eq_zero_of_poly_isLittleO {n : ℕ} {c : Fin n → ℝ}
    (ho : (fun t : ℝ ↦ ∑ m : Fin n, c m * t ^ (m.val + 1)) =o[𝓝 0] (fun t ↦ t ^ n)) :
    ∀ m : Fin n, c m = 0 := by
  intro ⟨m, hm⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hdiv := tendsto_div_pow_nhdsNE_zero_of_isLittleO hm ho
    let rest : ℝ → ℝ := fun t ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m < k.val), c k * t ^ (k.val - m)
    have hrest : Tendsto rest (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous rest := by fun_prop
      have h0 : rest 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_filter.mp hk).2; rw [zero_pow (by omega), mul_zero]
      simpa only [h0] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have heq : (fun t : ℝ ↦ c ⟨m, hm⟩ + rest t) =ᶠ[𝓝[≠] 0]
        fun t ↦ (∑ k : Fin n, c k * t ^ (k.val + 1)) / t ^ (m + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n)),
        mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ⟨m, hm⟩)
        (fun k : Fin n ↦ k.val < m)]
      have hlt0 : (∑ k ∈ (Finset.univ.erase ⟨m, hm⟩).filter (fun k : Fin n ↦ k.val < m),
          c k * t ^ (k.val + 1) / t ^ (m + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ih k.val (Finset.mem_filter.mp hk).2 k.isLt, zero_mul, zero_div]
      rw [hlt0, zero_add]
      change (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m < k.val), c k * t ^ (k.val - m)) =
        ∑ k ∈ (Finset.univ.erase ⟨m, hm⟩).filter (fun k : Fin n ↦ ¬ k.val < m),
          c k * t ^ (k.val + 1) / t ^ (m + 1)
      symm
      refine Finset.sum_congr (by ext k; simp [Fin.ext_iff]; omega) fun k hk ↦ ?_
      have hgt : m < k.val := (Finset.mem_filter.mp hk).2
      have hpow : t ^ (k.val + 1) = t ^ (k.val - m) * t ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
    have hlim : Tendsto (fun t : ℝ ↦ c ⟨m, hm⟩ + rest t) (𝓝[≠] 0) (𝓝 (c ⟨m, hm⟩ + 0)) :=
      tendsto_const_nhds.add hrest
    rw [add_zero] at hlim
    exact tendsto_nhds_unique (hlim.congr' heq) hdiv

private theorem abs_sum_high_inner_le {n : ℕ} (w : Fin n → V) (e : Fin n × Fin n → ℕ)
    {A t : ℝ} (hA : 0 ≤ A) (ht : |t| ≤ 1) (hw : ∀ k : Fin n, ‖w k‖ ≤ A) :
    |∑ q ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1),
      4 * t ^ e q * ⟪w q.1, w q.2⟫_ℝ| ≤ 4 * (n : ℝ) ^ 2 * A ^ 2 := by
  let S := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1)
  have hcard : (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : S.card ≤
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_fin, ← sq] at hle
    exact mod_cast hle
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ q ∈ S, |4 * t ^ e q * ⟪w q.1, w q.2⟫_ℝ| ≤ ∑ _q ∈ S, 4 * A ^ 2 :=
      Finset.sum_le_sum fun q _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
        have htp : |t| ^ e q ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have hin : |⟪w q.1, w q.2⟫_ℝ| ≤ A * A :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hw q.1) (hw q.2) (norm_nonneg _) hA)
        calc
          4 * |t| ^ e q * |⟪w q.1, w q.2⟫_ℝ| ≤ 4 * 1 * (A * A) := by gcongr
          _ = 4 * A ^ 2 := by ring
    _ = (S.card : ℝ) * (4 * A ^ 2) := by simp
    _ ≤ (n : ℝ) ^ 2 * (4 * A ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * (n : ℝ) ^ 2 * A ^ 2 := by ring

private theorem abs_norm_add_poly_sum_sub_le (v₀ : V) {n : ℕ} (w : Fin n → V) {K t : ℝ}
    (hK : 0 ≤ K) (ht : |t| ≤ 1) (hw : ∀ k : Fin n, ‖w k‖ ≤ K * ‖v₀‖)
    (hq : ∀ m : Fin n, vecRembsQuad v₀ w m = 0) :
    |‖v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ - ‖v₀‖| ≤
      (4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖v₀‖ := by
  by_cases hv0 : v₀ = 0
  · have hw0 : ∀ k : Fin n, w k = 0 := fun k ↦ by
      have := hw k; rw [hv0, norm_zero, mul_zero, norm_le_zero_iff] at this; exact this
    simp [hv0, hw0]
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv0
  have hsq_bd : |‖v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ ^ 2 - ‖v₀‖ ^ 2| ≤
      4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1) * ‖v₀‖ ^ 2 := by
    rw [norm_sq_add_poly_sum_sub]
    simp only [hq, mul_zero, Finset.sum_const_zero, zero_add, abs_mul, abs_pow]
    have hsum := abs_sum_high_inner_le w (fun q ↦ q.1.val + q.2.val + 1 - n)
      (mul_nonneg hK (norm_nonneg v₀)) ht hw
    calc
      |t| ^ (n + 1) * _ ≤ |t| ^ (n + 1) * (4 * (n : ℝ) ^ 2 * (K * ‖v₀‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (abs_nonneg t) _)
      _ = 4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1) * ‖v₀‖ ^ 2 := by ring
  let vt := v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k
  have hmul : |‖vt‖ - ‖v₀‖| * ‖v₀‖ ≤
      ((4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖v₀‖) * ‖v₀‖ := by
    calc
      |‖vt‖ - ‖v₀‖| * ‖v₀‖ ≤ |‖vt‖ - ‖v₀‖| * (‖vt‖ + ‖v₀‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _)
      _ = |‖vt‖ ^ 2 - ‖v₀‖ ^ 2| := by
        rw [← abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← abs_mul,
          mul_comm, ← sq_sub_sq]
      _ ≤ ((4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖v₀‖) * ‖v₀‖ := by
        linarith [hsq_bd, show 4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1) * ‖v₀‖ ^ 2 =
          ((4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖v₀‖) * ‖v₀‖ by ring]
  exact le_of_mul_le_mul_right hmul hv_pos

private theorem abs_div_norm_add_poly_sum_sub_le (v₀ : V) {n : ℕ} (w : Fin n → V) {m : ℕ}
    (hm : m < n) {c₀ M t : ℝ} (hc₀ : 0 < c₀) (hv_low : c₀ ≤ ‖v₀‖) (hv_up : ‖v₀‖ ≤ M)
    (hw : ∀ k : Fin n, ‖w k‖ ≤ M) (ht0 : t ≠ 0) (ht1 : |t| ≤ 1)
    (hq_lt : ∀ r : Fin n, r.val < m → vecRembsQuad v₀ w r = 0) :
    |(‖v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ - ‖v₀‖) / t ^ (m + 1) -
        (4 * vecRembsQuad v₀ w ⟨m, hm⟩) / (2 * ‖v₀‖)| ≤
      ((4 * ((n + 1 : ℝ) * M ^ 2)) * (2 * (n : ℝ) * M) / (2 * c₀ ^ 2) +
        (4 * (n : ℝ) * ((n + 1 : ℝ) * M ^ 2) + 4 * (n : ℝ) ^ 2 * M ^ 2) / c₀) * |t| := by
  have hM_nn : 0 ≤ M := (norm_nonneg v₀).trans hv_up
  let Mq : ℝ := (n + 1 : ℝ) * M ^ 2
  have hq_bd : ∀ r : Fin n, |vecRembsQuad v₀ w r| ≤ Mq := fun r ↦ by
    have h1 : |⟪v₀, w r⟫_ℝ| ≤ M ^ 2 := by
      simpa [sq] using (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hv_up (hw r) (norm_nonneg _) hM_nn)
    have h2 : |∑ j : Fin r.val, ⟪w ⟨j.val, j.isLt.trans r.isLt⟩, w ⟨r.val - 1 -
      j.val, by omega⟩⟫_ℝ| ≤
        (n : ℝ) * M ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j : Fin r.val, |⟪w ⟨j.val, j.isLt.trans r.isLt⟩, w ⟨r.val - 1 - j.val, by omega⟩⟫_ℝ|
            ≤ ∑ _j : Fin r.val, M ^ 2 := Finset.sum_le_sum fun _ _ ↦ by
          simpa [sq] using (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hw _) (hw _) (norm_nonneg _) hM_nn)
        _ = (r.val : ℝ) * M ^ 2 := by simp
        _ ≤ (n : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r.isLt.le) (sq_nonneg M)
    dsimp [vecRembsQuad, Mq]; linarith [abs_add_le ⟪v₀, w r⟫_ℝ
      (∑ j : Fin r.val, ⟪w ⟨j.val, j.isLt.trans r.isLt⟩, w ⟨r.val - 1 - j.val, by omega⟩⟫_ℝ)]
  let vt : V := v₀ + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k
  have hv_diff : |‖vt‖ - ‖v₀‖| ≤ 2 * (n : ℝ) * M * |t| := by
    have htri : |‖vt‖ - ‖v₀‖| ≤ ‖∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k‖ := by
      simpa only [vt, add_sub_cancel_left] using abs_norm_sub_norm_le vt v₀
    refine htri.trans ((norm_sum_le _ _).trans ?_)
    calc
      ∑ k : Fin n, ‖(2 * t ^ (k.val + 1)) • w k‖ ≤ ∑ _k : Fin n, 2 * |t| * M :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, abs_pow]
          have htp : |t| ^ (k.val + 1) ≤ |t| := by
            simpa using pow_le_pow_of_le_one (abs_nonneg t) ht1 (Nat.succ_pos k.val)
          exact mul_le_mul (mul_le_mul_of_nonneg_left htp zero_le_two) (hw k)
            (norm_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) * M * |t| := by simp [Finset.sum_const]; ring
  let S_gt := Finset.univ.filter (fun r : Fin n ↦ m < r.val)
  let S_high := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1)
  let R : ℝ := (∑ r ∈ S_gt, 4 * t ^ (r.val - m - 1) * vecRembsQuad v₀ w r) +
    ∑ q ∈ S_high, 4 * t ^ (q.1.val + q.2.val - m) * ⟪w q.1, w q.2⟫_ℝ
  let gm : ℝ := 4 * vecRembsQuad v₀ w ⟨m, hm⟩
  have hsq_exp : ‖vt‖ ^ 2 - ‖v₀‖ ^ 2 = t ^ (m + 1) * gm + t ^ (m + 2) * R := by
    rw [norm_sq_add_poly_sum_sub]
    have hsplit1 : (∑ r : Fin n, 4 * t ^ (r.val + 1) * vecRembsQuad v₀ w r) =
        t ^ (m + 1) * gm +
          t ^ (m + 2) * ∑ r ∈ S_gt, 4 * t ^ (r.val - m - 1) * vecRembsQuad v₀ w r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))]
      have hhead : 4 * t ^ ((⟨m, hm⟩ : Fin n).val + 1) * vecRembsQuad v₀ w ⟨m, hm⟩ =
          t ^ (m + 1) * gm := by dsimp [gm]; ring
      rw [hhead]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ⟨m, hm⟩)
        (fun r : Fin n ↦ r.val < m)]
      have hlt0 : (∑ r ∈ (Finset.univ.erase ⟨m, hm⟩).filter (fun r : Fin n ↦ r.val < m),
          4 * t ^ (r.val + 1) * vecRembsQuad v₀ w r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [hq_lt r (Finset.mem_filter.mp hr).2, mul_zero]
      rw [hlt0, zero_add, Finset.mul_sum]
      refine Finset.sum_congr (by ext r; simp [S_gt, Fin.ext_iff]; omega) fun r hr ↦ ?_
      have hgt : m < r.val := (Finset.mem_filter.mp hr).2
      have hpow : t ^ (m + 2) * t ^ (r.val - m - 1) = t ^ (r.val + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination 4 * vecRembsQuad v₀ w r * hpow.symm
    have hsplit2 : t ^ (n + 1) *
          (∑ q ∈ S_high, 4 * t ^ (q.1.val + q.2.val + 1 - n) * ⟪w q.1, w q.2⟫_ℝ) =
        t ^ (m + 2) * ∑ q ∈ S_high, 4 * t ^ (q.1.val + q.2.val - m) * ⟪w q.1, w q.2⟫_ℝ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hle : n ≤ q.1.val + q.2.val + 1 := (Finset.mem_filter.mp hq).2
      have hpow : t ^ (n + 1) * t ^ (q.1.val + q.2.val + 1 - n) =
          t ^ (m + 2) * t ^ (q.1.val + q.2.val - m) := by rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination 4 * ⟪w q.1, w q.2⟫_ℝ * hpow
    rw [hsplit1, hsplit2]; dsimp [R]; ring
  let B : ℝ := 4 * (n : ℝ) * Mq + 4 * (n : ℝ) ^ 2 * M ^ 2
  have hR_bd : |R| ≤ B := by
    dsimp [R, B]
    refine (abs_add_le _ _).trans (add_le_add ?_
      (abs_sum_high_inner_le w (fun q ↦ q.1.val + q.2.val - m) hM_nn ht1 hw))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (S_gt.card : ℝ) ≤ n :=
      Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
    calc
      ∑ r ∈ S_gt, |4 * t ^ (r.val - m - 1) * vecRembsQuad v₀ w r|
          ≤ ∑ _r ∈ S_gt, 4 * Mq := Finset.sum_le_sum fun r _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]
        have htp : |t| ^ (r.val - m - 1) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
        calc
          4 * |t| ^ (r.val - m - 1) * |vecRembsQuad v₀ w r| ≤ 4 * 1 * Mq := by
            gcongr; exact hq_bd r
          _ = 4 * Mq := by ring
      _ = (S_gt.card : ℝ) * (4 * Mq) := by simp
      _ ≤ (n : ℝ) * (4 * Mq) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * (n : ℝ) * Mq := by ring
  have hb_pos : 0 < ‖v₀‖ := lt_of_lt_of_le hc₀ hv_low
  have hab_pos : 0 < ‖vt‖ + ‖v₀‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hb_pos
  have hab_ge : c₀ ≤ ‖vt‖ + ‖v₀‖ := le_add_of_nonneg_of_le (norm_nonneg _) hv_low
  have hident : (‖vt‖ - ‖v₀‖) / t ^ (m + 1) - gm / (2 * ‖v₀‖) =
      gm * (‖v₀‖ - ‖vt‖) / ((‖vt‖ + ‖v₀‖) * (2 * ‖v₀‖)) + t * R / (‖vt‖ + ‖v₀‖) := by
    have htm_ne : t ^ (m + 1) ≠ 0 := pow_ne_zero _ ht0
    have h2b_ne : 2 * ‖v₀‖ ≠ 0 := mul_ne_zero two_ne_zero hb_pos.ne'
    have hab_ne : ‖vt‖ + ‖v₀‖ ≠ 0 := hab_pos.ne'
    field_simp [htm_ne, h2b_ne, hab_ne]
    rw [pow_succ t (m + 1)] at hsq_exp
    linear_combination 2 * ‖v₀‖ * hsq_exp
  change |(‖vt‖ - ‖v₀‖) / t ^ (m + 1) - gm / (2 * ‖v₀‖)| ≤
    ((4 * Mq) * (2 * (n : ℝ) * M) / (2 * c₀ ^ 2) + B / c₀) * |t|
  rw [hident]
  have hgm_le : |gm| ≤ 4 * Mq := by
    dsimp [gm]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hq_bd ⟨m, hm⟩) (by norm_num)
  have hterm1 : |gm * (‖v₀‖ - ‖vt‖) / ((‖vt‖ + ‖v₀‖) * (2 * ‖v₀‖))| ≤
      ((4 * Mq) * (2 * (n : ℝ) * M) / (2 * c₀ ^ 2)) * |t| := by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hab_pos (mul_pos two_pos hb_pos))]
    have hnum : |gm| * |‖vt‖ - ‖v₀‖| ≤ (4 * Mq) * (2 * (n : ℝ) * M * |t|) :=
      mul_le_mul hgm_le hv_diff (abs_nonneg _) (by positivity)
    have hden : 2 * c₀ ^ 2 ≤ (‖vt‖ + ‖v₀‖) * (2 * ‖v₀‖) := by
      have := mul_le_mul hab_ge (mul_le_mul_of_nonneg_left hv_low zero_le_two)
        (by positivity) hab_pos.le
      linarith [show c₀ * (2 * c₀) = 2 * c₀ ^ 2 by ring]
    calc
      |gm| * |‖vt‖ - ‖v₀‖| / ((‖vt‖ + ‖v₀‖) * (2 * ‖v₀‖))
          ≤ ((4 * Mq) * (2 * (n : ℝ) * M * |t|)) / (2 * c₀ ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((4 * Mq) * (2 * (n : ℝ) * M) / (2 * c₀ ^ 2)) * |t| := by ring
  have hterm2 : |t * R / (‖vt‖ + ‖v₀‖)| ≤ (B / c₀) * |t| := by
    rw [abs_div, abs_mul, abs_of_pos hab_pos]
    calc
      |t| * |R| / (‖vt‖ + ‖v₀‖) ≤ (|t| * B) / c₀ :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hR_bd (abs_nonneg t)) hc₀ hab_ge
      _ = (B / c₀) * |t| := by ring
  linarith [abs_add_le (gm * (‖v₀‖ - ‖vt‖) / ((‖vt‖ + ‖v₀‖) * (2 * ‖v₀‖))) (t * R / (‖vt‖ + ‖v₀‖))]

end VectorExpansion

/-! ### Geometric $n$-th order flexes and Rembs's quadratic differential system -/

section RembsDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (I) in
/-- A tuple of smooth vector fields `ξ : Fin n → M → V` is a **geometric $n$-th order
infinitesimal flex** of `x : M → V` if every `ξ k` is smooth and, along every smooth curve
`γ : ℝ → M` on `[a, b]` (`a ≤ b`), the arc-length variation of `polyDeformation x ξ t ∘ γ`
is $o(t^n)$ as $t \to 0$. -/
def IsNthOrderFlex (x : M → V) {n : ℕ} (ξ : Fin n → M → V) : Prop :=
  (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
    ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Icc a b) →
      (fun t ↦ curveArcLength (polyDeformation x ξ t ∘ γ) a b - curveArcLength (x ∘ γ) a b)
        =o[𝓝 0] (fun t ↦ t ^ n)

/-- Definitional unfolding of `Manifold.IsNthOrderFlex`. -/
theorem isNthOrderFlex_def {x : M → V} {n : ℕ} {ξ : Fin n → M → V} :
    IsNthOrderFlex I x ξ =
      ((∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Icc a b) →
          (fun t ↦ curveArcLength (polyDeformation x ξ t ∘ γ) a b - curveArcLength (x ∘ γ) a b)
            =o[𝓝 0] (fun t ↦ t ^ n)) := rfl

@[simp, grind =]
theorem isNthOrderFlex_iff {x : M → V} {n : ℕ} {ξ : Fin n → M → V} :
    IsNthOrderFlex I x ξ ↔
      (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Icc a b) →
          (fun t ↦ curveArcLength (polyDeformation x ξ t ∘ γ) a b - curveArcLength (x ∘ γ) a b)
            =o[𝓝 0] (fun t ↦ t ^ n) := Iff.rfl

/-- Every component field of a geometric $n$-th order infinitesimal flex is smooth. -/
theorem IsNthOrderFlex.contMDiff {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (h : IsNthOrderFlex I x ξ) (k : Fin n) : ContMDiff I 𝓘(ℝ, V) ∞ (ξ k) := h.1 k

variable (I) in
/-- The $m$-th Rembs quadratic jet form
$\langle dx_p(v), d(\xi_m)_p(v)\rangle_{\mathbb{R}} +
\sum_{j=0}^{m-1} \langle d(\xi_j)_p(v), d(\xi_{m-1-j})_p(v)\rangle_{\mathbb{R}}$. -/
noncomputable def rembsJetQuad (x : M → V) {n : ℕ} (ξ : Fin n → M → V) (m : Fin n) (p : M)
    (v : TangentSpace I p) : ℝ :=
  ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) (ξ m) p v⟫_ℝ +
    ∑ j : Fin m.val,
      ⟪mfderiv I 𝓘(ℝ, V) (ξ ⟨j.val, j.isLt.trans m.isLt⟩) p v,
        mfderiv I 𝓘(ℝ, V) (ξ ⟨m.val - 1 - j.val, by omega⟩) p v⟫_ℝ

/-- Definitional unfolding of `Manifold.rembsJetQuad`. -/
theorem rembsJetQuad_def (x : M → V) {n : ℕ} (ξ : Fin n → M → V) (m : Fin n) (p : M)
    (v : TangentSpace I p) :
    rembsJetQuad I x ξ m p v =
      ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) (ξ m) p v⟫_ℝ +
        ∑ j : Fin m.val,
          ⟪mfderiv I 𝓘(ℝ, V) (ξ ⟨j.val, j.isLt.trans m.isLt⟩) p v,
            mfderiv I 𝓘(ℝ, V) (ξ ⟨m.val - 1 - j.val, by omega⟩) p v⟫_ℝ := rfl

@[simp]
theorem rembsJetQuad_fin_one (x : M → V) (ξ : Fin 1 → M → V) (m : Fin 1) (p : M)
    (v : TangentSpace I p) :
    rembsJetQuad I x ξ m p v = ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) (ξ 0) p v⟫_ℝ := by
  fin_cases m; simp [rembsJetQuad_def]

@[simp]
theorem rembsJetQuad_fin_two_zero (x : M → V) (ξ : Fin 2 → M → V) (p : M)
    (v : TangentSpace I p) :
    rembsJetQuad I x ξ 0 p v = ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) (ξ 0) p v⟫_ℝ := by
  simp [rembsJetQuad_def]

@[simp]
theorem rembsJetQuad_fin_two_one (x : M → V) (ξ : Fin 2 → M → V) (p : M)
    (v : TangentSpace I p) :
    rembsJetQuad I x ξ 1 p v =
      ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) (ξ 1) p v⟫_ℝ +
        ⟪mfderiv I 𝓘(ℝ, V) (ξ 0) p v, mfderiv I 𝓘(ℝ, V) (ξ 0) p v⟫_ℝ := by
  simp [rembsJetQuad_def]

variable (I) in
/-- **Rembs's differential system** of order `n`: every deformation field `ξ k` is smooth and all
`n` Rembs quadratic jet forms `rembsJetQuad I x ξ m p v` vanish identically on `T M`. -/
def IsNthOrderFlexDiffEq (x : M → V) {n : ℕ} (ξ : Fin n → M → V) : Prop :=
  (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
    ∀ (m : Fin n) (p : M) (v : TangentSpace I p), rembsJetQuad I x ξ m p v = 0

/-- Definitional unfolding of `Manifold.IsNthOrderFlexDiffEq`. -/
theorem isNthOrderFlexDiffEq_def {x : M → V} {n : ℕ} {ξ : Fin n → M → V} :
    IsNthOrderFlexDiffEq I x ξ =
      ((∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ (m : Fin n) (p : M) (v : TangentSpace I p), rembsJetQuad I x ξ m p v = 0) := rfl

@[simp, grind =]
theorem isNthOrderFlexDiffEq_iff {x : M → V} {n : ℕ} {ξ : Fin n → M → V} :
    IsNthOrderFlexDiffEq I x ξ ↔
      (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ (m : Fin n) (p : M) (v : TangentSpace I p), rembsJetQuad I x ξ m p v = 0 := Iff.rfl

private theorem norm_mfderiv_sq_sub_eq {x : M → V} {n : ℕ} {ξ : Fin n → M → V} {p : M}
    (hx : MDifferentiableAt I 𝓘(ℝ, V) x p)
    (hξ : ∀ k : Fin n, MDifferentiableAt I 𝓘(ℝ, V) (ξ k) p) (t : ℝ) (v : TangentSpace I p) :
    ‖mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p v‖ ^ 2 - ‖mfderiv I 𝓘(ℝ, V) x p v‖ ^ 2 =
      (∑ m : Fin n, 4 * t ^ (m.val + 1) * rembsJetQuad I x ξ m p v) +
        t ^ (n + 1) *
          ∑ q ∈ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
              (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1),
            4 * t ^ (q.1.val + q.2.val + 1 - n) *
              ⟪NormedSpace.fromTangentSpace (ξ q.1 p) (mfderiv I 𝓘(ℝ, V) (ξ q.1) p v),
                NormedSpace.fromTangentSpace (ξ q.2 p) (mfderiv I 𝓘(ℝ, V) (ξ q.2) p v)⟫_ℝ := by
  rw [norm_tangentSpace_vectorSpace, norm_tangentSpace_vectorSpace]
  have hm : (NormedSpace.fromTangentSpace (polyDeformation x ξ t p))
      (mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p v) =
      (NormedSpace.fromTangentSpace (x p)) (mfderiv I 𝓘(ℝ, V) x p v) +
        ∑ k : Fin n, (2 * t ^ (k.val + 1)) •
          (NormedSpace.fromTangentSpace (ξ k p)) (mfderiv I 𝓘(ℝ, V) (ξ k) p v) :=
    mfderiv_polyDeformation hx hξ t v
  rw [hm, norm_sq_add_poly_sum_sub]; rfl

/-- For a smooth immersion `x : M → V`, `IsNthOrderFlexDiffEq I x ξ` holds if and only if each
`ξ k` is smooth and the pointwise first fundamental form variation is $o(t^n)$ on `T M`. -/
theorem isNthOrderFlexDiffEq_iff_firstFundForm_isLittleO {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsNthOrderFlexDiffEq I x ξ ↔
      (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ (p : M) (v : TangentSpace I p),
          (fun t ↦ ‖mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p v‖ ^ 2 -
              ‖mfderiv I 𝓘(ℝ, V) x p v‖ ^ 2)
            =o[𝓝 0] (fun t ↦ t ^ n) := by
  rw [isNthOrderFlexDiffEq_iff]
  refine and_congr_right fun hξ ↦ ?_
  let P (p : M) (v : TangentSpace I p) (t : ℝ) : ℝ :=
    ∑ q ∈ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
        (fun q : Fin n × Fin n ↦ n ≤ q.1.val + q.2.val + 1),
      4 * t ^ (q.1.val + q.2.val + 1 - n) *
        ⟪NormedSpace.fromTangentSpace (ξ q.1 p) (mfderiv I 𝓘(ℝ, V) (ξ q.1) p v),
          NormedSpace.fromTangentSpace (ξ q.2 p) (mfderiv I 𝓘(ℝ, V) (ξ q.2) p v)⟫_ℝ
  have hrem : ∀ (p : M) (v : TangentSpace I p),
      (fun t : ℝ ↦ t ^ (n + 1) * P p v t) =o[𝓝 0] (fun t ↦ t ^ n) := fun p v ↦ by
    have hP_cont : Continuous (P p v) := by dsimp [P]; fun_prop
    have hP_O : P p v =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa using hP_cont.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' ℝ)
    have hpow_o : (fun t : ℝ ↦ t ^ (n + 1)) =o[𝓝 0] (fun t : ℝ ↦ t ^ n) :=
      isLittleO_pow_of_abs_le_mul_pow (C := 1) (Eventually.of_forall fun t ↦ by simp [abs_pow])
    simpa using hpow_o.mul_isBigO hP_O
  refine ⟨fun hrembs p v ↦ ?_, fun ho m p v ↦ ?_⟩
  · refine (hrem p v).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [norm_mfderiv_sq_sub_eq ((hx.contMDiff p).mdifferentiableAt (by simp))
      (fun k ↦ (hξ k p).mdifferentiableAt (by simp)) t v]
    simp only [hrembs, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  · have hsum_o : (fun t : ℝ ↦ ∑ r : Fin n, (4 * rembsJetQuad I x ξ r p v) * t ^ (r.val + 1))
        =o[𝓝 0] (fun t ↦ t ^ n) := by
      refine ((ho p v).sub (hrem p v)).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [norm_mfderiv_sq_sub_eq ((hx.contMDiff p).mdifferentiableAt (by simp))
        (fun k ↦ (hξ k p).mdifferentiableAt (by simp)) t v]
      dsimp [P]; rw [add_sub_cancel_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [coeff_eq_zero_of_poly_isLittleO hsum_o m]

end RembsDefs

/-! ### Main Rembs Equivalence Theorem -/

section RembsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem deriv_comp_eq_mfderiv {f : M → V} {γ : ℝ → M} {s : ℝ}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s) :
    deriv (f ∘ γ) s =
      NormedSpace.fromTangentSpace (f (γ s))
        (mfderiv I 𝓘(ℝ, V) f (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) := by
  have hcomp := DFunLike.congr_fun (mfderiv_comp s ((hf (γ s)).mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))) 1
  rw [mfderiv_eq_fderiv] at hcomp
  rw [← fderiv_apply_one_eq_deriv]; exact hcomp

private theorem exists_nhds_norm_mfderiv_le_of_isImmersion {x : M → V} {n : ℕ}
    {ξ : Fin n → M → V} (hx : IsImmersion I 𝓘(ℝ, V) ∞ x)
    (hξ : ∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) (p₀ : M) :
    ∃ U ∈ 𝓝 p₀, ∃ K ≥ (0 : ℝ), ∀ q ∈ U, ∀ (u : TangentSpace I q) (k : Fin n),
      ‖NormedSpace.fromTangentSpace (ξ k q) (mfderiv I 𝓘(ℝ, V) (ξ k) q u)‖ ≤
        K * ‖NormedSpace.fromTangentSpace (x q) (mfderiv I 𝓘(ℝ, V) x q u)‖ := by
  let e := extChartAt I p₀
  have hx_cd : ContDiffAt ℝ ∞ (x ∘ e.symm) (e p₀) :=
    (hx.contMDiff p₀).contDiffAt_comp_extChartAt_symm
  have hξ_cd : ∀ k : Fin n, ContDiffAt ℝ ∞ (ξ k ∘ e.symm) (e p₀) :=
    fun k ↦ (hξ k p₀).contDiffAt_comp_extChartAt_symm
  obtain ⟨K₀, hK₀_pos, hK₀⟩ :=
    (fderiv ℝ (x ∘ e.symm) (e p₀)).toLinearMap.injective_iff_antilipschitz.mp
      (TauCeti.fderiv_comp_extChartAt_symm_injective (mem_extChartAt_source p₀)
        (hx_cd.differentiableAt (by simp)) (hx.mfderiv_injective (by simp) p₀))
  let c₀ : ℝ := (K₀ : ℝ)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (NNReal.coe_pos.mpr hK₀_pos)
  have hc₀_bound : ∀ d : E, c₀ * ‖d‖ ≤ ‖fderiv ℝ (x ∘ e.symm) (e p₀) d‖ := fun d ↦ by
    have hb := ZeroHomClass.bound_of_antilipschitz (fderiv ℝ (x ∘ e.symm) (e p₀)).toLinearMap hK₀ d
    calc
      c₀ * ‖d‖ ≤ c₀ * ((K₀ : ℝ) * ‖fderiv ℝ (x ∘ e.symm) (e p₀) d‖) :=
        mul_le_mul_of_nonneg_left hb hc₀_pos.le
      _ = ‖fderiv ℝ (x ∘ e.symm) (e p₀) d‖ := by
        dsimp [c₀]; rw [inv_mul_cancel_left₀ (NNReal.coe_ne_zero.mpr hK₀_pos.ne')]
  have h1_le : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hx_near : ∀ᶠ z in 𝓝 (e p₀),
      ‖fderiv ℝ (x ∘ e.symm) z - fderiv ℝ (x ∘ e.symm) (e p₀)‖ < c₀ / 2 := by
    filter_upwards [((hx_cd.of_le h1_le).continuousAt_fderiv one_ne_zero).tendsto
      (Metric.ball_mem_nhds _ (half_pos hc₀_pos))] with z hz
    simpa [dist_eq_norm] using hz
  let M₀ : ℝ := 1 + ∑ k : Fin n, ‖fderiv ℝ (ξ k ∘ e.symm) (e p₀)‖
  have hM₀_nn : 0 ≤ M₀ := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hξ_near : ∀ᶠ z in 𝓝 (e p₀), ∀ k : Fin n, ‖fderiv ℝ (ξ k ∘ e.symm) z‖ ≤ M₀ := by
    rw [Filter.eventually_all]; intro k
    filter_upwards [(((hξ_cd k).of_le h1_le).continuousAt_fderiv one_ne_zero).tendsto
      (Metric.ball_mem_nhds _ zero_lt_one)] with z hz
    have hlt : ‖fderiv ℝ (ξ k ∘ e.symm) z - fderiv ℝ (ξ k ∘ e.symm) (e p₀)‖ < 1 := by
      simpa [dist_eq_norm] using hz
    have hle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (fderiv ℝ (ξ j ∘ e.symm) (e p₀)))
      (Finset.mem_univ k)
    have htri := norm_sub_norm_le (fderiv ℝ (ξ k ∘ e.symm) z) (fderiv ℝ (ξ k ∘ e.symm) (e p₀))
    dsimp [M₀]; linarith
  have hξ_diff : ∀ᶠ z in 𝓝 (e p₀), ∀ k : Fin n, DifferentiableAt ℝ (ξ k ∘ e.symm) z :=
    Filter.eventually_all.mpr fun k ↦ ((hξ_cd k).of_le h1_le).eventually (by simp) |>.mono
      fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hx_diff : ∀ᶠ z in 𝓝 (e p₀), DifferentiableAt ℝ (x ∘ e.symm) z :=
    (hx_cd.of_le h1_le).eventually (by simp) |>.mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hq_all : {q : M | q ∈ e.source ∧
      (‖fderiv ℝ (x ∘ e.symm) (e q) - fderiv ℝ (x ∘ e.symm) (e p₀)‖ < c₀ / 2 ∧
        (∀ k : Fin n, ‖fderiv ℝ (ξ k ∘ e.symm) (e q)‖ ≤ M₀) ∧
        DifferentiableAt ℝ (x ∘ e.symm) (e q) ∧
        ∀ k : Fin n, DifferentiableAt ℝ (ξ k ∘ e.symm) (e q))} ∈ 𝓝 p₀ :=
    Filter.inter_mem (extChartAt_source_mem_nhds (I := I) p₀)
      ((continuousAt_extChartAt (I := I) p₀).eventually
        (hx_near.and (hξ_near.and (hx_diff.and hξ_diff))))
  refine ⟨_, hq_all, 2 * M₀ / c₀, div_nonneg (mul_nonneg zero_le_two hM₀_nn) hc₀_pos.le, ?_⟩
  rintro q ⟨hq_src, hx_bd, hξ_bd, hx_d, hξ_d⟩ u k
  let d : E := mfderiv I 𝓘(ℝ, E) e q u
  have hmx : NormedSpace.fromTangentSpace (x q) (mfderiv I 𝓘(ℝ, V) x q u) =
      fderiv ℝ (x ∘ e.symm) (e q) d := by
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hq_src hx_d]; rfl
  have hmξ : NormedSpace.fromTangentSpace (ξ k q) (mfderiv I 𝓘(ℝ, V) (ξ k) q u) =
      fderiv ℝ (ξ k ∘ e.symm) (e q) d := by
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hq_src (hξ_d k)]; rfl
  have hlow : (c₀ / 2) * ‖d‖ ≤ ‖fderiv ℝ (x ∘ e.symm) (e q) d‖ := by
    have hdiff_le := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (x ∘ e.symm) (e q) - fderiv ℝ (x ∘ e.symm) (e p₀)) d).trans
        (mul_le_mul_of_nonneg_right hx_bd.le (norm_nonneg d))
    have htri : ‖fderiv ℝ (x ∘ e.symm) (e p₀) d‖ ≤
        ‖fderiv ℝ (x ∘ e.symm) (e q) d‖ +
          ‖(fderiv ℝ (x ∘ e.symm) (e q) - fderiv ℝ (x ∘ e.symm) (e p₀)) d‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (fderiv ℝ (x ∘ e.symm) (e q) d)
        ((fderiv ℝ (x ∘ e.symm) (e q) - fderiv ℝ (x ∘ e.symm) (e p₀)) d)
    linarith [hc₀_bound d]
  have hup := (ContinuousLinearMap.le_opNorm (fderiv ℝ (ξ k ∘ e.symm) (e q)) d).trans
    (mul_le_mul_of_nonneg_right (hξ_bd k) (norm_nonneg d))
  rw [hmξ, hmx]
  calc
    ‖fderiv ℝ (ξ k ∘ e.symm) (e q) d‖ ≤ M₀ * ‖d‖ := hup
    _ = (2 * M₀ / c₀) * ((c₀ / 2) * ‖d‖) := by field_simp [hc₀_pos.ne']
    _ ≤ (2 * M₀ / c₀) * ‖fderiv ℝ (x ∘ e.symm) (e q) d‖ :=
      mul_le_mul_of_nonneg_left hlow (div_nonneg (mul_nonneg zero_le_two hM₀_nn) hc₀_pos.le)

private theorem isNthOrderFlex_of_diffEq {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) (h : IsNthOrderFlexDiffEq I x ξ) :
    IsNthOrderFlex I x ξ := by
  refine ⟨h.1, fun a b _ γ hγ ↦ ?_⟩
  classical
  choose U hU Kloc hKloc_nn hKloc using exists_nhds_norm_mfderiv_le_of_isImmersion hx h.1
  obtain ⟨t_cov, _, ht_cov⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).elim_nhds_subcover U fun p _ ↦ hU p
  let K : ℝ := ∑ p ∈ t_cov, Kloc p
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun p _ ↦ hKloc_nn p
  let C : ℝ := 4 * (n : ℝ) ^ 2 * K ^ 2 * curveArcLength (x ∘ γ) a b
  refine isLittleO_pow_of_abs_le_mul_pow (C := C) ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr zero_lt_one) zero_lt_one] with t ht
  have hint₀ : IntegrableOn (fun s ↦ ‖deriv (x ∘ γ) s‖) (Set.Ioo a b) :=
    integrableOn_norm_deriv_Ioo
      ((contMDiffOn_iff_contDiffOn.mp (hx.contMDiff.comp_contMDiffOn hγ)).of_le (by simp))
  have hint_t : IntegrableOn (fun s ↦ ‖deriv (polyDeformation x ξ t ∘ γ) s‖) (Set.Ioo a b) :=
    integrableOn_norm_deriv_Ioo ((contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_polyDeformation hx.contMDiff h.1 t).comp_contMDiffOn hγ)).of_le (by simp))
  have hpt : ∀ s ∈ Set.Ioo a b,
      |‖deriv (polyDeformation x ξ t ∘ γ) s‖ - ‖deriv (x ∘ γ) s‖| ≤
        (4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖deriv (x ∘ γ) s‖ := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s := (hγ s hs_Icc).contMDiffAt (Icc_mem_nhds hs.1 hs.2)
    let u := mfderiv 𝓘(ℝ, ℝ) I γ s 1
    rw [deriv_comp_eq_mfderiv hx.contMDiff hγ_at,
      deriv_comp_eq_mfderiv (contMDiff_polyDeformation hx.contMDiff h.1 t) hγ_at]
    have hm : NormedSpace.fromTangentSpace (polyDeformation x ξ t (γ s))
        (mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) (γ s) u) =
        NormedSpace.fromTangentSpace (x (γ s)) (mfderiv I 𝓘(ℝ, V) x (γ s) u) +
          ∑ k : Fin n, (2 * t ^ (k.val + 1)) •
            NormedSpace.fromTangentSpace (ξ k (γ s)) (mfderiv I 𝓘(ℝ, V) (ξ k) (γ s) u) :=
      mfderiv_polyDeformation ((hx.contMDiff (γ s)).mdifferentiableAt (by simp))
        (fun k ↦ (h.1 k (γ s)).mdifferentiableAt (by simp)) t u
    rw [hm]
    refine abs_norm_add_poly_sum_sub_le _ _ hK_nn (abs_le.mpr ht) (fun k ↦ ?_)
      (fun m ↦ h.2 m (γ s) u)
    obtain ⟨p, hp_mem, hqU⟩ := Set.mem_iUnion₂.mp (ht_cov (mem_image_of_mem γ hs_Icc))
    exact (hKloc p (γ s) hqU u k).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hKloc_nn r) hp_mem) (norm_nonneg _))
  rw [curveArcLength_eq_integral_deriv, curveArcLength_eq_integral_deriv,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc, ← MeasureTheory.integral_sub hint_t hint₀,
    ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ s in Set.Ioo a b, ‖‖deriv (polyDeformation x ξ t ∘ γ) s‖ - ‖deriv (x ∘ γ) s‖‖
        ≤ ∫ s in Set.Ioo a b, (4 * (n : ℝ) ^ 2 * K ^ 2 * |t| ^ (n + 1)) * ‖deriv (x ∘ γ) s‖ := by
      refine MeasureTheory.integral_mono_ae (hint_t.sub hint₀).norm (hint₀.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa [Real.norm_eq_abs] using hpt s hs
    _ = C * |t| ^ (n + 1) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.restrict_Ioo_eq_restrict_Icc,
        ← curveArcLength_eq_integral_deriv]; dsimp [C]; ring

omit [FiniteDimensional ℝ E] in
private theorem exists_contMDiff_curve_mfderiv_eq (p : M) (v : TangentSpace I p) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = p ∧ mfderiv 𝓘(ℝ, ℝ) I γ 0 1 = v := by
  let e := extChartAt I p
  let u₀ : E := e p
  let w : E := mfderiv I 𝓘(ℝ, E) e p v
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) p)
  let δ : ℝ := r / (4 * (‖w‖ + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let τ : ℝ → ℝ := fun s ↦ s * Real.smoothTransition (2 - (s / δ) ^ 2)
  have hτ_bound : ∀ s : ℝ, |τ s| ≤ 2 * δ := fun s ↦ by
    dsimp [τ]
    by_cases hs : 2 ≤ (s / δ) ^ 2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]; linarith
    · push Not at hs
      have habs_div : |s| / δ < 2 := by
        by_contra hge; push Not at hge
        have h2 : 2 * δ ≤ |s| := (le_div_iff₀ hδ_pos).mp hge
        have hsq : 4 ≤ (s / δ) ^ 2 := by
          rw [div_pow, ← sq_abs s]
          calc
            (4 : ℝ) = (2 * δ) ^ 2 / δ ^ 2 := by have := hδ_pos.ne'; field_simp; norm_num
            _ ≤ |s| ^ 2 / δ ^ 2 := div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) h2 2) (sq_nonneg δ)
        linarith
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg s) (Real.smoothTransition.le_one _)).trans
        ((div_lt_iff₀ hδ_pos).mp habs_div).le
  have hτ_eq : ∀ᶠ s in 𝓝 0, τ s = s := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with s hs
    have hsq : (s / δ) ^ 2 ≤ 1 := by
      rw [div_pow, ← sq_abs s]
      exact (div_le_one (pow_pos hδ_pos 2)).mpr
        (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 2)
    dsimp [τ]; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  let η : ℝ → E := fun s ↦ u₀ + τ s • w
  have hη_mem : ∀ s : ℝ, η s ∈ e.target := fun s ↦ by
    apply hr_sub; rw [Metric.mem_ball, dist_eq_norm]; dsimp [η, u₀, e]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc
      |τ s| * ‖w‖ ≤ (2 * δ) * ‖w‖ := mul_le_mul_of_nonneg_right (hτ_bound s) (norm_nonneg w)
      _ < (2 * δ) * (‖w‖ + 1) := by gcongr; linarith
      _ = r / 2 := by
        dsimp [δ]; have hpos : (‖w‖ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]; norm_num
      _ < r := half_lt_self hr_pos
  let γ : ℝ → M := e.symm ∘ η
  have hη_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ η := by
    rw [contMDiff_iff_contDiff]; dsimp [η, τ]; fun_prop
  have hγ_md : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    rw [← contMDiffOn_univ]
    exact (contMDiffOn_extChartAt_symm p).comp hη_md.contMDiffOn fun s _ ↦ hη_mem s
  have hγ0 : γ 0 = p := by
    dsimp [γ, η, τ, u₀]; rw [zero_mul, zero_smul, add_zero]
    exact e.left_inv (mem_extChartAt_source p)
  refine ⟨γ, hγ_md, hγ0, ?_⟩
  apply (isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)).injective
  have hcast : ∀ {q : M}, q = p → ∀ u : E,
      (mfderiv I 𝓘(ℝ, E) e q u : E) = (mfderiv I 𝓘(ℝ, E) e p u : E) := by rintro _ rfl _; rfl
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hcomp : (mfderiv I 𝓘(ℝ, E) e (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) : E) =
      fderiv ℝ (e ∘ γ) 0 1 :=
    ((hγ_md 0).continuousAt.fderiv_extChartAt_comp_apply (𝕜 := ℝ) (I := I)
      (by rw [hγ0]; exact mem_extChartAt_source p) 1).symm
  have heγ : e ∘ γ =ᶠ[𝓝 0] fun s : ℝ ↦ u₀ + s • w := by
    filter_upwards [hτ_eq] with s hs
    dsimp [γ]; rw [e.right_inv (hη_mem s)]; dsimp [η]; rw [hs]
  have hderiv : HasDerivAt (fun s : ℝ ↦ u₀ + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u₀
  change (mfderiv I 𝓘(ℝ, E) e p (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) : E) = w
  rw [← hcast hγ0 (mfderiv 𝓘(ℝ, ℝ) I γ 0 1), hcomp, fderiv_apply_one_eq_deriv]
  exact (hderiv.congr_of_eventuallyEq heγ).deriv

omit [InnerProductSpace ℝ V] in
private theorem exists_Icc_integral_div_ne_zero {g : ℝ → ℝ} {v₀ : ℝ → V}
    (hg_cont : Continuous g) (hv₀_cont : Continuous v₀) (hg0 : g 0 ≠ 0) (hv₀0 : v₀ 0 ≠ 0) :
    ∃ ε₀ > (0 : ℝ), (∀ s ∈ Set.Icc 0 ε₀, ‖v₀ 0‖ / 2 ≤ ‖v₀ s‖) ∧
      IntegrableOn (fun s ↦ g s / (2 * ‖v₀ s‖)) (Set.Icc 0 ε₀) ∧
      ∫ s in Set.Icc 0 ε₀, g s / (2 * ‖v₀ s‖) ≠ 0 := by
  let F : ℝ → ℝ := fun s ↦ g s / (2 * ‖v₀ s‖)
  have hF0_pos : 0 < |F 0| := abs_pos.mpr (div_ne_zero hg0 (by positivity))
  have hF_contAt : ContinuousAt F 0 :=
    hg_cont.continuousAt.div (continuous_const.mul hv₀_cont.norm).continuousAt
      (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hv₀0))
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ‖v₀ 0‖ / 2 ≤ ‖v₀ s‖ ∧ |F s - F 0| ≤ |F 0| / 2 := by
    filter_upwards [hv₀_cont.norm.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hv₀0))),
      hF_contAt.tendsto (Metric.ball_mem_nhds (F 0) (half_pos hF0_pos))] with s hs1 hs2
    exact ⟨hs1.le, (by simpa [Real.dist_eq] using hs2 : |F s - F 0| < |F 0| / 2).le⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hnear
  let ε₀ : ℝ := ε / 2
  have hε₀_pos : 0 < ε₀ := half_pos hε_pos
  have hs_Icc : ∀ s ∈ Set.Icc 0 ε₀, ‖v₀ 0‖ / 2 ≤ ‖v₀ s‖ ∧ |F s - F 0| ≤ |F 0| / 2 := fun s hs ↦ by
    apply hε_ball; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hε_pos)
  have hF_contOn : ContinuousOn F (Set.Icc 0 ε₀) := fun s hs ↦
    (hg_cont.continuousAt.div (continuous_const.mul hv₀_cont.norm).continuousAt
      (mul_ne_zero two_ne_zero (by
        linarith [(hs_Icc s hs).1, norm_pos_iff.mpr hv₀0]))).continuousWithinAt
  have hF_int : IntegrableOn F (Set.Icc 0 ε₀) := hF_contOn.integrableOn_Icc
  refine ⟨ε₀, hε₀_pos, fun s hs ↦ (hs_Icc s hs).1, hF_int, ?_⟩
  have hfin : volume (Set.Icc 0 ε₀) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ F 0) (Set.Icc 0 ε₀) := integrableOn_const (hs := hfin)
  have hdiff_le : |(∫ s in Set.Icc 0 ε₀, F s) - ε₀ * F 0| ≤ ε₀ * (|F 0| / 2) := by
    have hconst_val : ∫ _s in Set.Icc 0 ε₀, F 0 = ε₀ * F 0 := by
      simp [Real.volume_real_Icc_of_le hε₀_pos.le]
    rw [← hconst_val, ← MeasureTheory.integral_sub hF_int hconst_int, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ s in Set.Icc 0 ε₀, ‖F s - F 0‖ ≤ ∫ _s in Set.Icc 0 ε₀, |F 0| / 2 :=
        MeasureTheory.setIntegral_mono_on (hF_int.sub hconst_int).norm
          (integrableOn_const (hs := hfin)) measurableSet_Icc
          fun s hs ↦ by simpa [Real.norm_eq_abs] using (hs_Icc s hs).2
      _ = ε₀ * (|F 0| / 2) := by simp [Real.volume_real_Icc_of_le hε₀_pos.le]
  intro hzero
  rw [hzero, zero_sub, abs_neg, abs_mul, abs_of_pos hε₀_pos] at hdiff_le
  nlinarith

omit [FiniteDimensional ℝ E] in
private theorem isNthOrderFlexDiffEq_of_forall_contMDiff {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) (hξ : ∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k))
    (hflex : ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
      (fun t ↦ curveArcLength (polyDeformation x ξ t ∘ γ) a b - curveArcLength (x ∘ γ) a b)
        =o[𝓝 0] (fun t ↦ t ^ n)) :
    IsNthOrderFlexDiffEq I x ξ := by
  refine ⟨hξ, fun ⟨m, hm⟩ ↦ ?_⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p v
    by_cases hv : v = 0
    · rw [rembsJetQuad_def, hv]; simp only [map_zero]
      change ⟪(0 : V), (0 : V)⟫_ℝ + ∑ _j : Fin m, ⟪(0 : V), (0 : V)⟫_ℝ = 0; simp
    obtain ⟨γ, hγ, hγ0, hγ_deriv⟩ := exists_contMDiff_curve_mfderiv_eq (I := I) p v
    let v₀ : ℝ → V := deriv (x ∘ γ)
    let w : Fin n → ℝ → V := fun k ↦ deriv (ξ k ∘ γ)
    have hxγ_cd : ContDiff ℝ ∞ (x ∘ γ) := contMDiff_iff_contDiff.mp (hx.contMDiff.comp hγ)
    have hv₀_cont : Continuous v₀ := hxγ_cd.continuous_deriv (by simp)
    have hw_cont : ∀ k : Fin n, Continuous (w k) := fun k ↦
      (contMDiff_iff_contDiff.mp ((hξ k).comp hγ)).continuous_deriv (by simp)
    have hv₀_eq : ∀ s : ℝ, v₀ s = NormedSpace.fromTangentSpace (x (γ s))
        (mfderiv I 𝓘(ℝ, V) x (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) :=
      fun s ↦ deriv_comp_eq_mfderiv hx.contMDiff (hγ s)
    have hw_eq : ∀ (k : Fin n) (s : ℝ), w k s = NormedSpace.fromTangentSpace (ξ k (γ s))
        (mfderiv I 𝓘(ℝ, V) (ξ k) (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) :=
      fun k s ↦ deriv_comp_eq_mfderiv (hξ k) (hγ s)
    have hmf_p : ∀ {q : M}, q = p → ∀ (u : E) (f : M → V),
        NormedSpace.fromTangentSpace (f q) (mfderiv I 𝓘(ℝ, V) f q u) =
          NormedSpace.fromTangentSpace (f p) (mfderiv I 𝓘(ℝ, V) f p u) := by rintro _ rfl _ _; rfl
    have hv₀0_ne : v₀ 0 ≠ 0 := by
      rw [hv₀_eq 0, hmf_p hγ0 (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) x,
        congrArg (fun u : TangentSpace I p ↦
          NormedSpace.fromTangentSpace (x p) (mfderiv I 𝓘(ℝ, V) x p u)) hγ_deriv]
      exact fun h0 ↦ hv (hx.mfderiv_injective (by simp) p
        (((NormedSpace.fromTangentSpace (x p)).map_eq_zero_iff.mp h0).trans (map_zero _).symm))
    let g : ℝ → ℝ := fun s ↦ 4 * vecRembsQuad (v₀ s) (fun k ↦ w k s) ⟨m, hm⟩
    have hg_rembs : ∀ (s : ℝ) (r : Fin n),
        vecRembsQuad (v₀ s) (fun k ↦ w k s) r =
          rembsJetQuad I x ξ r (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) := fun s r ↦ by
      simp only [vecRembsQuad, rembsJetQuad_def, hv₀_eq s, hw_eq _ s]; rfl
    have hg_cont : Continuous g := by dsimp [g, vecRembsQuad]; fun_prop
    by_contra hrembs_ne
    have hg0_ne : g 0 ≠ 0 := by
      have hquad_p : ∀ {q : M}, q = p → ∀ u : TangentSpace I q,
          (u : E) = (v : E) → rembsJetQuad I x ξ ⟨m, hm⟩ q u = rembsJetQuad I x ξ ⟨m, hm⟩ p v := by
        rintro _ rfl u hu; congr 1
      dsimp [g]
      rw [hg_rembs 0 ⟨m, hm⟩, hquad_p hγ0 (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) hγ_deriv]
      exact mul_ne_zero (by norm_num) hrembs_ne
    obtain ⟨ε₀, hε₀_pos, hs_c₀, hF_int, hint_F_ne⟩ :=
      exists_Icc_integral_div_ne_zero hg_cont hv₀_cont hg0_ne hv₀0_ne
    let c₀ : ℝ := ‖v₀ 0‖ / 2
    have hc₀_pos : 0 < c₀ := half_pos (norm_pos_iff.mpr hv₀0_ne)
    let F : ℝ → ℝ := fun s ↦ g s / (2 * ‖v₀ s‖)
    have hsum_cont : Continuous (fun s : ℝ ↦ ‖v₀ s‖ + ∑ k : Fin n, ‖w k s‖) := by fun_prop
    obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc 0 ε₀) hsum_cont.continuousOn
    let M_bd : ℝ := max M_raw 0
    have hMv : ∀ s ∈ Set.Icc 0 ε₀, ‖v₀ s‖ ≤ M_bd := fun s hs ↦ by
      have h1 : ‖v₀ s‖ + ∑ k : Fin n, ‖w k s‖ ≤ M_raw :=
        (le_abs_self _).trans (by simpa using hM_raw s hs)
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)).trans
        (h1.trans (le_max_left _ _))
    have hMw : ∀ s ∈ Set.Icc 0 ε₀, ∀ k : Fin n, ‖w k s‖ ≤ M_bd := fun s hs k ↦ by
      have h1 : ‖v₀ s‖ + ∑ j : Fin n, ‖w j s‖ ≤ M_raw :=
        (le_abs_self _).trans (by simpa using hM_raw s hs)
      exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j s)) (Finset.mem_univ k)).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (h1.trans (le_max_left _ _)))
    let C₁ : ℝ := (4 * ((n + 1 : ℝ) * M_bd ^ 2)) * (2 * (n : ℝ) * M_bd) / (2 * c₀ ^ 2) +
      (4 * (n : ℝ) * ((n + 1 : ℝ) * M_bd ^ 2) + 4 * (n : ℝ) ^ 2 * M_bd ^ 2) / c₀
    have hC₁_nn : 0 ≤ C₁ := by have : 0 ≤ M_bd := le_max_right _ _; dsimp [C₁]; positivity
    have hlim_int : Tendsto (fun t : ℝ ↦
        (curveArcLength (polyDeformation x ξ t ∘ γ) 0 ε₀ - curveArcLength (x ∘ γ) 0 ε₀) /
          t ^ (m + 1)) (𝓝[≠] 0) (𝓝 (∫ s in Set.Icc 0 ε₀, F s)) := by
      rw [Metric.tendsto_nhds]
      intro ε_lim hε_lim
      refine Metric.mem_nhdsWithin_iff.mpr ?_
      let r_t : ℝ := min 1 (ε_lim / (2 * (ε₀ * C₁ + 1)))
      refine ⟨r_t, by dsimp [r_t]; positivity, fun t ⟨ht_ball, ht_ne⟩ ↦ ?_⟩
      have ht0 : t ≠ 0 := ht_ne
      have ht_lt : |t| < r_t := by simpa [Metric.mem_ball, Real.dist_eq] using ht_ball
      have ht1 : |t| ≤ 1 := ht_lt.le.trans (min_le_left _ _)
      have hint_t : IntegrableOn (fun s ↦ ‖deriv (polyDeformation x ξ t ∘ γ) s‖)
          (Set.Ioo 0 ε₀) := integrableOn_norm_deriv_Ioo
        ((contMDiff_iff_contDiff.mp
          ((contMDiff_polyDeformation hx.contMDiff hξ t).comp hγ)).contDiffOn.of_le (by simp))
      have hint₀ : IntegrableOn (fun s ↦ ‖deriv (x ∘ γ) s‖) (Set.Ioo 0 ε₀) :=
        integrableOn_norm_deriv_Ioo (hxγ_cd.contDiffOn.of_le (by simp))
      have hint_F_oo : IntegrableOn F (Set.Ioo 0 ε₀) := by
        simpa only [IntegrableOn, MeasureTheory.restrict_Ioo_eq_restrict_Icc] using hF_int
      have hpt_err : ∀ s ∈ Set.Ioo 0 ε₀,
          |(‖deriv (polyDeformation x ξ t ∘ γ) s‖ - ‖deriv (x ∘ γ) s‖) / t ^ (m + 1) - F s| ≤
            C₁ * |t| := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 ε₀ := ⟨hs.1.le, hs.2.le⟩
        have hd_t : deriv (polyDeformation x ξ t ∘ γ) s =
            v₀ s + ∑ k : Fin n, (2 * t ^ (k.val + 1)) • w k s := by
          rw [deriv_comp_eq_mfderiv (contMDiff_polyDeformation hx.contMDiff hξ t) (hγ s)]
          have hm_eq : NormedSpace.fromTangentSpace (polyDeformation x ξ t (γ s))
              (mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) =
              NormedSpace.fromTangentSpace (x (γ s))
                (mfderiv I 𝓘(ℝ, V) x (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) +
                ∑ k : Fin n, (2 * t ^ (k.val + 1)) •
                  NormedSpace.fromTangentSpace (ξ k (γ s))
                    (mfderiv I 𝓘(ℝ, V) (ξ k) (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) :=
            mfderiv_polyDeformation ((hx.contMDiff (γ s)).mdifferentiableAt (by simp))
              (fun k ↦ (hξ k (γ s)).mdifferentiableAt (by simp)) t (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
          rw [hm_eq, ← hv₀_eq s]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← hw_eq k s]
        rw [hd_t]
        exact abs_div_norm_add_poly_sum_sub_le (v₀ s) (fun k ↦ w k s) hm hc₀_pos (hs_c₀ s hs_mem)
          (hMv s hs_mem) (hMw s hs_mem) ht0 ht1 fun r hr ↦ by
            rw [hg_rembs s r]; exact ih r.val hr r.isLt (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
      have hfin_oo : volume (Set.Ioo 0 ε₀) ≠ ⊤ :=
        ((measure_mono Set.Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
      have hint_diff : IntegrableOn
          (fun s ↦ (‖deriv (polyDeformation x ξ t ∘ γ) s‖ - ‖deriv (x ∘ γ) s‖) / t ^ (m + 1))
          (Set.Ioo 0 ε₀) := (Integrable.sub hint_t hint₀).div_const _
      change dist ((curveArcLength (polyDeformation x ξ t ∘ γ) 0 ε₀ -
          curveArcLength (x ∘ γ) 0 ε₀) / t ^ (m + 1)) (∫ s in Set.Icc 0 ε₀, F s) < ε_lim
      rw [Real.dist_eq, curveArcLength_eq_integral_deriv, curveArcLength_eq_integral_deriv,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Icc, ← MeasureTheory.integral_sub hint_t hint₀,
        ← MeasureTheory.integral_div, ← MeasureTheory.integral_sub hint_diff hint_F_oo,
        ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
      calc
        ∫ s in Set.Ioo 0 ε₀,
            ‖(‖deriv (polyDeformation x ξ t ∘ γ) s‖ - ‖deriv (x ∘ γ) s‖) / t ^ (m + 1) - F s‖
            ≤ ∫ _s in Set.Ioo 0 ε₀, C₁ * |t| := by
          refine MeasureTheory.integral_mono_ae (hint_diff.sub hint_F_oo).norm
            (integrableOn_const (hs := hfin_oo)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          simpa [Real.norm_eq_abs] using hpt_err s hs
        _ = ε₀ * (C₁ * |t|) := by
          rw [MeasureTheory.restrict_Ioo_eq_restrict_Icc]
          simp [Real.volume_real_Icc_of_le hε₀_pos.le]
        _ ≤ (ε₀ * C₁ + 1) * |t| := by nlinarith [abs_nonneg t]
        _ < (ε₀ * C₁ + 1) * (ε_lim / (2 * (ε₀ * C₁ + 1))) := by
          gcongr; exact ht_lt.trans_le (min_le_right _ _)
        _ = ε_lim / 2 := by
          have hpos : (ε₀ * C₁ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
        _ < ε_lim := half_lt_self hε_lim
    exact hint_F_ne (tendsto_nhds_unique hlim_int
      (tendsto_div_pow_nhdsNE_zero_of_isLittleO hm (hflex hε₀_pos.le hγ)))

/-- **Rembs's Equivalence Theorem**: for a smooth immersion `x : M → V` of a finite-dimensional
smooth boundaryless manifold into a real inner product space, `ξ : Fin n → M → V` is a geometric
$n$-th order infinitesimal flex if and only if it satisfies Rembs's differential system
`IsNthOrderFlexDiffEq I x ξ`. -/
theorem isNthOrderFlex_iff_diffEq {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsNthOrderFlex I x ξ ↔ IsNthOrderFlexDiffEq I x ξ :=
  ⟨fun h ↦ isNthOrderFlexDiffEq_of_forall_contMDiff hx h.1
    fun _ _ hab _ hγ ↦ h.2 hab hγ.contMDiffOn, isNthOrderFlex_of_diffEq hx⟩

/-- Testing $o(t^n)$ arc-length stationarity along globally smooth curves `γ : ℝ → M` suffices
for `IsNthOrderFlex I x ξ` when `x` is a smooth immersion. -/
theorem isNthOrderFlex_iff_forall_contMDiff {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsNthOrderFlex I x ξ ↔
      (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
          (fun t ↦ curveArcLength (polyDeformation x ξ t ∘ γ) a b - curveArcLength (x ∘ γ) a b)
            =o[𝓝 0] (fun t ↦ t ^ n) :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hab _ hγ ↦ h.2 hab hγ.contMDiffOn⟩,
    fun ⟨hξ, hflex⟩ ↦ (isNthOrderFlex_iff_diffEq hx).mpr
      (isNthOrderFlexDiffEq_of_forall_contMDiff hx hξ hflex)⟩

/-- A smooth tuple `ξ` is a geometric $n$-th order flex of a smooth immersion `x` if and only if
the pointwise first fundamental form variation along `polyDeformation x ξ t` is $o(t^n)$. -/
theorem isNthOrderFlex_iff_firstFundForm_isLittleO {x : M → V} {n : ℕ} {ξ : Fin n → M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsNthOrderFlex I x ξ ↔
      (∀ k : Fin n, ContMDiff I 𝓘(ℝ, V) ∞ (ξ k)) ∧
        ∀ (p : M) (v : TangentSpace I p),
          (fun t ↦ ‖mfderiv I 𝓘(ℝ, V) (polyDeformation x ξ t) p v‖ ^ 2 -
              ‖mfderiv I 𝓘(ℝ, V) x p v‖ ^ 2)
            =o[𝓝 0] (fun t ↦ t ^ n) :=
  (isNthOrderFlex_iff_diffEq hx).trans (isNthOrderFlexDiffEq_iff_firstFundForm_isLittleO hx)

/-- Truncating a geometric $n$-th order infinitesimal flex of a smooth immersion `x` to its first
`m` fields (`m ≤ n`) yields a geometric $m$-th order infinitesimal flex. -/
theorem IsNthOrderFlex.take {x : M → V} {n m : ℕ} {ξ : Fin n → M → V}
    (h : IsNthOrderFlex I x ξ) (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) (hm : m ≤ n) :
    IsNthOrderFlex I x (fun k : Fin m ↦ ξ (Fin.castLE hm k)) := by
  rw [isNthOrderFlex_iff_diffEq hx] at h ⊢
  exact ⟨fun k ↦ h.1 (Fin.castLE hm k), fun k p v ↦ by
    simpa [rembsJetQuad_def] using h.2 (Fin.castLE hm k) p v⟩

end RembsEquivalence

/-! ### First-order, second-order, extension, polarization, and 2D coordinate PDEs -/

section LowOrderDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (I) in
/-- A smooth vector field `ξ₁ : M → V` is a **first-order infinitesimal flex** of `x : M → V` if
the singleton tuple `![ξ₁]` is a first-order geometric flex (`IsNthOrderFlex I x ![ξ₁]`). -/
def IsFirstOrderFlex (x ξ₁ : M → V) : Prop := IsNthOrderFlex I x ![ξ₁]

/-- Definitional unfolding of `Manifold.IsFirstOrderFlex`. -/
theorem isFirstOrderFlex_def {x ξ₁ : M → V} :
    IsFirstOrderFlex I x ξ₁ = IsNthOrderFlex I x ![ξ₁] := rfl

@[simp, grind =]
theorem isFirstOrderFlex_iff {x ξ₁ : M → V} :
    IsFirstOrderFlex I x ξ₁ ↔ IsNthOrderFlex I x ![ξ₁] := Iff.rfl

/-- Every first-order infinitesimal flex is smooth. -/
theorem IsFirstOrderFlex.contMDiff {x ξ₁ : M → V} (h : IsFirstOrderFlex I x ξ₁) :
    ContMDiff I 𝓘(ℝ, V) ∞ ξ₁ := IsNthOrderFlex.contMDiff h 0

variable (I) in
/-- A pair of smooth vector fields `ξ₁, ξ₂ : M → V` is a **second-order infinitesimal flex** of
`x : M → V` if `![ξ₁, ξ₂]` is a second-order geometric flex (`IsNthOrderFlex I x ![ξ₁, ξ₂]`). -/
def IsSecondOrderFlex (x ξ₁ ξ₂ : M → V) : Prop := IsNthOrderFlex I x ![ξ₁, ξ₂]

/-- Definitional unfolding of `Manifold.IsSecondOrderFlex`. -/
theorem isSecondOrderFlex_def {x ξ₁ ξ₂ : M → V} :
    IsSecondOrderFlex I x ξ₁ ξ₂ = IsNthOrderFlex I x ![ξ₁, ξ₂] := rfl

@[simp, grind =]
theorem isSecondOrderFlex_iff {x ξ₁ ξ₂ : M → V} :
    IsSecondOrderFlex I x ξ₁ ξ₂ ↔ IsNthOrderFlex I x ![ξ₁, ξ₂] := Iff.rfl

/-- The first component `ξ₁` of a second-order infinitesimal flex is smooth. -/
theorem IsSecondOrderFlex.contMDiff_left {x ξ₁ ξ₂ : M → V} (h : IsSecondOrderFlex I x ξ₁ ξ₂) :
    ContMDiff I 𝓘(ℝ, V) ∞ ξ₁ := IsNthOrderFlex.contMDiff h 0

/-- The second component `ξ₂` of a second-order infinitesimal flex is smooth. -/
theorem IsSecondOrderFlex.contMDiff_right {x ξ₁ ξ₂ : M → V} (h : IsSecondOrderFlex I x ξ₁ ξ₂) :
    ContMDiff I 𝓘(ℝ, V) ∞ ξ₂ := IsNthOrderFlex.contMDiff h 1

variable (I) in
/-- A first-order flex `ξ₁` **extends to a second-order infinitesimal flex** if there exists a
companion field `ξ₂ : M → V` such that `IsSecondOrderFlex I x ξ₁ ξ₂`. -/
def ExtendsToSecondOrderFlex (x ξ₁ : M → V) : Prop :=
  ∃ ξ₂ : M → V, IsSecondOrderFlex I x ξ₁ ξ₂

/-- Definitional unfolding of `Manifold.ExtendsToSecondOrderFlex`. -/
theorem extendsToSecondOrderFlex_def {x ξ₁ : M → V} :
    ExtendsToSecondOrderFlex I x ξ₁ = ∃ ξ₂ : M → V, IsSecondOrderFlex I x ξ₁ ξ₂ := rfl

@[simp, grind =]
theorem extendsToSecondOrderFlex_iff {x ξ₁ : M → V} :
    ExtendsToSecondOrderFlex I x ξ₁ ↔ ∃ ξ₂ : M → V, IsSecondOrderFlex I x ξ₁ ξ₂ := Iff.rfl

/-- Witnessing `ExtendsToSecondOrderFlex I x ξ₁` from `IsSecondOrderFlex I x ξ₁ ξ₂`. -/
theorem IsSecondOrderFlex.extendsToSecondOrderFlex {x ξ₁ ξ₂ : M → V}
    (h : IsSecondOrderFlex I x ξ₁ ξ₂) : ExtendsToSecondOrderFlex I x ξ₁ := ⟨ξ₂, h⟩

end LowOrderDefs

section LowOrderPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The first component `ξ₁` of a second-order infinitesimal flex of a smooth immersion `x` is a
first-order infinitesimal flex. -/
theorem IsSecondOrderFlex.isFirstOrderFlex {x ξ₁ ξ₂ : M → V}
    (h : IsSecondOrderFlex I x ξ₁ ξ₂) (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsFirstOrderFlex I x ξ₁ := by
  have h1 := IsNthOrderFlex.take h hx (by decide : 1 ≤ 2)
  have hfun : (fun k : Fin 1 ↦ (![ξ₁, ξ₂] : Fin 2 → M → V) (Fin.castLE (by decide) k)) = ![ξ₁] := by
    funext k; fin_cases k; rfl
  rwa [hfun] at h1

/-- First-order infinitesimal flex PDE characterization: `ξ₁` is a first-order flex of a smooth
immersion `x` if and only if `ξ₁` is smooth and
`⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) ξ₁ p v⟫_ℝ = 0` for all `(p, v)`. -/
theorem isFirstOrderFlex_iff_inner_mfderiv_eq_zero {x ξ₁ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsFirstOrderFlex I x ξ₁ ↔
      ContMDiff I 𝓘(ℝ, V) ∞ ξ₁ ∧
        ∀ (p : M) (v : TangentSpace I p),
          ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) ξ₁ p v⟫_ℝ = 0 := by
  rw [isFirstOrderFlex_iff, isNthOrderFlex_iff_diffEq hx, isNthOrderFlexDiffEq_iff,
    Fin.forall_fin_one, Fin.forall_fin_one]
  simp only [Matrix.cons_val_zero, rembsJetQuad_fin_one]; rfl

/-- Polarized symmetric bilinear characterization of first-order infinitesimal flexes:
`⟪dx_p(v), d(ξ₁)_p(w)⟫_ℝ + ⟪dx_p(w), d(ξ₁)_p(v)⟫_ℝ = 0` for all `p` and `v, w ∈ T_p M`. -/
theorem isFirstOrderFlex_iff_symm_inner_mfderiv_eq_zero {x ξ₁ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsFirstOrderFlex I x ξ₁ ↔
      ContMDiff I 𝓘(ℝ, V) ∞ ξ₁ ∧
        ∀ (p : M) (v w : TangentSpace I p),
          ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) ξ₁ p w⟫_ℝ +
            ⟪mfderiv I 𝓘(ℝ, V) x p w, mfderiv I 𝓘(ℝ, V) ξ₁ p v⟫_ℝ = 0 := by
  rw [isFirstOrderFlex_iff_inner_mfderiv_eq_zero hx]
  refine and_congr_right fun _ ↦ ⟨fun h p v w ↦ ?_, fun h p v ↦ by linarith [h p v v]⟩
  let Lx : TangentSpace I p →L[ℝ] V := mfderiv I 𝓘(ℝ, V) x p
  let Lξ : TangentSpace I p →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ξ₁ p
  have hvw : ⟪Lx (v + w), Lξ (v + w)⟫_ℝ = 0 := h p (v + w)
  have hv : ⟪Lx v, Lξ v⟫_ℝ = 0 := h p v
  have hw : ⟪Lx w, Lξ w⟫_ℝ = 0 := h p w
  have hexp : ⟪Lx (v + w), Lξ (v + w)⟫_ℝ =
      ⟪Lx v, Lξ v⟫_ℝ + ⟪Lx v, Lξ w⟫_ℝ + ⟪Lx w, Lξ v⟫_ℝ + ⟪Lx w, Lξ w⟫_ℝ := by
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  change ⟪Lx v, Lξ w⟫_ℝ + ⟪Lx w, Lξ v⟫_ℝ = 0; linarith

/-- Second-order infinitesimal flex PDE characterization: `(ξ₁, ξ₂)` is a second-order flex of a
smooth immersion `x` if and only if `ξ₁, ξ₂` are smooth and satisfy
`⟪dx_p(v), d(ξ₁)_p(v)⟫_ℝ = 0` and `⟪dx_p(v), d(ξ₂)_p(v)⟫_ℝ + ⟪d(ξ₁)_p(v), d(ξ₁)_p(v)⟫_ℝ = 0`
for all `(p, v)`. -/
theorem isSecondOrderFlex_iff_inner_mfderiv_eq_zero {x ξ₁ ξ₂ : M → V}
    (hx : IsImmersion I 𝓘(ℝ, V) ∞ x) :
    IsSecondOrderFlex I x ξ₁ ξ₂ ↔
      ContMDiff I 𝓘(ℝ, V) ∞ ξ₁ ∧ ContMDiff I 𝓘(ℝ, V) ∞ ξ₂ ∧
        ∀ (p : M) (v : TangentSpace I p),
          ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) ξ₁ p v⟫_ℝ = 0 ∧
            ⟪mfderiv I 𝓘(ℝ, V) x p v, mfderiv I 𝓘(ℝ, V) ξ₂ p v⟫_ℝ +
              ⟪mfderiv I 𝓘(ℝ, V) ξ₁ p v, mfderiv I 𝓘(ℝ, V) ξ₁ p v⟫_ℝ = 0 := by
  rw [isSecondOrderFlex_iff, isNthOrderFlex_iff_diffEq hx, isNthOrderFlexDiffEq_iff,
    Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    rembsJetQuad_fin_two_zero, rembsJetQuad_fin_two_one, ← forall_and, and_assoc]; rfl

end LowOrderPDE

section CoordPDE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem inner_mfderiv_selfModel_eq_inner_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x ξ₁ : F → V) (p v w : F) :
    ⟪mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) x p v, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) ξ₁ p w⟫_ℝ =
      ⟪fderiv ℝ x p v, fderiv ℝ ξ₁ p w⟫_ℝ := by
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]; rfl

/-- Classical three-equation coordinate PDE characterization of first-order infinitesimal flexes
for a smooth parametrized surface `x : EuclideanSpace ℝ (Fin 2) → V`:
$\langle x_u, (\xi_1)_u \rangle = 0$,
$\langle x_u, (\xi_1)_v \rangle + \langle x_v, (\xi_1)_u \rangle = 0$, and
$\langle x_v, (\xi_1)_v \rangle = 0$. -/
theorem isFirstOrderFlex_iff_coordPDE {x ξ₁ : EuclideanSpace ℝ (Fin 2) → V}
    (hx : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V) ∞ x) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ ↔
      ContDiff ℝ ∞ ξ₁ ∧
        ∀ p : EuclideanSpace ℝ (Fin 2),
          ⟪fderiv ℝ x p (EuclideanSpace.single 0 1),
            fderiv ℝ ξ₁ p (EuclideanSpace.single 0 1)⟫_ℝ = 0 ∧
          ⟪fderiv ℝ x p (EuclideanSpace.single 0 1),
            fderiv ℝ ξ₁ p (EuclideanSpace.single 1 1)⟫_ℝ +
            ⟪fderiv ℝ x p (EuclideanSpace.single 1 1),
              fderiv ℝ ξ₁ p (EuclideanSpace.single 0 1)⟫_ℝ = 0 ∧
          ⟪fderiv ℝ x p (EuclideanSpace.single 1 1),
            fderiv ℝ ξ₁ p (EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  rw [isFirstOrderFlex_iff_symm_inner_mfderiv_eq_zero hx, contMDiff_iff_contDiff]
  refine and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p v w ↦ ?_⟩
  · have h00 := h p e₀ e₀
    have h01 := h p e₀ e₁
    have h11 := h p e₁ e₁
    rw [inner_mfderiv_selfModel_eq_inner_fderiv] at h00 h11
    rw [inner_mfderiv_selfModel_eq_inner_fderiv, inner_mfderiv_selfModel_eq_inner_fderiv] at h01
    exact ⟨by linarith, h01, by linarith⟩
  · obtain ⟨h00, h01, h11⟩ := h p
    let v' : EuclideanSpace ℝ (Fin 2) := v
    let w' : EuclideanSpace ℝ (Fin 2) := w
    have hv_eq : v' = v'.ofLp 0 • e₀ + v'.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
    have hw_eq : w' = w'.ofLp 0 • e₀ + w'.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
    change ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V) x p v',
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V) ξ₁ p w'⟫_ℝ +
        ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V) x p w',
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, V) ξ₁ p v'⟫_ℝ = 0
    rw [inner_mfderiv_selfModel_eq_inner_fderiv, inner_mfderiv_selfModel_eq_inner_fderiv,
      hv_eq, hw_eq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    dsimp [e₀, e₁]
    linear_combination
      (2 * v'.ofLp 0 * w'.ofLp 0) * h00 +
        (v'.ofLp 0 * w'.ofLp 1 + v'.ofLp 1 * w'.ofLp 0) * h01 +
        (2 * v'.ofLp 1 * w'.ofLp 1) * h11

end CoordPDE

end Manifold

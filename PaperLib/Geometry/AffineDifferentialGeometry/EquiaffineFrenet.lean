module

public import PaperLib.Geometry.AffineDifferentialGeometry.PlaneCurve

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Equiaffine Moving Frames, Frenet Equations, and Blaschke Conic Classification

Equiaffine moving frames, Frenet differential equations, and Blaschke's conic classification for
curves $\gamma : \mathbb{R} \to V$ in a two-dimensional real normed space $(V, \omega)$:
1. **Frenet system**: `Affine.equiaffineTangent`, `Affine.equiaffineNormal`,
   `Affine.equiaffineCurvature`, two-dimensional Cramer frame expansion, equiaffine Frenet ODEs,
   and unimodular affine invariance of curvature.
2. **Blaschke conic classification**: full `↔` characterizations of parabolas ($\kappa = 0$),
   ellipses ($\kappa = \Omega^2 > 0$), and hyperbolas ($\kappa = -\Omega^2 < 0$) on nonempty open
   convex subsets of $\mathbb{R}$, explicit planar models, and `[Nontrivial]` separating witnesses.

## Main declarations

- `Affine.equiaffineTangent`, `Affine.equiaffineNormal`, `Affine.equiaffineCurvature`,
  `Affine.cramer_frame_expansion`, `Affine.hasDerivAt_equiaffineNormal`,
  `Affine.iteratedDeriv_three_add_equiaffineCurvature_smul_deriv`.
- `Affine.isEquiaffineArcLengthOn_and_curvature_eq_zero_iff`,
  `Affine.isEquiaffineArcLengthOn_and_curvature_eq_sq_iff`,
  `Affine.isEquiaffineArcLengthOn_and_curvature_eq_neg_sq_iff`, `Affine.planarParabola`,
  `Affine.planarUnitCircle`, `Affine.planarUnitHyperbola`, `Affine.planarExpHyperbola`.

## References

* Muhittin Evren Aydın, Nursemin Çavdar, Mahmut Ergüt, *Constant curvature curves in dual affine
  and dual Lorentz-Minkowski planes*, arXiv:2512.01593 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Matrix Topology

namespace Affine

section PrivateAlgebraHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma alt_swap (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v : V) : ω ![v, u] = -ω ![u, v] := by
  simpa using alternatingTwoForm_linear_comb ω 0 1 1 0 u v

private lemma alt_right_basis {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {e₁ e₂ : V} (hω : ω ![e₁, e₂] = 1)
    (c₁ c₂ : ℝ) : ω ![c₁ • e₁ + c₂ • e₂, e₂] = c₁ := by
  rw [show ![c₁ • e₁ + c₂ • e₂, e₂] = ![c₁ • e₁ + c₂ • e₂, (0 : ℝ) • e₁ + (1 : ℝ) • e₂] by simp,
    alternatingTwoForm_linear_comb, hω]; ring

private lemma alt_left_basis {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {e₁ e₂ : V} (hω : ω ![e₁, e₂] = 1)
    (c₁ c₂ : ℝ) : ω ![e₁, c₁ • e₁ + c₂ • e₂] = c₂ := by
  rw [show ![e₁, c₁ • e₁ + c₂ • e₂] = ![(1 : ℝ) • e₁ + (0 : ℝ) • e₂, c₁ • e₁ + c₂ • e₂] by simp,
    alternatingTwoForm_linear_comb, hω]; ring

end PrivateAlgebraHelpers

section PrivateCalculusHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma deriv3_affineMap_comp [FiniteDimensional ℝ V] (A : V →ᵃ[ℝ] V) {γ : ℝ → V} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (deriv (A ∘ γ))) t = A.linear (deriv (deriv (deriv γ)) t) := by
  have hev : deriv (deriv (A ∘ γ)) =ᶠ[𝓝 t] fun s ↦ A.linear (deriv (deriv γ) s) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_deriv_affineMap_comp A (hs.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  exact hev.deriv_eq.trans
    (A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma eq_of_hasDerivAt_zero_on_open_convex {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {f : ℝ → V} (hf : ∀ s ∈ I, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ := by
  refine hI_conv.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen hI_open hs]; ext; simp [(hf s hs).deriv]

private lemma eqOn_open_deriv {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → V} (h : Set.EqOn f g I) :
    Set.EqOn (deriv f) (deriv g) I :=
  fun _ hs ↦ (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds hs, h⟩).deriv_eq

private lemma eqOn_open_jets {I : Set ℝ} (hI_open : IsOpen I) {γ F : ℝ → V} (hF : ContDiff ℝ 3 F)
    (hγF : Set.EqOn γ F I) {t : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ 2 γ t ∧ deriv γ t = deriv F t ∧ deriv (deriv γ) t = deriv (deriv F) t ∧
      deriv (deriv (deriv γ)) t = deriv (deriv (deriv F)) t := by
  have h1 := eqOn_open_deriv hI_open hγF; have h2 := eqOn_open_deriv hI_open h1
  refine ⟨(hF.contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI_open.mem_nhds ht, hγF⟩),
    h1 ht, h2 ht, eqOn_open_deriv hI_open h2 ht⟩

private lemma hasDerivAt_affine_comb2 {f₁ f₂ : ℝ → ℝ} {a₁ a₂ t : ℝ} (hf₁ : HasDerivAt f₁ a₁ t)
    (hf₂ : HasDerivAt f₂ a₂ t) (c₀ u₁ u₂ : V) :
    HasDerivAt (fun s ↦ c₀ + f₁ s • u₁ + f₂ s • u₂) (a₁ • u₁ + a₂ • u₂) t := by
  have h : HasDerivAt (fun s ↦ c₀ + f₁ s • u₁ + f₂ s • u₂) (0 + a₁ • u₁ + a₂ • u₂) t :=
    ((hasDerivAt_const t c₀).add (hf₁.smul_const u₁)).add (hf₂.smul_const u₂)
  simpa only [zero_add] using h

end PrivateCalculusHelpers

section MovingFrameAndFrenet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *equiaffine tangent vector* $T_{\mathrm{aff}}(\gamma)(t) := \gamma'(t)$. -/
noncomputable def equiaffineTangent (γ : ℝ → V) (t : ℝ) : V := deriv γ t

/-- Definitional equality for `Affine.equiaffineTangent`. -/
lemma equiaffineTangent_def (γ : ℝ → V) : equiaffineTangent γ = deriv γ := by rfl

/-- Pointwise evaluation of `Affine.equiaffineTangent` at parameter `t`. -/
@[grind =] lemma equiaffineTangent_apply (γ : ℝ → V) (t : ℝ) :
    equiaffineTangent γ t = deriv γ t := by rfl

/-- A constant curve has vanishing equiaffine tangent vector everywhere. -/
@[simp] lemma equiaffineTangent_const (c : V) (t : ℝ) :
    equiaffineTangent (fun _ ↦ c) t = 0 := deriv_const t c

/-- The *equiaffine normal vector* $N_{\mathrm{aff}}(\gamma)(t) := \gamma''(t)$. -/
noncomputable def equiaffineNormal (γ : ℝ → V) (t : ℝ) : V := deriv (deriv γ) t

/-- Definitional equality for `Affine.equiaffineNormal`. -/
lemma equiaffineNormal_def (γ : ℝ → V) : equiaffineNormal γ = deriv (deriv γ) := by rfl

/-- Pointwise evaluation of `Affine.equiaffineNormal` at parameter `t`. -/
@[grind =] lemma equiaffineNormal_apply (γ : ℝ → V) (t : ℝ) :
    equiaffineNormal γ t = deriv (deriv γ) t := by rfl

/-- A constant curve has vanishing equiaffine normal vector everywhere. -/
@[simp] lemma equiaffineNormal_const (c : V) (t : ℝ) : equiaffineNormal (fun _ ↦ c) t = 0 := by
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  rw [equiaffineNormal_apply, hd, deriv_const]

/-- The *equiaffine curvature* $\kappa_{\mathrm{aff}}(\omega, \gamma)(t) :=
\omega(\gamma''(t), \gamma'''(t))$. -/
noncomputable def equiaffineCurvature (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) : ℝ :=
  ω ![deriv (deriv γ) t, deriv (deriv (deriv γ)) t]

/-- Definitional equality for `Affine.equiaffineCurvature`. -/
lemma equiaffineCurvature_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) :
    equiaffineCurvature ω γ = fun t ↦ ω ![deriv (deriv γ) t, deriv (deriv (deriv γ)) t] := by rfl

/-- Pointwise evaluation of `Affine.equiaffineCurvature` at parameter `t`. -/
@[grind =] lemma equiaffineCurvature_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V)
    (t : ℝ) :
    equiaffineCurvature ω γ t = ω ![deriv (deriv γ) t, deriv (deriv (deriv γ)) t] := by rfl

/-- A constant curve has vanishing equiaffine curvature everywhere. -/
@[simp] lemma equiaffineCurvature_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (t : ℝ) :
    equiaffineCurvature ω (fun _ ↦ c) t = 0 := by
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  have hd0 : deriv (fun _ : ℝ ↦ (0 : V)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
  rw [equiaffineCurvature_apply, hd, hd0, hd0]
  exact ω.map_eq_zero_of_eq (i := 0) (j := 1) ![0, 0] rfl Fin.zero_ne_one

/-- Any pair $(e_1, e_2)$ satisfying $\omega(e_1, e_2) = 1$ is $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_of_alternating_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {e₁ e₂ : V}
    (hω : ω ![e₁, e₂] = 1) : LinearIndependent ℝ ![e₁, e₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun x ↦ ω ![x, e₂]) hc
    rwa [alt_right_basis hω, show ω ![0, e₂] = 0 from by simpa using alt_right_basis hω 0 0] at h
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun x ↦ ω ![e₁, x]) hc
    rwa [alt_left_basis hω, show ω ![e₁, 0] = 0 from by simpa using alt_left_basis hω 0 0] at h
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- **Two-dimensional Cramer frame expansion**: $w = \omega(w, e_2) e_1 + \omega(e_1, w) e_2$. -/
theorem cramer_frame_expansion (hV : Module.finrank ℝ V = 2) {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {e₁ e₂ : V}
    (hω : ω ![e₁, e₂] = 1) (w : V) : w = ω ![w, e₂] • e₁ + ω ![e₁, w] • e₂ := by
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_alternating_eq_one hω)
      (by simp [hV])
  have hw : w = b.repr w 0 • e₁ + b.repr w 1 • e₂ := by
    simpa [b, Fin.sum_univ_two] using (b.sum_repr w).symm
  have hc0 : ω ![w, e₂] = b.repr w 0 := by
    conv_lhs => rw [hw]; exact alt_right_basis hω (b.repr w 0) (b.repr w 1)
  have hc1 : ω ![e₁, w] = b.repr w 1 := by
    conv_lhs => rw [hw]; exact alt_left_basis hω (b.repr w 0) (b.repr w 1)
  rw [hc0, hc1]; exact hw

/-- **Uniqueness of Cramer frame coordinates** in dimension $2$. -/
theorem cramer_frame_coeff_iff (hV : Module.finrank ℝ V = 2) {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {e₁ e₂ : V}
    (hω : ω ![e₁, e₂] = 1) {c₁ c₂ : ℝ} {w : V} :
    c₁ • e₁ + c₂ • e₂ = w ↔ c₁ = ω ![w, e₂] ∧ c₂ = ω ![e₁, w] := by
  refine ⟨fun hw ↦ ?_, fun ⟨hc₁, hc₂⟩ ↦ ?_⟩
  · subst hw; exact ⟨(alt_right_basis hω c₁ c₂).symm, (alt_left_basis hω c₁ c₂).symm⟩
  · rw [hc₁, hc₂, ← cramer_frame_expansion hV hω w]

/-- Along a $C^3$ curve with $W_\omega(\gamma) = 1$ near $t$,
$\omega(\gamma'(t), \gamma'''(t)) = 0$. -/
theorem alternating_deriv_iteratedDeriv_three_eq_zero (hV : Module.finrank ℝ V = 2)
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t)
    (hW : ∀ᶠ s in 𝓝 t, affineWronskian ω γ s = 1) :
    ω ![deriv γ t, deriv (deriv (deriv γ)) t] = 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hd1 := ((hγ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2 := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hB := (alternatingTwoFormToCLM ω).hasDerivAt_of_bilinear (fun _ ↦ hd1) (fun _ ↦ hd2)
  have h0 :
      HasDerivAt (fun s ↦ alternatingTwoFormToCLM ω (deriv γ s) (deriv (deriv γ) s)) 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hW] with s hs
    simpa only [alternatingTwoFormToCLM_apply, affineWronskian_apply] using hs
  have heq := hB.unique h0
  rw [alternatingTwoFormToCLM_apply, alternatingTwoFormToCLM_apply,
    ω.map_eq_zero_of_eq (i := 0) (j := 1) ![deriv (deriv γ) t, deriv (deriv γ) t] rfl
      Fin.zero_ne_one,
    add_zero] at heq
  exact heq

/-- **First equiaffine Frenet equation (`HasDerivAt` form)**:
$T_{\mathrm{aff}}' = N_{\mathrm{aff}}$. -/
theorem hasDerivAt_equiaffineTangent {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    HasDerivAt (equiaffineTangent γ) (equiaffineNormal γ t) t := by
  rw [equiaffineTangent_def, equiaffineNormal_apply]
  exact ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

/-- **First equiaffine Frenet equation (`deriv` form)**. -/
theorem deriv_equiaffineTangent {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (equiaffineTangent γ) t = equiaffineNormal γ t := (hasDerivAt_equiaffineTangent hγ).deriv

/-- **Third-order equiaffine ODE**: $\gamma''' + \kappa_{\mathrm{aff}} \gamma' = 0$. -/
theorem iteratedDeriv_three_add_equiaffineCurvature_smul_deriv (hV : Module.finrank ℝ V = 2)
    {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t)
    (hW : ∀ᶠ s in 𝓝 t, affineWronskian ω γ s = 1) :
    deriv (deriv (deriv γ)) t + equiaffineCurvature ω γ t • deriv γ t = 0 := by
  have hWt : ω ![deriv γ t, deriv (deriv γ) t] = 1 := by
    simpa only [affineWronskian_apply] using hW.self_of_nhds
  have hexp := cramer_frame_expansion hV hWt (deriv (deriv (deriv γ)) t)
  rw [alternating_deriv_iteratedDeriv_three_eq_zero hV hγ hW, zero_smul, add_zero, alt_swap,
    neg_smul, ← equiaffineCurvature_apply] at hexp; rw [hexp, neg_add_cancel]

/-- **Second equiaffine Frenet equation (`HasDerivAt` form)**:
$N_{\mathrm{aff}}' = -\kappa_{\mathrm{aff}} T_{\mathrm{aff}}$. -/
theorem hasDerivAt_equiaffineNormal (hV : Module.finrank ℝ V = 2) {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t)
    (hW : ∀ᶠ s in 𝓝 t, affineWronskian ω γ s = 1) :
    HasDerivAt (equiaffineNormal γ) (-equiaffineCurvature ω γ t • equiaffineTangent γ t) t := by
  have hd2 := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have h3 := eq_neg_of_add_eq_zero_left
    (iteratedDeriv_three_add_equiaffineCurvature_smul_deriv hV hγ hW)
  rw [equiaffineNormal_def, equiaffineTangent_apply, neg_smul, ← h3]; exact hd2

/-- **Second equiaffine Frenet equation (`deriv` form)**. -/
theorem deriv_equiaffineNormal (hV : Module.finrank ℝ V = 2) {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {t : ℝ} (hγ : ContDiffAt ℝ 3 γ t) (hW : ∀ᶠ s in 𝓝 t, affineWronskian ω γ s = 1) :
    deriv (equiaffineNormal γ) t = -equiaffineCurvature ω γ t • equiaffineTangent γ t :=
  (hasDerivAt_equiaffineNormal hV hγ hW).deriv

/-- **Unimodular affine invariance of equiaffine curvature** in dimension $2$. -/
theorem equiaffineCurvature_affineMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {A : V →ᵃ[ℝ] V} (hdet : LinearMap.det A.linear = 1) {γ : ℝ → V} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) : equiaffineCurvature ω (A ∘ γ) t = equiaffineCurvature ω γ t := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  rw [equiaffineCurvature_apply, equiaffineCurvature_apply,
    deriv_deriv_affineMap_comp A (hγ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)),
    deriv3_affineMap_comp A hγ, alternatingTwoForm_comp_linearMap hV ω A.linear, hdet, one_mul]

end MovingFrameAndFrenet

section BlaschkeConicClassification

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma curve_jets_of_frenet (hV : Module.finrank ℝ V = 2) {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ}
    {I : Set ℝ} (hI_open : IsOpen I) {γ : ℝ → V} (hγ : ∀ t ∈ I, ContDiffAt ℝ 3 γ t)
    (hW : IsEquiaffineArcLengthOn ω γ I) {κ₀ : ℝ}
    (hκ : ∀ t ∈ I, equiaffineCurvature ω γ t = κ₀) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt γ (deriv γ s) s ∧ HasDerivAt (deriv γ) (deriv (deriv γ) s) s ∧
      HasDerivAt (deriv (deriv γ)) (-κ₀ • deriv γ s) s := by
  have hs3 := hγ s hs
  have hd0 := ((hs3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt
    one_ne_zero).hasDerivAt
  have hd1 := ((hs3.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd2_raw := (((hs3.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hW_ev := Filter.eventually_of_mem (hI_open.mem_nhds hs) fun _ hr ↦
    hW.affineWronskian_eq_one hr
  have h3 := eq_neg_of_add_eq_zero_left
    (iteratedDeriv_three_add_equiaffineCurvature_smul_deriv hV hs3 hW_ev)
  rw [hκ s hs, ← neg_smul] at h3; exact ⟨hd0, hd1, h3 ▸ hd2_raw⟩

private noncomputable def parabolaModel (p₀ v₁ v₂ : V) (t : ℝ) : V :=
  p₀ + t • v₁ + (t ^ 2 / 2) • v₂

private lemma parabolaModel_jets (p₀ v₁ v₂ : V) :
    ContDiff ℝ 3 (parabolaModel p₀ v₁ v₂) ∧
      (∀ t, deriv (parabolaModel p₀ v₁ v₂) t = v₁ + t • v₂) ∧
      (∀ t, deriv (deriv (parabolaModel p₀ v₁ v₂)) t = v₂) ∧
      (∀ t, deriv (deriv (deriv (parabolaModel p₀ v₁ v₂))) t = 0) := by
  have hcd : ContDiff ℝ 3 (parabolaModel p₀ v₁ v₂) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      (((contDiff_id.pow 2).div_const 2).smul contDiff_const)
  have hd1 : ∀ t, deriv (parabolaModel p₀ v₁ v₂) t = v₁ + t • v₂ := fun t ↦ by
    have hq := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring : 2 * t ^ (2 - 1) / 2 = t)
    change deriv (fun s ↦ p₀ + s • v₁ + (s ^ 2 / 2) • v₂) t = v₁ + t • v₂
    simpa only [one_smul] using (hasDerivAt_affine_comb2 (hasDerivAt_id' t) hq p₀ v₁ v₂).deriv
  have hd2 : ∀ t, deriv (deriv (parabolaModel p₀ v₁ v₂)) t = v₂ := fun t ↦ by
    rw [funext hd1]
    have h : HasDerivAt (fun s : ℝ ↦ v₁ + s • v₂) (0 + (1 : ℝ) • v₂) t :=
      (hasDerivAt_const t v₁).add ((hasDerivAt_id' t).smul_const v₂)
    simpa only [one_smul, zero_add] using h.deriv
  exact ⟨hcd, hd1, hd2, fun t ↦ by rw [funext hd2, deriv_const]⟩

/-- **Blaschke parabola classification ($\kappa_{\mathrm{aff}} = 0$)** on a nonempty open convex
subset $I \subseteq \mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_and_curvature_eq_zero_iff (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → V} (hγ : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) :
    (IsEquiaffineArcLengthOn ω γ I ∧ ∀ t ∈ I, equiaffineCurvature ω γ t = 0) ↔
      ∃ p₀ v₁ v₂ : V, ω ![v₁, v₂] = 1 ∧ ∀ t ∈ I, γ t = p₀ + t • v₁ + (t ^ 2 / 2) • v₂ := by
  refine ⟨fun ⟨hW, hκ⟩ ↦ ?_, fun ⟨p₀, v₁, v₂, hω1, hEq⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hI_ne
    let v₂ : V := deriv (deriv γ) t₀
    have hv₂ : ∀ s ∈ I, deriv (deriv γ) s = v₂ := fun s hs ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv
        (fun r hr ↦ by simpa using (curve_jets_of_frenet hV hI_open hγ hW hκ hr).2.2) hs ht₀
    let F₁ : ℝ → V := fun s ↦ deriv γ s - s • v₂
    have hF₁ : ∀ s ∈ I, F₁ s = F₁ t₀ := fun s hs ↦ by
      refine eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ ?_) hs ht₀
      have hd1 := (curve_jets_of_frenet hV hI_open hγ hW hκ hr).2.1
      have hd : HasDerivAt F₁ (deriv (deriv γ) r - (1 : ℝ) • v₂) r :=
        hd1.sub ((hasDerivAt_id' r).smul_const v₂)
      simpa [hv₂ r hr] using hd
    let v₁ : V := F₁ t₀
    have hdγ : ∀ s ∈ I, deriv γ s = v₁ + s • v₂ := fun s hs ↦ eq_add_of_sub_eq (hF₁ s hs)
    let F₀ : ℝ → V := fun s ↦ γ s - s • v₁ - (s ^ 2 / 2) • v₂
    have hF₀ : ∀ t ∈ I, F₀ t = F₀ t₀ := fun t ht ↦ by
      refine eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ ?_) ht ht₀
      have hd0 := (curve_jets_of_frenet hV hI_open hγ hW hκ hr).1
      have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r :=
        ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
      have hd : HasDerivAt F₀ (deriv γ r - (1 : ℝ) • v₁ - r • v₂) r :=
        (hd0.sub ((hasDerivAt_id' r).smul_const v₁)).sub (hq.smul_const v₂)
      exact hd.congr_deriv (by rw [hdγ r hr, one_smul]; abel)
    refine ⟨F₀ t₀, v₁, v₂, ?_, fun t ht ↦ ?_⟩
    · have hWt₀ := hW.affineWronskian_eq_one ht₀
      rw [affineWronskian_apply, hdγ t₀ ht₀, hv₂ t₀ ht₀] at hWt₀
      have hlin := alternatingTwoForm_linear_comb ω 1 t₀ 0 1 v₁ v₂
      simp only [one_smul, zero_smul, zero_add, mul_one, mul_zero, sub_zero, one_mul] at hlin
      exact hlin.symm.trans hWt₀
    · calc
        γ t = F₀ t + t • v₁ + (t ^ 2 / 2) • v₂ := by dsimp only [F₀]; abel
        _ = F₀ t₀ + t • v₁ + (t ^ 2 / 2) • v₂ := by rw [hF₀ t ht]
  · obtain ⟨hcd, hd1, hd2, hd3⟩ := parabolaModel_jets p₀ v₁ v₂
    have hEq' : Set.EqOn γ (parabolaModel p₀ v₁ v₂) I := hEq
    refine ⟨isEquiaffineArcLengthOn_iff.mpr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hcd_t, h1, h2, -⟩ := eqOn_open_jets hI_open hcd hEq' ht
      exact ⟨hcd_t, by
        rw [affineWronskian_apply, h1, h2, hd1 t, hd2 t]
        simpa [hω1] using alternatingTwoForm_linear_comb ω 1 t 0 1 v₁ v₂⟩
    · obtain ⟨-, -, h2, h3⟩ := eqOn_open_jets hI_open hcd hEq' ht
      rw [equiaffineCurvature_apply, h2, h3, hd2 t, hd3 t]
      simpa using alternatingTwoForm_linear_comb ω 1 0 0 0 v₂ v₁

private noncomputable def centralConicModel (f₁ f₂ : ℝ → ℝ) (c₀ u₁ u₂ : V) (t : ℝ) : V :=
  c₀ + f₁ t • u₁ + f₂ t • u₂

private lemma centralConicModel_jets {f₁ f₂ f₁' f₂' : ℝ → ℝ} {κ₀ : ℝ}
    (hf₁_cd : ContDiff ℝ 3 f₁) (hf₂_cd : ContDiff ℝ 3 f₂)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t) (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t)
    (hf₁' : ∀ t, HasDerivAt f₁' (-κ₀ * f₁ t) t) (hf₂' : ∀ t, HasDerivAt f₂' (-κ₀ * f₂ t) t)
    (c₀ u₁ u₂ : V) :
    ContDiff ℝ 3 (centralConicModel f₁ f₂ c₀ u₁ u₂) ∧
      (∀ t, deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t = f₁' t • u₁ + f₂' t • u₂) ∧
      (∀ t, deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂)) t =
        (-κ₀ * f₁ t) • u₁ + (-κ₀ * f₂ t) • u₂) ∧
      (∀ t, deriv (deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂))) t =
        -κ₀ • deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t) := by
  have hcd : ContDiff ℝ 3 (centralConicModel f₁ f₂ c₀ u₁ u₂) :=
    (contDiff_const.add (hf₁_cd.smul contDiff_const)).add (hf₂_cd.smul contDiff_const)
  have hd1 : ∀ t, deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t = f₁' t • u₁ + f₂' t • u₂ := fun t ↦
    (hasDerivAt_affine_comb2 (hf₁ t) (hf₂ t) c₀ u₁ u₂).deriv
  have hd2 : ∀ t, deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂)) t =
      (-κ₀ * f₁ t) • u₁ + (-κ₀ * f₂ t) • u₂ := fun t ↦ by
    rw [funext hd1]; exact (((hf₁' t).smul_const u₁).add ((hf₂' t).smul_const u₂)).deriv
  have hd3 : ∀ t, deriv (deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂))) t =
      -κ₀ • deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t := fun t ↦ by
    rw [funext hd2, hd1 t]
    have h : HasDerivAt (fun s ↦ (-κ₀ * f₁ s) • u₁ + (-κ₀ * f₂ s) • u₂)
        ((-κ₀ * f₁' t) • u₁ + (-κ₀ * f₂' t) • u₂) t :=
      (((hf₁ t).const_mul (-κ₀)).smul_const u₁).add (((hf₂ t).const_mul (-κ₀)).smul_const u₂)
    rw [h.deriv, smul_add, smul_smul, smul_smul]
  exact ⟨hcd, hd1, hd2, hd3⟩

private lemma hasDerivAt_wronskian_integral {γ : ℝ → V} {g g' : ℝ → ℝ} {c₀ : V} {κ₀ δ r : ℝ}
    (hd0 : HasDerivAt γ (deriv γ r) r) (hd1 : HasDerivAt (deriv γ) (deriv (deriv γ) r) r)
    (hdd : deriv (deriv γ) r = -κ₀ • (γ r - c₀)) (hg : HasDerivAt g (g' r) r)
    (hg' : HasDerivAt g' (-κ₀ * g r) r) :
    HasDerivAt (fun s ↦ δ⁻¹ • (g' s • (γ s - c₀) - g s • deriv γ s)) 0 r := by
  have h_in : HasDerivAt (fun s ↦ g' s • (γ s - c₀) - g s • deriv γ s)
      ((g' r • deriv γ r + (-κ₀ * g r) • (γ r - c₀)) -
        (g r • deriv (deriv γ) r + g' r • deriv γ r)) r :=
    (hg'.smul (hd0.sub_const c₀)).sub (hg.smul hd1)
  refine (h_in.const_smul δ⁻¹).congr_deriv ?_
  rw [hdd, smul_smul, mul_comm (g r) (-κ₀), sub_add_eq_sub_sub,
    show g' r • deriv γ r + (-κ₀ * g r) • (γ r - c₀) - (-κ₀ * g r) • (γ r - c₀) -
      g' r • deriv γ r = 0 by abel, smul_zero]

private lemma central_conic_iff_aux (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {γ : ℝ → V}
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) {f₁ f₂ f₁' f₂' : ℝ → ℝ} {κ₀ δ : ℝ} (hκ₀ : κ₀ ≠ 0)
    (hδ : δ ≠ 0) (hf₁_cd : ContDiff ℝ 3 f₁) (hf₂_cd : ContDiff ℝ 3 f₂)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₁' t) t) (hf₂ : ∀ t, HasDerivAt f₂ (f₂' t) t)
    (hf₁' : ∀ t, HasDerivAt f₁' (-κ₀ * f₁ t) t) (hf₂' : ∀ t, HasDerivAt f₂' (-κ₀ * f₂ t) t)
    (hwron : ∀ t, f₁ t * f₂' t - f₁' t * f₂ t = δ) :
    (IsEquiaffineArcLengthOn ω γ I ∧ ∀ t ∈ I, equiaffineCurvature ω γ t = κ₀) ↔
      ∃ c₀ u₁ u₂ : V, (κ₀ * δ) * ω ![u₁, u₂] = 1 ∧
        ∀ t ∈ I, γ t = c₀ + f₁ t • u₁ + f₂ t • u₂ := by
  have hm := fun c₀ u₁ u₂ : V ↦ centralConicModel_jets hf₁_cd hf₂_cd hf₁ hf₂ hf₁' hf₂' c₀ u₁ u₂
  refine ⟨fun ⟨hW, hκ⟩ ↦ ?_, fun ⟨c₀, u₁, u₂, hω1, hEq⟩ ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hI_ne; let C : ℝ → V := fun s ↦ γ s + κ₀⁻¹ • deriv (deriv γ) s
    have hC : ∀ s ∈ I, C s = C t₀ := fun s hs ↦ by
      refine eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ ?_) hs ht₀
      obtain ⟨hd0, -, hd2⟩ := curve_jets_of_frenet hV hI_open hγ hW hκ hr
      have hd : HasDerivAt C (deriv γ r + κ₀⁻¹ • (-κ₀ • deriv γ r)) r :=
        hd0.add (hd2.const_smul κ₀⁻¹)
      exact hd.congr_deriv
        (by rw [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hκ₀, one_smul, add_neg_cancel])
    let c₀ : V := C t₀
    have hdd : ∀ s ∈ I, deriv (deriv γ) s = -κ₀ • (γ s - c₀) := fun s hs ↦ by
      have hsub : κ₀⁻¹ • deriv (deriv γ) s = -(γ s - c₀) := by
        rw [show κ₀⁻¹ • deriv (deriv γ) s = C s - γ s by dsimp only [C]; abel, hC s hs]; abel
      rw [show deriv (deriv γ) s = κ₀ • κ₀⁻¹ • deriv (deriv γ) s by
        rw [smul_smul, mul_inv_cancel₀ hκ₀, one_smul], hsub, smul_neg, neg_smul]
    let U₁ : ℝ → V := fun s ↦ δ⁻¹ • (f₂' s • (γ s - c₀) - f₂ s • deriv γ s)
    let U₂ : ℝ → V := fun s ↦ δ⁻¹ • ((-f₁' s) • (γ s - c₀) - (-f₁ s) • deriv γ s)
    have hU₁ : ∀ t ∈ I, U₁ t = U₁ t₀ := fun t ht ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦
        hasDerivAt_wronskian_integral (curve_jets_of_frenet hV hI_open hγ hW hκ hr).1
          (curve_jets_of_frenet hV hI_open hγ hW hκ hr).2.1 (hdd r hr) (hf₂ r) (hf₂' r)) ht ht₀
    have hU₂ : ∀ t ∈ I, U₂ t = U₂ t₀ := fun t ht ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦
        hasDerivAt_wronskian_integral (g := fun s ↦ -f₁ s) (g' := fun s ↦ -f₁' s)
          (curve_jets_of_frenet hV hI_open hγ hW hκ hr).1
          (curve_jets_of_frenet hV hI_open hγ hW hκ hr).2.1 (hdd r hr) ((hf₁ r).neg)
          (((hf₁' r).neg).congr_deriv (by ring))) ht ht₀
    have hγ_eq : ∀ t ∈ I, γ t = c₀ + f₁ t • U₁ t₀ + f₂ t • U₂ t₀ := fun t ht ↦ by
      rw [← hU₁ t ht, ← hU₂ t ht]; dsimp only [U₁, U₂]
      have hcomb : ∀ v w : V, f₁ t • (f₂' t • v - f₂ t • w) +
          f₂ t • ((-f₁' t) • v - (-f₁ t) • w) = δ • v := fun v w ↦ by
        rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, ← hwron t, sub_smul,
          mul_neg, mul_neg, neg_smul, neg_smul, sub_neg_eq_add, mul_comm (f₂ t) (f₁ t),
          mul_comm (f₂ t) (f₁' t)]; abel
      rw [smul_comm (f₁ t) δ⁻¹, smul_comm (f₂ t) δ⁻¹, add_assoc, ← smul_add,
        hcomb (γ t - c₀) (deriv γ t), smul_smul, inv_mul_cancel₀ hδ, one_smul]; abel
    obtain ⟨hcd_m, hd1_m, hd2_m, -⟩ := hm c₀ (U₁ t₀) (U₂ t₀)
    obtain ⟨-, h1, h2, -⟩ := eqOn_open_jets hI_open hcd_m hγ_eq ht₀
    refine ⟨c₀, U₁ t₀, U₂ t₀, ?_, hγ_eq⟩; have hWt₀ := hW.affineWronskian_eq_one ht₀
    rw [affineWronskian_apply, h1, h2, hd1_m t₀, hd2_m t₀, alternatingTwoForm_linear_comb] at hWt₀
    rwa [show f₁' t₀ * (-κ₀ * f₂ t₀) - f₂' t₀ * (-κ₀ * f₁ t₀) = κ₀ * δ by
      rw [← hwron t₀]; ring] at hWt₀
  · obtain ⟨hcd_m, hd1_m, hd2_m, hd3_m⟩ := hm c₀ u₁ u₂
    have hEq' : Set.EqOn γ (centralConicModel f₁ f₂ c₀ u₁ u₂) I := hEq
    have hW_m : ∀ t, ω ![deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t,
        deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂)) t] = 1 := fun t ↦ by
      rw [hd1_m t, hd2_m t, alternatingTwoForm_linear_comb,
        show f₁' t * (-κ₀ * f₂ t) - f₂' t * (-κ₀ * f₁ t) =
          κ₀ * (f₁ t * f₂' t - f₁' t * f₂ t) by ring, hwron t, hω1]
    refine ⟨isEquiaffineArcLengthOn_iff.mpr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hcd_t, h1, h2, -⟩ := eqOn_open_jets hI_open hcd_m hEq' ht
      exact ⟨hcd_t, by rw [affineWronskian_apply, h1, h2, hW_m t]⟩
    · obtain ⟨-, -, h2, h3⟩ := eqOn_open_jets hI_open hcd_m hEq' ht
      rw [equiaffineCurvature_apply, h2, h3, hd3_m t]
      simpa [hW_m t] using alternatingTwoForm_linear_comb ω 0 1 (-κ₀) 0
        (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂) t)
        (deriv (deriv (centralConicModel f₁ f₂ c₀ u₁ u₂)) t)

/-- **Blaschke ellipse classification ($\kappa_{\mathrm{aff}} = \Omega^2 > 0$)** on a nonempty open
convex subset $I \subseteq \mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_and_curvature_eq_sq_iff (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → V} (hγ : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) {Ω : ℝ} (hΩ : 0 < Ω) :
    (IsEquiaffineArcLengthOn ω γ I ∧ ∀ t ∈ I, equiaffineCurvature ω γ t = Ω ^ 2) ↔
      ∃ c₀ u₁ u₂ : V, Ω ^ 3 * ω ![u₁, u₂] = 1 ∧
        ∀ t ∈ I, γ t = c₀ + Real.cos (Ω * t) • u₁ + Real.sin (Ω * t) • u₂ := by
  have hcos : ∀ t, HasDerivAt (fun s ↦ Real.cos (Ω * s)) (-Ω * Real.sin (Ω * t)) t := fun t ↦
    ((Real.hasDerivAt_cos (Ω * t)).comp t ((hasDerivAt_id' t).const_mul Ω)).congr_deriv (by ring)
  have hsin : ∀ t, HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Ω * Real.cos (Ω * t)) t := fun t ↦
    ((Real.hasDerivAt_sin (Ω * t)).comp t ((hasDerivAt_id' t).const_mul Ω)).congr_deriv (by ring)
  have hlin : ContDiff ℝ 3 (fun t : ℝ ↦ Ω * t) := contDiff_const.mul contDiff_id
  have hiff := central_conic_iff_aux hV ω hI_ne hI_open hI_conv hγ
    (f₁ := fun t ↦ Real.cos (Ω * t)) (f₂ := fun t ↦ Real.sin (Ω * t)) (κ₀ := Ω ^ 2) (δ := Ω)
    (pow_ne_zero 2 hΩ.ne') hΩ.ne' (Real.contDiff_cos.comp hlin) (Real.contDiff_sin.comp hlin)
    hcos hsin (fun t ↦ ((hsin t).const_mul (-Ω)).congr_deriv (by ring))
    (fun t ↦ ((hcos t).const_mul Ω).congr_deriv (by ring)) (fun t ↦ by
      rw [show Real.cos (Ω * t) * (Ω * Real.cos (Ω * t)) -
        (-Ω * Real.sin (Ω * t)) * Real.sin (Ω * t) =
          Ω * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) by ring,
        Real.cos_sq_add_sin_sq, mul_one])
  rwa [show Ω ^ 2 * Ω = Ω ^ 3 by ring] at hiff

/-- **Blaschke hyperbola classification ($\kappa_{\mathrm{aff}} = -\Omega^2 < 0$)** on a nonempty
open convex subset $I \subseteq \mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_and_curvature_eq_neg_sq_iff (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → V} (hγ : ∀ t ∈ I, ContDiffAt ℝ 3 γ t) {Ω : ℝ} (hΩ : 0 < Ω) :
    (IsEquiaffineArcLengthOn ω γ I ∧ ∀ t ∈ I, equiaffineCurvature ω γ t = -(Ω ^ 2)) ↔
      ∃ c₀ u₁ u₂ : V, Ω ^ 3 * ω ![u₁, u₂] = 1 ∧
        ∀ t ∈ I, γ t = c₀ + Real.sinh (Ω * t) • u₁ + Real.cosh (Ω * t) • u₂ := by
  have hsinh : ∀ t, HasDerivAt (fun s ↦ Real.sinh (Ω * s)) (Ω * Real.cosh (Ω * t)) t := fun t ↦
    ((Real.hasDerivAt_sinh (Ω * t)).comp t ((hasDerivAt_id' t).const_mul Ω)).congr_deriv (by ring)
  have hcosh : ∀ t, HasDerivAt (fun s ↦ Real.cosh (Ω * s)) (Ω * Real.sinh (Ω * t)) t := fun t ↦
    ((Real.hasDerivAt_cosh (Ω * t)).comp t ((hasDerivAt_id' t).const_mul Ω)).congr_deriv (by ring)
  have hlin : ContDiff ℝ 3 (fun t : ℝ ↦ Ω * t) := contDiff_const.mul contDiff_id
  have hiff := central_conic_iff_aux hV ω hI_ne hI_open hI_conv hγ
    (f₁ := fun t ↦ Real.sinh (Ω * t)) (f₂ := fun t ↦ Real.cosh (Ω * t)) (κ₀ := -(Ω ^ 2)) (δ := -Ω)
    (neg_ne_zero.mpr (pow_ne_zero 2 hΩ.ne')) (neg_ne_zero.mpr hΩ.ne')
    (Real.contDiff_sinh.comp hlin) (Real.contDiff_cosh.comp hlin) hsinh hcosh
    (fun t ↦ ((hcosh t).const_mul Ω).congr_deriv (by ring))
    (fun t ↦ ((hsinh t).const_mul Ω).congr_deriv (by ring)) (fun t ↦ by
      rw [show Real.sinh (Ω * t) * (Ω * Real.sinh (Ω * t)) -
        (Ω * Real.cosh (Ω * t)) * Real.cosh (Ω * t) =
          -Ω * (Real.cosh (Ω * t) ^ 2 - Real.sinh (Ω * t) ^ 2) by ring,
        Real.cosh_sq_sub_sinh_sq, mul_one])
  rwa [show -(Ω ^ 2) * -Ω = Ω ^ 3 by ring] at hiff

end BlaschkeConicClassification

section PlanarModelsAndWitnesses

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

private lemma vec2_eq_smul_std (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
      x • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + y • !₂[0, 1] := by
  ext i; fin_cases i <;> simp

private lemma contDiff_vec2 {n : WithTop ℕ∞} {f g : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) := by
  rw [show (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) =
    fun t ↦ f t • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + g t • !₂[0, 1] from
      funext fun t ↦ vec2_eq_smul_std (f t) (g t)]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- The standard planar parabola $\gamma(t) = (t, \frac{1}{2} t^2)$. -/
noncomputable def planarParabola (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, t ^ 2 / 2]

/-- Definitional equality for `Affine.planarParabola`. -/
lemma planarParabola_def (t : ℝ) : planarParabola t = !₂[t, t ^ 2 / 2] := by rfl

/-- First coordinate of `Affine.planarParabola`. -/
@[simp, grind =] lemma planarParabola_apply_zero (t : ℝ) : planarParabola t 0 = t := by rfl

/-- Second coordinate of `Affine.planarParabola`. -/
@[simp, grind =] lemma planarParabola_apply_one (t : ℝ) : planarParabola t 1 = t ^ 2 / 2 := by rfl

private lemma planarParabola_spec :
    IsEquiaffineArcLengthOn planarDetForm planarParabola univ ∧
      ∀ t ∈ (univ : Set ℝ), equiaffineCurvature planarDetForm planarParabola t = 0 := by
  have hcd : ContDiff ℝ 3 planarParabola :=
    contDiff_vec2 contDiff_id ((contDiff_id.pow 2).div_const 2)
  refine (isEquiaffineArcLengthOn_and_curvature_eq_zero_iff finrank_plane planarDetForm
    univ_nonempty isOpen_univ convex_univ fun t _ ↦ hcd.contDiffAt).mpr
    ⟨0, !₂[1, 0], !₂[0, 1], by simp, fun t _ ↦ ?_⟩
  rw [planarParabola_def, zero_add]; exact vec2_eq_smul_std t (t ^ 2 / 2)

/-- `Affine.planarParabola` is parametrized by equiaffine arc length on $\mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_planarParabola :
    IsEquiaffineArcLengthOn planarDetForm planarParabola univ := planarParabola_spec.1

/-- `Affine.planarParabola` has constant affine Wronskian `1` with respect to `planarDetForm`. -/
@[simp] theorem affineWronskian_planarParabola (t : ℝ) :
    affineWronskian planarDetForm planarParabola t = 1 :=
  isEquiaffineArcLengthOn_planarParabola.affineWronskian_eq_one (mem_univ t)

/-- `Affine.planarParabola` has constant equiaffine speed `1` with respect to `planarDetForm`. -/
@[simp] theorem equiaffineSpeed_planarParabola (t : ℝ) :
    equiaffineSpeed planarDetForm planarParabola t = 1 :=
  isEquiaffineArcLengthOn_planarParabola.equiaffineSpeed_eq_one (mem_univ t)

/-- `Affine.planarParabola` has vanishing equiaffine curvature everywhere. -/
@[simp] theorem equiaffineCurvature_planarParabola (t : ℝ) :
    equiaffineCurvature planarDetForm planarParabola t = 0 := planarParabola_spec.2 t (mem_univ t)

/-- The standard unit circle $\gamma(t) = (\cos t, \sin t)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnitCircle (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]

/-- Definitional equality for `Affine.planarUnitCircle`. -/
lemma planarUnitCircle_def (t : ℝ) : planarUnitCircle t = !₂[Real.cos t, Real.sin t] := by rfl

/-- First coordinate of `Affine.planarUnitCircle`. -/
@[simp, grind =] lemma planarUnitCircle_apply_zero (t : ℝ) :
    planarUnitCircle t 0 = Real.cos t := by rfl

/-- Second coordinate of `Affine.planarUnitCircle`. -/
@[simp, grind =] lemma planarUnitCircle_apply_one (t : ℝ) :
    planarUnitCircle t 1 = Real.sin t := by rfl

private lemma planarUnitCircle_spec :
    IsEquiaffineArcLengthOn planarDetForm planarUnitCircle univ ∧
      ∀ t ∈ (univ : Set ℝ), equiaffineCurvature planarDetForm planarUnitCircle t = 1 ^ 2 := by
  have hcd : ContDiff ℝ 3 planarUnitCircle := contDiff_vec2 Real.contDiff_cos Real.contDiff_sin
  refine (isEquiaffineArcLengthOn_and_curvature_eq_sq_iff finrank_plane planarDetForm
    univ_nonempty isOpen_univ convex_univ (fun t _ ↦ hcd.contDiffAt) zero_lt_one).mpr
    ⟨0, !₂[1, 0], !₂[0, 1], by simp, fun t _ ↦ ?_⟩
  rw [planarUnitCircle_def, zero_add, one_mul]; exact vec2_eq_smul_std (Real.cos t) (Real.sin t)

/-- `Affine.planarUnitCircle` is parametrized by equiaffine arc length on $\mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_planarUnitCircle :
    IsEquiaffineArcLengthOn planarDetForm planarUnitCircle univ := planarUnitCircle_spec.1

/-- `Affine.planarUnitCircle` has constant affine Wronskian `1` with respect to `planarDetForm`. -/
@[simp] theorem affineWronskian_planarUnitCircle (t : ℝ) :
    affineWronskian planarDetForm planarUnitCircle t = 1 :=
  isEquiaffineArcLengthOn_planarUnitCircle.affineWronskian_eq_one (mem_univ t)

/-- `Affine.planarUnitCircle` has constant equiaffine speed `1` with respect to `planarDetForm`. -/
@[simp] theorem equiaffineSpeed_planarUnitCircle (t : ℝ) :
    equiaffineSpeed planarDetForm planarUnitCircle t = 1 :=
  isEquiaffineArcLengthOn_planarUnitCircle.equiaffineSpeed_eq_one (mem_univ t)

/-- `Affine.planarUnitCircle` has constant equiaffine curvature $1$ everywhere. -/
@[simp] theorem equiaffineCurvature_planarUnitCircle (t : ℝ) :
    equiaffineCurvature planarDetForm planarUnitCircle t = 1 := by
  simpa using planarUnitCircle_spec.2 t (mem_univ t)

/-- The standard unit hyperbola branch $\gamma(t) = (\sinh t, \cosh t)$. -/
noncomputable def planarUnitHyperbola (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sinh t, Real.cosh t]

/-- Definitional equality for `Affine.planarUnitHyperbola`. -/
lemma planarUnitHyperbola_def (t : ℝ) :
    planarUnitHyperbola t = !₂[Real.sinh t, Real.cosh t] := by rfl

/-- First coordinate of `Affine.planarUnitHyperbola`. -/
@[simp, grind =] lemma planarUnitHyperbola_apply_zero (t : ℝ) :
    planarUnitHyperbola t 0 = Real.sinh t := by rfl

/-- Second coordinate of `Affine.planarUnitHyperbola`. -/
@[simp, grind =] lemma planarUnitHyperbola_apply_one (t : ℝ) :
    planarUnitHyperbola t 1 = Real.cosh t := by rfl

private lemma planarUnitHyperbola_spec :
    IsEquiaffineArcLengthOn planarDetForm planarUnitHyperbola univ ∧
      ∀ t ∈ (univ : Set ℝ), equiaffineCurvature planarDetForm planarUnitHyperbola t = -(1 ^ 2) := by
  have hcd : ContDiff ℝ 3 planarUnitHyperbola := contDiff_vec2 Real.contDiff_sinh Real.contDiff_cosh
  refine (isEquiaffineArcLengthOn_and_curvature_eq_neg_sq_iff finrank_plane planarDetForm
    univ_nonempty isOpen_univ convex_univ (fun t _ ↦ hcd.contDiffAt) zero_lt_one).mpr
    ⟨0, !₂[1, 0], !₂[0, 1], by simp, fun t _ ↦ ?_⟩
  rw [planarUnitHyperbola_def, zero_add, one_mul]
  exact vec2_eq_smul_std (Real.sinh t) (Real.cosh t)

/-- `Affine.planarUnitHyperbola` is parametrized by equiaffine arc length on $\mathbb{R}$. -/
theorem isEquiaffineArcLengthOn_planarUnitHyperbola :
    IsEquiaffineArcLengthOn planarDetForm planarUnitHyperbola univ := planarUnitHyperbola_spec.1

/-- `Affine.planarUnitHyperbola` has constant affine Wronskian `1` with respect to
`planarDetForm`. -/
@[simp] theorem affineWronskian_planarUnitHyperbola (t : ℝ) :
    affineWronskian planarDetForm planarUnitHyperbola t = 1 :=
  isEquiaffineArcLengthOn_planarUnitHyperbola.affineWronskian_eq_one (mem_univ t)

/-- `Affine.planarUnitHyperbola` has constant equiaffine speed `1` with respect to
`planarDetForm`. -/
@[simp] theorem equiaffineSpeed_planarUnitHyperbola (t : ℝ) :
    equiaffineSpeed planarDetForm planarUnitHyperbola t = 1 :=
  isEquiaffineArcLengthOn_planarUnitHyperbola.equiaffineSpeed_eq_one (mem_univ t)

/-- `Affine.planarUnitHyperbola` has constant equiaffine curvature $-1$ everywhere. -/
@[simp] theorem equiaffineCurvature_planarUnitHyperbola (t : ℝ) :
    equiaffineCurvature planarDetForm planarUnitHyperbola t = -1 := by
  simpa using planarUnitHyperbola_spec.2 t (mem_univ t)

/-- Every parametrized affine straight line $t \mapsto p_0 + t v_0$ has vanishing Wronskian. -/
theorem affineWronskian_affine_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (p₀ v₀ : V) (t : ℝ) :
    affineWronskian ω (fun s ↦ p₀ + s • v₀) t = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ p₀ + s • v₀) = fun _ ↦ v₀ := funext fun s ↦ by
    simpa [one_smul] using
      (hasDerivAt_affine_comb2 (hasDerivAt_id' s) (hasDerivAt_const s (0 : ℝ)) p₀ v₀ 0).deriv
  rw [affineWronskian_apply, hd1, deriv_const]
  simpa using alternatingTwoForm_linear_comb ω 1 0 0 0 v₀ 0

/-- Every parametrized affine straight line $t \mapsto p_0 + t v_0$ has zero equiaffine speed. -/
lemma equiaffineSpeed_affine_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (p₀ v₀ : V) (t : ℝ) :
    equiaffineSpeed ω (fun s ↦ p₀ + s • v₀) t = 0 := by
  rw [equiaffineSpeed_apply, affineWronskian_affine_line, abs_zero, Real.zero_rpow (by positivity)]

/-- No parametrized affine straight line $t \mapsto p_0 + t v_0$ is non-inflectional. -/
theorem not_isNonInflectionalAt_affine_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (p₀ v₀ : V) (t : ℝ) :
    ¬ IsNonInflectionalAt ω (fun s ↦ p₀ + s • v₀) t := by
  rw [isNonInflectionalAt_iff, affineWronskian_affine_line]; exact fun ⟨_, hne⟩ ↦ hne rfl

/-- The exponential hyperbola $\gamma_{\mathrm{exp}}(t) = (e^t, e^{-t})$. -/
noncomputable def planarExpHyperbola (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp t, Real.exp (-t)]

/-- Definitional equality for `Affine.planarExpHyperbola`. -/
lemma planarExpHyperbola_def (t : ℝ) :
    planarExpHyperbola t = !₂[Real.exp t, Real.exp (-t)] := by rfl

/-- First coordinate of `Affine.planarExpHyperbola`. -/
@[simp, grind =] lemma planarExpHyperbola_apply_zero (t : ℝ) :
    planarExpHyperbola t 0 = Real.exp t := by rfl

/-- Second coordinate of `Affine.planarExpHyperbola`. -/
@[simp, grind =] lemma planarExpHyperbola_apply_one (t : ℝ) :
    planarExpHyperbola t 1 = Real.exp (-t) := by rfl

private lemma deriv_planarExpHyperbola :
    deriv planarExpHyperbola = fun t ↦ !₂[Real.exp t, -Real.exp (-t)] :=
  funext fun t ↦ by
    have hfun : planarExpHyperbola = fun s ↦
        (0 : EuclideanSpace ℝ (Fin 2)) + Real.exp s • !₂[(1 : ℝ), 0] + Real.exp (-s) • !₂[0, 1] :=
      funext fun s ↦ by rw [planarExpHyperbola_def, zero_add, ← vec2_eq_smul_std]
    rw [hfun, vec2_eq_smul_std (Real.exp t) (-Real.exp (-t))]
    exact (hasDerivAt_affine_comb2 (Real.hasDerivAt_exp t)
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] !₂[0, 1]).deriv

private lemma deriv2_planarExpHyperbola : deriv (deriv planarExpHyperbola) = planarExpHyperbola :=
  funext fun t ↦ by
    have hfun : deriv planarExpHyperbola = fun s ↦
        (0 : EuclideanSpace ℝ (Fin 2)) + Real.exp s • !₂[(1 : ℝ), 0] +
          (-Real.exp (-s)) • !₂[0, 1] :=
      funext fun s ↦ by rw [deriv_planarExpHyperbola, zero_add, ← vec2_eq_smul_std]
    rw [hfun, planarExpHyperbola_def, vec2_eq_smul_std (Real.exp t) (Real.exp (-t))]
    exact (hasDerivAt_affine_comb2 (Real.hasDerivAt_exp t)
      ((((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring))
      (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] !₂[0, 1]).deriv

/-- `Affine.planarExpHyperbola` has constant affine Wronskian `2` with respect to
`planarDetForm`. -/
@[simp] theorem affineWronskian_planarExpHyperbola (t : ℝ) :
    affineWronskian planarDetForm planarExpHyperbola t = 2 := by
  rw [affineWronskian_apply, deriv2_planarExpHyperbola, deriv_planarExpHyperbola,
    planarExpHyperbola_def, planarDetForm_apply]
  have hexp : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp' : -Real.exp (-t) * Real.exp t = -1 := by linarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp, hexp']
  norm_num

/-- `Affine.planarExpHyperbola` has constant equiaffine speed $2^{1/3}$ with respect to
`planarDetForm`. -/
@[simp] theorem equiaffineSpeed_planarExpHyperbola (t : ℝ) :
    equiaffineSpeed planarDetForm planarExpHyperbola t = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [equiaffineSpeed_apply, affineWronskian_planarExpHyperbola, abs_of_pos (by positivity)]

/-- `Affine.planarExpHyperbola` has non-unit equiaffine speed $2^{1/3} \neq 1$ everywhere. -/
theorem equiaffineSpeed_planarExpHyperbola_ne_one (t : ℝ) :
    equiaffineSpeed planarDetForm planarExpHyperbola t ≠ 1 := by
  rw [equiaffineSpeed_planarExpHyperbola]
  exact (Real.one_lt_rpow (by norm_num) (by positivity)).ne'

/-- `Affine.planarExpHyperbola` is non-inflectional at every parameter $t \in \mathbb{R}$. -/
theorem isNonInflectionalAt_planarExpHyperbola (t : ℝ) :
    IsNonInflectionalAt planarDetForm planarExpHyperbola t :=
  isNonInflectionalAt_iff.mpr
    ⟨(contDiff_vec2 Real.contDiff_exp (Real.contDiff_exp.comp contDiff_neg) (n := 2)).contDiffAt,
      by simp⟩

/-- `Affine.planarExpHyperbola` is not parametrized by equiaffine arc length on any nonempty set. -/
theorem not_isEquiaffineArcLengthOn_planarExpHyperbola {s : Set ℝ} (hs : s.Nonempty) :
    ¬ IsEquiaffineArcLengthOn planarDetForm planarExpHyperbola s := by
  obtain ⟨t, ht⟩ := hs
  exact fun h ↦ equiaffineSpeed_planarExpHyperbola_ne_one t (h.equiaffineSpeed_eq_one ht)

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `Affine.IsNonInflectionalAt`. -/
theorem exists_isNonInflectionalAt :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ∀ t : ℝ, IsNonInflectionalAt planarDetForm γ t :=
  ⟨planarParabola, fun t ↦ isEquiaffineArcLengthOn_planarParabola.isNonInflectionalAt (mem_univ t)⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: a regular curve nowhere non-inflectional. -/
theorem exists_not_isNonInflectionalAt :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 3 γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      ∀ t : ℝ, ¬ IsNonInflectionalAt planarDetForm γ t := by
  refine ⟨fun t ↦ 0 + t • !₂[(1 : ℝ), 0], contDiff_const.add (contDiff_id.smul contDiff_const),
    fun t ↦ ?_, fun t ↦ not_isNonInflectionalAt_affine_line planarDetForm 0 !₂[1, 0] t⟩
  have hd : deriv (fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + s • !₂[(1 : ℝ), 0]) t =
      !₂[(1 : ℝ), 0] := by
    simpa [one_smul] using (hasDerivAt_affine_comb2 (hasDerivAt_id' t)
      (hasDerivAt_const t (0 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] 0).deriv
  rw [hd]; exact fun h0 ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `Affine.IsEquiaffineArcLengthOn`. -/
theorem exists_isEquiaffineArcLengthOn :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), IsEquiaffineArcLengthOn planarDetForm γ univ :=
  ⟨planarParabola, isEquiaffineArcLengthOn_planarParabola⟩

/-- Separating witness: everywhere non-inflectional yet failing `Affine.IsEquiaffineArcLengthOn`. -/
theorem exists_isNonInflectionalAt_not_isEquiaffineArcLengthOn :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, IsNonInflectionalAt planarDetForm γ t) ∧
        ¬ IsEquiaffineArcLengthOn planarDetForm γ univ :=
  ⟨planarExpHyperbola, isNonInflectionalAt_planarExpHyperbola,
    not_isEquiaffineArcLengthOn_planarExpHyperbola univ_nonempty⟩

end PlanarModelsAndWitnesses

end Affine

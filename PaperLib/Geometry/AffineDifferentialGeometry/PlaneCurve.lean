module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Equiaffine Plane Curves: Affine Wronskian, Arc Length, and Covariance

Blaschke's equiaffine invariants for curves $\gamma : \mathbb{R} \to V$ in a real normed space $V$
equipped with an alternating two-form $\omega$:
1. **Invariants**: `Affine.affineWronskian`, `Affine.IsNonInflectionalAt`, `Affine.equiaffineSpeed`,
   `Affine.equiaffineArcLength` (`Affine.integrableOn_equiaffineSpeed_Icc`),
   `Affine.IsEquiaffineArcLengthOn`, and `Affine.planarDetForm`.
2. **Covariance**: $(\varphi')^3$ Wronskian cube law, monotone $C^2$ arc-length invariance, and
   general/unimodular affine covariance in dimension $2$.

## Main declarations

- `Affine.alternatingTwoForm_linear_comb`, `Affine.alternatingTwoForm_comp_linearMap`,
  `Affine.alternatingTwoFormToCLM`, `Affine.alternatingTwoFormToCLM_apply`,
  `Affine.deriv_affineMap_comp`, `Affine.deriv_deriv_affineMap_comp`.
- `Affine.affineWronskian`, `Affine.IsNonInflectionalAt`, `Affine.equiaffineSpeed`,
  `Affine.equiaffineArcLength`, `Affine.IsEquiaffineArcLengthOn`, `Affine.planarDetForm`.
- `Affine.affineWronskian_comp`, `Affine.equiaffineSpeed_comp`, `Affine.equiaffineArcLength_comp`,
  `Affine.affineWronskian_affineMap_comp`, `Affine.equiaffineSpeed_affineMap_comp`,
  `Affine.isEquiaffineArcLengthOn_affineEquiv_comp_iff`.

## References

* Muhittin Evren Aydın, Nursemin Çavdar, Mahmut Ergüt, *Constant curvature curves in dual affine
  and dual Lorentz-Minkowski planes*, arXiv:2512.01593 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory
open scoped Matrix Topology

namespace Affine

section AlternatingTwoFormHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Expansion of an alternating two-form $\omega$ on linear combinations of two vectors:
$\omega(a_1 u_1 + a_2 u_2, b_1 u_1 + b_2 u_2) = (a_1 b_2 - a_2 b_1)\,\omega(u_1, u_2)$. -/
theorem alternatingTwoForm_linear_comb (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (a₁ a₂ b₁ b₂ : ℝ) (u₁ u₂ : V) :
    ω ![a₁ • u₁ + a₂ • u₂, b₁ • u₁ + b₂ • u₂] = (a₁ * b₂ - a₂ * b₁) * ω ![u₁, u₂] := by
  let B := ω.toMultilinearMap.toBilinMap
  have hB : ∀ x y : V, ω ![x, y] = B x y := fun x y ↦ (ω.toMultilinearMap.toBilinMap_apply x y).symm
  have hself : ∀ v : V, B v v = 0 := ω.isAlt_toBilinMap
  have hswap : B u₂ u₁ = -B u₁ u₂ := by
    have h0 := hself (u₁ + u₂); simp only [map_add, LinearMap.add_apply, hself] at h0; linarith
  rw [hB, hB]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself,
    hswap]; ring

/-- In dimension $2$, pulling back an alternating two-form by a linear endomorphism $L$ scales it
by $\det L$: $\omega(L x, L y) = (\det L)\,\omega(x, y)$. -/
theorem alternatingTwoForm_comp_linearMap (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (L : V →ₗ[ℝ] V) (x y : V) : ω ![L x, L y] = LinearMap.det L * ω ![x, y] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let b : Module.Basis (Fin 2) ℝ V := Module.finBasisOfFinrankEq ℝ V hV
  have hvec : (fun i ↦ L (![x, y] i)) = ![L x, L y] := funext fun i ↦ by fin_cases i <;> rfl
  have hcomp := DFunLike.congr_fun (AlternatingMap.compLinearMap_eq_det_smul b ω L) ![x, y]
  rwa [AlternatingMap.compLinearMap_apply, hvec, smul_apply, smul_eq_mul] at hcomp

end AlternatingTwoFormHelpers

section AffineMapCalculusHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous bilinear map $V \to_L (V \to_L \mathbb{R})$ associated with an alternating
two-form on a finite-dimensional real normed space $V$. -/
noncomputable def alternatingTwoFormToCLM [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ω.toMultilinearMap.toBilinMap)

/-- Evaluation of `Affine.alternatingTwoFormToCLM ω` on a pair of vectors `(x, y)`. -/
@[simp, grind =] lemma alternatingTwoFormToCLM_apply [FiniteDimensional ℝ V]
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (x y : V) :
    alternatingTwoFormToCLM ω x y = ω ![x, y] := by
  simp only [alternatingTwoFormToCLM, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_toLinearMap,
    LinearMap.comp_apply, MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap]

private lemma contDiffAt_affineMap_comp [FiniteDimensional ℝ V] (A : V →ᵃ[ℝ] V)
    {n : WithTop ℕ∞} {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ n γ t) : ContDiffAt ℝ n (A ∘ γ) t := by
  have hA_smooth : ContDiff ℝ n (A : V → V) := by
    rw [A.decomp]
    exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const
  exact hA_smooth.contDiffAt.comp t hγ

/-- First derivative of a differentiable curve composed with an affine map on a finite-dimensional
real normed space: $(A \circ \gamma)'(t) = A_{\mathrm{lin}}(\gamma'(t))$. -/
theorem deriv_affineMap_comp [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : V →ᵃ[ℝ] W) {γ : ℝ → V} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (A ∘ γ) t = A.linear (deriv γ t) := by
  rw [show A ∘ γ = fun s ↦ A.linear.toContinuousLinearMap (γ s) + A 0 from
    funext fun s ↦ congr_fun A.decomp (γ s)]
  exact ((A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hγ.hasDerivAt).add_const (A 0)).deriv

/-- Second derivative of a $C^2$ curve composed with an affine map on a finite-dimensional real
normed space: $(A \circ \gamma)''(t) = A_{\mathrm{lin}}(\gamma''(t))$. -/
theorem deriv_deriv_affineMap_comp [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (A : V →ᵃ[ℝ] W) {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (A ∘ γ)) t = A.linear (deriv (deriv γ) t) := by
  have hev : deriv (A ∘ γ) =ᶠ[𝓝 t] fun s ↦ A.linear (deriv γ s) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_affineMap_comp A
      ((hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  exact hev.deriv_eq.trans
    (A.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv

end AffineMapCalculusHelpers

section WronskianAndArcLength

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *affine Wronskian* $W_\omega(\gamma)(t) := \omega(\gamma'(t), \gamma''(t))$ at $t$. -/
noncomputable def affineWronskian (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) : ℝ :=
  ω ![deriv γ t, deriv (deriv γ) t]

/-- Definitional equality for `Affine.affineWronskian`. -/
lemma affineWronskian_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) :
    affineWronskian ω γ = fun t ↦ ω ![deriv γ t, deriv (deriv γ) t] := by rfl

/-- Pointwise evaluation of `Affine.affineWronskian` at parameter `t`. -/
@[grind =] lemma affineWronskian_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) :
    affineWronskian ω γ t = ω ![deriv γ t, deriv (deriv γ) t] := by rfl

/-- A constant curve has vanishing affine Wronskian everywhere. -/
@[simp] lemma affineWronskian_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (t : ℝ) :
    affineWronskian ω (fun _ ↦ c) t = 0 := by
  have hd : deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  rw [affineWronskian_apply, hd, deriv_const]
  exact ω.map_eq_zero_of_eq (i := 0) (j := 1) ![0, 0] rfl Fin.zero_ne_one

/-- A curve $\gamma$ is *non-inflectional* at $t$ if $\gamma$ is $C^2$ at $t$ and
$W_\omega(\gamma)(t) \neq 0$. -/
def IsNonInflectionalAt (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) : Prop :=
  ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t ≠ 0

/-- Definitional equality for `Affine.IsNonInflectionalAt`. -/
lemma isNonInflectionalAt_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) :
    IsNonInflectionalAt ω γ t = (ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t ≠ 0) := by rfl

/-- Characterization of `Affine.IsNonInflectionalAt` as $C^2$ regularity with nonzero Wronskian. -/
@[simp, grind =] lemma isNonInflectionalAt_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ} :
    IsNonInflectionalAt ω γ t ↔ ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t ≠ 0 := by rfl

/-- A non-inflectional curve at `t` is $C^2$ at `t`. -/
lemma IsNonInflectionalAt.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ}
    (h : IsNonInflectionalAt ω γ t) : ContDiffAt ℝ 2 γ t := h.1

/-- A non-inflectional curve at `t` has nonzero affine Wronskian at `t`. -/
lemma IsNonInflectionalAt.affineWronskian_ne_zero {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ}
    (h : IsNonInflectionalAt ω γ t) : affineWronskian ω γ t ≠ 0 := h.2

/-- The *equiaffine speed* $\sigma_\omega(\gamma)(t) := \lvert W_\omega(\gamma)(t) \rvert^{1/3}$. -/
noncomputable def equiaffineSpeed (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) : ℝ :=
  |affineWronskian ω γ t| ^ ((1 : ℝ) / 3)

/-- Definitional equality for `Affine.equiaffineSpeed`. -/
lemma equiaffineSpeed_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) :
    equiaffineSpeed ω γ = fun t ↦ |affineWronskian ω γ t| ^ ((1 : ℝ) / 3) := by rfl

/-- Pointwise evaluation of `Affine.equiaffineSpeed` at parameter `t`. -/
@[grind =] lemma equiaffineSpeed_apply (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) :
    equiaffineSpeed ω γ t = |affineWronskian ω γ t| ^ ((1 : ℝ) / 3) := by rfl

/-- The equiaffine speed is everywhere nonnegative. -/
lemma equiaffineSpeed_nonneg (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (t : ℝ) :
    0 ≤ equiaffineSpeed ω γ t := Real.rpow_nonneg (abs_nonneg _) _

/-- A constant curve has zero equiaffine speed everywhere. -/
@[simp] lemma equiaffineSpeed_const (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (c : V) (t : ℝ) :
    equiaffineSpeed ω (fun _ ↦ c) t = 0 := by
  rw [equiaffineSpeed_apply, affineWronskian_const, abs_zero, Real.zero_rpow (by positivity)]

/-- At any non-inflectional point, the equiaffine speed is strictly positive. -/
theorem IsNonInflectionalAt.equiaffineSpeed_pos {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {t : ℝ}
    (h : IsNonInflectionalAt ω γ t) : 0 < equiaffineSpeed ω γ t :=
  Real.rpow_pos_of_pos (abs_pos.mpr h.2) _

private lemma continuousAt_equiaffineSpeed [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {γ : ℝ → V} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) : ContinuousAt (equiaffineSpeed ω γ) s := by
  have hd1 : ContDiffAt ℝ 1 (deriv γ) s := hγ.derivWithin (m := 1) (by norm_num)
  have hc2 := (hd1.derivWithin (m := 0) (by norm_num)).continuousAt
  have hB : ContinuousAt (fun y ↦ alternatingTwoFormToCLM ω (deriv γ y) (deriv (deriv γ) y)) s :=
    ((alternatingTwoFormToCLM ω).continuous.continuousAt.comp hd1.continuousAt).clm_apply hc2
  have hω : ContinuousAt (affineWronskian ω γ) s := by
    simpa only [alternatingTwoFormToCLM_apply, affineWronskian_def] using hB
  exact (Real.continuous_rpow_const (by positivity)).continuousAt.comp hω.abs

/-- The *equiaffine arc length* $L_\omega(\gamma; a, b) := \int_{[a, b]} \sigma_\omega(\gamma)$. -/
noncomputable def equiaffineArcLength (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, equiaffineSpeed ω γ t

/-- Definitional equality for `Affine.equiaffineArcLength`. -/
lemma equiaffineArcLength_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (a b : ℝ) :
    equiaffineArcLength ω γ a b = ∫ t in Icc a b, equiaffineSpeed ω γ t := by rfl

/-- The equiaffine arc length on any interval `[a, b]` is nonnegative. -/
lemma equiaffineArcLength_nonneg (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (a b : ℝ) :
    0 ≤ equiaffineArcLength ω γ a b := integral_nonneg fun t ↦ equiaffineSpeed_nonneg ω γ t

/-- In finite dimension, `Affine.equiaffineSpeed` is integrable on $[a, b]$ for $C^2$ curves. -/
theorem integrableOn_equiaffineSpeed_Icc [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    {γ : ℝ → V} {a b : ℝ} (hγ : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 γ t) :
    IntegrableOn (equiaffineSpeed ω γ) (Icc a b) :=
  (ContinuousOn.integrableOn_compact isCompact_Icc) fun t ht ↦
    (continuousAt_equiaffineSpeed ω (hγ t ht)).continuousWithinAt

/-- A curve $\gamma$ is *parametrized by equiaffine arc length* on $s \subseteq \mathbb{R}$ if
$\gamma$ is $C^2$ and $W_\omega(\gamma) = 1$ at every point of $s$. -/
def IsEquiaffineArcLengthOn (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t = 1

/-- Definitional equality for `Affine.IsEquiaffineArcLengthOn`. -/
lemma isEquiaffineArcLengthOn_def (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (γ : ℝ → V) (s : Set ℝ) :
    IsEquiaffineArcLengthOn ω γ s =
      (∀ t ∈ s, ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t = 1) := by rfl

/-- Pointwise characterization of `Affine.IsEquiaffineArcLengthOn`. -/
@[simp, grind =] lemma isEquiaffineArcLengthOn_iff {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {s : Set ℝ} : IsEquiaffineArcLengthOn ω γ s ↔
      ∀ t ∈ s, ContDiffAt ℝ 2 γ t ∧ affineWronskian ω γ t = 1 := by rfl

/-- A curve parametrized by equiaffine arc length on `s` is $C^2$ at every `t ∈ s`. -/
lemma IsEquiaffineArcLengthOn.contDiffAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {s : Set ℝ}
    (h : IsEquiaffineArcLengthOn ω γ s) {t : ℝ} (ht : t ∈ s) : ContDiffAt ℝ 2 γ t := (h t ht).1

/-- A curve parametrized by equiaffine arc length on `s` has unit affine Wronskian on `s`. -/
lemma IsEquiaffineArcLengthOn.affineWronskian_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {s : Set ℝ} (h : IsEquiaffineArcLengthOn ω γ s) {t : ℝ} (ht : t ∈ s) :
    affineWronskian ω γ t = 1 := (h t ht).2

/-- Equiaffine arc-length parametrization restricts to any subset `s' ⊆ s`. -/
lemma IsEquiaffineArcLengthOn.mono {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V} {s s' : Set ℝ}
    (h : IsEquiaffineArcLengthOn ω γ s) (hss' : s' ⊆ s) : IsEquiaffineArcLengthOn ω γ s' :=
  fun t ht ↦ h t (hss' ht)

/-- Every point of an equiaffine arc-length parametrization is non-inflectional. -/
lemma IsEquiaffineArcLengthOn.isNonInflectionalAt {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {s : Set ℝ} (h : IsEquiaffineArcLengthOn ω γ s) {t : ℝ} (ht : t ∈ s) :
    IsNonInflectionalAt ω γ t := ⟨(h t ht).1, by rw [(h t ht).2]; exact one_ne_zero⟩

/-- Along an equiaffine arc-length parametrization on `s`, the equiaffine speed equals `1`. -/
lemma IsEquiaffineArcLengthOn.equiaffineSpeed_eq_one {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {s : Set ℝ} (h : IsEquiaffineArcLengthOn ω γ s) {t : ℝ} (ht : t ∈ s) :
    equiaffineSpeed ω γ t = 1 := by rw [equiaffineSpeed_apply, (h t ht).2, abs_one, Real.one_rpow]

/-- Along an equiaffine-arc-length curve on $[a, b]$ ($a \le b$), $L_\omega(\gamma; a, b) = b - a$.
-/
theorem IsEquiaffineArcLengthOn.equiaffineArcLength_eq_sub {ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ} {γ : ℝ → V}
    {a b : ℝ} (h : IsEquiaffineArcLengthOn ω γ (Icc a b)) (hab : a ≤ b) :
    equiaffineArcLength ω γ a b = b - a := by
  rw [equiaffineArcLength_def,
    setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ h.equiaffineSpeed_eq_one ht)]; simp [hab]

/-- The *canonical planar volume form* $\det_{\mathbb{R}^2}(u, v) = u_0 v_1 - u_1 v_0$. -/
noncomputable def planarDetForm : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det

/-- Definitional equality for `Affine.planarDetForm`. -/
lemma planarDetForm_def : planarDetForm = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det := by rfl

/-- Explicit coordinate formula $\det_{\mathbb{R}^2}(u, v) = u_0 v_1 - u_1 v_0$. -/
@[simp, grind =] theorem planarDetForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDetForm ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  rw [planarDetForm_def, Module.Basis.det_apply]
  have hM : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix ![u, v] =
      Matrix.of ![![u 0, v 0], ![u 1, v 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]
  rw [hM, Matrix.det_fin_two_of]; ring

end WronskianAndArcLength

section ReparametrizationAndCovariance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Reparametrization cube law**: $W_\omega(\gamma \circ \varphi)(u) = (\varphi'(u))^3
W_\omega(\gamma)(\varphi(u))$. -/
theorem affineWronskian_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {γ : ℝ → V} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hγ : ContDiffAt ℝ 2 γ (φ u)) :
    affineWronskian ω (γ ∘ φ) u = (deriv φ u) ^ 3 * affineWronskian ω γ (φ u) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hdφ0 := ((hφ.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt
  have hdγ0 := ((hγ.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt
  have hd1_at : deriv (γ ∘ φ) u = deriv φ u • deriv γ (φ u) := (hdγ0.scomp u hdφ0).deriv
  have hd1_ev : deriv (γ ∘ φ) =ᶠ[𝓝 u] fun s ↦ deriv φ s • deriv γ (φ s) := by
    filter_upwards [hφ.eventually (by simp),
      hφ.continuousAt.eventually (hγ.eventually (by simp))] with s hφs hγs
    exact ((((hγs.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt).scomp s
      (((hφs.of_le h1le2).differentiableAt one_ne_zero).hasDerivAt)).deriv
  have hdφ1 := ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdγ1 := ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2_at : deriv (deriv (γ ∘ φ)) u =
      deriv (deriv φ) u • deriv γ (φ u) + (deriv φ u) ^ 2 • deriv (deriv γ) (φ u) := by
    have hrhs := hdφ1.smul (hdγ1.scomp u hdφ0)
    rw [(hrhs.congr_of_eventuallyEq hd1_ev).deriv, Function.comp_apply, smul_smul, ← sq, add_comm]
  have hlin := alternatingTwoForm_linear_comb ω (deriv φ u) 0 (deriv (deriv φ) u)
    ((deriv φ u) ^ 2) (deriv γ (φ u)) (deriv (deriv γ) (φ u))
  simp only [zero_smul, add_zero] at hlin
  rw [affineWronskian_apply, affineWronskian_apply, hd1_at, hd2_at, hlin]; ring

/-- **Reparametrization law for equiaffine speed**: $\sigma_\omega(\gamma \circ \varphi)(u) =
\lvert \varphi'(u) \rvert\,\sigma_\omega(\gamma)(\varphi(u))$. -/
theorem equiaffineSpeed_comp (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {γ : ℝ → V} {φ : ℝ → ℝ} {u : ℝ}
    (hφ : ContDiffAt ℝ 2 φ u) (hγ : ContDiffAt ℝ 2 γ (φ u)) :
    equiaffineSpeed ω (γ ∘ φ) u = |deriv φ u| * equiaffineSpeed ω γ (φ u) := by
  rw [equiaffineSpeed_apply, equiaffineSpeed_apply, affineWronskian_comp ω hφ hγ, abs_mul, abs_pow,
    Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (abs_nonneg _), ← Real.rpow_natCast |deriv φ u| 3,
    ← Real.rpow_mul (abs_nonneg _)]; norm_num

/-- **Reparametrization invariance of equiaffine arc length** for monotone $C^2$ maps. -/
theorem equiaffineArcLength_comp [FiniteDimensional ℝ V] (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {γ : ℝ → V}
    {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : ∀ u ∈ Icc a b, ContDiffAt ℝ 2 φ u)
    (hφ' : ∀ u ∈ Icc a b, 0 ≤ deriv φ u) (hγ : ∀ s ∈ φ '' Icc a b, ContDiffAt ℝ 2 γ s) :
    equiaffineArcLength ω (γ ∘ φ) a b = equiaffineArcLength ω γ (φ a) (φ b) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hφ_diff : ∀ u ∈ Icc a b, HasDerivAt φ (deriv φ u) u := fun u hu ↦
    (((hφ u hu).of_le h1le2).differentiableAt one_ne_zero).hasDerivAt
  have hφ_mono : MonotoneOn φ (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hφ_diff u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ hφ' u (interior_subset hu)
  have hφab : φ a ≤ φ b := hφ_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hφ_cont' : ContinuousOn (deriv φ) (uIcc a b) := by
    rw [huIcc]; exact fun u hu ↦
      ((hφ u hu).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (equiaffineSpeed ω γ) (φ '' uIcc a b) := by
    rw [huIcc]; exact fun s hs ↦ (continuousAt_equiaffineSpeed ω (hγ s hs)).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (fun u hu ↦ hφ_diff u (huIcc ▸ hu)) hφ_cont' hg_cont
  rw [equiaffineArcLength_def, equiaffineArcLength_def,
    setIntegral_congr_fun measurableSet_Icc
      (fun u hu ↦ equiaffineSpeed_comp ω (hφ u hu) (hγ (φ u) ⟨u, hu, rfl⟩)),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hφab, ← hsub]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [huIcc] at hu; rw [Function.comp_apply, abs_of_nonneg (hφ' u hu), mul_comm]

/-- **General affine covariance of the affine Wronskian** in dimension $2$. -/
theorem affineWronskian_affineMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (A : V →ᵃ[ℝ] V) {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    affineWronskian ω (A ∘ γ) t = LinearMap.det A.linear * affineWronskian ω γ t := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  have hd1 := deriv_affineMap_comp A
    ((hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero)
  rw [affineWronskian_apply, affineWronskian_apply, hd1, deriv_deriv_affineMap_comp A hγ]
  exact alternatingTwoForm_comp_linearMap hV ω A.linear (deriv γ t) (deriv (deriv γ) t)

/-- **General affine covariance of equiaffine speed** in dimension $2$. -/
theorem equiaffineSpeed_affineMap_comp (hV : Module.finrank ℝ V = 2) (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (A : V →ᵃ[ℝ] V) {γ : ℝ → V} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    equiaffineSpeed ω (A ∘ γ) t =
      |LinearMap.det A.linear| ^ ((1 : ℝ) / 3) * equiaffineSpeed ω γ t := by
  rw [equiaffineSpeed_apply, equiaffineSpeed_apply, affineWronskian_affineMap_comp hV ω A hγ,
    abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- **Unimodular affine invariance of the affine Wronskian** in dimension $2$. -/
theorem affineWronskian_affineMap_comp_of_det_eq_one (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ᵃ[ℝ] V} (hdet : LinearMap.det A.linear = 1) {γ : ℝ → V}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) : affineWronskian ω (A ∘ γ) t = affineWronskian ω γ t := by
  rw [affineWronskian_affineMap_comp hV ω A hγ, hdet, one_mul]

/-- **Unimodular affine invariance of equiaffine speed** in dimension $2$. -/
theorem equiaffineSpeed_affineMap_comp_of_det_eq_one (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ᵃ[ℝ] V} (hdet : LinearMap.det A.linear = 1) {γ : ℝ → V}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) : equiaffineSpeed ω (A ∘ γ) t = equiaffineSpeed ω γ t := by
  rw [equiaffineSpeed_affineMap_comp hV ω A hγ, hdet, abs_one, Real.one_rpow, one_mul]

private lemma isEquiaffineArcLengthOn_affineMap_comp (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V →ᵃ[ℝ] V} (hdet : LinearMap.det A.linear = 1) {γ : ℝ → V}
    {s : Set ℝ} (h : IsEquiaffineArcLengthOn ω γ s) : IsEquiaffineArcLengthOn ω (A ∘ γ) s := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  exact fun t ht ↦ ⟨contDiffAt_affineMap_comp A (h t ht).1, by
    rw [affineWronskian_affineMap_comp_of_det_eq_one hV ω hdet (h t ht).1, (h t ht).2]⟩

/-- **Unimodular affine equivalence invariance of equiaffine arc-length parametrization**. -/
theorem isEquiaffineArcLengthOn_affineEquiv_comp_iff (hV : Module.finrank ℝ V = 2)
    (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) {A : V ≃ᵃ[ℝ] V} (hdet : LinearMap.det (A.linear : V →ₗ[ℝ] V) = 1)
    {γ : ℝ → V} {s : Set ℝ} :
    IsEquiaffineArcLengthOn ω (A ∘ γ) s ↔ IsEquiaffineArcLengthOn ω γ s := by
  refine ⟨fun h ↦ ?_, isEquiaffineArcLengthOn_affineMap_comp hV ω (A := A.toAffineMap) hdet⟩
  have hdet_symm : LinearMap.det (A.symm.linear : V →ₗ[ℝ] V) = 1 := by
    have hcomp : (A.linear : V →ₗ[ℝ] V).comp (A.symm.linear : V →ₗ[ℝ] V) = LinearMap.id := by
      ext x; exact A.linear.apply_symm_apply x
    have hmul := congrArg LinearMap.det hcomp
    rwa [LinearMap.det_comp, LinearMap.det_id, hdet, one_mul] at hmul
  have hback := isEquiaffineArcLengthOn_affineMap_comp hV ω (A := A.symm.toAffineMap) hdet_symm h
  rwa [show (A.symm.toAffineMap : V → V) ∘ (A ∘ γ) = γ from
    funext fun t ↦ A.symm_apply_apply (γ t)] at hback

end ReparametrizationAndCovariance

end Affine

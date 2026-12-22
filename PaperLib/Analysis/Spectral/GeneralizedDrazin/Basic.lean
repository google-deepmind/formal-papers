/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Polynomial.Module.AEval
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Quasinilpotent Elements, Generalized Drazin Invertibility, and Canonical Spectral Subspaces

Foundational theory of quasinilpotent elements, generalized (Koliha--Drazin) invertibility of
bounded linear operators, the Banach-space bridge to Drazin invertibility and finite ascent/descent,
canonical spectral subspaces ($\mathcal{H}_0(T)$, $\mathcal{K}(T)$, $\mathcal{N}^\infty(T)$,
$\mathcal{R}^\infty(T)$), and the Baer/Zorn commuting-projection theorem for polynomial-divisible
invariant subspaces.

## Main declarations

* Quasinilpotent elements: `IsQuasinilpotent`, `isQuasinilpotent_iff_tendsto_norm_pow_rpow`,
  `IsNilpotent.isQuasinilpotent`, `IsQuasinilpotent.isUnit_smul_sub`,
  `IsQuasinilpotent.isUnit_sub_smul`, `isQuasinilpotent_iff_spectralRadius_eq_zero`,
  `isQuasinilpotent_iff_spectrum_subset_singleton_zero`,
  `IsQuasinilpotent.tendsto_norm_pow_apply_rpow`.
* Generalized Drazin invertibility: `ContinuousLinearMap.IsGeneralizedDrazinInvertible`,
  `ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_exists_kolihaInverse`,
  `IsDrazinInvertible.isGeneralizedDrazinInvertible`,
  `ContinuousLinearMap.isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent`,
  `ContinuousLinearMap.isDrazinInvertible_iff_toLinearMap`,
  `ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent`,
  `ContinuousLinearMap.IsGeneralizedDrazinInvertible.exists_isUnit_smul_sub`.
* Canonical subspaces: `ContinuousLinearMap.quasinilpotentPart`, `ContinuousLinearMap.analyticCore`,
  `ContinuousLinearMap.hyperkernel`, `ContinuousLinearMap.hyperrange` and their APIs.
* Commuting projections: `Module.End.exists_commuting_proj_of_aeval_surjective`,
  `Module.End.exists_invariant_isCompl_of_aeval_surjective`.
* Concrete witnesses: `ContinuousLinearMap.complexShear`, `ContinuousLinearMap.reciprocalDiag`,
  and identity/zero witnesses on `ℂ`.

## References

* Rounak Biswas, Falguni Roy, *Additive and multiplicative properties of Drazin inverse under
  new weakly commutativity condition*, arXiv:2312.05002 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Topology
open scoped BoundedContinuousFunction

private lemma tendsto_const_rpow_inv_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

private lemma tendsto_eventually_zero_rpow_inv_nat {f : ℕ → ℝ} (hf : ∀ᶠ n : ℕ in atTop, f n = 0) :
    Tendsto (fun n : ℕ ↦ f n ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf, eventually_ne_atTop 0] with n hn hn0
  simp [hn, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn0))]

/-! ### 1. Quasinilpotent elements -/

section Quasinilpotent

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- An element $a$ of a seminormed ring $A$ is *quasinilpotent* if its Gelfand spectral radius
$\lim_{n \to \infty} \|a^n\|^{1/n}$ vanishes. -/
def IsQuasinilpotent (a : A) : Prop := gelfandRadius a = 0

theorem isQuasinilpotent_def {a : A} : IsQuasinilpotent a ↔ gelfandRadius a = 0 := Iff.rfl

@[grind =] theorem isQuasinilpotent_iff {a : A} :
    IsQuasinilpotent a ↔ gelfandRadius a = 0 := Iff.rfl

@[simp] theorem isQuasinilpotent_zero : IsQuasinilpotent (0 : A) := gelfandRadius_zero

/-- An element $a$ of a seminormed ring is quasinilpotent iff $\|a^n\|^{1/n} \to 0$. -/
theorem isQuasinilpotent_iff_tendsto_norm_pow_rpow {a : A} :
    IsQuasinilpotent a ↔ Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  ⟨fun ha ↦ ha ▸ tendsto_gelfandRadius a, fun h ↦ tendsto_nhds_unique (tendsto_gelfandRadius a) h⟩

/-- If $a$ is quasinilpotent, then $\|a^n\|^{1/n} \to 0$ as $n \to \infty$. -/
theorem IsQuasinilpotent.tendsto_norm_pow_rpow {a : A} (ha : IsQuasinilpotent a) :
    Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  isQuasinilpotent_iff_tendsto_norm_pow_rpow.mp ha

/-- Negation preserves quasinilpotence. -/
theorem IsQuasinilpotent.neg {a : A} (ha : IsQuasinilpotent a) : IsQuasinilpotent (-a) := by
  rw [isQuasinilpotent_iff, gelfandRadius_neg, ha]

/-- Every nilpotent element of a seminormed ring is quasinilpotent. -/
theorem IsNilpotent.isQuasinilpotent {a : A} (ha : IsNilpotent a) : IsQuasinilpotent a := by
  rcases ha with ⟨k, hk⟩
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr <| tendsto_eventually_zero_rpow_inv_nat ?_
  filter_upwards [eventually_ge_atTop k] with n hnk
  rw [← Nat.add_sub_of_le hnk, pow_add, hk, zero_mul, norm_zero]

/-- Scalar multiplication preserves quasinilpotence in a normed algebra. -/
theorem IsQuasinilpotent.smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    {a : A} (c : 𝕜) (ha : IsQuasinilpotent a) : IsQuasinilpotent (c • a) := by
  rw [isQuasinilpotent_iff, gelfandRadius_smul, ha, mul_zero]

/-- Any positive power of a quasinilpotent element is quasinilpotent. -/
theorem IsQuasinilpotent.pow {a : A} (ha : IsQuasinilpotent a) {n : ℕ} (hn : n ≠ 0) :
    IsQuasinilpotent (a ^ n) := by
  rw [isQuasinilpotent_iff, gelfandRadius_pow_of_ne_zero a hn, ha, zero_pow hn]

/-- If $a$ and $b$ commute and $a$ is quasinilpotent, then $a b$ is quasinilpotent. -/
theorem Commute.isQuasinilpotent_mul_left {a b : A} (h : Commute a b) (ha : IsQuasinilpotent a) :
    IsQuasinilpotent (a * b) :=
  le_antisymm (h.gelfandRadius_mul_le.trans (by rw [ha, zero_mul])) (gelfandRadius_nonneg _)

/-- If $a$ and $b$ commute and $b$ is quasinilpotent, then $a b$ is quasinilpotent. -/
theorem Commute.isQuasinilpotent_mul_right {a b : A} (h : Commute a b) (hb : IsQuasinilpotent b) :
    IsQuasinilpotent (a * b) :=
  le_antisymm (h.gelfandRadius_mul_le.trans (by rw [hb, mul_zero])) (gelfandRadius_nonneg _)

/-- The sum of commuting quasinilpotent elements is quasinilpotent. -/
theorem Commute.isQuasinilpotent_add {a b : A} (h : Commute a b) (ha : IsQuasinilpotent a)
    (hb : IsQuasinilpotent b) : IsQuasinilpotent (a + b) :=
  le_antisymm (h.gelfandRadius_add_le.trans (by rw [ha, hb, add_zero])) (gelfandRadius_nonneg _)

/-- If $\|a^n\| \le C \|b^n\|$ eventually and $b$ is quasinilpotent, then $a$ is quasinilpotent. -/
theorem IsQuasinilpotent.of_eventually_norm_pow_le {B : Type*} [SeminormedRing B] {a : A} {b : B}
    (hb : IsQuasinilpotent b) {C : ℝ} (hbound : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ C * ‖b ^ n‖) :
    IsQuasinilpotent a := by
  have hC1 : 0 < max C 1 := by positivity
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr <| squeeze_zero'
    (.of_forall fun _ ↦ by positivity) ?_
    (by simpa using (tendsto_const_rpow_inv_nat hC1).mul hb.tendsto_norm_pow_rpow)
  filter_upwards [hbound, eventually_ne_atTop 0] with n hn _
  calc ‖a ^ n‖ ^ (n : ℝ)⁻¹ ≤ (max C 1 * ‖b ^ n‖) ^ (n : ℝ)⁻¹ := by
        gcongr; exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
    _ = (max C 1) ^ (n : ℝ)⁻¹ * ‖b ^ n‖ ^ (n : ℝ)⁻¹ := Real.mul_rpow hC1.le (norm_nonneg _)

end SeminormedRing

section CompleteNormedRing

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Neumann series via Gelfand radius: $\rho(a) < 1$ in a complete normed ring implies $1 - a$ is a
unit. -/
theorem isUnit_one_sub_of_gelfandRadius_lt_one {a : A} (ha : gelfandRadius a < 1) :
    IsUnit (1 - a) := by
  let r : ℝ := (gelfandRadius a + 1) / 2
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := r) (by dsimp [r]; linarith)
  have hsum : Summable (fun n : ℕ ↦ a ^ n) := .of_norm_bounded
    ((summable_geometric_of_lt_one (by dsimp [r]; linarith [gelfandRadius_nonneg a])
      (by dsimp [r]; linarith)).mul_left C) hC
  exact ⟨⟨1 - a, ∑' n : ℕ, a ^ n, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- If $a$ is quasinilpotent in a complete normed ring, then $1 - a$ is a unit. -/
theorem IsQuasinilpotent.isUnit_one_sub {a : A} (ha : IsQuasinilpotent a) : IsUnit (1 - a) :=
  isUnit_one_sub_of_gelfandRadius_lt_one (by rw [ha]; exact zero_lt_one)

/-- For quasinilpotent $a$ in a complete normed algebra and $c \ne 0$, $c \cdot 1 - a$ is a unit. -/
theorem IsQuasinilpotent.isUnit_smul_sub {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    {a : A} (ha : IsQuasinilpotent a) {c : 𝕜} (hc : c ≠ 0) : IsUnit (algebraMap 𝕜 A c - a) := by
  have hmul : algebraMap 𝕜 A c * (1 - c⁻¹ • a) = algebraMap 𝕜 A c - a := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [← hmul]
  exact ((Units.mk0 c hc).isUnit.map (algebraMap 𝕜 A)).mul (ha.smul c⁻¹).isUnit_one_sub

/-- For quasinilpotent $a$ in a complete normed algebra and $c \ne 0$, $a - c \cdot 1$ is a unit. -/
theorem IsQuasinilpotent.isUnit_sub_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    {a : A} (ha : IsQuasinilpotent a) {c : 𝕜} (hc : c ≠ 0) : IsUnit (a - algebraMap 𝕜 A c) := by
  simpa [neg_sub] using (ha.isUnit_smul_sub hc).neg

/-- In a complex Banach algebra, $a$ is quasinilpotent iff its spectral radius is $0$. -/
theorem isQuasinilpotent_iff_spectralRadius_eq_zero [NormedAlgebra ℂ A] {a : A} :
    IsQuasinilpotent a ↔ spectralRadius ℂ a = 0 := by
  rw [isQuasinilpotent_iff, spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_eq_zero,
    (gelfandRadius_nonneg a).ge_iff_eq']

/-- In a complex Banach algebra, $a$ is quasinilpotent iff its spectrum is contained in $\{0\}$. -/
theorem isQuasinilpotent_iff_spectrum_subset_singleton_zero [NormedAlgebra ℂ A] {a : A} :
    IsQuasinilpotent a ↔ spectrum ℂ a ⊆ {0} := by
  rw [isQuasinilpotent_iff_spectralRadius_eq_zero,
    TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero]

end CompleteNormedRing

section OperatorApply

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If $T \in \mathcal{B}(X)$ is quasinilpotent, then $\|T^n x\|^{1/n} \to 0$ for all $x \in X$. -/
theorem IsQuasinilpotent.tendsto_norm_pow_apply_rpow {T : X →L[𝕜] X} (hT : IsQuasinilpotent T)
    (x : X) : Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  by_cases hx : x = 0
  · subst hx; exact tendsto_eventually_zero_rpow_inv_nat (.of_forall fun _ ↦ by simp)
  · refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ (by
      simpa using hT.tendsto_norm_pow_rpow.mul (tendsto_const_rpow_inv_nat (norm_pos_iff.mpr hx)))
    filter_upwards [eventually_ne_atTop 0] with n _
    calc ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹ ≤ (‖T ^ n‖ * ‖x‖) ^ (n : ℝ)⁻¹ := by
          gcongr; exact ContinuousLinearMap.le_opNorm (T ^ n) x
      _ = ‖T ^ n‖ ^ (n : ℝ)⁻¹ * ‖x‖ ^ (n : ℝ)⁻¹ := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

end OperatorApply

end Quasinilpotent

/-! ### 2. Generalized Drazin invertibility and bridge to Drazin invertibility -/

namespace ContinuousLinearMap

section PowHelpers
variable {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]

private lemma toLinearMap_pow_eq (T : X →L[𝕜] X) (n : ℕ) :
    (T ^ n).toLinearMap = T.toLinearMap ^ n := by
  induction n with | zero => rfl | succ n ih => rw [pow_succ, pow_succ, toLinearMap_mul, ih]

private lemma pow_apply_eq_toLinearMap_pow (T : X →L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) x = (T.toLinearMap ^ n) x := by rw [← toLinearMap_pow_eq]; rfl

private lemma coe_pow_restrict_apply {T : X →L[𝕜] X} {p : Submodule 𝕜 X} (hp : ∀ x ∈ p, T x ∈ p)
    (n : ℕ) (x : p) : (((T.restrict hp) ^ n) x : X) = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      coe_restrict_apply, ih]
end PowHelpers

section GeneralizedDrazinHelpers

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma ext_of_isTopCompl {M N : Submodule 𝕜 X} (hMN : M.IsTopCompl N) {A B : X →L[𝕜] X}
    (hM : ∀ x : M, A x = B x) (hN : ∀ y : N, A y = B y) : A = B := by
  ext x
  obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ M ⊔ N by rw [hMN.isCompl.sup_eq_top]; trivial)
  rw [map_add, map_add, hM ⟨m, hm⟩, hN ⟨n, hn⟩]

private lemma isUnit_of_isTopCompl_restrict {A : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (hMN : M.IsTopCompl N) {hM : ∀ x ∈ M, A x ∈ M} {hN : ∀ x ∈ N, A x ∈ N}
    (huM : IsUnit (A.restrict hM)) (huN : IsUnit (A.restrict hN)) : IsUnit A := by
  let vM := huM.unit; let vN := huN.unit
  have hvM : (vM : M →L[𝕜] M) = A.restrict hM := huM.unit_spec
  have hvN : (vN : N →L[𝕜] N) = A.restrict hN := huN.unit_spec
  refine ⟨⟨A, ofIsTopCompl hMN (M.subtypeL.comp (↑vM⁻¹ : M →L[𝕜] M))
    (N.subtypeL.comp (↑vN⁻¹ : N →L[𝕜] N)), ext_of_isTopCompl hMN (fun x ↦ ?_) (fun y ↦ ?_),
    ext_of_isTopCompl hMN (fun x ↦ ?_) (fun y ↦ ?_)⟩, rfl⟩
  · rw [_root_.mul_apply_eq_comp, ofIsTopCompl_apply_left]
    change (((A.restrict hM * (↑vM⁻¹ : M →L[𝕜] M)) x : M) : X) = x; rw [← hvM, vM.mul_inv]; rfl
  · rw [_root_.mul_apply_eq_comp, ofIsTopCompl_apply_right]
    change (((A.restrict hN * (↑vN⁻¹ : N →L[𝕜] N)) y : N) : X) = y; rw [← hvN, vN.mul_inv]; rfl
  · rw [_root_.mul_apply_eq_comp, show A x = ((vM : M →L[𝕜] M) x : X) by rw [hvM]; rfl,
      ofIsTopCompl_apply_left]
    exact congrArg Subtype.val (congrArg (fun f : M →L[𝕜] M ↦ f x) vM.inv_mul)
  · rw [_root_.mul_apply_eq_comp, show A y = ((vN : N →L[𝕜] N) y : X) by rw [hvN]; rfl,
      ofIsTopCompl_apply_right]
    exact congrArg Subtype.val (congrArg (fun f : N →L[𝕜] N ↦ f y) vN.inv_mul)

private lemma exists_koliha_data_of_isTopCompl {T : X →L[𝕜] X} {M N : Submodule 𝕜 X}
    (hMN : M.IsTopCompl N) {hM : ∀ x ∈ M, T x ∈ M} {hN : ∀ x ∈ N, T x ∈ N}
    (hunit : IsUnit (T.restrict hM)) :
    ∃ S : X →L[𝕜] X, Commute T S ∧ S * T * S = S ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : X,
        ((T - T ^ 2 * S) ^ n) x = (((T.restrict hN) ^ n) (N.projectionOntoL M hMN.symm x) : X) := by
  let u := hunit.unit; have hu : (u : M →L[𝕜] M) = T.restrict hM := hunit.unit_spec
  let P := M.projectionOntoL N hMN; let Q := N.projectionOntoL M hMN.symm
  let S : X →L[𝕜] X := M.subtypeL.comp ((↑u⁻¹ : M →L[𝕜] M).comp P)
  have hS_M : ∀ x : M, S x = ((↑u⁻¹ : M →L[𝕜] M) x : X) := fun x ↦ by simp [S, P]
  have hS_N : ∀ y : N, S y = 0 := fun y ↦ by simp [S, P, Submodule.projectionOntoL_apply_right]
  have hTS_M : ∀ x : M, (T * S) x = x := fun x ↦ by
    rw [_root_.mul_apply_eq_comp, hS_M x]
    change (((T.restrict hM * (↑u⁻¹ : M →L[𝕜] M)) x : M) : X) = x; rw [← hu, u.mul_inv]; rfl
  have hST_M : ∀ x : M, (S * T) x = x := fun x ↦ by
    rw [_root_.mul_apply_eq_comp, show T x = ((u : M →L[𝕜] M) x : X) by rw [hu]; rfl, hS_M]
    change ((((↑u⁻¹ : M →L[𝕜] M) * (u : M →L[𝕜] M)) x : M) : X) = x; rw [u.inv_mul]; rfl
  have hTS_N : ∀ y : N, (T * S) y = 0 := fun y ↦ by rw [_root_.mul_apply_eq_comp, hS_N y, map_zero]
  have hST_N : ∀ y : N, (S * T) y = 0 := fun y ↦ hS_N ⟨T y, hN y.val y.property⟩
  set D : X →L[𝕜] X := T - T ^ 2 * S
  have hD_M : ∀ x : M, D x = 0 := fun x ↦ by
    simp only [D, sub_apply, sq, mul_assoc, _root_.mul_apply_eq_comp, hTS_M x, sub_self]
  have hD_N : ∀ y : N, D y = (T.restrict hN y : X) := fun y ↦ by
    simp only [D, sub_apply, sq, mul_assoc, _root_.mul_apply_eq_comp, hTS_N y, map_zero, sub_zero]
    rfl
  have hD_pow_N : ∀ n : ℕ, ∀ y : N, (D ^ n) y = (((T.restrict hN) ^ n) y : X) := by
    intro n; induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih y, hD_N]
  refine ⟨S, ext_of_isTopCompl hMN (fun x ↦ (hTS_M x).trans (hST_M x).symm)
    (fun y ↦ (hTS_N y).trans (hST_N y).symm), ext_of_isTopCompl hMN
      (fun x ↦ by rw [mul_assoc, _root_.mul_apply_eq_comp, hTS_M x])
      (fun y ↦ by rw [mul_assoc, _root_.mul_apply_eq_comp, hTS_N y, map_zero, hS_N y]),
    fun n hn x ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hsplit : x = (P x : X) + (Q x : X) :=
    (Submodule.projectionL_add_projectionL_eq_self hMN x).symm
  conv_lhs => rw [hsplit]
  rw [map_add, pow_succ D m, _root_.mul_apply_eq_comp, hD_M (P x), map_zero, zero_add,
    ← pow_succ, hD_pow_N _ (Q x)]

private lemma isTopCompl_isUnit_of_koliha_data {T S : X →L[𝕜] X}
    (hc : Commute T S) (hSTS : S * T * S = S) :
    let P := T * S
    P.range.IsTopCompl P.ker ∧
      ∃ (hM : ∀ x ∈ P.range, T x ∈ P.range) (hN : ∀ x ∈ P.ker, T x ∈ P.ker),
        IsUnit (T.restrict hM) ∧
        ∀ n : ℕ, ∀ y : P.ker, (((T.restrict hN) ^ n) y : X) = ((T - T ^ 2 * S) ^ n) y := by
  intro P
  have hP_idem : IsIdempotentElem P := isIdempotentElem_mul_of_mul_self hSTS
  have hTP : Commute T P := (Commute.refl T).mul_right hc
  have hSP : Commute S P := hc.symm.mul_right (Commute.refl S)
  have hM : ∀ x ∈ P.range, T x ∈ P.range := by
    rintro _ ⟨x, rfl⟩; exact ⟨T x, by change (P * T) x = (T * P) x; rw [hTP.eq]⟩
  have hSM : ∀ x ∈ P.range, S x ∈ P.range := by
    rintro _ ⟨x, rfl⟩; exact ⟨S x, by change (P * S) x = (S * P) x; rw [hSP.eq]⟩
  have hN : ∀ x ∈ P.ker, T x ∈ P.ker := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; change (P * T) x = 0
    rw [← hTP.eq, _root_.mul_apply_eq_comp]; change T ((P : X →ₗ[𝕜] X) x) = 0; rw [hx, map_zero]
  have hP_on_M : ∀ x : P.range, P x = x := fun ⟨x, hx⟩ ↦ by
    rcases hx with ⟨y, rfl⟩; change (P * P) y = P y; rw [hP_idem.eq]
  refine ⟨ContinuousLinearMap.IsIdempotentElem.isTopCompl hP_idem, hM, hN,
    ⟨⟨T.restrict hM, S.restrict hSM,
      by ext x; change (T * S) (x : X) = x; exact hP_on_M x,
      by ext x; change (S * T) (x : X) = x; rw [← hc.eq]; exact hP_on_M x⟩, rfl⟩, fun n ↦ ?_⟩
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih =>
    intro y
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
      coe_restrict_apply, ← ih y]
    have hz : (P : X →ₗ[𝕜] X) (((T.restrict hN) ^ n) y : X) = 0 :=
      LinearMap.mem_ker.mp (((T.restrict hN) ^ n) y).property
    simp only [sub_apply, sq, mul_assoc, _root_.mul_apply_eq_comp]
    change T _ = T _ - T ((P : X →ₗ[𝕜] X) _); rw [hz, map_zero, sub_zero]

end GeneralizedDrazinHelpers

section GeneralizedDrazin

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A bounded linear operator $T \in \mathcal{B}(X)$ is *generalized Drazin invertible*
(Koliha--Drazin invertible) if $X$ admits a $T$-invariant topological direct-sum decomposition
$X = M \oplus N$ such that $T|_M$ is invertible and $T|_N$ is quasinilpotent. -/
def IsGeneralizedDrazinInvertible (T : X →L[𝕜] X) : Prop :=
  ∃ (M N : Submodule 𝕜 X), M.IsTopCompl N ∧
    ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
      IsUnit (T.restrict hM) ∧ IsQuasinilpotent (T.restrict hN)

theorem isGeneralizedDrazinInvertible_def {T : X →L[𝕜] X} :
    T.IsGeneralizedDrazinInvertible ↔
      ∃ (M N : Submodule 𝕜 X), M.IsTopCompl N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
          IsUnit (T.restrict hM) ∧ IsQuasinilpotent (T.restrict hN) := Iff.rfl

@[grind =] theorem isGeneralizedDrazinInvertible_iff {T : X →L[𝕜] X} :
    T.IsGeneralizedDrazinInvertible ↔
      ∃ (M N : Submodule 𝕜 X), M.IsTopCompl N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
          IsUnit (T.restrict hM) ∧ IsQuasinilpotent (T.restrict hN) := Iff.rfl

/-- **Algebraic Koliha--Drazin characterization**: $T \in \mathcal{B}(X)$ is generalized Drazin
invertible iff there exists $S \in \mathcal{B}(X)$ with $T S = S T$, $S T S = S$, and
$T - T^2 S$ quasinilpotent. -/
theorem isGeneralizedDrazinInvertible_iff_exists_kolihaInverse {T : X →L[𝕜] X} :
    T.IsGeneralizedDrazinInvertible ↔
      ∃ S : X →L[𝕜] X, Commute T S ∧ S * T * S = S ∧ IsQuasinilpotent (T - T ^ 2 * S) := by
  constructor
  · rintro ⟨M, N, hMN, hM, hN, hunit, hqn⟩
    obtain ⟨S, hc, hSTS, hpow⟩ := exists_koliha_data_of_isTopCompl hMN hunit
    refine ⟨S, hc, hSTS, hqn.of_eventually_norm_pow_le (C := ‖N.projectionOntoL M hMN.symm‖) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [hpow n hn x, mul_comm ‖N.projectionOntoL M hMN.symm‖, mul_assoc]
    exact (le_opNorm ((T.restrict hN) ^ n) _).trans
      (mul_le_mul_of_nonneg_left (le_opNorm _ x) (opNorm_nonneg _))
  · rintro ⟨S, hc, hSTS, hqn⟩
    obtain ⟨hMN, hM, hN, hunit, hpow⟩ := isTopCompl_isUnit_of_koliha_data hc hSTS
    refine ⟨(T * S).range, (T * S).ker, hMN, hM, hN, hunit,
      hqn.of_eventually_norm_pow_le (C := 1) (.of_forall fun n ↦ ?_)⟩
    rw [one_mul]; refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖(((T.restrict hN) ^ n) y : X)‖ ≤ ‖(T - T ^ 2 * S) ^ n‖ * ‖(y : X)‖
    rw [hpow n y]; exact le_opNorm _ _

/-- Every Drazin-invertible bounded linear operator is generalized Drazin invertible. -/
theorem _root_.IsDrazinInvertible.isGeneralizedDrazinInvertible {T : X →L[𝕜] X}
    (hT : IsDrazinInvertible T) : T.IsGeneralizedDrazinInvertible :=
  let ⟨S, hc, hSTS, hnil⟩ := isDrazinInvertible_iff_exists_isNilpotent.mp hT
  isGeneralizedDrazinInvertible_iff_exists_kolihaInverse.mpr ⟨S, hc, hSTS, hnil.isQuasinilpotent⟩

/-- A bounded linear operator $T \in \mathcal{B}(X)$ is Drazin invertible iff $X$ admits a
$T$-invariant topological direct-sum splitting $X = M \oplus N$ with $T|_M$ invertible and $T|_N$
nilpotent. -/
theorem isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent {T : X →L[𝕜] X} :
    IsDrazinInvertible T ↔
      ∃ (M N : Submodule 𝕜 X), M.IsTopCompl N ∧
        ∃ (hM : ∀ x ∈ M, T x ∈ M) (hN : ∀ x ∈ N, T x ∈ N),
          IsUnit (T.restrict hM) ∧ IsNilpotent (T.restrict hN) := by
  constructor
  · intro hT
    obtain ⟨S, hc, hSTS, k, hk⟩ := isDrazinInvertible_iff_exists_isNilpotent.mp hT
    obtain ⟨hMN, hM, hN, hunit, hpow⟩ := isTopCompl_isUnit_of_koliha_data hc hSTS
    refine ⟨(T * S).range, (T * S).ker, hMN, hM, hN, hunit, ⟨k, ?_⟩⟩
    ext y; change (((T.restrict hN) ^ k) y : X) = 0; rw [hpow k y, hk, zero_apply]
  · rintro ⟨M, N, hMN, hM, hN, hunit, k, hk⟩
    obtain ⟨S, hc, hSTS, hpow⟩ := exists_koliha_data_of_isTopCompl hMN hunit
    refine isDrazinInvertible_iff_exists_isNilpotent.mpr ⟨S, hc, hSTS, max k 1, ?_⟩
    ext x; rw [hpow (max k 1) (le_max_right k 1) x,
      show (T.restrict hN) ^ max k 1 = 0 by
        rw [← Nat.add_sub_of_le (le_max_left k 1), pow_add, hk, zero_mul],
      zero_apply, Submodule.coe_zero, zero_apply]

end GeneralizedDrazin

section BanachBridge

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- On a Banach space $X$, $T \in \mathcal{B}(X)$ is Drazin invertible in $\mathcal{B}(X)$ iff its
underlying linear map is Drazin invertible in $\mathrm{End}_{\mathbb{k}}(X)$. -/
theorem isDrazinInvertible_iff_toLinearMap {T : X →L[𝕜] X} :
    IsDrazinInvertible T ↔ IsDrazinInvertible T.toLinearMap := by
  constructor
  · rintro ⟨S, k, hc, hSTS, hpow⟩
    exact ⟨S.toLinearMap, k,
      by rw [Commute, SemiconjBy, ← toLinearMap_mul, ← toLinearMap_mul, hc.eq],
      by rw [← toLinearMap_mul, ← toLinearMap_mul, hSTS],
      by rw [← toLinearMap_pow_eq, ← toLinearMap_mul, ← toLinearMap_mul, hpow]⟩
  · intro hT
    obtain ⟨ha, hd⟩ := Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hT
    let f : Module.End 𝕜 X := T.toLinearMap; let d : ℕ := f.ascent.toNat
    let K := LinearMap.ker (f ^ d); let R := LinearMap.range (f ^ d)
    have hcompl : IsCompl K R :=
      Module.End.isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent ha hd
    have hK_closed : IsClosed (K : Set X) :=
      (show K = LinearMap.ker (T ^ d).toLinearMap by rw [toLinearMap_pow_eq]) ▸
        ContinuousLinearMap.isClosed_ker (T ^ d)
    have : CompleteSpace K := hK_closed.completeSpace_coe
    let Φ : X × K →L[𝕜] X := (T ^ d).coprod K.subtypeL
    have hΦ_surj : Function.Surjective Φ := fun y ↦ by
      obtain ⟨z, hz, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp
        (show y ∈ K ⊔ R by rw [hcompl.sup_eq_top]; trivial)
      exact ⟨(x, ⟨z, hz⟩), by
        change (T ^ d) x + z = z + (f ^ d) x; rw [pow_apply_eq_toLinearMap_pow, add_comm]⟩
    have hR_closed : IsClosed (R : Set X) := by
      rw [← (Φ.isQuotientMap hΦ_surj).isClosed_preimage,
        show Φ ⁻¹' (R : Set X) = Set.univ ×ˢ ({0} : Set K) by
          ext ⟨x, z⟩; simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_prod, Set.mem_univ,
            Set.mem_singleton_iff, true_and]
          have hTd : (T ^ d) x ∈ R := ⟨x, (pow_apply_eq_toLinearMap_pow T d x).symm⟩
          exact ⟨fun hmem ↦ Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint
              (z : X) z.property
            (by simpa [Φ] using R.sub_mem hmem hTd)), fun hz ↦ by subst hz; simpa [Φ] using hTd⟩]
      exact isClosed_univ.prod isClosed_singleton
    have : CompleteSpace R := hR_closed.completeSpace_coe
    have hR : ∀ x ∈ R, T x ∈ R := by
      rintro _ ⟨x, rfl⟩; exact ⟨T x, by
        change (f ^ d) (f x) = f ((f ^ d) x)
        rw [← _root_.mul_apply_eq_comp, ← _root_.mul_apply_eq_comp, ← pow_succ, ← pow_succ']⟩
    have hK : ∀ x ∈ K, T x ∈ K := fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; change (f ^ d) (f x) = 0
      rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp, hx, map_zero]
    let α : R ≃ₗ[𝕜] R := Module.End.restrictRangePowAscentEquiv ha hd
    have hα_eq : ⇑α = ⇑(T.restrict hR) :=
      funext fun x ↦ Subtype.ext (Module.End.coe_restrictRangePowAscentEquiv_apply ha hd x)
    let β : R ≃L[𝕜] R := α.toContinuousLinearEquivOfContinuous (hα_eq ▸ (T.restrict hR).continuous)
    refine isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent.mpr
      ⟨R, K, Submodule.isTopCompl_iff_isCompl_isClosed.mpr ⟨hcompl.symm, hR_closed, hK_closed⟩,
        hR, hK, ⟨⟨T.restrict hR, (β.symm : R →L[𝕜] R),
          by ext x; change (T.restrict hR (β.symm x) : X) = x
             rw [← hα_eq]; exact congrArg Subtype.val (β.apply_symm_apply x),
          by ext x; change (β.symm (T.restrict hR x) : X) = x
             rw [← hα_eq]; exact congrArg Subtype.val (β.symm_apply_apply x)⟩, rfl⟩,
        ⟨d, by ext x; change (((T.restrict hK) ^ d) x : X) = 0
               rw [coe_pow_restrict_apply hK d x, pow_apply_eq_toLinearMap_pow]
               exact LinearMap.mem_ker.mp x.property⟩⟩

/-- On a Banach space $X$, $T \in \mathcal{B}(X)$ is Drazin invertible iff its underlying linear map
has finite ascent and finite descent. -/
theorem isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent {T : X →L[𝕜] X} :
    IsDrazinInvertible T ↔
      Module.End.HasFiniteAscent T.toLinearMap ∧ Module.End.HasFiniteDescent T.toLinearMap :=
  isDrazinInvertible_iff_toLinearMap.trans
    Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent

/-- **Spectral non-accumulation at $0$**: if $T \in \mathcal{B}(X)$ is generalized Drazin
invertible on a Banach space $X$, then $c I - T$ is invertible for all small $c \ne 0$. -/
theorem IsGeneralizedDrazinInvertible.exists_isUnit_smul_sub {T : X →L[𝕜] X}
    (hT : T.IsGeneralizedDrazinInvertible) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : 𝕜, 0 < ‖c‖ → ‖c‖ < ε → IsUnit (c • (1 : X →L[𝕜] X) - T) := by
  obtain ⟨M, N, hMN, hM, hN, hunit, hqn⟩ := hT
  have : CompleteSpace M := hMN.isClosed.completeSpace_coe
  have : CompleteSpace N := hMN.isClosed'.completeSpace_coe
  let u := hunit.unit; have hu : (u : M →L[𝕜] M) = T.restrict hM := hunit.unit_spec
  refine ⟨(‖(↑u⁻¹ : M →L[𝕜] M)‖ + 1)⁻¹, by positivity, fun c hc0 hcε ↦ ?_⟩
  have hnorm_lt : ‖c • (↑u⁻¹ : M →L[𝕜] M)‖ < 1 := by
    rw [norm_smul]
    have hpos : (0 : ℝ) < ‖(↑u⁻¹ : M →L[𝕜] M)‖ + 1 := by positivity
    exact ((mul_lt_mul_of_pos_right hcε hpos).trans_le' (by gcongr; linarith)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  have hunitM : IsUnit (c • (1 : M →L[𝕜] M) - T.restrict hM) := by
    have h1 := isUnit_one_sub_of_gelfandRadius_lt_one ((gelfandRadius_le_norm _).trans_lt hnorm_lt)
    rw [show c • (1 : M →L[𝕜] M) - T.restrict hM =
      -(T.restrict hM * (1 - c • (↑u⁻¹ : M →L[𝕜] M))) by
      rw [mul_sub, mul_one, mul_smul_comm, ← hu, u.mul_inv, neg_sub]]
    exact (hunit.mul h1).neg
  have hunitN : IsUnit (c • (1 : N →L[𝕜] N) - T.restrict hN) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hqn.isUnit_smul_sub (norm_pos_iff.mp hc0)
  exact isUnit_of_isTopCompl_restrict hMN
    (hM := fun x hx ↦ M.sub_mem (M.smul_mem c hx) (hM x hx))
    (hN := fun x hx ↦ N.sub_mem (N.smul_mem c hx) (hN x hx)) hunitM hunitN

/-- If $T \in \mathcal{B}(X)$ is generalized Drazin invertible on a Banach space $X$, then $c I - T$
is injective for all sufficiently small nonzero scalars $c$. -/
theorem IsGeneralizedDrazinInvertible.exists_injective_smul_sub {T : X →L[𝕜] X}
    (hT : T.IsGeneralizedDrazinInvertible) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ c : 𝕜, 0 < ‖c‖ → ‖c‖ < ε → Function.Injective (c • (1 : X →L[𝕜] X) - T) := by
  obtain ⟨ε, hε, hunit⟩ := hT.exists_isUnit_smul_sub
  refine ⟨ε, hε, fun c hc0 hcε ↦ ?_⟩
  obtain ⟨u, hu⟩ := hunit c hc0 hcε
  exact Function.LeftInverse.injective (g := (↑u⁻¹ : X →L[𝕜] X)) fun z ↦ by
    rw [← hu, ← _root_.mul_apply_eq_comp, u.inv_mul]; rfl

end BanachBridge

/-! ### 3. Canonical subspaces $\mathcal{H}_0(T)$, $\mathcal{K}(T)$, $\mathcal{N}^\infty(T)$,
$\mathcal{R}^\infty(T)$ -/

section CanonicalSubspaces

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The *quasinilpotent part* $\mathcal{H}_0(T)$ of $T \in \mathcal{B}(X)$, consisting of all
$x \in X$ such that $\|T^n x\|^{1/n} \to 0$ as $n \to \infty$. -/
def quasinilpotentPart (T : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := {x : X | Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  add_mem' := fun {x y} hx hy ↦ by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((Real.continuous_const_rpow (by norm_num)).tendsto' 0 1
        (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ (by simpa using h2.mul (hx.max hy))
    filter_upwards [eventually_ne_atTop 0] with n _
    rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr; rw [map_add]; linarith [norm_add_le ((T ^ n) x) ((T ^ n) y),
      le_max_left ‖(T ^ n) x‖ ‖(T ^ n) y‖, le_max_right ‖(T ^ n) x‖ ‖(T ^ n) y‖]
  smul_mem' := fun c {x} hx ↦ by
    by_cases hc : c = 0
    · subst hc; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
    · have hc1 : Tendsto (fun n : ℕ ↦ ‖c‖ ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa [Function.comp_def] using ((Real.continuous_const_rpow
          (norm_pos_iff.mpr hc).ne').tendsto' 0 1 (Real.rpow_zero _)).comp
            tendsto_inv_atTop_nhds_zero_nat
      refine (by simpa using hc1.mul hx :
        Tendsto (fun n : ℕ ↦ ‖c‖ ^ (n : ℝ)⁻¹ * ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0)).congr'
        (.of_forall fun n ↦ by
          dsimp only; rw [map_smul, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

@[simp, grind =] theorem mem_quasinilpotentPart_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ T.quasinilpotentPart ↔ Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := Iff.rfl

private lemma rpow_le_rpow_of_nonneg_le_one {a p q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 < p) (hpq : p ≤ q) : a ^ q ≤ a ^ p := by
  rcases ha0.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos ha1 hpq

/-- The quasinilpotent part satisfies $T^{-1}(\mathcal{H}_0(T)) = \mathcal{H}_0(T)$. -/
theorem comap_quasinilpotentPart (T : X →L[𝕜] X) :
    T.quasinilpotentPart.comap T.toLinearMap = T.quasinilpotentPart := by
  ext x; simp only [Submodule.mem_comap, coe_coe, mem_quasinilpotentPart_iff]
  simp_rw [show ∀ n : ℕ, (T ^ n) (T x) = (T ^ (n + 1)) x from
    fun n ↦ by rw [pow_succ, _root_.mul_apply_eq_comp]]
  constructor
  · intro hTx; rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
      (by simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using
        ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2⁻¹)).tendsto 0).comp hTx)
    filter_upwards [hTx.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n hle hn1
    have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    rw [show ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) by field_simp,
      Real.rpow_mul (norm_nonneg _)]
    exact rpow_le_rpow_of_nonneg_le_one (by positivity) hle (by positivity)
      ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  · intro hx; have hx' := (tendsto_add_atTop_iff_nat 1).mpr hx
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hx'
    filter_upwards [hx'.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n hle hn1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [show (n : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) by field_simp,
      Real.rpow_mul (norm_nonneg _)]
    simpa using rpow_le_rpow_of_nonneg_le_one (by positivity) hle zero_lt_one
      ((le_div_iff₀ hn0).mpr (by linarith))

/-- The quasinilpotent part $\mathcal{H}_0(T)$ is $T$-invariant. -/
theorem mapsTo_quasinilpotentPart (T : X →L[𝕜] X) :
    Set.MapsTo T T.quasinilpotentPart T.quasinilpotentPart := fun _ hx ↦
  (SetLike.ext_iff.mp (comap_quasinilpotentPart T) _).mpr hx

/-- The *analytic core* $\mathcal{K}(T)$ of $T \in \mathcal{B}(X)$: vectors $x \in X$ admitting a
backward $T$-orbit $(u_n)_{n \ge 0}$ with $u_0 = x$, $T u_{n+1} = u_n$, and
$\|u_n\| \le c^n \|x\|$ for some $c > 0$. -/
def analyticCore (T : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := {x : X | ∃ (u : ℕ → X) (c : ℝ), 0 < c ∧ u 0 = x ∧
    (∀ n, T (u (n + 1)) = u n) ∧ (∀ n, ‖u n‖ ≤ c ^ n * ‖x‖)}
  zero_mem' := ⟨fun _ ↦ 0, 1, zero_lt_one, rfl, fun _ ↦ map_zero T, fun _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨u, c₁, hc₁, hu0, huT, hub⟩ ⟨v, c₂, hc₂, hv0, hvT, hvb⟩
    by_cases hxy : x + y = 0
    · rw [hxy]; exact ⟨fun _ ↦ 0, 1, zero_lt_one, rfl, fun _ ↦ map_zero T, fun _ ↦ by simp⟩
    · set K : ℝ := max 1 ((‖x‖ + ‖y‖) / ‖x + y‖)
      refine ⟨fun n ↦ u n + v n, K * max c₁ c₂, by positivity, by simp [hu0, hv0],
        fun n ↦ by simp [map_add, huT, hvT], fun n ↦ ?_⟩
      cases n with
      | zero => simp [hu0, hv0]
      | succ n =>
        have hKmul : ‖x‖ + ‖y‖ ≤ K ^ (n + 1) * ‖x + y‖ :=
          (div_le_iff₀ (norm_pos_iff.mpr hxy)).mp ((le_max_right _ _).trans
            (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero n)))
        rw [mul_pow, mul_comm (K ^ _), mul_assoc]
        exact (norm_add_le _ _).trans <| (add_le_add (hub _) (hvb _)).trans <|
          ((by rw [mul_add]; gcongr; exacts [le_max_left _ _, le_max_right _ _] :
            c₁ ^ (n + 1) * ‖x‖ + c₂ ^ (n + 1) * ‖y‖ ≤ (max c₁ c₂) ^ (n + 1) * (‖x‖ + ‖y‖)).trans
            (by gcongr))
  smul_mem' := by
    rintro a x ⟨u, c, hc, hu0, huT, hub⟩
    refine ⟨fun n ↦ a • u n, c, hc, by simp [hu0], fun n ↦ by simp [map_smul, huT], fun n ↦ ?_⟩
    rw [norm_smul, norm_smul, ← mul_assoc, mul_comm (c ^ n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hub n) (norm_nonneg _)

@[simp, grind =] theorem mem_analyticCore_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ T.analyticCore ↔
      ∃ (u : ℕ → X) (c : ℝ), 0 < c ∧ u 0 = x ∧
        (∀ n, T (u (n + 1)) = u n) ∧ (∀ n, ‖u n‖ ≤ c ^ n * ‖x‖) := Iff.rfl

/-- Equivalent formulation of `ContinuousLinearMap.analyticCore` with an arbitrary prefactor
$C \ge 0$ in place of $\|x\|$. -/
theorem mem_analyticCore_iff_exists_const {T : X →L[𝕜] X} {x : X} :
    x ∈ T.analyticCore ↔
      ∃ (u : ℕ → X) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧ u 0 = x ∧
        (∀ n, T (u (n + 1)) = u n) ∧ (∀ n, ‖u n‖ ≤ C * c ^ n) := by
  constructor
  · rintro ⟨u, c, hc, hu0, huT, hub⟩
    exact ⟨u, ‖x‖, c, norm_nonneg _, hc, hu0, huT, fun n ↦ by simpa [mul_comm] using hub n⟩
  · rintro ⟨u, C, c, hC, hc, hu0, huT, hub⟩
    by_cases hx : x = 0
    · rw [hx]; exact T.analyticCore.zero_mem
    · set K : ℝ := max 1 (C / ‖x‖)
      refine ⟨u, K * c, by positivity, hu0, huT, fun n ↦ ?_⟩
      cases n with
      | zero => simp [hu0]
      | succ n =>
        have hCK : C ≤ K ^ (n + 1) * ‖x‖ := (div_le_iff₀ (norm_pos_iff.mpr hx)).mp
          ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero n)))
        rw [mul_pow, mul_right_comm]
        exact (hub (n + 1)).trans (mul_le_mul_of_nonneg_right hCK (by positivity))

/-- The analytic core $\mathcal{K}(T)$ is $T$-invariant. -/
theorem mapsTo_analyticCore (T : X →L[𝕜] X) : Set.MapsTo T T.analyticCore T.analyticCore := by
  rintro x ⟨u, c, hc, hu0, huT, hub⟩
  refine mem_analyticCore_iff_exists_const.mpr
    ⟨fun n ↦ match n with | 0 => T x | n + 1 => u n,
      max ‖T x‖ ‖x‖, max c 1, by positivity, by positivity, rfl,
      fun n ↦ by cases n with | zero => simp [hu0] | succ n => exact huT n, fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_comm (max ‖T x‖ ‖x‖)]
    exact (hub n).trans <| mul_le_mul ((pow_le_pow_left₀ hc.le (le_max_left c 1) n).trans
      (pow_le_pow_right₀ (le_max_right c 1) (Nat.le_succ n))) (le_max_right _ _)
      (norm_nonneg _) (by positivity)

/-- The analytic core satisfies $T(\mathcal{K}(T)) = \mathcal{K}(T)$. -/
theorem map_analyticCore (T : X →L[𝕜] X) : T.analyticCore.map T.toLinearMap = T.analyticCore := by
  refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact T.mapsTo_analyticCore hx) ?_
  rintro x ⟨u, c, hc, hu0, huT, hub⟩
  refine ⟨u 1, mem_analyticCore_iff_exists_const.mpr ⟨fun n ↦ u (n + 1), c * ‖x‖, c, by positivity,
    hc, rfl, fun n ↦ huT (n + 1), fun n ↦ by
      simpa [pow_succ', mul_assoc, mul_comm ‖x‖] using hub (n + 1)⟩, by simpa [hu0] using huT 0⟩

/-- The *hyperkernel* $\mathcal{N}^\infty(T) = \bigcup_{n \ge 0} \ker(T^n)$. -/
def hyperkernel (T : X →L[𝕜] X) : Submodule 𝕜 X := ⨆ n : ℕ, LinearMap.ker (T.toLinearMap ^ n)

theorem hyperkernel_def (T : X →L[𝕜] X) :
    T.hyperkernel = ⨆ n : ℕ, LinearMap.ker (T.toLinearMap ^ n) := rfl

@[simp, grind =] theorem mem_hyperkernel_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ T.hyperkernel ↔ ∃ n : ℕ, (T ^ n) x = 0 := by
  have hmono : Monotone (fun n : ℕ ↦ LinearMap.ker (T.toLinearMap ^ n)) := by
    simpa only [← LinearMap.iterateKer_coe] using T.toLinearMap.iterateKer.monotone
  rw [hyperkernel_def, Submodule.mem_iSup_of_directed _ hmono.directed_le]
  exact exists_congr fun n ↦ by rw [LinearMap.mem_ker, pow_apply_eq_toLinearMap_pow]

/-- The hyperkernel satisfies $T^{-1}(\mathcal{N}^\infty(T)) = \mathcal{N}^\infty(T)$. -/
theorem comap_hyperkernel (T : X →L[𝕜] X) :
    T.hyperkernel.comap T.toLinearMap = T.hyperkernel := by
  ext x; simp only [Submodule.mem_comap, coe_coe, mem_hyperkernel_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [pow_succ, _root_.mul_apply_eq_comp]⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by
      rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp, hn,
        map_zero]⟩⟩

/-- The hyperkernel $\mathcal{N}^\infty(T)$ is $T$-invariant. -/
theorem mapsTo_hyperkernel (T : X →L[𝕜] X) : Set.MapsTo T T.hyperkernel T.hyperkernel := fun _ hx ↦
  (SetLike.ext_iff.mp (comap_hyperkernel T) _).mpr hx

/-- Every vector in $\mathcal{N}^\infty(T)$ lies in $\mathcal{H}_0(T)$. -/
theorem hyperkernel_le_quasinilpotentPart (T : X →L[𝕜] X) :
    T.hyperkernel ≤ T.quasinilpotentPart := by
  intro x hx; obtain ⟨k, hk⟩ := mem_hyperkernel_iff.mp hx
  refine mem_quasinilpotentPart_iff.mpr <| tendsto_eventually_zero_rpow_inv_nat ?_
  filter_upwards [eventually_ge_atTop k] with n hnk
  rw [← Nat.sub_add_cancel hnk, pow_add, _root_.mul_apply_eq_comp, hk, map_zero, norm_zero]

/-- The *hyperrange* $\mathcal{R}^\infty(T) = \bigcap_{n \ge 0} \mathrm{im}(T^n)$. -/
def hyperrange (T : X →L[𝕜] X) : Submodule 𝕜 X := ⨅ n : ℕ, LinearMap.range (T.toLinearMap ^ n)

theorem hyperrange_def (T : X →L[𝕜] X) :
    T.hyperrange = ⨅ n : ℕ, LinearMap.range (T.toLinearMap ^ n) := rfl

@[simp, grind =] theorem mem_hyperrange_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ T.hyperrange ↔ ∀ n : ℕ, ∃ y : X, (T ^ n) y = x := by
  rw [hyperrange_def, Submodule.mem_iInf]
  exact forall_congr' fun n ↦ by
    rw [LinearMap.mem_range]; exact exists_congr fun y ↦ by rw [pow_apply_eq_toLinearMap_pow]

/-- The hyperrange $\mathcal{R}^\infty(T)$ is $T$-invariant. -/
theorem mapsTo_hyperrange (T : X →L[𝕜] X) : Set.MapsTo T T.hyperrange T.hyperrange := by
  intro x hx; rw [SetLike.mem_coe, mem_hyperrange_iff] at hx ⊢
  exact fun n ↦ let ⟨y, hy⟩ := hx n; ⟨T y, by
    rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp, hy]⟩

/-- The analytic core $\mathcal{K}(T)$ is contained in the hyperrange $\mathcal{R}^\infty(T)$. -/
theorem analyticCore_le_hyperrange (T : X →L[𝕜] X) : T.analyticCore ≤ T.hyperrange := by
  rintro x ⟨u, _, _, hu0, huT, _⟩
  refine mem_hyperrange_iff.mpr fun n ↦ ⟨u n, ?_⟩
  induction n with
  | zero => exact hu0
  | succ n ih => rw [pow_succ, _root_.mul_apply_eq_comp, huT n, ih]

end CanonicalSubspaces

section QuasinilpotentPartTop
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If $T \in \mathcal{B}(X)$ is quasinilpotent, then $\mathcal{H}_0(T) = \top$. -/
theorem quasinilpotentPart_eq_top_of_isQuasinilpotent {T : X →L[𝕜] X} (hT : IsQuasinilpotent T) :
    T.quasinilpotentPart = ⊤ := eq_top_iff.mpr fun x _ ↦ hT.tendsto_norm_pow_apply_rpow x
end QuasinilpotentPartTop

end ContinuousLinearMap

/-! ### 4. Commuting projection onto a divisible invariant subspace -/

namespace Module.End

section ZornComplement
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Commuting projection onto a polynomial-divisible invariant subspace**: if $N \le V$ is a
$T$-invariant subspace of a $K$-vector space $V$ on which $p(T)$ acts surjectively for every
nonzero $p \in K[X]$, then $N$ is the range of an idempotent endomorphism $P$ commuting with $T$. -/
theorem exists_commuting_proj_of_aeval_surjective {T : Module.End K V} {N : Submodule K V}
    (hN : ∀ x ∈ N, T x ∈ N)
    (hsurj : ∀ p : K[X], p ≠ 0 → ∀ y ∈ N, ∃ z ∈ N, Polynomial.aeval T p z = y) :
    ∃ P : Module.End K V, P * P = P ∧ LinearMap.range P = N ∧ Commute P T := by
  let N_T : Submodule K[X] (Module.AEval' T) := Module.AEval.mapSubmodule K V T ⟨N, hN⟩
  have hbaer : Module.Baer K[X] N_T := fun I g ↦ by
    let p : K[X] := Submodule.IsPrincipal.generator I
    have hp_span : I = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    by_cases hp0 : p = 0
    · refine ⟨0, fun q hq ↦ ?_⟩
      have hsub : (⟨q, hq⟩ : I) = 0 := Subtype.ext <| by
        simpa [hp_span, hp0, Ideal.span_singleton_zero] using hq
      simp [hsub]
    · have hpI : p ∈ I := Submodule.IsPrincipal.generator_mem I
      obtain ⟨z, hzN, hz_eq⟩ := hsurj p hp0 _
        ((Module.AEval.mem_mapSubmodule_apply K V T).mp (g ⟨p, hpI⟩).property)
      let z_T : N_T :=
        ⟨Module.AEval.of K V T z, (Module.AEval.mem_mapSubmodule_apply K V T).mpr hzN⟩
      have hpz : p • z_T = g ⟨p, hpI⟩ := Subtype.ext <| (Module.AEval.of K V T).symm.injective
        (by simpa [z_T, Module.AEval.of_symm_smul] using hz_eq)
      refine ⟨LinearMap.toSpanSingleton K[X] N_T z_T, fun q hq ↦ ?_⟩
      rw [hp_span, Ideal.mem_span_singleton] at hq; obtain ⟨r, rfl⟩ := hq
      have hsub : (⟨p * r, hq⟩ : I) = r • ⟨p, hpI⟩ := Subtype.ext (by simp [mul_comm])
      rw [hsub, LinearMap.map_smul, ← hpz, LinearMap.toSpanSingleton_apply, mul_comm, mul_smul]
  obtain ⟨π, hπ⟩ := hbaer.extension_property N_T.subtype Subtype.val_injective LinearMap.id
  have hπ_idem : ∀ x : N_T, π (x : Module.AEval' T) = x := fun x ↦
    congrArg (fun f : N_T →ₗ[K[X]] N_T ↦ f x) hπ
  let e : V ≃ₗ[K] Module.AEval' T := Module.AEval.of K V T
  let P : Module.End K V :=
    (e.symm.toLinearMap.comp ((N_T.subtype.comp π).restrictScalars K)).comp e.toLinearMap
  have hP_apply : ∀ x : V, P x = e.symm (π (e x) : Module.AEval' T) := fun _ ↦ rfl
  refine ⟨P, by ext x; rw [_root_.mul_apply_eq_comp, hP_apply, hP_apply, e.apply_symm_apply,
      hπ_idem], ?_, ?_⟩
  · ext x
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (Module.AEval.mem_mapSubmodule_apply K V T).mp (π (e y)).property,
      fun hx ↦ ⟨x, ?_⟩⟩
    let x_T : N_T := ⟨e x, (Module.AEval.mem_mapSubmodule_apply K V T).mpr hx⟩
    change e.symm (π (x_T : Module.AEval' T) : Module.AEval' T) = x
    rw [hπ_idem x_T, e.symm_apply_apply]
  · ext x
    rw [_root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, hP_apply, hP_apply,
      show e (T x) = (X : K[X]) • e x from (Module.AEval.X_smul_of T x).symm, map_smul]
    exact Module.AEval.of_symm_X_smul T (π (e x) : Module.AEval' T)

/-- **Invariant complement of a polynomial-divisible invariant subspace**: under the hypotheses of
`Module.End.exists_commuting_proj_of_aeval_surjective`, there is a $T$-invariant complement $M$ of
$N$. -/
theorem exists_invariant_isCompl_of_aeval_surjective {T : Module.End K V} {N : Submodule K V}
    (hN : ∀ x ∈ N, T x ∈ N)
    (hsurj : ∀ p : K[X], p ≠ 0 → ∀ y ∈ N, ∃ z ∈ N, Polynomial.aeval T p z = y) :
    ∃ M : Submodule K V, (∀ x ∈ M, T x ∈ M) ∧ IsCompl M N := by
  obtain ⟨P, hP_idem, hP_range, hPT⟩ := exists_commuting_proj_of_aeval_surjective hN hsurj
  refine ⟨LinearMap.ker P, fun x hx ↦ ?_,
    (hP_range ▸ LinearMap.IsIdempotentElem.isCompl hP_idem).symm⟩
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← _root_.mul_apply_eq_comp, hPT.eq, _root_.mul_apply_eq_comp, hx, map_zero]

end ZornComplement

end Module.End

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

namespace ContinuousLinearMap

section Witnesses

/-- The identity operator on `ℂ` is not quasinilpotent. -/
theorem not_isQuasinilpotent_one_complex : ¬ IsQuasinilpotent (1 : ℂ →L[ℂ] ℂ) := by
  rw [isQuasinilpotent_iff, gelfandRadius_one]; exact one_ne_zero

/-- The identity operator on `ℂ` is generalized Drazin invertible. -/
theorem isGeneralizedDrazinInvertible_one_complex :
    (1 : ℂ →L[ℂ] ℂ).IsGeneralizedDrazinInvertible :=
  isDrazinInvertible_one.isGeneralizedDrazinInvertible

/-- The analytic core of `1 : ℂ →L[ℂ] ℂ` is `⊤`. -/
theorem analyticCore_one_complex : (1 : ℂ →L[ℂ] ℂ).analyticCore = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ ⟨fun _ ↦ x, 1, zero_lt_one, rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩

/-- The quasinilpotent part of `1 : ℂ →L[ℂ] ℂ` is `⊥`. -/
theorem quasinilpotentPart_one_complex : (1 : ℂ →L[ℂ] ℂ).quasinilpotentPart = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hx0
  exact one_ne_zero (tendsto_nhds_unique
    (by simpa using tendsto_const_rpow_inv_nat (norm_pos_iff.mpr hx0)) hx)

/-- The zero operator on `ℂ` is quasinilpotent. -/
theorem isQuasinilpotent_zero_complex : IsQuasinilpotent (0 : ℂ →L[ℂ] ℂ) := isQuasinilpotent_zero

/-- The zero operator on `ℂ` is generalized Drazin invertible. -/
theorem isGeneralizedDrazinInvertible_zero_complex :
    (0 : ℂ →L[ℂ] ℂ).IsGeneralizedDrazinInvertible :=
  isDrazinInvertible_zero.isGeneralizedDrazinInvertible

/-- The analytic core of `0 : ℂ →L[ℂ] ℂ` is `⊥`. -/
theorem analyticCore_zero_complex : (0 : ℂ →L[ℂ] ℂ).analyticCore = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨_, _, _, hu0, huT, _⟩
  rw [Submodule.mem_bot, ← hu0, ← huT 0, zero_apply]

/-- The quasinilpotent part of `0 : ℂ →L[ℂ] ℂ` is `⊤`. -/
theorem quasinilpotentPart_zero_complex : (0 : ℂ →L[ℂ] ℂ).quasinilpotentPart = ⊤ :=
  quasinilpotentPart_eq_top_of_isQuasinilpotent isQuasinilpotent_zero

/-- The nilpotent shear operator `(x, y) ↦ (y, 0)` on `ℂ × ℂ`. -/
noncomputable def complexShear : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (inl ℂ ℂ ℂ).comp (snd ℂ ℂ ℂ)

theorem complexShear_def : complexShear = (inl ℂ ℂ ℂ).comp (snd ℂ ℂ ℂ) := rfl

@[simp, grind =] theorem complexShear_apply (p : ℂ × ℂ) : complexShear p = (p.2, 0) := rfl

/-- `ContinuousLinearMap.complexShear` is nonzero. -/
theorem complexShear_ne_zero : complexShear ≠ 0 := fun h ↦ by
  have := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (0, 1)).1) h; norm_num at this

/-- `ContinuousLinearMap.complexShear` is nilpotent of index $2$. -/
theorem isNilpotent_complexShear : IsNilpotent complexShear :=
  ⟨2, by ext <;> simp [sq, _root_.mul_apply_eq_comp]⟩

/-- `ContinuousLinearMap.complexShear` is a nonzero quasinilpotent operator. -/
theorem isQuasinilpotent_complexShear : IsQuasinilpotent complexShear :=
  isNilpotent_complexShear.isQuasinilpotent

/-- `ContinuousLinearMap.complexShear` is generalized Drazin invertible. -/
theorem isGeneralizedDrazinInvertible_complexShear : complexShear.IsGeneralizedDrazinInvertible :=
  isNilpotent_complexShear.isDrazinInvertible.isGeneralizedDrazinInvertible

/-- The diagonal multiplier $f \mapsto (n \mapsto (n + 1)^{-1} f(n))$ on $\mathbb{N} \to_b
\mathbb{C}$, whose eigenvalues $(n + 1)^{-1}$ accumulate at $0$. -/
noncomputable def reciprocalDiag : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
  mul ℂ (ℕ →ᵇ ℂ) <| BoundedContinuousFunction.mkOfBound
    ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹, continuous_of_discreteTopology⟩ 2 fun n m ↦ by
      have hle : ∀ k : ℕ, ‖(((k + 1 : ℕ) : ℂ)⁻¹)‖ ≤ 1 := fun k ↦ by
        rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by norm_cast; omega)
      simpa [dist_eq_norm] using (norm_sub_le (((n + 1 : ℕ) : ℂ)⁻¹) (((m + 1 : ℕ) : ℂ)⁻¹)).trans
        (by linarith [hle n, hle m])

@[simp, grind =] theorem reciprocalDiag_apply (f : ℕ →ᵇ ℂ) (n : ℕ) :
    reciprocalDiag f n = ((n + 1 : ℕ) : ℂ)⁻¹ * f n := rfl

/-- `ContinuousLinearMap.reciprocalDiag` is not generalized Drazin invertible. -/
theorem not_isGeneralizedDrazinInvertible_reciprocalDiag :
    ¬ reciprocalDiag.IsGeneralizedDrazinInvertible := by
  intro hgd
  obtain ⟨ε, hε, hinj⟩ := hgd.exists_injective_smul_sub
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let c : ℂ := ((n + 1 : ℕ) : ℂ)⁻¹
  have hnorm_c : ‖c‖ = ((n : ℝ) + 1)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  let e : ℕ →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun k : ℕ ↦ if k = n then (1 : ℂ) else 0, continuous_of_discreteTopology⟩ 2 fun k m ↦ by
      have hle : ∀ j : ℕ, ‖(if j = n then (1 : ℂ) else 0)‖ ≤ 1 := fun j ↦ by split_ifs <;> simp
      simpa [dist_eq_norm] using (norm_sub_le (if k = n then (1 : ℂ) else 0)
        (if m = n then (1 : ℂ) else 0)).trans (by linarith [hle k, hle m])
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congrArg (fun f : ℕ →ᵇ ℂ ↦ f n) h0
  have hker : (c • (1 : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ)) - reciprocalDiag) e = 0 := by
    ext k; simp only [sub_apply, smul_apply, reciprocalDiag_apply]
    change c * e k - ((k + 1 : ℕ) : ℂ)⁻¹ * e k = 0
    by_cases hkn : k = n
    · subst hkn; simp [c]
    · simp [e, hkn]
  exact he_ne (hinj c (by rw [hnorm_c]; positivity) (by rw [hnorm_c]; simpa [one_div] using hn)
    (hker.trans (map_zero _).symm))

end Witnesses

end ContinuousLinearMap

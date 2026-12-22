/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.WaveFront.CurveCusp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth Classification of Planar $(4, 5)$-Cusps

Complete local normal-form classification of planar curve germs $f : (\mathbb{R}, t_0) \to
\mathbb{R}^2$ of $(4, 5)$-cusp type under smooth ($C^\infty$) $\mathcal{A}$-equivalence,
together with $C^1$ and $C^\infty$ predicates and invariance foundations, proved entirely under
standard Lean axioms (see `PaperLib.Geometry.WaveFront.FiveFourC1` for the full $C^1$
classification `WaveFront.isCusp54C1At_iff` and $C^1$ model witnesses):

1. **Predicates and relative $7$-jet invariant**: `WaveFront.IsCusp54C1At`,
   `WaveFront.IsCusp54At`, `WaveFront.IsCusp54PlusAt`, `WaveFront.IsCusp54MinusAt`, and
   `WaveFront.cusp54JetInvariant`, together with regularity extraction, vanishing velocity, germ
   congruence, smooth/$C^1$ reparametrization invariance, and relative linear and
   reparametrization equivariance of `cusp54JetInvariant`.
2. **Smooth ($C^\infty$) classification**: `WaveFront.isCusp54At_iff`,
   `WaveFront.isCusp54PlusAt_iff`, and `WaveFront.isCusp54MinusAt_iff` characterize smooth
   $\mathcal{A}$-equivalence to $(t^4, t^5)$, $(t^4, t^5 + t^7)$, and $(t^4, t^5 - t^7)$ by
   $f'(t_0) = f''(t_0) = f'''(t_0) = 0$, $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$, and the sign
   ($= 0$, $> 0$, $< 0$) of the relative $7$-jet invariant `cusp54JetInvariant f t₀`.
3. **Positive and negative smooth witnesses**: model realizations and smooth separation theorems
   (`WaveFront.isCusp54At_cuspModel`, `WaveFront.isCusp54PlusAt_model`,
   `WaveFront.isCusp54MinusAt_model`, `WaveFront.not_isCusp54At_plus_model`,
   `WaveFront.not_isCusp54PlusAt_minus_model`).

## Main declarations

* `WaveFront.IsCusp54C1At`, `WaveFront.IsCusp54At`, `WaveFront.IsCusp54PlusAt`,
  `WaveFront.IsCusp54MinusAt`, `WaveFront.cusp54JetInvariant`.
* `WaveFront.cusp54JetInvariant_linearMap`, `WaveFront.cusp54JetInvariant_comp`.
* `WaveFront.isCusp54At_iff`, `WaveFront.isCusp54PlusAt_iff`, `WaveFront.isCusp54MinusAt_iff`.
* `WaveFront.isCusp54At_cuspModel`, `WaveFront.isCusp54PlusAt_model`,
  `WaveFront.isCusp54MinusAt_model`, `WaveFront.not_isCusp54At_plus_model`,
  `WaveFront.not_isCusp54PlusAt_minus_model`.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology WithLp
open scoped ContDiff Nat

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Predicates, 7-jet invariant, and basic invariance API -/

section Predicates

/-- $C^1$ $(4, 5)$-cusp predicate: $(f, t_0)$ is locally $C^1$ $\mathcal{A}$-equivalent to
$t \mapsto (t^4, t^5)$ at $0$. -/
def IsCusp54C1At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveCrEquivAt 1 f (cuspModel 4 5) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp54C1At`. -/
theorem isCusp54C1At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54C1At f t₀ ↔ IsCurveCrEquivAt 1 f (cuspModel 4 5) t₀ 0 := by rw [IsCusp54C1At]

/-- Existential characterization of `WaveFront.IsCusp54C1At`. -/
theorem isCusp54C1At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54C1At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ 1 σ t₀ ∧ ContDiffAt ℝ 1 σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 4 5 0 ∧ ContDiffAt ℝ 1 Ψ (f t₀) ∧
          ContDiffAt ℝ 1 Ψ.symm (cuspModel 4 5 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 4 5 (σ t) := by
  rw [IsCusp54C1At, isCurveCrEquivAt_iff]

/-- Smooth $(4, 5)$-cusp predicate with vanishing $7$-jet invariant: $(f, t_0)$ is locally
smoothly $\mathcal{A}$-equivalent to $t \mapsto (t^4, t^5)$ at $0$. -/
def IsCusp54At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveAEquivAt f (cuspModel 4 5) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp54At`. -/
theorem isCusp54At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54At f t₀ ↔ IsCurveAEquivAt f (cuspModel 4 5) t₀ 0 := by rw [IsCusp54At]

/-- Existential characterization of `WaveFront.IsCusp54At`. -/
theorem isCusp54At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 4 5 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspModel 4 5 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 4 5 (σ t) := by
  rw [IsCusp54At, isCurveAEquivAt_iff]

/-- Positive smooth $(4, 5)$-cusp predicate: $(f, t_0)$ is locally smoothly
$\mathcal{A}$-equivalent to $t \mapsto (t^4, t^5 + t^7)$ at $0$. -/
def IsCusp54PlusAt (f : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  IsCurveAEquivAt f cuspFiveFourPlusModel t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp54PlusAt`. -/
theorem isCusp54PlusAt_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54PlusAt f t₀ ↔ IsCurveAEquivAt f cuspFiveFourPlusModel t₀ 0 := by rw [IsCusp54PlusAt]

/-- Existential characterization of `WaveFront.IsCusp54PlusAt`. -/
theorem isCusp54PlusAt_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54PlusAt f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspFiveFourPlusModel 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspFiveFourPlusModel 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspFiveFourPlusModel (σ t) := by
  rw [IsCusp54PlusAt, isCurveAEquivAt_iff]

/-- Negative smooth $(4, 5)$-cusp predicate: $(f, t_0)$ is locally smoothly
$\mathcal{A}$-equivalent to $t \mapsto (t^4, t^5 - t^7)$ at $0$. -/
def IsCusp54MinusAt (f : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  IsCurveAEquivAt f cuspFiveFourMinusModel t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp54MinusAt`. -/
theorem isCusp54MinusAt_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54MinusAt f t₀ ↔ IsCurveAEquivAt f cuspFiveFourMinusModel t₀ 0 := by
  rw [IsCusp54MinusAt]

/-- Existential characterization of `WaveFront.IsCusp54MinusAt`. -/
theorem isCusp54MinusAt_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp54MinusAt f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspFiveFourMinusModel 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspFiveFourMinusModel 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspFiveFourMinusModel (σ t) := by
  rw [IsCusp54MinusAt, isCurveAEquivAt_iff]

/-- Relative $7$-jet invariant separating the three smooth $\mathcal{A}$-equivalence classes
$(t^4, t^5)$, $(t^4, t^5 + t^7)$, and $(t^4, t^5 - t^7)$ of planar $(4, 5)$-cusps:
$$-77 \det(f^{(4)}, f^{(6)})^2 + 105 \det(f^{(4)}, f^{(5)}) \det(f^{(5)}, f^{(6)})
  + 60 \det(f^{(4)}, f^{(5)}) \det(f^{(4)}, f^{(7)}).$$ -/
def cusp54JetInvariant (f : ℝ → ℝ²) (t₀ : ℝ) : ℝ :=
  -77 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 6 f t₀) ^ 2 +
    105 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
      curveDet2 (iteratedDeriv 5 f t₀) (iteratedDeriv 6 f t₀) +
    60 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
      curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 7 f t₀)

/-- Definitional unfolding of `WaveFront.cusp54JetInvariant`. -/
theorem cusp54JetInvariant_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    cusp54JetInvariant f t₀ =
      -77 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 6 f t₀) ^ 2 +
        105 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
          curveDet2 (iteratedDeriv 5 f t₀) (iteratedDeriv 6 f t₀) +
        60 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
          curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 7 f t₀) := by rw [cusp54JetInvariant]

/-- Evaluation of `WaveFront.cusp54JetInvariant`. -/
theorem cusp54JetInvariant_apply (f : ℝ → ℝ²) (t₀ : ℝ) :
    cusp54JetInvariant f t₀ =
      -77 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 6 f t₀) ^ 2 +
        105 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
          curveDet2 (iteratedDeriv 5 f t₀) (iteratedDeriv 6 f t₀) +
        60 * curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) *
          curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 7 f t₀) :=
  cusp54JetInvariant_def f t₀

private lemma toLp_fin2_eq_smul {E : Type*} (a b : E → ℝ) : (fun q ↦ toLp 2 ![a q, b q]) =
    fun q ↦ a q • toLp 2 ![(1 : ℝ), 0] + b q • toLp 2 ![(0 : ℝ), 1] := by
  ext q i; fin_cases i <;> simp

private def gModel (ε : ℝ) : ℝ → ℝ² := fun t ↦ toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7]

private lemma gModel_zero_eq : gModel 0 = cuspModel 4 5 := by funext t; simp [gModel, cuspModel_def]

private lemma gModel_one_eq : gModel 1 = cuspFiveFourPlusModel := by
  funext t; simp [gModel, cuspFiveFourPlusModel_def]

private lemma gModel_neg_one_eq : gModel (-1) = cuspFiveFourMinusModel := by
  funext t; simp [gModel, cuspFiveFourMinusModel_def, sub_eq_add_neg]

private lemma contDiff_gModel (ε : ℝ) : ContDiff ℝ ∞ (gModel ε) := by
  rw [show gModel ε = fun t ↦ toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7] from rfl, toLp_fin2_eq_smul]
  exact ((contDiff_id.pow 4).smul contDiff_const).add
    (((contDiff_id.pow 5).add (contDiff_const.mul (contDiff_id.pow 7))).smul contDiff_const)

private lemma hasDerivAt_gModel_zero (ε : ℝ) : HasDerivAt (gModel ε) 0 0 := by
  have hd (n : ℕ) (hn : 2 ≤ n) : HasDerivAt (fun t : ℝ ↦ t ^ n) 0 0 := by
    simpa [zero_pow (by omega : n - 1 ≠ 0)] using hasDerivAt_pow n (0 : ℝ)
  rw [show gModel ε = fun t ↦ toLp 2 ![t ^ 4, t ^ 5 + ε * t ^ 7] from rfl, toLp_fin2_eq_smul]
  simpa using ((hd 4 (by decide)).smul_const (toLp 2 ![(1 : ℝ), 0])).fun_add
    (((hd 5 (by decide)).fun_add ((hd 7 (by decide)).const_mul ε)).smul_const _)

private lemma deriv_eq_zero_of_isCurveCrEquivAt_one_gModel (ε : ℝ) {f : ℝ → ℝ²} {t₀ : ℝ}
    (h : IsCurveCrEquivAt 1 f (gModel ε) t₀ 0) : deriv f t₀ = 0 := by
  by_contra hne
  obtain ⟨σ, _, L, _, hσt, hσ, _, _, _, _, _, _, hΨ', heq⟩ := h.exists_diffeo_data le_rfl
  have hd := ((hΨ'.comp_hasDerivAt t₀
    (differentiableAt_of_deriv_ne_zero hne).hasDerivAt).congr_of_eventuallyEq
    (heq.mono fun _ h ↦ h.symm)).unique ((hσt ▸ hasDerivAt_gModel_zero ε).scomp t₀
    (hσ.differentiableAt one_ne_zero).hasDerivAt)
  rw [smul_zero] at hd; exact hne (L.map_eq_zero_iff.mp hd)

/-- A continuous $C^1$ $(4, 5)$-cusp germ at $t_0$ is $C^1$ at $t_0$. -/
theorem IsCusp54C1At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp54C1At f t₀) : ContDiffAt ℝ 1 f t₀ :=
  h.contDiffAt_left hf ((contDiff_cuspModel 4 5).contDiffAt.of_le (by simp))

/-- Velocity vanishes at a $C^1$ $(4, 5)$-cusp point. -/
theorem IsCusp54C1At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54C1At f t₀) :
    deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveCrEquivAt_one_gModel 0 (by simpa [IsCusp54C1At, gModel_zero_eq] using h)

/-- Local congruence of `WaveFront.IsCusp54C1At`. -/
theorem IsCusp54C1At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp54C1At f t₀) : IsCusp54C1At f' t₀ := h.congr_left hff'

/-- Local $C^1$ reparametrization invariance of `WaveFront.IsCusp54C1At`. -/
theorem IsCusp54C1At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ 1 σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCusp54C1At (f ∘ σ) t₀ ↔ IsCusp54C1At f (σ t₀) :=
  IsCurveCrEquivAt.comp_reparam_iff le_rfl hσ hσ'

/-- A continuous smooth $(4, 5)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp54At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp54At f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf (contDiff_cuspModel 4 5).contDiffAt

/-- Velocity vanishes at a smooth $(4, 5)$-cusp point. -/
theorem IsCusp54At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54At f t₀) : deriv f t₀ = 0 :=
  IsCusp54C1At.deriv_eq_zero h.isCurveCrEquivAt_one

/-- Local congruence of `WaveFront.IsCusp54At`. -/
theorem IsCusp54At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp54At f t₀) : IsCusp54At f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp54At`. -/
theorem IsCusp54At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCusp54At (f ∘ σ) t₀ ↔ IsCusp54At f (σ t₀) := IsCurveAEquivAt.comp_reparam_iff hσ hσ'

/-- Smooth $(4, 5)$-cusp equivalence implies $C^1$ $(4, 5)$-cusp equivalence. -/
theorem IsCusp54At.isCusp54C1At {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54At f t₀) :
    IsCusp54C1At f t₀ := h.isCurveCrEquivAt_one

/-- A continuous positive smooth $(4, 5)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp54PlusAt.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp54PlusAt f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf contDiff_cuspFiveFourPlusModel.contDiffAt

/-- Velocity vanishes at a positive smooth $(4, 5)$-cusp point. -/
theorem IsCusp54PlusAt.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54PlusAt f t₀) :
    deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveCrEquivAt_one_gModel 1
    (by simpa [IsCusp54PlusAt, gModel_one_eq] using h.isCurveCrEquivAt_one)

/-- Local congruence of `WaveFront.IsCusp54PlusAt`. -/
theorem IsCusp54PlusAt.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp54PlusAt f t₀) : IsCusp54PlusAt f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp54PlusAt`. -/
theorem IsCusp54PlusAt.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCusp54PlusAt (f ∘ σ) t₀ ↔ IsCusp54PlusAt f (σ t₀) := IsCurveAEquivAt.comp_reparam_iff hσ hσ'

/-- A continuous negative smooth $(4, 5)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp54MinusAt.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp54MinusAt f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf contDiff_cuspFiveFourMinusModel.contDiffAt

/-- Velocity vanishes at a negative smooth $(4, 5)$-cusp point. -/
theorem IsCusp54MinusAt.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp54MinusAt f t₀) :
    deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveCrEquivAt_one_gModel (-1)
    (by simpa [IsCusp54MinusAt, gModel_neg_one_eq] using h.isCurveCrEquivAt_one)

/-- Local congruence of `WaveFront.IsCusp54MinusAt`. -/
theorem IsCusp54MinusAt.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp54MinusAt f t₀) :
    IsCusp54MinusAt f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp54MinusAt`. -/
theorem IsCusp54MinusAt.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCusp54MinusAt (f ∘ σ) t₀ ↔ IsCusp54MinusAt f (σ t₀) :=
  IsCurveAEquivAt.comp_reparam_iff hσ hσ'

end Predicates

/-! ### 2. Relative 7-jet equivariance and smooth necessity -/

section InvariantAndNecessity

private lemma shift_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) :
    ContDiffAt ℝ ∞ (fun t ↦ f (t₀ + t) - f t₀) 0 :=
  ((by simpa using hf : ContDiffAt ℝ ∞ f (t₀ + 0)).comp 0
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

private lemma iteratedDeriv_shift_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t ↦ f (t₀ + t) - f t₀) 0 = iteratedDeriv k f t₀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, show deriv (fun t ↦ f (t₀ + t) -
    f t₀) = deriv (fun t ↦ f (t₀ + t)) from funext fun _ ↦ deriv_sub_const _,
    ← Function.iterate_succ_apply, ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_add]; simp

private lemma contDiffAt_coord {ψ : ℝ → ℝ²} (hψ : ContDiffAt ℝ ∞ ψ 0) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun t ↦ ψ t i) 0 := by
  simpa [Function.comp_def] using (EuclideanSpace.proj i).contDiff.contDiffAt.comp 0 hψ

private lemma iteratedDeriv_coord {ψ : ℝ → ℝ²} (hψ : ContDiffAt ℝ ∞ ψ 0) (i : Fin 2) (k : ℕ) :
    iteratedDeriv k (fun t ↦ ψ t i) 0 = iteratedDeriv k ψ 0 i := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj i).iteratedDeriv_comp_left hψ (by simp : ((k : ℕ) : ℕ∞ω) ≤ ∞)

private lemma iteratedDeriv_coord_eq_tc {ψ : ℝ → ℝ²} (hψ : ContDiffAt ℝ ∞ ψ 0) (i : Fin 2)
    (k : ℕ) : iteratedDeriv k ψ 0 i = (k ! : ℝ) * taylorCoeff (fun t ↦ ψ t i) k := by
  rw [taylorCoeff_apply, ← iteratedDeriv_coord hψ i k,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

private lemma contDiffAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x : E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun q ↦ toLp 2 ![a q, b q]) x := by
  rw [toLp_fin2_eq_smul]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma hasFDerivAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {da db : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) :
    HasFDerivAt (fun q ↦ toLp 2 ![a q, b q])
      (da.smulRight (toLp 2 ![(1 : ℝ), 0]) + db.smulRight (toLp 2 ![(0 : ℝ), 1])) x := by
  rw [toLp_fin2_eq_smul]; exact (ha.smul_const _).add (hb.smul_const _)

private lemma det_equiv_ne_zero (L : ℝ² ≃L[ℝ] ℝ²) : LinearMap.det L.toLinearMap ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := LinearMap.det L.symm.toLinearMap) <| by
    rw [← LinearMap.det_comp, show L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id
      from by ext v; simp, LinearMap.det_id]

private lemma exists_localInverse_of_deriv_ne_zero {σ : ℝ → ℝ}
    (hσ0 : σ 0 = 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ' : deriv σ 0 ≠ 0) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ deriv τ 0 = (deriv σ 0)⁻¹ ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) = s) ∧ (∀ᶠ t in 𝓝 (0 : ℝ), τ (σ t) = t) := by
  let Lσ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ 0) hσ')
  have hσ_da : DifferentiableAt ℝ σ 0 := (hσ.of_le (by simp)).differentiableAt one_ne_zero
  have hσ_fd : HasFDerivAt σ (Lσ : ℝ →L[ℝ] ℝ) 0 := hσ_da.hasDerivAt.hasFDerivAt.congr_fderiv
    (by ext; simp [Lσ, ContinuousLinearEquiv.unitsEquivAut_apply])
  let e := hσ.toOpenPartialHomeomorph σ hσ_fd (by simp)
  have hmem := hσ.mem_toOpenPartialHomeomorph_source hσ_fd (by simp)
  have hsymm : ContDiffAt ℝ ∞ e.symm 0 := by rw [← hσ0]; exact hσ.to_localInverse hσ_fd (by simp)
  have h_left : (e.symm ∘ σ) =ᶠ[𝓝 (0 : ℝ)] id :=
    eventually_of_mem (e.open_source.mem_nhds hmem) fun _ ht ↦ e.left_inv ht
  have hmul : deriv e.symm 0 * deriv σ 0 = 1 := by
    have hd := h_left.deriv_eq; rwa [deriv_id, deriv_comp 0
      (hσ0.symm ▸ (hsymm.of_le (by simp)).differentiableAt one_ne_zero) hσ_da, hσ0] at hd
  exact ⟨e.symm, by simpa [e, hσ0] using e.left_inv hmem, hsymm, eq_inv_of_mul_eq_one_left hmul,
    eventually_of_mem (e.open_target.mem_nhds (by simpa [e, hσ0] using e.map_source hmem))
      fun _ hs ↦ e.right_inv hs, h_left⟩

private lemma taylorCoeff_eq_zero_iff (g : ℝ → ℝ) (k : ℕ) :
    taylorCoeff g k = 0 ↔ iteratedDeriv k g 0 = 0 := by
  rw [taylorCoeff_apply, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
    or_iff_right k.factorial_ne_zero]

private lemma taylorCoeff_congr_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝 (0 : ℝ)] g) (k : ℕ) :
    taylorCoeff f k = taylorCoeff g k := by simp only [taylorCoeff_apply, hfg.iteratedDeriv_eq k]

private lemma taylorCoeff_add_of_infty {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ) :
    taylorCoeff (fun t ↦ f t + g t) k = taylorCoeff f k + taylorCoeff g k :=
  taylorCoeff_add (hf.of_le (by simp)) (hg.of_le (by simp))

private lemma taylorCoeff_comp_of_vanish {γ σ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    {r : ℕ} (hvan : ∀ m < r, taylorCoeff γ m = 0) :
    (∀ k < r, taylorCoeff (fun t ↦ γ (σ t)) k = 0) ∧
      taylorCoeff (fun t ↦ γ (σ t)) r = taylorCoeff γ r * deriv σ 0 ^ r := by
  have hs0 : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [taylorCoeff_comp_eq_sum hγ hσ hσ0 k]; exact Finset.sum_eq_zero fun m hm ↦ by
      rw [hvan m ((Finset.mem_range.mp hm).trans_le hk), zero_mul]
  · rw [taylorCoeff_comp_eq_sum hγ hσ hσ0 r, Finset.sum_eq_single r]
    · simp [seqPow_self hs0 r, iteratedDeriv_one]
    · intro m hm _; rw [hvan m (by have := Finset.mem_range.mp hm; omega), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h

private lemma iteratedDeriv_comp_of_vanish {γ : ℝ → ℝ²} {σ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    {r : ℕ} (hvan : ∀ m < r, iteratedDeriv m γ 0 = 0) :
    (∀ k < r, iteratedDeriv k (γ ∘ σ) 0 = 0) ∧
      iteratedDeriv r (γ ∘ σ) 0 = deriv σ 0 ^ r • iteratedDeriv r γ 0 := by
  have hcomp_cd : ContDiffAt ℝ ∞ (γ ∘ σ) 0 := (hσ0.symm ▸ hγ).comp 0 hσ
  have hcoord (i : Fin 2) := taylorCoeff_comp_of_vanish (contDiffAt_coord hγ i) hσ hσ0 (r := r)
    fun m hm ↦ by rw [taylorCoeff_eq_zero_iff, iteratedDeriv_coord hγ i m, hvan m hm]; rfl
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · ext i; rw [← iteratedDeriv_coord hcomp_cd i k]
    exact (taylorCoeff_eq_zero_iff _ k).mp ((hcoord i).1 k hk)
  · ext i; have h := (hcoord i).2
    rw [taylorCoeff_apply, taylorCoeff_apply, iteratedDeriv_coord hγ i r] at h
    rw [← iteratedDeriv_coord hcomp_cd i r]
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr r.factorial_ne_zero))
      (h.trans (by simp [PiLp.smul_apply]; ring))

private lemma seqMul_trunc {a b : ℕ → ℝ} (ha0 : a 0 = 0) {k m : ℕ}
    (hb : ∀ j < m, b j = 0) (hk : m ≤ k) :
    seqMul a b k = ∑ i ∈ Finset.Ico 1 (k - m + 1), a i * b (k - i) := by
  rw [seqMul_apply]
  refine (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
    (by rw [Finset.mem_Ico] at hi; omega)) fun i hi hnot ↦ ?_).symm
  rw [Finset.mem_range] at hi; rw [Finset.mem_Ico, not_and, not_lt] at hnot
  rcases eq_or_ne i 0 with rfl | _ <;>
    [simp [ha0]; rw [hb (k - i) (by have := hnot (by omega); omega), mul_zero]]

private lemma seqPow_one (a : ℕ → ℝ) (k : ℕ) : seqPow a 1 k = a k := by
  rw [seqPow_succ_apply, seqMul_apply, Finset.sum_eq_single k]
  · simp
  · intro i hi _; have := Finset.mem_range.mp hi; simp [show k - i ≠ 0 by omega]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private lemma seqPow_add_one {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ m : ℕ, seqPow a (m + 1) (m + 2) = ((m + 1 : ℕ) : ℝ) * a 1 ^ m * a 2
  | 0 => by simp [seqMul_apply, Finset.sum_range_succ]
  | m + 1 => by
      rw [seqPow_succ_apply, seqMul_trunc ha0 (fun _ hj ↦ seqPow_eq_zero_of_lt ha0 hj)
        (by omega : m + 1 ≤ m + 3), show m + 3 - (m + 1) + 1 = 3 by omega,
        Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
        Finset.Ico_self, Finset.sum_empty, zero_add, show m + 3 - 1 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega, seqPow_add_one ha0 m, seqPow_self ha0 (m + 1)]
      push_cast; ring

private lemma seqPow_add_two {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ m : ℕ, seqPow a (m + 2) (m + 4) = ((m + 2 : ℕ) : ℝ) * a 1 ^ (m + 1) * a 3 +
      (((m + 2) * (m + 1) : ℕ) : ℝ) / 2 * a 1 ^ m * a 2 ^ 2
  | 0 => by simp [seqPow_succ_apply, seqMul_apply, Finset.sum_range_succ, ha0]; ring
  | m + 1 => by
      rw [seqPow_succ_apply, seqMul_trunc ha0 (fun _ hj ↦ seqPow_eq_zero_of_lt ha0 hj)
        (by omega : m + 2 ≤ m + 5), show m + 5 - (m + 2) + 1 = 4 by omega,
        Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
        Finset.sum_Ico_succ_top (by decide), Finset.Ico_self, Finset.sum_empty, zero_add,
        show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, seqPow_add_two ha0 m, seqPow_add_one ha0 (m + 1),
        seqPow_self ha0 (m + 2)]; push_cast; ring

/-- Relative invariance of `WaveFront.cusp54JetInvariant` under continuous linear maps
$L : \mathbb{R}^2 \to \mathbb{R}^2$. -/
theorem cusp54JetInvariant_linearMap (L : ℝ² →L[ℝ] ℝ²) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) :
    cusp54JetInvariant (L ∘ f) t₀ =
      LinearMap.det L.toLinearMap ^ 2 * cusp54JetInvariant f t₀ := by
  have hd (n : ℕ) : iteratedDeriv n (L ∘ f) t₀ = L.toLinearMap (iteratedDeriv n f t₀) :=
    L.iteratedDeriv_comp_left hf (by simp : ((n : ℕ) : ℕ∞ω) ≤ ∞)
  simp only [cusp54JetInvariant_apply, hd 4, hd 5, hd 6, hd 7, curveDet2_linearMap L.toLinearMap]
  ring

/-- Relative invariance of `WaveFront.cusp54JetInvariant` under smooth local source
reparametrizations at points where $f'(s_0) = f''(s_0) = f'''(s_0) = 0$. -/
theorem cusp54JetInvariant_comp {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f (σ t₀)) (h1 : deriv f (σ t₀) = 0)
    (h2 : iteratedDeriv 2 f (σ t₀) = 0) (h3 : iteratedDeriv 3 f (σ t₀) = 0)
    (hσ : ContDiffAt ℝ ∞ σ t₀) :
    cusp54JetInvariant (f ∘ σ) t₀ = deriv σ t₀ ^ 20 * cusp54JetInvariant f (σ t₀) := by
  let s₀ : ℝ := σ t₀; let f₀ : ℝ → ℝ² := fun s ↦ f (s₀ + s) - f s₀
  let σ₀ : ℝ → ℝ := fun t ↦ σ (t₀ + t) - s₀
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := shift_contDiffAt hf
  have hσ₀_cd : ContDiffAt ℝ ∞ σ₀ 0 := shift_contDiffAt hσ
  have hσ₀0 : σ₀ 0 = 0 := by simp [σ₀, s₀]
  have hdσ_eq : deriv σ₀ 0 = deriv σ t₀ := by
    rw [← iteratedDeriv_one, iteratedDeriv_shift_zero σ t₀ le_rfl, iteratedDeriv_one]
  have hcomp_cd : ContDiffAt ℝ ∞ (f₀ ∘ σ₀) 0 := (hσ₀0.symm ▸ hf₀_cd).comp 0 hσ₀_cd
  have hvan_g (i : Fin 2) (m : ℕ) (hm : m < 4) : taylorCoeff (fun s ↦ f₀ s i) m = 0 := by
    rw [taylorCoeff_eq_zero_iff, iteratedDeriv_coord hf₀_cd i m]
    rcases Nat.eq_zero_or_pos m with rfl | hm1; · simp [iteratedDeriv_zero, f₀]
    rw [iteratedDeriv_shift_zero f s₀ hm1]
    interval_cases m <;> [rw [iteratedDeriv_one, h1]; rw [h2]; rw [h3]] <;> rfl
  have hs0 : taylorCoeff σ₀ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ₀0
  have hs1 : taylorCoeff σ₀ 1 = deriv σ t₀ := by simp [iteratedDeriv_one, hdσ_eq]
  have htc_comp (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0) (hvan : ∀ m < 4, taylorCoeff g m = 0) :
      taylorCoeff (fun t ↦ g (σ₀ t)) 4 = taylorCoeff g 4 * deriv σ t₀ ^ 4 ∧
      taylorCoeff (fun t ↦ g (σ₀ t)) 5 = 4 * deriv σ t₀ ^ 3 * taylorCoeff σ₀ 2 *
        taylorCoeff g 4 + deriv σ t₀ ^ 5 * taylorCoeff g 5 ∧
      taylorCoeff (fun t ↦ g (σ₀ t)) 6 = (4 * deriv σ t₀ ^ 3 * taylorCoeff σ₀ 3 +
        6 * deriv σ t₀ ^ 2 * taylorCoeff σ₀ 2 ^ 2) * taylorCoeff g 4 +
        5 * deriv σ t₀ ^ 4 * taylorCoeff σ₀ 2 * taylorCoeff g 5 +
        deriv σ t₀ ^ 6 * taylorCoeff g 6 ∧
      taylorCoeff (fun t ↦ g (σ₀ t)) 7 = seqPow (taylorCoeff σ₀) 4 7 * taylorCoeff g 4 +
        (5 * deriv σ t₀ ^ 4 * taylorCoeff σ₀ 3 + 10 * deriv σ t₀ ^ 3 * taylorCoeff σ₀ 2 ^ 2) *
          taylorCoeff g 5 + 6 * deriv σ t₀ ^ 5 * taylorCoeff σ₀ 2 * taylorCoeff g 6 +
        deriv σ t₀ ^ 7 * taylorCoeff g 7 := by
    have hkill (n : ℕ) : ∑ m ∈ Finset.range 4, taylorCoeff g m * seqPow (taylorCoeff σ₀) m n =
        0 := Finset.sum_eq_zero fun m hm ↦ by rw [hvan m (Finset.mem_range.mp hm), zero_mul]
    simp only [taylorCoeff_comp_eq_sum hg hσ₀_cd hσ₀0, Finset.sum_range_succ, hkill, zero_add,
      seqPow_self hs0, seqPow_add_one hs0, seqPow_add_two hs0, hs1]
    refine ⟨trivial, by norm_num; ring, by norm_num; ring, by norm_num; ring⟩
  obtain ⟨hc04, hc05, hc06, hc07⟩ := htc_comp _ (contDiffAt_coord hf₀_cd 0) (hvan_g 0)
  obtain ⟨hc14, hc15, hc16, hc17⟩ := htc_comp _ (contDiffAt_coord hf₀_cd 1) (hvan_g 1)
  have hcomp_sh (k : ℕ) (hk : 1 ≤ k) :
      iteratedDeriv k (f₀ ∘ σ₀) 0 = iteratedDeriv k (f ∘ σ) t₀ := by
    rw [show f₀ ∘ σ₀ = fun t ↦ (f ∘ σ) (t₀ + t) - (f ∘ σ) t₀ by ext t; simp [f₀, σ₀, s₀]]
    exact iteratedDeriv_shift_zero (f ∘ σ) t₀ hk
  have hf_sh (k : ℕ) (hk : 1 ≤ k) : iteratedDeriv k f s₀ = iteratedDeriv k f₀ 0 :=
    (iteratedDeriv_shift_zero f s₀ hk).symm
  change cusp54JetInvariant (f ∘ σ) t₀ = deriv σ t₀ ^ 20 * cusp54JetInvariant f s₀
  simp only [cusp54JetInvariant_apply, ← hcomp_sh 4 (by decide), ← hcomp_sh 5 (by decide),
    ← hcomp_sh 6 (by decide), ← hcomp_sh 7 (by decide), hf_sh 4 (by decide), hf_sh 5 (by decide),
    hf_sh 6 (by decide), hf_sh 7 (by decide), curveDet2_apply, iteratedDeriv_coord_eq_tc hcomp_cd,
    iteratedDeriv_coord_eq_tc hf₀_cd, Function.comp_apply]
  rw [hc04, hc05, hc06, hc07, hc14, hc15, hc16, hc17]; norm_num; ring

private lemma iteratedDeriv_gModel_zero (ε : ℝ) (k : ℕ) :
    iteratedDeriv k (gModel ε) 0 = toLp 2 ![if k = 4 then (24 : ℝ) else 0,
      if k = 5 then (120 : ℝ) else if k = 7 then (5040 : ℝ) * ε else 0] := by
  have hcd := (contDiff_gModel ε).contDiffAt (x := (0 : ℝ))
  ext i; revert i; rw [Fin.forall_fin_two]; constructor
  · rw [← iteratedDeriv_coord hcd 0 k, show (fun t ↦ gModel ε t 0) = fun t ↦ t ^ 4 from rfl,
      iteratedDeriv_fun_pow_zero]; simp only [Matrix.cons_val_zero]; split_ifs <;> norm_num
  · rw [← iteratedDeriv_coord hcd 1 k,
      show (fun t ↦ gModel ε t 1) = (fun t ↦ t ^ 5) + fun t ↦ ε * t ^ 7 from rfl,
      iteratedDeriv_add (contDiffAt_id.pow 5) (contDiffAt_const.mul (contDiffAt_id.pow 7)),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    simp only [Matrix.cons_val_one]
    rcases (by omega : k = 5 ∨ k = 7 ∨ (k ≠ 5 ∧ k ≠ 7)) with rfl | rfl | ⟨h5, h7⟩ <;>
      [norm_num; (simp [show (7 : ℕ) ≠ 5 by decide]; ring); simp [h5, h7]]

private lemma cusp54JetInvariant_pow4 {Y : ℝ → ℝ} (hY : ContDiffAt ℝ ∞ Y 0)
    (hvan : ∀ k < 5, taylorCoeff Y k = 0) (h5 : taylorCoeff Y 5 = 1) (h6 : taylorCoeff Y 6 = 0) :
    cusp54JetInvariant (fun s ↦ toLp 2 ![s ^ 4, Y s]) 0 = 20901888000 * taylorCoeff Y 7 := by
  have hk_cd : ContDiffAt ℝ ∞ (fun s ↦ toLp 2 ![s ^ 4, Y s]) 0 :=
    contDiffAt_toLp_fin2 (contDiffAt_id.pow 4) hY
  have hk_d (n : ℕ) : iteratedDeriv n (fun s ↦ toLp 2 ![s ^ 4, Y s]) 0 = toLp 2
      ![iteratedDeriv n (fun s : ℝ ↦ s ^ 4) 0, (n ! : ℝ) * taylorCoeff Y n] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by rw [← iteratedDeriv_coord hk_cd 0 n]; rfl, iteratedDeriv_coord_eq_tc hk_cd 1 n⟩
  rw [cusp54JetInvariant_apply, hk_d 4, hk_d 5, hk_d 6, hk_d 7]; simp only
    [iteratedDeriv_fun_pow_zero, curveDet2_toLp, hvan 4 (by decide), h5, h6]; norm_num; ring

private lemma cusp54JetInvariant_gModel_zero (ε : ℝ) :
    cusp54JetInvariant (gModel ε) 0 = 20901888000 * ε := by
  have htc (k : ℕ) : taylorCoeff (fun t : ℝ ↦ t ^ 5 + ε * t ^ 7) k =
      (if k = 5 then 1 else 0) + ε * (if k = 7 then 1 else 0) := by
    rw [taylorCoeff_add_of_infty (by fun_prop) (by fun_prop), taylorCoeff_const_mul,
      taylorCoeff_pow_nat 5 k, taylorCoeff_pow_nat 7 k]
  rw [show gModel ε = fun s ↦ toLp 2 ![s ^ 4, s ^ 5 + ε * s ^ 7] from rfl,
    cusp54JetInvariant_pow4 (by fun_prop) (fun k hk ↦ by rw [htc]; interval_cases k <;> norm_num)
      (by rw [htc]; norm_num) (by rw [htc]; norm_num), htc]; norm_num

private lemma exists_quad_fderiv_bound {Ψ : ℝ² → ℝ²} {L : ℝ² →L[ℝ] ℝ²}
    (hΨ : ContDiffAt ℝ ∞ Ψ 0) (hΨ0 : Ψ 0 = 0) (hΨ' : HasFDerivAt Ψ L 0) :
    ∃ (M δ : ℝ), 0 < M ∧ 0 < δ ∧ ∀ q : ℝ², ‖q‖ < δ → ‖Ψ q - L q‖ ≤ M * ‖q‖ ^ 2 := by
  obtain ⟨U, hU, hUc⟩ := hΨ.contDiffOn (m := ((2 : ℕ) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hB2 : ContDiffOn ℝ 2 Ψ (Metric.ball (0 : ℝ²) ε) := hUc.mono hball
  obtain ⟨C₀, hC₀⟩ := (((hB2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
    (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt.isBigO_sub.bound
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff.mp hC₀
  refine ⟨max C₀ 1, min ε δ₀, by positivity, lt_min hε hδ₀, fun q hq ↦ ?_⟩
  have hda (w : ℝ²) (hw : ‖w‖ ≤ ‖q‖) : DifferentiableAt ℝ Ψ w :=
    (hB2.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds
      (by simpa [dist_zero_right] using hw.trans_lt (hq.trans_le (min_le_left _ _))))
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z ↦ Ψ z - L z)
    (fun w hw ↦ (hda w (by simpa [dist_zero_right] using hw)).sub L.differentiableAt)
    (fun w hw ↦ by
      have hwn : ‖w‖ ≤ ‖q‖ := by simpa [dist_zero_right] using hw
      have hbw := hball₀ (by simpa [dist_zero_right] using hwn.trans_lt (hq.trans_le
        (min_le_right _ _)))
      simp only [hΨ'.fderiv, sub_zero] at hbw
      rw [((hda w hwn).hasFDerivAt.fun_sub L.hasFDerivAt).fderiv]
      exact hbw.trans (mul_le_mul (le_max_left C₀ 1) hwn (norm_nonneg w) (by positivity)))
    (convex_closedBall (0 : ℝ²) ‖q‖) (Metric.mem_closedBall_self (norm_nonneg q))
    (by simp : q ∈ Metric.closedBall (0 : ℝ²) ‖q‖)
  simp only [hΨ0, map_zero, sub_zero] at hmv; exact hmv.trans_eq (by ring)

private lemma norm_toLp_fin2_le (a b : ℝ) : ‖toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

private lemma exists_abs_comp_le_mul_abs {r : ℕ∞ω} (hr : 1 ≤ r) {σ : ℝ → ℝ}
    (hσ : ContDiffAt ℝ r σ 0) (hσ0 : σ 0 = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), |σ t| ≤ C * |t| := by
  obtain ⟨C₀, hC₀⟩ := ((hσ.of_le hr).differentiableAt one_ne_zero).hasFDerivAt.isBigO_sub.bound
  refine ⟨max C₀ 1, by positivity, hC₀.mono fun t ht ↦ ?_⟩
  simp only [hσ0, sub_zero, Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (abs_nonneg t))

private lemma isLittleO_abs_pow_succ (k : ℕ) :
    (fun t : ℝ ↦ |t| ^ (k + 1)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) (k + 1)), pow_succ,
    Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg _) k)).trans_eq (mul_comm _ _)

private lemma iteratedDeriv_eq_of_sub_isLittleO {k : ℕ} {f p : ℝ → ℝ²}
    (hf : ContDiffAt ℝ ∞ f 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hlo : (fun t ↦ f t - p t) =o[𝓝 (0 : ℝ)] fun t ↦ t ^ k) :
    ∀ j ≤ k, iteratedDeriv j f 0 = iteratedDeriv j p 0 := fun j hj ↦ by
  have hr_van : ∀ m ≤ k, iteratedDeriv m (fun t ↦ f t - p t) 0 = 0 := fun m hm ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      obtain ⟨g, hg_cd, hg_eq, hg0, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_zero'
        (hf.sub hp) (fun i hi ↦ ih i hi (hi.le.trans hm)); by_contra hne
      have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr fun h ↦ hne
        ((smul_eq_zero.mp (h.symm.trans hg0).symm).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)))
      suffices h_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), False from h_ev.exists.choose_spec
      filter_upwards [nhdsWithin_le_nhds (hg_eq.and ((hg_cd.continuousAt.norm.tendsto.eventually
        (lt_mem_nhds (half_lt_self hg0_pos))).and (((Asymptotics.isLittleO_iff.mp hlo)
        (show (0 : ℝ) < ‖g 0‖ / 4 by positivity)).and (Metric.ball_mem_nhds (0 : ℝ) one_pos)))),
        self_mem_nhdsWithin] with t ⟨ht_eq, hgt, hlt, hball⟩ (ht_ne : t ≠ 0)
      have hpow : |t| ^ k ≤ |t| ^ m :=
        pow_le_pow_of_le_one (abs_nonneg t) (by simpa [Real.dist_eq] using hball.le) hm
      have h1 : |t| ^ m * (‖g 0‖ / 2) < ‖f t - p t‖ := by
        rw [ht_eq, norm_smul, Real.norm_eq_abs, abs_pow]
        exact mul_lt_mul_of_pos_left hgt (pow_pos (abs_pos.mpr ht_ne) m)
      simp only [Real.norm_eq_abs, abs_pow] at hlt
      linarith [lt_of_mul_lt_mul_left (h1.trans_le (by nlinarith : ‖f t - p t‖ ≤ |t| ^ m *
        (‖g 0‖ / 4))) (pow_nonneg (abs_nonneg t) m)]
  simpa [sub_eq_zero, show (fun t ↦ f t - p t) = f - p from rfl,
    iteratedDeriv_sub (hf.of_le (by simp)) (hp.of_le (by simp))] using hr_van j hj

private lemma exists_shifted_gModel_data (ε : ℝ) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h : IsCurveAEquivAt f (gModel ε) t₀ 0) :
    ∃ (σ : ℝ → ℝ) (Ψ : ℝ² → ℝ²) (L : ℝ² ≃L[ℝ] ℝ²),
      σ 0 = 0 ∧ ContDiffAt ℝ ∞ σ 0 ∧ deriv σ 0 ≠ 0 ∧ Ψ 0 = 0 ∧ ContDiffAt ℝ ∞ Ψ 0 ∧
      HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (t₀ + t) - f t₀ = Ψ (gModel ε (σ t)) := by
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  have hsymm :=
    ((isCurveAEquivAt_shift_iff hf.continuousAt).mp h).symm (shift_contDiffAt hf).continuousAt
  obtain ⟨τ, Ψ, L, ht₀, hτt, hτ, hτs, _, _, hΨ0, hΨ, _, hΨ', heq⟩ :=
    ((isCurveAEquivAt_def _ _ _ _).mp hsymm).exists_diffeo_data (by simp)
  have h0_g : gModel ε 0 = 0 := by ext i; fin_cases i <;> simp [gModel]
  rw [h0_g] at hΨ0 hΨ hΨ'; let σ : ℝ → ℝ := τ.symm
  have hσ0 : σ 0 = 0 := by simpa [σ, hτt] using τ.left_inv ht₀
  have hmem_tgt : (0 : ℝ) ∈ τ.target := hτt ▸ τ.map_source ht₀
  have hmul : deriv (τ : ℝ → ℝ) (σ 0) * deriv σ 0 = 1 := by
    have hcomp := ((hσ0.symm ▸ (hτ.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt.scomp
      0 ((hτs.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt).deriv
    have h_id : (fun t ↦ τ (σ t)) =ᶠ[𝓝 (0 : ℝ)] id :=
      eventually_of_mem (τ.open_target.mem_nhds hmem_tgt) fun _ ht ↦ τ.right_inv ht
    change deriv (fun t ↦ τ (σ t)) 0 = _ at hcomp
    rw [h_id.deriv_eq, deriv_id, smul_eq_mul, mul_comm] at hcomp; exact hcomp.symm
  refine ⟨σ, Ψ, L, hσ0, hτs, right_ne_zero_of_mul_eq_one hmul, by simpa [f₀] using hΨ0,
    hΨ, hΨ', ?_⟩
  filter_upwards [(by simpa [σ, hσ0] using hτs.continuousAt.tendsto :
    Tendsto σ (𝓝 0) (𝓝 0)).eventually heq, τ.open_target.mem_nhds hmem_tgt] with t ht hm
  rw [ht, τ.right_inv hm]

private lemma cusp54_gModel_nec (ε : ℝ) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCurveAEquivAt f (gModel ε) t₀ 0) :
    ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ = 0 ∧ curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ cusp54JetInvariant f t₀ = c * ε := by
  have hf_cd : ContDiffAt ℝ ∞ f t₀ := h.contDiffAt_left hf (contDiff_gModel ε).contDiffAt
  obtain ⟨σ, Ψ, L, hσ0, hσ, hσ', hΨ0, hΨ, hΨ', heq⟩ := exists_shifted_gModel_data ε hf_cd h
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀; let γ : ℝ → ℝ² := L ∘ gModel ε ∘ σ
  obtain ⟨M, δ, _, hδ, hquad⟩ := exists_quad_fderiv_bound hΨ hΨ0 hΨ'
  obtain ⟨C, _, hσ_bd⟩ := exists_abs_comp_le_mul_abs (by simp) hσ hσ0
  have hg_small : ∀ᶠ t in 𝓝 (0 : ℝ), ‖gModel ε (σ t)‖ < δ := (Metric.tendsto_nhds.mp (by
    simpa [show gModel ε (σ 0) = 0 by ext i; fin_cases i <;> simp [hσ0, gModel]] using
      ((contDiff_gModel ε).continuous.continuousAt.comp hσ.continuousAt).tendsto) δ hδ).mono
    fun _ h' ↦ by simpa [dist_zero_right] using h'
  have hbigO : (fun t ↦ f₀ t - γ t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ 8 := by
    refine Asymptotics.isBigO_iff.mpr ⟨M * ((2 + |ε|) * C ^ 4) ^ 2, ?_⟩
    filter_upwards [heq, Metric.tendsto_nhds.mp
      (by simpa [hσ0] using hσ.continuousAt.abs.tendsto : Tendsto (fun t ↦ |σ t|) (𝓝 0) (𝓝 0))
      1 one_pos, hσ_bd, hg_small] with t hft h1 hσ_t hδ'
    have hnorm_g : ‖gModel ε (σ t)‖ ≤ (2 + |ε|) * (C * |t|) ^ 4 := (norm_toLp_fin2_le _ _).trans <|
      le_trans (show |σ t ^ 4| + |σ t ^ 5 + ε * σ t ^ 7| ≤ (2 + |ε|) * |σ t| ^ 4 by
        have h1' : |σ t| ≤ 1 := by simpa [Real.dist_eq] using h1.le
        have hpow {m} (hm : 4 ≤ m) := pow_le_pow_of_le_one (abs_nonneg (σ t)) h1' hm
        have := abs_add_le (σ t ^ 5) (ε * σ t ^ 7); rw [abs_pow, abs_mul, abs_pow] at this
        rw [abs_pow]; linarith [hpow (by decide : 4 ≤ 5),
          mul_le_mul_of_nonneg_left (hpow (by decide : 4 ≤ 7)) (abs_nonneg ε),
          pow_nonneg (abs_nonneg (σ t)) 4])
        (by gcongr)
    rw [show f₀ t = Ψ (gModel ε (σ t)) from hft, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (abs_nonneg t) 8)]
    exact (hquad _ hδ').trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_g 2) (by positivity)).trans_eq (by ring))
  have hgσ_cd : ContDiffAt ℝ ∞ (gModel ε ∘ σ) 0 :=
    (hσ0.symm ▸ (contDiff_gModel ε).contDiffAt (x := (0 : ℝ))).comp 0 hσ
  have hjet := iteratedDeriv_eq_of_sub_isLittleO (shift_contDiffAt hf_cd)
    (L.contDiff.contDiffAt.comp 0 hgσ_cd) (hbigO.trans_isLittleO (isLittleO_abs_pow_succ 7))
  have hf_eq_γ (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) : iteratedDeriv k f t₀ = iteratedDeriv k γ 0 :=
    (iteratedDeriv_shift_zero f t₀ hk1).symm.trans (hjet k hk7)
  have hg_van (k : ℕ) (hk : k < 4) : iteratedDeriv k (gModel ε) 0 = 0 := by
    rw [iteratedDeriv_gModel_zero]; ext i; fin_cases i <;>
      simp [show k ≠ 4 by omega, show k ≠ 5 by omega, show k ≠ 7 by omega]
  have hcomp_init := iteratedDeriv_comp_of_vanish (contDiff_gModel ε).contDiffAt hσ hσ0 hg_van
  have hdγ (j : ℕ) : iteratedDeriv j γ 0 = L.toLinearMap (iteratedDeriv j (gModel ε ∘ σ) 0) :=
    L.toContinuousLinearMap.iteratedDeriv_comp_left hgσ_cd (by simp : ((j : ℕ) : ℕ∞ω) ≤ ∞)
  have hev (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) : iteratedDeriv j f t₀ = 0 := by
    rw [hf_eq_γ j hj1 (by omega), hdγ j, hcomp_init.1 j (by omega), map_zero]
  have hL_ne := det_equiv_ne_zero L
  have hdet45 : curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 := by
    rw [hf_eq_γ 4 (by decide) (by decide), hf_eq_γ 5 (by decide) (by decide), hdγ 4, hdγ 5,
      curveDet2_linearMap]
    have h4 : iteratedDeriv 4 (gModel ε ∘ σ) 0 = (24 * deriv σ 0 ^ 4) • toLp 2 ![1, 0] := by
      rw [hcomp_init.2, iteratedDeriv_gModel_zero]; ext i; fin_cases i <;> simp [mul_comm]
    have h51 : iteratedDeriv 5 (gModel ε ∘ σ) 0 1 = 120 * deriv σ 0 ^ 5 := by
      rw [iteratedDeriv_coord_eq_tc hgσ_cd 1 5]; dsimp only [Function.comp_def]
      rw [(taylorCoeff_comp_of_vanish (contDiffAt_coord (contDiff_gModel ε).contDiffAt 1) hσ hσ0
          (r := 5) fun m hm ↦ by
            rw [taylorCoeff_eq_zero_iff, iteratedDeriv_coord (contDiff_gModel ε).contDiffAt 1 m,
              iteratedDeriv_gModel_zero]; simp [show m ≠ 5 by omega, show m ≠ 7 by omega]).2,
        taylorCoeff_apply, iteratedDeriv_coord (contDiff_gModel ε).contDiffAt 1 5,
        iteratedDeriv_gModel_zero]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte,
        show (5 ! : ℝ) = 120 by norm_num]; ring
    rw [h4, curveDet2_apply, h51]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero hL_ne (by simp [hσ'])
  have hγ_inv : cusp54JetInvariant γ 0 =
      LinearMap.det L.toLinearMap ^ 2 * deriv σ 0 ^ 20 * (20901888000 * ε) := by
    rw [show γ = (L : ℝ² →L[ℝ] ℝ²) ∘ (gModel ε ∘ σ) from rfl,
      cusp54JetInvariant_linearMap L.toContinuousLinearMap hgσ_cd,
      cusp54JetInvariant_comp (hσ0 ▸ (contDiff_gModel ε).contDiffAt)
        (by rw [hσ0]; exact (hasDerivAt_gModel_zero ε).deriv)
        (by rw [hσ0]; exact hg_van 2 (by decide)) (by rw [hσ0]; exact hg_van 3 (by decide)) hσ,
      hσ0, cusp54JetInvariant_gModel_zero]
    change LinearMap.det L.toLinearMap ^ 2 * (deriv σ 0 ^ 20 * (20901888000 * ε)) = _; ring
  refine ⟨hf_cd, by rw [← iteratedDeriv_one]; exact hev 1 le_rfl (by decide),
    hev 2 (by decide) (by decide), hev 3 (by decide) (by decide), hdet45,
    LinearMap.det L.toLinearMap ^ 2 * deriv σ 0 ^ 20 * 20901888000,
    mul_pos (mul_pos (sq_pos_of_ne_zero hL_ne) (by positivity)) (by norm_num), ?_⟩
  simp only [cusp54JetInvariant_apply, hf_eq_γ 4 (by decide) (by decide),
    hf_eq_γ 5 (by decide) (by decide), hf_eq_γ 6 (by decide) (by decide),
    hf_eq_γ 7 (by decide) (by decide)]
  change cusp54JetInvariant γ 0 = _; rw [hγ_inv]; ring

end InvariantAndNecessity

/-! ### 3. Smooth sufficiency and $(4, 5)$-cusp classifications -/

section SmoothSufficiency

private abbrev proj0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0

private abbrev proj1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1

private def linearEquivOfBasis2 (v₁ v₂ : ℝ²) (hdet : curveDet2 v₁ v₂ ≠ 0) : ℝ² ≃L[ℝ] ℝ² :=
  let A : ℝ² →L[ℝ] ℝ² := (proj0 : ℝ² →L[ℝ] ℝ).smulRight v₁ + (proj1 : ℝ² →L[ℝ] ℝ).smulRight v₂
  continuousLinearEquivOfCurveDet2NeZero A (by simpa [A, PiLp.proj_apply] using hdet)

private lemma linearEquivOfBasis2_apply (v₁ v₂ : ℝ²) (hdet : curveDet2 v₁ v₂ ≠ 0) (q : ℝ²) :
    linearEquivOfBasis2 v₁ v₂ hdet q = q 0 • v₁ + q 1 • v₂ := by
  simp [linearEquivOfBasis2, continuousLinearEquivOfCurveDet2NeZero_apply, PiLp.proj_apply]

private lemma isCurveAEquivAt_comp_target {f : ℝ → ℝ²} {Ψ : ℝ² → ℝ²} {L : ℝ² ≃L[ℝ] ℝ²}
    (hf0 : f 0 = 0) (hΨ0 : Ψ 0 = 0) (hΨ : ContDiffAt ℝ ∞ Ψ 0)
    (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0) : IsCurveAEquivAt f (Ψ ∘ f) 0 0 :=
  IsCurveAEquivAt.of_maps (σ := id) rfl contDiffAt_id (by simp)
    (by simp [hf0, hΨ0]) (by rwa [hf0]) L (by rwa [hf0]) (Eventually.of_forall fun _ ↦ rfl)

private lemma isCurveAEquivAt_comp_linear {f : ℝ → ℝ²} (L : ℝ² ≃L[ℝ] ℝ²) (hf0 : f 0 = 0) :
    IsCurveAEquivAt f (L ∘ f) 0 0 :=
  isCurveAEquivAt_comp_target hf0 (map_zero L) L.contDiff.contDiffAt L.hasFDerivAt

private lemma isCurveAEquivAt_comp_refl {g : ℝ → ℝ²} {σ : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hσ0 : σ 0 = 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ' : deriv σ 0 ≠ 0) :
    IsCurveAEquivAt g (g ∘ σ) 0 0 :=
  ((IsCurveAEquivAt.comp_reparam_iff hσ hσ').mpr
    (by rw [hσ0]; exact IsCurveAEquivAt.refl g 0)).symm ((hσ0.symm ▸ hg).comp 0 hσ).continuousAt

private lemma exists_pow4_reparam_first_coord {h : ℝ → ℝ²} (hh : ContDiffAt ℝ ∞ h 0)
    (hvan : ∀ k < 4, iteratedDeriv k (fun t ↦ h t 0) 0 = 0)
    (h4 : iteratedDeriv 4 (fun t ↦ h t 0) 0 = 24) :
    ∃ (σ τ : ℝ → ℝ), σ 0 = 0 ∧ ContDiffAt ℝ ∞ σ 0 ∧ deriv σ 0 = 1 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), σ t ^ 4 = h t 0) ∧ τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ deriv τ 0 = 1 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) = s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), h (τ s) = toLp 2 ![s ^ 4, h (τ s) 1]) := by
  obtain ⟨u, hu_cd, hu_eq, hu0, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real (contDiffAt_coord hh 0) hvan
  obtain ⟨σ, hσ0, hσ_cd, hσ_pos, hσ_pow⟩ :=
    exists_contDiffAt_pow_reparam (m := 4) (by decide) hu_cd (by rw [hu0, h4]; norm_num)
  have hσX : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ^ 4 = h t 0 :=
    hσ_pow.mp (hu_eq.mono fun _ h2 h1 ↦ h1.trans h2.symm)
  have hσ_deriv1 : deriv σ 0 = 1 := by
    have htc := taylorCoeff_congr_eventuallyEq hσX 4
    rw [taylorCoeff_pow (hσ_cd.of_le (by simp)) 4,
      seqPow_self (by simpa [iteratedDeriv_zero] using hσ0) 4, taylorCoeff_apply,
      iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, taylorCoeff_apply, h4,
      show (4 ! : ℝ) = 24 by norm_num, inv_mul_cancel₀ (by norm_num)] at htc
    have hsq : deriv σ 0 ^ 2 = 1 := by nlinarith [sq_nonneg (deriv σ 0 ^ 2)]
    nlinarith [hσ_pos]
  obtain ⟨τ, hτ0, hτ_cd, hτ', hστ, _⟩ :=
    exists_localInverse_of_deriv_ne_zero hσ0 hσ_cd (hσ_deriv1 ▸ one_ne_zero)
  refine ⟨σ, τ, hσ0, hσ_cd, hσ_deriv1, hσX, hτ0, hτ_cd, by rw [hτ', hσ_deriv1, inv_one], hστ, ?_⟩
  filter_upwards [hτ_cd.continuousAt.tendsto.eventually (by simpa [hτ0] using hσX), hστ]
    with s h1 h2; ext i; fin_cases i <;> simp [← h1, h2]

private lemma seqPow_of_gap {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) {d : ℕ} (hd : 1 ≤ d)
    (hgap : ∀ j, 1 < j → j < d + 1 → a j = 0) :
    ∀ m k : ℕ, (k < m + d → seqPow a m k = if k = m then 1 else 0) ∧
      (k = m + d → seqPow a m k = (m : ℝ) * a (d + 1))
  | 0, k => ⟨fun _ ↦ by simp, fun hk ↦ by simp [show k ≠ 0 by omega]⟩
  | m + 1, k => by
    have hrec := fun r ↦ seqPow_of_gap ha0 ha1 hd hgap m r; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rcases lt_trichotomy k (m + 1) with hlt | rfl | hgt
      · rw [seqPow_eq_zero_of_lt ha0 hlt, ite_eq_right_iff.mpr (by omega)]
      · rw [seqPow_self ha0 (m + 1), ha1, one_pow]; simp
      · rw [ite_eq_right_iff.mpr (by omega), seqPow_succ_apply, seqMul_trunc ha0 (fun _ hj ↦
            seqPow_eq_zero_of_lt ha0 hj) (by omega), Finset.sum_eq_single 1]
        · rw [ha1, one_mul, (hrec (k - 1)).1 (by omega), ite_eq_right_iff.mpr (by omega)]
        · intro i hi _; have := Finset.mem_Ico.mp hi; rw [hgap i (by omega) (by omega), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
    · subst hk; rw [seqPow_succ_apply,
        seqMul_trunc ha0 (fun _ hj ↦ seqPow_eq_zero_of_lt ha0 hj) (by omega),
        show m + 1 + d - m + 1 = d + 2 by omega, Finset.sum_Ico_succ_top (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_Ico] at hi; rw [hgap i hi.1 hi.2, zero_mul],
        add_zero, show m + 1 + d - 1 = m + d by omega, show m + 1 + d - (d + 1) = m by omega,
        ha1, one_mul, (hrec (m + d)).2 rfl, seqPow_self ha0 m, ha1, one_pow, mul_one]
      push_cast; ring

private lemma seqPow_ge_five_mul {a : ℕ → ℝ} (ha : ∀ j < 5, a j = 0) :
    ∀ b k : ℕ, k ≤ 5 * b → seqPow a b k = if k = 5 * b then a 5 ^ b else 0
  | 0, k, hk => by simp [show k = 0 by omega]
  | b + 1, k, hk => by
    rw [seqPow_succ_apply, seqMul_apply]; rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [ite_eq_right_iff.mpr (by omega)]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      have := Finset.mem_range.mp hi; by_cases hi5 : i < 5
      · rw [ha i hi5, zero_mul]
      · rw [seqPow_ge_five_mul ha b (k - i) (by omega), ite_eq_right_iff.mpr (by omega), mul_zero]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single 5]
      · rw [show 5 * (b + 1) - 5 = 5 * b by omega, seqPow_ge_five_mul ha b (5 * b) le_rfl]
        simp [pow_succ']
      · intro i hi _; have := Finset.mem_range.mp hi; by_cases hi_lt : i < 5
        · rw [ha i hi_lt, zero_mul]
        · rw [seqPow_ge_five_mul ha b (5 * (b + 1) - i) (by omega),
            ite_eq_right_iff.mpr (by omega), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

private lemma contDiffAt_deriv_infty {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x := by
  refine contDiffAt_infty.mpr fun k ↦ ?_
  obtain ⟨U, hU, hUcd⟩ := hf.contDiffOn (m := (((k + 1 : ℕ) : ℕ∞) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mp
    ((hUcd.mono hball).of_le (by norm_cast))).2.2.contDiffAt (Metric.ball_mem_nhds x hr)

private lemma taylorCoeff_add_cmul_pow4 {f F : ℝ → ℝ} (c : ℝ) (p r : ℕ) (hr : r = p % 4)
    (hf : ContDiffAt ℝ ∞ f 0) (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    taylorCoeff (fun s : ℝ ↦ f s + c * (s ^ p * F (s ^ 4))) k =
      taylorCoeff f k + c * (if p ≤ k ∧ k % 4 = r then taylorCoeff F ((k - p) / 4) else 0) := by
  have hF4 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ F (s ^ 4)) 0 := (hF.comp (contDiff_id.pow 4)).contDiffAt
  have hle {n : ℕ} : ((n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [taylorCoeff_add_of_infty hf (by fun_prop), taylorCoeff_const_mul]; congr 2
  by_cases hpk : p ≤ k
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hpk
    rw [hi, taylorCoeff_pow_mul_add p i (hF4.of_le hle),
      taylorCoeff_comp_pow hF.contDiffAt (by decide : 1 ≤ 4) i, show p + i - p = i by omega]
    refine if_congr ⟨fun h ↦ ⟨Nat.le_add_right p i, by have := Nat.mod_eq_zero_of_dvd h; omega⟩,
      fun ⟨_, h⟩ ↦ Nat.dvd_of_mod_eq_zero (by omega)⟩ rfl rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hpk]
    exact taylorCoeff_pow_mul_lt (not_le.mp hpk) (hF4.of_le hle)

private def cusp54Seq (y : ℕ → ℝ) (ε : ℝ) : ℕ → ℝ
  | k => if k < 8 then 0 else if k = 8 ∨ k = 9 ∨ k = 10 then y k else if k = 11 then 0
    else if k % 4 = 0 then y k - 2 * ε * cusp54Seq y ε (k - 2)
    else if k % 4 = 1 then y k - (if 17 ≤ k then 3 * ε * cusp54Seq y ε (k - 2) else 0) -
      (if 21 ≤ k then ε ^ 3 * cusp54Seq y ε (k - 6) else 0)
    else if k % 4 = 2 then y k - ε ^ 2 * cusp54Seq y ε (k - 4)
    else y k - ε * cusp54Seq y ε (k - 2) -
      (if 19 ≤ k then 3 * ε ^ 2 * cusp54Seq y ε (k - 4) else 0)
termination_by k => k
decreasing_by all_goals omega

private lemma cusp54Seq_lt_8 (y : ℕ → ℝ) (ε : ℝ) {k : ℕ} (hk : k < 8) :
    cusp54Seq y ε k = 0 := by rw [cusp54Seq]; simp [hk]

private lemma cusp54Seq_8_9_10 (y : ℕ → ℝ) (ε : ℝ) {k : ℕ} (hk : k = 8 ∨ k = 9 ∨ k = 10) :
    cusp54Seq y ε k = y k := by rw [cusp54Seq]; simp [show ¬ k < 8 by omega, hk]

private lemma cusp54Seq_ge_12 (y : ℕ → ℝ) (ε : ℝ) {k : ℕ} (hk : 12 ≤ k) :
    cusp54Seq y ε k = if k % 4 = 0 then y k - 2 * ε * cusp54Seq y ε (k - 2)
      else if k % 4 = 1 then y k - (if 17 ≤ k then 3 * ε * cusp54Seq y ε (k - 2) else 0) -
        (if 21 ≤ k then ε ^ 3 * cusp54Seq y ε (k - 6) else 0)
      else if k % 4 = 2 then y k - ε ^ 2 * cusp54Seq y ε (k - 4)
      else y k - ε * cusp54Seq y ε (k - 2) -
        (if 19 ≤ k then 3 * ε ^ 2 * cusp54Seq y ε (k - 4) else 0) := by
  rw [cusp54Seq]
  simp [show ¬ k < 8 by omega, show ¬ (k = 8 ∨ k = 9 ∨ k = 10) by omega, show k ≠ 11 by omega]

private def cusp54BorelG (ε : ℝ) (A B C D : ℝ → ℝ) : ℝ → ℝ := fun s ↦
  s ^ 5 + ε * s ^ 7 + A (s ^ 4) + (s ^ 5 + ε * s ^ 7) * B (s ^ 4) +
    (s ^ 5 + ε * s ^ 7) ^ 2 * C (s ^ 4) + (s ^ 5 + ε * s ^ 7) ^ 3 * D (s ^ 4)

private lemma cusp54BorelG_taylorCoeff (ε : ℝ) (y : ℕ → ℝ) (hy_lt : ∀ k < 5, y k = 0)
    (hy5 : y 5 = 1) (hy6 : y 6 = 0) (hy7 : y 7 = ε) (hy11 : y 11 = ε * y 9)
    {A B C D : ℝ → ℝ} (hA_cd : ContDiff ℝ ∞ A) (hB_cd : ContDiff ℝ ∞ B)
    (hC_cd : ContDiff ℝ ∞ C) (hD_cd : ContDiff ℝ ∞ D)
    (hA_tc : ∀ m, taylorCoeff A m = cusp54Seq y ε (4 * m))
    (hB_tc : ∀ m, taylorCoeff B m = cusp54Seq y ε (4 * m + 5))
    (hC_tc : ∀ m, taylorCoeff C m = cusp54Seq y ε (4 * m + 10))
    (hD_tc : ∀ m, taylorCoeff D m = cusp54Seq y ε (4 * m + 15)) (k : ℕ) :
    taylorCoeff (cusp54BorelG ε A B C D) k = y k := by
  have hG_eq : cusp54BorelG ε A B C D = fun s ↦ ((((((((((s ^ 5 + ε * s ^ 7) +
      1 * (s ^ 0 * A (s ^ 4))) + 1 * (s ^ 5 * B (s ^ 4))) + ε * (s ^ 7 * B (s ^ 4))) +
      1 * (s ^ 10 * C (s ^ 4))) + (2 * ε) * (s ^ 12 * C (s ^ 4))) +
      ε ^ 2 * (s ^ 14 * C (s ^ 4))) + 1 * (s ^ 15 * D (s ^ 4))) +
      (3 * ε) * (s ^ 17 * D (s ^ 4))) + (3 * ε ^ 2) * (s ^ 19 * D (s ^ 4))) +
      ε ^ 3 * (s ^ 21 * D (s ^ 4)) := by ext s; dsimp [cusp54BorelG]; ring
  rw [hG_eq, taylorCoeff_add_cmul_pow4 (ε ^ 3) 21 1 (by decide) (by fun_prop) hD_cd,
    taylorCoeff_add_cmul_pow4 (3 * ε ^ 2) 19 3 (by decide) (by fun_prop) hD_cd,
    taylorCoeff_add_cmul_pow4 (3 * ε) 17 1 (by decide) (by fun_prop) hD_cd,
    taylorCoeff_add_cmul_pow4 1 15 3 (by decide) (by fun_prop) hD_cd,
    taylorCoeff_add_cmul_pow4 (ε ^ 2) 14 2 (by decide) (by fun_prop) hC_cd,
    taylorCoeff_add_cmul_pow4 (2 * ε) 12 0 (by decide) (by fun_prop) hC_cd,
    taylorCoeff_add_cmul_pow4 1 10 2 (by decide) (by fun_prop) hC_cd,
    taylorCoeff_add_cmul_pow4 ε 7 3 (by decide) (by fun_prop) hB_cd,
    taylorCoeff_add_cmul_pow4 1 5 1 (by decide) (by fun_prop) hB_cd,
    taylorCoeff_add_cmul_pow4 1 0 0 (by decide) (by fun_prop) hA_cd,
    taylorCoeff_add_of_infty (by fun_prop) (by fun_prop), taylorCoeff_const_mul,
    taylorCoeff_pow_nat 5 k, taylorCoeff_pow_nat 7 k]
  simp only [hA_tc, hB_tc, hC_tc, hD_tc, one_mul]; by_cases hk12 : k < 12
  · interval_cases k <;> simp [cusp54Seq_lt_8, cusp54Seq_8_9_10, hy_lt, hy5, hy6, hy7, hy11]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with hm | hm | hm | hm
    · simp only [hm, Nat.zero_le, Nat.sub_zero, show 12 ≤ k by omega, and_true, ↓reduceIte,
        zero_ne_one, (by decide : (0 : ℕ) ≠ 2), (by decide : (0 : ℕ) ≠ 3), and_false, zero_add,
        add_zero, mul_zero, show 4 * (k / 4) = k by omega,
        show 4 * ((k - 12) / 4) + 10 = k - 2 by omega, cusp54Seq_ge_12 y ε (k := k) (by omega)]
      ring
    · rcases (by omega : k = 13 ∨ k = 17 ∨ 21 ≤ k) with rfl | rfl | h21
      · simp [cusp54Seq_ge_12 y ε (k := 13) (by decide)]
      · have h := cusp54Seq_ge_12 y ε (k := 17) (by decide); norm_num at h; rw [h]; norm_num
      · simp only [hm, show 5 ≤ k by omega, show 17 ≤ k by omega, h21, and_true, ↓reduceIte,
          one_ne_zero, (by decide : (1 : ℕ) ≠ 2), (by decide : (1 : ℕ) ≠ 3), and_false, zero_add,
          add_zero, mul_zero, show 4 * ((k - 5) / 4) + 5 = k by omega,
          show 4 * ((k - 17) / 4) + 15 = k - 2 by omega,
          show 4 * ((k - 21) / 4) + 15 = k - 6 by omega, cusp54Seq_ge_12 y ε (k := k) (by omega)]
        ring
    · simp only [hm, show 10 ≤ k by omega, show 14 ≤ k by omega, and_true, ↓reduceIte,
        (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), (by decide : (2 : ℕ) ≠ 3),
        and_false, zero_add, add_zero, mul_zero, show 4 * ((k - 10) / 4) + 10 = k by omega,
        show 4 * ((k - 14) / 4) + 10 = k - 4 by omega, cusp54Seq_ge_12 y ε (k := k) (by omega)]
      ring
    · rcases (by omega : k = 15 ∨ 19 ≤ k) with rfl | h19
      · have h := cusp54Seq_ge_12 y ε (k := 15) (by decide); norm_num at h; rw [h]; norm_num
      · simp only [hm, show 7 ≤ k by omega, show 15 ≤ k by omega, h19, and_true, ↓reduceIte,
          (by decide : (3 : ℕ) ≠ 0), (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2),
          and_false, zero_add, add_zero, mul_zero, show 4 * ((k - 7) / 4) + 5 = k - 2 by omega,
          show 4 * ((k - 15) / 4) + 15 = k by omega,
          show 4 * ((k - 19) / 4) + 15 = k - 4 by omega, cusp54Seq_ge_12 y ε (k := k) (by omega)]
        ring

private lemma cusp54BorelG_deriv_lb {G : ℝ → ℝ} (hG_cd : ContDiffAt ℝ ∞ G 0)
    (hG_lt : ∀ k < 7, taylorCoeff G k = if k = 5 then 1 else 0) :
    ∃ δ > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d : ℕ,
      ∀ s : ℝ, |s| < δ → s ≠ 0 → c' * |s| ^ d ≤ deriv G s := by
  let H : ℝ → ℝ := fun s ↦ G s - s ^ 5
  have hH_cd : ContDiffAt ℝ ∞ H 0 := hG_cd.sub (contDiffAt_id.pow 5)
  obtain ⟨u, hu_cd, hu_eq, _, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_real (m := 6)
    (contDiffAt_deriv_infty hH_cd) fun j hj ↦ by
      rw [← iteratedDeriv_succ', ← taylorCoeff_eq_zero_iff]
      change taylorCoeff (fun s ↦ G s - s ^ 5) (j + 1) = 0
      rw [taylorCoeff_sub (hG_cd.of_le (by simp)) (by fun_prop), hG_lt (j + 1) (by omega),
        taylorCoeff_pow_nat 5 (j + 1), sub_self]
  let M : ℝ := |u 0| + 1
  obtain ⟨U, hU, hUc⟩ := hH_cd.contDiffOn (m := ((1 : ℕ) : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨r, _, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₀, _, hδ_ev⟩ := Metric.eventually_nhds_iff.mp (hu_eq.and
    (hu_cd.continuousAt.abs.tendsto.eventually (isOpen_Iio.mem_nhds (show |u 0| < M by linarith))))
  refine ⟨min (min r δ₀) (min 1 M⁻¹), by positivity, 4, by norm_num, 4, fun s hs _ ↦ ?_⟩
  obtain ⟨hHs, hu_s⟩ := hδ_ev (by
    simpa [Real.dist_eq] using hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hH_da : DifferentiableAt ℝ H s := ((hUc.mono hball).differentiableOn
    (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by
      simpa [Real.dist_eq] using hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))))
  have hG_add : deriv G s = 5 * s ^ 4 + deriv H s := by rw [show G = fun t : ℝ ↦ t ^ 5 + H t from
    funext fun t ↦ by simp [H], ((hasDerivAt_pow 5 s).fun_add hH_da.hasDerivAt).deriv]; norm_num
  have h2 : |s| ^ 2 * |u s| ≤ 1 := (mul_le_mul ((by nlinarith [abs_nonneg s,
      (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le] : |s| ^ 2 ≤ |s|).trans
      (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le) hu_s.le (abs_nonneg _)
    (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity : M ≠ 0))
  have hHs_bd : |deriv H s| ≤ |s| ^ 4 := by
    rw [hHs, abs_mul, abs_pow, show |s| ^ 6 * |u s| = |s| ^ 2 * |u s| * |s| ^ 4 by ring]
    simpa using mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg s) 4)
  linarith [hG_add, (neg_le_neg hHs_bd).trans (neg_abs_le (deriv H s)),
    show |s| ^ 4 = s ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]

private lemma cusp54_borel_elim {ε : ℝ} {Y : ℝ → ℝ} (hY : ContDiffAt ℝ ∞ Y 0)
    (hvan : ∀ k < 5, taylorCoeff Y k = 0) (h5 : taylorCoeff Y 5 = 1) (h6 : taylorCoeff Y 6 = 0)
    (h7 : taylorCoeff Y 7 = ε) (h11 : taylorCoeff Y 11 = ε * taylorCoeff Y 9) :
    IsCurveAEquivAt (fun s ↦ toLp 2 ![s ^ 4, Y s]) (gModel ε) 0 0 := by
  let y := taylorCoeff Y
  have hborel (s : ℕ → ℝ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ m, taylorCoeff F m = s m :=
    let ⟨F, hF_cd, hF_d⟩ :=
      ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun m ↦ (m ! : ℝ) * s m) 0
    ⟨F, hF_cd, fun m ↦ by simp [taylorCoeff_apply, hF_d m, Nat.factorial_ne_zero]⟩
  obtain ⟨A, hA_cd, hA_tc⟩ := hborel fun m ↦ cusp54Seq y ε (4 * m)
  obtain ⟨B, hB_cd, hB_tc⟩ := hborel fun m ↦ cusp54Seq y ε (4 * m + 5)
  obtain ⟨C, hC_cd, hC_tc⟩ := hborel fun m ↦ cusp54Seq y ε (4 * m + 10)
  obtain ⟨D, hD_cd, hD_tc⟩ := hborel fun m ↦ cusp54Seq y ε (4 * m + 15)
  have hA0 : A 0 = 0 := by simpa [iteratedDeriv_zero, cusp54Seq_lt_8] using hA_tc 0
  have hdA0 : deriv A 0 = 0 := by simpa [iteratedDeriv_one, cusp54Seq_lt_8] using hA_tc 1
  have hB0 : B 0 = 0 := by simpa [iteratedDeriv_zero, cusp54Seq_lt_8] using hB_tc 0
  let G : ℝ → ℝ := cusp54BorelG ε A B C D
  have hG_cd : ContDiffAt ℝ ∞ G 0 := (show ContDiff ℝ ∞ (fun s ↦ s ^ 5 + ε * s ^ 7 +
    A (s ^ 4) + (s ^ 5 + ε * s ^ 7) * B (s ^ 4) + (s ^ 5 + ε * s ^ 7) ^ 2 * C (s ^ 4) +
    (s ^ 5 + ε * s ^ 7) ^ 3 * D (s ^ 4)) by fun_prop).contDiffAt
  have hG_tc (k : ℕ) : taylorCoeff Y k = taylorCoeff G k :=
    (cusp54BorelG_taylorCoeff ε y hvan h5 h6 h7 h11 hA_cd hB_cd hC_cd hD_cd
      hA_tc hB_tc hC_tc hD_tc k).symm
  have hG0 : G 0 = 0 := by simp [G, cusp54BorelG, hA0]
  have hderiv_lb := cusp54BorelG_deriv_lb hG_cd fun k hk ↦ by
    rw [← hG_tc k]; rcases (by omega : k < 5 ∨ k = 5 ∨ k = 6) with hk5 | rfl | rfl <;>
      [rw [hvan k hk5, ite_eq_right_iff.mpr (by omega)]; rw [h5]; rw [h6]] <;> simp
  have hflat : IsCurveAEquivAt (fun s ↦ toLp 2 ![s ^ 4, Y s])
      (fun s ↦ toLp 2 ![s ^ 4, G s]) 0 0 :=
    (isCurveAEquivAt_of_flat_perturbation_snd (X := fun s : ℝ ↦ s ^ 4) (Y := G)
      (r₁ := fun _ ↦ 0) (r₂ := fun s ↦ Y s - G s) hG_cd hG0 contDiffAt_const
      (ContDiff.isFlatDerivAt_zero 0) (hY.sub hG_cd)
      (isFlatDerivAt_sub_of_taylorCoeff_eq hY hG_cd hG_tc) hderiv_lb).congr_left
      (Eventually.of_forall fun s ↦ by ext i; fin_cases i <;> simp)
  let Φ : ℝ² → ℝ² := fun p ↦ toLp 2 ![proj0 p, proj1 p + A (proj0 p) +
    proj1 p * B (proj0 p) + proj1 p ^ 2 * C (proj0 p) + proj1 p ^ 3 * D (proj0 p)]
  have hΦ_fd : HasFDerivAt Φ (ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² →L[ℝ] ℝ²) 0 := by
    have hda (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
        HasFDerivAt (fun p : ℝ² ↦ F (proj0 p)) (deriv F 0 • proj0) 0 :=
      ((hF.contDiffAt (x := (0 : ℝ)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp
        0 proj0.hasFDerivAt).congr_fderiv (by ext; simp [mul_comm])
    refine (hasFDerivAt_toLp_fin2 proj0.hasFDerivAt (by
      simpa [hB0, hdA0] using (((proj1.hasFDerivAt.fun_add (hda A hA_cd)).fun_add
        (proj1.hasFDerivAt.fun_mul (hda B hB_cd))).fun_add
        ((proj1.hasFDerivAt.pow 2).fun_mul (hda C hC_cd))).fun_add
        ((proj1.hasFDerivAt.pow 3).fun_mul (hda D hD_cd)))).congr_fderiv
      (by ext v i; fin_cases i <;> simp)
  have hΦ_eqv := isCurveAEquivAt_comp_target (f := gModel ε)
    (by ext i; fin_cases i <;> simp [gModel]) (by ext i; fin_cases i <;> simp [hA0])
    (contDiffAt_toLp_fin2 proj0.contDiff.contDiffAt (by fun_prop)) hΦ_fd
  rw [show Φ ∘ gModel ε = fun s ↦ toLp 2 ![s ^ 4, G s] by
    ext s i; fin_cases i <;> simp [Φ, gModel, G, cusp54BorelG]] at hΦ_eqv
  exact hflat.trans (contDiffAt_toLp_fin2 (contDiffAt_id.pow 4) hY).continuousAt
    (hΦ_eqv.symm (contDiff_gModel ε).continuous.continuousAt)

private lemma pow4_reparam_taylorCoeff_vanish {σ τ : ℝ → ℝ} {X : ℝ → ℝ} {d : ℕ}
    (hσ0 : σ 0 = 0) (hσ_cd : ContDiffAt ℝ ∞ σ 0) (hσ' : deriv σ 0 = 1)
    (hσX : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ^ 4 = X t) (hτ0 : τ 0 = 0) (hτ_cd : ContDiffAt ℝ ∞ τ 0)
    (hστ : ∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) = s)
    (hX_tc : ∀ j ≤ 4 + d, taylorCoeff X j = if j = 4 then 1 else 0) :
    (∀ j, 1 < j → j ≤ d + 1 → taylorCoeff σ j = 0) ∧
      ∀ j, 1 < j → j ≤ d + 1 → taylorCoeff τ j = 0 := by
  have hσ0' : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  have hσ1' : taylorCoeff σ 1 = 1 := by simpa [iteratedDeriv_one] using hσ'
  have hσ_z : ∀ j : ℕ, 1 < j → j ≤ d + 1 → taylorCoeff σ j = 0 := fun j hj1 hjd ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hj_eq := taylorCoeff_congr_eventuallyEq hσX (j + 3)
      rw [taylorCoeff_pow (hσ_cd.of_le (by simp)) 4, hX_tc (j + 3) (by omega),
        ite_eq_right_iff.mpr (by omega)] at hj_eq
      have hgap := (seqPow_of_gap hσ0' hσ1' (by omega : 1 ≤ j - 1)
        (fun i hi1 _ ↦ ih i (by omega) hi1 (by omega)) 4 (j + 3)).2 (by omega)
      rw [show j - 1 + 1 = j by omega] at hgap; rw [hgap] at hj_eq
      exact (mul_eq_zero.mp hj_eq).resolve_left (by norm_num)
  refine ⟨hσ_z, fun j hj1 hjd ↦ ?_⟩
  have hj_eq := taylorCoeff_congr_eventuallyEq hστ j
  rw [taylorCoeff_comp_eq_sum hσ_cd hτ_cd hτ0 j,
    show (fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 1 by ext; simp, taylorCoeff_pow_nat 1 j,
    ite_eq_right_iff.mpr (by omega), Finset.sum_eq_single 1] at hj_eq
  · rwa [hσ1', one_mul, seqPow_one] at hj_eq
  · intro m hm _; have := Finset.mem_range.mp hm
    rcases (by omega : m = 0 ∨ (1 < m ∧ m ≤ d + 1)) with rfl | ⟨hm_gt, hm_le⟩ <;>
      [rw [hσ0', zero_mul]; rw [hσ_z m hm_gt hm_le, zero_mul]]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h

private lemma taylorCoeff_comp_gap {Y sMap : ℝ → ℝ} (hY : ContDiffAt ℝ ∞ Y 0)
    (hs : ContDiffAt ℝ ∞ sMap 0) (hs0 : sMap 0 = 0) (hvan : ∀ m < 5, taylorCoeff Y m = 0)
    (hs_tc0 : taylorCoeff sMap 0 = 0) (hs_tc1 : taylorCoeff sMap 1 = 1) {d : ℕ} (hd : 1 ≤ d)
    (hs_gap : ∀ j, 1 < j → j < d + 1 → taylorCoeff sMap j = 0) :
    (∀ j < 5 + d, taylorCoeff (fun u ↦ Y (sMap u)) j = taylorCoeff Y j) ∧
      taylorCoeff (fun u ↦ Y (sMap u)) (5 + d) =
        5 * taylorCoeff Y 5 * taylorCoeff sMap (d + 1) + taylorCoeff Y (5 + d) := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [taylorCoeff_comp_eq_sum hY hs hs0 j, Finset.sum_eq_single j]
    · rw [seqPow_self hs_tc0 j, hs_tc1, one_pow, mul_one]
    · intro m hm hmj; have := Finset.mem_range.mp hm; by_cases hm5 : m < 5
      · rw [hvan m hm5, zero_mul]
      · rw [(seqPow_of_gap hs_tc0 hs_tc1 hd hs_gap m j).1 (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hmj), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h
  · rw [taylorCoeff_comp_eq_sum hY hs hs0 (5 + d), ← Finset.sum_subset (s₁ := {5, 5 + d})
      (fun m hm ↦ Finset.mem_range.mpr (by simp at hm; omega)) fun m hm hnot ↦ by
        have := Finset.mem_range.mp hm; simp only [Finset.mem_insert, Finset.mem_singleton,
          not_or] at hnot; by_cases hm5 : m < 5
        · rw [hvan m hm5, zero_mul]
        · rw [(seqPow_of_gap hs_tc0 hs_tc1 hd hs_gap m (5 + d)).1 (by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnot.2), mul_zero],
      Finset.sum_pair (by omega : (5 : ℕ) ≠ 5 + d), (seqPow_of_gap hs_tc0 hs_tc1 hd hs_gap 5
        (5 + d)).2 rfl, seqPow_self hs_tc0 (5 + d), hs_tc1, one_pow, mul_one]; ring

private lemma cusp54JetInvariant_linear_comp_reparam {k k' : ℝ → ℝ²} (hk : ContDiffAt ℝ ∞ k 0)
    (hvan : ∀ j < 4, iteratedDeriv j k 0 = 0) (L : ℝ² ≃L[ℝ] ℝ²) {sMap τ : ℝ → ℝ}
    (hs : ContDiffAt ℝ ∞ sMap 0) (hs0 : sMap 0 = 0) (hs' : deriv sMap 0 = 1)
    (hτ : ContDiffAt ℝ ∞ τ 0) (hτ0 : τ 0 = 0) (hτ' : deriv τ 0 = 1)
    (heq : k' =ᶠ[𝓝 (0 : ℝ)] (L ∘ k ∘ sMap) ∘ τ) :
    cusp54JetInvariant k' 0 = LinearMap.det L.toLinearMap ^ 2 * cusp54JetInvariant k 0 := by
  have hks_cd : ContDiffAt ℝ ∞ (k ∘ sMap) 0 := (hs0.symm ▸ hk).comp 0 hs
  have hLks_cd : ContDiffAt ℝ ∞ (L ∘ k ∘ sMap) 0 := L.contDiff.contDiffAt.comp 0 hks_cd
  have hks_van (j : ℕ) (hj : j < 4) : iteratedDeriv j (L ∘ k ∘ sMap) 0 = 0 := by
    rw [show L ∘ k ∘ sMap = (L : ℝ² →L[ℝ] ℝ²) ∘ (k ∘ sMap) from rfl,
      L.toContinuousLinearMap.iteratedDeriv_comp_left hks_cd (by simp : ((j : ℕ) : ℕ∞ω) ≤ ∞),
      (iteratedDeriv_comp_of_vanish hk hs hs0 hvan).1 j hj, map_zero]
  rw [show cusp54JetInvariant k' 0 = cusp54JetInvariant ((L ∘ k ∘ sMap) ∘ τ) 0 by
      simp only [cusp54JetInvariant_apply, heq.iteratedDeriv_eq 4, heq.iteratedDeriv_eq 5,
        heq.iteratedDeriv_eq 6, heq.iteratedDeriv_eq 7],
    cusp54JetInvariant_comp (hτ0.symm ▸ hLks_cd)
      (by rw [hτ0, ← iteratedDeriv_one]; exact hks_van 1 (by decide))
      (by rw [hτ0]; exact hks_van 2 (by decide)) (by rw [hτ0]; exact hks_van 3 (by decide)) hτ,
    hτ0, hτ', one_pow, one_mul, show L ∘ k ∘ sMap = (L : ℝ² →L[ℝ] ℝ²) ∘ (k ∘ sMap) from rfl,
    cusp54JetInvariant_linearMap L.toContinuousLinearMap hks_cd,
    cusp54JetInvariant_comp (hs0.symm ▸ hk)
      (by rw [hs0, ← iteratedDeriv_one]; exact hvan 1 (by decide))
      (by rw [hs0]; exact hvan 2 (by decide)) (by rw [hs0]; exact hvan 3 (by decide)) hs,
    hs0, hs', one_pow, one_mul]; rfl

private lemma exists_pow4_shear_elim {b : ℕ} (hb : b = 1 ∨ b = 2) {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0) (hvan : ∀ k < 5, taylorCoeff Y k = 0)
    (h5 : taylorCoeff Y 5 = 1) (c : ℝ) :
    let d := 5 * b - 4
    ∃ Y' : ℝ → ℝ, ContDiffAt ℝ ∞ Y' 0 ∧
      IsCurveAEquivAt (fun s ↦ toLp 2 ![s ^ 4, Y s]) (fun w ↦ toLp 2 ![w ^ 4, Y' w]) 0 0 ∧
      (∀ k < 5 + d, taylorCoeff Y' k = taylorCoeff Y k) ∧
      taylorCoeff Y' (5 + d) = 5 * c + taylorCoeff Y (5 + d) ∧
      (b = 1 → cusp54JetInvariant (fun w ↦ toLp 2 ![w ^ 4, Y' w]) 0 =
        cusp54JetInvariant (fun s ↦ toLp 2 ![s ^ 4, Y s]) 0) := by
  intro d; have hd_pos : 1 ≤ d := by rcases hb with rfl | rfl <;> decide
  have h5b : 5 * b = 4 + d := by rcases hb with rfl | rfl <;> decide
  let k : ℝ → ℝ² := fun s ↦ toLp 2 ![s ^ 4, Y s]
  have hk_cd : ContDiffAt ℝ ∞ k 0 := contDiffAt_toLp_fin2 (contDiffAt_id.pow 4) hY
  have hk0 : k 0 = 0 := by
    ext i; fin_cases i <;> [simp [k];
      simpa [k, iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y 0).mp (hvan 0 (by decide))]
  let sMap : ℝ → ℝ := fun u ↦ u + c * u ^ (d + 1); have hs0 : sMap 0 = 0 := by simp [sMap]
  have hs_cd : ContDiffAt ℝ ∞ sMap 0 := by dsimp only [sMap]; fun_prop
  have hs_deriv : deriv sMap 0 = 1 := by
    simpa [sMap, show d ≠ 0 by omega] using
      ((hasDerivAt_id (0 : ℝ)).fun_add ((hasDerivAt_pow (d + 1) (0 : ℝ)).const_mul c)).deriv
  let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![proj0 q - 4 * c * proj1 q ^ b, proj1 q]
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, show b ≠ 0 by omega]
  have hΦ_cd : ContDiffAt ℝ ∞ Φ 0 := contDiffAt_toLp_fin2 (by fun_prop) proj1.contDiff.contDiffAt
  let L_Φ := linearEquivOfBasis2 (toLp 2 ![1, 0])
    (toLp 2 ![if b = 1 then -4 * c else 0, 1]) (by simp)
  have hΦ_fd : HasFDerivAt Φ (L_Φ : ℝ² →L[ℝ] ℝ²) 0 := by
    have hpow : HasFDerivAt (fun q : ℝ² ↦ proj1 q ^ b) (if b = 1 then proj1 else 0) 0 := by
      rcases hb with rfl | rfl; · simpa using proj1.hasFDerivAt
      · convert (proj1.hasFDerivAt.pow 2) using 1; simp
    refine (hasFDerivAt_toLp_fin2 (proj0.hasFDerivAt.sub (hpow.const_mul (4 * c)))
      proj1.hasFDerivAt).congr_fderiv ?_
    ext v i; (fin_cases i <;> rcases hb with rfl | rfl <;>
      simp [L_Φ, linearEquivOfBasis2_apply]); ring
  let h_c : ℝ → ℝ² := Φ ∘ (k ∘ sMap); have hks0 : (k ∘ sMap) 0 = 0 := by simp [hs0, hk0]
  have hh_c_cd : ContDiffAt ℝ ∞ h_c 0 :=
    (hks0.symm ▸ hΦ_cd).comp 0 ((hs0.symm ▸ hk_cd).comp 0 hs_cd)
  let X₁ : ℝ → ℝ := fun u ↦ h_c u 0; let Y_mid : ℝ → ℝ := fun u ↦ Y (sMap u)
  have hY_mid_cd : ContDiffAt ℝ ∞ Y_mid 0 := (hs0.symm ▸ hY).comp 0 hs_cd
  have hs_tc (j : ℕ) :
      taylorCoeff sMap j = (if j = 1 then 1 else 0) + c * (if j = d + 1 then 1 else 0) := by
    rw [show sMap = fun u : ℝ ↦ u ^ 1 + c * u ^ (d + 1) by ext u; simp [sMap],
      taylorCoeff_add_of_infty (by fun_prop) (by fun_prop), taylorCoeff_const_mul,
      taylorCoeff_pow_nat 1 j, taylorCoeff_pow_nat (d + 1) j]
  have hs0_tc : taylorCoeff sMap 0 = 0 := by rw [hs_tc 0]; simp
  have hs1_tc : taylorCoeff sMap 1 = 1 := by rw [hs_tc 1]; simp [show d ≠ 0 by omega]
  have hs_gap (j : ℕ) (hj1 : 1 < j) (hj2 : j < d + 1) : taylorCoeff sMap j = 0 := by
    rw [hs_tc j]; simp [hj1.ne', hj2.ne]
  obtain ⟨hY_mid_tc, hY_mid_top⟩ :=
    taylorCoeff_comp_gap hY hs_cd hs0 hvan hs0_tc hs1_tc hd_pos hs_gap
  rw [h5, mul_one, hs_tc (d + 1), ite_eq_right_iff.mpr (by omega), zero_add,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hY_mid_top
  have hY_mid_van (m : ℕ) (hm : m < 5) := (hY_mid_tc m (by omega)).trans (hvan m hm)
  have hY_mid5 : taylorCoeff Y_mid 5 = 1 := (hY_mid_tc 5 (by omega)).trans h5
  have hX₁_tc (j : ℕ) (hj : j ≤ 4 + d) : taylorCoeff X₁ j = if j = 4 then 1 else 0 := by
    have hj_le : ((j : ℕ) : ℕ∞ω) ≤ ∞ := by simp
    rw [show X₁ = fun u ↦ sMap u ^ 4 - 4 * c * Y_mid u ^ b by ext u; simp [X₁, h_c, Φ, k, Y_mid],
      taylorCoeff_sub ((hs_cd.pow 4).of_le hj_le)
        ((contDiffAt_const.mul (hY_mid_cd.pow b)).of_le hj_le), taylorCoeff_const_mul,
      taylorCoeff_pow (hs_cd.of_le hj_le) 4, taylorCoeff_pow (hY_mid_cd.of_le hj_le) b,
      seqPow_ge_five_mul hY_mid_van b j (by omega), h5b, hY_mid5, one_pow]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [(seqPow_of_gap hs0_tc hs1_tc hd_pos hs_gap 4 j).1 hlt]; simp [hlt.ne]
    · rw [(seqPow_of_gap hs0_tc hs1_tc hd_pos hs_gap 4 (4 + d)).2 rfl, hs_tc (d + 1)]
      simp [show d ≠ 0 by omega]
  obtain ⟨σ, τ, hσ0, hσ_cd, hσ', hσX, hτ0, hτ_cd, hτ', hστ, hhtau⟩ :=
    exists_pow4_reparam_first_coord hh_c_cd
      (fun j hj ↦ (taylorCoeff_eq_zero_iff X₁ j).mp (by rw [hX₁_tc j (by omega)]; simp [hj.ne]))
      (by have h := hX₁_tc 4 (by omega); rw [taylorCoeff_apply] at h; norm_num at h; linarith)
  have ⟨_, hτ_zero⟩ := pow4_reparam_taylorCoeff_vanish hσ0 hσ_cd hσ' hσX hτ0 hτ_cd hστ hX₁_tc
  let Y' : ℝ → ℝ := fun w ↦ Y_mid (τ w)
  have hY'_cd : ContDiffAt ℝ ∞ Y' 0 := (hτ0.symm ▸ hY_mid_cd).comp 0 hτ_cd
  have ⟨hY'_tc, _⟩ := taylorCoeff_comp_gap hY_mid_cd hτ_cd hτ0 hY_mid_van
    (by simpa [iteratedDeriv_zero] using hτ0) (by simpa [iteratedDeriv_one] using hτ')
    (by omega : 1 ≤ d + 1) (fun i hi1 _ ↦ hτ_zero i hi1 (by omega))
  have hk'_eq : (fun w ↦ h_c (τ w)) =ᶠ[𝓝 (0 : ℝ)] fun w ↦ toLp 2 ![w ^ 4, Y' w] := hhtau.mono
    fun w hw ↦ by dsimp only; rw [hw]; ext i; fin_cases i <;> simp [Y', Y_mid, h_c, Φ, k]
  refine ⟨Y', hY'_cd, (((isCurveAEquivAt_comp_refl hk_cd hs0 hs_cd (hs_deriv ▸ one_ne_zero)).trans
    hk_cd.continuousAt (isCurveAEquivAt_comp_target hks0 hΦ0 (by simpa [hks0] using hΦ_cd)
      (by simpa [hks0] using hΦ_fd))).trans hk_cd.continuousAt
      (isCurveAEquivAt_comp_refl hh_c_cd hτ0 hτ_cd (hτ' ▸ one_ne_zero))).congr_right hk'_eq,
    fun j hj ↦ (hY'_tc j (by omega)).trans (hY_mid_tc j hj),
    (hY'_tc (5 + d) (by omega)).trans hY_mid_top, fun hb1 ↦ ?_⟩
  have hk_van : ∀ j < 4, iteratedDeriv j k 0 = 0 := fun j hj ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor
    · rw [← iteratedDeriv_coord hk_cd 0 j, show (fun t ↦ k t 0) = fun s ↦ s ^ 4 from rfl,
        iteratedDeriv_fun_pow_zero]; simp [show j ≠ 4 by omega]
    · rw [← iteratedDeriv_coord hk_cd 1 j]
      exact (taylorCoeff_eq_zero_iff Y j).mp (hvan j (by omega))
  have hΦ_lin : Φ = (L_Φ : ℝ² → ℝ²) := by
    ext q i; (fin_cases i <;> simp [Φ, L_Φ, linearEquivOfBasis2_apply, hb1]); ring
  have hdet_one : LinearMap.det L_Φ.toLinearMap = 1 := by
    simpa [L_Φ, linearEquivOfBasis2_apply, hb1] using
      (curveDet2_linearMap L_Φ.toLinearMap (toLp 2 ![1, 0]) (toLp 2 ![0, 1])).symm
  rw [cusp54JetInvariant_linear_comp_reparam hk_cd hk_van L_Φ hs_cd hs0 hs_deriv hτ_cd hτ0 hτ'
      (hk'_eq.symm.mono fun w hw ↦ by rw [← hΦ_lin]; exact hw), hdet_one, one_pow, one_mul]

private lemma cusp54_step1_normalize {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀)
    (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0) (h3 : iteratedDeriv 3 f t₀ = 0)
    (hdet : curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0) :
    ∃ Y₀ : ℝ → ℝ, ContDiffAt ℝ ∞ Y₀ 0 ∧ (∀ k < 5, taylorCoeff Y₀ k = 0) ∧
      taylorCoeff Y₀ 5 = 1 ∧ IsCurveAEquivAt f (fun s ↦ toLp 2 ![s ^ 4, Y₀ s]) t₀ 0 ∧
      ∃ c₀ > (0 : ℝ),
        cusp54JetInvariant (fun s ↦ toLp 2 ![s ^ 4, Y₀ s]) 0 = c₀ * cusp54JetInvariant f t₀ := by
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := shift_contDiffAt hf
  let L₀ : ℝ² ≃L[ℝ] ℝ² := linearEquivOfBasis2 ((24 : ℝ)⁻¹ • iteratedDeriv 4 f t₀)
    ((120 : ℝ)⁻¹ • iteratedDeriv 5 f t₀) (by
      rw [curveDet2_smul_left, curveDet2_smul_right]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hdet))
  let h : ℝ → ℝ² := L₀.symm ∘ f₀
  have hh_cd : ContDiffAt ℝ ∞ h 0 := L₀.symm.contDiff.contDiffAt.comp 0 hf₀_cd
  have hh_d (k : ℕ) (hk : 1 ≤ k) : iteratedDeriv k h 0 = L₀.symm (iteratedDeriv k f t₀) := by
    rw [show h = (L₀.symm : ℝ² →L[ℝ] ℝ²) ∘ f₀ from rfl,
      L₀.symm.toContinuousLinearMap.iteratedDeriv_comp_left hf₀_cd
        (by simp : ((k : ℕ) : ℕ∞ω) ≤ ∞), iteratedDeriv_shift_zero f t₀ hk]; rfl
  have hf₀_van : ∀ k < 4, iteratedDeriv k f₀ 0 = 0 := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk1; · simp [iteratedDeriv_zero, f₀]
    rw [iteratedDeriv_shift_zero f t₀ hk1]
    interval_cases k <;> [rwa [iteratedDeriv_one]; exact h2; exact h3]
  have hh_van : ∀ k < 4, iteratedDeriv k h 0 = 0 := fun k hk ↦ by
    rw [show h = (L₀.symm : ℝ² →L[ℝ] ℝ²) ∘ f₀ from rfl,
      L₀.symm.toContinuousLinearMap.iteratedDeriv_comp_left hf₀_cd
        (by simp : ((k : ℕ) : ℕ∞ω) ≤ ∞), hf₀_van k hk, map_zero]
  have hh4 : iteratedDeriv 4 h 0 = (24 : ℝ) • toLp 2 ![1, 0] := by
    rw [hh_d 4 (by decide), show iteratedDeriv 4 f t₀ = (24 : ℝ) • L₀ (toLp 2 ![1, 0]) by
      simp [L₀, linearEquivOfBasis2_apply], map_smul, L₀.symm_apply_apply]
  have hh5 : iteratedDeriv 5 h 0 = (120 : ℝ) • toLp 2 ![0, 1] := by
    rw [hh_d 5 (by decide), show iteratedDeriv 5 f t₀ = (120 : ℝ) • L₀ (toLp 2 ![0, 1]) by
      simp [L₀, linearEquivOfBasis2_apply], map_smul, L₀.symm_apply_apply]
  obtain ⟨_, τ₀, _, _, _, _, hτ₀0, hτ₀_cd, hτ₀', _, hhtau₀⟩ := exists_pow4_reparam_first_coord
    hh_cd (fun k hk ↦ by rw [iteratedDeriv_coord hh_cd 0 k, hh_van k hk]; simp)
    (by rw [iteratedDeriv_coord hh_cd 0 4, hh4]; simp)
  have hh₁_cd := contDiffAt_coord hh_cd 1
  have hh₁_van : ∀ k < 5, taylorCoeff (fun t ↦ h t 1) k = 0 := fun k hk ↦ by
    rw [taylorCoeff_eq_zero_iff, iteratedDeriv_coord hh_cd 1 k]
    rcases (by omega : k < 4 ∨ k = 4) with hk4 | rfl <;> [rw [hh_van k hk4]; rw [hh4]] <;> simp
  let Y₀ : ℝ → ℝ := fun s ↦ h (τ₀ s) 1
  have hY₀_init := taylorCoeff_comp_of_vanish hh₁_cd hτ₀_cd hτ₀0 hh₁_van
  have hY₀5 : taylorCoeff Y₀ 5 = 1 := by
    rw [hY₀_init.2, taylorCoeff_apply, iteratedDeriv_coord hh_cd 1 5, hh5, hτ₀']; norm_num
  refine ⟨Y₀, (hτ₀0.symm ▸ hh₁_cd).comp 0 hτ₀_cd, hY₀_init.1, hY₀5,
    ((isCurveAEquivAt_shift f t₀).trans hf.continuousAt (isCurveAEquivAt_comp_linear L₀.symm
      (by simp))).trans hf.continuousAt ((isCurveAEquivAt_comp_refl hh_cd hτ₀0 hτ₀_cd
      (hτ₀' ▸ one_ne_zero)).congr_right hhtau₀), LinearMap.det L₀.symm.toLinearMap ^ 2,
    sq_pos_of_ne_zero (det_equiv_ne_zero L₀.symm), ?_⟩
  rw [cusp54JetInvariant_linear_comp_reparam hf₀_cd hf₀_van L₀.symm contDiffAt_id rfl (deriv_id 0)
    hτ₀_cd hτ₀0 hτ₀' (hhtau₀.mono fun s hw ↦ hw.symm)]
  have hsh (k : ℕ) (hk : 1 ≤ k) := iteratedDeriv_shift_zero f t₀ hk
  simp only [f₀, cusp54JetInvariant_apply, hsh 4 (by decide), hsh 5 (by decide),
    hsh 6 (by decide), hsh 7 (by decide)]

private lemma cusp54_step3_scale {ε : ℝ} {Y₁ : ℝ → ℝ} (hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0)
    (hvan : ∀ k < 5, taylorCoeff Y₁ k = 0) (h5 : taylorCoeff Y₁ 5 = 1)
    (h6 : taylorCoeff Y₁ 6 = 0) (hsign : (ε = 0 ∧ taylorCoeff Y₁ 7 = 0) ∨
      (ε = 1 ∧ 0 < taylorCoeff Y₁ 7) ∨ (ε = -1 ∧ taylorCoeff Y₁ 7 < 0)) :
    ∃ Y₂ : ℝ → ℝ, ContDiffAt ℝ ∞ Y₂ 0 ∧ (∀ k < 5, taylorCoeff Y₂ k = 0) ∧
      taylorCoeff Y₂ 5 = 1 ∧ taylorCoeff Y₂ 6 = 0 ∧ taylorCoeff Y₂ 7 = ε ∧
      IsCurveAEquivAt (fun w ↦ toLp 2 ![w ^ 4, Y₁ w]) (fun v ↦ toLp 2 ![v ^ 4, Y₂ v]) 0 0 := by
  let a₇ : ℝ := taylorCoeff Y₁ 7; let μ : ℝ := if ε = 0 then 1 else √|a₇|
  have hμ_pos : 0 < μ := by
    rcases hsign with ⟨rfl, _⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> dsimp only [μ, a₇]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact one_pos
    · rw [ite_eq_right_iff.mpr (by norm_num)]; exact Real.sqrt_pos.mpr (abs_pos.mpr ha.ne')
    · rw [ite_eq_right_iff.mpr (by norm_num)]; exact Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)
  have hμ_sq : a₇ = ε * μ ^ 2 := by
    rcases hsign with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> dsimp only [μ, a₇]
    · rw [zero_mul]; exact ha
    · rw [ite_eq_right_iff.mpr (by norm_num), one_mul, Real.sq_sqrt (abs_nonneg _), abs_of_pos ha]
    · rw [ite_eq_right_iff.mpr (by norm_num), Real.sq_sqrt (abs_nonneg _), abs_of_neg ha]; ring
  let L_μ := linearEquivOfBasis2 (toLp 2 ![μ ^ 4, 0]) (toLp 2 ![0, μ ^ 5])
    (by simp [curveDet2_apply, pow_ne_zero _ hμ_pos.ne'])
  have hL_μ_app (q : ℝ²) : L_μ q = toLp 2 ![μ ^ 4 * q 0, μ ^ 5 * q 1] := by
    ext i; fin_cases i <;> simp [L_μ, linearEquivOfBasis2_apply, mul_comm]
  let Y₂ : ℝ → ℝ := fun v ↦ μ ^ 5 * Y₁ (μ⁻¹ * v)
  have hY₂_tc (k : ℕ) : taylorCoeff Y₂ k = μ ^ 5 * (μ⁻¹) ^ k * taylorCoeff Y₁ k := by
    dsimp only [Y₂]; rw [taylorCoeff_const_mul, taylorCoeff_apply, taylorCoeff_apply,
      congrFun (TauCeti.iteratedDeriv_comp_mul_left k μ⁻¹ Y₁) 0]
    simp only [mul_zero, smul_eq_mul]; ring
  let k₁ : ℝ → ℝ² := fun w ↦ toLp 2 ![w ^ 4, Y₁ w]; let σ : ℝ → ℝ := fun v ↦ μ⁻¹ * v
  have hk₁_cd : ContDiffAt ℝ ∞ k₁ 0 := contDiffAt_toLp_fin2 (contDiffAt_id.pow 4) hY₁_cd
  have hσ_cd : ContDiffAt ℝ ∞ σ 0 := contDiffAt_const.mul contDiffAt_id
  have hk₁0 : k₁ 0 = 0 := by
    ext i; fin_cases i <;> [simp [k₁];
      simpa [k₁, iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y₁ 0).mp (hvan 0 (by decide))]
  have e2 := isCurveAEquivAt_comp_refl (L_μ.contDiff.contDiffAt.comp 0 hk₁_cd) (by simp [σ]) hσ_cd
    (by simp [σ, inv_ne_zero hμ_pos.ne'] : deriv σ 0 ≠ 0)
  rw [show (L_μ ∘ k₁) ∘ σ = fun v ↦ toLp 2 ![v ^ 4, Y₂ v] by ext v i; fin_cases i <;>
    [simp [k₁, σ, hL_μ_app, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ_pos.ne'];
      simp [k₁, σ, hL_μ_app, Y₂]]] at e2
  refine ⟨Y₂, contDiffAt_const.mul ((by simpa : ContDiffAt ℝ ∞ Y₁ (μ⁻¹ * 0)).comp 0 hσ_cd),
    fun k hk ↦ by rw [hY₂_tc k, hvan k hk, mul_zero],
    by rw [hY₂_tc 5, h5, mul_one, ← mul_pow, mul_inv_cancel₀ hμ_pos.ne', one_pow],
    by rw [hY₂_tc 6, h6, mul_zero],
    by rw [hY₂_tc 7]; change μ ^ 5 * (μ⁻¹) ^ 7 * a₇ = ε; rw [hμ_sq]; field_simp [hμ_pos.ne'],
    (isCurveAEquivAt_comp_linear L_μ hk₁0).trans hk₁_cd.continuousAt e2⟩

private lemma cusp54_gModel_suff {ε : ℝ} {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀)
    (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0) (h3 : iteratedDeriv 3 f t₀ = 0)
    (hdet : curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0)
    (hinv : (ε = 0 ∧ cusp54JetInvariant f t₀ = 0) ∨ (ε = 1 ∧ 0 < cusp54JetInvariant f t₀) ∨
      (ε = -1 ∧ cusp54JetInvariant f t₀ < 0)) : IsCurveAEquivAt f (gModel ε) t₀ 0 := by
  obtain ⟨Y₀, hY₀_cd, hY₀_van, hY₀5, heqv₀, c₀, hc₀, hk₀_inv⟩ :=
    cusp54_step1_normalize hf h1 h2 h3 hdet
  obtain ⟨Y₁, hY₁_cd, heqv₁, hY₁_lt, hY₁_6, hk₁_inv⟩ :=
    exists_pow4_shear_elim (Or.inl rfl) hY₀_cd hY₀_van hY₀5 (-taylorCoeff Y₀ 6 / 5)
  have hY₁_van : ∀ k < 5, taylorCoeff Y₁ k = 0 := fun k hk ↦
    (hY₁_lt k (by omega)).trans (hY₀_van k hk)
  have hY₁5 : taylorCoeff Y₁ 5 = 1 := (hY₁_lt 5 (by decide)).trans hY₀5
  have hY₁6 : taylorCoeff Y₁ 6 = 0 := by dsimp at hY₁_6; linarith
  have ha₇_eq : 20901888000 * taylorCoeff Y₁ 7 = c₀ * cusp54JetInvariant f t₀ := by
    rw [← cusp54JetInvariant_pow4 hY₁_cd hY₁_van hY₁5 hY₁6, hk₁_inv rfl, hk₀_inv]
  have hsign : (ε = 0 ∧ taylorCoeff Y₁ 7 = 0) ∨ (ε = 1 ∧ 0 < taylorCoeff Y₁ 7) ∨
      (ε = -1 ∧ taylorCoeff Y₁ 7 < 0) := by
    rcases hinv with ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨rfl, h0⟩
    · exact Or.inl ⟨rfl, by rw [h0, mul_zero] at ha₇_eq; linarith⟩
    · exact Or.inr (Or.inl ⟨rfl, by linarith [mul_pos hc₀ h0]⟩)
    · exact Or.inr (Or.inr ⟨rfl, by linarith [mul_neg_of_pos_of_neg hc₀ h0]⟩)
  obtain ⟨Y₂, hY₂_cd, hY₂_van, hY₂5, hY₂6, hY₂7, heqv₂⟩ :=
    cusp54_step3_scale hY₁_cd hY₁_van hY₁5 hY₁6 hsign
  obtain ⟨Y₃, hY₃_cd, heqv₃, hY₃_lt, hY₃_11, _⟩ := exists_pow4_shear_elim (Or.inr rfl)
    hY₂_cd hY₂_van hY₂5 ((ε * taylorCoeff Y₂ 9 - taylorCoeff Y₂ 11) / 5)
  exact (((heqv₀.trans hf.continuousAt heqv₁).trans hf.continuousAt heqv₂).trans
    hf.continuousAt heqv₃).trans hf.continuousAt (cusp54_borel_elim hY₃_cd
      (fun k hk ↦ (hY₃_lt k (by omega)).trans (hY₂_van k hk)) ((hY₃_lt 5 (by decide)).trans hY₂5)
      ((hY₃_lt 6 (by decide)).trans hY₂6) ((hY₃_lt 7 (by decide)).trans hY₂7)
      (by dsimp at hY₃_11; rw [hY₃_lt 9 (by decide)]; linarith))

private lemma isCusp54_gModel_iff (ε : ℝ) (hε : ε = 0 ∨ ε = 1 ∨ ε = -1)
    {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCurveAEquivAt f (gModel ε) t₀ 0 ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧
      iteratedDeriv 2 f t₀ = 0 ∧ iteratedDeriv 3 f t₀ = 0 ∧
      curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 ∧
      ((ε = 0 ∧ cusp54JetInvariant f t₀ = 0) ∨ (ε = 1 ∧ 0 < cusp54JetInvariant f t₀) ∨
        (ε = -1 ∧ cusp54JetInvariant f t₀ < 0)) := by
  constructor
  · intro h; obtain ⟨hcd, h1, h2, h3, hdet, c, hc, hinv⟩ := cusp54_gModel_nec ε hf h
    refine ⟨hcd, h1, h2, h3, hdet, ?_⟩; rcases hε with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using hinv⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [hinv, mul_one]; exact hc⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [hinv]; linarith⟩)
  · intro ⟨hcd, h1, h2, h3, hdet, hinv⟩; exact cusp54_gModel_suff hcd h1 h2 h3 hdet hinv

/-- **Smooth $(4, 5)$-cusp finite-jet classification**: a continuous planar curve germ $(f, t_0)$
is locally smoothly $\mathcal{A}$-equivalent to $(t^4, t^5)$ at $0$ if and only if $f$ is
$C^\infty$ at $t_0$, $f'(t_0) = f''(t_0) = f'''(t_0) = 0$, $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq
0$, and `cusp54JetInvariant f t₀ = 0`. -/
theorem isCusp54At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp54At f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ = 0 ∧ curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 ∧
      cusp54JetInvariant f t₀ = 0 := by
  rw [isCusp54At_def, ← gModel_zero_eq, isCusp54_gModel_iff 0 (Or.inl rfl) hf]; norm_num

/-- **Positive smooth $(4, 5)$-cusp finite-jet classification**: $(f, t_0)$ is locally smoothly
$\mathcal{A}$-equivalent to $(t^4, t^5 + t^7)$ at $0$ if and only if $f$ is $C^\infty$ at $t_0$,
$f'(t_0) = f''(t_0) = f'''(t_0) = 0$, $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$, and
`0 < cusp54JetInvariant f t₀`. -/
theorem isCusp54PlusAt_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp54PlusAt f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ = 0 ∧ curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 ∧
      0 < cusp54JetInvariant f t₀ := by
  rw [isCusp54PlusAt_def, ← gModel_one_eq, isCusp54_gModel_iff 1 (Or.inr (Or.inl rfl)) hf]
  norm_num

/-- **Negative smooth $(4, 5)$-cusp finite-jet classification**: $(f, t_0)$ is locally smoothly
$\mathcal{A}$-equivalent to $(t^4, t^5 - t^7)$ at $0$ if and only if $f$ is $C^\infty$ at $t_0$,
$f'(t_0) = f''(t_0) = f'''(t_0) = 0$, $\det(f^{(4)}(t_0), f^{(5)}(t_0)) \neq 0$, and
`cusp54JetInvariant f t₀ < 0`. -/
theorem isCusp54MinusAt_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp54MinusAt f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ = 0 ∧ curveDet2 (iteratedDeriv 4 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 ∧
      cusp54JetInvariant f t₀ < 0 := by
  rw [isCusp54MinusAt_def, ← gModel_neg_one_eq, isCusp54_gModel_iff (-1) (Or.inr (Or.inr rfl)) hf]
  norm_num

end SmoothSufficiency

/-! ### 4. Smooth model witnesses and separation -/

section Witnesses

/-- The canonical polynomial curve `cuspModel 4 5` is a smooth $(4, 5)$-cusp at $0$. -/
theorem isCusp54At_cuspModel : IsCusp54At (cuspModel 4 5) 0 :=
  (isCusp54At_def _ _).mpr (IsCurveAEquivAt.refl _ 0)

/-- The positive normal-form model `cuspFiveFourPlusModel` is a positive smooth $(4, 5)$-cusp
at $0$. -/
theorem isCusp54PlusAt_model : IsCusp54PlusAt cuspFiveFourPlusModel 0 :=
  (isCusp54PlusAt_def _ _).mpr (IsCurveAEquivAt.refl _ 0)

/-- The negative normal-form model `cuspFiveFourMinusModel` is a negative smooth $(4, 5)$-cusp
at $0$. -/
theorem isCusp54MinusAt_model : IsCusp54MinusAt cuspFiveFourMinusModel 0 :=
  (isCusp54MinusAt_def _ _).mpr (IsCurveAEquivAt.refl _ 0)

/-- The positive model $t \mapsto (t^4, t^5 + t^7)$ is not smoothly $\mathcal{A}$-equivalent to
$(t^4, t^5)$ at $0$. -/
theorem not_isCusp54At_plus_model : ¬ IsCusp54At cuspFiveFourPlusModel 0 := fun h ↦ by
  have h0 :=
    ((isCusp54At_iff contDiff_cuspFiveFourPlusModel.continuous.continuousAt).mp h).2.2.2.2.2
  rw [← gModel_one_eq, cusp54JetInvariant_gModel_zero 1] at h0; norm_num at h0

/-- The negative model $t \mapsto (t^4, t^5 - t^7)$ is not a positive smooth $(4, 5)$-cusp
at $0$. -/
theorem not_isCusp54PlusAt_minus_model : ¬ IsCusp54PlusAt cuspFiveFourMinusModel 0 := fun h ↦ by
  have h0 :=
    ((isCusp54PlusAt_iff contDiff_cuspFiveFourMinusModel.continuous.continuousAt).mp h).2.2.2.2.2
  rw [← gModel_neg_one_eq, cusp54JetInvariant_gModel_zero (-1)] at h0; norm_num at h0

end Witnesses

end WaveFront

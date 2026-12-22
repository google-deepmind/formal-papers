/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Local Representation, Constant-Rank, and Lyusternik Theorems in Banach Spaces

This module formalizes the local representation theorem, the constant-rank theorem, tangent-cone
characterization of level sets, and Lyusternik's level-set metric-regularity and tangent-cone
theorems for $C^r$ ($r \ge 1$) maps $H : E \to F$ between real Banach spaces:

1. **Complemented projections**: canonical isomorphism `complProdEquiv` and continuous linear
   projections `complProjFst` and `complProjSnd` for closed complementary submodules `P` and `Q`
   of a Banach space, together with their `@[simp]` evaluation, decomposition, and kernel API.
2. **Local representation theorem** (`exists_local_representation_of_split`,
   Abraham–Marsden–Ratiu Theorem 2.5.14): for a $C^n$ ($1 \le n$) map $H : U \to F$ near $x_0$
   with closed complemented splittings $E = E_1 \oplus \ker DH(x_0)$ and
   $F = \mathrm{range}\,DH(x_0) \oplus F_2$, there exist a $C^n$ chart
   $\psi : F_1 \times E_2 \to E$ around $x_0$ and a $C^n$ map $\eta : F_1 \times E_2 \to F_2$
   with $H(\psi(w, e)) = w + \eta(w, e)$ and $D\eta(\psi^{-1}(x_0)) = 0$.
3. **Equivalence of constant-rank hypotheses**
   (`eventually_restrict_bijective_iff_range_disjoint`): near $x_0$, bijectivity of
   $DH(x)|_{E_1} : E_1 \to \mathrm{range}\,DH(x)$ is equivalent to the transversality condition
   $\mathrm{range}\,DH(x) \cap F_2 = \{0\}$ (Blot 2020).
4. **Banach constant-rank theorem** (`exists_rank_theorem_charts_of_range_disjoint` and
   `exists_rank_theorem_charts_of_restrict_bijective`, Abraham–Marsden–Ratiu Theorem 2.5.15):
   under either equivalent constant-rank condition near $x_0$, $\eta(w, e)$ is locally
   independent of $e$ on a product of open balls and a second $C^n$ chart
   $\varphi : F \to F_1 \times F_2$ flattens $H$ to $(\varphi \circ H \circ \psi)(w, e) = (w, 0)$.
5. **Local level-set reduction, tangent cones, and Lyusternik's theorem**:
   - `exists_nhds_levelSet_eq_proj_levelSet` and `exists_nhds_levelSet_eq_proj_levelSet_zero`:
     near $x_0$, $H(x) = H(x_0)$ reduces to $\pi_1(H(x)) = \pi_1(H(x_0))$.
   - `exists_levelSet_curve_of_mem_ker` and `posTangentConeAt_levelSet_eq_ker`,
     `posTangentConeAt_levelSet_eq_ker'` (Blot 2020 Proposition 3.4): every
     $d \in \ker DH(x_0)$ is realized by a $C^n$ curve in the level set, and the positive
     tangent cone at $x_0$ equals $\ker DH(x_0)$.
   - `lyusternik_tangent_and_distance_of_hasStrictFDerivAt` and `lyusternik_tangent_and_distance`:
     when $DH(x_0)$ is surjective (without assuming $\ker DH(x_0)$ is complemented), the positive
     tangent cone of $\{x \in U \mid H(x) = H(x_0)\}$ at $x_0$ equals $\ker DH(x_0)$ and $H$
     satisfies the linear distance bound $\|r(\xi)\| \le K \|H(\xi) - H(x_0)\|$ to the level set.
6. **Non-vacuity and sharpness witnesses**:
   - `exists_rank_theorem_charts_cubic_witness`: concrete non-surjective constant-rank map
     $H(x_1, x_2) = (x_1^2, x_2, x_1^3 + x_2)$ at $(1, 0)$.
   - `exists_rank_theorem_charts_prod_sq_witness`: infinite-dimensional nontrivial-kernel
     non-surjective constant-rank witness $H(t, e) = (t, t^2)$ on $\mathbb{R} \times E_2$ for any
     nontrivial real Banach space $E_2$.
   - `sharpness_rank_jump_sq_witness`: rank-jump map $H(x) = (0, x^2)$ at $0$ showing the
     constant-rank assumption $\mathrm{range}\,DH(x) \cap F_2 = \{0\}$ near $x_0$ is essential.

## Main declarations

* `Calculus.complProdEquiv`, `Calculus.complProjFst`, `Calculus.complProjSnd`
* `Calculus.exists_local_representation_of_split`
* `Calculus.eventually_restrict_bijective_iff_range_disjoint`
* `Calculus.exists_rank_theorem_charts_of_range_disjoint`,
  `Calculus.exists_rank_theorem_charts_of_restrict_bijective`
* `Calculus.exists_nhds_levelSet_eq_proj_levelSet`,
  `Calculus.exists_nhds_levelSet_eq_proj_levelSet_zero`
* `Calculus.exists_levelSet_curve_of_mem_ker`
* `Calculus.posTangentConeAt_levelSet_eq_ker`, `Calculus.posTangentConeAt_levelSet_eq_ker'`
* `Calculus.lyusternik_tangent_and_distance_of_hasStrictFDerivAt`,
  `Calculus.lyusternik_tangent_and_distance`
* `Calculus.exists_rank_theorem_charts_cubic_witness`,
  `Calculus.exists_rank_theorem_charts_prod_sq_witness`,
  `Calculus.sharpness_rank_jump_sq_witness`

## References

* R. Abraham, J. E. Marsden, T. Ratiu, *Manifolds, Tensor Analysis, and Applications*, 2nd ed.,
  Springer, 1988, Theorems 2.5.14 and 2.5.15.
* J. Blot, *On the Clarke tangent cone and constant rank in Banach spaces*, Optimization 2020,
  Proposition 3.4.
* Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski,
  *Mangasarian-Fromovitz-type constraint qualification and optimality conditions for smooth
  infinite programming problems*, arXiv:2412.19642 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff NNReal

namespace Calculus

/-! ### 1. Continuous Projections of Closed Complemented Subspaces -/

section ComplementedProjections

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {P Q : Submodule 𝕜 E} (hcompl : IsCompl P Q)
  (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set E))

/-- Canonical continuous linear equivalence `(P × Q) ≃L[𝕜] E` induced by two closed
complementary submodules of a Banach space. -/
def complProdEquiv : (P × Q) ≃L[𝕜] E :=
  P.prodEquivOfIsTopCompl Q (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ)

/-- First continuous linear projection `E →L[𝕜] P` along `Q` for two closed complementary
submodules of a Banach space. -/
def complProjFst : E →L[𝕜] P :=
  P.projectionOntoL Q (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ)

/-- Second continuous linear projection `E →L[𝕜] Q` along `P` for two closed complementary
submodules of a Banach space. -/
def complProjSnd : E →L[𝕜] Q :=
  Q.projectionOntoL P (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm

/-- Definitional unfolding of `Calculus.complProdEquiv`. -/
theorem complProdEquiv_def :
    complProdEquiv hcompl hP hQ =
      P.prodEquivOfIsTopCompl Q (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) := rfl

/-- Definitional unfolding of `Calculus.complProjFst`. -/
theorem complProjFst_def :
    complProjFst hcompl hP hQ =
      P.projectionOntoL Q (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) := rfl

/-- Definitional unfolding of `Calculus.complProjSnd`. -/
theorem complProjSnd_def :
    complProjSnd hcompl hP hQ =
      Q.projectionOntoL P (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm := rfl

@[simp, grind =]
theorem complProdEquiv_apply (p : P × Q) :
    complProdEquiv hcompl hP hQ p = (p.1 : E) + p.2 := rfl

@[simp, grind =]
theorem complProdEquiv_symm_apply (x : E) :
    (complProdEquiv hcompl hP hQ).symm x =
      (complProjFst hcompl hP hQ x, complProjSnd hcompl hP hQ x) :=
  Submodule.prodEquivOfIsTopCompl_symm_apply
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) x

@[simp]
theorem complProjFst_add_complProjSnd (x : E) :
    (complProjFst hcompl hP hQ x : E) + complProjSnd hcompl hP hQ x = x :=
  Submodule.projectionL_add_projectionL_eq_self
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) x

@[simp]
theorem complProjFst_coe (u : P) : complProjFst hcompl hP hQ (u : E) = u :=
  Submodule.projectionOntoL_apply_left (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) u

@[simp]
theorem complProjSnd_coe (v : Q) : complProjSnd hcompl hP hQ (v : E) = v :=
  Submodule.projectionOntoL_apply_left
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm v

@[simp]
theorem complProjFst_of_mem {x : E} (hx : x ∈ P) :
    (complProjFst hcompl hP hQ x : E) = x := by
  simpa using congrArg Subtype.val (complProjFst_coe hcompl hP hQ ⟨x, hx⟩)

@[simp]
theorem complProjSnd_of_mem {x : E} (hx : x ∈ Q) :
    (complProjSnd hcompl hP hQ x : E) = x := by
  simpa using congrArg Subtype.val (complProjSnd_coe hcompl hP hQ ⟨x, hx⟩)

@[simp]
theorem complProjFst_of_mem_snd {x : E} (hx : x ∈ Q) :
    complProjFst hcompl hP hQ x = 0 :=
  Submodule.projectionOntoL_apply_eq_zero_of_mem_right
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ) hx

@[simp]
theorem complProjSnd_of_mem_fst {x : E} (hx : x ∈ P) :
    complProjSnd hcompl hP hQ x = 0 :=
  Submodule.projectionOntoL_apply_eq_zero_of_mem_right
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm hx

@[simp, grind =]
theorem complProjFst_eq_zero_iff_mem_snd {x : E} :
    complProjFst hcompl hP hQ x = 0 ↔ x ∈ Q :=
  Submodule.projectionOntoL_apply_eq_zero_iff
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ)

@[simp, grind =]
theorem complProjSnd_eq_zero_iff_mem_fst {x : E} :
    complProjSnd hcompl hP hQ x = 0 ↔ x ∈ P :=
  Submodule.projectionOntoL_apply_eq_zero_iff
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm

/-- `complProjFst` is surjective onto `P`. -/
theorem complProjFst_surjective : Function.Surjective (complProjFst hcompl hP hQ) :=
  Submodule.projectionOntoL_surjective (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ)

/-- `complProjSnd` is surjective onto `Q`. -/
theorem complProjSnd_surjective : Function.Surjective (complProjSnd hcompl hP hQ) :=
  Submodule.projectionOntoL_surjective
    (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm

/-- The kernel of `complProjFst` is `Q`. -/
theorem ker_complProjFst :
    LinearMap.ker (complProjFst hcompl hP hQ : E →ₗ[𝕜] P) = Q :=
  Submodule.ker_projectionOntoL (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ)

/-- The kernel of `complProjSnd` is `P`. -/
theorem ker_complProjSnd :
    LinearMap.ker (complProjSnd hcompl hP hQ : E →ₗ[𝕜] Q) = P :=
  Submodule.ker_projectionOntoL (Submodule.IsCompl.isTopCompl_of_isClosed hcompl hP hQ).symm

end ComplementedProjections

/-! ### 2. Local Representation Theorem (Abraham–Marsden–Ratiu Theorem 2.5.14) -/

section BanachSplit

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- By the Banach open mapping theorem, the restriction of `π₁ ∘ T₀` to `E₁` is a continuous
linear equivalence `E₁ ≃L[ℝ] F₁` whenever `E = E₁ ⊕ ker T₀` and `F = range T₀ ⊕ F₂`. -/
private noncomputable def splitFstEquiv {T₀ : E →L[ℝ] F}
    {E₁ E₂ : Submodule ℝ E} (hEcompl : IsCompl E₁ E₂)
    (hE₁cl : IsClosed (E₁ : Set E)) (hE₂ker : E₂ = LinearMap.ker T₀.toLinearMap)
    {F₁ F₂ : Submodule ℝ F} (hFcompl : IsCompl F₁ F₂)
    (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range T₀.toLinearMap) : E₁ ≃L[ℝ] F₁ :=
  have := hE₁cl.completeSpace_coe
  let π₁ : F →L[ℝ] F₁ := complProjFst hFcompl hF₁cl hF₂cl
  let B₀ : E₁ →L[ℝ] F₁ := (π₁.comp T₀).comp E₁.subtypeL
  have hker : LinearMap.ker (B₀ : E₁ →ₗ[ℝ] F₁) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    have hTu_mem : T₀ (u : E) ∈ F₁ :=
      hF₁rng ▸ LinearMap.mem_range_self T₀.toLinearMap (u : E)
    have hTu_eq : (π₁ (T₀ (u : E)) : F) = T₀ (u : E) :=
      complProjFst_of_mem hFcompl hF₁cl hF₂cl hTu_mem
    have hTu_zero : T₀ (u : E) = 0 := by
      have hval : (π₁ (T₀ (u : E)) : F) = 0 := by simpa [B₀] using congrArg Subtype.val hu
      rw [← hTu_eq, hval]
    have hu_E₂ : (u : E) ∈ E₂ := hE₂ker ▸ (LinearMap.mem_ker.mpr hTu_zero)
    have hu_bot : (u : E) ∈ E₁ ⊓ E₂ := ⟨u.property, hu_E₂⟩
    rw [hEcompl.disjoint.eq_bot, Submodule.mem_bot] at hu_bot
    exact Subtype.ext hu_bot
  have hrange : LinearMap.range (B₀ : E₁ →ₗ[ℝ] F₁) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    have hw_rng : (w : F) ∈ LinearMap.range T₀.toLinearMap := hF₁rng ▸ w.property
    obtain ⟨v, hv⟩ := hw_rng
    have hE₂cl : IsClosed (E₂ : Set E) := by
      rw [hE₂ker]
      exact T₀.isClosed_ker
    let q₁ := complProjFst hEcompl hE₁cl hE₂cl
    let q₂ := complProjSnd hEcompl hE₁cl hE₂cl
    have hq₂_zero : T₀ (q₂ v : E) = 0 :=
      LinearMap.mem_ker.mp (hE₂ker ▸ (q₂ v).property)
    have hTq₁ : T₀ (q₁ v : E) = (w : F) := by
      have hsum : (q₁ v : E) + q₂ v = v := complProjFst_add_complProjSnd hEcompl hE₁cl hE₂cl v
      calc T₀ (q₁ v : E) = T₀ (q₁ v : E) + T₀ (q₂ v : E) := by rw [hq₂_zero, add_zero]
        _ = T₀ ((q₁ v : E) + q₂ v) := (map_add T₀ _ _).symm
        _ = T₀ v := by rw [hsum]
        _ = (w : F) := hv
    refine ⟨q₁ v, ?_⟩
    change π₁ (T₀ (q₁ v : E)) = w
    rw [hTq₁]
    exact complProjFst_coe hFcompl hF₁cl hF₂cl w
  ContinuousLinearEquiv.ofBijective B₀ hker hrange

private theorem splitFstEquiv_apply {T₀ : E →L[ℝ] F}
    {E₁ E₂ : Submodule ℝ E} (hEcompl : IsCompl E₁ E₂)
    (hE₁cl : IsClosed (E₁ : Set E)) (hE₂ker : E₂ = LinearMap.ker T₀.toLinearMap)
    {F₁ F₂ : Submodule ℝ F} (hFcompl : IsCompl F₁ F₂)
    (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range T₀.toLinearMap) (u : E₁) :
    splitFstEquiv hEcompl hE₁cl hE₂ker hFcompl hF₁cl hF₂cl hF₁rng u =
      complProjFst hFcompl hF₁cl hF₂cl (T₀ u) := rfl

/-- **Local Representation Theorem** (Abraham–Marsden–Ratiu Theorem 2.5.14): let `H : E → F` be
`C^n` (`1 ≤ n`) on an open set `U ∋ x₀` between real Banach spaces, with closed complemented
splittings `E = E₁ ⊕ E₂` (`E₂ = ker DH(x₀)`) and `F = F₁ ⊕ F₂` (`F₁ = range DH(x₀)`). Then there
exist an open partial homeomorphism `ψ : F₁ × E₂ → E` around `x₀` inside `U` and a map
`η : F₁ × E₂ → F₂`, both `C^n` (together with `ψ.symm`), such that
`H (ψ (w, e)) = w + η (w, e)` on `ψ.source` and `Dη(ψ⁻¹(x₀)) = 0`. -/
theorem exists_local_representation_of_split
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ n H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap) :
    ∃ (ψ : OpenPartialHomeomorph (F₁ × E₂) E) (η : F₁ × E₂ → F₂),
      ψ.target ⊆ U ∧ x₀ ∈ ψ.target ∧
      ContDiffOn ℝ n ψ ψ.source ∧ ContDiffOn ℝ n ψ.symm ψ.target ∧
      ContDiffOn ℝ n η ψ.source ∧
      (∀ p ∈ ψ.source, H (ψ p) = (p.1 : F) + (η p : F)) ∧
      (∀ p ∈ ψ.source, complProjFst hFcompl hF₁cl hF₂cl (H (ψ p)) = p.1) ∧
      (∀ p ∈ ψ.source, complProjSnd hFcompl hF₁cl hF₂cl (H (ψ p)) = η p) ∧
      (∀ p ∈ ψ.source, complProjSnd hEcompl hE₁cl hE₂cl (ψ p) = p.2) ∧
      HasFDerivAt η (0 : F₁ × E₂ →L[ℝ] F₂) (ψ.symm x₀) ∧ fderiv ℝ η (ψ.symm x₀) = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hE₁_cs : CompleteSpace E₁ := hE₁cl.completeSpace_coe
  have hE₂_cs : CompleteSpace E₂ := hE₂cl.completeSpace_coe
  have hF₁_cs : CompleteSpace F₁ := hF₁cl.completeSpace_coe
  have hF₂_cs : CompleteSpace F₂ := hF₂cl.completeSpace_coe
  let T₀ := fderiv ℝ H x₀
  let q₁ := complProjFst hEcompl hE₁cl hE₂cl
  let q₂ := complProjSnd hEcompl hE₁cl hE₂cl
  let π₁ := complProjFst hFcompl hF₁cl hF₂cl
  let π₂ := complProjSnd hFcompl hF₁cl hF₂cl
  let eE := complProdEquiv hEcompl hE₁cl hE₂cl
  let L₁ : E₁ ≃L[ℝ] F₁ :=
    splitFstEquiv hEcompl hE₁cl hE₂ker hFcompl hF₁cl hF₂cl hF₁rng
  let A : E ≃L[ℝ] (F₁ × E₂) :=
    eE.symm.trans (L₁.prodCongr (ContinuousLinearEquiv.refl ℝ E₂))
  let Φ : E → F₁ × E₂ := fun x ↦ (π₁ (H x), q₂ x)
  have hΦ_contDiff : ContDiffOn ℝ n Φ U :=
    (π₁.contDiff.comp_contDiffOn hH).prodMk q₂.contDiff.contDiffOn
  have hH_fderiv : HasFDerivAt H T₀ x₀ :=
    ((hH.differentiableOn hn0).differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
  have hΦ_fderiv : HasFDerivAt Φ (A : E →L[ℝ] F₁ × E₂) x₀ := by
    have hraw : HasFDerivAt Φ ((π₁.comp T₀).prod q₂) x₀ :=
      (π₁.hasFDerivAt.comp x₀ hH_fderiv).prodMk q₂.hasFDerivAt
    refine hraw.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · have hq₂x : T₀ (q₂ x : E) = 0 := LinearMap.mem_ker.mp (hE₂ker ▸ (q₂ x).property)
      have hsum : (q₁ x : E) + q₂ x = x := complProjFst_add_complProjSnd hEcompl hE₁cl hE₂cl x
      have hTq₁ : T₀ (q₁ x : E) = T₀ x := by
        calc T₀ (q₁ x : E) = T₀ (q₁ x : E) + T₀ (q₂ x : E) := by rw [hq₂x, add_zero]
          _ = T₀ ((q₁ x : E) + q₂ x) := (map_add T₀ _ _).symm
          _ = T₀ x := by rw [hsum]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, A, ContinuousLinearEquiv.trans_apply, eE,
        complProdEquiv_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.refl_apply, L₁, splitFstEquiv_apply, π₁]
      rw [hTq₁]
    · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, A,
        ContinuousLinearEquiv.trans_apply, eE, complProdEquiv_symm_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply, q₂]
  obtain ⟨Θ, hΘ_eq, hx₀Θ, hΘU, hΘsymm_C⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_contDiff hU hx₀ hn
      (e := A) hΦ_fderiv.fderiv.symm
  let ψ : OpenPartialHomeomorph (F₁ × E₂) E := Θ.symm
  let η : F₁ × E₂ → F₂ := fun p ↦ π₂ (H (ψ p))
  have hψ_target : ψ.target ⊆ U := hΘU
  have hx₀ψ : x₀ ∈ ψ.target := hx₀Θ
  have hψ_C : ContDiffOn ℝ n ψ ψ.source := hΘsymm_C
  have hψsymm_C : ContDiffOn ℝ n ψ.symm ψ.target := by
    refine hΦ_contDiff.mono hΘU |>.congr fun x _ ↦ ?_
    simp [ψ, hΘ_eq]
  have hη_C : ContDiffOn ℝ n η ψ.source :=
    π₂.contDiff.comp_contDiffOn (hH.comp hψ_C fun p hp ↦ hψ_target (ψ.map_source hp))
  have hπ₁_eq : ∀ p ∈ ψ.source, π₁ (H (ψ p)) = p.1 := fun p hp ↦ by
    have hrt : Θ (ψ p) = p := Θ.right_inv hp
    have hΦp : Φ (ψ p) = p := by simpa [hΘ_eq] using hrt
    exact congrArg Prod.fst hΦp
  have hq₂_eq : ∀ p ∈ ψ.source, q₂ (ψ p) = p.2 := fun p hp ↦ by
    have hrt : Θ (ψ p) = p := Θ.right_inv hp
    have hΦp : Φ (ψ p) = p := by simpa [hΘ_eq] using hrt
    exact congrArg Prod.snd hΦp
  have hrep : ∀ p ∈ ψ.source, H (ψ p) = (p.1 : F) + (η p : F) := fun p hp ↦ by
    have hsum := complProjFst_add_complProjSnd hFcompl hF₁cl hF₂cl (H (ψ p))
    simpa [π₁, π₂, η, hπ₁_eq p hp] using hsum.symm
  have hη_fderiv : HasFDerivAt η (0 : F₁ × E₂ →L[ℝ] F₂) (ψ.symm x₀) := by
    have hp₀ : ψ.symm x₀ ∈ ψ.source := ψ.map_target hx₀ψ
    have hψ_symm_x₀ : ψ (ψ.symm x₀) = x₀ := ψ.right_inv hx₀ψ
    have hψ_fd : HasFDerivAt ψ (A.symm : F₁ × E₂ →L[ℝ] E) (ψ.symm x₀) := by
      refine Θ.hasFDerivAt_symm hp₀ (f' := A) ?_
      change HasFDerivAt Θ (A : E →L[ℝ] F₁ × E₂) (ψ (ψ.symm x₀))
      rw [hψ_symm_x₀, hΘ_eq]
      exact hΦ_fderiv
    have hH_fd : HasFDerivAt H T₀ (ψ (ψ.symm x₀)) := by
      rw [hψ_symm_x₀]
      exact hH_fderiv
    have hcomp : HasFDerivAt η (π₂.comp (T₀.comp (A.symm : F₁ × E₂ →L[ℝ] E))) (ψ.symm x₀) :=
      π₂.hasFDerivAt.comp (ψ.symm x₀) (hH_fd.comp (ψ.symm x₀) hψ_fd)
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    have hAsymm : (A.symm p : E) = (L₁.symm p.1 : E) + (p.2 : E) := by
      simp [A, eE, complProdEquiv_apply]
    have hp₂_ker : T₀ (p.2 : E) = 0 := LinearMap.mem_ker.mp (hE₂ker ▸ p.2.property)
    have hT₁_rng : T₀ (L₁.symm p.1 : E) ∈ F₁ :=
      (SetLike.ext_iff.mp hF₁rng _).mpr (LinearMap.mem_range_self T₀.toLinearMap _)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, zero_apply]
    rw [hAsymm, map_add, hp₂_ker, add_zero]
    exact complProjSnd_of_mem_fst hFcompl hF₁cl hF₂cl hT₁_rng
  refine ⟨ψ, η, hψ_target, hx₀ψ, hψ_C, hψsymm_C, hη_C, hrep, hπ₁_eq, fun _ _ ↦ rfl,
    hq₂_eq, hη_fderiv, hη_fderiv.fderiv⟩

/-! ### 3. Equivalence of Constant-Rank Hypotheses -/

/-- **Equivalence of Constant-Rank Hypotheses**: for a `C^1` map `H : U → F` around `x₀` with
closed complemented splittings `E = E₁ ⊕ ker DH(x₀)` and `F = range DH(x₀) ⊕ F₂`, the
restriction `DH(x)|_{E₁} : E₁ → range DH(x)` is eventually bijective near `x₀` if and only if
`range DH(x) ⊓ F₂ = ⊥` eventually near `x₀`. -/
theorem eventually_restrict_bijective_iff_range_disjoint
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (_hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap) :
    (∀ᶠ x in 𝓝 x₀, Function.Bijective
      (fun v : E₁ ↦
        (⟨fderiv ℝ H x v, LinearMap.mem_range_self (fderiv ℝ H x).toLinearMap (v : E)⟩ :
          LinearMap.range (fderiv ℝ H x).toLinearMap))) ↔
      (∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) := by
  have hE₁_cs : CompleteSpace E₁ := hE₁cl.completeSpace_coe
  have hF₁_cs : CompleteSpace F₁ := hF₁cl.completeSpace_coe
  let π₁ : F →L[ℝ] F₁ := complProjFst hFcompl hF₁cl hF₂cl
  let L₁ : E₁ ≃L[ℝ] F₁ :=
    splitFstEquiv hEcompl hE₁cl hE₂ker hFcompl hF₁cl hF₂cl hF₁rng
  let B : E → (E₁ →L[ℝ] F₁) := fun x ↦ (π₁.comp (fderiv ℝ H x)).comp E₁.subtypeL
  have hB_inv : ∀ᶠ x in 𝓝 x₀, (B x).IsInvertible := by
    rcases subsingleton_or_nontrivial E₁ with hE₁_sub | hE₁_nt
    · have hF₁_sub : Subsingleton F₁ := by
        have : Subsingleton E₁ := hE₁_sub
        exact L₁.symm.injective.subsingleton
      refine Eventually.of_forall fun x ↦ ?_
      have hBL : B x = (L₁ : E₁ →L[ℝ] F₁) := by
        apply ContinuousLinearMap.ext
        intro v
        exact @Subsingleton.elim _ hF₁_sub _ _
      rw [hBL]
      exact ContinuousLinearMap.isInvertible_equiv
    · have hF₁_nt : Nontrivial F₁ := L₁.injective.nontrivial
      have hsymm_ne : (L₁.symm : F₁ →L[ℝ] E₁) ≠ 0 := by
        intro h0
        obtain ⟨y, hy⟩ := exists_ne (0 : F₁)
        have hzero : (L₁.symm : F₁ →L[ℝ] E₁) y = (L₁.symm : F₁ →L[ℝ] E₁) 0 := by simp [h0]
        exact hy (L₁.symm.injective hzero)
      have hsymm_pos : 0 < ‖(L₁.symm : F₁ →L[ℝ] E₁)‖₊⁻¹ :=
        inv_pos.mpr (nnNorm_pos.mpr hsymm_ne)
      have hcont_fd : ContinuousAt (fderiv ℝ H) x₀ :=
        (hH.contDiffAt (hU.mem_nhds hx₀)).continuousAt_fderiv one_ne_zero
      let compOp : (E →L[ℝ] F) →L[ℝ] (E₁ →L[ℝ] F₁) :=
        ((ContinuousLinearMap.compL ℝ E₁ F F₁) π₁).comp
          ((ContinuousLinearMap.compL ℝ E₁ E F).flip E₁.subtypeL)
      have hB_cont : ContinuousAt B x₀ := compOp.continuous.continuousAt.comp hcont_fd
      have hBx₀ : B x₀ = (L₁ : E₁ →L[ℝ] F₁) := by
        ext v
        rfl
      have hball : ∀ᶠ x in 𝓝 x₀,
          ‖B x - (L₁ : E₁ →L[ℝ] F₁)‖₊ < ‖(L₁.symm : F₁ →L[ℝ] E₁)‖₊⁻¹ := by
        have hlt : {T : E₁ →L[ℝ] F₁ | ‖T - (L₁ : E₁ →L[ℝ] F₁)‖₊ <
            ‖(L₁.symm : F₁ →L[ℝ] E₁)‖₊⁻¹} ∈ 𝓝 (B x₀) := by
          rw [hBx₀]
          exact (isOpen_lt (continuous_nnNorm.comp (continuous_id.sub continuous_const))
            continuous_const).mem_nhds (by simpa using hsymm_pos)
        exact hB_cont.preimage_mem_nhds hlt
      exact hball.mono fun x hx ↦ ContinuousLinearMap.isInvertible_of_norm_sub_lt L₁ hx
  refine Filter.eventually_congr (hB_inv.mono fun x hx ↦ ?_)
  constructor
  · intro hbij
    rw [Submodule.eq_bot_iff]
    rintro y ⟨⟨v, hv⟩, hyF₂⟩
    obtain ⟨u, hu⟩ := hbij.surjective ⟨y, ⟨v, hv⟩⟩
    have hu_eq : fderiv ℝ H x (u : E) = y := congrArg Subtype.val hu
    have hBu : B x u = 0 := by
      change π₁ (fderiv ℝ H x (u : E)) = 0
      rw [hu_eq]
      exact complProjFst_of_mem_snd hFcompl hF₁cl hF₂cl hyF₂
    have hu0 : u = 0 := hx.injective (by simpa using hBu)
    rw [← hu_eq, hu0, ZeroMemClass.coe_zero, map_zero]
  · intro hdisj
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun ⟨y, ⟨v, hv⟩⟩ ↦ ?_⟩
    · have hu' : fderiv ℝ H x (u₁ : E) = fderiv ℝ H x (u₂ : E) := congrArg Subtype.val hu
      have hBu : B x u₁ = B x u₂ := by
        change π₁ (fderiv ℝ H x (u₁ : E)) = π₁ (fderiv ℝ H x (u₂ : E))
        rw [hu']
      exact hx.injective hBu
    · obtain ⟨u, hu⟩ := hx.surjective (π₁ y)
      have hdiff_rng :
          y - fderiv ℝ H x (u : E) ∈ LinearMap.range (fderiv ℝ H x).toLinearMap := by
        rw [← hv]
        exact Submodule.sub_mem _ (LinearMap.mem_range_self (fderiv ℝ H x).toLinearMap v)
          (LinearMap.mem_range_self (fderiv ℝ H x).toLinearMap (u : E))
      have hdiff_F₂ : y - fderiv ℝ H x (u : E) ∈ F₂ := by
        rw [← complProjFst_eq_zero_iff_mem_snd hFcompl hF₁cl hF₂cl, map_sub]
        change π₁ y - B x u = 0
        rw [hu, sub_self]
      have hdiff_zero : y - fderiv ℝ H x (u : E) = 0 := by
        have hmem :
            y - fderiv ℝ H x (u : E) ∈ LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ :=
          ⟨hdiff_rng, hdiff_F₂⟩
        rwa [hdisj, Submodule.mem_bot] at hmem
      refine ⟨u, Subtype.ext ?_⟩
      exact (sub_eq_zero.mp hdiff_zero).symm

/-! ### 4. Banach Constant-Rank Theorem (Abraham–Marsden–Ratiu Theorem 2.5.15) -/

omit [CompleteSpace E] [CompleteSpace F] in
private theorem eta_const_on_ball_of_range_disjoint
    {n : WithTop ℕ∞} (hn0 : n ≠ 0) {H : E → F} {U : Set E} (hU : IsOpen U)
    (hH : ContDiffOn ℝ n H U) {E₂ : Submodule ℝ E} {F₁ F₂ : Submodule ℝ F}
    {ψ₀ : OpenPartialHomeomorph (F₁ × E₂) E} {η : F₁ × E₂ → F₂}
    (hψ₀_target : ψ₀.target ⊆ U) (hψ₀_C : ContDiffOn ℝ n ψ₀ ψ₀.source)
    (hη_C : ContDiffOn ℝ n η ψ₀.source)
    (hrep₀ : ∀ p ∈ ψ₀.source, H (ψ₀ p) = (p.1 : F) + (η p : F))
    {w₀ : F₁} {e₀ : E₂} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hS_sub : Metric.ball w₀ r₁ ×ˢ Metric.ball e₀ r₂ ⊆ ψ₀.source)
    (hS_disj : ∀ p ∈ Metric.ball w₀ r₁ ×ˢ Metric.ball e₀ r₂,
      LinearMap.range (fderiv ℝ H (ψ₀ p)).toLinearMap ⊓ F₂ = ⊥) :
    ∀ w ∈ Metric.ball w₀ r₁, ∀ e ∈ Metric.ball e₀ r₂, η (w, e) = η (w, e₀) := by
  intro w hw e he
  let ηw : E₂ → F₂ := fun e' ↦ η (w, e')
  have hηw_diff : DifferentiableOn ℝ ηw (Metric.ball e₀ r₂) := fun e' he' ↦ by
    have hη_at : DifferentiableAt ℝ η (w, e') :=
      (hη_C.differentiableOn hn0).differentiableAt (ψ₀.open_source.mem_nhds (hS_sub ⟨hw, he'⟩))
    have hinj : HasFDerivAt (fun x : E₂ ↦ (w, x)) (ContinuousLinearMap.inr ℝ F₁ E₂) e' :=
      (hasFDerivAt_const w e').prodMk (hasFDerivAt_id e')
    exact (hη_at.comp e' hinj.differentiableAt).differentiableWithinAt
  have hηw_zero : ∀ e' ∈ Metric.ball e₀ r₂, fderivWithin ℝ ηw (Metric.ball e₀ r₂) e' = 0 := by
    intro e' he'
    rw [fderivWithin_of_isOpen Metric.isOpen_ball he']
    have hp' : (w, e') ∈ Metric.ball w₀ r₁ ×ˢ Metric.ball e₀ r₂ := ⟨hw, he'⟩
    have hp'₀ : (w, e') ∈ ψ₀.source := hS_sub hp'
    have hψ_at : HasFDerivAt ψ₀ (fderiv ℝ ψ₀ (w, e')) (w, e') :=
      ((hψ₀_C.differentiableOn hn0).differentiableAt
        (ψ₀.open_source.mem_nhds hp'₀)).hasFDerivAt
    have hH_at : HasFDerivAt H (fderiv ℝ H (ψ₀ (w, e'))) (ψ₀ (w, e')) :=
      ((hH.differentiableOn hn0).differentiableAt
        (hU.mem_nhds (hψ₀_target (ψ₀.map_source hp'₀)))).hasFDerivAt
    have hη_at : HasFDerivAt η (fderiv ℝ η (w, e')) (w, e') :=
      ((hη_C.differentiableOn hn0).differentiableAt (ψ₀.open_source.mem_nhds hp'₀)).hasFDerivAt
    have hinj : HasFDerivAt (fun x : E₂ ↦ (w, x)) (ContinuousLinearMap.inr ℝ F₁ E₂) e' :=
      (hasFDerivAt_const w e').prodMk (hasFDerivAt_id e')
    have hLHS : HasFDerivAt (fun x : E₂ ↦ H (ψ₀ (w, x)))
        (fderiv ℝ H (ψ₀ (w, e')) ∘L fderiv ℝ ψ₀ (w, e') ∘L ContinuousLinearMap.inr ℝ F₁ E₂) e' :=
      hH_at.comp e' (hψ_at.comp e' hinj)
    have hRHS : HasFDerivAt (fun x : E₂ ↦ (w : F) + (η (w, x) : F))
        (F₂.subtypeL ∘L fderiv ℝ η (w, e') ∘L ContinuousLinearMap.inr ℝ F₁ E₂) e' :=
      ((hasFDerivAt_const (w : F) e').add
        (F₂.subtypeL.hasFDerivAt.comp e' (hη_at.comp e' hinj))).congr_fderiv (zero_add _)
    have hEq : (fun x : E₂ ↦ H (ψ₀ (w, x))) =ᶠ[𝓝 e']
        (fun x : E₂ ↦ (w : F) + (η (w, x) : F)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds he'] with x hx
      exact hrep₀ (w, x) (hS_sub ⟨hw, hx⟩)
    have hfd_eq := (hLHS.congr_of_eventuallyEq hEq.symm).unique hRHS
    have hηw_fd : HasFDerivAt ηw (fderiv ℝ η (w, e') ∘L ContinuousLinearMap.inr ℝ F₁ E₂) e' :=
      hη_at.comp e' hinj
    rw [hηw_fd.fderiv]
    ext v
    have hv_eq : fderiv ℝ H (ψ₀ (w, e'))
        (fderiv ℝ ψ₀ (w, e') (ContinuousLinearMap.inr ℝ F₁ E₂ v)) =
        ((fderiv ℝ η (w, e') (ContinuousLinearMap.inr ℝ F₁ E₂ v) : F₂) : F) := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hfd_eq.symm v |>.symm
    have hv_mem : ((fderiv ℝ η (w, e') (ContinuousLinearMap.inr ℝ F₁ E₂ v) : F₂) : F) ∈
        LinearMap.range (fderiv ℝ H (ψ₀ (w, e'))).toLinearMap ⊓ F₂ := by
      refine ⟨?_, SetLike.coe_mem _⟩
      rw [← hv_eq]
      exact LinearMap.mem_range_self (fderiv ℝ H (ψ₀ (w, e'))).toLinearMap _
    rw [hS_disj (w, e') hp', Submodule.mem_bot] at hv_mem
    simpa using hv_mem
  exact (convex_ball e₀ r₂).is_const_of_fderivWithin_eq_zero hηw_diff hηw_zero he
    (Metric.mem_ball_self hr₂)

/-- **Banach Constant-Rank Theorem** (Abraham–Marsden–Ratiu Theorem 2.5.15; range-disjointness
formulation): under the hypotheses of `exists_local_representation_of_split`, if additionally
`range DH(x) ⊓ F₂ = ⊥` holds eventually near `x₀`, then `ψ` may be chosen with domain
`B₁ ×ˢ B₂ = Metric.ball w₀ r₁ ×ˢ Metric.ball e₀ r₂` such that `η (w, e)` is independent of `e`
and a second `C^n` chart `φ : F → F₁ × F₂` flattens `H` to `φ (H (ψ (w, e))) = (w, 0)`. -/
theorem exists_rank_theorem_charts_of_range_disjoint
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ n H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) :
    ∃ (ψ : OpenPartialHomeomorph (F₁ × E₂) E)
        (φ : OpenPartialHomeomorph F (F₁ × F₂)) (η : F₁ × E₂ → F₂),
      ψ.target ⊆ U ∧ x₀ ∈ ψ.target ∧
      ContDiffOn ℝ n ψ ψ.source ∧ ContDiffOn ℝ n ψ.symm ψ.target ∧
      ContDiffOn ℝ n η ψ.source ∧
      (∀ p ∈ ψ.source, H (ψ p) = (p.1 : F) + (η p : F)) ∧
      (∀ p ∈ ψ.source, complProjFst hFcompl hF₁cl hF₂cl (H (ψ p)) = p.1) ∧
      (∀ p ∈ ψ.source, complProjSnd hFcompl hF₁cl hF₂cl (H (ψ p)) = η p) ∧
      (∀ p ∈ ψ.source, complProjSnd hEcompl hE₁cl hE₂cl (ψ p) = p.2) ∧
      HasFDerivAt η (0 : F₁ × E₂ →L[ℝ] F₂) (ψ.symm x₀) ∧ fderiv ℝ η (ψ.symm x₀) = 0 ∧
      H x₀ ∈ φ.source ∧ MapsTo H ψ.target φ.source ∧
      ContDiffOn ℝ n φ φ.source ∧ ContDiffOn ℝ n φ.symm φ.target ∧
      (∀ p ∈ ψ.source, φ (H (ψ p)) = (p.1, 0)) ∧
      (∃ r₁ > 0, ∃ r₂ > 0,
        ψ.source = Metric.ball (ψ.symm x₀).1 r₁ ×ˢ Metric.ball (ψ.symm x₀).2 r₂) ∧
      (∀ w e e', (w, e) ∈ ψ.source → (w, e') ∈ ψ.source → η (w, e) = η (w, e')) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  obtain ⟨ψ₀, η, hψ₀_target, hx₀ψ₀, hψ₀_C, hψ₀symm_C, hη_C, hrep₀, hπ₁₀, hπ₂₀, hq₂₀, hη_fd,
    hη_fd0⟩ :=
    exists_local_representation_of_split hn hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
      hFcompl hF₁cl hF₂cl hF₁rng
  let w₀ : F₁ := (ψ₀.symm x₀).1
  let e₀ : E₂ := (ψ₀.symm x₀).2
  have hp₀ : (w₀, e₀) ∈ ψ₀.source := ψ₀.map_target hx₀ψ₀
  have hψ₀_at : ψ₀ (w₀, e₀) = x₀ := ψ₀.right_inv hx₀ψ₀
  have hnhds_disj : ψ₀.source ∩
      {p : F₁ × E₂ | LinearMap.range (fderiv ℝ H (ψ₀ p)).toLinearMap ⊓ F₂ = ⊥} ∈ 𝓝 (w₀, e₀) := by
    refine inter_mem (ψ₀.open_source.mem_nhds hp₀) ?_
    have hcont : ContinuousAt ψ₀ (w₀, e₀) := ψ₀.continuousAt hp₀
    rw [← hψ₀_at] at hdisj
    exact hcont.tendsto.eventually hdisj
  rw [nhds_prod_eq] at hnhds_disj
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩ := mem_prod_iff.mp hnhds_disj
  obtain ⟨r₁, hr₁, hB₁_sub⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨r₂, hr₂, hB₂_sub⟩ := Metric.mem_nhds_iff.mp hs₂
  let B₁ : Set F₁ := Metric.ball w₀ r₁
  let B₂ : Set E₂ := Metric.ball e₀ r₂
  have hS_sub : B₁ ×ˢ B₂ ⊆ ψ₀.source := fun p hp ↦
    (hs_sub ⟨hB₁_sub hp.1, hB₂_sub hp.2⟩).1
  have hS_disj : ∀ p ∈ B₁ ×ˢ B₂,
      LinearMap.range (fderiv ℝ H (ψ₀ p)).toLinearMap ⊓ F₂ = ⊥ := fun p hp ↦
    (hs_sub ⟨hB₁_sub hp.1, hB₂_sub hp.2⟩).2
  let ψ : OpenPartialHomeomorph (F₁ × E₂) E :=
    ψ₀.restrOpen (B₁ ×ˢ B₂) (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hψ_source : ψ.source = B₁ ×ˢ B₂ := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hS_sub
  have hψ_sub : ψ.source ⊆ ψ₀.source := hψ_source ▸ hS_sub
  have hx₀ψ : x₀ ∈ ψ.target :=
    ⟨hx₀ψ₀, Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₂⟩
  have hη_indep_e₀ : ∀ w ∈ B₁, ∀ e ∈ B₂, η (w, e) = η (w, e₀) :=
    eta_const_on_ball_of_range_disjoint hn0 hU hH hψ₀_target hψ₀_C hη_C hrep₀ hr₂ hS_sub hS_disj
  let π₁ := complProjFst hFcompl hF₁cl hF₂cl
  let π₂ := complProjSnd hFcompl hF₁cl hF₂cl
  have hη_slice_C : ContDiffOn ℝ n (fun w : F₁ ↦ η (w, e₀)) B₁ := by
    refine hη_C.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw ↦ ?_
    exact hS_sub ⟨hw, Metric.mem_ball_self hr₂⟩
  let φ_to : F → F₁ × F₂ := fun y ↦ (π₁ y, π₂ y - η (π₁ y, e₀))
  let φ_inv : F₁ × F₂ → F := fun q ↦ (q.1 : F) + ((q.2 + η (q.1, e₀) : F₂) : F)
  have hφ_to_C : ContDiffOn ℝ n φ_to (π₁ ⁻¹' B₁) :=
    π₁.contDiff.contDiffOn.prodMk
      (π₂.contDiff.contDiffOn.sub (hη_slice_C.comp π₁.contDiff.contDiffOn fun _ hy ↦ hy))
  have hφ_inv_C : ContDiffOn ℝ n φ_inv (B₁ ×ˢ Set.univ) :=
    (F₁.subtypeL.contDiff.comp_contDiffOn contDiffOn_fst).add
      (F₂.subtypeL.contDiff.comp_contDiffOn
        (contDiffOn_snd.add (hη_slice_C.comp contDiffOn_fst fun q (hq : q ∈ B₁ ×ˢ Set.univ) ↦
          hq.1)))
  let φ : OpenPartialHomeomorph F (F₁ × F₂) :=
    { toFun := φ_to
      invFun := φ_inv
      source := π₁ ⁻¹' B₁
      target := B₁ ×ˢ Set.univ
      map_source' := fun y hy ↦ ⟨hy, trivial⟩
      map_target' := fun q hq ↦ by
        change π₁ ((q.1 : F) + ((q.2 + η (q.1, e₀) : F₂) : F)) ∈ B₁
        simpa [π₁] using hq.1
      left_inv' := fun y _ ↦ by
        simp only [φ_to, φ_inv, sub_add_cancel]
        exact complProjFst_add_complProjSnd hFcompl hF₁cl hF₂cl y
      right_inv' := fun q _ ↦ by
        ext <;> simp [φ_to, φ_inv, π₁, π₂]
      open_source := Metric.isOpen_ball.preimage π₁.continuous
      open_target := Metric.isOpen_ball.prod isOpen_univ
      continuousOn_toFun := hφ_to_C.continuousOn
      continuousOn_invFun := hφ_inv_C.continuousOn }
  refine ⟨ψ, φ, η, ?_, hx₀ψ, hψ₀_C.mono hψ_sub, ?_, hη_C.mono hψ_sub, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, hφ_to_C, hφ_inv_C, ?_, ⟨r₁, hr₁, r₂, hr₂, ?_⟩, ?_⟩
  · exact fun z hz ↦ hψ₀_target hz.1
  · exact hψ₀symm_C.mono fun z hz ↦ hz.1
  · intro p hp
    exact hrep₀ p (hψ_sub hp)
  · intro p hp
    exact hπ₁₀ p (hψ_sub hp)
  · intro p hp
    exact hπ₂₀ p (hψ_sub hp)
  · intro p hp
    exact hq₂₀ p (hψ_sub hp)
  · simpa [ψ] using hη_fd
  · simpa [ψ] using hη_fd0
  · change π₁ (H x₀) ∈ B₁
    have hx₀_eq : π₁ (H x₀) = w₀ := by
      simpa [w₀, hψ₀_at] using hπ₁₀ (w₀, e₀) hp₀
    rw [hx₀_eq]
    exact Metric.mem_ball_self hr₁
  · intro x hx
    change π₁ (H x) ∈ B₁
    have hx' : ψ.symm x ∈ ψ.source := ψ.map_target hx
    have hx_eq : ψ (ψ.symm x) = x := ψ.right_inv hx
    have hψ_eq : ψ (ψ.symm x) = ψ₀ (ψ.symm x) := rfl
    rw [← hx_eq, hψ_eq, hπ₁₀ _ (hψ_sub hx')]
    rw [hψ_source] at hx'
    exact hx'.1
  · intro p hp
    have hp' : p ∈ B₁ ×ˢ B₂ := hψ_source ▸ hp
    have hψ_eq : ψ p = ψ₀ p := rfl
    change (π₁ (H (ψ p)), π₂ (H (ψ p)) - η (π₁ (H (ψ p)), e₀)) = (p.1, 0)
    rw [hψ_eq, hπ₁₀ p (hψ_sub hp), hπ₂₀ p (hψ_sub hp), hη_indep_e₀ p.1 hp'.1 p.2 hp'.2, sub_self]
  · exact hψ_source
  · intro w e e' he he'
    rw [hψ_source] at he he'
    rw [hη_indep_e₀ w he.1 e he.2, hη_indep_e₀ w he'.1 e' he'.2]

/-- **Banach Constant-Rank Theorem** (Abraham–Marsden–Ratiu Theorem 2.5.15; restricted
derivative bijectivity formulation): equivalent to
`exists_rank_theorem_charts_of_range_disjoint` via
`eventually_restrict_bijective_iff_range_disjoint`. -/
theorem exists_rank_theorem_charts_of_restrict_bijective
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ n H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hbij : ∀ᶠ x in 𝓝 x₀, Function.Bijective
      (fun v : E₁ ↦
        (⟨fderiv ℝ H x v, LinearMap.mem_range_self (fderiv ℝ H x).toLinearMap (v : E)⟩ :
          LinearMap.range (fderiv ℝ H x).toLinearMap))) :
    ∃ (ψ : OpenPartialHomeomorph (F₁ × E₂) E)
        (φ : OpenPartialHomeomorph F (F₁ × F₂)) (η : F₁ × E₂ → F₂),
      ψ.target ⊆ U ∧ x₀ ∈ ψ.target ∧
      ContDiffOn ℝ n ψ ψ.source ∧ ContDiffOn ℝ n ψ.symm ψ.target ∧
      ContDiffOn ℝ n η ψ.source ∧
      (∀ p ∈ ψ.source, H (ψ p) = (p.1 : F) + (η p : F)) ∧
      (∀ p ∈ ψ.source, complProjFst hFcompl hF₁cl hF₂cl (H (ψ p)) = p.1) ∧
      (∀ p ∈ ψ.source, complProjSnd hFcompl hF₁cl hF₂cl (H (ψ p)) = η p) ∧
      (∀ p ∈ ψ.source, complProjSnd hEcompl hE₁cl hE₂cl (ψ p) = p.2) ∧
      HasFDerivAt η (0 : F₁ × E₂ →L[ℝ] F₂) (ψ.symm x₀) ∧ fderiv ℝ η (ψ.symm x₀) = 0 ∧
      H x₀ ∈ φ.source ∧ MapsTo H ψ.target φ.source ∧
      ContDiffOn ℝ n φ φ.source ∧ ContDiffOn ℝ n φ.symm φ.target ∧
      (∀ p ∈ ψ.source, φ (H (ψ p)) = (p.1, 0)) ∧
      (∃ r₁ > 0, ∃ r₂ > 0,
        ψ.source = Metric.ball (ψ.symm x₀).1 r₁ ×ˢ Metric.ball (ψ.symm x₀).2 r₂) ∧
      (∀ w e e', (w, e) ∈ ψ.source → (w, e') ∈ ψ.source → η (w, e) = η (w, e')) := by
  have hdisj :=
    (eventually_restrict_bijective_iff_range_disjoint hU hx₀ (hH.of_le hn) hEcompl hE₁cl hE₂cl
      hE₂ker hFcompl hF₁cl hF₂cl hF₁rng).mp hbij
  exact exists_rank_theorem_charts_of_range_disjoint hn hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
    hFcompl hF₁cl hF₂cl hF₁rng hdisj

/-! ### 5. Local Level-Set Reduction, Tangent Cones, and Lyusternik's Theorem -/

/-- **Local Level-Set Reduction**: under the constant-rank hypotheses near `x₀`, there exists an
open neighborhood `U₁ ⊆ U` of `x₀` such that `H x = H x₀` holds on `U₁` if and only if its
`F₁`-projection satisfies `complProjFst ... (H x) = complProjFst ... (H x₀)`. -/
theorem exists_nhds_levelSet_eq_proj_levelSet
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) :
    ∃ U₁ : Set E, IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      ∀ x ∈ U₁, H x = H x₀ ↔
        complProjFst hFcompl hF₁cl hF₂cl (H x) = complProjFst hFcompl hF₁cl hF₂cl (H x₀) := by
  obtain ⟨ψ, φ, η, hψ_target, hx₀ψ, -, -, -, -, hπ₁, -, -, -, -, hHx₀φ, hmaps, -, -,
    hφHψ, -, -⟩ :=
    exists_rank_theorem_charts_of_range_disjoint le_rfl hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
      hFcompl hF₁cl hF₂cl hF₁rng hdisj
  refine ⟨ψ.target, ψ.open_target, hx₀ψ, hψ_target, fun x hx ↦ ?_⟩
  have hφ_eq (y : E) (hy : y ∈ ψ.target) :
      φ (H y) = (complProjFst hFcompl hF₁cl hF₂cl (H y), 0) := by
    have hpy : ψ.symm y ∈ ψ.source := ψ.map_target hy
    have hψpy : ψ (ψ.symm y) = y := ψ.right_inv hy
    calc φ (H y) = φ (H (ψ (ψ.symm y))) := by rw [hψpy]
      _ = ((ψ.symm y).1, 0) := hφHψ _ hpy
      _ = (complProjFst hFcompl hF₁cl hF₂cl (H (ψ (ψ.symm y))), 0) := by rw [hπ₁ _ hpy]
      _ = (complProjFst hFcompl hF₁cl hF₂cl (H y), 0) := by rw [hψpy]
  have hinj : φ (H x) = φ (H x₀) ↔ H x = H x₀ :=
    φ.injOn.eq_iff (hmaps hx) hHx₀φ
  simp only [← hinj, hφ_eq x hx, hφ_eq x₀ hx₀ψ, Prod.mk.injEq, and_true]

/-- Zero-level specialization of `exists_nhds_levelSet_eq_proj_levelSet`: when `H x₀ = 0`, near
`x₀` the equation `H x = 0` is equivalent to `complProjFst ... (H x) = 0`. -/
theorem exists_nhds_levelSet_eq_proj_levelSet_zero
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U) (hHx₀ : H x₀ = 0)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) :
    ∃ U₁ : Set E, IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      ∀ x ∈ U₁, H x = 0 ↔ complProjFst hFcompl hF₁cl hF₂cl (H x) = 0 := by
  obtain ⟨U₁, hU₁, hx₀U₁, hU₁U, hiff⟩ :=
    exists_nhds_levelSet_eq_proj_levelSet hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
      hFcompl hF₁cl hF₂cl hF₁rng hdisj
  refine ⟨U₁, hU₁, hx₀U₁, hU₁U, fun x hx ↦ ?_⟩
  simpa [hHx₀] using hiff x hx

/-- **Smooth level-set curve along kernel directions**: under the constant-rank hypotheses for a
`C^n` (`1 ≤ n`) map `H : U → F`, every direction `d ∈ LinearMap.ker (fderiv ℝ H x₀)` is realized
by a `C^n` curve `t ↦ x₀ + t • d + r t` staying in `{x ∈ U | H x = H x₀}` on `[0, ε₀)` with
`t⁻¹ • r t → 0` as `t → 0⁺`. -/
theorem exists_levelSet_curve_of_mem_ker
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ n H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥)
    {d : E} (hd : d ∈ LinearMap.ker (fderiv ℝ H x₀).toLinearMap) :
    ∃ (ε₀ : ℝ) (r : ℝ → E), 0 < ε₀ ∧
      ContDiffOn ℝ n (fun t ↦ x₀ + t • d + r t) (Set.Ioo (-ε₀) ε₀) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ • r t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Set.Ico 0 ε₀, x₀ + t • d + r t ∈ U ∧ H (x₀ + t • d + r t) = H x₀ := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hE₂_cs : CompleteSpace E₂ := hE₂cl.completeSpace_coe
  have hF₁_cs : CompleteSpace F₁ := hF₁cl.completeSpace_coe
  obtain ⟨ψ, φ, η, hψ_target, hx₀ψ, hψ_C, -, -, hrep, -, -, hq₂, hη_fd, -, -, -, -, -, -,
    ⟨r₁, hr₁, r₂, hr₂, hψ_source⟩, hindep⟩ :=
    exists_rank_theorem_charts_of_range_disjoint hn hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
      hFcompl hF₁cl hF₂cl hF₁rng hdisj
  let p₀ : F₁ × E₂ := ψ.symm x₀
  let d₂ : E₂ := ⟨d, hE₂ker.symm ▸ hd⟩
  let ε₀ : ℝ := r₂ / (‖d₂‖ + 1)
  have hε₀ : 0 < ε₀ := div_pos hr₂ (by positivity)
  let γ : ℝ → E := fun t ↦ ψ (p₀.1, p₀.2 + t • d₂)
  let r : ℝ → E := fun t ↦ γ t - (x₀ + t • d)
  have hmem_src : ∀ t ∈ Set.Ioo (-ε₀) ε₀, (p₀.1, p₀.2 + t • d₂) ∈ ψ.source := by
    intro t ht
    rw [hψ_source]
    refine ⟨Metric.mem_ball_self hr₁, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have habs : |t| < ε₀ := abs_lt.mpr ht
    calc |t| * ‖d₂‖ ≤ ε₀ * ‖d₂‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg _)
      _ < ε₀ * (‖d₂‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε₀
      _ = r₂ := div_mul_cancel₀ r₂ (by positivity)
  have hmem_src_Ico : ∀ t ∈ Set.Ico 0 ε₀, (p₀.1, p₀.2 + t • d₂) ∈ ψ.source := fun t ht ↦
    hmem_src t ⟨lt_of_lt_of_le (neg_neg_iff_pos.mpr hε₀) ht.1, ht.2⟩
  have hγ_C : ContDiffOn ℝ n γ (Set.Ioo (-ε₀) ε₀) := by
    have hline : ContDiff ℝ n (fun t : ℝ ↦ (p₀.1, p₀.2 + t • d₂)) :=
      contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact hψ_C.comp hline.contDiffOn fun t ht ↦ hmem_src t ht
  have hγ_deriv : HasDerivAt γ d 0 := by
    have hp₀_src : p₀ ∈ ψ.source := ψ.map_target hx₀ψ
    have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ p₀) p₀ :=
      ((hψ_C.differentiableOn hn0).differentiableAt (ψ.open_source.mem_nhds hp₀_src)).hasFDerivAt
    have hψ_at' : HasFDerivAt ψ (fderiv ℝ ψ p₀) (p₀.1, p₀.2 + (0 : ℝ) • d₂) := by
      simpa using hψ_at
    have hline : HasDerivAt (fun t : ℝ ↦ (p₀.1, p₀.2 + t • d₂)) (0, d₂) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ ↦ p₀.1) 0 0 := hasDerivAt_const 0 p₀.1
      have h2 : HasDerivAt (fun t : ℝ ↦ p₀.2 + t • d₂) d₂ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const d₂ |>.const_add p₀.2
      exact h1.prodMk h2
    have hγ_fd : HasDerivAt γ (fderiv ℝ ψ p₀ (0, d₂)) 0 := hψ_at'.comp_hasDerivAt 0 hline
    suffices hu : fderiv ℝ ψ p₀ (0, d₂) = d by rwa [hu] at hγ_fd
    let u : E := fderiv ℝ ψ p₀ (0, d₂)
    have hH_at : HasFDerivAt H (fderiv ℝ H x₀) (ψ p₀) := by
      rw [ψ.right_inv hx₀ψ]
      exact ((hH.differentiableOn hn0).differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
    have hrep_fd : HasFDerivAt (fun p ↦ H (ψ p)) (fderiv ℝ H x₀ ∘L fderiv ℝ ψ p₀) p₀ :=
      hH_at.comp p₀ hψ_at
    have hRHS_fd : HasFDerivAt (fun p : F₁ × E₂ ↦ (p.1 : F) + (η p : F))
        (F₁.subtypeL ∘L ContinuousLinearMap.fst ℝ F₁ E₂ + F₂.subtypeL ∘L 0) p₀ :=
      (F₁.subtypeL.hasFDerivAt.comp p₀ (ContinuousLinearMap.fst ℝ F₁ E₂).hasFDerivAt).add
        (F₂.subtypeL.hasFDerivAt.comp p₀ hη_fd)
    have hEv : (fun p ↦ H (ψ p)) =ᶠ[𝓝 p₀] (fun p : F₁ × E₂ ↦ (p.1 : F) + (η p : F)) := by
      filter_upwards [ψ.open_source.mem_nhds hp₀_src] with p hp
      exact hrep p hp
    have hfd_H : fderiv ℝ H x₀ u = 0 := by
      have h_eq := (hrep_fd.congr_of_eventuallyEq hEv.symm).unique hRHS_fd
      simpa [u] using DFunLike.congr_fun h_eq (0, d₂)
    have hu_E₂ : u ∈ E₂ := hE₂ker ▸ LinearMap.mem_ker.mpr hfd_H
    have hq₂_fd := (complProjSnd hEcompl hE₁cl hE₂cl).hasFDerivAt.comp p₀ hψ_at
    have hq₂_ev : (fun p ↦ complProjSnd hEcompl hE₁cl hE₂cl (ψ p)) =ᶠ[𝓝 p₀] Prod.snd := by
      filter_upwards [ψ.open_source.mem_nhds hp₀_src] with p hp
      exact hq₂ p hp
    have hq₂_eq : complProjSnd hEcompl hE₁cl hE₂cl u = d₂ := by
      have h_eq := (hq₂_fd.congr_of_eventuallyEq hq₂_ev.symm).unique
        (ContinuousLinearMap.snd ℝ F₁ E₂).hasFDerivAt
      simpa [u] using DFunLike.congr_fun h_eq (0, d₂)
    have hu_val : (complProjSnd hEcompl hE₁cl hE₂cl u : E) = u :=
      complProjSnd_of_mem hEcompl hE₁cl hE₂cl hu_E₂
    calc u = (complProjSnd hEcompl hE₁cl hE₂cl u : E) := hu_val.symm
      _ = (d₂ : E) := congrArg Subtype.val hq₂_eq
      _ = d := rfl
  refine ⟨ε₀, r, hε₀, ?_, ?_, fun t ht ↦ ?_⟩
  · simpa [r] using hγ_C
  · have hslope : Tendsto (slope γ 0) (𝓝[≠] 0) (𝓝 d) :=
      hasDerivAt_iff_tendsto_slope.mp hγ_deriv
    have hslope' : Tendsto (fun t : ℝ ↦ slope γ 0 t - d) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hslope.mono_left (nhdsGT_le_nhdsNE 0)).sub_const d
    refine hslope'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hγ0 : γ 0 = x₀ := by
      simp only [γ, zero_smul, add_zero, Prod.mk.eta, p₀]
      exact ψ.right_inv hx₀ψ
    simp only [slope_def_module, sub_zero, hγ0, r]
    calc t⁻¹ • (γ t - x₀) - d = t⁻¹ • (γ t - x₀) - t⁻¹ • (t • d) := by
          rw [inv_smul_smul₀ ht_ne]
      _ = t⁻¹ • (γ t - x₀ - t • d) := (smul_sub _ _ _).symm
      _ = t⁻¹ • (γ t - (x₀ + t • d)) := by rw [sub_add_eq_sub_sub]
  · have hpts : (p₀.1, p₀.2 + t • d₂) ∈ ψ.source := hmem_src_Ico t ht
    have hp₀_src : p₀ ∈ ψ.source := ψ.map_target hx₀ψ
    have h_eq : x₀ + t • d + r t = γ t := by simp [r]
    rw [h_eq]
    refine ⟨hψ_target (ψ.map_source hpts), ?_⟩
    calc H (γ t) = (p₀.1 : F) + (η (p₀.1, p₀.2 + t • d₂) : F) := hrep _ hpts
      _ = (p₀.1 : F) + (η (p₀.1, p₀.2) : F) := by
          rw [hindep p₀.1 (p₀.2 + t • d₂) p₀.2 hpts hp₀_src]
      _ = H (ψ p₀) := (hrep p₀ hp₀_src).symm
      _ = H x₀ := by rw [ψ.right_inv hx₀ψ]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem posTangentConeAt_levelSet_subset_ker {H : E → F} {A : E →L[ℝ] F}
    {U : Set E} {x₀ : E} (hfd : HasFDerivAt H A x₀) :
    posTangentConeAt {x ∈ U | H x = H x₀} x₀ ⊆ (LinearMap.ker A.toLinearMap : Set E) := by
  intro v hv
  have hmaps := hfd.hasFDerivWithinAt.mapsTo_posTangentConeAt hv
  have himg : H '' {x ∈ U | H x = H x₀} ⊆ {H x₀} := by
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  have hsub := tangentConeAt_mono (𝕜 := ℝ≥0) himg hmaps
  have hno_acc : ¬ AccPt (H x₀) (𝓟 ({H x₀} : Set F)) := by
    rw [accPt_iff_frequently]
    simp
  exact LinearMap.mem_ker.mpr (tangentConeAt_subset_zero hno_acc hsub)

/-- **Blot's Positive Tangent Cone Equality** (Blot 2020, Proposition 3.4): under the
constant-rank hypotheses for a `C^1` map `H : U → F` around `x₀`, the positive tangent cone to
the level set `{x ∈ U | H x = H x₀}` at `x₀` equals `LinearMap.ker (fderiv ℝ H x₀)`. -/
theorem posTangentConeAt_levelSet_eq_ker
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) :
    posTangentConeAt {x ∈ U | H x = H x₀} x₀ =
      (LinearMap.ker (fderiv ℝ H x₀).toLinearMap : Set E) := by
  have hH_fd : HasFDerivAt H (fderiv ℝ H x₀) x₀ :=
    ((hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
  refine Subset.antisymm (posTangentConeAt_levelSet_subset_ker hH_fd) (fun d hd ↦ ?_)
  obtain ⟨ε₀, r, hε₀, -, hlim, hcurve⟩ :=
    exists_levelSet_curve_of_mem_ker le_rfl hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
      hFcompl hF₁cl hF₂cl hF₁rng hdisj hd
  have h_r_lim : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • r t)) (𝓝[>] 0) (𝓝 ((0 : ℝ) • (0 : E))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul hlim
    rw [zero_smul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_inv_smul₀ (ne_of_gt ht)]
  refine mem_tangentConeAt_of_seq (R := ℝ≥0) (𝓝[>] (0 : ℝ))
    (fun t ↦ Real.toNNReal t⁻¹) (fun t ↦ t • d + r t) ?_ ?_ ?_
  · have h1 : Tendsto (fun t : ℝ ↦ t • d) (𝓝[>] 0) (𝓝 ((0 : ℝ) • d)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul_const d
    simpa using h1.add h_r_lim
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with t ht
    have hpt := hcurve t ⟨ht.1.le, ht.2⟩
    simpa [add_assoc] using hpt
  · have h_add : Tendsto (fun t : ℝ ↦ d + t⁻¹ • r t) (𝓝[>] 0) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add hlim
    rw [add_zero] at h_add
    refine h_add.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hnn : (Real.toNNReal t⁻¹ : ℝ) = t⁻¹ := Real.coe_toNNReal t⁻¹ (inv_nonneg.mpr ht_pos.le)
    symm
    change (Real.toNNReal t⁻¹ : ℝ) • (t • d + r t) = d + t⁻¹ • r t
    rw [hnn, smul_add, inv_smul_smul₀ ht_pos.ne']

/-- Ambient level-set variant of `posTangentConeAt_levelSet_eq_ker` for `{x | H x = H x₀}`. -/
theorem posTangentConeAt_levelSet_eq_ker'
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U)
    {E₁ E₂ : Submodule ℝ E}
    (hEcompl : IsCompl E₁ E₂) (hE₁cl : IsClosed (E₁ : Set E)) (hE₂cl : IsClosed (E₂ : Set E))
    (hE₂ker : E₂ = LinearMap.ker (fderiv ℝ H x₀).toLinearMap)
    {F₁ F₂ : Submodule ℝ F}
    (hFcompl : IsCompl F₁ F₂) (hF₁cl : IsClosed (F₁ : Set F)) (hF₂cl : IsClosed (F₂ : Set F))
    (hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap)
    (hdisj : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) :
    posTangentConeAt {x | H x = H x₀} x₀ =
      (LinearMap.ker (fderiv ℝ H x₀).toLinearMap : Set E) := by
  have heq : {x | H x = H x₀} ∩ U = {x ∈ U | H x = H x₀} := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
  dsimp only [posTangentConeAt]
  rw [← tangentConeAt_inter_nhds (hU.mem_nhds hx₀), heq]
  exact posTangentConeAt_levelSet_eq_ker hU hx₀ hH hEcompl hE₁cl hE₂cl hE₂ker
    hFcompl hF₁cl hF₂cl hF₁rng hdisj

/-- **Lyusternik's Theorem** (strict Fréchet derivative formulation, without assuming `ker A` is
complemented): if `H : E → F` between real Banach spaces has surjective strict derivative `A` at
`x₀ ∈ U` (`U` open), then `posTangentConeAt {x ∈ U | H x = H x₀} x₀ = (LinearMap.ker A : Set E)`,
`posTangentConeAt {x | H x = H x₀} x₀ = (LinearMap.ker A : Set E)`, and there exist an open
neighborhood `U' ⊆ U` of `x₀`, `K > 0`, and a correction map `r : E → E` with `ξ + r ξ ∈ U`,
`H (ξ + r ξ) = H x₀`, and `‖r ξ‖ ≤ K * ‖H ξ - H x₀‖` for all `ξ ∈ U'`. -/
theorem lyusternik_tangent_and_distance_of_hasStrictFDerivAt
    {H : E → F} {A : E →L[ℝ] F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hH : HasStrictFDerivAt H A x₀) (hsurj : Function.Surjective A) :
    posTangentConeAt {x ∈ U | H x = H x₀} x₀ = (LinearMap.ker A.toLinearMap : Set E) ∧
      posTangentConeAt {x | H x = H x₀} x₀ = (LinearMap.ker A.toLinearMap : Set E) ∧
      ∃ (U' : Set E) (K : ℝ) (r : E → E),
        IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧ 0 < K ∧
          ∀ ξ ∈ U', ξ + r ξ ∈ U ∧ H (ξ + r ξ) = H x₀ ∧ ‖r ξ‖ ≤ K * ‖H ξ - H x₀‖ := by
  classical
  have hcone_U :
      posTangentConeAt {x ∈ U | H x = H x₀} x₀ = (LinearMap.ker A.toLinearMap : Set E) := by
    refine Subset.antisymm (posTangentConeAt_levelSet_subset_ker hH.hasFDerivAt) (fun v hv ↦ ?_)
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by positivity
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨z, hz_eq, hz_lim⟩ :=
      VariationalAnalysis.exists_tendsto_levelSet_of_hasStrictFDerivAt_surjective
        hH hsurj (LinearMap.mem_ker.mp hv) ht_pos ht_lim
    have hd_lim : Tendsto (fun k ↦ z k - x₀) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ t k • ((t k)⁻¹ • (z k - x₀))) atTop (𝓝 ((0 : ℝ) • v)) :=
        ht_lim.smul hz_lim
      rw [zero_smul] at h0
      refine h0.congr fun k ↦ ?_
      rw [smul_inv_smul₀ (ht_pos k).ne']
    have hz_mem_U : ∀ᶠ k in atTop, z k ∈ U := by
      have hz_lim' : Tendsto z atTop (𝓝 x₀) := by
        simpa using (tendsto_const_nhds (x := x₀)).add hd_lim
      exact hz_lim'.eventually (hU.mem_nhds hx₀)
    refine mem_tangentConeAt_of_seq (R := ℝ≥0) atTop
      (fun k ↦ Real.toNNReal (t k)⁻¹) (fun k ↦ z k - x₀) hd_lim ?_ ?_
    · filter_upwards [hz_mem_U, hz_eq] with k hkU hkH
      simpa [add_sub_cancel] using And.intro hkU hkH
    · refine hz_lim.congr fun k ↦ ?_
      have hnn : (Real.toNNReal (t k)⁻¹ : ℝ) = (t k)⁻¹ :=
        Real.coe_toNNReal (t k)⁻¹ (inv_nonneg.mpr (ht_pos k).le)
      symm
      change (Real.toNNReal (t k)⁻¹ : ℝ) • (z k - x₀) = (t k)⁻¹ • (z k - x₀)
      rw [hnn]
  have hcone_all :
      posTangentConeAt {x | H x = H x₀} x₀ = (LinearMap.ker A.toLinearMap : Set E) := by
    have heq : {x | H x = H x₀} ∩ U = {x ∈ U | H x = H x₀} := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
    dsimp only [posTangentConeAt]
    rw [← tangentConeAt_inter_nhds (hU.mem_nhds hx₀), heq]
    exact hcone_U
  have hreg : VariationalAnalysis.IsMetricallyRegularAt H x₀ :=
    VariationalAnalysis.isMetricallyRegularAt_of_hasStrictFDerivAt_surjective hH hsurj
  rw [VariationalAnalysis.isMetricallyRegularAt_iff] at hreg
  obtain ⟨κ, hκ, U₀, hU₀, V₀, hV₀, hdist⟩ := hreg
  obtain ⟨δ₁, hδ₁, hball_U⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  have hcont_H : ContinuousAt H x₀ := hH.hasFDerivAt.continuousAt
  have hsmall : {ξ : E | κ * ‖H x₀ - H ξ‖ < δ₁ / 2} ∈ 𝓝 x₀ := by
    have h0 : κ * ‖H x₀ - H x₀‖ < δ₁ / 2 := by simpa using half_pos hδ₁
    have hcont_norm : ContinuousAt (fun ξ ↦ κ * ‖H x₀ - H ξ‖) x₀ :=
      continuousAt_const.mul ((continuousAt_const.sub hcont_H).norm)
    exact hcont_norm.preimage_mem_nhds (isOpen_Iio.mem_nhds h0)
  have hU'_nhds : U₀ ∩ Metric.ball x₀ (δ₁ / 2) ∩
      {ξ : E | κ * ‖H x₀ - H ξ‖ < δ₁ / 2} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem hU₀ (Metric.ball_mem_nhds x₀ (half_pos hδ₁))) hsmall
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU'_nhds
  let U' : Set E := Metric.ball x₀ r₀
  have hU'_open : IsOpen U' := Metric.isOpen_ball
  have hx₀U' : x₀ ∈ U' := Metric.mem_ball_self hr₀
  have hU'U : U' ⊆ U := fun ξ hξ ↦
    hball_U (Metric.ball_subset_ball (by linarith) (hr₀_sub hξ).1.2)
  have hex : ∀ ξ ∈ U', ∃ z : E,
      z ∈ U ∧ H z = H x₀ ∧ ‖z - ξ‖ ≤ κ * ‖H ξ - H x₀‖ := fun ξ hξ ↦ by
    have hξ' := hr₀_sub hξ
    obtain ⟨z, hzH, hz_norm⟩ := hdist ξ hξ'.1.1 (H x₀) (mem_of_mem_nhds hV₀)
    have hz_ball : z ∈ Metric.ball x₀ δ₁ := by
      rw [Metric.mem_ball]
      calc dist z x₀ ≤ dist z ξ + dist ξ x₀ := dist_triangle z ξ x₀
        _ = ‖z - ξ‖ + dist ξ x₀ := by rw [dist_eq_norm]
        _ ≤ κ * ‖H x₀ - H ξ‖ + dist ξ x₀ := by gcongr
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hξ'.2 (Metric.mem_ball.mp hξ'.1.2)
        _ = δ₁ := add_halves δ₁
    refine ⟨z, hball_U hz_ball, hzH, ?_⟩
    rwa [norm_sub_rev (H x₀) (H ξ)] at hz_norm
  let r : E → E := fun ξ ↦ if hξ : ξ ∈ U' then (hex ξ hξ).choose - ξ else 0
  refine ⟨hcone_U, hcone_all, U', κ, r, hU'_open, hx₀U', hU'U, hκ, fun ξ hξ ↦ ?_⟩
  have hr_eq : ξ + r ξ = (hex ξ hξ).choose := by
    simp only [r, dite_eq_left hξ]
    abel
  have hspec := (hex ξ hξ).choose_spec
  refine ⟨hr_eq ▸ hspec.1, hr_eq ▸ hspec.2.1, ?_⟩
  simpa only [r, dite_eq_left hξ] using hspec.2.2

/-- **Lyusternik's Theorem** (`C^1` formulation, without assuming `ker DH(x₀)` is complemented):
if `H : E → F` is `C^1` on an open set `U ∋ x₀` between real Banach spaces and `fderiv ℝ H x₀` is
surjective, then `posTangentConeAt {x ∈ U | H x = H x₀} x₀ = (LinearMap.ker (fderiv ℝ H x₀))`,
`posTangentConeAt {x | H x = H x₀} x₀ = (LinearMap.ker (fderiv ℝ H x₀))`, and there exist an open
neighborhood `U' ⊆ U` of `x₀`, `K > 0`, and `r : E → E` with `ξ + r ξ ∈ U`, `H (ξ + r ξ) = H x₀`,
and `‖r ξ‖ ≤ K * ‖H ξ - H x₀‖` for all `ξ ∈ U'`. -/
theorem lyusternik_tangent_and_distance
    {H : E → F} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hH : ContDiffOn ℝ 1 H U)
    (hsurj : Function.Surjective (fderiv ℝ H x₀)) :
    posTangentConeAt {x ∈ U | H x = H x₀} x₀ =
        (LinearMap.ker (fderiv ℝ H x₀).toLinearMap : Set E) ∧
      posTangentConeAt {x | H x = H x₀} x₀ =
        (LinearMap.ker (fderiv ℝ H x₀).toLinearMap : Set E) ∧
      ∃ (U' : Set E) (K : ℝ) (r : E → E),
        IsOpen U' ∧ x₀ ∈ U' ∧ U' ⊆ U ∧ 0 < K ∧
          ∀ ξ ∈ U', ξ + r ξ ∈ U ∧ H (ξ + r ξ) = H x₀ ∧ ‖r ξ‖ ≤ K * ‖H ξ - H x₀‖ := by
  have hfd : HasFDerivAt H (fderiv ℝ H x₀) x₀ :=
    ((hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt
  have hstrict : HasStrictFDerivAt H (fderiv ℝ H x₀) x₀ :=
    (hH.contDiffAt (hU.mem_nhds hx₀)).hasStrictFDerivAt hfd one_ne_zero
  exact lyusternik_tangent_and_distance_of_hasStrictFDerivAt hU hx₀ hstrict hsurj

end BanachSplit

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def cubicImmersion (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 ^ 2, p.2, p.1 ^ 3 + p.2)

private noncomputable def cubicImmersionDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem hasFDerivAt_cubicImmersion (p : ℝ × ℝ) :
    HasFDerivAt cubicImmersion (cubicImmersionDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hp := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    refine hp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 3 + q.2)
      ((3 * p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hp := (hasDerivAt_pow 3 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsum := hp.add h2
    refine hsum.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp
  exact h1.prodMk (h2.prodMk h3)

/-- **Non-surjective constant-rank witness**: for `H (x₁, x₂) = (x₁^2, x₂, x₁^3 + x₂)` at
`(1, 0)`, the derivative `DH(1, 0)` is injective and **not** surjective, yet `H` satisfies the
constant-rank hypotheses on a neighborhood of `(1, 0)`, yielding `C^∞` rank-theorem charts `ψ, φ`
with `φ (H (ψ p)) = (p.1, 0)` and `posTangentConeAt {x | H x = H (1, 0)} (1, 0) = {0}`. -/
theorem exists_rank_theorem_charts_cubic_witness :
    let H : (ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun p ↦ (p.1 ^ 2, p.2, p.1 ^ 3 + p.2)
    let x₀ : ℝ × ℝ := (1, 0)
    ¬ Function.Surjective (fderiv ℝ H x₀) ∧
      (∃ (F₁ F₂ : Submodule ℝ (ℝ × ℝ × ℝ))
          (ψ : OpenPartialHomeomorph (F₁ × (⊥ : Submodule ℝ (ℝ × ℝ))) (ℝ × ℝ))
          (φ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (F₁ × F₂))
          (η : F₁ × (⊥ : Submodule ℝ (ℝ × ℝ)) → F₂),
        IsCompl F₁ F₂ ∧ IsClosed (F₁ : Set (ℝ × ℝ × ℝ)) ∧ IsClosed (F₂ : Set (ℝ × ℝ × ℝ)) ∧
        x₀ ∈ ψ.target ∧
        ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
        (∀ p ∈ ψ.source, φ (H (ψ p)) = (p.1, 0)) ∧
        (∀ w e e', (w, e) ∈ ψ.source → (w, e') ∈ ψ.source → η (w, e) = η (w, e')) ∧
        posTangentConeAt {x | H x = H x₀} x₀ = ({0} : Set (ℝ × ℝ))) := by
  intro H x₀
  have hH_eq : H = cubicImmersion := rfl
  rw [hH_eq]
  have hfd : ∀ p : ℝ × ℝ, fderiv ℝ cubicImmersion p = cubicImmersionDeriv p :=
    fun p ↦ (hasFDerivAt_cubicImmersion p).fderiv
  have hC : ContDiff ℝ ∞ cubicImmersion := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 ^ 2, p.2, p.1 ^ 3 + p.2))
    exact (contDiff_fst.pow 2).prodMk (contDiff_snd.prodMk ((contDiff_fst.pow 3).add contDiff_snd))
  have hnot_surj : ¬ Function.Surjective (fderiv ℝ cubicImmersion x₀) := by
    intro hsurj
    obtain ⟨⟨v₁, v₂⟩, hv⟩ := hsurj (0, 0, 1)
    rw [hfd] at hv
    have hv1 : (2 : ℝ) * 1 * v₁ = 0 := by simpa [cubicImmersionDeriv, x₀] using congrArg Prod.fst hv
    have hv2 : v₂ = 0 := by
      simpa [cubicImmersionDeriv, x₀] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.1) hv
    have hv3 : 3 * (1 : ℝ) ^ 2 * v₁ + v₂ = 1 := by
      simpa [cubicImmersionDeriv, x₀] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.2) hv
    linarith
  have hE₂ker : (⊥ : Submodule ℝ (ℝ × ℝ)) =
      LinearMap.ker (fderiv ℝ cubicImmersion x₀).toLinearMap := by
    ext ⟨v₁, v₂⟩
    rw [Submodule.mem_bot, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hfd]
    refine ⟨fun h ↦ by rw [h, map_zero], fun hv ↦ ?_⟩
    have hv1 : (2 : ℝ) * 1 * v₁ = 0 := by
      simpa [cubicImmersionDeriv, x₀] using congrArg Prod.fst hv
    have hv2 : v₂ = 0 := by
      simpa [cubicImmersionDeriv, x₀] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.1) hv
    ext <;> simp <;> linarith
  let α : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
      (3 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let β : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let F₁ : Submodule ℝ (ℝ × ℝ × ℝ) := LinearMap.range (fderiv ℝ cubicImmersion x₀).toLinearMap
  let F₂ : Submodule ℝ (ℝ × ℝ × ℝ) := LinearMap.ker β.toLinearMap
  have hF₁_eq_ker : F₁ = LinearMap.ker α.toLinearMap := by
    ext ⟨y₁, y₂, y₃⟩
    simp only [F₁, LinearMap.mem_range, ContinuousLinearMap.coe_coe, hfd, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨v₁, v₂⟩, hv⟩
      have h1 : 2 * (1 : ℝ) * v₁ = y₁ := by
        simpa [cubicImmersionDeriv, x₀] using congrArg Prod.fst hv
      have h2 : v₂ = y₂ := by
        simpa [cubicImmersionDeriv, x₀] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.1) hv
      have h3 : 3 * (1 : ℝ) ^ 2 * v₁ + v₂ = y₃ := by
        simpa [cubicImmersionDeriv, x₀] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.2) hv
      dsimp [α]; simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul]
      linarith
    · intro hy
      refine ⟨(y₁ / 2, y₂), ?_⟩
      dsimp [α] at hy
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul] at hy
      ext <;> simp [cubicImmersionDeriv, x₀] <;> linarith
  have hF₁cl : IsClosed (F₁ : Set (ℝ × ℝ × ℝ)) := hF₁_eq_ker ▸ α.isClosed_ker
  have hF₂cl : IsClosed (F₂ : Set (ℝ × ℝ × ℝ)) := β.isClosed_ker
  have hFcompl : IsCompl F₁ F₂ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
    refine ⟨?_, ?_⟩
    · rintro ⟨y₁, y₂, y₃⟩ ⟨hy₁, hy₂⟩
      rw [hF₁_eq_ker] at hy₁
      change (y₁, y₂, y₃) ∈ LinearMap.ker α.toLinearMap at hy₁
      change (y₁, y₂, y₃) ∈ LinearMap.ker β.toLinearMap at hy₂
      rw [LinearMap.mem_ker] at hy₁ hy₂
      have h1 : y₁ = 0 := by simpa [β] using congrArg Prod.fst hy₂
      have h2 : y₂ = 0 := by simpa [β] using congrArg Prod.snd hy₂
      have h3 : y₃ - 3 / 2 * y₁ - y₂ = 0 := by
        simpa [α, sub_apply, smul_apply, smul_eq_mul] using hy₁
      ext <;> simp <;> linarith
    · rintro ⟨y₁, y₂, y₃⟩
      have hm₁ : (y₁, y₂, (3 / 2 : ℝ) * y₁ + y₂) ∈ F₁ := by
        rw [hF₁_eq_ker, LinearMap.mem_ker]
        simp [α]
      have hm₂ : ((0 : ℝ), (0 : ℝ), y₃ - (3 / 2 : ℝ) * y₁ - y₂) ∈ F₂ := by
        change ((0 : ℝ), (0 : ℝ), y₃ - (3 / 2 : ℝ) * y₁ - y₂) ∈ LinearMap.ker β.toLinearMap
        rw [LinearMap.mem_ker]
        simp [β]
      have hsum : (y₁, y₂, (3 / 2 : ℝ) * y₁ + y₂) + (0, 0, y₃ - (3 / 2 : ℝ) * y₁ - y₂) =
          (y₁, y₂, y₃) := by ext <;> simp
      exact hsum ▸ Submodule.add_mem_sup hm₁ hm₂
  have hdisj : ∀ᶠ p in 𝓝 x₀,
      LinearMap.range (fderiv ℝ cubicImmersion p).toLinearMap ⊓ F₂ = ⊥ := by
    filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    have hp1 : 0 < p.1 := by
      have hlt : dist p.1 x₀.1 < 1 / 2 := (Metric.mem_ball.mp hp).trans_le' (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    rw [Submodule.eq_bot_iff]
    rintro ⟨y₁, y₂, y₃⟩ ⟨⟨⟨v₁, v₂⟩, hv⟩, hy₂⟩
    rw [ContinuousLinearMap.coe_coe, hfd] at hv
    change (y₁, y₂, y₃) ∈ LinearMap.ker β.toLinearMap at hy₂
    rw [LinearMap.mem_ker] at hy₂
    have hy1 : y₁ = 0 := by simpa [β] using congrArg Prod.fst hy₂
    have hy2 : y₂ = 0 := by simpa [β] using congrArg Prod.snd hy₂
    have hv1 : 2 * p.1 * v₁ = y₁ := by
      simpa [cubicImmersionDeriv] using congrArg Prod.fst hv
    have hv2 : v₂ = y₂ := by
      simpa [cubicImmersionDeriv] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.1) hv
    have hv3 : 3 * p.1 ^ 2 * v₁ + v₂ = y₃ := by
      simpa [cubicImmersionDeriv] using congrArg (fun y : ℝ × ℝ × ℝ ↦ y.2.2) hv
    have hv1_0 : v₁ = 0 := by nlinarith
    have hv2_0 : v₂ = 0 := by linarith
    ext <;> simp [hy1, hy2]; nlinarith
  obtain ⟨ψ, φ, η, -, hx₀ψ, hψ_C, -, -, -, -, -, -, -, -, -, -, hφ_C, -, hcomp, -, hindep⟩ :=
    exists_rank_theorem_charts_of_range_disjoint (n := ∞) (by simp) isOpen_univ (mem_univ x₀)
      hC.contDiffOn (isCompl_top_bot) isClosed_univ isClosed_singleton hE₂ker
      hFcompl hF₁cl hF₂cl rfl hdisj
  have hcone : posTangentConeAt {x | cubicImmersion x = cubicImmersion x₀} x₀ =
      ({0} : Set (ℝ × ℝ)) := by
    rw [posTangentConeAt_levelSet_eq_ker' isOpen_univ (mem_univ x₀)
      (hC.contDiffOn.of_le (by simp)) isCompl_top_bot isClosed_univ isClosed_singleton hE₂ker
      hFcompl hF₁cl hF₂cl rfl hdisj, ← hE₂ker]
    rfl
  refine ⟨hnot_surj, F₁, F₂, ψ, φ, η, hFcompl, hF₁cl, hF₂cl, hx₀ψ, hψ_C, hφ_C, hcomp,
    hindep, hcone⟩

/-- **Rank-jump sharpness witness**: for `H x = (0, x^2)` at `x₀ = 0`, we have `DH(0) = 0`,
`F₁ = ⊥`, `F₂ = ⊤`, and `complProjFst ... (H x) = 0 = complProjFst ... (H 0)` for every `x : ℝ`,
yet:
1. on every open neighborhood `U₁` of `0`, there exists `x ∈ U₁` with `H x ≠ H 0` while
   `complProjFst ... (H x) = complProjFst ... (H 0)` (so `exists_nhds_levelSet_eq_proj_levelSet`
   fails without the constant-rank condition);
2. `posTangentConeAt {x | H x = H 0} 0 ≠ LinearMap.ker (fderiv ℝ H 0)` (so Blot's tangent-cone
   equality fails without the constant-rank condition);
3. `¬ ∀ᶠ x in 𝓝 0, LinearMap.range (fderiv ℝ H x) ⊓ F₂ = ⊥`. -/
theorem sharpness_rank_jump_sq_witness :
    let H : ℝ → ℝ × ℝ := fun x ↦ (0, x ^ 2)
    let F₁ : Submodule ℝ (ℝ × ℝ) := ⊥
    let F₂ : Submodule ℝ (ℝ × ℝ) := ⊤
    have hFcompl : IsCompl F₁ F₂ := isCompl_bot_top
    have hF₁cl : IsClosed (F₁ : Set (ℝ × ℝ)) := isClosed_singleton
    have hF₂cl : IsClosed (F₂ : Set (ℝ × ℝ)) := isClosed_univ
    ContDiff ℝ ∞ H ∧
      fderiv ℝ H 0 = 0 ∧
      F₁ = LinearMap.range (fderiv ℝ H 0).toLinearMap ∧
      (∀ x : ℝ, complProjFst hFcompl hF₁cl hF₂cl (H x) = 0) ∧
      (∀ U₁ : Set ℝ, IsOpen U₁ → (0 : ℝ) ∈ U₁ →
        ∃ x ∈ U₁,
          complProjFst hFcompl hF₁cl hF₂cl (H x) =
            complProjFst hFcompl hF₁cl hF₂cl (H 0) ∧ H x ≠ H 0) ∧
      posTangentConeAt {x : ℝ | H x = H 0} 0 ≠
        (LinearMap.ker (fderiv ℝ H 0).toLinearMap : Set ℝ) ∧
      ¬ (∀ᶠ x in 𝓝 (0 : ℝ), LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) := by
  intro H F₁ F₂ hFcompl hF₁cl hF₂cl
  have hC : ContDiff ℝ ∞ H := contDiff_const.prodMk (contDiff_id.pow 2)
  have hderiv : ∀ x : ℝ, HasFDerivAt H
      ((0 : ℝ →L[ℝ] ℝ).prod ((2 * x) • ContinuousLinearMap.id ℝ ℝ)) x := fun x ↦
    (hasFDerivAt_const (0 : ℝ) x).prodMk
      ((hasDerivAt_pow 2 x).hasFDerivAt.congr_fderiv (by
        apply ContinuousLinearMap.ext; intro v; simp; ring))
  have hfd0 : fderiv ℝ H 0 = 0 := by
    rw [(hderiv 0).fderiv]
    ext <;> simp
  have hF₁rng : F₁ = LinearMap.range (fderiv ℝ H 0).toLinearMap := by rw [hfd0]; simp [F₁]
  have hproj0 : ∀ x : ℝ, complProjFst hFcompl hF₁cl hF₂cl (H x) = 0 := fun _ ↦
    Subsingleton.elim _ _
  have hfail_level : ∀ U₁ : Set ℝ, IsOpen U₁ → (0 : ℝ) ∈ U₁ →
      ∃ x ∈ U₁,
        complProjFst hFcompl hF₁cl hF₂cl (H x) =
          complProjFst hFcompl hF₁cl hF₂cl (H 0) ∧ H x ≠ H 0 := by
    intro U₁ hU₁ h0U₁
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁ 0 h0U₁
    refine ⟨ε / 2, hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]; linarith), by rw [hproj0, hproj0], fun heq ↦ ?_⟩
    have hsq : (ε / 2) ^ 2 = 0 := by simpa [H] using congrArg Prod.snd heq
    linarith [sq_eq_zero_iff.mp hsq]
  have hfail_cone :
      posTangentConeAt {x : ℝ | H x = H 0} 0 ≠
        (LinearMap.ker (fderiv ℝ H 0).toLinearMap : Set ℝ) := by
    have hset : {x : ℝ | H x = H 0} = ({0} : Set ℝ) := by ext x; simp [H]
    rw [hset, hfd0]
    intro heq
    have h1_mem : (1 : ℝ) ∈ (LinearMap.ker (0 : ℝ →L[ℝ] ℝ × ℝ).toLinearMap : Set ℝ) := by simp
    rw [← heq] at h1_mem
    have hno_acc : ¬ AccPt (0 : ℝ) (𝓟 ({0} : Set ℝ)) := by rw [accPt_iff_frequently]; simp
    exact one_ne_zero (tangentConeAt_subset_zero hno_acc h1_mem)
  have hfail_disj :
      ¬ (∀ᶠ x in 𝓝 (0 : ℝ), LinearMap.range (fderiv ℝ H x).toLinearMap ⊓ F₂ = ⊥) := by
    intro hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    have hbot := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith : δ / 2 ∈ Metric.ball (0 : ℝ) δ)
    have hvec : ((0 : ℝ), 2 * (δ / 2)) ∈
        LinearMap.range (fderiv ℝ H (δ / 2)).toLinearMap ⊓ F₂ := by
      refine ⟨⟨(1 : ℝ), ?_⟩, trivial⟩
      change fderiv ℝ H (δ / 2) 1 = (0, 2 * (δ / 2))
      rw [(hderiv (δ / 2)).fderiv]; simp
    rw [hbot, Submodule.mem_bot] at hvec
    have h2 : 2 * (δ / 2) = 0 := congrArg Prod.snd hvec
    linarith
  exact ⟨hC, hfd0, hF₁rng, hproj0, hfail_level, hfail_cone, hfail_disj⟩

/-- **Infinite-dimensional nontrivial-kernel constant-rank witness**: for any nontrivial real
Banach space `E₂`, the smooth map `H : ℝ × E₂ → ℝ × ℝ`, `H (t, e) = (t, t^2)`, has a derivative
at `(0, 0)` that is neither injective nor surjective, yet satisfies the constant-rank
hypotheses globally, yielding `C^∞` rank-theorem charts and
`posTangentConeAt {x | H x = H (0, 0)} (0, 0) = LinearMap.ker (fderiv ℝ H (0, 0)).toLinearMap`. -/
theorem exists_rank_theorem_charts_prod_sq_witness (E₂ : Type*)
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [Nontrivial E₂] :
    let H : ℝ × E₂ → ℝ × ℝ := fun p ↦ (p.1, p.1 ^ 2)
    let x₀ : ℝ × E₂ := (0, 0)
    ¬ Function.Injective (fderiv ℝ H x₀) ∧ ¬ Function.Surjective (fderiv ℝ H x₀) ∧
      (∃ (E₁ E₂' : Submodule ℝ (ℝ × E₂)) (F₁ F₂ : Submodule ℝ (ℝ × ℝ))
          (ψ : OpenPartialHomeomorph (F₁ × E₂') (ℝ × E₂))
          (φ : OpenPartialHomeomorph (ℝ × ℝ) (F₁ × F₂)),
        IsCompl E₁ E₂' ∧ IsCompl F₁ F₂ ∧
        x₀ ∈ ψ.target ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
        (∀ p ∈ ψ.source, φ (H (ψ p)) = (p.1, 0)) ∧
        posTangentConeAt {x | H x = H x₀} x₀ =
          (LinearMap.ker (fderiv ℝ H x₀).toLinearMap : Set (ℝ × E₂))) := by
  intro H x₀
  have hC : ContDiff ℝ ∞ H := contDiff_fst.prodMk (contDiff_fst.pow 2)
  have hfd : ∀ p : ℝ × E₂, HasFDerivAt H
      ((ContinuousLinearMap.fst ℝ ℝ E₂).prod
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ E₂)) p := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ E₂).hasFDerivAt.prodMk
      (((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ E₂).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp))
  have hfd0 : fderiv ℝ H x₀ =
      (ContinuousLinearMap.fst ℝ ℝ E₂).prod (0 : (ℝ × E₂) →L[ℝ] ℝ) := by
    rw [(hfd x₀).fderiv]; simp [x₀]
  have hnot_inj : ¬ Function.Injective (fderiv ℝ H x₀) := by
    intro hinj
    obtain ⟨w, hw⟩ := exists_ne (0 : E₂)
    exact hw (congrArg Prod.snd (hinj (by simp [hfd0] :
      fderiv ℝ H x₀ (0, w) = fderiv ℝ H x₀ (0, 0))))
  have hnot_surj : ¬ Function.Surjective (fderiv ℝ H x₀) := by
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (0, 1)
    have h1 : (0 : ℝ) = 1 := by simpa [hfd0] using congrArg Prod.snd hv
    exact zero_ne_one h1
  let E₁ : Submodule ℝ (ℝ × E₂) := LinearMap.ker (ContinuousLinearMap.snd ℝ ℝ E₂).toLinearMap
  let E₂' : Submodule ℝ (ℝ × E₂) := LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ E₂).toLinearMap
  let F₁ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap
  let F₂ : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  have hEcompl : IsCompl E₁ E₂' := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
    refine ⟨fun ⟨t, e⟩ ⟨ht, he⟩ ↦ ?_, fun ⟨t, e⟩ ↦ ?_⟩
    · simp [E₁, E₂'] at ht he
      ext <;> assumption
    · simpa using Submodule.add_mem_sup (by simp [E₁] : (t, (0 : E₂)) ∈ E₁)
        (by simp [E₂'] : ((0 : ℝ), e) ∈ E₂')
  have hFcompl : IsCompl F₁ F₂ := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
    refine ⟨fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
    · simp [F₁, F₂] at ha hb
      ext <;> assumption
    · simpa using Submodule.add_mem_sup (by simp [F₁] : (a, (0 : ℝ)) ∈ F₁)
        (by simp [F₂] : ((0 : ℝ), b) ∈ F₂)
  have hE₂ker : E₂' = LinearMap.ker (fderiv ℝ H x₀).toLinearMap := by
    ext ⟨t, e⟩; simp [E₂', hfd0]
  have hF₁rng : F₁ = LinearMap.range (fderiv ℝ H x₀).toLinearMap := by
    ext ⟨a, b⟩
    simp only [F₁, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_snd', LinearMap.mem_range, hfd0]
    exact ⟨fun hb ↦ ⟨(a, 0), by simp [hb]⟩,
      fun ⟨v, hv⟩ ↦ by simpa using congrArg Prod.snd hv.symm⟩
  have hdisj : ∀ᶠ p in 𝓝 x₀, LinearMap.range (fderiv ℝ H p).toLinearMap ⊓ F₂ = ⊥ := by
    refine Eventually.of_forall fun p ↦ ?_
    rw [Submodule.eq_bot_iff]
    rintro ⟨a, b⟩ ⟨⟨v, hv⟩, hb⟩
    rw [ContinuousLinearMap.coe_coe, (hfd p).fderiv] at hv
    have ha : a = 0 := by simpa [F₂] using hb
    have hv1 : v.1 = 0 := by simpa [ha] using congrArg Prod.fst hv
    have hb0 : b = 0 := by simpa [hv1] using congrArg Prod.snd hv.symm
    ext <;> simp [ha, hb0]
  have hE₁cl : IsClosed (E₁ : Set (ℝ × E₂)) := (ContinuousLinearMap.snd ℝ ℝ E₂).isClosed_ker
  have hE₂cl : IsClosed (E₂' : Set (ℝ × E₂)) := (ContinuousLinearMap.fst ℝ ℝ E₂).isClosed_ker
  have hF₁cl : IsClosed (F₁ : Set (ℝ × ℝ)) := (ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker
  have hF₂cl : IsClosed (F₂ : Set (ℝ × ℝ)) := (ContinuousLinearMap.fst ℝ ℝ ℝ).isClosed_ker
  obtain ⟨ψ, φ, η, -, hx₀ψ, hψ_C, -, -, -, -, -, -, -, -, -, -, hφ_C, -, hcomp, -, -⟩ :=
    exists_rank_theorem_charts_of_range_disjoint (n := ∞) (by simp) isOpen_univ (mem_univ x₀)
      hC.contDiffOn hEcompl hE₁cl hE₂cl hE₂ker hFcompl hF₁cl hF₂cl hF₁rng hdisj
  have hcone := posTangentConeAt_levelSet_eq_ker' isOpen_univ (mem_univ x₀)
    (hC.contDiffOn.of_le (by simp)) hEcompl hE₁cl hE₂cl hE₂ker hFcompl hF₁cl hF₂cl hF₁rng hdisj
  exact ⟨hnot_inj, hnot_surj, E₁, E₂', F₁, F₂, ψ, φ, hEcompl, hFcompl, hx₀ψ, hψ_C, hφ_C,
    hcomp, hcone⟩

end Witnesses

end Calculus

end

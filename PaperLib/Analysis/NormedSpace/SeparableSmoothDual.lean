module

public import PaperLib.Analysis.NormedSpace.FrechetSmoothness
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean

/-!
# Separable Reduction of Smoothness for Strong Duals

This module establishes the hereditary and separable reduction theorems for smoothness and Gâteaux
smoothness of norms on strong duals `StrongDual 𝕜 E` over `𝕜 = ℝ` or `ℂ` (cf. Daher,
*Ind. J. Pure Appl. Math.* 54 (2023), Lemme 4.4).

First, smoothness and Gâteaux smoothness of strong dual norms pass hereditarily along any linear
isometric embedding `i : E →ₗᵢ[𝕜] F`, and in particular to `StrongDual 𝕜 S` for every submodule
`S : Submodule 𝕜 E`. The proof pulls back normalized duality functionals on `StrongDual 𝕜 E` along
the surjective restriction map `StrongDual 𝕜 F →L[ℝ] StrongDual 𝕜 E` using norm-preserving
Hahn--Banach extensions.

Conversely, given any countable family of continuous linear functionals `φ : ι → StrongDual 𝕜 E`,
there exists a closed separable submodule `S : Submodule 𝕜 E` on which every `φ i` attains the
same operator norm as on `E`. Applying this to rational combinations `a + (q : ℝ) • h` shows that
two functionals `a, h : StrongDual 𝕜 E` have identical norm lines `t ↦ ‖a + t • h‖` upon
restriction to a suitable closed separable submodule `S`, preserving both
`NormedSpace.normTangentPos` and `NormedSpace.normTangentNeg`. Consequently, `StrongDual 𝕜 E` is
smooth (equivalently, Gâteaux smooth) if and only if `StrongDual 𝕜 S` is smooth (or Gâteaux
smooth) for every closed separable submodule `S : Submodule 𝕜 E`.

We also record the Hilbert-space dual smoothness theorem via the Fréchet--Riesz representation,
concrete examples on `EuclideanSpace 𝕜 (Fin 2)` and `lp (fun _ : ι ↦ 𝕜) 2`, and the
non-smoothness counterexample on `StrongDual 𝕜 (Fin 2 → 𝕜)`.

## Main declarations

* `LinearIsometry.isSmoothNorm_strongDual`, `LinearIsometry.isGateauxSmoothNorm_strongDual`:
  hereditary smoothness of strong dual norms along linear isometric embeddings.
* `Submodule.isSmoothNorm_strongDual`, `Submodule.isGateauxSmoothNorm_strongDual`: hereditary
  smoothness and Gâteaux smoothness of `StrongDual 𝕜 S` for arbitrary submodules `S`.
* `Submodule.separableSpace_topologicalClosure_span_of_isSeparable`,
  `Submodule.separableSpace_topologicalClosure_span`: separability of closed spans of separable
  and countable subsets.
* `NormedSpace.exists_closed_separable_submodule_opNorm_eq`,
  `NormedSpace.exists_closed_separable_submodule_norm_add_smul_eq`: norm-preserving closed
  separable submodules for countable families and real lines of continuous linear functionals.
* `NormedSpace.isSmoothNorm_strongDual_of_separable`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_of_separable`: separable reduction criteria for
  smoothness and Gâteaux smoothness of `StrongDual 𝕜 E`.
* `NormedSpace.isSmoothNorm_strongDual_tfae`, `NormedSpace.isGateauxSmoothNorm_strongDual_tfae`,
  `NormedSpace.isSmoothNorm_strongDual_iff_forall_submodule`,
  `NormedSpace.isSmoothNorm_strongDual_iff_forall_separable`,
  `NormedSpace.isSmoothNorm_strongDual_iff_forall_closed_separable`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_iff_forall_submodule`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_iff_forall_separable`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_iff_forall_closed_separable`: full equivalence
  packages between dual smoothness, hereditary smoothness, and closed separable reduction.
* `NormedSpace.isFrechetSmoothNorm_strongDual_of_innerProductSpace`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_of_innerProductSpace`,
  `NormedSpace.isSmoothNorm_strongDual_of_innerProductSpace`: Hilbert-space dual smoothness.
* `NormedSpace.isFrechetSmoothNorm_strongDual_euclidean_fin_two`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_euclidean_fin_two`,
  `NormedSpace.isFrechetSmoothNorm_strongDual_lp_two`,
  `NormedSpace.isGateauxSmoothNorm_strongDual_lp_two`,
  `NormedSpace.not_isSmoothNorm_strongDual_pi_fin_two`,
  `NormedSpace.not_isGateauxSmoothNorm_strongDual_pi_fin_two`: concrete examples and
  counterexamples.

## References

* Mohammad Daher, *Caracterisation of Frechet differentiability norm for dual complex Banach
  spaces*, arXiv:2403.16213 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace LinearIsometry

/-- Smoothness of the strong dual norm is hereditary under linear isometric embeddings: if
`i : E →ₗᵢ[𝕜] F` and `StrongDual 𝕜 F` has a smooth norm, then `StrongDual 𝕜 E` has a smooth
norm. -/
theorem isSmoothNorm_strongDual {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace.IsSmoothNorm (StrongDual 𝕜 F)] (i : E →ₗᵢ[𝕜] F) :
    NormedSpace.IsSmoothNorm (StrongDual 𝕜 E) := by
  rw [NormedSpace.isSmoothNorm_iff]
  intro a
  obtain ⟨ã, hã_comp, hã_norm⟩ := i.exists_extension_norm_eq a
  let P𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E :=
    ContinuousLinearMap.precomp 𝕜 i.toContinuousLinearMap
  let P : StrongDual 𝕜 F →L[ℝ] StrongDual 𝕜 E := P𝕜.restrictScalars ℝ
  have hP_norm : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun g ↦ ?_
    have hi : ‖i.toContinuousLinearMap‖ ≤ 1 :=
      i.toContinuousLinearMap.opNorm_le_bound zero_le_one fun x ↦ by
        simp [i.norm_map]
    calc
      ‖P g‖ = ‖g.comp i.toContinuousLinearMap‖ := rfl
      _ ≤ ‖g‖ * ‖i.toContinuousLinearMap‖ := g.opNorm_comp_le i.toContinuousLinearMap
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hi (norm_nonneg g)
      _ = 1 * ‖g‖ := by ring
  have hP_surj : Function.Surjective P := fun b ↦ by
    obtain ⟨g, hg, _⟩ := i.exists_extension_norm_eq b
    exact ⟨g, hg⟩
  intro φ₁ hφ₁ φ₂ hφ₂
  have pull_mem : ∀ φ ∈ TauCeti.dualitySet ℝ a, φ.comp P ∈ TauCeti.dualitySet ℝ ã := by
    intro φ hφ
    obtain ⟨hφa, hφn⟩ := TauCeti.mem_dualitySet_iff.mp hφ
    refine TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨?_, ?_⟩
    · calc
        (φ.comp P) ã = φ (P ã) := rfl
        _ = φ a := by rw [show P ã = a from hã_comp]
        _ = (‖a‖ : ℝ) ^ 2 := hφa
        _ = (‖ã‖ : ℝ) ^ 2 := by rw [hã_norm]
    · calc
        ‖φ.comp P‖ ≤ ‖φ‖ * ‖P‖ := φ.opNorm_comp_le P
        _ ≤ ‖a‖ * 1 := mul_le_mul hφn.le hP_norm (norm_nonneg P) (norm_nonneg a)
        _ = ‖ã‖ := by rw [mul_one, hã_norm]
  have hsub := NormedSpace.IsSmoothNorm.dualitySet_subsingleton ã
  have hcomp_eq : φ₁.comp P = φ₂.comp P :=
    hsub (pull_mem φ₁ hφ₁) (pull_mem φ₂ hφ₂)
  ext b
  obtain ⟨g, rfl⟩ := hP_surj b
  exact DFunLike.congr_fun hcomp_eq g

/-- Gâteaux smoothness of the strong dual norm is hereditary under linear isometric embeddings: if
`i : E →ₗᵢ[𝕜] F` and `StrongDual 𝕜 F` has a Gâteaux smooth norm, then `StrongDual 𝕜 E` has a
Gâteaux smooth norm. -/
theorem isGateauxSmoothNorm_strongDual {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace.IsGateauxSmoothNorm (StrongDual 𝕜 F)] (i : E →ₗᵢ[𝕜] F) :
    NormedSpace.IsGateauxSmoothNorm (StrongDual 𝕜 E) := by
  have _ : NormedSpace.IsSmoothNorm (StrongDual 𝕜 F) :=
    NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm.mp ‹_›
  exact NormedSpace.isGateauxSmoothNorm_iff_isSmoothNorm.mpr i.isSmoothNorm_strongDual

end LinearIsometry

namespace Submodule

/-- Smoothness of the strong dual norm passes to every submodule: if `StrongDual 𝕜 E` has a smooth
norm, then `StrongDual 𝕜 S` has a smooth norm for every `S : Submodule 𝕜 E`. -/
theorem isSmoothNorm_strongDual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace.IsSmoothNorm (StrongDual 𝕜 E)] (S : Submodule 𝕜 E) :
    NormedSpace.IsSmoothNorm (StrongDual 𝕜 S) :=
  S.subtypeₗᵢ.isSmoothNorm_strongDual

/-- Gâteaux smoothness of the strong dual norm passes to every submodule: if `StrongDual 𝕜 E` has
a Gâteaux smooth norm, then `StrongDual 𝕜 S` has a Gâteaux smooth norm for every
`S : Submodule 𝕜 E`. -/
theorem isGateauxSmoothNorm_strongDual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace.IsGateauxSmoothNorm (StrongDual 𝕜 E)] (S : Submodule 𝕜 E) :
    NormedSpace.IsGateauxSmoothNorm (StrongDual 𝕜 S) :=
  S.subtypeₗᵢ.isGateauxSmoothNorm_strongDual

/-- The topological closure of the `𝕜`-span of any separable subset of a seminormed `𝕜`-space
over `RCLike 𝕜` is separable as a subspace. -/
theorem separableSpace_topologicalClosure_span_of_isSeparable {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set E}
    (hs : TopologicalSpace.IsSeparable s) :
    TopologicalSpace.SeparableSpace ((Submodule.span 𝕜 s).topologicalClosure) :=
  (hs.span.closure :
    TopologicalSpace.IsSeparable
      ((Submodule.span 𝕜 s).topologicalClosure : Set E)).separableSpace

/-- The topological closure of the `𝕜`-span of any countable subset of a seminormed `𝕜`-space
over `RCLike 𝕜` is separable as a subspace. -/
theorem separableSpace_topologicalClosure_span {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Set E} (hs : s.Countable) :
    TopologicalSpace.SeparableSpace ((Submodule.span 𝕜 s).topologicalClosure) :=
  separableSpace_topologicalClosure_span_of_isSeparable hs.isSeparable

end Submodule

namespace NormedSpace

section SeparableReduction

/-- For any countable family of continuous linear functionals `φ : ι → StrongDual 𝕜 E`, there
exists a closed separable submodule `S : Submodule 𝕜 E` on which every `φ i` has the same
operator norm as on `E`. -/
theorem exists_closed_separable_submodule_opNorm_eq {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Countable ι] (φ : ι → StrongDual 𝕜 E) :
    ∃ S : Submodule 𝕜 E, IsClosed (S : Set E) ∧ TopologicalSpace.SeparableSpace S ∧
      ∀ i : ι, ‖(φ i).comp S.subtypeL‖ = ‖φ i‖ := by
  have hchoose : ∀ p : ℕ × ι,
      ∃ x : E, ‖x‖ < 1 ∧ ‖φ p.2‖ - 1 / ((p.1 : ℝ) + 1) < ‖φ p.2 x‖ := fun p ↦
    (φ p.2).exists_lt_apply_of_lt_opNorm (by
      have hpos : (0 : ℝ) < 1 / ((p.1 : ℝ) + 1) := by positivity
      linarith)
  choose x hx_norm hx_val using hchoose
  let S : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  refine ⟨S, Submodule.isClosed_topologicalClosure _,
    Submodule.separableSpace_topologicalClosure_span (Set.countable_range x), fun i ↦ ?_⟩
  apply le_antisymm
  · calc
      ‖(φ i).comp S.subtypeL‖ ≤ ‖φ i‖ * ‖S.subtypeL‖ := (φ i).opNorm_comp_le S.subtypeL
      _ ≤ ‖φ i‖ * 1 := mul_le_mul_of_nonneg_left S.norm_subtypeL_le (norm_nonneg (φ i))
      _ = ‖φ i‖ := mul_one _
  · have hbound : ∀ n : ℕ, ‖φ i‖ - 1 / ((n : ℝ) + 1) ≤ ‖(φ i).comp S.subtypeL‖ := by
      intro n
      let y : S := ⟨x (n, i), Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨(n, i), rfl⟩)⟩
      have hy : ‖y‖ ≤ 1 := (hx_norm (n, i)).le
      calc
        ‖φ i‖ - 1 / ((n : ℝ) + 1) ≤ ‖φ i (x (n, i))‖ := (hx_val (n, i)).le
        _ = ‖((φ i).comp S.subtypeL) y‖ := rfl
        _ ≤ ‖(φ i).comp S.subtypeL‖ * ‖y‖ := ((φ i).comp S.subtypeL).le_opNorm y
        _ ≤ ‖(φ i).comp S.subtypeL‖ * 1 :=
          mul_le_mul_of_nonneg_left hy (norm_nonneg _)
        _ = ‖(φ i).comp S.subtypeL‖ := mul_one _
    have htend :
        Tendsto (fun n : ℕ ↦ ‖φ i‖ - 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖φ i‖ - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at htend
    exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- For any two continuous linear functionals `a, h : StrongDual 𝕜 E`, there exists a closed
separable submodule `S : Submodule 𝕜 E` such that restricting `a` and `h` to `S` preserves the
entire norm line `t ↦ ‖a + t • h‖` (`t : ℝ`). -/
theorem exists_closed_separable_submodule_norm_add_smul_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a h : StrongDual 𝕜 E) :
    ∃ S : Submodule 𝕜 E, IsClosed (S : Set E) ∧ TopologicalSpace.SeparableSpace S ∧
      ∀ t : ℝ, ‖a.comp S.subtypeL + t • h.comp S.subtypeL‖ = ‖a + t • h‖ := by
  obtain ⟨S, hS_closed, hS_sep, hS_norm⟩ :=
    exists_closed_separable_submodule_opNorm_eq (fun q : ℚ ↦ a + (q : ℝ) • h)
  refine ⟨S, hS_closed, hS_sep, ?_⟩
  have hcomp : ∀ t : ℝ, (a + t • h).comp S.subtypeL = a.comp S.subtypeL + t • h.comp S.subtypeL :=
    fun t ↦ by
      ext y
      simp
  let f₁ : ℝ → ℝ := fun t ↦ ‖a.comp S.subtypeL + t • h.comp S.subtypeL‖
  let f₂ : ℝ → ℝ := fun t ↦ ‖a + t • h‖
  have hf₁ : Continuous f₁ := by fun_prop
  have hf₂ : Continuous f₂ := by fun_prop
  have hrat : ∀ q : ℚ, f₁ (q : ℝ) = f₂ (q : ℝ) := fun q ↦ by
    dsimp [f₁, f₂]
    rw [← hcomp (q : ℝ)]
    exact hS_norm q
  exact fun t ↦ congrFun (Rat.denseRange_cast.equalizer hf₁ hf₂ (funext hrat)) t

/-- **Separable reduction for dual norm smoothness**: if `StrongDual 𝕜 S` has a smooth norm for
every closed separable submodule `S : Submodule 𝕜 E`, then `StrongDual 𝕜 E` has a smooth
norm. -/
theorem isSmoothNorm_strongDual_of_separable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E]
    (hsep : ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
      IsSmoothNorm (StrongDual 𝕜 S)) :
    IsSmoothNorm (StrongDual 𝕜 E) := by
  by_contra hnot
  rw [isSmoothNorm_iff] at hnot
  obtain ⟨a, ha_not⟩ := not_forall.mp hnot
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact ha_not (by simp)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  rw [dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos ha_pos] at ha_not
  obtain ⟨h, hh_ne⟩ := not_forall.mp ha_not
  obtain ⟨S, hS_closed, hS_sep, heq⟩ :=
    exists_closed_separable_submodule_norm_add_smul_eq a h
  let aS : StrongDual 𝕜 S := a.comp S.subtypeL
  let hS : StrongDual 𝕜 S := h.comp S.subtypeL
  have haS_norm : ‖aS‖ = ‖a‖ := by simpa [aS] using heq 0
  have haS_pos : 0 < ‖aS‖ := haS_norm.symm ▸ ha_pos
  have hpos_eq : normTangentPos aS hS = normTangentPos a h := by
    rw [normTangentPos_def, normTangentPos_def, haS_norm]
    simp only [aS, hS, heq]
  have hneg_eq : normTangentNeg aS hS = normTangentNeg a h := by
    rw [normTangentNeg_def, normTangentNeg_def, haS_norm]
    have heq_neg : ∀ t : ℝ, ‖aS - t • hS‖ = ‖a - t • h‖ := fun t ↦ by
      simpa [sub_eq_add_neg, neg_smul] using heq (-t)
    simp only [aS, hS, heq_neg]
  have hS_smooth : IsSmoothNorm (StrongDual 𝕜 S) := hsep S hS_closed hS_sep
  have hS_eq :=
    (dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos haS_pos).mp
      (IsSmoothNorm.dualitySet_subsingleton aS) hS
  exact hh_ne (hneg_eq.symm.trans (hS_eq.trans hpos_eq))

/-- **Separable reduction for dual Gâteaux smoothness**: if `StrongDual 𝕜 S` has a Gâteaux smooth
norm for every closed separable submodule `S : Submodule 𝕜 E`, then `StrongDual 𝕜 E` has a
Gâteaux smooth norm. -/
theorem isGateauxSmoothNorm_strongDual_of_separable {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hsep : ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
      IsGateauxSmoothNorm (StrongDual 𝕜 S)) :
    IsGateauxSmoothNorm (StrongDual 𝕜 E) := by
  refine isGateauxSmoothNorm_iff_isSmoothNorm.mpr (isSmoothNorm_strongDual_of_separable ?_)
  intro S hS_closed hS_sep
  exact isGateauxSmoothNorm_iff_isSmoothNorm.mp (hsep S hS_closed hS_sep)

/-- Four-way equivalence for smoothness of `StrongDual 𝕜 E`: global smoothness of the strong dual
is equivalent to hereditary dual smoothness across all submodules, all separable submodules,
and all closed separable submodules. -/
theorem isSmoothNorm_strongDual_tfae (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    List.TFAE [
      IsSmoothNorm (StrongDual 𝕜 E),
      ∀ S : Submodule 𝕜 E, IsSmoothNorm (StrongDual 𝕜 S),
      ∀ S : Submodule 𝕜 E, TopologicalSpace.SeparableSpace S → IsSmoothNorm (StrongDual 𝕜 S),
      ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
        IsSmoothNorm (StrongDual 𝕜 S)
    ] := by
  tfae_have 1 → 2 := fun _ S ↦ S.isSmoothNorm_strongDual
  tfae_have 2 → 3 := fun h S _ ↦ h S
  tfae_have 3 → 4 := fun h S _ hsep ↦ h S hsep
  tfae_have 4 → 1 := fun h ↦ isSmoothNorm_strongDual_of_separable h
  tfae_finish

/-- Four-way equivalence for Gâteaux smoothness of `StrongDual 𝕜 E`: global Gâteaux smoothness
of the strong dual is equivalent to hereditary Gâteaux smoothness across all submodules, all
separable submodules, and all closed separable submodules. -/
theorem isGateauxSmoothNorm_strongDual_tfae (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    List.TFAE [
      IsGateauxSmoothNorm (StrongDual 𝕜 E),
      ∀ S : Submodule 𝕜 E, IsGateauxSmoothNorm (StrongDual 𝕜 S),
      ∀ S : Submodule 𝕜 E, TopologicalSpace.SeparableSpace S →
        IsGateauxSmoothNorm (StrongDual 𝕜 S),
      ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
        IsGateauxSmoothNorm (StrongDual 𝕜 S)
    ] := by
  tfae_have 1 → 2 := fun _ S ↦ S.isGateauxSmoothNorm_strongDual
  tfae_have 2 → 3 := fun h S _ ↦ h S
  tfae_have 3 → 4 := fun h S _ hsep ↦ h S hsep
  tfae_have 4 → 1 := fun h ↦ isGateauxSmoothNorm_strongDual_of_separable h
  tfae_finish

/-- `StrongDual 𝕜 E` has a smooth norm if and only if `StrongDual 𝕜 S` has a smooth norm for
every submodule `S : Submodule 𝕜 E`. -/
theorem isSmoothNorm_strongDual_iff_forall_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsSmoothNorm (StrongDual 𝕜 E) ↔ ∀ S : Submodule 𝕜 E, IsSmoothNorm (StrongDual 𝕜 S) :=
  (isSmoothNorm_strongDual_tfae 𝕜 E).out 1 2

/-- `StrongDual 𝕜 E` has a smooth norm if and only if `StrongDual 𝕜 S` has a smooth norm for
every separable submodule `S : Submodule 𝕜 E`. -/
theorem isSmoothNorm_strongDual_iff_forall_separable {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsSmoothNorm (StrongDual 𝕜 E) ↔
      ∀ S : Submodule 𝕜 E, TopologicalSpace.SeparableSpace S → IsSmoothNorm (StrongDual 𝕜 S) :=
  (isSmoothNorm_strongDual_tfae 𝕜 E).out 1 3

/-- `StrongDual 𝕜 E` has a smooth norm if and only if `StrongDual 𝕜 S` has a smooth norm for
every closed separable submodule `S : Submodule 𝕜 E`. -/
theorem isSmoothNorm_strongDual_iff_forall_closed_separable {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsSmoothNorm (StrongDual 𝕜 E) ↔
      ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
        IsSmoothNorm (StrongDual 𝕜 S) :=
  (isSmoothNorm_strongDual_tfae 𝕜 E).out 1 4

/-- `StrongDual 𝕜 E` has a Gâteaux smooth norm if and only if `StrongDual 𝕜 S` has a Gâteaux
smooth norm for every submodule `S : Submodule 𝕜 E`. -/
theorem isGateauxSmoothNorm_strongDual_iff_forall_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsGateauxSmoothNorm (StrongDual 𝕜 E) ↔
      ∀ S : Submodule 𝕜 E, IsGateauxSmoothNorm (StrongDual 𝕜 S) :=
  (isGateauxSmoothNorm_strongDual_tfae 𝕜 E).out 1 2

/-- `StrongDual 𝕜 E` has a Gâteaux smooth norm if and only if `StrongDual 𝕜 S` has a Gâteaux
smooth norm for every separable submodule `S : Submodule 𝕜 E`. -/
theorem isGateauxSmoothNorm_strongDual_iff_forall_separable {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsGateauxSmoothNorm (StrongDual 𝕜 E) ↔
      ∀ S : Submodule 𝕜 E, TopologicalSpace.SeparableSpace S →
        IsGateauxSmoothNorm (StrongDual 𝕜 S) :=
  (isGateauxSmoothNorm_strongDual_tfae 𝕜 E).out 1 3

/-- `StrongDual 𝕜 E` has a Gâteaux smooth norm if and only if `StrongDual 𝕜 S` has a Gâteaux
smooth norm for every closed separable submodule `S : Submodule 𝕜 E`. -/
theorem isGateauxSmoothNorm_strongDual_iff_forall_closed_separable {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsGateauxSmoothNorm (StrongDual 𝕜 E) ↔
      ∀ S : Submodule 𝕜 E, IsClosed (S : Set E) → TopologicalSpace.SeparableSpace S →
        IsGateauxSmoothNorm (StrongDual 𝕜 S) :=
  (isGateauxSmoothNorm_strongDual_tfae 𝕜 E).out 1 4

end SeparableReduction

/-! ### Hilbert-space smoothness and concrete examples -/

section Examples

/-- The strong dual `StrongDual 𝕜 E` of any Hilbert space `E` over `RCLike 𝕜` has a Fréchet
smooth norm. -/
theorem isFrechetSmoothNorm_strongDual_of_innerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    IsFrechetSmoothNorm (StrongDual 𝕜 E) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  let e := InnerProductSpace.toDual 𝕜 E
  let eℝ : E ≃ₗᵢ[ℝ] StrongDual 𝕜 E :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c x ↦ by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c x, e.map_smulₛₗ]
        simp
      norm_map' := e.norm_map }
  exact eℝ.isFrechetSmoothNorm_iff.mp InnerProductSpace.toIsFrechetSmoothNorm

/-- The strong dual `StrongDual 𝕜 E` of any Hilbert space `E` over `RCLike 𝕜` has a Gâteaux
smooth norm. -/
theorem isGateauxSmoothNorm_strongDual_of_innerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    IsGateauxSmoothNorm (StrongDual 𝕜 E) :=
  let _ : IsFrechetSmoothNorm (StrongDual 𝕜 E) :=
    isFrechetSmoothNorm_strongDual_of_innerProductSpace
  inferInstance

/-- The strong dual `StrongDual 𝕜 E` of any Hilbert space `E` over `RCLike 𝕜` has a smooth
norm. -/
theorem isSmoothNorm_strongDual_of_innerProductSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    IsSmoothNorm (StrongDual 𝕜 E) :=
  let _ : IsFrechetSmoothNorm (StrongDual 𝕜 E) :=
    isFrechetSmoothNorm_strongDual_of_innerProductSpace
  inferInstance

/-- `StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))` has a Fréchet smooth norm. -/
theorem isFrechetSmoothNorm_strongDual_euclidean_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSmoothNorm (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
  isFrechetSmoothNorm_strongDual_of_innerProductSpace

/-- `StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))` has a Gâteaux smooth norm. -/
theorem isGateauxSmoothNorm_strongDual_euclidean_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    IsGateauxSmoothNorm (StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))) :=
  isGateauxSmoothNorm_strongDual_of_innerProductSpace

/-- `StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 2)` has a Fréchet smooth norm for every index type `ι`
(including non-separable Hilbert spaces such as `ι = ℝ`). -/
theorem isFrechetSmoothNorm_strongDual_lp_two (𝕜 ι : Type*) [RCLike 𝕜] :
    IsFrechetSmoothNorm (StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 2)) :=
  isFrechetSmoothNorm_strongDual_of_innerProductSpace

/-- `StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 2)` has a Gâteaux smooth norm for every index type `ι`
(including non-separable Hilbert spaces such as `ι = ℝ`). -/
theorem isGateauxSmoothNorm_strongDual_lp_two (𝕜 ι : Type*) [RCLike 𝕜] :
    IsGateauxSmoothNorm (StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 2)) :=
  isGateauxSmoothNorm_strongDual_of_innerProductSpace

/-- `StrongDual 𝕜 (Fin 2 → 𝕜)` (isometric to `ℓ¹₂`) does not have a smooth norm. -/
theorem not_isSmoothNorm_strongDual_pi_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsSmoothNorm (StrongDual 𝕜 (Fin 2 → 𝕜)) := by
  intro hS
  rw [isSmoothNorm_iff_forall_dualitySet_subsingleton 𝕜] at hS
  let a : StrongDual 𝕜 (Fin 2 → 𝕜) := ContinuousLinearMap.proj (0 : Fin 2)
  let b : StrongDual 𝕜 (Fin 2 → 𝕜) := ContinuousLinearMap.proj (1 : Fin 2)
  let v₁ : Fin 2 → 𝕜 := ![1, 1]
  let v₂ : Fin 2 → 𝕜 := ![1, -1]
  have hv₁ : ‖v₁‖ = 1 := by
    rw [Pi.norm_def]
    simp [v₁, Fin.univ_succ]
  have hv₂ : ‖v₂‖ = 1 := by
    rw [Pi.norm_def]
    simp [v₂, Fin.univ_succ]
  have ha_norm : ‖a‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine a.opNorm_le_bound zero_le_one fun x ↦ ?_
      simpa [a] using norm_le_pi_norm x (0 : Fin 2)
    · calc
        (1 : ℝ) = ‖a v₁‖ := by simp [a, v₁]
        _ ≤ ‖a‖ * ‖v₁‖ := a.le_opNorm v₁
        _ = ‖a‖ := by rw [hv₁, mul_one]
  let ι := inclusionInDoubleDualLi 𝕜 (E := Fin 2 → 𝕜)
  have hmem₁ : inclusionInDoubleDual 𝕜 (Fin 2 → 𝕜) v₁ ∈ TauCeti.dualitySet 𝕜 a := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · simp [a, v₁, ha_norm]
    · change ‖ι v₁‖ = ‖a‖
      rw [ι.norm_map, hv₁, ha_norm]
  have hmem₂ : inclusionInDoubleDual 𝕜 (Fin 2 → 𝕜) v₂ ∈ TauCeti.dualitySet 𝕜 a := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · simp [a, v₂, ha_norm]
    · change ‖ι v₂‖ = ‖a‖
      rw [ι.norm_map, hv₂, ha_norm]
  have heq := DFunLike.congr_fun (hS a hmem₁ hmem₂) b
  simp only [dual_def, b, v₁, v₂] at heq
  change (1 : 𝕜) = -1 at heq
  have h2 : (2 : 𝕜) = 0 := by
    calc
      (2 : 𝕜) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel 1
  exact two_ne_zero h2

/-- `StrongDual 𝕜 (Fin 2 → 𝕜)` does not have a Gâteaux smooth norm. -/
theorem not_isGateauxSmoothNorm_strongDual_pi_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsGateauxSmoothNorm (StrongDual 𝕜 (Fin 2 → 𝕜)) := fun _ ↦
  not_isSmoothNorm_strongDual_pi_fin_two 𝕜
    (isGateauxSmoothNorm_iff_isSmoothNorm.mp inferInstance)

end Examples

end NormedSpace

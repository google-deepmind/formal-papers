module

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Proper Local Diffeomorphisms and the Hadamard–Lévy Global Inverse Theorem

This module upgrades local $C^n$ diffeomorphisms ($1 \le n$) over $\mathbb{R}$ or $\mathbb{C}$ to
global $C^n$ diffeomorphisms via two global mechanisms: properness (equivalently bounded preimages
of bounded sets) in finite dimensions (Banach–Mazur–Hadamard), and uniform inverse-derivative
bounds in arbitrary Banach spaces (Hadamard–Lévy), including the global $M$-Lipschitz inverse
estimate.

## Main declarations

- `isProperMap_iff_preimage_isBounded_of_finiteDimensional`,
  `isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional`,
  `isContDiffDiffeomorph_iff_preimage_isBounded_of_finiteDimensional`,
  `isContDiffDiffeomorph_tfae_of_finiteDimensional`: Banach–Mazur–Hadamard equivalence for
  finite-dimensional local diffeomorphisms over $\mathbb{R}$ or $\mathbb{C}$.
- `isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le`,
  `isContDiffDiffeomorph_of_norm_fderiv_symm_le`: infinite-dimensional Banach-space Hadamard–Lévy
  global inverse theorem and global $M$-Lipschitz inverse estimate.

## References

* Benjamin Doyon, Friedrich Hübner, Takato Yoshimura, *Generalised $T\bar{T}$-deformations of
  classical free particles*, arXiv:2312.14855 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff NNReal Topology

/-! ### Proper Local Diffeomorphisms and Banach-Space Hadamard–Lévy Global Inverse Theorem -/

private lemma isLocalHomeomorph_of_fderiv_equiv {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {f : E → F} (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f)
    (hinv : ∀ x : E, (fderiv 𝕜 f x).IsInvertible) : IsLocalHomeomorph f := fun z ↦ by
  obtain ⟨L, hL⟩ := hinv z
  obtain ⟨Θz, hΘzf, hzΘ, _, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf.contDiffOn isOpen_univ (mem_univ z) hn hL
  exact ⟨Θz, hzΘ, hΘzf.symm⟩

section FiniteDimensionalProper

/-- Between finite-dimensional normed spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a
continuous map $f : E \to F$ is proper iff preimages of bounded sets are bounded. -/
theorem isProperMap_iff_preimage_isBounded_of_finiteDimensional (𝕜 : Type*) [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    {f : E → F} (hf : Continuous f) :
    IsProperMap f ↔ ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (f ⁻¹' B) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  rw [isProperMap_iff_tendsto_cocompact, and_iff_right hf, ← Metric.cobounded_eq_cocompact,
    ← Metric.cobounded_eq_cocompact]
  refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
  · rw [Bornology.isBounded_def] at hB ⊢; exact h hB
  · have hpre : Bornology.IsBounded (f ⁻¹' Aᶜ) :=
      h Aᶜ (by rw [Bornology.isBounded_def, compl_compl]; exact hA)
    rwa [Bornology.isBounded_def, preimage_compl, compl_compl] at hpre

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {n : ℕ∞ω}

/-- Finite-dimensional proper local diffeomorphism theorem (Banach–Mazur–Hadamard): for $1 \le n$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a $C^n$ local diffeomorphism $f : E \to F$ between
finite-dimensional normed spaces is a global $C^n$ diffeomorphism iff $f$ is proper. -/
theorem isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional {f : E → F}
    (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f) (hinv : ∀ x : E, (fderiv 𝕜 f x).IsInvertible) :
    IsContDiffDiffeomorph 𝕜 n f ↔ IsProperMap f := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : ProperSpace F := FiniteDimensional.proper_rclike 𝕜 F
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  refine ⟨fun hd ↦ hd.toContDiffDiffeomorph.toHomeomorph.isProperMap, fun hprop ↦ ?_⟩
  have hloc : IsLocalHomeomorph f := isLocalHomeomorph_of_fderiv_equiv hn hf hinv
  have hcov : IsCoveringMap f := isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (by simpa using hloc.isLocalHomeomorphOn) fun K _ hK ↦ hprop.isCompact_preimage hK
  let e : E ≃ₜ F := IsHomeomorph.homeomorph f
    ⟨hf.continuous, hloc.isOpenMap, hcov.injective, hcov.surjective⟩
  have he_coe : (e : E → F) = f := funext fun _ ↦ IsHomeomorph.homeomorph_apply _ _ _
  exact he_coe ▸ e.isContDiffDiffeomorph_of_isInvertible_fderiv
    (he_coe.symm ▸ hf) (fun x ↦ he_coe.symm ▸ hinv x)

/-- Coercive form of the finite-dimensional proper local diffeomorphism theorem. -/
theorem isContDiffDiffeomorph_iff_preimage_isBounded_of_finiteDimensional {f : E → F}
    (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f) (hinv : ∀ x : E, (fderiv 𝕜 f x).IsInvertible) :
    IsContDiffDiffeomorph 𝕜 n f ↔
      ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (f ⁻¹' B) :=
  (isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional hn hf hinv).trans
    (isProperMap_iff_preimage_isBounded_of_finiteDimensional 𝕜 hf.continuous)

/-- Three-way `List.TFAE` equivalence for finite-dimensional $C^n$ local diffeomorphisms ($1 \le n$)
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: global $C^n$ diffeomorphism, proper map, and
bounded preimages of bounded sets. -/
theorem isContDiffDiffeomorph_tfae_of_finiteDimensional {f : E → F}
    (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f) (hinv : ∀ x : E, (fderiv 𝕜 f x).IsInvertible) :
    List.TFAE
      [IsContDiffDiffeomorph 𝕜 n f,
       IsProperMap f,
       ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (f ⁻¹' B)] := by
  tfae_have 1 ↔ 2 := isContDiffDiffeomorph_iff_isProperMap_of_finiteDimensional hn hf hinv
  tfae_have 2 ↔ 3 := isProperMap_iff_preimage_isBounded_of_finiteDimensional 𝕜 hf.continuous
  tfae_finish

end FiniteDimensionalProper

section HadamardLevyHelpers

private lemma eqOn_lifts_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : X → Y} (hloc : IsLocalHomeomorph f)
    {I : Set ℝ} (hI : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ₁ γ₂ : ℝ → X}
    (hγ₁ : ContinuousOn γ₁ I) (hγ₂ : ContinuousOn γ₂ I) (h0 : γ₁ t₀ = γ₂ t₀)
    (heq : ∀ t ∈ I, f (γ₁ t) = f (γ₂ t)) : EqOn γ₁ γ₂ I :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hloc.isLocallyInjective hI hγ₁ hγ₂ heq ht₀ h0

private lemma exists_continuousOn_Icc_of_lipschitzOnWith_Ico {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {τ : ℝ} (hτ : 0 < τ) {γ : ℝ → E} {C : ℝ≥0}
    (hlip : LipschitzOnWith C γ (Ico 0 τ)) :
    ∃ γ' : ℝ → E, ContinuousOn γ' (Icc 0 τ) ∧ EqOn γ' γ (Ico 0 τ) ∧
      Tendsto γ (𝓝[<] τ) (𝓝 (γ' τ)) := by
  classical
  have hle : 𝓝[<] τ ≤ 𝓟 (Ico 0 τ) := le_principal_iff.2 (Ico_mem_nhdsLT hτ)
  have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  obtain ⟨z, hz⟩ : ∃ z : E, Tendsto γ (𝓝[<] τ) (𝓝 z) :=
    CompleteSpace.complete ((cauchy_nhds.mono' hne inf_le_left).map_of_le
      hlip.uniformContinuousOn hle)
  refine ⟨Function.update γ τ z, fun s hs ↦ ?_,
    fun s hs ↦ Function.update_of_ne hs.2.ne z γ, by simpa using hz⟩
  rcases hs.2.lt_or_eq with hlt | rfl
  · have hnhds : Ico 0 τ =ᶠ[𝓝 s] Icc 0 τ :=
      Filter.eventuallyEqSet_iff.2 (eventually_of_mem (Iio_mem_nhds hlt) fun u (hu : u < τ) ↦
        ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, hu⟩⟩)
    have hmem : Ico 0 τ ∈ 𝓝[Icc 0 τ] s :=
      mem_nhdsWithin.2 ⟨Iio τ, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1⟩⟩
    have hc := (continuousWithinAt_congr_set hnhds).1 (hlip.continuousOn s ⟨hs.1, hlt⟩)
    exact hc.congr_of_eventuallyEq
      (eventually_of_mem hmem fun u hu ↦ Function.update_of_ne hu.2.ne z γ)
      (Function.update_of_ne hlt.ne z γ)
  · rw [ContinuousWithinAt, ← insert_right_Ico hτ.le, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    rw [Function.update_self, nhdsWithin_Ico_eq_nhdsLT hτ]
    exact hz.congr' (eventually_of_mem (Ioo_mem_nhdsLT hτ) fun u hu ↦
      (Function.update_of_ne hu.2.ne z γ).symm)

end HadamardLevyHelpers

section HadamardLevy

private def segmentTarget (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (y₀ y : F) (s : ℝ) : F :=
  ((1 - s : ℝ) : 𝕜) • y₀ + (s : 𝕜) • y

private def IsSegmentLiftOn (𝕜 : Type*) [RCLike 𝕜] {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E → F) (x₀ : E) (y : F) (τ : ℝ) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Icc 0 τ) ∧ γ 0 = x₀ ∧ ∀ s ∈ Icc 0 τ, f (γ s) = segmentTarget 𝕜 (f x₀) y s

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}

private lemma segmentTarget_def (y₀ y : F) :
    segmentTarget 𝕜 y₀ y = fun s : ℝ ↦ ((1 - s : ℝ) : 𝕜) • y₀ + (s : 𝕜) • y := rfl

private lemma continuous_segmentTarget (y₀ y : F) : Continuous (segmentTarget 𝕜 y₀ y) := by
  rw [segmentTarget_def]; fun_prop

private lemma norm_segmentTarget_sub_le (y₀ y₁ y₂ : F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖segmentTarget 𝕜 y₀ y₁ s - segmentTarget 𝕜 y₀ y₂ s‖ ≤ ‖y₁ - y₂‖ := by
  have hdiff : segmentTarget 𝕜 y₀ y₁ s - segmentTarget 𝕜 y₀ y₂ s = (s : 𝕜) • (y₁ - y₂) := by
    simp only [segmentTarget, smul_sub]; abel
  rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

private lemma hasDerivWithinAt_segmentTarget (y₀ y : F) (s : ℝ) (t : Set ℝ) :
    let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    HasDerivWithinAt (segmentTarget 𝕜 y₀ y) (y - y₀) t s := by
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hfun : segmentTarget 𝕜 y₀ y = AffineMap.lineMap y₀ y := by
    ext r
    simp [segmentTarget, AffineMap.lineMap_apply_module, sub_smul]
  exact hfun ▸ AffineMap.hasDerivWithinAt_lineMap

private lemma norm_segmentLift_sub_le {f : E → F} (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f)
    {e : E → E ≃L[𝕜] F} (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x)
    {M : ℝ} (hM : ∀ x : E, ‖((e x).symm : F →L[𝕜] E)‖ ≤ M)
    {x₀ : E} {y : F} {τ : ℝ} {γ : ℝ → E}
    (hγ : IsSegmentLiftOn 𝕜 f x₀ y τ γ) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 τ) (hs₂ : s₂ ∈ Icc 0 τ) :
    ‖γ s₁ - γ s₂‖ ≤ (M * ‖y - f x₀‖) * ‖s₁ - s₂‖ := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.1 hn
  have hloc : IsLocalHomeomorph f := isLocalHomeomorph_of_fderiv_equiv hn hf fun x ↦ ⟨e x, he x⟩
  have hℓ_cont : Continuous (segmentTarget 𝕜 (f x₀) y) := continuous_segmentTarget (f x₀) y
  have hderiv : ∀ s ∈ Icc 0 τ,
      HasDerivWithinAt γ (((e (γ s)).symm : F →L[𝕜] E) (y - f x₀)) (Icc 0 τ) s := fun s hs ↦ by
    obtain ⟨Θ, hΘf, hsΘ, _, hΘsymm⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hf.contDiffOn isOpen_univ (mem_univ (γ s))
        hn (he (γ s))
    have hfg_s : Θ (γ s) = segmentTarget 𝕜 (f x₀) y s := by rw [hΘf, hγ.2.2 s hs]
    have hs_tgt : segmentTarget 𝕜 (f x₀) y s ∈ Θ.target := hfg_s ▸ Θ.map_source hsΘ
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 (Θ.open_target.preimage hℓ_cont) s hs_tgt
    let J : Set ℝ := Icc 0 τ ∩ Ioo (s - δ) (s + δ)
    have hJ_pre : IsPreconnected J := ((convex_Icc 0 τ).inter (convex_Ioo _ _)).isPreconnected
    have hsJ : s ∈ J := ⟨hs, by linarith, by linarith⟩
    have hJ_tgt : ∀ u ∈ J, segmentTarget 𝕜 (f x₀) y u ∈ Θ.target := fun u hu ↦
      hball (Metric.mem_ball.2 (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩))
    have hcoincide : EqOn γ (fun u ↦ Θ.symm (segmentTarget 𝕜 (f x₀) y u)) J :=
      eqOn_lifts_of_isLocalHomeomorph hloc hJ_pre hsJ (hγ.1.mono inter_subset_left)
        (Θ.continuousOn_symm.comp hℓ_cont.continuousOn hJ_tgt) (by rw [← hfg_s, Θ.left_inv hsΘ])
        fun u hu ↦ (hγ.2.2 u hu.1).trans ((Θ.right_inv (hJ_tgt u hu)).symm.trans
          (congrFun hΘf (Θ.symm (segmentTarget 𝕜 (f x₀) y u))))
    have hJ_nhds : J ∈ 𝓝[Icc 0 τ] s :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
    have hΘ_diff_𝕜 : DifferentiableAt 𝕜 Θ.symm (segmentTarget 𝕜 (f x₀) y s) :=
      (hΘsymm.contDiffAt (Θ.open_target.mem_nhds hs_tgt)).differentiableAt hn0
    have hcomp_id : (fderiv 𝕜 Θ.symm (segmentTarget 𝕜 (f x₀) y s)).comp (fderiv 𝕜 f (γ s)) =
        ContinuousLinearMap.id 𝕜 E := by
      have heq_s : Θ.symm (segmentTarget 𝕜 (f x₀) y s) = γ s := by rw [← hfg_s, Θ.left_inv hsΘ]
      have hd1 : DifferentiableAt 𝕜 Θ (Θ.symm (segmentTarget 𝕜 (f x₀) y s)) := by
        rw [hΘf, heq_s]; exact (hf.differentiable hn0) (γ s)
      simpa [hΘf, heq_s] using Θ.fderiv_symm_comp_fderiv hs_tgt hd1 hΘ_diff_𝕜
    have hsymm_eq :
        fderiv 𝕜 Θ.symm (segmentTarget 𝕜 (f x₀) y s) = ((e (γ s)).symm : F →L[𝕜] E) := by
      ext w
      simpa [← he (γ s)] using DFunLike.congr_fun hcomp_id ((e (γ s)).symm w)
    have hΘ_fderiv_ℝ : HasFDerivAt Θ.symm
        (((e (γ s)).symm : F →L[𝕜] E).restrictScalars ℝ) (segmentTarget 𝕜 (f x₀) y s) :=
      hsymm_eq ▸ hΘ_diff_𝕜.hasFDerivAt.restrictScalars ℝ
    exact (hΘ_fderiv_ℝ.comp_hasDerivWithinAt s
      (hasDerivWithinAt_segmentTarget (f x₀) y s (Icc 0 τ))).congr_of_eventuallyEq
      (eventually_of_mem hJ_nhds hcoincide) (hcoincide hsJ)
  have hbound : ∀ s ∈ Icc 0 τ, ‖((e (γ s)).symm : F →L[𝕜] E) (y - f x₀)‖ ≤ M * ‖y - f x₀‖ :=
    fun s _ ↦ ((e (γ s)).symm : F →L[𝕜] E).le_opNorm (y - f x₀) |>.trans
      (mul_le_mul_of_nonneg_right (hM (γ s)) (norm_nonneg _))
  exact (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs₂ hs₁

private lemma exists_segmentLift_step {f : E → F} (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f)
    {e : E → E ≃L[𝕜] F} (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x)
    {x₀ : E} {y : F} {τs : ℝ} (hτs_nn : 0 ≤ τs) (hlt : τs < 1)
    {γs : ℝ → E} (hγs : IsSegmentLiftOn 𝕜 f x₀ y τs γs) :
    ∃ τ' ∈ Icc (0 : ℝ) 1, τs < τ' ∧ ∃ γext : ℝ → E, IsSegmentLiftOn 𝕜 f x₀ y τ' γext := by
  obtain ⟨Θ, hΘf, hτsΘ, _, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf.contDiffOn isOpen_univ
      (mem_univ (γs τs)) hn (he (γs τs))
  have hℓ_cont : Continuous (segmentTarget 𝕜 (f x₀) y) := continuous_segmentTarget (f x₀) y
  have hfg_τs : Θ (γs τs) = segmentTarget 𝕜 (f x₀) y τs := by
    rw [hΘf, hγs.2.2 τs ⟨hτs_nn, le_rfl⟩]
  have hτs_tgt : segmentTarget 𝕜 (f x₀) y τs ∈ Θ.target := hfg_τs ▸ Θ.map_source hτsΘ
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.1 (Θ.open_target.preimage hℓ_cont) τs hτs_tgt
  let τ' : ℝ := min 1 (τs + δ / 2)
  have hτs_lt_τ' : τs < τ' := lt_min hlt (by linarith)
  have hIcc_tgt : ∀ u ∈ Icc τs τ', segmentTarget 𝕜 (f x₀) y u ∈ Θ.target := fun u hu ↦
    hball (Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_lt]
      have hu2 : u ≤ τs + δ / 2 := hu.2.trans (min_le_right _ _)
      exact ⟨by linarith [hu.1], by linarith⟩))
  classical
  let γext : ℝ → E := fun u ↦ if u ≤ τs then γs u else Θ.symm (segmentTarget 𝕜 (f x₀) y u)
  have hagree_τs : γs τs = Θ.symm (segmentTarget 𝕜 (f x₀) y τs) := by
    rw [← hfg_τs, Θ.left_inv hτsΘ]
  have hγext_cont : ContinuousOn γext (Icc 0 τ') := by
    rw [(Icc_union_Icc_eq_Icc hτs_nn hτs_lt_τ'.le).symm,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hγs.1.congr fun u hu ↦ by simp [γext, hu.2],
      (Θ.continuousOn_symm.comp hℓ_cont.continuousOn hIcc_tgt).congr fun u hu ↦ ?_⟩
    by_cases hle : u ≤ τs
    · have hueq : u = τs := le_antisymm hle hu.1
      subst hueq; simp [γext, hagree_τs]
    · simp [γext, hle]
  refine ⟨τ', ⟨hτs_nn.trans hτs_lt_τ'.le, min_le_left _ _⟩, hτs_lt_τ', γext, hγext_cont,
    by simp [γext, hτs_nn, hγs.2.1], fun u hu ↦ ?_⟩
  by_cases hle : u ≤ τs
  · simp only [γext, hle, ↓reduceIte]; exact hγs.2.2 u ⟨hu.1, hle⟩
  · simp only [γext, hle, ↓reduceIte]
    exact (congrFun hΘf (Θ.symm (segmentTarget 𝕜 (f x₀) y u))).symm.trans
      (Θ.right_inv (hIcc_tgt u ⟨le_of_not_ge hle, hu.2⟩))

private lemma exists_global_segmentLift {f : E → F} (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f)
    {e : E → E ≃L[𝕜] F} (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x)
    {M : ℝ} (hM : ∀ x : E, ‖((e x).symm : F →L[𝕜] E)‖ ≤ M) (x₀ : E) (y : F) :
    ∃ γ : ℝ → E, IsSegmentLiftOn 𝕜 f x₀ y 1 γ := by
  have hloc : IsLocalHomeomorph f := isLocalHomeomorph_of_fderiv_equiv hn hf fun x ↦ ⟨e x, he x⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  let S : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ∃ γ : ℝ → E, IsSegmentLiftOn 𝕜 f x₀ y τ γ}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun _ ↦ x₀, continuousOn_const, rfl,
    fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; simp [segmentTarget]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hτ ↦ hτ.1.2⟩
  let τs : ℝ := sSup S
  have hτs_nonneg : 0 ≤ τs := le_csSup hS_bdd h0S
  have hτs_le_one : τs ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ hτ ↦ hτ.1.2
  have hτs_mem : τs ∈ S := by
    rcases hτs_nonneg.eq_or_lt with h0 | hpos
    · exact h0 ▸ h0S
    · classical
      have hex_gt : ∀ s ∈ Ico 0 τs, ∃ τ ∈ S, s ≤ τ := fun s hs ↦ by
        by_contra! hlt
        exact hs.2.not_ge (csSup_le ⟨0, h0S⟩ fun τ hτ ↦ (hlt τ hτ).le)
      let τOf : ∀ s : ℝ, s ∈ Ico 0 τs → ℝ := fun s hs ↦ (hex_gt s hs).choose
      let γOf : ∀ s : ℝ, ∀ hs : s ∈ Ico 0 τs, ℝ → E :=
        fun s hs ↦ (hex_gt s hs).choose_spec.1.2.choose
      let γ₀ : ℝ → E := fun s ↦ if hs : s ∈ Ico 0 τs then γOf s hs s else x₀
      have hγ₀_agree : ∀ (τ : ℝ) (γ : ℝ → E) (hτ : 0 ≤ τ) (hγ : IsSegmentLiftOn 𝕜 f x₀ y τ γ)
          (s : ℝ) (hs_lt : s ∈ Ico 0 τs) (hs_τ : s ∈ Icc 0 τ), γ₀ s = γ s := by
        intro τ γ hτ hγ s hs_lt hs_τ
        have hspec := (hex_gt s hs_lt).choose_spec
        have hγOf : IsSegmentLiftOn 𝕜 f x₀ y (τOf s hs_lt) (γOf s hs_lt) :=
          hspec.1.2.choose_spec
        let m := min (τOf s hs_lt) τ
        have hm1 : Icc 0 m ⊆ Icc 0 (τOf s hs_lt) := Icc_subset_Icc_right (min_le_left _ _)
        have hm2 : Icc 0 m ⊆ Icc 0 τ := Icc_subset_Icc_right (min_le_right _ _)
        have heq_m := eqOn_lifts_of_isLocalHomeomorph hloc (convex_Icc 0 m).isPreconnected
          ⟨le_rfl, le_min hspec.1.1.1 hτ⟩ (hγOf.1.mono hm1) (hγ.1.mono hm2)
          (hγOf.2.1.trans hγ.2.1.symm)
          fun u hu ↦ (hγOf.2.2 u (hm1 hu)).trans (hγ.2.2 u (hm2 hu)).symm
        change (if hs : s ∈ Ico 0 τs then γOf s hs s else x₀) = γ s
        simp only [hs_lt]
        exact heq_m ⟨hs_τ.1, le_min hspec.2 hs_τ.2⟩
      let C : ℝ≥0 := ⟨M * ‖y - f x₀‖, mul_nonneg hM0 (norm_nonneg _)⟩
      have hlip_Ico : LipschitzOnWith C γ₀ (Ico 0 τs) := by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro s₁ hs₁ s₂ hs₂
        obtain ⟨τ₁, hτ₁S, hs₁τ₁⟩ := hex_gt s₁ hs₁
        obtain ⟨τ₂, hτ₂S, hs₂τ₂⟩ := hex_gt s₂ hs₂
        rcases le_total τ₁ τ₂ with h12 | h21
        · obtain ⟨γ₂, hγ₂⟩ := hτ₂S.2
          rw [hγ₀_agree τ₂ γ₂ hτ₂S.1.1 hγ₂ s₁ hs₁ ⟨hs₁.1, hs₁τ₁.trans h12⟩,
            hγ₀_agree τ₂ γ₂ hτ₂S.1.1 hγ₂ s₂ hs₂ ⟨hs₂.1, hs₂τ₂⟩]
          exact norm_segmentLift_sub_le hn hf he hM hγ₂ ⟨hs₁.1, hs₁τ₁.trans h12⟩ ⟨hs₂.1, hs₂τ₂⟩
        · obtain ⟨γ₁, hγ₁⟩ := hτ₁S.2
          rw [hγ₀_agree τ₁ γ₁ hτ₁S.1.1 hγ₁ s₁ hs₁ ⟨hs₁.1, hs₁τ₁⟩,
            hγ₀_agree τ₁ γ₁ hτ₁S.1.1 hγ₁ s₂ hs₂ ⟨hs₂.1, hs₂τ₂.trans h21⟩]
          exact norm_segmentLift_sub_le hn hf he hM hγ₁ ⟨hs₁.1, hs₁τ₁⟩ ⟨hs₂.1, hs₂τ₂.trans h21⟩
      obtain ⟨γ', hγ'_cont, hγ'_eq, hγ'_lim⟩ :=
        exists_continuousOn_Icc_of_lipschitzOnWith_Ico hpos hlip_Ico
      refine ⟨⟨hτs_nonneg, hτs_le_one⟩, γ', hγ'_cont, ?_, fun s hs ↦ ?_⟩
      · obtain ⟨γz, hγz⟩ := h0S.2
        rw [hγ'_eq ⟨le_rfl, hpos⟩, hγ₀_agree 0 γz le_rfl hγz 0 ⟨le_rfl, hpos⟩ ⟨le_rfl, le_rfl⟩,
          hγz.2.1]
      · rcases hs.2.lt_or_eq with hlt | rfl
        · obtain ⟨τ, hτS, hsτ⟩ := hex_gt s ⟨hs.1, hlt⟩
          obtain ⟨γτ, hγτ⟩ := hτS.2
          rw [hγ'_eq ⟨hs.1, hlt⟩, hγ₀_agree τ γτ hτS.1.1 hγτ s ⟨hs.1, hlt⟩ ⟨hs.1, hsτ⟩]
          exact hγτ.2.2 s ⟨hs.1, hsτ⟩
        · have hf_lim : Tendsto (f ∘ γ₀) (𝓝[<] τs) (𝓝 (f (γ' τs))) :=
            (hf.continuous.tendsto (γ' τs)).comp hγ'_lim
          have hℓ_lim : Tendsto (segmentTarget 𝕜 (f x₀) y) (𝓝[<] τs)
              (𝓝 (segmentTarget 𝕜 (f x₀) y τs)) :=
            ((continuous_segmentTarget (f x₀) y).tendsto τs).mono_left inf_le_left
          have hfeq_ev : f ∘ γ₀ =ᶠ[𝓝[<] τs] segmentTarget 𝕜 (f x₀) y := by
            filter_upwards [Ico_mem_nhdsLT hpos] with u hu
            obtain ⟨τ, hτS, huτ⟩ := hex_gt u hu
            obtain ⟨γτ, hγτ⟩ := hτS.2
            change f (γ₀ u) = segmentTarget 𝕜 (f x₀) y u
            rw [hγ₀_agree τ γτ hτS.1.1 hγτ u hu ⟨hu.1, huτ⟩]
            exact hγτ.2.2 u ⟨hu.1, huτ⟩
          have : (𝓝[<] τs).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
          exact tendsto_nhds_unique hf_lim (hℓ_lim.congr' hfeq_ev.symm)
  have hτs_eq_one : τs = 1 := by
    by_contra hne
    obtain ⟨γs, hγs⟩ := hτs_mem.2
    obtain ⟨τ', hτ'I, hlt', γext, hγext⟩ :=
      exists_segmentLift_step hn hf he hτs_nonneg (lt_of_le_of_ne hτs_le_one hne) hγs
    exact hlt'.not_ge (le_csSup hS_bdd ⟨hτ'I, γext, hγext⟩)
  exact (hτs_eq_one ▸ hτs_mem).2

private lemma continuousAt_endpoint_of_segmentLiftFamily {f : E → F} (hn : 1 ≤ n)
    (hf : ContDiff 𝕜 n f) {e : E → E ≃L[𝕜] F}
    (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x) {M : ℝ}
    (hM : ∀ x : E, ‖((e x).symm : F →L[𝕜] E)‖ ≤ M)
    {Γ₀ : F → ℝ → E} (hΓ₀ : ∀ y : F, IsSegmentLiftOn 𝕜 f 0 y 1 (Γ₀ y)) (y₀ : F) :
    ContinuousAt (fun y : F ↦ Γ₀ y 1) y₀ := by
  have hloc : IsLocalHomeomorph f := isLocalHomeomorph_of_fderiv_equiv hn hf fun x ↦ ⟨e x, he x⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let I1 : Set ℝ := Icc (0 : ℝ) 1
  have : PreconnectedSpace I1 :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc 0 1).isPreconnected
  let T : Set I1 := {t : I1 | ContinuousAt (fun y : F ↦ Γ₀ y t.val) y₀}
  have h0T : (⟨0, le_rfl, zero_le_one⟩ : I1) ∈ T := by
    change ContinuousAt (fun y : F ↦ Γ₀ y 0) y₀
    rw [show (fun y : F ↦ Γ₀ y 0) = fun _ ↦ (0 : E) from funext fun y ↦ (hΓ₀ y).2.1]
    exact continuousAt_const
  have hT_closed : IsClosed T := isClosed_iff_clusterPt.2 fun t ht_cl ↦ by
    change ContinuousAt (fun y : F ↦ Γ₀ y t.val) y₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let R : ℝ := ‖y₀ - f 0‖ + 1
    have hMR_pos : 0 < M * R + 1 := by positivity
    let η : ℝ := ε / (4 * (M * R + 1))
    obtain ⟨s, hs_ball, hsT⟩ :=
      clusterPt_principal_iff.1 ht_cl (Metric.ball t η)
        (Metric.ball_mem_nhds t (div_pos hε (by positivity)))
    have hst : ‖(t : ℝ) - s‖ < η := by
      rw [norm_sub_rev]
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.1 hs_ball
    have hsT_cont : ContinuousAt (fun y : F ↦ Γ₀ y s.val) y₀ := hsT
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hsT_cont (ε / 2) (half_pos hε)
    refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun y hy ↦ ?_⟩
    have hy_1 : ‖y - y₀‖ < 1 := by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    have hy_R : ‖y - f 0‖ ≤ R :=
      calc
        ‖y - f 0‖ = ‖(y - y₀) + (y₀ - f 0)‖ := by congr 1; abel
        _ ≤ ‖y - y₀‖ + ‖y₀ - f 0‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hy₀_R : ‖y₀ - f 0‖ ≤ R := by simp [R]
    have hlip_y : ‖Γ₀ y t.val - Γ₀ y s.val‖ ≤ ε / 4 :=
      calc
        ‖Γ₀ y t.val - Γ₀ y s.val‖ ≤ (M * ‖y - f 0‖) * ‖(t : ℝ) - s‖ :=
          norm_segmentLift_sub_le hn hf he hM (hΓ₀ y) t.property s.property
        _ ≤ (M * R) * η := by gcongr
        _ ≤ (M * R + 1) * η := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp [hMR_pos.ne']
    have hlip_y₀ : ‖Γ₀ y₀ s.val - Γ₀ y₀ t.val‖ ≤ ε / 4 :=
      calc
        ‖Γ₀ y₀ s.val - Γ₀ y₀ t.val‖ ≤ (M * ‖y₀ - f 0‖) * ‖(s : ℝ) - t‖ :=
          norm_segmentLift_sub_le hn hf he hM (hΓ₀ y₀) s.property t.property
        _ = (M * ‖y₀ - f 0‖) * ‖(t : ℝ) - s‖ := by rw [norm_sub_rev (s : ℝ) t]
        _ ≤ (M * R) * η := by gcongr
        _ ≤ (M * R + 1) * η := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp [hMR_pos.ne']
    have hmid : ‖Γ₀ y s.val - Γ₀ y₀ s.val‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁ (hy.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    calc
      ‖Γ₀ y t.val - Γ₀ y₀ t.val‖ =
          ‖(Γ₀ y t.val - Γ₀ y s.val) + (Γ₀ y s.val - Γ₀ y₀ s.val) +
              (Γ₀ y₀ s.val - Γ₀ y₀ t.val)‖ := by
        congr 1; abel
      _ ≤ ‖Γ₀ y t.val - Γ₀ y s.val‖ + ‖Γ₀ y s.val - Γ₀ y₀ s.val‖ + ‖Γ₀ y₀ s.val - Γ₀ y₀ t.val‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.2 fun t htT ↦ by
    obtain ⟨Θ, hΘf, htΘ, _, _⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hf.contDiffOn isOpen_univ
        (mem_univ (Γ₀ y₀ t.val)) hn (he (Γ₀ y₀ t.val))
    have hfg_t : Θ (Γ₀ y₀ t.val) = segmentTarget 𝕜 (f 0) y₀ t.val := by
      rw [hΘf, (hΓ₀ y₀).2.2 t.val t.property]
    obtain ⟨ρ, hρ_pos, hρ_tgt⟩ :=
      Metric.isOpen_iff.1 Θ.open_target _ (hfg_t ▸ Θ.map_source htΘ)
    obtain ⟨δs, hδs_pos, hδs⟩ :=
      Metric.continuousAt_iff.1
        ((continuous_segmentTarget (𝕜 := 𝕜) (f 0) y₀).continuousAt (x := t.val)) (ρ / 2)
        (half_pos hρ_pos)
    have hVy_src : (fun y : F ↦ Γ₀ y t.val) ⁻¹' Θ.source ∈ 𝓝 y₀ :=
      htT.preimage_mem_nhds (Θ.open_source.mem_nhds htΘ)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t hδs_pos) fun s hs_ball ↦ ?_
    have hst_lt : ‖(s : ℝ) - t.val‖ < δs := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.1 hs_ball
    have huIcc_sub : uIcc t.val s.val ⊆ Icc 0 1 := uIcc_subset_Icc t.property s.property
    have hV_eq : (fun y : F ↦ Γ₀ y s.val) =ᶠ[𝓝 y₀]
        fun y : F ↦ Θ.symm (segmentTarget 𝕜 (f 0) y s.val) := by
      filter_upwards [hVy_src, Metric.ball_mem_nhds y₀ (half_pos hρ_pos)] with y hy_src hy_ball
      have huIcc_tgt : ∀ u ∈ uIcc t.val s.val, segmentTarget 𝕜 (f 0) y u ∈ Θ.target := fun u hu ↦ by
        apply hρ_tgt; rw [Metric.mem_ball, dist_eq_norm]
        have hut : dist u t.val < δs := by
          rw [Real.dist_eq]
          have hle : |u - t.val| ≤ |s.val - t.val| := by
            rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]
              linarith
            · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]
              linarith
          exact hle.trans_lt (by simpa [Real.dist_eq] using hst_lt)
        have h1 := norm_segmentTarget_sub_le (𝕜 := 𝕜) (f 0) y y₀ (huIcc_sub hu)
        have h2 : ‖segmentTarget 𝕜 (f 0) y₀ u - segmentTarget 𝕜 (f 0) y₀ t.val‖ < ρ / 2 := by
          simpa [dist_eq_norm] using hδs hut
        have hy_lt : ‖y - y₀‖ < ρ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy_ball
        calc
          ‖segmentTarget 𝕜 (f 0) y u - segmentTarget 𝕜 (f 0) y₀ t.val‖ ≤
              ‖segmentTarget 𝕜 (f 0) y u - segmentTarget 𝕜 (f 0) y₀ u‖ +
                ‖segmentTarget 𝕜 (f 0) y₀ u - segmentTarget 𝕜 (f 0) y₀ t.val‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ρ := by linarith
      have hcoinc : EqOn (Γ₀ y) (fun u ↦ Θ.symm (segmentTarget 𝕜 (f 0) y u))
          (uIcc t.val s.val) := by
        refine eqOn_lifts_of_isLocalHomeomorph hloc isPreconnected_uIcc left_mem_uIcc
          ((hΓ₀ y).1.mono huIcc_sub) ?_ ?_ ?_
        · exact Θ.continuousOn_symm.comp
            (continuous_segmentTarget (𝕜 := 𝕜) (f 0) y).continuousOn huIcc_tgt
        · have hft : Θ (Γ₀ y t.val) = segmentTarget 𝕜 (f 0) y t.val := by
            rw [hΘf, (hΓ₀ y).2.2 t.val t.property]
          have hsrc_t : Γ₀ y t.val ∈ Θ.source := hy_src
          rw [← hft, Θ.left_inv hsrc_t]
        · intro u hu
          exact ((hΓ₀ y).2.2 u (huIcc_sub hu)).trans
            ((Θ.right_inv (huIcc_tgt u hu)).symm.trans
              (congrFun hΘf (Θ.symm (segmentTarget 𝕜 (f 0) y u))))
      exact hcoinc right_mem_uIcc
    have hcont_seg_y : Continuous (fun y : F ↦ segmentTarget 𝕜 (f 0) y s.val) := by
      simp only [segmentTarget_def]; fun_prop
    have hmem_s : segmentTarget 𝕜 (f 0) y₀ s.val ∈ Θ.target :=
      hρ_tgt (Metric.mem_ball.2 ((hδs hst_lt).trans (half_lt_self hρ_pos)))
    have hc_symm : ContinuousAt Θ.symm (segmentTarget 𝕜 (f 0) y₀ s.val) :=
      Θ.continuousOn_symm.continuousAt (Θ.open_target.mem_nhds hmem_s)
    exact (ContinuousAt.comp (f := fun y : F ↦ segmentTarget 𝕜 (f 0) y s.val)
      hc_symm hcont_seg_y.continuousAt).congr hV_eq.symm
  exact isPreconnected_univ.subset_isClopen ⟨hT_closed, hT_open⟩
    ⟨⟨0, le_rfl, zero_le_one⟩, trivial, h0T⟩ (mem_univ (⟨1, zero_le_one, le_rfl⟩ : I1))

/-- Banach-space Hadamard–Lévy global inverse function theorem: over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$ with $E$ complete and $1 \le n$, if $f \in C^n(E, F)$ has invertible Fréchet
derivative $Df(x) = e(x) : E \simeq_L F$ everywhere with $\|(Df(x))^{-1}\| \le M$, then $f$ is a
global $C^n$ diffeomorphism with $M$-Lipschitz inverse $\|x_1 - x_2\| \le M \|f(x_1) - f(x_2)\|$. -/
theorem isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le {f : E → F}
    (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f) {e : E → E ≃L[𝕜] F}
    (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x) {M : ℝ}
    (hM : ∀ x : E, ‖((e x).symm : F →L[𝕜] E)‖ ≤ M) :
    IsContDiffDiffeomorph 𝕜 n f ∧ ∀ x₁ x₂ : E, ‖x₁ - x₂‖ ≤ M * ‖f x₁ - f x₂‖ := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hloc : IsLocalHomeomorph f := isLocalHomeomorph_of_fderiv_equiv hn hf fun x ↦ ⟨e x, he x⟩
  let Γ : E → F → ℝ → E := fun x₀ y ↦ (exists_global_segmentLift hn hf he hM x₀ y).choose
  have hΓ_spec : ∀ x₀ y, IsSegmentLiftOn 𝕜 f x₀ y 1 (Γ x₀ y) :=
    fun x₀ y ↦ (exists_global_segmentLift hn hf he hM x₀ y).choose_spec
  let g : F → E := fun y ↦ Γ 0 y 1
  have hright : RightInverse g f := fun y ↦ by
    simpa [g, segmentTarget] using (hΓ_spec 0 y).2.2 1 ⟨zero_le_one, le_rfl⟩
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun y₀ ↦
    continuousAt_endpoint_of_segmentLiftFamily hn hf he hM (hΓ_spec 0) y₀
  have hleft : LeftInverse g f := by
    have hg_f0 : g (f 0) = 0 :=
      eqOn_lifts_of_isLocalHomeomorph hloc (convex_Icc 0 1).isPreconnected ⟨le_rfl, zero_le_one⟩
        (hΓ_spec 0 (f 0)).1 continuousOn_const (hΓ_spec 0 (f 0)).2.1
        (fun s hs ↦ ((hΓ_spec 0 (f 0)).2.2 s hs).trans (by simp [segmentTarget, sub_smul]))
        ⟨zero_le_one, le_rfl⟩
    intro x₁
    let α : ℝ → E := fun r ↦ (1 - r) • (0 : E) + r • x₁
    have hα_cont : Continuous α := by fun_prop
    have heq_α := eqOn_lifts_of_isLocalHomeomorph hloc (convex_Icc 0 1).isPreconnected
      ⟨le_rfl, zero_le_one⟩ (hg_cont.comp (hf.continuous.comp hα_cont)).continuousOn
      hα_cont.continuousOn (by simp [α, hg_f0]) fun r _ ↦ hright (f (α r))
    simpa [α] using heq_α ⟨zero_le_one, le_rfl⟩
  let e_hom : E ≃ₜ F :=
    { toFun := f, invFun := g, left_inv := hleft, right_inv := hright,
      continuous_toFun := hf.continuous, continuous_invFun := hg_cont }
  refine ⟨e_hom.isContDiffDiffeomorph_of_isInvertible_fderiv hf fun x ↦ ⟨e x, he x⟩,
    fun x₁ x₂ ↦ ?_⟩
  have hγx := hΓ_spec x₂ (f x₁)
  have hγx1 : Γ x₂ (f x₁) 1 = x₁ :=
    hleft.injective (by simpa [segmentTarget] using hγx.2.2 1 ⟨zero_le_one, le_rfl⟩)
  simpa [hγx1, hγx.2.1] using norm_segmentLift_sub_le hn hf he hM hγx
    (s₁ := 1) ⟨zero_le_one, le_rfl⟩ (s₂ := 0) ⟨le_rfl, zero_le_one⟩

/-- Global $C^n$ diffeomorphism part of the Banach-space Hadamard–Lévy theorem. -/
theorem isContDiffDiffeomorph_of_norm_fderiv_symm_le {f : E → F}
    (hn : 1 ≤ n) (hf : ContDiff 𝕜 n f) {e : E → E ≃L[𝕜] F}
    (he : ∀ x : E, (e x : E →L[𝕜] F) = fderiv 𝕜 f x) {M : ℝ}
    (hM : ∀ x : E, ‖((e x).symm : F →L[𝕜] E)‖ ≤ M) :
    IsContDiffDiffeomorph 𝕜 n f :=
  (isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le hn hf he hM).1

end HadamardLevy

end

end

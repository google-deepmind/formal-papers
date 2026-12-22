module

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# $C^2$ Kernel Feature Maps and Matérn-$C^2$ Global Lipschitz Bounds

Second-order Taylor remainder estimates on convex subsets of real normed spaces, local Lipschitz
regularity of reproducing-kernel feature maps and kernels for general $C^2$ scalar kernels on
compact sets in proper normed spaces, and sharp global quantitative Lipschitz bounds for the
Matérn-$C^2$ ($\nu = 3/2$) kernel and its native-space functions on arbitrary real seminormed
additive groups.

## Main declarations

* `ContDiffOn.norm_taylorRemainder_two_le_of_convex`: second-order Taylor remainder bound
  $\|G(y) - G(x) - DG(x)(y - x)\| \le \frac{1}{2} D \|y - x\|^2$ on a convex set $S \subseteq V$.
* `RKHS.abs_sub_le_norm_kerFun_sub_mul_norm`: reproducing Lipschitz transfer
  $|f(x) - f(y)| \le \|k_x - k_y\|_{\mathcal{H}} \|f\|_{\mathcal{H}}$.
* `RKHS.exists_norm_kerFun_le_of_isCompact`: uniform feature norm bound on a compact set for a
  continuous kernel.
* `RKHS.exists_norm_kerFun_sub_le_of_isCompact`, `RKHS.exists_lipschitzOn_kernel_of_isCompact`:
  Lipschitz continuity of the feature map $x \mapsto k_x$ and kernel sections on a compact subset
  of an open $C^2$ locus in a proper real normed space.
* `RadialBasis.one_sub_maternC2Profile_le`, `RadialBasis.one_sub_maternC2Kernel_le`,
  `RadialBasis.norm_kerFun_maternC2Kernel`, `RadialBasis.norm_kerFun_sub_maternC2Kernel_le`,
  `RadialBasis.abs_maternC2Kernel_sub_le`, `RadialBasis.abs_sub_le_maternC2Kernel`: global
  quadratic diagonal expansion bound, unit feature norm, and $c$-Lipschitz regularity of the
  Matérn-$C^2$ kernel, feature map, and native-space functions.

## Formalization notes

None.

## References

* Santosh Mohan Rajkumar, Dibyasri Barman, Kumar Vikram Singh, Debdipta Goswami, *On Data-Driven
  Koopman Representations of Nonlinear Delay Differential Equations*, arXiv:2604.03086 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Second-Order Taylor Remainder Bound on Convex Sets -/

namespace ContDiffOn

/-- Second-order Taylor remainder estimate on a convex subset $S$ of a real normed space:
if $G$ is $C^2$ on an open neighborhood $V \supseteq S$ and $\|D^2 G(w)\| \le D$ for all
$w \in S$, then $\|G(y) - G(x) - DG(x)(y - x)\| \le \frac{1}{2} D \|y - x\|^2$ for all
$x, y \in S$. -/
theorem norm_taylorRemainder_two_le_of_convex {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S V : Set E}
    (hS : Convex ℝ S) (hVopen : IsOpen V) (hSV : S ⊆ V) {G : E → F}
    (hG : ContDiffOn ℝ 2 G V) {D : ℝ} (hD : ∀ w ∈ S, ‖iteratedFDeriv ℝ 2 G w‖ ≤ D)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖G y - G x - fderiv ℝ G x (y - x)‖ ≤ (1 / 2 : ℝ) * D * ‖y - x‖ ^ 2 := by
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦ by
    have h1 : (1 - t) • x + t • y ∈ S :=
      hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have h2 : (1 - t) • x + t • y = γ t := by
      dsimp [γ, v]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [← h2]
  have hγDeriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hGat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 G (γ t) := fun t ht ↦
    hG.contDiffAt (hVopen.mem_nhds (hSV (hγS t ht)))
  let h : ℝ → F := fun s ↦ fderiv ℝ G (γ s) v
  let h' : ℝ → F := fun s ↦ iteratedFDeriv ℝ 2 G (γ s) ![v, v]
  have hhDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs ↦ by
    have hD1 : DifferentiableAt ℝ (fderiv ℝ G) (γ s) :=
      ((hGat s hs).fderiv_right (m := (1 : ℕ)) le_rfl).differentiableAt (by decide)
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ G (γ s)) (fderiv ℝ (fderiv ℝ G) (γ s) v) s :=
      hD1.hasFDerivAt.comp_hasDerivAt s (hγDeriv s)
    have happly := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt s hcomp
    have heq : (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ (fderiv ℝ G) (γ s) v) = h' s := by
      simp [h', iteratedFDeriv_two_apply]
    rwa [heq] at happly
  have hhBound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h' s‖ ≤ D * ‖v‖ ^ 2 := fun s hs ↦ by
    calc
      ‖iteratedFDeriv ℝ 2 G (γ s) ![v, v]‖
        ≤ ‖iteratedFDeriv ℝ 2 G (γ s)‖ * ∏ i : Fin 2, ‖![v, v] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 G (γ s)‖ * ‖v‖ ^ 2 := by
          rw [Fin.prod_univ_two, sq]
          rfl
      _ ≤ D * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hD (γ s) (hγS s hs)) (sq_nonneg ‖v‖)
  let g : ℝ → F := fun t ↦ G (γ t) - G x - t • fderiv ℝ G x v
  let g' : ℝ → F := fun t ↦ h t - h 0
  have hgDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hG1 : DifferentiableAt ℝ G (γ t) := (hGat t ht).differentiableAt (by decide)
    have h1 : HasDerivAt (fun t ↦ G (γ t)) (h t) t :=
      hG1.hasFDerivAt.comp_hasDerivAt t (hγDeriv t)
    have h2 : HasDerivAt (fun t : ℝ ↦ G (γ t) - G x) (h t) t := h1.sub_const (G x)
    have h3 : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ G x v) (h 0) t := by
      simpa [h, γ] using (hasDerivAt_id t).smul_const (fderiv ℝ G x v)
    exact h2.sub h3
  have hgBound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ D * ‖v‖ ^ 2 * t := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2.le
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := h) (f' := h') (C := D * ‖v‖ ^ 2) (a := 0) (b := t)
      (fun s hs ↦ (hhDeriv s (hsub hs)).hasDerivWithinAt)
      (fun s hs ↦ hhBound s (hsub (Set.Ico_subset_Icc_self hs)))
      t (Set.right_mem_Icc.mpr ht.1)
    simpa [g', sub_zero] using hseg
  let B : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * D * ‖v‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ D * ‖v‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    dsimp [B, B']
    convert (((hasDerivAt_id' t).pow 2).const_mul ((1 / 2 : ℝ) * D * ‖v‖ ^ 2)) using 1
    norm_num
    ring
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := g) (f' := g') (B := B) (B' := B') (a := 0) (b := 1)
    (fun t ht ↦ (hgDeriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hgDeriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [g, γ, B]) hB hgBound (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = G y - G x - fderiv ℝ G x (y - x) := by
    simp [g, γ, v]
  have hB1 : B 1 = (1 / 2 : ℝ) * D * ‖y - x‖ ^ 2 := by
    simp [B, v]
  rwa [hg1, hB1] at hfence

end ContDiffOn

/-! ### 2. Feature Bounds and Local Lipschitz Regularity for $C^2$ Reproducing Kernels -/

namespace RKHS

private lemma inner_kerFun_one_eq_eval {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x : Ω) (f : H) :
    ⟪RKHS.kerFun H x 1, f⟫_ℝ = f x := by
  simp

private lemma norm_kerFun_one_sq {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x : Ω) :
    ‖RKHS.kerFun H x 1‖ ^ 2 = RKHS.kernel H x x 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_kerFun_one_eq_eval, RKHS.kerFun_apply]

private lemma norm_kerFun_one_sub_sq {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x z : Ω) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H z 1‖ ^ 2 =
      RKHS.kernel H x x 1 - 2 * RKHS.kernel H x z 1 + RKHS.kernel H z z 1 := by
  have hsymm : RKHS.kernel H z x 1 = RKHS.kernel H x z 1 := by
    calc RKHS.kernel H z x 1 = RKHS.kerFun H x 1 z := (kerFun_apply H x 1 z).symm
      _ = ⟪RKHS.kerFun H z 1, RKHS.kerFun H x 1⟫_ℝ := (inner_kerFun_one_eq_eval z _).symm
      _ = ⟪RKHS.kerFun H x 1, RKHS.kerFun H z 1⟫_ℝ := real_inner_comm _ _
      _ = RKHS.kerFun H z 1 x := inner_kerFun_one_eq_eval x _
      _ = RKHS.kernel H x z 1 := kerFun_apply H z 1 x
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_kerFun_one_eq_eval, inner_kerFun_one_eq_eval, inner_kerFun_one_eq_eval,
    inner_kerFun_one_eq_eval, kerFun_apply H, kerFun_apply H, kerFun_apply H,
    kerFun_apply H, hsymm]
  ring

/-- Reproducing Lipschitz transfer: for every element $f$ of a real scalar RKHS,
$|f(x) - f(y)| \le \|k_x - k_y\|_{\mathcal{H}} \|f\|_{\mathcal{H}}$. -/
theorem abs_sub_le_norm_kerFun_sub_mul_norm {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (f : H) (x y : Ω) :
    |f x - f y| ≤ ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ * ‖f‖ := by
  have heq : f x - f y = ⟪RKHS.kerFun H x 1 - RKHS.kerFun H y 1, f⟫_ℝ := by
    rw [inner_sub_left, inner_kerFun_one_eq_eval, inner_kerFun_one_eq_eval]
  rw [heq]
  exact abs_real_inner_le_norm _ f

/-- Uniform feature-norm bound on a compact set $S$ whenever the reproducing kernel is
continuous on $S \times S$. -/
theorem exists_norm_kerFun_le_of_isCompact {E H : Type*} [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {S : Set E} (hS : IsCompact S) {k : E → E → ℝ}
    (hk_cont : ContinuousOn (Function.uncurry k) (S ×ˢ S))
    (hk : ∀ x y : E, RKHS.kernel H x y 1 = k x y) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ S, ‖RKHS.kerFun H x 1‖ ≤ C₀ := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  have hdiag : ContinuousOn (fun x : E ↦ Real.sqrt (k x x)) S :=
    (hk_cont.comp (continuous_id.prodMk continuous_id).continuousOn fun x hx ↦ ⟨hx, hx⟩).sqrt
  obtain ⟨x₀, _, hx₀⟩ := hS.exists_isMaxOn hSne hdiag
  refine ⟨Real.sqrt (k x₀ x₀), Real.sqrt_nonneg _, fun x hx ↦ ?_⟩
  have hnorm : ∀ z : E, ‖RKHS.kerFun H z 1‖ = Real.sqrt (k z z) := fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_kerFun_one_sq, hk]
  rw [hnorm x]
  exact hx₀ hx

private lemma opNorm_inr_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.inr ℝ E E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]

private lemma opNorm_diagCLM_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖(ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]

private lemma norm_iteratedFDeriv_two_left_slice_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V) {K : E × E → ℝ}
    (hK : ContDiffOn ℝ 2 K (V ×ˢ V)) {x w : E} (hx : x ∈ V) (hw : w ∈ V)
    {M : ℝ} (hM : ‖iteratedFDeriv ℝ 2 K (x, w)‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 (fun z : E ↦ K (x, z)) w‖ ≤ M := by
  let L₁ : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  let Kx : E × E → ℝ := fun p ↦ K ((x, (0 : E)) + p)
  let W₁ : Set (E × E) := (fun p : E × E ↦ (x, (0 : E)) + p) ⁻¹' (V ×ˢ V)
  have hW₁_open : IsOpen W₁ := (hV.prod hV).preimage (continuous_const.add continuous_id)
  have hKx_c2 : ContDiffOn ℝ 2 Kx W₁ :=
    hK.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hp ↦ hp
  have hpre_open : IsOpen (L₁ ⁻¹' W₁) := hW₁_open.preimage L₁.continuous
  have hw_pre : w ∈ L₁ ⁻¹' W₁ := by simpa [W₁, L₁] using ⟨hx, hw⟩
  have hL₁w : L₁ w ∈ W₁ := hw_pre
  have hfun : (fun z : E ↦ K (x, z)) = Kx ∘ L₁ := by
    ext z
    simp [Kx, L₁]
  have heq : iteratedFDeriv ℝ 2 (Kx ∘ L₁) w =
      (iteratedFDeriv ℝ 2 Kx (L₁ w)).compContinuousLinearMap fun _ ↦ L₁ := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hpre_open hw_pre,
      L₁.iteratedFDerivWithin_comp_right hKx_c2 hW₁_open.uniqueDiffOn hpre_open.uniqueDiffOn
        hL₁w le_rfl,
      iteratedFDerivWithin_of_isOpen 2 hW₁_open hL₁w]
  have hshift : iteratedFDeriv ℝ 2 Kx (L₁ w) = iteratedFDeriv ℝ 2 K (x, w) := by
    simpa [Kx, L₁] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := K) 2 (x, (0 : E)) (0, w)
  rw [hfun, heq, hshift]
  calc
    ‖(iteratedFDeriv ℝ 2 K (x, w)).compContinuousLinearMap fun _ ↦ L₁‖
      ≤ ‖iteratedFDeriv ℝ 2 K (x, w)‖ * ∏ _i : Fin 2, ‖L₁‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ M * ∏ _i : Fin 2, (1 : ℝ) := by
        gcongr
        · exact (norm_nonneg _).trans hM
        · exact opNorm_inr_le_one E
    _ = M := by simp

private lemma norm_iteratedFDeriv_two_diag_slice_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V) {K : E × E → ℝ}
    (hK : ContDiffOn ℝ 2 K (V ×ˢ V)) {w : E} (hw : w ∈ V)
    {M : ℝ} (hM : ‖iteratedFDeriv ℝ 2 K (w, w)‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 (fun z : E ↦ K (z, z)) w‖ ≤ M := by
  let L₂ : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  have hpre_open : IsOpen (L₂ ⁻¹' (V ×ˢ V)) := (hV.prod hV).preimage L₂.continuous
  have hw_pre : w ∈ L₂ ⁻¹' (V ×ˢ V) := ⟨hw, hw⟩
  have hL₂w : L₂ w ∈ V ×ˢ V := hw_pre
  have hfun : (fun z : E ↦ K (z, z)) = K ∘ L₂ := rfl
  have heq : iteratedFDeriv ℝ 2 (K ∘ L₂) w =
      (iteratedFDeriv ℝ 2 K (L₂ w)).compContinuousLinearMap fun _ ↦ L₂ := by
    rw [← iteratedFDerivWithin_of_isOpen 2 hpre_open hw_pre,
      L₂.iteratedFDerivWithin_comp_right hK (hV.prod hV).uniqueDiffOn hpre_open.uniqueDiffOn
        hL₂w le_rfl,
      iteratedFDerivWithin_of_isOpen 2 (hV.prod hV) hL₂w]
  rw [hfun, heq]
  calc
    ‖(iteratedFDeriv ℝ 2 K (L₂ w)).compContinuousLinearMap fun _ ↦ L₂‖
      ≤ ‖iteratedFDeriv ℝ 2 K (w, w)‖ * ∏ _i : Fin 2, ‖L₂‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ M * ∏ _i : Fin 2, (1 : ℝ) := by
        gcongr
        · exact (norm_nonneg _).trans hM
        · exact opNorm_diagCLM_le_one E
    _ = M := by simp

/-- Local Lipschitz continuity of the feature map $x \mapsto k_x$ on a compact subset $S$ of an
open set $V$ on which the scalar kernel $k$ is $C^2$. -/
theorem exists_norm_kerFun_sub_le_of_isCompact {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H E ℝ] {S V : Set E} (hS : IsCompact S) (hV : IsOpen V)
    (hSV : S ⊆ V) {k : E → E → ℝ} (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (V ×ˢ V))
    (hk : ∀ x y : E, RKHS.kernel H x y 1 = k x y) :
    ∃ Lφ : ℝ, 0 ≤ Lφ ∧ ∀ x ∈ S, ∀ y ∈ S,
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤ Lφ * ‖x - y‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_norm_kerFun_le_of_isCompact hS
    (hk_c2.continuousOn.mono (Set.prod_mono hSV hSV)) hk
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hS.exists_thickening_subset_open hV hSV
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
  let Kδ : Set E := Metric.cthickening δ S
  have hKδ_compact : IsCompact Kδ := hS.cthickening
  have hKδ_sub : Kδ ⊆ V :=
    (Metric.cthickening_subset_thickening' hδ₀_pos hδ_lt S).trans hthick
  have hKδ_prod_compact : IsCompact (Kδ ×ˢ Kδ) := hKδ_compact.prod hKδ_compact
  have hKδ_prod_ne : (Kδ ×ˢ Kδ).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have hx₀_Kδ : x₀ ∈ Kδ := Metric.self_subset_cthickening S hx₀
    exact ⟨(x₀, x₀), hx₀_Kδ, hx₀_Kδ⟩
  have hD2_cont : ContinuousOn
      (fun p : E × E ↦ ‖iteratedFDeriv ℝ 2 (Function.uncurry k) p‖) (Kδ ×ˢ Kδ) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hk_c2 (hV.prod hV) le_rfl).norm.mono
      (Set.prod_mono hKδ_sub hKδ_sub)
  obtain ⟨p₀, _, hp₀⟩ := hKδ_prod_compact.exists_isMaxOn hKδ_prod_ne hD2_cont
  let M : ℝ := ‖iteratedFDeriv ℝ 2 (Function.uncurry k) p₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_bound : ∀ p ∈ Kδ ×ˢ Kδ, ‖iteratedFDeriv ℝ 2 (Function.uncurry k) p‖ ≤ M := fun p hp ↦
    hp₀ hp
  let Lφ : ℝ := max (2 * C₀ / δ) (Real.sqrt (3 * M / 2))
  refine ⟨Lφ, le_max_of_le_right (Real.sqrt_nonneg _), fun x hx y hy ↦ ?_⟩
  by_cases hfar : δ < ‖x - y‖
  · calc
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖
        ≤ ‖RKHS.kerFun H x 1‖ + ‖RKHS.kerFun H y 1‖ := norm_sub_le _ _
      _ ≤ C₀ + C₀ := add_le_add (hC₀ x hx) (hC₀ y hy)
      _ = (2 * C₀ / δ) * δ := by
          field_simp [hδ_pos.ne']
          ring
      _ ≤ (2 * C₀ / δ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hfar.le (by positivity)
      _ ≤ Lφ * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · push Not at hfar
    let g : E → ℝ := fun z ↦ k x x - 2 * k x z + k z z
    have hg_sq : ∀ z : E, ‖RKHS.kerFun H x 1 - RKHS.kerFun H z 1‖ ^ 2 = g z := fun z ↦ by
      rw [norm_kerFun_one_sub_sq, hk, hk, hk]
    have hg_nonneg : ∀ z : E, 0 ≤ g z := fun z ↦ by
      rw [← hg_sq z]
      exact sq_nonneg _
    have hgx : g x = 0 := by
      rw [← hg_sq x, sub_self, norm_zero, sq, mul_zero]
    have hg_min : IsLocalMin g x := Filter.Eventually.of_forall fun z ↦ hgx ▸ hg_nonneg z
    have hdg_zero : fderiv ℝ g x = 0 := hg_min.fderiv_eq_zero
    have hball_V : Metric.ball x δ₀ ⊆ V := (Metric.ball_subset_thickening hx δ₀).trans hthick
    have hcball_ball : Metric.closedBall x δ ⊆ Metric.ball x δ₀ :=
      Metric.closedBall_subset_ball hδ_lt
    have hcball_Kδ : Metric.closedBall x δ ⊆ Kδ := Metric.closedBall_subset_cthickening hx δ
    have hg1_c2 : ContDiffOn ℝ 2 (fun z : E ↦ k x z) (Metric.ball x δ₀) :=
      hk_c2.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦
        ⟨hSV hx, hball_V hz⟩
    have hg2_c2 : ContDiffOn ℝ 2 (fun z : E ↦ k z z) (Metric.ball x δ₀) :=
      hk_c2.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun z hz ↦
        ⟨hball_V hz, hball_V hz⟩
    have hg_c2 : ContDiffOn ℝ 2 g (Metric.ball x δ₀) :=
      (contDiffOn_const.sub (hg1_c2.const_smul (2 : ℝ))).add hg2_c2
    have hg_d2 : ∀ w ∈ Metric.closedBall x δ, ‖iteratedFDeriv ℝ 2 g w‖ ≤ 3 * M := fun w hw ↦ by
      have hw_ball : w ∈ Metric.ball x δ₀ := hcball_ball hw
      have hw_V : w ∈ V := hball_V hw_ball
      have hx_Kδ : x ∈ Kδ := Metric.self_subset_cthickening S hx
      have hw_Kδ : w ∈ Kδ := hcball_Kδ hw
      have hf1_at : ContDiffAt ℝ 2 (fun z : E ↦ k x z) w :=
        hg1_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)
      have hf2_at : ContDiffAt ℝ 2 (fun z : E ↦ k z z) w :=
        hg2_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)
      have hc_at : ContDiffAt ℝ 2 (fun _ : E ↦ k x x) w := contDiffAt_const
      have hdiff_at : ContDiffAt ℝ 2 (fun z : E ↦ k x x - 2 * k x z) w :=
        hc_at.sub (hf1_at.const_smul (2 : ℝ))
      have hsub_eq : iteratedFDeriv ℝ 2 (fun z : E ↦ k x x - 2 * k x z) w =
          -(2 : ℝ) • iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w := by
        rw [show (fun z : E ↦ k x x - 2 * k x z) =
              ((fun _ : E ↦ k x x) - fun z : E ↦ (2 : ℝ) • k x z) from rfl,
          iteratedFDeriv_sub_apply hc_at (hf1_at.const_smul (2 : ℝ)),
          iteratedFDeriv_const_of_ne (by decide), iteratedFDeriv_const_smul_apply' hf1_at,
          Pi.zero_apply, zero_sub, neg_smul]
      have hg_eq : iteratedFDeriv ℝ 2 g w =
          -(2 : ℝ) • iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w +
            iteratedFDeriv ℝ 2 (fun z : E ↦ k z z) w := by
        change iteratedFDeriv ℝ 2 ((fun z : E ↦ k x x - 2 * k x z) + fun z : E ↦ k z z) w = _
        rw [iteratedFDeriv_add_apply hdiff_at hf2_at, hsub_eq]
      have hf1_bound : ‖iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w‖ ≤ M :=
        norm_iteratedFDeriv_two_left_slice_le hV hk_c2 (hSV hx) hw_V
          (hM_bound (x, w) ⟨hx_Kδ, hw_Kδ⟩)
      have hf2_bound : ‖iteratedFDeriv ℝ 2 (fun z : E ↦ k z z) w‖ ≤ M :=
        norm_iteratedFDeriv_two_diag_slice_le hV hk_c2 hw_V
          (hM_bound (w, w) ⟨hw_Kδ, hw_Kδ⟩)
      rw [hg_eq]
      calc
        ‖-(2 : ℝ) • iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w +
            iteratedFDeriv ℝ 2 (fun z : E ↦ k z z) w‖
          ≤ ‖-(2 : ℝ) • iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w‖ +
              ‖iteratedFDeriv ℝ 2 (fun z : E ↦ k z z) w‖ := norm_add_le _ _
        _ = 2 * ‖iteratedFDeriv ℝ 2 (fun z : E ↦ k x z) w‖ +
              ‖iteratedFDeriv ℝ 2 (fun z : E ↦ k z z) w‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
        _ ≤ 2 * M + M := add_le_add (mul_le_mul_of_nonneg_left hf1_bound two_pos.le) hf2_bound
        _ = 3 * M := by ring
    have htaylor := ContDiffOn.norm_taylorRemainder_two_le_of_convex
      (convex_closedBall x δ) Metric.isOpen_ball hcball_ball hg_c2 hg_d2
      (Metric.mem_closedBall_self hδ_pos.le)
      (Metric.mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact hfar))
    rw [hgx, hdg_zero, zero_apply, sub_zero, sub_zero,
      Real.norm_of_nonneg (hg_nonneg y), norm_sub_rev] at htaylor
    have hsq_le : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 ≤
        (Real.sqrt (3 * M / 2) * ‖x - y‖) ^ 2 := by
      rw [hg_sq y, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hnorm_le : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤ Real.sqrt (3 * M / 2) * ‖x - y‖ :=
      le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Local Lipschitz continuity of the kernel sections $y \mapsto k(x, y)$ uniformly in $x \in S$ on
a compact subset $S$ of an open set $V$ on which $k$ is $C^2$. -/
theorem exists_lipschitzOn_kernel_of_isCompact {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H E ℝ] {S V : Set E} (hS : IsCompact S) (hV : IsOpen V)
    (hSV : S ⊆ V) {k : E → E → ℝ} (hk_c2 : ContDiffOn ℝ 2 (Function.uncurry k) (V ×ˢ V))
    (hk : ∀ x y : E, RKHS.kernel H x y 1 = k x y) :
    ∃ L_k : ℝ, 0 ≤ L_k ∧ ∀ x ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      |k x y₁ - k x y₂| ≤ L_k * ‖y₁ - y₂‖ := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_norm_kerFun_le_of_isCompact hS
    (hk_c2.continuousOn.mono (Set.prod_mono hSV hSV)) hk
  obtain ⟨Lφ, hLφ_nn, hLφ⟩ := exists_norm_kerFun_sub_le_of_isCompact hS hV hSV hk_c2 hk
  refine ⟨C₀ * Lφ, mul_nonneg hC₀_nn hLφ_nn, fun x hx y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have heq : k x y₁ - k x y₂ =
      ⟪RKHS.kerFun H x 1, RKHS.kerFun H y₁ 1 - RKHS.kerFun H y₂ 1⟫_ℝ := by
    rw [inner_sub_right, inner_kerFun_one_eq_eval, inner_kerFun_one_eq_eval,
      kerFun_apply H, kerFun_apply H, hk, hk]
  rw [heq]
  calc
    |⟪RKHS.kerFun H x 1, RKHS.kerFun H y₁ 1 - RKHS.kerFun H y₂ 1⟫_ℝ|
      ≤ ‖RKHS.kerFun H x 1‖ * ‖RKHS.kerFun H y₁ 1 - RKHS.kerFun H y₂ 1‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ C₀ * (Lφ * ‖y₁ - y₂‖) :=
        mul_le_mul (hC₀ x hx) (hLφ y₁ hy₁ y₂ hy₂) (norm_nonneg _) hC₀_nn
    _ = (C₀ * Lφ) * ‖y₁ - y₂‖ := by ring

end RKHS

/-! ### 3. Closed-Form Global Matérn-$C^2$ Feature and Kernel Lipschitz Bounds -/

namespace RadialBasis

private lemma hasDerivAt_maternC2Profile (c r : ℝ) :
    HasDerivAt (maternC2Profile c) (-c ^ 2 * r * Real.exp (-(c * r))) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + c * t) c r := by
    simpa using ((hasDerivAt_id r).const_mul c).const_add 1
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t))) (-c * Real.exp (-(c * r))) r := by
    have harg : HasDerivAt (fun t : ℝ ↦ -(c * t)) (-c) r := by
      simpa using ((hasDerivAt_id r).const_mul c).fun_neg
    simpa [mul_comm] using harg.exp
  have hfun : (fun t : ℝ ↦ (1 + c * t) * Real.exp (-(c * t))) = maternC2Profile c := by
    ext t
    rw [maternC2Profile_def]
  rw [← hfun]
  exact (hlin.mul hexp).congr_deriv (by ring)

/-- Global quadratic diagonal expansion bound for the Matérn-$C^2$ radial profile:
$1 - \phi_{C^2, c}(r) \le \frac{c^2}{2} r^2$ for all $c, r \ge 0$. -/
theorem one_sub_maternC2Profile_le {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    1 - maternC2Profile c r ≤ (c ^ 2 / 2) * r ^ 2 := by
  let φ : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - 1 + (1 + u) * Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt φ (u * (1 - Real.exp (-u))) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 1) u u := by
      convert (((hasDerivAt_id' u).pow 2).div_const 2).sub_const 1 using 1
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (-u * Real.exp (-u)) u := by
      rw [show (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) = maternC2Profile 1 by
        ext t; simp [maternC2Profile_def]]
      simpa using hasDerivAt_maternC2Profile 1 u
    exact (h1.add h2).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u).deriv]
    have hu0 : 0 ≤ u := (interior_Ici (a := (0 : ℝ)) ▸ hu).le
    exact mul_nonneg hu0 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_le : 0 ≤ φ (c * r) :=
    hφ0 ▸ hmono (mem_Ici.mpr le_rfl) (mul_nonneg hc hr) (mul_nonneg hc hr)
  dsimp [φ] at hφ_le
  rw [maternC2Profile_def]
  linarith [show (c * r) ^ 2 / 2 = (c ^ 2 / 2) * r ^ 2 by ring]

/-- Global quadratic diagonal expansion bound for the Matérn-$C^2$ kernel on any real seminormed
additive group: $1 - K_{C^2, c}(x, y) \le \frac{c^2}{2} \|x - y\|^2$ for $c \ge 0$. -/
theorem one_sub_maternC2Kernel_le {E : Type*} [SeminormedAddCommGroup E] {c : ℝ}
    (hc : 0 ≤ c) (x y : E) :
    1 - maternC2Kernel c x y ≤ (c ^ 2 / 2) * ‖x - y‖ ^ 2 := by
  rw [maternC2Kernel_def]
  exact one_sub_maternC2Profile_le hc (norm_nonneg _)

/-- Every Matérn-$C^2$ reproducing kernel feature vector $k_x$ has unit norm
$\|k_x\|_{\mathcal{H}} = 1$. -/
theorem norm_kerFun_maternC2Kernel {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {c : ℝ} (hk : ∀ x y : E, RKHS.kernel H x y 1 = maternC2Kernel c x y) (x : E) :
    ‖RKHS.kerFun H x 1‖ = 1 := by
  have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = 1 ^ 2 := by
    rw [RKHS.norm_kerFun_one_sq, hk, maternC2Kernel_self, one_pow]
  exact sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp hsq

/-- Global $c$-Lipschitz continuity of the Matérn-$C^2$ feature map $x \mapsto k_x$ on any real
seminormed additive group for $c \ge 0$. -/
theorem norm_kerFun_sub_maternC2Kernel_le {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {c : ℝ} (hc : 0 ≤ c) (hk : ∀ x y : E, RKHS.kernel H x y 1 = maternC2Kernel c x y)
    (x y : E) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤ c * ‖x - y‖ := by
  have hsq : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 ≤ (c * ‖x - y‖) ^ 2 := by
    calc
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2
        = RKHS.kernel H x x 1 - 2 * RKHS.kernel H x y 1 + RKHS.kernel H y y 1 :=
          RKHS.norm_kerFun_one_sub_sq x y
      _ = 2 * (1 - maternC2Kernel c x y) := by
          rw [hk, hk, hk, maternC2Kernel_self, maternC2Kernel_self]
          ring
      _ ≤ 2 * ((c ^ 2 / 2) * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (one_sub_maternC2Kernel_le hc x y) two_pos.le
      _ = (c * ‖x - y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg _))

/-- Global $c$-Lipschitz continuity of the Matérn-$C^2$ kernel sections
$y \mapsto K_{C^2, c}(x, y)$ on any real seminormed additive group for $c \ge 0$. -/
theorem abs_maternC2Kernel_sub_le {E : Type*} [SeminormedAddCommGroup E] {c : ℝ}
    (hc : 0 ≤ c) (x y₁ y₂ : E) :
    |maternC2Kernel c x y₁ - maternC2Kernel c x y₂| ≤ c * ‖y₁ - y₂‖ := by
  have hbound : ∀ r ∈ Set.Ici (0 : ℝ), ‖-c ^ 2 * r * Real.exp (-(c * r))‖ ≤ c := fun r hr ↦ by
    have hr0 : 0 ≤ r := hr
    have hu : c * r * Real.exp (-(c * r)) ≤ 1 := by
      calc c * r * Real.exp (-(c * r))
          ≤ Real.exp (c * r) * Real.exp (-(c * r)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c * r)])
              (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_sq,
      abs_of_nonneg hr0, abs_of_pos (Real.exp_pos _)]
    calc c ^ 2 * r * Real.exp (-(c * r))
        = c * (c * r * Real.exp (-(c * r))) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hu hc
      _ = c := mul_one c
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hasDerivAt_maternC2Profile c r).hasDerivWithinAt) hbound
    (norm_nonneg (x - y₂)) (norm_nonneg (x - y₁))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rw [maternC2Kernel_def, maternC2Kernel_def]
  calc
    |maternC2Profile c ‖x - y₁‖ - maternC2Profile c ‖x - y₂‖|
      ≤ c * |‖x - y₁‖ - ‖x - y₂‖| := hmvt
    _ ≤ c * ‖(x - y₁) - (x - y₂)‖ :=
        mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (x - y₁) (x - y₂)) hc
    _ = c * ‖y₁ - y₂‖ := by
        rw [show (x - y₁) - (x - y₂) = -(y₁ - y₂) by abel, norm_neg]

/-- Global quantitative Lipschitz bound for functions in a Matérn-$C^2$ reproducing kernel Hilbert
space: $|f(x) - f(y)| \le c \|f\|_{\mathcal{H}} \|x - y\|$ for $c \ge 0$. -/
theorem abs_sub_le_maternC2Kernel {E H : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    {c : ℝ} (hc : 0 ≤ c) (hk : ∀ x y : E, RKHS.kernel H x y 1 = maternC2Kernel c x y)
    (f : H) (x y : E) :
    |f x - f y| ≤ c * ‖f‖ * ‖x - y‖ := by
  calc
    |f x - f y| ≤ ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ * ‖f‖ :=
        RKHS.abs_sub_le_norm_kerFun_sub_mul_norm f x y
    _ ≤ (c * ‖x - y‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (norm_kerFun_sub_maternC2Kernel_le hc hk x y) (norm_nonneg _)
    _ = c * ‖f‖ * ‖x - y‖ := by ring

end RadialBasis

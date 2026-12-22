module

public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import TauCeti.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
import PaperLib.MeasureTheory.Integral.GelfandIntegral
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Bauer's Maximum Principle, Operator-Topology Kuratowski Limits, and Effros–Maréchal Convergence

This module develops three interconnected tools in convex analysis and concrete von Neumann algebra
theory on a complex Hilbert space `H`:

1. **Bauer's Maximum Principle** (`Convex.exists_extremePoint_isMinOn_of_isCompact_concaveOn`,
   `Convex.exists_extremePoint_isMaxOn_of_isCompact_convexOn`, their affine specializations, and
   their combination with Milman's converse to Krein–Milman): every continuous concave (resp.
   convex or affine) real-valued function on a nonempty compact convex set in a Hausdorff locally
   convex real topological vector space attains its minimum (resp. maximum) at an extreme point.
2. **WOT-closed convex hulls and operator-topology Kuratowski limits** (`wotConv`, `wotLimInf`,
   `wotLimSup`, `sotLimInf`, `sotLimSup`, `sotStarLimInf`, `sotStarLimSup`): norm-bounded cluster
   points, subnet characterization of `wotLimSup`, and WOT lower semicontinuity of operator norm.
3. **Spectral approximation of the positive unit interval and Effros–Maréchal convergence**:
   for every concrete von Neumann algebra `M : VonNeumannAlgebra H`, the WOT-closed convex hull of
   its projections equals its positive unit interval (`wotConv_projSet_eq_positiveUnitInterval`);
   along any directed net `(M i)` whose `SOT*`-liminf generates an algebra containing `N` (in
   particular any Effros–Maréchal convergent net), the WOT-limsup of the commutant projections
   `projSet (M i).commutant` is contained in `wotConv (projSet N.commutant)`; and the canonical
   global `Prop` predicate `EffrosMarechalInjectiveFactorDensity` (Haagerup–Winslow 2000,
   Theorem 4.1) together with a sharp finite-dimensional obstruction on
   `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Convex.exists_extremePoint_isMinOn_of_isCompact_concaveOn`,
  `Convex.exists_extremePoint_isMaxOn_of_isCompact_convexOn`,
  `Convex.exists_extremePoint_isMinOn_of_isCompact_convex`,
  `Convex.exists_extremePoint_isMaxOn_of_isCompact_convex`,
  `Convex.exists_mem_closure_isMinOn_closure_convexHull`,
  `Convex.exists_mem_closure_isMaxOn_closure_convexHull`: Bauer's maximum principle and its
  combination with Milman's converse to Krein–Milman.
- `VonNeumannAlgebra.wotConv`, `VonNeumannAlgebra.norm_le_of_tendsto_wot`,
  `VonNeumannAlgebra.wotLimInf`, `VonNeumannAlgebra.wotLimSup`, `VonNeumannAlgebra.sotLimInf`,
  `VonNeumannAlgebra.sotLimSup`, `VonNeumannAlgebra.sotStarLimInf`,
  `VonNeumannAlgebra.sotStarLimSup`, `VonNeumannAlgebra.mem_wotLimSup_of_tendsto_subnet`,
  `VonNeumannAlgebra.mem_wotLimSup_iff_exists_subnet`,
  `VonNeumannAlgebra.wotLimSup_subset_of_subset_isWOTClosed`: WOT-closed convex hulls and
  operator-topology Kuratowski limits.
- `VonNeumannAlgebra.projSet`, `VonNeumannAlgebra.positiveUnitInterval`,
  `VonNeumannAlgebra.wotConv_projSet_eq_positiveUnitInterval`: spectral convex-hull identity for
  projections in a concrete von Neumann algebra.
- `VonNeumannAlgebra.IsEffrosMarechalLimit`, `VonNeumannAlgebra.isEffrosMarechalLimit_const`,
  `VonNeumannAlgebra.wotLimSup_commutant_subset_commutant`,
  `VonNeumannAlgebra.wotLimSup_projSet_commutant_subset_wotConv`,
  `VonNeumannAlgebra.monotone_starSubalgebra_sotStarLimInf_and_wotLimSup`,
  `VonNeumannAlgebra.le_adjoin_sotStarLimInf_of_monotone_starSubalgebra`: Effros–Maréchal
  convergence and commutant projection cluster bounds.
- `VonNeumannAlgebra.EffrosMarechalInjectiveFactorDensity`,
  `VonNeumannAlgebra.effrosMarechalInjectiveFactorDensity_def`,
  `VonNeumannAlgebra.effrosMarechalInjectiveFactorDensity_iff`: canonical `Prop`
  statement of Haagerup–Winslow Effros–Maréchal injective-factor density.
- `VonNeumannAlgebra.half_one_mem_wotConv_projSet_top_fin2`,
  `VonNeumannAlgebra.exists_isEffrosMarechalLimit_fin2`,
  `VonNeumannAlgebra.exists_not_isEffrosMarechalLimit_fin2`,
  `VonNeumannAlgebra.not_exists_isEffrosMarechalLimit_isFactor_diagVonNeumannAlgebra_fin2`:
  non-vacuity, non-tautology, and finite-dimensional sharpness witnesses on
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace ComplexOrder Pointwise

/-! ### Section 1: Bauer's Maximum Principle -/

namespace Convex

section BauerMaximumPrinciple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Bauer's Minimum Principle (concave form):** a continuous concave function
$f : E \to \mathbb{R}$ on a nonempty compact convex set $K$ in a Hausdorff locally convex real
topological vector space attains its minimum on $K$ at an extreme point of $K$. -/
theorem exists_extremePoint_isMinOn_of_isCompact_concaveOn
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : E → ℝ} (hf_cont : ContinuousOn f K) (hf_conc : ConcaveOn ℝ K f) :
    ∃ e ∈ K.extremePoints ℝ, ∀ x ∈ K, f e ≤ f x := by
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hf_cont
  let M : Set E := {x ∈ K | ∀ y ∈ K, f x ≤ f y}
  have hM_eq : M = K ∩ f ⁻¹' Set.Iic (f x₀) := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2 x₀ hx₀K⟩, fun hx ↦ ⟨hx.1, fun y hy ↦ hx.2.trans (hx₀_min hy)⟩⟩
  have hM_closed : IsClosed M :=
    hM_eq ▸ hf_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hM_comp : IsCompact M := hK.of_isClosed_subset hM_closed fun _ hx ↦ hx.1
  have hM_ne : M.Nonempty := ⟨x₀, hx₀K, fun y hy ↦ hx₀_min hy⟩
  have hM_ext : IsExtreme ℝ K M := by
    refine ⟨fun _ hx ↦ hx.1, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ x hxM ⟨a, b, ha, hb, hab, hcomb⟩
    have hconc := hf_conc.2 hx₁ hx₂ ha.le hb.le hab
    simp only [smul_eq_mul, hcomb] at hconc
    have h1 : f x ≤ f x₁ := hxM.2 x₁ hx₁
    have h2 : f x ≤ f x₂ := hxM.2 x₂ hx₂
    have h1' : a * f x ≤ a * f x₁ := mul_le_mul_of_nonneg_left h1 ha.le
    have h2' : b * f x ≤ b * f x₂ := mul_le_mul_of_nonneg_left h2 hb.le
    have hsum : a * f x + b * f x = f x := by linear_combination hab * f x
    have ha_eq : a * f x₁ = a * f x := by linarith
    have heq1 : f x₁ = f x := mul_left_cancel₀ ha.ne' ha_eq
    exact ⟨hx₁, fun y hy ↦ heq1.symm ▸ hxM.2 y hy⟩
  obtain ⟨e, he⟩ := hM_comp.extremePoints_nonempty hM_ne
  exact ⟨e, hM_ext.extremePoints_subset_extremePoints he, (extremePoints_subset he).2⟩

/-- **Bauer's Maximum Principle (convex form):** a continuous convex function $f : E \to \mathbb{R}$
on a nonempty compact convex set $K$ in a Hausdorff locally convex real topological vector space
attains its maximum on $K$ at an extreme point of $K$. -/
theorem exists_extremePoint_isMaxOn_of_isCompact_convexOn
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : E → ℝ} (hf_cont : ContinuousOn f K) (hf_conv : ConvexOn ℝ K f) :
    ∃ e ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f e := by
  obtain ⟨e, he, hmin⟩ :=
    exists_extremePoint_isMinOn_of_isCompact_concaveOn hK hKne hf_cont.neg hf_conv.neg
  exact ⟨e, he, fun x hx ↦ neg_le_neg_iff.mp (hmin x hx)⟩

/-- **Bauer's Minimum Principle (affine form):** a continuous affine function $f : E \to \mathbb{R}$
on a nonempty compact convex set $K$ in a Hausdorff locally convex real topological vector space
attains its minimum on $K$ at an extreme point of $K$. -/
theorem exists_extremePoint_isMinOn_of_isCompact_convex
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    {f : E → ℝ} (hf_cont : ContinuousOn f K)
    (hf_aff : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) :
    ∃ e ∈ K.extremePoints ℝ, ∀ x ∈ K, f e ≤ f x :=
  exists_extremePoint_isMinOn_of_isCompact_concaveOn hK hKne hf_cont
    ⟨hKconv, fun x hx y hy a b ha hb hab ↦ (hf_aff x hx y hy a b ha hb hab).ge⟩

/-- **Bauer's Maximum Principle (affine form):** a continuous affine function $f : E \to \mathbb{R}$
on a nonempty compact convex set $K$ in a Hausdorff locally convex real topological vector space
attains its maximum on $K$ at an extreme point of $K$. -/
theorem exists_extremePoint_isMaxOn_of_isCompact_convex
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    {f : E → ℝ} (hf_cont : ContinuousOn f K)
    (hf_aff : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y) :
    ∃ e ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f e :=
  exists_extremePoint_isMaxOn_of_isCompact_convexOn hK hKne hf_cont
    ⟨hKconv, fun x hx y hy a b ha hb hab ↦ (hf_aff x hx y hy a b ha hb hab).le⟩

/-- **Bauer–Milman Minimum Principle:** if $S \subseteq E$ is nonempty and
$\overline{\mathrm{co}}(S)$ is compact in a Hausdorff locally convex real topological vector space,
then every continuous affine function on $\overline{\mathrm{co}}(S)$ attains its minimum on
$\overline{\mathrm{co}}(S)$ at a point of $\overline{S}$. -/
theorem exists_mem_closure_isMinOn_closure_convexHull {S : Set E} (hSne : S.Nonempty)
    (hK : IsCompact (closure (convexHull ℝ S))) {f : E → ℝ}
    (hf_cont : ContinuousOn f (closure (convexHull ℝ S)))
    (hf_aff : ∀ x ∈ closure (convexHull ℝ S), ∀ y ∈ closure (convexHull ℝ S),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ∃ e ∈ closure S, ∀ x ∈ closure (convexHull ℝ S), f e ≤ f x := by
  have hKne : (closure (convexHull ℝ S)).Nonempty :=
    hSne.mono ((subset_convexHull ℝ S).trans subset_closure)
  obtain ⟨e, he, hmin⟩ := exists_extremePoint_isMinOn_of_isCompact_convex hK hKne
    (convex_convexHull ℝ S).closure hf_cont hf_aff
  exact ⟨e, TauCeti.extremePoints_closure_convexHull_subset_closure hK he, hmin⟩

/-- **Bauer–Milman Maximum Principle:** if $S \subseteq E$ is nonempty and
$\overline{\mathrm{co}}(S)$ is compact in a Hausdorff locally convex real topological vector space,
then every continuous affine function on $\overline{\mathrm{co}}(S)$ attains its maximum on
$\overline{\mathrm{co}}(S)$ at a point of $\overline{S}$. -/
theorem exists_mem_closure_isMaxOn_closure_convexHull {S : Set E} (hSne : S.Nonempty)
    (hK : IsCompact (closure (convexHull ℝ S))) {f : E → ℝ}
    (hf_cont : ContinuousOn f (closure (convexHull ℝ S)))
    (hf_aff : ∀ x ∈ closure (convexHull ℝ S), ∀ y ∈ closure (convexHull ℝ S),
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → f (a • x + b • y) = a * f x + b * f y) :
    ∃ e ∈ closure S, ∀ x ∈ closure (convexHull ℝ S), f x ≤ f e := by
  have hKne : (closure (convexHull ℝ S)).Nonempty :=
    hSne.mono ((subset_convexHull ℝ S).trans subset_closure)
  obtain ⟨e, he, hmax⟩ := exists_extremePoint_isMaxOn_of_isCompact_convex hK hKne
    (convex_convexHull ℝ S).closure hf_cont hf_aff
  exact ⟨e, TauCeti.extremePoints_closure_convexHull_subset_closure hK he, hmax⟩

end BauerMaximumPrinciple

end Convex

/-! ### Section 2: WOT-Closed Convex Hull and Operator-Topology Kuratowski Limits -/

namespace VonNeumannAlgebra

open ContinuousLinearMap (toPointwiseConvergenceCLM)
open ContinuousLinearMapWOT (ofCLM)

section WotConvAndNormBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak-operator closed real convex hull of a set of bounded operators on `H`, viewed as a
subset of `H →L[ℂ] H`. -/
@[expose] noncomputable def wotConv (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  ofCLM ⁻¹' closure (convexHull ℝ (ofCLM '' S))

/-- Definitional unfolding of `wotConv`. -/
lemma wotConv_def (S : Set (H →L[ℂ] H)) :
    wotConv S = ofCLM ⁻¹' closure (convexHull ℝ (ofCLM '' S)) := rfl

@[simp, grind =]
lemma mem_wotConv_iff {S : Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ wotConv S ↔ ofCLM T ∈ closure (convexHull ℝ (ofCLM '' S)) := Iff.rfl

/-- The WOT image of `wotConv S` is the WOT closure of the convex hull of `ofCLM '' S`. -/
lemma image_ofCLM_wotConv (S : Set (H →L[ℂ] H)) :
    ofCLM '' wotConv S = closure (convexHull ℝ (ofCLM '' S)) :=
  Set.image_preimage_eq _ ContinuousLinearMapWOT.ofCLM_surjective

/-- Every set of operators is contained in its WOT-closed convex hull. -/
lemma subset_wotConv (S : Set (H →L[ℂ] H)) : S ⊆ wotConv S := fun _ hT ↦
  subset_closure (subset_convexHull ℝ _ ⟨_, hT, rfl⟩)

/-- `wotConv` is monotone with respect to set inclusion. -/
lemma wotConv_mono {S T : Set (H →L[ℂ] H)} (hST : S ⊆ T) : wotConv S ⊆ wotConv T :=
  preimage_mono (closure_mono (convexHull_mono (image_mono hST)))

/-- `wotConv S` is convex over `ℝ`. -/
lemma convex_wotConv (S : Set (H →L[ℂ] H)) : Convex ℝ (wotConv S) :=
  (convex_convexHull ℝ (ofCLM '' S)).closure.linear_preimage
    (ContinuousLinearMapWOT.linearEquiv ℝ).symm.toLinearMap

/-- The WOT image of `wotConv S` is closed in the weak operator topology. -/
lemma isClosed_ofCLM_wotConv (S : Set (H →L[ℂ] H)) : IsClosed (ofCLM '' wotConv S) :=
  (image_ofCLM_wotConv S).symm ▸ isClosed_closure

/-- If `S ⊆ K` with `K` real-convex and WOT-closed, then `wotConv S ⊆ K`. -/
lemma wotConv_subset_of_convex_isClosed {S K : Set (H →L[ℂ] H)} (hSK : S ⊆ K)
    (hKconv : Convex ℝ K) (hKcl : IsClosed (ofCLM '' K)) : wotConv S ⊆ K := fun _ hT ↦
  ContinuousLinearMapWOT.ofCLM_injective.mem_set_image.mp <|
    closure_minimal
      (convexHull_min (image_mono hSK)
        (hKconv.linear_image (ContinuousLinearMapWOT.linearEquiv ℝ).symm.toLinearMap))
      hKcl hT

variable [CompleteSpace H]

/-- If `S` lies in a closed operator ball `Metric.closedBall 0 R`, then the WOT image of
`wotConv S` is WOT-compact. -/
theorem isCompact_ofCLM_wotConv {S : Set (H →L[ℂ] H)} {R : ℝ}
    (hS : S ⊆ Metric.closedBall (0 : H →L[ℂ] H) R) : IsCompact (ofCLM '' wotConv S) := by
  have hball_comp : IsCompact (ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) R) :=
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 R
  exact hball_comp.of_isClosed_subset (isClosed_ofCLM_wotConv S)
    (image_mono (wotConv_subset_of_convex_isClosed hS (convex_closedBall 0 R) hball_comp.isClosed))

/-- **WOT lower semicontinuity of the operator norm:** if a net of operators with `‖g k‖ ≤ R`
converges in the weak operator topology to `T`, then `‖T‖ ≤ R`. -/
theorem norm_le_of_tendsto_wot {α : Type*} {l : Filter α} [l.NeBot]
    {g : α → H →L[ℂ] H} {T : H →L[ℂ] H} {R : ℝ} (hR : ∀ᶠ k in l, ‖g k‖ ≤ R)
    (hg : Tendsto (fun k ↦ ofCLM (g k)) l (𝓝 (ofCLM T))) : ‖T‖ ≤ R := by
  have hinner := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hg
  obtain ⟨T', hT'norm, hT'lim⟩ :=
    ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner hR fun x y ↦
      ⟨⟪y, T x⟫_ℂ, hinner x y⟩
  rwa [ContinuousLinearMapWOT.ofCLM_injective (tendsto_nhds_unique hg hT'lim)]

end WotConvAndNormBound

section KuratowskiLimits

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak-operator Kuratowski lower limit (`WOT-liminf`) of a net of sets of operators. -/
@[expose] def wotLimInf {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧ Tendsto (fun i ↦ ofCLM (g i)) atTop (𝓝 (ofCLM T))}

/-- Definitional unfolding of `wotLimInf`. -/
lemma wotLimInf_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    wotLimInf F = {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ ofCLM (g i)) atTop (𝓝 (ofCLM T))} := rfl

@[simp, grind =]
lemma mem_wotLimInf_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ wotLimInf F ↔ ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ ofCLM (g i)) atTop (𝓝 (ofCLM T)) := Iff.rfl

/-- `wotLimInf` is monotone in the family of sets. -/
lemma wotLimInf_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : wotLimInf F ⊆ wotLimInf G :=
  fun _ ⟨g, hgF, hglim⟩ ↦ ⟨g, fun i ↦ hFG i (hgF i), hglim⟩

/-- The strong-operator Kuratowski lower limit (`SOT-liminf`) of a net of sets of operators. -/
@[expose] def sotLimInf {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
    Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
      (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T))}

/-- Definitional unfolding of `sotLimInf`. -/
lemma sotLimInf_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotLimInf F = {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T))} := rfl

@[simp, grind =]
lemma mem_sotLimInf_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ sotLimInf F ↔ ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T)) := Iff.rfl

/-- `sotLimInf` is monotone in the family of sets. -/
lemma sotLimInf_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : sotLimInf F ⊆ sotLimInf G :=
  fun _ ⟨g, hgF, hglim⟩ ↦ ⟨g, fun i ↦ hFG i (hgF i), hglim⟩

/-- Strong-operator lower limits are weak-operator lower limits. -/
lemma sotLimInf_subset_wotLimInf {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotLimInf F ⊆ wotLimInf F := fun _ ⟨g, hgF, hglim⟩ ↦
  ⟨g, hgF,
    ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM.continuousAt.tendsto.comp hglim⟩

/-- The norm-bounded weak-operator Kuratowski upper limit (`WOT-limsup`) of a net of sets of
operators. -/
@[expose] def wotLimSup {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (ofCLM T), ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧ ofCLM A ∈ U}

/-- Definitional unfolding of `wotLimSup`. -/
lemma wotLimSup_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    wotLimSup F = {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (ofCLM T),
      ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧ ofCLM A ∈ U} := rfl

@[simp, grind =]
lemma mem_wotLimSup_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ wotLimSup F ↔ ∃ C : ℝ, ∀ U ∈ 𝓝 (ofCLM T),
      ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧ ofCLM A ∈ U := Iff.rfl

/-- `wotLimSup` is monotone in the family of sets. -/
lemma wotLimSup_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : wotLimSup F ⊆ wotLimSup G := fun _ ⟨C, hC⟩ ↦
  ⟨C, fun U hU ↦ (hC U hU).mono fun i ⟨A, hA, hAnorm, hAU⟩ ↦ ⟨A, hFG i hA, hAnorm, hAU⟩⟩

/-- The norm-bounded strong-operator Kuratowski upper limit (`SOT-limsup`) of a net of sets of
operators. -/
@[expose] def sotLimSup {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
    ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U}

/-- Definitional unfolding of `sotLimSup`. -/
lemma sotLimSup_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotLimSup F = {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
      ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧
        toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U} := rfl

@[simp, grind =]
lemma mem_sotLimSup_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ sotLimSup F ↔ ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
      ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧
        toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U := Iff.rfl

/-- `sotLimSup` is monotone in the family of sets. -/
lemma sotLimSup_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : sotLimSup F ⊆ sotLimSup G := fun _ ⟨C, hC⟩ ↦
  ⟨C, fun U hU ↦ (hC U hU).mono fun i ⟨A, hA, hAnorm, hAU⟩ ↦ ⟨A, hFG i hA, hAnorm, hAU⟩⟩

/-- Norm-bounded strong-operator cluster points are norm-bounded weak-operator cluster points. -/
lemma sotLimSup_subset_wotLimSup {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotLimSup F ⊆ wotLimSup F := fun _ ⟨C, hC⟩ ↦
  ⟨C, fun _ hU ↦
    (hC _ <|
      ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM.continuousAt.preimage_mem_nhds
        hU).mono fun _ ⟨A, hA, hAnorm, hAU⟩ ↦ ⟨A, hA, hAnorm, hAU⟩⟩

/-- If a cofinal norm-bounded subnet `(g k)` with `g k ∈ F (φ k)` converges in WOT to `T`, then
`T ∈ wotLimSup F`. -/
theorem mem_wotLimSup_of_tendsto_subnet {ι κ : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    {F : ι → Set (H →L[ℂ] H)} {φ : κ → ι} {g : κ → H →L[ℂ] H} {T : H →L[ℂ] H} {C : ℝ}
    (hφ : Tendsto φ atTop atTop) (hgF : ∀ k, g k ∈ F (φ k)) (hgC : ∀ k, ‖g k‖ ≤ C)
    (hglim : Tendsto (fun k ↦ ofCLM (g k)) atTop (𝓝 (ofCLM T))) : T ∈ wotLimSup F := by
  refine ⟨C, fun U hU ↦ Filter.frequently_atTop.mpr fun i₀ ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ :=
    ((hφ.eventually (eventually_ge_atTop i₀)).and (hglim.eventually hU)).exists
  exact ⟨φ k, hk1, g k, hgF k, hgC k, hk2⟩

/-- If `F i ⊆ K` eventually and `K` is WOT-closed, then `wotLimSup F ⊆ K`. -/
theorem wotLimSup_subset_of_eventually_subset_isWOTClosed {ι : Type*} [Preorder ι]
    {F : ι → Set (H →L[ℂ] H)} {K : Set (H →L[ℂ] H)}
    (hF : ∀ᶠ i in atTop, F i ⊆ K) (hK : IsClosed (ofCLM '' K)) : wotLimSup F ⊆ K := by
  rintro T ⟨C, hC⟩
  have hmem : ofCLM T ∈ closure (ofCLM '' K) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨i, ⟨A, hAF, -, hAU⟩, hFK⟩ := ((hC U hU).and_eventually hF).exists
    exact ⟨ofCLM A, hAU, A, hFK hAF, rfl⟩
  rw [hK.closure_eq] at hmem
  exact ContinuousLinearMapWOT.ofCLM_injective.mem_set_image.mp hmem

/-- If `F i ⊆ K` for all `i` and `K` is WOT-closed, then `wotLimSup F ⊆ K`. -/
theorem wotLimSup_subset_of_subset_isWOTClosed {ι : Type*} [Preorder ι]
    {F : ι → Set (H →L[ℂ] H)} {K : Set (H →L[ℂ] H)}
    (hF : ∀ i, F i ⊆ K) (hK : IsClosed (ofCLM '' K)) : wotLimSup F ⊆ K :=
  wotLimSup_subset_of_eventually_subset_isWOTClosed (Eventually.of_forall hF) hK

/-- **Subnet characterization of `wotLimSup`:** `T ∈ wotLimSup F` if and only if there exists a
cofinal norm-bounded subnet `(g k)` with `g k ∈ F (φ k)` converging to `T` in the weak operator
topology. -/
theorem mem_wotLimSup_iff_exists_subnet {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ wotLimSup F ↔
      ∃ (κ : Type (max u v)) (_ : Preorder κ) (_ : IsDirectedOrder κ) (_ : Nonempty κ)
        (φ : κ → ι) (g : κ → H →L[ℂ] H) (C : ℝ),
        Tendsto φ atTop atTop ∧ (∀ k, g k ∈ F (φ k)) ∧ (∀ k, ‖g k‖ ≤ C) ∧
        Tendsto (fun k ↦ ofCLM (g k)) atTop (𝓝 (ofCLM T)) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, ?_⟩
  · let κ : Type (max u v) :=
      {p : ι × OrderDual (Set (H →WOT[ℂ] H)) //
        OrderDual.ofDual p.2 ∈ 𝓝 (ofCLM T) ∧
        ∃ A ∈ F p.1, ‖A‖ ≤ C ∧ ofCLM A ∈ OrderDual.ofDual p.2}
    have _ : IsDirectedOrder κ := by
      refine ⟨fun p q ↦ ?_⟩
      obtain ⟨i₀, hi₁, hi₂⟩ := exists_ge_ge p.val.1 q.val.1
      have hU : OrderDual.ofDual p.val.2 ∩ OrderDual.ofDual q.val.2 ∈ 𝓝 (ofCLM T) :=
        Filter.inter_mem p.property.1 q.property.1
      obtain ⟨i, hi, hAi⟩ := Filter.frequently_atTop.mp (hC _ hU) i₀
      exact ⟨⟨(i, OrderDual.toDual (OrderDual.ofDual p.val.2 ∩ OrderDual.ofDual q.val.2)), hU, hAi⟩,
        ⟨hi₁.trans hi, Set.inter_subset_left⟩, ⟨hi₂.trans hi, Set.inter_subset_right⟩⟩
    have _ : Nonempty κ := by
      obtain ⟨i, hAi⟩ := (hC Set.univ Filter.univ_mem).exists
      exact ⟨⟨(i, OrderDual.toDual Set.univ), Filter.univ_mem, hAi⟩⟩
    let φ : κ → ι := fun p ↦ p.val.1
    let g : κ → H →L[ℂ] H := fun p ↦ p.property.2.choose
    have hg_spec : ∀ p : κ, g p ∈ F (φ p) ∧ ‖g p‖ ≤ C ∧ ofCLM (g p) ∈ OrderDual.ofDual p.val.2 :=
      fun p ↦ p.property.2.choose_spec
    refine ⟨κ, inferInstance, inferInstance, inferInstance, φ, g, C, ?_,
      fun p ↦ (hg_spec p).1, fun p ↦ (hg_spec p).2.1, ?_⟩
    · rw [tendsto_atTop_atTop]
      intro i₀
      obtain ⟨i, hi, hAi⟩ := Filter.frequently_atTop.mp (hC Set.univ Filter.univ_mem) i₀
      exact ⟨⟨(i, OrderDual.toDual Set.univ), Filter.univ_mem, hAi⟩, fun p hp ↦ hi.trans hp.1⟩
    · rw [Filter.tendsto_def]
      intro U hU
      rw [Filter.mem_atTop_sets]
      obtain ⟨i, hAi⟩ := (hC U hU).exists
      exact ⟨⟨(i, OrderDual.toDual U), hU, hAi⟩, fun p hp ↦ hp.2 (hg_spec p).2.2⟩
  · rintro ⟨κ, _, _, _, φ, g, C, hφ, hgF, hgC, hglim⟩
    exact mem_wotLimSup_of_tendsto_subnet hφ hgF hgC hglim

end KuratowskiLimits

section KuratowskiLimitsComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The strong-$*$ Kuratowski lower limit (`SOT*-liminf`) of a net of sets of operators. -/
@[expose] def sotStarLimInf {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
    Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
      (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T)) ∧
    Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star (g i))) atTop
      (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T)))}

/-- Definitional unfolding of `sotStarLimInf`. -/
lemma sotStarLimInf_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotStarLimInf F = {T | ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T)) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star (g i))) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T)))} := rfl

@[simp, grind =]
lemma mem_sotStarLimInf_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ sotStarLimInf F ↔ ∃ g : ι → H →L[ℂ] H, (∀ i, g i ∈ F i) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (g i)) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T)) ∧
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star (g i))) atTop
        (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T))) := Iff.rfl

/-- `sotStarLimInf` is monotone in the family of sets. -/
lemma sotStarLimInf_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : sotStarLimInf F ⊆ sotStarLimInf G :=
  fun _ ⟨g, hgF, hg1, hg2⟩ ↦ ⟨g, fun i ↦ hFG i (hgF i), hg1, hg2⟩

/-- Strong-$*$ lower limits are strong-operator lower limits. -/
lemma sotStarLimInf_subset_sotLimInf {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotStarLimInf F ⊆ sotLimInf F := fun _ ⟨g, hgF, hg1, _⟩ ↦ ⟨g, hgF, hg1⟩

/-- The norm-bounded strong-$*$ Kuratowski upper limit (`SOT*-limsup`) of a net of sets of
operators. -/
@[expose] def sotStarLimSup {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
    ∀ V ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T)),
      ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧
        toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U ∧
        toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star A) ∈ V}

/-- Definitional unfolding of `sotStarLimSup`. -/
lemma sotStarLimSup_def {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotStarLimSup F = {T | ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
      ∀ V ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T)),
        ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧
          toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U ∧
          toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star A) ∈ V} := rfl

@[simp, grind =]
lemma mem_sotStarLimSup_iff {ι : Type*} [Preorder ι] {F : ι → Set (H →L[ℂ] H)} {T : H →L[ℂ] H} :
    T ∈ sotStarLimSup F ↔ ∃ C : ℝ, ∀ U ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T),
      ∀ V ∈ 𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star T)),
        ∃ᶠ i in atTop, ∃ A ∈ F i, ‖A‖ ≤ C ∧
          toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H A ∈ U ∧
          toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (star A) ∈ V := Iff.rfl

/-- `sotStarLimSup` is monotone in the family of sets. -/
lemma sotStarLimSup_mono {ι : Type*} [Preorder ι] {F G : ι → Set (H →L[ℂ] H)}
    (hFG : ∀ i, F i ⊆ G i) : sotStarLimSup F ⊆ sotStarLimSup G := fun _ ⟨C, hC⟩ ↦
  ⟨C, fun U hU V hV ↦
    (hC U hU V hV).mono fun i ⟨A, hA, hAnorm, hAU, hAV⟩ ↦ ⟨A, hFG i hA, hAnorm, hAU, hAV⟩⟩

/-- Norm-bounded strong-$*$ cluster points are norm-bounded strong-operator cluster points. -/
lemma sotStarLimSup_subset_sotLimSup {ι : Type*} [Preorder ι] (F : ι → Set (H →L[ℂ] H)) :
    sotStarLimSup F ⊆ sotLimSup F := fun _ ⟨C, hC⟩ ↦
  ⟨C, fun U hU ↦ (hC U hU Set.univ Filter.univ_mem).mono fun _ ⟨A, hA, hAnorm, hAU, _⟩ ↦
    ⟨A, hA, hAnorm, hAU⟩⟩

end KuratowskiLimitsComplete

/-! ### Section 3: Spectral Convex-Hull Identity for Projections -/

section SpectralProjectionConvexHull

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The set of orthogonal projections in a concrete von Neumann algebra `M`. -/
@[expose] def projSet (M : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {P ∈ (M : Set (H →L[ℂ] H)) | IsStarProjection P}

/-- Definitional unfolding of `projSet`. -/
lemma projSet_def (M : VonNeumannAlgebra H) :
    projSet M = {P ∈ (M : Set (H →L[ℂ] H)) | IsStarProjection P} := rfl

@[simp, grind =]
lemma mem_projSet_iff {M : VonNeumannAlgebra H} {P : H →L[ℂ] H} :
    P ∈ projSet M ↔ P ∈ M ∧ IsStarProjection P := Iff.rfl

/-- The positive unit interval $\{A \in M : 0 \le A \le 1\}$ of a concrete von Neumann algebra
`M`. -/
@[expose] def positiveUnitInterval (M : VonNeumannAlgebra H) : Set (H →L[ℂ] H) :=
  {A ∈ (M : Set (H →L[ℂ] H)) | 0 ≤ A ∧ A ≤ 1}

/-- Definitional unfolding of `positiveUnitInterval`. -/
lemma positiveUnitInterval_def (M : VonNeumannAlgebra H) :
    positiveUnitInterval M = {A ∈ (M : Set (H →L[ℂ] H)) | 0 ≤ A ∧ A ≤ 1} := rfl

@[simp, grind =]
lemma mem_positiveUnitInterval_iff {M : VonNeumannAlgebra H} {A : H →L[ℂ] H} :
    A ∈ positiveUnitInterval M ↔ A ∈ M ∧ 0 ≤ A ∧ A ≤ 1 := Iff.rfl

/-- Every projection in `M` lies in the positive unit interval of `M`. -/
lemma projSet_subset_positiveUnitInterval (M : VonNeumannAlgebra H) :
    projSet M ⊆ positiveUnitInterval M := fun _ ⟨hPM, hP⟩ ↦ ⟨hPM, hP.mem_Icc.1, hP.mem_Icc.2⟩

/-- Every operator in the positive unit interval of `M` has norm at most `1`. -/
lemma positiveUnitInterval_subset_closedBall (M : VonNeumannAlgebra H) :
    positiveUnitInterval M ⊆ Metric.closedBall (0 : H →L[ℂ] H) 1 := by
  rintro A ⟨-, hA0, hA1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA0).mpr hA1

/-- Every projection in `M` lies in the closed unit ball. -/
lemma projSet_subset_closedBall (M : VonNeumannAlgebra H) :
    projSet M ⊆ Metric.closedBall (0 : H →L[ℂ] H) 1 :=
  (projSet_subset_positiveUnitInterval M).trans (positiveUnitInterval_subset_closedBall M)

/-- The positive unit interval of `M` is convex over `ℝ`. -/
lemma convex_positiveUnitInterval (M : VonNeumannAlgebra H) :
    Convex ℝ (positiveUnitInterval M) := by
  rintro A ⟨hAM, hA0, hA1⟩ B ⟨hBM, hB0, hB1⟩ a b ha hb hab
  have hMconv : Convex ℝ (M : Set (H →L[ℂ] H)) :=
    (M.toStarSubalgebra.toSubalgebra.toSubmodule.restrictScalars ℝ).convex
  refine ⟨hMconv hAM hBM ha hb hab, add_nonneg (smul_nonneg ha hA0) (smul_nonneg hb hB0), ?_⟩
  calc a • A + b • B ≤ a • (1 : H →L[ℂ] H) + b • (1 : H →L[ℂ] H) :=
        add_le_add (smul_le_smul_of_nonneg_left hA1 ha) (smul_le_smul_of_nonneg_left hB1 hb)
    _ = (a + b) • (1 : H →L[ℂ] H) := (add_smul a b (1 : H →L[ℂ] H)).symm
    _ = 1 := by rw [hab, one_smul]

/-- The positive unit interval of `M` is closed in the weak operator topology. -/
lemma isClosed_ofCLM_positiveUnitInterval (M : VonNeumannAlgebra H) :
    IsClosed (ofCLM '' positiveUnitInterval M) := by
  have heq : positiveUnitInterval M = (M : Set (H →L[ℂ] H)) ∩ Set.Icc 0 1 := rfl
  rw [heq, Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
  exact M.isClosed_image_ofCLM.inter ContinuousLinearMapWOT.isClosed_image_ofCLM_Icc

/-- The positive unit interval of `M` is compact in the weak operator topology. -/
lemma isCompact_ofCLM_positiveUnitInterval (M : VonNeumannAlgebra H) :
    IsCompact (ofCLM '' positiveUnitInterval M) :=
  (ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall (0 : H →L[ℂ] H) 1).of_isClosed_subset
    (isClosed_ofCLM_positiveUnitInterval M) (image_mono (positiveUnitInterval_subset_closedBall M))

/-- The WOT-closed convex hull of `projSet M` is WOT-compact. -/
lemma isCompact_ofCLM_wotConv_projSet (M : VonNeumannAlgebra H) :
    IsCompact (ofCLM '' wotConv (projSet M)) :=
  isCompact_ofCLM_wotConv (projSet_subset_closedBall M)

private lemma bbf_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → TauCeti.BoundedBorelFunction α) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma real_step_approx_dist_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    |(n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, if (k : ℝ) / (n : ℝ) < t then (1 : ℝ) else 0) - t| ≤
      (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let m : ℕ := ⌈t * (n : ℝ)⌉₊
  have hm_le : m ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hfilter :
      (Finset.range n).filter (fun k : ℕ ↦ (k : ℝ) / (n : ℝ) < t) = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, div_lt_iff₀ hn_pos]
    exact ⟨fun h ↦ Nat.lt_ceil.mpr h.2, fun hk ↦ ⟨hk.trans_le hm_le, Nat.lt_ceil.mp hk⟩⟩
  have hsum :
      (∑ k ∈ Finset.range n, if (k : ℝ) / (n : ℝ) < t then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [Finset.sum_boole, hfilter, Finset.card_range]
  rw [hsum]
  have hlow : t * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hhigh : (m : ℝ) < t * (n : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg ht0 hn_pos.le)
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have ht_eq : t = (n : ℝ)⁻¹ * (t * (n : ℝ)) := by field_simp
  have h1 : 0 ≤ (n : ℝ)⁻¹ * (m : ℝ) - t := by nlinarith
  have h2 : (n : ℝ)⁻¹ * (m : ℝ) - t ≤ (n : ℝ)⁻¹ := by nlinarith
  rwa [abs_of_nonneg h1]

/-- **Spectral convex-hull identity:** for any concrete von Neumann algebra `M`, the WOT-closed
real convex hull of its projections equals its positive unit interval $\{A \in M : 0 \le A \le 1\}$.
In fact every positive contraction in `M` is a norm limit of finite convex combinations of Borel
spectral projections in `M`. -/
theorem wotConv_projSet_eq_positiveUnitInterval (M : VonNeumannAlgebra H) :
    wotConv (projSet M) = positiveUnitInterval M := by
  refine Subset.antisymm
    (wotConv_subset_of_convex_isClosed (projSet_subset_positiveUnitInterval M)
      (convex_positiveUnitInterval M) (isClosed_ofCLM_positiveUnitInterval M)) ?_
  rintro A ⟨hAM, hA0, hA1⟩
  have hA_norm_cl : A ∈ closure (convexHull ℝ (projSet M)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hε
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    have hn_real_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn_pos
    let xM : M := ⟨A, hAM⟩
    have hxM : 0 ≤ xM := Subtype.coe_le_coe.mp hA0
    let P : ℕ → H →L[ℂ] H := fun k ↦
      (spectralProjGt xM hxM ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) : H →L[ℂ] H)
    let B : H →L[ℂ] H := (((n + 1 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), P k
    have hP_mem : ∀ k, P k ∈ projSet M := fun k ↦ by
      refine ⟨(spectralProjGt xM hxM ((k : ℝ) / ((n + 1 : ℕ) : ℝ))).property, ?_⟩
      have hsp := isStarProjection_spectralProjGt xM hxM ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
      exact ⟨congrArg Subtype.val hsp.isIdempotentElem.eq,
        congrArg Subtype.val hsp.isSelfAdjoint.star_eq⟩
    have hB_mem : B ∈ convexHull ℝ (projSet M) := by
      have hsum_eq : B = ∑ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ)⁻¹) • P k := by
        simp [B, Finset.smul_sum]
      rw [hsum_eq]
      refine (convex_convexHull ℝ (projSet M)).sum_mem
        (fun _ _ ↦ inv_nonneg.mpr hn_real_pos.le) ?_
        (fun k _ ↦ subset_convexHull ℝ (projSet M) (hP_mem k))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_real_pos.ne']
    refine ⟨B, hB_mem, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    let _ : IsStarNormal A := hA0.isSelfAdjoint.isStarNormal
    have hsr : SpectrumRestricts A Complex.reCLM := hA0.isSelfAdjoint.spectrumRestricts
    have hreal : ∀ z : spectrum ℂ A, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.property
    have hspec_bounds : ∀ z : spectrum ℂ A, 0 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := fun z ↦ by
      rcases (hsr.algebraMap_image.symm ▸ z.property :
          (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ A) with
        ⟨r, hr, hrz⟩
      have hre : (z : ℂ).re = r := by rw [← hrz]; simp
      have hle1 : r ≤ 1 := (le_algebraMap_iff_spectrum_le (a := A) (r := 1)).mp
        (by simpa [Algebra.algebraMap_eq_smul_one] using hA1) r hr
      exact hre ▸ ⟨spectrum_nonneg_of_nonneg hA0 hr, hle1⟩
    let ind : ℕ → TauCeti.BoundedBorelFunction (spectrum ℂ A) := fun k ↦
      TauCeti.BoundedBorelFunction.indicator
        (spectralSetLe A ((k : ℝ) / ((n + 1 : ℕ) : ℝ)))ᶜ
        (measurableSet_spectralSetLe A _).compl 1
    let idSym : TauCeti.BoundedBorelFunction (spectrum ℂ A) := A.spectrumId
    let f : TauCeti.BoundedBorelFunction (spectrum ℂ A) :=
      ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (∑ k ∈ Finset.range (n + 1), ind k) - idSym
    have hB_sub_A : B - A = A.borelCalculus f := by
      have hP_eq : ∀ k, P k = A.borelCalculus (ind k) := fun k ↦ by
        rw [A.borelCalculus_indicator, A.spectralPVM.proj_compl]
        rfl
      simp only [f, idSym, map_sub, map_smul, map_sum, A.borelCalculus_spectrumId]
      rw [show B = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range (n + 1), P k from
        RCLike.real_smul_eq_coe_smul _ _]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ hP_eq k
    rw [hB_sub_A]
    have hnorm_le : ‖A.borelCalculus f‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
      refine A.norm_borelCalculus_le (inv_nonneg.mpr hn_real_pos.le) fun z ↦ ?_
      have hz0 := (hspec_bounds z).1
      have hz1 := (hspec_bounds z).2
      have hfz :
          f z = ((((n + 1 : ℕ) : ℝ)⁻¹ *
            (∑ k ∈ Finset.range (n + 1),
              if (k : ℝ) / ((n + 1 : ℕ) : ℝ) < (z : ℂ).re then (1 : ℝ) else 0) -
            (z : ℂ).re : ℝ) : ℂ) := by
        simp only [f, ind, idSym, sub_apply, smul_apply, ContinuousLinearMap.spectrumId_apply,
          bbf_sum_apply]
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, hreal z]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [TauCeti.BoundedBorelFunction.indicator_apply]
        have hmem_iff :
            z ∈ (spectralSetLe A ((k : ℝ) / ((n + 1 : ℕ) : ℝ)))ᶜ ↔
              (k : ℝ) / ((n + 1 : ℕ) : ℝ) < (z : ℂ).re := by
          change ¬((z : ℂ).re ∈ Set.Icc 0 ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) ↔ _
          simp only [Set.mem_Icc, hz0, true_and, not_le]
        by_cases hk : (k : ℝ) / ((n + 1 : ℕ) : ℝ) < (z : ℂ).re
        · simp only [Set.indicator_of_mem (hmem_iff.mpr hk), one_apply,
            hk, ↓reduceIte, Complex.ofReal_one]
        · simp only [Set.indicator_of_notMem (mt hmem_iff.mp hk), hk, ↓reduceIte,
            Complex.ofReal_zero]
      rw [hfz, Complex.norm_real, Real.norm_eq_abs]
      exact real_step_approx_dist_le hz0 hz1 hn_pos
    exact hnorm_le.trans_lt (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hn_lt)
  have hWOT_mem : ofCLM A ∈ closure (ofCLM '' convexHull ℝ (projSet M)) :=
    mem_closure_image ContinuousLinearMapWOT.continuous_ofCLM.continuousAt hA_norm_cl
  have himg_hull : ofCLM '' convexHull ℝ (projSet M) = convexHull ℝ (ofCLM '' projSet M) :=
    (ContinuousLinearMapWOT.linearEquiv ℝ).symm.toLinearMap.image_convexHull (projSet M)
  rwa [mem_wotConv_iff, ← himg_hull]

end SpectralProjectionConvexHull

/-! ### Section 4: Effros–Maréchal Convergence of von Neumann Algebras -/

section EffrosMarechal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Effros–Maréchal convergence** of a net of concrete von Neumann algebras `(M i)` to `N`:
`N` equals both the `SOT*`-liminf of `(M i)` and the bicommutant of the `WOT`-limsup of `(M i)`. -/
@[expose] def IsEffrosMarechalLimit {ι : Type*} [Preorder ι]
    (M : ι → VonNeumannAlgebra H) (N : VonNeumannAlgebra H) : Prop :=
  (N : Set (H →L[ℂ] H)) = sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H))) ∧
    (N : Set (H →L[ℂ] H)) = (wotLimSup (fun i ↦ (M i : Set (H →L[ℂ] H)))).centralizer.centralizer

/-- Definitional unfolding of `IsEffrosMarechalLimit`. -/
lemma isEffrosMarechalLimit_def {ι : Type*} [Preorder ι]
    (M : ι → VonNeumannAlgebra H) (N : VonNeumannAlgebra H) :
    IsEffrosMarechalLimit M N =
      ((N : Set (H →L[ℂ] H)) = sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H))) ∧
        (N : Set (H →L[ℂ] H)) =
          (wotLimSup (fun i ↦ (M i : Set (H →L[ℂ] H)))).centralizer.centralizer) := rfl

@[simp, grind =]
lemma isEffrosMarechalLimit_iff {ι : Type*} [Preorder ι]
    {M : ι → VonNeumannAlgebra H} {N : VonNeumannAlgebra H} :
    IsEffrosMarechalLimit M N ↔
      (N : Set (H →L[ℂ] H)) = sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H))) ∧
        (N : Set (H →L[ℂ] H)) =
          (wotLimSup (fun i ↦ (M i : Set (H →L[ℂ] H)))).centralizer.centralizer := Iff.rfl

/-- A constant directed net of von Neumann algebras `fun _ ↦ N` converges in the Effros–Maréchal
sense to `N`. -/
theorem isEffrosMarechalLimit_const {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (N : VonNeumannAlgebra H) : IsEffrosMarechalLimit (fun _ : ι ↦ N) N := by
  refine ⟨?_, ?_⟩
  · refine Subset.antisymm (fun T hT ↦ ⟨fun _ ↦ T, fun _ ↦ hT, tendsto_const_nhds,
        tendsto_const_nhds⟩) ?_
    rintro T ⟨g, hgN, hglim, -⟩
    have hcl : toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T ∈
        closure (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' (N : Set (H →L[ℂ] H))) :=
      mem_closure_of_tendsto hglim (Eventually.of_forall fun i ↦ ⟨g i, hgN i, rfl⟩)
    rw [N.isClosed_image_toPointwiseConvergenceCLM.closure_eq] at hcl
    exact ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image.mp hcl
  · have hwot : wotLimSup (fun _ : ι ↦ (N : Set (H →L[ℂ] H))) = (N : Set (H →L[ℂ] H)) :=
      Subset.antisymm
        (wotLimSup_subset_of_subset_isWOTClosed (fun _ ↦ Subset.rfl) N.isClosed_image_ofCLM)
        fun T hT ↦ ⟨‖T‖, fun U hU ↦ Filter.Frequently.of_forall fun _ ↦
          ⟨T, hT, le_rfl, mem_of_mem_nhds hU⟩⟩
    rw [hwot, N.centralizer_centralizer]

/-- If `N` is contained in the von Neumann algebra generated by `sotStarLimInf (M ·)`, then every
norm-bounded WOT cluster point of the commutants `(M i)'` belongs to `N'`. -/
theorem wotLimSup_commutant_subset_commutant {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {M : ι → VonNeumannAlgebra H} {N : VonNeumannAlgebra H}
    (hN : N ≤ adjoin (sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H))))) :
    wotLimSup (fun i ↦ ((M i).commutant : Set (H →L[ℂ] H))) ⊆ (N.commutant : Set (H →L[ℂ] H)) := by
  let S : Set (H →L[ℂ] H) := sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H)))
  have hS_star : star S ⊆ S := by
    rintro x hx
    rw [Set.mem_star] at hx
    obtain ⟨g, hgM, hg1, hg2⟩ := hx
    exact ⟨fun i ↦ star (g i), fun i ↦ star_mem (hgM i), by simpa [star_star] using hg2,
      by simpa [star_star] using hg1⟩
  intro T hT
  have hT_comm : ∀ x ∈ S, x * T = T * x := by
    rintro x ⟨g, hgM, hg_sot, hgstar_sot⟩
    obtain ⟨κ, _, _, _, φ, p, C, hφ, hpM, hpC, hp_wot⟩ :=
      mem_wotLimSup_iff_exists_subnet.mp hT
    have hpw_g : ∀ u : H, Tendsto (fun k ↦ g (φ k) u) atTop (𝓝 (x u)) := fun u ↦
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hg_sot u).comp hφ
    have hpw_gstar : ∀ v : H, Tendsto (fun k ↦ (star (g (φ k))) v) atTop (𝓝 ((star x) v)) :=
      fun v ↦ (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hgstar_sot v).comp hφ
    have hp_inner : ∀ u v : H, Tendsto (fun k ↦ ⟪v, p k u⟫_ℂ) atTop (𝓝 ⟪v, T u⟫_ℂ) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hp_wot
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    have hcomm_k : ∀ k : κ, ⟪(star (g (φ k))) v, p k u⟫_ℂ = ⟪v, p k (g (φ k) u)⟫_ℂ := fun k ↦ by
      have hcomm : g (φ k) * p k = p k * g (φ k) :=
        (mem_commutant_iff.mp (hpM k)) (g (φ k)) (hgM (φ k))
      calc ⟪(star (g (φ k))) v, p k u⟫_ℂ
          = ⟪v, (g (φ k)) (p k u)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪v, (g (φ k) * p k) u⟫_ℂ := rfl
        _ = ⟪v, (p k * g (φ k)) u⟫_ℂ := by rw [hcomm]
        _ = ⟪v, p k (g (φ k) u)⟫_ℂ := rfl
    have hlhs : Tendsto (fun k ↦ ⟪(star (g (φ k))) v, p k u⟫_ℂ) atTop (𝓝 ⟪(star x) v, T u⟫_ℂ) := by
      have hdiff0 : Tendsto (fun k ↦ ⟪(star (g (φ k))) v - (star x) v, p k u⟫_ℂ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k ↦ ‖(star (g (φ k))) v - (star x) v‖ * (C * ‖u‖))
          (fun k ↦ ?_) ?_
        · calc ‖⟪(star (g (φ k))) v - (star x) v, p k u⟫_ℂ‖
              ≤ ‖(star (g (φ k))) v - (star x) v‖ * ‖p k u‖ := norm_inner_le_norm _ _
            _ ≤ ‖(star (g (φ k))) v - (star x) v‖ * (C * ‖u‖) :=
                mul_le_mul_of_nonneg_left ((p k).le_of_opNorm_le (hpC k) u) (norm_nonneg _)
        · simpa using ((tendsto_sub_nhds_zero_iff.mpr (hpw_gstar v)).norm).mul_const (C * ‖u‖)
      simpa only [zero_add, inner_sub_left, sub_add_cancel] using
        hdiff0.add (hp_inner u ((star x) v))
    have hrhs : Tendsto (fun k ↦ ⟪v, p k (g (φ k) u)⟫_ℂ) atTop (𝓝 ⟪v, T (x u)⟫_ℂ) := by
      have hdiff0 : Tendsto (fun k ↦ ⟪v, p k (g (φ k) u - x u)⟫_ℂ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k ↦ ‖v‖ * (C * ‖g (φ k) u - x u‖)) (fun k ↦ ?_) ?_
        · calc ‖⟪v, p k (g (φ k) u - x u)⟫_ℂ‖
              ≤ ‖v‖ * ‖p k (g (φ k) u - x u)‖ := norm_inner_le_norm _ _
            _ ≤ ‖v‖ * (C * ‖g (φ k) u - x u‖) :=
                mul_le_mul_of_nonneg_left ((p k).le_of_opNorm_le (hpC k) _) (norm_nonneg _)
        · simpa using (((tendsto_sub_nhds_zero_iff.mpr (hpw_g u)).norm).const_mul C).const_mul ‖v‖
      simpa only [zero_add, map_sub, inner_sub_right, sub_add_cancel] using
        hdiff0.add (hp_inner (x u) v)
    have heq := tendsto_nhds_unique (hlhs.congr hcomm_k) hrhs
    calc ⟪v, (x * T) u⟫_ℂ = ⟪(star x) v, T u⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]; rfl
      _ = ⟪v, T (x u)⟫_ℂ := heq
      _ = ⟪v, (T * x) u⟫_ℂ := rfl
  have hT_adjoin : T ∈ (adjoin S).commutant := by
    rw [← SetLike.mem_coe, coe_commutant_adjoin, Set.union_eq_left.mpr hS_star]
    exact hT_comm
  exact mem_commutant_iff.mpr fun x hx ↦ mem_commutant_iff.mp hT_adjoin x (hN hx)

/-- **Commutant projection cluster bound:** whenever `N ≤ adjoin (sotStarLimInf (M ·))`, every
WOT cluster point of the projections in `(M i)'` lies in the WOT-closed convex hull of the
projections in `N'`. -/
theorem wotLimSup_projSet_commutant_subset_wotConv {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {M : ι → VonNeumannAlgebra H} {N : VonNeumannAlgebra H}
    (hN : N ≤ adjoin (sotStarLimInf (fun i ↦ (M i : Set (H →L[ℂ] H))))) :
    wotLimSup (fun i ↦ projSet (M i).commutant) ⊆ wotConv (projSet N.commutant) := by
  rw [wotConv_projSet_eq_positiveUnitInterval]
  intro T hT
  have hT_comm : T ∈ N.commutant :=
    wotLimSup_commutant_subset_commutant hN
      (wotLimSup_mono (fun i _ hP ↦ (mem_projSet_iff.mp hP).1) hT)
  have hT_Icc : T ∈ Set.Icc (0 : H →L[ℂ] H) 1 :=
    wotLimSup_subset_of_subset_isWOTClosed
      (fun i _ hP ↦ (mem_projSet_iff.mp hP).2.mem_Icc)
      ContinuousLinearMapWOT.isClosed_image_ofCLM_Icc hT
  exact ⟨hT_comm, hT_Icc.1, hT_Icc.2⟩

/-- **Effros–Maréchal commutant projection cluster bound:** along any Effros–Maréchal convergent
net `M i → N`, `wotLimSup (fun i ↦ projSet (M i).commutant) ⊆ wotConv (projSet N.commutant)`. -/
theorem IsEffrosMarechalLimit.wotLimSup_projSet_commutant_subset_wotConv {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {M : ι → VonNeumannAlgebra H} {N : VonNeumannAlgebra H}
    (hEM : IsEffrosMarechalLimit M N) :
    wotLimSup (fun i ↦ projSet (M i).commutant) ⊆ wotConv (projSet N.commutant) :=
  VonNeumannAlgebra.wotLimSup_projSet_commutant_subset_wotConv <| by
    intro x hx
    rw [← SetLike.mem_coe, hEM.1] at hx
    exact subset_adjoin _ hx

/-- For any monotone sequence of unital `⋆`-subalgebras `F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)`
whose union generates `N`, the union `⋃ n, F n` is contained in `sotStarLimInf (F ·)` and
`wotLimSup (F ·)` is contained in `N` (with no separability assumption on `H`). -/
theorem monotone_starSubalgebra_sotStarLimInf_and_wotLimSup
    {F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} (hF : Monotone F) {N : VonNeumannAlgebra H}
    (hN : adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) = N) :
    (⋃ n, (F n : Set (H →L[ℂ] H))) ⊆ sotStarLimInf (fun n ↦ (F n : Set (H →L[ℂ] H))) ∧
      wotLimSup (fun n ↦ (F n : Set (H →L[ℂ] H))) ⊆ (N : Set (H →L[ℂ] H)) := by
  refine ⟨?_, ?_⟩
  · rintro T hT
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hT
    classical
    let g : ℕ → H →L[ℂ] H := fun n ↦ if n₀ ≤ n then T else 0
    refine ⟨g, fun n ↦ ?_, ?_, ?_⟩
    · by_cases h : n₀ ≤ n
      · simpa [g, h] using hF h hn₀
      · simp [g, h]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [g, hn, ↓reduceIte]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [g, hn, ↓reduceIte]
  · refine wotLimSup_subset_of_subset_isWOTClosed (fun n x hx ↦ ?_) N.isClosed_image_ofCLM
    rw [← hN]
    exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨n, hx⟩)

/-- For any monotone sequence of unital `⋆`-subalgebras `F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)`
whose union generates `N`, `N` is contained in the von Neumann algebra generated by
`sotStarLimInf (F ·)`. -/
theorem le_adjoin_sotStarLimInf_of_monotone_starSubalgebra
    {F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} (hF : Monotone F) {N : VonNeumannAlgebra H}
    (hN : adjoin (⋃ n, (F n : Set (H →L[ℂ] H))) = N) :
    N ≤ adjoin (sotStarLimInf (fun n ↦ (F n : Set (H →L[ℂ] H)))) := by
  rw [← hN]
  exact adjoin_mono (monotone_starSubalgebra_sotStarLimInf_and_wotLimSup hF hN).1

end EffrosMarechal

section InjectiveFactorDensity

open TopologicalSpace

/-- **Effros–Maréchal injective-factor density** (Haagerup–Winslow 2000, Theorem 4.1):
on every separable infinite-dimensional complex Hilbert space `H : Type`, every concrete
von Neumann algebra `N : VonNeumannAlgebra H` is the Effros–Maréchal limit of a directed net
of injective factors acting on `H`. By Haagerup–Winslow (2000), this statement is equivalent
to Connes's Embedding Problem (`VonNeumannAlgebra.ConnesEmbeddingProblem`). -/
@[expose] def EffrosMarechalInjectiveFactorDensity : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ (N : VonNeumannAlgebra H),
      ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
        (M : ι → VonNeumannAlgebra H),
        (∀ i, (M i).IsInjective ∧ (M i).IsFactor) ∧ IsEffrosMarechalLimit M N

/-- Definitional unfolding of `EffrosMarechalInjectiveFactorDensity`. -/
theorem effrosMarechalInjectiveFactorDensity_def :
    EffrosMarechalInjectiveFactorDensity =
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H], ¬ FiniteDimensional ℂ H →
        ∀ (N : VonNeumannAlgebra H),
          ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
            (M : ι → VonNeumannAlgebra H),
            (∀ i, (M i).IsInjective ∧ (M i).IsFactor) ∧ IsEffrosMarechalLimit M N) := rfl

/-- Characterization of `EffrosMarechalInjectiveFactorDensity`. -/
@[grind =] theorem effrosMarechalInjectiveFactorDensity_iff :
    EffrosMarechalInjectiveFactorDensity ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H], ¬ FiniteDimensional ℂ H →
        ∀ (N : VonNeumannAlgebra H),
          ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
            (M : ι → VonNeumannAlgebra H),
            (∀ i, (M i).IsInjective ∧ (M i).IsFactor) ∧ IsEffrosMarechalLimit M N := Iff.rfl

end InjectiveFactorDensity

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Non-vacuity and strictness witness on `EuclideanSpace ℂ (Fin 2)`: `(1/2) • 1` lies in
`wotConv (projSet ⊤)` via `wotConv_projSet_eq_positiveUnitInterval`, yet is not a projection. -/
theorem half_one_mem_wotConv_projSet_top_fin2 :
    ((2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∈
        wotConv (projSet (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ∧
      ((2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∉
        projSet (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := by
  rw [wotConv_projSet_eq_positiveUnitInterval]
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · exact smul_nonneg (by simp : (0 : ℂ) ≤ 2⁻¹)
      (zero_le_one (α := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
  · calc ((2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
        ≤ ((1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
          smul_le_smul_of_nonneg_right (by simp [Complex.le_def]; norm_num : (2⁻¹ : ℂ) ≤ 1)
            (zero_le_one (α := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      _ = 1 := one_smul ℂ _
  · rintro ⟨-, hproj⟩
    have hid :
        ((2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) *
            ((2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
          (2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      hproj.isIdempotentElem.eq
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
    have hval :=
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ (T e0).ofLp 0)
        hid
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, e0, Matrix.cons_val_zero] at hval
    norm_num at hval

/-- Positive non-vacuity witness for `IsEffrosMarechalLimit` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isEffrosMarechalLimit_fin2 :
    ∃ (M : ℕ → VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      (N : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      IsEffrosMarechalLimit M N :=
  ⟨fun _ ↦ ⊤, ⊤, isEffrosMarechalLimit_const ⊤⟩

/-- Negative non-tautology witness for `IsEffrosMarechalLimit` on `EuclideanSpace ℂ (Fin 2)`:
the constant sequence at the diagonal projection algebra does not converge to `⊤`. -/
theorem exists_not_isEffrosMarechalLimit_fin2 :
    ∃ (M : ℕ → VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
      (N : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      ¬ IsEffrosMarechalLimit M N := by
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hPsa : IsSelfAdjoint P := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp [P, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨fun _ ↦ adjoin {P}, ⊤, fun hEM ↦ ?_⟩
  have hconst := (isEffrosMarechalLimit_const (ι := ℕ) (adjoin {P})).1
  have hEq :
      ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :
          Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
        (adjoin {P} : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
    hEM.1.trans hconst.symm
  have hS_mem : S ∈ adjoin {P} := by
    rw [← SetLike.mem_coe, ← hEq]
    simp
  have hP_comm : P ∈ (adjoin {P}).commutant := by
    rw [← SetLike.mem_coe, coe_commutant_adjoin]
    rintro x (rfl | hx)
    · rfl
    · rw [Set.mem_star, Set.mem_singleton_iff] at hx
      rw [← star_star x, hx, hPsa.star_eq]
  have hcomm : S * P = P * S := (mem_commutant_iff.mp hP_comm) S hS_mem
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 : ℂ)]
  have hval :=
    congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ (T e1).ofLp 0)
      hcomm
  change (S (P e1)).ofLp 0 = (P (S e1)).ofLp 0 at hval
  simp [P, S, e1] at hval

private lemma isFactor_eq_bot_or_top_fin2 (F : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    (hfac : F.IsFactor) : F = ⊥ ∨ F = ⊤ := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  have _ : FiniteDimensional ℂ (H₂ →L[ℂ] H₂) :=
    LinearEquiv.finiteDimensional
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H₂) (F' := H₂))
  have _ : FiniteDimensional ℂ F :=
    inferInstanceAs (FiniteDimensional ℂ F.toStarSubalgebra.toSubalgebra.toSubmodule)
  have hfin_end : Module.finrank ℂ (H₂ →L[ℂ] H₂) = 4 := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap]
    simp [H₂]
  obtain ⟨n, hn_pos, ⟨e⟩⟩ := exists_starAlgEquiv_matrix_of_isFactor_finiteDimensional hfac
  have hfin_F : Module.finrank ℂ F = n * n := by
    rw [← e.toAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
  have hfin_le : Module.finrank ℂ F ≤ 4 := by
    rw [← hfin_end]
    exact Submodule.finrank_le F.toStarSubalgebra.toSubalgebra.toSubmodule
  have hn_le : n ≤ 2 := by nlinarith
  have hn_cases : n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl
  · left
    let botSub : Submodule ℂ (H₂ →L[ℂ] H₂) :=
      (⊥ : VonNeumannAlgebra H₂).toStarSubalgebra.toSubalgebra.toSubmodule
    have hbot_le : botSub ≤ F.toStarSubalgebra.toSubalgebra.toSubmodule :=
      fun _ hx ↦ (bot_le : (⊥ : VonNeumannAlgebra H₂) ≤ F) hx
    have _ : FiniteDimensional ℂ (⊥ : VonNeumannAlgebra H₂) :=
      inferInstanceAs (FiniteDimensional ℂ botSub)
    have hbot_pos : 0 < Module.finrank ℂ (⊥ : VonNeumannAlgebra H₂) := Module.finrank_pos
    have hbot_le_F : Module.finrank ℂ (⊥ : VonNeumannAlgebra H₂) ≤ Module.finrank ℂ F :=
      Submodule.finrank_mono hbot_le
    have hbot_eq :
        Module.finrank ℂ botSub =
          Module.finrank ℂ F.toStarSubalgebra.toSubalgebra.toSubmodule := by
      change Module.finrank ℂ (⊥ : VonNeumannAlgebra H₂) = Module.finrank ℂ F
      omega
    have hsub := Submodule.eq_of_le_of_finrank_eq hbot_le hbot_eq
    ext x
    exact (SetLike.ext_iff.mp hsub x).symm
  · right
    have hsub : F.toStarSubalgebra.toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change Module.finrank ℂ F = Module.finrank ℂ (H₂ →L[ℂ] H₂)
        rw [hfin_F, hfin_end])
    ext x
    simp [show x ∈ F from (SetLike.ext_iff.mp hsub x).mpr trivial]

/-- Sharpness of infinite-dimensionality in `EffrosMarechalInjectiveFactorDensity`:
on `EuclideanSpace ℂ (Fin 2)`, the diagonal von Neumann algebra `diagVonNeumannAlgebra`
is not the Effros–Maréchal limit of any directed net of factors. -/
theorem not_exists_isEffrosMarechalLimit_isFactor_diagVonNeumannAlgebra_fin2 :
    ¬ ∃ (ι : Type) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (M : ι → VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      (∀ i, (M i).IsFactor) ∧ IsEffrosMarechalLimit M diagVonNeumannAlgebra := by
  rintro ⟨ι, _, _, _, M, hfac, hEM⟩
  have hclass : ∀ i, M i = ⊥ ∨ M i = ⊤ := fun i ↦
    isFactor_eq_bot_or_top_fin2 (M i) (hfac i)
  by_cases htop : ∀ i, ∃ j ≥ i, M j = ⊤
  · have hwot :
        wotLimSup (fun i ↦
            (M i : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) =
          Set.univ := by
      refine Set.eq_univ_of_forall fun T ↦
        ⟨‖T‖, fun U hU ↦ Filter.frequently_atTop.mpr fun i₀ ↦ ?_⟩
      obtain ⟨j, hj, hMj⟩ := htop i₀
      exact ⟨j, hj, T, by simp [hMj], le_rfl, mem_of_mem_nhds hU⟩
    have hdiag_top : diagVonNeumannAlgebra = ⊤ := by
      apply SetLike.coe_injective
      rw [hEM.2, hwot]
      simp
    exact not_isFactor_diagVonNeumannAlgebra (hdiag_top ▸ isFactor_top)
  · push Not at htop
    obtain ⟨i₀, hi₀⟩ := htop
    have hj_bot : ∀ j ≥ i₀, M j = ⊥ := fun j hj ↦ (hclass j).resolve_right (hi₀ j hj)
    have hle : diagVonNeumannAlgebra ≤ ⊥ := by
      intro T hT
      rw [← SetLike.mem_coe, hEM.1] at hT
      obtain ⟨g, hgM, hglim, -⟩ := hT
      have hcl : toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) T ∈
          closure (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
            (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ''
            ((⊥ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :
              Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) :=
        mem_closure_of_tendsto hglim <|
          (eventually_ge_atTop i₀).mono fun j hj ↦ ⟨g j, hj_bot j hj ▸ hgM j, rfl⟩
      rw [(⊥ : VonNeumannAlgebra
        (EuclideanSpace ℂ (Fin 2))).isClosed_image_toPointwiseConvergenceCLM.closure_eq] at hcl
      exact ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image.mp hcl
    exact not_isFactor_diagVonNeumannAlgebra (le_bot_iff.mp hle ▸ isFactor_bot)

end Witnesses

end VonNeumannAlgebra


module

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.GlobalBasis
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Piecewise Integration by Parts and Conforming $H_0^1(\Omega)$ Embedding

Cellwise and global two-dimensional integration by parts on a regular tensor-product mesh `T`,
discrete Green and convective skew-symmetry identities, weak Fréchet derivative identification on
`unitSquareOpenBox`, conforming embedding of `T.finiteElementSubmodule k` into
`TauCeti.W1p0 volume unitSquareOpenBox 2`, whole-space zero-extension regularity, and directional
Poincaré inequalities on both `W_0^{1,2}((0, 1)^2)` and piecewise-`C^1` functions vanishing on
`unitSquareBoundary`.

## Main declarations

* Cellwise and global 2D integration by parts:
  `setIntegral_rectSet_partialDerivX_eq_sub`, `setIntegral_rectSet_partialDerivY_eq_sub`,
  `setIntegral_rect_partialDerivX_eq_sub`, `setIntegral_rect_partialDerivY_eq_sub`,
  `setIntegral_unitSquareOpen_partialDerivX`, `setIntegral_unitSquareOpen_partialDerivY`,
  `setIntegral_unitSquareOpen_partialDerivX_eq_sub`,
  `setIntegral_unitSquareOpen_partialDerivY_eq_sub`,
  `l2Inner_partialDerivX_eq_neg`, `l2Inner_partialDerivY_eq_neg`.
* Discrete Green and convective integration by parts:
  `l2Inner_neg_laplacian2D_eq_gradInner`, `l2Inner_reactionDiffusion_eq`,
  `l2Inner_convectionTerm_eq_neg`, `l2Inner_convectionTerm_self_eq`,
  `setIntegral_unitSquareOpen_mul_partialDerivX_eq_neg`,
  `setIntegral_unitSquareOpen_mul_partialDerivX_self_eq`.
* Weak derivative identification and conforming $H_0^1((0, 1)^2)$ embedding:
  `unitSquareOpenBox`, `hasWeakFDerivOn_piecewiseC1`, `piecewiseC1ToW1p`,
  `value_piecewiseC1ToW1p_ae`, `gradient_piecewiseC1ToW1p_ae`,
  `norm_value_piecewiseC1ToW1p_sq`, `norm_gradient_piecewiseC1ToW1p_sq`,
  `piecewiseC1ToW1p_mem_w1p0Submodule`, `finiteElementToW1p0`,
  `finiteElementToW1p0_eq_iff`, `TensorMesh.zeroExtendedFiniteElementSubmodule`,
  `zeroExtendedFiniteElementToW1p0`, `zeroExtendedFiniteElementToW1p0_injective`,
  `exists_zeroExtendedFiniteElement_pos_w1p0_norm`,
  `continuous_indicator_unitSquareClosed`, `hasWeakFDerivOn_top_indicator_piecewiseC1`.
* Directional Poincaré inequalities and Lax–Milgram coercivity:
  `norm_value_w1p0_sq_le_half_integral_gradient_coord_sq`,
  `norm_value_w1p0_sq_le_half_norm_gradient_sq`, `w1p0_coercivity_le`,
  `l2NormSq_le_half_l2NormSq_partialDerivX`, `l2NormSq_le_half_l2NormSq_partialDerivY`,
  `l2NormSq_le_half_h1SeminormSq`.

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions InnerProductSpace

namespace FiniteElement.AnisotropicLagrange

/-! ### 1. Cellwise and Global 2D Integration by Parts -/

section PiecewiseIBP

private lemma openRectSet_subset_rectSet (ax bx ay by_ : ℝ) :
    openRectSet ax bx ay by_ ⊆ rectSet ax bx ay by_ := fun _ hp ↦ by
  rw [mem_openRectSet_iff] at hp
  exact mem_rectSet_iff.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

private lemma preimage_swap_unitSquareOpen : Prod.swap ⁻¹' unitSquareOpen = unitSquareOpen := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_unitSquareOpen_iff]; tauto

private lemma preimage_swap_unitSquareClosed :
    Prod.swap ⁻¹' unitSquareClosed = unitSquareClosed := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_unitSquareClosed_iff]; tauto

private lemma preimage_swap_unitSquareBoundary :
    Prod.swap ⁻¹' unitSquareBoundary = unitSquareBoundary := by
  rw [unitSquareBoundary_def, Set.preimage_sdiff, preimage_swap_unitSquareClosed,
    preimage_swap_unitSquareOpen, ← unitSquareBoundary_def]

private lemma setIntegral_comp_swap (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    (∫ p in Prod.swap ⁻¹' D, f p.swap) = ∫ p in D, f p := by
  simpa only [l2InnerOn_def, Function.comp_apply, mul_one] using l2InnerOn_comp_swap D f (fun _ ↦ 1)

private lemma l2Inner_comp_swap (u v : ℝ × ℝ → ℝ) :
    l2Inner (u ∘ Prod.swap) (v ∘ Prod.swap) = l2Inner u v := by
  rw [l2Inner_def, l2Inner_def, ← l2InnerOn_comp_swap unitSquareOpen u v,
    preimage_swap_unitSquareOpen]

private lemma intOpen_of_cont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f unitSquareClosed) :
    IntegrableOn f unitSquareOpen volume :=
  (hf.integrableOn_compact isCompact_unitSquareClosed).mono_set
    unitSquareOpen_subset_unitSquareClosed

private lemma l2Inner_add_left {u₁ u₂ v : ℝ × ℝ → ℝ}
    (h₁ : IntegrableOn (fun p ↦ u₁ p * v p) unitSquareOpen)
    (h₂ : IntegrableOn (fun p ↦ u₂ p * v p) unitSquareOpen) :
    l2Inner (fun p ↦ u₁ p + u₂ p) v = l2Inner u₁ v + l2Inner u₂ v := by
  rw [l2Inner_def, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def, l2InnerOn_def,
    ← integral_add h₁ h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma l2Inner_add_right {u v₁ v₂ : ℝ × ℝ → ℝ}
    (h₁ : IntegrableOn (fun p ↦ u p * v₁ p) unitSquareOpen)
    (h₂ : IntegrableOn (fun p ↦ u p * v₂ p) unitSquareOpen) :
    l2Inner u (fun p ↦ v₁ p + v₂ p) = l2Inner u v₁ + l2Inner u v₂ := by
  rw [l2Inner_def, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def, l2InnerOn_def,
    ← integral_add h₁ h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma hasC1ExtensionOn_cell {T : TensorMesh} {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    HasC1ExtensionOn (rectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1))) u :=
  T.rect_eq_rectSet m n ▸ (((T.isPiecewiseC1_iff u).mp hu).2 m hm n hn)

private lemma isPiecewiseC1_comp_swap {T : TensorMesh} {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) :
    T.swap.IsPiecewiseC1 (u ∘ Prod.swap) := by
  rw [T.isPiecewiseC1_iff] at hu; rw [TensorMesh.isPiecewiseC1_iff]
  refine ⟨hu.1.comp continuous_swap.continuousOn
    (fun _ hp ↦ by rw [← preimage_swap_unitSquareClosed]; exact hp), fun m hm n hn ↦ ?_⟩
  rw [T.swap_N] at hm hn
  have hcell : T.swap.rect m n = Prod.swap ⁻¹' T.rect n m := by
    rw [T.swap.rect_eq_rectSet, T.rect_eq_rectSet, T.swap_x, T.swap_y, preimage_swap_rectSet]
  rw [hcell]; exact (hu.2 n hn m hm).comp_swap

private lemma vanishesOnBoundary_comp_swap {u : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (u ∘ Prod.swap) := by
  rw [vanishesOnBoundary_iff] at hu ⊢
  exact fun p hp ↦ hu p.swap (by rwa [← Set.mem_preimage, preimage_swap_unitSquareBoundary])

/-- Product closure on the left for `VanishesOnBoundary`. -/
theorem VanishesOnBoundary.mul_left {u v : ℝ × ℝ → ℝ} (hu : VanishesOnBoundary u) :
    VanishesOnBoundary (fun p ↦ u p * v p) := by
  rw [vanishesOnBoundary_iff] at hu ⊢; intro p hp; simp [hu p hp]

/-- Product closure on the right for `VanishesOnBoundary`. -/
theorem VanishesOnBoundary.mul_right {u v : ℝ × ℝ → ℝ} (hv : VanishesOnBoundary v) :
    VanishesOnBoundary (fun p ↦ u p * v p) := by
  rw [vanishesOnBoundary_iff] at hv ⊢; intro p hp; simp [hv p hp]

private lemma integrableOn_rectSet_of_eqOn_open {ax bx ay by_ : ℝ} {f g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (rectSet ax bx ay by_)) (heq : Set.EqOn f g (openRectSet ax bx ay by_)) :
    IntegrableOn f (rectSet ax bx ay by_) volume :=
  (((hg.integrableOn_compact (isCompact_rectSet ax bx ay by_)).mono_set
      (openRectSet_subset_rectSet ax bx ay by_)).congr_fun
    (fun _ hp ↦ (heq hp).symm) (measurableSet_openRectSet ax bx ay by_)).congr_set_ae
    (rectSet_ae_eq_openRectSet ax bx ay by_)

private lemma setIntegral_rectSet_congr_open {ax bx ay by_ : ℝ} {f g : ℝ × ℝ → ℝ}
    (heq : Set.EqOn f g (openRectSet ax bx ay by_)) :
    (∫ p in rectSet ax bx ay by_, f p) = ∫ p in rectSet ax bx ay by_, g p := by
  rw [setIntegral_congr_set (rectSet_ae_eq_openRectSet ax bx ay by_),
    setIntegral_congr_fun (measurableSet_openRectSet ax bx ay by_) heq,
    ← setIntegral_congr_set (rectSet_ae_eq_openRectSet ax bx ay by_)]

private lemma integrableOn_unitSquareOpen_of_cells {T : TensorMesh} (hT : T.IsRegular)
    {f : ℝ × ℝ → ℝ} (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n) volume) :
    IntegrableOn f unitSquareOpen volume := by
  have hunion : IntegrableOn f (⋃ q ∈ Finset.range T.N ×ˢ Finset.range T.N, T.rect q.1 q.2) :=
    integrableOn_finset_iUnion.mpr fun q hq ↦
      hf q.1 (Finset.mem_range.mp (Finset.mem_product.mp hq).1)
        q.2 (Finset.mem_range.mp (Finset.mem_product.mp hq).2)
  rw [← hT.unitSquareClosed_eq_biUnion_rect] at hunion
  exact hunion.mono_set unitSquareOpen_subset_unitSquareClosed

private lemma integrableOn_partialDerivX_mul_rect {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : ContinuousOn v unitSquareClosed)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun p ↦ partialDerivX u p * v p) (T.rect m n) volume := by
  obtain ⟨g, hg, h⟩ := hasC1ExtensionOn_iff.mp (hasC1ExtensionOn_cell hu hm hn)
  rw [T.rect_eq_rectSet]
  exact integrableOn_rectSet_of_eqOn_open
    ((contDiff_partialDerivX (m := 0) hg).continuous.continuousOn.mul
      (T.rect_eq_rectSet m n ▸ hv.mono (hT.rect_subset_unitSquareClosed hm hn)))
    fun _ hp ↦ by dsimp only [Pi.mul_apply]; rw [partialDerivX_eq_of_hasC1ExtensionOn h hp]

private lemma integrableOn_partialDerivY_mul_rect {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : ContinuousOn v unitSquareClosed)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (fun p ↦ partialDerivY u p * v p) (T.rect m n) volume := by
  obtain ⟨g, hg, h⟩ := hasC1ExtensionOn_iff.mp (hasC1ExtensionOn_cell hu hm hn)
  rw [T.rect_eq_rectSet]
  exact integrableOn_rectSet_of_eqOn_open
    ((contDiff_partialDerivY (m := 0) hg).continuous.continuousOn.mul
      (T.rect_eq_rectSet m n ▸ hv.mono (hT.rect_subset_unitSquareClosed hm hn)))
    fun _ hp ↦ by dsimp only [Pi.mul_apply]; rw [partialDerivY_eq_of_hasC1ExtensionOn h hp]

private lemma integrableOn_partialDerivX_rect {T : TensorMesh} (hT : T.IsRegular)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (partialDerivX u) (T.rect m n) volume := by
  simpa only [mul_one] using
    integrableOn_partialDerivX_mul_rect (v := fun _ ↦ (1 : ℝ)) hT hu continuousOn_const hm hn

private lemma integrableOn_partialDerivY_rect {T : TensorMesh} (hT : T.IsRegular)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) {m n : ℕ} (hm : m < T.N) (hn : n < T.N) :
    IntegrableOn (partialDerivY u) (T.rect m n) volume := by
  simpa only [mul_one] using
    integrableOn_partialDerivY_mul_rect (v := fun _ ↦ (1 : ℝ)) hT hu continuousOn_const hm hn

private lemma partialDerivX_mul_of_hasC1ExtensionOn {ax bx ay by_ : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : HasC1ExtensionOn (rectSet ax bx ay by_) u)
    (hv : HasC1ExtensionOn (rectSet ax bx ay by_) v)
    {p : ℝ × ℝ} (hp : p ∈ openRectSet ax bx ay by_) :
    partialDerivX (fun q ↦ u q * v q) p = partialDerivX u p * v p + u p * partialDerivX v p := by
  obtain ⟨g₁, hg₁, h₁⟩ := hasC1ExtensionOn_iff.mp hu
  obtain ⟨g₂, hg₂, h₂⟩ := hasC1ExtensionOn_iff.mp hv
  have hp' := openRectSet_subset_rectSet ax bx ay by_ hp
  have hd₁ : DifferentiableAt ℝ (fun s ↦ g₁ (s, p.2)) p.1 :=
    (hg₁.differentiable one_ne_zero (p.1, p.2)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hd₂ : DifferentiableAt ℝ (fun s ↦ g₂ (s, p.2)) p.1 :=
    (hg₂.differentiable one_ne_zero (p.1, p.2)).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  rw [partialDerivX_eq_of_hasC1ExtensionOn (g := fun q ↦ g₁ q * g₂ q)
      (fun _ hq ↦ congrArg₂ (· * ·) (h₁ hq) (h₂ hq)) hp,
    partialDerivX_eq_of_hasC1ExtensionOn h₁ hp, partialDerivX_eq_of_hasC1ExtensionOn h₂ hp,
    h₁ hp', h₂ hp']
  exact partialDerivX_mul hd₁ hd₂

private lemma setIntegral_unitSquareOpen_eq_add_of_openRect {T : TensorMesh} (hT : T.IsRegular)
    {f g₁ g₂ : ℝ × ℝ → ℝ}
    (hf : ∀ m < T.N, ∀ n < T.N, IntegrableOn f (T.rect m n) volume)
    (hg₁ : ∀ m < T.N, ∀ n < T.N, IntegrableOn g₁ (T.rect m n) volume)
    (hg₂ : ∀ m < T.N, ∀ n < T.N, IntegrableOn g₂ (T.rect m n) volume)
    (heq : ∀ m < T.N, ∀ n < T.N, Set.EqOn f (fun p ↦ g₁ p + g₂ p)
      (openRectSet (T.x m) (T.x (m + 1)) (T.y n) (T.y (n + 1)))) :
    (∫ p in unitSquareOpen, f p) =
      (∫ p in unitSquareOpen, g₁ p) + ∫ p in unitSquareOpen, g₂ p := by
  rw [← integral_add (integrableOn_unitSquareOpen_of_cells hT hg₁)
      (integrableOn_unitSquareOpen_of_cells hT hg₂),
    hT.setIntegral_unitSquareOpen_eq_sum hf,
    hT.setIntegral_unitSquareOpen_eq_sum (f := fun p ↦ g₁ p + g₂ p)
      fun m hm n hn ↦ (hg₁ m hm n hn).add (hg₂ m hm n hn)]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  rw [T.rect_eq_rectSet]
  exact setIntegral_rectSet_congr_open (heq m (Finset.mem_range.mp hm) n (Finset.mem_range.mp hn))

/-- Fundamental theorem of calculus in the first coordinate on `rectSet ax bx ay by_`. -/
theorem setIntegral_rectSet_partialDerivX_eq_sub {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_)
    {w : ℝ × ℝ → ℝ} (hw : HasC1ExtensionOn (rectSet ax bx ay by_) w) :
    (∫ p in rectSet ax bx ay by_, partialDerivX w p) =
      ∫ y in ay..by_, (w (bx, y) - w (ax, y)) := by
  obtain ⟨g, hg, heq⟩ := hasC1ExtensionOn_iff.mp hw
  have hgx : Continuous (partialDerivX g) := (contDiff_partialDerivX (m := 0) hg).continuous
  rw [setIntegral_rectSet_congr_open fun _ hp ↦ partialDerivX_eq_of_hasC1ExtensionOn heq hp,
    setIntegral_rectSet_eq_iterated_swap hax hay
      (hgx.continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_))]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hay, Set.mem_Icc] at hy
  have hftc : (∫ x in ax..bx, partialDerivX g (x, y)) = g (bx, y) - g (ax, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ g (s, y))
      (fun x _ ↦ by
        have hd : DifferentiableAt ℝ (fun s ↦ g (s, y)) x :=
          (hg.differentiable one_ne_zero (x, y)).comp x
            (differentiableAt_id.prodMk (differentiableAt_const y))
        simpa only [partialDerivX_def] using hd.hasDerivAt)
      ((hgx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ax bx)
  rw [hftc, heq (mem_rectSet_iff.mpr ⟨hax, le_rfl, hy.1, hy.2⟩),
    heq (mem_rectSet_iff.mpr ⟨le_rfl, hax, hy.1, hy.2⟩)]

/-- Fundamental theorem of calculus in the second coordinate on `rectSet ax bx ay by_`. -/
theorem setIntegral_rectSet_partialDerivY_eq_sub {ax bx ay by_ : ℝ} (hax : ax ≤ bx) (hay : ay ≤ by_)
    {w : ℝ × ℝ → ℝ} (hw : HasC1ExtensionOn (rectSet ax bx ay by_) w) :
    (∫ p in rectSet ax bx ay by_, partialDerivY w p) =
      ∫ x in ax..bx, (w (x, by_) - w (x, ay)) := by
  have hw' : HasC1ExtensionOn (rectSet ay by_ ax bx) (w ∘ Prod.swap) :=
    preimage_swap_rectSet ax bx ay by_ ▸ hw.comp_swap
  rw [← setIntegral_comp_swap (rectSet ax bx ay by_) (partialDerivY w), preimage_swap_rectSet]
  simp_rw [← partialDerivX_comp_swap w]
  simpa only [Function.comp_apply, Prod.swap_prod_mk] using
    setIntegral_rectSet_partialDerivX_eq_sub hay hax hw'

/-- Cellwise integration of `partialDerivX w` on a mesh cell `T.rect m n` (`m, n < T.N`). -/
theorem setIntegral_rect_partialDerivX_eq_sub {T : TensorMesh} (hT : T.IsRegular)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) {w : ℝ × ℝ → ℝ} (hw : HasC1ExtensionOn (T.rect m n) w) :
    (∫ p in T.rect m n, partialDerivX w p) =
      ∫ y in T.y n..T.y (n + 1), (w (T.x (m + 1), y) - w (T.x m, y)) := by
  rw [T.rect_eq_rectSet] at hw ⊢
  exact setIntegral_rectSet_partialDerivX_eq_sub
    (hT.x_le_x (Nat.le_succ m) hm) (hT.y_le_y (Nat.le_succ n) hn) hw

/-- Cellwise integration of `partialDerivY w` on a mesh cell `T.rect m n` (`m, n < T.N`). -/
theorem setIntegral_rect_partialDerivY_eq_sub {T : TensorMesh} (hT : T.IsRegular)
    {m n : ℕ} (hm : m < T.N) (hn : n < T.N) {w : ℝ × ℝ → ℝ} (hw : HasC1ExtensionOn (T.rect m n) w) :
    (∫ p in T.rect m n, partialDerivY w p) =
      ∫ x in T.x m..T.x (m + 1), (w (x, T.y (n + 1)) - w (x, T.y n)) := by
  rw [T.rect_eq_rectSet] at hw ⊢
  exact setIntegral_rectSet_partialDerivY_eq_sub
    (hT.x_le_x (Nat.le_succ m) hm) (hT.y_le_y (Nat.le_succ n) hn) hw

/-- Global divergence identity in `x` with vertical boundary traces for `T.IsPiecewiseC1`. -/
theorem setIntegral_unitSquareOpen_partialDerivX {T : TensorMesh} (hT : T.IsRegular)
    {w : ℝ × ℝ → ℝ} (hw : T.IsPiecewiseC1 w) :
    (∫ p in unitSquareOpen, partialDerivX w p) = ∫ y in (0 : ℝ)..1, (w (1, y) - w (0, y)) := by
  obtain ⟨_, _, _, hx0, hxN, hy0, hyN⟩ := (T.isRegular_iff).mp hT
  have hw_c := ((T.isPiecewiseC1_iff w).mp hw).1; have hw_ext := ((T.isPiecewiseC1_iff w).mp hw).2
  rw [hT.setIntegral_unitSquareOpen_eq_sum fun _ hm _ hn ↦
    integrableOn_partialDerivX_rect hT hw hm hn]
  have hline : ∀ (i : ℕ), i ≤ T.N → ∀ (n : ℕ), n < T.N →
      IntervalIntegrable (fun y ↦ w (T.x i, y)) volume (T.y n) (T.y (n + 1)) := fun i hi n hn ↦ by
    have hyn := hT.y_le_y (Nat.le_succ n) hn
    refine (hw_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hyn, Set.mem_Icc] at hy
    exact mem_unitSquareClosed_iff.mpr ⟨(hT.x_mem_Icc hi).1, (hT.x_mem_Icc hi).2,
      (hT.y_mem_Icc hn.le).1.trans hy.1, hy.2.trans (hT.y_mem_Icc hn).2⟩
  have hcell : ∀ m ∈ Finset.range T.N, ∀ n ∈ Finset.range T.N,
      (∫ p in T.rect m n, partialDerivX w p) =
        (∫ y in T.y n..T.y (n + 1), w (T.x (m + 1), y)) -
          ∫ y in T.y n..T.y (n + 1), w (T.x m, y) := fun m hm n hn ↦ by
    have hm' := Finset.mem_range.mp hm; have hn' := Finset.mem_range.mp hn
    rw [setIntegral_rect_partialDerivX_eq_sub hT hm' hn' (hw_ext m hm' n hn'),
      intervalIntegral.integral_sub (hline (m + 1) hm' n hn') (hline m hm'.le n hn')]
  rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hcell m hm n hn,
    Finset.sum_comm]
  have htel : ∀ n ∈ Finset.range T.N,
      (∑ m ∈ Finset.range T.N,
        ((∫ y in T.y n..T.y (n + 1), w (T.x (m + 1), y)) -
          ∫ y in T.y n..T.y (n + 1), w (T.x m, y))) =
        ∫ y in T.y n..T.y (n + 1), (w (1, y) - w (0, y)) := fun n hn ↦ by
    have hn' := Finset.mem_range.mp hn
    have h1 := hline T.N le_rfl n hn'; have h0 := hline 0 (Nat.zero_le _) n hn'
    rw [Finset.sum_range_sub (fun m ↦ ∫ y in T.y n..T.y (n + 1), w (T.x m, y))]
    rw [hxN] at h1; rw [hx0] at h0
    rw [hxN, hx0, ← intervalIntegral.integral_sub h1 h0]
  rw [Finset.sum_congr rfl htel]
  have hc1 : ContinuousOn (fun y ↦ w (1, y)) (Set.Icc (0 : ℝ) 1) :=
    hw_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy ↦ mem_unitSquareClosed_iff.mpr ⟨zero_le_one, le_rfl, hy.1, hy.2⟩
  have hc0 : ContinuousOn (fun y ↦ w (0, y)) (Set.Icc (0 : ℝ) 1) :=
    hw_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy ↦ mem_unitSquareClosed_iff.mpr ⟨le_rfl, zero_le_one, hy.1, hy.2⟩
  have hadj : ∀ k < T.N,
      IntervalIntegrable (fun y ↦ w (1, y) - w (0, y)) volume (T.y k) (T.y (k + 1)) := by
    intro k hk
    have hsub : Set.Icc (T.y k) (T.y (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hy ↦
      ⟨(hT.y_mem_Icc hk.le).1.trans hy.1, hy.2.trans (hT.y_mem_Icc hk).2⟩
    exact ((hc1.sub hc0).mono hsub).intervalIntegrable_of_Icc (hT.y_le_y (Nat.le_succ k) hk)
  rw [intervalIntegral.sum_integral_adjacent_intervals hadj, hy0, hyN]

/-- Global divergence identity in `y` with horizontal boundary traces for `T.IsPiecewiseC1`. -/
theorem setIntegral_unitSquareOpen_partialDerivY {T : TensorMesh} (hT : T.IsRegular)
    {w : ℝ × ℝ → ℝ} (hw : T.IsPiecewiseC1 w) :
    (∫ p in unitSquareOpen, partialDerivY w p) = ∫ x in (0 : ℝ)..1, (w (x, 1) - w (x, 0)) := by
  rw [← setIntegral_comp_swap unitSquareOpen (partialDerivY w), preimage_swap_unitSquareOpen]
  simp_rw [← partialDerivX_comp_swap w]
  simpa only [Function.comp_apply, Prod.swap_prod_mk] using
    setIntegral_unitSquareOpen_partialDerivX ((T.isRegular_swap_iff).mpr hT)
      (isPiecewiseC1_comp_swap hw)

/-- Global 2D integration by parts in `x` with explicit vertical boundary traces for `u, v`
satisfying `T.IsPiecewiseC1`. -/
theorem setIntegral_unitSquareOpen_partialDerivX_eq_sub {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    (∫ p in unitSquareOpen, partialDerivX u p * v p) =
      (∫ y in (0 : ℝ)..1, (u (1, y) * v (1, y) - u (0, y) * v (0, y))) -
        ∫ p in unitSquareOpen, u p * partialDerivX v p := by
  have hid := setIntegral_unitSquareOpen_partialDerivX hT (hu.mul hv)
  rw [setIntegral_unitSquareOpen_eq_add_of_openRect hT
      (fun _ hm _ hn ↦ integrableOn_partialDerivX_rect hT (hu.mul hv) hm hn)
      (fun _ hm _ hn ↦
        integrableOn_partialDerivX_mul_rect hT hu hv.continuousOn_unitSquareClosed hm hn)
      (fun _ hm _ hn ↦ by
        simpa only [mul_comm] using
          integrableOn_partialDerivX_mul_rect hT hv hu.continuousOn_unitSquareClosed hm hn)
      (fun _ hm _ hn _ hp ↦ partialDerivX_mul_of_hasC1ExtensionOn
        (hasC1ExtensionOn_cell hu hm hn) (hasC1ExtensionOn_cell hv hm hn) hp)] at hid
  simp only [Pi.mul_apply] at hid; linarith

/-- Global 2D integration by parts in `y` with explicit horizontal boundary traces for `u, v`
satisfying `T.IsPiecewiseC1`. -/
theorem setIntegral_unitSquareOpen_partialDerivY_eq_sub {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    (∫ p in unitSquareOpen, partialDerivY u p * v p) =
      (∫ x in (0 : ℝ)..1, (u (x, 1) * v (x, 1) - u (x, 0) * v (x, 0))) -
        ∫ p in unitSquareOpen, u p * partialDerivY v p := by
  have h := setIntegral_unitSquareOpen_partialDerivX_eq_sub ((T.isRegular_swap_iff).mpr hT)
    (isPiecewiseC1_comp_swap hu) (isPiecewiseC1_comp_swap hv)
  have h1 : (∫ p in unitSquareOpen, partialDerivX (u ∘ Prod.swap) p * (v ∘ Prod.swap) p) =
      ∫ p in unitSquareOpen, partialDerivY u p * v p := by
    simpa only [l2Inner_def, l2InnerOn_def, partialDerivX_comp_swap, Function.comp_apply] using
      l2Inner_comp_swap (partialDerivY u) v
  have h2 : (∫ p in unitSquareOpen, (u ∘ Prod.swap) p * partialDerivX (v ∘ Prod.swap) p) =
      ∫ p in unitSquareOpen, u p * partialDerivY v p := by
    simpa only [l2Inner_def, l2InnerOn_def, partialDerivX_comp_swap, Function.comp_apply] using
      l2Inner_comp_swap u (partialDerivY v)
  rw [h1, h2] at h; simpa only [Function.comp_apply, Prod.swap_prod_mk] using h

/-- Zero-boundary integration by parts in `x` when `u` or `v` vanishes on `unitSquareBoundary`. -/
theorem l2Inner_partialDerivX_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    l2Inner (partialDerivX u) v = -l2Inner u (partialDerivX v) := by
  rw [l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def,
    setIntegral_unitSquareOpen_partialDerivX_eq_sub hT hu hv]
  have hbd : (∫ y in (0 : ℝ)..1, (u (1, y) * v (1, y) - u (0, y) * v (0, y))) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hy
      have h1 := mk_one_left_mem_unitSquareBoundary hy.1 hy.2
      have h0 := mk_zero_left_mem_unitSquareBoundary hy.1 hy.2
      rcases hbc with hu0 | hv0
      · simp [(vanishesOnBoundary_iff u).mp hu0 _ h1, (vanishesOnBoundary_iff u).mp hu0 _ h0]
      · simp [(vanishesOnBoundary_iff v).mp hv0 _ h1, (vanishesOnBoundary_iff v).mp hv0 _ h0]]
    simp
  rw [hbd, zero_sub]

/-- Zero-boundary integration by parts in `y` when `u` or `v` vanishes on `unitSquareBoundary`. -/
theorem l2Inner_partialDerivY_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    l2Inner (partialDerivY u) v = -l2Inner u (partialDerivY v) := by
  have h := l2Inner_partialDerivX_eq_neg ((T.isRegular_swap_iff).mpr hT)
    (isPiecewiseC1_comp_swap hu) (isPiecewiseC1_comp_swap hv)
    (hbc.imp vanishesOnBoundary_comp_swap vanishesOnBoundary_comp_swap)
  rwa [show partialDerivX (u ∘ Prod.swap) = partialDerivY u ∘ Prod.swap from
      funext (partialDerivX_comp_swap u),
    show partialDerivX (v ∘ Prod.swap) = partialDerivY v ∘ Prod.swap from
      funext (partialDerivX_comp_swap v),
    l2Inner_comp_swap, l2Inner_comp_swap] at h

/-- Discrete Green first identity: for `u ∈ C^2(ℝ × ℝ)` and piecewise-`C^1` `v` vanishing on
`unitSquareBoundary`, `(-Δu, v)_{L^2((0, 1)²)} = (∇u, ∇v)_{L^2((0, 1)²)}`. -/
theorem l2Inner_neg_laplacian2D_eq_gradInner {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : T.IsPiecewiseC1 v)
    (hv_bc : VanishesOnBoundary v) :
    l2Inner (fun p ↦ -laplacian2D u p) v = gradInner u v := by
  have hdx := contDiff_partialDerivX (m := 1) hu; have hdy := contDiff_partialDerivY (m := 1) hu
  have hv_c := hv.continuousOn_unitSquareClosed
  have hintX : IntegrableOn (fun p ↦ partialDerivX (partialDerivX u) p * v p) unitSquareOpen :=
    intOpen_of_cont ((contDiff_partialDerivX (m := 0) hdx).continuous.continuousOn.mul hv_c)
  have hintY : IntegrableOn (fun p ↦ partialDerivY (partialDerivY u) p * v p) unitSquareOpen :=
    intOpen_of_cont ((contDiff_partialDerivY (m := 0) hdy).continuous.continuousOn.mul hv_c)
  have hsplit : l2Inner (fun p ↦ -laplacian2D u p) v =
      -(l2Inner (partialDerivX (partialDerivX u)) v +
        l2Inner (partialDerivY (partialDerivY u)) v) := by
    rw [← l2Inner_add_left hintX hintY, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def,
      ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [laplacian2D_eq_partialDeriv]; ring)
  rw [hsplit, l2Inner_partialDerivX_eq_neg hT (.of_contDiff hdx) hv (Or.inr hv_bc),
    l2Inner_partialDerivY_eq_neg hT (.of_contDiff hdy) hv (Or.inr hv_bc),
    gradInner_def, gradInnerOn_def, ← l2Inner_def, ← l2Inner_def]; ring

/-- Discrete Green identity for singularly perturbed reaction–diffusion operators:
`(-ε Δu + μ u, v)_{L^2((0, 1)²)} = ε (∇u, ∇v)_{L^2((0, 1)²)} + μ (u, v)_{L^2((0, 1)²)}`. -/
theorem l2Inner_reactionDiffusion_eq {T : TensorMesh} (hT : T.IsRegular) (ε μ : ℝ)
    {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : T.IsPiecewiseC1 v)
    (hv_bc : VanishesOnBoundary v) :
    l2Inner (fun p ↦ -ε * laplacian2D u p + μ * u p) v =
      ε * gradInner u v + μ * l2Inner u v := by
  have hlap : Continuous (laplacian2D u) := by
    rw [funext (laplacian2D_eq_partialDeriv u)]
    exact (contDiff_partialDerivX (m := 0) (contDiff_partialDerivX (m := 1) hu)).continuous.add
      (contDiff_partialDerivY (m := 0) (contDiff_partialDerivY (m := 1) hu)).continuous
  have hv_c := hv.continuousOn_unitSquareClosed
  have h1 : IntegrableOn (fun p ↦ ε * -laplacian2D u p * v p) unitSquareOpen :=
    intOpen_of_cont ((continuousOn_const.mul hlap.continuousOn.neg).mul hv_c)
  have h2 : IntegrableOn (fun p ↦ μ * u p * v p) unitSquareOpen :=
    intOpen_of_cont ((continuousOn_const.mul hu.continuous.continuousOn).mul hv_c)
  have heq : (fun p ↦ -ε * laplacian2D u p + μ * u p) =
      fun p ↦ ε * (-laplacian2D u p) + μ * u p := funext fun _ ↦ by ring
  rw [heq, l2Inner_add_left h1 h2, l2Inner_def, l2InnerOn_const_mul_left, ← l2Inner_def,
    l2Inner_def (fun p ↦ μ * u p), l2InnerOn_const_mul_left, ← l2Inner_def,
    l2Inner_neg_laplacian2D_eq_gradInner hT hu hv hv_bc]

private lemma l2Inner_mul_partialDerivX_2d_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {b₁ u v : ℝ × ℝ → ℝ} (hb₁ : ContDiff ℝ 1 b₁) (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    l2Inner (fun p ↦ b₁ p * partialDerivX u p) v =
      -(l2Inner u (fun p ↦ b₁ p * partialDerivX v p) +
        l2Inner (fun p ↦ partialDerivX b₁ p * u p) v) := by
  have hu_c := hu.continuousOn_unitSquareClosed; have hv_c := hv.continuousOn_unitSquareClosed
  have hbv : T.IsPiecewiseC1 (b₁ * v) := (TensorMesh.IsPiecewiseC1.of_contDiff hb₁).mul hv
  have hrew : l2Inner (fun p ↦ b₁ p * partialDerivX u p) v =
      l2Inner (partialDerivX u) (b₁ * v) := by
    rw [l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [hrew, l2Inner_partialDerivX_eq_neg hT hu hbv (hbc.imp id fun hv0 ↦ hv0.mul_right)]
  congr 1
  rw [l2Inner_def, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def, l2InnerOn_def]
  exact setIntegral_unitSquareOpen_eq_add_of_openRect hT
    (fun m hm n hn ↦ by
      simpa only [mul_comm] using integrableOn_partialDerivX_mul_rect hT hbv hu_c hm hn)
    (fun m hm n hn ↦ by
      simpa only [Pi.mul_apply,
        show ∀ p, partialDerivX v p * (u p * b₁ p) = u p * (b₁ p * partialDerivX v p)
        from fun _ ↦ by ring] using
        integrableOn_partialDerivX_mul_rect hT hv (hu_c.mul hb₁.continuous.continuousOn) hm hn)
    (fun m hm n hn ↦
      ((((contDiff_partialDerivX (m := 0) hb₁).continuous.continuousOn.mul hu_c).mul hv_c).mono
        (hT.rect_subset_unitSquareClosed hm hn)).integrableOn_compact (T.isCompact_rect m n))
    (fun m hm n hn p hp ↦ by
      change u p * partialDerivX (fun q ↦ b₁ q * v q) p = _
      rw [partialDerivX_mul_of_hasC1ExtensionOn (HasC1ExtensionOn.of_contDiff hb₁)
        (hasC1ExtensionOn_cell hv hm hn) hp]; ring)

private lemma l2Inner_mul_partialDerivY_2d_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {b₂ u v : ℝ × ℝ → ℝ} (hb₂ : ContDiff ℝ 1 b₂) (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    l2Inner (fun p ↦ b₂ p * partialDerivY u p) v =
      -(l2Inner u (fun p ↦ b₂ p * partialDerivY v p) +
        l2Inner (fun p ↦ partialDerivY b₂ p * u p) v) := by
  have hb₂' : ContDiff ℝ 1 (b₂ ∘ Prod.swap) :=
    hb₂.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have h := l2Inner_mul_partialDerivX_2d_eq_neg ((T.isRegular_swap_iff).mpr hT) hb₂'
    (isPiecewiseC1_comp_swap hu) (isPiecewiseC1_comp_swap hv)
    (hbc.imp vanishesOnBoundary_comp_swap vanishesOnBoundary_comp_swap)
  rwa [show (fun p ↦ (b₂ ∘ Prod.swap) p * partialDerivX (u ∘ Prod.swap) p) =
      (fun p ↦ b₂ p * partialDerivY u p) ∘ Prod.swap from funext fun _ ↦ rfl,
    show (fun p ↦ (b₂ ∘ Prod.swap) p * partialDerivX (v ∘ Prod.swap) p) =
      (fun p ↦ b₂ p * partialDerivY v p) ∘ Prod.swap from funext fun _ ↦ rfl,
    show (fun p ↦ partialDerivX (b₂ ∘ Prod.swap) p * (u ∘ Prod.swap) p) =
      (fun p ↦ partialDerivY b₂ p * u p) ∘ Prod.swap from funext fun _ ↦ rfl,
    l2Inner_comp_swap, l2Inner_comp_swap, l2Inner_comp_swap] at h

private lemma integrableOn_convection_parts {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ 1 b) {w₁ w₂ : ℝ × ℝ → ℝ}
    (hw₁ : T.IsPiecewiseC1 w₁) (hw₂ : ContinuousOn w₂ unitSquareClosed) :
    IntegrableOn (fun p ↦ (b p).1 * partialDerivX w₁ p * w₂ p) unitSquareOpen ∧
      IntegrableOn (fun p ↦ (b p).2 * partialDerivY w₁ p * w₂ p) unitSquareOpen := by
  have hb₁ : ContinuousOn (fun q ↦ (b q).1) unitSquareClosed :=
    (contDiff_fst.comp hb).continuous.continuousOn
  have hb₂ : ContinuousOn (fun q ↦ (b q).2) unitSquareClosed :=
    (contDiff_snd.comp hb).continuous.continuousOn
  refine ⟨integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦ ?_,
    integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦ ?_⟩
  · exact (integrableOn_partialDerivX_mul_rect hT hw₁ (hb₁.mul hw₂) hm hn).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring) (T.measurableSet_rect _ _)
  · exact (integrableOn_partialDerivY_mul_rect hT hw₁ (hb₂.mul hw₂) hm hn).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring) (T.measurableSet_rect _ _)

/-- Convective integration by parts on `unitSquareOpen`: for `b ∈ C^1(ℝ × ℝ, ℝ × ℝ)` and
piecewise-`C^1` `u, v` with `u` or `v` vanishing on `unitSquareBoundary`,
`(b · ∇u, v)_{L^2} = -(u, (∇ · b) v + b · ∇v)_{L^2}`. -/
theorem l2Inner_convectionTerm_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ 1 b) {u v : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    l2Inner (convectionTerm b u) v =
      -l2Inner u (fun p ↦ div2D b p * v p + convectionTerm b v p) := by
  have hb₁ : ContDiff ℝ 1 (fun q ↦ (b q).1) := contDiff_fst.comp hb
  have hb₂ : ContDiff ℝ 1 (fun q ↦ (b q).2) := contDiff_snd.comp hb
  have hu_c := hu.continuousOn_unitSquareClosed; have hv_c := hv.continuousOn_unitSquareClosed
  obtain ⟨hXuv, hYuv⟩ := integrableOn_convection_parts hT hb hu hv_c
  obtain ⟨hXvu, hYvu⟩ := integrableOn_convection_parts hT hb hv hu_c
  have hd1 : IntegrableOn
      (fun p ↦ partialDerivX (fun q ↦ (b q).1) p * u p * v p) unitSquareOpen := intOpen_of_cont
    (((contDiff_partialDerivX (m := 0) hb₁).continuous.continuousOn.mul hu_c).mul hv_c)
  have hd2 : IntegrableOn
      (fun p ↦ partialDerivY (fun q ↦ (b q).2) p * u p * v p) unitSquareOpen := intOpen_of_cont
    (((contDiff_partialDerivY (m := 0) hb₂).continuous.continuousOn.mul hu_c).mul hv_c)
  have hdiv_int : IntegrableOn (fun p ↦ u p * (div2D b p * v p)) unitSquareOpen :=
    (hd1.add hd2).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [div2D_def]; ring)
      measurableSet_unitSquareOpen
  have hx' : IntegrableOn (fun p ↦ u p * ((b p).1 * partialDerivX v p)) unitSquareOpen :=
    hXvu.congr_fun (fun _ _ ↦ by ring) measurableSet_unitSquareOpen
  have hy' : IntegrableOn (fun p ↦ u p * ((b p).2 * partialDerivY v p)) unitSquareOpen :=
    hYvu.congr_fun (fun _ _ ↦ by ring) measurableSet_unitSquareOpen
  have hconv_int : IntegrableOn (fun p ↦ u p * convectionTerm b v p) unitSquareOpen :=
    (hx'.add hy').congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [convectionTerm_def]; ring)
      measurableSet_unitSquareOpen
  have hlhs : l2Inner (convectionTerm b u) v =
      l2Inner (fun p ↦ (b p).1 * partialDerivX u p) v +
        l2Inner (fun p ↦ (b p).2 * partialDerivY u p) v := by
    rw [← l2Inner_add_left hXuv hYuv]; rfl
  have hrhs1 : l2Inner u (convectionTerm b v) =
      l2Inner u (fun p ↦ (b p).1 * partialDerivX v p) +
        l2Inner u (fun p ↦ (b p).2 * partialDerivY v p) := by
    rw [← l2Inner_add_right hx' hy']; rfl
  have hrhs2 : l2Inner u (fun p ↦ div2D b p * v p) =
      l2Inner (fun p ↦ partialDerivX (fun q ↦ (b q).1) p * u p) v +
        l2Inner (fun p ↦ partialDerivY (fun q ↦ (b q).2) p * u p) v := by
    rw [← l2Inner_add_left hd1 hd2, l2Inner_def, l2Inner_def, l2InnerOn_def, l2InnerOn_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [div2D_def]; ring)
  rw [hlhs, l2Inner_mul_partialDerivX_2d_eq_neg hT hb₁ hu hv hbc,
    l2Inner_mul_partialDerivY_2d_eq_neg hT hb₂ hu hv hbc,
    l2Inner_add_right hdiv_int hconv_int, hrhs1, hrhs2]; ring

/-- Convective skew-symmetry identity: for `b ∈ C^1(ℝ × ℝ, ℝ × ℝ)` and piecewise-`C^1` `v`
vanishing on `unitSquareBoundary`,
`(b · ∇v, v)_{L^2((0, 1)²)} = -(1 / 2) ∫_{(0, 1)²} (∇ · b)(p) v(p)^2 dp`. -/
theorem l2Inner_convectionTerm_self_eq {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ × ℝ → ℝ × ℝ} (hb : ContDiff ℝ 1 b) {v : ℝ × ℝ → ℝ}
    (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2Inner (convectionTerm b v) v =
      -(1 / 2 : ℝ) * ∫ p in unitSquareOpen, div2D b p * (v p) ^ 2 := by
  have hv_c := hv.continuousOn_unitSquareClosed
  have hdiv_cont : Continuous (div2D b) := by
    rw [funext (div2D_def b)]
    exact (contDiff_partialDerivX (m := 0) (contDiff_fst.comp hb)).continuous.add
      (contDiff_partialDerivY (m := 0) (contDiff_snd.comp hb)).continuous
  have hdiv_int : IntegrableOn (fun p ↦ v p * (div2D b p * v p)) unitSquareOpen :=
    intOpen_of_cont (hv_c.mul (hdiv_cont.continuousOn.mul hv_c))
  obtain ⟨hX, hY⟩ := integrableOn_convection_parts hT hb hv hv_c
  have hconv_int : IntegrableOn (fun p ↦ v p * convectionTerm b v p) unitSquareOpen :=
    (hX.add hY).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; rw [convectionTerm_def]; ring)
      measurableSet_unitSquareOpen
  have h := l2Inner_convectionTerm_eq_neg hT hb hv hv (Or.inl hv_bc)
  rw [l2Inner_add_right hdiv_int hconv_int, l2Inner_def v (convectionTerm b v), l2InnerOn_comm,
    ← l2Inner_def, l2Inner_def v, l2InnerOn_def,
    integral_congr_ae (g := fun p ↦ div2D b p * (v p) ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)] at h
  linarith

/-- One-dimensional horizontal advection integration by parts on `unitSquareOpen` for `b : ℝ → ℝ`
of class `C^1` and piecewise-`C^1` `u, v` with `u` or `v` vanishing on `unitSquareBoundary`. -/
theorem setIntegral_unitSquareOpen_mul_partialDerivX_eq_neg {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) {u v : ℝ × ℝ → ℝ}
    (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v)
    (hbc : VanishesOnBoundary u ∨ VanishesOnBoundary v) :
    (∫ p in unitSquareOpen, b p.1 * partialDerivX u p * v p) =
      -∫ p in unitSquareOpen, u p * (deriv b p.1 * v p + b p.1 * partialDerivX v p) := by
  let B : ℝ × ℝ → ℝ × ℝ := fun p ↦ (b p.1, 0)
  have hB : ContDiff ℝ 1 B := (hb.comp contDiff_fst).prodMk contDiff_const
  have h := l2Inner_convectionTerm_eq_neg hT hB hu hv hbc
  have hconv : ∀ w : ℝ × ℝ → ℝ, convectionTerm B w = fun p ↦ b p.1 * partialDerivX w p :=
    fun w ↦ funext fun p ↦ by simp [convectionTerm_def, B]
  have hdiv : div2D B = fun p ↦ deriv b p.1 :=
    funext fun p ↦ by simp [div2D_def, partialDerivX_def, partialDerivY_def, B]
  simpa only [l2Inner_def, l2InnerOn_def, hconv, hdiv] using h

/-- One-dimensional horizontal advection self-pairing identity on `unitSquareOpen` for `b : ℝ → ℝ`
of class `C^1` and piecewise-`C^1` `v` vanishing on `unitSquareBoundary`. -/
theorem setIntegral_unitSquareOpen_mul_partialDerivX_self_eq {T : TensorMesh} (hT : T.IsRegular)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) {v : ℝ × ℝ → ℝ}
    (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    (∫ p in unitSquareOpen, b p.1 * partialDerivX v p * v p) =
      -(1 / 2 : ℝ) * ∫ p in unitSquareOpen, deriv b p.1 * (v p) ^ 2 := by
  let B : ℝ × ℝ → ℝ × ℝ := fun p ↦ (b p.1, 0)
  have hB : ContDiff ℝ 1 B := (hb.comp contDiff_fst).prodMk contDiff_const
  have h := l2Inner_convectionTerm_self_eq hT hB hv hv_bc
  have hconv : convectionTerm B v = fun p ↦ b p.1 * partialDerivX v p :=
    funext fun p ↦ by simp [convectionTerm_def, B]
  have hdiv : div2D B = fun p ↦ deriv b p.1 :=
    funext fun p ↦ by simp [div2D_def, partialDerivX_def, partialDerivY_def, B]
  simpa only [l2Inner_def, l2InnerOn_def, hconv, hdiv] using h

end PiecewiseIBP

/-! ### 2. Weak Derivative Identification and Conforming $H_0^1(\Omega)$ Embedding -/

section WeakDerivAndW1p0

/-- The open planar unit square `(0, 1)²` in `EuclideanSpace ℝ (Fin 2)` as an `Opens`. -/
def unitSquareOpenBox : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox ![(0 : ℝ), 0] ![(1 : ℝ), 1]

theorem unitSquareOpenBox_def :
    unitSquareOpenBox = FiniteElement.openBox ![(0 : ℝ), 0] ![(1 : ℝ), 1] := rfl

@[simp, grind =] theorem coe_unitSquareOpenBox :
    (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) = ofEuc2 ⁻¹' unitSquareOpen := by
  rw [unitSquareOpenBox_def, preimage_ofEuc2_unitSquareOpen]

@[simp, grind =] theorem mem_unitSquareOpenBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareOpenBox ↔ ofEuc2 x ∈ unitSquareOpen := by
  rw [← SetLike.mem_coe, coe_unitSquareOpenBox, Set.mem_preimage]

/-- `unitSquareOpenBox` is metrically bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_unitSquareOpenBox :
    Bornology.IsBounded (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitSquareOpenBox_def]; exact FiniteElement.isBounded_openBox _ _

/-- `unitSquareOpenBox` is nonempty. -/
theorem nonempty_unitSquareOpenBox :
    (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [unitSquareOpenBox_def]; exact FiniteElement.nonempty_openBox (by simp [Fin.forall_fin_two])

private def ofEuc2Homeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
  { toFun := ofEuc2, invFun := toEuc2, left_inv := toEuc2_ofEuc2, right_inv := ofEuc2_toEuc2
    continuous_toFun := continuous_ofEuc2, continuous_invFun := continuous_toEuc2 }

private def ofEuc2MeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  { toEquiv := ofEuc2Homeomorph.toEquiv, measurable_toFun := continuous_ofEuc2.measurable
    measurable_invFun := continuous_toEuc2.measurable }

private def toEuc2CLM : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := toEuc2, map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> rfl }

/-- The topological closure of `unitSquareOpenBox` is `ofEuc2 ⁻¹' unitSquareClosed`. -/
theorem closure_unitSquareOpenBox :
    closure (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) = ofEuc2 ⁻¹' unitSquareClosed := by
  rw [coe_unitSquareOpenBox]
  change closure (ofEuc2Homeomorph ⁻¹' unitSquareOpen) = ofEuc2Homeomorph ⁻¹' unitSquareClosed
  rw [← ofEuc2Homeomorph.preimage_closure, closure_unitSquareOpen]

/-- The topological frontier of `unitSquareOpenBox` is `ofEuc2 ⁻¹' unitSquareBoundary`. -/
theorem frontier_unitSquareOpenBox :
    frontier (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) =
      ofEuc2 ⁻¹' unitSquareBoundary := by
  rw [frontier, closure_unitSquareOpenBox, unitSquareOpenBox.isOpen.interior_eq,
    coe_unitSquareOpenBox, ← Set.preimage_sdiff, ← unitSquareBoundary_def]

private lemma measurePreserving_ofEuc2_restrict :
    MeasurePreserving ofEuc2
      (volume.restrict (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict unitSquareOpen) := by
  rw [coe_unitSquareOpenBox]
  exact measurePreserving_ofEuc2.restrict_preimage measurableSet_unitSquareOpen

private lemma setIntegral_unitSquareOpenBox_comp_ofEuc2 (F : ℝ × ℝ → ℝ) :
    (∫ x in (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))), F (ofEuc2 x) ∂volume) =
      ∫ p in unitSquareOpen, F p := by
  rw [coe_unitSquareOpenBox]
  exact measurePreserving_ofEuc2.setIntegral_preimage_emb
    ofEuc2MeasurableEquiv.measurableEmbedding F unitSquareOpen

private lemma integrableOn_unitSquareOpenBox_comp_ofEuc2 {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F unitSquareOpen volume) :
    IntegrableOn (F ∘ ofEuc2) (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  rw [coe_unitSquareOpenBox]
  exact (measurePreserving_ofEuc2.integrableOn_comp_preimage
    ofEuc2MeasurableEquiv.measurableEmbedding).mpr hF

private lemma norm_toEuc2_sq (p : ℝ × ℝ) : ‖toEuc2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, toEuc2_apply_zero, toEuc2_apply_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma inner_toEuc2_basisFun_zero (p : ℝ × ℝ) :
    innerSL ℝ (toEuc2 p) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = p.1 := by
  rw [innerSL_apply_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma inner_toEuc2_basisFun_one (p : ℝ × ℝ) :
    innerSL ℝ (toEuc2 p) ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = p.2 := by
  rw [innerSL_apply_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma testFunction_comp_toEuc2_props (φ : 𝓓(unitSquareOpenBox, ℝ)) :
    ContDiff ℝ 1 (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) ∧
      VanishesOnBoundary (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) =
          partialDerivX (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) (ofEuc2 x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) =
          partialDerivY (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) (ofEuc2 x)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdiff : ContDiff ℝ 1 (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) :=
    (φ.contDiff.of_le (by simp)).comp toEuc2CLM.contDiff
  have hbc : VanishesOnBoundary (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) := by
    rw [vanishesOnBoundary_iff]; intro p hp
    have hp_not : p ∉ unitSquareOpen := (mem_unitSquareBoundary_iff.mp hp).2
    by_contra hne
    have hts : toEuc2 p ∈ (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) :=
      φ.tsupport_subset (subset_tsupport _ hne)
    rw [coe_unitSquareOpenBox, Set.mem_preimage, ofEuc2_toEuc2] at hts; exact hp_not hts
  refine ⟨hdiff, hbc, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdφ : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hx_eq : toEuc2 ((ofEuc2 x).1, (ofEuc2 x).2) = x := by rw [Prod.mk.eta, toEuc2_ofEuc2]
    have hcurve : HasDerivAt (fun s : ℝ ↦ toEuc2 (s, (ofEuc2 x).2)) (b.toBasis 0) (ofEuc2 x).1 := by
      have hfn : (fun s : ℝ ↦ toEuc2 (s, (ofEuc2 x).2)) =
          fun s ↦ toEuc2 (0, (ofEuc2 x).2) + s • b.toBasis 0 := by
        ext s j; fin_cases j <;> simp [b, EuclideanSpace.basisFun_apply]
      rw [hfn]
      simpa using ((hasDerivAt_id (ofEuc2 x).1).smul_const (b.toBasis 0)).const_add
        (toEuc2 (0, (ofEuc2 x).2))
    have hdφ' : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        (toEuc2 ((ofEuc2 x).1, (ofEuc2 x).2)) := hx_eq.symm ▸ hdφ.hasFDerivAt
    rw [hdφ.lineDeriv_eq_fderiv, partialDerivX_def]
    exact (hdφ'.comp_hasDerivAt (ofEuc2 x).1 hcurve).deriv.symm
  · have hdφ : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hx_eq : toEuc2 ((ofEuc2 x).1, (ofEuc2 x).2) = x := by rw [Prod.mk.eta, toEuc2_ofEuc2]
    have hcurve : HasDerivAt (fun t : ℝ ↦ toEuc2 ((ofEuc2 x).1, t)) (b.toBasis 1) (ofEuc2 x).2 := by
      have hfn : (fun t : ℝ ↦ toEuc2 ((ofEuc2 x).1, t)) =
          fun t ↦ toEuc2 ((ofEuc2 x).1, 0) + t • b.toBasis 1 := by
        ext t j; fin_cases j <;> simp [b, EuclideanSpace.basisFun_apply]
      rw [hfn]
      simpa using ((hasDerivAt_id (ofEuc2 x).2).smul_const (b.toBasis 1)).const_add
        (toEuc2 ((ofEuc2 x).1, 0))
    have hdφ' : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        (toEuc2 ((ofEuc2 x).1, (ofEuc2 x).2)) := hx_eq.symm ▸ hdφ.hasFDerivAt
    rw [hdφ.lineDeriv_eq_fderiv, partialDerivY_def]
    exact (hdφ'.comp_hasDerivAt (ofEuc2 x).2 hcurve).deriv.symm

/-- Every function `v` continuous on `unitSquareClosed` pulls back via `ofEuc2` to `L^2` on
`unitSquareOpenBox`. -/
theorem memLp_comp_ofEuc2_of_continuousOn {v : ℝ × ℝ → ℝ} (hv : ContinuousOn v unitSquareClosed) :
    MemLp (v ∘ ofEuc2) 2 (volume.restrict unitSquareOpenBox) := by
  have hcont : ContinuousOn (v ∘ ofEuc2) (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))) :=
    hv.comp continuous_ofEuc2.continuousOn fun x hx ↦
      unitSquareOpen_subset_unitSquareClosed (by rwa [coe_unitSquareOpenBox] at hx)
  rw [memLp_two_iff_integrable_sq_norm
    (hcont.aestronglyMeasurable unitSquareOpenBox.isOpen.measurableSet)]
  simp_rw [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  exact integrableOn_unitSquareOpenBox_comp_ofEuc2 (F := fun p ↦ v p ^ 2)
    (intOpen_of_cont (hv.pow 2))

/-- For any piecewise-`C^1` function `v` on a regular tensor-product mesh `T`, its coordinate
gradient `fun x ↦ toEuc2 (grad2D v (ofEuc2 x))` belongs to `L^2` on `unitSquareOpenBox`. -/
theorem TensorMesh.IsPiecewiseC1.memLp_grad2D_comp_ofEuc2 {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    MemLp (fun x ↦ toEuc2 (grad2D v (ofEuc2 x))) 2 (volume.restrict unitSquareOpenBox) := by
  have hx1 := integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦
    integrableOn_partialDerivX_rect hT hv hm hn
  have hy1 := integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦
    integrableOn_partialDerivY_rect hT hv hm hn
  have hgrad_prod : MemLp (fun p ↦ toEuc2 (grad2D v p)) 2 (volume.restrict unitSquareOpen) := by
    simp_rw [grad2D_def]
    rw [memLp_two_iff_integrable_sq_norm
      (continuous_toEuc2.comp_aestronglyMeasurable
        (hx1.aestronglyMeasurable.prodMk hy1.aestronglyMeasurable))]
    simp_rw [norm_toEuc2_sq]
    exact (hv.integrableOn_partialDerivX_sq_unitSquareOpen hT).add
      (hv.integrableOn_partialDerivY_sq_unitSquareOpen hT)
  exact hgrad_prod.comp_measurePreserving measurePreserving_ofEuc2_restrict

private lemma hasWeakLineDerivOn_coord_aux {v : ℝ × ℝ → ℝ}
    (hv_loc : LocallyIntegrableOn (v ∘ ofEuc2) unitSquareOpenBox volume)
    (d : EuclideanSpace ℝ (Fin 2)) (D : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (hD_int : IntegrableOn (D v) unitSquareOpen volume)
    (hinner : ∀ x, innerSL ℝ (toEuc2 (grad2D v (ofEuc2 x))) d = D v (ofEuc2 x))
    (hibp : ∀ φ : 𝓓(unitSquareOpenBox, ℝ),
      (∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x d =
        D (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) (ofEuc2 x)) ∧
      l2Inner (D (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p))) v =
        -l2Inner (fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)) (D v)) :
    TauCeti.HasWeakLineDerivOn volume unitSquareOpenBox (v ∘ ofEuc2)
      (fun x ↦ innerSL ℝ (toEuc2 (grad2D v (ofEuc2 x))) d) d := by
  have hg_int : IntegrableOn (fun x ↦ innerSL ℝ (toEuc2 (grad2D v (ofEuc2 x))) d)
      unitSquareOpenBox volume := by
    rw [show (fun x ↦ innerSL ℝ (toEuc2 (grad2D v (ofEuc2 x))) d) = (D v) ∘ ofEuc2 from
      funext hinner]
    exact integrableOn_unitSquareOpenBox_comp_ofEuc2 hD_int
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
    ⟨inferInstance, hv_loc, fun _ _ ↦ ⟨unitSquareOpenBox, self_mem_nhdsWithin, hg_int⟩, fun φ ↦ ?_⟩
  obtain ⟨hld, hid⟩ := hibp φ
  let ψ : ℝ × ℝ → ℝ := fun p ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (toEuc2 p)
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul,
    setIntegral_congr_fun unitSquareOpenBox.isOpen.measurableSet
      (g := fun x ↦ (fun p ↦ D ψ p * v p) (ofEuc2 x))
      (fun x _ ↦ by dsimp only [Function.comp_apply, ψ]; rw [smul_eq_mul, hld x]),
    setIntegral_unitSquareOpenBox_comp_ofEuc2 (fun p ↦ D ψ p * v p),
    setIntegral_congr_fun unitSquareOpenBox.isOpen.measurableSet
      (g := fun x ↦ (fun p ↦ ψ p * D v p) (ofEuc2 x))
      (fun x _ ↦ by dsimp only [ψ]; rw [smul_eq_mul, hinner x, toEuc2_ofEuc2]),
    setIntegral_unitSquareOpenBox_comp_ofEuc2 (fun p ↦ ψ p * D v p)]
  simpa only [l2Inner_def, l2InnerOn_def, ψ] using hid

/-- Weak Fréchet derivative identification on `unitSquareOpenBox`: for any regular tensor-product
mesh `T` and `hv : T.IsPiecewiseC1 v`, `v ∘ ofEuc2` has weak Fréchet derivative on
`unitSquareOpenBox` represented via Riesz duality by `fun x ↦ toEuc2 (grad2D v (ofEuc2 x))`. -/
theorem hasWeakFDerivOn_piecewiseC1 {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    TauCeti.HasWeakFDerivOn volume unitSquareOpenBox (v ∘ ofEuc2)
      (fun x ↦ innerSL ℝ (toEuc2 (grad2D v (ofEuc2 x)))) := by
  have hv_int := integrableOn_unitSquareOpenBox_comp_ofEuc2
    (intOpen_of_cont hv.continuousOn_unitSquareClosed)
  have hv_loc : LocallyIntegrableOn (v ∘ ofEuc2) unitSquareOpenBox volume :=
    fun _ _ ↦ ⟨unitSquareOpenBox, self_mem_nhdsWithin, hv_int⟩
  refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.hasWeakFDerivOn_of_forall hv_loc fun i ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact hasWeakLineDerivOn_coord_aux hv_loc _ partialDerivX
      (integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦
        integrableOn_partialDerivX_rect hT hv hm hn)
      (fun x ↦ by rw [inner_toEuc2_basisFun_zero, grad2D_def])
      (fun φ ↦ by
        obtain ⟨hdiff, hbc, hld0, _⟩ := testFunction_comp_toEuc2_props φ
        exact ⟨hld0, l2Inner_partialDerivX_eq_neg hT (.of_contDiff hdiff) hv (Or.inl hbc)⟩)
  · exact hasWeakLineDerivOn_coord_aux hv_loc _ partialDerivY
      (integrableOn_unitSquareOpen_of_cells hT fun _ hm _ hn ↦
        integrableOn_partialDerivY_rect hT hv hm hn)
      (fun x ↦ by rw [inner_toEuc2_basisFun_one, grad2D_def])
      (fun φ ↦ by
        obtain ⟨hdiff, hbc, _, hld1⟩ := testFunction_comp_toEuc2_props φ
        exact ⟨hld1, l2Inner_partialDerivY_eq_neg hT (.of_contDiff hdiff) hv (Or.inl hbc)⟩)

/-- Conforming $W^{1,2}((0, 1)^2)$ element constructed from any `v` satisfying `T.IsPiecewiseC1 v`
on a regular tensor-product mesh `T`. -/
def piecewiseC1ToW1p {T : TensorMesh} (hT : T.IsRegular) {v : ℝ × ℝ → ℝ}
    (hv : T.IsPiecewiseC1 v) : TauCeti.W1p volume unitSquareOpenBox 2 :=
  TauCeti.W1p.mk
    ((memLp_comp_ofEuc2_of_continuousOn hv.continuousOn_unitSquareClosed).toLp (v ∘ ofEuc2))
    ((hv.memLp_grad2D_comp_ofEuc2 hT).toLp (fun x ↦ toEuc2 (grad2D v (ofEuc2 x))))
    (by
      refine ((hasWeakFDerivOn_piecewiseC1 hT hv).congr_ae
        (memLp_comp_ofEuc2_of_continuousOn
          hv.continuousOn_unitSquareClosed).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(hv.memLp_grad2D_comp_ofEuc2 hT).coeFn_toLp] with x hx; rw [hx])

/-- `W1p.value (piecewiseC1ToW1p hT hv)` agrees almost everywhere on `unitSquareOpenBox` with
`v ∘ ofEuc2`. -/
theorem value_piecewiseC1ToW1p_ae {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    TauCeti.W1p.value (piecewiseC1ToW1p hT hv) =ᵐ[volume.restrict unitSquareOpenBox]
      v ∘ ofEuc2 := by
  rw [piecewiseC1ToW1p, TauCeti.W1p.value_mk]
  exact (memLp_comp_ofEuc2_of_continuousOn hv.continuousOn_unitSquareClosed).coeFn_toLp

/-- `W1p.gradient (piecewiseC1ToW1p hT hv)` agrees almost everywhere on `unitSquareOpenBox` with
`fun x ↦ toEuc2 (grad2D v (ofEuc2 x))`. -/
theorem gradient_piecewiseC1ToW1p_ae {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    TauCeti.W1p.gradient (piecewiseC1ToW1p hT hv) =ᵐ[volume.restrict unitSquareOpenBox]
      fun x ↦ toEuc2 (grad2D v (ofEuc2 x)) := by
  rw [piecewiseC1ToW1p, TauCeti.W1p.gradient_mk]
  exact (hv.memLp_grad2D_comp_ofEuc2 hT).coeFn_toLp

/-- Coordinate integral of the weak gradient of `piecewiseC1ToW1p hT hv` in the `x`-direction. -/
theorem integral_gradient_zero_piecewiseC1ToW1p_sq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    (∫ x in unitSquareOpenBox, (TauCeti.W1p.gradient (piecewiseC1ToW1p hT hv) x 0) ^ 2 ∂volume) =
      l2NormSq (partialDerivX v) := by
  rw [integral_congr_ae (g := fun x ↦ (fun p ↦ partialDerivX v p ^ 2) (ofEuc2 x)) (by
      filter_upwards [gradient_piecewiseC1ToW1p_ae hT hv] with x hx
      rw [hx, toEuc2_apply_zero, grad2D_def]),
    setIntegral_unitSquareOpenBox_comp_ofEuc2 (fun p ↦ partialDerivX v p ^ 2),
    l2NormSq_def, l2NormSqOn_def]

/-- Coordinate integral of the weak gradient of `piecewiseC1ToW1p hT hv` in the `y`-direction. -/
theorem integral_gradient_one_piecewiseC1ToW1p_sq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    (∫ x in unitSquareOpenBox, (TauCeti.W1p.gradient (piecewiseC1ToW1p hT hv) x 1) ^ 2 ∂volume) =
      l2NormSq (partialDerivY v) := by
  rw [integral_congr_ae (g := fun x ↦ (fun p ↦ partialDerivY v p ^ 2) (ofEuc2 x)) (by
      filter_upwards [gradient_piecewiseC1ToW1p_ae hT hv] with x hx
      rw [hx, toEuc2_apply_one, grad2D_def]),
    setIntegral_unitSquareOpenBox_comp_ofEuc2 (fun p ↦ partialDerivY v p ^ 2),
    l2NormSq_def, l2NormSqOn_def]

/-- The squared `L^2` norm of `W1p.value (piecewiseC1ToW1p hT hv)` equals `l2NormSq v`. -/
theorem norm_value_piecewiseC1ToW1p_sq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    ‖TauCeti.W1p.value (piecewiseC1ToW1p hT hv)‖ ^ 2 = l2NormSq v := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    integral_congr_ae (g := fun x ↦ (fun p ↦ v p ^ 2) (ofEuc2 x)) (by
      filter_upwards [value_piecewiseC1ToW1p_ae hT hv] with x hx; rw [hx]; rfl),
    setIntegral_unitSquareOpenBox_comp_ofEuc2 (fun p ↦ v p ^ 2), l2NormSq_def, l2NormSqOn_def]

/-- The squared `L^2` norm of `W1p.gradient (piecewiseC1ToW1p hT hv)` equals `h1SeminormSq v`. -/
theorem norm_gradient_piecewiseC1ToW1p_sq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    ‖TauCeti.W1p.gradient (piecewiseC1ToW1p hT hv)‖ ^ 2 = h1SeminormSq v := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    integral_congr_ae (g := fun x ↦
        (fun p ↦ partialDerivX v p ^ 2 + partialDerivY v p ^ 2) (ofEuc2 x)) (by
      filter_upwards [gradient_piecewiseC1ToW1p_ae hT hv] with x hx
      rw [hx, norm_toEuc2_sq, grad2D_def]),
    setIntegral_unitSquareOpenBox_comp_ofEuc2
      (fun p ↦ partialDerivX v p ^ 2 + partialDerivY v p ^ 2),
    integral_add (hv.integrableOn_partialDerivX_sq_unitSquareOpen hT)
      (hv.integrableOn_partialDerivY_sq_unitSquareOpen hT),
    h1SeminormSq_def, h1SeminormSqOn_def, l2NormSqOn_def, l2NormSqOn_def]

/-- The squared graph norm of `piecewiseC1ToW1p hT hv` equals `l2NormSq v + h1SeminormSq v`. -/
theorem norm_piecewiseC1ToW1p_sq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) :
    ‖piecewiseC1ToW1p hT hv‖ ^ 2 = l2NormSq v + h1SeminormSq v := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_value_piecewiseC1ToW1p_sq hT hv, norm_gradient_piecewiseC1ToW1p_sq hT hv]

@[simp] theorem piecewiseC1ToW1p_zero {T : TensorMesh} (hT : T.IsRegular) :
    piecewiseC1ToW1p hT T.isPiecewiseC1_zero = 0 := by
  refine TauCeti.W1p.ext_value ?_
  rw [map_zero]
  refine Lp.ext ((value_piecewiseC1ToW1p_ae hT T.isPiecewiseC1_zero).trans ?_)
  filter_upwards [Lp.coeFn_zero ℝ 2
    (volume.restrict (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))))] with x hx
  rw [hx]; rfl

theorem piecewiseC1ToW1p_add {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    piecewiseC1ToW1p hT (hu.add hv) = piecewiseC1ToW1p hT hu + piecewiseC1ToW1p hT hv := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_piecewiseC1ToW1p_ae hT (hu.add hv),
    TauCeti.W1p.value_add_ae (piecewiseC1ToW1p hT hu) (piecewiseC1ToW1p hT hv),
    value_piecewiseC1ToW1p_ae hT hu, value_piecewiseC1ToW1p_ae hT hv] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.add_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4]

theorem piecewiseC1ToW1p_sub {T : TensorMesh} (hT : T.IsRegular)
    {u v : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) (hv : T.IsPiecewiseC1 v) :
    piecewiseC1ToW1p hT (hu.sub hv) = piecewiseC1ToW1p hT hu - piecewiseC1ToW1p hT hv := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_piecewiseC1ToW1p_ae hT (hu.sub hv),
    TauCeti.W1p.value_sub_ae (piecewiseC1ToW1p hT hu) (piecewiseC1ToW1p hT hv),
    value_piecewiseC1ToW1p_ae hT hu, value_piecewiseC1ToW1p_ae hT hv] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4]

theorem piecewiseC1ToW1p_const_mul {T : TensorMesh} (hT : T.IsRegular) (c : ℝ)
    {u : ℝ × ℝ → ℝ} (hu : T.IsPiecewiseC1 u) :
    piecewiseC1ToW1p hT (hu.const_mul c) = c • piecewiseC1ToW1p hT hu := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_piecewiseC1ToW1p_ae hT (hu.const_mul c),
    TauCeti.W1p.value_smul_ae c (piecewiseC1ToW1p hT hu),
    value_piecewiseC1ToW1p_ae hT hu] with x h1 h2 h3
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3; rw [h1, h2, h3]

/-- Conforming $H_0^1((0, 1)^2)$ membership for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`. -/
theorem piecewiseC1ToW1p_mem_w1p0Submodule {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    piecewiseC1ToW1p hT hv ∈ TauCeti.w1p0Submodule volume unitSquareOpenBox 2 := by
  refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    isBounded_unitSquareOpenBox (g := v ∘ ofEuc2) ?_ ?_ (value_piecewiseC1ToW1p_ae hT hv)
  · rw [closure_unitSquareOpenBox]
    exact hv.continuousOn_unitSquareClosed.comp continuous_ofEuc2.continuousOn fun _ hx ↦ hx
  · rw [frontier_unitSquareOpenBox]
    exact fun x hx ↦ (vanishesOnBoundary_iff v).mp hv_bc (ofEuc2 x) hx

/-- Every element `v` of `T.MemFiniteElementSpace k v` embeds into
`TauCeti.w1p0Submodule volume unitSquareOpenBox 2`. -/
theorem piecewiseC1ToW1p_mem_w1p0Submodule_of_memFiniteElementSpace {T : TensorMesh}
    (hT : T.IsRegular) {k : ℕ} {v : ℝ × ℝ → ℝ} (hv : T.MemFiniteElementSpace k v) :
    piecewiseC1ToW1p hT hv.isPiecewiseC1 ∈ TauCeti.w1p0Submodule volume unitSquareOpenBox 2 :=
  piecewiseC1ToW1p_mem_w1p0Submodule hT hv.isPiecewiseC1 hv.vanishesOnBoundary

/-- Global continuity on `ℝ × ℝ` of the zero-extension `unitSquareClosed.indicator v` of any `v`
continuous on `unitSquareClosed` and vanishing on `unitSquareBoundary`. -/
theorem continuous_indicator_unitSquareClosed {v : ℝ × ℝ → ℝ}
    (hv : ContinuousOn v unitSquareClosed) (hv_bc : VanishesOnBoundary v) :
    Continuous (unitSquareClosed.indicator v) := by
  have hfr : frontier unitSquareClosed = unitSquareBoundary := by
    rw [frontier, isCompact_unitSquareClosed.isClosed.closure_eq, interior_unitSquareClosed,
      unitSquareBoundary_def]
  exact continuous_indicator (fun p hp ↦ (vanishesOnBoundary_iff v).mp hv_bc p (hfr ▸ hp))
    (isCompact_unitSquareClosed.isClosed.closure_eq.symm ▸ hv)

/-- Whole-space $W^{1,2}(\mathbb{R}^2)$ weak differentiability of the zero-extension
`(unitSquareClosed.indicator v) ∘ ofEuc2`. -/
theorem hasWeakFDerivOn_top_indicator_piecewiseC1 {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      ((unitSquareClosed.indicator v) ∘ ofEuc2)
      (fun x ↦ innerSL ℝ
        ((unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (fun y ↦ toEuc2 (grad2D v (ofEuc2 y))) x)) := by
  let u0 : TauCeti.W1p0 volume unitSquareOpenBox 2 :=
    ⟨piecewiseC1ToW1p hT hv, piecewiseC1ToW1p_mem_w1p0Submodule hT hv hv_bc⟩
  have hind := TauCeti.W1p0.hasWeakFDerivOn_indicator (Omega' := ⊤) le_top u0
  have hbd_null : volume (ofEuc2 ⁻¹' unitSquareBoundary) = 0 := by
    rw [unitSquareBoundary_def, measurePreserving_ofEuc2.measure_preimage
      (isCompact_unitSquareClosed.isClosed.measurableSet.diff
        measurableSet_unitSquareOpen).nullMeasurableSet]
    exact ae_subset.mp unitSquareOpen_ae_eq_unitSquareClosed.symm.subset
  have hval_ae : ((unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (TauCeti.W1p.value (u0 : TauCeti.W1p volume unitSquareOpenBox 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ)) =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))]
      (unitSquareClosed.indicator v) ∘ ofEuc2 := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' unitSquareOpenBox.isOpen.measurableSet).mp
      (value_piecewiseC1ToW1p_ae hT hv), compl_mem_ae_iff.mpr hbd_null] with x hx_open hx_not_bd
    by_cases hx : x ∈ (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2)))
    · have hxc := unitSquareOpen_subset_unitSquareClosed (by rwa [coe_unitSquareOpenBox] at hx)
      rw [Set.indicator_of_mem hx, Function.comp_apply, Set.indicator_of_mem hxc]
      exact hx_open hx
    · have hnc : ofEuc2 x ∉ unitSquareClosed := fun hxc ↦ hx_not_bd
        (mem_unitSquareBoundary_iff.mpr ⟨hxc, fun hxo ↦ hx (by rwa [coe_unitSquareOpenBox])⟩)
      rw [Set.indicator_of_notMem hx, Function.comp_apply, Set.indicator_of_notMem hnc]
  have hgrad_ae : ∀ᵐ x ∂volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
      innerSL ℝ ((unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (TauCeti.W1p.gradient (u0 : TauCeti.W1p volume unitSquareOpenBox 2) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) =
      innerSL ℝ ((unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (fun y ↦ toEuc2 (grad2D v (ofEuc2 y))) x) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' unitSquareOpenBox.isOpen.measurableSet).mp
      (gradient_piecewiseC1ToW1p_ae hT hv)] with x hx_open
    by_cases hx : x ∈ (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact congrArg (innerSL ℝ) (hx_open hx)
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  exact (hind.congr_ae hval_ae).congr_ae_deriv hgrad_ae

/-- Conforming linear map embedding `T.finiteElementSubmodule k` into
`TauCeti.W1p0 volume unitSquareOpenBox 2`. -/
def finiteElementToW1p0 {T : TensorMesh} (hT : T.IsRegular) (k : ℕ) :
    T.finiteElementSubmodule k →ₗ[ℝ] TauCeti.W1p0 volume unitSquareOpenBox 2 where
  toFun u := ⟨piecewiseC1ToW1p hT u.property.isPiecewiseC1,
    piecewiseC1ToW1p_mem_w1p0Submodule_of_memFiniteElementSpace hT u.property⟩
  map_add' u v :=
      Subtype.ext (piecewiseC1ToW1p_add hT u.property.isPiecewiseC1 v.property.isPiecewiseC1)
  map_smul' c u := Subtype.ext (piecewiseC1ToW1p_const_mul hT c u.property.isPiecewiseC1)

@[simp, grind =] theorem coe_finiteElementToW1p0 {T : TensorMesh} (hT : T.IsRegular) (k : ℕ)
    (u : T.finiteElementSubmodule k) :
    (finiteElementToW1p0 hT k u : TauCeti.W1p volume unitSquareOpenBox 2) =
      piecewiseC1ToW1p hT u.property.isPiecewiseC1 := rfl

private lemma eqOn_zero_unitSquareClosed_of_l2NormSq_eq_zero {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w unitSquareClosed) (h0 : l2NormSq w = 0) :
    Set.EqOn w 0 unitSquareClosed := by
  rw [l2NormSq_def, l2NormSqOn_def] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (intOpen_of_cont (hw.pow 2))).mp h0
  have hopen : Set.EqOn w 0 unitSquareOpen := fun p hp ↦ by
    by_contra hne
    obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp
      (((hw.pow 2).continuousAt (Filter.mem_of_superset (isOpen_unitSquareOpen.mem_nhds hp)
        unitSquareOpen_subset_unitSquareClosed)).preimage_mem_nhds
        (Ioi_mem_nhds (sq_pos_of_ne_zero hne)))
    have hVopen := hUopen.inter isOpen_unitSquareOpen
    have hnull : volume.restrict unitSquareOpen (U ∩ unitSquareOpen) = 0 :=
      measure_mono_null (fun _ hq ↦ (hUsub hq.1).ne') hae
    rw [Measure.restrict_apply hVopen.measurableSet,
      Set.inter_eq_left.mpr Set.inter_subset_right] at hnull
    exact (hVopen.measure_pos volume ⟨p, hpU, hp⟩).ne' hnull
  exact hopen.of_subset_closure hw continuousOn_const unitSquareOpen_subset_unitSquareClosed
    closure_unitSquareOpen.symm.subset

/-- Two elements `u, v ∈ T.finiteElementSubmodule k` have the same image in
`TauCeti.W1p0 volume unitSquareOpenBox 2` if and only if they agree on `unitSquareClosed`. -/
theorem finiteElementToW1p0_eq_iff {T : TensorMesh} (hT : T.IsRegular) (k : ℕ)
    (u v : T.finiteElementSubmodule k) :
    finiteElementToW1p0 hT k u = finiteElementToW1p0 hT k v ↔
      Set.EqOn (u : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) unitSquareClosed := by
  constructor
  · intro heq
    have hw1p : piecewiseC1ToW1p hT (u.property.isPiecewiseC1.sub v.property.isPiecewiseC1) =
        0 := by
      rw [piecewiseC1ToW1p_sub hT u.property.isPiecewiseC1 v.property.isPiecewiseC1,
        show piecewiseC1ToW1p hT u.property.isPiecewiseC1 =
            piecewiseC1ToW1p hT v.property.isPiecewiseC1
          from congrArg Subtype.val heq, sub_self]
    have hnorm : l2NormSq ((u : ℝ × ℝ → ℝ) - (v : ℝ × ℝ → ℝ)) = 0 := by
      rw [← norm_value_piecewiseC1ToW1p_sq hT
          (u.property.isPiecewiseC1.sub v.property.isPiecewiseC1), hw1p,
        map_zero, norm_zero, zero_pow two_ne_zero]
    have hzero := eqOn_zero_unitSquareClosed_of_l2NormSq_eq_zero
      (u.property.isPiecewiseC1.sub v.property.isPiecewiseC1).continuousOn_unitSquareClosed hnorm
    exact fun _ hp ↦ sub_eq_zero.mp (hzero hp)
  · intro heq
    refine Subtype.ext (TauCeti.W1p.ext_value (Lp.ext ?_))
    filter_upwards [value_piecewiseC1ToW1p_ae hT u.property.isPiecewiseC1,
      value_piecewiseC1ToW1p_ae hT v.property.isPiecewiseC1,
      ae_restrict_mem unitSquareOpenBox.isOpen.measurableSet] with x hux hvx hx
    rw [coe_finiteElementToW1p0, coe_finiteElementToW1p0, hux, hvx, Function.comp_apply,
      Function.comp_apply]
    exact heq (unitSquareOpen_subset_unitSquareClosed (by rwa [coe_unitSquareOpenBox] at hx))

/-- Submodule of zero-extended finite element functions belonging to `T.MemFiniteElementSpace k`
on `[0, 1]²` and vanishing outside `unitSquareClosed`. -/
def TensorMesh.zeroExtendedFiniteElementSubmodule (T : TensorMesh) (k : ℕ) :
    Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {w | T.MemFiniteElementSpace k w ∧ ∀ p ∉ unitSquareClosed, w p = 0}
  zero_mem' := ⟨T.memFiniteElementSpace_zero k, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, fun p hp ↦ by simp [ha.2 p hp, hb.2 p hp]⟩
  smul_mem' c _ hx := ⟨hx.1.const_mul c, fun p hp ↦ by simp [hx.2 p hp]⟩

@[simp, grind =] theorem TensorMesh.mem_zeroExtendedFiniteElementSubmodule_iff (T : TensorMesh)
    (k : ℕ) (w : ℝ × ℝ → ℝ) :
    w ∈ T.zeroExtendedFiniteElementSubmodule k ↔
      T.MemFiniteElementSpace k w ∧ ∀ p ∉ unitSquareClosed, w p = 0 := Iff.rfl

/-- Conforming linear embedding of `T.zeroExtendedFiniteElementSubmodule k` into
`TauCeti.W1p0 volume unitSquareOpenBox 2`. -/
def zeroExtendedFiniteElementToW1p0 {T : TensorMesh} (hT : T.IsRegular) (k : ℕ) :
    T.zeroExtendedFiniteElementSubmodule k →ₗ[ℝ] TauCeti.W1p0 volume unitSquareOpenBox 2 where
  toFun u := finiteElementToW1p0 hT k ⟨u.val, u.property.1⟩
  map_add' u v := map_add (finiteElementToW1p0 hT k) ⟨u.val, u.property.1⟩ ⟨v.val, v.property.1⟩
  map_smul' c u := map_smul (finiteElementToW1p0 hT k) c ⟨u.val, u.property.1⟩

@[simp, grind =] theorem coe_zeroExtendedFiniteElementToW1p0 {T : TensorMesh} (hT : T.IsRegular)
    (k : ℕ) (u : T.zeroExtendedFiniteElementSubmodule k) :
    (zeroExtendedFiniteElementToW1p0 hT k u : TauCeti.W1p volume unitSquareOpenBox 2) =
      piecewiseC1ToW1p hT u.property.1.isPiecewiseC1 := rfl

/-- Strict injectivity of `zeroExtendedFiniteElementToW1p0` on
`T.zeroExtendedFiniteElementSubmodule k`. -/
theorem zeroExtendedFiniteElementToW1p0_injective {T : TensorMesh} (hT : T.IsRegular) (k : ℕ) :
    Function.Injective (zeroExtendedFiniteElementToW1p0 hT k) := by
  intro u v huv
  have heq := (finiteElementToW1p0_eq_iff hT k ⟨u.val, u.property.1⟩ ⟨v.val, v.property.1⟩).mp huv
  ext p; by_cases hp : p ∈ unitSquareClosed
  · exact heq hp
  · rw [u.property.2 p hp, v.property.2 p hp]

/-- Concrete intended-domain non-vacuity witness: whenever `1 ≤ k` and `2 ≤ T.N ∨ 2 ≤ k`,
`T.zeroExtendedFiniteElementSubmodule k` contains a function whose conforming image in
`TauCeti.W1p0 volume unitSquareOpenBox 2` has strictly positive `L^2` and `W^{1,2}` norms. -/
theorem exists_zeroExtendedFiniteElement_pos_w1p0_norm {T : TensorMesh} (hT : T.IsRegular)
    {k : ℕ} (hk : 1 ≤ k) (hdim : 2 ≤ T.N ∨ 2 ≤ k) :
    ∃ u : T.zeroExtendedFiniteElementSubmodule k,
      0 < ‖TauCeti.W1p.value (zeroExtendedFiniteElementToW1p0 hT k u :
        TauCeti.W1p volume unitSquareOpenBox 2)‖ ∧
      0 < ‖zeroExtendedFiniteElementToW1p0 hT k u‖ := by
  obtain ⟨w, hw, p₀, hp₀, hwp₀⟩ := hT.exists_memFiniteElementSpace_nonzero hk hdim
  have hw0_cont : ContinuousOn (unitSquareClosed.indicator w) unitSquareClosed :=
    (continuous_indicator_unitSquareClosed hw.1.1 hw.2).continuousOn
  have hw0_qk : ∀ m < T.N, ∀ n < T.N,
      MemPolyQkOn k (T.rect m n) (unitSquareClosed.indicator w) := by
    intro m hm n hn
    obtain ⟨c, hc⟩ := hw.1.2 m hm n hn
    refine ⟨c, fun p hp ↦ ?_⟩
    rw [Set.indicator_of_mem (hT.rect_subset_unitSquareClosed hm hn hp)]; exact hc p hp
  have hw0_bc : VanishesOnBoundary (unitSquareClosed.indicator w) := by
    rw [vanishesOnBoundary_iff]; intro p hp
    rw [Set.indicator_of_mem (mem_unitSquareBoundary_iff.mp hp).1]
    exact (vanishesOnBoundary_iff w).mp hw.2 p hp
  let u : T.zeroExtendedFiniteElementSubmodule k :=
    ⟨unitSquareClosed.indicator w, ⟨⟨hw0_cont, hw0_qk⟩, hw0_bc⟩,
      fun _ hp ↦ Set.indicator_of_notMem hp _⟩
  have hpos : 0 < ‖TauCeti.W1p.value (zeroExtendedFiniteElementToW1p0 hT k u :
      TauCeti.W1p volume unitSquareOpenBox 2)‖ := by
    by_contra hle
    have h0 : ‖TauCeti.W1p.value (zeroExtendedFiniteElementToW1p0 hT k u :
        TauCeti.W1p volume unitSquareOpenBox 2)‖ = 0 :=
      le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hsq : l2NormSq (unitSquareClosed.indicator w) = 0 := by
      rw [← norm_value_piecewiseC1ToW1p_sq hT u.property.1.isPiecewiseC1,
        ← coe_zeroExtendedFiniteElementToW1p0 hT k u, h0, zero_pow two_ne_zero]
    have heq0 := eqOn_zero_unitSquareClosed_of_l2NormSq_eq_zero hw0_cont hsq
      (unitSquareOpen_subset_unitSquareClosed hp₀)
    rw [Set.indicator_of_mem (unitSquareOpen_subset_unitSquareClosed hp₀), Pi.zero_apply] at heq0
    exact hwp₀ heq0
  exact ⟨u, hpos, hpos.trans_le (TauCeti.W1p.norm_value_le _)⟩

end WeakDerivAndW1p0

/-! ### 3. Directional Poincaré Inequalities on $H_0^1(\Omega)$ and $V^N$ -/

section DirectionalPoincare

private lemma poincare_1d_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) :
    (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (deriv f x) ^ 2 := by
  have hdf : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hsq_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, (f x) ^ 2 ≤ x * ∫ s in (0 : ℝ)..1, (deriv f s) ^ 2 := by
    intro x hx
    have hftc : f x = ∫ s in (0 : ℝ)..x, deriv f s := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hf.differentiable one_ne_zero s).hasDerivAt) (hdf.intervalIntegrable 0 x)
      linarith
    have hquad : ∀ t : ℝ, 0 ≤ (∫ s in (0 : ℝ)..x, (deriv f s) ^ 2) * (t * t) +
        (2 * ∫ s in (0 : ℝ)..x, deriv f s) * t + x := fun t ↦ by
      have h1 : IntervalIntegrable (fun s ↦ t ^ 2 * (deriv f s) ^ 2) volume 0 x :=
        ((hdf.pow 2).const_mul (t ^ 2)).intervalIntegrable 0 x
      have h2 : IntervalIntegrable (fun s ↦ 2 * t * deriv f s) volume 0 x :=
        (hdf.const_mul (2 * t)).intervalIntegrable 0 x
      have heq : (∫ s in (0 : ℝ)..x, (t * deriv f s + 1) ^ 2) =
          (∫ s in (0 : ℝ)..x, (deriv f s) ^ 2) * (t * t) +
            (2 * ∫ s in (0 : ℝ)..x, deriv f s) * t + x := by
        rw [intervalIntegral.integral_congr
            (g := fun s ↦ (t ^ 2 * (deriv f s) ^ 2 + 2 * t * deriv f s) + 1) (fun _ _ ↦ by ring),
          intervalIntegral.integral_add (h1.add h2) intervalIntegrable_const,
          intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul, mul_one]; ring
      rw [← heq]; exact intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
    have hd := discrim_le_zero hquad; rw [discrim] at hd
    have hdf2 : IntervalIntegrable (fun s ↦ (deriv f s) ^ 2) volume 0 1 :=
      (hdf.pow 2).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun s ↦ sq_nonneg (deriv f s)) hdf2
    rw [hftc]; exact (by linarith : _ ≤ x * ∫ s in (0 : ℝ)..x, _).trans
      (mul_le_mul_of_nonneg_left hmono hx.1)
  have hint_lhs : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
    (hf.continuous.pow 2).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun x ↦ x * ∫ s in (0 : ℝ)..1, (deriv f s) ^ 2) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hsq_le
  have hid_int : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      fun t _ ↦ by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  rw [intervalIntegral.integral_mul_const, hid_int] at hle; linarith

private lemma intervalIntegrable_slice_of_continuous {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..1, g (x, y)) volume 0 1 := by
  have hg_prod : Integrable (fun p : ℝ × ℝ ↦ g p.swap)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hg.comp continuous_swap).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hslice : IntegrableOn (fun y ↦ ∫ x in Set.Icc (0 : ℝ) 1, g (x, y)) (Set.Icc (0 : ℝ) 1) :=
    hg_prod.integral_prod_left
  have heq : (fun y ↦ ∫ x in (0 : ℝ)..1, g (x, y)) =
      fun y ↦ ∫ x in Set.Icc (0 : ℝ) 1, g (x, y) := funext fun y ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, heq]
  exact hslice.mono_set Set.Ioc_subset_Icc_self

private lemma poincare_x_contDiff {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bc : VanishesOnBoundary ψ) :
    l2NormSq ψ ≤ (1 / 2 : ℝ) * l2NormSq (partialDerivX ψ) := by
  have hψ_dx : Continuous (partialDerivX ψ) := (contDiff_partialDerivX (m := 0) hψ).continuous
  have hint_lhs : IntegrableOn (fun p ↦ ψ p ^ 2) unitSquareClosed :=
    ((hψ.continuous.pow 2).continuousOn).integrableOn_compact isCompact_unitSquareClosed
  have hint_rhs : IntegrableOn (fun p ↦ partialDerivX ψ p ^ 2) unitSquareClosed :=
    ((hψ_dx.pow 2).continuousOn).integrableOn_compact isCompact_unitSquareClosed
  rw [l2NormSq_def, l2NormSq_def, l2NormSqOn_congr_set unitSquareOpen_ae_eq_unitSquareClosed,
    l2NormSqOn_congr_set unitSquareOpen_ae_eq_unitSquareClosed, ← rectSet_zero_one,
    l2NormSqOn_def, l2NormSqOn_def,
    setIntegral_rectSet_eq_iterated_swap zero_le_one zero_le_one hint_lhs,
    setIntegral_rectSet_eq_iterated_swap zero_le_one zero_le_one hint_rhs,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_slice_of_continuous (hψ.continuous.pow 2))
    ((intervalIntegrable_slice_of_continuous (hψ_dx.pow 2)).const_mul (1 / 2 : ℝ))
    fun y hy ↦ poincare_1d_c1 (hψ.comp (contDiff_id.prodMk contDiff_const))
      ((vanishesOnBoundary_iff ψ).mp hψ_bc (0, y) (mk_zero_left_mem_unitSquareBoundary hy.1 hy.2))

private lemma poincare_y_contDiff {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bc : VanishesOnBoundary ψ) :
    l2NormSq ψ ≤ (1 / 2 : ℝ) * l2NormSq (partialDerivY ψ) := by
  have hψ' : ContDiff ℝ 1 (ψ ∘ Prod.swap) :=
    hψ.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have h := poincare_x_contDiff hψ' (vanishesOnBoundary_comp_swap hψ_bc)
  have hlhs : l2NormSq (ψ ∘ Prod.swap) = l2NormSq ψ := by
    rw [l2NormSq_def, l2NormSq_def, ← l2NormSqOn_comp_swap unitSquareOpen ψ,
      preimage_swap_unitSquareOpen]
  have hrhs : l2NormSq (partialDerivX (ψ ∘ Prod.swap)) = l2NormSq (partialDerivY ψ) := by
    rw [show partialDerivX (ψ ∘ Prod.swap) = partialDerivY ψ ∘ Prod.swap
        from funext (partialDerivX_comp_swap ψ), l2NormSq_def, l2NormSq_def,
      ← l2NormSqOn_comp_swap unitSquareOpen (partialDerivY ψ), preimage_swap_unitSquareOpen]
  rwa [hlhs, hrhs] at h

/-- Directional Poincaré inequality on `TauCeti.W1p0 volume unitSquareOpenBox 2` along coordinate
direction `i : Fin 2`:
`‖W1p.value u‖^2 ≤ (1 / 2) ∫_{(0, 1)²} (W1p.gradient u x i)^2 dx`. -/
theorem norm_value_w1p0_sq_le_half_integral_gradient_coord_sq
    (u : TauCeti.W1p0 volume unitSquareOpenBox 2) (i : Fin 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ∫ x in unitSquareOpenBox,
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x i) ^ 2 ∂volume := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2)))
  let P : TauCeti.W1p volume unitSquareOpenBox 2 →L[ℝ] Lp ℝ 2 μΩ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).compLpL 2 μΩ).comp
      (TauCeti.W1p.gradient (mu := volume) (Omega := unitSquareOpenBox) (p := 2))
  have hP_norm : ∀ w : TauCeti.W1p volume unitSquareOpenBox 2,
      ‖P w‖ ^ 2 = ∫ x in unitSquareOpenBox, (TauCeti.W1p.gradient w x i) ^ 2 ∂volume := fun w ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq (P w)]
    refine integral_congr_ae ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).coeFn_compLpL
      (p := 2) (μ := μΩ) (TauCeti.W1p.gradient w)] with x hx
    simp only [P, ContinuousLinearMap.comp_apply]
    rw [hx, Real.norm_eq_abs, sq_abs]; rfl
  rw [← hP_norm (u : TauCeti.W1p volume unitSquareOpenBox 2)]
  have hv_cont : Continuous
      (fun w : TauCeti.W1p volume unitSquareOpenBox 2 ↦ ‖TauCeti.W1p.value w‖) :=
    continuous_norm.comp
      (TauCeti.W1p.value (mu := volume) (Omega := unitSquareOpenBox) (p := 2)).continuous
  have hP_cont : Continuous (fun w : TauCeti.W1p volume unitSquareOpenBox 2 ↦ ‖P w‖) :=
    continuous_norm.comp P.continuous
  have hclosed : IsClosed
      {w : TauCeti.W1p volume unitSquareOpenBox 2 |
        ‖TauCeti.W1p.value w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖P w‖ ^ 2} :=
    isClosed_le (hv_cont.pow 2) (continuous_const.mul (hP_cont.pow 2))
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.property
  obtain ⟨hψ1, hψ_bc, _, _⟩ := testFunction_comp_toEuc2_props φ
  have hT1 := TensorMesh.isRegular_uniformMesh Nat.one_pos
  have hEqW1p : TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpenBox 2 φ =
      piecewiseC1ToW1p hT1 (.of_contDiff hψ1) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
      value_piecewiseC1ToW1p_ae hT1 (.of_contDiff hψ1)] with x hx1 hx2
    rw [hx1, hx2, Function.comp_apply, toEuc2_ofEuc2]
  change ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpenBox 2 φ)‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖P (TauCeti.W1p.ofTestFunctionₗ volume unitSquareOpenBox 2 φ)‖ ^ 2
  rw [hEqW1p, norm_value_piecewiseC1ToW1p_sq hT1 (.of_contDiff hψ1), hP_norm]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [integral_gradient_zero_piecewiseC1ToW1p_sq hT1 (.of_contDiff hψ1)]
    exact poincare_x_contDiff hψ1 hψ_bc
  · rw [integral_gradient_one_piecewiseC1ToW1p_sq hT1 (.of_contDiff hψ1)]
    exact poincare_y_contDiff hψ1 hψ_bc

/-- Full Poincaré inequality on `TauCeti.W1p0 volume unitSquareOpenBox 2`:
`‖W1p.value u‖^2 ≤ (1 / 2) ‖W1p.gradient u‖^2`. -/
theorem norm_value_w1p0_sq_le_half_norm_gradient_sq
    (u : TauCeti.W1p0 volume unitSquareOpenBox 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 := by
  refine (norm_value_w1p0_sq_le_half_integral_gradient_coord_sq u 0).trans ?_
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (unitSquareOpenBox : Set (EuclideanSpace ℝ (Fin 2)))
  let P0 := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).compLpL 2 μΩ)
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2))
  have hint0 : Integrable
      (fun x ↦ (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2) x 0) ^ 2) μΩ := by
    refine (Lp.memLp P0).norm.integrable_sq.congr ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).coeFn_compLpL
      (p := 2) (μ := μΩ) (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2))]
      with x hx
    simp only [P0, hx, Real.norm_eq_abs, sq_abs]; rfl
  have hintg := (Lp.memLp
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2))).norm.integrable_sq
  refine integral_mono hint0 hintg fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Lax–Milgram coercivity on `TauCeti.W1p0 volume unitSquareOpenBox 2` (`0 < ε`, `0 ≤ μ`). -/
theorem w1p0_coercivity_le {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ)
    (u : TauCeti.W1p0 volume unitSquareOpenBox 2) :
    (2 / 3 : ℝ) * ε * ‖u‖ ^ 2 ≤
      ε * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 +
        μ * ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (u : TauCeti.W1p volume unitSquareOpenBox 2)
  have hp := norm_value_w1p0_sq_le_half_norm_gradient_sq u
  have hv_nn : 0 ≤ ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpenBox 2)‖ ^ 2 :=
    sq_nonneg _
  rw [hnorm]; nlinarith

/-- Directional Poincaré inequality in `x` for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`: `l2NormSq v ≤ (1 / 2) * l2NormSq (partialDerivX v)`. -/
theorem l2NormSq_le_half_l2NormSq_partialDerivX {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2NormSq v ≤ (1 / 2 : ℝ) * l2NormSq (partialDerivX v) := by
  let u0 : TauCeti.W1p0 volume unitSquareOpenBox 2 :=
    ⟨piecewiseC1ToW1p hT hv, piecewiseC1ToW1p_mem_w1p0Submodule hT hv hv_bc⟩
  have h := norm_value_w1p0_sq_le_half_integral_gradient_coord_sq u0 0
  rwa [norm_value_piecewiseC1ToW1p_sq hT hv, integral_gradient_zero_piecewiseC1ToW1p_sq hT hv] at h

/-- Directional Poincaré inequality in `y` for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`: `l2NormSq v ≤ (1 / 2) * l2NormSq (partialDerivY v)`. -/
theorem l2NormSq_le_half_l2NormSq_partialDerivY {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2NormSq v ≤ (1 / 2 : ℝ) * l2NormSq (partialDerivY v) := by
  let u0 : TauCeti.W1p0 volume unitSquareOpenBox 2 :=
    ⟨piecewiseC1ToW1p hT hv, piecewiseC1ToW1p_mem_w1p0Submodule hT hv hv_bc⟩
  have h := norm_value_w1p0_sq_le_half_integral_gradient_coord_sq u0 1
  rwa [norm_value_piecewiseC1ToW1p_sq hT hv, integral_gradient_one_piecewiseC1ToW1p_sq hT hv] at h

/-- Full Poincaré inequality for piecewise-`C^1` functions vanishing on `unitSquareBoundary`:
`l2NormSq v ≤ (1 / 2) * h1SeminormSq v`. -/
theorem l2NormSq_le_half_h1SeminormSq {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2NormSq v ≤ (1 / 2 : ℝ) * h1SeminormSq v := by
  refine (l2NormSq_le_half_l2NormSq_partialDerivX hT hv hv_bc).trans ?_
  rw [h1SeminormSq_def, h1SeminormSqOn_def, l2NormSq_def]
  linarith [l2NormSqOn_nonneg unitSquareOpen (partialDerivY v)]

/-- Square-root directional Poincaré inequality in `x` for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`. -/
theorem l2Norm_le_inv_sqrt_two_mul_l2Norm_partialDerivX {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2Norm v ≤ (1 / Real.sqrt 2) * l2Norm (partialDerivX v) := by
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def, l2Norm_def, l2NormOn_def, ← l2NormSq_def]
  have h := Real.sqrt_le_sqrt (l2NormSq_le_half_l2NormSq_partialDerivX hT hv hv_bc)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_div one_pos.le, Real.sqrt_one] at h

/-- Square-root directional Poincaré inequality in `y` for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`. -/
theorem l2Norm_le_inv_sqrt_two_mul_l2Norm_partialDerivY {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2Norm v ≤ (1 / Real.sqrt 2) * l2Norm (partialDerivY v) := by
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def, l2Norm_def, l2NormOn_def, ← l2NormSq_def]
  have h := Real.sqrt_le_sqrt (l2NormSq_le_half_l2NormSq_partialDerivY hT hv hv_bc)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_div one_pos.le, Real.sqrt_one] at h

/-- Square-root Poincaré inequality for piecewise-`C^1` functions vanishing on
`unitSquareBoundary`: `l2Norm v ≤ (1 / √2) * h1Seminorm v`. -/
theorem l2Norm_le_inv_sqrt_two_mul_h1Seminorm {T : TensorMesh} (hT : T.IsRegular)
    {v : ℝ × ℝ → ℝ} (hv : T.IsPiecewiseC1 v) (hv_bc : VanishesOnBoundary v) :
    l2Norm v ≤ (1 / Real.sqrt 2) * h1Seminorm v := by
  rw [l2Norm_def, l2NormOn_def, ← l2NormSq_def, h1Seminorm_def, h1SeminormOn_def,
    ← h1SeminormSq_def]
  have h := Real.sqrt_le_sqrt (l2NormSq_le_half_h1SeminormSq hT hv hv_bc)
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_div one_pos.le, Real.sqrt_one] at h

end DirectionalPoincare

end FiniteElement.AnisotropicLagrange
end

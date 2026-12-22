/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Order.Northcott.Enumeration

/-!
# Tensor-Product Neumann Laplacian Spectrum on Product Domains

Establishes the spectral theory of the variational Neumann Laplacian on Cartesian products
`Ω₁ × Ω₂ ⊆ ℝ^{n₁ + n₂}` of open sets `Ω₁ ⊆ ℝ^{n₁}` and `Ω₂ ⊆ ℝ^{n₂}` with compact
`W^{1,2} ↪ L²` embeddings.

Using the canonical Euclidean append isometry `ℝ^{n₁} × ℝ^{n₂} ≃ ℝ^{n₁ + n₂}`, we construct
the tensor product `u ⊗ v ∈ W^{1,2}(Ω₁ × Ω₂)` of `W^{1,2}` functions, prove via Fubini and
Meyers–Serrin density (`TauCeti.Wkp.dense_contDiffOn_representatives`) that the tensor product
of weak Neumann eigenfunctions with eigenvalues `μ₁, μ₂` is a weak Neumann eigenfunction on
`Ω₁ × Ω₂` with eigenvalue `μ₁ + μ₂`, assemble the `L²(Ω₁ × Ω₂)` orthonormal tensor eigenbasis,
and deduce both Rellich compactness of `W^{1,2}(Ω₁ × Ω₂) ↪ L²(Ω₁ × Ω₂)` and the exact counting
convolution formula.

## Main declarations

* `TauCeti.PDE.euclideanAppendEquiv`: linear isometry equivalence identifying
  `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))` with
  `EuclideanSpace ℝ (Fin (n₁ + n₂))`.
* `TauCeti.PDE.prodOpen`: Cartesian product open set `Ω₁ × Ω₂` in
  `EuclideanSpace ℝ (Fin (n₁ + n₂))`, with `mem_prodOpen_iff`, `nonempty_prodOpen`,
  `volume_prodOpen`, `volume_real_prodOpen`.
* `TauCeti.PDE.isCompactOperator_valueL_prodOpen`: compactness of `W^{1,2}(Ω₁ × Ω₂) ↪ L²(Ω₁ × Ω₂)`.
* `TauCeti.PDE.neumannCounting_prodOpen`:
  `N^N_{Ω₁ × Ω₂}(λ) = {(i, j) : ℕ × ℕ | μ_i(Ω₁) + μ_j(Ω₂) < λ}.ncard`.
* `TauCeti.PDE.neumannCounting_prodOpen_eq_sum`:
  `N^N_{Ω₁ × Ω₂}(λ) = ∑ j ∈ {j | μ_j(Ω₂) < λ}, N^N_{Ω₁}(λ - μ_j(Ω₂))`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section ProductDomain

variable {n₁ n₂ : ℕ}

/-- Linear isometry equivalence identifying `WithLp 2 (ℝ^{n₁} × ℝ^{n₂})` with `ℝ^{n₁ + n₂}` via
`Fin.append`. -/
def euclideanAppendEquiv (n₁ n₂ : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.append (p.ofLp.1.ofLp) (p.ofLp.2.ofLp))
      invFun := fun z ↦
        WithLp.toLp 2
          (WithLp.toLp 2 (fun i : Fin n₁ ↦ z.ofLp (Fin.castAdd n₂ i)),
           WithLp.toLp 2 (fun j : Fin n₂ ↦ z.ofLp (Fin.natAdd n₁ j)))
      map_add' := fun p q ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      map_smul' := fun c p ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective
        ext k
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun z ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
    (fun p ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_add]
      apply le_of_eq
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
      · simp [Fin.append_left]
      · simp [Fin.append_right])
    (fun z ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact le_of_eq (Fin.sum_univ_add fun k ↦ (z.ofLp k) ^ 2).symm)

/-- Continuous linear equivalence `ℝ^{n₁} × ℝ^{n₂} ≃L[ℝ] ℝ^{n₁ + n₂}` induced by
`euclideanAppendEquiv`. -/
def prodAppendCLE (n₁ n₂ : ℕ) :
    (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  (WithLp.linearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))).symm.toContinuousLinearEquiv.trans
    (euclideanAppendEquiv n₁ n₂).toContinuousLinearEquiv

@[simp]
theorem prodAppendCLE_apply (p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :
    prodAppendCLE n₁ n₂ p = euclideanAppendEquiv n₁ n₂ (WithLp.toLp 2 p) :=
  rfl

@[simp]
theorem prodAppendCLE_symm_apply (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    (prodAppendCLE n₁ n₂).symm z = ((euclideanAppendEquiv n₁ n₂).symm z).ofLp :=
  rfl

private theorem prodAppendCLE_inner (p q : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :
    ⟪prodAppendCLE n₁ n₂ p, prodAppendCLE n₁ n₂ q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  rw [prodAppendCLE_apply, prodAppendCLE_apply, (euclideanAppendEquiv n₁ n₂).inner_map_map,
    WithLp.prod_inner_apply]

private theorem measurePreserving_prodAppendCLE :
    MeasurePreserving (prodAppendCLE n₁ n₂) (volume.prod volume) volume :=
  (euclideanAppendEquiv n₁ n₂).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))

private theorem measurePreserving_prodAppendCLE_symm :
    MeasurePreserving (prodAppendCLE n₁ n₂).symm volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂))).comp
    (euclideanAppendEquiv n₁ n₂).symm.measurePreserving

/-- Cartesian product `Ω₁ × Ω₂` as an open subset of `EuclideanSpace ℝ (Fin (n₁ + n₂))`. -/
def prodOpen (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁)))
    (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) : Opens (EuclideanSpace ℝ (Fin (n₁ + n₂))) :=
  ⟨(prodAppendCLE n₁ n₂).symm ⁻¹' ((Ω₁ : Set _) ×ˢ (Ω₂ : Set _)),
    (Ω₁.isOpen.prod Ω₂.isOpen).preimage (prodAppendCLE n₁ n₂).symm.continuous⟩

@[simp]
theorem mem_prodOpen_iff {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))} {z : EuclideanSpace ℝ (Fin (n₁ + n₂))} :
    z ∈ prodOpen Ω₁ Ω₂ ↔
      (((euclideanAppendEquiv n₁ n₂).symm z).ofLp.1 ∈ Ω₁ ∧
        ((euclideanAppendEquiv n₁ n₂).symm z).ofLp.2 ∈ Ω₂) :=
  Iff.rfl

/-- The Cartesian product of nonempty open sets is nonempty. -/
theorem nonempty_prodOpen {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (h₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (h₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty) :
    (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))).Nonempty := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  refine ⟨prodAppendCLE n₁ n₂ (x, y), ?_⟩
  change (prodAppendCLE n₁ n₂).symm (prodAppendCLE n₁ n₂ (x, y)) ∈ (Ω₁ : Set _) ×ˢ (Ω₂ : Set _)
  rw [(prodAppendCLE n₁ n₂).symm_apply_apply]
  exact ⟨hx, hy⟩

/-- Lebesgue measure of a product open set `Ω₁ × Ω₂` equals `|Ω₁| · |Ω₂|`. -/
theorem volume_prodOpen (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁)))
    (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) :
    volume (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) =
      volume (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))) *
        volume (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))) := by
  change volume ((prodAppendCLE n₁ n₂).symm ⁻¹' ((Ω₁ : Set _) ×ˢ (Ω₂ : Set _))) = _
  rw [measurePreserving_prodAppendCLE_symm.measure_preimage
    (Ω₁.isOpen.prod Ω₂.isOpen).measurableSet.nullMeasurableSet, Measure.prod_prod]

/-- Real-valued Lebesgue volume of a product open set `Ω₁ × Ω₂` equals `|Ω₁| · |Ω₂|`. -/
theorem volume_real_prodOpen (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁)))
    (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) :
    volume.real (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) =
      volume.real (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))) *
        volume.real (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))) := by
  rw [Measure.real, Measure.real, Measure.real, volume_prodOpen, ENNReal.toReal_mul]

private theorem measurePreserving_prodAppendCLE_restrict
    (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))) (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) :
    MeasurePreserving (prodAppendCLE n₁ n₂)
      ((volume.restrict (Ω₁ : Set _)).prod (volume.restrict (Ω₂ : Set _)))
      (volume.restrict (prodOpen Ω₁ Ω₂ : Set _)) := by
  rw [Measure.prod_restrict]
  have hpre : ((Ω₁ : Set _) ×ˢ (Ω₂ : Set _)) =
      (prodAppendCLE n₁ n₂) ⁻¹' (prodOpen Ω₁ Ω₂ : Set _) := by
    ext p
    simp [prodOpen]
  rw [hpre]
  exact measurePreserving_prodAppendCLE.restrict_preimage (prodOpen Ω₁ Ω₂).isOpen.measurableSet

private theorem measurePreserving_prodAppendCLE_symm_restrict
    (Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))) (Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))) :
    MeasurePreserving (prodAppendCLE n₁ n₂).symm
      (volume.restrict (prodOpen Ω₁ Ω₂ : Set _))
      ((volume.restrict (Ω₁ : Set _)).prod (volume.restrict (Ω₂ : Set _))) := by
  rw [Measure.prod_restrict]
  exact measurePreserving_prodAppendCLE_symm.restrict_preimage
    (Ω₁.isOpen.prod Ω₂.isOpen).measurableSet

/-! ### Tensor Product of `W^{1,2}` Functions and Weak Neumann Eigenfunctions -/

/-- Tensor product `(u ⊗ v)(x, y) = u(x) v(y)` in `W^{1,2}(Ω₁ × Ω₂)`. -/
private theorem exists_w1pProdMul {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (u : W1p volume Ω₁ 2) (v : W1p volume Ω₂ 2) :
    ∃ w : W1p volume (prodOpen Ω₁ Ω₂) 2,
      W1p.value w =
        Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
          (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
          (Lp.prodMul (W1p.value u) (W1p.value v)) ∧
      W1p.gradient w =ᵐ[volume.restrict (prodOpen Ω₁ Ω₂ : Set _)]
        fun z ↦ prodAppendCLE n₁ n₂
          (W1p.value v ((prodAppendCLE n₁ n₂).symm z).2 •
              W1p.gradient u ((prodAppendCLE n₁ n₂).symm z).1,
           W1p.value u ((prodAppendCLE n₁ n₂).symm z).1 •
              W1p.gradient v ((prodAppendCLE n₁ n₂).symm z).2) := by
  let Φ := prodAppendCLE n₁ n₂
  let Ψ := (prodAppendCLE n₁ n₂).symm
  let μ₁ := volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
  let μ₂ := volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))
  let μ₁₂ := volume.restrict (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))
  have hmp_Φ : MeasurePreserving Φ (μ₁.prod μ₂) μ₁₂ :=
    measurePreserving_prodAppendCLE_restrict Ω₁ Ω₂
  have hmp_Ψ : MeasurePreserving Ψ μ₁₂ (μ₁.prod μ₂) :=
    measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂
  let valLp : Lp ℝ 2 μ₁₂ :=
    Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Ψ hmp_Ψ (Lp.prodMul (W1p.value u) (W1p.value v))
  have hval_ae : (valLp : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℝ) =ᵐ[μ₁₂]
      fun z ↦ W1p.value u (Ψ z).1 * W1p.value v (Ψ z).2 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul (W1p.value u) (W1p.value v)) hmp_Ψ,
      hmp_Ψ.quasiMeasurePreserving.ae (Lp.coeFn_prodMul (W1p.value u) (W1p.value v))]
      with z h1 h2
    simp only [valLp, Lp.compMeasurePreservingₗᵢ_apply]
    rw [h1, Function.comp_apply, h2]
  -- Square-integrability of the candidate gradient `G(z) = Φ(v(y) ∇u(x), u(x) ∇v(y))`.
  let G_prod : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
    fun p ↦ Φ (W1p.value v p.2 • W1p.gradient u p.1, W1p.value u p.1 • W1p.gradient v p.2)
  have hG_prod_memLp : MemLp G_prod 2 (μ₁.prod μ₂) := by
    have hm1 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          W1p.value v p.2 • W1p.gradient u p.1) (μ₁.prod μ₂) :=
      ((Lp.aestronglyMeasurable (W1p.value v)).comp_snd (μ := μ₁)).smul
        ((Lp.aestronglyMeasurable (W1p.gradient u)).comp_fst (ν := μ₂))
    have h1 : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        W1p.value v p.2 • W1p.gradient u p.1) 2 (μ₁.prod μ₂) := by
      have hnorm : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          ‖W1p.gradient u p.1‖ * |W1p.value v p.2|) 2 (μ₁.prod μ₂) :=
        (Lp.memLp (W1p.gradient u)).norm.mul_prod (Lp.memLp (W1p.value v)).norm
      refine hnorm.mono' hm1 (.of_forall fun p ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have hm2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          W1p.value u p.1 • W1p.gradient v p.2) (μ₁.prod μ₂) :=
      ((Lp.aestronglyMeasurable (W1p.value u)).comp_fst (ν := μ₂)).smul
        ((Lp.aestronglyMeasurable (W1p.gradient v)).comp_snd (μ := μ₁))
    have h2 : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        W1p.value u p.1 • W1p.gradient v p.2) 2 (μ₁.prod μ₂) := by
      have hnorm : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          |W1p.value u p.1| * ‖W1p.gradient v p.2‖) 2 (μ₁.prod μ₂) :=
        (Lp.memLp (W1p.value u)).norm.mul_prod (Lp.memLp (W1p.gradient v)).norm
      refine hnorm.mono' hm2 (.of_forall fun p ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hpair : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        (W1p.value v p.2 • W1p.gradient u p.1, W1p.value u p.1 • W1p.gradient v p.2))
        2 (μ₁.prod μ₂) := by
      refine (h1.norm.add h2.norm).mono' (hm1.prodMk hm2) (.of_forall fun p ↦ ?_)
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact Φ.toContinuousLinearMap.comp_memLp' hpair
  have hG_memLp : MemLp (fun z ↦ G_prod (Ψ z)) 2 μ₁₂ :=
    hG_prod_memLp.comp_measurePreserving hmp_Ψ
  let gradLp : Lp (EuclideanSpace ℝ (Fin (n₁ + n₂))) 2 μ₁₂ := hG_memLp.toLp _
  -- Verify `HasWeakFDerivOn` via Fubini on smooth compactly supported test functions.
  have hweak : HasWeakFDerivOn volume (prodOpen Ω₁ Ω₂) (valLp : _ → ℝ)
      (fun z ↦ innerSL ℝ (gradLp z)) := by
    refine (hasWeakFDerivOn_iff.mpr fun h ↦ ?_).congr_ae hval_ae.symm |>.congr_ae_deriv (by
      filter_upwards [hG_memLp.coeFn_toLp] with z hz
      rw [hz])
    have hloc_val : LocallyIntegrableOn (fun z ↦ W1p.value u (Ψ z).1 * W1p.value v (Ψ z).2)
        (prodOpen Ω₁ Ω₂ : Set _) volume :=
      (Lp.locallyIntegrableOn valLp (by norm_num)).congr hval_ae
    have hloc_grad : LocallyIntegrableOn (fun z ↦ (innerSL ℝ (G_prod (Ψ z))) h)
        (prodOpen Ω₁ Ω₂ : Set _) volume := by
      have hm : MemLp (fun z ↦ (innerSL ℝ (G_prod (Ψ z))) h) 2 μ₁₂ :=
        ((innerSL ℝ h).comp_memLp' hG_memLp).ae_eq (.of_forall fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm])
      exact (Lp.locallyIntegrableOn (hm.toLp _) (by norm_num)).congr hm.coeFn_toLp
    rw [hasWeakLineDerivOn_iff hloc_val hloc_grad]
    intro φ hφ hφc hφs
    set h₁ : EuclideanSpace ℝ (Fin n₁) := (Ψ h).1
    set h₂ : EuclideanSpace ℝ (Fin n₂) := (Ψ h).2
    have hh_eq : h = Φ (h₁, h₂) := (Φ.apply_symm_apply h).symm
    have hsplit_h : h = Φ (h₁, 0) + Φ (0, h₂) := by
      rw [hh_eq, ← map_add]; simp
    -- Compact subsets of `Ω₁` and `Ω₂` containing the projections of `tsupport φ`.
    have hK_prod : IsCompact (Ψ '' tsupport φ) := hφc.isCompact.image Ψ.continuous
    have hK₁ : IsCompact (Prod.fst '' (Ψ '' tsupport φ)) :=
      hK_prod.image continuous_fst
    have hK₂ : IsCompact (Prod.snd '' (Ψ '' tsupport φ)) :=
      hK_prod.image continuous_snd
    have hK₁_sub : Prod.fst '' (Ψ '' tsupport φ) ⊆ (Ω₁ : Set _) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (hφs hz).1
    have hK₂_sub : Prod.snd '' (Ψ '' tsupport φ) ⊆ (Ω₂ : Set _) := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (hφs hz).2
    have hφ_out (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) (hz : z ∉ (prodOpen Ω₁ Ω₂ : Set _)) :
        φ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hφs hmem)
    have hdφ_out (v₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))) (z : EuclideanSpace ℝ (Fin (n₁ + n₂)))
        (hz : z ∉ (prodOpen Ω₁ Ω₂ : Set _)) :
        lineDeriv ℝ φ z v₀ = 0 :=
      lineDeriv_of_notMem_tsupport (fun hmem ↦ hz (hφs hmem)) v₀
    -- Slice `x ↦ φ (Φ (x, y))` integration by parts in `x` for every `y ∈ Ω₂`.
    have hibp₁ (y : EuclideanSpace ℝ (Fin n₂)) :
        ∫ x, lineDeriv ℝ φ (Φ (x, y)) (Φ (h₁, 0)) * W1p.value u x =
          -∫ x, φ (Φ (x, y)) * ⟪W1p.gradient u x, h₁⟫_ℝ := by
      let ψ : EuclideanSpace ℝ (Fin n₁) → ℝ := fun x ↦ φ (Φ (x, y))
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
        hφ.comp (Φ.contDiff.comp (contDiff_id.prodMk contDiff_const))
      have hψ_supp : tsupport ψ ⊆ Prod.fst '' (Ψ '' tsupport φ) := by
        refine closure_minimal ?_ hK₁.isClosed
        intro x hx
        have hmem : Φ (x, y) ∈ tsupport φ := subset_closure hx
        exact ⟨(x, y), ⟨Φ (x, y), hmem, Φ.symm_apply_apply (x, y)⟩, rfl⟩
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact hK₁ (subset_closure.trans hψ_supp)
      have hψ_sub : tsupport ψ ⊆ (Ω₁ : Set _) := hψ_supp.trans hK₁_sub
      have hld : ∀ x, lineDeriv ℝ ψ x h₁ = lineDeriv ℝ φ (Φ (x, y)) (Φ (h₁, 0)) := fun x ↦ by
        have h1 : HasFDerivAt (fun x' ↦ Φ (x', y))
            (Φ.toContinuousLinearMap.comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
                (EuclideanSpace ℝ (Fin n₂)))) x := by
          have hbase := Φ.hasFDerivAt.comp x
            ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
          have heq : Φ.toContinuousLinearMap.comp
                ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n₁))).prod 0) =
              Φ.toContinuousLinearMap.comp
                (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
                  (EuclideanSpace ℝ (Fin n₂))) := by
            ext v; simp
          rwa [heq] at hbase
        have h2 : HasFDerivAt ψ ((fderiv ℝ φ (Φ (x, y))).comp
            (Φ.toContinuousLinearMap.comp
              (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
                (EuclideanSpace ℝ (Fin n₂))))) x :=
          (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x h1
        rw [h2.hasLineDerivAt h₁ |>.lineDeriv,
          ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt
            (Φ (h₁, 0))).lineDeriv]
        simp
      have hw := (hasWeakLineDerivOn_iff
        (W1p.hasWeakFDerivOn u).locallyIntegrableOn
        ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn h₁).locallyIntegrableOn_deriv).mp
        ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn h₁) ψ hψ_cd hψ_cs hψ_sub
      simpa only [hld, smul_eq_mul, innerSL_apply_apply] using hw
    -- Slice `y ↦ φ (Φ (x, y))` integration by parts in `y` for every `x ∈ Ω₁`.
    have hibp₂ (x : EuclideanSpace ℝ (Fin n₁)) :
        ∫ y, lineDeriv ℝ φ (Φ (x, y)) (Φ (0, h₂)) * W1p.value v y =
          -∫ y, φ (Φ (x, y)) * ⟪W1p.gradient v y, h₂⟫_ℝ := by
      let ψ : EuclideanSpace ℝ (Fin n₂) → ℝ := fun y ↦ φ (Φ (x, y))
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
        hφ.comp (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id))
      have hψ_supp : tsupport ψ ⊆ Prod.snd '' (Ψ '' tsupport φ) := by
        refine closure_minimal ?_ hK₂.isClosed
        intro y hy
        have hmem : Φ (x, y) ∈ tsupport φ := subset_closure hy
        exact ⟨(x, y), ⟨Φ (x, y), hmem, Φ.symm_apply_apply (x, y)⟩, rfl⟩
      have hψ_cs : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact hK₂ (subset_closure.trans hψ_supp)
      have hψ_sub : tsupport ψ ⊆ (Ω₂ : Set _) := hψ_supp.trans hK₂_sub
      have hld : ∀ y, lineDeriv ℝ ψ y h₂ = lineDeriv ℝ φ (Φ (x, y)) (Φ (0, h₂)) := fun y ↦ by
        have h1 : HasFDerivAt (fun y' ↦ Φ (x, y'))
            (Φ.toContinuousLinearMap.comp
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
                (EuclideanSpace ℝ (Fin n₂)))) y := by
          have hbase := Φ.hasFDerivAt.comp y
            ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
          have heq : Φ.toContinuousLinearMap.comp
                ((0 : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₁)).prod
                  (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n₂)))) =
              Φ.toContinuousLinearMap.comp
                (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
                  (EuclideanSpace ℝ (Fin n₂))) := by
            ext v; simp
          rwa [heq] at hbase
        have h2 : HasFDerivAt ψ ((fderiv ℝ φ (Φ (x, y))).comp
            (Φ.toContinuousLinearMap.comp
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
                (EuclideanSpace ℝ (Fin n₂))))) y :=
          (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y h1
        rw [h2.hasLineDerivAt h₂ |>.lineDeriv,
          ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt
            (Φ (0, h₂))).lineDeriv]
        simp
      have hw := (hasWeakLineDerivOn_iff
        (W1p.hasWeakFDerivOn v).locallyIntegrableOn
        ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn h₂).locallyIntegrableOn_deriv).mp
        ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn h₂) ψ hψ_cd hψ_cs hψ_sub
      simpa only [hld, smul_eq_mul, innerSL_apply_apply] using hw
    -- Pull integrals to `(Ω₁ × Ω₂)` using `measurePreserving_prodAppendCLE` and apply Fubini.
    have hint_φ : ∀ (v₀ : EuclideanSpace ℝ (Fin (n₁ + n₂))),
        Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          lineDeriv ℝ φ (Φ p) v₀ * (W1p.value u p.1 * W1p.value v p.2)) (μ₁.prod μ₂) := by
      intro v₀
      have hbd_c : Continuous (fun z ↦ lineDeriv ℝ φ z v₀) :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun z ↦
          (((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.hasLineDerivAt
            v₀).lineDeriv).symm
      have hcs : HasCompactSupport (fun z ↦ lineDeriv ℝ φ z v₀) :=
        HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (lineDeriv_of_notMem_tsupport hnot v₀)
      have hmem_d : MemLp (fun p ↦ lineDeriv ℝ φ (Φ p) v₀) 2 (μ₁.prod μ₂) :=
        ((hbd_c.memLp_of_hasCompactSupport hcs).restrict _).comp_measurePreserving hmp_Φ
      exact hmem_d.integrable_mul ((Lp.memLp (W1p.value u)).mul_prod (Lp.memLp (W1p.value v)))
    have hint_g1 : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        φ (Φ p) * (W1p.value v p.2 * ⟪W1p.gradient u p.1, h₁⟫_ℝ)) (μ₁.prod μ₂) := by
      have hmem_φ : MemLp (fun p ↦ φ (Φ p)) 2 (μ₁.prod μ₂) :=
        ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _).comp_measurePreserving hmp_Φ
      have hmem_g1 : MemLp (fun x ↦ ⟪W1p.gradient u x, h₁⟫_ℝ) 2 μ₁ :=
        ((innerSL ℝ h₁).comp_memLp' (Lp.memLp (W1p.gradient u))).ae_eq
          (.of_forall fun x ↦ by
            rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
      have hmem_uv : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          ⟪W1p.gradient u p.1, h₁⟫_ℝ * W1p.value v p.2) 2 (μ₁.prod μ₂) :=
        hmem_g1.mul_prod (Lp.memLp (W1p.value v))
      exact (hmem_φ.integrable_mul hmem_uv).congr (.of_forall fun p ↦ by
        simp only [Pi.mul_apply]; ring)
    have hint_g2 : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        φ (Φ p) * (W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ)) (μ₁.prod μ₂) := by
      have hmem_φ : MemLp (fun p ↦ φ (Φ p)) 2 (μ₁.prod μ₂) :=
        ((hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _).comp_measurePreserving hmp_Φ
      have hmem_g2 : MemLp (fun y ↦ ⟪W1p.gradient v y, h₂⟫_ℝ) 2 μ₂ :=
        ((innerSL ℝ h₂).comp_memLp' (Lp.memLp (W1p.gradient v))).ae_eq
          (.of_forall fun y ↦ by
            rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
      have hmem_uv : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ) 2 (μ₁.prod μ₂) :=
        (Lp.memLp (W1p.value u)).mul_prod hmem_g2
      exact (hmem_φ.integrable_mul hmem_uv).congr (.of_forall fun p ↦ by simp only [Pi.mul_apply])
    have hI1 : ∫ p, lineDeriv ℝ φ (Φ p) (Φ (h₁, 0)) * (W1p.value u p.1 * W1p.value v p.2)
          ∂(μ₁.prod μ₂) =
        -∫ p, φ (Φ p) * (W1p.value v p.2 * ⟪W1p.gradient u p.1, h₁⟫_ℝ) ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ (hint_φ (Φ (h₁, 0))), integral_prod_symm _ hint_g1, ← integral_neg]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hleft : (∫ x, lineDeriv ℝ φ (Φ (x, y)) (Φ (h₁, 0)) *
            (W1p.value u x * W1p.value v y) ∂μ₁) =
          W1p.value v y * ∫ x, lineDeriv ℝ φ (Φ (x, y)) (Φ (h₁, 0)) * W1p.value u x := by
        rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have : Φ (x, y) ∉ (prodOpen Ω₁ Ω₂ : Set _) := fun hmem ↦ hx (by
            have h1 := hmem.1; simpa [Φ, Ψ] using h1)
          simp [hdφ_out _ _ this]]
        congr 1; ext x; ring
      have hright : (∫ x, φ (Φ (x, y)) * (W1p.value v y * ⟪W1p.gradient u x, h₁⟫_ℝ) ∂μ₁) =
          W1p.value v y * ∫ x, φ (Φ (x, y)) * ⟪W1p.gradient u x, h₁⟫_ℝ := by
        rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have : Φ (x, y) ∉ (prodOpen Ω₁ Ω₂ : Set _) := fun hmem ↦ hx (by
            have h1 := hmem.1; simpa [Φ, Ψ] using h1)
          simp [hφ_out _ this]]
        congr 1; ext x; ring
      dsimp only
      rw [hleft, hright, hibp₁ y]; ring
    have hI2 : ∫ p, lineDeriv ℝ φ (Φ p) (Φ (0, h₂)) * (W1p.value u p.1 * W1p.value v p.2)
          ∂(μ₁.prod μ₂) =
        -∫ p, φ (Φ p) * (W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ) ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ (hint_φ (Φ (0, h₂))), integral_prod _ hint_g2, ← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hleft : (∫ y, lineDeriv ℝ φ (Φ (x, y)) (Φ (0, h₂)) *
            (W1p.value u x * W1p.value v y) ∂μ₂) =
          W1p.value u x * ∫ y, lineDeriv ℝ φ (Φ (x, y)) (Φ (0, h₂)) * W1p.value v y := by
        rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have : Φ (x, y) ∉ (prodOpen Ω₁ Ω₂ : Set _) := fun hmem ↦ hy (by
            have h2 := hmem.2; simpa [Φ, Ψ] using h2)
          simp [hdφ_out _ _ this]]
        congr 1; ext y; ring
      have hright : (∫ y, φ (Φ (x, y)) * (W1p.value u x * ⟪W1p.gradient v y, h₂⟫_ℝ) ∂μ₂) =
          W1p.value u x * ∫ y, φ (Φ (x, y)) * ⟪W1p.gradient v y, h₂⟫_ℝ := by
        rw [← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          have : Φ (x, y) ∉ (prodOpen Ω₁ Ω₂ : Set _) := fun hmem ↦ hy (by
            have h2 := hmem.2; simpa [Φ, Ψ] using h2)
          simp [hφ_out _ this]]
        congr 1; ext y; ring
      dsimp only
      rw [hleft, hright, hibp₂ x]; ring
    -- Transport back from `μ₁.prod μ₂` to `volume` on `ℝ^{n₁ + n₂}`.
    have hLHS : (∫ z, lineDeriv ℝ φ z h • (W1p.value u (Ψ z).1 * W1p.value v (Ψ z).2)) =
        ∫ p, lineDeriv ℝ φ (Φ p) h * (W1p.value u p.1 * W1p.value v p.2) ∂(μ₁.prod μ₂) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (prodOpen Ω₁ Ω₂ : Set _))
        fun z hz ↦ by simp [hdφ_out h z hz]]
      rw [← hmp_Φ.integral_comp Φ.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp [Φ, Ψ, smul_eq_mul]
    have hRHS : (∫ z, φ z • (innerSL ℝ (G_prod (Ψ z))) h) =
        ∫ p, φ (Φ p) * (W1p.value v p.2 * ⟪W1p.gradient u p.1, h₁⟫_ℝ +
          W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ) ∂(μ₁.prod μ₂) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (prodOpen Ω₁ Ω₂ : Set _))
        fun z hz ↦ by simp [hφ_out z hz]]
      rw [← hmp_Φ.integral_comp Φ.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [Φ, Ψ, G_prod, smul_eq_mul, innerSL_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
      rw [hh_eq, prodAppendCLE_inner, real_inner_smul_left, real_inner_smul_left]
    have hld_add : ∀ p, lineDeriv ℝ φ (Φ p) h =
        lineDeriv ℝ φ (Φ p) (Φ (h₁, 0)) + lineDeriv ℝ φ (Φ p) (Φ (0, h₂)) := fun p ↦ by
      have hd := (hφ.differentiable (by simp)).differentiableAt (x := Φ p)
      rw [hsplit_h, (hd.hasFDerivAt.hasLineDerivAt _).lineDeriv,
        (hd.hasFDerivAt.hasLineDerivAt _).lineDeriv,
        (hd.hasFDerivAt.hasLineDerivAt _).lineDeriv, map_add]
    rw [hLHS, hRHS]
    have hLsplit :
        (∫ p, lineDeriv ℝ φ (Φ p) h * (W1p.value u p.1 * W1p.value v p.2) ∂(μ₁.prod μ₂)) =
        (∫ p, lineDeriv ℝ φ (Φ p) (Φ (h₁, 0)) *
          (W1p.value u p.1 * W1p.value v p.2) ∂(μ₁.prod μ₂)) +
        (∫ p, lineDeriv ℝ φ (Φ p) (Φ (0, h₂)) *
          (W1p.value u p.1 * W1p.value v p.2) ∂(μ₁.prod μ₂)) := by
      rw [← integral_add (hint_φ (Φ (h₁, 0))) (hint_φ (Φ (0, h₂)))]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [hld_add p, add_mul]
    have hRsplit :
        (∫ p, φ (Φ p) * (W1p.value v p.2 * ⟪W1p.gradient u p.1, h₁⟫_ℝ +
          W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ) ∂(μ₁.prod μ₂)) =
        (∫ p, φ (Φ p) * (W1p.value v p.2 * ⟪W1p.gradient u p.1, h₁⟫_ℝ) ∂(μ₁.prod μ₂)) +
        (∫ p, φ (Φ p) * (W1p.value u p.1 * ⟪W1p.gradient v p.2, h₂⟫_ℝ) ∂(μ₁.prod μ₂)) := by
      rw [← integral_add hint_g1 hint_g2]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      ring
    rw [hLsplit, hRsplit, hI1, hI2]; ring
  exact ⟨W1p.mk valLp gradLp hweak, W1p.value_mk _ _ _, by
    rw [W1p.gradient_mk]; exact hG_memLp.coeFn_toLp⟩

/-- Applying the weak Neumann eigenvalue equation to a `C¹` slice with `L²` value and gradient. -/
private lemma integral_gradient_slice_eq {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {u : W1p volume Ω 2} {μ : ℝ}
    (hu : ∀ w : W1p volume Ω 2, neumannDirichletBilin Ω u w = μ * neumannL2Bilin Ω u w)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hφ_cd : ContDiffOn ℝ 1 φ Ω)
    (hφ_sq : Integrable (fun x ↦ (φ x) ^ 2) (volume.restrict (Ω : Set _)))
    (hg_cont : ContinuousOn g Ω)
    (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) (volume.restrict (Ω : Set _)))
    (hfg : ∀ x ∈ (Ω : Set _), ∀ h, ⟪g x, h⟫_ℝ = fderiv ℝ φ x h) :
    ∫ x, ⟪W1p.gradient u x, g x⟫_ℝ ∂(volume.restrict (Ω : Set _)) =
      μ * ∫ x, W1p.value u x * φ x ∂(volume.restrict (Ω : Set _)) := by
  let μm := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hφ_memLp : MemLp φ 2 μm :=
    (memLp_two_iff_integrable_sq (hφ_cd.continuousOn.aestronglyMeasurable
      Ω.isOpen.measurableSet)).mpr hφ_sq
  have hg_memLp : MemLp g 2 μm :=
    (memLp_norm_iff (hg_cont.aestronglyMeasurable Ω.isOpen.measurableSet)).mp
      ((memLp_two_iff_integrable_sq (hg_cont.norm.aestronglyMeasurable
        Ω.isOpen.measurableSet)).mpr hg_sq)
  have hweak : HasWeakFDerivOn volume Ω φ (fun x ↦ innerSL ℝ (g x)) := by
    have hcl := hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω) hφ_cd
    refine hcl.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hgrad : gradient φ x = g x := by
      have hdiff : DifferentiableAt ℝ φ x :=
        (hφ_cd.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)
      have hhas : HasGradientAt φ (g x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hdiff.hasFDerivAt using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, hfg x hx v]
      exact hhas.gradient
    rw [hgrad]
  let w : W1p volume Ω 2 := W1p.mk (hφ_memLp.toLp _) (hg_memLp.toLp _)
    ((hweak.congr_ae hφ_memLp.coeFn_toLp.symm).congr_ae_deriv (by
      filter_upwards [hg_memLp.coeFn_toLp] with x hx; rw [hx]))
  have htest := hu w
  rw [neumannDirichletBilin_apply, neumannL2Bilin_apply, L2.inner_def, L2.inner_def] at htest
  have hL_eq : ∫ x, ⟪W1p.gradient u x, W1p.gradient w x⟫_ℝ ∂μm =
      ∫ x, ⟪W1p.gradient u x, g x⟫_ℝ ∂μm := by
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with x hx
    rw [W1p.gradient_mk, hx]
  have hR_eq : ∫ x, ⟪W1p.value u x, W1p.value w x⟫_ℝ ∂μm =
      ∫ x, W1p.value u x * φ x ∂μm := by
    refine integral_congr_ae ?_
    filter_upwards [hφ_memLp.coeFn_toLp] with x hx
    rw [W1p.value_mk, hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply,
      conj_trivial, mul_comm]
  rw [← hL_eq, ← hR_eq]
  exact htest

/-- Tensor product of weak Neumann eigenfunctions on `Ω₁` and `Ω₂` is a weak Neumann eigenfunction
on `prodOpen Ω₁ Ω₂` with eigenvalue `μ₁ + μ₂`. -/
private theorem integrable_prod_value_inner_grad_fst
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (u : W1p volume Ω₁ 2) (v : W1p volume Ω₂ 2)
    {gx : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₁)}
    (hgx : MemLp gx 2
      ((volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))).prod
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        W1p.value v p.2 * ⟪W1p.gradient u p.1, gx p⟫_ℝ)
      ((volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))).prod
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))))) := by
  set μ₁m := volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
  set μ₂m := volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))
  have hm1 : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      W1p.value v p.2 • W1p.gradient u p.1) 2 (μ₁m.prod μ₂m) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          W1p.value v p.2 • W1p.gradient u p.1) (μ₁m.prod μ₂m) :=
      ((Lp.aestronglyMeasurable (W1p.value v)).comp_snd (μ := μ₁m)).smul
        ((Lp.aestronglyMeasurable (W1p.gradient u)).comp_fst (ν := μ₂m))
    have hnorm : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖W1p.gradient u p.1‖ * ‖W1p.value v p.2‖) 2 (μ₁m.prod μ₂m) :=
      (Lp.memLp (W1p.gradient u)).norm.mul_prod (Lp.memLp (W1p.value v)).norm
    refine hnorm.mono' hm (.of_forall fun p ↦ ?_)
    rw [norm_smul, mul_comm]
  exact (hm1.integrable_inner hgx).congr (.of_forall fun p ↦ real_inner_smul_left _ _ _)

private theorem integrable_prod_value_inner_grad_snd
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (u : W1p volume Ω₁ 2) (v : W1p volume Ω₂ 2)
    {gy : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂)}
    (hgy : MemLp gy 2
      ((volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))).prod
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        W1p.value u p.1 * ⟪W1p.gradient v p.2, gy p⟫_ℝ)
      ((volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))).prod
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))))) := by
  set μ₁m := volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
  set μ₂m := volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))
  have hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      W1p.value u p.1 • W1p.gradient v p.2) 2 (μ₁m.prod μ₂m) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          W1p.value u p.1 • W1p.gradient v p.2) (μ₁m.prod μ₂m) :=
      ((Lp.aestronglyMeasurable (W1p.value u)).comp_fst (ν := μ₂m)).smul
        ((Lp.aestronglyMeasurable (W1p.gradient v)).comp_snd (μ := μ₁m))
    have hnorm : MemLp (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        ‖W1p.value u p.1‖ * ‖W1p.gradient v p.2‖) 2 (μ₁m.prod μ₂m) :=
      (Lp.memLp (W1p.value u)).norm.mul_prod (Lp.memLp (W1p.gradient v)).norm
    refine hnorm.mono' hm (.of_forall fun p ↦ ?_)
    rw [norm_smul]
  exact (hm2.integrable_inner hgy).congr (.of_forall fun p ↦ real_inner_smul_left _ _ _)

private theorem neumannDirichletBilin_prodMul_eq_smooth
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    {u : W1p volume Ω₁ 2} {v : W1p volume Ω₂ 2} {μ₁ μ₂ : ℝ}
    (hu : ∀ w₁ : W1p volume Ω₁ 2, neumannDirichletBilin Ω₁ u w₁ = μ₁ * neumannL2Bilin Ω₁ u w₁)
    (hv : ∀ w₂ : W1p volume Ω₂ 2, neumannDirichletBilin Ω₂ v w₂ = μ₂ * neumannL2Bilin Ω₂ v w₂)
    {uv : W1p volume (prodOpen Ω₁ Ω₂) 2}
    (huv_val : W1p.value uv =
      Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
        (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
        (Lp.prodMul (W1p.value u) (W1p.value v)))
    (huv_grad : W1p.gradient uv =ᵐ[volume.restrict (prodOpen Ω₁ Ω₂ : Set _)]
      fun z ↦ prodAppendCLE n₁ n₂
        (W1p.value v ((prodAppendCLE n₁ n₂).symm z).2 •
            W1p.gradient u ((prodAppendCLE n₁ n₂).symm z).1,
         W1p.value u ((prodAppendCLE n₁ n₂).symm z).1 •
            W1p.gradient v ((prodAppendCLE n₁ n₂).symm z).2))
    (w' : W1p volume (prodOpen Ω₁ Ω₂) 2)
    (f : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℝ)
    (hf1 : ContDiffOn ℝ 1 f (prodOpen Ω₁ Ω₂))
    (hwf : (W1p.value w' : _ → ℝ) =ᵐ[volume.restrict
      (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))] f) :
    ⟪W1p.gradient uv, W1p.gradient w'⟫_ℝ = (μ₁ + μ₂) * ⟪W1p.value uv, W1p.value w'⟫_ℝ := by
  let Φ := prodAppendCLE n₁ n₂
  let Ψ := (prodAppendCLE n₁ n₂).symm
  let μ₁m := volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
  let μ₂m := volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))
  let μ₁₂ := volume.restrict (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))
  have hmp_Φ : MeasurePreserving Φ (μ₁m.prod μ₂m) μ₁₂ :=
    measurePreserving_prodAppendCLE_restrict Ω₁ Ω₂
  have hmp_Ψ : MeasurePreserving Ψ μ₁₂ (μ₁m.prod μ₂m) :=
    measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂
  have hfd : ∀ z ∈ (prodOpen Ω₁ Ω₂ : Set _), DifferentiableAt ℝ f z := fun z hz ↦
    (hf1.differentiableOn one_ne_zero z hz).differentiableAt
      ((prodOpen Ω₁ Ω₂).isOpen.mem_nhds hz)
  have hgrad_w' : ∀ᵐ z ∂μ₁₂, innerSL ℝ (W1p.gradient w' z) = fderiv ℝ f z :=
    ((W1p.hasWeakFDerivOn w').congr_ae hwf).ae_eq_fderiv
      ((hf1.continuousOn_fderiv_of_isOpen (prodOpen Ω₁ Ω₂).isOpen le_rfl).locallyIntegrableOn
        (prodOpen Ω₁ Ω₂).isOpen.measurableSet) hfd
  let F : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → ℝ := fun p ↦ f (Φ p)
  let gx : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) := fun p ↦
    (Ψ ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ p)))).1
  let gy : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₂) := fun p ↦
    (Ψ ((InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ p)))).2
  have hgx_inner (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂))
      (h₁ : EuclideanSpace ℝ (Fin n₁)) :
      ⟪gx (x, y), h₁⟫_ℝ = fderiv ℝ f (Φ (x, y)) (Φ (h₁, 0)) := by
    have h1 : ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ (x, y))), Φ (h₁, 0)⟫_ℝ =
        fderiv ℝ f (Φ (x, y)) (Φ (h₁, 0)) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h1]
    set g := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ (x, y)))
    have hg : g = Φ (Ψ g) := (Φ.apply_symm_apply g).symm
    conv_rhs => rw [hg, prodAppendCLE_inner]
    simp [gx, g]
  have hgy_inner (x : EuclideanSpace ℝ (Fin n₁)) (y : EuclideanSpace ℝ (Fin n₂))
      (h₂ : EuclideanSpace ℝ (Fin n₂)) :
      ⟪gy (x, y), h₂⟫_ℝ = fderiv ℝ f (Φ (x, y)) (Φ (0, h₂)) := by
    have h1 : ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ (x, y))), Φ (0, h₂)⟫_ℝ =
        fderiv ℝ f (Φ (x, y)) (Φ (0, h₂)) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h1]
    set g := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ (x, y)))
    have hg : g = Φ (Ψ g) := (Φ.apply_symm_apply g).symm
    conv_rhs => rw [hg, prodAppendCLE_inner]
    simp [gy, g]
  have hF_memLp : MemLp F 2 (μ₁m.prod μ₂m) :=
    ((Lp.memLp (W1p.value w')).ae_eq hwf).comp_measurePreserving hmp_Φ
  have hgrad_ae_prod : (fun p ↦ W1p.gradient w' (Φ p)) =ᵐ[μ₁m.prod μ₂m]
      fun p ↦ Φ (gx p, gy p) := by
    filter_upwards [hmp_Φ.quasiMeasurePreserving.ae hgrad_w'] with p hp
    have h1 : W1p.gradient w' (Φ p) =
        (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (Φ p)) := by
      apply (InnerProductSpace.toDual ℝ _).injective
      ext v₀
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun T : EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] ℝ ↦ T v₀) hp
    rw [h1]
    exact (Φ.apply_symm_apply _).symm
  have hpair_memLp : MemLp (fun p ↦ (gx p, gy p)) 2 (μ₁m.prod μ₂m) := by
    have hG_lp : MemLp (fun p ↦ Φ (gx p, gy p)) 2 (μ₁m.prod μ₂m) :=
      ((Lp.memLp (W1p.gradient w')).comp_measurePreserving hmp_Φ).ae_eq hgrad_ae_prod
    exact (Ψ.toContinuousLinearMap.comp_memLp' hG_lp).ae_eq
      (.of_forall fun p ↦ Φ.symm_apply_apply _)
  have hgx_memLp : MemLp gx 2 (μ₁m.prod μ₂m) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n₁))
      (EuclideanSpace ℝ (Fin n₂))).comp_memLp' hpair_memLp
  have hgy_memLp : MemLp gy 2 (μ₁m.prod μ₂m) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n₁))
      (EuclideanSpace ℝ (Fin n₂))).comp_memLp' hpair_memLp
  have hF_sq : Integrable (fun p ↦ (F p) ^ 2) (μ₁m.prod μ₂m) := hF_memLp.integrable_sq
  have hgx_sq : Integrable (fun p ↦ ‖gx p‖ ^ 2) (μ₁m.prod μ₂m) := hgx_memLp.norm.integrable_sq
  have hgy_sq : Integrable (fun p ↦ ‖gy p‖ ^ 2) (μ₁m.prod μ₂m) := hgy_memLp.norm.integrable_sq
  have hcd_fderiv : ContinuousOn (fderiv ℝ f) (prodOpen Ω₁ Ω₂) :=
    hf1.continuousOn_fderiv_of_isOpen (prodOpen Ω₁ Ω₂).isOpen le_rfl
  have hslice₁ : ∀ᵐ y ∂μ₂m,
      ∫ x, ⟪W1p.gradient u x, gx (x, y)⟫_ℝ ∂μ₁m = μ₁ * ∫ x, W1p.value u x * F (x, y) ∂μ₁m := by
    filter_upwards [hF_sq.prod_left_ae, hgx_sq.prod_left_ae,
      ae_restrict_mem Ω₂.isOpen.measurableSet] with y hyF hygx hyΩ₂
    have hmap : Set.MapsTo (fun x ↦ Φ (x, y)) Ω₁ (prodOpen Ω₁ Ω₂) := fun x hx ↦ by
      change Ψ (Φ (x, y)) ∈ (Ω₁ : Set _) ×ˢ (Ω₂ : Set _); simp [Φ, Ψ, hx, hyΩ₂]
    refine integral_gradient_slice_eq hu
      (hf1.comp (Φ.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn hmap)
      hyF
      ((continuous_fst.comp (Ψ.continuous.comp
        (InnerProductSpace.toDual ℝ _).symm.continuous)).comp_continuousOn
        (hcd_fderiv.comp (Φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
          hmap))
      hygx fun x hx h₁ ↦ ?_
    have h1 : HasFDerivAt (fun x' ↦ Φ (x', y))
        (Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
            (EuclideanSpace ℝ (Fin n₂)))) x := by
      have hbase := Φ.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
      have heq : Φ.toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n₁))).prod 0) =
          Φ.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
              (EuclideanSpace ℝ (Fin n₂))) := by
        ext v; simp
      rwa [heq] at hbase
    have h2 : HasFDerivAt (fun x' ↦ F (x', y)) ((fderiv ℝ f (Φ (x, y))).comp
        (Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁))
            (EuclideanSpace ℝ (Fin n₂))))) x :=
      (hfd (Φ (x, y)) (hmap hx)).hasFDerivAt.comp x h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe, hgx_inner x y h₁]
  have hslice₂ : ∀ᵐ x ∂μ₁m,
      ∫ y, ⟪W1p.gradient v y, gy (x, y)⟫_ℝ ∂μ₂m = μ₂ * ∫ y, W1p.value v y * F (x, y) ∂μ₂m := by
    filter_upwards [hF_sq.prod_right_ae, hgy_sq.prod_right_ae,
      ae_restrict_mem Ω₁.isOpen.measurableSet] with x hxF hxgy hxΩ₁
    have hmap : Set.MapsTo (fun y ↦ Φ (x, y)) Ω₂ (prodOpen Ω₁ Ω₂) := fun y hy ↦ by
      change Ψ (Φ (x, y)) ∈ (Ω₁ : Set _) ×ˢ (Ω₂ : Set _); simp [Φ, Ψ, hxΩ₁, hy]
    refine integral_gradient_slice_eq hv
      (hf1.comp (Φ.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn hmap)
      hxF
      ((continuous_snd.comp (Ψ.continuous.comp
        (InnerProductSpace.toDual ℝ _).symm.continuous)).comp_continuousOn
        (hcd_fderiv.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          hmap))
      hxgy fun y hy h₂ ↦ ?_
    have h1 : HasFDerivAt (fun y' ↦ Φ (x, y'))
        (Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
            (EuclideanSpace ℝ (Fin n₂)))) y := by
      have hbase := Φ.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
      have heq : Φ.toContinuousLinearMap.comp
            ((0 : EuclideanSpace ℝ (Fin n₂) →L[ℝ] EuclideanSpace ℝ (Fin n₁)).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n₂)))) =
          Φ.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
              (EuclideanSpace ℝ (Fin n₂))) := by
        ext v; simp
      rwa [heq] at hbase
    have h2 : HasFDerivAt (fun y' ↦ F (x, y')) ((fderiv ℝ f (Φ (x, y))).comp
        (Φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n₁))
            (EuclideanSpace ℝ (Fin n₂))))) y :=
      (hfd (Φ (x, y)) (hmap hy)).hasFDerivAt.comp y h1
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, hgy_inner x y h₂]
  have hint_uvF : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      (W1p.value u p.1 * W1p.value v p.2) * F p) (μ₁m.prod μ₂m) :=
    ((Lp.memLp (W1p.value u)).mul_prod (Lp.memLp (W1p.value v))).integrable_mul hF_memLp
  have hint_t1 := integrable_prod_value_inner_grad_fst u v hgx_memLp
  have hint_t2 := integrable_prod_value_inner_grad_snd u v hgy_memLp
  have hT1 : ∫ p, W1p.value v p.2 * ⟪W1p.gradient u p.1, gx p⟫_ℝ ∂(μ₁m.prod μ₂m) =
      μ₁ * ∫ p, (W1p.value u p.1 * W1p.value v p.2) * F p ∂(μ₁m.prod μ₂m) := by
    rw [integral_prod_symm _ hint_t1, integral_prod_symm _ hint_uvF, ← integral_const_mul]
    refine integral_congr_ae (hslice₁.mono fun y hy ↦ ?_)
    dsimp only
    rw [integral_const_mul, hy]
    have hpull : (∫ x, (W1p.value u x * W1p.value v y) * F (x, y) ∂μ₁m) =
        W1p.value v y * ∫ x, W1p.value u x * F (x, y) ∂μ₁m := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [hpull]; ring
  have hT2 : ∫ p, W1p.value u p.1 * ⟪W1p.gradient v p.2, gy p⟫_ℝ ∂(μ₁m.prod μ₂m) =
      μ₂ * ∫ p, (W1p.value u p.1 * W1p.value v p.2) * F p ∂(μ₁m.prod μ₂m) := by
    rw [integral_prod _ hint_t2, integral_prod _ hint_uvF, ← integral_const_mul]
    refine integral_congr_ae (hslice₂.mono fun x hx ↦ ?_)
    dsimp only
    rw [integral_const_mul, hx]
    have hpull : (∫ y, (W1p.value u x * W1p.value v y) * F (x, y) ∂μ₂m) =
        W1p.value u x * ∫ y, W1p.value v y * F (x, y) ∂μ₂m := by
      rw [← integral_const_mul]; congr 1; ext y; ring
    rw [hpull]; ring
  have hgrad_inner : ⟪W1p.gradient uv, W1p.gradient w'⟫_ℝ =
      (∫ p, W1p.value v p.2 * ⟪W1p.gradient u p.1, gx p⟫_ℝ ∂(μ₁m.prod μ₂m)) +
      (∫ p, W1p.value u p.1 * ⟪W1p.gradient v p.2, gy p⟫_ℝ ∂(μ₁m.prod μ₂m)) := by
    rw [L2.inner_def, ← hmp_Φ.integral_comp Φ.toHomeomorph.measurableEmbedding,
      ← integral_add hint_t1 hint_t2]
    refine integral_congr_ae ?_
    filter_upwards [hmp_Φ.quasiMeasurePreserving.ae huv_grad, hgrad_ae_prod] with p hp1 hp2
    rw [hp1, hp2, ContinuousLinearEquiv.symm_apply_apply, prodAppendCLE_inner,
      real_inner_smul_left, real_inner_smul_left]
  have hval_inner : ⟪W1p.value uv, W1p.value w'⟫_ℝ =
      ∫ p, (W1p.value u p.1 * W1p.value v p.2) * F p ∂(μ₁m.prod μ₂m) := by
    rw [L2.inner_def, ← hmp_Φ.integral_comp Φ.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae ?_
    have huv_ae : (W1p.value uv : _ → ℝ) =ᵐ[μ₁₂]
        fun z ↦ W1p.value u (Ψ z).1 * W1p.value v (Ψ z).2 := by
      rw [huv_val]
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul (W1p.value u) (W1p.value v))
        hmp_Ψ, hmp_Ψ.quasiMeasurePreserving.ae (Lp.coeFn_prodMul (W1p.value u) (W1p.value v))]
        with z h1 h2
      simp only [Lp.compMeasurePreservingₗᵢ_apply]
      rw [h1, Function.comp_apply, h2]
    filter_upwards [hmp_Φ.quasiMeasurePreserving.ae huv_ae,
      hmp_Φ.quasiMeasurePreserving.ae hwf] with p hp1 hp2
    rw [hp1, hp2, ContinuousLinearEquiv.symm_apply_apply, real_inner_eq_re_inner,
      RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
    ring
  rw [hgrad_inner, hval_inner, hT1, hT2]
  ring

private theorem neumannDirichletBilin_prodMul_eq
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    {u : W1p volume Ω₁ 2} {v : W1p volume Ω₂ 2} {μ₁ μ₂ : ℝ}
    (hu : ∀ w₁ : W1p volume Ω₁ 2, neumannDirichletBilin Ω₁ u w₁ = μ₁ * neumannL2Bilin Ω₁ u w₁)
    (hv : ∀ w₂ : W1p volume Ω₂ 2, neumannDirichletBilin Ω₂ v w₂ = μ₂ * neumannL2Bilin Ω₂ v w₂)
    {uv : W1p volume (prodOpen Ω₁ Ω₂) 2}
    (huv_val : W1p.value uv =
      Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
        (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
        (Lp.prodMul (W1p.value u) (W1p.value v)))
    (huv_grad : W1p.gradient uv =ᵐ[volume.restrict (prodOpen Ω₁ Ω₂ : Set _)]
      fun z ↦ prodAppendCLE n₁ n₂
        (W1p.value v ((prodAppendCLE n₁ n₂).symm z).2 •
            W1p.gradient u ((prodAppendCLE n₁ n₂).symm z).1,
         W1p.value u ((prodAppendCLE n₁ n₂).symm z).1 •
            W1p.gradient v ((prodAppendCLE n₁ n₂).symm z).2))
    (w : W1p volume (prodOpen Ω₁ Ω₂) 2) :
    neumannDirichletBilin (prodOpen Ω₁ Ω₂) uv w =
      (μ₁ + μ₂) * neumannL2Bilin (prodOpen Ω₁ Ω₂) uv w := by
  let L : W1p volume (prodOpen Ω₁ Ω₂) 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient uv)).comp W1p.gradient -
      (μ₁ + μ₂) • ((innerSL ℝ (W1p.value uv)).comp W1p.value)
  suffices hL0 : L w = 0 by
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul] at hL0
    simp only [neumannDirichletBilin_apply, neumannL2Bilin_apply]
    linarith
  have hmem_ker : w ∈ LinearMap.ker (L : W1p volume (prodOpen Ω₁ Ω₂) 2 →ₗ[ℝ] ℝ) :=
    closure_minimal (fun (w' : Wkp volume (prodOpen Ω₁ Ω₂) 2 1) hw' ↦ by
      obtain ⟨f, hf, hwf⟩ := hw'
      rw [Wkp.value_one] at hwf
      let w1 : W1p volume (prodOpen Ω₁ Ω₂) 2 := w'
      have heq := neumannDirichletBilin_prodMul_eq_smooth hu hv huv_val huv_grad w1 f
        (hf.of_le (by simp)) hwf
      have hLw : L w1 = 0 := by
        simp only [L, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
        linarith
      exact hLw)
      (ContinuousLinearMap.isClosed_ker L)
      (Wkp.dense_contDiffOn_representatives ENNReal.ofNat_ne_top 1 w)
  exact hmem_ker

/-! ### Tensor Orthonormal Basis, Compactness, and Product Counting Formula -/

/-- Tensor-product `HilbertBasis (ℕ × ℕ) ℝ (L²(Ω₁ × Ω₂))` from orthonormal bases of `L²(Ω₁)`
and `L²(Ω₂)`. -/
private theorem exists_tensor_hilbertBasis {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))))))
    (b₂ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))))) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℝ
        (Lp ℝ 2 (volume.restrict (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))))),
      ∀ p : ℕ × ℕ, b p =
        Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
          (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
          (Lp.prodMul (b₁ p.1) (b₂ p.2)) := by
  let Φ := prodAppendCLE n₁ n₂
  let Ψ := (prodAppendCLE n₁ n₂).symm
  let μ₁ := volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
  let μ₂ := volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))
  let μ₁₂ := volume.restrict (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))
  have hmp_Φ : MeasurePreserving Φ (μ₁.prod μ₂) μ₁₂ :=
    measurePreserving_prodAppendCLE_restrict Ω₁ Ω₂
  have hmp_Ψ : MeasurePreserving Ψ μ₁₂ (μ₁.prod μ₂) :=
    measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂
  let U : Lp ℝ 2 (μ₁.prod μ₂) ≃ₗᵢ[ℝ] Lp ℝ 2 μ₁₂ :=
    LinearIsometryEquiv.ofLinearIsometry
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Ψ hmp_Ψ)
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Φ hmp_Φ)
      (by
        ext1 f; refine Lp.ext ?_
        have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (⇑Φ) hmp_Φ f) hmp_Ψ
        have h2 := hmp_Ψ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hmp_Φ)
        filter_upwards [h1, h2] with z hz1 hz2
        change (Lp.compMeasurePreserving (⇑Ψ) hmp_Ψ (Lp.compMeasurePreserving (⇑Φ) hmp_Φ f)) z = f z
        rw [hz1, Function.comp_apply, hz2, Function.comp_apply, Φ.apply_symm_apply])
      (by
        ext1 f; refine Lp.ext ?_
        have h1 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (⇑Ψ) hmp_Ψ f) hmp_Φ
        have h2 := hmp_Φ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hmp_Ψ)
        filter_upwards [h1, h2] with p hp1 hp2
        change (Lp.compMeasurePreserving (⇑Φ) hmp_Φ (Lp.compMeasurePreserving (⇑Ψ) hmp_Ψ f)) p = f p
        rw [hp1, Function.comp_apply, hp2, Function.comp_apply, Φ.symm_apply_apply])
  let v : ℕ × ℕ → Lp ℝ 2 μ₁₂ := fun p ↦ U (Lp.prodMul (b₁ p.1) (b₂ p.2))
  have hortho : Orthonormal ℝ v := by
    have hinner (p q : ℕ × ℕ) : ⟪v p, v q⟫_ℝ = ⟪b₁ p.1, b₁ q.1⟫_ℝ * ⟪b₂ p.2, b₂ q.2⟫_ℝ := by
      simp only [v, U.inner_map_map, L2.inner_def]
      have hint : Integrable (fun xy : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
          (b₁ p.1 xy.1 * b₁ q.1 xy.1) * (b₂ p.2 xy.2 * b₂ q.2 xy.2)) (μ₁.prod μ₂) :=
        ((Lp.memLp (b₁ p.1)).integrable_mul (Lp.memLp (b₁ q.1))).mul_prod
          ((Lp.memLp (b₂ p.2)).integrable_mul (Lp.memLp (b₂ q.2)))
      have hcongr : ∫ xy, ⟪Lp.prodMul (b₁ p.1) (b₂ p.2) xy, Lp.prodMul (b₁ q.1) (b₂ q.2) xy⟫_ℝ
            ∂(μ₁.prod μ₂) =
          ∫ xy, (b₁ p.1 xy.1 * b₁ q.1 xy.1) * (b₂ p.2 xy.2 * b₂ q.2 xy.2) ∂(μ₁.prod μ₂) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_prodMul (b₁ p.1) (b₂ p.2),
          Lp.coeFn_prodMul (b₁ q.1) (b₂ q.2)] with xy h1 h2
        rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial]
        ring
      rw [hcongr, integral_prod_mul (f := fun x ↦ b₁ p.1 x * b₁ q.1 x)
        (g := fun y ↦ b₂ p.2 y * b₂ q.2 y)]
      congr 1 <;> refine integral_congr_ae (.of_forall fun _ ↦ by
        simp [RCLike.inner_apply, mul_comm])
    rw [orthonormal_iff_ite]
    intro p q
    rw [hinner]
    by_cases hpq : p = q
    · subst hpq; simp [b₁.orthonormal.1, b₂.orthonormal.1]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        rw [b₂.orthonormal.2 h2, mul_zero]
      · rw [b₁.orthonormal.2 h1, zero_mul]
  -- Completeness: any `g ∈ L²(Ω₁ × Ω₂)` orthogonal to all `v (i, j)` vanishes.
  have hcomplete : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hperp (i j : ℕ) : ⟪v (i, j), g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    set f : Lp ℝ 2 (μ₁.prod μ₂) := U.symm g
    suffices hf0 : f = 0 by
      have : g = U f := (U.apply_symm_apply g).symm
      rw [this, hf0, map_zero]
    -- For each `i`, `y ↦ ∫_x b₁ i x * f (x, y)` lies in `L²(Ω₂)` and is orthogonal to all `b₂ j`.
    have hslice0 (i : ℕ) : ∀ᵐ y ∂μ₂, ∫ x, b₁ i x * f (x, y) ∂μ₁ = 0 := by
      have hint_f : Integrable (fun xy ↦ (f xy) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
      have hint_prod (j : ℕ) :
          Integrable (fun xy : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
            (b₁ i xy.1 * b₂ j xy.2) * f xy) (μ₁.prod μ₂) :=
        ((Lp.memLp (b₁ i)).mul_prod (Lp.memLp (b₂ j))).integrable_mul (Lp.memLp f)
      -- Define `h(y) = ∫ x, b₁ i x * f (x, y) ∂μ₁` and show `h ∈ L²(Ω₂)`.
      let h : EuclideanSpace ℝ (Fin n₂) → ℝ := fun y ↦ ∫ x, b₁ i x * f (x, y) ∂μ₁
      have hh_meas : AEStronglyMeasurable h μ₂ :=
        ((Lp.aestronglyMeasurable (b₁ i)).comp_fst.mul
          (Lp.aestronglyMeasurable f)).prod_swap.integral_prod_right'
      have hh_sq : ∀ᵐ y ∂μ₂, (h y) ^ 2 ≤ ∫ x, (f (x, y)) ^ 2 ∂μ₁ := by
        filter_upwards [hint_f.prod_left_ae, (Lp.aestronglyMeasurable f).prodMk_right] with y hy hmy
        have hf_y : MemLp (fun x ↦ f (x, y)) 2 μ₁ :=
          (memLp_two_iff_integrable_sq hmy).mpr hy
        have hcs := abs_real_inner_le_norm (b₁ i) (hf_y.toLp _)
        rw [b₁.orthonormal.1 i, one_mul, Lp.norm_toLp] at hcs
        have hinner_eq : ⟪b₁ i, hf_y.toLp _⟫_ℝ = h y := by
          rw [L2.inner_def]
          refine integral_congr_ae (hf_y.coeFn_toLp.mono fun x hx ↦ by
            dsimp only
            rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
              mul_comm])
        rw [hinner_eq] at hcs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [sq_abs, ← Lp.norm_toLp (fun x ↦ f (x, y)) hf_y] at hsq
        have hnorm_sq : ‖hf_y.toLp _‖ ^ 2 = ∫ x, (f (x, y)) ^ 2 ∂μ₁ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (hf_y.coeFn_toLp.mono fun x hx ↦ by
            dsimp only
            rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
              sq])
        rwa [hnorm_sq] at hsq
      have hh_memLp : MemLp h 2 μ₂ := by
        rw [memLp_two_iff_integrable_sq hh_meas]
        exact hint_f.integral_prod_right.mono' (hh_meas.pow 2) (hh_sq.mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy)
      have hh_ortho (j : ℕ) : ⟪b₂ j, hh_memLp.toLp h⟫_ℝ = 0 := by
        have h0 := hperp i j
        have hUeq : ⟪v (i, j), g⟫_ℝ = ⟪Lp.prodMul (b₁ i) (b₂ j), f⟫_ℝ := by
          simpa [v, f] using (U.symm.inner_map_map (v (i, j)) g).symm
        rw [hUeq, L2.inner_def] at h0
        have hcongr : ∫ xy, ⟪Lp.prodMul (b₁ i) (b₂ j) xy, f xy⟫_ℝ ∂(μ₁.prod μ₂) =
            ∫ xy, (b₁ i xy.1 * b₂ j xy.2) * f xy ∂(μ₁.prod μ₂) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_prodMul (b₁ i) (b₂ j)] with xy hxy
          rw [hxy, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
            mul_comm]
        rw [hcongr, integral_prod_symm _ (hint_prod j)] at h0
        rw [L2.inner_def]
        calc ∫ y, ⟪b₂ j y, (hh_memLp.toLp h) y⟫_ℝ ∂μ₂
            = ∫ y, b₂ j y * h y ∂μ₂ :=
              integral_congr_ae (hh_memLp.coeFn_toLp.mono fun y hy ↦ by
                dsimp only
                rw [hy, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply,
                  conj_trivial, mul_comm])
          _ = ∫ y, ∫ x, (b₁ i x * b₂ j y) * f (x, y) ∂μ₁ ∂μ₂ := by
              refine integral_congr_ae (.of_forall fun y ↦ ?_)
              dsimp only [h]
              rw [← integral_const_mul]
              congr 1; ext x; ring
          _ = 0 := h0
      have hh_lp0 : hh_memLp.toLp h = 0 := by
        apply b₂.repr.injective
        ext j
        rw [map_zero, FunLike.coe_zero, Pi.zero_apply, b₂.repr_apply_apply, hh_ortho j]
      filter_upwards [hh_memLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ₂] with y hy1 hy2
      dsimp only [h] at hy1
      rw [← hy1, hh_lp0, hy2, Pi.zero_apply]
    -- Combine across all `i : ℕ`: for a.e. `y`, `f(·, y) = 0` a.e., hence `‖f‖² = 0`.
    have hint_f : Integrable (fun xy ↦ (f xy) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
    have hnorm0 : ∫ xy, (f xy) ^ 2 ∂(μ₁.prod μ₂) = 0 := by
      rw [integral_prod_symm _ hint_f]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_all_iff.mpr hslice0, hint_f.prod_left_ae,
        (Lp.aestronglyMeasurable f).prodMk_right] with y hy0 hyint hmy
      have hf_y : MemLp (fun x ↦ f (x, y)) 2 μ₁ :=
        (memLp_two_iff_integrable_sq hmy).mpr hyint
      have hfy_zero : hf_y.toLp _ = 0 := by
        apply b₁.repr.injective
        ext i
        rw [map_zero, FunLike.coe_zero, Pi.zero_apply, b₁.repr_apply_apply, L2.inner_def]
        have hcongr : ∫ x, ⟪b₁ i x, (hf_y.toLp _) x⟫_ℝ ∂μ₁ = ∫ x, b₁ i x * f (x, y) ∂μ₁ :=
          integral_congr_ae (hf_y.coeFn_toLp.mono fun x hx ↦ by
            dsimp only
            rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
              mul_comm])
        rw [hcongr, hy0 i]
      have hnorm_eq : ∫ x, (f (x, y)) ^ 2 ∂μ₁ = ‖hf_y.toLp _‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hf_y.coeFn_toLp.mono fun x hx ↦ by
          dsimp only
          rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, sq])
      change ∫ x, (f (x, y)) ^ 2 ∂μ₁ = 0
      rw [hnorm_eq, hfy_zero, norm_zero, zero_pow two_ne_zero]
    have hfnorm : ‖f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      convert hnorm0 using 1
      refine integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hfnorm)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hortho hcomplete, fun p ↦ by
    simp only [HilbertBasis.mkOfOrthogonalEqBot, HilbertBasis.coe_mk, v, U]; rfl⟩

/-- Compactness of `W^{1,2}(Ω) ↪ L²(Ω)` whenever `L²(Ω)` has a Hilbert basis of weak Neumann
eigenfunctions with nonnegative monotone eigenvalues diverging to `+∞`. -/
private theorem isCompactOperator_valueL_of_hilbertBasis {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))))
    {ν : ℕ → ℝ} (hν_nn : ∀ k, 0 ≤ ν k) (hmono : Monotone ν) (htend : Tendsto ν atTop atTop)
    {eigvec : ℕ → W1p volume Ω 2} (hval : ∀ k, W1p.value (eigvec k) = basis k)
    (heig : ∀ k (w : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) w = ν k * neumannL2Bilin Ω (eigvec k) w) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
  let P : ℕ → H →L[ℝ] H := fun N ↦
    ∑ k ∈ Finset.range N, (innerSL ℝ (basis k)).smulRight (basis k)
  let R : ℕ → W1p volume Ω 2 →L[ℝ] H := fun N ↦
    (P N).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2))
  have hR_compact (N : ℕ) : IsCompactOperator (R N) := by
    have hsub : LinearMap.range (R N : W1p volume Ω 2 →ₗ[ℝ] H) ≤
        Submodule.span ℝ (basis '' (Finset.range N : Set ℕ)) := by
      rintro _ ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    have : Module.Finite ℝ (Submodule.span ℝ (basis '' (Finset.range N : Set ℕ))) :=
      Module.Finite.span_of_finite ℝ ((Finset.finite_toSet _).image basis)
    have hfin_range : Module.Finite ℝ (LinearMap.range (R N : W1p volume Ω 2 →ₗ[ℝ] H)) :=
      Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin_range)
  have hnorm_le (N : ℕ) (hνN : 0 < ν N) :
      ‖W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N‖ ≤ (Real.sqrt (ν N))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let sN : W1p volume Ω 2 := ∑ k ∈ Finset.range N, ⟪basis k, W1p.value v⟫_ℝ • eigvec k
    have hval_sN : W1p.value sN = ∑ k ∈ Finset.range N, ⟪basis k, W1p.value v⟫_ℝ • basis k := by
      simp only [sN, map_sum, map_smul, hval]
    have hval_diff : (W1p.value (mu := volume) (Omega := Ω) (p := 2) - R N) v =
        W1p.value (v - sN) := by
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [map_sub, hval_sN]
    have hortho (i : ℕ) (hi : i < N) : ⟪basis i, W1p.value (v - sN)⟫_ℝ = 0 := by
      rw [← hval_diff]
      simp only [sub_apply, R, P, ContinuousLinearMap.comp_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_right,
        inner_sum, real_inner_smul_right]
      have hsum : (∑ k ∈ Finset.range N, ⟪basis k, W1p.value v⟫_ℝ * ⟪basis i, basis k⟫_ℝ) =
          ⟪basis i, W1p.value v⟫_ℝ := by
        rw [Finset.sum_eq_single i
          (fun k _ hki ↦ by rw [basis.orthonormal.2 (Ne.symm hki), mul_zero])
          (fun h ↦ (h (Finset.mem_range.mpr hi)).elim)]
        rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow, mul_one]
      rw [hsum, sub_self]
    have hlow := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig N (v - sN) hortho
    have hgrad_le : ‖W1p.gradient (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖W1p.gradient (v - sN)‖ ^ 2 =
          ‖W1p.gradient v‖ ^ 2 - ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 := by
        have hae (i j : ℕ) :
            neumannDirichletBilin Ω (eigvec i) (eigvec j) = if i = j then ν i else 0 := by
          rw [heig i (eigvec j), neumannL2Bilin_apply, hval i, hval j]
          by_cases hij : i = j
          · subst hij; simp [basis.orthonormal.1 i]
          · simp [hij, basis.orthonormal.2 hij]
        have hsNv : neumannDirichletBilin Ω sN v =
            ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 := by
          simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            heig, neumannL2Bilin_apply, hval]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hvsN : neumannDirichletBilin Ω v sN =
            ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 := by
          rw [(neumannDirichletBilin_symm _).eq v sN, hsNv]
        have hsNsN : neumannDirichletBilin Ω sN sN =
            ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 := by
          simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            hae]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hinner : (∑ x ∈ Finset.range N, ⟪basis x, W1p.value v⟫_ℝ *
              if x = k then ν x else 0) = ⟪basis k, W1p.value v⟫_ℝ * ν k := by
            rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [hxk]) (fun h ↦ (h hk).elim)]
            simp
          rw [hinner]; ring
        rw [← neumannDirichletBilin_self]
        simp only [map_sub, LinearMap.sub_apply, neumannDirichletBilin_self, hsNv, hvsN, hsNsN]
        ring
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ν k * ⟪basis k, W1p.value v⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hν_nn k) (sq_nonneg _)
      have hv_sq : ‖W1p.gradient v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖W1p.value v‖]
      linarith
    have hsq : ‖W1p.value (v - sN)‖ ^ 2 ≤ ((Real.sqrt (ν N))⁻¹ * ‖v‖) ^ 2 := by
      have hmul : ν N * ‖W1p.value (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 := hlow.trans hgrad_le
      have hdiv : ‖W1p.value (v - sN)‖ ^ 2 ≤ ‖v‖ ^ 2 / ν N := (le_div_iff₀' hνN).mpr hmul
      calc ‖W1p.value (v - sN)‖ ^ 2
          ≤ ‖v‖ ^ 2 / ν N := hdiv
        _ = ((Real.sqrt (ν N))⁻¹ * ‖v‖) ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hνN.le, div_eq_inv_mul]
    rw [hval_diff]
    exact le_of_sq_le_sq hsq (by positivity)
  have htend_R : Tendsto R atTop (𝓝 (W1p.value (mu := volume) (Omega := Ω) (p := 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv_tend : Tendsto (fun N : ℕ ↦ (Real.sqrt (ν N))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp htend)
    refine squeeze_zero_norm' ?_ hinv_tend
    filter_upwards [tendsto_atTop.mp htend 1] with N hN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
    exact hnorm_le N (by linarith)
  exact isCompactOperator_of_tendsto htend_R (.of_forall hR_compact)

private theorem finite_setOf_neumannEigenvalue_add_le (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hK₁ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₂) (p := 2))) (a : ℝ) :
    {p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 ≤ a}.Finite := by
  have hfin₁ : {i : ℕ | neumannEigenvalue Ω₁ i ≤ a}.Finite :=
    (finite_setOf_neumannEigenvalue_lt hn₁ hne₁ hK₁ (a + 1)).subset fun i (hi : _ ≤ a) ↦ by
      change neumannEigenvalue Ω₁ i < a + 1; linarith
  have hfin₂ : {j : ℕ | neumannEigenvalue Ω₂ j ≤ a}.Finite :=
    (finite_setOf_neumannEigenvalue_lt hn₂ hne₂ hK₂ (a + 1)).subset fun j (hj : _ ≤ a) ↦ by
      change neumannEigenvalue Ω₂ j < a + 1; linarith
  exact (hfin₁.prod hfin₂).subset fun p (hp : _ + _ ≤ a) ↦
    ⟨by change neumannEigenvalue Ω₁ p.1 ≤ a; linarith [neumannEigenvalue_nonneg Ω₂ p.2],
     by change neumannEigenvalue Ω₂ p.2 ≤ a; linarith [neumannEigenvalue_nonneg Ω₁ p.1]⟩

private theorem exists_reindex_hilbertBasis {ι ι' E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : ι' ≃ ι) :
    ∃ b' : HilbertBasis ι' ℝ E, ∀ k, b' k = b (e k) := by
  have hortho : Orthonormal ℝ (fun k ↦ b (e k)) := b.orthonormal.comp e e.injective
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range (fun k ↦ b (e k)))).topologicalClosure := by
    have hrange : Set.range (fun k ↦ b (e k)) = Set.range b := by
      ext x
      simp only [Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
    rw [hrange, b.dense_span]
  refine ⟨HilbertBasis.mk hortho hspan, fun k ↦ ?_⟩
  rw [HilbertBasis.coe_mk]

private theorem exists_prodOpen_eigvec_at
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    {b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))))}
    {b₂ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂)))))}
    {b_nat : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict
      (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))))}
    {e : ℕ ≃ ℕ × ℕ}
    (hb_nat : ∀ k : ℕ, b_nat k =
      Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
        (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
        (Lp.prodMul (b₁ (e k).1) (b₂ (e k).2)))
    {μ₁ μ₂ : ℕ → ℝ} {u₁ : ℕ → W1p volume Ω₁ 2} {u₂ : ℕ → W1p volume Ω₂ 2}
    (hval₁ : ∀ i, W1p.value (u₁ i) = b₁ i) (hval₂ : ∀ j, W1p.value (u₂ j) = b₂ j)
    (heig₁ : ∀ i w₁, neumannDirichletBilin Ω₁ (u₁ i) w₁ = μ₁ i * neumannL2Bilin Ω₁ (u₁ i) w₁)
    (heig₂ : ∀ j w₂, neumannDirichletBilin Ω₂ (u₂ j) w₂ = μ₂ j * neumannL2Bilin Ω₂ (u₂ j) w₂)
    (hμ₁ : ∀ i, μ₁ i = neumannEigenvalue Ω₁ i) (hμ₂ : ∀ j, μ₂ j = neumannEigenvalue Ω₂ j)
    (k : ℕ) :
    ∃ w : W1p volume (prodOpen Ω₁ Ω₂) 2,
      W1p.value w = b_nat k ∧
      ∀ v : W1p volume (prodOpen Ω₁ Ω₂) 2,
        neumannDirichletBilin (prodOpen Ω₁ Ω₂) w v =
          (neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2) *
            neumannL2Bilin (prodOpen Ω₁ Ω₂) w v := by
  obtain ⟨w, hw_val, hw_grad⟩ := exists_w1pProdMul (u₁ (e k).1) (u₂ (e k).2)
  refine ⟨w, by rw [hw_val, hval₁, hval₂, hb_nat], fun v ↦ ?_⟩
  have h1 := neumannDirichletBilin_prodMul_eq (heig₁ (e k).1) (heig₂ (e k).2) hw_val hw_grad v
  simpa only [← hμ₁, ← hμ₂] using h1

private theorem exists_prodOpen_eigvec_seq
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))))))
    (b₂ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))))))
    {μ₁ μ₂ : ℕ → ℝ} {u₁ : ℕ → W1p volume Ω₁ 2} {u₂ : ℕ → W1p volume Ω₂ 2}
    (hval₁ : ∀ i, W1p.value (u₁ i) = b₁ i) (hval₂ : ∀ j, W1p.value (u₂ j) = b₂ j)
    (heig₁ : ∀ i w₁, neumannDirichletBilin Ω₁ (u₁ i) w₁ = μ₁ i * neumannL2Bilin Ω₁ (u₁ i) w₁)
    (heig₂ : ∀ j w₂, neumannDirichletBilin Ω₂ (u₂ j) w₂ = μ₂ j * neumannL2Bilin Ω₂ (u₂ j) w₂)
    (hμ₁ : ∀ i, μ₁ i = neumannEigenvalue Ω₁ i) (hμ₂ : ∀ j, μ₂ j = neumannEigenvalue Ω₂ j)
    (e : ℕ ≃ ℕ × ℕ) :
    ∃ (b_nat : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict
        (prodOpen Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))))))
      (eigvec : ℕ → W1p volume (prodOpen Ω₁ Ω₂) 2),
      (∀ k, W1p.value (eigvec k) = b_nat k) ∧
      (∀ k (w : W1p volume (prodOpen Ω₁ Ω₂) 2),
        neumannDirichletBilin (prodOpen Ω₁ Ω₂) (eigvec k) w =
          (neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2) *
            neumannL2Bilin (prodOpen Ω₁ Ω₂) (eigvec k) w) := by
  obtain ⟨b_prod, hb_prod⟩ := exists_tensor_hilbertBasis b₁ b₂
  obtain ⟨b_nat, hb_nat⟩ := exists_reindex_hilbertBasis b_prod e
  have hb_nat' : ∀ k : ℕ, b_nat k =
      Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (prodAppendCLE n₁ n₂).symm
        (measurePreserving_prodAppendCLE_symm_restrict Ω₁ Ω₂)
        (Lp.prodMul (b₁ (e k).1) (b₂ (e k).2)) := fun k ↦ by
    rw [hb_nat k, hb_prod]
  choose eigvec hval_eig heig_eig using
    exists_prodOpen_eigvec_at hb_nat' hval₁ hval₂ heig₁ heig₂ hμ₁ hμ₂
  exact ⟨b_nat, eigvec, hval_eig, heig_eig⟩

private theorem isCompactOperator_and_counting_prodOpen_of_bases
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))))))
    (b₂ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))))))
    {μ₁ μ₂ : ℕ → ℝ} {u₁ : ℕ → W1p volume Ω₁ 2} {u₂ : ℕ → W1p volume Ω₂ 2}
    (hval₁ : ∀ i, W1p.value (u₁ i) = b₁ i) (hval₂ : ∀ j, W1p.value (u₂ j) = b₂ j)
    (heig₁ : ∀ i w₁, neumannDirichletBilin Ω₁ (u₁ i) w₁ = μ₁ i * neumannL2Bilin Ω₁ (u₁ i) w₁)
    (heig₂ : ∀ j w₂, neumannDirichletBilin Ω₂ (u₂ j) w₂ = μ₂ j * neumannL2Bilin Ω₂ (u₂ j) w₂)
    (hμ₁ : ∀ i, μ₁ i = neumannEigenvalue Ω₁ i) (hμ₂ : ∀ j, μ₂ j = neumannEigenvalue Ω₂ j)
    (e : ℕ ≃ ℕ × ℕ)
    (hmono : Monotone (fun k ↦ neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2))
    (htend : Tendsto (fun k ↦ neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2)
      atTop atTop) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := prodOpen Ω₁ Ω₂) (p := 2)) ∧
      ∀ lam : ℝ, neumannCounting (prodOpen Ω₁ Ω₂) lam =
        ({p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam}).ncard := by
  obtain ⟨b_nat, eigvec, hval_eig, heig_eig⟩ :=
    exists_prodOpen_eigvec_seq b₁ b₂ hval₁ hval₂ heig₁ heig₂ hμ₁ hμ₂ e
  refine ⟨isCompactOperator_valueL_of_hilbertBasis b_nat
    (fun k ↦ add_nonneg (neumannEigenvalue_nonneg Ω₁ _) (neumannEigenvalue_nonneg Ω₂ _))
    hmono htend hval_eig heig_eig, fun lam ↦ ?_⟩
  have hcnt := ((neumannEigenvalue_and_counting_of_hilbertBasis hmono htend hval_eig heig_eig).2
    lam).2
  rw [hcnt]
  have hbij :
      Set.BijOn e {k : ℕ | neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2 < lam}
        {p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam} :=
    ⟨fun _ hk ↦ hk, e.injective.injOn,
      fun p hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩
  exact Set.ncard_congr (fun k _ ↦ e k) hbij.mapsTo (fun _ _ _ _ h ↦ e.injective h)
    fun p hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩

/-- Combined compactness and pair-counting theorem for product domains. -/
private theorem isCompactOperator_and_counting_prodOpen (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hK₁ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₂) (p := 2))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := prodOpen Ω₁ Ω₂) (p := 2)) ∧
      ∀ lam : ℝ, neumannCounting (prodOpen Ω₁ Ω₂) lam =
        ({p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam}).ncard := by
  have hfsum_fin := finite_setOf_neumannEigenvalue_add_le hn₁ hn₂ hne₁ hne₂ hK₁ hK₂
  obtain ⟨e, hmono_e⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun p : ℕ × ℕ ↦ neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2) hfsum_fin
  have htend_e :
      Tendsto (fun k ↦ neumannEigenvalue Ω₁ (e k).1 + neumannEigenvalue Ω₂ (e k).2) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfsum_fin e.injective
  obtain ⟨b₁, μ₁, u₁, _, _, _, hval₁, heig₁, hμ₁⟩ := exists_neumann_hilbertBasis hn₁ hne₁ hK₁
  obtain ⟨b₂, μ₂, u₂, _, _, _, hval₂, heig₂, hμ₂⟩ := exists_neumann_hilbertBasis hn₂ hne₂ hK₂
  exact isCompactOperator_and_counting_prodOpen_of_bases b₁ b₂ hval₁ hval₂ heig₁ heig₂ hμ₁ hμ₂
    e hmono_e htend_e

/-- **Compactness on product domains**: if `Ω₁ ⊆ ℝ^{n₁}` and `Ω₂ ⊆ ℝ^{n₂}` are nonempty open sets
with compact embeddings `W^{1,2}(Ωᵢ) ↪ L²(Ωᵢ)`, then `W^{1,2}(Ω₁ × Ω₂) ↪ L²(Ω₁ × Ω₂)` is also
compact. -/
theorem isCompactOperator_valueL_prodOpen (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hK₁ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₂) (p := 2))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := prodOpen Ω₁ Ω₂) (p := 2)) :=
  (isCompactOperator_and_counting_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂).1

/-- **Product Neumann counting function (pair form)**:
`N^N_{Ω₁ × Ω₂}(λ) = {(i, j) : ℕ × ℕ | μ_i(Ω₁) + μ_j(Ω₂) < λ}.ncard`. -/
theorem neumannCounting_prodOpen (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hK₁ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₂) (p := 2))) (lam : ℝ) :
    neumannCounting (prodOpen Ω₁ Ω₂) lam =
      ({p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam}).ncard :=
  (isCompactOperator_and_counting_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂).2 lam

/-- **Product Neumann counting convolution formula**:
`N^N_{Ω₁ × Ω₂}(λ) = ∑ j ∈ {j | μ_j(Ω₂) < λ}, N^N_{Ω₁}(λ - μ_j(Ω₂))`. -/
theorem neumannCounting_prodOpen_eq_sum (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin n₁))} {Ω₂ : Opens (EuclideanSpace ℝ (Fin n₂))}
    (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))).Nonempty)
    (hne₂ : (Ω₂ : Set (EuclideanSpace ℝ (Fin n₂))).Nonempty)
    (hK₁ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₁) (p := 2)))
    (hK₂ : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω₂) (p := 2))) (lam : ℝ) :
    neumannCounting (prodOpen Ω₁ Ω₂) lam =
      ∑ j ∈ (finite_setOf_neumannEigenvalue_lt hn₂ hne₂ hK₂ lam).toFinset,
        neumannCounting Ω₁ (lam - neumannEigenvalue Ω₂ j) := by
  classical
  rw [neumannCounting_prodOpen hn₁ hn₂ hne₁ hne₂ hK₁ hK₂ lam]
  set S₂ : Finset ℕ := (finite_setOf_neumannEigenvalue_lt hn₂ hne₂ hK₂ lam).toFinset
  let fiber : ℕ → Finset ℕ := fun j ↦
    (finite_setOf_neumannEigenvalue_lt hn₁ hne₁ hK₁ (lam - neumannEigenvalue Ω₂ j)).toFinset
  let f : (j : ℕ) × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1)
  have hf_inj : Function.Injective f := fun a b h ↦ by
    cases a; cases b; simp only [f, Prod.mk.injEq] at h; rw [h.1, h.2]
  let P : Finset (ℕ × ℕ) := (S₂.sigma fiber).map ⟨f, hf_inj⟩
  have hP_coe : (P : Set (ℕ × ℕ)) =
      {p : ℕ × ℕ | neumannEigenvalue Ω₁ p.1 + neumannEigenvalue Ω₂ p.2 < lam} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_coe, P, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk,
      Set.mem_ofPred_eq, S₂, fiber, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨j', i'⟩, ⟨_, hlt⟩, heq⟩
      simp only [f, Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2]
      linarith
    · intro hlt
      exact ⟨⟨j, i⟩, ⟨by linarith [neumannEigenvalue_nonneg Ω₁ i], by linarith⟩, rfl⟩
  rw [← hP_coe, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neumannCounting_eq_ncard hn₁ hne₁ hK₁ (lam - neumannEigenvalue Ω₂ j),
    Set.ncard_eq_toFinset_card _ (finite_setOf_neumannEigenvalue_lt hn₁ hne₁ hK₁ _)]

end ProductDomain

end TauCeti.PDE

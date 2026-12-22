/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.CompletionTensor
public import PaperLib.Analysis.OperatorDilation.OperatorMeasure
public import PaperLib.Analysis.OperatorDilation.ProductOperatorMeasure

import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.MeasureTheory.MeasurableSpace.Prod
import TauCeti.MeasureTheory.Measure.ProdApproximation

/-!
# Product Projection-Valued Measures and Bipartite Naimark Dilations

This module constructs the unique product projection-valued measure `P₁.prod P₂` on
`(X₁ × X₂, MeasurableSpace.prod)` acting on the completed Hilbert tensor product
`UniformSpace.Completion (H₁ ⊗[ℂ] H₂)` and establishes tensor-product compatibility and minimality
preservation for bipartite Naimark dilations:

1. **Product PVM and coordinate factor PVMs (`TauCeti.ProjValMeasure`)**:
   - `ProjValMeasure.prod`: product PVM `P₁ ⊗ P₂` on `Completion (H₁ ⊗[ℂ] H₂)`.
   - `ProjValMeasure.prod_proj_prod`, `ProjValMeasure.prod_unique`: evaluation on measurable
     rectangles `(P₁.proj A hA).completionTensor (P₂.proj B hB)` and uniqueness.
   - `ProjValMeasure.prodFst`, `ProjValMeasure.prodSnd`,
     `ProjValMeasure.prodFst_proj_mul_prodSnd_proj`,
     `ProjValMeasure.prodFst_proj_comm_prodSnd_proj`,
     `ProjValMeasure.prod_map_fst`, `ProjValMeasure.prod_map_snd`: commuting factor PVMs
     `P₁(A) ⊗̂ 1` and `1 ⊗̂ P₂(B)` and their pushforward identifications.
2. **Bipartite Naimark dilation compatibility and minimality (`OperatorDilation.PosOpValMeasure`)**:
   - `PosOpValMeasure.prod_dilation_compat`: if `(K₁, V₁, P₁)` dilates `Q₁` and `(K₂, V₂, P₂)`
     dilates `Q₂`, then `(Completion (K₁ ⊗[ℂ] K₂), V₁.completionTensor V₂, P₁.prod P₂)` dilates
     `Q₁.prod Q₂`.
   - `PosOpValMeasure.prod_dilation_minimal`: preservation of dense cyclic spans under tensor
     products of minimal Naimark dilations.
3. **Bipartite qubit witness (`OperatorDilation.exists_bipartite_qubit_povm_prod_witness`)**:
   - Explicit non-projective, non-scalar product POVM `Q₁.prod P₂.toPosOpValMeasure` on
     `EuclideanSpace ℂ (Fin 2)` together with its tensor-product Naimark dilation.

## Main declarations

* `TauCeti.ProjValMeasure.prod`, `TauCeti.ProjValMeasure.toPosOpValMeasure_prod`,
  `TauCeti.ProjValMeasure.prod_proj_prod`, `TauCeti.ProjValMeasure.prod_unique`.
* `TauCeti.ProjValMeasure.prodFst`, `TauCeti.ProjValMeasure.prodFst_proj`,
  `TauCeti.ProjValMeasure.prodSnd`, `TauCeti.ProjValMeasure.prodSnd_proj`,
  `TauCeti.ProjValMeasure.prodFst_proj_mul_prodSnd_proj`,
  `TauCeti.ProjValMeasure.prodFst_proj_comm_prodSnd_proj`,
  `TauCeti.ProjValMeasure.prod_map_fst`, `TauCeti.ProjValMeasure.prod_map_snd`.
* `OperatorDilation.PosOpValMeasure.prod_dilation_compat`,
  `OperatorDilation.PosOpValMeasure.prod_dilation_minimal`,
  `OperatorDilation.exists_bipartite_qubit_povm_prod_witness`.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology UniformSpace OperatorDilation
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate
open scoped TensorProduct symmDiff

namespace TauCeti.ProjValMeasure

section ProductPVMHelpers

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_op_sub_op_le_two_mul_sqrt_diag (Q : PosOpValMeasure X H)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (Φ : H) :
    ‖Q.op E hE Φ - Q.op F hF Φ‖ ≤ 2 * Real.sqrt ((Q.diag Φ (E ∆ F)).toReal) := by
  have hterm : ∀ {D : Set X} (hD : MeasurableSet D), D ⊆ E ∆ F →
      ‖Q.op D hD Φ‖ ≤ Real.sqrt ((Q.diag Φ (E ∆ F)).toReal) := fun {D} hD hsub ↦ by
    have hquad : ∀ y, RCLike.re ⟪Q.op D hD y, y⟫_ℂ ≤ 1 * ‖y‖ ^ 2 := fun y ↦ by
      have h0 := (Q.op_le_one D hD).re_inner_nonneg_left y
      rw [_root_.sub_apply, one_apply_eq_self, inner_sub_left, map_sub] at h0
      have h1 : RCLike.re ⟪y, y⟫_ℂ = ‖y‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      linarith
    have hsq := (Q.isPositive_op D hD).norm_apply_sq_le_mul_re_inner hquad Φ
    rw [one_mul, Q.inner_op_apply_left D hD Φ, RCLike.re_eq_complex_re, Complex.ofReal_re] at hsq
    exact Real.sqrt_sq (norm_nonneg (Q.op D hD Φ)) ▸ Real.sqrt_le_sqrt
      (hsq.trans (ENNReal.toReal_mono (measure_ne_top (Q.diag Φ) (E ∆ F)) (measure_mono hsub)))
  have h1 := Q.op_sdiff Set.inter_subset_left (hE.inter hF) hE
  have h2 := Q.op_sdiff Set.inter_subset_right (hE.inter hF) hF
  rw [Q.op_congr (by ext x; simp) (hE.diff (hE.inter hF)) (hE.diff hF)] at h1
  rw [Q.op_congr (by ext x; simp) (hF.diff (hE.inter hF)) (hF.diff hE)] at h2
  rw [← _root_.sub_apply, show Q.op E hE - Q.op F hF =
    Q.op (E \ F) (hE.diff hF) - Q.op (F \ E) (hF.diff hE) by rw [h1, h2]; abel, _root_.sub_apply]
  calc ‖Q.op (E \ F) (hE.diff hF) Φ - Q.op (F \ E) (hF.diff hE) Φ‖
        ≤ ‖Q.op (E \ F) (hE.diff hF) Φ‖ + ‖Q.op (F \ E) (hF.diff hE) Φ‖ := norm_sub_le _ _
    _ ≤ Real.sqrt ((Q.diag Φ (E ∆ F)).toReal) + Real.sqrt ((Q.diag Φ (E ∆ F)).toReal) :=
          add_le_add (hterm (hE.diff hF) Set.subset_union_left)
            (hterm (hF.diff hE) Set.subset_union_right)
    _ = 2 * Real.sqrt ((Q.diag Φ (E ∆ F)).toReal) := by ring

end ProductPVMHelpers

section ProductPVM

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma measurableSet_sUnion_finsetRect (I : Finset (Set (X₁ × X₂)))
    (hI : ∀ r ∈ I, ∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b) :
    MeasurableSet (⋃₀ (I : Set (Set (X₁ × X₂)))) := by
  rw [Set.sUnion_eq_biUnion]
  exact Finset.measurableSet_biUnion I fun r hr ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hI r hr; exact ha.prod hb

private lemma prod_proj_inter_finsetRect (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (I₁ I₂ : Finset (Set (X₁ × X₂)))
    (hI₁ : ∀ r ∈ I₁, ∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b)
    (hI₂ : ∀ r ∈ I₂, ∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b)
    (hd₁ : (I₁ : Set (Set (X₁ × X₂))).PairwiseDisjoint id)
    (hd₂ : (I₂ : Set (Set (X₁ × X₂))).PairwiseDisjoint id) :
    let Q := P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure
    have hU₁ : MeasurableSet (⋃₀ (I₁ : Set (Set (X₁ × X₂)))) :=
      measurableSet_sUnion_finsetRect I₁ hI₁
    have hU₂ : MeasurableSet (⋃₀ (I₂ : Set (Set (X₁ × X₂)))) :=
      measurableSet_sUnion_finsetRect I₂ hI₂
    Q.op (⋃₀ (I₁ : Set (Set (X₁ × X₂)))) hU₁ * Q.op (⋃₀ (I₂ : Set (Set (X₁ × X₂)))) hU₂ =
      Q.op (⋃₀ (I₁ : Set (Set (X₁ × X₂))) ∩ ⋃₀ (I₂ : Set (Set (X₁ × X₂))))
        (hU₁.inter hU₂) := by
  classical
  intro Q hU₁ hU₂
  let rectInterOp : Set (X₁ × X₂) → Set (X₁ × X₂) →
      (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) := fun r₁ r₂ ↦
    if h : MeasurableSet r₁ ∧ MeasurableSet r₂ then Q.op (r₁ ∩ r₂) (h.1.inter h.2) else 0
  have hrect_val : ∀ r₁ r₂ (h1 : MeasurableSet r₁) (h2 : MeasurableSet r₂),
      rectInterOp r₁ r₂ = Q.op (r₁ ∩ r₂) (h1.inter h2) := fun r₁ r₂ h1 h2 ↦ dite_eq_left ⟨h1, h2⟩
  have hrect_meas : ∀ r : Set (X₁ × X₂),
      (∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b) →
      MeasurableSet r := by rintro _ ⟨a, ha, b, hb, rfl⟩; exact ha.prod hb
  have hU_op : ∀ (I : Finset (Set (X₁ × X₂)))
      (hI : ∀ r ∈ I, ∃ a : Set X₁, MeasurableSet a ∧ ∃ b : Set X₂, MeasurableSet b ∧ r = a ×ˢ b)
      (hd : (I : Set (Set (X₁ × X₂))).PairwiseDisjoint id)
      (hU : MeasurableSet (⋃₀ (I : Set (Set (X₁ × X₂))))),
      Q.op (⋃₀ (I : Set (Set (X₁ × X₂)))) hU =
        ∑ r ∈ I.attach, Q.op r.val (hrect_meas r.val (hI r.val r.property)) := fun I hI hd hU ↦
    (Q.op_congr Set.sUnion_eq_biUnion hU
      (Finset.measurableSet_biUnion I fun r hr ↦ hrect_meas r (hI r hr))).trans
      (Q.op_finset_biUnion I hd (fun r hr ↦ hrect_meas r (hI r hr)))
  have hinter_disj : ((I₁ ×ˢ I₂ : Finset (Set (X₁ × X₂) × Set (X₁ × X₂))) :
      Set (Set (X₁ × X₂) × Set (X₁ × X₂))).PairwiseDisjoint (fun p ↦ p.1 ∩ p.2) := by
    rintro ⟨r₁, r₂⟩ hr ⟨s₁, s₂⟩ hs hne; rw [Finset.mem_coe, Finset.mem_product] at hr hs
    by_cases h1 : r₁ = s₁
    · exact (hd₂ hr.2 hs.2 fun h2 ↦ hne (Prod.ext h1 h2)).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (hd₁ hr.1 hs.1 h1).mono Set.inter_subset_left Set.inter_subset_left
  have hU₁₂_op : Q.op (⋃₀ (I₁ : Set (Set (X₁ × X₂))) ∩ ⋃₀ (I₂ : Set (Set (X₁ × X₂))))
      (hU₁.inter hU₂) = ∑ p ∈ (I₁ ×ˢ I₂).attach, rectInterOp p.val.1 p.val.2 := by
    have hm : ∀ p ∈ I₁ ×ˢ I₂, MeasurableSet (p.1 ∩ p.2) := fun p hp ↦
      (hrect_meas _ (hI₁ p.1 (Finset.mem_product.mp hp).1)).inter
        (hrect_meas _ (hI₂ p.2 (Finset.mem_product.mp hp).2))
    rw [Q.op_congr (by
      ext x; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_iUnion, Finset.mem_product]
      exact ⟨fun ⟨⟨r₁, hr₁, hx₁⟩, ⟨r₂, hr₂, hx₂⟩⟩ ↦ ⟨(r₁, r₂), ⟨hr₁, hr₂⟩, hx₁, hx₂⟩,
        fun ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, hx₁, hx₂⟩ ↦ ⟨⟨r₁, hr₁, hx₁⟩, ⟨r₂, hr₂, hx₂⟩⟩⟩)
      (hU₁.inter hU₂) (Finset.measurableSet_biUnion (I₁ ×ˢ I₂) hm),
      Q.op_finset_biUnion (I₁ ×ˢ I₂) hinter_disj hm]
    exact Finset.sum_congr rfl fun p _ ↦ (hrect_val p.val.1 p.val.2
      (hrect_meas p.val.1 (hI₁ p.val.1 (Finset.mem_product.mp p.property).1))
      (hrect_meas p.val.2 (hI₂ p.val.2 (Finset.mem_product.mp p.property).2))).symm
  rw [hU_op I₁ hI₁ hd₁ hU₁, hU_op I₂ hI₂ hd₂ hU₂, hU₁₂_op, Finset.sum_mul_sum]
  have hmul : ∀ (r₁ : I₁) (r₂ : I₂),
      Q.op r₁.val (hrect_meas r₁.val (hI₁ r₁.val r₁.property)) *
        Q.op r₂.val (hrect_meas r₂.val (hI₂ r₂.val r₂.property)) =
        rectInterOp r₁.val r₂.val := fun r₁ r₂ ↦ by
    obtain ⟨a₁, ha₁, b₁, hb₁, hr₁⟩ := hI₁ r₁.val r₁.property
    obtain ⟨a₂, ha₂, b₂, hb₂, hr₂⟩ := hI₂ r₂.val r₂.property
    rw [hrect_val r₁.val r₂.val (hrect_meas r₁.val (hI₁ r₁.val r₁.property))
        (hrect_meas r₂.val (hI₂ r₂.val r₂.property)),
      Q.op_congr hr₁ _ (ha₁.prod hb₁), Q.op_congr hr₂ _ (ha₂.prod hb₂),
      Q.op_congr (by rw [hr₁, hr₂, Set.prod_inter_prod] : r₁.val ∩ r₂.val = (a₁ ∩ a₂) ×ˢ (b₁ ∩ b₂))
        _ ((ha₁.inter ha₂).prod (hb₁.inter hb₂)),
      PosOpValMeasure.prod_op_prod, PosOpValMeasure.prod_op_prod, PosOpValMeasure.prod_op_prod,
      ← ContinuousLinearMap.completionTensor_mul]
    change (P₁.proj a₁ ha₁ * P₁.proj a₂ ha₂).completionTensor (P₂.proj b₁ hb₁ * P₂.proj b₂ hb₂) =
      (P₁.proj (a₁ ∩ a₂) (ha₁.inter ha₂)).completionTensor (P₂.proj (b₁ ∩ b₂) (hb₁.inter hb₂))
    rw [P₁.proj_inter, P₂.proj_inter]
  rw [Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hmul r₁ r₂,
    Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_attach I₂ fun r₂ ↦ rectInterOp r₁.val r₂,
    Finset.sum_attach I₁ fun r₁ ↦ ∑ r₂ ∈ I₂, rectInterOp r₁ r₂,
    ← Finset.sum_product I₁ I₂ (fun p : Set (X₁ × X₂) × Set (X₁ × X₂) ↦ rectInterOp p.1 p.2),
    ← Finset.sum_attach (I₁ ×ˢ I₂) fun p ↦ rectInterOp p.1 p.2]

private lemma prod_proj_inter (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (S₁ S₂ : Set (X₁ × X₂)) (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).op S₁ hS₁ *
      (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).op S₂ hS₂ =
      (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).op (S₁ ∩ S₂) (hS₁.inter hS₂) := by
  let Q := P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure; ext Ψ
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let δ : ℝ := ε ^ 2 / (4 + 2 * Real.sqrt 2) ^ 2
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by positivity)
  have hδ_enn : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  let Φ₂ := Q.op S₂ hS₂ Ψ; let ρ : Measure (X₁ × X₂) := Q.diag Ψ + Q.diag Φ₂
  obtain ⟨I₁, hI₁, hd₁, _, happrox₁⟩ :=
    TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ hS₁ hδ_enn
  obtain ⟨I₂, hI₂, hd₂, _, happrox₂⟩ :=
    TauCeti.MeasureTheory.exists_finset_prod_measure_symmDiff_lt ρ hS₂ hδ_enn
  let U₁ := ⋃₀ (I₁ : Set (Set (X₁ × X₂))); let U₂ := ⋃₀ (I₂ : Set (Set (X₁ × X₂)))
  have hU₁ : MeasurableSet U₁ := measurableSet_sUnion_finsetRect I₁ hI₁
  have hU₂ : MeasurableSet U₂ := measurableSet_sUnion_finsetRect I₂ hI₂
  have hinter_op := prod_proj_inter_finsetRect P₁ P₂ I₁ I₂ hI₁ hI₂ hd₁ hd₂
  change Q.op U₁ hU₁ * Q.op U₂ hU₂ = Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) at hinter_op
  have happrox_op : ∀ (v : Completion (H₁ ⊗[ℂ] H₂)) {U S : Set (X₁ × X₂)}
      (hU : MeasurableSet U) (hS : MeasurableSet S), Q.diag v ≤ ρ → ρ (U ∆ S) < ENNReal.ofReal δ →
      ‖Q.op S hS v - Q.op U hU v‖ ≤ 2 * Real.sqrt δ := fun v {U S} hU hS hle happrox ↦ by
    have h1 := norm_op_sub_op_le_two_mul_sqrt_diag Q hS hU v; rw [symmDiff_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (ENNReal.toReal_le_of_le_ofReal hδ.le ((hle _).trans happrox.le))) zero_le_two)
  have hterm₁ := happrox_op Φ₂ hU₁ hS₁ (Measure.le_intro fun _ _ _ ↦ le_add_self) happrox₁
  have hterm₂ : ‖Q.op U₁ hU₁ (Q.op S₂ hS₂ Ψ - Q.op U₂ hU₂ Ψ)‖ ≤ 2 * Real.sqrt δ :=
    (((Q.op U₁ hU₁).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Q.op_norm_le_one U₁ hU₁))).trans
      (happrox_op Ψ hU₂ hS₂ (Measure.le_intro fun _ _ _ ↦ le_self_add) happrox₂)
  have hterm₃ : ‖Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) Ψ - Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ‖ ≤
      2 * Real.sqrt (2 * δ) := by
    have hsub : (U₁ ∩ U₂) ∆ (S₁ ∩ S₂) ⊆ (U₁ ∆ S₁) ∪ (U₂ ∆ S₂) := fun x hx ↦ by
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢; tauto
    refine (norm_op_sub_op_le_two_mul_sqrt_diag Q (hU₁.inter hU₂) (hS₁.inter hS₂) Ψ).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (le_self_add.trans
          happrox₁.le) (le_self_add.trans happrox₂.le)).trans_eq (by
            rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring)))))) zero_le_two)
  change dist (Q.op S₁ hS₁ (Q.op S₂ hS₂ Ψ)) (Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ) ≤ ε
  rw [dist_eq_norm, show Q.op S₁ hS₁ (Q.op S₂ hS₂ Ψ) - Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ =
    (Q.op S₁ hS₁ Φ₂ - Q.op U₁ hU₁ Φ₂) + Q.op U₁ hU₁ (Q.op S₂ hS₂ Ψ - Q.op U₂ hU₂ Ψ) +
    (Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) Ψ - Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ) by
    have hU₁₂ : Q.op U₁ hU₁ (Q.op U₂ hU₂ Ψ) = Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) Ψ :=
      congrArg (fun T : Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂) ↦ T Ψ) hinter_op
    simp only [Φ₂, map_sub]; rw [hU₁₂]; abel]
  calc ‖(Q.op S₁ hS₁ Φ₂ - Q.op U₁ hU₁ Φ₂) + Q.op U₁ hU₁ (Q.op S₂ hS₂ Ψ - Q.op U₂ hU₂ Ψ) +
        (Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) Ψ - Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ)‖
        ≤ ‖Q.op S₁ hS₁ Φ₂ - Q.op U₁ hU₁ Φ₂‖ + ‖Q.op U₁ hU₁ (Q.op S₂ hS₂ Ψ - Q.op U₂ hU₂ Ψ)‖ +
            ‖Q.op (U₁ ∩ U₂) (hU₁.inter hU₂) Ψ - Q.op (S₁ ∩ S₂) (hS₁.inter hS₂) Ψ‖ := by
          grw [norm_add_le, norm_add_le]
    _ ≤ (4 + 2 * Real.sqrt 2) * Real.sqrt δ := by
          have := add_le_add (add_le_add hterm₁ hterm₂) hterm₃
          rw [Real.sqrt_mul zero_le_two] at this; linarith
    _ = ε := by
          simp only [δ]; rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
            Real.sqrt_sq (by positivity)]
          field_simp [show (4 + 2 * Real.sqrt 2) ≠ 0 by positivity]

/-- **Product PVM** `P₁ ⊗ P₂` on `(X₁ × X₂, Σ₁ ⊗ Σ₂)` acting on the completed Hilbert tensor
product `Completion (H₁ ⊗[ℂ] H₂)`. -/
noncomputable def prod (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂) :
    ProjValMeasure (X₁ × X₂) (Completion (H₁ ⊗[ℂ] H₂)) where
  proj := (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).op
  diag := (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).diag
  diag_finite := (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).diag_finite
  inner_proj := (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).inner_op
  proj_univ := (P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure).op_univ
  proj_inter := prod_proj_inter P₁ P₂

/-- Converting `P₁.prod P₂` to a POVM yields `P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure`. -/
@[simp] theorem toPosOpValMeasure_prod (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂) :
    (P₁.prod P₂).toPosOpValMeasure = P₁.toPosOpValMeasure.prod P₂.toPosOpValMeasure := by
  ext S hS
  rfl

/-- On measurable rectangles `A ×ˢ B`, `(P₁.prod P₂).proj` evaluates to
`(P₁.proj A hA).completionTensor (P₂.proj B hB)`. -/
@[simp] theorem prod_proj_prod (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (P₁.prod P₂).proj (A ×ˢ B) (hA.prod hB) =
      ContinuousLinearMap.completionTensor (P₁.proj A hA) (P₂.proj B hB) :=
  PosOpValMeasure.prod_op_prod P₁.toPosOpValMeasure P₂.toPosOpValMeasure A hA B hB

/-- **Uniqueness of the product PVM.** Any PVM on `X₁ × X₂` acting on
`Completion (H₁ ⊗[ℂ] H₂)` agreeing with
`completionTensor (P₁.proj A hA) (P₂.proj B hB)` on all measurable rectangles equals `P₁.prod P₂`.
-/
theorem prod_unique (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (R : ProjValMeasure (X₁ × X₂) (Completion (H₁ ⊗[ℂ] H₂)))
    (hR : ∀ (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B),
      R.proj (A ×ˢ B) (hA.prod hB) =
        ContinuousLinearMap.completionTensor (P₁.proj A hA) (P₂.proj B hB)) :
    R = P₁.prod P₂ := by
  have hpos : R.toPosOpValMeasure = (P₁.prod P₂).toPosOpValMeasure :=
    PosOpValMeasure.prod_unique P₁.toPosOpValMeasure P₂.toPosOpValMeasure R.toPosOpValMeasure hR
  exact ProjValMeasure.ext fun S hS ↦
    congrArg (fun Q : PosOpValMeasure (X₁ × X₂) _ ↦ Q.op S hS) hpos

end ProductPVM

private noncomputable def unitTrivialPVM (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : ProjValMeasure Unit H where
  proj B _ := by classical exact if () ∈ B then ContinuousLinearMap.id ℂ H else 0
  diag ξ := (‖ξ‖₊ ^ 2) • Measure.dirac ()
  diag_finite _ := inferInstance
  inner_proj B _ ξ := by classical by_cases h : () ∈ B <;> simp [h, inner_self_eq_norm_sq_to_K]
  proj_univ := by classical simp
  proj_inter B₁ B₂ _ _ := by
    classical by_cases h1 : () ∈ B₁ <;> by_cases h2 : () ∈ B₂ <;>
      simp [h1, h2, ContinuousLinearMap.mul_def]

section FactorFstPVM

variable {X₁ : Type*} [MeasurableSpace X₁]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

/-- Left factor PVM `A ↦ P₁(A) ⊗̂ I_{H₂}` on `Completion (H₁ ⊗[ℂ] H₂)`. -/
noncomputable def prodFst (P₁ : ProjValMeasure X₁ H₁) (H₂ : Type*)
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    ProjValMeasure X₁ (Completion (H₁ ⊗[ℂ] H₂)) :=
  (P₁.prod (unitTrivialPVM H₂)).map Prod.fst measurable_fst

/-- Evaluation of `P₁.prodFst H₂` on a measurable set `A`:
`(P₁.prodFst H₂).proj A hA = (P₁.proj A hA).completionTensor (ContinuousLinearMap.id ℂ H₂)`. -/
@[simp] theorem prodFst_proj (P₁ : ProjValMeasure X₁ H₁) (H₂ : Type*)
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : Set X₁) (hA : MeasurableSet A) :
    (P₁.prodFst H₂).proj A hA =
      ContinuousLinearMap.completionTensor (P₁.proj A hA) (ContinuousLinearMap.id ℂ H₂) := by
  rw [prodFst, ProjValMeasure.map_proj, (P₁.prod (unitTrivialPVM H₂)).proj_congr
    (by ext ⟨x, u⟩; simp : (Prod.fst : X₁ × Unit → X₁) ⁻¹' A = A ×ˢ Set.univ) (measurable_fst hA)
    (hA.prod MeasurableSet.univ),
    prod_proj_prod P₁ (unitTrivialPVM H₂) A hA Set.univ MeasurableSet.univ,
    (unitTrivialPVM H₂).proj_univ]

end FactorFstPVM

section FactorSndPVM

variable {X₂ : Type*} [MeasurableSpace X₂]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Right factor PVM `B ↦ I_{H₁} ⊗̂ P₂(B)` on `Completion (H₁ ⊗[ℂ] H₂)`. -/
noncomputable def prodSnd (P₂ : ProjValMeasure X₂ H₂) (H₁ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] :
    ProjValMeasure X₂ (Completion (H₁ ⊗[ℂ] H₂)) :=
  ((unitTrivialPVM H₁).prod P₂).map Prod.snd measurable_snd

/-- Evaluation of `P₂.prodSnd H₁` on a measurable set `B`:
`(P₂.prodSnd H₁).proj B hB = (ContinuousLinearMap.id ℂ H₁).completionTensor (P₂.proj B hB)`. -/
@[simp] theorem prodSnd_proj (P₂ : ProjValMeasure X₂ H₂) (H₁ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (B : Set X₂) (hB : MeasurableSet B) :
    (P₂.prodSnd H₁).proj B hB =
      ContinuousLinearMap.completionTensor (ContinuousLinearMap.id ℂ H₁) (P₂.proj B hB) := by
  rw [prodSnd, ProjValMeasure.map_proj, ((unitTrivialPVM H₁).prod P₂).proj_congr
    (by ext ⟨u, y⟩; simp : (Prod.snd : Unit × X₂ → X₂) ⁻¹' B = Set.univ ×ˢ B) (measurable_snd hB)
    (MeasurableSet.univ.prod hB),
    prod_proj_prod (unitTrivialPVM H₁) P₂ Set.univ MeasurableSet.univ B hB,
    (unitTrivialPVM H₁).proj_univ]

end FactorSndPVM

section FactorCommutativity

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Product of the commuting factor PVMs `P₁.prodFst H₂` and `P₂.prodSnd H₁` equals
`(P₁.prod P₂).proj (A ×ˢ B)`. -/
theorem prodFst_proj_mul_prodSnd_proj (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (P₁.prodFst H₂).proj A hA * (P₂.prodSnd H₁).proj B hB =
      (P₁.prod P₂).proj (A ×ˢ B) (hA.prod hB) := by
  rw [prodFst_proj, prodSnd_proj, prod_proj_prod, ← ContinuousLinearMap.completionTensor_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.id_comp]

/-- The factor PVMs `P₁.prodFst H₂` and `P₂.prodSnd H₁` commute pointwise. -/
theorem prodFst_proj_comm_prodSnd_proj (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂)
    (A : Set X₁) (hA : MeasurableSet A) (B : Set X₂) (hB : MeasurableSet B) :
    (P₁.prodFst H₂).proj A hA * (P₂.prodSnd H₁).proj B hB =
      (P₂.prodSnd H₁).proj B hB * (P₁.prodFst H₂).proj A hA := by
  rw [prodFst_proj, prodSnd_proj, ← ContinuousLinearMap.completionTensor_mul,
    ← ContinuousLinearMap.completionTensor_mul]
  simp [ContinuousLinearMap.mul_def]

/-- Pushing `P₁.prod P₂` forward along `Prod.fst` yields `P₁.prodFst H₂`. -/
@[simp] theorem prod_map_fst (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂) :
    (P₁.prod P₂).map Prod.fst measurable_fst = P₁.prodFst H₂ :=
  ProjValMeasure.ext fun A hA ↦ by
    rw [ProjValMeasure.map_proj, (P₁.prod P₂).proj_congr
      (by ext ⟨x₁, x₂⟩; simp : Prod.fst ⁻¹' A = A ×ˢ Set.univ) (measurable_fst hA)
      (hA.prod MeasurableSet.univ), prod_proj_prod P₁ P₂ A hA Set.univ MeasurableSet.univ,
      P₂.proj_univ, prodFst_proj]

/-- Pushing `P₁.prod P₂` forward along `Prod.snd` yields `P₂.prodSnd H₁`. -/
@[simp] theorem prod_map_snd (P₁ : ProjValMeasure X₁ H₁) (P₂ : ProjValMeasure X₂ H₂) :
    (P₁.prod P₂).map Prod.snd measurable_snd = P₂.prodSnd H₁ :=
  ProjValMeasure.ext fun B hB ↦ by
    rw [ProjValMeasure.map_proj, (P₁.prod P₂).proj_congr
      (by ext ⟨x₁, x₂⟩; simp : Prod.snd ⁻¹' B = Set.univ ×ˢ B) (measurable_snd hB)
      (MeasurableSet.univ.prod hB), prod_proj_prod P₁ P₂ Set.univ MeasurableSet.univ B hB,
      P₁.proj_univ, prodSnd_proj]

end FactorCommutativity

end TauCeti.ProjValMeasure

namespace OperatorDilation

namespace PosOpValMeasure

section DilationCompatibility

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
variable {K₂ : Type*} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- **Tensor-product compatibility for Naimark dilations.** If `(K₁, V₁, P₁)` and `(K₂, V₂, P₂)`
dilate `Q₁` and `Q₂` respectively, then
`(Completion (K₁ ⊗[ℂ] K₂), V₁.completionTensor V₂, P₁.prod P₂)`
dilates `Q₁.prod Q₂` on every measurable set `S : Set (X₁ × X₂)`. -/
theorem prod_dilation_compat
    {Q₁ : PosOpValMeasure X₁ H₁} {Q₂ : PosOpValMeasure X₂ H₂}
    (V₁ : H₁ →ₗᵢ[ℂ] K₁) (V₂ : H₂ →ₗᵢ[ℂ] K₂)
    (P₁ : TauCeti.ProjValMeasure X₁ K₁) (P₂ : TauCeti.ProjValMeasure X₂ K₂)
    (h₁ : ∀ (A : Set X₁) (hA : MeasurableSet A),
      V₁.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L V₁.toContinuousLinearMap = Q₁.op A hA)
    (h₂ : ∀ (B : Set X₂) (hB : MeasurableSet B),
      V₂.toContinuousLinearMap.adjoint ∘L P₂.proj B hB ∘L V₂.toContinuousLinearMap = Q₂.op B hB)
    (S : Set (X₁ × X₂)) (hS : MeasurableSet S) :
    (Q₁.prod Q₂).op S hS =
      (V₁.completionTensor V₂).toContinuousLinearMap.adjoint ∘L
        (P₁.prod P₂).proj S hS ∘L
        (V₁.completionTensor V₂).toContinuousLinearMap :=
  congrArg (fun Q : PosOpValMeasure (X₁ × X₂) _ ↦ Q.op S hS) (PosOpValMeasure.prod_unique
    Q₁ Q₂ ((P₁.prod P₂).toPosOpValMeasure.compress (V₁.completionTensor V₂)) fun A hA B hB ↦ by
    rw [PosOpValMeasure.compress_op, TauCeti.ProjValMeasure.toPosOpValMeasure_op,
      TauCeti.ProjValMeasure.prod_proj_prod P₁ P₂ A hA B hB,
      LinearIsometry.toContinuousLinearMap_completionTensor,
      ContinuousLinearMap.adjoint_completionTensor, ← ContinuousLinearMap.completionTensor_comp,
      ← ContinuousLinearMap.completionTensor_comp, h₁ A hA, h₂ B hB]).symm

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- **Minimality preservation for tensor-product Naimark dilations.** If `(K₁, V₁, P₁)` and
`(K₂, V₂, P₂)` have dense cyclic spans in `K₁` and `K₂`, then the cyclic span of
`(P₁.prod P₂).proj S hS ((V₁.completionTensor V₂) w)` is dense in
`Completion (K₁ ⊗[ℂ] K₂)`. -/
theorem prod_dilation_minimal (V₁ : H₁ →ₗᵢ[ℂ] K₁) (V₂ : H₂ →ₗᵢ[ℂ] K₂)
    (P₁ : TauCeti.ProjValMeasure X₁ K₁) (P₂ : TauCeti.ProjValMeasure X₂ K₂)
    (hmin₁ : Submodule.topologicalClosure (Submodule.span ℂ
      {P₁.proj A hA (V₁ ψ₁) | (A : Set X₁) (hA : MeasurableSet A) (ψ₁ : H₁)}) = ⊤)
    (hmin₂ : Submodule.topologicalClosure (Submodule.span ℂ
      {P₂.proj B hB (V₂ ψ₂) | (B : Set X₂) (hB : MeasurableSet B) (ψ₂ : H₂)}) = ⊤) :
    Submodule.topologicalClosure (Submodule.span ℂ
      {(P₁.prod P₂).proj S hS ((V₁.completionTensor V₂) w) |
        (S : Set (X₁ × X₂)) (hS : MeasurableSet S) (w : Completion (H₁ ⊗[ℂ] H₂))}) = ⊤ := by
  let K := Completion (K₁ ⊗[ℂ] K₂)
  let M : Submodule ℂ K := Submodule.topologicalClosure (Submodule.span ℂ
    {(P₁.prod P₂).proj S hS ((V₁.completionTensor V₂) w) |
      (S : Set (X₁ × X₂)) (hS : MeasurableSet S) (w : Completion (H₁ ⊗[ℂ] H₂))})
  have hM_closed : IsClosed (M : Set K) := Submodule.isClosed_topologicalClosure _
  have hrect : ∀ (A : Set X₁) (hA : MeasurableSet A) (ψ₁ : H₁)
      (B : Set X₂) (hB : MeasurableSet B) (ψ₂ : H₂),
      (((P₁.proj A hA (V₁ ψ₁) ⊗ₜ[ℂ] P₂.proj B hB (V₂ ψ₂) : K₁ ⊗[ℂ] K₂) : K)) ∈ M :=
    fun A hA ψ₁ B hB ψ₂ ↦ by
      rw [show (((P₁.proj A hA (V₁ ψ₁) ⊗ₜ[ℂ] P₂.proj B hB (V₂ ψ₂) : K₁ ⊗[ℂ] K₂) : K)) =
        (P₁.prod P₂).proj (A ×ˢ B) (hA.prod hB) ((V₁.completionTensor V₂)
          (((ψ₁ ⊗ₜ[ℂ] ψ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)))) by
        rw [LinearIsometry.completionTensor_coe_tmul,
          TauCeti.ProjValMeasure.prod_proj_prod P₁ P₂ A hA B hB,
          ContinuousLinearMap.completionTensor_coe_tmul]]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A ×ˢ B, hA.prod hB, _, rfl⟩)
  have hleft : ∀ (k₁ : K₁) (B : Set X₂) (hB : MeasurableSet B) (ψ₂ : H₂),
      (((k₁ ⊗ₜ[ℂ] P₂.proj B hB (V₂ ψ₂) : K₁ ⊗[ℂ] K₂) : K)) ∈ M := fun k₁ B hB ψ₂ ↦ by
    let L : K₁ →L[ℂ] K := Completion.toComplL.comp
      ((TensorProduct.mkL ℂ K₁ K₂).flip (P₂.proj B hB (V₂ ψ₂)))
    have hsub : Submodule.span ℂ
        {P₁.proj A hA (V₁ ψ₁) | (A : Set X₁) (hA : MeasurableSet A) (ψ₁ : H₁)} ≤
        M.comap L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, ψ₁, rfl⟩
      exact hrect A hA ψ₁ B hB ψ₂
    have hcl := Submodule.topologicalClosure_minimal _ hsub (hM_closed.preimage L.continuous)
    rw [hmin₁] at hcl
    exact hcl trivial
  have hall : ∀ Ψ : K, Ψ ∈ M := fun Ψ ↦
    Completion.induction_on Ψ hM_closed fun z ↦
      TensorProduct.inductionOn z
        (fun k₁ k₂ ↦ by
          let R : K₂ →L[ℂ] K := Completion.toComplL.comp (TensorProduct.mkL ℂ K₁ K₂ k₁)
          have hsub : Submodule.span ℂ
              {P₂.proj B hB (V₂ ψ₂) | (B : Set X₂) (hB : MeasurableSet B) (ψ₂ : H₂)} ≤
              M.comap R.toLinearMap := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨B, hB, ψ₂, rfl⟩
            exact hleft k₁ B hB ψ₂
          have hcl := Submodule.topologicalClosure_minimal _ hsub (hM_closed.preimage R.continuous)
          rw [hmin₂] at hcl
          exact hcl trivial)
        (fun _ _ hz₁ hz₂ ↦ by rw [Completion.coe_add]; exact M.add_mem hz₁ hz₂)
  exact eq_top_iff.mpr fun Ψ _ ↦ hall Ψ

end DilationCompatibility

end PosOpValMeasure

section NonVacuityWitness

private noncomputable def boolProjPairPVM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (p : Bool → (E →L[ℂ] E))
    (hp_mul : ∀ b₁ b₂ : Bool, p b₁ * p b₂ = if b₁ = b₂ then p b₁ else 0)
    (hp_sum : p true + p false = ContinuousLinearMap.id ℂ E)
    (hp_adj : ∀ b : Bool, IsSelfAdjoint (p b)) : TauCeti.ProjValMeasure Bool E where
  proj B _ := by
    classical exact (if true ∈ B then p true else 0) + (if false ∈ B then p false else 0)
  diag ξ := (‖p true ξ‖₊ ^ 2) • Measure.dirac true + (‖p false ξ‖₊ ^ 2) • Measure.dirac false
  diag_finite _ := inferInstance
  inner_proj B _ ξ := by
    classical
    have hdiag : ∀ b : Bool, ⟪ξ, p b ξ⟫_ℂ = ((‖p b ξ‖ ^ 2 : ℝ) : ℂ) := fun b ↦ by
      have hp_apply : p b ξ = p b (p b ξ) := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hp_mul b b]; simp
      have hsym : ⟪ξ, p b ξ⟫_ℂ = ⟪p b ξ, p b ξ⟫_ℂ := by
        conv_lhs => rw [hp_apply]
        exact ((hp_adj b).isSymmetric ξ (p b ξ)).symm
      rw [hsym, inner_self_eq_norm_sq_to_K]
      norm_cast
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;>
      simp [ht, hf, inner_add_right, hdiag, ENNReal.toReal_add]
  proj_univ := by classical simp [hp_sum]
  proj_inter B₁ B₂ _ _ := by
    classical
    have hTT := hp_mul true true; have hFF := hp_mul false false
    have hTF := hp_mul true false; have hFT := hp_mul false true
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at hTT hFF hTF hFT
    by_cases ht1 : true ∈ B₁ <;> by_cases hf1 : false ∈ B₁ <;>
      by_cases ht2 : true ∈ B₂ <;> by_cases hf2 : false ∈ B₂ <;>
      simp [ht1, hf1, ht2, hf2, add_mul, mul_add, hTT, hFF, hTF, hFT]

/-- Concrete bipartite qubit product POVM witness on `EuclideanSpace ℂ (Fin 2)`:
combines the noisy binary coin-flip qubit POVM `Q₁` with the computational-basis qubit PVM `P₂`
to produce a non-projective, non-scalar product POVM `Q₁.prod P₂.toPosOpValMeasure` together with an
explicit tensor-product Naimark dilation `(K₁, V₁.completionTensor LinearIsometry.id, P₁.prod P₂)`.
-/
theorem exists_bipartite_qubit_povm_prod_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let K₁ := EuclideanSpace ℂ (Bool × Fin 2)
    ∃ (Q₁ : PosOpValMeasure Bool H) (P₂ : TauCeti.ProjValMeasure Bool H)
      (V₁ : H →ₗᵢ[ℂ] K₁) (P₁ : TauCeti.ProjValMeasure Bool K₁),
      (Q₁.prod P₂.toPosOpValMeasure).op ({true} ×ˢ {true})
          ((MeasurableSet.singleton true).prod (MeasurableSet.singleton true)) *
        (Q₁.prod P₂.toPosOpValMeasure).op ({true} ×ˢ {true})
          ((MeasurableSet.singleton true).prod (MeasurableSet.singleton true)) ≠
        (Q₁.prod P₂.toPosOpValMeasure).op ({true} ×ˢ {true})
          ((MeasurableSet.singleton true).prod (MeasurableSet.singleton true)) ∧
      (Q₁.prod P₂.toPosOpValMeasure).op ({true} ×ˢ {true})
          ((MeasurableSet.singleton true).prod (MeasurableSet.singleton true)) ≠
        (3 / 4 : ℂ) • 1 ∧
      ∀ (S : Set (Bool × Bool)) (hS : MeasurableSet S),
        (Q₁.prod P₂.toPosOpValMeasure).op S hS =
          (V₁.completionTensor (LinearIsometry.id : H →ₗᵢ[ℂ] H)).toContinuousLinearMap.adjoint ∘L
            (P₁.prod P₂).proj S hS ∘L
            (V₁.completionTensor (LinearIsometry.id : H →ₗᵢ[ℂ] H)).toContinuousLinearMap := by
  classical
  intro H K₁
  have hro : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {ι : Type} (u : ι → E) (hu : Orthonormal ℂ u) (i j : ι),
      InnerProductSpace.rankOne ℂ (u i) (u i) * InnerProductSpace.rankOne ℂ (u j) (u j) =
        if i = j then InnerProductSpace.rankOne ℂ (u i) (u i) else 0 := fun u hu i j ↦
    ContinuousLinearMap.ext fun _ ↦ by
      by_cases hij : i = j <;>
        simp [hij, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hu, hu.1]
  let e : OrthonormalBasis (Fin 2) ℂ H := EuclideanSpace.basisFun (Fin 2) ℂ
  let p₂ : Bool → (H →L[ℂ] H) :=
    fun b ↦ InnerProductSpace.rankOne ℂ (e (if b then 0 else 1)) (e (if b then 0 else 1))
  have hp₂_mul : ∀ b₁ b₂ : Bool, p₂ b₁ * p₂ b₂ = if b₁ = b₂ then p₂ b₁ else 0 := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂ <;> simp [p₂, hro e e.orthonormal]
  have hp₂_sum : p₂ true + p₂ false = ContinuousLinearMap.id ℂ H := ContinuousLinearMap.ext fun ξ ↦
    by have hx := e.sum_repr' ξ; rw [Fin.sum_univ_two] at hx
       simpa [p₂, InnerProductSpace.rankOne_apply] using hx
  let P₂ : TauCeti.ProjValMeasure Bool H := boolProjPairPVM p₂ hp₂_mul hp₂_sum
    fun _ ↦ (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint
  let w : Bool → ℂ := fun b ↦
    if b then ((Real.sqrt (3 / 4) : ℝ) : ℂ) else ((Real.sqrt (1 / 4) : ℝ) : ℂ)
  have hw_sq : ∀ b, starRingEnd ℂ (w b) * w b = if b then (3 / 4 : ℂ) else (1 / 4 : ℂ) := by
    intro b; cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4),
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)] <;> norm_num
  let V₁ : H →ₗᵢ[ℂ] K₁ :=
    ({ toFun := fun ξ ↦ WithLp.toLp 2 (fun p : Bool × Fin 2 ↦ w p.1 * ξ.ofLp p.2)
       map_add' := fun _ _ ↦ by ext ⟨b, i⟩; exact mul_add (w b) _ _
       map_smul' := fun _ _ ↦ by ext ⟨b, i⟩; exact mul_left_comm (w b) _ _ } : H →ₗ[ℂ] K₁
    ).isometryOfInner fun ξ₁ ξ₂ ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Fintype.sum_prod_type,
        Fintype.sum_bool, Fin.sum_univ_two, RCLike.inner_apply, map_mul (starRingEnd ℂ)]
      have htr := hw_sq true; have hfl := hw_sq false
      simp only [↓reduceIte, Bool.false_eq_true] at htr hfl
      linear_combination
        (starRingEnd ℂ (ξ₁.ofLp 0) * ξ₂.ofLp 0 + starRingEnd ℂ (ξ₁.ofLp 1) * ξ₂.ofLp 1) *
          (htr + hfl)
  let e₁ : OrthonormalBasis (Bool × Fin 2) ℂ K₁ := EuclideanSpace.basisFun (Bool × Fin 2) ℂ
  let p₁ : Bool → (K₁ →L[ℂ] K₁) := fun b ↦ InnerProductSpace.rankOne ℂ (e₁ (b, 0)) (e₁ (b, 0)) +
      InnerProductSpace.rankOne ℂ (e₁ (b, 1)) (e₁ (b, 1))
  have hp₁_mul : ∀ b₁ b₂ : Bool, p₁ b₁ * p₁ b₂ = if b₁ = b₂ then p₁ b₁ else 0 := fun b₁ b₂ ↦ by
    cases b₁ <;> cases b₂ <;> simp [p₁, add_mul, mul_add, hro e₁ e₁.orthonormal]
  have hp₁_sum : p₁ true + p₁ false = ContinuousLinearMap.id ℂ K₁ :=
    ContinuousLinearMap.ext fun f ↦ by
      have hx := e₁.sum_repr' f
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two] at hx
      simpa [p₁, InnerProductSpace.rankOne_apply, add_assoc] using hx
  let P₁ : TauCeti.ProjValMeasure Bool K₁ := boolProjPairPVM p₁ hp₁_mul hp₁_sum fun _ ↦
    (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint.add
      (InnerProductSpace.isPositive_rankOne_self _).isSelfAdjoint
  let Q₁ : PosOpValMeasure Bool H := P₁.toPosOpValMeasure.compress V₁
  have hQ₁_true : Q₁.op {true} (MeasurableSet.singleton true) = (3 / 4 : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun ξ₂ ↦ ext_inner_left ℂ fun ξ₁ ↦ ?_
    have he₁_val : ∀ (ξ : H) (p : Bool × Fin 2), ⟪e₁ p, V₁ ξ⟫_ℂ = w p.1 * ξ.ofLp p.2 :=
      fun ξ p ↦ (e₁.repr_apply_apply (V₁ ξ) p).symm
    have he₁_val' : ∀ (ξ : H) (p : Bool × Fin 2), ⟪V₁ ξ, e₁ p⟫_ℂ =
        starRingEnd ℂ (w p.1) * starRingEnd ℂ (ξ.ofLp p.2) :=
      fun ξ p ↦ by rw [← inner_conj_symm, he₁_val, map_mul]
    rw [PosOpValMeasure.compress_op, TauCeti.ProjValMeasure.toPosOpValMeasure_op,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    simp only [P₁, boolProjPairPVM, Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true, add_zero,
      p₁, add_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      he₁_val, he₁_val', smul_apply, one_apply_eq_self]
    have htr := hw_sq true; simp only [↓reduceIte] at htr
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply]
    linear_combination
      (starRingEnd ℂ (ξ₁.ofLp 0) * ξ₂.ofLp 0 + starRingEnd ℂ (ξ₁.ofLp 1) * ξ₂.ofLp 1) * htr
  have hop_eq : (Q₁.prod P₂.toPosOpValMeasure).op ({true} ×ˢ {true})
      ((MeasurableSet.singleton true).prod (MeasurableSet.singleton true)) =
      ((3 / 4 : ℂ) • (1 : H →L[ℂ] H)).completionTensor (p₂ true) := by
    rw [PosOpValMeasure.prod_op_prod Q₁ P₂.toPosOpValMeasure {true}
      (MeasurableSet.singleton true) {true} (MeasurableSet.singleton true), hQ₁_true]
    simp [P₂, boolProjPairPVM]
  let φ : Fin 2 → (Completion (H ⊗[ℂ] H) →L[ℂ] Completion (H ⊗[ℂ] H)) → ℂ := fun b T ↦
    ⟪(((e 0 ⊗ₜ[ℂ] e b : H ⊗[ℂ] H) : Completion (H ⊗[ℂ] H))),
      T (((e 0 ⊗ₜ[ℂ] e b : H ⊗[ℂ] H) : Completion (H ⊗[ℂ] H)))⟫_ℂ
  have hφ : ∀ (b : Fin 2) (A B : H →L[ℂ] H),
      φ b (A.completionTensor B) = ⟪e 0, A (e 0)⟫_ℂ * ⟪e b, B (e b)⟫_ℂ := fun b A B ↦ by
    simp [φ, ContinuousLinearMap.completionTensor_coe_tmul, Completion.inner_coe,
      TensorProduct.inner_tmul]
  refine ⟨Q₁, P₂, V₁, P₁, ?_, ?_, fun S hS ↦ PosOpValMeasure.prod_dilation_compat V₁
    LinearIsometry.id P₁ P₂ (fun _ _ ↦ rfl)
    (fun B hB ↦ ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ by
      simp) S hS⟩
  · intro hidem
    have h1 : ((3 / 4 : ℂ) • (1 : H →L[ℂ] H)) * ((3 / 4 : ℂ) • 1) = (9 / 16 : ℂ) • 1 := by
      ext x; simp [smul_smul]; norm_num
    have hp2_e0 : p₂ true (e 0) = e 0 := by simp [p₂, InnerProductSpace.rankOne_apply]
    have hinner := congrArg (φ 0) hidem
    rw [hop_eq, ← ContinuousLinearMap.completionTensor_mul, h1,
      show p₂ true * p₂ true = p₂ true by simpa using hp₂_mul true true, hφ, hφ] at hinner
    simp only [smul_apply, one_apply_eq_self, inner_smul_right, hp2_e0,
      inner_self_eq_norm_sq_to_K, e.orthonormal.1 0] at hinner
    norm_num at hinner
  · intro hscalar
    have hp2_zero : p₂ true (e 1) = 0 := by
      simp [p₂, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp e.orthonormal]
    have hinner := congrArg (φ 1) hscalar
    rw [hop_eq, hφ] at hinner
    have hn1 : ‖(((e 0 ⊗ₜ[ℂ] e 1 : H ⊗[ℂ] H) : Completion (H ⊗[ℂ] H)))‖ = 1 := by
      rw [Completion.norm_coe, TensorProduct.norm_tmul, e.orthonormal.1 0, e.orthonormal.1 1,
        mul_one]
    simp only [φ, hp2_zero, inner_zero_right, mul_zero, smul_apply, one_apply_eq_self,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hn1] at hinner
    norm_num at hinner

end NonVacuityWitness

end OperatorDilation

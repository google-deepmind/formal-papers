/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.ALSpace
public import PaperLib.Analysis.Normed.BanachLattice.DualDedekind
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples

/-!
# Fremlin Banach-Lattice Structure on Completed Projective Tensor Products

This module constructs the canonical Fremlin Banach-lattice structure on
`TauCeti.CompletedProjectiveTensor ℝ X Y` when `X` is a real Banach lattice and `Y` is a complete
`AL`-Banach lattice (`HasALNorm Y`):

1. **Density of pairwise-disjoint algebraic tensors**
   (`exists_sum_tmul_pairwise_disjoint_norm_sub_lt`).
2. **Bidual sublattice embedding** (`bidualEmbedding`) into
   `OrderedDual (RegularOp X (OrderedDual Y))`, closed under `(·)⁺` via
   `posPart_bidualEmbedding_sum_tmul_of_pairwise_disjoint` and `exists_bidualEmbedding_eq_posPart`.
3. **Fremlin Theorem 2B `scoped` Banach-lattice instances** (`instPartialOrder`, `instLattice`,
   `instIsOrderedAddMonoid`, `instPosSMulMono`, `instSMulPosMono`, `instHasSolidNorm`) and dual
   cone characterizations (`le_iff_dual`, `nonneg_iff_dual`, `tmul_nonneg_of_nonneg`).
4. **Fremlin 1E(ii) exact projective norm and extreme-cone convex-combination density**
   (`norm_sum_tmul_of_nonneg_pairwise_disjoint`, `exists_convexComb_nonneg_sphere_tmul_dist_lt`).
5. **Non-vacuity witness** (`c0_lpOne_witness`) on `C₀(ℕ, ℝ) ⊗̂_π ℓ¹(ℕ, ℝ)`.

## Main declarations

- `BanachLattice.ProjectiveTensor.exists_sum_tmul_pairwise_disjoint_norm_sub_lt`
- `BanachLattice.ProjectiveTensor.bidualEmbedding`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_apply`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_tmul`,
  `BanachLattice.ProjectiveTensor.posPart_bidualEmbedding_sum_tmul_of_pairwise_disjoint`,
  `BanachLattice.ProjectiveTensor.exists_bidualEmbedding_eq_posPart`
- `BanachLattice.ProjectiveTensor.instPartialOrder`, `BanachLattice.ProjectiveTensor.instLattice`,
  `BanachLattice.ProjectiveTensor.instIsOrderedAddMonoid`,
  `BanachLattice.ProjectiveTensor.instPosSMulMono`,
  `BanachLattice.ProjectiveTensor.instSMulPosMono`,
  `BanachLattice.ProjectiveTensor.instHasSolidNorm`
- `BanachLattice.ProjectiveTensor.bidualEmbedding_le_iff`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_sup`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_inf`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_posPart`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_negPart`,
  `BanachLattice.ProjectiveTensor.bidualEmbedding_abs`,
  `BanachLattice.ProjectiveTensor.le_iff_dual`, `BanachLattice.ProjectiveTensor.nonneg_iff_dual`,
  `BanachLattice.ProjectiveTensor.tmul_nonneg_of_nonneg`
- `BanachLattice.ProjectiveTensor.norm_sum_tmul_of_nonneg_pairwise_disjoint`,
  `BanachLattice.ProjectiveTensor.exists_convexComb_nonneg_sphere_tmul_dist_lt`
- `BanachLattice.ProjectiveTensor.c0_lpOne_witness`

## References

* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open PaperLib (RegularOp)
open scoped TensorProduct ZeroAtInfty

namespace BanachLattice.ProjectiveTensor

/-! ### 1. Density of Pairwise-Disjoint Algebraic Tensors -/

section DisjointDensity

private lemma toTensorProduct_sum {X Y ι : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (f : ι → TauCeti.ProjectiveTensor ℝ X Y) :
    (∑ i ∈ s, f i).toTensorProduct = ∑ i ∈ s, (f i).toTensorProduct := by
  simp only [← TauCeti.ProjectiveTensor.linearEquiv_apply, map_sum]

private lemma coe_completion_sum {X Y ι : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (f : ι → TauCeti.ProjectiveTensor ℝ X Y) :
    ((∑ i ∈ s, f i : TauCeti.ProjectiveTensor ℝ X Y) :
      TauCeti.CompletedProjectiveTensor ℝ X Y) =
      ∑ i ∈ s, (f i : TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  map_sum (UniformSpace.Completion.toComplL :
    TauCeti.ProjectiveTensor ℝ X Y →L[ℝ] TauCeti.CompletedProjectiveTensor ℝ X Y) f s

private lemma exists_sum_tmul_pairwise_disjoint_norm_sub_lt_oc {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasOrderContinuousNorm Y]
    (u : TauCeti.CompletedProjectiveTensor ℝ X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (x : Fin M → X) (e : Fin M → Y),
      (∀ i, 0 ≤ e i) ∧ (∀ i j, i ≠ j → e i ⊓ e j = 0) ∧
      ‖u - ∑ i : Fin M,
        (↑(⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)‖ < ε := by
  obtain ⟨u₀, hu₀⟩ := (UniformSpace.Completion.denseRange_coe (α :=
    TauCeti.ProjectiveTensor ℝ X Y)).exists_dist_lt u (half_pos hε)
  have hu₀_norm : ‖u - (u₀ : TauCeti.CompletedProjectiveTensor ℝ X Y)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hu₀
  have hlt : TensorProduct.projectiveSeminorm ℝ X Y u₀.toTensorProduct < ‖u₀‖ + 1 := by
    rw [← TauCeti.ProjectiveTensor.norm_def]; linarith
  obtain ⟨r, x₀, y₀, hy₀_sum, _⟩ :=
    TensorProduct.exists_sum_tmul_eq_of_projectiveSeminorm_lt hlt
  let x₁ : Fin (r + r) → X := Fin.addCases x₀ (-x₀)
  let d : Fin (r + r) → Y := Fin.addCases (fun j ↦ (y₀ j)⁺) (fun j ↦ (y₀ j)⁻)
  have hd_nonneg : ∀ s, 0 ≤ d s := fun s ↦
    Fin.addCases (motive := fun s ↦ 0 ≤ d s)
      (fun j ↦ by simp only [d, Fin.addCases_left]; exact posPart_nonneg (y₀ j))
      (fun j ↦ by simp only [d, Fin.addCases_right]; exact negPart_nonneg (y₀ j)) s
  have hu₀_eq : u₀ = ∑ s : Fin (r + r), (⟨x₁ s ⊗ₜ d s⟩ : TauCeti.ProjectiveTensor ℝ X Y) := by
    apply TauCeti.ProjectiveTensor.ext
    rw [toTensorProduct_sum, Fin.sum_univ_add, ← hy₀_sum]
    simp only [x₁, d, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply, TensorProduct.neg_tmul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← sub_eq_add_neg, ← TensorProduct.tmul_sub, posPart_sub_negPart]
  let S : ℝ := ∑ s : Fin (r + r), ‖x₁ s‖
  let δ : ℝ := (ε / 2) / (S + 1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ norm_nonneg (x₁ s)
  have hδ : 0 < δ := div_pos (half_pos hε) (by linarith)
  obtain ⟨M, e, α, he0, hdisj, _, happrox⟩ := exists_fin_disjoint_approx_of_nonneg d hd_nonneg hδ
  let x : Fin M → X := fun i ↦ ∑ s : Fin (r + r), α s i • x₁ s
  have hsum_eq : (∑ i : Fin M, (⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y)).toTensorProduct =
      ∑ s : Fin (r + r), x₁ s ⊗ₜ[ℝ] ∑ i : Fin M, α s i • e i := by
    rw [toTensorProduct_sum]; simp only [x, TensorProduct.sum_tmul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul _ _ _
  let v₀ : TauCeti.ProjectiveTensor ℝ X Y :=
    ∑ i : Fin M, (⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
  have hdiff_tp : (u₀ - v₀).toTensorProduct =
      ∑ s : Fin (r + r), x₁ s ⊗ₜ[ℝ] (d s - ∑ i : Fin M, α s i • e i) := by
    rw [TauCeti.ProjectiveTensor.toTensorProduct_sub, hu₀_eq, toTensorProduct_sum, hsum_eq,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ (TensorProduct.tmul_sub _ _ _).symm
  have hdiff_norm : ‖u₀ - v₀‖ < ε / 2 := by
    rw [TauCeti.ProjectiveTensor.norm_def, hdiff_tp]
    have hle1 := TensorProduct.projectiveSeminorm_sum_tmul_le (𝕜 := ℝ) Finset.univ
      x₁ (fun s ↦ d s - ∑ i : Fin M, α s i • e i)
    have hle2 : ∑ s : Fin (r + r), ‖x₁ s‖ * ‖d s - ∑ i : Fin M, α s i • e i‖ ≤ S * δ :=
      (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (happrox s).le (norm_nonneg (x₁ s))).trans_eq
        (Finset.sum_mul _ _ _).symm
    exact hle1.trans_lt (hle2.trans_lt <| (mul_lt_mul_of_pos_right (lt_add_one S) hδ).trans_eq
      (mul_div_cancel₀ (ε / 2) (by linarith)))
  refine ⟨M, x, e, he0, hdisj, ?_⟩
  rw [← coe_completion_sum Finset.univ]
  calc ‖u - (v₀ : TauCeti.CompletedProjectiveTensor ℝ X Y)‖
      = ‖(u - u₀) + ((u₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) - v₀)‖ := by congr 1; abel
    _ ≤ ‖u - (u₀ : TauCeti.CompletedProjectiveTensor ℝ X Y)‖ + ‖u₀ - v₀‖ := by
        simpa only [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe] using
          norm_add_le (u - u₀) ((u₀ : TauCeti.CompletedProjectiveTensor ℝ X Y) - v₀)
    _ < ε / 2 + ε / 2 := add_lt_add hu₀_norm hdiff_norm
    _ = ε := add_halves ε

/-- **Density of pairwise-disjoint algebraic tensors**: when `Y` is a complete `AL`-space
(hence has order-continuous norm), every `u : TauCeti.CompletedProjectiveTensor ℝ X Y` is
norm-approximated within `ε > 0` by a finite sum `∑ i, x i ⊗ₜ e i` with `0 ≤ e i` pairwise
disjoint in `Y`. -/
theorem exists_sum_tmul_pairwise_disjoint_norm_sub_lt {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (u : TauCeti.CompletedProjectiveTensor ℝ X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (x : Fin M → X) (e : Fin M → Y),
      (∀ i, 0 ≤ e i) ∧ (∀ i j, i ≠ j → e i ⊓ e j = 0) ∧
      ‖u - ∑ i : Fin M,
        (↑(⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)‖ < ε :=
  let _ : HasOrderContinuousNorm Y := HasALNorm.hasOrderContinuousNorm
  exists_sum_tmul_pairwise_disjoint_norm_sub_lt_oc u hε

end DisjointDensity

/-! ### 2. Bidual Sublattice Embedding into `(𝓛_r(X, Y*))*` -/

section BidualEmbedding

open scoped OrderedDual.Dedekind

private lemma opNorm_comp_linearIsometryEquiv {E F G : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F →L[ℝ] G) (e : E ≃ₗᵢ[ℝ] F) :
    ‖f.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖f‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
      simpa [e.norm_map] using f.le_opNorm (e x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      simpa [e.symm.norm_map] using
        (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm y))

/-- Canonical linear isometry embedding of `TauCeti.CompletedProjectiveTensor ℝ X Y` into the
ordered dual `OrderedDual (RegularOp X (OrderedDual Y))`, sending `u` to
`T ↦ (dualEquivRegularOp X Y).symm T u`. -/
noncomputable def bidualEmbedding (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y] :
    TauCeti.CompletedProjectiveTensor ℝ X Y →ₗᵢ[ℝ]
      OrderedDual (RegularOp X (OrderedDual Y)) where
  toFun u := OrderedDual.toOrderedDual <|
    (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := TauCeti.CompletedProjectiveTensor ℝ X Y) u).comp
      (dualEquivRegularOp X Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' u v := OrderedDual.ext fun T ↦ by
    change ((NormedSpace.inclusionInDoubleDualLi ℝ
      (E := TauCeti.CompletedProjectiveTensor ℝ X Y) (u + v)).comp _) T = _
    rw [map_add]; rfl
  map_smul' c u := OrderedDual.ext fun T ↦ by
    change ((NormedSpace.inclusionInDoubleDualLi ℝ
      (E := TauCeti.CompletedProjectiveTensor ℝ X Y) (c • u)).comp _) T = _
    rw [map_smul]; rfl
  norm_map' u := by
    change ‖(NormedSpace.inclusionInDoubleDualLi ℝ
        (E := TauCeti.CompletedProjectiveTensor ℝ X Y) u).comp
        (dualEquivRegularOp X Y).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖u‖
    rw [opNorm_comp_linearIsometryEquiv]
    exact (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := TauCeti.CompletedProjectiveTensor ℝ X Y)).norm_map u

section EmbeddingEval

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]

/-- Pointwise evaluation of `BanachLattice.ProjectiveTensor.bidualEmbedding` on regular operators.
-/
@[simp, grind =]
theorem bidualEmbedding_apply
    (u : TauCeti.CompletedProjectiveTensor ℝ X Y) (T : RegularOp X (OrderedDual Y)) :
    OrderedDual.ofOrderedDual (bidualEmbedding X Y u) T = (dualEquivRegularOp X Y).symm T u := by
  unfold bidualEmbedding; rfl

/-- Bilinear evaluation of `BanachLattice.ProjectiveTensor.bidualEmbedding` on pure tensors. -/
@[grind =]
theorem bidualEmbedding_tmul (x : X) (y : Y) (T : RegularOp X (OrderedDual Y)) :
    OrderedDual.ofOrderedDual
        (bidualEmbedding X Y (↑(⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)) T =
      OrderedDual.ofOrderedDual (T x) y := by
  rw [bidualEmbedding_apply, dualEquivRegularOp_symm_apply]

end EmbeddingEval

private lemma principalBandProj_congr {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]
    {e₁ e₂ : E} (h : e₁ = e₂) (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) :
    principalBandProj h₁ = principalBandProj h₂ := by subst h; rfl

private lemma inf_sum_eq_zero_of_disjoint {ι E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {s : Finset ι} {a : E} {w : ι → E} (ha : 0 ≤ a)
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hdisj : ∀ j ∈ s, a ⊓ w j = 0) :
    a ⊓ (∑ j ∈ s, w j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr ha]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    have hs0 : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw0 k (Finset.mem_insert_of_mem hk)
    refine le_antisymm ?_
      (le_inf ha (add_nonneg (hw0 j (Finset.mem_insert_self j s)) (Finset.sum_nonneg hs0)))
    calc a ⊓ (w j + ∑ k ∈ s, w k)
        ≤ a ⊓ w j + a ⊓ (∑ k ∈ s, w k) := inf_add_le_add_inf ha
          (hw0 j (Finset.mem_insert_self j s)) (Finset.sum_nonneg hs0)
      _ = 0 := by rw [hdisj j (Finset.mem_insert_self j s),
          ih hs0 (fun k hk ↦ hdisj k (Finset.mem_insert_of_mem hk)), add_zero]

private lemma sum_principalBandProj_eq {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]
    (s : Finset ι) {e : ι → E} (he : ∀ i, 0 ≤ e i) (hdisj : ∀ i j, i ≠ j → e i ⊓ e j = 0) :
    ∑ i ∈ s, principalBandProj (he i) =
      principalBandProj (Finset.sum_nonneg (s := s) fun i _ ↦ he i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (principalBandProj_eq_zero_of_eq_zero
      (Finset.sum_nonneg (s := ∅) fun i _ ↦ he i) Finset.sum_empty).symm
  | insert a s has ih =>
    rw [Finset.sum_insert has, ih]
    have hsum0 : 0 ≤ ∑ i ∈ s, e i := Finset.sum_nonneg fun i _ ↦ he i
    have hdisj_as := inf_sum_eq_zero_of_disjoint (he a) (fun i _ ↦ he i) fun i hi ↦
      hdisj a i (fun h ↦ has (h ▸ hi))
    exact (principalBandProj_add_of_inf_eq_zero (he a) hsum0 hdisj_as).symm.trans
      (principalBandProj_congr (Finset.sum_insert has).symm (add_nonneg (he a) hsum0)
        (Finset.sum_nonneg (s := insert a s) fun i _ ↦ he i))

section BandRestriction

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [PosSMulMono ℝ Y] [HasSolidNorm Y]

private noncomputable def opBandRestriction
    (φ : X →L[ℝ] OrderedDual Y) (hφ : ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ φ z)
    (u₀ : X) (hu₀ : 0 ≤ u₀) : X →L[ℝ] OrderedDual Y :=
  let S : X → Set (OrderedDual Y) := fun w ↦ {ψ | ∃ n : ℕ, ψ = φ (w ⊓ n • u₀)}
  have hSne : ∀ w : X, (S w).Nonempty := fun w ↦ ⟨φ (w ⊓ 0 • u₀), 0, rfl⟩
  have hφ_mono : Monotone φ := fun _ _ hab ↦ by
    have hsub := hφ (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at hsub
  have hSbdd : ∀ {w : X}, 0 ≤ w → BddAbove (S w) := fun {w} _ ↦
    ⟨φ w, by rintro _ ⟨n, rfl⟩; exact hφ_mono inf_le_left⟩
  let σ : X → OrderedDual Y := fun w ↦ sSup (S w)
  have hσ_nonneg : ∀ {w : X}, 0 ≤ w → 0 ≤ σ w := fun {w} hw ↦
    le_csSup (hSbdd hw) ⟨0, by simp [inf_eq_right.mpr hw]⟩
  have hσ_le : ∀ {w : X}, 0 ≤ w → σ w ≤ φ w := fun {w} hw ↦
    csSup_le (hSne w) fun _ ⟨n, hn⟩ ↦ hn ▸ hφ_mono inf_le_left
  have hσ_add : ∀ {w₁ w₂ : X}, 0 ≤ w₁ → 0 ≤ w₂ → σ (w₁ + w₂) = σ w₁ + σ w₂ :=
    fun {w₁ w₂} hw₁ hw₂ ↦ le_antisymm
      (csSup_le (hSne (w₁ + w₂)) fun _ ⟨n, hn⟩ ↦ hn ▸ by
        have hinf : (w₁ + w₂) ⊓ n • u₀ ≤ w₁ ⊓ n • u₀ + w₂ ⊓ n • u₀ := by
          rw [inf_comm, inf_comm w₁, inf_comm w₂]
          exact inf_add_le_add_inf (nsmul_nonneg hu₀ n) hw₁ hw₂
        exact ((hφ_mono hinf).trans_eq (map_add φ _ _)).trans
          (add_le_add (le_csSup (hSbdd hw₁) ⟨n, rfl⟩) (le_csSup (hSbdd hw₂) ⟨n, rfl⟩)))
      (le_sub_iff_add_le.mp <| csSup_le (hSne w₁) <| by
        rintro _ ⟨m, rfl⟩
        refine le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp <| csSup_le (hSne w₂) ?_)
        rintro _ ⟨n, rfl⟩; refine le_sub_iff_add_le'.mpr ?_
        have hinf : w₁ ⊓ m • u₀ + w₂ ⊓ n • u₀ ≤ (w₁ + w₂) ⊓ (m + n) • u₀ :=
          le_inf (add_le_add inf_le_left inf_le_left)
            (by rw [add_nsmul]; exact add_le_add inf_le_right inf_le_right)
        exact ((map_add φ _ _).symm.trans_le (hφ_mono hinf)).trans
          (le_csSup (hSbdd (add_nonneg hw₁ hw₂)) ⟨m + n, rfl⟩))
  have hσ_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {w : X}, 0 ≤ w → σ (c • w) = c • σ w :=
    fun {c} hc {w} hw ↦ by
      rcases hc.eq_or_lt with rfl | hcpos
      · exact le_antisymm (by simpa using hσ_le le_rfl) (by simpa using hσ_nonneg le_rfl)
      · have hinf_smul : ∀ y z : X, c • (y ⊓ z) = (c • y) ⊓ (c • z) :=
          (OrderIso.smulRight (β := X) hcpos).map_inf
        refine le_antisymm (csSup_le (hSne (c • w)) ?_)
          ((le_inv_smul_iff_of_pos hcpos).mp (csSup_le (hSne w) ?_))
        · rintro _ ⟨n, rfl⟩
          obtain ⟨k, hk⟩ := exists_nat_ge (c⁻¹ * (n : ℝ))
          have hle_u : n • u₀ ≤ c • (k • u₀) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            exact smul_le_smul_of_nonneg_right
              (calc (n : ℝ) = c * (c⁻¹ * (n : ℝ)) := by field_simp [hcpos.ne']
                _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hk hcpos.le) hu₀
          exact ((hφ_mono (by rw [hinf_smul]; exact inf_le_inf_left _ hle_u)).trans_eq
            (map_smul φ c _)).trans
            (smul_le_smul_of_nonneg_left (le_csSup (hSbdd hw) ⟨k, rfl⟩) hcpos.le)
        · rintro _ ⟨n, rfl⟩; refine (le_inv_smul_iff_of_pos hcpos).mpr ?_
          obtain ⟨k, hk⟩ := exists_nat_ge (c * (n : ℝ))
          have hle_u : c • (n • u₀) ≤ k • u₀ := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            exact smul_le_smul_of_nonneg_right hk hu₀
          rw [← map_smul]
          exact (hφ_mono (by rw [hinf_smul]; exact inf_le_inf_left _ hle_u)).trans
            (le_csSup (hSbdd (smul_nonneg hcpos.le hw)) ⟨k, rfl⟩)
  let L : X →ₗ[ℝ] OrderedDual Y :=
    { toFun := fun x ↦ σ x⁺ - σ x⁻
      map_add' := fun x y ↦ by
        have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ := sub_eq_sub_iff_add_eq_add.mp <| by
          rw [posPart_sub_negPart]
          conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
          abel
        have hσ := congrArg σ h
        rw [hσ_add (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
          hσ_add (negPart_nonneg x) (negPart_nonneg y),
          hσ_add (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
          hσ_add (posPart_nonneg x) (posPart_nonneg y)] at hσ
        exact (sub_eq_sub_iff_add_eq_add.mpr hσ).trans (by abel)
      map_smul' := fun c x ↦ by
        have hpos : ∀ {a : ℝ} (_ : 0 ≤ a) (z : X), (a • z)⁺ = a • z⁺ := fun ha z ↦ by
          rcases ha.eq_or_lt with rfl | hapos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := X) hapos).map_sup z 0).symm
        have hneg : ∀ {a : ℝ} (_ : 0 ≤ a) (z : X), (a • z)⁻ = a • z⁻ := fun ha z ↦ by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply]
        rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, hσ_smul hc (posPart_nonneg x),
            hσ_smul hc (negPart_nonneg x), smul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            hσ_smul hnc (negPart_nonneg x), hσ_smul hnc (posPart_nonneg x)]
          simp [neg_smul, sub_eq_add_neg, add_comm] }
  L.mkContinuous ‖φ‖ fun x ↦ by
    change ‖σ x⁺ - σ x⁻‖ ≤ ‖φ‖ * ‖x‖
    have hp0 := hσ_nonneg (posPart_nonneg x); have hn0 := hσ_nonneg (negPart_nonneg x)
    have habs_le : |σ x⁺ - σ x⁻| ≤ φ |x| := by
      have h1 : |σ x⁺ - σ x⁻| ≤ σ x⁺ + σ x⁻ := abs_le'.mpr
        ⟨(sub_le_self _ hn0).trans (le_add_of_nonneg_right hn0),
          (neg_sub _ _).trans_le ((sub_le_self _ hp0).trans (le_add_of_nonneg_left hp0))⟩
      rw [← posPart_add_negPart x, map_add]
      exact h1.trans (add_le_add (hσ_le (posPart_nonneg x)) (hσ_le (negPart_nonneg x)))
    exact (HasSolidNorm.solid (habs_le.trans_eq (abs_of_nonneg (hφ (abs_nonneg x))).symm)).trans
      ((φ.le_opNorm |x|).trans_eq (by rw [norm_abs_eq_norm]))

private lemma opBandRestriction_apply_of_nonneg
    (φ : X →L[ℝ] OrderedDual Y) (hφ : ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ φ z)
    (u₀ : X) (hu₀ : 0 ≤ u₀) {w : X} (hw : 0 ≤ w) :
    opBandRestriction φ hφ u₀ hu₀ w =
      sSup {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ (w ⊓ n • u₀)} := by
  have h0 : sSup {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ ((0 : X) ⊓ n • u₀)} = 0 := by
    have hset : {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ ((0 : X) ⊓ n • u₀)} = {0} := by
      ext ψ; refine ⟨?_, fun hψ ↦ ⟨0, by simp [Set.mem_singleton_iff.mp hψ]⟩⟩
      rintro ⟨n, rfl⟩; rw [inf_eq_left.mpr (nsmul_nonneg hu₀ n), map_zero, Set.mem_singleton_iff]
    rw [hset, csSup_singleton]
  change sSup {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ (w⁺ ⊓ n • u₀)} -
      sSup {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ (w⁻ ⊓ n • u₀)} =
    sSup {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ (w ⊓ n • u₀)}
  rw [posPart_eq_self.mpr hw, negPart_eq_zero.mpr hw, h0, sub_zero]

private lemma opBandRestriction_nonneg_le
    (φ : X →L[ℝ] OrderedDual Y) (hφ : ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ φ z)
    (u₀ : X) (hu₀ : 0 ≤ u₀) :
    (∀ ⦃w : X⦄, 0 ≤ w → 0 ≤ opBandRestriction φ hφ u₀ hu₀ w) ∧
      (∀ ⦃w : X⦄, 0 ≤ w → opBandRestriction φ hφ u₀ hu₀ w ≤ φ w) := by
  have hφ_mono : Monotone φ := fun _ _ hab ↦ by
    have hsub := hφ (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at hsub
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [opBandRestriction_apply_of_nonneg φ hφ u₀ hu₀ hw]
    exact le_csSup ⟨φ w, fun _ ⟨n, hn⟩ ↦ hn ▸ hφ_mono inf_le_left⟩
      ⟨0, by simp [inf_eq_right.mpr hw]⟩
  · rw [opBandRestriction_apply_of_nonneg φ hφ u₀ hu₀ hw]
    exact csSup_le ⟨φ (w ⊓ 0 • u₀), 0, rfl⟩ fun _ ⟨n, hn⟩ ↦ hn ▸ hφ_mono inf_le_left

private lemma opBandRestriction_apply_self
    (φ : X →L[ℝ] OrderedDual Y) (hφ : ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ φ z)
    (u₀ : X) (hu₀ : 0 ≤ u₀) : opBandRestriction φ hφ u₀ hu₀ u₀ = φ u₀ := by
  refine le_antisymm ((opBandRestriction_nonneg_le φ hφ u₀ hu₀).2 hu₀) ?_
  rw [opBandRestriction_apply_of_nonneg φ hφ u₀ hu₀ hu₀]
  have hφ_mono : Monotone φ := fun _ _ hab ↦ by
    have hsub := hφ (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at hsub
  exact le_csSup ⟨φ u₀, fun _ ⟨n, hn⟩ ↦ hn ▸ hφ_mono inf_le_left⟩ ⟨1, by simp⟩

private lemma opBandRestriction_apply_of_inf_eq_zero
    (φ : X →L[ℝ] OrderedDual Y) (hφ : ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ φ z)
    (u₀ : X) (hu₀ : 0 ≤ u₀) {v : X} (hv : 0 ≤ v) (hdisj : v ⊓ u₀ = 0) :
    opBandRestriction φ hφ u₀ hu₀ v = 0 := by
  rw [opBandRestriction_apply_of_nonneg φ hφ u₀ hu₀ hv]
  have hset : {ψ : OrderedDual Y | ∃ n : ℕ, ψ = φ (v ⊓ n • u₀)} = {0} := by
    ext ψ; refine ⟨?_, fun hψ ↦ ⟨0, by simp [Set.mem_singleton_iff.mp hψ, inf_eq_right.mpr hv]⟩⟩
    rintro ⟨n, rfl⟩; rw [inf_nsmul_eq_zero hv hu₀ hdisj n, map_zero, Set.mem_singleton_iff]
  rw [hset, csSup_singleton]

end BandRestriction

section BidualPosPart

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]

/-- **Positive-part preservation on pairwise-disjoint finite tensor sums**: when `e i ≥ 0` are
pairwise disjoint in `Y`, the positive part of `bidualEmbedding X Y (∑ i, x i ⊗ₜ e i)` equals
`bidualEmbedding X Y (∑ i, (x i)⁺ ⊗ₜ e i)`. -/
theorem posPart_bidualEmbedding_sum_tmul_of_pairwise_disjoint
    {M : ℕ} (x : Fin M → X) (e : Fin M → Y)
    (he : ∀ i, 0 ≤ e i) (hdisj : ∀ i j, i ≠ j → e i ⊓ e j = 0) :
    (bidualEmbedding X Y (∑ i : Fin M,
        (↑(⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)))⁺ =
      bidualEmbedding X Y (∑ i : Fin M,
        (↑(⟨(x i)⁺ ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)) := by
  have : HasOrderContinuousNorm Y := HasALNorm.hasOrderContinuousNorm
  let u : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    ∑ i : Fin M, (⟨x i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
  let uPos : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    ∑ i : Fin M, (⟨(x i)⁺ ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
  change (bidualEmbedding X Y u)⁺ = bidualEmbedding X Y uPos
  refine le_antisymm ?_ ?_
  · rw [posPart_def]
    refine sup_le (fun T hT ↦ ?_) (fun T hT ↦ ?_)
    · change OrderedDual.ofOrderedDual (bidualEmbedding X Y u) T ≤
        OrderedDual.ofOrderedDual (bidualEmbedding X Y uPos) T
      simp only [u, uPos, map_sum, FunLike.coe_sum, Finset.sum_apply, bidualEmbedding_tmul]
      exact Finset.sum_le_sum fun i _ ↦
        RegularOp.monotone_of_nonneg hT (le_posPart (x i)) (e i) (he i)
    · change 0 ≤ OrderedDual.ofOrderedDual (bidualEmbedding X Y uPos) T
      simp only [uPos, map_sum, FunLike.coe_sum, Finset.sum_apply, bidualEmbedding_tmul]
      exact Finset.sum_nonneg fun i _ ↦ hT (posPart_nonneg (x i)) (e i) (he i)
  · intro T hT
    let P : Fin M → Y →L[ℝ] Y := fun i ↦ principalBandProj (he i)
    let TP : Fin M → X →L[ℝ] OrderedDual Y := fun i ↦
      (OrderedDual.dualMap (P i)).comp T.toContinuousLinearMap
    have hTP0 : ∀ i, ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ TP i z := fun i z hz y hy ↦ by
      change 0 ≤ OrderedDual.ofOrderedDual (T z) (P i y)
      exact hT hz (P i y) (principalBandProj_nonneg (he i) hy)
    let R : Fin M → X →L[ℝ] OrderedDual Y := fun i ↦
      opBandRestriction (TP i) (hTP0 i) (x i)⁺ (posPart_nonneg (x i))
    have hR0 : ∀ i, ∀ ⦃z : X⦄, 0 ≤ z → 0 ≤ R i z := fun i ↦
      (opBandRestriction_nonneg_le (TP i) (hTP0 i) (x i)⁺ (posPart_nonneg (x i))).1
    have hR_le : ∀ i, ∀ ⦃z : X⦄, 0 ≤ z → R i z ≤ TP i z := fun i ↦
      (opBandRestriction_nonneg_le (TP i) (hTP0 i) (x i)⁺ (posPart_nonneg (x i))).2
    let S : RegularOp X (OrderedDual Y) := ∑ i : Fin M, RegularOp.ofNonneg (R i) (hR0 i)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ RegularOp.ofNonneg_nonneg (R i) (hR0 i)
    have hS_apply : ∀ w : X, S w = ∑ i : Fin M, R i w := fun w ↦ by
      simp [S, RegularOp.ofNonneg_apply]
    have hST : S ≤ T := fun z hz y hy ↦ by
      have hP_sum : ∑ i : Fin M, P i y ≤ y := by
        have h1 : (∑ i : Fin M, P i) y ≤ y := by
          rw [sum_principalBandProj_eq Finset.univ he hdisj]
          exact principalBandProj_le (Finset.sum_nonneg fun i _ ↦ he i) hy
        simpa [FunLike.coe_sum, Finset.sum_apply] using h1
      calc OrderedDual.ofOrderedDual (S z) y
          = ∑ i : Fin M, OrderedDual.ofOrderedDual (R i z) y := by
              rw [hS_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
        _ ≤ ∑ i : Fin M, OrderedDual.ofOrderedDual (TP i z) y :=
              Finset.sum_le_sum fun i _ ↦ hR_le i hz y hy
        _ = OrderedDual.ofOrderedDual (T z) (∑ i : Fin M, P i y) := by rw [map_sum]; rfl
        _ ≤ OrderedDual.ofOrderedDual (T z) y := by
              have hsub := RegularOp.nonneg_iff.mp hT hz (y - ∑ i : Fin M, P i y)
                (sub_nonneg.mpr hP_sum)
              simp only [map_sub, map_zero, zero_apply, sub_self] at hsub; linarith
    have hR_diag : ∀ i : Fin M, R i (x i) = TP i (x i)⁺ := fun i ↦ by
      conv_lhs => rw [← posPart_sub_negPart (x i)]
      rw [map_sub, opBandRestriction_apply_self, opBandRestriction_apply_of_inf_eq_zero _ _ _ _
        (negPart_nonneg (x i)) (by rw [inf_comm]; exact posPart_inf_negPart_eq_zero (x i)),
        sub_zero]
    have hR_off : ∀ i j : Fin M, i ≠ j →
        OrderedDual.ofOrderedDual (R i (x j)) (e j) = 0 := fun i j hij ↦ by
      have hTP_zero : ∀ ⦃w : X⦄, 0 ≤ w →
          OrderedDual.ofOrderedDual (TP i w) (e j) = 0 := fun w _ ↦ by
        change OrderedDual.ofOrderedDual (T w) (P i (e j)) = 0
        rw [principalBandProj_eq_zero_of_inf_eq_zero (he i) (he j) (hdisj j i hij.symm), map_zero]
      have hR_zero : ∀ ⦃w : X⦄, 0 ≤ w →
          OrderedDual.ofOrderedDual (R i w) (e j) = 0 := fun w hw ↦
        le_antisymm ((hR_le i hw (e j) (he j)).trans_eq (hTP_zero hw)) (hR0 i hw (e j) (he j))
      rw [← posPart_sub_negPart (x j)]
      simp only [map_sub, sub_apply, hR_zero (posPart_nonneg (x j)),
        hR_zero (negPart_nonneg (x j)), sub_zero]
    have heval_S : OrderedDual.ofOrderedDual (bidualEmbedding X Y u) S =
        OrderedDual.ofOrderedDual (bidualEmbedding X Y uPos) T := by
      simp only [u, uPos, map_sum, FunLike.coe_sum, Finset.sum_apply, bidualEmbedding_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hS_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
        Finset.sum_eq_single j (fun i _ hij ↦ hR_off i j hij)
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem), hR_diag j]
      change OrderedDual.ofOrderedDual (T (x j)⁺) (P j (e j)) = _
      rw [principalBandProj_self (he j)]
    change OrderedDual.ofOrderedDual (bidualEmbedding X Y uPos) T ≤
      OrderedDual.ofOrderedDual (bidualEmbedding X Y u)⁺ T
    have h1 := (le_posPart (bidualEmbedding X Y u)) S hS0
    have h2 : OrderedDual.ofOrderedDual (bidualEmbedding X Y u)⁺ S ≤
        OrderedDual.ofOrderedDual (bidualEmbedding X Y u)⁺ T := by
      have hsub : 0 ≤ OrderedDual.ofOrderedDual (bidualEmbedding X Y u)⁺ (T - S) :=
        posPart_nonneg (bidualEmbedding X Y u) (T - S) (sub_nonneg.mpr hST)
      rw [map_sub, sub_nonneg] at hsub; exact hsub
    exact heval_S ▸ h1.trans h2

/-- Every element `u` of `TauCeti.CompletedProjectiveTensor ℝ X Y` has the positive part of its
bidual image `(bidualEmbedding X Y u)⁺` inside the range of `bidualEmbedding X Y`. -/
theorem exists_bidualEmbedding_eq_posPart
    (u : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    ∃ v : TauCeti.CompletedProjectiveTensor ℝ X Y,
      bidualEmbedding X Y v = (bidualEmbedding X Y u)⁺ := by
  have hclosed : IsClosed (Set.range (bidualEmbedding X Y)) := by
    rw [← Set.image_univ]
    exact ((LinearIsometry.isComplete_image_iff (bidualEmbedding X Y)).mpr isComplete_univ).isClosed
  choose M x e he0 hdisj hu_approx using fun n : ℕ ↦
    exists_sum_tmul_pairwise_disjoint_norm_sub_lt u (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  let uSeq : ℕ → TauCeti.CompletedProjectiveTensor ℝ X Y := fun n ↦
    ∑ i : Fin (M n), (⟨x n i ⊗ₜ e n i⟩ : TauCeti.ProjectiveTensor ℝ X Y)
  have hu_lim : Tendsto uSeq atTop (𝓝 u) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hu_approx n).trans_le ((by gcongr : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans
      hN.le)
  have hmem : ∀ n : ℕ, (bidualEmbedding X Y (uSeq n))⁺ ∈ Set.range (bidualEmbedding X Y) :=
    fun n ↦ ⟨_, (posPart_bidualEmbedding_sum_tmul_of_pairwise_disjoint (x n) (e n) (he0 n)
      (hdisj n)).symm⟩
  exact hclosed.mem_of_tendsto
    ((continuous_posPart.comp (bidualEmbedding X Y).continuous).tendsto u |>.comp hu_lim)
    (Eventually.of_forall hmem)

end BidualPosPart

end BidualEmbedding

/-! ### 3. Fremlin Theorem 2B Scoped Banach-Lattice Instances -/

section BanachLatticeInstances

open scoped OrderedDual.Dedekind

section ConeOrder

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]

/-- Scoped partial order on `TauCeti.CompletedProjectiveTensor ℝ X Y` pulled back along
`bidualEmbedding X Y`. -/
@[instance_reducible]
noncomputable scoped instance instPartialOrder :
    PartialOrder (TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  PartialOrder.lift (bidualEmbedding X Y) (bidualEmbedding X Y).injective

/-- Scoped `IsOrderedAddMonoid` instance on `TauCeti.CompletedProjectiveTensor ℝ X Y`. -/
scoped instance instIsOrderedAddMonoid :
    IsOrderedAddMonoid (TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  Function.Injective.isOrderedAddMonoid (bidualEmbedding X Y) (fun _ _ ↦ map_add _ _ _) Iff.rfl

/-- Scoped `PosSMulMono ℝ` instance on `TauCeti.CompletedProjectiveTensor ℝ X Y`. -/
scoped instance instPosSMulMono :
    PosSMulMono ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  PosSMulMono.lift (bidualEmbedding X Y) Iff.rfl (fun _ _ ↦ map_smul _ _ _)

/-- Scoped `SMulPosMono ℝ` instance on `TauCeti.CompletedProjectiveTensor ℝ X Y`. -/
scoped instance instSMulPosMono :
    SMulPosMono ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  SMulPosMono.lift (bidualEmbedding X Y) Iff.rfl (fun _ _ ↦ map_smul _ _ _) (map_zero _)

/-- Order comparison on `TauCeti.CompletedProjectiveTensor ℝ X Y` via `bidualEmbedding X Y`. -/
@[grind =]
theorem bidualEmbedding_le_iff (u v : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y u ≤ bidualEmbedding X Y v ↔ u ≤ v := Iff.rfl

/-- Dual characterization of the projective cone order: `u ≤ v` iff `φ u ≤ φ v` for every
continuous linear functional `φ` nonnegative on `X₊ ⊗ Y₊`. -/
theorem le_iff_dual {u v : TauCeti.CompletedProjectiveTensor ℝ X Y} :
    u ≤ v ↔ ∀ φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y),
      (∀ x : X, 0 ≤ x → ∀ y : Y, 0 ≤ y →
        0 ≤ φ (↑(⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)) → φ u ≤ φ v := by
  rw [← bidualEmbedding_le_iff, OrderedDual.le_iff]
  refine ⟨fun h φ hφ ↦ ?_, fun h T hT ↦ ?_⟩
  · simpa using h (dualEquivRegularOp X Y φ) ((dualEquivRegularOp_nonneg_iff φ).mpr hφ)
  · let φ := (dualEquivRegularOp X Y).symm T
    simpa [φ] using h φ ((dualEquivRegularOp_nonneg_iff φ).mp (by simp [φ, hT]))

/-- Dual characterization of the projective positive cone: `0 ≤ u` iff `0 ≤ φ u` for every
continuous linear functional `φ` nonnegative on `X₊ ⊗ Y₊`. -/
theorem nonneg_iff_dual {u : TauCeti.CompletedProjectiveTensor ℝ X Y} :
    0 ≤ u ↔ ∀ φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y),
      (∀ x : X, 0 ≤ x → ∀ y : Y, 0 ≤ y →
        0 ≤ φ (↑(⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)) → 0 ≤ φ u := by
  simpa only [map_zero] using (le_iff_dual (u := (0 : TauCeti.CompletedProjectiveTensor ℝ X Y))
    (v := u))

/-- Pure tensors `x ⊗ₜ y` with `0 ≤ x` and `0 ≤ y` are nonnegative in the projective Banach
lattice `TauCeti.CompletedProjectiveTensor ℝ X Y`. -/
theorem tmul_nonneg_of_nonneg {x : X} {y : Y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (↑(⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
      TauCeti.CompletedProjectiveTensor ℝ X Y) :=
  nonneg_iff_dual.mpr fun _ hφ ↦ hφ x hx y hy

end ConeOrder

section LatticeAndNorm

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]

/-- Scoped vector-lattice (`Lattice`) instance on `TauCeti.CompletedProjectiveTensor ℝ X Y`
(Fremlin Theorem 2B). -/
@[instance_reducible]
noncomputable scoped instance instLattice :
    Lattice (TauCeti.CompletedProjectiveTensor ℝ X Y) where
  toPartialOrder := instPartialOrder
  sup u v := Classical.choose (exists_bidualEmbedding_eq_posPart (u - v)) + v
  inf u v := u - Classical.choose (exists_bidualEmbedding_eq_posPart (u - v))
  le_sup_left u v := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_add, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
      posPart_def, sup_add, sub_add_cancel, zero_add]; exact le_sup_left
  le_sup_right u v := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_add, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
      posPart_def, sup_add, sub_add_cancel, zero_add]; exact le_sup_right
  sup_le u v _ hu hw := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_add, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
      posPart_def, sup_add, sub_add_cancel, zero_add]; exact sup_le hu hw
  inf_le_left u v := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_sub, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
      posPart_def, sub_sup, sub_sub_cancel, sub_zero, inf_comm]; exact inf_le_left
  inf_le_right u v := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_sub, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
      posPart_def, sub_sup, sub_sub_cancel, sub_zero, inf_comm]; exact inf_le_right
  le_inf _ v w hv hw := (bidualEmbedding_le_iff _ _).mp <| by
    rw [map_sub, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (v - w)), map_sub,
      posPart_def, sub_sup, sub_sub_cancel, sub_zero, inf_comm]; exact le_inf hv hw

/-- `bidualEmbedding` preserves binary suprema. -/
@[simp, grind =]
theorem bidualEmbedding_sup (u v : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y (u ⊔ v) = bidualEmbedding X Y u ⊔ bidualEmbedding X Y v := by
  change bidualEmbedding X Y (Classical.choose (exists_bidualEmbedding_eq_posPart (u - v)) + v) = _
  rw [map_add, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
    posPart_def, sup_add, sub_add_cancel, zero_add]

/-- `bidualEmbedding` preserves binary infima. -/
@[simp, grind =]
theorem bidualEmbedding_inf (u v : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y (u ⊓ v) = bidualEmbedding X Y u ⊓ bidualEmbedding X Y v := by
  change bidualEmbedding X Y (u - Classical.choose (exists_bidualEmbedding_eq_posPart (u - v))) = _
  rw [map_sub, Classical.choose_spec (exists_bidualEmbedding_eq_posPart (u - v)), map_sub,
    posPart_def, sub_sup, sub_sub_cancel, sub_zero, inf_comm]

/-- `bidualEmbedding` preserves positive parts. -/
@[simp, grind =]
theorem bidualEmbedding_posPart (u : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y u⁺ = (bidualEmbedding X Y u)⁺ := by
  rw [posPart_def, posPart_def, bidualEmbedding_sup, map_zero]

/-- `bidualEmbedding` preserves negative parts. -/
@[simp, grind =]
theorem bidualEmbedding_negPart (u : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y u⁻ = (bidualEmbedding X Y u)⁻ := by
  rw [negPart_def, negPart_def, bidualEmbedding_sup, map_neg, map_zero]

/-- `bidualEmbedding` preserves lattice absolute values. -/
@[simp, grind =]
theorem bidualEmbedding_abs (u : TauCeti.CompletedProjectiveTensor ℝ X Y) :
    bidualEmbedding X Y |u| = |bidualEmbedding X Y u| := by
  rw [abs, abs, bidualEmbedding_sup, map_neg]

/-- Scoped solid-norm instance on `TauCeti.CompletedProjectiveTensor ℝ X Y`, making it a real
Banach lattice whenever `X` is a real Banach lattice and `Y` is a complete `AL`-Banach lattice. -/
scoped instance instHasSolidNorm :
    HasSolidNorm (TauCeti.CompletedProjectiveTensor ℝ X Y) where
  solid {u v} huv := by
    rw [← (bidualEmbedding X Y).norm_map u, ← (bidualEmbedding X Y).norm_map v]
    refine HasSolidNorm.solid ?_
    rw [← bidualEmbedding_abs, ← bidualEmbedding_abs]
    exact (bidualEmbedding_le_iff |u| |v|).mpr huv

end LatticeAndNorm

end BanachLatticeInstances

/-! ### 4. Fremlin 1E(ii) Exact Projective Norm and Extreme-Cone Density -/

section ProjectiveNormAndConvex

/-- **Fremlin Lemma 1E(ii)**: in `X ⊗̂_π Y` with `HasALNorm Y`, the projective norm of a finite
sum `∑ i, z i ⊗ₜ e i` with `0 ≤ z i` and `0 ≤ e i` pairwise disjoint in `Y` equals
`∑ i, ‖z i‖ * ‖e i‖`. -/
theorem norm_sum_tmul_of_nonneg_pairwise_disjoint {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    {M : ℕ} (z : Fin M → X) (e : Fin M → Y)
    (hz : ∀ i, 0 ≤ z i) (he : ∀ i, 0 ≤ e i) (hdisj : ∀ i j, i ≠ j → e i ⊓ e j = 0) :
    ‖∑ i : Fin M,
        (↑(⟨z i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
          TauCeti.CompletedProjectiveTensor ℝ X Y)‖ =
      ∑ i : Fin M, ‖z i‖ * ‖e i‖ := by
  have : HasOrderContinuousNorm Y := HasALNorm.hasOrderContinuousNorm
  let u : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    ∑ i : Fin M, (↑(⟨z i ⊗ₜ e i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
      TauCeti.CompletedProjectiveTensor ℝ X Y)
  refine le_antisymm ?_ ?_
  · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [UniformSpace.Completion.norm_coe, TauCeti.ProjectiveTensor.norm_mk_tmul]
  · choose f hf0 hf_norm hfz using fun i : Fin M ↦ HasSolidNorm.exists_pos_dual_norm_eq (hz i)
    let P : Fin M → Y →L[ℝ] Y := fun i ↦ principalBandProj (he i)
    let B : X →L[ℝ] Y →L[ℝ] ℝ :=
      ∑ i : Fin M, (OrderedDual.ofOrderedDual (f i)).smulRight
        ((NormedSpace.alNormFunctional (E := Y)).comp (P i))
    have hB_norm : ‖B‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
      rw [Real.norm_eq_abs]
      have hterm_le : ∀ i : Fin M,
          |OrderedDual.ofOrderedDual (f i) x * NormedSpace.alNormFunctional (P i y)| ≤
            ‖x‖ * NormedSpace.alNormFunctional (P i |y|) := fun i ↦ by
        have hfx : |OrderedDual.ofOrderedDual (f i) x| ≤ ‖x‖ :=
          (Real.norm_eq_abs _).symm.trans_le (((OrderedDual.ofOrderedDual (f i)).le_opNorm x).trans
            ((mul_le_mul_of_nonneg_right (hf_norm i) (norm_nonneg x)).trans_eq (one_mul _)))
        have hPy : |NormedSpace.alNormFunctional (P i y)| ≤
            NormedSpace.alNormFunctional (P i |y|) := by
          have hp0 := NormedSpace.alNormFunctional_nonneg_of_nonneg
            (principalBandProj_nonneg (he i) (posPart_nonneg y))
          have hn0 := NormedSpace.alNormFunctional_nonneg_of_nonneg
            (principalBandProj_nonneg (he i) (negPart_nonneg y))
          have hsub : NormedSpace.alNormFunctional (P i y) =
              NormedSpace.alNormFunctional (P i y⁺) - NormedSpace.alNormFunctional (P i y⁻) := by
            conv_lhs => rw [← posPart_sub_negPart y, map_sub, map_sub]
          have hadd : NormedSpace.alNormFunctional (P i |y|) =
              NormedSpace.alNormFunctional (P i y⁺) + NormedSpace.alNormFunctional (P i y⁻) := by
            rw [← posPart_add_negPart y, map_add, map_add]
          rw [hsub, hadd, abs_le]; exact ⟨by linarith, by linarith⟩
        rw [abs_mul]; exact mul_le_mul hfx hPy (abs_nonneg _) (norm_nonneg x)
      have hP_sum_le : ∑ i : Fin M, P i |y| ≤ |y| := by
        have h1 : (∑ i : Fin M, P i) |y| ≤ |y| := by
          rw [sum_principalBandProj_eq Finset.univ he hdisj]
          exact principalBandProj_le (Finset.sum_nonneg fun i _ ↦ he i) (abs_nonneg y)
        simpa [FunLike.coe_sum, Finset.sum_apply] using h1
      calc |B x y|
          = |∑ i : Fin M, OrderedDual.ofOrderedDual (f i) x *
              NormedSpace.alNormFunctional (P i y)| := by
              simp [B, ContinuousLinearMap.smulRight_apply]
        _ ≤ ∑ i : Fin M, |OrderedDual.ofOrderedDual (f i) x *
              NormedSpace.alNormFunctional (P i y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin M, ‖x‖ * NormedSpace.alNormFunctional (P i |y|) :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ‖x‖ * NormedSpace.alNormFunctional (∑ i : Fin M, P i |y|) := by
            rw [← Finset.mul_sum, map_sum]
        _ ≤ ‖x‖ * NormedSpace.alNormFunctional |y| := mul_le_mul_of_nonneg_left (by
            have hsub := NormedSpace.alNormFunctional_nonneg_of_nonneg (sub_nonneg.mpr hP_sum_le)
            rw [map_sub] at hsub; linarith) (norm_nonneg x)
        _ = ‖x‖ * ‖y‖ := by
            rw [NormedSpace.alNormFunctional_apply_of_nonneg (abs_nonneg y), norm_abs_eq_norm]
    let φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) :=
      TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ B
    have hφ_norm : ‖φ‖ ≤ 1 := by
      simpa [φ, (TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).norm_map] using hB_norm
    have hφ_u : φ u = ∑ j : Fin M, ‖z j‖ * ‖e j‖ := by
      simp only [u, map_sum, φ, TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
        TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [B, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      rw [Finset.sum_eq_single j]
      · simp only [hfz j, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [principalBandProj_self (he j), NormedSpace.alNormFunctional_apply_of_nonneg (he j)]
      · intro i _ hij
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [principalBandProj_eq_zero_of_inf_eq_zero (he i) (he j) (hdisj j i hij.symm),
          map_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    exact hφ_u.symm.trans_le <| (Real.le_norm_self _).trans <| (φ.le_opNorm u).trans <|
      (mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg u)).trans_eq (one_mul _)

/-- **Convex-hull density of positive rank-one sphere tensors**: every nonnegative unit-norm
element `u` of `TauCeti.CompletedProjectiveTensor ℝ X Y` lies within `ε > 0` of a strict convex
combination `∑ i, lam i • (x i ⊗ₜ y i)` of nonnegative unit vectors `x i ∈ S⁺_X` and `y i ∈ S⁺_Y`.
-/
theorem exists_convexComb_nonneg_sphere_tmul_dist_lt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    {u : TauCeti.CompletedProjectiveTensor ℝ X Y} (hu0 : 0 ≤ u) (hu1 : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (lam : Fin n → ℝ),
      (∀ i, 0 < lam i) ∧ (∑ i : Fin n, lam i = 1) ∧
      ∃ (x : Fin n → X) (y : Fin n → Y),
        (∀ i, 0 ≤ x i ∧ x i ∈ Metric.sphere (0 : X) 1) ∧
        (∀ i, 0 ≤ y i ∧ y i ∈ Metric.sphere (0 : Y) 1) ∧
        ‖u - ∑ i : Fin n, lam i •
          (↑(⟨x i ⊗ₜ y i⟩ : TauCeti.ProjectiveTensor ℝ X Y) :
            TauCeti.CompletedProjectiveTensor ℝ X Y)‖ < ε := by
  let δ : ℝ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨M, x₀, e₀, he₀, hdisj₀, hv₀_approx⟩ :=
    exists_sum_tmul_pairwise_disjoint_norm_sub_lt u hδ
  let emb (a : X) (b : Y) : TauCeti.CompletedProjectiveTensor ℝ X Y :=
    (⟨a ⊗ₜ b⟩ : TauCeti.ProjectiveTensor ℝ X Y)
  let v₀ : TauCeti.CompletedProjectiveTensor ℝ X Y := ∑ i : Fin M, emb (x₀ i) (e₀ i)
  let v : TauCeti.CompletedProjectiveTensor ℝ X Y := ∑ i : Fin M, emb (x₀ i)⁺ (e₀ i)
  have hv_eq_pos : v = v₀⁺ := (bidualEmbedding X Y).injective <| by
    open scoped OrderedDual.Dedekind in rw [bidualEmbedding_posPart]
    exact (posPart_bidualEmbedding_sum_tmul_of_pairwise_disjoint x₀ e₀ he₀ hdisj₀).symm
  have huv_lt : ‖u - v‖ < δ := by
    have hpos_lip : ‖u⁺ - v₀⁺‖ ≤ ‖u - v₀‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        lipschitzWith_posPart.dist_le_mul u v₀
    rw [hv_eq_pos, ← posPart_eq_self.mpr hu0]; exact hpos_lip.trans_lt hv₀_approx
  let c : ℝ := ‖v‖
  have hc_sum : c = ∑ i : Fin M, ‖(x₀ i)⁺‖ * ‖e₀ i‖ :=
    norm_sum_tmul_of_nonneg_pairwise_disjoint (fun i ↦ (x₀ i)⁺) e₀
      (fun i ↦ posPart_nonneg (x₀ i)) he₀ hdisj₀
  have hc_abs : |c - 1| < δ := by
    have h1 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    rw [hu1] at h1; exact h1.trans_lt huv_lt
  have hc_pos : 0 < c := by linarith [(abs_lt.mp hc_abs).1, min_le_right (ε / 3) (1 / 2)]
  let S : Finset (Fin M) := Finset.univ.filter fun i ↦ ‖(x₀ i)⁺‖ * ‖e₀ i‖ ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hc0 : c = 0 := hc_sum.trans <| Finset.sum_eq_zero fun i _ ↦ by
      by_contra hne
      exact Finset.notMem_empty i (hS_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    linarith
  let n : ℕ := S.card
  let σ : Fin n ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lam : Fin n → ℝ := fun j ↦ (‖(x₀ (σ j).val)⁺‖ * ‖e₀ (σ j).val‖) / c
  let x : Fin n → X := fun j ↦ (‖(x₀ (σ j).val)⁺‖)⁻¹ • (x₀ (σ j).val)⁺
  let y : Fin n → Y := fun j ↦ (‖e₀ (σ j).val‖)⁻¹ • e₀ (σ j).val
  have hx_ne : ∀ j : Fin n, ‖(x₀ (σ j).val)⁺‖ ≠ 0 := fun j ↦
    left_ne_zero_of_mul (Finset.mem_filter.mp (σ j).property).2
  have hy_ne : ∀ j : Fin n, ‖e₀ (σ j).val‖ ≠ 0 := fun j ↦
    right_ne_zero_of_mul (Finset.mem_filter.mp (σ j).property).2
  have hlam_pos : ∀ j : Fin n, 0 < lam j := fun j ↦ div_pos (mul_pos
    ((norm_nonneg _).lt_of_ne' (hx_ne j)) ((norm_nonneg _).lt_of_ne' (hy_ne j))) hc_pos
  have hlam_sum : ∑ j : Fin n, lam j = 1 := by
    have hsum_all : ∑ i ∈ S, ‖(x₀ i)⁺‖ * ‖e₀ i‖ = c :=
      (Finset.sum_filter_of_ne fun _ _ h ↦ h).trans hc_sum.symm
    have hsum_S : ∑ j : Fin n, ‖(x₀ (σ j).val)⁺‖ * ‖e₀ (σ j).val‖ = c := by
      rw [← hsum_all, ← Finset.sum_coe_sort S]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    simp only [lam, ← Finset.sum_div, hsum_S, div_self hc_pos.ne']
  have hx_sphere : ∀ j : Fin n, 0 ≤ x j ∧ x j ∈ Metric.sphere (0 : X) 1 := fun j ↦ by
    refine ⟨smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (posPart_nonneg _), ?_⟩
    rw [mem_sphere_zero_iff_norm]
    simp only [x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg ((x₀ (σ j).val)⁺)))]
    exact inv_mul_cancel₀ (hx_ne j)
  have hy_sphere : ∀ j : Fin n, 0 ≤ y j ∧ y j ∈ Metric.sphere (0 : Y) 1 := fun j ↦ by
    refine ⟨smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (he₀ _), ?_⟩
    rw [mem_sphere_zero_iff_norm]
    simp only [y, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (e₀ (σ j).val)))]
    exact inv_mul_cancel₀ (hy_ne j)
  let w : TauCeti.CompletedProjectiveTensor ℝ X Y := ∑ j : Fin n, lam j • emb (x j) (y j)
  have hw_eq : w = c⁻¹ • v := by
    have hterm : ∀ j : Fin n,
        lam j • emb (x j) (y j) = c⁻¹ • emb (x₀ (σ j).val)⁺ (e₀ (σ j).val) := fun j ↦ by
      have htp : lam j • (x j ⊗ₜ[ℝ] y j) = c⁻¹ • ((x₀ (σ j).val)⁺ ⊗ₜ[ℝ] e₀ (σ j).val) := by
        dsimp only [x, y, lam]
        rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_smul, smul_smul]
        congr 1; field_simp [hx_ne j, hy_ne j, hc_pos.ne']
      dsimp only [emb]
      rw [← UniformSpace.Completion.coe_smul, ← TauCeti.ProjectiveTensor.mk_smul, htp,
        TauCeti.ProjectiveTensor.mk_smul, UniformSpace.Completion.coe_smul]
    have hv_S : ∑ i ∈ S, emb (x₀ i)⁺ (e₀ i) = v :=
      Finset.sum_filter_of_ne fun i _ hne ↦ by
        by_contra h0; apply hne; dsimp only [emb]
        rw [← norm_le_zero_iff, UniformSpace.Completion.norm_coe,
          TauCeti.ProjectiveTensor.norm_mk_tmul, h0]
    calc w = c⁻¹ • ∑ j : Fin n, emb (x₀ (σ j).val)⁺ (e₀ (σ j).val) := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = c⁻¹ • ∑ i ∈ S, emb (x₀ i)⁺ (e₀ i) := by
          rw [← Finset.sum_coe_sort S]; congr 1; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      _ = c⁻¹ • v := by rw [hv_S]
  have hwv_norm : ‖v - w‖ < δ := by
    rw [hw_eq, show v - c⁻¹ • v = (1 - c⁻¹) • v by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs]
    have heq_abs : |1 - c⁻¹| * ‖v‖ = |c - 1| := by
      change |1 - c⁻¹| * c = |c - 1|
      rw [show |1 - c⁻¹| * c = |(1 - c⁻¹) * c| by rw [abs_mul, abs_of_pos hc_pos],
        sub_mul, one_mul, inv_mul_cancel₀ hc_pos.ne', abs_sub_comm]
    exact heq_abs ▸ hc_abs
  refine ⟨n, Finset.card_pos.mpr hS_ne, lam, hlam_pos, hlam_sum, x, y, hx_sphere, hy_sphere, ?_⟩
  calc ‖u - w‖ = ‖(u - v) + (v - w)‖ := by congr 1; abel
    _ ≤ ‖u - v‖ + ‖v - w‖ := norm_add_le _ _
    _ < δ + δ := add_lt_add huv_lt hwv_norm
    _ < ε := by linarith [min_le_left (ε / 3) (1 / 2)]

end ProjectiveNormAndConvex

/-! ### 5. Concrete Non-Vacuity Witness on `C₀(ℕ, ℝ) ⊗̂_π ℓ¹(ℕ, ℝ)` -/

section NonVacuityWitness

/-- Non-vacuity witness: `TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)`
is nontrivial, complete, and carries the scoped Fremlin `Lattice` and `HasSolidNorm` Banach-lattice
structure. -/
theorem c0_lpOne_witness :
    Nontrivial (TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      CompleteSpace (TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      Nonempty (Lattice (TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1))) ∧
      HasSolidNorm (TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  let x₀ : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 (1 : ℝ)
  let y₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 (1 : ℝ)
  have hx₀ : 0 ≤ x₀ := ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ by
    simp only [FunLike.coe_zero, Pi.zero_apply, x₀, ZeroAtInftyContinuousMap.single_apply]
    split_ifs <;> norm_num
  have hy₀ : 0 ≤ y₀ := lp.single_nonneg_iff.mpr zero_le_one
  let t₀ : TauCeti.CompletedProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1) :=
    (⟨x₀ ⊗ₜ y₀⟩ : TauCeti.ProjectiveTensor ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 1))
  have ht₀_norm : ‖t₀‖ = 1 := by
    have h1 := norm_sum_tmul_of_nonneg_pairwise_disjoint (X := C₀(ℕ, ℝ))
      (Y := lp (fun _ : ℕ ↦ ℝ) 1) (M := 1) (fun _ ↦ x₀) (fun _ ↦ y₀)
      (fun _ ↦ hx₀) (fun _ ↦ hy₀) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
    rw [show t₀ = _ from rfl, h1,
      show ‖x₀‖ = 1 by simp [x₀, ZeroAtInftyContinuousMap.norm_single],
      show ‖y₀‖ = 1 by simp [y₀, lp.norm_single], mul_one]
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at ht₀_norm; exact zero_ne_one ht₀_norm
  exact ⟨⟨⟨t₀, 0, ht₀_ne⟩⟩, inferInstance, ⟨inferInstance⟩, inferInstance⟩

end NonVacuityWitness

end BanachLattice.ProjectiveTensor

end

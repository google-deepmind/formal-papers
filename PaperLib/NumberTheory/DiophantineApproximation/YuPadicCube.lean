/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicBox
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Prékopa–Leindler Cube-Slice Ratios and Quotient Sumset Box Bounds

This module proves the two key geometric volume estimates for weighted `ℓ_∞` boxes:

1. `cubeSliceVol_slice_ratio` and `cubeSliceVol_div_latCovolume_le`: via Fubini along
   `latSpan h M_J ⊕ (latSpan h M_J)ᗮ`, Prékopa–Leindler central-slice maximality, and the
   exact coordinate-projection determinant identity,
   `((∏ j ∈ J, h j) / 2 ^ J.card) * (cubeSliceVol h Λ₀ / V(Λ₀)) ≤ cubeSliceVol h M_J / V(M_J)`.
2. `quotient_inter_sumset_box_ncard_ge`, `inter_sumset_box_ncard_ge`, and
   `quotient_inter_sumset_box_two_pow_ncard_ge`: unified quotient-sumset lower bounds on
   `mkQ Λ₁ '' (N ∩ sumset t (weightedBox h Λ₀ U))` yielding `cubeSliceVol h N` when `Λ₁ = ⊥`
   and `2 ^ d` for general saturated `Λ₁ ≤ N`.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix ENNReal Pointwise

namespace NumberField.YuPadic

section PrekopaLeindlerSliceRatio

private theorem exists_coordSlice_complement_basis {n : ℕ}
    (Λ₀ : Submodule ℤ (Fin n → ℤ)) (J : Finset (Fin n)) (M_J : Submodule ℤ (Fin n → ℤ))
    (hM_eq : M_J = {x : Fin n → ℤ | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0})
    (hM_rk : Module.finrank ℤ M_J + J.card = Module.finrank ℤ Λ₀)
    (eqvJ : Fin J.card ≃ J) :
    ∃ (b₁ : Module.Basis (Module.Free.ChooseBasisIndex ℤ M_J) ℤ M_J)
      (b₂ : Fin J.card → Λ₀)
      (b₀ : Module.Basis (Module.Free.ChooseBasisIndex ℤ M_J ⊕ Fin J.card) ℤ Λ₀),
      (∀ i, (b₀ (Sum.inl i) : Fin n → ℤ) = (b₁ i : Fin n → ℤ)) ∧
      (∀ a, b₀ (Sum.inr a) = b₂ a) ∧
      (Matrix.of fun a b : Fin J.card ↦ (b₂ a).val (eqvJ b).val).det ≠ 0 := by
  classical
  let k := J.card
  have hM_le : M_J ≤ Λ₀ := fun x hx ↦ by
    have h' : x ∈ (M_J : Set (Fin n → ℤ)) := hx; rw [hM_eq] at h'; exact h'.1
  have hM_zero : ∀ x ∈ M_J, ∀ j ∈ J, x j = 0 := fun x hx j hj ↦ by
    have h' : x ∈ (M_J : Set (Fin n → ℤ)) := hx; rw [hM_eq] at h'; exact h'.2 j hj
  let M_J' : Submodule ℤ Λ₀ := M_J.comap Λ₀.subtype
  have hsat_M : ∀ x ∈ Λ₀, ∀ c : ℤ, c ≠ 0 → c • x ∈ M_J → x ∈ M_J := by
    intro x hx c hc hcx
    have hcx' : c • x ∈ (M_J : Set (Fin n → ℤ)) := hcx
    rw [hM_eq] at hcx'
    change x ∈ (M_J : Set (Fin n → ℤ)); rw [hM_eq]
    refine ⟨hx, fun j hj ↦ ?_⟩
    have := hcx'.2 j hj; simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  have htf : Module.IsTorsionFree ℤ (Λ₀ ⧸ M_J') := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hsat_M x.val x.property c hc hcq)
  let _ : Module.Free ℤ (Λ₀ ⧸ M_J') := Module.free_of_finite_type_torsion_free'
  let b₁ := Module.Free.chooseBasis ℤ M_J
  let bQ0 := Module.Free.chooseBasis ℤ (Λ₀ ⧸ M_J')
  let projJ : Λ₀ →ₗ[ℤ] (J → ℤ) :=
    { toFun := fun x j ↦ x.val j.val
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  have hπ_inj : Function.Injective (Submodule.liftQ M_J' projJ (by
      intro x hx; ext j; exact hM_zero x.val hx j.val j.property)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective M_J' q with ⟨x, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    change x.val ∈ (M_J : Set (Fin n → ℤ)); rw [hM_eq]
    refine ⟨x.property, fun j hj ↦ ?_⟩
    exact congrFun hq ⟨j, hj⟩
  choose b₂0 hb₂0 using fun i ↦ Submodule.Quotient.mk_surjective M_J' (bQ0 i)
  have hcardQ : Fintype.card (Module.Free.ChooseBasisIndex ℤ (Λ₀ ⧸ M_J')) = k := by
    let f₀ : Module.Free.ChooseBasisIndex ℤ M_J ⊕
        Module.Free.ChooseBasisIndex ℤ (Λ₀ ⧸ M_J') → Λ₀ :=
      Sum.elim (fun i ↦ ⟨(b₁ i).val, hM_le (b₁ i).property⟩) b₂0
    have hli : LinearIndependent ℤ f₀ := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hQ : ∑ j, c (Sum.inr j) • bQ0 j = 0 := by
        have h0 := congrArg (Submodule.mkQ M_J') hc
        rw [map_sum, map_zero, Fintype.sum_sum_type] at h0
        simp only [f₀, Sum.elim_inl, Sum.elim_inr] at h0
        have h1 : ∑ i, Submodule.mkQ M_J' (c (Sum.inl i) • ⟨(b₁ i).val, hM_le
            (b₁ i).property⟩) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [map_zsmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M_J').mpr
                (b₁ i).property,
              smul_zero]
        rw [h1, zero_add] at h0
        convert h0 using 2 with j
        rw [map_zsmul, Submodule.mkQ_apply, hb₂0 j]
      have hc2 := Fintype.linearIndependent_iff.mp bQ0.linearIndependent _ hQ
      rw [Fintype.sum_sum_type] at hc
      simp only [f₀, Sum.elim_inl, Sum.elim_inr] at hc
      have h2 : ∑ j, c (Sum.inr j) • b₂0 j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hc2 j, zero_smul]
      rw [h2, add_zero] at hc
      have h1 : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
        apply Subtype.ext
        have h := congrArg (Subtype.val : Λ₀ → Fin n → ℤ) hc
        simp only [Submodule.coe_sum, SetLike.val_smul] at h ⊢; exact h
      have hc1 := Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h1
      intro s; cases s with | inl i => exact hc1 i | inr j => exact hc2 j
    have hsp : Submodule.span ℤ (Set.range f₀) = ⊤ := by
      rw [eq_top_iff]; intro x _
      let y : Λ₀ := ∑ j, bQ0.repr (Submodule.mkQ M_J' x) j • b₂0 j
      have hy : y ∈ Submodule.span ℤ (Set.range f₀) :=
        Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      have hdiff : (x - y).val ∈ M_J := by
        change x - y ∈ M_J'; rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.mkQ M_J' (x - y) = 0; rw [map_sub, sub_eq_zero]
        dsimp only [y]; rw [map_sum]
        have hterm : ∀ j, Submodule.mkQ M_J' (bQ0.repr (Submodule.mkQ M_J' x) j • b₂0 j) =
            bQ0.repr (Submodule.mkQ M_J' x) j • bQ0 j := fun j ↦ by
          rw [map_zsmul]
          change _ • Submodule.Quotient.mk (b₂0 j) = _
          rw [hb₂0 j]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, bQ0.sum_repr]
      have hd_mem : x - y ∈ Submodule.span ℤ (Set.range f₀) := by
        have hEq : x - y = ∑ i, b₁.repr ⟨(x - y).val, hdiff⟩ i • f₀ (Sum.inl i) := by
          apply Subtype.ext
          have hsr := congrArg (Subtype.val : M_J → Fin n → ℤ) (b₁.sum_repr ⟨(x - y).val, hdiff⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at hsr ⊢; exact hsr.symm
        rw [hEq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      simpa using Submodule.add_mem _ hd_mem hy
    let b₀ := Module.Basis.mk hli (le_of_eq hsp.symm)
    have h1 := Module.finrank_eq_card_basis b₀
    have h2 := Module.finrank_eq_card_basis b₁
    rw [Fintype.card_sum] at h1; omega
  let eqvQ : Fin k ≃ Module.Free.ChooseBasisIndex ℤ (Λ₀ ⧸ M_J') :=
    (Fintype.equivFinOfCardEq hcardQ).symm
  let b₂ : Fin k → Λ₀ := fun a ↦ b₂0 (eqvQ a)
  let bQ : Module.Basis (Fin k) ℤ (Λ₀ ⧸ M_J') := bQ0.reindex eqvQ.symm
  have hbQ_eq : ∀ a : Fin k, Submodule.mkQ M_J' (b₂ a) = bQ a := fun a ↦ by
    simp only [b₂, bQ, Module.Basis.reindex_apply, Equiv.symm_symm, Submodule.mkQ_apply]
    exact hb₂0 (eqvQ a)
  let f₀ : Module.Free.ChooseBasisIndex ℤ M_J ⊕ Fin k → Λ₀ :=
    Sum.elim (fun i ↦ ⟨(b₁ i).val, hM_le (b₁ i).property⟩) b₂
  have hf₀_li : LinearIndependent ℤ f₀ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hQ : ∑ j : Fin k, c (Sum.inr j) • bQ j = 0 := by
      have h0 := congrArg (Submodule.mkQ M_J') hc
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h0
      simp only [f₀, Sum.elim_inl, Sum.elim_inr] at h0
      have h1 : ∑ i, Submodule.mkQ M_J' (c (Sum.inl i) • ⟨(b₁ i).val, hM_le (b₁ i).property⟩) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [map_zsmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M_J').mpr
              (b₁ i).property,
            smul_zero]
      rw [h1, zero_add] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, hbQ_eq j]
    have hc2 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hQ
    rw [Fintype.sum_sum_type] at hc
    simp only [f₀, Sum.elim_inl, Sum.elim_inr] at hc
    have h2 : ∑ j, c (Sum.inr j) • b₂ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hc2 j, zero_smul]
    rw [h2, add_zero] at hc
    have h1 : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
      apply Subtype.ext
      have h := congrArg (Subtype.val : Λ₀ → Fin n → ℤ) hc
      simp only [Submodule.coe_sum, SetLike.val_smul] at h ⊢; exact h
    have hc1 := Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h1
    intro s; cases s with | inl i => exact hc1 i | inr j => exact hc2 j
  have hf₀_sp : Submodule.span ℤ (Set.range f₀) = ⊤ := by
    rw [eq_top_iff]; intro x _
    let y : Λ₀ := ∑ j : Fin k, bQ.repr (Submodule.mkQ M_J' x) j • b₂ j
    have hy : y ∈ Submodule.span ℤ (Set.range f₀) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    have hdiff : (x - y).val ∈ M_J := by
      change x - y ∈ M_J'; rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ M_J' (x - y) = 0; rw [map_sub, sub_eq_zero]
      dsimp only [y]; rw [map_sum]
      have hterm : ∀ j : Fin k, Submodule.mkQ M_J' (bQ.repr (Submodule.mkQ M_J' x) j • b₂ j) =
          bQ.repr (Submodule.mkQ M_J' x) j • bQ j := fun j ↦ by
        rw [map_zsmul, hbQ_eq j]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, bQ.sum_repr]
    have hd_mem : x - y ∈ Submodule.span ℤ (Set.range f₀) := by
      have hEq : x - y = ∑ i, b₁.repr ⟨(x - y).val, hdiff⟩ i • f₀ (Sum.inl i) := by
        apply Subtype.ext
        have hsr := congrArg (Subtype.val : M_J → Fin n → ℤ) (b₁.sum_repr ⟨(x - y).val, hdiff⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at hsr ⊢; exact hsr.symm
      rw [hEq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    simpa using Submodule.add_mem _ hd_mem hy
  let b₀ : Module.Basis (Module.Free.ChooseBasisIndex ℤ M_J ⊕ Fin k) ℤ Λ₀ :=
    Module.Basis.mk hf₀_li (le_of_eq hf₀_sp.symm)
  let Zint : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b ↦ (b₂ a).val (eqvJ b).val
  have hZdet_ne : Zint.det ≠ 0 := by
    intro h0
    let Zq : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix Zint
    have hZq0 : Zq.det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨c, hc_ne, hcsum⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hZq0
    let denom : ℕ := ∏ a : Fin k, (c a).den
    have hdenom_pos : 0 < denom := Finset.prod_pos fun a _ ↦ (c a).pos
    let ci : Fin k → ℤ := fun a ↦ (c a * (denom : ℚ)).num
    have hci_eq : ∀ a, (ci a : ℚ) = c a * (denom : ℚ) := fun a ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun a : Fin k ↦ (c a).den) (Finset.mem_univ a)
      have hq' : c a * (denom : ℚ) = ((c a).num * (q : ℤ) : ℤ) := by
        dsimp only [denom]; rw [hq, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
      dsimp only [ci]; rw [hq', Rat.num_intCast]
    have hsum_bQ : ∑ a : Fin k, ci a • bQ a = 0 := by
      apply hπ_inj
      rw [map_zero, map_sum]
      ext j
      simp only [Finset.sum_apply, Pi.zero_apply]
      have hq0 : ((∑ a : Fin k, ci a * (b₂ a).val j.val : ℤ) : ℚ) = 0 := by
        have hj' : ∑ a : Fin k, c a * ((b₂ a).val j.val : ℚ) = 0 := by
          have hj := congrFun hcsum (eqvJ.symm j)
          rw [Pi.zero_apply] at hj; rw [← hj]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          change c a * ((b₂ a).val j.val : ℚ) = c a * ((b₂ a).val (eqvJ (eqvJ.symm j)).val : ℚ)
          rw [Equiv.apply_symm_apply]
        calc ((∑ a : Fin k, ci a * (b₂ a).val j.val : ℤ) : ℚ)
            = ∑ a : Fin k, (ci a : ℚ) * ((b₂ a).val j.val : ℚ) := by simp
          _ = (denom : ℚ) * ∑ a : Fin k, c a * ((b₂ a).val j.val : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [hci_eq a]; ring
          _ = 0 := by rw [hj', mul_zero]
      have hz0 : ∑ a : Fin k, ci a * (b₂ a).val j.val = 0 := by exact_mod_cast hq0
      rw [← hz0]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_zsmul, ← hbQ_eq a]
      rfl
    have hci0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent ci hsum_bQ
    apply hc_ne; ext a
    have h1 : (ci a : ℚ) = 0 := by rw [hci0 a]; simp
    rw [hci_eq a] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_ne_zero.mpr hdenom_pos.ne')
  exact ⟨b₁, b₂, b₀, fun i ↦ by simp [b₀, f₀], fun a ↦ by simp [b₀, f₀], hZdet_ne⟩

/-- Helper: bound the volume of the coordinate-slab projection `A_proj ⊆ Vᗮ` by
`(latCovolume h Λ₀ / latCovolume h M_J) / (∏ j ∈ J, h j) * 2 ^ J.card`. -/
private theorem volume_coordSlice_proj_le {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ₀ : Submodule ℤ (Fin n → ℤ)) (J : Finset (Fin n))
    (M_J : Submodule ℤ (Fin n → ℤ))
    (hM_eq : M_J = {x : Fin n → ℤ | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0})
    (hM_rk : Module.finrank ℤ M_J + J.card = Module.finrank ℤ Λ₀)
    (hdim_Vp : Module.finrank ℝ ((Submodule.comap (latSpan h Λ₀).subtype (latSpan h M_J))ᗮ :
        Submodule ℝ (latSpan h Λ₀)) = J.card)
    (hV_zero : ∀ v : Submodule.comap (latSpan h Λ₀).subtype (latSpan h M_J),
        ∀ j ∈ J, ((v : latSpan h Λ₀) : EuclideanSpace ℝ (Fin n)) j = 0) :
    let W := latSpan h Λ₀
    let V : Submodule ℝ W := (latSpan h M_J).comap W.subtype
    ∃ c : ℝ, 0 < c ∧ c ≤ (latCovolume h Λ₀ / latCovolume h M_J) / (∏ j ∈ J, h j) ∧
      volume {w : (Vᗮ : Submodule ℝ W) |
          ∀ j ∈ J, |((w : W) : EuclideanSpace ℝ (Fin n)) j| ≤ 1} =
        ENNReal.ofReal c * (2 : ENNReal) ^ J.card := by
  classical
  let k := J.card
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h Λ₀
  let W_M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h M_J
  have hM_le : M_J ≤ Λ₀ := fun x hx ↦ by
    have h' : x ∈ (M_J : Set (Fin n → ℤ)) := hx
    rw [hM_eq] at h'; exact h'.1
  have hWM_le : W_M ≤ W := latSpan_mono hM_le
  let V : Submodule ℝ W := W_M.comap W.subtype
  let A_proj : Set (Vᗮ : Submodule ℝ W) :=
    {w | ∀ j ∈ J, |((w : W) : EuclideanSpace ℝ (Fin n)) j| ≤ 1}
  let ob_P : OrthonormalBasis (Fin k) ℝ (Vᗮ : Submodule ℝ W) :=
    (stdOrthonormalBasis ℝ (Vᗮ : Submodule ℝ W)).reindex (finCongr hdim_Vp)
  let eqvJ : Fin k ≃ J := (Fintype.equivOfCardEq (by simp [k])).symm
  let M : Matrix (Fin k) (Fin k) ℝ := fun b l ↦
    (((ob_P l : (Vᗮ : Submodule ℝ W)) : W) : EuclideanSpace ℝ (Fin n)) (eqvJ b).val
  obtain ⟨b₁, b₂, b₀, hb₀_inl, hb₀_inr, hZdet_ne⟩ :=
    exists_coordSlice_complement_basis Λ₀ J M_J hM_eq hM_rk eqvJ
  let Zint : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b ↦ (b₂ a).val (eqvJ b).val
  let _ : W_M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W_M
  let z_amb : Fin k → EuclideanSpace ℝ (Fin n) := fun a ↦
    weightedEmbed h (b₂ a).val - (W_M.starProjection (weightedEmbed h (b₂ a).val) : _)
  have hz_mem_W : ∀ a, z_amb a ∈ W := fun a ↦
    W.sub_mem (mem_latSpan_of_mem (b₂ a).property) (hWM_le
        (Submodule.starProjection_apply_mem W_M _))
  have hz_mem_Vp : ∀ a, (⟨z_amb a, hz_mem_W a⟩ : W) ∈ (Vᗮ : Submodule ℝ W) := fun a ↦ by
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact (Submodule.mem_orthogonal W_M _).mp
      (Submodule.sub_starProjection_mem_orthogonal (weightedEmbed h (b₂ a).val))
      ((v : W) : EuclideanSpace ℝ (Fin n)) hv
  let z : Fin k → (Vᗮ : Submodule ℝ W) := fun a ↦ ⟨⟨z_amb a, hz_mem_W a⟩, hz_mem_Vp a⟩
  have hcov_sq : latCovolume h Λ₀ ^ 2 = latCovolume h M_J ^ 2 * (Matrix.gram ℝ z_amb).det := by
    have hW1 : Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ)) = W_M :=
      latSpan_eq_span_basis hh M_J b₁
    have h0' : (fun s ↦ weightedEmbed h (b₀ s : Fin n → ℤ)) =
        Sum.elim (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
          (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ)) := by
      ext s l; cases s with
      | inl i => simp [hb₀_inl i]
      | inr a => simp [hb₀_inr a]
    have hli_elim : LinearIndependent ℝ
        (Sum.elim (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
          (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ))) := by
      rw [← h0']
      exact linearIndependent_weightedEmbed hh (b₀.linearIndependent.map' Λ₀.subtype Λ₀.ker_subtype)
    have hfac := det_gram_sumElim_eq_mul (fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ))
      (fun a : Fin k ↦ weightedEmbed h (b₂ a : Fin n → ℤ)) hli_elim
    rw [hW1] at hfac
    have hsq0 := latCovolume_sq_eq_det_gram hh Λ₀ b₀
    have hsq1 := latCovolume_sq_eq_det_gram hh M_J b₁
    rw [h0'] at hsq0
    change (Matrix.gram ℝ _).det =
      (Matrix.gram ℝ _).det * (Matrix.gram ℝ z_amb).det at hfac
    rwa [← hsq0, ← hsq1] at hfac
  let A : Matrix (Fin k) (Fin k) ℝ := fun a l ↦ inner ℝ (z a) (ob_P l)
  have hAMt : A * Mᵀ = fun a b ↦ (Zint a b : ℝ) * h (eqvJ b).val := by
    ext a b
    rw [Matrix.mul_apply]
    have hrepr := ob_P.sum_repr' (z a)
    have hval : z_amb a = ∑ l : Fin k, inner ℝ (ob_P l) (z a) •
        (((ob_P l : (Vᗮ : Submodule ℝ W)) : W) : EuclideanSpace ℝ (Fin n)) := by
      have h1 := congrArg
        (fun w : (Vᗮ : Submodule ℝ W) ↦ ((w : W) : EuclideanSpace ℝ (Fin n))) hrepr
      simpa [z, Submodule.coe_sum, Submodule.coe_smul] using h1.symm
    have hproj_zero : (W_M.starProjection (weightedEmbed h (b₂ a).val) :
        EuclideanSpace ℝ (Fin n)) (eqvJ b).val = 0 := by
      have hmem :
          (W_M.starProjection (weightedEmbed h (b₂ a).val) : EuclideanSpace ℝ (Fin n)) ∈ W_M :=
        Submodule.starProjection_apply_mem W_M _
      exact hV_zero ⟨⟨_, hWM_le hmem⟩, hmem⟩ (eqvJ b).val (eqvJ b).property
    have hza_coord : z_amb a (eqvJ b).val = (Zint a b : ℝ) * h (eqvJ b).val := by
      simp [z_amb, hproj_zero, weightedEmbed_apply, Zint]; ring
    rw [← hza_coord, hval, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply]
    dsimp only [A, M]
    rw [real_inner_comm (z a) (ob_P l)]
  have hAAt : A * Aᵀ = Matrix.gram ℝ z_amb := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.gram_apply]
    have hrepr := ob_P.sum_repr' (z a₁)
    have hval : z a₁ = ∑ l : Fin k, inner ℝ (ob_P l) (z a₁) • ob_P l := hrepr.symm
    have hgram_eq : inner ℝ (z_amb a₁) (z_amb a₂) = inner ℝ (z a₁) (z a₂) := rfl
    rw [hgram_eq]
    conv_rhs => rw [hval, sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, Matrix.transpose_apply]
    dsimp only [A]
    rw [real_inner_comm (z a₁) (ob_P l), real_inner_comm (z a₂) (ob_P l)]
  have hdet_AMt : A.det * M.det = (∏ j ∈ J, h j) * (Zint.det : ℝ) := by
    rw [← Matrix.det_transpose M, ← Matrix.det_mul, hAMt]
    have hcol : (fun a b : Fin k ↦ (Zint a b : ℝ) * h (eqvJ b).val) =
        ((Int.castRingHom ℝ).mapMatrix Zint) * Matrix.diagonal (fun b : Fin k ↦ h
            (eqvJ b).val) := by
      ext a b; simp [Matrix.mul_diagonal]
    rw [hcol, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, mul_comm]
    congr 1
    rw [← Finset.prod_attach J h]
    exact Fintype.prod_equiv eqvJ (fun b ↦ h (eqvJ b).val) (fun j ↦ h j.val) (fun _ ↦ rfl)
  have hdetA_sq : A.det ^ 2 = (Matrix.gram ℝ z_amb).det := by
    rw [← hAAt, Matrix.det_mul, Matrix.det_transpose, sq]
  have hpos0 := latCovolume_pos hh Λ₀
  have hposM := latCovolume_pos hh M_J
  have hprod_pos : 0 < ∏ j ∈ J, h j := Finset.prod_pos fun j _ ↦ hh j
  have hdetM_ge : (∏ j ∈ J, h j) * (latCovolume h M_J / latCovolume h Λ₀) ≤ |M.det| := by
    have hZ_ge : (1 : ℝ) ≤ |((Zint.det : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hZdet_ne
    have hA_abs : |A.det| = latCovolume h Λ₀ / latCovolume h M_J := by
      have hsq : |A.det| ^ 2 = (latCovolume h Λ₀ / latCovolume h M_J) ^ 2 := by
        rw [sq_abs, hdetA_sq, div_pow]; field_simp [hposM.ne']; linarith
      nlinarith [abs_nonneg A.det, div_pos hpos0 hposM]
    have h1 : |A.det| * |M.det| = (∏ j ∈ J, h j) * |(Zint.det : ℝ)| := by
      rw [← abs_mul, hdet_AMt, abs_mul, abs_of_pos hprod_pos]
    rw [hA_abs] at h1
    have h2 : (∏ j ∈ J, h j) ≤ (latCovolume h Λ₀ / latCovolume h M_J) * |M.det| := by
      have : (∏ j ∈ J, h j) * 1 ≤ (∏ j ∈ J, h j) * |(Zint.det : ℝ)| :=
        mul_le_mul_of_nonneg_left hZ_ge hprod_pos.le
      linarith
    have h3 : (∏ j ∈ J, h j) * latCovolume h M_J ≤ latCovolume h Λ₀ * |M.det| := by
      rwa [div_mul_eq_mul_div, le_div_iff₀ hposM] at h2
    rw [mul_div_assoc', div_le_iff₀ hpos0]; linarith
  have hdetM_ne : M.det ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (mul_pos hprod_pos (div_pos hposM hpos0)) hdetM_ge)
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hdetM_ne
  let L_J : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := M.mulVecLin
  have hdetL_ne : LinearMap.det L_J ≠ 0 := by rwa [Matrix.det_mulVecLin]
  let e_meas : (Vᗮ : Submodule ℝ W) ≃ᵐ (Fin k → ℝ) :=
    ob_P.repr.toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  have hmp_e : MeasurePreserving e_meas volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).comp
      ob_P.repr.measurePreserving
  have hA_pre : A_proj = e_meas ⁻¹' (L_J ⁻¹' Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) := by
    ext w
    simp only [A_proj, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, ← abs_le]
    have hcoord : ∀ b : Fin k, L_J (e_meas w) b =
        ((w : W) : EuclideanSpace ℝ (Fin n)) (eqvJ b).val := fun b ↦ by
      have hrepr := ob_P.sum_repr' w
      have hw_eq : ((w : W) : EuclideanSpace ℝ (Fin n)) =
          ∑ l : Fin k, (ob_P.repr w l) •
            (((ob_P l : (Vᗮ : Submodule ℝ W)) : W) : EuclideanSpace ℝ (Fin n)) := by
        have h1 := congrArg (fun z : (Vᗮ : Submodule ℝ W) ↦ ((z : W) : EuclideanSpace ℝ (Fin n)))
          hrepr
        simpa [OrthonormalBasis.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul]
          using h1.symm
      rw [hw_eq, WithLp.ofLp_sum, Finset.sum_apply]
      change ∑ l : Fin k, M b l * (ob_P.repr w).ofLp l = _
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [M]; ring
    constructor
    · intro hw b; rw [hcoord b]; exact hw (eqvJ b).val (eqvJ b).property
    · intro hw j hj
      have hb := hw (eqvJ.symm ⟨j, hj⟩)
      rw [hcoord, Equiv.apply_symm_apply] at hb
      exact hb
  have hvol_cube : volume (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) = (2 : ENNReal) ^ k := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hvol_A : volume A_proj = ENNReal.ofReal (|M.det|⁻¹) * (2 : ENNReal) ^ k := by
    rw [hA_pre, hmp_e.measure_preimage_equiv, Measure.addHaar_preimage_linearMap volume hdetL_ne,
      Matrix.det_mulVecLin, abs_inv, hvol_cube]
  refine ⟨|M.det|⁻¹, inv_pos.mpr hdet_pos, ?_, hvol_A⟩
  rw [inv_le_iff_one_le_mul₀' hdet_pos]
  have h1 := mul_le_mul_of_nonneg_left hdetM_ge
    (div_nonneg (div_pos hpos0 hposM).le hprod_pos.le)
  have h2 : (latCovolume h Λ₀ / latCovolume h M_J) / (∏ j ∈ J, h j) *
      ((∏ j ∈ J, h j) * (latCovolume h M_J / latCovolume h Λ₀)) = 1 := by
    field_simp [hpos0.ne', hposM.ne', hprod_pos.ne']
  linarith

/-- **Prékopa–Leindler coordinate-slice ratio**: if `M_J = {x ∈ Λ₀ | ∀ j ∈ J, x j = 0}` has rank
`finrank ℤ Λ₀ - J.card`, then
`((∏ j ∈ J, h j) / 2 ^ J.card) * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) ≤`
`cubeSliceVol h M_J / latCovolume h M_J`. -/
theorem cubeSliceVol_slice_ratio {n : ℕ} {h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (Λ₀ : Submodule ℤ (Fin n → ℤ)) (J : Finset (Fin n))
    (M_J : Submodule ℤ (Fin n → ℤ))
    (hM_eq : M_J = {x : Fin n → ℤ | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0})
    (hM_rk : Module.finrank ℤ M_J + J.card = Module.finrank ℤ Λ₀) :
    ((∏ j ∈ J, h j) / (2 : ℝ) ^ J.card) * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) ≤
      cubeSliceVol h M_J / latCovolume h M_J := by
  classical
  have hM_le : M_J ≤ Λ₀ := fun x hx ↦ by
    have h' : x ∈ (M_J : Set (Fin n → ℤ)) := hx
    rw [hM_eq] at h'; exact h'.1
  have hM_zero : ∀ x ∈ M_J, ∀ j ∈ J, x j = 0 := fun x hx j hj ↦ by
    have h' : x ∈ (M_J : Set (Fin n → ℤ)) := hx
    rw [hM_eq] at h'; exact h'.2 j hj
  by_cases hk0 : J.card = 0
  · have hJempty : J = ∅ := Finset.card_eq_zero.mp hk0
    have hMeqΛ : M_J = Λ₀ := by
      ext x
      have hx_iff : x ∈ M_J ↔ x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0 := by
        change x ∈ (M_J : Set _) ↔ _; rw [hM_eq]; rfl
      simp [hx_iff, hJempty]
    subst hJempty; rw [hMeqΛ]; simp
  set k := J.card
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h Λ₀
  set W_M : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h M_J
  have hWM_le : W_M ≤ W := latSpan_mono hM_le
  -- `V` is `W_M` viewed as a submodule of the inner product space `W`.
  let V : Submodule ℝ W := W_M.comap W.subtype
  have hV_zero : ∀ v : V, ∀ j ∈ J, ((v : W) : EuclideanSpace ℝ (Fin n)) j = 0 := by
    intro v j hj
    let bM := Module.Free.chooseBasis ℤ M_J
    have hvM : ((v : W) : EuclideanSpace ℝ (Fin n)) ∈
        Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (bM i : Fin n → ℤ)) := by
      rw [latSpan_eq_span_basis hh M_J bM]; exact v.property
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy' ↦ by simp [hx, hy']) (fun a x _ hx ↦ by simp [hx]) hvM
    rcases hy with ⟨i, rfl⟩
    simp [weightedEmbed_apply, hM_zero (bM i).val (bM i).property j hj]
  -- Linear isometry `V ≃ₗᵢ[ℝ] W_M`.
  let eVM : V ≃ₗᵢ[ℝ] W_M :=
    { toFun := fun v ↦ ⟨(v : W).val, v.property⟩
      invFun := fun w ↦ ⟨⟨w.val, hWM_le w.property⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hdim_W : Module.finrank ℝ W = Module.finrank ℤ Λ₀ := finrank_latSpan hh Λ₀
  have hdim_V : Module.finrank ℝ V = Module.finrank ℤ M_J := by
    rw [eVM.toLinearEquiv.finrank_eq, finrank_latSpan hh M_J]
  have hdim_Vp : Module.finrank ℝ (Vᗮ : Submodule ℝ W) = k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V
    omega
  -- Orthogonal decomposition of `Q := {x : W | ∀ j, |x j| ≤ 1}` via Tonelli + Prékopa–Leindler!
  let Q : Set W := {x : W | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1}
  have hQ_closed : IsClosed Q := by
    have : Q = ⋂ j : Fin n, {x : W | |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
      ext x; simp [Q]
    rw [this]
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
      continuous_subtypeVal)
  have hQ_meas : MeasurableSet Q := hQ_closed.measurableSet
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab j
    have hval : ((a • x + b • y : W) : EuclideanSpace ℝ (Fin n)) j =
        a * (x : EuclideanSpace ℝ (Fin n)) j + b * (y : EuclideanSpace ℝ (Fin n)) j := by
      simp
    rw [hval]
    calc |a * (x : EuclideanSpace ℝ (Fin n)) j + b * (y : EuclideanSpace ℝ (Fin n)) j|
        ≤ |a * (x : EuclideanSpace ℝ (Fin n)) j| + |b * (y : EuclideanSpace ℝ (Fin n)) j| :=
          abs_add_le _ _
      _ = a * |(x : EuclideanSpace ℝ (Fin n)) j| + b * |(y : EuclideanSpace ℝ (Fin n)) j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
          (mul_le_mul_of_nonneg_left (hy j) hb)
      _ = 1 := by linarith
  have hQ_neg : ∀ x ∈ Q, -x ∈ Q := fun x hx j ↦ by simpa using hx j
  let S : Set ((Vᗮ : Submodule ℝ W) × V) := (fun p ↦ (p.1 : W) + (p.2 : W)) ⁻¹' Q
  have hS_meas : MeasurableSet S := hQ_meas.preimage (by fun_prop)
  have hslice : ∀ w : (Vᗮ : Submodule ℝ W),
      volume (Prod.mk w ⁻¹' S) ≤ volume (((↑) : V → W) ⁻¹' Q) := fun w ↦ by
    have h := Convex.measure_preimage_prodMk_le_measure_preimage_prodMk_zero
      (fun _ hθ₀ hθ₁ ↦ Measure.hasPrekopaLeindler_of_isAddHaarMeasure volume hθ₀ hθ₁) hS_meas
      (hQ_conv.linear_preimage ((Vᗮ : Submodule ℝ W).subtype.coprod V.subtype)) (fun p hp ↦ by
        simpa only [S, mem_preimage, Prod.fst_neg, Prod.snd_neg, Submodule.coe_neg, neg_add]
          using hQ_neg _ hp) w
    have h0 : Prod.mk (0 : (Vᗮ : Submodule ℝ W)) ⁻¹' S = ((↑) : V → W) ⁻¹' Q := by
      ext v; simp [S]
    exact h0 ▸ h
  let A_proj : Set (Vᗮ : Submodule ℝ W) :=
    {w | ∀ j ∈ J, |((w : W) : EuclideanSpace ℝ (Fin n)) j| ≤ 1}
  have hA_closed : IsClosed A_proj := by
    have : A_proj = ⋂ j : J, {w : (Vᗮ : Submodule ℝ W) |
        |((w : W) : EuclideanSpace ℝ (Fin n)) j.val| ≤ 1} := by
      ext w; simp [A_proj]
    rw [this]
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j.val).comp
      (continuous_subtypeVal.comp continuous_subtypeVal))
  have hA_meas : MeasurableSet A_proj := hA_closed.measurableSet
  have hvol_Q_le : volume Q ≤ volume A_proj * volume (((↑) : V → W) ⁻¹' Q) := by
    rw [← lintegral_indicator_one hQ_meas,
      Submodule.lintegral_eq_lintegral_lintegral_add V
        (measurable_one.indicator hQ_meas).aemeasurable,
      mul_comm, ← setLIntegral_const, ← lintegral_indicator hA_meas]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ A_proj
    · rw [indicator_of_mem hw]
      calc ∫⁻ v : V, Q.indicator 1 ((w : W) + (v : W))
          = ∫⁻ v : V, (Prod.mk w ⁻¹' S).indicator 1 v :=
            lintegral_congr fun v ↦ by simp [S, indicator_apply]
        _ = volume (Prod.mk w ⁻¹' S) := lintegral_indicator_one (measurable_prodMk_left hS_meas)
        _ ≤ volume (((↑) : V → W) ⁻¹' Q) := hslice w
    · rw [indicator_of_notMem hw]
      have h0 : ∀ v : V, (w : W) + (v : W) ∉ Q := fun v hv ↦ hw fun j hj ↦ by
        have hsum := hv j
        have hv0 := hV_zero v j hj
        have : (((w : W) + (v : W) : W) : EuclideanSpace ℝ (Fin n)) j =
            ((w : W) : EuclideanSpace ℝ (Fin n)) j := by simp [hv0]
        rwa [← this]
      simp [indicator_of_notMem (h0 _)]
  -- Express `volume (((↑) : V → W) ⁻¹' Q)` as `volume` of the cube slice in `W_M`.
  have hvol_V : volume (((↑) : V → W) ⁻¹' Q) =
      volume {x : W_M | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
    have hmp : MeasurePreserving eVM.toHomeomorph.toMeasurableEquiv volume volume :=
      eVM.measurePreserving
    have hpre : eVM.toHomeomorph.toMeasurableEquiv ⁻¹'
        {x : W_M | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} = ((↑) : V → W) ⁻¹' Q := rfl
    rw [← hpre, hmp.measure_preimage_equiv]
  obtain ⟨c, hc_pos, hc_le, hvol_A⟩ :=
    volume_coordSlice_proj_le hh Λ₀ J M_J hM_eq hM_rk hdim_Vp hV_zero
  rw [hvol_V, hvol_A] at hvol_Q_le
  have hrhs_ne : ENNReal.ofReal c * (2 : ENNReal) ^ k *
      volume {x : W_M | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by simp)))
      (cubeSlice_measure_lt_top W_M).ne
  have hreal := ENNReal.toReal_mono hrhs_ne hvol_Q_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  dsimp only [Q] at hreal
  rw [← measureReal_def, ← measureReal_def, ← cubeSliceVol_def, ← cubeSliceVol_def] at hreal
  have hpos0 := latCovolume_pos hh Λ₀
  have hposM := latCovolume_pos hh M_J
  have hprod_pos : 0 < ∏ j ∈ J, h j := Finset.prod_pos fun j _ ↦ hh j
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hC_M_nn : 0 ≤ cubeSliceVol h M_J := (cubeSliceVol_pos hh M_J).le
  have hstep : cubeSliceVol h Λ₀ ≤
      ((latCovolume h Λ₀ / latCovolume h M_J) / (∏ j ∈ J, h j)) * (2 : ℝ) ^ k *
        cubeSliceVol h M_J :=
    hreal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le h2k_pos.le) hC_M_nn)
  have hstep2 : cubeSliceVol h Λ₀ * ((∏ j ∈ J, h j) * latCovolume h M_J) ≤
      latCovolume h Λ₀ * (2 : ℝ) ^ k * cubeSliceVol h M_J := by
    have hmul := mul_le_mul_of_nonneg_right hstep (mul_pos hprod_pos hposM).le
    have hR : ((latCovolume h Λ₀ / latCovolume h M_J) / (∏ j ∈ J, h j)) * (2 : ℝ) ^ k *
        cubeSliceVol h M_J * ((∏ j ∈ J, h j) * latCovolume h M_J) =
        latCovolume h Λ₀ * (2 : ℝ) ^ k * cubeSliceVol h M_J := by
      field_simp [hposM.ne', hprod_pos.ne']
    linarith
  have hgoal_eq : ((∏ j ∈ J, h j) / (2 : ℝ) ^ k) * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) =
      (cubeSliceVol h Λ₀ * ((∏ j ∈ J, h j) * latCovolume h M_J)) /
        (latCovolume h Λ₀ * (2 : ℝ) ^ k * latCovolume h M_J) := by
    field_simp [hpos0.ne', hposM.ne', h2k_pos.ne']
  have hrhs_eq : cubeSliceVol h M_J / latCovolume h M_J =
      (latCovolume h Λ₀ * (2 : ℝ) ^ k * cubeSliceVol h M_J) /
        (latCovolume h Λ₀ * (2 : ℝ) ^ k * latCovolume h M_J) := by
    field_simp [hpos0.ne', hposM.ne', h2k_pos.ne']
  rw [hgoal_eq, hrhs_eq]
  exact div_le_div_of_nonneg_right hstep2 (by positivity)

/-- Corollary with uniform lower bound `δ ≤ h j`:
`(δ / 2) ^ J.card * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) ≤`
`cubeSliceVol h M_J / latCovolume h M_J`. -/
theorem cubeSliceVol_slice_ratio_delta {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) (Λ₀ : Submodule ℤ (Fin n → ℤ)) (J : Finset (Fin n))
    (M_J : Submodule ℤ (Fin n → ℤ))
    (hM_eq : M_J = {x : Fin n → ℤ | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0})
    (hM_rk : Module.finrank ℤ M_J + J.card = Module.finrank ℤ Λ₀) :
    (δ / 2) ^ J.card * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) ≤
      cubeSliceVol h M_J / latCovolume h M_J := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  have hbase := cubeSliceVol_slice_ratio hhpos Λ₀ J M_J hM_eq hM_rk
  have hprod : δ ^ J.card ≤ ∏ j ∈ J, h j := by
    calc δ ^ J.card = ∏ _j ∈ J, δ := by simp
      _ ≤ ∏ j ∈ J, h j := by gcongr with j _; exact hh j
  have hratio : (δ / 2) ^ J.card ≤ (∏ j ∈ J, h j) / (2 : ℝ) ^ J.card := by
    rw [div_pow]; exact div_le_div_of_nonneg_right hprod (by positivity)
  have hnn : 0 ≤ cubeSliceVol h Λ₀ / latCovolume h Λ₀ :=
    div_nonneg (cubeSliceVol_pos hhpos Λ₀).le (latCovolume_pos hhpos Λ₀).le
  exact (mul_le_mul_of_nonneg_right hratio hnn).trans hbase

/-- Unconditional upper bound `cubeSliceVol h Λ₀ / latCovolume h Λ₀ ≤ (2 / δ) ^ finrank ℤ Λ₀`
for every lattice `Λ₀ ≤ ℤ^n`. -/
theorem cubeSliceVol_div_latCovolume_le {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) (Λ₀ : Submodule ℤ (Fin n → ℤ)) :
    cubeSliceVol h Λ₀ / latCovolume h Λ₀ ≤ (2 / δ) ^ Module.finrank ℤ Λ₀ := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  obtain ⟨S, _, _, hS_card, _, _, _, hS_inj⟩ := exists_coord_injective_subset Λ₀
  have hM_eq : (⊥ : Submodule ℤ (Fin n → ℤ)) =
      {x : Fin n → ℤ | x ∈ Λ₀ ∧ ∀ j ∈ S, x j = 0} := by
    ext x
    simp only [Submodule.bot_coe, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨Λ₀.zero_mem, fun _ _ ↦ rfl⟩
    · rintro ⟨hxΛ, hx0⟩
      exact congrArg Subtype.val (hS_inj ⟨x, hxΛ⟩ hx0)
  have hM_rk : Module.finrank ℤ (⊥ : Submodule ℤ (Fin n → ℤ)) + S.card = Module.finrank ℤ Λ₀ := by
    simp [hS_card]
  have hbase := cubeSliceVol_slice_ratio_delta hδ hh Λ₀ S ⊥ hM_eq hM_rk
  rw [hS_card, cubeSliceVol_bot hhpos, latCovolume_bot hhpos, div_one] at hbase
  have hpos : (0 : ℝ) < (δ / 2) ^ Module.finrank ℤ Λ₀ := by positivity
  have h1 : cubeSliceVol h Λ₀ / latCovolume h Λ₀ ≤ 1 / (δ / 2) ^ Module.finrank ℤ Λ₀ := by
    rwa [le_div_iff₀' hpos]
  refine h1.trans (le_of_eq ?_)
  rw [← one_div_pow, one_div_div]

end PrekopaLeindlerSliceRatio

section QuotientSumsetBox

/-- **Unified quotient-sumset lower bound for weighted boxes**: for any saturated sublattice
`Λ₁ ≤ N ≤ Λ₀` and `Wperp := latSpan h N ⊓ (latSpan h Λ₁)ᗮ`, if `U` satisfies the covering bound
on `Λ₀`, then for all large `t`:
`volume.real {w : Wperp | ∀ j, |w j| ≤ 1} * ((1 - ε) t U - C)^d * (V(Λ₁) / V(N))` is at most
`|mkQ Λ₁ '' (N ∩ sumset t (weightedBox h Λ₀ U))|`. -/
theorem quotient_inter_sumset_box_ncard_ge {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) {Λ₀ N Λ₁ : Submodule ℤ (Fin n → ℤ)}
    (hΛ₁N : Λ₁ ≤ N) (hNΛ₀ : N ≤ Λ₀)
    (hsat : ∀ x ∈ N, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr₀ : 0 < Module.finrank ℤ Λ₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U) :
    let d := Module.finrank ℤ N - Module.finrank ℤ Λ₁
    let Wperp : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h N ⊓ (latSpan h Λ₁)ᗮ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → C ≤ (1 - ε) * (t : ℝ) * U →
      volume.real {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} *
          ((1 - ε) * (t : ℝ) * U - C) ^ d * (latCovolume h Λ₁ / latCovolume h N) ≤
        ((Submodule.mkQ Λ₁ '' ((N : Set (Fin n → ℤ)) ∩
          sumset t (weightedBox h Λ₀ U))).ncard : ℝ) := by
  classical
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set d := Module.finrank ℤ N - Module.finrank ℤ Λ₁
  set W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h Λ₁
  set W_N : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := latSpan h N
  set Wperp : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W_N ⊓ W₁ᗮ
  have hsumset := (weightedBox_minkowski_bounds hδ hh Λ₀ hr₀ hε0 hε1 hcov).2.2.1
  have hU_nn : 0 ≤ U := by
    by_cases hεz : ε = 0
    · subst hεz; rw [zero_mul] at hcov
      have hpos : 0 < (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
          ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
          latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) := by
        have := unitBallVol_pos (Module.finrank ℤ Λ₀)
        have := latCovolume_pos hhpos Λ₀
        have : (0 : ℝ) < (Module.finrank ℤ Λ₀ : ℝ) := by exact_mod_cast hr₀
        positivity
      linarith
    · have hεp : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεz)
      have hpos : 0 ≤ ε * U := le_trans (by
        have := unitBallVol_pos (Module.finrank ℤ Λ₀)
        have := latCovolume_pos hhpos Λ₀; positivity) hcov
      nlinarith
  by_cases hd0 : d = 0
  · have hrk_eq : Module.finrank ℤ Λ₁ = Module.finrank ℤ N := by
      have := Submodule.finrank_mono hΛ₁N; omega
    have hEq : Λ₁ = N := eq_of_le_of_finrank_eq_of_sat hhpos hΛ₁N hrk_eq hsat
    have hWperp_bot : Wperp = ⊥ := by
      dsimp only [Wperp, W_N, W₁]; rw [hEq]; exact Submodule.inf_orthogonal_eq_bot _
    have hvol1 : volume.real {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} = 1 := by
      have hsub : {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} = Set.univ := by
        ext w; simp only [mem_ofPred_eq, mem_univ, iff_true]
        have hw0 : (w : EuclideanSpace ℝ (Fin n)) = 0 :=
          (Submodule.mem_bot ℝ).mp (hWperp_bot ▸ w.property)
        intro j; simp [hw0]
      rw [hsub]
      have hdim0 : Module.finrank ℝ Wperp = 0 := by rw [hWperp_bot, finrank_bot]
      let iso : Wperp ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
        ((stdOrthonormalBasis ℝ Wperp).reindex (finCongr hdim0)).repr
      have hmp : MeasurePreserving iso.toHomeomorph.toMeasurableEquiv volume volume :=
        iso.measurePreserving
      have hvol0 : volume (Set.univ : Set Wperp) =
          volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
        simpa [Set.preimage_univ] using hmp.measure_preimage_equiv Set.univ
      have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
        rw [volume_euclideanSpace_eq_dirac]; simp
      rw [measureReal_def, hvol0, hvol]; simp
    refine ⟨0, le_rfl, fun t ht _ ↦ ?_⟩
    rw [hd0, hvol1, pow_zero, mul_one, one_mul, hEq, div_self (latCovolume_pos hhpos N).ne']
    have h0_mem : (0 : Fin n → ℤ) ∈ (N : Set (Fin n → ℤ)) ∩ sumset t (weightedBox h Λ₀ U) :=
      ⟨N.zero_mem, hsumset t ht (zero_mem_weightedBox
        (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg t)) hU_nn))⟩
    have hfin_box : (sumset t (weightedBox h Λ₀ U)).Finite :=
      (finite_weightedBox hhpos Λ₀ ((t : ℝ) * U)).subset (sumset_weightedBox_subset h Λ₀ U t)
    have hfin_im : (Submodule.mkQ N '' ((N : Set (Fin n → ℤ)) ∩
        sumset t (weightedBox h Λ₀ U))).Finite := (hfin_box.inter_of_right _).image _
    exact_mod_cast (Set.ncard_pos hfin_im).mpr ⟨Submodule.mkQ N 0, 0, h0_mem, rfl⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    obtain ⟨projN, bPerp, hker, hnorm_p, hinner_p, hrange_p, hcov_p⟩ :=
      PaperLib.NumberField.YuPadic.exists_orth_proj_lattice hhpos hΛ₁N hsat hd_pos
    let Lperp : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range bPerp)
    let ePerp : Module.Basis (Fin d) ℤ Lperp :=
      (Module.Free.chooseBasis ℤ Lperp).reindex (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ Lperp),
          ZLattice.rank ℝ Lperp, finrank_euclideanSpace_fin]))
    let _ : W₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W₁
    let projW_amb : N →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun x ↦ weightedEmbed h x.val - (W₁.starProjection (weightedEmbed h x.val) : _)
        map_add' := fun x y ↦ by simp only [Submodule.coe_add, map_add]; abel
        map_smul' := fun c x ↦ by
          simp only [SetLike.val_smul, RingHom.id_apply, ← Int.cast_smul_eq_zsmul ℝ,
            map_smul, smul_sub] }
    have hprojW_mem : ∀ x : N, projW_amb x ∈ Wperp := fun x ↦
      ⟨W_N.sub_mem (mem_latSpan_of_mem x.property)
          (latSpan_mono hΛ₁N (Submodule.starProjection_apply_mem W₁ _)),
        Submodule.sub_starProjection_mem_orthogonal _⟩
    let projW : N →ₗ[ℤ] Wperp :=
      { toFun := fun x ↦ ⟨projW_amb x, hprojW_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (projW_amb.map_add x y)
        map_smul' := fun c x ↦ Subtype.ext (projW_amb.map_smul c x) }
    let Bperp : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := ePerp.ofZLatticeBasis ℝ Lperp
    have hpre_e : ∀ i : Fin d, ∃ x : N, projN x = (ePerp i : EuclideanSpace ℝ (Fin d)) := fun i ↦
      LinearMap.mem_range.mp (hrange_p ▸ (ePerp i).property)
    choose xBasis hxBasis using hpre_e
    let T_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Wperp :=
      Bperp.constr ℝ (fun i ↦ projW (xBasis i))
    have hT_inner : ∀ u v : EuclideanSpace ℝ (Fin d),
        inner ℝ (T_lin u) (T_lin v) = inner ℝ u v := by
      intro u v
      have hu := Bperp.sum_repr u
      have hv := Bperp.sum_repr v
      rw [← hu, ← hv, map_sum, map_sum, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      congr 2
      have hTi : T_lin (Bperp i) = projW (xBasis i) := Bperp.constr_basis ℝ _ i
      have hTj : T_lin (Bperp j) = projW (xBasis j) := Bperp.constr_basis ℝ _ j
      rw [hTi, hTj]
      change inner ℝ (projW_amb (xBasis i)) (projW_amb (xBasis j)) = inner ℝ (Bperp i) (Bperp j)
      have hBi : Bperp i = projN (xBasis i) := by
        rw [hxBasis i]; simp [Bperp, Module.Basis.ofZLatticeBasis_apply]
      have hBj : Bperp j = projN (xBasis j) := by
        rw [hxBasis j]; simp [Bperp, Module.Basis.ofZLatticeBasis_apply]
      rw [hBi, hBj, hinner_p]; rfl
    let hT_iso : LinearIsometry (RingHom.id ℝ) (EuclideanSpace ℝ (Fin d)) Wperp :=
      { toLinearMap := T_lin
        norm_map' := fun u ↦ by
          have hsq : ‖T_lin u‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hT_inner]
          nlinarith [norm_nonneg (T_lin u), norm_nonneg u] }
    have hdim_Wperp : Module.finrank ℝ Wperp = d := by
      have hW1_le : W₁ ≤ W_N := latSpan_mono hΛ₁N
      let V₁ : Submodule ℝ W_N := W₁.comap W_N.subtype
      let eV1 : V₁ ≃ₗᵢ[ℝ] W₁ :=
        { toFun := fun v ↦ ⟨v.val.val, v.property⟩, invFun :=
            fun w ↦ ⟨⟨w.val, hW1_le w.property⟩, w.property⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
      let eP : (V₁ᗮ : Submodule ℝ W_N) ≃ₗᵢ[ℝ] Wperp :=
        { toFun := fun v ↦ ⟨v.val.val, v.val.property, fun y hy ↦ v.property ⟨y, hW1_le hy⟩ hy⟩
          invFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun v hv ↦ w.property.2 v.val hv⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
      have hadd := Submodule.finrank_add_finrank_orthogonal V₁
      rw [eV1.toLinearEquiv.finrank_eq, eP.toLinearEquiv.finrank_eq,
        finrank_latSpan hhpos Λ₁, finrank_latSpan hhpos N] at hadd
      omega
    let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] Wperp :=
      hT_iso.toLinearIsometryEquiv (by rw [finrank_euclideanSpace_fin, hdim_Wperp])
    have hT_projN : ∀ x : N, T (projN x) = projW x := by
      intro x
      have hmem : projN x ∈ Lperp :=
        show projN x ∈ Submodule.span ℤ (Set.range bPerp) from hrange_p ▸ ⟨x, rfl⟩
      have hrepr := ePerp.sum_repr ⟨projN x, hmem⟩
      have hpx : projN x = ∑ i : Fin d, (ePerp.repr ⟨projN x, hmem⟩ i : ℝ) • Bperp i := by
        have h1 := congrArg Subtype.val hrepr.symm
        simp only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at h1
        convert h1 using 2 with i
        simp [Bperp, Module.Basis.ofZLatticeBasis_apply]
      set y : N := ∑ i : Fin d, ePerp.repr ⟨projN x, hmem⟩ i • xBasis i
      have hpy : projN y = projN x := by
        dsimp only [y]
        rw [map_sum]
        conv_rhs => rw [hpx]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, hxBasis i, ← Int.cast_smul_eq_zsmul ℝ]
        simp [Bperp, Module.Basis.ofZLatticeBasis_apply]
      have hdiff_mem : (x - y).val ∈ Λ₁ := (hker (x - y)).mp (by rw [map_sub, hpy, sub_self])
      have hpw_eq : projW x = projW y := by
        apply sub_eq_zero.mp; rw [← map_sub]
        apply Subtype.ext
        change weightedEmbed h (x - y).val - W₁.starProjection (weightedEmbed h (x - y).val) = 0
        rw [Submodule.starProjection_eq_self_iff.mpr (mem_latSpan_of_mem hdiff_mem), sub_self]
      rw [hpw_eq, LinearIsometry.toLinearIsometryEquiv_apply]
      have hTlin : hT_iso (projN x) = T_lin (projN x) := rfl
      rw [hTlin]
      conv_lhs => rw [hpx]
      rw [map_sum]
      dsimp only [y]; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Bperp.constr_basis ℝ _ i, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    set C₂ : ℝ := (∑ i : Fin d, ‖(ePerp i : EuclideanSpace ℝ (Fin d))‖) / 2
    have hC₂_nn : 0 ≤ C₂ := div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_two
    have hcover_Λ₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ w : EuclideanSpace ℝ (Fin n), w ∈ W₁ →
        ∃ y ∈ Λ₁, ‖w - weightedEmbed h y‖ ≤ C₁ := by
      let b₁ := Module.Free.chooseBasis ℤ Λ₁
      set C₁ : ℝ := ∑ i, ‖weightedEmbed h (b₁ i : Fin n → ℤ)‖
      refine ⟨C₁, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun w hw ↦ ?_⟩
      have hspan : W₁ = Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ)) :=
        (latSpan_eq_span_basis hhpos Λ₁ b₁).symm
      have hw_mem : w ∈ Submodule.span ℝ (Set.range fun i ↦ weightedEmbed h (b₁ i : Fin n → ℤ)) :=
        hspan ▸ hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
      rcases hw_mem with ⟨c, hc⟩
      let y : Λ₁ := ∑ i, round (c i) • b₁ i
      refine ⟨y.val, y.property, ?_⟩
      have hdiff : w - weightedEmbed h y.val =
          ∑ i, (c i - (round (c i) : ℝ)) • weightedEmbed h (b₁ i : Fin n → ℤ) := by
        rw [← hc]
        simp only [y, Submodule.coe_sum, SetLike.val_smul, map_sum, map_zsmul,
          ← Int.cast_smul_eq_zsmul ℝ, ← Finset.sum_sub_distrib, ← sub_smul]
      rw [hdiff]
      calc ‖∑ i, (c i - (round (c i) : ℝ)) • weightedEmbed h (b₁ i : Fin n → ℤ)‖
          ≤ ∑ i, ‖(c i - (round (c i) : ℝ)) • weightedEmbed h (b₁ i : Fin n → ℤ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i, ‖weightedEmbed h (b₁ i : Fin n → ℤ)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : |c i - (round (c i) : ℝ)| ≤ 1 := (abs_sub_round (c i)).trans (by norm_num)
            exact mul_le_of_le_one_left (norm_nonneg _) h1
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := hcover_Λ₁
    refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t ht hR ↦ ?_⟩
    set R := (1 - ε) * (t : ℝ) * U - C₁
    have hR_ge : C₂ ≤ R := by linarith
    have hbox_ge := lattice_box_ncard_ge hd_pos T Lperp ePerp hR_ge
    rw [hcov_p, div_div_eq_mul_div, mul_div_assoc] at hbox_ge
    have hRsub : R - C₂ = (1 - ε) * (t : ℝ) * U - (C₁ + C₂) := by dsimp only [R]; ring
    rw [hRsub] at hbox_ge
    let Sbox : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | ∀ j, |(T u : EuclideanSpace ℝ (Fin n)) j| ≤ R} ∩ (Lperp : Set _)
    let Squot : Set ((Fin n → ℤ) ⧸ Λ₁) :=
      Submodule.mkQ Λ₁ '' ((N : Set (Fin n → ℤ)) ∩ sumset t (weightedBox h Λ₀ U))
    have hSquot_fin : Squot.Finite := by
      have hfin_sum : (sumset t (weightedBox h Λ₀ U)).Finite :=
        (finite_weightedBox hhpos Λ₀ ((t : ℝ) * U)).subset (sumset_weightedBox_subset h Λ₀ U t)
      exact (hfin_sum.inter_of_right _).image _
    have hexist_lift : ∀ z : Sbox, ∃ x : N, projN x = z.val ∧
        x.val ∈ sumset t (weightedBox h Λ₀ U) := by
      intro z
      have hz_range : z.val ∈ LinearMap.range projN := by rw [hrange_p]; exact z.property.2
      rcases LinearMap.mem_range.mp hz_range with ⟨x₀, hx₀⟩
      obtain ⟨y, hy_mem, hy_norm⟩ :=
        hC₁ _ (Submodule.starProjection_apply_mem W₁ (weightedEmbed h x₀.val))
      let x : N := x₀ - ⟨y, hΛ₁N hy_mem⟩
      refine ⟨x, ?_, hsumset t ht ?_⟩
      · dsimp only [x]; rw [map_sub, (hker ⟨y, hΛ₁N hy_mem⟩).mpr hy_mem, sub_zero, hx₀]
      · rw [mem_weightedBox]
        refine ⟨hNΛ₀ x.property, fun j ↦ ?_⟩
        have hdecomp : weightedEmbed h x.val =
            (projW x : EuclideanSpace ℝ (Fin n)) +
            (W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y) := by
          have hproj_y : W₁.starProjection (weightedEmbed h x.val) =
              W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y := by
            change W₁.starProjection (weightedEmbed h (x₀.val - y)) = _
            rw [map_sub, map_sub,
              Submodule.starProjection_eq_self_iff.mpr (mem_latSpan_of_mem hy_mem)]
          change weightedEmbed h x.val =
            (weightedEmbed h x.val - W₁.starProjection (weightedEmbed h x.val)) + _
          rw [hproj_y]; abel
        have h1 : |(projW x : EuclideanSpace ℝ (Fin n)) j| ≤ R := by
          have hx_proj : projN x = z.val := by
            dsimp only [x]; rw [map_sub, (hker ⟨y, hΛ₁N hy_mem⟩).mpr hy_mem, sub_zero, hx₀]
          rw [← hT_projN x, hx_proj]
          exact z.property.1 j
        have h2 : |(W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
            EuclideanSpace ℝ (Fin n)) j| ≤ C₁ := by
          have hj : ‖(W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
              EuclideanSpace ℝ (Fin n)) j‖ ≤
              ‖(W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
              EuclideanSpace ℝ (Fin n))‖ := PiLp.norm_apply_le _ j
          rw [Real.norm_eq_abs] at hj
          exact hj.trans hy_norm
        have hcoord : (weightedEmbed h x.val) j =
            (projW x : EuclideanSpace ℝ (Fin n)) j +
            (W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
              EuclideanSpace ℝ (Fin n)) j := by
          rw [hdecomp]; rfl
        rw [hcoord]
        calc |(projW x : EuclideanSpace ℝ (Fin n)) j +
              (W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
                EuclideanSpace ℝ (Fin n)) j|
            ≤ |(projW x : EuclideanSpace ℝ (Fin n)) j| +
              |(W₁.starProjection (weightedEmbed h x₀.val) - weightedEmbed h y :
                EuclideanSpace ℝ (Fin n)) j| := abs_add_le _ _
          _ ≤ R + C₁ := add_le_add h1 h2
          _ = (1 - ε) * (t : ℝ) * U := by dsimp only [R]; ring
    choose lift hlift_proj hlift_sum using hexist_lift
    let g : EuclideanSpace ℝ (Fin d) → (Fin n → ℤ) ⧸ Λ₁ := fun z ↦
      if hz : z ∈ Sbox then Submodule.mkQ Λ₁ (lift ⟨z, hz⟩).val else 0
    have hg_maps : Set.MapsTo g Sbox Squot := fun z hz ↦ by
      simp only [g, hz, ↓reduceDIte]
      exact ⟨(lift ⟨z, hz⟩).val, ⟨(lift ⟨z, hz⟩).property, hlift_sum ⟨z, hz⟩⟩, rfl⟩
    have hg_inj : Set.InjOn g Sbox := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      simp only [g, hz₁, hz₂, ↓reduceDIte] at heq
      have hdiff_mem : (lift ⟨z₁, hz₁⟩ - lift ⟨z₂, hz₂⟩).val ∈ Λ₁ := by
        rw [← Submodule.ker_mkQ Λ₁, LinearMap.mem_ker]
        change Submodule.mkQ Λ₁ ((lift ⟨z₁, hz₁⟩).val - (lift ⟨z₂, hz₂⟩).val) = 0
        rw [map_sub, heq, sub_self]
      have hp0 : projN (lift ⟨z₁, hz₁⟩ - lift ⟨z₂, hz₂⟩) = 0 := (hker _).mpr hdiff_mem
      rw [map_sub, hlift_proj, hlift_proj, sub_eq_zero] at hp0
      exact hp0
    have hcard_le : Sbox.ncard ≤ Squot.ncard := by
      have him : (g '' Sbox).encard = Sbox.encard := hg_inj.encard_image
      have hle_enat : Sbox.encard ≤ Squot.encard :=
        him ▸ Set.encard_le_encard hg_maps.image_subset
      rw [Set.ncard_def, Set.ncard_def]
      exact ENat.toNat_le_toNat hle_enat hSquot_fin.encard_lt_top.ne
    exact hbox_ge.trans (Nat.cast_le.mpr hcard_le)

/-- Corollary for `Λ₁ = ⊥`: the prefactor is `cubeSliceVol h N`. -/
theorem inter_sumset_box_ncard_ge {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) {Λ₀ N : Submodule ℤ (Fin n → ℤ)} (hNΛ₀ : N ≤ Λ₀)
    (hr₀ : 0 < Module.finrank ℤ Λ₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U) :
    let d := Module.finrank ℤ N
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → C ≤ (1 - ε) * (t : ℝ) * U →
      cubeSliceVol h N * ((1 - ε) * (t : ℝ) * U - C) ^ d / latCovolume h N ≤
        ((Submodule.mkQ (⊥ : Submodule ℤ (Fin n → ℤ)) '' ((N : Set (Fin n → ℤ)) ∩
          sumset t (weightedBox h Λ₀ U))).ncard : ℝ) := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  have hsat : ∀ x ∈ N, ∀ m : ℤ, m ≠ 0 → m • x ∈ (⊥ : Submodule ℤ (Fin n → ℤ)) →
      x ∈ (⊥ : Submodule ℤ (Fin n → ℤ)) := fun x _ m hm hmx ↦ by
    rw [Submodule.mem_bot] at hmx ⊢
    exact (smul_eq_zero.mp hmx).resolve_left hm
  obtain ⟨C, hC_nn, hC⟩ :=
    quotient_inter_sumset_box_ncard_ge hδ hh bot_le hNΛ₀ hsat hr₀ hε0 hε1 hcov
  refine ⟨C, hC_nn, fun t ht hCm ↦ ?_⟩
  have hstep := hC t ht hCm
  set Wperp : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    latSpan h N ⊓ (latSpan h (⊥ : Submodule ℤ (Fin n → ℤ)))ᗮ
  have hWperp : Wperp = latSpan h N := by
    dsimp only [Wperp]
    rw [latSpan_bot hhpos, Submodule.bot_orthogonal_eq_top, inf_top_eq]
  have hvol : volume.real {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} =
      cubeSliceVol h N := by
    let e : Wperp ≃ₗᵢ[ℝ] latSpan h N :=
      { toFun := fun w ↦ ⟨w.val, by rw [← hWperp]; exact w.property⟩
        invFun := fun w ↦ ⟨w.val, by rw [hWperp]; exact w.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      e.measurePreserving
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹'
        {x : latSpan h N | ∀ j, |(x : EuclideanSpace ℝ (Fin n)) j| ≤ 1} =
        {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := rfl
    rw [cubeSliceVol_def, measureReal_def, measureReal_def, ← hpre, hmp.measure_preimage_equiv]
  rw [hvol, finrank_bot, Nat.sub_zero, latCovolume_bot hhpos, mul_one_div] at hstep
  exact hstep

/-- Corollary for general saturated `Λ₁ ≤ N ≤ Λ₀` via Vaaler's cube-slicing theorem:
the prefactor is at least `2 ^ d`. -/
theorem quotient_inter_sumset_box_two_pow_ncard_ge {n : ℕ} {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ j, δ ≤ h j) {Λ₀ N Λ₁ : Submodule ℤ (Fin n → ℤ)}
    (hΛ₁N : Λ₁ ≤ N) (hNΛ₀ : N ≤ Λ₀)
    (hsat : ∀ x ∈ N, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁)
    (hr₀ : 0 < Module.finrank ℤ Λ₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U) :
    let d := Module.finrank ℤ N - Module.finrank ℤ Λ₁
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → C ≤ (1 - ε) * (t : ℝ) * U →
      (2 : ℝ) ^ d * ((1 - ε) * (t : ℝ) * U - C) ^ d *
          (latCovolume h Λ₁ / latCovolume h N) ≤
        ((Submodule.mkQ Λ₁ '' ((N : Set (Fin n → ℤ)) ∩
          sumset t (weightedBox h Λ₀ U))).ncard : ℝ) := by
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  obtain ⟨C, hC_nn, hC⟩ :=
    quotient_inter_sumset_box_ncard_ge hδ hh hΛ₁N hNΛ₀ hsat hr₀ hε0 hε1 hcov
  refine ⟨C, hC_nn, fun t ht hCm ↦ ?_⟩
  have hstep := hC t ht hCm
  set W₁ := latSpan h Λ₁
  set W_N := latSpan h N
  set Wperp := W_N ⊓ W₁ᗮ
  have hdim_Wperp : Module.finrank ℝ Wperp = Module.finrank ℤ N - Module.finrank ℤ Λ₁ := by
    have hW1_le : W₁ ≤ W_N := latSpan_mono hΛ₁N
    let V₁ : Submodule ℝ W_N := W₁.comap W_N.subtype
    let eV1 : V₁ ≃ₗᵢ[ℝ] W₁ :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩, invFun :=
          fun w ↦ ⟨⟨w.val, hW1_le w.property⟩, w.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    let eP : (V₁ᗮ : Submodule ℝ W_N) ≃ₗᵢ[ℝ] Wperp :=
      { toFun := fun v ↦ ⟨v.val.val, v.val.property, fun y hy ↦ v.property ⟨y, hW1_le hy⟩ hy⟩
        invFun := fun w ↦ ⟨⟨w.val, w.property.1⟩, fun v hv ↦ w.property.2 v.val hv⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    have hadd := Submodule.finrank_add_finrank_orthogonal V₁
    rw [eV1.toLinearEquiv.finrank_eq, eP.toLinearEquiv.finrank_eq,
      finrank_latSpan hhpos Λ₁, finrank_latSpan hhpos N] at hadd
    omega
  have hvaaler : (2 : ℝ) ^ (Module.finrank ℤ N - Module.finrank ℤ Λ₁) ≤
      volume.real {w : Wperp | ∀ j, |(w : EuclideanSpace ℝ (Fin n)) j| ≤ 1} := by
    rw [← hdim_Wperp]; exact two_pow_finrank_le_volume_real_cubeSlice Wperp
  have hsub : 0 ≤ (1 - ε) * (t : ℝ) * U - C := sub_nonneg.mpr hCm
  have hcov_nn : 0 ≤ latCovolume h Λ₁ / latCovolume h N :=
    div_nonneg (latCovolume_pos hhpos Λ₁).le (latCovolume_pos hhpos N).le
  refine le_trans ?_ hstep
  gcongr

end QuotientSumsetBox

end NumberField.YuPadic

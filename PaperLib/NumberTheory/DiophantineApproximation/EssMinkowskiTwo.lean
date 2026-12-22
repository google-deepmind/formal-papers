/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssPlaceExt
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import PaperLib.NumberTheory.DiophantineApproximation.EssMinkowski
import PaperLib.NumberTheory.DiophantineApproximation.EssSymPower
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Analysis.Polynomial.SupNorm.Factor
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The `n = 2` Roy–Thunder theorem and global-product simultaneous approximation

Applying the number-field Minkowski second theorem (`EssMinkowski`) to the `d`-th symmetric power
`Sym^d` (`EssSymPower`, `d = 2k → ∞`) together with Gelfond's archimedean factor bound and
nonarchimedean Gauss-norm multiplicativity eliminates the field-dependent constant, yielding:

1. `absSuccessiveInf_two_mul_le`:
   `absSuccessiveInf L c Q 1 * absSuccessiveInf L c Q 2 ≤ 4 * twistedDelta L c Q`.
2. `exists_approx_global_prod_le`:
   for any finite set `W₀` of infinite places of `K` and any `α : K`, there exist a finite
   extension `E / K` and `ξ : E` whose global product of `max 1 |ξ - α|_u` (above `W₀`) and
   `max 1 |ξ|_u` (outside `W₀`) is at most `5`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix Module NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

section PolynomialFactorHeight

private theorem toPoly_symAdj_prod_linear {F : Type*} [Field F] {d : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) (f : Fin (d + 1) → F) (x : Fin d → Fin 2 → F)
    (hfac : symToPoly d f = ∏ r : Fin d, (C (x r 1) * X - C (x r 0))) :
    symToPoly d (symAdj d M *ᵥ f) =
      ∏ r : Fin d, (C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)) := by
  rw [symAdj_def, symToPoly_symMat_mulVec, hfac]
  have hdeg : ∀ r : Fin d, (C (x r 1) * X - C (x r 0)).natDegree ≤ 1 := fun r ↦ by
    rw [sub_eq_add_neg, ← map_neg]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  rw [symHomogEval_prod _ _ _ hdeg]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [symHomogEval_def, symAdj2_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, mul_one, coeff_sub, coeff_C_mul,
    coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_C_succ, mul_zero, zero_sub, sub_zero,
    dotProduct, Fin.sum_univ_two, map_neg, map_add, map_mul]
  ring

private theorem exists_linear_factors_of_splits {F : Type*} [Field F] {d : ℕ} (hd : 0 < d)
    {f : Fin (d + 1) → F} (hf : f ≠ 0) (hsplits : (symToPoly d f).Splits) :
    ∃ x : Fin d → Fin 2 → F, (∀ r, x r ≠ 0) ∧
      symToPoly d f = ∏ r : Fin d, (C (x r 1) * X - C (x r 0)) := by
  set p : F[X] := symToPoly d f
  have hp0 : p ≠ 0 := fun h ↦ hf (symToPoly_injective d (by simpa [p, symToPoly_zero] using h))
  have ha0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hdeg : p.natDegree ≤ d := natDegree_symToPoly_le d f
  have hcard : p.roots.card = p.natDegree := (hsplits.natDegree_eq_card_roots).symm
  let L : List F := p.roots.toList
  have hLlen : L.length = p.natDegree := by rw [Multiset.length_toList, hcard]
  let a : F := p.leadingCoeff
  let x : Fin d → Fin 2 → F := fun r ↦
    if hr0 : r.val = 0 then
      if hk : 0 < p.natDegree then ![a * L.get ⟨0, by omega⟩, a]
      else ![-a, 0]
    else
      if hk : r.val < p.natDegree then ![L.get ⟨r.val, by omega⟩, 1]
      else ![-1, 0]
  refine ⟨x, ?_, ?_⟩
  · intro r
    dsimp only [x]
    split_ifs with hr0 hk hk
    · intro h
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      exact ha0 h1
    · intro h
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at h0
      exact ha0 h0
    · intro h
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · intro h
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_eq_zero] at h0
      exact one_ne_zero h0
  · have hprod_roots : p = C a * (p.roots.map fun α ↦ X - C α).prod := hsplits.eq_prod_roots
    have hmult_list : (p.roots.map fun α ↦ X - C α).prod =
        ∏ j : Fin p.natDegree, (X - C (L.get ⟨j.val, by omega⟩)) := by
      have hof : L = List.ofFn (fun j : Fin p.natDegree ↦ L.get ⟨j.val, by omega⟩) := by
        refine List.ext_get (by simp [hLlen]) fun i hi₁ hi₂ ↦ ?_
        simp
      calc (p.roots.map fun α ↦ X - C α).prod
          = (L.map fun α ↦ X - C α).prod := by
            rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe]
        _ = ((List.ofFn fun j : Fin p.natDegree ↦ L.get ⟨j.val, by omega⟩).map
              fun α ↦ X - C α).prod := congrArg (fun l ↦ (l.map fun α ↦ X - C α).prod) hof
        _ = ∏ j : Fin p.natDegree, (X - C (L.get ⟨j.val, by omega⟩)) := by
            rw [List.map_ofFn, List.prod_ofFn]; rfl
    have hfac_rhs : ∏ r : Fin d, (C (x r 1) * X - C (x r 0)) =
        C a * ∏ j : Fin p.natDegree, (X - C (L.get ⟨j.val, by omega⟩)) := by
      let r0 : Fin d := ⟨0, hd⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
      rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hdegpos
      · have h0 : C (x r0 1) * X - C (x r0 0) = C a := by
          simp [x, r0, hdeg0]
        have hrest : ∏ r ∈ Finset.univ.erase r0, (C (x r 1) * X - C (x r 0)) = 1 := by
          refine Finset.prod_eq_one fun r hr ↦ ?_
          have hrne : r.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
          simp [x, hrne, hdeg0]
        rw [h0, hrest, mul_one]
        have hemp : IsEmpty (Fin p.natDegree) := by rw [hdeg0]; infer_instance
        simp
      · have h0 : C (x r0 1) * X - C (x r0 0) = C a * (X - C (L.get ⟨0, by omega⟩)) := by
          simp only [x, r0, ↓reduceDIte, hdegpos, Matrix.cons_val_one, Matrix.cons_val_zero,
            map_mul]
          ring
        let j0 : Fin p.natDegree := ⟨0, hdegpos⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), ← mul_assoc, h0]
        congr 1
        refine Finset.prod_bij_ne_one
          (fun r hr hne ↦ ⟨r.val, by
            by_contra hge
            have hrne : r.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
            have h1 : C (x r 1) * X - C (x r 0) = 1 := by simp [x, hrne, hge]
            exact hne h1⟩)
          ?_ ?_ ?_ ?_
        · intro r hr hne
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hEq
          have hval : r.val = r0.val := congrArg (fun j : Fin p.natDegree ↦ j.val) hEq
          exact (Finset.ne_of_mem_erase hr) (Fin.ext hval)
        · intro r₁ _ _ r₂ _ _ hEq
          exact Fin.ext (congrArg (fun j : Fin p.natDegree ↦ j.val) hEq)
        · intro j hj _
          have hjne : j.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hjd : j.val < d := lt_of_lt_of_le j.isLt hdeg
          refine ⟨⟨j.val, hjd⟩, Finset.mem_erase.mpr ⟨fun h ↦ hjne (congrArg Fin.val h),
            Finset.mem_univ _⟩, ?_, Fin.ext rfl⟩
          intro h1
          simp only [x, hjne, ↓reduceDIte, j.isLt, Matrix.cons_val_one, Matrix.cons_val_zero,
            C_1, one_mul] at h1
          have hdeg1 := congrArg Polynomial.natDegree h1
          simp at hdeg1
        · intro r hr hne
          have hrne : r.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
          have hrlt : r.val < p.natDegree := by
            by_contra hge
            apply hne
            simp [x, hrne, hge]
          simp [x, hrne, hrlt]
    rw [hprod_roots, hmult_list, hfac_rhs]

private theorem gaussNorm_prod_fin {R : Type*} [Field R] {v : AbsoluteValue R ℝ}
    (hna : IsNonarchimedean v) {s : ℝ} (hs : 0 < s) {d : ℕ} (g : Fin d → R[X]) :
    (∏ r : Fin d, g r).gaussNorm v s = ∏ r : Fin d, (g r).gaussNorm v s := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, show (1 : R[X]) = C 1 by simp,
      Polynomial.gaussNorm_C, map_one]
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Polynomial.gaussNorm_mul hna hs,
      ih (fun r ↦ g r.castSucc)]

private theorem prod_twistedHeight_le_two_pow_mul_symAdj {E : Type*} [Field E] [NumberField E]
    {d : ℕ} {L : Place E → Fin 2 → Fin 2 → E} (hL : ∀ u, LinearIndependent E (L u))
    (hLfin : (Set.range L).Finite) {c : Place E → Fin 2 → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {f : Fin (d + 1) → E} (hf : f ≠ 0) {x : Fin d → Fin 2 → E}
    (hx : ∀ r, x r ≠ 0)
    (hfac : symToPoly d f = ∏ r : Fin d, (C (x r 1) * X - C (x r 0))) :
    ∏ r : Fin d, twistedHeight L c Q (x r) ≤
      2 ^ d * twistedHeight (symAdjForms d L) (symWeights d c) Q f := by
  set D : ℕ := Module.finrank ℚ E
  have hDpos : 0 < D := Module.finrank_pos
  have hDposR : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  have hfin_local : ∀ w : HeightOneSpectrum (𝓞 E),
      ∏ r : Fin d, twistedLocalHeight L c Q (Sum.inl w) (x r) =
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inl w) f := by
    intro w
    let M : Matrix (Fin 2) (Fin 2) E := Matrix.of (L (Sum.inl w))
    let abv : AbsoluteValue E ℝ := NumberField.HeightOneSpectrum.adicAbv E w
    have hna : IsNonarchimedean abv := fun a b ↦ by
      have hle := (FinitePlace.mk w).add_le a b
      simpa only [FinitePlace.mk_apply, ← FinitePlace.norm_embedding_eq,
        FinitePlace.norm_embedding, FinitePlace.maximalIdeal_mk] using hle
    let c0 : ℝ := c (Sum.inl w) 0
    let c1 : ℝ := c (Sum.inl w) 1
    let s : ℝ := Q ^ ((D : ℝ) * (c0 - c1))
    have hs : 0 < s := Real.rpow_pos_of_pos hQ _
    have hpoly : symToPoly d (symAdj d M *ᵥ f) =
        ∏ r : Fin d, (C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)) :=
      toPoly_symAdj_prod_linear M f x hfac
    have hgn : (symToPoly d (symAdj d M *ᵥ f)).gaussNorm abv s =
        ∏ r : Fin d, (C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)).gaussNorm abv s := by
      rw [hpoly, gaussNorm_prod_fin hna hs]
    have hlin_gn : ∀ r : Fin d,
        (C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)).gaussNorm abv s * Q ^ (-(D : ℝ) * c0) =
          twistedLocalHeight L c Q (Sum.inl w) (x r) ^ D := by
      intro r
      set p := C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)
      have hc0_p : p.coeff 0 = -(M 0 ⬝ᵥ x r) := by simp [p]
      have hc1_p : p.coeff 1 = M 1 ⬝ᵥ x r := by simp [p]
      have hp_gn : p.gaussNorm abv s = max (abv (M 0 ⬝ᵥ x r)) (abv (M 1 ⬝ᵥ x r) * s) := by
        apply le_antisymm
        · obtain ⟨k, hk⟩ := p.exists_eq_gaussNorm abv s
          rw [hk]
          rcases k with _ | _ | k
          · rw [hc0_p, abv.map_neg, pow_zero, mul_one]
            exact le_max_left _ _
          · rw [hc1_p, pow_one]
            exact le_max_right _ _
          · have hc2 : p.coeff (k + 2) = 0 := by simp [p]
            rw [hc2, map_zero, zero_mul]
            exact le_max_of_le_left (abv.nonneg _)
        · refine max_le ?_ ?_
          · simpa only [hc0_p, abv.map_neg, pow_zero, mul_one] using p.le_gaussNorm abv hs.le 0
          · simpa only [hc1_p, pow_one] using p.le_gaussNorm abv hs.le 1
      have hpow_lh : twistedLocalHeight L c Q (Sum.inl w) (x r) ^ D =
          max (abv (M 0 ⬝ᵥ x r) * Q ^ (-(D : ℝ) * c0))
            (abv (M 1 ⬝ᵥ x r) * Q ^ (-(D : ℝ) * c1)) := by
        rw [twistedLocalHeight_def, Real.iSup_pow_of_ne_zero
          (fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) hDpos.ne']
        have hterm : ∀ i : Fin 2,
            (normAbs (Sum.inl w) (L (Sum.inl w) i ⬝ᵥ x r) * Q ^ (-c (Sum.inl w) i)) ^ D =
              abv (M i ⬝ᵥ x r) * Q ^ (-(D : ℝ) * c (Sum.inl w) i) := fun i ↦ by
          rw [mul_pow, show D = Module.finrank ℚ E from rfl, normAbs_pow_finrank,
            normalizedAbsValue_inl, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ.le]
          congr 2; ring
        simp_rw [hterm]
        refine le_antisymm (ciSup_le fun i : Fin 2 ↦ ?_) (max_le
            (le_ciSup (f := fun i : Fin 2 ↦ abv (M i ⬝ᵥ x r) * Q ^ (-(D : ℝ) * c (Sum.inl w) i))
              (Set.finite_range _).bddAbove 0)
            (le_ciSup (f := fun i : Fin 2 ↦ abv (M i ⬝ᵥ x r) * Q ^ (-(D : ℝ) * c (Sum.inl w) i))
              (Set.finite_range _).bddAbove 1))
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
      rw [hp_gn, hpow_lh, max_mul_of_nonneg _ _ (Real.rpow_nonneg hQ.le _), mul_assoc,
        ← Real.rpow_add hQ]
      congr 2; congr 1; ring
    have hpoly_gn : (symToPoly d (symAdj d M *ᵥ f)).gaussNorm abv s * Q ^ (-(D : ℝ) * d * c0) =
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inl w) f ^ D := by
      set P := symToPoly d (symAdj d M *ᵥ f)
      rw [twistedLocalHeight_def, Real.iSup_pow_of_ne_zero
        (fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) hDpos.ne']
      have hterm : ∀ i : Fin (d + 1),
          (normAbs (Sum.inl w) (symAdjForms d L (Sum.inl w) i ⬝ᵥ f) *
            Q ^ (-symWeights d c (Sum.inl w) i)) ^ D =
            abv (P.coeff i.val) * s ^ i.val * Q ^ (-(D : ℝ) * d * c0) := fun i ↦ by
        have hcoeff : P.coeff i.val = (symAdj d M *ᵥ f) i := by
          simp [P, coeff_symToPoly, i.isLt]
        rw [mul_pow, show D = Module.finrank ℚ E from rfl, normAbs_pow_finrank,
          normalizedAbsValue_inl, ← Real.rpow_natCast (Q ^ _),
          ← Real.rpow_mul hQ.le, hcoeff, mul_assoc,
          ← Real.rpow_natCast s, ← Real.rpow_mul hQ.le, ← Real.rpow_add hQ]
        have hmv : symAdjForms d L (Sum.inl w) i ⬝ᵥ f = (symAdj d M *ᵥ f) i := by
          simp only [symAdjForms_def, mulVec, dotProduct, M]
        rw [hmv]
        congr 2
        simp only [symWeights_def, Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
        ring
      simp_rw [hterm]
      apply le_antisymm
      · obtain ⟨k, hk⟩ := P.exists_eq_gaussNorm abv s
        rw [hk]
        by_cases hkd : k < d + 1
        · exact le_ciSup (f := fun i : Fin (d + 1) ↦
            abv (P.coeff i.val) * s ^ i.val * Q ^ (-(D : ℝ) * d * c0))
            (Set.finite_range _).bddAbove ⟨k, hkd⟩
        · have hc0 : P.coeff k = 0 := by simp [P, coeff_symToPoly, hkd]
          rw [hc0, map_zero, zero_mul, zero_mul]
          exact Real.iSup_nonneg fun i ↦ by positivity
      · refine ciSup_le fun i ↦ ?_
        exact mul_le_mul_of_nonneg_right (P.le_gaussNorm abv hs.le i.val)
          (Real.rpow_nonneg hQ.le _)
    have hpow_eq : (∏ r : Fin d, twistedLocalHeight L c Q (Sum.inl w) (x r)) ^ D =
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inl w) f ^ D := by
      rw [← Finset.prod_pow, ← hpoly_gn, hgn]
      simp_rw [← hlin_gn]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ.le]
      congr 2; ring
    exact (pow_left_inj₀
      (Finset.prod_nonneg fun _ _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
      (twistedLocalHeight_nonneg hQ.le _ _) hDpos.ne').mp hpow_eq
  have hinf_local : ∀ w : InfinitePlace E,
      ∏ r : Fin d, twistedLocalHeight L c Q (Sum.inr w) (x r) ≤
        ((2 : ℝ) ^ d) ^ ((w.mult : ℝ) / D) *
          twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f := by
    intro w
    let M : Matrix (Fin 2) (Fin 2) E := Matrix.of (L (Sum.inr w))
    let σ : E →+* ℂ := w.embedding
    have hm_pos : (0 : ℝ) < w.mult := Nat.cast_pos.mpr w.mult_pos
    let α : ℝ := (D : ℝ) / (w.mult : ℝ)
    have hα_pos : 0 < α := div_pos hDposR hm_pos
    have hrpow_ciSup : ∀ {k : ℕ} [NeZero k] (g : Fin k → ℝ),
        (∀ i, 0 ≤ g i) → (⨆ i, g i) ^ α = ⨆ i, (g i) ^ α := fun {k} _ g hg ↦ by
      refine le_antisymm ?_ (ciSup_le fun i ↦ Real.rpow_le_rpow (hg i)
        (le_ciSup (Set.finite_range g).bddAbove i) hα_pos.le)
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max g
      have hsup : (⨆ i, g i) = g i₀ :=
        le_antisymm (ciSup_le hi₀) (le_ciSup (Set.finite_range g).bddAbove i₀)
      rw [hsup]
      exact le_ciSup (f := fun i : Fin k ↦ (g i) ^ α) (Set.finite_range _).bddAbove i₀
    let t0 : ℝ := Q ^ (-α * c (Sum.inr w) 0)
    let t1 : ℝ := Q ^ (-α * c (Sum.inr w) 1)
    have ht0 : 0 < t0 := Real.rpow_pos_of_pos hQ _
    have ht1 : 0 < t1 := Real.rpow_pos_of_pos hQ _
    let q : Fin d → ℂ[X] := fun r ↦
      C (σ (M 1 ⬝ᵥ x r) * (t1 : ℂ)) * X - C (σ (M 0 ⬝ᵥ x r) * (t0 : ℂ))
    have hprod_q : ∏ r : Fin d, q r =
        ∑ j : Fin (d + 1), C (σ ((symAdj d M *ᵥ f) j) * ((t0 ^ (d - j.val) * t1 ^ j.val : ℝ) : ℂ)) *
          X ^ j.val := by
      have hq_eq : ∀ r : Fin d,
          q r = C (t0 : ℂ) *
            ((C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)).map σ).comp (C ((t1 / t0 : ℝ) : ℂ) * X) := by
        intro r
        have hdiv : (t0 : ℂ) * ((t1 / t0 : ℝ) : ℂ) = (t1 : ℂ) := by
          exact_mod_cast mul_div_cancel₀ t1 ht0.ne'
        simp only [q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← hdiv, map_mul]
        ring
      have hpoly : symToPoly d (symAdj d M *ᵥ f) =
          ∏ r : Fin d, (C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)) :=
        toPoly_symAdj_prod_linear M f x hfac
      calc ∏ r : Fin d, q r
          = ∏ r : Fin d, (C (t0 : ℂ) *
              ((C (M 1 ⬝ᵥ x r) * X - C (M 0 ⬝ᵥ x r)).map σ).comp
                (C ((t1 / t0 : ℝ) : ℂ) * X)) := Finset.prod_congr rfl fun r _ ↦ hq_eq r
        _ = C ((t0 : ℂ) ^ d) *
              ((symToPoly d (symAdj d M *ᵥ f)).map σ).comp (C ((t1 / t0 : ℝ) : ℂ) * X) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← map_pow, ← Polynomial.prod_comp, ← Polynomial.map_prod, ← hpoly]
        _ = ∑ j : Fin (d + 1),
              C (σ ((symAdj d M *ᵥ f) j) * ((t0 ^ (d -
                  j.val) * t1 ^ j.val : ℝ) : ℂ)) * X ^ j.val := by
            simp only [symToPoly_def, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.sum_comp, Polynomial.mul_comp,
              Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hpow_eq : (t0 : ℂ) ^ d * (((t1 / t0 : ℝ) : ℂ) ^ j.val) =
                ((t0 ^ (d - j.val) * t1 ^ j.val : ℝ) : ℂ) := by
              norm_cast
              rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero _ ht0.ne')]
              rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
            rw [mul_pow, ← map_pow, ← hpow_eq]
            simp only [map_mul]
            ring
    have hdeg_q : (∏ r : Fin d, q r).natDegree ≤ d := by
      rw [hprod_q, ← symToPoly_def]
      exact natDegree_symToPoly_le d _
    have hgelf := Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod Finset.univ q
    have hqr_eq : ∀ r : Fin d,
        (q r).supNorm = twistedLocalHeight L c Q (Sum.inr w) (x r) ^ α := by
      intro r
      have hc0_q : (q r).coeff 0 = -(σ (M 0 ⬝ᵥ x r) * (t0 : ℂ)) := by simp [q]
      have hc1_q : (q r).coeff 1 = σ (M 1 ⬝ᵥ x r) * (t1 : ℂ) := by simp [q]
      have hn0_q : ‖(q r).coeff 0‖ = w (M 0 ⬝ᵥ x r) * t0 := by
        rw [hc0_q, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          InfinitePlace.norm_embedding_eq]
      have hn1_q : ‖(q r).coeff 1‖ = w (M 1 ⬝ᵥ x r) * t1 := by
        rw [hc1_q, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1.le,
          InfinitePlace.norm_embedding_eq]
      have hsup : (q r).supNorm = max (w (M 0 ⬝ᵥ x r) * t0) (w (M 1 ⬝ᵥ x r) * t1) := by
        apply le_antisymm
        · obtain ⟨k, hk⟩ := (q r).exists_eq_supNorm
          rw [hk]
          rcases k with _ | _ | k
          · rw [hn0_q]; exact le_max_left _ _
          · rw [show (0 : ℕ) + 1 = 1 from rfl, hn1_q]; exact le_max_right _ _
          · have hc0 : (q r).coeff (k + 2) = 0 := by simp [q]
            rw [hc0, norm_zero]
            exact le_max_of_le_left (mul_nonneg (apply_nonneg w _) ht0.le)
        · refine max_le ?_ ?_
          · rw [← hn0_q]; exact (q r).le_supNorm 0
          · rw [← hn1_q]; exact (q r).le_supNorm 1
      rw [hsup, twistedLocalHeight_def, hrpow_ciSup
        (fun i : Fin 2 ↦ normAbs (Sum.inr w) (L (Sum.inr w) i ⬝ᵥ x r) * Q ^ (-c (Sum.inr w) i))
        (fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))]
      have hterm : ∀ i : Fin 2,
          (normAbs (Sum.inr w) (L (Sum.inr w) i ⬝ᵥ x r) * Q ^ (-c (Sum.inr w) i)) ^ α =
            w (M i ⬝ᵥ x r) * Q ^ (-α * c (Sum.inr w) i) := fun i ↦ by
        rw [Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _), normAbs_inr,
          ← Real.rpow_mul (apply_nonneg w _), ← Real.rpow_mul hQ.le]
        have h1 : ((w.mult : ℝ) / D) * α = 1 := by
          simp only [α]; field_simp [hm_pos.ne', hDposR.ne']
        rw [h1, Real.rpow_one]
        congr 2; ring
      simp_rw [hterm]
      exact le_antisymm
        (max_le
          (le_ciSup (f := fun i : Fin 2 ↦ w (M i ⬝ᵥ x r) * Q ^ (-α * c (Sum.inr w) i))
            (Set.finite_range _).bddAbove 0)
          (le_ciSup (f := fun i : Fin 2 ↦ w (M i ⬝ᵥ x r) * Q ^ (-α * c (Sum.inr w) i))
            (Set.finite_range _).bddAbove 1))
        (ciSup_le fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
    have hQ_eq : (∏ r : Fin d, q r).supNorm =
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f ^ α := by
      rw [hprod_q, twistedLocalHeight_def, hrpow_ciSup
        (fun i : Fin (d + 1) ↦
          normAbs (Sum.inr w) (symAdjForms d L (Sum.inr w) i ⬝ᵥ f) *
            Q ^ (-symWeights d c (Sum.inr w) i))
        (fun _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))]
      have hterm : ∀ j : Fin (d + 1),
          (normAbs (Sum.inr w) (symAdjForms d L (Sum.inr w) j ⬝ᵥ f) *
            Q ^ (-symWeights d c (Sum.inr w) j)) ^ α =
            ‖σ ((symAdj d M *ᵥ f) j) * ((t0 ^ (d - j.val) * t1 ^ j.val : ℝ) : ℂ)‖ := fun j ↦ by
        rw [Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _), normAbs_inr,
          ← Real.rpow_mul (apply_nonneg w _), ← Real.rpow_mul hQ.le]
        have h1 : ((w.mult : ℝ) / D) * α = 1 := by
          simp only [α]; field_simp [hm_pos.ne', hDposR.ne']
        rw [h1, Real.rpow_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg ht1.le _)),
          ← InfinitePlace.norm_embedding_eq]
        have hmv : symAdjForms d L (Sum.inr w) j ⬝ᵥ f = (symAdj d M *ᵥ f) j := by
          simp only [symAdjForms_def, mulVec, dotProduct, M]
        rw [hmv]
        congr 1
        dsimp only [t0, t1]
        rw [← Real.rpow_natCast (Q ^ _), ← Real.rpow_natCast (Q ^ _),
          ← Real.rpow_mul hQ.le, ← Real.rpow_mul hQ.le, ← Real.rpow_add hQ, symWeights_def]
        congr 1; ring
      simp_rw [hterm]
      set g : Fin (d + 1) → ℂ := fun j ↦
        σ ((symAdj d M *ᵥ f) j) * ((t0 ^ (d - j.val) * t1 ^ j.val : ℝ) : ℂ)
      rw [← symToPoly_def (f := g)]
      apply le_antisymm
      · obtain ⟨k, hk⟩ := (symToPoly d g).exists_eq_supNorm
        rw [hk, coeff_symToPoly]
        split_ifs with hkd
        · exact le_ciSup (f := fun j : Fin (d + 1) ↦ ‖g j‖) (Set.finite_range _).bddAbove ⟨k, hkd⟩
        · rw [norm_zero]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · refine ciSup_le fun j ↦ ?_
        have hle := (symToPoly d g).le_supNorm j.val
        simpa only [coeff_symToPoly, j.isLt, ↓reduceDIte] using hle
    have hprod_rpow : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ), (∀ r ∈ s, 0 ≤ g r) →
        (∏ r ∈ s, g r) ^ α = ∏ r ∈ s, (g r) ^ α := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has,
          Real.mul_rpow (hg a (Finset.mem_insert_self _ _))
            (Finset.prod_nonneg fun r hr ↦ hg r (Finset.mem_insert_of_mem hr)),
          ih (fun r hr ↦ hg r (Finset.mem_insert_of_mem hr))]
    have hstep : (∏ r : Fin d, twistedLocalHeight L c Q (Sum.inr w) (x r)) ^ α ≤
        (2 : ℝ) ^ d *
          twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f ^ α := by
      rw [hprod_rpow _ _ (fun _ _ ↦ twistedLocalHeight_nonneg hQ.le _ _)]
      simp_rw [← hqr_eq]
      rw [← hQ_eq]
      exact hgelf.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two hdeg_q) (Polynomial.supNorm_nonneg _))
    have hinv : (0 : ℝ) < (w.mult : ℝ) / D := div_pos hm_pos hDposR
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ twistedLocalHeight_nonneg hQ.le _ _) _)
      hstep hinv.le
    rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ twistedLocalHeight_nonneg hQ.le _ _),
      Real.mul_rpow (pow_nonneg zero_le_two _)
        (Real.rpow_nonneg (twistedLocalHeight_nonneg hQ.le _ _) _),
      ← Real.rpow_mul (twistedLocalHeight_nonneg hQ.le _ _)] at hpow
    have hmul1 : α * ((w.mult : ℝ) / D) = 1 := by simp only [α]; field_simp [hm_pos.ne', hDposR.ne']
    simpa [hmul1] using hpow
  -- Multiply across all places of `E`.
  have hsupp_x : ∀ r : Fin d,
      HasFiniteMulSupport (fun u : Place E ↦ twistedLocalHeight L c Q u (x r)) :=
    fun r ↦ hasFiniteMulSupport_twistedLocalHeight hL hLfin hc (hx r)
  have hsupp_f : HasFiniteMulSupport
      (fun u : Place E ↦ twistedLocalHeight (symAdjForms d L) (symWeights d c) Q u f) :=
    hasFiniteMulSupport_twistedLocalHeight (linearIndependent_symAdjForms d hL)
      (finite_range_symAdjForms d hLfin) (hasFiniteSupport_symWeights d hc) hf
  rw [Finset.prod_congr rfl fun r _ ↦ twistedHeight_of_ne_zero (hx r)]
  rw [twistedHeight_of_ne_zero hf, ← finprod_prod_comm _ _ (fun r _ ↦ hsupp_x r)]
  have hprod_fin : HasFiniteMulSupport
      (fun u : Place E ↦ ∏ r : Fin d, twistedLocalHeight L c Q u (x r)) := by
    refine (Set.finite_iUnion (fun r : Fin d ↦ hsupp_x r)).subset fun u hu ↦ ?_
    by_contra hnot
    apply hu
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have : u ∉ Function.mulSupport (fun u : Place E ↦ twistedLocalHeight L c Q u (x r)) :=
      fun h ↦ hnot (Set.mem_iUnion.mpr ⟨r, h⟩)
    simpa [Function.notMem_mulSupport] using this
  rw [finprod_sum_type _ (hprod_fin.comp_of_injective Sum.inl_injective) (Set.toFinite _),
    finprod_sum_type _ (hsupp_f.comp_of_injective Sum.inl_injective) (Set.toFinite _)]
  have hfin_eq : ∏ᶠ w : HeightOneSpectrum (𝓞 E),
      ∏ r : Fin d, twistedLocalHeight L c Q (Sum.inl w) (x r) =
      ∏ᶠ w : HeightOneSpectrum (𝓞 E),
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inl w) f :=
    finprod_congr hfin_local
  have hinf_le : ∏ᶠ w : InfinitePlace E, ∏ r : Fin d, twistedLocalHeight L c Q (Sum.inr w) (x r) ≤
      (2 : ℝ) ^ d * ∏ᶠ w : InfinitePlace E,
        twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f := by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    calc ∏ w : InfinitePlace E, ∏ r : Fin d, twistedLocalHeight L c Q (Sum.inr w) (x r)
        ≤ ∏ w : InfinitePlace E, (((2 : ℝ) ^ d) ^ ((w.mult : ℝ) / D) *
            twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
            (fun w _ ↦ hinf_local w)
      _ = (∏ w : InfinitePlace E, ((2 : ℝ) ^ d) ^ ((w.mult : ℝ) / D)) *
            ∏ w : InfinitePlace E,
              twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f :=
          Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ d * ∏ w : InfinitePlace E,
            twistedLocalHeight (symAdjForms d L) (symWeights d c) Q (Sum.inr w) f := by
          rw [← Real.rpow_sum_of_pos (pow_pos zero_lt_two d), ← Finset.sum_div, ← Nat.cast_sum,
            InfinitePlace.sum_mult_eq, div_self hDposR.ne', Real.rpow_one]
  rw [hfin_eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hinf_le
    (finprod_nonneg fun _ ↦ twistedLocalHeight_nonneg hQ.le _ _)

/-- Double-counting root-multiplicity bound: among `d + 1` linearly independent binary forms of
degree `d`, the total multiplicity of any fixed direction `v₀ ∈ F^2 \ {0}` is at most
`d * (d + 1) / 2`. -/
private theorem sum_multiplicity_le {F : Type*} [Field F] {d : ℕ}
    {f : Fin (d + 1) → Fin (d + 1) → F} (hf : LinearIndependent F f)
    {x : Fin (d + 1) → Fin d → Fin 2 → F}
    (hfac : ∀ l, symToPoly d (f l) = ∏ r : Fin d, (C (x l r 1) * X - C (x l r 0)))
    {v₀ : Fin 2 → F} :
    ∑ l : Fin (d + 1),
      Set.ncard {r : Fin d | x l r ∈ Submodule.span F {v₀}} ≤
      d * (d + 1) / 2 := by
  classical
  have hnc : ∀ l : Fin (d + 1),
      Set.ncard {r : Fin d | x l r ∈ Submodule.span F {v₀}} =
        (Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}).card := fun l ↦ by
    rw [← Set.ncard_coe_finset]
    congr 1; ext r; simp
  simp_rw [hnc]
  let m : Fin (d + 1) → ℕ := fun l ↦
    (Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}).card
  have hm_le : ∀ l, m l ≤ d := fun l ↦
    (Finset.card_filter_le _ _).trans (by simp)
  have hdouble : ∑ l : Fin (d + 1), m l =
      ∑ k ∈ Finset.Icc 1 d, (Finset.univ.filter fun l : Fin (d + 1) ↦ k ≤ m l).card := by
    have hml : ∀ l : Fin (d + 1), m l = ∑ k ∈ Finset.Icc 1 d, if k ≤ m l then 1 else 0 := by
      intro l
      rw [← Finset.card_filter]
      have hfilt : (Finset.Icc 1 d).filter (fun k ↦ k ≤ m l) = Finset.Icc 1 (m l) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have := hm_le l
        omega
      rw [hfilt, Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl fun l _ ↦ hml l]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_filter]
  have hlayer : ∀ k ∈ Finset.Icc 1 d,
      (Finset.univ.filter fun l : Fin (d + 1) ↦ k ≤ m l).card ≤ d + 1 - k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    let S : Finset (Fin (d + 1)) := Finset.univ.filter fun l ↦ k ≤ m l
    by_cases hv1 : v₀ 1 ≠ 0
    · let α : F := v₀ 0 / v₀ 1
      let φ : (Fin ((d - k) + 1) → F) →ₗ[F] (Fin (d + 1) → F) :=
        { toFun := fun q i ↦ ((X - C α) ^ k * symToPoly (d - k) q).coeff i.val
          map_add' := fun q₁ q₂ ↦ by
            ext i
            have hadd : symToPoly (d - k) (q₁ + q₂) =
                symToPoly (d - k) q₁ + symToPoly (d - k) q₂ := by
              simp only [symToPoly_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
            rw [hadd, mul_add, coeff_add]; rfl
          map_smul' := fun r q ↦ by
            ext i
            have hsm : symToPoly (d - k) (r • q) = C r * symToPoly (d - k) q := by
              simp only [symToPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
                mul_assoc]
            rw [hsm, mul_left_comm, coeff_C_mul]
            simp }
      have hmem : ∀ l ∈ S, f l ∈ LinearMap.range φ := by
        intro l hl
        have hkm : k ≤ m l := (Finset.mem_filter.mp hl).2
        let T : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}
        have hdvd_T : ∀ r ∈ T, (X - C α) ∣ (C (x l r 1) * X - C (x l r 0)) := by
          intro r hr
          have hspan := (Finset.mem_filter.mp hr).2
          rw [Submodule.mem_span_singleton] at hspan
          obtain ⟨t, ht⟩ := hspan
          have h0 : x l r 0 = t * v₀ 0 := by simpa using congrFun ht.symm 0
          have h1 : x l r 1 = t * v₀ 1 := by simpa using congrFun ht.symm 1
          refine ⟨C (t * v₀ 1), ?_⟩
          have hα : t * v₀ 1 * α = t * v₀ 0 := by
            simp only [α]; field_simp [hv1]
          simp only [h0, h1, ← hα, map_mul]
          ring
        have hdvd_pow : (X - C α) ^ m l ∣ symToPoly d (f l) := by
          rw [hfac l, ← Finset.prod_mul_prod_compl T]
          refine dvd_mul_of_dvd_left ?_ _
          have hprod_dvd : (∏ _r ∈ T, (X - C α)) ∣
              ∏ r ∈ T, (C (x l r 1) * X - C (x l r 0)) :=
            Finset.prod_dvd_prod_of_dvd _ _ hdvd_T
          simpa [m, T, Finset.prod_const] using hprod_dvd
        obtain ⟨qpoly, hqpoly⟩ := (pow_dvd_pow (X - C α) hkm).trans hdvd_pow
        have hqdeg : qpoly.natDegree ≤ d - k := by
          rcases eq_or_ne qpoly 0 with rfl | hq0
          · simp
          · have hmon : ((X - C α) ^ k).Monic := (Polynomial.monic_X_sub_C α).pow k
            have hdeg_mul : ((X - C α) ^ k * qpoly).natDegree = k + qpoly.natDegree := by
              rw [hmon.natDegree_mul' hq0, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
                mul_one]
            have hle := natDegree_symToPoly_le d (f l)
            rw [hqpoly, hdeg_mul] at hle
            omega
        let qvec : Fin ((d - k) + 1) → F := fun j ↦ qpoly.coeff j.val
        have hqeq : symToPoly (d - k) qvec = qpoly := by
          ext j
          rw [coeff_symToPoly]
          split_ifs with hj
          · rfl
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        refine ⟨qvec, ?_⟩
        ext i
        change ((X - C α) ^ k * symToPoly (d - k) qvec).coeff i.val = f l i
        rw [hqeq, ← hqpoly, coeff_symToPoly]
        simp [i.isLt]
      let g : S → LinearMap.range φ := fun l ↦ ⟨f l.val, hmem l.val l.property⟩
      have hgli : LinearIndependent F g :=
        LinearIndependent.of_comp (LinearMap.range φ).subtype
          (hf.comp Subtype.val Subtype.val_injective)
      have hcard_le := hgli.fintype_card_le_finrank
      have hrange_le : Module.finrank F (LinearMap.range φ) ≤ d + 1 - k := by
        have hle := LinearMap.finrank_range_le φ
        rw [Module.finrank_fin_fun] at hle
        omega
      simpa [Fintype.card_coe] using hcard_le.trans hrange_le
    · push Not at hv1
      let φ : (Fin ((d - k) + 1) → F) →ₗ[F] (Fin (d + 1) → F) :=
        { toFun := fun q i ↦ if h : i.val < (d - k) + 1 then q ⟨i.val, h⟩ else 0
          map_add' := fun q₁ q₂ ↦ by ext i; dsimp; split_ifs <;> simp
          map_smul' := fun r q ↦ by ext i; dsimp; split_ifs <;> simp }
      have hmem : ∀ l ∈ S, f l ∈ LinearMap.range φ := by
        intro l hl
        have hkm : k ≤ m l := (Finset.mem_filter.mp hl).2
        let T : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}
        have hdeg_T : ∀ r ∈ T, (C (x l r 1) * X - C (x l r 0)).natDegree = 0 := by
          intro r hr
          have hspan := (Finset.mem_filter.mp hr).2
          rw [Submodule.mem_span_singleton] at hspan
          obtain ⟨t, ht⟩ := hspan
          have h1 : x l r 1 = 0 := by
            have := congrFun ht.symm 1
            simpa [hv1] using this
          simp [h1]
        have hdeg_all : ∀ r : Fin d, (C (x l r 1) * X - C (x l r 0)).natDegree ≤ 1 := fun r ↦ by
          rw [sub_eq_add_neg, ← map_neg]
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
        have hdeg_f : (symToPoly d (f l)).natDegree ≤ d - k := by
          rw [hfac l]
          refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
          rw [← Finset.sum_add_sum_compl T]
          have hs1 : ∑ r ∈ T, (C (x l r 1) * X - C (x l r 0)).natDegree = 0 :=
            Finset.sum_eq_zero hdeg_T
          have hs2 : ∑ r ∈ Tᶜ, (C (x l r 1) * X - C (x l r 0)).natDegree ≤ Tᶜ.card := by
            simpa using Finset.sum_le_sum fun r _ ↦ hdeg_all r
          have hcompl : Tᶜ.card = d - m l := by
            have := Finset.card_compl T
            simpa [m, T, Fintype.card_fin] using this
          omega
        refine ⟨fun j ↦ f l ⟨j.val, by omega⟩, ?_⟩
        ext i
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with hi
        · rfl
        · have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt hdeg_f (show d - k < i.val by omega))
          simpa [coeff_symToPoly, i.isLt] using hc0.symm
      let g : S → LinearMap.range φ := fun l ↦ ⟨f l.val, hmem l.val l.property⟩
      have hgli : LinearIndependent F g :=
        LinearIndependent.of_comp (LinearMap.range φ).subtype
          (hf.comp Subtype.val Subtype.val_injective)
      have hcard_le := hgli.fintype_card_le_finrank
      have hrange_le : Module.finrank F (LinearMap.range φ) ≤ d + 1 - k := by
        have hle := LinearMap.finrank_range_le φ
        rw [Module.finrank_fin_fun] at hle
        omega
      simpa [Fintype.card_coe] using hcard_le.trans hrange_le
  rw [hdouble]
  calc ∑ k ∈ Finset.Icc 1 d, (Finset.univ.filter fun l : Fin (d + 1) ↦ k ≤ m l).card
      ≤ ∑ k ∈ Finset.Icc 1 d, (d + 1 - k) := Finset.sum_le_sum hlayer
    _ = d * (d + 1) / 2 := by
        have hbij : ∑ k ∈ Finset.Icc 1 d, (d + 1 - k) = ∑ i : Fin (d + 1), i.val := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_succ', add_zero]
          symm
          refine Finset.sum_bij (fun j _ ↦ d - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj; rw [Finset.mem_range] at hj; omega
        rw [hbij, sum_fin_id_eq]

private theorem exists_linearIndependent_over_base {K : Type*} [Field K] [NumberField K] {m : ℕ}
    {L : Place K → Fin m → Fin m → K} {c : Place K → Fin m → ℝ} {Q : ℝ}
    {r : Fin m → ℝ} (hr : ∀ j : Fin m, rationalSuccessiveInfimum L c Q (j.val + 1) < r j) :
    ∃ x : Fin m → Fin m → K, LinearIndependent K x ∧
      ∀ j : Fin m, twistedHeight L c Q (x j) ≤ r j := by
  have hbuild : ∀ k : ℕ, (hkm : k ≤ m) →
      ∃ x : Fin k → Fin m → K, LinearIndependent K x ∧
        ∀ j : Fin k, twistedHeight L c Q (x j) ≤ r ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
    | succ k ih =>
      intro hkm
      obtain ⟨x, hxli, hxle⟩ := ih (Nat.le_of_succ_le hkm)
      set W : Submodule K (Fin m → K) := Submodule.span K (Set.range x)
      have hW_dim : Module.finrank K W = k := by
        simpa [Fintype.card_fin] using finrank_span_eq_card hxli
      have hspan_dim : k + 1 ≤ Module.finrank K (twistedHeightSpan L c Q (r ⟨k, hkm⟩)) :=
        le_finrank_twistedHeightSpan_of_infimum_lt L c Q hkm (hr ⟨k, hkm⟩)
      have hnot_sub : ¬ twistedHeightSpan L c Q (r ⟨k, hkm⟩) ≤ W := by
        intro hle
        have hdim := Submodule.finrank_mono hle
        omega
      rw [twistedHeightSpan_le] at hnot_sub
      push Not at hnot_sub
      obtain ⟨y, hy_le, hy_not⟩ := hnot_sub
      refine ⟨Fin.snoc x y, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ j : Fin k, g j.castSucc • x j + g (Fin.last k) • y = 0 := by
          simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hg
        have hlast : g (Fin.last k) = 0 := by
          by_contra hne
          have hyW : y ∈ W := by
            have h1 : y = -(g (Fin.last k))⁻¹ • ∑ j : Fin k, g j.castSucc • x j := by
              rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
              have h2 := congrArg ((g (Fin.last k))⁻¹ • ·) hsplit
              simpa [smul_add, smul_smul, inv_mul_cancel₀ hne] using h2
            rw [h1]
            exact W.smul_mem _ (W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
          exact hy_not hyW
        have hsum0 : ∑ j : Fin k, g j.castSucc • x j = 0 := by simpa [hlast] using hsplit
        have hprev := Fintype.linearIndependent_iff.mp hxli (fun j ↦ g j.castSucc) hsum0
        exact Fin.lastCases hlast hprev
      · exact Fin.lastCases (by simpa using hy_le) (fun j₀ ↦ by simpa using hxle j₀)
  exact hbuild m le_rfl

private theorem linearIndependent_map_fin {K F : Type*} [Field K] [Field F] [Algebra K F]
    {m : ℕ} {v : Fin m → Fin m → K} (hv : LinearIndependent K v) :
    LinearIndependent F (fun j i ↦ algebraMap K F (v j i)) := by
  have hunitK : IsUnit (Matrix.of v) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of v)).mp hv
  have hdetK : (Matrix.of v).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunitK).ne_zero
  have hdetF : ((Matrix.of v).map (algebraMap K F)).det ≠ 0 := by
    change ((RingHom.mapMatrix (algebraMap K F)) (Matrix.of v)).det ≠ 0
    rw [← RingHom.map_det]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K F).injective
      (mem_nonZeroDivisors_of_ne_zero hdetK)
  exact (Matrix.linearIndependent_row_iff_isUnit
    (A := (Matrix.of v).map (algebraMap K F))).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetF))

end PolynomialFactorHeight

section RoyThunderTwo

variable {K : Type*} [Field K] [NumberField K]

/-- **The `n = 2` Roy–Thunder theorem**: the product of the two absolute successive infima of any
2-dimensional twisted height system over a number field is at most `4 * twistedDelta L c Q`. -/
theorem absSuccessiveInf_two_mul_le
    {L : Place K → Fin 2 → Fin 2 → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin 2 → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) :
    absSuccessiveInf L c Q 1 * absSuccessiveInf L c Q 2 ≤ 4 * twistedDelta L c Q := by
  classical
  obtain ⟨S₀, hcS, hLS, hLSinv⟩ := exists_good_finitePlaces hLfin hc
  set l₁ : ℝ := absSuccessiveInf L c Q 1
  set l₂ : ℝ := absSuccessiveInf L c Q 2
  set Δ : ℝ := twistedDelta L c Q
  set C₀ : ℝ := minkowskiFieldConst K S₀
  have hl₁_pos : 0 < l₁ := absSuccessiveInf_pos hL hLfin hc hQ one_pos (by omega)
  have hl₂_pos : 0 < l₂ := absSuccessiveInf_pos hL hLfin hc hQ (by omega) le_rfl
  have hl₁_le_l₂ : l₁ ≤ l₂ := absSuccessiveInf_mono L c Q (by omega) le_rfl
  have hΔ_pos : 0 < Δ := twistedDelta_pos hL c hQ
  have hC₀_pos : 0 < C₀ := minkowskiFieldConst_pos S₀
  -- Step 1: For every `d ≥ 1`, `(l₁ * l₂)^(d*(d+1)/2) ≤ (4 * Δ)^(d*(d+1)/2) * C₀^(d+1)`.
  have hpow_d : ∀ d : ℕ, 0 < d →
      (l₁ * l₂) ^ (d * (d + 1) / 2) ≤ (4 * Δ) ^ (d * (d + 1) / 2) * C₀ ^ (d + 1) := by
    intro d hd
    have hLsym := linearIndependent_symAdjForms d hL
    have hLsym_fin := finite_range_symAdjForms d hLfin
    have hcsym := hasFiniteSupport_symWeights d hc
    -- `S₀` is also a good finite-place set for `(symAdjForms d L, symWeights d c)`.
    have hcsym_S : ∀ v : FinitePlace K, v ∉ S₀ →
        symWeights d c (Sum.inl v.maximalIdeal) = 0 := by
      intro v hv
      ext i
      simp [symWeights_def, hcS v hv]
    have hLsym_S : ∀ v : FinitePlace K, v ∉ S₀ → ∀ i j,
        v (symAdjForms d L (Sum.inl v.maximalIdeal) i j) ≤ 1 := by
      intro v hv i j
      rw [symAdjForms_def, symAdj_def]
      refine nonarch_symMat_le_one v d (symAdj2 (Matrix.of (L (Sum.inl v.maximalIdeal)))) ?_ i j
      intro a b
      fin_cases a <;> fin_cases b <;> simp [symAdj2_def, hLS v hv]
    have hLsym_Sinv : ∀ v : FinitePlace K, v ∉ S₀ → ∀ i j,
        v ((Matrix.of (symAdjForms d L (Sum.inl v.maximalIdeal)))⁻¹ i j) ≤ 1 := by
      intro v hv i j
      set M : Matrix (Fin 2) (Fin 2) K := Matrix.of (L (Sum.inl v.maximalIdeal))
      have hMunit : IsUnit M := (Matrix.linearIndependent_row_iff_isUnit (A := M)).mp (hL _)
      have hMdetUnit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMunit
      have hMdet : M.det ≠ 0 := hMdetUnit.ne_zero
      have hmat : Matrix.of (symAdjForms d L (Sum.inl v.maximalIdeal)) = symAdj d M := by
        ext a b; simp [symAdjForms_def, M]
      rw [hmat, symAdj_inv d M hMdet]
      have hdet1 : v M.det = 1 := by
        have hle : ∀ B : Matrix (Fin 2) (Fin 2) K, (∀ a b, v (B a b) ≤ 1) → v B.det ≤ 1 := by
          intro B hB
          rw [Matrix.det_fin_two, sub_eq_add_neg]
          refine (v.add_le _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            exact (mul_le_mul (hB 0 0) (hB 1 1) (apply_nonneg v _) zero_le_one).trans_eq
              (one_mul 1)
          · rw [show v (-(B 0 1 * B 1 0)) = v (B 0 1 * B 1 0) from v.val.map_neg _, map_mul]
            exact (mul_le_mul (hB 0 1) (hB 1 0) (apply_nonneg v _) zero_le_one).trans_eq
              (one_mul 1)
        have h1 : v M.det ≤ 1 := hle M (hLS v hv)
        have h2 : v M⁻¹.det ≤ 1 := hle M⁻¹ (hLSinv v hv)
        have hmul : v M.det * v M⁻¹.det = 1 := by
          rw [← map_mul, ← Matrix.det_mul, Matrix.mul_nonsing_inv M hMdetUnit,
            Matrix.det_one, map_one]
        have hpos : 0 < v M.det := FinitePlace.pos_iff.mpr hMdet
        nlinarith
      refine nonarch_symMat_le_one v d (M.det⁻¹ • M) ?_ i j
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet1, inv_one, one_mul]
      exact hLS v hv a b
    have hmink := prod_rationalSuccessiveInfimum_le hLsym hLsym_fin hcsym hQ hcsym_S
      hLsym_S hLsym_Sinv
    rw [twistedDelta_symAdj d hL hLfin hQ] at hmink
    -- For every `ε > 0`, bound `(l₁ * l₂)^(d*(d+1)/2)` using `d + 1` independent forms.
    have hε : ∀ ε : ℝ, 0 < ε →
        (l₁ * l₂) ^ (d * (d + 1) / 2) ≤
          2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
            (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) + ε) := by
      intro ε hε_pos
      obtain ⟨f, hfli, hfh⟩ := exists_linearIndependent_over_base
        (L := symAdjForms d L) (c := symWeights d c) (Q := Q)
        (r := fun l ↦ rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val +
            1) + ε)
        (fun l ↦ lt_add_of_pos_right _ hε_pos)
      set bigP : K[X] := ∏ l : Fin (d + 1), symToPoly d (f l)
      have hbigP0 : bigP ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦
        hfli.ne_zero l (symToPoly_injective d (by simpa [symToPoly_zero] using h0))
      let F := bigP.SplittingField
      have _ : FiniteDimensional K F := inferInstance
      let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
      let fF : Fin (d + 1) → Fin (d + 1) → F := fun l i ↦ algebraMap K F (f l i)
      have hfF_li : LinearIndependent F fF := linearIndependent_map_fin hfli
      have hfF_splits : ∀ l : Fin (d + 1), (symToPoly d (fF l)).Splits := by
        intro l
        have hmap : symToPoly d (fF l) = (symToPoly d (f l)).map (algebraMap K F) :=
          (symToPoly_map (algebraMap K F) d (f l)).symm
        rw [hmap]
        have hbig_splits : (bigP.map (algebraMap K F)).Splits :=
          Polynomial.SplittingField.splits bigP
        have hbig_ne : bigP.map (algebraMap K F) ≠ 0 := Polynomial.map_ne_zero hbigP0
        have hdvd : (symToPoly d (f l)).map (algebraMap K F) ∣ bigP.map (algebraMap K F) := by
          rw [Polynomial.map_prod]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
        exact hbig_splits.of_dvd hbig_ne hdvd
      have hex_fac : ∀ l : Fin (d + 1), ∃ x : Fin d → Fin 2 → F, (∀ r, x r ≠ 0) ∧
          symToPoly d (fF l) = ∏ r : Fin d, (C (x r 1) * X - C (x r 0)) := fun l ↦
        exists_linear_factors_of_splits hd (hfF_li.ne_zero l) (hfF_splits l)
      choose x hx_ne hx_fac using hex_fac
      let LF := pullbackForms K F L
      let cF := pullbackWeights K F c
      have hLF := linearIndependent_pullbackForms K F hL
      have hLFfin := finite_range_pullbackForms K F hLfin
      have hcF := hasFiniteSupport_pullbackWeights K F hc
      have hge_l₁ : ∀ y : Fin 2 → F, y ≠ 0 → l₁ ≤ twistedHeight LF cF Q y := by
        intro y hy
        have hrat : rationalSuccessiveInfimum LF cF Q 1 ≤ twistedHeight LF cF Q y := by
          refine rationalSuccessiveInfimum_le LF cF Q (twistedHeight_nonneg hQ.le y) ?_
          have hmem : y ∈ twistedHeightSpan LF cF Q (twistedHeight LF cF Q y) :=
            mem_twistedHeightSpan_of_le LF cF Q le_rfl
          have hli1 : LinearIndependent F (fun _ : Fin 1 ↦
              (⟨y, hmem⟩ : twistedHeightSpan LF cF Q (twistedHeight LF cF Q y))) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg i
            fin_cases i
            have hg0 : g 0 • y = 0 := by
              have := congrArg Subtype.val hg
              simpa using this
            exact (smul_eq_zero.mp hg0).resolve_right hy
          simpa [Fintype.card_fin] using hli1.fintype_card_le_finrank
        exact (absSuccessiveInf_le_rationalSuccessiveInfimum hL hLfin hc hQ (by omega)).trans hrat
      -- All nonzero vectors in `F^2` with `twistedHeight LF cF Q y < l₂` lie in one line.
      have hone_line : ∃ v₀ : Fin 2 → F, v₀ ≠ 0 ∧
          ∀ y : Fin 2 → F, y ≠ 0 → twistedHeight LF cF Q y < l₂ →
            y ∈ Submodule.span F {v₀} := by
        by_cases hex : ∃ y : Fin 2 → F, y ≠ 0 ∧ twistedHeight LF cF Q y < l₂
        · obtain ⟨v₀, hv₀_ne, hv₀_lt⟩ := hex
          refine ⟨v₀, hv₀_ne, fun y hy_ne hy_lt ↦ ?_⟩
          by_contra hy_not
          have hli2 : LinearIndependent F ![v₀, y] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have hsum : g 0 • v₀ + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
            have hg1 : g 1 = 0 := by
              by_contra h1
              apply hy_not
              rw [Submodule.mem_span_singleton]
              refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
              have h2 := congrArg ((g 1)⁻¹ • ·) hsum
              simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at h2
              rw [neg_mul, neg_smul, neg_eq_iff_add_eq_zero]
              exact h2
            have hg0 : g 0 = 0 := by
              rw [hg1, zero_smul, add_zero] at hsum
              exact (smul_eq_zero.mp hsum).resolve_right hv₀_ne
            intro i; fin_cases i <;> assumption
          set t := max (twistedHeight LF cF Q v₀) (twistedHeight LF cF Q y)
          have ht_lt : t < l₂ := max_lt hv₀_lt hy_lt
          have hrat2 : rationalSuccessiveInfimum LF cF Q 2 ≤ t := by
            refine rationalSuccessiveInfimum_le LF cF Q
              (le_max_of_le_left (twistedHeight_nonneg hQ.le v₀)) ?_
            let wv : Fin 2 → twistedHeightSpan LF cF Q t := fun i ↦
              ⟨![v₀, y] i, mem_twistedHeightSpan_of_le LF cF Q (by
                fin_cases i <;> simp [t])⟩
            have hli' : LinearIndependent F wv :=
              LinearIndependent.of_comp (twistedHeightSpan LF cF Q t).subtype hli2
            simpa [Fintype.card_fin] using hli'.fintype_card_le_finrank
          have hle := (absSuccessiveInf_le_rationalSuccessiveInfimum hL hLfin hc hQ
            (i := 2) le_rfl).trans hrat2
          linarith
        · push Not at hex
          refine ⟨![(1 : F), 0], fun h ↦ one_ne_zero (α := F) (by simpa using congrFun h 0),
            fun y hy hlt ↦ absurd hlt (not_lt.mpr (hex y hy))⟩
      obtain ⟨v₀, _hv₀_ne, hv₀_line⟩ := hone_line
      let m : Fin (d + 1) → ℕ := fun l ↦
        (Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}).card
      have hm_sum : ∑ l : Fin (d + 1), m l ≤ d * (d + 1) / 2 := by
        have h := sum_multiplicity_le hfF_li hx_fac (v₀ := v₀)
        refine (le_of_eq (Finset.sum_congr rfl fun l _ ↦ ?_)).trans h
        dsimp only [m]
        rw [← Set.ncard_coe_finset]
        congr 1; ext r; simp
      have hm_le_d : ∀ l, m l ≤ d := fun l ↦ (Finset.card_filter_le _ _).trans (by simp)
      have hfactor_l : ∀ l : Fin (d + 1),
          l₁ ^ m l * l₂ ^ (d - m l) ≤
            2 ^ d * (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) +
              ε) := by
        intro l
        let T : Finset (Fin d) :=
          Finset.univ.filter fun r : Fin d ↦ x l r ∈ Submodule.span F {v₀}
        have hTcard : T.card = m l := rfl
        have hTc_card : Tᶜ.card = d - m l := by
          have := Finset.card_compl T
          simpa [m, T, Fintype.card_fin] using this
        have hlb_prod : l₁ ^ m l * l₂ ^ (d - m l) ≤
            ∏ r : Fin d, twistedHeight LF cF Q (x l r) := by
          rw [← Finset.prod_mul_prod_compl T, ← hTcard, ← hTc_card, ← Finset.prod_const,
            ← Finset.prod_const]
          refine mul_le_mul
            (Finset.prod_le_prod₀ (fun _ _ ↦ hl₁_pos.le) fun r _ ↦ hge_l₁ (x l r) (hx_ne l r))
            (Finset.prod_le_prod₀ (fun _ _ ↦ hl₂_pos.le) fun r hr ↦ ?_)
            (Finset.prod_nonneg fun _ _ ↦ hl₂_pos.le)
            (Finset.prod_nonneg fun _ _ ↦ twistedHeight_nonneg hQ.le _)
          by_contra hlt
          push Not at hlt
          have hmemT : r ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, hv₀_line (x l r) (hx_ne l r) hlt⟩
          exact (Finset.mem_compl.mp hr) hmemT
        have hub_prod := prod_twistedHeight_le_two_pow_mul_symAdj hLF hLFfin hcF hQ
          (hfF_li.ne_zero l) (hx_ne l) (hx_fac l)
        have hpull_f : twistedHeight (symAdjForms d LF) (symWeights d cF) Q (fF l) =
            twistedHeight (symAdjForms d L) (symWeights d c) Q (f l) := by
          rw [← pullbackForms_symAdjForms, ← pullbackWeights_symWeights]
          exact twistedHeight_pullback K F hLsym hLsym_fin hcsym hQ (f l)
        rw [hpull_f] at hub_prod
        exact hlb_prod.trans (hub_prod.trans (mul_le_mul_of_nonneg_left (hfh l) (by positivity)))
      set M : ℕ := ∑ l : Fin (d + 1), m l
      have hM_le : M ≤ d * (d + 1) / 2 := hm_sum
      have heven : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
      have hsum_rem : ∑ l : Fin (d + 1), (d - m l) = d * (d + 1) - M := by
        have hadd : M + ∑ l : Fin (d + 1), (d - m l) = d * (d + 1) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ l : Fin (d + 1), (m l + (d - m l))
              = ∑ _l : Fin (d + 1), d := Finset.sum_congr rfl fun l _ ↦ by
                have := hm_le_d l; omega
            _ = (d + 1) * d := by simp
            _ = d * (d + 1) := mul_comm _ _
        omega
      have hprod_lhs : (l₁ * l₂) ^ (d * (d + 1) / 2) ≤
          ∏ l : Fin (d + 1), (l₁ ^ m l * l₂ ^ (d - m l)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          hsum_rem]
        set k₀ : ℕ := d * (d + 1) / 2
        have h2k : 2 * k₀ = d * (d + 1) := Nat.mul_div_cancel' heven
        have h1 : l₁ ^ k₀ = l₁ ^ M * l₁ ^ (k₀ - M) := by
          rw [← pow_add, Nat.add_sub_of_le hM_le]
        have h2 : l₂ ^ (d * (d + 1) - M) = l₂ ^ k₀ * l₂ ^ (k₀ - M) := by
          rw [← pow_add]; congr 1; omega
        change (l₁ * l₂) ^ k₀ ≤ l₁ ^ M * l₂ ^ (d * (d + 1) - M)
        rw [mul_pow, h1, h2]
        calc l₁ ^ M * l₁ ^ (k₀ - M) * l₂ ^ k₀
            = l₁ ^ M * (l₂ ^ k₀ * l₁ ^ (k₀ - M)) := by ring
          _ ≤ l₁ ^ M * (l₂ ^ k₀ * l₂ ^ (k₀ - M)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                (pow_nonneg hl₂_pos.le _)) (pow_nonneg hl₁_pos.le _)
              exact pow_le_pow_left₀ hl₁_pos.le hl₁_le_l₂ _
          _ = l₁ ^ M * (l₂ ^ k₀ * l₂ ^ (k₀ - M)) := rfl
      calc (l₁ * l₂) ^ (d * (d + 1) / 2)
          ≤ ∏ l : Fin (d + 1), (l₁ ^ m l * l₂ ^ (d - m l)) := hprod_lhs
        _ ≤ ∏ l : Fin (d + 1), (2 ^ d *
              (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) + ε)) :=
            Finset.prod_le_prod₀
              (fun _ _ ↦ mul_nonneg (pow_nonneg hl₁_pos.le _) (pow_nonneg hl₂_pos.le _))
              (fun l _ ↦ hfactor_l l)
        _ = 2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
              (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) + ε) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul]
    -- Send `ε → 0⁺`.
    have hlim : Filter.Tendsto
        (fun ε : ℝ ↦ 2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
          (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) + ε))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
          rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1))) := by
      have hcont : Continuous (fun ε : ℝ ↦ 2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
          (rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) + ε)) := by
        fun_prop
      simpa only [add_zero] using
        (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hge : (l₁ * l₂) ^ (d * (d + 1) / 2) ≤
        2 ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
          rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1) :=
      ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_pos ↦ hε ε hε_pos)
    refine hge.trans ?_
    have h2pow : (2 : ℝ) ^ (d * (d + 1)) = 4 ^ (d * (d + 1) / 2) := by
      have heven : 2 ∣ d * (d + 1) := Nat.even_mul_succ_self d |>.two_dvd
      have h2k : 2 * (d * (d + 1) / 2) = d * (d + 1) := Nat.mul_div_cancel' heven
      rw [← h2k, pow_mul]
      norm_num
    calc (2 : ℝ) ^ (d * (d + 1)) * ∏ l : Fin (d + 1),
            rationalSuccessiveInfimum (symAdjForms d L) (symWeights d c) Q (l.val + 1)
        ≤ (2 : ℝ) ^ (d * (d + 1)) * (C₀ ^ (d + 1) * Δ ^ (d * (d + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hmink (by positivity)
      _ = (4 * Δ) ^ (d * (d + 1) / 2) * C₀ ^ (d + 1) := by
          rw [h2pow, mul_pow]; ring
  -- Step 2: Take `d = 2 * k` (`k ≥ 1`), divide by `(4 * Δ)^(k*(2k+1))`, take `(2k+1)`-th root.
  by_contra hgt
  push Not at hgt
  set ρ : ℝ := (l₁ * l₂) / (4 * Δ)
  have hρ_gt : 1 < ρ := (one_lt_div (by positivity)).mpr hgt
  have hρ_pow_le : ∀ k : ℕ, 1 ≤ k → ρ ^ k ≤ C₀ := by
    intro k hk
    have hstep := hpow_d (2 * k) (by omega)
    have hdiv : 2 * k * (2 * k + 1) / 2 = k * (2 * k + 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv] at hstep
    have hdiv_le : (ρ ^ k) ^ (2 * k + 1) ≤ C₀ ^ (2 * k + 1) := by
      rw [← pow_mul, div_pow, div_le_iff₀ (pow_pos (by positivity) _), mul_comm (C₀ ^ _)]
      exact hstep
    exact le_of_pow_le_pow_left₀ (by omega) hC₀_pos.le hdiv_le
  have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (ρ - 1) ≤ ρ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < ρ - 1 := sub_pos.mpr hρ_gt
      have hmul : (1 + (k : ℝ) * (ρ - 1)) * ρ ≤ ρ ^ (k + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (ρ - 1))]
  obtain ⟨k, hk⟩ := exists_nat_gt (C₀ / (ρ - 1))
  have hlt : C₀ < ((k + 1 : ℕ) : ℝ) * (ρ - 1) := by
    rw [← div_lt_iff₀ (sub_pos.mpr hρ_gt)]
    push_cast; linarith
  linarith [hρ_pow_le (k + 1) (Nat.succ_pos k), hbern (k + 1)]

end RoyThunderTwo

section GlobalApprox

variable {K : Type*} [Field K] [NumberField K]

/-- **Global-product simultaneous approximation corollary**: given any finite set `W₀` of infinite
places of `K` and any `α : K`, there exist a finite extension `E / K` inside `AlgebraicClosure K`
and `ξ : E` such that the product over all places `u` of `E` of `max 1 |ξ - α|_u` (above `W₀`)
times `max 1 |ξ|_u` (outside `W₀`) is at most `5`. -/
theorem exists_approx_global_prod_le [DecidableEq (InfinitePlace K)]
    (W₀ : Finset (InfinitePlace K)) (α : K) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ ξ : E,
        ∏ᶠ u : Place E,
          (match placeComap K E u with
            | Sum.inr w =>
              if w ∈ W₀ then max 1 (normAbs u (ξ - algebraMap K E α))
              else max 1 (normAbs u ξ)
            | Sum.inl _ => max 1 (normAbs u ξ)) ≤ 5 := by
  classical
  let L : Place K → Fin 2 → Fin 2 → K := fun v ↦
    match v with
    | Sum.inr w => if w ∈ W₀ then ![![1, -α], ![0, 1]] else ![![1, 0], ![0, 1]]
    | Sum.inl _ => ![![1, 0], ![0, 1]]
  have hdet : ∀ v : Place K, (Matrix.of (L v)).det = 1 := by
    intro v
    cases v with
    | inl p => simp [L, Matrix.det_fin_two]
    | inr w =>
      by_cases hw : w ∈ W₀ <;> simp [L, hw, Matrix.det_fin_two]
  have hL : ∀ v, LinearIndependent K (L v) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet v]; exact isUnit_one))
  have hLfin : (Set.range L).Finite := by
    refine (Set.toFinite ({(![![1, -α], ![0, 1]] : Fin 2 → Fin 2 → K),
      ![![1, 0], ![0, 1]]} : Set _)).subset ?_
    rintro _ ⟨v, rfl⟩
    cases v with
    | inl _ => simp [L]
    | inr w => by_cases hw : w ∈ W₀ <;> simp [L, hw]
  have hc : HasFiniteSupport (0 : Place K → Fin 2 → ℝ) := by simp [HasFiniteSupport]
  have hΔ : twistedDelta L 0 1 = 1 := by
    rw [twistedDelta_def]
    simp [deltaL_def, hdet]
  -- Every nonzero `y : Fin 2 → E` over any finite extension `E / K` has `twistedHeight ≥ 1`.
  have hge1 : ∀ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∀ y : Fin 2 → E, y ≠ 0 →
        1 ≤ twistedHeight (pullbackForms K E L) (pullbackWeights K E 0) 1 y := by
    intro E hfinE _ y hy
    have hL_E := linearIndependent_pullbackForms K E hL
    have hLfin_E := finite_range_pullbackForms K E hLfin
    have hc_E := hasFiniteSupport_pullbackWeights K E hc
    rw [twistedHeight_of_ne_zero hy]
    have hsupp := hasFiniteMulSupport_twistedLocalHeight (Q := 1) hL_E hLfin_E hc_E hy
    have hrow1 : ∀ u : Place E, pullbackForms K E L u 1 ⬝ᵥ y = y 1 := by
      intro u
      cases hu : placeComap K E u with
      | inl p => simp [pullbackForms_def, hu, L, dotProduct, Fin.sum_univ_two]
      | inr w => by_cases hw : w ∈ W₀ <;> simp [pullbackForms_def, hu, L, hw, dotProduct,
          Fin.sum_univ_two]
    by_cases hy1 : y 1 ≠ 0
    · conv_lhs => rw [← finprod_normAbs_eq_one hy1]
      refine finprod_le_finprod₀ (hasFiniteMulSupport_normAbs hy1)
        (fun _ ↦ normAbs_nonneg _ _) hsupp fun u ↦ ?_
      rw [twistedLocalHeight_one, ← hrow1 u]
      exact le_ciSup (f := fun i : Fin 2 ↦ normAbs u (pullbackForms K E L u i ⬝ᵥ y))
        (Set.finite_range _).bddAbove 1
    · push Not at hy1
      have hy0 : y 0 ≠ 0 := by
        intro h0
        apply hy
        funext i
        fin_cases i
        · exact h0
        · exact hy1
      have hrow0 : ∀ u : Place E, pullbackForms K E L u 0 ⬝ᵥ y = y 0 := by
        intro u
        cases hu : placeComap K E u with
        | inl p => simp [pullbackForms_def, hu, L, dotProduct, Fin.sum_univ_two, hy1]
        | inr w => by_cases hw : w ∈ W₀ <;> simp [pullbackForms_def, hu, L, hw, dotProduct,
            Fin.sum_univ_two, hy1]
      conv_lhs => rw [← finprod_normAbs_eq_one hy0]
      refine finprod_le_finprod₀ (hasFiniteMulSupport_normAbs hy0)
        (fun _ ↦ normAbs_nonneg _ _) hsupp fun u ↦ ?_
      rw [twistedLocalHeight_one, ← hrow0 u]
      exact le_ciSup (f := fun i : Fin 2 ↦ normAbs u (pullbackForms K E L u i ⬝ᵥ y))
        (Set.finite_range _).bddAbove 0
  have h1_le : 1 ≤ absSuccessiveInf L 0 1 1 := by
    rw [absSuccessiveInf_def]
    refine le_csInf ?_ ?_
    · let _ : FiniteDimensional K (⊥ : IntermediateField K (AlgebraicClosure K)) := inferInstance
      let _ : NumberField (⊥ : IntermediateField K (AlgebraicClosure K)) :=
        numberField_of_finiteDimensional (K := K)
      exact ⟨_, ⊥, inferInstance, rfl⟩
    · rintro r ⟨E, hfinE, rfl⟩
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      rw [rationalSuccessiveInfimum_def]
      refine le_csInf ?_ ?_
      · obtain ⟨t, ht, htop⟩ := exists_twistedHeightSpan_eq_top
          (pullbackForms K E L) (pullbackWeights K E 0) 1
        refine ⟨t, ht, ?_⟩
        rw [htop, finrank_top, Module.finrank_fin_fun]; omega
      · rintro t ⟨ht0, hdim⟩
        by_contra hlt
        push Not at hlt
        have hbot : twistedHeightSpan (pullbackForms K E L) (pullbackWeights K E 0) 1 t ≤ ⊥ := by
          rw [twistedHeightSpan_le]
          intro y hy
          by_contra hy0
          have := hge1 E hfinE y hy0
          linarith
        have h0 : Module.finrank E
            (twistedHeightSpan (pullbackForms K E L) (pullbackWeights K E 0) 1 t) = 0 := by
          rw [le_bot_iff.mp hbot, finrank_bot]
        omega
  have hRT := absSuccessiveInf_two_mul_le hL hLfin hc zero_lt_one
  rw [hΔ, mul_one] at hRT
  have hl2_le : absSuccessiveInf L 0 1 2 ≤ 4 := by
    have hpos2 := absSuccessiveInf_pos hL hLfin hc zero_lt_one (by omega) le_rfl
    nlinarith
  have hlt5 : ∀ j : Fin 2, absSuccessiveInf L 0 1 (j.val + 1) < (5 : ℝ) := fun j ↦ by
    have hle := absSuccessiveInf_mono L 0 1 (show j.val + 1 ≤ 2 by omega) le_rfl
    linarith
  obtain ⟨E, hfinE, x, hxli, hxh⟩ := exists_extension_basis_twistedHeight_le hL hLfin hc
    zero_lt_one hlt5
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  have hex_j : ∃ j : Fin 2, x j 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    set S : Set (Fin 2 → E) := {![(1 : E), 0]}
    have hmem : ∀ j : Fin 2, x j ∈ Submodule.span E S := fun j ↦ by
      rw [Submodule.mem_span_singleton]
      refine ⟨x j 0, ?_⟩
      ext i; fin_cases i <;> simp [hall j]
    let v : Fin 2 → Submodule.span E S := fun j ↦ ⟨x j, hmem j⟩
    have hvli : LinearIndependent E v :=
      LinearIndependent.of_comp (Submodule.span E S).subtype hxli
    have hcard : 2 ≤ Module.finrank E (Submodule.span E S) := by
      simpa [Fintype.card_fin] using hvli.fintype_card_le_finrank
    have hdim : Module.finrank E (Submodule.span E S) ≤ 1 := by
      simpa [S] using finrank_span_le_card S
    omega
  obtain ⟨j, hj1⟩ := hex_j
  let ξ : E := x j 0 / x j 1
  have hx_eq : x j = x j 1 • ![ξ, 1] := by
    ext i
    fin_cases i
    · simp [ξ, mul_div_cancel₀ _ hj1]
    · simp
  have hheight_ξ : twistedHeight (pullbackForms K E L) (pullbackWeights K E 0) 1 ![ξ, 1] ≤ 5 := by
    have hsm := twistedHeight_smul (L := pullbackForms K E L) (c := pullbackWeights K E 0)
      (Q := 1) hj1 ![ξ, 1]
    rw [← hx_eq] at hsm
    exact hsm.symm.le.trans (hxh j)
  have hne : (![ξ, 1] : Fin 2 → E) ≠ 0 :=
    fun h ↦ one_ne_zero (α := E) (by simpa using congrFun h 1)
  rw [twistedHeight_of_ne_zero hne] at hheight_ξ
  refine ⟨E, hfinE, ξ, ?_⟩
  refine le_trans (le_of_eq (finprod_congr fun u ↦ ?_)) hheight_ξ
  rw [twistedLocalHeight_one]
  have hciSup : ∀ a b : ℝ, (⨆ i : Fin 2, ![a, b] i) = max a b := fun a b ↦
    le_antisymm
      (ciSup_le fun i ↦ by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _])
      (max_le (le_ciSup (f := fun i : Fin 2 ↦ ![a, b] i) (Set.finite_range _).bddAbove 0)
        (le_ciSup (f := fun i : Fin 2 ↦ ![a, b] i) (Set.finite_range _).bddAbove 1))
  cases hu : placeComap K E u with
  | inl p =>
    dsimp only
    have hfun : (fun i : Fin 2 ↦ normAbs u (pullbackForms K E L u i ⬝ᵥ ![ξ, 1])) =
        ![normAbs u ξ, 1] := by
      ext i; fin_cases i <;> simp [pullbackForms_def, hu, L, dotProduct, Fin.sum_univ_two]
    rw [hfun, hciSup, max_comm]
  | inr w =>
    dsimp only
    split_ifs with hwW
    · have hfun : (fun i : Fin 2 ↦ normAbs u (pullbackForms K E L u i ⬝ᵥ ![ξ, 1])) =
          ![normAbs u (ξ - algebraMap K E α), 1] := by
        ext i
        fin_cases i
        · simp [pullbackForms_def, hu, L, hwW, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        · simp [pullbackForms_def, hu, L, hwW, dotProduct, Fin.sum_univ_two]
      rw [hfun, hciSup, max_comm]
    · have hfun : (fun i : Fin 2 ↦ normAbs u (pullbackForms K E L u i ⬝ᵥ ![ξ, 1])) =
          ![normAbs u ξ, 1] := by
        ext i; fin_cases i <;> simp [pullbackForms_def, hu, L, hwW, dotProduct, Fin.sum_univ_two]
      rw [hfun, hciSup, max_comm]

end GlobalApprox

end TauCeti

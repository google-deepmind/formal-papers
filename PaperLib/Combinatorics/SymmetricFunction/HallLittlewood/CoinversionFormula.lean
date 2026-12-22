/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.PieriRule
public import PaperLib.Combinatorics.SymmetricFunction.HookContent

import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.SuperFillings
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# The HHL ($q = 0$) Coinversion Formula for Hall–Littlewood Polynomials

Establishes the Haglund–Haiman–Loehr ($q = 0$) combinatorial coinversion formulas for the dual
transformed Hall–Littlewood polynomials $\omega H_\mu(X_m; t)$
(`TauCeti.dualTransformedHL_eq_sum_strictCoinv`), the transformed Hall–Littlewood polynomials
$H_\mu(X_m; t)$ (`TauCeti.transformedHL_eq_sum_coinv`), and the modified Hall–Littlewood
polynomials $\widetilde{H}_\mu(X_m; t)$ (`TauCeti.modifiedHL_eq_sum_inv`,
`TauCeti.modifiedHL_eq_pow_mul_transformedHL_inv`), together with the Hall–Littlewood Cauchy
identity (`TauCeti.sum_aeval_transformedHL_mul_hallLittlewoodP`) and the sharp Kostka–Foulkes
degree bound $\deg K_{\lambda,\mu}(t) \le n(\mu)$ (`TauCeti.natDegree_kostkaFoulkes_le_rowWeight`).

## Main declarations

- `TauCeti.sum_aeval_transformedHL_mul_hallLittlewoodP`: Hall–Littlewood Cauchy identity.
- `TauCeti.HLStrictFilling`, `TauCeti.hlStrictCoinv`,
  `TauCeti.dualTransformedHL_eq_sum_strictCoinv`: strict-column formula for $\omega H_\mu(X_m; t)$.
- `TauCeti.HLCoinvFilling`, `TauCeti.hlCoinv`, `TauCeti.hlInv`, `TauCeti.hlCoinv_add_hlInv`,
  `TauCeti.transformedHL_eq_sum_coinv`: weak-column coinversion formula for $H_\mu(X_m; t)$.
- `TauCeti.natDegree_kostkaFoulkes_le_rowWeight`: $\deg K_{\lambda,\mu}(t) \le n(\mu)$.
- `TauCeti.modifiedKostkaFoulkes`, `TauCeti.modifiedHL`,
  `TauCeti.modifiedHL_eq_pow_mul_transformedHL_inv`,
  `TauCeti.modifiedHL_eq_pow_mul_transformedHL_inv_field`, `TauCeti.modifiedHL_eq_sum_inv`:
  modified Kostka–Foulkes and modified Hall–Littlewood polynomials.
-/

public section

open MvPolynomial Finset Equiv
open scoped Polynomial

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition ofRowLensFin rowLen_ofRowLensFin card_ofRowLensFin)

/-! ### Generating series for typed-alphabet fillings -/

section GeneratingSeries

private def monoRowLens {d : ℕ} (μ : d.Partition) : Fin d → ℕ :=
  fun j ↦ (ofPartition μ).rowLen (Fin.rev j)

private theorem monotone_monoRowLens {d : ℕ} (μ : d.Partition) : Monotone (monoRowLens μ) :=
  fun _ _ h ↦ (ofPartition μ).rowLen_anti _ _ (Fin.rev_le_rev.mpr h)

private theorem subsetInv_eq_card {b : ℕ} (S : Finset (Fin b)) :
    subsetInv S = ((univ : Finset (Fin b × Fin b)).filter
      fun p ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card := rfl

private theorem filter_downward_eq_intSet {d : ℕ} {P : Fin d → Prop} [DecidablePred P]
    (hdown : ∀ ⦃i j : Fin d⦄, i ≤ j → P j → P i) :
    univ.filter P = intSet d 0 (univ.filter P).card := by
  let S := univ.filter P
  have hsub : intSet d 0 S.card ⊆ S := fun j hj ↦ by
    by_contra hjS
    have hlt : S ⊆ intSet d 0 j.val := fun i hi ↦ mem_intSet.mpr ⟨Nat.zero_le _, by
      by_contra hge; push Not at hge
      exact hjS (mem_filter.mpr
        ⟨mem_univ _, hdown (Fin.le_def.mpr hge) (mem_filter.mp hi).2⟩)⟩
    have hc := card_le_card hlt
    rw [card_intSet (Nat.zero_le _) j.isLt.le, Nat.sub_zero] at hc
    have := (mem_intSet.mp hj).2; omega
  have hle : S.card ≤ d := (card_le_univ S).trans_eq (Fintype.card_fin d)
  exact (eq_of_subset_of_card_le hsub (by rw [card_intSet (Nat.zero_le _) hle, Nat.sub_zero])).symm

private theorem eq_of_monotone_of_card_gt_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ c : ℕ, (univ.filter fun j : Fin d ↦ c < f j).card =
      (univ.filter fun j : Fin d ↦ c < g j).card) : f = g := by
  have hfilt (c : ℕ) : (univ.filter fun j : Fin d ↦ f j ≤ c) =
      univ.filter fun j : Fin d ↦ g j ≤ c := by
    have hle_eq (u : Fin d → ℕ) (hu : Monotone u) :
        (univ.filter fun j : Fin d ↦ u j ≤ c) =
          intSet d 0 (d - (univ.filter fun j : Fin d ↦ c < u j).card) := by
      rw [filter_downward_eq_intSet (fun _ _ h hle ↦ (hu h).trans hle)]; congr 1
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
        (p := fun j ↦ u j ≤ c)
      simp only [not_le, card_univ, Fintype.card_fin] at this; omega
    rw [hle_eq f hf, hle_eq g hg, hcard c]
  funext j; apply le_antisymm
  · have hj : j ∈ univ.filter fun i : Fin d ↦ g i ≤ g j :=
      mem_filter.mpr ⟨mem_univ j, le_rfl⟩
    rw [← hfilt (g j)] at hj; exact (mem_filter.mp hj).2
  · have hj : j ∈ univ.filter fun i : Fin d ↦ f i ≤ f j :=
      mem_filter.mpr ⟨mem_univ j, le_rfl⟩
    rw [hfilt (f j)] at hj; exact (mem_filter.mp hj).2

private theorem card_filter_rev_rowLen_gt {d : ℕ} {D : YoungDiagram} (hD : D.colLen 0 ≤ d)
    (c : ℕ) : (univ.filter fun j : Fin d ↦ c < D.rowLen (Fin.rev j)).card = D.colLen c := by
  have hcol : D.colLen c ≤ d := (D.colLen_anti 0 c (Nat.zero_le _)).trans hD
  refine (card_bij (t := range (D.colLen c)) (fun j _ ↦ (Fin.rev j : ℕ))
    (fun j hj ↦ mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (mem_filter.mp hj).2)))
    (fun _ _ _ _ e ↦ Fin.rev_injective (Fin.ext e))
    (fun i hi ↦ ⟨Fin.rev ⟨i, (mem_range.mp hi).trans_le hcol⟩,
      mem_filter.mpr ⟨mem_univ _, by
        rw [Fin.rev_rev]; exact YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hi))⟩,
      by rw [Fin.rev_rev]⟩)).trans (card_range _)

private theorem superPoly_peel_strict_last {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N d : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (x : S) (μ : d.Partition)
    [∀ r : ℕ, DecidablePred fun ν : (d - r).Partition ↦
      (ofPartition μ).IsVerticalStrip (ofPartition ν)] :
    superPoly (Fin.snoc (α := fun _ ↦ Bool) α true) (Fin.snoc (α := fun _ ↦ S) w x)
        (monoRowLens μ) =
      ∑ r ∈ range (d + 1), x ^ r *
        ∑ ν : (d - r).Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
          algebraMap ℤ[X] S (hlPieriCoeff (ofPartition μ) (ofPartition ν) Polynomial.X) *
            superPoly α w (monoRowLens ν) := by
  classical
  let D := ofPartition μ
  let α' : Fin (N + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) α true
  let w' : Fin (N + 1) → S := Fin.snoc (α := fun _ ↦ S) w x
  let h : Fin d → ℕ := monoRowLens μ
  have hmono : Monotone h := monotone_monoRowLens μ
  have hμd : D.colLen 0 ≤ d := by
    rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.card_parts_le
  have h_card_gt (k : ℕ) : (univ.filter fun j : Fin d ↦ k < h j).card = D.colLen k :=
    card_filter_rev_rowLen_gt hμd k
  have hα'_lt {v : Fin (N + 1)} (hv : (v : ℕ) < N) : α' v = α ⟨v, hv⟩ :=
    (congrArg α' (Fin.ext rfl : v = (⟨v, hv⟩ : Fin N).castSucc)).trans
      (Fin.snoc_castSucc _ _ _)
  have hw'_lt {v : Fin (N + 1)} (hv : (v : ℕ) < N) : w' v = w ⟨v, hv⟩ :=
    (congrArg w' (Fin.ext rfl : v = (⟨v, hv⟩ : Fin N).castSucc)).trans
      (Fin.snoc_castSucc _ _ _)
  have hrel_last_false (v : Fin (N + 1)) : ¬ superRel α' (Fin.last N) v := by
    rw [superRel_def, show α' (Fin.last N) = true from Fin.snoc_last _ _, Fin.val_last,
      ite_eq_left rfl]; have := v.isLt; omega
  have hrel_to_last {v : Fin (N + 1)} (hv : (v : ℕ) < N) : superRel α' v (Fin.last N) := by
    rw [superRel_def, Fin.val_last]; split_ifs <;> omega
  have hcol_lt {c : ℕ} (f : SuperCol α' c) (r : Fin c) (hr : r.val + 1 < c) :
      (f.val r : ℕ) < N := by
    by_contra hge; push Not at hge
    have heq : f.val r = Fin.last N := Fin.ext (by have := (f.val r).isLt; simp; omega)
    have hrel := f.property (show r < ⟨r.val + 1, hr⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    rw [heq] at hrel; exact hrel_last_false _ hrel
  let posSet : Finset (Fin d) := univ.filter fun j ↦ 0 < h j
  let topSet (f : SuperFilling α' h) : Finset (Fin d) :=
    univ.filter fun j ↦ ∃ hj : 0 < h j, (f j).val ⟨h j - 1, by omega⟩ = Fin.last N
  let decH (T : Finset (Fin d)) : Fin d → ℕ := fun j ↦ if j ∈ T then h j - 1 else h j
  have hdecH_le (T : Finset (Fin d)) (j : Fin d) : decH T j ≤ h j := by
    dsimp [decH]; split_ifs <;> omega
  let invT (T : Finset (Fin d)) : ℕ :=
    (univ.filter fun p : Fin d × Fin d ↦
      p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ T ∧ p.2 ∈ T).card
  have hstep1 : superPoly α' w' h = ∑ T ∈ posSet.powerset,
      x ^ T.card * algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ invT T) *
        superPoly α w (decH T) := by
    rw [superPoly_def, ← sum_fiberwise_of_maps_to (t := posSet.powerset) (g := topSet)
      (fun f _ ↦ mem_powerset.mpr fun j hj ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩)]
    refine sum_congr rfl fun T hT ↦ ?_
    have hTpos : ∀ j ∈ T, 0 < h j := fun j hj ↦ (mem_filter.mp ((mem_powerset.mp hT) hj)).2
    rw [superPoly_def, mul_sum]
    have hlt_of_f (f : SuperFilling α' h) (hf : topSet f = T) (j : Fin d) (r : Fin (decH T j)) :
        ((f j).val ⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩ : ℕ) < N := by
      have hr : r.val < decH T j := r.isLt
      by_cases hjT : j ∈ T
      · have : decH T j = h j - 1 := ite_eq_left hjT
        exact hcol_lt (f j) ⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩ (by dsimp; omega)
      · have : decH T j = h j := ite_eq_right hjT
        by_cases hlast : r.val + 1 < h j
        · exact hcol_lt (f j) ⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩ (by dsimp; omega)
        · by_contra hge; push Not at hge
          have hreq : (⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩ : Fin (h j)) =
              ⟨h j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hfeq : (f j).val ⟨h j - 1, by omega⟩ = Fin.last N := by
            rw [← hreq]; have := ((f j).val ⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩).isLt
            exact Fin.ext (by simp; omega)
          exact hjT (hf ▸ mem_filter.mpr ⟨mem_univ _, by omega, hfeq⟩)
    let toG (f : SuperFilling α' h) (hf : topSet f = T) : SuperFilling α (decH T) := fun j ↦
      ⟨fun r ↦ ⟨((f j).val ⟨r.val, r.isLt.trans_le (hdecH_le T j)⟩ : ℕ), hlt_of_f f hf j r⟩,
        fun r₁ r₂ hr ↦ by
          have hrel := (f j).property (show (⟨r₁.val, r₁.isLt.trans_le (hdecH_le T j)⟩ : Fin
              (h j)) <
            ⟨r₂.val, r₂.isLt.trans_le (hdecH_le T j)⟩ from Fin.mk_lt_mk.mpr hr)
          rw [superRel_def, hα'_lt (hlt_of_f f hf j r₁)] at hrel; simpa only [superRel_def]⟩
    refine sum_bij (fun f hf ↦ toG f (mem_filter.mp hf).2) (fun _ _ ↦ mem_univ _)
      (fun f₁ h₁ f₂ h₂ e ↦ funext fun j ↦ Subtype.ext <| funext fun r ↦ by
        by_cases hj : j ∈ T ∧ (r : ℕ) = h j - 1
        · have := hTpos j hj.1
          have h1 := (mem_filter.mp ((mem_filter.mp h₁).2.symm ▸ hj.1)).2.2
          have h2 := (mem_filter.mp ((mem_filter.mp h₂).2.symm ▸ hj.1)).2.2
          rw [show r = ⟨h j - 1, by omega⟩ from Fin.ext hj.2, h1, h2]
        · have hr' : (r : ℕ) < decH T j := by
            dsimp only [decH]; split_ifs with hjT
            · have := r.isLt; have : (r : ℕ) ≠ h j - 1 := fun heq ↦ hj ⟨hjT, heq⟩; omega
            · exact r.isLt
          have he : ((toG f₁ (mem_filter.mp h₁).2 j).val ⟨r.val, hr'⟩ : ℕ) =
              ((toG f₂ (mem_filter.mp h₂).2 j).val ⟨r.val, hr'⟩ : ℕ) :=
            congrArg Fin.val (congrFun (congrArg Subtype.val (congrFun e j)) ⟨r.val, hr'⟩)
          exact Fin.ext he)
      (fun g _ ↦ ⟨fun j ↦ ⟨fun r ↦ if hr : (r : ℕ) < decH T j then
              ((g j).val ⟨r.val, hr⟩).castSucc else Fin.last N,
          fun r₁ r₂ hr ↦ by
            have hr1 : (r₁ : ℕ) < decH T j := by
              have h1 := r₁.isLt; have h2 := r₂.isLt; have hlt : r₁.val < r₂.val := hr
              dsimp only [decH]; split_ifs <;> omega
            dsimp only; rw [dite_eq_left hr1]; split_ifs with hr2
            · have hrel := (g j).property (show (⟨r₁.val, hr1⟩ : Fin (decH T j)) <
                ⟨r₂.val, hr2⟩ from Fin.mk_lt_mk.mpr hr)
              rw [superRel_def, Fin.val_castSucc, Fin.val_castSucc, hα'_lt (by simp)]
              simpa only [superRel_def, Fin.val_castSucc, Fin.eta] using hrel
            · exact hrel_to_last (by simp)⟩,
        mem_filter.mpr ⟨mem_univ _, by
          ext j; simp only [topSet, mem_filter, mem_univ, true_and]
          by_cases hjT : j ∈ T
          · refine ⟨fun _ ↦ hjT, fun _ ↦ ⟨hTpos j hjT, ?_⟩⟩
            dsimp only [decH]; rw [dite_eq_right (by rw [ite_eq_left hjT]; omega)]
          · refine ⟨fun ⟨hpos, he⟩ ↦ absurd he ?_, fun h ↦ absurd h hjT⟩
            have hlt : h j - 1 < decH T j := by dsimp only [decH]; rw [ite_eq_right hjT]; omega
            rw [dite_eq_left hlt]; exact Fin.castSucc_ne_last _⟩,
        funext fun j ↦ Subtype.ext <| funext fun r ↦ by
          apply Fin.ext; dsimp only [toG]; rw [dite_eq_left r.isLt]; rfl⟩)
      (fun f hf ↦ ?_)
    have htf : topSet f = T := (mem_filter.mp hf).2
    have htop {j : Fin d} (hj : j ∈ T) :
        (f j).val ⟨h j - 1, by have := hTpos j hj; omega⟩ = Fin.last N :=
      (mem_filter.mp (htf.symm ▸ hj)).2.2
    let g := toG f htf
    have hcoinv : superCoinv f = invT T + superCoinv g := by
      have hpair (j₁ j₂ : Fin d) (hj : j₁ < j₂) :
          superPairCoinv α' (f j₁).val (f j₂).val =
            (if h j₁ = h j₂ ∧ j₁ ∉ T ∧ j₂ ∈ T then 1 else 0) +
              superPairCoinv α (g j₁).val (g j₂).val := by
        have hle : h j₁ ≤ h j₂ := hmono hj.le
        have hrel_iff (a b : Fin (N + 1)) (ha : (a : ℕ) < N) (hb : (b : ℕ) < N) :
            superRel α' a b ↔ superRel α ⟨a, ha⟩ ⟨b, hb⟩ := by
          simp only [superRel_def, hα'_lt ha]
        rw [superPairCoinv_def, superPairCoinv_def, Finset.card_filter, Finset.card_filter,
          min_eq_left hle]
        have hmatch_in (r : ℕ) (hr : r ∈ range (min (decH T j₁) (decH T j₂))) :
            (if ∃ (h1 : r < h j₁) (h2 : r < h j₂),
                superRel α' ((f j₁).val ⟨r, h1⟩) ((f j₂).val ⟨r, h2⟩) ∧
                  ∀ h1' : r + 1 < h j₁,
                    superRel α' ((f j₂).val ⟨r, h2⟩) ((f j₁).val ⟨r + 1, h1'⟩)
              then 1 else 0) =
            (if ∃ (h1 : r < decH T j₁) (h2 : r < decH T j₂),
                superRel α ((g j₁).val ⟨r, h1⟩) ((g j₂).val ⟨r, h2⟩) ∧
                  ∀ h1' : r + 1 < decH T j₁,
                    superRel α ((g j₂).val ⟨r, h2⟩) ((g j₁).val ⟨r + 1, h1'⟩)
              then 1 else 0) := by
          have hr1d : r < decH T j₁ := (mem_range.mp hr).trans_le (min_le_left _ _)
          have hr2d : r < decH T j₂ := (mem_range.mp hr).trans_le (min_le_right _ _)
          have hr1 : r < h j₁ := hr1d.trans_le (hdecH_le T j₁)
          have hr2 : r < h j₂ := hr2d.trans_le (hdecH_le T j₂)
          refine if_congr ?_ rfl rfl; simp only [hr1, hr2, hr1d, hr2d, exists_true_left]
          refine and_congr (hrel_iff _ _ (hlt_of_f f htf j₁ ⟨r, hr1d⟩)
            (hlt_of_f f htf j₂ ⟨r, hr2d⟩)) ⟨fun hall h1' ↦ (hrel_iff _ _
              (hlt_of_f f htf j₂ ⟨r, hr2d⟩)
              (hlt_of_f f htf j₁ ⟨r + 1, h1'⟩)).mp (hall _),
            fun hall h1' ↦ ?_⟩
          by_cases h1d : r + 1 < decH T j₁
          · exact (hrel_iff _ _ (hlt_of_f f htf j₂ ⟨r, hr2d⟩)
              (hlt_of_f f htf j₁ ⟨r + 1, h1d⟩)).mpr (hall h1d)
          · have hj1T : j₁ ∈ T := by
              by_contra hnt; have hd : decH T j₁ = h j₁ := ite_eq_right hnt; omega
            have hd : decH T j₁ = h j₁ - 1 := ite_eq_left hj1T
            have hreq : (⟨r + 1, h1'⟩ : Fin (h j₁)) = ⟨h j₁ - 1, by omega⟩ :=
              Fin.ext (show r + 1 = h j₁ - 1 by omega)
            rw [hreq, htop hj1T]; exact hrel_to_last (hlt_of_f f htf j₂ ⟨r, hr2d⟩)
        by_cases hmin : min (decH T j₁) (decH T j₂) = h j₁
        · have hno : ¬ (h j₁ = h j₂ ∧ j₁ ∉ T ∧ j₂ ∈ T) := by
            rintro ⟨_, _, hj2T⟩; have := hTpos j₂ hj2T
            have : decH T j₂ = h j₂ - 1 := ite_eq_left hj2T; omega
          rw [ite_eq_right hno, zero_add]; exact sum_congr (congrArg range hmin.symm) hmatch_in
        · have hpos1 : 0 < h j₁ := by
            by_contra h0; have := hdecH_le T j₁; have := hdecH_le T j₂
            dsimp [decH] at hmin; split_ifs at hmin <;> omega
          have hmin_eq : min (decH T j₁) (decH T j₂) = h j₁ - 1 := by
            dsimp [decH] at hmin ⊢; split_ifs at hmin ⊢ <;> omega
          rw [show range (h j₁) = insert (h j₁ - 1) (range (h j₁ - 1)) from by
              rw [← range_add_one, Nat.sub_add_cancel hpos1], sum_insert notMem_range_self]
          congr 1
          · have h1 : h j₁ - 1 < h j₁ := by omega
            have h2 : h j₁ - 1 < h j₂ := by omega
            have htop_iff : (∃ (h1' : h j₁ - 1 < h j₁) (h2' : h j₁ - 1 < h j₂),
                  superRel α' ((f j₁).val ⟨h j₁ - 1, h1'⟩)
                      ((f j₂).val ⟨h j₁ - 1, h2'⟩) ∧
                    ∀ h1'' : h j₁ - 1 + 1 < h j₁,
                      superRel α' ((f j₂).val ⟨h j₁ - 1, h2'⟩)
                        ((f j₁).val ⟨h j₁ - 1 + 1, h1''⟩)) ↔
                superRel α' ((f j₁).val ⟨h j₁ - 1, h1⟩) ((f j₂).val ⟨h j₁ - 1, h2⟩) :=
              ⟨fun ⟨_, _, hr, _⟩ ↦ hr, fun hr ↦ ⟨h1, h2, hr, fun h1'' ↦ by omega⟩⟩
            rw [if_congr htop_iff rfl rfl]
            by_cases hj1T : j₁ ∈ T
            · rw [htop hj1T, ite_eq_right (hrel_last_false _), ite_eq_right (by tauto)]
            · have hj2T : j₂ ∈ T := by
                by_contra hnt; have : decH T j₁ = h j₁ := ite_eq_right hj1T
                have : decH T j₂ = h j₂ := ite_eq_right hnt; omega
              have heqh : h j₁ = h j₂ := by
                have : decH T j₁ = h j₁ := ite_eq_right hj1T
                have : decH T j₂ = h j₂ - 1 := ite_eq_left hj2T; omega
              have h2f : (f j₂).val ⟨h j₁ - 1, h2⟩ = Fin.last N := by
                have hreq : (⟨h j₁ - 1, h2⟩ : Fin (h j₂)) = ⟨h j₂ - 1, by omega⟩ :=
                  Fin.ext (show h j₁ - 1 = h j₂ - 1 by omega)
                rw [hreq, htop hj2T]
              have hlt1 : ((f j₁).val ⟨h j₁ - 1, h1⟩ : ℕ) < N :=
                hlt_of_f f htf j₁ ⟨h j₁ - 1, by dsimp [decH]; rw [ite_eq_right hj1T]; omega⟩
              rw [h2f, ite_eq_left (hrel_to_last hlt1), ite_eq_left ⟨heqh, hj1T, hj2T⟩]
          · exact sum_congr (congrArg range hmin_eq.symm) hmatch_in
      rw [superCoinv_def, superCoinv_def]; dsimp only [invT]
      rw [Finset.card_filter, Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun j₁ _ ↦ ?_; rw [← sum_add_distrib]
      refine sum_congr rfl fun j₂ _ ↦ ?_
      by_cases hj : j₁ < j₂
      · simp only [hj, true_and, ↓reduceIte]; exact hpair j₁ j₂ hj
      · simp only [hj, false_and, ↓reduceIte, zero_add]
    have hmon : (∏ j : Fin d, ∏ r : Fin (h j), w' ((f j).val r)) =
        x ^ T.card * ∏ j : Fin d, ∏ r : Fin (decH T j), w ((g j).val r) := by
      have hprod_cast {n₁ n₂ : ℕ} (e : n₁ = n₂) (u : Fin n₂ → S) :
          (∏ r : Fin n₁, u (r.cast e)) = ∏ r : Fin n₂, u r := by subst e; rfl
      have hcol (j : Fin d) : (∏ r : Fin (h j), w' ((f j).val r)) =
          (if j ∈ T then x else 1) * ∏ r : Fin (decH T j), w ((g j).val r) := by
        by_cases hjT : j ∈ T
        · have hpos := hTpos j hjT
          have heq : decH T j + 1 = h j := by dsimp [decH]; rw [ite_eq_left hjT]; omega
          rw [ite_eq_left hjT, ← hprod_cast heq (fun r ↦ w' ((f j).val r)),
            Fin.prod_univ_castSucc, mul_comm]
          congr 1
          · have hlast : (Fin.last (decH T j)).cast heq = ⟨h j - 1, by omega⟩ :=
              Fin.ext (show decH T j = h j - 1 from ite_eq_left hjT)
            rw [hlast, htop hjT, show w' (Fin.last N) = x from Fin.snoc_last _ _]
          · exact prod_congr rfl fun r _ ↦ hw'_lt (hlt_of_f f htf j r)
        · rw [ite_eq_right hjT, one_mul,
            ← hprod_cast (ite_eq_right hjT) (fun r ↦ w' ((f j).val r))]
          exact prod_congr rfl fun r _ ↦ hw'_lt (hlt_of_f f htf j r)
      simp_rw [hcol, prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const,
        filter_mem_eq_inter, univ_inter]
    rw [hcoinv, hmon, pow_add, map_mul]; ring
  rw [hstep1]
  let M : ℕ := D.rowLen 0
  let B (c : Fin M) : Finset (Fin d) := univ.filter fun j ↦ h j = c.val + 1
  let cnt (T : Finset (Fin d)) (c : Fin M) : ℕ := (T ∩ B c).card
  have hB_card (c : Fin M) : (B c).card = D.colLen c.val - D.colLen (c.val + 1) := by
    have hdisj : Disjoint (B c) (univ.filter fun j : Fin d ↦ c.val + 1 < h j) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : B c ∪ (univ.filter fun j : Fin d ↦ c.val + 1 < h j) =
        univ.filter fun j : Fin d ↦ c.val < h j := by
      ext j; simp only [B, mem_union, mem_filter, mem_univ, true_and]; omega
    have hadd := card_union_of_disjoint hdisj; rw [hunion, h_card_gt, h_card_gt] at hadd; omega
  have hB_disj : Pairwise fun c₁ c₂ : Fin M ↦ Disjoint (B c₁) (B c₂) :=
    fun c₁ c₂ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Fin.ext (by omega))
  have hB_union : univ.biUnion B = posSet := by
    ext j; simp only [B, posSet, mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨c, hc⟩ ↦ by omega, fun hpos ↦ ?_⟩
    have : h j ≤ M := D.rowLen_anti 0 (Fin.rev j) (Nat.zero_le _)
    exact ⟨⟨h j - 1, by omega⟩, by dsimp; omega⟩
  let Aset : Finset (Fin M → ℕ) := Fintype.piFinset fun c : Fin M ↦ range ((B c).card + 1)
  have hA_le {a : Fin M → ℕ} (ha : a ∈ Aset) (c : Fin M) : a c ≤ (B c).card :=
    Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp ha c))
  have hdiag_anti (a : Fin M → ℕ) :
      Antitone fun c : Fin M ↦ D.colLen c.val - min (a c) (B c).card := fun c₁ c₂ hc ↦ by
    dsimp only; have hBc := hB_card c₁
    by_cases he : c₁ = c₂
    · subst he; exact le_rfl
    · have hle : c₁.val + 1 ≤ c₂.val :=
        Nat.succ_le_of_lt (lt_of_le_of_ne hc (Fin.val_ne_of_ne he))
      have := D.colLen_anti c₁.val (c₁.val + 1) (Nat.le_succ _)
      have := D.colLen_anti (c₁.val + 1) c₂.val hle
      have : min (a c₁) (B c₁).card ≤ (B c₁).card := min_le_right _ _
      have : D.colLen c₂.val - min (a c₂) (B c₂).card ≤ D.colLen c₂.val := Nat.sub_le _ _
      omega
  let diagOf (a : Fin M → ℕ) : YoungDiagram :=
    (ofRowLensFin (fun c : Fin M ↦ D.colLen c.val - min (a c) (B c).card) (hdiag_anti a)).transpose
  have hdiag_colLen {a : Fin M → ℕ} (ha : a ∈ Aset) (c : ℕ) :
      (diagOf a).colLen c = if hc : c < M then D.colLen c - a ⟨c, hc⟩ else 0 := by
    dsimp only [diagOf]; rw [YoungDiagram.colLen_transpose]
    by_cases hc : c < M
    · rw [dite_eq_left hc, rowLen_ofRowLensFin _ _ ⟨c, hc⟩, min_eq_left (hA_le ha ⟨c, hc⟩)]
    · rw [dite_eq_right hc]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hc)
  have hdiag_vs {a : Fin M → ℕ} (ha : a ∈ Aset) : D.IsVerticalStrip (diagOf a) := by
    rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.interlacedBy_iff]
    intro c; simp only [YoungDiagram.rowLen_transpose, hdiag_colLen ha]
    split_ifs with hc
    · have := hA_le ha ⟨c, hc⟩; have h2 := hB_card ⟨c, hc⟩; dsimp at h2
      have := D.colLen_anti c (c + 1) (Nat.le_succ c); omega
    · have := colLen_eq_zero_of_rowLen_le (μ := D) (c := c) (not_lt.mp hc)
      have := colLen_eq_zero_of_rowLen_le (μ := D) (c := c + 1) (by omega); omega
  have hdiag_card {a : Fin M → ℕ} (ha : a ∈ Aset) :
      (diagOf a).card + ∑ c : Fin M, a c = d := by
    have hμcard : d = ∑ c : Fin M, D.colLen c.val := by
      rw [← card_ofPartition μ, ← YoungDiagram.card_transpose,
        D.transpose.card_eq_sum_range_rowLen (by rw [YoungDiagram.colLen_transpose]),
        ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun c _ ↦ D.rowLen_transpose c.val
    rw [hμcard]; dsimp only [diagOf]; rw [YoungDiagram.card_transpose, card_ofRowLensFin,
      ← sum_add_distrib]
    exact sum_congr rfl fun c _ ↦ by
      rw [min_eq_left (hA_le ha c)]
      exact Nat.sub_add_cancel ((hA_le ha c).trans (by rw [hB_card c]; exact Nat.sub_le _ _))
  have hgroup : ∑ T ∈ posSet.powerset,
        x ^ T.card * algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ invT T) *
          superPoly α w (decH T) =
      ∑ a ∈ Aset, x ^ (∑ c : Fin M, a c) *
        algebraMap ℤ[X] S (hlPieriCoeff D (diagOf a) Polynomial.X) *
          superPoly α w (fun j : Fin d ↦ (diagOf a).rowLen (Fin.rev j)) := by
    rw [← sum_fiberwise_of_maps_to (t := Aset) (g := cnt)
      (fun T _ ↦ Fintype.mem_piFinset.mpr fun c ↦
        mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_right)))]
    refine sum_congr rfl fun a ha ↦ ?_
    have hsorted (T : Finset (Fin d)) (hT : T ∈ posSet.powerset) (hTa : cnt T = a) :
        superPoly α w (decH T) =
          superPoly α w (fun j : Fin d ↦ (diagOf a).rowLen (Fin.rev j)) := by
      have hTpos : ∀ j ∈ T, 0 < h j := fun j hj ↦ (mem_filter.mp ((mem_powerset.mp hT) hj)).2
      rw [superPoly_sort_step_mono α w h T hmono hTpos]; congr 1
      let lhs : Fin d → ℕ := fun j ↦
        let L := (univ.filter fun l : Fin d ↦ h l < h j).card
        let m := (T.filter fun l : Fin d ↦ h l = h j).card
        if h j = 0 then 0 else if (j : ℕ) < L + m then h j - 1 else h j
      have hlhs_mono : Monotone lhs := fun j₁ j₂ hj ↦ by
        dsimp only [lhs]; have hle := hmono hj
        by_cases heq : h j₁ = h j₂
        · simp only [heq]; have := Fin.le_def.mp hj; split_ifs <;> omega
        · split_ifs <;> omega
      refine eq_of_monotone_of_card_gt_eq hlhs_mono
        (fun _ _ hij ↦ (diagOf a).rowLen_anti _ _ (Fin.rev_le_rev.mpr hij)) fun c ↦ ?_
      have hTcard_eq (c' : Fin M) : (T.filter fun l : Fin d ↦ h l = c'.val + 1).card = a c' := by
        rw [← congrFun hTa c']; dsimp only [cnt]; congr 1; ext l; simp [B]
      have hDle : (diagOf a).colLen 0 ≤ d :=
        (YoungDiagram.colLen_le_of_le (hdiag_vs ha).le 0).trans hμd
      rw [card_filter_rev_rowLen_gt hDle, hdiag_colLen ha]
      by_cases hcM : c < M
      · rw [dite_eq_left hcM]
        let Lc := (univ.filter fun l : Fin d ↦ h l < c + 1).card
        have hLc_eq : Lc = d - D.colLen c := by
          have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
            (p := fun l ↦ h l < c + 1)
          simp only [not_lt, Nat.succ_le_iff, card_univ, Fintype.card_fin, h_card_gt] at this
          omega
        have hlt_int : (univ.filter fun l : Fin d ↦ h l < c + 1) = intSet d 0 Lc :=
          filter_downward_eq_intSet (fun _ _ hij hlt ↦ (hmono hij).trans_lt hlt)
        have hle_card :
            (univ.filter fun l : Fin d ↦ h l < c + 2).card = Lc + (B ⟨c, hcM⟩).card := by
          have hdisj : Disjoint (univ.filter fun l : Fin d ↦ h l < c + 1) (B ⟨c, hcM⟩) :=
            disjoint_filter.mpr fun _ _ h1 h2 ↦ by dsimp at h2; omega
          have hunion : (univ.filter fun l : Fin d ↦ h l < c + 1) ∪ B ⟨c, hcM⟩ =
              univ.filter fun l : Fin d ↦ h l < c + 2 := by
            ext l; simp only [B, mem_union, mem_filter, mem_univ, true_and]; omega
          rw [← hunion, card_union_of_disjoint hdisj]
        have hle_int : (univ.filter fun l : Fin d ↦ h l < c + 2) =
            intSet d 0 (Lc + (B ⟨c, hcM⟩).card) := by
          rw [← hle_card]
          exact filter_downward_eq_intSet (fun _ _ hij hlt ↦ (hmono hij).trans_lt hlt)
        have hB_int : B ⟨c, hcM⟩ = intSet d Lc (Lc + (B ⟨c, hcM⟩).card) := by
          ext j; have h1 := Finset.ext_iff.mp hlt_int j; have h2 := Finset.ext_iff.mp hle_int j
          simp only [B, mem_filter, mem_univ, true_and, mem_intSet] at h1 h2 ⊢; omega
        have hsplit : (univ.filter fun j : Fin d ↦ c < lhs j) =
            (univ.filter fun j : Fin d ↦ c + 1 < h j) ∪
              intSet d (Lc + a ⟨c, hcM⟩) (Lc + (B ⟨c, hcM⟩).card) := by
          ext j; simp only [lhs, mem_filter, mem_univ, true_and, mem_union, mem_intSet]
          constructor
          · intro hlt; by_cases hgt : c + 1 < h j
            · exact Or.inl hgt
            · have heq : h j = c + 1 := by split_ifs at hlt <;> omega
              have hjB : j ∈ B ⟨c, hcM⟩ := mem_filter.mpr ⟨mem_univ _, heq⟩
              have hjI := mem_intSet.mp (hB_int ▸ hjB)
              rw [heq, hTcard_eq ⟨c, hcM⟩] at hlt
              exact Or.inr ⟨by by_contra hlt'; push Not at hlt'; rw [ite_eq_right (by omega),
                ite_eq_left hlt'] at hlt; omega, hjI.2⟩
          · rintro (hgt | ⟨h1, h2⟩)
            · split_ifs <;> omega
            · have hjB : j ∈ B ⟨c, hcM⟩ := hB_int.symm ▸ mem_intSet.mpr ⟨by omega, h2⟩
              have heq : h j = c + 1 := (mem_filter.mp hjB).2
              rw [heq, hTcard_eq ⟨c, hcM⟩, ite_eq_right (by omega),
                ite_eq_right (not_lt.mpr h1)]; omega
        have hdisj : Disjoint (univ.filter fun j : Fin d ↦ c + 1 < h j)
            (intSet d (Lc + a ⟨c, hcM⟩) (Lc + (B ⟨c, hcM⟩).card)) :=
          disjoint_left.mpr fun j h1 h2 ↦ by
            have hjB : j ∈ B ⟨c, hcM⟩ := hB_int.symm ▸ mem_intSet.mpr
              ⟨by have := (mem_intSet.mp h2).1; omega, (mem_intSet.mp h2).2⟩
            have h1' := (mem_filter.mp h1).2; have h2' : h j = c + 1 := (mem_filter.mp hjB).2
            omega
        rw [hsplit, card_union_of_disjoint hdisj, h_card_gt,
          card_intSet (by have := hA_le ha ⟨c, hcM⟩; omega)]
        · rw [hB_card ⟨c, hcM⟩]; dsimp; have := hA_le ha ⟨c, hcM⟩
          have := hB_card ⟨c, hcM⟩; dsimp at this
          have := D.colLen_anti c (c + 1) (Nat.le_succ c); omega
        · rw [hLc_eq, hB_card ⟨c, hcM⟩]; dsimp; have := D.colLen_anti 0 c (Nat.zero_le _)
          have := D.colLen_anti c (c + 1) (Nat.le_succ c); omega
      · rw [dite_eq_right hcM, card_eq_zero, filter_eq_empty_iff]; intro j _; dsimp only [lhs]
        have : h j ≤ M := D.rowLen_anti 0 (Fin.rev j) (Nat.zero_le _); split_ifs <;> omega
    have hT_card (T : Finset (Fin d)) (hT : T ∈ posSet.powerset) (hTa : cnt T = a) :
        T.card = ∑ c : Fin M, a c := by
      have hTu : T = univ.biUnion (fun c : Fin M ↦ T ∩ B c) := by
        rw [← inter_biUnion, hB_union, inter_eq_left.mpr (mem_powerset.mp hT)]
      conv_lhs => rw [hTu]
      rw [card_biUnion fun c₁ _ c₂ _ hne ↦
        (hB_disj hne).mono inter_subset_right inter_subset_right]
      exact sum_congr rfl fun c _ ↦ congrFun hTa c
    have hrewrite : ∑ T ∈ posSet.powerset with cnt T = a,
          x ^ T.card * algebraMap ℤ[X] S ((Polynomial.X : ℤ[X]) ^ invT T) *
            superPoly α w (decH T) =
        x ^ (∑ c : Fin M, a c) *
          algebraMap ℤ[X] S (∑ T ∈ posSet.powerset with cnt T = a,
            (Polynomial.X : ℤ[X]) ^ invT T) *
          superPoly α w (fun j : Fin d ↦ (diagOf a).rowLen (Fin.rev j)) := by
      rw [map_sum, mul_sum, sum_mul]; refine sum_congr rfl fun T hT ↦ ?_
      rw [hT_card T (mem_filter.mp hT).1 (mem_filter.mp hT).2,
        hsorted T (mem_filter.mp hT).1 (mem_filter.mp hT).2]
    rw [hrewrite]; congr 2; congr 1
    let e (c : Fin M) : Fin (B c).card ≃o B c := (B c).orderIsoOfFin rfl
    have hpieri : hlPieriCoeff D (diagOf a) (Polynomial.X : ℤ[X]) =
        ∏ c : Fin M, QAnalogue.qBinom (Polynomial.X : ℤ[X]) (B c).card (a c) := by
      rw [hlPieriCoeff_def, ← Fin.prod_univ_eq_prod_range]; refine prod_congr rfl fun c _ ↦ ?_
      rw [hB_card c, hdiag_colLen ha c.val, dite_eq_left c.isLt]
      have := hA_le ha c; have := hB_card c; simp only [Fin.eta]
      have := D.colLen_anti c.val (c.val + 1) (Nat.le_succ _); congr 1; omega
    rw [hpieri]; simp_rw [← sum_pow_subsetInv_eq_qBinom (Polynomial.X : ℤ[X])]
    rw [prod_univ_sum]
    change (∑ T ∈ posSet.powerset with cnt T = a, (Polynomial.X : ℤ[X]) ^ invT T) =
      ∑ f ∈ Fintype.piFinset
        (fun c : Fin M ↦ (univ : Finset (Fin (B c).card)).powersetCard (a c)),
        ∏ c : Fin M, (Polynomial.X : ℤ[X]) ^ subsetInv (f c)
    have hsub_inj {T₁ T₂ : Finset (Fin d)} (h₁ : T₁ ∈ posSet.powerset)
        (eq : (fun c : Fin M ↦ univ.filter fun i : Fin (B c).card ↦ (e c i).val ∈ T₁) =
          fun c ↦ univ.filter fun i ↦ (e c i).val ∈ T₂) : T₁ ⊆ T₂ := fun j hj ↦ by
      rcases mem_biUnion.mp (hB_union.symm ▸ (mem_powerset.mp h₁) hj) with ⟨c, _, hjc⟩
      have hm : (e c).symm ⟨j, hjc⟩ ∈ univ.filter fun i ↦ (e c i).val ∈ T₁ :=
        mem_filter.mpr ⟨mem_univ _, by simpa using hj⟩
      rw [congrFun eq c] at hm; simpa using (mem_filter.mp hm).2
    refine sum_bij (fun T _ c ↦ univ.filter fun i : Fin (B c).card ↦ (e c i).val ∈ T)
      (fun T hT ↦ Fintype.mem_piFinset.mpr fun c ↦ mem_powersetCard.mpr ⟨subset_univ _, by
        rw [← congrFun (mem_filter.mp hT).2 c]
        exact card_bij (fun i _ ↦ (e c i).val)
          (fun i hi ↦ mem_inter.mpr ⟨(mem_filter.mp hi).2, (e c i).property⟩)
          (fun _ _ _ _ eq ↦ (e c).injective (Subtype.ext eq))
          (fun j hj ↦ ⟨(e c).symm ⟨j, (mem_inter.mp hj).2⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa using (mem_inter.mp hj).1⟩, by simp⟩)⟩)
      (fun T₁ h₁ T₂ h₂ eq ↦ subset_antisymm (hsub_inj (mem_filter.mp h₁).1 eq)
        (hsub_inj (mem_filter.mp h₂).1 eq.symm))
      (fun f hf ↦ ⟨univ.biUnion fun c : Fin M ↦ (f c).image fun i ↦ (e c i).val,
        mem_filter.mpr ⟨mem_powerset.mpr fun j hj ↦ by
          rcases mem_biUnion.mp hj with ⟨c, _, hjc⟩
          rcases mem_image.mp hjc with ⟨i, _, rfl⟩
          exact hB_union ▸ mem_biUnion.mpr ⟨c, mem_univ _, (e c i).property⟩,
          funext fun c ↦ by
            have hinter : (univ.biUnion fun c' : Fin M ↦ (f c').image fun i ↦ (e c' i).val) ∩
                B c = (f c).image fun i ↦ (e c i).val := by
              ext j; simp only [mem_inter, mem_biUnion, mem_univ, true_and, mem_image]
              refine ⟨fun ⟨⟨c', i, hi, heq⟩, hjB⟩ ↦ ?_,
                fun ⟨i, hi, heq⟩ ↦ ⟨⟨c, i, hi, heq⟩, heq ▸ (e c i).property⟩⟩
              have hcc : c' = c := by
                by_contra hne; exact disjoint_left.mp (hB_disj hne) (e c' i).property (heq ▸ hjB)
              subst hcc; exact ⟨i, hi, heq⟩
            dsimp only [cnt]; rw [hinter,
              card_image_of_injective _ fun _ _ eq ↦ (e c).injective (Subtype.ext eq),
              (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf c)).2]⟩,
        funext fun c ↦ by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
          refine ⟨fun ⟨c', i', hi', heq⟩ ↦ ?_, fun hi ↦ ⟨c, i, hi, rfl⟩⟩
          have hcc : c' = c := by
            by_contra hne
            exact disjoint_left.mp (hB_disj hne) (e c' i').property (heq ▸ (e c i).property)
          subst hcc; exact (e c').injective (Subtype.ext heq) ▸ hi'⟩)
      (fun T hT ↦ ?_)
    rw [prod_pow_eq_pow_sum]; congr 1; dsimp only [invT]
    have hpart : (univ.filter fun p : Fin d × Fin d ↦
          p.1 < p.2 ∧ h p.1 = h p.2 ∧ p.1 ∉ T ∧ p.2 ∈ T) =
        univ.biUnion fun c : Fin M ↦ (B c ×ˢ B c).filter
          fun p ↦ p.1 < p.2 ∧ p.1 ∉ T ∧ p.2 ∈ T := by
      ext ⟨j₁, j₂⟩; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, B]
      refine ⟨fun ⟨h12, heq, h1T, h2T⟩ ↦ ?_,
        fun ⟨c, ⟨h1, h2⟩, h12, h1T, h2T⟩ ↦ ⟨h12, by omega, h1T, h2T⟩⟩
      have hpos : 0 < h j₂ := (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hT).1) h2T)).2
      have hleM : h j₂ ≤ M := D.rowLen_anti 0 (Fin.rev j₂) (Nat.zero_le _)
      exact ⟨⟨h j₂ - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, h12, h1T, h2T⟩
    rw [hpart, card_biUnion fun c₁ _ c₂ _ hne ↦ disjoint_left.mpr fun p h1 h2 ↦
      disjoint_left.mp (hB_disj hne) (mem_product.mp (mem_filter.mp h1).1).1
        (mem_product.mp (mem_filter.mp h2).1).1]
    refine sum_congr rfl fun c _ ↦ ?_; rw [subsetInv_eq_card]
    exact (card_bij (fun p _ ↦ ((e c p.1).val, (e c p.2).val))
      (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨(e c p.1).property, (e c p.2).property⟩,
        (e c).strictMono (mem_filter.mp hp).2.1,
        fun h1 ↦ (mem_filter.mp hp).2.2.1 (mem_filter.mpr ⟨mem_univ _, h1⟩),
        (mem_filter.mp (mem_filter.mp hp).2.2.2).2⟩)
      (fun _ _ _ _ eq ↦ Prod.ext ((e c).injective (Subtype.ext (congrArg Prod.fst eq)))
        ((e c).injective (Subtype.ext (congrArg Prod.snd eq))))
      (fun ⟨j₁, j₂⟩ hp ↦ by
        rcases mem_product.mp (mem_filter.mp hp).1 with ⟨h1B, h2B⟩
        rcases (mem_filter.mp hp).2 with ⟨h12, h1T, h2T⟩
        exact ⟨((e c).symm ⟨j₁, h1B⟩, (e c).symm ⟨j₂, h2B⟩),
          mem_filter.mpr ⟨mem_univ _, (e c).symm.lt_iff_lt.mpr h12,
            by simpa using h1T, mem_filter.mpr ⟨mem_univ _, by simpa using h2T⟩⟩,
          Prod.ext (by simp) (by simp)⟩)).symm
  rw [hgroup, show ∑ r ∈ range (d + 1), x ^ r *
      ∑ ν : (d - r).Partition with D.IsVerticalStrip (ofPartition ν),
        algebraMap ℤ[X] S (hlPieriCoeff D (ofPartition ν) Polynomial.X) *
          superPoly α w (monoRowLens ν) =
      ∑ p ∈ (range (d + 1)).sigma (fun r ↦ univ.filter fun ν : (d - r).Partition ↦
          D.IsVerticalStrip (ofPartition ν)),
        x ^ p.1 * algebraMap ℤ[X] S (hlPieriCoeff D (ofPartition p.2) Polynomial.X) *
          superPoly α w (monoRowLens p.2) from by
    rw [sum_sigma]; refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_sum]; exact sum_congr rfl fun ν _ ↦ by ring]
  have hcast_ofPart {n₁ n₂ : ℕ} (e : n₁ = n₂) (E : YoungDiagram) (hE : E.card = n₁) :
      ofPartition (cast (congrArg Nat.Partition (hE.trans e)) (shapePartition E)) = E := by
    subst e; subst hE; exact ofPartition_shapePartition E
  let toPart (a : Fin M → ℕ) (ha : a ∈ Aset) : (d - ∑ c : Fin M, a c).Partition :=
    cast (congrArg Nat.Partition (show (diagOf a).card = d - ∑ c : Fin M, a c by
      have := hdiag_card ha; omega)) (shapePartition (diagOf a))
  have htoPart (a : Fin M → ℕ) (ha : a ∈ Aset) : ofPartition (toPart a ha) = diagOf a :=
    hcast_ofPart rfl (diagOf a) (by have := hdiag_card ha; omega)
  refine sum_bij (fun a ha ↦ Sigma.mk (∑ c : Fin M, a c) (toPart a ha))
    (fun a ha ↦ mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; have := hdiag_card ha; omega),
      mem_filter.mpr ⟨mem_univ _, by rw [htoPart a ha]; exact hdiag_vs ha⟩⟩)
    (fun a₁ h₁ a₂ h₂ eq ↦ by
      have heqD : diagOf a₁ = diagOf a₂ := by
        rw [← htoPart a₁ h₁, ← htoPart a₂ h₂]
        exact congrArg (fun p : (r : ℕ) × (d - r).Partition ↦ ofPartition p.2) eq
      funext c; have hc := congrArg (fun E : YoungDiagram ↦ E.colLen c.val) heqD
      rw [hdiag_colLen h₁ c.val, hdiag_colLen h₂ c.val, dite_eq_left c.isLt, dite_eq_left c.isLt]
          at hc
      simp only [Fin.eta] at hc
      have := hA_le h₁ c; have := hA_le h₂ c; have := hB_card c; omega)
    (fun ⟨r, ν⟩ hp ↦ by
      have hr : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hp).1)
      have hvs : D.IsVerticalStrip (ofPartition ν) := (mem_filter.mp (mem_sigma.mp hp).2).2
      have hint := YoungDiagram.interlacedBy_iff.mp
        (YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose.mp hvs)
      let a : Fin M → ℕ := fun c ↦ D.colLen c.val - (ofPartition ν).colLen c.val
      have ha : a ∈ Aset := Fintype.mem_piFinset.mpr fun c ↦ mem_range.mpr (by
        have h1 := hint c.val; simp only [YoungDiagram.rowLen_transpose] at h1
        have := hB_card c; dsimp only [a]; omega)
      have hDeq : diagOf a = ofPartition ν := by
        ext ⟨i, j⟩; change (i, j) ∈ diagOf a ↔ (i, j) ∈ ofPartition ν
        rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hdiag_colLen ha j]
        by_cases hj : j < M
        · rw [dite_eq_left hj]; have h1 := hint j; simp only [YoungDiagram.rowLen_transpose] at h1
          dsimp only [a]; rw [Nat.sub_sub_self h1.2]
        · rw [dite_eq_right hj]
          have h0 : D.colLen j = 0 := colLen_eq_zero_of_rowLen_le (not_lt.mp hj)
          have hν0 : (ofPartition ν).colLen j = 0 :=
            Nat.eq_zero_of_le_zero ((YoungDiagram.colLen_le_of_le hvs.le j).trans h0.le)
          rw [hν0]
      have hsum : ∑ c : Fin M, a c = r := by
        have := hdiag_card ha; rw [hDeq, card_ofPartition] at this; omega
      refine ⟨a, ha, Sigma.ext hsum ?_⟩
      have hEq (r' : ℕ) (er : ∑ c : Fin M, a c = r') (ξ : (d - r').Partition)
          (hξ : ofPartition (toPart a ha) = ofPartition ξ) :
          (toPart a ha : (d - ∑ c : Fin M, a c).Partition) ≍ ξ := by
        subst er; exact heq_of_eq (YoungDiagram.ofPartition_injective hξ)
      exact hEq r hsum ν ((htoPart a ha).trans hDeq))
    (fun a ha ↦ by
      dsimp only; rw [htoPart a ha]; congr 1
      have hrd : (∑ c : Fin M, a c) + (d - ∑ c : Fin M, a c) = d := by
        have := hdiag_card ha; omega
      have hcast_sp {k₁ k₂ : ℕ} (e : k₁ = k₂) (u : Fin k₂ → ℕ) :
          superPoly α w (fun j : Fin k₁ ↦ u (j.cast e)) = superPoly α w u := by subst e; rfl
      rw [← hcast_sp hrd (fun j : Fin d ↦ (diagOf a).rowLen (Fin.rev j)), superPoly_pad_zero]
      · congr 1; funext j; dsimp only [monoRowLens]; rw [htoPart a ha]
        congr 1; dsimp [Fin.rev]; omega
      · intro j hj
        have hcol : (diagOf a).colLen 0 ≤ d - ∑ c : Fin M, a c := by
          rw [← htoPart a ha, YoungDiagram.colLen_zero_ofPartition]
          exact (toPart a ha).card_parts_le
        exact YoungDiagram.rowLen_eq_zero_iff.mpr (hcol.trans (by dsimp [Fin.rev]; omega)))

private noncomputable def superSeries {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N n : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (v : Fin n → S) : PowerSeries S :=
  PowerSeries.mk fun d ↦ ∑ μ : d.Partition, superPoly α w (monoRowLens μ) *
    aeval v (hallLittlewoodP ℤ[X] n (ofPartition μ) Polynomial.X)

private noncomputable def eSeries {S : Type*} [CommRing S] [Algebra ℤ[X] S] {n : ℕ}
    (v : Fin n → S) (x : S) : PowerSeries S :=
  PowerSeries.mk fun r ↦ x ^ r * aeval v (esymm (Fin n) ℤ[X] r)

private noncomputable def hSeries {S : Type*} [CommRing S] [Algebra ℤ[X] S] {n : ℕ}
    (v : Fin n → S) (x : S) : PowerSeries S :=
  PowerSeries.mk fun r ↦ x ^ r * aeval v (hsymm (Fin n) ℤ[X] r)

private theorem hSeries_mul_eSeries_neg {S : Type*} [CommRing S] [Algebra ℤ[X] S] {n : ℕ}
    (v : Fin n → S) (x : S) : hSeries v x * eSeries v (-x) = 1 := by
  ext d; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [hSeries, eSeries, PowerSeries.coeff_mk]
  have hterm (p : ℕ × ℕ) (hp : p ∈ antidiagonal d) :
      x ^ p.1 * aeval v (hsymm (Fin n) ℤ[X] p.1) *
        ((-x) ^ p.2 * aeval v (esymm (Fin n) ℤ[X] p.2)) =
      x ^ d * aeval v (hsymm (Fin n) ℤ[X] p.1 *
        ((-1 : MvPolynomial (Fin n) ℤ[X]) ^ p.2 * esymm (Fin n) ℤ[X] p.2)) := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, neg_eq_neg_one_mul x, mul_pow,
      ← (mem_antidiagonal.mp hp), pow_add]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← map_sum,
    sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm]
  by_cases hd : d = 0 <;> simp [hd]

private theorem superSeries_snoc_true {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N n : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (x : S) (v : Fin n → S) :
    superSeries (Fin.snoc (α := fun _ ↦ Bool) α true) (Fin.snoc (α := fun _ ↦ S) w x) v =
      eSeries v x * superSeries α w v := by
  classical
  ext d; rw [PowerSeries.coeff_mul, superSeries, PowerSeries.coeff_mk]
  simp only [eSeries, superSeries, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [superPoly_peel_strict_last α w x, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
  simp_rw [mul_sum, sum_mul, Finset.sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  have hcard : (ofPartition ν).card + r = d := by rw [card_ofPartition]; omega
  have hpieri := congrArg (aeval v)
    (esymm_mul_hallLittlewoodP ℤ[X] n (ofPartition ν) r Polynomial.X)
  rw [map_mul, map_sum] at hpieri
  have hEq (k : ℕ) (hk : (ofPartition ν).card + r = k) :
      (∑ μ : ((ofPartition ν).card + r).Partition with
        (ofPartition μ).IsVerticalStrip (ofPartition ν),
        aeval v (hlPieriCoeff (ofPartition μ) (ofPartition ν) (Polynomial.X : ℤ[X]) •
          hallLittlewoodP ℤ[X] n (ofPartition μ) Polynomial.X)) =
      ∑ μ : k.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        algebraMap ℤ[X] S (hlPieriCoeff (ofPartition μ) (ofPartition ν) Polynomial.X) *
          aeval v (hallLittlewoodP ℤ[X] n (ofPartition μ) Polynomial.X) := by
    subst hk; exact sum_congr rfl fun μ _ ↦ by rw [map_smul, Algebra.smul_def]
  rw [hEq d hcard] at hpieri
  rw [show x ^ r * aeval v (esymm (Fin n) ℤ[X] r) * (superPoly α w (monoRowLens ν) *
        aeval v (hallLittlewoodP ℤ[X] n (ofPartition ν) Polynomial.X)) =
      x ^ r * superPoly α w (monoRowLens ν) * (aeval v (esymm (Fin n) ℤ[X] r) *
        aeval v (hallLittlewoodP ℤ[X] n (ofPartition ν) Polynomial.X)) by ring,
    hpieri, mul_sum, Finset.sum_filter]
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases hvs : (ofPartition μ).IsVerticalStrip (ofPartition ν)
  · rw [ite_eq_left hvs, ite_eq_left hvs]; ring
  · rw [ite_eq_right hvs, ite_eq_right hvs]

private theorem superSeries_snoc_false {S : Type*} [CommRing S] [Algebra ℤ[X] S] {N n : ℕ}
    (α : Fin N → Bool) (w : Fin N → S) (x : S) (v : Fin n → S) :
    superSeries (Fin.snoc (α := fun _ ↦ Bool) α false) (Fin.snoc (α := fun _ ↦ S) w x) v =
      hSeries v x * superSeries α w v := by
  let S₁ := superSeries (Fin.snoc (α := fun _ ↦ Bool) α false)
    (Fin.snoc (α := fun _ ↦ S) w x) v
  have hcancel : eSeries v (-x) * S₁ = superSeries α w v := by
    rw [← superSeries_snoc_true]; ext d; simp only [superSeries, PowerSeries.coeff_mk]
    exact sum_congr rfl fun μ _ ↦ by
      rw [superPoly_cancel_top_pair α w x (monotone_monoRowLens μ)]
  calc S₁ = (hSeries v x * eSeries v (-x)) * S₁ := by rw [hSeries_mul_eSeries_neg, one_mul]
    _ = hSeries v x * (eSeries v (-x) * S₁) := mul_assoc _ _ _
    _ = hSeries v x * superSeries α w v := by rw [hcancel]

private theorem superSeries_zero {S : Type*} [CommRing S] [Algebra ℤ[X] S] {n : ℕ}
    (α : Fin 0 → Bool) (w : Fin 0 → S) (v : Fin n → S) : superSeries α w v = 1 := by
  ext d; rw [superSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases d with
  | zero =>
    have hbot (μ : (0 : ℕ).Partition) : ofPartition μ = singleCol 0 := by
      ext ⟨i, j⟩
      rw [Finset.card_eq_zero.mp (card_ofPartition μ), Finset.card_eq_zero.mp (card_singleCol 0)]
    have huniq : (univ : Finset (0 : ℕ).Partition) = {Nat.Partition.indiscrete 0} := by
      ext μ; simp only [mem_univ, mem_singleton, true_iff]
      exact YoungDiagram.ofPartition_injective ((hbot μ).trans (hbot _).symm)
    rw [ite_eq_left rfl, huniq, sum_singleton, hbot, hallLittlewoodP_singleCol, esymm_zero,
      map_one, mul_one, superPoly_zero_cols]
  | succ d' =>
    rw [ite_eq_right (Nat.succ_ne_zero d')]; refine sum_eq_zero fun μ _ ↦ ?_
    have hpos : 0 < monoRowLens μ (Fin.last d') := by
      dsimp only [monoRowLens]; rw [Fin.rev_last]; simp only [Fin.val_zero]; by_contra h0
      have hcards : (ofPartition μ).cells = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun ⟨i, j⟩ hij ↦ by
          have := YoungDiagram.mem_iff_lt_rowLen.mp hij
          have := (ofPartition μ).rowLen_anti 0 i (Nat.zero_le _); omega
      have hcard0 : (ofPartition μ).cells.card = d' + 1 := card_ofPartition μ
      rw [hcards, card_empty] at hcard0; omega
    have : IsEmpty (SuperFilling α (monoRowLens μ)) :=
      ⟨fun f ↦ Fin.elim0 ((f (Fin.last d')).val ⟨0, hpos⟩)⟩
    rw [superPoly_def, Fintype.sum_empty, zero_mul]

private theorem superSeries_const_eq_prod {S : Type*} [CommRing S] [Algebra ℤ[X] S] {m n : ℕ}
    (b : Bool) (g : S → PowerSeries S) (u : Fin m → S) (v : Fin n → S)
    (hstep : ∀ {k : ℕ} (w : Fin k → S) (x : S),
      superSeries (Fin.snoc (α := fun _ ↦ Bool) (fun _ ↦ b) b)
        (Fin.snoc (α := fun _ ↦ S) w x) v = g x * superSeries (fun _ ↦ b) w v) :
    superSeries (fun _ : Fin m ↦ b) u v = ∏ i : Fin m, g (u i) := by
  induction m with
  | zero => rw [superSeries_zero, Fintype.prod_empty]
  | succ m ih =>
    have hα : (fun _ : Fin (m + 1) ↦ b) =
        Fin.snoc (α := fun _ ↦ Bool) (fun _ : Fin m ↦ b) b := by
      funext i; cases i using Fin.lastCases <;> simp
    conv_lhs => rw [hα, ← Fin.snoc_init_self u]
    rw [hstep, ih, Fin.prod_univ_castSucc, mul_comm]; rfl

private theorem superSeries_const_true {S : Type*} [CommRing S] [Algebra ℤ[X] S] {m n : ℕ}
    (u : Fin m → S) (v : Fin n → S) :
    superSeries (fun _ : Fin m ↦ true) u v = PowerSeries.mk fun d ↦
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (esymm (Fin m × Fin n) ℤ[X] d) := by
  have he_prod (x : S) : eSeries v x =
      ∏ j : Fin n, (1 + PowerSeries.C (x * v j) * PowerSeries.X) := by
    have h := congrArg (PowerSeries.map (aeval (fun j : Fin n ↦ x * v j) :
      MvPolynomial (Fin n) ℤ[X] →ₐ[ℤ[X]] S).toRingHom)
      (mk_esymm_eq_prod_one_add_X (σ := Fin n) ℤ[X])
    rw [map_prod] at h
    refine (PowerSeries.ext fun r ↦ ?_).trans h |>.trans (prod_congr rfl fun j _ ↦ ?_)
    · simp only [eSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, esymm, map_sum, map_prod]
      rw [mul_sum]; refine sum_congr rfl fun s hs ↦ ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]
    · simp [PowerSeries.map_C, PowerSeries.map_X]
  rw [superSeries_const_eq_prod true (eSeries v) u v (fun w x ↦ superSeries_snoc_true _ w x v)]
  simp_rw [he_prod]; rw [← Fintype.prod_prod_type (f := fun p : Fin m × Fin n ↦
    1 + PowerSeries.C (u p.1 * v p.2) * PowerSeries.X)]
  have h := congrArg (PowerSeries.map (aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) :
    MvPolynomial (Fin m × Fin n) ℤ[X] →ₐ[ℤ[X]] S).toRingHom)
    (mk_esymm_eq_prod_one_add_X (σ := Fin m × Fin n) ℤ[X])
  rw [map_prod] at h
  refine (prod_congr rfl fun p _ ↦ ?_).trans h.symm |>.trans (PowerSeries.ext fun d ↦ by simp)
  simp [PowerSeries.map_C, PowerSeries.map_X]

private theorem superSeries_const_false {S : Type*} [CommRing S] [Algebra ℤ[X] S] {m n : ℕ}
    (u : Fin m → S) (v : Fin n → S) :
    superSeries (fun _ : Fin m ↦ false) u v = PowerSeries.mk fun d ↦
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (hsymm (Fin m × Fin n) ℤ[X] d) := by
  have hh_prod (x : S) : hSeries v x = ∏ j : Fin n, PowerSeries.mk fun k ↦ (x * v j) ^ k := by
    rw [← mk_aeval_hsymm_eq_prod_mk_pow (R := ℤ[X]) (fun j : Fin n ↦ x * v j)]
    ext r; simp only [hSeries, PowerSeries.coeff_mk, hsymm_eq_sum_piAntidiag, map_sum, map_prod,
      map_pow, aeval_X]
    rw [mul_sum]; refine sum_congr rfl fun γ hγ ↦ ?_
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hγ).1]
  rw [superSeries_const_eq_prod false (hSeries v) u v (fun w x ↦ superSeries_snoc_false _ w x v)]
  simp_rw [hh_prod]; rw [← Fintype.prod_prod_type (f := fun p : Fin m × Fin n ↦
    PowerSeries.mk fun k ↦ (u p.1 * v p.2) ^ k)]
  exact (mk_aeval_hsymm_eq_prod_mk_pow (R := ℤ[X])
    (fun p : Fin m × Fin n ↦ u p.1 * v p.2)).symm

end GeneratingSeries

/-! ### Hall–Littlewood Cauchy identity and HHL ($q = 0$) coinversion formulas -/

section CoinversionFormulas

/-- Partition-indexed expansion of `transformedHL R m (ofPartition μ) t`. -/
theorem transformedHL_ofPartition (R : Type*) [CommRing R] {d : ℕ} (m : ℕ) (μ : d.Partition)
    (t : R) : transformedHL R m (ofPartition μ) t = ∑ lam : d.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        schurPoly (Fin m) R lam := by
  suffices ∀ (D : YoungDiagram) (_ : D.card = d) (ξ : d.Partition), ofPartition ξ = D →
      transformedHL R m D t = ∑ lam : d.Partition, Polynomial.eval₂ (Int.castRingHom R) t
        (kostkaFoulkes lam ξ) • schurPoly (Fin m) R lam from
    this (ofPartition μ) (card_ofPartition μ) μ rfl
  rintro D rfl ξ hξ; rw [transformedHL_def,
    YoungDiagram.ofPartition_injective ((ofPartition_shapePartition D).trans hξ.symm)]

/-- **Hall–Littlewood Cauchy identity**: for any commutative `R`-algebra `S`, families
`u : Fin m → S` and `v : Fin n → S`, degree `d : ℕ`, and parameter `t : R`,
`∑_{μ ⊢ d} H_μ(u; t) · P_μ(v; t) = h_d(u_i v_j)`. -/
theorem sum_aeval_transformedHL_mul_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) (t : R) :
    ∑ μ : d.Partition, aeval u (transformedHL R m (ofPartition μ) t) *
        aeval v (hallLittlewoodP R n (ofPartition μ) t) =
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (hsymm (Fin m × Fin n) R d) := by
  simp_rw [transformedHL_ofPartition, map_sum, map_smul, sum_mul]; rw [sum_comm]
  have hinner (lam : d.Partition) : ∑ μ : d.Partition,
      (Polynomial.eval₂ (Int.castRingHom R) t (kostkaFoulkes lam μ) •
        aeval u (schurPoly (Fin m) R lam)) *
        aeval v (hallLittlewoodP R n (ofPartition μ) t) =
      aeval u (schurPoly (Fin m) R lam) * aeval v (schurPoly (Fin n) R lam) := by
    rw [schurPoly_eq_sum_kostkaFoulkes_smul_hallLittlewoodP R n lam t, map_sum, mul_sum]
    exact sum_congr rfl fun μ _ ↦ by rw [map_smul, Algebra.smul_def, Algebra.smul_def]; ring
  simp_rw [hinner]; exact sum_aeval_schurPoly_mul_aeval_schurPoly u v d

private theorem superPoly_eq_of_cauchy {m d : ℕ} (α : Fin m → Bool)
    (F : d.Partition → MvPolynomial (Fin m) ℤ[X])
    (hcauchy : ∀ (S : Type) [CommRing S] [Algebra ℤ[X] S] (u : Fin m → S) (v : Fin d → S),
      ∑ μ : d.Partition, superPoly α u (monoRowLens μ) *
          aeval v (hallLittlewoodP ℤ[X] d (ofPartition μ) Polynomial.X) =
        ∑ μ : d.Partition, aeval u (F μ) *
          aeval v (hallLittlewoodP ℤ[X] d (ofPartition μ) Polynomial.X))
    (μ : d.Partition) :
    superPoly α (X : Fin m → MvPolynomial (Fin m) ℤ[X]) (monoRowLens μ) = F μ := by
  let R' := MvPolynomial (Fin m) ℤ[X]
  let S' := MvPolynomial (Fin d) R'
  have h := hcauchy S' (fun i ↦ C (X i : R')) (fun j ↦ (X j : S'))
  have haevalP (ν : d.Partition) :
      aeval (fun j : Fin d ↦ (X j : S'))
          (hallLittlewoodP ℤ[X] d (ofPartition ν) Polynomial.X) =
        hallLittlewoodP R' d (ofPartition ν) (C Polynomial.X) := by
    rw [← map_hallLittlewoodP (C : ℤ[X] →+* R')]
    induction hallLittlewoodP ℤ[X] d (ofPartition ν) Polynomial.X using MvPolynomial.induction_on
    with
    | C a => rw [aeval_C, MvPolynomial.map_C, IsScalarTower.algebraMap_apply ℤ[X] R' S']; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hsp (ν : d.Partition) :
      superPoly α (fun i : Fin m ↦ (C (X i : R') : S')) (monoRowLens ν) =
        C (superPoly α (X : Fin m → R') (monoRowLens ν)) := by
    simp only [superPoly_def, map_sum, map_mul, map_prod]
    refine sum_congr rfl fun f _ ↦ congrArg (· * _) ?_
    rw [IsScalarTower.algebraMap_apply ℤ[X] R' S', MvPolynomial.algebraMap_eq]
  have hF (ν : d.Partition) : aeval (fun i : Fin m ↦ (C (X i : R') : S')) (F ν) = C (F ν) := by
    induction F ν using MvPolynomial.induction_on with
    | C a => rw [aeval_C, IsScalarTower.algebraMap_apply ℤ[X] R' S']; rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  simp_rw [haevalP, hsp, hF] at h
  have hlin : ∑ ν : d.Partition, (superPoly α (X : Fin m → R') (monoRowLens ν) - F ν) •
        hallLittlewoodP R' d (ofPartition ν) (C Polynomial.X) = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, MvPolynomial.smul_eq_C_mul]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (linearIndependent_hallLittlewoodP (R := R') le_rfl (C Polynomial.X)) _ hlin μ)

private theorem decColPair_eq_superPairCoinv_rev {m h₁ h₂ : ℕ} (s : Bool)
    (hle : h₂ ≤ h₁) (a : Fin h₁ → Fin m) (b : Fin h₂ → Fin m)
    (ha : ∀ ⦃i j : Fin h₁⦄, i < j →
      superRel (fun _ ↦ s) (Fin.rev (a i)) (Fin.rev (a j)))
    (hb : ∀ ⦃i j : Fin h₂⦄, i < j →
      superRel (fun _ ↦ s) (Fin.rev (b i)) (Fin.rev (b j))) :
    ((range h₂).filter fun r ↦ ∃ (hr2 : r < h₂),
        superRel (fun _ ↦ s) (Fin.rev (b ⟨r, hr2⟩))
            (Fin.rev (a ⟨r, hr2.trans_le hle⟩)) ∧
          ∀ hr : 0 < r, superRel (fun _ ↦ s)
            (Fin.rev (a ⟨r - 1, (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le hle)⟩))
            (Fin.rev (b ⟨r, hr2⟩))).card =
      superPairCoinv (fun _ ↦ s) (fun r ↦ Fin.rev (b r)) (fun r ↦ Fin.rev (a r)) := by
  let α : Fin m → Bool := fun _ ↦ s
  let x : Fin h₂ → Fin m := fun r ↦ Fin.rev (b r)
  let y : Fin h₁ → Fin m := fun r ↦ Fin.rev (a r)
  let P (r : ℕ) : Prop :=
    ∃ hr2 : r < h₂, superRel α (x ⟨r, hr2⟩) (y ⟨r, hr2.trans_le hle⟩)
  let Q (r : ℕ) : Prop := ∃ hr1 : r + 1 < h₂,
    superRel α (y ⟨r, (Nat.lt_of_succ_lt hr1).trans_le hle⟩) (x ⟨r + 1, hr1⟩)
  have hnotQ_P {r : ℕ} (hr1 : r + 1 < h₂) (hnq : ¬ Q r) : P r ∧ P (r + 1) := by
    have hnot : ¬ superRel α
        (y ⟨r, (Nat.lt_of_succ_lt hr1).trans_le hle⟩) (x ⟨r + 1, hr1⟩) :=
      fun h ↦ hnq ⟨hr1, h⟩
    have hx := hb (show (⟨r, Nat.lt_of_succ_lt hr1⟩ : Fin h₂) < ⟨r + 1, hr1⟩ from
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    have hy := ha (show (⟨r, (Nat.lt_of_succ_lt hr1).trans_le hle⟩ : Fin h₁) <
      ⟨r + 1, hr1.trans_le hle⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    refine ⟨⟨Nat.lt_of_succ_lt hr1, ?_⟩, ⟨hr1, ?_⟩⟩
    · dsimp only [x, y] at hnot ⊢; simp only [superRel_def, α] at hnot hx ⊢
      split_ifs at hnot hx ⊢ <;> omega
    · dsimp only [x, y] at hnot ⊢; simp only [superRel_def, α] at hnot hy ⊢
      split_ifs at hnot hy ⊢ <;> omega
  have hsum_L : ((range h₂).filter fun r ↦ ∃ (hr2 : r < h₂),
        superRel α (x ⟨r, hr2⟩) (y ⟨r, hr2.trans_le hle⟩) ∧
          ∀ hr : 0 < r, superRel α
            (y ⟨r - 1, (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le hle)⟩)
            (x ⟨r, hr2⟩)).card +
      ((range (h₂ - 1)).filter fun r ↦ ¬ Q r).card = ((range h₂).filter P).card := by
    simp only [Finset.card_filter]; cases h₂ with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, sum_range_succ' (f := fun r ↦ if P r then 1 else 0),
        sum_range_succ' (f := fun r ↦ if ∃ (hr2 : r < k + 1), _ then 1 else 0),
        add_right_comm, ← sum_add_distrib]
      have h0 : (if ∃ (hr2 : 0 < k + 1),
            superRel α (x ⟨0, hr2⟩) (y ⟨0, hr2.trans_le hle⟩) ∧
            ∀ hr : 0 < 0, superRel α
              (y ⟨0 - 1, (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le hle)⟩)
              (x ⟨0, hr2⟩) then 1 else 0) = if P 0 then 1 else 0 := by simp [P]
      rw [h0]; congr 1; refine sum_congr rfl fun r hr ↦ ?_
      have hr1 : r + 1 < k + 1 := Nat.succ_lt_succ (mem_range.mp hr)
      by_cases hq : Q r
      · have ⟨_, hq'⟩ := hq
        simp only [hq, not_true_eq_false, ↓reduceIte, add_zero, P, hr1, exists_true_left]
        exact if_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ hq'⟩⟩ rfl rfl
      · have hp := (hnotQ_P hr1 hq).2
        have hnot : ¬ (∃ (hr2 : r + 1 < k + 1), superRel α (x ⟨r + 1, hr2⟩)
            (y ⟨r + 1, hr2.trans_le hle⟩) ∧ ∀ hr : 0 < r + 1, superRel α
              (y ⟨r + 1 - 1, (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le hle)⟩)
              (x ⟨r + 1, hr2⟩)) :=
          fun ⟨_, _, hall⟩ ↦ hq ⟨hr1, hall (Nat.succ_pos r)⟩
        rw [ite_eq_right hnot, ite_eq_left hq, ite_eq_left hp, zero_add]
  have hsum_R : superPairCoinv α x y + ((range (h₂ - 1)).filter fun r ↦ ¬ Q r).card =
      ((range h₂).filter P).card := by
    rw [superPairCoinv_def, min_eq_left hle]; simp only [Finset.card_filter]; cases h₂ with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, sum_range_succ (f := fun r ↦ if P r then 1 else 0),
        sum_range_succ (f := fun r ↦ if ∃ (h1 : r < k + 1) (h2 : r < h₁), _ then 1 else 0),
        add_right_comm, ← sum_add_distrib]
      have hkh : k < h₁ := (Nat.lt_succ_self k).trans_le hle
      have hk : (if ∃ (h1 : k < k + 1) (h2 : k < h₁),
            superRel α (x ⟨k, h1⟩) (y ⟨k, h2⟩) ∧
              ∀ h1' : k + 1 < k + 1, superRel α (y ⟨k, h2⟩) (x ⟨k + 1, h1'⟩)
          then 1 else 0) = if P k then 1 else 0 := by simp [P, hkh]
      rw [hk]; congr 1; refine sum_congr rfl fun r hr ↦ ?_
      have hr1 : r + 1 < k + 1 := Nat.succ_lt_succ (mem_range.mp hr)
      have hr2 : r < k + 1 := Nat.lt_of_succ_lt hr1
      by_cases hq : Q r
      · have ⟨_, hq'⟩ := hq
        simp only [hq, not_true_eq_false, ↓reduceIte, add_zero, P, hr2, hr2.trans_le hle,
          exists_true_left]
        exact if_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ hq'⟩⟩ rfl rfl
      · have hp := (hnotQ_P hr1 hq).1
        have hnot : ¬ (∃ (h1 : r < k + 1) (h2 : r < h₁),
            superRel α (x ⟨r, h1⟩) (y ⟨r, h2⟩) ∧
              ∀ h1' : r + 1 < k + 1, superRel α (y ⟨r, h2⟩) (x ⟨r + 1, h1'⟩)) :=
          fun ⟨_, _, _, hall⟩ ↦ hq ⟨hr1, hall hr1⟩
        rw [ite_eq_right hnot, ite_eq_left hq, ite_eq_left hp, zero_add]
  dsimp only [α, x, y] at hsum_L hsum_R; omega

/-- Strict-column filling of the conjugate Young diagram $\mu'$ by letters in `Fin m`: columns
(indexed by rows `j : Fin (μ.colLen 0)` of $\mu$) strictly decrease upwards. -/
abbrev HLStrictFilling (m : ℕ) (μ : YoungDiagram) :=
  {f : (j : Fin (μ.colLen 0)) → Fin (μ.rowLen j) → Fin m // ∀ j, StrictAnti (f j)}

/-- Strict coinversion statistic on `HLStrictFilling m μ`: counts triples `(j₁ < j₂, r)` with
`σ j₁ r < σ j₂ r` and (when `r > 0`) `σ j₂ r < σ j₁ (r - 1)`. -/
def hlStrictCoinv {m : ℕ} {μ : YoungDiagram} (σ : HLStrictFilling m μ) : ℕ :=
  ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0), if h12 : j₁ < j₂ then
    ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
      σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ < σ.val j₂ ⟨r, hr2⟩ ∧
        ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ < σ.val j₁ ⟨r - 1,
          (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
  else 0

/-- Explicit unfolding of `TauCeti.hlStrictCoinv`. -/
theorem hlStrictCoinv_def {m : ℕ} {μ : YoungDiagram} (σ : HLStrictFilling m μ) :
    hlStrictCoinv σ = ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0),
      if h12 : j₁ < j₂ then
        ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
          σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ < σ.val j₂ ⟨r, hr2⟩ ∧
            ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ < σ.val j₁ ⟨r - 1,
              (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
      else 0 := (rfl)

/-- Weak-column filling of the conjugate Young diagram $\mu'$ by letters in `Fin m`: columns
(indexed by rows `j : Fin (μ.colLen 0)` of $\mu$) weakly decrease upwards (`cols ≥`). -/
abbrev HLCoinvFilling (m : ℕ) (μ : YoungDiagram) :=
  {f : (j : Fin (μ.colLen 0)) → Fin (μ.rowLen j) → Fin m // ∀ j, Antitone (f j)}

/-- Coinversion statistic `coinv'(σ)` on `HLCoinvFilling m μ` (HHL $q = 0$): counts triples
`(j₁ < j₂, r)` with `σ j₁ r ≤ σ j₂ r` and (`r > 0`) `σ j₂ r ≤ σ j₁ (r - 1)`. -/
def hlCoinv {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) : ℕ :=
  ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0), if h12 : j₁ < j₂ then
    ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
      σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ ≤ σ.val j₂ ⟨r, hr2⟩ ∧
        ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ ≤ σ.val j₁ ⟨r - 1,
          (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
  else 0

/-- Explicit unfolding of `TauCeti.hlCoinv`. -/
theorem hlCoinv_def {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) :
    hlCoinv σ = ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0),
      if h12 : j₁ < j₂ then
        ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
          σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ ≤ σ.val j₂ ⟨r, hr2⟩ ∧
            ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ ≤ σ.val j₁ ⟨r - 1,
              (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
      else 0 := (rfl)

/-- Complementary inversion statistic `inv(σ) = n(μ) - coinv'(σ)` on `HLCoinvFilling m μ`. -/
def hlInv {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) : ℕ :=
  ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0), if h12 : j₁ < j₂ then
    ((range (μ.rowLen j₂)).filter fun r ↦ ¬ ∃ (hr2 : r < μ.rowLen j₂),
      σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ ≤ σ.val j₂ ⟨r, hr2⟩ ∧
        ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ ≤ σ.val j₁ ⟨r - 1,
          (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
  else 0

/-- Explicit unfolding of `TauCeti.hlInv`. -/
theorem hlInv_def {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) :
    hlInv σ = ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0),
      if h12 : j₁ < j₂ then
        ((range (μ.rowLen j₂)).filter fun r ↦ ¬ ∃ (hr2 : r < μ.rowLen j₂),
          σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ ≤ σ.val j₂ ⟨r, hr2⟩ ∧
            ∀ hr : 0 < r, σ.val j₂ ⟨r, hr2⟩ ≤ σ.val j₁ ⟨r - 1,
              (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩).card
      else 0 := (rfl)

/-- Complementarity of coinversions and inversions: `hlCoinv σ + hlInv σ = μ.rowWeight`. -/
@[simp] theorem hlCoinv_add_hlInv {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) :
    hlCoinv σ + hlInv σ = μ.rowWeight := by
  calc hlCoinv σ + hlInv σ
      = ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0),
          if j₁ < j₂ then μ.rowLen j₂ else 0 := by
        rw [hlCoinv_def, hlInv_def, ← sum_add_distrib]
        refine sum_congr rfl fun j₁ _ ↦ ?_; rw [← sum_add_distrib]
        refine sum_congr rfl fun j₂ _ ↦ ?_
        by_cases h12 : j₁ < j₂
        · rw [dite_eq_left h12, dite_eq_left h12, ite_eq_left h12,
            card_filter_add_card_filter_not, card_range]
        · rw [dite_eq_right h12, dite_eq_right h12, ite_eq_right h12, add_zero]
    _ = μ.rowWeight := by
        rw [sum_comm, μ.rowWeight_eq_sum_range_colLen_zero, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun j₂ _ ↦ ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]; congr 1
        simpa [intSet_def] using card_intSet (n := μ.colLen 0) (Nat.zero_le j₂.val) j₂.isLt.le

/-- Upper bound `hlCoinv σ ≤ μ.rowWeight`. -/
theorem hlCoinv_le_rowWeight {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) :
    hlCoinv σ ≤ μ.rowWeight := by have := hlCoinv_add_hlInv σ; omega

/-- Upper bound `hlInv σ ≤ μ.rowWeight`. -/
theorem hlInv_le_rowWeight {m : ℕ} {μ : YoungDiagram} (σ : HLCoinvFilling m μ) :
    hlInv σ ≤ μ.rowWeight := by have := hlCoinv_add_hlInv σ; omega

private theorem superPoly_monoRowLens_eq_rev_colLen {m : ℕ} (s : Bool) (μ : YoungDiagram) :
    superPoly (fun _ : Fin m ↦ s) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
        (monoRowLens (shapePartition μ)) =
      superPoly (fun _ : Fin m ↦ s) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
        (fun j : Fin (μ.colLen 0) ↦ μ.rowLen (Fin.rev j)) := by
  have hcol : μ.colLen 0 ≤ μ.card := by
    have := (shapePartition μ).card_parts_le
    rwa [← YoungDiagram.colLen_zero_ofPartition, ofPartition_shapePartition] at this
  have hcast_sp {k₁ k₂ : ℕ} (e : k₁ = k₂) (u : Fin k₂ → ℕ) :
      superPoly (fun _ : Fin m ↦ s) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
          (fun j : Fin k₁ ↦ u (j.cast e)) =
        superPoly (fun _ : Fin m ↦ s) (X : Fin m → MvPolynomial (Fin m) ℤ[X]) u := by
    subst e; rfl
  rw [← hcast_sp (Nat.sub_add_cancel hcol) (monoRowLens (shapePartition μ)), superPoly_pad_zero]
  · congr 1; funext j; dsimp only [monoRowLens]; rw [ofPartition_shapePartition]
    congr 1; dsimp [Fin.rev]; omega
  · intro j hj; dsimp only [monoRowLens]; rw [ofPartition_shapePartition]
    exact YoungDiagram.rowLen_eq_zero_iff.mpr (by dsimp [Fin.rev]; omega)

private theorem rename_rev_superPoly_eq_sum {m : ℕ} (s : Bool) (μ : YoungDiagram)
    (P : (j : Fin (μ.colLen 0)) → (Fin (μ.rowLen j) → Fin m) → Prop)
    [∀ j, DecidablePred (P j)]
    (hP : ∀ j g, P j g ↔ ∀ ⦃i₁ i₂ : Fin (μ.rowLen j)⦄, i₁ < i₂ →
      superRel (fun _ ↦ s) (Fin.rev (g i₁)) (Fin.rev (g i₂))) :
    rename Fin.revPerm (superPoly (fun _ : Fin m ↦ s) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
        (fun j : Fin (μ.colLen 0) ↦ μ.rowLen (Fin.rev j))) =
      ∑ σ : {f : (j : Fin (μ.colLen 0)) → Fin (μ.rowLen j) → Fin m // ∀ j, P j (f j)},
        C ((Polynomial.X : ℤ[X]) ^ ∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0),
          if h12 : j₁ < j₂ then
            ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
              superRel (fun _ ↦ s) (Fin.rev (σ.val j₂ ⟨r, hr2⟩))
                  (Fin.rev (σ.val j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩)) ∧
                ∀ hr : 0 < r, superRel (fun _ ↦ s)
                  (Fin.rev (σ.val j₁ ⟨r - 1, (Nat.sub_lt hr Nat.one_pos).trans
                    (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩))
                  (Fin.rev (σ.val j₂ ⟨r, hr2⟩))).card
          else 0) *
          ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) := by
  have hdep {α : Fin (μ.colLen 0) → ℕ} (g : (j : Fin (μ.colLen 0)) → Fin (α j) → Fin m)
      {j₁ j₂ : Fin (μ.colLen 0)} (ej : j₁ = j₂) (r : Fin (α j₂)) :
      g j₁ (r.cast (by rw [ej])) = g j₂ r := by subst ej; rfl
  rw [superPoly_def, map_sum]
  refine (sum_bij
    (fun σ _ (j : Fin (μ.colLen 0)) ↦
      ⟨fun r ↦ Fin.rev (σ.val (Fin.rev j) r), (hP (Fin.rev j) (σ.val (Fin.rev j))).mp
          (σ.property _)⟩)
    (fun _ _ ↦ mem_univ _)
    (fun σ₁ _ σ₂ _ e ↦ Subtype.ext <| funext fun j ↦ funext fun r ↦ by
      have hr := congrFun (congrArg Subtype.val (congrFun e (Fin.rev j)))
        (r.cast (by rw [Fin.rev_rev]))
      dsimp only at hr
      rw [hdep σ₁.val (Fin.rev_rev j) r, hdep σ₂.val (Fin.rev_rev j) r] at hr
      exact Fin.rev_injective hr)
    (fun f _ ↦ ⟨⟨fun j r ↦ Fin.rev ((f (Fin.rev j)).val
          (r.cast (congrArg (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k.val) (Fin.rev_rev j).symm))),
        fun j ↦ (hP j _).mpr fun i₁ i₂ hi ↦ by
          have e := congrArg (fun k : Fin (μ.colLen 0) ↦ μ.rowLen k.val) (Fin.rev_rev j).symm
          have hlt : i₁.cast e < i₂.cast e := Fin.mk_lt_mk.mpr hi
          simpa only [Fin.rev_rev] using (f (Fin.rev j)).property hlt⟩,
      mem_univ _, funext fun j ↦ Subtype.ext <| funext fun r ↦ by
        dsimp only; rw [Fin.rev_rev]; exact hdep (fun k ↦ (f k).val) (Fin.rev_rev j) r⟩)
    (fun σ _ ↦ ?_)).symm
  rw [map_mul, MvPolynomial.algebraMap_eq, rename_C, map_prod]; congr 1
  · congr 2; symm; rw [superCoinv_def, ← Equiv.sum_comp Fin.revPerm]
    have hpair_rev {k₁ k₂ k₁' k₂' : Fin (μ.colLen 0)} (e₁ : k₁' = k₁)
        (e₂ : k₂' = k₂) : superPairCoinv (fun _ ↦ s)
            (fun r ↦ Fin.rev (σ.val k₁' r)) (fun r ↦ Fin.rev (σ.val k₂' r)) =
          superPairCoinv (fun _ ↦ s)
            (fun r ↦ Fin.rev (σ.val k₁ r)) (fun r ↦ Fin.rev (σ.val k₂ r)) := by
      subst e₁; subst e₂; rfl
    trans (∑ j₁ : Fin (μ.colLen 0), ∑ j₂ : Fin (μ.colLen 0), if j₂ < j₁ then
      superPairCoinv (fun _ ↦ s) (fun r ↦ Fin.rev (σ.val j₁ r))
        (fun r ↦ Fin.rev (σ.val j₂ r)) else 0)
    · refine sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Equiv.sum_comp Fin.revPerm]; refine sum_congr rfl fun j₂ _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
      congr 1; exact hpair_rev (Fin.rev_rev j₁) (Fin.rev_rev j₂)
    · rw [sum_comm]; refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
      by_cases h12 : j₁ < j₂
      · rw [ite_eq_left h12, dite_eq_left h12]
        exact (decColPair_eq_superPairCoinv_rev s (μ.rowLen_anti _ _ h12.le)
          (σ.val j₁) (σ.val j₂) ((hP j₁ _).mp (σ.property j₁)) ((hP j₂ _).mp (σ.property j₂))).symm
      · rw [ite_eq_right h12, dite_eq_right h12]
  · rw [← Equiv.prod_comp Fin.revPerm]; refine prod_congr rfl fun j _ ↦ ?_
    rw [map_prod]; exact prod_congr rfl fun r _ ↦ by simp [rename_X]; rfl

/-- **HHL ($q = 0$) strict-column coinversion formula for $\omega H_\mu(X_m; t)$**:
over any commutative ring $R$ and parameter $t \in R$,
$$\omega H_\mu(X_m; t) = \sum_{\sigma \in \mathrm{HLStrictFilling}(m, \mu)}
  t^{\mathrm{hlStrictCoinv}(\sigma)} x^\sigma.$$ -/
theorem dualTransformedHL_eq_sum_strictCoinv (R : Type*) [CommRing R] (m : ℕ) (μ : YoungDiagram)
    (t : R) : dualTransformedHL R m μ t = ∑ σ : HLStrictFilling m μ,
      C (t ^ hlStrictCoinv σ) *
        ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) := by
  classical
  suffices huniv : dualTransformedHL ℤ[X] m μ Polynomial.X = ∑ σ : HLStrictFilling m μ,
      C ((Polynomial.X : ℤ[X]) ^ hlStrictCoinv σ) *
        ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
    simpa only [map_dualTransformedHL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_sum,
      map_mul, map_C, map_pow, map_prod, map_X] using h
  have hsp : superPoly (fun _ : Fin m ↦ true) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
      (monoRowLens (shapePartition μ)) = dualTransformedHL ℤ[X] m μ Polynomial.X := by
    have := superPoly_eq_of_cauchy (m := m) (d := μ.card) (fun _ ↦ true)
      (fun ν ↦ dualTransformedHL ℤ[X] m (ofPartition ν) Polynomial.X) (fun S _ _ u v ↦ by
        have hc := congrArg (PowerSeries.coeff μ.card) (superSeries_const_true u v)
        simp only [superSeries, PowerSeries.coeff_mk] at hc
        rw [hc, sum_aeval_dualTransformedHL_mul_hallLittlewoodP]) (shapePartition μ)
    rwa [ofPartition_shapePartition] at this
  rw [← (isSymmetric_dualTransformedHL ℤ[X] m μ Polynomial.X) (Fin.revPerm), ← hsp,
    superPoly_monoRowLens_eq_rev_colLen true μ,
    rename_rev_superPoly_eq_sum true μ (fun _ g ↦ StrictAnti g) (fun _ g ↦ by
      simp only [StrictAnti, superRel_iff, Bool.true_eq_false, and_false, or_false,
        Fin.rev_lt_rev])]
  refine sum_congr rfl fun σ _ ↦ ?_; congr 3; rw [hlStrictCoinv_def]
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  by_cases h12 : j₁ < j₂
  · rw [dite_eq_left h12, dite_eq_left h12]; congr 1; ext r
    simp only [mem_filter, mem_range, superRel_iff, Bool.true_eq_false, and_false, or_false,
      Fin.rev_lt_rev]
  · rw [dite_eq_right h12, dite_eq_right h12]

/-- **HHL ($q = 0$) weak-column coinversion formula for $H_\mu(X_m; t)$**:
over any commutative ring $R$ and parameter $t \in R$,
$$H_\mu(X_m; t) = \sum_{\sigma \in \mathrm{HLCoinvFilling}(m, \mu)}
  t^{\mathrm{hlCoinv}(\sigma)} x^\sigma.$$ -/
theorem transformedHL_eq_sum_coinv (R : Type*) [CommRing R] (m : ℕ) (μ : YoungDiagram) (t : R) :
    transformedHL R m μ t = ∑ σ : HLCoinvFilling m μ,
      C (t ^ hlCoinv σ) * ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) := by
  classical
  suffices huniv : transformedHL ℤ[X] m μ Polynomial.X = ∑ σ : HLCoinvFilling m μ,
      C ((Polynomial.X : ℤ[X]) ^ hlCoinv σ) *
        ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
    simpa only [map_transformedHL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_sum,
      map_mul, map_C, map_pow, map_prod, map_X] using h
  have hsp : superPoly (fun _ : Fin m ↦ false) (X : Fin m → MvPolynomial (Fin m) ℤ[X])
      (monoRowLens (shapePartition μ)) = transformedHL ℤ[X] m μ Polynomial.X := by
    have := superPoly_eq_of_cauchy (m := m) (d := μ.card) (fun _ ↦ false)
      (fun ν ↦ transformedHL ℤ[X] m (ofPartition ν) Polynomial.X) (fun S _ _ u v ↦ by
        have hc := congrArg (PowerSeries.coeff μ.card) (superSeries_const_false u v)
        simp only [superSeries, PowerSeries.coeff_mk] at hc
        rw [hc, sum_aeval_transformedHL_mul_hallLittlewoodP]) (shapePartition μ)
    rwa [ofPartition_shapePartition] at this
  rw [← (isSymmetric_transformedHL ℤ[X] m μ Polynomial.X) (Fin.revPerm), ← hsp,
    superPoly_monoRowLens_eq_rev_colLen false μ,
    rename_rev_superPoly_eq_sum false μ (fun _ g ↦ Antitone g) (fun _ g ↦ by
      simp only [superRel_iff, and_true, ← le_iff_lt_or_eq, Fin.rev_le_rev]
      exact ⟨fun h _ _ hi ↦ h hi.le, fun h i₁ i₂ hi ↦
        (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ le_rfl) (fun hlt ↦ h hlt)⟩)]
  refine sum_congr rfl fun σ _ ↦ ?_; congr 3; rw [hlCoinv_def]
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  by_cases h12 : j₁ < j₂
  · rw [dite_eq_left h12, dite_eq_left h12]; congr 1; ext r
    simp only [mem_filter, mem_range, superRel_iff, and_true, ← le_iff_lt_or_eq, Fin.rev_le_rev]
  · rw [dite_eq_right h12, dite_eq_right h12]

end CoinversionFormulas

/-! ### Kostka–Foulkes degree bound and modified Hall–Littlewood polynomials -/

section ModifiedHallLittlewood

private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℤ k) f s

private theorem eval₂_int_X (p : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X p = p := by
  rw [Subsingleton.elim (Int.castRingHom ℤ[X]) Polynomial.C, Polynomial.eval₂_C_X]

private theorem coeff_coeff_transformedHL_X {m : ℕ} (μ : YoungDiagram) (w : Fin m →₀ ℕ)
    (k : ℕ) : ((transformedHL ℤ[X] m μ Polynomial.X).coeff w).coeff k =
      (∑ lam : μ.card.Partition,
        (kostkaFoulkes lam (shapePartition μ)).coeff k • schurPoly (Fin m) ℤ lam).coeff w := by
  rw [transformedHL_def, coeff_sum, poly_sum_coeff, coeff_sum]
  refine sum_congr rfl fun lam _ ↦ ?_
  rw [eval₂_int_X, ← map_schurPoly lam (Polynomial.C : ℤ →+* ℤ[X]), Algebra.smul_def,
    MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_map, Polynomial.coeff_mul_C,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private theorem coeff_coeff_C_X_pow_mul_prod {m : ℕ} {μ : YoungDiagram} (c : ℕ)
    (f : (j : Fin (μ.colLen 0)) → Fin (μ.rowLen j) → Fin m) (w : Fin m →₀ ℕ) (k : ℕ) :
    ((C ((Polynomial.X : ℤ[X]) ^ c) * ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j),
        (X (f j r) : MvPolynomial (Fin m) ℤ[X])).coeff w).coeff k =
      if k = c then (∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j),
        (X (f j r) : MvPolynomial (Fin m) ℤ)).coeff w else 0 := by
  have hprod : (∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j),
        (X (f j r) : MvPolynomial (Fin m) ℤ[X])) =
      MvPolynomial.map (Polynomial.C : ℤ →+* ℤ[X]) (∏ j : Fin (μ.colLen 0),
        ∏ r : Fin (μ.rowLen j), (X (f j r) : MvPolynomial (Fin m) ℤ)) := by simp [map_prod]
  rw [hprod, coeff_C_mul, coeff_map, Polynomial.coeff_X_pow_mul']
  by_cases hkc : k = c
  · subst hkc; simp
  · by_cases hle : c ≤ k
    · rw [ite_eq_left hle, ite_eq_right hkc, Polynomial.coeff_C, ite_eq_right (by omega)]
    · rw [ite_eq_right hle, ite_eq_right hkc]

/-- **Sharp Kostka–Foulkes degree bound**: $\deg K_{\lambda,\mu}(t) \le n(\mu) = b(\mu)$. -/
theorem natDegree_kostkaFoulkes_le_rowWeight {d : ℕ} (lam μ : d.Partition) :
    (kostkaFoulkes lam μ).natDegree ≤ (ofPartition μ).rowWeight := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
  have hlin :
      ∑ ξ : d.Partition, (kostkaFoulkes ξ μ).coeff k • schurPoly (Fin d) ℤ ξ = 0 := by
    ext w; rw [show (0 : MvPolynomial (Fin d) ℤ).coeff w = 0 from by simp]
    have hEq := congrArg (fun p : MvPolynomial (Fin d) ℤ[X] ↦ (p.coeff w).coeff k)
      (transformedHL_eq_sum_coinv ℤ[X] d (ofPartition μ) Polynomial.X)
    rw [transformedHL_ofPartition, coeff_sum, coeff_sum, poly_sum_coeff, poly_sum_coeff] at hEq
    rw [coeff_sum]; trans (∑ σ : HLCoinvFilling d (ofPartition μ),
      ((C ((Polynomial.X : ℤ[X]) ^ hlCoinv σ) * ∏ j : Fin ((ofPartition μ).colLen 0),
        ∏ r : Fin ((ofPartition μ).rowLen j), X (σ.val j r)).coeff w).coeff k)
    · rw [← hEq]; refine sum_congr rfl fun ξ _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; symm
      rw [eval₂_int_X, ← map_schurPoly ξ (Polynomial.C : ℤ →+* ℤ[X]), Algebra.smul_def,
        MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_map, Polynomial.coeff_mul_C]
    · exact sum_eq_zero fun σ _ ↦ by
        rw [coeff_coeff_C_X_pow_mul_prod, ite_eq_right (by have := hlCoinv_le_rowWeight σ; omega)]
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_schurPoly (σ := Fin d) (R := ℤ) (n := d) (by rw [Fintype.card_fin]))
    _ hlin lam

/-- **Modified Kostka–Foulkes polynomial**
$\widetilde{K}_{\lambda, \mu}(t) = t^{n(\mu)} K_{\lambda, \mu}(t^{-1}) \in \mathbb{Z}[t]$. -/
noncomputable def modifiedKostkaFoulkes {d : ℕ} (lam μ : d.Partition) : ℤ[X] :=
  ∑ k ∈ range ((ofPartition μ).rowWeight + 1),
    Polynomial.C ((kostkaFoulkes lam μ).coeff k) * Polynomial.X ^ ((ofPartition μ).rowWeight - k)

/-- Explicit unfolding of `TauCeti.modifiedKostkaFoulkes`. -/
theorem modifiedKostkaFoulkes_def {d : ℕ} (lam μ : d.Partition) :
    modifiedKostkaFoulkes lam μ = ∑ k ∈ range ((ofPartition μ).rowWeight + 1),
      Polynomial.C ((kostkaFoulkes lam μ).coeff k) *
        Polynomial.X ^ ((ofPartition μ).rowWeight - k) := (rfl)

/-- Coefficient formula for `TauCeti.modifiedKostkaFoulkes`. -/
@[simp] theorem coeff_modifiedKostkaFoulkes {d : ℕ} (lam μ : d.Partition) (j : ℕ) :
    (modifiedKostkaFoulkes lam μ).coeff j = if j ≤ (ofPartition μ).rowWeight then
      (kostkaFoulkes lam μ).coeff ((ofPartition μ).rowWeight - j) else 0 := by
  rw [modifiedKostkaFoulkes_def, poly_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ (ofPartition μ).rowWeight
  · rw [ite_eq_left hj, sum_eq_single ((ofPartition μ).rowWeight - j)]
    · rw [ite_eq_left (by omega)]
    · intro k hk hne; rw [ite_eq_right (by have := mem_range.mp hk; omega)]
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hj]
    exact sum_eq_zero fun k hk ↦ ite_eq_right (by have := mem_range.mp hk; omega)

/-- **Modified Hall–Littlewood polynomial**
$\widetilde{H}_\mu(X_n; t) = \sum_{\lambda \vdash |\mu|} \widetilde{K}_{\lambda, \mu}(t)
s_\lambda(X_n)$. -/
noncomputable def modifiedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    MvPolynomial (Fin n) R :=
  ∑ lam : μ.card.Partition,
    Polynomial.eval₂ (Int.castRingHom R) t (modifiedKostkaFoulkes lam (shapePartition μ)) •
      schurPoly (Fin n) R lam

/-- Explicit unfolding of `TauCeti.modifiedHL`. -/
theorem modifiedHL_def (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    modifiedHL R n μ t = ∑ lam : μ.card.Partition,
      Polynomial.eval₂ (Int.castRingHom R) t (modifiedKostkaFoulkes lam (shapePartition μ)) •
        schurPoly (Fin n) R lam := (rfl)

/-- Base change for `TauCeti.modifiedHL`. -/
@[simp] theorem map_modifiedHL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (μ : YoungDiagram) (t : R) :
    MvPolynomial.map f (modifiedHL R n μ t) = modifiedHL S n μ (f t) := by
  simp only [modifiedHL_def, map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
    map_C, map_schurPoly, Polynomial.hom_eval₂, show ((MvPolynomial.map (σ := Fin n) f).comp
      (C.comp (Int.castRingHom R)) : ℤ →+* MvPolynomial (Fin n) S) = C.comp (Int.castRingHom S)
      from Subsingleton.elim _ _]

/-- `TauCeti.modifiedHL` is symmetric in `Fin n`. -/
theorem isSymmetric_modifiedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (modifiedHL R n μ t).IsSymmetric := fun σ ↦ by
  simp only [modifiedHL_def, map_sum, map_smul, schurPoly_isSymmetric _ σ]

/-- `TauCeti.modifiedHL` is homogeneous of degree `μ.card`. -/
theorem isHomogeneous_modifiedHL (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram) (t : R) :
    (modifiedHL R n μ t).IsHomogeneous μ.card := IsHomogeneous.sum _ _ _ fun lam _ ↦ by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact IsHomogeneous.C_mul (isHomogeneous_schurPoly lam) _

/-- **Inversion identity for modified Hall–Littlewood polynomials** over any commutative ring and
unit parameter `t : Rˣ`: $\widetilde{H}_\mu(X_n; t) = t^{n(\mu)} H_\mu(X_n; t^{-1})$. -/
theorem modifiedHL_eq_pow_mul_transformedHL_inv (R : Type*) [CommRing R] (n : ℕ)
    (μ : YoungDiagram) (t : Rˣ) :
    modifiedHL R n μ (t : R) = (t : R) ^ μ.rowWeight • transformedHL R n μ (t⁻¹ : Rˣ) := by
  rw [modifiedHL_def, transformedHL_def, smul_sum]; refine sum_congr rfl fun lam _ ↦ ?_
  rw [smul_smul]; congr 1
  have hdeg : (kostkaFoulkes lam (shapePartition μ)).natDegree < μ.rowWeight + 1 := by
    have := natDegree_kostkaFoulkes_le_rowWeight lam (shapePartition μ)
    rw [ofPartition_shapePartition] at this; omega
  change Polynomial.eval₂RingHom (Int.castRingHom R) (t : R)
      (modifiedKostkaFoulkes lam (shapePartition μ)) =
    (t : R) ^ μ.rowWeight * Polynomial.eval₂RingHom (Int.castRingHom R) ((t⁻¹ : Rˣ) : R)
      (kostkaFoulkes lam (shapePartition μ))
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hdeg]
  rw [modifiedKostkaFoulkes_def, ofPartition_shapePartition, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ μ.rowWeight := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  have hpow : (t : R) ^ (μ.rowWeight - k) = (t : R) ^ μ.rowWeight * ((t⁻¹ : Rˣ) : R) ^ k := by
    conv_rhs =>
      rw [← Nat.sub_add_cancel hkle, pow_add, mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
        mul_one]
  rw [hpow]; ring

/-- Field form of `TauCeti.modifiedHL_eq_pow_mul_transformedHL_inv` for `t ≠ 0`. -/
theorem modifiedHL_eq_pow_mul_transformedHL_inv_field (F : Type*) [Field F] (n : ℕ)
    (μ : YoungDiagram) {t : F} (ht : t ≠ 0) :
    modifiedHL F n μ t = t ^ μ.rowWeight • transformedHL F n μ t⁻¹ := by
  simpa [Units.mk0] using modifiedHL_eq_pow_mul_transformedHL_inv F n μ (Units.mk0 t ht)

/-- **HHL ($q = 0$) inversion formula for modified Hall–Littlewood polynomials**:
over any commutative ring $R$ and any parameter $t \in R$ (including $t = 0$),
$$\widetilde{H}_\mu(X_m; t) = \sum_{\sigma \in \mathrm{HLCoinvFilling}(m, \mu)}
  t^{\mathrm{hlInv}(\sigma)} x^\sigma.$$ -/
theorem modifiedHL_eq_sum_inv (R : Type*) [CommRing R] (m : ℕ) (μ : YoungDiagram) (t : R) :
    modifiedHL R m μ t = ∑ σ : HLCoinvFilling m μ,
      C (t ^ hlInv σ) * ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) := by
  suffices huniv : modifiedHL ℤ[X] m μ Polynomial.X = ∑ σ : HLCoinvFilling m μ,
      C ((Polynomial.X : ℤ[X]) ^ hlInv σ) *
        ∏ j : Fin (μ.colLen 0), ∏ r : Fin (μ.rowLen j), X (σ.val j r) by
    have h := congrArg (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) huniv
    simpa only [map_modifiedHL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_sum,
      map_mul, map_C, map_pow, map_prod, map_X] using h
  ext w j
  have hL : ((modifiedHL ℤ[X] m μ Polynomial.X).coeff w).coeff j = if j ≤ μ.rowWeight then
      ((transformedHL ℤ[X] m μ Polynomial.X).coeff w).coeff (μ.rowWeight - j) else 0 := by
    rw [modifiedHL_def, coeff_sum, poly_sum_coeff]
    have hterm (lam : μ.card.Partition) :
        ((Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X
          (modifiedKostkaFoulkes lam (shapePartition μ)) •
        schurPoly (Fin m) ℤ[X] lam).coeff w).coeff j =
        (if j ≤ μ.rowWeight then (kostkaFoulkes lam (shapePartition μ)).coeff (μ.rowWeight - j)
          else 0) * (schurPoly (Fin m) ℤ lam).coeff w := by
      rw [eval₂_int_X, ← map_schurPoly lam (Polynomial.C : ℤ →+* ℤ[X]), Algebra.smul_def,
        MvPolynomial.algebraMap_eq, coeff_C_mul, coeff_map, Polynomial.coeff_mul_C,
        coeff_modifiedKostkaFoulkes, ofPartition_shapePartition]
    simp_rw [hterm]
    by_cases hj : j ≤ μ.rowWeight
    · simp only [hj, ↓reduceIte, coeff_coeff_transformedHL_X, coeff_sum,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    · simp [hj]
  rw [hL, transformedHL_eq_sum_coinv ℤ[X] m μ Polynomial.X, coeff_sum, coeff_sum,
    poly_sum_coeff, poly_sum_coeff]
  by_cases hj : j ≤ μ.rowWeight
  · rw [ite_eq_left hj]; refine sum_congr rfl fun σ _ ↦ ?_
    rw [coeff_coeff_C_X_pow_mul_prod, coeff_coeff_C_X_pow_mul_prod]
    have hcomp := hlCoinv_add_hlInv σ
    have hiff : μ.rowWeight - j = hlCoinv σ ↔ j = hlInv σ := by omega
    by_cases hje : j = hlInv σ
    · rw [ite_eq_left (hiff.mpr hje), ite_eq_left hje]
    · rw [ite_eq_right (fun h ↦ hje (hiff.mp h)), ite_eq_right hje]
  · rw [ite_eq_right hj]; symm; exact sum_eq_zero fun σ _ ↦ by
      rw [coeff_coeff_C_X_pow_mul_prod, ite_eq_right (by have := hlInv_le_rowWeight σ; omega)]

/-- Non-vacuity witness: `transformedHL R 1 (singleCol 1) t = X 0` over any commutative ring `R`. -/
@[simp] theorem transformedHL_one_singleCol_one (R : Type*) [CommRing R] (t : R) :
    transformedHL R 1 (singleCol 1) t = X 0 := by
  rw [transformedHL_eq_sum_coinv]
  let σ₀ : HLCoinvFilling 1 (singleCol 1) := ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ le_rfl⟩
  have huniq : (univ : Finset (HLCoinvFilling 1 (singleCol 1))) = {σ₀} := by
    ext σ; simp only [mem_univ, mem_singleton, true_iff]
    exact Subtype.ext <| funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hcol : (singleCol 1).colLen 0 = 1 := colLen_zero_singleCol 1
  have hr0 : (singleCol 1).rowLen (⟨0, by omega⟩ : Fin ((singleCol 1).colLen 0)) = 1 := by
    simp [rowLen_singleCol]
  rw [huniq, sum_singleton, show hlCoinv σ₀ = 0 from by
    rw [hlCoinv_def]; exact sum_eq_zero fun j₁ _ ↦ sum_eq_zero fun j₂ _ ↦
      dite_eq_right (by have := j₁.isLt; have := j₂.isLt; omega),
    pow_zero, map_one, one_mul, Finset.prod_eq_single ⟨0, by omega⟩
      (fun j _ hne ↦ absurd (Fin.ext (by have := j.isLt; omega)) hne)
      (fun h ↦ absurd (mem_univ _) h),
    Finset.prod_eq_single ⟨0, by omega⟩
      (fun r _ hne ↦ absurd (Fin.ext (by have := r.isLt; omega)) hne)
      (fun h ↦ absurd (mem_univ _) h)]

/-- Non-vacuity witness: `transformedHL R 1 (singleCol 1) t ≠ 0` over `[Nontrivial R]`. -/
theorem transformedHL_one_singleCol_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (t : R) :
    transformedHL R 1 (singleCol 1) t ≠ 0 := transformedHL_one_singleCol_one R t ▸ X_ne_zero 0

end ModifiedHallLittlewood

end TauCeti

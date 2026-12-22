/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiInduction
public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import PaperLib.Analysis.AnalyticOMinimality.RexpTangents
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tangential Derivative Cutting and Smooth Curve Decomposition for `ℝ_{rexp}`

Implements Wilkie/Gabrielov rank-stratified tangential fiber cutting for basic exponential
open-cube sets `X ⊆ (-1, 1)^{(n + 1) + m}`:

1. **Descending rank cutting**: reduces any basic open-cube set projection `π_P(X)` to a finite
   union of full-rank (`k = m`, `r = 0`) projections with `det(∂h/∂y) ≠ 0`, using tangential
   operators, uniform Noetherian stabilization, and analytic IFT charts from `RexpTangents`.
2. **1D tangential cut**: splits each full-rank piece over `P = n + 1` into Khovanskii-isolated
   pieces (uniformly finite `s`-fibers) and smooth 1D curve pieces `Real.SmoothCurvePiece` with
   analytic local propagation along `s`.

## Main declarations

* `Real.fiberJacDet`: the `m × m` fiber Jacobian determinant polynomial `det(∂H / ∂y)`.
* `Real.SmoothCurvePiece`: a basic open-cube exponential system carrying `m` fiber equations with
  nonzero `m × m` fiber Jacobian.
* `Real.exists_smoothCurve_decomp_of_isBasicExpOpenCubeSet`: decomposition of any basic open-cube
  exponential set projection into a uniformly finite isolated set plus finitely many smooth 1D
  curve pieces with open-fiber analytic propagation.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

open FirstOrder.Language

private abbrev ExpPoly (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) ℝ

/-! ### Section 3: Descending Rank Cutting (`r` Down to `0`) -/

/-- A basic exponential open-cube piece in `Fin (P + (k + r)) → ℝ` carrying `k` fiber equations
with nonzero `k × k` Jacobian determinant `uJacDet h`. -/
private structure RankPiece (P k r : ℕ) where
  q : ℕ
  s : ℕ
  h : Fin k → ExpPoly (P + (k + r))
  f : Fin q → ExpPoly (P + (k + r))
  g : Fin s → ExpPoly (P + (k + r))

private def RankPiece.locus {P k r : ℕ} (X : RankPiece P k r) : Set (Fin (P + (k + r)) → ℝ) :=
  {z | z ∈ wOpenCube (P + (k + r)) ∧
    (∀ i : Fin k, evalExpPoly le_rfl (X.h i) z = 0) ∧
    evalExpPoly le_rfl (uJacDet X.h) z ≠ 0 ∧
    (∀ a : Fin X.q, evalExpPoly le_rfl (X.f a) z = 0) ∧
    (∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) z)}

private def RankPiece.proj {P k r : ℕ} (X : RankPiece P k r) : Set (Fin P → ℝ) :=
  {p | ∃ y : Fin (k + r) → ℝ, Fin.append p y ∈ X.locus}

/-- Coordinate bijection moving `v_j` (`j : Fin (r + 1)`) into the new dependent position `u_k`. -/
private def stepFiberEquiv (k r : ℕ) (j : Fin (r + 1)) :
    Fin (k + (r + 1)) ≃ Fin ((k + 1) + r) :=
  (finSumFinEquiv (m := k) (n := r + 1)).symm.trans
    (((Equiv.refl (Fin k)).sumCongr
      ((Equiv.swap (0 : Fin (r + 1)) j).trans
        ((Fin.castOrderIso (by omega : r + 1 = 1 + r)).toEquiv.trans
          (finSumFinEquiv (m := 1) (n := r)).symm))).trans
      ((Equiv.sumAssoc (Fin k) (Fin 1) (Fin r)).symm.trans
        (((finSumFinEquiv (m := k) (n := 1)).sumCongr (Equiv.refl (Fin r))).trans
          (finSumFinEquiv (m := k + 1) (n := r)))))

private def stepAmbEquiv (P k r : ℕ) (j : Fin (r + 1)) :
    Fin (P + (k + (r + 1))) ≃ Fin (P + ((k + 1) + r)) :=
  (finSumFinEquiv (m := P) (n := k + (r + 1))).symm.trans
    (((Equiv.refl (Fin P)).sumCongr (stepFiberEquiv k r j)).trans
      (finSumFinEquiv (m := P) (n := (k + 1) + r)))

private lemma stepAmbEquiv_base (P k r : ℕ) (j : Fin (r + 1)) (i : Fin P) :
    stepAmbEquiv P k r j (Fin.castAdd (k + (r + 1)) i) = Fin.castAdd ((k + 1) + r) i := by
  simp [stepAmbEquiv, finSumFinEquiv]

private lemma stepAmbEquiv_u (P k r : ℕ) (j : Fin (r + 1)) (c : Fin k) :
    stepAmbEquiv P k r j (uIdx P k (r + 1) c) = uIdx P (k + 1) r c.castSucc := by
  simp only [stepAmbEquiv, stepFiberEquiv, uIdx_def, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, Equiv.refl_apply,
    Equiv.sumAssoc_symm_apply_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  congr 1

private lemma stepAmbEquiv_vj (P k r : ℕ) (j : Fin (r + 1)) :
    stepAmbEquiv P k r j (vIdx P k (r + 1) j) = uIdx P (k + 1) r (Fin.last k) := by
  have hswap : Equiv.swap (0 : Fin (r + 1)) j j = 0 := Equiv.swap_apply_right 0 j
  have hcast0 : (Fin.castOrderIso (by omega : r + 1 = 1 + r)).toEquiv (0 : Fin (r + 1)) =
      (0 : Fin (1 + r)) := by ext; rfl
  have h0 : (finSumFinEquiv (m := 1) (n := r)).symm (0 : Fin (1 + r)) = Sum.inl 0 :=
    (Equiv.symm_apply_eq _).mpr (by ext; simp [finSumFinEquiv_apply_left])
  simp only [stepAmbEquiv, stepFiberEquiv, vIdx_def, uIdx_def, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, hswap, hcast0, h0, Equiv.sumAssoc_symm_apply_inr_inl,
    Sum.map_inl, finSumFinEquiv_apply_left]
  congr 1

private noncomputable def renameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂) :
    ExpPoly N₁ →ₐ[ℝ] ExpPoly N₂ :=
  MvPolynomial.rename (Sum.map e e)

private lemma evalExpPoly_renameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (Q : ExpPoly N₁) (z : Fin N₂ → ℝ) :
    evalExpPoly le_rfl (renameExpPoly e Q) z = evalExpPoly le_rfl Q (z ∘ e) := by
  rw [evalExpPoly_def, evalExpPoly_def, renameExpPoly, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun s ↦ ?_)
  rcases s with i | i <;> simp

private lemma partialExpPoly_renameExpPoly {N₁ N₂ : ℕ} (e : Fin N₁ ≃ Fin N₂)
    (a : Fin N₁) (Q : ExpPoly N₁) :
    partialExpPoly (e a) (renameExpPoly e Q) = renameExpPoly e (partialExpPoly a Q) := by
  classical
  rw [partialExpPoly_def, partialExpPoly_def, renameExpPoly]
  have h1 : MvPolynomial.pderiv (Sum.inl (e a)) (MvPolynomial.rename (Sum.map e e) Q) =
      MvPolynomial.rename (Sum.map e e) (MvPolynomial.pderiv (Sum.inl a) Q) := by
    have hinj : Function.Injective (Sum.map e e) := e.injective.sumMap e.injective
    simpa [Sum.map] using MvPolynomial.pderiv_rename hinj (Sum.inl a) Q
  have h2 : MvPolynomial.pderiv (Sum.inr (e a)) (MvPolynomial.rename (Sum.map e e) Q) =
      MvPolynomial.rename (Sum.map e e) (MvPolynomial.pderiv (Sum.inr a) Q) := by
    have hinj : Function.Injective (Sum.map e e) := e.injective.sumMap e.injective
    simpa [Sum.map] using MvPolynomial.pderiv_rename hinj (Sum.inr a) Q
  simp only [Fin.is_lt, ↓reduceDIte, map_add, map_mul, MvPolynomial.rename_X, Sum.map_inr]
  rw [h1, h2]

/-- Promote a `RankPiece P k (r + 1)` to `RankPiece P (k + 1) r` by adding equation `H = 0` with
new nonzero `(k + 1) × (k + 1)` Jacobian `tangOp X.h j H` along coordinate `v_j`. -/
private noncomputable def promoteRankPiece {P k r : ℕ} (X : RankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) : RankPiece P (k + 1) r where
  q := X.q
  s := X.s + 1
  h := Fin.snoc (fun i ↦ renameExpPoly (stepAmbEquiv P k r j) (X.h i))
    (renameExpPoly (stepAmbEquiv P k r j) H)
  f := fun a ↦ renameExpPoly (stepAmbEquiv P k r j) (X.f a)
  g := Fin.snoc (fun b ↦ renameExpPoly (stepAmbEquiv P k r j) (X.g b))
    (renameExpPoly (stepAmbEquiv P k r j) ((uJacDet X.h) ^ 2))

private lemma uJacDet_promoteRankPiece {P k r : ℕ} (X : RankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) :
    uJacDet (promoteRankPiece X j H).h =
      renameExpPoly (stepAmbEquiv P k r j) (tangOp X.h j H) := by
  let e := stepAmbEquiv P k r j
  rw [uJacDet_def, tangOp_def]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ExpPoly (P + (k + (r + 1)))) :=
    tangRowMat X.h j (fun b' ↦ partialExpPoly
      (Fin.snoc (α := fun _ ↦ Fin (P + (k + (r + 1))))
        (uIdx P k (r + 1)) (vIdx P k (r + 1) j) b') H)
  change Matrix.det _ = (renameExpPoly e).toRingHom (Matrix.det M)
  rw [RingHom.map_det]
  congr 1; apply Matrix.ext; intro a b
  change partialExpPoly (uIdx P (k + 1) r b) ((promoteRankPiece X j H).h a) =
    renameExpPoly e (M a b)
  have hcol : uIdx P (k + 1) r b = e
      (Fin.snoc (α := fun _ ↦ Fin (P + (k + (r + 1))))
        (uIdx P k (r + 1)) (vIdx P k (r + 1) j) b) := by
    refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · simpa [e] using (stepAmbEquiv_vj P k r j).symm
    · simpa [e] using (stepAmbEquiv_u P k r j c).symm
  rw [hcol]
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · simp [promoteRankPiece, M, e, tangRowMat_def, partialExpPoly_renameExpPoly]
  · simp [promoteRankPiece, M, e, tangRowMat_def, partialExpPoly_renameExpPoly]

private lemma mem_locus_promoteRankPiece_iff {P k r : ℕ} (X : RankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1))))
    (z : Fin (P + ((k + 1) + r)) → ℝ) :
    z ∈ (promoteRankPiece X j H).locus ↔
      z ∘ stepAmbEquiv P k r j ∈ X.locus ∧
        evalExpPoly le_rfl H (z ∘ stepAmbEquiv P k r j) = 0 ∧
        evalExpPoly le_rfl (tangOp X.h j H) (z ∘ stepAmbEquiv P k r j) ≠ 0 := by
  let e := stepAmbEquiv P k r j
  have hcube : z ∈ wOpenCube (P + ((k + 1) + r)) ↔
      z ∘ e ∈ wOpenCube (P + (k + (r + 1))) := by
    simp only [mem_wUnitCube_iff, Function.comp_apply]
    exact ⟨fun hz i ↦ hz (e i), fun hz i ↦ by simpa using hz (e.symm i)⟩
  simp only [RankPiece.locus, Set.mem_ofPred_eq, hcube, uJacDet_promoteRankPiece,
    evalExpPoly_renameExpPoly]
  constructor
  · rintro ⟨hc, hh, hdet, hf, hg⟩
    have hdet0 : evalExpPoly le_rfl (uJacDet X.h) (z ∘ e) ≠ 0 := by
      have hsq : 0 < evalExpPoly le_rfl ((uJacDet X.h) ^ 2) (z ∘ e) := by
        have hlast := hg (Fin.last X.s)
        simp only [promoteRankPiece, Fin.snoc_last] at hlast
        rwa [evalExpPoly_renameExpPoly] at hlast
      rw [sq, evalExpPoly_mul] at hsq
      exact fun h0 ↦ by simp [h0] at hsq
    refine ⟨⟨hc, fun i ↦ by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hh i.castSucc,
      hdet0, fun a ↦ by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hf a,
      fun b ↦ by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hg b.castSucc⟩,
      by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hh (Fin.last k), hdet⟩
  · rintro ⟨⟨hc, hh, hdet0, hf, hg⟩, hH0, hDne⟩
    refine ⟨hc, fun a ↦ Fin.lastCases (by simpa [promoteRankPiece, evalExpPoly_renameExpPoly]
        using hH0) (fun i ↦ by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hh i) a,
      hDne, fun a ↦ by simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hf a,
      fun b ↦ Fin.lastCases ?_ (fun b' ↦ by
        simpa [promoteRankPiece, evalExpPoly_renameExpPoly] using hg b') b⟩
    simp only [promoteRankPiece, Fin.snoc_last, evalExpPoly_renameExpPoly, sq, evalExpPoly_mul]
    exact mul_self_pos.mpr hdet0

private lemma proj_promoteRankPiece_subset {P k r : ℕ} (X : RankPiece P k (r + 1))
    (j : Fin (r + 1)) (H : ExpPoly (P + (k + (r + 1)))) :
    (promoteRankPiece X j H).proj ⊆ X.proj := by
  intro p ⟨y, hy⟩
  have h1 := ((mem_locus_promoteRankPiece_iff X j H _).mp hy).1
  refine ⟨y ∘ stepFiberEquiv k r j, ?_⟩
  convert h1 using 1
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
  · simp [stepAmbEquiv_base]
  · simp [stepAmbEquiv, finSumFinEquiv]

/-- **Single Rank-Step Cutting (`r + 1 → r`)**: every `RankPiece P k (r + 1)` has its
`P`-projection equal to a finite union of `P`-projections of `RankPiece P (k + 1) r`. -/
private theorem exists_rank_step {P k r : ℕ} (X : RankPiece P k (r + 1)) :
    ∃ L : List (RankPiece P (k + 1) r),
      X.proj = ⋃ Y ∈ L, Y.proj := by
  classical
  let N := P + (k + (r + 1))
  -- Step 1: Uniform Noetherian order `K` for all extra equations `X.f a`.
  choose Ka _ hKa using fun a : Fin X.q ↦ exists_tangWord_stabilize X.h (X.f a) 0 (Nat.zero_le 1)
  let K : ℕ := Finset.univ.sup Ka
  -- Step 2: Barrier polynomial `G = Δ_k^2 * (∏ g_b) * ∏ (1 - y_l^2)` and its order `K' ≥ 1`.
  let Gpoly : ExpPoly N :=
    (uJacDet X.h) ^ 2 * (∏ b : Fin X.s, X.g b) *
      (∏ l : Fin (k + (r + 1)), (1 - (MvPolynomial.X (Sum.inl (Fin.natAdd P l))) ^ 2))
  obtain ⟨K', hK'_ge, hK'_stab⟩ := exists_tangWord_stabilize X.h Gpoly 1 le_rfl
  -- Step 3: Build the finite list of rank-`(k + 1)` promoted pieces:
  --   (a) `promoteRankPiece X j (tangWord X.h w (X.f a))` for `a : Fin X.q`, `|w| < K`, `j`.
  --   (b) `promoteRankPiece X j (tangWord X.h w Gpoly)` for `1 ≤ |w| < K'`, `j`.
  let wordsF : List (List (Fin (r + 1))) := (wordsBetween (r + 1) 0 K).toList
  let wordsG : List (List (Fin (r + 1))) := (wordsBetween (r + 1) 1 K').toList
  let piecesF : List (RankPiece P (k + 1) r) :=
    (List.finRange X.q).flatMap fun a ↦
      wordsF.flatMap fun w ↦
        (List.finRange (r + 1)).map fun j ↦ promoteRankPiece X j (tangWord X.h w (X.f a))
  let piecesG : List (RankPiece P (k + 1) r) :=
    wordsG.flatMap fun w ↦
      (List.finRange (r + 1)).map fun j ↦ promoteRankPiece X j (tangWord X.h w Gpoly)
  let L : List (RankPiece P (k + 1) r) := piecesF ++ piecesG
  refine ⟨L, Set.Subset.antisymm ?_ ?_⟩
  · -- Coverage: `X.proj ⊆ ⋃ Y ∈ L, Y.proj`.
    intro p ⟨y₀, hy₀⟩
    have hp_cube : p ∈ wOpenCube P := (openUnitCube_append_iff.mp hy₀.1).1
    have hlift_mem : ∀ (j : Fin (r + 1)) (H : ExpPoly N) (y : Fin (k + (r + 1)) → ℝ),
        Fin.append p y ∈ X.locus →
        evalExpPoly le_rfl H (Fin.append p y) = 0 →
        evalExpPoly le_rfl (tangOp X.h j H) (Fin.append p y) ≠ 0 →
        p ∈ (promoteRankPiece X j H).proj := by
      intro j H y hy hH0 hDne
      refine ⟨y ∘ (stepFiberEquiv k r j).symm, ?_⟩
      rw [mem_locus_promoteRankPiece_iff]
      have hcomp : Fin.append p (y ∘ (stepFiberEquiv k r j).symm) ∘ stepAmbEquiv P k r j =
          Fin.append p y := by
        ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
        · simp [stepAmbEquiv_base]
        · simp [stepAmbEquiv, finSumFinEquiv]
      rw [hcomp]
      exact ⟨hy, hH0, hDne⟩
    -- Case A: some `tangWord X.h u (X.f a)` with `1 ≤ |u| ≤ K` does not vanish at `(p, y₀)`.
    by_cases hcaseA : ∃ (a : Fin X.q) (u : List (Fin (r + 1))),
        u.length ≤ K ∧ evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y₀) ≠ 0
    · obtain ⟨a, u, hu_le, hu_ne⟩ := hcaseA
      let Slen : Set ℕ := {n | ∃ u' : List (Fin (r + 1)), u'.length = n ∧
        evalExpPoly le_rfl (tangWord X.h u' (X.f a)) (Fin.append p y₀) ≠ 0}
      have hSlen_ne : Slen.Nonempty := ⟨u.length, u, rfl, hu_ne⟩
      let nmin := Nat.find hSlen_ne
      obtain ⟨umin, humin_len, humin_ne⟩ := Nat.find_spec hSlen_ne
      have hnmin_le : nmin ≤ K := (Nat.find_min' hSlen_ne ⟨u, rfl, hu_ne⟩).trans hu_le
      cases humin : umin with
      | nil =>
        rw [humin] at humin_ne
        exact (humin_ne (hy₀.2.2.2.1 a)).elim
      | cons j w =>
        have hw_lt : w.length < nmin := by dsimp only [nmin]; rw [← humin_len, humin]; simp
        have hw_zero : evalExpPoly le_rfl (tangWord X.h w (X.f a)) (Fin.append p y₀) = 0 := by
          by_contra hne
          exact Nat.find_min hSlen_ne hw_lt ⟨w, rfl, hne⟩
        have hw_in : w ∈ wordsF := Finset.mem_toList.mpr
          (mem_wordsBetween_iff.mpr ⟨Nat.zero_le _, by omega⟩)
        have hY_in : promoteRankPiece X j (tangWord X.h w (X.f a)) ∈ L := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
            List.mem_flatMap.mpr ⟨w, hw_in, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩)
        exact Set.mem_iUnion₂.mpr ⟨_, hY_in,
          hlift_mem j (tangWord X.h w (X.f a)) y₀ hy₀ hw_zero
            (by simpa [humin, tangWord_cons] using humin_ne)⟩
    · -- Case B: all `tangWord X.h u (X.f a)` with `|u| ≤ K` vanish at `(p, y₀)`.
      push Not at hcaseA
      -- Maximize `Gpoly(p, y)` over the compact closed subset `Kp ⊆ unitCube (k + (r + 1))`.
      let Kp : Set (Fin (k + (r + 1)) → ℝ) :=
        {y | y ∈ unitCube (k + (r + 1)) ∧
          (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) ∧
          (∀ (a : Fin X.q) (u : List (Fin (r + 1))), u.length ≤ K →
            evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0) ∧
          (∀ b : Fin X.s, 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y))}
      have hG_eval : ∀ y : Fin (k + (r + 1)) → ℝ,
          evalExpPoly le_rfl Gpoly (Fin.append p y) =
            (evalExpPoly le_rfl (uJacDet X.h) (Fin.append p y)) ^ 2 *
              (∏ b : Fin X.s, evalExpPoly le_rfl (X.g b) (Fin.append p y)) *
              (∏ l : Fin (k + (r + 1)), (1 - (y l) ^ 2)) := fun y ↦ by
        simp only [Gpoly, evalExpPoly_def, map_mul, map_pow, map_prod, map_sub, map_one,
          MvPolynomial.eval_X, Sum.elim_inl, Fin.append_right]
        rfl
      have hKp_compact : IsCompact Kp := by
        have hcont_app : Continuous (fun y : Fin (k + (r + 1)) → ℝ ↦ Fin.append p y) :=
          continuous_pi fun idx ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
            (fun l ↦ by simpa using continuous_apply l) idx
        have hcp_cube : IsCompact (unitCube (k + (r + 1))) := by
          rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
        have hKp_eq : Kp = unitCube (k + (r + 1)) ∩
            (⋂ i : Fin k, {y | evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0}) ∩
            (⋂ a : Fin X.q, ⋂ u : List (Fin (r + 1)), ⋂ _ : u.length ≤ K,
              {y | evalExpPoly le_rfl (tangWord X.h u (X.f a)) (Fin.append p y) = 0}) ∩
            (⋂ b : Fin X.s, {y | 0 ≤ evalExpPoly le_rfl (X.g b) (Fin.append p y)}) := by
          ext y; simp only [Kp, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
        have hcl : IsClosed Kp := by
          rw [hKp_eq]
          exact (((hcp_cube.isClosed.inter
            (isClosed_iInter fun i ↦ isClosed_eq
              ((contDiff_evalExpPoly le_rfl (X.h i)).continuous.comp hcont_app)
              continuous_const)).inter
            (isClosed_iInter fun a ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
              isClosed_eq ((contDiff_evalExpPoly le_rfl
                (tangWord X.h u (X.f a))).continuous.comp hcont_app)
                continuous_const)).inter
            (isClosed_iInter fun b ↦ isClosed_le continuous_const
              ((contDiff_evalExpPoly le_rfl (X.g b)).continuous.comp hcont_app)))
        exact hcp_cube.of_isClosed_subset hcl (fun _ hy ↦ hy.1)
      have hy₀_Kp : y₀ ∈ Kp := ⟨wOpenCube_subset_unitCube _ (openUnitCube_append_iff.mp hy₀.1).2,
        hy₀.2.1, hcaseA, fun b ↦ (hy₀.2.2.2.2 b).le⟩
      have hG_cont : Continuous (fun y : Fin (k + (r + 1)) → ℝ ↦
          evalExpPoly le_rfl Gpoly (Fin.append p y)) :=
        (contDiff_evalExpPoly le_rfl Gpoly).continuous.comp
          (continuous_pi fun idx ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
            (fun l ↦ by simpa using continuous_apply l) idx)
      obtain ⟨yStar, hyStar_Kp, hyStar_max⟩ :=
        hKp_compact.exists_isMaxOn ⟨y₀, hy₀_Kp⟩ hG_cont.continuousOn
      have hG_y₀_pos : 0 < evalExpPoly le_rfl Gpoly (Fin.append p y₀) := by
        rw [hG_eval]
        refine mul_pos (mul_pos (sq_pos_of_ne_zero hy₀.2.2.1)
          (Finset.prod_pos fun b _ ↦ hy₀.2.2.2.2 b)) (Finset.prod_pos fun l _ ↦ ?_)
        have hl := mem_wUnitCube_iff.mp (openUnitCube_append_iff.mp hy₀.1).2 l
        nlinarith [hl.1, hl.2]
      have hG_yStar_pos : 0 < evalExpPoly le_rfl Gpoly (Fin.append p yStar) :=
        lt_of_lt_of_le hG_y₀_pos (hyStar_max hy₀_Kp)
      -- Deduce `Fin.append p yStar ∈ X.locus` from `G(p, yStar) > 0` and `yStar ∈ Kp`.
      have hdet_yStar : evalExpPoly le_rfl (uJacDet X.h) (Fin.append p yStar) ≠ 0 := fun h0 ↦ by
        rw [hG_eval, h0] at hG_yStar_pos; simp at hG_yStar_pos
      have hcube_yStar : yStar ∈ wOpenCube (k + (r + 1)) := by
        rw [mem_wUnitCube_iff]
        intro l
        have hl := (mem_unitCube_iff.mp hyStar_Kp.1) l
        have hne : 1 - (yStar l) ^ 2 ≠ 0 := fun h0 ↦ by
          have hp0 : ∏ l' : Fin (k + (r + 1)), (1 - (yStar l') ^ 2) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ l) h0
          rw [hG_eval, hp0] at hG_yStar_pos; simp at hG_yStar_pos
        exact ⟨lt_of_le_of_ne hl.1 (fun h ↦ hne (by rw [← h]; norm_num)),
          lt_of_le_of_ne hl.2 (fun h ↦ hne (by rw [h]; norm_num))⟩
      have hg_yStar : ∀ b : Fin X.s, 0 < evalExpPoly le_rfl (X.g b) (Fin.append p yStar) := by
        intro b
        refine lt_of_le_of_ne (hyStar_Kp.2.2.2 b) (Ne.symm fun h0 ↦ ?_)
        have hp0 : ∏ b' : Fin X.s, evalExpPoly le_rfl (X.g b') (Fin.append p yStar) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ b) h0
        rw [hG_eval, hp0] at hG_yStar_pos; simp at hG_yStar_pos
      have hyStar_locus : Fin.append p yStar ∈ X.locus :=
        ⟨openUnitCube_append_iff.mpr ⟨hp_cube, hcube_yStar⟩, hyStar_Kp.2.1, hdet_yStar,
          fun a ↦ hyStar_Kp.2.2.1 a [] (Nat.zero_le K), hg_yStar⟩
      -- Build the IFT chart at `yStar = (uStar, vStar)`.
      let uStar : Fin k → ℝ := yStar ∘ Fin.castAdd (r + 1)
      let vStar : Fin (r + 1) → ℝ := yStar ∘ Fin.natAdd k
      have hyStar_split : yStar = Fin.append uStar vStar := by
        ext l; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) l <;> simp [uStar, vStar]
      rw [hyStar_split] at hyStar_locus hdet_yStar
      obtain ⟨φ, hφ_an, hφ0, hφ_h, hφ_van, _, hφ_stat⟩ :=
        exists_ift_chart_evalExpPoly X.h p uStar vStar hyStar_locus.2.1 hdet_yStar
      have happ_pair_cont : Continuous (fun uv : (Fin k → ℝ) × (Fin (r + 1) → ℝ) ↦
          Fin.append uv.1 uv.2) :=
        (ContinuousLinearMap.pi fun idx ↦ Fin.addCases
          (fun c ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp
            (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin (r + 1) → ℝ)))
          (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (r + 1) → ℝ))) idx).continuous.congr
          fun uv ↦ by ext idx; refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) idx <;> simp
      -- Every `X.f a` vanishes identically near `vStar`, so `(φ v, v) ∈ Kp` near `vStar`.
      have hchart_Kp : ∀ᶠ v in 𝓝 vStar, Fin.append (φ v) v ∈ Kp := by
        have hchart_fw : ∀ (a : Fin X.q) (w : List (Fin (r + 1))), ∀ᶠ v in 𝓝 vStar,
            evalExpPoly le_rfl (tangWord X.h w (X.f a))
              (Fin.append p (Fin.append (φ v) v)) = 0 := fun a ↦
          hφ_van (X.f a) fun w ↦
            hKa a (Fin.append p (Fin.append uStar vStar))
              (wOpenCube_subset_unitCube _ hyStar_locus.1)
              (fun u _ hu ↦ by
                rw [← hyStar_split]
                exact hyStar_Kp.2.2.1 a u (hu.trans (Finset.le_sup (Finset.mem_univ a))))
              w (Nat.zero_le _)
        have hall_fw : ∀ᶠ v in 𝓝 vStar, ∀ a : Fin X.q, ∀ w ∈ wordsBetween (r + 1) 0 K,
            evalExpPoly le_rfl (tangWord X.h w (X.f a))
              (Fin.append p (Fin.append (φ v) v)) = 0 :=
          ((Finset.eventually_all Finset.univ).mpr fun a _ ↦
            (Finset.eventually_all (wordsBetween (r + 1) 0 K)).mpr fun w _ ↦
              hchart_fw a w).mono fun _ h a ↦ h a (Finset.mem_univ a)
        have hcont_chart : ContinuousAt (fun v ↦ Fin.append (φ v) v) vStar :=
          happ_pair_cont.continuousAt.comp (hφ_an.continuousAt.prodMk continuousAt_id)
        have hcube_ev : ∀ᶠ v in 𝓝 vStar, Fin.append (φ v) v ∈ wOpenCube (k + (r + 1)) :=
          hcont_chart.eventually ((isOpen_wOpenCube _).mem_nhds
            (by simpa [hφ0, ← hyStar_split] using hcube_yStar))
        have hg_ev : ∀ᶠ v in 𝓝 vStar, ∀ b : Fin X.s,
            0 < evalExpPoly le_rfl (X.g b) (Fin.append p (Fin.append (φ v) v)) :=
          ((Finset.eventually_all Finset.univ).mpr fun b _ ↦
            (analyticAt_evalExpPoly_chart (X.g b) p hφ_an).continuousAt.eventually
              (isOpen_Ioi.mem_nhds (by simpa [hφ0, ← hyStar_split] using hg_yStar b))).mono
            fun _ h b ↦ h b (Finset.mem_univ b)
        filter_upwards [hcube_ev, hφ_h, hall_fw, hg_ev] with v hc hh hfw hgv
        refine ⟨wOpenCube_subset_unitCube _ hc, hh, fun a u hu ↦ ?_, fun b ↦ (hgv b).le⟩
        exact hfw a u (mem_wordsBetween_iff.mpr ⟨Nat.zero_le _, hu⟩)
      -- Since `yStar` maximizes `Gpoly(p, ·)` on `Kp`, `D_j(Gpoly)(p, yStar) = 0` for all `j`.
      have hDG_zero : ∀ j : Fin (r + 1),
          evalExpPoly le_rfl (tangOp X.h j Gpoly) (Fin.append p (Fin.append uStar vStar)) = 0 := by
        intro j
        have hmax_v : IsLocalMax
            (fun v ↦ evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append (φ v) v))) vStar :=
          hchart_Kp.mono fun v hv ↦ by simpa [hφ0, ← hyStar_split] using hyStar_max hv
        exact hφ_stat Gpoly j (IsLocalMax.fderiv_eq_zero hmax_v)
      -- Crucial contradiction: NOT ALL `tangWord X.h w Gpoly` (`1 ≤ |w| ≤ K'`) vanish at `yStar`!
      have hex_G : ∃ u : List (Fin (r + 1)), 1 ≤ u.length ∧ u.length ≤ K' ∧
          evalExpPoly le_rfl (tangWord X.h u Gpoly)
            (Fin.append p (Fin.append uStar vStar)) ≠ 0 := by
        by_contra hall_G
        push Not at hall_G
        let cStar : ℝ := evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append uStar vStar))
        have hcStar_pos : 0 < cStar := by simpa [cStar, ← hyStar_split] using hG_yStar_pos
        -- Compact set `W₀ ⊆ unitCube (k + (r + 1))` where `h = 0`, `G = cStar`, `D^u G = 0`.
        let W0 : Set (Fin (k + (r + 1)) → ℝ) :=
          {y | y ∈ unitCube (k + (r + 1)) ∧
            (∀ i : Fin k, evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0) ∧
            evalExpPoly le_rfl Gpoly (Fin.append p y) = cStar ∧
            (∀ u : List (Fin (r + 1)), 1 ≤ u.length → u.length ≤ K' →
              evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p y) = 0)}
        have hW0_compact : IsCompact W0 := by
          have hcont_app : Continuous (fun y : Fin (k + (r + 1)) → ℝ ↦ Fin.append p y) :=
            continuous_pi fun idx ↦ Fin.addCases (fun _ ↦ by simpa using continuous_const)
              (fun l ↦ by simpa using continuous_apply l) idx
          have hcp_cube : IsCompact (unitCube (k + (r + 1))) := by
            rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
          have hW0_eq : W0 = unitCube (k + (r + 1)) ∩
              (⋂ i : Fin k, {y | evalExpPoly le_rfl (X.h i) (Fin.append p y) = 0}) ∩
              {y | evalExpPoly le_rfl Gpoly (Fin.append p y) = cStar} ∩
              (⋂ u : List (Fin (r + 1)), ⋂ _ : 1 ≤ u.length, ⋂ _ : u.length ≤ K',
                {y | evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p y) = 0}) := by
            ext y; simp only [W0, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
          have hcl : IsClosed W0 := by
            rw [hW0_eq]
            exact (((hcp_cube.isClosed.inter
              (isClosed_iInter fun i ↦ isClosed_eq
                ((contDiff_evalExpPoly le_rfl (X.h i)).continuous.comp hcont_app)
                continuous_const)).inter
              (isClosed_eq hG_cont continuous_const)).inter
              (isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
                isClosed_eq ((contDiff_evalExpPoly le_rfl
                  (tangWord X.h u Gpoly)).continuous.comp hcont_app)
                  continuous_const))
          exact hcp_cube.of_isClosed_subset hcl (fun _ hy ↦ hy.1)
        have hW0_ne : W0.Nonempty := ⟨Fin.append uStar vStar,
          by simpa [← hyStar_split] using hyStar_Kp.1, hyStar_locus.2.1, rfl, hall_G⟩
        -- Maximize the first free coordinate `v_0` on `W0`!
        let coord0 : (Fin (k + (r + 1)) → ℝ) → ℝ := fun y ↦ y (Fin.natAdd k 0)
        obtain ⟨ym, hym_W0, hym_max⟩ :=
          hW0_compact.exists_isMaxOn hW0_ne (continuous_apply (Fin.natAdd k 0)).continuousOn
        have hGm_pos : 0 < evalExpPoly le_rfl Gpoly (Fin.append p ym) :=
          hym_W0.2.2.1.symm ▸ hcStar_pos
        have hdet_m : evalExpPoly le_rfl (uJacDet X.h) (Fin.append p ym) ≠ 0 := fun h0 ↦ by
          rw [hG_eval, h0] at hGm_pos; simp at hGm_pos
        have hcube_m : ym ∈ wOpenCube (k + (r + 1)) := by
          rw [mem_wUnitCube_iff]
          intro l
          have hl := (mem_unitCube_iff.mp hym_W0.1) l
          have hne : 1 - (ym l) ^ 2 ≠ 0 := fun h0 ↦ by
            have hp0 : ∏ l' : Fin (k + (r + 1)), (1 - (ym l') ^ 2) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ l) h0
            rw [hG_eval, hp0] at hGm_pos; simp at hGm_pos
          exact ⟨lt_of_le_of_ne hl.1 (fun h ↦ hne (by rw [← h]; norm_num)),
            lt_of_le_of_ne hl.2 (fun h ↦ hne (by rw [h]; norm_num))⟩
        let um : Fin k → ℝ := ym ∘ Fin.castAdd (r + 1)
        let vm : Fin (r + 1) → ℝ := ym ∘ Fin.natAdd k
        have hym_split : ym = Fin.append um vm := by
          ext l; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) l <;> simp [um, vm]
        rw [hym_split] at hdet_m hym_W0
        obtain ⟨ψ, hψ_an, hψ0, hψ_h, _, hψ_const, _⟩ :=
          exists_ift_chart_evalExpPoly X.h p um vm hym_W0.2.1 hdet_m
        have hvan_all_G : ∀ w : List (Fin (r + 1)), w ≠ [] →
            evalExpPoly le_rfl (tangWord X.h w Gpoly) (Fin.append p (Fin.append um vm)) = 0 := by
          intro w hw
          have hw1 : 1 ≤ w.length := List.length_pos_iff.mpr hw
          exact hK'_stab (Fin.append p (Fin.append um vm))
            (wOpenCube_subset_unitCube _
              (openUnitCube_append_iff.mpr ⟨hp_cube, by simpa [← hym_split] using hcube_m⟩))
            hym_W0.2.2.2 w hw1
        obtain ⟨hG_const0, hD_zero_ev⟩ := hψ_const Gpoly hvan_all_G
        have hG_const : ∀ᶠ v in 𝓝 vm,
            evalExpPoly le_rfl Gpoly (Fin.append p (Fin.append (ψ v) v)) = cStar :=
          hG_const0.mono fun _ hv ↦ hv.trans hym_W0.2.2.1
        have hall_DG : ∀ᶠ v in 𝓝 vm, ∀ u ∈ wordsBetween (r + 1) 1 K',
            evalExpPoly le_rfl (tangWord X.h u Gpoly) (Fin.append p (Fin.append (ψ v) v)) = 0 :=
          (Finset.eventually_all (wordsBetween (r + 1) 1 K')).mpr fun u hu ↦
            hD_zero_ev u (mem_wordsBetween_iff.mp hu).1
        have hcont_ψ : ContinuousAt (fun v ↦ Fin.append (ψ v) v) vm :=
          happ_pair_cont.continuousAt.comp (hψ_an.continuousAt.prodMk continuousAt_id)
        have hcube_ψ : ∀ᶠ v in 𝓝 vm, Fin.append (ψ v) v ∈ wOpenCube (k + (r + 1)) :=
          hcont_ψ.eventually ((isOpen_wOpenCube _).mem_nhds
            (by simpa [hψ0, ← hym_split] using hcube_m))
        have hW0_ev : ∀ᶠ v in 𝓝 vm, Fin.append (ψ v) v ∈ W0 := by
          filter_upwards [hcube_ψ, hψ_h, hG_const, hall_DG] with v hc hh hG hDG
          exact ⟨wOpenCube_subset_unitCube _ hc, hh, hG,
            fun u hu1 hu2 ↦ hDG u (mem_wordsBetween_iff.mpr ⟨hu1, hu2⟩)⟩
        obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hW0_ev
        let vNext : Fin (r + 1) → ℝ := vm + (δ / 2) • Pi.single (0 : Fin (r + 1)) 1
        have hvNext_dist : dist vNext vm < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
            Pi.norm_single, norm_one, mul_one]
          linarith
        have hvNext_W0 : Fin.append (ψ vNext) vNext ∈ W0 := hδball hvNext_dist
        have hle : coord0 (Fin.append (ψ vNext) vNext) ≤ coord0 ym := hym_max hvNext_W0
        have hgt : coord0 ym < coord0 (Fin.append (ψ vNext) vNext) := by
          simp only [coord0, Fin.append_right, vNext, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_same, smul_eq_mul, mul_one, vm, Function.comp_apply]
          linarith
        linarith
      -- Pick a shortest word `umin` of length `≥ 1` with `tangWord X.h umin Gpoly ≠ 0` at `yStar`.
      obtain ⟨u0, hu0_ge, hu0_le, hu0_ne⟩ := hex_G
      let SlenG : Set ℕ := {n | 1 ≤ n ∧ ∃ u' : List (Fin (r + 1)), u'.length = n ∧
        evalExpPoly le_rfl (tangWord X.h u' Gpoly) (Fin.append p (Fin.append uStar vStar)) ≠ 0}
      have hSlenG_ne : SlenG.Nonempty := ⟨u0.length, hu0_ge, u0, rfl, hu0_ne⟩
      let nminG := Nat.find hSlenG_ne
      obtain ⟨hnminG_ge, uminG, huminG_len, huminG_ne⟩ := Nat.find_spec hSlenG_ne
      have hnminG_le : nminG ≤ K' :=
        (Nat.find_min' hSlenG_ne ⟨hu0_ge, u0, rfl, hu0_ne⟩).trans hu0_le
      cases huminG : uminG with
      | nil => simp [huminG] at huminG_len; omega
      | cons j w =>
        have hw_ne_nil : w ≠ [] := by
          intro hw0
          rw [huminG, hw0] at huminG_ne
          exact huminG_ne (hDG_zero j)
        have hw_ge1 : 1 ≤ w.length := List.length_pos_iff.mpr hw_ne_nil
        have hw_lt : w.length < nminG := by dsimp only [nminG]; rw [← huminG_len, huminG]; simp
        have hw_zero : evalExpPoly le_rfl (tangWord X.h w Gpoly)
            (Fin.append p (Fin.append uStar vStar)) = 0 := by
          by_contra hne
          exact Nat.find_min hSlenG_ne hw_lt ⟨hw_ge1, w, rfl, hne⟩
        have hw_in : w ∈ wordsG := Finset.mem_toList.mpr
          (mem_wordsBetween_iff.mpr ⟨hw_ge1, by omega⟩)
        have hY_in : promoteRankPiece X j (tangWord X.h w Gpoly) ∈ L :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw_in,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
        exact Set.mem_iUnion₂.mpr ⟨_, hY_in,
          hlift_mem j (tangWord X.h w Gpoly) (Fin.append uStar vStar) hyStar_locus hw_zero
            (by simpa [huminG, tangWord_cons] using huminG_ne)⟩
  · -- Inclusion `⋃ Y ∈ L, Y.proj ⊆ X.proj`.
    intro p hp
    rcases Set.mem_iUnion₂.mp hp with ⟨Y, hYL, hpY⟩
    rcases List.mem_append.mp hYL with hF | hG
    · rcases List.mem_flatMap.mp hF with ⟨_, _, h1⟩
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
      exact proj_promoteRankPiece_subset X j _ hpY
    · rcases List.mem_flatMap.mp hG with ⟨_, _, h1⟩
      rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩
      exact proj_promoteRankPiece_subset X j _ hpY

private theorem exists_fullRank_of_rankPiece {P : ℕ} :
    ∀ (r k : ℕ) (X : RankPiece P k r),
      ∃ L : List (RankPiece P (k + r) 0),
        X.proj = ⋃ Y ∈ L, Y.proj
  | 0, k, X => ⟨[X], by ext p; simp⟩
  | r + 1, k, X => by
    obtain ⟨L1, hL1⟩ := exists_rank_step X
    choose L2 hL2 using fun Y : RankPiece P (k + 1) r ↦ exists_fullRank_of_rankPiece r (k + 1) Y
    let eCast : Fin (P + (((k + 1) + r) + 0)) ≃ Fin (P + ((k + (r + 1)) + 0)) :=
      Fin.castOrderIso (by omega) |>.toEquiv
    let castPiece (Z : RankPiece P ((k + 1) + r) 0) : RankPiece P (k + (r + 1)) 0 :=
      ⟨Z.q, Z.s, fun i ↦ renameExpPoly eCast (Z.h (Fin.cast (by omega) i)),
        fun a ↦ renameExpPoly eCast (Z.f a), fun b ↦ renameExpPoly eCast (Z.g b)⟩
    have hcast_proj : ∀ Z : RankPiece P ((k + 1) + r) 0, (castPiece Z).proj = Z.proj := by
      intro Z
      have heq_idx : ∀ i : Fin P, eCast (Fin.castAdd (((k + 1) + r) + 0) i) =
          Fin.castAdd ((k + (r + 1)) + 0) i := fun i ↦ by ext; rfl
      have hdet_eq : uJacDet (castPiece Z).h = renameExpPoly eCast (uJacDet Z.h) := by
        rw [uJacDet_def, uJacDet_def]
        let M : Matrix (Fin ((k + 1) + r)) (Fin ((k + 1) + r))
            (ExpPoly (P + (((k + 1) + r) + 0))) :=
          fun i j ↦ partialExpPoly (uIdx P ((k + 1) + r) 0 j) (Z.h i)
        change Matrix.det _ = (renameExpPoly eCast).toRingHom (Matrix.det M)
        rw [RingHom.map_det]
        let eFin : Fin (k + (r + 1)) ≃ Fin ((k + 1) + r) :=
          (Fin.castOrderIso (by omega)).toEquiv
        rw [← Matrix.det_reindex_self eFin.symm]
        congr 1; apply Matrix.ext; intro a b
        have hu : uIdx P (k + (r + 1)) 0 b = eCast (uIdx P ((k + 1) + r) 0 (eFin b)) := by
          ext; simp [uIdx_def, eCast, eFin]
        change partialExpPoly (uIdx P (k + (r + 1)) 0 b)
            (renameExpPoly eCast (Z.h (eFin a))) = renameExpPoly eCast (M (eFin a) (eFin b))
        rw [hu, partialExpPoly_renameExpPoly]
      ext p
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨fun l ↦ y (Fin.cast (by omega) l), ?_⟩
        have hcomp : Fin.append p y ∘ eCast =
            Fin.append p (fun l ↦ y (Fin.cast (by omega) l)) := by
          ext idx
          refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
          · rw [Function.comp_apply, heq_idx i, Fin.append_left, Fin.append_left]
          · simp only [Function.comp_apply, Fin.append_right]
            have : eCast (Fin.natAdd P t) = Fin.natAdd P (Fin.cast (by omega) t) := by
              ext; simp [eCast]
            rw [this, Fin.append_right]
        have hc : Fin.append p (fun l ↦ y (Fin.cast (by omega) l)) ∈
            wOpenCube (P + (((k + 1) + r) + 0)) := by
          rw [← hcomp, mem_wUnitCube_iff]
          intro i; exact mem_wUnitCube_iff.mp hy.1 (eCast i)
        refine ⟨hc, fun i ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
        · have := hy.2.1 (Fin.cast (by omega) i)
          simpa [castPiece, evalExpPoly_renameExpPoly, hcomp] using this
        · have := hy.2.2.1
          simpa [hdet_eq, evalExpPoly_renameExpPoly, hcomp] using this
        · simpa [castPiece, evalExpPoly_renameExpPoly, hcomp] using hy.2.2.2.1 a
        · simpa [castPiece, evalExpPoly_renameExpPoly, hcomp] using hy.2.2.2.2 b
      · rintro ⟨y, hy⟩
        let y' : Fin ((k + (r + 1)) + 0) → ℝ := fun l ↦ y (Fin.cast (by omega) l)
        refine ⟨y', ?_⟩
        have hcomp : Fin.append p y' ∘ eCast = Fin.append p y := by
          ext idx
          refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) idx
          · rw [Function.comp_apply, heq_idx i, Fin.append_left, Fin.append_left]
          · simp only [Function.comp_apply, Fin.append_right]
            have : eCast (Fin.natAdd P t) = Fin.natAdd P (Fin.cast (by omega) t) := by
              ext; simp [eCast]
            rw [this, Fin.append_right]; rfl
        have hc : Fin.append p y' ∈ wOpenCube (P + ((k + (r + 1)) + 0)) := by
          rw [mem_wUnitCube_iff]
          intro i
          have := mem_wUnitCube_iff.mp hy.1 (eCast.symm i)
          simpa [← hcomp] using this
        refine ⟨hc, fun i ↦ ?_, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
        · dsimp only [castPiece]; rw [evalExpPoly_renameExpPoly, hcomp]
          exact hy.2.1 (Fin.cast (by omega) i)
        · rw [hdet_eq, evalExpPoly_renameExpPoly, hcomp]; exact hy.2.2.1
        · dsimp only [castPiece]; rw [evalExpPoly_renameExpPoly, hcomp]; exact hy.2.2.2.1 a
        · dsimp only [castPiece]; rw [evalExpPoly_renameExpPoly, hcomp]; exact hy.2.2.2.2 b
    refine ⟨L1.flatMap fun Y ↦ (L2 Y).map castPiece, ?_⟩
    rw [hL1]
    ext p
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨Y, hY, hpY⟩
      rw [hL2 Y] at hpY
      rcases Set.mem_iUnion₂.mp hpY with ⟨Z, hZ, hpZ⟩
      exact ⟨castPiece Z, ⟨Y, hY, Z, hZ, rfl⟩, (hcast_proj Z).symm ▸ hpZ⟩
    · rintro ⟨_, ⟨Y, hY, Z, hZ, rfl⟩, hpZ⟩
      refine ⟨Y, hY, ?_⟩
      rw [hL2 Y]
      exact Set.mem_iUnion₂.mpr ⟨Z, hZ, (hcast_proj Z) ▸ hpZ⟩

/-! ### Section 4: 1D Tangential Cut into Isolated and Smooth Curve Pieces -/

/-- The `m × m` fiber Jacobian determinant polynomial `det(∂H / ∂y)` on `Fin ((n + 1) + m)`. -/
noncomputable def fiberJacDet {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) :
    MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ :=
  Matrix.det fun i j : Fin m ↦ partialExpPoly (Fin.natAdd (n + 1) j) (H i)

lemma fiberJacDet_def {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) :
    fiberJacDet H =
      Matrix.det fun i j : Fin m ↦ partialExpPoly (Fin.natAdd (n + 1) j) (H i) := rfl

/-- A basic open-cube exponential system in `Fin ((n + 1) + m) → ℝ` carrying `m` fiber equations
with nonzero `m × m` fiber Jacobian `fiberJacDet H`. -/
structure SmoothCurvePiece (n m : ℕ) where
  /-- Number of auxiliary vanishing equations `F`. -/
  q : ℕ
  /-- Number of strict positivity constraints `G`. -/
  r : ℕ
  /-- The `m` nonsingular fiber-defining exponential polynomials. -/
  H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ
  /-- Auxiliary vanishing exponential polynomials. -/
  F : Fin q → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ
  /-- Strictly positive exponential polynomials. -/
  G : Fin r → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ

/-- The open-cube solution locus of a `SmoothCurvePiece n m`. -/
def SmoothCurvePiece.locus {n m : ℕ} (Y : SmoothCurvePiece n m) :
    Set (Fin ((n + 1) + m) → ℝ) :=
  {z | z ∈ wOpenCube ((n + 1) + m) ∧
    (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) z = 0) ∧
    evalExpPoly le_rfl (fiberJacDet Y.H) z ≠ 0 ∧
    (∀ a : Fin Y.q, evalExpPoly le_rfl (Y.F a) z = 0) ∧
    (∀ b : Fin Y.r, 0 < evalExpPoly le_rfl (Y.G b) z)}

lemma SmoothCurvePiece.locus_def {n m : ℕ} (Y : SmoothCurvePiece n m) :
    Y.locus = {z | z ∈ wOpenCube ((n + 1) + m) ∧
      (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) z = 0) ∧
      evalExpPoly le_rfl (fiberJacDet Y.H) z ≠ 0 ∧
      (∀ a : Fin Y.q, evalExpPoly le_rfl (Y.F a) z = 0) ∧
      (∀ b : Fin Y.r, 0 < evalExpPoly le_rfl (Y.G b) z)} := rfl

@[simp] lemma SmoothCurvePiece.mem_locus_iff {n m : ℕ} (Y : SmoothCurvePiece n m)
    {z : Fin ((n + 1) + m) → ℝ} :
    z ∈ Y.locus ↔
      z ∈ wOpenCube ((n + 1) + m) ∧
      (∀ i : Fin m, evalExpPoly le_rfl (Y.H i) z = 0) ∧
      evalExpPoly le_rfl (fiberJacDet Y.H) z ≠ 0 ∧
      (∀ a : Fin Y.q, evalExpPoly le_rfl (Y.F a) z = 0) ∧
      (∀ b : Fin Y.r, 0 < evalExpPoly le_rfl (Y.G b) z) := Iff.rfl

/-- Specialize the first `n` variables of an exponential polynomial on `Fin (n + k)` at `x`. -/
private noncomputable def specializeExpPoly {n k : ℕ} (x : Fin n → ℝ)
    (P : ExpPoly (n + k)) : ExpPoly k :=
  MvPolynomial.aeval
    (Sum.elim
      (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) (fun j ↦ MvPolynomial.X (Sum.inl j)))
      (Fin.addCases (fun i ↦ MvPolynomial.C (Real.exp (x i)))
        (fun j ↦ MvPolynomial.X (Sum.inr j)))) P

private lemma evalExpPoly_specializeExpPoly {n k : ℕ} (x : Fin n → ℝ)
    (P : ExpPoly (n + k)) (w : Fin k → ℝ) :
    evalExpPoly le_rfl (specializeExpPoly x P) w = evalExpPoly le_rfl P (Fin.append x w) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeExpPoly, evalExpPoly_C]
  | add p q ihp ihq =>
    simp only [specializeExpPoly, map_add, evalExpPoly_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p s ihp =>
    simp only [specializeExpPoly, map_mul, evalExpPoly_mul] at ihp ⊢
    rw [ihp]; congr 1
    rcases s with idx | idx
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
        simp [evalExpPoly_C, evalExpPoly_X_inl]
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_left, evalExpPoly_C,
          evalExpPoly_X_inr, Fin.eta, Fin.append_left]
      · simp only [MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_right, evalExpPoly_X_inr,
          Fin.eta, Fin.append_right]

private lemma totalDegree_specializeExpPoly_le {n k : ℕ} (x : Fin n → ℝ) (P : ExpPoly (n + k)) :
    (specializeExpPoly x P).totalDegree ≤ P.totalDegree := by
  classical
  let φ : Fin (n + k) ⊕ Fin (n + k) → ExpPoly k :=
    Sum.elim
      (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) (fun j ↦ MvPolynomial.X (Sum.inl j)))
      (Fin.addCases (fun i ↦ MvPolynomial.C (Real.exp (x i)))
        (fun j ↦ MvPolynomial.X (Sum.inr j)))
  have hdeg_φ : ∀ s, (φ s).totalDegree ≤ 1 := fun s ↦ by
    rcases s with idx | idx <;>
      refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) idx <;>
      simp [φ, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  change (MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ s, (φ s ^ d s).totalDegree
      ≤ ∑ s, d s * (φ s).totalDegree :=
        Finset.sum_le_sum fun s _ ↦ MvPolynomial.totalDegree_pow (φ s) (d s)
    _ ≤ ∑ s, d s * 1 :=
        Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left (d s) (hdeg_φ s)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum_fintype]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd

private lemma partialExpPoly_specializeExpPoly {n k : ℕ} (x : Fin n → ℝ)
    (j : Fin k) (P : ExpPoly (n + k)) :
    partialExpPoly j (specializeExpPoly x P) =
      specializeExpPoly x (partialExpPoly (Fin.natAdd n j) P) := by
  have hadd : ∀ A B : ExpPoly (n + k),
      specializeExpPoly x (A + B) = specializeExpPoly x A + specializeExpPoly x B :=
    fun A B ↦ map_add _ A B
  have hmul : ∀ A B : ExpPoly (n + k),
      specializeExpPoly x (A * B) = specializeExpPoly x A * specializeExpPoly x B :=
    fun A B ↦ map_mul _ A B
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeExpPoly, partialExpPoly_def]
  | add p q ihp ihq => rw [hadd, partialExpPoly_add, partialExpPoly_add, hadd, ihp, ihq]
  | mul_X p s ihp =>
    rw [hmul, partialExpPoly_mul, partialExpPoly_mul, hadd, hmul, hmul, ihp]
    have hX : partialExpPoly j (specializeExpPoly x (MvPolynomial.X s)) =
        specializeExpPoly x (partialExpPoly (Fin.natAdd n j) (MvPolynomial.X s)) := by
      have hnat : (⟨(Fin.natAdd n j).val, lt_of_lt_of_le (Fin.natAdd n j).isLt le_rfl⟩ :
          Fin (n + k)) = Fin.natAdd n j := by ext; rfl
      rcases s with idx | idx
      · refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) idx
        · have hne : Fin.castAdd k i ≠ Fin.natAdd n j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [specializeExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X, hne]
        · by_cases hjj : j' = j
          · subst hjj; simp [specializeExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X]
          · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h ↦
              hjj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [specializeExpPoly, partialExpPoly_def, MvPolynomial.pderiv_X, hjj, hne]
      · rw [partialExpPoly_def, partialExpPoly_def]
        simp only [Fin.is_lt, ↓reduceDIte, hnat, Fin.eta]
        refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) idx
        · have hne : Fin.castAdd k i ≠ Fin.natAdd n j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [specializeExpPoly, MvPolynomial.pderiv_X, hne]
        · by_cases hjj : j' = j
          · subst hjj; simp [specializeExpPoly, MvPolynomial.pderiv_X]
          · have hne : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h ↦
              hjj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
            simp [specializeExpPoly, MvPolynomial.pderiv_X, hjj, hne]
    rw [hX]

/-- Uniform finiteness of fibers of a nonsingular `k × k` exponential system over `Fin n → ℝ`. -/
private lemma exists_uniform_finite_nonsingular_fiber {n k : ℕ}
    (H : Fin k → ExpPoly (n + k)) :
    ∃ K : ℕ, ∀ x : Fin n → ℝ,
      let Zx : Set (Fin k → ℝ) :=
        {w | (∀ i, evalExpPoly le_rfl (H i) (Fin.append x w) = 0) ∧
          (Matrix.det fun i j : Fin k ↦
            evalExpPoly le_rfl (partialExpPoly (Fin.natAdd n j) (H i)) (Fin.append x w)) ≠ 0}
      Zx.Finite ∧ Zx.ncard ≤ K := by
  let d : ℕ := Finset.univ.sup fun i : Fin k ↦ (H i).totalDegree
  obtain ⟨K, hK⟩ := exists_khovanskii_nonsingular_bound k k d le_rfl
  refine ⟨K, fun x ↦ ?_⟩
  let Hx : Fin k → ExpPoly k := fun i ↦ specializeExpPoly x (H i)
  have hdeg : ∀ i, (Hx i).totalDegree ≤ d := fun i ↦
    (totalDegree_specializeExpPoly_le x (H i)).trans
      (Finset.le_sup (f := fun i : Fin k ↦ (H i).totalDegree) (Finset.mem_univ i))
  have hZeq : {w : Fin k → ℝ | (∀ i, evalExpPoly le_rfl (Hx i) w = 0) ∧
        (expJacobian le_rfl Hx w).det ≠ 0} =
      {w : Fin k → ℝ | (∀ i, evalExpPoly le_rfl (H i) (Fin.append x w) = 0) ∧
        (Matrix.det fun i j : Fin k ↦
          evalExpPoly le_rfl (partialExpPoly (Fin.natAdd n j) (H i)) (Fin.append x w)) ≠ 0} := by
    ext w
    simp only [Set.mem_ofPred_eq, Hx, evalExpPoly_specializeExpPoly, expJacobian_def,
      partialExpPoly_specializeExpPoly]
    rfl
  dsimp only
  rw [← hZeq]
  exact hK Hx hdeg

/-- Bijection re-indexing `Fin ((n + 1) + m)` (`(x, s, y)`) as `Fin (n + (m + 1))` (`(x, y, s)`). -/
private def swapSEquiv (n m : ℕ) : Fin ((n + 1) + m) ≃ Fin (n + (m + 1)) :=
  (finSumFinEquiv (m := n + 1) (n := m)).symm.trans
    ((((finSumFinEquiv (m := n) (n := 1)).symm.sumCongr (Equiv.refl (Fin m))).trans
      ((Equiv.sumAssoc (Fin n) (Fin 1) (Fin m)).trans
        ((Equiv.refl (Fin n)).sumCongr (Equiv.sumComm (Fin 1) (Fin m))))).trans
      (((Equiv.refl (Fin n)).sumCongr (finSumFinEquiv (m := m) (n := 1))).trans
        (finSumFinEquiv (m := n) (n := m + 1))))

private lemma swapSEquiv_x (n m : ℕ) (i : Fin n) :
    swapSEquiv n m (Fin.castAdd m i.castSucc) = Fin.castAdd (m + 1) i := by
  have h1 : (finSumFinEquiv (m := n) (n := 1)).symm i.castSucc = Sum.inl i :=
    (Equiv.symm_apply_eq _).mpr (by ext; simp [finSumFinEquiv_apply_left])
  simp only [swapSEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, h1, Equiv.sumAssoc_apply_inl_inl, Equiv.refl_apply,
    finSumFinEquiv_apply_left]

private lemma swapSEquiv_s (n m : ℕ) :
    swapSEquiv n m (Fin.castAdd m (Fin.last n)) = vIdx n m 1 0 := by
  have h1 : (finSumFinEquiv (m := n) (n := 1)).symm (Fin.last n) = Sum.inr 0 :=
    (Equiv.symm_apply_eq _).mpr (by ext; simp [finSumFinEquiv_apply_right])
  simp only [swapSEquiv, vIdx_def, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, h1, Equiv.sumAssoc_apply_inl_inr, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.map_inr, finSumFinEquiv_apply_right]

private lemma swapSEquiv_y (n m : ℕ) (j : Fin m) :
    swapSEquiv n m (Fin.natAdd (n + 1) j) = uIdx n m 1 j := by
  simp [swapSEquiv, uIdx_def, finSumFinEquiv]

private lemma append_snoc_comp_swapSEquiv_symm {n m : ℕ} (x : Fin n → ℝ) (s : ℝ)
    (y : Fin m → ℝ) :
    Fin.append (Fin.snoc x s) y ∘ (swapSEquiv n m).symm =
      Fin.append x (Fin.append y ![s]) := by
  ext idx
  obtain ⟨a, rfl⟩ := (swapSEquiv n m).surjective idx
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) a
  · refine Fin.lastCases ?_ (fun i ↦ ?_) u
    · rw [Fin.append_left, Fin.snoc_last, swapSEquiv_s, vIdx_def, Fin.append_right,
        Fin.append_right]
      rfl
    · rw [Fin.append_left, Fin.snoc_castSucc, swapSEquiv_x, Fin.append_left]
  · rw [Fin.append_right, swapSEquiv_y, uIdx_def, Fin.append_right, Fin.append_left]

/-- **Smooth Curve & Isolated Decomposition of Basic Exponential Open-Cube Sets**:
every basic open-cube exponential set projection `E = π_{n+1}(X)` splits as `B₀ ∪ ⋃ l, π_{n+1}(Y l)`
where `B₀` is existentially `rexp`-definable with uniformly finite 1D slices (`≤ K₀`) and every
`Y l : SmoothCurvePiece n m` satisfies local real-analytic propagation along `s`. -/
theorem exists_smoothCurve_decomp_of_isBasicExpOpenCubeSet {n m : ℕ}
    {X : Set (Fin ((n + 1) + m) → ℝ)} (hX : IsBasicExpOpenCubeSet X) :
    let E : Set (Fin (n + 1) → ℝ) := {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ X}
    ∃ (B₀ : Set (Fin (n + 1) → ℝ)) (K₀ : ℕ) (L : ℕ) (Y : Fin L → SmoothCurvePiece n m),
      IsExistentialDefinableIn rexpFunctionFamily B₀ ∧
      (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B₀}).Finite ∧
        ({s : ℝ | Fin.snoc x s ∈ B₀}).ncard ≤ K₀) ∧
      (∀ (l : Fin L) (x : Fin n → ℝ) (s₀ : ℝ) (y₀ : Fin m → ℝ),
        Fin.append (Fin.snoc x s₀) y₀ ∈ (Y l).locus →
        ∃ γ : ℝ → Fin m → ℝ, AnalyticAt ℝ γ s₀ ∧ γ s₀ = y₀ ∧
          ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ (Y l).locus) ∧
      E = B₀ ∪ ⋃ l : Fin L,
        {z : Fin (n + 1) → ℝ | ∃ y : Fin m → ℝ, Fin.append z y ∈ (Y l).locus} := by
  classical
  rcases (isBasicExpOpenCubeSet_def X).mp hX with ⟨p, q, P, Q, rfl⟩
  -- Step 1: Represent `X` as a rank-0 piece `X0 : RankPiece (n + 1) 0 m` and cut to full rank `m`.
  let e0 : Fin ((n + 1) + m) ≃ Fin ((n + 1) + (0 + m)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let X0 : RankPiece (n + 1) 0 m :=
    ⟨p, q, Fin.elim0, fun i ↦ renameExpPoly e0 (P i), fun j ↦ renameExpPoly e0 (Q j)⟩
  have hX0_proj : X0.proj = {z : Fin (n + 1) → ℝ | ∃ y : Fin m → ℝ,
      Fin.append z y ∈ wOpenCube ((n + 1) + m) ∧
        (∀ i, evalExpPoly le_rfl (P i) (Fin.append z y) = 0) ∧
        (∀ j, 0 < evalExpPoly le_rfl (Q j) (Fin.append z y))} := by
    ext z
    simp only [RankPiece.proj, RankPiece.locus, Set.mem_ofPred_eq]
    have hdet1 : uJacDet X0.h = 1 := by rw [uJacDet_def]; exact Matrix.det_fin_zero
    have he0_app : ∀ y : Fin (0 + m) → ℝ,
        Fin.append z y ∘ e0 = Fin.append z (fun j ↦ y (Fin.cast (by omega) j)) := fun y ↦ by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · have : e0 (Fin.castAdd m i) = Fin.castAdd (0 + m) i := by ext; rfl
        simp [this]
      · have : e0 (Fin.natAdd (n + 1) j) = Fin.natAdd (n + 1) (Fin.cast (by omega) j) := by
          ext; simp [e0]
        simp [this]
    constructor
    · rintro ⟨y, hc, _, _, hf, hg⟩
      refine ⟨fun j ↦ y (Fin.cast (by omega) j), ?_, ?_, ?_⟩
      · rw [← he0_app y, mem_wUnitCube_iff]; intro i; exact mem_wUnitCube_iff.mp hc (e0 i)
      · intro i; simpa [X0, evalExpPoly_renameExpPoly, he0_app y] using hf i
      · intro j; simpa [X0, evalExpPoly_renameExpPoly, he0_app y] using hg j
    · rintro ⟨y, hc, hP, hQ⟩
      let y' : Fin (0 + m) → ℝ := fun j ↦ y (Fin.cast (by omega) j)
      have hcomp : Fin.append z y' ∘ e0 = Fin.append z y := by
        rw [he0_app y']; rfl
      refine ⟨y', ?_, fun i ↦ Fin.elim0 i, ?_, ?_, ?_⟩
      · rw [mem_wUnitCube_iff]; intro u
        simpa [← hcomp] using mem_wUnitCube_iff.mp hc (e0.symm u)
      · rw [hdet1, evalExpPoly_def, map_one]; exact one_ne_zero
      · intro i; simpa [X0, evalExpPoly_renameExpPoly, hcomp] using hP i
      · intro j; simpa [X0, evalExpPoly_renameExpPoly, hcomp] using hQ j
  obtain ⟨Lfull, hLfull⟩ := exists_fullRank_of_rankPiece m 0 X0
  -- Convert each full-rank `Z : RankPiece (n + 1) (0 + m) 0` to `SmoothCurvePiece n m` + 1D cut.
  let eBack : Fin ((n + 1) + ((0 + m) + 0)) ≃ Fin ((n + 1) + m) :=
    (Fin.castOrderIso (by omega)).toEquiv
  have hcut_one : ∀ Z : RankPiece (n + 1) (0 + m) 0,
      ∃ (Bz : Set (Fin (n + 1) → ℝ)) (Kz : ℕ) (Yz : SmoothCurvePiece n m),
        IsExistentialDefinableIn rexpFunctionFamily Bz ∧
        (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ Bz}).Finite ∧
          ({s : ℝ | Fin.snoc x s ∈ Bz}).ncard ≤ Kz) ∧
        (∀ (x : Fin n → ℝ) (s₀ : ℝ) (y₀ : Fin m → ℝ),
          Fin.append (Fin.snoc x s₀) y₀ ∈ Yz.locus →
          ∃ γ : ℝ → Fin m → ℝ, AnalyticAt ℝ γ s₀ ∧ γ s₀ = y₀ ∧
            ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ Yz.locus) ∧
        Z.proj = Bz ∪ {z : Fin (n + 1) → ℝ | ∃ y : Fin m → ℝ, Fin.append z y ∈ Yz.locus} := by
    intro Z
    let eS : Fin ((n + 1) + ((0 + m) + 0)) ≃ Fin (n + (m + 1)) := eBack.trans (swapSEquiv n m)
    let hS : Fin m → ExpPoly (n + (m + 1)) := fun i ↦ renameExpPoly eS (Z.h (Fin.cast (by omega) i))
    let fS : Fin Z.q → ExpPoly (n + (m + 1)) := fun a ↦ renameExpPoly eS (Z.f a)
    let gS : Fin Z.s → ExpPoly (n + (m + 1)) := fun b ↦ renameExpPoly eS (Z.g b)
    -- Uniform Noetherian order `K` for the single tangential operator `D_s = tangOp hS 0`.
    choose Ka _ hKa using fun a : Fin Z.q ↦ exists_tangWord_stabilize hS (fS a) 0 (Nat.zero_le 1)
    let K : ℕ := Finset.univ.sup Ka
    let DsIter (t : ℕ) (P : ExpPoly (n + (m + 1))) : ExpPoly (n + (m + 1)) :=
      tangWord hS (List.replicate t (0 : Fin 1)) P
    -- Pull back polynomials to `Fin ((n + 1) + m)` via `(swapSEquiv n m).symm`.
    let ePull : Fin (n + (m + 1)) ≃ Fin ((n + 1) + m) := (swapSEquiv n m).symm
    let Hpull : Fin m → ExpPoly ((n + 1) + m) := fun i ↦ renameExpPoly ePull (hS i)
    let Gpull : Fin Z.s → ExpPoly ((n + 1) + m) := fun b ↦ renameExpPoly ePull (gS b)
    let Fpull : Fin (Z.q * (K + 1)) → ExpPoly ((n + 1) + m) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      renameExpPoly ePull (DsIter p.2.val (fS p.1))
    let Yz : SmoothCurvePiece n m := ⟨Z.q * (K + 1), Z.s, Hpull, Fpull, Gpull⟩
    have hdet_pull : fiberJacDet Hpull = renameExpPoly ePull (uJacDet hS) := by
      rw [fiberJacDet_def, uJacDet_def]
      let M : Matrix (Fin m) (Fin m) (ExpPoly (n + (m + 1))) :=
        fun i j ↦ partialExpPoly (uIdx n m 1 j) (hS i)
      change Matrix.det _ = (renameExpPoly ePull).toRingHom (Matrix.det M)
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      have : Fin.natAdd (n + 1) j = ePull (uIdx n m 1 j) := by
        apply (swapSEquiv n m).injective
        simp [ePull, swapSEquiv_y]
      change partialExpPoly (Fin.natAdd (n + 1) j) (renameExpPoly ePull (hS i)) =
        renameExpPoly ePull (M i j)
      rw [this, partialExpPoly_renameExpPoly]
    have hdet_eS : uJacDet hS = renameExpPoly eS (uJacDet Z.h) := by
      rw [uJacDet_def, uJacDet_def]
      let M : Matrix (Fin (0 + m)) (Fin (0 + m)) (ExpPoly ((n + 1) + ((0 + m) + 0))) :=
        fun i j ↦ partialExpPoly (uIdx (n + 1) (0 + m) 0 j) (Z.h i)
      change Matrix.det _ = (renameExpPoly eS).toRingHom (Matrix.det M)
      rw [RingHom.map_det]
      let eM : Fin m ≃ Fin (0 + m) := (Fin.castOrderIso (by omega)).toEquiv
      rw [← Matrix.det_reindex_self eM.symm]
      congr 1; apply Matrix.ext; intro i j
      have hu : uIdx n m 1 j = eS (uIdx (n + 1) (0 + m) 0 (eM j)) := by
        have h1 : eBack (uIdx (n + 1) (0 + m) 0 (eM j)) = Fin.natAdd (n + 1) j := by
          ext; simp [eBack, uIdx_def, eM]
        simp only [eS, Equiv.trans_apply, h1, swapSEquiv_y]
      change partialExpPoly (uIdx n m 1 j) (renameExpPoly eS (Z.h (eM i))) =
        renameExpPoly eS (M (eM i) (eM j))
      rw [hu, partialExpPoly_renameExpPoly]
    -- Isolated pieces `B_{a, t}` (`a : Fin Z.q`, `t : Fin K`) where `DsIter t (fS a) = 0`,
    -- `DsIter (t + 1) (fS a) ≠ 0`, and `(x, y, s)` satisfies `hS = 0`, `uJacDet hS ≠ 0`, `gS > 0`.
    let IsoSet (a : Fin Z.q) (t : Fin K) : Set (Fin ((n + 1) + m) → ℝ) :=
      {z | z ∈ wOpenCube ((n + 1) + m) ∧
        (∀ i : Fin m, evalExpPoly le_rfl (Hpull i) z = 0) ∧
        (∀ a' : Fin Z.q, evalExpPoly le_rfl (renameExpPoly ePull (fS a')) z = 0) ∧
        evalExpPoly le_rfl (fiberJacDet Hpull) z ≠ 0 ∧
        (∀ b : Fin Z.s, 0 < evalExpPoly le_rfl (Gpull b) z) ∧
        evalExpPoly le_rfl (renameExpPoly ePull (DsIter t.val (fS a))) z = 0 ∧
        evalExpPoly le_rfl (renameExpPoly ePull (DsIter (t.val + 1) (fS a))) z ≠ 0}
    let Bpiece (a : Fin Z.q) (t : Fin K) : Set (Fin (n + 1) → ℝ) :=
      {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ IsoSet a t}
    have hIso_basic : ∀ a t, IsBasicExpOpenCubeSet (IsoSet a t) := fun a t ↦ by
      let eqs : Fin (m + Z.q + 1) → ExpPoly ((n + 1) + m) :=
        Fin.addCases (Fin.addCases Hpull (fun a' ↦ renameExpPoly ePull (fS a')))
          (fun _ ↦ renameExpPoly ePull (DsIter t.val (fS a)))
      let poss : Fin (Z.s + 2) → ExpPoly ((n + 1) + m) :=
        Fin.snoc (Fin.snoc Gpull ((fiberJacDet Hpull) ^ 2))
          ((renameExpPoly ePull (DsIter (t.val + 1) (fS a))) ^ 2)
      refine (isBasicExpOpenCubeSet_def _).mpr ⟨m + Z.q + 1, Z.s + 2, eqs, poss, Set.ext fun z ↦ ?_⟩
      simp only [IsoSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hH, hF, hdet, hG, ht0, ht1⟩
        refine ⟨hc, fun u ↦ ?_, fun v ↦ ?_⟩
        · refine Fin.addCases (fun u' ↦ Fin.addCases (fun i ↦ by simpa [eqs] using hH i)
              (fun a' ↦ by simpa [eqs] using hF a') u')
            (fun _ ↦ by simpa [eqs] using ht0) u
        · refine Fin.lastCases ?_ (fun v' ↦ Fin.lastCases ?_ (fun b ↦ ?_) v') v
          · simp only [poss, Fin.snoc_last, sq, evalExpPoly_mul]; exact mul_self_pos.mpr ht1
          · simp only [poss, Fin.snoc_castSucc, Fin.snoc_last, sq, evalExpPoly_mul]
            exact mul_self_pos.mpr hdet
          · simpa [poss] using hG b
      · rintro ⟨hc, heq, hpos⟩
        refine ⟨hc, fun i ↦ by simpa [eqs] using heq (Fin.castAdd 1 (Fin.castAdd Z.q i)),
          fun a' ↦ by simpa [eqs] using heq (Fin.castAdd 1 (Fin.natAdd m a')),
          ?_, fun b ↦ by simpa [poss] using hpos b.castSucc.castSucc,
          by simpa [eqs] using heq (Fin.natAdd (m + Z.q) 0), ?_⟩
        · have h := hpos (Fin.last Z.s).castSucc
          simp only [poss, Fin.snoc_castSucc, Fin.snoc_last, sq, evalExpPoly_mul] at h
          exact fun h0 ↦ by simp [h0] at h
        · have h := hpos (Fin.last (Z.s + 1))
          simp only [poss, Fin.snoc_last, sq, evalExpPoly_mul] at h
          exact fun h0 ↦ by simp [h0] at h
    have hBpiece_ex : ∀ a t, IsExistentialDefinableIn rexpFunctionFamily (Bpiece a t) := fun a t ↦
      (IsExistentialDefinableIn.of_isQFDefinableIn
        (isQFDefinableIn_rexp_of_isBasicExpOpenCubeSet (hIso_basic a t))).proj_append
    -- Uniform finiteness of `Bpiece a t` via `exists_uniform_finite_nonsingular_fiber`.
    have hBpiece_fin : ∀ a t, ∃ K_at : ℕ, ∀ x : Fin n → ℝ,
        ({s : ℝ | Fin.snoc x s ∈ Bpiece a t}).Finite ∧
        ({s : ℝ | Fin.snoc x s ∈ Bpiece a t}).ncard ≤ K_at := by
      intro a t
      let sys : Fin (m + 1) → ExpPoly (n + (m + 1)) :=
        Fin.snoc hS (DsIter t.val (fS a))
      obtain ⟨Kat, hKat⟩ := exists_uniform_finite_nonsingular_fiber sys
      refine ⟨Kat, fun x ↦ ?_⟩
      let Zx : Set (Fin (m + 1) → ℝ) :=
        {w | (∀ i, evalExpPoly le_rfl (sys i) (Fin.append x w) = 0) ∧
          (Matrix.det fun i j : Fin (m + 1) ↦
            evalExpPoly le_rfl (partialExpPoly (Fin.natAdd n j) (sys i)) (Fin.append x w)) ≠ 0}
      have hZx := hKat x
      have hsub : {s : ℝ | Fin.snoc x s ∈ Bpiece a t} ⊆
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) '' Zx := by
        rintro s ⟨y, hy⟩
        refine ⟨Fin.append y ![s], ⟨?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simpa [sys, evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm]
              using hy.2.2.2.2.2.1
          · simpa [sys, Hpull, evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm]
              using hy.2.1 i'
        · have hdet_eq : (Matrix.det fun i j : Fin (m + 1) ↦
              evalExpPoly le_rfl (partialExpPoly (Fin.natAdd n j) (sys i))
                (Fin.append x (Fin.append y ![s]))) =
              evalExpPoly le_rfl (DsIter (t.val +
                  1) (fS a)) (Fin.append x (Fin.append y ![s])) := by
            have hrep : DsIter (t.val + 1) (fS a) = tangOp hS 0 (DsIter t.val (fS a)) := by
              simp [DsIter, List.replicate_succ, tangWord_cons]
            rw [hrep, tangOp_def, evalExpPoly_def, RingHom.map_det]
            congr 1; ext i j
            have hj : Fin.natAdd n j =
                Fin.snoc (α := fun _ ↦ Fin (n + (m + 1))) (uIdx n m 1) (vIdx n m 1 0) j := by
              refine Fin.lastCases ?_ (fun c ↦ ?_) j
              · ext; simp [vIdx_def]
              · ext; simp [uIdx_def]
            rw [hj]
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simp [sys, tangRowMat_def, evalExpPoly_def]
            · simp [sys, tangRowMat_def, evalExpPoly_def]
          rw [hdet_eq]
          simpa [evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm]
            using hy.2.2.2.2.2.2
        · dsimp only
          have : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
          rw [this, Fin.append_right]; rfl
      exact ⟨(hZx.1.image _).subset hsub,
        (Set.ncard_le_ncard hsub (hZx.1.image _)).trans ((Set.ncard_image_le hZx.1).trans hZx.2)⟩
    choose Kat hKat using hBpiece_fin
    let Bz : Set (Fin (n + 1) → ℝ) := ⋃ p : Fin Z.q × Fin K, Bpiece p.1 p.2
    let Kz : ℕ := ∑ p : Fin Z.q × Fin K, Kat p.1 p.2
    have hBz_ex : IsExistentialDefinableIn rexpFunctionFamily Bz :=
      IsExistentialDefinableIn.iUnion _ fun p ↦ hBpiece_ex p.1 p.2
    have hBz_fin : ∀ x : Fin n → ℝ,
        ({s : ℝ | Fin.snoc x s ∈ Bz}).Finite ∧ ({s : ℝ | Fin.snoc x s ∈ Bz}).ncard ≤ Kz := by
      intro x
      have heq : {s : ℝ | Fin.snoc x s ∈ Bz} =
          ⋃ p : Fin Z.q × Fin K, {s : ℝ | Fin.snoc x s ∈ Bpiece p.1 p.2} := by
        ext s; simp [Bz]
      rw [heq]
      refine ⟨Set.finite_iUnion fun p ↦ (hKat p.1 p.2 x).1, ?_⟩
      have hcard : ∀ S : Finset (Fin Z.q × Fin K),
          (⋃ p ∈ S, {s : ℝ | Fin.snoc x s ∈ Bpiece p.1 p.2}).ncard ≤
            ∑ p ∈ S, Kat p.1 p.2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hbi : (⋃ p ∈ insert a s, {s' : ℝ | Fin.snoc x s' ∈ Bpiece p.1 p.2}) =
              {s' : ℝ | Fin.snoc x s' ∈ Bpiece a.1 a.2} ∪
                ⋃ p ∈ s, {s' : ℝ | Fin.snoc x s' ∈ Bpiece p.1 p.2} := by
            ext t; simp [Finset.mem_insert]
          rw [Finset.sum_insert ha, hbi]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hKat a.1 a.2 x).2 ih)
      simpa [Kz] using hcard Finset.univ
    -- Analytic local propagation along `s` for `Yz`.
    have hYz_prop : ∀ (x : Fin n → ℝ) (s₀ : ℝ) (y₀ : Fin m → ℝ),
        Fin.append (Fin.snoc x s₀) y₀ ∈ Yz.locus →
        ∃ γ : ℝ → Fin m → ℝ, AnalyticAt ℝ γ s₀ ∧ γ s₀ = y₀ ∧
          ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ Yz.locus := by
      intro x s₀ y₀ hy₀
      have hh0 : ∀ i : Fin m, evalExpPoly le_rfl (hS i) (Fin.append x (Fin.append y₀ ![s₀])) = 0 :=
        fun i ↦ by
          simpa [Yz, Hpull, evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm]
            using hy₀.2.1 i
      have hdet0 : evalExpPoly le_rfl (uJacDet hS) (Fin.append x (Fin.append y₀ ![s₀])) ≠ 0 := by
        simpa [Yz, hdet_pull, evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm]
          using hy₀.2.2.1
      obtain ⟨φ, hφ_an, hφ0, hφ_h, hφ_van, _, _⟩ :=
        exists_ift_chart_evalExpPoly hS x y₀ ![s₀] hh0 hdet0
      let toVec : ℝ → Fin 1 → ℝ := fun s ↦ ![s]
      have htoVec_an : AnalyticAt ℝ toVec s₀ :=
        AnalyticAt.pi fun i ↦ by fin_cases i; exact analyticAt_id
      let γ : ℝ → Fin m → ℝ := fun s ↦ φ (toVec s)
      have hγ_an : AnalyticAt ℝ γ s₀ := hφ_an.comp (f := toVec) (g := φ) htoVec_an
      have hγ0 : γ s₀ = y₀ := hφ0
      -- Every `DsIter t (fS a)` vanishes along `φ` near `![s₀]`.
      have hDs_ev : ∀ (a : Fin Z.q) (t : Fin (K + 1)), ∀ᶠ v in 𝓝 ![s₀],
          evalExpPoly le_rfl (DsIter t.val (fS a)) (Fin.append x (Fin.append (φ v) v)) = 0 := by
        intro a t
        refine hφ_van (fS a) (fun w ↦ ?_) (List.replicate t.val (0 : Fin 1))
        have hcube_s : Fin.append x (Fin.append y₀ ![s₀]) ∈ unitCube (n + (m + 1)) := by
          rw [← append_snoc_comp_swapSEquiv_symm, mem_unitCube_iff]
          intro i; exact mem_unitCube_iff.mp (wOpenCube_subset_unitCube _ hy₀.1) (ePull i)
        refine hKa a _ hcube_s (fun u _ hu ↦ ?_) w (Nat.zero_le _)
        have hu_rep : u = List.replicate u.length (0 : Fin 1) := by
          refine List.ext_get (by simp) fun i hi _ ↦ ?_
          simp [Fin.eq_zero]
        have hule : u.length < K + 1 :=
          Nat.lt_succ_of_le (hu.trans (Finset.le_sup (Finset.mem_univ a)))
        have hF := hy₀.2.2.2.1 (finProdFinEquiv (a, ⟨u.length, hule⟩))
        dsimp only [Yz, Fpull] at hF
        rw [Equiv.symm_apply_apply] at hF
        simpa [DsIter, ← hu_rep, evalExpPoly_renameExpPoly, ePull,
          append_snoc_comp_swapSEquiv_symm] using hF
      have hall_F : ∀ᶠ v in 𝓝 ![s₀], ∀ idx : Fin (Z.q * (K + 1)),
          evalExpPoly le_rfl (Fpull idx) (Fin.append (Fin.snoc x (v 0)) (φ v)) = 0 := by
        have h := (Finset.eventually_all Finset.univ).mpr fun p : Fin Z.q × Fin (K + 1) ↦
          fun _ ↦ hDs_ev p.1 p.2
        filter_upwards [h] with v hv idx
        let pr := finProdFinEquiv.symm idx
        have hv_eq : v = ![v 0] := by ext i; fin_cases i; rfl
        have hpr := hv pr (Finset.mem_univ _)
        dsimp only [Fpull, ePull]
        rw [evalExpPoly_renameExpPoly, append_snoc_comp_swapSEquiv_symm, ← hv_eq]
        exact hpr
      have hcont_z : ContinuousAt (fun s ↦ Fin.append (Fin.snoc x s) (γ s)) s₀ :=
        continuousAt_pi.mpr fun idx ↦ Fin.addCases
          (fun u ↦ Fin.lastCases
            (by simp only [Fin.append_left, Fin.snoc_last]; exact continuousAt_id)
            (fun _ ↦ by simp only [Fin.append_left, Fin.snoc_castSucc]; exact continuousAt_const) u)
          (fun j ↦ by
            simp only [Fin.append_right]
            exact (continuous_apply j).continuousAt.comp hγ_an.continuousAt) idx
      have hcube_ev : ∀ᶠ s in 𝓝 s₀, Fin.append (Fin.snoc x s) (γ s) ∈ wOpenCube ((n + 1) + m) :=
        hcont_z.eventually ((isOpen_wOpenCube _).mem_nhds (by simpa [hγ0] using hy₀.1))
      have hdet_ev : ∀ᶠ s in 𝓝 s₀,
          evalExpPoly le_rfl (fiberJacDet Hpull) (Fin.append (Fin.snoc x s) (γ s)) ≠ 0 :=
        ((contDiff_evalExpPoly le_rfl (fiberJacDet Hpull)).continuous.continuousAt.comp
          hcont_z).eventually_ne (by simpa [hγ0] using hy₀.2.2.1)
      have hG_ev : ∀ᶠ s in 𝓝 s₀, ∀ b : Fin Z.s,
          0 < evalExpPoly le_rfl (Gpull b) (Fin.append (Fin.snoc x s) (γ s)) :=
        ((Finset.eventually_all Finset.univ).mpr fun b _ ↦
          ((contDiff_evalExpPoly le_rfl (Gpull b)).continuous.continuousAt.comp hcont_z).eventually
            (isOpen_Ioi.mem_nhds (by simpa [hγ0] using hy₀.2.2.2.2 b))).mono
          fun _ h b ↦ h b (Finset.mem_univ b)
      have hpull_h : ∀ᶠ s in 𝓝 s₀, ∀ i : Fin m,
          evalExpPoly le_rfl (Hpull i) (Fin.append (Fin.snoc x s) (γ s)) = 0 := by
        filter_upwards [htoVec_an.continuousAt.eventually hφ_h] with s hs i
        simpa [Hpull, evalExpPoly_renameExpPoly, ePull, append_snoc_comp_swapSEquiv_symm,
          γ, toVec] using hs i
      have hpull_F : ∀ᶠ s in 𝓝 s₀, ∀ idx : Fin (Z.q * (K + 1)),
          evalExpPoly le_rfl (Fpull idx) (Fin.append (Fin.snoc x s) (γ s)) = 0 :=
        htoVec_an.continuousAt.eventually hall_F
      refine ⟨γ, hγ_an, hγ0, ?_⟩
      filter_upwards [hcube_ev, hpull_h, hdet_ev, hpull_F, hG_ev] with s hc hh hd hf hg
      exact ⟨hc, hh, hd, hf, hg⟩
    -- Exact coverage: `Z.proj = Bz ∪ π(Yz.locus)`.
    have hZ_eq : Z.proj = Bz ∪ {z : Fin (n + 1) → ℝ | ∃ y : Fin m → ℝ,
        Fin.append z y ∈ Yz.locus} := by
      have hcorr : ∀ (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ),
          Fin.append z (fun j : Fin ((0 + m) + 0) ↦ y (Fin.cast (by omega) j)) ∈ Z.locus ↔
          (Fin.append z y ∈ wOpenCube ((n + 1) + m) ∧
            (∀ i : Fin m, evalExpPoly le_rfl (Hpull i) (Fin.append z y) = 0) ∧
            evalExpPoly le_rfl (fiberJacDet Hpull) (Fin.append z y) ≠ 0 ∧
            (∀ a : Fin Z.q, evalExpPoly le_rfl (renameExpPoly ePull (fS a)) (Fin.append z y) = 0) ∧
            (∀ b : Fin Z.s, 0 < evalExpPoly le_rfl (Gpull b) (Fin.append z y))) := by
        intro z y
        have heS_comp : Fin.append z y ∘ ePull ∘ eS =
            Fin.append z (fun j : Fin ((0 + m) + 0) ↦ y (Fin.cast (by omega) j)) := by
          ext idx
          have he : ePull (eS idx) = eBack idx := by
            simp [ePull, eS]
          simp only [Function.comp_apply, he]
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · have h1 : eBack (Fin.castAdd ((0 + m) + 0) i) = Fin.castAdd m i := by ext; rfl
            rw [h1, Fin.append_left, Fin.append_left]
          · have h2 : eBack (Fin.natAdd (n + 1) j) =
                Fin.natAdd (n + 1) (Fin.cast (by omega) j) := by
              ext; simp [eBack]
            rw [h2, Fin.append_right, Fin.append_right]
        have heval_pull : ∀ P : ExpPoly ((n + 1) + ((0 + m) + 0)),
            evalExpPoly le_rfl (renameExpPoly ePull (renameExpPoly eS P)) (Fin.append z y) =
              evalExpPoly le_rfl P
                (Fin.append z (fun j : Fin ((0 + m) + 0) ↦ y (Fin.cast (by omega) j))) := fun P ↦ by
          rw [evalExpPoly_renameExpPoly, evalExpPoly_renameExpPoly, Function.comp_assoc,
            heS_comp]
        have hcube_iff : Fin.append z (fun j : Fin ((0 + m) + 0) ↦ y (Fin.cast (by omega) j)) ∈
              wOpenCube ((n + 1) + ((0 + m) + 0)) ↔
              Fin.append z y ∈ wOpenCube ((n + 1) + m) := by
          rw [← heS_comp, mem_wUnitCube_iff, mem_wUnitCube_iff]
          constructor
          · intro h u; simpa [ePull, eS] using h (eBack.symm u)
          · intro h u; exact h (ePull (eS u))
        simp only [RankPiece.locus, Set.mem_ofPred_eq, hcube_iff, Hpull, hS, Gpull, gS, fS,
          hdet_pull, hdet_eS, heval_pull]
        exact ⟨fun ⟨hc, hh, hd, hf, hg⟩ ↦ ⟨hc, fun i ↦ hh _, hd, hf, hg⟩,
          fun ⟨hc, hh, hd, hf, hg⟩ ↦ ⟨hc, fun i ↦ by simpa using hh (Fin.cast (by omega) i),
            hd, hf, hg⟩⟩
      ext z
      constructor
      · rintro ⟨yZ, hyZ⟩
        let y : Fin m → ℝ := fun j ↦ yZ (Fin.cast (by omega) j)
        have hyZ_eq : yZ = fun j ↦ y (Fin.cast (by omega) j) := by ext j; rfl
        rw [hyZ_eq] at hyZ
        obtain ⟨hc, hH, hdet, hF, hG⟩ := (hcorr z y).mp hyZ
        by_cases hall : ∀ (a : Fin Z.q) (t : Fin (K + 1)),
            evalExpPoly le_rfl (renameExpPoly ePull (DsIter t.val (fS a))) (Fin.append z y) = 0
        · right
          refine ⟨y, hc, hH, hdet, fun idx ↦ ?_, hG⟩
          exact hall (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
        · left
          push Not at hall
          obtain ⟨a, t0, ht0_ne⟩ := hall
          let Smin : Set ℕ := {t | evalExpPoly le_rfl (renameExpPoly ePull (DsIter t (fS a)))
              (Fin.append z y) ≠ 0}
          have hSmin_ne : Smin.Nonempty := ⟨t0.val, ht0_ne⟩
          let tmin := Nat.find hSmin_ne
          have htmin_ne : evalExpPoly le_rfl (renameExpPoly ePull (DsIter tmin (fS a)))
              (Fin.append z y) ≠ 0 := Nat.find_spec hSmin_ne
          have htmin_le : tmin ≤ t0.val := Nat.find_min' hSmin_ne ht0_ne
          cases htmin : tmin with
          | zero =>
            rw [htmin] at htmin_ne
            exact (htmin_ne (by simpa [DsIter] using hF a)).elim
          | succ t' =>
            have ht'_lt : t' < K := by omega
            have ht'_zero : evalExpPoly le_rfl (renameExpPoly ePull (DsIter t' (fS a)))
                (Fin.append z y) = 0 := by
              by_contra hne
              exact Nat.find_min hSmin_ne (by omega : t' < tmin) hne
            exact Set.mem_iUnion.mpr ⟨(a, ⟨t', ht'_lt⟩), y, hc, hH, hF, hdet, hG, ht'_zero,
              by simpa [htmin] using htmin_ne⟩
      · rintro (hzB | ⟨y, hy⟩)
        · rcases Set.mem_iUnion.mp hzB with ⟨⟨a, t⟩, y, hy⟩
          exact ⟨fun j ↦ y (Fin.cast (by omega) j),
            (hcorr z y).mpr ⟨hy.1, hy.2.1, hy.2.2.2.1, hy.2.2.1, hy.2.2.2.2.1⟩⟩
        · refine ⟨fun j ↦ y (Fin.cast (by omega) j), (hcorr z y).mpr ⟨hy.1, hy.2.1, hy.2.2.1, ?_,
            hy.2.2.2.2⟩⟩
          intro a
          have h0 := hy.2.2.2.1 (finProdFinEquiv (a, ⟨0, Nat.zero_lt_succ K⟩))
          dsimp only [Yz, Fpull] at h0
          rw [Equiv.symm_apply_apply] at h0
          simpa [DsIter] using h0
    exact ⟨Bz, Kz, Yz, hBz_ex, hBz_fin, hYz_prop, hZ_eq⟩
  -- Combine over all `Z ∈ Lfull`.
  let L : ℕ := Lfull.length
  choose Bl Kl Yl hBl_ex hBl_fin hYl_prop hZl_eq using fun l : Fin L ↦ hcut_one (Lfull.get l)
  let B₀ : Set (Fin (n + 1) → ℝ) := ⋃ l : Fin L, Bl l
  let K₀ : ℕ := ∑ l : Fin L, Kl l
  refine ⟨B₀, K₀, L, Yl, IsExistentialDefinableIn.iUnion Bl hBl_ex, ?_, hYl_prop, ?_⟩
  · intro x
    have heq : {s : ℝ | Fin.snoc x s ∈ B₀} = ⋃ l : Fin L, {s : ℝ | Fin.snoc x s ∈ Bl l} := by
      ext s; simp [B₀]
    rw [heq]
    refine ⟨Set.finite_iUnion fun l ↦ (hBl_fin l x).1, ?_⟩
    have hcard : ∀ S : Finset (Fin L),
        (⋃ l ∈ S, {s : ℝ | Fin.snoc x s ∈ Bl l}).ncard ≤ ∑ l ∈ S, Kl l := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hbi : (⋃ l ∈ insert a s, {s' : ℝ | Fin.snoc x s' ∈ Bl l}) =
            {s' : ℝ | Fin.snoc x s' ∈ Bl a} ∪ ⋃ l ∈ s, {s' : ℝ | Fin.snoc x s' ∈ Bl l} := by
          ext t; simp [Finset.mem_insert]
        rw [Finset.sum_insert ha, hbi]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hBl_fin a x).2 ih)
    simpa [K₀] using hcard Finset.univ
  · have hEeq : {z : Fin (n + 1) → ℝ | ∃ y : Fin m → ℝ,
        Fin.append z y ∈ {x | x ∈ wOpenCube ((n + 1) + m) ∧
          (∀ i, evalExpPoly le_rfl (P i) x = 0) ∧
          (∀ j, 0 < evalExpPoly le_rfl (Q j) x)}} = X0.proj := hX0_proj.symm
    rw [hEeq, hLfull]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, B₀]
    constructor
    · rintro ⟨Z, hZ, hzZ⟩
      obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hZ
      rw [hZl_eq l] at hzZ
      rcases hzZ with hB | hY
      · exact Or.inl ⟨l, hB⟩
      · exact Or.inr ⟨l, hY⟩
    · rintro (⟨l, hB⟩ | ⟨l, hY⟩)
      · refine ⟨Lfull.get l, List.get_mem _ _, ?_⟩
        rw [hZl_eq l]; exact Or.inl hB
      · refine ⟨Lfull.get l, List.get_mem _ _, ?_⟩
        rw [hZl_eq l]; exact Or.inr hY

end Real

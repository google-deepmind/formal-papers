/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.BKY
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Brown–Minder–Shokrollahi Reduction, Exponential Bound, and Concrete Witnesses

This module formalizes the **Brown–Minder–Shokrollahi (2004)** parity-check kernel reduction
and sharper exponential failure bound for `r`-interleaved Reed–Solomon codes over arbitrary finite
fields, together with concrete `[5, 2]` non-vacuity and sharpness witnesses over `ZMod 5`, in
`namespace PaperLib.InformationTheory.Coding`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.Coding.bmsSyndromeMatrix`: the `(r * s) × E.card` BMS syndrome
  matrix weighted by the barycentric GRS parity-check matrix
  `grsVandermonde α (grsNodalUnit hα) s`.

## Main results

* `PaperLib.InformationTheory.Coding.bmsSyndromeMatrix_def`,
  `PaperLib.InformationTheory.Coding.bmsSyndromeMatrix_apply`: defining equation and entry
  formula for `bmsSyndromeMatrix`.
* `finrank_ker_sprKeyEquationMatrix_eq_one_add_finrank_ker_bmsSyndromeMatrix`,
  `finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix` (in
  `PaperLib.InformationTheory.Coding`): exact kernel-dimension duality equating unique SPR
  key-equation recovery (`finrank = 1`) with injectivity of `bmsSyndromeMatrix`.
* `PaperLib.InformationTheory.Coding.prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bms`:
  exponential failure bound
  `Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1)` when
  `(r + 1) * E.card = r * (Fintype.card ι - k)`, and complementary unique-kernel lower bound.
* `PaperLib.InformationTheory.Coding.finrank_interleavedReedSolomonCode_zmod_five`,
  `PaperLib.InformationTheory.Coding.mem_interleavedReedSolomonCode_zmod_five`,
  `PaperLib.InformationTheory.Coding.finrank_ker_sprKeyEquationMatrix_zmod_five_good`,
  `PaperLib.InformationTheory.Coding.one_lt_finrank_ker_sprKeyEquationMatrix_zmod_five_bad`,
  `PaperLib.InformationTheory.Coding.prob_bky_zmod_five`,
  `PaperLib.InformationTheory.Coding.prob_bms_zmod_five`: concrete `[5, 2]` `2`-interleaved
  witnesses over `ZMod 5`.

## References

* A. Brown, L. Minder, and A. Shokrollahi, *Probabilistic decoding of interleaved RS-codes on
  the q-ary symmetric channel*, IEEE International Symposium on Information Theory (ISIT), 2004.
* D. Bleichenbacher, A. Kiayias, and M. Yung, *Decoding of interleaved Reed Solomon codes over
  noisy data*, in *Automata, Languages and Programming (ICALP 2003)*, Lecture Notes in Computer
  Science 2719, Springer, 2003.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* E. Guerrini, R. Lebreton, I. Zappatore, *Polynomial Linear System Solving with Errors by
  Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*, arXiv:1907.04401
  (2019) (source licensed under CC BY 4.0).

## Tags

interleaved Reed-Solomon code, Brown-Minder-Shokrollahi bound, parity-check reduction,
simultaneous polynomial reconstruction, syndrome matrix
-/

public section

noncomputable section

open Polynomial TauCeti Coding
open scoped ENNReal Matrix

namespace PaperLib.InformationTheory.Coding

/-! ### Brown–Minder–Shokrollahi (2004) Parity-Check Reduction and Exponential Bound -/

section BMS

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The **Brown–Minder–Shokrollahi (BMS) syndrome matrix** `bmsSyndromeMatrix α hα s E yE` of
size `(r * s) × E.card`, whose `((i, a), j)` entry is `H_{a, j} * yE i j` where
`H = grsVandermonde α (grsNodalUnit hα) s` is the canonical GRS parity-check matrix. -/
@[expose] def bmsSyndromeMatrix (α : ι → F) (hα : Function.Injective α) (s : ℕ) (E : Finset ι)
    {r : ℕ} (yE : Fin r → E → F) : Matrix (Fin r × Fin s) E F :=
  Matrix.of fun (i, a) j ↦ (grsVandermonde α (grsNodalUnit hα) s a j.val : F) * yE i j

/-- Defining matrix equation for `bmsSyndromeMatrix`. -/
theorem bmsSyndromeMatrix_def (α : ι → F) (hα : Function.Injective α) (s : ℕ) (E : Finset ι)
    {r : ℕ} (yE : Fin r → E → F) :
    bmsSyndromeMatrix α hα s E yE =
      Matrix.of fun (i, a) j ↦
        (grsVandermonde α (grsNodalUnit hα) s a j.val : F) * yE i j := rfl

/-- Entry formula for `bmsSyndromeMatrix`. -/
@[simp, grind =]
theorem bmsSyndromeMatrix_apply (α : ι → F) (hα : Function.Injective α) (s : ℕ) (E : Finset ι)
    {r : ℕ} (yE : Fin r → E → F) (i : Fin r) (a : Fin s) (j : E) :
    bmsSyndromeMatrix α hα s E yE (i, a) j =
      (grsVandermonde α (grsNodalUnit hα) s a j.val : F) * yE i j := rfl

private lemma isParityCheckMatrix_grsVandermonde_nodalUnit {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (reedSolomonCode α k).IsParityCheckMatrix
      (grsVandermonde α (grsNodalUnit hα) (Fintype.card ι - k)) := by
  have hdual : grsDualMultiplier hα (1 : ι → Fˣ) = grsNodalUnit hα := by
    ext u; simp [grsDualMultiplier_def]
  simpa [reedSolomonCode_def, hdual] using isParityCheckMatrix_grsVandermonde_dual hα 1 hk

omit [Fintype ι] in
private def bmsShiftEquiv {r k e : ℕ} {f : Fin r → F[X]}
    (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    ((Fin r → Polynomial.degreeLT F (k + e)) × Polynomial.degreeLT F (e + 1)) ≃ₗ[F]
      ((Fin r → Polynomial.degreeLT F (k + e)) × Polynomial.degreeLT F (e + 1)) where
  toFun p :=
    (fun i ↦ ⟨(p.1 i).val - p.2.val * f i,
      (Polynomial.degreeLT F (k + e)).sub_mem (p.1 i).property
        (sprMul_mem_degreeLT_add p.2.property (hf i))⟩, p.2)
  invFun p :=
    (fun i ↦ ⟨(p.1 i).val + p.2.val * f i,
      (Polynomial.degreeLT F (k + e)).add_mem (p.1 i).property
        (sprMul_mem_degreeLT_add p.2.property (hf i))⟩, p.2)
  left_inv _ := Prod.ext (funext fun _ ↦ Subtype.ext (by simp)) rfl
  right_inv _ := Prod.ext (funext fun _ ↦ Subtype.ext (by simp)) rfl
  map_add' _ _ := Prod.ext
    (funext fun _ ↦ Subtype.ext (by simp [add_mul]; ring)) rfl
  map_smul' _ _ := Prod.ext
    (funext fun _ ↦ Subtype.ext (by simp [Polynomial.smul_eq_C_mul]; ring)) rfl

omit [Fintype ι] in
private lemma bmsShiftEquiv_map_sprKeyEquationPolyKer [DecidableEq ι] (α : ι → F)
    {r k : ℕ} {E : Finset ι} {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k)
    (yE : Fin r → E → F) :
    (sprKeyEquationPolyKer α r k E.card (sprSpliceY α E f yE)).map
        (bmsShiftEquiv hf).toLinearMap =
      sprKeyEquationPolyKer α r k E.card
        (sprSpliceY α E 0 (fun i j ↦ yE i j - (f i).eval (α j.val))) := by
  ext ⟨m', Λ⟩
  rw [Submodule.mem_map_equiv]
  simp only [mem_sprKeyEquationPolyKer, bmsShiftEquiv, LinearEquiv.coe_symm_mk,
    Polynomial.eval_add, Polynomial.eval_mul]
  refine forall₂_congr fun i j ↦ ?_
  by_cases hj : j ∈ E
  · simp only [sprSpliceY_apply_mem α _ _ i hj]
    constructor <;> intro h <;> linear_combination h
  · simp only [sprSpliceY_apply_notMem α _ _ i hj, Pi.zero_apply, Polynomial.eval_zero, zero_mul]
    constructor <;> intro h <;> linear_combination h

private lemma sum_grsVandermonde_mul_eq_sum_coe {α : ι → F}
    (hα : Function.Injective α) {s : ℕ} (E : Finset ι) (a : Fin s) {w : ι → F}
    (hw : ∀ j ∉ E, w j = 0) :
    (∑ j : ι, grsVandermonde α (grsNodalUnit hα) s a j * w j) =
      ∑ j : E, grsVandermonde α (grsNodalUnit hα) s a j.val * w j.val := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ E) fun j _ hj ↦ by simp [hw j hj],
    ← Finset.sum_coe_sort E]

omit [Fintype ι] in
private def evalDegreeLTMap (α : ι → F) (E : Finset ι) :
    Polynomial.degreeLT F (E.card + 1) →ₗ[F] (E → F) where
  toFun Λ j := Λ.val.eval (α j.val)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fintype ι] in
private lemma surjective_eval_degreeLT {α : ι → F}
    (hα : Function.Injective α) (E : Finset ι) :
    Function.Surjective (evalDegreeLTMap α E) := by
  have hevalE_ker : LinearMap.ker (evalDegreeLTMap α E) =
      Submodule.span F {⟨sprErrorLocator α E, sprErrorLocator_mem_degreeLT α le_rfl⟩} := by
    ext Λ
    rw [LinearMap.mem_ker, funext_iff, Submodule.mem_span_singleton]
    constructor
    · intro h0
      obtain ⟨c, hc⟩ :=
        eq_smul_sprErrorLocator_of_eval_eq_zero hα Λ.property (fun j hj ↦ h0 ⟨j, hj⟩)
      exact ⟨c, Subtype.ext hc.symm⟩
    · rintro ⟨c, rfl⟩ j
      simp [evalDegreeLTMap, eval_sprErrorLocator_eq_zero_of_mem α j.property]
  have hker_dim : Module.finrank F (LinearMap.ker (evalDegreeLTMap α E)) = 1 := by
    rw [hevalE_ker, finrank_span_singleton]
    intro h0
    exact sprErrorLocator_ne_zero α E (congrArg Subtype.val h0)
  have hrn := (evalDegreeLTMap α E).finrank_range_add_finrank_ker
  rw [hker_dim, (Polynomial.degreeLTEquiv F (E.card + 1)).finrank_eq, Module.finrank_fin_fun] at hrn
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

private def bmsProjMap [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ}
    {E : Finset ι} (hkE : k + E.card ≤ Fintype.card ι) (zE : Fin r → E → F) :
    sprKeyEquationPolyKer α r k E.card (sprSpliceY α E 0 zE) →ₗ[F]
      LinearMap.ker (bmsSyndromeMatrix α hα (Fintype.card ι - (k + E.card)) E zE).mulVecLin where
  toFun p :=
    ⟨fun j ↦ p.val.2.val.eval (α j.val), by
      have hpcm := isParityCheckMatrix_grsVandermonde_nodalUnit hα hkE
      rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def] at hpcm
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨i, a⟩
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply]
      have hmem : (fun j : ι ↦ (p.val.1 i).val.eval (α j)) ∈ reedSolomonCode α (k + E.card) :=
        mem_reedSolomonCode.mpr ⟨(p.val.1 i).val, (p.val.1 i).property, fun _ ↦ rfl⟩
      rw [← hpcm, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      have ha := congrFun hmem a
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply] at ha
      rw [← ha, sum_grsVandermonde_mul_eq_sum_coe hα E a (fun j hj ↦ by
        have h0 := p.property i j
        rwa [sprSpliceY_apply_notMem α 0 zE i hj, Pi.zero_apply,
          Polynomial.eval_zero, zero_mul] at h0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjE := p.property i j.val
      rw [sprSpliceY_apply_mem α 0 zE i j.property] at hjE
      rw [bmsSyndromeMatrix_apply, hjE]
      ring⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma bmsProjMap_surjective [DecidableEq ι] {α : ι → F} (hα : Function.Injective α)
    {r k : ℕ} {E : Finset ι} (hkE : k + E.card ≤ Fintype.card ι) (zE : Fin r → E → F) :
    Function.Surjective (bmsProjMap hα hkE zE) := by
  have hpcm := isParityCheckMatrix_grsVandermonde_nodalUnit hα hkE
  rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def] at hpcm
  intro ⟨v, hv⟩
  obtain ⟨Λ, hΛv⟩ := surjective_eval_degreeLT hα E v
  have hrow : ∀ i : Fin r, ∃ m_i : Polynomial.degreeLT F (k + E.card),
      ∀ j : ι, m_i.val.eval (α j) = sprSpliceY α E 0 zE i j * Λ.val.eval (α j) := by
    intro i
    let w : ι → F := fun j ↦ sprSpliceY α E 0 zE i j * Λ.val.eval (α j)
    have hw_mem : w ∈ reedSolomonCode α (k + E.card) := by
      rw [← hpcm, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext a
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply]
      rw [sum_grsVandermonde_mul_eq_sum_coe hα E a (fun j hj ↦ by
        simp only [w, sprSpliceY_apply_notMem α 0 zE i hj, Pi.zero_apply,
          Polynomial.eval_zero, zero_mul])]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hvia := congrFun hv (i, a)
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, bmsSyndromeMatrix_apply,
        Pi.zero_apply] at hvia
      rw [← hvia]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjv : Λ.val.eval (α j.val) = v j := congrFun hΛv j
      simp only [w, sprSpliceY_apply_mem α 0 zE i j.property, hjv]
      ring
    obtain ⟨m_i, hm_deg, hm_eval⟩ := mem_reedSolomonCode.mp hw_mem
    exact ⟨⟨m_i, hm_deg⟩, hm_eval⟩
  choose mPoly hmPoly using hrow
  exact ⟨⟨(mPoly, Λ), hmPoly⟩, Subtype.ext hΛv⟩

private lemma finrank_submodule_eq_one_of_eq_span_singleton {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {S : Submodule K M} {P : Submodule K S} {v : S} (hv : v ≠ 0)
    (hP : P = Submodule.span K {v}) : Module.finrank K P = 1 := by
  rw [hP, finrank_span_singleton hv]

private lemma finrank_submodule_eq_one_add_of_surjective {K M N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {S : Submodule K M} {T : Submodule K N}
    [Module.Finite K S] (f : S →ₗ[K] T) (hsurj : Function.Surjective f)
    (hker : Module.finrank K (LinearMap.ker f) = 1) :
    Module.finrank K S = 1 + Module.finrank K T := by
  have hrn := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, add_comm] at hrn
  exact hrn.symm

private lemma finrank_ker_bmsProjMap [DecidableEq ι] {α : ι → F} (hα : Function.Injective α)
    {r k : ℕ} {E : Finset ι} (hkE : k + E.card ≤ Fintype.card ι) (zE : Fin r → E → F) :
    Module.finrank F (LinearMap.ker (bmsProjMap hα hkE zE)) = 1 := by
  let gen : sprKeyEquationPolyKer α r k E.card (sprSpliceY α E 0 zE) :=
    ⟨(0, ⟨sprErrorLocator α E, sprErrorLocator_mem_degreeLT α le_rfl⟩), fun i j ↦ by
      by_cases hj : j ∈ E
      · simp [eval_sprErrorLocator_eq_zero_of_mem α hj]
      · rw [sprSpliceY_apply_notMem α 0 zE i hj]; simp⟩
  have hker_eq : LinearMap.ker (bmsProjMap hα hkE zE) = Submodule.span F {gen} := by
    ext ⟨⟨mPoly, Λ⟩, hm⟩
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h0
      have hΛroots : ∀ j ∈ E, Λ.val.eval (α j) = 0 := fun j hj ↦
        congrArg (fun x ↦ x.val ⟨j, hj⟩) h0
      obtain ⟨c, hc⟩ := eq_smul_sprErrorLocator_of_eval_eq_zero hα Λ.property hΛroots
      have hm0 : ∀ i, mPoly i = 0 := fun i ↦ by
        apply (grsEncodingEquiv hα 1 hkE).injective
        ext j
        simp only [coe_grsEncodingEquiv_apply, grsEvalLinearMap_apply, map_zero]
        rw [hm i j]
        by_cases hj : j ∈ E
        · simp [hΛroots j hj]
        · rw [sprSpliceY_apply_notMem α 0 zE i hj]; simp
      exact ⟨c, Subtype.ext (Prod.ext (funext fun i ↦ by simp [gen, hm0 i])
        (Subtype.ext (by simp [gen, hc])))⟩
    · rintro ⟨c, hc⟩
      ext j
      have hΛc : Λ.val = c • sprErrorLocator α E :=
        congrArg (fun x : sprKeyEquationPolyKer α r k E.card (sprSpliceY α E 0 zE) ↦
          (x.val.2 : F[X])) hc.symm
      change Λ.val.eval (α j.val) = 0
      rw [hΛc, Polynomial.eval_smul, eval_sprErrorLocator_eq_zero_of_mem α j.property, smul_zero]
  refine finrank_submodule_eq_one_of_eq_span_singleton (fun h0 ↦ ?_) hker_eq
  exact sprErrorLocator_ne_zero α E
    (congrArg (fun x : sprKeyEquationPolyKer α r k E.card (sprSpliceY α E 0 zE) ↦
      (x.val.2 : F[X])) h0)

/-- Exact kernel-dimension identity relating the SPR key-equation matrix and the BMS syndrome
matrix: when `k + E.card ≤ Fintype.card ι` and `s = Fintype.card ι - (k + E.card)`,
`finrank (ker sprKeyEquationMatrix) = 1 + finrank (ker bmsSyndromeMatrix)`. -/
theorem finrank_ker_sprKeyEquationMatrix_eq_one_add_finrank_ker_bmsSyndromeMatrix
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k s : ℕ} {E : Finset ι}
    (hkE : k + E.card ≤ Fintype.card ι) (hs : s = Fintype.card ι - (k + E.card))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) (yE : Fin r → E → F) :
    Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
      1 + Module.finrank F
        (LinearMap.ker (bmsSyndromeMatrix α hα s E
          (fun i j ↦ yE i j - (f i).eval (α j.val))).mulVecLin) := by
  subst hs
  let zE : Fin r → E → F := fun i j ↦ yE i j - (f i).eval (α j.val)
  -- Step 1: Shift the polynomial kernel to zero message polynomials via `bmsShiftEquiv`.
  rw [(kerSprKeyEquationEquiv α r k E.card (sprSpliceY α E f yE)).finrank_eq,
    ((bmsShiftEquiv hf).ofSubmodules _ _
      (bmsShiftEquiv_map_sprKeyEquationPolyKer α hf yE)).finrank_eq]
  -- Step 2: Apply rank-nullity to `bmsProjMap`.
  have : Module.Finite F (sprKeyEquationPolyKer α r k E.card (sprSpliceY α E 0 zE)) :=
    Module.Finite.equiv (kerSprKeyEquationEquiv α r k E.card (sprSpliceY α E 0 zE))
  exact finrank_submodule_eq_one_add_of_surjective (bmsProjMap hα hkE zE)
    (bmsProjMap_surjective hα hkE zE) (finrank_ker_bmsProjMap hα hkE zE)

/-- **Brown–Minder–Shokrollahi (2004) Parity-Check Reduction**: for `k + E.card ≤ Fintype.card ι`
and `s = Fintype.card ι - (k + E.card)`, the SPR key-equation kernel has dimension `1` if and only
if `bmsSyndromeMatrix α hα s E (fun i j ↦ yE i j - (f i).eval (α j.1))` has trivial kernel `⊥`. -/
theorem finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k s : ℕ} {E : Finset ι}
    (hkE : k + E.card ≤ Fintype.card ι) (hs : s = Fintype.card ι - (k + E.card))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) (yE : Fin r → E → F) :
    Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
        1 ↔
      LinearMap.ker (bmsSyndromeMatrix α hα s E
        (fun i j ↦ yE i j - (f i).eval (α j.val))).mulVecLin = ⊥ := by
  rw [finrank_ker_sprKeyEquationMatrix_eq_one_add_finrank_ker_bmsSyndromeMatrix hα hkE hs hf yE]
  exact ⟨fun h ↦ Submodule.finrank_eq_zero.mp (by omega), fun h ↦ by rw [h, finrank_bot, add_zero]⟩

section BMSProbability

private lemma card_add_le_of_bms {r k e n : ℕ} (hr : 1 ≤ r) (hk : k ≤ n)
    (hbms : (r + 1) * e = r * (n - k)) : k + e ≤ n := by
  by_contra hlt
  have h1 : n - k < e := by omega
  have h2 : r * (n - k) < r * e := Nat.mul_lt_mul_of_pos_left h1 hr
  have h3 : r * e ≤ (r + 1) * e := Nat.mul_le_mul_right e (Nat.le_succ r)
  linarith [h2, h3]

private lemma rank_grsVandermonde_nodalUnit_submatrix_eq_min
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    {s : ℕ} (hs : s = Fintype.card ι - k) (S : Finset ι) :
    ((grsVandermonde α (grsNodalUnit hα) s).submatrix id (Subtype.val : S → ι)).rank =
      min s S.card := by
  classical
  subst hs
  let s := Fintype.card ι - k
  let H := grsVandermonde α (grsNodalUnit hα) s
  let H_S : Matrix (Fin s) S F := H.submatrix id (Subtype.val : S → ι)
  have hC_ne : reedSolomonCode α k ≠ ⊥ := by
    rw [reedSolomonCode_def]; exact grsCode_ne_bot hα 1 hk1 hk
  have hC_mds : IsMDS (reedSolomonCode α k) := isMDS_reedSolomonCode hα hk1 hk
  have hpcm := isParityCheckMatrix_grsVandermonde_nodalUnit hα hk
  have hli_s : ∀ T : Finset ι, T.card = s → LinearIndepOn F H.col (T : Set ι) := by
    intro T hT
    have hmds := (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC_ne hpcm).mp
      hC_mds
    refine hmds (T : Set ι) ?_
    rw [Set.ncard_coe_finset, finrank_reedSolomonCode hα hk, hT]
  by_cases hSs : S.card ≤ s
  · have hs_le : s ≤ (Finset.univ : Finset ι).card := by rw [Finset.card_univ]; exact Nat.sub_le _ _
    obtain ⟨T, hST, hTs⟩ := Finset.exists_superset_card_eq hSs hs_le
    have hli_col : LinearIndependent F H_S.col := by
      change LinearIndependent F fun j : S ↦ H.col j.val
      exact (hli_s T hTs).mono (Finset.coe_subset.mpr hST)
    have hrk : H_S.rank = Fintype.card S := by
      rw [← Matrix.rank_transpose]; exact hli_col.rank_matrix
    rw [hrk, Fintype.card_coe, min_eq_right hSs]
  · have hs_lt : s ≤ S.card := by omega
    obtain ⟨S₀, hS₀S, hS₀s⟩ := Finset.exists_subset_card_eq hs_lt
    have hli₀ : LinearIndependent F (H.submatrix id (Subtype.val : S₀ → ι)).col := hli_s S₀ hS₀s
    have hrk₀ : (H.submatrix id (Subtype.val : S₀ → ι)).rank = s := by
      rw [← Matrix.rank_transpose, hli₀.rank_matrix, Fintype.card_coe, hS₀s]
    have hsub_le : (H.submatrix id (Subtype.val : S₀ → ι)).rank ≤ H_S.rank := by
      have hfac : H.submatrix id (Subtype.val : S₀ → ι) =
          H_S.submatrix id (Set.inclusion hS₀S) := rfl
      rw [hfac]
      exact Matrix.rank_submatrix_le H_S id (Set.inclusion hS₀S)
    have hle_height : H_S.rank ≤ s := by
      simpa [Fintype.card_fin] using H_S.rank_le_card_height
    rw [hrk₀] at hsub_le
    rw [min_eq_left hs_lt]
    exact le_antisymm hle_height hsub_le

private lemma bms_fiber_card [Fintype F] [DecidableEq F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) {r k s : ℕ} {E : Finset ι}
    (hkE1 : 1 ≤ k + E.card) (hkE : k + E.card ≤ Fintype.card ι)
    (hs : s = Fintype.card ι - (k + E.card)) (v : E → F) :
    (Finset.univ.filter fun zE : Fin r → E → F ↦
        bmsSyndromeMatrix α hα s E zE *ᵥ v = 0).card =
      (Fintype.card F) ^ (r * (E.card - min s (hammingDist 0 v))) := by
  classical
  subst hs
  let e := E.card
  let s := Fintype.card ι - (k + e)
  let H := grsVandermonde α (grsNodalUnit hα) s
  let Mv : Matrix (Fin s) E F := Matrix.of fun a j ↦ H a j.val * v j
  let S : Finset E := Finset.univ.filter fun j : E ↦ v j ≠ 0
  have hS_card : S.card = hammingDist 0 v := by
    simp only [hammingDist, S]
    exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by simp [eq_comm])
  let HS : Matrix (Fin s) (S.image Subtype.val) F := H.submatrix id Subtype.val
  have hMv_rank : Mv.rank = HS.rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    refine congrArg (fun M : Submodule F (Fin s → F) ↦ Module.finrank F M) (le_antisymm ?_ ?_)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ S
      · have hj_im : j.val ∈ S.image Subtype.val := Finset.mem_image_of_mem _ hj
        have hcol : Mv.col j = v j • HS.col ⟨j.val, hj_im⟩ := by ext a; simp [Mv, HS, mul_comm]
        rw [hcol]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, hj_im⟩, rfl⟩)
      · have hjv : v j = 0 := by simpa [S] using hj
        have hcol : Mv.col j = 0 := by ext a; simp [Mv, hjv]
        rw [hcol]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j₁, hj₁⟩, rfl⟩
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hj₁
      have hjv : v j ≠ 0 := (Finset.mem_filter.mp hjS).2
      have hcol : HS.col ⟨j.val, Finset.mem_image_of_mem _ hjS⟩ = (v j)⁻¹ • Mv.col j := by
        ext a
        simp only [HS, Mv, Matrix.col_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hjv]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hHS_rank : HS.rank = min s (S.image Subtype.val).card :=
    rank_grsVandermonde_nodalUnit_submatrix_eq_min hα hkE1 hkE rfl (S.image Subtype.val)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hS_card] at hHS_rank
  have hker_dim : Module.finrank F (LinearMap.ker Mv.mulVecLin) =
      e - min s (hammingDist 0 v) := by
    have hrn := Mv.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Matrix.range_mulVecLin,
      Matrix.finrank_span_range_col] at hrn
    rw [hMv_rank, hHS_rank] at hrn
    omega
  have hker_card : Nat.card (LinearMap.ker Mv.mulVecLin) =
      (Fintype.card F) ^ (e - min s (hammingDist 0 v)) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hker_dim]
  have hR_iff : ∀ zE : Fin r → E → F,
      bmsSyndromeMatrix α hα s E zE *ᵥ v = 0 ↔ ∀ i : Fin r, zE i ∈ LinearMap.ker Mv.mulVecLin :=
    fun zE ↦ by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply,
        Prod.forall, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, bmsSyndromeMatrix_apply,
        Mv, Matrix.of_apply]
      refine forall₂_congr fun i a ↦ ?_
      have heq : (∑ j : E, H a j.val * zE i j * v j) = ∑ j : E, H a j.val * v j * zE i j :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
  have hbij : (Finset.univ.filter fun zE : Fin r → E → F ↦
        bmsSyndromeMatrix α hα s E zE *ᵥ v = 0).card =
      Nat.card (Fin r → LinearMap.ker Mv.mulVecLin) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨zE, hzE⟩ i ↦ ⟨zE i, (hR_iff zE).mp (Finset.mem_filter.mp hzE).2 i⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR_iff _).mpr fun i ↦ (g i).property⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hker_card,
    ← pow_mul, mul_comm]

private lemma bms_double_count_bound [Fintype F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι)
    {E : Finset ι} (hE1 : 1 ≤ E.card) (hbms : (r + 1) * E.card = r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    (Fintype.card F - 1) *
      (Finset.univ.filter fun yE : Fin r → E → F ↦
        1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)).card
      ≤ ∑ w ∈ Finset.Icc 1 E.card,
          E.card.choose w * (Fintype.card F - 1) ^ w *
            (Fintype.card F) ^ (r * (E.card - min (Fintype.card ι - (k + E.card)) w)) := by
  classical
  let e := E.card
  let s := Fintype.card ι - (k + e)
  have hkE : k + e ≤ Fintype.card ι := card_add_le_of_bms hr hk hbms
  have hkE1 : 1 ≤ k + e := by omega
  -- Step 1: Translate `yE ↦ zE = yE - f(α)` and reduce to nontrivial BMS syndrome kernels.
  have hshift_eq :
      (Finset.univ.filter fun yE : Fin r → E → F ↦
        1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).card =
      (Finset.univ.filter fun zE : Fin r → E → F ↦
        LinearMap.ker (bmsSyndromeMatrix α hα s E zE).mulVecLin ≠ ⊥).card := by
    refine Finset.card_bij (fun yE _ i j ↦ yE i j - (f i).eval (α j.val)) ?_ ?_ ?_
    · intro yE hyE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyE ⊢
      have hiff := finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix
        hα hkE rfl hf yE
      dsimp only [e] at hyE
      exact fun hbot ↦ by have h1 := hiff.mpr hbot; omega
    · intro _ _ _ _ h
      ext i j
      exact sub_left_inj.mp (congrFun (congrFun h i) j)
    · intro zE hzE
      refine ⟨fun i j ↦ zE i j + (f i).eval (α j.val), ?_, funext fun _ ↦ funext fun _ ↦ by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzE ⊢
      have hge := one_le_finrank_ker_sprKeyEquationMatrix_of_isSPRInstance
        (isSPRInstance_sprSpliceY α k hf (fun i j ↦ zE i j + (f i).eval (α j.val)))
      have hiff := finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix
        hα hkE rfl hf (fun i j ↦ zE i j + (f i).eval (α j.val))
      have hsimp :
          (fun i (j : E) ↦ zE i j + (f i).eval (α j.val) - (f i).eval (α j.val)) = zE := by
        ext i j; ring
      rw [hsimp] at hiff
      dsimp only [e]
      by_contra hle
      exact hzE (hiff.mp (by omega))
  rw [hshift_eq]
  -- Step 2: Double-count pairs `(zE, v)` with `S(zE) *ᵥ v = 0` and `v ≠ 0`.
  let Bad := Finset.univ.filter fun zE : Fin r → E → F ↦
    LinearMap.ker (bmsSyndromeMatrix α hα s E zE).mulVecLin ≠ ⊥
  let NonzeroV := Finset.univ.filter fun v : E → F ↦ v ≠ 0
  let R : (Fin r → E → F) → (E → F) → Prop := fun zE v ↦
    bmsSyndromeMatrix α hα s E zE *ᵥ v = 0
  have hleft : (Fintype.card F - 1) * Bad.card ≤
      ∑ zE ∈ Bad, (NonzeroV.filter (R zE)).card := by
    have hpt : ∀ zE ∈ Bad, Fintype.card F - 1 ≤ (NonzeroV.filter (R zE)).card := by
      intro zE hzE
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.ne_bot_iff] at hzE
      obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := hzE
      have hcard_nz : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [← hcard_nz]
      refine Finset.card_le_card_of_injOn (fun c ↦ c • v₀) ?_ (fun c₁ _ c₂ _ h ↦
        smul_left_injective F hv₀_ne h)
      intro c hc
      rw [Finset.mem_coe, Finset.mem_erase] at hc
      simp only [NonzeroV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨smul_ne_zero hc.1 hv₀_ne, ?_⟩
      change bmsSyndromeMatrix α hα s E zE *ᵥ (c • v₀) = 0
      rw [← Matrix.mulVecLin_apply, map_smul]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv₀_ker
      simp [hv₀_ker]
    calc (Fintype.card F - 1) * Bad.card
        = ∑ _zE ∈ Bad, (Fintype.card F - 1) := by simp [mul_comm]
      _ ≤ ∑ zE ∈ Bad, (NonzeroV.filter (R zE)).card := Finset.sum_le_sum hpt
  have hswap : (∑ zE ∈ Bad, (NonzeroV.filter (R zE)).card) ≤
      ∑ v ∈ NonzeroV, (Finset.univ.filter fun zE : Fin r → E → F ↦ R zE v).card := by
    simp_rw [Finset.card_filter]
    calc ∑ zE ∈ Bad, ∑ v ∈ NonzeroV, (if R zE v then (1 : ℕ) else 0)
        ≤ ∑ zE ∈ (Finset.univ : Finset (Fin r → E → F)),
            ∑ v ∈ NonzeroV, (if R zE v then (1 : ℕ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.zero_le _)
      _ = ∑ v ∈ NonzeroV, ∑ zE : Fin r → E → F, (if R zE v then (1 : ℕ) else 0) :=
          Finset.sum_comm
  -- Step 3: Evaluate the fiber cardinalities via `bms_fiber_card` and group `v` by Hamming weight.
  have hpart : NonzeroV = (Finset.Icc 1 e).biUnion (hammingSphere (0 : E → F)) := by
    ext v
    simp only [NonzeroV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, mem_hammingSphere]
    constructor
    · intro hv
      refine ⟨hammingDist 0 v, ⟨Nat.succ_le_of_lt (hammingDist_pos.mpr (Ne.symm hv)), ?_⟩, rfl⟩
      simpa [Fintype.card_coe] using hammingDist_le_card_fintype (x := (0 : E → F)) (y := v)
    · rintro ⟨w, ⟨hw1, _⟩, hdist⟩ h0
      subst h0
      simp only [hammingDist_self] at hdist
      omega
  have hsum_v : (∑ v ∈ NonzeroV, (Finset.univ.filter fun zE : Fin r → E → F ↦ R zE v).card) =
      ∑ w ∈ Finset.Icc 1 e,
        e.choose w * (Fintype.card F - 1) ^ w * (Fintype.card F) ^ (r * (e - min s w)) := by
    let : DecidableEq F := Classical.decEq F
    rw [Finset.sum_congr rfl (fun v _ ↦ by convert bms_fiber_card hα hkE1 hkE rfl v),
      hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_congr rfl (fun v hv ↦ by
            convert congrArg (fun d ↦ (Fintype.card F) ^ (r * (e - min s d)))
              (mem_hammingSphere.mp hv)),
        Finset.sum_const, card_hammingSphere, hammingSphereVolume_def, Fintype.card_coe,
        smul_eq_mul]
    · exact (pairwiseDisjoint_hammingSphere (0 : E → F) _).subset (Set.subset_univ _)
  exact hleft.trans (hswap.trans_eq hsum_v)

/-- **Brown–Minder–Shokrollahi (2004) Exponential Unique-Kernel Bound**: when
`(r + 1) * E.card = r * (Fintype.card ι - k)` with `1 ≤ r` and `k ≤ Fintype.card ι`, for any fixed
degree-`< k` tuple `f` and uniformly random `yE : Fin r → E → F`, the failure probability of an
ambiguous key-equation kernel (`1 < finrank`) is at most
`Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1)`, and the
unique-kernel success probability is at least `1` minus that bound. -/
theorem prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bms [Fintype F] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι)
    {E : Finset ι} (hbms : (r + 1) * E.card = r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    let _mSpace : MeasurableSpace (Fin r → E → F) := ⊤
    let μ : MeasureTheory.Measure (Fin r → E → F) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin r → E → F))
    (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)}).toReal
        ≤ Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1) ∧
      1 - Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1) ≤
        (μ {yE | Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
            1}).toReal := by
  let _mSpace : MeasurableSpace (Fin r → E → F) := ⊤
  have : MeasurableSingletonClass (Fin r → E → F) := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure (Fin r → E → F) :=
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin r → E → F))
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have hqsub0 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq2
    linarith
  have hbad_real :
      (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin)}).toReal ≤
        Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) / ((Fintype.card F : ℝ) - 1) := by
    -- Step 1: Handle `E = ∅`, where the failure locus is empty.
    by_cases hE0 : E.card = 0
    · have hset : {yE : Fin r → E → F | 1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card
            (sprSpliceY α E f yE)).mulVecLin)} = ∅ := by
        ext yE
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h1 : Module.finrank F (LinearMap.ker (sprKeyEquationMatrix α r k E.card
            (sprSpliceY α E f yE)).mulVecLin) = 1 := by
          have hEempty : E = ∅ := Finset.card_eq_zero.mp hE0
          subst hEempty
          exact finrank_ker_sprKeyEquationMatrix_eq_one_of_empty hα hk hf yE
        omega
      rw [hset, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact div_nonneg (Real.exp_pos _).le hqsub0.le
    -- Step 2: For `E ≠ ∅`, set `s = n - (k + e)` and cast the double-counting bound to `ℝ`.
    · classical
      have hE1 : 1 ≤ E.card := Nat.pos_of_ne_zero hE0
      let e := E.card
      let s := Fintype.card ι - (k + e)
      have hkE : k + e ≤ Fintype.card ι := card_add_le_of_bms hr hk hbms
      have hrs : r * s = e := by
        have hsub : Fintype.card ι - k = e + s := by omega
        rw [hsub, mul_add] at hbms
        change (r + 1) * e = r * e + r * s at hbms
        linarith
      have hse : s ≤ e := calc s = 1 * s := (one_mul s).symm
        _ ≤ r * s := Nat.mul_le_mul_right s hr
        _ = e := hrs
      have heq_le_q : e ≤ Fintype.card F := by
        have hιq : Fintype.card ι ≤ Fintype.card F := Fintype.card_le_of_injective α hα
        omega
      have hdc_real :
          ((Fintype.card F : ℝ) - 1) *
            ((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
              (LinearMap.ker (sprKeyEquationMatrix α r k e
                (sprSpliceY α E f yE)).mulVecLin)).card : ℝ) ≤
          ∑ w ∈ Finset.Icc 1 e,
            (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
              (Fintype.card F : ℝ) ^ (r * (e - min s w)) := by
        have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simpa [hcast] using (Nat.cast_le (α := ℝ)).mpr (bms_double_count_bound hα hr hk hE1 hbms hf)
      have hpow_re : (0 : ℝ) < (Fintype.card F : ℝ) ^ (r * e) := pow_pos hq0 (r * e)
      have hμ_eq :
          (μ {yE | 1 < Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k e
              (sprSpliceY α E f yE)).mulVecLin)}).toReal =
          ((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k e
              (sprSpliceY α E f yE)).mulVecLin)).card : ℝ) /
            (Fintype.card F : ℝ) ^ (r * e) := by
        rw [MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Nat.cast_pow, ← pow_mul, mul_comm e r]
        simp only [Set.mem_ofPred_eq]
      rw [hμ_eq, div_le_div_iff₀ hpow_re hqsub0]
      -- Step 3: Split the weight sum into `[1, s]` (bounded by `exp` partial sums) and `[s+1, e]`.
      have hIcc_split : Finset.Icc 1 e = Finset.Icc 1 s ∪ Finset.Icc (s + 1) e := by
        ext w; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hIcc_disj : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) e) :=
        Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
          simp only [Finset.mem_Icc] at hw1 hw2; omega
      have hsum_div :
          (∑ w ∈ Finset.Icc 1 e,
            (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
              (Fintype.card F : ℝ) ^ (r * (e - min s w))) / (Fintype.card F : ℝ) ^ (r * e) ≤
          Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) := by
        rw [Finset.sum_div, hIcc_split, Finset.sum_union hIcc_disj]
        have hpart1 :
            ∑ w ∈ Finset.Icc 1 s,
              (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
                (Fintype.card F : ℝ) ^ (r * (e - min s w)) / (Fintype.card F : ℝ) ^ (r * e) ≤
            ∑ w ∈ Finset.Icc 1 s,
              ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hws : w ≤ s := (Finset.mem_Icc.mp hw).2
          have hmin : min s w = w := min_eq_right hws
          have hrw_le : r * w ≤ r * e := Nat.mul_le_mul_left r (hws.trans hse)
          have hpow_div :
              (Fintype.card F : ℝ) ^ (r * (e - min s w)) / (Fintype.card F : ℝ) ^ (r * e) =
              ((Fintype.card F : ℝ) ^ (r * w))⁻¹ := by
            rw [hmin, Nat.mul_sub]
            field_simp [hq0.ne']
            rw [← pow_add, Nat.sub_add_cancel hrw_le]
          rw [mul_div_assoc, hpow_div]
          have hchoose : (e.choose w : ℝ) ≤ (e : ℝ) ^ w / (w.factorial : ℝ) := by
            have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := by positivity
            rw [le_div_iff₀ hfac_pos, mul_comm]
            have hnat : w.factorial * e.choose w ≤ e ^ w := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
              exact e.descFactorial_le_pow w
            exact_mod_cast hnat
          have heq_r : (e : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast heq_le_q
          have hq1_le : ((Fintype.card F : ℝ) - 1) ≤ (Fintype.card F : ℝ) := by linarith
          have hzpow : ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w =
              (Fintype.card F : ℝ) ^ (2 * w) / (Fintype.card F : ℝ) ^ (r * w) := by
            rw [← zpow_natCast ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))), ← zpow_mul,
              show (2 - (r : ℤ)) * (w : ℤ) = (2 * w : ℕ) - (r * w : ℕ) by push_cast; ring,
              zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast]
          calc (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
                ((Fintype.card F : ℝ) ^ (r * w))⁻¹
              ≤ ((e : ℝ) ^ w / (w.factorial : ℝ)) * (Fintype.card F : ℝ) ^ w *
                  ((Fintype.card F : ℝ) ^ (r * w))⁻¹ := by gcongr
            _ ≤ ((Fintype.card F : ℝ) ^ w / (w.factorial : ℝ)) * (Fintype.card F : ℝ) ^ w *
                  ((Fintype.card F : ℝ) ^ (r * w))⁻¹ := by gcongr
            _ = ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ) := by
                rw [hzpow, show (Fintype.card F : ℝ) ^ (2 * w) =
                  (Fintype.card F : ℝ) ^ w * (Fintype.card F : ℝ) ^ w by rw [two_mul, pow_add]]
                ring
        have hpart2 :
            ∑ w ∈ Finset.Icc (s + 1) e,
              (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
                (Fintype.card F : ℝ) ^ (r * (e - min s w)) /
                (Fintype.card F : ℝ) ^ (r * e) ≤ 1 := by
          have hterm_eq : ∀ w ∈ Finset.Icc (s + 1) e,
              (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
                (Fintype.card F : ℝ) ^ (r * (e - min s w)) / (Fintype.card F : ℝ) ^ (r * e) =
              ((e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w) / (Fintype.card F : ℝ) ^ e := by
            intro w hw
            have hsw : s ≤ w := Nat.le_of_succ_le (Finset.mem_Icc.mp hw).1
            have hrs_le : e ≤ r * e := Nat.le_mul_of_pos_left e hr
            rw [min_eq_left hsw, Nat.mul_sub, hrs, pow_sub₀ _ hq0.ne' hrs_le]
            field_simp [hq0.ne']
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, div_le_one (pow_pos hq0 e)]
          calc ∑ w ∈ Finset.Icc (s + 1) e, (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w
              ≤ ∑ w ∈ Finset.range (e + 1), (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦
                  Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hw; omega))
                  (fun _ _ _ ↦ by positivity)
            _ = (((Fintype.card F : ℝ) - 1) + 1) ^ e := by
                rw [add_pow]; refine Finset.sum_congr rfl fun w _ ↦ by simp [mul_comm]
            _ = (Fintype.card F : ℝ) ^ e := by ring_nf
        have hsum_range :
            (∑ w ∈ Finset.Icc 1 s,
              ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ)) + 1 =
            ∑ w ∈ Finset.range (s + 1),
              ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ) := by
          have hIco : Finset.Ico (0 + 1) (s + 1) = Finset.Icc 1 s := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s), hIco,
            add_comm]
          simp
        calc _ ≤ (∑ w ∈ Finset.Icc 1 s,
                ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ)) + 1 :=
              add_le_add hpart1 hpart2
          _ = ∑ w ∈ Finset.range (s + 1),
                ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) ^ w / (w.factorial : ℝ) := hsum_range
          _ ≤ Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) :=
              Real.sum_le_exp_of_nonneg (zpow_nonneg hq0.le _) (s + 1)
      calc ((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k e
              (sprSpliceY α E f yE)).mulVecLin)).card : ℝ) * ((Fintype.card F : ℝ) - 1)
          = ((Fintype.card F : ℝ) - 1) *
              ((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
                (LinearMap.ker (sprKeyEquationMatrix α r k e
                  (sprSpliceY α E f yE)).mulVecLin)).card : ℝ) := mul_comm _ _
        _ ≤ ∑ w ∈ Finset.Icc 1 e,
              (e.choose w : ℝ) * ((Fintype.card F : ℝ) - 1) ^ w *
                (Fintype.card F : ℝ) ^ (r * (e - min s w)) := hdc_real
        _ ≤ Real.exp ((Fintype.card F : ℝ) ^ (2 - (r : ℤ))) * (Fintype.card F : ℝ) ^ (r * e) :=
            (div_le_iff₀ hpow_re).mp hsum_div
  -- Step 4: Deduce the unique-kernel lower bound by complementation.
  refine ⟨hbad_real, ?_⟩
  have : MeasureTheory.IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hsum :
      μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} +
      μ {yE | Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
          1} = 1 := by
    rw [← compl_finrank_ker_sprKeyEquationMatrix_eq_one hf,
      MeasureTheory.measure_add_measure_compl (s := _)]
    · exact MeasureTheory.measure_univ
    · trivial
  have hsum_real :
      (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin)}).toReal +
      (μ {yE | Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin) = 1}).toReal = 1 := by
    have htoReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _)
      (MeasureTheory.measure_ne_top μ _), ENNReal.toReal_one] at htoReal
    exact htoReal
  linarith

end BMSProbability

end BMS

/-! ### Concrete `[5, 2]` IRS non-vacuity and sharpness witnesses over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveIRS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Evaluation locus `id : ZMod 5 → ZMod 5` for the `[5, 2]` concrete witness. -/
@[expose] def zmodFiveAlpha : ZMod 5 → ZMod 5 := id

/-- Two-element error support `{0, 1} ⊆ ZMod 5` for the `[5, 2]` concrete witness. -/
@[expose] def zmodFiveE : Finset (ZMod 5) := {0, 1}

/-- Message polynomial pair `(1, X)` over `ZMod 5`. -/
@[expose] def zmodFiveF : Fin 2 → (ZMod 5)[X]
  | 0 => Polynomial.C 1
  | 1 => Polynomial.X

/-- Good error-site assignment on `{0, 1}` giving independent error columns `(1, 0)` and `(0, 1)`
relative to `zmodFiveF`. -/
@[expose] def zmodFiveYGood : Fin 2 → zmodFiveE → ZMod 5
  | 0, j => if j.val = 0 then 2 else 1
  | 1, j => if j.val = 0 then 0 else 2

/-- Proportional error-site assignment on `{0, 1}` giving error columns `(1, 1)` and `(1, 1)`
relative to `zmodFiveF`. -/
@[expose] def zmodFiveYBad : Fin 2 → zmodFiveE → ZMod 5
  | 0, _ => 2
  | 1, j => if j.val = 0 then 1 else 2

private lemma zmodFiveE_card : zmodFiveE.card = 2 := by decide

private lemma zmodFiveF_deg : ∀ i, zmodFiveF i ∈ Polynomial.degreeLT (ZMod 5) 2 := by
  intro i
  fin_cases i <;> rw [Polynomial.mem_degreeLT]
  · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
  · exact Polynomial.degree_X_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))

private lemma bmsSyndromeMatrix_zmodFive_mulVec (hα_inj : Function.Injective zmodFiveAlpha)
    (yE : Fin 2 → zmodFiveE → ZMod 5) (v : zmodFiveE → ZMod 5) (i : Fin 2)
    (a : Fin (Fintype.card (ZMod 5) - (2 + zmodFiveE.card))) :
    let j0 : zmodFiveE := ⟨0, by simp [zmodFiveE]⟩
    let j1 : zmodFiveE := ⟨1, by simp [zmodFiveE]⟩
    (bmsSyndromeMatrix zmodFiveAlpha hα_inj
      (Fintype.card (ZMod 5) - (2 + zmodFiveE.card)) zmodFiveE
      (fun i j ↦ yE i j - (zmodFiveF i).eval (zmodFiveAlpha j.val)) *ᵥ v) (i, a) =
    (grsNodalUnit hα_inj (0 : ZMod 5) : ZMod 5) *
      (yE i j0 - (zmodFiveF i).eval 0) * v j0 +
    (grsNodalUnit hα_inj (1 : ZMod 5) : ZMod 5) *
      (yE i j1 - (zmodFiveF i).eval 1) * v j1 := by
  let j0 : zmodFiveE := ⟨0, by simp [zmodFiveE]⟩
  let j1 : zmodFiveE := ⟨1, by simp [zmodFiveE]⟩
  have ha0 : (a : ℕ) = 0 := by
    have ha := a.isLt
    have hcard : Fintype.card (ZMod 5) - (2 + zmodFiveE.card) = 1 := by
      rw [zmodFiveE_card, ZMod.card]
    omega
  have huniv : (Finset.univ : Finset zmodFiveE) = {j0, j1} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      j0, j1, true_iff]
    simpa [zmodFiveE] using hx
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  rw [huniv, Finset.sum_pair (by decide : j0 ≠ j1)]
  simp only [bmsSyndromeMatrix_apply, grsVandermonde_apply, ha0, pow_zero, mul_one]
  rfl

/-- Non-vacuity witness: the `[5, 2]` `2`-interleaved Reed–Solomon code over `ZMod 5` has exact
dimension `4`. -/
theorem finrank_interleavedReedSolomonCode_zmod_five :
    Module.finrank (ZMod 5) (interleavedReedSolomonCode zmodFiveAlpha 2 2) = 4 := by
  simpa using finrank_interleavedReedSolomonCode (α := zmodFiveAlpha) Function.injective_id 2
    (by simp)

/-- The encoded polynomial pair `(1, X)` defines a genuine codeword in the `[5, 2]`
`2`-interleaved Reed–Solomon code over `ZMod 5`. -/
theorem mem_interleavedReedSolomonCode_zmod_five :
    Matrix.of (fun i j ↦ (zmodFiveF i).eval (zmodFiveAlpha j)) ∈
      interleavedReedSolomonCode zmodFiveAlpha 2 2 :=
  mem_interleavedReedSolomonCode_iff_exists_poly.mpr
    ⟨zmodFiveF, zmodFiveF_deg, fun _ _ ↦ rfl⟩

/-- Non-vacuity witness for unique SPR decoding beyond half the minimum distance: for the `[5, 2]`
`2`-interleaved Reed–Solomon code over `ZMod 5` with `2` errors on `{0, 1}`, `zmodFiveYGood`
yields a `1`-dimensional key-equation kernel. -/
theorem finrank_ker_sprKeyEquationMatrix_zmod_five_good :
    Module.finrank (ZMod 5)
      (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
        (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF zmodFiveYGood)).mulVecLin) = 1 := by
  have hα_inj : Function.Injective zmodFiveAlpha := Function.injective_id
  have hkE : 2 + zmodFiveE.card ≤ Fintype.card (ZMod 5) := by rw [zmodFiveE_card, ZMod.card]; omega
  rw [finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix
    hα_inj hkE rfl zmodFiveF_deg zmodFiveYGood, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff] at hv
  have hs1 : Fintype.card (ZMod 5) - (2 + zmodFiveE.card) = 1 := by rw [zmodFiveE_card, ZMod.card]
  have h0 := hv (0, ⟨0, hs1 ▸ Nat.zero_lt_one⟩)
  have h1 := hv (1, ⟨0, hs1 ▸ Nat.zero_lt_one⟩)
  let j0 : zmodFiveE := ⟨0, by simp [zmodFiveE]⟩
  let j1 : zmodFiveE := ⟨1, by simp [zmodFiveE]⟩
  rw [bmsSyndromeMatrix_zmodFive_mulVec hα_inj, Pi.zero_apply] at h0 h1
  have hval00 : zmodFiveYGood 0 j0 - (zmodFiveF 0).eval 0 = 1 := by
    simp only [zmodFiveYGood, zmodFiveF, j0, Polynomial.eval_C, ↓reduceIte]
    decide
  have hval01 : zmodFiveYGood 0 j1 - (zmodFiveF 0).eval 1 = 0 := by
    simp [zmodFiveYGood, zmodFiveF, j1]
  have hval10 : zmodFiveYGood 1 j0 - (zmodFiveF 1).eval 0 = 0 := by
    simp [zmodFiveYGood, zmodFiveF, j0]
  have hval11 : zmodFiveYGood 1 j1 - (zmodFiveF 1).eval 1 = 1 := by
    have hne : j1.val ≠ 0 := by decide
    simp only [zmodFiveYGood, zmodFiveF, j1, Polynomial.eval_X, hne, ↓reduceIte]
    decide
  rw [hval00, hval01, mul_one, mul_zero, zero_mul, add_zero] at h0
  rw [hval10, hval11, mul_zero, zero_mul, zero_add, mul_one] at h1
  have hvj0 : v j0 = 0 := (mul_eq_zero.mp h0).resolve_left (Units.ne_zero _)
  have hvj1 : v j1 = 0 := (mul_eq_zero.mp h1).resolve_left (Units.ne_zero _)
  ext ⟨x, hx⟩
  have hmem : (⟨x, hx⟩ : zmodFiveE) = j0 ∨ (⟨x, hx⟩ : zmodFiveE) = j1 := by
    simp only [Subtype.ext_iff, j0, j1]
    simpa [zmodFiveE] using hx
  rcases hmem with hmem | hmem
  · simp [hmem, hvj0]
  · simp [hmem, hvj1]

/-- Sharpness witness: when the error columns on `{0, 1}` are proportional (`zmodFiveYBad`),
the BMS syndrome matrix has a nontrivial kernel vector and the SPR key-equation kernel has
dimension strictly greater than `1`. -/
theorem one_lt_finrank_ker_sprKeyEquationMatrix_zmod_five_bad :
    1 < Module.finrank (ZMod 5)
      (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
        (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF zmodFiveYBad)).mulVecLin) := by
  have hα_inj : Function.Injective zmodFiveAlpha := Function.injective_id
  have hge := one_le_finrank_ker_sprKeyEquationMatrix_of_isSPRInstance
    (isSPRInstance_sprSpliceY zmodFiveAlpha 2 zmodFiveF_deg zmodFiveYBad)
  have hkE : 2 + zmodFiveE.card ≤ Fintype.card (ZMod 5) := by rw [zmodFiveE_card, ZMod.card]; omega
  have hiff := finrank_ker_sprKeyEquationMatrix_eq_one_iff_ker_bmsSyndromeMatrix
    hα_inj hkE rfl zmodFiveF_deg zmodFiveYBad
  by_contra hle
  have hbot := hiff.mp (by omega)
  let j0 : zmodFiveE := ⟨0, by simp [zmodFiveE]⟩
  let j1 : zmodFiveE := ⟨1, by simp [zmodFiveE]⟩
  let v : zmodFiveE → ZMod 5 := fun j ↦
    if j = j0 then (grsNodalUnit hα_inj (1 : ZMod 5) : ZMod 5)
    else -(grsNodalUnit hα_inj (0 : ZMod 5) : ZMod 5)
  have hv_mem : v ∈ LinearMap.ker (bmsSyndromeMatrix zmodFiveAlpha hα_inj
      (Fintype.card (ZMod 5) - (2 + zmodFiveE.card)) zmodFiveE
      (fun i j ↦ zmodFiveYBad i j - (zmodFiveF i).eval (zmodFiveAlpha j.val))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext ⟨i, a⟩
    rw [bmsSyndromeMatrix_zmodFive_mulVec hα_inj, Pi.zero_apply]
    have hj10 : j1 ≠ j0 := by decide
    have hv0 : v j0 = (grsNodalUnit hα_inj (1 : ZMod 5) : ZMod 5) := by simp [v]
    have hv1 : v j1 = -(grsNodalUnit hα_inj (0 : ZMod 5) : ZMod 5) := by simp [v, hj10]
    rw [hv0, hv1]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · have h00 : zmodFiveYBad 0 j0 - (zmodFiveF 0).eval 0 = 1 := by
        simp only [zmodFiveYBad, zmodFiveF, Polynomial.eval_C]
        decide
      have h01 : zmodFiveYBad 0 j1 - (zmodFiveF 0).eval 1 = 1 := by
        simp only [zmodFiveYBad, zmodFiveF, Polynomial.eval_C]
        decide
      rw [h00, h01]
      ring
    · have h10 : zmodFiveYBad 1 j0 - (zmodFiveF 1).eval 0 = 1 := by
        simp only [zmodFiveYBad, zmodFiveF, j0, Polynomial.eval_X, ↓reduceIte]
        decide
      have h11 : zmodFiveYBad 1 j1 - (zmodFiveF 1).eval 1 = 1 := by
        have hne : j1.val ≠ 0 := by decide
        simp only [zmodFiveYBad, zmodFiveF, j1, Polynomial.eval_X, hne, ↓reduceIte]
        decide
      rw [h10, h11]
      ring
  rw [hbot, Submodule.mem_bot] at hv_mem
  have hv0 : v j0 = 0 := congrFun hv_mem j0
  simp only [v, ↓reduceIte] at hv0
  exact Units.ne_zero _ hv0

private lemma prob_bky_zmod_five_helper (a : ℝ≥0∞)
    (ha : a = (zmodFiveE.card : ℝ≥0∞) / (Fintype.card (ZMod 5) : ℝ≥0∞)) :
    let _mSpace : MeasurableSpace (Fin 2 → zmodFiveE → ZMod 5) := ⊤
    let μ : MeasureTheory.Measure (Fin 2 → zmodFiveE → ZMod 5) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → zmodFiveE → ZMod 5))
    μ {yE | 1 < Module.finrank (ZMod 5)
        (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
          (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin)} ≤ a ∧
      1 - a ≤
        μ {yE | Module.finrank (ZMod 5)
          (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
            (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin) = 1} := by
  subst ha
  have hb := prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky
    (Function.injective_id : Function.Injective zmodFiveAlpha) (r := 2) (k := 2) (by omega)
    (by simp) (by rw [zmodFiveE_card, ZMod.card]) zmodFiveF_deg
  exact ⟨(le_of_eq (by congr 1)).trans hb.1, hb.2.trans (le_of_eq (by congr 1))⟩

/-- Concrete BKY bound instantiation on the `[5, 2]` `2`-interleaved Reed–Solomon code over
`ZMod 5` at `e = 2`: failure probability is at most `2 / 5` and unique-kernel success probability
is at least `3 / 5`. -/
theorem prob_bky_zmod_five :
    let _mSpace : MeasurableSpace (Fin 2 → zmodFiveE → ZMod 5) := ⊤
    let μ : MeasureTheory.Measure (Fin 2 → zmodFiveE → ZMod 5) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → zmodFiveE → ZMod 5))
    μ {yE | 1 < Module.finrank (ZMod 5)
        (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
          (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin)} ≤ (2 : ℝ≥0∞) / 5 ∧
      1 - (2 : ℝ≥0∞) / 5 ≤
        μ {yE | Module.finrank (ZMod 5)
          (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
            (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin) = 1} :=
  prob_bky_zmod_five_helper ((2 : ℝ≥0∞) / 5) (by rw [zmodFiveE_card, ZMod.card]; norm_num)

private lemma prob_bms_zmod_five_helper (a : ℝ)
    (ha : a = Real.exp ((Fintype.card (ZMod 5) : ℝ) ^ (2 - (2 : ℤ))) /
      ((Fintype.card (ZMod 5) : ℝ) - 1)) :
    let _mSpace : MeasurableSpace (Fin 2 → zmodFiveE → ZMod 5) := ⊤
    let μ : MeasureTheory.Measure (Fin 2 → zmodFiveE → ZMod 5) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → zmodFiveE → ZMod 5))
    (μ {yE | 1 < Module.finrank (ZMod 5)
        (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
          (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin)}).toReal ≤ a ∧
      1 - a ≤
        (μ {yE | Module.finrank (ZMod 5)
          (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
            (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin) = 1}).toReal := by
  subst ha
  have hb := prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bms
    (Function.injective_id : Function.Injective zmodFiveAlpha) (r := 2) (k := 2) (by omega)
    (by simp) (by rw [zmodFiveE_card, ZMod.card]) zmodFiveF_deg
  exact ⟨(le_of_eq (by congr 2)).trans hb.1, hb.2.trans (le_of_eq (by congr 2))⟩

/-- Concrete BMS exponential bound instantiation on the `[5, 2]` `2`-interleaved Reed–Solomon code
over `ZMod 5` at `e = 2`: failure probability is at most `Real.exp 1 / 4`. -/
theorem prob_bms_zmod_five :
    let _mSpace : MeasurableSpace (Fin 2 → zmodFiveE → ZMod 5) := ⊤
    let μ : MeasureTheory.Measure (Fin 2 → zmodFiveE → ZMod 5) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → zmodFiveE → ZMod 5))
    (μ {yE | 1 < Module.finrank (ZMod 5)
        (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
          (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin)}).toReal ≤
        Real.exp 1 / 4 ∧
      1 - Real.exp 1 / 4 ≤
        (μ {yE | Module.finrank (ZMod 5)
          (LinearMap.ker (sprKeyEquationMatrix zmodFiveAlpha 2 2 zmodFiveE.card
            (sprSpliceY zmodFiveAlpha zmodFiveE zmodFiveF yE)).mulVecLin) = 1}).toReal :=
  prob_bms_zmod_five_helper (Real.exp 1 / 4) (by rw [ZMod.card]; norm_num)

end ConcreteWitness

end PaperLib.InformationTheory.Coding

end

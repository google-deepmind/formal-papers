module

public import PaperLib.Analysis.StokesOseenExterior.BoxIntegralRepresentation
public import PaperLib.Analysis.StokesOseenExterior.KyedMarcinkiewicz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Binary Multi-Index Derivative Calculus on Open Sets

This module develops (under standard Lean axioms) calculus rules for `complexMultiIndexPartialDeriv`
along binary multi-indices `binIdx S` (factored onto `indMultiIndex S`) on arbitrary open subsets
of $\mathbb{R}^d$, with directional complex derivatives `cPartialDeriv` factored onto
`complexMultiIndexPartialDeriv (unitMultiIndex j)`:

1. **Open-set locality, smoothness, and insertion**: on any open set $U \subseteq \mathbb{R}^d$,
   binary derivatives depend only on values on $U$, preserve $C^\infty$ smoothness, and satisfy
   the step law $\partial^{\mathrm{binIdx}(\mathrm{insert}\,j\,S)} f = \partial_j
   \partial^{\mathrm{binIdx}\,S} f$ for $j \notin S$.
2. **Product and separable-reciprocal formulas**: the binary Leibniz rule, exact formula for
   separable products $\prod_k h_k(y_k)$, and exact formula for separable reciprocals
   $(\sum_k g_k(y_k))^{-1}$.
3. **Master separable-quotient Marcinkiewicz bound**:
   `norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le` and
   `satisfiesLizorkinSymbolBound_zero_of_binIdx`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

/-! ### Section 1: Binary Derivative Calculus on Open Sets -/

section BinaryDerivCalculus

/-- Binary multi-index supported on a finite coordinate set $S \subseteq \mathrm{Fin}\,d$,
factored onto `indMultiIndex`. -/
def binIdx {d : ℕ} (S : Finset (Fin d)) : Fin d → ℕ :=
  indMultiIndex S

/-- Definitional unfolding of `binIdx`. -/
lemma binIdx_apply {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    binIdx S i = if i ∈ S then 1 else 0 :=
  indMultiIndex_apply S i

/-- The empty binary multi-index is zero. -/
@[simp]
lemma binIdx_empty (d : ℕ) : binIdx (∅ : Finset (Fin d)) = 0 :=
  indMultiIndex_empty d

/-- Every binary multi-index `α` equals `binIdx S` for its support `S = {i | α i = 1}`. -/
lemma eq_binIdx_of_isBinaryMultiIndex {d : ℕ} {α : Fin d → ℕ} (hα : IsBinaryMultiIndex α) :
    α = binIdx (Finset.univ.filter fun i : Fin d ↦ α i = 1) := by
  ext i
  rw [binIdx_apply]
  have hi : α i ≤ 1 := isBinaryMultiIndex_iff.1 hα i
  by_cases h1 : α i = 1
  · simp [h1]
  · have h0 : α i = 0 := by omega
    simp [h0]

/-- Directional complex partial derivative along coordinate $j \in \mathrm{Fin}\,d$, factored onto
`complexMultiIndexPartialDeriv (unitMultiIndex j)` at differentiable points. -/
def cPartialDeriv {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ := by
  classical
  exact if DifferentiableAt ℝ f x then complexMultiIndexPartialDeriv (unitMultiIndex j) f x else 0

/-- At differentiable points, `cPartialDeriv j f x` agrees with
`complexMultiIndexPartialDeriv (unitMultiIndex j) f x`. -/
lemma cPartialDeriv_eq_complexMultiIndexPartialDeriv {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    cPartialDeriv j f x = complexMultiIndexPartialDeriv (unitMultiIndex j) f x := by
  classical
  simp [cPartialDeriv, hf]

/-- Definitional unfolding of `cPartialDeriv`. -/
lemma cPartialDeriv_def {d : ℕ} (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cPartialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  classical
  by_cases hf : DifferentiableAt ℝ f x
  · rw [cPartialDeriv_eq_complexMultiIndexPartialDeriv j hf]
    have hre : (complexMultiIndexPartialDeriv (unitMultiIndex j) f x).re =
        (fderiv ℝ f x (EuclideanSpace.single j 1)).re := by
      have hcomp : HasFDerivAt (fun y ↦ Complex.reCLM (f y))
          (Complex.reCLM.comp (fderiv ℝ f x)) x :=
        Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
      rw [complexMultiIndexPartialDeriv_re, multiIndexPartialDerivEuc_unitMultiIndex,
        partialDerivEuc_apply]
      change fderiv ℝ (fun y ↦ Complex.reCLM (f y)) x (EuclideanSpace.single j 1) =
        Complex.reCLM (fderiv ℝ f x (EuclideanSpace.single j 1))
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have him : (complexMultiIndexPartialDeriv (unitMultiIndex j) f x).im =
        (fderiv ℝ f x (EuclideanSpace.single j 1)).im := by
      have hcomp : HasFDerivAt (fun y ↦ Complex.imCLM (f y))
          (Complex.imCLM.comp (fderiv ℝ f x)) x :=
        Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
      rw [complexMultiIndexPartialDeriv_im, multiIndexPartialDerivEuc_unitMultiIndex,
        partialDerivEuc_apply]
      change fderiv ℝ (fun y ↦ Complex.imCLM (f y)) x (EuclideanSpace.single j 1) =
        Complex.imCLM (fderiv ℝ f x (EuclideanSpace.single j 1))
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    exact Complex.ext hre him
  · simp [cPartialDeriv, hf, fderiv_zero_of_not_differentiableAt hf]

private lemma partialDerivEuc_congr_on {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : EqOn f g U) (j : Fin d) :
    EqOn (partialDerivEuc j f) (partialDerivEuc j g) U := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, hfg⟩
  change fderiv ℝ f x (EuclideanSpace.single j 1) = fderiv ℝ g x (EuclideanSpace.single j 1)
  rw [hev.fderiv_eq]

private lemma cPartialDeriv_congr_on {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hfg : EqOn f g U) (j : Fin d) :
    EqOn (cPartialDeriv j f) (cPartialDeriv j g) U := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hx, hfg⟩
  rw [cPartialDeriv_def, cPartialDeriv_def, hev.fderiv_eq]

private lemma contDiffOn_partialDerivEuc {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin d) :
    ContDiffOn ℝ ∞ (partialDerivEuc j f) U := by
  intro x hx
  have hca : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hca.fderiv_right (by simp)
  exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt

private lemma partialDerivEuc_comm_on {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (i j : Fin d) :
    EqOn (partialDerivEuc i (partialDerivEuc j f))
      (partialDerivEuc j (partialDerivEuc i f)) U := by
  intro x hx
  have h2 : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (h2.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma foldBin_congr_set {d : ℕ} {S₁ S₂ : Finset (Fin d)} :
    ∀ (l : List (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i ∈ l, indMultiIndex S₁ i = indMultiIndex S₂ i) →
      l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S₁ i] h) f =
        l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S₂ i] h) f
  | [], _, _ => rfl
  | a :: tl, f, h => by
      rw [List.foldl_cons, List.foldl_cons, h a List.mem_cons_self]
      exact foldBin_congr_set tl _ fun i hi ↦ h i (List.mem_cons_of_mem a hi)

private lemma foldBin_congr_on {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (S : Finset (Fin d)) :
    ∀ (l : List (Fin d)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}, EqOn f g U →
      EqOn (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) f)
        (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) g) U
  | [], _, _, hfg => hfg
  | a :: tl, f, g, hfg => by
      rw [List.foldl_cons, List.foldl_cons]
      refine foldBin_congr_on hU S tl ?_
      rw [indMultiIndex_apply]
      split_ifs
      · simpa using partialDerivEuc_congr_on hU hfg a
      · simpa using hfg

private lemma foldBin_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (S : Finset (Fin d)) :
    ∀ (l : List (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) f) U
  | [], _, hf => hf
  | a :: tl, f, hf => by
      rw [List.foldl_cons]
      refine foldBin_contDiffOn hU S tl ?_
      rw [indMultiIndex_apply]
      split_ifs
      · simpa using contDiffOn_partialDerivEuc hU hf a
      · simpa using hf

private lemma foldBin_comm_partialDerivEuc {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (S : Finset (Fin d)) (j : Fin d) :
    ∀ (l : List (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) (partialDerivEuc j f))
        (partialDerivEuc j (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) f)) U
  | [], _, _ => Set.eqOn_refl _ _
  | a :: tl, f, hf => by
      rw [List.foldl_cons, List.foldl_cons]
      have hcd : ContDiffOn ℝ ∞ ((partialDerivEuc a)^[indMultiIndex S a] f) U := by
        rw [indMultiIndex_apply]
        split_ifs
        · simpa using contDiffOn_partialDerivEuc hU hf a
        · simpa using hf
      have hswap : EqOn ((partialDerivEuc a)^[indMultiIndex S a] (partialDerivEuc j f))
          (partialDerivEuc j ((partialDerivEuc a)^[indMultiIndex S a] f)) U := by
        rw [indMultiIndex_apply]
        split_ifs
        · simpa using partialDerivEuc_comm_on hU hf a j
        · exact Set.eqOn_refl _ _
      exact (foldBin_congr_on hU S tl hswap).trans (foldBin_comm_partialDerivEuc hU S j tl hcd)

private lemma foldBin_insert {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {S : Finset (Fin d)} {j : Fin d} (hj : j ∉ S) :
    ∀ (l : List (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
      l.Nodup → j ∈ l → ContDiffOn ℝ ∞ f U →
      EqOn (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex (insert j S) i] h) f)
        (partialDerivEuc j (l.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h) f)) U
  | [], _, _, hmem, _ => absurd hmem List.not_mem_nil
  | a :: tl, f, hnd, hmem, hf => by
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, List.foldl_cons]
      rcases List.mem_cons.1 hmem with rfl | htl
      · have h1 : indMultiIndex (insert j S) j = 1 := by simp [indMultiIndex_apply]
        have h0 : indMultiIndex S j = 0 := by simp [indMultiIndex_apply, hj]
        rw [h1, h0, Function.iterate_one, Function.iterate_zero_apply]
        have hset : tl.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex (insert j S) i] h)
            (partialDerivEuc j f) =
            tl.foldl (fun h i ↦ (partialDerivEuc i)^[indMultiIndex S i] h)
              (partialDerivEuc j f) :=
          foldBin_congr_set tl _ fun i hi ↦ by
            have hne : i ≠ j := fun h ↦ hnd.1 (h ▸ hi)
            simp [indMultiIndex_apply, hne]
        rw [hset]
        exact foldBin_comm_partialDerivEuc hU S j tl hf
      · have hne : a ≠ j := fun h ↦ hnd.1 (h ▸ htl)
        have ha : indMultiIndex (insert j S) a = indMultiIndex S a := by
          simp [indMultiIndex_apply, hne]
        rw [ha]
        have hcd : ContDiffOn ℝ ∞ ((partialDerivEuc a)^[indMultiIndex S a] f) U := by
          rw [indMultiIndex_apply]
          split_ifs
          · simpa using contDiffOn_partialDerivEuc hU hf a
          · simpa using hf
        exact foldBin_insert hU hj tl hnd.2 htl hcd

/-- On an open set `U`, `complexMultiIndexPartialDeriv (binIdx S)` depends only on values on `U`. -/
lemma complexMultiIndexPartialDeriv_binIdx_congr_on {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (S : Finset (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hfg : EqOn f g U) :
    EqOn (complexMultiIndexPartialDeriv (binIdx S) f)
      (complexMultiIndexPartialDeriv (binIdx S) g) U := by
  intro x hx
  apply Complex.ext
  · simp only [complexMultiIndexPartialDeriv_re, multiIndexPartialDerivEuc_def]
    exact foldBin_congr_on hU S (List.finRange d) (fun y hy ↦ congrArg Complex.re (hfg hy)) hx
  · simp only [complexMultiIndexPartialDeriv_im, multiIndexPartialDerivEuc_def]
    exact foldBin_congr_on hU S (List.finRange d) (fun y hy ↦ congrArg Complex.im (hfg hy)) hx

/-- Smoothness of `complexMultiIndexPartialDeriv (binIdx S) f` on an open set `U`. -/
lemma complexMultiIndexPartialDeriv_binIdx_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (S : Finset (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (complexMultiIndexPartialDeriv (binIdx S) f) U := by
  have hre :
      ContDiffOn ℝ ∞ (multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (f y).re)) U := by
    rw [multiIndexPartialDerivEuc_def]
    exact foldBin_contDiffOn hU S (List.finRange d) (Complex.reCLM.contDiff.comp_contDiffOn hf)
  have him :
      ContDiffOn ℝ ∞ (multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (f y).im)) U := by
    rw [multiIndexPartialDerivEuc_def]
    exact foldBin_contDiffOn hU S (List.finRange d) (Complex.imCLM.contDiff.comp_contDiffOn hf)
  have heq : complexMultiIndexPartialDeriv (binIdx S) f =
      fun y ↦ (multiIndexPartialDerivEuc (indMultiIndex S) (fun z ↦ (f z).re) y : ℂ) +
        Complex.I * (multiIndexPartialDerivEuc (indMultiIndex S) (fun z ↦ (f z).im) y : ℂ) := by
    ext y; exact complexMultiIndexPartialDeriv_def (indMultiIndex S) f y
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn him))

/-- Insertion step for `complexMultiIndexPartialDeriv (binIdx S)` on an open set `U`. -/
lemma complexMultiIndexPartialDeriv_binIdx_insert {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {S : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ S) {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (complexMultiIndexPartialDeriv (binIdx (insert j S)) f)
      (cPartialDeriv j (complexMultiIndexPartialDeriv (binIdx S) f)) U := by
  intro x hx
  have hScd := complexMultiIndexPartialDeriv_binIdx_contDiffOn hU S hf
  have hSdiff : DifferentiableAt ℝ (complexMultiIndexPartialDeriv (binIdx S) f) x :=
    (hScd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  apply Complex.ext
  · rw [cPartialDeriv_eq_complexMultiIndexPartialDeriv j hSdiff,
      complexMultiIndexPartialDeriv_re, complexMultiIndexPartialDeriv_re,
      multiIndexPartialDerivEuc_unitMultiIndex]
    have hfun : (fun y ↦ (complexMultiIndexPartialDeriv (binIdx S) f y).re) =
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (f y).re) := by
      ext y; exact complexMultiIndexPartialDeriv_re (indMultiIndex S) f y
    rw [hfun, multiIndexPartialDerivEuc_def, multiIndexPartialDerivEuc_def]
    exact foldBin_insert hU hj (List.finRange d) (List.nodup_finRange d) (List.mem_finRange j)
      (Complex.reCLM.contDiff.comp_contDiffOn hf) hx
  · rw [cPartialDeriv_eq_complexMultiIndexPartialDeriv j hSdiff,
      complexMultiIndexPartialDeriv_im, complexMultiIndexPartialDeriv_im,
      multiIndexPartialDerivEuc_unitMultiIndex]
    have hfun : (fun y ↦ (complexMultiIndexPartialDeriv (binIdx S) f y).im) =
        multiIndexPartialDerivEuc (indMultiIndex S) (fun y ↦ (f y).im) := by
      ext y; exact complexMultiIndexPartialDeriv_im (indMultiIndex S) f y
    rw [hfun, multiIndexPartialDerivEuc_def, multiIndexPartialDerivEuc_def]
    exact foldBin_insert hU hj (List.finRange d) (List.nodup_finRange d) (List.mem_finRange j)
      (Complex.imCLM.contDiff.comp_contDiffOn hf) hx

private lemma cPartialDeriv_add {d : ℕ} (j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    cPartialDeriv j (fun y ↦ f y + g y) x = cPartialDeriv j f x + cPartialDeriv j g x := by
  rw [cPartialDeriv_def, cPartialDeriv_def, cPartialDeriv_def, fderiv_fun_add hf hg]
  rfl

private lemma cPartialDeriv_finset_sum {d : ℕ} {ι : Type*} (j : Fin d) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    cPartialDeriv j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, cPartialDeriv j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, cPartialDeriv_def, fderiv_fun_const]
      rfl
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have hfs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
        DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [cPartialDeriv_add j hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cPartialDeriv_const_mul {d : ℕ} (j : Fin d) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    cPartialDeriv j (fun y ↦ c * f y) x = c * cPartialDeriv j f x := by
  have h : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [cPartialDeriv_def, cPartialDeriv_def, h.fderiv]
  rfl

private lemma differentiableAt_finset_prod_c {d : ℕ} {ι : Type*} (A : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k ∈ A, DifferentiableAt ℝ (f k) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ k ∈ A, f k y) x := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℂ)
  | @insert a A ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a A)).fun_mul
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma cPartialDeriv_mul {d : ℕ} (j : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    cPartialDeriv j (fun y ↦ f y * g y) x =
      cPartialDeriv j f x * g x + f x * cPartialDeriv j g x := by
  have h := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  rw [cPartialDeriv_def, cPartialDeriv_def, cPartialDeriv_def, h.fderiv]
  change f x * fderiv ℝ g x (EuclideanSpace.single j 1) +
      g x * fderiv ℝ f x (EuclideanSpace.single j 1) =
    fderiv ℝ f x (EuclideanSpace.single j 1) * g x +
      f x * fderiv ℝ g x (EuclideanSpace.single j 1)
  ring

private lemma cPartialDeriv_pow_inv {d : ℕ} (j : Fin d) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    cPartialDeriv j (fun y ↦ ((f y) ^ (n + 1))⁻¹) x =
      -(((n + 1 : ℕ) : ℂ) * cPartialDeriv j f x * ((f x) ^ (n + 2))⁻¹) := by
  have hp : HasDerivAt (fun z : ℂ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (f x) ^ n) (f x) := by
    simpa using hasDerivAt_pow (n + 1) (f x)
  have h1 := hp.inv (pow_ne_zero (n + 1) hfx)
  have hcomp := (h1.hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  rw [cPartialDeriv_def, cPartialDeriv_def,
    show (fun y ↦ ((f y) ^ (n + 1))⁻¹) = ((fun z : ℂ ↦ z ^ (n + 1))⁻¹) ∘ f from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f x (EuclideanSpace.single j 1)) •
      (-(((n + 1 : ℕ) : ℂ) * (f x) ^ n) / ((f x) ^ (n + 1)) ^ 2) =
    -(((n + 1 : ℕ) : ℂ) * fderiv ℝ f x (EuclideanSpace.single j 1) * ((f x) ^ (n + 2))⁻¹)
  rw [smul_eq_mul]
  field_simp [hfx]
  ring

private lemma cPartialDeriv_coord {d : ℕ} (j k : Fin d) {h : ℝ → ℂ} {h' : ℂ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : HasDerivAt h h' (x k)) :
    cPartialDeriv j (fun y ↦ h (y k)) x = if j = k then h' else 0 := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hcomp := hh.hasFDerivAt.comp x proj.hasFDerivAt
  rw [cPartialDeriv_def,
    show (fun y : EuclideanSpace ℝ (Fin d) ↦ h (y k)) = h ∘ proj from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (EuclideanSpace.single j (1 : ℝ) k) • h' = if j = k then h' else 0
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Ne.symm hjk, hjk]

private lemma cPartialDeriv_prod_coord_of_notMem {d : ℕ} (j : Fin d) (A : Finset (Fin d))
    (hj : j ∉ A) {f : Fin d → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k ∈ A, DifferentiableAt ℝ (f k) (x k)) :
    cPartialDeriv j (fun y ↦ ∏ k ∈ A, f k (y k)) x = 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, cPartialDeriv_def, fderiv_fun_const]
      rfl
  | @insert a A ha ih =>
      have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a A)
      have hjA : j ∉ A := fun h ↦ hj (Finset.mem_insert_of_mem h)
      have hfa : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ f a (y a)) x :=
        (hf a (Finset.mem_insert_self a A)).comp x
          (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt
      have hfA :
          DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k ∈ A, f k (y k)) x :=
        differentiableAt_finset_prod_c A (fun k y ↦ f k (y k)) fun k hk ↦
          (hf k (Finset.mem_insert_of_mem hk)).comp x
            (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      have hca : cPartialDeriv j (fun y ↦ f a (y a)) x = 0 := by
        rw [cPartialDeriv_coord j a (hf a (Finset.mem_insert_self a A)).hasDerivAt]
        simp only [hja, ↓reduceIte]
      simp only [Finset.prod_insert ha]
      rw [cPartialDeriv_mul j hfa hfA, hca,
        ih hjA (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)), zero_mul, mul_zero, add_zero]

/-- Binary Leibniz rule for `complexMultiIndexPartialDeriv (binIdx S)` on an open set `U`. -/
lemma complexMultiIndexPartialDeriv_binIdx_mul {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (S : Finset (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (complexMultiIndexPartialDeriv (binIdx S) (fun y ↦ f y * g y))
      (fun y ↦ ∑ T ∈ S.powerset,
        complexMultiIndexPartialDeriv (binIdx T) f y *
          complexMultiIndexPartialDeriv (binIdx (S \ T)) g y) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro x _
      simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff,
        binIdx_empty, complexMultiIndexPartialDeriv_zero]
  | @insert j S hj ih =>
      intro x hx
      rw [complexMultiIndexPartialDeriv_binIdx_insert hU hj (hf.mul hg) hx,
        cPartialDeriv_congr_on hU ih j hx]
      have hdiff : ∀ T ∈ S.powerset, DifferentiableAt ℝ
          (fun y ↦ complexMultiIndexPartialDeriv (binIdx T) f y *
            complexMultiIndexPartialDeriv (binIdx (S \ T)) g y) x := fun T _ ↦
        ((complexMultiIndexPartialDeriv_binIdx_contDiffOn hU T hf).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp) |>.mul
        (((complexMultiIndexPartialDeriv_binIdx_contDiffOn hU (S \ T) hg).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp))
      rw [cPartialDeriv_finset_sum j S.powerset _ hdiff]
      have hterm : ∀ T ∈ S.powerset,
          cPartialDeriv j (fun y ↦ complexMultiIndexPartialDeriv (binIdx T) f y *
            complexMultiIndexPartialDeriv (binIdx (S \ T)) g y) x =
            complexMultiIndexPartialDeriv (binIdx (insert j T)) f x *
              complexMultiIndexPartialDeriv (binIdx (S \ T)) g x +
            complexMultiIndexPartialDeriv (binIdx T) f x *
              complexMultiIndexPartialDeriv (binIdx (insert j (S \ T))) g x := by
        intro T hT
        have hTsub : T ⊆ S := Finset.mem_powerset.1 hT
        have hjT : j ∉ T := fun h ↦ hj (hTsub h)
        have hjST : j ∉ S \ T := fun h ↦ hj (Finset.sdiff_subset h)
        have hfT := ((complexMultiIndexPartialDeriv_binIdx_contDiffOn hU T hf).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp)
        have hgST := ((complexMultiIndexPartialDeriv_binIdx_contDiffOn hU (S \ T) hg).contDiffAt
          (hU.mem_nhds hx)).differentiableAt (by simp)
        rw [cPartialDeriv_mul j hfT hgST,
          ← complexMultiIndexPartialDeriv_binIdx_insert hU hjT hf hx,
          ← complexMultiIndexPartialDeriv_binIdx_insert hU hjST hg hx]
      dsimp only
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.powerset_insert,
        Finset.sum_union]
      · rw [add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hjT : j ∉ T := fun h ↦ hj (Finset.mem_powerset.1 hT h)
          rw [Finset.insert_sdiff_of_notMem _ hjT]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hsd : insert j S \ insert j T = S \ T := by
              ext k
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.resolve_left h2, h3⟩,
                fun ⟨h1, h3⟩ ↦ ⟨Or.inr h1, fun hkj ↦ hj (hkj ▸ h1), h3⟩⟩
            rw [hsd]
          · intro A hA B hB hAB
            have hjA : j ∉ A := fun h ↦ hj (Finset.mem_powerset.1 hA h)
            have hjB : j ∉ B := fun h ↦ hj (Finset.mem_powerset.1 hB h)
            simpa [hjA, hjB] using congrArg (fun s ↦ s.erase j) hAB
      · rw [Finset.disjoint_left]
        intro A hA hAim
        rcases Finset.mem_image.1 hAim with ⟨B, _, rfl⟩
        exact hj (Finset.mem_powerset.1 hA (Finset.mem_insert_self j B))

/-- Binary multi-index derivative of a separable product $\prod_k h_k(y_k)$. -/
lemma complexMultiIndexPartialDeriv_binIdx_prod_coord {d : ℕ} (S : Finset (Fin d))
    {h h' : Fin d → ℝ → ℂ} (hh : ∀ k, ContDiff ℝ ∞ (h k))
    (hh' : ∀ k t, HasDerivAt (h k) (h' k t) t) (x : EuclideanSpace ℝ (Fin d)) :
    complexMultiIndexPartialDeriv (binIdx S) (fun y ↦ ∏ k : Fin d, h k (y k)) x =
      ∏ k : Fin d, if k ∈ S then h' k (x k) else h k (x k) := by
  classical
  have hh'_cd : ∀ k, ContDiff ℝ ∞ (h' k) := fun k ↦ by
    have heq : h' k = deriv (h k) := funext fun t ↦ (hh' k t).deriv.symm
    rw [heq]; exact (contDiff_infty_iff_deriv.1 (hh k)).2
  have hprod_cd :
      ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, h k (y k)) univ :=
    (contDiff_prod fun k _ ↦
      (hh k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn
  induction S using Finset.induction_on generalizing x with
  | empty =>
      simp only [binIdx_empty, complexMultiIndexPartialDeriv_zero, Finset.notMem_empty,
        ↓reduceIte]
  | @insert j S hj ih =>
      rw [complexMultiIndexPartialDeriv_binIdx_insert isOpen_univ hj hprod_cd (mem_univ x),
        cPartialDeriv_congr_on isOpen_univ (fun y _ ↦ ih y) j (mem_univ x)]
      let q : Fin d → ℝ → ℂ := fun k t ↦ if k ∈ S then h' k t else h k t
      have hq_diff : ∀ k t, DifferentiableAt ℝ (q k) t := fun k t ↦ by
        dsimp only [q]
        split_ifs
        · exact (hh'_cd k).differentiable (by simp) t
        · exact (hh k).differentiable (by simp) t
      have hsplit : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, q k (y k)) =
          fun y ↦ h j (y j) * ∏ k ∈ Finset.univ.erase j, q k (y k) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q k (y k)) (Finset.mem_univ j)]
        simp only [q, hj, ↓reduceIte]
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d,
          if k ∈ S then h' k (y k) else h k (y k)) =
          fun y ↦ h j (y j) * ∏ k ∈ Finset.univ.erase j, q k (y k) from hsplit]
      have hdj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ h j (y j)) x :=
        ((hh j).differentiable (by simp) (x j)).comp x
          (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
      have hdrest : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k ∈ Finset.univ.erase j, q k (y k)) x :=
        differentiableAt_finset_prod_c (Finset.univ.erase j) (fun k y ↦ q k (y k)) fun k _ ↦ by
          simpa [Function.comp_def] using
            (hq_diff k (x k)).comp x (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      rw [cPartialDeriv_mul j hdj hdrest, cPartialDeriv_coord j j (hh' j (x j)),
        cPartialDeriv_prod_coord_of_notMem j _ (Finset.notMem_erase j _)
          (fun k _ ↦ hq_diff k (x k)),
        mul_zero, add_zero, ← Finset.mul_prod_erase Finset.univ
          (fun k ↦ if k ∈ insert j S then h' k (x k) else h k (x k)) (Finset.mem_univ j)]
      simp only [↓reduceIte, Finset.mem_insert_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [q, Finset.mem_insert, hne, false_or]

/-- Binary multi-index derivative of a separable reciprocal $(\sum_k g_k(y_k))^{-1}$ on an open
set `U` where the denominator does not vanish. -/
lemma complexMultiIndexPartialDeriv_binIdx_inv_sum_coord {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (S : Finset (Fin d))
    {g g' : Fin d → ℝ → ℂ} (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hg' : ∀ k t, HasDerivAt (g k) (g' k t) t)
    (hD_ne : ∀ y ∈ U, (∑ k : Fin d, g k (y k)) ≠ 0) :
    EqOn (complexMultiIndexPartialDeriv (binIdx S)
        (fun y ↦ (∑ k : Fin d, g k (y k))⁻¹))
      (fun y ↦ (-1 : ℂ) ^ S.card * (S.card.factorial : ℂ) *
        (∏ k ∈ S, g' k (y k)) * ((∑ k : Fin d, g k (y k)) ^ (S.card + 1))⁻¹) U := by
  classical
  let D : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∑ k : Fin d, g k (y k)
  have hD_cd : ContDiff ℝ ∞ D :=
    ContDiff.sum fun k _ ↦ (hg k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hD_inv_cd : ContDiffOn ℝ ∞ (fun y ↦ (D y)⁻¹) U := hD_cd.contDiffOn.inv hD_ne
  have hg'_cd : ∀ k, ContDiff ℝ ∞ (g' k) := fun k ↦ by
    have heq : g' k = deriv (g k) := funext fun t ↦ (hg' k t).deriv.symm
    rw [heq]; exact (contDiff_infty_iff_deriv.1 (hg k)).2
  have hD_deriv : ∀ j x, cPartialDeriv j D x = g' j (x j) := fun j x ↦ by
    have hd : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ g k (y k)) x := fun k _ ↦
      ((hg k).differentiable (by simp) (x k)).comp x
        (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
    rw [cPartialDeriv_finset_sum j Finset.univ _ hd]
    trans ∑ k : Fin d, if j = k then g' k (x k) else 0
    · exact Finset.sum_congr rfl fun k _ ↦ cPartialDeriv_coord j k (hg' k (x k))
    · simp
  induction S using Finset.induction_on with
  | empty =>
      intro x _
      simp [binIdx_empty]
  | @insert j S hj ih =>
      intro x hx
      rw [complexMultiIndexPartialDeriv_binIdx_insert hU hj hD_inv_cd hx,
        cPartialDeriv_congr_on hU ih j hx]
      have hc : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (-1 : ℂ) ^ S.card * (S.card.factorial : ℂ) *
            (∏ k ∈ S, g' k (y k)) * (D y ^ (S.card + 1))⁻¹) =
          fun y ↦ ((-1 : ℂ) ^ S.card * (S.card.factorial : ℂ)) *
            ((∏ k ∈ S, g' k (y k)) * (D y ^ (S.card + 1))⁻¹) := by
        ext y; ring
      rw [hc]
      have hdprod : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k ∈ S, g' k (y k)) x :=
        differentiableAt_finset_prod_c S (fun k y ↦ g' k (y k)) fun k _ ↦ by
          simpa [Function.comp_def] using
            ((hg'_cd k).differentiable (by simp) (x k)).comp x
              (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      have hdinv : DifferentiableAt ℝ (fun y ↦ (D y ^ (S.card + 1))⁻¹) x :=
        ((hD_cd.differentiable (by simp) x).pow (S.card + 1)).inv
          (pow_ne_zero (S.card + 1) (hD_ne x hx))
      dsimp only
      rw [cPartialDeriv_const_mul j _ (hdprod.fun_mul hdinv),
        cPartialDeriv_mul j hdprod hdinv,
        cPartialDeriv_prod_coord_of_notMem j S hj
          (fun k _ ↦ (hg'_cd k).differentiable (by simp) (x k)),
        zero_mul, zero_add,
        cPartialDeriv_pow_inv j S.card (hD_cd.differentiable (by simp) x) (hD_ne x hx),
        hD_deriv j x, Finset.card_insert_of_notMem hj, Finset.prod_insert hj,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      change (-1) ^ S.card * ↑S.card.factorial *
          ((∏ k ∈ S, g' k (x k)) *
            -(↑(S.card + 1) * g' j (x j) * (D x ^ (S.card + 2))⁻¹)) =
        (-1) ^ S.card * -1 * (↑(S.card + 1) * ↑S.card.factorial) *
          (g' j (x j) * ∏ k ∈ S, g' k (x k)) * (D x ^ (S.card + 1 + 1))⁻¹
      ring

/-- Pointwise monotonicity of finite real products with nonnegative factors. -/
lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hga := hfa.trans (hfg a (Finset.mem_insert_self a s))
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hps hga

/-- Subset monotonicity of finite real products whose factors are at least $1$. -/
lemma prod_le_prod_of_subset_one_le_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → ℝ} (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have hunion : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [hunion, Finset.prod_union disjoint_sdiff_self_right]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    simpa only [Finset.prod_const_one] using
      prod_le_prod_real (t \ s) (fun _ _ ↦ zero_le_one)
        (fun i hi ↦ hf i (Finset.sdiff_subset hi))
  have hs0 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hst hi))
  nlinarith

/-- Master Marcinkiewicz symbol bound for separable quotients on an open set `U`. -/
lemma norm_prod_abs_complexMultiIndexPartialDeriv_binIdx_separable_le {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {h h' g g' : Fin d → ℝ → ℂ}
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (hh' : ∀ k t, HasDerivAt (h k) (h' k t) t)
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hg' : ∀ k t, HasDerivAt (g k) (g' k t) t)
    (hD_ne : ∀ y ∈ U, (∑ k : Fin d, g k (y k)) ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) {B : Fin d → ℝ} (hB : ∀ k, 1 ≤ B k)
    (hN : ∀ T : Finset (Fin d), ∀ y ∈ U,
      (∏ k : Fin d, if k ∈ T then |y k| * ‖h' k (y k)‖ else ‖h k (y k)‖) ≤
        A * ‖∑ k : Fin d, g k (y k)‖)
    (hG : ∀ k : Fin d, ∀ y ∈ U,
      |y k| * ‖g' k (y k)‖ ≤ B k * ‖∑ j : Fin d, g j (y j)‖)
    (S : Finset (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (∏ k : Fin d, |x k| ^ ((0 : ℝ) + (binIdx S k : ℝ))) *
      ‖complexMultiIndexPartialDeriv (binIdx S)
        (fun y ↦ (∏ k : Fin d, h k (y k)) * (∑ k : Fin d, g k (y k))⁻¹) x‖ ≤
      ((2 : ℝ) ^ d * (d.factorial : ℝ)) * A * ∏ k : Fin d, B k := by
  classical
  let D : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ ∑ k : Fin d, g k (y k)
  have hD_pos : 0 < ‖D x‖ := norm_pos_iff.2 (hD_ne x hx)
  have hN_cd :
      ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, h k (y k)) U :=
    (contDiff_prod fun k _ ↦
      (hh k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn
  have hD_inv_cd : ContDiffOn ℝ ∞ (fun y ↦ (D y)⁻¹) U :=
    (ContDiff.sum fun k _ ↦
      (hg k).comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffOn.inv hD_ne
  have hprod_abs :
      (∏ k : Fin d, |x k| ^ ((0 : ℝ) + (binIdx S k : ℝ))) = ∏ k ∈ S, |x k| := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [binIdx_apply, hk]
    · intro k _ hk
      simp [binIdx_apply, hk]
  rw [hprod_abs, complexMultiIndexPartialDeriv_binIdx_mul hU S hN_cd hD_inv_cd hx]
  have hsum_le : (∏ k ∈ S, |x k|) *
      ‖∑ T ∈ S.powerset,
          complexMultiIndexPartialDeriv (binIdx T) (fun y ↦ ∏ k : Fin d, h k (y k)) x *
            complexMultiIndexPartialDeriv (binIdx (S \ T)) (fun y ↦ (D y)⁻¹) x‖ ≤
      ∑ T ∈ S.powerset, (∏ k ∈ S, |x k|) *
        (‖complexMultiIndexPartialDeriv (binIdx T) (fun y ↦ ∏ k : Fin d, h k (y k)) x‖ *
          ‖complexMultiIndexPartialDeriv (binIdx (S \ T)) (fun y ↦ (D y)⁻¹) x‖) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ (norm_mul _ _).le)
  have hterm_le : ∀ T ∈ S.powerset,
      (∏ k ∈ S, |x k|) *
        (‖complexMultiIndexPartialDeriv (binIdx T) (fun y ↦ ∏ k : Fin d, h k (y k)) x‖ *
          ‖complexMultiIndexPartialDeriv (binIdx (S \ T)) (fun y ↦ (D y)⁻¹) x‖) ≤
      (d.factorial : ℝ) * A * ∏ k : Fin d, B k := by
    intro T hT
    have hTsub : T ⊆ S := Finset.mem_powerset.1 hT
    have hsplit_abs : (∏ k ∈ S, |x k|) = (∏ k ∈ T, |x k|) * ∏ k ∈ S \ T, |x k| := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTsub]
    rw [hsplit_abs, complexMultiIndexPartialDeriv_binIdx_prod_coord T hh hh' x,
      complexMultiIndexPartialDeriv_binIdx_inv_sum_coord hU (S \ T) hg hg' hD_ne hx]
    have hnum_eq :
        (∏ k ∈ T, |x k|) * ‖∏ k : Fin d, if k ∈ T then h' k (x k) else h k (x k)‖ =
        ∏ k : Fin d, if k ∈ T then |x k| * ‖h' k (x k)‖ else ‖h k (x k)‖ := by
      rw [norm_prod]
      have h1 : (∏ k ∈ T, |x k|) = ∏ k : Fin d, if k ∈ T then |x k| else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1; ext k; simp
      rw [h1, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have hden_eq : (∏ k ∈ S \ T, |x k|) *
        ‖(-1 : ℂ) ^ (S \ T).card * ((S \ T).card.factorial : ℂ) *
          (∏ k ∈ S \ T, g' k (x k)) * (D x ^ ((S \ T).card + 1))⁻¹‖ =
        ((S \ T).card.factorial : ℝ) * (‖D x‖)⁻¹ *
          ∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_prod, norm_inv, norm_pow, pow_succ, mul_inv]
      have hpow : (∏ k ∈ S \ T, (‖D x‖)⁻¹) = (‖D x‖ ^ (S \ T).card)⁻¹ := by
        rw [Finset.prod_const, inv_pow]
      have hcomb : (∏ k ∈ S \ T, |x k|) * (∏ k ∈ S \ T, ‖g' k (x k)‖) *
          (‖D x‖ ^ (S \ T).card)⁻¹ =
          ∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖) := by
        rw [← hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ by ring
      calc (∏ k ∈ S \ T, |x k|) *
              (((S \ T).card.factorial : ℝ) * (∏ k ∈ S \ T, ‖g' k (x k)‖) *
                ((‖D x‖ ^ (S \ T).card)⁻¹ * ‖D x‖⁻¹))
          = ((S \ T).card.factorial : ℝ) * ‖D x‖⁻¹ *
              ((∏ k ∈ S \ T, |x k|) * (∏ k ∈ S \ T, ‖g' k (x k)‖) *
                (‖D x‖ ^ (S \ T).card)⁻¹) := by ring
        _ = _ := by rw [hcomb]
    have hfac : ((S \ T).card.factorial : ℝ) ≤ (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by simpa using Finset.card_le_univ (S \ T))
    have hGprod :
        (∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖)) ≤ ∏ k : Fin d, B k := by
      calc (∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖))
          ≤ ∏ k ∈ S \ T, B k := prod_le_prod_real (S \ T)
              (fun k _ ↦ div_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hD_pos.le)
              (fun k _ ↦ (div_le_iff₀ hD_pos).2 (hG k x hx))
        _ ≤ ∏ k : Fin d, B k := prod_le_prod_of_subset_one_le_real
              (Finset.subset_univ _) (fun k _ ↦ hB k)
    have hnum_le :
        (∏ k : Fin d, if k ∈ T then |x k| * ‖h' k (x k)‖ else ‖h k (x k)‖) *
          ‖D x‖⁻¹ ≤ A := by
      rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
      exact hN T x hx
    calc ((∏ k ∈ T, |x k|) * ∏ k ∈ S \ T, |x k|) *
            (‖∏ k : Fin d, if k ∈ T then h' k (x k) else h k (x k)‖ *
              ‖(-1 : ℂ) ^ (S \ T).card * ((S \ T).card.factorial : ℂ) *
                (∏ k ∈ S \ T, g' k (x k)) * (D x ^ ((S \ T).card + 1))⁻¹‖)
        = ((∏ k ∈ T, |x k|) * ‖∏ k : Fin d, if k ∈ T then h' k (x k) else h k (x k)‖) *
            ((∏ k ∈ S \ T, |x k|) *
              ‖(-1 : ℂ) ^ (S \ T).card * ((S \ T).card.factorial : ℂ) *
                (∏ k ∈ S \ T, g' k (x k)) * (D x ^ ((S \ T).card + 1))⁻¹‖) := by ring
      _ = ((S \ T).card.factorial : ℝ) *
            ((∏ k : Fin d, if k ∈ T then |x k| * ‖h' k (x k)‖ else ‖h k (x k)‖) *
              ‖D x‖⁻¹) *
            (∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖)) := by
          rw [hnum_eq, hden_eq]; ring
      _ ≤ (d.factorial : ℝ) * A * ∏ k : Fin d, B k := by
          have h1 : 0 ≤
              (∏ k : Fin d, if k ∈ T then |x k| * ‖h' k (x k)‖ else ‖h k (x k)‖) *
              ‖D x‖⁻¹ := mul_nonneg (Finset.prod_nonneg fun k _ ↦ by
                split_ifs <;> positivity) (inv_nonneg.2 hD_pos.le)
          have h2 : 0 ≤ ∏ k ∈ S \ T, (|x k| * ‖g' k (x k)‖ / ‖D x‖) :=
            Finset.prod_nonneg fun k _ ↦ by positivity
          have hBprod0 : 0 ≤ ∏ k : Fin d, B k :=
            Finset.prod_nonneg fun k _ ↦ (zero_le_one.trans (hB k))
          exact mul_le_mul (mul_le_mul hfac hnum_le h1 (Nat.cast_nonneg _)) hGprod h2
            (mul_nonneg (Nat.cast_nonneg _) hA)
  calc (∏ k ∈ S, |x k|) * _
      ≤ ∑ T ∈ S.powerset, ((d.factorial : ℝ) * A * ∏ k : Fin d, B k) :=
        hsum_le.trans (Finset.sum_le_sum hterm_le)
    _ = ((2 : ℝ) ^ S.card * (d.factorial : ℝ)) * A * ∏ k : Fin d, B k := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
    _ ≤ ((2 : ℝ) ^ d * (d.factorial : ℝ)) * A * ∏ k : Fin d, B k := by
        have hSc : S.card ≤ d := by simpa using Finset.card_le_univ S
        have h2le : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ d :=
          pow_le_pow_right₀ (by norm_num) hSc
        have hBprod0 : 0 ≤ ∏ k : Fin d, B k :=
          Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hB k)
        have hfac0 : (0 : ℝ) ≤ (d.factorial : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hfac0 hA) hBprod0]

/-- Helper turning a bounded measurable symbol with `binIdx` derivative bounds on
`nonZeroCoordSet d` into `SatisfiesLizorkinSymbolBound d 0 B m`. -/
lemma satisfiesLizorkinSymbolBound_zero_of_binIdx {d : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hmeas : AEStronglyMeasurable m volume)
    (hcd : ContDiffOn ℝ ∞ m (nonZeroCoordSet d))
    (hbdd : ∀ᵐ ξ : EuclideanSpace ℝ (Fin d), ‖m ξ‖ ≤ B)
    (hbin : ∀ S : Finset (Fin d), ∀ ξ ∈ nonZeroCoordSet d,
      (∏ k : Fin d, |ξ k| ^ ((0 : ℝ) + (binIdx S k : ℝ))) *
        ‖complexMultiIndexPartialDeriv (binIdx S) m ξ‖ ≤ B) :
    SatisfiesLizorkinSymbolBound d 0 B m := by
  refine satisfiesLizorkinSymbolBound_iff.2
    ⟨le_rfl, zero_lt_one, hB, ?_, hcd.of_le (by simp), ?_⟩
  · intro φ
    exact (𝓕 φ).integrable.bdd_mul hmeas hbdd
  · intro α hα ξ hξ
    rw [eq_binIdx_of_isBinaryMultiIndex hα]
    exact hbin _ ξ hξ

end BinaryDerivCalculus

end TauCeti.PDE

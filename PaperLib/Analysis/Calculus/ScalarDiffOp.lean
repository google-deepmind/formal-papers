module

public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.Data.Fin.MonomialCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multi-Index Partial Derivatives, Ridge Differentiation, and Scalar Differential Operators

This module develops linearity, $C^k$-regularity, Schwarz symmetry, ridge-function differentiation,
and finite-order linear differential operators for multi-index coordinate partial derivatives:

1. **Linearity and smoothness**: additive, negation, subtraction, and finite-sum linearity of
   `MultiIndex.coordDeriv` and `MultiIndex.iteratedCoordDeriv`, $C^k$ and $C^\infty$ preservation,
   and the single-coordinate identity `MultiIndex.iteratedCoordDeriv_single`.
2. **Schwarz symmetry and multi-index additivity**: commutativity of real coordinate partial
   derivatives on $C^2$ maps (`MultiIndex.coordDeriv_comm`) and composition along added
   multi-indices (`MultiIndex.iteratedCoordDeriv_add_index`).
3. **Ridge-function differentiation**: first-order and arbitrary multi-index partial derivatives of
   affine-composed scalar profiles $y \mapsto \sigma(w \cdot y + b)$
   (`MultiIndex.coordDeriv_comp_affine`, `MultiIndex.iteratedCoordDeriv_comp_affine`).
4. **Euclidean bridge and scalar differential operators**: multi-index derivatives on
   `EuclideanSpace ℝ (Fin d)` (`MultiIndex.euclideanDeriv`), finite-order spatially varying linear
   differential operators (`MultiIndex.ScalarDiffOp`), and their action on ridge functions
   (`MultiIndex.ScalarDiffOp.apply_ridge`), together with concrete base-case checks.

All theorems are proved under standard Lean axioms.

## Main declarations

- `MultiIndex.coordDeriv_add`, `MultiIndex.coordDeriv_neg`, `MultiIndex.coordDeriv_sub`,
  `MultiIndex.contDiff_coordDeriv`, `MultiIndex.contDiff_coordDeriv_infty`.
- `MultiIndex.contDiff_iteratedCoordDeriv`, `MultiIndex.contDiff_iteratedCoordDeriv_infty`,
  `MultiIndex.iteratedCoordDeriv_add`, `MultiIndex.iteratedCoordDeriv_neg`,
  `MultiIndex.iteratedCoordDeriv_sub`, `MultiIndex.iteratedCoordDeriv_sum`,
  `MultiIndex.iteratedCoordDeriv_single`.
- `MultiIndex.coordDeriv_comm`, `MultiIndex.iteratedCoordDeriv_add_index`.
- `MultiIndex.coordDeriv_comp_affine`, `MultiIndex.iteratedCoordDeriv_comp_affine`.
- `MultiIndex.euclideanDeriv`, `MultiIndex.euclideanDeriv_ridge`, `MultiIndex.ScalarDiffOp`,
  `MultiIndex.ScalarDiffOp.order`, `MultiIndex.ScalarDiffOp.apply`,
  `MultiIndex.ScalarDiffOp.apply_ridge`.

## References

* Nicolas Resch, Chen Yuan, Yihan Zhang, *Zero-Rate Thresholds and New Capacity Bounds for
  List-Decoding and List-Recovery*, arXiv:2210.07754 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped ContDiff InnerProductSpace

namespace MultiIndex

noncomputable section

section LinearityAndSmoothness

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {d : ℕ}

/-- Additivity of `MultiIndex.coordDeriv` for differentiable maps. -/
theorem coordDeriv_add {f g : (Fin d → 𝕜) → E} (i : Fin d)
    (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g) :
    coordDeriv 𝕜 i (f + g) = coordDeriv 𝕜 i f + coordDeriv 𝕜 i g := by
  ext x; simp [coordDeriv_apply, Pi.add_def, fderiv_fun_add (hf x) (hg x)]

/-- `MultiIndex.coordDeriv` commutes with negation without regularity hypotheses. -/
@[simp] theorem coordDeriv_neg (i : Fin d) (f : (Fin d → 𝕜) → E) :
    coordDeriv 𝕜 i (-f) = -coordDeriv 𝕜 i f := by
  have hneg : -f = (-1 : 𝕜) • f := by ext x; simp
  rw [hneg, coordDeriv_const_smul]; ext x; simp

/-- Subtraction law for `MultiIndex.coordDeriv` on differentiable maps. -/
theorem coordDeriv_sub {f g : (Fin d → 𝕜) → E} (i : Fin d)
    (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g) :
    coordDeriv 𝕜 i (f - g) = coordDeriv 𝕜 i f - coordDeriv 𝕜 i g := by
  rw [sub_eq_add_neg, coordDeriv_add i hf hg.neg, coordDeriv_neg, ← sub_eq_add_neg]

private lemma contDiff_coordDeriv_of_le {m n : WithTop ℕ∞} {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 n f) (hmn : m + 1 ≤ n) (i : Fin d) :
    ContDiff 𝕜 m (coordDeriv 𝕜 i f) := by
  rw [coordDeriv_def]; exact (hf.fderiv_right hmn).clm_apply contDiff_const

/-- If $f$ is $C^{n+1}$, then each coordinate partial derivative $\partial_i f$ is $C^n$. -/
theorem contDiff_coordDeriv {n : ℕ} {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 (n + 1) f) (i : Fin d) :
    ContDiff 𝕜 n (coordDeriv 𝕜 i f) :=
  contDiff_coordDeriv_of_le hf le_rfl i

/-- If $f$ is $C^\infty$, then each coordinate partial derivative $\partial_i f$ is $C^\infty$. -/
theorem contDiff_coordDeriv_infty {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 ∞ f) (i : Fin d) :
    ContDiff 𝕜 ∞ (coordDeriv 𝕜 i f) :=
  contDiff_coordDeriv_of_le hf (by simp) i

private lemma contDiff_iterate_coordDeriv {n k : ℕ} {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 ((n + k : ℕ) : WithTop ℕ∞) f) (i : Fin d) :
    ContDiff 𝕜 n ((coordDeriv 𝕜 i)^[k] f) := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv (ih (n := n + 1) (by rwa [show n + 1 + k = n + (k + 1) by omega])) i

private lemma contDiff_foldr_coordDeriv {n : ℕ} {f : (Fin d → 𝕜) → E}
    (α : MultiIndex d) (l : List (Fin d))
    (hf : ContDiff 𝕜 ((n + (l.map α).sum : ℕ) : WithTop ℕ∞) f) :
    ContDiff 𝕜 n (l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) f) := by
  induction l generalizing n with
  | nil => simpa using hf
  | cons i t ih =>
    rw [List.foldr_cons]
    refine contDiff_iterate_coordDeriv (ih (n := n + α i) ?_) i
    have hEq : n + α i + (t.map α).sum = n + ((i :: t).map α).sum := by simp [Nat.add_assoc]
    rwa [hEq]

private lemma list_finRange_map_sum (α : MultiIndex d) :
    ((List.finRange d).map α).sum = α.degree := by
  rw [degree_def, Fin.sum_univ_def]

/-- If $f$ is $C^{n + |\alpha|}$, then $\partial^\alpha f$ is $C^n$. -/
theorem contDiff_iteratedCoordDeriv {n : ℕ} {f : (Fin d → 𝕜) → E} {α : MultiIndex d}
    (hf : ContDiff 𝕜 ((n + α.degree : ℕ) : WithTop ℕ∞) f) :
    ContDiff 𝕜 n (iteratedCoordDeriv 𝕜 α f) := by
  rw [iteratedCoordDeriv_def]
  exact contDiff_foldr_coordDeriv α (List.finRange d) (by rwa [list_finRange_map_sum α])

/-- If $f$ is $C^\infty$, then $\partial^\alpha f$ is $C^\infty$. -/
theorem contDiff_iteratedCoordDeriv_infty {f : (Fin d → 𝕜) → E}
    (hf : ContDiff 𝕜 ∞ f) (α : MultiIndex d) :
    ContDiff 𝕜 ∞ (iteratedCoordDeriv 𝕜 α f) := by
  have hiter : ∀ (i : Fin d) (k : ℕ) {g : (Fin d → 𝕜) → E},
      ContDiff 𝕜 ∞ g → ContDiff 𝕜 ∞ ((coordDeriv 𝕜 i)^[k] g) := by
    intro i k
    induction k with
    | zero => exact fun hg ↦ hg
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply']
      exact contDiff_coordDeriv_infty (ih hg) i
  rw [iteratedCoordDeriv_def]
  suffices ∀ l : List (Fin d),
      ContDiff 𝕜 ∞ (l.foldr (fun i g ↦ (coordDeriv 𝕜 i)^[α i] g) f) from this _
  intro l; induction l with
  | nil => exact hf
  | cons i t ih => rw [List.foldr_cons]; exact hiter i (α i) ih

private lemma iterate_coordDeriv_add {f g : (Fin d → 𝕜) → E} (i : Fin d) (k : ℕ)
    (hf : ContDiff 𝕜 (k : ℕ) f) (hg : ContDiff 𝕜 (k : ℕ) g) :
    (coordDeriv 𝕜 i)^[k] (f + g) = (coordDeriv 𝕜 i)^[k] f + (coordDeriv 𝕜 i)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    have hfd : Differentiable 𝕜 ((coordDeriv 𝕜 i)^[k] f) :=
      (contDiff_iterate_coordDeriv (n := 1) (k := k) (by rwa [h1k]) i).differentiable (by simp)
    have hgd : Differentiable 𝕜 ((coordDeriv 𝕜 i)^[k] g) :=
      (contDiff_iterate_coordDeriv (n := 1) (k := k) (by rwa [h1k]) i).differentiable (by simp)
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ k))
      (hg.of_le (by exact_mod_cast Nat.le_succ k)), coordDeriv_add i hfd hgd]

private lemma foldr_coordDeriv_add {f g : (Fin d → 𝕜) → E} (α : MultiIndex d) (l : List (Fin d))
    (hf : ContDiff 𝕜 ((l.map α).sum : ℕ) f) (hg : ContDiff 𝕜 ((l.map α).sum : ℕ) g) :
    l.foldr (fun i h ↦ (coordDeriv 𝕜 i)^[α i] h) (f + g) =
      l.foldr (fun i h ↦ (coordDeriv 𝕜 i)^[α i] h) f +
        l.foldr (fun i h ↦ (coordDeriv 𝕜 i)^[α i] h) g := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons]
    have hle : (t.map α).sum ≤ ((i :: t).map α).sum := by simp
    have hEq : α i + (t.map α).sum = ((i :: t).map α).sum := by simp
    have hfi : ContDiff 𝕜 (α i : ℕ) (t.foldr (fun j h ↦ (coordDeriv 𝕜 j)^[α j] h) f) :=
      contDiff_foldr_coordDeriv α t (by rwa [hEq])
    have hgi : ContDiff 𝕜 (α i : ℕ) (t.foldr (fun j h ↦ (coordDeriv 𝕜 j)^[α j] h) g) :=
      contDiff_foldr_coordDeriv α t (by rwa [hEq])
    rw [ih (hf.of_le (by exact_mod_cast hle)) (hg.of_le (by exact_mod_cast hle)),
      iterate_coordDeriv_add i (α i) hfi hgi]

/-- Additivity of `MultiIndex.iteratedCoordDeriv` for $C^{|\alpha|}$ maps. -/
theorem iteratedCoordDeriv_add {f g : (Fin d → 𝕜) → E} (α : MultiIndex d)
    (hf : ContDiff 𝕜 (α.degree : ℕ) f) (hg : ContDiff 𝕜 (α.degree : ℕ) g) :
    iteratedCoordDeriv 𝕜 α (f + g) = iteratedCoordDeriv 𝕜 α f + iteratedCoordDeriv 𝕜 α g := by
  rw [iteratedCoordDeriv_def, iteratedCoordDeriv_def, iteratedCoordDeriv_def]
  exact foldr_coordDeriv_add α (List.finRange d)
    (by rwa [list_finRange_map_sum α]) (by rwa [list_finRange_map_sum α])

/-- `MultiIndex.iteratedCoordDeriv` commutes with negation without regularity hypotheses. -/
@[simp] theorem iteratedCoordDeriv_neg (α : MultiIndex d) (f : (Fin d → 𝕜) → E) :
    iteratedCoordDeriv 𝕜 α (-f) = -iteratedCoordDeriv 𝕜 α f := by
  have hneg : -f = (-1 : 𝕜) • f := by ext x; simp
  rw [hneg, iteratedCoordDeriv_const_smul]; ext x; simp

/-- Subtraction law for `MultiIndex.iteratedCoordDeriv` on $C^{|\alpha|}$ maps. -/
theorem iteratedCoordDeriv_sub {f g : (Fin d → 𝕜) → E} (α : MultiIndex d)
    (hf : ContDiff 𝕜 (α.degree : ℕ) f) (hg : ContDiff 𝕜 (α.degree : ℕ) g) :
    iteratedCoordDeriv 𝕜 α (f - g) = iteratedCoordDeriv 𝕜 α f - iteratedCoordDeriv 𝕜 α g := by
  have hgn : ContDiff 𝕜 (α.degree : ℕ) (-g) := hg.neg
  rw [sub_eq_add_neg, iteratedCoordDeriv_add α hf hgn, iteratedCoordDeriv_neg, ← sub_eq_add_neg]

/-- Linearity of `MultiIndex.iteratedCoordDeriv` across finite sums of $C^{|\alpha|}$ maps. -/
theorem iteratedCoordDeriv_sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → 𝕜) → E}
    (α : MultiIndex d) (hF : ∀ a ∈ s, ContDiff 𝕜 (α.degree : ℕ) (F a)) :
    iteratedCoordDeriv 𝕜 α (fun x ↦ ∑ a ∈ s, F a x) =
      fun x ↦ ∑ a ∈ s, iteratedCoordDeriv 𝕜 α (F a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact iteratedCoordDeriv_zero_fun (𝕜 := 𝕜) (E := E) α
  | insert a s ha ih =>
    have hFs : ∀ b ∈ s, ContDiff 𝕜 (α.degree : ℕ) (F b) := fun b hb ↦ hF b (mem_insert_of_mem hb)
    have hfun : (fun x ↦ ∑ b ∈ insert a s, F b x) = F a + (fun x ↦ ∑ b ∈ s, F b x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, iteratedCoordDeriv_add α (hF a (mem_insert_self a s))
      (ContDiff.sum fun b hb ↦ hFs b hb), ih hFs]
    ext x; simp [Finset.sum_insert ha]

private lemma foldr_coordDeriv_single_of_not_mem (i : Fin d) (k : ℕ)
    (l : List (Fin d)) (hi : i ∉ l) (f : (Fin d → 𝕜) → E) :
    l.foldr (fun j g ↦ (coordDeriv 𝕜 j)^[(Pi.single i k : MultiIndex d) j] g) f = f := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    have hne : j ≠ i := fun h ↦ hi (h ▸ List.mem_cons_self)
    rw [List.foldr_cons, ih fun h ↦ hi (List.mem_cons_of_mem j h), Pi.single_eq_of_ne hne]
    rfl

private lemma foldr_coordDeriv_single_of_mem (i : Fin d) (k : ℕ)
    (l : List (Fin d)) (hl : l.Nodup) (hi : i ∈ l) (f : (Fin d → 𝕜) → E) :
    l.foldr (fun j g ↦ (coordDeriv 𝕜 j)^[(Pi.single i k : MultiIndex d) j] g) f =
      (coordDeriv 𝕜 i)^[k] f := by
  induction l with
  | nil => cases hi
  | cons j t ih =>
    rw [List.foldr_cons]; rw [List.nodup_cons] at hl
    by_cases hji : j = i
    · subst hji; rw [foldr_coordDeriv_single_of_not_mem j k t hl.1 f, Pi.single_eq_same]
    · rw [ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hji)), Pi.single_eq_of_ne hji]; rfl

/-- For a single-coordinate multi-index `Pi.single i k`, `MultiIndex.iteratedCoordDeriv` reduces
to the $k$-fold iterate of `MultiIndex.coordDeriv`. -/
theorem iteratedCoordDeriv_single (i : Fin d) (k : ℕ) (f : (Fin d → 𝕜) → E) :
    iteratedCoordDeriv 𝕜 (Pi.single i k) f = (coordDeriv 𝕜 i)^[k] f := by
  rw [iteratedCoordDeriv_def]
  exact foldr_coordDeriv_single_of_mem i k (List.finRange d) (List.nodup_finRange d)
    (List.mem_finRange i) f

end LinearityAndSmoothness

section SchwarzSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

private lemma coordDeriv_coordDeriv_apply {f : (Fin d → ℝ) → E} (hf : ContDiff ℝ 2 f)
    (i j : Fin d) (x : Fin d → ℝ) :
    coordDeriv ℝ i (coordDeriv ℝ j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x
  let ev : ((Fin d → ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (Pi.single j 1)
  have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfd.hasFDerivAt
  have hEq : coordDeriv ℝ j f = fun y ↦ ev (fderiv ℝ f y) := by
    ext y; simp [coordDeriv_apply, ev]
  rw [coordDeriv_apply, hEq, hcomp.fderiv]; rfl

/-- Schwarz symmetry: coordinate partial derivatives commute on $C^2$ maps over $\mathbb{R}$. -/
theorem coordDeriv_comm {f : (Fin d → ℝ) → E} (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    coordDeriv ℝ i (coordDeriv ℝ j f) = coordDeriv ℝ j (coordDeriv ℝ i f) := by
  ext x
  rw [coordDeriv_coordDeriv_apply hf i j x, coordDeriv_coordDeriv_apply hf j i x]
  exact (hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])).eq (Pi.single i 1) (Pi.single j 1)

private lemma coordDeriv_iterate_comm {f : (Fin d → ℝ) → E} (i j : Fin d) (k : ℕ)
    (hf : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f) :
    coordDeriv ℝ i ((coordDeriv ℝ j)^[k] f) = (coordDeriv ℝ j)^[k] (coordDeriv ℝ i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfk : ContDiff ℝ 2 ((coordDeriv ℝ j)^[k] f) :=
      contDiff_iterate_coordDeriv (n := 2) (k := k) (by rwa [show 2 + k = k + 1 + 1 by omega]) j
    rw [coordDeriv_comm hfk i j, ih (hf.of_le (by exact_mod_cast Nat.le_succ (k + 1)))]

private lemma iterate_coordDeriv_comm {f : (Fin d → ℝ) → E} (i j : Fin d) (k m : ℕ)
    (hf : ContDiff ℝ ((k + m : ℕ) : WithTop ℕ∞) f) :
    (coordDeriv ℝ i)^[k] ((coordDeriv ℝ j)^[m] f) =
      (coordDeriv ℝ j)^[m] ((coordDeriv ℝ i)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfk : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ((coordDeriv ℝ i)^[k] f) :=
      contDiff_iterate_coordDeriv (n := m + 1) (k := k)
        (by rwa [show m + 1 + k = k + 1 + m by omega]) i
    rw [ih (hf.of_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_succ k) m)),
      coordDeriv_iterate_comm i j m hfk]

private lemma iterate_coordDeriv_foldr_comm {f : (Fin d → ℝ) → E} (α : MultiIndex d)
    (l : List (Fin d)) (i : Fin d) (m : ℕ)
    (hf : ContDiff ℝ ((m + (l.map α).sum : ℕ) : WithTop ℕ∞) f) :
    (coordDeriv ℝ i)^[m] (l.foldr (fun j g ↦ (coordDeriv ℝ j)^[α j] g) f) =
      l.foldr (fun j g ↦ (coordDeriv ℝ j)^[α j] g) ((coordDeriv ℝ i)^[m] f) := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    rw [List.foldr_cons, List.foldr_cons]
    have hEq : m + α j + (t.map α).sum = m + ((j :: t).map α).sum := by simp [Nat.add_assoc]
    have hle : m + (t.map α).sum ≤ m + ((j :: t).map α).sum := by simp
    rw [iterate_coordDeriv_comm i j m (α j) (contDiff_foldr_coordDeriv α t (by rwa [hEq])),
      ih (hf.of_le (by exact_mod_cast hle))]

private lemma foldr_coordDeriv_add_index {f : (Fin d → ℝ) → E} (α β : MultiIndex d)
    (l : List (Fin d))
    (hf : ContDiff ℝ (((l.map α).sum + (l.map β).sum : ℕ) : WithTop ℕ∞) f) :
    l.foldr (fun i g ↦ (coordDeriv ℝ i)^[(α + β) i] g) f =
      l.foldr (fun i g ↦ (coordDeriv ℝ i)^[α i] g)
        (l.foldr (fun i g ↦ (coordDeriv ℝ i)^[β i] g) f) := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons]
    have hle : (t.map α).sum + (t.map β).sum ≤
        ((i :: t).map α).sum + ((i :: t).map β).sum := by simp; omega
    rw [ih (hf.of_le (by exact_mod_cast hle)), Pi.add_apply, Function.iterate_add_apply]
    congr 1
    have hle' : β i + (t.map α).sum + (t.map β).sum ≤
        ((i :: t).map α).sum + ((i :: t).map β).sum := by simp; omega
    exact iterate_coordDeriv_foldr_comm α t i (β i)
      (contDiff_foldr_coordDeriv β t (hf.of_le (by exact_mod_cast hle')))

/-- Composition law $\partial^{\alpha + \beta} f = \partial^\alpha (\partial^\beta f)$ for
$C^{|\alpha| + |\beta|}$ maps over $\mathbb{R}$. -/
theorem iteratedCoordDeriv_add_index {f : (Fin d → ℝ) → E} {α β : MultiIndex d}
    (hf : ContDiff ℝ ((α.degree + β.degree : ℕ) : WithTop ℕ∞) f) :
    iteratedCoordDeriv ℝ (α + β) f = iteratedCoordDeriv ℝ α (iteratedCoordDeriv ℝ β f) := by
  rw [iteratedCoordDeriv_def, iteratedCoordDeriv_def, iteratedCoordDeriv_def]
  exact foldr_coordDeriv_add_index α β (List.finRange d)
    (by rwa [list_finRange_map_sum α, list_finRange_map_sum β])

end SchwarzSymmetry

section RidgeDifferentiation

private lemma hasFDerivAt_dotProduct_add {d : ℕ} (w x : Fin d → ℝ) (b : ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ w ⬝ᵥ y + b)
      (∑ j : Fin d, w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) x := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin d, w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
  have hfun : (fun y : Fin d → ℝ ↦ w ⬝ᵥ y + b) = fun y ↦ L y + b := by
    ext y; simp [L, dotProduct, smul_eq_mul]
  rw [hfun]; exact L.hasFDerivAt.add_const b

/-- First-order coordinate partial derivative of a ridge function $y \mapsto \sigma(w \cdot y + b)$.
-/
theorem coordDeriv_comp_affine {d : ℕ} {σ : ℝ → ℝ} (w x : Fin d → ℝ) (b : ℝ) (i : Fin d)
    (hσ : DifferentiableAt ℝ σ (w ⬝ᵥ x + b)) :
    coordDeriv ℝ i (fun y : Fin d → ℝ ↦ σ (w ⬝ᵥ y + b)) x =
      w i * deriv σ (w ⬝ᵥ x + b) := by
  have hcomp := hσ.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_dotProduct_add w x b)
  rw [coordDeriv_apply]
  change fderiv ℝ (σ ∘ fun y : Fin d → ℝ ↦ w ⬝ᵥ y + b) x (Pi.single i 1) = _
  rw [hcomp.fderiv]; simp [Pi.single_apply, smul_eq_mul, mul_comm]

private lemma contDiff_iteratedDeriv_nat {σ : ℝ → ℝ} {m k : ℕ}
    (hσ : ContDiff ℝ ((m + k : ℕ) : WithTop ℕ∞) σ) :
    ContDiff ℝ m (iteratedDeriv k σ) := by
  have hfun : iteratedDeriv k σ = fun x ↦
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)
        (iteratedFDeriv ℝ k σ x) := by ext x; exact iteratedDeriv_eq_iteratedFDeriv
  rw [hfun]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ (fun _ ↦ 1)).contDiff.comp
    (hσ.iteratedFDeriv_right (by exact_mod_cast le_rfl))

private lemma iteratedDeriv_add_order (k m : ℕ) (σ : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv m σ) = iteratedDeriv (k + m) σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma iterate_coordDeriv_const_mul {d : ℕ} (c : ℝ) (i : Fin d) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    (coordDeriv ℝ i)^[k] (fun x ↦ c * f x) = fun x ↦ c * (coordDeriv ℝ i)^[k] f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, coordDeriv_const_mul]

private lemma iterate_coordDeriv_comp_affine {d : ℕ} {σ : ℝ → ℝ} (w : Fin d → ℝ) (b : ℝ)
    (i : Fin d) (k : ℕ) (hσ : ContDiff ℝ (k : ℕ) σ) :
    (coordDeriv ℝ i)^[k] (fun y : Fin d → ℝ ↦ σ (w ⬝ᵥ y + b)) =
      fun y : Fin d → ℝ ↦ (w i) ^ k * iteratedDeriv k σ (w ⬝ᵥ y + b) := by
  induction k with
  | zero => ext y; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (hσ.of_le (by exact_mod_cast Nat.le_succ k)),
      coordDeriv_const_mul]
    ext y
    have hdiff := (contDiff_iteratedDeriv_nat (m := 1) (k := k)
      (by rwa [Nat.add_comm 1 k])).differentiable (by simp)
    rw [coordDeriv_comp_affine w y b i (hdiff _), ← iteratedDeriv_succ, pow_succ]; ring

private lemma foldr_coordDeriv_comp_affine {d : ℕ} {σ : ℝ → ℝ} (w : Fin d → ℝ) (b : ℝ)
    (α : MultiIndex d) (l : List (Fin d)) (hσ : ContDiff ℝ ((l.map α).sum : ℕ) σ) :
    l.foldr (fun i g ↦ (coordDeriv ℝ i)^[α i] g) (fun y : Fin d → ℝ ↦ σ (w ⬝ᵥ y + b)) =
      fun y : Fin d → ℝ ↦ (l.map fun i ↦ (w i) ^ α i).prod *
        iteratedDeriv (l.map α).sum σ (w ⬝ᵥ y + b) := by
  induction l with
  | nil => ext y; simp
  | cons i t ih =>
    rw [List.foldr_cons]
    have hle : (t.map α).sum ≤ ((i :: t).map α).sum := by simp
    have hEq : α i + (t.map α).sum = ((i :: t).map α).sum := by simp
    rw [ih (hσ.of_le (by exact_mod_cast hle)), iterate_coordDeriv_const_mul,
      iterate_coordDeriv_comp_affine w b i (α i) (contDiff_iteratedDeriv_nat (by rwa [hEq]))]
    ext y
    simp only [List.map_cons, List.prod_cons, List.sum_cons, iteratedDeriv_add_order]; ring

/-- Multi-index partial derivative of a ridge function $y \mapsto \sigma(w \cdot y + b)$:
$\partial^\alpha [\sigma(w \cdot (\cdot) + b)](x) = w^\alpha \sigma^{(|\alpha|)}(w \cdot x + b)$.
-/
theorem iteratedCoordDeriv_comp_affine {d : ℕ} {σ : ℝ → ℝ} (w : Fin d → ℝ) (b : ℝ)
    (α : MultiIndex d) (hσ : ContDiff ℝ (α.degree : ℕ) σ) (x : Fin d → ℝ) :
    iteratedCoordDeriv ℝ α (fun y : Fin d → ℝ ↦ σ (w ⬝ᵥ y + b)) x =
      MultiIndex.monomial w α * iteratedDeriv α.degree σ (w ⬝ᵥ x + b) := by
  rw [iteratedCoordDeriv_def]
  have h := foldr_coordDeriv_comp_affine w b α (List.finRange d)
    (by rwa [list_finRange_map_sum α])
  have hprod : ((List.finRange d).map fun i ↦ (w i) ^ α i).prod = MultiIndex.monomial w α := by
    rw [monomial_def, Fin.prod_univ_def]
  simpa [list_finRange_map_sum α, hprod] using congrFun h x

end RidgeDifferentiation

section EuclideanAndDiffOp

/-- Multi-index partial derivative on `EuclideanSpace ℝ (Fin d)` defined via the coordinate
identification `WithLp.toLp 2` and `WithLp.ofLp`. -/
def euclideanDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : E :=
  iteratedCoordDeriv ℝ α (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp

section EuclideanDerivAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Defining formula for `MultiIndex.euclideanDeriv`. -/
theorem euclideanDeriv_def (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → E) :
    euclideanDeriv α f = fun x ↦
      iteratedCoordDeriv ℝ α (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp := by rfl

/-- Pointwise evaluation formula for `MultiIndex.euclideanDeriv`. -/
@[simp] theorem euclideanDeriv_apply (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDeriv α f x =
      iteratedCoordDeriv ℝ α (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp := by rfl

/-- At the zero multi-index, `MultiIndex.euclideanDeriv` is the identity operator. -/
@[simp] theorem euclideanDeriv_zero (f : EuclideanSpace ℝ (Fin d) → E) :
    euclideanDeriv (0 : MultiIndex d) f = f := by
  ext x; simp [euclideanDeriv_apply]

/-- Every multi-index derivative of the zero map on `EuclideanSpace ℝ (Fin d)` vanishes. -/
@[simp] theorem euclideanDeriv_zero_fun (α : MultiIndex d) :
    euclideanDeriv α (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by
  ext x
  have h0 : (fun y : Fin d → ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → E) (WithLp.toLp 2 y)) = 0 := rfl
  rw [euclideanDeriv_apply, h0, iteratedCoordDeriv_zero_fun]; rfl

/-- `MultiIndex.euclideanDeriv` commutes with scalar multiplication by constants. -/
@[simp] theorem euclideanDeriv_const_smul (c : ℝ) (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    euclideanDeriv α (c • f) = c • euclideanDeriv α f := by
  ext x
  have hs : (fun y : Fin d → ℝ ↦ (c • f) (WithLp.toLp 2 y)) =
      c • fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y) := rfl
  rw [euclideanDeriv_apply, hs, iteratedCoordDeriv_const_smul]; rfl

private lemma contDiff_comp_toLp {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun y : Fin d → ℝ ↦ f (WithLp.toLp 2 y)) :=
  hf.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff

/-- Additivity of `MultiIndex.euclideanDeriv` for $C^{|\alpha|}$ maps. -/
theorem euclideanDeriv_add {f g : EuclideanSpace ℝ (Fin d) → E} (α : MultiIndex d)
    (hf : ContDiff ℝ (α.degree : ℕ) f) (hg : ContDiff ℝ (α.degree : ℕ) g) :
    euclideanDeriv α (f + g) = euclideanDeriv α f + euclideanDeriv α g := by
  ext x
  have ha : (fun y : Fin d → ℝ ↦ (f + g) (WithLp.toLp 2 y)) =
      (fun y ↦ f (WithLp.toLp 2 y)) + (fun y ↦ g (WithLp.toLp 2 y)) := rfl
  rw [euclideanDeriv_apply, ha,
    iteratedCoordDeriv_add α (contDiff_comp_toLp hf) (contDiff_comp_toLp hg)]; rfl

/-- Linearity of `MultiIndex.euclideanDeriv` across finite sums of $C^{|\alpha|}$ maps. -/
theorem euclideanDeriv_sum {ι : Type*} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin d) → E}
    (α : MultiIndex d) (hF : ∀ a ∈ s, ContDiff ℝ (α.degree : ℕ) (F a)) :
    euclideanDeriv α (fun x ↦ ∑ a ∈ s, F a x) =
      fun x ↦ ∑ a ∈ s, euclideanDeriv α (F a) x := by
  ext x
  exact congrFun (iteratedCoordDeriv_sum (𝕜 := ℝ) s
    (F := fun a y ↦ F a (WithLp.toLp 2 y)) α (fun a ha ↦ contDiff_comp_toLp (hF a ha))) x.ofLp

/-- Multi-index partial derivative of a Euclidean ridge function $x \mapsto \sigma(\langle w, x
\rangle + b)$. -/
theorem euclideanDeriv_ridge {d : ℕ} {σ : ℝ → ℝ} (α : MultiIndex d)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (hσ : ContDiff ℝ (α.degree : ℕ) σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDeriv α (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      MultiIndex.monomial w.ofLp α * iteratedDeriv α.degree σ (⟪w, x⟫_ℝ + b) := by
  have hinner : ∀ y : Fin d → ℝ, ⟪w, WithLp.toLp 2 y⟫_ℝ = w.ofLp ⬝ᵥ y := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have hinner_x : ⟪w, x⟫_ℝ = w.ofLp ⬝ᵥ x.ofLp := by simpa using hinner x.ofLp
  rw [euclideanDeriv_apply, hinner_x]; simp only [hinner]
  exact iteratedCoordDeriv_comp_affine w.ofLp b α hσ x.ofLp

end EuclideanDerivAPI

/-- Finite-order scalar linear partial differential operator with spatially varying coefficients on
`EuclideanSpace ℝ (Fin d)`. -/
structure ScalarDiffOp (d : ℕ) where
  /-- Finite support of multi-indices appearing in the operator. -/
  support : Finset (MultiIndex d)
  /-- Coefficient function associated with each multi-index. -/
  coeff : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ

namespace ScalarDiffOp

variable {d : ℕ}

/-- Differential order of a finite-order scalar linear differential operator, defined as the
supremum of multi-index degrees over its support. -/
def order (L : ScalarDiffOp d) : ℕ := L.support.sup MultiIndex.degree

/-- Defining formula for `MultiIndex.ScalarDiffOp.order`. -/
theorem order_def (L : ScalarDiffOp d) : L.order = L.support.sup MultiIndex.degree := by rfl

/-- Every multi-index in the support of `L` has degree at most `L.order`. -/
theorem degree_le_order {L : ScalarDiffOp d} {α : MultiIndex d} (hα : α ∈ L.support) :
    α.degree ≤ L.order :=
  Finset.le_sup (f := MultiIndex.degree) hα

/-- Application of a scalar linear differential operator `L` to a function `v` at `x`. -/
def apply (L : ScalarDiffOp d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ L.support, L.coeff α x * euclideanDeriv α v x

/-- Defining formula for `MultiIndex.ScalarDiffOp.apply`. -/
@[simp] theorem apply_def (L : ScalarDiffOp d) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    L.apply v x = ∑ α ∈ L.support, L.coeff α x * euclideanDeriv α v x := by rfl

/-- Applying `L` to the zero function yields the zero function. -/
@[simp] theorem apply_zero_fun (L : ScalarDiffOp d) : L.apply 0 = 0 := by
  ext x; rw [apply_def]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [euclideanDeriv_zero_fun, Pi.zero_apply, mul_zero]

/-- `MultiIndex.ScalarDiffOp.apply` commutes with scalar multiplication by constants. -/
@[simp] theorem apply_const_smul (L : ScalarDiffOp d) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    L.apply (c • v) = c • L.apply v := by
  ext x
  simp only [apply_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [euclideanDeriv_const_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `MultiIndex.ScalarDiffOp.apply` on $C^{\mathrm{order}(L)}$ functions. -/
theorem apply_add (L : ScalarDiffOp d) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (L.order : ℕ) u) (hv : ContDiff ℝ (L.order : ℕ) v) :
    L.apply (u + v) = L.apply u + L.apply v := by
  ext x
  simp only [apply_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : (α.degree : WithTop ℕ∞) ≤ (L.order : ℕ) := Nat.cast_le.mpr (L.degree_le_order hα)
  rw [euclideanDeriv_add α (hu.of_le hle) (hv.of_le hle), Pi.add_apply, mul_add]

/-- Linearity of `MultiIndex.ScalarDiffOp.apply` across finite sums of $C^{\mathrm{order}(L)}$
functions. -/
theorem apply_sum {ι : Type*} (L : ScalarDiffOp d) (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ a ∈ s, ContDiff ℝ (L.order : ℕ) (F a)) :
    L.apply (fun x ↦ ∑ a ∈ s, F a x) = fun x ↦ ∑ a ∈ s, L.apply (F a) x := by
  ext x; simp only [apply_def]
  calc
    ∑ α ∈ L.support, L.coeff α x * euclideanDeriv α (fun y ↦ ∑ a ∈ s, F a y) x
        = ∑ α ∈ L.support, L.coeff α x * ∑ a ∈ s, euclideanDeriv α (F a) x :=
          Finset.sum_congr rfl fun α hα ↦ by
            have hle : (α.degree : WithTop ℕ∞) ≤ (L.order : ℕ) :=
              Nat.cast_le.mpr (L.degree_le_order hα)
            rw [euclideanDeriv_sum s α (fun a ha ↦ (hF a ha).of_le hle)]
    _ = ∑ α ∈ L.support, ∑ a ∈ s, L.coeff α x * euclideanDeriv α (F a) x :=
          Finset.sum_congr rfl fun α _ ↦ Finset.mul_sum _ _ _
    _ = ∑ a ∈ s, ∑ α ∈ L.support, L.coeff α x * euclideanDeriv α (F a) x := Finset.sum_comm

/-- Action of a finite-order scalar linear differential operator `L` on a ridge function
$y \mapsto \sigma(\langle w, y \rangle + b)$. -/
theorem apply_ridge (L : ScalarDiffOp d) {σ : ℝ → ℝ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (hσ : ContDiff ℝ (L.order : ℕ) σ) (x : EuclideanSpace ℝ (Fin d)) :
    L.apply (fun y ↦ σ (⟪w, y⟫_ℝ + b)) x =
      ∑ α ∈ L.support, L.coeff α x * MultiIndex.monomial w.ofLp α *
        iteratedDeriv α.degree σ (⟪w, x⟫_ℝ + b) := by
  rw [apply_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : (α.degree : WithTop ℕ∞) ≤ (L.order : ℕ) := Nat.cast_le.mpr (L.degree_le_order hα)
  rw [euclideanDeriv_ridge α w b (hσ.of_le hle) x, mul_assoc]

end ScalarDiffOp

end EuclideanAndDiffOp

section BaseCases

/-- Concrete 1D ridge-function differentiation check for $\sigma(t) = e^t$ and $\alpha = (2)$. -/
theorem euclideanDeriv_ridge_exp_fin_one :
    euclideanDeriv (![2] : MultiIndex 1)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (⟪WithLp.toLp 2 ![3], x⟫_ℝ + 1))
      (WithLp.toLp 2 ![0]) = 9 * Real.exp 1 := by
  rw [euclideanDeriv_ridge (![2] : MultiIndex 1) (WithLp.toLp 2 ![3]) 1
    (Real.contDiff_exp.of_le le_top) (WithLp.toLp 2 ![0])]
  have hdeg : MultiIndex.degree (![2] : MultiIndex 1) = 2 := by simp [degree_def]
  have hmon : MultiIndex.monomial (WithLp.toLp 2 (![3] : Fin 1 → ℝ)).ofLp
      (![2] : MultiIndex 1) = 9 := by simp [monomial_def]; norm_num
  have hinner : ⟪(WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 ![0]⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
  rw [hdeg, hmon, hinner, zero_add]; simp [iteratedDeriv_succ]

/-- Concrete 2D ridge-function differentiation check for $\sigma(t) = t^3$ and $\alpha = (1, 2)$. -/
theorem euclideanDeriv_ridge_cube_fin_two :
    euclideanDeriv (![1, 2] : MultiIndex 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟪WithLp.toLp 2 ![2, 5], x⟫_ℝ + 1) ^ 3)
      (WithLp.toLp 2 ![0, 0]) = 300 := by
  have hpow : ContDiff ℝ ((MultiIndex.degree (![1, 2] : MultiIndex 2) : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ t ^ 3) := (contDiff_id.pow 3).of_le le_top
  rw [euclideanDeriv_ridge (σ := fun t : ℝ ↦ t ^ 3) (![1, 2] : MultiIndex 2)
    (WithLp.toLp 2 ![2, 5]) 1 hpow (WithLp.toLp 2 ![0, 0])]
  have hdeg : MultiIndex.degree (![1, 2] : MultiIndex 2) = 3 := by
    simp [degree_def, Fin.sum_univ_two]
  have hmon : MultiIndex.monomial (WithLp.toLp 2 (![2, 5] : Fin 2 → ℝ)).ofLp
      (![1, 2] : MultiIndex 2) = 50 := by
    simp [monomial_def, Fin.prod_univ_two]; norm_num
  have hinner : ⟪(WithLp.toLp 2 ![2, 5] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![0, 0]⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
  have hcube : iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) 1 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have h1 : deriv (fun t : ℝ ↦ t ^ 3) = fun t ↦ 3 * t ^ 2 := by ext t; simp
    have h2 : deriv (fun t : ℝ ↦ 3 * t ^ 2) = fun t ↦ 6 * t := by
      ext t; rw [((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).deriv]; norm_num; ring
    have h3 : deriv (fun t : ℝ ↦ 6 * t) = fun _ ↦ (6 : ℝ) := by ext t; simp
    rw [h1, h2, h3]
  rw [hdeg, hmon, hinner, zero_add, hcube]; norm_num

/-- Concrete 2D Laplacian operator acting on an exponential ridge function. -/
theorem ScalarDiffOp.apply_ridge_laplacian_fin_two
    (w x : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    let e0 : MultiIndex 2 := ![2, 0]
    let e1 : MultiIndex 2 := ![0, 2]
    let lap : ScalarDiffOp 2 := ⟨{e0, e1}, fun _ _ ↦ 1⟩
    lap.apply (fun y ↦ Real.exp (⟪w, y⟫_ℝ + b)) x =
      ((w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2) * Real.exp (⟪w, x⟫_ℝ + b) := by
  intro e0 e1 lap
  rw [ScalarDiffOp.apply_ridge lap w b (Real.contDiff_exp.of_le le_top) x]
  have hne : e0 ≠ e1 := fun h ↦ by have h0 := congrFun h 0; simp [e0, e1] at h0
  have hdeg0 : e0.degree = 2 := by simp [e0, degree_def, Fin.sum_univ_two]
  have hdeg1 : e1.degree = 2 := by simp [e1, degree_def, Fin.sum_univ_two]
  have hmon0 : MultiIndex.monomial w.ofLp e0 = (w.ofLp 0) ^ 2 := by
    simp [e0, monomial_def, Fin.prod_univ_two]
  have hmon1 : MultiIndex.monomial w.ofLp e1 = (w.ofLp 1) ^ 2 := by
    simp [e1, monomial_def, Fin.prod_univ_two]
  have hexp : iteratedDeriv 2 Real.exp (⟪w, x⟫_ℝ + b) = Real.exp (⟪w, x⟫_ℝ + b) := by
    simp [iteratedDeriv_succ]
  simp only [lap, Finset.sum_pair hne, one_mul, hdeg0, hdeg1, hmon0, hmon1, hexp]; ring

end BaseCases

end

end MultiIndex

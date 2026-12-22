/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Basic
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Iterated Coordinate Derivatives and Algebraic Symbol Factorization

Function-level iterated coordinate derivatives `PaperLib.OperatorBV.iterCoordDerivList` along
orthonormal basis indices and the Hilbert Nullstellensatz algebraic factorization theorem for
$\mathbb{C}$-elliptic first-order constant-coefficient symbols, together with a zero-symbol
sharpness counterexample. All results use standard Lean axioms.

## Main definitions

* `PaperLib.OperatorBV.iterCoordDerivList`

## Main results

* `PaperLib.OperatorBV.contDiffOn_iterCoordDerivList`,
  `PaperLib.OperatorBV.contDiffOn_iterCoordDerivList_infty`,
  `PaperLib.OperatorBV.iterCoordDerivList_perm`,
  `PaperLib.OperatorBV.iterCoordDerivList_firstOrderApply`,
  `PaperLib.OperatorBV.iterCoordDerivList_smul_fun`
* `PaperLib.OperatorBV.exists_iterCoordDerivList_eq_sum_firstOrderApply`
* `PaperLib.OperatorBV.not_exists_iterCoordDerivList_factor_zero`

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, Math. Ann. 188 (1970),
  53–77.
* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff InnerProductSpace Matrix
namespace PaperLib.OperatorBV
/-! ### Section 1: Function-Level Iterated Coordinate Derivatives -/
section IterCoordDerivListDefs
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Iterated coordinate directional derivative of `u : E → V` along basis indices. -/
def iterCoordDerivList : List (Fin (Module.finrank ℝ E)) → (E → V) → (E → V)
  | [], u => u
  | i :: is, u => fun x ↦ lineDeriv ℝ (iterCoordDerivList is u) x (stdOrthonormalBasis ℝ E i)

/-- Base case of `iterCoordDerivList` on the empty list. -/
@[simp, grind =] theorem iterCoordDerivList_nil (u : E → V) :
    iterCoordDerivList ([] : List _) u = u := by conv_lhs => unfold iterCoordDerivList

/-- Recursive step of `iterCoordDerivList` on `i :: is`. -/
@[simp, grind =] theorem iterCoordDerivList_cons (i : Fin (Module.finrank ℝ E))
    (is : List (Fin (Module.finrank ℝ E))) (u : E → V) : iterCoordDerivList (i :: is) u =
      fun x ↦ lineDeriv ℝ (iterCoordDerivList is u) x (stdOrthonormalBasis ℝ E i) := by
  conv_lhs => unfold iterCoordDerivList

omit [FiniteDimensional ℝ E] in
private theorem lineDeriv_eventuallyEq_on_open {U : Set E} (hU : IsOpen U) {f g : E → V}
    (hfg : ∀ y ∈ U, f y = g y) {x : E} (hx : x ∈ U) (v : E) :
    lineDeriv ℝ f x v = lineDeriv ℝ g x v :=
  Filter.EventuallyEq.lineDeriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)

/-- `iterCoordDerivList l u` is `C^m` on open `U` whenever `u` is `C^{m + l.length}` on `U`. -/
theorem contDiffOn_iterCoordDerivList {U : Set E} {l : List (Fin (Module.finrank ℝ E))}
    {m : ℕ∞ω} {u : E → V} (hu : ContDiffOn ℝ (m + l.length) u U) (hU : IsOpen U) :
    ContDiffOn ℝ m (iterCoordDerivList l u) U := by
  induction l generalizing m with
  | nil => simpa using hu
  | cons _ _ ih =>
    have hf := ih (m := m + 1) (by simpa [add_assoc, add_comm, add_left_comm] using hu)
    rw [iterCoordDerivList_cons]; exact ((hf.fderiv_of_isOpen hU le_rfl).clm_apply
      contDiffOn_const).congr fun _ hx ↦ ((hf.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hx)).lineDeriv_eq_fderiv

/-- `iterCoordDerivList l u` is `C^∞` on an open set `U` whenever `u` is `C^∞` on `U`. -/
theorem contDiffOn_iterCoordDerivList_infty {U : Set E} {l : List (Fin (Module.finrank ℝ E))}
    {u : E → V} (hu : ContDiffOn ℝ ∞ u U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (iterCoordDerivList l u) U := by
  induction l with
  | nil => simpa using hu
  | cons _ _ ih =>
    rw [iterCoordDerivList_cons]; exact ((ih.fderiv_of_isOpen hU (by simp)).clm_apply
      contDiffOn_const).congr fun _ hx ↦ ((ih.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hx)).lineDeriv_eq_fderiv
end IterCoordDerivListDefs

section IterCoordDerivListOps
variable {E V V' W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W]
private theorem differentiableAt_iterCoordDerivList {U : Set E} (hU : IsOpen U)
    {l : List (Fin (Module.finrank ℝ E))} {u : E → V} (hu : ContDiffOn ℝ (1 + l.length) u U)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ (iterCoordDerivList l u) x :=
  ((contDiffOn_iterCoordDerivList (m := 1) hu hU).differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds hx)

/-- `iterCoordDerivList` commutes with constant scalar multiplication. -/
theorem iterCoordDerivList_smul (c : ℝ) (l : List (Fin (Module.finrank ℝ E))) (u : E → V) :
    iterCoordDerivList l (c • u) = c • iterCoordDerivList l u := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    ext x; simp only [iterCoordDerivList_cons, ih, Pi.smul_apply]; exact deriv_const_smul_field c
      fun t : ℝ ↦ iterCoordDerivList is u (x + t • stdOrthonormalBasis ℝ E i)

/-- `iterCoordDerivList` commutes with pointwise negation. -/
theorem iterCoordDerivList_neg (l : List (Fin (Module.finrank ℝ E))) (u : E → V) :
    iterCoordDerivList l (-u) = -iterCoordDerivList l u := by
  rw [← neg_one_smul ℝ u, iterCoordDerivList_smul, neg_one_smul]

/-- `iterCoordDerivList` is additive on `C^{l.length}` functions on an open set. -/
theorem iterCoordDerivList_add {U : Set E} (hU : IsOpen U) {l : List (Fin (Module.finrank ℝ E))}
    {u₁ u₂ : E → V} (h₁ : ContDiffOn ℝ l.length u₁ U) (h₂ : ContDiffOn ℝ l.length u₂ U)
    {x : E} (hx : x ∈ U) : iterCoordDerivList l (u₁ + u₂) x =
      iterCoordDerivList l u₁ x + iterCoordDerivList l u₂ x := by
  induction l generalizing x with
  | nil => simp
  | cons _ is ih =>
    have heq : ∀ y ∈ U, iterCoordDerivList is (u₁ + u₂) y = (iterCoordDerivList is u₁ +
        iterCoordDerivList is u₂) y := fun _ hy ↦ ih (h₁.of_le (by simp)) (h₂.of_le (by simp)) hy
    have hd₁ := differentiableAt_iterCoordDerivList hU (by simpa [add_comm] using h₁) hx
    have hd₂ := differentiableAt_iterCoordDerivList hU (by simpa [add_comm] using h₂) hx
    rw [iterCoordDerivList_cons]; dsimp only
    rw [lineDeriv_eventuallyEq_on_open hU heq hx, (hd₁.add hd₂).lineDeriv_eq_fderiv, fderiv_add
      hd₁ hd₂, add_apply, ← hd₁.lineDeriv_eq_fderiv, ← hd₂.lineDeriv_eq_fderiv]; rfl

/-- `iterCoordDerivList` preserves differences of `C^{l.length}` functions on an open set. -/
theorem iterCoordDerivList_sub {U : Set E} (hU : IsOpen U) {l : List (Fin (Module.finrank ℝ E))}
    {u₁ u₂ : E → V} (h₁ : ContDiffOn ℝ l.length u₁ U) (h₂ : ContDiffOn ℝ l.length u₂ U)
    {x : E} (hx : x ∈ U) : iterCoordDerivList l (u₁ - u₂) x =
      iterCoordDerivList l u₁ x - iterCoordDerivList l u₂ x := by
  have h₂' : ContDiffOn ℝ l.length (-u₂) U := h₂.neg; rw [sub_eq_add_neg,
    iterCoordDerivList_add hU h₁ h₂' hx, iterCoordDerivList_neg, Pi.neg_apply, ← sub_eq_add_neg]

/-- `iterCoordDerivList` commutes with continuous linear maps on `C^{l.length}` functions. -/
theorem iterCoordDerivList_clm (L : V →L[ℝ] V') {U : Set E} (hU : IsOpen U)
    {l : List (Fin (Module.finrank ℝ E))} {u : E → V} (hu : ContDiffOn ℝ l.length u U)
    {x : E} (hx : x ∈ U) : iterCoordDerivList l (fun y ↦ L (u y)) x =
      L (iterCoordDerivList l u x) := by
  induction l generalizing x with
  | nil => simp
  | cons _ is ih =>
    have heq : ∀ y ∈ U, iterCoordDerivList is (fun z ↦ L (u z)) y = (L ∘ iterCoordDerivList is u)
      y := fun _ hy ↦ ih (hu.of_le (by simp)) hy
    have hd := differentiableAt_iterCoordDerivList hU (by simpa [add_comm] using hu) hx
    have hcomp := L.hasFDerivAt.comp x hd.hasFDerivAt; rw [iterCoordDerivList_cons]; dsimp only
    rw [lineDeriv_eventuallyEq_on_open hU heq hx, hcomp.differentiableAt.lineDeriv_eq_fderiv,
      hcomp.fderiv, ContinuousLinearMap.comp_apply, ← hd.lineDeriv_eq_fderiv]; rfl

omit [FiniteDimensional ℝ E] in
private theorem lineDeriv_comm_of_contDiffOn_two {U : Set E} (hU : IsOpen U) {f : E → V}
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) (v w : E) : lineDeriv ℝ (fun y ↦
      lineDeriv ℝ f y v) x w = lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v := by
  have hf_snd (a b : E) : lineDeriv ℝ (fun z ↦ lineDeriv ℝ f z a) x b =
      fderiv ℝ (fderiv ℝ f) x b a := by
    rw [lineDeriv_eventuallyEq_on_open hU (fun _ hz ↦ ((hf.differentiableOn
      (by simp)).differentiableAt (hU.mem_nhds hz)).lineDeriv_eq_fderiv) hx]
    have hfd := ((hf.fderiv_of_isOpen hU (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have hcomp := (ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp x hfd.hasFDerivAt
    change lineDeriv ℝ ((ContinuousLinearMap.apply ℝ V a) ∘ fderiv ℝ f) x b = _
    rw [hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]; rfl
  rw [hf_snd v w, hf_snd w v]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq w v

/-- `iterCoordDerivList` is invariant under list permutations on `C^{l.length}` functions. -/
theorem iterCoordDerivList_perm {U : Set E} (hU : IsOpen U)
    {l₁ l₂ : List (Fin (Module.finrank ℝ E))} (hperm : l₁.Perm l₂)
    {u : E → V} (hu : ContDiffOn ℝ l₁.length u U) {x : E} (hx : x ∈ U) :
    iterCoordDerivList l₁ u x = iterCoordDerivList l₂ u x := by
  revert x; induction hperm with
  | nil => intro _ _; rfl
  | @cons _ _ _ _ ih =>
    intro _ hx
    exact lineDeriv_eventuallyEq_on_open hU (fun _ hy ↦ ih (hu.of_le (by simp)) hy) hx _
  | @swap _ _ l =>
    intro x hx; have hu2 : ContDiffOn ℝ ((2 : ℕ∞ω) + l.length) u U :=
      hu.of_le (by simp only [List.length_cons]; norm_cast; omega)
    simp only [iterCoordDerivList_cons]
    exact lineDeriv_comm_of_contDiffOn_two hU (contDiffOn_iterCoordDerivList hu2 hU) hx _ _
  | @trans _ _ _ h₁₂ _ ih₁₂ ih₂₃ =>
    intro _ hx; exact (ih₁₂ hu hx).trans (ih₂₃ (h₁₂.length_eq ▸ hu) hx)

/-- Commutation of `iterCoordDerivList` with `firstOrderApply A` on `C^{l.length + 1}` maps. -/
theorem iterCoordDerivList_firstOrderApply (A : E →L[ℝ] (V →L[ℝ] W)) {U : Set E} (hU : IsOpen U)
    {l : List (Fin (Module.finrank ℝ E))} {u : E → V} (hu : ContDiffOn ℝ (l.length + 1) u U)
    {x : E} (hx : x ∈ U) : iterCoordDerivList l (firstOrderApply A u) x =
      ∑ i : Fin (Module.finrank ℝ E), A (stdOrthonormalBasis ℝ E i)
        (iterCoordDerivList (l ++ [i]) u x) := by
  let bE := stdOrthonormalBasis ℝ E; revert x; induction l with
  | nil =>
    intro x hx; rw [iterCoordDerivList_nil, firstOrderApply_def]
    have hd := ((hu.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx)
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [hd.lineDeriv_eq_fderiv]
  | cons _ ls ih =>
    intro x hx; have heq : ∀ y ∈ U, iterCoordDerivList ls (firstOrderApply A u) y = ∑ i, A (bE i)
        (iterCoordDerivList (ls ++ [i]) u y) := fun _ hy ↦ ih (hu.of_le (by simp)) hy
    have hd_i (i) := differentiableAt_iterCoordDerivList hU
      (by simpa [List.length_append, add_comm, add_assoc] using hu) hx (l := ls ++ [i])
    have hdiff_i (i) : DifferentiableAt ℝ (fun y ↦ A (bE i) (iterCoordDerivList (ls ++ [i]) u y))
        x := (A (bE i)).differentiableAt.comp x (hd_i i)
    rw [iterCoordDerivList_cons]; dsimp only; rw [lineDeriv_eventuallyEq_on_open hU heq hx,
      (DifferentiableAt.fun_sum fun i _ ↦ hdiff_i i).lineDeriv_eq_fderiv, fderiv_fun_sum
        (A := fun i y ↦ A (bE i) (iterCoordDerivList (ls ++ [i]) u y)) fun i _ ↦ hdiff_i i,
      sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change fderiv ℝ (⇑(A (bE i)) ∘ _) x _ = _
    rw [((A (bE i)).hasFDerivAt.comp x (hd_i i).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ← (hd_i i).lineDeriv_eq_fderiv]; rfl

private def boolFunSuccEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
  ⟨fun b ↦ (b 0, b ∘ Fin.succ), fun p ↦ Fin.cons p.1 p.2,
    fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩

/-- Leibniz rule for `iterCoordDerivList` applied to `y ↦ φ y • f y`. -/
theorem iterCoordDerivList_smul_fun {U : Set E} (hU : IsOpen U)
    {l : List (Fin (Module.finrank ℝ E))} {φ : E → ℝ} {f : E → V}
    (hφ : ContDiffOn ℝ l.length φ U) (hf : ContDiffOn ℝ l.length f U) {x : E} (hx : x ∈ U) :
    iterCoordDerivList l (fun y ↦ φ y • f y) x = ∑ b : Fin l.length → Bool,
      iterCoordDerivList (((List.finRange l.length).filter (fun k ↦ b k)).map (fun k ↦ l[k])) φ x
        • iterCoordDerivList (((List.finRange l.length).filter (fun k ↦ !b k)).map (fun k ↦ l[k]))
          f x := by
  revert x; induction l with
  | nil => intro _ _; simp
  | cons i is ih =>
    intro x hx
    let sub (p : Fin is.length → Bool) := ((List.finRange is.length).filter p).map (fun k ↦ is[k])
    let P (b : Fin is.length → Bool) := iterCoordDerivList (sub b) φ
    let Q (b : Fin is.length → Bool) := iterCoordDerivList (sub fun k ↦ !b k) f
    have heq : ∀ y ∈ U, iterCoordDerivList is (fun z ↦ φ z • f z) y = ∑ b, P b y • Q b y :=
      fun _ hy ↦ ih (hφ.of_le (by simp)) (hf.of_le (by simp)) hy
    have hlen (p) : (sub p).length ≤ is.length :=
      (List.length_map _).trans_le ((List.length_filter_le _ _).trans List.length_finRange.le)
    have hdP (b : Fin is.length → Bool) := differentiableAt_iterCoordDerivList hU (hφ.of_le (by
      have := hlen b; simp only [List.length_cons]; norm_cast; omega)) hx (l := sub b)
    have hdQ (b : Fin is.length → Bool) := differentiableAt_iterCoordDerivList hU (hf.of_le (by
      have := hlen fun k ↦ !b k; simp only [List.length_cons]; norm_cast; omega)) hx
      (l := sub fun k ↦ !b k)
    have hdiff (b : Fin is.length → Bool) : DifferentiableAt ℝ (fun y ↦ P b y • Q b y) x :=
      (hdP b).smul (hdQ b)
    rw [iterCoordDerivList_cons]; dsimp only; rw [lineDeriv_eventuallyEq_on_open hU heq hx,
      (DifferentiableAt.fun_sum fun b _ ↦ hdiff b).lineDeriv_eq_fderiv,
      fderiv_fun_sum (A := fun b y ↦ P b y • Q b y) fun b _ ↦ hdiff b, sum_apply]
    have hterm (b : Fin is.length → Bool) : fderiv ℝ (fun y ↦ P b y • Q b y) x
        (stdOrthonormalBasis ℝ E i) = iterCoordDerivList (i :: sub b) φ x • Q b x +
        P b x • iterCoordDerivList (i :: sub fun k ↦ !b k) f x := by
      change (fderiv ℝ (P b • Q b) x) (stdOrthonormalBasis ℝ E i) = _
      rw [((hdP b).hasFDerivAt.smul (hdQ b).hasFDerivAt).fderiv, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ← (hdP b).lineDeriv_eq_fderiv,
        ← (hdQ b).lineDeriv_eq_fderiv, add_comm]; rfl
    simp_rw [hterm]; rw [Finset.sum_add_distrib]; symm
    let F : (Fin (is.length + 1) → Bool) → V := fun b ↦ iterCoordDerivList (((List.finRange
      (is.length + 1)).filter (fun k ↦ b k)).map (fun k ↦ (i :: is)[k])) φ x • iterCoordDerivList
      (((List.finRange (is.length + 1)).filter (fun k ↦ !b k)).map (fun k ↦ (i :: is)[k])) f x
    change (∑ b : Fin (is.length + 1) → Bool, F b) = _
    rw [Fintype.sum_equiv (boolFunSuccEquiv is.length) F
      (fun p ↦ F (Fin.cons (α := fun _ ↦ Bool) p.1 p.2)) fun b ↦ congrArg F
      ((boolFunSuccEquiv is.length).left_inv b).symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hmask (c : Bool) (b : Fin is.length → Bool) : ((List.finRange (is.length + 1)).filter
        (fun k ↦ Fin.cons (α := fun _ ↦ Bool) c b k)).map (fun k ↦ (i :: is)[k]) =
        if c then i :: sub b else sub b := by
      rw [List.finRange_succ, List.filter_cons, Fin.cons_zero]
      cases c <;> simp [sub, List.filter_map, List.map_map, Function.comp_def]
    have hnot (c : Bool) (b : Fin is.length → Bool) : (fun k : Fin (is.length + 1) ↦ !(Fin.cons
        (α := fun _ ↦ Bool) c b k)) = Fin.cons (α := fun _ ↦ Bool) (!c) (fun k ↦ !b k) := by
      ext k; induction k using Fin.cases <;> rfl
    dsimp only [F]; simp_rw [hnot, hmask]; simp [P, Q]
end IterCoordDerivListOps

/-! ### Section 2: Nullstellensatz Algebraic Factorization -/
section NullstellensatzFactorization
private theorem complexification_sum_re {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum
  ({ toFun := Complexification.re, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : _ →+ M) f s

private theorem complexification_sum_im {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → Complexification M) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum
  ({ toFun := Complexification.im, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : _ →+ M) f s

private theorem sum_smul_ofReal_eq_zero {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (b : Module.Basis ι ℝ M) {c : ι → ℂ} (h : ∑ j, c j • Complexification.ofReal (b j) = 0) :
    c = 0 := funext fun j ↦ Complex.ext
  (Fintype.linearIndependent_iff.mp b.linearIndependent _
    (by simpa [complexification_sum_re] using congrArg Complexification.re h) j)
  (Fintype.linearIndependent_iff.mp b.linearIndependent _
    (by simpa [complexification_sum_im] using congrArg Complexification.im h) j)

private def symbolMatrix {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : E →L[ℝ] (V →L[ℝ] W)) :
    Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ V))
      (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) :=
  ∑ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) • (LinearMap.toMatrix
    (Module.finBasis ℝ V) (Module.finBasis ℝ W) (A (stdOrthonormalBasis ℝ E i)).toLinearMap).map
    MvPolynomial.C

private theorem exists_pow_mem_minorIdeal_of_isCEllipticSymbol {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) (i : Fin (Module.finrank ℝ E)) :
    ∃ m : ℕ, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ m ∈
      Ideal.span (Set.range fun σ : Fin (Module.finrank ℝ V) ↪ Fin (Module.finrank ℝ W) ↦
        ((symbolMatrix A).submatrix σ id).det) := by
  classical
  let bE := stdOrthonormalBasis ℝ E; let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
  let M_mv := symbolMatrix A; let I := Ideal.span (Set.range fun σ : Fin (Module.finrank ℝ V) ↪
    Fin (Module.finrank ℝ W) ↦ (M_mv.submatrix σ id).det)
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I ⊆ {(0 : Fin (Module.finrank ℝ E) → ℂ)} := by
    intro z hz; rw [Set.mem_singleton_iff]; by_contra hz0
    have hξ0 : ∑ j, z j • Complexification.ofReal (bE j) ≠ 0 :=
      fun h0 ↦ hz0 (sum_smul_ofReal_eq_zero bE.toBasis h0)
    have hinj : Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVec := by
      change Function.Injective (M_mv.map (MvPolynomial.aeval z).toRingHom).mulVecLin
      rw [injective_iff_map_eq_zero]; intro v hv
      change M_mv.map (MvPolynomial.aeval z).toRingHom *ᵥ v = 0 at hv
      have hA_repr (r_i j_i) : Complexification.ofReal (A (bE r_i) (bV j_i)) = ∑ r,
          ((LinearMap.toMatrix bV bW (A (bE r_i)).toLinearMap r j_i : ℝ) : ℂ) •
            Complexification.ofReal (bW r) := by
        conv_lhs => rw [← bW.sum_repr (A (bE r_i) (bV j_i))]
        ext <;> simp [complexification_sum_re, complexification_sum_im, LinearMap.toMatrix_apply]
      have hcs : complexSymbol A (∑ j, z j • Complexification.ofReal (bE j))
          (∑ j, v j • Complexification.ofReal (bV j)) = ∑ r, ((M_mv.map
            (MvPolynomial.aeval z).toRingHom *ᵥ v) r) • Complexification.ofReal (bW r) := by
        rw [complexSymbol_sum_smul_ofReal]; simp only [sum_apply, smul_apply, map_sum, map_smul,
          ContinuousLinearMap.complexify_ofReal, hA_repr, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, M_mv, symbolMatrix, Matrix.map_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          Complex.coe_algebraMap, Finset.sum_mul, Finset.sum_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
      exact sum_smul_ofReal_eq_zero bV <| (injective_iff_map_eq_zero _).mp
        ((isCEllipticSymbol_iff A).mp hA _ hξ0) _ (by rw [hcs, hv]; simp)
    obtain ⟨σ, hσ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
      (show LinearIndependent ℂ ((M_mv.map (MvPolynomial.aeval z).toRingHom)ᵀ).row from
        Matrix.mulVec_injective_iff.mp hinj)
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose] at hσ
    have hdet0 : (MvPolynomial.aeval z).toRingHom (M_mv.submatrix σ id).det = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span (Set.mem_range_self σ))
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hdet0; exact hσ hdet0
  change (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ∈ I.radical
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℝ) (K := ℂ),
    MvPolynomial.mem_vanishingIdeal_iff]; intro z hz
  obtain rfl := Set.mem_singleton_iff.mp (hzeroLocus hz); simp

private def tupleFinsupp {d l : ℕ} (g : Fin l → Fin d) : Fin d →₀ ℕ := ∑ m, Finsupp.single (g m) 1

private theorem tupleFinsupp_apply {d l : ℕ} (g : Fin l → Fin d) (i : Fin d) :
    tupleFinsupp g i = (List.ofFn g).count i := by
  classical
  simp only [tupleFinsupp, sum_apply, List.count_ofFn, Finset.card_filter]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases h : g m = i <;> simp [h]

private theorem tupleFinsupp_degree {d l : ℕ} (g : Fin l → Fin d) :
    (tupleFinsupp g).degree = l := by
  simp only [tupleFinsupp, Finsupp.degree_eq_sum, sum_apply]
  rw [Finset.sum_comm]; simp

private theorem prod_X_eq_monomial_tupleFinsupp {d l : ℕ} (g : Fin l → Fin d) :
    (∏ m : Fin l, (MvPolynomial.X (g m) : MvPolynomial (Fin d) ℝ)) =
      MvPolynomial.monomial (tupleFinsupp g) (1 : ℝ) := by
  rw [tupleFinsupp]; induction Finset.univ (α := Fin l) using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private def repList {d : ℕ} (γ : Fin d →₀ ℕ) : List (Fin d) :=
  ((List.finRange d).map fun i ↦ List.replicate (γ i) i).flatten

private theorem repList_length {d : ℕ} (γ : Fin d →₀ ℕ) : (repList γ).length = γ.degree := by
  simp only [repList, List.length_flatten, List.map_map, Function.comp_def, List.length_replicate,
    Finsupp.degree_eq_sum]; rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem repList_count {d : ℕ} (γ : Fin d →₀ ℕ) (i : Fin d) :
    (repList γ).count i = γ i := by
  have hgen (L : List (Fin d)) (hL : L.Nodup) : ((L.map fun j ↦
      List.replicate (γ j) j).flatten).count i = if i ∈ L then γ i else 0 := by
    induction L with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hL with ⟨_, ht⟩; rw [List.map_cons, List.flatten_cons,
        List.count_append, List.count_replicate, ih ht]
      by_cases hia : i = a <;> [subst hia; skip] <;> simp [*, Ne.symm]
  rw [repList, hgen _ (List.nodup_finRange d)]; simp

private def repFun {d l : ℕ} (γ : Fin d →₀ ℕ) (hγ : γ.degree = l) : Fin l → Fin d :=
  fun m ↦ (repList γ)[m.val]'(by rw [repList_length, hγ]; exact m.isLt)

private theorem tupleFinsupp_repFun {d l : ℕ} (γ : Fin d →₀ ℕ) (hγ : γ.degree = l) :
    tupleFinsupp (repFun γ hγ) = γ := by
  ext i; have hof : List.ofFn (repFun γ hγ) = repList γ :=
    List.ext_getElem (by rw [List.length_ofFn, repList_length, hγ]) fun _ _ _ ↦ by simp [repFun]
  rw [tupleFinsupp_apply, hof, repList_count]

private def homoTupleCoeff {d l : ℕ} (p : MvPolynomial (Fin d) ℝ) (g : Fin l → Fin d) : ℝ :=
  if g = repFun (tupleFinsupp g) (tupleFinsupp_degree g) then p.coeff (tupleFinsupp g) else 0

private theorem isHomogeneous_eq_sum_tuples {d l : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous l) : p = ∑ g : Fin l → Fin d, MvPolynomial.C (homoTupleCoeff p g) *
      ∏ m : Fin l, (MvPolynomial.X (g m) : MvPolynomial (Fin d) ℝ) := by
  classical
  conv_lhs => rw [p.as_sum]
  have hterm (g : Fin l → Fin d) : MvPolynomial.C (homoTupleCoeff p g) * ∏ m : Fin l,
      (MvPolynomial.X (g m) : MvPolynomial (Fin d) ℝ) = if g = repFun (tupleFinsupp g)
      (tupleFinsupp_degree g) ∧ tupleFinsupp g ∈ p.support then MvPolynomial.monomial
      (tupleFinsupp g) (p.coeff (tupleFinsupp g)) else 0 := by
    rw [prod_X_eq_monomial_tupleFinsupp, homoTupleCoeff]; split_ifs with h1 h2 h3
    · rw [MvPolynomial.C_mul_monomial, mul_one]
    · simp [MvPolynomial.notMem_support_iff.mp fun hm ↦ h2 ⟨h1, hm⟩]
    · exact absurd h3.1 h1
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have heq_rep : ∀ (γ₁ γ₂ : Fin d →₀ ℕ) (h₁ : γ₁.degree = l) (h₂ : γ₂.degree = l),
      γ₁ = γ₂ → repFun γ₁ h₁ = repFun γ₂ h₂ := by rintro γ _ h₁ h₂ rfl; rfl
  refine Finset.sum_bij (fun γ hγ ↦ repFun γ (by
        rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
        exact hp (MvPolynomial.mem_support_iff.mp hγ)))
    (fun γ hγ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact
      ⟨heq_rep _ _ _ _ (tupleFinsupp_repFun _ _).symm, by rw [tupleFinsupp_repFun]; exact hγ⟩)
    (fun _ _ _ _ h ↦ by have := congrArg tupleFinsupp h; rwa [tupleFinsupp_repFun,
      tupleFinsupp_repFun] at this) (fun g hg ↦ ⟨tupleFinsupp g, (Finset.mem_filter.mp hg).2.2,
      (Finset.mem_filter.mp hg).2.1.symm⟩) (fun γ _ ↦ by rw [tupleFinsupp_repFun])

private def evalPolyDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) (x : E) :
    MvPolynomial (Fin (Module.finrank ℝ E)) ℝ →+ ℝ where
  toFun p := ∑ γ ∈ p.support, p.coeff γ * iterCoordDerivList (repList γ) φ x
  map_zero' := by simp
  map_add' p q := by
    have hsub (f : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) (hf : f.support ⊆ p.support ∪
        q.support) : ∑ γ ∈ f.support, f.coeff γ * iterCoordDerivList (repList γ) φ x = ∑ γ ∈
        p.support ∪ q.support, f.coeff γ * iterCoordDerivList (repList γ) φ x :=
      Finset.sum_subset hf fun _ _ hγ ↦ by rw [MvPolynomial.notMem_support_iff.mp hγ, zero_mul]
    rw [hsub p Finset.subset_union_left, hsub q Finset.subset_union_right, hsub (p + q)
      MvPolynomial.support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [← MvPolynomial.lcoeff_apply, map_add, add_mul]

private theorem evalPolyDiff_monomial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : E → ℝ) (x : E) (γ : Fin (Module.finrank ℝ E) →₀ ℕ) (c : ℝ) :
    evalPolyDiff φ x (MvPolynomial.monomial γ c) = c * iterCoordDerivList (repList γ) φ x := by
  by_cases hc : c = 0 <;> simp [evalPolyDiff, MvPolynomial.support_monomial, hc]

private theorem matrix_left_inv_homogeneous {d N k l : ℕ}
    (M_mv : Matrix (Fin k) (Fin N) (MvPolynomial (Fin d) ℝ))
    (hM_hom : ∀ r s, (M_mv r s).IsHomogeneous 1) {α : Fin d →₀ ℕ} (hα : α.degree = l + 1)
    (hmem : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) ∈
      Ideal.span (Set.range fun σ : Fin N ↪ Fin k ↦ (M_mv.submatrix σ id).det)) :
    ∃ Q : Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ), (∀ j r, (Q j r).IsHomogeneous l) ∧
      Q * M_mv = (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) •
        (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)) := by
  classical
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let E_mat (σ : Fin N ↪ Fin k) : Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ) :=
    (1 : Matrix (Fin k) (Fin k) _).submatrix σ id
  have hEM (σ) : E_mat σ * M_mv = M_mv.submatrix σ id := by
    ext; simp [E_mat, Matrix.mul_apply, Matrix.one_apply]
  let Q₀ := ∑ σ, p σ • ((M_mv.submatrix σ id).adjugate * E_mat σ)
  have hQ₀_mul : Q₀ * M_mv = (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i)) •
      (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)) := by
    rw [Matrix.sum_mul]; simp_rw [Matrix.smul_mul, Matrix.mul_assoc, hEM, Matrix.adjugate_mul,
      smul_smul, ← Finset.sum_smul]
    simpa [smul_eq_mul] using congrArg
      (· • (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ))) hp
  refine ⟨Q₀.map (MvPolynomial.homogeneousComponent l), fun j r ↦
    MvPolynomial.homogeneousComponent_isHomogeneous (n := l) (φ := Q₀ j r),
    Matrix.ext fun j s ↦ ?_⟩
  have hRHS_hom : MvPolynomial.IsHomogeneous (((∏ i : Fin d, (MvPolynomial.X i : MvPolynomial
      (Fin d) ℝ) ^ (α i)) • (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ))) j s)
      (l + 1) := by
    by_cases hjs : j = s
    · subst hjs; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [← hα, Finsupp.degree_eq_sum]; exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _
        fun i _ ↦ MvPolynomial.isHomogeneous_X_pow i (α i)
    · simp [Matrix.smul_apply, Matrix.one_apply_ne hjs, MvPolynomial.isHomogeneous_zero]
  have hmul_hom (r) : MvPolynomial.homogeneousComponent l (Q₀ j r) * M_mv r s =
      MvPolynomial.homogeneousComponent (l + 1) (Q₀ j r * M_mv r s) := by
    rw [(hM_hom r s).homogeneousComponent_mul_right (Q₀ j r) (l + 1),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Nat.add_sub_cancel]
  simp only [Matrix.mul_apply, Matrix.map_apply]; simp_rw [hmul_hom, ← map_sum]
  change MvPolynomial.homogeneousComponent (l + 1) ((Q₀ * M_mv) j s) = _
  rw [hQ₀_mul, MvPolynomial.homogeneousComponent_eq_self hRHS_hom]

/-- **Nullstellensatz factorization theorem for $\mathbb{C}$-elliptic symbols**: every
`(l + 1)`-st iterated coordinate derivative of a `C^{l+1}` map `u : E → V` on open `U` is a
linear combination of `l`-th iterated coordinate derivatives of `firstOrderApply A u`. -/
theorem exists_iterCoordDerivList_eq_sum_firstOrderApply {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    ∃ (l : ℕ) (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
        (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)),
      ∀ {U : Set E}, IsOpen U → ∀ {u : E → V}, ContDiffOn ℝ (l + 1) u U →
        ∀ x ∈ U, ∀ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
          iterCoordDerivList (List.ofFn f) u x = ∑ g : Fin l → Fin (Module.finrank ℝ E),
            coeff f g (iterCoordDerivList (List.ofFn g) (firstOrderApply A u) x) := by
  classical
  by_cases hN : Module.finrank ℝ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hN
    exact ⟨0, 0, fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
  by_cases hd : Module.finrank ℝ E = 0
  · exact ⟨0, 0, fun _ _ _ _ _ f ↦ absurd (f 0).isLt (by omega)⟩
  let bE := stdOrthonormalBasis ℝ E; let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ W
  let A_mat := fun i : Fin (Module.finrank ℝ E) ↦ LinearMap.toMatrix bV bW (A (bE i)).toLinearMap
  let M_mv := symbolMatrix A; choose m hm using exists_pow_mem_minorIdeal_of_isCEllipticSymbol hA
  let l : ℕ := ∑ i, m i
  have hM_hom (r s) : (M_mv r s).IsHomogeneous 1 := by
    simp only [M_mv, symbolMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply]; exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ by
      simpa [mul_comm] using MvPolynomial.isHomogeneous_C_mul_X (A_mat i r s) i
  have hQ_ex (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
      ∃ Q : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ W))
        (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ), (∀ j r, (Q j r).IsHomogeneous l) ∧
        Q * M_mv = (∏ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^
          (tupleFinsupp f i)) • 1 := by
    let α := tupleFinsupp f; obtain ⟨i₀, hi₀⟩ : ∃ i, m i ≤ α i := by
      by_contra! hall; have hsum : ∑ i, (α i + 1) ≤ ∑ i, m i := Finset.sum_le_sum fun i _ ↦
        Nat.succ_le_of_lt (hall i)
      have hα_sum : ∑ i, α i = l + 1 := by
        simpa [α, Finsupp.degree_eq_sum] using tupleFinsupp_degree f
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
        hα_sum] at hsum; have := Nat.pos_of_ne_zero hd; dsimp only [l] at hsum; omega
    refine matrix_left_inv_homogeneous M_mv hM_hom (tupleFinsupp_degree f) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), show (MvPolynomial.X i₀ :
        MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) ^ α i₀ = MvPolynomial.X i₀ ^ (α i₀ - m i₀) *
        MvPolynomial.X i₀ ^ m i₀ from by rw [← pow_add, Nat.sub_add_cancel hi₀],
      mul_assoc, mul_comm (MvPolynomial.X i₀ ^ m i₀), ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm i₀)
  choose Q hQ_hom hQ_mul using hQ_ex
  let coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) → (Fin l → Fin (Module.finrank ℝ E)) →
      (W →L[ℝ] V) := fun f g ↦ ∑ j, ∑ r, homoTupleCoeff (Q f j r) g •
      ((bW.coord r).toContinuousLinearMap.smulRight (bV j))
  refine ⟨l, coeff, fun {U} hU {u} hu x hx f ↦ ?_⟩
  let u_coord : Fin (Module.finrank ℝ V) → E → ℝ := fun s y ↦ bV.coord s (u y)
  have hu_coord (s) : ContDiffOn ℝ (l + 1) (u_coord s) U :=
    (bV.coord s).toContinuousLinearMap.contDiff.comp_contDiffOn hu
  have hu_coord_repr (L : List (Fin (Module.finrank ℝ E))) (hL : L.length ≤ l + 1) :
      iterCoordDerivList L u x = ∑ s, iterCoordDerivList L (u_coord s) x • bV s := by
    conv_lhs => rw [← bV.sum_repr (iterCoordDerivList L u x)]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg (· • bV s) (iterCoordDerivList_clm
      (bV.coord s).toContinuousLinearMap hU (hu.of_le (by norm_cast)) hx).symm
  have hterm_g (g : Fin l → Fin (Module.finrank ℝ E)) : coeff f g (iterCoordDerivList
      (List.ofFn g) (firstOrderApply A u) x) = ∑ j, (∑ s, ∑ r, ∑ i, homoTupleCoeff (Q f j r) g *
      A_mat i r s * iterCoordDerivList (List.ofFn g ++ [i]) (u_coord s) x) • bV j := by
    simp only [coeff, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', smul_smul, ← Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • bV j) ?_
    rw [iterCoordDerivList_firstOrderApply A hU (by simpa using hu) hx (l := List.ofFn g)]
    simp_rw [map_sum, Finset.mul_sum]; refine Eq.trans (Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_) ((Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm).trans Finset.sum_comm)
    rw [hu_coord_repr (List.ofFn g ++ [i]) (by simp), map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [map_smul, smul_eq_mul, A_mat, Module.Basis.coord_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]; ring
  have hcoeff_id (j s : Fin (Module.finrank ℝ V)) : (∑ g : Fin l → Fin (Module.finrank ℝ E),
      ∑ r, ∑ i, homoTupleCoeff (Q f j r) g * A_mat i r s * iterCoordDerivList (List.ofFn g ++ [i])
      (u_coord s) x) = if j = s then iterCoordDerivList (List.ofFn f) (u_coord s) x else 0 := by
    have hperm_gi (g : Fin l → Fin (Module.finrank ℝ E)) (i : Fin (Module.finrank ℝ E)) :
        iterCoordDerivList (List.ofFn g ++ [i]) (u_coord s) x =
          iterCoordDerivList (repList (tupleFinsupp g + Finsupp.single i 1)) (u_coord s) x := by
      refine iterCoordDerivList_perm hU (List.perm_iff_count.mpr fun a ↦ ?_)
        (by simpa [List.length_append] using hu_coord s) hx
      rw [List.count_append, List.count_cons, List.count_nil, repList_count, add_apply,
        tupleFinsupp_apply, Finsupp.single_apply]; by_cases hai : a = i <;> simp [hai, Ne.symm]
    have heval_gi (g : Fin l → Fin (Module.finrank ℝ E)) (r) (i) : homoTupleCoeff (Q f j r) g *
        A_mat i r s * iterCoordDerivList (List.ofFn g ++ [i]) (u_coord s) x = evalPolyDiff
        (u_coord s) x ((MvPolynomial.C (homoTupleCoeff (Q f j r) g) * ∏ m : Fin l,
          MvPolynomial.X (g m)) * (MvPolynomial.X i * MvPolynomial.C (A_mat i r s))) := by
      rw [hperm_gi g i, prod_X_eq_monomial_tupleFinsupp, MvPolynomial.C_mul_monomial, mul_one,
        mul_comm (MvPolynomial.X i), MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.monomial_mul_monomial, evalPolyDiff_monomial]
    have hpoly : (∑ g : Fin l → Fin (Module.finrank ℝ E), ∑ r, ∑ i, (MvPolynomial.C
        (homoTupleCoeff (Q f j r) g) * ∏ m : Fin l, MvPolynomial.X (g m)) * (MvPolynomial.X i *
        MvPolynomial.C (A_mat i r s))) = (Q f * M_mv) j s := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_; simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← isHomogeneous_eq_sum_tuples (hQ_hom f j r)]
      simp only [M_mv, symbolMatrix, A_mat, bE, bV, bW, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.map_apply]
    simp_rw [heval_gi, ← map_sum]; rw [hpoly, hQ_mul f]; by_cases hjs : j = s
    · subst hjs; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        MvPolynomial.prod_X_pow (tupleFinsupp f) Finset.univ, show Finsupp.indicator Finset.univ
          (fun i _ ↦ tupleFinsupp f i) = tupleFinsupp f from by ext; simp]
      simp only [↓reduceIte, evalPolyDiff_monomial, one_mul]
      refine iterCoordDerivList_perm hU (List.perm_iff_count.mpr fun a ↦ ?_)
        (by rw [repList_length, tupleFinsupp_degree]; push_cast; exact hu_coord j) hx
      rw [repList_count, tupleFinsupp_apply]
    · simp [hjs]
  symm; simp_rw [hterm_g]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  conv_lhs => arg 2; ext j; arg 1; rw [Finset.sum_comm]; arg 2; ext s; rw [hcoeff_id j s]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact (hu_coord_repr (List.ofFn f) (by simp)).symm
end NullstellensatzFactorization

/-! ### Section 3: Concrete Witness and Sharpness Counterexample -/
section Witnesses
/-- Explicit `l = 0` symbol factorization witness for `fullGradSymbol E V`. -/
private theorem fullGradSymbol_factorization_witness (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U) {u : E → V}
    (hu : ContDiffOn ℝ 1 u U) {x : E} (hx : x ∈ U) (f : Fin 1 → Fin (Module.finrank ℝ E)) :
    iterCoordDerivList (List.ofFn f) u x = ∑ g : Fin 0 → Fin (Module.finrank ℝ E),
      (ContinuousLinearMap.apply ℝ V (stdOrthonormalBasis ℝ E (f 0)))
        (iterCoordDerivList (List.ofFn g) (firstOrderApply (fullGradSymbol E V) u) x) := by
  have hd := ((hu.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  simp [List.ofFn_succ, firstOrderApply_fullGradSymbol, hd.lineDeriv_eq_fderiv]

private theorem iterCoordDerivList_append_singleton {E V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} (hU : IsOpen U) {l : List (Fin (Module.finrank ℝ E))}
    (i : Fin (Module.finrank ℝ E)) {u : E → V} (hu : ContDiffOn ℝ (l.length + 1) u U) {x : E}
    (hx : x ∈ U) : iterCoordDerivList (l ++ [i]) u x =
      iterCoordDerivList l (fun y ↦ lineDeriv ℝ u y (stdOrthonormalBasis ℝ E i)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    exact lineDeriv_eventuallyEq_on_open hU (fun _ hy ↦ ih (hu.of_le (by simp)) hy) hx _

/-- Sharpness counterexample: the zero symbol fails factorization when `E`, `V` are nontrivial. -/
theorem not_exists_iterCoordDerivList_factor_zero (E V W : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ¬ ∃ (l : ℕ) (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
        (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)),
      ∀ {U : Set E}, IsOpen U → ∀ {u : E → V}, ContDiffOn ℝ (l + 1) u U →
        ∀ x ∈ U, ∀ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
          iterCoordDerivList (List.ofFn f) u x = ∑ g : Fin l → Fin (Module.finrank ℝ E),
            coeff f g (iterCoordDerivList (List.ofFn g)
              (firstOrderApply (0 : E →L[ℝ] (V →L[ℝ] W)) u) x) := by
  rintro ⟨l, coeff, hfac⟩; let i₀ : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos⟩
  let bE := stdOrthonormalBasis ℝ E; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let u : E → V := fun y ↦ (⟪bE i₀, y⟫_ℝ ^ (l + 1)) • v₀
  have hu : ContDiffOn ℝ (l + 1) u Set.univ :=
    (((innerSL ℝ (bE i₀)).contDiff.pow (l + 1)).smul contDiff_const).contDiffOn
  have hRHS (g : Fin l → Fin (Module.finrank ℝ E)) : iterCoordDerivList (List.ofFn g)
      (firstOrderApply (0 : E →L[ℝ] (V →L[ℝ] W)) u) 0 = 0 := by
    rw [show firstOrderApply (0 : E →L[ℝ] (V →L[ℝ] W)) u = 0 from by
      ext y; simp [firstOrderApply_def], show iterCoordDerivList (List.ofFn g) (0 : E → W) = 0
      from by simpa only [zero_smul] using iterCoordDerivList_smul (0 : ℝ) _ (0 : E → W)]; rfl
  have heval := hfac isOpen_univ hu 0 (Set.mem_univ 0) (fun _ ↦ i₀)
  simp only [hRHS, map_zero, Finset.sum_const_zero] at heval
  have hderiv (k : ℕ) (y : E) : iterCoordDerivList (List.replicate k i₀)
      (fun z ↦ (⟪bE i₀, z⟫_ℝ ^ k) • v₀) y = (k.factorial : ℝ) • v₀ := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      have hld (z : E) : lineDeriv ℝ (fun w ↦ (⟪bE i₀, w⟫_ℝ ^ (k + 1)) • v₀) z
          (stdOrthonormalBasis ℝ E i₀) = ((k + 1 : ℕ) : ℝ) • ((⟪bE i₀, z⟫_ℝ ^ k) • v₀) := by
        change deriv (fun t : ℝ ↦ (⟪bE i₀, z + t • bE i₀⟫_ℝ ^ (k + 1)) • v₀) 0 = _
        rw [show (fun t : ℝ ↦ (⟪bE i₀, z + t • bE i₀⟫_ℝ ^ (k + 1)) • v₀) = fun t ↦
          ((⟪bE i₀, z⟫_ℝ + t) ^ (k + 1)) • v₀ from funext fun t ↦ by
            simp [inner_add_right, real_inner_smul_right]]
        simpa [smul_smul] using ((((hasDerivAt_id (0 : ℝ)).const_add ⟪bE i₀, z⟫_ℝ).pow
          (k + 1)).smul_const v₀).deriv
      rw [List.replicate_succ', iterCoordDerivList_append_singleton isOpen_univ i₀
        (by rw [List.length_replicate]; exact (((innerSL ℝ (bE i₀)).contDiff.pow (k + 1)).smul
          contDiff_const).contDiffOn) (Set.mem_univ y)]; simp_rw [hld]
      exact (congrFun (iterCoordDerivList_smul ((k + 1 : ℕ) : ℝ) _ _) y).trans
        (by simp [ih y, smul_smul, Nat.factorial_succ, Nat.cast_mul])
  have hval := hderiv (l + 1) 0; rw [← List.ofFn_const (l + 1) i₀] at hval; exact hv₀
    ((smul_eq_zero.mp (heval.symm.trans hval).symm).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))))
end Witnesses
end PaperLib.OperatorBV
end

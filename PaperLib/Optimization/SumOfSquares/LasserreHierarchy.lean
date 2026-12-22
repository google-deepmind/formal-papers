module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.Data.EReal.Basic

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lasserre Moment–SOS Hierarchy and Curto–Fialkow Global Minimizer Extraction

This module formalizes constrained real polynomial optimization problems (POPs), Lasserre's
moment–SOS semidefinite relaxation hierarchy, unconditional asymptotic convergence under Putinar's
Archimedean condition, and finite-order exactness with global minimizer extraction under the
Curto–Fialkow rank-flatness condition:

1. **Constrained semialgebraic POPs**: `SemialgebraicPOP σ ιEq ιIneq` bundling an objective
   `obj : MvPolynomial σ ℝ`, equality constraints `eqCon : ιEq → MvPolynomial σ ℝ`, and inequality
   constraints `ineqCon : ιIneq → MvPolynomial σ ℝ`, together with the feasible set
   `SemialgebraicPOP.popFeasibleSet`, the associated quadratic module
   `SemialgebraicPOP.popQuadraticModule`, and the extended-real optimal value
   `SemialgebraicPOP.popInf : EReal`.
2. **Order-`κ` moment-SDP relaxations**: `SemialgebraicPOP.IsMomentSDPRelaxFeasible κ L` combining
   unit normalization `L 1 = 1`, moment-matrix positive semidefiniteness, localizing-matrix
   positive semidefiniteness at order `κ - polyHalfDegree (P.ineqCon j)`, and truncated ideal
   vanishing up to degree `2 * (κ - polyHalfDegree (P.eqCon i))`, together with the order-`κ`
   Lasserre value `SemialgebraicPOP.lasserreInf`, weak duality
   (`SemialgebraicPOP.lasserreInf_le_popInf`), and relaxation monotonicity
   (`SemialgebraicPOP.lasserreInf_mono`).
3. **Asymptotic convergence**: `SemialgebraicPOP.tendsto_lasserreInf_of_isArchimedean` proving
   `Filter.Tendsto P.lasserreInf Filter.atTop (nhds P.popInf)` unconditionally over finite variable
   types whenever `P.popFeasibleSet` is nonempty and `P.popQuadraticModule` is Archimedean.
4. **Curto–Fialkow flat extraction and `Fin 2` witnesses**:
   `SemialgebraicPOP.eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix` proving exactness
   `P.lasserreInf κ = P.popInf = L P.obj` and extracting `r = (momentMatrix κ' L).rank` pairwise
   distinct global minimizers under `IsFlatMomentMatrix κ' κ₀ L`, paired with positive and negative
   `Fin 2` witnesses.

## Main declarations

- `Optimization.SumOfSquares.SemialgebraicPOP`,
  `Optimization.SumOfSquares.SemialgebraicPOP.popFeasibleSet`,
  `Optimization.SumOfSquares.SemialgebraicPOP.popQuadraticModule`,
  `Optimization.SumOfSquares.SemialgebraicPOP.basicClosedSet_popQuadraticModule`,
  `Optimization.SumOfSquares.SemialgebraicPOP.popInf`.
- `Optimization.SumOfSquares.SemialgebraicPOP.IsMomentSDPRelaxFeasible`,
  `Optimization.SumOfSquares.SemialgebraicPOP.isMomentSDPRelaxFeasible_eval`,
  `Optimization.SumOfSquares.SemialgebraicPOP.isMomentSDPRelaxFeasible_mono`,
  `Optimization.SumOfSquares.SemialgebraicPOP.lasserreInf`,
  `Optimization.SumOfSquares.SemialgebraicPOP.lasserreInf_le_popInf`,
  `Optimization.SumOfSquares.SemialgebraicPOP.lasserreInf_mono`.
- `SemialgebraicPOP.exists_order_forall_eval_nonneg_of_mem_popQuadraticModule`,
  `Optimization.SumOfSquares.SemialgebraicPOP.tendsto_lasserreInf_of_isArchimedean`,
  `Optimization.SumOfSquares.SemialgebraicPOP.exists_feasible_atoms_of_isFlatMomentMatrix`,
  `Optimization.SumOfSquares.SemialgebraicPOP.eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix`.
- `Optimization.SumOfSquares.twoWellPOPFin2`,
  `Optimization.SumOfSquares.exists_flat_globalMin_extraction_twoWellPOPFin2`,
  `Optimization.SumOfSquares.exists_nonflat_momentSDPRelaxFeasible_fin2`.

## References

* Shucheng Kang, Yuxiao Chen, Heng Yang, Marco Pavone, *Verification and Synthesis of Robust
  Control Barrier Functions: Multilevel Polynomial Optimization and Semidefinite Relaxation*,
  arXiv:2303.10081 (2023) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial
open scoped Topology

namespace Optimization.SumOfSquares

/-! ### Constrained semialgebraic polynomial optimization problems -/

/-- A constrained real polynomial optimization problem on `σ → ℝ` minimizing `obj` subject to
polynomial equalities `eqCon i = 0` and polynomial inequalities `0 ≤ ineqCon j`. -/
@[ext] structure SemialgebraicPOP (σ ιEq ιIneq : Type*) where
  /-- Objective polynomial to be minimized over the feasible set. -/
  obj : MvPolynomial σ ℝ
  /-- Indexed family of polynomial equality constraints `eqCon i = 0`. -/
  eqCon : ιEq → MvPolynomial σ ℝ
  /-- Indexed family of polynomial inequality constraints `0 ≤ ineqCon j`. -/
  ineqCon : ιIneq → MvPolynomial σ ℝ

namespace SemialgebraicPOP

section Basic

variable {σ ιEq ιIneq : Type*}

/-- The basic closed semialgebraic feasible set of `P : SemialgebraicPOP σ ιEq ιIneq`. -/
def popFeasibleSet (P : SemialgebraicPOP σ ιEq ιIneq) : Set (σ → ℝ) :=
  {x | (∀ i, eval x (P.eqCon i) = 0) ∧ (∀ j, 0 ≤ eval x (P.ineqCon j))}

theorem popFeasibleSet_def (P : SemialgebraicPOP σ ιEq ιIneq) :
    P.popFeasibleSet =
      {x | (∀ i, eval x (P.eqCon i) = 0) ∧ (∀ j, 0 ≤ eval x (P.ineqCon j))} := by rfl

@[simp, grind =] theorem mem_popFeasibleSet_iff {P : SemialgebraicPOP σ ιEq ιIneq} {x : σ → ℝ} :
    x ∈ P.popFeasibleSet ↔
      (∀ i, eval x (P.eqCon i) = 0) ∧ (∀ j, 0 ≤ eval x (P.ineqCon j)) := by rfl

/-- The quadratic module generated by the inequality constraints `P.ineqCon j` and signed equality
constraints `± P.eqCon i` of `P`. -/
noncomputable def popQuadraticModule (P : SemialgebraicPOP σ ιEq ιIneq) :
    AddSubmonoid (MvPolynomial σ ℝ) :=
  AddSubmonoid.quadraticModuleClosure
    (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i))

theorem popQuadraticModule_def (P : SemialgebraicPOP σ ιEq ιIneq) :
    P.popQuadraticModule =
      AddSubmonoid.quadraticModuleClosure
        (Set.range P.ineqCon ∪ Set.range P.eqCon ∪ Set.range (fun i ↦ -P.eqCon i)) := by rfl

/-- The basic closed set cut out by `P.popQuadraticModule` coincides with `P.popFeasibleSet`. -/
@[simp, grind =] theorem basicClosedSet_popQuadraticModule (P : SemialgebraicPOP σ ιEq ιIneq) :
    basicClosedSet (P.popQuadraticModule : Set (MvPolynomial σ ℝ)) = P.popFeasibleSet := by
  rw [popQuadraticModule_def, basicClosedSet_quadraticModuleClosure]
  ext x
  rw [basicClosedSet_def, Set.mem_ofPred_eq, mem_popFeasibleSet_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ le_antisymm ?_ ?_, fun j ↦ hx _ (Or.inl (Or.inl ⟨j, rfl⟩))⟩
    · have hneg := hx (-P.eqCon i) (Or.inr ⟨i, rfl⟩)
      rw [map_neg] at hneg
      linarith
    · exact hx (P.eqCon i) (Or.inl (Or.inr ⟨i, rfl⟩))
  · rintro ⟨heq, hineq⟩ f hf
    rcases hf with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hineq j
    · simp [heq i]
    · simp [heq i]

/-- The extended-real global infimum `inf_{x ∈ K} P.obj(x)` of `P` in `EReal`. -/
noncomputable def popInf (P : SemialgebraicPOP σ ιEq ιIneq) : EReal :=
  sInf ((fun x : σ → ℝ ↦ (eval x P.obj : EReal)) '' P.popFeasibleSet)

theorem popInf_def (P : SemialgebraicPOP σ ιEq ιIneq) :
    P.popInf = sInf ((fun x : σ → ℝ ↦ (eval x P.obj : EReal)) '' P.popFeasibleSet) := by rfl

/-- Every feasible point `x ∈ P.popFeasibleSet` bounds `P.popInf` from above. -/
theorem popInf_le_of_mem {P : SemialgebraicPOP σ ιEq ιIneq} {x : σ → ℝ}
    (hx : x ∈ P.popFeasibleSet) : P.popInf ≤ (eval x P.obj : EReal) := by
  rw [popInf_def]
  exact sInf_le ⟨x, hx, rfl⟩

/-- `b ≤ P.popInf` holds if and only if `b` bounds `(eval x P.obj : EReal)` below on
`P.popFeasibleSet`. -/
theorem le_popInf_iff {P : SemialgebraicPOP σ ιEq ιIneq} {b : EReal} :
    b ≤ P.popInf ↔ ∀ x ∈ P.popFeasibleSet, b ≤ (eval x P.obj : EReal) := by
  rw [popInf_def, le_sInf_iff]
  constructor
  · intro hb x hx
    exact hb _ ⟨x, hx, rfl⟩
  · rintro hb _ ⟨x, hx, rfl⟩
    exact hb x hx

/-! ### Order-`κ` Lasserre moment-SDP relaxations -/

/-- Order-`κ` Lasserre moment-SDP relaxation feasibility of a linear functional
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` for `P`: unit mass `L 1 = 1`, positive semidefinite moment matrix
`momentMatrix κ L`, positive semidefinite localizing matrices for all inequality constraints, and
vanishing against polynomials up to degree `2 * (κ - polyHalfDegree (P.eqCon i))` for all equality
constraints. -/
def IsMomentSDPRelaxFeasible (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ (momentMatrix κ L).PosSemidef ∧
    (∀ j : ιIneq,
      (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j) L).PosSemidef) ∧
    (∀ i : ιEq, ∀ q : MvPolynomial σ ℝ,
      q.totalDegree ≤ 2 * (κ - polyHalfDegree (P.eqCon i)) → L (P.eqCon i * q) = 0)

theorem isMomentSDPRelaxFeasible_def (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    P.IsMomentSDPRelaxFeasible κ L =
      (L 1 = 1 ∧ (momentMatrix κ L).PosSemidef ∧
        (∀ j : ιIneq,
          (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j) L).PosSemidef) ∧
        (∀ i : ιEq, ∀ q : MvPolynomial σ ℝ,
          q.totalDegree ≤ 2 * (κ - polyHalfDegree (P.eqCon i)) → L (P.eqCon i * q) = 0)) := by rfl

@[simp, grind =] theorem isMomentSDPRelaxFeasible_iff {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    P.IsMomentSDPRelaxFeasible κ L ↔
      L 1 = 1 ∧ (momentMatrix κ L).PosSemidef ∧
        (∀ j : ιIneq,
          (localizingMatrix (κ - polyHalfDegree (P.ineqCon j)) (P.ineqCon j) L).PosSemidef) ∧
        (∀ i : ιEq, ∀ q : MvPolynomial σ ℝ,
          q.totalDegree ≤ 2 * (κ - polyHalfDegree (P.eqCon i)) → L (P.eqCon i * q) = 0) := by rfl

/-- Point evaluation `(aeval x).toLinearMap` at any `x ∈ P.popFeasibleSet` is feasible for the
order-`κ` Lasserre moment-SDP relaxation at every order `κ`. -/
theorem isMomentSDPRelaxFeasible_eval [Finite σ] {P : SemialgebraicPOP σ ιEq ιIneq}
    {x : σ → ℝ} (hx : x ∈ P.popFeasibleSet) (κ : ℕ) :
    P.IsMomentSDPRelaxFeasible κ (aeval x).toLinearMap := by
  rw [mem_popFeasibleSet_iff] at hx
  rw [isMomentSDPRelaxFeasible_iff]
  refine ⟨by simp, posSemidef_momentMatrix_eval κ x,
    fun j ↦ posSemidef_localizingMatrix_eval_of_nonneg _ (hx.2 j), fun i q _ ↦ ?_⟩
  simp [hx.1 i]

/-- Principal-submatrix monotonicity of positive semidefinite localizing matrices. -/
private lemma posSemidef_localizingMatrix_mono [Finite σ] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (h : (localizingMatrix d₂ g L).PosSemidef) :
    (localizingMatrix d₁ g L).PosSemidef := by
  rw [posSemidef_localizingMatrix_iff] at h ⊢
  exact fun p hp ↦ h p (hp.mono hd)

/-- Decreasing the relaxation order from `κ₂` to `κ₁ ≤ κ₂` preserves Lasserre moment-SDP
feasibility. -/
theorem isMomentSDPRelaxFeasible_mono [Finite σ] {P : SemialgebraicPOP σ ιEq ιIneq}
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : P.IsMomentSDPRelaxFeasible κ₂ L) :
    P.IsMomentSDPRelaxFeasible κ₁ L := by
  rw [isMomentSDPRelaxFeasible_iff] at hL ⊢
  rcases hL with ⟨h1, hM, hloc, heq⟩
  refine ⟨h1, ?_, fun j ↦ ?_, fun i q hq ↦ ?_⟩
  · rw [← localizingMatrix_one] at hM ⊢
    exact posSemidef_localizingMatrix_mono hκ hM
  · exact posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hκ _) (hloc j)
  · exact heq i q (hq.trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hκ _)))

/-- The order-`κ` Lasserre moment-SDP optimal value `inf {L(P.obj) | IsMomentSDPRelaxFeasible κ L}`
in `EReal`. -/
noncomputable def lasserreInf (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) : EReal :=
  sInf ((fun L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ ↦ (L P.obj : EReal)) ''
    {L | P.IsMomentSDPRelaxFeasible κ L})

theorem lasserreInf_def (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) :
    P.lasserreInf κ =
      sInf ((fun L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ ↦ (L P.obj : EReal)) ''
        {L | P.IsMomentSDPRelaxFeasible κ L}) := by rfl

/-- Every order-`κ` feasible functional `L` bounds `P.lasserreInf κ` from above. -/
theorem lasserreInf_le_of_feasible {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : P.IsMomentSDPRelaxFeasible κ L) :
    P.lasserreInf κ ≤ (L P.obj : EReal) := by
  rw [lasserreInf_def]
  exact sInf_le ⟨L, hL, rfl⟩

/-- `b ≤ P.lasserreInf κ` holds if and only if `b ≤ (L P.obj : EReal)` for every order-`κ`
moment-SDP feasible functional `L`. -/
theorem le_lasserreInf_iff {P : SemialgebraicPOP σ ιEq ιIneq} {κ : ℕ} {b : EReal} :
    b ≤ P.lasserreInf κ ↔
      ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, P.IsMomentSDPRelaxFeasible κ L → b ≤ (L P.obj : EReal) := by
  rw [lasserreInf_def, le_sInf_iff]
  constructor
  · intro hb L hL
    exact hb _ ⟨L, hL, rfl⟩
  · rintro hb _ ⟨L, hL, rfl⟩
    exact hb L hL

/-- **Weak Duality**: at every relaxation order `κ`, `P.lasserreInf κ ≤ P.popInf`. -/
theorem lasserreInf_le_popInf [Finite σ] (P : SemialgebraicPOP σ ιEq ιIneq) (κ : ℕ) :
    P.lasserreInf κ ≤ P.popInf := by
  rw [le_popInf_iff]
  intro x hx
  have hfeas := P.isMomentSDPRelaxFeasible_eval hx κ
  simpa using P.lasserreInf_le_of_feasible hfeas

/-- **Monotonicity of the Lasserre Hierarchy**: `P.lasserreInf κ₁ ≤ P.lasserreInf κ₂` for all
`κ₁ ≤ κ₂`. -/
theorem lasserreInf_mono [Finite σ] (P : SemialgebraicPOP σ ιEq ιIneq)
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    P.lasserreInf κ₁ ≤ P.lasserreInf κ₂ := by
  rw [le_lasserreInf_iff]
  intro L hL
  exact P.lasserreInf_le_of_feasible (P.isMomentSDPRelaxFeasible_mono hκ hL)

end Basic

/-! ### Asymptotic convergence under Putinar's Archimedean condition -/

section ArchimedeanConvergence

/-- Any element of `P.popQuadraticModule` admits a finite relaxation threshold `κ` above which
every order-`κ` moment-SDP feasible functional evaluates nonnegatively on it. -/
theorem exists_order_forall_eval_nonneg_of_mem_popQuadraticModule
    {σ ιEq ιIneq : Type*} [Finite σ] {P : SemialgebraicPOP σ ιEq ιIneq}
    {f : MvPolynomial σ ℝ} (hf : f ∈ P.popQuadraticModule) :
    ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      P.IsMomentSDPRelaxFeasible κ L → 0 ≤ L f := by
  rw [popQuadraticModule_def, AddSubmonoid.quadraticModuleClosure_def] at hf
  induction hf using AddSubmonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩
    · refine ⟨a.totalDegree, fun κ hκ L hL ↦ ?_⟩
      exact (posSemidef_momentMatrix_iff.mp (isMomentSDPRelaxFeasible_iff.mp hL).2.1)
        (a ^ 2) (isBoundedDegreeSOS_sq hκ)
    · rcases hg with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · refine ⟨a.totalDegree + polyHalfDegree (P.ineqCon j), fun κ hκ L hL ↦ ?_⟩
        have hloc := (isMomentSDPRelaxFeasible_iff.mp hL).2.2.1 j
        have ha : a.totalDegree ≤ κ - polyHalfDegree (P.ineqCon j) := by omega
        rw [mul_comm]
        exact (posSemidef_localizingMatrix_iff.mp hloc) (a ^ 2) (isBoundedDegreeSOS_sq ha)
      · refine ⟨a.totalDegree + polyHalfDegree (P.eqCon i), fun κ hκ L hL ↦ ?_⟩
        have heq := (isMomentSDPRelaxFeasible_iff.mp hL).2.2.2 i (a ^ 2) <|
          (totalDegree_pow a 2).trans (by omega)
        rw [mul_comm, heq]
      · refine ⟨a.totalDegree + polyHalfDegree (P.eqCon i), fun κ hκ L hL ↦ ?_⟩
        have heq := (isMomentSDPRelaxFeasible_iff.mp hL).2.2.2 i (a ^ 2) <|
          (totalDegree_pow a 2).trans (by omega)
        rw [mul_neg, map_neg, mul_comm, heq, neg_zero]
  | zero =>
    exact ⟨0, fun _ _ L _ ↦ by simp⟩
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨κ₁, h₁⟩
    rcases ih₂ with ⟨κ₂, h₂⟩
    refine ⟨max κ₁ κ₂, fun κ hκ L hL ↦ ?_⟩
    rw [map_add]
    exact add_nonneg (h₁ κ ((le_max_left _ _).trans hκ) L hL)
      (h₂ κ ((le_max_right _ _).trans hκ) L hL)

/-- **Lasserre Hierarchy Convergence Theorem**: over finite variable type `[Finite σ]` (with
arbitrary equality and inequality index types `ιEq` and `ιIneq`), if `P.popFeasibleSet` is nonempty
and `P.popQuadraticModule` is Archimedean, then the sequence of moment-SDP lower bounds
`P.lasserreInf κ` converges monotonically to `P.popInf` as `κ → ∞`. -/
theorem tendsto_lasserreInf_of_isArchimedean {σ ιEq ιIneq : Type*} [Finite σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) (hfeas : P.popFeasibleSet.Nonempty)
    (harch : P.popQuadraticModule.IsArchimedeanQuadraticModule) :
    Filter.Tendsto P.lasserreInf Filter.atTop (𝓝 P.popInf) := by
  have hK_compact : IsCompact P.popFeasibleSet := by
    rw [← P.basicClosedSet_popQuadraticModule]
    exact harch.isCompact_basicClosedSet
  have hcont : Continuous (fun x : σ → ℝ ↦ eval x P.obj) := continuous_eval P.obj
  obtain ⟨x_min, hx_min, hmin_le⟩ :=
    hK_compact.exists_isMinOn hfeas hcont.continuousOn
  let f_star : ℝ := eval x_min P.obj
  have hpop_eq : P.popInf = (f_star : EReal) := by
    refine le_antisymm (P.popInf_le_of_mem hx_min) (P.le_popInf_iff.mpr fun x hx ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (hmin_le hx)
  have hmono : Monotone P.lasserreInf := fun κ₁ κ₂ hκ ↦ P.lasserreInf_mono hκ
  have hsup_eq : (⨆ κ : ℕ, P.lasserreInf κ) = P.popInf := by
    refine le_antisymm (iSup_le fun κ ↦ P.lasserreInf_le_popInf κ) ?_
    rw [hpop_eq]
    by_contra hlt
    push Not at hlt
    have hsup_lt : (⨆ κ : ℕ, P.lasserreInf κ) < (f_star : EReal) := hlt
    obtain ⟨c, hsup_c, hc_f⟩ := EReal.exists_between_coe_real hsup_lt
    have hc_real : c < f_star := EReal.coe_lt_coe_iff.mp hc_f
    let ε : ℝ := (f_star - c) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hpos_on_K : ∀ x ∈ basicClosedSet (P.popQuadraticModule : Set (MvPolynomial σ ℝ)),
        0 < eval x (P.obj - C (f_star - ε)) := by
      rw [P.basicClosedSet_popQuadraticModule]
      intro x hx
      have hfx : f_star ≤ eval x P.obj := hmin_le hx
      simp only [map_sub, eval_C]
      linarith
    have hmem : P.obj - C (f_star - ε) ∈ P.popQuadraticModule :=
      MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch hpos_on_K
    obtain ⟨κ₀, hκ₀⟩ := exists_order_forall_eval_nonneg_of_mem_popQuadraticModule hmem
    have hle_lasserre : ((f_star - ε : ℝ) : EReal) ≤ P.lasserreInf κ₀ := by
      rw [le_lasserreInf_iff]
      intro L hL
      have hnonneg := hκ₀ κ₀ le_rfl L hL
      have hL1 : L 1 = 1 := (isMomentSDPRelaxFeasible_iff.mp hL).1
      have hLC : L (C (f_star - ε)) = f_star - ε := by
        rw [show (C (f_star - ε) : MvPolynomial σ ℝ) = (f_star - ε) • (1 : MvPolynomial σ ℝ) by
          rw [smul_eq_C_mul, mul_one], map_smul, hL1, smul_eq_mul, mul_one]
      rw [map_sub, hLC] at hnonneg
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hle_sup : ((f_star - ε : ℝ) : EReal) ≤ ⨆ κ : ℕ, P.lasserreInf κ :=
      hle_lasserre.trans (le_iSup P.lasserreInf κ₀)
    have hc_lt_fε : (c : EReal) < ((f_star - ε : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)
    exact not_lt_of_ge hle_sup (hsup_c.trans hc_lt_fε)
  rw [← hsup_eq]
  exact tendsto_atTop_iSup hmono

end ArchimedeanConvergence

/-! ### Finite-order exactness and global minimizer extraction under flatness -/

section FlatExtraction

/-- **Curto–Fialkow Flatness and Feasible Support Extraction**: over finitely many variables
`[Finite σ]`, suppose `κ₀ ≤ κ'`, `κ' ≤ κ`, every equality and inequality constraint has
`polyHalfDegree ≤ κ₀`, `L` is feasible for the order-`κ` Lasserre moment-SDP relaxation, and
`IsFlatMomentMatrix κ' κ₀ L` holds. Then there exist `r = (momentMatrix κ' L).rank` pairwise
distinct points `pts : Fin r → σ → ℝ` in `P.popFeasibleSet` with strictly positive weights summing
to `1` representing `L` on all polynomials of total degree at most `2 * κ'`. -/
theorem exists_feasible_atoms_of_isFlatMomentMatrix {σ ιEq ιIneq : Type*} [Finite σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) {κ κ' κ₀ : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hκ₀' : κ₀ ≤ κ') (hκ' : κ' ≤ κ)
    (heq_deg : ∀ i, polyHalfDegree (P.eqCon i) ≤ κ₀)
    (hineq_deg : ∀ j, polyHalfDegree (P.ineqCon j) ≤ κ₀)
    (hfeas : P.IsMomentSDPRelaxFeasible κ L)
    (hflat : IsFlatMomentMatrix κ' κ₀ L) :
    let r := (momentMatrix κ' L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧
      (∀ k, 0 < w k) ∧
      ∑ k, w k = 1 ∧
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * κ' → L p = ∑ k, w k * eval (pts k) p) ∧
      (∀ k, pts k ∈ P.popFeasibleSet) := by
  let : Fintype σ := Fintype.ofFinite σ
  have hfeas' : P.IsMomentSDPRelaxFeasible κ' L := P.isMomentSDPRelaxFeasible_mono hκ' hfeas
  rcases isMomentSDPRelaxFeasible_iff.mp hfeas' with ⟨hL1, hPSD', hloc', heq'⟩
  obtain ⟨pts, w, interp, hpts_inj, hw_pos, hw_sum1, -, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD' hflat
  refine ⟨pts, w, hpts_inj, hw_pos, hw_sum1.trans hL1, hrep, fun k ↦ ?_⟩
  rw [mem_popFeasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · exact eval_eq_zero_of_forall_mul_eq_zero hκ₀' (heq_deg i)
      (totalDegree_le_two_mul_polyHalfDegree (P.eqCon i)) hw_pos hrep hinterp_deg
      hinterp_eval (heq' i) k
  · exact eval_nonneg_of_posSemidef_localizingMatrix hκ₀' (hineq_deg j)
      (totalDegree_le_two_mul_polyHalfDegree (P.ineqCon j)) hw_pos hrep hinterp_deg
      hinterp_eval (hloc' j) k

/-- **Curto–Fialkow Flatness and Global Minimizer Extraction (Henrion–Lasserre)**: over finitely
many variables `[Finite σ]`, suppose `κ₀ ≤ κ'`, `κ' ≤ κ`, every equality and inequality constraint
has `polyHalfDegree ≤ κ₀`, `P.obj.totalDegree ≤ 2 * κ'`, `L` is an optimal solution of the order-`κ`
Lasserre moment-SDP relaxation (`P.IsMomentSDPRelaxFeasible κ L` and
`(L P.obj : EReal) ≤ P.lasserreInf κ`), and `IsFlatMomentMatrix κ' κ₀ L` holds (which in particular
includes `1 ≤ κ₀`). Then `P.lasserreInf κ` and `P.popInf` both equal `(L P.obj : EReal)` (so the
order-`κ` relaxation is exact), and there exist `r = (momentMatrix κ' L).rank` pairwise distinct
global minimizers `pts : Fin r → σ → ℝ` in `P.popFeasibleSet` with strictly positive weights
summing to `1` representing `L` up to degree `2 * κ'`. -/
theorem eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix {σ ιEq ιIneq : Type*} [Finite σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) {κ κ' κ₀ : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hκ₀' : κ₀ ≤ κ') (hκ' : κ' ≤ κ)
    (heq_deg : ∀ i, polyHalfDegree (P.eqCon i) ≤ κ₀)
    (hineq_deg : ∀ j, polyHalfDegree (P.ineqCon j) ≤ κ₀)
    (hobj_deg : P.obj.totalDegree ≤ 2 * κ')
    (hfeas : P.IsMomentSDPRelaxFeasible κ L)
    (hopt : (L P.obj : EReal) ≤ P.lasserreInf κ)
    (hflat : IsFlatMomentMatrix κ' κ₀ L) :
    P.lasserreInf κ = (L P.obj : EReal) ∧
      P.popInf = (L P.obj : EReal) ∧
      let r := (momentMatrix κ' L).rank
      ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
        Function.Injective pts ∧
        (∀ k, 0 < w k) ∧
        ∑ k, w k = 1 ∧
        (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * κ' → L p = ∑ k, w k * eval (pts k) p) ∧
        (∀ k, pts k ∈ P.popFeasibleSet) ∧
        (∀ k, eval (pts k) P.obj = L P.obj) ∧
        (∀ k, ∀ x ∈ P.popFeasibleSet, eval (pts k) P.obj ≤ eval x P.obj) := by
  have hfeas' : P.IsMomentSDPRelaxFeasible κ' L := P.isMomentSDPRelaxFeasible_mono hκ' hfeas
  have hL1 : L 1 = 1 := (isMomentSDPRelaxFeasible_iff.mp hfeas').1
  obtain ⟨pts, w, hpts_inj, hw_pos, hw_sum, hrep, hpts_feas⟩ :=
    P.exists_feasible_atoms_of_isFlatMomentMatrix hκ₀' hκ' heq_deg hineq_deg hfeas hflat
  have hL_obj : L P.obj = ∑ k, w k * eval (pts k) P.obj := hrep P.obj hobj_deg
  have hlasserre_eq : P.lasserreInf κ = (L P.obj : EReal) :=
    le_antisymm (P.lasserreInf_le_of_feasible hfeas) hopt
  have hL_le_pop : (L P.obj : EReal) ≤ P.popInf :=
    hopt.trans (P.lasserreInf_le_popInf κ)
  have hL_le_eval : ∀ x ∈ P.popFeasibleSet, L P.obj ≤ eval x P.obj := fun x hx ↦
    EReal.coe_le_coe_iff.mp (hL_le_pop.trans (P.popInf_le_of_mem hx))
  have hpts_ge : ∀ k, L P.obj ≤ eval (pts k) P.obj := fun k ↦ hL_le_eval (pts k) (hpts_feas k)
  have hsum_zero : ∑ k, w k * (eval (pts k) P.obj - L P.obj) = 0 := by
    calc ∑ k, w k * (eval (pts k) P.obj - L P.obj)
        = (∑ k, w k * eval (pts k) P.obj) - (∑ k, w k) * L P.obj := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [← hL_obj, hw_sum, one_mul, sub_self]
  have hpts_obj : ∀ k, eval (pts k) P.obj = L P.obj := fun k ↦ by
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hw_pos j).le (sub_nonneg.mpr (hpts_ge j))).mp hsum_zero k (Finset.mem_univ k)
    have hsub := (mul_eq_zero.mp hall_zero).resolve_left (hw_pos k).ne'
    linarith
  have hr_pos : 1 ≤ (momentMatrix κ' L).rank := one_le_rank_momentMatrix_of_map_one hL1
  let k₀ : Fin (momentMatrix κ' L).rank := ⟨0, hr_pos⟩
  have hpop_eq : P.popInf = (L P.obj : EReal) := by
    refine le_antisymm ?_ hL_le_pop
    rw [← hpts_obj k₀]
    exact P.popInf_le_of_mem (hpts_feas k₀)
  refine ⟨hlasserre_eq, hpop_eq, pts, w, hpts_inj, hw_pos, hw_sum, hrep, hpts_feas, hpts_obj,
    fun k x hx ↦ ?_⟩
  rw [hpts_obj k]
  exact hL_le_eval x hx

end FlatExtraction

end SemialgebraicPOP

/-! ### Concrete `Fin 2` flat-extraction and non-flat relaxation witnesses -/

section Witnesses

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [show -p = (-1 : ℝ) • p by simp]
  exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) p

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} {m : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) :
    (p - q).totalDegree ≤ m := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp ((totalDegree_neg_eq q).trans hq))

/-- Nontrivial two-well semialgebraic POP on `Fin 2 → ℝ` minimizing
`(X 0 * (X 0 - 1)) ^ 2 + X 1 ^ 2` subject to the equality `X 1 = 0` and ball inequality
`2 - X 0 ^ 2 - X 1 ^ 2 ≥ 0`, with global minimizers `(0, 0)` and `(1, 0)` of value `0`. -/
noncomputable def twoWellPOPFin2 : SemialgebraicPOP (Fin 2) Unit Unit where
  obj := (X 0 * (X 0 - 1)) ^ 2 + X 1 ^ 2
  eqCon _ := X 1
  ineqCon _ := C 2 - X 0 ^ 2 - X 1 ^ 2

theorem twoWellPOPFin2_def :
    twoWellPOPFin2 =
      SemialgebraicPOP.mk ((X 0 * (X 0 - 1)) ^ 2 + X 1 ^ 2)
        (fun _ ↦ X 1) (fun _ ↦ C 2 - X 0 ^ 2 - X 1 ^ 2) := by rfl

@[simp, grind =] theorem twoWellPOPFin2_obj :
    twoWellPOPFin2.obj = (X 0 * (X 0 - 1)) ^ 2 + X 1 ^ 2 := by rfl

@[simp, grind =] theorem twoWellPOPFin2_eqCon (u : Unit) :
    twoWellPOPFin2.eqCon u = X 1 := by rfl

@[simp, grind =] theorem twoWellPOPFin2_ineqCon (u : Unit) :
    twoWellPOPFin2.ineqCon u = C 2 - X 0 ^ 2 - X 1 ^ 2 := by rfl

private lemma polyHalfDegree_twoWellPOPFin2_eqCon (u : Unit) :
    polyHalfDegree (twoWellPOPFin2.eqCon u) ≤ 1 := by
  rw [twoWellPOPFin2_eqCon, polyHalfDegree_le_iff]
  have hX : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X 1
  omega

private lemma polyHalfDegree_twoWellPOPFin2_ineqCon (u : Unit) :
    polyHalfDegree (twoWellPOPFin2.ineqCon u) ≤ 1 := by
  rw [twoWellPOPFin2_ineqCon, polyHalfDegree_le_iff]
  have hsq : ∀ i : Fin 2, ((X i : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 * 1 := fun i ↦ by
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hX : (X i : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X i
    omega
  refine totalDegree_sub_le (totalDegree_sub_le ?_ (hsq 0)) (hsq 1)
  simp

private lemma totalDegree_twoWellPOPFin2_quadFactor :
    ((X 0 : MvPolynomial (Fin 2) ℝ) * (X 0 - 1)).totalDegree ≤ 2 := by
  have hX : (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have h1 : (1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  have hsub : ((X 0 : MvPolynomial (Fin 2) ℝ) - 1).totalDegree ≤ 1 :=
    totalDegree_sub_le hX h1
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  omega

private lemma totalDegree_twoWellPOPFin2_obj :
    twoWellPOPFin2.obj.totalDegree ≤ 2 * 2 := by
  rw [twoWellPOPFin2_obj]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have h := totalDegree_twoWellPOPFin2_quadFactor
    omega
  · refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hX : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X 1
    omega

/-- Positive non-vacuity witness on `Fin 2`: the equal-weight two-atom functional
`L = (1/2) δ_{(0,0)} + (1/2) δ_{(1,0)}` is optimal and rank-`2` flat (`IsFlatMomentMatrix 2 1 L`)
for `twoWellPOPFin2` at order `κ = 2`, certifying `lasserreInf 2 = popInf = 0` and extracting two
distinct global minimizers in `popFeasibleSet`. -/
theorem exists_flat_globalMin_extraction_twoWellPOPFin2 :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • (aeval (![0, 0] : Fin 2 → ℝ)).toLinearMap +
        (1 / 2 : ℝ) • (aeval (![1, 0] : Fin 2 → ℝ)).toLinearMap
    twoWellPOPFin2.IsMomentSDPRelaxFeasible 2 L ∧
      IsFlatMomentMatrix 2 1 L ∧
      (momentMatrix 2 L).rank = 2 ∧
      twoWellPOPFin2.lasserreInf 2 = 0 ∧
      twoWellPOPFin2.popInf = 0 ∧
      ∃ (pts : Fin (momentMatrix 2 L).rank → Fin 2 → ℝ)
        (w : Fin (momentMatrix 2 L).rank → ℝ),
        Function.Injective pts ∧
        (∀ k, 0 < w k) ∧
        ∑ k, w k = 1 ∧
        (∀ k, pts k ∈ twoWellPOPFin2.popFeasibleSet) ∧
        (∀ k, eval (pts k) twoWellPOPFin2.obj = 0) := by
  intro L
  have hx0 : (![0, 0] : Fin 2 → ℝ) ∈ twoWellPOPFin2.popFeasibleSet := by
    rw [SemialgebraicPOP.mem_popFeasibleSet_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by norm_num⟩
  have hx1 : (![1, 0] : Fin 2 → ℝ) ∈ twoWellPOPFin2.popFeasibleSet := by
    rw [SemialgebraicPOP.mem_popFeasibleSet_iff]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by norm_num⟩
  have hfeas0 := twoWellPOPFin2.isMomentSDPRelaxFeasible_eval hx0 2
  have hfeas1 := twoWellPOPFin2.isMomentSDPRelaxFeasible_eval hx1 2
  have hfeasL : twoWellPOPFin2.IsMomentSDPRelaxFeasible 2 L := by
    rw [SemialgebraicPOP.isMomentSDPRelaxFeasible_iff] at hfeas0 hfeas1 ⊢
    refine ⟨?_, ?_, fun u ↦ ?_, fun u q hq ↦ ?_⟩
    · simp only [L, LinearMap.add_apply, LinearMap.smul_apply, hfeas0.1, hfeas1.1, smul_eq_mul]
      norm_num
    · simp only [L, momentMatrix_add, momentMatrix_smul]
      exact (hfeas0.2.1.smul (by norm_num)).add (hfeas1.2.1.smul (by norm_num))
    · simp only [L, localizingMatrix_add_map, localizingMatrix_smul_map]
      exact ((hfeas0.2.2.1 u).smul (by norm_num)).add ((hfeas1.2.2.1 u).smul (by norm_num))
    · simp only [L, LinearMap.add_apply, LinearMap.smul_apply, hfeas0.2.2.2 u q hq,
        hfeas1.2.2.2 u q hq, smul_zero, add_zero]
  have hL_obj : L twoWellPOPFin2.obj = 0 := by
    simp [L, twoWellPOPFin2_obj]
  have hSOS_obj : IsBoundedDegreeSOS 2 twoWellPOPFin2.obj := by
    rw [twoWellPOPFin2_obj]
    refine (isBoundedDegreeSOS_sq totalDegree_twoWellPOPFin2_quadFactor).add
      (isBoundedDegreeSOS_sq ?_)
    have hX : (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 := MvPolynomial.totalDegree_X 1
    omega
  have hopt : (L twoWellPOPFin2.obj : EReal) ≤ twoWellPOPFin2.lasserreInf 2 := by
    rw [hL_obj, EReal.coe_zero, SemialgebraicPOP.le_lasserreInf_iff]
    intro L' hL'
    have hnonneg : 0 ≤ L' twoWellPOPFin2.obj :=
      (posSemidef_momentMatrix_iff.mp (SemialgebraicPOP.isMomentSDPRelaxFeasible_iff.mp hL').2.1)
        twoWellPOPFin2.obj hSOS_obj
    exact EReal.coe_nonneg.mpr hnonneg
  obtain ⟨hflat, hrank⟩ := isFlatMomentMatrix_two_atoms_fin2
  obtain ⟨hlasserre, hpop, pts, w, hinj, hw_pos, hw_sum, -, hpts_feas, hpts_obj, -⟩ :=
    twoWellPOPFin2.eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix (by omega) le_rfl
      polyHalfDegree_twoWellPOPFin2_eqCon polyHalfDegree_twoWellPOPFin2_ineqCon
      totalDegree_twoWellPOPFin2_obj hfeasL hopt hflat
  rw [hL_obj, EReal.coe_zero] at hlasserre hpop
  exact ⟨hfeasL, hflat, hrank, hlasserre, hpop, pts, w, hinj, hw_pos, hw_sum, hpts_feas,
    fun k ↦ (hpts_obj k).trans hL_obj⟩

/-- Negative non-tautology witness on `Fin 2`: there exists a truncated Riesz functional `L` with
`L 1 = 1` and `(momentMatrix 2 L).PosSemidef` of rank `2` (and `(momentMatrix 1 L).rank = 1`) that
is feasible for the unconstrained order-`2` moment-SDP relaxation on `Fin 2`, yet refutes
`IsFlatMomentMatrix 2 1 L`. -/
theorem exists_nonflat_momentSDPRelaxFeasible_fin2 :
    let P : SemialgebraicPOP (Fin 2) Empty Empty :=
      SemialgebraicPOP.mk (X 0 ^ 4) Empty.elim Empty.elim
    ∃ L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ,
      P.IsMomentSDPRelaxFeasible 2 L ∧
      (momentMatrix 2 L).rank = 2 ∧
      (momentMatrix 1 L).rank = 1 ∧
      ¬ IsFlatMomentMatrix 2 1 L := by
  intro P
  obtain ⟨y, hL1, hPSD, hr2, hr1, hnotflat⟩ := not_isFlatMomentMatrix_nonflat_psd_fin2
  refine ⟨truncatedRieszMap 2 y, ?_, hr2, hr1, hnotflat⟩
  rw [SemialgebraicPOP.isMomentSDPRelaxFeasible_iff]
  exact ⟨hL1, hPSD, fun j ↦ j.elim, fun i ↦ i.elim⟩

end Witnesses

end Optimization.SumOfSquares

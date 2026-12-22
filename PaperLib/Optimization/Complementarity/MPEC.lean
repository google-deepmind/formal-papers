module

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Mathematical Programs with Equilibrium Constraints (MPEC)

Core reusable definitions and constraint qualification infrastructure for mathematical programs with
equilibrium constraints (MPECs) on real normed spaces and complete inner product spaces:

1. **Positive linear independence (`Optimization.PositiveLinearIndependent`)**: conic-linear
   independence of a nonnegatively weighted family `vA` and an unrestricted family `vB`,
   finite-sum equivalence, linear independence of `vB`, linear-equivalence invariance, and
   quantitative coercive norm lower bounds on finite-dimensional cones.
2. **MPEC programs, active index partition, CQs, stationarity, and Scholtes relaxation**:
   `Optimization.MPEC`, `IsFeasible`, `feasibleSet`, active index sets (`igSet`, `iGSet`, `iHSet`,
   `iGHSet`), `HasMPECMFCQ`, `HasRelaxedMPECMFCQ`, `IsWStationary`, `IsCStationary`, and the
   global Scholtes NLP relaxation `scholtesRelaxation`.
3. **Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses**: positive MPEC-MFCQ/C-stationarity witness
   with nonempty biactive set, and a feasible W-stationary non-C-stationary witness failing
   MPEC-MFCQ.

## References

* Yaru Qian, Qingna Li, Alain Zemkoho, *Global relaxation-based LP-Newton method for multiple
  hyperparameter selection in support vector classification with feature selection*,
  arXiv:2312.10848 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Optimization

/-! ### 1. Positive Linear Independence -/

section PositiveLinearIndependence

/-- **Positive linear independence** of `(vA, vB)`: no nontrivial combination
`a.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0` exists with `a ≥ 0`
and `b` arbitrary. -/
@[expose]
def PositiveLinearIndependent {E ι₁ ι₂ : Type*} [AddCommMonoid E] [Module ℝ E]
    (vA : ι₁ → E) (vB : ι₂ → E) : Prop :=
  ∀ (a : ι₁ →₀ ℝ) (b : ι₂ →₀ ℝ), (∀ i, 0 ≤ a i) →
    a.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0 → a = 0 ∧ b = 0

/-- Definitional unfolding of `Optimization.PositiveLinearIndependent`. -/
theorem positiveLinearIndependent_def {E ι₁ ι₂ : Type*} [AddCommMonoid E] [Module ℝ E]
    (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB =
      (∀ (a : ι₁ →₀ ℝ) (b : ι₂ →₀ ℝ), (∀ i, 0 ≤ a i) →
        a.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0 → a = 0 ∧ b = 0) :=
  rfl

/-- Simp/grind equivalence unfolding `Optimization.PositiveLinearIndependent`. -/
@[simp, grind =] theorem positiveLinearIndependent_iff {E ι₁ ι₂ : Type*} [AddCommMonoid E]
    [Module ℝ E] (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB ↔
      ∀ (a : ι₁ →₀ ℝ) (b : ι₂ →₀ ℝ), (∀ i, 0 ≤ a i) →
        a.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0 → a = 0 ∧ b = 0 :=
  Iff.rfl

/-- Finite-index sum characterization of `Optimization.PositiveLinearIndependent`. -/
theorem positiveLinearIndependent_iff_fintype {E ι₁ ι₂ : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι₁] [Fintype ι₂] (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB ↔
      ∀ (a : ι₁ → ℝ) (b : ι₂ → ℝ), (∀ i, 0 ≤ a i) →
        (∑ i, a i • vA i) + (∑ j, b j • vB j) = 0 → a = 0 ∧ b = 0 := by
  constructor
  · intro h a b ha hsum
    let aF : ι₁ →₀ ℝ := Finsupp.equivFunOnFinite.symm a
    let bF : ι₂ →₀ ℝ := Finsupp.equivFunOnFinite.symm b
    have haF : ∀ i, 0 ≤ aF i := fun i ↦ ha i
    have hsumF : aF.sum (fun i c ↦ c • vA i) + bF.sum (fun j c ↦ c • vB j) = 0 := by
      simpa [aF, bF, Finsupp.sum_fintype] using hsum
    obtain ⟨ha0, hb0⟩ := h aF bF haF hsumF
    exact ⟨funext fun i ↦ congr_arg (fun f : ι₁ →₀ ℝ ↦ f i) ha0,
      funext fun j ↦ congr_arg (fun f : ι₂ →₀ ℝ ↦ f j) hb0⟩
  · intro h a b ha hsum
    have hsumF : (∑ i, a i • vA i) + (∑ j, b j • vB j) = 0 := by
      simpa [Finsupp.sum_fintype] using hsum
    obtain ⟨ha0, hb0⟩ := h a b ha hsumF
    exact ⟨Finsupp.ext fun i ↦ congr_fun ha0 i, Finsupp.ext fun j ↦ congr_fun hb0 j⟩

/-- Positive linear independence of `(vA, vB)` implies linear independence of `vB`. -/
theorem PositiveLinearIndependent.linearIndependent_right {E ι₁ ι₂ : Type*} [AddCommGroup E]
    [Module ℝ E] {vA : ι₁ → E} {vB : ι₂ → E} (h : PositiveLinearIndependent vA vB) :
    LinearIndependent ℝ vB := by
  rw [linearIndependent_iff]
  intro b hb
  have hsum : (0 : ι₁ →₀ ℝ).sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j) = 0 := by
    simpa [Finsupp.linearCombination_apply] using hb
  exact (h 0 b (fun _ ↦ le_rfl) hsum).2

/-- When `ι₁` is empty, `PositiveLinearIndependent vA vB` is equivalent to
`LinearIndependent ℝ vB`. -/
theorem positiveLinearIndependent_isEmpty_iff {E ι₁ ι₂ : Type*} [AddCommGroup E] [Module ℝ E]
    [IsEmpty ι₁] (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB ↔ LinearIndependent ℝ vB := by
  refine ⟨PositiveLinearIndependent.linearIndependent_right, fun h a b _ hsum ↦ ?_⟩
  have ha0 : a = 0 := Subsingleton.elim a 0
  rw [ha0, Finsupp.sum_zero_index, zero_add] at hsum
  exact ⟨ha0, (linearIndependent_iff.1 h) b (by simpa [Finsupp.linearCombination_apply] using hsum)⟩

/-- Specialization of `positiveLinearIndependent_isEmpty_iff` to
`vA = isEmptyElim : Empty → E`. -/
theorem positiveLinearIndependent_empty_iff {E ι₂ : Type*} [AddCommGroup E] [Module ℝ E]
    (vB : ι₂ → E) :
    PositiveLinearIndependent (isEmptyElim : Empty → E) vB ↔ LinearIndependent ℝ vB :=
  positiveLinearIndependent_isEmpty_iff isEmptyElim vB

/-- When `ι₂` is empty, `PositiveLinearIndependent vA vB` holds iff no nontrivial nonnegative
finitely supported combination of `vA` vanishes. -/
theorem positiveLinearIndependent_isEmpty_right_iff {E ι₁ ι₂ : Type*} [AddCommMonoid E]
    [Module ℝ E] [IsEmpty ι₂] (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB ↔
      ∀ (a : ι₁ →₀ ℝ), (∀ i, 0 ≤ a i) → a.sum (fun i c ↦ c • vA i) = 0 → a = 0 := by
  refine ⟨fun h a ha hsum ↦ ?_, fun h a b ha hsum ↦ ?_⟩
  · have hsum' : a.sum (fun i c ↦ c • vA i) + (0 : ι₂ →₀ ℝ).sum (fun j c ↦ c • vB j) = 0 := by
      simpa using hsum
    exact (h a 0 ha hsum').1
  · have hb0 : b = 0 := Subsingleton.elim b 0
    rw [hb0, Finsupp.sum_zero_index, add_zero] at hsum
    exact ⟨h a ha hsum, hb0⟩

/-- Specialization of `positiveLinearIndependent_isEmpty_right_iff` to
`vB = isEmptyElim : Empty → E`. -/
theorem positiveLinearIndependent_empty_right_iff {E ι₁ : Type*} [AddCommMonoid E] [Module ℝ E]
    (vA : ι₁ → E) :
    PositiveLinearIndependent vA (isEmptyElim : Empty → E) ↔
      ∀ (a : ι₁ →₀ ℝ), (∀ i, 0 ≤ a i) → a.sum (fun i c ↦ c • vA i) = 0 → a = 0 :=
  positiveLinearIndependent_isEmpty_right_iff vA isEmptyElim

/-- Finite-index characterization of `PositiveLinearIndependent vA vB` when `ι₂` is empty. -/
theorem positiveLinearIndependent_isEmpty_right_iff_fintype {E ι₁ ι₂ : Type*} [AddCommMonoid E]
    [Module ℝ E] [Fintype ι₁] [IsEmpty ι₂] (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent vA vB ↔
      ∀ (c : ι₁ → ℝ), (∀ i, 0 ≤ c i) → (∑ i, c i • vA i) = 0 → ∀ i, c i = 0 := by
  have : Fintype ι₂ := Fintype.ofIsEmpty
  rw [positiveLinearIndependent_iff_fintype]
  constructor
  · intro h c hc hsum i
    have hsum' : (∑ i, c i • vA i) + (∑ j : ι₂, (0 : ℝ) • vB j) = 0 := by simpa using hsum
    exact congr_fun (h c 0 hc hsum').1 i
  · intro h a b ha hsum
    have hb0 : b = 0 := funext fun j ↦ isEmptyElim j
    rw [hb0] at hsum
    have hsum' : ∑ i, a i • vA i = 0 := by simpa using hsum
    exact ⟨funext (h a ha hsum'), hb0⟩

/-- Positive linear independence is invariant under postcomposition with a linear equivalence. -/
theorem positiveLinearIndependent_comp_linearEquiv {E F ι₁ ι₂ : Type*} [AddCommMonoid E]
    [Module ℝ E] [AddCommMonoid F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (vA : ι₁ → E) (vB : ι₂ → E) :
    PositiveLinearIndependent (e ∘ vA) (e ∘ vB) ↔ PositiveLinearIndependent vA vB := by
  have heq : ∀ (a : ι₁ →₀ ℝ) (b : ι₂ →₀ ℝ),
      a.sum (fun i c ↦ c • (e ∘ vA) i) + b.sum (fun j c ↦ c • (e ∘ vB) j) =
        e (a.sum (fun i c ↦ c • vA i) + b.sum (fun j c ↦ c • vB j)) := fun a b ↦ by
    simp only [Function.comp_apply, map_add, map_finsuppSum, map_smul]
  constructor
  · intro h a b ha hsum
    exact h a b ha (by rw [heq, hsum, map_zero])
  · intro h a b ha hsum
    rw [heq] at hsum
    exact h a b ha (e.injective (by simpa using hsum))

/-- Quantitative stability bound for positive linear independence in a normed space with finite
index sets: there exists `c > 0` such that `c * (∑ i, a i + ∑ j, |b j|)` is bounded by the norm
of `(∑ i, a i • vA i) + (∑ j, b j • vB j)` whenever `0 ≤ a`. -/
theorem exists_pos_mul_le_norm_of_positiveLinearIndependent {E ι₁ ι₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι₁] [Fintype ι₂]
    {vA : ι₁ → E} {vB : ι₂ → E} (h : PositiveLinearIndependent vA vB) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ι₁ → ℝ) (b : ι₂ → ℝ), (∀ i, 0 ≤ a i) →
      c * ((∑ i, a i) + ∑ j, |b j|) ≤ ‖(∑ i, a i • vA i) + ∑ j, b j • vB j‖ := by
  let S : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
    {p | (∀ i, 0 ≤ p.1 i) ∧ (∑ i, p.1 i) + (∑ j, |p.2 j|) = 1}
  have hf : ∀ i : ι₁, Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.1 i) := fun i ↦
    (continuous_apply i).comp continuous_fst
  have hg : ∀ j : ι₂, Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.2 j) := fun j ↦
    (continuous_apply j).comp continuous_snd
  by_cases hSne : S.Nonempty
  · have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : (ι₁ → ℝ) × (ι₂ → ℝ) | ∀ i, 0 ≤ p.1 i} := by
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun i ↦ isClosed_le continuous_const (hf i)
      have h2 : IsClosed {p : (ι₁ → ℝ) × (ι₂ → ℝ) | (∑ i, p.1 i) + (∑ j, |p.2 j|) = 1} :=
        isClosed_eq ((continuous_finsetSum Finset.univ fun i _ ↦ hf i).add
          (continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp (hg j)))
          continuous_const
      exact h1.inter h2
    have hS_sub : S ⊆ Metric.closedBall (0 : (ι₁ → ℝ) × (ι₂ → ℝ)) 1 := fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
        have h1 : p.1 i ≤ ∑ i' : ι₁, p.1 i' :=
          Finset.single_le_sum (f := fun i' ↦ p.1 i') (fun i' _ ↦ hp.1 i') (Finset.mem_univ i)
        have h2 : 0 ≤ ∑ j' : ι₂, |p.2 j'| := Finset.sum_nonneg fun j' _ ↦ abs_nonneg _
        linarith [hp.2]
      · rw [Real.norm_eq_abs]
        have h1 : |p.2 j| ≤ ∑ j' : ι₂, |p.2 j'| :=
          Finset.single_le_sum (f := fun j' ↦ |p.2 j'|) (fun j' _ ↦ abs_nonneg _)
            (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ i' : ι₁, p.1 i' := Finset.sum_nonneg fun i' _ ↦ hp.1 i'
        linarith [hp.2]
    have hS_cpt : IsCompact S :=
      (isCompact_closedBall (0 : (ι₁ → ℝ) × (ι₂ → ℝ)) 1).of_isClosed_subset hS_closed hS_sub
    let Φ : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦ ‖(∑ i, p.1 i • vA i) + ∑ j, p.2 j • vB j‖
    have hΦ_cont : Continuous Φ := Continuous.norm
      ((continuous_finsetSum _ fun i _ ↦ (hf i).smul continuous_const).add
        (continuous_finsetSum _ fun j _ ↦ (hg j).smul continuous_const))
    obtain ⟨p₀, hp₀S, hp₀min⟩ := hS_cpt.exists_isMinOn hSne hΦ_cont.continuousOn
    have hp₀_pos : 0 < Φ p₀ := by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      obtain ⟨ha0, hb0⟩ := (positiveLinearIndependent_iff_fintype vA vB).1 h p₀.1 p₀.2 hp₀S.1 h0
      have hsum : (∑ i, p₀.1 i) + ∑ j, |p₀.2 j| = 0 := by simp [ha0, hb0]
      linarith [hp₀S.2]
    refine ⟨Φ p₀, hp₀_pos, fun a b ha ↦ ?_⟩
    let s : ℝ := (∑ i, a i) + ∑ j, |b j|
    have hs_nn : 0 ≤ s := add_nonneg (Finset.sum_nonneg fun i _ ↦ ha i)
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    rcases eq_or_lt_of_le hs_nn with hs0 | hspos
    · change Φ p₀ * s ≤ _; rw [← hs0, mul_zero]; exact norm_nonneg _
    · let p : (ι₁ → ℝ) × (ι₂ → ℝ) := (fun i ↦ s⁻¹ * a i, fun j ↦ s⁻¹ * b j)
      have hpS : p ∈ S := by
        refine ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hspos.le) (ha i), ?_⟩
        simp only [p, abs_mul, abs_of_nonneg (inv_nonneg.2 hspos.le), ← Finset.mul_sum]
        change s⁻¹ * (∑ i, a i) + s⁻¹ * (∑ j, |b j|) = 1
        rw [← mul_add]; exact inv_mul_cancel₀ hspos.ne'
      have hmin : Φ p₀ ≤ Φ p := hp₀min hpS
      have hΦp : Φ p = s⁻¹ * ‖(∑ i, a i • vA i) + ∑ j, b j • vB j‖ := by
        have hvec : (∑ i, (s⁻¹ * a i) • vA i) + ∑ j, (s⁻¹ * b j) • vB j =
            s⁻¹ • ((∑ i, a i • vA i) + ∑ j, b j • vB j) := by
          simp only [smul_add, Finset.smul_sum, smul_smul]
        change ‖(∑ i, (s⁻¹ * a i) • vA i) + ∑ j, (s⁻¹ * b j) • vB j‖ = _
        rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hspos.le)]
      rw [hΦp] at hmin
      simpa [s, mul_comm] using (le_inv_mul_iff₀ hspos).1 hmin
  · refine ⟨1, zero_lt_one, fun a b ha ↦ ?_⟩
    have hs0 : (∑ i, a i) + ∑ j, |b j| = 0 := by
      by_contra hne
      let s := (∑ i, a i) + ∑ j, |b j|
      have hspos : 0 < s := lt_of_le_of_ne
        (add_nonneg (Finset.sum_nonneg fun i _ ↦ ha i) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _))
        (Ne.symm hne)
      refine hSne ⟨(fun i ↦ s⁻¹ * a i, fun j ↦ s⁻¹ * b j),
        fun i ↦ mul_nonneg (inv_nonneg.2 hspos.le) (ha i), ?_⟩
      simp only [abs_mul, abs_of_nonneg (inv_nonneg.2 hspos.le), ← Finset.mul_sum]
      change s⁻¹ * (∑ i, a i) + s⁻¹ * (∑ j, |b j|) = 1
      rw [← mul_add]; exact inv_mul_cancel₀ hspos.ne'
    change 1 * ((∑ i, a i) + ∑ j, |b j|) ≤ _
    rw [hs0, mul_zero]; exact norm_nonneg _

end PositiveLinearIndependence

/-! ### 2. MPEC Programs, Active Index Partition, Stationarity, and Scholtes Relaxation -/

/-- A mathematical program with equilibrium constraints (MPEC) over `E` with inequality constraints
`0 ≤ ineqCon j v` (`j : ιIneq`) and complementarity constraints `0 ≤ compG i v`, `0 ≤ compH i v`,
`compG i v * compH i v = 0` (`i : ιComp`). -/
@[ext]
structure MPEC (E ιIneq ιComp : Type*) where
  /-- Objective function to be minimized. -/
  obj : E → ℝ
  /-- Standard inequality constraint functions (`0 ≤ ineqCon j v`). -/
  ineqCon : ιIneq → E → ℝ
  /-- First complementarity constraint functions (`0 ≤ compG i v`). -/
  compG : ιComp → E → ℝ
  /-- Second complementarity constraint functions (`0 ≤ compH i v`, `compG i v * compH i v = 0`). -/
  compH : ιComp → E → ℝ

namespace MPEC

section Basic
variable {E ιIneq ιComp : Type*}

/-- Feasibility predicate for `P : MPEC E ιIneq ιComp` at `v`. -/
@[expose]
def IsFeasible (P : MPEC E ιIneq ιComp) (v : E) : Prop :=
  (∀ j, 0 ≤ P.ineqCon j v) ∧ (∀ i, 0 ≤ P.compG i v) ∧
    (∀ i, 0 ≤ P.compH i v) ∧ (∀ i, P.compG i v * P.compH i v = 0)

/-- Definitional unfolding of `MPEC.IsFeasible`. -/
theorem isFeasible_def (P : MPEC E ιIneq ιComp) (v : E) :
    P.IsFeasible v = ((∀ j, 0 ≤ P.ineqCon j v) ∧ (∀ i, 0 ≤ P.compG i v) ∧
      (∀ i, 0 ≤ P.compH i v) ∧ (∀ i, P.compG i v * P.compH i v = 0)) :=
  rfl

/-- Simp/grind characterization of `MPEC.IsFeasible`. -/
@[simp, grind =] theorem isFeasible_iff (P : MPEC E ιIneq ιComp) (v : E) :
    P.IsFeasible v ↔ (∀ j, 0 ≤ P.ineqCon j v) ∧ (∀ i, 0 ≤ P.compG i v) ∧
      (∀ i, 0 ≤ P.compH i v) ∧ (∀ i, P.compG i v * P.compH i v = 0) :=
  Iff.rfl

/-- The feasible set `{v | P.IsFeasible v}` of `P`. -/
@[expose]
def feasibleSet (P : MPEC E ιIneq ιComp) : Set E := {v | P.IsFeasible v}

/-- Definitional unfolding of `MPEC.feasibleSet`. -/
theorem feasibleSet_def (P : MPEC E ιIneq ιComp) : P.feasibleSet = {v | P.IsFeasible v} := rfl

/-- Membership characterization for `MPEC.feasibleSet`. -/
@[simp, grind =] theorem mem_feasibleSet_iff (P : MPEC E ιIneq ιComp) {v : E} :
    v ∈ P.feasibleSet ↔ P.IsFeasible v :=
  Iff.rfl

/-- Active inequality constraint index set `{j | P.ineqCon j v = 0}`. -/
@[expose]
def igSet (P : MPEC E ιIneq ιComp) (v : E) : Set ιIneq := {j | P.ineqCon j v = 0}

/-- Definitional unfolding of `MPEC.igSet`. -/
theorem igSet_def (P : MPEC E ιIneq ιComp) (v : E) :
    P.igSet v = {j | P.ineqCon j v = 0} :=
  rfl

/-- Membership characterization for `MPEC.igSet`. -/
@[simp, grind =] theorem mem_igSet_iff (P : MPEC E ιIneq ιComp) {v : E} {j : ιIneq} :
    j ∈ P.igSet v ↔ P.ineqCon j v = 0 :=
  Iff.rfl

/-- Strictly-active `G`-complementarity index set `{i | P.compG i v = 0 ∧ 0 < P.compH i v}`. -/
@[expose]
def iGSet (P : MPEC E ιIneq ιComp) (v : E) : Set ιComp :=
  {i | P.compG i v = 0 ∧ 0 < P.compH i v}

/-- Definitional unfolding of `MPEC.iGSet`. -/
theorem iGSet_def (P : MPEC E ιIneq ιComp) (v : E) :
    P.iGSet v = {i | P.compG i v = 0 ∧ 0 < P.compH i v} :=
  rfl

/-- Membership characterization for `MPEC.iGSet`. -/
@[simp, grind =] theorem mem_iGSet_iff (P : MPEC E ιIneq ιComp) {v : E} {i : ιComp} :
    i ∈ P.iGSet v ↔ P.compG i v = 0 ∧ 0 < P.compH i v :=
  Iff.rfl

/-- Strictly-active `H`-complementarity index set `{i | 0 < P.compG i v ∧ P.compH i v = 0}`. -/
@[expose]
def iHSet (P : MPEC E ιIneq ιComp) (v : E) : Set ιComp :=
  {i | 0 < P.compG i v ∧ P.compH i v = 0}

/-- Definitional unfolding of `MPEC.iHSet`. -/
theorem iHSet_def (P : MPEC E ιIneq ιComp) (v : E) :
    P.iHSet v = {i | 0 < P.compG i v ∧ P.compH i v = 0} :=
  rfl

/-- Membership characterization for `MPEC.iHSet`. -/
@[simp, grind =] theorem mem_iHSet_iff (P : MPEC E ιIneq ιComp) {v : E} {i : ιComp} :
    i ∈ P.iHSet v ↔ 0 < P.compG i v ∧ P.compH i v = 0 :=
  Iff.rfl

/-- Biactive complementarity index set `{i | P.compG i v = 0 ∧ P.compH i v = 0}`. -/
@[expose]
def iGHSet (P : MPEC E ιIneq ιComp) (v : E) : Set ιComp :=
  {i | P.compG i v = 0 ∧ P.compH i v = 0}

/-- Definitional unfolding of `MPEC.iGHSet`. -/
theorem iGHSet_def (P : MPEC E ιIneq ιComp) (v : E) :
    P.iGHSet v = {i | P.compG i v = 0 ∧ P.compH i v = 0} :=
  rfl

/-- Membership characterization for `MPEC.iGHSet`. -/
@[simp, grind =] theorem mem_iGHSet_iff (P : MPEC E ιIneq ιComp) {v : E} {i : ιComp} :
    i ∈ P.iGHSet v ↔ P.compG i v = 0 ∧ P.compH i v = 0 :=
  Iff.rfl

/-- At a feasible point `v`, every `i : ιComp` lies in `iGSet`, `iHSet`, or `iGHSet`. -/
theorem IsFeasible.mem_iGSet_or_iHSet_or_iGHSet {P : MPEC E ιIneq ιComp} {v : E}
    (hv : P.IsFeasible v) (i : ιComp) :
    i ∈ P.iGSet v ∨ i ∈ P.iHSet v ∨ i ∈ P.iGHSet v := by
  rcases eq_or_lt_of_le (hv.2.1 i) with hG | hG <;>
    rcases eq_or_lt_of_le (hv.2.2.1 i) with hH | hH
  · exact Or.inr (Or.inr ⟨hG.symm, hH.symm⟩)
  · exact Or.inl ⟨hG.symm, hH⟩
  · exact Or.inr (Or.inl ⟨hG, hH.symm⟩)
  · exact absurd (hv.2.2.2 i) (mul_pos hG hH).ne'

/-- At a feasible point `v`, every inactive inequality index `j ∉ P.igSet v` is strictly
positive. -/
theorem IsFeasible.ineqCon_pos_of_not_mem_igSet {P : MPEC E ιIneq ιComp} {v : E}
    (hv : P.IsFeasible v) {j : ιIneq} (hj : j ∉ P.igSet v) : 0 < P.ineqCon j v :=
  lt_of_le_of_ne (hv.1 j) (Ne.symm hj)

end Basic

section ConstraintQualifications
variable {E ιIneq ιComp : Type*}

/-- **MPEC Mangasarian–Fromovitz Constraint Qualification (MPEC-MFCQ)** at `v`:
active inequality derivatives (`j ∈ P.igSet v`) and active complementarity derivatives
(`fderiv ℝ (P.compG i.1) v` for `i ∈ P.iGSet v ∪ P.iGHSet v` together with
`fderiv ℝ (P.compH i.1) v` for `i ∈ P.iHSet v ∪ P.iGHSet v`) are positively linearly independent. -/
@[expose]
def HasMPECMFCQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) : Prop :=
  PositiveLinearIndependent
    (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
    (Sum.elim
      (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
      (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v))

/-- Definitional unfolding of `MPEC.HasMPECMFCQ`. -/
theorem hasMPECMFCQ_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasMPECMFCQ v =
      PositiveLinearIndependent
        (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
        (Sum.elim
          (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v)) :=
  rfl

/-- Simp/grind characterization of `MPEC.HasMPECMFCQ`. -/
@[simp, grind =] theorem hasMPECMFCQ_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasMPECMFCQ v ↔
      PositiveLinearIndependent
        (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
        (Sum.elim
          (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v)) :=
  Iff.rfl

/-- Equivalent gradient formulation of `MPEC.HasMPECMFCQ` on a complete inner product space. -/
theorem hasMPECMFCQ_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasMPECMFCQ v ↔
      PositiveLinearIndependent
        (fun j : P.igSet v ↦ ∇ (P.ineqCon j.val) v)
        (Sum.elim
          (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ ∇ (P.compG i.val) v)
          (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ ∇ (P.compH i.val) v)) := by
  let e : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  have h1 : (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v) =
      e ∘ (fun j : P.igSet v ↦ ∇ (P.ineqCon j.val) v) := funext fun j ↦ by simp [e]
  have h2 : Sum.elim
      (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
      (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v) =
      e ∘ Sum.elim
        (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ ∇ (P.compG i.val) v)
        (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ ∇ (P.compH i.val) v) := by
    funext k; cases k <;> simp [e]
  rw [hasMPECMFCQ_iff, h1, h2]
  exact positiveLinearIndependent_comp_linearEquiv e _ _

/-- When `ιIneq` is empty, `MPEC.HasMPECMFCQ` reduces to linear independence of the active
complementarity derivatives. -/
theorem hasMPECMFCQ_isEmpty_iff_linearIndependent [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [IsEmpty ιIneq] (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasMPECMFCQ v ↔
      LinearIndependent ℝ
        (Sum.elim
          (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v)) := by
  rw [hasMPECMFCQ_iff]
  exact positiveLinearIndependent_isEmpty_iff _ _

/-- **Relaxed MPEC-MFCQ** at `v`, placing biactive complementarity gradients `P.iGHSet v` into the
nonnegatively-weighted cone `V_a` rather than the unrestricted linear family `V_b`. This condition
is strictly weaker than `HasMPECMFCQ` and does not guarantee C- or W-stationarity of Scholtes KKT
accumulation points. -/
@[expose]
def HasRelaxedMPECMFCQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) : Prop :=
  PositiveLinearIndependent
    (Sum.elim (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
      (Sum.elim (fun i : P.iGHSet v ↦ fderiv ℝ (P.compG i.val) v)
        (fun i : P.iGHSet v ↦ fderiv ℝ (P.compH i.val) v)))
    (Sum.elim (fun i : P.iGSet v ↦ fderiv ℝ (P.compG i.val) v)
      (fun i : P.iHSet v ↦ fderiv ℝ (P.compH i.val) v))

/-- Definitional unfolding of `MPEC.HasRelaxedMPECMFCQ`. -/
theorem hasRelaxedMPECMFCQ_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasRelaxedMPECMFCQ v =
      PositiveLinearIndependent
        (Sum.elim (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
          (Sum.elim (fun i : P.iGHSet v ↦ fderiv ℝ (P.compG i.val) v)
            (fun i : P.iGHSet v ↦ fderiv ℝ (P.compH i.val) v)))
        (Sum.elim (fun i : P.iGSet v ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : P.iHSet v ↦ fderiv ℝ (P.compH i.val) v)) :=
  rfl

/-- Simp/grind characterization of `MPEC.HasRelaxedMPECMFCQ`. -/
@[simp, grind =] theorem hasRelaxedMPECMFCQ_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) :
    P.HasRelaxedMPECMFCQ v ↔
      PositiveLinearIndependent
        (Sum.elim (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
          (Sum.elim (fun i : P.iGHSet v ↦ fderiv ℝ (P.compG i.val) v)
            (fun i : P.iGHSet v ↦ fderiv ℝ (P.compH i.val) v)))
        (Sum.elim (fun i : P.iGSet v ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : P.iHSet v ↦ fderiv ℝ (P.compH i.val) v)) :=
  Iff.rfl

private lemma finsupp_sum_add {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : α → E) (f g : α →₀ ℝ) :
    (f + g).sum (fun k r ↦ r • v k) =
      f.sum (fun k r ↦ r • v k) + g.sum (fun k r ↦ r • v k) := by
  simp only [← Finsupp.linearCombination_apply, map_add]

private lemma finsupp_sum_sumElim {E α β : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : α ⊕ β →₀ ℝ) (g₁ : α → E) (g₂ : β → E) :
    f.sum (fun k r ↦ r • Sum.elim g₁ g₂ k) =
      (Finsupp.sumFinsuppAddEquivProdFinsupp f).1.sum (fun i r ↦ r • g₁ i) +
        (Finsupp.sumFinsuppAddEquivProdFinsupp f).2.sum (fun j r ↦ r • g₂ j) := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add k r f _ _ ih =>
    rw [finsupp_sum_add, map_add, Prod.fst_add, Prod.snd_add, finsupp_sum_add, finsupp_sum_add, ih]
    rcases k with i | j
    · have h1 : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inl i : α ⊕ β) r)).1 =
          Finsupp.single i r := Finsupp.ext fun x ↦ by simp [Finsupp.single_apply]
      have h2 : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inl i : α ⊕ β) r)).2 =
          0 := Finsupp.ext fun x ↦ by simp
      rw [h1, h2, Finsupp.sum_zero_index, zero_add, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Sum.elim_inl]; abel
    · have h1 : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inr j : α ⊕ β) r)).1 =
          0 := Finsupp.ext fun x ↦ by simp
      have h2 : (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (.inr j : α ⊕ β) r)).2 =
          Finsupp.single j r := Finsupp.ext fun x ↦ by simp [Finsupp.single_apply]
      rw [h1, h2, Finsupp.sum_zero_index, zero_add, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Sum.elim_inr]; abel

/-- Canonical `HasMPECMFCQ` implies `HasRelaxedMPECMFCQ`. -/
theorem HasMPECMFCQ.hasRelaxedMPECMFCQ [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {P : MPEC E ιIneq ιComp} {v : E} (h : P.HasMPECMFCQ v) : P.HasRelaxedMPECMFCQ v := by
  classical
  intro a b ha hsum
  let aG := (Finsupp.sumFinsuppAddEquivProdFinsupp a).1
  let aGH := (Finsupp.sumFinsuppAddEquivProdFinsupp a).2
  let cG := (Finsupp.sumFinsuppAddEquivProdFinsupp aGH).1
  let cH := (Finsupp.sumFinsuppAddEquivProdFinsupp aGH).2
  let bG := (Finsupp.sumFinsuppAddEquivProdFinsupp b).1
  let bH := (Finsupp.sumFinsuppAddEquivProdFinsupp b).2
  let eG : P.iGSet v ⊕ P.iGHSet v ≃ (P.iGSet v ∪ P.iGHSet v : Set ιComp) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, Or.inl i.property⟩) (fun i ↦ ⟨i.val, Or.inr i.property⟩)
      invFun := fun i ↦ if hi : i.val ∈ P.iGSet v then .inl ⟨i.val, hi⟩
        else .inr ⟨i.val, (i.property : _).resolve_left hi⟩
      left_inv := fun k ↦ by
        rcases k with i | i
        · simp [i.property]
        · have hni : i.val ∉ P.iGSet v := fun hi ↦ hi.2.ne' i.property.2
          simp [hni]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let eH : P.iHSet v ⊕ P.iGHSet v ≃ (P.iHSet v ∪ P.iGHSet v : Set ιComp) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, Or.inl i.property⟩) (fun i ↦ ⟨i.val, Or.inr i.property⟩)
      invFun := fun i ↦ if hi : i.val ∈ P.iHSet v then .inl ⟨i.val, hi⟩
        else .inr ⟨i.val, (i.property : _).resolve_left hi⟩
      left_inv := fun k ↦ by
        rcases k with i | i
        · simp [i.property]
        · have hni : i.val ∉ P.iHSet v := fun hi ↦ hi.1.ne' i.property.1
          simp [hni]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let b'₁ := Finsupp.equivMapDomain eG (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bG, cG))
  let b'₂ := Finsupp.equivMapDomain eH (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bH, cH))
  let b' := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (b'₁, b'₂)
  have hb'_sum : aG.sum (fun j r ↦ r • fderiv ℝ (P.ineqCon j.val) v) +
      b'.sum (fun k r ↦ r • Sum.elim
        (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
        (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v) k) = 0 := by
    have ha_sp : a.sum (fun k r ↦ r • Sum.elim (fun j : P.igSet v ↦ fderiv ℝ (P.ineqCon j.val) v)
        (Sum.elim (fun i : P.iGHSet v ↦ fderiv ℝ (P.compG i.val) v)
          (fun i : P.iGHSet v ↦ fderiv ℝ (P.compH i.val) v)) k) =
        aG.sum (fun j r ↦ r • fderiv ℝ (P.ineqCon j.val) v) +
          (cG.sum (fun i r ↦ r • fderiv ℝ (P.compG i.val) v) +
            cH.sum (fun i r ↦ r • fderiv ℝ (P.compH i.val) v)) := by
      rw [finsupp_sum_sumElim, finsupp_sum_sumElim]
    have hb_sp : b.sum (fun k r ↦ r • Sum.elim (fun i : P.iGSet v ↦ fderiv ℝ (P.compG i.val) v)
        (fun i : P.iHSet v ↦ fderiv ℝ (P.compH i.val) v) k) =
        bG.sum (fun i r ↦ r • fderiv ℝ (P.compG i.val) v) +
          bH.sum (fun i r ↦ r • fderiv ℝ (P.compH i.val) v) := finsupp_sum_sumElim b _ _
    have hb'_sp : b'.sum (fun k r ↦ r • Sum.elim
        (fun i : (P.iGSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compG i.val) v)
        (fun i : (P.iHSet v ∪ P.iGHSet v : Set ιComp) ↦ fderiv ℝ (P.compH i.val) v) k) =
        (bG.sum (fun i r ↦ r • fderiv ℝ (P.compG i.val) v) +
          cG.sum (fun i r ↦ r • fderiv ℝ (P.compG i.val) v)) +
          (bH.sum (fun i r ↦ r • fderiv ℝ (P.compH i.val) v) +
            cH.sum (fun i r ↦ r • fderiv ℝ (P.compH i.val) v)) := by
      rw [finsupp_sum_sumElim]
      have heq1 : (Finsupp.sumFinsuppAddEquivProdFinsupp b').1 = b'₁ :=
        congr_arg Prod.fst (Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (b'₁, b'₂))
      have heq2 : (Finsupp.sumFinsuppAddEquivProdFinsupp b').2 = b'₂ :=
        congr_arg Prod.snd (Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply (b'₁, b'₂))
      rw [heq1, heq2]
      dsimp only [b'₁, b'₂]
      rw [Finsupp.sum_equivMapDomain, Finsupp.sum_equivMapDomain]
      have hG_fn :
          (fun (a : P.iGSet v ⊕ P.iGHSet v) (m : ℝ) ↦ m • fderiv ℝ (P.compG (eG a).val) v) =
          (fun k r ↦ r • Sum.elim (fun i : P.iGSet v ↦ fderiv ℝ (P.compG i.val) v)
            (fun i : P.iGHSet v ↦ fderiv ℝ (P.compG i.val) v) k) := by
        funext x m; rcases x with i | i <;> rfl
      have hH_fn :
          (fun (a : P.iHSet v ⊕ P.iGHSet v) (m : ℝ) ↦ m • fderiv ℝ (P.compH (eH a).val) v) =
          (fun k r ↦ r • Sum.elim (fun i : P.iHSet v ↦ fderiv ℝ (P.compH i.val) v)
            (fun i : P.iGHSet v ↦ fderiv ℝ (P.compH i.val) v) k) := by
        funext x m; rcases x with i | i <;> rfl
      rw [hG_fn, hH_fn, finsupp_sum_sumElim, finsupp_sum_sumElim,
        Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply,
        Finsupp.sumFinsuppAddEquivProdFinsupp.apply_symm_apply]
    rw [hb'_sp]; rw [ha_sp, hb_sp] at hsum; rw [← hsum]; abel
  obtain ⟨haG0, hb'0⟩ := h aG b' (fun j ↦ ha (.inl j)) hb'_sum
  have hb'12 : b'₁ = 0 ∧ b'₂ = 0 := by
    have h0 := congr_arg Finsupp.sumFinsuppAddEquivProdFinsupp hb'0
    simpa [b'] using h0
  have hbG_cG : bG = 0 ∧ cG = 0 := by
    have h0 : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bG, cG) = 0 :=
      (Finsupp.equivCongrLeft eG).injective (by simpa [b'₁] using hb'12.1)
    simpa using congr_arg Finsupp.sumFinsuppAddEquivProdFinsupp h0
  have hbH_cH : bH = 0 ∧ cH = 0 := by
    have h0 : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (bH, cH) = 0 :=
      (Finsupp.equivCongrLeft eH).injective (by simpa [b'₂] using hb'12.2)
    simpa using congr_arg Finsupp.sumFinsuppAddEquivProdFinsupp h0
  have haGH0 : aGH = 0 := Finsupp.sumFinsuppAddEquivProdFinsupp.injective
    (show Finsupp.sumFinsuppAddEquivProdFinsupp aGH = Finsupp.sumFinsuppAddEquivProdFinsupp 0 from
      by rw [map_zero]; exact Prod.ext hbG_cG.2 hbH_cH.2)
  refine ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.injective
      (show Finsupp.sumFinsuppAddEquivProdFinsupp a = Finsupp.sumFinsuppAddEquivProdFinsupp 0 from
        by rw [map_zero]; exact Prod.ext haG0 haGH0),
    Finsupp.sumFinsuppAddEquivProdFinsupp.injective
      (show Finsupp.sumFinsuppAddEquivProdFinsupp b = Finsupp.sumFinsuppAddEquivProdFinsupp 0 from
        by rw [map_zero]; exact Prod.ext hbG_cG.1 hbH_cH.1)⟩

end ConstraintQualifications

section Stationarity
variable {E ιIneq ιComp : Type*} [Fintype ιIneq] [Fintype ιComp]

/-- **Weak (W-) stationarity** of `v` for `P : MPEC E ιIneq ιComp` with multipliers
`(lam, γ, ν)`: primal feasibility, `0 ≤ lam`, complementary slackness `lam j * ineqCon j v = 0`,
`γ i = 0` on `iHSet`, `ν i = 0` on `iGSet`, and vanishing Lagrangian derivative. -/
@[expose]
def IsWStationary [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) : Prop :=
  P.IsFeasible v ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j v = 0) ∧
    (∀ i ∈ P.iHSet v, γ i = 0) ∧ (∀ i ∈ P.iGSet v, ν i = 0) ∧
    fderiv ℝ P.obj v - (∑ j, lam j • fderiv ℝ (P.ineqCon j) v) -
      (∑ i, γ i • fderiv ℝ (P.compG i) v) - (∑ i, ν i • fderiv ℝ (P.compH i) v) = 0

/-- Definitional unfolding of `MPEC.IsWStationary`. -/
theorem isWStationary_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsWStationary v lam γ ν =
      (P.IsFeasible v ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j v = 0) ∧
        (∀ i ∈ P.iHSet v, γ i = 0) ∧ (∀ i ∈ P.iGSet v, ν i = 0) ∧
        fderiv ℝ P.obj v - (∑ j, lam j • fderiv ℝ (P.ineqCon j) v) -
          (∑ i, γ i • fderiv ℝ (P.compG i) v) - (∑ i, ν i • fderiv ℝ (P.compH i) v) = 0) :=
  rfl

/-- Simp/grind characterization of `MPEC.IsWStationary`. -/
@[simp, grind =] theorem isWStationary_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsWStationary v lam γ ν ↔
      P.IsFeasible v ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j v = 0) ∧
        (∀ i ∈ P.iHSet v, γ i = 0) ∧ (∀ i ∈ P.iGSet v, ν i = 0) ∧
        fderiv ℝ P.obj v - (∑ j, lam j • fderiv ℝ (P.ineqCon j) v) -
          (∑ i, γ i • fderiv ℝ (P.compG i) v) - (∑ i, ν i • fderiv ℝ (P.compH i) v) = 0 :=
  Iff.rfl

/-- Gradient formulation of `MPEC.IsWStationary` on a complete inner product space. -/
theorem isWStationary_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsWStationary v lam γ ν ↔
      P.IsFeasible v ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j v = 0) ∧
        (∀ i ∈ P.iHSet v, γ i = 0) ∧ (∀ i ∈ P.iGSet v, ν i = 0) ∧
        ∇ P.obj v - (∑ j, lam j • ∇ (P.ineqCon j) v) -
          (∑ i, γ i • ∇ (P.compG i) v) - (∑ i, ν i • ∇ (P.compH i) v) = 0 := by
  rw [isWStationary_iff]
  have hmap : InnerProductSpace.toDual ℝ E
      (∇ P.obj v - (∑ j, lam j • ∇ (P.ineqCon j) v) -
        (∑ i, γ i • ∇ (P.compG i) v) - (∑ i, ν i • ∇ (P.compH i) v)) =
      fderiv ℝ P.obj v - (∑ j, lam j • fderiv ℝ (P.ineqCon j) v) -
        (∑ i, γ i • fderiv ℝ (P.compG i) v) - (∑ i, ν i • fderiv ℝ (P.compH i) v) := by
    simp [map_sub, map_sum, map_smul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- **Clarke (C-) stationarity** of `v` for `P : MPEC E ιIneq ιComp` with multipliers
`(lam, γ, ν)`: `P.IsWStationary v lam γ ν` together with `0 ≤ γ i * ν i` for all biactive
indices `i ∈ P.iGHSet v`. -/
@[expose]
def IsCStationary [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) : Prop :=
  P.IsWStationary v lam γ ν ∧ ∀ i ∈ P.iGHSet v, 0 ≤ γ i * ν i

/-- Definitional unfolding of `MPEC.IsCStationary`. -/
theorem isCStationary_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsCStationary v lam γ ν =
      (P.IsWStationary v lam γ ν ∧ ∀ i ∈ P.iGHSet v, 0 ≤ γ i * ν i) :=
  rfl

/-- Simp/grind characterization of `MPEC.IsCStationary`. -/
@[simp, grind =] theorem isCStationary_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsCStationary v lam γ ν ↔
      P.IsWStationary v lam γ ν ∧ ∀ i ∈ P.iGHSet v, 0 ≤ γ i * ν i :=
  Iff.rfl

/-- Gradient formulation of `MPEC.IsCStationary` on a complete inner product space. -/
theorem isCStationary_iff_gradient [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (P : MPEC E ιIneq ιComp) (v : E) (lam : ιIneq → ℝ) (γ ν : ιComp → ℝ) :
    P.IsCStationary v lam γ ν ↔
      (P.IsFeasible v ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon j v = 0) ∧
        (∀ i ∈ P.iHSet v, γ i = 0) ∧ (∀ i ∈ P.iGSet v, ν i = 0) ∧
        ∇ P.obj v - (∑ j, lam j • ∇ (P.ineqCon j) v) -
          (∑ i, γ i • ∇ (P.compG i) v) - (∑ i, ν i • ∇ (P.compH i) v) = 0) ∧
      ∀ i ∈ P.iGHSet v, 0 ≤ γ i * ν i := by
  rw [isCStationary_iff, isWStationary_iff_gradient]

end Stationarity

section ScholtesRelaxation
variable {E ιIneq ιComp : Type*}

/-- The **Scholtes global relaxation** of `P : MPEC E ιIneq ιComp` at relaxation parameter `τ`,
replacing `compG i v * compH i v = 0` with `0 ≤ τ - compG i v * compH i v`. -/
@[expose]
def scholtesRelaxation (P : MPEC E ιIneq ιComp) (τ : ℝ) :
    NonlinearProgram E Empty (ιIneq ⊕ ιComp ⊕ ιComp ⊕ ιComp) where
  obj := P.obj
  eqCon := Empty.elim
  ineqCon := Sum.elim P.ineqCon
    (Sum.elim P.compG (Sum.elim P.compH (fun i v ↦ τ - P.compG i v * P.compH i v)))

/-- Definitional unfolding of `MPEC.scholtesRelaxation`. -/
theorem scholtesRelaxation_def (P : MPEC E ιIneq ιComp) (τ : ℝ) :
    P.scholtesRelaxation τ =
      { obj := P.obj
        eqCon := Empty.elim
        ineqCon := Sum.elim P.ineqCon
          (Sum.elim P.compG (Sum.elim P.compH (fun i v ↦ τ - P.compG i v * P.compH i v))) } :=
  rfl

/-- Objective projection of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_obj (P : MPEC E ιIneq ιComp) (τ : ℝ) :
    (P.scholtesRelaxation τ).obj = P.obj := rfl

/-- Equality constraint projection of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_eqCon (P : MPEC E ιIneq ιComp) (τ : ℝ) :
    (P.scholtesRelaxation τ).eqCon = Empty.elim := rfl

/-- Original inequality constraint block of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_ineqCon_inl (P : MPEC E ιIneq ιComp) (τ : ℝ)
    (j : ιIneq) (v : E) :
    (P.scholtesRelaxation τ).ineqCon (.inl j) v = P.ineqCon j v := rfl

/-- First complementarity constraint block `compG` of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_ineqCon_inr_inl (P : MPEC E ιIneq ιComp) (τ : ℝ)
    (i : ιComp) (v : E) :
    (P.scholtesRelaxation τ).ineqCon (.inr (.inl i)) v = P.compG i v := rfl

/-- Second complementarity constraint block `compH` of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_ineqCon_inr_inr_inl (P : MPEC E ιIneq ιComp) (τ : ℝ)
    (i : ιComp) (v : E) :
    (P.scholtesRelaxation τ).ineqCon (.inr (.inr (.inl i))) v = P.compH i v := rfl

/-- Relaxed complementarity product block `τ - compG * compH` of `P.scholtesRelaxation τ`. -/
@[simp, grind =] theorem scholtesRelaxation_ineqCon_inr_inr_inr (P : MPEC E ιIneq ιComp) (τ : ℝ)
    (i : ιComp) (v : E) :
    (P.scholtesRelaxation τ).ineqCon (.inr (.inr (.inr i))) v =
      τ - P.compG i v * P.compH i v := rfl

/-- Feasibility characterization for `P.scholtesRelaxation τ`. -/
@[grind =] theorem isFeasible_scholtesRelaxation_iff (P : MPEC E ιIneq ιComp) (τ : ℝ)
    (v : E) :
    (P.scholtesRelaxation τ).IsFeasible v ↔
      (∀ j, 0 ≤ P.ineqCon j v) ∧ (∀ i, 0 ≤ P.compG i v) ∧
        (∀ i, 0 ≤ P.compH i v) ∧ (∀ i, P.compG i v * P.compH i v ≤ τ) := by
  simp only [NonlinearProgram.isFeasible_iff, scholtesRelaxation_eqCon, IsEmpty.forall_iff,
    true_and, Sum.forall, scholtesRelaxation_ineqCon_inl, scholtesRelaxation_ineqCon_inr_inl,
    scholtesRelaxation_ineqCon_inr_inr_inl, scholtesRelaxation_ineqCon_inr_inr_inr, sub_nonneg]

/-- Lagrangian expansion for `P.scholtesRelaxation τ`. -/
theorem lagrangian_scholtesRelaxation [Fintype ιIneq] [Fintype ιComp]
    (P : MPEC E ιIneq ιComp) (τ : ℝ) (v : E) (μ : Empty → ℝ)
    (lam : ιIneq ⊕ ιComp ⊕ ιComp ⊕ ιComp → ℝ) :
    (P.scholtesRelaxation τ).lagrangian v μ lam =
      P.obj v - (∑ j, lam (.inl j) * P.ineqCon j v) -
        (∑ i, lam (.inr (.inl i)) * P.compG i v) -
        (∑ i, lam (.inr (.inr (.inl i))) * P.compH i v) -
        (∑ i, lam (.inr (.inr (.inr i))) * (τ - P.compG i v * P.compH i v)) := by
  simp only [NonlinearProgram.lagrangian_apply, scholtesRelaxation_obj,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fintype.sum_sum_type,
    scholtesRelaxation_ineqCon_inl, scholtesRelaxation_ineqCon_inr_inl,
    scholtesRelaxation_ineqCon_inr_inr_inl, scholtesRelaxation_ineqCon_inr_inr_inr]
  ring

/-- Fréchet derivative of the fourth (Scholtes product) inequality constraint block. -/
theorem fderiv_scholtesRelaxation_prod [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MPEC E ιIneq ιComp) (τ : ℝ) (i : ιComp) {v : E}
    (hG : DifferentiableAt ℝ (P.compG i) v) (hH : DifferentiableAt ℝ (P.compH i) v) :
    fderiv ℝ ((P.scholtesRelaxation τ).ineqCon (.inr (.inr (.inr i)))) v =
      -(P.compH i v • fderiv ℝ (P.compG i) v + P.compG i v • fderiv ℝ (P.compH i) v) := by
  have heq : (P.scholtesRelaxation τ).ineqCon (.inr (.inr (.inr i))) =
      fun x ↦ τ - P.compG i x * P.compH i x := rfl
  rw [heq]
  have hd : HasFDerivAt (fun x ↦ τ - P.compG i x * P.compH i x)
      (-(P.compH i v • fderiv ℝ (P.compG i) v + P.compG i v • fderiv ℝ (P.compH i) v)) v := by
    have hmul : HasFDerivAt (fun x ↦ P.compG i x * P.compH i x)
        (P.compG i v • fderiv ℝ (P.compH i) v + P.compH i v • fderiv ℝ (P.compG i) v) v :=
      hG.hasFDerivAt.fun_mul hH.hasFDerivAt
    simpa [add_comm] using (hasFDerivAt_const τ v).fun_sub hmul
  exact hd.fderiv

end ScholtesRelaxation

end MPEC

/-! ### 3. Nontrivial `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj2_apply (i : Fin 2) (x : R2) : proj2 i x = x i := rfl

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` satisfying `HasMPECMFCQ` and `IsCStationary`
at a feasible point with a nonempty biactive complementarity index set. -/
theorem exists_hasMPECMFCQ_isCStationary_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2))
      (lam : Fin 1 → ℝ) (γ ν : Fin 1 → ℝ),
      P.IsFeasible v ∧ (0 : Fin 1) ∈ P.iGHSet v ∧ P.HasMPECMFCQ v ∧
        P.IsCStationary v lam γ ν := by
  classical
  let P : MPEC R2 (Fin 1) (Fin 1) :=
    ⟨fun x ↦ x 0 + x 1, fun _ x ↦ 1 - x 0 - x 1, fun _ x ↦ x 0, fun _ x ↦ x 1⟩
  have hfeas : P.IsFeasible 0 := ⟨fun _ ↦ by simp [P], fun _ ↦ rfl.le, fun _ ↦ rfl.le,
    fun _ ↦ by simp [P]⟩
  have hbi : (0 : Fin 1) ∈ P.iGHSet 0 := ⟨rfl, rfl⟩
  have hobj : fderiv ℝ P.obj 0 = proj2 0 + proj2 1 :=
    ((proj2 0).hasFDerivAt.fun_add (proj2 1).hasFDerivAt).fderiv
  have hdG : fderiv ℝ (P.compG 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
  have hdH : fderiv ℝ (P.compH 0) 0 = proj2 1 := (proj2 1).hasFDerivAt.fderiv
  have hmfcq : P.HasMPECMFCQ 0 := by
    rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
    intro a b _ hsum
    have ha0 : a = 0 := funext fun j ↦ by
      have hj := j.property
      simp only [MPEC.mem_igSet_iff, P, PiLp.zero_apply] at hj
      norm_num at hj
    have hsum1 : b (.inl ⟨0, Or.inr hbi⟩) • proj2 0 + b (.inr ⟨0, Or.inr hbi⟩) • proj2 1 = 0 := by
      rw [ha0] at hsum
      have hz : ∑ i : P.igSet 0, (0 : P.igSet 0 → ℝ) i • fderiv ℝ (P.ineqCon i.val) 0 = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ zero_smul _ _
      rw [hz, zero_add, Fintype.sum_sum_type] at hsum
      have hG_s : ∑ i : ↥(P.iGSet 0 ∪ P.iGHSet 0),
          b (.inl i) • fderiv ℝ (P.compG i.val) 0 = b (.inl ⟨0, Or.inr hbi⟩) • proj2 0 := by
        rw [Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iGSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h), hdG]
      have hH_s : ∑ i : ↥(P.iHSet 0 ∪ P.iGHSet 0),
          b (.inr i) • fderiv ℝ (P.compH i.val) 0 = b (.inr ⟨0, Or.inr hbi⟩) • proj2 1 := by
        rw [Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iHSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h), hdH]
      simpa [hG_s, hH_s] using hsum
    have hbG : b (.inl ⟨0, Or.inr hbi⟩) = 0 := by
      have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![1, 0])) hsum1
      simpa [proj2_apply] using h0
    have hbH : b (.inr ⟨0, Or.inr hbi⟩) = 0 := by
      have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hsum1
      simpa [proj2_apply] using h0
    refine ⟨ha0, funext fun k ↦ ?_⟩
    rcases k with ⟨i, _⟩ | ⟨i, _⟩
    · have : i = 0 := Fin.eq_zero i; subst this; exact hbG
    · have : i = 0 := Fin.eq_zero i; subst this; exact hbH
  have hc : P.IsCStationary 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨⟨hfeas, fun _ ↦ le_rfl, fun _ ↦ by simp, fun i hi ↦ absurd hi.1 (lt_irrefl _),
      fun i hi ↦ absurd hi.2 (lt_irrefl _), ?_⟩, fun _ _ ↦ by norm_num⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_smul, sub_zero,
      one_smul, hobj, hdG, hdH]
    abel
  exact ⟨P, 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, hfeas, hbi, hmfcq, hc⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` showing a feasible W-stationary point where
no C-stationary multiplier exists and `HasMPECMFCQ` fails. -/
theorem exists_isWStationary_not_exists_isCStationary_not_hasMPECMFCQ_fin2 :
    ∃ (P : MPEC (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1)) (v : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible v ∧ (∃ (lam : Fin 1 → ℝ) (γ ν : Fin 1 → ℝ), P.IsWStationary v lam γ ν) ∧
        (¬ ∃ (lam : Fin 1 → ℝ) (γ ν : Fin 1 → ℝ), P.IsCStationary v lam γ ν) ∧
        ¬ P.HasMPECMFCQ v := by
  classical
  let P : MPEC R2 (Fin 1) (Fin 1) :=
    ⟨fun x ↦ x 0 - x 1, fun _ x ↦ -x 0 + x 1, fun _ x ↦ x 0, fun _ x ↦ x 1⟩
  have hfeas : P.IsFeasible 0 := ⟨fun _ ↦ by simp [P], fun _ ↦ rfl.le, fun _ ↦ rfl.le,
    fun _ ↦ by simp [P]⟩
  have hobj : fderiv ℝ P.obj 0 = proj2 0 - proj2 1 :=
    ((proj2 0).hasFDerivAt.fun_sub (proj2 1).hasFDerivAt).fderiv
  have hdg : fderiv ℝ (P.ineqCon 0) 0 = -proj2 0 + proj2 1 :=
    ((proj2 0).hasFDerivAt.fun_neg.fun_add (proj2 1).hasFDerivAt).fderiv
  have hdG : fderiv ℝ (P.compG 0) 0 = proj2 0 := (proj2 0).hasFDerivAt.fderiv
  have hdH : fderiv ℝ (P.compH 0) 0 = proj2 1 := (proj2 1).hasFDerivAt.fderiv
  have hw : P.IsWStationary 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) := by
    refine ⟨hfeas, fun _ ↦ le_rfl, fun _ ↦ by simp [P], fun i hi ↦ absurd hi.1 (lt_irrefl _),
      fun i hi ↦ absurd hi.2 (lt_irrefl _), ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_smul, sub_zero,
      one_smul, neg_smul, hobj, hdG, hdH]
    abel
  have hnotc : ¬ ∃ (lam : Fin 1 → ℝ) (γ ν : Fin 1 → ℝ), P.IsCStationary 0 lam γ ν := by
    rintro ⟨lam, γ, ν, hw', hc⟩
    have hst := hw'.2.2.2.2.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hobj, hdg, hdG,
      hdH] at hst
    have h0 := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![1, 0])) hst
    have h1 := congr_arg (fun L : StrongDual ℝ R2 ↦ L (WithLp.toLp 2 ![0, 1])) hst
    simp at h0 h1
    have hprod := hc 0 ⟨rfl, rfl⟩
    nlinarith [hw'.2.1 0]
  have hnotmfcq : ¬ P.HasMPECMFCQ 0 := by
    rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
    push Not
    have hg0 : (0 : Fin 1) ∈ P.igSet 0 := by simp [P]
    have hbi : (0 : Fin 1) ∈ P.iGHSet 0 := ⟨rfl, rfl⟩
    refine ⟨fun _ ↦ 1, Sum.elim (fun _ ↦ 1) (fun _ ↦ -1), fun _ ↦ zero_le_one, ?_, ?_⟩
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single (⟨0, hg0⟩ : ↥(P.igSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iGSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (⟨0, Or.inr hbi⟩ : ↥(P.iHSet 0 ∪ P.iGHSet 0))
          (fun x _ hx ↦ absurd (Subtype.ext (Fin.eq_zero x.val)) hx)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [one_smul, Sum.elim_inl, Sum.elim_inr, neg_smul, hdg, hdG, hdH]
      abel
    · intro h0 _
      have := congr_fun h0 ⟨0, hg0⟩
      norm_num at this
  exact ⟨P, 0, hfeas, ⟨_, _, _, hw⟩, hnotc, hnotmfcq⟩

end Witnesses

end Optimization

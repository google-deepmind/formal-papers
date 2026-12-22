module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Variational Integrators and Planar Implicit Symplectic Pairs

Discrete variational mechanics on real normed spaces `E` and planar `2 × 2` implicit symplectic
transition criteria:
1. Two-point discrete action sums, fixed-endpoint variations, discrete Euler–Lagrange equations,
   discrete Hamilton's principle (`↔`), discrete Legendre transforms, and momentum matching.
2. Three-point / internal-stage discrete action sums (collocation/Lobatto variational integrators),
   joint first variation, stage discrete Hamilton's principle (`↔`), stage discrete Legendre
   transforms, and momentum matching (`↔`).
3. Bridge between `TauCeti.stdSymplecticForm` and `SeparableSplitting.pairingSymplecticForm`,
   planar `2 × 2` matrix action on `ℝ × ℝ`, determinant-equals-symplecticity (`↔`), implicit
   linear symplectic pairs, and Fréchet symplecticity / unit Jacobian determinant of nonlinear
   transition maps.
4. Non-vacuity and sharpness witnesses across all three parts.

## Main declarations
- Two-point variational mechanics: `discreteActionSum`, `IsFixedEndpointVariation`,
  `IsDiscreteEulerLagrange`, `IsScalarDiscreteEulerLagrange`, `discreteMomentumMinus`,
  `discreteMomentumPlus`, `scalarDiscreteMomentumMinus`, `scalarDiscreteMomentumPlus`,
  `hasDerivAt_discreteActionSum`, `hasDerivAt_discreteActionSum_of_isFixedEndpointVariation`,
  `isStationary_discreteActionSum_iff_isDiscreteEulerLagrange`,
  `isStationary_discreteActionSum_iff_isScalarDiscreteEulerLagrange`,
  `isDiscreteEulerLagrange_iff_exists_momentum`,
  `isScalarDiscreteEulerLagrange_iff_exists_momentum`.
- Stage variational mechanics: `stageDiscreteActionSum`, `IsStageInternalStationary`,
  `IsStageDiscreteEulerLagrange`, `IsScalarStageInternalStationary`,
  `IsScalarStageDiscreteEulerLagrange`, `stageDiscreteMomentumMinus`,
  `stageDiscreteMomentumPlus`, `scalarStageMomentumMinus`, `scalarStageMomentumPlus`,
  `hasDerivAt_stageDiscreteActionSum`, `isStationary_stageDiscreteActionSum_iff`,
  `isStationary_stageDiscreteActionSum_iff_scalar`,
  `isStageDiscreteEulerLagrange_iff_exists_momentum`,
  `stageStationarity_iff_exists_momentum`, `scalarStageStationarity_iff_exists_momentum`.
- Planar implicit symplectic pairs: `stdSymplecticForm_eq_pairingSymplecticForm`,
  `matrixToProdCLM`, `finTwoArrow_symm_matrixToProdCLM`, `stdSymplecticForm_matrixToProdCLM`,
  `stdSymplecticForm_matrixToProdCLM_iff`, `isSymplecticLinear_matrixToProdCLM_iff`,
  `det_inv_mul_eq_one`, `implicitSymplecticPair_linear`, `comp_matrixToProdCLM_iff_mulVec`,
  `implicitSymplecticTransition`, `implicitSymplecticTransition_of_mulVec`.
- Witnesses: `isScalarDiscreteEulerLagrange_freeParticle_affine`,
  `not_isStationary_freeParticle_spike`, `isStageStationary_midpointQuadratic_affine`,
  `not_isStageInternalStationary_midpointQuadratic_offset`,
  `implicitSymplecticPair_crankNicolson`, `not_isSymplecticLinear_diagTwoOne`.

## References

* Harsh Sharma, Jeff Borggaard, Mayuresh Patil, Craig Woolsey, *Performance Assessment of
  Energy-preserving, Adaptive Time-step Variational Integrators*, arXiv:2108.05420 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VariationalIntegrator

/-! ### Shared Variational Calculus Helpers -/

private lemma sum_by_parts_fin {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), (a j + b j)) =
      a 0 + b (Fin.last N) + ∑ k : Fin N, (b k.castSucc + a k.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

private lemma exists_seq_of_match {α : Type*} [Zero α] {N : ℕ} (mMinus mPlus : Fin N → α) :
    (∀ (j : Fin N) (hj : j.val + 1 < N), mPlus j = mMinus ⟨j.val + 1, hj⟩) ↔
      ∃ p : Fin (N + 1) → α,
        ∀ j : Fin N, p j.castSucc = mMinus j ∧ p j.succ = mPlus j := by
  constructor
  · intro hmatch
    refine ⟨fun i ↦ if hi : i.val < N then mMinus ⟨i.val, hi⟩
      else if hN : 0 < N then mPlus ⟨N - 1, by omega⟩ else 0,
      fun j ↦ ⟨by simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte], ?_⟩⟩
    by_cases hj : j.val + 1 < N
    · simp only [Fin.val_succ, hj, ↓reduceDIte]; exact (hmatch j hj).symm
    · have hN : 0 < N := by omega
      have hjN : j.val = N - 1 := by omega
      simp only [Fin.val_succ, hj, ↓reduceDIte, hN]; congr 1; exact Fin.ext hjN.symm
  · rintro ⟨p, hp⟩ j hj
    let j' : Fin N := ⟨j.val + 1, hj⟩
    exact (hp j).2.symm.trans ((Fin.ext rfl : j'.castSucc = j.succ) ▸ (hp j').1)

private lemma sum_fin_single_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ}
    (F : Fin M → StrongDual ℝ E) {j : Fin (M + 1)} (hj : j.val + 1 < M + 1) (v : E) :
    (∑ k : Fin M, F k ((Pi.single j.succ v : Fin (M + 2) → E) k.castSucc.succ)) =
      F ⟨j.val, by omega⟩ v := by
  let k₀ : Fin M := ⟨j.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · rw [(Fin.ext rfl : k₀.castSucc.succ = j.succ), Pi.single_eq_same]
  · intro k _ hk
    have hne : k.castSucc.succ ≠ j.succ := fun h ↦
      hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    rw [Pi.single_eq_of_ne hne, map_zero]
  · intro hk0; exact absurd (Finset.mem_univ k₀) hk0

private lemma hasDerivAt_linear_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q δq : E) : HasDerivAt (fun ε : ℝ ↦ q + ε • δq) δq 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δq).const_add q

private lemma strongDual_real_eq_zero_iff (L : StrongDual ℝ ℝ) : L = 0 ↔ L 1 = 0 :=
  ⟨fun h ↦ by simp [h], fun h ↦ by ext; simp [h]⟩

private lemma hasDerivAt_stage_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ls : E → E → E → ℝ} {q₀ qm q₁ : E} (δq₀ δqm δq₁ : E)
    (hLs : DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2) (q₀, qm, q₁)) :
    HasDerivAt
      (fun ε : ℝ ↦ Ls (q₀ + ε • δq₀) (qm + ε • δqm) (q₁ + ε • δq₁))
      ((fderiv ℝ (fun x ↦ Ls x qm q₁) q₀ δq₀ +
          fderiv ℝ (fun z ↦ Ls q₀ qm z) q₁ δq₁) +
        fderiv ℝ (fun m ↦ Ls q₀ m q₁) qm δqm) 0 := by
  let f : E × E × E → ℝ := fun t ↦ Ls t.1 t.2.1 t.2.2
  have hL : HasFDerivAt f (fderiv ℝ f (q₀, qm, q₁)) (q₀, qm, q₁) := hLs.hasFDerivAt
  have h1 := hL.comp q₀
    ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const (qm, q₁) q₀))
  have h2 := hL.comp qm ((hasFDerivAt_const q₀ qm).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) qm).prodMk (hasFDerivAt_const q₁ qm)))
  have h3 := hL.comp q₁ ((hasFDerivAt_const q₀ q₁).prodMk
    ((hasFDerivAt_const qm q₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) q₁)))
  have hcurve :
      HasDerivAt (fun ε : ℝ ↦ (q₀ + ε • δq₀, qm + ε • δqm, q₁ + ε • δq₁))
        (δq₀, δqm, δq₁) 0 :=
    hasDerivAt_linear_perturbation (q₀, qm, q₁) (δq₀, δqm, δq₁)
  have hL' : HasFDerivAt f (fderiv ℝ f (q₀, qm, q₁))
      ((fun ε : ℝ ↦ (q₀ + ε • δq₀, qm + ε • δqm, q₁ + ε • δq₁)) 0) := by
    simpa using hL
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hL' hcurve
  change HasDerivAt
    (fun ε : ℝ ↦ Ls (q₀ + ε • δq₀) (qm + ε • δqm) (q₁ + ε • δq₁)) _ 0 at hcomp
  convert hcomp using 1
  have hf1 : fderiv ℝ (fun x ↦ Ls x qm q₁) q₀ = _ := h1.fderiv
  have hf2 : fderiv ℝ (fun m ↦ Ls q₀ m q₁) qm = _ := h2.fderiv
  have hf3 : fderiv ℝ (fun z ↦ Ls q₀ qm z) q₁ = _ := h3.fderiv
  rw [hf1, hf2, hf3]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma hasDerivAt_stage_sum_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ls : E → E → E → ℝ} {N : ℕ} (q δq : Fin (N + 2) → E)
    (qmid δqmid : Fin (N + 1) → E)
    (hLs : ∀ j : Fin (N + 1), DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ ∑ j : Fin (N + 1), Ls (q j.castSucc + ε • δq j.castSucc)
        (qmid j + ε • δqmid j) (q j.succ + ε • δq j.succ))
      ((fderiv ℝ (fun x ↦ Ls x (qmid 0) (q 1)) (q 0) (δq 0) +
        fderiv ℝ (fun z ↦ Ls (q (Fin.last N).castSucc) (qmid (Fin.last N)) z)
          (q (Fin.last (N + 1))) (δq (Fin.last (N + 1))) +
        ∑ k : Fin N,
          (fderiv ℝ (fun z ↦ Ls (q k.castSucc.castSucc) (qmid k.castSucc) z)
              (q k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ls x (qmid k.succ) (q k.succ.succ)) (q k.castSucc.succ))
            (δq k.castSucc.succ)) +
        ∑ j : Fin (N + 1),
          fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) (δqmid j)) 0 := by
  have hsum := HasDerivAt.fun_sum fun (j : Fin (N + 1)) (_ : j ∈ Finset.univ) ↦
    hasDerivAt_stage_perturbation (δq j.castSucc) (δqmid j) (δq j.succ) (hLs j)
  convert hsum using 1; rw [Finset.sum_add_distrib, sum_by_parts_fin]
  refine congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)
  · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [add_apply, Fin.succ_castSucc]

/-! ### 1. Two-Point Discrete Variational Mechanics -/

section TwoPointDefs
variable {E : Type*}
/-- Two-point discrete action sum $\sum_{j=0}^{N-1} L_d(q_j, q_{j+1})$ on `Fin (N + 1) → E`. -/
def discreteActionSum (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) : ℝ :=
  ∑ j : Fin N, Ld (q j.castSucc) (q j.succ)

lemma discreteActionSum_def (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    discreteActionSum Ld q = ∑ j : Fin N, Ld (q j.castSucc) (q j.succ) := rfl

@[simp, grind =] lemma discreteActionSum_zero (Ld : E → E → ℝ) (q : Fin 1 → E) :
    discreteActionSum Ld q = 0 := by simp [discreteActionSum_def]

/-- Splitting the last panel off `discreteActionSum` on `N + 1` intervals. -/
theorem discreteActionSum_succ (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 2) → E) :
    discreteActionSum Ld q = discreteActionSum Ld (fun i ↦ q i.castSucc) +
      Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1))) := by
  rw [discreteActionSum_def, discreteActionSum_def, Fin.sum_univ_castSucc, Fin.succ_last]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc])

/-- Fixed-endpoint variation predicate: `δq 0 = 0` and `δq (Fin.last N) = 0`. -/
def IsFixedEndpointVariation [Zero E] {N : ℕ} (δq : Fin (N + 1) → E) : Prop :=
  δq 0 = 0 ∧ δq (Fin.last N) = 0

lemma isFixedEndpointVariation_def [Zero E] {N : ℕ} (δq : Fin (N + 1) → E) :
    IsFixedEndpointVariation δq = (δq 0 = 0 ∧ δq (Fin.last N) = 0) := rfl

@[simp, grind =] lemma isFixedEndpointVariation_iff [Zero E] {N : ℕ} {δq : Fin (N + 1) → E} :
    IsFixedEndpointVariation δq ↔ δq 0 = 0 ∧ δq (Fin.last N) = 0 := Iff.rfl

/-- The identically zero variation fixes both endpoints. -/
theorem isFixedEndpointVariation_zero [Zero E] {N : ℕ} :
    IsFixedEndpointVariation (0 : Fin (N + 1) → E) := ⟨rfl, rfl⟩

/-- Pointwise sum of fixed-endpoint variations fixes both endpoints. -/
theorem IsFixedEndpointVariation.add [AddZeroClass E] {N : ℕ} {δq₁ δq₂ : Fin (N + 1) → E}
    (h₁ : IsFixedEndpointVariation δq₁) (h₂ : IsFixedEndpointVariation δq₂) :
    IsFixedEndpointVariation (δq₁ + δq₂) :=
  ⟨by simp [h₁.1, h₂.1], by simp [h₁.2, h₂.2]⟩

/-- Scalar multiple of a fixed-endpoint variation fixes both endpoints. -/
theorem IsFixedEndpointVariation.smul {R : Type*} [Zero E] [SMulZeroClass R E] {N : ℕ}
    {δq : Fin (N + 1) → E} (h : IsFixedEndpointVariation δq) (c : R) :
    IsFixedEndpointVariation (c • δq) := ⟨by simp [h.1], by simp [h.2]⟩

/-- A single-node bump `Pi.single i v` at an interior node `0 < i.1 < N` fixes both endpoints. -/
theorem isFixedEndpointVariation_single [Zero E] {N : ℕ} {i : Fin (N + 1)}
    (hi0 : 0 < i.val) (hiN : i.val < N) (v : E) :
    IsFixedEndpointVariation (Pi.single i v : Fin (N + 1) → E) :=
  ⟨Pi.single_eq_of_ne (M := fun _ : Fin (N + 1) ↦ E)
      (fun h ↦ hi0.ne' (congrArg Fin.val h).symm) v,
   Pi.single_eq_of_ne (M := fun _ : Fin (N + 1) ↦ E)
      (fun h ↦ hiN.ne (congrArg Fin.val h).symm) v⟩
end TwoPointDefs

private lemma isStationary_stage_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ls : E → E → E → ℝ} {N : ℕ} {q : Fin (N + 1) → E} {qmid : Fin N → E}
    (hLs : ∀ j : Fin N, DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) :
    (∀ (δq : Fin (N + 1) → E) (δqmid : Fin N → E), IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ ∑ j : Fin N, Ls (q j.castSucc + ε • δq j.castSucc)
        (qmid j + ε • δqmid j) (q j.succ + ε • δq j.succ)) 0 0) ↔
      (∀ j : Fin N, fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) = 0) ∧
      (∀ (j : Fin N) (hj : j.val + 1 < N),
        fderiv ℝ (fun z ↦ Ls (q j.castSucc) (qmid j) z) (q j.succ) +
          fderiv ℝ (fun x ↦ Ls x (qmid ⟨j.val + 1, hj⟩) (q ⟨j.val + 2, by omega⟩))
            (q j.succ) = 0) := by
  cases N with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun j ↦ Fin.elim0 j, fun j _ ↦ Fin.elim0 j⟩, fun _ _ _ _ ↦ ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ M =>
    have hfixVar : ∀ (δq : Fin (M + 2) → E) (δqmid : Fin (M + 1) → E),
        IsFixedEndpointVariation δq → HasDerivAt (fun ε : ℝ ↦ ∑ j : Fin (M + 1),
          Ls (q j.castSucc + ε • δq j.castSucc) (qmid j + ε • δqmid j)
            (q j.succ + ε • δq j.succ)) _ 0 := fun δq δqmid hfix ↦ by
      have h := hasDerivAt_stage_sum_core q δq qmid δqmid hLs
      rw [hfix.1, hfix.2, map_zero, map_zero, add_zero, zero_add] at h; exact h
    constructor
    · intro hstat; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · ext v
        have heq := (hfixVar 0 (Pi.single j v) isFixedEndpointVariation_zero).unique
          (hstat 0 (Pi.single j v) isFixedEndpointVariation_zero)
        have hcol : (∑ r : Fin (M + 1), fderiv ℝ (fun m ↦ Ls (q r.castSucc) m (q r.succ))
            (qmid r) ((Pi.single j v : Fin (M + 1) → E) r)) =
            fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) v := by
          rw [Finset.sum_eq_single j]
          · rw [Pi.single_eq_same]
          · intro r _ hr; rw [Pi.single_eq_of_ne hr, map_zero]
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        simpa [hcol] using heq
      · ext v
        have hfix : IsFixedEndpointVariation (Pi.single j.succ v : Fin (M + 2) → E) :=
          isFixedEndpointVariation_single (by simp [Fin.val_succ])
            (by simpa [Fin.val_succ] using hj) v
        have heq := (hfixVar (Pi.single j.succ v) 0 hfix).unique
          (hstat (Pi.single j.succ v) 0 hfix)
        rw [sum_fin_single_succ (fun k : Fin M ↦
          fderiv ℝ (fun z ↦ Ls (q k.castSucc.castSucc) (qmid k.castSucc) z)
              (q k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ls x (qmid k.succ) (q k.succ.succ)) (q k.castSucc.succ))
          hj v] at heq
        simpa [(Fin.ext rfl : (⟨j.val, by omega⟩ : Fin M).castSucc = j),
          (Fin.ext rfl : (⟨j.val, by omega⟩ : Fin M).succ = (⟨j.val + 1, hj⟩ : Fin (M + 1))),
          (Fin.ext rfl :
            (⟨j.val, by omega⟩ : Fin M).succ.succ = (⟨j.val + 2, by omega⟩ : Fin (M + 2)))]
          using heq
    · rintro ⟨hint, hel⟩ δq δqmid hfix
      convert hfixVar δq δqmid hfix using 1; symm; rw [add_eq_zero_iff_eq_neg]
      have hm0 : (∑ j : Fin (M + 1),
          fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) (δqmid j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hint j, zero_apply]
      rw [hm0, neg_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k.castSucc.val < M := k.isLt
      have hkel := hel k.castSucc (by omega)
      rw [(Fin.ext rfl : (⟨k.castSucc.val + 1, by omega⟩ : Fin (M + 1)) = k.succ),
        (Fin.ext rfl : (⟨k.castSucc.val + 2, by omega⟩ : Fin (M + 2)) = k.succ.succ)] at hkel
      rw [hkel, zero_apply]

section TwoPointEulerLagrange
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Discrete Euler–Lagrange equations for a two-point discrete Lagrangian `Ld : E → E → ℝ`:
at every interior node `q_{j+1}`, `D₂ Ld(q_j, q_{j+1}) + D₁ Ld(q_{j+1}, q_{j+2}) = 0`. -/
def IsDiscreteEulerLagrange (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  ∀ (j : Fin N) (hj : j.val + 1 < N),
    fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
      fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) = 0

@[simp, grind =] lemma isDiscreteEulerLagrange_iff {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} : IsDiscreteEulerLagrange Ld q ↔ ∀ (j : Fin N) (hj : j.val + 1 < N),
      fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        fderiv ℝ (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) = 0 := Iff.rfl

/-- Left discrete Legendre transform $p^-(q_0, q_1) = -D_1 L_d(q_0, q_1) \in E^*$. -/
noncomputable def discreteMomentumMinus (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  -fderiv ℝ (fun x ↦ Ld x q₁) q₀

lemma discreteMomentumMinus_def (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteMomentumMinus Ld q₀ q₁ = -fderiv ℝ (fun x ↦ Ld x q₁) q₀ := rfl

@[simp, grind =] lemma discreteMomentumMinus_apply (Ld : E → E → ℝ) (q₀ q₁ v : E) :
    discreteMomentumMinus Ld q₀ q₁ v = -fderiv ℝ (fun x ↦ Ld x q₁) q₀ v := rfl

/-- Right discrete Legendre transform $p^+(q_0, q_1) = D_2 L_d(q_0, q_1) \in E^*$. -/
noncomputable def discreteMomentumPlus (Ld : E → E → ℝ) (q₀ q₁ : E) : StrongDual ℝ E :=
  fderiv ℝ (fun y ↦ Ld q₀ y) q₁

lemma discreteMomentumPlus_def (Ld : E → E → ℝ) (q₀ q₁ : E) :
    discreteMomentumPlus Ld q₀ q₁ = fderiv ℝ (fun y ↦ Ld q₀ y) q₁ := rfl

@[simp, grind =] lemma discreteMomentumPlus_apply (Ld : E → E → ℝ) (q₀ q₁ v : E) :
    discreteMomentumPlus Ld q₀ q₁ v = fderiv ℝ (fun y ↦ Ld q₀ y) q₁ v := rfl

private lemma differentiableAt_lift_twoPoint {Ld : E → E → ℝ} {q₀ q₁ : E}
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    DifferentiableAt ℝ (fun t : E × E × E ↦ Ld t.1 t.2.2) (q₀, (0 : E), q₁) := by
  have hcomp : DifferentiableAt ℝ (Function.uncurry Ld ∘ fun t : E × E × E ↦ (t.1, t.2.2))
      (q₀, (0 : E), q₁) :=
    hLd.comp (q₀, (0 : E), q₁) (differentiableAt_fst.prodMk differentiableAt_snd.snd)
  exact hcomp

/-- Exact first variation of `discreteActionSum` on `N + 1` panels with explicit boundary momenta
and interior discrete Euler–Lagrange pairing. -/
theorem hasDerivAt_discreteActionSum {Ld : E → E → ℝ} {N : ℕ} (q δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (-discreteMomentumMinus Ld (q 0) (q 1) (δq 0) +
        discreteMomentumPlus Ld (q (Fin.last N).castSucc) (q (Fin.last (N + 1)))
          (δq (Fin.last (N + 1))) +
        ∑ k : Fin N,
          (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ))
            (δq k.castSucc.succ)) 0 := by
  have h := hasDerivAt_stage_sum_core (Ls := fun x (_ : E) z ↦ Ld x z) q δq 0 0
    (fun j ↦ differentiableAt_lift_twoPoint (hLd j))
  simpa [discreteActionSum_def, discreteMomentumMinus_apply, discreteMomentumPlus_apply] using h

/-- Under fixed-endpoint variations, boundary momenta vanish in the first variation of
`discreteActionSum`. -/
theorem hasDerivAt_discreteActionSum_of_isFixedEndpointVariation {Ld : E → E → ℝ} {N : ℕ}
    (q δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1), DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ))
    (hfix : IsFixedEndpointVariation δq) :
    HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (∑ k : Fin N,
        (fderiv ℝ (fun y ↦ Ld (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ld x (q k.succ.succ)) (q k.castSucc.succ))
          (δq k.castSucc.succ)) 0 := by
  have h := hasDerivAt_discreteActionSum q δq hLd
  rw [hfix.1, hfix.2, map_zero, map_zero, neg_zero, add_zero, zero_add] at h; exact h

/-- Discrete Hamilton's Principle: stationarity of `discreteActionSum` under all fixed-endpoint
variations is equivalent to `IsDiscreteEulerLagrange`. -/
theorem isStationary_discreteActionSum_iff_isDiscreteEulerLagrange {Ld : E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0) ↔
      IsDiscreteEulerLagrange Ld q := by
  have hst := isStationary_stage_core (Ls := fun x (_ : E) z ↦ Ld x z) (q := q) (qmid := 0)
    (fun j ↦ differentiableAt_lift_twoPoint (hLd j))
  simpa [discreteActionSum_def, IsDiscreteEulerLagrange, fderiv_const] using hst

/-- Discrete Euler–Lagrange equations hold iff right and left discrete momenta match at every
interior node. -/
theorem isDiscreteEulerLagrange_iff_momentum_match (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) : IsDiscreteEulerLagrange Ld q ↔ ∀ (j : Fin N) (hj : j.val + 1 < N),
      discreteMomentumPlus Ld (q j.castSucc) (q j.succ) =
        discreteMomentumMinus Ld (q j.succ) (q ⟨j.val + 2, by omega⟩) := by
  simp only [isDiscreteEulerLagrange_iff, discreteMomentumPlus_def, discreteMomentumMinus_def,
    eq_neg_iff_add_eq_zero]

/-- Discrete Euler–Lagrange equations hold iff there exists a discrete momentum sequence matching
the left and right discrete Legendre transforms on every panel. -/
theorem isDiscreteEulerLagrange_iff_exists_momentum (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) : IsDiscreteEulerLagrange Ld q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = discreteMomentumMinus Ld (q j.castSucc) (q j.succ) ∧
        p j.succ = discreteMomentumPlus Ld (q j.castSucc) (q j.succ) :=
  (isDiscreteEulerLagrange_iff_momentum_match Ld q).trans
    (exists_seq_of_match (fun j ↦ discreteMomentumMinus Ld (q j.castSucc) (q j.succ))
      (fun j ↦ discreteMomentumPlus Ld (q j.castSucc) (q j.succ)))
end TwoPointEulerLagrange

section ScalarTwoPoint
/-- Scalar discrete Euler–Lagrange equations using `deriv` on `ℝ`. -/
def IsScalarDiscreteEulerLagrange (Ld : ℝ → ℝ → ℝ) {N : ℕ} (q : Fin (N + 1) → ℝ) : Prop :=
  ∀ (j : Fin N) (hj : j.val + 1 < N),
    deriv (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
      deriv (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) = 0

@[simp, grind =] lemma isScalarDiscreteEulerLagrange_iff {Ld : ℝ → ℝ → ℝ} {N : ℕ}
    {q : Fin (N + 1) → ℝ} :
    IsScalarDiscreteEulerLagrange Ld q ↔ ∀ (j : Fin N) (hj : j.val + 1 < N),
      deriv (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
        deriv (fun x ↦ Ld x (q ⟨j.val + 2, by omega⟩)) (q j.succ) = 0 := Iff.rfl

/-- Scalar left discrete Legendre transform $p^-(q_0, q_1) = -\partial_1 L_d(q_0, q_1)$. -/
noncomputable def scalarDiscreteMomentumMinus (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) : ℝ :=
  -deriv (fun x ↦ Ld x q₁) q₀

lemma scalarDiscreteMomentumMinus_def (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    scalarDiscreteMomentumMinus Ld q₀ q₁ = -deriv (fun x ↦ Ld x q₁) q₀ := rfl

/-- Scalar right discrete Legendre transform $p^+(q_0, q_1) = \partial_2 L_d(q_0, q_1)$. -/
noncomputable def scalarDiscreteMomentumPlus (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) : ℝ :=
  deriv (fun y ↦ Ld q₀ y) q₁

lemma scalarDiscreteMomentumPlus_def (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    scalarDiscreteMomentumPlus Ld q₀ q₁ = deriv (fun y ↦ Ld q₀ y) q₁ := rfl

lemma discreteMomentumMinus_apply_one (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    discreteMomentumMinus Ld q₀ q₁ 1 = scalarDiscreteMomentumMinus Ld q₀ q₁ := rfl

lemma discreteMomentumPlus_apply_one (Ld : ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) :
    discreteMomentumPlus Ld q₀ q₁ 1 = scalarDiscreteMomentumPlus Ld q₀ q₁ := rfl

/-- On `ℝ`, `IsDiscreteEulerLagrange` is equivalent to `IsScalarDiscreteEulerLagrange`. -/
theorem isDiscreteEulerLagrange_iff_isScalarDiscreteEulerLagrange (Ld : ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) :
    IsDiscreteEulerLagrange Ld q ↔ IsScalarDiscreteEulerLagrange Ld q := by
  simp only [isDiscreteEulerLagrange_iff, isScalarDiscreteEulerLagrange_iff,
    strongDual_real_eq_zero_iff, add_apply]; rfl

/-- Scalar discrete Hamilton's principle on `ℝ`. -/
theorem isStationary_discreteActionSum_iff_isScalarDiscreteEulerLagrange {Ld : ℝ → ℝ → ℝ}
    {N : ℕ} {q : Fin (N + 1) → ℝ}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → ℝ, IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0) ↔
      IsScalarDiscreteEulerLagrange Ld q :=
  (isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLd).trans
    (isDiscreteEulerLagrange_iff_isScalarDiscreteEulerLagrange Ld q)

/-- Scalar momentum-matching equivalence on `ℝ`. -/
theorem isScalarDiscreteEulerLagrange_iff_exists_momentum (Ld : ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) : IsScalarDiscreteEulerLagrange Ld q ↔
      ∃ p : Fin (N + 1) → ℝ, ∀ j : Fin N,
        p j.castSucc = scalarDiscreteMomentumMinus Ld (q j.castSucc) (q j.succ) ∧
        p j.succ = scalarDiscreteMomentumPlus Ld (q j.castSucc) (q j.succ) := by
  rw [← exists_seq_of_match]
  simp only [isScalarDiscreteEulerLagrange_iff, scalarDiscreteMomentumPlus_def,
    scalarDiscreteMomentumMinus_def, eq_neg_iff_add_eq_zero]; rfl
end ScalarTwoPoint

/-! ### 2. Three-Point / Internal-Stage Discrete Variational Mechanics -/

section StageDefs
variable {E : Type*}
/-- Three-point / internal-stage discrete action sum
$\sum_{j=0}^{N-1} L_s(q_j, q_j^{\mathrm{mid}}, q_{j+1})$. -/
def stageDiscreteActionSum (Ls : E → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E)
    (qmid : Fin N → E) : ℝ := ∑ j : Fin N, Ls (q j.castSucc) (qmid j) (q j.succ)

lemma stageDiscreteActionSum_def (Ls : E → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E)
    (qmid : Fin N → E) :
    stageDiscreteActionSum Ls q qmid = ∑ j : Fin N, Ls (q j.castSucc) (qmid j) (q j.succ) := rfl

@[simp, grind =] lemma stageDiscreteActionSum_zero (Ls : E → E → E → ℝ) (q : Fin 1 → E)
    (qmid : Fin 0 → E) : stageDiscreteActionSum Ls q qmid = 0 := by
  simp [stageDiscreteActionSum_def]

/-- Splitting the last panel off `stageDiscreteActionSum` on `N + 1` intervals. -/
theorem stageDiscreteActionSum_succ (Ls : E → E → E → ℝ) {N : ℕ} (q : Fin (N + 2) → E)
    (qmid : Fin (N + 1) → E) : stageDiscreteActionSum Ls q qmid =
      stageDiscreteActionSum Ls (fun i ↦ q i.castSucc) (fun j ↦ qmid j.castSucc) +
        Ls (q (Fin.last N).castSucc) (qmid (Fin.last N)) (q (Fin.last (N + 1))) := by
  rw [stageDiscreteActionSum_def, stageDiscreteActionSum_def, Fin.sum_univ_castSucc, Fin.succ_last]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc])
end StageDefs

section StageEulerLagrange
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Internal-stage stationarity condition `D₂ Ls(q_j, qmid_j, q_{j+1}) = 0` on every panel `j`. -/
def IsStageInternalStationary (Ls : E → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E)
    (qmid : Fin N → E) : Prop :=
  ∀ j : Fin N, fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) = 0

@[simp, grind =] lemma isStageInternalStationary_iff {Ls : E → E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {qmid : Fin N → E} : IsStageInternalStationary Ls q qmid ↔
      ∀ j : Fin N, fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) = 0 := Iff.rfl

/-- Interior-vertex discrete Euler–Lagrange equations for a three-point stage Lagrangian `Ls`:
`D₃ Ls(q_j, qmid_j, q_{j+1}) + D₁ Ls(q_{j+1}, qmid_{j+1}, q_{j+2}) = 0`. -/
def IsStageDiscreteEulerLagrange (Ls : E → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E)
    (qmid : Fin N → E) : Prop := ∀ (j : Fin N) (hj : j.val + 1 < N),
      fderiv ℝ (fun z ↦ Ls (q j.castSucc) (qmid j) z) (q j.succ) +
        fderiv ℝ (fun x ↦ Ls x (qmid ⟨j.val + 1, hj⟩) (q ⟨j.val + 2, by omega⟩))
          (q j.succ) = 0

@[simp, grind =] lemma isStageDiscreteEulerLagrange_iff {Ls : E → E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {qmid : Fin N → E} :
    IsStageDiscreteEulerLagrange Ls q qmid ↔ ∀ (j : Fin N) (hj : j.val + 1 < N),
      fderiv ℝ (fun z ↦ Ls (q j.castSucc) (qmid j) z) (q j.succ) +
        fderiv ℝ (fun x ↦ Ls x (qmid ⟨j.val + 1, hj⟩) (q ⟨j.val + 2, by omega⟩))
          (q j.succ) = 0 :=
  Iff.rfl

/-- Left stage discrete Legendre transform $p_s^-(q_0, q_m, q_1) = -D_1 L_s(q_0, q_m, q_1)$. -/
noncomputable def stageDiscreteMomentumMinus (Ls : E → E → E → ℝ) (q₀ qm q₁ : E) :
    StrongDual ℝ E := -fderiv ℝ (fun x ↦ Ls x qm q₁) q₀

lemma stageDiscreteMomentumMinus_def (Ls : E → E → E → ℝ) (q₀ qm q₁ : E) :
    stageDiscreteMomentumMinus Ls q₀ qm q₁ = -fderiv ℝ (fun x ↦ Ls x qm q₁) q₀ := rfl

@[simp, grind =] lemma stageDiscreteMomentumMinus_apply (Ls : E → E → E → ℝ)
    (q₀ qm q₁ v : E) :
    stageDiscreteMomentumMinus Ls q₀ qm q₁ v = -fderiv ℝ (fun x ↦ Ls x qm q₁) q₀ v := rfl

/-- Right stage discrete Legendre transform $p_s^+(q_0, q_m, q_1) = D_3 L_s(q_0, q_m, q_1)$. -/
noncomputable def stageDiscreteMomentumPlus (Ls : E → E → E → ℝ) (q₀ qm q₁ : E) :
    StrongDual ℝ E := fderiv ℝ (fun z ↦ Ls q₀ qm z) q₁

lemma stageDiscreteMomentumPlus_def (Ls : E → E → E → ℝ) (q₀ qm q₁ : E) :
    stageDiscreteMomentumPlus Ls q₀ qm q₁ = fderiv ℝ (fun z ↦ Ls q₀ qm z) q₁ := rfl

@[simp, grind =] lemma stageDiscreteMomentumPlus_apply (Ls : E → E → E → ℝ)
    (q₀ qm q₁ v : E) :
    stageDiscreteMomentumPlus Ls q₀ qm q₁ v = fderiv ℝ (fun z ↦ Ls q₀ qm z) q₁ v := rfl

/-- Exact joint first variation of `stageDiscreteActionSum` on `N + 1` panels under arbitrary
vertex and internal-stage perturbations `(δq, δqmid)`. -/
theorem hasDerivAt_stageDiscreteActionSum {Ls : E → E → E → ℝ} {N : ℕ}
    (q δq : Fin (N + 2) → E) (qmid δqmid : Fin (N + 1) → E)
    (hLs : ∀ j : Fin (N + 1), DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ stageDiscreteActionSum Ls (fun i ↦ q i + ε • δq i)
        (fun j ↦ qmid j + ε • δqmid j))
      ((-stageDiscreteMomentumMinus Ls (q 0) (qmid 0) (q 1) (δq 0) +
        stageDiscreteMomentumPlus Ls (q (Fin.last N).castSucc) (qmid (Fin.last N))
          (q (Fin.last (N + 1))) (δq (Fin.last (N + 1))) +
        ∑ k : Fin N,
          (fderiv ℝ (fun z ↦ Ls (q k.castSucc.castSucc) (qmid k.castSucc) z)
              (q k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ls x (qmid k.succ) (q k.succ.succ)) (q k.castSucc.succ))
            (δq k.castSucc.succ)) +
        ∑ j : Fin (N + 1),
          fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) (δqmid j)) 0 := by
  simpa [stageDiscreteActionSum_def, stageDiscreteMomentumMinus_apply,
    stageDiscreteMomentumPlus_apply] using hasDerivAt_stage_sum_core q δq qmid δqmid hLs

/-- Under fixed-endpoint vertex variations `δq`, boundary terms drop out of the joint first
variation of `stageDiscreteActionSum`. -/
theorem hasDerivAt_stageDiscreteActionSum_of_isFixedEndpointVariation {Ls : E → E → E → ℝ}
    {N : ℕ} (q δq : Fin (N + 2) → E) (qmid δqmid : Fin (N + 1) → E)
    (hLs : ∀ j : Fin (N + 1), DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) (hfix : IsFixedEndpointVariation δq) :
    HasDerivAt (fun ε : ℝ ↦ stageDiscreteActionSum Ls (fun i ↦ q i + ε • δq i)
        (fun j ↦ qmid j + ε • δqmid j))
      ((∑ k : Fin N,
        (fderiv ℝ (fun z ↦ Ls (q k.castSucc.castSucc) (qmid k.castSucc) z) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ls x (qmid k.succ) (q k.succ.succ)) (q k.castSucc.succ))
          (δq k.castSucc.succ)) +
        ∑ j : Fin (N + 1),
          fderiv ℝ (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) (δqmid j)) 0 := by
  have h := hasDerivAt_stageDiscreteActionSum q δq qmid δqmid hLs
  rw [hfix.1, hfix.2, map_zero, map_zero, neg_zero, add_zero, zero_add] at h; exact h

/-- Stage Discrete Hamilton's Principle: stationarity of `stageDiscreteActionSum` under all
fixed-endpoint vertex variations and unconstrained internal-stage variations is equivalent to
`IsStageInternalStationary ∧ IsStageDiscreteEulerLagrange`. -/
theorem isStationary_stageDiscreteActionSum_iff {Ls : E → E → E → ℝ} {N : ℕ}
    {q : Fin (N + 1) → E} {qmid : Fin N → E}
    (hLs : ∀ j : Fin N, DifferentiableAt ℝ (fun t : E × E × E ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) :
    (∀ (δq : Fin (N + 1) → E) (δqmid : Fin N → E), IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ stageDiscreteActionSum Ls (fun i ↦ q i + ε • δq i)
        (fun j ↦ qmid j + ε • δqmid j)) 0 0) ↔
      (IsStageInternalStationary Ls q qmid ∧ IsStageDiscreteEulerLagrange Ls q qmid) :=
  isStationary_stage_core hLs

/-- Interior-vertex stage Euler–Lagrange equations hold iff there exists a momentum sequence
matching the left and right stage discrete Legendre transforms on every panel. -/
theorem isStageDiscreteEulerLagrange_iff_exists_momentum (Ls : E → E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) (qmid : Fin N → E) : IsStageDiscreteEulerLagrange Ls q qmid ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = stageDiscreteMomentumMinus Ls (q j.castSucc) (qmid j) (q j.succ) ∧
        p j.succ = stageDiscreteMomentumPlus Ls (q j.castSucc) (qmid j) (q j.succ) := by
  rw [← exists_seq_of_match]
  simp only [isStageDiscreteEulerLagrange_iff, stageDiscreteMomentumPlus_def,
    stageDiscreteMomentumMinus_def, eq_neg_iff_add_eq_zero]; rfl

/-- Joint stage stationarity equivalence with internal-stage stationarity and momentum matching. -/
theorem stageStationarity_iff_exists_momentum (Ls : E → E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) (qmid : Fin N → E) :
    (IsStageInternalStationary Ls q qmid ∧ IsStageDiscreteEulerLagrange Ls q qmid) ↔
      (IsStageInternalStationary Ls q qmid ∧
        ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
          p j.castSucc = stageDiscreteMomentumMinus Ls (q j.castSucc) (qmid j) (q j.succ) ∧
          p j.succ = stageDiscreteMomentumPlus Ls (q j.castSucc) (qmid j) (q j.succ)) :=
  and_congr_right fun _ ↦ isStageDiscreteEulerLagrange_iff_exists_momentum Ls q qmid
end StageEulerLagrange

section ScalarStage
/-- Scalar internal-stage stationarity condition on `ℝ`. -/
def IsScalarStageInternalStationary (Ls : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) (qmid : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, deriv (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) = 0

@[simp, grind =] lemma isScalarStageInternalStationary_iff {Ls : ℝ → ℝ → ℝ → ℝ} {N : ℕ}
    {q : Fin (N + 1) → ℝ} {qmid : Fin N → ℝ} :
    IsScalarStageInternalStationary Ls q qmid ↔
      ∀ j : Fin N, deriv (fun m ↦ Ls (q j.castSucc) m (q j.succ)) (qmid j) = 0 := Iff.rfl

/-- Scalar interior-vertex discrete Euler–Lagrange equations for a three-point stage
Lagrangian. -/
def IsScalarStageDiscreteEulerLagrange (Ls : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) (qmid : Fin N → ℝ) : Prop :=
  ∀ (j : Fin N) (hj : j.val + 1 < N),
    deriv (fun z ↦ Ls (q j.castSucc) (qmid j) z) (q j.succ) +
      deriv (fun x ↦ Ls x (qmid ⟨j.val + 1, hj⟩) (q ⟨j.val + 2, by omega⟩)) (q j.succ) = 0

@[simp, grind =] lemma isScalarStageDiscreteEulerLagrange_iff {Ls : ℝ → ℝ → ℝ → ℝ} {N : ℕ}
    {q : Fin (N + 1) → ℝ} {qmid : Fin N → ℝ} :
    IsScalarStageDiscreteEulerLagrange Ls q qmid ↔ ∀ (j : Fin N) (hj : j.val + 1 < N),
      deriv (fun z ↦ Ls (q j.castSucc) (qmid j) z) (q j.succ) +
        deriv (fun x ↦ Ls x (qmid ⟨j.val + 1, hj⟩) (q ⟨j.val + 2, by omega⟩))
          (q j.succ) = 0 :=
  Iff.rfl

/-- Scalar left stage discrete Legendre transform $-\partial_1 L_s(q_0, q_m, q_1)$. -/
noncomputable def scalarStageMomentumMinus (Ls : ℝ → ℝ → ℝ → ℝ) (q₀ qm q₁ : ℝ) : ℝ :=
  -deriv (fun x ↦ Ls x qm q₁) q₀

lemma scalarStageMomentumMinus_def (Ls : ℝ → ℝ → ℝ → ℝ) (q₀ qm q₁ : ℝ) :
    scalarStageMomentumMinus Ls q₀ qm q₁ = -deriv (fun x ↦ Ls x qm q₁) q₀ := rfl

/-- Scalar right stage discrete Legendre transform $\partial_3 L_s(q_0, q_m, q_1)$. -/
noncomputable def scalarStageMomentumPlus (Ls : ℝ → ℝ → ℝ → ℝ) (q₀ qm q₁ : ℝ) : ℝ :=
  deriv (fun z ↦ Ls q₀ qm z) q₁

lemma scalarStageMomentumPlus_def (Ls : ℝ → ℝ → ℝ → ℝ) (q₀ qm q₁ : ℝ) :
    scalarStageMomentumPlus Ls q₀ qm q₁ = deriv (fun z ↦ Ls q₀ qm z) q₁ := rfl

lemma stageDiscreteMomentumMinus_apply_one (Ls : ℝ → ℝ → ℝ → ℝ)
    (q₀ qm q₁ : ℝ) :
    stageDiscreteMomentumMinus Ls q₀ qm q₁ 1 = scalarStageMomentumMinus Ls q₀ qm q₁ := rfl

lemma stageDiscreteMomentumPlus_apply_one (Ls : ℝ → ℝ → ℝ → ℝ)
    (q₀ qm q₁ : ℝ) :
    stageDiscreteMomentumPlus Ls q₀ qm q₁ 1 = scalarStageMomentumPlus Ls q₀ qm q₁ := rfl

/-- On `ℝ`, `IsStageInternalStationary` is equivalent to `IsScalarStageInternalStationary`. -/
theorem isStageInternalStationary_iff_isScalarStageInternalStationary (Ls : ℝ → ℝ → ℝ → ℝ)
    {N : ℕ} (q : Fin (N + 1) → ℝ) (qmid : Fin N → ℝ) :
    IsStageInternalStationary Ls q qmid ↔ IsScalarStageInternalStationary Ls q qmid := by
  simp only [isStageInternalStationary_iff, isScalarStageInternalStationary_iff,
    strongDual_real_eq_zero_iff]; rfl

/-- On `ℝ`, `IsStageDiscreteEulerLagrange` is equivalent to
`IsScalarStageDiscreteEulerLagrange`. -/
theorem isStageDiscreteEulerLagrange_iff_isScalarStageDiscreteEulerLagrange
    (Ls : ℝ → ℝ → ℝ → ℝ) {N : ℕ} (q : Fin (N + 1) → ℝ) (qmid : Fin N → ℝ) :
    IsStageDiscreteEulerLagrange Ls q qmid ↔ IsScalarStageDiscreteEulerLagrange Ls q qmid := by
  simp only [isStageDiscreteEulerLagrange_iff, isScalarStageDiscreteEulerLagrange_iff,
    strongDual_real_eq_zero_iff, add_apply]; rfl

/-- Scalar stage discrete Hamilton's principle on `ℝ`. -/
theorem isStationary_stageDiscreteActionSum_iff_scalar {Ls : ℝ → ℝ → ℝ → ℝ} {N : ℕ}
    {q : Fin (N + 1) → ℝ} {qmid : Fin N → ℝ}
    (hLs : ∀ j : Fin N, DifferentiableAt ℝ (fun t : ℝ × ℝ × ℝ ↦ Ls t.1 t.2.1 t.2.2)
      (q j.castSucc, qmid j, q j.succ)) :
    (∀ (δq : Fin (N + 1) → ℝ) (δqmid : Fin N → ℝ), IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ stageDiscreteActionSum Ls (fun i ↦ q i + ε • δq i)
        (fun j ↦ qmid j + ε • δqmid j)) 0 0) ↔
      (IsScalarStageInternalStationary Ls q qmid ∧
        IsScalarStageDiscreteEulerLagrange Ls q qmid) :=
  (isStationary_stageDiscreteActionSum_iff hLs).trans
    (and_congr (isStageInternalStationary_iff_isScalarStageInternalStationary Ls q qmid)
      (isStageDiscreteEulerLagrange_iff_isScalarStageDiscreteEulerLagrange Ls q qmid))

/-- Scalar stage momentum-matching equivalence on `ℝ`. -/
theorem scalarStageStationarity_iff_exists_momentum (Ls : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (q : Fin (N + 1) → ℝ) (qmid : Fin N → ℝ) :
    (IsScalarStageInternalStationary Ls q qmid ∧ IsScalarStageDiscreteEulerLagrange Ls q qmid) ↔
      (IsScalarStageInternalStationary Ls q qmid ∧
        ∃ p : Fin (N + 1) → ℝ, ∀ j : Fin N,
          p j.castSucc = scalarStageMomentumMinus Ls (q j.castSucc) (qmid j) (q j.succ) ∧
          p j.succ = scalarStageMomentumPlus Ls (q j.castSucc) (qmid j) (q j.succ)) := by
  refine and_congr_right fun _ ↦ ?_
  rw [← exists_seq_of_match]
  simp only [isScalarStageDiscreteEulerLagrange_iff, scalarStageMomentumPlus_def,
    scalarStageMomentumMinus_def, eq_neg_iff_add_eq_zero]; rfl
end ScalarStage

/-! ### 3. Planar $2 \times 2$ Implicit Symplectic Pairs and Jacobian Criterion -/

section PlanarSymplectic
/-- On any real inner product space `E`, `TauCeti.stdSymplecticForm` coincides with
`SeparableSplitting.pairingSymplecticForm`. -/
theorem stdSymplecticForm_eq_pairingSymplecticForm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E × E) :
    TauCeti.stdSymplecticForm u v = SeparableSplitting.pairingSymplecticForm u v := by
  simp [TauCeti.stdSymplecticForm_apply, SeparableSplitting.pairingSymplecticForm_apply,
    real_inner_comm]

/-- Continuous linear action of a `2 × 2` real matrix `M` on `ℝ × ℝ`. -/
def matrixToProdCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma matrixToProdCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToProdCLM M =
      (M 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          M 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (M 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          M 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

@[simp, grind =] lemma matrixToProdCLM_apply_fst (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    (matrixToProdCLM M z).1 = M 0 0 * z.1 + M 0 1 * z.2 := rfl

@[simp, grind =] lemma matrixToProdCLM_apply_snd (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    (matrixToProdCLM M z).2 = M 1 0 * z.1 + M 1 1 * z.2 := rfl

/-- The identity `2 × 2` matrix acts as `ContinuousLinearMap.id ℝ (ℝ × ℝ)`. -/
@[simp, grind =] theorem matrixToProdCLM_one :
    matrixToProdCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_ <;> simp

/-- `matrixToProdCLM` respects matrix multiplication as continuous linear map composition. -/
@[simp, grind =] theorem matrixToProdCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixToProdCLM (A * B) = (matrixToProdCLM A).comp (matrixToProdCLM B) := by
  refine ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_ <;>
    simp only [matrixToProdCLM_apply_fst, matrixToProdCLM_apply_snd,
      ContinuousLinearMap.comp_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Compatibility of `matrixToProdCLM` with `Matrix.mulVec` via
`(LinearEquiv.finTwoArrow ℝ ℝ).symm`. -/
theorem finTwoArrow_symm_matrixToProdCLM (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ × ℝ) :
    (LinearEquiv.finTwoArrow ℝ ℝ).symm (matrixToProdCLM M z) =
      M.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm z) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Pullback of `TauCeti.stdSymplecticForm` along `matrixToProdCLM M` scales by `M.det`. -/
theorem stdSymplecticForm_matrixToProdCLM (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (matrixToProdCLM M u) (matrixToProdCLM M v) =
      M.det * TauCeti.stdSymplecticForm u v := by
  simp only [TauCeti.stdSymplecticForm_real_apply,
    matrixToProdCLM_apply_fst, matrixToProdCLM_apply_snd, Matrix.det_fin_two]; ring

/-- A `2 × 2` real matrix preserves `TauCeti.stdSymplecticForm` on `ℝ × ℝ` iff `M.det = 1`. -/
theorem stdSymplecticForm_matrixToProdCLM_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ u v : ℝ × ℝ,
      TauCeti.stdSymplecticForm (matrixToProdCLM M u) (matrixToProdCLM M v) =
        TauCeti.stdSymplecticForm u v) ↔ M.det = 1 := by
  constructor
  · intro h; have h01 := h (1, 0) (0, 1); rw [stdSymplecticForm_matrixToProdCLM] at h01
    simpa [TauCeti.stdSymplecticForm_real_apply] using h01
  · intro hdet u v; rw [stdSymplecticForm_matrixToProdCLM, hdet, one_mul]

/-- A `2 × 2` real matrix satisfies `SeparableSplitting.IsSymplecticLinear` iff `M.det = 1`. -/
theorem isSymplecticLinear_matrixToProdCLM_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    SeparableSplitting.IsSymplecticLinear (matrixToProdCLM M) ↔ M.det = 1 := by
  simp only [SeparableSplitting.isSymplecticLinear_iff,
    ← stdSymplecticForm_eq_pairingSymplecticForm]
  exact stdSymplecticForm_matrixToProdCLM_iff M

/-- For square matrices `A, B` over a field with equal nonzero determinant,
`(A⁻¹ * B).det = 1`. -/
theorem det_inv_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    {A B : Matrix n n K} (hdet : A.det = B.det) (hA : A.det ≠ 0) : (A⁻¹ * B).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet,
    inv_mul_cancel₀ (hdet ▸ hA)]

/-- Implicit linear symplectic pair theorem: equal nonzero determinants imply `(A⁻¹ * B).det = 1`,
`A * (A⁻¹ * B) = B`, preservation of `TauCeti.stdSymplecticForm`, and `IsSymplecticLinear`. -/
theorem implicitSymplecticPair_linear {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = B.det) (hA : A.det ≠ 0) :
    (A⁻¹ * B).det = 1 ∧ A * (A⁻¹ * B) = B ∧
      (∀ u v : ℝ × ℝ,
        TauCeti.stdSymplecticForm
            (matrixToProdCLM (A⁻¹ * B) u) (matrixToProdCLM (A⁻¹ * B) v) =
          TauCeti.stdSymplecticForm u v) ∧
      SeparableSplitting.IsSymplecticLinear (matrixToProdCLM (A⁻¹ * B)) := by
  have h1 : (A⁻¹ * B).det = 1 := det_inv_mul_eq_one hdet hA
  exact ⟨h1, Matrix.mul_nonsing_inv_cancel_left A B (isUnit_iff_ne_zero.mpr hA),
    (stdSymplecticForm_matrixToProdCLM_iff _).mpr h1,
    (isSymplecticLinear_matrixToProdCLM_iff _).mpr h1⟩

/-- Equivalence between `(matrixToProdCLM A).comp DΦ = matrixToProdCLM B` and the `Matrix.mulVec`
relation `∀ δ, A.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm (DΦ δ)) =
B.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm δ)`. -/
theorem comp_matrixToProdCLM_iff_mulVec (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (matrixToProdCLM A).comp DΦ = matrixToProdCLM B ↔
      ∀ δ : ℝ × ℝ, A.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm (DΦ δ)) =
        B.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm δ) := by
  constructor
  · intro h δ
    rw [← finTwoArrow_symm_matrixToProdCLM, ← finTwoArrow_symm_matrixToProdCLM]
    exact congrArg (LinearEquiv.finTwoArrow ℝ ℝ).symm (DFunLike.congr_fun h δ)
  · intro h; refine ContinuousLinearMap.ext fun δ ↦ ?_
    apply (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective
    rw [ContinuousLinearMap.comp_apply, finTwoArrow_symm_matrixToProdCLM,
      finTwoArrow_symm_matrixToProdCLM]
    exact h δ

/-- Implicit nonlinear planar symplectic transition theorem: if `HasFDerivAt Φ DΦ z` and
`(matrixToProdCLM A).comp DΦ = matrixToProdCLM B` with `A.det = B.det ≠ 0`, then `DΦ` equals
`matrixToProdCLM (A⁻¹ * B)`, preserves `TauCeti.stdSymplecticForm`, witnesses
`IsSymplecticFDerivAt Φ z`, and has unit coordinate Jacobian determinant. -/
theorem implicitSymplecticTransition {Φ : ℝ × ℝ → ℝ × ℝ} {DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {z : ℝ × ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ} (hΦ : HasFDerivAt Φ DΦ z)
    (himp : (matrixToProdCLM A).comp DΦ = matrixToProdCLM B) (hdet : A.det = B.det)
    (hA : A.det ≠ 0) : DΦ = matrixToProdCLM (A⁻¹ * B) ∧
      (∀ u v, TauCeti.stdSymplecticForm (DΦ u) (DΦ v) = TauCeti.stdSymplecticForm u v) ∧
      SeparableSplitting.IsSymplecticFDerivAt Φ z ∧
      (DΦ (1, 0)).1 * (DΦ (0, 1)).2 - (DΦ (1, 0)).2 * (DΦ (0, 1)).1 = 1 := by
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hDΦ : DΦ = matrixToProdCLM (A⁻¹ * B) := by
    rw [← ContinuousLinearMap.id_comp DΦ, ← matrixToProdCLM_one, ← hinvA,
      matrixToProdCLM_mul, ContinuousLinearMap.comp_assoc, himp, ← matrixToProdCLM_mul]
  obtain ⟨_, _, hstd, hsym⟩ := implicitSymplecticPair_linear hdet hA
  have hstd' : ∀ u v,
      TauCeti.stdSymplecticForm (DΦ u) (DΦ v) = TauCeti.stdSymplecticForm u v := by
    rwa [hDΦ]
  have hjac : (DΦ (1, 0)).1 * (DΦ (0, 1)).2 - (DΦ (1, 0)).2 * (DΦ (0, 1)).1 = 1 := by
    have h01 := hstd' (1, 0) (0, 1)
    simp only [TauCeti.stdSymplecticForm_real_apply] at h01
    linarith
  exact ⟨hDΦ, hstd', ⟨DΦ, hΦ, hDΦ ▸ hsym⟩, hjac⟩

/-- Corollary of `implicitSymplecticTransition` from the `Matrix.mulVec` implicit relation. -/
theorem implicitSymplecticTransition_of_mulVec {Φ : ℝ × ℝ → ℝ × ℝ}
    {DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hΦ : HasFDerivAt Φ DΦ z)
    (hmul : ∀ δ : ℝ × ℝ, A.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm (DΦ δ)) =
      B.mulVec ((LinearEquiv.finTwoArrow ℝ ℝ).symm δ))
    (hdet : A.det = B.det) (hA : A.det ≠ 0) : DΦ = matrixToProdCLM (A⁻¹ * B) ∧
      (∀ u v, TauCeti.stdSymplecticForm (DΦ u) (DΦ v) = TauCeti.stdSymplecticForm u v) ∧
      SeparableSplitting.IsSymplecticFDerivAt Φ z ∧
      (DΦ (1, 0)).1 * (DΦ (0, 1)).2 - (DΦ (1, 0)).2 * (DΦ (0, 1)).1 = 1 :=
  implicitSymplecticTransition hΦ ((comp_matrixToProdCLM_iff_mulVec A B DΦ).mpr hmul) hdet hA
end PlanarSymplectic

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
private lemma deriv_freeParticle_left (x y : ℝ) :
    deriv (fun s : ℝ ↦ (y - s) ^ 2 / 2) x = -(y - x) := by
  rw [((((hasDerivAt_id' x).const_sub y).fun_pow 2).div_const 2).deriv]; ring

private lemma deriv_freeParticle_right (x y : ℝ) :
    deriv (fun s : ℝ ↦ (s - x) ^ 2 / 2) y = y - x := by
  rw [((((hasDerivAt_id' y).sub_const x).fun_pow 2).div_const 2).deriv]; ring

/-- Positive two-point witness: any affine trajectory `q i = q₀ + i * v` satisfies the discrete
Euler–Lagrange equations for the free-particle discrete Lagrangian `(y - x)^2 / 2`. -/
theorem isScalarDiscreteEulerLagrange_freeParticle_affine {N : ℕ} (q₀ v : ℝ) :
    IsScalarDiscreteEulerLagrange (fun x y : ℝ ↦ (y - x) ^ 2 / 2)
      (fun i : Fin (N + 1) ↦ q₀ + (i.val : ℝ) * v) := by
  intro j hj; rw [deriv_freeParticle_right, deriv_freeParticle_left]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring

/-- Negative two-point sharpness witness: for `(y - x)^2 / 2`, the spike `(0, 1, 0)` violates
`IsScalarDiscreteEulerLagrange` and fails fixed-endpoint stationarity of `discreteActionSum`. -/
theorem not_isStationary_freeParticle_spike :
    let Ld : ℝ → ℝ → ℝ := fun x y ↦ (y - x) ^ 2 / 2
    let q : Fin 3 → ℝ := fun i ↦ if i.val = 1 then 1 else 0
    ¬ IsScalarDiscreteEulerLagrange Ld q ∧
      ¬ (∀ δq : Fin 3 → ℝ, IsFixedEndpointVariation δq →
          HasDerivAt (fun ε : ℝ ↦ discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 0) := by
  intro Ld q
  have hnotEL : ¬ IsScalarDiscreteEulerLagrange Ld q := by
    intro h; have h0 := h 0 (by decide)
    rw [deriv_freeParticle_right, deriv_freeParticle_left] at h0; norm_num [q] at h0
  have hdiff : ∀ j : Fin 2,
      DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ) := by
    intro j
    have hfun : Function.uncurry Ld = fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2 * (2 : ℝ)⁻¹ := by
      funext ⟨x, y⟩; simp [Ld, div_eq_mul_inv]
    rw [hfun]
    exact ((differentiableAt_snd.fun_sub differentiableAt_fst).fun_pow 2).mul_const (2 : ℝ)⁻¹
  exact ⟨hnotEL, fun hstat ↦ hnotEL
    ((isStationary_discreteActionSum_iff_isScalarDiscreteEulerLagrange hdiff).mp hstat)⟩

private lemma deriv_quadStage_mid (x m z : ℝ) :
    deriv (fun s : ℝ ↦ (s - x) ^ 2 + (z - s) ^ 2) m = 2 * (m - x) - 2 * (z - m) := by
  rw [((((hasDerivAt_id' m).sub_const x).fun_pow 2).fun_add
    (((hasDerivAt_id' m).const_sub z).fun_pow 2)).deriv]; ring

private lemma deriv_quadStage_left (x m z : ℝ) :
    deriv (fun s : ℝ ↦ (m - s) ^ 2 + (z - m) ^ 2) x = -2 * (m - x) := by
  rw [((((hasDerivAt_id' x).const_sub m).fun_pow 2).fun_add
    (hasDerivAt_const x ((z - m) ^ 2))).deriv]; ring

private lemma deriv_quadStage_right (x m z : ℝ) :
    deriv (fun s : ℝ ↦ (m - x) ^ 2 + (s - m) ^ 2) z = 2 * (z - m) := by
  rw [((hasDerivAt_const z ((m - x) ^ 2)).fun_add
    (((hasDerivAt_id' z).sub_const m).fun_pow 2)).deriv]; ring

/-- Positive three-point stage witness: on `(m - x)^2 + (z - m)^2`, any affine trajectory with
exact midpoints satisfies both internal-stage stationarity and vertex discrete Euler–Lagrange. -/
theorem isStageStationary_midpointQuadratic_affine {N : ℕ} (q₀ v : ℝ) :
    let Ls : ℝ → ℝ → ℝ → ℝ := fun x m z ↦ (m - x) ^ 2 + (z - m) ^ 2
    let q : Fin (N + 1) → ℝ := fun i ↦ q₀ + (i.val : ℝ) * v
    let qmid : Fin N → ℝ := fun j ↦ q₀ + ((j.val : ℝ) + 1 / 2) * v
    IsScalarStageInternalStationary Ls q qmid ∧ IsScalarStageDiscreteEulerLagrange Ls q qmid := by
  intro Ls q qmid; refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [deriv_quadStage_mid]
    simp only [q, qmid, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
  · rw [deriv_quadStage_right, deriv_quadStage_left]
    simp only [q, qmid, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

/-- Negative stage-stationarity sharpness witness: offsetting the internal midpoint away from
`(q₀ + q₁) / 2` violates `IsScalarStageInternalStationary`. -/
theorem not_isStageInternalStationary_midpointQuadratic_offset :
    ¬ IsScalarStageInternalStationary (fun x m z : ℝ ↦ (m - x) ^ 2 + (z - m) ^ 2)
      (0 : Fin 2 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  intro h; have h0 := h 0; rw [deriv_quadStage_mid] at h0; norm_num at h0

/-- Positive planar implicit symplectic pair witness: for every `h : ℝ`, the implicit midpoint
harmonic oscillator pair `A = [[1, -h/2], [h/2, 1]]`, `B = [[1, h/2], [-h/2, 1]]` has equal
determinant `1 + h^2 / 4 > 0` and induces a symplectic transition `A⁻¹ * B`. -/
theorem implicitSymplecticPair_crankNicolson (h : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => -(h / 2)
      | ⟨1, _⟩, ⟨0, _⟩ => h / 2 | ⟨1, _⟩, ⟨1, _⟩ => 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => h / 2
      | ⟨1, _⟩, ⟨0, _⟩ => -(h / 2) | ⟨1, _⟩, ⟨1, _⟩ => 1
    (A⁻¹ * B).det = 1 ∧
      SeparableSplitting.IsSymplecticLinear (matrixToProdCLM (A⁻¹ * B)) := by
  intro A B
  have hdetA : A.det = 1 + h ^ 2 / 4 := by
    rw [Matrix.det_fin_two]; simp only [A, Matrix.of_apply]; ring
  have hdetB : B.det = 1 + h ^ 2 / 4 := by
    rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply]; ring
  obtain ⟨h1, _, _, hsym⟩ := implicitSymplecticPair_linear (hdetA.trans hdetB.symm)
    (by rw [hdetA]; positivity)
  exact ⟨h1, hsym⟩

/-- Negative planar symplecticity sharpness witness: when `A = I` and `B = diag(2, 1)` have unequal
determinants (`1 ≠ 2`), `matrixToProdCLM (A⁻¹ * B)` fails `IsSymplecticLinear`. -/
theorem not_isSymplecticLinear_diagTwoOne :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1
    ¬ SeparableSplitting.IsSymplecticLinear (matrixToProdCLM (A⁻¹ * B)) := by
  intro A B; rw [isSymplecticLinear_matrixToProdCLM_iff]
  have hdetB : B.det = 2 := by rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply]; ring
  simp [A, hdetB]
end Witnesses

end VariationalIntegrator

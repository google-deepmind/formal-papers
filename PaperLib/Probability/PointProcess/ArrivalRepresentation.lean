module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Probability.Distributions.PhaseType.Absorption
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Matrix.Normed

/-!
# Matrix-Exponential Point-Process Representations (MAPs and RAPs)

This module develops finite-dimensional matrix-exponential point-process representations
$(\nu, G_0, G_1)$ (Asmussen & Bladt 1999) on a finite phase space $\iota$, covering Markovian
arrival processes (MAPs), rational arrival processes (RAPs), $k$-fold inter-arrival joint
densities, conservation of probability mass, equivalence of representations, and the canonical
one-state homogeneous Poisson witness:

1. **Representations and Markovian arrival processes**: `ProbabilityTheory.ArrivalRepresentation`
   packaging an initial row vector $\nu : \iota \to \mathbb{R}$, a hidden-phase generator
   $G_0 \in \mathbb{R}^{\iota \times \iota}$, and an arrival-transition matrix
   $G_1 \in \mathbb{R}^{\iota \times \iota}$, together with `ProbabilityTheory.IsMarkovianArrival`
   ($\nu \ge 0$, $G_1$ entrywise nonnegative, $G_0$ Metzler, and $G_0 \mathbf{1} \le 0$).
2. **Inter-arrival joint densities and phase-type specialization**:
   `ProbabilityTheory.jointDensity`
   $f_k(t_1, \dots, t_k) = \nu \exp(G_0 t_1) G_1 \cdots \exp(G_0 t_k) G_1 \mathbf{1}$, boundary
   evaluations at $k = 0$, $k = 1$, and $t = 0$, global continuity on $\mathbb{R}^k$
   (`ProbabilityTheory.continuous_jointDensity`), and identification of the $1$-dimensional
   density with `PaperLib.ProbabilityTheory.phaseTypePDF` under row-sum conservation
   (`ProbabilityTheory.jointDensity_one_eq_phaseTypePDF`).
3. **Rational arrival processes, positivity, conservation, and equivalence**:
   `ProbabilityTheory.IsRationalArrival`, `ProbabilityTheory.HasStrictlyPositiveDensities`,
   `ProbabilityTheory.IsConservativeArrival`, `ProbabilityTheory.AreEquivalentArrivals`,
   continuity extension of equivalence from $(0, \infty)^k$ to $[0, \infty)^k$
   (`ProbabilityTheory.AreEquivalentArrivals.jointDensity_eq_of_nonneg`), and the inclusion
   `ProbabilityTheory.IsMarkovianArrival.isRationalArrival`.
4. **Canonical homogeneous Poisson witness**: `ProbabilityTheory.poissonArrivalRep` on
   $\mathrm{Fin}\ 1$, proved to be Markovian, conservative, and strictly positive on all
   inter-arrival tuples for rate $\lambda > 0$.

## Main declarations

* `ProbabilityTheory.ArrivalRepresentation`, `ProbabilityTheory.IsMarkovianArrival`,
  `ProbabilityTheory.isMarkovianArrival_def`, `ProbabilityTheory.isMarkovianArrival_iff`.
* `ProbabilityTheory.jointDensity`, `ProbabilityTheory.jointDensity_def`,
  `ProbabilityTheory.jointDensity_zero_dim`, `ProbabilityTheory.jointDensity_one`,
  `ProbabilityTheory.jointDensity_zero_time`, `ProbabilityTheory.continuous_jointDensity`,
  `ProbabilityTheory.jointDensity_one_eq_phaseTypePDF`.
* `ProbabilityTheory.IsRationalArrival`, `ProbabilityTheory.isRationalArrival_def`,
  `ProbabilityTheory.HasStrictlyPositiveDensities`,
  `ProbabilityTheory.hasStrictlyPositiveDensities_def`,
  `ProbabilityTheory.IsConservativeArrival`, `ProbabilityTheory.isConservativeArrival_def`,
  `ProbabilityTheory.AreEquivalentArrivals`, `ProbabilityTheory.areEquivalentArrivals_def`,
  `ProbabilityTheory.AreEquivalentArrivals.jointDensity_eq_of_nonneg`.
* `ProbabilityTheory.IsMarkovianArrival.isRationalArrival`.
* `ProbabilityTheory.poissonArrivalRep`, `ProbabilityTheory.isMarkovianArrival_poissonArrivalRep`,
  `ProbabilityTheory.isConservativeArrival_poissonArrivalRep`,
  `ProbabilityTheory.hasStrictlyPositiveDensities_poissonArrivalRep`.

## References

* Oscar Peralta, *Rational arrival processes with strictly positive densities need not be
  Markovian*, arXiv:2603.28047 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open scoped Matrix Topology
open Filter PaperLib.ProbabilityTheory

/-! ### 1. Matrix-exponential point-process representations and Markovian arrivals -/

/-- A finite-dimensional matrix-exponential point-process representation `(ν, G₀, G₁)` indexed by
`ι`, consisting of an initial row vector `init`, a hidden-phase generator matrix `hiddenRate`,
and an arrival-transition matrix `arrivalRate` (Asmussen & Bladt 1999). -/
@[ext]
structure ArrivalRepresentation (ι : Type*) where
  /-- Initial phase distribution row vector `ν`. -/
  init : ι → ℝ
  /-- Hidden-phase generator matrix `G₀` governing inter-arrival evolution. -/
  hiddenRate : Matrix ι ι ℝ
  /-- Arrival-transition matrix `G₁` governing jumps at arrival epochs. -/
  arrivalRate : Matrix ι ι ℝ

section Markovian

variable {ι : Type*} [Fintype ι]

/-- A representation `(ν, G₀, G₁)` is a Markovian arrival process (MAP) if `ν ≥ 0`, `G₁` is
entrywise nonnegative, `G₀` is Metzler, and every row of `G₀` has nonpositive sum. -/
def IsMarkovianArrival (rep : ArrivalRepresentation ι) : Prop :=
  (∀ i, 0 ≤ rep.init i) ∧ rep.arrivalRate.IsEntrywiseNonneg ∧
    rep.hiddenRate.IsMetzler ∧ (∀ i, ∑ j, rep.hiddenRate i j ≤ 0)

/-- Definitional expansion of `ProbabilityTheory.IsMarkovianArrival`. -/
theorem isMarkovianArrival_def (rep : ArrivalRepresentation ι) :
    IsMarkovianArrival rep ↔
      (∀ i, 0 ≤ rep.init i) ∧ rep.arrivalRate.IsEntrywiseNonneg ∧
        rep.hiddenRate.IsMetzler ∧ (∀ i, ∑ j, rep.hiddenRate i j ≤ 0) :=
  Iff.rfl

/-- Elementwise characterization of `ProbabilityTheory.IsMarkovianArrival`. -/
@[simp]
theorem isMarkovianArrival_iff (rep : ArrivalRepresentation ι) :
    IsMarkovianArrival rep ↔
      (∀ i, 0 ≤ rep.init i) ∧
        (∀ i j, 0 ≤ rep.arrivalRate i j) ∧
        (∀ i j, i ≠ j → 0 ≤ rep.hiddenRate i j) ∧
        (∀ i, ∑ j, rep.hiddenRate i j ≤ 0) := by
  rw [isMarkovianArrival_def, Matrix.isEntrywiseNonneg_iff, Matrix.isMetzler_iff]

end Markovian

/-! ### 2. Inter-arrival joint densities and phase-type specialization -/

section JointDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-fold inter-arrival joint density
`f_k(t₁, …, t_k) = ν exp(G₀ t₁) G₁ ⋯ exp(G₀ t_k) G₁ 1` of a representation `(ν, G₀, G₁)`. -/
@[expose]
noncomputable def jointDensity (rep : ArrivalRepresentation ι) {k : ℕ} (t : Fin k → ℝ) : ℝ :=
  rep.init ⬝ᵥ
    ((List.ofFn fun i : Fin k ↦
        NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod *ᵥ
      (fun _ ↦ (1 : ℝ)))

/-- Definitional expansion of `ProbabilityTheory.jointDensity`. -/
theorem jointDensity_def (rep : ArrivalRepresentation ι) {k : ℕ} (t : Fin k → ℝ) :
    jointDensity rep t =
      rep.init ⬝ᵥ
        ((List.ofFn fun i : Fin k ↦
            NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod *ᵥ
          (fun _ ↦ (1 : ℝ))) :=
  rfl

/-- Zero-dimensional joint density reduces to `ν ⬝ᵥ 1`. -/
@[simp]
theorem jointDensity_zero_dim (rep : ArrivalRepresentation ι) (t : Fin 0 → ℝ) :
    jointDensity rep t = rep.init ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
  simp [jointDensity_def]

/-- One-dimensional joint density reduces to `ν ⬝ᵥ ((exp (t 0 • G₀) * G₁) *ᵥ 1)`. -/
@[simp]
theorem jointDensity_one (rep : ArrivalRepresentation ι) (t : Fin 1 → ℝ) :
    jointDensity rep t =
      rep.init ⬝ᵥ
        ((NormedSpace.exp (t 0 • rep.hiddenRate) * rep.arrivalRate) *ᵥ
          (fun _ ↦ (1 : ℝ))) := by
  simp [jointDensity_def]

/-- Evaluating `jointDensity` at `t = 0` yields `ν ⬝ᵥ (G₁ ^ k *ᵥ 1)`. -/
@[simp]
theorem jointDensity_zero_time (rep : ArrivalRepresentation ι) (k : ℕ) :
    jointDensity rep (0 : Fin k → ℝ) =
      rep.init ⬝ᵥ ((rep.arrivalRate ^ k) *ᵥ (fun _ ↦ (1 : ℝ))) := by
  simp [jointDensity_def]

/-- For every `k : ℕ`, `jointDensity rep` is continuous on `Fin k → ℝ`. -/
theorem continuous_jointDensity (rep : ArrivalRepresentation ι) (k : ℕ) :
    Continuous (fun t : Fin k → ℝ ↦ jointDensity rep t) := by
  let _ : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℝ)
  have hprod :
      Continuous fun t : Fin k → ℝ ↦
        (List.ofFn fun i : Fin k ↦
          NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod := by
    induction k with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil]
      exact continuous_const
    | succ k ih =>
      simp only [List.ofFn_succ, List.prod_cons]
      have h0 : Continuous fun t : Fin (k + 1) → ℝ ↦ t 0 • rep.hiddenRate :=
        (continuous_apply 0).smul continuous_const
      have hhead : Continuous fun t : Fin (k + 1) → ℝ ↦
          NormedSpace.exp (t 0 • rep.hiddenRate) * rep.arrivalRate :=
        (NormedSpace.exp_continuous.comp h0).mul continuous_const
      have htail : Continuous fun t : Fin (k + 1) → ℝ ↦
          (List.ofFn fun i : Fin k ↦
            NormedSpace.exp (t i.succ • rep.hiddenRate) * rep.arrivalRate).prod :=
        ih.comp (continuous_pi fun i ↦ continuous_apply i.succ)
      exact hhead.mul htail
  have hvec : Continuous fun t : Fin k → ℝ ↦
      (List.ofFn fun i : Fin k ↦
        NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod *ᵥ
        (fun _ ↦ (1 : ℝ)) :=
    hprod.matrix_mulVec (continuous_const (y := fun _ ↦ (1 : ℝ)))
  exact (continuous_const (y := rep.init)).dotProduct hvec

/-- Under row-sum conservation `∀ i, ∑ j, (G₀ + G₁) i j = 0`, the one-dimensional joint
density `jointDensity rep ![t]` coincides with `phaseTypePDF rep.init rep.hiddenRate t`. -/
theorem jointDensity_one_eq_phaseTypePDF (rep : ArrivalRepresentation ι)
    (hcons : ∀ i, ∑ j, (rep.hiddenRate + rep.arrivalRate) i j = 0) (t : ℝ) :
    jointDensity rep ![t] = phaseTypePDF rep.init rep.hiddenRate t := by
  have hexit : ∀ k, ∑ j, rep.arrivalRate k j = phaseTypeExitRate rep.hiddenRate k := by
    intro k
    have hk := hcons k
    simp only [Matrix.add_apply, Finset.sum_add_distrib] at hk
    rw [phaseTypeExitRate_def]
    linarith
  rw [jointDensity_one, phaseTypePDF_def]
  simp only [Matrix.cons_val_zero, dotProduct, Matrix.mulVec, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    rep.init i * ∑ j, (NormedSpace.exp (t • rep.hiddenRate) * rep.arrivalRate) i j
      = rep.init i *
          ∑ j, ∑ k, NormedSpace.exp (t • rep.hiddenRate) i k * rep.arrivalRate k j := by
        refine congrArg (rep.init i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        exact Matrix.mul_apply
    _ = rep.init i *
          ∑ k, ∑ j, NormedSpace.exp (t • rep.hiddenRate) i k * rep.arrivalRate k j := by
        rw [Finset.sum_comm]
    _ = rep.init i *
          ∑ k, NormedSpace.exp (t • rep.hiddenRate) i k *
            phaseTypeExitRate rep.hiddenRate k := by
        refine congrArg (rep.init i * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [← Finset.mul_sum, hexit k]
    _ = ∑ k, rep.init i * NormedSpace.exp (t • rep.hiddenRate) i k *
          phaseTypeExitRate rep.hiddenRate k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring

end JointDensity

/-! ### 3. Rational arrival processes, positivity, conservation, and equivalence -/

section ClassificationAndEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A representation `(ν, G₀, G₁)` is a rational arrival process (RAP) if its `k`-fold joint
densities are nonnegative on `[0, ∞)^k` for every `k ≥ 1`. -/
def IsRationalArrival (rep : ArrivalRepresentation ι) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ), (∀ i, 0 ≤ t i) → 0 ≤ jointDensity rep t

/-- Definitional expansion of `ProbabilityTheory.IsRationalArrival`. -/
theorem isRationalArrival_def (rep : ArrivalRepresentation ι) :
    IsRationalArrival rep ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ), (∀ i, 0 ≤ t i) → 0 ≤ jointDensity rep t :=
  Iff.rfl

/-- A representation has strictly positive joint densities if `f_k(t₁, …, t_k) > 0` for every
`k ≥ 1` and all `t₁, …, t_k > 0`. -/
def HasStrictlyPositiveDensities (rep : ArrivalRepresentation ι) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ), (∀ i, 0 < t i) → 0 < jointDensity rep t

/-- Definitional expansion of `ProbabilityTheory.HasStrictlyPositiveDensities`. -/
theorem hasStrictlyPositiveDensities_def (rep : ArrivalRepresentation ι) :
    HasStrictlyPositiveDensities rep ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ), (∀ i, 0 < t i) → 0 < jointDensity rep t :=
  Iff.rfl

/-- Conservation-of-mass and eventual-absorption conditions for a representation `(ν, G₀, G₁)`:
`(G₀ + G₁) 1 = 0`, `ν 1 = 1`, and `exp (t • G₀) *ᵥ 1 → 0` as `t → ∞`. -/
def IsConservativeArrival (rep : ArrivalRepresentation ι) : Prop :=
  (∀ i, ∑ j, (rep.hiddenRate + rep.arrivalRate) i j = 0) ∧
    (∑ i, rep.init i = 1) ∧
    ∀ i, Tendsto
      (fun t : ℝ ↦ (NormedSpace.exp (t • rep.hiddenRate) *ᵥ (fun _ ↦ (1 : ℝ))) i)
      atTop (𝓝 0)

/-- Definitional expansion of `ProbabilityTheory.IsConservativeArrival`. -/
theorem isConservativeArrival_def (rep : ArrivalRepresentation ι) :
    IsConservativeArrival rep ↔
      (∀ i, ∑ j, (rep.hiddenRate + rep.arrivalRate) i j = 0) ∧
        (∑ i, rep.init i = 1) ∧
        ∀ i, Tendsto
          (fun t : ℝ ↦ (NormedSpace.exp (t • rep.hiddenRate) *ᵥ (fun _ ↦ (1 : ℝ))) i)
          atTop (𝓝 0) :=
  Iff.rfl

/-- Two finite-dimensional representations are equivalent if they induce identical `k`-fold joint
densities on `(0, ∞)^k` for every `k ≥ 1`. -/
def AreEquivalentArrivals {κ : Type*} [Fintype κ] [DecidableEq κ]
    (rep₁ : ArrivalRepresentation ι) (rep₂ : ArrivalRepresentation κ) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ), (∀ i, 0 < t i) →
    jointDensity rep₁ t = jointDensity rep₂ t

/-- Definitional expansion of `ProbabilityTheory.AreEquivalentArrivals`. -/
theorem areEquivalentArrivals_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (rep₁ : ArrivalRepresentation ι) (rep₂ : ArrivalRepresentation κ) :
    AreEquivalentArrivals rep₁ rep₂ ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (t : Fin k → ℝ),
        (∀ i, 0 < t i) → jointDensity rep₁ t = jointDensity rep₂ t :=
  Iff.rfl

/-- By continuity of `jointDensity`, equivalent arrival representations have identical `k`-fold
joint densities on all of `[0, ∞)^k` for every `k ≥ 1`. -/
theorem AreEquivalentArrivals.jointDensity_eq_of_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {rep₁ : ArrivalRepresentation ι} {rep₂ : ArrivalRepresentation κ}
    (heq : AreEquivalentArrivals rep₁ rep₂) {k : ℕ} (hk : 1 ≤ k) {t : Fin k → ℝ}
    (ht : ∀ i, 0 ≤ t i) : jointDensity rep₁ t = jointDensity rep₂ t := by
  let u : ℕ → Fin k → ℝ := fun n i ↦ t i + 1 / ((n : ℝ) + 1)
  have hu_pos : ∀ n i, 0 < u n i := fun n i ↦ by
    have h1 : 0 ≤ t i := ht i
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [u]
    linarith
  have hu_lim : Tendsto u atTop (𝓝 t) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.add h0
  have h1 : Tendsto (fun n ↦ jointDensity rep₁ (u n)) atTop (𝓝 (jointDensity rep₁ t)) :=
    ((continuous_jointDensity rep₁ k).tendsto t).comp hu_lim
  have h2 : Tendsto (fun n ↦ jointDensity rep₂ (u n)) atTop (𝓝 (jointDensity rep₂ t)) :=
    ((continuous_jointDensity rep₂ k).tendsto t).comp hu_lim
  have hcongr : (fun n ↦ jointDensity rep₁ (u n)) = (fun n ↦ jointDensity rep₂ (u n)) :=
    funext fun n ↦ heq k hk (u n) (hu_pos n)
  rw [hcongr] at h1
  exact tendsto_nhds_unique h1 h2

private lemma isEntrywiseNonneg_list_prod (L : List (Matrix ι ι ℝ))
    (hL : ∀ M ∈ L, M.IsEntrywiseNonneg) : L.prod.IsEntrywiseNonneg := by
  induction L with
  | nil =>
    rw [List.prod_nil]
    exact Matrix.isEntrywiseNonneg_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

/-- Every finite-dimensional Markovian arrival process is a rational arrival process. -/
theorem IsMarkovianArrival.isRationalArrival {rep : ArrivalRepresentation ι}
    (hrep : IsMarkovianArrival rep) : IsRationalArrival rep := by
  intro k _ t ht
  rw [jointDensity_def]
  have hexp_nonneg : ∀ i : Fin k,
      (NormedSpace.exp (t i • rep.hiddenRate)).IsEntrywiseNonneg := fun i ↦
    (Matrix.isMetzler_iff_forall_exp_nonneg rep.hiddenRate).mp hrep.2.2.1 (t i) (ht i)
  have hprod :
      (List.ofFn fun i : Fin k ↦
          NormedSpace.exp (t i • rep.hiddenRate) * rep.arrivalRate).prod.IsEntrywiseNonneg := by
    refine isEntrywiseNonneg_list_prod _ fun M hM ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact (hexp_nonneg i).mul hrep.2.1
  have hvec : ∀ i,
      0 ≤ ((List.ofFn fun j : Fin k ↦
          NormedSpace.exp (t j • rep.hiddenRate) * rep.arrivalRate).prod *ᵥ
        (fun _ ↦ (1 : ℝ))) i :=
    hprod.mulVec_nonneg fun _ ↦ zero_le_one
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hrep.1 i) (hvec i)

end ClassificationAndEquivalence

/-! ### 4. Canonical homogeneous Poisson arrival witness -/

section PoissonWitness

/-- Canonical one-state homogeneous Poisson arrival representation `(ν, G₀, G₁)` on `Fin 1`
with rate `lam`: `ν = (1)`, `G₀ = (-lam)`, and `G₁ = (lam)`. -/
@[expose]
def poissonArrivalRep (lam : ℝ) : ArrivalRepresentation (Fin 1) where
  init := ![1]
  hiddenRate := Matrix.diagonal ![-lam]
  arrivalRate := Matrix.diagonal ![lam]

/-- Initial row vector of `poissonArrivalRep lam`. -/
@[simp]
theorem poissonArrivalRep_init (lam : ℝ) : (poissonArrivalRep lam).init = ![1] :=
  rfl

/-- Hidden-phase generator of `poissonArrivalRep lam`. -/
@[simp]
theorem poissonArrivalRep_hiddenRate (lam : ℝ) :
    (poissonArrivalRep lam).hiddenRate = Matrix.diagonal ![-lam] :=
  rfl

/-- Arrival-transition matrix of `poissonArrivalRep lam`. -/
@[simp]
theorem poissonArrivalRep_arrivalRate (lam : ℝ) :
    (poissonArrivalRep lam).arrivalRate = Matrix.diagonal ![lam] :=
  rfl

private lemma exp_smul_poissonArrivalRep_hiddenRate (lam u : ℝ) :
    NormedSpace.exp (u • (poissonArrivalRep lam).hiddenRate) =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-(lam * u))) := by
  have hdiag : u • (poissonArrivalRep lam).hiddenRate =
      Matrix.diagonal (fun _ : Fin 1 ↦ -(lam * u)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [smul_eq_mul, mul_comm]
  rw [hdiag, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum :
      Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (fun _ : Fin 1 ↦ -(lam * u)) ^ k) := by
    refine Pi.summable.mpr fun _ ↦ ?_
    simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial (-(lam * u))
  rw [Pi.tsum_apply hsum]
  simp

private lemma exp_mul_arrival_poissonArrivalRep (lam u : ℝ) :
    NormedSpace.exp (u • (poissonArrivalRep lam).hiddenRate) *
        (poissonArrivalRep lam).arrivalRate =
      (lam * Real.exp (-(lam * u))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [exp_smul_poissonArrivalRep_hiddenRate]
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

private lemma prod_poissonArrivalRep (lam : ℝ) (k : ℕ) (t : Fin k → ℝ) :
    (List.ofFn fun i : Fin k ↦
        NormedSpace.exp (t i • (poissonArrivalRep lam).hiddenRate) *
          (poissonArrivalRep lam).arrivalRate).prod =
      (∏ i : Fin k, lam * Real.exp (-(lam * t i))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, exp_mul_arrival_poissonArrivalRep,
      ih (fun i ↦ t i.succ), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Fin.prod_univ_succ]

/-- Closed-form `k`-fold inter-arrival joint density of `poissonArrivalRep lam`:
`f_k(t₁, …, t_k) = ∏ i, lam * Real.exp (-(lam * t i))`. -/
theorem jointDensity_poissonArrivalRep (lam : ℝ) {k : ℕ} (t : Fin k → ℝ) :
    jointDensity (poissonArrivalRep lam) t = ∏ i : Fin k, lam * Real.exp (-(lam * t i)) := by
  rw [jointDensity_def, prod_poissonArrivalRep]
  simp [dotProduct, Matrix.mulVec]

/-- For `lam > 0`, `poissonArrivalRep lam` is a Markovian arrival representation. -/
theorem isMarkovianArrival_poissonArrivalRep {lam : ℝ} (hlam : 0 < lam) :
    IsMarkovianArrival (poissonArrivalRep lam) := by
  rw [isMarkovianArrival_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i; simp
  · fin_cases i; fin_cases j; simp [hlam.le]
  · fin_cases i; fin_cases j; exact absurd rfl hij
  · fin_cases i; simp [hlam.le]

/-- For `lam > 0`, `poissonArrivalRep lam` is a conservative arrival representation. -/
theorem isConservativeArrival_poissonArrivalRep {lam : ℝ} (hlam : 0 < lam) :
    IsConservativeArrival (poissonArrivalRep lam) := by
  rw [isConservativeArrival_def]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i; simp
  · simp
  · fin_cases i
    refine (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))).congr fun t ↦ ?_
    rw [exp_smul_poissonArrivalRep_hiddenRate]
    simp [Matrix.mulVec, dotProduct]

/-- For `lam > 0`, `poissonArrivalRep lam` has strictly positive joint densities on `(0, ∞)^k`
for every `k ≥ 1`. -/
theorem hasStrictlyPositiveDensities_poissonArrivalRep {lam : ℝ} (hlam : 0 < lam) :
    HasStrictlyPositiveDensities (poissonArrivalRep lam) := by
  intro k _ t _
  rw [jointDensity_poissonArrivalRep]
  exact Finset.prod_pos fun i _ ↦ mul_pos hlam (Real.exp_pos _)

end PoissonWitness

end ProbabilityTheory

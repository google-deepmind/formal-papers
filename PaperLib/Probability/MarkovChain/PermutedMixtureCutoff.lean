module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Probability.MarkovChain.WeightedLp
import PaperLib.Probability.MonteCarlo.AnnealedImportance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Permuted Markov Chain Mixtures, Entropy Rate, and Strict Mixing Time

Reusable lemmas and definitions for constant-row Markov entropy rates (via
`InformationTheory.markovEntropyRate`), strict total-variation mixing times, non-reversible
permuted mixture transition matrices $\overline{P}(Q) = \frac{1}{2}(P + Q P^* Q)$, reversible
permutation-conjugated mixtures
$\widetilde{P}(\sigma) = \frac{1}{2}(P + Q_\sigma P Q_\sigma^{-1})$, and the asymptotic
time-normalized expected entropy rate lower bound for permuted mixtures.

## Main declarations

* `PaperLib.InformationTheory.markovEntropyRate_eq_of_const_row`: constant-row identity for
  `InformationTheory.markovEntropyRate`.
* `PaperLib.ProbabilityTheory.strictMixingTime`: strict total-variation mixing time
  $\inf \{t \in \mathbb{N} \mid d_{\mathrm{TV}}(P^t, \pi) < \varepsilon\}$.
* `PaperLib.ProbabilityTheory.permutedMixture`: permuted mixture kernel
  $\overline{P}(Q) = \frac{1}{2}(P + Q P^* Q)$.
* `PaperLib.ProbabilityTheory.reversiblePermutedMixture`: reversible permutation-conjugated
  mixture $\widetilde{P}(\sigma) = \frac{1}{2}(P + Q_\sigma P Q_\sigma^{-1})$.
* `PaperLib.ProbabilityTheory.asymptoticPermutedMixtureEntropyLowerBound`: asymptotic
  time-normalized expected Shannon entropy rate lower bound for $(\overline{P_n}(Q_\sigma))^t$
  over arbitrary sequences of finite state spaces.

## References

* C. Bordenave, P. Caputo, and D. Chafaï, *Cutoff at the entropic time for sparse Markov
  chains*, Probab. Theory Relat. Fields **173** (2019), 261–292,
  `doi:10.1007/s00440-018-0834-0`.
* L. Ekroot and T. M. Cover, *The entropy of Markov trajectories*, IEEE Trans. Inform. Theory
  **39** (1993), 1418–1421, `doi:10.1109/18.243461`.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017,
  `doi:10.1090/mbk/107`.
* Michael C. H. Choi, Max Hird, Youjia Wang, *Improving the Convergence of Markov Chains via
  Permutations and Projections*, arXiv:2411.08295 (2025) (source licensed under CC BY 4.0).
-/

open scoped BigOperators Matrix
open Finset

namespace PaperLib.InformationTheory

/-- If every row of $Q$ has the same Shannon entropy $h$ and $\pi$ is a probability distribution,
then `InformationTheory.markovEntropyRate π Q` equals $h$. -/
public theorem markovEntropyRate_eq_of_const_row {S : Type*} [Fintype S] {π : S → ℝ}
    {Q : Matrix S S ℝ} {h : ℝ} (hπ : _root_.ProbabilityTheory.IsProbDist π)
    (hrow : ∀ x : S, -∑ y : S, Q x y * Real.log (Q x y) = h) :
    _root_.InformationTheory.markovEntropyRate π Q = h := by
  rw [_root_.InformationTheory.markovEntropyRate_eq_sum_finiteShannonEntropy]
  have hsh : ∀ x : S, _root_.InformationTheory.finiteShannonEntropy (Q x) = h := fun x ↦ by
    rw [_root_.InformationTheory.finiteShannonEntropy_def, hrow x]
  simp_rw [hsh, ← sum_mul, hπ.sum_eq_one, one_mul]

end PaperLib.InformationTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section StrictMixing

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Strict total-variation mixing time
$t_{\mathrm{mix}}^{<}(P, \pi, \varepsilon) = \inf \{t \in \mathbb{N} \mid
d_{\mathrm{TV}}(P^t, \pi) < \varepsilon\}$.
Guard with `∃ t, P.maxTvDist π t < ε` to avoid `sInf ∅ = 0`. -/
public noncomputable def strictMixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxTvDist π t < ε}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.strictMixingTime`. -/
public lemma strictMixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    strictMixingTime P π ε = sInf {t : ℕ | P.maxTvDist π t < ε} := by rfl

/-- The non-strict mixing time is at most the strict mixing time whenever the strict set is
nonempty. -/
public theorem mixingTime_le_strictMixingTime {P : Matrix S S ℝ} {π : S → ℝ} {ε : ℝ}
    (hne : ∃ t : ℕ, P.maxTvDist π t < ε) :
    P.mixingTime π ε ≤ strictMixingTime P π ε := by
  rw [Matrix.mixingTime_def, strictMixingTime_def]
  have hlt : P.maxTvDist π (sInf {t : ℕ | P.maxTvDist π t < ε}) < ε :=
    Nat.sInf_mem (s := {t : ℕ | P.maxTvDist π t < ε}) hne
  exact Nat.sInf_le (s := {t : ℕ | P.maxTvDist π t ≤ ε}) hlt.le

/-- Any explicit witness `t ≤ B` with `P.maxTvDist π t < ε` bounds `strictMixingTime P π ε`
by `B`. -/
public theorem strictMixingTime_le_of_exists_lt {P : Matrix S S ℝ} {π : S → ℝ} {ε B : ℝ}
    (h : ∃ t : ℕ, (t : ℝ) ≤ B ∧ P.maxTvDist π t < ε) :
    (strictMixingTime P π ε : ℝ) ≤ B := by
  obtain ⟨t, htB, hlt⟩ := h
  exact (Nat.cast_le.mpr (Nat.sInf_le (s := {t : ℕ | P.maxTvDist π t < ε}) hlt)).trans htB

end StrictMixing

section PermutedMixture

variable {S : Type*} [Fintype S]

/-- The permuted mixture transition matrix $\overline{P}(Q) = \frac{1}{2}(P + Q P^* Q)$,
where $P^*$ is the $\ell^2(\pi)$-adjoint (`ProbabilityTheory.weightedAdjoint π P`). -/
public noncomputable def permutedMixture (π : S → ℝ) (Q P : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • (P + Q * weightedAdjoint π P * Q)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.permutedMixture`. -/
public lemma permutedMixture_def (π : S → ℝ) (Q P : Matrix S S ℝ) :
    permutedMixture π Q P = (1 / 2 : ℝ) • (P + Q * weightedAdjoint π P * Q) := by rfl

/-- Entrywise expansion of `PaperLib.ProbabilityTheory.permutedMixture`. -/
@[simp, grind =]
public lemma permutedMixture_apply (π : S → ℝ) (Q P : Matrix S S ℝ) (x y : S) :
    permutedMixture π Q P x y = (1 / 2 : ℝ) * (P x y + (Q * weightedAdjoint π P * Q) x y) := by
  simp [permutedMixture_def]

/-- A convex combination of two row-stochastic matrices is row-stochastic. -/
public theorem isStochasticMatrix_convex {α : ℝ} {P Q : Matrix S S ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (α • P + (1 - α) • Q) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα0 (hP.nonneg x y))
      (mul_nonneg (sub_nonneg.mpr hα1) (hQ.nonneg x y))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hP.row_sum x, hQ.row_sum x, mul_one]
    ring

/-- The permuted mixture $\overline{P}(Q)$ is row-stochastic whenever $P \in \mathcal{S}(\pi)$
and $Q$ is row-stochastic with $\pi > 0$. -/
public theorem isStochasticMatrix_permutedMixture {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hQ : IsStochasticMatrix Q) :
    IsStochasticMatrix (permutedMixture π Q P) := by
  have hQPQ : IsStochasticMatrix (Q * weightedAdjoint π P * Q) :=
    (hQ.mul (isStochasticMatrix_weightedAdjoint hP hstat hπ)).mul hQ
  have hconv := isStochasticMatrix_convex (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hP hQPQ
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← smul_add] at hconv
  exact hconv

/-- The permuted mixture $\overline{P}(Q)$ is $\pi$-stationary whenever $P, Q \in \mathcal{S}(\pi)$
and $\pi > 0$. -/
public theorem isStationaryMeasure_permutedMixture {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQstat : IsStationaryMeasure Q π) :
    IsStationaryMeasure (permutedMixture π Q P) π := by
  have hQPQ : IsStationaryMeasure (Q * weightedAdjoint π P * Q) π :=
    (hQstat.mul (isStationaryMeasure_weightedAdjoint hP (fun x ↦ (hπ x).ne'))).mul hQstat
  rw [isStationaryMeasure_iff] at hPstat hQPQ ⊢
  rw [permutedMixture_def, Matrix.vecMul_smul, Matrix.vecMul_add, hPstat, hQPQ]
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end PermutedMixture

section ReversiblePermutedMixture

private lemma permMatrix_apply_ite {S : Type*} [DecidableEq S] (σ : Equiv.Perm S) (x y : S) :
    σ.permMatrix ℝ x y = if y = σ x then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma permMatrix_mul_mul_inv_apply (P : Matrix S S ℝ) (σ : Equiv.Perm S) (x y : S) :
    (σ.permMatrix ℝ * P * (σ⁻¹).permMatrix ℝ) x y = P (σ x) (σ y) := by
  rw [Matrix.mul_apply]
  have hL : ∀ b : S, (σ.permMatrix ℝ * P) x b = P (σ x) b := fun b ↦ by
    rw [Matrix.mul_apply]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp_rw [hL, permMatrix_apply_ite]
  have hR : ∀ a : S, (if y = (σ⁻¹) a then (1 : ℝ) else 0) = if a = σ y then 1 else 0 := fun a ↦
    if_congr (by constructor <;> intro h <;> simp [h]) rfl rfl
  simp_rw [hR]
  simp

/-- The reversible permutation-conjugated mixture
$\widetilde{P}(\sigma) = \frac{1}{2}(P + Q_\sigma P Q_\sigma^{-1})$, whose $(x, y)$-entry is
$\frac{1}{2}(P(x, y) + P(\sigma(x), \sigma(y)))$. -/
public noncomputable def reversiblePermutedMixture (P : Matrix S S ℝ) (σ : Equiv.Perm S) :
    Matrix S S ℝ :=
  (1 / 2 : ℝ) • (P + σ.permMatrix ℝ * P * (σ⁻¹).permMatrix ℝ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.reversiblePermutedMixture`. -/
public lemma reversiblePermutedMixture_def (P : Matrix S S ℝ) (σ : Equiv.Perm S) :
    reversiblePermutedMixture P σ =
      (1 / 2 : ℝ) • (P + σ.permMatrix ℝ * P * (σ⁻¹).permMatrix ℝ) := by rfl

/-- Entrywise expansion of `PaperLib.ProbabilityTheory.reversiblePermutedMixture`. -/
@[simp, grind =]
public lemma reversiblePermutedMixture_apply (P : Matrix S S ℝ) (σ : Equiv.Perm S) (x y : S) :
    reversiblePermutedMixture P σ x y = (1 / 2 : ℝ) * (P x y + P (σ x) (σ y)) := by
  simp only [reversiblePermutedMixture_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    permMatrix_mul_mul_inv_apply]

/-- The reversible permutation-conjugated mixture $\widetilde{P}(\sigma)$ is row-stochastic
whenever $P$ is row-stochastic. -/
public theorem isStochasticMatrix_reversiblePermutedMixture {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (σ : Equiv.Perm S) :
    IsStochasticMatrix (reversiblePermutedMixture P σ) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [reversiblePermutedMixture_apply]
    exact mul_nonneg (by norm_num) (add_nonneg (hP.nonneg x y) (hP.nonneg (σ x) (σ y)))
  · have hsum : ∑ y : S, P (σ x) (σ y) = 1 := by
      rw [Equiv.sum_comp σ (fun z ↦ P (σ x) z)]
      exact hP.row_sum (σ x)
    simp_rw [reversiblePermutedMixture_apply, ← mul_sum, sum_add_distrib, hP.row_sum x, hsum]
    norm_num

/-- If $P$ is $\pi$-reversible and $\sigma$ preserves $\pi$, then $\widetilde{P}(\sigma)$ is
$\pi$-reversible. -/
public theorem isReversibleMeasure_reversiblePermutedMixture {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) {σ : Equiv.Perm S} (hπ : ∀ x, π x = π (σ x)) :
    IsReversibleMeasure (reversiblePermutedMixture P σ) π := by
  rw [isReversibleMeasure_iff] at hrev ⊢
  intro x y
  rw [reversiblePermutedMixture_apply, reversiblePermutedMixture_apply]
  have h1 := hrev x y
  have h2 := hrev (σ x) (σ y)
  rw [← hπ x, ← hπ y] at h2
  linarith

/-- If $P$ is row-stochastic and $\pi$-reversible and $\sigma$ preserves $\pi$, then
$\widetilde{P}(\sigma)$ is $\pi$-stationary. -/
public theorem isStationaryMeasure_reversiblePermutedMixture {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) {σ : Equiv.Perm S}
    (hπ : ∀ x, π x = π (σ x)) :
    IsStationaryMeasure (reversiblePermutedMixture P σ) π :=
  (isReversibleMeasure_reversiblePermutedMixture hrev hπ).isStationaryMeasure
    (isStochasticMatrix_reversiblePermutedMixture hP σ)

/-- When $\sigma$ is an involution ($\sigma = \sigma^{-1}$), $P$ is $\pi$-reversible, and
$\pi > 0$, the reversible conjugate mixture coincides with `permutedMixture`. -/
public theorem reversiblePermutedMixture_eq_permutedMixture_of_involution {P : Matrix S S ℝ}
    {π : S → ℝ} {σ : Equiv.Perm S} (hinv : σ = σ⁻¹) (hπ : ∀ x, 0 < π x)
    (hrev : IsReversibleMeasure P π) :
    reversiblePermutedMixture P σ = permutedMixture π (σ.permMatrix ℝ) P := by
  have hPadj : weightedAdjoint π P = P := (isReversibleMeasure_iff_weightedAdjoint_eq hπ P).mp hrev
  rw [reversiblePermutedMixture_def, permutedMixture_def, hPadj, ← hinv]

/-- In contrast to `reversiblePermutedMixture`, the permuted mixture $\overline{P}(Q_\sigma)$
is not $\pi$-reversible in general when $\sigma$ is not an involution. -/
public theorem exists_not_isReversibleMeasure_permutedMixture :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4)),
      IsStochasticMatrix P ∧ IsReversibleMeasure P (uniformDist (Fin 4)) ∧
        ¬ IsReversibleMeasure (permutedMixture (uniformDist (Fin 4)) (σ.permMatrix ℝ) P)
          (uniformDist (Fin 4)) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := (Equiv.swap (0 : Fin 4) 1).permMatrix ℝ
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  refine ⟨P, σ, ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ?_, ?_⟩
  · simp [P]; split_ifs <;> norm_num
  · simp [P]
  · rw [isReversibleMeasure_iff]
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [P, uniformDist_apply, Equiv.swap_apply_def]
  · rw [isReversibleMeasure_iff]
    intro hrev
    have h01 := hrev 0 1
    simp only [permutedMixture_apply, P, σ, uniformDist_apply] at h01
    have hPadj : weightedAdjoint (uniformDist (Fin 4)) ((Equiv.swap (0 : Fin 4) 1).permMatrix ℝ) =
        (Equiv.swap (0 : Fin 4) 1).permMatrix ℝ := by
      refine (isReversibleMeasure_iff_weightedAdjoint_eq
        (fun _ ↦ by simp [uniformDist_apply]) _).mp ?_
      rw [isReversibleMeasure_iff]
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [uniformDist_apply, Equiv.swap_apply_def]
    rw [hPadj] at h01
    simp [Matrix.mul_apply, Fin.sum_univ_four, Equiv.swap_apply_def] at h01

end ReversiblePermutedMixture

section AsymptoticEntropyLowerBound

open scoped Topology
open Filter

/-- Asymptotic time-normalized expected Shannon entropy rate lower bound for the permuted
mixture $\overline{P_n}(Q_\sigma) = \frac{1}{2}(P_n + Q_\sigma P_n^* Q_\sigma)$ over an
arbitrary sequence of finite state spaces $(S_n)$: for every $\eta > 0$, there exists
$T_0 \ge 1$ such that for all $t \ge T_0$ and all sufficiently large $n$, the average over
$\sigma \in \mathrm{Sym}(S_n)$ of
$\frac{1}{t} h(\mathrm{unif}_{S_n}, \overline{P_n}(Q_\sigma)^t)$ is at least $h - \eta$. -/
public def asymptoticPermutedMixtureEntropyLowerBound {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (P : ∀ n : ℕ, Matrix (S n) (S n) ℝ) (h : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
    ∀ᶠ n : ℕ in atTop,
      h - η ≤
        (∑ σ : Equiv.Perm (S n),
          _root_.InformationTheory.markovEntropyRate (uniformDist (S n))
            ((permutedMixture (uniformDist (S n)) (σ.permMatrix ℝ) (P n)) ^ t)) /
          ((t : ℝ) * (Fintype.card (Equiv.Perm (S n)) : ℝ))

/-- Definitional unfolding of
`PaperLib.ProbabilityTheory.asymptoticPermutedMixtureEntropyLowerBound`. -/
public lemma asymptoticPermutedMixtureEntropyLowerBound_def {S : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (P : ∀ n : ℕ, Matrix (S n) (S n) ℝ) (h : ℝ) :
    asymptoticPermutedMixtureEntropyLowerBound P h =
      (∀ η : ℝ, 0 < η → ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
        ∀ᶠ n : ℕ in atTop,
          h - η ≤
            (∑ σ : Equiv.Perm (S n),
              _root_.InformationTheory.markovEntropyRate (uniformDist (S n))
                ((permutedMixture (uniformDist (S n)) (σ.permMatrix ℝ) (P n)) ^ t)) /
              ((t : ℝ) * (Fintype.card (Equiv.Perm (S n)) : ℝ))) := by
  rfl

end AsymptoticEntropyLowerBound

end PaperLib.ProbabilityTheory

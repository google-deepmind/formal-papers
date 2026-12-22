module

public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.MixingCutoff.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions

/-!
# Markov Chain Separation Distance, Gumbel Cutoff Profile, and Random Transposition Conjectures

Reusable discrete-time and continuous-time finite-state Markov chain separation distance theory,
the Gumbel cutoff profile, and the random transposition separation conjectures:

1. **Discrete-time separation distance (`Matrix.separationDistFrom`, `Matrix.maxSepDist`)**:
   totalization-guarded finite-state separation distance, uniform stationary identity
   $d_{\mathrm{sep}}(t) = 1 - |S| \min_{y \in S} P^t(o, y)$, bridge to
   `ProbabilityTheory.separationDiscrepancy`, Levin–Peres total-variation upper bound
   $d_{\mathrm{TV}}(P^t(x, \cdot), \pi) \le d_{\mathrm{sep}}(x, t)$, and antitonicity in $t$.
2. **Continuous-time separation distance (`Matrix.ctmcSeparationDistFrom`,
   `Matrix.ctmcMaxSepDist`)**: semigroup formulation via `NormedSpace.exp (t • Q)`, uniform
   stationary formula, continuous-time total-variation comparison, antitonicity on $\mathbb{R}$,
   and right-translation invariance for `ProbabilityTheory.groupActionGenerator` on a finite group.
3. **Gumbel cutoff profile and random transposition separation conjectures**:
   `ProbabilityTheory.gumbelCutoffProfile` ($c \mapsto 1 - e^{-e^{-c}}$) with continuity, strict
   antitonicity, and endpoint limits; `ProbabilityTheory.randomTranspositionMatrix`; the open
   conjectures `ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`,
   `ProbabilityTheory.RandomTranspositionSeparationConjecture`, and
   `ProbabilityTheory.RandomTranspositionContSeparationConjecture`; conditional reduction of
   worst-case separation distance to $n$-cycle likelihoods, discrete Aldous–Diaconis cut-off
   consequence, floor-time equivalence, and unconditional closed-form evaluations on
   $\mathfrak{S}_2$.

## Main declarations

* `Matrix.separationDistFrom`, `Matrix.maxSepDist`, `Matrix.separationDistFrom_uniformDist`,
  `Matrix.tvDistVec_pow_le_separationDistFrom`, `Matrix.maxTvDist_le_maxSepDist`,
  `Matrix.separationDistFrom_antitone`, `Matrix.maxSepDist_antitone`,
  `Matrix.separationDistFrom_eq_separationDiscrepancy`.
* `Matrix.ctmcSeparationDistFrom`, `Matrix.ctmcMaxSepDist`,
  `Matrix.ctmcSeparationDistFrom_uniformDist`, `Matrix.ctmcMaxTvDist_le_ctmcMaxSepDist`,
  `Matrix.ctmcSeparationDistFrom_antitone`, `Matrix.ctmcMaxSepDist_antitone`,
  `ProbabilityTheory.ctmcMaxSepDist_groupActionGenerator_uniformDist`.
* `ProbabilityTheory.gumbelCutoffProfile`, `ProbabilityTheory.randomTranspositionMatrix`,
  `ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`,
  `ProbabilityTheory.RandomTranspositionSeparationConjecture`,
  `ProbabilityTheory.RandomTranspositionContSeparationConjecture`,
  `ProbabilityTheory.ctmcMaxSepDist_randomTransposition_of_minLikelihood`,
  `ProbabilityTheory.RandomTranspositionSeparationConjecture.hasCutoff`,
  `ProbabilityTheory.randomTranspositionContSeparationConjecture_iff_natFloor`,
  `ProbabilityTheory.minLikelihood_randomTranspositions_two`,
  `ProbabilityTheory.ctmcMaxSepDist_randomTranspositions_two`,
  `ProbabilityTheory.maxSepDist_randomTranspositions_two`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Discrete-Time and Continuous-Time Separation Distance on Finite State Spaces -/

namespace Matrix
open ProbabilityTheory

private lemma sup'_one_sub_mul_eq_one_sub_mul_inf' {S : Type*} [Fintype S] [Nonempty S]
    {c : ℝ} (hc : 0 ≤ c) (f : S → ℝ) :
    univ.sup' univ_nonempty (fun y ↦ 1 - c * f y) =
      1 - c * univ.inf' univ_nonempty f := by
  refine le_antisymm (sup'_le _ _ fun y _ ↦ ?_) ?_
  · linarith [mul_le_mul_of_nonneg_left (inf'_le f (mem_univ y)) hc]
  · obtain ⟨y₀, hy₀, hmin⟩ := exists_mem_eq_inf' univ_nonempty f
    rw [hmin]
    exact le_sup' (fun y ↦ 1 - c * f y) hy₀

private lemma vec_sep_nonneg {S : Type*} [Fintype S] (h : Nonempty S) {μ π : S → ℝ}
    (hμ : IsProbDist μ) (hπ : IsProbDist π) :
    0 ≤ univ.sup' (@univ_nonempty S _ h)
      (fun y ↦ if 0 < π y then 1 - μ y / π y else 0) := by
  by_cases hall : ∀ y : S, 0 < π y
  · by_contra hlt
    push Not at hlt
    have hpt (y : S) : π y < μ y := by
      have hy := (sup'_lt_iff (@univ_nonempty S _ h)).mp hlt y (mem_univ y)
      rw [ite_eq_left (hall y)] at hy
      have hdiv : 1 < μ y / π y := by linarith
      exact (one_lt_div (hall y)).mp hdiv
    have hsum : ∑ y : S, π y < ∑ y : S, μ y :=
      sum_lt_sum_of_nonempty (@univ_nonempty S _ h) fun y _ ↦ hpt y
    linarith [hπ.sum_eq_one, hμ.sum_eq_one]
  · push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    have h0 : (if 0 < π y₀ then 1 - μ y₀ / π y₀ else 0) = 0 := ite_eq_right (not_lt.mpr hy₀)
    exact h0.symm.le.trans (le_sup' (fun y ↦ if 0 < π y then 1 - μ y / π y else 0) (mem_univ y₀))

private lemma vec_sep_le_one {S : Type*} [Fintype S] (h : Nonempty S) {μ π : S → ℝ}
    (hμ_nn : ∀ y, 0 ≤ μ y) :
    univ.sup' (@univ_nonempty S _ h)
      (fun y ↦ if 0 < π y then 1 - μ y / π y else 0) ≤ 1 :=
  sup'_le _ _ fun y _ ↦ by
    split_ifs with hpos
    · linarith [div_nonneg (hμ_nn y) hpos.le]
    · exact zero_le_one

private lemma tvDistVec_le_vec_sep {S : Type*} [Fintype S] [Nonempty S] {μ π : S → ℝ}
    (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) :
    tvDistVec μ π ≤ univ.sup' univ_nonempty (fun y ↦ 1 - μ y / π y) := by
  set s : ℝ := univ.sup' univ_nonempty (fun y ↦ 1 - μ y / π y)
  have hs_nn : 0 ≤ s := by
    have h := vec_sep_nonneg ‹Nonempty S› hμ hπ
    simpa [s, hπ_pos] using h
  have hmax_eq (d : ℝ) : |d| + d = 2 * max d 0 := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd, max_eq_left hd]; ring
    · rw [abs_of_nonpos hd, max_eq_right hd]; ring
  have hzero : ∑ y : S, (π y - μ y) = 0 := by
    rw [sum_sub_distrib, hπ.sum_eq_one, hμ.sum_eq_one, sub_self]
  have htv_eq : tvDistVec μ π = ∑ y : S, max (π y - μ y) 0 := by
    have h2 : ∑ y : S, |μ y - π y| = 2 * ∑ y : S, max (π y - μ y) 0 := calc
      ∑ y : S, |μ y - π y| = (∑ y : S, |π y - μ y|) + ∑ y : S, (π y - μ y) := by
        rw [hzero, add_zero]; exact sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
      _ = ∑ y : S, (|π y - μ y| + (π y - μ y)) := sum_add_distrib.symm
      _ = ∑ y : S, 2 * max (π y - μ y) 0 := sum_congr rfl fun y _ ↦ hmax_eq _
      _ = 2 * ∑ y : S, max (π y - μ y) 0 := (mul_sum ..).symm
    rw [tvDistVec_apply, h2]; ring
  rw [htv_eq]
  calc ∑ y : S, max (π y - μ y) 0
      ≤ ∑ y : S, π y * s := sum_le_sum fun y _ ↦ max_le (by
          have hle := mul_le_mul_of_nonneg_left
            (le_sup' (fun z ↦ 1 - μ z / π z) (mem_univ y)) (hπ_pos y).le
          rw [mul_sub, mul_one, mul_div_cancel₀ _ (hπ_pos y).ne'] at hle
          exact hle) (mul_nonneg (hπ_pos y).le hs_nn)
    _ = s := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

private lemma vec_sep_mul_le {S : Type*} [Fintype S] [Nonempty S] (A B : Matrix S S ℝ)
    {π : S → ℝ} (hπ_pos : ∀ y, 0 < π y) (hB_nn : ∀ z y, 0 ≤ B z y) (hπB : π ᵥ* B = π)
    (x : S) :
    univ.sup' univ_nonempty (fun y ↦ 1 - (A * B) x y / π y) ≤
      univ.sup' univ_nonempty (fun z ↦ 1 - A x z / π z) := by
  set s : ℝ := univ.sup' univ_nonempty (fun z ↦ 1 - A x z / π z)
  refine sup'_le _ _ fun y _ ↦ ?_
  have hlower (z : S) : (1 - s) * π z ≤ A x z := by
    have hle := mul_le_mul_of_nonneg_right
      (le_sup' (fun w ↦ 1 - A x w / π w) (mem_univ z)) (hπ_pos z).le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (hπ_pos z).ne'] at hle
    linarith
  have hprod : (1 - s) * π y ≤ (A * B) x y := calc
    (1 - s) * π y = (1 - s) * (π ᵥ* B) y := by rw [hπB]
    _ = ∑ z : S, ((1 - s) * π z) * B z y := by
        simp only [vecMul, dotProduct, mul_sum, mul_assoc]
    _ ≤ ∑ z : S, A x z * B z y :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hlower z) (hB_nn z y)
    _ = (A * B) x y := rfl
  have hdiv : 1 - s ≤ (A * B) x y / π y := (le_div_iff₀ (hπ_pos y)).mpr hprod
  linarith

section DiscreteSeparation
variable {S : Type*} [Fintype S]

/-- Per-starting-state discrete-time separation distance
$\max_{y \in S} (1 - P^t(x, y) / \pi(y))$ from state $x$ to $\pi$ at step $t$, guarded so empty
state spaces and nonpositive $\pi(y)$ contribute $0$. See Levin and Peres, *Markov Chains and
Mixing Times*, 2nd ed., American Mathematical Society (2017). -/
noncomputable def separationDistFrom (P : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℕ) : ℝ := by
  classical
  exact if h : Nonempty S then
    univ.sup' (@univ_nonempty S _ h) fun y ↦ if 0 < π y then 1 - (P ^ t) x y / π y else 0
  else 0

/-- Definitional unfolding of `Matrix.separationDistFrom`. -/
theorem separationDistFrom_def (P : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℕ) :
    P.separationDistFrom π x t = by
      classical
      exact if h : Nonempty S then
        univ.sup' (@univ_nonempty S _ h) fun y ↦ if 0 < π y then 1 - (P ^ t) x y / π y else 0
      else 0 := (rfl)

/-- Worst-case discrete-time separation distance $\max_{x \in S} d_{\mathrm{sep}}(x, t)$ over all
starting states $x \in S$ (defaulting to $0$ when $S$ is empty). -/
noncomputable def maxSepDist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if h : Nonempty S then
    univ.sup' (@univ_nonempty S _ h) fun x ↦ P.separationDistFrom π x t
  else 0

/-- Definitional unfolding of `Matrix.maxSepDist`. -/
theorem maxSepDist_def (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxSepDist π t = by
      classical
      exact if h : Nonempty S then
        univ.sup' (@univ_nonempty S _ h) fun x ↦ P.separationDistFrom π x t
      else 0 := (rfl)

/-- On a nonempty finite state space with strictly positive $\pi$, `Matrix.separationDistFrom`
equals $\max_{y \in S} (1 - P^t(x, y) / \pi(y))$. -/
theorem separationDistFrom_eq_sup' [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) {π : S → ℝ}
    (hπ_pos : ∀ y, 0 < π y) (x : S) (t : ℕ) :
    P.separationDistFrom π x t =
      univ.sup' univ_nonempty (fun y ↦ 1 - (P ^ t) x y / π y) := by
  rw [separationDistFrom_def, dite_eq_left ‹Nonempty S›]
  refine sup'_congr univ_nonempty rfl fun y _ ↦ ?_
  rw [ite_eq_left (hπ_pos y)]
  congr 2
  convert rfl

/-- On a nonempty finite state space, `Matrix.maxSepDist` equals
$\max_{x \in S} P.\mathrm{separationDistFrom}\,\pi\,x\,t$. -/
theorem maxSepDist_eq_sup' [Nonempty S] (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxSepDist π t = univ.sup' univ_nonempty (fun x ↦ P.separationDistFrom π x t) := by
  rw [maxSepDist_def, dite_eq_left ‹Nonempty S›]

/-- Every starting state's separation distance is bounded by `Matrix.maxSepDist`. -/
theorem separationDistFrom_le_maxSepDist (P : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℕ) :
    P.separationDistFrom π x t ≤ P.maxSepDist π t := by
  have : Nonempty S := ⟨x⟩
  rw [maxSepDist_eq_sup']
  exact le_sup' (fun z ↦ P.separationDistFrom π z t) (mem_univ x)

/-- Upper-bound characterization of `Matrix.maxSepDist` on a nonempty state space. -/
theorem maxSepDist_le_iff [Nonempty S] (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) (r : ℝ) :
    P.maxSepDist π t ≤ r ↔ ∀ x : S, P.separationDistFrom π x t ≤ r := by
  rw [maxSepDist_eq_sup', sup'_le_iff]
  simp

/-- Uniform stationary specialization: for $\pi = \mathrm{uniformDist}\,S$ on a nonempty finite
state space, $d_{\mathrm{sep}}(o, t) = 1 - |S| \min_{x \in S} P^t(o, x)$. -/
theorem separationDistFrom_uniformDist [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ) (o : S)
    (t : ℕ) :
    P.separationDistFrom (uniformDist S) o t =
      1 - (Fintype.card S : ℝ) * univ.inf' univ_nonempty (fun x ↦ (P ^ t) o x) := by
  have hpos : ∀ y : S, 0 < uniformDist S y := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [separationDistFrom_eq_sup' P hpos o t]
  have hrew : (fun x : S ↦ 1 - (P ^ t) o x / uniformDist S x) =
      fun x ↦ 1 - (Fintype.card S : ℝ) * (P ^ t) o x := by
    ext x; rw [uniformDist_apply, div_inv_eq_mul, mul_comm]
  rw [hrew]
  exact sup'_one_sub_mul_eq_one_sub_mul_inf' (Nat.cast_nonneg _) _

/-- For a row-stochastic matrix $P$ and probability distribution $\pi$,
`0 ≤ P.separationDistFrom π x t`. -/
theorem separationDistFrom_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) (x : S) (t : ℕ) : 0 ≤ P.separationDistFrom π x t := by
  classical
  have h : Nonempty S := ⟨x⟩
  rw [separationDistFrom_def, dite_eq_left h]
  have hrow : IsProbDist ((P ^ t) x) := by
    have hpow := hP.pow t
    exact ⟨fun y ↦ hpow.nonneg x y, hpow.row_sum x⟩
  exact vec_sep_nonneg h hrow hπ

/-- For a row-stochastic matrix $P$, `P.separationDistFrom π x t ≤ 1`. -/
theorem separationDistFrom_le_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (π : S → ℝ)
    (x : S) (t : ℕ) : P.separationDistFrom π x t ≤ 1 := by
  classical
  have h : Nonempty S := ⟨x⟩
  rw [separationDistFrom_def, dite_eq_left h]
  exact vec_sep_le_one h fun y ↦ (hP.pow t).nonneg x y

/-- For a row-stochastic matrix $P$ and probability distribution $\pi$, `0 ≤ P.maxSepDist π t`. -/
theorem maxSepDist_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) (t : ℕ) : 0 ≤ P.maxSepDist π t := by
  have : Nonempty S := hπ.nonempty
  exact (separationDistFrom_nonneg hP hπ (Classical.arbitrary S) t).trans
    (separationDistFrom_le_maxSepDist P π _ t)

/-- For a row-stochastic matrix $P$, `P.maxSepDist π t ≤ 1`. -/
theorem maxSepDist_le_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (π : S → ℝ) (t : ℕ) :
    P.maxSepDist π t ≤ 1 := by
  classical
  rw [maxSepDist_def]
  split_ifs with h
  · exact sup'_le _ _ fun x _ ↦ separationDistFrom_le_one hP π x t
  · exact zero_le_one

/-- Bridge to measure-theoretic `ProbabilityTheory.separationDiscrepancy` on finite measurable
spaces with measurable singletons. -/
theorem separationDistFrom_eq_separationDiscrepancy [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (x : S) (t : ℕ) :
    have hp : IsProbDist ((P ^ t) x) := ⟨fun y ↦ (hP.pow t).nonneg x y, (hP.pow t).row_sum x⟩
    P.separationDistFrom π x t =
      separationDiscrepancy hp.toPMF.toMeasure hπ.toPMF.toMeasure := by
  intro hp
  have : Nonempty S := ⟨x⟩
  rw [separationDistFrom_eq_sup' P hπ_pos x t,
    separationDiscrepancy_isProbDist_eq_sup' hp hπ hπ_pos]

/-- **Total-variation vs. separation inequality** (Levin–Peres): for row-stochastic $P$ and
strictly positive probability distribution $\pi$,
$d_{\mathrm{TV}}(P^t(x, \cdot), \pi) \le P.\mathrm{separationDistFrom}\,\pi\,x\,t$. -/
theorem tvDistVec_pow_le_separationDistFrom [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (x : S)
    (t : ℕ) : tvDistVec ((P ^ t) x) π ≤ P.separationDistFrom π x t := by
  have : Nonempty S := ⟨x⟩
  have hrow : IsProbDist ((P ^ t) x) := ⟨fun y ↦ (hP.pow t).nonneg x y, (hP.pow t).row_sum x⟩
  rw [separationDistFrom_eq_sup' P hπ_pos x t]
  exact tvDistVec_le_vec_sep hrow hπ hπ_pos

/-- Worst-case total-variation distance is bounded above by worst-case separation distance:
`P.maxTvDist π t ≤ P.maxSepDist π t`. -/
theorem maxTvDist_le_maxSepDist [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (t : ℕ) :
    P.maxTvDist π t ≤ P.maxSepDist π t := by
  have : Nonempty S := hπ.nonempty
  rw [maxTvDist_eq_sup', maxSepDist_eq_sup']
  exact sup'_le _ _ fun x _ ↦
    (tvDistVec_pow_le_separationDistFrom hP hπ hπ_pos x t).trans
      (le_sup' (fun z ↦ P.separationDistFrom π z t) (mem_univ x))

/-- Per-starting-state discrete separation distance is antitone in $t$ when $P$ is row-stochastic
and $\pi > 0$ is stationary for $P$. -/
theorem separationDistFrom_antitone {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_pos : ∀ y, 0 < π y) (x : S) :
    Antitone (P.separationDistFrom π x) := by
  classical
  have : Nonempty S := ⟨x⟩
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [separationDistFrom_eq_sup' P hπ_pos x (t + 1), separationDistFrom_eq_sup' P hπ_pos x t,
    pow_succ]
  exact vec_sep_mul_le (P ^ t) P hπ_pos hP.nonneg ((isStationaryMeasure_iff P π).mp hπ) x

/-- Worst-case discrete separation distance `P.maxSepDist π` is antitone when $P$ is
row-stochastic and $\pi > 0$ is stationary for $P$. -/
theorem maxSepDist_antitone {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (hπ_pos : ∀ y, 0 < π y) : Antitone (P.maxSepDist π) := by
  intro s t hst
  by_cases hE : IsEmpty S
  · have hnot : ¬ Nonempty S := not_nonempty_iff.mpr hE
    simp [maxSepDist_def, hnot]
  · have : Nonempty S := not_isEmpty_iff.mp hE
    rw [maxSepDist_eq_sup', maxSepDist_eq_sup']
    exact sup'_le _ _ fun x _ ↦
      (separationDistFrom_antitone hP hπ hπ_pos x hst).trans
        (le_sup' (fun z ↦ P.separationDistFrom π z s) (mem_univ x))

end DiscreteSeparation

section ContinuousSeparation
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Per-starting-state continuous-time separation distance
$\max_{y \in S} (1 - (e^{t Q})_{x, y} / \pi(y))$ from state $x$ to $\pi$ at time $t \in \mathbb{R}$,
guarded on empty state spaces and nonpositive $\pi(y)$. -/
noncomputable def ctmcSeparationDistFrom (Q : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℝ) : ℝ := by
  classical
  exact if h : Nonempty S then
    univ.sup' (@univ_nonempty S _ h)
      fun y ↦ if 0 < π y then 1 - NormedSpace.exp (t • Q) x y / π y else 0
  else 0

/-- Definitional unfolding of `Matrix.ctmcSeparationDistFrom`. -/
theorem ctmcSeparationDistFrom_def (Q : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℝ) :
    Q.ctmcSeparationDistFrom π x t = by
      classical
      exact if h : Nonempty S then
        univ.sup' (@univ_nonempty S _ h)
          fun y ↦ if 0 < π y then 1 - NormedSpace.exp (t • Q) x y / π y else 0
      else 0 := (rfl)

/-- Worst-case continuous-time separation distance $\max_{x \in S} d_{\mathrm{sep}}(x, t)$ at
time $t \in \mathbb{R}$ (defaulting to $0$ when $S$ is empty). -/
noncomputable def ctmcMaxSepDist (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : Nonempty S then
    univ.sup' (@univ_nonempty S _ h) fun x ↦ Q.ctmcSeparationDistFrom π x t
  else 0

/-- Definitional unfolding of `Matrix.ctmcMaxSepDist`. -/
theorem ctmcMaxSepDist_def (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    Q.ctmcMaxSepDist π t = by
      classical
      exact if h : Nonempty S then
        univ.sup' (@univ_nonempty S _ h) fun x ↦ Q.ctmcSeparationDistFrom π x t
      else 0 := (rfl)

/-- On a nonempty finite state space with strictly positive $\pi$, `Matrix.ctmcSeparationDistFrom`
equals $\max_{y \in S} (1 - (e^{t Q})_{x, y} / \pi(y))$. -/
theorem ctmcSeparationDistFrom_eq_sup' [Nonempty S] (Q : Matrix S S ℝ) {π : S → ℝ}
    (hπ_pos : ∀ y, 0 < π y) (x : S) (t : ℝ) :
    Q.ctmcSeparationDistFrom π x t =
      univ.sup' univ_nonempty (fun y ↦ 1 - NormedSpace.exp (t • Q) x y / π y) := by
  rw [ctmcSeparationDistFrom_def, dite_eq_left ‹Nonempty S›]
  exact sup'_congr univ_nonempty rfl fun y _ ↦ by rw [ite_eq_left (hπ_pos y)]

/-- On a nonempty finite state space, `Matrix.ctmcMaxSepDist` equals
$\max_{x \in S} Q.\mathrm{ctmcSeparationDistFrom}\,\pi\,x\,t$. -/
theorem ctmcMaxSepDist_eq_sup' [Nonempty S] (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    Q.ctmcMaxSepDist π t =
      univ.sup' univ_nonempty (fun x ↦ Q.ctmcSeparationDistFrom π x t) := by
  rw [ctmcMaxSepDist_def, dite_eq_left ‹Nonempty S›]

/-- Every starting state's continuous-time separation distance is bounded by
`Matrix.ctmcMaxSepDist`. -/
theorem ctmcSeparationDistFrom_le_ctmcMaxSepDist (Q : Matrix S S ℝ) (π : S → ℝ) (x : S) (t : ℝ) :
    Q.ctmcSeparationDistFrom π x t ≤ Q.ctmcMaxSepDist π t := by
  have : Nonempty S := ⟨x⟩
  rw [ctmcMaxSepDist_eq_sup']
  exact le_sup' (fun z ↦ Q.ctmcSeparationDistFrom π z t) (mem_univ x)

/-- Uniform stationary specialization in continuous time:
$d_{\mathrm{sep}}(o, t) = 1 - |S| \min_{x \in S} (e^{t Q})_{o, x}$. -/
theorem ctmcSeparationDistFrom_uniformDist [Nonempty S] (Q : Matrix S S ℝ) (o : S) (t : ℝ) :
    Q.ctmcSeparationDistFrom (uniformDist S) o t =
      1 - (Fintype.card S : ℝ) *
        univ.inf' univ_nonempty (fun x ↦ NormedSpace.exp (t • Q) o x) := by
  have hpos : ∀ y : S, 0 < uniformDist S y := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [ctmcSeparationDistFrom_eq_sup' Q hpos o t]
  have hrew : (fun x : S ↦ 1 - NormedSpace.exp (t • Q) o x / uniformDist S x) =
      fun x ↦ 1 - (Fintype.card S : ℝ) * NormedSpace.exp (t • Q) o x := by
    ext x; rw [uniformDist_apply, div_inv_eq_mul, mul_comm]
  rw [hrew]
  exact sup'_one_sub_mul_eq_one_sub_mul_inf' (Nat.cast_nonneg _) _

/-- Nonnegativity of `Matrix.ctmcSeparationDistFrom` for a Markov generator $Q$, $t \ge 0$, and
probability distribution $\pi$. -/
theorem ctmcSeparationDistFrom_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : IsProbDist π) (x : S) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Q.ctmcSeparationDistFrom π x t := by
  have h : Nonempty S := ⟨x⟩
  rw [ctmcSeparationDistFrom_def, dite_eq_left h]
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  exact vec_sep_nonneg h ⟨fun y ↦ hstoch.nonneg x y, hstoch.row_sum x⟩ hπ

/-- Upper bound `Q.ctmcSeparationDistFrom π x t ≤ 1` for a Markov generator $Q$ and $t \ge 0$. -/
theorem ctmcSeparationDistFrom_le_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (π : S → ℝ)
    (x : S) {t : ℝ} (ht : 0 ≤ t) : Q.ctmcSeparationDistFrom π x t ≤ 1 := by
  have h : Nonempty S := ⟨x⟩
  rw [ctmcSeparationDistFrom_def, dite_eq_left h]
  exact vec_sep_le_one h fun y ↦ (isStochasticMatrix_exp_smul hQ ht).nonneg x y

/-- Nonnegativity of `Matrix.ctmcMaxSepDist` for a Markov generator $Q$, $t \ge 0$, and
probability distribution $\pi$. -/
theorem ctmcMaxSepDist_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : IsProbDist π) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q.ctmcMaxSepDist π t := by
  have : Nonempty S := hπ.nonempty
  exact (ctmcSeparationDistFrom_nonneg hQ hπ (Classical.arbitrary S) ht).trans
    (ctmcSeparationDistFrom_le_ctmcMaxSepDist Q π _ t)

/-- Upper bound `Q.ctmcMaxSepDist π t ≤ 1` for a Markov generator $Q$ and $t \ge 0$. -/
theorem ctmcMaxSepDist_le_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (π : S → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : Q.ctmcMaxSepDist π t ≤ 1 := by
  rw [ctmcMaxSepDist_def]
  split_ifs with h
  · exact sup'_le _ _ fun x _ ↦ ctmcSeparationDistFrom_le_one hQ π x ht
  · exact zero_le_one

/-- Worst-case continuous-time total-variation distance is bounded above by worst-case
continuous-time separation distance: `Q.ctmcMaxTvDist π t ≤ Q.ctmcMaxSepDist π t`. -/
theorem ctmcMaxTvDist_le_ctmcMaxSepDist {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) {t : ℝ} (ht : 0 ≤ t) :
    Q.ctmcMaxTvDist π t ≤ Q.ctmcMaxSepDist π t := by
  have : Nonempty S := hπ.nonempty
  have hstoch := isStochasticMatrix_exp_smul hQ ht
  rw [ctmcMaxTvDist_eq_sup', ctmcMaxSepDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ ?_
  have hpt : tvDistVec (NormedSpace.exp (t • Q) x) π ≤ Q.ctmcSeparationDistFrom π x t := by
    rw [ctmcSeparationDistFrom_eq_sup' Q hπ_pos x t]
    exact tvDistVec_le_vec_sep ⟨fun y ↦ hstoch.nonneg x y, hstoch.row_sum x⟩ hπ hπ_pos
  exact hpt.trans (le_sup' (fun z ↦ Q.ctmcSeparationDistFrom π z t) (mem_univ x))

/-- Per-starting-state continuous-time separation distance is antitone on $\mathbb{R}$ when $Q$ is
a Markov generator and $\pi > 0$ satisfies $\pi Q = 0$. -/
theorem ctmcSeparationDistFrom_antitone {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_pos : ∀ y, 0 < π y) (x : S) :
    Antitone (Q.ctmcSeparationDistFrom π x) := by
  have : Nonempty S := ⟨x⟩
  intro s t hst
  rw [ctmcSeparationDistFrom_eq_sup' Q hπ_pos x t, ctmcSeparationDistFrom_eq_sup' Q hπ_pos x s,
    show NormedSpace.exp (t • Q) = NormedSpace.exp (s • Q) * NormedSpace.exp ((t - s) • Q) by
      rw [← exp_add_smul, add_sub_cancel]]
  exact vec_sep_mul_le (NormedSpace.exp (s • Q)) (NormedSpace.exp ((t - s) • Q)) hπ_pos
    (isStochasticMatrix_exp_smul hQ (sub_nonneg.mpr hst)).nonneg
    (vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ (t - s)) x

/-- Worst-case continuous-time separation distance `Q.ctmcMaxSepDist π` is antitone on
$\mathbb{R}$ when $Q$ is a Markov generator and $\pi > 0$ satisfies $\pi Q = 0$. -/
theorem ctmcMaxSepDist_antitone {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (hπ_pos : ∀ y, 0 < π y) : Antitone (Q.ctmcMaxSepDist π) := by
  intro s t hst
  by_cases hE : IsEmpty S
  · have hnot : ¬ Nonempty S := not_nonempty_iff.mpr hE
    simp [ctmcMaxSepDist_def, hnot]
  · have : Nonempty S := not_isEmpty_iff.mp hE
    rw [ctmcMaxSepDist_eq_sup', ctmcMaxSepDist_eq_sup']
    exact sup'_le _ _ fun x _ ↦
      (ctmcSeparationDistFrom_antitone hQ hπ hπ_pos x hst).trans
        (le_sup' (fun z ↦ Q.ctmcSeparationDistFrom π z s) (mem_univ x))

end ContinuousSeparation

end Matrix

/-! ### 2. Group-Action Translation Invariance, Gumbel Profile, and Random Transpositions -/

namespace ProbabilityTheory

private def matrixEvalAddMonoidHom {α : Type*} (i j : α) : Matrix α α ℝ →+ ℝ where
  toFun M := M i j
  map_zero' := rfl
  map_add' _ _ := rfl

section GroupActionSymmetry
variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- Right-translation invariance of `groupActionGenerator` when $\Gamma$ acts on itself by left
multiplication. -/
theorem groupActionGenerator_mul_right (c : Γ → ℝ) (x y h : Γ) :
    groupActionGenerator (X := Γ) c (x * h) (y * h) = groupActionGenerator (X := Γ) c x y := by
  simp only [groupActionGenerator_apply, smul_eq_mul, ← mul_assoc, mul_left_inj]

/-- Right-translation invariance of `groupActionSemigroup` when $\Gamma$ acts on itself by left
multiplication. -/
theorem groupActionSemigroup_mul_right (c : Γ → ℝ) (t : ℝ) (x y h : Γ) :
    groupActionSemigroup (X := Γ) c t (x * h) (y * h) =
      groupActionSemigroup (X := Γ) c t x y := by
  let Q : Matrix Γ Γ ℝ := groupActionGenerator (X := Γ) c
  have hpow : ∀ k : ℕ, ∀ u v : Γ, ((t • Q) ^ k) (u * h) (v * h) = ((t • Q) ^ k) u v := by
    intro k
    induction k with
    | zero => intro u v; simp [Matrix.one_apply, mul_left_inj]
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun z ↦ ?_).symm
      change ((t • Q) ^ k) u z * (t • Q) z v =
        ((t • Q) ^ k) (u * h) (z * h) * (t • Q) (z * h) (v * h)
      rw [ih u z]
      simp only [Q, Matrix.smul_apply, smul_eq_mul, groupActionGenerator_mul_right c z v h]
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • Q) ^ k)
      (NormedSpace.exp (t • Q)) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  have hlhs : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) (x * h) (y * h))
      (NormedSpace.exp (t • Q) (x * h) (y * h)) :=
    (hexp.map (matrixEvalAddMonoidHom (x * h) (y * h))
      (continuous_apply_apply (x * h) (y * h))).congr_fun fun _ ↦ rfl
  have hrhs : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) x y)
      (NormedSpace.exp (t • Q) x y) :=
    (hexp.map (matrixEvalAddMonoidHom x y) (continuous_apply_apply x y)).congr_fun fun _ ↦ rfl
  simp_rw [hpow _ x y] at hlhs
  exact hlhs.unique hrhs

/-- For $\Gamma$ acting on itself by left multiplication, per-state continuous-time separation
distance to `uniformDist Γ` is independent of the starting state $x \in \Gamma$. -/
theorem ctmcSeparationDistFrom_groupActionGenerator_uniformDist (c : Γ → ℝ) (x : Γ) (t : ℝ) :
    (groupActionGenerator (X := Γ) c).ctmcSeparationDistFrom (uniformDist Γ) x t =
      (groupActionGenerator (X := Γ) c).ctmcSeparationDistFrom (uniformDist Γ) 1 t := by
  have hpos : ∀ y : Γ, 0 < uniformDist Γ y := fun _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Matrix.ctmcSeparationDistFrom_eq_sup' _ hpos x t,
    Matrix.ctmcSeparationDistFrom_eq_sup' _ hpos 1 t]
  have hrel (y : Γ) : NormedSpace.exp (t • groupActionGenerator (X := Γ) c) x y =
      NormedSpace.exp (t • groupActionGenerator (X := Γ) c) 1 (y * x⁻¹) := by
    have h := groupActionSemigroup_mul_right c t 1 (y * x⁻¹) x
    simpa [groupActionSemigroup_def] using h
  refine le_antisymm (sup'_le _ _ fun y _ ↦ ?_) (sup'_le _ _ fun z _ ↦ ?_)
  · rw [hrel y, uniformDist_apply, ← uniformDist_apply Γ (y * x⁻¹)]
    exact le_sup' (fun w ↦ 1 - NormedSpace.exp (t • groupActionGenerator c) 1 w /
      uniformDist Γ w) (mem_univ (y * x⁻¹))
  · have hz := hrel (z * x)
    rw [mul_inv_cancel_right] at hz
    rw [← hz, uniformDist_apply, ← uniformDist_apply Γ (z * x)]
    exact le_sup' (fun y ↦ 1 - NormedSpace.exp (t • groupActionGenerator c) x y /
      uniformDist Γ y) (mem_univ (z * x))

/-- Worst-case continuous-time separation distance of `groupActionGenerator (X := Γ) c` to
`uniformDist Γ` equals its separation distance started from the identity `1 : Γ`. -/
theorem ctmcMaxSepDist_groupActionGenerator_uniformDist (c : Γ → ℝ) (t : ℝ) :
    (groupActionGenerator (X := Γ) c).ctmcMaxSepDist (uniformDist Γ) t =
      (groupActionGenerator (X := Γ) c).ctmcSeparationDistFrom (uniformDist Γ) 1 t := by
  rw [Matrix.ctmcMaxSepDist_eq_sup']
  refine le_antisymm (sup'_le _ _ fun x _ ↦
      (ctmcSeparationDistFrom_groupActionGenerator_uniformDist c x t).le) ?_
  exact le_sup' (fun x ↦ (groupActionGenerator c).ctmcSeparationDistFrom (uniformDist Γ) x t)
    (mem_univ (1 : Γ))

end GroupActionSymmetry

section GumbelCutoffProfile

/-- The **Gumbel cutoff profile** $c \mapsto 1 - \exp(-\exp(-c))$ on $\mathbb{R}$, equal to the
complementary cumulative distribution function of the standard Gumbel distribution. -/
noncomputable def gumbelCutoffProfile (c : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-c))

/-- Definitional unfolding of `ProbabilityTheory.gumbelCutoffProfile`. -/
theorem gumbelCutoffProfile_def :
    gumbelCutoffProfile = fun c : ℝ ↦ 1 - Real.exp (-Real.exp (-c)) := rfl

@[simp, grind =]
theorem gumbelCutoffProfile_apply (c : ℝ) :
    gumbelCutoffProfile c = 1 - Real.exp (-Real.exp (-c)) := rfl

/-- `ProbabilityTheory.gumbelCutoffProfile` is continuous on $\mathbb{R}$. -/
theorem continuous_gumbelCutoffProfile : Continuous gumbelCutoffProfile :=
  continuous_const.sub (Real.continuous_exp.comp (Real.continuous_exp.comp continuous_neg).neg)

/-- `ProbabilityTheory.gumbelCutoffProfile` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_gumbelCutoffProfile : StrictAnti gumbelCutoffProfile := fun _ _ hab ↦ by
  simp only [gumbelCutoffProfile_apply]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hab)))]

/-- `ProbabilityTheory.gumbelCutoffProfile` is antitone on $\mathbb{R}$. -/
theorem antitone_gumbelCutoffProfile : Antitone gumbelCutoffProfile :=
  strictAnti_gumbelCutoffProfile.antitone

/-- For every $c \in \mathbb{R}$, `gumbelCutoffProfile c ∈ Set.Icc 0 1` (in fact strictly in
`(0, 1)`). -/
theorem gumbelCutoffProfile_mem_Icc (c : ℝ) : gumbelCutoffProfile c ∈ Set.Icc 0 1 := by
  simp only [Set.mem_Icc, gumbelCutoffProfile_apply]
  have hlt1 : Real.exp (-Real.exp (-c)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos (-c)))
  exact ⟨sub_nonneg.mpr hlt1.le, by linarith [Real.exp_pos (-Real.exp (-c))]⟩

/-- As $c \to -\infty$, `gumbelCutoffProfile c → 1`. -/
theorem tendsto_gumbelCutoffProfile_atBot : Tendsto gumbelCutoffProfile atBot (𝓝 1) := by
  have hexp_top : Tendsto (fun c : ℝ ↦ Real.exp (-c)) atBot atTop :=
    Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  simpa only [gumbelCutoffProfile_def, Function.comp_def, sub_zero] using
    tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp_top)

/-- As $c \to +\infty$, `gumbelCutoffProfile c → 0`. -/
theorem tendsto_gumbelCutoffProfile_atTop : Tendsto gumbelCutoffProfile atTop (𝓝 0) := by
  have hinner : Tendsto (fun c : ℝ ↦ -Real.exp (-c)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (-Real.exp (-c))) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp hinner
  simpa only [gumbelCutoffProfile_def, sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

end GumbelCutoffProfile

section RandomTranspositions

/-- Transition matrix $P_n(\sigma, \tau) = \nu_n(\sigma^{-1} \tau)$ of the discrete-time
Diaconis–Shahshahani random transposition walk on $\mathfrak{S}_n = \mathrm{Equiv.Perm}
(\mathrm{Fin}\,n)$ (Persi Diaconis and Mehrdad Shahshahani, *Zeitschrift für
Wahrscheinlichkeitstheorie und verwandte Gebiete* 57 (1981), 159–179). -/
noncomputable def randomTranspositionMatrix (n : ℕ) [NeZero n] :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun σ τ ↦ TauCeti.randomTranspositionDist n (σ⁻¹ * τ)

/-- Definitional unfolding of `ProbabilityTheory.randomTranspositionMatrix`. -/
theorem randomTranspositionMatrix_def (n : ℕ) [NeZero n] :
    randomTranspositionMatrix n =
      Matrix.of fun σ τ ↦ TauCeti.randomTranspositionDist n (σ⁻¹ * τ) := rfl

@[simp, grind =]
theorem randomTranspositionMatrix_apply (n : ℕ) [NeZero n] (σ τ : Equiv.Perm (Fin n)) :
    randomTranspositionMatrix n σ τ = TauCeti.randomTranspositionDist n (σ⁻¹ * τ) := rfl

/-- `randomTranspositionMatrix n` is symmetric for every $n \ge 1$. -/
theorem isSymm_randomTranspositionMatrix (n : ℕ) [NeZero n] :
    (randomTranspositionMatrix n).IsSymm := by
  ext σ τ
  simp only [Matrix.transpose_apply, randomTranspositionMatrix_apply]
  have hinv : (τ⁻¹ * σ)⁻¹ = σ⁻¹ * τ := by simp
  rw [← TauCeti.randomTranspositionDist_inv (τ⁻¹ * σ), hinv]

/-- `randomTranspositionMatrix n` is row-stochastic for every $n \ge 1$. -/
theorem isStochasticMatrix_randomTranspositionMatrix (n : ℕ) [NeZero n] :
    IsStochasticMatrix (randomTranspositionMatrix n) := by
  refine ⟨fun σ τ ↦ TauCeti.randomTranspositionDist_nonneg _, fun σ ↦ ?_⟩
  simp only [randomTranspositionMatrix_apply]
  exact (Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun _ ↦ rfl).trans
    (TauCeti.isProbDist_randomTranspositionDist n).sum_eq_one

/-- The uniform distribution on $\mathfrak{S}_n$ is stationary for `randomTranspositionMatrix n`.
-/
theorem isStationaryMeasure_randomTranspositionMatrix_uniformDist (n : ℕ) [NeZero n] :
    IsStationaryMeasure (randomTranspositionMatrix n) (uniformDist (Equiv.Perm (Fin n))) := by
  rw [isStationaryMeasure_iff]
  ext τ
  simp only [Matrix.vecMul, dotProduct, uniformDist_apply, ← mul_sum]
  have hcol : ∑ σ : Equiv.Perm (Fin n), randomTranspositionMatrix n σ τ = 1 := by
    calc ∑ σ : Equiv.Perm (Fin n), randomTranspositionMatrix n σ τ
        = ∑ σ : Equiv.Perm (Fin n), randomTranspositionMatrix n τ σ :=
          sum_congr rfl fun σ _ ↦ by
            simpa using congr_fun (congr_fun (isSymm_randomTranspositionMatrix n) τ) σ
      _ = 1 := (isStochasticMatrix_randomTranspositionMatrix n).row_sum τ
  rw [hcol, mul_one]

/-- The continuous-time random transposition generator on $\mathfrak{S}_n$ equals
`randomTranspositionMatrix n - 1`. -/
theorem groupActionGenerator_randomTranspositionDist (n : ℕ) [NeZero n] :
    groupActionGenerator (X := Equiv.Perm (Fin n)) (TauCeti.randomTranspositionDist n) =
      randomTranspositionMatrix n - 1 := by
  ext σ τ
  rw [groupActionGenerator_apply, Matrix.sub_apply, randomTranspositionMatrix_apply,
    Matrix.one_apply, (TauCeti.isProbDist_randomTranspositionDist n).sum_eq_one]
  congr 1
  have hiff (g : Equiv.Perm (Fin n)) : g⁻¹ • σ = τ ↔ g = σ * τ⁻¹ := by
    rw [smul_eq_mul]
    exact ⟨fun h ↦ by rw [← h]; group, fun h ↦ by rw [h]; group⟩
  simp only [hiff, sum_ite_eq', mem_univ, ↓reduceIte]
  have hconj : σ * τ⁻¹ = σ * (τ⁻¹ * σ) * σ⁻¹ := by group
  rw [hconj, TauCeti.randomTranspositionDist_conj,
    show τ⁻¹ * σ = (σ⁻¹ * τ)⁻¹ by group, TauCeti.randomTranspositionDist_inv]

/-- By left-translation invariance of `randomTranspositionMatrix n`, its worst-case separation
distance to `uniformDist` equals the separation distance started from `1`. -/
theorem maxSepDist_randomTranspositionMatrix_uniformDist (n : ℕ) [NeZero n] (t : ℕ) :
    (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n))) t =
      (randomTranspositionMatrix n).separationDistFrom (uniformDist (Equiv.Perm (Fin n))) 1 t := by
  have hpow : ∀ k : ℕ, ∀ ρ σ τ : Equiv.Perm (Fin n),
      ((randomTranspositionMatrix n) ^ k) (ρ * σ) (ρ * τ) =
        ((randomTranspositionMatrix n) ^ k) σ τ := by
    intro k
    induction k with
    | zero => intro ρ σ τ; simp [Matrix.one_apply]
    | succ k ih =>
      intro ρ σ τ
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine (Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun ξ ↦ ?_).symm
      change (randomTranspositionMatrix n ^ k) σ ξ * randomTranspositionMatrix n ξ τ =
        (randomTranspositionMatrix n ^ k) (ρ * σ) (ρ * ξ) *
          randomTranspositionMatrix n (ρ * ξ) (ρ * τ)
      rw [ih ρ σ ξ, randomTranspositionMatrix_apply, randomTranspositionMatrix_apply]
      have hmul : (ρ * ξ)⁻¹ * (ρ * τ) = ξ⁻¹ * τ := by group
      rw [hmul]
  have hfrom (σ : Equiv.Perm (Fin n)) :
      (randomTranspositionMatrix n).separationDistFrom (uniformDist (Equiv.Perm (Fin n))) σ t =
        (randomTranspositionMatrix n).separationDistFrom
          (uniformDist (Equiv.Perm (Fin n))) 1 t := by
    rw [Matrix.separationDistFrom_uniformDist, Matrix.separationDistFrom_uniformDist]
    congr 2
    refine le_antisymm (le_inf' _ _ fun τ _ ↦ ?_) (le_inf' _ _ fun τ _ ↦ ?_)
    · calc univ.inf' univ_nonempty (fun x ↦ (randomTranspositionMatrix n ^ t) σ x)
          ≤ (randomTranspositionMatrix n ^ t) σ (σ * τ) := inf'_le _ (mem_univ (σ * τ))
        _ = (randomTranspositionMatrix n ^ t) 1 τ := by simpa using hpow t σ 1 τ
    · calc univ.inf' univ_nonempty (fun x ↦ (randomTranspositionMatrix n ^ t) 1 x)
          ≤ (randomTranspositionMatrix n ^ t) 1 (σ⁻¹ * τ) := inf'_le _ (mem_univ (σ⁻¹ * τ))
        _ = (randomTranspositionMatrix n ^ t) σ τ := by
            simpa [mul_inv_cancel_left] using (hpow t σ 1 (σ⁻¹ * τ)).symm
  rw [Matrix.maxSepDist_eq_sup']
  refine le_antisymm (sup'_le _ _ fun σ _ ↦ (hfrom σ).le) ?_
  exact le_sup'
    (fun σ ↦ (randomTranspositionMatrix n).separationDistFrom (uniformDist _) σ t)
    (mem_univ (1 : Equiv.Perm (Fin n)))

/-- **Minimum-likelihood conjecture for continuous-time random transpositions**: for every
$n \ge 2$, every $t \ge 0$, and every $n$-cycle $\gamma \in \mathfrak{S}_n$, the continuous-time
random transposition transition probability $p_t(1, \sigma)$ on $\mathfrak{S}_n$ (Diaconis and
Shahshahani, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 57 (1981),
159–179) attains its minimum over $\sigma \in \mathfrak{S}_n$ at $\sigma = \gamma$. Posed as an
open problem in Lucas Teyssier, "Every cutoff profile is possible", *Electronic Journal of
Probability* (2026), DOI `10.1214/26-ejp1541`. -/
def RandomTranspositionMinLikelihoodConjecture : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    ∀ t : ℝ, 0 ≤ t → ∀ γ : Equiv.Perm (Fin n), γ.IsCycle → γ.supportFinset.card = n →
      ∀ σ : Equiv.Perm (Fin n),
        groupActionSemigroup (TauCeti.randomTranspositionDist n) t (1 : Equiv.Perm (Fin n)) γ ≤
          groupActionSemigroup (TauCeti.randomTranspositionDist n) t (1 : Equiv.Perm (Fin n)) σ

/-- Unfolding formula for `ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`. -/
theorem randomTranspositionMinLikelihoodConjecture_def :
    RandomTranspositionMinLikelihoodConjecture =
      (∀ (n : ℕ) (hn : 2 ≤ n),
        have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
        ∀ t : ℝ, 0 ≤ t → ∀ γ : Equiv.Perm (Fin n), γ.IsCycle → γ.supportFinset.card = n →
          ∀ σ : Equiv.Perm (Fin n),
            groupActionSemigroup (TauCeti.randomTranspositionDist n) t
              (1 : Equiv.Perm (Fin n)) γ ≤
            groupActionSemigroup (TauCeti.randomTranspositionDist n) t
              (1 : Equiv.Perm (Fin n)) σ) := rfl

@[simp, grind =]
theorem randomTranspositionMinLikelihoodConjecture_iff :
    RandomTranspositionMinLikelihoodConjecture ↔
      ∀ (n : ℕ) (hn : 2 ≤ n),
        have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
        ∀ t : ℝ, 0 ≤ t → ∀ γ : Equiv.Perm (Fin n), γ.IsCycle → γ.supportFinset.card = n →
          ∀ σ : Equiv.Perm (Fin n),
            groupActionSemigroup (TauCeti.randomTranspositionDist n) t
              (1 : Equiv.Perm (Fin n)) γ ≤
            groupActionSemigroup (TauCeti.randomTranspositionDist n) t
              (1 : Equiv.Perm (Fin n)) σ := Iff.rfl

/-- **Discrete-time random transposition Gumbel separation cutoff conjecture**: for every
$c \in \mathbb{R}$, the worst-case separation distance of the discrete-time Diaconis–Shahshahani
random transposition walk on $\mathfrak{S}_n$ (Diaconis and Shahshahani, *Zeitschrift für
Wahrscheinlichkeitstheorie und verwandte Gebiete* 57 (1981), 159–179; Aldous and Diaconis,
*Advances in Applied Mathematics* 8 (1987), 69–97) at step $\lfloor \frac{1}{2} n (\log n + c)
\rfloor$ converges as $n \to \infty$ to $1 - e^{-e^{-c}}$. Formulated in Lucas Teyssier, "Every
cutoff profile is possible", *Electronic Journal of Probability* (2026), DOI `10.1214/26-ejp1541`.
-/
def RandomTranspositionSeparationConjecture : Prop :=
  ∀ c : ℝ,
    Tendsto
      (fun n : ℕ ↦
        if hn : 2 ≤ n then
          have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
          (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n)))
            ⌊(1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)⌋₊
        else 0)
      atTop (𝓝 (gumbelCutoffProfile c))

/-- Unfolding formula for `ProbabilityTheory.RandomTranspositionSeparationConjecture`. -/
theorem randomTranspositionSeparationConjecture_def :
    RandomTranspositionSeparationConjecture =
      (∀ c : ℝ,
        Tendsto
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
              (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n)))
                ⌊(1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)⌋₊
            else 0)
          atTop (𝓝 (gumbelCutoffProfile c))) := rfl

@[simp, grind =]
theorem randomTranspositionSeparationConjecture_iff :
    RandomTranspositionSeparationConjecture ↔
      ∀ c : ℝ,
        Tendsto
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
              (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n)))
                ⌊(1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)⌋₊
            else 0)
          atTop (𝓝 (gumbelCutoffProfile c)) := Iff.rfl

/-- **Continuous-time random transposition Gumbel separation cutoff conjecture**: for every
$c \in \mathbb{R}$, the worst-case continuous-time separation distance of the random transposition
walk on $\mathfrak{S}_n$ (Diaconis and Shahshahani, *Zeitschrift für Wahrscheinlichkeitstheorie
und verwandte Gebiete* 57 (1981), 159–179) at time $\frac{1}{2} n (\log n + c)$ converges as
$n \to \infty$ to $1 - e^{-e^{-c}}$. Formulated in Lucas Teyssier, "Every cutoff profile is
possible", *Electronic Journal of Probability* (2026), DOI `10.1214/26-ejp1541`. -/
def RandomTranspositionContSeparationConjecture : Prop :=
  ∀ c : ℝ,
    Tendsto
      (fun n : ℕ ↦
        if hn : 2 ≤ n then
          have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
          (groupActionGenerator (X := Equiv.Perm (Fin n))
            (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
              (uniformDist (Equiv.Perm (Fin n)))
              ((1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c))
        else 0)
      atTop (𝓝 (gumbelCutoffProfile c))

/-- Unfolding formula for `ProbabilityTheory.RandomTranspositionContSeparationConjecture`. -/
theorem randomTranspositionContSeparationConjecture_def :
    RandomTranspositionContSeparationConjecture =
      (∀ c : ℝ,
        Tendsto
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
              (groupActionGenerator (X := Equiv.Perm (Fin n))
                (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
                  (uniformDist (Equiv.Perm (Fin n)))
                  ((1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c))
            else 0)
          atTop (𝓝 (gumbelCutoffProfile c))) := rfl

@[simp, grind =]
theorem randomTranspositionContSeparationConjecture_iff :
    RandomTranspositionContSeparationConjecture ↔
      ∀ c : ℝ,
        Tendsto
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
              (groupActionGenerator (X := Equiv.Perm (Fin n))
                (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
                  (uniformDist (Equiv.Perm (Fin n)))
                  ((1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c))
            else 0)
          atTop (𝓝 (gumbelCutoffProfile c)) := Iff.rfl

/-- Conditional minimum-likelihood formula: under `RandomTranspositionMinLikelihoodConjecture`,
for every $n \ge 2$, $t \ge 0$, and $n$-cycle $\gamma \in \mathfrak{S}_n$, the continuous-time
separation distance equals $1 - n!\,p_t(1, \gamma)$. -/
theorem ctmcMaxSepDist_randomTransposition_of_minLikelihood
    (h : RandomTranspositionMinLikelihoodConjecture) {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    {γ : Equiv.Perm (Fin n)} (hγ_cyc : γ.IsCycle) (hγ_card : γ.supportFinset.card = n) :
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    (groupActionGenerator (X := Equiv.Perm (Fin n))
      (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
        (uniformDist (Equiv.Perm (Fin n))) t =
      1 - (n.factorial : ℝ) *
        groupActionSemigroup (TauCeti.randomTranspositionDist n) t (1 : Equiv.Perm (Fin n)) γ := by
  intro
  rw [ctmcMaxSepDist_groupActionGenerator_uniformDist,
    Matrix.ctmcSeparationDistFrom_uniformDist, Fintype.card_perm, Fintype.card_fin]
  congr 2
  refine le_antisymm (inf'_le _ (mem_univ γ)) (le_inf' _ _ fun σ _ ↦ ?_)
  simpa only [groupActionSemigroup_def] using h n hn t ht γ hγ_cyc hγ_card σ

/-- Conditional cutoff consequence: `RandomTranspositionSeparationConjecture` implies
Aldous–Diaconis cut-off (`HasCutoff`) at scale $t_n = \frac{1}{2} n \log n$. -/
theorem RandomTranspositionSeparationConjecture.hasCutoff
    (h : RandomTranspositionSeparationConjecture) :
    HasCutoff
      (fun n k ↦
        if hn : 2 ≤ n then
          have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
          (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n))) k
        else 0)
      (fun n ↦ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  set d : ℕ → ℕ → ℝ := fun n k ↦
    if hn : 2 ≤ n then
      have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
      (randomTranspositionMatrix n).maxSepDist (uniformDist (Equiv.Perm (Fin n))) k
    else 0
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf_n : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) atTop atTop :=
    hhalf_n.atTop_mul_atTop₀ hlog
  have hwt : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) * (n : ℝ)) /
      ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hlog).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Function.comp_apply]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    field_simp [hn_ne, hlog_ne]
  have hd_anti (n : ℕ) : Antitone (d n) := by
    by_cases hn : 2 ≤ n
    · have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
      simpa only [d, dite_eq_left hn] using
        Matrix.maxSepDist_antitone (isStochasticMatrix_randomTranspositionMatrix n)
          (isStationaryMeasure_randomTranspositionMatrix_uniformDist n)
          (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    · simpa only [d, dite_eq_right hn] using antitone_const
  have hd_bdd (n k : ℕ) : 0 ≤ d n k ∧ d n k ≤ 1 := by
    by_cases hn : 2 ≤ n
    · have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
      simp only [d, dite_eq_left hn]
      exact ⟨Matrix.maxSepDist_nonneg (isStochasticMatrix_randomTranspositionMatrix n)
          (isProbDist_uniformDist _) k,
        Matrix.maxSepDist_le_one (isStochasticMatrix_randomTranspositionMatrix n) _ k⟩
    · simp [d, hn]
  refine hasCutoff_of_window ht hwt hd_anti hd_bdd
    (f_hi := fun c ↦ gumbelCutoffProfile c + c⁻¹)
    (f_lo := fun c ↦ gumbelCutoffProfile (-c) - c⁻¹) ?_ ?_ ?_ ?_
  · intro c hc
    have heq (n : ℕ) : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
        c * ((1 / 2 : ℝ) * (n : ℝ)) = (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c) := by ring
    simp_rw [heq]
    filter_upwards [(h c).eventually (Iio_mem_nhds (lt_add_of_pos_right _ (inv_pos.mpr hc)))]
      with n hn
    exact hn.le
  · simpa using tendsto_gumbelCutoffProfile_atTop.add tendsto_inv_atTop_zero
  · intro c hc
    have heq (n : ℕ) : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) -
        c * ((1 / 2 : ℝ) * (n : ℝ)) =
        (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + -c) := by ring
    simp_rw [heq]
    filter_upwards [(h (-c)).eventually
        (Ioi_mem_nhds (sub_lt_self _ (inv_pos.mpr hc)))] with n hn
    exact hn.le
  · simpa using (tendsto_gumbelCutoffProfile_atBot.comp tendsto_neg_atTop_atBot).sub
      tendsto_inv_atTop_zero

/-- Equivalence between the unfloored and integer-floored time parameterizations of
`RandomTranspositionContSeparationConjecture`. -/
theorem randomTranspositionContSeparationConjecture_iff_natFloor :
    RandomTranspositionContSeparationConjecture ↔
      ∀ c : ℝ,
        Tendsto
          (fun n : ℕ ↦
            if hn : 2 ≤ n then
              have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
              (groupActionGenerator (X := Equiv.Perm (Fin n))
                (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
                  (uniformDist (Equiv.Perm (Fin n)))
                  (⌊(1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)⌋₊ : ℝ)
            else 0)
          atTop (𝓝 (gumbelCutoffProfile c)) := by
  have hanti : ∀ {n : ℕ} (hn : 2 ≤ n),
      have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
      Antitone ((groupActionGenerator (X := Equiv.Perm (Fin n))
        (TauCeti.randomTranspositionDist n)).ctmcMaxSepDist
          (uniformDist (Equiv.Perm (Fin n)))) := fun {n} hn ↦ by
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn⟩
    exact Matrix.ctmcMaxSepDist_antitone
      (isMarkovGenerator_groupActionGenerator TauCeti.randomTranspositionDist_nonneg)
      (uniformDist_vecMul_groupActionGenerator TauCeti.randomTranspositionDist_inv)
      (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun h c ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun h c ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      continuous_gumbelCutoffProfile.continuousAt (ε / 2) (half_pos hε)
    have hc_sub : gumbelCutoffProfile (c - δ / 2) - gumbelCutoffProfile c < ε / 2 := by
      have hd := hδ_cont (x := c - δ / 2) (by
        rw [Real.dist_eq, show c - δ / 2 - c = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos)
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans_lt hd
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop (max 2 (⌈4 / δ⌉₊ + 1))).and <|
        (hlog.eventually (eventually_ge_atTop (-c))).and <|
          (((h c).eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
            ((h (c - δ / 2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_ge, hlog_ge, hnc, hnc_sub⟩ := hN n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn_ge
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn2⟩
    have hn_delta : 1 ≤ (δ / 4) * (n : ℝ) := by
      have hceil_nat : ⌈4 / δ⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_right 2 _).trans hn_ge)
      have hceil : 4 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_nat)
      have hmul := mul_le_mul_of_nonneg_left hceil (show 0 ≤ δ / 4 by positivity)
      rwa [show δ / 4 * (4 / δ) = 1 by field_simp [hδ_pos.ne']] at hmul
    set t_c : ℝ := (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)
    set t_sub : ℝ := (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + (c - δ / 2))
    have ht_nn : 0 ≤ t_c := mul_nonneg (by positivity) (by linarith)
    have hfl_le : (⌊t_c⌋₊ : ℝ) ≤ t_c := Nat.floor_le ht_nn
    have hsub_le : t_sub ≤ (⌊t_c⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one t_c
      have hdiff : t_c - t_sub = (δ / 4) * (n : ℝ) := by dsimp [t_c, t_sub]; ring
      linarith
    have hlo := hanti hn2 hfl_le
    have hhi := hanti hn2 hsub_le
    simp only [dite_eq_left hn2, Real.dist_eq] at hnc hnc_sub ⊢
    rw [abs_lt] at hnc hnc_sub ⊢
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
      continuous_gumbelCutoffProfile.continuousAt (ε / 2) (half_pos hε)
    have hc_add : gumbelCutoffProfile c - gumbelCutoffProfile (c + δ / 2) < ε / 2 := by
      have hd := hδ_cont (x := c + δ / 2) (by
        rw [Real.dist_eq, show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop (max 2 (⌈4 / δ⌉₊ + 1))).and <|
        (hlog.eventually (eventually_ge_atTop (-c))).and <|
          (((h c).eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
            ((h (c + δ / 2)).eventually (Metric.ball_mem_nhds _ (half_pos hε))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_ge, hlog_ge, hnc, hnc_add⟩ := hN n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn_ge
    have : NeZero n := ⟨Nat.ne_zero_of_lt hn2⟩
    have hn_delta : 1 ≤ (δ / 4) * (n : ℝ) := by
      have hceil_nat : ⌈4 / δ⌉₊ ≤ n :=
        (Nat.le_succ _).trans ((le_max_right 2 _).trans hn_ge)
      have hceil : 4 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_nat)
      have hmul := mul_le_mul_of_nonneg_left hceil (show 0 ≤ δ / 4 by positivity)
      rwa [show δ / 4 * (4 / δ) = 1 by field_simp [hδ_pos.ne']] at hmul
    set t_c : ℝ := (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + c)
    set t_add : ℝ := (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) + (c + δ / 2))
    have ht_nn : 0 ≤ t_c := mul_nonneg (by positivity) (by linarith)
    have hfl_le : (⌊t_c⌋₊ : ℝ) ≤ t_c := Nat.floor_le ht_nn
    have hle_fl_add : t_c ≤ (⌊t_add⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one t_add
      have hdiff : t_add - t_c = (δ / 4) * (n : ℝ) := by dsimp [t_c, t_add]; ring
      linarith
    have hhi := hanti hn2 hfl_le
    have hlo := hanti hn2 hle_fl_add
    simp only [dite_eq_left hn2, Real.dist_eq] at hnc hnc_add ⊢
    rw [abs_lt] at hnc hnc_add ⊢
    exact ⟨by linarith, by linarith⟩

/-! ### 3. Unconditional Evaluations and Sharpness Witnesses on $\mathfrak{S}_2$ -/

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  rcases fin_two_eq_zero_or_one (σ 0) with h0 | h0 <;>
    rcases fin_two_eq_zero_or_one (σ 1) with h1 | h1
  · exact absurd (h1.trans h0.symm) hne
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h1.trans h0.symm) hne

private lemma swap_zero_one_fin_two_ne_one : Equiv.swap (0 : Fin 2) 1 ≠ 1 := fun h ↦ by
  have := Equiv.congr_fun h (0 : Fin 2); simp at this

private lemma univ_perm_fin_two_eq :
    (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext σ; simp [perm_fin_two_cases σ]

/-- Every entry of `randomTranspositionMatrix 2` equals `1 / 2`. -/
theorem randomTranspositionMatrix_two_apply (σ τ : Equiv.Perm (Fin 2)) :
    randomTranspositionMatrix 2 σ τ = 1 / 2 := by
  rw [randomTranspositionMatrix_apply]
  rcases perm_fin_two_cases (σ⁻¹ * τ) with h | h <;> rw [h]
  · simp
  · rw [TauCeti.randomTranspositionDist_swap (by decide : (0 : Fin 2) ≠ 1)]; norm_num

private lemma randomTranspositionMatrix_two_mul_self :
    randomTranspositionMatrix 2 * randomTranspositionMatrix 2 = randomTranspositionMatrix 2 := by
  ext σ τ
  rw [Matrix.mul_apply, univ_perm_fin_two_eq, sum_pair swap_zero_one_fin_two_ne_one.symm]
  simp only [randomTranspositionMatrix_two_apply]
  norm_num

private lemma randomTranspositionMatrix_two_pow_succ (k : ℕ) :
    randomTranspositionMatrix 2 ^ (k + 1) = randomTranspositionMatrix 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, randomTranspositionMatrix_two_mul_self]

/-- At step $t = 0$, the discrete random transposition chain on $\mathfrak{S}_2$ has separation
distance $1$. -/
theorem maxSepDist_randomTranspositions_two_zero :
    (randomTranspositionMatrix 2).maxSepDist (uniformDist (Equiv.Perm (Fin 2))) 0 = 1 := by
  rw [maxSepDist_randomTranspositionMatrix_uniformDist, Matrix.separationDistFrom_uniformDist,
    Fintype.card_perm, Fintype.card_fin]
  have hinf : univ.inf' univ_nonempty
      (fun x : Equiv.Perm (Fin 2) ↦ ((randomTranspositionMatrix 2) ^ 0) 1 x) = 0 := by
    refine le_antisymm ?_ (le_inf' _ _ fun x _ ↦ by
      rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num)
    have h0 := inf'_le (fun x : Equiv.Perm (Fin 2) ↦ ((randomTranspositionMatrix 2) ^ 0) 1 x)
      (mem_univ (Equiv.swap 0 1))
    rwa [pow_zero, Matrix.one_apply, ite_eq_right swap_zero_one_fin_two_ne_one.symm] at h0
  rw [hinf]; norm_num

/-- For every step $t \ge 1$, `randomTranspositionMatrix 2` mixes exactly (`maxSepDist = 0`). -/
theorem maxSepDist_randomTranspositions_two_of_pos {t : ℕ} (ht : 1 ≤ t) :
    (randomTranspositionMatrix 2).maxSepDist (uniformDist (Equiv.Perm (Fin 2))) t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [maxSepDist_randomTranspositionMatrix_uniformDist, Matrix.separationDistFrom_uniformDist,
    randomTranspositionMatrix_two_pow_succ, Fintype.card_perm, Fintype.card_fin]
  have hinf : univ.inf' univ_nonempty
      (fun x : Equiv.Perm (Fin 2) ↦ randomTranspositionMatrix 2 1 x) = 1 / 2 := by
    simp_rw [randomTranspositionMatrix_two_apply]
    exact le_antisymm (inf'_le _ (mem_univ 1)) (le_inf' _ _ fun _ _ ↦ le_rfl)
  rw [hinf]; norm_num

/-- Complete closed form for the discrete separation distance of random transpositions on
$\mathfrak{S}_2$: $1$ at $t = 0$ and $0$ for all $t \ge 1$. -/
theorem maxSepDist_randomTranspositions_two (t : ℕ) :
    (randomTranspositionMatrix 2).maxSepDist (uniformDist (Equiv.Perm (Fin 2))) t =
      if t = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [maxSepDist_randomTranspositions_two_zero]
  · simp [ht.ne', maxSepDist_randomTranspositions_two_of_pos ht]

/-- Strictness witness for `Matrix.maxTvDist_le_maxSepDist`: on $\mathfrak{S}_2$ at $t = 0$,
`maxTvDist = 1 / 2 < 1 = maxSepDist`. -/
theorem maxTvDist_lt_maxSepDist_randomTranspositions_two_zero :
    (randomTranspositionMatrix 2).maxTvDist (uniformDist (Equiv.Perm (Fin 2))) 0 <
      (randomTranspositionMatrix 2).maxSepDist (uniformDist (Equiv.Perm (Fin 2))) 0 := by
  rw [maxSepDist_randomTranspositions_two_zero, Matrix.maxTvDist_eq_sup']
  have htv (x : Equiv.Perm (Fin 2)) :
      tvDistVec (((randomTranspositionMatrix 2) ^ 0) x) (uniformDist (Equiv.Perm (Fin 2))) =
        1 / 2 := by
    rw [pow_zero, tvDistVec_apply, univ_perm_fin_two_eq,
      sum_pair swap_zero_one_fin_two_ne_one.symm]
    rcases perm_fin_two_cases x with rfl | rfl <;>
      norm_num [Matrix.one_apply, swap_zero_one_fin_two_ne_one, swap_zero_one_fin_two_ne_one.symm,
        uniformDist_apply, Fintype.card_perm]
  have hsup : univ.sup' univ_nonempty
      (fun x ↦ tvDistVec (((randomTranspositionMatrix 2) ^ 0) x)
        (uniformDist (Equiv.Perm (Fin 2)))) = 1 / 2 := by
    simp_rw [htv]
    exact le_antisymm (sup'_le _ _ fun _ _ ↦ le_rfl)
      (le_sup' (fun _ : Equiv.Perm (Fin 2) ↦ (1 / 2 : ℝ))
        (mem_univ (1 : Equiv.Perm (Fin 2))))
  rw [hsup]; norm_num

/-- Closed-form transition probabilities for the continuous-time random transposition semigroup on
$\mathfrak{S}_2$: $(1 + e^{-t}) / 2$ on the diagonal and $(1 - e^{-t}) / 2$ off the diagonal. -/
theorem groupActionSemigroup_randomTranspositions_two_apply (t : ℝ)
    (σ τ : Equiv.Perm (Fin 2)) :
    groupActionSemigroup (X := Equiv.Perm (Fin 2)) (TauCeti.randomTranspositionDist 2) t σ τ =
      if σ = τ then (1 + Real.exp (-t)) / 2 else (1 - Real.exp (-t)) / 2 := by
  let Q : Matrix (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) ℝ :=
    randomTranspositionMatrix 2 - 1
  have hgen : groupActionGenerator (X := Equiv.Perm (Fin 2))
      (TauCeti.randomTranspositionDist 2) = Q := groupActionGenerator_randomTranspositionDist 2
  have hQ_apply (u v : Equiv.Perm (Fin 2)) :
      (t • Q) u v = t * ((1 / 2 : ℝ) - if u = v then 1 else 0) := by
    simp only [Q, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
      randomTranspositionMatrix_two_apply]
  have hpow : ∀ (k : ℕ) (u v : Equiv.Perm (Fin 2)),
      ((t • Q) ^ k) u v =
        (-t) ^ k * ((if u = v then (1 : ℝ) else 0) - 1 / 2) +
          (if k = 0 then (1 / 2 : ℝ) else 0) := by
    intro k
    induction k with
    | zero =>
      intro u v
      simp only [pow_zero, Matrix.one_apply, ↓reduceIte]
      split_ifs <;> ring
    | succ k ih =>
      intro u v
      rw [pow_succ, Matrix.mul_apply, univ_perm_fin_two_eq,
        sum_pair swap_zero_one_fin_two_ne_one.symm, ih u 1, ih u (Equiv.swap 0 1), hQ_apply 1 v,
        hQ_apply (Equiv.swap 0 1) v, pow_succ]
      rcases perm_fin_two_cases u with rfl | rfl <;>
        rcases perm_fin_two_cases v with rfl | rfl <;>
        simp only [↓reduceIte, swap_zero_one_fin_two_ne_one, swap_zero_one_fin_two_ne_one.symm,
          Nat.add_one_ne_zero] <;>
        ring
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • Q) ^ k)
      (NormedSpace.exp (t • Q)) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  have hlhs : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) σ τ)
      (NormedSpace.exp (t • Q) σ τ) :=
    (hexp.map (matrixEvalAddMonoidHom σ τ) (continuous_apply_apply σ τ)).congr_fun fun _ ↦ rfl
  have hreal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (-t) ^ k) (Real.exp (-t)) := by
    simpa [smul_eq_mul, Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t)
  have hzero : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (if k = 0 then (1 / 2 : ℝ) else 0))
      (1 / 2) :=
    (hasSum_ite_eq (0 : ℕ) (1 / 2 : ℝ)).congr_fun fun k ↦ by split_ifs with hk <;> simp [hk]
  have hrhs : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ((t • Q) ^ k) σ τ)
      (Real.exp (-t) * ((if σ = τ then (1 : ℝ) else 0) - 1 / 2) + 1 / 2) := by
    refine ((hreal.mul_right ((if σ = τ then (1 : ℝ) else 0) - 1 / 2)).add hzero).congr_fun
      fun k ↦ ?_
    rw [hpow k σ τ]
    ring
  rw [groupActionSemigroup_def, hgen, hlhs.unique hrhs]
  split_ifs <;> ring

/-- Unconditional $n = 2$ case of `RandomTranspositionMinLikelihoodConjecture`: for every cycle
$\gamma \in \mathfrak{S}_2$ and every $t \in \mathbb{R}$, $p_t(1, \gamma) \le p_t(1, \sigma)$ for
all $\sigma \in \mathfrak{S}_2$. -/
theorem minLikelihood_randomTranspositions_two (t : ℝ) {γ : Equiv.Perm (Fin 2)}
    (hγ : γ.IsCycle) (σ : Equiv.Perm (Fin 2)) :
    groupActionSemigroup (TauCeti.randomTranspositionDist 2) t (1 : Equiv.Perm (Fin 2)) γ ≤
      groupActionSemigroup (TauCeti.randomTranspositionDist 2) t (1 : Equiv.Perm (Fin 2)) σ := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ γ := hγ.ne_one.symm
  rw [groupActionSemigroup_randomTranspositions_two_apply,
    groupActionSemigroup_randomTranspositions_two_apply, ite_eq_right hne]
  split_ifs
  · linarith [Real.exp_pos (-t)]
  · exact le_rfl

/-- Exact continuous-time separation distance for random transpositions on $\mathfrak{S}_2$:
`ctmcMaxSepDist = e^{-t}` for all $t \in \mathbb{R}$. -/
theorem ctmcMaxSepDist_randomTranspositions_two (t : ℝ) :
    (groupActionGenerator (X := Equiv.Perm (Fin 2))
      (TauCeti.randomTranspositionDist 2)).ctmcMaxSepDist
        (uniformDist (Equiv.Perm (Fin 2))) t = Real.exp (-t) := by
  rw [ctmcMaxSepDist_groupActionGenerator_uniformDist,
    Matrix.ctmcSeparationDistFrom_uniformDist, Fintype.card_perm, Fintype.card_fin]
  simp_rw [← groupActionSemigroup_def]
  have hcyc : (Equiv.swap (0 : Fin 2) 1).IsCycle :=
    Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)
  have hinf : univ.inf' univ_nonempty
      (fun x : Equiv.Perm (Fin 2) ↦
        groupActionSemigroup (TauCeti.randomTranspositionDist 2) t 1 x) =
      (1 - Real.exp (-t)) / 2 := by
    refine le_antisymm ?_ (le_inf' _ _ fun σ _ ↦ ?_)
    · have h := inf'_le
        (fun x : Equiv.Perm (Fin 2) ↦
          groupActionSemigroup (TauCeti.randomTranspositionDist 2) t 1 x)
        (mem_univ (Equiv.swap 0 1))
      rwa [groupActionSemigroup_randomTranspositions_two_apply,
        ite_eq_right swap_zero_one_fin_two_ne_one.symm] at h
    · have h := minLikelihood_randomTranspositions_two t hcyc σ
      rwa [groupActionSemigroup_randomTranspositions_two_apply,
        ite_eq_right swap_zero_one_fin_two_ne_one.symm] at h
  rw [hinf, show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  ring

end RandomTranspositions

end ProbabilityTheory

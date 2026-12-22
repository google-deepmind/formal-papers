module

public import PaperLib.Probability.MarkovChain.HarmonicHittingTime

/-!
# Matrix First-Hitting Decomposition and Cesàro Mixing Bounds

Killed transition matrices, diagonal indicator projections, Cesàro transition averages, the
exact finite-matrix first-hitting decomposition of $P^s$, the Markov tail bound in terms of
`Matrix.meanSetHittingTime`, finite probability medians, and the uniform Cesàro mixing bound
from hitting times of sets of stationary measure at least $1 / 2$, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Probability.diagIndicator`: diagonal indicator matrix $I_A \in \mathbb{R}^{S \times S}$
  of a subset $A \subseteq S$.
* `PaperLib.Probability.killedMatrix`: killed transition matrix $P_0 \in \mathbb{R}^{S \times S}$
  obtained by zeroing all rows of $P$ indexed by $A$.
* `PaperLib.Probability.cesaroMatrix`: $t$-step Cesàro average transition matrix
  $Q_t = \frac{1}{t} \sum_{s=0}^{t-1} P^s$.

## Main results

* `PaperLib.Probability.pow_eq_killed_add_sum_firstHit`: exact matrix first-hitting decomposition
  $P^s = P_0^r P^{s-r} + \sum_{k=0}^{r-1} P_0^k I_A P^{s-k}$ for $r \le s$.
* `PaperLib.Probability.sum_firstHit_row_le_one`: sub-probability bound
  $\sum_{k=0}^{r-1} \sum_{a \in S} (P_0^k I_A)(x, a) \le 1$.
* `PaperLib.Probability.killedMatrix_pow_mulVec_one_le_meanSetHittingTime_div`: Markov survival
  tail bound $(P_0^r \mathbf{1})(x) \le \mathbb{E}_x^P[H_A] / r$.
* `PaperLib.Probability.exists_prob_median`: existence of a realized median $m = f(z_0)$ with
  $\pi(\{f \le m\}) \ge 1 / 2$ and $\pi(\{f \ge m\}) \ge 1 / 2$.
* `PaperLib.Probability.abs_cesaroMatrix_event_sub_le`: uniform Cesàro mixing bound
  $|(Q_{t_0} \mathbf{1}_B)(x) - \pi(B)| \le 2(r / t_0 + H / r)$ in terms of large-set hitting
  times.

## References

* Y. Peres and P. Sousi, *Mixing times are hitting times of large sets*, J. Theor. Probab. **28**
  (2015), no. 2, 488–519.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Chapter 24.
* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open Filter Matrix ProbabilityTheory Set
open scoped BigOperators Matrix

section Definitions

/-- Diagonal indicator matrix $I_A \in \mathbb{R}^{S \times S}$ with $I_A(u, u) = 1$ for
$u \in A$ and $0$ otherwise. -/
@[expose] noncomputable def diagIndicator {S : Type*} [DecidableEq S] (A : Set S) :
    Matrix S S ℝ := by
  classical
  exact Matrix.diagonal fun u ↦ if u ∈ A then (1 : ℝ) else 0

/-- Killed transition matrix $P_0 \in \mathbb{R}^{S \times S}$ obtained from $P$ by zeroing
rows $u \in A$ and keeping rows $u \notin A$ unchanged. -/
@[expose] noncomputable def killedMatrix {S : Type*} (P : Matrix S S ℝ) (A : Set S) :
    Matrix S S ℝ := by
  classical
  exact fun u v ↦ if u ∈ A then 0 else P u v

/-- $t$-step Cesàro average matrix $Q_t = \frac{1}{t} \sum_{s=0}^{t-1} P^s$ (with $Q_0 = 0$). -/
@[expose] noncomputable def cesaroMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (t : ℕ) : Matrix S S ℝ :=
  (1 / (t : ℝ)) • ∑ s ∈ Finset.range t, P ^ s

/-- Entrywise formula for `diagIndicator`. -/
theorem diagIndicator_apply {S : Type*} [DecidableEq S] (A : Set S) (u v : S) :
    diagIndicator A u v = if u = v then A.indicator (fun _ ↦ (1 : ℝ)) u else 0 := by
  classical
  simp only [diagIndicator, Matrix.diagonal_apply, Set.indicator_apply]

/-- Diagonal entry of `diagIndicator A` at a state `u ∈ A`. -/
@[simp]
theorem diagIndicator_apply_self_mem {S : Type*} [DecidableEq S] {A : Set S} {u : S}
    (hu : u ∈ A) : diagIndicator A u u = 1 := by
  simp [diagIndicator_apply, hu]

/-- Diagonal entry of `diagIndicator A` at a state `u ∉ A`. -/
@[simp]
theorem diagIndicator_apply_self_notMem {S : Type*} [DecidableEq S] {A : Set S} {u : S}
    (hu : u ∉ A) : diagIndicator A u u = 0 := by
  simp [diagIndicator_apply, hu]

/-- Off-diagonal entry of `diagIndicator A` is zero. -/
@[simp]
theorem diagIndicator_apply_of_ne {S : Type*} [DecidableEq S] (A : Set S) {u v : S}
    (huv : u ≠ v) : diagIndicator A u v = 0 := by
  simp [diagIndicator_apply, huv]

/-- The diagonal indicator of the empty set is the zero matrix. -/
@[simp]
theorem diagIndicator_empty {S : Type*} [DecidableEq S] :
    diagIndicator (∅ : Set S) = 0 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- The diagonal indicator of `Set.univ` is the identity matrix. -/
@[simp]
theorem diagIndicator_univ {S : Type*} [DecidableEq S] :
    diagIndicator (Set.univ : Set S) = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · simp [huv]

/-- Entry of `killedMatrix P A` on a killed row `u ∈ A`. -/
@[simp]
theorem killedMatrix_apply_mem {S : Type*} (P : Matrix S S ℝ) {A : Set S} {u : S}
    (hu : u ∈ A) (v : S) : killedMatrix P A u v = 0 := by
  simp [killedMatrix, hu]

/-- Entry of `killedMatrix P A` on an active row `u ∉ A`. -/
@[simp]
theorem killedMatrix_apply_notMem {S : Type*} (P : Matrix S S ℝ) {A : Set S} {u : S}
    (hu : u ∉ A) (v : S) : killedMatrix P A u v = P u v := by
  simp [killedMatrix, hu]

/-- Killing on the empty set leaves `P` unchanged. -/
@[simp]
theorem killedMatrix_empty {S : Type*} (P : Matrix S S ℝ) :
    killedMatrix P ∅ = P := by
  ext u v
  simp

/-- Killing on `Set.univ` produces the zero matrix. -/
@[simp]
theorem killedMatrix_univ {S : Type*} (P : Matrix S S ℝ) :
    killedMatrix P Set.univ = 0 := by
  ext u v
  simp

/-- Every entry of `killedMatrix P A` is nonnegative when `P` is entrywise nonnegative. -/
theorem killedMatrix_nonneg {S : Type*} {P : Matrix S S ℝ} (hP : ∀ u v : S, 0 ≤ P u v)
    (A : Set S) (u v : S) : 0 ≤ killedMatrix P A u v := by
  by_cases hu : u ∈ A <;> simp [hu, hP u v]

/-- Every entry of `(killedMatrix P A) ^ k` is nonnegative when `P` is entrywise nonnegative. -/
theorem killedMatrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ u v : S, 0 ≤ P u v) (A : Set S) (k : ℕ) (u v : S) :
    0 ≤ ((killedMatrix P A) ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih u z) (killedMatrix_nonneg hP A z v)

/-- Entrywise evaluation of `(killedMatrix P A) ^ k * diagIndicator A`, vanishing outside `A`. -/
theorem killedMatrix_mul_diagIndicator_apply {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (A : Set S) (k : ℕ) (x a : S) :
    ((killedMatrix P A) ^ k * diagIndicator A) x a =
      A.indicator (((killedMatrix P A) ^ k) x) a := by
  rw [diagIndicator, Matrix.mul_diagonal]
  by_cases ha : a ∈ A <;> simp [ha]

/-- The $0$-step Cesàro average matrix vanishes by convention. -/
@[simp]
theorem cesaroMatrix_zero {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    cesaroMatrix P 0 = 0 := by
  simp [cesaroMatrix]

/-- The $1$-step Cesàro average matrix equals the identity matrix. -/
@[simp]
theorem cesaroMatrix_one {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) :
    cesaroMatrix P 1 = 1 := by
  simp [cesaroMatrix]

/-- Entrywise formula for `cesaroMatrix`. -/
theorem cesaroMatrix_apply {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (t : ℕ) (x y : S) :
    cesaroMatrix P t x y = (1 / (t : ℝ)) * ∑ s ∈ Finset.range t, (P ^ s) x y := by
  simp only [cesaroMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Right multiplication of `cesaroMatrix P t` against a column vector. -/
theorem cesaroMatrix_mulVec {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (t : ℕ) (v : S → ℝ) :
    cesaroMatrix P t *ᵥ v = (1 / (t : ℝ)) • ∑ s ∈ Finset.range t, (P ^ s) *ᵥ v := by
  simp only [cesaroMatrix, Matrix.smul_mulVec, Matrix.sum_mulVec]

/-- For $t \ge 1$, the Cesàro average of a row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_cesaroMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {t : ℕ} (ht : 1 ≤ t) :
    IsStochasticMatrix (cesaroMatrix P t) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [cesaroMatrix_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ ↦ (hP.pow s).nonneg x y)
  · simp_rw [cesaroMatrix_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hrow : ∀ s ∈ Finset.range t, ∑ y : S, (P ^ s) x y = 1 :=
      fun s _ ↦ (hP.pow s).row_sum x
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ht0]

end Definitions

section FirstHittingDecomposition

private lemma diagIndicator_add_compl {S : Type*} [DecidableEq S] (A : Set S) :
    diagIndicator A + diagIndicator Aᶜ = 1 := by
  ext u v
  simp only [Matrix.add_apply, Matrix.one_apply, diagIndicator_apply]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv]

private lemma diagIndicator_compl_mul_eq_killedMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (A : Set S) :
    diagIndicator Aᶜ * P = killedMatrix P A := by
  ext u v
  rw [diagIndicator, Matrix.diagonal_mul]
  by_cases hu : u ∈ A <;> simp [killedMatrix, hu]

private lemma isStochasticMatrix_mulVec_one {S : Type*} [Fintype S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) :
    M *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  ext x
  simp [Matrix.mulVec, dotProduct, hM.row_sum x]

/-- **Matrix first-hitting decomposition**: for $r \le s$,
$P^s = P_0^r P^{s-r} + \sum_{k=0}^{r-1} P_0^k I_A P^{s-k}$. -/
theorem pow_eq_killed_add_sum_firstHit {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (A : Set S) {r s : ℕ} (hrs : r ≤ s) :
    P ^ s = (killedMatrix P A) ^ r * P ^ (s - r) +
      ∑ k ∈ Finset.range r, (killedMatrix P A) ^ k * diagIndicator A * P ^ (s - k) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hrs' : r ≤ s := Nat.le_of_succ_le hrs
    have hstep : s - r = (s - (r + 1)) + 1 := by omega
    have hsplit :
        (killedMatrix P A) ^ r * P ^ (s - r) =
          (killedMatrix P A) ^ (r + 1) * P ^ (s - (r + 1)) +
            (killedMatrix P A) ^ r * diagIndicator A * P ^ (s - r) := by
      calc (killedMatrix P A) ^ r * P ^ (s - r)
          = (killedMatrix P A) ^ r * ((diagIndicator A + diagIndicator Aᶜ) * P ^ (s - r)) := by
              rw [diagIndicator_add_compl A, Matrix.one_mul]
        _ = (killedMatrix P A) ^ r * (diagIndicator A * P ^ (s - r)) +
              (killedMatrix P A) ^ r * (diagIndicator Aᶜ * P ^ (s - r)) := by
              rw [Matrix.add_mul, Matrix.mul_add]
        _ = (killedMatrix P A) ^ r * (diagIndicator A * P ^ (s - r)) +
              (killedMatrix P A) ^ r * (diagIndicator Aᶜ * (P * P ^ (s - (r + 1)))) := by
              rw [hstep, pow_succ']
        _ = (killedMatrix P A) ^ r * diagIndicator A * P ^ (s - r) +
              ((killedMatrix P A) ^ r * (diagIndicator Aᶜ * P)) * P ^ (s - (r + 1)) := by
              simp only [Matrix.mul_assoc]
        _ = (killedMatrix P A) ^ r * diagIndicator A * P ^ (s - r) +
              (killedMatrix P A) ^ (r + 1) * P ^ (s - (r + 1)) := by
              rw [diagIndicator_compl_mul_eq_killedMatrix, ← pow_succ]
        _ = (killedMatrix P A) ^ (r + 1) * P ^ (s - (r + 1)) +
              (killedMatrix P A) ^ r * diagIndicator A * P ^ (s - r) := by
              abel
    rw [ih hrs', hsplit, Finset.sum_range_succ]
    abel

/-- Total first-hitting mass over the first $r$ steps starting from $x \in S$ is at most $1$. -/
theorem sum_firstHit_row_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (A : Set S) (r : ℕ) (x : S) :
    ∑ k ∈ Finset.range r, ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a ≤ 1 := by
  have hdecomp := pow_eq_killed_add_sum_firstHit P A (le_refl r)
  have hmulVec := congrFun (congrArg (· *ᵥ (fun _ : S ↦ (1 : ℝ))) hdecomp) x
  have hlhs : ((P ^ r) *ᵥ (fun _ ↦ (1 : ℝ))) x = 1 := by
    rw [isStochasticMatrix_mulVec_one (hP.pow r)]
  have htail :
      (((killedMatrix P A) ^ r * P ^ (r - r)) *ᵥ (fun _ ↦ (1 : ℝ))) x =
        (((killedMatrix P A) ^ r) *ᵥ (fun _ ↦ (1 : ℝ))) x := by
    simp
  have hsum :
      ((∑ k ∈ Finset.range r,
          (killedMatrix P A) ^ k * diagIndicator A * P ^ (r - k)) *ᵥ (fun _ ↦ (1 : ℝ))) x =
        ∑ k ∈ Finset.range r, ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a := by
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, isStochasticMatrix_mulVec_one (hP.pow (r - k))]
    simp [Matrix.mulVec, dotProduct]
  rw [hlhs, Matrix.add_mulVec, Pi.add_apply, htail, hsum] at hmulVec
  have htail_nonneg : 0 ≤ (((killedMatrix P A) ^ r) *ᵥ (fun _ ↦ (1 : ℝ))) x := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun y _ ↦ killedMatrix_pow_nonneg hP.nonneg A r x y
  linarith

private lemma diagIndicator_compl_mulVec_one_apply {S : Type*} [DecidableEq S] [Fintype S]
    (A : Set S) (z : S) :
    (diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ))) z = Aᶜ.indicator (fun _ ↦ (1 : ℝ)) z := by
  rw [diagIndicator, Matrix.mulVec_diagonal]
  by_cases hz : z ∈ A <;> simp [hz]

private lemma killedMatrix_mulVec_one_eq_diagIndicator_compl {S : Type*} [Fintype S]
    [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (A : Set S) :
    killedMatrix P A *ᵥ (fun _ ↦ (1 : ℝ)) = diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ)) := by
  ext z
  rw [diagIndicator_compl_mulVec_one_apply]
  simp only [Matrix.mulVec, dotProduct, mul_one]
  by_cases hz : z ∈ A
  · have hrow : ∑ y : S, killedMatrix P A z y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [killedMatrix, hz]
    rw [hrow, Set.indicator_of_notMem (by simp [hz])]
  · have hrow : ∑ y : S, killedMatrix P A z y = 1 := by
      calc ∑ y : S, killedMatrix P A z y
          = ∑ y : S, P z y := Finset.sum_congr rfl fun y _ ↦ by simp [killedMatrix, hz]
        _ = 1 := hP.row_sum z
    rw [hrow, Set.indicator_of_mem (by simp [hz])]

private lemma harmonic_eq_diagIndicator_compl_add_killed_mulVec {S : Type*} [Fintype S]
    [DecidableEq S] (P : Matrix S S ℝ) (A : Set S) {h : S → ℝ}
    (hh : P.IsHarmonicHittingTime A h) :
    h = diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ)) + killedMatrix P A *ᵥ h := by
  ext z
  rw [Pi.add_apply, diagIndicator_compl_mulVec_one_apply]
  simp only [Matrix.mulVec, dotProduct]
  by_cases hz : z ∈ A
  · have hzero : ∑ y : S, killedMatrix P A z y * h y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp [killedMatrix, hz]
    rw [hh.1 z hz, hzero, Set.indicator_of_notMem (by simp [hz]), zero_add]
  · have hsum : ∑ y : S, killedMatrix P A z y * h y = ∑ y : S, P z y * h y :=
      Finset.sum_congr rfl fun y _ ↦ by simp [killedMatrix, hz]
    rw [hh.2 z hz, hsum, Set.indicator_of_mem (by simp [hz])]

private lemma harmonic_iter {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (A : Set S) {h : S → ℝ} (hh : P.IsHarmonicHittingTime A h) (r : ℕ) :
    h = (∑ k ∈ Finset.range r,
        (killedMatrix P A) ^ k *ᵥ (diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ)))) +
      (killedMatrix P A) ^ r *ᵥ h := by
  let v : S → ℝ := diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ))
  have hstep : h = v + killedMatrix P A *ᵥ h :=
    harmonic_eq_diagIndicator_compl_add_killed_mulVec P A hh
  induction r with
  | zero => simp
  | succ r ih =>
    calc h = (∑ k ∈ Finset.range r, (killedMatrix P A) ^ k *ᵥ v) +
            (killedMatrix P A) ^ r *ᵥ (v + killedMatrix P A *ᵥ h) := by
            conv_lhs => rw [ih, hstep]
      _ = (∑ k ∈ Finset.range r, (killedMatrix P A) ^ k *ᵥ v) +
            (killedMatrix P A) ^ r *ᵥ v +
            ((killedMatrix P A) ^ r * killedMatrix P A) *ᵥ h := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec h, add_assoc]
      _ = (∑ k ∈ Finset.range (r + 1), (killedMatrix P A) ^ k *ᵥ v) +
            (killedMatrix P A) ^ (r + 1) *ᵥ h := by
            rw [Finset.sum_range_succ, pow_succ]

/-- **Markov tail bound for hitting times**: for an irreducible row-stochastic matrix $P$,
nonempty $A \subseteq S$, $r \ge 1$, and $x \in S$,
$(P_0^r \mathbf{1})(x) \le \mathbb{E}_x^P[H_A] / r$. -/
theorem killedMatrix_pow_mulVec_one_le_meanSetHittingTime_div {S : Type*} [Fintype S]
    [DecidableEq S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} (hA : A.Nonempty) {r : ℕ} (hr : 1 ≤ r) (x : S) :
    (((killedMatrix P A) ^ r) *ᵥ (fun _ ↦ (1 : ℝ))) x ≤
      (P.meanSetHittingTime hP A x).toReal / (r : ℝ) := by
  let h : S → ℝ := fun z ↦ (P.meanSetHittingTime hP A z).toReal
  have hh : P.IsHarmonicHittingTime A h :=
    hIrr.isHarmonicHittingTime_toReal_meanSetHittingTime hP hA
  have hh_nonneg : ∀ z : S, 0 ≤ h z := nonneg_of_isHarmonicHittingTime hP hh
  let v : S → ℝ := diagIndicator Aᶜ *ᵥ (fun _ ↦ (1 : ℝ))
  have hv_apply (z : S) : v z = Aᶜ.indicator (fun _ ↦ (1 : ℝ)) z :=
    diagIndicator_compl_mulVec_one_apply A z
  have hv_le_one : ∀ y : S, v y ≤ 1 := fun y ↦ by
    rw [hv_apply]
    by_cases hy : y ∈ Aᶜ <;> simp [hy]
  have hv_step : ∀ z : S, (killedMatrix P A *ᵥ v) z ≤ v z := by
    intro z
    rw [hv_apply z]
    change ∑ y : S, killedMatrix P A z y * v y ≤ Aᶜ.indicator (fun _ ↦ (1 : ℝ)) z
    by_cases hz : z ∈ A
    · have hzero : ∑ y : S, killedMatrix P A z y * v y = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [killedMatrix, hz]
      rw [hzero, Set.indicator_of_notMem (by simp [hz])]
    · have hle : ∑ y : S, killedMatrix P A z y * v y ≤ ∑ y : S, P z y * 1 := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        simp only [killedMatrix, hz, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hv_le_one y) (hP.nonneg z y)
      rw [Set.indicator_of_mem (by simp [hz])]
      simpa [hP.row_sum z] using hle
  have hanti : Antitone (fun k : ℕ ↦ ((killedMatrix P A) ^ k *ᵥ v) x) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    change ∑ y : S, ((killedMatrix P A) ^ k) x y * (killedMatrix P A *ᵥ v) y ≤
      ∑ y : S, ((killedMatrix P A) ^ k) x y * v y
    exact Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (hv_step y) (killedMatrix_pow_nonneg hP.nonneg A k x y)
  have htail_eq :
      ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x =
        ((killedMatrix P A) ^ (r - 1) *ᵥ v) x := by
    have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    conv_lhs => rw [hr1, pow_succ, ← Matrix.mulVec_mulVec,
      killedMatrix_mulVec_one_eq_diagIndicator_compl hP A]
  have hsum_le : ∑ k ∈ Finset.range r, ((killedMatrix P A) ^ k *ᵥ v) x ≤ h x := by
    have hiter := congrFun (harmonic_iter P A hh r) x
    rw [Pi.add_apply, Finset.sum_apply] at hiter
    have hrem_nonneg : 0 ≤ ((killedMatrix P A) ^ r *ᵥ h) x := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun y _ ↦
        mul_nonneg (killedMatrix_pow_nonneg hP.nonneg A r x y) (hh_nonneg y)
    linarith
  have hterm_ge : ∀ k ∈ Finset.range r,
      ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x ≤ ((killedMatrix P A) ^ k *ᵥ v) x := by
    intro k hk
    rw [htail_eq]
    exact hanti (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
  have hr_mul :
      (r : ℝ) * ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x ≤ h x := by
    calc (r : ℝ) * ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x
        = ∑ _k ∈ Finset.range r, ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range r, ((killedMatrix P A) ^ k *ᵥ v) x := Finset.sum_le_sum hterm_ge
      _ ≤ h x := hsum_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (le_div_iff₀ hr_pos).mpr (by linarith)

end FirstHittingDecomposition

section ProbabilityMedian

/-- **Existence of a finite probability median**: for any finite probability distribution $\pi$
and function $f : S \to \mathbb{R}$, there exists an achieved value $m = f(z_0)$ such that both
$\pi(\{f \le m\}) \ge 1 / 2$ and $\pi(\{f \ge m\}) \ge 1 / 2$. -/
theorem exists_prob_median {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    ∃ m : ℝ, (∃ z₀ : S, m = f z₀) ∧
      (1 / 2 : ℝ) ≤ ∑ z : S, ({z : S | f z ≤ m}).indicator π z ∧
      (1 / 2 : ℝ) ≤ ∑ z : S, ({z : S | m ≤ f z}).indicator π z := by
  classical
  have : Nonempty S := hπ.nonempty
  let V : Finset ℝ := Finset.univ.image f
  have hV : V.Nonempty := Finset.univ_nonempty.image f
  let U : Finset ℝ := V.filter fun c ↦
    (1 / 2 : ℝ) ≤ ∑ z : S, ({z : S | f z ≤ c}).indicator π z
  have hU : U.Nonempty := by
    let cMax : ℝ := V.max' hV
    refine ⟨cMax, Finset.mem_filter.mpr ⟨Finset.max'_mem V hV, ?_⟩⟩
    have hle : ∀ z : S, f z ≤ cMax := fun z ↦
      Finset.le_max' V (f z) (Finset.mem_image_of_mem f (Finset.mem_univ z))
    have hsum : ∑ z : S, ({z : S | f z ≤ cMax}).indicator π z = 1 := by
      calc ∑ z : S, ({z : S | f z ≤ cMax}).indicator π z
          = ∑ z : S, π z := Finset.sum_congr rfl fun z _ ↦
              Set.indicator_of_mem (hle z) π
        _ = 1 := hπ.sum_eq_one
    linarith
  let m : ℝ := U.min' hU
  have hmU : m ∈ U := Finset.min'_mem U hU
  have hmV : m ∈ V := (Finset.mem_filter.mp hmU).1
  have hm_le : (1 / 2 : ℝ) ≤ ∑ z : S, ({z : S | f z ≤ m}).indicator π z :=
    (Finset.mem_filter.mp hmU).2
  obtain ⟨z₀, _, hz₀⟩ := Finset.mem_image.mp hmV
  let L : Finset S := Finset.univ.filter fun z ↦ f z < m
  have hlt_lt : ∑ z : S, ({z : S | f z < m}).indicator π z < 1 / 2 := by
    by_cases hL : L.Nonempty
    · let c' : ℝ := (L.image f).max' (hL.image f)
      have hc'L : c' ∈ L.image f := Finset.max'_mem (L.image f) (hL.image f)
      obtain ⟨z₁, hz₁L, hz₁eq⟩ := Finset.mem_image.mp hc'L
      have hc'V : c' ∈ V :=
        hz₁eq ▸ Finset.mem_image_of_mem f (Finset.mem_univ z₁)
      have hc'_lt : c' < m := hz₁eq ▸ (Finset.mem_filter.mp hz₁L).2
      have hc'_notU : c' ∉ U := fun hc'U ↦
        (not_le_of_gt hc'_lt) (Finset.min'_le U c' hc'U)
      have hc'_sum : ∑ z : S, ({z : S | f z ≤ c'}).indicator π z < 1 / 2 := by
        by_contra hge
        exact hc'_notU (Finset.mem_filter.mpr ⟨hc'V, not_lt.mp hge⟩)
      have hset : {z : S | f z < m} = {z : S | f z ≤ c'} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hz
          exact Finset.le_max' (L.image f) (f z)
            (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩))
        · intro hz
          exact lt_of_le_of_lt hz hc'_lt
      rwa [hset]
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have hempty : ∀ z : S, ¬ (f z < m) := fun z hz ↦ by
        have hmem : z ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
        simp [hL] at hmem
      have hzero : ∑ z : S, ({z : S | f z < m}).indicator π z = 0 :=
        Finset.sum_eq_zero fun z _ ↦ Set.indicator_of_notMem (hempty z) π
      linarith
  have hpart :
      ∑ z : S, ({z : S | f z < m}).indicator π z +
        ∑ z : S, ({z : S | m ≤ f z}).indicator π z = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ z : S, (({z : S | f z < m}).indicator π z + ({z : S | m ≤ f z}).indicator π z)
        = ∑ z : S, π z := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rcases lt_or_ge (f z) m with hlt | hge
            · rw [Set.indicator_of_mem hlt, Set.indicator_of_notMem (not_le_of_gt hlt), add_zero]
            · rw [Set.indicator_of_notMem (not_lt_of_ge hge), Set.indicator_of_mem hge, zero_add]
      _ = 1 := hπ.sum_eq_one
  exact ⟨m, ⟨z₀, hz₀.symm⟩, hm_le, by linarith⟩

end ProbabilityMedian

section CesaroMixingBound

private lemma pow_mulVec_indicator_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s : ℕ) (B : Set S) (z : S) :
    0 ≤ ((P ^ s) *ᵥ B.indicator (fun _ ↦ (1 : ℝ))) z := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ((hP.pow s).nonneg z y) ?_
  by_cases hy : y ∈ B <;> simp [hy]

private lemma pow_mulVec_indicator_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s : ℕ) (B : Set S) (z : S) :
    ((P ^ s) *ᵥ B.indicator (fun _ ↦ (1 : ℝ))) z ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ y : S, (P ^ s) z y * B.indicator (fun _ ↦ (1 : ℝ)) y
      ≤ ∑ y : S, (P ^ s) z y * 1 := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ((hP.pow s).nonneg z y)
        by_cases hy : y ∈ B <;> simp [hy]
    _ = 1 := by simp [(hP.pow s).row_sum z]

private lemma cesaro_indicator_le_of_median_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : S → ℝ} {H : ℝ} (hH_nonneg : 0 ≤ H)
    (hH : ∀ (x : S) (A : Set S),
      (1 / 2 : ℝ) ≤ ∑ y : S, A.indicator π y → (P.meanSetHittingTime hP A x).toReal ≤ H)
    {r t₀ : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t₀) (B : Set S) {m : ℝ} (hm_nonneg : 0 ≤ m)
    (hA_mass : (1 / 2 : ℝ) ≤
      ∑ z : S, ({z : S | (cesaroMatrix P t₀ *ᵥ B.indicator (fun _ ↦ (1 : ℝ))) z ≤ m}).indicator
        π z)
    (x : S) :
    (cesaroMatrix P t₀ *ᵥ B.indicator (fun _ ↦ (1 : ℝ))) x ≤
      m + ((r : ℝ) / (t₀ : ℝ) + H / (r : ℝ)) := by
  let v : S → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let f : S → ℝ := cesaroMatrix P t₀ *ᵥ v
  let A : Set S := {z : S | f z ≤ m}
  have hA : A.Nonempty := by
    by_contra hA_empty
    rw [Set.not_nonempty_iff_eq_empty] at hA_empty
    have hzero : ∑ z : S, A.indicator π z = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ Set.indicator_of_notMem ?_ π
      simp [hA_empty]
    linarith
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₀_ne : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_div_nonneg : 0 ≤ H / (r : ℝ) := div_nonneg hH_nonneg hr_pos.le
  have hsplit :
      ∑ s ∈ Finset.range t₀, ((P ^ s) *ᵥ v) x =
        ∑ s ∈ Finset.range r, ((P ^ s) *ᵥ v) x +
          ∑ s ∈ Finset.Ico r t₀, ((P ^ s) *ᵥ v) x := by
    have h := (Finset.sum_range_add_sum_Ico (fun s ↦ ((P ^ s) *ᵥ v) x) hrt).symm
    exact h
  have hhead : ∑ s ∈ Finset.range r, ((P ^ s) *ᵥ v) x ≤ (r : ℝ) := by
    calc ∑ s ∈ Finset.range r, ((P ^ s) *ᵥ v) x
        ≤ ∑ _s ∈ Finset.range r, (1 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ pow_mulVec_indicator_le_one hP s B x
      _ = (r : ℝ) := by simp
  have hIco_decomp (s : ℕ) (hs : s ∈ Finset.Ico r t₀) :
      ((P ^ s) *ᵥ v) x =
        ((killedMatrix P A) ^ r *ᵥ ((P ^ (s - r)) *ᵥ v)) x +
          ∑ k ∈ Finset.range r,
            ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a * ((P ^ (s - k)) *ᵥ v) a := by
    have hrs : r ≤ s := (Finset.mem_Ico.mp hs).1
    have hpow := congrFun (congrArg (· *ᵥ v) (pow_eq_killed_add_sum_firstHit P A hrs)) x
    rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
      Finset.sum_apply] at hpow
    rw [hpow]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have htail_term (s : ℕ) (hs : s ∈ Finset.Ico r t₀) :
      ((killedMatrix P A) ^ r *ᵥ ((P ^ (s - r)) *ᵥ v)) x ≤ H / (r : ℝ) := by
    have h1 :
        ((killedMatrix P A) ^ r *ᵥ ((P ^ (s - r)) *ᵥ v)) x ≤
          ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x := by
      change ∑ y : S, ((killedMatrix P A) ^ r) x y * ((P ^ (s - r)) *ᵥ v) y ≤
        ∑ y : S, ((killedMatrix P A) ^ r) x y * 1
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hy : ((P ^ (s - r)) *ᵥ v) y ≤ 1 := pow_mulVec_indicator_le_one hP (s - r) B y
      exact mul_le_mul_of_nonneg_left hy (killedMatrix_pow_nonneg hP.nonneg A r x y)
    have h2 :
        ((killedMatrix P A) ^ r *ᵥ (fun _ ↦ (1 : ℝ))) x ≤
          (P.meanSetHittingTime hP A x).toReal / (r : ℝ) :=
      killedMatrix_pow_mulVec_one_le_meanSetHittingTime_div hP hIrr hA hr x
    have h3 : (P.meanSetHittingTime hP A x).toReal / (r : ℝ) ≤ H / (r : ℝ) :=
      div_le_div_of_nonneg_right (hH x A hA_mass) hr_pos.le
    exact h1.trans (h2.trans h3)
  have htail_sum :
      ∑ s ∈ Finset.Ico r t₀, ((killedMatrix P A) ^ r *ᵥ ((P ^ (s - r)) *ᵥ v)) x ≤
        (t₀ : ℝ) * (H / (r : ℝ)) := by
    calc ∑ s ∈ Finset.Ico r t₀, ((killedMatrix P A) ^ r *ᵥ ((P ^ (s - r)) *ᵥ v)) x
        ≤ ∑ _s ∈ Finset.Ico r t₀, (H / (r : ℝ)) := Finset.sum_le_sum htail_term
      _ = ((t₀ - r : ℕ) : ℝ) * (H / (r : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (t₀ : ℝ) * (H / (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hH_div_nonneg
          exact Nat.cast_le.mpr (Nat.sub_le t₀ r)
  have hhit_inner (k : ℕ) (hk : k ∈ Finset.range r) (a : S) (ha : a ∈ A) :
      ∑ s ∈ Finset.Ico r t₀, ((P ^ (s - k)) *ᵥ v) a ≤ (t₀ : ℝ) * m := by
    have hk_lt : k < r := Finset.mem_range.mp hk
    have hinj : Set.InjOn (fun s ↦ s - k) (Finset.Ico r t₀ : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hs₁_ge : k ≤ s₁ := le_trans hk_lt.le (Finset.mem_Ico.mp (Finset.mem_coe.mp hs₁)).1
      have hs₂_ge : k ≤ s₂ := le_trans hk_lt.le (Finset.mem_Ico.mp (Finset.mem_coe.mp hs₂)).1
      dsimp only at heq
      omega
    have hsub : (Finset.Ico r t₀).image (fun s ↦ s - k) ⊆ Finset.range t₀ := by
      intro u hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      have hs_lt : s < t₀ := (Finset.mem_Ico.mp hs).2
      exact Finset.mem_range.mpr (by omega)
    have hf_eq : ∑ u ∈ Finset.range t₀, ((P ^ u) *ᵥ v) a = (t₀ : ℝ) * f a := by
      have hfa : f a = (1 / (t₀ : ℝ)) * ∑ u ∈ Finset.range t₀, ((P ^ u) *ᵥ v) a := by
        simp [f, cesaroMatrix_mulVec]
      field_simp [ht₀_ne] at hfa ⊢
      linarith
    calc ∑ s ∈ Finset.Ico r t₀, ((P ^ (s - k)) *ᵥ v) a
        = ∑ u ∈ (Finset.Ico r t₀).image (fun s ↦ s - k), ((P ^ u) *ᵥ v) a := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ u ∈ Finset.range t₀, ((P ^ u) *ᵥ v) a :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
              pow_mulVec_indicator_nonneg hP u B a
      _ = (t₀ : ℝ) * f a := hf_eq
      _ ≤ (t₀ : ℝ) * m := mul_le_mul_of_nonneg_left ha ht₀_pos.le
  have hhit_sum :
      ∑ s ∈ Finset.Ico r t₀,
          ∑ k ∈ Finset.range r,
            ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a * ((P ^ (s - k)) *ᵥ v) a ≤
        (t₀ : ℝ) * m := by
    have hcomm :
        ∑ s ∈ Finset.Ico r t₀,
            ∑ k ∈ Finset.range r,
              ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a * ((P ^ (s - k)) *ᵥ v) a =
          ∑ k ∈ Finset.range r, ∑ a : S,
            ((killedMatrix P A) ^ k * diagIndicator A) x a *
              ∑ s ∈ Finset.Ico r t₀, ((P ^ (s - k)) *ᵥ v) a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hcomm]
    calc ∑ k ∈ Finset.range r, ∑ a : S,
            ((killedMatrix P A) ^ k * diagIndicator A) x a *
              ∑ s ∈ Finset.Ico r t₀, ((P ^ (s - k)) *ᵥ v) a
        ≤ ∑ k ∈ Finset.range r, ∑ a : S,
            ((killedMatrix P A) ^ k * diagIndicator A) x a * ((t₀ : ℝ) * m) := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun a _ ↦ ?_
          rw [killedMatrix_mul_diagIndicator_apply]
          by_cases ha : a ∈ A
          · rw [Set.indicator_of_mem ha]
            exact mul_le_mul_of_nonneg_left (hhit_inner k hk a ha)
              (killedMatrix_pow_nonneg hP.nonneg A k x a)
          · simp [ha]
      _ = (∑ k ∈ Finset.range r, ∑ a : S, ((killedMatrix P A) ^ k * diagIndicator A) x a) *
            ((t₀ : ℝ) * m) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ 1 * ((t₀ : ℝ) * m) := by
          exact mul_le_mul_of_nonneg_right (sum_firstHit_row_le_one hP A r x)
            (mul_nonneg ht₀_pos.le hm_nonneg)
      _ = (t₀ : ℝ) * m := one_mul _
  have hIco_sum :
      ∑ s ∈ Finset.Ico r t₀, ((P ^ s) *ᵥ v) x ≤ (t₀ : ℝ) * (H / (r : ℝ)) + (t₀ : ℝ) * m := by
    rw [Finset.sum_congr rfl hIco_decomp, Finset.sum_add_distrib]
    exact add_le_add htail_sum hhit_sum
  have htot :
      ∑ s ∈ Finset.range t₀, ((P ^ s) *ᵥ v) x ≤
        (r : ℝ) + (t₀ : ℝ) * (H / (r : ℝ)) + (t₀ : ℝ) * m := by
    rw [hsplit]
    linarith
  have hfx : f x = (1 / (t₀ : ℝ)) * ∑ s ∈ Finset.range t₀, ((P ^ s) *ᵥ v) x := by
    simp [f, cesaroMatrix_mulVec]
  calc f x = (1 / (t₀ : ℝ)) * ∑ s ∈ Finset.range t₀, ((P ^ s) *ᵥ v) x := hfx
    _ ≤ (1 / (t₀ : ℝ)) * ((r : ℝ) + (t₀ : ℝ) * (H / (r : ℝ)) + (t₀ : ℝ) * m) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = m + ((r : ℝ) / (t₀ : ℝ) + H / (r : ℝ)) := by
        field_simp [ht₀_ne]
        ring

/-- **Uniform Cesàro mixing from large-set hitting times**: if $P$ is row-stochastic and
irreducible on a finite state space $S$ with stationary probability distribution $\pi$, and every
set $A \subseteq S$ with $\pi(A) \ge 1 / 2$ satisfies $\mathbb{E}_x^P[H_A] \le H$ for all $x$,
then for all $1 \le r \le t_0$, every $B \subseteq S$, and every $x \in S$,
$|(Q_{t_0} \mathbf{1}_B)(x) - \pi(B)| \le 2(r / t_0 + H / r)$. -/
theorem abs_cesaroMatrix_event_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : S → ℝ} (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {H : ℝ} (hH_nonneg : 0 ≤ H)
    (hH : ∀ (x : S) (A : Set S),
      (1 / 2 : ℝ) ≤ ∑ y : S, A.indicator π y → (P.meanSetHittingTime hP A x).toReal ≤ H)
    {r t₀ : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t₀) (B : Set S) (x : S) :
    |(∑ y : S, cesaroMatrix P t₀ x y * B.indicator (fun _ ↦ (1 : ℝ)) y) -
        ∑ y : S, B.indicator π y| ≤
      2 * ((r : ℝ) / (t₀ : ℝ) + H / (r : ℝ)) := by
  let v : S → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let f : S → ℝ := cesaroMatrix P t₀ *ᵥ v
  obtain ⟨m, ⟨z₀, hz₀⟩, hm_le, hm_ge⟩ := exists_prob_median hπ f
  have hQ : IsStochasticMatrix (cesaroMatrix P t₀) :=
    isStochasticMatrix_cesaroMatrix hP (hr.trans hrt)
  have hf_bounds : ∀ z : S, 0 ≤ f z ∧ f z ≤ 1 := by
    intro z
    refine ⟨?_, ?_⟩
    · simp only [f, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun y _ ↦ mul_nonneg (hQ.nonneg z y) ?_
      by_cases hy : y ∈ B <;> simp [v, hy]
    · simp only [f, Matrix.mulVec, dotProduct]
      calc ∑ y : S, cesaroMatrix P t₀ z y * v y
          ≤ ∑ y : S, cesaroMatrix P t₀ z y * 1 := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hQ.nonneg z y)
            by_cases hy : y ∈ B <;> simp [v, hy]
        _ = 1 := by simp [hQ.row_sum z]
  have hm_nonneg : 0 ≤ m := hz₀ ▸ (hf_bounds z₀).1
  have hm_le_one : m ≤ 1 := hz₀ ▸ (hf_bounds z₀).2
  set η : ℝ := (r : ℝ) / (t₀ : ℝ) + H / (r : ℝ)
  have hf_ub : ∀ z : S, f z ≤ m + η := fun z ↦
    cesaro_indicator_le_of_median_le hP hIrr hH_nonneg hH hr hrt B hm_nonneg hm_le z
  have hv_compl : Bᶜ.indicator (fun _ ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) - v := by
    ext y
    by_cases hy : y ∈ B <;> simp [v, hy]
  have hf_compl : ∀ z : S, (cesaroMatrix P t₀ *ᵥ Bᶜ.indicator (fun _ ↦ (1 : ℝ))) z = 1 - f z := by
    intro z
    rw [hv_compl, Matrix.mulVec_sub, Pi.sub_apply, isStochasticMatrix_mulVec_one hQ]
  have hA_compl_set :
      {z : S | (cesaroMatrix P t₀ *ᵥ Bᶜ.indicator (fun _ ↦ (1 : ℝ))) z ≤ 1 - m} =
        {z : S | m ≤ f z} := by
    ext z
    simp only [Set.mem_ofPred_eq, hf_compl z]
    constructor <;> intro h <;> linarith
  have hf_lb : ∀ z : S, m - η ≤ f z := by
    intro z
    have hcomp_ub :=
      cesaro_indicator_le_of_median_le hP hIrr hH_nonneg hH hr hrt Bᶜ (sub_nonneg.mpr hm_le_one)
        (hA_compl_set.symm ▸ hm_ge) z
    rw [hf_compl z] at hcomp_ub
    linarith
  have hpi_B : ∑ z : S, π z * f z = ∑ y : S, B.indicator π y := by
    have ht₀_ne : (t₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstat_pow (s : ℕ) : ∑ z : S, π z * ((P ^ s) *ᵥ v) z = ∑ y : S, B.indicator π y := by
      have hdot : π ⬝ᵥ ((P ^ s) *ᵥ v) = (π ᵥ* P ^ s) ⬝ᵥ v :=
        Matrix.dotProduct_mulVec π (P ^ s) v
      rw [(isStationaryMeasure_iff (P ^ s) π).mp (hstat.pow s)] at hdot
      calc ∑ z : S, π z * ((P ^ s) *ᵥ v) z = π ⬝ᵥ ((P ^ s) *ᵥ v) := rfl
        _ = π ⬝ᵥ v := hdot
        _ = ∑ y : S, B.indicator π y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : y ∈ B <;> simp [v, hy]
    calc ∑ z : S, π z * f z
        = ∑ z : S, π z * ((1 / (t₀ : ℝ)) * ∑ s ∈ Finset.range t₀, ((P ^ s) *ᵥ v) z) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            simp [f, cesaroMatrix_mulVec]
      _ = (1 / (t₀ : ℝ)) * ∑ s ∈ Finset.range t₀, ∑ z : S, π z * ((P ^ s) *ᵥ v) z := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            refine Finset.sum_congr rfl fun z _ ↦ by ring
      _ = (1 / (t₀ : ℝ)) * ∑ _s ∈ Finset.range t₀, ∑ y : S, B.indicator π y := by
            refine congrArg ((1 / (t₀ : ℝ)) * ·) (Finset.sum_congr rfl fun s _ ↦ hstat_pow s)
      _ = ∑ y : S, B.indicator π y := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ht₀_ne]
  have hpi_ub : ∑ y : S, B.indicator π y ≤ m + η := by
    rw [← hpi_B]
    calc ∑ z : S, π z * f z
        ≤ ∑ z : S, π z * (m + η) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hf_ub z) (hπ.nonneg z)
      _ = (∑ z : S, π z) * (m + η) := (Finset.sum_mul _ _ _).symm
      _ = m + η := by rw [hπ.sum_eq_one, one_mul]
  have hpi_lb : m - η ≤ ∑ y : S, B.indicator π y := by
    rw [← hpi_B]
    calc m - η = (∑ z : S, π z) * (m - η) := by rw [hπ.sum_eq_one, one_mul]
      _ = ∑ z : S, π z * (m - η) := Finset.sum_mul _ _ _
      _ ≤ ∑ z : S, π z * f z :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hf_lb z) (hπ.nonneg z)
  have hfx_eq : f x = ∑ y : S, cesaroMatrix P t₀ x y * B.indicator (fun _ ↦ (1 : ℝ)) y := rfl
  rw [← hfx_eq, abs_le]
  exact ⟨by linarith [hf_lb x], by linarith [hf_ub x]⟩

end CesaroMixingBound

end PaperLib.Probability

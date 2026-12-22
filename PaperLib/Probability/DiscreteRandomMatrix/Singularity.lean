module

public import PaperLib.Probability.DiscreteRandomMatrix.Basic

import PaperLib.Probability.RandomMatrix.Discrete.QuantileMixture
import PaperLib.Probability.RandomMatrix.Discrete.SubspaceReplacement

/-!
# Bourgain--Vu--Wood Exponential Singularity Bound for Discrete Random Matrices

Unconditional formalization from standard Lean axioms and sharpness theory for the
Bourgain--Vu--Wood exponential singularity theorem (Bourgain--Vu--Wood 2010, *J. Funct. Anal.*
258, 559--603, Theorem 1.4 / Corollary 3.3). Under uniform point-mass anti-concentration
$|\xi_{i,j}|_\infty \le p_0 < 1$ and mutual independence of the $n^2$ entries, the singularity
probability $\mathbb{P}(\det M_n = 0)$ decays exponentially in $n$ without any moment, centering,
or identical-distribution assumption.

## Main declarations

- `ProbabilityTheory.bourgain_vu_wood_singularity_bound`: theorem stating that for every
  $p_0 \in (0, 1)$ there exist $\delta \in (0, 1)$ and $n_0 \ge 1$ such that
  $\mathbb{P}(\det M = 0) \le \delta^n$ for all $n \ge n_0$, all $p \le p_0$, and all random
  matrices satisfying `IsIndepBoundedMatrix P M p`.
- `ProbabilityTheory.bourgain_vu_wood_singularity_bound_half`,
  `ProbabilityTheory.bourgain_vu_wood_submatrix_singularity_bound`,
  `ProbabilityTheory.bourgain_vu_wood_iid_singularity_bound`: specializations to $p_0 = 1/2$,
  $k \times k$ submatrices ($n_0 \le k \le n$), and identically distributed ensembles with
  `maxPointMass μ < 1`.
- `ProbabilityTheory.measureReal_det_iidMatrixVar_dirac_zero_eq_one`,
  `ProbabilityTheory.not_exists_singularity_decay_at_p_one`: sharpness theorems (under standard Lean
  axioms) refuting
  exponential singularity decay at the degenerate endpoint $p_0 = 1$.
- `ProbabilityTheory.exists_repeatedRow_singularity_without_indep`: sharpness theorem (under
  standard Lean axioms)
  constructing a repeated-row ensemble with $|\xi_{i,j}|_\infty = 1/2$ and row-wise mutually
  independent entries whose singularity probability equals $1$ for every $n \ge 2$.

## References

* Samuel Orellana Mateo, John Urschel, Nicholas West, *LU Factorization of Discrete Random
  Matrices*, arXiv:2608.08998 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-! ### Bourgain--Vu--Wood Exponential Singularity Theorem and Corollaries -/

/-- **Bourgain--Vu--Wood exponential singularity bound for independent anti-concentrated random
matrices** (Bourgain--Vu--Wood 2010, *J. Funct. Anal.* 258(2), 559--603, Theorem 1.4 /
Corollary 3.3). For every concentration threshold $p_0 \in (0, 1)$, there exist a decay base
$\delta \in (0, 1)$ and a dimension threshold $n_0 \ge 1$ such that for all $n \ge n_0$, every
probability space $(\Omega, P)$, every $p \le p_0$, and every $n \times n$ random matrix $M$
satisfying `IsIndepBoundedMatrix P M p`, one has $\mathbb{P}(\det M = 0) \le \delta^n$. -/
theorem bourgain_vu_wood_singularity_bound.{u} {p₀ : ℝ} (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ n₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, n₀ ≤ n → ∀ {p : ℝ}, p ≤ p₀ →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIndepBoundedMatrix P M p →
          P.real {ω | (M ω).det = 0} ≤ δ ^ n := by
  have hα₀_pos : 0 < (1 - p₀) / 4 := by linarith only [hp₀_lt]
  have hα₀_lt : (1 - p₀) / 4 < 1 / 2 := by linarith only [hp₀_pos]
  obtain ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, hcube⟩ :=
    exists_threePointCube_singularity_bound hα₀_pos hα₀_lt
  refine ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, ?_⟩
  intro Ω _ P _ n hn p hp M hM
  exact hM.measureReal_det_eq_zero_le_of_threePointCube hp hp₀_lt (by positivity)
    (fun Z A C hAC ↦ hcube hn Z A C hAC)

/-- Specialization of `bourgain_vu_wood_singularity_bound` to the symmetric concentration threshold
$p_0 = 1/2$. -/
theorem bourgain_vu_wood_singularity_bound_half.{u} :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ n₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, n₀ ≤ n → ∀ {p : ℝ}, p ≤ 1 / 2 →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIndepBoundedMatrix P M p →
          P.real {ω | (M ω).det = 0} ≤ δ ^ n :=
  bourgain_vu_wood_singularity_bound.{u} (by norm_num) (by norm_num)

/-- Leading principal submatrix singularity decay from `bourgain_vu_wood_singularity_bound`: for
every $p_0 \in (0, 1)$, there exist $\delta \in (0, 1)$ and $n_0 \ge 1$ such that every leading
$k \times k$ principal submatrix ($n_0 \le k \le n$) of an $n \times n$ random matrix satisfying
`IsIndepBoundedMatrix P M p` ($p \le p_0$) obeys $\mathbb{P}(\det M_{[k]} = 0) \le \delta^k$. -/
theorem bourgain_vu_wood_submatrix_singularity_bound.{u} {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ n₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n k : ℕ}, n₀ ≤ k → (hk_le : k ≤ n) → ∀ {p : ℝ}, p ≤ p₀ →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIndepBoundedMatrix P M p →
          P.real {ω | ((M ω).submatrix (Fin.castLE hk_le) (Fin.castLE hk_le)).det = 0} ≤ δ ^ k := by
  obtain ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, hbvw⟩ :=
    bourgain_vu_wood_singularity_bound.{u} hp₀_pos hp₀_lt
  refine ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, ?_⟩
  intro Ω _ P _ n k hk_ge hk_le p hp M hM
  exact hbvw P hk_ge hp (hM.submatrix_castLE k hk_le)

/-- Exponential singularity decay for independent and identically distributed random matrices whose
entry law $\mu$ satisfies `maxPointMass μ < 1`. -/
theorem bourgain_vu_wood_iid_singularity_bound.{u} (μ : Measure ℝ)
    (hμ : maxPointMass μ < 1) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ n₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {n : ℕ}, n₀ ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
          P.real {ω | (M ω).det = 0} ≤ δ ^ n := by
  let p₀ : ℝ := max (maxPointMass μ) (1 / 2)
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp₀_lt : p₀ < 1 := max_lt hμ (by norm_num)
  obtain ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, hbvw⟩ :=
    bourgain_vu_wood_singularity_bound.{u} hp₀_pos hp₀_lt
  refine ⟨δ, n₀, hδ_pos, hδ_lt, hn₀, ?_⟩
  intro Ω _ P _ n hn M hM
  exact hbvw P hn (le_max_left _ _) (hM.isIndepBoundedMatrix le_rfl)

/-! ### Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

/-- At the boundary $p_0 = 1$, the canonical Dirac-zero matrix ensemble satisfies
`IsIndepBoundedMatrix` with parameter $1$, yet $\mathbb{P}(\det M^{\mathrm{can}}_n = 0) = 1$ for
every $n \ge 1$. -/
theorem measureReal_det_iidMatrixVar_dirac_zero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    IsIndepBoundedMatrix (iidMatrixMeasure n (Measure.dirac 0)) (iidMatrixVar n) 1 ∧
      (iidMatrixMeasure n (Measure.dirac 0)).real {ω | (iidMatrixVar n ω).det = 0} = 1 := by
  let P := iidMatrixMeasure n (Measure.dirac 0)
  have hIID : IsIIDMatrix P (iidMatrixVar n) (Measure.dirac 0) :=
    isIIDMatrix_iidMatrixMeasure n (Measure.dirac 0)
  have hIndep : IsIndepBoundedMatrix P (iidMatrixVar n) 1 :=
    hIID.isIndepBoundedMatrix (by simp)
  refine ⟨hIndep, ?_⟩
  have hae_zero : ∀ᵐ ω ∂P, iidMatrixVar n ω = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ ij : Fin n × Fin n, ω ij = 0 := by
      rw [Filter.eventually_all]
      intro ij
      have hnull : P ((fun ω : (Fin n × Fin n) → ℝ ↦ iidMatrixVar n ω ij.1 ij.2) ⁻¹'
          ({0} : Set ℝ)ᶜ) = 0 := by
        rw [← Measure.map_apply (hIID.measurable_entry ij.1 ij.2)
          (measurableSet_singleton 0).compl, hIID.map_entry ij.1 ij.2]
        simp [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
      simpa using hω
    filter_upwards [hall] with ω hω
    ext i j
    exact hω (i, j)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae_det : ({ω | (iidMatrixVar n ω).det = 0} : Set ((Fin n × Fin n) → ℝ)) =ᵐ[P] univ := by
    filter_upwards [hae_zero] with ω hω
    simp [hω]
  rw [measureReal_congr hae_det, probReal_univ]

/-- Sharpness of $p_0 < 1$ in `bourgain_vu_wood_singularity_bound`: there do not exist $\delta < 1$
and $n_0 \in \mathbb{N}$ such that $\mathbb{P}(\det M = 0) \le \delta^n$ holds for all $n \ge n_0$
and all random matrices satisfying `IsIndepBoundedMatrix P M 1`. -/
theorem not_exists_singularity_decay_at_p_one :
    ¬ ∃ (δ : ℝ) (n₀ : ℕ), δ < 1 ∧
      ∀ (n : ℕ), n₀ ≤ n → 1 ≤ n →
        ∀ (P : Measure ((Fin n × Fin n) → ℝ)) [IsProbabilityMeasure P]
          (M : ((Fin n × Fin n) → ℝ) → Matrix (Fin n) (Fin n) ℝ),
          IsIndepBoundedMatrix P M 1 → P.real {ω | (M ω).det = 0} ≤ δ ^ n := by
  rintro ⟨δ, n₀, hδ_lt, hbound⟩
  let n : ℕ := 2 * n₀ + 1
  have hn₀ : n₀ ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hIndep, hprob1⟩ := measureReal_det_iidMatrixVar_dirac_zero_eq_one hn1
  have hle := hbound n hn₀ hn1 (iidMatrixMeasure n (Measure.dirac 0)) (iidMatrixVar n) hIndep
  rw [hprob1] at hle
  by_cases hδ0 : 0 ≤ δ
  · have hpow_lt : δ ^ n < 1 := pow_lt_one₀ hδ0 hδ_lt (by omega)
    linarith
  · push Not at hδ0
    have hodd : Odd n := ⟨n₀, rfl⟩
    have hpow_neg : δ ^ n < 0 := hodd.pow_neg hδ0
    linarith

/-- Sharpness of full $n^2$-entry mutual independence in `bourgain_vu_wood_singularity_bound`: for
every $n \ge 2$, the repeated-row ensemble $M(\omega)_{i,j} = \omega_j$ under
$\bigotimes_{j \in \mathrm{Fin}\, n} \mathrm{Ber}(1/2)$ has measurable entries with concentration
$|\xi_{i,j}|_\infty = 1/2$ and mutually independent entries within every individual row, yet
$\mathbb{P}(\det M = 0) = 1$. -/
theorem exists_repeatedRow_singularity_without_indep {n : ℕ} (hn : 2 ≤ n) :
    ∃ (P : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure P)
      (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j : Fin n, Measurable (fun ω ↦ M ω i j)) ∧
      (∀ i j : Fin n, maxPointMassRV P (fun ω ↦ M ω i j) = 1 / 2) ∧
      (∀ i : Fin n, iIndepFun (fun j : Fin n ↦ fun ω ↦ M ω i j) P) ∧
      P.real {ω | (M ω).det = 0} = 1 := by
  let μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩
  let P : Measure (Fin n → ℝ) := iidVecMeasure (Fin n) μ
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Matrix.of fun _ j ↦ ω j
  have hVec : IsIIDVec P id μ := isIIDVec_iidVecMeasure μ
  refine ⟨P, inferInstance, M, ?_, ?_, ?_, ?_⟩
  · intro _ j
    exact measurable_pi_apply j
  · intro _ j
    calc
      maxPointMassRV P (fun ω ↦ M ω _ j) = maxPointMass μ := hVec.maxPointMassRV_coord j
      _ = 1 / 2 := maxPointMass_bernoulliMeasure_half one_ne_zero
  · intro _
    exact hVec.indep_coords
  · have hdet_zero : ∀ ω : Fin n → ℝ, (M ω).det = 0 := fun ω ↦ by
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have hne : i₀ ≠ i₁ := fun h ↦ by
        have hv := congr_arg Fin.val h
        norm_num [i₀, i₁] at hv
      exact Matrix.det_zero_of_row_eq hne rfl
    have huniv : ({ω | (M ω).det = 0} : Set (Fin n → ℝ)) = univ :=
      eq_univ_of_forall hdet_zero
    rw [huniv, probReal_univ]

end ProbabilityTheory

module

public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Harmonic Characterization of Markov Chain Hitting Times

Discrete Poisson-Dirichlet potential characterization of mean set hitting times
`Matrix.meanSetHittingTime` for finite-state stochastic matrices under standard Lean axioms:

1. **Harmonic hitting-time predicate (`Matrix.IsHarmonicHittingTime`)**: a real-valued function
   $h : S \to \mathbb{R}$ solves the discrete Poisson-Dirichlet boundary value problem for
   $(P, A)$ when $h(x) = 0$ for $x \in A$ and $h(x) = 1 + \sum_{y \in S} P(x, y)\,h(y)$ for
   $x \notin A$.
2. **Maximum principle, nonnegativity, and uniqueness**:
   * `Matrix.IsIrreducible.harmonic_nonpos_of_le_zero`: discrete subharmonic maximum principle on
     irreducible finite-state stochastic matrices with nonempty boundary $A$.
   * `Matrix.IsIrreducible.eq_of_isHarmonicHittingTime`: uniqueness of solutions to
     `Matrix.IsHarmonicHittingTime` when $P$ is irreducible and $A$ is nonempty.
   * `Matrix.nonneg_of_isHarmonicHittingTime`: nonnegativity $h \ge 0$ of every solution to
     `Matrix.IsHarmonicHittingTime` for any finite-state stochastic matrix.
3. **Exact identification with `Matrix.meanSetHittingTime`**:
   * `Matrix.IsIrreducible.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime`,
     `Matrix.IsIrreducible.meanSetHittingTime_ne_top_of_isHarmonicHittingTime`, and
     `Matrix.IsIrreducible.toReal_meanSetHittingTime_eq_of_isHarmonicHittingTime`: for irreducible
     $P$, any solution $h$ to `Matrix.IsHarmonicHittingTime` satisfies
     $\mathbb{E}_x[H_A] = \mathrm{ofReal}(h(x)) < \infty$.
   * `Matrix.IsIrreducible.meanSetHittingTime_ne_top` and
     `Matrix.IsIrreducible.isHarmonicHittingTime_toReal_meanSetHittingTime`: for every irreducible
     stochastic matrix $P$ and nonempty target set $A \subseteq S$, the mean hitting times are
     everywhere finite and $x \mapsto (\mathbb{E}_x[H_A]).\mathrm{toReal}$ solves
     `Matrix.IsHarmonicHittingTime P A`.
4. **Two-state non-vacuity and sharpness witnesses**:
   * `Matrix.swapMatrixFinTwo_isHarmonicHittingTime` and
     `Matrix.swapMatrixFinTwo_meanSetHittingTime`: exact harmonic solution and unit expected
     hitting time on `Fin 2` for `ProbabilityTheory.swapMatrixFinTwo`.
   * `Matrix.one_fin_two_meanSetHittingTime_top`: sharpness witness showing that irreducibility
     cannot be dropped, as the identity matrix on `Fin 2` has infinite mean hitting time
     $\mathbb{E}_0[H_{\{1\}}] = \top$.

## Main declarations

* `Matrix.IsHarmonicHittingTime`, `Matrix.isHarmonicHittingTime_def`,
  `Matrix.isHarmonicHittingTime_iff`.
* `Matrix.IsIrreducible.harmonic_nonpos_of_le_zero`,
  `Matrix.IsIrreducible.eq_of_isHarmonicHittingTime`,
  `Matrix.nonneg_of_isHarmonicHittingTime`.
* `Matrix.IsIrreducible.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime`,
  `Matrix.IsIrreducible.meanSetHittingTime_ne_top_of_isHarmonicHittingTime`,
  `Matrix.IsIrreducible.toReal_meanSetHittingTime_eq_of_isHarmonicHittingTime`,
  `Matrix.IsIrreducible.meanSetHittingTime_ne_top`,
  `Matrix.IsIrreducible.isHarmonicHittingTime_toReal_meanSetHittingTime`.
* `Matrix.swapMatrixFinTwo_isHarmonicHittingTime`,
  `Matrix.swapMatrixFinTwo_meanSetHittingTime`,
  `Matrix.one_fin_two_meanSetHittingTime_top`.

## References

* Zheng Cao, Benjamin Lu Davis, Wanchaloem Wunkaew, Xinyu Chang, *Elevator Optimization:
  Application of Spatial Process and Gibbs Random Field Approaches for Dumbwaiter Modeling and
  Multi-Dumbwaiter Systems*, arXiv:2209.12401 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace Matrix

section Definition

/-- Discrete Poisson-Dirichlet boundary value problem for mean hitting times of a set
$A \subseteq S$ under a transition matrix $P$: $h(x) = 0$ on $A$ and
$h(x) = 1 + \sum_{y \in S} P(x, y)\,h(y)$ outside $A$. -/
@[expose] def IsHarmonicHittingTime {S : Type*} [Fintype S] (P : Matrix S S ℝ) (A : Set S)
    (h : S → ℝ) : Prop :=
  (∀ x ∈ A, h x = 0) ∧ ∀ x ∉ A, h x = 1 + ∑ y : S, P x y * h y

/-- Definitional equality for `Matrix.IsHarmonicHittingTime`. -/
theorem isHarmonicHittingTime_def {S : Type*} [Fintype S] (P : Matrix S S ℝ) (A : Set S)
    (h : S → ℝ) :
    IsHarmonicHittingTime P A h =
      ((∀ x ∈ A, h x = 0) ∧ ∀ x ∉ A, h x = 1 + ∑ y : S, P x y * h y) :=
  rfl

/-- Unfolding equivalence for `Matrix.IsHarmonicHittingTime`. -/
@[simp, grind =]
theorem isHarmonicHittingTime_iff {S : Type*} [Fintype S] (P : Matrix S S ℝ) (A : Set S)
    (h : S → ℝ) :
    IsHarmonicHittingTime P A h ↔
      ((∀ x ∈ A, h x = 0) ∧ ∀ x ∉ A, h x = 1 + ∑ y : S, P x y * h y) :=
  Iff.rfl

end Definition

section MaximumPrincipleAndUniqueness

private lemma pow_entry_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j : S, 0 ≤ P i j) (k : ℕ) (i j : S) :
    0 ≤ (P ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih i z) (hP z j)

private lemma eq_max_of_pos_entry {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {A : Set S} {d : S → ℝ} {M : ℝ} (hM_pos : 0 < M) (h_le : ∀ y : S, d y ≤ M)
    (hdA : ∀ x ∈ A, d x ≤ 0) (hdH : ∀ x ∉ A, d x ≤ ∑ y : S, P x y * d y)
    {x y : S} (hx : d x = M) (hPxy : 0 < P x y) :
    d y = M := by
  have hxA : x ∉ A := by
    intro hmem
    linarith [hdA x hmem]
  have hsum_le : ∑ z : S, P x z * d z ≤ M := by
    calc ∑ z : S, P x z * d z
        ≤ ∑ z : S, P x z * M :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (h_le z) (hP.nonneg x z)
      _ = (∑ z : S, P x z) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hP.row_sum x, one_mul]
  have hsum_eq : ∑ z : S, P x z * d z = M := le_antisymm hsum_le (hx ▸ hdH x hxA)
  have hdiff_zero : ∑ z : S, P x z * (M - d z) = 0 := by
    have hrew :
        ∑ z : S, P x z * (M - d z) = (∑ z : S, P x z) * M - ∑ z : S, P x z * d z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hrew, hP.row_sum x, one_mul, hsum_eq, sub_self]
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (hP.nonneg x z) (sub_nonneg.mpr (h_le z))).mp hdiff_zero
  have hy_prod : P x y * (M - d y) = 0 := hall y (Finset.mem_univ y)
  have hy_sub : M - d y = 0 := (mul_eq_zero.mp hy_prod).resolve_left (ne_of_gt hPxy)
  linarith

private lemma eq_max_of_pos_pow_entry {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {A : Set S} {d : S → ℝ} {M : ℝ} (hM_pos : 0 < M) (h_le : ∀ y : S, d y ≤ M)
    (hdA : ∀ x ∈ A, d x ≤ 0) (hdH : ∀ x ∉ A, d x ≤ ∑ y : S, P x y * d y)
    (k : ℕ) {x y : S} (hx : d x = M) (hPk : 0 < (P ^ k) x y) :
    d y = M := by
  induction k generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · exact hxy ▸ hx
    · simp [hxy] at hPk
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hPk
    have hex : ∃ z ∈ Finset.univ, 0 < (P ^ k) x z * P z y := by
      by_contra hnone
      push Not at hnone
      have hnonpos : ∑ z : S, (P ^ k) x z * P z y ≤ 0 := Finset.sum_nonpos hnone
      linarith
    obtain ⟨z, _, hz_pos⟩ := hex
    have hzk : 0 < (P ^ k) x z := by
      by_contra hle0
      have heq0 : (P ^ k) x z = 0 := le_antisymm (not_lt.mp hle0) (pow_entry_nonneg hP.nonneg k x z)
      simp [heq0] at hz_pos
    have hzy : 0 < P z y := by
      by_contra hle0
      have heq0 : P z y = 0 := le_antisymm (not_lt.mp hle0) (hP.nonneg z y)
      simp [heq0] at hz_pos
    exact eq_max_of_pos_entry hP hM_pos h_le hdA hdH (ih hx hzk) hzy

/-- Discrete subharmonic maximum principle on an irreducible finite-state stochastic matrix:
if $A \subseteq S$ is nonempty, $d \le 0$ on $A$, and $d(x) \le \sum_y P(x, y)\,d(y)$ outside $A$,
then $d(x) \le 0$ for every $x \in S$. -/
theorem IsIrreducible.harmonic_nonpos_of_le_zero {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} (hA : A.Nonempty) {d : S → ℝ}
    (hdA : ∀ x ∈ A, d x ≤ 0) (hdH : ∀ x ∉ A, d x ≤ ∑ y : S, P x y * d y) :
    ∀ x : S, d x ≤ 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  have : Nonempty S := ⟨a₀⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have h_le : ∀ y : S, d y ≤ M := fun y ↦ Finset.le_sup' d (Finset.mem_univ y)
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hM_nonpos : M ≤ 0 := by
    by_contra hM_gt
    push Not at hM_gt
    obtain ⟨k, _, hPk⟩ := (isIrreducible_iff_exists_pow_pos hP.nonneg).mp hIrr x₀ a₀
    have hda₀ : d a₀ = M := eq_max_of_pos_pow_entry hP hM_gt h_le hdA hdH k hx₀.symm hPk
    linarith [hdA a₀ ha₀]
  exact fun x ↦ le_trans (h_le x) hM_nonpos

/-- Uniqueness of solutions to `Matrix.IsHarmonicHittingTime` for an irreducible finite-state
stochastic matrix and a nonempty target set $A \subseteq S$. -/
theorem IsIrreducible.eq_of_isHarmonicHittingTime {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} (hA : A.Nonempty) {h₁ h₂ : S → ℝ}
    (hh₁ : IsHarmonicHittingTime P A h₁) (hh₂ : IsHarmonicHittingTime P A h₂) :
    h₁ = h₂ := by
  have hle12 : ∀ x : S, (h₁ - h₂) x ≤ 0 := by
    refine hIrr.harmonic_nonpos_of_le_zero hP hA (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp [hh₁.1 x hx, hh₂.1 x hx]
    · simp only [Pi.sub_apply, hh₁.2 x hx, hh₂.2 x hx]
      have hrew :
          1 + ∑ y : S, P x y * h₁ y - (1 + ∑ y : S, P x y * h₂ y) =
            ∑ y : S, P x y * (h₁ y - h₂ y) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      exact le_of_eq hrew
  have hle21 : ∀ x : S, (h₂ - h₁) x ≤ 0 := by
    refine hIrr.harmonic_nonpos_of_le_zero hP hA (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp [hh₁.1 x hx, hh₂.1 x hx]
    · simp only [Pi.sub_apply, hh₁.2 x hx, hh₂.2 x hx]
      have hrew :
          1 + ∑ y : S, P x y * h₂ y - (1 + ∑ y : S, P x y * h₁ y) =
            ∑ y : S, P x y * (h₂ y - h₁ y) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      exact le_of_eq hrew
  ext x
  have h1 : h₁ x ≤ h₂ x := sub_nonpos.mp (hle12 x)
  have h2 : h₂ x ≤ h₁ x := sub_nonpos.mp (hle21 x)
  exact le_antisymm h1 h2

/-- Every solution to `Matrix.IsHarmonicHittingTime` for a finite-state stochastic matrix is
everywhere nonnegative. -/
theorem nonneg_of_isHarmonicHittingTime {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {A : Set S} {h : S → ℝ} (hh : IsHarmonicHittingTime P A h) :
    ∀ x : S, 0 ≤ h x := by
  intro x
  have : Nonempty S := ⟨x⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty h
  have h_ge : ∀ y : S, m ≤ h y := fun y ↦ Finset.inf'_le h (Finset.mem_univ y)
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  have hm_nonneg : 0 ≤ m := by
    by_cases hx₀A : x₀ ∈ A
    · dsimp only [m]
      rw [hx₀, hh.1 x₀ hx₀A]
    · have hsum_ge : m ≤ ∑ y : S, P x₀ y * h y := by
        calc m = (∑ y : S, P x₀ y) * m := by rw [hP.row_sum x₀, one_mul]
          _ = ∑ y : S, P x₀ y * m := Finset.sum_mul _ _ _
          _ ≤ ∑ y : S, P x₀ y * h y :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h_ge y) (hP.nonneg x₀ y)
      have heq := hh.2 x₀ hx₀A
      linarith
  exact le_trans hm_nonneg (h_ge x)

end MaximumPrincipleAndUniqueness

section MeanHittingIdentification

private lemma nonempty_of_isHarmonicHittingTime {S : Type*} [Fintype S] [Nonempty S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {A : Set S} {h : S → ℝ} (hh : IsHarmonicHittingTime P A h) :
    A.Nonempty := by
  by_contra hA_empty
  rw [Set.not_nonempty_iff_eq_empty] at hA_empty
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty h
  have h_ge : ∀ y : S, m ≤ h y := fun y ↦ Finset.inf'_le h (Finset.mem_univ y)
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  have hx₀A : x₀ ∉ A := by simp [hA_empty]
  have hsum_ge : m ≤ ∑ y : S, P x₀ y * h y := by
    calc m = (∑ y : S, P x₀ y) * m := by rw [hP.row_sum x₀, one_mul]
      _ = ∑ y : S, P x₀ y * m := Finset.sum_mul _ _ _
      _ ≤ ∑ y : S, P x₀ y * h y :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h_ge y) (hP.nonneg x₀ y)
  have heq := hh.2 x₀ hx₀A
  linarith

private lemma isHarmonicHittingTime_toReal_of_ne_top {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {A : Set S}
    (hfin : ∀ y : S, P.meanSetHittingTime hP A y ≠ ⊤) :
    IsHarmonicHittingTime P A (fun x ↦ (P.meanSetHittingTime hP A x).toReal) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [meanSetHittingTime_eq_zero_of_mem hP hx]
  · dsimp only
    have hterm_ne_top :
        ∀ y ∈ Finset.univ, ENNReal.ofReal (P x y) * P.meanSetHittingTime hP A y ≠ ⊤ :=
      fun y _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)
    have hsum_ne_top :
        ∑ y : S, ENNReal.ofReal (P x y) * P.meanSetHittingTime hP A y ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr hterm_ne_top
    rw [meanSetHittingTime_eq_one_add_sum hP hx, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_sum hterm_ne_top]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg x y)]

/-- For an irreducible finite-state stochastic matrix, any solution $h$ to
`Matrix.IsHarmonicHittingTime P A` equals the matrix mean hitting time:
`P.meanSetHittingTime hP A x = ENNReal.ofReal (h x)`. -/
theorem IsIrreducible.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime
    {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} {h : S → ℝ} (hh : IsHarmonicHittingTime P A h) (x : S) :
    P.meanSetHittingTime hP A x = ENNReal.ofReal (h x) := by
  have : Nonempty S := ⟨x⟩
  have hA : A.Nonempty := nonempty_of_isHarmonicHittingTime hP hh
  have hh_nonneg : ∀ y : S, 0 ≤ h y := nonneg_of_isHarmonicHittingTime hP hh
  have hsup : ∀ y : S, P.meanSetHittingTime hP A y ≠ ⊤ ∧
    (P.meanSetHittingTime hP A y).toReal ≤ h y :=
    fun y ↦ toReal_meanSetHittingTime_le_of_superharmonic hP hh_nonneg
      (fun z hz ↦ (hh.2 z hz).symm.le) y
  have hfin : ∀ y : S, P.meanSetHittingTime hP A y ≠ ⊤ := fun y ↦ (hsup y).1
  have hHarm_mean : IsHarmonicHittingTime P A (fun y ↦ (P.meanSetHittingTime hP A y).toReal) :=
    isHarmonicHittingTime_toReal_of_ne_top hP hfin
  have heq_fun : h = fun y ↦ (P.meanSetHittingTime hP A y).toReal :=
    hIrr.eq_of_isHarmonicHittingTime hP hA hh hHarm_mean
  have hval : h x = (P.meanSetHittingTime hP A x).toReal := congrFun heq_fun x
  rw [hval, ENNReal.ofReal_toReal (hfin x)]

/-- Finiteness of `Matrix.meanSetHittingTime` whenever a solution to
`Matrix.IsHarmonicHittingTime` exists on an irreducible chain. -/
theorem IsIrreducible.meanSetHittingTime_ne_top_of_isHarmonicHittingTime
    {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} {h : S → ℝ} (hh : IsHarmonicHittingTime P A h) (x : S) :
    P.meanSetHittingTime hP A x ≠ ⊤ := by
  rw [hIrr.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime hP hh x]
  exact ENNReal.ofReal_ne_top

/-- Real-valued identification `(P.meanSetHittingTime hP A x).toReal = h x` whenever $h$ solves
`Matrix.IsHarmonicHittingTime P A` for an irreducible chain. -/
theorem IsIrreducible.toReal_meanSetHittingTime_eq_of_isHarmonicHittingTime
    {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} {h : S → ℝ} (hh : IsHarmonicHittingTime P A h) (x : S) :
    (P.meanSetHittingTime hP A x).toReal = h x := by
  rw [hIrr.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime hP hh x,
    ENNReal.toReal_ofReal (nonneg_of_isHarmonicHittingTime hP hh x)]

private lemma prod_le_one_of_bounds {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Every irreducible finite-state stochastic matrix has finite mean hitting time to every
nonempty target set $A \subseteq S$ from every starting state $x \in S$. -/
theorem IsIrreducible.meanSetHittingTime_ne_top {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} (hA : A.Nonempty) (x : S) :
    P.meanSetHittingTime hP A x ≠ ⊤ := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  have hreach : ∀ z : S, ∃ k : ℕ, 0 < (P ^ k) z a₀ := by
    intro z
    obtain ⟨k, _, hPk⟩ := (isIrreducible_iff_exists_pow_pos hP.nonneg).mp hIrr z a₀
    exact ⟨k, hPk⟩
  let dist : S → ℕ := fun z ↦ Nat.find (hreach z)
  have hdist_pos : ∀ z : S, 0 < (P ^ dist z) z a₀ := fun z ↦ Nat.find_spec (hreach z)
  have hstep_exists : ∀ z : S, z ≠ a₀ → ∃ w : S, 0 < P z w ∧ dist w + 1 ≤ dist z := by
    intro z hza
    have hd_ne : dist z ≠ 0 := by
      intro hd0
      have h0 := hdist_pos z
      rw [hd0, pow_zero, Matrix.one_apply_ne hza] at h0
      exact lt_irrefl 0 h0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
    have hPm : 0 < (P ^ (m + 1)) z a₀ := by simpa [hm] using hdist_pos z
    rw [pow_succ', Matrix.mul_apply] at hPm
    have hex : ∃ w ∈ Finset.univ, 0 < P z w * (P ^ m) w a₀ := by
      by_contra hnone
      push Not at hnone
      linarith [Finset.sum_nonpos hnone]
    obtain ⟨w, _, hw⟩ := hex
    have hPzw : 0 < P z w := by
      by_contra hle0
      have heq0 : P z w = 0 := le_antisymm (not_lt.mp hle0) (hP.nonneg z w)
      simp [heq0] at hw
    have hPwm : 0 < (P ^ m) w a₀ := by
      by_contra hle0
      have heq0 : (P ^ m) w a₀ = 0 :=
        le_antisymm (not_lt.mp hle0) (pow_entry_nonneg hP.nonneg m w a₀)
      simp [heq0] at hw
    refine ⟨w, hPzw, ?_⟩
    have hdw_le : dist w ≤ m := Nat.find_min' (hreach w) hPwm
    omega
  let next : S → S := fun z ↦ if hza : z = a₀ then a₀ else (hstep_exists z hza).choose
  have hnext_pos : ∀ z : S, z ≠ a₀ → 0 < P z (next z) := by
    intro z hza
    simp only [next, hza, ↓reduceDIte]
    exact (hstep_exists z hza).choose_spec.1
  have hnext_dist : ∀ z : S, z ≠ a₀ → dist (next z) + 1 ≤ dist z := by
    intro z hza
    simp only [next, hza, ↓reduceDIte]
    exact (hstep_exists z hza).choose_spec.2
  let f : S → ℝ := fun u ↦ if u = a₀ then 1 else min 1 (P u (next u))
  have hf_nonneg : ∀ u : S, 0 ≤ f u := by
    intro u
    by_cases hua : u = a₀
    · simp [f, hua]
    · simp only [f, hua, ↓reduceIte, le_min_iff]
      exact ⟨zero_le_one, hP.nonneg u (next u)⟩
  have hf_le_one : ∀ u : S, f u ≤ 1 := by
    intro u
    by_cases hua : u = a₀ <;> simp [f, hua]
  let ε : ℝ := ∏ u : S, f u
  have hε_pos : 0 < ε := by
    refine Finset.prod_pos fun u _ ↦ ?_
    by_cases hua : u = a₀
    · simp [f, hua]
    · simp only [f, hua, ↓reduceIte, lt_min_iff]
      exact ⟨zero_lt_one, hnext_pos u hua⟩
  have hε_le_one : ε ≤ 1 :=
    prod_le_one_of_bounds Finset.univ (fun u _ ↦ hf_nonneg u) (fun u _ ↦ hf_le_one u)
  have hε_le : ∀ z : S, z ≠ a₀ → ε ≤ P z (next z) := by
    intro z hza
    have hsplit_prod : ε = f z * ∏ u ∈ Finset.univ.erase z, f u :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ z)).symm
    have herase_nonneg : 0 ≤ ∏ u ∈ Finset.univ.erase z, f u :=
      Finset.prod_nonneg fun u _ ↦ hf_nonneg u
    have herase_le_one : ∏ u ∈ Finset.univ.erase z, f u ≤ 1 :=
      prod_le_one_of_bounds (Finset.univ.erase z)
        (fun u _ ↦ hf_nonneg u) (fun u _ ↦ hf_le_one u)
    have hε_le_fz : ε ≤ f z := by
      have hfz0 : 0 ≤ f z := hf_nonneg z
      nlinarith
    have hfz_le : f z ≤ P z (next z) := by
      simp only [f, hza, ↓reduceIte, min_le_iff]
      exact Or.inr le_rfl
    exact le_trans hε_le_fz hfz_le
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hr_le_one : r ≤ 1 := by
    dsimp [r]
    linarith
  let N : ℕ := Finset.univ.sup dist
  let C : ℝ := 2 / (ε * r ^ N)
  have hC_pos : 0 < C := div_pos zero_lt_two (mul_pos hε_pos (pow_pos hr_pos N))
  let g : S → ℝ := fun z ↦ C * (1 - r ^ dist z)
  have hg_nonneg : ∀ z : S, 0 ≤ g z := by
    intro z
    have hrpow_le : r ^ dist z ≤ 1 := pow_le_one₀ hr_pos.le hr_le_one
    exact mul_nonneg hC_pos.le (sub_nonneg.mpr hrpow_le)
  have hg_le_C : ∀ z : S, g z ≤ C := by
    intro z
    have hrpow_nonneg : 0 ≤ r ^ dist z := pow_nonneg hr_pos.le _
    nlinarith
  have hsuper : ∀ z ∉ A, 1 + ∑ w : S, P z w * g w ≤ g z := by
    intro z hzA
    have hza : z ≠ a₀ := fun h ↦ hzA (h ▸ ha₀)
    have hsplit :
        ∑ w : S, P z w * g w =
          P z (next z) * g (next z) + ∑ w ∈ Finset.univ.erase (next z), P z w * g w := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (next z))]
    have herase_sum : ∑ w ∈ Finset.univ.erase (next z), P z w = 1 - P z (next z) := by
      have htot := hP.row_sum z
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (next z))] at htot
      linarith
    have hsum_ub : ∑ w : S, P z w * g w ≤ C - ε * C * r ^ dist (next z) := by
      have herase_ub :
          ∑ w ∈ Finset.univ.erase (next z), P z w * g w ≤ (1 - P z (next z)) * C := by
        calc ∑ w ∈ Finset.univ.erase (next z), P z w * g w
            ≤ ∑ w ∈ Finset.univ.erase (next z), P z w * C :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hg_le_C w) (hP.nonneg z w)
          _ = (∑ w ∈ Finset.univ.erase (next z), P z w) * C := (Finset.sum_mul _ _ _).symm
          _ = (1 - P z (next z)) * C := by rw [herase_sum]
      have hrew :
          P z (next z) * g (next z) + (1 - P z (next z)) * C =
            C - P z (next z) * C * r ^ dist (next z) := by
        dsimp [g]
        ring
      have hterm_ge :
          ε * C * r ^ dist (next z) ≤ P z (next z) * C * r ^ dist (next z) := by
        have hnonneg : 0 ≤ C * r ^ dist (next z) := mul_nonneg hC_pos.le (pow_nonneg hr_pos.le _)
        have h1 : ε * (C * r ^ dist (next z)) ≤ P z (next z) * (C * r ^ dist (next z)) :=
          mul_le_mul_of_nonneg_right (hε_le z hza) hnonneg
        linarith
      linarith
    have hpow_step : r ^ dist z ≤ r * r ^ dist (next z) := by
      have hd_step : dist (next z) + 1 ≤ dist z := hnext_dist z hza
      calc r ^ dist z ≤ r ^ (dist (next z) + 1) := pow_le_pow_of_le_one hr_pos.le hr_le_one hd_step
        _ = r * r ^ dist (next z) := pow_succ' r (dist (next z))
    have hpow_N : r ^ N ≤ r ^ dist (next z) :=
      pow_le_pow_of_le_one hr_pos.le hr_le_one (Finset.le_sup (Finset.mem_univ (next z)))
    have hgap_ge : 1 ≤ C * (ε - r) * r ^ dist (next z) := by
      have hεr : ε - r = ε / 2 := by dsimp [r]; ring
      have hC_id : C * (ε / 2) * r ^ N = 1 := by
        dsimp [C]
        have hne : ε * r ^ N ≠ 0 := ne_of_gt (mul_pos hε_pos (pow_pos hr_pos N))
        field_simp [hne]
      have hpos_factor : 0 ≤ C * (ε / 2) := mul_nonneg hC_pos.le (half_pos hε_pos).le
      calc (1 : ℝ) = C * (ε / 2) * r ^ N := hC_id.symm
        _ ≤ C * (ε / 2) * r ^ dist (next z) := mul_le_mul_of_nonneg_left hpow_N hpos_factor
        _ = C * (ε - r) * r ^ dist (next z) := by rw [hεr]
    have hgz : g z = C - C * r ^ dist z := by dsimp [g]; ring
    nlinarith [hC_pos]
  exact (toReal_meanSetHittingTime_le_of_superharmonic hP hg_nonneg hsuper x).1

/-- For an irreducible finite-state stochastic matrix and any nonempty target set $A \subseteq S$,
the real-valued mean hitting time $x \mapsto (\mathbb{E}_x[H_A]).\mathrm{toReal}$ is the unique
solution to `Matrix.IsHarmonicHittingTime P A`. -/
theorem IsIrreducible.isHarmonicHittingTime_toReal_meanSetHittingTime
    {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {A : Set S} (hA : A.Nonempty) :
    IsHarmonicHittingTime P A (fun x ↦ (P.meanSetHittingTime hP A x).toReal) :=
  isHarmonicHittingTime_toReal_of_ne_top hP (hIrr.meanSetHittingTime_ne_top hP hA)

end MeanHittingIdentification

section Witnesses

/-- Non-vacuity witness on `Fin 2`: $h(0) = 1$, $h(1) = 0$ solves
`Matrix.IsHarmonicHittingTime` for `ProbabilityTheory.swapMatrixFinTwo` and target `{1}`. -/
theorem swapMatrixFinTwo_isHarmonicHittingTime :
    IsHarmonicHittingTime ProbabilityTheory.swapMatrixFinTwo ({1} : Set (Fin 2))
      (fun x : Fin 2 ↦ if x = 1 then (0 : ℝ) else 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  · fin_cases x
    · simp [Fin.sum_univ_two, ProbabilityTheory.swapMatrixFinTwo_apply]
    · simp at hx

/-- Non-vacuity witness on `Fin 2`: the mean hitting time of `{1}` from `0` for
`ProbabilityTheory.swapMatrixFinTwo` equals `1`. -/
theorem swapMatrixFinTwo_meanSetHittingTime :
    ProbabilityTheory.swapMatrixFinTwo.meanSetHittingTime
      ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo ({1} : Set (Fin 2)) 0 = 1 := by
  rw [isIrreducible_swapMatrixFinTwo.meanSetHittingTime_eq_ofReal_of_isHarmonicHittingTime
    ProbabilityTheory.isStochasticMatrix_swapMatrixFinTwo
    swapMatrixFinTwo_isHarmonicHittingTime 0]
  norm_num

/-- Sharpness witness on `Fin 2` showing that irreducibility is essential: for the reducible
identity stochastic matrix `(1 : Matrix (Fin 2) (Fin 2) ℝ)`, the mean hitting time of `{1}` from
`0` is infinite (`⊤`). -/
theorem one_fin_two_meanSetHittingTime_top :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).meanSetHittingTime
      ProbabilityTheory.isStochasticMatrix_one ({1} : Set (Fin 2)) 0 = ⊤ := by
  set t : ℝ≥0∞ :=
    (1 : Matrix (Fin 2) (Fin 2) ℝ).meanSetHittingTime
      ProbabilityTheory.isStochasticMatrix_one ({1} : Set (Fin 2)) 0
  have hnotmem : (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by simp
  have heq : t = 1 + t := by
    have hstep := meanSetHittingTime_eq_one_add_sum ProbabilityTheory.isStochasticMatrix_one hnotmem
    simp only [Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, ENNReal.ofReal_one, one_mul,
      zero_ne_one, ENNReal.ofReal_zero, zero_mul, add_zero] at hstep
    exact hstep
  by_contra hne
  have hreal : t.toReal = (1 + t).toReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add ENNReal.one_ne_top hne, ENNReal.toReal_one] at hreal
  linarith

end Witnesses

end Matrix

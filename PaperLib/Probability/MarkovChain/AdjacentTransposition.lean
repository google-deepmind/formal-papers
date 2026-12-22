module

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import Mathlib.GroupTheory.Perm.Basic

import PaperLib.Probability.MarkovChain.WilsonCoupling

/-!
# Adjacent Transposition Shuffle and Lazy Mixing Bounds

The adjacent transposition random walk `adjTranspositionMatrix n` and its $\frac{1}{2}$-lazy
counterpart `lazyAdjTranspositionMatrix n` on the symmetric group
$\mathrm{Equiv.Perm}\,(\mathrm{Fin}\,n)$:

- transition matrices, symmetry, row-stochasticity, $\frac{1}{2}$-laziness, detailed balance, and
  stationarity with respect to `uniformDist`;
- irreducibility of `adjTranspositionMatrix n` and primitivity of `lazyAdjTranspositionMatrix n`
  for all $n \ge 2$ via explicit adjacent-swap generation of `Equiv.Perm (Fin n)`;
- nonnegativity of the real spectrum of `lazyAdjTranspositionMatrix n` and equality of
  `secondEigenvalueAbs` and `secondEigenvalue`;
- Wilson's $O(n^3 \log n)$ mixing-time pillar `lazy_adjTransposition_mixing` and the resulting
  spectral relaxation-time upper bound `relaxationTime_lazyAdjTranspositionMatrix_le`;
- unconditional base-case ($n = 2$) and period-$2$ parity-obstruction theorems under standard Lean
  axioms.

## Main declarations

- `ProbabilityTheory.adjTranspositionMatrix`, `ProbabilityTheory.lazyAdjTranspositionMatrix`:
  transition matrices of the adjacent transposition walk and its $\frac{1}{2}$-lazy version on
  `Equiv.Perm (Fin n)`.
- `ProbabilityTheory.isSymm_adjTranspositionMatrix`,
  `ProbabilityTheory.isSymm_lazyAdjTranspositionMatrix`,
  `ProbabilityTheory.isStochasticMatrix_adjTranspositionMatrix`,
  `ProbabilityTheory.isStochasticMatrix_lazyAdjTranspositionMatrix`,
  `ProbabilityTheory.half_le_diag_lazyAdjTranspositionMatrix`,
  `ProbabilityTheory.isReversibleMeasure_adjTranspositionMatrix_uniformDist`,
  `ProbabilityTheory.isReversibleMeasure_lazyAdjTranspositionMatrix_uniformDist`,
  `ProbabilityTheory.isStationaryMeasure_lazyAdjTranspositionMatrix_uniformDist`:
  structural, stochasticity, laziness, detailed balance, and stationarity theorems.
- `ProbabilityTheory.isIrreducible_adjTranspositionMatrix`,
  `ProbabilityTheory.isPrimitive_lazyAdjTranspositionMatrix`: irreducibility and primitivity
  for $n \ge 2$.
- `ProbabilityTheory.secondEigenvalueAbs_lazyAdjTranspositionMatrix_eq`: equality of
  `secondEigenvalueAbs` and `secondEigenvalue` for `lazyAdjTranspositionMatrix n` ($n \ge 2$).
- `ProbabilityTheory.lazy_adjTransposition_mixing`: Wilson's $O(n^3 \log n)$ total-variation
  mixing-time bound.
- `ProbabilityTheory.relaxationTime_lazyAdjTranspositionMatrix_le_one_add`,
  `ProbabilityTheory.relaxationTime_lazyAdjTranspositionMatrix_le`,
  `ProbabilityTheory.inv_one_sub_secondEigenvalue_lazyAdjTranspositionMatrix_le`:
  $O(n^3 \log n)$ spectral relaxation-time bounds.
- `ProbabilityTheory.mixingTime_lazyAdjTranspositionMatrix_two`,
  `ProbabilityTheory.pow_odd_adjTranspositionMatrix_two_one_one`,
  `ProbabilityTheory.maxTvDist_adjTranspositionMatrix_two`: unconditional $n = 2$ base-case and
  non-lazy parity-obstruction witnesses under standard Lean axioms.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Transition matrices and basic Markov properties -/

section BasicProperties

private def adjSwap (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

private lemma adjSwap_mul_self (n : ℕ) (i : Fin (n - 1)) :
    adjSwap n i * adjSwap n i = 1 :=
  Equiv.swap_mul_self _ _

/-- Transition matrix of the adjacent transposition shuffle on `Equiv.Perm (Fin n)`: from
permutation $\sigma$, chooses $i \in \mathrm{Fin}\,(n - 1)$ uniformly at random and right-multiplies
$\sigma$ by the adjacent swap $(i, i + 1)$. -/
noncomputable def adjTranspositionMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun σ τ ↦
    (1 / ((n - 1 : ℕ) : ℝ)) *
      ((Finset.univ.filter fun i : Fin (n - 1) ↦
        σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = τ).card : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.adjTranspositionMatrix`. -/
lemma adjTranspositionMatrix_def (n : ℕ) :
    adjTranspositionMatrix n =
      Matrix.of fun σ τ ↦
        (1 / ((n - 1 : ℕ) : ℝ)) *
          ((Finset.univ.filter fun i : Fin (n - 1) ↦
            σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = τ).card : ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.adjTranspositionMatrix`. -/
@[simp, grind =]
lemma adjTranspositionMatrix_apply (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    adjTranspositionMatrix n σ τ =
      (1 / ((n - 1 : ℕ) : ℝ)) *
        ((Finset.univ.filter fun i : Fin (n - 1) ↦
          σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = τ).card : ℝ) := rfl

/-- Transition matrix of the $\frac{1}{2}$-lazy adjacent transposition shuffle on
`Equiv.Perm (Fin n)`: stays at $\sigma$ with probability $\frac{1}{2}$ and takes an adjacent
transposition step with probability $\frac{1}{2}$. -/
noncomputable def lazyAdjTranspositionMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  (adjTranspositionMatrix n).lazyChain

/-- Definitional unfolding of `ProbabilityTheory.lazyAdjTranspositionMatrix`. -/
lemma lazyAdjTranspositionMatrix_def (n : ℕ) :
    lazyAdjTranspositionMatrix n = (adjTranspositionMatrix n).lazyChain := rfl

/-- Entrywise evaluation of `ProbabilityTheory.lazyAdjTranspositionMatrix`. -/
@[simp, grind =]
lemma lazyAdjTranspositionMatrix_apply (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    lazyAdjTranspositionMatrix n σ τ =
      (1 / 2 : ℝ) * ((if σ = τ then 1 else 0) + adjTranspositionMatrix n σ τ) := by
  rw [lazyAdjTranspositionMatrix_def, Matrix.lazyChain_apply]

/-- `adjTranspositionMatrix n` is a symmetric matrix for every $n \in \mathbb{N}$. -/
theorem isSymm_adjTranspositionMatrix (n : ℕ) :
    (adjTranspositionMatrix n).IsSymm := by
  ext τ σ
  rw [Matrix.transpose_apply, adjTranspositionMatrix_apply, adjTranspositionMatrix_apply]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  change (σ * adjSwap n i = τ) ↔ (τ * adjSwap n i = σ)
  constructor
  · rintro rfl
    rw [mul_assoc, adjSwap_mul_self, mul_one]
  · rintro rfl
    rw [mul_assoc, adjSwap_mul_self, mul_one]

/-- `lazyAdjTranspositionMatrix n` is a symmetric matrix for every $n \in \mathbb{N}$. -/
theorem isSymm_lazyAdjTranspositionMatrix (n : ℕ) :
    (lazyAdjTranspositionMatrix n).IsSymm := by
  ext τ σ
  simp only [Matrix.transpose_apply, lazyAdjTranspositionMatrix_apply, eq_comm (a := σ),
    (isSymm_adjTranspositionMatrix n).apply τ σ]

/-- For $n \ge 2$, `adjTranspositionMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_adjTranspositionMatrix {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticMatrix (adjTranspositionMatrix n) := by
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · rw [adjTranspositionMatrix_apply]
    positivity
  · simp only [adjTranspositionMatrix_apply, ← Finset.mul_sum, ← Nat.cast_sum]
    have hsum :
        (∑ τ : Equiv.Perm (Fin n),
          (Finset.univ.filter fun i : Fin (n - 1) ↦
            σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = τ).card) = n - 1 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin (n - 1))))
        (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (f := fun i : Fin (n - 1) ↦ σ * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hfib
      exact hfib.symm
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - 1)
    rw [hsum, one_div_mul_cancel hpos.ne']

/-- For $n \ge 2$, `lazyAdjTranspositionMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_lazyAdjTranspositionMatrix {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticMatrix (lazyAdjTranspositionMatrix n) := by
  rw [lazyAdjTranspositionMatrix_def]
  exact Matrix.isStochasticMatrix_lazyChain (isStochasticMatrix_adjTranspositionMatrix hn)

/-- For $n \ge 2$, every diagonal entry of `lazyAdjTranspositionMatrix n` is at least $1 / 2$. -/
theorem half_le_diag_lazyAdjTranspositionMatrix {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (1 / 2 : ℝ) ≤ lazyAdjTranspositionMatrix n σ σ := by
  simp only [lazyAdjTranspositionMatrix_apply, ↓reduceIte]
  have hnn : 0 ≤ adjTranspositionMatrix n σ σ :=
    (isStochasticMatrix_adjTranspositionMatrix hn).nonneg σ σ
  linarith

/-- The uniform distribution on `Equiv.Perm (Fin n)` satisfies detailed balance for
`adjTranspositionMatrix n`. -/
theorem isReversibleMeasure_adjTranspositionMatrix_uniformDist (n : ℕ) :
    IsReversibleMeasure (adjTranspositionMatrix n) (uniformDist (Equiv.Perm (Fin n))) := by
  intro σ τ
  simp only [uniformDist_apply]
  rw [(isSymm_adjTranspositionMatrix n).apply τ σ]

/-- The uniform distribution on `Equiv.Perm (Fin n)` satisfies detailed balance for
`lazyAdjTranspositionMatrix n`. -/
theorem isReversibleMeasure_lazyAdjTranspositionMatrix_uniformDist (n : ℕ) :
    IsReversibleMeasure (lazyAdjTranspositionMatrix n) (uniformDist (Equiv.Perm (Fin n))) := by
  rw [lazyAdjTranspositionMatrix_def]
  exact Matrix.isReversibleMeasure_lazyChain
    (isReversibleMeasure_adjTranspositionMatrix_uniformDist n)

/-- For $n \ge 2$, the uniform distribution on `Equiv.Perm (Fin n)` is stationary for
`lazyAdjTranspositionMatrix n`. -/
theorem isStationaryMeasure_lazyAdjTranspositionMatrix_uniformDist {n : ℕ} (hn : 2 ≤ n) :
    IsStationaryMeasure (lazyAdjTranspositionMatrix n) (uniformDist (Equiv.Perm (Fin n))) :=
  (isReversibleMeasure_lazyAdjTranspositionMatrix_uniformDist n).isStationaryMeasure
    (isStochasticMatrix_lazyAdjTranspositionMatrix hn)

end BasicProperties

/-! ### 2. Irreducibility and primitivity for $n \ge 2$ -/

section IrreducibilityAndPrimitivity

private lemma adjTranspositionMatrix_mul_adjSwap_pos {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    0 < adjTranspositionMatrix n σ (σ * adjSwap n i) := by
  rw [adjTranspositionMatrix_apply]
  have hpos : (0 : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := by
    have hnat : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    exact one_div_pos.mpr hnat
  have hmem : i ∈ Finset.univ.filter fun j : Fin (n - 1) ↦
      σ * Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ = σ * adjSwap n i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hcard : (0 : ℝ) < ((Finset.univ.filter fun j : Fin (n - 1) ↦
      σ * Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ = σ * adjSwap n i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
  exact mul_pos hpos hcard

private lemma swap_eq_conj_of_lt {n : ℕ} {a c b : Fin n} (hac : a.val < c.val) (hcb : c.val
    < b.val) :
    Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
  have hab : a ≠ b := Fin.ne_of_val_ne (by omega)
  have hac_ne : a ≠ c := Fin.ne_of_val_ne (by omega)
  have hcb_ne : c ≠ b := Fin.ne_of_val_ne (by omega)
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma hasAccess_adjTranspositionMatrix_mul_swap_of_lt {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (σ : Equiv.Perm (Fin n)) (a b : Fin n),
      b.val = a.val + d → 1 ≤ d →
      Matrix.HasAccess (adjTranspositionMatrix n) σ (σ * Equiv.swap a b)
  | 0, _, _, _, _, hd => by omega
  | 1, σ, a, b, hab, _ => by
    have hi : a.val < n - 1 := by omega
    have hswap : Equiv.swap a b = adjSwap n ⟨a.val, hi⟩ := by
      rw [show b = ⟨a.val + 1, by omega⟩ from Fin.ext hab]
      rfl
    rw [hswap]
    exact Matrix.hasAccess_of_pos (adjTranspositionMatrix_mul_adjSwap_pos hn σ ⟨a.val, hi⟩)
  | d + 2, σ, a, b, hab, _ => by
    have hnn := (isStochasticMatrix_adjTranspositionMatrix hn).nonneg
    let i : Fin (n - 1) := ⟨a.val + d + 1, by omega⟩
    let c : Fin n := ⟨i.val, by omega⟩
    have hac : a.val < c.val := by dsimp [c, i]; omega
    have hcb : c.val < b.val := by dsimp [c, i]; omega
    have hb : b = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hcb_adj : Equiv.swap c b = adjSwap n i := by
      rw [hb]
      rfl
    have h1 : Matrix.HasAccess (adjTranspositionMatrix n) σ (σ * Equiv.swap c b) := by
      rw [hcb_adj]
      exact Matrix.hasAccess_of_pos (adjTranspositionMatrix_mul_adjSwap_pos hn σ i)
    have h2 : Matrix.HasAccess (adjTranspositionMatrix n)
        (σ * Equiv.swap c b) ((σ * Equiv.swap c b) * Equiv.swap a c) :=
      hasAccess_adjTranspositionMatrix_mul_swap_of_lt hn (d + 1) (σ * Equiv.swap c b) a c
        (by dsimp [c, i]; omega) (by omega)
    have h3 : Matrix.HasAccess (adjTranspositionMatrix n)
        ((σ * Equiv.swap c b) * Equiv.swap a c)
        (((σ * Equiv.swap c b) * Equiv.swap a c) * Equiv.swap c b) := by
      have hpos := adjTranspositionMatrix_mul_adjSwap_pos hn
        ((σ * Equiv.swap c b) * Equiv.swap a c) i
      rw [← hcb_adj] at hpos
      exact Matrix.hasAccess_of_pos hpos
    have hcomb := (h1.trans hnn h2).trans hnn h3
    rw [show ((σ * Equiv.swap c b) * Equiv.swap a c) * Equiv.swap c b =
      σ * (Equiv.swap c b * Equiv.swap a c * Equiv.swap c b) by simp only [mul_assoc]] at hcomb
    rwa [← swap_eq_conj_of_lt hac hcb] at hcomb

private lemma hasAccess_adjTranspositionMatrix_self {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Matrix.HasAccess (adjTranspositionMatrix n) σ σ := by
  have hnn := (isStochasticMatrix_adjTranspositionMatrix hn).nonneg
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  have h1 : Matrix.HasAccess (adjTranspositionMatrix n) σ (σ * adjSwap n i₀) :=
    Matrix.hasAccess_of_pos (adjTranspositionMatrix_mul_adjSwap_pos hn σ i₀)
  have h2 : Matrix.HasAccess (adjTranspositionMatrix n)
      (σ * adjSwap n i₀) ((σ * adjSwap n i₀) * adjSwap n i₀) :=
    Matrix.hasAccess_of_pos (adjTranspositionMatrix_mul_adjSwap_pos hn (σ * adjSwap n i₀) i₀)
  have hcomb := h1.trans hnn h2
  rwa [mul_assoc, adjSwap_mul_self, mul_one] at hcomb

private lemma hasAccess_adjTranspositionMatrix_mul_swap {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    Matrix.HasAccess (adjTranspositionMatrix n) σ (σ * Equiv.swap a b) := by
  rcases lt_trichotomy a.val b.val with hab | hab | hba
  · exact hasAccess_adjTranspositionMatrix_mul_swap_of_lt hn (b.val - a.val) σ a b
      (by omega) (by omega)
  · have heq : a = b := Fin.ext hab
    subst heq
    simp only [Equiv.swap_self]
    exact hasAccess_adjTranspositionMatrix_self hn σ
  · rw [Equiv.swap_comm]
    exact hasAccess_adjTranspositionMatrix_mul_swap_of_lt hn (a.val - b.val) σ b a
      (by omega) (by omega)

/-- For $n \ge 2$, the adjacent transposition walk matrix `adjTranspositionMatrix n` is
irreducible. -/
theorem isIrreducible_adjTranspositionMatrix {n : ℕ} (hn : 2 ≤ n) :
    (adjTranspositionMatrix n).IsIrreducible := by
  have hnn := (isStochasticMatrix_adjTranspositionMatrix hn).nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hmul : ∀ (π σ : Equiv.Perm (Fin n)),
      Matrix.HasAccess (adjTranspositionMatrix n) σ (σ * π) := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one =>
      intro σ
      simp only [mul_one]
      exact hasAccess_adjTranspositionMatrix_self hn σ
    | swap_mul π a b _ ih =>
      intro σ
      rw [← mul_assoc]
      exact (hasAccess_adjTranspositionMatrix_mul_swap hn σ a b).trans hnn
        (ih (σ * Equiv.swap a b))
  intro σ τ
  have h := hmul (σ⁻¹ * τ) σ
  rwa [mul_inv_cancel_left] at h

/-- For $n \ge 2$, the lazy adjacent transposition walk matrix `lazyAdjTranspositionMatrix n` is
primitive. -/
theorem isPrimitive_lazyAdjTranspositionMatrix {n : ℕ} (hn : 2 ≤ n) :
    (lazyAdjTranspositionMatrix n).IsPrimitive := by
  rw [lazyAdjTranspositionMatrix_def]
  exact Matrix.isPrimitive_lazyChain_of_isIrreducible (isIrreducible_adjTranspositionMatrix hn)

end IrreducibilityAndPrimitivity

/-! ### 3. Spectral positivity, Wilson's mixing pillar, and relaxation-time corollary -/

section SpectralAndWilson

/-- For $n \ge 2$, the real spectrum of `lazyAdjTranspositionMatrix n` is nonnegative, so its
second-largest eigenvalue modulus equals its second-largest real eigenvalue. -/
theorem secondEigenvalueAbs_lazyAdjTranspositionMatrix_eq {n : ℕ} (hn : 2 ≤ n) :
    (lazyAdjTranspositionMatrix n).secondEigenvalueAbs =
      (lazyAdjTranspositionMatrix n).secondEigenvalue := by
  have hne : 1 < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm]
    exact Nat.lt_of_lt_of_le (by decide : 1 < Nat.factorial 2)
      (Nat.factorial_le (by simp [hn]))
  have _ : Nontrivial (Equiv.Perm (Fin n)) := Fintype.one_lt_card_iff_nontrivial.mp hne
  have hP := isStochasticMatrix_adjTranspositionMatrix hn
  have hrev := isReversibleMeasure_adjTranspositionMatrix_uniformDist n
  have hπ_prob : IsProbDist (uniformDist (Equiv.Perm (Fin n))) :=
    isProbDist_uniformDist (Equiv.Perm (Fin n))
  have hπ_pos : ∀ σ : Equiv.Perm (Fin n), 0 < uniformDist (Equiv.Perm (Fin n)) σ := fun σ ↦ by
    rw [uniformDist_apply, inv_pos]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
  rw [lazyAdjTranspositionMatrix_def]
  exact Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg
    (Matrix.isStochasticMatrix_lazyChain hP) (Matrix.isReversibleMeasure_lazyChain hrev)
    hπ_prob hπ_pos (fun r hr ↦ Matrix.nonneg_of_mem_spectrum_lazyChain hP hrev hπ_prob hπ_pos hr)

/-- **Wilson's Adjacent Transposition Mixing-Time Theorem** (D. B. Wilson, *Ann. Appl. Probab.*
**14** (2004), no. 1, 274–325): there exists a universal constant $C > 0$ such that for all
$n \ge 2$, the $\frac{1}{2}$-lazy adjacent transposition shuffle on
$\mathrm{Equiv.Perm}\,(\mathrm{Fin}\,n)$ mixes to total-variation distance $1 / 4$ in at most
$C n^3 \log n$ steps. -/
theorem lazy_adjTransposition_mixing :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      ((lazyAdjTranspositionMatrix n).mixingTime
        (uniformDist (Equiv.Perm (Fin n))) (1 / 4) : ℝ) ≤
        C * (n : ℝ) ^ 3 * Real.log n := by
  refine ⟨4, by norm_num, fun {n} hn ↦ ?_⟩
  have hP : lazyAdjTranspositionMatrix n = PaperLib.Probability.lazySwapMatrix n := by
    ext σ τ
    simp only [lazyAdjTranspositionMatrix_apply, adjTranspositionMatrix_apply,
      PaperLib.Probability.lazySwapMatrix_def, Matrix.of_apply,
      PaperLib.Probability.swapAdj_def]
  exact PaperLib.Probability.mixingTime_lazyAdjTranspositionMatrix_le hn hP
    (isProbDist_uniformDist _) (isStationaryMeasure_lazyAdjTranspositionMatrix_uniformDist hn)

/-- Relaxation-time upper bound with explicit additive constant: for the constant $C > 0$ from
`lazy_adjTransposition_mixing`, every $n \ge 2$ satisfies
$\tau_{\mathrm{rel}} \le 1 + (C / \log 2)\,n^3 \log n$. -/
theorem relaxationTime_lazyAdjTranspositionMatrix_le_one_add :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      (lazyAdjTranspositionMatrix n).relaxationTime ≤
        1 + (C / Real.log 2) * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨C, hC, hmix⟩ := lazy_adjTransposition_mixing
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  have hP := isStochasticMatrix_lazyAdjTranspositionMatrix hn
  have hPrim := isPrimitive_lazyAdjTranspositionMatrix hn
  have hrev := isReversibleMeasure_lazyAdjTranspositionMatrix_uniformDist n
  have hπ_prob : IsProbDist (uniformDist (Equiv.Perm (Fin n))) :=
    isProbDist_uniformDist (Equiv.Perm (Fin n))
  have hlow := Matrix.relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime
    hP hPrim hrev hπ_prob (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num] at hlow
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : (lazyAdjTranspositionMatrix n).relaxationTime - 1 ≤
      (C * (n : ℝ) ^ 3 * Real.log n) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (hlow.trans (hmix hn))
  linarith [show (C * (n : ℝ) ^ 3 * Real.log n) / Real.log 2 =
    (C / Real.log 2) * (n : ℝ) ^ 3 * Real.log n by ring]

/-- **Relaxation-Time Bound for Lazy Adjacent Transpositions**: there exists a universal constant
$C > 0$ such that for all $n \ge 2$, the spectral relaxation time of `lazyAdjTranspositionMatrix n`
satisfies $\tau_{\mathrm{rel}} \le C n^3 \log n$. -/
theorem relaxationTime_lazyAdjTranspositionMatrix_le :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      (lazyAdjTranspositionMatrix n).relaxationTime ≤
        C * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨C, hC, hle⟩ := relaxationTime_lazyAdjTranspositionMatrix_le_one_add
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / 4 + C / Real.log 2, by positivity, fun {n} hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcube : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (n : ℝ) ^ 3 := by gcongr
  have hlogn : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn_real)
  have hone : (1 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 * Real.log n := by nlinarith
  have hstep := hle hn
  linarith [show (1 / 4 + C / Real.log 2) * (n : ℝ) ^ 3 * Real.log n =
    (1 / 4 : ℝ) * (n : ℝ) ^ 3 * Real.log n + (C / Real.log 2) * (n : ℝ) ^ 3 * Real.log n by ring]

/-- **Second-Eigenvalue Spectral Gap Bound for Lazy Adjacent Transpositions**: there exists a
universal constant $C > 0$ such that for all $n \ge 2$,
$(1 - \lambda_2(\mathrm{lazyAdjTranspositionMatrix}\,n))^{-1} \le C n^3 \log n$. -/
theorem inv_one_sub_secondEigenvalue_lazyAdjTranspositionMatrix_le :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      1 / (1 - (lazyAdjTranspositionMatrix n).secondEigenvalue) ≤
        C * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨C, hC, hrel⟩ := relaxationTime_lazyAdjTranspositionMatrix_le
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  have hbd := hrel hn
  rw [Matrix.relaxationTime_def, Matrix.absSpectralGap_def,
    secondEigenvalueAbs_lazyAdjTranspositionMatrix_eq hn] at hbd
  exact hbd

end SpectralAndWilson

/-! ### 4. Unconditional base-case and sharpness theorems under standard Lean axioms -/

section StandardAxiomWitnesses

private def swapFinTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma one_ne_swapFinTwo : (1 : Equiv.Perm (Fin 2)) ≠ swapFinTwo := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp [swapFinTwo] at h0

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = swapFinTwo := by
  have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
  rcases h0 with h00 | h01
  · left
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      omega
    ext x
    fin_cases x <;> simp [h00, h1]
  · right
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      omega
    ext x
    fin_cases x <;> simp [swapFinTwo, h01, h1]

private def permFinTwoEquiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun k := if k = 0 then 1 else swapFinTwo
  invFun σ := if σ = 1 then 0 else 1
  left_inv k := by
    fin_cases k
    · simp
    · simp [one_ne_swapFinTwo.symm]
  right_inv σ := by
    rcases perm_fin_two_cases σ with rfl | rfl
    · simp
    · simp [one_ne_swapFinTwo.symm]

private lemma card_perm_fin_two : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

private lemma adjTranspositionMatrix_two_apply (σ τ : Equiv.Perm (Fin 2)) :
    adjTranspositionMatrix 2 σ τ = if σ = τ then 0 else 1 := by
  rw [adjTranspositionMatrix_apply]
  have hswap_eq : ∀ i : Fin (2 - 1),
      Equiv.swap (⟨i.val, by omega⟩ : Fin 2) ⟨i.val + 1, by omega⟩ = swapFinTwo := by
    intro ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  simp_rw [hswap_eq]
  have hiff : σ * swapFinTwo = τ ↔ σ ≠ τ := by
    have h01 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := one_ne_swapFinTwo
    rcases perm_fin_two_cases σ with rfl | rfl <;>
      rcases perm_fin_two_cases τ with rfl | rfl <;>
      simp [swapFinTwo, h01, h01.symm]
  by_cases hστ : σ = τ
  · subst hστ
    have h01 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := one_ne_swapFinTwo
    rcases perm_fin_two_cases σ with rfl | rfl <;>
      simp [swapFinTwo, h01, h01.symm]
  · have heq : σ * swapFinTwo = τ := hiff.mpr hστ
    simp [hστ, heq]

private lemma lazyAdjTranspositionMatrix_two_apply (σ τ : Equiv.Perm (Fin 2)) :
    lazyAdjTranspositionMatrix 2 σ τ = 1 / 2 := by
  rw [lazyAdjTranspositionMatrix_apply, adjTranspositionMatrix_two_apply]
  split_ifs <;> norm_num

/-- Base-case mixing-time witness under standard Lean axioms: for $n = 2$, the lazy adjacent
transposition shuffle mixes to $1 / 4$ in $1$ step and satisfies $t_{\mathrm{mix}}(1/4) \le
8 \log 2$. -/
theorem mixingTime_lazyAdjTranspositionMatrix_two :
    (lazyAdjTranspositionMatrix 2).mixingTime
        (uniformDist (Equiv.Perm (Fin 2))) (1 / 4) = 1 ∧
      ((lazyAdjTranspositionMatrix 2).mixingTime
        (uniformDist (Equiv.Perm (Fin 2))) (1 / 4) : ℝ) ≤ 8 * Real.log 2 := by
  let P := lazyAdjTranspositionMatrix 2
  let π := uniformDist (Equiv.Perm (Fin 2))
  have hπ : ∀ σ, π σ = 1 / 2 := fun σ ↦ by
    simp [π, uniformDist_apply, card_perm_fin_two]
  have hP1 : P.maxTvDist π 1 ≤ 1 / 4 := by
    refine Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_
    have hrow : ν ᵥ* P ^ 1 = π := by
      ext τ
      simp only [P, pow_one, Matrix.vecMul, dotProduct, lazyAdjTranspositionMatrix_two_apply,
        ← Finset.sum_mul, hν.sum_eq_one, one_mul, hπ τ]
    rw [hrow, tvDistVec_self]
    norm_num
  have hmix_le : P.mixingTime π (1 / 4) ≤ 1 := Matrix.mixingTime_le_of_le hP1
  have hmix_pos : ¬ P.mixingTime π (1 / 4) < 1 := by
    intro hlt
    have hstoch := isStochasticMatrix_lazyAdjTranspositionMatrix (n := 2) le_rfl
    have hstat := isStationaryMeasure_lazyAdjTranspositionMatrix_uniformDist (n := 2) le_rfl
    have hprob : IsProbDist π := isProbDist_uniformDist _
    have hmem := (isPrimitive_lazyAdjTranspositionMatrix (n := 2) le_rfl).maxTvDist_mixingTime_le
      hstoch hstat hprob (by norm_num : (0 : ℝ) < 1 / 4)
    change P.maxTvDist π (P.mixingTime π (1 / 4)) ≤ 1 / 4 at hmem
    rw [Nat.lt_one_iff.mp hlt, Matrix.maxTvDist_eq_sup'] at hmem
    have h1 := (Finset.le_sup'
      (f := fun σ ↦ tvDistVec ((P ^ 0) σ) π) (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))).trans
      hmem
    have htv0 : tvDistVec ((P ^ 0) (1 : Equiv.Perm (Fin 2))) π = 1 / 2 := by
      rw [tvDistVec_apply]
      have hsum :
          (∑ σ : Equiv.Perm (Fin 2), |(P ^ 0) 1 σ - π σ|) =
          ∑ k : Fin 2, |(P ^ 0) 1 (permFinTwoEquiv k) - π (permFinTwoEquiv k)| :=
        (Fintype.sum_equiv permFinTwoEquiv _ _ fun _ ↦ rfl).symm
      rw [hsum, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [permFinTwoEquiv, Equiv.coe_fn_mk, ↓reduceIte, h10, pow_zero, Matrix.one_apply, hπ,
        ite_eq_right one_ne_swapFinTwo]
      norm_num
    linarith
  have hmix_eq : P.mixingTime π (1 / 4) = 1 := by omega
  refine ⟨hmix_eq, ?_⟩
  rw [hmix_eq, Nat.cast_one]
  linarith [half_le_log_two]

private lemma adjTranspositionMatrix_two_sq : adjTranspositionMatrix 2 ^ 2 = 1 := by
  ext σ τ
  rw [pow_two, Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ ρ : Equiv.Perm (Fin 2),
        adjTranspositionMatrix 2 σ ρ * adjTranspositionMatrix 2 ρ τ) =
      ∑ k : Fin 2, adjTranspositionMatrix 2 σ (permFinTwoEquiv k) *
        adjTranspositionMatrix 2 (permFinTwoEquiv k) τ :=
    (Fintype.sum_equiv permFinTwoEquiv _ _ fun _ ↦ rfl).symm
  rw [hsum, Fin.sum_univ_two]
  simp only [permFinTwoEquiv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    adjTranspositionMatrix_two_apply]
  rcases perm_fin_two_cases σ with rfl | rfl <;>
    rcases perm_fin_two_cases τ with rfl | rfl <;>
    simp [one_ne_swapFinTwo, one_ne_swapFinTwo.symm]

/-- Sharpness counterexample dropping laziness at $n = 2$: every odd power of
`adjTranspositionMatrix 2` has $(1, 1)$-entry equal to $0$. -/
theorem pow_odd_adjTranspositionMatrix_two_one_one (k : ℕ) :
    (adjTranspositionMatrix 2 ^ (2 * k + 1)) 1 1 = 0 := by
  rw [pow_add, pow_mul, adjTranspositionMatrix_two_sq, one_pow, Matrix.one_mul, pow_one,
    adjTranspositionMatrix_two_apply]
  simp

/-- Sharpness counterexample dropping laziness at $n = 2$: the non-lazy adjacent transposition
walk has constant total-variation distance $1 / 2$ from the uniform distribution for all
$t \in \mathbb{N}$ due to its period-$2$ parity obstruction. -/
theorem maxTvDist_adjTranspositionMatrix_two (t : ℕ) :
    (adjTranspositionMatrix 2).maxTvDist (uniformDist (Equiv.Perm (Fin 2))) t = 1 / 2 := by
  let P := adjTranspositionMatrix 2
  let π := uniformDist (Equiv.Perm (Fin 2))
  have hπ : ∀ σ, π σ = 1 / 2 := fun σ ↦ by
    simp [π, uniformDist_apply, card_perm_fin_two]
  have hrow (σ : Equiv.Perm (Fin 2)) : tvDistVec ((P ^ t) σ) π = 1 / 2 := by
    rw [tvDistVec_apply]
    have hsum :
        (∑ τ : Equiv.Perm (Fin 2), |(P ^ t) σ τ - π τ|) =
        ∑ k : Fin 2, |(P ^ t) σ (permFinTwoEquiv k) - π (permFinTwoEquiv k)| :=
      (Fintype.sum_equiv permFinTwoEquiv _ _ fun _ ↦ rfl).symm
    rw [hsum, Fin.sum_univ_two]
    simp only [permFinTwoEquiv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, hπ]
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : P ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul, show P ^ 2 = 1 from adjTranspositionMatrix_two_sq, one_pow]
      rw [hev]
      rcases perm_fin_two_cases σ with rfl | rfl <;>
        simp [Matrix.one_apply, one_ne_swapFinTwo, one_ne_swapFinTwo.symm] <;>
        norm_num
    · have hodd : P ^ (2 * k + 1) = P := by
        rw [pow_add, pow_mul, show P ^ 2 = 1 from adjTranspositionMatrix_two_sq, one_pow,
          Matrix.one_mul, pow_one]
      rw [hodd]
      dsimp only [P]
      rw [adjTranspositionMatrix_two_apply, adjTranspositionMatrix_two_apply]
      rcases perm_fin_two_cases σ with rfl | rfl
      · simp [one_ne_swapFinTwo]
        norm_num
      · simp [one_ne_swapFinTwo.symm]
        norm_num
  change P.maxTvDist π t = 1 / 2
  rw [Matrix.maxTvDist_eq_sup']
  simp_rw [hrow]
  exact Finset.sup'_const Finset.univ_nonempty _

end StandardAxiomWitnesses

end ProbabilityTheory

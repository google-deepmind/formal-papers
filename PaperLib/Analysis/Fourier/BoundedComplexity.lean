module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval

import PaperLib.Analysis.Fourier.FiniteAlphabetRecurrence
import PaperLib.Analysis.Fourier.LittlewoodL1
import PaperLib.Analysis.Fourier.SignChangeAnnihilator
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Bounded-Complexity Decomposition of Trigonometric Polynomials

Integer-coefficient trigonometric polynomials `Fourier.trigCosSinEval N A B θ`, intervalwise
$D$-periodicity `Fourier.IsPeriodicOnInterval`, an unconditional proof under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Sahasrabudhe's (2019) bounded-complexity theorem
`Fourier.sahasrabudhe_boundedComplexity` with its pattern-extraction, pure-cosine, and
complex-exponential real-part corollaries, and base-case and hypothesis-sharpness theorems.

## Main declarations

* `Fourier.trigCosSinEval`, `Fourier.trigCosSinEval_def`, `Fourier.trigCosSinEval_apply`,
  `Fourier.continuous_trigCosSinEval`, `Fourier.trigCosSinEval_zero`,
  `Fourier.trigCosSinEval_cosine`, `Fourier.trigCosSinEval_eq_re_expSum`: evaluation, continuity,
  and special forms of integer-coefficient trigonometric polynomials.
* `Fourier.IsPeriodicOnInterval`, `Fourier.isPeriodicOnInterval_def`,
  `Fourier.isPeriodicOnInterval_iff`, `Fourier.isPeriodicOnInterval_iff_exists_pattern`,
  `Fourier.exists_pattern_mem_of_isPeriodicOnInterval`: intervalwise $D$-periodicity and residue
  pattern representations.
* `Fourier.sahasrabudhe_boundedComplexity`: Sahasrabudhe's (2019) bounded-complexity theorem,
  proved unconditionally under standard Lean axioms via sign-change annihilators, the
  McGehee–Pigno–Smith $L^1$ lower bound, and finite-alphabet two-sided linear recurrences.
* `Fourier.sahasrabudhe_boundedComplexity_patterns`,
  `Fourier.sahasrabudhe_boundedComplexity_cosine`,
  `Fourier.sahasrabudhe_boundedComplexity_re_poly`: consequences for residue patterns, pure cosine
  polynomials, and real parts of complex exponential sums.
* `Fourier.exists_periodicPartition_small`, `Fourier.trigCosSinEval_two_add_cos_ne_zero`,
  `Fourier.trigCosSinEval_two_add_cos_rootSet_eq_empty`,
  `Fourier.trigCosSinEval_two_add_cos_rootSet_encard_le_zero`: base-case partition and zero-free
  witness theorems under standard Lean axioms.
* `Fourier.not_exists_periodicPartition_linear_witness`,
  `Fourier.not_sahasrabudhe_boundedComplexity_without_finite_R`,
  `Fourier.not_exists_periodicPartition_mod_succ`,
  `Fourier.not_sahasrabudhe_boundedComplexity_without_root_bound`: hypothesis-sharpness
  counterexamples under standard Lean axioms showing necessity of both the finite coefficient
  alphabet $R$ and the root bound $d$.

## References

* Benjamin Bedert, *On the zeros of reciprocal Littlewood polynomials*, arXiv:2312.04454 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Fourier

/-! ### 1. Trigonometric Polynomials and Intervalwise Periodicity -/

section Core

/-- Evaluates the integer-coefficient trigonometric polynomial
$\sum_{n=0}^N A(n)\cos(n\theta) + \sum_{n=1}^N B(n)\sin(n\theta)$ at $\theta \in \mathbb{R}$. -/
noncomputable def trigCosSinEval (N : ℕ) (A B : ℕ → ℤ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ) +
    ∑ n ∈ Finset.Icc 1 N, (B n : ℝ) * Real.sin (n * θ)

/-- Function-level definitional formula for `Fourier.trigCosSinEval`. -/
theorem trigCosSinEval_def (N : ℕ) (A B : ℕ → ℤ) :
    trigCosSinEval N A B = fun θ : ℝ ↦
      ∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ) +
        ∑ n ∈ Finset.Icc 1 N, (B n : ℝ) * Real.sin (n * θ) :=
  rfl

/-- Pointwise evaluation formula for `Fourier.trigCosSinEval`. -/
@[simp, grind =]
theorem trigCosSinEval_apply (N : ℕ) (A B : ℕ → ℤ) (θ : ℝ) :
    trigCosSinEval N A B θ =
      ∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ) +
        ∑ n ∈ Finset.Icc 1 N, (B n : ℝ) * Real.sin (n * θ) :=
  rfl

/-- Continuity of `Fourier.trigCosSinEval N A B` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_trigCosSinEval (N : ℕ) (A B : ℕ → ℤ) :
    Continuous (trigCosSinEval N A B) := by
  rw [trigCosSinEval_def]
  fun_prop

/-- Degree-zero evaluation of `Fourier.trigCosSinEval`: only the constant cosine mode $A(0)$
contributes. -/
theorem trigCosSinEval_zero (A B : ℕ → ℤ) (θ : ℝ) :
    trigCosSinEval 0 A B θ = (A 0 : ℝ) := by
  rw [trigCosSinEval_apply]
  simp

/-- Pure cosine specialization (`B = 0`) of `Fourier.trigCosSinEval`. -/
theorem trigCosSinEval_cosine (N : ℕ) (A : ℕ → ℤ) (θ : ℝ) :
    trigCosSinEval N A 0 θ = ∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ) := by
  simp

/-- Bridge between `Fourier.trigCosSinEval N A 0 θ` and the real part of the complex exponential
polynomial $\sum_{n=0}^N A(n) e^{i n \theta}$. -/
theorem trigCosSinEval_eq_re_expSum (N : ℕ) (A : ℕ → ℤ) (θ : ℝ) :
    trigCosSinEval N A 0 θ =
      (∑ n ∈ Finset.range (N + 1), (A n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)).re := by
  rw [trigCosSinEval_cosine, Complex.re_sum, Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have harg : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_intCast (A n), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Predicate asserting that an integer sequence $A \colon \mathbb{N} \to \mathbb{Z}$ is
$D$-periodic on the half-open index interval $[a, b)$, meaning $A(n + D) = A(n)$ whenever both
$n$ and $n + D$ belong to $[a, b)$. -/
def IsPeriodicOnInterval (D a b : ℕ) (A : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, a ≤ n → n + D < b → A (n + D) = A n

/-- Definitional unfolding of `Fourier.IsPeriodicOnInterval`. -/
theorem isPeriodicOnInterval_def (D a b : ℕ) (A : ℕ → ℤ) :
    IsPeriodicOnInterval D a b A = ∀ n : ℕ, a ≤ n → n + D < b → A (n + D) = A n :=
  rfl

/-- Characterization lemma for `Fourier.IsPeriodicOnInterval`. -/
@[simp, grind =]
theorem isPeriodicOnInterval_iff (D a b : ℕ) (A : ℕ → ℤ) :
    IsPeriodicOnInterval D a b A ↔ ∀ n : ℕ, a ≤ n → n + D < b → A (n + D) = A n :=
  Iff.rfl

private def intervalPattern (D a b : ℕ) (A : ℕ → ℤ) (dflt : ℤ) (m : Fin D) : ℤ :=
  let n₀ := a + (m.val + D - a % D) % D
  if n₀ < b then A n₀ else dflt

private lemma mod_sub_eq_mod_add_sub {D a n : ℕ} (hD : 0 < D) (han : a ≤ n) :
    (n % D + D - a % D) % D = (n - a) % D := by
  have ha_lt : a % D < D := Nat.mod_lt a hD
  have hna_lt : (n - a) % D < D := Nat.mod_lt (n - a) hD
  have hn_eq : n = a + (n - a) := (Nat.add_sub_cancel' han).symm
  have hn_mod : n % D = (a % D + (n - a) % D) % D := by
    conv_lhs => rw [hn_eq, Nat.add_mod]
  by_cases hsum : a % D + (n - a) % D < D
  · rw [Nat.mod_eq_of_lt hsum] at hn_mod
    rw [hn_mod]
    have hsub : a % D + (n - a) % D + D - a % D = (n - a) % D + D := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hna_lt]
  · have hle : D ≤ a % D + (n - a) % D := le_of_not_gt hsum
    have hsub_lt : a % D + (n - a) % D - D < D := by omega
    have hmod2 : (a % D + (n - a) % D) % D = a % D + (n - a) % D - D := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod2] at hn_mod
    rw [hn_mod]
    have hsub : a % D + (n - a) % D - D + D - a % D = (n - a) % D := by omega
    rw [hsub, Nat.mod_eq_of_lt hna_lt]

private lemma eq_add_mod_of_isPeriodicOnInterval {D a b : ℕ} (hD : 0 < D) {A : ℕ → ℤ}
    (hper : IsPeriodicOnInterval D a b A) :
    ∀ n : ℕ, a ≤ n → n < b → A n = A (a + (n - a) % D) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro han hnb
    by_cases hlt : n - a < D
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' han]
    · have hle : D ≤ n - a := le_of_not_gt hlt
      have hn'_lt : n - D < n := Nat.sub_lt (by omega) hD
      have han' : a ≤ n - D := by omega
      have hn'b : n - D < b := by omega
      have hstep : A ((n - D) + D) = A (n - D) := hper (n - D) han' (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hstep
      rw [hstep, ih (n - D) hn'_lt han' hn'b]
      have hmod_sub : (n - D - a) % D = (n - a) % D := by
        have heq : n - a = (n - D - a) + D := by omega
        rw [heq, Nat.add_mod_right]
      rw [hmod_sub]

/-- Extracts a residue pattern $\varepsilon \colon \mathrm{Fin}\,D \to \mathbb{Z}$ with all values
in $R$ representing a $D$-periodic sequence $A$ on $[a, b)$, provided $0 < D$, $A([a, b)) \subseteq
R$, and $R$ has a default element `dflt ∈ R`. -/
theorem exists_pattern_mem_of_isPeriodicOnInterval {D a b : ℕ} (hD : 0 < D) {A : ℕ → ℤ}
    (hper : IsPeriodicOnInterval D a b A) {R : Finset ℤ} {dflt : ℤ} (hdflt : dflt ∈ R)
    (hmem : ∀ n : ℕ, a ≤ n → n < b → A n ∈ R) :
    ∃ ε : Fin D → ℤ,
      (∀ m : Fin D, ε m ∈ R) ∧
      ∀ n : ℕ, a ≤ n → n < b → A n = ε ⟨n % D, Nat.mod_lt n hD⟩ := by
  refine ⟨intervalPattern D a b A dflt, ?_, ?_⟩
  · intro m
    dsimp only [intervalPattern]
    split_ifs with hlt
    · exact hmem _ (Nat.le_add_right a _) hlt
    · exact hdflt
  · intro n han hnb
    dsimp only [intervalPattern]
    rw [mod_sub_eq_mod_add_sub hD han]
    have hlt_b : a + (n - a) % D < b := by
      have hle : (n - a) % D ≤ n - a := Nat.mod_le (n - a) D
      omega
    simp only [hlt_b, ↓reduceIte]
    exact eq_add_mod_of_isPeriodicOnInterval hD hper n han hnb

/-- For $0 < D$, `IsPeriodicOnInterval D a b A` is equivalent to the existence of a residue
pattern $\varepsilon \colon \mathrm{Fin}\,D \to \mathbb{Z}$ matching $A(n)$ via $n \bmod D$ on
$[a, b)$. -/
theorem isPeriodicOnInterval_iff_exists_pattern {D a b : ℕ} (hD : 0 < D) (A : ℕ → ℤ) :
    IsPeriodicOnInterval D a b A ↔
      ∃ ε : Fin D → ℤ, ∀ n : ℕ, a ≤ n → n < b → A n = ε ⟨n % D, Nat.mod_lt n hD⟩ := by
  constructor
  · intro hper
    refine ⟨intervalPattern D a b A 0, fun n han hnb ↦ ?_⟩
    dsimp only [intervalPattern]
    rw [mod_sub_eq_mod_add_sub hD han]
    have hlt_b : a + (n - a) % D < b := by
      have hle : (n - a) % D ≤ n - a := Nat.mod_le (n - a) D
      omega
    simp only [hlt_b, ↓reduceIte]
    exact eq_add_mod_of_isPeriodicOnInterval hD hper n han hnb
  · rintro ⟨ε, hε⟩ n han hnDb
    have hnb : n < b := by omega
    have hanD : a ≤ n + D := by omega
    rw [hε (n + D) hanD hnDb, hε n han hnb]
    congr 1
    exact Fin.ext (Nat.add_mod_right n D)

end Core

/-! ### 2. Sahasrabudhe's Bounded-Complexity Theorem and Corollaries -/

section SahasrabudheTheorem

open PaperLib.Fourier

private lemma trigCosSinEval_periodic (N : ℕ) (A B : ℕ → ℤ) :
    Function.Periodic (trigCosSinEval N A B) (2 * Real.pi) := fun θ ↦ by
  have harg : ∀ n : ℕ, (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + (n : ℤ) * (2 * Real.pi) :=
    fun n ↦ by push_cast; ring
  simp only [trigCosSinEval_apply]
  congr 1
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [harg n, Real.cos_add_int_mul_two_pi]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [harg n, Real.sin_add_int_mul_two_pi]

private noncomputable def trigCoeffs (N : ℕ) (A B : ℕ → ℤ) (n : ℤ) : ℂ :=
  if n = 0 then (A 0 : ℂ)
  else if 1 ≤ n ∧ n ≤ (N : ℤ) then ((A n.toNat : ℂ) - (B n.toNat : ℂ) * Complex.I) / 2
  else if -(N : ℤ) ≤ n ∧ n ≤ -1 then ((A (-n).toNat : ℂ) + (B (-n).toNat : ℂ) * Complex.I) / 2
  else 0

private lemma trigCoeffs_eq_zero_of_not_mem (N : ℕ) (A B : ℕ → ℤ) {n : ℤ}
    (hn : n ∉ Finset.Icc (-(N : ℤ)) N) : trigCoeffs N A B n = 0 := by
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  dsimp only [trigCoeffs]
  split_ifs <;> first | rfl | omega

private lemma trigCoeffs_of_pos (N : ℕ) (A B : ℕ → ℤ) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ N) :
    trigCoeffs N A B (n : ℤ) = ((A n : ℂ) - (B n : ℂ) * Complex.I) / 2 := by
  have hne : n ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℤ) := ⟨by omega, by omega⟩
  simp [trigCoeffs, hne, h1]

private lemma norm_trigCoeffs_le {N M_R : ℕ} {A B : ℕ → ℤ}
    (hA : ∀ n ≤ N, (A n).natAbs ≤ M_R)
    (hB : ∀ n ∈ Finset.Icc 1 N, (B n).natAbs ≤ M_R) (n : ℤ) :
    ‖trigCoeffs N A B n‖ ≤ (M_R : ℝ) := by
  have hni : ∀ z : ℤ, ‖(z : ℂ)‖ = (z.natAbs : ℝ) := fun z ↦ by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hpair : ∀ k, 1 ≤ k → k ≤ N →
      ‖((A k : ℂ) - (B k : ℂ) * Complex.I) / 2‖ ≤ (M_R : ℝ) ∧
      ‖((A k : ℂ) + (B k : ℂ) * Complex.I) / 2‖ ≤ (M_R : ℝ) := fun k hk1 hk2 ↦ by
    have hAk : ‖(A k : ℂ)‖ ≤ (M_R : ℝ) := by rw [hni]; exact_mod_cast hA k hk2
    have hBk : ‖(B k : ℂ) * Complex.I‖ ≤ (M_R : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, hni]
      exact_mod_cast hB k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    rw [norm_div, norm_div, Complex.norm_ofNat]
    exact ⟨by linarith [norm_sub_le (A k : ℂ) ((B k : ℂ) * Complex.I)],
      by linarith [norm_add_le (A k : ℂ) ((B k : ℂ) * Complex.I)]⟩
  dsimp only [trigCoeffs]
  split_ifs with h0 hpos hneg
  · rw [hni]; exact_mod_cast hA 0 (Nat.zero_le N)
  · exact (hpair n.toNat (by omega) (by omega)).1
  · exact (hpair (-n).toNat (by omega) (by omega)).2
  · simp

private lemma trigCosSinEval_eq_expSum (N : ℕ) (A B : ℕ → ℤ) (θ : ℝ) :
    (trigCosSinEval N A B θ : ℂ) =
      expSum (Finset.Icc (-(N : ℤ)) N) (trigCoeffs N A B) θ := by
  have hunion : Finset.Icc (-(N : ℤ)) N =
      insert 0 (Finset.Icc (1 : ℤ) N ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) N) (Finset.Icc (-(N : ℤ)) (-1)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have h0not : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) N ∪ Finset.Icc (-(N : ℤ)) (-1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [expSum_apply, hunion, Finset.sum_insert h0not, Finset.sum_union hdisj]
  have h0term : trigCoeffs N A B 0 * Complex.exp ((0 : ℤ) * (θ : ℂ) * Complex.I) = (A 0 : ℂ) := by
    simp [trigCoeffs]
  have hpos :
      (∑ n ∈ Finset.Icc (1 : ℤ) N, trigCoeffs N A B n * Complex.exp ((n : ℂ) * θ * Complex.I)) =
        ∑ k ∈ Finset.Icc 1 N,
          ((A k : ℂ) - (B k : ℂ) * Complex.I) / 2 * Complex.exp ((k : ℂ) * θ * Complex.I) := by
    refine (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun n hn ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn
        exact ⟨n.toNat, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk; rw [trigCoeffs_of_pos N A B hk.1 hk.2, Int.cast_natCast])
      ).symm
  have hneg :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (-1),
          trigCoeffs N A B n * Complex.exp ((n : ℂ) * θ * Complex.I)) =
        ∑ k ∈ Finset.Icc 1 N,
          ((A k : ℂ) + (B k : ℂ) * Complex.I) / 2 * Complex.exp (-(k : ℂ) * θ * Complex.I) := by
    refine (Finset.sum_nbij (fun k : ℕ ↦ -(k : ℤ))
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun n hn ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn
        exact ⟨(-n).toNat, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
          by dsimp only; omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        have hne : -(k : ℤ) ≠ 0 := by omega
        have hnotpos : ¬ ((1 : ℤ) ≤ -(k : ℤ) ∧ -(k : ℤ) ≤ (N : ℤ)) := by omega
        have hneg' : -(N : ℤ) ≤ -(k : ℤ) ∧ -(k : ℤ) ≤ -1 := ⟨by omega, by omega⟩
        simp only [trigCoeffs, hne, hnotpos, hneg', and_self, ↓reduceIte, neg_neg,
          Int.toNat_natCast, Int.cast_neg, Int.cast_natCast])).symm
  rw [h0term, hpos, hneg, ← Finset.sum_add_distrib]
  have hlhs_split :
      (∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ)) =
        (A 0 : ℝ) + ∑ n ∈ Finset.Icc 1 N, (A n : ℝ) * Real.cos (n * θ) := by
    have hdiff : Finset.Icc 0 N \ Finset.Icc 1 N = {0} := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [← Finset.sum_sdiff (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
      (f := fun n ↦ (A n : ℝ) * Real.cos (n * θ)), hdiff, Finset.sum_singleton]
    simp
  rw [trigCosSinEval_apply, hlhs_split, add_assoc]
  push_cast
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.cos, Complex.sin,
    show -((k : ℂ) * (θ : ℂ)) * Complex.I = -(k : ℂ) * (θ : ℂ) * Complex.I by ring]
  ring

private lemma expSum_convolve_Icc {A₁ A₂ B₁ B₂ : ℤ} {a b : ℤ → ℂ}
    (hb : ∀ k, k ∉ Finset.Icc B₁ B₂ → b k = 0) (θ : ℝ) :
    expSum (Finset.Icc (A₁ + B₁) (A₂ + B₂))
        (fun n ↦ ∑ j ∈ Finset.Icc A₁ A₂, a j * b (n - j)) θ =
      expSum (Finset.Icc A₁ A₂) a θ * expSum (Finset.Icc B₁ B₂) b θ := by
  simp only [expSum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]
  have hrew :
      (∑ n ∈ Finset.Icc (A₁ + B₁) (A₂ + B₂),
          a j * b (n - j) * Complex.exp ((n : ℂ) * θ * Complex.I)) =
        ∑ k ∈ Finset.Icc (A₁ + B₁ - j) (A₂ + B₂ - j),
          a j * Complex.exp ((j : ℂ) * θ * Complex.I) *
            (b k * Complex.exp ((k : ℂ) * θ * Complex.I)) :=
    Finset.sum_nbij (fun n ↦ n - j)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k + j, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩)
      (fun n _ ↦ by
        have hexp : Complex.exp ((n : ℂ) * θ * Complex.I) =
            Complex.exp ((j : ℂ) * θ * Complex.I) *
              Complex.exp (((n - j : ℤ) : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring)
  rw [hrew]
  exact (Finset.sum_subset (fun k hk ↦ by simp only [Finset.mem_Icc] at hj hk ⊢; omega)
    (fun k _ hk ↦ by rw [hb k hk, zero_mul, mul_zero])).symm

private lemma expSum_diff_shift {N Q : ℕ} {f : ℤ → ℂ}
    (hf : ∀ k, k ∉ Finset.Icc (-(N : ℤ)) N → f k = 0) (θ : ℝ) :
    expSum (Finset.Icc (-(N : ℤ)) ((N : ℤ) + Q)) (fun n ↦ f (n - Q) - f n) θ =
      (Complex.exp ((Q : ℂ) * θ * Complex.I) - 1) *
        expSum (Finset.Icc (-(N : ℤ)) N) f θ := by
  by_cases hQ : Q = 0
  · subst hQ; simp [expSum_apply]
  let a : ℤ → ℂ := fun j ↦ if j = (Q : ℤ) then 1 else if j = 0 then -1 else 0
  have hsub : ({(0 : ℤ), (Q : ℤ)} : Finset ℤ) ⊆ Finset.Icc (0 : ℤ) Q := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢; omega
  have hconv := expSum_convolve_Icc (A₁ := 0) (A₂ := (Q : ℤ)) (a := a) hf θ
  have hIcc1 : Finset.Icc ((0 : ℤ) + -(N : ℤ)) ((Q : ℤ) + (N : ℤ)) =
      Finset.Icc (-(N : ℤ)) ((N : ℤ) + Q) := by congr 1 <;> ring
  have ha_sum : expSum (Finset.Icc (0 : ℤ) Q) a θ = Complex.exp ((Q : ℂ) * θ * Complex.I) - 1 := by
    rw [expSum_apply, ← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [a, hx.1, hx.2]), Finset.sum_pair (by omega : (0 : ℤ) ≠ (Q : ℤ))]
    simp only [a, show (0 : ℤ) ≠ (Q : ℤ) by omega, ↓reduceIte, Int.cast_zero, Int.cast_natCast,
      zero_mul, Complex.exp_zero, mul_one, one_mul]
    ring
  have hfn : ∀ n : ℤ, (∑ j ∈ Finset.Icc (0 : ℤ) Q, a j * f (n - j)) = f (n - Q) - f n := fun n ↦ by
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [a, hx.1, hx.2]), Finset.sum_pair (by omega : (0 : ℤ) ≠ (Q : ℤ))]
    simp only [a, show (0 : ℤ) ≠ (Q : ℤ) by omega, ↓reduceIte, sub_zero, one_mul, neg_one_mul]
    ring
  simp only [hIcc1, hfn, ha_sum] at hconv
  exact hconv

private lemma l1_upper_bound_convolved {N Q m M_R : ℕ} {σ : ℝ} (hσ : |σ| = 1)
    {α : Fin (2 * m) → ℝ} {A B : ℕ → ℤ}
    (hnonneg : ∀ θ : ℝ, 0 ≤ signAnnihilator σ m α θ * trigCosSinEval N A B θ)
    (hA : ∀ n ≤ N, (A n).natAbs ≤ M_R)
    (hB : ∀ n ∈ Finset.Icc 1 N, (B n).natAbs ≤ M_R) :
    let fhat := trigCoeffs N A B
    let uhat : ℤ → ℂ := fun n ↦ fhat (n - Q) - fhat n
    let hhat : ℤ → ℂ := fun n ↦
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, signAnnihilatorCoeffs σ m α j * uhat (n - j)
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖expSum (Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m)) hhat θ‖ ≤
      2 * (2 : ℝ) ^ m * (M_R : ℝ) := by
  intro fhat uhat hhat
  have hf_supp : ∀ k, k ∉ Finset.Icc (-(N : ℤ)) N → fhat k = 0 :=
    fun k hk ↦ trigCoeffs_eq_zero_of_not_mem N A B hk
  have hu_supp : ∀ k, k ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) + Q) → uhat k = 0 := fun k hk ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    simp [uhat, hf_supp (k - Q) (by simp only [Finset.mem_Icc]; omega),
      hf_supp k (by simp only [Finset.mem_Icc]; omega)]
  have hP : ∀ θ : ℝ, expSum (Finset.Icc (-(m : ℤ)) m) (signAnnihilatorCoeffs σ m α) θ =
      (signAnnihilator σ m α θ : ℂ) := fun θ ↦ by rw [signAnnihilator_eq_expSum, expSum_apply]
  have hpt : ∀ θ : ℝ,
      ‖expSum (Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m)) hhat θ‖ ≤
        2 * (signAnnihilator σ m α θ * trigCosSinEval N A B θ) := fun θ ↦ by
    have hIcc : Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m) =
        Finset.Icc (-(m : ℤ) + -(N : ℤ)) ((m : ℤ) + ((N : ℤ) + Q)) := by congr 1 <;> ring
    have hh_eq : expSum (Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m)) hhat θ =
        (Complex.exp ((Q : ℂ) * θ * Complex.I) - 1) *
          ((signAnnihilator σ m α θ * trigCosSinEval N A B θ : ℝ) : ℂ) := by
      rw [hIcc, expSum_convolve_Icc hu_supp θ, expSum_diff_shift hf_supp θ,
        ← trigCosSinEval_eq_expSum N A B θ, hP θ, Complex.ofReal_mul]; ring
    rw [hh_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg θ)]
    have hexp : ‖Complex.exp ((Q : ℂ) * θ * Complex.I)‖ = 1 := by
      rw [show (Q : ℂ) * (θ : ℂ) * Complex.I = (((Q : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he : ‖Complex.exp ((Q : ℂ) * θ * Complex.I) - 1‖ ≤ 2 := by
      linarith [norm_sub_le (Complex.exp ((Q : ℂ) * θ * Complex.I)) (1 : ℂ), norm_one (α := ℂ)]
    exact mul_le_mul_of_nonneg_right he (hnonneg θ)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hmono :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖expSum (Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m)) hhat θ‖ ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          2 * (signAnnihilator σ m α θ * trigCosSinEval N A B θ) :=
    intervalIntegral.integral_mono_on hpi.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ _ ↦ hpt θ)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_le :
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖expSum (Finset.Icc (-(N : ℤ) - m) ((N : ℤ) + Q + m)) hhat θ‖ ≤
        2 * ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, signAnnihilator σ m α θ * trigCosSinEval N A B θ) := by
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi.le)
    linarith
  let conv : ℤ → ℂ := fun n ↦
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, signAnnihilatorCoeffs σ m α j * fhat (n - j)
  have havg_eq :
      (((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            signAnnihilator σ m α θ * trigCosSinEval N A B θ : ℝ) : ℂ) = conv 0 := by
    have hfc := fourierCoeff_expSum (Finset.Icc (-(m : ℤ) + -(N : ℤ)) ((m : ℤ) + N)) conv 0
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ) + -(N : ℤ)) ((m : ℤ) + N) := by
      simp only [Finset.mem_Icc]; omega
    simp only [h0mem, ↓reduceIte, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero,
      mul_one] at hfc
    rw [← hfc, show (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          signAnnihilator σ m α θ * trigCosSinEval N A B θ : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((signAnnihilator σ m α θ * trigCosSinEval N A B θ : ℝ) : ℂ) by
      rw [intervalIntegral.integral_ofReal]; push_cast; rfl]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [expSum_convolve_Icc hf_supp θ, ← trigCosSinEval_eq_expSum N A B θ, hP θ,
        Complex.ofReal_mul]
  have havg_le :
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            signAnnihilator σ m α θ * trigCosSinEval N A B θ ≤
        (2 : ℝ) ^ m * (M_R : ℝ) := by
    have hre := congrArg Complex.re havg_eq
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    calc (conv 0).re
        ≤ ‖conv 0‖ := Complex.re_le_norm (conv 0)
      _ ≤ ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
            ‖signAnnihilatorCoeffs σ m α j * fhat (0 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ‖signAnnihilatorCoeffs σ m α j‖ * (M_R : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (norm_trigCoeffs_le hA hB (0 - j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.Icc (-(m : ℤ)) m, ‖signAnnihilatorCoeffs σ m α j‖) * (M_R : ℝ) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ m * (M_R : ℝ) :=
            mul_le_mul_of_nonneg_right (sum_norm_signAnnihilatorCoeffs_le hσ m α)
              (Nat.cast_nonneg M_R)
  linarith

private lemma signAnnihilator_eq_of_eq {σ₁ σ₂ : ℝ} {m₁ m₂ : ℕ}
    (hσ : σ₁ = σ₂) (hm : m₁ = m₂) (α₁ : Fin (2 * m₁) → ℝ) (α₂ : Fin (2 * m₂) → ℝ)
    (hα : ∀ i : Fin (2 * m₂), α₂ i = α₁ ⟨i.val, by omega⟩) (θ : ℝ) :
    signAnnihilator σ₂ m₂ α₂ θ = signAnnihilator σ₁ m₁ α₁ θ := by
  subst hσ; subst hm; rw [funext hα]

private lemma exists_subseq_const_and_tendsto {d : ℕ} (f : ℕ → ℝ → ℝ)
    (hf_cont : ∀ k, Continuous (f k))
    (hf_per : ∀ k, Function.Periodic (f k) (2 * Real.pi))
    (hf_roots : ∀ k, {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f k θ = 0}.encard ≤ d) :
    ∃ (m : ℕ) (σ : ℝ) (α_lim : Fin (2 * m) → ℝ) (φ : ℕ → ℕ) (α_sub : ℕ → Fin (2 * m) → ℝ),
      2 * m ≤ d ∧ (σ = 1 ∨ σ = -1) ∧ StrictMono φ ∧
      Filter.Tendsto α_sub Filter.atTop (nhds α_lim) ∧
      ∀ r θ, 0 ≤ signAnnihilator σ m (α_sub r) θ * f (φ r) θ := by
  classical
  have hex : ∀ k, ∃ (m : ℕ) (σ : ℝ) (α : Fin (2 * m) → ℝ),
      2 * m ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ i, α i ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) ∧
      (∀ θ : ℝ, 0 ≤ signAnnihilator σ m α θ * f k θ) :=
    fun k ↦ exists_signAnnihilator_mul_nonneg (hf_cont k) (hf_per k) (hf_roots k)
  let m_seq : ℕ → ℕ := fun k ↦ (hex k).choose
  let σ_seq : ℕ → ℝ := fun k ↦ (hex k).choose_spec.choose
  let α_seq : ∀ k, Fin (2 * m_seq k) → ℝ := fun k ↦ (hex k).choose_spec.choose_spec.choose
  have hspec : ∀ k, 2 * m_seq k ≤ d ∧ (σ_seq k = 1 ∨ σ_seq k = -1) ∧
      (∀ i, α_seq k i ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) ∧
      (∀ θ : ℝ, 0 ≤ signAnnihilator (σ_seq k) (m_seq k) (α_seq k) θ * f k θ) :=
    fun k ↦ (hex k).choose_spec.choose_spec.choose_spec
  let tag : ℕ → Fin (d + 1) × Bool := fun k ↦
    (⟨m_seq k, by have := (hspec k).1; omega⟩, decide (σ_seq k = 1))
  obtain ⟨⟨m_fin, b⟩, hinf⟩ := Finite.exists_infinite_fiber tag
  have hstep : ∀ n : ℕ, ∃ k : ℕ, n < k ∧ tag k = (m_fin, b) := fun n ↦ by
    obtain ⟨k, hk_mem, hk_not⟩ :=
      (Set.infinite_coe_iff.mp hinf).exists_notMem_finset (Finset.range (n + 1))
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk_mem
    simp only [Finset.mem_range, not_lt] at hk_not
    exact ⟨k, by omega, hk_mem⟩
  let φ₁ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep prev).choose)
  have hφ₁_mono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n ↦ (hstep (φ₁ n)).choose_spec.1
  have hφ₁_tag : ∀ n, tag (φ₁ n) = (m_fin, b) := fun n ↦ by
    cases n with
    | zero => exact (hstep 0).choose_spec.2
    | succ n => exact (hstep (φ₁ n)).choose_spec.2
  let m : ℕ := m_fin.val
  let σ : ℝ := if b then 1 else -1
  have hm_eq : ∀ n, m_seq (φ₁ n) = m := fun n ↦ by
    simpa [tag, m] using congrArg (fun p : Fin (d + 1) × Bool ↦ p.1.val) (hφ₁_tag n)
  have hσ_eq : ∀ n, σ_seq (φ₁ n) = σ := fun n ↦ by
    have h := congrArg Prod.snd (hφ₁_tag n)
    simp only [tag] at h
    rcases (hspec (φ₁ n)).2.1 with h1 | h2
    · have hb : b = true := by simpa [h1] using h.symm
      simp [σ, hb, h1]
    · have hne : σ_seq (φ₁ n) ≠ 1 := by linarith
      have hb : b = false := by simpa [hne] using h.symm
      simp [σ, hb, h2]
  let β : ℕ → Fin (2 * m) → ℝ := fun n i ↦
    α_seq (φ₁ n) ⟨i.val, by rw [hm_eq n]; exact i.isLt⟩
  obtain ⟨α_lim, _, φ₂, hφ₂_mono, hα_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin (2 * m) ↦ isCompact_Icc).tendsto_subseq
      (fun n i _ ↦ (hspec (φ₁ n)).2.2.1 _)
  refine ⟨m, σ, α_lim, φ₁ ∘ φ₂, β ∘ φ₂, by rw [← hm_eq 0]; exact (hspec (φ₁ 0)).1,
    by cases b <;> simp [σ], hφ₁_mono.comp hφ₂_mono, hα_lim, fun r θ ↦ ?_⟩
  have hEq := signAnnihilator_eq_of_eq (hσ_eq (φ₂ r)) (hm_eq (φ₂ r))
    (α_seq (φ₁ (φ₂ r))) (β (φ₂ r)) (fun _ ↦ rfl) θ
  rw [Function.comp_apply, Function.comp_apply, hEq]
  exact (hspec (φ₁ (φ₂ r))).2.2.2 θ

private lemma sum_Icc_neg_eq_sum_fin (m : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f j =
      ∑ i : Fin (2 * m + 1), f ((m : ℤ) - (i.val : ℤ)) :=
  (Finset.sum_nbij (fun i : Fin (2 * m + 1) ↦ (m : ℤ) - (i.val : ℤ))
    (fun i _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by dsimp only at h; exact Fin.ext (by omega))
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨⟨Int.toNat ((m : ℤ) - j), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma exists_gap_and_threshold {m : ℕ} {σ : ℝ} {α_lim : Fin (2 * m) → ℝ}
    {α_sub : ℕ → Fin (2 * m) → ℝ}
    (hα : Filter.Tendsto α_sub Filter.atTop (nhds α_lim)) (ℬ : Finset ℂ) :
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧
      (∀ v : Fin (2 * m + 1) → ℬ,
        (∑ i : Fin (2 * m + 1),
          signAnnihilatorCoeffs σ m α_lim ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)) = 0 ∨
        δ ≤ ‖∑ i : Fin (2 * m + 1),
          signAnnihilatorCoeffs σ m α_lim ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)‖) ∧
      (∀ r ≥ R₀, ∀ v : Fin (2 * m + 1) → ℬ,
        ‖(∑ i : Fin (2 * m + 1),
            signAnnihilatorCoeffs σ m (α_sub r) ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)) -
          (∑ i : Fin (2 * m + 1),
            signAnnihilatorCoeffs σ m α_lim ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ))‖ < δ / 2) := by
  classical
  let L : (Fin (2 * m) → ℝ) → (Fin (2 * m + 1) → ℬ) → ℂ := fun α v ↦
    ∑ i : Fin (2 * m + 1), signAnnihilatorCoeffs σ m α ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)
  let V : Finset (Fin (2 * m + 1) → ℬ) := Finset.univ.filter (fun v ↦ L α_lim v ≠ 0)
  obtain ⟨δ, hδ_pos, hδ_gap⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin (2 * m + 1) → ℬ, L α_lim v = 0 ∨ δ ≤ ‖L α_lim v‖ := by
    by_cases hV : V.Nonempty
    · refine ⟨V.inf' hV (fun v ↦ ‖L α_lim v‖),
        by rw [Finset.lt_inf'_iff]; exact fun v hv ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hv).2,
        fun v ↦ by
          by_cases hv0 : L α_lim v = 0
          · exact Or.inl hv0
          · exact Or.inr (Finset.inf'_le (fun w ↦ ‖L α_lim w‖)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩))⟩
    · exact ⟨1, zero_lt_one, fun v ↦ Or.inl (by
        by_contra hv0; exact hV ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩⟩)⟩
  have hR : ∀ v : Fin (2 * m + 1) → ℬ,
      ∃ R : ℕ, ∀ r ≥ R, ‖L (α_sub r) v - L α_lim v‖ < δ / 2 := fun v ↦ by
    have hcont : ∀ s : Finset (Fin (2 * m + 1)),
        Continuous (fun α : Fin (2 * m) → ℝ ↦
          ∑ i ∈ s, signAnnihilatorCoeffs σ m α ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : Fin (2 * m) → ℝ ↦ (0 : ℂ)))
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_signAnnihilatorCoeffs σ m ((m : ℤ) - (a.val : ℤ))).mul
          continuous_const).add ih
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp
      ((hcont Finset.univ).continuousAt.tendsto.comp hα) (δ / 2) (by linarith)
    exact ⟨R, fun r hr ↦ by simpa [dist_eq_norm] using hR r hr⟩
  let R₀ : ℕ := Finset.univ.sup (fun v : Fin (2 * m + 1) → ℬ ↦ (hR v).choose)
  exact ⟨δ, R₀, hδ_pos, hδ_gap, fun r hr v ↦ (hR v).choose_spec r
    (le_trans (Finset.le_sup (f := fun w ↦ (hR w).choose) (Finset.mem_univ v)) hr)⟩

private lemma exists_uniform_card_bound_of_harmonic {c C : ℝ} (hc : 0 < c) {R₀ : ℕ}
    {card_seq : ℕ → ℕ}
    (hbdd : ∀ r ≥ R₀, c * (∑ k ∈ Finset.Icc 1 (card_seq r), (1 : ℝ) / (k : ℝ)) ≤ C) :
    ∃ K_max : ℕ, ∀ r ≥ R₀, card_seq r ≤ K_max := by
  have hhar : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) =
      ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) := fun n ↦
    (Finset.sum_nbij (fun i : ℕ ↦ i + 1)
      (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)).symm
  obtain ⟨K_max, hK⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (Filter.eventually_gt_atTop (C / c)))
  refine ⟨K_max, fun r hr ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hsum_le : ∑ k ∈ Finset.Icc 1 K_max, (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 (card_seq r), (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_of_lt hgt))
      fun _ _ _ ↦ by positivity
  have hlt : C / c < ∑ k ∈ Finset.Icc 1 (card_seq r), (1 : ℝ) / (k : ℝ) :=
    lt_of_lt_of_le (by rw [hhar]; exact hK K_max le_rfl) hsum_le
  linarith [(div_lt_iff₀' hc).mp hlt, hbdd r hr]

/-- **Sahasrabudhe bounded-complexity theorem for trigonometric polynomials**: for every finite
integer coefficient set $R \subset \mathbb{Z}$ and root bound $d \in \mathbb{N}$, there exists a
complexity bound $D \ge 2$ such that every trigonometric polynomial `trigCosSinEval N A B` with
coefficients $A(n) \in R$ ($0 \le n \le N$) and $B(n) \in R$ ($1 \le n \le N$) having at most $d$
zeros in $[0, 2\pi]$ admits a partition $0 = s_0 < s_1 < \dots < s_L = N + 1$ with $1 \le L < D$
such that $A$ is $D$-periodic on each $[s_j, s_{j+1})$ and $B$ is $D$-periodic on each
$[s_j, s_{j+1}) \cap [1, \infty)$.

Reference: J. Sahasrabudhe, *Counting zeros of cosine polynomials: on a problem of Littlewood*,
Adv. Math. **343** (2019), 495–521, Theorem 4. -/
theorem sahasrabudhe_boundedComplexity (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, (2 ≤ D ∧
      ∀ (N : ℕ) (A B : ℕ → ℤ),
        (∀ n ≤ N, A n ∈ R) →
        (∀ n ∈ Finset.Icc 1 N, B n ∈ R) →
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A B θ = 0}.encard ≤ d →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∀ j : Fin L,
              IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A ∧
              ∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + D < s j.succ → B (n + D) = B n) := by
  classical
  by_cases hR : R.Nonempty
  · let M_R : ℕ := R.sup Int.natAbs
    have hMR : ∀ r ∈ R, r.natAbs ≤ M_R := fun r hr ↦ Finset.le_sup (f := Int.natAbs) hr
    let 𝒜 : Finset ℂ := (R ×ˢ R).image (fun x ↦ ((x.1 : ℂ) - (x.2 : ℂ) * Complex.I) / 2)
    let ℬ : Finset ℂ := (𝒜 ×ˢ 𝒜).image (fun x ↦ x.1 - x.2)
    have hℬ_pos : 0 < ℬ.card := by
      obtain ⟨r₀, hr₀⟩ := hR
      have ha : ((r₀ : ℂ) - (r₀ : ℂ) * Complex.I) / 2 ∈ 𝒜 :=
        Finset.mem_image.mpr ⟨(r₀, r₀), Finset.mem_product.mpr ⟨hr₀, hr₀⟩, rfl⟩
      exact Finset.card_pos.mpr
        ⟨0, Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨ha, ha⟩, sub_self _⟩⟩
    let HasPart (D N : ℕ) (A B : ℕ → ℤ) : Prop :=
      ∃ L : ℕ, 1 ≤ L ∧ L < D ∧ ∃ s : Fin (L + 1) → ℕ,
        StrictMono s ∧ s 0 = 0 ∧ s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
        ∀ j : Fin L, IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A ∧
          ∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + D < s j.succ → B (n + D) = B n
    by_contra hno
    have hex_cex : ∀ k : ℕ, ∃ (N : ℕ) (A B : ℕ → ℤ),
        (∀ n ≤ N, A n ∈ R) ∧ (∀ n ∈ Finset.Icc 1 N, B n ∈ R) ∧
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A B θ = 0}.encard ≤ d ∧
        ¬ HasPart (k + 2).factorial N A B := fun k ↦ by
      by_contra h
      apply hno
      refine ⟨(k + 2).factorial, le_trans (by omega) (Nat.self_le_factorial (k + 2)),
        fun N A B hA hB hroots ↦ ?_⟩
      by_contra hnopart
      exact h ⟨N, A, B, hA, hB, hroots, hnopart⟩
    let N_seq : ℕ → ℕ := fun k ↦ (hex_cex k).choose
    let A_seq : ℕ → ℕ → ℤ := fun k ↦ (hex_cex k).choose_spec.choose
    let B_seq : ℕ → ℕ → ℤ := fun k ↦ (hex_cex k).choose_spec.choose_spec.choose
    have hcex : ∀ k, (∀ n ≤ N_seq k, A_seq k n ∈ R) ∧
        (∀ n ∈ Finset.Icc 1 (N_seq k), B_seq k n ∈ R) ∧
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
          trigCosSinEval (N_seq k) (A_seq k) (B_seq k) θ = 0}.encard ≤ d ∧
        ¬ HasPart (k + 2).factorial (N_seq k) (A_seq k) (B_seq k) :=
      fun k ↦ (hex_cex k).choose_spec.choose_spec.choose_spec
    obtain ⟨m, σ, α_lim, φ, α_sub, _, hσ_pm, hφ_mono, hα_tend, hnonneg⟩ :=
      exists_subseq_const_and_tendsto (fun k ↦ trigCosSinEval (N_seq k) (A_seq k) (B_seq k))
        (fun k ↦ continuous_trigCosSinEval (N_seq k) (A_seq k) (B_seq k))
        (fun k ↦ trigCosSinEval_periodic (N_seq k) (A_seq k) (B_seq k))
        (fun k ↦ (hcex k).2.2.1)
    have hσ_abs : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
    let p : ℤ → ℂ := signAnnihilatorCoeffs σ m α_lim
    have hp_top : p (m : ℤ) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_signAnnihilatorCoeffs_top hσ_abs m α_lim]; positivity)
    have hp_bot : p (-(m : ℤ)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_signAnnihilatorCoeffs_bot hσ_abs m α_lim]; positivity)
    let Q : ℕ := (ℬ.card ^ (2 * m)).factorial
    have hQ_pos : 0 < Q := Nat.factorial_pos _
    have hQ_dvd : ∀ q : ℕ, 1 ≤ q → q ≤ ℬ.card ^ (2 * m) → q ∣ Q :=
      fun q hq1 hq2 ↦ Nat.dvd_factorial (by omega) hq2
    let L₀ : ℕ := max (ℬ.card ^ (2 * m) + 2 * m) ((4 * M_R + 2) * Q)
    have hL₀_ge : 1 + 2 * m ≤ L₀ :=
      le_trans (by have := Nat.one_le_pow (2 * m) ℬ.card hℬ_pos; omega) (le_max_left _ _)
    obtain ⟨δ, R₀, hδ_pos, hδ_gap, hR₀⟩ := exists_gap_and_threshold hα_tend ℬ
    let fhat : ℕ → ℤ → ℂ := fun r ↦ trigCoeffs (N_seq (φ r)) (A_seq (φ r)) (B_seq (φ r))
    let uhat : ℕ → ℤ → ℂ := fun r n ↦ fhat r (n - Q) - fhat r n
    let hhat : ℕ → ℤ → ℂ := fun r n ↦
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, signAnnihilatorCoeffs σ m (α_sub r) j * uhat r (n - j)
    let T_set : ℕ → Finset ℕ := fun r ↦
      (Finset.Icc (Q + m + 1) (N_seq (φ r) - m)).filter
        (fun n ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) m, p j * uhat r ((n : ℤ) - j) ≠ 0)
    let S_set : ℕ → Finset ℤ := fun r ↦
      (Finset.Icc (-(N_seq (φ r) : ℤ) - m) ((N_seq (φ r) : ℤ) + Q + m)).filter
        (fun k ↦ hhat r k ≠ 0)
    have huhat_val : ∀ r (x : ℕ), Q + 1 ≤ x → x ≤ N_seq (φ r) →
        uhat r (x : ℤ) =
          ((A_seq (φ r) (x - Q) : ℂ) - (B_seq (φ r) (x - Q) : ℂ) * Complex.I) / 2 -
            ((A_seq (φ r) x : ℂ) - (B_seq (φ r) x : ℂ) * Complex.I) / 2 := fun r x hx1 hx2 ↦ by
      dsimp only [uhat, fhat]
      rw [show ((x : ℤ) - (Q : ℤ)) = ((x - Q : ℕ) : ℤ) by omega,
        trigCoeffs_of_pos _ _ _ (by omega) (by omega), trigCoeffs_of_pos _ _ _ (by omega) hx2]
    have huhat_mem : ∀ r (x : ℕ), Q + 1 ≤ x → x ≤ N_seq (φ r) → uhat r (x : ℤ) ∈ ℬ :=
      fun r x hx1 hx2 ↦ by
        rw [huhat_val r x hx1 hx2]
        have hmemA : ∀ y, 1 ≤ y → y ≤ N_seq (φ r) →
            ((A_seq (φ r) y : ℂ) - (B_seq (φ r) y : ℂ) * Complex.I) / 2 ∈ 𝒜 := fun y hy1 hy2 ↦
          Finset.mem_image.mpr ⟨(A_seq (φ r) y, B_seq (φ r) y),
            Finset.mem_product.mpr ⟨(hcex (φ r)).1 _ hy2,
              (hcex (φ r)).2.1 _ (Finset.mem_Icc.mpr ⟨hy1, hy2⟩)⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr
          ⟨hmemA (x - Q) (by omega) (by omega), hmemA x (by omega) hx2⟩, rfl⟩
    have hT_sub : ∀ r t, t ∈ T_set r → Q + m + 1 ≤ t ∧ t ≤ N_seq (φ r) - m :=
      fun r t ht ↦ Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
    have hgap_vanish : ∀ r (c c' : ℕ), Q + m ≤ c → c' ≤ N_seq (φ r) - m + 1 →
        (∀ t ∈ T_set r, ¬ (c < t ∧ t < c')) → L₀ + 2 ≤ c' - c + 2 * m →
        ∀ x, c + 1 - m ≤ x → x ≤ c' - 1 + m →
          A_seq (φ r) (x - Q) = A_seq (φ r) x ∧ B_seq (φ r) (x - Q) = B_seq (φ r) x := by
      intro r c c' hc hc' hnoT hlong
      have hlt : c + 3 ≤ c' := by omega
      have hN_ge : m + 3 ≤ N_seq (φ r) := by omega
      refine diff_eq_zero_of_linearRecurrence hp_top hp_bot hMR hQ_pos hQ_dvd
        (fun n hn ↦ (hcex (φ r)).1 n (Finset.mem_Icc.mp hn).2) (hcex (φ r)).2.1
        (by omega) (by omega) (by dsimp only [L₀] at hlong ⊢; omega) ?_ ?_
      · intro x hx1 hx2
        rw [← huhat_val r x (by omega) (by omega)]
        exact huhat_mem r x (by omega) (by omega)
      · intro n hn1 hn2
        have hzero : ∑ j ∈ Finset.Icc (-(m : ℤ)) m, p j * uhat r ((n : ℤ) - j) = 0 := by
          by_contra hne
          exact hnoT n (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hne⟩) ⟨by omega, by omega⟩
        rw [← hzero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        rw [← huhat_val r (Int.toNat ((n : ℤ) - j)) (by omega) (by omega),
          show ((Int.toNat ((n : ℤ) - j) : ℕ) : ℤ) = (n : ℤ) - j by omega]
    have hT_norm : ∀ r ≥ R₀, ∀ t ∈ T_set r, δ / 2 ≤ ‖hhat r (t : ℤ)‖ ∧ (t : ℤ) ∈ S_set r := by
      intro r hr t ht
      have ht_icc := hT_sub r t ht
      have ht_hi : t + m ≤ N_seq (φ r) := by omega
      let v : Fin (2 * m + 1) → ℬ := fun i ↦
        ⟨uhat r (((t - m + i.val : ℕ) : ℤ)), huhat_mem r (t - m + i.val) (by omega) (by omega)⟩
      have hidx : ∀ i : Fin (2 * m + 1),
          ((t : ℤ) - ((m : ℤ) - (i.val : ℤ))) = ((t - m + i.val : ℕ) : ℤ) := fun i ↦ by omega
      have hLp : (∑ i : Fin (2 * m + 1),
            signAnnihilatorCoeffs σ m α_lim ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)) =
          ∑ j ∈ Finset.Icc (-(m : ℤ)) m, p j * uhat r ((t : ℤ) - j) := by
        rw [sum_Icc_neg_eq_sum_fin]; exact Finset.sum_congr rfl fun i _ ↦ by simp only [v, p,
          hidx i]
      have hLpr : (∑ i : Fin (2 * m + 1),
            signAnnihilatorCoeffs σ m (α_sub r) ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ)) =
          hhat r (t : ℤ) := by
        dsimp only [hhat]; rw [sum_Icc_neg_eq_sum_fin]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [v, hidx i]
      have hge_δ := (hδ_gap v).resolve_left (by rw [hLp]; exact (Finset.mem_filter.mp ht).2)
      have hdiff := hR₀ r hr v
      rw [hLpr] at hdiff
      have htri := norm_sub_norm_le
        (∑ i : Fin (2 * m + 1),
          signAnnihilatorCoeffs σ m α_lim ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ))
        (∑ i : Fin (2 * m + 1),
          signAnnihilatorCoeffs σ m (α_sub r) ((m : ℤ) - (i.val : ℤ)) * (v i : ℂ))
      rw [norm_sub_rev, hLpr] at htri
      refine ⟨by linarith, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, norm_ne_zero_iff.mp (by linarith)⟩⟩
    have hharmonic : ∀ r ≥ R₀,
        (δ / (120 * ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ))) *
          (∑ k ∈ Finset.Icc 1 (T_set r).card, (1 : ℝ) / (k : ℝ)) ≤
        2 * (2 : ℝ) ^ m * (M_R : ℝ) := fun r hr ↦ by
      have hS_gap : ∀ c c' : ℕ, Q + m + 1 ≤ c → c' ≤ N_seq (φ r) - m + 1 →
          (∀ t ∈ T_set r, ¬ (c < t ∧ t < c')) → L₀ + 2 ≤ c' - c + 2 * m →
          ∀ n : ℕ, c < n → n < c' → (n : ℤ) ∉ S_set r := by
        intro c c' hc hc' hnoT hlong n hn1 hn2 hnS
        have hvan := hgap_vanish r c c' (by omega) hc' hnoT hlong
        have hlt : c + 3 ≤ c' := by omega
        have hN_ge : m + 3 ≤ N_seq (φ r) := by omega
        refine (Finset.mem_filter.mp hnS).2 (Finset.sum_eq_zero fun j hj ↦ ?_)
        simp only [Finset.mem_Icc] at hj
        set x : ℕ := Int.toNat ((n : ℤ) - j)
        have hx_per := hvan x (by omega) (by omega)
        rw [show (n : ℤ) - j = (x : ℤ) by omega, huhat_val r x (by omega) (by omega),
          hx_per.1, hx_per.2, sub_self, mul_zero]
      have hsup_le := support_above_badSet_le
        (fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2) (hT_sub r) hS_gap
      have hmps := mcgehee_pigno_smith_l1_lower_bound_rev (S_set r) (hhat r)
      have hl1_up := l1_upper_bound_convolved (Q := Q) hσ_abs (hnonneg r)
        (fun n hn ↦ hMR _ ((hcex (φ r)).1 n hn)) (fun n hn ↦ hMR _ ((hcex (φ r)).2.1 n hn))
      have hint_eq : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum (S_set r) (hhat r) θ‖ =
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖expSum (Finset.Icc (-(N_seq (φ r) : ℤ) - m) ((N_seq (φ r) : ℤ) + Q + m))
              (hhat r) θ‖ :=
        intervalIntegral.integral_congr fun θ _ ↦ congrArg norm <| by
          simp only [expSum_apply]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkn ↦ ?_
          have hk0 : hhat r k = 0 := by
            by_contra hne; exact hkn (Finset.mem_filter.mpr ⟨hk, hne⟩)
          rw [hk0, zero_mul]
      rw [hint_eq] at hmps
      have hsub_img : (T_set r).image (fun t : ℕ ↦ (t : ℤ)) ⊆ S_set r := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩; exact (hT_norm r hr t ht).2
      have hterm_ge : ∀ t ∈ T_set r,
          (δ / (2 * ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ))) *
              ((1 : ℝ) / ({u ∈ T_set r | t ≤ u}.card : ℝ)) ≤
            ‖hhat r (t : ℤ)‖ / ({w ∈ S_set r | (t : ℤ) ≤ w}.card : ℝ) := fun t ht ↦ by
        have hS_pos : 0 < ({w ∈ S_set r | (t : ℤ) ≤ w}.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr
            ⟨(t : ℤ), Finset.mem_filter.mpr ⟨(hT_norm r hr t ht).2, le_rfl⟩⟩
        have hcard_le : ({w ∈ S_set r | (t : ℤ) ≤ w}.card : ℝ) ≤
            ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ) * ({u ∈ T_set r | t ≤ u}.card : ℝ) := by
          exact_mod_cast hsup_le t ht
        calc (δ / (2 * ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ))) *
              ((1 : ℝ) / ({u ∈ T_set r | t ≤ u}.card : ℝ))
            = (δ / 2) / (((L₀ + Q + 2 * m + 2 : ℕ) : ℝ) *
                ({u ∈ T_set r | t ≤ u}.card : ℝ)) := by ring
          _ ≤ (δ / 2) / ({w ∈ S_set r | (t : ℤ) ≤ w}.card : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hS_pos hcard_le
          _ ≤ ‖hhat r (t : ℤ)‖ / ({w ∈ S_set r | (t : ℤ) ≤ w}.card : ℝ) :=
              div_le_div_of_nonneg_right (hT_norm r hr t ht).1 hS_pos.le
      calc (δ / (120 * ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ))) *
            (∑ k ∈ Finset.Icc 1 (T_set r).card, (1 : ℝ) / (k : ℝ))
          = (1 / 60 : ℝ) * ((δ / (2 * ((L₀ + Q + 2 * m + 2 : ℕ) : ℝ))) *
              ∑ t ∈ T_set r, (1 : ℝ) / ({u ∈ T_set r | t ≤ u}.card : ℝ)) := by
              rw [sum_inv_card_ge_eq_harmonic (T_set r)]; ring
        _ ≤ (1 / 60 : ℝ) * ∑ k ∈ S_set r, ‖hhat r k‖ / ({w ∈ S_set r | k ≤ w}.card : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rw [Finset.mul_sum]
              refine le_trans (Finset.sum_le_sum hterm_ge) ?_
              rw [← Finset.sum_image (f := fun k ↦ ‖hhat r k‖ / ({w ∈ S_set r | k ≤ w}.card : ℝ))
                (g := fun t : ℕ ↦ (t : ℤ)) (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity
        _ ≤ 2 * (2 : ℝ) ^ m * (M_R : ℝ) := le_trans hmps hl1_up
    obtain ⟨K_max, hK_max⟩ := exists_uniform_card_bound_of_harmonic (by positivity) hharmonic
    let r : ℕ := max R₀ (max Q ((Q + 2 * m + 1) + K_max + (K_max + 1) * (L₀ + 2) + 2))
    have hr_le_φ : r ≤ φ r := hφ_mono.id_le r
    have hT_card_le : (T_set r).card ≤ K_max := hK_max r (le_max_left _ _)
    have hD_big : (Q + 2 * m + 1) + (T_set r).card + ((T_set r).card + 1) * (L₀ + 2) <
        (φ r + 2).factorial := by
      have h2 := Nat.mul_le_mul_right (L₀ + 2) (show (T_set r).card + 1 ≤ K_max + 1 by omega)
      have h3 := Nat.self_le_factorial (φ r + 2)
      omega
    exact (hcex (φ r)).2.2.2 <| exists_periodicPartition_of_badSet_card_le hQ_pos
      (Nat.dvd_factorial hQ_pos (by omega))
      (le_trans (by omega) (Nat.self_le_factorial (φ r + 2))) (hT_sub r)
      (fun c c' hc hc' hnoT hlong n hn1 hn2 ↦ by
        have hvan := hgap_vanish r c c' hc hc' hnoT hlong (n + Q) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hvan
        exact ⟨hvan.1.symm, hvan.2.symm⟩) hD_big
  · exact ⟨2, le_rfl, fun N A _ hA _ _ ↦ False.elim (hR ⟨A 0, hA 0 (Nat.zero_le N)⟩)⟩

/-- **Residue-pattern extraction corollary of Sahasrabudhe's bounded-complexity theorem**: under the
hypotheses of `Fourier.sahasrabudhe_boundedComplexity`, on each partition interval $[s_j, s_{j+1})$
the sequences $A$ and $B$ match residue patterns $\varepsilon_A(j), \varepsilon_B(j) \colon
\mathrm{Fin}\,D \to \mathbb{Z}$ taking values in $R$. -/
theorem sahasrabudhe_boundedComplexity_patterns (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, ∃ hD : 2 ≤ D,
      ∀ (N : ℕ) (A B : ℕ → ℤ),
        (∀ n ≤ N, A n ∈ R) →
        (∀ n ∈ Finset.Icc 1 N, B n ∈ R) →
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A B θ = 0}.encard ≤ d →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∃ εA εB : Fin L → Fin D → ℤ,
              (∀ j m, εA j m ∈ R) ∧
              (∀ j m, εB j m ∈ R) ∧
              (∀ j n, s j.castSucc ≤ n → n < s j.succ →
                A n = εA j ⟨n % D, Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two hD)⟩) ∧
              (∀ j n, 1 ≤ n → s j.castSucc ≤ n → n < s j.succ →
                B n = εB j ⟨n % D, Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two hD)⟩) := by
  obtain ⟨D, hD2, hmain⟩ := sahasrabudhe_boundedComplexity R d
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_two hD2
  refine ⟨D, hD2, fun N A B hA hB hroots ↦ ?_⟩
  obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hper⟩ := hmain N A B hA hB hroots
  have hA0 : A 0 ∈ R := hA 0 (Nat.zero_le N)
  have hs_le_end : ∀ j : Fin L, s j.succ ≤ N + 1 := fun j ↦ by
    have hle : j.succ ≤ ⟨L, Nat.lt_succ_self L⟩ := by
      change j.val + 1 ≤ L
      exact j.isLt
    exact (hs_mono.monotone hle).trans_eq hsL
  have hexA : ∀ j : Fin L, ∃ ε : Fin D → ℤ,
      (∀ m : Fin D, ε m ∈ R) ∧
      ∀ n : ℕ, s j.castSucc ≤ n → n < s j.succ →
        A n = ε ⟨n % D, Nat.mod_lt n hDpos⟩ := fun j ↦
    exists_pattern_mem_of_isPeriodicOnInterval hDpos (hper j).1 hA0 fun n _ hnb ↦
      hA n (Nat.lt_succ_iff.mp (lt_of_lt_of_le hnb (hs_le_end j)))
  have hexB : ∀ j : Fin L, ∃ ε : Fin D → ℤ,
      (∀ m : Fin D, ε m ∈ R) ∧
      ∀ n : ℕ, max (s j.castSucc) 1 ≤ n → n < s j.succ →
        B n = ε ⟨n % D, Nat.mod_lt n hDpos⟩ := fun j ↦ by
    refine exists_pattern_mem_of_isPeriodicOnInterval hDpos ?_ hA0 fun n hn1 hnb ↦ ?_
    · intro n hn1 hn2
      exact (hper j).2 n (le_trans (le_max_right _ _) hn1)
        (le_trans (le_max_left _ _) hn1) hn2
    · exact hB n (Finset.mem_Icc.mpr ⟨le_trans (le_max_right _ _) hn1,
        Nat.lt_succ_iff.mp (lt_of_lt_of_le hnb (hs_le_end j))⟩)
  classical
  refine ⟨L, hL1, hLD, s, hs_mono, hs0, hsL,
    fun j ↦ (hexA j).choose, fun j ↦ (hexB j).choose,
    fun j m ↦ (hexA j).choose_spec.1 m,
    fun j m ↦ (hexB j).choose_spec.1 m,
    fun j n hn1 hn2 ↦ (hexA j).choose_spec.2 n hn1 hn2,
    fun j n hn1 hn2 hn3 ↦ (hexB j).choose_spec.2 n (max_le hn2 hn1) hn3⟩

/-- **Pure-cosine specialization of Sahasrabudhe's bounded-complexity theorem**: for every finite
set $R \subset \mathbb{Z}$ and root bound $d \in \mathbb{N}$, there exists $D \ge 2$ such that
every cosine polynomial $\sum_{n=0}^N A(n)\cos(n\theta)$ with $A(n) \in R$ and at most $d$ zeros
in $[0, 2\pi]$ decomposes $[0, N]$ into $1 \le L < D$ intervals on each of which $A$ is
$D$-periodic. -/
theorem sahasrabudhe_boundedComplexity_cosine (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧
      ∀ (N : ℕ) (A : ℕ → ℤ),
        (∀ n ≤ N, A n ∈ R) →
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
          ∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ) = 0}.encard ≤ d →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∀ j : Fin L, IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A := by
  obtain ⟨D, hD2, hmain⟩ := sahasrabudhe_boundedComplexity (insert 0 R) d
  refine ⟨D, hD2, fun N A hA hroots ↦ ?_⟩
  have hroots' :
      {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A 0 θ = 0}.encard ≤ d := by
    simpa only [trigCosSinEval_cosine] using hroots
  obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hper⟩ :=
    hmain N A 0 (fun n hn ↦ Finset.mem_insert_of_mem (hA n hn))
      (fun _ _ ↦ Finset.mem_insert_self 0 R) hroots'
  exact ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, fun j ↦ (hper j).1⟩

/-- **Real-part complex-exponential polynomial corollary of Sahasrabudhe's theorem**: for every
finite set $R \subset \mathbb{Z}$ and root bound $d \in \mathbb{N}$, there exists $D \ge 2$ such
that every polynomial $\theta \mapsto \mathrm{Re}\bigl(\sum_{n=0}^N q(n) e^{i n \theta}\bigr)$
with $q(n) \in R$ and at most $d$ zeros in $[0, 2\pi]$ decomposes $[0, N]$ into $1 \le L < D$
intervals on each of which $q$ matches a residue pattern $\varepsilon(j) \colon \mathrm{Fin}\,D \to
\mathbb{Z}$ taking values in $R$. -/
theorem sahasrabudhe_boundedComplexity_re_poly (R : Finset ℤ) (d : ℕ) :
    ∃ D : ℕ, ∃ hD : 2 ≤ D,
      ∀ (N : ℕ) (q : ℕ → ℤ),
        (∀ n ≤ N, q n ∈ R) →
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
          (∑ n ∈ Finset.range (N + 1),
            (q n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)).re = 0}.encard ≤ d →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∃ ε : Fin L → Fin D → ℤ,
              (∀ j m, ε j m ∈ R) ∧
              ∀ j n, s j.castSucc ≤ n → n < s j.succ →
                q n = ε j ⟨n % D, Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two hD)⟩ := by
  obtain ⟨D, hD2, hcos⟩ := sahasrabudhe_boundedComplexity_cosine R d
  have hDpos : 0 < D := lt_of_lt_of_le Nat.zero_lt_two hD2
  refine ⟨D, hD2, fun N q hq hroots ↦ ?_⟩
  have hroots' :
      {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        ∑ n ∈ Finset.Icc 0 N, (q n : ℝ) * Real.cos (n * θ) = 0}.encard ≤ d := by
    have heq : ∀ θ : ℝ,
        (∑ n ∈ Finset.Icc 0 N, (q n : ℝ) * Real.cos (n * θ)) =
          (∑ n ∈ Finset.range (N + 1),
            (q n : ℂ) * Complex.exp ((n : ℂ) * θ * Complex.I)).re := fun θ ↦ by
      rw [← trigCosSinEval_cosine, trigCosSinEval_eq_re_expSum]
    simpa only [heq] using hroots
  obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hper⟩ := hcos N q hq hroots'
  have hq0 : q 0 ∈ R := hq 0 (Nat.zero_le N)
  have hs_le_end : ∀ j : Fin L, s j.succ ≤ N + 1 := fun j ↦ by
    have hle : j.succ ≤ ⟨L, Nat.lt_succ_self L⟩ := by
      change j.val + 1 ≤ L
      exact j.isLt
    exact (hs_mono.monotone hle).trans_eq hsL
  have hex : ∀ j : Fin L, ∃ ε : Fin D → ℤ,
      (∀ m : Fin D, ε m ∈ R) ∧
      ∀ n : ℕ, s j.castSucc ≤ n → n < s j.succ →
        q n = ε ⟨n % D, Nat.mod_lt n hDpos⟩ := fun j ↦
    exists_pattern_mem_of_isPeriodicOnInterval hDpos (hper j) hq0 fun n _ hnb ↦
      hq n (Nat.lt_succ_iff.mp (lt_of_lt_of_le hnb (hs_le_end j)))
  classical
  refine ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, fun j ↦ (hex j).choose,
    fun j m ↦ (hex j).choose_spec.1 m, fun j n hn1 hn2 ↦ (hex j).choose_spec.2 n hn1 hn2⟩

end SahasrabudheTheorem

/-! ### 3. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma sum_sub_eq_last_sub_zero {L : ℕ} (s : Fin (L + 1) → ℕ) (hs : StrictMono s) :
    ∑ j : Fin L, (s j.succ - s j.castSucc) = s ⟨L, Nat.lt_succ_self L⟩ - s 0 := by
  induction L with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h0, Nat.sub_self, Fin.sum_univ_zero]
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    let s' : Fin (L + 1) → ℕ := fun i ↦ s i.castSucc
    have hs' : StrictMono s' := fun i j hij ↦ hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hih := ih s' hs'
    have hsum_eq :
        (∑ j : Fin L, (s j.castSucc.succ - s j.castSucc.castSucc)) =
          ∑ j : Fin L, (s' j.succ - s' j.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hsum_eq, hih]
    have h0 : s' 0 = s 0 := rfl
    have hL : s' ⟨L, Nat.lt_succ_self L⟩ = s ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ := rfl
    have hcast : (Fin.last L).castSucc =
        ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ := rfl
    have hsucc : (Fin.last L).succ =
        ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ := rfl
    rw [h0, hL, hcast, hsucc]
    have hle1 : s 0 ≤ s ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ :=
      hs.monotone (Fin.zero_le _)
    have hle2 : s ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ ≤
        s ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ := by
      refine hs.monotone ?_
      change L ≤ L + 1
      omega
    omega

private lemma exists_interval_mem {L : ℕ} (s : Fin (L + 1) → ℕ) (hs : StrictMono s)
    (hs0 : s 0 = 0) {x : ℕ} (hx : x < s ⟨L, Nat.lt_succ_self L⟩) :
    ∃ j : Fin L, s j.castSucc ≤ x ∧ x < s j.succ := by
  induction L with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h0, hs0] at hx
    exact absurd hx (Nat.not_lt_zero x)
  | succ L ih =>
    by_cases hmid : s ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ ≤ x
    · exact ⟨⟨L, Nat.lt_succ_self L⟩, hmid, hx⟩
    · have hx' : x < s ⟨L, Nat.lt_succ_of_lt (Nat.lt_succ_self L)⟩ := lt_of_not_ge hmid
      let s' : Fin (L + 1) → ℕ := fun i ↦ s i.castSucc
      have hs' : StrictMono s' := fun i j hij ↦ hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
      obtain ⟨j, hj1, hj2⟩ := ih s' hs' hs0 hx'
      exact ⟨j.castSucc, hj1, hj2⟩

/-- **Base-case periodic partition for $D = N + 2$**: every pair of integer sequences
$A, B \colon \mathbb{N} \to \mathbb{Z}$ admits a partition of $[0, N + 1)$ into $L = N + 1 < N + 2$
unit intervals $[j, j + 1)$, which are vacuously $(N + 2)$-periodic for both $A$ and $B$. -/
theorem exists_periodicPartition_small (N : ℕ) (A B : ℕ → ℤ) :
    ∃ L : ℕ, 1 ≤ L ∧ L < N + 2 ∧
      ∃ s : Fin (L + 1) → ℕ,
        StrictMono s ∧
        s 0 = 0 ∧
        s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
        ∀ j : Fin L,
          IsPeriodicOnInterval (N + 2) (s j.castSucc) (s j.succ) A ∧
          ∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + (N + 2) < s j.succ →
            B (n + (N + 2)) = B n := by
  refine ⟨N + 1, Nat.succ_pos N, Nat.lt_succ_self (N + 1), fun i ↦ i.val,
    Fin.val_strictMono, rfl, rfl, fun j ↦ ⟨?_, ?_⟩⟩
  · intro n hn1 hn2
    change (j.castSucc : ℕ) ≤ n at hn1
    change n + (N + 2) < (j.succ : ℕ) at hn2
    have hsucc : (j.succ : ℕ) = (j.castSucc : ℕ) + 1 := by
      simp [Fin.val_castSucc]
    omega
  · intro n _ hn1 hn2
    change (j.castSucc : ℕ) ≤ n at hn1
    change n + (N + 2) < (j.succ : ℕ) at hn2
    have hsucc : (j.succ : ℕ) = (j.castSucc : ℕ) + 1 := by
      simp [Fin.val_castSucc]
    omega

/-- **Zero-free cosine witness $2 + \cos \theta$**: for $N = 1$, $A(0) = 2$, $A(1) = 1$, and
$B = 0$, the trigonometric polynomial `trigCosSinEval 1 A 0 θ = 2 + cos θ` never vanishes on
$\mathbb{R}$. -/
theorem trigCosSinEval_two_add_cos_ne_zero (θ : ℝ) :
    trigCosSinEval 1 (fun n ↦ if n = 0 then 2 else if n = 1 then 1 else 0) 0 θ ≠ 0 := by
  have heval : trigCosSinEval 1 (fun n ↦ if n = 0 then 2 else if n = 1 then 1 else 0) 0 θ =
      2 + Real.cos θ := by
    rw [trigCosSinEval_cosine]
    have hIcc : Finset.Icc (0 : ℕ) 1 = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num
  rw [heval]
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  linarith

/-- The zero set in $[0, 2\pi]$ of the witness `2 + cos θ` is empty. -/
theorem trigCosSinEval_two_add_cos_rootSet_eq_empty :
    {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
      trigCosSinEval 1 (fun n ↦ if n = 0 then 2 else if n = 1 then 1 else 0) 0 θ = 0} = ∅ := by
  ext θ
  simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hzero⟩
  exact trigCosSinEval_two_add_cos_ne_zero θ hzero

/-- The zero set in $[0, 2\pi]$ of the witness `2 + cos θ` has cardinality at most `0`. -/
theorem trigCosSinEval_two_add_cos_rootSet_encard_le_zero :
    {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
      trigCosSinEval 1 (fun n ↦ if n = 0 then 2 else if n = 1 then 1 else 0) 0 θ = 0}.encard
      ≤ 0 := by
  rw [trigCosSinEval_two_add_cos_rootSet_eq_empty, Set.encard_empty]

private lemma sum_Icc_one_nat_cast (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) = ((N * (N + 1) / 2 : ℕ) : ℝ) := by
  have hnat : (∑ n ∈ Finset.Icc 1 N, n) = N * (N + 1) / 2 := by
    have hrange : (∑ n ∈ Finset.Icc 1 N, n) = ∑ n ∈ Finset.range (N + 1), n := by
      rw [Nat.range_succ_eq_Icc_zero]
      have hsub : Finset.Icc 1 N ⊆ Finset.Icc 0 N := Finset.Icc_subset_Icc_left (Nat.zero_le 1)
      have h0 : Finset.Icc 0 N \ Finset.Icc 1 N = {0} := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        omega
      have hs := Finset.sum_sdiff hsub (f := fun n : ℕ ↦ n)
      rw [h0, Finset.sum_singleton] at hs
      omega
    rw [hrange, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [← Nat.cast_sum, hnat]

/-- **Unbounded-alphabet counterexample witness**: for every $D \ge 2$, taking $N = D^2$ and
$A(n) = \mathbf{1}_{n=0}(N(N+1)/2 + 1) + \mathbf{1}_{n \ge 1} n$ yields a pure cosine polynomial
with zero roots in $[0, 2\pi]$ that admits no partition of $[0, N+1)$ into fewer than $D$
intervals on each of which $A$ is $D$-periodic. -/
theorem not_exists_periodicPartition_linear_witness {D : ℕ} (hD : 2 ≤ D) :
    let N : ℕ := D * D
    let A : ℕ → ℤ := fun n ↦ if n = 0 then ((N * (N + 1) / 2 : ℕ) : ℤ) + 1 else (n : ℤ)
    {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A 0 θ = 0} = ∅ ∧
      ¬ ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
        ∃ s : Fin (L + 1) → ℕ,
          StrictMono s ∧
          s 0 = 0 ∧
          s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
          ∀ j : Fin L, IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A := by
  intro N A
  constructor
  · ext θ
    simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hzero⟩
    have hpos : 1 ≤ trigCosSinEval N A 0 θ := by
      rw [trigCosSinEval_cosine]
      have hsplit : (∑ n ∈ Finset.Icc 0 N, (A n : ℝ) * Real.cos (n * θ)) =
          (A 0 : ℝ) * Real.cos ((0 : ℕ) * θ) +
            ∑ n ∈ Finset.Icc 1 N, (A n : ℝ) * Real.cos (n * θ) := by
        have hsub : Finset.Icc 1 N ⊆ Finset.Icc 0 N := Finset.Icc_subset_Icc_left (Nat.zero_le 1)
        have h0 : Finset.Icc 0 N \ Finset.Icc 1 N = {0} := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
          omega
        rw [← Finset.sum_sdiff hsub (f := fun n ↦ (A n : ℝ) * Real.cos (n * θ)), h0,
          Finset.sum_singleton]
      rw [hsplit]
      have hA0 : (A 0 : ℝ) * Real.cos ((0 : ℕ) * θ) = ((N * (N + 1) / 2 : ℕ) : ℝ) + 1 := by
        simp only [A, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
          Int.cast_add, Int.cast_one, Int.cast_natCast]
      have hsum_eq : (∑ n ∈ Finset.Icc 1 N, (A n : ℝ) * Real.cos (n * θ)) =
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos (n * θ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by
          rw [Finset.mem_Icc] at hn
          omega
        simp only [A, hn0, ↓reduceIte, Int.cast_natCast]
      have hsum_ge : -(∑ n ∈ Finset.Icc 1 N, (n : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.cos (n * θ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcos : -1 ≤ Real.cos (n * θ) := Real.neg_one_le_cos _
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      rw [hA0, hsum_eq]
      rw [sum_Icc_one_nat_cast] at hsum_ge
      linarith
    linarith
  · rintro ⟨L, _, hLD, s, hs_mono, hs0, hsL, hper⟩
    have hlen : ∀ j : Fin L, s j.succ - s j.castSucc ≤ D := fun j ↦ by
      by_contra hgt
      have hlt : s j.castSucc + D < s j.succ := by omega
      have heq := hper j (s j.castSucc) le_rfl hlt
      have hle_end : s j.succ ≤ N + 1 := by
        have hle : j.succ ≤ ⟨L, Nat.lt_succ_self L⟩ := by
          change j.val + 1 ≤ L
          exact j.isLt
        exact (hs_mono.monotone hle).trans_eq hsL
      have hbound : s j.castSucc + D ≤ N := by omega
      have hne0 : s j.castSucc + D ≠ 0 := by omega
      have hR : A (s j.castSucc + D) = ((s j.castSucc + D : ℕ) : ℤ) := by
        simp only [A, hne0, ↓reduceIte]
      by_cases hj0 : s j.castSucc = 0
      · have hL0 : A (s j.castSucc) = ((N * (N + 1) / 2 : ℕ) : ℤ) + 1 := by
          simp only [A, hj0, ↓reduceIte]
        rw [hR, hL0] at heq
        have heq_nat : s j.castSucc + D = N * (N + 1) / 2 + 1 := by omega
        have hN_ge : 2 * D ≤ N * (N + 1) := by
          have h1 : D ≤ N := by
            dsimp only [N]
            nlinarith
          have h2 : 2 ≤ N + 1 := by
            dsimp only [N]
            nlinarith
          nlinarith
        have hdiv : D ≤ N * (N + 1) / 2 := (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
        omega
      · have hL' : A (s j.castSucc) = (s j.castSucc : ℤ) := by
          simp only [A, hj0, ↓reduceIte]
        rw [hR, hL'] at heq
        omega
    have hsum_le : (∑ j : Fin L, (s j.succ - s j.castSucc)) ≤ L * D := by
      calc ∑ j : Fin L, (s j.succ - s j.castSucc)
        _ ≤ ∑ _j : Fin L, D := Finset.sum_le_sum fun j _ ↦ hlen j
        _ = L * D := by simp
    rw [sum_sub_eq_last_sub_zero s hs_mono, hs0, hsL, Nat.sub_zero] at hsum_le
    have hLD_lt : L * D < N + 1 := by
      dsimp only [N]
      nlinarith
    omega

/-- **Sharpness of the finite-alphabet hypothesis in Sahasrabudhe's theorem**: without restricting
coefficients $A(n), B(n)$ to a finite set $R$, no bound $D \ge 2$ suffices even for trigonometric
polynomials with at most $d$ roots in $[0, 2\pi]$. -/
theorem not_sahasrabudhe_boundedComplexity_without_finite_R (d : ℕ) :
    ¬ ∃ D : ℕ, 2 ≤ D ∧
      ∀ (N : ℕ) (A B : ℕ → ℤ),
        {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A B θ = 0}.encard ≤ d →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∀ j : Fin L,
              IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A ∧
              ∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + D < s j.succ → B (n + D) = B n := by
  rintro ⟨D, hD2, hmain⟩
  let N : ℕ := D * D
  let A : ℕ → ℤ := fun n ↦ if n = 0 then ((N * (N + 1) / 2 : ℕ) : ℤ) + 1 else (n : ℤ)
  obtain ⟨hempty, hno⟩ := not_exists_periodicPartition_linear_witness hD2
  have hroots :
      {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | trigCosSinEval N A 0 θ = 0}.encard ≤ d := by
    rw [hempty, Set.encard_empty]
    exact zero_le
  obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hper⟩ := hmain N A 0 hroots
  exact hno ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, fun j ↦ (hper j).1⟩

/-- **Binary periodic counterexample witness**: for every $D \ge 2$, taking $N = D^2$ and the
binary sequence $A(n) = \mathbf{1}_{(D+1) \mid n} \in \{0, 1\}$ gives no partition of $[0, N+1)$
into fewer than $D$ intervals on each of which $A$ is $D$-periodic. -/
theorem not_exists_periodicPartition_mod_succ {D : ℕ} (hD : 2 ≤ D) :
    let N : ℕ := D * D
    let A : ℕ → ℤ := fun n ↦ if (D + 1) ∣ n then 1 else 0
    (∀ n : ℕ, A n ∈ ({0, 1} : Finset ℤ)) ∧
      ¬ ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
        ∃ s : Fin (L + 1) → ℕ,
          StrictMono s ∧
          s 0 = 0 ∧
          s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
          ∀ j : Fin L, IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A := by
  intro N A
  constructor
  · intro n
    dsimp only [A]
    split_ifs <;> simp
  · rintro ⟨L, _, hLD, s, hs_mono, hs0, hsL, hper⟩
    have hmem : ∀ m : Fin D, ∃ j : Fin L,
        s j.castSucc ≤ m.val * (D + 1) ∧ m.val * (D + 1) < s j.succ := fun m ↦ by
      have hlt : m.val * (D + 1) < N + 1 := by
        have hm : m.val + 1 ≤ D := m.isLt
        dsimp only [N]
        nlinarith
      exact exists_interval_mem s hs_mono hs0 (hsL ▸ hlt)
    classical
    let f : Fin D → Fin L := fun m ↦ (hmem m).choose
    have hcard : Fintype.card (Fin L) < Fintype.card (Fin D) := by
      simpa using hLD
    obtain ⟨m₁, m₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hval_ne : m₁.val ≠ m₂.val := Fin.val_ne_of_ne hne
    wlog hlt_m : m₁.val < m₂.val generalizing m₁ m₂
    · exact this m₂ m₁ hne.symm hfeq.symm hval_ne.symm (by omega)
    let j : Fin L := f m₁
    have hj1 := (hmem m₁).choose_spec
    have hj2 := (hmem m₂).choose_spec
    change s j.castSucc ≤ m₁.val * (D + 1) ∧ m₁.val * (D + 1) < s j.succ at hj1
    have hj2' : s j.castSucc ≤ m₂.val * (D + 1) ∧ m₂.val * (D + 1) < s j.succ := by
      simpa [j, f, hfeq] using hj2
    let n : ℕ := m₁.val * (D + 1)
    have hn_left : s j.castSucc ≤ n := hj1.1
    have hn_right : n + D < s j.succ := by
      have hmul : (m₁.val + 1) * (D + 1) ≤ m₂.val * (D + 1) :=
        Nat.mul_le_mul_right (D + 1) hlt_m
      dsimp only [n]
      linarith [hj2'.2]
    have heq := hper j n hn_left hn_right
    have hdvd1 : (D + 1) ∣ n := ⟨m₁.val, mul_comm _ _⟩
    have hdvd2 : ¬ (D + 1) ∣ (n + D) := by
      intro hd
      have hD_dvd : (D + 1) ∣ D := (Nat.dvd_add_right hdvd1).mp hd
      have hle : D + 1 ≤ D := Nat.le_of_dvd (by omega) hD_dvd
      omega
    simp [A, hdvd1, hdvd2] at heq

/-- **Sharpness of the root-bound hypothesis in Sahasrabudhe's theorem**: even for the binary
coefficient alphabet $R = \{0, 1\}$, no complexity bound $D \ge 2$ holds once the root-count bound
in $[0, 2\pi]$ is removed. -/
theorem not_sahasrabudhe_boundedComplexity_without_root_bound :
    ¬ ∃ D : ℕ, 2 ≤ D ∧
      ∀ (N : ℕ) (A B : ℕ → ℤ),
        (∀ n ≤ N, A n ∈ ({0, 1} : Finset ℤ)) →
        (∀ n ∈ Finset.Icc 1 N, B n ∈ ({0, 1} : Finset ℤ)) →
        ∃ L : ℕ, 1 ≤ L ∧ L < D ∧
          ∃ s : Fin (L + 1) → ℕ,
            StrictMono s ∧
            s 0 = 0 ∧
            s ⟨L, Nat.lt_succ_self L⟩ = N + 1 ∧
            ∀ j : Fin L,
              IsPeriodicOnInterval D (s j.castSucc) (s j.succ) A ∧
              ∀ n : ℕ, 1 ≤ n → s j.castSucc ≤ n → n + D < s j.succ → B (n + D) = B n := by
  rintro ⟨D, hD2, hmain⟩
  let N : ℕ := D * D
  let A : ℕ → ℤ := fun n ↦ if (D + 1) ∣ n then 1 else 0
  obtain ⟨hmem, hno⟩ := not_exists_periodicPartition_mod_succ hD2
  obtain ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, hper⟩ :=
    hmain N A 0 (fun n _ ↦ hmem n) (fun _ _ ↦ by simp)
  exact hno ⟨L, hL1, hLD, s, hs_mono, hs0, hsL, fun j ↦ (hper j).1⟩

end BaseCasesAndSharpness

end Fourier

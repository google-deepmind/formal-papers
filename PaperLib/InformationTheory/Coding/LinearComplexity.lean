module

public import PaperLib.InformationTheory.Coding.Anticode
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Complexity of Sequences and Mérai–Winterhof Bounds

This module formalizes the $N$-th linear complexity of sequences over an arbitrary field $K$
(Massey 1969) together with the Mérai–Winterhof lower and upper bounds for sequences whose
generating power series satisfies an algebraic relation over $K[X]$ with no rational roots
(Mérai–Winterhof, *J. Number Theory* 187 (2018), Theorem 1):

1. **Rational polynomial representations and $N$-th linear complexity (`Coding`)**: defines
   `Coding.IsLinearRecurrenceOfLength s N L` via the existence of polynomials
   $P, Q \in K[X]$ with $Q(0) = 1$, $\deg Q \le L$, $\deg P < L$ (with $P = 0$ when $L = 0$), and
   $((Q \cdot \sum_{n \ge 0} s_n X^n))_n = P_n$ for all $n < N$. Defines
   `Coding.nthLinearComplexity s N` as the infimum of admissible lengths $L$, proves nonemptiness
   via $L = N$, establishes `nthLinearComplexity_le`, `nthLinearComplexity_zero`,
   `nthLinearComplexity_mono`, and proves the Berlekamp–Massey step inequality
   `nthLinearComplexity_succ_le_max` along with the exact jump identity
   `nthLinearComplexity_succ_eq_sub` whenever $L_{N+1}(s) > L_N(s)$.
2. **Mérai–Winterhof bounds (`Coding`)**: for any bivariate polynomial $h \in K[X][Y]$ of degree
   $d = \deg_Y h \ge 2$ and coefficient height $H = \max_{0 \le i \le d} \deg_X h_i$ such that
   $h(X, \sum_{n \ge 0} s_n X^n) = 0$ and $h(X, Y)$ has no roots in $K(X)$ (`RatFunc K`), proves
   for every $N \ge 1$ the lower bound
   `(N - H) / d ≤ nthLinearComplexity s N` (`nthLinearComplexity_lower_of_aeval_eq_zero`) and
   upper bound
   `nthLinearComplexity s N ≤ ((d - 1 : ℕ) / d) * N + H / d + 1`
   (`nthLinearComplexity_upper_of_aeval_eq_zero`).
3. **Concrete base case and sharpness witnesses**: proves that the zero sequence has
   `nthLinearComplexity (fun _ ↦ (0 : K)) N = 0` for all $N$ and the constant sequence $s_n = 1$
   has `nthLinearComplexity (fun _ ↦ (1 : K)) N = 1` for all $N \ge 1$.

## Main declarations

* `Coding.IsLinearRecurrenceOfLength`, `Coding.isLinearRecurrenceOfLength_def`,
  `Coding.isLinearRecurrenceOfLength_iff`, `Coding.isLinearRecurrenceOfLength_self`,
  `Coding.isLinearRecurrenceOfLength_mono_length`, `Coding.isLinearRecurrenceOfLength_mono_prefix`.
* `Coding.nthLinearComplexity`, `Coding.nthLinearComplexity_def`,
  `Coding.isLinearRecurrenceOfLength_nthLinearComplexity`, `Coding.nthLinearComplexity_le`,
  `Coding.nthLinearComplexity_zero`, `Coding.nthLinearComplexity_mono`,
  `Coding.nthLinearComplexity_succ_le_max`, `Coding.nthLinearComplexity_succ_eq_sub`.
* `Coding.nthLinearComplexity_lower_of_aeval_eq_zero`,
  `Coding.nthLinearComplexity_upper_of_aeval_eq_zero`,
  `Coding.nthLinearComplexity_bounds_of_aeval_eq_zero`.
* `Coding.nthLinearComplexity_zero_seq`, `Coding.nthLinearComplexity_one_seq`.

## References

* Zhixiong Chen, Arne Winterhof, *On the $N$th $2$-adic complexity of binary sequences
  identified with algebraic $2$-adic integers*, arXiv:2504.09933 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Coding

open Polynomial
open scoped PowerSeries

section LinearComplexityDefs

variable {K : Type*} [Field K]

/-- A sequence `s : ℕ → K` admits a **linear recurrence of length at most `L` on its first `N`
terms** if there exist polynomials `P Q : Polynomial K` with `Q.coeff 0 = 1`, `Q.natDegree ≤ L`,
`P = 0` when `L = 0` and `P.natDegree < L` when `0 < L`, such that
`((Q : PowerSeries K) * PowerSeries.mk s).coeff n = P.coeff n` for all `n < N`. -/
def IsLinearRecurrenceOfLength (s : ℕ → K) (N L : ℕ) : Prop :=
  ∃ P Q : Polynomial K,
    Q.coeff 0 = 1 ∧
    Q.natDegree ≤ L ∧
    (L = 0 → P = 0) ∧
    (0 < L → P.natDegree < L) ∧
    ∀ n < N, ((Q : PowerSeries K) * PowerSeries.mk s).coeff n = P.coeff n

/-- Definitional unfolding of `Coding.IsLinearRecurrenceOfLength`. -/
theorem isLinearRecurrenceOfLength_def (s : ℕ → K) (N L : ℕ) :
    IsLinearRecurrenceOfLength s N L =
      ∃ P Q : Polynomial K,
        Q.coeff 0 = 1 ∧
        Q.natDegree ≤ L ∧
        (L = 0 → P = 0) ∧
        (0 < L → P.natDegree < L) ∧
        ∀ n < N, ((Q : PowerSeries K) * PowerSeries.mk s).coeff n = P.coeff n :=
  rfl

/-- Characterization of `Coding.IsLinearRecurrenceOfLength`. -/
@[simp, grind =]
theorem isLinearRecurrenceOfLength_iff {s : ℕ → K} {N L : ℕ} :
    IsLinearRecurrenceOfLength s N L ↔
      ∃ P Q : Polynomial K,
        Q.coeff 0 = 1 ∧
        Q.natDegree ≤ L ∧
        (L = 0 → P = 0) ∧
        (0 < L → P.natDegree < L) ∧
        ∀ n < N, ((Q : PowerSeries K) * PowerSeries.mk s).coeff n = P.coeff n :=
  Iff.rfl

private lemma coeff_finset_sum_poly {ι : Type*} (t : Finset ι) (g : ι → Polynomial K) (n : ℕ) :
    (∑ i ∈ t, g i).coeff n = ∑ i ∈ t, (g i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

/-- Every sequence `s : ℕ → K` admits a linear recurrence of length at most `N` on its first `N`
terms, witnessed by `Q = 1` and `P = ∑ i ∈ Finset.range N, Polynomial.monomial i (s i)`. -/
theorem isLinearRecurrenceOfLength_self (s : ℕ → K) (N : ℕ) :
    IsLinearRecurrenceOfLength s N N := by
  let P : Polynomial K := ∑ i ∈ Finset.range N, Polynomial.monomial i (s i)
  refine ⟨P, 1, by simp, by simp, fun hN ↦ ?_, fun hN ↦ ?_, fun n hn ↦ ?_⟩
  · subst hN
    simp [P]
  · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hN, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    exact (Polynomial.natDegree_monomial_le (s i)).trans_lt hi
  · rw [Polynomial.coe_one, one_mul, PowerSeries.coeff_mk]
    dsimp only [P]
    rw [coeff_finset_sum_poly, Finset.sum_eq_single n]
    · simp
    · intro i _ hne
      exact Polynomial.coeff_monomial_of_ne (s i) hne.symm
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hn))

/-- Increasing the allowed length `L` preserves `IsLinearRecurrenceOfLength`. -/
theorem isLinearRecurrenceOfLength_mono_length {s : ℕ → K} {N L₁ L₂ : ℕ}
    (h : IsLinearRecurrenceOfLength s N L₁) (hL : L₁ ≤ L₂) :
    IsLinearRecurrenceOfLength s N L₂ := by
  obtain ⟨P, Q, hQ0, hQd, hP0, hPd, hagree⟩ := h
  refine ⟨P, Q, hQ0, hQd.trans hL, fun hL₂ ↦ hP0 (by omega), fun hL₂ ↦ ?_, hagree⟩
  rcases Nat.eq_zero_or_pos L₁ with rfl | hL₁
  · rw [hP0 rfl, Polynomial.natDegree_zero]
    exact hL₂
  · exact (hPd hL₁).trans_le hL

/-- Restricting to a shorter prefix `N₁ ≤ N₂` preserves `IsLinearRecurrenceOfLength`. -/
theorem isLinearRecurrenceOfLength_mono_prefix {s : ℕ → K} {N₁ N₂ L : ℕ}
    (h : IsLinearRecurrenceOfLength s N₂ L) (hN : N₁ ≤ N₂) :
    IsLinearRecurrenceOfLength s N₁ L := by
  obtain ⟨P, Q, hQ0, hQd, hP0, hPd, hagree⟩ := h
  exact ⟨P, Q, hQ0, hQd, hP0, hPd, fun n hn ↦ hagree n (hn.trans_le hN)⟩

/-- The **`N`-th linear complexity** `L_N(s)` of a sequence `s : ℕ → K`, defined as the least
length `L` for which `s` admits a linear recurrence of length at most `L` on its first `N` terms. -/
noncomputable def nthLinearComplexity (s : ℕ → K) (N : ℕ) : ℕ :=
  sInf {L : ℕ | IsLinearRecurrenceOfLength s N L}

/-- Definitional unfolding of `Coding.nthLinearComplexity`. -/
theorem nthLinearComplexity_def (s : ℕ → K) (N : ℕ) :
    nthLinearComplexity s N = sInf {L : ℕ | IsLinearRecurrenceOfLength s N L} :=
  rfl

/-- The set `{L : ℕ | IsLinearRecurrenceOfLength s N L}` is always nonempty. -/
theorem nonempty_isLinearRecurrenceOfLength (s : ℕ → K) (N : ℕ) :
    {L : ℕ | IsLinearRecurrenceOfLength s N L}.Nonempty :=
  ⟨N, isLinearRecurrenceOfLength_self s N⟩

/-- `nthLinearComplexity s N` is itself an admissible recurrence length for the first `N` terms. -/
theorem isLinearRecurrenceOfLength_nthLinearComplexity (s : ℕ → K) (N : ℕ) :
    IsLinearRecurrenceOfLength s N (nthLinearComplexity s N) :=
  Nat.sInf_mem (nonempty_isLinearRecurrenceOfLength s N)

/-- Any admissible recurrence length `L` on the first `N` terms bounds `nthLinearComplexity s N`
from above. -/
theorem nthLinearComplexity_le_of_isLinearRecurrenceOfLength {s : ℕ → K} {N L : ℕ}
    (h : IsLinearRecurrenceOfLength s N L) :
    nthLinearComplexity s N ≤ L :=
  Nat.sInf_le h

/-- The `N`-th linear complexity never exceeds `N`. -/
theorem nthLinearComplexity_le (s : ℕ → K) (N : ℕ) :
    nthLinearComplexity s N ≤ N :=
  nthLinearComplexity_le_of_isLinearRecurrenceOfLength (isLinearRecurrenceOfLength_self s N)

/-- The `0`-th linear complexity of any sequence is `0`. -/
@[simp]
theorem nthLinearComplexity_zero (s : ℕ → K) :
    nthLinearComplexity s 0 = 0 :=
  Nat.eq_zero_of_le_zero (nthLinearComplexity_le s 0)

/-- The `N`-th linear complexity is monotone nondecreasing in `N`. -/
theorem nthLinearComplexity_mono (s : ℕ → K) :
    Monotone (nthLinearComplexity s) := by
  intro N₁ N₂ hN
  exact nthLinearComplexity_le_of_isLinearRecurrenceOfLength
    (isLinearRecurrenceOfLength_mono_prefix
      (isLinearRecurrenceOfLength_nthLinearComplexity s N₂) hN)

end LinearComplexityDefs

/-! ### 2. Berlekamp–Massey Step Inequality and Exact Jump Identity -/

section MasseyStep

variable {K : Type*} [Field K]

private lemma polynomial_cross_coeff_at_discrepancy {P₁ Q₁ P₂ Q₂ : Polynomial K}
    {F : PowerSeries K} {m : ℕ} (hQ₁0 : Q₁.coeff 0 = 1)
    (h₁ : ∀ k ≤ m, ((Q₁ : PowerSeries K) * F).coeff k = P₁.coeff k)
    (h₂ : ∀ k < m, ((Q₂ : PowerSeries K) * F).coeff k = P₂.coeff k) :
    (Q₁ * P₂ - Q₂ * P₁).coeff m =
      P₂.coeff m - ((Q₂ : PowerSeries K) * F).coeff m := by
  have h1 : ((Q₂ : PowerSeries K) * ((Q₁ : PowerSeries K) * F - (P₁ : PowerSeries K))).coeff m =
      0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx2 : x.2 ≤ m := by omega
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, h₁ x.2 hx2, sub_self, mul_zero]
  have h2 : ((Q₁ : PowerSeries K) * ((Q₂ : PowerSeries K) * F - (P₂ : PowerSeries K))).coeff m =
      ((Q₂ : PowerSeries K) * F).coeff m - P₂.coeff m := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    have hprev :
        ∑ k ∈ Finset.range m,
            (Q₁ : PowerSeries K).coeff (k + 1) *
              ((Q₂ : PowerSeries K) * F - (P₂ : PowerSeries K)).coeff (m - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hklt : m - (k + 1) < m := by omega
      rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, h₂ (m - (k + 1)) hklt, sub_self,
        mul_zero]
    rw [hprev, zero_add, Nat.sub_zero, Polynomial.coeff_coe, hQ₁0, one_mul, map_sub,
      Polynomial.coeff_coe]
  have halg : ((Q₁ * P₂ - Q₂ * P₁ : Polynomial K) : PowerSeries K) =
      (Q₂ : PowerSeries K) * ((Q₁ : PowerSeries K) * F - (P₁ : PowerSeries K)) -
        (Q₁ : PowerSeries K) * ((Q₂ : PowerSeries K) * F - (P₂ : PowerSeries K)) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul]
    ring
  rw [← Polynomial.coeff_coe, halg, map_sub, h1, h2, zero_sub, neg_sub]

/-- Whenever `nthLinearComplexity s (m + 1) > nthLinearComplexity s m`, we have the lower bound
`m + 1 - nthLinearComplexity s m ≤ nthLinearComplexity s (m + 1)`. -/
theorem sub_le_nthLinearComplexity_succ_of_lt {s : ℕ → K} {m : ℕ}
    (hlt : nthLinearComplexity s m < nthLinearComplexity s (m + 1)) :
    m + 1 - nthLinearComplexity s m ≤ nthLinearComplexity s (m + 1) := by
  let L₁ := nthLinearComplexity s (m + 1)
  let L₂ := nthLinearComplexity s m
  have hL₂_le_m : nthLinearComplexity s m ≤ m := nthLinearComplexity_le s m
  obtain ⟨P₁, Q₁, hQ₁0, hQ₁d, _, hP₁d, h₁⟩ :=
    isLinearRecurrenceOfLength_nthLinearComplexity s (m + 1)
  obtain ⟨P₂, Q₂, hQ₂0, hQ₂d, hP₂0, hP₂d, h₂⟩ :=
    isLinearRecurrenceOfLength_nthLinearComplexity s m
  let F := PowerSeries.mk s
  let d_m : K := P₂.coeff m - ((Q₂ : PowerSeries K) * F).coeff m
  have hdm_ne : d_m ≠ 0 := by
    intro hdm0
    have hL₁_le : L₁ ≤ L₂ := nthLinearComplexity_le_of_isLinearRecurrenceOfLength
      ⟨P₂, Q₂, hQ₂0, hQ₂d, hP₂0, hP₂d, fun n hn ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | rfl
        · exact h₂ n hn'
        · exact (sub_eq_zero.mp hdm0).symm⟩
    omega
  let Δ : Polynomial K := Q₁ * P₂ - Q₂ * P₁
  have hΔm : Δ.coeff m = d_m :=
    polynomial_cross_coeff_at_discrepancy hQ₁0 (fun k hk ↦ h₁ k (Nat.lt_succ_of_le hk)) h₂
  have hm_le_deg : m ≤ Δ.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hΔm]; exact hdm_ne)
  have hP₁_lt : P₁.natDegree < L₁ := hP₁d (by omega)
  have hdeg1_succ : (Q₁ * P₂).natDegree + 1 ≤ L₁ + L₂ := by
    rcases Nat.eq_zero_or_pos L₂ with h0 | hpos
    · rw [hP₂0 h0, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hP₂_lt : P₂.natDegree < L₂ := hP₂d hpos
      have hmul : (Q₁ * P₂).natDegree ≤ Q₁.natDegree + P₂.natDegree := Polynomial.natDegree_mul_le
      omega
  have hdeg2_succ : (Q₂ * P₁).natDegree + 1 ≤ L₁ + L₂ := by
    have hmul : (Q₂ * P₁).natDegree ≤ Q₂.natDegree + P₁.natDegree := Polynomial.natDegree_mul_le
    omega
  have hΔ_deg_succ : Δ.natDegree + 1 ≤ nthLinearComplexity s (m + 1) + nthLinearComplexity s m := by
    have hsub : Δ.natDegree ≤ max (Q₁ * P₂).natDegree (Q₂ * P₁).natDegree :=
      Polynomial.natDegree_sub_le _ _
    have hmax : max (Q₁ * P₂).natDegree (Q₂ * P₁).natDegree + 1 ≤ L₁ + L₂ := by
      rcases le_total (Q₁ * P₂).natDegree (Q₂ * P₁).natDegree with hle | hle
      · rw [max_eq_right hle]
        exact hdeg2_succ
      · rw [max_eq_left hle]
        exact hdeg1_succ
    exact (Nat.add_le_add_right hsub 1).trans hmax
  omega

/-- **Berlekamp–Massey step inequality**: for every sequence `s : ℕ → K` and every `N : ℕ`,
`nthLinearComplexity s (N + 1) ≤
  max (nthLinearComplexity s N) (N + 1 - nthLinearComplexity s N)`. -/
theorem nthLinearComplexity_succ_le_max (s : ℕ → K) (N : ℕ) :
    nthLinearComplexity s (N + 1) ≤
      max (nthLinearComplexity s N) (N + 1 - nthLinearComplexity s N) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    let L_N := nthLinearComplexity s N
    obtain ⟨P_N, Q_N, hQN0, hQNd, hPN0, hPNd, hN⟩ :=
      isLinearRecurrenceOfLength_nthLinearComplexity s N
    let F := PowerSeries.mk s
    let d_N : K := ((Q_N : PowerSeries K) * F).coeff N - P_N.coeff N
    by_cases hdN : d_N = 0
    · have hle : nthLinearComplexity s (N + 1) ≤ L_N :=
        nthLinearComplexity_le_of_isLinearRecurrenceOfLength
          ⟨P_N, Q_N, hQN0, hQNd, hPN0, hPNd, fun n hn ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | rfl
            · exact hN n hn'
            · exact sub_eq_zero.mp hdN⟩
      exact hle.trans (le_max_left _ _)
    · rcases Nat.eq_zero_or_pos L_N with hLN0 | hLN_pos
      · have hle : nthLinearComplexity s (N + 1) ≤ N + 1 := nthLinearComplexity_le s (N + 1)
        have hsub : N + 1 - L_N = N + 1 := by omega
        rw [hsub]
        exact hle.trans (le_max_right _ _)
      · classical
        have hN_pos : 0 < N := by
          by_contra! hN0
          have hN_eq0 : N = 0 := by omega
          have hLN_eq0 : L_N = 0 := by
            dsimp only [L_N]
            rw [hN_eq0, nthLinearComplexity_zero]
          omega
        have hex_jump : ∃ m : ℕ, nthLinearComplexity s (m + 1) = L_N := by
          have hex : ∃ k : ℕ, nthLinearComplexity s k = L_N := ⟨N, rfl⟩
          let k₀ := Nat.find hex
          have hk₀_eq : nthLinearComplexity s k₀ = L_N := Nat.find_spec hex
          have hk₀_pos : 0 < k₀ := by
            by_contra! h0
            have hk₀0 : k₀ = 0 := by omega
            rw [hk₀0, nthLinearComplexity_zero] at hk₀_eq
            omega
          refine ⟨k₀ - 1, ?_⟩
          have : k₀ - 1 + 1 = k₀ := by omega
          rw [this, hk₀_eq]
        let m := Nat.find hex_jump
        have hm_succ : nthLinearComplexity s (m + 1) = L_N := Nat.find_spec hex_jump
        have hm_le_Nsub : m ≤ N - 1 :=
          Nat.find_min' hex_jump (show nthLinearComplexity s ((N - 1) + 1) = L_N by
            rw [Nat.sub_add_cancel hN_pos])
        have hm_lt_N : m < N := by omega
        let L_m := nthLinearComplexity s m
        have hLm_lt : L_m < L_N := by
          have hle_m : L_m ≤ L_N := by
            rw [← hm_succ]
            exact nthLinearComplexity_mono s (Nat.le_succ m)
          have hne_m : L_m ≠ L_N := by
            intro heq
            rcases Nat.eq_zero_or_pos m with hm0 | hmpos
            · have hLm0 : L_m = 0 := by
                dsimp only [L_m]
                rw [hm0, nthLinearComplexity_zero]
              omega
            · have hprev : nthLinearComplexity s ((m - 1) + 1) = L_N := by
                rw [Nat.sub_add_cancel hmpos]
                exact heq
              exact Nat.find_min hex_jump (Nat.sub_lt hmpos zero_lt_one) hprev
          omega
        have hIH_m := ih m hm_lt_N
        rw [hm_succ] at hIH_m
        have hLm_bound : L_N ≤ m + 1 - L_m := by
          rcases le_max_iff.mp hIH_m with h1 | h2
          · omega
          · exact h2
        obtain ⟨P_m, Q_m, hQm0, hQmd, hPm0, hPmd, hm⟩ :=
          isLinearRecurrenceOfLength_nthLinearComplexity s m
        let d_m : K := ((Q_m : PowerSeries K) * F).coeff m - P_m.coeff m
        have hdm_ne : d_m ≠ 0 := by
          intro hdm0
          have hle : nthLinearComplexity s (m + 1) ≤ L_m :=
            nthLinearComplexity_le_of_isLinearRecurrenceOfLength
              ⟨P_m, Q_m, hQm0, hQmd, hPm0, hPmd, fun n hn ↦ by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | rfl
                · exact hm n hn'
                · exact sub_eq_zero.mp hdm0⟩
          omega
        let c : K := d_N * d_m⁻¹
        let sft : ℕ := N - m
        have hsft_pos : 0 < sft := by omega
        let Q' : Polynomial K := Q_N - Polynomial.C c * Polynomial.X ^ sft * Q_m
        let P' : Polynomial K := P_N - Polynomial.C c * Polynomial.X ^ sft * P_m
        let L' : ℕ := max L_N (N + 1 - L_N)
        have hL'_pos : 0 < L' := lt_of_lt_of_le hLN_pos (le_max_left _ _)
        have hQ'0 : Q'.coeff 0 = 1 := by
          simp only [Q', Polynomial.coeff_sub, hQN0]
          have hx0 : (Polynomial.C c * Polynomial.X ^ sft * Q_m).coeff 0 = 0 := by
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            simp [hsft_pos.ne']
          rw [hx0, sub_zero]
        have hsft_Lm : sft + L_m ≤ N + 1 - L_N := by omega
        have hQ'd : Q'.natDegree ≤ L' := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hQNd.trans (le_max_left _ _)) ?_)
          have h1 : (Polynomial.C c * Polynomial.X ^ sft * Q_m).natDegree ≤ sft + L_m :=
            (Polynomial.natDegree_mul_le).trans <|
              Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans
                (Polynomial.natDegree_X_pow_le _)) hQmd
          exact h1.trans (hsft_Lm.trans (le_max_right _ _))
        have hP'd : P'.natDegree < L' := by
          refine (Polynomial.natDegree_sub_le _ _).trans_lt
            (max_lt ((hPNd hLN_pos).trans_le (le_max_left _ _)) ?_)
          rcases Nat.eq_zero_or_pos L_m with hLm0 | hLm_pos
          · rw [hPm0 hLm0, mul_zero, Polynomial.natDegree_zero]
            exact hL'_pos
          · have h1 : (Polynomial.C c * Polynomial.X ^ sft * P_m).natDegree ≤
                sft + P_m.natDegree :=
              (Polynomial.natDegree_mul_le).trans <|
                Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans
                  (Polynomial.natDegree_X_pow_le _)) le_rfl
            have h2 : sft + P_m.natDegree < sft + L_m := Nat.add_lt_add_left (hPmd hLm_pos) sft
            exact (h1.trans_lt h2).trans_le (hsft_Lm.trans (le_max_right _ _))
        have hagree' : ∀ n < N + 1, ((Q' : PowerSeries K) * F).coeff n = P'.coeff n := by
          intro n hn
          have hps : ((Q' : PowerSeries K) * F - (P' : PowerSeries K)) =
              ((Q_N : PowerSeries K) * F - (P_N : PowerSeries K)) -
                PowerSeries.C c * PowerSeries.X ^ sft *
                  ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K)) := by
            simp only [Q', P', Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
              Polynomial.coe_X, Polynomial.coe_pow]
            ring
          rw [← sub_eq_zero, ← Polynomial.coeff_coe, ← map_sub, hps, map_sub]
          by_cases hnsft : n < sft
          · have h1 : ((Q_N : PowerSeries K) * F - (P_N : PowerSeries K)).coeff n = 0 := by
              rw [map_sub, Polynomial.coeff_coe, hN n (by omega), sub_self]
            have h2 : (PowerSeries.C c * PowerSeries.X ^ sft *
                ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K))).coeff n = 0 := by
              rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
              simp [Nat.not_le.mpr hnsft]
            rw [h1, h2, sub_zero]
          · have hsft_le : sft ≤ n := Nat.not_lt.mp hnsft
            have hn_split : n = (n - sft) + sft := (Nat.sub_add_cancel hsft_le).symm
            have h2 : (PowerSeries.C c * PowerSeries.X ^ sft *
                ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K))).coeff n =
                c * ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K)).coeff (n - sft) := by
              rw [mul_assoc, PowerSeries.coeff_C_mul, hn_split, PowerSeries.coeff_X_pow_mul,
                Nat.add_sub_cancel]
            rw [h2]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnN | hn_eq
            · have h1 : ((Q_N : PowerSeries K) * F - (P_N : PowerSeries K)).coeff n = 0 := by
                rw [map_sub, Polynomial.coeff_coe, hN n hnN, sub_self]
              have hsub_lt : n - sft < m := by omega
              have h3 :
                  ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K)).coeff (n - sft) = 0 := by
                rw [map_sub, Polynomial.coeff_coe, hm (n - sft) hsub_lt, sub_self]
              rw [h1, h3, mul_zero, sub_zero]
            · rw [hn_eq]
              have h1 : ((Q_N : PowerSeries K) * F - (P_N : PowerSeries K)).coeff N = d_N := by
                rw [map_sub, Polynomial.coeff_coe]
              have hsub_eq : N - sft = m := by omega
              rw [h1, hsub_eq]
              have h3 : ((Q_m : PowerSeries K) * F - (P_m : PowerSeries K)).coeff m = d_m := by
                rw [map_sub, Polynomial.coeff_coe]
              rw [h3]
              simp only [c, mul_assoc, inv_mul_cancel₀ hdm_ne, mul_one, sub_self]
        exact nthLinearComplexity_le_of_isLinearRecurrenceOfLength
          ⟨P', Q', hQ'0, hQ'd, fun h0 ↦ absurd h0 hL'_pos.ne', fun _ ↦ hP'd, hagree'⟩

/-- **Exact Berlekamp–Massey jump identity**: whenever `nthLinearComplexity s m <
nthLinearComplexity s (m + 1)`, we have `nthLinearComplexity s (m + 1) = m + 1 -
nthLinearComplexity s m`. -/
theorem nthLinearComplexity_succ_eq_sub {s : ℕ → K} {m : ℕ}
    (hlt : nthLinearComplexity s m < nthLinearComplexity s (m + 1)) :
    nthLinearComplexity s (m + 1) = m + 1 - nthLinearComplexity s m := by
  have hle := nthLinearComplexity_succ_le_max s m
  have hge := sub_le_nthLinearComplexity_succ_of_lt hlt
  rcases le_max_iff.mp hle with h1 | h2
  · omega
  · exact le_antisymm h2 hge

end MasseyStep

/-! ### 3. Mérai–Winterhof Linear Complexity Bounds -/

section MeraiWinterhof

variable {K : Type*} [Field K]

private lemma exists_shift_tail_of_prefix_eq {A B : PowerSeries K} {N : ℕ}
    (h : ∀ n < N, A.coeff n = B.coeff n) :
    ∃ R : PowerSeries K, A = B + PowerSeries.X ^ N * R := by
  refine ⟨PowerSeries.mk (fun k ↦ (A - B).coeff (N + k)), ?_⟩
  ext n
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  split_ifs with hNn
  · rw [PowerSeries.coeff_mk, map_sub, Nat.add_sub_of_le hNn]
    ring
  · rw [add_zero]
    exact h n (Nat.not_le.mp hNn)

private lemma pow_add_X_pow_mul {P R : PowerSeries K} (N i : ℕ) :
    ∃ S : PowerSeries K, (P + PowerSeries.X ^ N * R) ^ i = P ^ i + PowerSeries.X ^ N * S := by
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨S * (P + PowerSeries.X ^ N * R) + P ^ i * R, ?_⟩
    rw [pow_succ, hS]
    ring

private lemma homogenous_eval_ne_zero_of_no_ratFunc_root
    {h : Polynomial (Polynomial K)} (hno : ∀ r : RatFunc K, Polynomial.aeval r h ≠ 0)
    {P Q : Polynomial K} (hQ : Q ≠ 0) :
    ∑ i ∈ Finset.range (h.natDegree + 1), h.coeff i * P ^ i * Q ^ (h.natDegree - i) ≠ 0 := by
  intro hsum0
  let pR : RatFunc K := algebraMap (Polynomial K) (RatFunc K) P
  let qR : RatFunc K := algebraMap (Polynomial K) (RatFunc K) Q
  have hqR_ne : qR ≠ 0 :=
    (injective_iff_map_eq_zero (algebraMap (Polynomial K) (RatFunc K))).mp
      (RatFunc.algebraMap_injective K) Q |>.mt hQ
  let r : RatFunc K := pR / qR
  apply hno r
  rw [Polynomial.aeval_eq_sum_range]
  have hmul : qR ^ h.natDegree *
      ∑ i ∈ Finset.range (h.natDegree + 1), h.coeff i • r ^ i = 0 := by
    rw [Finset.mul_sum]
    have hterm :
        ∑ i ∈ Finset.range (h.natDegree + 1), qR ^ h.natDegree * (h.coeff i • r ^ i) =
          algebraMap (Polynomial K) (RatFunc K)
            (∑ i ∈ Finset.range (h.natDegree + 1), h.coeff i * P ^ i * Q ^ (h.natDegree - i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hid : i ≤ h.natDegree := by omega
      have hpow_split : qR ^ h.natDegree = qR ^ i * qR ^ (h.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      simp only [Algebra.smul_def, map_mul, map_pow, pR, qR, r, div_pow, hpow_split]
      have hqi_ne : (algebraMap (Polynomial K) (RatFunc K) Q) ^ i ≠ 0 := pow_ne_zero i hqR_ne
      field_simp [hqi_ne]
    rw [hterm, hsum0, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero h.natDegree hqR_ne)

private lemma nat_bound_lower_of_aeval_eq_zero
    {s : ℕ → K} {h : Polynomial (Polynomial K)}
    (heval : Polynomial.aeval (PowerSeries.mk s) h = 0)
    (hno : ∀ r : RatFunc K, Polynomial.aeval r h ≠ 0) (N : ℕ) :
    N ≤ (Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) +
      h.natDegree * nthLinearComplexity s N := by
  let d : ℕ := h.natDegree
  let H : ℕ := (Finset.range (d + 1)).sup (fun i ↦ (h.coeff i).natDegree)
  let L : ℕ := nthLinearComplexity s N
  obtain ⟨P, Q, hQ0, hQd, hP0, hPd, hagree⟩ := isLinearRecurrenceOfLength_nthLinearComplexity s N
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  let F : PowerSeries K := PowerSeries.mk s
  obtain ⟨R, hQF⟩ := exists_shift_tail_of_prefix_eq
    (A := (Q : PowerSeries K) * F) (B := (P : PowerSeries K))
    (fun n hn ↦ by rw [Polynomial.coeff_coe]; exact hagree n hn)
  have hchoose : ∀ i ∈ Finset.range (d + 1),
      ∃ S : PowerSeries K,
        ((Q : PowerSeries K) ^ d) * (((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i) =
          ((h.coeff i * P ^ i * Q ^ (d - i) : Polynomial K) : PowerSeries K) +
            PowerSeries.X ^ N *
              (((h.coeff i : Polynomial K) : PowerSeries K) *
                (Q : PowerSeries K) ^ (d - i) * S) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hid : i ≤ d := by omega
    obtain ⟨S, hS⟩ := pow_add_X_pow_mul (P := (P : PowerSeries K)) (R := R) N i
    refine ⟨S, ?_⟩
    have hQd_split :
        (Q : PowerSeries K) ^ d = (Q : PowerSeries K) ^ (d - i) * (Q : PowerSeries K) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hid]
    calc
      (Q : PowerSeries K) ^ d * (((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i)
        = ((h.coeff i : Polynomial K) : PowerSeries K) * (Q : PowerSeries K) ^ (d - i) *
            ((Q : PowerSeries K) * F) ^ i := by
          rw [hQd_split, mul_pow]
          ring
      _ = ((h.coeff i : Polynomial K) : PowerSeries K) * (Q : PowerSeries K) ^ (d - i) *
            ((P : PowerSeries K) ^ i + PowerSeries.X ^ N * S) := by
          rw [hQF, hS]
      _ = ((h.coeff i * P ^ i * Q ^ (d - i) : Polynomial K) : PowerSeries K) +
            PowerSeries.X ^ N *
              (((h.coeff i : Polynomial K) : PowerSeries K) *
                (Q : PowerSeries K) ^ (d - i) * S) := by
          simp only [Polynomial.coe_mul, Polynomial.coe_pow]
          ring
  choose S hS using hchoose
  let G : Polynomial K := ∑ i ∈ Finset.range (d + 1), h.coeff i * P ^ i * Q ^ (d - i)
  let W : PowerSeries K :=
    ∑ i ∈ Finset.range (d + 1),
      if hi : i ∈ Finset.range (d + 1) then
        ((h.coeff i : Polynomial K) : PowerSeries K) * (Q : PowerSeries K) ^ (d - i) * S i hi
      else 0
  have hGW : (G : PowerSeries K) + PowerSeries.X ^ N * W = 0 := by
    have heval_sum :
        ∑ i ∈ Finset.range (d + 1),
          ((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i = 0 := by
      rw [Polynomial.aeval_eq_sum_range] at heval
      simp only [Algebra.smul_def] at heval
      exact heval
    have hmul0 : (Q : PowerSeries K) ^ d *
        ∑ i ∈ Finset.range (d + 1),
          ((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i = 0 := by
      rw [heval_sum, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hrew :
        ∑ i ∈ Finset.range (d + 1),
            (Q : PowerSeries K) ^ d *
              (((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i) =
          (G : PowerSeries K) + PowerSeries.X ^ N * W := by
      change ∑ i ∈ Finset.range (d + 1),
            (Q : PowerSeries K) ^ d *
              (((h.coeff i : Polynomial K) : PowerSeries K) * F ^ i) =
          algebraMap (Polynomial K) (PowerSeries K)
            (∑ i ∈ Finset.range (d + 1), h.coeff i * P ^ i * Q ^ (d - i)) +
          PowerSeries.X ^ N * W
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      split_ifs
      exact hS i hi
    rw [← hrew, hmul0]
  have hG_ne : G ≠ 0 := homogenous_eval_ne_zero_of_no_ratFunc_root hno hQ_ne
  have hG_coeff_zero : ∀ n < N, G.coeff n = 0 := by
    intro n hn
    have hc := congrArg (PowerSeries.coeff n) hGW
    rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (Nat.not_le.mpr hn), add_zero, map_zero] at hc
    exact hc
  have hN_le_Gdeg : N ≤ G.natDegree := by
    by_contra! hlt
    exact hG_ne (Polynomial.leadingCoeff_eq_zero.mp (hG_coeff_zero G.natDegree hlt))
  have hP_le : P.natDegree ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · have hP0_eq : P = 0 := hP0 h0
      rw [hP0_eq, Polynomial.natDegree_zero]
      exact Nat.zero_le L
    · exact (hPd hpos).le
  have hGdeg_le : G.natDegree ≤ H + d * L := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    rw [Finset.mem_range] at hi
    have hid : i ≤ d := by omega
    have hhi_le : (h.coeff i).natDegree ≤ H :=
      Finset.le_sup (f := fun j ↦ (h.coeff j).natDegree) (Finset.mem_range.mpr hi)
    have hPi_le : (P ^ i).natDegree ≤ i * L :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left i hP_le)
    have hQi_le : (Q ^ (d - i)).natDegree ≤ (d - i) * L :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (d - i) hQd)
    calc
      (h.coeff i * P ^ i * Q ^ (d - i)).natDegree
        ≤ (h.coeff i * P ^ i).natDegree + (Q ^ (d - i)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ((h.coeff i).natDegree + (P ^ i).natDegree) + (Q ^ (d - i)).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ (H + i * L) + (d - i) * L :=
          Nat.add_le_add (Nat.add_le_add hhi_le hPi_le) hQi_le
      _ = H + (i + (d - i)) * L := by ring
      _ = H + d * L := by rw [Nat.add_sub_of_le hid]
  exact hN_le_Gdeg.trans hGdeg_le

/-- **Mérai–Winterhof lower bound**: if `h : Polynomial (Polynomial K)` has degree
`d = h.natDegree ≥ 2`, vanishes at `PowerSeries.mk s`, has no roots in `RatFunc K`, and has
coefficient height `H = (Finset.range (d + 1)).sup (fun i ↦ (h.coeff i).natDegree)`, then for
all `N ≥ 1`, `((N : ℝ) - (H : ℝ)) / (d : ℝ) ≤ (nthLinearComplexity s N : ℝ)`. -/
theorem nthLinearComplexity_lower_of_aeval_eq_zero
    {s : ℕ → K} {h : Polynomial (Polynomial K)} (hd : 2 ≤ h.natDegree)
    (heval : Polynomial.aeval (PowerSeries.mk s) h = 0)
    (hno : ∀ r : RatFunc K, Polynomial.aeval r h ≠ 0) (N : ℕ) :
    ((N : ℝ) - (((Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) : ℕ) : ℝ)) /
        (h.natDegree : ℝ) ≤
      (nthLinearComplexity s N : ℝ) := by
  have hnat := nat_bound_lower_of_aeval_eq_zero heval hno N
  have hreal : (N : ℝ) ≤
      (((Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) : ℕ) : ℝ) +
        (h.natDegree : ℝ) * (nthLinearComplexity s N : ℝ) := by
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (h.natDegree : ℝ) := by
    exact_mod_cast (by omega : 0 < h.natDegree)
  rw [div_le_iff₀ hd_pos]
  linarith

/-- **Mérai–Winterhof upper bound**: under the hypotheses of
`nthLinearComplexity_lower_of_aeval_eq_zero`, for all `N : ℕ`,
`(nthLinearComplexity s N : ℝ) ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ) * (N : ℝ) + (H : ℝ) / (d : ℝ) + 1`. -/
theorem nthLinearComplexity_upper_of_aeval_eq_zero
    {s : ℕ → K} {h : Polynomial (Polynomial K)} (hd : 2 ≤ h.natDegree)
    (heval : Polynomial.aeval (PowerSeries.mk s) h = 0)
    (hno : ∀ r : RatFunc K, Polynomial.aeval r h ≠ 0) (N : ℕ) :
    (nthLinearComplexity s N : ℝ) ≤
      ((h.natDegree - 1 : ℕ) : ℝ) / (h.natDegree : ℝ) * (N : ℝ) +
        (((Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) : ℕ) : ℝ) /
          (h.natDegree : ℝ) + 1 := by
  let d : ℕ := h.natDegree
  let H : ℕ := (Finset.range (d + 1)).sup (fun i ↦ (h.coeff i).natDegree)
  let L_N : ℕ := nthLinearComplexity s N
  have hnat_upper : d * L_N ≤ (d - 1) * N + H + d := by
    by_cases hLN_le : L_N ≤ 1
    · have h1 : d * L_N ≤ d * 1 := Nat.mul_le_mul_left d hLN_le
      dsimp only [d, H, L_N] at *
      omega
    · classical
      have hex : ∃ k : ℕ, nthLinearComplexity s k = L_N := ⟨N, rfl⟩
      let k₀ := Nat.find hex
      have hk₀_eq : nthLinearComplexity s k₀ = L_N := Nat.find_spec hex
      have hk₀_le : k₀ ≤ N := Nat.find_min' hex rfl
      have hk₀_pos : 0 < k₀ := by
        by_contra! h0
        have hk₀0 : k₀ = 0 := by omega
        rw [hk₀0, nthLinearComplexity_zero] at hk₀_eq
        omega
      let M : ℕ := k₀ - 1
      have hM_succ : M + 1 = k₀ := by omega
      have hM_lt_N : M < N := by omega
      have hM_jump : nthLinearComplexity s (M + 1) = L_N := by rw [hM_succ, hk₀_eq]
      have hLM_lt : nthLinearComplexity s M < L_N := by
        have hle : nthLinearComplexity s M ≤ L_N := by
          rw [← hM_jump]
          exact nthLinearComplexity_mono s (Nat.le_succ M)
        have hne : nthLinearComplexity s M ≠ L_N :=
          Nat.find_min hex (by omega : M < k₀)
        omega
      have hjump_eq : L_N = M + 1 - nthLinearComplexity s M := by
        rw [← hM_jump]
        exact nthLinearComplexity_succ_eq_sub (by rw [hM_jump]; exact hLM_lt)
      have hM_pos : 1 ≤ M := by
        by_contra! h0
        have hM0 : M = 0 := by omega
        rw [hM0, nthLinearComplexity_zero] at hjump_eq
        omega
      have hLM_le_M : nthLinearComplexity s M ≤ M := nthLinearComplexity_le s M
      have hM_lower : M ≤ H + d * nthLinearComplexity s M :=
        nat_bound_lower_of_aeval_eq_zero heval hno M
      have hLN_le_M : L_N ≤ M + 1 := by omega
      have hLM_eq : nthLinearComplexity s M = M + 1 - L_N := by omega
      rw [hLM_eq] at hM_lower
      have hmul_sub : d * (M + 1 - L_N) = d * (M + 1) - d * L_N := Nat.mul_sub_left_distrib _ _ _
      have hdLN_le : d * L_N ≤ d * (M + 1) := Nat.mul_le_mul_left d hLN_le_M
      have hlin_sub : d * (M + 1 - L_N) + d * L_N = d * (M + 1) := by
        rw [hmul_sub, Nat.sub_add_cancel hdLN_le]
      have hd_split : d * (M + 1) = (d - 1) * M + M + d := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [hd']
        simp
        ring
      have hmono_M : (d - 1) * M ≤ (d - 1) * N := Nat.mul_le_mul_left (d - 1) hM_lt_N.le
      dsimp only [d, H, L_N] at *
      omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (by omega : 0 < d)
  have hreal_upper : (d : ℝ) * (L_N : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * (N : ℝ) + (H : ℝ) + (d : ℝ) := by
    exact_mod_cast hnat_upper
  have hdiv : ((d : ℝ) * (L_N : ℝ)) / (d : ℝ) ≤
      (((d - 1 : ℕ) : ℝ) * (N : ℝ) + (H : ℝ) + (d : ℝ)) / (d : ℝ) :=
    div_le_div_of_nonneg_right hreal_upper hd_pos.le
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [mul_div_cancel_left₀ _ hd_ne] at hdiv
  calc
    (L_N : ℝ) ≤ (((d - 1 : ℕ) : ℝ) * (N : ℝ) + (H : ℝ) + (d : ℝ)) / (d : ℝ) := hdiv
    _ = ((d - 1 : ℕ) : ℝ) / (d : ℝ) * (N : ℝ) + (H : ℝ) / (d : ℝ) + 1 := by
      rw [add_div, add_div, div_self hd_ne, mul_div_right_comm]

/-- **Mérai–Winterhof two-sided linear complexity theorem**: under the hypotheses of
`nthLinearComplexity_lower_of_aeval_eq_zero`, for all `N : ℕ`, both the lower and upper bounds
hold simultaneously. -/
theorem nthLinearComplexity_bounds_of_aeval_eq_zero
    {s : ℕ → K} {h : Polynomial (Polynomial K)} (hd : 2 ≤ h.natDegree)
    (heval : Polynomial.aeval (PowerSeries.mk s) h = 0)
    (hno : ∀ r : RatFunc K, Polynomial.aeval r h ≠ 0) (N : ℕ) :
    ((N : ℝ) - (((Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) : ℕ) : ℝ)) /
          (h.natDegree : ℝ) ≤
        (nthLinearComplexity s N : ℝ) ∧
      (nthLinearComplexity s N : ℝ) ≤
        ((h.natDegree - 1 : ℕ) : ℝ) / (h.natDegree : ℝ) * (N : ℝ) +
          (((Finset.range (h.natDegree + 1)).sup (fun i ↦ (h.coeff i).natDegree) : ℕ) : ℝ) /
            (h.natDegree : ℝ) + 1 :=
  ⟨nthLinearComplexity_lower_of_aeval_eq_zero hd heval hno N,
    nthLinearComplexity_upper_of_aeval_eq_zero hd heval hno N⟩

end MeraiWinterhof

/-! ### 4. Base Case and Sharpness Witnesses -/

section Witnesses

variable {K : Type*} [Field K]

/-- The all-zero sequence has `N`-th linear complexity `0` for every `N : ℕ`. -/
@[simp]
theorem nthLinearComplexity_zero_seq (N : ℕ) :
    nthLinearComplexity (fun _ : ℕ ↦ (0 : K)) N = 0 := by
  refine Nat.eq_zero_of_le_zero (nthLinearComplexity_le_of_isLinearRecurrenceOfLength ?_)
  refine ⟨0, 1, by simp, by simp, fun _ ↦ rfl, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun n _ ↦ ?_⟩
  have hmk : PowerSeries.mk (fun _ : ℕ ↦ (0 : K)) = 0 := by
    ext k
    simp
  simp [hmk]

/-- The constant sequence `s n = 1` has `N`-th linear complexity `1` for every `N ≥ 1`. -/
theorem nthLinearComplexity_one_seq {N : ℕ} (hN : 1 ≤ N) :
    nthLinearComplexity (fun _ : ℕ ↦ (1 : K)) N = 1 := by
  refine le_antisymm ?_ ?_
  · refine nthLinearComplexity_le_of_isLinearRecurrenceOfLength
      ⟨1, 1 - Polynomial.X, ?_, ?_, fun h0 ↦ absurd h0 one_ne_zero, fun _ ↦ by simp, fun n _ ↦ ?_⟩
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · have hcoe : ((1 - Polynomial.X : Polynomial K) : PowerSeries K) = 1 - PowerSeries.X := by
        simp
      rw [hcoe, sub_mul, one_mul, map_sub]
      cases n with
      | zero =>
        simp
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_self,
          Polynomial.coeff_one]
        simp
  · by_contra! hlt
    have h0 : nthLinearComplexity (fun _ : ℕ ↦ (1 : K)) N = 0 := by omega
    obtain ⟨P, Q, hQ0, hQd, hP0, _, hagree⟩ :=
      isLinearRecurrenceOfLength_nthLinearComplexity (fun _ : ℕ ↦ (1 : K)) N
    rw [h0] at hQd hP0
    have hQ1 : Q = 1 := Polynomial.eq_C_of_natDegree_le_zero hQd |>.trans (by simp [hQ0])
    have h := hagree 0 hN
    rw [hQ1, hP0 rfl, Polynomial.coe_one, one_mul, PowerSeries.coeff_mk, Polynomial.coeff_zero] at h
    exact one_ne_zero h

end Witnesses

end Coding

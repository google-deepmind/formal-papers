module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainMainTerm
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainGrowth
import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.SaddlePoint
import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics
import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Erdős–Loxton Theorems and Pointwise Order Conjecture for Divisor-Chain Partitions

This module records the published $\Omega$-theorem pillar and the unconditionally proved
unrestricted asymptotic theorem from P. Erdős and J. H. Loxton (*Some problems in partitio
numerorum*, J. Austral. Math. Soc. Ser. A 27 (1979), 319–332), together with the open pointwise
order conjecture for distinct divisor-chain partitions and unconditional base-case and sharpness
theorems under standard Lean axioms:
- **Open pointwise order conjecture**: `PaperLib.Nat.DistinctDivisorChainOrderConjecture`,
  expressing $b(n) \asymp n^{\rho - 1}$ on composite $n$ and $a(n) \asymp n^{\rho - 1}$ on all
  $n$, along with its explicit constant characterization
  `PaperLib.Nat.distinctDivisorChainOrderConjecture_iff` and the unconditional prime obstruction
  `PaperLib.Nat.not_strictDivisorChainCount_isTheta_all` ($b(p) = 1$).
- **Erdős–Loxton $\Omega$-theorem (1979, Theorem 2)**: the canonical missing-pillar megatheorem
  `PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_sub_isBigO` asserting that no
  $\varepsilon > 0$ achieves $A(x) - c x^{\rho} = O(x^{\rho - \varepsilon})$, its
  `@[megatheorem_corollary]` consequence
  `PaperLib.Nat.not_exists_pos_strictDivisorChainSum_sub_isBigO` for $B(x)$, and unconditional
  theorems (under standard Lean axioms) for $c = 0$
  (`PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_rpow_isBigO`) and $\varepsilon = 0$
  (`PaperLib.Nat.distinctDivisorChainSum_sub_isBigO_rpow`).
- **Erdős–Loxton unrestricted divisor-chain asymptotic (1979, Theorem 3)**: proved unconditionally
  under standard Lean axioms (`PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_mainTerm`,
  via `PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.SaddlePoint`), asserting
  $\log f(n) = M(n) + V\bigl((\log n - \log\log n)/\log 2\bigr) + o(1)$ for a $1$-periodic
  function $V : \mathbb{R} \to \mathbb{R}$, together with its expanded corollary
  `PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded` and the $O((\log\log n)^2)$ base
  case `PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_isBigO`.

## Main declarations

- `PaperLib.Nat.strictDivisorChainCount_pos_of_two_le`,
  `PaperLib.Nat.distinctDivisorChainCount_pos`.
- `PaperLib.Nat.DistinctDivisorChainOrderConjecture`,
  `PaperLib.Nat.distinctDivisorChainOrderConjecture_def`,
  `PaperLib.Nat.distinctDivisorChainOrderConjecture_iff`.
- `PaperLib.Nat.not_eventually_rpow_le_strictDivisorChainCount`,
  `PaperLib.Nat.not_strictDivisorChainCount_isTheta_all`.
- `PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_sub_isBigO`,
  `PaperLib.Nat.not_exists_pos_strictDivisorChainSum_sub_isBigO`.
- `PaperLib.Nat.not_exists_pos_distinctDivisorChainSum_rpow_isBigO`,
  `PaperLib.Nat.distinctDivisorChainSum_sub_isBigO_rpow`.
- `PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_mainTerm`,
  `PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded`,
  `PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_isBigO`.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset Nat
open scoped Topology

namespace PaperLib.Nat

open PaperLib.NumberTheory.DivisorPartition

/-! ### 1. Pointwise positivity, open order conjecture, and prime obstruction -/

/-- For every `n ≥ 2`, `strictDivisorChainCount n` is strictly positive, witnessed by `{n}`. -/
theorem strictDivisorChainCount_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < strictDivisorChainCount n := by
  rw [strictDivisorChainCount_def]
  refine Finset.card_pos.2 ⟨Partition.indiscrete n, mem_strictDivisorChainPartitions.2
    ⟨Partition.isDistinctDivisorChain_indiscrete n, ?_⟩⟩
  rw [Partition.indiscrete_parts (by omega), Multiset.mem_singleton]; omega

/-- For every `n : ℕ`, `distinctDivisorChainCount n` is strictly positive, witnessed by `{n}`. -/
theorem distinctDivisorChainCount_pos (n : ℕ) : 0 < distinctDivisorChainCount n := by
  rw [distinctDivisorChainCount_def]
  exact Finset.card_pos.2 ⟨Partition.indiscrete n,
    mem_distinctDivisorChainPartitions.2 (Partition.isDistinctDivisorChain_indiscrete n)⟩

/-- **Distinct divisor-chain order conjecture**: as `n → ∞`, `b(n) ≍ n^(ρ - 1)` along composite
`n` and `a(n) ≍ n^(ρ - 1)` for all `n`, where `ρ = Real.kalmarConstant`. -/
def DistinctDivisorChainOrderConjecture : Prop :=
  ((fun n : ℕ ↦ (strictDivisorChainCount n : ℝ))
    =Θ[atTop ⊓ Filter.principal {n : ℕ | 2 ≤ n ∧ ¬ n.Prime}]
    fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) ∧
  ((fun n : ℕ ↦ (distinctDivisorChainCount n : ℝ)) =Θ[atTop]
    fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1))

/-- Unfolded equality for `PaperLib.Nat.DistinctDivisorChainOrderConjecture`. -/
theorem distinctDivisorChainOrderConjecture_def :
    DistinctDivisorChainOrderConjecture =
      (((fun n : ℕ ↦ (strictDivisorChainCount n : ℝ))
        =Θ[atTop ⊓ Filter.principal {n : ℕ | 2 ≤ n ∧ ¬ n.Prime}]
        fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) ∧
      ((fun n : ℕ ↦ (distinctDivisorChainCount n : ℝ)) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1))) := by rfl

private lemma extend_finite_prefix_bounds {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ n : ℕ, P n → 0 < f n)
    (hge : ∀ n : ℕ, P n → 1 ≤ n)
    (N : ℕ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ, n < N → P n →
      c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1) := by
  induction N with
  | zero => exact ⟨1, one_pos, 1, one_pos, fun _ hn _ ↦ (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
    rcases ih with ⟨c₁, hc₁, c₂, hc₂, hih⟩
    by_cases hPN : P N
    · have hN1 : 1 ≤ N := hge N hPN
      have hN_pos : (0 : ℝ) < (N : ℝ) ^ (Real.kalmarConstant - 1) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.2 hN1) _
      have hfN_pos : (0 : ℝ) < (f N : ℝ) := Nat.cast_pos.2 (hf N hPN)
      let r : ℝ := (f N : ℝ) / (N : ℝ) ^ (Real.kalmarConstant - 1)
      have hr_pos : 0 < r := _root_.div_pos hfN_pos hN_pos
      refine ⟨min c₁ r, lt_min hc₁ hr_pos, max c₂ r, lt_max_of_lt_left hc₂, fun n hn hPn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | h_eq
      · rcases hih n hlt hPn with ⟨hlo, hhi⟩
        have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hg0).trans hlo,
          hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0)⟩
      · have hr_eq : r * (N : ℝ) ^ (Real.kalmarConstant - 1) = (f N : ℝ) :=
          div_mul_cancel₀ _ hN_pos.ne'
        rw [h_eq]
        exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le).trans_eq hr_eq,
          hr_eq.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le)⟩
    · refine ⟨c₁, hc₁, c₂, hc₂, fun n hn hPn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
      · exact hih n hlt hPn
      · exact absurd hPn hPN

private lemma isTheta_rpow_iff_global {f : ℕ → ℕ} {P : ℕ → Prop}
    (hf : ∀ n : ℕ, P n → 0 < f n) (hge : ∀ n : ℕ, P n → 1 ≤ n) :
    ((fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop ⊓ Filter.principal {n : ℕ | P n}]
      fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ, P n →
        c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (f n : ℝ) ∧
        (f n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1) := by
  constructor
  · rintro ⟨hfg, hgf⟩
    rcases hfg.bound with ⟨C₂, hC₂⟩
    rcases hgf.bound with ⟨C₁, hC₁⟩
    rw [Filter.eventually_inf_principal] at hC₂ hC₁
    rcases Filter.eventually_atTop.1 (hC₂.and hC₁) with ⟨N, hN⟩
    rcases extend_finite_prefix_bounds hf hge N with ⟨a₁, ha₁, a₂, ha₂, hpre⟩
    let d₁ := max C₁ 1
    let d₂ := max C₂ 1
    have hd₁ : 0 < d₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hd₂ : 0 < d₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨min a₁ d₁⁻¹, lt_min ha₁ (inv_pos.2 hd₁), max a₂ d₂, lt_max_of_lt_left ha₂,
      fun n hPn ↦ ?_⟩
    have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hnN : n < N
    · rcases hpre n hnN hPn with ⟨hlo, hhi⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hg0).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0)⟩
    · have hn_ge : N ≤ n := Nat.le_of_not_lt hnN
      rcases hN n hn_ge with ⟨h2, h1⟩
      have h2' := h2 hPn
      have h1' := h1 hPn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg0] at h2' h1'
      have hlo : d₁⁻¹ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (f n : ℝ) := by
        rw [inv_mul_le_iff₀ hd₁]
        exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have hhi : (f n : ℝ) ≤ d₂ * (n : ℝ) ^ (Real.kalmarConstant - 1) :=
        h2'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0)
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hg0).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg0)⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hbd⟩
    refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩ <;>
    · rw [Filter.eventually_inf_principal]
      refine Filter.Eventually.of_forall fun n hPn ↦ ?_
      have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hg0]
      rcases hbd n hPn with ⟨hlo, hhi⟩
      first | exact hhi | exact (le_inv_mul_iff₀ hc₁).2 hlo

/-- Explicit two-sided constant characterization of
`PaperLib.Nat.DistinctDivisorChainOrderConjecture`. -/
theorem distinctDivisorChainOrderConjecture_iff :
    DistinctDivisorChainOrderConjecture ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
        (∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
          c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (strictDivisorChainCount n : ℝ) ∧
          (strictDivisorChainCount n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1)) ∧
        (∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (distinctDivisorChainCount n : ℝ) ∧
          (distinctDivisorChainCount n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1)) := by
  have hb_iff := isTheta_rpow_iff_global
    (f := strictDivisorChainCount) (P := fun n ↦ 2 ≤ n ∧ ¬ n.Prime)
    (fun _ hn ↦ strictDivisorChainCount_pos_of_two_le hn.1) (fun _ hn ↦ by omega)
  have ha_iff := isTheta_rpow_iff_global
    (f := distinctDivisorChainCount) (P := fun n ↦ 1 ≤ n)
    (fun n _ ↦ distinctDivisorChainCount_pos n) (fun _ hn ↦ hn)
  have ha_inf : (atTop : Filter ℕ) ⊓ Filter.principal {n : ℕ | 1 ≤ n} = atTop :=
    inf_eq_left.2 (Filter.le_principal_iff.2 (Filter.eventually_ge_atTop 1))
  rw [ha_inf] at ha_iff
  rw [distinctDivisorChainOrderConjecture_def, hb_iff, ha_iff]
  constructor
  · rintro ⟨⟨b₁, hb₁, b₂, hb₂, hb⟩, ⟨a₁, ha₁, a₂, ha₂, ha⟩⟩
    refine ⟨min b₁ a₁, lt_min hb₁ ha₁, max b₂ a₂, lt_max_of_lt_left hb₂,
      fun n hn2 hnp ↦ ?_, fun n hn1 ↦ ?_⟩
    · have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rcases hb n ⟨hn2, hnp⟩ with ⟨hlo, hhi⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hg0).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg0)⟩
    · have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rcases ha n hn1 with ⟨hlo, hhi⟩
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hg0).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg0)⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hb, ha⟩
    exact ⟨⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ hb n hn.1 hn.2⟩,
      ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ha n hn⟩⟩

/-- **Prime obstruction to `b(n) ≍ n^(ρ - 1)`**: for any `c > 0`, `c * n^(ρ - 1) ≤ b(n)` fails
along the primes since `b(p) = 1` while `p^(ρ - 1) → ∞`. -/
theorem not_eventually_rpow_le_strictDivisorChainCount {c : ℝ} (hc : 0 < c) :
    ¬ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (strictDivisorChainCount n : ℝ) := by
  intro hev
  rcases Filter.eventually_atTop.1 hev with ⟨N₀, hN₀⟩
  have hlim : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (Real.kalmarConstant - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 Real.one_lt_kalmarConstant)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc
  rcases Filter.eventually_atTop.1 (hlim.eventually_gt_atTop 1) with ⟨N₁, hN₁⟩
  rcases Nat.exists_infinite_primes (max N₀ N₁) with ⟨p, hp_ge, hp_prime⟩
  have h1 : 1 < c * (p : ℝ) ^ (Real.kalmarConstant - 1) := hN₁ p ((le_max_right _ _).trans hp_ge)
  have h2 := hN₀ p ((le_max_left _ _).trans hp_ge)
  rw [strictDivisorChainCount_prime hp_prime, Nat.cast_one] at h2
  linarith

/-- Dropping the composite-integer restriction in
`PaperLib.Nat.DistinctDivisorChainOrderConjecture` for `strictDivisorChainCount` is false
unconditionally under standard Lean axioms. -/
theorem not_strictDivisorChainCount_isTheta_all :
    ¬ ((fun n : ℕ ↦ (strictDivisorChainCount n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) := by
  intro hΘ
  rcases hΘ.2.bound with ⟨C, hC⟩
  let d := max C 1
  have hd : 0 < d := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine not_eventually_rpow_le_strictDivisorChainCount (inv_pos.2 hd) ?_
  filter_upwards [hC] with n hn
  have hg0 : 0 ≤ (n : ℝ) ^ (Real.kalmarConstant - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg hg0, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  rw [inv_mul_le_iff₀ hd]
  exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))

/-! ### 2. Private comparison bounds `G(x / 2) - 1 ≤ B(x) ≤ G(x)` for unconditional base cases -/

private def ratioList : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t => (a / b) :: ratioList (b :: t)

private def chainList : List ℕ → List ℕ
  | [] => []
  | [d] => [d]
  | d :: r => match chainList r with
    | [] => []
    | a :: t => (d * a) :: a :: t

private def headOrZero : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

private lemma ratioList_mem_gt_one : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a ∧ b < a) → (∀ x ∈ l, 2 ≤ x) →
    ∀ d ∈ ratioList l, 1 < d
  | [], _, _, _, hd => by simp [ratioList] at hd
  | [a], _, h2, d, hd => by
    simp only [ratioList, List.mem_singleton] at hd
    exact hd ▸ h2 a List.mem_cons_self
  | a :: b :: t, hc, h2, d, hd => by
    have hbt := List.isChain_cons_cons.1 hc
    simp only [ratioList, List.mem_cons] at hd
    rcases hd with rfl | hd_t
    · have hb2 : 2 ≤ b := h2 b (List.mem_cons.2 (Or.inr List.mem_cons_self))
      rcases hbt.1.1 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ (by omega)]
      nlinarith [hbt.1.2]
    · exact ratioList_mem_gt_one hbt.2 (fun x hx ↦ h2 x (List.mem_cons_of_mem a hx)) d hd_t

private lemma ratioList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → ratioList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [ratioList]
  | _ :: _ :: _, _ => by simp [ratioList]

private lemma ratioList_prod : ∀ {l : List ℕ}, l ≠ [] →
    (l.IsChain fun a b ↦ b ∣ a) → (ratioList l).prod = headOrZero l
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [ratioList, headOrZero]
  | a :: b :: t, _, hc => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := ratioList_prod (List.cons_ne_nil b t) hbt.2
    simp only [ratioList, List.prod_cons, ih, headOrZero]
    exact Nat.div_mul_cancel hbt.1

private lemma chainList_ratioList : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a) → chainList (ratioList l) = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, hc => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := chainList_ratioList hbt.2
    have hne := ratioList_ne_nil (List.cons_ne_nil b t)
    dsimp only [ratioList]
    cases hr : ratioList (b :: t) with
    | nil => exact absurd hr hne
    | cons d r =>
      rw [hr] at ih
      dsimp only [chainList]
      rw [ih]
      simp [Nat.div_mul_cancel hbt.1]

private lemma chainList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → chainList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [chainList]
  | _ :: r :: t, _ => by
    have ih := chainList_ne_nil (List.cons_ne_nil r t)
    dsimp only [chainList]
    cases h : chainList (r :: t) with
    | nil => exact absurd h ih
    | cons _ _ => simp

private lemma chainList_spec : ∀ {l : List ℕ}, l ≠ [] → (∀ d ∈ l, 1 < d) →
    headOrZero (chainList l) = l.prod ∧
    (chainList l).IsChain (fun a b ↦ b ∣ a ∧ b < a) ∧
    (∀ x ∈ chainList l, 2 ≤ x) ∧
    (chainList l).sum < 2 * l.prod ∧
    ratioList (chainList l) = l
  | [], h, _ => absurd rfl h
  | [d], _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    refine ⟨by simp [chainList, headOrZero], .singleton d, fun x hx ↦ ?_, ?_, rfl⟩
    · simp only [chainList, List.mem_singleton] at hx; omega
    · simp only [chainList, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]; omega
  | d :: r :: t, _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    have hne := chainList_ne_nil (List.cons_ne_nil r t)
    rcases chainList_spec (List.cons_ne_nil r t) (fun x hx ↦ h1 x (List.mem_cons_of_mem d hx))
      with ⟨hhead, hch, h2, hsum, hrat⟩
    cases hcl : chainList (r :: t) with
    | nil => exact absurd hcl hne
    | cons a s =>
      rw [hcl] at hhead hch h2 hsum hrat
      dsimp only [headOrZero] at hhead
      have ha2 : 2 ≤ a := h2 a List.mem_cons_self
      have hda_gt : a < d * a := by nlinarith
      have heq_step : chainList (d :: r :: t) = (d * a) :: a :: s := by
        dsimp only [chainList]; rw [hcl]
      rw [heq_step]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [headOrZero, hhead]
      · exact List.isChain_cons_cons.2 ⟨⟨dvd_mul_left a d, hda_gt⟩, hch⟩
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · nlinarith
        · exact h2 x hx'
      · simp only [List.sum_cons, List.prod_cons, ← hhead] at hsum ⊢
        nlinarith
      · simp only [ratioList, Nat.mul_div_cancel _ (by omega : 0 < a), hrat]

private def partitionOfChain (l : List ℕ) (h2 : ∀ x ∈ l, 2 ≤ x) : Partition l.sum where
  parts := (l : Multiset ℕ)
  parts_pos hx := by have := h2 _ (Multiset.mem_coe.1 hx); omega
  parts_sum := by simp

private lemma strictDivisorChainSum_le_kalmarSum (x : ℝ) :
    strictDivisorChainSum x ≤ Real.kalmarSum x := by
  rw [strictDivisorChainSum_def, Real.kalmarSum_def]
  simp_rw [strictDivisorChainCount_def, ArithmeticFunction.orderedFactorization_apply]
  have hcast : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, (#(strictDivisorChainPartitions n) : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 N, (#(m.orderedFactorizations) : ℝ) := fun N ↦ by
    have hcard : #((Finset.Icc 1 N).sigma strictDivisorChainPartitions) ≤
        #((Finset.Icc 1 N).sigma Nat.orderedFactorizations) :=
      Finset.card_le_card_of_injOn
        (f := fun p : Σ n : ℕ, Partition n ↦
          ⟨headOrZero (p.2.parts.sort (· ≥ ·)), ratioList (p.2.parts.sort (· ≥ ·))⟩)
        (s := (Finset.Icc 1 N).sigma strictDivisorChainPartitions)
        (t := (Finset.Icc 1 N).sigma Nat.orderedFactorizations)
        (fun ⟨n, p⟩ hp ↦ by
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp) with ⟨hn, hp_mem⟩
          dsimp only at hn hp_mem
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
          obtain ⟨hp_dist, hp1⟩ := mem_strictDivisorChainPartitions.1 hp_mem
          have hsort_sum : (p.parts.sort (· ≥ ·)).sum = n := by
            rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
          have hl_ne : p.parts.sort (· ≥ ·) ≠ [] := by
            intro h0
            rw [h0, List.sum_nil] at hsort_sum
            omega
          have h2 : ∀ z ∈ p.parts.sort (· ≥ ·), 2 ≤ z := fun z hz ↦ by
            have hz_mem : z ∈ p.parts := (Multiset.mem_sort _).1 hz
            have hpos := p.parts_pos hz_mem
            have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
            omega
          have hch_lt := Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp_dist
          have hch := hch_lt.imp fun _ _ h ↦ h.1
          cases hsort_eq : p.parts.sort (· ≥ ·) with
          | nil => exact absurd hsort_eq hl_ne
          | cons hd tl =>
            have hhead_val : headOrZero (p.parts.sort (· ≥ ·)) = hd := by
              rw [hsort_eq]; rfl
            have hhd_mem : hd ∈ p.parts.sort (· ≥ ·) := hsort_eq ▸ List.mem_cons_self
            have hhead_pos : 1 ≤ headOrZero (p.parts.sort (· ≥ ·)) := by
              rw [hhead_val]; have := h2 hd hhd_mem; omega
            have hhead_ne0 : headOrZero (p.parts.sort (· ≥ ·)) ≠ 0 := by omega
            have hhead_le : headOrZero (p.parts.sort (· ≥ ·)) ≤ n := by
              rw [hhead_val, ← hsort_sum, hsort_eq, List.sum_cons]; omega
            have hprod : (ratioList (p.parts.sort (· ≥ ·))).prod =
                headOrZero (p.parts.sort (· ≥ ·)) := ratioList_prod hl_ne hch
            exact Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hhead_pos, hhead_le.trans hnN⟩,
              (Nat.mem_orderedFactorizations hhead_ne0).2
                ⟨ratioList_mem_gt_one hch_lt h2, hprod⟩⟩)
        (fun ⟨n₁, p₁⟩ hp₁ ⟨n₂, p₂⟩ hp₂ heq ↦ by
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp₁) with ⟨_, hpm₁⟩
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp₂) with ⟨_, hpm₂⟩
          dsimp only at hpm₁ hpm₂
          have hc₁ := Partition.isDivisorChain_iff.1
            (Partition.isDistinctDivisorChain_iff.1
              (mem_strictDivisorChainPartitions.1 hpm₁).1).2
          have hc₂ := Partition.isDivisorChain_iff.1
            (Partition.isDistinctDivisorChain_iff.1
              (mem_strictDivisorChainPartitions.1 hpm₂).1).2
          have hrat : ratioList (p₁.parts.sort (· ≥ ·)) = ratioList (p₂.parts.sort (· ≥ ·)) := by
            simpa using congrArg Sigma.snd heq
          have hsort : p₁.parts.sort (· ≥ ·) = p₂.parts.sort (· ≥ ·) := by
            rw [← chainList_ratioList hc₁, hrat, chainList_ratioList hc₂]
          have hparts : p₁.parts = p₂.parts := by
            rw [← Multiset.sort_eq p₁.parts (· ≥ ·), hsort, Multiset.sort_eq]
          have hn_eq : n₁ = n₂ := by
            have := congrArg Multiset.sum hparts; rwa [p₁.parts_sum, p₂.parts_sum] at this
          subst hn_eq; congr 1; exact Partition.ext hparts)
    rw [Finset.card_sigma, Finset.card_sigma] at hcard
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).2 hcard
  exact hcast ⌊x⌋₊

private lemma kalmarSum_half_sub_one_le_strictDivisorChainSum {x : ℝ} (hx : 2 ≤ x) :
    Real.kalmarSum (x / 2) - 1 ≤ strictDivisorChainSum x := by
  have hx2 : 1 ≤ ⌊x / 2⌋₊ := (Nat.one_le_floor_iff (x / 2)).2 (by linarith)
  have hsplit : Real.kalmarSum (x / 2) =
      1 + ∑ m ∈ Finset.Icc 2 ⌊x / 2⌋₊, (#(m.orderedFactorizations) : ℝ) := by
    rw [Real.kalmarSum_def, ← Finset.insert_Icc_add_one_left_eq_Icc hx2,
      Finset.sum_insert (by simp), ArithmeticFunction.orderedFactorization_apply,
      Nat.orderedFactorizations_one, Finset.card_singleton, Nat.cast_one]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [ArithmeticFunction.orderedFactorization_apply])
  have hle : ∑ m ∈ Finset.Icc 2 ⌊x / 2⌋₊, (#(m.orderedFactorizations) : ℝ) ≤
      strictDivisorChainSum x := by
    rw [strictDivisorChainSum_def]
    simp_rw [strictDivisorChainCount_def]
    have hcard : #((Finset.Icc 2 ⌊x / 2⌋₊).sigma Nat.orderedFactorizations) ≤
        #((Finset.Icc 1 ⌊x⌋₊).sigma strictDivisorChainPartitions) :=
      Finset.card_le_card_of_injOn
        (f := fun q : Σ m : ℕ, List ℕ ↦
          ⟨(chainList q.2).sum,
            if h2 : ∀ z ∈ chainList q.2, 2 ≤ z then partitionOfChain (chainList q.2) h2
            else default⟩)
        (s := (Finset.Icc 2 ⌊x / 2⌋₊).sigma Nat.orderedFactorizations)
        (t := (Finset.Icc 1 ⌊x⌋₊).sigma strictDivisorChainPartitions)
        (fun ⟨m, l⟩ hq ↦ by
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq) with ⟨hm, hl⟩
          dsimp only at hm hl
          obtain ⟨hm2, hm_fl⟩ := Finset.mem_Icc.1 hm
          obtain ⟨h1, hprod⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl
          have hl_ne : l ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod; omega
          have hne := chainList_ne_nil hl_ne
          rcases chainList_spec hl_ne h1 with ⟨_, hch_lt, h2, hsum_lt, _⟩
          have hm_real : (m : ℝ) ≤ x / 2 :=
            (Nat.cast_le.2 hm_fl).trans (Nat.floor_le (by linarith))
          have hsum_le_x : ((chainList l).sum : ℝ) ≤ x := by
            have : ((chainList l).sum : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hprod ▸ hsum_lt
            linarith
          have hsum_pos : 1 ≤ (chainList l).sum := by
            cases hcl : chainList l with
            | nil => exact absurd hcl hne
            | cons a s =>
              have := h2 a (hcl ▸ List.mem_cons_self); simp only [List.sum_cons]; omega
          dsimp only; rw [dite_eq_left h2]
          refine Finset.mem_sigma.2
            ⟨Finset.mem_Icc.2 ⟨hsum_pos, Nat.le_floor hsum_le_x⟩,
              mem_strictDivisorChainPartitions.2 ⟨?_, ?_⟩⟩
          · exact Partition.isDistinctDivisorChain_iff_exists_list.2
              ⟨chainList l, rfl, hch_lt⟩
          · change ¬ 1 ∈ ((chainList l : Multiset ℕ)); rw [Multiset.mem_coe]
            intro h1_mem; have := h2 1 h1_mem; omega)
        (fun ⟨m₁, l₁⟩ hq₁ ⟨m₂, l₂⟩ hq₂ heq ↦ by
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₁) with ⟨hm₁, hl₁⟩
          rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₂) with ⟨hm₂, hl₂⟩
          dsimp only at hm₁ hl₁ hm₂ hl₂
          have hm₁2 : 2 ≤ m₁ := (Finset.mem_Icc.1 hm₁).1
          have hm₂2 : 2 ≤ m₂ := (Finset.mem_Icc.1 hm₂).1
          obtain ⟨h1₁, hprod₁⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₁
          obtain ⟨h1₂, hprod₂⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₂
          have hne₁ : l₁ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod₁; omega
          have hne₂ : l₂ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod₂; omega
          rcases chainList_spec hne₁ h1₁ with ⟨_, hch₁, h2₁, _, hrat₁⟩
          rcases chainList_spec hne₂ h1₂ with ⟨_, hch₂, h2₂, _, hrat₂⟩
          have hparts : (chainList l₁ : Multiset ℕ) = (chainList l₂ : Multiset ℕ) := by
            have := congrArg (fun p : Σ n : ℕ, Partition n ↦ p.2.parts) heq
            dsimp only at this
            rwa [dite_eq_left h2₁, dite_eq_left h2₂] at this
          have hch_eq : chainList l₁ = chainList l₂ := by
            have hd₁ : (chainList l₁).Pairwise (· ≥ ·) := by
              rw [← List.isChain_iff_pairwise]
              exact hch₁.imp fun _ _ h ↦ h.2.le
            have hd₂ : (chainList l₂).Pairwise (· ≥ ·) := by
              rw [← List.isChain_iff_pairwise]
              exact hch₂.imp fun _ _ h ↦ h.2.le
            exact (Multiset.coe_eq_coe.1 hparts).eq_of_pairwise' hd₁ hd₂
          have hl_eq : l₁ = l₂ := by rw [← hrat₁, hch_eq, hrat₂]
          have hm_eq : m₁ = m₂ := by rw [← hprod₁, hl_eq, hprod₂]
          subst hm_eq hl_eq; rfl)
    rw [Finset.card_sigma, Finset.card_sigma] at hcard
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).2 hcard
  linarith

/-! ### 3. Erdős–Loxton (1979) published external pillar, corollaries, and unconditional theorems -/

/-- **Erdős–Loxton $\Omega$-theorem for distinct divisor-chain sums** (P. Erdős and J. H. Loxton,
*Some problems in partitio numerorum*, J. Austral. Math. Soc. Ser. A 27 (1979), 319–332,
Theorem 2): for every `c : ℝ`, there does not exist `ε > 0` such that
`A(x) - c * x ^ ρ =O[atTop] fun x ↦ x ^ (ρ - ε)`, where `ρ = Real.kalmarConstant`. -/
megatheorem not_exists_pos_distinctDivisorChainSum_sub_isBigO (c : ℝ) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      (fun x : ℝ ↦ distinctDivisorChainSum x - c * x ^ Real.kalmarConstant) =O[atTop]
        fun x : ℝ ↦ x ^ (Real.kalmarConstant - ε)

/-- **Erdős–Loxton $\Omega$-theorem for strict divisor-chain sums**: for every `c : ℝ`, there
does not exist `ε > 0` such that `B(x) - c * x ^ ρ =O[atTop] fun x ↦ x ^ (ρ - ε)`. -/
@[megatheorem_corollary]
theorem not_exists_pos_strictDivisorChainSum_sub_isBigO (c : ℝ) :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      (fun x : ℝ ↦ strictDivisorChainSum x - c * x ^ Real.kalmarConstant) =O[atTop]
        fun x : ℝ ↦ x ^ (Real.kalmarConstant - ε) := by
  rintro ⟨ε, hε, hO⟩
  let δ : ℝ := min ε (min 1 (Real.kalmarConstant - 1))
  have hδ_pos : 0 < δ := lt_min hε (lt_min one_pos (sub_pos.2 Real.one_lt_kalmarConstant))
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hexp_pos : 0 < Real.kalmarConstant - δ := by
    have hδ_le_ρ : δ ≤ Real.kalmarConstant - 1 :=
      (min_le_right ε _).trans (min_le_right (1 : ℝ) _)
    linarith
  have hO1 : (fun x : ℝ ↦ strictDivisorChainSum x - c * x ^ Real.kalmarConstant)
      =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - δ) :=
    hO.trans (Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
  have hO2 : (fun x : ℝ ↦ strictDivisorChainSum (x - 1) - c * (x - 1) ^ Real.kalmarConstant)
      =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - δ) := by
    refine (hO1.comp_tendsto (tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ h ↦ by linarith⟩)).trans
      (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [one_mul, Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hexp_pos.le
  have hO3 : (fun x : ℝ ↦ c * ((x - 1) ^ Real.kalmarConstant - x ^ Real.kalmarConstant))
      =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - δ) := by
    refine Asymptotics.IsBigO.of_bound (|c| * Real.kalmarConstant) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hdiff_le : |(x - 1) ^ Real.kalmarConstant - x ^ Real.kalmarConstant| ≤
        Real.kalmarConstant * x ^ (Real.kalmarConstant - 1) := by
      have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ Real.kalmarConstant)
        (fun t : ℝ ↦ Real.kalmarConstant * t ^ (Real.kalmarConstant - 1))
        (by linarith : x - 1 < x)
        (fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))
          ).continuousAt).continuousWithinAt)
        (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)))
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have hsub1 : x - (x - 1) = 1 := by ring
      rw [hsub1, div_one] at hslope
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      have hmono := Real.rpow_le_rpow hξ_pos.le hξ.2.le
        (sub_nonneg.2 Real.one_lt_kalmarConstant.le)
      rw [← abs_neg, neg_sub, ← hslope, abs_of_pos (mul_pos (zero_lt_one.trans
        Real.one_lt_kalmarConstant) (Real.rpow_pos_of_pos hξ_pos _))]
      exact mul_le_mul_of_nonneg_left hmono (zero_lt_one.trans Real.one_lt_kalmarConstant).le
    have hr_le : x ^ (Real.kalmarConstant - 1) ≤ x ^ (Real.kalmarConstant - δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc |c| * |(x - 1) ^ Real.kalmarConstant - x ^ Real.kalmarConstant|
        ≤ |c| * (Real.kalmarConstant * x ^ (Real.kalmarConstant - 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg c)
      _ ≤ |c| * (Real.kalmarConstant * x ^ (Real.kalmarConstant - δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le
            (zero_lt_one.trans Real.one_lt_kalmarConstant).le) (abs_nonneg c)
      _ = |c| * Real.kalmarConstant * x ^ (Real.kalmarConstant - δ) := by ring
  have hO4 : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - δ) :=
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.one_le_rpow hx hexp_pos.le)
  have hO_sum : (fun x : ℝ ↦ distinctDivisorChainSum x - (2 * c) * x ^ Real.kalmarConstant)
      =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - δ) := by
    refine (((hO1.add hO2).add hO3).add hO4).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [distinctDivisorChainSum_eq_strict hx]; ring
  exact not_exists_pos_distinctDivisorChainSum_sub_isBigO (2 * c) ⟨δ, hδ_pos, hO_sum⟩

/-- Unconditional `c = 0` base case under standard Lean axioms: `A(x)` cannot be
`O(x ^ (ρ - ε))` for any `ε > 0`. -/
theorem not_exists_pos_distinctDivisorChainSum_rpow_isBigO :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      distinctDivisorChainSum =O[atTop] fun x : ℝ ↦ x ^ (Real.kalmarConstant - ε) := by
  rintro ⟨ε, hε, hO⟩
  rcases hO.bound with ⟨C, hC⟩
  let C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlim_G : Tendsto (fun x : ℝ ↦ Real.kalmarSum (x / 2) / x ^ Real.kalmarConstant)
      atTop (𝓝 (Real.kalmarAsympConst * 2 ^ (-Real.kalmarConstant))) := by
    have h1 := (Real.tendsto_rpow_inv_mul_kalmarSum.comp
      (tendsto_id.atTop_div_const two_pos)).const_mul ((2 : ℝ) ^ (-Real.kalmarConstant))
    rw [mul_comm] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, id_eq]
    rw [Real.div_rpow hx.le two_pos.le, Real.rpow_neg two_pos.le, inv_div]
    field_simp
  have hpos_c : 0 < Real.kalmarAsympConst * 2 ^ (-Real.kalmarConstant) / 2 :=
    _root_.div_pos (mul_pos Real.kalmarAsympConst_pos (Real.rpow_pos_of_pos two_pos _)) two_pos
  have hG_half : ∀ᶠ x : ℝ in atTop,
      Real.kalmarAsympConst * 2 ^ (-Real.kalmarConstant) / 2 <
        Real.kalmarSum (x / 2) / x ^ Real.kalmarConstant :=
    hlim_G (Ioi_mem_nhds (by linarith))
  have hpow_lim : Tendsto (fun x : ℝ ↦ x ^ (-ε)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hε
  have h1_lim : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_rpow_atTop (zero_lt_one.trans Real.one_lt_kalmarConstant))
  have hpow_lt : ∀ᶠ x : ℝ in atTop, C' * x ^ (-ε) <
      (Real.kalmarAsympConst * 2 ^ (-Real.kalmarConstant) / 2) / 2 := by
    have ht : Tendsto (fun x : ℝ ↦ C' * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using hpow_lim.const_mul C'
    exact ht (Iio_mem_nhds (half_pos hpos_c))
  have h1_lt : ∀ᶠ x : ℝ in atTop, (1 : ℝ) / x ^ Real.kalmarConstant <
      (Real.kalmarAsympConst * 2 ^ (-Real.kalmarConstant) / 2) / 2 :=
    h1_lim (Iio_mem_nhds (half_pos hpos_c))
  rcases (hC.and ((eventually_ge_atTop (2 : ℝ)).and (hG_half.and (hpow_lt.and h1_lt)))).exists
    with ⟨x, hCx, hx2, hGx, hpow, h1x⟩
  have hA_ge : Real.kalmarSum (x / 2) - 1 ≤ distinctDivisorChainSum x := by
    have hs := kalmarSum_half_sub_one_le_strictDivisorChainSum hx2
    have hAB : strictDivisorChainSum x ≤ distinctDivisorChainSum x := by
      rw [distinctDivisorChainSum_eq_strict (by linarith)]
      linarith [strictDivisorChainSum_nonneg (x - 1)]
    exact hs.trans hAB
  have hxp : 0 < x ^ Real.kalmarConstant := Real.rpow_pos_of_pos (by linarith) _
  have hAx_le : distinctDivisorChainSum x ≤ C' * x ^ (Real.kalmarConstant - ε) := by
    rw [Real.norm_of_nonneg (distinctDivisorChainSum_nonneg x),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hCx
    exact hCx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _))
  have hdiv : Real.kalmarSum (x / 2) / x ^ Real.kalmarConstant - 1 / x ^ Real.kalmarConstant ≤
      C' * x ^ (-ε) := by
    have hrw : C' * x ^ (Real.kalmarConstant - ε) / x ^ Real.kalmarConstant = C' * x ^ (-ε) := by
      rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
      field_simp [hxp.ne']
    rw [← hrw, ← sub_div]
    exact div_le_div_of_nonneg_right (hA_ge.trans hAx_le) hxp.le
  linarith

/-- Hypothesis-sharpness theorem under standard Lean axioms: removing `0 < ε` (`ε = 0`) makes
`A(x) - c * x ^ ρ =O[atTop] fun x ↦ x ^ ρ` true for every `c : ℝ`. -/
theorem distinctDivisorChainSum_sub_isBigO_rpow (c : ℝ) :
    (fun x : ℝ ↦ distinctDivisorChainSum x - c * x ^ Real.kalmarConstant) =O[atTop]
      fun x : ℝ ↦ x ^ Real.kalmarConstant := by
  have hB : strictDivisorChainSum =O[atTop] fun x : ℝ ↦ x ^ Real.kalmarConstant :=
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_of_nonneg (strictDivisorChainSum_nonneg x),
        Real.norm_of_nonneg (Real.kalmarSum_nonneg x)]
      exact strictDivisorChainSum_le_kalmarSum x)).trans Real.kalmarSum_isBigO_rpow
  have hB1 : (fun x : ℝ ↦ strictDivisorChainSum (x - 1)) =O[atTop]
      fun x : ℝ ↦ x ^ Real.kalmarConstant :=
    (hB.comp_tendsto (tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ h ↦ by linarith⟩)).trans
      (Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        dsimp only [Function.comp_def]
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_rpow (by linarith) (by linarith)
          (zero_lt_one.trans Real.one_lt_kalmarConstant).le))
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun x : ℝ ↦ x ^ Real.kalmarConstant :=
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.one_le_rpow hx (zero_lt_one.trans Real.one_lt_kalmarConstant).le)
  have hA : distinctDivisorChainSum =O[atTop] fun x : ℝ ↦ x ^ Real.kalmarConstant :=
    ((hB.add hB1).add h1).congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (distinctDivisorChainSum_eq_strict hx).symm) EventuallyEq.rfl
  exact hA.sub ((Asymptotics.isBigO_refl _ _).const_mul_left c)

/-- **Erdős–Loxton unrestricted divisor-chain asymptotic** (P. Erdős and J. H. Loxton,
*Some problems in partitio numerorum*, J. Austral. Math. Soc. Ser. A 27 (1979), 319–332,
Theorem 3): there exists a `1`-periodic function `V : ℝ → ℝ` such that
`Real.log (divisorChainCount n : ℝ)` equals
`divisorChainMainTerm n + V ((log n - log log n) / log 2) + o(1)` as `n → ∞`. Proved
unconditionally under standard Lean axioms via
`PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.SaddlePoint`. -/
theorem exists_periodic_log_divisorChainCount_sub_mainTerm :
    ∃ V : ℝ → ℝ, Function.Periodic V 1 ∧
      Tendsto
        (fun n : ℕ ↦
          Real.log (divisorChainCount n : ℝ) -
            (divisorChainMainTerm (n : ℝ) +
              V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
        atTop (𝓝 0) :=
  ⟨divisorChainSaddlePeriodic, periodic_divisorChainSaddlePeriodic,
    tendsto_log_divisorChainCount_sub_mainTerm_add_periodic⟩

/-- Expanded form of `PaperLib.Nat.exists_periodic_log_divisorChainCount_sub_mainTerm` displaying
the explicit quadratic, linear-logarithmic, and iterated-logarithmic terms. Proved unconditionally
under standard Lean axioms. -/
theorem exists_periodic_log_divisorChainCount_expanded :
    ∃ V : ℝ → ℝ, Function.Periodic V 1 ∧
      Tendsto
        (fun n : ℕ ↦
          Real.log (divisorChainCount n : ℝ) -
            ((1 / (2 * Real.log 2)) *
                (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) ^ 2 +
              (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log (n : ℝ) -
              (Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log (n : ℝ)) +
              V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
        atTop (𝓝 0) := by
  rcases exists_periodic_log_divisorChainCount_sub_mainTerm with ⟨V, hV, hlim⟩
  refine ⟨V, hV, hlim.congr fun n ↦ ?_⟩
  rw [divisorChainMainTerm_def]

/-- Unconditional weaker-error base case under standard Lean axioms: weakening `o(1)` to
`O((log log n) ^ 2)` holds with `V = 0`. -/
theorem exists_periodic_log_divisorChainCount_sub_isBigO :
    ∃ V : ℝ → ℝ, Function.Periodic V 1 ∧
      (fun n : ℕ ↦
        Real.log (divisorChainCount n : ℝ) -
          (divisorChainMainTerm (n : ℝ) +
            V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
        =O[atTop] fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 :=
  ⟨fun _ ↦ 0, fun _ ↦ rfl, by simpa using isBigO_log_divisorChainCount_sub⟩

end PaperLib.Nat

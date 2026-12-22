module

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# de la Peña's Convex Decoupling Inequality for $U$-Statistics

Universal convex decoupling inequality for symmetric $L^1$ $U$-statistic kernels over product
probability measures (de la Peña, *Ann. Probab.* 20 (1992), 1877–1892): for $0 \le k \le n$, any
probability measure $\alpha$ on $S$, any symmetric measurable $\Phi \in L^1(\alpha^{\otimes k})$,
and any $\Psi : \mathbb{R} \to \mathbb{R}$ convex and nondecreasing on $[0, \infty)$, the convex
expectation of $\sum_{e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n} \Phi(X \circ e)$ under
$\alpha^{\otimes n}$ is bounded by that of $C_k \sum_e \Phi(r \mapsto X^r(e(r)))$ over $k$
independent sample copies, with explicit constant `ProbabilityTheory.deLaPenaConst`.

## Main declarations

- `ProbabilityTheory.deLaPenaConst`, `ProbabilityTheory.uStatOffDiagSum`,
  `ProbabilityTheory.decoupledUStatOffDiagSum`: decoupling constant $C_k$ and off-diagonal sums.
- `ProbabilityTheory.lintegral_de_la_pena_decoupling`,
  `ProbabilityTheory.ereal_de_la_pena_decoupling`,
  `ProbabilityTheory.integral_de_la_pena_decoupling`: convex decoupling under standard Lean axioms.
- `ProbabilityTheory.lintegral_exp_uStat_le_decoupled`,
  `ProbabilityTheory.lintegral_exp_orderedUStatistic_le_decoupled`,
  `ProbabilityTheory.lintegral_de_la_pena_decoupling_of_iIndepFun`,
  `ProbabilityTheory.integral_de_la_pena_decoupling_of_iIndepFun`,
  `ProbabilityTheory.deLaPenaConst_three`, `ProbabilityTheory.exists_rademacher_decoupling_witness`:
  exponential and `iIndepFun` corollaries and concrete witnesses.

## References

* Wei Liu, Liming Wu, *Large deviations for empirical measures of mean field Gibbs measures*,
  arXiv:1804.02071 (2018) (source licensed under CC0 1.0).
-/

public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory

/-! ### 1. de la Peña Decoupling Constant and Off-Diagonal Sums -/
section Definitions
/-- The explicit universal constant $C_k \in \mathbb{N}$ in de la Peña's convex decoupling
inequality: $C_0 = C_1 = 1$, $C_2 = 8$, and $C_k = 2^k \prod_{j=2}^k (j^j - 1)$ for $k \ge 3$. -/
def deLaPenaConst (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else if k = 2 then 8 else 2 ^ k * ∏ j ∈ Finset.Icc 2 k, (j ^ j - 1)
/-- Defining formula for `ProbabilityTheory.deLaPenaConst`. -/
lemma deLaPenaConst_def (k : ℕ) :
    deLaPenaConst k =
      if k ≤ 1 then 1 else if k = 2 then 8 else 2 ^ k * ∏ j ∈ Finset.Icc 2 k, (j ^ j - 1) := by rfl
@[simp, grind =] theorem deLaPenaConst_zero : deLaPenaConst 0 = 1 := by rfl
@[simp, grind =] theorem deLaPenaConst_one : deLaPenaConst 1 = 1 := by rfl
@[simp, grind =] theorem deLaPenaConst_two : deLaPenaConst 2 = 8 := by rfl
/-- Explicit evaluation $C_3 = 2^3 (2^2 - 1)(3^3 - 1) = 624$. -/
theorem deLaPenaConst_three : deLaPenaConst 3 = 624 := by decide
/-- For $k \ge 3$, `ProbabilityTheory.deLaPenaConst` equals $2^k \prod_{j=2}^k (j^j - 1)$. -/
theorem deLaPenaConst_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    deLaPenaConst k = 2 ^ k * ∏ j ∈ Finset.Icc 2 k, (j ^ j - 1) := by
  simp [deLaPenaConst_def, show ¬k ≤ 1 by omega, show k ≠ 2 by omega]
/-- Every de la Peña decoupling constant satisfies $1 \le C_k$. -/
theorem one_le_deLaPenaConst (k : ℕ) : 1 ≤ deLaPenaConst k := by
  rw [deLaPenaConst_def]; split_ifs with h1 h2
  · exact le_rfl
  · omega
  · refine Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (Nat.ne_of_gt ?_))
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have : 4 ≤ j ^ j := le_trans (Nat.pow_le_pow_left hj2 2) (Nat.pow_le_pow_right (by omega) hj2)
    omega
/-- Every de la Peña decoupling constant is strictly positive. -/
theorem deLaPenaConst_pos (k : ℕ) : 0 < deLaPenaConst k := one_le_deLaPenaConst k
/-- The coupled off-diagonal sum $\sum_{e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n}
\Phi(x \circ e)$ of an order-$k$ kernel $\Phi$ on a sample $x : \mathrm{Fin}\,n \to S$. -/
noncomputable def uStatOffDiagSum {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    (Fin n → S) → ℝ := fun x ↦ ∑ e : Fin k ↪ Fin n, Φ (x ∘ e)
/-- Defining formula for `ProbabilityTheory.uStatOffDiagSum`. -/
lemma uStatOffDiagSum_def {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    uStatOffDiagSum (n := n) Φ = fun x ↦ ∑ e : Fin k ↪ Fin n, Φ (x ∘ e) := by rfl
@[simp, grind =] lemma uStatOffDiagSum_apply {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ)
    (x : Fin n → S) : uStatOffDiagSum Φ x = ∑ e : Fin k ↪ Fin n, Φ (x ∘ e) := by rfl
/-- The complete ordered $U$-statistic equals the normalized off-diagonal sum
`ProbabilityTheory.uStatOffDiagSum`. -/
theorem orderedUStatistic_eq_inv_card_mul_uStatOffDiagSum {k n : ℕ} {S : Type*}
    (Φ : (Fin k → S) → ℝ) (x : Fin n → S) :
    orderedUStatistic Φ x = ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ * uStatOffDiagSum Φ x := by
  rw [orderedUStatistic_def, uStatOffDiagSum_apply, smul_eq_mul]
/-- The off-diagonal sum `ProbabilityTheory.uStatOffDiagSum` equals the embedding count times
`ProbabilityTheory.orderedUStatistic` for all $k, n \in \mathbb{N}$. -/
theorem uStatOffDiagSum_eq_card_mul_orderedUStatistic {k n : ℕ} {S : Type*}
    (Φ : (Fin k → S) → ℝ) (x : Fin n → S) :
    uStatOffDiagSum Φ x = (Fintype.card (Fin k ↪ Fin n) : ℝ) * orderedUStatistic Φ x := by
  by_cases h : Nonempty (Fin k ↪ Fin n)
  · have hne : ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ) ≠ 0 :=
      let _ := h; Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [orderedUStatistic_eq_inv_card_mul_uStatOffDiagSum, ← mul_assoc, mul_inv_cancel₀ hne,
      one_mul]
  · have : IsEmpty (Fin k ↪ Fin n) := not_nonempty_iff.mp h; simp
/-- The decoupled off-diagonal sum $\sum_{e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n}
\Phi(r \mapsto y_r(e(r)))$ evaluated across $k$ sample copies $y : \mathrm{Fin}\,k \to
\mathrm{Fin}\,n \to S$. -/
noncomputable def decoupledUStatOffDiagSum {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    (Fin k → Fin n → S) → ℝ := fun y ↦ ∑ e : Fin k ↪ Fin n, Φ (fun r ↦ y r (e r))
/-- Defining formula for `ProbabilityTheory.decoupledUStatOffDiagSum`. -/
lemma decoupledUStatOffDiagSum_def {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ) :
    decoupledUStatOffDiagSum (n := n) Φ = fun y ↦ ∑ e : Fin k ↪ Fin n, Φ (fun r ↦ y r (e r)) := by
  rfl
@[simp, grind =] lemma decoupledUStatOffDiagSum_apply {k n : ℕ} {S : Type*} (Φ : (Fin k → S) → ℝ)
    (y : Fin k → Fin n → S) :
    decoupledUStatOffDiagSum Φ y = ∑ e : Fin k ↪ Fin n, Φ (fun r ↦ y r (e r)) := by rfl
end Definitions

/-! ### 2. Auxiliary Recursive Constant Bound -/
section RecursiveConstant
private def deLaPenaRecConst : ℕ → ℕ
  | 0 | 1 => 1
  | k + 2 => (k + 2) ^ (k + 2) + ∑ m ∈ (Finset.range (k + 2)).attach,
      (k + 2).choose m.val * (k + 2 - 1) ^ (k + 2 - m.val) * deLaPenaRecConst m.val
decreasing_by exact Finset.mem_range.mp m.property
private lemma deLaPenaRecConst_zero : deLaPenaRecConst 0 = 1 := by simp [deLaPenaRecConst]
private lemma deLaPenaRecConst_one : deLaPenaRecConst 1 = 1 := by simp [deLaPenaRecConst]
private lemma deLaPenaRecConst_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    deLaPenaRecConst k =
      k ^ k + ∑ m ∈ Finset.range k, k.choose m * (k - 1) ^ (k - m) * deLaPenaRecConst m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [deLaPenaRecConst]; congr 1
  exact Finset.sum_attach (Finset.range (j + 2))
    (fun m ↦ (j + 2).choose m * (j + 2 - 1) ^ (j + 2 - m) * deLaPenaRecConst m)
private lemma deLaPenaRecConst_two : deLaPenaRecConst 2 = 7 := by
  rw [deLaPenaRecConst_of_two_le le_rfl, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [deLaPenaRecConst_zero, deLaPenaRecConst_one]
private lemma one_le_deLaPenaRecConst : ∀ k : ℕ, 1 ≤ deLaPenaRecConst k
  | 0 => by simp [deLaPenaRecConst_zero]
  | 1 => by simp [deLaPenaRecConst_one]
  | j + 2 => by
      rw [deLaPenaRecConst_of_two_le (by omega)]
      exact le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
private lemma deLaPenaRecConst_mono_lt {m k : ℕ} (hmk : m < k) :
    deLaPenaRecConst m ≤ deLaPenaRecConst k := by
  rcases k with _ | _ | j
  · omega
  · obtain rfl : m = 0 := by omega
    simp [deLaPenaRecConst_zero, deLaPenaRecConst_one]
  · rw [deLaPenaRecConst_of_two_le (by omega : 2 ≤ j + 2)]
    have hc : 1 ≤ (j + 2).choose m * (j + 2 - 1) ^ (j + 2 - m) :=
      Nat.mul_pos (Nat.choose_pos hmk.le) (Nat.pow_pos (by omega))
    exact le_trans (by simpa using Nat.mul_le_mul_right (deLaPenaRecConst m) hc)
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hmk)).trans
        (Nat.le_add_left _ _))
private lemma sum_choose_mul_pred_pow {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range k, k.choose m * (k - 1) ^ (k - m) = k ^ k - 1 := by
  have hk_eq : k = 1 + (k - 1) := by omega
  have hpow : k ^ k = ∑ m ∈ Finset.range (k + 1), k.choose m * (k - 1) ^ (k - m) := by
    conv_lhs => rw [hk_eq, add_pow, ← hk_eq]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
  rw [hpow, Finset.sum_range_succ]; simp
private lemma deLaPenaRecConst_le_deLaPenaConst (k : ℕ) :
    deLaPenaRecConst k ≤ deLaPenaConst k := by
  suffices hprod : ∀ {n : ℕ}, 2 ≤ n →
      deLaPenaRecConst n ≤ 2 ^ n * ∏ j ∈ Finset.Icc 2 n, (j ^ j - 1) by
    match k with
    | 0 => simp [deLaPenaRecConst_zero]
    | 1 => simp [deLaPenaRecConst_one]
    | 2 => rw [deLaPenaRecConst_two, deLaPenaConst_two]; omega
    | j + 3 => rw [deLaPenaConst_of_three_le (by omega)]; exact hprod (by omega)
  intro n hn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rw [Nat.add_zero, deLaPenaRecConst_two]; decide
  | succ d ih =>
    set K := 2 + (d + 1); have hK3 : 3 ≤ K := by omega
    rw [deLaPenaRecConst_of_two_le (by omega)]
    have hsum : ∑ m ∈ Finset.range K, K.choose m * (K - 1) ^ (K - m) * deLaPenaRecConst m ≤
        (K ^ K - 1) * deLaPenaRecConst (K - 1) := by
      calc _ ≤ ∑ m ∈ Finset.range K, K.choose m * (K - 1) ^ (K - m) * deLaPenaRecConst (K - 1) :=
              Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_left _ <| by
                rcases eq_or_lt_of_le (show m ≤ K - 1 by have := Finset.mem_range.mp hm; omega)
                  with rfl | hlt
                · exact le_rfl
                · exact deLaPenaRecConst_mono_lt hlt
        _ = (K ^ K - 1) * deLaPenaRecConst (K - 1) := by
              rw [← Finset.sum_mul, sum_choose_mul_pred_pow (by omega)]
    have hrec2 : 2 ≤ deLaPenaRecConst (K - 1) := by
      rcases eq_or_lt_of_le (show 2 ≤ K - 1 by omega) with heq | hlt
      · rw [← heq, deLaPenaRecConst_two]; omega
      · exact le_trans (by rw [deLaPenaRecConst_two]; omega) (deLaPenaRecConst_mono_lt hlt)
    have hKK : 2 ≤ K ^ K := le_trans (by norm_num : 2 ≤ 3 ^ 3)
      (le_trans (Nat.pow_le_pow_left hK3 3) (Nat.pow_le_pow_right (by omega) hK3))
    have hIcc : Finset.Icc 2 K = insert K (Finset.Icc 2 (2 + d)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc K ^ K + ∑ m ∈ Finset.range K, K.choose m * (K - 1) ^ (K - m) * deLaPenaRecConst m
        ≤ (K ^ K - 1) * deLaPenaRecConst (K - 1) + (K ^ K - 1) * deLaPenaRecConst (K - 1) :=
          Nat.add_le_add (le_trans (by omega : K ^ K ≤ (K ^ K - 1) * 2)
            (Nat.mul_le_mul_left _ hrec2)) hsum
      _ = 2 * (K ^ K - 1) * deLaPenaRecConst (2 + d) := by rw [show K - 1 = 2 + d by omega]; ring
      _ ≤ 2 * (K ^ K - 1) * (2 ^ (2 + d) * ∏ j ∈ Finset.Icc 2 (2 + d), (j ^ j - 1)) :=
          Nat.mul_le_mul_left _ (ih (by omega))
      _ = 2 ^ K * ∏ j ∈ Finset.Icc 2 K, (j ^ j - 1) := by
          rw [hIcc, Finset.prod_insert (by simp [K]), show K = (2 + d) + 1 by omega, pow_succ]; ring
end RecursiveConstant

/-! ### 3. Product-Measure Splicing, Selector Patching, and Coloring Combinatorics -/
section MeasureAndCombinatorics
private def splicePrefix {β : Type*} {m k : ℕ} (u : Fin m → β) (z : Fin k → β) (r : Fin k) : β :=
  if h : (r : ℕ) < m then u ⟨r, h⟩ else z r
private lemma measurable_splicePrefix {β : Type*} [MeasurableSpace β] {m k : ℕ} :
    Measurable (fun p : (Fin m → β) × (Fin k → β) ↦ splicePrefix p.1 p.2) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  by_cases h : (r : ℕ) < m
  · convert (measurable_pi_apply (⟨(r : ℕ), h⟩ : Fin m)).comp measurable_fst using 1
    funext p; simp [splicePrefix, h]
  · convert (measurable_pi_apply r).comp measurable_snd using 1; funext p; simp [splicePrefix, h]
private lemma measurePreserving_splicePrefix {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {m k : ℕ} (hmk : m ≤ k) :
    MeasurePreserving (fun p : (Fin m → β) × (Fin k → β) ↦ splicePrefix p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ ν).prod (Measure.pi fun _ : Fin k ↦ ν))
      (Measure.pi fun _ : Fin k ↦ ν) := by
  refine ⟨measurable_splicePrefix, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_splicePrefix (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin m → β) × (Fin k → β) ↦ splicePrefix p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j : Fin m ↦ s (Fin.castLE hmk j)) ×ˢ
        (Set.univ.pi fun r : Fin k ↦ if (r : ℕ) < m then Set.univ else s r) := by
    ext ⟨u, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      splicePrefix]
    refine ⟨fun h ↦ ⟨fun j ↦ by simpa [j.isLt] using h (Fin.castLE hmk j), fun r ↦ ?_⟩,
      fun ⟨hu, hz⟩ r ↦ ?_⟩
    · by_cases hr : (r : ℕ) < m <;> simp [hr]; simpa [hr] using h r
    · by_cases hr : (r : ℕ) < m
      · simpa [hr] using hu ⟨r, hr⟩
      · simpa [hr] using hz r
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have hcast : ∏ j : Fin m, ν (s (Fin.castLE hmk j)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ (r : ℕ) < m), ν (s r) :=
    Finset.prod_bij (fun j _ ↦ Fin.castLE hmk j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hrest : ∏ r : Fin k, ν (if (r : ℕ) < m then Set.univ else s r) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ ¬(r : ℕ) < m), ν (s r) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin k ↦ (r : ℕ) < m),
      Finset.prod_eq_one (fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]), one_mul]
    exact Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
  rw [hcast, hrest, Finset.prod_filter_mul_prod_filter_not]
private noncomputable def marginalKernel {S : Type*} [MeasurableSpace S] (m : ℕ) {k : ℕ}
    (α : Measure S) (Φ : (Fin k → S) → ℝ) (u : Fin m → S) : ℝ :=
  ∫ z, Φ (splicePrefix u z) ∂(Measure.pi fun _ : Fin k ↦ α)
private lemma marginalKernel_self {S : Type*} [MeasurableSpace S] {k : ℕ} (α : Measure S)
    [IsProbabilityMeasure α] (Φ : (Fin k → S) → ℝ) (u : Fin k → S) :
    marginalKernel k α Φ u = Φ u := by
  simp_rw [marginalKernel, show ∀ z : Fin k → S, splicePrefix u z = u from
    fun _ ↦ funext fun r ↦ by simp [splicePrefix, r.isLt], integral_const, probReal_univ, one_smul]
private lemma measurable_marginalKernel {S : Type*} [MeasurableSpace S] {m k : ℕ} (α : Measure S)
    [IsProbabilityMeasure α] {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) :
    Measurable (marginalKernel m α Φ) :=
  (hΦ_meas.comp measurable_splicePrefix).stronglyMeasurable.integral_prod_right'.measurable
private lemma integrable_marginalKernel {S : Type*} [MeasurableSpace S] {m k : ℕ} (hmk : m ≤ k)
    (α : Measure S) [IsProbabilityMeasure α] {Φ : (Fin k → S) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    Integrable (marginalKernel m α Φ) (Measure.pi fun _ : Fin m ↦ α) :=
  ((measurePreserving_splicePrefix α hmk).integrable_comp_of_integrable hΦ_int).integral_prod_left
private lemma isSymmetricKernel_marginalKernel {S : Type*} [MeasurableSpace S] {m k : ℕ}
    (hmk : m ≤ k) (α : Measure S) {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) :
    IsSymmetricKernel (marginalKernel m α Φ) := by
  intro σ u
  let σ' : Equiv.Perm (Fin k) :=
    { toFun := fun r ↦ if h : (r : ℕ) < m then Fin.castLE hmk (σ ⟨r, h⟩) else r
      invFun := fun r ↦ if h : (r : ℕ) < m then Fin.castLE hmk (σ.symm ⟨r, h⟩) else r
      left_inv := fun r ↦ by
        by_cases h : (r : ℕ) < m
        · simp [h, (σ ⟨r, h⟩).isLt]
        · simp [h]
      right_inv := fun r ↦ by
        by_cases h : (r : ℕ) < m
        · simp [h, (σ.symm ⟨r, h⟩).isLt]
        · simp [h] }
  have hpt : ∀ z : Fin k → S, splicePrefix (u ∘ σ) z = splicePrefix u z ∘ σ' := fun z ↦
    funext fun r ↦ by
      by_cases h : (r : ℕ) < m
      · simp [splicePrefix, σ', h, (σ ⟨r, h⟩).isLt]
      · simp [splicePrefix, σ', h]
  simp only [marginalKernel, hpt, hΦ_sym σ']
private def patchSample {S : Type*} {k n : ℕ} (τ : Fin n → Fin k)
    (p : (Fin n → S) × (Fin k → Fin n → S)) (r : Fin k) (i : Fin n) : S :=
  if τ i = r then p.1 i else p.2 r i
private lemma measurable_patchSample {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (τ : Fin n → Fin k) : Measurable (patchSample (S := S) τ) := by
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [patchSample]; split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_snd)
private lemma measurePreserving_patchSample {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (α : Measure S) [IsProbabilityMeasure α] (τ : Fin n → Fin k) :
    MeasurePreserving (patchSample (S := S) τ)
      ((Measure.pi fun _ : Fin n ↦ α).prod
        (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  let flat := fun (_ : Fin k) (_ : Fin n) ↦ S
  let patchFlat : (Fin n → S) × ((q : (_ : Fin k) × Fin n) → S) →
      ((q : (_ : Fin k) × Fin n) → S) := fun p q ↦ if τ q.2 = q.1 then p.1 q.2 else p.2 q
  have hmeas_flat : Measurable patchFlat := by
    refine measurable_pi_iff.mpr fun q ↦ ?_
    by_cases h : τ q.2 = q.1
    · convert (measurable_pi_apply q.2).comp measurable_fst using 1; funext p; simp [patchFlat, h]
    · convert (measurable_pi_apply q).comp measurable_snd using 1; funext p; simp [patchFlat, h]
  have hmp_flat : MeasurePreserving patchFlat
      ((Measure.pi fun _ : Fin n ↦ α).prod (Measure.pi fun _ : (_ : Fin k) × Fin n ↦ α))
      (Measure.pi fun _ : (_ : Fin k) × Fin n ↦ α) := by
    refine ⟨hmeas_flat, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hmeas_flat (MeasurableSet.univ_pi hs)]
    have hpre : patchFlat ⁻¹' Set.univ.pi s = (Set.univ.pi fun i : Fin n ↦ s ⟨τ i, i⟩) ×ˢ
          (Set.univ.pi fun q : (_ : Fin k) × Fin n ↦ if τ q.2 = q.1 then Set.univ else s q) := by
      ext ⟨x, z⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, patchFlat]
      refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h ⟨τ i, i⟩, fun q ↦ ?_⟩, fun ⟨hx, hz⟩ ⟨r, i⟩ ↦ ?_⟩
      · by_cases hq : τ q.2 = q.1 <;> simp [hq]; simpa [hq] using h q
      · by_cases hq : τ i = r
        · subst hq; simpa using hx i
        · simpa [hq] using hz ⟨r, i⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hswap : ∀ f : (_ : Fin k) × Fin n → ℝ≥0∞,
        ∏ q : (_ : Fin k) × Fin n, f q = ∏ i : Fin n, ∏ r : Fin k, f ⟨r, i⟩ := fun f ↦ by
      rw [← Finset.univ_sigma_univ, Finset.prod_sigma, Finset.prod_comm]
    rw [hswap, hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin k ↦ α (s ⟨r, i⟩)) (Finset.mem_univ (τ i)),
      ← Finset.mul_prod_erase Finset.univ
        (fun r : Fin k ↦ α (if τ i = r then Set.univ else s ⟨r, i⟩)) (Finset.mem_univ (τ i))]
    simp only [↓reduceIte, measure_univ, one_mul]; congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.ne_of_mem_erase hr).symm]
  have hcurry := TauCeti.measurePreserving_piCurry (X := flat) (fun _ _ ↦ α)
  exact (hcurry.comp (hmp_flat.comp ((MeasurePreserving.id _).prod
    (hcurry.symm (MeasurableEquiv.piCurry flat))))).congr (measurable_patchSample τ)
      (ae_of_all _ fun _ ↦ rfl)
private lemma measurePreserving_evalRow {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (α : Measure S) [IsProbabilityMeasure α] (e : Fin k → Fin n) :
    MeasurePreserving (fun (y : Fin k → Fin n → S) (r : Fin k) ↦ y r (e r))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) (Measure.pi fun _ : Fin k ↦ α) :=
  measurePreserving_pi _ _ fun r ↦ measurePreserving_eval (fun _ : Fin n ↦ α) (e r)
private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f ν₁ ν₂)
    {g : Ω₂ → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂ν₁ = ∫ y, g y ∂ν₂ := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable, hf.map_eq]
private def prefixFinset (k m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun r : Fin k ↦ (r : ℕ) < m
private def prefixEquiv {k m : ℕ} (hmk : m ≤ k) :
    {r : Fin k // r ∈ prefixFinset k m} ≃ Fin m where
  toFun x := ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
  invFun j := ⟨Fin.castLE hmk j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
private lemma card_prefixFinset_compl {k : ℕ} (A : Finset (Fin k)) :
    Fintype.card {r : Fin k // r ∉ prefixFinset k A.card} = Fintype.card {r : Fin k // r ∉ A} := by
  classical
  have hmk : A.card ≤ k := A.card_le_univ.trans_eq (Fintype.card_fin k)
  have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ prefixFinset k A.card))
  have h2 := Fintype.card_congr (Equiv.sumCompl (· ∈ A))
  rw [Fintype.card_sum] at h1 h2
  have := Fintype.card_congr ((prefixEquiv hmk).trans (A.orderIsoOfFin rfl).toEquiv)
  omega
private noncomputable def permOfFinset {k : ℕ} (A : Finset (Fin k)) : Equiv.Perm (Fin k) := by
  classical
  have hmk : A.card ≤ k := A.card_le_univ.trans_eq (Fintype.card_fin k)
  let e₁ := (prefixEquiv hmk).trans (A.orderIsoOfFin rfl).toEquiv
  exact (Equiv.sumCompl (· ∈ prefixFinset k A.card)).symm.trans
    ((Equiv.sumCongr e₁ (Fintype.equivOfCardEq (card_prefixFinset_compl A))).trans
      (Equiv.sumCompl (· ∈ A)))
private lemma permOfFinset_apply_lt {k : ℕ} (A : Finset (Fin k)) {r : Fin k}
    (hr : (r : ℕ) < A.card) : permOfFinset A r = A.orderEmbOfFin rfl ⟨r, hr⟩ := by
  classical
  have hrS : r ∈ prefixFinset k A.card := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  simp [permOfFinset, prefixEquiv, hrS, Equiv.sumCompl_symm_apply_of_pos]
private lemma permOfFinset_not_mem_of_not_lt {k : ℕ} (A : Finset (Fin k)) {r : Fin k}
    (hr : ¬(r : ℕ) < A.card) : permOfFinset A r ∉ A := by
  classical
  have hrS : r ∉ prefixFinset k A.card := by simp [prefixFinset, hr]
  have hval : permOfFinset A r =
      ((Fintype.equivOfCardEq (card_prefixFinset_compl A)) ⟨r, hrS⟩).val := by
    simp [permOfFinset, hrS, Equiv.sumCompl_symm_apply_of_neg]
  rw [hval]; exact ((Fintype.equivOfCardEq (card_prefixFinset_compl A)) ⟨r, hrS⟩).property
private lemma integral_patchSample_single {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (α : Measure S) [IsProbabilityMeasure α] {Φ : (Fin k → S) → ℝ}
    (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (τ : Fin n → Fin k) (x : Fin n → S) (e : Fin k ↪ Fin n) :
    ∫ y, Φ (fun r ↦ patchSample τ (x, y) r (e r))
      ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) =
      let A := Finset.univ.filter fun r : Fin k ↦ τ (e r) = r
      marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j))) := by
  dsimp only; set A := Finset.univ.filter fun r : Fin k ↦ τ (e r) = r
  let g : (Fin k → S) → ℝ := fun z ↦ Φ (fun r ↦ if τ (e r) = r then x (e r) else z r)
  have hg_meas : Measurable g := by
    refine hΦ_meas.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hr : τ (e r) = r
    · convert measurable_const (a := x (e r)) using 1; funext z; simp [hr]
    · convert measurable_pi_apply r using 1; funext z; simp [hr]
  rw [show (fun y : Fin k → Fin n → S ↦ Φ (fun r ↦ patchSample τ (x, y) r (e r))) =
      fun y ↦ g (fun r ↦ y r (e r)) from rfl,
    integral_comp_mp (measurePreserving_evalRow α e) hg_meas]
  let π := permOfFinset A; let base : Fin A.card → S := fun j ↦ x (e (A.orderEmbOfFin rfl j))
  have hpoint : ∀ z : Fin k → S, g z = Φ (splicePrefix base (z ∘ π)) := by
    intro z; dsimp only [g]; rw [← hΦ_sym π]; congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : (r : ℕ) < A.card
    · have hπr : π r = A.orderEmbOfFin rfl ⟨r, hr⟩ := permOfFinset_apply_lt A hr
      have hmem : π r ∈ A := by rw [hπr]; exact Finset.orderEmbOfFin_mem A rfl ⟨r, hr⟩
      have hhit : τ (e (π r)) = π r := (Finset.mem_filter.mp hmem).2
      simp only [hhit, ↓reduceIte]; rw [hπr]; simp [base, splicePrefix, hr]
    · have hmiss : τ (e (π r)) ≠ π r := fun hh ↦ permOfFinset_not_mem_of_not_lt A hr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      simp [splicePrefix, hr, hmiss]
  simp_rw [hpoint]
  have hmp_perm : MeasurePreserving (fun z : Fin k → S ↦ z ∘ π)
      (Measure.pi fun _ : Fin k ↦ α) (Measure.pi fun _ : Fin k ↦ α) :=
    (measurePreserving_piCongrLeft (fun _ : Fin k ↦ α) π).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ S) π)
  exact integral_comp_mp hmp_perm (hΦ_meas.comp (measurable_splicePrefix.comp
    ((measurable_const (a := base)).prodMk measurable_id)))
private lemma card_colorings_hit_eq {k n : ℕ} (e : Fin k ↪ Fin n) (A : Finset (Fin k)) :
    (Finset.univ.filter fun τ : Fin n → Fin k ↦
        (Finset.univ.filter fun r : Fin k ↦ τ (e r) = r) = A).card =
      (k - 1) ^ (k - A.card) * k ^ (n - k) := by
  classical
  let s : Finset (Fin n) := Finset.univ.image e
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  let B := Finset.univ.filter fun τ : Fin n → Fin k ↦
    (Finset.univ.filter fun r : Fin k ↦ τ (e r) = r) = A
  let G := (∀ r : Fin k, {c : Fin k // (c = r) ↔ r ∈ A}) × ({i : Fin n // i ∉ s} → Fin k)
  have hequiv : B ≃ G :=
    { toFun := fun τ ↦ (fun r ↦ ⟨τ.val (e r), by
          rw [← (Finset.mem_filter.mp τ.property).2, Finset.mem_filter,
            and_iff_right (Finset.mem_univ _)]⟩, fun i ↦ τ.val i.val)
      invFun := fun g ↦
        ⟨fun i ↦ if hi : i ∈ s then (g.1 (Finset.mem_image.mp hi).choose).val else g.2 ⟨i, hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext r; have her : e r ∈ s := Finset.mem_image_of_mem e (Finset.mem_univ r)
            have hch : (Finset.mem_image.mp her).choose = r :=
              e.injective (Finset.mem_image.mp her).choose_spec.2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, her, ↓reduceDIte]
            rw [hch]; exact (g.1 r).property⟩⟩
      left_inv := fun τ ↦ Subtype.ext (funext fun i ↦ by
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceDIte]; exact congrArg τ.val (Finset.mem_image.mp hi).choose_spec.2
        · simp [hi])
      right_inv := fun g ↦ Prod.ext (funext fun r ↦ Subtype.ext (by
        have her : e r ∈ s := Finset.mem_image_of_mem e (Finset.mem_univ r)
        have hch : (Finset.mem_image.mp her).choose = r :=
          e.injective (Finset.mem_image.mp her).choose_spec.2
        simp only [her, ↓reduceDIte]; rw [hch])) (funext fun i ↦ by simp [i.property]) }
  rw [← Fintype.card_coe B, Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hs_card]
  have hprod : (∏ r : Fin k, Fintype.card {c : Fin k // (c = r) ↔ r ∈ A}) =
      (k - 1) ^ (Finset.univ.filter fun r : Fin k ↦ r ∉ A).card := by
    have heq : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        Fintype.card {c : Fin k // (c = r) ↔ r ∈ A} = if r ∉ A then k - 1 else 1 := fun r _ ↦ by
      by_cases hrA : r ∈ A
      · simp [hrA]
      · simp only [hrA, not_false_eq_true, ↓reduceIte, iff_false]
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [Finset.prod_congr rfl heq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one]
  have hP : (Finset.univ.filter fun r : Fin k ↦ r ∉ A).card = k - A.card := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) A
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin,
      show (Finset.univ.filter fun r : Fin k ↦ r ∉ A) = Finset.univ \ A from by ext; simp] at *
    omega
  rw [hprod, hP, Fintype.card_fin]
private lemma card_restrict_embedding_fiber {k m n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (A : Finset (Fin k)) (hA : A.card = m) (f : Fin m ↪ Fin n) :
    (Finset.univ.filter fun e : Fin k ↪ Fin n ↦
        (fun j : Fin m ↦ e (A.orderEmbOfFin hA j)) = f).card =
      (n - m).factorial / (n - k).factorial := by
  classical
  let sf : Finset (Fin n) := Finset.univ.image f
  have hsf_card : sf.card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  let F := Finset.univ.filter fun e : Fin k ↪ Fin n ↦
    (fun j : Fin m ↦ e (A.orderEmbOfFin hA j)) = f
  have hequiv : F ≃ ({r : Fin k // r ∉ A} ↪ {i : Fin n // i ∉ sf}) :=
    { toFun := fun e ↦
        { toFun := fun r ↦ ⟨e.val r.val, fun hmem ↦ by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
            have he_inj := e.val.injective ((congrFun
                (Finset.mem_filter.mp e.property).2 j).trans hj)
            exact r.property (he_inj ▸ Finset.orderEmbOfFin_mem A hA j)⟩
          inj' := fun _ _ hEq ↦ Subtype.ext (e.val.injective (congrArg Subtype.val hEq)) }
      invFun := fun g ↦
        ⟨{ toFun := fun r ↦
             if hr : r ∈ A then f ((A.orderIsoOfFin hA).symm ⟨r, hr⟩) else (g ⟨r, hr⟩).val
           inj' := fun r₁ r₂ hEq ↦ by
             by_cases h1 : r₁ ∈ A <;> by_cases h2 : r₂ ∈ A <;>
               simp only [h1, h2, ↓reduceDIte] at hEq
             · exact congrArg Subtype.val ((A.orderIsoOfFin hA).symm.injective (f.injective hEq))
             · exact absurd (hEq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
                 (g ⟨r₂, h2⟩).property
             · exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
                 (g ⟨r₁, h1⟩).property
             · exact congrArg Subtype.val (g.injective (Subtype.ext hEq)) },
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
            have hjmem := Finset.orderEmbOfFin_mem A hA j
            change (if hr : A.orderEmbOfFin hA j ∈ A then
              f ((A.orderIsoOfFin hA).symm ⟨A.orderEmbOfFin hA j, hr⟩) else _) = f j
            simp only [hjmem, ↓reduceDIte]
            exact congrArg f ((A.orderIsoOfFin hA).symm_apply_apply j)⟩⟩
      left_inv := fun e ↦ Subtype.ext (Function.Embedding.ext fun r ↦ by
        by_cases hr : r ∈ A
        · change (if hr : r ∈ A then f ((A.orderIsoOfFin hA).symm ⟨r, hr⟩) else _) = e.val r
          have h1 : A.orderEmbOfFin hA ((A.orderIsoOfFin hA).symm ⟨r, hr⟩) = r :=
            congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨r, hr⟩)
          simp only [hr, ↓reduceDIte]
          simpa [h1] using
            (congrFun (Finset.mem_filter.mp e.property).2 ((A.orderIsoOfFin hA).symm ⟨r, hr⟩)).symm
        · change (if hr : r ∈ A then _ else e.val r) = e.val r; simp [hr])
      right_inv := fun g ↦ Function.Embedding.ext fun r ↦ Subtype.ext (by
        change (if hr : r.val ∈ A then _ else (g ⟨r.val, hr⟩).val) = (g r).val; simp [r.property]) }
  rw [← Fintype.card_coe F, Fintype.card_congr hequiv, Fintype.card_embedding_eq,
    Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe, hA, hsf_card,
    Nat.descFactorial_eq_div (by omega : k - m ≤ n - m)]; congr 2; omega
private lemma sum_comp_eq_sum_card_fiber {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : Finset β) (g : α → β) (hg : ∀ x ∈ s, g x ∈ t) (f : β → ℝ) :
    ∑ x ∈ s, f (g x) = ∑ y ∈ t, ((s.filter fun x ↦ g x = y).card : ℝ) * f y := by
  rw [← Finset.sum_fiberwise_of_maps_to hg]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ congrArg f (Finset.mem_filter.mp hx).2,
    Finset.sum_const, nsmul_eq_mul]
private lemma sum_colorings_integral_patchSample {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (hkn : k ≤ n) (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ) (x : Fin n → S)
    (hΦ_int_x : ∀ (τ : Fin n → Fin k) (e : Fin k ↪ Fin n),
      Integrable (fun y ↦ Φ (fun r ↦ patchSample τ (x, y) r (e r)))
        (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α)) :
    ∑ τ : Fin n → Fin k, ∫ y, decoupledUStatOffDiagSum Φ (patchSample τ (x, y))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) =
      (k : ℝ) ^ (n - k) * uStatOffDiagSum Φ x + (k : ℝ) ^ (n - k) * ∑ m ∈ Finset.range k,
          ((k.choose m * (k - 1) ^ (k - m) : ℕ) : ℝ) *
            (((n - m).factorial / (n - k).factorial : ℕ) : ℝ) *
              uStatOffDiagSum (marginalKernel m α Φ) x := by
  classical
  have hint_sum : ∀ τ : Fin n → Fin k, ∫ y, decoupledUStatOffDiagSum Φ (patchSample τ (x, y))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) =
      ∑ e : Fin k ↪ Fin n, let A := Finset.univ.filter fun r : Fin k ↦ τ (e r) = r
        marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j))) := fun τ ↦ by
    simp_rw [decoupledUStatOffDiagSum_apply]; rw [integral_finsetSum _ fun e _ ↦ hΦ_int_x τ e]
    exact Finset.sum_congr rfl fun e _ ↦ integral_patchSample_single α hΦ_sym hΦ_meas τ x e
  simp_rw [hint_sum]; rw [Finset.sum_comm]
  have hper_e : ∀ e : Fin k ↪ Fin n,
      ∑ τ : Fin n → Fin k, (let A := Finset.univ.filter fun r : Fin k ↦ τ (e r) = r
        marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j)))) =
      ∑ A : Finset (Fin k), ((k - 1) ^ (k - A.card) * k ^ (n - k) : ℕ) *
        marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j))) := fun e ↦ by
    rw [sum_comp_eq_sum_card_fiber Finset.univ Finset.univ
      (fun τ : Fin n → Fin k ↦ Finset.univ.filter fun r : Fin k ↦ τ (e r) = r)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun A : Finset (Fin k) ↦ marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j))))]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [card_colorings_hit_eq e A]
  simp_rw [hper_e]; rw [Finset.sum_comm]
  have hper_A : ∀ A : Finset (Fin k),
      ∑ e : Fin k ↪ Fin n, ((k - 1) ^ (k - A.card) * k ^ (n - k) : ℕ) *
        marginalKernel A.card α Φ (fun j ↦ x (e (A.orderEmbOfFin rfl j))) =
      ((k - 1) ^ (k - A.card) * k ^ (n - k) : ℕ) *
        (((n - A.card).factorial / (n - k).factorial : ℕ) : ℝ) *
          uStatOffDiagSum (marginalKernel A.card α Φ) x := fun A ↦ by
    let gEmb : (Fin k ↪ Fin n) → (Fin A.card ↪ Fin n) := fun e ↦
      ⟨fun j ↦ e (A.orderEmbOfFin rfl j), e.injective.comp (A.orderEmbOfFin rfl).injective⟩
    have hsum := sum_comp_eq_sum_card_fiber Finset.univ Finset.univ gEmb
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f : Fin A.card ↪ Fin n ↦ marginalKernel A.card α Φ (fun j ↦ x (f j)))
    simp only [gEmb, Function.Embedding.coeFn_mk] at hsum; rw [← Finset.mul_sum, hsum]
    have hcard : ∀ f : Fin A.card ↪ Fin n,
        (Finset.univ.filter fun e : Fin k ↪ Fin n ↦ gEmb e = f).card =
        (n - A.card).factorial / (n - k).factorial := fun f ↦ by
      rw [show (Finset.univ.filter fun e : Fin k ↪ Fin n ↦ gEmb e = f) =
          Finset.univ.filter fun e : Fin k ↪ Fin n ↦
            (fun j : Fin A.card ↦ e (A.orderEmbOfFin rfl j)) = f from by
              ext e; simp [gEmb, Function.Embedding.ext_iff, funext_iff]]
      exact card_restrict_embedding_fiber (A.card_le_univ.trans_eq (Fintype.card_fin k)) hkn A rfl f
    dsimp only [gEmb] at hcard; simp_rw [hcard]; rw [← Finset.mul_sum]; ring_nf
    simp only [uStatOffDiagSum_apply, mul_assoc]; rfl
  simp_rw [hper_A]
  rw [sum_comp_eq_sum_card_fiber Finset.univ (Finset.range (k + 1))
    (fun A : Finset (Fin k) ↦ A.card)
    (fun A _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (A.card_le_univ.trans_eq (Fintype.card_fin k))))
    (fun m : ℕ ↦ ((k - 1) ^ (k - m) * k ^ (n - k) : ℕ) *
      (((n - m).factorial / (n - k).factorial : ℕ) : ℝ) *
        uStatOffDiagSum (marginalKernel m α Φ) x),
    Finset.sum_range_succ]
  have hper_m : ∀ m : ℕ, ((Finset.univ.filter fun A : Finset (Fin k) ↦ A.card = m).card : ℝ) *
        (((k - 1) ^ (k - m) * k ^ (n - k) : ℕ) *
          (((n - m).factorial / (n - k).factorial : ℕ) : ℝ) *
            uStatOffDiagSum (marginalKernel m α Φ) x) =
      (k : ℝ) ^ (n - k) * (((k.choose m * (k - 1) ^ (k - m) : ℕ) : ℝ) *
        (((n - m).factorial / (n - k).factorial : ℕ) : ℝ) *
          uStatOffDiagSum (marginalKernel m α Φ) x) := fun m ↦ by
    rw [show (Finset.univ.filter fun A : Finset (Fin k) ↦ A.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin k)) from by ext; simp,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  simp_rw [hper_m]
  rw [← Finset.mul_sum, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.div_self (Nat.factorial_pos _), Nat.cast_one, one_mul, one_mul,
    show uStatOffDiagSum (marginalKernel k α Φ) x = uStatOffDiagSum Φ x from
      Finset.sum_congr rfl fun e _ ↦ marginalKernel_self α Φ (x ∘ e), add_comm]
end MeasureAndCombinatorics
private lemma measurable_uStatOffDiagSum {S : Type*} [MeasurableSpace S] {k n : ℕ}
    {Φ : (Fin k → S) → ℝ} (hΦ : Measurable Φ) : Measurable (uStatOffDiagSum (n := n) Φ) :=
  Finset.measurable_sum Finset.univ fun e _ ↦
    hΦ.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r))
private lemma measurable_decoupledUStatOffDiagSum {S : Type*} [MeasurableSpace S] {k n : ℕ}
    {Φ : (Fin k → S) → ℝ} (hΦ : Measurable Φ) :
    Measurable (decoupledUStatOffDiagSum (n := n) Φ) :=
  Finset.measurable_sum Finset.univ fun e _ ↦ hΦ.comp (measurable_pi_iff.mpr fun r ↦
      (measurable_pi_apply (e r)).comp (measurable_pi_apply r))
private lemma lipschitzWith_comp_const_mul {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {r : ℝ} (hr : 0 ≤ r) : LipschitzWith (⟨r, hr⟩ * K) (fun t ↦ f (r * t)) := by
  have h1 : LipschitzWith (K * r.toNNReal) (fun t ↦ f (r * t)) :=
    hf.comp (LipschitzWith.of_dist_le' (f := fun t : ℝ ↦ r * t) (K := r) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hr])
  rwa [mul_comm, Real.toNNReal_of_nonneg hr] at h1
private lemma convexOn_map_integral_le_univ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_cont : Continuous g) {f : Ω → ℝ} (hf : Integrable f μ) (hgf : Integrable (g ∘ f) μ) :
    g (∫ ω, f ω ∂μ) ≤ ∫ ω, g (f ω) ∂μ :=
  hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    hf hgf

/-! ### 4. Convexity, Integrability, and Lipschitz Decoupling Induction -/
section LipschitzInduction
private lemma convexOn_comp_const_mul_abs {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ)
    (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun t ↦ Ψ (c * |t|)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : c * |a * x + b * y| ≤ a * (c * |x|) + b * (c * |y|) :=
    calc c * |a * x + b * y| ≤ c * (|a * x| + |b * y|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hc
      _ = a * (c * |x|) + b * (c * |y|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
  exact (hΨ_mono (mul_nonneg hc (abs_nonneg _))
      (add_nonneg (mul_nonneg ha (mul_nonneg hc (abs_nonneg _)))
        (mul_nonneg hb (mul_nonneg hc (abs_nonneg _)))) h1).trans
    (hΨ_conv.2 (mul_nonneg hc (abs_nonneg _)) (mul_nonneg hc (abs_nonneg _)) ha hb hab)
private lemma integrable_uStatOffDiagSum {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (α : Measure S) [IsProbabilityMeasure α] {Φ : (Fin k → S) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    Integrable (uStatOffDiagSum (n := n) Φ) (Measure.pi fun _ : Fin n ↦ α) := by
  simp_rw [uStatOffDiagSum_def]
  exact integrable_finsetSum Finset.univ fun e _ ↦ (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin n ↦ α) e).integrable_comp_of_integrable hΦ_int
private lemma integrable_decoupledUStatOffDiagSum {S : Type*} [MeasurableSpace S] {k n : ℕ}
    (α : Measure S) [IsProbabilityMeasure α] {Φ : (Fin k → S) → ℝ}
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) :
    Integrable (decoupledUStatOffDiagSum (n := n) Φ)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  simp_rw [decoupledUStatOffDiagSum_def]
  exact integrable_finsetSum Finset.univ fun e _ ↦
    (measurePreserving_evalRow α e).integrable_comp_of_integrable hΦ_int
private lemma integrable_lipschitz_comp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ψ : ℝ → ℝ} {K : ℝ≥0} (hΨ_lip : LipschitzWith K Ψ) (hΨ0 : Ψ 0 = 0)
    {f : Ω → ℝ} (hf : Integrable f μ) : Integrable (fun ω ↦ Ψ |f ω|) μ := by
  refine (hf.norm.const_mul (K : ℝ)).mono'
    ((hΨ_lip.continuous.comp continuous_abs).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  have hdist := hΨ_lip.dist_le_mul |f ω| 0
  rwa [hΨ0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_abs] at hdist
private lemma integral_decoupled_splicePrefix {S : Type*} [MeasurableSpace S] {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) (z : Fin m → Fin n → S)
    (hz_int : ∀ e : Fin k ↪ Fin n,
      Integrable (fun w : Fin k → Fin n → S ↦ Φ (fun r ↦ splicePrefix z w r (e r)))
        (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α)) :
    ∫ w, decoupledUStatOffDiagSum Φ (splicePrefix z w)
      ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) =
      (((n - m).factorial / (n - k).factorial : ℕ) : ℝ) *
        decoupledUStatOffDiagSum (marginalKernel m α Φ) z := by
  classical
  simp_rw [decoupledUStatOffDiagSum_apply]
  rw [integral_finsetSum Finset.univ fun e _ ↦ hz_int e]
  have hterm : ∀ e : Fin k ↪ Fin n, ∫ w, Φ (fun r ↦ splicePrefix z w r (e r))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) =
      marginalKernel m α Φ (fun j : Fin m ↦ z j (e (Fin.castLE hmk j))) := fun e ↦ by
    let u₀ : Fin m → S := fun j ↦ z j (e (Fin.castLE hmk j))
    have hpt : (fun w : Fin k → Fin n → S ↦ Φ (fun r ↦ splicePrefix z w r (e r))) =
        (fun v : Fin k → S ↦ Φ (splicePrefix u₀ v)) ∘ fun w (r : Fin k) ↦ w r (e r) := by
      funext w; congr 1; funext r; by_cases hr : (r : ℕ) < m <;> simp [u₀, splicePrefix, hr]
    rw [hpt]
    exact integral_comp_mp (measurePreserving_evalRow α e) (hΦ_meas.comp
      (measurable_splicePrefix.comp ((measurable_const (a := u₀)).prodMk measurable_id)))
  simp_rw [hterm]
  let A₀ : Finset (Fin k) := prefixFinset k m
  have hA₀ : A₀.card = m := (Finset.card_bij (fun j _ ↦ Fin.castLE hmk j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hmk h)
      (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
      (Fintype.card_fin m)
  have hemb : (Fin.castLE hmk : Fin m → Fin k) = A₀.orderEmbOfFin hA₀ :=
    Finset.orderEmbOfFin_unique hA₀
      (fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩) (fun _ _ h ↦ h)
  let gEmb : (Fin k ↪ Fin n) → (Fin m ↪ Fin n) := fun e ↦
    ⟨fun j ↦ e (Fin.castLE hmk j), e.injective.comp (Fin.castLE_injective hmk)⟩
  have hsum := sum_comp_eq_sum_card_fiber Finset.univ Finset.univ gEmb
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f : Fin m ↪ Fin n ↦ marginalKernel m α Φ (fun j ↦ z j (f j)))
  have hcard : ∀ f : Fin m ↪ Fin n, (Finset.univ.filter fun e : Fin k ↪ Fin n ↦ gEmb e = f).card =
      (n - m).factorial / (n - k).factorial := fun f ↦ by
    rw [show (Finset.univ.filter fun e : Fin k ↪ Fin n ↦ gEmb e = f) =
        Finset.univ.filter fun e : Fin k ↪ Fin n ↦
          (fun j : Fin m ↦ e (A₀.orderEmbOfFin hA₀ j)) = f from by
            ext e; simp [gEmb, Function.Embedding.ext_iff, funext_iff, hemb]]
    exact card_restrict_embedding_fiber hmk hkn A₀ hA₀ f
  refine hsum.trans ?_; simp_rw [hcard, ← Finset.mul_sum]
private lemma de_la_pena_decoupling_lipschitz {n : ℕ} {S : Type*} [MeasurableSpace S]
    (α : Measure S) [IsProbabilityMeasure α] {Ψ : ℝ → ℝ}
    (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ0 : Ψ 0 = 0) {K : ℝ≥0} (hΨ_lip : LipschitzWith K Ψ) :
    ∀ {k : ℕ}, k ≤ n → ∀ {Φ : (Fin k → S) → ℝ},
      IsSymmetricKernel Φ → Measurable Φ → Integrable Φ (Measure.pi fun _ : Fin k ↦ α) →
      ∫ x, Ψ |uStatOffDiagSum Φ x| ∂(Measure.pi fun _ : Fin n ↦ α) ≤
        ∫ y, Ψ ((deLaPenaRecConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)
          ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn Φ hΦ_sym hΦ_meas hΦ_int
    rcases eq_or_ne k 0 with rfl | hk0
    · have hu : Unique (Fin 0 ↪ Fin n) :=
        ⟨⟨⟨Fin.elim0, fun a ↦ a.elim0⟩⟩, fun e ↦ Function.Embedding.ext fun a ↦ a.elim0⟩
      have hu0 : ∀ x : Fin n → S, uStatOffDiagSum Φ x = Φ Fin.elim0 := fun x ↦ by
        simp only [uStatOffDiagSum_apply, Finset.univ_unique, Finset.sum_singleton]
        exact congrArg Φ (funext fun a ↦ a.elim0)
      have hd0 : ∀ y : Fin 0 → Fin n → S, decoupledUStatOffDiagSum Φ y = Φ Fin.elim0 := fun y ↦ by
        simp only [decoupledUStatOffDiagSum_apply, Finset.univ_unique, Finset.sum_singleton]
        exact congrArg Φ (funext fun a ↦ a.elim0)
      simp_rw [hu0, hd0, deLaPenaRecConst_zero, Nat.cast_one, one_mul, integral_const,
        probReal_univ, one_smul, le_rfl]
    rcases eq_or_ne k 1 with rfl | hk1
    · have hd1 : ∀ y : Fin 1 → Fin n → S, decoupledUStatOffDiagSum Φ y = uStatOffDiagSum Φ (y 0) :=
        fun y ↦ Finset.sum_congr rfl fun e _ ↦ congrArg Φ (funext fun r ↦ by fin_cases r; rfl)
      simp only [hd1, deLaPenaRecConst_one, Nat.cast_one, one_mul]
      exact (integral_comp_mp (measurePreserving_eval
        (fun _ : Fin 1 ↦ Measure.pi fun _ : Fin n ↦ α) (0 : Fin 1))
        ((hΨ_lip.continuous.measurable.comp continuous_abs.measurable).comp
          (measurable_uStatOffDiagSum hΦ_meas))).symm.le
    have hk2 : 2 ≤ k := by omega
    let μₙ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ α
    let μₖ : Measure (Fin k → Fin n → S) := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α
    have hK_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hCk_pos : (0 : ℝ) < deLaPenaRecConst k := Nat.cast_pos.mpr (one_le_deLaPenaRecConst k)
    let g : ℝ → ℝ := fun t ↦ Ψ ((deLaPenaRecConst k : ℝ) * |t|)
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_comp_const_mul_abs hΨ_conv hΨ_mono hCk_pos.le
    have hg_cont : Continuous g := hΨ_lip.continuous.comp (continuous_const.mul continuous_abs)
    have hg_lip := lipschitzWith_comp_const_mul hΨ_lip hCk_pos.le
    let T : (Fin k → Fin n → S) → ℝ := decoupledUStatOffDiagSum Φ
    have hT_int : Integrable T μₖ := integrable_decoupledUStatOffDiagSum α hΦ_int
    have hpatch_int : ∀ τ : Fin n → Fin k,
        Integrable (fun p : (Fin n → S) × (Fin k → Fin n → S) ↦ T (patchSample τ p))
          (μₙ.prod μₖ) := fun τ ↦
      (measurePreserving_patchSample α τ).integrable_comp_of_integrable (g := T) hT_int
    have hae_x : ∀ᵐ x ∂μₙ, ∀ (τ : Fin n → Fin k) (e : Fin k ↪ Fin n),
        Integrable (fun y ↦ Φ (fun r ↦ patchSample τ (x, y) r (e r))) μₖ := by
      rw [ae_all_iff]; intro τ; rw [ae_all_iff]; intro e
      exact (((measurePreserving_evalRow α e).comp
        (measurePreserving_patchSample α τ)).integrable_comp_of_integrable hΦ_int).prod_right_ae
    let avgPatch : (Fin n → S) → ℝ := fun x ↦
      ((k : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Fin k, ∫ y, T (patchSample τ (x, y)) ∂μₖ
    have havg_int : Integrable avgPatch μₙ :=
      (integrable_finsetSum Finset.univ fun τ _ ↦ (hpatch_int τ).integral_prod_left).const_mul _
    let c : ℕ → ℝ := fun m ↦ (((n - m).factorial / (n - k).factorial : ℕ) : ℝ)
    let a : ℕ → ℝ := fun m ↦ ((k.choose m * (k - 1) ^ (k - m) : ℕ) : ℝ)
    let Φm : (m : ℕ) → (Fin m → S) → ℝ := fun m u ↦ c m * marginalKernel m α Φ u
    let wTop : ℝ := (k : ℝ) ^ k / (deLaPenaRecConst k : ℝ)
    let w : ℕ → ℝ := fun m ↦ a m * (deLaPenaRecConst m : ℝ) / (deLaPenaRecConst k : ℝ)
    have hw_sum : wTop + ∑ m ∈ Finset.range k, w m = 1 := by
      have hrec : (deLaPenaRecConst k : ℝ) =
          (k : ℝ) ^ k + ∑ m ∈ Finset.range k, a m * (deLaPenaRecConst m : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) (deLaPenaRecConst_of_two_le hk2)
        push_cast at this; simpa [a, mul_assoc] using this
      simp only [wTop, w, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, ← hrec,
        mul_inv_cancel₀ hCk_pos.ne']
    have hpoint_ae : ∀ᵐ x ∂μₙ, Ψ |uStatOffDiagSum Φ x| ≤ wTop * g (avgPatch x) +
        ∑ m ∈ Finset.range k, w m * Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
            |uStatOffDiagSum (Φm m) x|) := by
      filter_upwards [hae_x] with x hx
      have hcomb := sum_colorings_integral_patchSample hkn α hΦ_sym hΦ_meas x hx
      have hpow_eq : ((k : ℝ) ^ n)⁻¹ * (k : ℝ) ^ (n - k) = ((k : ℝ) ^ k)⁻¹ := by
        have : (k : ℝ) ^ n = (k : ℝ) ^ k * (k : ℝ) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [this, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hK_pos.ne'), mul_one]
      have hid : (k : ℝ) ^ k * avgPatch x =
          uStatOffDiagSum Φ x + ∑ m ∈ Finset.range k, a m * uStatOffDiagSum (Φm m) x := by
        have h1 : avgPatch x = ((k : ℝ) ^ k)⁻¹ * (uStatOffDiagSum Φ x +
            ∑ m ∈ Finset.range k, a m * uStatOffDiagSum (Φm m) x) := by
          dsimp only [avgPatch, T]; rw [hcomb, ← mul_add, ← mul_assoc, hpow_eq]
          congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Φm, a, c, uStatOffDiagSum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ ↦ by ring
        rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK_pos.ne'), one_mul]
      have htri : |uStatOffDiagSum Φ x| ≤ wTop * ((deLaPenaRecConst k : ℝ) * |avgPatch x|) +
          ∑ m ∈ Finset.range k, w m * (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
              |uStatOffDiagSum (Φm m) x|) := by
        have hsub : uStatOffDiagSum Φ x = (k : ℝ) ^ k * avgPatch x -
            ∑ m ∈ Finset.range k, a m * uStatOffDiagSum (Φm m) x := by linarith [hid]
        calc |uStatOffDiagSum Φ x|
            ≤ |(k : ℝ) ^ k * avgPatch x| +
                |∑ m ∈ Finset.range k, a m * uStatOffDiagSum (Φm m) x| := by
              rw [hsub]; exact abs_sub _ _
          _ ≤ (k : ℝ) ^ k * |avgPatch x| +
                ∑ m ∈ Finset.range k, a m * |uStatOffDiagSum (Φm m) x| := by
              gcongr
              · rw [abs_mul, abs_of_nonneg (pow_nonneg hK_pos.le _)]
              · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ = _ := by
              congr 1
              · simp only [wTop]; field_simp [hCk_pos.ne']
              · refine Finset.sum_congr rfl fun m _ ↦ ?_
                have hCm_pos : (0 : ℝ) < deLaPenaRecConst m :=
                  Nat.cast_pos.mpr (one_le_deLaPenaRecConst m)
                simp only [w]; field_simp [hCk_pos.ne', hCm_pos.ne']
      have hwtop_nn : 0 ≤ wTop := div_nonneg (pow_nonneg hK_pos.le _) hCk_pos.le
      have hwm_nn : ∀ m ∈ Finset.range k, 0 ≤ w m := fun m _ ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCk_pos.le
      have hmem_top : (deLaPenaRecConst k : ℝ) * |avgPatch x| ∈ Set.Ici 0 :=
        mul_nonneg hCk_pos.le (abs_nonneg _)
      have hmem_m : ∀ m ∈ Finset.range k, ((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
            |uStatOffDiagSum (Φm m) x| ∈ Set.Ici 0 := fun m _ ↦
        mul_nonneg (div_nonneg hCk_pos.le (Nat.cast_nonneg _)) (abs_nonneg _)
      exact (hΨ_mono (abs_nonneg _) (add_nonneg (mul_nonneg hwtop_nn hmem_top)
        (Finset.sum_nonneg fun m hm ↦ mul_nonneg (hwm_nn m hm) (hmem_m m hm))) htri).trans
        (hΨ_conv.map_add_sum_le hwm_nn hw_sum hmem_m hwtop_nn hmem_top)
    have htop_int : Integrable (fun x ↦ g (avgPatch x)) μₙ :=
      integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0]) havg_int
    have hm_int : ∀ m ∈ Finset.range k,
        Integrable (fun x ↦ Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
          |uStatOffDiagSum (Φm m) x|)) μₙ := fun m hm ↦
      integrable_lipschitz_comp_abs
        (lipschitzWith_comp_const_mul hΨ_lip (div_nonneg hCk_pos.le (Nat.cast_nonneg _)))
        (by simp [hΨ0]) (integrable_uStatOffDiagSum α
          ((integrable_marginalKernel (Finset.mem_range.mp hm).le α hΦ_int).const_mul (c m)))
    have htop_bound : ∫ x, g (avgPatch x) ∂μₙ ≤ ∫ y, g (T y) ∂μₖ := by
      have hpt_jensen : ∀ᵐ x ∂μₙ, g (avgPatch x) ≤
          ∑ τ : Fin n → Fin k, ((k : ℝ) ^ n)⁻¹ * ∫ y, g (T (patchSample τ (x, y))) ∂μₖ := by
        filter_upwards [hae_x] with x hx
        have hsum_j := hg_conv.map_sum_le (t := Finset.univ)
          (w := fun _ : Fin n → Fin k ↦ ((k : ℝ) ^ n)⁻¹)
          (p := fun τ : Fin n → Fin k ↦ ∫ y, T (patchSample τ (x, y)) ∂μₖ)
          (fun _ _ ↦ inv_nonneg.mpr (pow_nonneg hK_pos.le _))
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (pow_ne_zero n hK_pos.ne')])
          (fun _ _ ↦ Set.mem_univ _)
        simp only [smul_eq_mul] at hsum_j
        rw [show avgPatch x = ∑ τ : Fin n → Fin k,
            ((k : ℝ) ^ n)⁻¹ * ∫ y, T (patchSample τ (x, y)) ∂μₖ by
          dsimp only [avgPatch]; rw [Finset.mul_sum]]
        refine hsum_j.trans (Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left ?_
          (inv_nonneg.mpr (pow_nonneg hK_pos.le _)))
        have hy_int := integrable_finsetSum Finset.univ fun e _ ↦ hx τ e
        exact convexOn_map_integral_le_univ hg_conv hg_cont hy_int
          (integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0]) hy_int)
      have hg_patch : ∀ τ, Integrable
          (fun p : (Fin n → S) × (Fin k → Fin n → S) ↦ g (T (patchSample τ p))) (μₙ.prod μₖ) :=
        fun τ ↦ integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0]) (hpatch_int τ)
      calc ∫ x, g (avgPatch x) ∂μₙ
          ≤ ∫ x, ∑ τ : Fin n → Fin k,
              ((k : ℝ) ^ n)⁻¹ * ∫ y, g (T (patchSample τ (x, y))) ∂μₖ ∂μₙ :=
            integral_mono_ae htop_int (integrable_finsetSum Finset.univ fun τ _ ↦
              ((hg_patch τ).integral_prod_left).const_mul _) hpt_jensen
        _ = ∑ τ : Fin n → Fin k, ((k : ℝ) ^ n)⁻¹ *
              ∫ x, ∫ y, g (T (patchSample τ (x, y))) ∂μₖ ∂μₙ := by
            rw [integral_finsetSum Finset.univ fun τ _ ↦
              ((hg_patch τ).integral_prod_left).const_mul _]
            exact Finset.sum_congr rfl fun τ _ ↦ integral_const_mul _ _
        _ = ∑ τ : Fin n → Fin k, ((k : ℝ) ^ n)⁻¹ * ∫ y, g (T y) ∂μₖ :=
            Finset.sum_congr rfl fun τ _ ↦ congrArg (((k : ℝ) ^ n)⁻¹ * ·)
              (((integral_prod _ (hg_patch τ)).symm).trans
                (integral_comp_mp (measurePreserving_patchSample α τ)
                  (hg_cont.measurable.comp (measurable_decoupledUStatOffDiagSum hΦ_meas))))
        _ = ∫ y, g (T y) ∂μₖ := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero n hK_pos.ne')]
    have hm_bound : ∀ m ∈ Finset.range k,
        ∫ x, Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
          |uStatOffDiagSum (Φm m) x|) ∂μₙ ≤ ∫ y, g (T y) ∂μₖ := fun m hm ↦ by
      have hm_lt : m < k := Finset.mem_range.mp hm
      have hCm_pos : (0 : ℝ) < deLaPenaRecConst m := Nat.cast_pos.mpr (one_le_deLaPenaRecConst m)
      let rₘ : ℝ := (deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)
      have hrₘ_nn : 0 ≤ rₘ := div_nonneg hCk_pos.le hCm_pos.le
      let μₘ : Measure (Fin m → Fin n → S) :=
        Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ α
      have hih := ih m hm_lt (hm_lt.le.trans hkn) (Φ := rₘ • Φm m)
        (fun σ u ↦ by simp only [Pi.smul_apply, smul_eq_mul, Φm,
          isSymmetricKernel_marginalKernel hm_lt.le α hΦ_sym σ u])
        (((measurable_marginalKernel α hΦ_meas).const_mul (c m)).const_mul rₘ)
        (((integrable_marginalKernel hm_lt.le α hΦ_int).const_mul (c m)).const_mul rₘ)
      have hscale_lhs : ∀ x : Fin n → S,
          |uStatOffDiagSum (rₘ • Φm m) x| = rₘ * |uStatOffDiagSum (Φm m) x| := fun x ↦ by
        simp only [uStatOffDiagSum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          abs_mul, abs_of_nonneg hrₘ_nn]
      have hscale_rhs : ∀ z : Fin m → Fin n → S,
          (deLaPenaRecConst m : ℝ) * |decoupledUStatOffDiagSum (rₘ • Φm m) z| =
            (deLaPenaRecConst k : ℝ) * |c m * decoupledUStatOffDiagSum (marginalKernel m α Φ) z| :=
        fun z ↦ by
          simp only [decoupledUStatOffDiagSum_apply, Pi.smul_apply, smul_eq_mul, Φm,
            ← Finset.mul_sum, abs_mul, abs_of_nonneg hrₘ_nn, rₘ]
          rw [← mul_assoc, mul_div_cancel₀ _ hCm_pos.ne']
      simp_rw [hscale_lhs, hscale_rhs] at hih
      have hsp_mp := measurePreserving_splicePrefix (Measure.pi fun _ : Fin n ↦ α) hm_lt.le
      have hsp_int := hsp_mp.integrable_comp_of_integrable hT_int
      have hae_z : ∀ᵐ z ∂μₘ, ∀ e : Fin k ↪ Fin n,
          Integrable (fun w : Fin k → Fin n → S ↦ Φ (fun r ↦ splicePrefix z w r (e r))) μₖ := by
        rw [ae_all_iff]; exact fun e ↦
          (((measurePreserving_evalRow α e).comp hsp_mp).integrable_comp_of_integrable
            hΦ_int).prod_right_ae
      have hpt_z : ∀ᵐ z ∂μₘ, g (c m * decoupledUStatOffDiagSum (marginalKernel m α Φ) z) ≤
          ∫ w, g (T (splicePrefix z w)) ∂μₖ := by
        filter_upwards [hae_z] with z hz
        rw [← integral_decoupled_splicePrefix hm_lt.le hkn α hΦ_meas z hz]
        have hw_int := integrable_finsetSum Finset.univ fun e _ ↦ hz e
        exact convexOn_map_integral_le_univ hg_conv hg_cont hw_int
          (integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0]) hw_int)
      have hg_sp_prod := integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0]) hsp_int
      calc ∫ x, Ψ (rₘ * |uStatOffDiagSum (Φm m) x|) ∂μₙ
          ≤ ∫ z, g (c m * decoupledUStatOffDiagSum (marginalKernel m α Φ) z) ∂μₘ := hih
        _ ≤ ∫ z, ∫ w, g (T (splicePrefix z w)) ∂μₖ ∂μₘ :=
            integral_mono_ae (integrable_lipschitz_comp_abs hg_lip (by simp [hΨ0])
              ((integrable_decoupledUStatOffDiagSum α
                (integrable_marginalKernel hm_lt.le α hΦ_int)).const_mul (c m)))
              hg_sp_prod.integral_prod_left hpt_z
        _ = ∫ p : (Fin m → Fin n → S) × (Fin k → Fin n → S),
              g (T (splicePrefix p.1 p.2)) ∂(μₘ.prod μₖ) := (integral_prod _ hg_sp_prod).symm
        _ = ∫ y, g (T y) ∂μₖ := integral_comp_mp hsp_mp
              (hg_cont.measurable.comp (measurable_decoupledUStatOffDiagSum hΦ_meas))
    have hsum_m_int : Integrable (fun x ↦ ∑ m ∈ Finset.range k, w m *
        Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
          |uStatOffDiagSum (Φm m) x|)) μₙ :=
      integrable_finsetSum (Finset.range k) fun m hm ↦ (hm_int m hm).const_mul (w m)
    calc ∫ x, Ψ |uStatOffDiagSum Φ x| ∂μₙ
        ≤ ∫ x, (wTop * g (avgPatch x) + ∑ m ∈ Finset.range k, w m *
            Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
              |uStatOffDiagSum (Φm m) x|)) ∂μₙ :=
          integral_mono_ae
            (integrable_lipschitz_comp_abs hΨ_lip hΨ0 (integrable_uStatOffDiagSum α hΦ_int))
            ((htop_int.const_mul wTop).add hsum_m_int) hpoint_ae
      _ = wTop * ∫ x, g (avgPatch x) ∂μₙ + ∑ m ∈ Finset.range k, w m *
            ∫ x, Ψ (((deLaPenaRecConst k : ℝ) / (deLaPenaRecConst m : ℝ)) *
              |uStatOffDiagSum (Φm m) x|) ∂μₙ := by
          rw [integral_add (htop_int.const_mul wTop) hsum_m_int, integral_const_mul,
            integral_finsetSum (Finset.range k) fun m hm ↦ (hm_int m hm).const_mul (w m)]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
      _ ≤ wTop * ∫ y, g (T y) ∂μₖ + ∑ m ∈ Finset.range k, w m * ∫ y, g (T y) ∂μₖ :=
          add_le_add (mul_le_mul_of_nonneg_left htop_bound
            (div_nonneg (pow_nonneg hK_pos.le _) hCk_pos.le))
            (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hm_bound m hm)
              (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCk_pos.le))
      _ = (wTop + ∑ m ∈ Finset.range k, w m) * ∫ y, g (T y) ∂μₖ := by
          rw [← Finset.sum_mul, ← add_mul]
      _ = ∫ y, g (T y) ∂μₖ := by rw [hw_sum, one_mul]
end LipschitzInduction

/-! ### 5. Monotone Lipschitz Approximation on $[0, \infty)$ -/
section MonotoneApproximation
private lemma convexOn_sub_const {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (c : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ f t - c) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    dsimp only; have h := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at h ⊢
    linear_combination h + c * hab⟩
private lemma monotoneOn_sub_const {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) (c : ℝ) :
    MonotoneOn (fun t ↦ f t - c) (Set.Ici 0) :=
  fun _ ha _ hb hab ↦ sub_le_sub_right (hf ha hb hab) _
private lemma continuousOn_Ici_of_convexOn_monotoneOn {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨min (1 / 2) (ε / (|f 1| + 1)), lt_min (by norm_num) (by positivity),
      fun u hu hdist ↦ ?_⟩
    have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0] at hdist
    have hlow : f 0 ≤ f u := hf_mono (by simp) hu hu0
    have hconv := hf_conv.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by linarith [lt_of_lt_of_le hdist (min_le_left _ _)] : 0 ≤ 1 - u) hu0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, hf0] at hconv
    have hup : f u < ε := calc f u ≤ u * f 1 := hconv
        _ ≤ u * |f 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hu0
        _ ≤ (ε / (|f 1| + 1)) * |f 1| :=
            mul_le_mul_of_nonneg_right (lt_of_lt_of_le hdist (min_le_right _ _)).le (abs_nonneg _)
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg (f 1)]
    rw [Real.dist_eq, hf0, sub_zero, abs_of_nonneg (by linarith)]; exact hup
  · exact ((by simpa [interior_Ici] using hf_conv.continuousOn_interior :
      ContinuousOn f (Set.Ioi 0)).continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt
private lemma continuous_comp_abs_of_convexOn_monotoneOn {Ψ : ℝ → ℝ}
    (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) :
    Continuous (fun t : ℝ ↦ Ψ |t|) := by
  have hc := (continuousOn_Ici_of_convexOn_monotoneOn (convexOn_sub_const hΨ_conv (Ψ 0))
    (monotoneOn_sub_const hΨ_mono (Ψ 0)) (sub_self (Ψ 0))).comp_continuous
    continuous_abs fun _ ↦ abs_nonneg _
  have hadd := hc.add (continuous_const (y := Ψ 0))
  convert hadd using 1; ext t; simp
private noncomputable def infConvApprox (f : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  sInf ((fun u ↦ f u + (m : ℝ) * |t - u|) '' Set.Ici 0)
private lemma infConvApprox_base_mem (f : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    f 0 + (m : ℝ) * |t - 0| ∈ (fun u ↦ f u + (m : ℝ) * |t - u|) '' Set.Ici 0 := ⟨0, by simp, rfl⟩
private lemma infConvApprox_bddBelow {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) (t : ℝ) : BddBelow ((fun u ↦ f u + (m : ℝ) * |t - u|) '' Set.Ici 0) :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; have := hf0 ▸ hf_mono (by simp) hu hu; positivity⟩
private lemma infConvApprox_nonneg {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) (t : ℝ) : 0 ≤ infConvApprox f m t :=
  le_csInf ⟨_, infConvApprox_base_mem f m t⟩
    (by rintro _ ⟨u, hu, rfl⟩; have := hf0 ▸ hf_mono (by simp) hu hu; positivity)
private lemma infConvApprox_le {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : infConvApprox f m t ≤ f t :=
  csInf_le (infConvApprox_bddBelow hf_mono hf0 m t) ⟨t, ht, by simp⟩
private lemma infConvApprox_zero {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) : infConvApprox f m 0 = 0 :=
  le_antisymm ((infConvApprox_le hf_mono hf0 m le_rfl).trans_eq hf0)
    (infConvApprox_nonneg hf_mono hf0 m 0)
private lemma lipschitzWith_infConvApprox {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) : LipschitzWith m (infConvApprox f m) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hstep : ∀ a b : ℝ, infConvApprox f m a - (m : ℝ) * |a - b| ≤ infConvApprox f m b := by
    intro a b
    refine le_csInf ⟨_, infConvApprox_base_mem f m b⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    have hle := csInf_le (infConvApprox_bddBelow hf_mono hf0 m a) ⟨u, hu, rfl⟩
    have htri : |a - u| ≤ |a - b| + |b - u| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - u)
    have hbound : infConvApprox f m a ≤ (m : ℝ) * |a - b| + (f u + (m : ℝ) * |b - u|) :=
      calc infConvApprox f m a ≤ f u + (m : ℝ) * |a - u| := hle
        _ ≤ f u + (m : ℝ) * (|a - b| + |b - u|) := by gcongr
        _ = (m : ℝ) * |a - b| + (f u + (m : ℝ) * |b - u|) := by ring
    linarith
  simp only [NNReal.coe_natCast, Real.dist_eq]
  exact abs_le.mpr ⟨by have := hstep t s; rw [abs_sub_comm] at this; linarith,
    by have := hstep s t; linarith⟩
private lemma monotoneOn_infConvApprox {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (m : ℕ) : MonotoneOn (infConvApprox f m) (Set.Ici 0) := by
  intro s hs t ht hst
  refine le_csInf ⟨_, infConvApprox_base_mem f m t⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  by_cases hus : u ≤ s
  · have hle := csInf_le (infConvApprox_bddBelow hf_mono hf0 m s) ⟨u, hu, rfl⟩
    dsimp only at hle
    have habs : |s - u| ≤ |t - u| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    exact hle.trans (by gcongr)
  · calc infConvApprox f m s ≤ f s := infConvApprox_le hf_mono hf0 m hs
      _ ≤ f u := hf_mono hs hu (by linarith)
      _ ≤ f u + (m : ℝ) * |t - u| := le_add_of_nonneg_right (by positivity)
private lemma convexOn_infConvApprox {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ici 0) f)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) (m : ℕ) :
    ConvexOn ℝ (Set.Ici 0) (infConvApprox f m) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2a : 0 < ε / (2 * a) := by positivity
  have hε2b : 0 < ε / (2 * b) := by positivity
  rcases (csInf_lt_iff (infConvApprox_bddBelow hf_mono hf0 m x)
      ⟨_, infConvApprox_base_mem f m x⟩).mp (lt_add_of_pos_right _ hε2a)
    with ⟨_, ⟨u, hu, rfl⟩, hxu⟩
  rcases (csInf_lt_iff (infConvApprox_bddBelow hf_mono hf0 m y)
      ⟨_, infConvApprox_base_mem f m y⟩).mp (lt_add_of_pos_right _ hε2b)
    with ⟨_, ⟨v, hv, rfl⟩, hyv⟩
  dsimp only [infConvApprox] at *
  have hle := csInf_le (infConvApprox_bddBelow hf_mono hf0 m (a * x + b * y))
    ⟨a * u + b * v, add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv), rfl⟩
  have hconv_f : f (a * u + b * v) ≤ a * f u + b * f v := by
    simpa [smul_eq_mul] using hf_conv.2 hu hv ha hb hab
  have habs : |(a * x + b * y) - (a * u + b * v)| ≤ a * |x - u| + b * |y - v| :=
    calc |(a * x + b * y) - (a * u + b * v)| = |a * (x - u) + b * (y - v)| := by ring_nf
      _ ≤ |a * (x - u)| + |b * (y - v)| := abs_add_le _ _
      _ = a * |x - u| + b * |y - v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmul_abs := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg m)
  calc sInf ((fun u ↦ f u + (m : ℝ) * |a * x + b * y - u|) '' Set.Ici 0)
      ≤ a * (f u + (m : ℝ) * |x - u|) + b * (f v + (m : ℝ) * |y - v|) := by linarith
    _ ≤ a * (sInf ((fun u ↦ f u + (m : ℝ) * |x - u|) '' Set.Ici 0) + ε / (2 * a)) +
          b * (sInf ((fun u ↦ f u + (m : ℝ) * |y - u|) '' Set.Ici 0) + ε / (2 * b)) := by gcongr
    _ = a • sInf ((fun u ↦ f u + (m : ℝ) * |x - u|) '' Set.Ici 0) +
          b • sInf ((fun u ↦ f u + (m : ℝ) * |y - u|) '' Set.Ici 0) + ε := by
        simp only [smul_eq_mul]; field_simp [ha_pos.ne', hb_pos.ne']; ring
private lemma monotone_infConvApprox {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (t : ℝ) : Monotone (fun m : ℕ ↦ infConvApprox f m t) := by
  intro m k hmk; refine le_csInf ⟨_, infConvApprox_base_mem f k t⟩ ?_
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  have hle := csInf_le (infConvApprox_bddBelow hf_mono hf0 m t) ⟨u, hu, rfl⟩
  dsimp only at hle; have hmk' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  exact hle.trans (by gcongr)
private lemma tendsto_infConvApprox {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ici 0) f)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ infConvApprox f m t) atTop (𝓝 (f t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases Metric.continuousWithinAt_iff.mp
    (continuousOn_Ici_of_convexOn_monotoneOn hf_conv hf_mono hf0 t ht) (ε / 2) (half_pos hε)
    with ⟨δ, hδ, hδ_prop⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((f t + 1) / δ)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlow : f t - ε / 2 ≤ infConvApprox f m t := by
    refine le_csInf ⟨_, infConvApprox_base_mem f m t⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases htu : |t - u| < δ
    · have hfu := hδ_prop hu (by rw [Real.dist_eq, abs_sub_comm]; exact htu)
      rw [Real.dist_eq, abs_lt] at hfu
      linarith [mul_nonneg (Nat.cast_nonneg m) (abs_nonneg (t - u))]
    · have htu' : δ ≤ |t - u| := by linarith
      have hfu : 0 ≤ f u := hf0 ▸ hf_mono (by simp) hu hu
      have hmul : f t + 1 ≤ (m : ℝ) * |t - u| :=
        calc f t + 1 = ((f t + 1) / δ) * δ := by field_simp [hδ.ne']
          _ ≤ (m : ℝ) * |t - u| :=
              mul_le_mul (hN.trans (Nat.cast_le.mpr hm)) htu' hδ.le (Nat.cast_nonneg m)
      linarith
  have hup := infConvApprox_le hf_mono hf0 m ht
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
end MonotoneApproximation

/-! ### 6. Public Convex Decoupling Theorems -/
section PublicTheorems
private lemma lintegral_de_la_pena_decoupling_zero {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ici 0) f)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (f |uStatOffDiagSum Φ x|) ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal (f ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  let μₙ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ α
  let μₖ : Measure (Fin k → Fin n → S) := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α
  have hstep : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (infConvApprox f m |uStatOffDiagSum Φ x|) ∂μₙ ≤
        ∫⁻ y, ENNReal.ofReal
          (infConvApprox f m ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)) ∂μₖ := by
    intro m
    have hlip := lipschitzWith_infConvApprox hf_mono hf0 m
    have hzero := infConvApprox_zero hf_mono hf0 m
    have hlhs_int :=
      integrable_lipschitz_comp_abs hlip hzero (integrable_uStatOffDiagSum (n := n) α hΦ_int)
    have hrhs_rec_int := integrable_lipschitz_comp_abs
      (lipschitzWith_comp_const_mul hlip (Nat.cast_nonneg (deLaPenaRecConst k))) (by simp [hzero])
      (integrable_decoupledUStatOffDiagSum (n := n) α hΦ_int)
    have hrhs_int := integrable_lipschitz_comp_abs
      (lipschitzWith_comp_const_mul hlip (Nat.cast_nonneg (deLaPenaConst k))) (by simp [hzero])
      (integrable_decoupledUStatOffDiagSum (n := n) α hΦ_int)
    rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int
        (ae_of_all _ fun _ ↦ infConvApprox_nonneg hf_mono hf0 m _),
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int
        (ae_of_all _ fun _ ↦ infConvApprox_nonneg hf_mono hf0 m _)]
    refine ENNReal.ofReal_le_ofReal
      ((de_la_pena_decoupling_lipschitz (n := n) α (convexOn_infConvApprox hf_conv hf_mono hf0 m)
        (monotoneOn_infConvApprox hf_mono hf0 m) hzero hlip hkn hΦ_sym hΦ_meas hΦ_int).trans
        (integral_mono hrhs_rec_int hrhs_int fun y ↦ ?_))
    refine (monotoneOn_infConvApprox hf_mono hf0 m)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ?_
    gcongr; exact Nat.cast_le.mpr (deLaPenaRecConst_le_deLaPenaConst k)
  exact le_of_tendsto_of_tendsto
    (lintegral_tendsto_of_tendsto_of_monotone
      (fun m ↦ (ENNReal.measurable_ofReal.comp
        ((lipschitzWith_infConvApprox hf_mono hf0 m).continuous.measurable.comp
          (continuous_abs.measurable.comp (measurable_uStatOffDiagSum hΦ_meas)))).aemeasurable)
      (ae_of_all _ fun _ _ _ hmn ↦
        ENNReal.ofReal_le_ofReal (monotone_infConvApprox hf_mono hf0 _ hmn))
      (ae_of_all _ fun _ ↦
        ENNReal.tendsto_ofReal (tendsto_infConvApprox hf_conv hf_mono hf0 (abs_nonneg _))))
    (lintegral_tendsto_of_tendsto_of_monotone
      (fun m ↦ (ENNReal.measurable_ofReal.comp
        ((lipschitzWith_infConvApprox hf_mono hf0 m).continuous.measurable.comp
          (measurable_const.mul (continuous_abs.measurable.comp
            (measurable_decoupledUStatOffDiagSum hΦ_meas))))).aemeasurable)
      (ae_of_all _ fun _ _ _ hmn ↦
        ENNReal.ofReal_le_ofReal (monotone_infConvApprox hf_mono hf0 _ hmn))
      (ae_of_all _ fun _ ↦ ENNReal.tendsto_ofReal
        (tendsto_infConvApprox hf_conv hf_mono hf0
          (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))))
    (Eventually.of_forall hstep)
/-- **de la Peña's Convex Decoupling Inequality (Nonnegative Lower-Integral Form)**. For $0 \le
k \le n$, any probability measure $\alpha$, any symmetric measurable integrable kernel $\Phi :
(\mathrm{Fin}\,k \to S) \to \mathbb{R}$, and any function $\Psi : \mathbb{R} \to \mathbb{R}$
that is convex and nondecreasing on $[0, \infty)$ with $\Psi(0) \ge 0$, $$\int^{-}
\Psi\bigl(|U_{n,k}^{\mathrm{sum}}(\Phi)(x)|\bigr)\,d\alpha^{\otimes n}(x) \le \int^{-}
\Psi\bigl(C_k |T_{n,k}^{\mathrm{dec}}(\Phi)(y)|\bigr)\, d(\alpha^{\otimes n})^{\otimes k}(y).$$ -/
theorem lintegral_de_la_pena_decoupling {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ)
    (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) (hΨ0 : 0 ≤ Ψ 0) :
    ∫⁻ x, ENNReal.ofReal (Ψ |uStatOffDiagSum Φ x|) ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  let f : ℝ → ℝ := fun t ↦ Ψ t - Ψ 0
  have hmain := lintegral_de_la_pena_decoupling_zero hkn α hΦ_sym hΦ_meas hΦ_int
    (convexOn_sub_const hΨ_conv (Ψ 0)) (monotoneOn_sub_const hΨ_mono (Ψ 0)) (sub_self (Ψ 0))
  have hsplit : ∀ {t : ℝ}, 0 ≤ t →
      ENNReal.ofReal (Ψ t) = ENNReal.ofReal (f t) + ENNReal.ofReal (Ψ 0) := fun {t} ht ↦ by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hΨ_mono (by simp) ht ht)) hΨ0]; congr 1; simp
  simp_rw [hsplit (abs_nonneg _), hsplit (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))]
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]; exact add_le_add_left hmain _
/-- **de la Peña's Convex Decoupling Inequality (Unconditional Extended-Real Form)**. Without
requiring $\Psi(0) \ge 0$, shifting by $\Psi(0)$ yields an unconditional inequality in
$\mathrm{EReal}$. -/
theorem ereal_de_la_pena_decoupling {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) :
    ((Ψ 0 : ℝ) : EReal) + ((∫⁻ x, ENNReal.ofReal (Ψ |uStatOffDiagSum Φ x| - Ψ 0)
        ∂(Measure.pi fun _ : Fin n ↦ α) : ℝ≥0∞) : EReal) ≤ ((Ψ 0 : ℝ) : EReal) +
      ((∫⁻ y, ENNReal.ofReal (Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|) - Ψ 0)
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) : ℝ≥0∞) : EReal) :=
  add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (lintegral_de_la_pena_decoupling_zero hkn α hΦ_sym hΦ_meas hΦ_int
      (convexOn_sub_const hΨ_conv (Ψ 0)) (monotoneOn_sub_const hΨ_mono (Ψ 0)) (sub_self (Ψ 0)))) _
/-- **de la Peña's Convex Decoupling Inequality (Bochner Integrable Form)**. If the decoupled
right-hand side is Bochner integrable, then the coupled left-hand side is also Bochner
integrable and satisfies the same expectation bound. -/
theorem integral_de_la_pena_decoupling {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ_rhs : Integrable (fun y : Fin k → Fin n → S ↦
      Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α)) :
    Integrable (fun x : Fin n → S ↦ Ψ |uStatOffDiagSum Φ x|) (Measure.pi fun _ : Fin n ↦ α) ∧
    ∫ x, Ψ |uStatOffDiagSum Φ x| ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫ y, Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  let μₙ : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ α
  let μₖ : Measure (Fin k → Fin n → S) := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α
  let f : ℝ → ℝ := fun t ↦ Ψ t - Ψ 0
  have hf_conv := convexOn_sub_const hΨ_conv (Ψ 0)
  have hf_mono := monotoneOn_sub_const hΨ_mono (Ψ 0)
  have hf0 : f 0 = 0 := sub_self (Ψ 0)
  have hf_lhs_meas : Measurable (fun x : Fin n → S ↦ f |uStatOffDiagSum Φ x|) :=
    ((continuousOn_Ici_of_convexOn_monotoneOn hf_conv hf_mono hf0).comp_continuous
      continuous_abs fun _ ↦ abs_nonneg _).measurable.comp (measurable_uStatOffDiagSum hΦ_meas)
  have hf_rhs_int : Integrable (fun y : Fin k → Fin n → S ↦
      f ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)) μₖ :=
    hΨ_rhs.sub (integrable_const (Ψ 0))
  have hf_rhs_nn : ∀ y : Fin k → Fin n → S,
      0 ≤ f ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|) :=
    fun _ ↦ sub_nonneg.mpr (hΨ_mono (by simp)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
  have hf_lhs_nn : ∀ x : Fin n → S, 0 ≤ f |uStatOffDiagSum Φ x| :=
    fun _ ↦ sub_nonneg.mpr (hΨ_mono (by simp) (abs_nonneg _) (abs_nonneg _))
  have hmain := lintegral_de_la_pena_decoupling_zero hkn α hΦ_sym hΦ_meas hΦ_int
    hf_conv hf_mono hf0
  have hf_lhs_int : Integrable (fun x : Fin n → S ↦ f |uStatOffDiagSum Φ x|) μₙ :=
    (lintegral_ofReal_ne_top_iff_integrable hf_lhs_meas.aestronglyMeasurable
      (ae_of_all _ hf_lhs_nn)).mp (ne_top_of_le_ne_top
        ((lintegral_ofReal_ne_top_iff_integrable hf_rhs_int.aestronglyMeasurable
          (ae_of_all _ hf_rhs_nn)).mpr hf_rhs_int) hmain)
  have hΨ_lhs_int : Integrable (fun x : Fin n → S ↦ Ψ |uStatOffDiagSum Φ x|) μₙ := by
    have hadd : Integrable (fun x : Fin n → S ↦ (Ψ |uStatOffDiagSum Φ x| - Ψ 0) + Ψ 0) μₙ :=
      hf_lhs_int.add (integrable_const (Ψ 0))
    simpa only [sub_add_cancel] using hadd
  refine ⟨hΨ_lhs_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf_lhs_int (ae_of_all _ hf_lhs_nn),
    ← ofReal_integral_eq_lintegral_ofReal hf_rhs_int (ae_of_all _ hf_rhs_nn),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf_rhs_nn)] at hmain
  have hsub_lhs : ∫ x, f |uStatOffDiagSum Φ x| ∂μₙ = (∫ x, Ψ |uStatOffDiagSum Φ x| ∂μₙ) - Ψ 0 := by
    simpa only [f, Pi.sub_apply, integral_const, probReal_univ, one_smul] using
      integral_sub hΨ_lhs_int (integrable_const (Ψ 0))
  have hsub_rhs : ∫ y, f ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|) ∂μₖ =
      (∫ y, Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|) ∂μₖ) - Ψ 0 := by
    simpa only [f, Pi.sub_apply, integral_const, probReal_univ, one_smul] using
      integral_sub hΨ_rhs (integrable_const (Ψ 0))
  linarith
/-- Exponential moment decoupling inequality for the coupled off-diagonal sum
`ProbabilityTheory.uStatOffDiagSum` and `c ≥ 0`. -/
theorem lintegral_exp_uStat_le_decoupled {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * |uStatOffDiagSum Φ x|)) ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * (deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ Real.exp (c * t)) :=
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      have hlin : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
      simpa [hlin, smul_eq_mul] using convexOn_exp.2 (Set.mem_univ (c * x))
        (Set.mem_univ (c * y)) ha hb hab⟩
  have hmono : MonotoneOn (fun t ↦ Real.exp (c * t)) (Set.Ici 0) :=
    fun _ _ _ _ hab ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hc)
  simpa only [mul_assoc] using lintegral_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int
    hconv hmono (by simp)
/-- Exponential moment decoupling inequality for the normalized ordered $U$-statistic
`ProbabilityTheory.orderedUStatistic` and `c ≥ 0`. -/
theorem lintegral_exp_orderedUStatistic_le_decoupled {k n : ℕ} (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α)) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * |orderedUStatistic Φ x|))
      ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * (deLaPenaConst k : ℝ) *
        |((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ * decoupledUStatOffDiagSum Φ y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
  let N : ℝ := ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)
  have hN_nn : 0 ≤ N⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlhs : ∀ x : Fin n → S,
      c * |orderedUStatistic Φ x| = c * N⁻¹ * |uStatOffDiagSum Φ x| := fun x ↦ by
    rw [orderedUStatistic_eq_inv_card_mul_uStatOffDiagSum, abs_mul, abs_of_nonneg hN_nn]; ring
  have hrhs : ∀ y : Fin k → Fin n → S,
      c * N⁻¹ * (deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y| =
        c * (deLaPenaConst k : ℝ) * |N⁻¹ * decoupledUStatOffDiagSum Φ y| := fun y ↦ by
    rw [abs_mul, abs_of_nonneg hN_nn]; ring
  simpa only [hlhs, hrhs] using lintegral_exp_uStat_le_decoupled hkn α hΦ_sym hΦ_meas hΦ_int
    (mul_nonneg hc hN_nn)
private lemma hasLaw_sample_of_iIndepFun {n : ℕ} {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {α : Measure S}
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P) :
    HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ : Fin n ↦ α) P where
  aemeasurable := aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
  map_eq := by
    rw [hX_ind.map_fun_eq_pi_map fun i ↦ (hX_law i).aemeasurable]
    congr 1; funext i; exact (hX_law i).map_eq
private lemma hasLaw_decoupled_of_iIndepFun {k n : ℕ} {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {α : Measure S} [IsProbabilityMeasure α]
    {Y : Fin k → Fin n → Ω → S} (hY_ind : iIndepFun (fun p : Fin k × Fin n ↦ Y p.1 p.2) P)
    (hY_law : ∀ (r : Fin k) (i : Fin n), HasLaw (Y r i) α P) :
    HasLaw (fun ω (r : Fin k) (i : Fin n) ↦ Y r i ω)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) P := by
  let Yflat : Ω → Fin k × Fin n → S := fun ω p ↦ Y p.1 p.2 ω
  have hprod : HasLaw Yflat (Measure.pi fun _ : Fin k × Fin n ↦ α) P :=
    { aemeasurable := aemeasurable_pi_iff.mpr fun (p : Fin k × Fin n) ↦
        (hY_law p.1 p.2).aemeasurable
      map_eq := by
        have h1 := hY_ind.map_fun_eq_pi_map fun (p : Fin k × Fin n) ↦
          (hY_law p.1 p.2).aemeasurable
        refine h1.trans ?_; congr 1; funext p; exact (hY_law p.1 p.2).map_eq }
  let eσ : Fin k × Fin n ≃ (_ : Fin k) × Fin n := (Equiv.sigmaEquivProd (Fin k) (Fin n)).symm
  have hmpσ := measurePreserving_piCongrLeft (fun _ : (_ : Fin k) × Fin n ↦ α) eσ
  have hmp := TauCeti.measurePreserving_piCurry (fun (_ : Fin k) (_ : Fin n) ↦ α)
  have hlaw1 : HasLaw (fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ S) eσ (Yflat ω))
      (Measure.pi fun _ : (_ : Fin k) × Fin n ↦ α) P := hmpσ.fun_comp_hasLaw hprod
  have hlaw2 : HasLaw (fun ω ↦ MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin n) ↦ S)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ S) eσ (Yflat ω)))
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) P := hmp.fun_comp_hasLaw hlaw1
  convert hlaw2 using 1; funext ω r i
  simp [Sigma.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eσ, Yflat]
private lemma measurable_psi_lhs {k n : ℕ} {S : Type*} [MeasurableSpace S]
    {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) {Ψ : ℝ → ℝ}
    (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) :
    Measurable (fun x : Fin n → S ↦ Ψ |uStatOffDiagSum Φ x|) :=
  (continuous_comp_abs_of_convexOn_monotoneOn hΨ_conv hΨ_mono).measurable.comp
    (measurable_uStatOffDiagSum hΦ_meas)
private lemma measurable_psi_rhs {k n : ℕ} {S : Type*} [MeasurableSpace S]
    {Φ : (Fin k → S) → ℝ} (hΦ_meas : Measurable Φ) {Ψ : ℝ → ℝ}
    (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) :
    Measurable (fun y : Fin k → Fin n → S ↦
      Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)) := by
  have heq : (fun y : Fin k → Fin n → S ↦
      Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)) =
      (fun t : ℝ ↦ Ψ |t|) ∘
        fun y : Fin k → Fin n → S ↦ (deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y| :=
    funext fun y ↦ by
      have hnn : 0 ≤ (deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y| :=
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      simp only [Function.comp_apply, abs_of_nonneg hnn]
  rw [heq]
  exact (continuous_comp_abs_of_convexOn_monotoneOn hΨ_conv hΨ_mono).measurable.comp
    (measurable_const.mul (continuous_abs.measurable.comp
      (measurable_decoupledUStatOffDiagSum hΦ_meas)))
/-- Random-variable lower-integral decoupling inequality for an i.i.d. sequence $X_0, \dots,
X_{n-1}$ and independent copies $(Y^0, \dots, Y^{k-1})$ on $(\Omega, P)$. -/
theorem lintegral_de_la_pena_decoupling_of_iIndepFun {k n : ℕ} (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {Y : Fin k → Fin n → Ω → S} (hY_ind : iIndepFun (fun p : Fin k × Fin n ↦ Y p.1 p.2) P)
    (hY_law : ∀ (r : Fin k) (i : Fin n), HasLaw (Y r i) α P)
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ)
    (hΨ_mono : MonotoneOn Ψ (Set.Ici 0)) (hΨ0 : 0 ≤ Ψ 0) :
    ∫⁻ ω, ENNReal.ofReal (Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)|) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal
        (Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|)) ∂P := by
  let fX : (Fin n → S) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Ψ |uStatOffDiagSum Φ x|)
  let fY : (Fin k → Fin n → S) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|))
  have hmX : Measurable fX :=
    ENNReal.measurable_ofReal.comp (measurable_psi_lhs (n := n) hΦ_meas hΨ_conv hΨ_mono)
  have hmY : Measurable fY :=
    ENNReal.measurable_ofReal.comp (measurable_psi_rhs (n := n) hΦ_meas hΨ_conv hΨ_mono)
  change ∫⁻ ω, fX (fun i ↦ X i ω) ∂P ≤ ∫⁻ ω, fY (fun r i ↦ Y r i ω) ∂P
  rw [(hasLaw_sample_of_iIndepFun hX_ind hX_law).lintegral_comp hmX.aemeasurable,
    (hasLaw_decoupled_of_iIndepFun hY_ind hY_law).lintegral_comp hmY.aemeasurable]
  exact lintegral_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int hΨ_conv hΨ_mono hΨ0
/-- Random-variable Bochner integral decoupling inequality for an i.i.d. sequence $X_0, \dots,
X_{n-1}$ and independent copies $(Y^0, \dots, Y^{k-1})$ on $(\Omega, P)$. -/
theorem integral_de_la_pena_decoupling_of_iIndepFun {k n : ℕ} (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {Y : Fin k → Fin n → Ω → S} (hY_ind : iIndepFun (fun p : Fin k × Fin n ↦ Y p.1 p.2) P)
    (hY_law : ∀ (r : Fin k) (i : Fin n), HasLaw (Y r i) α P)
    {Φ : (Fin k → S) → ℝ} (hΦ_sym : IsSymmetricKernel Φ) (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable Φ (Measure.pi fun _ : Fin k ↦ α))
    {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ (Set.Ici 0) Ψ) (hΨ_mono : MonotoneOn Ψ (Set.Ici 0))
    (hΨ_rhs : Integrable (fun ω : Ω ↦
      Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|)) P) :
    Integrable (fun ω : Ω ↦ Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)|) P ∧
    ∫ ω, Ψ |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ X (e r) ω)| ∂P ≤
      ∫ ω, Ψ ((deLaPenaConst k : ℝ) * |∑ e : Fin k ↪ Fin n, Φ (fun r ↦ Y r (e r) ω)|) ∂P := by
  have hlawX := hasLaw_sample_of_iIndepFun hX_ind hX_law
  have hlawY := hasLaw_decoupled_of_iIndepFun hY_ind hY_law
  let gX : (Fin n → S) → ℝ := fun x ↦ Ψ |uStatOffDiagSum Φ x|
  let gY : (Fin k → Fin n → S) → ℝ :=
    fun y ↦ Ψ ((deLaPenaConst k : ℝ) * |decoupledUStatOffDiagSum Φ y|)
  have hlhs_m : AEStronglyMeasurable gX (Measure.pi fun _ : Fin n ↦ α) :=
    (measurable_psi_lhs (n := n) hΦ_meas hΨ_conv hΨ_mono).aestronglyMeasurable
  have hrhs_m : AEStronglyMeasurable gY (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) :=
    (measurable_psi_rhs (n := n) hΦ_meas hΨ_conv hΨ_mono).aestronglyMeasurable
  have hrhs_pi : Integrable gY (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
    rw [← hlawY.map_eq]
    exact (integrable_map_measure (hlawY.map_eq ▸ hrhs_m) hlawY.aemeasurable).mpr hΨ_rhs
  obtain ⟨hlhs_pi, hle⟩ := integral_de_la_pena_decoupling hkn α hΦ_sym hΦ_meas hΦ_int
    hΨ_conv hΨ_mono hrhs_pi
  refine ⟨hlawX.integrable_comp hlhs_pi, ?_⟩
  change ∫ ω, (gX ∘ fun ω i ↦ X i ω) ω ∂P ≤ ∫ ω, (gY ∘ fun ω r i ↦ Y r i ω) ω ∂P
  rw [hlawX.integral_comp hlhs_m, hlawY.integral_comp hrhs_m]; exact hle
end PublicTheorems

/-! ### 7. Concrete Rademacher Decoupling Witness -/
section Witnesses
/-- Concrete nontrivial witness for $k = 2, n = 2$ on symmetric Rademacher variables with
kernel $\Phi(u_0, u_1) = \mathbf{1}_{u_0 = u_1} - \mathbf{1}_{u_0 \ne u_1}$ and quadratic
convex function $\Psi(t) = t^2$: both coupled and decoupled moments are strictly finite and
satisfy the decoupling bound with $C_2 = 8$. -/
theorem exists_rademacher_decoupling_witness :
    ∃ (α : Measure Bool) (_ : IsProbabilityMeasure α) (Φ : (Fin 2 → Bool) → ℝ),
      IsSymmetricKernel Φ ∧ Measurable Φ ∧ Integrable Φ (Measure.pi fun _ : Fin 2 ↦ α) ∧
      (∫⁻ x, ENNReal.ofReal (|uStatOffDiagSum (n := 2) Φ x| ^ 2)
        ∂(Measure.pi fun _ : Fin 2 ↦ α) ≤
      ∫⁻ y, ENNReal.ofReal
        (((deLaPenaConst 2 : ℝ) * |decoupledUStatOffDiagSum (n := 2) Φ y|) ^ 2)
        ∂(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ α)) ∧
      (∫⁻ y, ENNReal.ofReal
        (((deLaPenaConst 2 : ℝ) * |decoupledUStatOffDiagSum (n := 2) Φ y|) ^ 2)
        ∂(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ α) < ⊤) := by
  let α : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hα : IsProbabilityMeasure α := ⟨by
    simp only [α, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let Φ : (Fin 2 → Bool) → ℝ := fun u ↦ if u 0 = u 1 then 1 else -1
  have hΦ_sym : IsSymmetricKernel Φ := fun σ u ↦ by
    dsimp only [Φ]; congr 1; ext; revert σ u; decide
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have : a * (x ^ 2) + b * (y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * (x ^ 2) + b * (y ^ 2) - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) :=
    fun a ha b hb hab ↦ sq_le_sq' (by linarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]) hab
  exact ⟨α, hα, Φ, hΦ_sym, Measurable.of_discrete, Integrable.of_finite,
    lintegral_de_la_pena_decoupling (k := 2) (n := 2) le_rfl
      α hΦ_sym Measurable.of_discrete Integrable.of_finite hconv hmono (by simp),
    (lintegral_ofReal_ne_top_iff_integrable (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr Integrable.of_finite |>.lt_top⟩
end Witnesses
end ProbabilityTheory

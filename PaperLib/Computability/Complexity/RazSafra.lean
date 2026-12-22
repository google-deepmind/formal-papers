module

public import PaperLib.Computability.Complexity.BPP
public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PaperLib.Meta.Megatheorem

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Dinur–Steurer and Raz–Safra Set Cover Gap Pillar, Polytime Log Estimator, and Corollaries

States the sharp Dinur–Steurer polynomial-time $(1 - \varepsilon)\ln N$ Set Cover gap-reduction
pillar from 3-SAT (`PaperLib.Computability.dinurSteurer_threeSAT_to_setCover`) over the bundled
reduction carrier `PaperLib.Computability.RazSafraGapReduction`, derives the Raz–Safra /
Lund–Yannakakis logarithmic Set Cover gap reduction
(`PaperLib.Computability.razSafra_threeSAT_to_setCover`),
`PaperLib.Computability.nonempty_razSafraGapReduction`, and deterministic logarithmic Set Cover
inapproximability under $\mathrm{P} \neq \mathrm{NP}$
(`PaperLib.Computability.razSafra_exists_deterministic_approx_hardness`) as
`@[megatheorem_corollary]` theorems, develops bounded unary summation
(`PaperLib.Computability.ComputableInPolyTime.sum_lt_unary`), polynomial-time fixed-point
natural-logarithm estimation (`PaperLib.Computability.approxLogScaled`), and polynomial-time
finite 3-SAT lookup (`PaperLib.Computability.exists_small_3sat_list`,
`PaperLib.Computability.computableInPolyTime_mem_finite_3sat`) under standard Lean axioms, and
establishes unmarked base cases and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- **Bounded unary summation, fixed-point logarithm, & finite 3-SAT lookup (standard Lean axioms)**:
  `PaperLib.Computability.ComputableInPolyTime.sum_lt_unary`,
  `PaperLib.Computability.approxLogScaled`, `PaperLib.Computability.approxLogScaled_def`,
  `PaperLib.Computability.approxLogScaled_eq_sum_Ico`,
  `PaperLib.Computability.approxLogScaled_zero`, `PaperLib.Computability.approxLogScaled_one`,
  `PaperLib.Computability.computableInPolyTime_approxLogScaled`,
  `PaperLib.Computability.abs_approxLogScaled_div_sub_log_le`,
  `PaperLib.Computability.approxLogScaled_div_bounds`,
  `PaperLib.Computability.exists_small_3sat_list`,
  `PaperLib.Computability.computableInPolyTime_mem_finite_3sat`.
- **Set Cover gap base cases & sharpness (under standard Lean axioms)**:
  `PaperLib.Computability.universalSetCoverInstance`,
  `PaperLib.Computability.singletonSetCoverInstance`,
  `PaperLib.Computability.minCoverSize_universalSetCoverInstance`,
  `PaperLib.Computability.minCoverSize_singletonSetCoverInstance`,
  `PaperLib.Computability.exists_coverable_setCover_gap_pair`,
  `PaperLib.Computability.not_razSafra_unsat_bound_at_numElems_one`,
  `PaperLib.Computability.not_razSafra_unsat_bound_for_large_c_on_singleton`.
- **Canonical Dinur–Steurer megatheorem & `@[megatheorem_corollary]` consequences**:
  `PaperLib.Computability.RazSafraGapReduction`,
  `PaperLib.Computability.dinurSteurer_threeSAT_to_setCover`,
  `PaperLib.Computability.razSafra_threeSAT_to_setCover`,
  `PaperLib.Computability.nonempty_razSafraGapReduction`,
  `PaperLib.Computability.razSafra_exists_deterministic_approx_hardness`.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Standard Lean axioms Bounded Unary Summation and Fixed-Point Logarithm Estimator
-/

/-- Bounded unary summation: if `bound : α → ℕ` and `f : α × ℕ → ℕ` are computable in polynomial
time in unary (`unaryUnit`), then `x ↦ ∑ i ∈ Finset.range (bound x), f (x, i)` is computable in
polynomial time in unary. -/
theorem ComputableInPolyTime.sum_lt_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit f) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ∑ i ∈ Finset.range (bound x), f (x, i)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let enc1 := encodeProdList ea unaryUnit
  have hf_rep : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p ↦ List.replicate (f p) true) :=
    (hf.prodMk (computableInPolyTime_const enc1 encodeBool true)).comp
      computableInPolyTime_list_replicate
  have hflat := hbound.build_flatMap_bool hf_rep
  refine (hflat.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have haux : ∀ k : ℕ,
      ((List.range k).flatMap fun i ↦ List.replicate (f (x, i)) true).length =
        ∑ i ∈ Finset.range k, f (x, i) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp [List.range_succ, Finset.sum_range_succ, ih]
  exact haux (bound x)

/-- Scaled integer Riemann-sum approximation to `10000 * n * Real.log n`:
`approxLogScaled n = ∑ j ∈ Finset.Ico 100 (100 * n), (10000 * n) / j`.

Computable in polynomial time in unary `n` and satisfies
`|(approxLogScaled n : ℝ) / (10000 * n) - Real.log n| ≤ 1 / 50` for every `n ≥ 1`. -/
@[expose]
def approxLogScaled (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (100 * n), if 100 ≤ j then (10000 * n) / j else 0

lemma approxLogScaled_def (n : ℕ) :
    approxLogScaled n =
      ∑ j ∈ Finset.range (100 * n), if 100 ≤ j then (10000 * n) / j else 0 := rfl

lemma approxLogScaled_eq_sum_Ico (n : ℕ) :
    approxLogScaled n = ∑ j ∈ Finset.Ico 100 (100 * n), (10000 * n) / j := by
  rw [approxLogScaled_def, ← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_Ico, Finset.mem_range, and_comm]

@[simp, grind =]
lemma approxLogScaled_zero : approxLogScaled 0 = 0 := by
  simp [approxLogScaled_def]

@[simp, grind =]
lemma approxLogScaled_one : approxLogScaled 1 = 0 := by
  simp [approxLogScaled_eq_sum_Ico]

/-- `approxLogScaled` is computable in polynomial time under `unaryUnit`. -/
theorem computableInPolyTime_approxLogScaled :
    ComputableInPolyTime unaryUnit unaryUnit approxLogScaled := by
  have hn0 : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ n) :=
    computableInPolyTime_id unaryUnit
  have h100n : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ 100 * n) :=
    ((computableInPolyTime_const unaryUnit unaryUnit 100).prodMk hn0).comp
      computableInPolyTime_mul_unary
  let enc1 := encodeProdList unaryUnit unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : ℕ × ℕ ↦ p.1) :=
    computableInPolyTime_fst unaryUnit unaryUnit
  have hj1 : ComputableInPolyTime enc1 unaryUnit (fun p : ℕ × ℕ ↦ p.2) :=
    computableInPolyTime_snd unaryUnit unaryUnit
  have h10000n : ComputableInPolyTime enc1 unaryUnit (fun p : ℕ × ℕ ↦ 10000 * p.1) :=
    ((computableInPolyTime_const enc1 unaryUnit 10000).prodMk hn1).comp
      computableInPolyTime_mul_unary
  have hdiv := (h10000n.prodMk hj1).comp computableInPolyTime_div_unary
  have hcond := ((computableInPolyTime_const enc1 unaryUnit 100).prodMk hj1).comp
    computableInPolyTime_le_unary
  have hterm := ComputableInPolyTime.ite hcond hdiv (computableInPolyTime_const enc1 unaryUnit 0)
  refine (ComputableInPolyTime.sum_lt_unary h100n hterm).of_eq fun n ↦ ?_
  rw [approxLogScaled_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 100 ≤ j <;> simp [hj]

private lemma log_succ_div_bounds {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
      Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ (1 : ℝ) / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hdiv_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by positivity
  constructor
  · have hinv : ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) = (((j + 1 : ℕ) : ℝ) / (j : ℝ))⁻¹ := by
      push_cast; field_simp
    have hle := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (j : ℝ) / ((j + 1 : ℕ) : ℝ) by positivity)
    rw [hinv, Real.log_inv] at hle
    have hsub : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = (1 : ℝ) / ((j : ℝ) + 1) := by
      push_cast; field_simp; ring
    linarith
  · have hle := Real.log_le_sub_one_of_pos hdiv_pos
    have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (1 : ℝ) / (j : ℝ) := by
      push_cast; field_simp; ring
    linarith

private lemma sum_inv_Ico_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / (j : ℝ) ∧
      (∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / (j : ℝ)) ≤ Real.log (n : ℝ) + 1 / 100 := by
  have htele_log :
      ∑ j ∈ Finset.Ico 100 (100 * n), Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
        Real.log (n : ℝ) := by
    have hsum : ∀ m : ℕ, 100 ≤ m →
        ∑ j ∈ Finset.Ico 100 m, Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) =
          Real.log (m : ℝ) - Real.log (100 : ℝ) := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := by omega
          exact_mod_cast this
        rw [Real.log_div (by positivity) (ne_of_gt hk_pos)]
        ring
    rw [hsum (100 * n) (by omega), Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by positivity)]
    ring
  have htele_diff :
      ∑ j ∈ Finset.Ico 100 (100 * n), ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j : ℝ) + 1)) =
        (1 : ℝ) / 100 - (1 : ℝ) / ((100 * n : ℕ) : ℝ) := by
    have hsum : ∀ m : ℕ, 100 ≤ m →
        ∑ j ∈ Finset.Ico 100 m, ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j : ℝ) + 1)) =
          (1 : ℝ) / 100 - (1 : ℝ) / (m : ℝ) := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        push_cast
        ring
    exact hsum (100 * n) (by omega)
  constructor
  · rw [← htele_log]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    exact (log_succ_div_bounds hj1).2
  · have hlow :
        ∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (n : ℝ) := by
      rw [← htele_log]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      exact (log_succ_div_bounds hj1).1
    have hsplit :
        (∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / (j : ℝ)) -
          (∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / ((j : ℝ) + 1)) =
          (1 : ℝ) / 100 - (1 : ℝ) / ((100 * n : ℕ) : ℝ) := by
      rw [← Finset.sum_sub_distrib, htele_diff]
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / ((100 * n : ℕ) : ℝ) := by positivity
    linarith

/-- For every `n ≥ 1`, `(approxLogScaled n : ℝ) / (10000 * n)` approximates `Real.log n` to within
additive error `1 / 50`. -/
theorem abs_approxLogScaled_div_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    |(approxLogScaled n : ℝ) / (10000 * (n : ℝ)) - Real.log (n : ℝ)| ≤ 1 / 50 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD_pos : (0 : ℝ) < 10000 * (n : ℝ) := by positivity
  obtain ⟨hlog_le_harm, hharm_le_log⟩ := sum_inv_Ico_log_bounds hn
  rw [approxLogScaled_eq_sum_Ico, Nat.cast_sum, Finset.sum_div]
  have hfloor_upper :
      (∑ j ∈ Finset.Ico 100 (100 * n), (((10000 * n) / j : ℕ) : ℝ) / (10000 * (n : ℝ))) ≤
        ∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / (j : ℝ) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 1 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      exact_mod_cast this
    rw [div_le_div_iff₀ hD_pos hj_pos, one_mul]
    have hmul : ((10000 * n) / j) * j ≤ 10000 * n := Nat.div_mul_le_self _ _
    exact_mod_cast hmul
  have hfloor_lower :
      (∑ j ∈ Finset.Ico 100 (100 * n), (1 : ℝ) / (j : ℝ)) - 1 / 100 ≤
        ∑ j ∈ Finset.Ico 100 (100 * n), (((10000 * n) / j : ℕ) : ℝ) / (10000 * (n : ℝ)) := by
    have hterm_diff : ∀ j ∈ Finset.Ico 100 (100 * n),
        (1 : ℝ) / (j : ℝ) - (1 : ℝ) / (10000 * (n : ℝ)) ≤
          (((10000 * n) / j : ℕ) : ℝ) / (10000 * (n : ℝ)) := fun j hj ↦ by
      have hj_pos_nat : 0 < j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos_nat
      have hgt : 10000 * n < (((10000 * n) / j) + 1) * j := by
        have h1 := Nat.div_add_mod (10000 * n) j
        have h2 := Nat.mod_lt (10000 * n) hj_pos_nat
        nlinarith
      have hreal : 10000 * (n : ℝ) ≤ ((((10000 * n) / j : ℕ) : ℝ) + 1) * (j : ℝ) := by
        have hle_nat : 10000 * n ≤ (((10000 * n) / j) + 1) * j := hgt.le
        exact_mod_cast hle_nat
      have hdiv1 : (1 : ℝ) / (j : ℝ) ≤
          ((((10000 * n) / j : ℕ) : ℝ) + 1) / (10000 * (n : ℝ)) := by
        rw [div_le_div_iff₀ hj_pos hD_pos]
        linarith
      have hsplit : ((((10000 * n) / j : ℕ) : ℝ) + 1) / (10000 * (n : ℝ)) =
          (((10000 * n) / j : ℕ) : ℝ) / (10000 * (n : ℝ)) + (1 : ℝ) / (10000 * (n : ℝ)) :=
        add_div _ _ _
      linarith
    have hsum_le := Finset.sum_le_sum hterm_diff
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_le : ((Finset.Ico 100 (100 * n)).card : ℝ) ≤ 100 * (n : ℝ) := by
      rw [Nat.card_Ico]
      have hle_nat : 100 * n - 100 ≤ 100 * n := Nat.sub_le _ _
      exact_mod_cast hle_nat
    have herr_le : ((Finset.Ico 100 (100 * n)).card : ℝ) * ((1 : ℝ) / (10000 * (n : ℝ))) ≤
        1 / 100 := by
      have h1 : ((Finset.Ico 100 (100 * n)).card : ℝ) * ((1 : ℝ) / (10000 * (n : ℝ))) ≤
          (100 * (n : ℝ)) * ((1 : ℝ) / (10000 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have h2 : (100 * (n : ℝ)) * ((1 : ℝ) / (10000 * (n : ℝ))) = 1 / 100 := by
        field_simp [ne_of_gt hn_pos]; ring
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Multiplicative accuracy of `approxLogScaled`: for every `n ≥ 2`,
`(24 / 25) * Real.log n ≤ (approxLogScaled n : ℝ) / (10000 * n) ≤ (26 / 25) * Real.log n`. -/
theorem approxLogScaled_div_bounds {n : ℕ} (hn : 2 ≤ n) :
    (24 / 25 : ℝ) * Real.log (n : ℝ) ≤ (approxLogScaled n : ℝ) / (10000 * (n : ℝ)) ∧
      (approxLogScaled n : ℝ) / (10000 * (n : ℝ)) ≤ (26 / 25 : ℝ) * Real.log (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have habs := abs_approxLogScaled_div_sub_log_le hn1
  rw [abs_le] at habs
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h1 := (log_succ_div_bounds (by decide : 1 ≤ 1)).1
    norm_num at h1 ⊢
    exact h1
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  constructor <;> linarith

/-! ### Section 2: Standard Lean axioms Small-Scale Set Cover Gap Base Cases and Hypothesis
  Sharpness -/

/-- Coverable Set Cover instance on `s` ground elements with `s` copies of `Finset.univ`, having
minimum cover size `1` whenever `1 ≤ s`. -/
@[expose]
def universalSetCoverInstance (s : ℕ) : SetCoverInstance where
  numElems := s
  numSets := s
  sets := fun _ ↦ Finset.univ

@[simp, grind =]
lemma numElems_universalSetCoverInstance (s : ℕ) : (universalSetCoverInstance s).numElems = s := rfl

@[simp, grind =]
lemma numSets_universalSetCoverInstance (s : ℕ) : (universalSetCoverInstance s).numSets = s := rfl

@[simp, grind =]
lemma sets_universalSetCoverInstance (s : ℕ) (j : Fin s) :
    (universalSetCoverInstance s).sets j = Finset.univ := rfl

/-- Coverable Set Cover instance on `s` ground elements with `s` singleton sets `{j}`, having
minimum cover size `s`. -/
@[expose]
def singletonSetCoverInstance (s : ℕ) : SetCoverInstance where
  numElems := s
  numSets := s
  sets := fun j ↦ {j}

@[simp, grind =]
lemma numElems_singletonSetCoverInstance (s : ℕ) : (singletonSetCoverInstance s).numElems = s := rfl

@[simp, grind =]
lemma numSets_singletonSetCoverInstance (s : ℕ) : (singletonSetCoverInstance s).numSets = s := rfl

@[simp, grind =]
lemma sets_singletonSetCoverInstance (s : ℕ) (j : Fin s) :
    (singletonSetCoverInstance s).sets j = {j} := rfl

/-- Every `universalSetCoverInstance s` with `1 ≤ s` is coverable and has `minCoverSize = 1`. -/
theorem minCoverSize_universalSetCoverInstance {s : ℕ} (hs : 1 ≤ s) :
    (universalSetCoverInstance s).IsCoverable ∧
      (universalSetCoverInstance s).minCoverSize = 1 := by
  have hcov0 : (universalSetCoverInstance s).IsCover {⟨0, hs⟩} :=
    fun v ↦ ⟨⟨0, hs⟩, Finset.mem_singleton_self _, Finset.mem_univ v⟩
  have hcov : (universalSetCoverInstance s).IsCoverable := ⟨{⟨0, hs⟩}, hcov0⟩
  have hle : (universalSetCoverInstance s).minCoverSize ≤ 1 :=
    ((universalSetCoverInstance s).minCoverSize_le_card hcov0).trans_eq (Finset.card_singleton _)
  have hge : 1 ≤ (universalSetCoverInstance s).minCoverSize :=
    (universalSetCoverInstance s).one_le_minCoverSize hcov hs
  exact ⟨hcov, le_antisymm hle hge⟩

/-- Every `singletonSetCoverInstance s` is coverable and has `minCoverSize = s`. -/
theorem minCoverSize_singletonSetCoverInstance (s : ℕ) :
    (singletonSetCoverInstance s).IsCoverable ∧
      (singletonSetCoverInstance s).minCoverSize = s := by
  have huniv : (singletonSetCoverInstance s).IsCover Finset.univ :=
    fun v ↦ ⟨v, Finset.mem_univ v, Finset.mem_singleton_self v⟩
  have hcov : (singletonSetCoverInstance s).IsCoverable := ⟨Finset.univ, huniv⟩
  refine ⟨hcov, le_antisymm ?_ ?_⟩
  · simpa [singletonSetCoverInstance] using
      (singletonSetCoverInstance s).minCoverSize_le_numSets hcov
  · obtain ⟨C, hC, hcard⟩ :=
      (singletonSetCoverInstance s).exists_isCover_card_eq_minCoverSize hcov
    have hCeq : C = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hjC, hvj⟩ := hC v
      have hvj' : (⟨v.val, v.isLt⟩ : Fin s) ∈ ({(⟨j.val, j.isLt⟩ : Fin s)} : Finset (Fin s)) := hvj
      have heq : v.val = j.val := congrArg Fin.val (Finset.mem_singleton.mp hvj')
      exact Fin.ext heq ▸ hjC
    rw [← hcard, hCeq, Finset.card_univ, Fintype.card_fin]
    rfl

/-- Standard Lean axioms gap witness pair: for every `s ≥ 2`, `universalSetCoverInstance s` and
`singletonSetCoverInstance s` have identical dimensions `(s, s)`, are both coverable, and exhibit
an exact `1`-vs.-`s` gap with `Real.log s < minCoverSize`. -/
theorem exists_coverable_setCover_gap_pair {s : ℕ} (hs : 2 ≤ s) :
    ∃ H_yes H_no : SetCoverInstance,
      H_yes.numElems = s ∧ H_no.numElems = s ∧
      H_yes.numSets = s ∧ H_no.numSets = s ∧
      H_yes.IsCoverable ∧ H_no.IsCoverable ∧
      H_yes.minCoverSize = 1 ∧ H_no.minCoverSize = s ∧
      Real.log (H_no.numElems : ℝ) * (H_yes.minCoverSize : ℝ) < (H_no.minCoverSize : ℝ) := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨hcy, hmy⟩ := minCoverSize_universalSetCoverInstance hs1
  obtain ⟨hcn, hmn⟩ := minCoverSize_singletonSetCoverInstance s
  refine ⟨universalSetCoverInstance s, singletonSetCoverInstance s,
    rfl, rfl, rfl, rfl, hcy, hcn, hmy, hmn, ?_⟩
  rw [hmy, hmn]
  change Real.log (s : ℝ) * ((1 : ℕ) : ℝ) < (s : ℝ)
  rw [Nat.cast_one, mul_one]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hle := Real.log_le_sub_one_of_pos hs_pos
  linarith

/-- **Sharpness of `2 ≤ numElems` in `razSafra_threeSAT_to_setCover`**: if `H.numElems = 1`, then
`Real.log (H.numElems : ℝ) = 0`, so `c * Real.log N' * K` collapses to `0` and fails to exceed
`K ≥ 1`. -/
theorem not_razSafra_unsat_bound_at_numElems_one (H : SetCoverInstance) (h1 : H.numElems = 1)
    (c : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ¬ ((K : ℝ) < c * Real.log (H.numElems : ℝ) * (K : ℝ)) := by
  rw [h1, Nat.cast_one, Real.log_one, mul_zero, zero_mul]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  linarith

/-- **Sharpness of `c < 1` / bounded-constant range**: on `singletonSetCoverInstance 3` (where
`numElems = numSets = 3`), a constant `c = 4` violates `c * Real.log numElems * 1 ≤ minCoverSize`
because `minCoverSize = 3 < 4 * Real.log 3`. -/
theorem not_razSafra_unsat_bound_for_large_c_on_singleton :
    ∃ (H : SetCoverInstance) (c : ℝ),
      2 ≤ H.numElems ∧ H.numSets = H.numElems ^ 1 ∧ H.IsCoverable ∧ 0 < c ∧
      ¬ (c * Real.log (H.numElems : ℝ) * (1 : ℝ) ≤ (H.minCoverSize : ℝ)) := by
  obtain ⟨hcov, hmin⟩ := minCoverSize_singletonSetCoverInstance 3
  refine ⟨singletonSetCoverInstance 3, 4, by decide, by decide, hcov, by norm_num, ?_⟩
  rw [hmin]
  change ¬ (4 * Real.log ((3 : ℕ) : ℝ) * 1 ≤ ((3 : ℕ) : ℝ))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := (log_succ_div_bounds (by decide : 1 ≤ 1)).1
    norm_num at h1 ⊢
    exact h1
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h2 := (log_succ_div_bounds (by decide : 1 ≤ 2)).1
    norm_num at h2 ⊢
    exact h2
  have hlog3 : (5 / 6 : ℝ) ≤ Real.log 3 := by
    have heq : (3 : ℝ) = 2 * (3 / 2) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  norm_num at hlog3 ⊢
  linarith

/-- Standard Lean axioms non-vacuity witness for polynomial-time Set Cover estimators:
`SetCoverInstance.numSets` is computable in polynomial time and satisfies
`H.minCoverSize ≤ H.numSets ≤ H.numSets * H.minCoverSize` on every coverable instance with
`1 ≤ H.numElems`. -/
private theorem computableInPolyTime_numSets_estimator_witness :
    ∃ est : SetCoverInstance → ℕ,
      ComputableInPolyTime encodeSetCover unaryUnit est ∧
      ∀ H : SetCoverInstance, H.IsCoverable → 1 ≤ H.numElems →
        H.minCoverSize ≤ est H ∧ est H ≤ H.numSets * H.minCoverSize := by
  refine ⟨SetCoverInstance.numSets, computableInPolyTime_numSets_setCover, fun H hcov hne ↦ ?_⟩
  exact ⟨H.minCoverSize_le_numSets hcov,
    Nat.le_mul_of_pos_right H.numSets (H.one_le_minCoverSize hcov hne)⟩

private def bitstringsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitstringsOfLen n).flatMap fun w ↦ [false :: w, true :: w]

private lemma mem_bitstringsOfLen {n : ℕ} {w : List Bool} :
    w ∈ bitstringsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [bitstringsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [bitstringsOfLen]
    | cons b w =>
      cases b <;> simp [bitstringsOfLen, ih]

/-- For every encoding-length threshold `B : ℕ`, there exists a finite list `L` of satisfiable
3-CNF formulas containing every satisfiable `ψ : ThreeSATInstance` with
`(encodeThreeSAT ψ).length < B`. -/
theorem exists_small_3sat_list (B : ℕ) :
    ∃ L : List ThreeSATInstance,
      (∀ ψ ∈ L, ψ ∈ threeSATLanguage) ∧
      (∀ ψ : ThreeSATInstance, ψ ∈ threeSATLanguage → (encodeThreeSAT ψ).length < B → ψ ∈ L) := by
  classical
  let E : Finset (List Bool) :=
    (Finset.range B).biUnion fun l ↦ (bitstringsOfLen l).toFinset
  have hmemE : ∀ w : List Bool, w.length < B → w ∈ E := fun w hw ↦
    Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr hw,
      List.mem_toFinset.mpr (mem_bitstringsOfLen.mpr rfl)⟩
  let f : List Bool → Option ThreeSATInstance := fun w ↦
    if h : ∃ ψ ∈ threeSATLanguage, encodeThreeSAT ψ = w then some (Classical.choose h) else none
  refine ⟨(E.toList).filterMap f, ?_, fun ψ hsat hlen ↦ ?_⟩
  · intro ψ hmem
    rcases List.mem_filterMap.mp hmem with ⟨w, _, hfw⟩
    dsimp only [f] at hfw
    split_ifs at hfw with hex
    · injection hfw with heq
      exact heq ▸ (Classical.choose_spec hex).1
  · refine List.mem_filterMap.mpr ⟨encodeThreeSAT ψ, Finset.mem_toList.mpr (hmemE _ hlen), ?_⟩
    dsimp only [f]
    split_ifs with hex
    · exact congrArg some (encodeThreeSAT_injective (Classical.choose_spec hex).2)
    · exact False.elim (hex ⟨ψ, hsat, rfl⟩)

/-- Membership testing `ψ ↦ decide (ψ ∈ L)` in any fixed finite list `L : List ThreeSATInstance`
is computable in deterministic polynomial time under `encodeThreeSAT` and `encodeBool`. -/
theorem computableInPolyTime_mem_finite_3sat (L : List ThreeSATInstance) :
    ComputableInPolyTime encodeThreeSAT encodeBool
      (fun ψ : ThreeSATInstance ↦ decide (ψ ∈ L)) := by
  induction L with
  | nil =>
    simpa using computableInPolyTime_const encodeThreeSAT encodeBool false
  | cons ψ₀ rest ih =>
    have hid_bits : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
        encodeThreeSAT :=
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
    have hc_bits : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
        (fun _ : ThreeSATInstance ↦ encodeThreeSAT ψ₀) :=
      computableInPolyTime_const encodeThreeSAT (id : List Bool → List Bool) (encodeThreeSAT ψ₀)
    have hlen_eq : ComputableInPolyTime encodeThreeSAT encodeBool
        (fun ψ : ThreeSATInstance ↦
          decide ((encodeThreeSAT ψ).length = (encodeThreeSAT ψ₀).length)) :=
      ((computableInPolyTime_length encodeThreeSAT).prodMk
        (computableInPolyTime_const encodeThreeSAT unaryUnit (encodeThreeSAT ψ₀).length)).comp
        computableInPolyTime_eq_unary
    let enc1 := encodeProdList encodeThreeSAT unaryUnit
    have hb1 : ComputableInPolyTime enc1 encodeBool
        (fun p : ThreeSATInstance × ℕ ↦ (encodeThreeSAT p.1).getD p.2 false) :=
      (((computableInPolyTime_fst encodeThreeSAT unaryUnit).comp hid_bits).prodMk
        (computableInPolyTime_snd encodeThreeSAT unaryUnit)).comp computableInPolyTime_list_getD
    have hb2 : ComputableInPolyTime enc1 encodeBool
        (fun p : ThreeSATInstance × ℕ ↦ (encodeThreeSAT ψ₀).getD p.2 false) :=
      (((computableInPolyTime_fst encodeThreeSAT unaryUnit).comp hc_bits).prodMk
        (computableInPolyTime_snd encodeThreeSAT unaryUnit)).comp computableInPolyTime_list_getD
    have hall := (computableInPolyTime_length encodeThreeSAT).forall_lt (hb1.beq_bool hb2)
    have heq_head : ComputableInPolyTime encodeThreeSAT encodeBool
        (fun ψ : ThreeSATInstance ↦ decide (ψ = ψ₀)) := by
      refine (hlen_eq.and hall).of_eq fun ψ ↦ ?_
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range,
        beq_iff_eq]
      constructor
      · rintro ⟨hlen, hget⟩
        refine encodeThreeSAT_injective (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
        have h := hget i hi₁
        simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h
      · rintro rfl
        exact ⟨rfl, fun _ _ ↦ rfl⟩
    refine (heq_head.or ih).of_eq fun ψ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp [List.mem_cons]

/-! ### Section 3: Bundled Set Cover Gap Reduction and Dinur–Steurer Megatheorem -/

/-- Bundled structure packaging a deterministic polynomial-time logarithmic Set Cover gap reduction
from 3-SAT together with its structural, completeness, and soundness guarantees. -/
structure RazSafraGapReduction where
  /-- Polynomial-time reduction mapping each 3-CNF formula `ψ` to a Set Cover instance `H^ψ`. -/
  red : ThreeSATInstance → SetCoverInstance
  /-- Unary polynomial-time target cover-size function `K(N')`. -/
  K : ℕ → ℕ
  /-- Polynomial set-count exponent `M' = (N')^α`. -/
  α : ℕ
  /-- Logarithmic soundness constant `c ∈ (0, 1)`. -/
  c : ℝ
  /-- Polynomial-time computability of `red` from `encodeThreeSAT` to `encodeSetCover`. -/
  poly_red : ComputableInPolyTime encodeThreeSAT encodeSetCover red
  /-- Polynomial-time computability of `K` in unary (`unaryUnit`). -/
  poly_K : ComputableInPolyTime unaryUnit unaryUnit K
  /-- Nondegenerate exponent `1 ≤ α`. -/
  one_le_alpha : 1 ≤ α
  /-- Positivity `0 < c`. -/
  c_pos : 0 < c
  /-- Upper bound `c < 1`. -/
  c_lt_one : c < 1
  /-- Nondegeneracy `1 ≤ K n` for all `n`. -/
  one_le_K : ∀ n : ℕ, 1 ≤ K n
  /-- Every output instance has `2 ≤ numElems`. -/
  two_le_numElems : ∀ ψ : ThreeSATInstance, 2 ≤ (red ψ).numElems
  /-- Output universe size dominates input encoding length:
  `(encodeThreeSAT ψ).length ≤ numElems`. -/
  length_le_numElems : ∀ ψ : ThreeSATInstance, (encodeThreeSAT ψ).length ≤ (red ψ).numElems
  /-- Exact polynomial relation `numSets = numElems ^ α`. -/
  numSets_eq_pow : ∀ ψ : ThreeSATInstance, (red ψ).numSets = (red ψ).numElems ^ α
  /-- Every output instance is coverable (`Finset.univ` covers all ground elements). -/
  isCoverable : ∀ ψ : ThreeSATInstance, (red ψ).IsCoverable
  /-- Completeness on satisfiable 3-SAT formulas: `minCoverSize = K(numElems)`. -/
  sat_minCoverSize : ∀ ψ : ThreeSATInstance,
    ψ ∈ threeSATLanguage → (red ψ).minCoverSize = K (red ψ).numElems
  /-- Soundness on unsatisfiable 3-SAT formulas:
  `c * Real.log numElems * K(numElems) ≤ minCoverSize`. -/
  unsat_minCoverSize : ∀ ψ : ThreeSATInstance,
    ψ ∉ threeSATLanguage →
      c * Real.log ((red ψ).numElems : ℝ) * (K (red ψ).numElems : ℝ) ≤
        ((red ψ).minCoverSize : ℝ)

/-- **Dinur–Steurer Sharp Logarithmic Set Cover Gap Reduction**
(I. Dinur and D. Steurer, *Analytical approach to parallel repetition*, Proc. 46th Annual ACM
Symposium on Theory of Computing (STOC 2014), pp. 624–633, Theorem 1.1; see also U. Feige,
*A threshold of $\ln n$ for approximating set cover*, J. ACM 45 (1998), no. 4, 634–652,
Theorem 4.4):

For every real parameter `ε` with `0 < ε` and `ε < 1`, there exists a deterministic polynomial-time
Set Cover gap reduction `R : RazSafraGapReduction` from 3-SAT (`encodeThreeSAT` to `encodeSetCover`)
with sharp logarithmic soundness constant `R.c = 1 - ε`, so satisfiable 3-CNF formulas satisfy
`(R.red ψ).minCoverSize = R.K (R.red ψ).numElems` while unsatisfiable 3-CNF formulas satisfy
`(1 - ε) * Real.log (R.red ψ).numElems * R.K (R.red ψ).numElems ≤ (R.red ψ).minCoverSize`. -/
megatheorem dinurSteurer_threeSAT_to_setCover {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ R : RazSafraGapReduction, R.c = 1 - ε

/-! ### Section 4: Raz–Safra Gap Reduction and `@[megatheorem_corollary]` Consequences -/

/-- **Raz–Safra / Lund–Yannakakis Logarithmic Set Cover Gap Reduction**
(Lund & Yannakakis 1994, *J. ACM* 41(5), 960–981; Raz & Safra 1997, *Proc. 29th ACM STOC*,
pp. 475–484; derived here by instantiating `dinurSteurer_threeSAT_to_setCover` at `ε = 1 / 2`):

There exist a deterministic polynomial-time reduction `red : ThreeSATInstance → SetCoverInstance`
(under `encodeThreeSAT` and `encodeSetCover`), a deterministic polynomial-time target scale
`K : ℕ → ℕ` (under `unaryUnit`), a positive integer exponent `α ≥ 1`, and a real constant
`c ∈ (0, 1)` such that for every 3-CNF formula `ψ : ThreeSATInstance`:
1. `(red ψ).numElems ≥ 2`, `(encodeThreeSAT ψ).length ≤ (red ψ).numElems`,
   `(red ψ).numSets = (red ψ).numElems ^ α`, `(red ψ).IsCoverable`, and `1 ≤ K n` for all `n : ℕ`;
2. (**Completeness**) if `ψ ∈ threeSATLanguage`, then
   `(red ψ).minCoverSize = K (red ψ).numElems`;
3. (**Soundness**) if `ψ ∉ threeSATLanguage`, then
   `c * Real.log (red ψ).numElems * K (red ψ).numElems ≤ (red ψ).minCoverSize`. -/
@[megatheorem_corollary] theorem razSafra_threeSAT_to_setCover :
    ∃ (red : ThreeSATInstance → SetCoverInstance) (K : ℕ → ℕ) (α : ℕ) (c : ℝ),
      ComputableInPolyTime encodeThreeSAT encodeSetCover red ∧
      ComputableInPolyTime unaryUnit unaryUnit K ∧
      1 ≤ α ∧ 0 < c ∧ c < 1 ∧ (∀ n : ℕ, 1 ≤ K n) ∧
      (∀ ψ : ThreeSATInstance,
        2 ≤ (red ψ).numElems ∧
        (encodeThreeSAT ψ).length ≤ (red ψ).numElems ∧
        (red ψ).numSets = (red ψ).numElems ^ α ∧
        (red ψ).IsCoverable) ∧
      (∀ ψ : ThreeSATInstance,
        ψ ∈ threeSATLanguage → (red ψ).minCoverSize = K (red ψ).numElems) ∧
      (∀ ψ : ThreeSATInstance,
        ψ ∉ threeSATLanguage →
          c * Real.log ((red ψ).numElems : ℝ) * (K (red ψ).numElems : ℝ) ≤
            ((red ψ).minCoverSize : ℝ)) := by
  obtain ⟨R, _⟩ := dinurSteurer_threeSAT_to_setCover (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨R.red, R.K, R.α, R.c, R.poly_red, R.poly_K, R.one_le_alpha, R.c_pos, R.c_lt_one,
    R.one_le_K, fun ψ ↦ ⟨R.two_le_numElems ψ, R.length_le_numElems ψ, R.numSets_eq_pow ψ,
      R.isCoverable ψ⟩, R.sat_minCoverSize, R.unsat_minCoverSize⟩

/-- Canonical inhabitation of `RazSafraGapReduction` from `dinurSteurer_threeSAT_to_setCover`. -/
@[megatheorem_corollary] theorem nonempty_razSafraGapReduction : Nonempty RazSafraGapReduction := by
  obtain ⟨R, _⟩ := dinurSteurer_threeSAT_to_setCover (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨R⟩

/-- **Deterministic Logarithmic Inapproximability of Set Cover** (Raz & Safra 1997; Lund &
Yannakakis 1994): if `threeSATLanguage ∉ InP encodeThreeSAT` ($\mathrm{P} \neq \mathrm{NP}$),
then there exist constants `c > 0` and `N₀ ≥ 2` such that no deterministic polynomial-time
estimator `est : SetCoverInstance → ℕ` satisfies
`H.minCoverSize ≤ est H ≤ c * Real.log H.numElems * H.minCoverSize` across all coverable Set Cover
instances `H` with `N₀ ≤ H.numElems`. -/
@[megatheorem_corollary] theorem razSafra_exists_deterministic_approx_hardness
    (hNotP : ¬ InP encodeThreeSAT threeSATLanguage) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
      ¬ ∃ est : SetCoverInstance → ℕ,
        ComputableInPolyTime encodeSetCover unaryUnit est ∧
        ∀ H : SetCoverInstance, H.IsCoverable → N₀ ≤ H.numElems →
          (H.minCoverSize : ℝ) ≤ (est H : ℝ) ∧
            (est H : ℝ) ≤ c * Real.log (H.numElems : ℝ) * (H.minCoverSize : ℝ) := by
  obtain ⟨R⟩ := nonempty_razSafraGapReduction
  have hc0 : 0 < R.c := R.c_pos
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 2 (Real.exp (2 / R.c)))
  have hN₀2 : 2 ≤ N₀ := by
    have hle : (2 : ℝ) ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀_gt.le
    exact_mod_cast hle
  obtain ⟨q, hq_low, hq_high⟩ :=
    exists_rat_btwn (show (3 / 5 : ℝ) * R.c < (4 / 5 : ℝ) * R.c by linarith)
  have hq_pos : 0 < q := by
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq_low
    exact_mod_cast hq_real_pos
  let num : ℕ := q.num.natAbs
  let den : ℕ := q.den
  have hden_pos : 0 < den := q.pos
  have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
    rw [Rat.cast_def]
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hnum_eq : q.num = (num : ℤ) := (Int.natAbs_of_nonneg hnum_nonneg).symm
    rw [hnum_eq, Int.cast_natCast]
  refine ⟨R.c / 2, N₀, by positivity, hN₀2, ?_⟩
  rintro ⟨est, hestP, hest_bound⟩
  apply hNotP
  obtain ⟨L_small, hL_sat, hL_complete⟩ := exists_small_3sat_list N₀
  have hN_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ (R.red ψ).numElems) :=
    R.poly_red.comp computableInPolyTime_numElems_setCover
  have hK_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ R.K (R.red ψ).numElems) :=
    hN_P.comp R.poly_K
  have hest_red_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ est (R.red ψ)) :=
    R.poly_red.comp hestP
  have hlog_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦ approxLogScaled (R.red ψ).numElems) :=
    hN_P.comp computableInPolyTime_approxLogScaled
  have hlhs_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦
        (10000 * den) * (R.red ψ).numElems * est (R.red ψ)) :=
    ((((computableInPolyTime_const encodeThreeSAT unaryUnit (10000 * den)).prodMk hN_P).comp
      computableInPolyTime_mul_unary).prodMk hest_red_P).comp computableInPolyTime_mul_unary
  have hrhs_P : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun ψ : ThreeSATInstance ↦
        num * approxLogScaled (R.red ψ).numElems * R.K (R.red ψ).numElems) :=
    ((((computableInPolyTime_const encodeThreeSAT unaryUnit num).prodMk hlog_P).comp
      computableInPolyTime_mul_unary).prodMk hK_P).comp computableInPolyTime_mul_unary
  have hcmp_P := (hlhs_P.prodMk hrhs_P).comp computableInPolyTime_le_unary
  have hsmall_cond_P := (hN_P.prodMk (computableInPolyTime_const encodeThreeSAT unaryUnit N₀)).comp
    computableInPolyTime_lt_unary
  have hdec_P := ComputableInPolyTime.ite hsmall_cond_P
    (computableInPolyTime_mem_finite_3sat L_small) hcmp_P
  refine inP_iff.mpr ⟨_, fun ψ ↦ ?_, hdec_P⟩
  by_cases hlt : (R.red ψ).numElems < N₀
  · simp only [Function.comp_apply, hlt, decide_true, ↓reduceIte, decide_eq_true_iff]
    refine ⟨fun hsat ↦ hL_complete ψ hsat (lt_of_le_of_lt (R.length_le_numElems ψ) hlt),
      fun hmem ↦ hL_sat ψ hmem⟩
  · have hge_N₀ : N₀ ≤ (R.red ψ).numElems := Nat.le_of_not_lt hlt
    simp only [Function.comp_apply, hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_iff]
    set s := (R.red ψ).numElems
    have hs2 : 2 ≤ s := R.two_le_numElems ψ
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hD_pos : (0 : ℝ) < 10000 * (den : ℝ) * (s : ℝ) := by positivity
    obtain ⟨hlog_low, hlog_high⟩ := approxLogScaled_div_bounds hs2
    have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast hs2)
    have hK_pos : (0 : ℝ) < (R.K s : ℝ) := by exact_mod_cast (R.one_le_K s)
    obtain ⟨hest_lo, hest_hi⟩ := hest_bound (R.red ψ) (R.isCoverable ψ) hge_N₀
    constructor
    · intro hsat
      have hmin := R.sat_minCoverSize ψ hsat
      rw [hmin] at hest_hi
      have htheta_gt : R.c / 2 < (q : ℝ) * (24 / 25 : ℝ) := by nlinarith
      have h1 : (est (R.red ψ) : ℝ) ≤
          (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) * (R.K s : ℝ) := by
        have hstep1 : (R.c / 2) * Real.log (s : ℝ) ≤
            (q : ℝ) * ((24 / 25 : ℝ) * Real.log (s : ℝ)) := by nlinarith
        have hstep2 : (q : ℝ) * ((24 / 25 : ℝ) * Real.log (s : ℝ)) ≤
            (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_low (by linarith)
        have hstep3 := mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hK_pos.le
        exact hest_hi.trans hstep3
      rw [hq_eq] at h1
      have h2 : (10000 * (den : ℝ) * (s : ℝ)) * (est (R.red ψ) : ℝ) ≤
          (10000 * (den : ℝ) * (s : ℝ)) *
            (((num : ℝ) / (den : ℝ)) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
              (R.K s : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hD_pos.le
      have hrhs_simp :
          (10000 * (den : ℝ) * (s : ℝ)) *
            (((num : ℝ) / (den : ℝ)) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
              (R.K s : ℝ)) =
            (num : ℝ) * (approxLogScaled s : ℝ) * (R.K s : ℝ) := by
        have hden_ne : (den : ℝ) ≠ 0 := by positivity
        field_simp [hden_ne, ne_of_gt hs_pos]
      rw [hrhs_simp] at h2
      have hcast : (((10000 * den) * s * est (R.red ψ) : ℕ) : ℝ) ≤
          ((num * approxLogScaled s * R.K s : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    · intro hle_nat
      by_contra hunsat
      have hmin := R.unsat_minCoverSize ψ hunsat
      have hest_ge : R.c * Real.log (s : ℝ) * (R.K s : ℝ) ≤ (est (R.red ψ) : ℝ) :=
        hmin.trans hest_lo
      have hcast : (((10000 * den) * s * est (R.red ψ) : ℕ) : ℝ) ≤
          ((num * approxLogScaled s * R.K s : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      have hdiv : (est (R.red ψ) : ℝ) ≤
          (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) * (R.K s : ℝ) := by
        rw [hq_eq]
        have hrhs_simp :
            (10000 * (den : ℝ) * (s : ℝ)) *
              (((num : ℝ) / (den : ℝ)) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                (R.K s : ℝ)) =
              (num : ℝ) * (approxLogScaled s : ℝ) * (R.K s : ℝ) := by
          have hden_ne : (den : ℝ) ≠ 0 := by positivity
          field_simp [hden_ne, ne_of_gt hs_pos]
        have hmul : (10000 * (den : ℝ) * (s : ℝ)) * (est (R.red ψ) : ℝ) ≤
            (10000 * (den : ℝ) * (s : ℝ)) *
              (((num : ℝ) / (den : ℝ)) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) *
                (R.K s : ℝ)) := by
          rw [hrhs_simp]
          push_cast at hcast
          linarith
        exact le_of_mul_le_mul_left hmul hD_pos
      have htheta_lt : (q : ℝ) * (26 / 25 : ℝ) < R.c := by nlinarith
      have hupper : (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) * (R.K s : ℝ) <
          R.c * Real.log (s : ℝ) * (R.K s : ℝ) := by
        have hstep1 : (q : ℝ) * ((approxLogScaled s : ℝ) / (10000 * (s : ℝ))) ≤
            (q : ℝ) * ((26 / 25 : ℝ) * Real.log (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_high (by linarith)
        have hstep2 :
            (q : ℝ) * ((26 / 25 : ℝ) * Real.log (s : ℝ)) < R.c * Real.log (s : ℝ) := by
          nlinarith
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hstep1 hstep2) hK_pos
      linarith

end PaperLib.Computability

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-$D$ Conditional Entropy, Weakly and Jointly Typical Sets, and AEP Bounds

Base-$D$ conditional Shannon entropy for finite-alphabet joint probability mass functions, upper
and weakly $\delta$-typical sequence sets for i.i.d.\ product laws, cardinality upper bounds,
exponential asymptotic equipartition concentration, jointly $\delta$-typical pairs, and
conditional typical slice cardinality bounds, all proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.pmfCondEntropyBase`: base-$D$ conditional Shannon entropy
  $H_D(X \mid Y) = H_D(q) - H_D(q_Y)$ for a joint PMF `q : PMF (X × Y)`.
- `PaperLib.InformationTheory.upperTypicalSet`: upper $\delta$-typical sequence set
  $\{x \in X^n : 2^{-n(H_2(p) + \delta)} \le p^{\otimes n}(x)\}$.
- `PaperLib.InformationTheory.weakTypicalSet`: weakly $\delta$-typical sequence set
  $\{x \in X^n : 2^{-n(H_2(p) + \delta)} \le p^{\otimes n}(x) \le 2^{-n(H_2(p) - \delta)}\}$.
- `PaperLib.InformationTheory.jointTypicalSet`: jointly $\delta$-typical sequence pairs `(x, y)`
  whose paired sequence and marginals are weakly $\delta$-typical.
- `PaperLib.InformationTheory.condTypicalSlice`: conditional $\delta$-typical slice
  $\{x \in X^n : (x, y) \in A_\delta^{(n)}(q)\}$ above `y : Fin n → Y`.

## Main results

- `PaperLib.InformationTheory.pmfCondEntropyBase_eq_condEntropyReal_div_log`,
  `PaperLib.InformationTheory.pmfCondEntropyBase_nonneg`,
  `PaperLib.InformationTheory.pmfCondEntropyBase_le_fst`,
  `PaperLib.InformationTheory.pmfCondEntropyBase_pure`,
  `PaperLib.InformationTheory.pmfCondEntropyBase_channelJointPMF_const`,
  `PaperLib.InformationTheory.channelMutualInfo_eq_sub_pmfCondEntropyBase`,
  `PaperLib.InformationTheory.pmfCondEntropyBase_eq_zero_iff`: nonnegativity, conditioning bound,
  chain-rule channel mutual information identity, and deterministic characterization.
- `PaperLib.InformationTheory.card_upperTypicalSet_le`,
  `PaperLib.InformationTheory.card_weakTypicalSet_le`,
  `PaperLib.InformationTheory.exists_exp_bound_weakTypicalSet_compl`,
  `PaperLib.InformationTheory.tendsto_weakTypicalSet_compl_prob_zero`,
  `PaperLib.InformationTheory.tendsto_upperTypicalSet_compl_prob_zero`: cardinality bounds and
  exponential asymptotic equipartition concentration.
- `PaperLib.InformationTheory.card_condTypicalSlice_le`,
  `PaperLib.InformationTheory.tendsto_jointTypicalSet_compl_prob_zero`: conditional typical slice
  cardinality bound and joint AEP probability limit, plus concrete `Bool` evaluations.

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* Yixin Wang, Xiao Ma, *Coding Theorems for Repetition and Superposition Codes over Binary-Input
  Output-Symmetric Channels*, arXiv:2402.13603 (2024) (source licensed under CC BY 4.0).

## Tags

information theory, Shannon entropy, conditional entropy, typical set,
asymptotic equipartition property
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Base-$D$ conditional PMF entropy -/

section CondEntropyBase
variable {X Y : Type*}

/-- Base-$D$ conditional Shannon entropy $H_D(X \mid Y) = H_D(q) - H_D(q_Y)$ of a joint
probability mass function `q : PMF (X × Y)` on finite alphabets `X` and `Y`. -/
def pmfCondEntropyBase [Fintype X] [Fintype Y] (D : ℕ) (q : PMF (X × Y)) : ℝ :=
  pmfEntropyBase D q - pmfEntropyBase D (q.map Prod.snd)

/-- Definitional unfolding of `pmfCondEntropyBase`. -/
lemma pmfCondEntropyBase_def [Fintype X] [Fintype Y] (D : ℕ) (q : PMF (X × Y)) :
    pmfCondEntropyBase D q = pmfEntropyBase D q - pmfEntropyBase D (q.map Prod.snd) := by rfl

/-- Bridge expressing `pmfCondEntropyBase D q` as `condEntropyReal q.toMeasure / Real.log D`. -/
theorem pmfCondEntropyBase_eq_condEntropyReal_div_log [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : ℕ) (q : PMF (X × Y)) :
    pmfCondEntropyBase D q = condEntropyReal q.toMeasure / Real.log D := by
  have hsnd : q.toMeasure.snd = (q.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd q measurable_snd]
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal q.toMeasure
  rw [shannonEntropyReal_toMeasure, hsnd, shannonEntropyReal_toMeasure] at hchain
  rw [pmfCondEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← sub_div, hchain,
    add_sub_cancel_left]

/-- Base-$D$ conditional Shannon entropy is nonnegative for every `D : ℕ` and `q : PMF (X × Y)`. -/
theorem pmfCondEntropyBase_nonneg [Fintype X] [Fintype Y] (D : ℕ) (q : PMF (X × Y)) :
    0 ≤ pmfCondEntropyBase D q := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropyBase_eq_condEntropyReal_div_log]
  exact div_nonneg (condEntropyReal_nonneg q.toMeasure) (Real.log_natCast_nonneg D)

/-- Conditioning reduces base-$D$ Shannon entropy: `H_D(X \mid Y) ≤ H_D(X)`. -/
theorem pmfCondEntropyBase_le_fst [Fintype X] [Fintype Y] (D : ℕ) (q : PMF (X × Y)) :
    pmfCondEntropyBase D q ≤ pmfEntropyBase D (q.map Prod.fst) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hfst : q.toMeasure.fst = (q.map Prod.fst).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map Prod.fst q measurable_fst]
  have hsnd : q.toMeasure.snd = (q.map Prod.snd).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd q measurable_snd]
  have hmi := toReal_mutualInfo_eq q.toMeasure
  have hnn : 0 ≤ (mutualInfo q.toMeasure).toReal := ENNReal.toReal_nonneg
  rw [hfst, hsnd, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure] at hmi
  rw [pmfCondEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_natCast_nonneg D)

/-- Base-$D$ conditional Shannon entropy of a Dirac point mass `PMF.pure z` vanishes. -/
@[simp, grind =] theorem pmfCondEntropyBase_pure [Fintype X] [Fintype Y] (D : ℕ) (z : X × Y) :
    pmfCondEntropyBase D (PMF.pure z) = 0 := by
  rw [pmfCondEntropyBase_def, PMF.pure_map, pmfEntropyBase_pure, pmfEntropyBase_pure, sub_self]

/-- Conditional entropy of an independent product `channelJointPMF p (fun _ ↦ r)` recovers
`pmfEntropyBase D p`. -/
theorem pmfCondEntropyBase_channelJointPMF_const [Fintype X] [Fintype Y] (D : ℕ)
    (p : PMF X) (r : PMF Y) :
    pmfCondEntropyBase D (channelJointPMF p (fun _ ↦ r)) = pmfEntropyBase D p := by
  have hsnd : (channelJointPMF p (fun _ ↦ r)).map Prod.snd = r := by
    rw [map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]
  have hjoint := pmfShannonEntropyReal_channelJointPMF p (fun _ ↦ r)
  simp_rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul] at hjoint
  rw [pmfCondEntropyBase_def, hsnd, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
    hjoint, ← sub_div, add_sub_cancel_right]

/-- Base-$2$ channel mutual information decomposes as `H_2(X) - H_2(X \mid Y)`. -/
theorem channelMutualInfo_eq_sub_pmfCondEntropyBase [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo p W = pmfEntropyBase 2 p - pmfCondEntropyBase 2 (channelJointPMF p W) := by
  have hjoint := pmfShannonEntropyReal_channelJointPMF p W
  rw [pmfCondEntropyBase_def, map_snd_channelJointPMF, channelMutualInfo_def, pmfEntropyBase_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, hjoint]
  ring

/-- Deterministic characterization of vanishing base-$D$ conditional entropy for `2 ≤ D`:
`pmfCondEntropyBase D q = 0` iff `Y` functionally determines `X` on the support of `q`. -/
theorem pmfCondEntropyBase_eq_zero_iff [Fintype X] [Fintype Y] {D : ℕ} (hD : 2 ≤ D)
    (q : PMF (X × Y)) :
    pmfCondEntropyBase D q = 0 ↔
      ∀ (x₁ x₂ : X) (y : Y), q (x₁, y) ≠ 0 → q (x₂, y) ≠ 0 → x₁ = x₂ := by
  classical
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hlogD : Real.log (D : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < D))).ne'
  rw [pmfCondEntropyBase_eq_condEntropyReal_div_log, div_eq_zero_iff, or_iff_left hlogD,
    condEntropyReal_eq_zero_iff]
  have hsnd : ∀ y : Y, q.toMeasure.snd {y} = ∑ x : X, q (x, y) := fun y ↦ by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd q measurable_snd,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.map_snd_apply_fintype]
  have hsing : ∀ (x : X) (y : Y), q.toMeasure {(x, y)} = q (x, y) := fun x y ↦
    q.toMeasure_apply_singleton (x, y) (measurableSet_singleton (x, y))
  simp_rw [hsnd, hsing]
  refine ⟨fun h x₁ x₂ y hx₁ hx₂ ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h y fun h0 ↦ hx₁ ((Finset.sum_eq_zero_iff.mp h0) x₁ (Finset.mem_univ x₁))
    have hrest : ∑ x' ∈ Finset.univ.erase x, q (x', y) = 0 :=
      (ENNReal.add_right_inj (q.apply_ne_top (x, y))).mp (by
        rw [Finset.add_sum_erase Finset.univ (fun x' ↦ q (x', y)) (Finset.mem_univ x), hx,
          add_zero])
    have hzero : ∀ x' ≠ x, q (x', y) = 0 := fun x' hx' ↦
      (Finset.sum_eq_zero_iff.mp hrest) x' (Finset.mem_erase.mpr ⟨hx', Finset.mem_univ x'⟩)
    exact (not_ne_iff.mp fun h1 ↦ hx₁ (hzero x₁ h1)).trans
      (not_ne_iff.mp fun h2 ↦ hx₂ (hzero x₂ h2)).symm
  · obtain ⟨x, hx⟩ : ∃ x : X, q (x, y) ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hy (Finset.sum_eq_zero fun x _ ↦ hnone x)
    refine ⟨x, Eq.symm (Finset.sum_eq_single x (fun x' _ hx' ↦ ?_)
      (fun hx' ↦ (hx' (Finset.mem_univ x)).elim))⟩
    by_contra hq; exact hx' (h x' x y hq hx)

end CondEntropyBase

/-! ### 2. Upper and weakly $\delta$-typical sets and exponential AEP concentration -/

section WeakTypicalSet
variable {X : Type*}

/-- Upper $\delta$-typical set $\{x \in X^n : p^{\otimes n}(x) \ge 2^{-n(H_2(p) + \delta)}\}$
under the i.i.d.\ product distribution `PMF.pi (fun _ : Fin n ↦ p)`. -/
def upperTypicalSet [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) : Set (Fin n → X) :=
  {x | (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal}

/-- Definitional unfolding of `upperTypicalSet`. -/
lemma upperTypicalSet_def [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) :
    upperTypicalSet n p δ = {x | (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal} := by rfl

/-- Membership characterization of `upperTypicalSet`. -/
@[simp, grind =] theorem mem_upperTypicalSet_iff [Fintype X] {n : ℕ} {p : PMF X} {δ : ℝ}
    {x : Fin n → X} : x ∈ upperTypicalSet n p δ ↔
      (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal := by rw [upperTypicalSet_def]; rfl

/-- Weakly $\delta$-typical set
$\{x \in X^n : 2^{-n(H_2(p) + \delta)} \le p^{\otimes n}(x) \le 2^{-n(H_2(p) - \delta)}\}$
under the i.i.d.\ product distribution `PMF.pi (fun _ : Fin n ↦ p)`. -/
def weakTypicalSet [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) : Set (Fin n → X) :=
  {x | (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p - δ))}

/-- Definitional unfolding of `weakTypicalSet`. -/
lemma weakTypicalSet_def [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) :
    weakTypicalSet n p δ = {x |
      (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p - δ))} := by rfl

/-- Membership characterization of `weakTypicalSet`. -/
@[grind =] theorem mem_weakTypicalSet_iff [Fintype X] {n : ℕ} {p : PMF X} {δ : ℝ}
    {x : Fin n → X} : x ∈ weakTypicalSet n p δ ↔
      (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p + δ)) ≤ (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p - δ)) := by rw [weakTypicalSet_def]; rfl

/-- Every weakly $\delta$-typical sequence belongs to `upperTypicalSet n p δ`. -/
theorem weakTypicalSet_subset_upperTypicalSet [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) :
    weakTypicalSet n p δ ⊆ upperTypicalSet n p δ := fun _ hx ↦ (mem_weakTypicalSet_iff.mp hx).1

/-- Upper probability bound for membership in `weakTypicalSet n p δ`. -/
theorem toReal_pi_le_of_mem_weakTypicalSet [Fintype X] {n : ℕ} {p : PMF X} {δ : ℝ}
    {x : Fin n → X} (hx : x ∈ weakTypicalSet n p δ) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (pmfEntropyBase 2 p - δ)) :=
  (mem_weakTypicalSet_iff.mp hx).2

/-- Monotonicity of `upperTypicalSet n p δ` in the tolerance `δ`. -/
theorem upperTypicalSet_mono [Fintype X] (n : ℕ) (p : PMF X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    upperTypicalSet n p δ₁ ⊆ upperTypicalSet n p δ₂ := fun _ hx ↦
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans
    (mem_upperTypicalSet_iff.mp hx)

/-- Monotonicity of `weakTypicalSet n p δ` in the tolerance `δ`. -/
theorem weakTypicalSet_mono [Fintype X] (n : ℕ) (p : PMF X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    weakTypicalSet n p δ₁ ⊆ weakTypicalSet n p δ₂ := fun _ hx ↦ by
  rw [mem_weakTypicalSet_iff] at hx ⊢
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans hx.1,
    hx.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))⟩

/-- Any sequence in `upperTypicalSet n p δ` has strictly positive product probability. -/
theorem toReal_pi_pos_of_mem_upperTypicalSet [Fintype X] {n : ℕ} {p : PMF X} {δ : ℝ}
    {x : Fin n → X} (hx : x ∈ upperTypicalSet n p δ) :
    0 < (PMF.pi (fun _ : Fin n ↦ p) x).toReal :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (mem_upperTypicalSet_iff.mp hx)

/-- Every coordinate of a sequence in `upperTypicalSet n p δ` lies in the support of `p`. -/
theorem apply_ne_zero_of_mem_upperTypicalSet [Fintype X] {n : ℕ} {p : PMF X} {δ : ℝ}
    {x : Fin n → X} (hx : x ∈ upperTypicalSet n p δ) : ∀ i : Fin n, p (x i) ≠ 0 := by
  have hpos := toReal_pi_pos_of_mem_upperTypicalSet hx
  have hne : PMF.pi (fun _ : Fin n ↦ p) x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  rw [PMF.pi_apply] at hne
  exact fun i hi ↦ hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)

private lemma card_set_le_rpow_of_bounds {α : Type*} [Fintype α] (S : Set α) (w : α → ℝ)
    {a b : ℝ} (hw : ∀ x ∈ S, (2 : ℝ) ^ a ≤ w x) (hsum : ∑ x : α, w x ≤ (2 : ℝ) ^ b)
    (hwnn : ∀ x : α, 0 ≤ w x) : (Nat.card S : ℝ) ≤ (2 : ℝ) ^ (b - a) := by
  classical
  let F : Finset α := Finset.univ.filter (· ∈ S)
  have hcoe : (F : Set α) = S := by ext x; simp [F]
  have hcard : Nat.card S = F.card := by rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hlow : (F.card : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
    calc (F.card : ℝ) * (2 : ℝ) ^ a = ∑ _ ∈ F, (2 : ℝ) ^ a := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, w x := Finset.sum_le_sum fun x hx ↦ hw x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : α, w x := Finset.sum_le_univ_sum_of_nonneg hwnn
      _ ≤ (2 : ℝ) ^ b := hsum
  rw [hcard, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) a)).mpr hlow

/-- Cardinality upper bound on `upperTypicalSet`:
`|A_upper(n, p, δ)| ≤ 2^{n (H_2(p) + δ)}`. -/
theorem card_upperTypicalSet_le [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) :
    (Nat.card (upperTypicalSet n p δ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (pmfEntropyBase 2 p + δ)) := by
  have hle := card_set_le_rpow_of_bounds (upperTypicalSet n p δ)
    (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) (fun _ hx ↦ mem_upperTypicalSet_iff.mp hx)
    (by rw [Real.rpow_zero]; exact (PMF.pi (fun _ : Fin n ↦ p)).sum_toReal_eq_one.le)
    (fun _ ↦ ENNReal.toReal_nonneg)
  simpa only [zero_sub, neg_mul, neg_neg] using hle

/-- Cardinality upper bound on `weakTypicalSet`:
`|A_δ^(n)(p)| ≤ 2^{n (H_2(p) + δ)}`. -/
theorem card_weakTypicalSet_le [Fintype X] (n : ℕ) (p : PMF X) (δ : ℝ) :
    (Nat.card (weakTypicalSet n p δ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (pmfEntropyBase 2 p + δ)) :=
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (Set.inclusion (weakTypicalSet_subset_upperTypicalSet n p δ))
    (Set.inclusion_injective (weakTypicalSet_subset_upperTypicalSet n p δ)))).trans
    (card_upperTypicalSet_le n p δ)

private lemma sum_toReal_mul_exp_le [Fintype X] (p : PMF X) {f : X → ℝ}
    (hf_mean : ∑ a : X, (p a).toReal * f a = 0) {M : ℝ} (hM : ∀ a : X, |f a| ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (htM : t * M ≤ 1) :
    ∑ a : X, (p a).toReal * Real.exp (t * f a) ≤ Real.exp (t ^ 2 * M ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p.support_nonempty.some)
  have hterm : ∀ a : X, (p a).toReal * Real.exp (t * f a) ≤
      (p a).toReal * (1 + t ^ 2 * M ^ 2) + t * ((p a).toReal * f a) := fun a ↦ by
    have habs : |t * f a| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0]; exact (mul_le_mul_of_nonneg_left (hM a) ht0).trans htM
    have hbd := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have hsq : (t * f a) ^ 2 ≤ t ^ 2 * M ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hM a)) (sq_nonneg t)
    have hmul : (p a).toReal * Real.exp (t * f a) ≤
        (p a).toReal * (1 + t * f a + t ^ 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    linarith
  calc ∑ a : X, (p a).toReal * Real.exp (t * f a)
      ≤ ∑ a : X, ((p a).toReal * (1 + t ^ 2 * M ^ 2) + t * ((p a).toReal * f a)) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = 1 + t ^ 2 * M ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_toReal_eq_one,
          hf_mean, one_mul, mul_zero, add_zero]
    _ ≤ Real.exp (t ^ 2 * M ^ 2) := by simpa [add_comm] using Real.add_one_le_exp (t ^ 2 * M ^ 2)

private lemma sum_pi_tail_le_exp [Fintype X] (p : PMF X) {f : X → ℝ}
    (hf_mean : ∑ a : X, (p a).toReal * f a = 0) {M : ℝ} (hM : ∀ a : X, |f a| ≤ M)
    {t δ : ℝ} (ht0 : 0 < t) (htM : t * M ≤ 1) (n : ℕ) (S : Finset (Fin n → X))
    (hS : ∀ x ∈ S, (n : ℝ) * δ < ∑ i : Fin n, f (x i)) :
    ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      Real.exp (-(t * δ - t ^ 2 * M ^ 2) * (n : ℝ)) := by
  have hmgf := sum_toReal_mul_exp_le p hf_mean hM ht0.le htM
  have hpow : (∑ a : X, (p a).toReal * Real.exp (t * f a)) ^ n = ∑ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal * Real.exp (∑ i : Fin n, t * f (x i)) := by
    rw [Fintype.sum_pow]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.pi_apply, ENNReal.toReal_prod, Real.exp_sum, Finset.prod_mul_distrib]
  have hmarkov : Real.exp (t * ((n : ℝ) * δ)) * ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      Real.exp ((n : ℝ) * (t ^ 2 * M ^ 2)) :=
    calc Real.exp (t * ((n : ℝ) * δ)) * ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        = ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal * Real.exp (t * ((n : ℝ) * δ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ p) x).toReal *
            Real.exp (∑ i : Fin n, t * f (x i)) :=
          (Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [← Finset.mul_sum]; nlinarith [hS x hx]))
            ENNReal.toReal_nonneg).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      _ = (∑ a : X, (p a).toReal * Real.exp (t * f a)) ^ n := hpow.symm
      _ ≤ (Real.exp (t ^ 2 * M ^ 2)) ^ n :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hmgf n
      _ = Real.exp ((n : ℝ) * (t ^ 2 * M ^ 2)) := by rw [← Real.exp_natCast_mul]
  calc ∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ p) x).toReal
      ≤ Real.exp ((n : ℝ) * (t ^ 2 * M ^ 2)) / Real.exp (t * ((n : ℝ) * δ)) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    _ = Real.exp (-(t * δ - t ^ 2 * M ^ 2) * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring

/-- **Exponential AEP concentration bound**: for any `p : PMF X` and `δ > 0`, the non-typical
probability mass decays exponentially in block length `n`. -/
theorem exists_exp_bound_weakTypicalSet_compl [Fintype X] (p : PMF X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > (0 : ℝ), ∀ n : ℕ,
      (∑ x : Fin n → X, (weakTypicalSet n p δ)ᶜ.indicator
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
  classical
  let Z : X → ℝ := fun a ↦
    if p a = 0 then 0 else -Real.logb 2 (p a).toReal - pmfEntropyBase 2 p
  have hmean : ∑ a : X, (p a).toReal * Z a = 0 := by
    have hterm : ∀ a : X, (p a).toReal * Z a =
        Real.negMulLog (p a).toReal / Real.log 2 - (p a).toReal * pmfEntropyBase 2 p := fun a ↦ by
      dsimp only [Z]; by_cases ha : p a = 0
      · simp [ha]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, Real.logb, Real.negMulLog_def]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      p.sum_toReal_eq_one, one_mul, pmfEntropyBase_def, Nat.cast_ofNat, sub_self]
  let M : ℝ := 1 + ∑ a : X, |Z a|
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hZM : ∀ a : X, |Z a| ≤ M := fun a ↦
    (Finset.single_le_sum (f := fun b ↦ |Z b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  let t : ℝ := min (1 / M) (δ / (2 * M ^ 2))
  have ht_pos : 0 < t := lt_min (div_pos zero_lt_one hM_pos) (div_pos hδ (by positivity))
  have htM : t * M ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le).trans_eq
    (one_div_mul_cancel hM_pos.ne')
  let c : ℝ := t * δ - t ^ 2 * M ^ 2
  have hc_pos : 0 < c := by
    have hquad : t * M ^ 2 ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg M)).trans_eq
        (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (sq_pos_of_pos hM_pos).ne'])
    have hsub : δ / 2 ≤ δ - t * M ^ 2 := by linarith
    exact lt_of_lt_of_le (mul_pos ht_pos (half_pos hδ))
      ((mul_le_mul_of_nonneg_left hsub ht_pos.le).trans_eq (by dsimp [c]; ring))
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  let S_pos := Finset.univ.filter fun x : Fin n → X ↦ (n : ℝ) * δ < ∑ i : Fin n, Z (x i)
  let S_neg := Finset.univ.filter fun x : Fin n → X ↦ (n : ℝ) * δ < ∑ i : Fin n, (-Z (x i))
  have hsub : ∀ x : Fin n → X, x ∉ weakTypicalSet n p δ → PMF.pi (fun _ : Fin n ↦ p) x ≠ 0 →
      x ∈ S_pos ∨ x ∈ S_neg := fun x hx hpi ↦ by
    have hcoord : ∀ i : Fin n, p (x i) ≠ 0 := fun i hi ↦ by
      apply hpi; rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hsumZ : ∑ i : Fin n, Z (x i) =
        -Real.logb 2 (PMF.pi (fun _ : Fin n ↦ p) x).toReal - (n : ℝ) * pmfEntropyBase 2 p := by
      have hlog_pi : Real.logb 2 (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
          ∑ i : Fin n, Real.logb 2 (p (x i)).toReal := by
        rw [PMF.pi_apply, ENNReal.toReal_prod, Real.logb,
          Real.log_prod fun i _ ↦ (ENNReal.toReal_pos (hcoord i) (p.apply_ne_top (x i))).ne',
          Finset.sum_div]; rfl
      have hterm : ∀ i : Fin n, Z (x i) = -Real.logb 2 (p (x i)).toReal - pmfEntropyBase 2 p :=
        fun i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hcoord i)
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [Finset.sum_neg_distrib, ← hlog_pi]
    have hpi_pos := ENNReal.toReal_pos hpi ((PMF.pi (fun _ : Fin n ↦ p)).apply_ne_top x)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    rw [mem_weakTypicalSet_iff, not_and_or] at hx
    rcases hx with hlow | hhi
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
      have hlog_lt := Real.log_lt_log hpi_pos (lt_of_not_ge hlow)
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
      have : Real.logb 2 (PMF.pi (fun _ : Fin n ↦ p) x).toReal <
          -(n : ℝ) * (pmfEntropyBase 2 p + δ) := (div_lt_iff₀ hlog2_pos).mpr hlog_lt
      linarith
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
      have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) (lt_of_not_ge hhi)
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_lt
      have : -(n : ℝ) * (pmfEntropyBase 2 p - δ) <
          Real.logb 2 (PMF.pi (fun _ : Fin n ↦ p) x).toReal := (lt_div_iff₀ hlog2_pos).mpr hlog_lt
      rw [Finset.sum_neg_distrib, hsumZ]; linarith
  let w : (Fin n → X) → ℝ := fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal
  have hsum_le : (∑ x : Fin n → X, (weakTypicalSet n p δ)ᶜ.indicator w x) ≤
      (∑ x ∈ S_pos, w x) + (∑ x ∈ S_neg, w x) := by
    have hpt : ∀ x, (weakTypicalSet n p δ)ᶜ.indicator w x ≤
        (if x ∈ S_pos then w x else 0) + (if x ∈ S_neg then w x else 0) := fun x ↦ by
      by_cases hx : x ∈ weakTypicalSet n p δ
      · simp only [Set.mem_compl_iff, hx, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem]; positivity
      · rw [Set.indicator_of_mem hx]
        by_cases hpi : PMF.pi (fun _ : Fin n ↦ p) x = 0
        · have h0 : w x = 0 := (congrArg ENNReal.toReal hpi).trans ENNReal.toReal_zero
          rw [h0]; positivity
        · rcases hsub x hx hpi with hp | hn
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
            exact le_add_of_nonneg_right (by split_ifs <;> positivity)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
            exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    calc ∑ x, (weakTypicalSet n p δ)ᶜ.indicator w x
        ≤ ∑ x, ((if x ∈ S_pos then w x else 0) + (if x ∈ S_neg then w x else 0)) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (∑ x ∈ S_pos, w x) + (∑ x ∈ S_neg, w x) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
  have hpos_b := sum_pi_tail_le_exp p hmean hZM ht_pos htM n S_pos
    fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hneg_mean : ∑ a : X, (p a).toReal * (-Z a) = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero]
  have hneg_b := sum_pi_tail_le_exp p hneg_mean (fun a ↦ by simpa [abs_neg] using hZM a)
    ht_pos htM n S_neg fun x hx ↦ (Finset.mem_filter.mp hx).2
  linarith

/-- **Asymptotic equipartition property (weak typicality)**: for any `δ > 0`, the probability of the
complement of `weakTypicalSet n p δ` tends to `0` as `n → ∞`. -/
theorem tendsto_weakTypicalSet_compl_prob_zero [Fintype X] (p : PMF X) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ x : Fin n → X, (weakTypicalSet n p δ)ᶜ.indicator
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x)
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_exp_bound_weakTypicalSet_compl p hδ
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul 2
  exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _) hbound hlim

/-- For any `δ > 0`, the probability of the complement of `upperTypicalSet n p δ` tends to `0`
as `n → ∞`. -/
theorem tendsto_upperTypicalSet_compl_prob_zero [Fintype X] (p : PMF X) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ x : Fin n → X, (upperTypicalSet n p δ)ᶜ.indicator
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ p) x).toReal) x)
      Filter.atTop (nhds 0) :=
  squeeze_zero
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)
    (fun n ↦ Finset.sum_le_sum fun x _ ↦ Set.indicator_le_indicator_of_subset
      (Set.compl_subset_compl.mpr (weakTypicalSet_subset_upperTypicalSet n p δ))
      (fun _ ↦ ENNReal.toReal_nonneg) x)
    (tendsto_weakTypicalSet_compl_prob_zero p hδ)

end WeakTypicalSet

/-! ### 3. Jointly $\delta$-typical sets and conditional typical slice bounds -/

section JointTypicalSet
variable {X Y : Type*}

/-- Jointly $\delta$-typical set of length-`n` pairs `(x, y)` whose paired sequence and both
coordinate marginals belong to the respective weakly $\delta$-typical sets. -/
def jointTypicalSet [Fintype X] [Fintype Y] (n : ℕ) (q : PMF (X × Y)) (δ : ℝ) :
    Set ((Fin n → X) × (Fin n → Y)) :=
  {z | (fun i ↦ (z.1 i, z.2 i)) ∈ weakTypicalSet n q δ ∧
    z.1 ∈ weakTypicalSet n (q.map Prod.fst) δ ∧ z.2 ∈ weakTypicalSet n (q.map Prod.snd) δ}

/-- Definitional unfolding of `jointTypicalSet`. -/
lemma jointTypicalSet_def [Fintype X] [Fintype Y] (n : ℕ) (q : PMF (X × Y)) (δ : ℝ) :
    jointTypicalSet n q δ = {z | (fun i ↦ (z.1 i, z.2 i)) ∈ weakTypicalSet n q δ ∧
      z.1 ∈ weakTypicalSet n (q.map Prod.fst) δ ∧
      z.2 ∈ weakTypicalSet n (q.map Prod.snd) δ} := by rfl

/-- Membership characterization of `jointTypicalSet`. -/
@[grind =] theorem mem_jointTypicalSet_iff [Fintype X] [Fintype Y] {n : ℕ}
    {q : PMF (X × Y)} {δ : ℝ} {z : (Fin n → X) × (Fin n → Y)} :
    z ∈ jointTypicalSet n q δ ↔ (fun i ↦ (z.1 i, z.2 i)) ∈ weakTypicalSet n q δ ∧
      z.1 ∈ weakTypicalSet n (q.map Prod.fst) δ ∧
      z.2 ∈ weakTypicalSet n (q.map Prod.snd) δ := by rw [jointTypicalSet_def]; rfl

/-- The zipped sequence `(z.1 i, z.2 i)` of a jointly typical pair is jointly weakly typical. -/
theorem pair_mem_weakTypicalSet_of_mem_jointTypicalSet [Fintype X] [Fintype Y] {n : ℕ}
    {q : PMF (X × Y)} {δ : ℝ} {z : (Fin n → X) × (Fin n → Y)}
    (hz : z ∈ jointTypicalSet n q δ) :
    (fun i ↦ (z.1 i, z.2 i)) ∈ weakTypicalSet n q δ :=
  (mem_jointTypicalSet_iff.mp hz).1

/-- The first coordinate of a jointly typical pair is marginally weakly typical. -/
theorem fst_mem_weakTypicalSet_of_mem_jointTypicalSet [Fintype X] [Fintype Y] {n : ℕ}
    {q : PMF (X × Y)} {δ : ℝ} {z : (Fin n → X) × (Fin n → Y)}
    (hz : z ∈ jointTypicalSet n q δ) :
    z.1 ∈ weakTypicalSet n (q.map Prod.fst) δ :=
  (mem_jointTypicalSet_iff.mp hz).2.1

/-- The second coordinate of a jointly typical pair is marginally weakly typical. -/
theorem snd_mem_weakTypicalSet_of_mem_jointTypicalSet [Fintype X] [Fintype Y] {n : ℕ}
    {q : PMF (X × Y)} {δ : ℝ} {z : (Fin n → X) × (Fin n → Y)}
    (hz : z ∈ jointTypicalSet n q δ) :
    z.2 ∈ weakTypicalSet n (q.map Prod.snd) δ :=
  (mem_jointTypicalSet_iff.mp hz).2.2

/-- Conditional $\delta$-typical slice $\{x \in X^n : (x, y) \in A_\delta^{(n)}(q)\}$ above a
given `y : Fin n → Y`. -/
def condTypicalSlice [Fintype X] [Fintype Y] (n : ℕ) (q : PMF (X × Y)) (δ : ℝ)
    (y : Fin n → Y) : Set (Fin n → X) := {x | (x, y) ∈ jointTypicalSet n q δ}

/-- Definitional unfolding of `condTypicalSlice`. -/
lemma condTypicalSlice_def [Fintype X] [Fintype Y] (n : ℕ) (q : PMF (X × Y)) (δ : ℝ)
    (y : Fin n → Y) :
    condTypicalSlice n q δ y = {x | (x, y) ∈ jointTypicalSet n q δ} := by rfl

/-- Membership characterization of `condTypicalSlice`. -/
@[simp, grind =] theorem mem_condTypicalSlice_iff [Fintype X] [Fintype Y] {n : ℕ}
    {q : PMF (X × Y)} {δ : ℝ} {y : Fin n → Y} {x : Fin n → X} :
    x ∈ condTypicalSlice n q δ y ↔ (x, y) ∈ jointTypicalSet n q δ := by
  rw [condTypicalSlice_def]; rfl

private lemma sum_toReal_pi_fst [Fintype Y] (n : ℕ) (q : PMF (X × Y)) (x : Fin n → X) :
    (∑ y : Fin n → Y, (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ q.map Prod.fst) x).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : Y) ↦ (q (x i, a)).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ q.apply_ne_top _]

private lemma sum_toReal_pi_snd [Fintype X] (n : ℕ) (q : PMF (X × Y)) (y : Fin n → Y) :
    (∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (x i, y i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) y).toReal := by
  simp_rw [PMF.pi_apply, ENNReal.toReal_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (a : X) ↦ (q (a, y i)).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ q.apply_ne_top _]

/-- **Conditional typical slice cardinality upper bound**:
`|A_\delta^{(n)}(X \mid y)| \le 2^{n (H_2(X \mid Y) + 2\delta)}` for every `y : Fin n → Y`. -/
theorem card_condTypicalSlice_le [Fintype X] [Fintype Y] (n : ℕ) (q : PMF (X × Y))
    (δ : ℝ) (y : Fin n → Y) :
    (Nat.card (condTypicalSlice n q δ y) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (pmfCondEntropyBase 2 q + 2 * δ)) := by
  by_cases hne : (condTypicalSlice n q δ y).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hy_up := (mem_weakTypicalSet_iff.mp
      (mem_jointTypicalSet_iff.mp (mem_condTypicalSlice_iff.mp hx₀)).2.2).2
    have hle := card_set_le_rpow_of_bounds (condTypicalSlice n q δ y)
      (fun x ↦ (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (x i, y i))).toReal)
      (fun x hx ↦ (mem_weakTypicalSet_iff.mp
        (mem_jointTypicalSet_iff.mp (mem_condTypicalSlice_iff.mp hx)).1).1)
      ((sum_toReal_pi_snd n q y).trans_le hy_up) (fun _ ↦ ENNReal.toReal_nonneg)
    refine hle.trans_eq ?_; rw [pmfCondEntropyBase_def]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.card_coe_set_eq, Set.ncard_empty, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos (by norm_num) _).le

/-- **Joint AEP probability limit**: for any `δ > 0`, the probability of the complement of
`jointTypicalSet n q δ` tends to `0` as `n → ∞`. -/
theorem tendsto_jointTypicalSet_compl_prob_zero [Fintype X] [Fintype Y]
    (q : PMF (X × Y)) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ z : (Fin n → X) × (Fin n → Y), (jointTypicalSet n q δ)ᶜ.indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal) z)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ,
      (∑ z : (Fin n → X) × (Fin n → Y), (jointTypicalSet n q δ)ᶜ.indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal) z) ≤
      (∑ u : Fin n → X × Y, (weakTypicalSet n q δ)ᶜ.indicator
        (fun u ↦ (PMF.pi (fun _ : Fin n ↦ q) u).toReal) u) +
      (∑ x : Fin n → X, (weakTypicalSet n (q.map Prod.fst) δ)ᶜ.indicator
        (fun x ↦ (PMF.pi (fun _ : Fin n ↦ q.map Prod.fst) x).toReal) x) +
      (∑ y : Fin n → Y, (weakTypicalSet n (q.map Prod.snd) δ)ᶜ.indicator
        (fun y ↦ (PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) y).toReal) y) := fun n ↦ by
    let e : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) :=
      { toFun := fun z i ↦ (z.1 i, z.2 i), invFun := fun u ↦ (fun i ↦ (u i).1, fun i ↦ (u i).2),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    let w : (Fin n → X) × (Fin n → Y) → ℝ := fun z ↦ (PMF.pi (fun _ : Fin n ↦ q) (e z)).toReal
    have hpt : ∀ z, (jointTypicalSet n q δ)ᶜ.indicator w z ≤
        (weakTypicalSet n q δ)ᶜ.indicator (fun u ↦ (PMF.pi (fun _ : Fin n ↦ q) u).toReal) (e z) +
        (weakTypicalSet n (q.map Prod.fst) δ)ᶜ.indicator (fun _ ↦ w z) z.1 +
        (weakTypicalSet n (q.map Prod.snd) δ)ᶜ.indicator (fun _ ↦ w z) z.2 := fun z ↦ by
      have h1 := Set.indicator_nonneg (s := (weakTypicalSet n q δ)ᶜ)
        (f := fun u ↦ (PMF.pi (fun _ : Fin n ↦ q) u).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (e z)
      have h2 := Set.indicator_nonneg (s := (weakTypicalSet n (q.map Prod.fst) δ)ᶜ)
        (f := fun _ ↦ w z) (fun _ _ ↦ ENNReal.toReal_nonneg) z.1
      have h3 := Set.indicator_nonneg (s := (weakTypicalSet n (q.map Prod.snd) δ)ᶜ)
        (f := fun _ ↦ w z) (fun _ _ ↦ ENNReal.toReal_nonneg) z.2
      by_cases hz : z ∈ jointTypicalSet n q δ
      · simp only [Set.mem_compl_iff, hz, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem]; linarith
      · rw [Set.indicator_of_mem hz, mem_jointTypicalSet_iff, not_and_or, not_and_or] at *
        rcases hz with h0 | hfst | hsnd
        · rw [Set.indicator_of_mem (h0 : e z ∈ _)]; change w z ≤ _; linarith
        · rw [Set.indicator_of_mem (hfst : z.1 ∈ _)]; linarith
        · rw [Set.indicator_of_mem (hsnd : z.2 ∈ _)]; linarith
    have hsum1 : ∑ z, (weakTypicalSet n q δ)ᶜ.indicator
          (fun u ↦ (PMF.pi (fun _ : Fin n ↦ q) u).toReal) (e z) = _ := e.sum_comp _
    have hsum2 : ∑ z, (weakTypicalSet n (q.map Prod.fst) δ)ᶜ.indicator (fun _ ↦ w z) z.1 =
        ∑ x : Fin n → X, (weakTypicalSet n (q.map Prod.fst) δ)ᶜ.indicator
          (fun x ↦ (PMF.pi (fun _ : Fin n ↦ q.map Prod.fst) x).toReal) x := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ weakTypicalSet n (q.map Prod.fst) δ
      · simp [hx]
      · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
        exact sum_toReal_pi_fst n q x
    have hsum3 : ∑ z, (weakTypicalSet n (q.map Prod.snd) δ)ᶜ.indicator (fun _ ↦ w z) z.2 =
        ∑ y : Fin n → Y, (weakTypicalSet n (q.map Prod.snd) δ)ᶜ.indicator
          (fun y ↦ (PMF.pi (fun _ : Fin n ↦ q.map Prod.snd) y).toReal) y := by
      rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ weakTypicalSet n (q.map Prod.snd) δ
      · simp [hy]
      · simp only [Set.mem_compl_iff, hy, not_false_eq_true, Set.indicator_of_mem]
        exact sum_toReal_pi_snd n q y
    exact (Finset.sum_le_sum fun z _ ↦ hpt z).trans_eq
      (by simp only [Finset.sum_add_distrib]; rw [hsum1, hsum2, hsum3])
  have hlim := ((tendsto_weakTypicalSet_compl_prob_zero q hδ).add
    (tendsto_weakTypicalSet_compl_prob_zero (q.map Prod.fst) hδ)).add
    (tendsto_weakTypicalSet_compl_prob_zero (q.map Prod.snd) hδ)
  rw [add_zero, add_zero] at hlim
  exact squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _) hbound hlim

end JointTypicalSet

/-! ### 4. Concrete non-vacuity and slice-collapse witnesses on `Bool` -/

section Witnesses

private lemma pmfEntropyBase_uniformFintype_bool :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBase_def, Fintype.sum_bool, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  simp only [show (2⁻¹ : ℝ≥0∞).toReal = 2⁻¹ by norm_num, Real.negMulLog_def, Real.log_inv]
  field_simp [hlog2]; ring

private lemma prod_const_two_inv_eq_rpow (n : ℕ) :
    ∏ _ : Fin n, (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Finset.prod_const, Finset.card_fin, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- For the uniform distribution on `Bool` and any `δ ≥ 0`, every binary `n`-tuple is weakly
$\delta$-typical: `weakTypicalSet n (PMF.uniformFintype Bool) δ = Set.univ`. -/
theorem weakTypicalSet_uniformFintype_bool_eq_univ (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    weakTypicalSet n (PMF.uniformFintype Bool) δ = Set.univ := by
  ext x
  simp only [mem_weakTypicalSet_iff, Set.mem_univ, iff_true, pmfEntropyBase_uniformFintype_bool]
  have hprob : (PMF.pi (fun _ : Fin n ↦ PMF.uniformFintype Bool) x).toReal =
      (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      show (2⁻¹ : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by norm_num]
    exact prod_const_two_inv_eq_rpow n
  rw [hprob]
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)⟩

/-- For the uniform input across the noiseless identity channel on `Bool`, conditional entropy
vanishes and every conditional typical slice collapses to a singleton `{y}` when `0 ≤ δ`. -/
theorem condTypicalSlice_channelJointPMF_pure_uniformBool (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (y : Fin n → Bool) :
    let q := channelJointPMF (PMF.uniformFintype Bool) PMF.pure
    pmfCondEntropyBase 2 q = 0 ∧
      condTypicalSlice n q δ y = {y} ∧ Nat.card (condTypicalSlice n q δ y) = 1 := by
  intro q
  have hcond0 : pmfCondEntropyBase 2 q = 0 := by
    refine (pmfCondEntropyBase_eq_zero_iff (by norm_num) q).mpr fun x₁ x₂ b hx₁ hx₂ ↦ ?_
    rw [channelJointPMF_apply, mul_ne_zero_iff] at hx₁ hx₂
    have hb₁ : x₁ = b := by by_contra h; exact hx₁.2 (by simp [PMF.pure_apply, Ne.symm h])
    have hb₂ : x₂ = b := by by_contra h; exact hx₂.2 (by simp [PMF.pure_apply, Ne.symm h])
    exact hb₁.trans hb₂.symm
  have hfst : q.map Prod.fst = PMF.uniformFintype Bool := map_fst_channelJointPMF _ _
  have hsnd : q.map Prod.snd = PMF.uniformFintype Bool := by
    rw [map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_pure]
  have hq_ent : pmfEntropyBase 2 q = 1 := by
    have h := hcond0; rw [pmfCondEntropyBase_def, hsnd, pmfEntropyBase_uniformFintype_bool] at h
    linarith
  have hslice : condTypicalSlice n q δ y = {y} := by
    ext x; rw [mem_condTypicalSlice_iff, mem_jointTypicalSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hjoint, _, _⟩ ↦ funext fun i ↦ ?_, ?_⟩
    · have hi := apply_ne_zero_of_mem_upperTypicalSet
        (weakTypicalSet_subset_upperTypicalSet n q δ hjoint) i
      rw [channelJointPMF_apply, mul_ne_zero_iff] at hi
      by_contra hne; exact hi.2 (by simp [PMF.pure_apply, Ne.symm hne])
    · rintro rfl
      refine ⟨?_, by rw [hfst, weakTypicalSet_uniformFintype_bool_eq_univ n hδ]; trivial,
        by rw [hsnd, weakTypicalSet_uniformFintype_bool_eq_univ n hδ]; trivial⟩
      rw [mem_weakTypicalSet_iff, hq_ent]
      have hprob : (PMF.pi (fun _ : Fin n ↦ q) (fun i ↦ (x i, x i))).toReal =
          (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [PMF.pi_apply, ENNReal.toReal_prod]
        have hterm : ∀ i : Fin n, (q (x i, x i)).toReal = (2 : ℝ)⁻¹ := fun i ↦ by
          rw [channelJointPMF_apply, PMF.pure_apply_self, mul_one, PMF.uniformFintype_apply,
            Fintype.card_bool]; norm_num
        simp_rw [hterm]; exact prod_const_two_inv_eq_rpow n
      rw [hprob]
      exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith),
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)⟩
  refine ⟨hcond0, hslice, by rw [hslice]; simp⟩

/-- Positive conditional entropy witness: independent uniform `Bool` factors have
`pmfCondEntropyBase 2 = 1`. -/
theorem pmfCondEntropyBase_channelJointPMF_uniformBool_const :
    pmfCondEntropyBase 2
      (channelJointPMF (PMF.uniformFintype Bool) (fun _ ↦ PMF.uniformFintype Bool)) = 1 := by
  rw [pmfCondEntropyBase_channelJointPMF_const, pmfEntropyBase_uniformFintype_bool]

end Witnesses

end PaperLib.InformationTheory

end

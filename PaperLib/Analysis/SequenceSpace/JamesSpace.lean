/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Analysis.Fredholm.Prod

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Pow

/-!
# Quasi-Reflexive James Spaces `JamesSpace 𝕜 p`

This module constructs the quasi-reflexive James Banach space `JamesSpace 𝕜 p` (`1 < p`) over a
real or complex scalar field `[RCLike 𝕜]` using James's circular $p$-variation norm, proves its
Banach space structure, infinite dimensionality, canonical monotone Schauder basis, isometric
right shift, left shift, hyperplane isomorphism `JamesSpace 𝕜 p ≃L[𝕜] JamesSpace 𝕜 p × 𝕜`, and
existence of Fredholm endomorphisms of every integer index `k : ℤ`.

## Main declarations

* `SequenceSpace.JamesSpace.varENorm`, `SequenceSpace.JamesSpace`: the circular $p$-variation
  extended norm on scalar sequences and the Banach space of null sequences with finite
  $p$-variation norm (`1 < p`).
* `SequenceSpace.JamesSpace.basisVec`, `SequenceSpace.JamesSpace.coordCLM`,
  `SequenceSpace.JamesSpace.schauderBasis`, `SequenceSpace.JamesSpace.not_finiteDimensional`:
  canonical unit basis, coordinate functionals, monotone Schauder basis, and infinite
  dimensionality.
* `SequenceSpace.JamesSpace.rightShift`, `SequenceSpace.JamesSpace.leftShift`,
  `SequenceSpace.JamesSpace.prodEquiv`, `SequenceSpace.JamesSpace.exists_isFredholm_index_eq`:
  isometric right shift, left shift, hyperplane equivalence `J_p ≃L[𝕜] J_p × 𝕜`, and Fredholm
  operators of every integer index.

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal

namespace SequenceSpace

/-! ### Section 1: Circular $p$-variation extended norm -/

namespace JamesSpace

section ENorm

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- Next vertex along the `(k + 1)`-cycle `0 → 1 → ⋯ → k → 0`. -/
def cycleNext {k : ℕ} (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.val < k then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else 0

/-- Next index along the `(k + 1)`-cycle when `i.1 < k`. -/
lemma cycleNext_of_lt {k : ℕ} {i : Fin (k + 1)} (hi : i.val < k) :
    cycleNext i = ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := dite_eq_left hi

/-- The last index `Fin.last k` wraps to `0` under `cycleNext`. -/
@[simp]
lemma cycleNext_last (k : ℕ) : cycleNext (Fin.last k) = 0 :=
  dite_eq_right (lt_irrefl k)

/-- Splitting a `(k + 1)`-cycle sum into adjacent steps and the wrap-around term. -/
lemma sum_cycleNext_eq {M : Type*} [AddCommMonoid M] {k : ℕ}
    (g : Fin (k + 1) → Fin (k + 1) → M) :
    ∑ i : Fin (k + 1), g (cycleNext i) i =
      (∑ j : Fin k, g j.succ j.castSucc) + g 0 (Fin.last k) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : cycleNext j.castSucc = j.succ := by
      simp only [cycleNext, Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl
    rw [hc]
  · rw [cycleNext_last]

/-- The circular $p$-variation term for a finite strictly increasing index tuple
`m : Fin (k + 1) ↪o ℕ` on a sequence `x : ℕ → 𝕜`, normalized by `(1 / 2) ^ (1 / p)` so that
unit basis vectors have norm `1`. -/
def tupleENorm (p : ℝ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) (x : ℕ → 𝕜) : ℝ≥0∞ :=
  ((1 / 2 : ℝ≥0∞) *
    ((∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p) +
      ‖x (m (Fin.last k)) - x (m 0)‖ₑ ^ p)) ^ (1 / p)

/-- Cycle-indexed presentation of `tupleENorm`. -/
lemma tupleENorm_eq_cycleNext (p : ℝ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) (x : ℕ → 𝕜) :
    tupleENorm p m x =
      ((1 / 2 : ℝ≥0∞) * ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ₑ ^ p) ^ (1 / p) := by
  rw [tupleENorm, sum_cycleNext_eq (fun a b ↦ ‖x (m a) - x (m b)‖ₑ ^ p),
    ← neg_sub (x (m (Fin.last k))) (x (m 0)), eNorm_neg]

/-- The circular $p$-variation extended norm on `ℕ → 𝕜`. -/
def varENorm (p : ℝ) (x : ℕ → 𝕜) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ m : Fin (k + 1) ↪o ℕ, tupleENorm p m x

/-- Definitional formula for the circular $p$-variation extended norm `varENorm`. -/
theorem varENorm_def (p : ℝ) (x : ℕ → 𝕜) :
    varENorm p x = ⨆ k : ℕ, ⨆ m : Fin (k + 1) ↪o ℕ, tupleENorm p m x := (rfl)

/-- Every tuple variation `tupleENorm p m x` is bounded by `varENorm p x`. -/
lemma tupleENorm_le_varENorm (p : ℝ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) (x : ℕ → 𝕜) :
    tupleENorm p m x ≤ varENorm p x :=
  le_iSup_of_le k (le_iSup_of_le m le_rfl)

/-- Upper-bound characterization for `varENorm p x`. -/
lemma varENorm_le_iff {p : ℝ} {x : ℕ → 𝕜} {C : ℝ≥0∞} :
    varENorm p x ≤ C ↔ ∀ (k : ℕ) (m : Fin (k + 1) ↪o ℕ), tupleENorm p m x ≤ C := by
  simp only [varENorm, iSup_le_iff]

@[simp]
private lemma tupleENorm_zero {p : ℝ} (hp : 0 < p) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    tupleENorm p m (0 : ℕ → 𝕜) = 0 := by simp [tupleENorm, hp]

/-- The circular $p$-variation of the zero sequence is `0`. -/
@[simp]
theorem varENorm_zero {p : ℝ} (hp : 0 < p) : varENorm p (0 : ℕ → 𝕜) = 0 := by
  simp [varENorm, tupleENorm_zero hp]

private lemma tupleENorm_neg (p : ℝ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) (x : ℕ → 𝕜) :
    tupleENorm p m (-x) = tupleENorm p m x := by
  simp only [tupleENorm, Pi.neg_apply]
  have hsub (a b : 𝕜) : ‖-a - -b‖ₑ = ‖a - b‖ₑ := by rw [neg_sub_neg, ← neg_sub, eNorm_neg]
  simp_rw [hsub]

/-- Negation invariance of `varENorm`. -/
@[simp]
theorem varENorm_neg (p : ℝ) (x : ℕ → 𝕜) : varENorm p (-x) = varENorm p x := by
  simp [varENorm, tupleENorm_neg]

end ENorm

section ENormNormed

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma half_mul_two_ennreal : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma tendsto_finset_sum_ennreal {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    {l : Filter α} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tupleENorm_smul {p : ℝ} (hp : 0 < p) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) (c : 𝕜)
    (x : ℕ → 𝕜) :
    tupleENorm p m (c • x) = ‖c‖ₑ * tupleENorm p m x := by
  simp only [tupleENorm_eq_cycleNext, Pi.smul_apply, smul_eq_mul]
  have hterm (a b : 𝕜) : ‖c * a - c * b‖ₑ ^ p = ‖c‖ₑ ^ p * ‖a - b‖ₑ ^ p := by
    rw [← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp).le, one_div,
    ENNReal.rpow_rpow_inv hp.ne']

/-- Positive homogeneity of `varENorm`. -/
@[simp]
theorem varENorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (x : ℕ → 𝕜) :
    varENorm p (c • x) = ‖c‖ₑ * varENorm p x := by
  simp only [varENorm, tupleENorm_smul hp, ENNReal.mul_iSup]

private lemma tupleENorm_add_le {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (m : Fin (k + 1) ↪o ℕ)
    (x y : ℕ → 𝕜) :
    tupleENorm p m (x + y) ≤ tupleENorm p m x + tupleENorm p m y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  let f : Fin (k + 1) → ℝ≥0∞ := fun i ↦ ‖x (m (cycleNext i)) - x (m i)‖ₑ
  let g : Fin (k + 1) → ℝ≥0∞ := fun i ↦ ‖y (m (cycleNext i)) - y (m i)‖ₑ
  rw [tupleENorm_eq_cycleNext, tupleENorm_eq_cycleNext, tupleENorm_eq_cycleNext]
  calc ((1 / 2 : ℝ≥0∞) * ∑ i, ‖(x + y) (m (cycleNext i)) - (x + y) (m i)‖ₑ ^ p) ^ (1 / p)
      ≤ ((1 / 2 : ℝ≥0∞) * ∑ i, (f i + g i) ^ p) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _) hp1
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        calc ‖(x + y) (m (cycleNext i)) - (x + y) (m i)‖ₑ
            = ‖(x (m (cycleNext i)) - x (m i)) + (y (m (cycleNext i)) - y (m i))‖ₑ := by
              congr 1; simp only [Pi.add_apply]; ring
          _ ≤ f i + g i := eNorm_add_le _ _
    _ ≤ ((1 / 2 : ℝ≥0∞) * ∑ i, f i ^ p) ^ (1 / p) + ((1 / 2 : ℝ≥0∞) * ∑ i, g i ^ p) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp1]
        rw [← mul_add]
        exact mul_le_mul_right (ENNReal.Lp_add_le Finset.univ f g hp) _

/-- Subadditivity (triangle inequality) of `varENorm` for `1 ≤ p`. -/
theorem varENorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : ℕ → 𝕜) :
    varENorm p (x + y) ≤ varENorm p x + varENorm p y :=
  varENorm_le_iff.2 fun _ m ↦ (tupleENorm_add_le hp m x y).trans
    (add_le_add (tupleENorm_le_varENorm p m x) (tupleENorm_le_varENorm p m y))

/-- Order embedding `Fin 2 ↪o ℕ` from a strict inequality `a < b`. -/
def pairOrderEmb {a b : ℕ} (hab : a < b) : Fin 2 ↪o ℕ where
  toFun := ![a, b]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j
    · simp
    · change a ≤ b ↔ 0 ≤ 1; simp [hab.le]
    · change b ≤ a ↔ 1 ≤ 0; simp [not_le.mpr hab]
    · simp

private lemma tupleENorm_pairOrderEmb {p : ℝ} (hp : 0 < p) {a b : ℕ} (hab : a < b) (x : ℕ → 𝕜) :
    tupleENorm p (pairOrderEmb hab) x = ‖x b - x a‖ₑ := by
  have h1 : ‖x a - x b‖ₑ = ‖x b - x a‖ₑ := by rw [← neg_sub, eNorm_neg]
  rw [tupleENorm, Fin.sum_univ_one]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
  change ((1 / 2 : ℝ≥0∞) * (‖x b - x a‖ₑ ^ p + ‖x b - x a‖ₑ ^ p)) ^ (1 / p) = _
  rw [← two_mul, ← mul_assoc, half_mul_two_ennreal, one_mul, one_div, ENNReal.rpow_rpow_inv hp.ne']

/-- Difference of any two coordinates is bounded by the $p$-variation norm. -/
theorem enorm_sub_le_varENorm {p : ℝ} (hp : 0 < p) (x : ℕ → 𝕜) (a b : ℕ) :
    ‖x a - x b‖ₑ ≤ varENorm p x := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [← neg_sub, eNorm_neg, ← tupleENorm_pairOrderEmb hp hab x]
    exact tupleENorm_le_varENorm p (pairOrderEmb hab) x
  · simp
  · rw [← tupleENorm_pairOrderEmb hp hba x]
    exact tupleENorm_le_varENorm p (pairOrderEmb hba) x

/-- For a null sequence `x : ℕ → 𝕜`, every coordinate `‖x n‖ₑ` is bounded by `varENorm p x`. -/
theorem enorm_coord_le_varENorm {p : ℝ} (hp : 0 < p) {x : ℕ → 𝕜}
    (hx : Tendsto x atTop (𝓝 0)) (n : ℕ) : ‖x n‖ₑ ≤ varENorm p x := by
  have ht : Tendsto (fun k ↦ x n - x k) atTop (𝓝 (x n)) := by
    simpa using (tendsto_const_nhds (x := x n)).sub hx
  exact le_of_tendsto ht.eNorm (Eventually.of_forall fun k ↦ enorm_sub_le_varENorm hp x n k)

private lemma varENorm_indicator_Ico_le_one {p : ℝ} (hp : 0 < p) (a b : ℕ) :
    varENorm p (fun n ↦ if a ≤ n ∧ n < b then (1 : 𝕜) else 0) ≤ 1 := by
  let f : ℕ → 𝕜 := fun n ↦ if a ≤ n ∧ n < b then 1 else 0
  refine varENorm_le_iff.2 fun k m ↦ ?_
  rw [tupleENorm_eq_cycleNext]
  by_cases hex : ∃ i : Fin (k + 1), a ≤ m i ∧ m i < b
  · let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ a ≤ m i ∧ m i < b
    have hSne : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let u := S.min' hSne
    let v := S.max' hSne
    have hu_in : a ≤ m u ∧ m u < b := (Finset.mem_filter.1 (S.min'_mem hSne)).2
    have hv_in : a ≤ m v ∧ m v < b := (Finset.mem_filter.1 (S.max'_mem hSne)).2
    have hmem_iff (i : Fin (k + 1)) : (a ≤ m i ∧ m i < b) ↔ u ≤ i ∧ i ≤ v :=
      ⟨fun hi ↦ ⟨S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
        S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩,
       fun ⟨h1, h2⟩ ↦ ⟨hu_in.1.trans (m.monotone h1), (m.monotone h2).trans_lt hv_in.2⟩⟩
    let prevu : Fin (k + 1) := if hu0 : u.val = 0 then Fin.last k else ⟨u.val - 1, by omega⟩
    have hzero : ∀ i ∈ Finset.univ, i ∉ ({prevu, v} : Finset (Fin (k + 1))) →
        ‖f (m (cycleNext i)) - f (m i)‖ₑ ^ p = 0 := by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hsame : (a ≤ m (cycleNext i) ∧ m (cycleNext i) < b) ↔ (a ≤ m i ∧ m i < b) := by
        rw [hmem_iff, hmem_iff]
        by_cases hik : i.val < k
        · have hcn : (cycleNext i).val = i.val + 1 := by simp [cycleNext, hik]
          have hne_prevu : i.val + 1 ≠ u.val := fun h ↦ hi.1 (Fin.ext (by
            simp only [prevu, show ¬u.val = 0 by omega, ↓reduceDIte]; omega))
          have hne_v : i.val ≠ v.val := fun h ↦ hi.2 (Fin.ext h)
          simp only [Fin.le_def, hcn]; omega
        · have hiL : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hiL
          have hcn : cycleNext (Fin.last k) = 0 := by simp [cycleNext]
          rw [hcn]
          have hu0 : u.val ≠ 0 := fun h ↦ hi.1 (by simp [prevu, h])
          have hvL : v.val ≠ k := fun h ↦ hi.2 (Fin.ext h.symm)
          have hvk : v.val < k := lt_of_le_of_ne (Fin.is_le v) hvL
          have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
          simp only [Fin.le_def, Fin.val_zero, Fin.val_last]; omega
      by_cases h1 : a ≤ m i ∧ m i < b
      · simp [f, h1, hsame.2 h1, ENNReal.zero_rpow_of_pos hp]
      · simp [f, h1, mt hsame.1 h1, ENNReal.zero_rpow_of_pos hp]
    have hterm (i : Fin (k + 1)) : ‖f (m (cycleNext i)) - f (m i)‖ₑ ^ p ≤ 1 := by
      by_cases h1 : a ≤ m (cycleNext i) ∧ m (cycleNext i) < b <;>
        by_cases h2 : a ≤ m i ∧ m i < b <;>
        simp [f, h1, h2, ENNReal.zero_rpow_of_pos hp, ENNReal.one_rpow]
    have hsum : ∑ i : Fin (k + 1), ‖f (m (cycleNext i)) - f (m i)‖ₑ ^ p ≤ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ {prevu, v}) hzero]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ hterm i).trans
        (by simpa using (Nat.cast_le.2 Finset.card_le_two :
          (({prevu, v} : Finset (Fin (k + 1))).card : ℝ≥0∞) ≤ 2))
    calc ((1 / 2 : ℝ≥0∞) * ∑ i, ‖f (m (cycleNext i)) - f (m i)‖ₑ ^ p) ^ (1 / p)
        ≤ ((1 / 2 : ℝ≥0∞) * 2) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul_right hsum _) (one_div_pos.2 hp).le
      _ = 1 := by rw [half_mul_two_ennreal, ENNReal.one_rpow]
  · push Not at hex
    have h0 (i : Fin (k + 1)) : f (m i) = 0 := by
      simp only [f]
      rw [ite_eq_right_iff]
      intro ⟨h1, h2⟩
      exact (not_le_of_gt h2 (hex i h1)).elim
    have hsum0 : ∑ i : Fin (k + 1), ‖f (m (cycleNext i)) - f (m i)‖ₑ ^ p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [h0, h0, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
    rw [hsum0, mul_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)]
    exact zero_le

/-- A standard unit vector `Pi.single n 1` has `varENorm` equal to `1`. -/
@[simp]
theorem varENorm_single {p : ℝ} (hp : 0 < p) (n : ℕ) :
    varENorm p (Pi.single n (1 : 𝕜)) = 1 := by
  have heq : (Pi.single n (1 : 𝕜) : ℕ → 𝕜) = fun k ↦ if n ≤ k ∧ k < n + 1 then 1 else 0 := by
    ext k; by_cases hk : k = n; · simp [hk]
    · simp [hk]; omega
  refine le_antisymm (heq ▸ varENorm_indicator_Ico_le_one hp n (n + 1)) ?_
  have h0 : Tendsto (Pi.single n (1 : 𝕜) : ℕ → 𝕜) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by simp [show k ≠ n by omega]
  simpa using enorm_coord_le_varENorm hp h0 n

private lemma varENorm_indicator_range_le_one {p : ℝ} (hp : 0 < p) (n : ℕ) :
    varENorm p (fun k ↦ if k < n then (1 : 𝕜) else 0) ≤ 1 := by
  simpa using varENorm_indicator_Ico_le_one (𝕜 := 𝕜) hp 0 n

/-- Appending a tail index `M > m (Fin.last k)` to `m : Fin (k + 1) ↪o ℕ`. -/
def snocOrderEmb {k : ℕ} (m : Fin (k + 1) ↪o ℕ) {M : ℕ} (hM : m (Fin.last k) < M) :
    Fin (k + 2) ↪o ℕ where
  toFun i := if _ : i.val ≤ k then m ⟨i.val, by omega⟩ else M
  inj' i j hij := by
    change (if _ : i.val ≤ k then m ⟨i.val, _⟩ else M) =
      (if _ : j.val ≤ k then m ⟨j.val, _⟩ else M) at hij
    split_ifs at hij with hi hj
    · have h1 := congrArg Fin.val (m.injective hij); ext; simpa using h1
    · exact absurd hij ((m.monotone (Fin.le_last _)).trans_lt hM).ne
    · exact absurd hij ((m.monotone (Fin.le_last _)).trans_lt hM).ne'
    · ext; omega
  map_rel_iff' {i j} := by
    change (if _ : i.val ≤ k then m ⟨i.val, _⟩ else M) ≤
      (if _ : j.val ≤ k then m ⟨j.val, _⟩ else M) ↔ i ≤ j
    split_ifs with hi hj
    · simp only [Fin.le_def]; exact m.map_rel_iff
    · exact ⟨fun _ ↦ Fin.le_def.2 (by omega), fun _ ↦ (m.monotone (Fin.le_last _)).trans hM.le⟩
    · exact ⟨fun h ↦ absurd h (not_le.2 ((m.monotone (Fin.le_last _)).trans_lt hM)),
        fun h ↦ absurd (Fin.le_def.1 h) (by omega)⟩
    · exact ⟨fun _ ↦ Fin.le_def.2 (by omega), fun _ ↦ le_rfl⟩

private lemma tupleENorm_snocOrderEmb_eq (p : ℝ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) {M : ℕ}
    (hM : m (Fin.last k) < M) (x : ℕ → 𝕜) :
    tupleENorm p (snocOrderEmb m hM) x =
      ((1 / 2 : ℝ≥0∞) *
        ((∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p) +
          ‖x M - x (m (Fin.last k))‖ₑ ^ p + ‖x M - x (m 0)‖ₑ ^ p)) ^ (1 / p) := by
  let m' := snocOrderEmb m hM
  have hcast (i : Fin (k + 1)) : m' i.castSucc = m i := by
    change (if _ : i.val ≤ k then m ⟨i.val, _⟩ else M) = m i
    split_ifs with hc <;> [congr 1; omega]
  have hlast : m' (Fin.last (k + 1)) = M := by
    change (if _ : k + 1 ≤ k then m _ else M) = M
    split_ifs with hc <;> [omega; rfl]
  rw [tupleENorm]; congr 1; congr 1
  rw [Fin.sum_univ_castSucc, add_assoc]
  have hsum : ∑ j : Fin k, ‖x (m' j.castSucc.succ) - x (m' j.castSucc.castSucc)‖ₑ ^ p =
      ∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc, hcast j.succ, hcast j.castSucc]
  rw [hsum, Fin.succ_last, hlast, hcast (Fin.last k),
    show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, hcast 0, add_assoc]

private lemma snoc_limit_le_varENorm {p : ℝ} {x : ℕ → 𝕜} (hx : Tendsto x atTop (𝓝 0))
    {k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    ((1 / 2 : ℝ≥0∞) *
      ((∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p) +
        ‖x (m (Fin.last k))‖ₑ ^ p + ‖x (m 0)‖ₑ ^ p)) ^ (1 / p) ≤ varENorm p x := by
  have ht (a : ℕ) : Tendsto (fun M ↦ ‖x M - x a‖ₑ ^ p) atTop (𝓝 (‖x a‖ₑ ^ p)) := by
    have hs : Tendsto (fun M ↦ x M - x a) atTop (𝓝 (-x a)) := by
      simpa using hx.sub tendsto_const_nhds
    exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp (by simpa using hs.eNorm)
  have hmul : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ≥0∞) *
      ((∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p) +
        ‖x M - x (m (Fin.last k))‖ₑ ^ p + ‖x M - x (m 0)‖ₑ ^ p))
      atTop (𝓝 ((1 / 2 : ℝ≥0∞) *
        ((∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ₑ ^ p) +
          ‖x (m (Fin.last k))‖ₑ ^ p + ‖x (m 0)‖ₑ ^ p))) :=
    ENNReal.Tendsto.const_mul
      ((tendsto_const_nhds.add (ht (m (Fin.last k)))).add (ht (m 0))) (Or.inr (by norm_num))
  refine le_of_tendsto (((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _).comp hmul) ?_
  filter_upwards [eventually_gt_atTop (m (Fin.last k))] with M hM
  simpa only [Function.comp_apply, ← tupleENorm_snocOrderEmb_eq p m hM x] using
    tupleENorm_le_varENorm p (snocOrderEmb m hM) x

/-- Restricting a null sequence to `n < N` does not increase `varENorm`. -/
lemma varENorm_restrict_range_le {p : ℝ} (hp : 0 < p) {x : ℕ → 𝕜}
    (hx : Tendsto x atTop (𝓝 0)) (N : ℕ) :
    varENorm p (fun n ↦ if n < N then x n else 0) ≤ varENorm p x := by
  let y : ℕ → 𝕜 := fun n ↦ if n < N then x n else 0
  refine varENorm_le_iff.2 fun k m ↦ ?_
  by_cases hlt : ∀ i : Fin (k + 1), m i < N
  · have heq : tupleENorm p m y = tupleENorm p m x := by
      rw [tupleENorm, tupleENorm]; congr 2; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [y, hlt j.succ, hlt j.castSucc]
      · simp [y, hlt (Fin.last k), hlt 0]
    exact heq.le.trans (tupleENorm_le_varENorm p m x)
  · push Not at hlt
    by_cases hge : N ≤ m 0
    · have hy0 (i : Fin (k + 1)) : y (m i) = 0 := by
        simp [y, not_lt.2 (hge.trans (m.monotone (Fin.zero_le i)))]
      rw [show tupleENorm p m y = 0 by simp [tupleENorm, hy0, hp]]; exact bot_le
    · have h0lt : m 0 < N := Nat.lt_of_not_le hge
      let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ m i < N
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0lt⟩⟩
      let r := S.max' hSne
      have hr : m r < N := (Finset.mem_filter.1 (S.max'_mem hSne)).2
      have hr_not_last : r < Fin.last k := (Fin.le_last r).lt_of_ne fun h ↦ by
        obtain ⟨i, hi⟩ := hlt
        exact hi.not_gt ((m.monotone (h ▸ Fin.le_last i)).trans_lt hr)
      have hr_lt_k : r.val < k := Fin.lt_def.1 hr_not_last
      have hsucc : N ≤ m ⟨r.val + 1, by omega⟩ := by
        by_contra hcon
        exact Nat.not_succ_le_self r.val (Fin.le_def.1 (S.le_max' _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_not_le hcon⟩)))
      have hy_ge {i : Fin (k + 1)} (hi : r < i) : y (m i) = 0 := by
        have hmi : N ≤ m i := hsucc.trans (m.monotone (Fin.le_def.2 (by
          have := Fin.lt_def.1 hi; simp; omega)))
        simp [y, not_lt.2 hmi]
      let m_pref : Fin (r.val + 1) ↪o ℕ :=
        { toFun := fun i ↦ m ⟨i.val, by omega⟩
          inj' := fun a b hab ↦ by
            have h1 := congrArg Fin.val (m.injective hab); ext; simpa using h1
          map_rel_iff' := fun {a b} ↦ by
            change m ⟨a.val, _⟩ ≤ m ⟨b.val, _⟩ ↔ a ≤ b; simp only [m.map_rel_iff, Fin.le_def] }
      refine (le_of_eq ?_).trans (snoc_limit_le_varENorm hx m_pref)
      rw [tupleENorm]; congr 1; congr 1
      let j₀ : Fin k := ⟨r.val, hr_lt_k⟩
      have hsum_part : ∑ j : Fin k, ‖y (m j.succ) - y (m j.castSucc)‖ₑ ^ p =
          (∑ j : Fin r.val, ‖x (m_pref j.succ) - x (m_pref j.castSucc)‖ₑ ^ p) + ‖x (m r)‖ₑ ^ p := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.val < r.val)]
        congr 1
        · refine (Finset.sum_bij (fun (j : Fin r.val) _ ↦ (⟨j.val, by omega⟩ : Fin k))
            (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
            (fun a b _ _ h ↦ by have h1 := congrArg Fin.val h; ext; simpa using h1)
            (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
            fun j _ ↦ ?_).symm
          have hm1 : m ⟨j.val, by omega⟩ < N :=
            (m.monotone (Fin.le_def.2 (le_of_lt j.isLt))).trans_lt hr
          have hm2 : m ⟨j.val + 1, by omega⟩ < N :=
            (m.monotone (Fin.le_def.2 (Nat.succ_le_of_lt j.isLt))).trans_lt hr
          have hs1 : m_pref j.castSucc = m ⟨j.val, by omega⟩ := rfl
          have hs2 : m_pref j.succ = m ⟨j.val + 1, by omega⟩ := rfl
          have ht1 : m (⟨j.val, by omega⟩ : Fin k).castSucc = m ⟨j.val, by omega⟩ := rfl
          have ht2 : m (⟨j.val, by omega⟩ : Fin k).succ = m ⟨j.val + 1, by omega⟩ := rfl
          rw [hs1, hs2, ht1, ht2]
          simp [y, hm1, hm2]
        · rw [Finset.sum_eq_single j₀]
          · rw [hy_ge (Fin.lt_def.2 (by simp [j₀])), show j₀.castSucc = r from Fin.ext rfl]
            simp [y, hr, zero_sub, eNorm_neg]
          · intro j hj hne
            have : j.val ≠ r.val := fun heq ↦ hne (Fin.ext heq)
            have := (Finset.mem_filter.1 hj).2
            rw [hy_ge (Fin.lt_def.2 (by simp; omega)), hy_ge (Fin.lt_def.2 (by simp; omega))]
            simp [hp]
          · intro hnot; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [j₀]⟩) hnot
      have hwrap : ‖y (m (Fin.last k)) - y (m 0)‖ₑ ^ p = ‖x (m 0)‖ₑ ^ p := by
        rw [hy_ge hr_not_last]; simp [y, h0lt, zero_sub, eNorm_neg]
      rw [hsum_part, hwrap, show m_pref (Fin.last r.val) = m r from congrArg m (Fin.ext rfl),
        show m_pref 0 = m 0 from congrArg m (Fin.ext rfl), add_assoc]

/-- Right shift on raw sequences `ℕ → 𝕜`: `(shiftRightSeq x) 0 = 0`,
`(shiftRightSeq x) (n + 1) = x n`. -/
def shiftRightSeq (x : ℕ → 𝕜) : ℕ → 𝕜
  | 0 => 0
  | n + 1 => x n

@[simp] private lemma shiftRightSeq_zero (x : ℕ → 𝕜) : shiftRightSeq x 0 = 0 := (rfl)

@[simp] private lemma shiftRightSeq_succ (x : ℕ → 𝕜) (n : ℕ) :
    shiftRightSeq x (n + 1) = x n := (rfl)

/-- Right shift preserves `varENorm` on null sequences. -/
theorem varENorm_shiftRightSeq {p : ℝ} (hp : 0 < p) {x : ℕ → 𝕜}
    (hx : Tendsto x atTop (𝓝 0)) : varENorm p (shiftRightSeq x) = varENorm p x := by
  refine le_antisymm ?_ ?_
  · refine varENorm_le_iff.2 fun k m ↦ ?_
    by_cases h0 : 0 < m 0
    · let m' : Fin (k + 1) ↪o ℕ :=
        { toFun := fun i ↦ m i - 1
          inj' := fun i j hij ↦ m.injective (by
            have := h0.trans_le (m.monotone (Fin.zero_le i))
            have := h0.trans_le (m.monotone (Fin.zero_le j))
            change m i - 1 = m j - 1 at hij; omega)
          map_rel_iff' := fun {i j} ↦ by
            have := h0.trans_le (m.monotone (Fin.zero_le i))
            have := h0.trans_le (m.monotone (Fin.zero_le j))
            change m i - 1 ≤ m j - 1 ↔ i ≤ j
            exact ⟨fun h ↦ m.map_rel_iff.1 (by omega),
              fun h ↦ by have := m.map_rel_iff.2 h; omega⟩ }
      have hval (i : Fin (k + 1)) : shiftRightSeq x (m i) = x (m' i) := by
        obtain ⟨n, hn⟩ :=
          Nat.exists_eq_succ_of_ne_zero (h0.trans_le (m.monotone (Fin.zero_le i))).ne'
        change shiftRightSeq x (m i) = x (m i - 1); rw [hn]; rfl
      exact (by simp only [tupleENorm, hval] :
        tupleENorm p m (shiftRightSeq x) = tupleENorm p m' x).le.trans
        (tupleENorm_le_varENorm p m' x)
    · have hm0 : m 0 = 0 := Nat.eq_zero_of_not_pos h0
      rcases eq_or_ne k 0 with rfl | hk
      · rw [show tupleENorm p m (shiftRightSeq x) = 0 by simp [tupleENorm, Fin.eq_zero, hp]]
        exact bot_le
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        let m' : Fin (k' + 1) ↪o ℕ :=
          { toFun := fun i ↦ m i.succ - 1
            inj' := fun i j hij ↦ Fin.succ_injective _ (m.injective (by
              have := hm0 ▸ m.lt_iff_lt.2 (Fin.succ_pos i)
              have := hm0 ▸ m.lt_iff_lt.2 (Fin.succ_pos j)
              change m i.succ - 1 = m j.succ - 1 at hij; omega))
            map_rel_iff' := fun {i j} ↦ by
              have := hm0 ▸ m.lt_iff_lt.2 (Fin.succ_pos i)
              have := hm0 ▸ m.lt_iff_lt.2 (Fin.succ_pos j)
              change m i.succ - 1 ≤ m j.succ - 1 ↔ i ≤ j
              exact ⟨fun h ↦ Fin.succ_le_succ_iff.1 (m.map_rel_iff.1 (by omega)),
                fun h ↦ by have := m.map_rel_iff.2 (Fin.succ_le_succ_iff.2 h); omega⟩ }
        have hval_succ (i : Fin (k' + 1)) : shiftRightSeq x (m i.succ) = x (m' i) := by
          obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hm0 ▸ m.lt_iff_lt.2 (Fin.succ_pos i)).ne'
          change shiftRightSeq x (m i.succ) = x (m i.succ - 1); rw [hn]; rfl
        refine (le_of_eq ?_).trans (snoc_limit_le_varENorm hx m')
        rw [tupleENorm, Fin.sum_univ_succ]; congr 1; congr 1
        have h0_term : ‖shiftRightSeq x (m (0 : Fin (k' + 1)).succ) -
            shiftRightSeq x (m (0 : Fin (k' + 1)).castSucc)‖ₑ ^ p = ‖x (m' 0)‖ₑ ^ p := by
          rw [Fin.castSucc_zero, hm0, shiftRightSeq_zero, sub_zero, hval_succ]
        have htail : ∑ j : Fin k', ‖shiftRightSeq x (m j.succ.succ) -
            shiftRightSeq x (m j.succ.castSucc)‖ₑ ^ p =
            ∑ j : Fin k', ‖x (m' j.succ) - x (m' j.castSucc)‖ₑ ^ p :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hval_succ j.succ, Fin.castSucc_succ, hval_succ j.castSucc]
        have hwrap : ‖shiftRightSeq x (m (Fin.last (k' + 1))) - shiftRightSeq x (m 0)‖ₑ ^ p =
            ‖x (m' (Fin.last k'))‖ₑ ^ p := by
          rw [hm0, shiftRightSeq_zero, sub_zero, ← Fin.succ_last, hval_succ]
        rw [h0_term, htail, hwrap]; ring
  · refine varENorm_le_iff.2 fun k m ↦ ?_
    let m' : Fin (k + 1) ↪o ℕ :=
      { toFun := fun i ↦ m i + 1
        inj' := fun i j hij ↦ m.injective (Nat.succ_injective hij)
        map_rel_iff' := fun {i j} ↦ by change m i + 1 ≤ m j + 1 ↔ i ≤ j; simp }
    exact (by simp only [tupleENorm]; rfl :
      tupleENorm p m x = tupleENorm p m' (shiftRightSeq x)).le.trans
      (tupleENorm_le_varENorm p m' (shiftRightSeq x))

end ENormNormed

end JamesSpace

/-! ### Section 2: The Banach space `JamesSpace 𝕜 p` -/

/-- The quasi-reflexive **James Banach space** `JamesSpace 𝕜 p` (`1 < p`) over `[RCLike 𝕜]`,
consisting of null scalar sequences `x : ℕ → 𝕜` with finite circular $p$-variation norm
`JamesSpace.varENorm p x < ⊤`. -/
structure JamesSpace (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 < p)] where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Null sequence condition `x n → 0`. -/
  tendsto_zero : Tendsto toFun atTop (𝓝 0)
  /-- Finite circular $p$-variation extended norm. -/
  varENorm_lt_top : JamesSpace.varENorm p toFun < ⊤

namespace JamesSpace

section BanachSpace

variable {𝕜 : Type*} {p : ℝ} [RCLike 𝕜] [Fact (1 < p)]

private lemma one_lt_p : (1 : ℝ) < p := Fact.out

private lemma p_pos : (0 : ℝ) < p := lt_trans zero_lt_one one_lt_p

/-- Function coercion viewing `x : JamesSpace 𝕜 p` as a sequence `ℕ → 𝕜`. -/
instance : FunLike (JamesSpace 𝕜 p) ℕ 𝕜 where
  coe := JamesSpace.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coordinatewise extensionality for `JamesSpace 𝕜 p`. -/
@[ext] theorem ext {x y : JamesSpace 𝕜 p} (h : ∀ n, x n = y n) : x = y := DFunLike.ext x y h

/-- Coordinate evaluation of a bundled `JamesSpace 𝕜 p` element. -/
@[simp]
theorem coe_mk (f : ℕ → 𝕜) (hf0 : Tendsto f atTop (𝓝 0)) (hf : varENorm p f < ⊤) :
    ⇑(⟨f, hf0, hf⟩ : JamesSpace 𝕜 p) = f := (rfl)

/-- Zero element of `JamesSpace 𝕜 p`. -/
instance : Zero (JamesSpace 𝕜 p) :=
  ⟨⟨0, tendsto_const_nhds, by rw [varENorm_zero p_pos]; exact ENNReal.zero_lt_top⟩⟩

/-- Coordinatewise addition on `JamesSpace 𝕜 p`. -/
instance : Add (JamesSpace 𝕜 p) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.toFun n + y.toFun n,
    by have h := x.tendsto_zero.add y.tendsto_zero; rwa [zero_add] at h,
    lt_of_le_of_lt (varENorm_add_le (Fact.out (p := 1 < p)).le x.toFun y.toFun)
      (ENNReal.add_lt_top.2 ⟨x.varENorm_lt_top, y.varENorm_lt_top⟩)⟩⟩

/-- Coordinatewise negation on `JamesSpace 𝕜 p`. -/
instance : Neg (JamesSpace 𝕜 p) :=
  ⟨fun x ↦ ⟨fun n ↦ -x.toFun n,
    by have h := x.tendsto_zero.neg; rwa [neg_zero] at h,
    by rw [show (fun n ↦ -x.toFun n) = -x.toFun from rfl, varENorm_neg]; exact x.varENorm_lt_top⟩⟩

/-- Coordinatewise subtraction on `JamesSpace 𝕜 p`. -/
instance : Sub (JamesSpace 𝕜 p) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.toFun n - y.toFun n,
    by have h := x.tendsto_zero.sub y.tendsto_zero; rwa [sub_zero] at h,
    by
      calc varENorm p (fun n ↦ x.toFun n - y.toFun n)
          = varENorm p (x.toFun + -y.toFun) := by
            congr 1; ext n; exact sub_eq_add_neg _ _
        _ ≤ varENorm p x.toFun + varENorm p (-y.toFun) :=
            varENorm_add_le (Fact.out (p := 1 < p)).le x.toFun (-y.toFun)
        _ = varENorm p x.toFun + varENorm p y.toFun := by rw [varENorm_neg]
        _ < ⊤ := ENNReal.add_lt_top.2 ⟨x.varENorm_lt_top, y.varENorm_lt_top⟩⟩⟩

/-- Coordinatewise scalar multiplication on `JamesSpace 𝕜 p`. -/
instance : SMul 𝕜 (JamesSpace 𝕜 p) :=
  ⟨fun c x ↦ ⟨fun n ↦ c * x.toFun n,
    by have h := x.tendsto_zero.const_smul c; rwa [smul_eq_mul, mul_zero] at h,
    by
      rw [show (fun n ↦ c * x.toFun n) = c • x.toFun from rfl, varENorm_smul p_pos]
      exact ENNReal.mul_lt_top eNorm_lt_top x.varENorm_lt_top⟩⟩

/-- Coordinate value of `0 : JamesSpace 𝕜 p` at `n`. -/
@[simp] theorem zero_apply (n : ℕ) : (0 : JamesSpace 𝕜 p) n = 0 := (rfl)

/-- Coordinate value of `x + y` in `JamesSpace 𝕜 p` at `n`. -/
@[simp] theorem add_apply (x y : JamesSpace 𝕜 p) (n : ℕ) : (x + y) n = x n + y n := (rfl)

/-- Coordinate value of `-x` in `JamesSpace 𝕜 p` at `n`. -/
@[simp] theorem neg_apply (x : JamesSpace 𝕜 p) (n : ℕ) : (-x) n = -x n := (rfl)

/-- Coordinate value of `x - y` in `JamesSpace 𝕜 p` at `n`. -/
@[simp] theorem sub_apply (x y : JamesSpace 𝕜 p) (n : ℕ) : (x - y) n = x n - y n := (rfl)

/-- Coordinate value of `c • x` in `JamesSpace 𝕜 p` at `n`. -/
@[simp] theorem smul_apply (c : 𝕜) (x : JamesSpace 𝕜 p) (n : ℕ) : (c • x) n = c * x n := (rfl)

/-- Additive commutative group structure on `JamesSpace 𝕜 p`. -/
instance : AddCommGroup (JamesSpace 𝕜 p) where
  add_assoc x y z := ext fun n ↦ add_assoc (x n) (y n) (z n)
  zero_add x := ext fun n ↦ zero_add (x n)
  add_zero x := ext fun n ↦ add_zero (x n)
  add_comm x y := ext fun n ↦ add_comm (x n) (y n)
  neg_add_cancel x := ext fun n ↦ neg_add_cancel (x n)
  sub_eq_add_neg x y := ext fun n ↦ sub_eq_add_neg (x n) (y n)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `𝕜`-module structure on `JamesSpace 𝕜 p`. -/
instance : Module 𝕜 (JamesSpace 𝕜 p) where
  one_smul x := ext fun n ↦ one_mul (x n)
  mul_smul a b x := ext fun n ↦ mul_assoc a b (x n)
  smul_zero a := ext fun _ ↦ mul_zero a
  smul_add a x y := ext fun n ↦ mul_add a (x n) (y n)
  add_smul a b x := ext fun n ↦ add_mul a b (x n)
  zero_smul x := ext fun n ↦ zero_mul (x n)

/-- Coordinate evaluation commutes with finite sums in `JamesSpace 𝕜 p`. -/
@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → JamesSpace 𝕜 p) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Norm on `JamesSpace 𝕜 p` given by the circular $p$-variation `(varENorm p x).toReal`. -/
noncomputable instance : Norm (JamesSpace 𝕜 p) := ⟨fun x ↦ (varENorm p x).toReal⟩

/-- Definitional formula for the circular $p$-variation norm on `JamesSpace 𝕜 p`. -/
theorem norm_def (x : JamesSpace 𝕜 p) : ‖x‖ = (varENorm p x).toReal := (rfl)

/-- Normed additive commutative group structure on `JamesSpace 𝕜 p`. -/
noncomputable instance : NormedAddCommGroup (JamesSpace 𝕜 p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, show (⇑(0 : JamesSpace 𝕜 p) : ℕ → 𝕜) = 0 from rfl, varENorm_zero p_pos]; simp
      add_le' := fun x y ↦ (ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨x.varENorm_lt_top.ne, y.varENorm_lt_top.ne⟩)
        (varENorm_add_le (Fact.out (p := 1 < p)).le x y)).trans_eq
        (ENNReal.toReal_add x.varENorm_lt_top.ne y.varENorm_lt_top.ne)
      neg' := fun x ↦ by
        rw [norm_def, norm_def, show (⇑(-x) : ℕ → 𝕜) = -⇑x from rfl, varENorm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : varENorm p x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.varENorm_lt_top.ne
        refine ext fun n ↦ ?_
        have hle : ‖x n‖ₑ ≤ 0 := h0 ▸ enorm_coord_le_varENorm p_pos x.tendsto_zero n
        rw [zero_apply]; exact eNorm_eq_zero.1 (le_antisymm hle bot_le) }

/-- Extended norm on `JamesSpace 𝕜 p` agrees with `varENorm p x`. -/
theorem enorm_eq_varENorm (x : JamesSpace 𝕜 p) : ‖x‖ₑ = varENorm p x := by
  rw [← ofReal_norm, norm_def]; exact ENNReal.ofReal_toReal x.varENorm_lt_top.ne

/-- Normed `𝕜`-vector space structure on `JamesSpace 𝕜 p`. -/
noncomputable instance : NormedSpace 𝕜 (JamesSpace 𝕜 p) where
  norm_smul_le c x := by
    change (varENorm p ⇑(c • x)).toReal ≤ ‖c‖ * (varENorm p ⇑x).toReal
    rw [show ⇑(c • x) = c • ⇑x by ext n; exact smul_apply c x n,
      varENorm_smul p_pos, ENNReal.toReal_mul, toReal_eNorm]

/-- Every coordinate `‖x n‖` is bounded by `‖x‖`. -/
theorem coord_norm_le_norm (x : JamesSpace 𝕜 p) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono x.varENorm_lt_top.ne (enorm_coord_le_varENorm p_pos x.tendsto_zero n)

/-- Every difference `‖x a - x b‖` is bounded by `‖x‖`. -/
theorem sub_coord_norm_le_norm (x : JamesSpace 𝕜 p) (a b : ℕ) : ‖x a - x b‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono x.varENorm_lt_top.ne (enorm_sub_le_varENorm p_pos x a b)

/-- Real-valued finite-tuple variation inequality on `JamesSpace 𝕜 p`. -/
theorem tuple_sum_le_two_mul_norm_rpow (x : JamesSpace 𝕜 p) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    (∑ j : Fin k, ‖x (m j.succ) - x (m j.castSucc)‖ ^ p) +
      ‖x (m (Fin.last k)) - x (m 0)‖ ^ p ≤ 2 * ‖x‖ ^ p := by
  have hp0 : 0 < p := p_pos (p := p)
  have h1 : tupleENorm p m x ≤ ‖x‖ₑ :=
    (tupleENorm_le_varENorm p m x).trans_eq (enorm_eq_varENorm x).symm
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rw [tupleENorm, show (1 / p : ℝ) = p⁻¹ from one_div p, ENNReal.rpow_inv_rpow hp0.ne'] at h2
  have h3 := mul_le_mul_right h2 (2 : ℝ≥0∞)
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at h3
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)) h3
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun j _ ↦
      ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
    ENNReal.toReal_sum (fun j _ ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)] at hto
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm] using hto

/-- Cycle-indexed finite-tuple variation inequality on `JamesSpace 𝕜 p`. -/
theorem cycle_sum_le_two_mul_norm_rpow (x : JamesSpace 𝕜 p) {k : ℕ} (m : Fin (k + 1) ↪o ℕ) :
    ∑ i : Fin (k + 1), ‖x (m (cycleNext i)) - x (m i)‖ ^ p ≤ 2 * ‖x‖ ^ p := by
  rw [sum_cycleNext_eq (fun a b ↦ ‖x (m a) - x (m b)‖ ^ p),
    ← neg_sub (x (m (Fin.last k))) (x (m 0)), norm_neg]
  exact tuple_sum_le_two_mul_norm_rpow x m

/-- Completeness of `JamesSpace 𝕜 p`. -/
instance : CompleteSpace (JamesSpace 𝕜 p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (n : ℕ) : ∃ l : 𝕜, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : JamesSpace 𝕜 p ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (sub_apply x y n ▸ coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have hunif : ∀ ε > 0, ∃ A : ℕ, ∀ a ≥ A, ∀ n : ℕ, ‖x n - u a n‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha n ↦ le_of_tendsto (((hx n).sub tendsto_const_nhds).norm) ?_⟩
    filter_upwards [eventually_ge_atTop A] with b hb
    exact (sub_apply (u b) (u a) n ▸ coord_norm_le_norm (u b - u a) n).trans
      (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  have hx0 : Tendsto x atTop (𝓝 0) := Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨A, hA⟩ := hunif (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (u A).tendsto_zero (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have h2 := hN n hn; rw [dist_zero_right] at h2
    calc ‖x n‖ = ‖(x n - u A n) + u A n‖ := by ring_nf
      _ ≤ ‖x n - u A n‖ + ‖u A n‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hA A le_rfl n) h2
      _ = ε := add_halves ε
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      varENorm p (x - ⇑(u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha ↦ varENorm_le_iff.2 fun k m ↦ ?_⟩
    have hsub (i : Fin (k + 1)) : Tendsto (fun b ↦ u b (m i) - u a (m i)) atTop
        (𝓝 (x (m i) - u a (m i))) := (hx (m i)).sub tendsto_const_nhds
    have hterm (i j : Fin (k + 1)) :
        Tendsto (fun b ↦ ‖(u b (m i) - u a (m i)) - (u b (m j) - u a (m j))‖ₑ ^ p)
          atTop (𝓝 (‖(x (m i) - u a (m i)) - (x (m j) - u a (m j))‖ₑ ^ p)) :=
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp ((hsub i).sub (hsub j)).eNorm
    have ht : Tendsto (fun b ↦ tupleENorm p m (⇑(u b) - ⇑(u a))) atTop
        (𝓝 (tupleENorm p m (x - ⇑(u a)))) := by
      simp only [tupleENorm_eq_cycleNext]
      exact ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _).comp
        (ENNReal.Tendsto.const_mul
          (tendsto_finset_sum_ennreal _ fun i _ ↦ hterm (cycleNext i) i) (Or.inr (by norm_num)))
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    have hcoe : ⇑(u b) - ⇑(u a) = ⇑(u b - u a) := by ext n; exact (sub_apply (u b) (u a) n).symm
    exact (hcoe ▸ tupleENorm_le_varENorm p m ⇑(u b - u a)).trans
      ((enorm_eq_varENorm (u b - u a)).symm.le.trans (ofReal_norm (u b - u a) ▸
        ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)))
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : varENorm p x < ⊤ := by
    rw [show x = (x - ⇑(u A₀)) + ⇑(u A₀) by ext n; simp]
    exact lt_of_le_of_lt (varENorm_add_le (Fact.out (p := 1 < p)).le _ _)
      (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (hA₀ A₀ le_rfl) ENNReal.ofReal_lt_top,
        (u A₀).varENorm_lt_top⟩)
  refine ⟨⟨x, hx0, hxmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def,
    show ⇑((⟨x, hx0, hxmem⟩ : JamesSpace 𝕜 p) - u a) = x - ⇑(u a) by ext n; rfl]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

end BanachSpace

/-! ### Section 3: Canonical Schauder basis and infinite dimensionality -/

section Basis

variable (𝕜 : Type*) (p : ℝ) [RCLike 𝕜] [Fact (1 < p)]

/-- The `n`-th standard unit basis vector `e_n` in `JamesSpace 𝕜 p`. -/
def basisVec (n : ℕ) : JamesSpace 𝕜 p where
  toFun := Pi.single n (1 : 𝕜)
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by
    simp [show k ≠ n by omega]
  varENorm_lt_top := by rw [varENorm_single (p_pos (p := p)) n]; exact ENNReal.one_lt_top

/-- Coordinate value of the `n`-th standard unit basis vector `basisVec 𝕜 p n` at `m`. -/
@[simp]
theorem basisVec_apply (n m : ℕ) : basisVec 𝕜 p n m = (Pi.single n (1 : 𝕜) : ℕ → 𝕜) m := (rfl)

/-- Every standard unit basis vector `basisVec 𝕜 p n` has norm `1`. -/
@[simp]
theorem norm_basisVec (n : ℕ) : ‖basisVec 𝕜 p n‖ = 1 := by
  rw [norm_def, show ⇑(basisVec 𝕜 p n) = Pi.single n (1 : 𝕜) from rfl,
    varENorm_single (p_pos (p := p)), ENNReal.toReal_one]

/-- The `n`-th coordinate continuous linear functional on `JamesSpace 𝕜 p`. -/
def coordCLM (n : ℕ) : StrongDual 𝕜 (JamesSpace 𝕜 p) :=
  LinearMap.mkContinuous
    { toFun := fun (x : JamesSpace 𝕜 p) ↦ x n, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by simpa using coord_norm_le_norm x n)

/-- Evaluation of the `n`-th coordinate functional `coordCLM 𝕜 p n` at `x`. -/
@[simp] theorem coordCLM_apply (n : ℕ) (x : JamesSpace 𝕜 p) : coordCLM 𝕜 p n x = x n := (rfl)

/-- Every coordinate functional `coordCLM 𝕜 p n` has operator norm `1`. -/
@[simp]
theorem norm_coordCLM (n : ℕ) : ‖coordCLM 𝕜 p n‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using coord_norm_le_norm x n) ?_
  simpa [basisVec_apply] using (coordCLM 𝕜 p n).le_opNorm (basisVec 𝕜 p n)

/-- Coordinate evaluation of a finite linear combination of the first `N` basis vectors. -/
lemma finset_range_sum_smul_basisVec_apply (N : ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    (∑ i ∈ Finset.range N, a i • basisVec 𝕜 p i) n = if n < N then a n else 0 := by
  classical
  simp only [finset_sum_apply, smul_apply, basisVec_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]; simp

/-- The indicator vector `∑ i ∈ Finset.range n, e_i` has norm at most `1`. -/
theorem norm_sum_range_basisVec_le_one (n : ℕ) :
    ‖∑ i ∈ Finset.range n, basisVec 𝕜 p i‖ ≤ 1 := by
  rw [norm_def, ← ENNReal.toReal_one]
  refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  have heq : ⇑(∑ i ∈ Finset.range n, basisVec 𝕜 p i) = fun k ↦ if k < n then (1 : 𝕜) else 0 := by
    ext k; simpa only [one_smul] using finset_range_sum_smul_basisVec_apply 𝕜 p n (fun _ ↦ 1) k
  exact heq ▸ varENorm_indicator_range_le_one (p_pos (p := p)) n

/-- Norm of the `N`-prefix `∑ i ∈ Finset.range N, x i • e_i` is at most `‖x‖`. -/
theorem norm_prefix_le_norm (x : JamesSpace 𝕜 p) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i‖ ≤ ‖x‖ := by
  rw [norm_def, norm_def]
  refine ENNReal.toReal_mono x.varENorm_lt_top.ne ?_
  have heq : ⇑(∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i) = fun n ↦ if n < N then x n else 0 := by
    ext n; exact finset_range_sum_smul_basisVec_apply 𝕜 p N x n
  exact heq ▸ varENorm_restrict_range_le (p_pos (p := p)) x.tendsto_zero N

private lemma block_internal_sum_ge (x : JamesSpace 𝕜 p) {N K : ℕ} (hNK : N < K)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ n ≥ N, ‖x n‖ ≤ δ / 2)
    (hw : δ < ‖(∑ i ∈ Finset.range K, x i • basisVec 𝕜 p i) -
      (∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i)‖) :
    ∃ (ks : ℕ) (ms : Fin (ks + 1) ↪o ℕ),
      (∀ i, N ≤ ms i ∧ ms i < K) ∧
      δ ^ p ≤ ∑ j : Fin ks, ‖x (ms j.succ) - x (ms j.castSucc)‖ ^ p := by
  have hp1 : 1 < p := one_lt_p (p := p)
  have hp0 : 0 < p := p_pos (p := p)
  let w : JamesSpace 𝕜 p :=
    (∑ i ∈ Finset.range K, x i • basisVec 𝕜 p i) - (∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i)
  have hw_apply (n : ℕ) : w n = if N ≤ n ∧ n < K then x n else 0 := by
    rw [sub_apply, finset_range_sum_smul_basisVec_apply, finset_range_sum_smul_basisVec_apply]
    by_cases h1 : n < N
    · simp [h1, h1.trans hNK]
    · by_cases h2 : n < K <;> simp [h1, h2, Nat.le_of_not_lt h1]
  have hw_small (n : ℕ) : ‖w n‖ ≤ δ / 2 := by
    rw [hw_apply]; split_ifs with hn
    · exact hsmall n hn.1
    · rw [norm_zero]; positivity
  have hgt : ENNReal.ofReal δ < varENorm p w := by
    rw [← enorm_eq_varENorm, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hδ.trans hw)).2 hw
  rw [varENorm, lt_iSup_iff] at hgt; obtain ⟨k, hk⟩ := hgt
  rw [lt_iSup_iff] at hk; obtain ⟨m, hm⟩ := hk
  let Sin : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ N ≤ m i ∧ m i < K
  have hSin_ne : Sin.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 (i : Fin (k + 1)) : w (m i) = 0 := by
      rw [hw_apply, ite_eq_right_iff]; intro hmem
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hmem⟩) (hempty ▸ Finset.notMem_empty i)
    exact not_lt_bot ((by simp [tupleENorm, h0, hp0] : tupleENorm p m w = 0) ▸ hm)
  let a := Sin.min' hSin_ne
  let b := Sin.max' hSin_ne
  have ha_in : N ≤ m a ∧ m a < K := (Finset.mem_filter.1 (Sin.min'_mem hSin_ne)).2
  have hb_in : N ≤ m b ∧ m b < K := (Finset.mem_filter.1 (Sin.max'_mem hSin_ne)).2
  have hab : a.val ≤ b.val := Fin.le_def.1 (Sin.min'_le _ (Sin.max'_mem hSin_ne))
  let ks : ℕ := b.val - a.val
  let ms : Fin (ks + 1) ↪o ℕ :=
    { toFun := fun i ↦ m ⟨a.val + i.val, by omega⟩
      inj' := fun i j hij ↦ by
        have h1 := congrArg Fin.val (m.injective hij); ext; dsimp at h1; omega
      map_rel_iff' := fun {i j} ↦ by
        change m ⟨a.val + i.val, _⟩ ≤ m ⟨a.val + j.val, _⟩ ↔ i ≤ j
        rw [m.map_rel_iff, Fin.le_def, Fin.le_def]; dsimp; omega }
  refine ⟨ks, ms, fun i ↦ ⟨ha_in.1.trans (m.monotone (Fin.le_def.2 (by dsimp; omega))),
    (m.monotone (Fin.le_def.2 (by dsimp; omega))).trans_lt hb_in.2⟩, ?_⟩
  have hmem_iff (i : Fin (k + 1)) : (N ≤ m i ∧ m i < K) ↔ a ≤ i ∧ i ≤ b :=
    ⟨fun hi ↦ ⟨Sin.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      Sin.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩,
     fun ⟨h1, h2⟩ ↦ ⟨ha_in.1.trans (m.monotone h1), (m.monotone h2).trans_lt hb_in.2⟩⟩
  have htot_lt : 2 * δ ^ p < ∑ i : Fin (k + 1), ‖w (m (cycleNext i)) - w (m i)‖ ^ p := by
    have hm_pow := ENNReal.rpow_lt_rpow hm hp0
    rw [tupleENorm_eq_cycleNext, show (1 / p : ℝ) = p⁻¹ from one_div p,
      ENNReal.rpow_inv_rpow hp0.ne', ENNReal.ofReal_rpow_of_pos hδ] at hm_pow
    have hconv : (1 / 2 : ℝ≥0∞) * ∑ i : Fin (k + 1), ‖w (m (cycleNext i)) - w (m i)‖ₑ ^ p =
        ENNReal.ofReal ((1 / 2) * ∑ i : Fin (k + 1), ‖w (m (cycleNext i)) - w (m i)‖ ^ p) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
        ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [hconv] at hm_pow
    have hreal : δ ^ p < (1 / 2) * ∑ i : Fin (k + 1), ‖w (m (cycleNext i)) - w (m i)‖ ^ p := by
      by_contra! hle; exact not_le_of_gt hm_pow (ENNReal.ofReal_le_ofReal hle)
    linarith
  let innerC : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ a.val ≤ i.val ∧ i.val < b.val
  have hinner_eq : ∑ i ∈ innerC, ‖w (m (cycleNext i)) - w (m i)‖ ^ p =
      ∑ j : Fin ks, ‖x (ms j.succ) - x (ms j.castSucc)‖ ^ p := by
    refine (Finset.sum_bij (fun (j : Fin ks) _ ↦ (⟨a.val + j.val, by omega⟩ : Fin (k + 1)))
      (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      (fun j₁ j₂ _ _ h ↦ by have h1 := congrArg Fin.val h; ext; dsimp at h1; omega)
      (fun i hi ↦ ⟨⟨i.val - a.val, by have := (Finset.mem_filter.1 hi).2; omega⟩,
        Finset.mem_univ _, by have := (Finset.mem_filter.1 hi).2; ext; dsimp; omega⟩)
      fun j _ ↦ ?_).symm
    let idx : Fin (k + 1) := ⟨a.val + j.val, by omega⟩
    have hcn : cycleNext idx = ⟨a.val + j.val + 1, by omega⟩ := by
      simp [cycleNext, idx, show a.val + j.val < k by omega]
    have hm1 : N ≤ ms j.castSucc ∧ ms j.castSucc < K :=
      ⟨ha_in.1.trans (m.monotone (Fin.le_def.2 (by dsimp; omega))),
        (m.monotone (Fin.le_def.2 (by dsimp; omega))).trans_lt hb_in.2⟩
    have hm2 : N ≤ ms j.succ ∧ ms j.succ < K :=
      ⟨ha_in.1.trans (m.monotone (Fin.le_def.2 (by dsimp; omega))),
        (m.monotone (Fin.le_def.2 (by dsimp; omega))).trans_lt hb_in.2⟩
    have hidx_eq : (⟨a.val + j.val, by omega⟩ : Fin (k + 1)) = idx := rfl
    have hms_succ : ms j.succ = m ⟨a.val + j.val + 1, by omega⟩ :=
      congrArg m (Fin.ext (by dsimp [ms, Fin.succ]; omega))
    have hms_cast : ms j.castSucc = m idx := rfl
    rw [hidx_eq, hcn, ← hms_succ, ← hms_cast, hw_apply, ite_eq_left hm2,
      hw_apply, ite_eq_left hm1]
  let preva : Fin (k + 1) := if ha0 : a.val = 0 then Fin.last k else ⟨a.val - 1, by omega⟩
  have hout_le : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬(a.val ≤ i.val ∧ i.val < b.val)),
      ‖w (m (cycleNext i)) - w (m i)‖ ^ p ≤ δ ^ p := by
    let outC := Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬(a.val ≤ i.val ∧ i.val < b.val))
    have hzero : ∀ i ∈ outC, i ∉ ({preva, b} : Finset (Fin (k + 1))) →
        ‖w (m (cycleNext i)) - w (m i)‖ ^ p = 0 := by
      intro i hi hnot
      have hnot_in := (Finset.mem_filter.1 hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hi_out : ¬(a ≤ i ∧ i ≤ b) := fun ⟨h1, h2⟩ ↦
        hnot_in ⟨Fin.le_def.1 h1, lt_of_le_of_ne (Fin.le_def.1 h2)
          (fun heq ↦ hnot.2 (Fin.ext heq))⟩
      have hcn_out : ¬(a ≤ cycleNext i ∧ cycleNext i ≤ b) := by
        by_cases hik : i.val < k
        · have hcn : (cycleNext i).val = i.val + 1 := by simp [cycleNext, hik]
          have hne_a : i.val + 1 ≠ a.val := fun h ↦ hnot.1 (Fin.ext (by
            simp only [preva, show ¬a.val = 0 by omega, ↓reduceDIte]; omega))
          have hne_b : i.val ≠ b.val := fun h ↦ hnot.2 (Fin.ext h)
          simp only [Fin.le_def, hcn] at hi_out ⊢; omega
        · have hiL : i = Fin.last k := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hiL
          rw [show cycleNext (Fin.last k) = 0 by simp [cycleNext]]
          have ha0 : a.val ≠ 0 := fun h ↦ hnot.1 (by simp [preva, h])
          have hbL : b.val ≠ k := fun h ↦ hnot.2 (Fin.ext h.symm)
          have hbk : b.val < k := lt_of_le_of_ne (Fin.is_le b) hbL
          have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
          simp only [Fin.le_def, Fin.val_zero]; omega
      rw [hw_apply, ite_eq_right (fun hmem ↦ hcn_out ((hmem_iff _).1 hmem)),
        hw_apply, ite_eq_right (fun hmem ↦ hi_out ((hmem_iff _).1 hmem)),
        sub_self, norm_zero, Real.zero_rpow hp0.ne']
    have hsub_le : ∑ i ∈ outC, ‖w (m (cycleNext i)) - w (m i)‖ ^ p ≤
        ∑ i ∈ ({preva, b} : Finset (Fin (k + 1))), ‖w (m (cycleNext i)) - w (m i)‖ ^ p := by
      calc ∑ i ∈ outC, ‖w (m (cycleNext i)) - w (m i)‖ ^ p
          = ∑ i ∈ outC.filter (· ∈ ({preva, b} : Finset (Fin (k + 1)))),
              ‖w (m (cycleNext i)) - w (m i)‖ ^ p := by
            rw [← Finset.sum_filter_add_sum_filter_not outC
              (· ∈ ({preva, b} : Finset (Fin (k + 1))))]
            simpa using Finset.sum_eq_zero fun i hi ↦
              hzero i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
        _ ≤ ∑ i ∈ ({preva, b} : Finset (Fin (k + 1))), ‖w (m (cycleNext i)) - w (m i)‖ ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ (Finset.mem_filter.1 hi).2)
              (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hpb : preva = b
    · rw [hpb, Finset.pair_eq_singleton, Finset.sum_singleton] at hsub_le
      exact hsub_le.trans (Real.rpow_le_rpow (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hw_small (m (cycleNext b)), hw_small (m b)]))
        hp0.le)
    · rw [Finset.sum_pair hpb] at hsub_le
      have hsingle (u1 : 𝕜) (hu1 : ‖u1‖ ≤ δ / 2) : ‖u1‖ ^ p ≤ (1 / 2) * δ ^ p := by
        calc ‖u1‖ ^ p ≤ (δ / 2) ^ p := Real.rpow_le_rpow (norm_nonneg _) hu1 hp0.le
          _ = (1 / 2) ^ p * δ ^ p := by
              rw [show δ / 2 = (1 / 2) * δ by ring, Real.mul_rpow (by positivity) hδ.le]
          _ ≤ (1 / 2) ^ (1 : ℝ) * δ ^ p := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hp1.le)
              (by positivity)
          _ = (1 / 2) * δ ^ p := by rw [Real.rpow_one]
      have hpreva_out : ¬(a ≤ preva ∧ preva ≤ b) := by
        by_cases ha0 : a.val = 0
        · simp only [preva, ha0, ↓reduceDIte, Fin.le_def, Fin.val_last]
          intro ⟨_, h2⟩
          exact hpb (Fin.ext (by simp only [preva, ha0, ↓reduceDIte, Fin.val_last]; omega))
        · simp only [preva, ha0, ↓reduceDIte, Fin.le_def]; omega
      have hcn_b_out : ¬(a ≤ cycleNext b ∧ cycleNext b ≤ b) := by
        by_cases hbk : b.val < k
        · simp only [cycleNext, hbk, ↓reduceDIte, Fin.le_def]; omega
        · have hbL : b = Fin.last k := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
          rw [hbL, show cycleNext (Fin.last k) = 0 by simp [cycleNext]]
          intro ⟨h1, _⟩
          have ha0 : a.val = 0 := Nat.eq_zero_of_le_zero (Fin.le_def.1 h1)
          exact hpb (by simp [preva, ha0, hbL])
      have h1 : ‖w (m (cycleNext preva)) - w (m preva)‖ ^ p ≤ (1 / 2) * δ ^ p := by
        rw [hw_apply (m preva),
          ite_eq_right (fun hmem ↦ hpreva_out ((hmem_iff _).1 hmem)), sub_zero]
        exact hsingle _ (hw_small _)
      have h2 : ‖w (m (cycleNext b)) - w (m b)‖ ^ p ≤ (1 / 2) * δ ^ p := by
        rw [hw_apply (m (cycleNext b)),
          ite_eq_right (fun hmem ↦ hcn_b_out ((hmem_iff _).1 hmem)),
          zero_sub, norm_neg]
        exact hsingle _ (hw_small _)
      linarith
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (k + 1) ↦ a.val ≤ i.val ∧ i.val < b.val)
    (fun i ↦ ‖w (m (cycleNext i)) - w (m i)‖ ^ p)).symm
  linarith

/-- Concatenating two strictly separated order embeddings `M₁ < M₂`. -/
def appendOrderEmb {K₁ K₂ : ℕ} (M₁ : Fin (K₁ + 1) ↪o ℕ) (M₂ : Fin (K₂ + 1) ↪o ℕ)
    (hgap : M₁ (Fin.last K₁) < M₂ 0) : Fin (K₁ + 1 + K₂ + 1) ↪o ℕ where
  toFun i := if _ : i.val ≤ K₁ then M₁ ⟨i.val, by omega⟩ else M₂ ⟨i.val - (K₁ + 1), by omega⟩
  inj' i j hij := by
    change (if _ : i.val ≤ K₁ then _ else _) = (if _ : j.val ≤ K₁ then _ else _) at hij
    split_ifs at hij with hi hj
    · have h1 := congrArg Fin.val (M₁.injective hij); ext; simpa using h1
    · exact absurd hij (((M₁.monotone (Fin.le_last ⟨i.val, by omega⟩)).trans_lt hgap).trans_le
        (M₂.monotone (Fin.zero_le _))).ne
    · exact absurd hij (((M₁.monotone (Fin.le_last ⟨j.val, by omega⟩)).trans_lt hgap).trans_le
        (M₂.monotone (Fin.zero_le _))).ne'
    · have h1 := congrArg Fin.val (M₂.injective hij); ext; dsimp at h1; omega
  map_rel_iff' {i j} := by
    change (if _ : i.val ≤ K₁ then _ else _) ≤ (if _ : j.val ≤ K₁ then _ else _) ↔ i ≤ j
    split_ifs with hi hj
    · simp only [M₁.map_rel_iff, Fin.le_def]
    · exact ⟨fun _ ↦ Fin.le_def.2 (by omega), fun _ ↦ (M₁.monotone (Fin.le_last _)).trans
        (hgap.le.trans (M₂.monotone (Fin.zero_le _)))⟩
    · refine ⟨fun h ↦ absurd h (not_le.2 (((M₁.monotone (Fin.le_last _)).trans_lt hgap).trans_le
        (M₂.monotone (Fin.zero_le _)))), fun h ↦ absurd (Fin.le_def.1 h) (by omega)⟩
    · rw [M₂.map_rel_iff, Fin.le_def, Fin.le_def]; dsimp; omega

/-- The last value of `appendOrderEmb M₁ M₂ hgap` is the last value of `M₂`. -/
@[simp]
lemma appendOrderEmb_last {K₁ K₂ : ℕ} (M₁ : Fin (K₁ + 1) ↪o ℕ) (M₂ : Fin (K₂ + 1) ↪o ℕ)
    (hgap : M₁ (Fin.last K₁) < M₂ 0) :
    appendOrderEmb M₁ M₂ hgap (Fin.last (K₁ + 1 + K₂)) = M₂ (Fin.last K₂) := by
  change (if _ : K₁ + 1 + K₂ ≤ K₁ then _ else _) = _
  rw [dite_eq_right (by omega)]
  congr 1; ext; dsimp; omega

/-- Concatenating two separated order embeddings superadditively combines nonnegative step sums. -/
lemma appendOrderEmb_sum_ge {K₁ K₂ : ℕ} (M₁ : Fin (K₁ + 1) ↪o ℕ) (M₂ : Fin (K₂ + 1) ↪o ℕ)
    (hgap : M₁ (Fin.last K₁) < M₂ 0) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (∑ j : Fin K₁, f (M₁ j.succ) (M₁ j.castSucc)) +
      (∑ j : Fin K₂, f (M₂ j.succ) (M₂ j.castSucc)) ≤
      ∑ j : Fin (K₁ + 1 + K₂),
        f (appendOrderEmb M₁ M₂ hgap j.succ) (appendOrderEmb M₁ M₂ hgap j.castSucc) := by
  let M := appendOrderEmb M₁ M₂ hgap
  let f1 : Fin K₁ ↪ Fin (K₁ + 1 + K₂) :=
    ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (by have h1 := congrArg Fin.val h; exact h1)⟩
  let f2 : Fin K₂ ↪ Fin (K₁ + 1 + K₂) :=
    ⟨fun j ↦ ⟨K₁ + 1 + j.val, by omega⟩, fun a b h ↦ Fin.ext (by
      have h1 := congrArg Fin.val h; dsimp at h1; omega)⟩
  have hdisj : Disjoint (Finset.univ.map f1) (Finset.univ.map f2) := by
    rw [Finset.disjoint_left]; rintro a ha1 ha2
    obtain ⟨j1, -, rfl⟩ := Finset.mem_map.1 ha1
    obtain ⟨j2, -, hj2⟩ := Finset.mem_map.1 ha2
    have h1 := congrArg Fin.val hj2; change K₁ + 1 + j2.val = j1.val at h1; have := j1.isLt; omega
  calc (∑ j : Fin K₁, f (M₁ j.succ) (M₁ j.castSucc)) +
        (∑ j : Fin K₂, f (M₂ j.succ) (M₂ j.castSucc))
      = (∑ j ∈ Finset.univ.map f1, f (M j.succ) (M j.castSucc)) +
          (∑ j ∈ Finset.univ.map f2, f (M j.succ) (M j.castSucc)) := by
        congr 1
        · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : M (f1 j).succ = M₁ j.succ := by
            change (if _ : j.val + 1 ≤ K₁ then _ else _) = _; split_ifs <;> [rfl; omega]
          have h2 : M (f1 j).castSucc = M₁ j.castSucc := by
            change (if _ : j.val ≤ K₁ then _ else _) = _; split_ifs <;> [rfl; omega]
          rw [h1, h2]
        · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hf2 : (f2 j).val = K₁ + 1 + j.val := rfl
          have h1 : M (f2 j).succ = M₂ j.succ := by
            change (if _ : (f2 j).val + 1 ≤ K₁ then _ else _) = _
            split_ifs with hc
            · rw [hf2] at hc; omega
            · exact congrArg M₂ (Fin.ext (by dsimp [Fin.succ]; rw [hf2]; omega))
          have h2 : M (f2 j).castSucc = M₂ j.castSucc := by
            change (if _ : (f2 j).val ≤ K₁ then _ else _) = _
            split_ifs with hc
            · rw [hf2] at hc; omega
            · exact congrArg M₂ (Fin.ext (by dsimp [Fin.castSucc]; rw [hf2]; omega))
          rw [h1, h2]
    _ = ∑ j ∈ Finset.univ.map f1 ∪ Finset.univ.map f2, f (M j.succ) (M j.castSucc) :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ j : Fin (K₁ + 1 + K₂), f (M j.succ) (M j.castSucc) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ hf _ _)

/-- Tail convergence of prefix partial sums in `JamesSpace 𝕜 p`. -/
theorem tendsto_prefix_sum (x : JamesSpace 𝕜 p) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  by_contra! hbad
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 x.tendsto_zero (δ / 2) (by positivity)
  have hsmall : ∀ n ≥ N₀, ‖x n‖ ≤ δ / 2 := fun n hn ↦ by
    have h1 := hN₀ n hn; rw [dist_zero_right] at h1; exact h1.le
  have hstep (M : ℕ) : ∃ N ≥ max M N₀, ∃ K > N,
      δ < ‖(∑ i ∈ Finset.range K, x i • basisVec 𝕜 p i) -
            (∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i)‖ := by
    obtain ⟨N, hNM, hdist⟩ := hbad (max M N₀)
    rw [dist_comm, dist_eq_norm] at hdist
    let y : JamesSpace 𝕜 p := x - ∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i
    have hy_gt : ENNReal.ofReal (ε / 2) < varENorm p y := by
      rw [← enorm_eq_varENorm, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    rw [varENorm, lt_iSup_iff] at hy_gt; obtain ⟨k, hk⟩ := hy_gt
    rw [lt_iSup_iff] at hk; obtain ⟨m, hm⟩ := hk
    let K : ℕ := max (N + 1) (m (Fin.last k) + 1)
    let w : JamesSpace 𝕜 p :=
      (∑ i ∈ Finset.range K, x i • basisVec 𝕜 p i) - (∑ i ∈ Finset.range N, x i • basisVec 𝕜 p i)
    have hwy_eq (i : Fin (k + 1)) : w (m i) = y (m i) := by
      have hiK : m i < K := (m.monotone (Fin.le_last i)).trans_lt (by omega)
      rw [sub_apply, sub_apply, finset_range_sum_smul_basisVec_apply,
        finset_range_sum_smul_basisVec_apply]
      by_cases hNi : m i < N <;> simp [hNi, hiK]
    have h1 : ENNReal.ofReal (ε / 2) < ‖w‖ₑ :=
      hm.trans_le
        ((by simp only [tupleENorm, hwy_eq] : tupleENorm p m y = tupleENorm p m w).le.trans
          ((tupleENorm_le_varENorm p m w).trans_eq (enorm_eq_varENorm w).symm))
    have hw_gt : ε / 2 < ‖w‖ := by
      rw [← ofReal_norm] at h1; by_contra! hle
      exact not_le_of_gt h1 (ENNReal.ofReal_le_ofReal hle)
    exact ⟨N, hNM, K, by omega, by change δ < ‖w‖; dsimp [δ]; linarith⟩
  choose fN hfN_ge fK hfK_gt hf_norm using hstep
  let seqNK : ℕ → ℕ × ℕ := fun s ↦ Nat.recOn s (fN 0, fK 0) fun _ q ↦ (fN q.2, fK q.2)
  have hNK_spec (s : ℕ) :
      N₀ ≤ (seqNK s).1 ∧ (seqNK s).1 < (seqNK s).2 ∧
      δ < ‖(∑ i ∈ Finset.range (seqNK s).2, x i • basisVec 𝕜 p i) -
            (∑ i ∈ Finset.range (seqNK s).1, x i • basisVec 𝕜 p i)‖ := by
    cases s with
    | zero => exact ⟨le_trans (le_max_right 0 N₀) (hfN_ge 0), hfK_gt 0, hf_norm 0⟩
    | succ s => exact ⟨le_trans (le_max_right _ N₀) (hfN_ge (seqNK s).2),
        hfK_gt (seqNK s).2, hf_norm (seqNK s).2⟩
  have hNK_mono {s t : ℕ} (hst : s < t) : (seqNK s).2 ≤ (seqNK t).1 := by
    induction hst with
    | refl => exact le_trans (le_max_left _ N₀) (hfN_ge _)
    | step _ ih =>
      exact ih.trans ((hNK_spec _).2.1.le.trans (le_trans (le_max_left _ N₀) (hfN_ge _)))
  choose ks ms hms_in hms_sum using fun s ↦ block_internal_sum_ge 𝕜 p x (hNK_spec s).2.1 hδ
    (fun n hn ↦ hsmall n ((hNK_spec s).1.trans hn)) (hNK_spec s).2.2
  have hconcat (n : ℕ) : ∃ (K : ℕ) (M : Fin (K + 1) ↪o ℕ),
      M (Fin.last K) < (seqNK n).2 ∧
      ((n + 1 : ℕ) : ℝ) * δ ^ p ≤ ∑ j : Fin K, ‖x (M j.succ) - x (M j.castSucc)‖ ^ p := by
    induction n with
    | zero => exact ⟨ks 0, ms 0, (hms_in 0 (Fin.last (ks 0))).2, by simpa using hms_sum 0⟩
    | succ n ih =>
      obtain ⟨K₁, M₁, hM₁_ub, hM₁_sum⟩ := ih
      have hgap : M₁ (Fin.last K₁) < ms (n + 1) 0 :=
        hM₁_ub.trans_le ((hNK_mono (Nat.lt_succ_self n)).trans (hms_in (n + 1) 0).1)
      refine ⟨K₁ + 1 + ks (n + 1), appendOrderEmb M₁ (ms (n + 1)) hgap, ?_, ?_⟩
      · have hlast : appendOrderEmb M₁ (ms (n + 1)) hgap (Fin.last (K₁ + 1 + ks (n + 1))) =
            ms (n + 1) (Fin.last (ks (n + 1))) := by
          change (if _ : K₁ + 1 + ks (n + 1) ≤ K₁ then _ else _) = _
          split_ifs with hc
          · omega
          · exact congrArg (ms (n + 1)) (Fin.ext (by dsimp; omega))
        exact hlast ▸ (hms_in (n + 1) (Fin.last (ks (n + 1)))).2
      · have hge := appendOrderEmb_sum_ge M₁ (ms (n + 1)) hgap (fun a b ↦ ‖x a - x b‖ ^ p)
          (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        have h1 := hM₁_sum; have h2 := hms_sum (n + 1)
        push_cast at h1 ⊢; linarith
  have hδp : 0 < δ ^ p := Real.rpow_pos_of_pos hδ p
  obtain ⟨R, hR⟩ := exists_nat_gt ((2 * ‖x‖ ^ p) / δ ^ p)
  obtain ⟨K, M, -, hM_sum⟩ := hconcat R
  have hub : ∑ j : Fin K, ‖x (M j.succ) - x (M j.castSucc)‖ ^ p ≤ 2 * ‖x‖ ^ p :=
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (tuple_sum_le_two_mul_norm_rpow x M)
  have hR' : 2 * ‖x‖ ^ p < (R : ℝ) * δ ^ p := (div_lt_iff₀ hδp).1 hR
  push_cast at hM_sum; linarith

/-- The canonical monotone `SchauderBasis` `(e_n)_{n : ℕ}` of `JamesSpace 𝕜 p`. -/
def schauderBasis : SchauderBasis 𝕜 (JamesSpace 𝕜 p) where
  basis := basisVec 𝕜 p
  coord := coordCLM 𝕜 p
  ortho i j := by simp [Pi.single_apply]
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact tendsto_prefix_sum 𝕜 p x

/-- The `n`-th element of `schauderBasis 𝕜 p` is `basisVec 𝕜 p n`. -/
@[simp] theorem schauderBasis_apply (n : ℕ) : schauderBasis 𝕜 p n = basisVec 𝕜 p n := (rfl)

/-- The biorthogonal functionals of `schauderBasis 𝕜 p` are `coordCLM 𝕜 p`. -/
@[simp]
theorem schauderBasis_coord : (schauderBasis 𝕜 p).coord = coordCLM 𝕜 p := by
  ext n x; rfl

/-- Evaluation of the `n`-th biorthogonal functional of `schauderBasis 𝕜 p` at `x`. -/
theorem schauderBasis_coord_apply (n : ℕ) (x : JamesSpace 𝕜 p) :
    (schauderBasis 𝕜 p).coord n x = x n := (rfl)

/-- Each initial basis projection on `JamesSpace 𝕜 p` is contractive (`‖P_n‖ ≤ 1`). -/
theorem norm_schauderBasis_proj_le_one (n : ℕ) : ‖(schauderBasis 𝕜 p).proj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [SchauderBasis.proj_apply, one_mul]; exact norm_prefix_le_norm 𝕜 p x n

/-- `JamesSpace 𝕜 p` is infinite-dimensional. -/
theorem not_finiteDimensional : ¬ FiniteDimensional 𝕜 (JamesSpace 𝕜 p) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite (schauderBasis 𝕜 p)
    (schauderBasis 𝕜 p).linearIndependent

/-- `JamesSpace 𝕜 p` is a nontrivial normed space. -/
instance : Nontrivial (JamesSpace 𝕜 p) :=
  ⟨0, basisVec 𝕜 p 0, fun h ↦ by simpa using congrArg norm h⟩

/-! ### Section 4: Shifts, hyperplane isomorphism, and Fredholm index -/

/-- The **isometric right shift** on `JamesSpace 𝕜 p`, sending `(x_0, x_1, …)` to
`(0, x_0, x_1, …)`. -/
def rightShiftLI : JamesSpace 𝕜 p →ₗᵢ[𝕜] JamesSpace 𝕜 p where
  toFun x :=
    { toFun := shiftRightSeq x
      tendsto_zero := Metric.tendsto_atTop.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 x.tendsto_zero ε hε
        exact ⟨N + 1, fun n hn ↦ by cases n with | zero => omega | succ m => exact hN m (by omega)⟩
      varENorm_lt_top := by
        change varENorm p (shiftRightSeq x.toFun) < ⊤
        rw [varENorm_shiftRightSeq (p_pos (p := p)) x.tendsto_zero]; exact x.varENorm_lt_top }
  map_add' x y := ext fun n ↦ by cases n <;> simp [shiftRightSeq]
  map_smul' c x := ext fun n ↦ by cases n <;> simp [shiftRightSeq]
  norm_map' x := by
    rw [norm_def, norm_def]
    change (varENorm p (shiftRightSeq x.toFun)).toReal = (varENorm p x.toFun).toReal
    rw [varENorm_shiftRightSeq (p_pos (p := p)) x.tendsto_zero]

/-- Continuous linear map wrapper for the isometric right shift on `JamesSpace 𝕜 p`. -/
def rightShift : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p :=
  (rightShiftLI 𝕜 p).toContinuousLinearMap

/-- Zeroth coordinate of `rightShift 𝕜 p x` is `0`. -/
@[simp] theorem rightShift_apply_zero (x : JamesSpace 𝕜 p) : rightShift 𝕜 p x 0 = 0 := (rfl)

/-- `(n + 1)`-st coordinate of `rightShift 𝕜 p x` is `x n`. -/
@[simp] theorem rightShift_apply_succ (x : JamesSpace 𝕜 p) (n : ℕ) :
    rightShift 𝕜 p x (n + 1) = x n := (rfl)

/-- The right shift `rightShift 𝕜 p` is isometric. -/
@[simp] theorem norm_rightShift_apply (x : JamesSpace 𝕜 p) : ‖rightShift 𝕜 p x‖ = ‖x‖ :=
  (rightShiftLI 𝕜 p).norm_map x

/-- The **left shift** on `JamesSpace 𝕜 p`, sending `(x_0, x_1, x_2, …)` to `(x_1, x_2, …)`. -/
def leftShift : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        { toFun := fun n ↦ x (n + 1)
          tendsto_zero := x.tendsto_zero.comp (tendsto_add_atTop_nat 1)
          varENorm_lt_top := by
            have h0 : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 0) :=
              x.tendsto_zero.comp (tendsto_add_atTop_nat 1)
            have hrel : shiftRightSeq (fun n ↦ x (n + 1)) = ⇑(x - x 0 • basisVec 𝕜 p 0) := by
              ext n; cases n <;> simp [shiftRightSeq, basisVec_apply]
            rw [← varENorm_shiftRightSeq (p_pos (p := p)) h0, hrel]
            exact (x - x 0 • basisVec 𝕜 p 0).varENorm_lt_top }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    2 (fun x ↦ by
      have h0 : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 0) :=
        x.tendsto_zero.comp (tendsto_add_atTop_nat 1)
      have hrel : shiftRightSeq (fun n ↦ x (n + 1)) = ⇑(x - x 0 • basisVec 𝕜 p 0) := by
        ext n; cases n <;> simp [shiftRightSeq, basisVec_apply]
      change (varENorm p (fun n ↦ x (n + 1))).toReal ≤ 2 * ‖x‖
      rw [← varENorm_shiftRightSeq (p_pos (p := p)) h0, hrel, ← norm_def]
      calc ‖x - x 0 • basisVec 𝕜 p 0‖
          ≤ ‖x‖ + ‖x 0 • basisVec 𝕜 p 0‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x 0‖ := by rw [norm_smul, norm_basisVec, mul_one]
        _ ≤ ‖x‖ + ‖x‖ := add_le_add le_rfl (coord_norm_le_norm x 0)
        _ = 2 * ‖x‖ := (two_mul ‖x‖).symm)

/-- Coordinate evaluation of `leftShift 𝕜 p x` at `n`. -/
@[simp] theorem leftShift_apply (x : JamesSpace 𝕜 p) (n : ℕ) : leftShift 𝕜 p x n = x (n + 1) :=
  (rfl)

/-- The left shift is a left inverse of the right shift on `JamesSpace 𝕜 p`. -/
@[simp]
theorem leftShift_comp_rightShift :
    (leftShift 𝕜 p).comp (rightShift 𝕜 p) = ContinuousLinearMap.id 𝕜 (JamesSpace 𝕜 p) := by
  ext x n; simp

/-- Applying `rightShift` after `leftShift` removes the zeroth coordinate `x 0 • e_0`. -/
theorem rightShift_comp_leftShift_apply (x : JamesSpace 𝕜 p) :
    rightShift 𝕜 p (leftShift 𝕜 p x) = x - x 0 • basisVec 𝕜 p 0 := by
  ext n; cases n <;> simp [basisVec_apply]

/-- **Hyperplane isomorphism**: `JamesSpace 𝕜 p` is isomorphic to `JamesSpace 𝕜 p × 𝕜` via
`x ↦ (leftShift x, x 0)` with inverse `(y, c) ↦ rightShift y + c • e_0`. -/
def prodEquiv : JamesSpace 𝕜 p ≃L[𝕜] JamesSpace 𝕜 p × 𝕜 :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((leftShift 𝕜 p).prod (coordCLM 𝕜 p 0))
    ((rightShift 𝕜 p).comp (ContinuousLinearMap.fst 𝕜 (JamesSpace 𝕜 p) 𝕜) +
      (ContinuousLinearMap.snd 𝕜 (JamesSpace 𝕜 p) 𝕜).smulRight (basisVec 𝕜 p 0))
    (ContinuousLinearMap.ext fun ⟨y, c⟩ ↦ Prod.ext (ext fun n ↦ by simp) (by simp))
    (ContinuousLinearMap.ext fun x ↦ ext fun n ↦ by cases n <;> simp)

/-- Forward formula for the hyperplane isomorphism `prodEquiv 𝕜 p`. -/
@[simp]
theorem prodEquiv_apply (x : JamesSpace 𝕜 p) : prodEquiv 𝕜 p x = (leftShift 𝕜 p x, x 0) :=
  Prod.ext rfl rfl

/-- Inverse formula for the hyperplane isomorphism `(prodEquiv 𝕜 p).symm`. -/
@[simp]
theorem prodEquiv_symm_apply (y : JamesSpace 𝕜 p) (c : 𝕜) :
    (prodEquiv 𝕜 p).symm (y, c) = rightShift 𝕜 p y + c • basisVec 𝕜 p 0 := (rfl)

/-- The left shift on `JamesSpace 𝕜 p` is Fredholm of index `1`. -/
theorem isFredholm_leftShift : (leftShift 𝕜 p).IsFredholm ∧ (leftShift 𝕜 p).index = 1 := by
  have hsurj : Function.Surjective (leftShift 𝕜 p) := fun y ↦
    ⟨rightShift 𝕜 p y, by ext n; simp⟩
  have hker : LinearMap.ker (leftShift 𝕜 p).toLinearMap =
      Submodule.span 𝕜 {basisVec 𝕜 p 0} := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x 0, ext fun n ↦ ?_⟩
      cases n with
      | zero => simp
      | succ m =>
        have hm := DFunLike.congr_fun hx m
        simp only [leftShift_apply, zero_apply] at hm
        simp [hm]
    · rintro ⟨c, rfl⟩
      ext n
      simp
  have hfin_ker : FiniteDimensional 𝕜 (LinearMap.ker (leftShift 𝕜 p).toLinearMap) := by
    rw [hker]; infer_instance
  have hcoker :
      FiniteDimensional 𝕜 (JamesSpace 𝕜 p ⧸ LinearMap.range (leftShift 𝕜 p).toLinearMap) := by
    rw [LinearMap.range_eq_top.2 hsurj]; infer_instance
  have hFred : (leftShift 𝕜 p).IsFredholm :=
    ContinuousLinearMap.IsFredholm.of_finite_ker_coker _ hfin_ker hcoker
  have hind : (leftShift 𝕜 p).index = 1 := by
    have hne : basisVec 𝕜 p 0 ≠ 0 := fun h ↦ by
      have := congrArg (fun z : JamesSpace 𝕜 p ↦ z 0) h; simp at this
    have hdim : Module.finrank 𝕜 (LinearMap.ker (leftShift 𝕜 p).toLinearMap) = 1 := by
      rw [hker, finrank_span_singleton hne]
    rw [(leftShift 𝕜 p).index_of_surjective hsurj, hdim]; rfl
  exact ⟨hFred, hind⟩

/-- The right shift on `JamesSpace 𝕜 p` is Fredholm of index `-1`. -/
theorem isFredholm_rightShift : (rightShift 𝕜 p).IsFredholm ∧ (rightShift 𝕜 p).index = -1 := by
  have hLR := leftShift_comp_rightShift 𝕜 p
  have hL := isFredholm_leftShift 𝕜 p
  have hFredR : (rightShift 𝕜 p).IsFredholm := by
    refine ContinuousLinearMap.IsFredholm.of_finite_ker_coker _ ?_ ?_
    · have hinj : Function.Injective (rightShift 𝕜 p).toLinearMap := by
        intro x y hxy
        exact ext fun n ↦ by
          have hn := DFunLike.congr_fun hxy (n + 1)
          simpa using hn
      rw [LinearMap.ker_eq_bot.2 hinj]
      infer_instance
    · let G : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p × 𝕜 :=
        (ContinuousLinearMap.id 𝕜 (JamesSpace 𝕜 p)).prod (0 : JamesSpace 𝕜 p →L[𝕜] 𝕜)
      have hR_eq : rightShift 𝕜 p =
          ((prodEquiv 𝕜 p).symm : JamesSpace 𝕜 p × 𝕜 →L[𝕜] JamesSpace 𝕜 p).comp G := by
        ext x n; simp [G]
      have hG_coker :
          FiniteDimensional 𝕜 ((JamesSpace 𝕜 p × 𝕜) ⧸ LinearMap.range G.toLinearMap) := by
        have hrangeG : LinearMap.range G.toLinearMap =
            LinearMap.ker (LinearMap.snd 𝕜 (JamesSpace 𝕜 p) 𝕜) := by
          ext ⟨y, c⟩
          simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, G,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, _root_.zero_apply,
            Prod.mk.injEq, LinearMap.mem_ker, LinearMap.snd_apply]
          exact ⟨fun ⟨_, _, hc⟩ ↦ hc.symm, fun hc ↦ ⟨y, rfl, hc.symm⟩⟩
        rw [hrangeG]
        exact LinearEquiv.finiteDimensional
          (LinearMap.quotKerEquivOfSurjective (LinearMap.snd 𝕜 (JamesSpace 𝕜 p) 𝕜)
            Prod.snd_surjective).symm
      rw [hR_eq, ContinuousLinearMap.toLinearMap_comp,
        ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearMap.range_comp]
      exact (Submodule.Quotient.equiv _ _ (prodEquiv 𝕜 p).symm.toLinearEquiv rfl).finiteDimensional
  have hindR : (rightShift 𝕜 p).index = -1 := by
    have hcomp : ((leftShift 𝕜 p).comp (rightShift 𝕜 p)).index =
        (leftShift 𝕜 p).index + (rightShift 𝕜 p).index := by
      simpa only [ContinuousLinearMap.index_def, ContinuousLinearMap.toLinearMap_comp] using
        hL.1.index_comp hFredR
    rw [hLR, ContinuousLinearMap.index_id, hL.2] at hcomp; omega
  exact ⟨hFredR, hindR⟩

/-- **Existence of Fredholm operators of every integer index**: for every `k : ℤ`, there exists a
Fredholm endomorphism `U : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p` with `U.index = k`. -/
theorem exists_isFredholm_index_eq (k : ℤ) :
    ∃ U : JamesSpace 𝕜 p →L[𝕜] JamesSpace 𝕜 p, U.IsFredholm ∧ U.index = k := by
  cases k with
  | ofNat n =>
    refine ⟨(leftShift 𝕜 p) ^ n, (isFredholm_leftShift 𝕜 p).1.pow n, ?_⟩
    rw [ContinuousLinearMap.index_pow _ (isFredholm_leftShift 𝕜 p).1 n,
      (isFredholm_leftShift 𝕜 p).2]; simp
  | negSucc n =>
    refine ⟨(rightShift 𝕜 p) ^ (n + 1), (isFredholm_rightShift 𝕜 p).1.pow (n + 1), ?_⟩
    rw [ContinuousLinearMap.index_pow _ (isFredholm_rightShift 𝕜 p).1 (n + 1),
      (isFredholm_rightShift 𝕜 p).2]; omega

end Basis

end JamesSpace

end SequenceSpace

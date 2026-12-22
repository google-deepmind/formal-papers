module

public import PaperLib.Algebra.ContinuedFractions.BorelBernstein
public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Algebra.ContinuedFractions.Luczak
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Rankin Tail-Union Cylinder Sums and Hausdorff Dimension `1 / 2` Upper Bounds

Reusable covering and Rankin-trick cylinder-sum machinery on `(0, 1)` for continued-fraction
partial quotients `GenContFract.cfDigit x n`:

* **Finite prefix extensions (`GenContFract.extendTuple`)**: `1`-indexed extension of
  `σ : Fin m → ℕ` to `ℕ → ℕ`, with continuant denominator lower bound
  `∏ i, (σ i : ℝ) ≤ cfDenSeq (extendTuple σ) m`.
* **Tail-union diameter and membership (`GenContFract.ediam_cylinderTailUnion_le`,
  `GenContFract.mem_cylinderTailUnion_of_irrational`)**: diameter bound
  `Metric.ediam (cylinderTailUnion a n M) ≤ ENNReal.ofReal (1 / (M * q_n^2))` and irrational
  membership characterization.
* **Rankin tail-union sums (`GenContFract.rankin_tailUnion_sum`)**: upper bound on
  `∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m, Metric.ediam (cylinderTailUnion (extendTuple σ) m c) ^ t`
  for `1 < M₀` and `0 ≤ α * t ≤ 1`.
* **Fast-growth `1 / 2` upper bound (`GenContFract.dimH_le_half_of_subset_tendsto_div`)**:
  `dimH E ≤ 1 / 2` whenever `(1 / n) ∑_{k=1}^n log (cfDigit x k) → ∞` on `E ⊆ (0, 1)`.

## Main declarations

* `GenContFract.extendTuple`, `GenContFract.extendTuple_def`, `GenContFract.extendTuple_pos`,
  `GenContFract.extendTuple_apply`, `GenContFract.cfDenSeq_extendTuple_ge_prod`.
* `GenContFract.ediam_cylinderTailUnion_le`, `GenContFract.mem_cylinderTailUnion_of_irrational`,
  `GenContFract.irrational_of_one_le_all`,
  `GenContFract.sum_log_cfDigit_eventually_const_of_not_irrational`.
* `GenContFract.dimH_le_of_finset_cover`, `GenContFract.rankin_tailUnion_sum`,
  `GenContFract.dimH_le_half_of_forall_subset_frequently_pow_le`,
  `GenContFract.dimH_le_half_of_subset_tendsto_div`.

## References

* Lulu Fang, Lei Shang, Min Wu, *On upper and lower fast Knintchine spectra of continued
  fractions*, arXiv:2110.00787 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

section PrefixAndCylinderHelpers

/-- Extend a length-`m` tuple `σ : Fin m → ℕ` to a `1`-indexed sequence `ℕ → ℕ` (taking `1` outside
`1 ≤ j ≤ m`). -/
def extendTuple {m : ℕ} (σ : Fin m → ℕ) (j : ℕ) : ℕ :=
  if hj : 1 ≤ j ∧ j ≤ m then σ ⟨j - 1, by omega⟩ else 1

/-- Definitional unfolding of `GenContFract.extendTuple`. -/
theorem extendTuple_def {m : ℕ} (σ : Fin m → ℕ) (j : ℕ) :
    extendTuple σ j = if hj : 1 ≤ j ∧ j ≤ m then σ ⟨j - 1, by omega⟩ else 1 :=
  rfl

/-- Positivity of `GenContFract.extendTuple` when all tuple entries are `≥ 1`. -/
theorem extendTuple_pos {m : ℕ} {σ : Fin m → ℕ} (hσ : ∀ i, 1 ≤ σ i) (j : ℕ) :
    1 ≤ extendTuple σ j := by
  dsimp only [extendTuple]
  split_ifs
  · exact hσ _
  · exact le_rfl

/-- Evaluation of `GenContFract.extendTuple` on indices `1 ≤ j ≤ m`. -/
@[simp, grind =]
theorem extendTuple_apply {m : ℕ} (σ : Fin m → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    extendTuple σ j = σ ⟨j - 1, by omega⟩ := by
  simp [extendTuple, hj1, hjm]

private lemma prod_extendTuple {m : ℕ} (σ : Fin m → ℕ) :
    (∏ j ∈ Finset.Icc 1 m, extendTuple σ j) = ∏ i : Fin m, σ i := by
  refine Finset.prod_bij
    (fun j hj ↦ ⟨j - 1, by have h := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h₁ := Finset.mem_Icc.mp hj₁
      have h₂ := Finset.mem_Icc.mp hj₂
      have hval : j₁ - 1 = j₂ - 1 := Fin.ext_iff.mp h
      omega)
    (fun i _ ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun j hj ↦ by
      have h := Finset.mem_Icc.mp hj
      exact extendTuple_apply σ h.1 h.2)

/-- Continuant denominator lower bound `∏ i, (σ i : ℝ) ≤ cfDenSeq (extendTuple σ) m`. -/
theorem cfDenSeq_extendTuple_ge_prod {m : ℕ} (σ : Fin m → ℕ) :
    (∏ i : Fin m, (σ i : ℝ)) ≤ cfDenSeq (extendTuple σ) m := by
  have hpos : ∀ j < m, (0 : ℝ) ≤ (extendTuple σ (j + 1) : ℝ) := fun j _ ↦ Nat.cast_nonneg _
  have hprod := prod_le_cfDen (b := fun j ↦ (extendTuple σ (j + 1) : ℝ)) hpos
  have hden : (cfDenSeq (extendTuple σ) m : ℝ) =
      cfDen (fun j ↦ (extendTuple σ (j + 1) : ℝ)) m := by
    rw [cfDenSeq_natCast_eq_continuant (R := ℝ), cfDen_eq_continuant]
  have hcast : (∏ i : Fin m, (σ i : ℝ)) =
      ∏ j ∈ Finset.range m, (extendTuple σ (j + 1) : ℝ) := by
    have hnat := congrArg (Nat.cast : ℕ → ℝ) (prod_extendTuple σ)
    push_cast at hnat
    rw [← hnat, ← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]
  rw [hcast, hden]
  exact hprod

private lemma ediam_cylinderTailUnion {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    Metric.ediam (cylinderTailUnion a n M) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hgap : (1 / (M : ℝ)) /
      (((cfDenSeq a n : ℝ) + (1 / (M : ℝ)) * (cfDenPrev a n : ℝ)) * (cfDenSeq a n : ℝ)) =
      1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
    field_simp [hMpos.ne', hq.ne',
      (by nlinarith : (M : ℝ) * cfDenSeq a n + cfDenPrev a n ≠ 0),
      (by positivity : (cfDenSeq a n : ℝ) + 1 / (M : ℝ) * cfDenPrev a n ≠ 0)]
  have hsub := cylinderParamEval_sub ha le_rfl (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
  rw [sub_zero, zero_mul, add_zero] at hsub
  rcases Nat.even_or_odd n with he | ho
  · rw [cylinderTailUnion_of_even ha he hM, Real.ediam_Ioc]
    rw [he.neg_one_pow, one_mul] at hsub
    rw [hsub, hgap]
  · rw [cylinderTailUnion_of_odd ha ho hM, Real.ediam_Ico]
    rw [ho.neg_one_pow, neg_one_mul] at hsub
    have hneg : cylinderParamEval a n 0 - cylinderParamEval a n (1 / (M : ℝ)) =
        -(cylinderParamEval a n (1 / (M : ℝ)) - cylinderParamEval a n 0) := by ring
    rw [hneg, hsub, neg_div, neg_neg, hgap]

/-- Upper bound `Metric.ediam (cylinderTailUnion a n M) ≤ ENNReal.ofReal (1 / (M * q_n^2))`. -/
theorem ediam_cylinderTailUnion_le {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    Metric.ediam (cylinderTailUnion a n M) ≤
      ENNReal.ofReal (1 / ((M : ℝ) * (cfDenSeq a n : ℝ) ^ 2)) := by
  rw [ediam_cylinderTailUnion ha hM]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Membership of an irrational `x ∈ (0, 1)` in the tail union determined by its first `m`
partial quotients when `M ≤ cfDigit x (m + 1)`. -/
theorem mem_cylinderTailUnion_of_irrational {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) {m M : ℕ} (hm : 1 ≤ cfDigit x (m + 1)) (hM : M ≤ cfDigit x (m + 1)) :
    x ∈ cylinderTailUnion (extendTuple fun i : Fin m ↦ cfDigit x (i.val + 1)) m M := by
  rw [cylinderTailUnion_def]
  refine Set.mem_iUnion₂.mpr ⟨cfDigit x (m + 1), hM, ?_⟩
  let σ : Fin m → ℕ := fun i ↦ cfDigit x (i.val + 1)
  have ha : ∀ j, 1 ≤ j → j ≤ m + 1 →
      1 ≤ Function.update (extendTuple σ) (m + 1) (cfDigit x (m + 1)) j := by
    intro j hj1 hjm
    by_cases heq : j = m + 1
    · subst heq
      rw [Function.update_self]
      exact hm
    · rw [Function.update_of_ne heq]
      exact extendTuple_pos (fun i ↦ (irrational_iff_forall_one_le_cfDigit
        (Ioo_subset_Ico_self hx)).mp hirr (i.val + 1) (by omega)) j
  rw [mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx) hirr ha]
  intro k hk1 hkm
  by_cases heq : k = m + 1
  · subst heq
    rw [Function.update_self]
  · rw [Function.update_of_ne heq, extendTuple_apply σ hk1 (by omega)]
    simp only [σ, Nat.sub_add_cancel hk1]

/-- Irrationality of `x ∈ (0, 1)` when all partial quotients satisfy `1 ≤ cfDigit x n`. -/
theorem irrational_of_one_le_all {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∀ n : ℕ, 1 ≤ n → 1 ≤ cfDigit x n) : Irrational x :=
  (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mpr h

/-- For a rational `x ∈ (0, 1)`, the partial sum `∑ k ∈ Icc 1 n, log (cfDigit x k)` is eventually
constant. -/
theorem sum_log_cfDigit_eventually_const_of_not_irrational {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hrat : ¬ Irrational x) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) = C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_cfDigit_eq_zero_of_not_irrational
    (Ioo_subset_Ico_self hx) hrat)
  refine ⟨∑ k ∈ Finset.Icc 1 N, Real.log (cfDigit x k),
    eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun k hk hkn ↦ ?_]
  simp only [Finset.mem_Icc, not_and, not_le] at hk hkn
  rw [hN k (by omega), Nat.cast_zero, Real.log_zero]

end PrefixAndCylinderHelpers

section RankinCovering

/-- Hausdorff dimension upper bound from a sequence of finite covers with mesh `r k → 0` and
`d`-dimensional diameter sum at most `1`. -/
theorem dimH_le_of_finset_cover {ι : ℕ → Type*} [∀ k, Countable (ι k)]
    {S : Set ℝ} {d : ℝ} (hd : 0 < d) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (I : ∀ k, Finset (ι k)) (U : ∀ k, ι k → Set ℝ)
    (hU : ∀ k, ∀ i ∈ I k, Metric.ediam (U k i) ≤ r k)
    (hcov : ∀ k, S ⊆ ⋃ i ∈ I k, U k i)
    (hsum : ∀ k, (∑ i ∈ I k, Metric.ediam (U k i) ^ d) ≤ 1) :
    dimH S ≤ ENNReal.ofReal d := by
  classical
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hd.le hr
    (fun k i ↦ if i ∈ I k then U k i else ∅) ENNReal.one_ne_top
    (fun k i ↦ by
      split_ifs with hi
      · exact hU k i hi
      · simp)
    (fun k x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hcov k hx)
      exact Set.mem_iUnion.mpr ⟨i, by simp [hi, hxi]⟩)
    (fun k ↦ ?_)
  have htsum : (∑' i : ι k, Metric.ediam (if i ∈ I k then U k i else ∅) ^ d) =
      ∑ i ∈ I k, Metric.ediam (U k i) ^ d := by
    rw [tsum_eq_sum (s := I k) fun i hi ↦ by simp [hi, ENNReal.zero_rpow_of_pos hd]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  exact htsum ▸ hsum k

private lemma tsum_prod_pi_nat (g : ℕ → ℝ≥0∞) :
    ∀ m : ℕ, (∑' σ : Fin m → ℕ, ∏ i : Fin m, g (σ i)) = (∑' n : ℕ, g n) ^ m
  | 0 => by
      have huniq : (∑' σ : Fin 0 → ℕ, ∏ i : Fin 0, g (σ i)) = 1 := by
        rw [tsum_eq_single Fin.elim0 fun σ hσ ↦
          False.elim (hσ (funext fun i ↦ Fin.elim0 i))]
        simp
      rw [huniq, pow_zero]
  | m + 1 => by
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℕ)
      rw [← e.tsum_eq]
      have hprod : (fun p : ℕ × (Fin m → ℕ) ↦ ∏ i : Fin (m + 1), g (e p i)) =
          fun p : ℕ × (Fin m → ℕ) ↦ g p.1 * ∏ i : Fin m, g (p.2 i) := by
        ext ⟨n, σ⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      rw [hprod, tsum_prod' (f := fun p : ℕ × (Fin m → ℕ) ↦ g p.1 * ∏ i : Fin m, g (p.2 i))]
      simp_rw [ENNReal.tsum_mul_left, tsum_prod_pi_nat g m, ENNReal.tsum_mul_right, pow_succ']

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun i hi ↦ (hf i hi).ne', Finset.sum_mul,
    Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi ↦ (Real.rpow_def_of_pos (hf i hi) p).symm

private lemma tsum_ofReal_rpow_le {ε : ℝ} (hε : 0 < ε) :
    (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-(1 + ε)))) ≤ ENNReal.ofReal (1 + 2 / ε) := by
  classical
  let f : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-(1 + ε)))
  let q : ℝ := Real.exp (-ε * Real.log 2)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, f k) ≤ (1 - ENNReal.ofReal q)⁻¹ := by
    intro N
    let M : ℕ := Nat.log 2 (N + 1) + 1
    have hmaps : ∀ k ∈ Finset.range N, Nat.log 2 (k + 1) ∈ Finset.range M := fun k hk ↦ by
      have hkN := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ m ∈ Finset.range M,
        (∑ k ∈ (Finset.range N).filter (fun k ↦ Nat.log 2 (k + 1) = m), f k) ≤
          (ENNReal.ofReal q) ^ m := by
      intro m _
      let F := (Finset.range N).filter (fun k ↦ Nat.log 2 (k + 1) = m)
      have hF_sub : F ⊆ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1) := by
        intro k hk
        have hkm : Nat.log 2 (k + 1) = m := (Finset.mem_filter.mp hk).2
        have h1 : 2 ^ m ≤ k + 1 := hkm ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
        have h2 : k + 1 < 2 ^ (m + 1) := hkm ▸ Nat.lt_pow_succ_log_self one_lt_two (k + 1)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcard : F.card ≤ 2 ^ m := by
        have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 Nat.zero_lt_two
        have h2m2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ m)
        exact (Finset.card_le_card hF_sub).trans (by rw [Nat.card_Ico]; omega)
      have hterm : ∀ k ∈ F, f k ≤ ENNReal.ofReal ((2 : ℝ) ^ (-m : ℤ) * q ^ m) := by
        intro k hk
        have hkm : Nat.log 2 (k + 1) = m := (Finset.mem_filter.mp hk).2
        have h1 : (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (hkm ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero k) : 2 ^ m ≤ k + 1)
        refine ENNReal.ofReal_le_ofReal ?_
        have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(1 + ε)) ≤ ((2 : ℝ) ^ m) ^ (-(1 + ε)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        refine hrpow.trans_eq ?_
        rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
        have hqpow : q ^ m = Real.exp (-ε * (m : ℝ) * Real.log 2) := by
          dsimp only [q]
          rw [← Real.exp_natCast_mul]
          ring_nf
        have h2pow : (2 : ℝ) ^ (-m : ℤ) = Real.exp (-(m : ℝ) * Real.log 2) := by
          rw [← Real.rpow_intCast 2 (-m), Real.rpow_def_of_pos (by norm_num)]
          simp [mul_comm]
        rw [hqpow, h2pow, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      calc (∑ k ∈ F, f k)
          ≤ ∑ _k ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-m : ℤ) * q ^ m) := Finset.sum_le_sum hterm
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-m : ℤ) * q ^ m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-m : ℤ) * q ^ m) := by
              gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ m * ((2 : ℝ) ^ (-m : ℤ) * q ^ m)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              simp
        _ = (ENNReal.ofReal q) ^ m := by
              have hcancel : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m : ℤ) = 1 := by
                rw [← Real.rpow_natCast 2 m, ← Real.rpow_intCast 2 (-m),
                  ← Real.rpow_add (by norm_num)]
                simp
              rw [← mul_assoc, hcancel, one_mul, ENNReal.ofReal_pow hq_pos.le]
    calc (∑ m ∈ Finset.range M,
          ∑ k ∈ (Finset.range N).filter (fun k ↦ Nat.log 2 (k + 1) = m), f k)
        ≤ ∑ m ∈ Finset.range M, (ENNReal.ofReal q) ^ m := Finset.sum_le_sum hfiber
      _ ≤ ∑' m : ℕ, (ENNReal.ofReal q) ^ m := sum_le_tsum _
      _ = (1 - ENNReal.ofReal q)⁻¹ := ENNReal.tsum_geometric _
  have htsum_le : (∑' k : ℕ, f k) ≤ (1 - ENNReal.ofReal q)⁻¹ :=
    le_of_tendsto (ENNReal.tendsto_nat_tsum f) (Eventually.of_forall hpart)
  refine htsum_le.trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_pos.le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_ge : 1 + ε * Real.log 2 ≤ Real.exp (ε * Real.log 2) := by
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have hq_le : q ≤ (1 + ε * Real.log 2)⁻¹ := by
    have hq_inv : q = (Real.exp (ε * Real.log 2))⁻¹ := by
      dsimp only [q]
      rw [← Real.exp_neg]
      ring_nf
    rw [hq_inv]
    exact inv_anti₀ (by positivity) hexp_ge
  have h1q_ge : (ε * Real.log 2) / (1 + ε * Real.log 2) ≤ 1 - q := by
    have h1 : (ε * Real.log 2) / (1 + ε * Real.log 2) = 1 - (1 + ε * Real.log 2)⁻¹ := by
      field_simp [show 1 + ε * Real.log 2 ≠ 0 by positivity]
      ring
    linarith
  have hinv_le : (1 - q)⁻¹ ≤ 1 + 1 / (ε * Real.log 2) := by
    have h2 : ((ε * Real.log 2) / (1 + ε * Real.log 2))⁻¹ = 1 + 1 / (ε * Real.log 2) := by
      field_simp [show ε * Real.log 2 ≠ 0 by positivity]
      ring
    exact (inv_anti₀ (by positivity) h1q_ge).trans_eq h2
  have h2eps : 1 / (ε * Real.log 2) ≤ 2 / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]
    nlinarith
  linarith

/-- Rankin-trick bound on `∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m, ediam (cylinderTailUnion ...) ^ t`
for `1 < M₀` and `0 ≤ α * t ≤ 1`. -/
theorem rankin_tailUnion_sum {m : ℕ} (hm : 1 ≤ m) {M₀ A α t : ℝ}
    (hM₀ : 1 < M₀) (hA : 0 ≤ A) (ht0 : 0 < t) (htα : α * t ≤ 1)
    (cutoff : (Fin m → ℕ) → ℕ)
    (hcut_pos : ∀ σ : Fin m → ℕ, (∀ i, 1 ≤ σ i) → (∏ i, (σ i : ℝ)) ≤ M₀ → 1 ≤ cutoff σ)
    (hcut_bound : ∀ σ : Fin m → ℕ, (∀ i, 1 ≤ σ i) → (∏ i, (σ i : ℝ)) ≤ M₀ →
      1 / ((cutoff σ : ℝ) * (∏ i, (σ i : ℝ)) ^ 2) ≤ A * (∏ i, (σ i : ℝ)) ^ (-α)) :
    (∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m,
        Metric.ediam (cylinderTailUnion (extendTuple σ) m (cutoff σ)) ^ t) ≤
      ENNReal.ofReal
        (A ^ t * M₀ ^ (1 - α * t) * (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m) := by
  classical
  have hlogM₀ : 0 < Real.log M₀ := Real.log_pos hM₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ε' : ℝ := (m : ℝ) / Real.log M₀
  have hε' : 0 < ε' := div_pos hm_pos hlogM₀
  let g : ℕ → ℝ≥0∞ := fun k ↦ if 1 ≤ k then ENNReal.ofReal ((k : ℝ) ^ (-(1 + ε'))) else 0
  have hterm_le : ∀ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m,
      Metric.ediam (cylinderTailUnion (extendTuple σ) m (cutoff σ)) ^ t ≤
        ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) * ∏ i : Fin m, g (σ i) := by
    intro σ hσ
    have hσ_mem := (Nat.mem_boundedProdTuples_floor_iff (by linarith)).mp hσ
    let P : ℝ := ∏ i : Fin m, (σ i : ℝ)
    have hP_ge1 : 1 ≤ P := by
      dsimp only [P]
      exact_mod_cast (Finset.one_le_prod fun i _ ↦ hσ_mem.1 i : 1 ≤ ∏ i : Fin m, σ i)
    have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge1
    have hP_le : P ≤ M₀ := hσ_mem.2
    have ha_pos : ∀ k, 1 ≤ k → k ≤ m → 1 ≤ extendTuple σ k := fun k _ _ ↦
      extendTuple_pos hσ_mem.1 k
    have hcut1 := hcut_pos σ hσ_mem.1 hP_le
    have hcutb := hcut_bound σ hσ_mem.1 hP_le
    have hq_ge := cfDenSeq_extendTuple_ge_prod σ
    have hcut_rpos : (0 : ℝ) < cutoff σ := Nat.cast_pos.mpr hcut1
    have hed1 : 1 / ((cutoff σ : ℝ) * (cfDenSeq (extendTuple σ) m : ℝ) ^ 2) ≤ A * P ^ (-α) := by
      calc 1 / ((cutoff σ : ℝ) * (cfDenSeq (extendTuple σ) m : ℝ) ^ 2)
          ≤ 1 / ((cutoff σ : ℝ) * P ^ 2) :=
              one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ A * P ^ (-α) := hcutb
    have hed_rpow : Metric.ediam (cylinderTailUnion (extendTuple σ) m (cutoff σ)) ^ t ≤
        ENNReal.ofReal (A ^ t * P ^ (-α * t)) := by
      refine (ENNReal.rpow_le_rpow
        ((ediam_cylinderTailUnion_le ha_pos hcut1).trans (ENNReal.ofReal_le_ofReal hed1))
        ht0.le).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le,
        Real.mul_rpow hA (Real.rpow_nonneg hP_pos.le _), ← Real.rpow_mul hP_pos.le]
    have hrankin : P ^ (-α * t) ≤ M₀ ^ (1 - α * t) * Real.exp m * P ^ (-(1 + ε')) := by
      have hexp_ge : 1 ≤ (M₀ / P) ^ (1 - α * t + ε') :=
        Real.one_le_rpow ((one_le_div hP_pos).mpr hP_le) (by linarith)
      have hsplit : (M₀ / P) ^ (1 - α * t + ε') =
          M₀ ^ (1 - α * t) * M₀ ^ ε' * P ^ (-(1 - α * t + ε')) := by
        rw [Real.div_rpow (by linarith) hP_pos.le, Real.rpow_add (by linarith),
          Real.rpow_neg hP_pos.le]
        ring
      have hMε' : M₀ ^ ε' = Real.exp m := by
        rw [Real.rpow_def_of_pos (by linarith)]
        congr 1
        dsimp only [ε']
        field_simp [hlogM₀.ne']
      rw [hsplit, hMε'] at hexp_ge
      calc P ^ (-α * t)
          = P ^ (-α * t) * 1 := (mul_one _).symm
        _ ≤ P ^ (-α * t) * (M₀ ^ (1 - α * t) * Real.exp m * P ^ (-(1 - α * t + ε'))) :=
              mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hP_pos.le _)
        _ = M₀ ^ (1 - α * t) * Real.exp m * (P ^ (-α * t) * P ^ (-(1 - α * t + ε'))) := by ring
        _ = M₀ ^ (1 - α * t) * Real.exp m * P ^ (-(1 + ε')) := by
              rw [← Real.rpow_add hP_pos]
              ring_nf
    have hP_prod : P ^ (-(1 + ε')) = ∏ i : Fin m, (σ i : ℝ) ^ (-(1 + ε')) := by
      dsimp only [P]
      exact finset_prod_rpow_of_pos Finset.univ (fun i ↦ (σ i : ℝ))
        (fun i _ ↦ Nat.cast_pos.mpr (hσ_mem.1 i)) (-(1 + ε'))
    have hprod_eq : ENNReal.ofReal (A ^ t * (M₀ ^ (1 - α * t) * Real.exp m *
        ∏ i : Fin m, (σ i : ℝ) ^ (-(1 + ε')))) =
        ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) * ∏ i : Fin m, g (σ i) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity, mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by simp [g, hσ_mem.1 i]
    refine hed_rpow.trans ?_
    rw [← hprod_eq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [hP_prod] using hrankin
  have hg_sum : (∑' k : ℕ, g k) ≤ ENNReal.ofReal (1 + 2 * Real.log M₀ / m) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hg0 : g 0 = 0 := by simp [g]
    have hg_shift : (∑' k : ℕ, g (k + 1)) =
        ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ (-(1 + ε'))) := by
      refine tsum_congr fun k ↦ ?_
      simp [g]
    rw [hg0, zero_add, hg_shift]
    refine (tsum_ofReal_rpow_le hε').trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : 2 / ε' = 2 * Real.log M₀ / m := by
      dsimp only [ε']
      field_simp [hlogM₀.ne', hm_pos.ne']
    linarith
  calc (∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m,
        Metric.ediam (cylinderTailUnion (extendTuple σ) m (cutoff σ)) ^ t)
      ≤ ∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m,
          ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) * ∏ i : Fin m, g (σ i) :=
          Finset.sum_le_sum hterm_le
    _ = ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) *
          ∑ σ ∈ Nat.boundedProdTuples ⌊M₀⌋₊ m, ∏ i : Fin m, g (σ i) := by
          rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) *
          ∑' σ : Fin m → ℕ, ∏ i : Fin m, g (σ i) := by
          gcongr
          exact sum_le_tsum _
    _ = ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) * (∑' k : ℕ, g k) ^ m := by
          rw [tsum_prod_pi_nat]
    _ ≤ ENNReal.ofReal (A ^ t * M₀ ^ (1 - α * t) * Real.exp m) *
          ENNReal.ofReal (1 + 2 * Real.log M₀ / m) ^ m := by
          gcongr
    _ = ENNReal.ofReal
          (A ^ t * M₀ ^ (1 - α * t) * (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp_pow : Real.exp m * (1 + 2 * Real.log M₀ / m) ^ m =
              (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m := by
            rw [show (m : ℝ) = (m : ℝ) * 1 from (mul_one _).symm, Real.exp_natCast_mul, ← mul_pow]
            congr 1
            ring
          linear_combination A ^ t * M₀ ^ (1 - α * t) * hexp_pow

private lemma dimH_limsup_pow_le_half {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hKM : 2 * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(1 + ε))) ≤ (K : ℝ) ^ ε) :
    dimH {x ∈ Ioo (0 : ℝ) 1 |
      ∃ᶠ n in atTop, (K : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ)} ≤
      ENNReal.ofReal (1 / 2 + ε) := by
  classical
  let d : ℝ := 1 / 2 + ε
  have hd : 0 < d := by positivity
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK_gt1 : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (1 / (K : ℝ) ^ (2 * (k + 1)))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (K : ℝ) ^ (2 * (k + 1))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hK_gt1).comp
        (tendsto_atTop_mono (fun k ↦ by omega : ∀ k, k ≤ 2 * (k + 1)) tendsto_id)
    have hdiv0 : Tendsto (fun k : ℕ ↦ ((K : ℝ) ^ (2 * (k + 1)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have hcomp : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((K : ℝ) ^ (2 * (k + 1)))⁻¹)
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hdiv0
    rw [ENNReal.ofReal_zero] at hcomp
    simpa only [r, one_div] using hcomp
  let U : ℕ → (Σ m : ℕ, Fin m → ℕ) → Set ℝ := fun k p ↦
    if p.1 ≥ k + 1 ∧ (∀ i, 1 ≤ p.2 i) ∧ (K : ℝ) ^ p.1 ≤ ∏ i : Fin p.1, (p.2 i : ℝ)
    then cylinder (extendTuple p.2) p.1 else ∅
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hd.le hr_tend U
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ?_ ?_ ?_
  · rintro k ⟨m, σ⟩
    dsimp only [U]
    split_ifs with h
    · obtain ⟨hmk, hσ, hKm⟩ := h
      have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ extendTuple σ j := fun j _ _ ↦ extendTuple_pos hσ j
      rw [ediam_cylinder ha]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq : (K : ℝ) ^ m ≤ cfDenSeq (extendTuple σ) m :=
        hKm.trans (cfDenSeq_extendTuple_ge_prod σ)
      have hqp : 0 ≤ (cfDenPrev (extendTuple σ) m : ℝ) := Nat.cast_nonneg _
      have hK2 : (K : ℝ) ^ (2 * (k + 1)) ≤ (cfDenSeq (extendTuple σ) m : ℝ) ^ 2 := by
        calc (K : ℝ) ^ (2 * (k + 1))
            ≤ (K : ℝ) ^ (2 * m) := pow_le_pow_right₀ hK_gt1.le (by omega)
          _ = ((K : ℝ) ^ m) ^ 2 := by rw [pow_mul']
          _ ≤ (cfDenSeq (extendTuple σ) m : ℝ) ^ 2 := by gcongr
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · simp
  · intro k x ⟨hx, hfreq⟩
    have hirr : Irrational x := by
      refine irrational_of_one_le_all hx fun n hn ↦ ?_
      obtain ⟨m, hmn, _⟩ := (hfreq.and_eventually (eventually_ge_atTop n)).exists
      by_contra hlt
      have h0 : cfDigit x n = 0 := by omega
      obtain ⟨m', _, hm'⟩ := (hfreq.and_eventually (eventually_ge_atTop (max m n))).exists
      have hprod0' : ∏ j ∈ Finset.Icc 1 m', (cfDigit x j : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hn, (le_max_right m n).trans hm'⟩) (by simp [h0])
      linarith [pow_pos hK_pos m']
    obtain ⟨m, hmK, hmk⟩ := (hfreq.and_eventually (eventually_ge_atTop (k + 1))).exists
    let σ : Fin m → ℕ := fun i ↦ cfDigit x (i.val + 1)
    have hσ1 : ∀ i, 1 ≤ σ i := fun i ↦
      (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx)).mp hirr (i.val + 1) (by omega)
    have hprod_eq : (∏ i : Fin m, (σ i : ℝ)) = ∏ j ∈ Finset.Icc 1 m, (cfDigit x j : ℝ) := by
      have hnat : (∏ i : Fin m, σ i) = ∏ j ∈ Finset.Icc 1 m, cfDigit x j := by
        refine Finset.prod_bij (fun i _ ↦ i.val + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun j hj ↦ have hj' := Finset.mem_Icc.mp hj
            ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
          (fun _ _ ↦ rfl)
      exact_mod_cast hnat
    have hx_cyl : x ∈ cylinder (extendTuple σ) m := by
      refine mem_cylinder_of_cfDigit_eq (Ioo_subset_Ico_self hx)
        (fun j _ _ ↦ extendTuple_pos hσ1 j) fun j hj1 hjm ↦ ?_
      rw [extendTuple_apply σ hj1 hjm]
      dsimp only [σ]
      rw [Nat.sub_add_cancel hj1]
    have hcond : m ≥ k + 1 ∧ (∀ i, 1 ≤ σ i) ∧ (K : ℝ) ^ m ≤ ∏ i : Fin m, (σ i : ℝ) :=
      ⟨hmk, hσ1, by rw [hprod_eq]; exact hmK⟩
    refine Set.mem_iUnion.mpr ⟨⟨m, σ⟩, ?_⟩
    dsimp only [U]
    split_ifs with h
    · exact hx_cyl
    · exact absurd hcond h
  · intro k
    let g : ℕ → ℝ≥0∞ := fun n ↦ if 1 ≤ n then ENNReal.ofReal ((n : ℝ) ^ (-(1 + ε))) else 0
    have hg_sum : (∑' n : ℕ, g n) =
        ENNReal.ofReal (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(1 + ε))) := by
      have hs : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-(1 + ε))) := by
        have hs0 : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (1 + ε))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)
        refine (hs0.comp_injective Nat.succ_injective).congr fun j ↦ ?_
        dsimp only [Function.comp_def]
        rw [Real.rpow_neg (by positivity), Nat.cast_add_one]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs,
        tsum_eq_zero_add' CompleteLattice.summable]
      simp [g]
    rw [tsum_sigma']
    have hlayer : ∀ m : ℕ,
        (∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ d) ≤ ((1 / 2 : ℝ≥0∞)) ^ m := by
      intro m
      have hpt : ∀ σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ d ≤
          ENNReal.ofReal ((K : ℝ) ^ (-ε * (m : ℝ))) * ∏ i : Fin m, g (σ i) := by
        intro σ
        dsimp only [U]
        split_ifs with h
        · obtain ⟨_, hσ, hKm⟩ := h
          have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ extendTuple σ j :=
            fun j _ _ ↦ extendTuple_pos hσ j
          rw [ediam_cylinder ha]
          have hP_pos : 0 < ∏ i : Fin m, (σ i : ℝ) :=
            Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hσ i)
          have hq : ∏ i : Fin m, (σ i : ℝ) ≤ cfDenSeq (extendTuple σ) m :=
            cfDenSeq_extendTuple_ge_prod σ
          have hqp : 0 ≤ (cfDenPrev (extendTuple σ) m : ℝ) := Nat.cast_nonneg _
          have hed_le : 1 / ((cfDenSeq (extendTuple σ) m : ℝ) *
              ((cfDenSeq (extendTuple σ) m : ℝ) + (cfDenPrev (extendTuple σ) m : ℝ))) ≤
              (∏ i : Fin m, (σ i : ℝ)) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hP_pos.le, ← one_div, Real.rpow_two]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hrpow1 : ENNReal.ofReal ((∏ i : Fin m, (σ i : ℝ)) ^ (-2 : ℝ)) ^ d =
              ENNReal.ofReal ((∏ i : Fin m, (σ i : ℝ)) ^ (-(1 + 2 * ε))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le, ← Real.rpow_mul hP_pos.le]
            congr 2
            dsimp only [d]
            ring
          have hreal_le : (∏ i : Fin m, (σ i : ℝ)) ^ (-(1 + 2 * ε)) ≤
              (K : ℝ) ^ (-ε * (m : ℝ)) * ∏ i : Fin m, ((σ i : ℝ)) ^ (-(1 + ε)) := by
            have hsplit : (∏ i : Fin m, (σ i : ℝ)) ^ (-(1 + 2 * ε)) =
                (∏ i : Fin m, (σ i : ℝ)) ^ (-ε) * (∏ i : Fin m, (σ i : ℝ)) ^ (-(1 + ε)) := by
              rw [← Real.rpow_add hP_pos]
              ring_nf
            have h1 : (∏ i : Fin m, (σ i : ℝ)) ^ (-ε) ≤ (K : ℝ) ^ (-ε * (m : ℝ)) := by
              calc (∏ i : Fin m, (σ i : ℝ)) ^ (-ε)
                  ≤ ((K : ℝ) ^ m) ^ (-ε) :=
                      Real.rpow_le_rpow_of_nonpos (pow_pos hK_pos m) hKm (by linarith)
                _ = (K : ℝ) ^ (-ε * (m : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le, mul_comm]
            have h2 : (∏ i : Fin m, (σ i : ℝ)) ^ (-(1 + ε)) =
                ∏ i : Fin m, ((σ i : ℝ)) ^ (-(1 + ε)) :=
              finset_prod_rpow_of_pos Finset.univ (fun i ↦ (σ i : ℝ))
                (fun i _ ↦ Nat.cast_pos.mpr (hσ i)) (-(1 + ε))
            rw [hsplit, h2]
            exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ ↦ by positivity)
          have heq_prod : ENNReal.ofReal ((K : ℝ) ^ (-ε * (m : ℝ)) *
              ∏ i : Fin m, ((σ i : ℝ)) ^ (-(1 + ε))) =
              ENNReal.ofReal ((K : ℝ) ^ (-ε * (m : ℝ))) * ∏ i : Fin m, g (σ i) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
            congr 1
            exact Finset.prod_congr rfl fun i _ ↦ by simp [g, hσ i]
          refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hed_le) hd.le).trans ?_
          rw [hrpow1, ← heq_prod]
          exact ENNReal.ofReal_le_ofReal hreal_le
        · simp [ENNReal.zero_rpow_of_pos hd]
      calc (∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ d)
          ≤ ∑' σ : Fin m → ℕ, ENNReal.ofReal ((K : ℝ) ^ (-ε * (m : ℝ))) * ∏ i : Fin m, g (σ i) :=
              tsum_le_tsum hpt
        _ = ENNReal.ofReal ((K : ℝ) ^ (-ε * (m : ℝ))) * (∑' n : ℕ, g n) ^ m := by
              rw [ENNReal.tsum_mul_left, tsum_prod_pi_nat]
        _ = ENNReal.ofReal (((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(1 + ε))) / (K : ℝ) ^ ε) ^ m) := by
              rw [hg_sum, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [div_pow, ← Real.rpow_natCast ((K : ℝ) ^ ε) m, ← Real.rpow_mul hK_pos.le,
                div_eq_mul_inv, ← Real.rpow_neg hK_pos.le, mul_comm ((K : ℝ) ^ (-ε * (m : ℝ)))]
              ring_nf
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
              refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ m)
              rw [div_le_iff₀ (Real.rpow_pos_of_pos hK_pos ε)]
              linarith
        _ = ((1 / 2 : ℝ≥0∞)) ^ m := by
              rw [ENNReal.ofReal_pow (by norm_num), one_div,
                ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
    calc (∑' m : ℕ, ∑' σ : Fin m → ℕ, Metric.ediam (U k ⟨m, σ⟩) ^ d)
        ≤ ∑' m : ℕ, ((1 / 2 : ℝ≥0∞)) ^ m := tsum_le_tsum hlayer
      _ = 2 := by
          rw [ENNReal.tsum_geometric]
          norm_num

/-- Hausdorff dimension upper bound `dimH E ≤ 1 / 2` for sets `E ⊆ (0, 1)` such that for every
integer `K ≥ 2`, every `x ∈ E` satisfies `K ^ n ≤ ∏ k ∈ Icc 1 n, cfDigit x k` infinitely
often. -/
theorem dimH_le_half_of_forall_subset_frequently_pow_le {E : Set ℝ}
    (hE : ∀ K : ℕ, 2 ≤ K → E ⊆ {x ∈ Ioo (0 : ℝ) 1 |
      ∃ᶠ n in atTop, (K : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ)}) :
    dimH E ≤ 1 / 2 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h12]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let M : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(1 + (ε : ℝ)))
  obtain ⟨Kreal, hKreal⟩ :=
    ((tendsto_rpow_atTop hε_pos).eventually_ge_atTop (max (2 : ℝ) (2 * M))).and
      (eventually_ge_atTop (1 : ℝ)) |>.exists
  let K : ℕ := max 2 ⌈Kreal⌉₊
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hK_gt0 : (0 : ℝ) < Kreal := by linarith [hKreal.2]
  have hKK : Kreal ≤ (K : ℝ) := (Nat.le_ceil Kreal).trans (by exact_mod_cast le_max_right 2 _)
  have hKM : 2 * M ≤ (K : ℝ) ^ (ε : ℝ) :=
    ((le_max_right (2 : ℝ) (2 * M)).trans hKreal.1).trans
      (Real.rpow_le_rpow hK_gt0.le hKK hε_pos.le)
  calc dimH E
      ≤ dimH {x ∈ Ioo (0 : ℝ) 1 |
          ∃ᶠ n in atTop, (K : ℝ) ^ n ≤ ∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ)} :=
          dimH_mono (hE K hK2)
    _ ≤ ENNReal.ofReal (1 / 2 + (ε : ℝ)) := dimH_limsup_pow_le_half hK2 hε_pos hKM
    _ = ENNReal.ofReal (1 / 2) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by norm_num) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

/-- Hausdorff dimension upper bound `dimH E ≤ 1 / 2` for subsets `E ⊆ (0, 1)` on which the
geometric average `(∑ k ∈ Icc 1 n, log (cfDigit x k)) / n → ∞`. -/
theorem dimH_le_half_of_subset_tendsto_div {E : Set ℝ}
    (hE : E ⊆ {x ∈ Ioo (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / n) atTop atTop}) :
    dimH E ≤ 1 / 2 := by
  refine dimH_le_half_of_forall_subset_frequently_pow_le fun K _ x hx ↦ ?_
  obtain ⟨hx01, hxtend⟩ := hE hx
  refine ⟨hx01, ?_⟩
  have hirr : Irrational x := by
    by_contra hrat
    obtain ⟨C, hC⟩ := sum_log_cfDigit_eventually_const_of_not_irrational hx01 hrat
    have htend0 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / n)
        atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).congr'
        (hC.mono fun n hn ↦ by dsimp only; rw [hn])
    exact not_tendsto_atTop_of_tendsto_nhds htend0 hxtend
  have ha1 : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k :=
    (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx01)).mp hirr
  refine ((hxtend.eventually_ge_atTop (Real.log K)).and (eventually_ge_atTop 1)).frequently.mono
    fun n ⟨hn, hn1⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsum_le : (n : ℝ) * Real.log K ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) := by
    rw [mul_comm]
    exact (le_div_iff₀ hn_pos).mp hn
  rw [← Real.exp_le_exp, Real.exp_sum] at hsum_le
  have hexp_prod : (∏ k ∈ Finset.Icc 1 n, Real.exp (Real.log (cfDigit x k))) =
      ∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ) :=
    Finset.prod_congr rfl fun k hk ↦
      Real.exp_log (Nat.cast_pos.mpr (ha1 k (Finset.mem_Icc.mp hk).1))
  have hK_pos : (0 : ℝ) < K := by positivity
  rw [hexp_prod, ← Real.log_pow, Real.exp_log (pow_pos hK_pos n)] at hsum_le
  exact hsum_le

end RankinCovering

end GenContFract

module

public import PaperLib.Algebra.ContinuedFractions.ConsecutiveProductLower

/-!
# Exact Hausdorff Dimension of Consecutive Partial-Quotient Product Sets

This module establishes the full Hausdorff dimension dichotomy for continued-fraction limsup sets
defined by large products of `m` consecutive partial quotients (Huang--Wu--Xu, 2020, Theorem 1.7)
and derives the classical Wang--Wu (2008) dimension theorem for single large partial quotients as
the `m = 1` specialization.

Combining the upper bounds from `ConsecutiveProductUpper` with the cofinal Cantor--Frostman lower
bound from `ConsecutiveProductLower`, we prove:
- `dimH_consecutiveProdConstSet_eq`: for `1 ≤ m` and `1 ≤ B`,
  `dimH (consecutiveProdConstSet m B) = ENNReal.ofReal (hwxCritDim m (Ici 1) B)`.
- `dimH_consecutiveProdSet_of_expGrowthRate_eq`: for `1 ≤ m`, eventually positive `ψ`, and
  `1 ≤ B` with `expGrowthRate ψ = Real.log B`,
  `dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (hwxCritDim m (Ici 1) B)`.
- The four Wang--Wu (2008) regimes for `singleQuotientSet ψ`:
  `dimH_singleQuotientSet_of_expGrowthRate_eq` (`expGrowthRate ψ = Real.log B`, `1 ≤ B`),
  `dimH_singleQuotientSet_of_doubleExp_gt_one` (`doubleExpGrowthRate ψ = Real.log b`, `1 < b`),
  `dimH_singleQuotientSet_of_doubleExp_le_zero`
    (`expGrowthRate ψ = ⊤`, `doubleExpGrowthRate ψ ≤ 0`),
  and `dimH_singleQuotientSet_of_doubleExp_top` (`doubleExpGrowthRate ψ = ⊤`).

## Axioms

All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GenContFract

/-! ### Consecutive Partial-Quotient Products: Finite Exponential Regime -/

section ConsecutiveProducts

/-- **Exact Hausdorff dimension for geometric-threshold consecutive products**
(Huang--Wu--Xu, 2020): for `1 ≤ m` and `1 ≤ B`,
`dimH (consecutiveProdConstSet m B) = ENNReal.ofReal (hwxCritDim m (Ici 1) B)`. -/
theorem dimH_consecutiveProdConstSet_eq {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    dimH (consecutiveProdConstSet m B) = ENNReal.ofReal (hwxCritDim m (Ici 1) B) :=
  le_antisymm (dimH_consecutiveProdConstSet_le hm hB) (le_dimH_consecutiveProdConstSet hm hB)

/-- **Huang--Wu--Xu (2020), Theorem 1.7 (finite exponential growth regime)**: for `1 ≤ m`,
eventually positive `ψ : ℕ → ℝ`, and `1 ≤ B` with `expGrowthRate ψ = Real.log B`,
`dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (hwxCritDim m (Ici 1) B)`. -/
theorem dimH_consecutiveProdSet_of_expGrowthRate_eq {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_eq : expGrowthRate ψ = (Real.log B : EReal)) :
    dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (hwxCritDim m (Ici 1) B) := by
  refine le_antisymm (dimH_consecutiveProdSet_le_of_le_expGrowthRate hm hψ hB hB_eq.ge) ?_
  have hgt : ∀ B₂ : ℝ, B < B₂ →
      ENNReal.ofReal (hwxCritDim m (Ici 1) B₂) ≤ dimH (consecutiveProdSet m ψ) := fun B₂ hB₂ ↦ by
    have h1B₂ : 1 < B₂ := lt_of_le_of_lt hB hB₂
    have hlt : expGrowthRate ψ < (Real.log B₂ : EReal) := by
      rw [hB_eq]; exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (by linarith) hB₂)
    have hS : ∃ᶠ n in atTop, n ∈ {n : ℕ | ψ n ≤ B₂ ^ n} :=
      frequently_le_pow_of_expGrowthRate_lt hψ (zero_lt_one.trans h1B₂) hlt
    have hsub : {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, n ∈ {n : ℕ | ψ n ≤ B₂ ^ n} ∧
        B₂ ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} ⊆ consecutiveProdSet m ψ := by
      intro x ⟨hx, hfreq⟩
      rw [mem_consecutiveProdSet_iff]
      exact ⟨hx, hfreq.mono fun n ⟨h1, h2⟩ ↦ h1.trans h2⟩
    exact (le_dimH_consecutiveProdSet_cofinal hm h1B₂ hS).trans (dimH_mono hsub)
  have htend : Tendsto (fun B₂ ↦ ENNReal.ofReal (hwxCritDim m (Ici 1) B₂))
      (𝓝[>] B) (𝓝 (ENNReal.ofReal (hwxCritDim m (Ici 1) B))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((continuousOn_hwxCritDim hm B hB).mono fun _ hx ↦ hB.trans (le_of_lt hx))
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun B₂ hB₂ ↦ hgt B₂ hB₂)

end ConsecutiveProducts

/-! ### Wang--Wu (2008) Theorem for Single Partial Quotients -/

section SingleQuotient

private lemma expGrowthRate_congr {ψ₁ ψ₂ : ℕ → ℝ} (h : ψ₁ =ᶠ[atTop] ψ₂) :
    expGrowthRate ψ₁ = expGrowthRate ψ₂ := by
  rw [expGrowthRate_def, expGrowthRate_def]
  exact liminf_congr (h.mono fun n hn ↦ by rw [hn])

private lemma doubleExpGrowthRate_congr {ψ₁ ψ₂ : ℕ → ℝ} (h : ψ₁ =ᶠ[atTop] ψ₂) :
    doubleExpGrowthRate ψ₁ = doubleExpGrowthRate ψ₂ := by
  rw [doubleExpGrowthRate_def, doubleExpGrowthRate_def]
  exact liminf_congr (h.mono fun n hn ↦ by rw [hn])

private lemma singleQuotientSet_eq_consecutiveProdSet_one_succ (ψ : ℕ → ℝ) :
    singleQuotientSet ψ = consecutiveProdSet 1 (fun n ↦ ψ (n + 1)) := by
  rw [consecutiveProdSet_one_eq_singleQuotientSet_shift]
  have heq : (fun n ↦ ψ (n - 1 + 1)) =ᶠ[atTop] ψ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by dsimp only; rw [Nat.sub_add_cancel hn]
  exact le_antisymm
    (singleQuotientSet_mono_of_eventually_le (heq.mono fun _ h ↦ h.le))
    (singleQuotientSet_mono_of_eventually_le (heq.mono fun _ h ↦ h.ge))

private lemma expGrowthRate_succ (ψ : ℕ → ℝ) :
    expGrowthRate (fun n ↦ ψ (n + 1)) = expGrowthRate ψ := by
  rw [← expGrowthRate_shift (fun n ↦ ψ (n + 1))]
  exact expGrowthRate_congr
    ((eventually_ge_atTop 1).mono fun n hn ↦ by dsimp only; rw [Nat.sub_add_cancel hn])

private lemma doubleExpGrowthRate_succ (ψ : ℕ → ℝ) :
    doubleExpGrowthRate (fun n ↦ ψ (n + 1)) = doubleExpGrowthRate ψ := by
  rw [← doubleExpGrowthRate_shift (fun n ↦ ψ (n + 1))]
  exact doubleExpGrowthRate_congr
    ((eventually_ge_atTop 1).mono fun n hn ↦ by dsimp only; rw [Nat.sub_add_cancel hn])

/-- **Wang--Wu (2008) Theorem (finite exponential regime)**: for eventually positive `ψ : ℕ → ℝ`
and `1 ≤ B` with `expGrowthRate ψ = Real.log B`,
`dimH (singleQuotientSet ψ) = ENNReal.ofReal (hwxCritDim 1 (Ici 1) B)`. -/
theorem dimH_singleQuotientSet_of_expGrowthRate_eq {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_eq : expGrowthRate ψ = (Real.log B : EReal)) :
    dimH (singleQuotientSet ψ) = ENNReal.ofReal (hwxCritDim 1 (Ici 1) B) := by
  rw [singleQuotientSet_eq_consecutiveProdSet_one_succ]
  exact dimH_consecutiveProdSet_of_expGrowthRate_eq le_rfl
    ((tendsto_add_atTop_nat 1).eventually hψ) hB (by rwa [expGrowthRate_succ])

/-- **Wang--Wu (2008) Theorem (finite double-exponential regime)**: for `1 < b` with
`doubleExpGrowthRate ψ = Real.log b`,
`dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_singleQuotientSet_of_doubleExp_gt_one {ψ : ℕ → ℝ} {b : ℝ} (hb : 1 < b)
    (hd : doubleExpGrowthRate ψ = (Real.log b : EReal)) :
    dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / (1 + b)) := by
  rw [singleQuotientSet_eq_consecutiveProdSet_one_succ]
  exact dimH_consecutiveProdSet_of_doubleExp_gt_one le_rfl hb (by rwa [doubleExpGrowthRate_succ])

/-- **Wang--Wu (2008) Theorem (super-exponential, sub-double-exponential regime)**: for eventually
positive `ψ : ℕ → ℝ` with `expGrowthRate ψ = ⊤` and `doubleExpGrowthRate ψ ≤ 0`,
`dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / 2)`. -/
theorem dimH_singleQuotientSet_of_doubleExp_le_zero {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) (hexp : expGrowthRate ψ = ⊤)
    (hd : doubleExpGrowthRate ψ ≤ 0) :
    dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / 2) := by
  rw [singleQuotientSet_eq_consecutiveProdSet_one_succ]
  exact dimH_consecutiveProdSet_of_doubleExp_le_zero le_rfl
    ((tendsto_add_atTop_nat 1).eventually hψ)
    (by rwa [expGrowthRate_succ]) (by rwa [doubleExpGrowthRate_succ])

/-- **Wang--Wu (2008) Theorem (super-double-exponential regime)**: if
`doubleExpGrowthRate ψ = ⊤`, then `dimH (singleQuotientSet ψ) = 0`. -/
theorem dimH_singleQuotientSet_of_doubleExp_top {ψ : ℕ → ℝ}
    (hd : doubleExpGrowthRate ψ = ⊤) :
    dimH (singleQuotientSet ψ) = 0 := by
  rw [singleQuotientSet_eq_consecutiveProdSet_one_succ]
  exact dimH_consecutiveProdSet_of_doubleExp_top le_rfl (by rwa [doubleExpGrowthRate_succ])

end SingleQuotient

/-! ### Concrete Witnesses -/

section Witnesses

private lemma expGrowthRate_pow (B : ℝ) :
    expGrowthRate (fun n : ℕ ↦ B ^ n) = (Real.log B : EReal) := by
  rw [expGrowthRate_def]
  have heq : (fun n : ℕ ↦ ((Real.log (B ^ n) / (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (Real.log B : EReal) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only
      rw [Real.log_pow, mul_div_cancel_left₀ _ hn0]
  rw [liminf_congr heq, liminf_const]

/-- Concrete Wang--Wu (2008) witnesses at `B = 1` (`ψ(n) = 1`), `B = 2` (`ψ(n) = 2^n`), and
`b = 2` (`ψ(n) = exp(2^n)`). -/
theorem singleQuotientSet_dimH_witness :
    dimH (singleQuotientSet (fun _ : ℕ ↦ (1 : ℝ))) = 1 ∧
      dimH (singleQuotientSet (fun n : ℕ ↦ (2 : ℝ) ^ n)) =
        ENNReal.ofReal (hwxCritDim 1 (Ici 1) 2) ∧
      dimH (singleQuotientSet (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n))) =
        ENNReal.ofReal (1 / 3) := by
  have h1 : dimH (singleQuotientSet (fun _ : ℕ ↦ (1 : ℝ))) = 1 := by
    have h := dimH_singleQuotientSet_of_expGrowthRate_eq (ψ := fun n : ℕ ↦ (1 : ℝ) ^ n)
      (Eventually.of_forall fun _ ↦ by positivity) le_rfl (expGrowthRate_pow 1)
    simpa [hwxCritDim_one le_rfl] using h
  have h2 : dimH (singleQuotientSet (fun n : ℕ ↦ (2 : ℝ) ^ n)) =
      ENNReal.ofReal (hwxCritDim 1 (Ici 1) 2) :=
    dimH_singleQuotientSet_of_expGrowthRate_eq
      (Eventually.of_forall fun _ ↦ by positivity) (by norm_num) (expGrowthRate_pow 2)
  have h3 : dimH (singleQuotientSet (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n))) =
      ENNReal.ofReal (1 / 3) := by
    have h := dimH_singleQuotientSet_of_doubleExp_gt_one (by norm_num : (1 : ℝ) < 2)
      consecutiveProdSet_doubleExp_two_witness.1
    simpa [show (1 : ℝ) + 2 = 3 by norm_num] using h
  exact ⟨h1, h2, h3⟩

/-- Concrete Huang--Wu--Xu (2020) witnesses at `m = 2` for `B = 1`, `B = 2`, and `b = 2`. -/
theorem consecutiveProdSet_dimH_witness :
    dimH (consecutiveProdConstSet 2 1) = 1 ∧
      dimH (consecutiveProdConstSet 2 2) = ENNReal.ofReal (hwxCritDim 2 (Ici 1) 2) ∧
      dimH (consecutiveProdSet 2 (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n))) =
        ENNReal.ofReal (1 / 3) := by
  refine ⟨?_, dimH_consecutiveProdConstSet_eq (by omega) (by norm_num),
    consecutiveProdSet_doubleExp_two_witness.2⟩
  simpa [hwxCritDim_one (by omega : 1 ≤ 2)] using
    dimH_consecutiveProdConstSet_eq (m := 2) (by omega) (B := 1) le_rfl

end Witnesses

end GenContFract

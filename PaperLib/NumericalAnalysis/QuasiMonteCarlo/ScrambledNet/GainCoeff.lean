module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.WalshCovariance

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Owen Gain Coefficients and `(t, m, s)`-Net Bounds

This module defines Owen gain coefficients `QMC.owenGainCoeff` for point sets in `[0, 1)^s`,
proves nonnegativity (`QMC.owenGainCoeff_nonneg`), establishes Dick–Pillichshammer vanishing and
exponential upper bounds for `(t, m, s)`-nets in base `b` (`QMC.owenGainCoeff_eq_zero_of_isTMSNet`,
`QMC.owenGainCoeff_le_of_isTMSNet`, `QMC.owenGainCoeff_le_three_pow_of_isTMSNet`), and computes
explicit nonzero gain witnesses for the 2D Hammersley `(0, m, 2)`-net
(`QMC.owenGainCoeff_hammersley2D`, `QMC.owenGainCoeff_hammersley2D_pos`).

## Main declarations

- `QMC.owenGainCoeff`, `QMC.owenGainCoeff_zero`, `QMC.owenGainCoeff_nonneg`: Owen gain coefficients
  and nonnegativity via second moments of randomized Walsh sums.
- `QMC.owenGainCoeff_eq_zero_of_isTMSNet`: exact vanishing of `owenGainCoeff b m s P ℓ` for
  `ℓ ≠ 0` and `∑ j, ℓ j ≤ m - t`.
- `QMC.owenGainCoeff_le_of_isTMSNet`, `QMC.owenGainCoeff_le_three_pow_of_isTMSNet`:
  Dick–Pillichshammer upper bounds on Owen gain coefficients for `(t, m, s)`-nets.
- `QMC.owenGainCoeff_hammersley2D`, `QMC.owenGainCoeff_hammersley2D_pos`: explicit evaluation and
  strict positivity on the 2D Hammersley point set.

## References

* Yang Liu, *Integrability of weak mixed first-order derivatives and convergence rates of
  scrambled digital nets*, arXiv:2502.02266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators QMC
open MeasureTheory Set

namespace QMC

/-! ### Owen gain coefficients and nonnegativity -/

/-- Owen gain coefficient `Γ_ℓ(P)` for a point set `P : Fin (b ^ m) → Fin s → ℝ` at precision
vector `ℓ : Fin s → ℕ`. -/
noncomputable def owenGainCoeff (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) (ℓ : Fin s → ℕ) : ℝ :=
  ((b ^ m : ℝ) ^ 2)⁻¹ *
    ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m), ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j)

lemma owenGainCoeff_def (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) (ℓ : Fin s → ℕ) :
    owenGainCoeff b m s P ℓ = ((b ^ m : ℝ) ^ 2)⁻¹ *
      ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
        ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) := rfl

@[simp, grind =]
lemma owenGainCoeff_zero {b m s : ℕ} (hb : 0 < b) (P : Fin (b ^ m) → Fin s → ℝ) :
    owenGainCoeff b m s P 0 = 1 := by
  rw [owenGainCoeff_def]
  have hbm : ((b ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero m hb.ne')
  simp only [Pi.zero_apply, owenKernel1D_zero, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; field_simp

/-- Every Owen gain coefficient is nonnegative when `1 < b`. -/
theorem owenGainCoeff_nonneg {b m s : ℕ} (hb : 1 < b) (P : Fin (b ^ m) → Fin s → ℝ)
    (ℓ : Fin s → ℕ) : 0 ≤ owenGainCoeff b m s P ℓ := by
  let k : Fin s → ℕ := fun j ↦ if ℓ j = 0 then 0 else b ^ (ℓ j - 1)
  have hlen : ∀ j : Fin s, digitLen b (k j) = ℓ j := fun j ↦ by
    dsimp only [k]; split_ifs with hj
    · simp [hj]
    · have hpow_pos : b ^ (ℓ j - 1) ≠ 0 := pow_ne_zero _ (by omega)
      rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hpow_pos),
        Nat.log_pow hb (ℓ j - 1)]; omega
  have hint_prod : ∀ i₁ i₂ : Fin (b ^ m),
      Integrable (fun ω ↦ walshMulti b k (owenScramble b ω (P i₁)) *
        star (walshMulti b k (owenScramble b ω (P i₂)))) (owenMeasure b s) := fun i₁ i₂ ↦
    Integrable.of_bound
      (((measurable_walshMulti b k).comp (measurable_owenScramble b s (P i₁))).mul
        (continuous_star.measurable.comp ((measurable_walshMulti b k).comp
          (measurable_owenScramble b s (P i₂))))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_star, norm_walshMulti, norm_walshMulti, mul_one])
  have hid : ((∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
      ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) : ℝ) : ℂ) =
      ((∫ ω, ‖∑ i : Fin (b ^ m), walshMulti b k (owenScramble b ω (P i))‖ ^ 2
        ∂(owenMeasure b s) : ℝ) : ℂ) := by
    have hterm : ∀ i₁ i₂ : Fin (b ^ m),
        ((∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) : ℝ) : ℂ) =
          ∫ ω, walshMulti b k (owenScramble b ω (P i₁)) *
            star (walshMulti b k (owenScramble b ω (P i₂))) ∂(owenMeasure b s) := fun i₁ i₂ ↦ by
      have hcov := integral_owenScramble_walshMulti_mul_star hb k k (P i₁) (P i₂)
      rw [ite_eq_left_of_eq_true _ _ (eq_true (rfl : k = k))] at hcov
      simp only [hlen] at hcov; exact hcov.symm
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, hterm]
    rw [Finset.sum_congr rfl fun i₁ _ ↦ (integral_finsetSum _ fun i₂ _ ↦ hint_prod i₁ i₂).symm,
      ← integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hint_prod i₁ i₂,
      ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsq : (∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
        walshMulti b k (owenScramble b ω (P i₁)) *
          star (walshMulti b k (owenScramble b ω (P i₂)))) =
        (∑ i : Fin (b ^ m), walshMulti b k (owenScramble b ω (P i))) *
          star (∑ i : Fin (b ^ m), walshMulti b k (owenScramble b ω (P i))) := by
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum _ _ _).symm
    dsimp only; rw [hsq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [owenGainCoeff_def, Complex.ofReal_inj.1 hid]
  exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦ sq_nonneg _)

/-! ### `(t, m, s)`-net gain-coefficient vanishing and upper bounds -/

private noncomputable def cellPairCount (b m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ)
    (ℓ' : Fin s → ℕ) : ℕ :=
  ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
    if ∀ j : Fin s, ∀ a < ℓ' j, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0

private lemma cellPairCount_eq_sum_sq {b t m s : ℕ} (hb : 1 < b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hnet : IsTMSNet b t m s P) (ℓ' : Fin s → ℕ)
    [∀ k : Fin s → ℕ, DecidablePred fun i ↦ P i ∈ elemInterval b s k ℓ'] :
    cellPairCount b m s P ℓ' =
      ∑ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ' j)),
        (Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
          P i ∈ elemInterval b s k ℓ')) ^ 2 := by
  classical
  have hbpos : 0 < b := by omega
  let Kset := Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ' j))
  let cellOf : Fin (b ^ m) → Fin s → ℕ := fun i j ↦ Nat.floor (P i j * (b : ℝ) ^ (ℓ' j))
  have hmem_cell : ∀ i : Fin (b ^ m), ∀ k, P i ∈ elemInterval b s k ℓ' ↔ cellOf i = k := by
    intro i k; have hho := hnet.mem_halfOpenUnitCube i; rw [halfOpenUnitCube_def, Set.mem_pi] at hho
    simp only [mem_elemInterval, Set.mem_Ico]; constructor
    · intro h; ext j; have hbp : (0 : ℝ) < (b : ℝ) ^ (ℓ' j) := by positivity
      exact (Nat.floor_eq_iff (mul_nonneg (hho j (Set.mem_univ j)).1 hbp.le)).2
        ⟨(div_le_iff₀ hbp).1 (h j).1, (lt_div_iff₀ hbp).1 (h j).2⟩
    · rintro rfl j; have hbp : (0 : ℝ) < (b : ℝ) ^ (ℓ' j) := by positivity
      have hnn : 0 ≤ P i j * (b : ℝ) ^ (ℓ' j) := mul_nonneg (hho j (Set.mem_univ j)).1 hbp.le
      exact ⟨(div_le_iff₀ hbp).2 (Nat.floor_le hnn),
        (lt_div_iff₀ hbp).2 (Nat.lt_floor_add_one _)⟩
  have hcell_K : ∀ i : Fin (b ^ m), cellOf i ∈ Kset := fun i ↦ by
    rw [Fintype.mem_piFinset]; intro j
    have hho := hnet.mem_halfOpenUnitCube i; rw [halfOpenUnitCube_def, Set.mem_pi] at hho
    have hj := hho j (Set.mem_univ j); have hbp : (0 : ℝ) < (b : ℝ) ^ (ℓ' j) := by positivity
    exact Finset.mem_range.2 ((Nat.floor_lt (mul_nonneg hj.1 hbp.le)).2
      (by simpa using mul_lt_of_lt_one_left hbp hj.2))
  have hdig_iff : ∀ i₁ i₂ : Fin (b ^ m),
      (∀ j : Fin s, ∀ a < ℓ' j, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a) ↔
      cellOf i₁ = cellOf i₂ := by
    intro i₁ i₂
    have hk₁ := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 (hcell_K i₁)) j)
    have hk₂ := fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 (hcell_K i₂)) j)
    have hd : ∀ i (hi : ∀ j, cellOf i j < b ^ ℓ' j) j a, a < ℓ' j →
        realDigit b (P i j) a = digit b (cellOf i j) (ℓ' j - 1 - a) := fun i hi j a ha ↦ by
      have hho := hnet.mem_halfOpenUnitCube i; rw [halfOpenUnitCube_def, Set.mem_pi] at hho
      have hmem := mem_elemInterval.1 ((hmem_cell i _).2 rfl) j
      rw [Set.mem_Ico] at hmem
      exact (mem_bAdicCell_iff_realDigit_eq hb (hi j) (hho j (Set.mem_univ j))).1
        ⟨hmem.1, by push_cast; exact hmem.2⟩ a ha
    constructor
    · intro h; ext j; refine nat_eq_of_digit_eq hb fun d ↦ ?_
      by_cases hdj : d < ℓ' j
      · have e1 := hd i₁ hk₁ j (ℓ' j - 1 - d) (by omega)
        have e2 := hd i₂ hk₂ j (ℓ' j - 1 - d) (by omega)
        rw [show ℓ' j - 1 - (ℓ' j - 1 - d) = d by omega] at e1 e2
        rw [← e1, ← e2, h j (ℓ' j - 1 - d) (by omega)]
      · push Not at hdj; have hbpow : b ^ ℓ' j ≤ b ^ d := Nat.pow_le_pow_right hbpos hdj
        rw [digit_eq_zero_of_lt ((hk₁ j).trans_le hbpow),
          digit_eq_zero_of_lt ((hk₂ j).trans_le hbpow)]
    · intro heq j a ha; rw [hd i₁ hk₁ j a ha, hd i₂ hk₂ j a ha, heq]
  have hsum_fib : (∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
      if cellOf i₁ = cellOf i₂ then 1 else 0) =
      ∑ k ∈ Kset, (Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦ cellOf i = k)) ^ 2 := by
    simp_rw [show ∀ i₁ : Fin (b ^ m), (∑ i₂ : Fin (b ^ m), if cellOf i₁ = cellOf i₂ then 1 else 0) =
        Finset.card (Finset.univ.filter fun i₂ : Fin (b ^ m) ↦ cellOf i₂ = cellOf i₁) from
      fun i₁ ↦ by simp_rw [eq_comm (a := cellOf i₁)]; rw [Finset.card_filter]]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (b ^ m))))
      (t := Kset) (g := cellOf) (fun i _ ↦ hcell_K i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun i₁ hi₁ ↦ by rw [(Finset.mem_filter.1 hi₁).2],
      Finset.sum_const, smul_eq_mul, sq]
  calc cellPairCount b m s P ℓ'
      = ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m), if cellOf i₁ = cellOf i₂ then 1 else 0 :=
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by simp [hdig_iff i₁ i₂]
    _ = ∑ k ∈ Kset, (Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦ cellOf i = k)) ^ 2 :=
        hsum_fib
    _ = _ := Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) (congrArg Finset.card (by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_cell i k]))

private lemma cellPairCount_eq_of_le {b t m s : ℕ} (hb : 1 < b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hnet : IsTMSNet b t m s P) {ℓ' : Fin s → ℕ} (hℓ' : (∑ j, ℓ' j) ≤ m - t) :
    cellPairCount b m s P ℓ' = b ^ (2 * m - ∑ j, ℓ' j) := by
  classical
  have hbpos : 0 < b := by omega
  rw [cellPairCount_eq_sum_sq hb hnet ℓ']
  have hterm : ∀ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ' j)),
      (Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
        P i ∈ elemInterval b s k ℓ')) ^ 2 = (b ^ (m - ∑ j, ℓ' j)) ^ 2 := fun k hk ↦ by
    rw [hnet.card_elemInterval_eq_of_le hbpos
      (fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk) j)) hℓ']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← pow_mul, ← pow_add]; congr 1; have htm := hnet.le; omega

private lemma cellPairCount_le_of_le {b t m s : ℕ} (hb : 1 < b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hnet : IsTMSNet b t m s P) {ℓ' : Fin s → ℕ} (hℓ' : m - t ≤ ∑ j, ℓ' j) :
    cellPairCount b m s P ℓ' ≤ b ^ m * b ^ t := by
  classical
  have hbpos : 0 < b := by omega
  rw [cellPairCount_eq_sum_sq hb hnet ℓ']
  let Kset := Fintype.piFinset (fun j : Fin s ↦ Finset.range (b ^ ℓ' j))
  have hpart : ∑ k ∈ Kset,
      Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
        P i ∈ elemInterval b s k ℓ') = b ^ m := by
    have hunion : Kset.biUnion (fun k ↦ Finset.univ.filter fun i : Fin (b ^ m) ↦
        P i ∈ elemInterval b s k ℓ') = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmem := hnet.mem_halfOpenUnitCube i
      rw [← iUnion_elemInterval_eq_halfOpenUnitCube hbpos ℓ'] at hmem
      simpa [Kset] using hmem
    have hdisj : Set.PairwiseDisjoint (Kset : Set (Fin s → ℕ)) fun k ↦
        Finset.univ.filter fun i : Fin (b ^ m) ↦ P i ∈ elemInterval b s k ℓ' :=
      fun k₁ _ k₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
        exact Set.disjoint_left.1 (elemInterval_disjoint hbpos ℓ' hne)
          (Finset.mem_filter.1 hi₁).2 (Finset.mem_filter.1 hi₂).2
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  calc ∑ k ∈ Kset, (Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
          P i ∈ elemInterval b s k ℓ')) ^ 2
      ≤ ∑ k ∈ Kset, b ^ t * Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
          P i ∈ elemInterval b s k ℓ') :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [sq, mul_comm]; exact Nat.mul_le_mul_right _ (hnet.card_elemInterval_le hbpos hℓ')
    _ = b ^ t * ∑ k ∈ Kset, Finset.card (Finset.univ.filter fun i : Fin (b ^ m) ↦
          P i ∈ elemInterval b s k ℓ') := (Finset.mul_sum _ _ _).symm
    _ = b ^ m * b ^ t := by rw [hpart, mul_comm]

private lemma sum_owenKernel1D_eq_powerset {b m s : ℕ} (hb : 1 < b)
    (P : Fin (b ^ m) → Fin s → ℝ) (ℓ : Fin s → ℕ) :
    let u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
    let ℓv : Finset (Fin s) → Fin s → ℕ :=
      fun v j ↦ if j ∈ v then ℓ j else if j ∈ u then ℓ j - 1 else 0
    (∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
        ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j)) =
      ∑ v ∈ u.powerset,
        (((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
          (cellPairCount b m s P (ℓv v) : ℝ)) := by
  classical
  intro u ℓv
  have hprod_expand : ∀ i₁ i₂ : Fin (b ^ m),
      (∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j)) =
      ∑ v ∈ u.powerset,
        (((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
          (if ∀ j : Fin s, ∀ a < ℓv v j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0)) := by
    intro i₁ i₂
    have hu_prod : ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) =
        ∏ j ∈ u, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) := by
      refine (Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
      rw [Finset.mem_filter] at hj; push Not at hj
      rw [hj (Finset.mem_univ j), owenKernel1D_zero]
    let A : Fin s → ℝ := fun j ↦ ((b : ℝ) / ((b : ℝ) - 1)) *
      (if ∀ a < ℓ j, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0)
    let B : Fin s → ℝ := fun j ↦ ((-1 : ℝ) / ((b : ℝ) - 1)) *
      (if ∀ a < ℓ j - 1, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0)
    have hker : ∀ j ∈ u, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) = A j + B j := fun j hj ↦ by
      rw [owenKernel1D_eq_linear_comb hb (Nat.pos_of_ne_zero (Finset.mem_filter.1 hj).2)]
      dsimp only [A, B]; ring
    rw [hu_prod, Finset.prod_congr rfl hker, Finset.prod_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_sub : v ⊆ u := Finset.mem_powerset.1 hv
    have hind :
        (∏ j ∈ v, (if ∀ a < ℓ j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then (1 : ℝ) else 0)) *
          (∏ j ∈ u \ v, (if ∀ a < ℓ j - 1,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then (1 : ℝ) else 0)) =
        if ∀ j : Fin s, ∀ a < ℓv v j,
          realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then (1 : ℝ) else 0 := by
      simp only [Finset.prod_boole]
      have hiff : ((∀ i ∈ v, ∀ a < ℓ i, realDigit b (P i₁ i) a = realDigit b (P i₂ i) a) ∧
          (∀ i ∈ u \ v, ∀ a < ℓ i - 1, realDigit b (P i₁ i) a = realDigit b (P i₂ i) a)) ↔
          ∀ j : Fin s, ∀ a < ℓv v j, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a := by
        constructor
        · rintro ⟨h1, h2⟩ j a ha; by_cases hjv : j ∈ v
          · exact h1 j hjv a (by simpa [ℓv, hjv] using ha)
          · by_cases hju : j ∈ u
            · exact h2 j (Finset.mem_sdiff.2 ⟨hju, hjv⟩) a (by simpa [ℓv, hju, hjv] using ha)
            · exfalso; dsimp only [ℓv] at ha; simp [hjv, hju] at ha
        · intro hall
          refine ⟨fun i hiv a ha ↦ hall i a (by simp [ℓv, hiv, ha]),
            fun i hi a ha ↦ hall i a ?_⟩
          rcases Finset.mem_sdiff.1 hi with ⟨hiu, hiv⟩; simp [ℓv, hiu, hiv, ha]
      by_cases hA : ∀ i ∈ v, ∀ a < ℓ i, realDigit b (P i₁ i) a = realDigit b (P i₂ i) a <;>
        by_cases hB : ∀ i ∈ u \ v, ∀ a < ℓ i - 1, realDigit b (P i₁ i) a = realDigit b (P i₂ i) a
      · have hall := hiff.1 ⟨hA, hB⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_left_of_eq_true _ _ (eq_true hA),
          ite_eq_left_of_eq_true _ _ (eq_true hall)]; norm_num
      · have hnot : ¬ ∀ j : Fin s, ∀ a < ℓv v j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a := fun hall ↦ hB (hiff.2 hall).2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hB),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp
      · have hnot : ¬ ∀ j : Fin s, ∀ a < ℓv v j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a := fun hall ↦ hA (hiff.2 hall).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp
      · have hnot : ¬ ∀ j : Fin s, ∀ a < ℓv v j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a := fun hall ↦ hA (hiff.2 hall).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]; simp
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_sdiff_of_subset hv_sub]
    have hcoeff : ((b : ℝ) / ((b : ℝ) - 1)) ^ v.card *
        ((-1 : ℝ) / ((b : ℝ) - 1)) ^ (u.card - v.card) =
        (b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add,
        Nat.add_sub_of_le (Finset.card_le_card hv_sub)]
    calc _ = (((b : ℝ) / ((b : ℝ) - 1)) ^ v.card * ((-1 : ℝ) / ((b : ℝ) - 1)) ^ (u.card - v.card)) *
          ((∏ j ∈ v, (if ∀ a < ℓ j, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a
            then (1 : ℝ) else 0)) *
          (∏ j ∈ u \ v, (if ∀ a < ℓ j - 1, realDigit b (P i₁ j) a = realDigit b (P i₂ j) a
            then (1 : ℝ) else 0))) := by ring
      _ = _ := by rw [hcoeff, hind]
  simp_rw [hprod_expand]
  simp_rw [show ∀ i₁ : Fin (b ^ m), (∑ i₂ : Fin (b ^ m), ∑ v ∈ u.powerset,
      ((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
        (if ∀ j : Fin s, ∀ a < ℓv v j,
          realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0)) =
      ∑ v ∈ u.powerset, ∑ i₂ : Fin (b ^ m),
        ((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
          (if ∀ j : Fin s, ∀ a < ℓv v j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then 1 else 0) from fun _ ↦
      Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp_rw [← Finset.mul_sum]; rw [cellPairCount, Nat.cast_sum]; simp_rw [Nat.cast_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs <;> simp)

private lemma sum_ℓv_eq {s : ℕ} (ℓ : Fin s → ℕ) :
    ∀ v ∈ (Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0).powerset,
      ∑ j : Fin s, (if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0) =
        (∑ j ∈ Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0, (ℓ j - 1)) + v.card := by
  classical
  intro v hv; set u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
  have hv_sub : v ⊆ u := Finset.mem_powerset.1 hv
  have hsplit : ∑ j : Fin s, (if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0) =
      ∑ j ∈ u, (if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    have hjv : j ∉ v := fun h ↦ hj (hv_sub h)
    have h0 : ¬ ℓ j ≠ 0 := fun hne ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
    simp [hjv, h0]
  rw [hsplit]
  have hadd : ∀ j ∈ u, (if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0) =
      (ℓ j - 1) + (if j ∈ v then 1 else 0) := fun j hj ↦ by
    have hne : ℓ j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hj1 : 1 ≤ ℓ j := Nat.one_le_iff_ne_zero.2 hne
    by_cases hjv : j ∈ v <;> simp [hjv, hne]; omega
  rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hv_sub, Nat.cast_id]

/-- For a `(t, m, s)`-net in base `b > 1`, every nonzero precision vector `ℓ ≠ 0` with
`∑ j, ℓ j ≤ m - t` has zero Owen gain coefficient. -/
theorem owenGainCoeff_eq_zero_of_isTMSNet {b t m s : ℕ} (hb : 1 < b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hnet : IsTMSNet b t m s P) {ℓ : Fin s → ℕ} (hℓ : ℓ ≠ 0) (hsum : (∑ j, ℓ j) ≤ m - t) :
    owenGainCoeff b m s P ℓ = 0 := by
  rw [owenGainCoeff_def, sum_owenKernel1D_eq_powerset hb P ℓ]
  set u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
  let ℓv : Finset (Fin s) → Fin s → ℕ :=
    fun v j ↦ if j ∈ v then ℓ j else if j ∈ u then ℓ j - 1 else 0
  have hℓv_eq : ∀ v j, ℓv v j = if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0 :=
    fun v j ↦ by simp [ℓv, u]
  have hu_ne : u.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hℓ; ext j
    have hj : j ∉ u := by rw [hemp]; exact Finset.notMem_empty j
    simpa [u] using hj
  set r : ℕ := ∑ j ∈ u, (ℓ j - 1)
  have hsum_ℓ : ∑ j : Fin s, ℓ j = r + u.card := by
    convert sum_ℓv_eq ℓ u (Finset.mem_powerset.2 Subset.rfl) using 1
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h0 : ℓ j = 0 <;> simp [u, h0]
  have hterm : ∀ v ∈ u.powerset,
      (((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
        (cellPairCount b m s P (ℓv v) : ℝ)) =
      (-1 : ℝ) ^ (u.card - v.card) * ((b : ℝ) ^ (2 * m - r) / ((b : ℝ) - 1) ^ u.card) := by
    intro v hv
    have hsum_v : ∑ j : Fin s, ℓv v j = r + v.card := by
      simp_rw [hℓv_eq]; exact sum_ℓv_eq ℓ v hv
    have hle : ∑ j : Fin s, ℓv v j ≤ m - t := by
      rw [hsum_v]
      exact (Nat.add_le_add_left (Finset.card_le_card (Finset.mem_powerset.1 hv)) r).trans
        (hsum_ℓ ▸ hsum)
    rw [cellPairCount_eq_of_le hb hnet hle, hsum_v]
    have htm := hnet.le
    have hcard := Finset.card_le_card (Finset.mem_powerset.1 hv)
    have hle_2m : r + v.card ≤ 2 * m := by omega
    have hpow_split :
        (b : ℝ) ^ (2 * m - r) = (b : ℝ) ^ v.card * (b : ℝ) ^ (2 * m - (r + v.card)) := by
      rw [← pow_add, show v.card + (2 * m - (r + v.card)) = 2 * m - r by omega]
    push_cast [Nat.cast_pow]; rw [hpow_split]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hpow_zero : ∑ v ∈ u.powerset, (-1 : ℝ) ^ (u.card - v.card) = 0 := by
    rw [Finset.sum_powerset_apply_card (fun k ↦ (-1 : ℝ) ^ (u.card - k)) (x := u)]
    have hbin := (add_pow (1 : ℝ) (-1 : ℝ) u.card).symm
    simp only [one_pow, one_mul, add_neg_cancel, zero_pow hu_ne.card_pos.ne'] at hbin
    rw [← hbin]; exact Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul, mul_comm]
  rw [hpow_zero, zero_mul, mul_zero]

private lemma abs_sum_range_choose_neg_one_pow {n d : ℕ} (hd : d < n) :
    |∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k)| =
      ((n - 1).choose d : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcast_int :
      (∑ k ∈ Finset.range (d + 1), ((m + 1).choose k : ℝ) * (-1 : ℝ) ^ (m + 1 - k)) =
      (-1 : ℝ) ^ (m + 1) * ((∑ k ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ k * ((m + 1).choose k : ℤ)) : ℤ) : ℝ) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m + 1 := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (by omega)
    have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (m + 1 - k) := by
      rw [← pow_add, show m + 1 + k = (m + 1 - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
    rw [mul_comm ((-1 : ℝ) ^ k), ← mul_assoc, mul_comm ((-1 : ℝ) ^ (m + 1)), mul_assoc, hpow]
  rw [hcast_int, Int.alternating_sum_range_choose_eq_choose]; push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]

private lemma sum_powerset_filter_card {α : Type*} (u : Finset α)
    (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ) :
    ∑ v ∈ u.powerset.filter (fun v ↦ p v.card), f v.card =
      ∑ k ∈ (Finset.range (u.card + 1)).filter p, (u.card.choose k : ℝ) * f k := by
  rw [Finset.sum_filter, Finset.sum_powerset_apply_card (fun k ↦ if p k then f k else 0)]
  simp_rw [nsmul_eq_mul, mul_ite, mul_zero, ← Finset.sum_filter]

/-- **Dick–Pillichshammer gain-coefficient upper bound**: for a `(t, m, s)`-net in base `b > 1`
and any nonzero `ℓ ≠ 0`, `owenGainCoeff b m s P ℓ ≤ ((b + 1) / (b - 1)) ^ s * b ^ t / b ^ m`. -/
theorem owenGainCoeff_le_of_isTMSNet {b t m s : ℕ} (hb : 1 < b) {P : Fin (b ^ m) → Fin s → ℝ}
    (hnet : IsTMSNet b t m s P) {ℓ : Fin s → ℕ} (hℓ : ℓ ≠ 0) :
    owenGainCoeff b m s P ℓ ≤ ((b + 1 : ℝ) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hbm_pos : (0 : ℝ) < (b ^ m : ℝ) := by positivity
  have hge1 : (1 : ℝ) ≤ ((b : ℝ) + 1) / ((b : ℝ) - 1) := (one_le_div hb1).2 (by linarith)
  by_cases hsum : (∑ j, ℓ j) ≤ m - t
  · rw [owenGainCoeff_eq_zero_of_isTMSNet hb hnet hℓ hsum]; positivity
  · push Not at hsum
    set u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
    let ℓv : Finset (Fin s) → Fin s → ℕ :=
      fun v j ↦ if j ∈ v then ℓ j else if j ∈ u then ℓ j - 1 else 0
    have hℓv_eq : ∀ v j, ℓv v j = if j ∈ v then ℓ j else if ℓ j ≠ 0 then ℓ j - 1 else 0 :=
      fun v j ↦ by simp [ℓv, u]
    set r : ℕ := ∑ j ∈ u, (ℓ j - 1)
    have hsum_ℓ : ∑ j : Fin s, ℓ j = r + u.card := by
      convert sum_ℓv_eq ℓ u (Finset.mem_powerset.2 Subset.rfl) using 1
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases h0 : ℓ j = 0 <;> simp [u, h0]
    have hu_le_s : u.card ≤ s := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)
    have hu_pow_le : (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ u.card ≤
        (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s := pow_le_pow_right₀ hge1 hu_le_s
    by_cases hr : m - t ≤ r
    · have hbound_term : ∀ i₁ i₂ : Fin (b ^ m),
          ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j) ≤
          if ∀ j : Fin s, ∀ a < ℓv ∅ j,
            realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then (1 : ℝ) else 0 := by
        intro i₁ i₂; split_ifs with hdig
        · refine (le_abs_self _).trans ?_; rw [Finset.abs_prod]
          exact (Finset.prod_induction (fun j ↦ |owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j)|)
            (fun x ↦ 0 ≤ x ∧ x ≤ 1)
            (fun _ _ ha hb' ↦ ⟨mul_nonneg ha.1 hb'.1,
              (mul_le_mul_of_nonneg_right ha.2 hb'.1).trans (by simpa using hb'.2)⟩)
            ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨abs_nonneg _, abs_owenKernel1D_le_one hb _ _ _⟩).2
        · push Not at hdig; rcases hdig with ⟨j₀, a₀, ha₀, hne₀⟩
          have hj₀_u : j₀ ∈ u := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j₀, fun h0 ↦ ?_⟩
            dsimp only [ℓv] at ha₀; split_ifs at ha₀ <;> [simp at *; (rw [h0] at ha₀; omega); omega]
          have hℓj₀ : 0 < ℓ j₀ := Nat.pos_of_ne_zero (Finset.mem_filter.1 hj₀_u).2
          have ha₀' : a₀ < ℓ j₀ - 1 := by simpa [ℓv, hj₀_u] using ha₀
          have hker0 : owenKernel1D b (ℓ j₀) (P i₁ j₀) (P i₂ j₀) = 0 := by
            rw [owenKernel1D_def]
            simp only [hℓj₀.ne', ↓reduceIte,
              show ¬ ∀ a < ℓ j₀, realDigit b (P i₁ j₀) a = realDigit b (P i₂ j₀) a from
                fun h ↦ hne₀ (h a₀ (by omega)),
              show ¬ ∀ a < ℓ j₀ - 1, realDigit b (P i₁ j₀) a = realDigit b (P i₂ j₀) a from
                fun h ↦ hne₀ (h a₀ ha₀')]
          rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hker0]
      have hsum_0 : ∑ j : Fin s, ℓv ∅ j = r := by
        simp_rw [hℓv_eq]
        simpa [r] using sum_ℓv_eq ℓ ∅ (Finset.mem_powerset.2 (Finset.empty_subset _))
      have hpair_le := cellPairCount_le_of_le hb hnet (hsum_0.symm ▸ hr)
      have hsum_le : (∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
          ∏ j : Fin s, owenKernel1D b (ℓ j) (P i₁ j) (P i₂ j)) ≤ (b ^ m * b ^ t : ℝ) := by
        calc _ ≤ ∑ i₁ : Fin (b ^ m), ∑ i₂ : Fin (b ^ m),
              (if ∀ j : Fin s, ∀ a < ℓv ∅ j,
                realDigit b (P i₁ j) a = realDigit b (P i₂ j) a then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ hbound_term i₁ i₂
          _ = (cellPairCount b m s P (ℓv ∅) : ℝ) := by
              rw [cellPairCount, Nat.cast_sum]; simp_rw [Nat.cast_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                split_ifs <;> simp
          _ ≤ (b ^ m * b ^ t : ℝ) := by exact_mod_cast hpair_le
      rw [owenGainCoeff_def]
      calc ((b ^ m : ℝ) ^ 2)⁻¹ * _
          ≤ ((b ^ m : ℝ) ^ 2)⁻¹ * ((b ^ m : ℝ) * (b : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_left (by simpa using hsum_le) (by positivity)
        _ = 1 * (b : ℝ) ^ t / (b ^ m : ℝ) := by field_simp
        _ ≤ (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) := by
            have h1 : (1 : ℝ) ≤ (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s := one_le_pow₀ hge1; gcongr
    · push Not at hr
      let d : ℕ := (m - t) - r; have hd_lt : d < u.card := by omega
      rw [owenGainCoeff_def, sum_owenKernel1D_eq_powerset hb P ℓ]
      let term : Finset (Fin s) → ℝ := fun v ↦
        ((b : ℝ) ^ v.card * (-1 : ℝ) ^ (u.card - v.card) / ((b : ℝ) - 1) ^ u.card) *
          (cellPairCount b m s P (ℓv v) : ℝ)
      have hsplit : ∑ v ∈ u.powerset, term v =
          (∑ v ∈ u.powerset.filter (fun v ↦ v.card ≤ d), term v) +
          (∑ v ∈ u.powerset.filter (fun v ↦ d < v.card), term v) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := u.powerset) (p := fun v ↦ v.card ≤ d)]
        congr 1; exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
      have hbad_le : ∑ v ∈ u.powerset.filter (fun v ↦ v.card ≤ d), term v ≤
          ((u.card.choose d : ℝ) * (b : ℝ) ^ d) *
            (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
        have hterm_bad : ∀ v ∈ u.powerset.filter (fun v ↦ v.card ≤ d),
            term v = (-1 : ℝ) ^ (u.card - v.card) *
              ((b : ℝ) ^ d * ((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
          intro v hv; rcases Finset.mem_filter.1 hv with ⟨hv_pow, hvc⟩
          have hsum_v : ∑ j : Fin s, ℓv v j = r + v.card := by
            simp_rw [hℓv_eq]; exact sum_ℓv_eq ℓ v hv_pow
          have hle : ∑ j : Fin s, ℓv v j ≤ m - t := by rw [hsum_v]; omega
          dsimp only [term]; rw [cellPairCount_eq_of_le hb hnet hle, hsum_v]
          have htm := hnet.le
          have hpow1 : (b : ℝ) ^ d * ((b : ℝ) ^ m * (b : ℝ) ^ t) =
              (b : ℝ) ^ v.card * (b : ℝ) ^ (2 * m - (r + v.card)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          push_cast [Nat.cast_pow]; rw [mul_div_assoc, hpow1]; ring
        have hbad_eq : |∑ v ∈ u.powerset.filter (fun v ↦ v.card ≤ d), term v| =
            ((u.card - 1).choose d : ℝ) * (b : ℝ) ^ d * ((b : ℝ) ^ m * (b : ℝ) ^ t) /
              ((b : ℝ) - 1) ^ u.card := by
          rw [Finset.sum_congr rfl hterm_bad, ← Finset.sum_mul, abs_mul,
            abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg hb1.le _)),
            sum_powerset_filter_card u (· ≤ d) (fun k ↦ (-1 : ℝ) ^ (u.card - k)),
            show (Finset.range (u.card + 1)).filter (· ≤ d) = Finset.range (d + 1) from by
              ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
            abs_sum_range_choose_neg_one_pow hd_lt]; ring
        calc _ ≤ |∑ v ∈ u.powerset.filter (fun v ↦ v.card ≤ d), term v| := le_abs_self _
          _ = ((u.card - 1).choose d : ℝ) * (b : ℝ) ^ d * ((b : ℝ) ^ m * (b : ℝ) ^ t) /
                ((b : ℝ) - 1) ^ u.card := hbad_eq
          _ ≤ ((u.card.choose d : ℝ) * (b : ℝ) ^ d) *
                (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
              have hch : ((u.card - 1).choose d : ℝ) ≤ (u.card.choose d : ℝ) := by
                exact_mod_cast Nat.choose_le_choose d (Nat.sub_le u.card 1)
              rw [mul_div_assoc]; gcongr
      have hgood_le : ∑ v ∈ u.powerset.filter (fun v ↦ d < v.card), term v ≤
          (∑ k ∈ Finset.Ico (d + 1) (u.card + 1), (u.card.choose k : ℝ) * (b : ℝ) ^ k) *
            (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
        have hterm_good : ∀ v ∈ u.powerset.filter (fun v ↦ d < v.card),
            term v ≤ ((b : ℝ) ^ v.card) *
              (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
          intro v hv; rcases Finset.mem_filter.1 hv with ⟨hv_pow, hvc⟩
          have hsum_v : ∑ j : Fin s, ℓv v j = r + v.card := by
            simp_rw [hℓv_eq]; exact sum_ℓv_eq ℓ v hv_pow
          have hpairR : (cellPairCount b m s P (ℓv v) : ℝ) ≤ (b : ℝ) ^ m * (b : ℝ) ^ t := by
            exact_mod_cast cellPairCount_le_of_le hb hnet (by rw [hsum_v]; omega)
          calc term v ≤ |term v| := le_abs_self _
            _ = ((b : ℝ) ^ v.card / ((b : ℝ) - 1) ^ u.card) *
                  (cellPairCount b m s P (ℓv v) : ℝ) := by
                dsimp only [term]
                rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
                  mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hb1.le _),
                  abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ ((b : ℝ) ^ v.card / ((b : ℝ) - 1) ^ u.card) * ((b : ℝ) ^ m * (b : ℝ) ^ t) :=
                mul_le_mul_of_nonneg_left hpairR (div_nonneg (by positivity) (pow_nonneg hb1.le _))
            _ = ((b : ℝ) ^ v.card) * (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) := by
                ring
        calc ∑ v ∈ u.powerset.filter (fun v ↦ d < v.card), term v
            ≤ ∑ v ∈ u.powerset.filter (fun v ↦ d < v.card),
                ((b : ℝ) ^ v.card) * (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) :=
              Finset.sum_le_sum hterm_good
          _ = (∑ v ∈ u.powerset.filter (fun v ↦ d < v.card), (b : ℝ) ^ v.card) *
                (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card) :=
              (Finset.sum_mul _ _ _).symm
          _ = _ := by
              rw [sum_powerset_filter_card u (d < ·) (fun k ↦ (b : ℝ) ^ k)]
              congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hbin_le : (u.card.choose d : ℝ) * (b : ℝ) ^ d +
          ∑ k ∈ Finset.Ico (d + 1) (u.card + 1), (u.card.choose k : ℝ) * (b : ℝ) ^ k ≤
          ((b : ℝ) + 1) ^ u.card := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot (f := fun k ↦ (u.card.choose k : ℝ) * (b : ℝ) ^ k)
          (by omega : d < u.card + 1)]
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k ↦ (u.card.choose k : ℝ) * (b : ℝ) ^ k)
          (fun _ hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2 :
            Finset.Ico d (u.card + 1) ⊆ Finset.range (u.card + 1))
          (fun _ _ _ ↦ by positivity)
        have hbin := (add_pow (b : ℝ) (1 : ℝ) u.card).symm
        simp only [one_pow, mul_one] at hbin
        rw [← hbin]; exact hsub_le.trans_eq (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
      have htot := add_le_add hbad_le hgood_le
      rw [← add_mul, ← hsplit] at htot
      calc ((b ^ m : ℝ) ^ 2)⁻¹ * ∑ v ∈ u.powerset, term v
          ≤ ((b ^ m : ℝ) ^ 2)⁻¹ * (((b : ℝ) + 1) ^ u.card *
              (((b : ℝ) ^ m * (b : ℝ) ^ t) / ((b : ℝ) - 1) ^ u.card)) :=
            mul_le_mul_of_nonneg_left (htot.trans (mul_le_mul_of_nonneg_right hbin_le
              (div_nonneg (by positivity) (pow_nonneg hb1.le _)))) (by positivity)
        _ = (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ u.card * (b : ℝ) ^ t / (b ^ m : ℝ) := by
            rw [div_pow]; field_simp
        _ ≤ (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) := by gcongr

/-- Simplified `3 ^ s` form of the Dick–Pillichshammer gain-coefficient upper bound for `b ≥ 2`. -/
theorem owenGainCoeff_le_three_pow_of_isTMSNet {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (hnet : IsTMSNet b t m s P) {ℓ : Fin s → ℕ} (hℓ : ℓ ≠ 0) :
    owenGainCoeff b m s P ℓ ≤ (3 : ℝ) ^ s * (b : ℝ) ^ t / (b ^ m : ℝ) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hle3 : ((b : ℝ) + 1) / ((b : ℝ) - 1) ≤ 3 := by rw [div_le_iff₀ hb1]; linarith
  have hpow : (((b : ℝ) + 1) / ((b : ℝ) - 1)) ^ s ≤ (3 : ℝ) ^ s :=
    pow_le_pow_left₀ (by positivity) hle3 s
  refine (owenGainCoeff_le_of_isTMSNet hb hnet hℓ).trans ?_; gcongr

/-! ### Non-vacuous witness on the 2D Hammersley net -/

/-- Explicit nonzero witness: for the 2D Hammersley `(0, m, 2)`-net, the gain coefficient at
precision `![m + 1, 0]` equals `(b ^ m)⁻¹`. -/
theorem owenGainCoeff_hammersley2D {b m : ℕ} (hb : 1 < b) :
    owenGainCoeff b m 2 (hammersley2D b m) ![m + 1, 0] = ((b : ℝ) ^ m)⁻¹ := by
  have hbpos : 0 < b := by omega
  have hbm_ne : (b ^ m : ℝ) ≠ 0 := by positivity
  have hdiag : ∀ i₁ i₂ : Fin (b ^ m),
      (∏ j : Fin 2, owenKernel1D b ((![m + 1, 0] : Fin 2 → ℕ) j)
        (hammersley2D b m i₁ j) (hammersley2D b m i₂ j)) =
      if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂; rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      hammersley2D_apply_zero, owenKernel1D_zero, mul_one]
    by_cases heq : i₁ = i₂
    · subst heq; simp [owenKernel1D_self]
    · simp only [heq, ↓reduceIte]
      have hm_pos : 0 < m := by
        by_contra hm0; have hm' : m = 0 := by omega
        subst hm'
        have h1 : i₁.val < 1 := by simpa using i₁.isLt
        have h2 : i₂.val < 1 := by simpa using i₂.isLt
        exact heq (Fin.ext (by omega))
      have hex : ∃ d < m, digit b i₁.val d ≠ digit b i₂.val d := by
        by_contra hall; push Not at hall
        apply heq; refine Fin.ext (nat_eq_of_digit_eq hb fun d ↦ ?_)
        by_cases hd : d < m
        · exact hall d hd
        · push Not at hd; have hbpow : b ^ m ≤ b ^ d := Nat.pow_le_pow_right hbpos hd
          rw [digit_eq_zero_of_lt (i₁.isLt.trans_le hbpow), digit_eq_zero_of_lt
              (i₂.isLt.trans_le hbpow)]
      rcases hex with ⟨d, hd, hne⟩; have ha_lt : m - 1 - d < m := by omega
      have hcd : ∀ i : Fin (b ^ m),
          realDigit b ((i.val : ℝ) / (b : ℝ) ^ m) (m - 1 - d) = digit b i.val d := fun i ↦ by
        have hbp : (0 : ℝ) < (b : ℝ) ^ m := by positivity
        have hx2 : (i.val : ℝ) / (b : ℝ) ^ m < ((i.val + 1 : ℕ) : ℝ) / (b : ℝ) ^ m := by
            gcongr; omega
        rw [realDigit_of_mem_cell hb ha_lt le_rfl hx2, show m - 1 - (m - 1 - d) = d by omega]
      have hne_dig : realDigit b ((i₁.val : ℝ) / (b : ℝ) ^ m) (m - 1 - d) ≠
          realDigit b ((i₂.val : ℝ) / (b : ℝ) ^ m) (m - 1 - d) := by
        rw [hcd i₁, hcd i₂]; exact hne
      rw [owenKernel1D_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte,
        show ¬ ∀ a < m + 1, realDigit b ((i₁.val : ℝ) / (b : ℝ) ^ m) a =
          realDigit b ((i₂.val : ℝ) / (b : ℝ) ^ m) a from fun h ↦ hne_dig (h _ (by omega)),
        show ¬ ∀ a < m + 1 - 1, realDigit b ((i₁.val : ℝ) / (b : ℝ) ^ m) a =
          realDigit b ((i₂.val : ℝ) / (b : ℝ) ^ m) a from
            fun h ↦ hne_dig (h _ (by simpa using ha_lt))]
  rw [owenGainCoeff_def]
  simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; field_simp

/-- Non-vacuous positivity witness for `owenGainCoeff`. -/
theorem owenGainCoeff_hammersley2D_pos {b m : ℕ} (hb : 1 < b) :
    0 < owenGainCoeff b m 2 (hammersley2D b m) ![m + 1, 0] := by
  rw [owenGainCoeff_hammersley2D hb]; positivity

end QMC

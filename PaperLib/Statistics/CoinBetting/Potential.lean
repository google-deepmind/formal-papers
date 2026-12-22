module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Coin-Betting Log-Wealth Potential and Binary Relative Entropy Bridge

Formalizes the Orabona–Jun normalized coin-betting log-wealth potential $\Psi(z, \mu)$ and its
cumulative form $\psi_T(z, \mu) = T \cdot \Psi(z, \mu)$ for $z : \mathrm{Fin}\,T \to \mathbb{R}$,
along with parallel-axis and Popoviciu identities for `ProbabilityTheory.sampleVariance` (reused
from `PaperLib.Statistics.Nonparametric.HigherMoments`), Jensen half-interval reductions,
rational-grid suprema, joint Borel measurability, quasiconvexity in $\mu$, coordinatewise sample
monotonicity, and bridges to `binaryKL`.

## Main declarations
* `ProbabilityTheory.div_card_sum_sq_sub`, `ProbabilityTheory.inv_mul_sum_sq_sub`,
  `ProbabilityTheory.sampleVariance_le_mean_mul_one_sub`,
  `ProbabilityTheory.sampleVariance_le_quarter`, `ProbabilityTheory.sampleVariance_eq_of_binary`.
* `ProbabilityTheory.coinBettingObj`, `ProbabilityTheory.coinLogPotential`,
  `ProbabilityTheory.coinCumLogPotential`, `ProbabilityTheory.coinLogPotential_symm`,
  `ProbabilityTheory.coinCumLogPotential_symm`, `ProbabilityTheory.coinCumLogPotential_le_iff`.
* `ProbabilityTheory.avg_log_one_add_mul_sub_le_log_sampleMean`,
  `ProbabilityTheory.coinLogPotential_sampleMean`,
  `ProbabilityTheory.coinLogPotential_ne_top_of_mem_Ioo`,
  `ProbabilityTheory.coinLogPotential_eq_iSup_rat_Ioo`,
  `ProbabilityTheory.coinLogPotential_eq_iSup_rat`, `ProbabilityTheory.measurable_coinBettingObj`,
  `ProbabilityTheory.measurable_coinLogPotential`,
  `ProbabilityTheory.measurable_coinCumLogPotential`.
* `ProbabilityTheory.coinLogPotential_eq_iSup_nonpos_of_sampleMean_le`,
  `ProbabilityTheory.coinLogPotential_eq_iSup_nonneg_of_le_sampleMean`,
  `ProbabilityTheory.monotoneOn_coinLogPotential_Icc_one`,
  `ProbabilityTheory.antitoneOn_coinLogPotential_zero_Icc`,
  `ProbabilityTheory.quasiconvexOn_coinLogPotential`,
  `ProbabilityTheory.coinLogPotential_le_of_le_of_sampleMean_le`,
  `ProbabilityTheory.coinLogPotential_ge_of_le_of_le_sampleMean`.
* `ProbabilityTheory.binaryKL_sampleMean_le_coinLogPotential`,
  `ProbabilityTheory.coinLogPotential_eq_zero_iff`,
  `ProbabilityTheory.coinCumLogPotential_eq_zero_iff`,
  `ProbabilityTheory.coinLogPotential_eq_binaryKL_of_binary`,
  `ProbabilityTheory.mul_binaryKL_sampleMean_le_coinCumLogPotential`,
  `ProbabilityTheory.coinCumLogPotential_eq_mul_binaryKL_of_binary`,
  `ProbabilityTheory.exists_nontrivial_coinLogPotential_pos_and_top`.

## References

* Eugenio Clerico, Hamish E Flynn, Patrick Rebeschini, *Uniform mean estimation for monotonic
  processes*, arXiv:2502.01244 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Real MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Empirical mean and variance helpers -/
section SampleStats
variable {ι : Type*} [Fintype ι]

lemma sampleVariance_apply (z : ι → ℝ) :
    sampleVariance z = (∑ i : ι, (z i - sampleMean z) ^ 2) / (Fintype.card ι : ℝ) := rfl

lemma sampleMean_eq_inv_mul_sum {T : ℕ} (z : Fin T → ℝ) :
    sampleMean z = (T : ℝ)⁻¹ * ∑ t : Fin T, z t := by simp [sampleMean_apply, div_eq_inv_mul]

lemma sampleVariance_eq_inv_mul_sum {T : ℕ} (z : Fin T → ℝ) :
    sampleVariance z = (T : ℝ)⁻¹ * ∑ t : Fin T, (z t - sampleMean z) ^ 2 := by
  simp [sampleVariance_apply, div_eq_inv_mul]

lemma sampleMean_mem_Icc [Nonempty ι] {a b : ℝ} {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc a b) :
    sampleMean z ∈ Icc a b := by
  have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [sampleMean_apply, mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨(by simp [mul_comm] : a * (Fintype.card ι : ℝ) = ∑ _ : ι, a) ▸
    Finset.sum_le_sum fun i _ ↦ (hz i).1,
    (Finset.sum_le_sum fun i _ ↦ (hz i).2).trans_eq (by simp [mul_comm])⟩

lemma sampleMean_mem_Icc_zero_one {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    sampleMean z ∈ Icc (0 : ℝ) 1 := by
  rcases isEmpty_or_nonempty ι with _ | _ <;> [simp; exact sampleMean_mem_Icc hz]

lemma sampleMean_mem_Icc_of_binary {z : ι → ℝ} (hbin : ∀ i, z i = 0 ∨ z i = 1) :
    sampleMean z ∈ Icc (0 : ℝ) 1 :=
  sampleMean_mem_Icc_zero_one fun i ↦ by rcases hbin i with h | h <;> simp [h]

lemma sampleMean_one_sub [Nonempty ι] (z : ι → ℝ) :
    sampleMean (fun i ↦ 1 - z i) = 1 - sampleMean z := by
  simp [sampleMean_apply, Finset.sum_sub_distrib, sub_div]

lemma sampleMean_eq_zero_iff [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    sampleMean z = 0 ↔ ∀ i, z i = 0 := by
  rw [sampleMean_apply, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hz i]; simp

lemma sampleMean_eq_one_iff [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, z i ≤ 1) :
    sampleMean z = 1 ↔ ∀ i, z i = 1 := by
  have h := sampleMean_eq_zero_iff (z := fun i ↦ 1 - z i) (fun i ↦ sub_nonneg.mpr (hz i))
  rw [sampleMean_one_sub, sub_eq_zero] at h
  exact (eq_comm.trans h).trans (forall_congr' fun _ ↦ sub_eq_zero.trans eq_comm)

@[fun_prop] lemma continuous_sampleMean : Continuous (sampleMean : (ι → ℝ) → ℝ) := by
  rw [show (sampleMean : (ι → ℝ) → ℝ) = fun z ↦ (∑ i : ι, z i) / (Fintype.card ι : ℝ) from
    funext sampleMean_apply]; fun_prop

@[fun_prop] lemma measurable_sampleMean : Measurable (sampleMean : (ι → ℝ) → ℝ) :=
  continuous_sampleMean.measurable

lemma sampleVariance_one_sub (z : ι → ℝ) :
    sampleVariance (fun i ↦ 1 - z i) = sampleVariance z := by
  rcases isEmpty_or_nonempty ι with _ | _; · simp
  simp only [sampleVariance_apply, sampleMean_one_sub]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Average deviation from $\mu$ on `Fin T` for `1 ≤ T`. -/
lemma inv_mul_sum_sub {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (μ : ℝ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (z t - μ) = sampleMean z - μ := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← sampleMean_eq_inv_mul_sum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Parallel-axis identity: mean squared deviation equals variance plus $(\bar{z} - \mu)^2$. -/
theorem div_card_sum_sq_sub [Nonempty ι] (z : ι → ℝ) (μ : ℝ) :
    (∑ i : ι, (z i - μ) ^ 2) / (Fintype.card ι : ℝ) =
      sampleVariance z + (sampleMean z - μ) ^ 2 := by
  have hcross : ∑ i : ι, (z i - sampleMean z) = 0 := by
    simpa [centerVec_apply] using sum_centerVec z
  simp_rw [show ∀ i : ι, (z i - μ) ^ 2 = (z i - sampleMean z) ^ 2 +
    2 * (sampleMean z - μ) * (z i - sampleMean z) + (sampleMean z - μ) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    sampleVariance_apply]

/-- Parallel-axis identity on `Fin T` for `1 ≤ T`. -/
theorem inv_mul_sum_sq_sub {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (μ : ℝ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (z t - μ) ^ 2 = sampleVariance z + (sampleMean z - μ) ^ 2 := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩; simpa [div_eq_inv_mul] using div_card_sum_sq_sub z μ

/-- Second-moment upper bound on `[0, 1]`-valued samples:
`sampleVariance z ≤ sampleMean z * (1 - sampleMean z)`. -/
theorem sampleVariance_le_mean_mul_one_sub {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    sampleVariance z ≤ sampleMean z * (1 - sampleMean z) := by
  rcases isEmpty_or_nonempty ι with _ | _; · simp
  have hpa := div_card_sum_sq_sub z 0; simp only [sub_zero] at hpa
  have hdiv : (∑ i : ι, z i ^ 2) / (Fintype.card ι : ℝ) ≤ sampleMean z :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ by nlinarith [(hz i).1, (hz i).2])
      (Nat.cast_nonneg _)
  nlinarith

/-- Popoviciu's inequality: any `[0, 1]`-valued sample has empirical variance at most `1 / 4`. -/
theorem sampleVariance_le_quarter {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    sampleVariance z ≤ 1 / 4 := by
  have := sampleVariance_le_mean_mul_one_sub hz; nlinarith [sq_nonneg (sampleMean z - 1 / 2)]

lemma sampleVariance_le_one {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) : sampleVariance z ≤ 1 :=
  (sampleVariance_le_quarter hz).trans (by norm_num)

/-- For `{0, 1}`-valued samples, `sampleVariance z = sampleMean z * (1 - sampleMean z)`. -/
theorem sampleVariance_eq_of_binary {z : ι → ℝ} (hz : ∀ i, z i = 0 ∨ z i = 1) :
    sampleVariance z = sampleMean z * (1 - sampleMean z) := by
  rcases isEmpty_or_nonempty ι with _ | _; · simp
  have hpa := div_card_sum_sq_sub z 0; simp only [sub_zero] at hpa
  have hsq : ∑ i : ι, z i ^ 2 = ∑ i : ι, z i :=
    Finset.sum_congr rfl fun i _ ↦ by rcases hz i with h | h <;> simp [h]
  rw [hsq, ← sampleMean_apply] at hpa; linarith

private lemma one_sub_mem_Icc {T : ℕ} {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) :
    ∀ t : Fin T, 1 - z t ∈ Icc (0 : ℝ) 1 :=
  fun t ↦ ⟨sub_nonneg.mpr (hz t).2, by linarith [(hz t).1]⟩

private lemma avg_affine {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (a b : ℝ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (z t * a + (1 - z t) * b) =
      sampleMean z * a + (1 - sampleMean z) * b := by
  have hne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sampleMean_eq_inv_mul_sum]
  field_simp
end SampleStats

/-! ### Guarded coin-betting objective and log-wealth potentials -/
section PotentialDefs
variable {T : ℕ}

/-- Guarded normalized coin-betting log-wealth objective, returning `0` if any factor `≤ 0`. -/
noncomputable def coinBettingObj (z : Fin T → ℝ) (μ α : ℝ) : ℝ≥0∞ :=
  if ∀ t : Fin T, 0 < 1 + α * (z t - μ) then
    ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + α * (z t - μ))) else 0

lemma coinBettingObj_def (z : Fin T → ℝ) (μ α : ℝ) : coinBettingObj z μ α =
    if ∀ t : Fin T, 0 < 1 + α * (z t - μ) then
      ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + α * (z t - μ))) else 0 := rfl

lemma coinBettingObj_of_pos {z : Fin T → ℝ} {μ α : ℝ}
    (hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)) : coinBettingObj z μ α =
      ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + α * (z t - μ))) := ite_eq_left hpos

lemma coinBettingObj_of_not_pos {z : Fin T → ℝ} {μ α : ℝ}
    (hnot : ¬∀ t : Fin T, 0 < 1 + α * (z t - μ)) : coinBettingObj z μ α = 0 := ite_eq_right hnot

@[simp, grind =] lemma coinBettingObj_zero (z : Fin T → ℝ) (μ : ℝ) :
    coinBettingObj z μ 0 = 0 := by rw [coinBettingObj_of_pos fun _ ↦ by norm_num]; simp

@[simp, grind =] lemma coinBettingObj_fin_zero (z : Fin 0 → ℝ) (μ α : ℝ) :
    coinBettingObj z μ α = 0 := by rw [coinBettingObj_of_pos fun t ↦ Fin.elim0 t]; simp

lemma coinBettingObj_symm (z : Fin T → ℝ) (μ α : ℝ) :
    coinBettingObj (fun t ↦ 1 - z t) (1 - μ) (-α) = coinBettingObj z μ α := by
  simp only [coinBettingObj_def,
    show ∀ t : Fin T, 1 + -α * (1 - z t - (1 - μ)) = 1 + α * (z t - μ) from fun _ ↦ by ring]

/-- Normalized Orabona–Jun coin-betting log-wealth potential $\Psi(z, \mu) \in [0, \infty]$. -/
noncomputable def coinLogPotential (z : Fin T → ℝ) (μ : ℝ) : ℝ≥0∞ :=
  if μ ∈ Ioo (0 : ℝ) 1 then ⨆ α ∈ Icc (-(1 - μ)⁻¹) μ⁻¹, coinBettingObj z μ α
  else if μ = 0 then if ∀ t : Fin T, z t = 0 then 0 else ⊤
  else if μ = 1 then if ∀ t : Fin T, z t = 1 then 0 else ⊤ else ⊤

lemma coinLogPotential_def (z : Fin T → ℝ) (μ : ℝ) : coinLogPotential z μ =
    if μ ∈ Ioo (0 : ℝ) 1 then ⨆ α ∈ Icc (-(1 - μ)⁻¹) μ⁻¹, coinBettingObj z μ α
    else if μ = 0 then if ∀ t : Fin T, z t = 0 then 0 else ⊤
    else if μ = 1 then if ∀ t : Fin T, z t = 1 then 0 else ⊤ else ⊤ := rfl

lemma coinLogPotential_of_mem_Ioo (z : Fin T → ℝ) {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    coinLogPotential z μ = ⨆ α ∈ Icc (-(1 - μ)⁻¹) μ⁻¹, coinBettingObj z μ α := ite_eq_left hμ

@[simp, grind =] lemma coinLogPotential_zero (z : Fin T → ℝ) :
    coinLogPotential z 0 = if ∀ t : Fin T, z t = 0 then 0 else ⊤ := by simp [coinLogPotential_def]

@[simp, grind =] lemma coinLogPotential_one (z : Fin T → ℝ) :
    coinLogPotential z 1 = if ∀ t : Fin T, z t = 1 then 0 else ⊤ := by simp [coinLogPotential_def]

lemma coinLogPotential_of_not_mem_Icc (z : Fin T → ℝ) {μ : ℝ} (hμ : μ ∉ Icc (0 : ℝ) 1) :
    coinLogPotential z μ = ⊤ := by
  simp only [coinLogPotential_def, show μ ∉ Ioo (0 : ℝ) 1 from fun h ↦ hμ ⟨h.1.le, h.2.le⟩,
    show μ ≠ 0 from fun h ↦ hμ (by simp [h]), show μ ≠ 1 from fun h ↦ hμ (by simp [h]), ↓reduceIte]

lemma coinLogPotential_fin_zero (z : Fin 0 → ℝ) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    coinLogPotential z μ = 0 := by
  rcases hμ.1.eq_or_lt with rfl | h0; · simp
  rcases hμ.2.eq_or_lt with rfl | h1; · simp
  simp [coinLogPotential_of_mem_Ioo z ⟨h0, h1⟩]

lemma coinBettingObj_le_coinLogPotential (z : Fin T → ℝ) {μ α : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Icc (-(1 - μ)⁻¹) μ⁻¹) :
    coinBettingObj z μ α ≤ coinLogPotential z μ := by
  rw [coinLogPotential_of_mem_Ioo z hμ]
  exact le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) α hα

/-- Reflection symmetry of `coinLogPotential` under `(z, μ) ↦ (1 - z, 1 - μ)`. -/
theorem coinLogPotential_symm (z : Fin T → ℝ) (μ : ℝ) :
    coinLogPotential (fun t ↦ 1 - z t) (1 - μ) = coinLogPotential z μ := by
  have hle (u : Fin T → ℝ) (v : ℝ) :
      coinLogPotential (fun t ↦ 1 - u t) (1 - v) ≤ coinLogPotential u v := by
    by_cases hv : v ∈ Ioo (0 : ℝ) 1
    · rw [coinLogPotential_of_mem_Ioo _ ⟨sub_pos.mpr hv.2, by linarith [hv.1]⟩,
        coinLogPotential_of_mem_Ioo _ hv]
      refine iSup₂_le fun α hα ↦ ?_; rw [sub_sub_cancel] at hα
      rw [show coinBettingObj (fun t ↦ 1 - u t) (1 - v) α = coinBettingObj u v (-α) by
        simpa [neg_neg] using coinBettingObj_symm u v (-α)]
      exact le_iSup₂ (f := fun β _ ↦ coinBettingObj u v β) (-α)
        ⟨by linarith [hα.2], by linarith [hα.1]⟩
    · by_cases h0 : v = 0; · subst h0; simp [sub_eq_self]
      by_cases h1 : v = 1
      · subst h1
        have hiff : (∀ t : Fin T, 1 - u t = 0) ↔ ∀ t : Fin T, u t = 1 :=
          forall_congr' fun _ ↦ sub_eq_zero.trans eq_comm
        simp only [sub_self, coinLogPotential_zero, coinLogPotential_one, hiff]; exact le_rfl
      rw [coinLogPotential_of_not_mem_Icc _ fun hm ↦
        hv ⟨lt_of_le_of_ne hm.1 (Ne.symm h0), lt_of_le_of_ne hm.2 h1⟩]; exact le_top
  exact le_antisymm (hle z μ) (by simpa [sub_sub_cancel] using hle (fun t ↦ 1 - z t) (1 - μ))

/-- Cumulative coin-betting log-wealth potential $\psi_T(z, \mu) = T \cdot \Psi(z, \mu)$. -/
noncomputable def coinCumLogPotential (z : Fin T → ℝ) (μ : ℝ) : ℝ≥0∞ :=
  (T : ℝ≥0∞) * coinLogPotential z μ

lemma coinCumLogPotential_def (z : Fin T → ℝ) (μ : ℝ) :
    coinCumLogPotential z μ = (T : ℝ≥0∞) * coinLogPotential z μ := rfl

@[simp, grind =] lemma coinCumLogPotential_fin_zero (z : Fin 0 → ℝ) (μ : ℝ) :
    coinCumLogPotential z μ = 0 := by simp [coinCumLogPotential_def]

@[grind =] lemma coinCumLogPotential_zero (z : Fin T → ℝ) :
    coinCumLogPotential z 0 = if ∀ t : Fin T, z t = 0 then 0 else ⊤ := by
  rw [coinCumLogPotential_def, coinLogPotential_zero]; by_cases h : ∀ t : Fin T, z t = 0
  · rw [ite_eq_left h, mul_zero]
  · rw [ite_eq_right h]; push Not at h; obtain ⟨t₀, _⟩ := h
    exact ENNReal.mul_top ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr (Nat.pos_iff_ne_zero.mp t₀.pos))

@[grind =] lemma coinCumLogPotential_one (z : Fin T → ℝ) :
    coinCumLogPotential z 1 = if ∀ t : Fin T, z t = 1 then 0 else ⊤ := by
  rw [coinCumLogPotential_def, coinLogPotential_one]; by_cases h : ∀ t : Fin T, z t = 1
  · rw [ite_eq_left h, mul_zero]
  · rw [ite_eq_right h]; push Not at h; obtain ⟨t₀, _⟩ := h
    exact ENNReal.mul_top ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr (Nat.pos_iff_ne_zero.mp t₀.pos))

/-- Reflection symmetry of `coinCumLogPotential`. -/
theorem coinCumLogPotential_symm (z : Fin T → ℝ) (μ : ℝ) :
    coinCumLogPotential (fun t ↦ 1 - z t) (1 - μ) = coinCumLogPotential z μ := by
  simp only [coinCumLogPotential_def, coinLogPotential_symm]

lemma coinCumLogPotential_le_iff (hT : 1 ≤ T) (z : Fin T → ℝ) (μ : ℝ) (C : ℝ≥0∞) :
    coinCumLogPotential z μ ≤ C ↔ coinLogPotential z μ ≤ C / (T : ℝ≥0∞) := by
  rw [coinCumLogPotential_def, mul_comm, ENNReal.le_div_iff_mul_le
    (Or.inl ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr (by omega))) (Or.inl (ENNReal.natCast_ne_top T))]
end PotentialDefs

/-! ### Jensen bounds, finiteness, rational-grid supremum, and Borel measurability -/
section JensenAndMeasurability
private lemma continuousAt_sum {α : Type*} {s : Finset α} {g : α → ℝ → ℝ} {x : ℝ}
    (hg : ∀ i ∈ s, ContinuousAt (g i) x) : ContinuousAt (fun y ↦ ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma avg_one_add {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (μ α : ℝ) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, (1 + α * (z t - μ)) = 1 + α * (sampleMean z - μ) := by
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), ← Finset.mul_sum,
    mul_left_comm, inv_mul_sum_sub hT z μ]

private lemma mean_factor_pos {T : ℕ} (hT : 1 ≤ T) {z : Fin T → ℝ} {μ α : ℝ}
    (hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)) : 0 < 1 + α * (sampleMean z - μ) := by
  rw [← avg_one_add hT z μ α]; have : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun t _ ↦ hpos t) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)

/-- Jensen's inequality for the average coin-betting log-wealth. -/
theorem avg_log_one_add_mul_sub_le_log_sampleMean {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ)
    {μ α : ℝ} (hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + α * (z t - μ)) ≤
      Real.log (1 + α * (sampleMean z - μ)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (fun _ _ ↦ by positivity : ∀ t ∈ (Finset.univ : Finset (Fin T)), (0 : ℝ) ≤ (T : ℝ)⁻¹)
    (by simp [mul_inv_cancel₀ hTpos.ne'])
    (p := fun t : Fin T ↦ 1 + α * (z t - μ)) (fun t _ ↦ hpos t)
  simp only [smul_eq_mul] at hj; rwa [← Finset.mul_sum, ← Finset.mul_sum, avg_one_add hT] at hj

/-- For `1 ≤ T` and `z ∈ [0, 1]^T`, `coinLogPotential z (sampleMean z) = 0`. -/
theorem coinLogPotential_sampleMean {T : ℕ} (hT : 1 ≤ T) {z : Fin T → ℝ}
    (hz : ∀ t : Fin T, z t ∈ Icc (0 : ℝ) 1) : coinLogPotential z (sampleMean z) = 0 := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩; have hm := sampleMean_mem_Icc_zero_one hz
  rcases hm.1.eq_or_lt with h0 | h0
  · rw [← h0, coinLogPotential_zero]; simp [(sampleMean_eq_zero_iff fun t ↦ (hz t).1).mp h0.symm]
  rcases hm.2.eq_or_lt with h1 | h1
  · rw [h1, coinLogPotential_one]; simp [(sampleMean_eq_one_iff fun t ↦ (hz t).2).mp h1]
  rw [coinLogPotential_of_mem_Ioo z ⟨h0, h1⟩]; refine le_antisymm (iSup₂_le fun α _ ↦ ?_) bot_le
  by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - sampleMean z)
  · rw [coinBettingObj_of_pos hpos, ENNReal.ofReal_eq_zero.mpr
      (by simpa using avg_log_one_add_mul_sub_le_log_sampleMean hT z hpos)]
  · rw [coinBettingObj_of_not_pos hpos]

/-- For `z ∈ [0, 1]^T`, `coinCumLogPotential z (sampleMean z) = 0`. -/
theorem coinCumLogPotential_sampleMean {T : ℕ} {z : Fin T → ℝ}
    (hz : ∀ t : Fin T, z t ∈ Icc (0 : ℝ) 1) : coinCumLogPotential z (sampleMean z) = 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact coinCumLogPotential_fin_zero z _
  · rw [coinCumLogPotential_def, coinLogPotential_sampleMean hT hz, mul_zero]

/-- For every `μ ∈ (0, 1)`, `coinLogPotential z μ` is finite. -/
theorem coinLogPotential_ne_top_of_mem_Ioo {T : ℕ} (z : Fin T → ℝ) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) : coinLogPotential z μ ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp [coinLogPotential_fin_zero z ⟨hμ.1.le, hμ.2.le⟩]
  set M := max (1 - μ)⁻¹ μ⁻¹
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (show coinLogPotential z μ ≤
      ENNReal.ofReal (Real.log (1 + M * |sampleMean z - μ|)) by
    rw [coinLogPotential_of_mem_Ioo z hμ]; refine iSup₂_le fun α hα ↦ ?_
    by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)
    · rw [coinBettingObj_of_pos hpos]
      have hprod : α * (sampleMean z - μ) ≤ M * |sampleMean z - μ| := (le_abs_self _).trans <|
        (abs_mul α _).le.trans (mul_le_mul_of_nonneg_right (abs_le.mpr
          ⟨by linarith [hα.1, le_max_left (1 - μ)⁻¹ μ⁻¹], hα.2.trans (le_max_right _ _)⟩)
          (abs_nonneg _))
      exact ENNReal.ofReal_le_ofReal <| (avg_log_one_add_mul_sub_le_log_sampleMean hTpos z
        hpos).trans (Real.log_le_log (mean_factor_pos hTpos hpos) (by linarith))
    · rw [coinBettingObj_of_not_pos hpos]; exact bot_le)

/-- For every `μ ∈ (0, 1)`, `coinCumLogPotential z μ` is finite. -/
theorem coinCumLogPotential_ne_top_of_mem_Ioo {T : ℕ} (z : Fin T → ℝ) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) : coinCumLogPotential z μ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top T) (coinLogPotential_ne_top_of_mem_Ioo z hμ)

/-- Rational-grid representation of `coinLogPotential` over `ℚ ∩ (-(1 - μ)⁻¹, μ⁻¹)`. -/
theorem coinLogPotential_eq_iSup_rat_Ioo {T : ℕ} (z : Fin T → ℝ) {μ : ℝ}
    (hμ : μ ∈ Ioo (0 : ℝ) 1) : coinLogPotential z μ =
      ⨆ q : ℚ, if (q : ℝ) ∈ Ioo (-(1 - μ)⁻¹) μ⁻¹ then coinBettingObj z μ q else 0 := by
  rw [coinLogPotential_of_mem_Ioo z hμ]; set a := -(1 - μ)⁻¹; set b := μ⁻¹
  have hab : a < b := by
    linarith [neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr hμ.2)), inv_pos.mpr hμ.1]
  set S : ℝ≥0∞ := ⨆ q : ℚ, if (q : ℝ) ∈ Ioo a b then coinBettingObj z μ q else 0
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup_le fun q ↦ by
    split_ifs with hq
    exacts [le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) (q : ℝ) ⟨hq.1.le, hq.2.le⟩, bot_le])
  by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)
  · rw [coinBettingObj_of_pos hpos]; by_cases hSt : S = ⊤; · simp [hSt]
    rw [ENNReal.ofReal_le_iff_le_toReal hSt]
    set f : ℝ → ℝ := fun β ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + β * (z t - μ))
    have hopen : IsOpen {β : ℝ | ∀ t : Fin T, 0 < 1 + β * (z t - μ)} := by
      rw [ofPred_forall]; exact isOpen_iInter_of_finite fun t ↦
        isOpen_Ioi.preimage (f := fun β : ℝ ↦ 1 + β * (z t - μ)) (by fun_prop)
    have hcont : ContinuousAt f α := continuousAt_const.mul <|
      continuousAt_sum fun t _ ↦ ContinuousAt.log (by fun_prop) (hpos t).ne'
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rcases Metric.isOpen_iff.mp hopen α hpos with ⟨δ₁, hδ₁, hb₁⟩
    rcases Metric.continuousAt_iff.mp hcont ε hε with ⟨δ₂, hδ₂, hb₂⟩
    set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    rcases exists_rat_btwn (max_lt (lt_min hab (by linarith [hα.1]))
      (lt_min (by linarith [hα.2]) (by linarith)) : max a (α - δ) < min b (α + δ)) with
      ⟨q, hql, hqr⟩
    have hd : dist (q : ℝ) α < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hqr.trans_le (min_le_right _ _)],
        by linarith [(le_max_right _ _).trans_lt hql]⟩
    have hq_le : f q ≤ S.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hSt,
        ← coinBettingObj_of_pos (hb₁ (hd.trans_le (min_le_left _ _)))]
      exact le_iSup_of_le q
        (by simp [show (q : ℝ) ∈ Ioo a b from ⟨(le_max_left _ _).trans_lt hql,
          hqr.trans_le (min_le_left _ _)⟩])
    have hdist_f : |f q - f α| < ε := by
      simpa [Real.dist_eq] using hb₂ (hd.trans_le (min_le_right _ _))
    linarith [(abs_sub_lt_iff.mp hdist_f).2]
  · rw [coinBettingObj_of_not_pos hpos]; exact bot_le

/-- Rational-grid representation of `coinLogPotential` over `ℚ ∩ [-(1 - μ)⁻¹, μ⁻¹]`. -/
theorem coinLogPotential_eq_iSup_rat {T : ℕ} (z : Fin T → ℝ) {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    coinLogPotential z μ =
      ⨆ q : ℚ, if (q : ℝ) ∈ Icc (-(1 - μ)⁻¹) μ⁻¹ then coinBettingObj z μ q else 0 := by
  refine le_antisymm ?_ (iSup_le fun q ↦ by
    split_ifs with hq; exacts [coinBettingObj_le_coinLogPotential z hμ hq, bot_le])
  rw [coinLogPotential_eq_iSup_rat_Ioo z hμ]; refine iSup_le fun q ↦ le_iSup_of_le q ?_
  split_ifs with h1 h2; exacts [le_rfl, (h2 ⟨h1.1.le, h1.2.le⟩).elim, bot_le, le_rfl]

/-- Joint Borel measurability of `(z, μ) ↦ coinBettingObj z μ α`. -/
theorem measurable_coinBettingObj {T : ℕ} (α : ℝ) :
    Measurable fun p : (Fin T → ℝ) × ℝ ↦ coinBettingObj p.1 p.2 α := by
  have hopen : IsOpen {p : (Fin T → ℝ) × ℝ | ∀ t : Fin T, 0 < 1 + α * (p.1 t - p.2)} := by
    rw [ofPred_forall]; exact isOpen_iInter_of_finite fun t ↦
      isOpen_Ioi.preimage (f := fun p : (Fin T → ℝ) × ℝ ↦ 1 + α * (p.1 t - p.2)) (by fun_prop)
  have hval : Measurable fun p : (Fin T → ℝ) × ℝ ↦
      ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (1 + α * (p.1 t - p.2))) :=
    ENNReal.measurable_ofReal.comp <| measurable_const.mul <|
      Finset.measurable_sum _ fun t _ ↦ Real.measurable_log.comp (by fun_prop)
  simpa only [coinBettingObj_def] using hval.ite hopen.measurableSet measurable_const

/-- Joint Borel measurability of `(z, μ) ↦ coinLogPotential z μ`. -/
theorem measurable_coinLogPotential {T : ℕ} :
    Measurable fun p : (Fin T → ℝ) × ℝ ↦ coinLogPotential p.1 p.2 := by
  have hrat : Measurable fun p : (Fin T → ℝ) × ℝ ↦
      ⨆ q : ℚ, if (q : ℝ) ∈ Icc (-(1 - p.2)⁻¹) p.2⁻¹ then coinBettingObj p.1 p.2 q else 0 :=
    Measurable.iSup fun q ↦ (measurable_coinBettingObj (q : ℝ)).ite
      ((measurableSet_le (by fun_prop : Measurable fun p : (Fin T → ℝ) × ℝ ↦ -(1 - p.2)⁻¹)
        measurable_const).inter (measurableSet_le measurable_const (by fun_prop))) measurable_const
  have hcs (c : ℝ) : MeasurableSet {p : (Fin T → ℝ) × ℝ | ∀ t : Fin T, p.1 t = c} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun t ↦
      (isClosed_singleton.preimage ((continuous_apply t).comp continuous_fst)).measurableSet
  rw [show (fun p : (Fin T → ℝ) × ℝ ↦ coinLogPotential p.1 p.2) = fun p ↦
      if p.2 ∈ Ioo (0 : ℝ) 1 then
        ⨆ q : ℚ, if (q : ℝ) ∈ Icc (-(1 - p.2)⁻¹) p.2⁻¹ then coinBettingObj p.1 p.2 q else 0
      else if p.2 = 0 then if ∀ t : Fin T, p.1 t = 0 then 0 else ⊤
      else if p.2 = 1 then if ∀ t : Fin T, p.1 t = 1 then 0 else ⊤ else ⊤ by
    ext p; by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · simp only [hp, ↓reduceIte, coinLogPotential_eq_iSup_rat p.1 hp]
    · simp only [coinLogPotential_def, hp, ↓reduceIte]]
  exact hrat.ite (isOpen_Ioo.preimage continuous_snd).measurableSet
    ((measurable_const.ite (hcs 0) measurable_const).ite
      (isClosed_singleton.preimage continuous_snd).measurableSet
      ((measurable_const.ite (hcs 1) measurable_const).ite
        (isClosed_singleton.preimage continuous_snd).measurableSet measurable_const))

/-- Joint Borel measurability of `(z, μ) ↦ coinCumLogPotential z μ`. -/
theorem measurable_coinCumLogPotential {T : ℕ} :
    Measurable fun p : (Fin T → ℝ) × ℝ ↦ coinCumLogPotential p.1 p.2 :=
  measurable_const.mul measurable_coinLogPotential
end JensenAndMeasurability

/-! ### Half-interval reductions, quasiconvexity, and sample monotonicity -/
section QuasiconvexityAndSampleMono
variable {T : ℕ}

private lemma coinBettingObj_le_of_factor_le {u v : Fin T → ℝ} {μ₁ μ₂ α : ℝ}
    (hle : ∀ t : Fin T, 1 + α * (u t - μ₁) ≤ 1 + α * (v t - μ₂)) :
    coinBettingObj u μ₁ α ≤ coinBettingObj v μ₂ α := by
  by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (u t - μ₁)
  · rw [coinBettingObj_of_pos hpos, coinBettingObj_of_pos fun t ↦ (hpos t).trans_le (hle t)]
    exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t _ ↦ Real.log_le_log (hpos t) (hle t)) (by positivity)
  · rw [coinBettingObj_of_not_pos hpos]; exact bot_le

variable (hT : 1 ≤ T)
include hT

/-- Half-interval reduction above `sampleMean z`: supremum restricts to `[-(1 - μ)⁻¹, 0]`. -/
theorem coinLogPotential_eq_iSup_nonpos_of_sampleMean_le (z : Fin T → ℝ)
    {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) (hμz : sampleMean z ≤ μ) :
    coinLogPotential z μ = ⨆ α ∈ Icc (-(1 - μ)⁻¹) 0, coinBettingObj z μ α := by
  rw [coinLogPotential_of_mem_Ioo z hμ]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup₂_le fun α hα ↦
    le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) α ⟨hα.1, hα.2.trans (inv_nonneg.mpr hμ.1.le)⟩)
  rcases le_or_gt α 0 with hα0 | hαpos
  · exact le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) α ⟨hα.1, hα0⟩
  · by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - μ)
    · rw [coinBettingObj_of_pos hpos, ENNReal.ofReal_eq_zero.mpr <|
        (avg_log_one_add_mul_sub_le_log_sampleMean hT z hpos).trans
          (Real.log_nonpos (mean_factor_pos hT hpos).le (by nlinarith))]; exact bot_le
    · rw [coinBettingObj_of_not_pos hpos]; exact bot_le

/-- Half-interval reduction below `sampleMean z`: supremum restricts to `[0, μ⁻¹]`. -/
theorem coinLogPotential_eq_iSup_nonneg_of_le_sampleMean (z : Fin T → ℝ)
    {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) (hμz : μ ≤ sampleMean z) :
    coinLogPotential z μ = ⨆ α ∈ Icc 0 μ⁻¹, coinBettingObj z μ α := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rw [← coinLogPotential_symm z μ, coinLogPotential_eq_iSup_nonpos_of_sampleMean_le hT _
    ⟨sub_pos.mpr hμ.2, by linarith [hμ.1]⟩ (by rw [sampleMean_one_sub]; linarith), sub_sub_cancel]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup₂_le fun α hα ↦ ?_)
  · rw [show coinBettingObj (fun t ↦ 1 - z t) (1 - μ) α = coinBettingObj z μ (-α) by
      simpa [neg_neg] using coinBettingObj_symm z μ (-α)]
    exact le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) (-α)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
  · rw [← coinBettingObj_symm z μ α]
    exact le_iSup₂ (f := fun β _ ↦ coinBettingObj (fun t ↦ 1 - z t) (1 - μ) β) (-α)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩

section Mono
variable {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1)
include hz

/-- Monotonicity of `coinLogPotential z` on `[sampleMean z, 1]`. -/
theorem monotoneOn_coinLogPotential_Icc_one :
    MonotoneOn (coinLogPotential z) (Icc (sampleMean z) 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ h₁₂; have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hm := sampleMean_mem_Icc_zero_one hz; rcases h₁₂.eq_or_lt with rfl | hlt; · exact le_rfl
  rcases (hm.1.trans hμ₁.1).eq_or_lt with hμ₁0 | hμ₁pos
  · simp [← hμ₁0, (sampleMean_eq_zero_iff fun t ↦ (hz t).1).mp
      (le_antisymm (hμ₁.1.trans_eq hμ₁0.symm) hm.1)]
  rcases hμ₂.2.eq_or_lt with rfl | hμ₂lt
  · by_cases hall : ∀ t : Fin T, z t = 1
    · linarith [(sampleMean_eq_one_iff fun t ↦ (hz t).2).mpr hall, hμ₁.1, hlt]
    · simp [hall]
  rw [coinLogPotential_eq_iSup_nonpos_of_sampleMean_le hT z ⟨hμ₁pos, hlt.trans hμ₂lt⟩ hμ₁.1]
  refine iSup₂_le fun α hα ↦ ?_
  have hinv : (1 - μ₁)⁻¹ ≤ (1 - μ₂)⁻¹ := inv_anti₀ (sub_pos.mpr hμ₂lt) (sub_le_sub_left hlt.le 1)
  exact (coinBettingObj_le_of_factor_le fun t ↦ by nlinarith [hα.2, hlt.le]).trans
    (coinBettingObj_le_coinLogPotential z ⟨hμ₁pos.trans hlt, hμ₂lt⟩
      ⟨by linarith [hα.1], hα.2.trans (inv_nonneg.mpr (hμ₁pos.trans hlt).le)⟩)

/-- Antitonicity of `coinLogPotential z` on `[0, sampleMean z]`. -/
theorem antitoneOn_coinLogPotential_zero_Icc :
    AntitoneOn (coinLogPotential z) (Icc 0 (sampleMean z)) := by
  intro μ₁ hμ₁ μ₂ hμ₂ h₁₂; have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rw [← coinLogPotential_symm z μ₁, ← coinLogPotential_symm z μ₂]
  exact monotoneOn_coinLogPotential_Icc_one hT (one_sub_mem_Icc hz)
    (by rw [mem_Icc, sampleMean_one_sub]; exact ⟨sub_le_sub_left hμ₂.2 1, by linarith [hμ₂.1]⟩)
    (by rw [mem_Icc, sampleMean_one_sub]; exact ⟨sub_le_sub_left hμ₁.2 1, by linarith [hμ₁.1]⟩)
    (sub_le_sub_left h₁₂ 1)

/-- Quasiconvexity of `coinLogPotential z` on `[0, 1]`. -/
theorem quasiconvexOn_coinLogPotential : QuasiconvexOn ℝ (Icc (0 : ℝ) 1) (coinLogPotential z) := by
  intro C; refine convex_iff_ordConnected.mpr ⟨fun x hx y hy w hw ↦ ⟨⟨hx.1.1.trans hw.1,
    hw.2.trans hy.1.2⟩, ?_⟩⟩
  rcases le_total w (sampleMean z) with hle | hge
  · exact (antitoneOn_coinLogPotential_zero_Icc hT hz ⟨hx.1.1, hw.1.trans hle⟩
      ⟨hx.1.1.trans hw.1, hle⟩ hw.1).trans hx.2
  · exact (monotoneOn_coinLogPotential_Icc_one hT hz ⟨hge, hw.2.trans hy.1.2⟩
      ⟨hge.trans hw.2, hy.1.2⟩ hw.2).trans hy.2

/-- Monotonicity of `coinCumLogPotential z` on `[sampleMean z, 1]`. -/
theorem monotoneOn_coinCumLogPotential_Icc_one :
    MonotoneOn (coinCumLogPotential z) (Icc (sampleMean z) 1) :=
  fun _ h₁ _ h₂ h₁₂ ↦ mul_le_mul_right (monotoneOn_coinLogPotential_Icc_one hT hz h₁ h₂ h₁₂) _

/-- Antitonicity of `coinCumLogPotential z` on `[0, sampleMean z]`. -/
theorem antitoneOn_coinCumLogPotential_zero_Icc :
    AntitoneOn (coinCumLogPotential z) (Icc 0 (sampleMean z)) :=
  fun _ h₁ _ h₂ h₁₂ ↦ mul_le_mul_right (antitoneOn_coinLogPotential_zero_Icc hT hz h₁ h₂ h₁₂) _

/-- Quasiconvexity of `coinCumLogPotential z` on `[0, 1]`. -/
theorem quasiconvexOn_coinCumLogPotential :
    QuasiconvexOn ℝ (Icc (0 : ℝ) 1) (coinCumLogPotential z) :=
  (quasiconvexOn_coinLogPotential hT hz).monotone_comp (fun _ _ h ↦ mul_le_mul_right h _)
end Mono

/-- Coordinatewise sample antitonicity of `coinLogPotential` above `sampleMean z`. -/
theorem coinLogPotential_le_of_le_of_sampleMean_le {z z' : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (hzz' : z' ≤ z) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hμz : sampleMean z ≤ μ) : coinLogPotential z μ ≤ coinLogPotential z' μ := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rcases hμ.1.eq_or_lt with rfl | hμ0
  · simp [(sampleMean_eq_zero_iff fun t ↦ (hz t).1).mp
      (le_antisymm hμz (sampleMean_mem_Icc_zero_one hz).1)]
  rcases hμ.2.eq_or_lt with rfl | hμ1
  · by_cases hall' : ∀ t : Fin T, z' t = 1
    · simp [hall', fun t ↦ le_antisymm (hz t).2 ((hall' t).symm.trans_le (hzz' t))]
    · simp [hall']
  rw [coinLogPotential_eq_iSup_nonpos_of_sampleMean_le hT z ⟨hμ0, hμ1⟩ hμz]
  exact iSup₂_le fun α hα ↦ (coinBettingObj_le_of_factor_le fun t ↦
    add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right (hzz' t) μ) hα.2) 1).trans
      (coinBettingObj_le_coinLogPotential z' ⟨hμ0, hμ1⟩ ⟨hα.1, hα.2.trans (inv_nonneg.mpr hμ0.le)⟩)

/-- Coordinatewise sample monotonicity of `coinLogPotential` below `sampleMean z'`. -/
theorem coinLogPotential_ge_of_le_of_le_sampleMean {z z' : Fin T → ℝ}
    (hz' : ∀ t, z' t ∈ Icc (0 : ℝ) 1) (hzz' : z' ≤ z) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hμz' : μ ≤ sampleMean z') : coinLogPotential z' μ ≤ coinLogPotential z μ := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  rw [← coinLogPotential_symm z' μ, ← coinLogPotential_symm z μ]
  exact coinLogPotential_le_of_le_of_sampleMean_le hT (one_sub_mem_Icc hz')
    (fun t ↦ sub_le_sub_left (hzz' t) 1) ⟨sub_nonneg.mpr hμ.2, by linarith [hμ.1]⟩
    (by rw [sampleMean_one_sub]; linarith)

/-- Coordinatewise sample antitonicity of `coinCumLogPotential` above `sampleMean z`. -/
theorem coinCumLogPotential_le_of_le_of_sampleMean_le {z z' : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (hzz' : z' ≤ z) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hμz : sampleMean z ≤ μ) : coinCumLogPotential z μ ≤ coinCumLogPotential z' μ :=
  mul_le_mul_right (coinLogPotential_le_of_le_of_sampleMean_le hT hz hzz' hμ hμz) _

/-- Coordinatewise sample monotonicity of `coinCumLogPotential` below `sampleMean z'`. -/
theorem coinCumLogPotential_ge_of_le_of_le_sampleMean {z z' : Fin T → ℝ}
    (hz' : ∀ t, z' t ∈ Icc (0 : ℝ) 1) (hzz' : z' ≤ z) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hμz' : μ ≤ sampleMean z') : coinCumLogPotential z' μ ≤ coinCumLogPotential z μ :=
  mul_le_mul_right (coinLogPotential_ge_of_le_of_le_sampleMean hT hz' hzz' hμ hμz') _
end QuasiconvexityAndSampleMono

/-! ### Bridge to binary Kullback–Leibler divergence -/
section BinaryKLBridge
private lemma mul_log_sub_log_div_le {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) :
    p * (Real.log a - Real.log (p / q)) ≤ q * a - p := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq ha) hp)
  rw [Real.log_div (mul_pos hq ha).ne' hp.ne', Real.log_mul hq.ne' ha.ne',
    show Real.log q + Real.log a - Real.log p = Real.log a - Real.log (p / q) by
      rw [Real.log_div hp.ne' hq.ne']; ring] at h
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by field_simp [hp.ne'])

variable {T : ℕ} (hT : 1 ≤ T)
include hT

private lemma coinLogPotential_eq_binaryKL_zero_left {z : Fin T → ℝ}
    (hz0 : ∀ t, z t = 0) {μ : unitInterval} (hμ0 : 0 < (μ : ℝ)) (hμ1 : (μ : ℝ) < 1) :
    coinLogPotential z μ = binaryKL 0 μ := by
  have hsub : 0 < 1 - (μ : ℝ) := sub_pos.mpr hμ1
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coinLogPotential_of_mem_Ioo z ⟨hμ0, hμ1⟩, binaryKL_zero_left hμ1]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) ?_
  · by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - (μ : ℝ))
    · rw [coinBettingObj_of_pos hpos]
      have h0pos : 0 < 1 - α * (μ : ℝ) := by have := hpos ⟨0, by omega⟩; rw [hz0] at this; linarith
      simp_rw [hz0, zero_sub, mul_neg, ← sub_eq_add_neg, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hTne]
      have hle : 1 - α * (μ : ℝ) ≤ (1 - (μ : ℝ))⁻¹ := (by nlinarith [neg_le.mp hα.1, hμ0] :
        1 - α * (μ : ℝ) ≤ 1 + (1 - (μ : ℝ))⁻¹ * (μ : ℝ)).trans_eq (by field_simp [hsub.ne']; ring)
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.log_inv] using Real.log_le_log h0pos hle)
    · rw [coinBettingObj_of_not_pos hpos]; exact bot_le
  · set α := -(1 - (μ : ℝ))⁻¹
    have hfac : ∀ t : Fin T, 1 + α * (z t - (μ : ℝ)) = (1 - (μ : ℝ))⁻¹ := fun t ↦ by
      rw [hz0 t]; dsimp [α]; field_simp [hsub.ne']; ring
    refine le_trans ?_ (le_iSup₂ (f := fun β _ ↦ coinBettingObj z μ β) α
      ⟨le_rfl, (neg_nonpos.mpr (inv_nonneg.mpr hsub.le)).trans (inv_nonneg.mpr hμ0.le)⟩)
    rw [coinBettingObj_of_pos fun t ↦ by rw [hfac t]; exact inv_pos.mpr hsub]
    simp_rw [hfac, Real.log_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hTne]; exact le_rfl

private lemma binaryKL_boundary_eq {z : Fin T → ℝ} (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1)
    {μ : unitInterval} (hb : (μ : ℝ) = 0 ∨ (μ : ℝ) = 1 ∨ sampleMean z = 0 ∨ sampleMean z = 1) :
    coinLogPotential z μ = binaryKL ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ μ := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  set p : unitInterval := ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩
  rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
  · obtain rfl : μ = 0 := Subtype.ext hμ0.symm; change coinLogPotential z 0 = binaryKL p 0
    have hp0 : p = 0 ↔ ∀ t : Fin T, z t = 0 :=
      Subtype.ext_iff.trans (sampleMean_eq_zero_iff fun t ↦ (hz t).1)
    simp only [binaryKL_zero_right, coinLogPotential_zero, hp0]
  rcases (unitInterval.le_one μ).eq_or_lt with hμ1 | hμ1
  · obtain rfl : μ = 1 := Subtype.ext hμ1; change coinLogPotential z 1 = binaryKL p 1
    have hp1 : p = 1 ↔ ∀ t : Fin T, z t = 1 :=
      Subtype.ext_iff.trans (sampleMean_eq_one_iff fun t ↦ (hz t).2)
    simp only [binaryKL_one_right, coinLogPotential_one, hp1]
  rcases hb with h | h | h | h
  · exact absurd h hμ0.ne'
  · exact absurd h hμ1.ne
  · rw [show p = 0 from Subtype.ext h]
    exact coinLogPotential_eq_binaryKL_zero_left hT
      ((sampleMean_eq_zero_iff fun t ↦ (hz t).1).mp h) hμ0 hμ1
  · rw [show p = 1 from Subtype.ext h, ← coinLogPotential_symm z μ, ← binaryKL_symm 1 μ,
      unitInterval.symm_one, ← unitInterval.coe_symm_eq μ]
    exact coinLogPotential_eq_binaryKL_zero_left hT
      (fun t ↦ by simp [(sampleMean_eq_one_iff fun i ↦ (hz i).2).mp h t])
      (by rw [unitInterval.coe_symm_eq]; linarith) (by rw [unitInterval.coe_symm_eq]; linarith)

/-- Lower bound comparing `binaryKL` at `sampleMean z` against `coinLogPotential`. -/
theorem binaryKL_sampleMean_le_coinLogPotential {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (μ : unitInterval) :
    binaryKL ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ μ ≤ coinLogPotential z μ := by
  set p : unitInterval := ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩
  by_cases hb : (μ : ℝ) = 0 ∨ (μ : ℝ) = 1 ∨ sampleMean z = 0 ∨ sampleMean z = 1
  · exact (binaryKL_boundary_eq hT hz hb).ge
  push Not at hb
  have hμ0 : 0 < (μ : ℝ) := lt_of_le_of_ne (unitInterval.nonneg μ) (Ne.symm hb.1)
  have hμ1 : (μ : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one μ) hb.2.1
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p) (Ne.symm hb.2.2.1)
  have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one p) hb.2.2.2
  rw [binaryKL_of_pos_of_lt_one p hμ0 hμ1]
  set α := ((p : ℝ) - (μ : ℝ)) / ((μ : ℝ) * (1 - (μ : ℝ)))
  have hsub : 0 < 1 - (μ : ℝ) := sub_pos.mpr hμ1
  have h1 : 1 + α * (1 - (μ : ℝ)) = (p : ℝ) / (μ : ℝ) := by
    dsimp [α]; field_simp [hμ0.ne', hsub.ne']; ring
  have h0 : 1 - α * (μ : ℝ) = (1 - (p : ℝ)) / (1 - (μ : ℝ)) := by
    dsimp [α]; field_simp [hμ0.ne', hsub.ne']; ring
  have h1pos : 0 < 1 + α * (1 - (μ : ℝ)) := by rw [h1]; exact div_pos hp0 hμ0
  have h0pos : 0 < 1 - α * (μ : ℝ) := by rw [h0]; exact div_pos (sub_pos.mpr hp1) hsub
  have hcomb (x : ℝ) : 1 + α * (x - (μ : ℝ)) =
      x * (1 + α * (1 - (μ : ℝ))) + (1 - x) * (1 - α * (μ : ℝ)) := by ring
  have hpos : ∀ t : Fin T, 0 < 1 + α * (z t - (μ : ℝ)) := fun t ↦ by
    rw [hcomb]; rcases (hz t).1.eq_or_lt with ht0 | ht0
    · rw [← ht0]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ht0 h1pos)
        (mul_nonneg (sub_nonneg.mpr (hz t).2) h0pos.le)
  refine le_trans ?_ (coinBettingObj_le_coinLogPotential (α := α) z ⟨hμ0, hμ1⟩
    ⟨by rw [neg_le, ← one_div, le_div_iff₀ hsub]; linarith [h1pos],
     by rw [← one_div, le_div_iff₀ hμ0]; linarith [h0pos]⟩)
  rw [coinBettingObj_of_pos hpos]; refine ENNReal.ofReal_le_ofReal ?_
  rw [show (p : ℝ) * Real.log ((p : ℝ) / (μ : ℝ)) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (μ : ℝ))) = (T : ℝ)⁻¹ * ∑ t : Fin T,
      (z t * Real.log ((p : ℝ) / (μ : ℝ)) +
        (1 - z t) * Real.log ((1 - (p : ℝ)) / (1 - (μ : ℝ)))) from (avg_affine hT z _ _).symm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ by
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 h1pos h0pos (hz t).1
      (sub_nonneg.mpr (hz t).2) (by ring : z t + (1 - z t) = 1)
    simp only [smul_eq_mul] at hc; rwa [← hcomb (z t), h1, h0] at hc) (by positivity)

/-- Vanishing characterization of `coinLogPotential`. -/
theorem coinLogPotential_eq_zero_iff {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    coinLogPotential z μ = 0 ↔ μ = sampleMean z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ coinLogPotential_sampleMean hT hz⟩
  have hle := binaryKL_sampleMean_le_coinLogPotential hT hz ⟨μ, hμ⟩
  rw [h, nonpos_iff_eq_zero, binaryKL_eq_zero_iff] at hle; exact (congrArg Subtype.val hle).symm

/-- Vanishing characterization of `coinCumLogPotential`. -/
theorem coinCumLogPotential_eq_zero_iff {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) :
    coinCumLogPotential z μ = 0 ↔ μ = sampleMean z := by
  rw [coinCumLogPotential_def, mul_eq_zero,
    or_iff_right ((Nat.cast_ne_zero (R := ℝ≥0∞)).mpr (by omega))]
  exact coinLogPotential_eq_zero_iff hT hz hμ

/-- Exact equality with binary relative entropy for `{0, 1}`-valued samples. -/
theorem coinLogPotential_eq_binaryKL_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (μ : unitInterval) :
    coinLogPotential z μ = binaryKL ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ μ := by
  have : Nonempty (Fin T) := ⟨⟨0, by omega⟩⟩
  have hz : ∀ t : Fin T, z t ∈ Icc (0 : ℝ) 1 := fun t ↦ by rcases hbin t with h | h <;> simp [h]
  set p : unitInterval := ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩
  by_cases hb : (μ : ℝ) = 0 ∨ (μ : ℝ) = 1 ∨ sampleMean z = 0 ∨ sampleMean z = 1
  · exact binaryKL_boundary_eq hT hz hb
  push Not at hb
  have hμ0 : 0 < (μ : ℝ) := lt_of_le_of_ne (unitInterval.nonneg μ) (Ne.symm hb.1)
  have hμ1 : (μ : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one μ) hb.2.1
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p) (Ne.symm hb.2.2.1)
  have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one p) hb.2.2.2
  refine le_antisymm ?_ (binaryKL_sampleMean_le_coinLogPotential hT hz μ)
  rw [coinLogPotential_of_mem_Ioo z ⟨hμ0, hμ1⟩, binaryKL_of_pos_of_lt_one p hμ0 hμ1]
  refine iSup₂_le fun α _ ↦ ?_
  by_cases hpos : ∀ t : Fin T, 0 < 1 + α * (z t - (μ : ℝ))
  · rw [coinBettingObj_of_pos hpos]; refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [show ∀ t : Fin T, Real.log (1 + α * (z t - (μ : ℝ))) =
      z t * Real.log (1 + α * (1 - (μ : ℝ))) + (1 - z t) * Real.log (1 - α * (μ : ℝ)) from
        fun t ↦ by rcases hbin t with ht | ht <;> simp [ht, sub_eq_add_neg, mul_neg]]
    rw [avg_affine hT z]
    obtain ⟨t₁, ht₁⟩ : ∃ t : Fin T, z t = 1 := by
      by_contra h; push Not at h
      linarith [(sampleMean_eq_zero_iff fun t ↦ (hz t).1).mpr fun t ↦ (hbin t).resolve_right (h t)]
    obtain ⟨t₀, ht₀⟩ : ∃ t : Fin T, z t = 0 := by
      by_contra h; push Not at h
      linarith [(sampleMean_eq_one_iff fun t ↦ (hz t).2).mpr fun t ↦ (hbin t).resolve_left (h t)]
    have h0pos : 0 < 1 - α * (μ : ℝ) := by have := hpos t₀; rw [ht₀] at this; linarith
    have hm1 := mul_log_sub_log_div_le hp0 hμ0 (by have := hpos t₁; rwa [ht₁] at this)
    have hm0 := mul_log_sub_log_div_le (sub_pos.mpr hp1) (sub_pos.mpr hμ1) h0pos
    change sampleMean z * _ + (1 - sampleMean z) * _ ≤ _
    have hpeq : (p : ℝ) = sampleMean z := rfl; rw [hpeq] at hm1 hm0 ⊢; linarith
  · rw [coinBettingObj_of_not_pos hpos]; exact bot_le

/-- Cumulative bridge: `T * binaryKL ⟨sampleMean z, _⟩ μ ≤ coinCumLogPotential z μ`. -/
theorem mul_binaryKL_sampleMean_le_coinCumLogPotential {z : Fin T → ℝ}
    (hz : ∀ t, z t ∈ Icc (0 : ℝ) 1) (μ : unitInterval) :
    (T : ℝ≥0∞) * binaryKL ⟨sampleMean z, sampleMean_mem_Icc_zero_one hz⟩ μ ≤
      coinCumLogPotential z μ :=
  mul_le_mul_right (binaryKL_sampleMean_le_coinLogPotential hT hz μ) _

/-- Cumulative exact equality for `{0, 1}`-valued samples. -/
theorem coinCumLogPotential_eq_mul_binaryKL_of_binary {z : Fin T → ℝ}
    (hbin : ∀ t : Fin T, z t = 0 ∨ z t = 1) (μ : unitInterval) :
    coinCumLogPotential z μ =
      (T : ℝ≥0∞) * binaryKL ⟨sampleMean z, sampleMean_mem_Icc_of_binary hbin⟩ μ := by
  rw [coinCumLogPotential_def, coinLogPotential_eq_binaryKL_of_binary hT hbin μ]
end BinaryKLBridge

/-! ### Non-vacuity and non-tautology witness on `Fin 2 → ℝ` -/
section Witnesses
/-- Non-tautology witness on `Fin 2 → ℝ`: `![0, 1]` yields finite positive and infinite values. -/
theorem exists_nontrivial_coinLogPotential_pos_and_top :
    ∃ z : Fin 2 → ℝ, (∀ t, z t ∈ Icc (0 : ℝ) 1) ∧
      coinLogPotential z (3 / 4) ≠ 0 ∧ coinLogPotential z (3 / 4) ≠ ⊤ ∧
      coinLogPotential z 0 = ⊤ ∧ coinLogPotential z 1 = ⊤ := by
  have hz : ∀ t : Fin 2, (![0, 1] : Fin 2 → ℝ) t ∈ Icc 0 1 := fun t ↦ by fin_cases t <;> norm_num
  refine ⟨![0, 1], hz, fun h ↦ by
    have hmean := (coinLogPotential_eq_zero_iff (by omega) hz (by norm_num)).mp h
    norm_num [sampleMean_apply, Fin.sum_univ_two] at hmean,
    coinLogPotential_ne_top_of_mem_Ioo _ (by norm_num), ?_, ?_⟩
  · simp only [coinLogPotential_zero]; rw [ite_eq_right_iff]; intro h; have := h 1; simp at this
  · simp only [coinLogPotential_one]; rw [ite_eq_right_iff]; intro h; have := h 0; simp at this
end Witnesses

end ProbabilityTheory

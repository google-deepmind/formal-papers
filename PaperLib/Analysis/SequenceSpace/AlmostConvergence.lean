/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.BanachLimit

/-!
# Uniform Almost Convergence in Real Normed Spaces and Banach Lattices

This module formalizes Lorentz's uniform almost convergence (`SequenceSpace.IsAlmostConvergentTo`)
for sequences in real seminormed and normed vector spaces, together with its algebraic and
Banach-lattice order-preservation calculus and its canonical interaction with Banach limits on
`ℓ^∞(ℕ, ℝ)`, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SequenceSpace.cesaroShiftAvg`: shifted Cesàro average
  `((m + 1)⁻¹ : ℝ) • ∑ i ∈ Finset.range (m + 1), x (n + i)`.
* `SequenceSpace.IsAlmostConvergentTo`: uniform almost convergence of `x : ℕ → E` to `L : E`,
  with `_def` and `_iff` lemmas.

## Main results

* `SequenceSpace.IsAlmostConvergentTo.unique`, `add`, `neg`, `sub`, `smul`, `map`,
  `isAlmostConvergentTo_shift_iff`, `of_tendsto`: uniqueness, linearity, continuous-linear-map
  preservation, tail invariance, and regularity (ordinary convergence implies almost convergence).
* `SequenceSpace.IsAlmostConvergentTo.of_abs_le`,
  `SequenceSpace.IsAlmostConvergentTo.of_order_inequality`,
  `SequenceSpace.IsAlmostConvergentTo.of_abs_sub_le_almost`: Banach-lattice order-inequality and
  order-sandwich preservation for uniform almost convergence.
* `SequenceSpace.IsBanachLimit.apply_eq_of_isAlmostConvergentTo`,
  `SequenceSpace.isAlmostConvergentTo_evenIndicatorLp`: every Banach limit agrees with the almost
  limit on bounded real sequences, witnessed nontrivially by the alternating indicator
  `SequenceSpace.evenIndicatorLp` (almost limit `1 / 2`, no ordinary limit).

## References

* G. G. Lorentz, *A contribution to the theory of divergent sequences*, Acta Math. 80 (1948),
  167–190.
* Fernando León-Saavedra, M. del Carmen Listán-García, María Pilar Romero de la Rosa, *Classical
  theorems through convergence methods*, arXiv:2307.02237 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Topology
open scoped ENNReal

namespace SequenceSpace

section NormedSpace

variable {E F : Type*}

/-- The `(n, m)`-th shifted Cesàro average
`((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), x (n + i)` of a sequence `x : ℕ → E`. -/
@[expose]
noncomputable def cesaroShiftAvg [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (n m : ℕ) : E :=
  ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), x (n + i)

/-- Definitional unfolding of `SequenceSpace.cesaroShiftAvg`. -/
theorem cesaroShiftAvg_def [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg x n m = ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), x (n + i) := rfl

/-- Shifted Cesàro averages of a constant sequence equal that constant. -/
@[simp]
theorem cesaroShiftAvg_const [AddCommGroup E] [Module ℝ E] (L : E) (n m : ℕ) :
    cesaroShiftAvg (fun _ : ℕ ↦ L) n m = L := by
  rw [cesaroShiftAvg_def, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.cast_add, Nat.cast_one]
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hm, one_smul]

/-- Shifted Cesàro averages are additive in the sequence argument. -/
@[simp]
theorem cesaroShiftAvg_add [AddCommMonoid E] [Module ℝ E] (x y : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg (x + y) n m = cesaroShiftAvg x n m + cesaroShiftAvg y n m := by
  simp [cesaroShiftAvg_def, Finset.sum_add_distrib, smul_add]

/-- Shifted Cesàro averages commute with negation. -/
@[simp]
theorem cesaroShiftAvg_neg [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg (-x) n m = -cesaroShiftAvg x n m := by
  simp [cesaroShiftAvg_def, Finset.sum_neg_distrib, smul_neg]

/-- Shifted Cesàro averages commute with subtraction. -/
@[simp]
theorem cesaroShiftAvg_sub [AddCommGroup E] [Module ℝ E] (x y : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg (x - y) n m = cesaroShiftAvg x n m - cesaroShiftAvg y n m := by
  simp [cesaroShiftAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Shifted Cesàro averages commute with real scalar multiplication. -/
@[simp]
theorem cesaroShiftAvg_smul [AddCommGroup E] [Module ℝ E] (c : ℝ) (x : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg (c • x) n m = c • cesaroShiftAvg x n m := by
  simp [cesaroShiftAvg_def, ← Finset.smul_sum, smul_comm ((m + 1 : ℝ)⁻¹) c]

/-- Shifted Cesàro averages commute with continuous `ℝ`-linear maps. -/
theorem cesaroShiftAvg_map [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : ℕ → E) (n m : ℕ) :
    cesaroShiftAvg (fun k ↦ T (x k)) n m = T (cesaroShiftAvg x n m) := by
  simp [cesaroShiftAvg_def, map_smul, map_sum]

private lemma cesaroShiftAvg_shift [AddCommMonoid E] [SMul ℝ E]
    (x : ℕ → E) (n k m : ℕ) :
    cesaroShiftAvg (fun i ↦ x (i + k)) n m = cesaroShiftAvg x (n + k) m := by
  simp only [cesaroShiftAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring_nf

private lemma cesaroShiftAvg_sub_const [AddCommGroup E] [Module ℝ E]
    (x : ℕ → E) (L : E) (n m : ℕ) :
    cesaroShiftAvg x n m - L =
      ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), (x (n + i) - L) := by
  calc cesaroShiftAvg x n m - L
      = cesaroShiftAvg x n m - cesaroShiftAvg (fun _ : ℕ ↦ L) n m := by
        rw [cesaroShiftAvg_const]
    _ = cesaroShiftAvg (fun k ↦ x k - L) n m := (cesaroShiftAvg_sub x (fun _ ↦ L) n m).symm
    _ = ((m + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (m + 1), (x (n + i) - L) := rfl

private lemma div_succ_lt_half_of_nat_gt {D ε : ℝ} {M m : ℕ}
    (hε : 0 < ε) (hM : 2 * D / ε < M) (hm : M ≤ m) :
    D / (m + 1 : ℝ) < ε / 2 := by
  have hM_lt : 2 * D / ε < (m + 1 : ℝ) := hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
  have hD_lt' : 2 * D < (m + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hM_lt
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
  linarith

/-- A sequence `x : ℕ → E` in a real seminormed space is *uniformly almost convergent*
(Lorentz 1948) to `L : E` if its shifted Cesàro averages `cesaroShiftAvg x n m` converge to `L` as
`m → ∞` uniformly in `n : ℕ`. -/
@[expose]
def IsAlmostConvergentTo [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (L : E) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ‖cesaroShiftAvg x n m - L‖ < ε

/-- Definitional unfolding of `SequenceSpace.IsAlmostConvergentTo`. -/
theorem isAlmostConvergentTo_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (L : E) :
    IsAlmostConvergentTo x L ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ‖cesaroShiftAvg x n m - L‖ < ε := Iff.rfl

/-- Characterization of `SequenceSpace.IsAlmostConvergentTo` via uniform shifted Cesàro
averages. -/
@[simp, grind =]
theorem isAlmostConvergentTo_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L : E} :
    IsAlmostConvergentTo x L ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ‖cesaroShiftAvg x n m - L‖ < ε := Iff.rfl

/-- Constant sequences are uniformly almost convergent to their constant value. -/
theorem isAlmostConvergentTo_const [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E) :
    IsAlmostConvergentTo (fun _ : ℕ ↦ L) L := fun ε hε ↦
  ⟨0, fun m _ n ↦ by simpa only [cesaroShiftAvg_const, sub_self, norm_zero] using hε⟩

/-- In a real normed vector space, uniform almost limits are unique. -/
theorem IsAlmostConvergentTo.unique [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L₁ L₂ : E} (h₁ : IsAlmostConvergentTo x L₁) (h₂ : IsAlmostConvergentTo x L₂) :
    L₁ = L₂ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨M₁, hM₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := h₂ (ε / 2) (half_pos hε)
  let m := max M₁ M₂
  have h1 := hM₁ m (le_max_left M₁ M₂) 0
  have h2 := hM₂ m (le_max_right M₁ M₂) 0
  rw [dist_eq_norm]
  calc ‖L₁ - L₂‖ = ‖(cesaroShiftAvg x 0 m - L₂) - (cesaroShiftAvg x 0 m - L₁)‖ := by
        congr 1; abel
    _ ≤ ‖cesaroShiftAvg x 0 m - L₂‖ + ‖cesaroShiftAvg x 0 m - L₁‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h2.le h1.le
    _ = ε := add_halves ε

/-- Addition preserves uniform almost convergence. -/
theorem IsAlmostConvergentTo.add [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℕ → E} {Lx Ly : E} (hx : IsAlmostConvergentTo x Lx) (hy : IsAlmostConvergentTo y Ly) :
    IsAlmostConvergentTo (x + y) (Lx + Ly) := fun ε hε ↦ by
  obtain ⟨Mx, hMx⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨My, hMy⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max Mx My, fun m hm n ↦ ?_⟩
  rw [cesaroShiftAvg_add, show cesaroShiftAvg x n m + cesaroShiftAvg y n m - (Lx + Ly) =
      (cesaroShiftAvg x n m - Lx) + (cesaroShiftAvg y n m - Ly) by abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (hMx m ((le_max_left Mx My).trans hm) n)
    (hMy m ((le_max_right Mx My).trans hm) n)).trans_eq (add_halves ε))

/-- Negation preserves uniform almost convergence. -/
theorem IsAlmostConvergentTo.neg [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L : E} (hx : IsAlmostConvergentTo x L) :
    IsAlmostConvergentTo (-x) (-L) := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := hx ε hε
  refine ⟨M, fun m hm n ↦ ?_⟩
  rw [cesaroShiftAvg_neg, show -cesaroShiftAvg x n m - -L = -(cesaroShiftAvg x n m - L) by abel,
    norm_neg]
  exact hM m hm n

/-- Subtraction preserves uniform almost convergence. -/
theorem IsAlmostConvergentTo.sub [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℕ → E} {Lx Ly : E} (hx : IsAlmostConvergentTo x Lx) (hy : IsAlmostConvergentTo y Ly) :
    IsAlmostConvergentTo (x - y) (Lx - Ly) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Real scalar multiplication preserves uniform almost convergence. -/
theorem IsAlmostConvergentTo.smul [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {x : ℕ → E} {L : E} (hx : IsAlmostConvergentTo x L) :
    IsAlmostConvergentTo (c • x) (c • L) := fun ε hε ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨0, fun m _ n ↦ ?_⟩
    have h0 : cesaroShiftAvg ((0 : ℝ) • x) n m = 0 := by rw [cesaroShiftAvg_smul, zero_smul]
    rw [h0, zero_smul, sub_self, norm_zero]
    exact hε
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨M, hM⟩ := hx (ε / |c|) (div_pos hε hcpos)
    refine ⟨M, fun m hm n ↦ ?_⟩
    rw [cesaroShiftAvg_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left (hM m hm n) hcpos).trans_eq (mul_div_cancel₀ ε hcpos.ne')

/-- Continuous `ℝ`-linear maps preserve uniform almost convergence. -/
theorem IsAlmostConvergentTo.map [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {x : ℕ → E} {L : E}
    (hx : IsAlmostConvergentTo x L) :
    IsAlmostConvergentTo (fun n ↦ T (x n)) (T L) := fun ε hε ↦ by
  by_cases hT : ‖T‖ = 0
  · refine ⟨0, fun m _ n ↦ ?_⟩
    rw [cesaroShiftAvg_map, ← map_sub]
    calc ‖T (cesaroShiftAvg x n m - L)‖ ≤ ‖T‖ * ‖cesaroShiftAvg x n m - L‖ := T.le_opNorm _
      _ = 0 := by rw [hT, zero_mul]
      _ < ε := hε
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
    obtain ⟨M, hM⟩ := hx (ε / ‖T‖) (div_pos hε hTpos)
    refine ⟨M, fun m hm n ↦ ?_⟩
    rw [cesaroShiftAvg_map, ← map_sub]
    calc ‖T (cesaroShiftAvg x n m - L)‖ ≤ ‖T‖ * ‖cesaroShiftAvg x n m - L‖ := T.le_opNorm _
      _ < ‖T‖ * (ε / ‖T‖) := mul_lt_mul_of_pos_left (hM m hm n) hTpos
      _ = ε := mul_div_cancel₀ ε hTpos.ne'

/-- Shifting a sequence by `k` indices preserves uniform almost convergence and its limit. -/
theorem isAlmostConvergentTo_shift [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L : E} (hx : IsAlmostConvergentTo x L) (k : ℕ) :
    IsAlmostConvergentTo (fun n ↦ x (n + k)) L := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := hx ε hε
  refine ⟨M, fun m hm n ↦ ?_⟩
  rw [cesaroShiftAvg_shift]
  exact hM m hm (n + k)

/-- **Tail invariance** of uniform almost convergence: `(x (n + k))_n` almost converges to `L` iff
`x` almost converges to `L`. -/
theorem isAlmostConvergentTo_shift_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L : E} (k : ℕ) :
    IsAlmostConvergentTo (fun n ↦ x (n + k)) L ↔ IsAlmostConvergentTo x L := by
  refine ⟨fun hx ε hε ↦ ?_, fun hx ↦ isAlmostConvergentTo_shift hx k⟩
  let D := ∑ i ∈ Finset.range k, ‖x i - L‖
  obtain ⟨M₁, hM₁⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * D / ε)
  refine ⟨max (M₁ + k) M₂, fun m hm n ↦ ?_⟩
  -- Step 1: For `k ≤ n`, reindex directly to the shifted sequence.
  by_cases hn : k ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← cesaroShiftAvg_shift]
    have hm₁ : M₁ ≤ m := (Nat.le_add_right M₁ k).trans ((le_max_left _ M₂).trans hm)
    exact (hM₁ m hm₁ r).trans (half_lt_self hε)
  · -- Step 2: For `n < k`, split `[n, n + m]` at `k` into a bounded head and a shifted tail.
    push Not at hn
    have hMk : M₁ + k ≤ m := (le_max_left _ M₂).trans hm
    let tailLen := m + 1 - (k - n)
    have htail_pos : M₁ + 1 ≤ tailLen := by omega
    obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : tailLen ≠ 0)
    have ht_ge : M₁ ≤ t := by omega
    have hsum_eq : ∑ i ∈ Finset.range (m + 1), (x (n + i) - L) =
        (∑ i ∈ Finset.range (k - n), (x (n + i) - L)) +
          ∑ j ∈ Finset.range (t + 1), (x (k + j) - L) := by
      have hm1 : m + 1 = (k - n) + (t + 1) := by omega
      rw [hm1, Finset.sum_range_add (fun i ↦ x (n + i) - L) (k - n) (t + 1)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + ((k - n) + j) = k + j by omega]
    have hhead : ‖∑ i ∈ Finset.range (k - n), (x (n + i) - L)‖ ≤ D := by
      calc ‖∑ i ∈ Finset.range (k - n), (x (n + i) - L)‖
          ≤ ∑ i ∈ Finset.range (k - n), ‖x (n + i) - L‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.Ico n k, ‖x j - L‖ :=
            (Finset.sum_Ico_eq_sum_range (fun j ↦ ‖x j - L‖) n k).symm
        _ ≤ ∑ j ∈ Finset.range k, ‖x j - L‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
              rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2)
              (fun _ _ _ ↦ norm_nonneg _)
    have htail_avg : ((t + 1 : ℝ)⁻¹) • ∑ j ∈ Finset.range (t + 1), (x (k + j) - L) =
        cesaroShiftAvg (fun i ↦ x (i + k)) 0 t - L := by
      rw [cesaroShiftAvg_sub_const]
      simp [add_comm k]
    have htail_norm : ‖∑ j ∈ Finset.range (t + 1), (x (k + j) - L)‖ ≤
        (m + 1 : ℝ) * (ε / 2) := by
      have ht_bd := (hM₁ t ht_ge 0).le
      rw [← htail_avg, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity : (0 : ℝ) < t + 1)] at ht_bd
      have ht_le_m : (t + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ m + 1)
      exact ht_bd.trans (mul_le_mul_of_nonneg_right ht_le_m (by positivity))
    -- Step 3: Combine the head bound `D / (m + 1) < ε / 2` and the tail bound `ε / 2`.
    have hD_lt : D / (m + 1 : ℝ) < ε / 2 :=
      div_succ_lt_half_of_nat_gt hε hM₂ ((le_max_right _ M₂).trans hm)
    rw [cesaroShiftAvg_sub_const, norm_smul, Real.norm_of_nonneg (by positivity), hsum_eq]
    calc (m + 1 : ℝ)⁻¹ * ‖(∑ i ∈ Finset.range (k - n), (x (n + i) - L)) +
            ∑ j ∈ Finset.range (t + 1), (x (k + j) - L)‖
        ≤ (m + 1 : ℝ)⁻¹ * (‖∑ i ∈ Finset.range (k - n), (x (n + i) - L)‖ +
            ‖∑ j ∈ Finset.range (t + 1), (x (k + j) - L)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (m + 1 : ℝ)⁻¹ * (D + (m + 1 : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail_norm) (by positivity)
      _ = D / (m + 1 : ℝ) + ε / 2 := by field_simp
      _ < ε / 2 + ε / 2 := add_lt_add_left hD_lt (ε / 2)
      _ = ε := add_halves ε

/-- Ordinary convergence implies uniform almost convergence (regularity of almost convergence). -/
theorem IsAlmostConvergentTo.of_tendsto [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {L : E} (hx : Tendsto x atTop (𝓝 L)) : IsAlmostConvergentTo x L := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx (ε / 2) (half_pos hε))
  let D : ℝ := ∑ k ∈ Finset.range N, ‖x k - L‖
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * D / ε)
  refine ⟨M, fun m hm n ↦ ?_⟩
  have hhead_le : (∑ i ∈ Finset.range (m + 1), if n + i < N then ‖x (n + i) - L‖ else 0) ≤ D := by
    rw [← Finset.sum_filter]
    have hinj : Function.Injective (fun i : ℕ ↦ n + i) := fun _ _ hab ↦ Nat.add_left_cancel hab
    rw [← Finset.sum_image (f := fun j ↦ ‖x j - L‖) (g := fun i ↦ n + i)
      (fun a _ b _ hab ↦ hinj hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ ↦ norm_nonneg _)
  have hsum_le : ∑ i ∈ Finset.range (m + 1), ‖x (n + i) - L‖ ≤ D + (m + 1 : ℝ) * (ε / 2) := by
    calc ∑ i ∈ Finset.range (m + 1), ‖x (n + i) - L‖
        ≤ ∑ i ∈ Finset.range (m + 1),
            ((if n + i < N then ‖x (n + i) - L‖ else 0) + ε / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hlt : n + i < N
          · simp only [hlt, ↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
          · simp only [hlt, ↓reduceIte]; rw [zero_add, ← dist_eq_norm]
            exact (hN (n + i) (not_lt.mp hlt)).le
      _ = (∑ i ∈ Finset.range (m + 1), (if n + i < N then ‖x (n + i) - L‖ else 0)) +
            (m + 1 : ℝ) * (ε / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      _ ≤ D + (m + 1 : ℝ) * (ε / 2) := add_le_add hhead_le le_rfl
  have hD_lt : D / (m + 1 : ℝ) < ε / 2 := div_succ_lt_half_of_nat_gt hε hM hm
  rw [cesaroShiftAvg_sub_const, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (m + 1 : ℝ)⁻¹ * ‖∑ i ∈ Finset.range (m + 1), (x (n + i) - L)‖
      ≤ (m + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (m + 1), ‖x (n + i) - L‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (m + 1 : ℝ)⁻¹ * (D + (m + 1 : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = D / (m + 1 : ℝ) + ε / 2 := by field_simp
    _ < ε / 2 + ε / 2 := add_lt_add_left hD_lt (ε / 2)
    _ = ε := add_halves ε

end NormedSpace

section BanachLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [HasSolidNorm E] in
private lemma abs_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : E) :
    |c • x| = c • |x| := by
  have hneg : -(c • x) ≤ c • |x| := by
    rw [← smul_neg]
    exact smul_le_smul_of_nonneg_left (neg_le_abs x) hc
  refine le_antisymm (abs_le'.mpr ⟨smul_le_smul_of_nonneg_left (le_abs_self x) hc, hneg⟩) ?_
  by_cases hc0 : c = 0
  · subst hc0; simp
  · rw [← smul_inv_smul₀ hc0 |c • x|]
    refine smul_le_smul_of_nonneg_left (abs_le'.mpr ⟨?_, ?_⟩) hc
    · calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc0 x).symm
        _ ≤ c⁻¹ • |c • x| := smul_le_smul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hc)
    · calc -x = c⁻¹ • (-(c • x)) := by rw [← smul_neg, inv_smul_smul₀ hc0]
        _ ≤ c⁻¹ • |c • x| := smul_le_smul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr hc)

omit [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma abs_sum_le_sum_abs (s : Finset ℕ) (f : ℕ → E) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

omit [HasSolidNorm E] in
private lemma abs_cesaroShiftAvg_le {u v : ℕ → E}
    (hle : ∀ k : ℕ, |v k| ≤ u k) (n m : ℕ) :
    |cesaroShiftAvg v n m| ≤ cesaroShiftAvg u n m := by
  rw [cesaroShiftAvg_def, cesaroShiftAvg_def,
    abs_smul_of_nonneg (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ)⁻¹)]
  refine smul_le_smul_of_nonneg_left ?_ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hle (n + i))

/-- If `|v k| ≤ u k` for all `k` in a normed vector lattice with solid norm and `u` almost
converges to `0`, then `v` almost converges to `0`. -/
theorem IsAlmostConvergentTo.of_abs_le {u v : ℕ → E}
    (hle : ∀ k : ℕ, |v k| ≤ u k) (hu : IsAlmostConvergentTo u 0) :
    IsAlmostConvergentTo v 0 := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := hu ε hε
  refine ⟨M, fun m hm n ↦ ?_⟩
  have hnorm_le : ‖cesaroShiftAvg v n m‖ ≤ ‖cesaroShiftAvg u n m‖ := by
    rw [← norm_abs_eq_norm (cesaroShiftAvg v n m)]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) (abs_cesaroShiftAvg_le hle n m)
  have hu_bd := hM m hm n
  rw [sub_zero] at hu_bd ⊢
  exact hnorm_le.trans_lt hu_bd

/-- **Order-inequality preservation for uniform almost convergence**: in a normed vector lattice
with solid norm, if `-C • ((x k - Lx) + (y k - Ly) + (z k - Lz)) ≤ w k - Lw ≤ C • ((x k - Lx) +
(y k - Ly) + (z k - Lz))` with `C : ℝ` and `x, y, z` almost converge to `Lx, Ly, Lz`, then `w`
almost converges to `Lw`. -/
theorem IsAlmostConvergentTo.of_order_inequality {w x y z : ℕ → E} {Lw Lx Ly Lz : E}
    {C : ℝ}
    (hlo : ∀ k : ℕ, -C • ((x k - Lx) + (y k - Ly) + (z k - Lz)) ≤ w k - Lw)
    (hhi : ∀ k : ℕ, w k - Lw ≤ C • ((x k - Lx) + (y k - Ly) + (z k - Lz)))
    (hx : IsAlmostConvergentTo x Lx) (hy : IsAlmostConvergentTo y Ly)
    (hz : IsAlmostConvergentTo z Lz) :
    IsAlmostConvergentTo w Lw := by
  have hw0 : IsAlmostConvergentTo (fun k ↦ w k - Lw) 0 := by
    refine IsAlmostConvergentTo.of_abs_le
      (u := fun k ↦ C • ((x k - Lx) + (y k - Ly) + (z k - Lz))) ?_ ?_
    · intro k
      have hneg := hlo k
      rw [neg_smul] at hneg
      exact abs_le'.mpr ⟨hhi k, neg_le.mp hneg⟩
    · have hsum :=
        ((hx.sub (isAlmostConvergentTo_const Lx)).add (hy.sub (isAlmostConvergentTo_const Ly))).add
          (hz.sub (isAlmostConvergentTo_const Lz))
      have hCsum := hsum.smul C
      have hlim0 : C • ((Lx - Lx) + (Ly - Ly) + (Lz - Lz)) = (0 : E) := by simp
      exact hlim0 ▸ hCsum
  have hw := hw0.add (isAlmostConvergentTo_const Lw)
  have hlimw : (0 : E) + Lw = Lw := zero_add Lw
  have hwseq : (fun k ↦ w k - Lw) + (fun _ ↦ Lw) = w := by ext k; simp
  rw [hlimw] at hw
  exact hwseq ▸ hw

/-- **Order-sandwich preservation for uniform almost convergence**: if for every `ε > 0` there
exists `y : ℕ → E` almost converging to `Ly` with `‖Ly‖ < ε` and `|w k - Lw| ≤ y k` for all `k`,
then `w` almost converges to `Lw`. -/
theorem IsAlmostConvergentTo.of_abs_sub_le_almost {w : ℕ → E} {Lw : E}
    (h : ∀ ε > 0, ∃ y : ℕ → E, ∃ Ly : E,
      (∀ k : ℕ, |w k - Lw| ≤ y k) ∧ IsAlmostConvergentTo y Ly ∧ ‖Ly‖ < ε) :
    IsAlmostConvergentTo w Lw := fun ε hε ↦ by
  obtain ⟨y, Ly, hle, hy, hLy⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨M, fun m hm n ↦ ?_⟩
  have havg_sub : cesaroShiftAvg w n m - Lw = cesaroShiftAvg (fun k ↦ w k - Lw) n m := by
    rw [cesaroShiftAvg_sub_const, cesaroShiftAvg_def]
  have hnorm_w : ‖cesaroShiftAvg w n m - Lw‖ ≤ ‖cesaroShiftAvg y n m‖ := by
    rw [havg_sub, ← norm_abs_eq_norm (cesaroShiftAvg (fun k ↦ w k - Lw) n m)]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) (abs_cesaroShiftAvg_le hle n m)
  calc ‖cesaroShiftAvg w n m - Lw‖
      ≤ ‖cesaroShiftAvg y n m‖ := hnorm_w
    _ = ‖(cesaroShiftAvg y n m - Ly) + Ly‖ := by rw [sub_add_cancel]
    _ ≤ ‖cesaroShiftAvg y n m - Ly‖ + ‖Ly‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hM m hm n) hLy
    _ = ε := add_halves ε

end BanachLattice

section BanachLimitConnection

/-- Every Banach limit agrees with the uniform almost limit on `ℓ^∞(ℕ, ℝ)`. -/
theorem IsBanachLimit.apply_eq_of_isAlmostConvergentTo
    {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hf : IsBanachLimit f)
    {x : lp (fun _ : ℕ ↦ ℝ) ∞} {L : ℝ} (hx : IsAlmostConvergentTo (⇑x) L) :
    f x = L := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := hx ε hε
  let y : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ((M + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (M + 1), lpShiftCLM^[i] x
  have hiter_apply (i : ℕ) (z : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
      (lpShiftCLM^[i] z) n = z (n + i) := by
    induction i generalizing z with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply, ih (lpShiftCLM z), lpShiftCLM_apply]; congr 1
  have hy_apply (n : ℕ) : y n = cesaroShiftAvg (⇑x) n M := by
    simp only [y, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      cesaroShiftAvg_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hiter_apply i x n
  have hiter_f (i : ℕ) (z : lp (fun _ : ℕ ↦ ℝ) ∞) : f (lpShiftCLM^[i] z) = f z := by
    induction i generalizing z with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply, ih (lpShiftCLM z), hf.map_shift]
  have hfy : f y = f x := by
    have hsum : ∑ i ∈ Finset.range (M + 1), f (lpShiftCLM^[i] x) =
        ∑ _i ∈ Finset.range (M + 1), f x :=
      Finset.sum_congr rfl fun i _ ↦ hiter_f i x
    rw [map_smul, map_sum, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hM1 : (M + 1 : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, inv_mul_cancel₀ hM1, one_mul]
  have hlo : (∀ n : ℕ, L - ε ≤ y n) := fun n ↦ by
    have hdist := (hM M le_rfl n).le
    rw [← hy_apply n, Real.norm_eq_abs, abs_sub_le_iff] at hdist
    linarith
  have hhi : (∀ n : ℕ, y n ≤ L + ε) := fun n ↦ by
    have hdist := (hM M le_rfl n).le
    rw [← hy_apply n, Real.norm_eq_abs, abs_sub_le_iff] at hdist
    linarith
  have hle_lo : L - ε ≤ f x := hfy ▸ hf.le_apply_of_eventually_le (Eventually.of_forall hlo)
  have hle_hi : f x ≤ L + ε := hfy ▸ hf.apply_le_of_eventually_le (Eventually.of_forall hhi)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Concrete nontrivial witness: `evenIndicatorLp` (which does not converge ordinarily) is
uniformly almost convergent to `1 / 2`. -/
theorem isAlmostConvergentTo_evenIndicatorLp :
    IsAlmostConvergentTo (⇑evenIndicatorLp) (1 / 2 : ℝ) := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨M, fun m hm n ↦ ?_⟩
  -- Step 1: Adjacent entries of `evenIndicatorLp` sum to `1`.
  have hpair : ∀ k : ℕ, evenIndicatorLp (k + 1) + evenIndicatorLp k = 1 := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h1 : Even (r + r) := ⟨r, rfl⟩
      have h2 : ¬ Even (r + r + 1) := by rintro ⟨s, hs⟩; omega
      simp [evenIndicatorLp_apply, h1, h2]
    · have h1 : ¬ Even (2 * r + 1) := by rintro ⟨s, hs⟩; omega
      have h2 : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
      simp [evenIndicatorLp_apply, h1, h2]
  -- Step 2: Combine telescoping differences with adjacent sums to bound `2 * S - (m + 1)`.
  have hsum_bd : |2 * (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i)) - (m + 1 : ℝ)| ≤ 1 := by
    have htel :
        ∑ i ∈ Finset.range (m + 1), (evenIndicatorLp (n + i + 1) - evenIndicatorLp (n + i)) =
          evenIndicatorLp (n + (m + 1)) - evenIndicatorLp n := by
      have h := Finset.sum_range_sub (fun i ↦ evenIndicatorLp (n + i)) (m + 1)
      simpa only [add_assoc, add_zero] using h
    have hadd :
        ∑ i ∈ Finset.range (m + 1), (evenIndicatorLp (n + i) + evenIndicatorLp (n + i + 1)) =
          (m + 1 : ℝ) := by
      have hstep : ∀ i : ℕ, evenIndicatorLp (n + i) + evenIndicatorLp (n + i + 1) = 1 := fun i ↦ by
        rw [add_comm (evenIndicatorLp (n + i))]
        exact hpair (n + i)
      simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
    have h2 : 2 * (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i)) =
        (m + 1 : ℝ) + evenIndicatorLp n - evenIndicatorLp (n + (m + 1)) := by
      have hsplit1 : (∑ i ∈ Finset.range (m + 1),
          (evenIndicatorLp (n + i) + evenIndicatorLp (n + i + 1))) =
          (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i)) +
          ∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i + 1) :=
        Finset.sum_add_distrib
      have hsplit2 : (∑ i ∈ Finset.range (m + 1),
          (evenIndicatorLp (n + i + 1) - evenIndicatorLp (n + i))) =
          (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i + 1)) -
          ∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i) :=
        Finset.sum_sub_distrib ..
      linarith
    rw [h2]
    have h0n : 0 ≤ evenIndicatorLp n ∧ evenIndicatorLp n ≤ 1 := by
      rw [evenIndicatorLp_apply]; split_ifs <;> norm_num
    have h0nm : 0 ≤ evenIndicatorLp (n + (m + 1)) ∧ evenIndicatorLp (n + (m + 1)) ≤ 1 := by
      rw [evenIndicatorLp_apply]; split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  -- Step 3: Divide by `2 * (m + 1)` and conclude `< ε`.
  have havg_eq : cesaroShiftAvg (⇑evenIndicatorLp) n m - 1 / 2 =
      (2 * (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i)) - (m + 1 : ℝ)) /
        (2 * (m + 1 : ℝ)) := by
    rw [cesaroShiftAvg_def, smul_eq_mul]
    field_simp
  rw [Real.norm_eq_abs, havg_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m + 1))]
  have hm_gt : 1 / (2 * ε) < (m + 1 : ℝ) := hM.trans_le (by exact_mod_cast hm.trans (Nat.le_succ m))
  have h1_lt : 1 < ε * (2 * (m + 1 : ℝ)) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm_gt
    linarith
  calc |2 * (∑ i ∈ Finset.range (m + 1), evenIndicatorLp (n + i)) - (m + 1 : ℝ)| /
          (2 * (m + 1 : ℝ))
      ≤ 1 / (2 * (m + 1 : ℝ)) := div_le_div_of_nonneg_right hsum_bd (by positivity)
    _ < ε := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m + 1))).mpr h1_lt

end BanachLimitConnection

end SequenceSpace

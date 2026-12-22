module

public import PaperLib.Analysis.Matrix.RestrictedIsometry

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Davenport Volumetric Measurement Lower Bound for Restricted Isometry Matrices

This module proves Mark A. Davenport's volumetric lower bounds on the number of rows
`Fintype.card m` required for an `m × n` matrix over `ℝ` or `ℂ` (with arbitrary finite index types
`m`, `n`) to satisfy the Restricted Isometry Property (RIP) of order `2 * k` with constant
`δ < 1` (`0 ≤ δ` enforced by `Matrix.HasRIPWith`), together with an explicit `1 × 1000`
symmetric-RIP witness demonstrating that doubling the sparsity order from `k` to `2 * k` is
necessary at `k = 1`.

## Main declarations

- `Matrix.davenportConst`, `Matrix.davenportConst_def`, `Matrix.davenportConst_zero`,
  `Matrix.davenportConst_pos`, `Matrix.davenportConst_le_div_log_two`: Davenport's volumetric
  constant `0.18 / Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1)` and its bounds on `0 ≤ δ < 1`.
- `Matrix.exists_signed_sparse_packing`, `Matrix.euclidean_ball_packing_card`: greedy signed
  `k`-sparse packing in `ℝ^n` and Euclidean ball-volume packing bound in `EuclideanSpace ℝ ι`.
- `Matrix.davenport_twoMul_rip_lower_bound_real`, `Matrix.davenport_rip_lower_bound_real`:
  unconditional measurement lower bounds
  `2 * davenportConst δ * k * Real.log (Fintype.card n / (2 * k)) ≤ Fintype.card m` and
  `davenportConst δ * k * Real.log (Fintype.card n / k) ≤ Fintype.card m` for real order-`2 * k`
  RIP matrices.
- `Matrix.davenport_twoMul_rip_lower_bound_complex`, `Matrix.davenport_rip_lower_bound_complex`:
  unconditional measurement lower bounds
  `davenportConst δ * k * Real.log (Fintype.card n / (2 * k)) ≤ Fintype.card m` and
  `(1 / 2) * davenportConst δ * k * Real.log (Fintype.card n / k) ≤ Fintype.card m` for complex
  order-`2 * k` RIP matrices.
- `Matrix.exists_isSymmetricRIP_one_lt_davenport`: explicit `1 × 1000` real matrix satisfying
  `IsSymmetricRIP 1` with `ripConst 1 = 1 / 2` while violating the un-doubled Davenport bound at
  `k = 1`.

## References

* Yahia Shabara, C. Emre Koksal, Eylem Ekici, *How Long to Estimate Sparse MIMO Channels*,
  arXiv:2101.07287 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory

namespace Matrix

/-! ### 1. Davenport Volumetric Constant -/

/-- Davenport's volumetric RIP constant `0.18 / Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1)`. -/
noncomputable def davenportConst (δ : ℝ) : ℝ :=
  (0.18 : ℝ) / Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1)

theorem davenportConst_def (δ : ℝ) :
    davenportConst δ = (0.18 : ℝ) / Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1) := by rfl

@[simp]
theorem davenportConst_zero : davenportConst 0 = (0.18 : ℝ) / Real.log 2 := by
  rw [davenportConst_def]
  norm_num

/-- For `0 ≤ δ < 1`, `Matrix.davenportConst δ` is strictly positive. -/
theorem davenportConst_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : 0 < davenportConst δ := by
  rw [davenportConst_def]
  have h1 : 1 ≤ (1 + δ) / (1 - δ) := (one_le_div (sub_pos.mpr hδ1)).mpr (by linarith)
  have hsqrt : 1 ≤ Real.sqrt ((1 + δ) / (1 - δ)) := Real.one_le_sqrt.mpr h1
  have hlog : 0 < Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1) := Real.log_pos (by linarith)
  positivity

/-- For `0 ≤ δ < 1`, `Matrix.davenportConst δ` is bounded above by `0.18 / Real.log 2`. -/
theorem davenportConst_le_div_log_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    davenportConst δ ≤ (0.18 : ℝ) / Real.log 2 := by
  rw [davenportConst_def]
  have h1 : 1 ≤ (1 + δ) / (1 - δ) := (one_le_div (sub_pos.mpr hδ1)).mpr (by linarith)
  have hsqrt : 1 ≤ Real.sqrt ((1 + δ) / (1 - δ)) := Real.one_le_sqrt.mpr h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  exact div_le_div_of_nonneg_left (by norm_num) hlog2 hlog_le

/-! ### 2. Combinatorial and Volumetric Packing Lemmas -/

section PackingHelpers

private lemma greedy_packing_finset {α : Type*} [Fintype α]
    (close : α → α → Prop) [DecidableRel close]
    (hrefl : ∀ a, close a a) (hsymm : ∀ {a b}, close a b → close b a) (B : ℝ)
    (hball : ∀ a : α, ((Finset.univ.filter (fun b ↦ close a b)).card : ℝ) ≤ B) :
    ∃ P : Finset α, (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ close a b) ∧
      (Fintype.card α : ℝ) ≤ (P.card : ℝ) * B := by
  classical
  have hgen : ∀ U : Finset α,
      ∃ P : Finset α, P ⊆ U ∧ (∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ close a b) ∧
        (U.card : ℝ) ≤ (P.card : ℝ) * B := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | ind N ih =>
      rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hNpos
      · obtain rfl : U = ∅ := Finset.card_eq_zero.mp hcard
        exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
      · obtain ⟨a, haU⟩ := Finset.card_pos.mp (hcard ▸ hNpos)
        let U' : Finset α := U.filter (fun b ↦ ¬ close a b)
        have haU' : a ∉ U' := by simp [U', hrefl a]
        have hU'sub : U' ⊆ U := Finset.filter_subset _ U
        have hlt : U'.card < N := by
          rw [← hcard]
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hU'sub).mpr ⟨a, haU, haU'⟩)
        obtain ⟨P', hP'sub, hP'sep, hP'card⟩ := ih U'.card hlt U' rfl
        have haP' : a ∉ P' := fun hmem ↦ haU' (hP'sub hmem)
        refine ⟨insert a P', Finset.insert_subset_iff.mpr ⟨haU, hP'sub.trans hU'sub⟩, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact (Finset.mem_filter.mp (hP'sub hy')).2
          · exact fun hcl ↦ (Finset.mem_filter.mp (hP'sub hx')).2 (hsymm hcl)
          · exact hP'sep x hx' y hy' hxy
        · have hsdiff_sub : U \ U' ⊆ Finset.univ.filter (fun b ↦ close a b) := by
            intro b hb
            rw [Finset.mem_sdiff] at hb
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            by_contra hnc
            exact hb.2 (Finset.mem_filter.mpr ⟨hb.1, hnc⟩)
          have hsdiff_le : ((U \ U').card : ℝ) ≤ B :=
            (Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)).trans (hball a)
          have hcard_eq : U.card = (U \ U').card + U'.card :=
            (Finset.card_sdiff_add_card_eq_card hU'sub).symm
          have hcard_cast : (N : ℝ) = ((U \ U').card : ℝ) + (U'.card : ℝ) := by
            exact_mod_cast hcard.symm.trans hcard_eq
          rw [Finset.card_insert_of_notMem haP', Nat.cast_add, Nat.cast_one]
          linarith
  obtain ⟨P, _, hsep, hcard⟩ := hgen Finset.univ
  exact ⟨P, hsep, by simpa using hcard⟩

private lemma descFactorial_mul_pow_le {k n j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    k.descFactorial j * n ^ j ≤ n.descFactorial j * k ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ k := Nat.le_of_succ_le hjk
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hih := ih hj_le
    have hstep : (k - j) * n ≤ (n - j) * k := by
      zify [hj_le, hj_le.trans hkn]
      nlinarith
    calc (k - j) * k.descFactorial j * (n ^ j * n)
        = (k.descFactorial j * n ^ j) * ((k - j) * n) := by ring
      _ ≤ (n.descFactorial j * k ^ j) * ((n - j) * k) := Nat.mul_le_mul hih hstep
      _ = (n - j) * n.descFactorial j * (k ^ j * k) := by ring

private lemma choose_sub_self_mul_pow_le {n k j : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    (n - j).choose (k - j) * n ^ j ≤ n.choose k * k ^ j := by
  have hchoose_j_le : k.choose j * n ^ j ≤ n.choose j * k ^ j := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos j)
    have hdesc := descFactorial_mul_pow_le hjk hkn
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    linarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos (hjk.trans hkn))
  calc n.choose j * ((n - j).choose (k - j) * n ^ j)
      = (n.choose j * (n - j).choose (k - j)) * n ^ j := by ring
    _ = (n.choose k * k.choose j) * n ^ j := by rw [← Nat.choose_mul hjk]
    _ = n.choose k * (k.choose j * n ^ j) := by ring
    _ ≤ n.choose k * (n.choose j * k ^ j) := Nat.mul_le_mul_left _ hchoose_j_le
    _ = n.choose j * (n.choose k * k ^ j) := by ring

/-- **Euclidean ball-packing volume bound**: any finite `2 * r`-separated subset `s` of
`EuclideanSpace ℝ ι` contained in the closed ball of radius `R` satisfies
`(s.card : ℝ) * r ^ Fintype.card ι ≤ (R + r) ^ Fintype.card ι`. -/
theorem euclidean_ball_packing_card {ι : Type*} [Fintype ι]
    (s : Finset (EuclideanSpace ℝ ι)) (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y)
    (hbound : ∀ x ∈ s, ‖x‖ ≤ R) :
    (s.card : ℝ) * r ^ Fintype.card ι ≤ (R + r) ^ Fintype.card ι := by
  let B₀ : Set (EuclideanSpace ℝ ι) := Metric.ball (0 : EuclideanSpace ℝ ι) 1
  have hdisj : (s : Set (EuclideanSpace ℝ ι)).PairwiseDisjoint (fun x ↦ Metric.ball x r) :=
    fun x hx y hy hxy ↦ Metric.ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ s, Metric.ball x r) ⊆ Metric.ball (0 : EuclideanSpace ℝ ι) (R + r) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    rw [dist_zero_right]
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ = dist z x + ‖x‖ := by rw [dist_eq_norm]
      _ < r + R := add_lt_add_of_lt_of_le hzx (hbound x hx)
      _ = R + r := add_comm r R
  have hmeas_le : ∑ x ∈ s, volume (Metric.ball x r) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ ι) (R + r)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hsub
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  have hball_r : ∀ x : EuclideanSpace ℝ ι,
      volume (Metric.ball x r) = ENNReal.ofReal (r ^ Fintype.card ι) * volume B₀ := by
    intro x
    rw [Measure.addHaar_ball_of_pos volume x hr, hfinrank]
  have hball_R : volume (Metric.ball (0 : EuclideanSpace ℝ ι) (R + r)) =
      ENNReal.ofReal ((R + r) ^ Fintype.card ι) * volume B₀ := by
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ ι) (by linarith), hfinrank]
  simp_rw [hball_r, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_le
  rw [hball_R] at hmeas_le
  have hvol_pos : volume B₀ ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ ι) zero_lt_one).ne'
  have hvol_top : volume B₀ ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ ι)) (r := 1)).ne
  have hcoef : (s.card : ENNReal) * ENNReal.ofReal (r ^ Fintype.card ι) ≤
      ENNReal.ofReal ((R + r) ^ Fintype.card ι) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hmeas_le
  have htoReal := ENNReal.toReal_le_of_le_ofReal (by positivity) hcoef
  have hrpow : 0 ≤ r ^ Fintype.card ι := by positivity
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrpow] using htoReal

end PackingHelpers

section SignedPacking

private abbrev SignedKSubset (n k : ℕ) : Type :=
  { p : Finset (Fin n) × (Fin n → Bool) // p.1.card = k ∧ ∀ j, j ∉ p.1 → p.2 j = false }

private def signedKSubsetEquiv (n k : ℕ) :
    SignedKSubset n k ≃ Σ S : { S : Finset (Fin n) // S.card = k }, (S.val → Bool) where
  toFun p := ⟨⟨p.val.1, p.property.1⟩, fun j ↦ p.val.2 j.val⟩
  invFun q := ⟨⟨q.1.val, fun j ↦ if hj : j ∈ q.1.val then q.2 ⟨j, hj⟩ else false⟩,
    q.1.property, fun _ hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj⟩
  left_inv p := by
    ext j
    · rfl
    · dsimp
      split_ifs with hj
      · rfl
      · exact (p.property.2 j hj).symm
  right_inv q := by
    rcases q with ⟨⟨S, hS⟩, f⟩
    ext
    · rfl
    · simp

private lemma card_signedKSubset (n k : ℕ) :
    Fintype.card (SignedKSubset n k) = n.choose k * 2 ^ k := by
  rw [Fintype.card_congr (signedKSubsetEquiv n k), Fintype.card_sigma]
  have hpow : { S : Finset (Fin n) // S.card = k } ≃
      (Finset.univ : Finset (Fin n)).powersetCard k :=
    { toFun := fun S ↦ ⟨S.val, Finset.mem_powersetCard_univ.mpr S.property⟩
      invFun := fun S ↦ ⟨S.val, Finset.mem_powersetCard_univ.mp S.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hterm : ∀ S : { S : Finset (Fin n) // S.card = k }, Fintype.card (S.val → Bool) = 2 ^ k := by
    intro S
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S.property]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_congr hpow, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def signedVec {n k : ℕ} (p : SignedKSubset n k) : Fin n → ℝ :=
  fun j ↦ if j ∈ p.val.1 then (if p.val.2 j then 1 / Real.sqrt k else -(1 / Real.sqrt k)) else 0

private lemma support_signedVec_eq {n k : ℕ} (p : SignedKSubset n k) :
    Function.support (signedVec p) = (p.val.1 : Set (Fin n)) := by
  by_cases hk0 : k = 0
  · have hp0 : p.val.1 = ∅ := Finset.card_eq_zero.mp (p.property.1.trans hk0)
    ext j
    simp [signedVec, hp0]
  · ext j
    by_cases hj : j ∈ p.val.1
    · cases hp : p.val.2 j <;> simp [signedVec, hj, hp, hk0]
    · simp [signedVec, hj]

private lemma norm_sq_signedVec {n k : ℕ} (hk : 1 ≤ k) (p : SignedKSubset n k) :
    (∑ j : Fin n, ‖signedVec p j‖ ^ 2) = 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ∀ j : Fin n, ‖signedVec p j‖ ^ 2 = if j ∈ p.val.1 then (1 : ℝ) / k else 0 := by
    intro j
    by_cases hj : j ∈ p.val.1
    · cases hp : p.val.2 j <;>
        simp [signedVec, hj, hp, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hkpos.le]
    · simp [signedVec, hj]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, p.property.1,
      nsmul_eq_mul]
  field_simp [hkpos.ne']

private def agreeSet {n k : ℕ} (p q : SignedKSubset n k) : Finset (Fin n) :=
  p.val.1.filter (fun j ↦ j ∈ q.val.1 ∧ p.val.2 j = q.val.2 j)

private lemma agreeSet_refl {n k : ℕ} (p : SignedKSubset n k) : agreeSet p p = p.val.1 := by
  ext j; simp [agreeSet]

private lemma agreeSet_symm {n k : ℕ} (p q : SignedKSubset n k) :
    agreeSet p q = agreeSet q p := by
  ext j; simp only [agreeSet, Finset.mem_filter]; tauto

private lemma norm_sq_signedVec_sub {n k : ℕ} (hk : 1 ≤ k) (p q : SignedKSubset n k) :
    (2 * ((k : ℝ) - ((agreeSet p q).card : ℝ)) / (k : ℝ)) ≤
      ∑ j : Fin n, ‖signedVec p j - signedVec q j‖ ^ 2 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let D1 : Finset (Fin n) := p.val.1 \ q.val.1
  let D2 : Finset (Fin n) := q.val.1 \ p.val.1
  let D3 : Finset (Fin n) := (p.val.1 ∩ q.val.1).filter (fun j ↦ p.val.2 j ≠ q.val.2 j)
  have h12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun j h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have h13 : Disjoint D1 D3 := Finset.disjoint_left.mpr fun j h1 h3 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h3).1).2
  have h23 : Disjoint D2 D3 := Finset.disjoint_left.mpr fun j h2 h3 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_filter.mp h3).1).1
  have hsum_ge : ∑ j ∈ D1 ∪ D2 ∪ D3, ‖signedVec p j - signedVec q j‖ ^ 2 ≤
      ∑ j : Fin n, ‖signedVec p j - signedVec q j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.sum_union h12]
    at hsum_ge
  have hD1 : ∑ j ∈ D1, ‖signedVec p j - signedVec q j‖ ^ 2 = (D1.card : ℝ) * ((1 : ℝ) / k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjp, hjq⟩ := Finset.mem_sdiff.mp hj
    cases hp : p.val.2 j <;>
      simp [signedVec, hjp, hjq, hp, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hkpos.le]
  have hD2 : ∑ j ∈ D2, ‖signedVec p j - signedVec q j‖ ^ 2 = (D2.card : ℝ) * ((1 : ℝ) / k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjq, hjp⟩ := Finset.mem_sdiff.mp hj
    cases hq : q.val.2 j <;>
      simp [signedVec, hjp, hjq, hq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hkpos.le]
  have hD3 : ∑ j ∈ D3, ‖signedVec p j - signedVec q j‖ ^ 2 = (D3.card : ℝ) * ((4 : ℝ) / k) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hinter, hne⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjp, hjq⟩ := Finset.mem_inter.mp hinter
    cases hp : p.val.2 j <;> cases hq : q.val.2 j
    · exact absurd (hp.trans hq.symm) hne
    · simp [signedVec, hjp, hjq, hp, hq, Real.norm_eq_abs, sq_abs]
      ring_nf; rw [inv_pow, Real.sq_sqrt hkpos.le]
    · simp [signedVec, hjp, hjq, hp, hq, Real.norm_eq_abs, sq_abs]
      ring_nf; rw [inv_pow, Real.sq_sqrt hkpos.le]
    · exact absurd (hp.trans hq.symm) hne
  have hinter_eq : p.val.1 ∩ q.val.1 = agreeSet p q ∪ D3 := by
    ext j; simp only [agreeSet, D3, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_a3 : Disjoint (agreeSet p q) D3 := Finset.disjoint_left.mpr fun j ha h3 ↦
    (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp ha).2.2
  have hcard_inter : (p.val.1 ∩ q.val.1).card = (agreeSet p q).card + D3.card := by
    rw [hinter_eq, Finset.card_union_of_disjoint hdisj_a3]
  have hcard_D1 : D1.card + (p.val.1 ∩ q.val.1).card = k :=
    (Finset.card_sdiff_add_card_inter p.val.1 q.val.1).trans p.property.1
  have hcard_D2 : D2.card + (p.val.1 ∩ q.val.1).card = k := by
    rw [Finset.inter_comm]
    exact (Finset.card_sdiff_add_card_inter q.val.1 p.val.1).trans q.property.1
  set a : ℝ := ((agreeSet p q).card : ℝ)
  set d : ℝ := (D3.card : ℝ)
  have hD1_real : (D1.card : ℝ) = (k : ℝ) - a - d := by
    have : (D1.card : ℝ) + a + d = (k : ℝ) := by
      dsimp [a, d]
      exact_mod_cast (by omega : D1.card + (agreeSet p q).card + D3.card = k)
    linarith
  have hD2_real : (D2.card : ℝ) = (k : ℝ) - a - d := by
    have : (D2.card : ℝ) + a + d = (k : ℝ) := by
      dsimp [a, d]
      exact_mod_cast (by omega : D2.card + (agreeSet p q).card + D3.card = k)
    linarith
  rw [hD1, hD2, hD3, hD1_real, hD2_real] at hsum_ge
  have halg : (2 * ((k : ℝ) - a) / (k : ℝ)) ≤
      ((k : ℝ) - a - d) * (1 / (k : ℝ)) + ((k : ℝ) - a - d) * (1 / (k : ℝ)) +
        d * (4 / (k : ℝ)) := by
    have hdiff : ((k : ℝ) - a - d) * (1 / (k : ℝ)) + ((k : ℝ) - a - d) * (1 / (k : ℝ)) +
        d * (4 / (k : ℝ)) - (2 * ((k : ℝ) - a) / (k : ℝ)) = 2 * d * (k : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hpos2 : 0 ≤ 2 * d * (k : ℝ)⁻¹ :=
      mul_nonneg (mul_nonneg (by norm_num) hd0) (inv_nonneg.mpr hkpos.le)
    linarith
  exact halg.trans hsum_ge

private lemma card_agreeSet_gt_le {n k : ℕ} (hk : 1 ≤ k) (hkn : 8 * k < n)
    (p : SignedKSubset n k) :
    ((Finset.univ.filter
        (fun q : SignedKSubset n k ↦ 7 * k < 9 * (agreeSet p q).card)).card : ℝ) ≤
      ((n.choose k * 2 ^ k : ℕ) : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
  have hk_le_n : k ≤ n := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let F : Finset (SignedKSubset n k) :=
    Finset.univ.filter (fun q : SignedKSubset n k ↦ 7 * k < 9 * (agreeSet p q).card)
  let Fiber : Finset (Fin n) → Finset (SignedKSubset n k) :=
    fun A ↦ F.filter (fun q ↦ agreeSet p q = A)
  have hF_eq : F = p.val.1.powerset.biUnion Fiber := by
    ext q
    simp only [F, Fiber, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hq ↦ ⟨agreeSet p q, Finset.filter_subset _ _, hq, rfl⟩,
      fun ⟨_, _, hq, _⟩ ↦ hq⟩
  have hdisj : (p.val.1.powerset : Set (Finset (Fin n))).PairwiseDisjoint Fiber :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_F : F.card = ∑ A ∈ p.val.1.powerset, (Fiber A).card := by
    rw [hF_eq, Finset.card_biUnion hdisj]
  have hfiber_nat : ∀ A ∈ p.val.1.powerset, 7 * k < 9 * A.card →
      (Fiber A).card ≤ (n - A.card).choose (k - A.card) * 2 ^ (k - A.card) := by
    intro A _ _
    let SubT : Type :=
      Σ B : { B : Finset (Fin n) // B ⊆ Finset.univ \ A ∧ B.card = k - A.card }, (B.val → Bool)
    have hSubT_card :
        Fintype.card SubT = (n - A.card).choose (k - A.card) * 2 ^ (k - A.card) := by
      rw [Fintype.card_sigma]
      have hterm : ∀ B : { B : Finset (Fin n) // B ⊆ Finset.univ \ A ∧ B.card = k - A.card },
          Fintype.card (B.val → Bool) = 2 ^ (k - A.card) := by
        intro B
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, B.property.2]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hsub_eq : { B : Finset (Fin n) // B ⊆ Finset.univ \ A ∧ B.card = k - A.card } ≃
          (Finset.univ \ A).powersetCard (k - A.card) :=
        { toFun := fun B ↦ ⟨B.val, Finset.mem_powersetCard.mpr B.property⟩
          invFun := fun B ↦ ⟨B.val, Finset.mem_powersetCard.mp B.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsdiff_card : (Finset.univ \ A).card = n - A.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        rw [Finset.card_univ, Fintype.card_fin] at h
        omega
      rw [Fintype.card_congr hsub_eq, Fintype.card_coe, Finset.card_powersetCard, hsdiff_card]
    let φ : Fiber A → SubT := fun q ↦
      have hagr : agreeSet p q.val = A := (Finset.mem_filter.mp q.property).2
      have hAq : A ⊆ q.val.val.1 := fun i hi ↦ by
        rw [← hagr] at hi; exact (Finset.mem_filter.mp hi).2.1
      have hBcard : (q.val.val.1 \ A).card = k - A.card := by
        have h := Finset.card_sdiff_add_card_eq_card hAq
        have hqcard := q.val.property.1
        omega
      ⟨⟨q.val.val.1 \ A, Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, hBcard⟩,
        fun x ↦ q.val.val.2 x.val⟩
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hφ
      have hagr₁ : agreeSet p q₁.val = A := (Finset.mem_filter.mp q₁.property).2
      have hagr₂ : agreeSet p q₂.val = A := (Finset.mem_filter.mp q₂.property).2
      have hAq₁ : A ⊆ q₁.val.val.1 := fun i hi ↦ by
        rw [← hagr₁] at hi; exact (Finset.mem_filter.mp hi).2.1
      have hAq₂ : A ⊆ q₂.val.val.1 := fun i hi ↦ by
        rw [← hagr₂] at hi; exact (Finset.mem_filter.mp hi).2.1
      have hB_eq : q₁.val.val.1 \ A = q₂.val.val.1 \ A := congrArg (fun s : SubT ↦ s.1.val) hφ
      have hset : q₁.val.val.1 = q₂.val.val.1 := by
        ext i
        by_cases hiA : i ∈ A
        · exact ⟨fun _ ↦ hAq₂ hiA, fun _ ↦ hAq₁ hiA⟩
        · have hmem := Finset.ext_iff.mp hB_eq i
          simpa [Finset.mem_sdiff, hiA] using hmem
      have hfun : q₁.val.val.2 = q₂.val.val.2 := by
        funext i
        by_cases hiA : i ∈ A
        · have h1 : p.val.2 i = q₁.val.val.2 i := by
            rw [← hagr₁] at hiA; exact (Finset.mem_filter.mp hiA).2.2
          have h2 : p.val.2 i = q₂.val.val.2 i := by
            rw [← hagr₂] at hiA; exact (Finset.mem_filter.mp hiA).2.2
          exact h1.symm.trans h2
        · by_cases hiq : i ∈ q₁.val.val.1
          · have heval := congrArg
              (fun s : SubT ↦ if hi : i ∈ s.1.val then s.2 ⟨i, hi⟩ else false) hφ
            have hi₁ : i ∈ q₁.val.val.1 \ A := Finset.mem_sdiff.mpr ⟨hiq, hiA⟩
            have hi₂ : i ∈ q₂.val.val.1 \ A := Finset.mem_sdiff.mpr ⟨hset ▸ hiq, hiA⟩
            simpa [φ, hi₁, hi₂] using heval
          · have hiq₂ : i ∉ q₂.val.val.1 := hset ▸ hiq
            rw [q₁.val.property.2 i hiq, q₂.val.property.2 i hiq₂]
      exact Subtype.ext (Subtype.ext (Prod.ext hset hfun))
    rw [← Fintype.card_coe (Fiber A), ← hSubT_card]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hfiber_real : ∀ A ∈ p.val.1.powerset,
      ((Fiber A).card : ℝ) ≤
        ((n.choose k * 2 ^ k : ℕ) : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9) := by
    intro A hApow
    by_cases hgt : 7 * k < 9 * A.card
    · set j := A.card
      have hjk : j ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hApow)).trans p.property.1.le
      have hnat_le := hfiber_nat A hApow hgt
      have hchoose : ((n - j).choose (k - j) : ℝ) * (n : ℝ) ^ j ≤
          (n.choose k : ℝ) * (k : ℝ) ^ j := by
        exact_mod_cast choose_sub_self_mul_pow_le hjk hk_le_n
      have hpow2 : (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      have h2n_pos : 0 < (2 * (n : ℝ)) ^ j := by positivity
      have hstep1 : (((n - j).choose (k - j) * 2 ^ (k - j) : ℕ) : ℝ) ≤
          ((n.choose k * 2 ^ k : ℕ) : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) ^ j := by
        rw [div_pow, mul_div_assoc', le_div_iff₀ h2n_pos]
        calc (((n - j).choose (k - j) * 2 ^ (k - j) : ℕ) : ℝ) * (2 * (n : ℝ)) ^ j
            = (((n - j).choose (k - j) : ℝ) * (n : ℝ) ^ j) *
                ((2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j) := by push_cast; rw [mul_pow]; ring
          _ ≤ ((n.choose k : ℝ) * (k : ℝ) ^ j) * (2 : ℝ) ^ k := by
              rw [hpow2]
              exact mul_le_mul_of_nonneg_right hchoose (by positivity)
          _ = ((n.choose k * 2 ^ k : ℕ) : ℝ) * (k : ℝ) ^ j := by push_cast; ring
      have hbase_pos : 0 < (k : ℝ) / (2 * (n : ℝ)) := by positivity
      have hbase_le : (k : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        linarith
      have hexp_le : (7 * k : ℝ) / 9 ≤ (j : ℝ) := by
        have hgt_r : (7 * k : ℝ) < 9 * (j : ℝ) := by exact_mod_cast hgt
        linarith
      have hrpow_le : ((k : ℝ) / (2 * (n : ℝ))) ^ j ≤
          ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hexp_le
      exact ((Nat.cast_le.mpr hnat_le).trans hstep1).trans
        (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    · have hzero : Fiber A = ∅ := by
        ext q
        simp only [Fiber, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h7 rfl
        exact hgt h7
      rw [hzero, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le : (F.card : ℝ) ≤
      (2 : ℝ) ^ k * (((n.choose k * 2 ^ k : ℕ) : ℝ) *
        ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9)) := by
    rw [hcard_F, Nat.cast_sum]
    calc ∑ A ∈ p.val.1.powerset, ((Fiber A).card : ℝ)
        ≤ ∑ _A ∈ p.val.1.powerset, (((n.choose k * 2 ^ k : ℕ) : ℝ) *
            ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9)) :=
          Finset.sum_le_sum hfiber_real
      _ = (2 : ℝ) ^ k * (((n.choose k * 2 ^ k : ℕ) : ℝ) *
            ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9)) := by
          rw [Finset.sum_const, Finset.card_powerset, p.property.1, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  have hfactor : (2 : ℝ) ^ k * ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9) ≤
      ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
    have hsplit : (k : ℝ) / (2 * (n : ℝ)) = (2 : ℝ)⁻¹ * ((k : ℝ) / (n : ℝ)) := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast]
    calc (2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ (-((7 * k : ℝ) / 9)) *
            ((k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9))
        = ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-((7 * k : ℝ) / 9))) *
            ((k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by ring
      _ = (2 : ℝ) ^ ((2 * k : ℝ) / 9) * ((k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
          rw [← Real.rpow_add two_pos]
          congr 2
          ring
      _ ≤ (2 : ℝ) ^ ((7 * k : ℝ) / 9) * ((k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
          refine mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
          linarith
      _ = ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          ring
  calc (F.card : ℝ)
      ≤ ((n.choose k * 2 ^ k : ℕ) : ℝ) *
          ((2 : ℝ) ^ k * ((k : ℝ) / (2 * (n : ℝ))) ^ ((7 * k : ℝ) / 9)) := by linarith
    _ ≤ ((n.choose k * 2 ^ k : ℕ) : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)

private lemma signedVec_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (signedVec (n := n) (k := k)) := by
  intro p q hEq
  have hkpos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsupp : p.val.1 = q.val.1 := by
    have hset : (p.val.1 : Set (Fin n)) = (q.val.1 : Set (Fin n)) := by
      rw [← support_signedVec_eq p, ← support_signedVec_eq q, hEq]
    exact Finset.coe_injective hset
  have hfun : p.val.2 = q.val.2 := by
    funext j
    by_cases hj : j ∈ p.val.1
    · have hjq : j ∈ q.val.1 := hsupp ▸ hj
      have hval := congr_fun hEq j
      cases hp : p.val.2 j <;> cases hq : q.val.2 j
      · rfl
      · simp [signedVec, hj, hjq, hp, hq] at hval
        linarith [inv_pos.mpr hkpos]
      · simp [signedVec, hj, hjq, hp, hq] at hval
        linarith [inv_pos.mpr hkpos]
      · rfl
    · have hjq : j ∉ q.val.1 := hsupp ▸ hj
      rw [p.property.2 j hj, q.property.2 j hjq]
  exact Subtype.ext (Prod.ext hsupp hfun)

/-- **Signed sparse packing lemma**: for `1 ≤ k` and `8 * k < n`, there exists a finite subset
`P : Finset (Fin n → ℝ)` of unit-norm `k`-sparse signed vectors (supported on `k` coordinates with
nonzero entries in `{±(1 / Real.sqrt k)}`) such that
`((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9) ≤ (P.card : ℝ)` and
`(4 : ℝ) / 9 ≤ ∑ j : Fin n, ‖x j - y j‖ ^ 2` for all distinct `x, y ∈ P`. -/
theorem exists_signed_sparse_packing {n k : ℕ} (hk : 1 ≤ k) (hkn : 8 * k < n) :
    ∃ P : Finset (Fin n → ℝ),
      ((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9) ≤ (P.card : ℝ) ∧
      (∀ x ∈ P, (Function.support x).ncard = k ∧ (∑ j : Fin n, ‖x j‖ ^ 2) = 1 ∧
        ∀ j : Fin n, x j = 0 ∨ x j = 1 / Real.sqrt k ∨ x j = -(1 / Real.sqrt k)) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (4 : ℝ) / 9 ≤ ∑ j : Fin n, ‖x j - y j‖ ^ 2) := by
  classical
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let B : ℝ := ((n.choose k * 2 ^ k : ℕ) : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9)
  obtain ⟨P, hPsep, hPcard_raw⟩ := greedy_packing_finset
    (fun p q : SignedKSubset n k ↦ 7 * k < 9 * (agreeSet p q).card)
    (fun p ↦ by rw [agreeSet_refl, p.property.1]; omega)
    (fun {p q} h ↦ by rwa [agreeSet_symm])
    B (card_agreeSet_gt_le hk hkn)
  have hN_pos : 0 < ((n.choose k * 2 ^ k : ℕ) : ℝ) := by
    have hch : 0 < n.choose k := Nat.choose_pos (by omega)
    positivity
  rw [card_signedKSubset] at hPcard_raw
  have hPcard : ((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9) ≤ (P.card : ℝ) := by
    have h1 : 1 ≤ (P.card : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by
      have hmul : ((n.choose k * 2 ^ k : ℕ) : ℝ) * 1 ≤
          ((n.choose k * 2 ^ k : ℕ) : ℝ) *
            ((P.card : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9)) := by
        dsimp [B] at hPcard_raw; linarith
      exact le_of_mul_le_mul_left hmul hN_pos
    have hinv : (((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9))⁻¹ =
        ((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hrpos : 0 < ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by positivity
    calc ((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9)
        = 1 / ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) := by rw [one_div, hinv]
      _ ≤ ((P.card : ℝ) * ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9)) /
            ((2 * k : ℝ) / (n : ℝ)) ^ ((7 * k : ℝ) / 9) :=
          div_le_div_of_nonneg_right h1 hrpos.le
      _ = (P.card : ℝ) := mul_div_cancel_right₀ _ hrpos.ne'
  refine ⟨P.image signedVec, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective P (signedVec_injective hk)]
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, norm_sq_signedVec hk p, fun j ↦ ?_⟩
    · rw [support_signedVec_eq, Set.ncard_coe_finset, p.property.1]
    · by_cases hj : j ∈ p.val.1 <;> cases hp : p.val.2 j <;> simp [signedVec, hj, hp]
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h ↦ hxy (h ▸ rfl)
    have hnot_close : 9 * (agreeSet p q).card ≤ 7 * k := not_lt.mp (hPsep p hp q hq hpq)
    have hagr_le : ((agreeSet p q).card : ℝ) ≤ (7 * k : ℝ) / 9 := by
      have : 9 * ((agreeSet p q).card : ℝ) ≤ 7 * (k : ℝ) := by exact_mod_cast hnot_close
      linarith
    refine le_trans ?_ (norm_sq_signedVec_sub hk p q)
    rw [le_div_iff₀ hkpos]
    linarith

/-! ### 3. Unified Volumetric Lower Bound and Main Theorems Over `ℝ` and `ℂ` -/

private lemma log_nat_div_nonpos {a b : ℕ} (hab : a ≤ b) :
    Real.log ((a : ℝ) / (b : ℝ)) ≤ 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hapos
  · simp
  · have hbpos : 0 < b := lt_of_lt_of_le hapos hab
    refine Real.log_nonpos (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast hab

private lemma log_nat_div_le_two_log_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 4 * b) :
    Real.log ((a : ℝ) / (b : ℝ)) ≤ 2 * Real.log 2 := by
  have hdiv_pos : 0 < (a : ℝ) / (b : ℝ) := by positivity
  have hdiv_le : (a : ℝ) / (b : ℝ) ≤ (2 : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (a : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hab
    linarith
  simpa [Real.log_pow] using Real.log_le_log hdiv_pos hdiv_le

private lemma log_nat_div_le_two_log_div_twoMul {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k ≤ n) :
    Real.log ((n : ℝ) / (k : ℝ)) ≤ 2 * Real.log ((n : ℝ) / (2 * k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn4 : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) / (k : ℝ) ≤ ((n : ℝ) / (2 * k : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hkpos (by positivity)]
    have hprod : 0 ≤ (n : ℝ) * (k : ℝ) * ((n : ℝ) - 4 * (k : ℝ)) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq

private lemma packing_dim_lower_bound {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {m n k : ℕ} {δ : ℝ} (G : Matrix (Fin m) (Fin n) 𝕜)
    (hδ1 : δ < 1) (hk : 1 ≤ k) (hkn : 8 * k < n)
    (hG : G.HasRIPWith (2 * k) δ)
    (φ : (Fin m → 𝕜) → EuclideanSpace ℝ ι)
    (hφ_norm : ∀ y : Fin m → 𝕜, ‖φ y‖ ^ 2 = ∑ i : Fin m, ‖y i‖ ^ 2)
    (hφ_dist : ∀ y₁ y₂ : Fin m → 𝕜, dist (φ y₁) (φ y₂) ^ 2 = ∑ i : Fin m, ‖(y₁ - y₂) i‖ ^ 2) :
    ((7 : ℝ) / 18) / Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1) * (k : ℝ) *
      Real.log ((n : ℝ) / (2 * k : ℝ)) ≤ (Fintype.card ι : ℝ) := by
  classical
  have hδ0 : 0 ≤ δ := (hasRIPWith_iff.mp hG).1
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1sub_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨P, hPcard, hPprop, hPsep⟩ := exists_signed_sparse_packing hk hkn
  let vecC : (Fin n → ℝ) → (Fin n → 𝕜) := fun x j ↦ (x j : 𝕜)
  have hvecC_supp : ∀ x ∈ P, (Function.support (vecC x)).ncard ≤ 2 * k := by
    intro x hx
    have hsupp : Function.support (vecC x) = Function.support x := by ext j; simp [vecC]
    rw [hsupp, (hPprop x hx).1]
    omega
  have hvecC_norm : ∀ x ∈ P, ∑ j : Fin n, ‖vecC x j‖ ^ 2 = 1 := by
    intro x hx
    simp_rw [vecC, RCLike.norm_ofReal, ← Real.norm_eq_abs]
    exact (hPprop x hx).2.1
  have hvecC_sub_supp : ∀ x ∈ P, ∀ y ∈ P, (Function.support (vecC x - vecC y)).ncard ≤ 2 * k := by
    intro x hx y hy
    have hsub : Function.support (vecC x - vecC y) ⊆ Function.support x ∪ Function.support y := by
      intro j hj
      by_contra hnot
      rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or, not_not, not_not]
        at hnot
      exact hj (by simp [vecC, hnot.1, hnot.2])
    calc (Function.support (vecC x - vecC y)).ncard
        ≤ (Function.support x ∪ Function.support y).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Function.support x).ncard + (Function.support y).ncard :=
          Set.ncard_union_le _ _
      _ = 2 * k := by rw [(hPprop x hx).1, (hPprop y hy).1]; ring
  let r : ℝ := (1 / 3 : ℝ) * Real.sqrt (1 - δ)
  let R : ℝ := Real.sqrt (1 + δ)
  have hr_pos : 0 < r := by positivity
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let emb : (Fin n → ℝ) → EuclideanSpace ℝ ι := fun x ↦ φ (G *ᵥ vecC x)
  have hemb_bound : ∀ x ∈ P, ‖emb x‖ ≤ R := by
    intro x hx
    have hhi := ((hasRIPWith_iff.mp hG).2 (vecC x) (hvecC_supp x hx)).2
    rw [hvecC_norm x hx, mul_one, ← hφ_norm] at hhi
    exact Real.le_sqrt_of_sq_le hhi
  have hemb_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * r ≤ dist (emb x) (emb y) := by
    intro x hx y hy hxy
    have hdiff_norm : (4 : ℝ) / 9 ≤ ∑ j : Fin n, ‖(vecC x - vecC y) j‖ ^ 2 := by
      have hconv : ∑ j : Fin n, ‖(vecC x - vecC y) j‖ ^ 2 =
          ∑ j : Fin n, ‖x j - y j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.sub_apply, vecC, ← RCLike.ofReal_sub, RCLike.norm_ofReal, Real.norm_eq_abs]
      rw [hconv]
      exact hPsep x hx y hy hxy
    have hlo := ((hasRIPWith_iff.mp hG).2 (vecC x - vecC y) (hvecC_sub_supp x hx y hy)).1
    have hmul_sub : G *ᵥ (vecC x - vecC y) = G *ᵥ vecC x - G *ᵥ vecC y :=
      Matrix.mulVec_sub G (vecC x) (vecC y)
    rw [hmul_sub, ← hφ_dist] at hlo
    have hdist_sq : (2 * r) ^ 2 ≤ dist (emb x) (emb y) ^ 2 := by
      calc (2 * r) ^ 2 = (1 - δ) * ((4 : ℝ) / 9) := by
            dsimp [r]; rw [mul_pow, mul_pow, Real.sq_sqrt h1sub_pos.le]; ring
        _ ≤ (1 - δ) * ∑ j : Fin n, ‖(vecC x - vecC y) j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hdiff_norm h1sub_pos.le
        _ ≤ dist (emb x) (emb y) ^ 2 := hlo
    exact le_of_sq_le_sq hdist_sq dist_nonneg
  have hinj : Set.InjOn emb P := by
    intro x hx y hy heq
    by_contra hxy
    have hsep := hemb_sep x hx y hy hxy
    rw [heq, dist_self] at hsep
    linarith
  let Q : Finset (EuclideanSpace ℝ ι) := P.image emb
  have hQ_card : Q.card = P.card := Finset.card_image_of_injOn hinj
  have hvol := euclidean_ball_packing_card Q r R hr_pos hR_nonneg
    (by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact hemb_sep x hx y hy (fun h ↦ huv (congrArg emb h)))
    (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact hemb_bound x hx)
  rw [hQ_card] at hvol
  set s : ℝ := Real.sqrt ((1 + δ) / (1 - δ))
  have hs_ge_one : 1 ≤ s :=
    Real.one_le_sqrt.mpr ((one_le_div h1sub_pos).mpr (by linarith))
  have hratio : (R + r) / r ≤ (s + 1) ^ 2 := by
    have h1 : (R + r) / r = 3 * s + 1 := by
      have hdiv : R / r = 3 * s := by
        dsimp [R, r, s]
        rw [Real.sqrt_div (by linarith : 0 ≤ 1 + δ)]
        field_simp [(Real.sqrt_pos.mpr h1sub_pos).ne']
      rw [add_div, div_self hr_pos.ne', hdiv]
    rw [h1]
    nlinarith
  have hP_upper : (P.card : ℝ) ≤ (s + 1) ^ (2 * Fintype.card ι) := by
    have h1 : (P.card : ℝ) ≤ ((R + r) / r) ^ Fintype.card ι := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hvol
    calc (P.card : ℝ) ≤ ((R + r) / r) ^ Fintype.card ι := h1
      _ ≤ ((s + 1) ^ 2) ^ Fintype.card ι :=
          pow_le_pow_left₀ (by positivity) hratio _
      _ = (s + 1) ^ (2 * Fintype.card ι) := (pow_mul (s + 1) 2 (Fintype.card ι)).symm
  have hcomb : ((n : ℝ) / (2 * k : ℝ)) ^ ((7 * k : ℝ) / 9) ≤
      (s + 1) ^ (2 * Fintype.card ι) := hPcard.trans hP_upper
  have hlog_ineq := Real.log_le_log (by positivity) hcomb
  have hratio_gt_one : 1 < (n : ℝ) / (2 * k : ℝ) := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast (by omega : 2 * k < n)
  rw [Real.log_rpow (by linarith), Real.log_pow] at hlog_ineq
  have hlogs_pos : 0 < Real.log (s + 1) := Real.log_pos (by linarith)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hlogs_pos]
  push_cast at hlog_ineq
  linarith

private lemma davenport_twoMul_rip_lower_bound_real_fin {m n k : ℕ} {δ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    2 * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) ≤ (m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos_nat
  · simp
  have hk : 1 ≤ k := hkpos_nat
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ δ := (hasRIPWith_iff.mp hG).1
  have hc_pos : 0 < davenportConst δ := davenportConst_pos hδ0 hδ1
  by_cases hn_le : n ≤ 2 * k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by exact_mod_cast log_nat_div_nonpos hn_le)).trans (Nat.cast_nonneg m)
  · by_cases hn8 : n ≤ 8 * k
    · have hm_ge : 2 * k ≤ m := by
        have hmin := min_le_card_of_hasRIPWith hδ1 hG
        simp only [Fintype.card_fin] at hmin
        omega
      have hlog_le : Real.log ((n : ℝ) / (2 * k : ℝ)) ≤ 2 * Real.log 2 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          log_nat_div_le_two_log_two (a := n) (b := 2 * k) (by omega) (by omega) (by omega)
      have hlog_pos : 0 < Real.log ((n : ℝ) / (2 * k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k < n)))
      have hdav_le := davenportConst_le_div_log_two hδ0 hδ1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc 2 * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ))
          ≤ 2 * ((0.18 : ℝ) / Real.log 2) * (k : ℝ) * (2 * Real.log 2) :=
            mul_le_mul (by nlinarith) hlog_le hlog_pos.le (by positivity)
        _ = (0.72 : ℝ) * (k : ℝ) := by field_simp [hlog2_pos.ne']; ring
        _ ≤ (2 * k : ℝ) := by linarith
        _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
    · have hkn : 8 * k < n := not_le.mp hn8
      have hpack := packing_dim_lower_bound G hδ1 hk hkn hG (WithLp.toLp 2)
        (fun y ↦ by
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
        (fun y₁ y₂ ↦ by
          rw [PiLp.dist_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dist_eq_norm]; rfl)
      rw [Fintype.card_fin] at hpack
      refine le_trans ?_ hpack
      rw [davenportConst_def]
      set L1 := Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1)
      have hL1_pos : 0 < L1 := by
        have h1 : 1 ≤ (1 + δ) / (1 - δ) := (one_le_div (sub_pos.mpr hδ1)).mpr (by linarith)
        have hsqrt : 1 ≤ Real.sqrt ((1 + δ) / (1 - δ)) := Real.one_le_sqrt.mpr h1
        exact Real.log_pos (by linarith)
      have hL2_pos : 0 < Real.log ((n : ℝ) / (2 * k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k < n)))
      have hcoef : 2 * ((0.18 : ℝ) / L1) ≤ ((7 : ℝ) / 18) / L1 := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hL1_pos]
        norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hk0) hL2_pos.le

/-- Davenport's volumetric measurement lower bound over `ℝ` (`2 * k` form): any real `m × n`
matrix `G` satisfying `G.HasRIPWith (2 * k) δ` with `δ < 1` satisfies
`2 * davenportConst δ * k * Real.log (Fintype.card n / (2 * k)) ≤ Fintype.card m`. -/
theorem davenport_twoMul_rip_lower_bound_real {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {δ : ℝ} {G : Matrix m n ℝ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    2 * davenportConst δ * (k : ℝ) * Real.log ((Fintype.card n : ℝ) / (2 * k : ℝ)) ≤
      (Fintype.card m : ℝ) :=
  davenport_twoMul_rip_lower_bound_real_fin hδ1
    ((hasRIPWith_reindex (Fintype.equivFin m) (Fintype.equivFin n) G (2 * k) δ).mpr hG)

private lemma davenport_rip_lower_bound_real_fin {m n k : ℕ} {δ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℝ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos_nat
  · simp
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ δ := (hasRIPWith_iff.mp hG).1
  have hc_pos : 0 < davenportConst δ := davenportConst_pos hδ0 hδ1
  by_cases hn_le : n ≤ k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nat_div_nonpos hn_le)).trans
      (Nat.cast_nonneg m)
  · by_cases hn4 : n ≤ 4 * k
    · have hm_ge : k ≤ m := by
        have hmin := min_le_card_of_hasRIPWith hδ1 hG
        simp only [Fintype.card_fin] at hmin
        omega
      have hlog_le := log_nat_div_le_two_log_two (by omega : 0 < n) hkpos_nat hn4
      have hlog_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : k < n)))
      have hdav_le := davenportConst_le_div_log_two hδ0 hδ1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          ≤ ((0.18 : ℝ) / Real.log 2) * (k : ℝ) * (2 * Real.log 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdav_le hk0) hlog_le
              hlog_pos.le (by positivity)
        _ = (0.36 : ℝ) * (k : ℝ) := by field_simp [hlog2_pos.ne']; ring
        _ ≤ (k : ℝ) := by linarith
        _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
    · have hlog_le := log_nat_div_le_two_log_div_twoMul (n := n) hkpos_nat (by omega)
      calc davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          ≤ davenportConst δ * (k : ℝ) * (2 * Real.log ((n : ℝ) / (2 * k : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) := by ring
        _ ≤ (m : ℝ) := davenport_twoMul_rip_lower_bound_real_fin hδ1 hG

/-- Davenport's volumetric measurement lower bound over `ℝ` (`n / k` form): any real `m × n`
matrix `G` satisfying `G.HasRIPWith (2 * k) δ` with `δ < 1` satisfies
`davenportConst δ * k * Real.log (Fintype.card n / k) ≤ Fintype.card m`. -/
theorem davenport_rip_lower_bound_real {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {δ : ℝ} {G : Matrix m n ℝ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    davenportConst δ * (k : ℝ) * Real.log ((Fintype.card n : ℝ) / (k : ℝ)) ≤
      (Fintype.card m : ℝ) :=
  davenport_rip_lower_bound_real_fin hδ1
    ((hasRIPWith_reindex (Fintype.equivFin m) (Fintype.equivFin n) G (2 * k) δ).mpr hG)

private noncomputable def complexVecToRealLp {m : ℕ} (y : Fin m → ℂ) :
    EuclideanSpace ℝ (Fin m × Fin 2) :=
  WithLp.toLp 2 (fun q ↦ if q.2 = 0 then (y q.1).re else (y q.1).im)

private lemma norm_sq_complexVecToRealLp {m : ℕ} (y : Fin m → ℂ) :
    ‖complexVecToRealLp y‖ ^ 2 = ∑ i : Fin m, ‖y i‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [complexVecToRealLp, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma davenport_twoMul_rip_lower_bound_complex_fin {m n k : ℕ} {δ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℂ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) ≤ (m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos_nat
  · simp
  have hk : 1 ≤ k := hkpos_nat
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ δ := (hasRIPWith_iff.mp hG).1
  have hc_pos : 0 < davenportConst δ := davenportConst_pos hδ0 hδ1
  by_cases hn_le : n ≤ 2 * k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by exact_mod_cast log_nat_div_nonpos hn_le)).trans (Nat.cast_nonneg m)
  · by_cases hn8 : n ≤ 8 * k
    · have hm_ge : 2 * k ≤ m := by
        have hmin := min_le_card_of_hasRIPWith hδ1 hG
        simp only [Fintype.card_fin] at hmin
        omega
      have hlog_le : Real.log ((n : ℝ) / (2 * k : ℝ)) ≤ 2 * Real.log 2 := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          log_nat_div_le_two_log_two (a := n) (b := 2 * k) (by omega) (by omega) (by omega)
      have hlog_pos : 0 < Real.log ((n : ℝ) / (2 * k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k < n)))
      have hdav_le := davenportConst_le_div_log_two hδ0 hδ1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ))
          ≤ ((0.18 : ℝ) / Real.log 2) * (k : ℝ) * (2 * Real.log 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hdav_le hk0) hlog_le
              hlog_pos.le (by positivity)
        _ = (0.36 : ℝ) * (k : ℝ) := by field_simp [hlog2_pos.ne']; ring
        _ ≤ (2 * k : ℝ) := by linarith
        _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
    · have hkn : 8 * k < n := not_le.mp hn8
      have hpack := packing_dim_lower_bound G hδ1 hk hkn hG complexVecToRealLp
        norm_sq_complexVecToRealLp
        (fun y₁ y₂ ↦ by
          have hsub : complexVecToRealLp y₁ - complexVecToRealLp y₂ =
              complexVecToRealLp (y₁ - y₂) := by
            ext q
            by_cases hq : q.2 = 0 <;> simp [complexVecToRealLp, hq]
          rw [dist_eq_norm, hsub, norm_sq_complexVecToRealLp])
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hpack
      set L1 := Real.log (Real.sqrt ((1 + δ) / (1 - δ)) + 1)
      have hhalf_eq : ((7 : ℝ) / 36) / L1 * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) =
          (1 / 2 : ℝ) * (((7 : ℝ) / 18) / L1 * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ))) := by
        ring
      have hpack_half : ((7 : ℝ) / 36) / L1 * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) ≤
          (m : ℝ) := by
        rw [hhalf_eq]
        linarith
      refine le_trans ?_ hpack_half
      rw [davenportConst_def]
      have hL1_pos : 0 < L1 := by
        have h1 : 1 ≤ (1 + δ) / (1 - δ) := (one_le_div (sub_pos.mpr hδ1)).mpr (by linarith)
        have hsqrt : 1 ≤ Real.sqrt ((1 + δ) / (1 - δ)) := Real.one_le_sqrt.mpr h1
        exact Real.log_pos (by linarith)
      have hL2_pos : 0 < Real.log ((n : ℝ) / (2 * k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : 2 * k < n)))
      have hcoef : (0.18 : ℝ) / L1 ≤ ((7 : ℝ) / 36) / L1 :=
        div_le_div_of_nonneg_right (by norm_num) hL1_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hk0) hL2_pos.le

/-- Davenport's volumetric measurement lower bound over `ℂ` (`2 * k` form): any complex `m × n`
matrix `G` satisfying `G.HasRIPWith (2 * k) δ` with `δ < 1` satisfies
`davenportConst δ * k * Real.log (Fintype.card n / (2 * k)) ≤ Fintype.card m`. -/
theorem davenport_twoMul_rip_lower_bound_complex {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {δ : ℝ} {G : Matrix m n ℂ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    davenportConst δ * (k : ℝ) * Real.log ((Fintype.card n : ℝ) / (2 * k : ℝ)) ≤
      (Fintype.card m : ℝ) :=
  davenport_twoMul_rip_lower_bound_complex_fin hδ1
    ((hasRIPWith_reindex (Fintype.equivFin m) (Fintype.equivFin n) G (2 * k) δ).mpr hG)

private lemma davenport_rip_lower_bound_complex_fin {m n k : ℕ} {δ : ℝ}
    {G : Matrix (Fin m) (Fin n) ℂ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    (1 / 2 : ℝ) * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos_nat
  · simp
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : 0 ≤ δ := (hasRIPWith_iff.mp hG).1
  have hc_pos : 0 < davenportConst δ := davenportConst_pos hδ0 hδ1
  by_cases hn_le : n ≤ k
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nat_div_nonpos hn_le)).trans
      (Nat.cast_nonneg m)
  · by_cases hn4 : n ≤ 4 * k
    · have hm_ge : k ≤ m := by
        have hmin := min_le_card_of_hasRIPWith hδ1 hG
        simp only [Fintype.card_fin] at hmin
        omega
      have hlog_le := log_nat_div_le_two_log_two (by omega : 0 < n) hkpos_nat hn4
      have hlog_pos : 0 < Real.log ((n : ℝ) / (k : ℝ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by exact_mod_cast (by omega : k < n)))
      have hdav_le := davenportConst_le_div_log_two hδ0 hδ1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc (1 / 2 : ℝ) * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          ≤ (1 / 2 : ℝ) * ((0.18 : ℝ) / Real.log 2) * (k : ℝ) * (2 * Real.log 2) :=
            mul_le_mul (by nlinarith) hlog_le hlog_pos.le (by positivity)
        _ = (0.18 : ℝ) * (k : ℝ) := by field_simp [hlog2_pos.ne']
        _ ≤ (k : ℝ) := by linarith
        _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
    · have hlog_le := log_nat_div_le_two_log_div_twoMul (n := n) hkpos_nat (by omega)
      calc (1 / 2 : ℝ) * davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))
          ≤ (1 / 2 : ℝ) * davenportConst δ * (k : ℝ) *
              (2 * Real.log ((n : ℝ) / (2 * k : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * k : ℝ)) := by ring
        _ ≤ (m : ℝ) := davenport_twoMul_rip_lower_bound_complex_fin hδ1 hG

/-- Davenport's volumetric measurement lower bound over `ℂ` (`n / k` form): any complex `m × n`
matrix `G` satisfying `G.HasRIPWith (2 * k) δ` with `δ < 1` satisfies
`(1 / 2) * davenportConst δ * k * Real.log (Fintype.card n / k) ≤ Fintype.card m`. -/
theorem davenport_rip_lower_bound_complex {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {δ : ℝ} {G : Matrix m n ℂ} (hδ1 : δ < 1) (hG : G.HasRIPWith (2 * k) δ) :
    (1 / 2 : ℝ) * davenportConst δ * (k : ℝ) * Real.log ((Fintype.card n : ℝ) / (k : ℝ)) ≤
      (Fintype.card m : ℝ) :=
  davenport_rip_lower_bound_complex_fin hδ1
    ((hasRIPWith_reindex (Fintype.equivFin m) (Fintype.equivFin n) G (2 * k) δ).mpr hG)

end SignedPacking

/-! ### 4. Sharpness of the Doubled Sparsity Order `2 * k` -/

/-- Necessity of doubling the sparsity order in Davenport's lower bound: there exists an explicit
`1 × 1000` real matrix `G` satisfying `G.IsSymmetricRIP 1`, `G.ripConst 1 = 1 / 2`, and
`G.HasRIPWith 1 (1 / 2)` while violating
`(1 : ℝ) ≥ davenportConst (1 / 2) * 1 * Real.log 1000`. -/
theorem exists_isSymmetricRIP_one_lt_davenport :
    ∃ G : Matrix (Fin 1) (Fin 1000) ℝ,
      G.IsSymmetricRIP 1 ∧ G.ripConst 1 = 1 / 2 ∧ G.HasRIPWith 1 (1 / 2) ∧
        (1 : ℝ) < davenportConst (1 / 2) * 1 * Real.log ((1000 : ℝ) / 1) := by
  let G : Matrix (Fin 1) (Fin 1000) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 1000) ↦
      if j.val = 0 then Real.sqrt (3 / 2)
      else if j.val = 1 then Real.sqrt (1 / 2)
      else 1
  let eVec : Fin 1000 → (Fin 1000 → ℝ) := fun j₀ ↦ Pi.single j₀ (1 : ℝ)
  have hsingle_supp : ∀ j₀ : Fin 1000, (Function.support (eVec j₀)).ncard ≤ 1 := by
    intro j₀
    have hsub : Function.support (eVec j₀) ⊆ ({j₀} : Set (Fin 1000)) := by
      intro j hj
      by_contra hj0
      exact hj (Pi.single_eq_of_ne hj0 1)
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton j₀)).trans (by simp)
  have hsingle_norm : ∀ j₀ : Fin 1000, ∑ j : Fin 1000, ‖eVec j₀ j‖ ^ 2 = 1 := by
    intro j₀
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [eVec, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [eVec]
  have hsingle_mul : ∀ j₀ : Fin 1000, ∑ i : Fin 1, ‖(G *ᵥ eVec j₀) i‖ ^ 2 = (G 0 j₀) ^ 2 := by
    intro j₀
    rw [Fin.sum_univ_one]
    have hmv : (G *ᵥ eVec j₀) 0 = G 0 j₀ := by
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [eVec, Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [eVec]
    rw [hmv, Real.norm_eq_abs, sq_abs]
  have hentry_sq : ∀ j : Fin 1000, 1 / 2 ≤ (G 0 j) ^ 2 ∧ (G 0 j) ^ 2 ≤ 3 / 2 := by
    intro j
    dsimp [G]
    split_ifs
    · rw [Real.sq_sqrt (by norm_num)]; constructor <;> norm_num
    · rw [Real.sq_sqrt (by norm_num)]; constructor <;> norm_num
    · constructor <;> norm_num
  have hrip : G.HasRIPWith 1 (1 / 2) := by
    rw [hasRIPWith_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨j₀, hj₀_raw⟩ := Function.ne_iff.mp hx0
      have hj₀ : x j₀ ≠ 0 := by simpa using hj₀_raw
      have hother : ∀ j : Fin 1000, j ≠ j₀ → x j = 0 := by
        intro j hj
        by_contra hxj
        let P : Finset (Fin 1000) := {j₀, j}
        have hsub : (P : Set (Fin 1000)) ⊆ Function.support x := by
          intro u hu
          have hu' : u = j₀ ∨ u = j := by simpa [P] using hu
          rcases hu' with rfl | rfl
          · exact hj₀
          · exact hxj
        have hcard : P.card ≤ 1 := by
          calc P.card = (P : Set (Fin 1000)).ncard := (Set.ncard_coe_finset P).symm
            _ ≤ (Function.support x).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ 1 := hx
        have hp : P.card = 2 := Finset.card_pair hj.symm
        omega
      have hnx : ∑ j : Fin 1000, ‖x j‖ ^ 2 = ‖x j₀‖ ^ 2 :=
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hother j hj])
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
      have hnGx : ∑ i : Fin 1, ‖(G *ᵥ x) i‖ ^ 2 = (G 0 j₀) ^ 2 * ‖x j₀‖ ^ 2 := by
        rw [Fin.sum_univ_one]
        have hmv : (G *ᵥ x) 0 = G 0 j₀ * x j₀ := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hother j hj])
            (fun h ↦ absurd (Finset.mem_univ j₀) h)
        rw [hmv, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hnx, hnGx]
      obtain ⟨hlo, hhi⟩ := hentry_sq j₀
      have hx2 : 0 ≤ ‖x j₀‖ ^ 2 := sq_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
  let j0 : Fin 1000 := ⟨0, by decide⟩
  let j1 : Fin 1000 := ⟨1, by decide⟩
  have hG0 : (G 0 j0) ^ 2 = 3 / 2 := by
    have hG0_val : G 0 j0 = Real.sqrt (3 / 2) := rfl
    rw [hG0_val, Real.sq_sqrt (by norm_num)]
  have hG1 : (G 0 j1) ^ 2 = 1 / 2 := by
    dsimp [G, j1]; norm_num
  have hrc : G.ripConst 1 = 1 / 2 := by
    refine le_antisymm (ripConst_le_of_hasRIPWith hrip) ?_
    have hhi := ((hasRIPWith_iff.mp (hasRIPWith_ripConst ⟨1 / 2, hrip⟩)).2
      (eVec j0) (hsingle_supp j0)).2
    rw [hsingle_norm j0, hsingle_mul j0, hG0, mul_one] at hhi
    linarith
  have hsym : G.IsSymmetricRIP 1 := by
    rw [isSymmetricRIP_iff]
    refine ⟨hasRIP_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hrip⟩, ?_, ?_⟩
    · intro c hc
      have h1 := hc (eVec j1) (hsingle_supp j1)
      rw [hsingle_norm j1, hsingle_mul j1, hG1, mul_one] at h1
      rw [hrc]
      linarith
    · intro C hC
      have h0 := hC (eVec j0) (hsingle_supp j0)
      rw [hsingle_norm j0, hsingle_mul j0, hG0, mul_one] at h0
      rw [hrc]
      linarith
  have hdav_gt : (1 : ℝ) < davenportConst (1 / 2) * 1 * Real.log ((1000 : ℝ) / 1) := by
    rw [davenportConst_def]
    have hdiv : (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) = 3 := by norm_num
    rw [hdiv, div_one, mul_one]
    have hsqrt3_ge : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpow_lt : (Real.sqrt 3 + 1) ^ 6 < (1000 : ℝ) := by
      calc (Real.sqrt 3 + 1) ^ 6 < ((11 : ℝ) / 4) ^ 6 :=
            pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
        _ < 1000 := by norm_num
    have hlog_lt : 6 * Real.log (Real.sqrt 3 + 1) < Real.log 1000 := by
      have h := Real.log_lt_log (by positivity) hpow_lt
      simpa [Real.log_pow] using h
    have hlog_pos : 0 < Real.log (Real.sqrt 3 + 1) := Real.log_pos (by linarith)
    rw [div_mul_eq_mul_div, one_lt_div hlog_pos]
    linarith
  exact ⟨G, hsym, hrc, hrip, hdav_gt⟩

end Matrix

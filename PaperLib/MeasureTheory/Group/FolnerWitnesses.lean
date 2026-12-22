module

public import PaperLib.MeasureTheory.Group.FoelnerVanHove

import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Count.Topology

/-!
# Canonical Følner, van Hove, and Tempered Sequence Witnesses

Explicit positive and negative witnesses for compact left/two-sided Følner sequences, van Hove
sequences, and tempered sequences on `Multiplicative ℤ` and `Multiplicative ℝ`.

## Main declarations

- `MeasureTheory.symmIntervalMultInt` (`_def`, `mem_symmIntervalMultInt_iff`),
  `MeasureTheory.isTwoSidedFolnerSeq_symmIntervalMultInt`,
  `MeasureTheory.isVanHoveSeq_symmIntervalMultInt`,
  `MeasureTheory.isTemperedSeq_symmIntervalMultInt`: symmetric integer intervals `{-n, …, n}` in
  `Multiplicative ℤ` as a two-sided compact Følner, van Hove, and tempered sequence for counting
  measure.
- `MeasureTheory.multiplicativeRealVolume` (`_def`),
  `MeasureTheory.symmIntervalMultReal` (`_def`, `mem_symmIntervalMultReal_iff`),
  `MeasureTheory.isTwoSidedFolnerSeq_symmIntervalMultReal`,
  `MeasureTheory.isVanHoveSeq_symmIntervalMultReal`,
  `MeasureTheory.isTemperedSeq_symmIntervalMultReal`: symmetric real intervals `[-(n + 1), n + 1]`
  in `Multiplicative ℝ` as a two-sided compact Følner, van Hove, and tempered sequence for
  Lebesgue measure.
- `MeasureTheory.not_isCompactLeftFolnerSeq_singleton_multInt`: negative witness showing that the
  constant singleton sequence `{1}` in `Multiplicative ℤ` fails the compact left Følner property.

## References

* Trevor Camper, Mishko Mitkovski, *A Semi-Classical Szegő-type Limit Theorem for Toeplitz
  Operators*, arXiv:2411.19298 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal Pointwise Topology symmDiff
open Filter MeasureTheory Set

namespace MeasureTheory

section Witnesses

/-- Symmetric integer interval `{-n, …, n}` viewed inside `Multiplicative ℤ`. -/
def symmIntervalMultInt (n : ℕ) : Set (Multiplicative ℤ) :=
  {x | -(n : ℤ) ≤ x.toAdd ∧ x.toAdd ≤ n}

/-- Definitional characterization of `MeasureTheory.symmIntervalMultInt`. -/
theorem symmIntervalMultInt_def (n : ℕ) :
    symmIntervalMultInt n = {x : Multiplicative ℤ | -(n : ℤ) ≤ x.toAdd ∧ x.toAdd ≤ n} := rfl

/-- Membership characterization for `MeasureTheory.symmIntervalMultInt`. -/
@[simp, grind =]
theorem mem_symmIntervalMultInt_iff (n : ℕ) (x : Multiplicative ℤ) :
    x ∈ symmIntervalMultInt n ↔ -(n : ℤ) ≤ x.toAdd ∧ x.toAdd ≤ n := Iff.rfl

private lemma symmIntervalMultInt_eq_finset (n : ℕ) :
    symmIntervalMultInt n =
      ((Finset.Icc (-(n : ℤ)) (n : ℤ)).map Multiplicative.ofAdd.toEmbedding :
        Set (Multiplicative ℤ)) := by
  ext x
  simp only [mem_symmIntervalMultInt_iff, Finset.mem_coe, Finset.mem_map,
    Finset.mem_Icc, Equiv.toEmbedding_apply]
  exact ⟨fun h ↦ ⟨x.toAdd, h, rfl⟩, fun ⟨m, hm, hmx⟩ ↦ by subst hmx; exact hm⟩

private lemma count_symmIntervalMultInt (n : ℕ) :
    (Measure.count : Measure (Multiplicative ℤ)) (symmIntervalMultInt n) = 2 * n + 1 := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  rw [symmIntervalMultInt_eq_finset, Measure.count_apply_finset, Finset.card_map, Int.card_Icc]
  have hcast : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [hcast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- The symmetric integer intervals `{-n, …, n}` form a two-sided compact Følner sequence in
`Multiplicative ℤ` for counting measure. -/
theorem isTwoSidedFolnerSeq_symmIntervalMultInt :
    IsTwoSidedFolnerSeq (Measure.count : Measure (Multiplicative ℤ)) symmIntervalMultInt := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  have hcomp : ∀ n, IsCompact (symmIntervalMultInt n) := fun n ↦ by
    rw [symmIntervalMultInt_eq_finset]; exact (Finset.finite_toSet _).isCompact
  have hpos : ∀ n, 0 < (Measure.count : Measure (Multiplicative ℤ)) (symmIntervalMultInt n) :=
    fun n ↦ by rw [count_symmIntervalMultInt n]; positivity
  have hleft : IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative ℤ))
      symmIntervalMultInt := by
    refine ⟨hcomp, hpos, fun K hKc hKne ↦ ?_⟩
    have hKfin : K.Finite := hKc.finite_of_discrete
    obtain ⟨k₀, hk₀⟩ := hKne
    let M : ℕ := hKfin.toFinset.sup fun k ↦ k.toAdd.natAbs
    have hM : ∀ k ∈ K, k.toAdd.natAbs ≤ M := fun k hk ↦
      Finset.le_sup (f := fun x : Multiplicative ℤ ↦ x.toAdd.natAbs) (hKfin.mem_toFinset.mpr hk)
    have hlim : Tendsto (fun n : ℕ ↦ (4 * (M : ℝ) : ℝ) / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      exact tendsto_const_nhds.div_atTop hden
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop M] with n hn
    let B : Finset (Multiplicative ℤ) :=
      ((Finset.Icc (-(n : ℤ) - M) (n + M)) \ (Finset.Icc (-(n : ℤ) + M) (n - M))).map
        Multiplicative.ofAdd.toEmbedding
    have hsub : symmDiff (K * symmIntervalMultInt n) (symmIntervalMultInt n) ⊆ (B : Set _) := by
      intro x hx
      have h_le : -(n : ℤ) - M ≤ x.toAdd ∧ x.toAdd ≤ n + M := by
        rcases hx with ⟨⟨k, hkK, y, hy, rfl⟩, _⟩ | ⟨hxF, _⟩
        · have hkM : |k.toAdd| ≤ (M : ℤ) :=
            Int.natCast_natAbs k.toAdd ▸ Int.ofNat_le.mpr (hM k hkK)
          have h12 := abs_le.mp hkM
          rw [mem_symmIntervalMultInt_iff] at hy
          rw [toAdd_mul]
          omega
        · rw [mem_symmIntervalMultInt_iff] at hxF; omega
      have h_not : ¬ (-(n : ℤ) + M ≤ x.toAdd ∧ x.toAdd ≤ n - M) := by
        rintro ⟨h1, h2⟩
        have hxF : x ∈ symmIntervalMultInt n :=
          (mem_symmIntervalMultInt_iff n x).mpr ⟨by omega, by omega⟩
        have hxKF : x ∈ K * symmIntervalMultInt n := by
          refine Set.mem_mul.mpr ⟨k₀, hk₀, k₀⁻¹ * x, ?_, by simp⟩
          have hkM : |k₀.toAdd| ≤ (M : ℤ) :=
            Int.natCast_natAbs k₀.toAdd ▸ Int.ofNat_le.mpr (hM k₀ hk₀)
          have h12 := abs_le.mp hkM
          rw [mem_symmIntervalMultInt_iff, toAdd_mul, toAdd_inv]
          omega
        rcases hx with ⟨_, hno⟩ | ⟨_, hno⟩
        · exact hno hxF
        · exact hno hxKF
      simp only [B, Finset.coe_map, mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc,
        Equiv.toEmbedding_apply]
      exact ⟨x.toAdd, ⟨h_le, h_not⟩, rfl⟩
    have hcard_B : B.card ≤ 4 * M := by
      have hsub_fin : (Finset.Icc (-(n : ℤ) - M) (n + M)) \ (Finset.Icc (-(n : ℤ) + M) (n - M)) ⊆
          Finset.Icc (-(n : ℤ) - M) (-(n : ℤ) + M - 1) ∪ Finset.Icc ((n : ℤ) - M + 1) (n + M) := by
        intro z hz
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union] at hz ⊢
        omega
      rw [Finset.card_map]
      refine (Finset.card_le_card hsub_fin).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Int.card_Icc, Int.card_Icc]
      omega
    have hmeas_le : (Measure.count (symmDiff (K * symmIntervalMultInt n)
        (symmIntervalMultInt n))).toReal ≤ 4 * (M : ℝ) := by
      have h1 := ENNReal.toReal_mono (by simp [B])
        ((measure_mono hsub).trans_eq (Measure.count_apply_finset B))
      rw [ENNReal.toReal_natCast] at h1
      exact h1.trans (by exact_mod_cast hcard_B)
    have hden : (Measure.count (symmIntervalMultInt n)).toReal = 2 * (n : ℝ) + 1 := by
      rw [count_symmIntervalMultInt n]
      norm_cast
    rw [hden]
    exact div_le_div_of_nonneg_right hmeas_le (by positivity)
  refine ⟨hleft, hcomp, hpos, fun K hKc hKne ↦ ?_⟩
  refine (hleft.tendsto_symmDiff_div hKc hKne).congr fun n ↦ ?_
  rw [mul_comm (symmIntervalMultInt n) K]

/-- The symmetric integer intervals `{-n, …, n}` form a van Hove sequence in `Multiplicative ℤ`
for counting measure. -/
theorem isVanHoveSeq_symmIntervalMultInt :
    IsVanHoveSeq (Measure.count : Measure (Multiplicative ℤ)) symmIntervalMultInt := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  exact isTwoSidedFolnerSeq_symmIntervalMultInt.toLeft.isVanHoveSeq_of_discreteTopology

/-- The symmetric integer intervals `{-n, …, n}` are tempered in `Multiplicative ℤ` for counting
measure (with constant `4`). -/
theorem isTemperedSeq_symmIntervalMultInt :
    IsTemperedSeq (Measure.count : Measure (Multiplicative ℤ)) symmIntervalMultInt := by
  refine ⟨4, by norm_num, fun n ↦ ?_⟩
  have hsub : (⋃ k < n, (symmIntervalMultInt k)⁻¹ * symmIntervalMultInt n) ⊆
      symmIntervalMultInt (2 * n) := by
    intro x hx
    obtain ⟨k, hkn, a, ha, b, hb, rfl⟩ := mem_iUnion₂.mp hx
    rw [Set.mem_inv, mem_symmIntervalMultInt_iff, toAdd_inv] at ha
    rw [mem_symmIntervalMultInt_iff] at hb ⊢
    rw [toAdd_mul]
    omega
  refine (measure_mono hsub).trans ?_
  rw [count_symmIntervalMultInt (2 * n), count_symmIntervalMultInt n]
  norm_cast
  omega

/-- Symmetric real interval `[-(n + 1), n + 1]` viewed inside `Multiplicative ℝ`. -/
def symmIntervalMultReal (n : ℕ) : Set (Multiplicative ℝ) :=
  {x | -((n : ℝ) + 1) ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1}

/-- Definitional characterization of `MeasureTheory.symmIntervalMultReal`. -/
theorem symmIntervalMultReal_def (n : ℕ) :
    symmIntervalMultReal n =
      {x : Multiplicative ℝ | -((n : ℝ) + 1) ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1} := rfl

/-- Membership characterization for `MeasureTheory.symmIntervalMultReal`. -/
@[simp, grind =]
theorem mem_symmIntervalMultReal_iff (n : ℕ) (x : Multiplicative ℝ) :
    x ∈ symmIntervalMultReal n ↔ -((n : ℝ) + 1) ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1 := Iff.rfl

/-- Lebesgue measure viewed on `Multiplicative ℝ`. -/
noncomputable def multiplicativeRealVolume : Measure (Multiplicative ℝ) :=
  (volume : Measure ℝ)

/-- Definitional characterization of `MeasureTheory.multiplicativeRealVolume`. -/
theorem multiplicativeRealVolume_def :
    multiplicativeRealVolume = (volume : Measure ℝ) := rfl

private lemma volume_symmIntervalMultReal (n : ℕ) :
    multiplicativeRealVolume (symmIntervalMultReal n) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
  change (volume : Measure ℝ) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = _
  rw [Real.volume_Icc]
  congr 1; ring

/-- The symmetric real intervals `[-(n + 1), n + 1]` form a two-sided compact Følner sequence in
`Multiplicative ℝ` for Lebesgue measure. -/
theorem isTwoSidedFolnerSeq_symmIntervalMultReal :
    IsTwoSidedFolnerSeq multiplicativeRealVolume symmIntervalMultReal := by
  have hcomp : ∀ n, IsCompact (symmIntervalMultReal n) := fun n ↦
    isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)
  have hpos : ∀ n, 0 < multiplicativeRealVolume (symmIntervalMultReal n) := fun n ↦ by
    rw [volume_symmIntervalMultReal n]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hleft : IsCompactLeftFolnerSeq multiplicativeRealVolume symmIntervalMultReal := by
    refine ⟨hcomp, hpos, fun K hKc hKne ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := hKne
    have hK_bd : Bornology.IsBounded (Multiplicative.toAdd '' K) :=
      (hKc.image continuous_id).isBounded
    obtain ⟨M0, hM0⟩ := isBounded_iff_forall_norm_le.mp hK_bd
    let M : ℝ := max M0 0
    have hM0_nn : 0 ≤ M := le_max_right _ _
    have hM : ∀ k ∈ K, |k.toAdd| ≤ M := fun k hk ↦
      (Real.norm_eq_abs k.toAdd ▸ hM0 k.toAdd ⟨k, hk, rfl⟩).trans (le_max_left _ _)
    have hlim : Tendsto (fun n : ℕ ↦ (4 * M) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
      exact tendsto_const_nhds.div_atTop hden
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop ⌈M⌉₊] with n hn
    have hMn : M ≤ (n : ℝ) + 1 := by
      have : M ≤ ⌈M⌉₊ := Nat.le_ceil M
      have : (⌈M⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    let I₁ : Set (Multiplicative ℝ) :=
      {x | -((n : ℝ) + 1) - M ≤ x.toAdd ∧ x.toAdd ≤ -((n : ℝ) + 1) + M}
    let I₂ : Set (Multiplicative ℝ) :=
      {x | (n : ℝ) + 1 - M ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1 + M}
    have hsub : symmDiff (K * symmIntervalMultReal n) (symmIntervalMultReal n) ⊆ I₁ ∪ I₂ := by
      intro x hx
      have h_le : -((n : ℝ) + 1) - M ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1 + M := by
        rcases hx with ⟨⟨k, hkK, y, hy, rfl⟩, _⟩ | ⟨hxF, _⟩
        · have hkM : -M ≤ k.toAdd ∧ k.toAdd ≤ M := abs_le.mp (hM k hkK)
          rw [mem_symmIntervalMultReal_iff] at hy
          rw [toAdd_mul]
          exact ⟨by linarith, by linarith⟩
        · rw [mem_symmIntervalMultReal_iff] at hxF
          exact ⟨by linarith, by linarith⟩
      have h_not : ¬ (-((n : ℝ) + 1) + M ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 1 - M) := by
        rintro ⟨h1, h2⟩
        have hxF : x ∈ symmIntervalMultReal n :=
          (mem_symmIntervalMultReal_iff n x).mpr ⟨by linarith, by linarith⟩
        have hxKF : x ∈ K * symmIntervalMultReal n := by
          refine Set.mem_mul.mpr ⟨k₀, hk₀, k₀⁻¹ * x, ?_, by simp⟩
          have hkM : -M ≤ k₀.toAdd ∧ k₀.toAdd ≤ M := abs_le.mp (hM k₀ hk₀)
          rw [mem_symmIntervalMultReal_iff, toAdd_mul, toAdd_inv]
          exact ⟨by linarith, by linarith⟩
        rcases hx with ⟨_, hno⟩ | ⟨_, hno⟩
        · exact hno hxF
        · exact hno hxKF
      by_cases hleft_edge : x.toAdd ≤ -((n : ℝ) + 1) + M
      · exact Or.inl ⟨h_le.1, hleft_edge⟩
      · have hge : (n : ℝ) + 1 - M ≤ x.toAdd := by
          by_contra! hlt
          exact h_not ⟨by linarith, hlt.le⟩
        exact Or.inr ⟨hge, h_le.2⟩
    have hvol_I₁ : multiplicativeRealVolume I₁ = ENNReal.ofReal (2 * M) := by
      change (volume : Measure ℝ) (Icc (-((n : ℝ) + 1) - M) (-((n : ℝ) + 1) + M)) = _
      rw [Real.volume_Icc]; congr 1; ring
    have hvol_I₂ : multiplicativeRealVolume I₂ = ENNReal.ofReal (2 * M) := by
      change (volume : Measure ℝ) (Icc ((n : ℝ) + 1 - M) ((n : ℝ) + 1 + M)) = _
      rw [Real.volume_Icc]; congr 1; ring
    have hmeas_le : (multiplicativeRealVolume
        (symmDiff (K * symmIntervalMultReal n) (symmIntervalMultReal n))).toReal ≤ 4 * M := by
      have h1 : multiplicativeRealVolume
          (symmDiff (K * symmIntervalMultReal n) (symmIntervalMultReal n)) ≤
            ENNReal.ofReal (4 * M) := by
        calc multiplicativeRealVolume
              (symmDiff (K * symmIntervalMultReal n) (symmIntervalMultReal n))
            ≤ multiplicativeRealVolume (I₁ ∪ I₂) := measure_mono hsub
          _ ≤ multiplicativeRealVolume I₁ + multiplicativeRealVolume I₂ := measure_union_le _ _
          _ = ENNReal.ofReal (2 * M) + ENNReal.ofReal (2 * M) := by rw [hvol_I₁, hvol_I₂]
          _ = ENNReal.ofReal (4 * M) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hden : (multiplicativeRealVolume (symmIntervalMultReal n)).toReal =
        2 * ((n : ℝ) + 1) := by
      rw [volume_symmIntervalMultReal n, ENNReal.toReal_ofReal (by positivity)]
    rw [hden]
    exact div_le_div_of_nonneg_right hmeas_le (by positivity)
  refine ⟨hleft, hcomp, hpos, fun K hKc hKne ↦ ?_⟩
  refine (hleft.tendsto_symmDiff_div hKc hKne).congr fun n ↦ ?_
  rw [mul_comm (symmIntervalMultReal n) K]

/-- The symmetric real intervals `[-(n + 1), n + 1]` form a van Hove sequence in
`Multiplicative ℝ` for Lebesgue measure. -/
theorem isVanHoveSeq_symmIntervalMultReal :
    IsVanHoveSeq multiplicativeRealVolume symmIntervalMultReal := by
  let _ : IsFiniteMeasureOnCompacts multiplicativeRealVolume :=
    TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure ℝ)
  let _ : Measure.IsMulLeftInvariant multiplicativeRealVolume :=
    TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure ℝ)
  rw [isVanHoveSeq_iff_isCompactLeftFolnerSeq_and_exists_nhds]
  let U : Set (Multiplicative ℝ) := {x | (-1 : ℝ) < x.toAdd ∧ x.toAdd < 1}
  have hU_open : IsOpen U := isOpen_Ioo (α := ℝ)
  refine ⟨isTwoSidedFolnerSeq_symmIntervalMultReal.toLeft, U, hU_open,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (4 / (2 * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 4 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
      exact tendsto_const_nhds.div_atTop hden
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  let I₁ : Set (Multiplicative ℝ) := {x | -((n : ℝ) + 2) ≤ x.toAdd ∧ x.toAdd ≤ -(n : ℝ)}
  let I₂ : Set (Multiplicative ℝ) := {x | (n : ℝ) ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 2}
  have hsub : folnerBoundary U (symmIntervalMultReal n) ⊆ I₁ ∪ I₂ := by
    intro x ⟨hxU, hxnotint⟩
    have hx_bd : -((n : ℝ) + 2) ≤ x.toAdd ∧ x.toAdd ≤ (n : ℝ) + 2 := by
      obtain ⟨u, huU, y, hy, rfl⟩ := Set.mem_mul.mp hxU
      have hu' : -1 < u.toAdd ∧ u.toAdd < 1 := huU
      rw [mem_symmIntervalMultReal_iff] at hy
      rw [toAdd_mul]
      exact ⟨by linarith, by linarith⟩
    have hx_not_mid : ¬ (-(n : ℝ) < x.toAdd ∧ x.toAdd < n) := by
      intro hx_mid
      apply hxnotint
      have hsub_int : {y : Multiplicative ℝ | -(n : ℝ) < y.toAdd ∧ y.toAdd < n} ⊆
          ⋂ g ∈ U, (g * ·) '' symmIntervalMultReal n := fun y hy ↦ by
        refine mem_iInter₂.mpr fun g hg ↦ ⟨g⁻¹ * y, ?_, by simp⟩
        have hg' : -1 < g.toAdd ∧ g.toAdd < 1 := hg
        have hy' : -(n : ℝ) < y.toAdd ∧ y.toAdd < n := hy
        rw [mem_symmIntervalMultReal_iff, toAdd_mul, toAdd_inv]
        exact ⟨by linarith, by linarith⟩
      exact (interior_maximal hsub_int (isOpen_Ioo (α := ℝ))) hx_mid
    by_cases hle : x.toAdd ≤ -(n : ℝ)
    · exact Or.inl ⟨hx_bd.1, hle⟩
    · exact Or.inr ⟨by by_contra hlt; exact hx_not_mid ⟨by linarith, by linarith⟩, hx_bd.2⟩
  have hvol_I₁ : multiplicativeRealVolume I₁ = ENNReal.ofReal 2 := by
    change (volume : Measure ℝ) (Icc (-((n : ℝ) + 2)) (-(n : ℝ))) = _
    rw [Real.volume_Icc]; congr 1; ring
  have hvol_I₂ : multiplicativeRealVolume I₂ = ENNReal.ofReal 2 := by
    change (volume : Measure ℝ) (Icc (n : ℝ) ((n : ℝ) + 2)) = _
    rw [Real.volume_Icc]; congr 1; ring
  have hnum :
      multiplicativeRealVolume (folnerBoundary U (symmIntervalMultReal n)) ≤ ENNReal.ofReal 4 := by
    calc multiplicativeRealVolume (folnerBoundary U (symmIntervalMultReal n))
        ≤ multiplicativeRealVolume (I₁ ∪ I₂) := measure_mono hsub
      _ ≤ multiplicativeRealVolume I₁ + multiplicativeRealVolume I₂ := measure_union_le _ _
      _ = ENNReal.ofReal 2 + ENNReal.ofReal 2 := by rw [hvol_I₁, hvol_I₂]
      _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [volume_symmIntervalMultReal n]
  refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]

/-- The symmetric real intervals `[-(n + 1), n + 1]` are tempered in `Multiplicative ℝ` for
Lebesgue measure (with constant `2`). -/
theorem isTemperedSeq_symmIntervalMultReal :
    IsTemperedSeq multiplicativeRealVolume symmIntervalMultReal := by
  refine ⟨2, two_pos, fun n ↦ ?_⟩
  have hsub : (⋃ k < n, (symmIntervalMultReal k)⁻¹ * symmIntervalMultReal n) ⊆
      symmIntervalMultReal (2 * n + 1) := by
    intro x hx
    obtain ⟨k, hkn, a, ha, b, hb, rfl⟩ := mem_iUnion₂.mp hx
    rw [Set.mem_inv, mem_symmIntervalMultReal_iff, toAdd_inv] at ha
    rw [mem_symmIntervalMultReal_iff] at hb ⊢
    rw [toAdd_mul]
    have hknR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    push_cast
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ?_
  rw [volume_symmIntervalMultReal (2 * n + 1), volume_symmIntervalMultReal n]
  have h2 : ((2 : NNReal) : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  push_cast; linarith

/-- Negative witness for `IsCompactLeftFolnerSeq`: the constant singleton sequence `{1}` on
`Multiplicative ℤ` is not a compact left Følner sequence for counting measure. -/
theorem not_isCompactLeftFolnerSeq_singleton_multInt :
    ¬ IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative ℤ))
        (fun _ : ℕ ↦ ({(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ))) := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  intro hF
  let K : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hlim := hF.tendsto_symmDiff_div isCompact_singleton (singleton_nonempty _) (K := K)
  have hconst : ∀ n : ℕ,
      ((Measure.count : Measure (Multiplicative ℤ))
        (symmDiff (K * {(1 : Multiplicative ℤ)}) {(1 : Multiplicative ℤ)})).toReal /
        ((Measure.count : Measure (Multiplicative ℤ)) {(1 : Multiplicative ℤ)}).toReal = 2 := by
    intro n
    have hne : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : Multiplicative ℤ) := by
      intro h; exact absurd (congrArg Multiplicative.toAdd h) one_ne_zero
    have heq : symmDiff (K * {(1 : Multiplicative ℤ)}) {(1 : Multiplicative ℤ)} =
        ({Multiplicative.ofAdd (1 : ℤ)} ∪ {(1 : Multiplicative ℤ)} : Set (Multiplicative ℤ)) := by
      ext x
      by_cases hx1 : x = Multiplicative.ofAdd (1 : ℤ) <;>
        by_cases hx2 : x = (1 : Multiplicative ℤ) <;>
        simp [K, Set.mem_symmDiff, hx1, hx2, hne, hne.symm]
    rw [heq, measure_union (Set.disjoint_singleton.mpr hne) (MeasurableSet.singleton _),
      Measure.count_singleton, Measure.count_singleton]
    norm_num
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ))) (hlim.congr hconst)]

end Witnesses

end MeasureTheory

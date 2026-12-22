module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FiniteFactorEntropy
public import PaperLib.Dynamics.HyperbolicMarkovCoding.ProductEntropyApprox

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Abramov Entropy Formula for Special Semiflows

This module proves:
1. **Circle-rotation skew-product entropy invariance** (`Dynamics.kolmogorovSinaiEntropy_rotSkew`):
   `kolmogorovSinaiEntropy (rotSkew T α) (ν.prod unitIcoMeasure) = kolmogorovSinaiEntropy T ν`.
2. **Bounded positive-roof special semiflow Abramov formula**
   (`Dynamics.kolmogorovSinaiEntropy_specialSemiflow_one`):
   `kolmogorovSinaiEntropy (specialSemiflow T roof 1) (suspensionMeasure ν roof) =
     kolmogorovSinaiEntropy T ν / ENNReal.ofReal (∫ x, roof x ∂ν)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Entropy Invariance for Circle-Rotation Skew Products -/

section RotSkewEntropy

private lemma dynamicalRefinement_iterate_mul_abr {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) (m n : ℕ) :
    (P.dynamicalRefinement T m).dynamicalRefinement (T^[m]) n =
      P.dynamicalRefinement T (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, P.dynamicalRefinement_add T (n * m) m, Finpartition.dynamicalRefinement_add,
      Finpartition.dynamicalRefinement_one, ih]
    congr 1
    rw [← Function.iterate_mul, Nat.mul_comm]

private lemma mem_parts_inf_abr {X : Type*} {P Q : Finpartition (Set.univ : Set X)} {C : Set X}
    (hC : C ∈ (P ⊓ Q).parts) : ∃ A ∈ P.parts, ∃ B ∈ Q.parts, C = A ∩ B := by
  classical
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hC
  obtain ⟨_, ⟨A, B⟩, hAB, rfl⟩ := hC
  exact ⟨A, (Finset.mem_product.mp hAB).1, B, (Finset.mem_product.mp hAB).2, rfl⟩

private lemma dynamicalRefinement_le_preimage_iterate_abr {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) {j n : ℕ} (hj : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rw [P.dynamicalRefinement_add T n 1, Finpartition.dynamicalRefinement_one]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact inf_le_left.trans (ih hlt)
    · exact inf_le_right

private lemma dynamicalPartitionEntropy_iterate_dynamicalRefinement {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {m : ℕ} (hm : 1 ≤ m) :
    dynamicalPartitionEntropy (T^[m]) μ (P.dynamicalRefinement T m) =
      (m : ℝ) * dynamicalPartitionEntropy T μ P := by
  have hm_pos : 0 < m := hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmul_top : Tendsto (fun n : ℕ ↦ n * m) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm_pos) tendsto_id
  refine tendsto_nhds_unique ((hT.iterate m).tendsto_partitionEntropy_div
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m)
    ((((hT.tendsto_partitionEntropy_div hP).comp hmul_top).const_mul (m : ℝ)).congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [dynamicalRefinement_iterate_mul_abr P T m n, Nat.cast_mul, ← div_div, mul_div_cancel₀ _ hm_ne]

private lemma fiber_entropy_split_two {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {Q : Finpartition (Set.univ : Set X)} (hQ : ∀ C ∈ Q.parts, MeasurableSet C)
    {B B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) (hunion : B = B₁ ∪ B₂) (hBpos : 0 < μ.real B)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {S₁ S₂ : Finset (Set X)} (hS₁_sub : S₁ ⊆ Q.parts) (hS₂_sub : S₂ ⊆ Q.parts)
    (hS₁_cov : ∀ C ∈ Q.parts, (C ∩ B₁).Nonempty → C ∈ S₁)
    (hS₂_cov : ∀ C ∈ Q.parts, (C ∩ B₂).Nonempty → C ∈ S₂)
    (hcard₁ : S₁.card ≤ N₁) (hcard₂ : S₂.card ≤ N₂) :
    ∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) ≤
      Real.log 2 + (μ.real B₁ / μ.real B) * Real.log (N₁ : ℝ) +
        (μ.real B₂ / μ.real B) * Real.log (N₂ : ℝ) := by
  classical
  have hsplit (C : Set X) (hC : C ∈ Q.parts) :
      μ.real (C ∩ B) / μ.real B =
        μ.real (C ∩ B₁) / μ.real B + μ.real (C ∩ B₂) / μ.real B := by
    rw [← add_div, hunion, Set.inter_union_distrib_left,
      measureReal_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
        ((hQ C hC).inter hB₂)]
  have hstep1 :
      ∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ B) / μ.real B) ≤
        (∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ B₁) / μ.real B)) +
          (∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ B₂) / μ.real B)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C hC ↦ by
      rw [hsplit C hC]
      exact negMulLog_add_le (div_nonneg measureReal_nonneg hBpos.le)
        (div_nonneg measureReal_nonneg hBpos.le)
  have hpiece (Bi : Set X) (hBi : MeasurableSet Bi) (Ni : ℕ) (hNi : 1 ≤ Ni)
      (S : Finset (Set X)) (hS_sub : S ⊆ Q.parts)
      (hS_cov : ∀ C ∈ Q.parts, (C ∩ Bi).Nonempty → C ∈ S) (hcard : S.card ≤ Ni) :
      ∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ Bi) / μ.real B) ≤
        Real.negMulLog (μ.real Bi / μ.real B) + (μ.real Bi / μ.real B) * Real.log (Ni : ℝ) := by
    have hsum_eq : ∑ C ∈ Q.parts, Real.negMulLog (μ.real (C ∩ Bi) / μ.real B) =
        ∑ C ∈ S, Real.negMulLog (μ.real (C ∩ Bi) / μ.real B) := by
      symm
      refine Finset.sum_subset hS_sub fun C hC hCnot ↦ ?_
      have hempty : C ∩ Bi = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        hCnot (hS_cov C hC hne)
      rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]
    have hsum_mass : ∑ C ∈ S, μ.real (C ∩ Bi) / μ.real B = μ.real Bi / μ.real B := by
      have h1 : ∑ C ∈ Q.parts, μ.real (C ∩ Bi) / μ.real B =
          ∑ C ∈ S, μ.real (C ∩ Bi) / μ.real B := by
        symm
        refine Finset.sum_subset hS_sub fun C hC hCnot ↦ ?_
        have hempty : C ∩ Bi = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
          hCnot (hS_cov C hC hne)
        rw [hempty, measureReal_empty, zero_div]
      rw [← h1, ← Finset.sum_div, sum_measureReal_inter_parts_abr hQ hBi]
    rw [hsum_eq]
    have hle := sum_negMulLog_le_card S (f := fun C ↦ μ.real (C ∩ Bi) / μ.real B)
      (fun C _ ↦ div_nonneg measureReal_nonneg hBpos.le)
    rw [hsum_mass] at hle
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp h0
      rw [hSempty, Finset.sum_empty] at hsum_mass
      rw [hSempty, Finset.sum_empty, ← hsum_mass, Real.negMulLog_zero, zero_mul, add_zero]
    · have hlog : Real.log (S.card : ℝ) ≤ Real.log (Ni : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hcard)
      have hmass_nn : 0 ≤ μ.real Bi / μ.real B := div_nonneg measureReal_nonneg hBpos.le
      linarith [mul_le_mul_of_nonneg_left hlog hmass_nn]
  have h1 := hpiece B₁ hB₁ N₁ hN₁ S₁ hS₁_sub hS₁_cov hcard₁
  have h2 := hpiece B₂ hB₂ N₂ hN₂ S₂ hS₂_sub hS₂_cov hcard₂
  have hp_sum : μ.real B₁ / μ.real B + μ.real B₂ / μ.real B = 1 := by
    rw [← add_div, ← measureReal_union hdisj hB₂, ← hunion, div_self hBpos.ne']
  have hbin : Real.negMulLog (μ.real B₁ / μ.real B) + Real.negMulLog (μ.real B₂ / μ.real B) ≤
      Real.log 2 := by
    have hcard2 := sum_negMulLog_le_card (Finset.univ : Finset (Fin 2))
      (f := ![μ.real B₁ / μ.real B, μ.real B₂ / μ.real B]) (fun i _ ↦ by
        fin_cases i <;> exact div_nonneg measureReal_nonneg hBpos.le)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hp_sum,
      Real.negMulLog_one, zero_add, one_mul, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat] at hcard2
    exact hcard2
  linarith

private lemma int_floor_div_eq {L : ℕ} (hL : 0 < L) (y : ℝ) :
    ⌊y⌋ = ⌊(L : ℝ) * y⌋ / (L : ℤ) := by
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have hLrpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hle : ⌊(L : ℝ) * y⌋ / (L : ℤ) ≤ ⌊y⌋ :=
    Int.le_floor.mpr (by
      have h1 : ((⌊(L : ℝ) * y⌋ / (L : ℤ) : ℤ) : ℝ) * (L : ℝ) ≤ (L : ℝ) * y := by
        have hmul : ⌊(L : ℝ) * y⌋ / (L : ℤ) * (L : ℤ) ≤ ⌊(L : ℝ) * y⌋ := by
          have := Int.ediv_mul_add_emod ⌊(L : ℝ) * y⌋ (L : ℤ)
          have hmod := Int.emod_nonneg ⌊(L : ℝ) * y⌋ (by omega : (L : ℤ) ≠ 0)
          nlinarith
        have h2 : (((⌊(L : ℝ) * y⌋ / (L : ℤ) * (L : ℤ) : ℤ) : ℝ)) ≤ (⌊(L : ℝ) * y⌋ : ℝ) := by
          exact_mod_cast hmul
        push_cast at h2
        exact h2.trans (Int.floor_le _)
      nlinarith)
  have hge : ⌊y⌋ ≤ ⌊(L : ℝ) * y⌋ / (L : ℤ) := by
    have h1 : ((⌊y⌋ * (L : ℤ) : ℤ) : ℝ) ≤ (L : ℝ) * y := by
      push_cast; nlinarith [Int.floor_le y]
    have h2 : ⌊y⌋ * (L : ℤ) ≤ ⌊(L : ℝ) * y⌋ := Int.le_floor.mpr h1
    exact Int.le_ediv_of_mul_le hLpos h2
  exact le_antisymm hge hle

private lemma unifCell_rotAdd_eq_of_floor_eq {L : ℕ} (hL : 0 < L) {y₁ y₂ : ℝ}
    (h : ⌊(L : ℝ) * y₁⌋ = ⌊(L : ℝ) * y₂⌋) :
    unifCell L hL ⟨Int.fract y₁, Int.fract_nonneg _, Int.fract_lt_one _⟩ =
      unifCell L hL ⟨Int.fract y₂, Int.fract_nonneg _, Int.fract_lt_one _⟩ := by
  have hfl : ⌊y₁⌋ = ⌊y₂⌋ := by rw [int_floor_div_eq hL y₁, int_floor_div_eq hL y₂, h]
  have hfrac (y : ℝ) : (⌊Int.fract y * (L : ℝ)⌋₊ : ℤ) = ⌊(L : ℝ) * y⌋ - (L : ℤ) * ⌊y⌋ := by
    have hnn : 0 ≤ Int.fract y * (L : ℝ) := mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg L)
    rw [Int.natCast_floor_eq_floor hnn, mul_comm, Int.fract, mul_sub]
    have hEq : (L : ℝ) * y - (L : ℝ) * (⌊y⌋ : ℝ) =
        (L : ℝ) * y + ((-(L : ℤ) * ⌊y⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [hEq, Int.floor_add_intCast]
    ring
  apply Fin.ext
  rw [unifCell_val, unifCell_val]
  exact Nat.cast_injective (R := ℤ) (by rw [hfrac y₁, hfrac y₂, h, hfl])

private lemma same_dynRef_of_forall_preimage_abr {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (T : X → X) (n : ℕ) (x₁ x₂ : X)
    (h : ∀ j < n, ∀ A ∈ P.parts, T^[j] x₁ ∈ A → T^[j] x₂ ∈ A)
    {U : Set X} (hU : U ∈ (P.dynamicalRefinement T n).parts) (h1U : x₁ ∈ U) : x₂ ∈ U := by
  induction n generalizing U with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hU
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hU)]
    exact Set.mem_univ x₂
  | succ n ih =>
    rw [P.dynamicalRefinement_add T n 1, Finpartition.dynamicalRefinement_one] at hU
    obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := mem_parts_inf_abr hU
    refine ⟨ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hU₁ h1U.1, ?_⟩
    obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hU₂
    exact h n (Nat.lt_succ_self n) A hA h1U.2

private lemma same_part_of_mem_dynRef_abr {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {T : X → X} {n : ℕ} {U : Set X} (hU : U ∈ (P.dynamicalRefinement T n).parts)
    {x₁ x₂ : X} (h1 : x₁ ∈ U) (h2 : x₂ ∈ U) {j : ℕ} (hj : j < n)
    {A : Set X} (hA : A ∈ P.parts) (h1A : T^[j] x₁ ∈ A) : T^[j] x₂ ∈ A := by
  have hle : P.dynamicalRefinement T n ≤ P.preimage (T^[j]) :=
    dynamicalRefinement_le_preimage_iterate_abr P T hj
  obtain ⟨W, hW, hUW⟩ := hle hU
  obtain ⟨_, A', hA', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
  have h1A' : T^[j] x₁ ∈ A' := hUW h1
  have hEq : A' = A := by
    by_contra hne
    exact Set.disjoint_left.mp (P.disjoint hA' hA hne) h1A' h1A
  exact hEq ▸ hUW h2

private def badCell (c δ : ℝ) : Set UnitIco :=
  Subtype.val ⁻¹' (Set.Icc (c - δ) (c + δ) ∪ Set.Icc (c - 1 - δ) (c - 1 + δ) ∪
    Set.Icc (c + 1 - δ) (c + 1 + δ))

private lemma measurableSet_badCell (c δ : ℝ) : MeasurableSet (badCell c δ) :=
  measurable_subtypeVal ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc)

private lemma unitIcoMeasure_real_badCell_le {c δ : ℝ} (hδ : 0 ≤ δ) :
    unitIcoMeasure.real (badCell c δ) ≤ 6 * δ := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  have hemb : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  have hIcc (a : ℝ) : volume (Set.Icc (a - δ) (a + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Icc]; congr 1; ring
  have hvol : unitIcoMeasure (badCell c δ) ≤ ENNReal.ofReal (6 * δ) := by
    rw [unitIcoMeasure_def, hemb.comap_apply]
    calc volume (Subtype.val '' badCell c δ)
        ≤ volume (Set.Icc (c - δ) (c + δ) ∪ Set.Icc (c - 1 - δ) (c - 1 + δ) ∪
            Set.Icc (c + 1 - δ) (c + 1 + δ)) :=
          measure_mono (Set.image_preimage_subset _ _)
      _ ≤ volume (Set.Icc (c - δ) (c + δ) ∪ Set.Icc (c - 1 - δ) (c - 1 + δ)) +
            volume (Set.Icc (c + 1 - δ) (c + 1 + δ)) := measure_union_le _ _
      _ ≤ volume (Set.Icc (c - δ) (c + δ)) + volume (Set.Icc (c - 1 - δ) (c - 1 + δ)) +
            volume (Set.Icc (c + 1 - δ) (c + 1 + δ)) := by
          gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (6 * δ) := by
          rw [hIcc, hIcc, hIcc, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hvol).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma unifCell_eq_of_away_badCell {L : ℕ} (hL : 0 < L) {s₀ s δ : ℝ}
    (hδ1 : δ ≤ 1) (hdiff : |s - s₀| < δ) {θ : UnitIco}
    (hgood : ∀ k : Fin L, θ ∉ badCell (Int.fract ((k.val : ℝ) / (L : ℝ) - s₀)) δ) :
    unifCell L hL (rotAdd s θ) = unifCell L hL (rotAdd s₀ θ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have haway (k : Fin L) (z : ℤ) :
      δ < |θ.val + s₀ - ((k.val : ℝ) / (L : ℝ) + (z : ℝ))| := by
    by_contra hle
    push Not at hle
    set c : ℝ := Int.fract ((k.val : ℝ) / (L : ℝ) - s₀)
    let w : ℤ := z + ⌊(k.val : ℝ) / (L : ℝ) - s₀⌋
    have hdiff' : θ.val + s₀ - ((k.val : ℝ) / (L : ℝ) + (z : ℝ)) = θ.val - c - (w : ℝ) := by
      dsimp only [c, w]; rw [Int.fract]; push_cast; ring
    rw [hdiff'] at hle
    have hc0 : 0 ≤ c := Int.fract_nonneg _
    have hc1 : c < 1 := Int.fract_lt_one _
    have habs := abs_le.mp hle
    have hw_gt : (-2 : ℝ) < (w : ℝ) := by linarith [θ.property.1, θ.property.2, hδ1]
    have hw_lt : (w : ℝ) < (2 : ℝ) := by linarith [θ.property.1, θ.property.2, hδ1]
    have hw_int_gt : (-2 : ℤ) < w := by exact_mod_cast hw_gt
    have hw_int_lt : w < (2 : ℤ) := by exact_mod_cast hw_lt
    have hbad : θ ∈ badCell c δ := by
      have hcases : w = -1 ∨ w = 0 ∨ w = 1 := by omega
      rcases hcases with hw | hw | hw
      · rw [hw] at habs; push_cast at habs
        left; right; exact ⟨by linarith, by linarith⟩
      · rw [hw] at habs; push_cast at habs
        left; left; exact ⟨by linarith, by linarith⟩
      · rw [hw] at habs; push_cast at habs
        right; exact ⟨by linarith, by linarith⟩
    exact hgood k hbad
  apply unifCell_rotAdd_eq_of_floor_eq hL
  by_contra hne
  have hex_n : ∃ n : ℤ, |(L : ℝ) * (θ.val + s₀) - (n : ℝ)| ≤ (L : ℝ) * |s - s₀| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⌊(L : ℝ) * (θ.val + s₀)⌋, ?_⟩
      have h1 : (⌊(L : ℝ) * (θ.val + s₀)⌋ : ℝ) ≤ (L : ℝ) * (θ.val + s₀) := Int.floor_le _
      have h2 : (L : ℝ) * (θ.val + s) < (⌊(L : ℝ) * (θ.val + s₀)⌋ : ℝ) := by
        have hlt' : ⌊(L : ℝ) * (θ.val + s)⌋ + 1 ≤ ⌊(L : ℝ) * (θ.val + s₀)⌋ := by omega
        have hlt'' : ((⌊(L : ℝ) * (θ.val + s)⌋ + 1 : ℤ) : ℝ) ≤
            (⌊(L : ℝ) * (θ.val + s₀)⌋ : ℝ) := by exact_mod_cast hlt'
        push_cast at hlt''
        exact (Int.lt_floor_add_one _).trans_le hlt''
      rw [abs_of_nonneg (by linarith)]
      have hsub : (L : ℝ) * (s₀ - s) ≤ (L : ℝ) * |s - s₀| :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hLpos.le
      linarith
    · refine ⟨⌊(L : ℝ) * (θ.val + s₀)⌋ + 1, ?_⟩
      have h1 : (L : ℝ) * (θ.val + s₀) < (⌊(L : ℝ) * (θ.val + s₀)⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
      have h2 : (⌊(L : ℝ) * (θ.val + s₀)⌋ : ℝ) + 1 ≤ (L : ℝ) * (θ.val + s) := by
        have hlt' : ⌊(L : ℝ) * (θ.val + s₀)⌋ + 1 ≤ ⌊(L : ℝ) * (θ.val + s)⌋ := by omega
        have hlt'' : ((⌊(L : ℝ) * (θ.val + s₀)⌋ + 1 : ℤ) : ℝ) ≤
            (⌊(L : ℝ) * (θ.val + s)⌋ : ℝ) := by exact_mod_cast hlt'
        push_cast at hlt''
        exact hlt''.trans (Int.floor_le _)
      push_cast
      rw [abs_of_nonpos (by linarith)]
      have hsub : (L : ℝ) * (s - s₀) ≤ (L : ℝ) * |s - s₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hLpos.le
      linarith
  obtain ⟨n, hn⟩ := hex_n
  have hn_lt : |(L : ℝ) * (θ.val + s₀) - (n : ℝ)| < (L : ℝ) * δ :=
    hn.trans_lt (mul_lt_mul_of_pos_left hdiff hLpos)
  have hL_ne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hmod_nn : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n hL_ne
  have hmod_lt : n % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hL)
  let k : Fin L := ⟨(n % (L : ℤ)).toNat, by omega⟩
  let z : ℤ := n / (L : ℤ)
  have hn_decomp : (n : ℝ) / (L : ℝ) = (k.val : ℝ) / (L : ℝ) + (z : ℝ) := by
    have h1 : (n : ℤ) = (L : ℤ) * z + (k.val : ℤ) := by
      dsimp only [k, z]; rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
    have h2 : (n : ℝ) = (L : ℝ) * (z : ℝ) + (k.val : ℝ) := by exact_mod_cast h1
    rw [h2]; field_simp [hLpos.ne']; ring
  have hdiv_lt : |θ.val + s₀ - ((k.val : ℝ) / (L : ℝ) + (z : ℝ))| < δ := by
    rw [← hn_decomp]
    have hfact : (L : ℝ) * (θ.val + s₀) - (n : ℝ) = (L : ℝ) * (θ.val + s₀ - (n : ℝ) / (L : ℝ)) := by
      field_simp [hLpos.ne']
    rw [hfact, abs_mul, abs_of_pos hLpos] at hn_lt
    exact (mul_lt_mul_iff_right₀ hLpos).mp hn_lt
  exact (haway k z).not_ge hdiv_lt.le

private lemma unifCell_eq_of_cutIdx_eq {m L : ℕ} (hL : 0 < L) (s₀ : Fin m → ℝ)
    {θ₁ θ₂ : UnitIco}
    (hEq : ((Finset.univ : Finset (Fin m × Fin L)).filter
        fun jk ↦ Int.fract ((jk.2.val : ℝ) / (L : ℝ) - s₀ jk.1) ≤ θ₁.val).card =
      ((Finset.univ : Finset (Fin m × Fin L)).filter
        fun jk ↦ Int.fract ((jk.2.val : ℝ) / (L : ℝ) - s₀ jk.1) ≤ θ₂.val).card)
    (j : Fin m) :
    unifCell L hL (rotAdd (s₀ j) θ₁) = unifCell L hL (rotAdd (s₀ j) θ₂) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let cut (jk : Fin m × Fin L) : ℝ := Int.fract ((jk.2.val : ℝ) / (L : ℝ) - s₀ jk.1)
  have hord (u₁ u₂ : UnitIco) (hle : u₁.val ≤ u₂.val)
      (hcard : ((Finset.univ : Finset (Fin m × Fin L)).filter fun jk ↦ cut jk ≤ u₁.val).card =
        ((Finset.univ : Finset (Fin m × Fin L)).filter fun jk ↦ cut jk ≤ u₂.val).card) :
      unifCell L hL (rotAdd (s₀ j) u₁) = unifCell L hL (rotAdd (s₀ j) u₂) := by
    apply unifCell_rotAdd_eq_of_floor_eq hL
    by_contra hne
    have hfl_le : ⌊(L : ℝ) * (u₁.val + s₀ j)⌋ ≤ ⌊(L : ℝ) * (u₂.val + s₀ j)⌋ :=
      Int.floor_mono (by nlinarith)
    have hfl_lt : ⌊(L : ℝ) * (u₁.val + s₀ j)⌋ < ⌊(L : ℝ) * (u₂.val + s₀ j)⌋ :=
      lt_of_le_of_ne hfl_le hne
    set n : ℤ := ⌊(L : ℝ) * (u₂.val + s₀ j)⌋
    have h1 : (L : ℝ) * (u₁.val + s₀ j) < (n : ℝ) := by
      have hsucc : ⌊(L : ℝ) * (u₁.val + s₀ j)⌋ + 1 ≤ n := by omega
      have hsucc' : ((⌊(L : ℝ) * (u₁.val + s₀ j)⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hsucc
      push_cast at hsucc'
      exact (Int.lt_floor_add_one _).trans_le hsucc'
    have h2 : (n : ℝ) ≤ (L : ℝ) * (u₂.val + s₀ j) := Int.floor_le _
    have hL_ne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hmod_nn : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n hL_ne
    have hmod_lt : n % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos n (Nat.cast_pos.mpr hL)
    let k : Fin L := ⟨(n % (L : ℤ)).toNat, by omega⟩
    let z : ℤ := n / (L : ℤ)
    have hn_decomp : (n : ℝ) / (L : ℝ) = (k.val : ℝ) / (L : ℝ) + (z : ℝ) := by
      have h1' : (n : ℤ) = (L : ℤ) * z + (k.val : ℤ) := by
        dsimp only [k, z]; rw [Int.toNat_of_nonneg hmod_nn, Int.mul_ediv_add_emod]
      have h2' : (n : ℝ) = (L : ℝ) * (z : ℝ) + (k.val : ℝ) := by exact_mod_cast h1'
      rw [h2']; field_simp [hLpos.ne']; ring
    set c₀ : ℝ := (n : ℝ) / (L : ℝ) - s₀ j
    have hc₀_gt : u₁.val < c₀ := by
      dsimp only [c₀]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hLpos]; linarith
    have hc₀_le : c₀ ≤ u₂.val := by
      dsimp only [c₀]; rw [sub_le_iff_le_add, div_le_iff₀ hLpos]; linarith
    have hc₀_eq : cut (j, k) = c₀ := by
      dsimp only [cut]
      have hc₀_Ico : c₀ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨u₁.property.1.trans hc₀_gt.le, hc₀_le.trans_lt u₂.property.2⟩
      have hshift : (k.val : ℝ) / (L : ℝ) - s₀ j = c₀ + (-z : ℤ) := by
        dsimp only [c₀]; rw [hn_decomp]; push_cast; ring
      rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr hc₀_Ico]
    have hsub : ((Finset.univ : Finset (Fin m × Fin L)).filter fun jk ↦ cut jk ≤ u₁.val) ⊆
        ((Finset.univ : Finset (Fin m × Fin L)).filter fun jk ↦ cut jk ≤ u₂.val) :=
      fun jk hjk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjk).2.trans hle⟩
    have hset_eq := Finset.eq_of_subset_of_card_le hsub hcard.symm.le
    have hmem2 : (j, k) ∈ ((Finset.univ : Finset (Fin m × Fin L)).filter
        fun jk ↦ cut jk ≤ u₂.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_eq ▸ hc₀_le⟩
    rw [← hset_eq] at hmem2
    have := (Finset.mem_filter.mp hmem2).2
    rw [hc₀_eq] at this
    linarith
  rcases le_total θ₁.val θ₂.val with hle | hle
  · exact hord θ₁ θ₂ hle hEq
  · exact (hord θ₂ θ₁ hle hEq.symm).symm

private lemma condPartitionEntropy_rotSkew_prodPart_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} (hT : MeasurePreserving T ν ν)
    {α : X → ℝ} (hα : Measurable α)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {L m : ℕ} (hL : 0 < L) (hm : 1 ≤ m) :
    let K := m ^ 4 * L
    let hK : 0 < K := Nat.mul_pos (pow_pos hm 4) hL
    let αCell : X → Fin K := fun x ↦
      unifCell K hK ⟨Int.fract (α x), Int.fract_nonneg _, Int.fract_lt_one _⟩
    let P' := P ⊓ Finpartition.ofFibers αCell
    let R := rotSkew T α
    let PQ := prodPart P (unifPart L hL)
    condPartitionEntropy (ν.prod unitIcoMeasure) (PQ.dynamicalRefinement R m)
        ((P'.dynamicalRefinement T m).preimage (Prod.fst : X × UnitIco → X)) ≤
      Real.log 2 + Real.log ((m * L + 1 : ℕ) : ℝ) +
        (6 / (m : ℝ)) * Real.log (L : ℝ) := by
  classical
  intro K hK αCell P' R PQ
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let μ : Measure (X × UnitIco) := ν.prod unitIcoMeasure
  have hαCell_meas : Measurable αCell :=
    (measurable_unifCell K hK).comp (measurable_fract.comp hα).subtype_mk
  have hP'_meas : ∀ A ∈ P'.parts, MeasurableSet A := fun _ ↦
    Finpartition.measurableSet_of_mem_inf hP
      (fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers hαCell_meas)
  have hR_meas : Measurable R := measurable_rotSkew hT.measurable hα
  have hPQ_meas : ∀ C ∈ PQ.parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_prodPart hP (fun _ ↦ measurableSet_of_mem_unifPart L hL)
  have hQm_meas : ∀ C ∈ (PQ.dynamicalRefinement R m).parts, MeasurableSet C := fun _ ↦
    PQ.measurableSet_of_mem_dynamicalRefinement hPQ_meas hR_meas m
  have hPm_meas : ∀ A ∈ (P'.dynamicalRefinement T m).parts, MeasurableSet A := fun _ ↦
    P'.measurableSet_of_mem_dynamicalRefinement hP'_meas hT.measurable m
  have hBase_meas : ∀ B ∈ ((P'.dynamicalRefinement T m).preimage
      (Prod.fst : X × UnitIco → X)).parts, MeasurableSet B := fun _ ↦
    Finpartition.measurableSet_of_mem_preimage hPm_meas measurable_fst
  rw [condPartitionEntropy_eq_sum_fiber_abr hQm_meas hBase_meas]
  let Mbound : ℝ := Real.log 2 + Real.log ((m * L + 1 : ℕ) : ℝ) +
    (6 / (m : ℝ)) * Real.log (L : ℝ)
  have hsum_w : ∑ B ∈ ((P'.dynamicalRefinement T m).preimage
      (Prod.fst : X × UnitIco → X)).parts, μ.real B = 1 := by
    have h1 := sum_measureReal_inter_parts_abr (μ := μ) hBase_meas MeasurableSet.univ
    simpa [Set.inter_univ, probReal_univ] using h1
  suffices hB_le : ∀ B ∈ ((P'.dynamicalRefinement T m).preimage
      (Prod.fst : X × UnitIco → X)).parts,
      μ.real B * ∑ C ∈ (PQ.dynamicalRefinement R m).parts,
          Real.negMulLog (μ.real (C ∩ B) / μ.real B) ≤ μ.real B * Mbound by
    calc _ ≤ ∑ B ∈ ((P'.dynamicalRefinement T m).preimage
          (Prod.fst : X × UnitIco → X)).parts, μ.real B * Mbound :=
          Finset.sum_le_sum hB_le
      _ = Mbound := by rw [← Finset.sum_mul, hsum_w, one_mul]
  intro B hB
  by_cases hB0 : μ.real B = 0
  · simp [hB0]
  have hBpos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  refine mul_le_mul_of_nonneg_left ?_ hBpos.le
  obtain ⟨hBne, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  obtain ⟨⟨x₀, _⟩, hx₀A⟩ := Set.ne_empty_iff_nonempty.mp hBne
  have hB_prod : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set UnitIco) := by ext ⟨x, θ⟩; simp
  let s : ℕ → X → ℝ := fun j x ↦ ∑ i ∈ Finset.range j, Int.fract (α (T^[i] x))
  have hs_fract (j : ℕ) (x : X) (θ : UnitIco) :
      rotAdd (birkhoffSum T α j x) θ = rotAdd (s j x) θ := by
    have hffa (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
      rw [show Int.fract a + b = (a + b) - ↑⌊a⌋ by rw [Int.fract]; ring, Int.fract_sub_intCast]
    apply Subtype.ext
    induction j with
    | zero => simp [s, birkhoffSum_zero]
    | succ j ih =>
      simp only [rotAdd_val] at ih ⊢
      dsimp only [s] at ih ⊢
      rw [birkhoffSum_succ_apply, Finset.sum_range_succ, ← add_assoc, ← add_assoc,
        ← hffa, ih, hffa, add_comm (θ.val + _) (α (T^[j] x)),
        ← hffa, add_comm (Int.fract (α (T^[j] x)))]
  have hA_sameP (x : X) (hx : x ∈ A) (j : ℕ) (hj : j < m)
      (E : Set X) (hE : E ∈ P.parts) (h0 : T^[j] x₀ ∈ E) : T^[j] x ∈ E := by
    obtain ⟨U, hU, h0U⟩ := finpartition_exists_mem P' (T^[j] x₀)
    have hxU : T^[j] x ∈ U := same_part_of_mem_dynRef_abr hA hx₀A hx hj hU h0U
    obtain ⟨E', hE', hUE'⟩ := (inf_le_left : P' ≤ P) hU
    have hEq : E' = E := by
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint hE' hE hne) (hUE' h0U) h0
    exact hEq ▸ hUE' hxU
  have hA_sameα (x : X) (hx : x ∈ A) (j : ℕ) (hj : j < m) :
      αCell (T^[j] x) = αCell (T^[j] x₀) := by
    obtain ⟨U, hU, h0U⟩ := finpartition_exists_mem P' (T^[j] x₀)
    have hxU : T^[j] x ∈ U := same_part_of_mem_dynRef_abr hA hx₀A hx hj hU h0U
    obtain ⟨W, hW, hUW⟩ := (inf_le_right : P' ≤ Finpartition.ofFibers αCell) hU
    obtain ⟨z, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hW
    exact (hUW hxU).trans (hUW h0U).symm
  let δ : ℝ := (m : ℝ) / (K : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < δ := div_pos hmpos hKpos
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ, K]
    rw [div_le_one (by positivity)]
    have h1 : m ≤ m ^ 4 := le_self_pow₀ hm (by norm_num)
    have h2 : m ^ 4 ≤ m ^ 4 * L := Nat.le_mul_of_pos_right _ hL
    exact_mod_cast h1.trans h2
  have hs_diff (x : X) (hx : x ∈ A) (j : ℕ) (hj : j < m) : |s j x - s j x₀| < δ := by
    have hstep (i : ℕ) (hi : i < j) :
        |Int.fract (α (T^[i] x)) - Int.fract (α (T^[i] x₀))| < 1 / (K : ℝ) := by
      have heq := congrArg Fin.val (hA_sameα x hx i (hi.trans hj))
      dsimp only [αCell] at heq
      rw [unifCell_val, unifCell_val] at heq
      set f1 := Int.fract (α (T^[i] x))
      set f0 := Int.fract (α (T^[i] x₀))
      have h1lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg (α (T^[i] x))) hKpos.le)
      have h1hi := Nat.lt_floor_add_one (f1 * (K : ℝ))
      have h0lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg (α (T^[i] x₀))) hKpos.le)
      have h0hi := Nat.lt_floor_add_one (f0 * (K : ℝ))
      rw [heq] at h1lo h1hi
      have hK1 : |(f1 - f0) * (K : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
      rw [abs_mul, abs_of_pos hKpos] at hK1
      exact (lt_div_iff₀ hKpos).mpr hK1
    have hsum_le : |s j x - s j x₀| ≤ (j : ℝ) / (K : ℝ) := by
      dsimp only [s]; rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range j, (Int.fract (α (T^[i] x)) - Int.fract (α (T^[i] x₀)))|
          ≤ ∑ i ∈ Finset.range j, |Int.fract (α (T^[i] x)) - Int.fract (α (T^[i] x₀))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range j, (1 / (K : ℝ)) :=
            Finset.sum_le_sum fun i hi ↦ (hstep i (Finset.mem_range.mp hi)).le
        _ = (j : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
    exact lt_of_le_of_lt hsum_le (div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) hKpos)
  let cut (jk : Fin m × Fin L) : ℝ := Int.fract ((jk.2.val : ℝ) / (L : ℝ) - s jk.1.val x₀)
  let Bad : Set UnitIco := ⋃ jk : Fin m × Fin L, badCell (cut jk) δ
  let Good : Set UnitIco := Badᶜ
  have hBad_meas : MeasurableSet Bad := MeasurableSet.iUnion fun jk ↦ measurableSet_badCell _ _
  have hBad_vol : unitIcoMeasure.real Bad ≤ 6 / ((m : ℝ) ^ 2) := by
    have h1 : unitIcoMeasure.real Bad ≤
        ∑ jk : Fin m × Fin L, unitIcoMeasure.real (badCell (cut jk) δ) := by
      rw [show Bad = ⋃ jk ∈ (Finset.univ : Finset (Fin m × Fin L)), badCell (cut jk) δ by
        ext θ; simp [Bad]]
      exact measureReal_biUnion_finset_le _ _
    calc unitIcoMeasure.real Bad
        ≤ ∑ _jk : Fin m × Fin L, (6 * δ) :=
          h1.trans (Finset.sum_le_sum fun jk _ ↦ unitIcoMeasure_real_badCell_le hδ_pos.le)
      _ = ((m : ℝ) * (L : ℝ)) * (6 * δ) := by simp [Fintype.card_prod, Nat.cast_mul]
      _ = 6 / ((m : ℝ) ^ 2) := by
          dsimp only [δ, K]; push_cast; field_simp [hmpos.ne', hLpos.ne']
  have hsame_Qm {p₁ p₂ : X × UnitIco} (hp₁ : p₁.1 ∈ A) (hp₂ : p₂.1 ∈ A)
      (hcell : ∀ j : Fin m, unifCell L hL (rotAdd (s j.val p₁.1) p₁.2) =
        unifCell L hL (rotAdd (s j.val p₂.1) p₂.2))
      {C : Set (X × UnitIco)} (hC : C ∈ (PQ.dynamicalRefinement R m).parts) (h1C : p₁ ∈ C) :
      p₂ ∈ C := by
    refine same_dynRef_of_forall_preimage_abr PQ R m p₁ p₂ (fun j hj D hD h1D ↦ ?_) hC h1C
    obtain ⟨D₁, hD₁, D₂, hD₂, rfl⟩ := mem_parts_inf_abr hD
    obtain ⟨_, E₁, hE₁, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₁
    obtain ⟨_, E₂, hE₂, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD₂
    obtain ⟨θ', rfl⟩ := Finpartition.mem_ofFibers_parts.mp hE₂
    rw [rotSkew_iterate] at h1D ⊢
    constructor
    · change T^[j] p₂.1 ∈ E₁
      have h1E₁ : T^[j] p₁.1 ∈ E₁ := h1D.1
      obtain ⟨E₀, hE₀, h0E₀⟩ := finpartition_exists_mem P (T^[j] x₀)
      have h1E₀ : T^[j] p₁.1 ∈ E₀ := hA_sameP p₁.1 hp₁ j hj E₀ hE₀ h0E₀
      have hEq : E₀ = E₁ := by
        by_contra hne; exact Set.disjoint_left.mp (P.disjoint hE₀ hE₁ hne) h1E₀ h1E₁
      exact hEq ▸ hA_sameP p₂.1 hp₂ j hj E₀ hE₀ h0E₀
    · change unifCell L hL (rotAdd (birkhoffSum T α j p₂.1) p₂.2) = unifCell L hL θ'
      have h1E₂ : unifCell L hL (rotAdd (birkhoffSum T α j p₁.1) p₁.2) = unifCell L hL θ' := h1D.2
      rw [hs_fract j p₁.1 p₁.2] at h1E₂
      rw [hs_fract j p₂.1 p₂.2, ← hcell ⟨j, hj⟩, h1E₂]
  let B₁ : Set (X × UnitIco) := A ×ˢ Good
  let B₂ : Set (X × UnitIco) := A ×ˢ Bad
  have hB₁_meas : MeasurableSet B₁ := (hPm_meas A hA).prod hBad_meas.compl
  have hB₂_meas : MeasurableSet B₂ := (hPm_meas A hA).prod hBad_meas
  have hB_disj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun p h1 h2 ↦ h1.2 h2.2
  have hB_union : (Prod.fst : X × UnitIco → X) ⁻¹' A = B₁ ∪ B₂ := by
    rw [hB_prod]; ext ⟨x, θ⟩; by_cases hθ : θ ∈ Bad <;> simp [B₁, B₂, Good, hθ]
  let cutIdx (θ : UnitIco) : Fin (m * L + 1) :=
    ⟨((Finset.univ : Finset (Fin m × Fin L)).filter fun jk ↦ cut jk ≤ θ.val).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_prod]))⟩
  let S₁ := (PQ.dynamicalRefinement R m).parts.filter fun C ↦ (C ∩ B₁).Nonempty
  have hcard₁ : S₁.card ≤ m * L + 1 := by
    choose rep hrep using fun C (hC : C ∈ S₁) ↦ (Finset.mem_filter.mp hC).2
    let g (C : S₁) : Fin (m * L + 1) := cutIdx (rep C.val C.property).2
    have hginj : Function.Injective g := fun C₁ C₂ hEq ↦ Subtype.ext <| by
      have h1C := (Finset.mem_filter.mp C₁.property).1
      have h2C := (Finset.mem_filter.mp C₂.property).1
      have h1mem := hrep C₁.val C₁.property
      have h2mem := hrep C₂.val C₂.property
      have h2_in_1 : rep C₂.val C₂.property ∈ C₁.val := hsame_Qm h1mem.2.1 h2mem.2.1 (fun j ↦ by
        rw [unifCell_eq_of_away_badCell hL hδ_le1 (hs_diff _ h1mem.2.1 j.val j.isLt)
              (fun k hbad ↦ h1mem.2.2 (Set.mem_iUnion.mpr ⟨(j, k), hbad⟩)),
            unifCell_eq_of_away_badCell hL hδ_le1 (hs_diff _ h2mem.2.1 j.val j.isLt)
              (fun k hbad ↦ h2mem.2.2 (Set.mem_iUnion.mpr ⟨(j, k), hbad⟩))]
        exact unifCell_eq_of_cutIdx_eq hL (fun i ↦ s i.val x₀) (congrArg Fin.val hEq) j) h1C h1mem.1
      by_contra hne
      exact Set.disjoint_left.mp ((PQ.dynamicalRefinement R m).disjoint h1C h2C hne)
        h2_in_1 h2mem.1
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  let S₂ := (PQ.dynamicalRefinement R m).parts.filter fun C ↦ (C ∩ B₂).Nonempty
  have hcard₂ : S₂.card ≤ L ^ m := by
    choose rep hrep using fun C (hC : C ∈ S₂) ↦ (Finset.mem_filter.mp hC).2
    let g (C : S₂) : Fin m → Fin L := fun j ↦
      unifCell L hL (rotAdd (s j.val (rep C.val C.property).1) (rep C.val C.property).2)
    have hginj : Function.Injective g := fun C₁ C₂ hEq ↦ Subtype.ext <| by
      have h1C := (Finset.mem_filter.mp C₁.property).1
      have h2C := (Finset.mem_filter.mp C₂.property).1
      have h1mem := hrep C₁.val C₁.property
      have h2mem := hrep C₂.val C₂.property
      have h2_in_1 : rep C₂.val C₂.property ∈ C₁.val :=
        hsame_Qm h1mem.2.1 h2mem.2.1 (fun j ↦ congrFun hEq j) h1C h1mem.1
      by_contra hne
      exact Set.disjoint_left.mp ((PQ.dynamicalRefinement R m).disjoint h1C h2C hne)
        h2_in_1 h2mem.1
    simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  have hsplit := fiber_entropy_split_two hQm_meas hB₁_meas hB₂_meas hB_disj hB_union hBpos
    (Nat.succ_pos _) (pow_pos hL m) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun C hC hne ↦ Finset.mem_filter.mpr ⟨hC, hne⟩)
    (fun C hC hne ↦ Finset.mem_filter.mpr ⟨hC, hne⟩) hcard₁ hcard₂
  have hμB : μ.real (Prod.fst ⁻¹' A) = ν.real A := by
    rw [hB_prod, Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hμB₂ : μ.real B₂ = ν.real A * unitIcoMeasure.real Bad := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hp1_le : μ.real B₁ / μ.real (Prod.fst ⁻¹' A) ≤ 1 := by
    rw [div_le_one hBpos]
    exact measureReal_mono (hB_union ▸ Set.subset_union_left)
  have hp2_eq : μ.real B₂ / μ.real (Prod.fst ⁻¹' A) = unitIcoMeasure.real Bad := by
    rw [hμB, hμB₂, mul_div_cancel_left₀ _ (hμB ▸ hB0)]
  have hlog1_nn : 0 ≤ Real.log ((m * L + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos (m * L))
  have hlog2_nn : 0 ≤ Real.log ((L ^ m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast pow_pos hL m)
  have hterm1 : (μ.real B₁ / μ.real (Prod.fst ⁻¹' A)) * Real.log ((m * L + 1 : ℕ) : ℝ) ≤
      Real.log ((m * L + 1 : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hp1_le hlog1_nn
  have hterm2 : (μ.real B₂ / μ.real (Prod.fst ⁻¹' A)) * Real.log ((L ^ m : ℕ) : ℝ) ≤
      (6 / (m : ℝ)) * Real.log (L : ℝ) := by
    rw [hp2_eq]
    calc unitIcoMeasure.real Bad * Real.log ((L ^ m : ℕ) : ℝ)
        ≤ (6 / ((m : ℝ) ^ 2)) * Real.log ((L ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hBad_vol hlog2_nn
      _ = (6 / (m : ℝ)) * Real.log (L : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; field_simp [hmpos.ne']
  dsimp only [Mbound]
  linarith

private lemma dynamicalPartitionEntropy_rotSkew_prodPart_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} (hT : MeasurePreserving T ν ν)
    {α : X → ℝ} (hα : Measurable α)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {L : ℕ} (hL : 0 < L) :
    ENNReal.ofReal (dynamicalPartitionEntropy (rotSkew T α) (ν.prod unitIcoMeasure)
      (prodPart P (unifPart L hL))) ≤ kolmogorovSinaiEntropy T ν := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let μ := ν.prod unitIcoMeasure
  let R := rotSkew T α
  let PQ := prodPart P (unifPart L hL)
  have hR_mp : MeasurePreserving R μ μ := measurePreserving_rotSkew hT hα
  have hPQ_meas : ∀ C ∈ PQ.parts, MeasurableSet C := fun _ ↦
    measurableSet_of_mem_prodPart hP (fun _ ↦ measurableSet_of_mem_unifPart L hL)
  let err (m : ℕ) : ℝ :=
    (Real.log 2 + Real.log ((m * L + 1 : ℕ) : ℝ)) / (m : ℝ) +
      6 * Real.log (L : ℝ) / ((m : ℝ) ^ 2)
  have hstep (m : ℕ) (hm : 1 ≤ m) :
      ENNReal.ofReal (dynamicalPartitionEntropy R μ PQ) ≤
        kolmogorovSinaiEntropy T ν + ENNReal.ofReal (err m) := by
    let K := m ^ 4 * L
    have hK : 0 < K := Nat.mul_pos (pow_pos hm 4) hL
    let αCell : X → Fin K := fun x ↦
      unifCell K hK ⟨Int.fract (α x), Int.fract_nonneg _, Int.fract_lt_one _⟩
    let P' := P ⊓ Finpartition.ofFibers αCell
    have hαCell_meas : Measurable αCell :=
      (measurable_unifCell K hK).comp (measurable_fract.comp hα).subtype_mk
    have hP'_meas : ∀ A ∈ P'.parts, MeasurableSet A := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hP
        (fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers hαCell_meas)
    have hPm_meas : ∀ A ∈ (P'.dynamicalRefinement T m).parts, MeasurableSet A := fun _ ↦
      P'.measurableSet_of_mem_dynamicalRefinement hP'_meas hT.measurable m
    have hBase_meas : ∀ B ∈ ((P'.dynamicalRefinement T m).preimage
        (Prod.fst : X × UnitIco → X)).parts, MeasurableSet B := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage hPm_meas measurable_fst
    have hQm_meas : ∀ C ∈ (PQ.dynamicalRefinement R m).parts, MeasurableSet C := fun _ ↦
      PQ.measurableSet_of_mem_dynamicalRefinement hPQ_meas hR_mp.measurable m
    have hle1 := (hR_mp.iterate m).dynamicalPartitionEntropy_le_add hBase_meas hQm_meas
    rw [dynamicalPartitionEntropy_iterate_dynamicalRefinement hR_mp hPQ_meas hm] at hle1
    have hsemiconj_m : Function.Semiconj (Prod.fst : X × UnitIco → X) (R^[m]) (T^[m]) :=
      fun ⟨x, θ⟩ ↦ by rw [rotSkew_iterate]
    have hbase_eq :
        dynamicalPartitionEntropy (R^[m]) μ ((P'.dynamicalRefinement T m).preimage
          (Prod.fst : X × UnitIco → X)) =
          (m : ℝ) * dynamicalPartitionEntropy T ν P' := by
      rw [← (hT.iterate m).dynamicalPartitionEntropy_semiconj MeasureTheory.measurePreserving_fst
        hsemiconj_m hPm_meas,
        dynamicalPartitionEntropy_iterate_dynamicalRefinement hT hP'_meas hm]
    rw [hbase_eq] at hle1
    have hcond := condPartitionEntropy_rotSkew_prodPart_le hT hα hP hL hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv : dynamicalPartitionEntropy R μ PQ ≤ dynamicalPartitionEntropy T ν P' + err m := by
      have hcomb : (m : ℝ) * dynamicalPartitionEntropy R μ PQ ≤
          (m : ℝ) * dynamicalPartitionEntropy T ν P' +
            (Real.log 2 + Real.log ((m * L + 1 : ℕ) : ℝ) + (6 / (m : ℝ)) * Real.log (L : ℝ)) := by
        linarith
      have hdiv' := div_le_div_of_nonneg_right hcomb hm_pos.le
      rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv'
      refine hdiv'.trans_eq ?_
      dsimp only [err]; congr 1; field_simp [hm_pos.ne']
    have herr_nn : 0 ≤ err m := by
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log ((m * L + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_pos (m * L))
      have h3 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
      dsimp only [err]; positivity
    calc ENNReal.ofReal (dynamicalPartitionEntropy R μ PQ)
        ≤ ENNReal.ofReal (dynamicalPartitionEntropy T ν P' + err m) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (dynamicalPartitionEntropy T ν P') + ENNReal.ofReal (err m) :=
          ENNReal.ofReal_add (dynamicalPartitionEntropy_nonneg T P') herr_nn
      _ ≤ kolmogorovSinaiEntropy T ν + ENNReal.ofReal (err m) := by
          gcongr
          rw [kolmogorovSinaiEntropy_def]
          exact le_iSup₂ (f := fun Q (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
            ENNReal.ofReal (dynamicalPartitionEntropy T ν Q)) P' hP'_meas
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have ht1 : Tendsto (fun m : ℕ ↦ Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun m : ℕ ↦ Real.log ((m * L + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun m : ℕ ↦ 2 * Real.sqrt ((L + 1 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hpos : (0 : ℝ) < ((m * L + 1 : ℕ) : ℝ) := by positivity
        have hlog_nn : 0 ≤ Real.log ((m * L + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.succ_pos (m * L))
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn hmpos.le)]
        have hlog_le : Real.log ((m * L + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m * L + 1 : ℕ) : ℝ) := by
          have hsq : Real.log ((m * L + 1 : ℕ) : ℝ) =
              2 * Real.log (Real.sqrt ((m * L + 1 : ℕ) : ℝ)) := by
            rw [Real.log_sqrt hpos.le]; ring
          have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hpos)
          linarith
        have hprod_le : ((m * L + 1 : ℕ) : ℝ) ≤ (m : ℝ) * ((L + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
        have hsqrt_le : Real.sqrt ((m * L + 1 : ℕ) : ℝ) ≤
            Real.sqrt (m : ℝ) * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_mul hmpos.le]; exact Real.sqrt_le_sqrt hprod_le
        have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
          Real.mul_self_sqrt hmpos.le
        have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
        calc Real.log ((m * L + 1 : ℕ) : ℝ) / (m : ℝ)
            ≤ 2 * Real.sqrt ((m * L + 1 : ℕ) : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hmpos.le
          _ ≤ 2 * (Real.sqrt (m : ℝ) * Real.sqrt ((L + 1 : ℕ) : ℝ)) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hmpos.le
          _ = (2 * Real.sqrt ((L + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) /
                (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
              rw [hsq_m]; ring
          _ = 2 * Real.sqrt ((L + 1 : ℕ) : ℝ) / Real.sqrt (m : ℝ) :=
              mul_div_mul_right _ _ hsqrt_pos.ne'
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ht3 : Tendsto (fun m : ℕ ↦ 6 * Real.log (L : ℝ) / ((m : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hsum := (ht1.add ht2).add ht3
    simp only [add_zero] at hsum
    refine hsum.congr fun m ↦ ?_
    dsimp only [err]; rw [add_div]
  have hlim : Tendsto (fun m : ℕ ↦ kolmogorovSinaiEntropy T ν + ENNReal.ofReal (err m))
      atTop (𝓝 (kolmogorovSinaiEntropy T ν)) := by
    have h1 := tendsto_const_nhds (x := kolmogorovSinaiEntropy T ν) |>.add
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp herr_tend)
    simpa [ENNReal.ofReal_zero] using h1
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun m hm ↦ hstep m hm)

/-- **Entropy Invariance for Circle-Rotation Skew Products**: for any probability-preserving map
`T` on `(X, ν)` and measurable cocycle `α : X → ℝ`, the skew-product
`rotSkew T α (x, θ) = (T x, fract (θ + α x))` has Kolmogorov–Sinai entropy equal to `h_ν(T)`. -/
public theorem kolmogorovSinaiEntropy_rotSkew {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} (hT : MeasurePreserving T ν ν)
    {α : X → ℝ} (hα : Measurable α) :
    kolmogorovSinaiEntropy (rotSkew T α) (ν.prod unitIcoMeasure) =
      kolmogorovSinaiEntropy T ν := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let μ := ν.prod unitIcoMeasure
  let R := rotSkew T α
  have hR_mp : MeasurePreserving R μ μ := measurePreserving_rotSkew hT hα
  refine le_antisymm ?_ ?_
  · rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun Q hQ ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨P, hP, n, hcond⟩ :=
      exists_prodPart_condPartitionEntropy_lt (ν := ν) hQ (NNReal.coe_pos.mpr hε)
    let PQ := prodPart P (dyadicPart n)
    have hPQ_meas : ∀ C ∈ PQ.parts, MeasurableSet C := fun _ ↦
      measurableSet_of_mem_prodPart hP (fun _ ↦ measurableSet_of_mem_unifPart _ _)
    have hadd := hR_mp.dynamicalPartitionEntropy_le_add hPQ_meas hQ
    have hle_real :
        dynamicalPartitionEntropy R μ Q ≤ dynamicalPartitionEntropy R μ PQ + (ε : ℝ) := by
      linarith
    have hprod_le := dynamicalPartitionEntropy_rotSkew_prodPart_le hT hα hP
      (pow_pos (by norm_num : (0 : ℕ) < 2) n)
    calc ENNReal.ofReal (dynamicalPartitionEntropy R μ Q)
        ≤ ENNReal.ofReal (dynamicalPartitionEntropy R μ PQ + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (dynamicalPartitionEntropy R μ PQ) + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add (dynamicalPartitionEntropy_nonneg R PQ) (NNReal.coe_nonneg ε)
      _ = ENNReal.ofReal (dynamicalPartitionEntropy R μ PQ) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ kolmogorovSinaiEntropy T ν + (ε : ℝ≥0∞) := by gcongr; exact hprod_le
  · exact hT.kolmogorovSinaiEntropy_le_of_semiconj MeasureTheory.measurePreserving_fst
      (fun _ ↦ rfl)

end RotSkewEntropy

/-! ### Abramov Entropy Formula for Bounded Positive-Roof Special Semiflows -/

section SpecialSemiflowAbramov

private lemma integral_ceil_sub_unitIco {y : ℝ} (hy : 1 ≤ y) :
    ∫ θ : UnitIco, (⌈y - θ.val⌉₊ : ℝ) ∂unitIcoMeasure = y := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  set n : ℕ := ⌊y⌋₊
  have hn_pos : 1 ≤ n := (Nat.one_le_floor_iff y).mpr hy
  have hn_le : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hn_lt : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  set f : ℝ := y - (n : ℝ)
  have hf0 : 0 ≤ f := by linarith
  have hf1 : f < 1 := by linarith
  let S : Set UnitIco := Subtype.val ⁻¹' Set.Ico 0 f
  have hS_meas : MeasurableSet S := measurable_subtypeVal measurableSet_Ico
  have hfun : (fun θ : UnitIco ↦ (⌈y - θ.val⌉₊ : ℝ)) =
      (fun _ ↦ (n : ℝ)) + S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext θ
    simp only [Pi.add_apply]
    by_cases hθ : θ ∈ S
    · have hθf : θ.val < f := hθ.2
      have hceil : ⌈y - θ.val⌉₊ = n + 1 := by
        apply le_antisymm
        · exact Nat.ceil_le.mpr (by push_cast; linarith [θ.property.1])
        · exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by linarith))
      rw [Set.indicator_of_mem hθ, hceil, Nat.cast_add, Nat.cast_one]
    · have hθf : f ≤ θ.val := by
        by_contra hlt; push Not at hlt; exact hθ ⟨θ.property.1, hlt⟩
      have hceil : ⌈y - θ.val⌉₊ = n := by
        apply le_antisymm
        · exact Nat.ceil_le.mpr (by linarith)
        · have hprev : ((n - 1 : ℕ) : ℝ) < y - θ.val := by
            rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith [θ.property.2]
          have hlt := Nat.lt_ceil.mpr hprev
          omega
      rw [Set.indicator_of_notMem hθ, hceil, add_zero]
  have hfun' : ∀ θ : UnitIco, (⌈y - θ.val⌉₊ : ℝ) = (n : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) θ :=
    fun θ ↦ by simpa [Pi.add_apply] using congrFun hfun θ
  simp_rw [hfun']
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hS_meas),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hS_meas, smul_eq_mul,
    mul_one]
  have hS_real : unitIcoMeasure.real S = f := by
    have hemb : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
      MeasurableEmbedding.subtypeVal measurableSet_Ico
    have himg : Subtype.val '' S = Set.Ico 0 f := by
      ext t
      simp only [Set.mem_image, S, Set.mem_preimage, Set.mem_Ico]
      exact ⟨fun ⟨θ, hθ, ht⟩ ↦ ht ▸ hθ,
        fun ⟨h0, htf⟩ ↦ ⟨⟨t, h0, htf.trans hf1⟩, ⟨h0, htf⟩, rfl⟩⟩
    rw [Measure.real, unitIcoMeasure_def, hemb.comap_apply, himg, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hf0]
  rw [hS_real]; dsimp only [f]; ring

private noncomputable def skyHeight {X : Type*} (roof : X → ℝ) (N : ℕ) (p : X × UnitIco) : ℕ :=
  ⌈roof p.1 * (N : ℝ) - p.2.val⌉₊

private lemma measurable_skyHeight {X : Type*} [MeasurableSpace X] {roof : X → ℝ}
    (hroof : Measurable roof) (N : ℕ) : Measurable (skyHeight roof N) :=
  ((hroof.comp measurable_fst).mul measurable_const |>.sub
    (measurable_subtypeVal.comp measurable_snd)).nat_ceil

private lemma lt_skyHeight_iff {X : Type*} {roof : X → ℝ} {N : ℕ} (hN : 0 < N)
    (x : X) (θ : UnitIco) (j : ℕ) :
    j < skyHeight roof N (x, θ) ↔ ((j : ℝ) + θ.val) * (N : ℝ)⁻¹ < roof x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [skyHeight]
  rw [Nat.lt_ceil, lt_sub_iff_add_lt, ← div_lt_iff₀ hNpos, div_eq_mul_inv]

private lemma skyHeight_pos {X : Type*} {roof : X → ℝ} {τMin : ℝ}
    (hlo : ∀ x, τMin ≤ roof x) {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < τMin)
    (p : X × UnitIco) : 1 ≤ skyHeight roof N p := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, lt_skyHeight_iff hN, Nat.cast_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (0 + p.2.val) * (N : ℝ)⁻¹ < 1 * (N : ℝ)⁻¹ := by
    rw [zero_add]
    exact mul_lt_mul_of_pos_right p.2.property.2 (inv_pos.mpr hNpos)
  rw [one_mul] at h1
  exact h1.trans (hε_lt.trans_le (hlo p.1))

private lemma skyHeight_le {X : Type*} {roof : X → ℝ} {τMax : ℝ}
    (hhi : ∀ x, roof x ≤ τMax) (N : ℕ) (p : X × UnitIco) :
    skyHeight roof N p ≤ ⌈τMax * (N : ℝ)⌉₊ := by
  refine Nat.ceil_mono ?_
  have h1 : roof p.1 * (N : ℝ) ≤ τMax * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (hhi p.1) (Nat.cast_nonneg N)
  linarith [p.2.property.1]

private lemma integral_skyHeight {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {roof : X → ℝ} (hroof : Measurable roof)
    {τMin τMax : ℝ} (hbounds : ∀ x, τMin ≤ roof x ∧ roof x ≤ τMax)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < τMin) :
    ∫ p, (skyHeight roof N p : ℝ) ∂(ν.prod unitIcoMeasure) = (N : ℝ) * ∫ x, roof x ∂ν := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint : Integrable (fun p : X × UnitIco ↦ (skyHeight roof N p : ℝ))
      (ν.prod unitIcoMeasure) :=
    Integrable.of_bound
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_skyHeight hroof N)).aestronglyMeasurable
      (⌈τMax * (N : ℝ)⌉₊ : ℝ) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (skyHeight_le (fun x ↦ (hbounds x).2) N p))
  rw [integral_prod _ hint]
  have hinner (x : X) :
      ∫ θ : UnitIco, (skyHeight roof N (x, θ) : ℝ) ∂unitIcoMeasure = roof x * (N : ℝ) := by
    dsimp only [skyHeight]
    refine integral_ceil_sub_unitIco ?_
    have h1 : (1 : ℝ) < τMin * (N : ℝ) := by
      have := (inv_lt_iff_one_lt_mul₀ hNpos).mp hε_lt; linarith
    have h2 : τMin * (N : ℝ) ≤ roof x * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (hbounds x).1 hNpos.le
    linarith
  simp_rw [hinner, integral_mul_const, mul_comm]

private lemma measurableSet_skyscraperSpace_abr {A : Type*} [MeasurableSpace A]
    {m : A → ℕ} (hm : Measurable m) : MeasurableSet (skyscraperSpace m) :=
  measurableSet_lt measurable_snd (hm.comp measurable_fst)

private lemma skyscraperMap_mem_skyscraperSpace_abr {A : Type*} {S : A → A} {m : A → ℕ}
    (hm_pos : ∀ a, 1 ≤ m a) {p : A × ℕ} :
    skyscraperMap S m p ∈ skyscraperSpace m := by
  rw [skyscraperMap_apply, mem_skyscraperSpace_iff]
  split_ifs with h
  · exact h
  · exact hm_pos _

private noncomputable def skyToSpecialEquiv {X : Type*} [MeasurableSpace X]
    (roof : X → ℝ) {N : ℕ} (hN : 0 < N) :
    skyscraperSpace (skyHeight roof N) ≃ᵐ SpecialPhaseSubtype roof where
  toFun p :=
    ⟨(p.val.1.1, ((p.val.2 : ℝ) + p.val.1.2.val) * (N : ℝ)⁻¹),
      ⟨mul_nonneg (add_nonneg (Nat.cast_nonneg _) p.val.1.2.property.1) (inv_nonneg.mpr
          (Nat.cast_nonneg N)),
        (lt_skyHeight_iff hN p.val.1.1 p.val.1.2 p.val.2).mp p.property⟩⟩
  invFun q :=
    ⟨((q.val.1, ⟨Int.fract (q.val.2 * (N : ℝ)), Int.fract_nonneg _, Int.fract_lt_one _⟩),
      ⌊q.val.2 * (N : ℝ)⌋₊), by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hnn : 0 ≤ q.val.2 * (N : ℝ) := mul_nonneg q.property.1 hNpos.le
        rw [mem_skyscraperSpace_iff, lt_skyHeight_iff hN]
        have hdecomp :
            (⌊q.val.2 * (N : ℝ)⌋₊ : ℝ) + Int.fract (q.val.2 * (N : ℝ)) = q.val.2 * (N : ℝ) := by
          rw [Int.fract, ← Int.natCast_floor_eq_floor hnn]; push_cast; ring
        rw [hdecomp, mul_inv_cancel_right₀ hNpos.ne']
        exact q.property.2⟩
  left_inv p := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    apply Subtype.ext
    have hmul : (((p.val.2 : ℝ) + p.val.1.2.val) * (N : ℝ)⁻¹) * (N : ℝ) =
        (p.val.2 : ℝ) + p.val.1.2.val :=
      inv_mul_cancel_right₀ hNpos.ne' _
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) ?_
    · dsimp only
      rw [hmul, add_comm, Int.fract_add_natCast, Int.fract_eq_self.mpr p.val.1.2.property]
    · dsimp only
      rw [hmul, add_comm, Nat.floor_add_natCast p.val.1.2.property.1, Nat.floor_eq_zero.mpr
          p.val.1.2.property.2,
        zero_add]
  right_inv q := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hnn : 0 ≤ q.val.2 * (N : ℝ) := mul_nonneg q.property.1 hNpos.le
    apply Subtype.ext
    refine Prod.ext rfl ?_
    dsimp only
    have hdecomp : (⌊q.val.2 * (N : ℝ)⌋₊ : ℝ) + Int.fract (q.val.2 * (N : ℝ)) =
        q.val.2 * (N : ℝ) := by
      rw [Int.fract, ← Int.natCast_floor_eq_floor hnn]; push_cast; ring
    rw [hdecomp, mul_inv_cancel_right₀ hNpos.ne']
  measurable_toFun := by
    refine ((measurable_fst.comp (measurable_fst.comp measurable_subtypeVal)).prodMk ?_).subtype_mk
    exact (((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_snd.comp measurable_subtypeVal)).add
      (measurable_subtypeVal.comp (measurable_snd.comp (measurable_fst.comp
        measurable_subtypeVal)))).mul measurable_const
  measurable_invFun := by
    have hmul : Measurable (fun q : SpecialPhaseSubtype roof ↦ q.val.2 * (N : ℝ)) :=
      (measurable_snd.comp measurable_subtypeVal).mul measurable_const
    exact (((measurable_fst.comp measurable_subtypeVal).prodMk
      (measurable_fract.comp hmul).subtype_mk).prodMk hmul.nat_floor).subtype_mk

private lemma skyToSpecialEquiv_semiconj {X : Type*} [MeasurableSpace X]
    (T : X → X) (roof : X → ℝ)
    {τMin : ℝ} (hτMin : 0 < τMin) (hlo : ∀ x, τMin ≤ roof x)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < τMin) :
    let R := rotSkew T (fun x ↦ -(N : ℝ) * roof x)
    let m := skyHeight roof N
    let hm_pos := skyHeight_pos hlo hN hε_lt
    let FS : skyscraperSpace m → skyscraperSpace m := fun p ↦
      ⟨skyscraperMap R m p.val, skyscraperMap_mem_skyscraperSpace_abr hm_pos⟩
    Function.Semiconj (skyToSpecialEquiv roof hN) FS
      (specialSemiflowRestrict T hτMin hlo (inv_nonneg.mpr (Nat.cast_nonneg N))) := by
  intro R m hm_pos FS p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hroof_nn : ∀ x, 0 ≤ roof x := fun x ↦ hτMin.le.trans (hlo x)
  rcases p with ⟨⟨⟨x, θ⟩, j⟩, hp⟩
  set u := ((j : ℝ) + θ.val) * (N : ℝ)⁻¹
  apply Subtype.ext
  change (skyToSpecialEquiv roof hN (FS ⟨((x, θ), j), hp⟩)).val =
    specialSemiflow T roof (N : ℝ)⁻¹ (x, u)
  by_cases hlt : j + 1 < m (x, θ)
  · have hFS : (FS ⟨((x, θ), j), hp⟩).val = ((x, θ), j + 1) := by
      dsimp only [FS]; simp [skyscraperMap_apply, hlt]
    have hu_lt : u + (N : ℝ)⁻¹ < roof x := by
      have h1 := (lt_skyHeight_iff hN x θ (j + 1)).mp hlt
      dsimp only [u]; push_cast at h1; linarith
    have hsp : specialSemiflow T roof (N : ℝ)⁻¹ (x, u) = (x, u + (N : ℝ)⁻¹) := by
      have h0 := specialSemiflow_eq_of_birkhoffSum_bounds T hroof_nn (x := x) (s := u)
        (t := (N : ℝ)⁻¹) (m := 0) (by
          rw [birkhoffSum_zero]; exact add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
            θ.property.1) hε_pos.le) hε_pos.le)
        (by rw [birkhoffSum_one]; exact hu_lt)
      simpa [birkhoffSum_zero] using h0
    rw [hsp]
    change ((FS ⟨((x, θ), j), hp⟩).val.1.1,
      (((FS ⟨((x, θ), j), hp⟩).val.2 : ℝ) + (FS ⟨((x, θ), j), hp⟩).val.1.2.val) * (N : ℝ)⁻¹) =
      (x, u + (N : ℝ)⁻¹)
    rw [hFS]
    refine Prod.ext rfl ?_
    dsimp only [u]; push_cast; ring
  · have hFS : (FS ⟨((x, θ), j), hp⟩).val = (R (x, θ), 0) := by
      dsimp only [FS]; simp [skyscraperMap_apply, hlt]
    have hu_ge : roof x ≤ u + (N : ℝ)⁻¹ := by
      have h1 := (lt_skyHeight_iff hN x θ (j + 1)).not.mp hlt
      push Not at h1
      dsimp only [u]; push_cast at h1; linarith
    have hu_lt_self : u < roof x := (lt_skyHeight_iff hN x θ j).mp hp
    have hu_lt2 : u + (N : ℝ)⁻¹ < birkhoffSum T roof 2 x := by
      rw [birkhoffSum_succ_apply, birkhoffSum_one, Function.iterate_one]
      linarith [hlo (T x)]
    have hsp : specialSemiflow T roof (N : ℝ)⁻¹ (x, u) = (T x, u + (N : ℝ)⁻¹ - roof x) := by
      have h1 := specialSemiflow_eq_of_birkhoffSum_bounds T hroof_nn (x := x) (s := u)
        (t := (N : ℝ)⁻¹) (m := 1) (by rw [birkhoffSum_one]; exact hu_ge) hu_lt2
      simpa [birkhoffSum_one] using h1
    rw [hsp]
    change ((FS ⟨((x, θ), j), hp⟩).val.1.1,
      (((FS ⟨((x, θ), j), hp⟩).val.2 : ℝ) + (FS ⟨((x, θ), j), hp⟩).val.1.2.val) * (N : ℝ)⁻¹) =
      (T x, u + (N : ℝ)⁻¹ - roof x)
    rw [hFS]
    refine Prod.ext rfl ?_
    dsimp only [R, rotSkew_apply, rotAdd_val]
    rw [Nat.cast_zero, zero_add]
    have hval_Ico : (u + (N : ℝ)⁻¹ - roof x) * (N : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg (by linarith) hNpos.le
      · have hdiff : u + (N : ℝ)⁻¹ - roof x < (N : ℝ)⁻¹ := by linarith
        exact (mul_lt_mul_of_pos_right hdiff hNpos).trans_eq (inv_mul_cancel₀ hNpos.ne')
    have hshift : θ.val + -(N : ℝ) * roof x =
        (u + (N : ℝ)⁻¹ - roof x) * (N : ℝ) + (-((j + 1 : ℕ) : ℤ) : ℤ) := by
      dsimp only [u]; push_cast; field_simp [hNpos.ne']; ring
    rw [hshift, Int.fract_add_intCast, Int.fract_eq_self.mpr hval_Ico,
      mul_inv_cancel_right₀ hNpos.ne']

private lemma measurePreserving_skyToSpecialEquiv {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {roof : X → ℝ} (hroof : Measurable roof)
    {τMin τMax : ℝ} (hτMin : 0 < τMin) (hbounds : ∀ x, τMin ≤ roof x ∧ roof x ≤ τMax)
    {N : ℕ} (hN : 0 < N) (hε_lt : (N : ℝ)⁻¹ < τMin) :
    MeasurePreserving (skyToSpecialEquiv roof hN)
      ((skyscraperMeasure (ν.prod unitIcoMeasure) (skyHeight roof N)).comap Subtype.val)
      ((suspensionMeasure ν roof).comap Subtype.val) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let ψ := skyToSpecialEquiv roof hN
  let m := skyHeight roof N
  let μA := ν.prod unitIcoMeasure
  have hm_meas : Measurable m := measurable_skyHeight hroof N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hroof_int : Integrable roof ν :=
    Integrable.of_bound hroof.aestronglyMeasurable τMax (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hτMin.le.trans (hbounds x).1)]; exact (hbounds x).2)
  have hI_pos : 0 < ∫ x, roof x ∂ν := by
    have h1 : τMin ≤ ∫ x, roof x ∂ν := by
      calc τMin = ∫ _x, τMin ∂ν := by simp [probReal_univ]
        _ ≤ ∫ x, roof x ∂ν :=
            integral_mono (integrable_const _) hroof_int fun x ↦ (hbounds x).1
    exact hτMin.trans_le h1
  have hIm_eq : ∫ p, (m p : ℝ) ∂μA = (N : ℝ) * ∫ x, roof x ∂ν :=
    integral_skyHeight hroof hbounds hN hε_lt
  have hemb_sky : MeasurableEmbedding (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ) :=
    MeasurableEmbedding.subtypeVal (measurableSet_skyscraperSpace_abr hm_meas)
  have hemb_sp : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype roof → X × ℝ) :=
    MeasurableEmbedding.subtypeVal (measurableSet_specialPhaseSpace hroof)
  refine ⟨ψ.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply ψ.measurable hE, hemb_sky.comap_apply, hemb_sp.comap_apply]
  set S : Set (X × ℝ) := Subtype.val '' E
  have hS_meas : MeasurableSet S := hemb_sp.measurableSet_image.mpr hE
  have hS_sub : S ⊆ specialPhaseSpace roof := fun q hq ↦ by
    obtain ⟨q', _, rfl⟩ := hq; exact q'.property
  set Tset : Set ((X × UnitIco) × ℕ) := Subtype.val '' (ψ ⁻¹' E)
  have hT_meas : MeasurableSet Tset := hemb_sky.measurableSet_image.mpr (ψ.measurable hE)
  have hT_sub : Tset ⊆ skyscraperSpace m := fun p hp ↦ by
    obtain ⟨p', _, rfl⟩ := hp; exact p'.property
  rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply hT_meas, Set.inter_eq_left.mpr hT_sub,
    suspensionMeasure_apply ν hroof S, Set.inter_eq_left.mpr hS_sub, hIm_eq,
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
      hNpos).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm (ENNReal.ofReal (N : ℝ))⁻¹, mul_assoc,
    ← ENNReal.ofReal_inv_of_pos hI_pos]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hNpos]
  rw [Measure.prod_apply hS_meas, Measure.prod_apply_symm hT_meas, lintegral_count,
    ← ENNReal.tsum_mul_left]
  have hterm (j : ℕ) :
      ENNReal.ofReal (N : ℝ)⁻¹ * μA ((fun p : X × UnitIco ↦ (p, j)) ⁻¹' Tset) =
        ∫⁻ x : X, ENNReal.ofReal (N : ℝ)⁻¹ *
          unitIcoMeasure {θ : UnitIco | (x, ((j : ℝ) + θ.val) * (N : ℝ)⁻¹) ∈ S} ∂ν := by
    have hUj_meas : MeasurableSet ((fun p : X × UnitIco ↦ (p, j)) ⁻¹' Tset) :=
      (measurable_id.prodMk measurable_const) hT_meas
    rw [Measure.prod_apply hUj_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    congr 2
    ext θ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Tset, S, Set.mem_image]
    constructor
    · rintro ⟨p, hpE, hpeq⟩
      refine ⟨ψ p, hpE, ?_⟩
      have h1 : p.val.1 = (x, θ) := congrArg Prod.fst hpeq
      have h2 : p.val.2 = j := congrArg Prod.snd hpeq
      change (p.val.1.1, ((p.val.2 : ℝ) + p.val.1.2.val) * (N : ℝ)⁻¹) = _
      rw [h1, h2]
    · rintro ⟨q, hqE, hqeq⟩
      have hj_mem : ((x, θ), j) ∈ skyscraperSpace m := by
        rw [mem_skyscraperSpace_iff, lt_skyHeight_iff hN]
        have hq2 := q.property.2
        have hq1 : q.val.1 = x := congrArg Prod.fst hqeq
        have hq2' : q.val.2 = ((j : ℝ) + θ.val) * (N : ℝ)⁻¹ := congrArg Prod.snd hqeq
        rwa [hq1, hq2'] at hq2
      refine ⟨⟨((x, θ), j), hj_mem⟩, ?_, rfl⟩
      have hψeq : ψ ⟨((x, θ), j), hj_mem⟩ = q := Subtype.ext hqeq.symm
      change ψ ⟨((x, θ), j), hj_mem⟩ ∈ E
      rwa [hψeq]
  rw [tsum_congr hterm, ← lintegral_tsum fun j ↦ ?_]
  · refine lintegral_congr fun x ↦ ?_
    set Sx : Set ℝ := Prod.mk x ⁻¹' S
    have hSx_meas : MeasurableSet Sx := (measurable_const.prodMk measurable_id) hS_meas
    have hSx_nn : Sx ⊆ Set.Ici 0 := fun u hu ↦ (hS_sub hu).1
    have hslice (j : ℕ) :
        ENNReal.ofReal (N : ℝ)⁻¹ *
            unitIcoMeasure {θ : UnitIco | (x, ((j : ℝ) + θ.val) * (N : ℝ)⁻¹) ∈ S} =
          volume (Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹)) := by
      have hembU : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
        MeasurableEmbedding.subtypeVal measurableSet_Ico
      have himg : Subtype.val '' {θ : UnitIco | (x, ((j : ℝ) + θ.val) * (N : ℝ)⁻¹) ∈ S} =
          (fun t : ℝ ↦ (j : ℝ) + t) ⁻¹' ((fun v : ℝ ↦ (N : ℝ)⁻¹ * v) ⁻¹'
            (Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹))) := by
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
          Set.mem_Ico, Sx, mul_comm (N : ℝ)⁻¹]
        constructor
        · rintro ⟨θ, hθS, rfl⟩
          refine ⟨hθS, ?_, ?_⟩
          · exact mul_le_mul_of_nonneg_right (by linarith [θ.property.1]) hε_pos.le
          · push_cast; exact mul_lt_mul_of_pos_right (by linarith [θ.property.2]) hε_pos
        · rintro ⟨htS, hlo, hhi⟩
          have ht0 : 0 ≤ t := by
            have := (mul_le_mul_iff_left₀ hε_pos).mp hlo; linarith
          have ht1 : t < 1 := by
            push_cast at hhi
            have := (mul_lt_mul_iff_left₀ hε_pos).mp hhi; linarith
          exact ⟨⟨t, ht0, ht1⟩, htS, rfl⟩
      rw [unitIcoMeasure_def, hembU.comap_apply, himg, measure_preimage_add,
        Real.volume_preimage_mul_left hε_pos.ne', inv_inv, abs_of_pos hNpos, ← mul_assoc,
        ← ENNReal.ofReal_mul hε_pos.le, inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one, one_mul]
    simp_rw [hslice]
    have hdisj_j : Pairwise (Function.onFun Disjoint fun j : ℕ ↦
        Sx ∩ Set.Ico ((j : ℝ) * (N : ℝ)⁻¹) (((j + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹)) := by
      intro j₁ j₂ hne
      refine Set.disjoint_left.mpr fun u h1 h2 ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((j₁ + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ (j₂ : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hε_pos.le
        linarith [h1.2.2, h2.2.1]
      · have hle : ((j₂ + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ ≤ (j₁ : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hε_pos.le
        linarith [h2.2.2, h1.2.1]
    rw [← measure_iUnion hdisj_j fun j ↦ hSx_meas.inter measurableSet_Ico]
    congr 1
    ext u
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨_, hu, _⟩; exact hu
    · intro hu
      have hu0 : 0 ≤ u := hSx_nn hu
      refine ⟨⌊u * (N : ℝ)⌋₊, hu, ?_, ?_⟩
      · have h1 := Nat.floor_le (mul_nonneg hu0 hNpos.le)
        calc (⌊u * (N : ℝ)⌋₊ : ℝ) * (N : ℝ)⁻¹ ≤ (u * (N : ℝ)) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 hε_pos.le
          _ = u := mul_inv_cancel_right₀ hNpos.ne' u
      · have h1 := Nat.lt_floor_add_one (u * (N : ℝ))
        push_cast
        calc u = (u * (N : ℝ)) * (N : ℝ)⁻¹ := (mul_inv_cancel_right₀ hNpos.ne' u).symm
          _ < ((⌊u * (N : ℝ)⌋₊ : ℝ) + 1) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_right h1 hε_pos
  · have hmeas_S : MeasurableSet {p : X × UnitIco | (p.1, ((j : ℝ) + p.2.val) * (N : ℝ)⁻¹) ∈ S} :=
      (measurable_fst.prodMk
        ((measurable_const.add (measurable_subtypeVal.comp measurable_snd)).mul
          measurable_const)) hS_meas
    exact (measurable_measure_prodMk_left hmeas_S).const_mul _ |>.aemeasurable

/-- **Abramov's Entropy Formula for Bounded Positive-Roof Special Semiflows**: for any
probability-preserving map `T` on `(X, ν)` and bounded measurable roof `0 < τMin ≤ roof ≤ τMax`,
the time-`1` special semiflow has Kolmogorov–Sinai entropy equal to
`kolmogorovSinaiEntropy T ν / ENNReal.ofReal (∫ x, roof x ∂ν)`. -/
public theorem kolmogorovSinaiEntropy_specialSemiflow_one {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} (hT : MeasurePreserving T ν ν)
    {roof : X → ℝ} (hroof : Measurable roof) {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hbounds : ∀ x, τMin ≤ roof x ∧ roof x ≤ τMax) :
    kolmogorovSinaiEntropy (specialSemiflow T roof 1) (suspensionMeasure ν roof) =
      kolmogorovSinaiEntropy T ν / ENNReal.ofReal (∫ x, roof x ∂ν) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let N : ℕ := ⌊τMin⁻¹⌋₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_lt : (N : ℝ)⁻¹ < τMin := by
    have hgt : τMin⁻¹ < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one τMin⁻¹
    exact (inv_lt_comm₀ hNpos hτMin).mpr hgt
  have hε_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hlo : ∀ x, τMin ≤ roof x := fun x ↦ (hbounds x).1
  have hroof_nn : ∀ x, 0 ≤ roof x := fun x ↦ hτMin.le.trans (hlo x)
  have hroof_int : Integrable roof ν :=
    Integrable.of_bound hroof.aestronglyMeasurable τMax (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hroof_nn x)]; exact (hbounds x).2)
  have hI_pos : 0 < ∫ x, roof x ∂ν := by
    have h1 : τMin ≤ ∫ x, roof x ∂ν := by
      calc τMin = ∫ _x, τMin ∂ν := by simp [probReal_univ]
        _ ≤ ∫ x, roof x ∂ν := integral_mono (integrable_const _) hroof_int hlo
    exact hτMin.trans_le h1
  have _ : IsProbabilityMeasure (suspensionMeasure ν roof) :=
    isProbabilityMeasure_suspensionMeasure ν hroof hroof_int hI_pos hroof_nn
  have hsp_meas : MeasurableSet (specialPhaseSpace roof) := measurableSet_specialPhaseSpace hroof
  have hsp_full : suspensionMeasure ν roof (specialPhaseSpace roof)ᶜ = 0 := by
    rw [suspensionMeasure_apply ν hroof, Set.compl_inter_self, measure_empty, mul_zero]
  have hΦε_mp : MeasurePreserving (specialSemiflow T roof (N : ℝ)⁻¹)
      (suspensionMeasure ν roof) (suspensionMeasure ν roof) :=
    measurePreserving_specialSemiflow_suspensionMeasure hT hroof hτMin hlo hε_pos.le
  have hae_iter : (specialSemiflow T roof (N : ℝ)⁻¹)^[N] =ᵐ[suspensionMeasure ν roof]
      specialSemiflow T roof 1 := by
    refine (ae_iff.mpr hsp_full).mono fun p hp ↦ ?_
    rw [specialSemiflow_iterate_mul T hτMin hlo hp hε_pos.le N, mul_inv_cancel₀ hNpos.ne']
  have hstep1 : kolmogorovSinaiEntropy (specialSemiflow T roof 1) (suspensionMeasure ν roof) =
      (N : ℝ≥0∞) * kolmogorovSinaiEntropy (specialSemiflow T roof (N : ℝ)⁻¹)
        (suspensionMeasure ν roof) := by
    rw [← kolmogorovSinaiEntropy_congr_ae (hΦε_mp.iterate N) hae_iter,
      hΦε_mp.kolmogorovSinaiEntropy_iterate N, nsmul_eq_mul]
  let α : X → ℝ := fun x ↦ -(N : ℝ) * roof x
  have hα : Measurable α := measurable_const.mul hroof
  let R := rotSkew T α
  let μA := ν.prod unitIcoMeasure
  let m := skyHeight roof N
  have hm_meas : Measurable m := measurable_skyHeight hroof N
  have hm_pos : ∀ a, 1 ≤ m a := skyHeight_pos hlo hN hε_lt
  have hm_le : ∀ a, m a ≤ ⌈τMax * (N : ℝ)⌉₊ := skyHeight_le (fun x ↦ (hbounds x).2) N
  have hR_mp : MeasurePreserving R μA μA := measurePreserving_rotSkew hT hα
  have hF_mp : MeasurePreserving (skyscraperMap R m) (skyscraperMeasure μA m)
      (skyscraperMeasure μA m) :=
    measurePreserving_skyscraperMap hR_mp hm_meas hm_pos hm_le
  have _ : IsProbabilityMeasure (skyscraperMeasure μA m) :=
    isProbabilityMeasure_skyscraperMeasure hm_meas hm_pos hm_le
  have hS_meas : MeasurableSet (skyscraperSpace m) := measurableSet_skyscraperSpace_abr hm_meas
  have hS_full : skyscraperMeasure μA m (skyscraperSpace m)ᶜ = 0 := by
    rw [skyscraperMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply hS_meas.compl, Set.compl_inter_self, measure_empty, mul_zero]
  let FS : skyscraperSpace m → skyscraperSpace m := fun p ↦
    ⟨skyscraperMap R m p.val, skyscraperMap_mem_skyscraperSpace_abr hm_pos⟩
  let ΦS := specialSemiflowRestrict T hτMin hlo hε_pos.le
  let μSkyS := (skyscraperMeasure μA m).comap (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ)
  let μSpS := (suspensionMeasure ν roof).comap (Subtype.val : SpecialPhaseSubtype roof → X × ℝ)
  have hemb_sky : MeasurableEmbedding (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ) :=
    MeasurableEmbedding.subtypeVal hS_meas
  have hemb_sp : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype roof → X × ℝ) :=
    MeasurableEmbedding.subtypeVal hsp_meas
  have hFS_mp : MeasurePreserving FS μSkyS μSkyS := by
    have hFS_meas : Measurable FS := (hF_mp.measurable.comp measurable_subtypeVal).subtype_mk
    refine ⟨hFS_meas, hemb_sky.map_injective ?_⟩
    rw [Measure.map_map measurable_subtypeVal hFS_meas,
      show (Subtype.val : skyscraperSpace m → (X × UnitIco) × ℕ) ∘ FS =
        skyscraperMap R m ∘ Subtype.val from rfl,
      ← Measure.map_map hF_mp.measurable measurable_subtypeVal, hemb_sky.map_comap,
      Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS_full), hF_mp.map_eq]
  have hΦS_mp : MeasurePreserving ΦS μSpS μSpS := by
    have hΦS_meas : Measurable ΦS :=
      measurable_specialSemiflowRestrict hT.measurable hroof hτMin hlo hε_pos.le
    refine ⟨hΦS_meas, hemb_sp.map_injective ?_⟩
    rw [Measure.map_map measurable_subtypeVal hΦS_meas,
      show (Subtype.val : SpecialPhaseSubtype roof → X × ℝ) ∘ ΦS =
        specialSemiflow T roof (N : ℝ)⁻¹ ∘ Subtype.val from rfl,
      ← Measure.map_map hΦε_mp.measurable measurable_subtypeVal, hemb_sp.map_comap,
      Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsp_full), hΦε_mp.map_eq]
  have hconj_ent :
      kolmogorovSinaiEntropy (specialSemiflow T roof (N : ℝ)⁻¹) (suspensionMeasure ν roof) =
        kolmogorovSinaiEntropy (skyscraperMap R m) (skyscraperMeasure μA m) := by
    rw [← kolmogorovSinaiEntropy_restrict_subtype hsp_meas hsp_full hΦε_mp
          (fun _ hp ↦ specialSemiflow_mem_specialPhaseSpace T hτMin hlo hε_pos.le hp),
        ← kolmogorovSinaiEntropy_restrict_subtype hS_meas hS_full hF_mp
          (fun _ _ ↦ skyscraperMap_mem_skyscraperSpace_abr hm_pos)]
    exact (hFS_mp.kolmogorovSinaiEntropy_congr_equiv hΦS_mp
      (measurePreserving_skyToSpecialEquiv hroof hτMin hbounds hN hε_lt)
      (skyToSpecialEquiv_semiconj T roof hτMin hlo hN hε_lt)).symm
  rw [hstep1, hconj_ent, kolmogorovSinaiEntropy_skyscraperMap hR_mp hm_meas hm_pos hm_le,
    kolmogorovSinaiEntropy_rotSkew hT hα, integral_skyHeight hroof hbounds hN hε_lt,
    ENNReal.ofReal_mul hNpos.le, ENNReal.ofReal_natCast, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hN.ne')) (Or.inl (ENNReal.natCast_ne_top N)),
    ← mul_assoc, mul_comm (N : ℝ≥0∞) (kolmogorovSinaiEntropy T ν), mul_assoc,
    ← mul_assoc (N : ℝ≥0∞), ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne')
      (ENNReal.natCast_ne_top N), one_mul, div_eq_mul_inv]

end SpecialSemiflowAbramov

end Dynamics

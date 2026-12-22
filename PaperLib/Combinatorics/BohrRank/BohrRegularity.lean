module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Compact Arithmetic Regularity via Finite Character-Cut Partitions

This module builds on `PaperLib.Combinatorics.BohrRank.Basic` and
`PaperLib.Combinatorics.BohrRank.CompactConvolution` to prove a compact-group arithmetic
regularity decomposition under standard Lean axioms:
1. **Circle arc bins and arc-rotation translation stability** on `UnitAddCircle` / `Circle`.
2. **Finite character-cut cell averages** (`TopologicalAddGroup.charCellAvg`), exact refinement
   Pythagoras, Fourier energy increment, and $L^1$ translation stability on Bohr sets.
3. **Compact arithmetic regularity decomposition** (`f = f_str + f_sml + f_unf`) with universal
   tower-type rank and modulus bounds depending only on the error parameters.

## Main declarations

- `TopologicalAddGroup.circleBin`, `TopologicalAddGroup.circleBin_def`,
  `TopologicalAddGroup.circleBin_val`, `TopologicalAddGroup.measurable_circleBin`,
  `TopologicalAddGroup.circleBin_eq_of_dvd`,
  `TopologicalAddGroup.norm_homeomorphCircle_sub_le_of_circleBin_eq`,
  `TopologicalAddGroup.measureReal_circleBin_translate_ne_le`:
  equal-arc partition of `UnitAddCircle`, refinement, chord diameter, and arc-rotation lemma.
- `TopologicalAddGroup.charCellKey`, `TopologicalAddGroup.charCellKey_def`,
  `TopologicalAddGroup.charCellKey_apply`, `TopologicalAddGroup.charCellAvg`,
  `TopologicalAddGroup.charCellAvg_def`, `TopologicalAddGroup.measurable_charCellAvg`,
  `TopologicalAddGroup.charCellAvg_mem_Icc`, `TopologicalAddGroup.integral_charCellAvg`,
  `TopologicalAddGroup.integral_sq_charCellAvg_sub`,
  `TopologicalAddGroup.integral_sq_charCellAvg_gt_of_norm_haarFourierCoeff_ge`,
  `TopologicalAddGroup.integral_abs_charCellAvg_translate_sub_le`:
  character-cut partition averages, Pythagoras, Fourier increment, and $L^1$ shift stability.
- `TopologicalAddGroup.exists_charCellAvg_uniform`,
  `TopologicalAddGroup.exists_bohr_regularity_decomp`:
  inner uniformization loop and outer compact arithmetic regularity decomposition.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ComplexConjugate ENNReal Pointwise Topology

namespace TopologicalAddGroup

/-! ### 1. Circle Arc Bins and the Arc-Rotation Translation Lemma -/

section CircleBins

private def unitCoord (u : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 u).val

private lemma unitCoord_mem_Ico (u : UnitAddCircle) : unitCoord u ∈ Set.Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 u).property
  simpa only [unitCoord, zero_add] using h

private lemma coe_unitCoord (u : UnitAddCircle) : ((unitCoord u : ℝ) : UnitAddCircle) = u :=
  AddCircle.coe_equivIco

private lemma unitCoord_coe_of_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    unitCoord (x : UnitAddCircle) = x := by
  have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hx
  simpa [unitCoord] using congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hx')

private lemma measurable_unitCoord : Measurable unitCoord :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

private lemma homeomorphCircle_coe (x : ℝ) :
    AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (x : UnitAddCircle) =
      Circle.exp (2 * Real.pi * x) := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

private lemma homeomorphCircle_symm_mul (a b : Circle) :
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (a * b) =
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm a +
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm b := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  apply e.injective
  rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
    ← AddCircle.homeomorphCircle_apply one_ne_zero (e.symm a),
    ← AddCircle.homeomorphCircle_apply one_ne_zero (e.symm b),
    e.apply_symm_apply, e.apply_symm_apply]

private lemma homeomorphCircle_symm_zpow (a : Circle) (k : ℤ) :
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (a ^ k) =
      k • (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm a := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  apply e.injective
  rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
    ← AddCircle.homeomorphCircle_apply one_ne_zero (e.symm a), e.apply_symm_apply]

private lemma norm_circleExp_sub_circleExp_le (α β : ℝ) :
    ‖(Circle.exp α : ℂ) - (Circle.exp β : ℂ)‖ ≤ |α - β| := by
  have hfac : (Circle.exp α : ℂ) - (Circle.exp β : ℂ) =
      (Circle.exp β : ℂ) * ((Circle.exp (α - β) : ℂ) - 1) := by
    rw [mul_sub, mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel]
  rw [hfac, norm_mul, Circle.norm_coe, one_mul, Circle.coe_exp,
    mul_comm ((α - β : ℝ) : ℂ) Complex.I]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

/-- Equal-arc partition of `UnitAddCircle = ℝ / ℤ` into `M` half-open intervals
`[j / M, (j + 1) / M)` for `0 < M`. -/
def circleBin (M : ℕ) (hM : 0 < M) (u : UnitAddCircle) : Fin M :=
  ⟨⌊(M : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).val⌋₊,
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (unitCoord_mem_Ico u).1)).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM) (unitCoord_mem_Ico u).2)⟩

/-- Definitional unfolding of `TopologicalAddGroup.circleBin`. -/
theorem circleBin_def (M : ℕ) (hM : 0 < M) (u : UnitAddCircle) :
    circleBin M hM u =
      ⟨⌊(M : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).val⌋₊,
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M)
            (AddCircle.equivIco (1 : ℝ) 0 u).property.1)).mpr
          (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM)
            (by simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 u).property.2))⟩ := by
  rfl

/-- Natural-number value of `circleBin M hM u`. -/
@[simp, grind =]
theorem circleBin_val (M : ℕ) (hM : 0 < M) (u : UnitAddCircle) :
    (circleBin M hM u : ℕ) = ⌊(M : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 u).val⌋₊ := by
  rfl

/-- Measurability of `circleBin M hM`. -/
theorem measurable_circleBin (M : ℕ) (hM : 0 < M) : Measurable (circleBin M hM) := by
  intro s _
  have hpre : circleBin M hM ⁻¹' s =
      ⋃ j ∈ s, {u : UnitAddCircle | ⌊(M : ℝ) * unitCoord u⌋₊ = j.val} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred]
    refine ⟨fun hu ↦ ⟨circleBin M hM u, hu, rfl⟩, ?_⟩
    rintro ⟨j, hj, hval⟩
    rwa [show circleBin M hM u = j from Fin.ext hval]
  rw [hpre]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite s) fun j _ ↦
    (Nat.measurable_floor.comp (measurable_const.mul measurable_unitCoord))
      (measurableSet_singleton j.val)

/-- Exact refinement property: if `M₁ ∣ M₂`, equality in `circleBin M₂` implies equality in
`circleBin M₁`. -/
theorem circleBin_eq_of_dvd {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂)
    {u v : UnitAddCircle} (h : circleBin M₂ hM₂ u = circleBin M₂ hM₂ v) :
    circleBin M₁ hM₁ u = circleBin M₁ hM₁ v := by
  rcases hdvd with ⟨d, rfl⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_left hM₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hval : ⌊((M₁ * d : ℕ) : ℝ) * unitCoord u⌋₊ = ⌊((M₁ * d : ℕ) : ℝ) * unitCoord v⌋₊ :=
    congrArg Fin.val h
  set k := ⌊((M₁ * d : ℕ) : ℝ) * unitCoord u⌋₊
  have hdiv : ∀ {x : ℝ}, 0 ≤ x → (k : ℝ) ≤ ((M₁ * d : ℕ) : ℝ) * x →
      ((M₁ * d : ℕ) : ℝ) * x < (k : ℝ) + 1 → ⌊(M₁ : ℝ) * x⌋₊ = k / d := by
    intro x hx hlo hhi
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hx)]
    have hlo' : (k : ℝ) / d ≤ (M₁ : ℝ) * x := by
      rw [div_le_iff₀ hd_pos]; push_cast at hlo; linarith
    have hhi' : (M₁ : ℝ) * x < ((k : ℝ) + 1) / d := by
      rw [lt_div_iff₀ hd_pos]; push_cast at hhi; linarith
    have hq_le : ((k / d : ℕ) : ℝ) ≤ (k : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le k d : (k / d) * d ≤ k)
    have hq_lt : ((k : ℝ) + 1) / d ≤ ((k / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hd_pos]
      have hkd : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
      have hmod : k % d + 1 ≤ d := Nat.mod_lt k hd
      exact_mod_cast (by nlinarith : k + 1 ≤ (k / d + 1) * d)
    exact ⟨hq_le.trans hlo', hhi'.trans_le hq_lt⟩
  have h0u := mul_nonneg (Nat.cast_nonneg (M₁ * d)) (unitCoord_mem_Ico u).1
  have h0v := mul_nonneg (Nat.cast_nonneg (M₁ * d)) (unitCoord_mem_Ico v).1
  have hv1 : (k : ℝ) ≤ ((M₁ * d : ℕ) : ℝ) * unitCoord v := by
    rw [show k = ⌊((M₁ * d : ℕ) : ℝ) * unitCoord v⌋₊ from hval]; exact Nat.floor_le h0v
  have hv2 : ((M₁ * d : ℕ) : ℝ) * unitCoord v < (k : ℝ) + 1 := by
    rw [show k = ⌊((M₁ * d : ℕ) : ℝ) * unitCoord v⌋₊ from hval]; exact Nat.lt_floor_add_one _
  exact Fin.ext ((hdiv (unitCoord_mem_Ico u).1 (Nat.floor_le h0u) (Nat.lt_floor_add_one _)).trans
    (hdiv (unitCoord_mem_Ico v).1 hv1 hv2).symm)

/-- Two points of `UnitAddCircle` in the same `M`-bin have complex circle images at chord distance
at most `2 * π / M`. -/
theorem norm_homeomorphCircle_sub_le_of_circleBin_eq {M : ℕ} (hM : 0 < M)
    {u v : UnitAddCircle} (h : circleBin M hM u = circleBin M hM v) :
    ‖(AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) u : ℂ) -
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) v : ℂ)‖ ≤
      2 * Real.pi / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hu : AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) u =
      Circle.exp (2 * Real.pi * unitCoord u) := by
    conv_lhs => rw [← coe_unitCoord u, homeomorphCircle_coe]
  have hv : AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) v =
      Circle.exp (2 * Real.pi * unitCoord v) := by
    conv_lhs => rw [← coe_unitCoord v, homeomorphCircle_coe]
  rw [hu, hv]
  have hfl : ⌊(M : ℝ) * unitCoord u⌋₊ = ⌊(M : ℝ) * unitCoord v⌋₊ := congrArg Fin.val h
  have hu_lo := Nat.floor_le (mul_nonneg hM_pos.le (unitCoord_mem_Ico u).1)
  have hu_hi := Nat.lt_floor_add_one ((M : ℝ) * unitCoord u)
  have hv_lo := Nat.floor_le (mul_nonneg hM_pos.le (unitCoord_mem_Ico v).1)
  have hv_hi := Nat.lt_floor_add_one ((M : ℝ) * unitCoord v)
  rw [← hfl] at hv_lo hv_hi
  have hdiff_mul : |(M : ℝ) * (unitCoord u - unitCoord v)| ≤ 1 := by
    rw [mul_sub]; exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
  rw [abs_mul, abs_of_pos hM_pos] at hdiff_mul
  have hdiff : |unitCoord u - unitCoord v| ≤ 1 / (M : ℝ) := (le_div_iff₀' hM_pos).mpr hdiff_mul
  refine (norm_circleExp_sub_circleExp_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  exact (mul_le_mul_of_nonneg_left hdiff Real.two_pi_pos.le).trans_eq (by ring)

private lemma measureReal_preimage_unitCoord_Ico_le {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (γ : PontryaginDual (Multiplicative K)) (y : K) {t a b : ℝ}
    (ht_eq : (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
      (γ (Multiplicative.ofAdd y)) = (t : UnitAddCircle))
    (ht_ne : t ≠ 0) (habs_lt : |t| < 1) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hlen : b - a = |t|) :
    (addHaarProb K).real
        {z : K | unitCoord ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
          (γ (Multiplicative.ofAdd z))) ∈ Set.Ico a b} ≤ 2 * |t| := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let coordChar : K → UnitAddCircle := fun z ↦ e.symm (γ (Multiplicative.ofAdd z))
  let S0 : Set K := {z : K | unitCoord (coordChar z) ∈ Set.Ico a b}
  have hcoordChar_meas : Measurable coordChar :=
    e.symm.continuous.measurable.comp
      ((map_continuous γ).measurable.comp continuous_ofAdd.measurable)
  have hS0_meas : MeasurableSet S0 :=
    measurableSet_Ico.preimage (measurable_unitCoord.comp hcoordChar_meas)
  let q : ℕ := ⌊1 / |t|⌋₊
  have hq_pos : 0 < q := Nat.floor_pos.mpr ((one_lt_div (abs_pos.mpr ht_ne)).mpr habs_lt).le
  have hq_pos_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hq_mul_le : (q : ℝ) * |t| ≤ 1 :=
    (le_div_iff₀ (abs_pos.mpr ht_ne)).mp (Nat.floor_le (one_div_pos.mpr (abs_pos.mpr ht_ne)).le)
  have h1_div_q : 1 / (q : ℝ) ≤ 2 * |t| := by
    have hlt : 1 / |t| < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2q : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq_pos
      linarith
    have h1 : 1 ≤ 2 * (q : ℝ) * |t| := (div_le_iff₀ (abs_pos.mpr ht_ne)).mp (hlt.le.trans h2q)
    rw [div_le_iff₀ hq_pos_r]; linarith
  let I : Fin q → Set ℝ := fun k ↦ Set.Ico (a + (k : ℝ) * t) (b + (k : ℝ) * t)
  let J : Fin q → Set UnitAddCircle := fun k ↦ ((↑) : ℝ → UnitAddCircle) '' I k
  let S : Fin q → Set K := fun k ↦ coordChar ⁻¹' J k
  have hS_eq : ∀ k : Fin q, S k = (fun z ↦ z - (k : ℤ) • y) ⁻¹' S0 := fun k ↦ by
    ext z
    have hshift : coordChar (z - (k : ℤ) • y) = coordChar z - (k : ℤ) • (t : UnitAddCircle) := by
      simp only [coordChar, e, sub_eq_add_neg, ofAdd_add, ofAdd_neg, ofAdd_zsmul, map_mul, map_inv,
        map_zpow]
      rw [homeomorphCircle_symm_mul, ← zpow_neg, homeomorphCircle_symm_zpow, ← ht_eq, neg_smul]
    have hJ_iff : ∀ u : UnitAddCircle, u ∈ J k ↔ unitCoord (u - (k : ℤ) • (t : UnitAddCircle)) ∈
        Set.Ico a b := fun u ↦ by
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro ⟨x, ⟨hx1, hx2⟩, hxu⟩
        have hsub : u - (k : ℤ) • (t : UnitAddCircle) =
            ((x - (k : ℝ) * t : ℝ) : UnitAddCircle) := by
          rw [← hxu, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub, zsmul_eq_mul, Int.cast_natCast]
        rw [hsub, unitCoord_coe_of_mem ⟨by linarith, by linarith⟩]; exact ⟨by linarith, by linarith⟩
      · refine ⟨unitCoord (u - (k : ℤ) • (t : UnitAddCircle)) + (k : ℝ) * t,
          ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        rw [AddCircle.coe_add, coe_unitCoord,
          show ((k : ℝ) * t : ℝ) = ((k : ℕ) : ℤ) • t by simp [zsmul_eq_mul],
          AddCircle.coe_zsmul, sub_add_cancel]
    change coordChar z ∈ J k ↔ z - (k : ℤ) • y ∈ S0
    rw [hJ_iff, ← hshift]; rfl
  have hJ_disj : Pairwise (Disjoint on J) := by
    let L : ℝ := if 0 ≤ t then a else b - 1
    have hI_sub : ∀ k : Fin q, I k ⊆ Set.Ico L (L + 1) := fun k x hx ↦ by
      have hk1 : ((k : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      rcases le_or_gt 0 t with ht0 | ht0
      · have habs : |t| = t := abs_of_nonneg ht0
        simp only [L, ht0, ↓reduceIte]
        have hk0 : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
        exact ⟨by linarith [hx.1], hx.2.trans_le (by nlinarith)⟩
      · have habs : |t| = -t := abs_of_neg ht0
        simp only [L, not_le.mpr ht0, ↓reduceIte]
        have hk0 : (k : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht0.le
        exact ⟨(by nlinarith : b - 1 ≤ a + (k : ℝ) * t).trans hx.1, hx.2.trans_le (by linarith)⟩
    have hI_disj : Pairwise (Disjoint on I) := fun k₁ k₂ hne ↦ by
      dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro x hx₁ hx₂
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ k₁ hne.symm hx₂ hx₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      have hk12 : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
      rcases le_or_gt 0 t with ht0 | ht0
      · have : b + (k₁ : ℝ) * t = a + ((k₁ : ℝ) + 1) * t := by linarith [abs_of_nonneg ht0]
        nlinarith [hx₁.2, hx₂.1]
      · have : b + (k₂ : ℝ) * t = a + ((k₂ : ℝ) - 1) * t := by linarith [abs_of_neg ht0]
        nlinarith [hx₁.1, hx₂.2]
    intro k₁ k₂ hne; dsimp only [Function.onFun]
    rw [Set.disjoint_left]; rintro u ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx21⟩
    have hinj : x₁ = x₂ := by
      have e1 := congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (hI_sub k₁ hx₁))
      have e2 := congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (hI_sub k₂ hx₂))
      dsimp only at e1 e2
      rw [← e1, ← e2, hx21]
    exact (hI_disj hne).le_bot ⟨hx₁, hinj ▸ hx₂⟩
  have hS_disj : Pairwise (Disjoint on S) := fun k₁ k₂ hne ↦ (hJ_disj hne).preimage coordChar
  have hS_meas : ∀ k : Fin q, MeasurableSet (S k) := fun k ↦ by
    rw [hS_eq k]; exact hS0_meas.preimage (continuous_id.sub continuous_const).measurable
  have hS_val : ∀ k : Fin q, addHaarProb K (S k) = addHaarProb K S0 := fun k ↦ by
    rw [hS_eq k]
    simpa only [sub_eq_add_neg] using
      measure_preimage_add_right (addHaarProb K) (-((k : ℤ) • y)) S0
  have hmul_le : (q : ℝ≥0∞) * addHaarProb K S0 ≤ 1 := calc
    (q : ℝ≥0∞) * addHaarProb K S0 = ∑ k : Fin q, addHaarProb K (S k) := by
      simp_rw [hS_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = addHaarProb K (⋃ k : Fin q, S k) := by
      have hbi := measure_biUnion_finset (μ := addHaarProb K) (s := Finset.univ)
        (f := S) (fun i _ j _ hij ↦ hS_disj hij) (fun k _ ↦ hS_meas k)
      simpa using hbi.symm
    _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hreal_le : (q : ℝ) * (addHaarProb K).real S0 ≤ 1 := by
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top hmul_le
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hto
  exact ((le_div_iff₀' hq_pos_r).mpr hreal_le).trans h1_div_q

/-- **Arc-rotation translation lemma**: for any continuous character `γ` on a compact Borel
additive abelian group `K`, any `y : K`, and any `M > 0`, shifting by `y` changes `circleBin M`
at most on a set of Haar probability `2 * M * ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖`. -/
theorem measureReal_circleBin_translate_ne_le {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (γ : PontryaginDual (Multiplicative K)) (y : K) {M : ℕ} (hM : 0 < M) :
    (addHaarProb K).real
        {z : K |
          circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
            (γ (Multiplicative.ofAdd (z + y)))) ≠
          circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
            (γ (Multiplicative.ofAdd z)))} ≤
      2 * (M : ℝ) * ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖ := by
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  let Dset : Set K := {z : K |
    circleBin M hM (e.symm (γ (Multiplicative.ofAdd (z + y)))) ≠
    circleBin M hM (e.symm (γ (Multiplicative.ofAdd z)))}
  change (addHaarProb K).real Dset ≤ _
  by_cases hbig : 1 / 2 ≤ ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖
  · have hprob : (addHaarProb K).real Dset ≤ 1 :=
      (measureReal_mono (Set.subset_univ Dset)).trans_eq (by simp [Measure.real])
    nlinarith
  let w : Circle := γ (Multiplicative.ofAdd y)
  let θ : ℝ := Complex.arg (w : ℂ)
  let t : ℝ := θ / (2 * Real.pi)
  have hw_exp : Circle.exp θ = w := Circle.exp_arg w
  have ht_eq : e.symm w = (t : UnitAddCircle) := by
    apply e.injective; rw [e.apply_symm_apply, homeomorphCircle_coe]
    exact hw_exp.symm.trans (congrArg Circle.exp (by simp [t]; field_simp [Real.two_pi_pos.ne']))
  have hθ_abs : |θ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hnorm_w : 4 * |t| ≤ ‖(w : ℂ) - 1‖ := by
    have hw_coe : (w : ℂ) = Complex.exp (Complex.I * θ) := by
      rw [← hw_exp, Circle.coe_exp, mul_comm]
    rw [hw_coe, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    have hjordan : 2 / Real.pi * |θ / 2| ≤ |Real.sin (θ / 2)| := by
      have hdiv_le : |θ / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right hθ_abs zero_le_two
      have hsin := Real.mul_le_sin (abs_nonneg (θ / 2)) hdiv_le
      rcases le_or_gt 0 θ with hθ0 | hθ0
      · have h1 : 0 ≤ θ / 2 := by linarith
        have hsin0 : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [abs_of_nonneg hθ0])
        simpa [abs_of_nonneg h1, abs_of_nonneg hsin0] using hsin
      · have h1 : 0 ≤ -(θ / 2) := by linarith
        have hsin_neg : 0 ≤ Real.sin (-(θ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [abs_of_neg hθ0])
        rw [abs_of_neg (by linarith : θ / 2 < 0)] at hsin ⊢
        rwa [← abs_neg (Real.sin (θ / 2)), ← Real.sin_neg, abs_of_nonneg hsin_neg]
    have hleft : 4 * |t| = 2 * (2 / Real.pi * |θ / 2|) := by
      simp only [t, abs_div, abs_two, abs_of_pos Real.two_pi_pos]
      field_simp [Real.pi_pos.ne']
      ring
    linarith
  have hlt_half : ‖(w : ℂ) - 1‖ < 1 / 2 := not_le.mp hbig
  have ht_abs_lt : |t| < 1 / 8 := by linarith
  rcases eq_or_ne t 0 with ht0 | ht_ne
  · have hzero : (γ (Multiplicative.ofAdd y) : Circle) = 1 := by
      change w = 1
      rw [← hw_exp, show θ = 0 from (div_eq_zero_iff.mp ht0).resolve_right Real.two_pi_pos.ne',
        Circle.exp_zero]
    have hempty : Dset = ∅ := by
      ext z; simp only [Dset, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_not]
      rw [ofAdd_add, map_mul, show γ (Multiplicative.ofAdd y) = 1 from hzero, mul_one]
    rw [hempty, measureReal_empty]; positivity
  by_cases hbig_t : 1 / (M : ℝ) ≤ |t|
  · have hprob : (addHaarProb K).real Dset ≤ 1 :=
      (measureReal_mono (Set.subset_univ Dset)).trans_eq (by simp [Measure.real])
    have h4 : 4 / (M : ℝ) ≤ ‖(w : ℂ) - 1‖ :=
      (mul_le_mul_of_nonneg_left hbig_t (by norm_num)).trans hnorm_w |>.trans_eq' (by ring)
    have h8 : 8 ≤ 2 * (M : ℝ) * ‖(w : ℂ) - 1‖ := by
      have := mul_le_mul_of_nonneg_left h4 hM_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
    exact hprob.trans (by linarith)
  have ht_lt_invM : |t| < 1 / (M : ℝ) := not_le.mp hbig_t
  let a : Fin M → ℝ := fun j ↦ if 0 < t then ((j : ℝ) + 1) / M - t else (j : ℝ) / M
  let b : Fin M → ℝ := fun j ↦ if 0 < t then ((j : ℝ) + 1) / M else (j : ℝ) / M + (-t)
  let S : Fin M → Set K := fun j ↦
    {z : K | unitCoord (e.symm (γ (Multiplicative.ofAdd z))) ∈ Set.Ico (a j) (b j)}
  have hS_sub : Dset ⊆ ⋃ j : Fin M, S j := by
    intro z hz; rw [Set.mem_ofPred] at hz
    let u := e.symm (γ (Multiplicative.ofAdd z))
    let j := circleBin M hM u
    have hxj : (j : ℝ) / M ≤ unitCoord u ∧ unitCoord u < ((j : ℝ) + 1) / M := by
      have h0 : 0 ≤ (M : ℝ) * unitCoord u := mul_nonneg hM_pos.le (unitCoord_mem_Ico u).1
      rw [div_le_iff₀' hM_pos, lt_div_iff₀' hM_pos]
      exact ⟨(Nat.floor_le h0 : ((j : ℕ) : ℝ) ≤ (M : ℝ) * unitCoord u), Nat.lt_floor_add_one _⟩
    have hj_lt : ((j : ℝ) + 1) / M ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hushift : e.symm (γ (Multiplicative.ofAdd (z + y))) = u + (t : UnitAddCircle) := by
      rw [ofAdd_add, map_mul, homeomorphCircle_symm_mul]; exact congrArg (u + ·) ht_eq
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [S, Set.mem_ofPred, a, b]
    have hbin_eq : ∀ {hmem : unitCoord u + t ∈ Set.Ico (0 : ℝ) 1},
        (j : ℝ) / M ≤ unitCoord u + t → unitCoord u + t < ((j : ℝ) + 1) / M →
        circleBin M hM (u + (t : UnitAddCircle)) = j := fun {hmem} hlo hhi ↦ by
      have huc : unitCoord (u + (t : UnitAddCircle)) = unitCoord u + t := by
        conv_lhs => rw [← coe_unitCoord u, ← AddCircle.coe_add]
        exact unitCoord_coe_of_mem hmem
      apply Fin.ext; simp only [circleBin_val]; change ⌊(M : ℝ) * unitCoord _⌋₊ = _
      rw [huc, Nat.floor_eq_iff (mul_nonneg hM_pos.le hmem.1)]
      exact ⟨(div_le_iff₀' hM_pos).mp hlo, (lt_div_iff₀' hM_pos).mp hhi⟩
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · simp only [not_lt.mpr ht_neg.le, ↓reduceIte, Set.mem_Ico]; refine ⟨hxj.1, ?_⟩
      by_contra hge; push Not at hge
      have hmem : unitCoord u + t ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by have : 0 ≤ (j : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hM_pos.le; linarith,
          (by linarith [hxj.2, ht_neg] : unitCoord u + t < ((j : ℝ) + 1) / M).trans_le hj_lt⟩
      exact hz (hushift ▸ hbin_eq (hmem := hmem) (by linarith) (by linarith [hxj.2]))
    · simp only [ht_pos, ↓reduceIte, Set.mem_Ico]; refine ⟨?_, hxj.2⟩
      by_contra hlt; push Not at hlt
      have hmem : unitCoord u + t ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨add_nonneg (unitCoord_mem_Ico u).1 ht_pos.le, by linarith⟩
      exact hz (hushift ▸ hbin_eq (hmem := hmem) (by linarith [hxj.1]) (by linarith))
  have hS_bound : ∀ j : Fin M, (addHaarProb K).real (S j) ≤ 2 * |t| := fun j ↦ by
    have hj_pos : 1 / (M : ℝ) ≤ ((j : ℝ) + 1) / M :=
      div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (j : ℕ) by positivity]) hM_pos.le
    have hj_le1 : ((j : ℝ) + 1) / M ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have ha0 : 0 ≤ a j := by simp only [a, not_lt.mpr ht_neg.le, ↓reduceIte]; positivity
      have hb1 : b j ≤ 1 := by
        simp only [b, not_lt.mpr ht_neg.le, ↓reduceIte]
        have habs : -t < 1 / (M : ℝ) := by rwa [← abs_of_neg ht_neg]
        linarith [show (j : ℝ) / M + 1 / M ≤ 1 by
          rw [show (j : ℝ) / M + 1 / M = ((j : ℝ) + 1) / M by ring]; exact hj_le1]
      have hlen : b j - a j = |t| := by
        simp only [a, b, not_lt.mpr ht_neg.le, ↓reduceIte, abs_of_neg ht_neg]; ring
      exact measureReal_preimage_unitCoord_Ico_le γ y ht_eq ht_ne (by linarith) ha0 hb1 hlen
    · have ha0 : 0 ≤ a j := by
        simp only [a, ht_pos, ↓reduceIte]
        have habs : t < 1 / (M : ℝ) := by rwa [← abs_of_pos ht_pos]
        linarith
      have hb1 : b j ≤ 1 := by simp only [b, ht_pos, ↓reduceIte]; exact hj_le1
      have hlen : b j - a j = |t| := by
        simp only [a, b, ht_pos, ↓reduceIte, abs_of_pos ht_pos]; ring
      exact measureReal_preimage_unitCoord_Ico_le γ y ht_eq ht_ne (by linarith) ha0 hb1 hlen
  have hsum_le : (addHaarProb K).real Dset ≤ ∑ j : Fin M, (addHaarProb K).real (S j) :=
    (measureReal_mono hS_sub).trans (measureReal_iUnion_fintype_le S)
  have hfin_le : ∑ j : Fin M, (addHaarProb K).real (S j) ≤ 2 * (M : ℝ) * |t| := calc
    ∑ j : Fin M, (addHaarProb K).real (S j) ≤ ∑ _j : Fin M, 2 * |t| :=
      Finset.sum_le_sum fun j _ ↦ hS_bound j
    _ = 2 * (M : ℝ) * |t| := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2t : 2 * |t| ≤ 2 * ‖(w : ℂ) - 1‖ := by linarith [abs_nonneg t]
  exact hsum_le.trans (hfin_le.trans (by
    calc 2 * (M : ℝ) * |t| = (M : ℝ) * (2 * |t|) := by ring
      _ ≤ (M : ℝ) * (2 * ‖(w : ℂ) - 1‖) := mul_le_mul_of_nonneg_left h2t hM_pos.le
      _ = 2 * (M : ℝ) * ‖(w : ℂ) - 1‖ := by ring))

end CircleBins

/-! ### 2. Finite Character-Cut Partitions and Cell Averages -/

section CharCellAvg

section CharCellKey

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K]

/-- Cell key of `x : K` under the character-cut partition `𝒫(Λ, M)`: the `Λ`-tuple of
`M`-bins of `γ(x)` for `γ ∈ Λ`. -/
def charCellKey (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (x : K) : Λ → Fin M := fun γ ↦
  circleBin M hM
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (γ.val (Multiplicative.ofAdd x)))

/-- Definitional unfolding of `TopologicalAddGroup.charCellKey`. -/
theorem charCellKey_def (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (x : K) :
    charCellKey Λ M hM x = fun γ ↦ circleBin M hM
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        (γ.val (Multiplicative.ofAdd x))) := by rfl

/-- Coordinate evaluation of `TopologicalAddGroup.charCellKey`. -/
@[simp, grind =]
theorem charCellKey_apply (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (x : K) (γ : Λ) :
    charCellKey Λ M hM x γ = circleBin M hM
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        (γ.val (Multiplicative.ofAdd x))) := by rfl

private def charCell (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (c : Λ → Fin M) : Set K := {x : K | charCellKey Λ M hM x = c}

private lemma measurableSet_charCell [MeasurableSpace K] [BorelSpace K]
    (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (c : Λ → Fin M) : MeasurableSet (charCell Λ M hM c) := by
  have heq : charCell Λ M hM c = ⋂ γ : Λ, {x : K | charCellKey Λ M hM x γ = c γ} := by
    ext x; simp [charCell, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun γ ↦ ((measurable_circleBin M hM).comp
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.measurable.comp
      ((map_continuous γ.val).measurable.comp continuous_ofAdd.measurable)))
    (measurableSet_singleton (c γ))

end CharCellKey

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private def charCellVal (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (f : K → ℝ) (c : Λ → Fin M) : ℝ :=
  if (addHaarProb K).real (charCell Λ M hM c) = 0 then 0
  else (∫ y in charCell Λ M hM c, f y ∂(addHaarProb K)) /
    (addHaarProb K).real (charCell Λ M hM c)

/-- Conditional expectation (cell average) of `f : K → ℝ` over the finite character-cut partition
`𝒫(Λ, M)`. -/
def charCellAvg (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (f : K → ℝ) (x : K) : ℝ :=
  if (addHaarProb K).real {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x} = 0 then 0
  else (∫ y in {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x}, f y ∂(addHaarProb K)) /
    (addHaarProb K).real {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x}

/-- Definitional unfolding of `TopologicalAddGroup.charCellAvg`. -/
theorem charCellAvg_def (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    (f : K → ℝ) (x : K) :
    charCellAvg Λ M hM f x =
      if (addHaarProb K).real {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x} = 0 then 0
      else (∫ y in {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x}, f y ∂(addHaarProb K)) /
        (addHaarProb K).real {y : K | charCellKey Λ M hM y = charCellKey Λ M hM x} := by
  rfl

private lemma charCellAvg_eq_charCellVal (Λ : Finset (PontryaginDual (Multiplicative K)))
    (M : ℕ) (hM : 0 < M) (f : K → ℝ) (x : K) :
    charCellAvg Λ M hM f x = charCellVal Λ M hM f (charCellKey Λ M hM x) :=
  rfl

private lemma charCellAvg_eq_sum_indicator (Λ : Finset (PontryaginDual (Multiplicative K)))
    (M : ℕ) (hM : 0 < M) (f : K → ℝ) [Fintype (Λ → Fin M)] (x : K) :
    charCellAvg Λ M hM f x =
      ∑ c : Λ → Fin M, (charCell Λ M hM c).indicator (fun _ ↦ charCellVal Λ M hM f c) x := by
  classical
  rw [Finset.sum_eq_single (charCellKey Λ M hM x) (fun c _ hc ↦ Set.indicator_of_notMem
    (fun hx ↦ hc (Set.mem_ofPred.mp hx).symm) _) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [charCellAvg_eq_charCellVal, charCell, Set.indicator_of_mem]

/-- `charCellAvg Λ M hM f` is always Borel measurable. -/
theorem measurable_charCellAvg (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ)
    (hM : 0 < M) (f : K → ℝ) : Measurable (charCellAvg Λ M hM f) := by
  classical
  let _ : Fintype (Λ → Fin M) := inferInstance
  rw [show charCellAvg Λ M hM f = fun x ↦ ∑ c : Λ → Fin M,
      (charCell Λ M hM c).indicator (fun _ ↦ charCellVal Λ M hM f c) x from
    funext (charCellAvg_eq_sum_indicator Λ M hM f)]
  exact Finset.measurable_sum _ fun c _ ↦
    measurable_const.indicator (measurableSet_charCell Λ M hM c)

/-- If `f x ∈ [0, 1]` everywhere, then `charCellAvg Λ M hM f x ∈ [0, 1]` everywhere. -/
theorem charCellAvg_mem_Icc {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M) (x : K) :
    charCellAvg Λ M hM f x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [charCellAvg_eq_charCellVal, charCellVal]
  set c := charCellKey Λ M hM x
  by_cases h0 : (addHaarProb K).real (charCell Λ M hM c) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hm_pos : 0 < (addHaarProb K).real (charCell Λ M hM c) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hf_int : IntegrableOn f (charCell Λ M hM c) (addHaarProb K) :=
      (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem y).1]; exact (hf_mem y).2)).integrable
        one_le_two |>.integrableOn
    have hlo : 0 ≤ ∫ y in charCell Λ M hM c, f y ∂(addHaarProb K) :=
      setIntegral_nonneg (measurableSet_charCell Λ M hM c) fun y _ ↦ (hf_mem y).1
    have hhi : (∫ y in charCell Λ M hM c, f y ∂(addHaarProb K)) ≤
        (addHaarProb K).real (charCell Λ M hM c) :=
      (setIntegral_mono_on hf_int integrableOn_const (measurableSet_charCell Λ M hM c)
        fun y _ ↦ (hf_mem y).2).trans_eq (by simp)
    exact ⟨div_nonneg hlo hm_pos.le, (div_le_one hm_pos).mpr hhi⟩

private lemma integral_charCellAvg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M)
    {f : K → ℝ} (hf_int : Integrable f (addHaarProb K)) (G : (Λ → Fin M) → E) :
    (∫ x, (charCellAvg Λ M hM f x) • G (charCellKey Λ M hM x) ∂(addHaarProb K)) =
      ∫ x, (f x) • G (charCellKey Λ M hM x) ∂(addHaarProb K) := by
  classical
  let _ : Fintype (Λ → Fin M) := inferInstance
  let μ := addHaarProb K
  let L : K → E := fun x ↦ (charCellAvg Λ M hM f x) • G (charCellKey Λ M hM x)
  let R : K → E := fun x ↦ (f x) • G (charCellKey Λ M hM x)
  have hsum_ind : ∀ (H : K → E), H = fun x ↦ ∑ c : Λ → Fin M, (charCell Λ M hM c).indicator H x :=
    fun H ↦ funext fun x ↦ by
      rw [Finset.sum_eq_single (charCellKey Λ M hM x)
        (fun c _ hc ↦ Set.indicator_of_notMem (fun hx ↦ hc (Set.mem_ofPred.mp hx).symm) _)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [charCell, Set.indicator_of_mem]
  have hL_int : ∀ c : Λ → Fin M, Integrable ((charCell Λ M hM c).indicator L) μ := fun c ↦ by
    rw [integrable_indicator_iff (measurableSet_charCell Λ M hM c)]
    exact (integrableOn_const (C := charCellVal Λ M hM f c • G c)
      (hs := measure_ne_top μ _)).congr_fun
      (fun x hx ↦ by
        dsimp only [L]
        rw [charCellAvg_eq_charCellVal, show charCellKey Λ M hM x = c from Set.mem_ofPred.mp hx])
      (measurableSet_charCell Λ M hM c)
  have hR_int : ∀ c : Λ → Fin M, Integrable ((charCell Λ M hM c).indicator R) μ := fun c ↦ by
    rw [integrable_indicator_iff (measurableSet_charCell Λ M hM c)]
    exact IntegrableOn.congr_fun (hf_int.integrableOn.smul_const (G c))
      (fun x hx ↦ by dsimp only [R]; rw [show charCellKey Λ M hM x = c from Set.mem_ofPred.mp hx])
      (measurableSet_charCell Λ M hM c)
  calc ∫ x, charCellAvg Λ M hM f x • G (charCellKey Λ M hM x) ∂μ
      = ∫ x, ∑ c : Λ → Fin M, (charCell Λ M hM c).indicator L x ∂μ := by rw [← hsum_ind L]
    _ = ∑ c : Λ → Fin M, ∫ x, (charCell Λ M hM c).indicator L x ∂μ :=
        integral_finsetSum Finset.univ (fun c _ ↦ hL_int c)
    _ = ∑ c : Λ → Fin M, ∫ x, (charCell Λ M hM c).indicator R x ∂μ := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_indicator (measurableSet_charCell Λ M hM c),
          integral_indicator (measurableSet_charCell Λ M hM c)]
        have hsetL : (∫ x in charCell Λ M hM c, L x ∂μ) =
            (μ.real (charCell Λ M hM c) * charCellVal Λ M hM f c) • G c := calc
          ∫ x in charCell Λ M hM c, L x ∂μ
              = ∫ _x in charCell Λ M hM c, charCellVal Λ M hM f c • G c ∂μ :=
                setIntegral_congr_fun (measurableSet_charCell Λ M hM c) fun x hx ↦ by
                  dsimp only [L]
                  rw [charCellAvg_eq_charCellVal,
                    show charCellKey Λ M hM x = c from Set.mem_ofPred.mp hx]
          _ = (μ.real (charCell Λ M hM c) * charCellVal Λ M hM f c) • G c := by
              rw [setIntegral_const, smul_smul]
        have hsetR : (∫ x in charCell Λ M hM c, R x ∂μ) =
            (∫ x in charCell Λ M hM c, f x ∂μ) • G c :=
          (setIntegral_congr_fun (measurableSet_charCell Λ M hM c) fun x hx ↦ by
            dsimp only [R]; rw [show charCellKey Λ M hM x = c from Set.mem_ofPred.mp hx]).trans
            (integral_smul_const f (G c))
        rw [hsetL, hsetR]
        by_cases h0 : μ.real (charCell Λ M hM c) = 0
        · have hm0 : μ (charCell Λ M hM c) = 0 :=
            (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
          rw [h0, zero_mul, zero_smul]; simp [hm0]
        · have h0' : (addHaarProb K).real (charCell Λ M hM c) ≠ 0 := h0
          simp only [charCellVal, h0', ↓reduceIte]
          change ((addHaarProb K).real (charCell Λ M hM c) *
              ((∫ y in charCell Λ M hM c, f y ∂addHaarProb K) /
                (addHaarProb K).real (charCell Λ M hM c))) • G c =
            (∫ y in charCell Λ M hM c, f y ∂addHaarProb K) • G c
          rw [mul_div_cancel₀ _ h0']
    _ = ∫ x, ∑ c : Λ → Fin M, (charCell Λ M hM c).indicator R x ∂μ :=
        (integral_finsetSum Finset.univ (fun c _ ↦ hR_int c)).symm
    _ = ∫ x, f x • G (charCellKey Λ M hM x) ∂μ := by rw [← hsum_ind R]

/-- `charCellAvg Λ M hM f` preserves the Haar integral of `f`. -/
theorem integral_charCellAvg {f : K → ℝ} (hf_int : Integrable f (addHaarProb K))
    (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M) :
    (∫ x, charCellAvg Λ M hM f x ∂(addHaarProb K)) = ∫ x, f x ∂(addHaarProb K) := by
  simpa only [smul_eq_mul, mul_one] using
    integral_charCellAvg_smul Λ M hM hf_int (fun _ ↦ (1 : ℝ))

private lemma charCellAvg_factors_of_refine {Λ₁ Λ₂ : Finset (PontryaginDual (Multiplicative K))}
    (hΛ : Λ₁ ⊆ Λ₂) {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂) (f : K → ℝ) :
    ∃ G : (Λ₂ → Fin M₂) → ℝ, ∀ x : K,
      charCellAvg Λ₁ M₁ hM₁ f x = G (charCellKey Λ₂ M₂ hM₂ x) := by
  classical
  have hfactor : ∀ x₁ x₂ : K, charCellKey Λ₂ M₂ hM₂ x₁ = charCellKey Λ₂ M₂ hM₂ x₂ →
      charCellKey Λ₁ M₁ hM₁ x₁ = charCellKey Λ₁ M₁ hM₁ x₂ := fun x₁ x₂ hx ↦ by
    ext ⟨γ, hγ⟩
    have h2 : (charCellKey Λ₂ M₂ hM₂ x₁ ⟨γ, hΛ hγ⟩ : ℕ) =
        (charCellKey Λ₂ M₂ hM₂ x₂ ⟨γ, hΛ hγ⟩ : ℕ) :=
      congrArg Fin.val (congrFun hx ⟨γ, hΛ hγ⟩)
    exact congrArg Fin.val (circleBin_eq_of_dvd hM₁ hM₂ hdvd (Fin.ext h2))
  refine ⟨fun c ↦ if h : ∃ x : K, charCellKey Λ₂ M₂ hM₂ x = c
      then charCellAvg Λ₁ M₁ hM₁ f h.choose else 0, fun x ↦ ?_⟩
  have hex : ∃ y : K, charCellKey Λ₂ M₂ hM₂ y = charCellKey Λ₂ M₂ hM₂ x := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte, charCellAvg_eq_charCellVal]
  exact congrArg (charCellVal Λ₁ M₁ hM₁ f) (hfactor hex.choose x hex.choose_spec).symm

/-- **Exact Pythagoras identity for refining cell averages**: if `Λ₁ ⊆ Λ₂` and `M₁ ∣ M₂`, then
`∫ (f₂ - f₁)^2 = ∫ f₂^2 - ∫ f₁^2`. -/
theorem integral_sq_charCellAvg_sub {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {Λ₁ Λ₂ : Finset (PontryaginDual (Multiplicative K))} (hΛ : Λ₁ ⊆ Λ₂)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hdvd : M₁ ∣ M₂) :
    (∫ x, (charCellAvg Λ₂ M₂ hM₂ f x - charCellAvg Λ₁ M₁ hM₁ f x) ^ 2 ∂(addHaarProb K)) =
      (∫ x, (charCellAvg Λ₂ M₂ hM₂ f x) ^ 2 ∂(addHaarProb K)) -
        (∫ x, (charCellAvg Λ₁ M₁ hM₁ f x) ^ 2 ∂(addHaarProb K)) := by
  let μ := addHaarProb K
  let f₁ := charCellAvg Λ₁ M₁ hM₁ f
  let f₂ := charCellAvg Λ₂ M₂ hM₂ f
  have hf_int : Integrable f μ :=
    (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2)).integrable one_le_two
  have hbdd : ∀ (Λ : Finset _) (M : ℕ) (hM : 0 < M),
      Integrable (fun x ↦ (charCellAvg Λ M hM f x) ^ 2) μ := fun Λ M hM ↦
    (MemLp.of_bound ((measurable_charCellAvg Λ M hM f).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        have hx := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hx.1, hx.2])).integrable
        one_le_two
  have hf₁₂_int : Integrable (fun x ↦ f₂ x * f₁ x) μ :=
    (MemLp.of_bound ((measurable_charCellAvg Λ₂ M₂ hM₂ f).mul
      (measurable_charCellAvg Λ₁ M₁ hM₁ f)).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        have h1 := charCellAvg_mem_Icc hf_meas hf_mem Λ₁ M₁ hM₁ x
        have h2 := charCellAvg_mem_Icc hf_meas hf_mem Λ₂ M₂ hM₂ x
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2.1 h1.1)]
        nlinarith [h1.1, h1.2, h2.1, h2.2])).integrable one_le_two
  obtain ⟨G₁, hG₁⟩ := charCellAvg_factors_of_refine (le_refl Λ₁) hM₁ hM₁ dvd_rfl f
  obtain ⟨G₂, hG₂⟩ := charCellAvg_factors_of_refine hΛ hM₁ hM₂ hdvd f
  have hcross : (∫ x, f₂ x * f₁ x ∂μ) = ∫ x, f₁ x ^ 2 ∂μ := calc
    ∫ x, f₂ x * f₁ x ∂μ
        = ∫ x, f₂ x • G₂ (charCellKey Λ₂ M₂ hM₂ x) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [smul_eq_mul, ← hG₂ x]; rfl)
    _ = ∫ x, f x • G₂ (charCellKey Λ₂ M₂ hM₂ x) ∂μ := integral_charCellAvg_smul Λ₂ M₂ hM₂ hf_int G₂
    _ = ∫ x, f x • G₁ (charCellKey Λ₁ M₁ hM₁ x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [smul_eq_mul, ← hG₂ x, ← hG₁ x])
    _ = ∫ x, f₁ x • G₁ (charCellKey Λ₁ M₁ hM₁ x) ∂μ :=
        (integral_charCellAvg_smul Λ₁ M₁ hM₁ hf_int G₁).symm
    _ = ∫ x, f₁ x ^ 2 ∂μ := integral_congr_ae
        (Eventually.of_forall fun x ↦ by simp only [smul_eq_mul, ← hG₁ x, sq]; rfl)
  have hf₂_sq : Integrable (fun x ↦ f₂ x ^ 2) μ := hbdd Λ₂ M₂ hM₂
  have hf₁_sq : Integrable (fun x ↦ f₁ x ^ 2) μ := hbdd Λ₁ M₁ hM₁
  have hsub_int : Integrable (fun x ↦ f₂ x ^ 2 - 2 * (f₂ x * f₁ x)) μ :=
    hf₂_sq.sub (hf₁₂_int.const_mul 2)
  have hexp : (fun x ↦ (f₂ x - f₁ x) ^ 2) =
      fun x ↦ (f₂ x ^ 2 - 2 * (f₂ x * f₁ x)) + f₁ x ^ 2 := funext fun x ↦ by ring
  change (∫ x, (f₂ x - f₁ x) ^ 2 ∂μ) = (∫ x, f₂ x ^ 2 ∂μ) - ∫ x, f₁ x ^ 2 ∂μ
  rw [hexp, integral_add hsub_int hf₁_sq, integral_sub hf₂_sq (hf₁₂_int.const_mul 2),
    integral_const_mul, hcross]
  ring

/-- **Fourier increment lemma**: if `‖haarFourierCoeff (f - charCellAvg Λ M hM f) χ‖ ≥ θ > 0`,
then refining `(Λ, M)` to `(insert χ Λ, M * ⌈16 / θ⌉₊)` increases `∫ (charCellAvg)^2` by strictly
more than `θ ^ 2 / 4`. -/
theorem integral_sq_charCellAvg_gt_of_norm_haarFourierCoeff_ge {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (PontryaginDual (Multiplicative K))) {M : ℕ} (hM : 0 < M)
    {θ : ℝ} (hθ : 0 < θ) (χ : PontryaginDual (Multiplicative K))
    (hcoeff : θ ≤ ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ M hM f x : ℝ) : ℂ)) χ‖) :
    let _ := Classical.decEq (PontryaginDual (Multiplicative K))
    let Λ' := insert χ Λ
    let M' := M * ⌈16 / θ⌉₊
    have hM' : 0 < M' := mul_pos hM (Nat.ceil_pos.mpr (div_pos (by norm_num) hθ))
    (∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K)) + θ ^ 2 / 4 <
      ∫ x, (charCellAvg Λ' M' hM' f x) ^ 2 ∂(addHaarProb K) := by
  classical
  let μ := addHaarProb K
  let d : ℕ := ⌈16 / θ⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (div_pos (by norm_num) hθ)
  let Λ' := insert χ Λ
  let M' := M * d
  have hM' : 0 < M' := mul_pos hM hd
  have hM'_pos : (0 : ℝ) < M' := Nat.cast_pos.mpr hM'
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM'_ge : 16 / θ ≤ (M' : ℝ) := by
    have : (M : ℝ) * (16 / θ) ≤ (M : ℝ) * d :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    exact (le_mul_of_one_le_left (by positivity) hM_ge).trans (by simpa [M'] using this)
  have hpi_lt : 2 * Real.pi / (M' : ℝ) < θ / 2 := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi)
      (div_pos (by norm_num) hθ) hM'_ge
    have h2 : 2 * Real.pi / (16 / θ) < θ / 2 := by
      have hpi4 := Real.pi_lt_four
      rw [div_div_eq_mul_div, div_lt_div_iff₀ (by norm_num) two_pos]; nlinarith
    exact h1.trans_lt h2
  let keyVal : (Λ' → Fin M') → ℂ := fun c ↦
    (Circle.exp (2 * Real.pi * ((c ⟨χ, Finset.mem_insert_self χ Λ⟩ : ℕ) : ℝ) / M') : ℂ)
  let χApprox : K → ℂ := fun x ↦ keyVal (charCellKey Λ' M' hM' x)
  have happrox_meas : Measurable χApprox := by
    have hkey : Measurable (fun x : K ↦ charCellKey Λ' M' hM' x ⟨χ, Finset.mem_insert_self χ Λ⟩) :=
      (measurable_circleBin M' hM').comp
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.measurable.comp
          ((map_continuous χ).measurable.comp continuous_ofAdd.measurable))
    have hcont : Continuous fun j : Fin M' ↦
        (Circle.exp (2 * Real.pi * ((j : ℕ) : ℝ) / M') : ℂ) := continuous_of_discreteTopology
    exact hcont.measurable.comp hkey
  have happrox_dist : ∀ x : K, ‖(χ (Multiplicative.ofAdd x) : ℂ) - χApprox x‖ ≤
      2 * Real.pi / (M' : ℝ) := fun x ↦ by
    let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
    let u := e.symm (χ (Multiplicative.ofAdd x))
    let j := circleBin M' hM' u
    have hχ : (χ (Multiplicative.ofAdd x) : ℂ) = (Circle.exp (2 * Real.pi * unitCoord u) : ℂ) := by
      have heu : e u = χ (Multiplicative.ofAdd x) := e.apply_symm_apply _
      rw [← heu]; conv_lhs => rw [← coe_unitCoord u, homeomorphCircle_coe]
    have hj_val : χApprox x = (Circle.exp (2 * Real.pi * ((j : ℕ) : ℝ) / M') : ℂ) := rfl
    rw [hχ, hj_val, mul_div_assoc]
    have h0 : 0 ≤ (M' : ℝ) * unitCoord u := mul_nonneg hM'_pos.le (unitCoord_mem_Ico u).1
    have hdiff : |unitCoord u - ((j : ℕ) : ℝ) / M'| ≤ 1 / (M' : ℝ) := by
      have hj_eq : ((j : ℕ) : ℝ) = (⌊(M' : ℝ) * unitCoord u⌋₊ : ℝ) := rfl
      rw [abs_le]; constructor
      · have hlo := (div_le_iff₀' hM'_pos).mpr (Nat.floor_le h0)
        rw [← hj_eq] at hlo
        linarith [div_nonneg zero_le_one hM'_pos.le]
      · have hhi : unitCoord u < (((j : ℕ) : ℝ) + 1) / M' :=
          (lt_div_iff₀' hM'_pos).mpr (Nat.lt_floor_add_one _)
        linarith [show (((j : ℕ) : ℝ) + 1) / M' = ((j : ℕ) : ℝ) / M' + 1 / M' by ring]
    refine (norm_circleExp_sub_circleExp_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
    exact (mul_le_mul_of_nonneg_left hdiff Real.two_pi_pos.le).trans_eq (by ring)
  let r : K → ℝ := fun x ↦ f x - charCellAvg Λ M hM f x
  let r' : K → ℝ := fun x ↦ charCellAvg Λ' M' hM' f x - charCellAvg Λ M hM f x
  have hf_int : Integrable f μ :=
    (MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2)).integrable one_le_two
  have hr_meas : Measurable r := hf_meas.sub (measurable_charCellAvg Λ M hM f)
  have hr_abs : ∀ x : K, |r x| ≤ 1 := fun x ↦ by
    have h1 := hf_mem x; have h2 := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hint_prod : ∀ {u : K → ℝ}, Measurable u → (∀ x, |u x| ≤ 1) →
      Integrable (fun x ↦ (u x : ℂ) * star (χApprox x)) μ := fun hu hbd ↦
    (MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp hu).mul
      (continuous_star.measurable.comp happrox_meas)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
          show ‖χApprox x‖ = 1 from Circle.norm_coe _, mul_one]; exact hbd x)).integrable
        one_le_two
  have hcoeff_err :
      ‖haarFourierCoeff (fun x ↦ (r x : ℂ)) χ - ∫ x, (r x : ℂ) * star (χApprox x) ∂μ‖ ≤
        2 * Real.pi / (M' : ℝ) := by
    have hχ_meas : Measurable (fun x : K ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) :=
      (continuous_star.comp
        (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_ofAdd))).measurable
    have h1_int : Integrable (fun x ↦ (r x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ)) μ :=
      (MemLp.of_bound
        ((Complex.continuous_ofReal.measurable.comp hr_meas).mul hχ_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, Circle.norm_coe, mul_one]
          exact hr_abs x)).integrable one_le_two
    rw [haarFourierCoeff_def, ← integral_sub h1_int (hint_prod hr_meas hr_abs)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (h1_int.sub (hint_prod hr_meas hr_abs)).norm
      (integrable_const (2 * Real.pi / (M' : ℝ)))
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (by simp [Measure.real])
    change ‖(r x : ℂ) * star (χ (Multiplicative.ofAdd x) : ℂ) - (r x : ℂ) * star (χApprox x)‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← star_sub, norm_star]
    exact (mul_le_mul (hr_abs x) (happrox_dist x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hproj_eq : (∫ x, (r x : ℂ) * star (χApprox x) ∂μ) =
      ∫ x, (r' x : ℂ) * star (χApprox x) ∂μ := by
    have h1 : (∫ x, (f x : ℂ) * star (χApprox x) ∂μ) =
        ∫ x, (charCellAvg Λ' M' hM' f x : ℂ) * star (χApprox x) ∂μ := by
      have heq1 : (fun x ↦ (f x : ℂ) * star (χApprox x)) =
          fun x ↦ f x • star (keyVal (charCellKey Λ' M' hM' x)) := by
        ext x; rw [Complex.real_smul]
      have heq2 : (fun x ↦ (charCellAvg Λ' M' hM' f x : ℂ) * star (χApprox x)) =
          fun x ↦ charCellAvg Λ' M' hM' f x • star (keyVal (charCellKey Λ' M' hM' x)) := by
        ext x; rw [Complex.real_smul]
      rw [heq1, heq2, integral_charCellAvg_smul Λ' M' hM' hf_int (fun c ↦ star (keyVal c))]
    have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hf_mem x).1]; exact (hf_mem x).2
    have havg1_abs : ∀ x, |charCellAvg Λ M hM f x| ≤ 1 := fun x ↦ by
      have h := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x; rw [abs_of_nonneg h.1]; exact h.2
    have havg2_abs : ∀ x, |charCellAvg Λ' M' hM' f x| ≤ 1 := fun x ↦ by
      have h := charCellAvg_mem_Icc hf_meas hf_mem Λ' M' hM' x; rw [abs_of_nonneg h.1]; exact h.2
    have heq_r : (fun x ↦ (r x : ℂ) * star (χApprox x)) =
        fun x ↦ (f x : ℂ) * star (χApprox x) -
          (charCellAvg Λ M hM f x : ℂ) * star (χApprox x) := by ext x; simp [r, sub_mul]
    have heq_r' : (fun x ↦ (r' x : ℂ) * star (χApprox x)) =
        fun x ↦ (charCellAvg Λ' M' hM' f x : ℂ) * star (χApprox x) -
          (charCellAvg Λ M hM f x : ℂ) * star (χApprox x) := by ext x; simp [r', sub_mul]
    rw [heq_r, heq_r',
      integral_sub (hint_prod hf_meas hf_abs)
        (hint_prod (measurable_charCellAvg Λ M hM f) havg1_abs),
      integral_sub (hint_prod (measurable_charCellAvg Λ' M' hM' f) havg2_abs)
        (hint_prod (measurable_charCellAvg Λ M hM f) havg1_abs), h1]
  have hnorm_gt : θ / 2 < ‖∫ x, (r' x : ℂ) * star (χApprox x) ∂μ‖ := by
    rw [← hproj_eq]
    have htri := norm_add_le (∫ x, (r x : ℂ) * star (χApprox x) ∂μ)
      (haarFourierCoeff (fun x ↦ (r x : ℂ)) χ - ∫ x, (r x : ℂ) * star (χApprox x) ∂μ)
    rw [add_sub_cancel] at htri; linarith
  have hr'_le : ‖∫ x, (r' x : ℂ) * star (χApprox x) ∂μ‖ ≤ ∫ x, |r' x| ∂μ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
        show ‖χApprox x‖ = 1 from Circle.norm_coe _, mul_one]))
  have hcs : (∫ x, |r' x| ∂μ) ^ 2 ≤ ∫ x, r' x ^ 2 ∂μ := by
    set c := ∫ x, |r' x| ∂μ
    have hr'_meas : Measurable r' :=
      (measurable_charCellAvg Λ' M' hM' f).sub (measurable_charCellAvg Λ M hM f)
    have hr'_abs : ∀ x, |r' x| ≤ 1 := fun x ↦ by
      have h1 := charCellAvg_mem_Icc hf_meas hf_mem Λ' M' hM' x
      have h2 := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hint1 : Integrable (fun x ↦ |r' x|) μ :=
      (MemLp.of_bound (continuous_abs.measurable.comp hr'_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_abs]; exact hr'_abs x)).integrable one_le_two
    have hint2 : Integrable (fun x ↦ r' x ^ 2) μ :=
      (MemLp.of_bound (hr'_meas.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr'_abs x) 2)).integrable one_le_two
    have h0 : 0 ≤ ∫ x, (|r' x| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (|r' x| - c) ^ 2) =
        fun x ↦ (r' x ^ 2 - 2 * c * |r' x|) + c ^ 2 := funext fun x ↦ by
      have hsq : |r' x| ^ 2 = r' x ^ 2 := sq_abs _
      nlinarith
    have h12 : Integrable (fun x ↦ r' x ^ 2 - 2 * c * |r' x|) μ := by
      have hmul : Integrable (fun x ↦ 2 * c * |r' x|) μ := by
        simpa only [mul_assoc] using hint1.const_mul (2 * c)
      exact hint2.sub hmul
    have hid : (∫ x, ((r' x ^ 2 - 2 * c * |r' x|) + c ^ 2) ∂μ) =
        (∫ x, r' x ^ 2 ∂μ) - 2 * c * c + c ^ 2 := by
      rw [integral_add h12 (integrable_const _),
        integral_sub hint2 (by simpa only [mul_assoc] using hint1.const_mul (2 * c)),
        show (∫ x, 2 * c * |r' x| ∂μ) = 2 * c * ∫ x, |r' x| ∂μ from integral_const_mul _ _]
      simp [Measure.real, c]
    rw [hexp] at h0
    change 0 ≤ ∫ x, ((r' x ^ 2 - 2 * c * |r' x|) + c ^ 2) ∂μ at h0
    linarith [hid]
  have hsq_gt : θ ^ 2 / 4 < ∫ x, r' x ^ 2 ∂μ := by
    have h1 := pow_lt_pow_left₀ (hnorm_gt.trans_le hr'_le) (by positivity) two_ne_zero
    linarith [show (θ / 2) ^ 2 = θ ^ 2 / 4 by ring]
  have hpy := integral_sq_charCellAvg_sub hf_meas hf_mem (Finset.subset_insert χ Λ) hM hM'
    (dvd_mul_right M d)
  change (∫ x, r' x ^ 2 ∂μ) = _ at hpy
  linarith [hpy]

/-- **$L^1$ translation stability of `charCellAvg`**: for `y ∈ bohrSet Λ η`, translating
`charCellAvg Λ M hM f` by `y` changes its $L^1$ norm by at most `2 * Λ.card * M * η`. -/
theorem integral_abs_charCellAvg_translate_sub_le {f : K → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (PontryaginDual (Multiplicative K))) {M : ℕ} (hM : 0 < M)
    {η : ℝ} {y : K} (hy : y ∈ bohrSet Λ η) :
    (∫ z, |charCellAvg Λ M hM f (z + y) - charCellAvg Λ M hM f z| ∂(addHaarProb K)) ≤
      2 * (Λ.card : ℝ) * (M : ℝ) * η := by
  let μ := addHaarProb K
  let f₀ := charCellAvg Λ M hM f
  have hf₀_meas : Measurable f₀ := measurable_charCellAvg Λ M hM f
  have hdiff_meas : Measurable (fun z : K ↦ |f₀ (z + y) - f₀ z|) :=
    continuous_abs.measurable.comp
      ((hf₀_meas.comp (continuous_id.add continuous_const).measurable).sub hf₀_meas)
  let D : Set K := {z : K | charCellKey Λ M hM (z + y) ≠ charCellKey Λ M hM z}
  have hD_sub : D ⊆ ⋃ γ ∈ Λ,
      {z : K |
        circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
          (γ (Multiplicative.ofAdd (z + y)))) ≠
        circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
          (γ (Multiplicative.ofAdd z)))} := by
    intro z hz; rw [Set.mem_ofPred] at hz; by_contra hnot; apply hz
    ext ⟨γ, hγ⟩; by_contra hne
    exact hnot (Set.mem_biUnion hγ (show z ∈ {z : K |
      circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        (γ (Multiplicative.ofAdd (z + y)))) ≠
      circleBin M hM ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        (γ (Multiplicative.ofAdd z)))} from fun heq ↦ hne (congrArg Fin.val heq)))
  have hD_meas : MeasurableSet D := by
    have hm : ∀ (g : K → K), Continuous g → Measurable (fun z : K ↦ charCellKey Λ M hM (g z)) :=
      fun g hg ↦ Measurable.of_eval fun γ ↦ (measurable_circleBin M hM).comp
        ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.measurable.comp
          ((map_continuous γ.val).measurable.comp (continuous_ofAdd.comp hg).measurable))
    have hdiag : MeasurableSet (Set.diagonal (Λ → Fin M))ᶜ :=
      (Set.Finite.measurableSet (Set.toFinite (Set.diagonal (Λ → Fin M)))).compl
    exact ((hm (· + y) (continuous_id.add continuous_const)).prodMk (hm id continuous_id)) hdiag
  have hle_ind : ∀ z : K, |f₀ (z + y) - f₀ z| ≤ D.indicator (1 : K → ℝ) z := fun z ↦ by
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      have h1 := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM (z + y)
      have h2 := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM z
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · have hkey : charCellKey Λ M hM (z + y) = charCellKey Λ M hM z := by
        by_contra hne; exact hz hne
      rw [Set.indicator_of_notMem hz]
      simp [f₀, charCellAvg_eq_charCellVal, hkey]
  have hf_int : Integrable (fun z : K ↦ |f₀ (z + y) - f₀ z|) μ :=
    (MemLp.of_bound hdiff_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (hle_ind z).trans (by by_cases hz : z ∈ D <;> simp [hz]))).integrable one_le_two
  have hmeas_D : μ.real D ≤ ∑ γ ∈ Λ, 2 * (M : ℝ) * ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖ :=
    (measureReal_mono hD_sub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le Λ _).trans
      (Finset.sum_le_sum fun γ _ ↦ measureReal_circleBin_translate_ne_le γ y hM))
  have hsum_le : (∑ γ ∈ Λ, 2 * (M : ℝ) * ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖) ≤
      2 * (Λ.card : ℝ) * (M : ℝ) * η := calc
    ∑ γ ∈ Λ, 2 * (M : ℝ) * ‖(γ (Multiplicative.ofAdd y) : ℂ) - 1‖
        ≤ ∑ _γ ∈ Λ, 2 * (M : ℝ) * η := Finset.sum_le_sum fun γ hγ ↦
          mul_le_mul_of_nonneg_left ((mem_bohrSet.mp hy γ hγ).le) (by positivity)
    _ = 2 * (Λ.card : ℝ) * (M : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∫ z, |f₀ (z + y) - f₀ z| ∂μ
      ≤ ∫ z, D.indicator (1 : K → ℝ) z ∂μ :=
        integral_mono hf_int ((integrable_const (1 : ℝ)).indicator hD_meas) hle_ind
    _ = μ.real D := integral_indicator_one hD_meas
    _ ≤ 2 * (Λ.card : ℝ) * (M : ℝ) * η := hmeas_D.trans hsum_le

end CharCellAvg

/-! ### 3. Compact Arithmetic Regularity Decomposition -/

section Regularity

private def regInnerStepMod (θ : ℝ) : ℕ := ⌈16 / θ⌉₊

private def regInnerFuel (θ : ℝ) : ℕ := ⌈4 / θ ^ 2⌉₊ + 1

private lemma regInnerStepMod_pos {θ : ℝ} (hθ : 0 < θ) : 0 < regInnerStepMod θ :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) hθ)

private def regOuterStep (F : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let θ := F p.1 p.2
  (p.1 + regInnerFuel θ, p.2 * regInnerStepMod θ ^ regInnerFuel θ)

private def regOuterBound (F : ℕ → ℕ → ℝ) (j : ℕ) : ℕ × ℕ := (regOuterStep F)^[j] (0, 1)

private lemma regOuterBound_snd_pos (F : ℕ → ℕ → ℝ) (hF_pos : ∀ k M, 0 < F k M) (j : ℕ) :
    0 < (regOuterBound F j).2 := by
  induction j with
  | zero => simp [regOuterBound]
  | succ j ih =>
    rw [regOuterBound, Function.iterate_succ_apply']
    exact mul_pos ih (pow_pos (regInnerStepMod_pos (hF_pos _ _)) _)

private lemma regOuterBound_mono (F : ℕ → ℕ → ℝ) (hF_pos : ∀ k M, 0 < F k M)
    {i j : ℕ} (hij : i ≤ j) :
    (regOuterBound F i).1 ≤ (regOuterBound F j).1 ∧
      (regOuterBound F i).2 ≤ (regOuterBound F j).2 := by
  induction hij with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have hstep : (regOuterBound F m).1 ≤ (regOuterBound F (m + 1)).1 ∧
        (regOuterBound F m).2 ≤ (regOuterBound F (m + 1)).2 := by
      have hsucc : regOuterBound F (m + 1) = regOuterStep F (regOuterBound F m) :=
        Function.iterate_succ_apply' (regOuterStep F) m (0, 1)
      rw [hsucc, regOuterStep]
      exact ⟨Nat.le_add_right _ _,
        Nat.le_mul_of_pos_right _ (pow_pos (regInnerStepMod_pos (hF_pos _ _)) _)⟩
    exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

private lemma integral_sq_charCellAvg_le_one {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (PontryaginDual (Multiplicative K))) {M : ℕ} (hM : 0 < M) :
    (∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K)) ≤ 1 := by
  have hint : Integrable (fun x ↦ (charCellAvg Λ M hM f x) ^ 2) (addHaarProb K) :=
    (MemLp.of_bound ((measurable_charCellAvg Λ M hM f).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        have hx := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hx.1, hx.2])).integrable
        one_le_two
  refine (integral_mono hint (integrable_const (1 : ℝ)) fun x ↦ ?_).trans (by simp)
  have hx := charCellAvg_mem_Icc hf_meas hf_mem Λ M hM x; nlinarith [hx.1, hx.2]

private lemma exists_charCellAvg_uniform_aux {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ (n : ℕ) (Λ : Finset (PontryaginDual (Multiplicative K))) (M : ℕ) (hM : 0 < M),
      1 < (∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K)) + (n : ℝ) * (θ ^ 2 / 4) →
      ∃ (Λ' : Finset (PontryaginDual (Multiplicative K))) (M' : ℕ) (hM' : 0 < M'),
        Λ ⊆ Λ' ∧ M ∣ M' ∧ Λ'.card ≤ Λ.card + n ∧ M' ≤ M * regInnerStepMod θ ^ n ∧
        ∀ χ : PontryaginDual (Multiplicative K),
          ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ' M' hM' f x : ℝ) : ℂ)) χ‖ ≤ θ := by
  classical
  intro n; induction n with
  | zero =>
    intro Λ M hM hinv; simp only [Nat.cast_zero, zero_mul, add_zero] at hinv
    exact False.elim (not_lt_of_ge (integral_sq_charCellAvg_le_one hf_meas hf_mem Λ hM) hinv)
  | succ n ih =>
    intro Λ M hM hinv
    by_cases hgood : ∀ χ : PontryaginDual (Multiplicative K),
        ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ M hM f x : ℝ) : ℂ)) χ‖ ≤ θ
    · exact ⟨Λ, M, hM, Subset.rfl, dvd_rfl, Nat.le_add_right _ _,
        Nat.le_mul_of_pos_right M (pow_pos (regInnerStepMod_pos hθ) _), hgood⟩
    · push Not at hgood; rcases hgood with ⟨χ, hχ⟩
      have hinc := integral_sq_charCellAvg_gt_of_norm_haarFourierCoeff_ge hf_meas hf_mem Λ hM hθ
        χ hχ.le
      dsimp only at hinc
      let Λ₁ := insert χ Λ; let M₁ := M * regInnerStepMod θ
      have hM₁ : 0 < M₁ := mul_pos hM (regInnerStepMod_pos hθ)
      have hinv₁ : 1 < (∫ x, (charCellAvg Λ₁ M₁ hM₁ f x) ^ 2 ∂(addHaarProb K)) +
          (n : ℝ) * (θ ^ 2 / 4) := by
        change (∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K)) + θ ^ 2 / 4 <
          ∫ x, (charCellAvg Λ₁ M₁ hM₁ f x) ^ 2 ∂(addHaarProb K) at hinc
        have hstep : ((n + 1 : ℕ) : ℝ) * (θ ^ 2 / 4) = (n : ℝ) * (θ ^ 2 / 4) + θ ^ 2 / 4 := by
          push_cast; ring
        have hstep' : (n.succ : ℝ) * (θ ^ 2 / 4) = (n : ℝ) * (θ ^ 2 / 4) + θ ^ 2 / 4 := hstep
        linarith
      obtain ⟨Λ', M', hM', hΛ_sub, hM_dvd, hcard, hmod, hunif⟩ := ih Λ₁ M₁ hM₁ hinv₁
      refine ⟨Λ', M', hM', (Finset.subset_insert χ Λ).trans hΛ_sub,
        (dvd_mul_right M _).trans hM_dvd, hcard.trans ?_, hmod.trans ?_, hunif⟩
      · have hci : Λ₁.card ≤ Λ.card + 1 := Finset.card_insert_le χ Λ
        omega
      · rw [mul_assoc, ← pow_succ']

/-- **Inner uniformization loop**: refining any character-cut partition `(Λ, M)` by at most
`⌈4 / θ^2⌉₊ + 1` characters yields a partition `(Λ', M')` whose residual `f - charCellAvg Λ' M' f`
has all Fourier coefficients bounded by `θ`. -/
theorem exists_charCellAvg_uniform {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (Λ : Finset (PontryaginDual (Multiplicative K))) {M : ℕ} (hM : 0 < M)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Λ' : Finset (PontryaginDual (Multiplicative K))) (M' : ℕ) (hM' : 0 < M'),
      Λ ⊆ Λ' ∧ M ∣ M' ∧
      Λ'.card ≤ Λ.card + (⌈4 / θ ^ 2⌉₊ + 1) ∧
      M' ≤ M * ⌈16 / θ⌉₊ ^ (⌈4 / θ ^ 2⌉₊ + 1) ∧
      ∀ χ : PontryaginDual (Multiplicative K),
        ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ' M' hM' f x : ℝ) : ℂ)) χ‖ ≤ θ := by
  have hinv : 1 < (∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K)) +
      ((regInnerFuel θ : ℕ) : ℝ) * (θ ^ 2 / 4) := by
    have h0 : 0 ≤ ∫ x, (charCellAvg Λ M hM f x) ^ 2 ∂(addHaarProb K) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hmul : 1 + θ ^ 2 / 4 ≤ ((regInnerFuel θ : ℕ) : ℝ) * (θ ^ 2 / 4) := by
      simp only [regInnerFuel]; push_cast
      have hcalc : (4 / θ ^ 2 + 1) * (θ ^ 2 / 4) = 1 + θ ^ 2 / 4 := by field_simp [hθ.ne']
      linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (4 / θ ^ 2))
        (by positivity : 0 ≤ θ ^ 2 / 4)]
    linarith [sq_pos_of_pos hθ]
  exact exists_charCellAvg_uniform_aux hf_meas hf_mem hθ (regInnerFuel θ) Λ M hM hinv

private lemma exists_bohr_regularity_decomp_aux {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f : K → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (F : ℕ → ℕ → ℝ) (hF_pos : ∀ k M, 0 < F k M)
    (hF_anti : ∀ k₁ k₂ M₁ M₂, k₁ ≤ k₂ → M₁ ≤ M₂ → F k₂ M₂ ≤ F k₁ M₁) :
    ∀ (n i : ℕ) (Λ_str : Finset (PontryaginDual (Multiplicative K))) (M_str : ℕ)
      (hM_str : 0 < M_str),
      Λ_str.card ≤ (regOuterBound F i).1 → M_str ≤ (regOuterBound F i).2 →
      1 < (∫ x, (charCellAvg Λ_str M_str hM_str f x) ^ 2 ∂(addHaarProb K)) + (n : ℝ) * ε ^ 2 →
      ∃ (Λ₁ Λ₂ : Finset (PontryaginDual (Multiplicative K))) (M₁ M₂ : ℕ)
        (hM₁ : 0 < M₁) (hM₂ : 0 < M₂),
        Λ₁ ⊆ Λ₂ ∧ M₁ ∣ M₂ ∧
        Λ₁.card ≤ (regOuterBound F (i + n)).1 ∧ M₁ ≤ (regOuterBound F (i + n)).2 ∧
        (∫ x, (charCellAvg Λ₂ M₂ hM₂ f x - charCellAvg Λ₁ M₁ hM₁ f x) ^ 2 ∂(addHaarProb K)) ≤
          ε ^ 2 ∧
        ∀ χ : PontryaginDual (Multiplicative K),
          ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ₂ M₂ hM₂ f x : ℝ) : ℂ)) χ‖ ≤
            F Λ₁.card M₁ := by
  intro n; induction n with
  | zero =>
    intro i Λ_str M_str hM_str _ _ hinv; simp only [Nat.cast_zero, zero_mul, add_zero] at hinv
    exact False.elim
      (not_lt_of_ge (integral_sq_charCellAvg_le_one hf_meas hf_mem Λ_str hM_str) hinv)
  | succ n ih =>
    intro i Λ_str M_str hM_str hcard hmod hinv
    obtain ⟨Λ_fin, M_fin, hM_fin, hsub, hdvd, hcard_fin, hmod_fin, hunif⟩ :=
      exists_charCellAvg_uniform hf_meas hf_mem Λ_str hM_str (hF_pos Λ_str.card M_str)
    by_cases hsml :
        (∫ x, (charCellAvg Λ_fin M_fin hM_fin f x -
          charCellAvg Λ_str M_str hM_str f x) ^ 2 ∂(addHaarProb K)) ≤ ε ^ 2
    · have hmono := regOuterBound_mono F hF_pos (Nat.le_add_right i (n + 1))
      exact ⟨Λ_str, Λ_fin, M_str, M_fin, hM_str, hM_fin, hsub, hdvd,
        hcard.trans hmono.1, hmod.trans hmono.2, hsml, hunif⟩
    · have hsml_gt : ε ^ 2 <
          (∫ x, (charCellAvg Λ_fin M_fin hM_fin f x) ^ 2 ∂(addHaarProb K)) -
            (∫ x, (charCellAvg Λ_str M_str hM_str f x) ^ 2 ∂(addHaarProb K)) := by
        rw [← integral_sq_charCellAvg_sub hf_meas hf_mem hsub hM_str hM_fin hdvd]
        exact not_le.mp hsml
      have hF_le := hF_anti _ _ _ _ hcard hmod
      have hF_p := hF_pos (regOuterBound F i).1 (regOuterBound F i).2
      have hstep_le : regInnerStepMod (F Λ_str.card M_str) ≤
          regInnerStepMod (F (regOuterBound F i).1 (regOuterBound F i).2) :=
        Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num) hF_p hF_le)
      have hfuel_le : regInnerFuel (F Λ_str.card M_str) ≤
          regInnerFuel (F (regOuterBound F i).1 (regOuterBound F i).2) :=
        Nat.add_le_add_right (Nat.ceil_mono (div_le_div_of_nonneg_left (by norm_num)
          (sq_pos_of_pos hF_p) (pow_le_pow_left₀ hF_p.le hF_le 2))) 1
      have hcard_next : Λ_fin.card ≤ (regOuterBound F (i + 1)).1 := by
        rw [regOuterBound, Function.iterate_succ_apply']
        exact hcard_fin.trans (Nat.add_le_add hcard hfuel_le)
      have hmod_next : M_fin ≤ (regOuterBound F (i + 1)).2 := by
        rw [regOuterBound, Function.iterate_succ_apply']
        exact hmod_fin.trans (Nat.mul_le_mul hmod ((Nat.pow_le_pow_left hstep_le _).trans
          (Nat.pow_le_pow_right (regInnerStepMod_pos hF_p) hfuel_le)))
      have hinv_next : 1 < (∫ x, (charCellAvg Λ_fin M_fin hM_fin f x) ^ 2 ∂(addHaarProb K)) +
          (n : ℝ) * ε ^ 2 := by
        have hstep : ((n + 1 : ℕ) : ℝ) * ε ^ 2 = (n : ℝ) * ε ^ 2 + ε ^ 2 := by push_cast; ring
        have hstep' : (n.succ : ℝ) * ε ^ 2 = (n : ℝ) * ε ^ 2 + ε ^ 2 := hstep
        linarith
      rw [show i + (n + 1) = (i + 1) + n by omega]
      exact ih (i + 1) Λ_fin M_fin hM_fin hcard_next hmod_next hinv_next

/-- **Compact arithmetic regularity lemma**: for every `ε > 0` and antitone positive threshold
function `F : ℕ → ℕ → ℝ`, there exist universal bounds `K_max, M_max : ℕ` (with `0 < M_max`,
depending ONLY on `ε` and `F`) such that every compact Hausdorff Borel additive abelian group `K`
and measurable `f : K → [0, 1]` admits partitions `𝒫(Λ_str, M_str) ≺ 𝒫(Λ_fin, M_fin)` with
`|Λ_str| ≤ K_max`, `M_str ≤ M_max`, `‖f_sml‖_2 ≤ ε`, and `‖f̂_unf‖_∞ ≤ F(|Λ_str|, M_str)`. -/
theorem exists_bohr_regularity_decomp {ε : ℝ} (hε : 0 < ε) (F : ℕ → ℕ → ℝ)
    (hF_pos : ∀ k M, 0 < F k M)
    (hF_anti : ∀ k₁ k₂ M₁ M₂, k₁ ≤ k₂ → M₁ ≤ M₂ → F k₂ M₂ ≤ F k₁ M₁) :
    ∃ (K_max M_max : ℕ), 0 < M_max ∧
      ∀ {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
        {f : K → ℝ}, Measurable f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
        ∃ (Λ_str Λ_fin : Finset (PontryaginDual (Multiplicative K))) (M_str M_fin : ℕ)
          (hM_str : 0 < M_str) (hM_fin : 0 < M_fin),
          Λ_str ⊆ Λ_fin ∧ M_str ∣ M_fin ∧ Λ_str.card ≤ K_max ∧ M_str ≤ M_max ∧
          (∫ x, (charCellAvg Λ_fin M_fin hM_fin f x -
            charCellAvg Λ_str M_str hM_str f x) ^ 2 ∂(addHaarProb K)) ≤ ε ^ 2 ∧
          ∀ χ : PontryaginDual (Multiplicative K),
            ‖haarFourierCoeff (fun x ↦ ((f x - charCellAvg Λ_fin M_fin hM_fin f x : ℝ) : ℂ))
              χ‖ ≤ F Λ_str.card M_str := by
  let N_out := ⌈1 / ε ^ 2⌉₊ + 1
  refine ⟨(regOuterBound F N_out).1, (regOuterBound F N_out).2,
    regOuterBound_snd_pos F hF_pos N_out, fun {K} _ _ _ _ _ _ {f} hf_meas hf_mem ↦ ?_⟩
  have hinv : 1 < (∫ x, (charCellAvg ∅ 1 one_pos f x) ^ 2 ∂(addHaarProb K)) +
      (N_out : ℝ) * ε ^ 2 := by
    have h0 : 0 ≤ ∫ x, (charCellAvg ∅ 1 one_pos f x) ^ 2 ∂(addHaarProb K) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hmul : 1 + ε ^ 2 ≤ (N_out : ℝ) * ε ^ 2 := by
      simp only [N_out]; push_cast
      have hcalc : (1 / ε ^ 2 + 1) * ε ^ 2 = 1 + ε ^ 2 := by field_simp [hε.ne']
      linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / ε ^ 2)) (sq_nonneg ε)]
    linarith [sq_pos_of_pos hε]
  simpa only [zero_add] using
    exists_bohr_regularity_decomp_aux hf_meas hf_mem (ε := ε) F hF_pos hF_anti N_out 0 ∅ 1 one_pos
      (by simp [regOuterBound]) (by simp [regOuterBound]) hinv

end Regularity

end TopologicalAddGroup

end

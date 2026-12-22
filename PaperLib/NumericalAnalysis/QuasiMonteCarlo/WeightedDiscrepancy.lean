module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Star Discrepancy and Faure--Kritzer Polynomial Coefficients

This module defines the weighted star discrepancy of point sets in `[0, 1)^s`, proves
Pillichshammer's supremum--maximum interchange expressing it in terms of the unnormalized
$L_\infty$ star discrepancies of coordinate projections, and develops the Faure--Kritzer
(`FK13`) polynomial bound `QMC.fkBound` and its dimensional recursion inequality.

## Main declarations

- `QMC.unitHalfOpenRightCube`, `QMC.localSubDiscrepancy`, `QMC.weightedStarDiscrepancy`,
  `QMC.weightedStarDiscrepancy_nonneg`, `QMC.weightedStarDiscrepancy_eq_max_sup`,
  `QMC.weightedStarDiscrepancy_eq_max_linfStarDiscrepancy`:
  weighted star discrepancy on `(0, 1]^s` and Pillichshammer's interchange identity.
- `QMC.fkA0`, `QMC.fkA1`, `QMC.fkCoeff`, `QMC.fkBound`, `QMC.fkBound_step`:
  Faure--Kritzer polynomial coefficients, monotonicity, and dimensional recursion bound.

## References

* Vishnupriya Anupindi, Peter Kritzer, *Reduced digital nets*, arXiv:2501.13659 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace QMC

/-! ### 1. Weighted star discrepancy and Pillichshammer's interchange -/

/-- The right-closed unit cube `(0, 1]^s` in `Fin s → ℝ`. -/
def unitHalfOpenRightCube (s : ℕ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1

/-- Definitional unfolding of `unitHalfOpenRightCube`. -/
lemma unitHalfOpenRightCube_def (s : ℕ) :
    unitHalfOpenRightCube s = Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1 := rfl

/-- Coordinatewise membership characterization of `unitHalfOpenRightCube`. -/
@[simp, grind =]
lemma mem_unitHalfOpenRightCube {s : ℕ} {x : Fin s → ℝ} :
    x ∈ unitHalfOpenRightCube s ↔ ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1 := by
  simp [unitHalfOpenRightCube_def]

private lemma ones_mem_unitHalfOpenRightCube (s : ℕ) :
    (fun _ : Fin s ↦ (1 : ℝ)) ∈ unitHalfOpenRightCube s :=
  mem_unitHalfOpenRightCube.2 fun _ ↦ ⟨zero_lt_one, le_rfl⟩

/-- Local normalized discrepancy of `P` restricted to the coordinate subset `u` at `x`. -/
noncomputable def localSubDiscrepancy {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (u : Finset (Fin s)) (x : Fin s → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun k : Fin N ↦ ∀ j ∈ u, P k j < x j).card : ℝ) / (N : ℝ) -
    ∏ j ∈ u, x j

/-- Definitional unfolding of `localSubDiscrepancy` using classical decidability. -/
lemma localSubDiscrepancy_def {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (u : Finset (Fin s)) (x : Fin s → ℝ) :
    localSubDiscrepancy P u x =
      ((@Finset.filter (Fin N) (fun k : Fin N ↦ ∀ j ∈ u, P k j < x j)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (N : ℝ) -
        ∏ j ∈ u, x j := by
  unfold localSubDiscrepancy
  exact congrArg (fun inst ↦ ((@Finset.filter (Fin N) (fun k : Fin N ↦ ∀ j ∈ u, P k j < x j)
    inst Finset.univ).card : ℝ) / (N : ℝ) - ∏ j ∈ u, x j) (Subsingleton.elim _ _)

/-- Card-filter unfolding of `localSubDiscrepancy` with an arbitrary `DecidablePred` instance. -/
@[simp, grind =]
lemma localSubDiscrepancy_eq_card_filter {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (u : Finset (Fin s)) (x : Fin s → ℝ)
    [DecidablePred fun k : Fin N ↦ ∀ j ∈ u, P k j < x j] :
    localSubDiscrepancy P u x =
      ((Finset.univ.filter fun k : Fin N ↦ ∀ j ∈ u, P k j < x j).card : ℝ) / (N : ℝ) -
        ∏ j ∈ u, x j := by
  rw [localSubDiscrepancy_def]
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

/-- Uniform bound `|localSubDiscrepancy P u x| ≤ 1` for `x ∈ (0, 1]^s` and `0 < N`. -/
theorem abs_localSubDiscrepancy_le_one {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (u : Finset (Fin s)) {x : Fin s → ℝ} (hx : x ∈ unitHalfOpenRightCube s) (hN : 0 < N) :
    |localSubDiscrepancy P u x| ≤ 1 := by
  classical
  rw [localSubDiscrepancy_eq_card_filter]
  have hmem := mem_unitHalfOpenRightCube.1 hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcard : ((Finset.univ.filter fun k : Fin N ↦ ∀ j ∈ u, P k j < x j).card : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin N)
  have hcard0 :
      0 ≤ ((Finset.univ.filter fun k : Fin N ↦ ∀ j ∈ u, P k j < x j).card : ℝ) / N := by
    positivity
  have hprod0 : 0 ≤ ∏ j ∈ u, x j :=
    Finset.prod_nonneg fun j _ ↦ (hmem j).1.le
  have hprod1 : ∏ j ∈ u, x j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (hmem j).1.le) (fun j _ ↦ (hmem j).2)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Relation between `localSubDiscrepancy` and `localDiscrepancy` of the coordinate projection
`projPoints P u`. -/
theorem localSubDiscrepancy_eq_localDiscrepancy_projPoints {N s : ℕ} {P : Fin N → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) (u : Finset (Fin s)) {x : Fin s → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hN : 0 < N) :
    localSubDiscrepancy P u x =
      NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
        (NumberTheory.Discrepancy.axisBox 0 fun i ↦ x (u.orderEmbOfFin rfl i)) / (N : ℝ) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hfilter :
      (Finset.univ.filter fun k : Fin N ↦ ∀ j ∈ u, P k j < x j) =
        Finset.univ.filter fun k : Fin N ↦
          projPoints P u k ∈
            NumberTheory.Discrepancy.axisBox 0 fun i ↦ x (u.orderEmbOfFin rfl i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      NumberTheory.Discrepancy.mem_axisBox, projPoints_apply, Pi.zero_apply, Set.mem_Ico]
    have hpk := hP k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
    constructor
    · intro h i
      exact ⟨(hpk _ (Set.mem_univ _)).1, h _ (Finset.orderEmbOfFin_mem u rfl i)⟩
    · intro h j hj
      let e := u.orderIsoOfFin rfl
      have he : u.orderEmbOfFin rfl (e.symm ⟨j, hj⟩) = j := by
        rw [← Finset.coe_orderIsoOfFin_apply u rfl (e.symm ⟨j, hj⟩)]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      have hi := (h (e.symm ⟨j, hj⟩)).2
      rwa [he] at hi
  have hvol :
      MeasureTheory.volume.real
          (NumberTheory.Discrepancy.axisBox 0 fun i ↦ x (u.orderEmbOfFin rfl i)) =
        ∏ j ∈ u, x j := by
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ hx _)]
    let e : Fin u.card ≃ u := (u.orderIsoOfFin rfl).toEquiv
    have hprod : ∏ i : Fin u.card, x (u.orderEmbOfFin rfl i) = ∏ j : u, x j.val := by
      refine Fintype.prod_equiv e (fun i ↦ x (u.orderEmbOfFin rfl i)) (fun j ↦ x j.val) fun i ↦ ?_
      rw [Equiv.coe_fn_mk]
      exact congrArg x (Finset.coe_orderIsoOfFin_apply u rfl i).symm
    rw [hprod, Finset.prod_coe_sort u x]
  rw [localSubDiscrepancy_eq_card_filter, NumberTheory.Discrepancy.localDiscrepancy_def,
    NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter, hvol]
  field_simp

/-- Weighted star discrepancy of an `N`-point configuration `P` in `ℝ^s` with weight family `γ`. -/
noncomputable def weightedStarDiscrepancy {N s : ℕ} (γ : Finset (Fin s) → ℝ)
    (P : Fin N → Fin s → ℝ) : ℝ :=
  if hs : 1 ≤ s then
    sSup ((fun x : Fin s → ℝ ↦
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hs⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦ γ u * |localSubDiscrepancy P u x|)) '' unitHalfOpenRightCube s)
  else 0

/-- Definitional unfolding of `weightedStarDiscrepancy`. -/
lemma weightedStarDiscrepancy_def {N s : ℕ} (γ : Finset (Fin s) → ℝ) (P : Fin N → Fin s → ℝ) :
    weightedStarDiscrepancy γ P =
      if hs : 1 ≤ s then
        sSup ((fun x : Fin s → ℝ ↦
          ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
            ⟨{⟨0, hs⟩}, Finset.mem_filter.2
              ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
            (fun u ↦ γ u * |localSubDiscrepancy P u x|)) '' unitHalfOpenRightCube s)
      else 0 := rfl

private lemma sSup_image_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun y ↦ c * y) '' S) = c * sSup S := by
  have hbdd_img : BddAbove ((fun y ↦ c * y) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨c * M, by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hy) hc⟩
  apply le_antisymm
  · exact csSup_le (hne.image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc)
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · obtain ⟨y₀, hy₀⟩ := hne
      rw [zero_mul]
      exact (zero_mul y₀).symm.le.trans (le_csSup hbdd_img ⟨y₀, hy₀, rfl⟩)
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le hne fun y hy ↦ (le_div_iff₀' hcpos).2 ?_
      exact le_csSup hbdd_img ⟨y, hy, rfl⟩

private lemma bddAbove_localSubDiscrepancy_abs {N s : ℕ} (P : Fin N → Fin s → ℝ)
    (u : Finset (Fin s)) (hN : 0 < N) :
    BddAbove ((fun x ↦ |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s) :=
  ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact abs_localSubDiscrepancy_le_one P u hx hN⟩

private lemma bddAbove_sup_weighted {N s : ℕ} (hs : 1 ≤ s) (γ : Finset (Fin s) → ℝ)
    (P : Fin N → Fin s → ℝ) (hN : 0 < N) :
    BddAbove ((fun x : Fin s → ℝ ↦
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hs⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦ γ u * |localSubDiscrepancy P u x|)) '' unitHalfOpenRightCube s) := by
  let S := (Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty
  let M : ℝ := S.sup' ⟨{⟨0, hs⟩}, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
    (fun u ↦ max (γ u) 0)
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.sup'_le _ _ fun u hu ↦ ?_
  have hle1 : |localSubDiscrepancy P u x| ≤ 1 := abs_localSubDiscrepancy_le_one P u hx hN
  have hmul : γ u * |localSubDiscrepancy P u x| ≤ max (γ u) 0 := by
    calc γ u * |localSubDiscrepancy P u x|
        ≤ max (γ u) 0 * |localSubDiscrepancy P u x| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ max (γ u) 0 * 1 := mul_le_mul_of_nonneg_left hle1 (le_max_right _ _)
      _ = max (γ u) 0 := mul_one _
  exact hmul.trans (Finset.le_sup' (fun u ↦ max (γ u) 0) hu)

/-- Nonnegativity of `weightedStarDiscrepancy` when all nonempty-subset weights are nonnegative. -/
theorem weightedStarDiscrepancy_nonneg {N s : ℕ} {γ : Finset (Fin s) → ℝ}
    (hγ : ∀ u, u.Nonempty → 0 ≤ γ u) (P : Fin N → Fin s → ℝ) :
    0 ≤ weightedStarDiscrepancy γ P := by
  rw [weightedStarDiscrepancy_def]
  split_ifs with hs
  · let u₀ : Finset (Fin s) := {⟨0, hs⟩}
    refine Real.sSup_nonneg fun y hy ↦ ?_
    rcases hy with ⟨x, _, rfl⟩
    have hu₀ : u₀ ∈ (Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
        Finset.singleton_nonempty _⟩
    have h0 : 0 ≤ γ u₀ * |localSubDiscrepancy P u₀ x| :=
      mul_nonneg (hγ u₀ (Finset.singleton_nonempty _)) (abs_nonneg _)
    exact h0.trans (Finset.le_sup' (fun u ↦ γ u * |localSubDiscrepancy P u x|) hu₀)
  · exact le_rfl

/-- Pillichshammer's interchange identity: the supremum over `x ∈ (0, 1]^s` of the weighted
maximum over nonempty coordinate subsets equals the weighted maximum of the subset suprema. -/
theorem weightedStarDiscrepancy_eq_max_sup {N s : ℕ} (hs : 1 ≤ s) {γ : Finset (Fin s) → ℝ}
    (hγ : ∀ u, u.Nonempty → 0 ≤ γ u) (P : Fin N → Fin s → ℝ) (hN : 0 < N) :
    weightedStarDiscrepancy γ P =
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hs⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦ γ u *
          sSup ((fun x ↦ |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s)) := by
  rw [weightedStarDiscrepancy_def, dite_eq_left hs]
  let S := (Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty
  let hS : S.Nonempty := ⟨{⟨0, hs⟩}, Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
  have hne : (unitHalfOpenRightCube s).Nonempty := ⟨fun _ ↦ 1, ones_mem_unitHalfOpenRightCube s⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine Finset.sup'_le hS _ fun u hu ↦ ?_
    have hu_ne : u.Nonempty := (Finset.mem_filter.1 hu).2
    have hle : |localSubDiscrepancy P u x| ≤
        sSup ((fun y ↦ |localSubDiscrepancy P u y|) '' unitHalfOpenRightCube s) :=
      le_csSup (bddAbove_localSubDiscrepancy_abs P u hN) ⟨x, hx, rfl⟩
    exact (mul_le_mul_of_nonneg_left hle (hγ u hu_ne)).trans
      (Finset.le_sup' (fun v ↦
        γ v * sSup ((fun y ↦ |localSubDiscrepancy P v y|) '' unitHalfOpenRightCube s)) hu)
  · refine Finset.sup'_le hS _ fun u hu ↦ ?_
    have hu_ne : u.Nonempty := (Finset.mem_filter.1 hu).2
    have hγu : 0 ≤ γ u := hγ u hu_ne
    have hsup_mul : γ u * sSup ((fun x ↦ |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s) =
        sSup ((fun x ↦ γ u * |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s) := by
      have himg : (fun x ↦ γ u * |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s =
          (fun y ↦ γ u * y) '' ((fun x ↦ |localSubDiscrepancy P u x|) ''
            unitHalfOpenRightCube s) :=
        Set.image_comp (fun y ↦ γ u * y) (fun x ↦ |localSubDiscrepancy P u x|)
          (unitHalfOpenRightCube s)
      rw [himg]
      exact (sSup_image_mul_of_nonneg hγu (hne.image _)
        (bddAbove_localSubDiscrepancy_abs P u hN)).symm
    rw [hsup_mul]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.le_sup' (fun v ↦ γ v * |localSubDiscrepancy P v x|) hu).trans
      (le_csSup (bddAbove_sup_weighted hs γ P hN) ⟨x, hx, rfl⟩)

/-- Restricting the supremum in `linfStarDiscrepancy` from `[0, 1]^d` to `(0, 1]^d` gives the
same value for point sets in `[0, 1)^d`. -/
theorem sSup_localDiscrepancy_unitHalfOpenRightCube_eq_linfStarDiscrepancy {d N : ℕ}
    (_hd : 1 ≤ d) {Q : Fin N → Fin d → ℝ} (_hQ : ∀ k, Q k ∈ halfOpenUnitCube d) :
    sSup ((fun t ↦ |NumberTheory.Discrepancy.localDiscrepancy Q
        (NumberTheory.Discrepancy.axisBox 0 t)|) '' unitHalfOpenRightCube d) =
      NumberTheory.Discrepancy.linfStarDiscrepancy Q := by
  rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  have hsub : unitHalfOpenRightCube d ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun t ht ↦ by
    have hm := mem_unitHalfOpenRightCube.1 ht
    exact ⟨fun i ↦ (hm i).1.le, fun i ↦ (hm i).2⟩
  have hne : (unitHalfOpenRightCube d).Nonempty := ⟨fun _ ↦ 1, ones_mem_unitHalfOpenRightCube d⟩
  have hbdd : BddAbove ((fun t ↦ |NumberTheory.Discrepancy.localDiscrepancy Q
      (NumberTheory.Discrepancy.axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1) := by
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine NumberTheory.Discrepancy.abs_localDiscrepancy_le Q ?_
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun i ↦ ht.1 i)]
    exact Finset.prod_le_one₀ (fun i _ ↦ ht.1 i) (fun i _ ↦ ht.2 i)
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact le_csSup hbdd ⟨t, hsub ht, rfl⟩
  · have hbdd_r : BddAbove ((fun t ↦ |NumberTheory.Discrepancy.localDiscrepancy Q
        (NumberTheory.Discrepancy.axisBox 0 t)|) '' unitHalfOpenRightCube d) :=
      hbdd.mono (Set.image_mono hsub)
    have hne_icc : (Set.Icc (0 : Fin d → ℝ) 1).Nonempty :=
      ⟨1, fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
    refine csSup_le (hne_icc.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases hpos : ∀ i, 0 < t i
    · refine le_csSup hbdd_r ⟨t, mem_unitHalfOpenRightCube.2 fun i ↦ ⟨hpos i, ht.2 i⟩, rfl⟩
    · push Not at hpos
      obtain ⟨i₀, hi₀⟩ := hpos
      have hti₀ : t i₀ = 0 := le_antisymm hi₀ (ht.1 i₀)
      have hempty : NumberTheory.Discrepancy.axisBox (0 : Fin d → ℝ) t = ∅ := by
        ext z
        simp only [NumberTheory.Discrepancy.mem_axisBox, Pi.zero_apply, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false]
        intro h
        linarith [(h i₀).1, (h i₀).2, hti₀]
      dsimp only
      rw [hempty, NumberTheory.Discrepancy.localDiscrepancy_empty, abs_zero]
      exact (abs_nonneg _).trans
        (le_csSup hbdd_r ⟨fun _ ↦ 1, ones_mem_unitHalfOpenRightCube d, rfl⟩)

/-- Weighted star discrepancy expressed directly via `linfStarDiscrepancy` of projections. -/
theorem weightedStarDiscrepancy_eq_max_linfStarDiscrepancy {N s : ℕ} (hs : 1 ≤ s) (hN : 0 < N)
    {γ : Finset (Fin s) → ℝ} (hγ : ∀ u, u.Nonempty → 0 ≤ γ u) {P : Fin N → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) :
    weightedStarDiscrepancy γ P =
      ((Finset.univ : Finset (Fin s)).powerset.filter Finset.Nonempty).sup'
        ⟨{⟨0, hs⟩}, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.singleton_nonempty _⟩⟩
        (fun u ↦
          γ u * NumberTheory.Discrepancy.linfStarDiscrepancy (projPoints P u) / (N : ℝ)) := by
  rw [weightedStarDiscrepancy_eq_max_sup hs hγ P hN]
  refine Finset.sup'_congr _ rfl fun u hu ↦ ?_
  have hu_ne : u.Nonempty := (Finset.mem_filter.1 hu).2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  let e : Fin u.card ≃o u := u.orderIsoOfFin rfl
  have himg : (fun x : Fin s → ℝ ↦ |localSubDiscrepancy P u x|) '' unitHalfOpenRightCube s =
      (fun y ↦ (1 / (N : ℝ)) * y) '' ((fun t : Fin u.card → ℝ ↦
        |NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
          (NumberTheory.Discrepancy.axisBox 0 t)|) '' unitHalfOpenRightCube u.card) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_mem := mem_unitHalfOpenRightCube.1 hx
      let t : Fin u.card → ℝ := fun i ↦ x (u.orderEmbOfFin rfl i)
      refine ⟨|NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
          (NumberTheory.Discrepancy.axisBox 0 t)|,
        ⟨t, mem_unitHalfOpenRightCube.2 fun i ↦ hx_mem _, rfl⟩, ?_⟩
      rw [localSubDiscrepancy_eq_localDiscrepancy_projPoints hP u (fun j ↦ (hx_mem j).1.le) hN,
        abs_div, abs_of_pos hNpos]
      ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have ht_mem := mem_unitHalfOpenRightCube.1 ht
      let x : Fin s → ℝ := fun j ↦ if hj : j ∈ u then t (e.symm ⟨j, hj⟩) else 1
      have hx_mem : x ∈ unitHalfOpenRightCube s := mem_unitHalfOpenRightCube.2 fun j ↦ by
        dsimp only [x]; split_ifs
        · exact ht_mem _
        · exact ⟨zero_lt_one, le_rfl⟩
      have hxt : (fun i : Fin u.card ↦ x (u.orderEmbOfFin rfl i)) = t := by
        ext i
        have hi_mem : (u.orderEmbOfFin rfl i) ∈ u := Finset.orderEmbOfFin_mem u rfl i
        have hcoe : u.orderEmbOfFin rfl i = (e i).val :=
          (Finset.coe_orderIsoOfFin_apply u rfl i).symm
        dsimp only [x]
        rw [dite_eq_left hi_mem]
        congr 1
        exact e.symm_apply_eq.2 (Subtype.ext hcoe.symm)
      refine ⟨x, hx_mem, ?_⟩
      rw [localSubDiscrepancy_eq_localDiscrepancy_projPoints hP u
        (fun j ↦ (mem_unitHalfOpenRightCube.1 hx_mem j).1.le) hN, hxt, abs_div, abs_of_pos hNpos]
      ring
  have hproj_cube : ∀ k, projPoints P u k ∈ halfOpenUnitCube u.card :=
    projPoints_mem_halfOpenUnitCube hP u
  have hne_u : ((fun t : Fin u.card → ℝ ↦
      |NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
        (NumberTheory.Discrepancy.axisBox 0 t)|) '' unitHalfOpenRightCube u.card).Nonempty :=
    ⟨_, ⟨fun _ ↦ 1, ones_mem_unitHalfOpenRightCube u.card, rfl⟩⟩
  have hbdd_u : BddAbove ((fun t : Fin u.card → ℝ ↦
      |NumberTheory.Discrepancy.localDiscrepancy (projPoints P u)
        (NumberTheory.Discrepancy.axisBox 0 t)|) '' unitHalfOpenRightCube u.card) := by
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine NumberTheory.Discrepancy.abs_localDiscrepancy_le (projPoints P u) ?_
    rw [NumberTheory.Discrepancy.volume_real_axisBox_zero
      (fun i ↦ (mem_unitHalfOpenRightCube.1 ht i).1.le)]
    exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitHalfOpenRightCube.1 ht i).1.le)
      (fun i _ ↦ (mem_unitHalfOpenRightCube.1 ht i).2)
  rw [himg, sSup_image_mul_of_nonneg h1N hne_u hbdd_u,
    sSup_localDiscrepancy_unitHalfOpenRightCube_eq_linfStarDiscrepancy
      (Finset.Nonempty.card_pos hu_ne) hproj_cube]
  ring

/-! ### 2. Faure--Kritzer coefficients and dimensional recursion -/

/-- Base-`b` leading constant `A_0(b)` in the Faure--Kritzer discrepancy bound. -/
noncomputable def fkA0 (b : ℕ) : ℝ :=
  if Even b then (b + 8 : ℝ) / 4 else (b + 4 : ℝ) / 2

lemma fkA0_def (b : ℕ) :
    fkA0 b = if Even b then (b + 8 : ℝ) / 4 else (b + 4 : ℝ) / 2 := rfl

lemma fkA0_even {b : ℕ} (hb : Even b) : fkA0 b = (b + 8 : ℝ) / 4 := by
  rw [fkA0_def, ite_eq_left hb]

lemma fkA0_odd {b : ℕ} (hb : ¬ Even b) : fkA0 b = (b + 4 : ℝ) / 2 := by
  rw [fkA0_def, ite_eq_right hb]

lemma seven_four_le_fkA0 {b : ℕ} (hb : 2 ≤ b) : (7 / 4 : ℝ) ≤ fkA0 b := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [fkA0_def]
  split_ifs <;> linarith

/-- Base-`b` linear coefficient `A_1(b)` in the 2D Faure--Kritzer discrepancy bound. -/
noncomputable def fkA1 (b : ℕ) : ℝ :=
  if Even b then (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) else ((b : ℝ) - 1) / 4

lemma fkA1_def (b : ℕ) :
    fkA1 b = if Even b then (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) else ((b : ℝ) - 1) / 4 := rfl

lemma fkA1_even {b : ℕ} (hb : Even b) : fkA1 b = (b : ℝ) ^ 2 / (4 * ((b : ℝ) + 1)) := by
  rw [fkA1_def, ite_eq_left hb]

lemma fkA1_odd {b : ℕ} (hb : ¬ Even b) : fkA1 b = ((b : ℝ) - 1) / 4 := by
  rw [fkA1_def, ite_eq_right hb]

lemma fkA1_nonneg {b : ℕ} (hb : 2 ≤ b) : 0 ≤ fkA1 b := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hsub : 0 ≤ (b : ℝ) - 1 := by linarith
  rw [fkA1_def]
  split_ifs <;> positivity

/-- Coefficient of `(m - t)^v` in the `d`-dimensional Faure--Kritzer bound. -/
noncomputable def fkCoeff (b d v : ℕ) : ℝ :=
  (Nat.choose (d - 2) v : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - v) *
      ((b - 1 : ℝ) ^ v / ((2 : ℝ) ^ v * (Nat.factorial v : ℝ))) *
      (fkA0 b + (d : ℝ) ^ 2 - 4) +
    if 1 ≤ v then
      (Nat.choose (d - 2) (v - 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - v) *
        ((b - 1 : ℝ) ^ (v - 1) / ((2 : ℝ) ^ (v - 1) * (Nat.factorial v : ℝ))) * fkA1 b
    else 0

lemma fkCoeff_def (b d v : ℕ) :
    fkCoeff b d v =
      (Nat.choose (d - 2) v : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - v) *
          ((b - 1 : ℝ) ^ v / ((2 : ℝ) ^ v * (Nat.factorial v : ℝ))) *
          (fkA0 b + (d : ℝ) ^ 2 - 4) +
        if 1 ≤ v then
          (Nat.choose (d - 2) (v - 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - v) *
            ((b - 1 : ℝ) ^ (v - 1) / ((2 : ℝ) ^ (v - 1) * (Nat.factorial v : ℝ))) * fkA1 b
        else 0 := rfl

@[simp]
lemma fkCoeff_two_zero (b : ℕ) : fkCoeff b 2 0 = fkA0 b := by
  simp [fkCoeff_def]
  ring

@[simp]
lemma fkCoeff_two_one (b : ℕ) : fkCoeff b 2 1 = fkA1 b := by
  simp [fkCoeff_def]

lemma fkCoeff_nonneg {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (v : ℕ) : 0 ≤ fkCoeff b d v := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : (7 / 4 : ℝ) ≤ fkA0 b := seven_four_le_fkA0 hb
  have hA1 : 0 ≤ fkA1 b := fkA1_nonneg hb
  have hsub : 0 ≤ (b : ℝ) - 1 := by linarith
  have hA0_d : 0 ≤ fkA0 b + (d : ℝ) ^ 2 - 4 := by nlinarith
  rw [fkCoeff_def]
  refine add_nonneg (by positivity) ?_
  split_ifs
  · positivity
  · exact le_rfl

lemma fkCoeff_mono_dim {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) {v : ℕ} (_hv : v ≤ d - 1) :
    fkCoeff b d v ≤ fkCoeff b (d + 1) v := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : (1 : ℝ) ≤ (b + 2 : ℝ) / 2 := by linarith
  have hsub : 0 ≤ (b : ℝ) - 1 := by linarith
  have hA0_d : 0 ≤ fkA0 b + (d : ℝ) ^ 2 - 4 := by nlinarith [seven_four_le_fkA0 hb]
  have hA1 : 0 ≤ fkA1 b := fkA1_nonneg hb
  rw [fkCoeff_def, fkCoeff_def]
  refine add_le_add ?_ ?_
  · have hc : (Nat.choose (d - 2) v : ℝ) ≤ Nat.choose (d + 1 - 2) v := by
      exact_mod_cast Nat.choose_le_choose v (by omega)
    have hp : ((b + 2 : ℝ) / 2) ^ (d - 2 - v) ≤ ((b + 2 : ℝ) / 2) ^ (d + 1 - 2 - v) :=
      pow_le_pow_right₀ hα (by omega)
    have hAd : fkA0 b + (d : ℝ) ^ 2 - 4 ≤ fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4 := by
      push_cast; nlinarith
    gcongr
  · split_ifs
    · have hc : (Nat.choose (d - 2) (v - 1) : ℝ) ≤ Nat.choose (d + 1 - 2) (v - 1) := by
        exact_mod_cast Nat.choose_le_choose (v - 1) (by omega)
      have hp : ((b + 2 : ℝ) / 2) ^ (d - 1 - v) ≤ ((b + 2 : ℝ) / 2) ^ (d + 1 - 1 - v) :=
        pow_le_pow_right₀ hα (by omega)
      gcongr
    · exact le_rfl

/-- Dimension-`d` Faure--Kritzer polynomial factor `∑_{v < d} fkCoeff b d v * n^v`. -/
noncomputable def fkBound (b d n : ℕ) : ℝ :=
  ∑ v ∈ Finset.range d, fkCoeff b d v * (n : ℝ) ^ v

lemma fkBound_def (b d n : ℕ) :
    fkBound b d n = ∑ v ∈ Finset.range d, fkCoeff b d v * (n : ℝ) ^ v := rfl

lemma fkBound_nonneg {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (n : ℕ) : 0 ≤ fkBound b d n :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (fkCoeff_nonneg hb hd v) (by positivity)

lemma fkBound_mono_n {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    fkBound b d n₁ ≤ fkBound b d n₂ := by
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (fkCoeff_nonneg hb hd v)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hn) v

lemma fkBound_mono_dim {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (n : ℕ) :
    fkBound b d n ≤ fkBound b (d + 1) n := by
  rw [fkBound_def, fkBound_def, Finset.sum_range_succ]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun v hv ↦ ?_)
    (mul_nonneg (fkCoeff_nonneg hb (by omega) d) (by positivity))
  have hv_le : v ≤ d - 1 := by rw [Finset.mem_range] at hv; omega
  exact mul_le_mul_of_nonneg_right (fkCoeff_mono_dim hb hd hv_le) (by positivity)

@[simp]
lemma fkBound_two (b n : ℕ) : fkBound b 2 n = fkA0 b + fkA1 b * (n : ℝ) := by
  rw [fkBound_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma sub_mul_sum_pow_eq (x y : ℝ) :
    ∀ m : ℕ, (x - y) * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) = x ^ m - y ^ m
  | 0 => by simp
  | m + 1 => by
    have hsplit : ∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) =
        y ^ m + ∑ k ∈ Finset.range m, x ^ (k + 1) * y ^ (m - 1 - k) := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [show m - (k + 1) = m - 1 - k by omega]
    have hpull : ∑ k ∈ Finset.range m, x ^ (k + 1) * y ^ (m - 1 - k) =
        x * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    simp only [Nat.add_sub_cancel]
    rw [hsplit, hpull]
    have hih := sub_mul_sum_pow_eq x y m
    linear_combination x * hih

private lemma sum_range_pow_le (v n : ℕ) :
    ∑ u ∈ Finset.range n, (u : ℝ) ^ v ≤ (n : ℝ) ^ (v + 1) / ((v : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hvpos : (0 : ℝ) < (v : ℝ) + 1 := by positivity
    refine (add_le_add_left ih _).trans ?_
    rw [div_add' _ _ _ hvpos.ne', div_le_div_iff_of_pos_right hvpos]
    have hbin : ((n + 1 : ℕ) : ℝ) ^ (v + 1) - (n : ℝ) ^ (v + 1) =
        ∑ k ∈ Finset.range (v + 1), ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ (v - k) := by
      have h := sub_mul_sum_pow_eq (((n + 1 : ℕ) : ℝ)) (n : ℝ) (v + 1)
      have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub, one_mul] at h
      simpa only [Nat.add_sub_cancel] using h.symm
    have hsum_ge : ((v : ℝ) + 1) * (n : ℝ) ^ v ≤
        ∑ k ∈ Finset.range (v + 1), ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ (v - k) := by
      calc ((v : ℝ) + 1) * (n : ℝ) ^ v
          = ∑ _k ∈ Finset.range (v + 1), (n : ℝ) ^ v := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ k ∈ Finset.range (v + 1), ((n + 1 : ℕ) : ℝ) ^ k * (n : ℝ) ^ (v - k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            have hpow : (n : ℝ) ^ v = (n : ℝ) ^ k * (n : ℝ) ^ (v - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow]
            gcongr
            exact_mod_cast Nat.le_succ n
    linarith [hbin, hsum_ge]

private lemma fkCoeff_zero_step {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    fkCoeff b d 0 + 1 ≤ fkCoeff b (d + 1) 0 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hAd : (7 / 4 : ℝ) ≤ fkA0 b + (d : ℝ) ^ 2 - 4 := by nlinarith [seven_four_le_fkA0 hb]
  have hAd1 : fkA0 b + (d : ℝ) ^ 2 - 4 ≤ fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4 := by
    push_cast; nlinarith
  rw [fkCoeff_def, fkCoeff_def]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, Nat.factorial_zero,
    mul_one, div_one, one_mul, Nat.add_sub_cancel]
  rw [ite_eq_right (by omega : ¬ 1 ≤ 0), ite_eq_right (by omega : ¬ 1 ≤ 0),
    add_zero, add_zero, show d + 1 - 2 = (d - 2) + 1 by omega, pow_succ' ((b + 2 : ℝ) / 2)]
  have hpow_le : (1 : ℝ) ≤ ((b + 2 : ℝ) / 2) ^ (d - 2) := one_le_pow₀ (by linarith)
  have h1 : 0 ≤ ((b + 2 : ℝ) / 2) ^ (d - 2) * (fkA0 b + (d : ℝ) ^ 2 - 4) := by positivity
  have hmul : 2 * (((b + 2 : ℝ) / 2) ^ (d - 2) * (fkA0 b + (d : ℝ) ^ 2 - 4)) ≤
      ((b + 2 : ℝ) / 2) * ((b + 2 : ℝ) / 2) ^ (d - 2) *
        (fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4) := by
    calc 2 * (((b + 2 : ℝ) / 2) ^ (d - 2) * (fkA0 b + (d : ℝ) ^ 2 - 4))
        ≤ ((b + 2 : ℝ) / 2) * (((b + 2 : ℝ) / 2) ^ (d - 2) * (fkA0 b + (d : ℝ) ^ 2 - 4)) := by
          gcongr; linarith
      _ ≤ ((b + 2 : ℝ) / 2) * ((b + 2 : ℝ) / 2) ^ (d - 2) *
            (fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4) := by
          rw [mul_assoc]; gcongr
  nlinarith

lemma fkBound_add_one_le_dim {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (n : ℕ) :
    fkBound b d n + 1 ≤ fkBound b (d + 1) n := by
  have hdpos : 0 < d := by omega
  have h0 : fkCoeff b d 0 + 1 ≤ fkCoeff b (d + 1) 0 := fkCoeff_zero_step hb hd
  have hrange : Finset.range d = Finset.range ((d - 1) + 1) := by rw [Nat.sub_add_cancel hdpos]
  have htail :
      ∑ v ∈ Finset.range (d - 1), fkCoeff b d (v + 1) * (n : ℝ) ^ (v + 1) ≤
        ∑ v ∈ Finset.range d, fkCoeff b (d + 1) (v + 1) * (n : ℝ) ^ (v + 1) := by
    rw [hrange, Finset.sum_range_succ]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun v hv ↦ ?_)
      (mul_nonneg (fkCoeff_nonneg hb (by omega) _) (by positivity))
    have hv_le : v + 1 ≤ d - 1 := by rw [Finset.mem_range] at hv; omega
    exact mul_le_mul_of_nonneg_right (fkCoeff_mono_dim hb hd hv_le) (by positivity)
  have hL : fkBound b d n =
      fkCoeff b d 0 + ∑ v ∈ Finset.range (d - 1), fkCoeff b d (v + 1) * (n : ℝ) ^ (v + 1) := by
    rw [fkBound_def, hrange, Finset.sum_range_succ']
    simp only [pow_zero, mul_one]; ring
  have hR : fkBound b (d + 1) n = fkCoeff b (d + 1) 0 +
      ∑ v ∈ Finset.range d, fkCoeff b (d + 1) (v + 1) * (n : ℝ) ^ (v + 1) := by
    rw [fkBound_def, Finset.sum_range_succ']
    simp only [pow_zero, mul_one]; ring
  rw [hL, hR]
  linarith

private lemma fkCoeff_step_term {b d w : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    (1 / 2 : ℝ) * fkCoeff b d (w + 1) +
        fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) ≤
      fkCoeff b (d + 1) (w + 1) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : 0 ≤ (b : ℝ) - 1 := by linarith
  have hAd0 : 0 ≤ fkA0 b + (d : ℝ) ^ 2 - 4 := by nlinarith [seven_four_le_fkA0 hb]
  have hAd1 : fkA0 b + (d : ℝ) ^ 2 - 4 ≤ fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4 := by
    push_cast; nlinarith
  have hA1 : 0 ≤ fkA1 b := fkA1_nonneg hb
  have hfac_succ : ((Nat.factorial (w + 1) : ℕ) : ℝ) = ((w : ℝ) + 1) * (Nat.factorial w : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hwpos : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hfac_w : (Nat.factorial w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero w)
  have hβ1 : ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial w : ℝ))) *
      ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) =
      (b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ)) := by
    rw [pow_succ', hfac_succ, pow_succ' 2 w]; field_simp
  rw [fkCoeff_def, fkCoeff_def, fkCoeff_def]
  simp only [Nat.add_sub_cancel]
  rw [ite_eq_left (by omega : 1 ≤ w + 1), ite_eq_left (by omega : 1 ≤ w + 1),
    show d + 1 - 2 = d - 1 by omega]
  have hpart1 :
      (1 / 2 : ℝ) * ((Nat.choose (d - 2) (w + 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - (w + 1)) *
          ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
          (fkA0 b + (d : ℝ) ^ 2 - 4)) +
        ((Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - w) *
          ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial w : ℝ))) *
          (fkA0 b + (d : ℝ) ^ 2 - 4)) * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) ≤
      (Nat.choose (d - 1) (w + 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
          ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
          (fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4) := by
    have hbinom : (Nat.choose (d - 1) (w + 1) : ℝ) =
        (Nat.choose (d - 2) (w + 1) : ℝ) + (Nat.choose (d - 2) w : ℝ) := by
      rw [show d - 1 = (d - 2) + 1 by omega, Nat.choose_succ_succ]; push_cast; ring
    have ht1 : (1 / 2 : ℝ) * ((Nat.choose (d - 2) (w + 1) : ℝ) *
        ((b + 2 : ℝ) / 2) ^ (d - 2 - (w + 1)) *
        ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
        (fkA0 b + (d : ℝ) ^ 2 - 4)) ≤
        (Nat.choose (d - 2) (w + 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
          ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
          (fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4) := by
      by_cases hw : w + 1 ≤ d - 2
      · have hpow_a : (1 / 2 : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - (w + 1)) ≤
            ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) := by
          rw [show d - 1 - (w + 1) = (d - 2 - (w + 1)) + 1 by omega, pow_succ']
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (b + 2 : ℝ) / 2) (d - 2 - (w + 1))]
        rw [show (1 / 2 : ℝ) * ((Nat.choose (d - 2) (w + 1) : ℝ) *
            ((b + 2 : ℝ) / 2) ^ (d - 2 - (w + 1)) *
            ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
            (fkA0 b + (d : ℝ) ^ 2 - 4)) =
            (Nat.choose (d - 2) (w + 1) : ℝ) *
              ((1 / 2 : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - (w + 1))) *
              ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
              (fkA0 b + (d : ℝ) ^ 2 - 4) by ring]
        gcongr
      · simp [Nat.choose_eq_zero_of_lt (by omega : d - 2 < w + 1)]
    have ht2 : ((Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - w) *
        ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial w : ℝ))) *
        (fkA0 b + (d : ℝ) ^ 2 - 4)) * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) ≤
        (Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
          ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
          (fkA0 b + ((d + 1 : ℕ) : ℝ) ^ 2 - 4) := by
      rw [show ((Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - w) *
          ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial w : ℝ))) *
          (fkA0 b + (d : ℝ) ^ 2 - 4)) * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) =
          (Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 2 - w) *
            ((b - 1 : ℝ) ^ (w + 1) / ((2 : ℝ) ^ (w + 1) * (Nat.factorial (w + 1) : ℝ))) *
            (fkA0 b + (d : ℝ) ^ 2 - 4) by rw [← hβ1]; ring,
        show d - 1 - (w + 1) = d - 2 - w by omega]
      gcongr
    rw [hbinom]; nlinarith [ht1, ht2]
  have hpart2 :
      (1 / 2 : ℝ) * ((Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
          ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b) +
        (if 1 ≤ w then
          (Nat.choose (d - 2) (w - 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - w) *
            ((b - 1 : ℝ) ^ (w - 1) / ((2 : ℝ) ^ (w - 1) * (Nat.factorial w : ℝ))) * fkA1 b
        else 0) * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) ≤
      (Nat.choose (d - 1) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - (w + 1)) *
        ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b := by
    rcases Nat.eq_zero_or_pos w with rfl | hwpos_nat
    · rw [ite_eq_right (by omega : ¬ 1 ≤ 0)]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_add, pow_zero, Nat.factorial_one,
        mul_one, div_one, one_mul, zero_mul, add_zero]
      rw [show d - 1 - 1 = d - 2 by omega, show d - 1 = (d - 2) + 1 by omega,
        pow_succ' ((b + 2 : ℝ) / 2)]
      calc (1 / 2 : ℝ) * (((b + 2 : ℝ) / 2) ^ (d - 2) * fkA1 b)
          ≤ ((b + 2 : ℝ) / 2) * (((b + 2 : ℝ) / 2) ^ (d - 2) * fkA1 b) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((b + 2 : ℝ) / 2) * ((b + 2 : ℝ) / 2) ^ (d - 2) * fkA1 b := by ring
    · rw [ite_eq_left (by omega : 1 ≤ w)]
      have hbinom : (Nat.choose (d - 1) w : ℝ) =
          (Nat.choose (d - 2) w : ℝ) + (Nat.choose (d - 2) (w - 1) : ℝ) := by
        rw [show d - 1 = (d - 2) + 1 by omega, ← Nat.sub_add_cancel hwpos_nat,
          Nat.choose_succ_succ]
        push_cast; ring
      have ht1 : (1 / 2 : ℝ) * ((Nat.choose (d - 2) w : ℝ) *
          ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
          ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b) ≤
          (Nat.choose (d - 2) w : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - (w + 1)) *
            ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b := by
        by_cases hw : w + 1 ≤ d - 1
        · have hpow_a : (1 / 2 : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) ≤
              ((b + 2 : ℝ) / 2) ^ (d - (w + 1)) := by
            rw [show d - (w + 1) = (d - 1 - (w + 1)) + 1 by omega, pow_succ']
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (b + 2 : ℝ) / 2) (d - 1 - (w + 1))]
          rw [show (1 / 2 : ℝ) * ((Nat.choose (d - 2) w : ℝ) *
              ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1)) *
              ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b) =
              (Nat.choose (d - 2) w : ℝ) *
                ((1 / 2 : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - (w + 1))) *
                ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b by ring]
          gcongr
        · simp [Nat.choose_eq_zero_of_lt (by omega : d - 2 < w)]
      have ht2 : ((Nat.choose (d - 2) (w - 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - 1 - w) *
          ((b - 1 : ℝ) ^ (w - 1) / ((2 : ℝ) ^ (w - 1) * (Nat.factorial w : ℝ))) * fkA1 b) *
          ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) =
          (Nat.choose (d - 2) (w - 1) : ℝ) * ((b + 2 : ℝ) / 2) ^ (d - (w + 1)) *
            ((b - 1 : ℝ) ^ w / ((2 : ℝ) ^ w * (Nat.factorial (w + 1) : ℝ))) * fkA1 b := by
        have hpow_w : (b - 1 : ℝ) ^ w = (b - 1 : ℝ) * (b - 1 : ℝ) ^ (w - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hwpos_nat, pow_succ']
        have hpow_2w : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hwpos_nat, pow_succ']
        rw [show d - (w + 1) = d - 1 - w by omega, hfac_succ, hpow_w, hpow_2w]
        have hpow2_ne : (2 : ℝ) ^ (w - 1) ≠ 0 := by positivity
        field_simp
      rw [hbinom]; linarith [ht1, ht2]
  linarith [hpart1, hpart2]

/-- Dimensional recursion inequality for `fkBound`: the inductive bound at dimension `d`
propagates to `d + 1`. -/
theorem fkBound_step {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (n : ℕ) :
    (1 / 2 : ℝ) * fkBound b d n + (1 / 2 : ℝ) * fkBound b d 0 +
        (((b : ℝ) - 1) / 2) * (∑ u ∈ Finset.range n, fkBound b d u) + 1 ≤
      fkBound b (d + 1) n := by
  have hdpos : 0 < d := by omega
  have hsub : 0 ≤ (b : ℝ) - 1 := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hfk0 : fkBound b d 0 = fkCoeff b d 0 := by
    rw [fkBound_def, ← Nat.sub_add_cancel hdpos, Finset.sum_range_succ']
    simp [Nat.sub_add_cancel hdpos]
  have hfk_n : fkBound b d n =
      fkCoeff b d 0 + ∑ w ∈ Finset.range d, fkCoeff b d (w + 1) * (n : ℝ) ^ (w + 1) := by
    rw [fkBound_def, ← Nat.sub_add_cancel hdpos, Finset.sum_range_succ']
    rw [Nat.sub_add_cancel hdpos]
    have hc_last : fkCoeff b d d = 0 := by
      rw [fkCoeff_def]
      have hc1 : Nat.choose (d - 2) d = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose (d - 2) (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]
    have htail : ∑ w ∈ Finset.range d, fkCoeff b d (w + 1) * (n : ℝ) ^ (w + 1) =
        ∑ w ∈ Finset.range (d - 1), fkCoeff b d (w + 1) * (n : ℝ) ^ (w + 1) +
          fkCoeff b d d * (n : ℝ) ^ d := by
      conv_lhs => rw [← Nat.sub_add_cancel hdpos, Finset.sum_range_succ, Nat.sub_add_cancel hdpos]
    rw [htail, hc_last, zero_mul, add_zero]; simp only [pow_zero, mul_one]; ring
  have hsum_u : (((b : ℝ) - 1) / 2) * (∑ u ∈ Finset.range n, fkBound b d u) ≤
      ∑ w ∈ Finset.range d,
        fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) * (n : ℝ) ^ (w + 1) := by
    simp_rw [fkBound_def]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.mul_sum]
    have hc0 : 0 ≤ fkCoeff b d w := fkCoeff_nonneg hb hd w
    have hpow_le := sum_range_pow_le w n
    calc (((b : ℝ) - 1) / 2) * (fkCoeff b d w * ∑ u ∈ Finset.range n, (u : ℝ) ^ w)
        = ((((b : ℝ) - 1) / 2) * fkCoeff b d w) * ∑ u ∈ Finset.range n, (u : ℝ) ^ w := by ring
      _ ≤ ((((b : ℝ) - 1) / 2) * fkCoeff b d w) * ((n : ℝ) ^ (w + 1) / ((w : ℝ) + 1)) := by
          gcongr
      _ = fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) * (n : ℝ) ^ (w + 1) := by ring
  have hfk_d1 : fkBound b (d + 1) n =
      fkCoeff b (d + 1) 0 +
        ∑ w ∈ Finset.range d, fkCoeff b (d + 1) (w + 1) * (n : ℝ) ^ (w + 1) := by
    rw [fkBound_def, Finset.sum_range_succ']
    simp only [pow_zero, mul_one]; ring
  rw [hfk0, hfk_n, hfk_d1]
  have hsum_terms :
      ∑ w ∈ Finset.range d,
          ((1 / 2 : ℝ) * fkCoeff b d (w + 1) +
            fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1))) * (n : ℝ) ^ (w + 1) ≤
        ∑ w ∈ Finset.range d, fkCoeff b (d + 1) (w + 1) * (n : ℝ) ^ (w + 1) :=
    Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_right (fkCoeff_step_term hb hd) (by positivity)
  have hsplit_sum :
      (1 / 2 : ℝ) * ∑ w ∈ Finset.range d, fkCoeff b d (w + 1) * (n : ℝ) ^ (w + 1) +
        ∑ w ∈ Finset.range d,
          fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1)) * (n : ℝ) ^ (w + 1) =
      ∑ w ∈ Finset.range d,
          ((1 / 2 : ℝ) * fkCoeff b d (w + 1) +
            fkCoeff b d w * ((((b : ℝ) - 1) / 2) / ((w : ℝ) + 1))) * (n : ℝ) ^ (w + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  linarith [fkCoeff_zero_step hb hd, hsum_u, hsum_terms, hsplit_sum]


end QMC

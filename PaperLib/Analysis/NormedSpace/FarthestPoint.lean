module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Farthest Distance, Remotal Sets, and Uniquely Remotal Sets in Normed Spaces

This module develops the foundational theory of farthest points in seminormed and normed spaces:
the point-to-set farthest distance function `NormedSpace.farthestDist`, the set-to-set farthest
distance `NormedSpace.farthestSetDist`, remotal sets `NormedSpace.IsRemotal`, uniquely remotal sets
`NormedSpace.IsUniquelyRemotal`, the single-valued farthest point selector
`NormedSpace.farthestPoint`, farthest centers `NormedSpace.IsFarthestCenter`, and Klee's
farthest point conjecture `NormedSpace.FarthestPointConjecture`.

## Main declarations

* `NormedSpace.farthestDist`, `NormedSpace.farthestDist_def`, `NormedSpace.farthestDist_nonneg`,
  `NormedSpace.norm_sub_le_farthestDist`, `NormedSpace.farthestDist_le`,
  `NormedSpace.farthestDist_singleton`: point-to-set farthest distance and basic bounds.
* `NormedSpace.farthestSetDist`, `NormedSpace.farthestSetDist_def`,
  `NormedSpace.norm_sub_le_farthestSetDist`, `NormedSpace.farthestSetDist_le`,
  `NormedSpace.farthestSetDist_symm`, `NormedSpace.farthestSetDist_singleton_right`:
  set-to-set farthest distance.
* `NormedSpace.IsRemotal`, `NormedSpace.IsUniquelyRemotal`, `NormedSpace.farthestPoint`,
  `NormedSpace.farthestPoint_mem`, `NormedSpace.norm_sub_farthestPoint`,
  `NormedSpace.farthestPoint_eq_iff`, `NormedSpace.norm_sub_lt_norm_sub_farthestPoint`:
  remotal and uniquely remotal sets and the farthest point mapping.
* `NormedSpace.isUniquelyRemotal_singleton`, `NormedSpace.isUniquelyRemotal_image_affine`,
  `NormedSpace.farthestPoint_image_affine`, `NormedSpace.isUniquelyRemotal_real_subsingleton`:
  singleton and affine invariance properties, and the one-dimensional real characterization.
* `NormedSpace.IsFarthestCenter`, `NormedSpace.FarthestPointConjecture`:
  farthest centers and Klee's conjecture that every uniquely remotal subset of a real normed
  space is a singleton.

## References

* A. Yousef, R. Khalil, B. Mutabagani, *On the farthest point problem in Banach spaces*,
  arXiv:1903.00294 (2019) (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace NormedSpace

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The point-to-set farthest distance `D(x, E) = sup {‖x - e‖ | e ∈ E}` in a seminormed group. -/
@[expose] noncomputable def farthestDist (E : Set X) (x : X) : ℝ :=
  sSup ((fun e ↦ ‖x - e‖) '' E)

theorem farthestDist_def (E : Set X) (x : X) :
    farthestDist E x = sSup ((fun e ↦ ‖x - e‖) '' E) :=
  rfl

theorem farthestDist_nonneg (E : Set X) (x : X) : 0 ≤ farthestDist E x := by
  rw [farthestDist_def]
  apply Real.sSup_nonneg
  rintro _ ⟨e, _, rfl⟩
  exact norm_nonneg _

private lemma bddAbove_image_norm_sub {E : Set X} (hE : Bornology.IsBounded E) (x : X) :
    BddAbove ((fun e ↦ ‖x - e‖) '' E) := by
  obtain ⟨C, hC⟩ := hE.subset_closedBall x
  refine ⟨C, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  have hxe : dist e x ≤ C := mem_closedBall.mp (hC he)
  rwa [dist_eq_norm, norm_sub_rev] at hxe

theorem norm_sub_le_farthestDist {E : Set X} (hE : Bornology.IsBounded E) {e : X} (he : e ∈ E)
    (x : X) : ‖x - e‖ ≤ farthestDist E x := by
  rw [farthestDist_def]
  exact le_csSup (bddAbove_image_norm_sub hE x) ⟨e, he, rfl⟩

theorem farthestDist_le {E : Set X} (hE : E.Nonempty) {x : X} {r : ℝ}
    (hr : ∀ e ∈ E, ‖x - e‖ ≤ r) : farthestDist E x ≤ r := by
  rw [farthestDist_def]
  refine csSup_le (hE.image _) ?_
  rintro _ ⟨e, he, rfl⟩
  exact hr e he

@[simp]
theorem farthestDist_singleton (e x : X) : farthestDist ({e} : Set X) x = ‖x - e‖ := by
  rw [farthestDist_def, Set.image_singleton, csSup_singleton]

/-- The set-to-set farthest distance `D(E, K) = sup {‖e - y‖ | e ∈ E, y ∈ K}`. -/
@[expose] noncomputable def farthestSetDist (E K : Set X) : ℝ :=
  sSup ((fun p : X × X ↦ ‖p.1 - p.2‖) '' (E ×ˢ K))

theorem farthestSetDist_def (E K : Set X) :
    farthestSetDist E K = sSup ((fun p : X × X ↦ ‖p.1 - p.2‖) '' (E ×ˢ K)) :=
  rfl

theorem farthestSetDist_nonneg (E K : Set X) : 0 ≤ farthestSetDist E K := by
  rw [farthestSetDist_def]
  apply Real.sSup_nonneg
  rintro _ ⟨p, _, rfl⟩
  exact norm_nonneg _

private lemma bddAbove_image_norm_sub_prod {E K : Set X}
    (hE : Bornology.IsBounded E) (hK : Bornology.IsBounded K) :
    BddAbove ((fun p : X × X ↦ ‖p.1 - p.2‖) '' (E ×ˢ K)) := by
  obtain ⟨CE, hCE⟩ := hE.subset_closedBall 0
  obtain ⟨CK, hCK⟩ := hK.subset_closedBall 0
  refine ⟨CE + CK, ?_⟩
  rintro _ ⟨⟨e, y⟩, ⟨he, hy⟩, rfl⟩
  have he' : ‖e‖ ≤ CE := by simpa [dist_eq_norm] using mem_closedBall.mp (hCE he)
  have hy' : ‖y‖ ≤ CK := by simpa [dist_eq_norm] using mem_closedBall.mp (hCK hy)
  exact (norm_sub_le e y).trans (add_le_add he' hy')

theorem norm_sub_le_farthestSetDist {E K : Set X}
    (hE : Bornology.IsBounded E) (hK : Bornology.IsBounded K)
    {e y : X} (he : e ∈ E) (hy : y ∈ K) : ‖e - y‖ ≤ farthestSetDist E K := by
  rw [farthestSetDist_def]
  exact le_csSup (bddAbove_image_norm_sub_prod hE hK) ⟨(e, y), ⟨he, hy⟩, rfl⟩

theorem farthestSetDist_le {E K : Set X} (hE : E.Nonempty) (hK : K.Nonempty) {r : ℝ}
    (hr : ∀ e ∈ E, ∀ y ∈ K, ‖e - y‖ ≤ r) : farthestSetDist E K ≤ r := by
  rw [farthestSetDist_def]
  refine csSup_le ((hE.prod hK).image _) ?_
  rintro _ ⟨⟨e, y⟩, ⟨he, hy⟩, rfl⟩
  exact hr e he y hy

theorem farthestSetDist_symm (E K : Set X) : farthestSetDist E K = farthestSetDist K E := by
  rw [farthestSetDist_def, farthestSetDist_def]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨e, y, ⟨he, hy⟩, rfl⟩
    exact ⟨y, e, ⟨hy, he⟩, norm_sub_rev y e⟩
  · rintro ⟨y, e, ⟨hy, he⟩, rfl⟩
    exact ⟨e, y, ⟨he, hy⟩, norm_sub_rev e y⟩

theorem farthestSetDist_singleton_right (E : Set X) (x : X) :
    farthestSetDist E {x} = farthestDist E x := by
  rw [farthestSetDist_def, farthestDist_def]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨e, y, ⟨he, hy⟩, rfl⟩
    rw [hy]
    exact ⟨e, he, norm_sub_rev x e⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, x, ⟨he, rfl⟩, norm_sub_rev e x⟩

/-- A subset `E` of a seminormed group is *remotal* if it is closed, bounded, and every point
`x : X` admits at least one farthest point `e ∈ E` realizing `farthestDist E x = ‖x - e‖`. -/
def IsRemotal (E : Set X) : Prop :=
  IsClosed E ∧ Bornology.IsBounded E ∧ ∀ x : X, ∃ e ∈ E, farthestDist E x = ‖x - e‖

theorem isRemotal_def (E : Set X) :
    IsRemotal E ↔
      IsClosed E ∧ Bornology.IsBounded E ∧ ∀ x : X, ∃ e ∈ E, farthestDist E x = ‖x - e‖ :=
  Iff.rfl

theorem IsRemotal.isClosed {E : Set X} (hE : IsRemotal E) : IsClosed E := hE.1

theorem IsRemotal.isBounded {E : Set X} (hE : IsRemotal E) : Bornology.IsBounded E := hE.2.1

theorem IsRemotal.nonempty {E : Set X} (hE : IsRemotal E) : E.Nonempty := by
  obtain ⟨e, he, _⟩ := hE.2.2 0
  exact ⟨e, he⟩

/-- A subset `E` of a seminormed group is *uniquely remotal* if it is closed, bounded, and every
point `x : X` admits a unique farthest point `e ∈ E` realizing `farthestDist E x = ‖x - e‖`. -/
def IsUniquelyRemotal (E : Set X) : Prop :=
  IsClosed E ∧ Bornology.IsBounded E ∧ ∀ x : X, ∃! e ∈ E, farthestDist E x = ‖x - e‖

theorem isUniquelyRemotal_def (E : Set X) :
    IsUniquelyRemotal E ↔
      IsClosed E ∧ Bornology.IsBounded E ∧ ∀ x : X, ∃! e ∈ E, farthestDist E x = ‖x - e‖ :=
  Iff.rfl

theorem IsUniquelyRemotal.isRemotal {E : Set X} (hE : IsUniquelyRemotal E) : IsRemotal E :=
  ⟨hE.1, hE.2.1, fun x ↦ (hE.2.2 x).exists⟩

theorem IsUniquelyRemotal.isClosed {E : Set X} (hE : IsUniquelyRemotal E) : IsClosed E := hE.1

theorem IsUniquelyRemotal.isBounded {E : Set X} (hE : IsUniquelyRemotal E) :
    Bornology.IsBounded E :=
  hE.2.1

theorem IsUniquelyRemotal.nonempty {E : Set X} (hE : IsUniquelyRemotal E) : E.Nonempty :=
  hE.isRemotal.nonempty

/-- A selector choosing a farthest point in `E` from `x` when one exists, and `x` otherwise.
When `IsUniquelyRemotal E` holds, `farthestPoint E x` is the unique farthest point of `E`
from `x`. -/
noncomputable def farthestPoint (E : Set X) (x : X) : X := by
  classical
  exact if h : ∃ e ∈ E, farthestDist E x = ‖x - e‖ then h.choose else x

theorem farthestPoint_mem {E : Set X} (hE : IsRemotal E) (x : X) : farthestPoint E x ∈ E := by
  classical
  have hex : ∃ e ∈ E, farthestDist E x = ‖x - e‖ := hE.2.2 x
  rw [farthestPoint, dite_eq_left hex]
  exact hex.choose_spec.1

theorem norm_sub_farthestPoint {E : Set X} (hE : IsRemotal E) (x : X) :
    ‖x - farthestPoint E x‖ = farthestDist E x := by
  classical
  have hex : ∃ e ∈ E, farthestDist E x = ‖x - e‖ := hE.2.2 x
  rw [farthestPoint, dite_eq_left hex]
  exact hex.choose_spec.2.symm

theorem farthestPoint_eq_iff {E : Set X} (hE : IsUniquelyRemotal E) {x e : X} (he : e ∈ E) :
    farthestPoint E x = e ↔ farthestDist E x = ‖x - e‖ := by
  constructor
  · rintro rfl
    exact (norm_sub_farthestPoint hE.isRemotal x).symm
  · intro hdist
    obtain ⟨u, _, hu_uniq⟩ := hE.2.2 x
    have h1 := hu_uniq (farthestPoint E x)
      ⟨farthestPoint_mem hE.isRemotal x, (norm_sub_farthestPoint hE.isRemotal x).symm⟩
    have h2 := hu_uniq e ⟨he, hdist⟩
    exact h1.trans h2.symm

theorem norm_sub_lt_norm_sub_farthestPoint {E : Set X} (hE : IsUniquelyRemotal E)
    {x e : X} (he : e ∈ E) (hne : e ≠ farthestPoint E x) :
    ‖x - e‖ < ‖x - farthestPoint E x‖ := by
  rw [norm_sub_farthestPoint hE.isRemotal x]
  refine lt_of_le_of_ne (norm_sub_le_farthestDist hE.isBounded he x) fun h_eq ↦ ?_
  exact hne ((farthestPoint_eq_iff hE he).mpr h_eq.symm).symm

@[simp]
theorem farthestPoint_singleton (e x : X) : farthestPoint ({e} : Set X) x = e := by
  classical
  have hex : ∃ u ∈ ({e} : Set X), farthestDist {e} x = ‖x - u‖ := ⟨e, rfl, by simp⟩
  rw [farthestPoint, dite_eq_left hex]
  exact hex.choose_spec.1

/-- A point `c : X` is a *farthest center* of `E` if `D(c, E) ≤ D(x, E)` for all `x : X`. -/
def IsFarthestCenter (E : Set X) (c : X) : Prop :=
  ∀ x : X, farthestDist E c ≤ farthestDist E x

theorem isFarthestCenter_def (E : Set X) (c : X) :
    IsFarthestCenter E c ↔ ∀ x : X, farthestDist E c ≤ farthestDist E x :=
  Iff.rfl

end Seminormed

section Normed

variable {X : Type*} [NormedAddCommGroup X]

theorem isUniquelyRemotal_singleton (e : X) : IsUniquelyRemotal ({e} : Set X) := by
  refine ⟨isClosed_singleton, Bornology.isBounded_singleton, fun x ↦ ?_⟩
  refine ⟨e, ⟨rfl, by simp⟩, fun u hu ↦ hu.1⟩

end Normed

section Affine

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem farthestDist_image_affine (E : Set X) (v : X) {c : 𝕜} (hc : c ≠ 0) (x : X) :
    farthestDist ((fun e ↦ v + c • e) '' E) (v + c • x) = ‖c‖ * farthestDist E x := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · simp [farthestDist_def]
  · by_cases hbdd : BddAbove ((fun e ↦ ‖x - e‖) '' E)
    · have hbdd' : BddAbove ((fun y ↦ ‖(v + c • x) - y‖) '' ((fun e ↦ v + c • e) '' E)) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨‖c‖ * M, ?_⟩
        rintro _ ⟨_, ⟨e', he', rfl⟩, rfl⟩
        dsimp only
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (hM ⟨e', he', rfl⟩) hc_pos.le
      refine le_antisymm ?_ ?_
      · refine farthestDist_le (hE_ne.image _) ?_
        rintro _ ⟨e, he, rfl⟩
        rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨e, he, rfl⟩) hc_pos.le
      · rw [mul_comm, ← le_div_iff₀ hc_pos, farthestDist_def]
        refine csSup_le (hE_ne.image _) ?_
        rintro _ ⟨e, he, rfl⟩
        rw [le_div_iff₀ hc_pos, mul_comm, ← norm_smul, smul_sub, ← add_sub_add_left_eq_sub]
        exact le_csSup hbdd' ⟨v + c • e, ⟨e, he, rfl⟩, rfl⟩
    · have hbdd' : ¬ BddAbove ((fun y ↦ ‖(v + c • x) - y‖) '' ((fun e ↦ v + c • e) '' E)) := by
        intro h
        obtain ⟨M, hM⟩ := h
        apply hbdd
        refine ⟨M / ‖c‖, ?_⟩
        rintro _ ⟨e, he, rfl⟩
        rw [le_div_iff₀ hc_pos, mul_comm, ← norm_smul, smul_sub, ← add_sub_add_left_eq_sub]
        exact hM ⟨v + c • e, ⟨e, he, rfl⟩, rfl⟩
      rw [farthestDist_def, farthestDist_def, Real.sSup_of_not_bddAbove hbdd',
        Real.sSup_of_not_bddAbove hbdd, mul_zero]

theorem isUniquelyRemotal_image_affine {E : Set X} (hE : IsUniquelyRemotal E)
    (v : X) {c : 𝕜} (hc : c ≠ 0) :
    IsUniquelyRemotal ((fun e ↦ v + c • e) '' E) := by
  let f : X ≃ₜ X := (Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addLeft v)
  have hf_eq : (⇑f : X → X) = fun e ↦ v + c • e := by
    ext e
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hf_eq]
    exact f.isClosedMap E hE.isClosed
  · obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖v‖ + ‖c‖ * R, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    have he' : ‖e‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp (hR he)
    calc
      ‖v + c • e‖ ≤ ‖v‖ + ‖c • e‖ := norm_add_le v (c • e)
      _ = ‖v‖ + ‖c‖ * ‖e‖ := by rw [norm_smul]
      _ ≤ ‖v‖ + ‖c‖ * R := by gcongr
  · intro x
    let y : X := c⁻¹ • (x - v)
    have hxy : v + c • y = x := by
      simp [y, smul_smul, mul_inv_cancel₀ hc]
    obtain ⟨e₀, ⟨he₀, hdist₀⟩, huniq₀⟩ := hE.2.2 y
    refine ⟨v + c • e₀, ⟨⟨e₀, he₀, rfl⟩, ?_⟩, ?_⟩
    · rw [← hxy, farthestDist_image_affine E v hc y, hdist₀, add_sub_add_left_eq_sub,
        ← smul_sub, norm_smul]
    · rintro _ ⟨⟨e, he, rfl⟩, hdist⟩
      have hdist' : farthestDist E y = ‖y - e‖ := by
        rw [← hxy, farthestDist_image_affine E v hc y, add_sub_add_left_eq_sub,
          ← smul_sub, norm_smul] at hdist
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc) hdist
      have hee₀ : e = e₀ := huniq₀ e ⟨he, hdist'⟩
      rw [hee₀]

theorem farthestPoint_image_affine {E : Set X} (hE : IsUniquelyRemotal E)
    (v : X) {c : 𝕜} (hc : c ≠ 0) (x : X) :
    farthestPoint ((fun e ↦ v + c • e) '' E) (v + c • x) = v + c • farthestPoint E x := by
  have hE' := isUniquelyRemotal_image_affine hE v hc
  rw [farthestPoint_eq_iff hE' ⟨farthestPoint E x, farthestPoint_mem hE.isRemotal x, rfl⟩,
    farthestDist_image_affine E v hc x, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    norm_sub_farthestPoint hE.isRemotal x]

end Affine

section RealBaseAndConjecture

/-- Every uniquely remotal subset of `ℝ` is a subsingleton (hence a singleton). -/
theorem isUniquelyRemotal_real_subsingleton {E : Set ℝ} (hE : IsUniquelyRemotal E) :
    E.Subsingleton := by
  have hne : E.Nonempty := hE.nonempty
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  have hbddAbove : BddAbove E := ⟨R, fun e he ↦ by
    have habs : |e| ≤ R := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using mem_closedBall.mp (hR he)
    exact (le_abs_self e).trans habs⟩
  have hbddBelow : BddBelow E := ⟨-R, fun e he ↦ by
    have habs : |e| ≤ R := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using mem_closedBall.mp (hR he)
    linarith [(neg_abs_le e)]⟩
  let a : ℝ := sInf E
  let b : ℝ := sSup E
  have ha_mem : a ∈ E := hE.isClosed.csInf_mem hne hbddBelow
  have hb_mem : b ∈ E := hE.isClosed.csSup_mem hne hbddAbove
  let m : ℝ := (a + b) / 2
  have hab : a ≤ b := csInf_le_csSup hne hbddBelow hbddAbove
  have hdist_a : ‖m - a‖ = (b - a) / 2 := by
    dsimp only [m]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hdist_b : ‖m - b‖ = (b - a) / 2 := by
    dsimp only [m]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hdist_m : farthestDist E m = (b - a) / 2 := by
    refine le_antisymm ?_ ?_
    · refine farthestDist_le hne fun e he ↦ ?_
      have h1 : a ≤ e := csInf_le hbddBelow he
      have h2 : e ≤ b := le_csSup hbddAbove he
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [m]
      constructor <;> linarith
    · rw [← hdist_a]
      exact norm_sub_le_farthestDist hE.isBounded ha_mem m
  have hfa : farthestPoint E m = a :=
    (farthestPoint_eq_iff hE ha_mem).mpr (hdist_m.trans hdist_a.symm)
  have hfb : farthestPoint E m = b :=
    (farthestPoint_eq_iff hE hb_mem).mpr (hdist_m.trans hdist_b.symm)
  have hab_eq : a = b := hfa.symm.trans hfb
  intro x hx y hy
  have hx1 : a ≤ x := csInf_le hbddBelow hx
  have hx2 : x ≤ b := le_csSup hbddAbove hx
  have hy1 : a ≤ y := csInf_le hbddBelow hy
  have hy2 : y ≤ b := le_csSup hbddAbove hy
  linarith

/-- **Klee's Farthest Point Conjecture** (Klee, *Math. Ann.* 142 (1961), 292–304):
every uniquely remotal subset of a real normed vector space is a subsingleton. -/
def FarthestPointConjecture.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Set X),
    IsUniquelyRemotal E → E.Subsingleton

theorem farthestPointConjecture_def.{u} :
    FarthestPointConjecture.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Set X),
        IsUniquelyRemotal E → E.Subsingleton :=
  Iff.rfl

end RealBaseAndConjecture

end NormedSpace

end

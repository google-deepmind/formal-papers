module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.CrosscutReduction
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.KellyMoser
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringDiagram
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization

import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import Mathlib.Data.Finset.Max

/-!
# Sweeping Antipodal Crosscut Systems to Projective Wiring Diagrams

This module proves that every planar antipodal crosscut system (`AntipodalCrosscut n`)
admits an incidence-isomorphic projective wiring diagram (`WiringDiagram n`), and deduces that
every finite non-pencil topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$
with at least two lines is combinatorially isomorphic to `W.arrangement` for some
`W : WiringDiagram n`.

Using the planar crosscut domain-splitting theorem, each crosscut splits the ambient Jordan inside
into two hemispheres; crossing pairs switch hemispheres across their unique intersection while
parallel crosscuts nest monotonically, yielding a sorted wire order and an inductive interval-
reversal sweep over all affine vertices. All results hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.LineArrangement.AntipodalCrosscut.exists_wiringDiagram`: every antipodal crosscut
  system admits an incidence-isomorphic projective wiring diagram.
- `PaperLib.LineArrangement.exists_wiringDiagram_of_isTopologicalLineArrangement`: every finite
  non-pencil topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ with at least
  two lines is combinatorially isomorphic to the realized arrangement of a wiring diagram.

## References

- J. E. Goodman, *Proof of a conjecture of Burr, Grünbaum, and Sloane*, Discrete Mathematics 32
  (1980), 27–35, doi:10.1016/0012-365X(80)90096-5.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
- A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, 2nd ed.,
  Encyclopedia of Mathematics and Its Applications, vol. 46, Cambridge University Press, 1999,
  Chapter 6, ISBN 978-0-521-77750-6.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Topology TauCeti LineArrangement
open scoped LinearAlgebra.Projectivization unitInterval

namespace PaperLib.LineArrangement

/-! ### 1. Hemisphere Decomposition of Each Crosscut -/

section HemisphereDecomposition

private def signOf (b : Bool) : ℝ := if b then 1 else -1

private lemma circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) :=
  Subtype.ext Complex.exp_pi_mul_I

private lemma circle_exp_add_sign_pi (b : Bool) (θ : ℝ) :
    Circle.exp (θ + signOf b * Real.pi) = -Circle.exp θ := by
  cases b
  · change Circle.exp (θ + (-1) * Real.pi) = -Circle.exp θ
    rw [neg_one_mul, Circle.exp_add, Circle.exp_neg, circle_exp_pi]
    apply Subtype.ext; simp
  · change Circle.exp (θ + 1 * Real.pi) = -Circle.exp θ
    rw [one_mul, Circle.exp_add, circle_exp_pi, mul_neg_one]

private lemma mid_I_mem_Ioo : (⟨1 / 2, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 :=
  ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩

private lemma mem_Ioo_of_notMem_curve {n : ℕ} (C : AntipodalCrosscut n) {i : Fin n} {t : I}
    (h : C.arc i t ∉ C.curve) : t ∈ Ioo (0 : I) 1 := by
  rw [C.arc_mem_curve_iff] at h; push Not at h
  exact ⟨lt_of_le_of_ne t.property.1 (Ne.symm h.1), lt_of_le_of_ne t.property.2 h.2⟩

private noncomputable def semiArc {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool) :
    Path (C.param (Circle.exp (C.angle i)) : ℂ) (C.param (-Circle.exp (C.angle i)) : ℂ) where
  toFun t := (C.param (Circle.exp (C.angle i + signOf b * (t : ℝ) * Real.pi)) : ℂ)
  continuous_toFun := continuous_subtypeVal.comp <| C.param.continuous.comp <|
    Circle.exp.continuous.comp <|
      continuous_const.add ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
  source' := by simp
  target' := by
    change (C.param (Circle.exp (C.angle i + signOf b * (1 : ℝ) * Real.pi)) : ℂ) = _
    rw [mul_one, circle_exp_add_sign_pi]

private lemma semiArc_mem_curve {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool)
    (t : I) : semiArc C i b t ∈ C.curve := (C.param _).property

private lemma semiArc_injective {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool) :
    Function.Injective (semiArc C i b) := by
  intro t₁ t₂ h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (C.param.injective (Subtype.ext h))
  have hdiff : signOf b * ((t₁ : ℝ) - t₂) = 2 * (m : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hm0 : m = 0 := by
    cases b <;> simp only [signOf, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hdiff
    · have h1 : (-1 : ℤ) < m := by
        exact_mod_cast (by linarith [t₁.property.2, t₂.property.1] : (-1 : ℝ) < m)
      have h2 : m < 1 := by
          exact_mod_cast (by linarith [t₁.property.1, t₂.property.2] : (m : ℝ) < 1)
      omega
    · have h1 : (-1 : ℤ) < m := by
        exact_mod_cast (by linarith [t₁.property.1, t₂.property.2] : (-1 : ℝ) < m)
      have h2 : m < 1 := by
          exact_mod_cast (by linarith [t₁.property.2, t₂.property.1] : (m : ℝ) < 1)
      omega
  subst hm0
  simp only [Int.cast_zero, mul_zero] at hdiff
  cases b <;> simp only [signOf, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hdiff
  · exact Subtype.ext (by linarith)
  · exact Subtype.ext (by linarith)

private lemma range_semiArc_inter_opp {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    range (semiArc C i true) ∩ range (semiArc C i false) =
      {(C.param (Circle.exp (C.angle i)) : ℂ), (C.param (-Circle.exp (C.angle i)) : ℂ)} := by
  ext z
  simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (C.param.injective (Subtype.ext ht₂.symm))
    simp only [signOf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hm
    have hsum : (t₁ : ℝ) + t₂ = 2 * (m : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have hlo : (0 : ℤ) ≤ m := by
        exact_mod_cast (by linarith [t₁.property.1, t₂.property.1] : (0 : ℝ) ≤ m)
    have hhi : m ≤ 1 := by exact_mod_cast (by linarith [t₁.property.2, t₂.property.2] : (m : ℝ) ≤ 1)
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · simp only [Int.cast_zero, mul_zero] at hsum
      have ht₁ : t₁ = 0 :=
          Subtype.ext (show (t₁ : ℝ) = 0 by linarith [t₁.property.1, t₂.property.1])
      exact Or.inl (by rw [ht₁, (semiArc C i true).source])
    · simp only [Int.cast_one, mul_one] at hsum
      have ht₁ : t₁ = 1 :=
          Subtype.ext (show (t₁ : ℝ) = 1 by linarith [t₁.property.2, t₂.property.2])
      exact Or.inr (by rw [ht₁, (semiArc C i true).target])
  · rintro (rfl | rfl)
    · exact ⟨⟨0, (semiArc C i true).source⟩, ⟨0, (semiArc C i false).source⟩⟩
    · exact ⟨⟨1, (semiArc C i true).target⟩, ⟨1, (semiArc C i false).target⟩⟩

private lemma range_semiArc_inter_range_arc {n : ℕ} (C : AntipodalCrosscut n)
    (i : Fin n) (b : Bool) :
    range (semiArc C i b) ∩ range (C.arc i) =
      {(C.param (Circle.exp (C.angle i)) : ℂ), (C.param (-Circle.exp (C.angle i)) : ℂ)} := by
  ext z
  simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, rfl⟩⟩
    rcases (C.arc_mem_curve_iff i t₂).mp (ht₁ ▸ semiArc_mem_curve C i b t₁) with rfl | rfl
    · exact Or.inl (C.arc i).source
    · exact Or.inr (C.arc i).target
  · rintro (rfl | rfl)
    · exact ⟨⟨0, (semiArc C i b).source⟩, ⟨0, (C.arc i).source⟩⟩
    · exact ⟨⟨1, (semiArc C i b).target⟩, ⟨1, (C.arc i).target⟩⟩

private lemma isThetaTriad_semi_arc {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    IsThetaTriad (semiArc C i true) (C.arc i) (semiArc C i false) :=
  isThetaTriad_iff.mpr ⟨semiArc_injective C i true, C.arc_injective i, semiArc_injective C i false,
    range_semiArc_inter_range_arc C i true,
    inter_comm _ _ ▸ range_semiArc_inter_range_arc C i false,
    range_semiArc_inter_opp C i⟩

private lemma range_semiArc_union {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    range (semiArc C i true) ∪ range (semiArc C i false) = C.curve := by
  refine Subset.antisymm (union_subset
    (by rintro _ ⟨t, rfl⟩; exact semiArc_mem_curve C i true t)
    (by rintro _ ⟨t, rfl⟩; exact semiArc_mem_curve C i false t)) ?_
  intro z hz
  let w : Circle := C.param.symm ⟨z, hz⟩
  let u : Circle := (Circle.exp (C.angle i))⁻¹ * w
  have hu : Circle.exp (C.angle i) * u = w := mul_inv_cancel_left _ _
  have hw : (C.param w : ℂ) = z := congrArg Subtype.val (C.param.apply_symm_apply ⟨z, hz⟩)
  set φ : ℝ := (u : ℂ).arg
  have hle : φ ≤ Real.pi := Complex.arg_le_pi u
  have hlt : -Real.pi < φ := Complex.neg_pi_lt_arg u
  by_cases hφ : 0 ≤ φ
  · refine Or.inl ⟨⟨φ / Real.pi, div_nonneg hφ Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr hle⟩, ?_⟩
    change (C.param (Circle.exp (C.angle i + 1 * (φ / Real.pi) * Real.pi)) : ℂ) = z
    rw [one_mul, div_mul_cancel₀ _ Real.pi_ne_zero, Circle.exp_add, Circle.exp_arg, hu, hw]
  · refine Or.inr ⟨⟨-φ / Real.pi, div_nonneg (by linarith) Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (by linarith)⟩, ?_⟩
    change (C.param (Circle.exp (C.angle i + (-1) * (-φ / Real.pi) * Real.pi)) : ℂ) = z
    rw [show (-1 : ℝ) * (-φ / Real.pi) * Real.pi = φ by field_simp [Real.pi_ne_zero],
      Circle.exp_add, Circle.exp_arg, hu, hw]

private lemma arc_crosscut_hyp {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    C.arc i '' Ioo (0 : I) 1 ⊆
      filledHull (range (semiArc C i true) ∪ range (semiArc C i false)) \
        (range (semiArc C i true) ∪ range (semiArc C i false)) := by
  rw [range_semiArc_union, ← jordanInside_def]
  rintro _ ⟨t, ht, rfl⟩
  exact C.arc_interior i t ht

private noncomputable def hemi {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool) :
    Set ℂ := jordanInside (range (semiArc C i b) ∪ range (C.arc i))

private lemma isJordanCurve_hemi {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool) :
    IsJordanCurve (range (semiArc C i b) ∪ range (C.arc i)) := by
  cases b with
  | false => exact (isThetaTriad_semi_arc C i).symm₂₃.isJordanCurve_union_mid
  | true => exact (isThetaTriad_semi_arc C i).isJordanCurve_union_left

private lemma isOpen_hemi {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (b : Bool) :
    IsOpen (hemi C i b) := (isJordanCurve_hemi C i b).isOpen_jordanInside

private lemma disjoint_hemi {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    Disjoint (hemi C i true) (hemi C i false) := by
  simpa only [hemi, jordanInside_def] using
    (isThetaTriad_semi_arc C i).disjoint_inside_of_crosscut (arc_crosscut_hyp C i)

private lemma jordanInside_sdiff_arc_eq_union {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    jordanInside C.curve \ range (C.arc i) = hemi C i true ∪ hemi C i false := by
  simpa only [hemi, jordanInside_def, range_semiArc_union] using
    (isThetaTriad_semi_arc C i).inside_sdiff_range_eq_union_of_crosscut (arc_crosscut_hyp C i)

private lemma hemi_subset_jordanInside {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n)
    (b : Bool) : hemi C i b ⊆ jordanInside C.curve := fun z hz ↦ by
  have hz' : z ∈ hemi C i true ∪ hemi C i false := by
    cases b with | false => exact Or.inr hz | true => exact Or.inl hz
  rw [← jordanInside_sdiff_arc_eq_union] at hz'; exact hz'.1

private lemma disjoint_hemi_range_arc {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n)
    (b : Bool) : Disjoint (hemi C i b) (range (C.arc i)) :=
  disjoint_left.mpr fun _ hz harc ↦ (mem_jordanInside_iff.mp hz).2 (Or.inr harc)

private lemma disjoint_semiArc_Ioo_closure_opp {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n)
    (b : Bool) : Disjoint (semiArc C i b '' Ioo (0 : I) 1) (closure (hemi C i (!b))) := by
  rw [hemi, (isJordanCurve_hemi C i (!b)).closure_jordanInside, ← jordanInside_union_self]
  refine disjoint_left.mpr fun z hz hcl ↦ hcl.elim
    (fun hzD ↦ by
      obtain ⟨t, -, rfl⟩ := hz
      exact disjoint_left.mp (disjoint_jordanInside_self C.curve)
        (hemi_subset_jordanInside C i (!b) hzD) (semiArc_mem_curve C i b t))
    (fun hzC ↦ by
      cases b with
      | false =>
        exact disjoint_left.mp (isThetaTriad_semi_arc C i).disjoint_image_Ioo_right_union hz hzC
      | true =>
        have hdisj := (isThetaTriad_semi_arc C i).disjoint_image_Ioo_left_union
        rw [union_comm] at hdisj; exact disjoint_left.mp hdisj hz hzC)

end HemisphereDecomposition

/-! ### 2. Crossing Side Lemma and Parallel Total Order -/

section CrossingAndOrder

private lemma arcInt_connected {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    IsConnected (C.arc i '' Ioo (0 : I) 1) :=
  ⟨⟨C.arc i ⟨1 / 2, by norm_num⟩, ⟨⟨1 / 2, by norm_num⟩, mid_I_mem_Ioo, rfl⟩⟩,
    isPreconnected_Ioo.image _ (C.arc i).continuous.continuousOn⟩

private lemma endpoints_mem_closure_Ioo_I {a b : I} (hab : a < b) :
    a ∈ closure (Ioo a b) ∧ b ∈ closure (Ioo a b) := by
  have hab' : (a : ℝ) < b := hab
  have hδ : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ δ < (b : ℝ) - a ∧ δ < ε := fun ε hε ↦
    ⟨min ((b : ℝ) - a) ε / 2, half_pos (lt_min (sub_pos.mpr hab') hε),
      by linarith [min_le_left ((b : ℝ) - a) ε], by linarith [min_le_right ((b : ℝ) - a) ε]⟩
  constructor <;> rw [Metric.mem_closure_iff] <;> intro ε hε <;> obtain ⟨δ, h0, h1, h2⟩ := hδ ε hε
  · refine ⟨⟨(a : ℝ) + δ, by linarith [a.property.1], by linarith [b.property.2]⟩,
      ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
    change |(a : ℝ) - ((a : ℝ) + δ)| < ε
    rw [show (a : ℝ) - ((a : ℝ) + δ) = -δ by ring, abs_neg, abs_of_pos h0]; exact h2
  · refine ⟨⟨(b : ℝ) - δ, by linarith [a.property.1], by linarith [b.property.2]⟩,
      ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
    change |(b : ℝ) - ((b : ℝ) - δ)| < ε
    rw [show (b : ℝ) - ((b : ℝ) - δ) = δ by ring, abs_of_pos h0]; exact h2

private lemma image_Ioo_subset_hemi_of_limit {n : ℕ} (C : AntipodalCrosscut n)
    (i : Fin n) (b : Bool) {γ : I → ℂ} (hγ : Continuous γ) {a c : I} (hac : a < c)
    (hsub : γ '' Ioo a c ⊆ hemi C i true ∪ hemi C i false)
    (hlim : γ a ∈ semiArc C i b '' Ioo (0 : I) 1 ∨ γ c ∈ semiArc C i b '' Ioo (0 : I) 1) :
    γ '' Ioo a c ⊆ hemi C i b := by
  have hsub' : γ '' Ioo a c ⊆ hemi C i b ∪ hemi C i (!b) := by
    cases b with
    | false => simpa only [Bool.not_false, union_comm] using hsub
    | true => exact hsub
  have hdisj : Disjoint (hemi C i b) (hemi C i (!b)) := by
    cases b with
    | false => exact (disjoint_hemi C i).symm
    | true => exact disjoint_hemi C i
  rcases (isPreconnected_Ioo.image γ hγ.continuousOn).subset_or_subset
      (isOpen_hemi C i b) (isOpen_hemi C i (!b)) hdisj hsub' with hgood | hbad
  · exact hgood
  · exfalso
    have hcl : closure (γ '' Ioo a c) ⊆ closure (hemi C i (!b)) := closure_mono hbad
    have hend := endpoints_mem_closure_Ioo_I hac
    rcases hlim with ha | hc
    · exact disjoint_left.mp (disjoint_semiArc_Ioo_closure_opp C i b) ha
        (hcl (image_closure_subset_closure_image hγ ⟨a, hend.1, rfl⟩))
    · exact disjoint_left.mp (disjoint_semiArc_Ioo_closure_opp C i b) hc
        (hcl (image_closure_subset_closure_image hγ ⟨c, hend.2, rfl⟩))

private lemma param_exp_mem_semiArc_Ioo {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n)
    (b : Bool) {φ : ℝ} (hpos : 0 < signOf b * (φ - C.angle i))
    (hlt : signOf b * (φ - C.angle i) < Real.pi) :
    (C.param (Circle.exp φ) : ℂ) ∈ semiArc C i b '' Ioo (0 : I) 1 := by
  set t : ℝ := signOf b * (φ - C.angle i) / Real.pi
  have ht0 : 0 < t := div_pos hpos Real.pi_pos
  have ht1 : t < 1 := (div_lt_one Real.pi_pos).mpr hlt
  refine ⟨⟨t, ht0.le, ht1.le⟩, ⟨ht0, ht1⟩, ?_⟩
  change (C.param (Circle.exp (C.angle i + signOf b * t * Real.pi)) : ℂ) = _
  congr 2
  have hsq : signOf b * signOf b = 1 := by cases b <;> norm_num [signOf]
  have hmul : signOf b * t * Real.pi = φ - C.angle i := by
    dsimp only [t]
    rw [mul_div_assoc', div_mul_cancel₀ _ Real.pi_ne_zero, ← mul_assoc, hsq, one_mul]
  rw [hmul, add_sub_cancel]

private lemma arc_image_sdiff_crossing_sub {n : ℕ} (C : AntipodalCrosscut n)
    {i j : Fin n} (hne : C.angle i ≠ C.angle j) {ti tj : I}
    (hti : ti ∈ Ioo (0 : I) 1) (htj : tj ∈ Ioo (0 : I) 1) (heq : C.arc i ti = C.arc j tj)
    {a b : I} (hab : Ioo a b ⊆ Ioo (0 : I) 1) (hnot : tj ∉ Ioo a b) :
    C.arc j '' Ioo a b ⊆ hemi C i true ∪ hemi C i false := by
  rw [← jordanInside_sdiff_arc_eq_union]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨C.arc_interior j t (hab ht), ?_⟩
  rintro ⟨s, hs⟩
  have hs_ioo : s ∈ Ioo (0 : I) 1 :=
    mem_Ioo_of_notMem_curve C fun hmem ↦ C.arc_interior_notMem_curve j (hab ht) (hs ▸ hmem)
  obtain ⟨z₀, -, huniq⟩ := C.existsUnique_of_angle_ne hne
  have hz1 : C.arc j t = z₀ := huniq _ ⟨⟨s, hs_ioo, hs⟩, ⟨t, hab ht, rfl⟩⟩
  have hz2 : C.arc j tj = z₀ := huniq _ ⟨⟨ti, hti, heq⟩, ⟨tj, htj, rfl⟩⟩
  exact hnot ((C.arc_injective j (hz1.trans hz2.symm)) ▸ ht)

private lemma crossing_side_of_angle_lt {n : ℕ} (C : AntipodalCrosscut n)
    {i j : Fin n} (hij : C.angle i < C.angle j) {ti tj : I}
    (hti : ti ∈ Ioo (0 : I) 1) (htj : tj ∈ Ioo (0 : I) 1) (heq : C.arc i ti = C.arc j tj) :
    (∀ t ∈ Ioo (0 : I) tj, C.arc j t ∈ hemi C i true) ∧
    (∀ t ∈ Ioo tj (1 : I), C.arc j t ∈ hemi C i false) ∧
    (∀ t ∈ Ioo (0 : I) ti, C.arc i t ∈ hemi C j false) ∧
    (∀ t ∈ Ioo ti (1 : I), C.arc i t ∈ hemi C j true) := by
  have hθi := C.angle_mem i; have hθj := C.angle_mem j
  have hj0 : C.arc j 0 ∈ semiArc C i true '' Ioo (0 : I) 1 := by
    rw [(C.arc j).source]
    exact param_exp_mem_semiArc_Ioo C i true (by simp [signOf]; linarith)
      (by simp [signOf]; linarith [hθi.1, hθj.2])
  have hj1 : C.arc j 1 ∈ semiArc C i false '' Ioo (0 : I) 1 := by
    have hneg : -Circle.exp (C.angle j) = Circle.exp (C.angle j + signOf false * Real.pi) :=
      (circle_exp_add_sign_pi false _).symm
    rw [(C.arc j).target, hneg]
    exact param_exp_mem_semiArc_Ioo C i false
      (by simp [signOf]; linarith [hθi.1, hθj.2]) (by simp [signOf]; linarith)
  have hi0 : C.arc i 0 ∈ semiArc C j false '' Ioo (0 : I) 1 := by
    rw [(C.arc i).source]
    exact param_exp_mem_semiArc_Ioo C j false (by simp [signOf]; linarith)
      (by simp [signOf]; linarith [hθi.1, hθj.2])
  have hi1 : C.arc i 1 ∈ semiArc C j true '' Ioo (0 : I) 1 := by
    have hneg : -Circle.exp (C.angle i) = Circle.exp (C.angle i + signOf true * Real.pi) :=
      (circle_exp_add_sign_pi true _).symm
    rw [(C.arc i).target, hneg]
    exact param_exp_mem_semiArc_Ioo C j true
      (by simp [signOf]; linarith [hθi.1, hθj.2]) (by simp [signOf]; linarith)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact image_Ioo_subset_hemi_of_limit C i true (C.arc j).continuous htj.1
      (arc_image_sdiff_crossing_sub C hij.ne hti htj heq
        (fun _ h ↦ ⟨h.1, h.2.trans htj.2⟩) (fun h ↦ h.2.false)) (Or.inl hj0) ⟨t, ht, rfl⟩
  · exact image_Ioo_subset_hemi_of_limit C i false (C.arc j).continuous htj.2
      (arc_image_sdiff_crossing_sub C hij.ne hti htj heq
        (fun _ h ↦ ⟨htj.1.trans h.1, h.2⟩) (fun h ↦ h.1.false)) (Or.inr hj1) ⟨t, ht, rfl⟩
  · exact image_Ioo_subset_hemi_of_limit C j false (C.arc i).continuous hti.1
      (arc_image_sdiff_crossing_sub C hij.ne.symm htj hti heq.symm
        (fun _ h ↦ ⟨h.1, h.2.trans hti.2⟩) (fun h ↦ h.2.false)) (Or.inl hi0) ⟨t, ht, rfl⟩
  · exact image_Ioo_subset_hemi_of_limit C j true (C.arc i).continuous hti.2
      (arc_image_sdiff_crossing_sub C hij.ne.symm htj hti heq.symm
        (fun _ h ↦ ⟨hti.1.trans h.1, h.2⟩) (fun h ↦ h.1.false)) (Or.inr hi1) ⟨t, ht, rfl⟩

private lemma parallel_dichotomy {n : ℕ} (C : AntipodalCrosscut n)
    {i j : Fin n} (hij : i ≠ j) (hang : C.angle i = C.angle j) :
    C.arc j '' Ioo (0 : I) 1 ⊆ hemi C i true ∨ C.arc j '' Ioo (0 : I) 1 ⊆ hemi C i false := by
  refine (arcInt_connected C j).isPreconnected.subset_or_subset
    (isOpen_hemi C i true) (isOpen_hemi C i false) (disjoint_hemi C i) ?_
  rw [← jordanInside_sdiff_arc_eq_union]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨C.arc_interior j t ht, fun ⟨s, hs⟩ ↦ ?_⟩
  have hs_ioo := mem_Ioo_of_notMem_curve C fun hm ↦ C.arc_interior_notMem_curve j ht (hs ▸ hm)
  exact disjoint_left.mp (C.disjoint_of_angle_eq hij hang) ⟨s, hs_ioo, hs⟩ ⟨t, ht, rfl⟩

private lemma hemi_subset_hemi_of_parallel {n : ℕ} (C : AntipodalCrosscut n)
    {i j : Fin n} (b : Bool) (hang : C.angle i = C.angle j)
    (hsub : C.arc j '' Ioo (0 : I) 1 ⊆ hemi C i b) :
    hemi C j b ⊆ hemi C i b := by
  let γj : Path (C.param (Circle.exp (C.angle i)) : ℂ) (C.param (-Circle.exp (C.angle i)) : ℂ) :=
    (C.arc j).cast (by rw [hang]) (by rw [hang])
  have hγj_range : range γj = range (C.arc j) := rfl
  have hsemi_eq : range (semiArc C j b) = range (semiArc C i b) := by
    ext z; constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by simp [semiArc, hang]⟩
  have htriad : IsThetaTriad (semiArc C i b) γj (C.arc i) := by
    refine isThetaTriad_iff.mpr ⟨semiArc_injective C i b, C.arc_injective j, C.arc_injective i,
      ?_, ?_, range_semiArc_inter_range_arc C i b⟩
    · rw [hγj_range, ← hsemi_eq, range_semiArc_inter_range_arc C j b, hang]
    · ext z
      simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
        by_cases h1 : C.arc j t₁ ∈ C.curve
        · rcases (C.arc_mem_curve_iff j t₁).mp h1 with rfl | rfl
          · exact Or.inl (by change C.arc j 0 = _; rw [(C.arc j).source, hang])
          · exact Or.inr (by change C.arc j 1 = _; rw [(C.arc j).target, hang])
        · exfalso
          exact disjoint_left.mp (disjoint_hemi_range_arc C i b)
            (hsub ⟨t₁, mem_Ioo_of_notMem_curve C h1, rfl⟩) ⟨t₂, ht₂⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, γj.source⟩, ⟨0, (C.arc i).source⟩⟩
        · exact ⟨⟨1, γj.target⟩, ⟨1, (C.arc i).target⟩⟩
  have hcross : γj '' Ioo (0 : I) 1 ⊆
      filledHull (range (semiArc C i b) ∪ range (C.arc i)) \
        (range (semiArc C i b) ∪ range (C.arc i)) := by
    rw [← jordanInside_def]; exact hsub
  have hunion := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
  intro z hz
  rw [hemi, jordanInside_def, hsemi_eq, ← hγj_range] at hz
  have hz2 : z ∈ (filledHull (range (semiArc C i b) ∪ range (C.arc i)) \
      (range (semiArc C i b) ∪ range (C.arc i))) \ range γj := by
    rw [hunion]; exact Or.inl hz
  rw [hemi, jordanInside_def]
  exact hz2.1

private lemma parallel_arc_opp_hemi {n : ℕ} (C : AntipodalCrosscut n)
    {i j : Fin n} (b : Bool) (hij : i ≠ j) (hang : C.angle i = C.angle j)
    (hsub : C.arc j '' Ioo (0 : I) 1 ⊆ hemi C i b) :
    C.arc i '' Ioo (0 : I) 1 ⊆ hemi C j (!b) := by
  have hcontra : ¬ (C.arc i '' Ioo (0 : I) 1 ⊆ hemi C j b) := fun h ↦
    disjoint_left.mp (disjoint_hemi_range_arc C i b)
      (hemi_subset_hemi_of_parallel C b hang hsub
        (h ⟨⟨1 / 2, by norm_num⟩, mid_I_mem_Ioo, rfl⟩))
      (mem_range_self _)
  rcases parallel_dichotomy C hij.symm hang.symm with hpos | hneg
  · cases b
    · exact hpos
    · exact False.elim (hcontra hpos)
  · cases b
    · exact False.elim (hcontra hneg)
    · exact hneg

private def wireLt {n : ℕ} (C : AntipodalCrosscut n) (i j : Fin n) : Prop :=
  C.angle i < C.angle j ∨ (C.angle i = C.angle j ∧ C.arc j '' Ioo (0 : I) 1 ⊆ hemi C i true)

private lemma wireLt_irrefl {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) :
    ¬ wireLt C i i := by
  rintro (hlt | ⟨-, hsub⟩)
  · exact lt_irrefl _ hlt
  · exact disjoint_left.mp (disjoint_hemi_range_arc C i true)
      (hsub ⟨⟨1 / 2, by norm_num⟩, mid_I_mem_Ioo, rfl⟩) (mem_range_self _)

private lemma wireLt_trans {n : ℕ} (C : AntipodalCrosscut n) {i j k : Fin n}
    (hij : wireLt C i j) (hjk : wireLt C j k) : wireLt C i k := by
  rcases hij with h1 | ⟨heq1, hsub1⟩
  · rcases hjk with h2 | ⟨heq2, -⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases hjk with h2 | ⟨heq2, hsub2⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2,
        hsub2.trans (hemi_subset_hemi_of_parallel C true heq1 hsub1)⟩

private lemma wireLt_trichotomy {n : ℕ} (C : AntipodalCrosscut n) (i j : Fin n) :
    wireLt C i j ∨ i = j ∨ wireLt C j i := by
  rcases eq_or_ne i j with rfl | hne
  · exact Or.inr (Or.inl rfl)
  · rcases lt_trichotomy (C.angle i) (C.angle j) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases parallel_dichotomy C hne heq with hpos | hneg
      · exact Or.inl (Or.inr ⟨heq, hpos⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, parallel_arc_opp_hemi C false hne heq hneg⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))

private noncomputable def reindex {n : ℕ} (C : AntipodalCrosscut n) (e : Fin n ≃ Fin n) :
    AntipodalCrosscut n where
  two_le := C.two_le
  curve := C.curve
  param := C.param
  angle i := C.angle (e i)
  angle_mem i := C.angle_mem (e i)
  arc i := C.arc (e i)
  arc_injective i := C.arc_injective (e i)
  arc_interior i := C.arc_interior (e i)
  disjoint_of_angle_eq hij := C.disjoint_of_angle_eq (e.injective.ne hij)
  existsUnique_of_angle_ne h := C.existsUnique_of_angle_ne h
  exists_angle_ne := by
    obtain ⟨i, j, hij⟩ := C.exists_angle_ne
    exact ⟨e.symm i, e.symm j, by simpa using hij⟩

private lemma exists_sortEquiv {n : ℕ} (C : AntipodalCrosscut n) :
    ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, i < j ↔ wireLt (reindex C e) i j := by
  classical
  let rk : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun k : Fin n ↦ wireLt C k i).card
  have hrk_lt : ∀ i : Fin n, rk i < n := fun i ↦ by
    have hss : (Finset.univ.filter fun k : Fin n ↦ wireLt C k i) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
        have hi : i ∈ Finset.univ.filter fun k : Fin n ↦ wireLt C k i := by
          rw [h]; exact Finset.mem_univ i
        exact wireLt_irrefl C i (Finset.mem_filter.mp hi).2⟩
    simpa [rk] using Finset.card_lt_card hss
  have hrk_mono : ∀ {i j : Fin n}, wireLt C i j → rk i < rk j := fun {i j} hij ↦ by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact wireLt_trans C hk hij
    · have hi : i ∈ Finset.univ.filter fun k : Fin n ↦ wireLt C k i := by rw [h]; simp [hij]
      exact wireLt_irrefl C i (Finset.mem_filter.mp hi).2
  let f : Fin n → Fin n := fun i ↦ ⟨rk i, hrk_lt i⟩
  have hf_inj : Function.Injective f := fun i j h ↦ by
    rcases wireLt_trichotomy C i j with hlt | rfl | hgt
    · exact False.elim ((hrk_mono hlt).ne (congrArg Fin.val h))
    · rfl
    · exact False.elim ((hrk_mono hgt).ne (congrArg Fin.val h).symm)
  let e : Fin n ≃ Fin n := (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)).symm
  have hf_lt_iff : ∀ a b : Fin n, f a < f b ↔ wireLt C a b := fun a b ↦
    ⟨fun hlt ↦ (wireLt_trichotomy C a b).elim id fun h ↦ h.elim
        (fun heq ↦ False.elim (lt_irrefl _ (heq ▸ hlt)))
        (fun hgt ↦ False.elim (lt_asymm hlt (hrk_mono hgt))),
      hrk_mono⟩
  refine ⟨e, fun i j ↦ ?_⟩
  change i < j ↔ wireLt C (e i) (e j)
  rw [← hf_lt_iff]
  change i < j ↔ (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)) (e i) <
    (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)) (e j)
  simp [e]

end CrossingAndOrder

/-! ### 3. Inductive Sweep on a Sorted Crosscut System -/

section InductiveSweep

private def arcInt {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) : Set ℂ :=
  C.arc i '' Ioo (0 : I) 1

private noncomputable def paramOf {n : ℕ} (C : AntipodalCrosscut n) (i : Fin n) (z : ℂ) :
    I := by classical exact if h : z ∈ arcInt C i then h.choose else 0

private lemma paramOf_mem_Ioo {n : ℕ} (C : AntipodalCrosscut n) {i : Fin n} {z : ℂ}
    (hz : z ∈ arcInt C i) : paramOf C i z ∈ Ioo (0 : I) 1 := by
  classical simp only [paramOf, hz, ↓reduceDIte]; exact hz.choose_spec.1

private lemma arc_paramOf {n : ℕ} (C : AntipodalCrosscut n) {i : Fin n} {z : ℂ}
    (hz : z ∈ arcInt C i) : C.arc i (paramOf C i z) = z := by
  classical simp only [paramOf, hz, ↓reduceDIte]; exact hz.choose_spec.2

private lemma paramOf_eq_iff {n : ℕ} (C : AntipodalCrosscut n) {i : Fin n} {z₁ z₂ : ℂ}
    (h₁ : z₁ ∈ arcInt C i) (h₂ : z₂ ∈ arcInt C i) :
    paramOf C i z₁ = paramOf C i z₂ ↔ z₁ = z₂ :=
  ⟨fun h ↦ by rw [← arc_paramOf C h₁, ← arc_paramOf C h₂, h], fun h ↦ h ▸ rfl⟩

private noncomputable def crossPt {n : ℕ} (C : AntipodalCrosscut n) (i j : Fin n) : ℂ := by
  classical exact if h : C.angle i ≠ C.angle j then (C.existsUnique_of_angle_ne h).choose else 0

private lemma crossPt_mem_left {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (h : C.angle i ≠ C.angle j) : crossPt C i j ∈ arcInt C i := by
  unfold crossPt; split_ifs; exact (C.existsUnique_of_angle_ne h).choose_spec.1.1

private lemma crossPt_mem_right {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (h : C.angle i ≠ C.angle j) : crossPt C i j ∈ arcInt C j := by
  unfold crossPt; split_ifs; exact (C.existsUnique_of_angle_ne h).choose_spec.1.2

private lemma crossPt_eq_of_mem {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (h : C.angle i ≠ C.angle j) {z : ℂ} (hi : z ∈ arcInt C i) (hj : z ∈ arcInt C j) :
    z = crossPt C i j := by
  unfold crossPt; split_ifs; exact (C.existsUnique_of_angle_ne h).choose_spec.2 z ⟨hi, hj⟩

private lemma crossPt_mem_affineVertices {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (h : C.angle i ≠ C.angle j) : crossPt C i j ∈ C.affineVertices :=
  C.mem_affineVertices_iff.mpr
    ⟨i, j, fun heq ↦ h (congrArg C.angle heq), crossPt_mem_left C h, crossPt_mem_right C h⟩

private lemma angle_ne_of_mem_inter {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (hij : i ≠ j) {z : ℂ} (hi : z ∈ arcInt C i) (hj : z ∈ arcInt C j) :
    C.angle i ≠ C.angle j := fun hang ↦ disjoint_left.mp (C.disjoint_of_angle_eq hij hang) hi hj

private lemma eq_of_mem_inter_twice {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (hij : i ≠ j) {z₁ z₂ : ℂ} (hi₁ : z₁ ∈ arcInt C i) (hj₁ : z₁ ∈ arcInt C j)
    (hi₂ : z₂ ∈ arcInt C i) (hj₂ : z₂ ∈ arcInt C j) : z₁ = z₂ := by
  have hne := angle_ne_of_mem_inter C hij hi₁ hj₁
  exact (crossPt_eq_of_mem C hne hi₁ hj₁).trans (crossPt_eq_of_mem C hne hi₂ hj₂).symm

private lemma crossing_side_paramOf {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (hij : C.angle i < C.angle j) :
    (∀ z ∈ arcInt C j, paramOf C j z < paramOf C j (crossPt C i j) → z ∈ hemi C i true) ∧
    (∀ z ∈ arcInt C j, paramOf C j (crossPt C i j) < paramOf C j z → z ∈ hemi C i false) ∧
    (∀ z ∈ arcInt C i, paramOf C i z < paramOf C i (crossPt C i j) → z ∈ hemi C j false) ∧
    (∀ z ∈ arcInt C i, paramOf C i (crossPt C i j) < paramOf C i z → z ∈ hemi C j true) := by
  have hne : C.angle i ≠ C.angle j := hij.ne
  have hc := crossing_side_of_angle_lt C hij (paramOf_mem_Ioo C (crossPt_mem_left C hne))
    (paramOf_mem_Ioo C (crossPt_mem_right C hne))
    ((arc_paramOf C (crossPt_mem_left C hne)).trans (arc_paramOf C (crossPt_mem_right C hne)).symm)
  refine ⟨fun z hz hlt ↦ ?_, fun z hz hlt ↦ ?_, fun z hz hlt ↦ ?_, fun z hz hlt ↦ ?_⟩
  · rw [← arc_paramOf C hz]; exact hc.1 _ ⟨(paramOf_mem_Ioo C hz).1, hlt⟩
  · rw [← arc_paramOf C hz]; exact hc.2.1 _ ⟨hlt, (paramOf_mem_Ioo C hz).2⟩
  · rw [← arc_paramOf C hz]; exact hc.2.2.1 _ ⟨(paramOf_mem_Ioo C hz).1, hlt⟩
  · rw [← arc_paramOf C hz]; exact hc.2.2.2 _ ⟨hlt, (paramOf_mem_Ioo C hz).2⟩

private noncomputable def Vaff {n : ℕ} (C : AntipodalCrosscut n) : Finset ℂ :=
  C.finite_affineVertices.toFinset

private lemma mem_Vaff_iff {n : ℕ} (C : AntipodalCrosscut n) {z : ℂ} :
    z ∈ Vaff C ↔ z ∈ C.affineVertices := Set.Finite.mem_toFinset C.finite_affineVertices

private lemma Vaff_nonempty {n : ℕ} (C : AntipodalCrosscut n) : (Vaff C).Nonempty := by
  obtain ⟨i, j, hij⟩ := C.exists_angle_ne
  exact ⟨crossPt C i j, (mem_Vaff_iff C).mpr (crossPt_mem_affineVertices C hij)⟩

private structure SweepInv {n : ℕ} (C : AntipodalCrosscut n)
    (D : Finset ℂ) (perm : Equiv.Perm (Fin n)) : Prop where
  hsub : D ⊆ Vaff C
  hdown : ∀ (i : Fin n) (v w : ℂ), v ∈ Vaff C → w ∈ D → v ∈ arcInt C i → w ∈ arcInt C i →
    paramOf C i v < paramOf C i w → v ∈ D
  hpar : ∀ {i j : Fin n}, i < j → C.angle i = C.angle j → perm i < perm j
  hcross : ∀ {i j : Fin n}, i < j → C.angle i < C.angle j →
    (perm i < perm j ↔ crossPt C i j ∉ D)

private lemma sweepInv_empty {n : ℕ} (C : AntipodalCrosscut n) : SweepInv C ∅ 1 where
  hsub := Finset.empty_subset _
  hdown _ _ _ _ hw := False.elim (Finset.notMem_empty _ hw)
  hpar hij _ := hij
  hcross hij _ := by simp [hij]

private noncomputable def activeSet {n : ℕ} (C : AntipodalCrosscut n) (D : Finset ℂ) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun u : Fin n ↦ ∃ v ∈ Vaff C \ D, v ∈ arcInt C u

private lemma mem_activeSet_iff {n : ℕ} (C : AntipodalCrosscut n) {D : Finset ℂ} {u : Fin n} :
    u ∈ activeSet C D ↔ ∃ v ∈ Vaff C \ D, v ∈ arcInt C u := by classical simp [activeSet]

private noncomputable def minVert {n : ℕ} (C : AntipodalCrosscut n) (D : Finset ℂ)
    (u : Fin n) : ℂ := by
  classical
  exact if hu : ((Vaff C \ D).filter fun v ↦ v ∈ arcInt C u).Nonempty then
    ((Vaff C \ D).filter fun v ↦ v ∈ arcInt C u).exists_min_image (paramOf C u) hu |>.choose
  else 0

private lemma minVert_spec {n : ℕ} (C : AntipodalCrosscut n) {D : Finset ℂ} {u : Fin n}
    (hu : u ∈ activeSet C D) :
    minVert C D u ∈ Vaff C \ D ∧ minVert C D u ∈ arcInt C u ∧
      ∀ v ∈ Vaff C \ D, v ∈ arcInt C u → paramOf C u (minVert C D u) ≤ paramOf C u v := by
  classical
  have hne : ((Vaff C \ D).filter fun v ↦ v ∈ arcInt C u).Nonempty := by
    obtain ⟨v, hv, hvu⟩ := (mem_activeSet_iff C).mp hu
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvu⟩⟩
  have hspec := (((Vaff C \ D).filter fun v ↦ v ∈ arcInt C u).exists_min_image
    (paramOf C u) hne).choose_spec
  simp only [minVert, hne, ↓reduceDIte]
  have hmem := Finset.mem_filter.mp hspec.1
  exact ⟨hmem.1, hmem.2, fun v hv hvu ↦ hspec.2 v (Finset.mem_filter.mpr ⟨hv, hvu⟩)⟩

private lemma paramOf_lt_of_mem_D_notMem_D {n : ℕ} {C : AntipodalCrosscut n}
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    {u : Fin n} {z v : ℂ} (hzD : z ∈ D) (hv : v ∈ Vaff C \ D)
    (hzu : z ∈ arcInt C u) (hvu : v ∈ arcInt C u) :
    paramOf C u z < paramOf C u v := by
  rcases lt_trichotomy (paramOf C u z) (paramOf C u v) with hlt | heq | hgt
  · exact hlt
  · exact False.elim ((Finset.mem_sdiff.mp hv).2 ((paramOf_eq_iff C hzu hvu).mp heq ▸ hzD))
  · exact False.elim ((Finset.mem_sdiff.mp hv).2
      (hInv.hdown u v z (Finset.mem_sdiff.mp hv).1 hzD hvu hzu hgt))

private lemma angle_lt_of_perm_lt_of_notMem_D {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j)
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    {u w : Fin n} (hperm : perm u < perm w) {z : ℂ} (hz : z ∉ D)
    (hzu : z ∈ arcInt C u) (hzw : z ∈ arcInt C w) :
    C.angle u < C.angle w := by
  have huw_ne : u ≠ w := fun h ↦ hperm.ne (congrArg perm h)
  rcases lt_or_gt_of_ne (angle_ne_of_mem_inter C huw_ne hzu hzw) with hlt | hgt
  · exact hlt
  · exfalso
    have hzeq : z = crossPt C w u := crossPt_eq_of_mem C hgt.ne hzw hzu
    exact lt_asymm hperm ((hInv.hcross ((hsort w u).mpr (Or.inl hgt)) hgt).mpr (hzeq ▸ hz))

private lemma mem_hemi_false_of_perm_lt {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j)
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    {u w : Fin n} (hu : u ∈ activeSet C D) (hperm : perm u < perm w)
    (hnot : minVert C D u ∉ arcInt C w) :
    minVert C D u ∈ hemi C w false := by
  obtain ⟨hv, hvu, hmin⟩ := minVert_spec C hu
  rcases lt_trichotomy (C.angle u) (C.angle w) with hlt | heq | hgt
  · have hnotD : crossPt C u w ∉ D := (hInv.hcross ((hsort u w).mpr (Or.inl hlt)) hlt).mp hperm
    have hmem : crossPt C u w ∈ Vaff C \ D :=
      Finset.mem_sdiff.mpr ⟨(mem_Vaff_iff C).mpr (crossPt_mem_affineVertices C hlt.ne), hnotD⟩
    have hle := hmin _ hmem (crossPt_mem_left C hlt.ne)
    have hlt_p : paramOf C u (minVert C D u) < paramOf C u (crossPt C u w) :=
      lt_of_le_of_ne hle fun h ↦ hnot
        ((paramOf_eq_iff C hvu (crossPt_mem_left C hlt.ne)).mp h ▸ crossPt_mem_right C hlt.ne)
    exact (crossing_side_paramOf C hlt).2.2.1 _ hvu hlt_p
  · have huw_ne : u ≠ w := fun h ↦ hperm.ne (congrArg perm h)
    have huw : u < w := (lt_or_gt_of_ne huw_ne).elim id fun h ↦
      False.elim (lt_asymm hperm (hInv.hpar h heq.symm))
    rcases (hsort u w).mp huw with hlt | ⟨-, hsub⟩
    · exact False.elim (hlt.ne heq)
    · exact parallel_arc_opp_hemi C true huw_ne heq hsub hvu
  · have hmemD : crossPt C w u ∈ D := by
      by_contra hnotD
      exact lt_asymm hperm ((hInv.hcross ((hsort w u).mpr (Or.inl hgt)) hgt).mpr hnotD)
    have hlt_p := paramOf_lt_of_mem_D_notMem_D hInv hmemD hv (crossPt_mem_right C hgt.ne) hvu
    exact (crossing_side_paramOf C hgt).2.1 _ hvu hlt_p

private lemma mem_hemi_true_of_lt_perm {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j)
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    {u w : Fin n} (hu : u ∈ activeSet C D) (hperm : perm w < perm u)
    (hnot : minVert C D u ∉ arcInt C w) :
    minVert C D u ∈ hemi C w true := by
  obtain ⟨hv, hvu, hmin⟩ := minVert_spec C hu
  rcases lt_trichotomy (C.angle w) (C.angle u) with hlt | heq | hgt
  · have hnotD : crossPt C w u ∉ D := (hInv.hcross ((hsort w u).mpr (Or.inl hlt)) hlt).mp hperm
    have hmem : crossPt C w u ∈ Vaff C \ D :=
      Finset.mem_sdiff.mpr ⟨(mem_Vaff_iff C).mpr (crossPt_mem_affineVertices C hlt.ne), hnotD⟩
    have hle := hmin _ hmem (crossPt_mem_right C hlt.ne)
    have hlt_p : paramOf C u (minVert C D u) < paramOf C u (crossPt C w u) :=
      lt_of_le_of_ne hle fun h ↦ hnot
        ((paramOf_eq_iff C hvu (crossPt_mem_right C hlt.ne)).mp h ▸ crossPt_mem_left C hlt.ne)
    exact (crossing_side_paramOf C hlt).1 _ hvu hlt_p
  · have hwu_ne : w ≠ u := fun h ↦ hperm.ne (congrArg perm h)
    have hwu : w < u := (lt_or_gt_of_ne hwu_ne).elim id fun h ↦
      False.elim (lt_asymm hperm (hInv.hpar h heq.symm))
    rcases (hsort w u).mp hwu with hlt | ⟨-, hsub⟩
    · exact False.elim (hlt.ne heq)
    · exact hsub hvu
  · have hmemD : crossPt C u w ∈ D := by
      by_contra hnotD
      exact lt_asymm hperm ((hInv.hcross ((hsort u w).mpr (Or.inl hgt)) hgt).mpr hnotD)
    have hlt_p := paramOf_lt_of_mem_D_notMem_D hInv hmemD hv (crossPt_mem_left C hgt.ne) hvu
    exact (crossing_side_paramOf C hgt).2.2.2 _ hvu hlt_p

private lemma no_triangle_ux {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j)
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    {u x b : Fin n} (hu : u ∈ activeSet C D) (hx : x ∈ activeSet C D)
    (hux : perm u < perm x) (hxb : perm x < perm b)
    (hub : minVert C D u ∈ arcInt C b) (hxu : minVert C D x ∈ arcInt C u)
    (hne : minVert C D x ≠ minVert C D u) : False := by
  obtain ⟨hvu_mem, hvu_arc, hvu_min⟩ := minVert_spec C hu
  obtain ⟨hvx_mem, -, -⟩ := minVert_spec C hx
  have hub_ne : u ≠ b := fun h ↦ (hux.trans hxb).ne (congrArg perm h)
  have hang_ub : C.angle u < C.angle b :=
    angle_lt_of_perm_lt_of_notMem_D hsort hInv (hux.trans hxb)
      (Finset.mem_sdiff.mp hvu_mem).2 hvu_arc hub
  have hv_eq : minVert C D u = crossPt C u b := crossPt_eq_of_mem C hang_ub.ne hvu_arc hub
  have hx_not_b : minVert C D x ∉ arcInt C b := fun hxb_mem ↦
    hne (eq_of_mem_inter_twice C hub_ne hxu hxb_mem hvu_arc hub)
  have hx_neg := mem_hemi_false_of_perm_lt hsort hInv hx hxb hx_not_b
  have hlt : paramOf C u (crossPt C u b) < paramOf C u (minVert C D x) :=
    hv_eq ▸ lt_of_le_of_ne (hvu_min _ hvx_mem hxu) fun h ↦
      hne ((paramOf_eq_iff C hvu_arc hxu).mp h).symm
  exact disjoint_left.mp (disjoint_hemi C b)
    ((crossing_side_paramOf C hang_ub).2.2.2 _ hxu hlt) hx_neg

private lemma sweep_step {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j)
    {D : Finset ℂ} {perm : Equiv.Perm (Fin n)} (hInv : SweepInv C D perm)
    (hne : D ≠ Vaff C) :
    ∃ (v : ℂ) (l r : ℕ) (hr : r < n),
      v ∈ Vaff C \ D ∧ l < r ∧
      (∀ w : Fin n, v ∈ arcInt C w ↔ l ≤ (perm w).val ∧ (perm w).val ≤ r) ∧
      SweepInv C (insert v D) (perm.trans (reverseIntervalPerm l r hr)) := by
  classical
  have hsdiff_ne : (Vaff C \ D).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm hInv.hsub h)
  have hAct_ne : (activeSet C D).Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hsdiff_ne
    obtain ⟨i, _, -, hvi, -⟩ :=
      C.mem_affineVertices_iff.mp ((mem_Vaff_iff C).mp (Finset.mem_sdiff.mp hv₀).1)
    exact ⟨i, (mem_activeSet_iff C).mpr ⟨v₀, hv₀, hvi⟩⟩
  let Cand : Finset (Fin n) :=
    (activeSet C D).filter fun u ↦ ∀ w : Fin n, minVert C D u ∈ arcInt C w → perm u ≤ perm w
  have hCand_ne : Cand.Nonempty := by
    obtain ⟨u₀, hu₀, hmin⟩ := (activeSet C D).exists_min_image perm hAct_ne
    refine ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, fun w hw ↦ hmin w ?_⟩⟩
    exact (mem_activeSet_iff C).mpr ⟨minVert C D u₀, (minVert_spec C hu₀).1, hw⟩
  obtain ⟨aStar, haStar_mem, haStar_max⟩ := Cand.exists_max_image perm hCand_ne
  obtain ⟨haStar_act, haStar_cand⟩ := Finset.mem_filter.mp haStar_mem
  set vStar : ℂ := minVert C D aStar
  obtain ⟨hvStar_mem, hvStar_arc, hvStar_min⟩ := minVert_spec C haStar_act
  -- Step A: `vStar` is the minimum unswept vertex on every incident wire `c₀`.
  have hReady : ∀ c₀ : Fin n, vStar ∈ arcInt C c₀ →
      c₀ ∈ activeSet C D ∧ minVert C D c₀ = vStar := by
    intro c₀ hc₀_arc
    have hc₀_act : c₀ ∈ activeSet C D := (mem_activeSet_iff C).mpr ⟨vStar, hvStar_mem, hc₀_arc⟩
    refine ⟨hc₀_act, ?_⟩
    by_contra hc₀_ne
    have ha_lt_c₀ : perm aStar < perm c₀ :=
      lt_of_le_of_ne (haStar_cand c₀ hc₀_arc) fun h ↦ hc₀_ne (by rw [← perm.injective h])
    let B : Finset (Fin n) := (activeSet C D).filter fun x ↦
      perm aStar < perm x ∧ perm x ≤ perm c₀ ∧ minVert C D x ≠ vStar
    have hB_ne : B.Nonempty :=
      ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_act, ha_lt_c₀, le_rfl, hc₀_ne⟩⟩
    obtain ⟨x, hx_mem, hx_min⟩ := B.exists_min_image perm hB_ne
    obtain ⟨hx_act, ha_lt_x, hx_le_c₀, hx_ne_v⟩ := Finset.mem_filter.mp hx_mem
    obtain ⟨hvx_mem, hvx_arc, -⟩ := minVert_spec C hx_act
    have hx_not_Cand : ¬ ∀ w : Fin n, minVert C D x ∈ arcInt C w → perm x ≤ perm w :=
      fun h ↦ lt_irrefl (perm aStar) (lt_of_lt_of_le ha_lt_x
        (haStar_max x (Finset.mem_filter.mpr ⟨hx_act, h⟩)))
    push Not at hx_not_Cand
    obtain ⟨d, hd_arc, hd_lt_x⟩ := hx_not_Cand
    have hd_act : d ∈ activeSet C D := (mem_activeSet_iff C).mpr ⟨minVert C D x, hvx_mem, hd_arc⟩
    by_cases hda : perm aStar ≤ perm d
    · have hmd : minVert C D d = vStar := by
        rcases eq_or_lt_of_le hda with heq | hlt
        · rw [← perm.injective heq]
        · by_contra hne_d
          have hdB : d ∈ B := Finset.mem_filter.mpr
            ⟨hd_act, hlt, hd_lt_x.le.trans hx_le_c₀, hne_d⟩
          exact not_le_of_gt hd_lt_x (hx_min d hdB)
      rcases eq_or_lt_of_le hx_le_c₀ with hxc_eq | hx_lt_c₀
      · have hxc : x = c₀ := perm.injective hxc_eq
        exact hx_ne_v (eq_of_mem_inter_twice C (fun h ↦ hd_lt_x.ne (congrArg perm h))
          hd_arc hvx_arc (hmd ▸ (minVert_spec C hd_act).2.1) (hxc ▸ hc₀_arc))
      · exact no_triangle_ux hsort hInv hd_act hx_act hd_lt_x hx_lt_c₀
          (hmd ▸ hc₀_arc) hd_arc (hmd ▸ hx_ne_v)
    · push Not at hda
      have hv_not_d : vStar ∉ arcInt C d := fun hvd ↦ not_le_of_gt hda (haStar_cand d hvd)
      have hx_not_a : minVert C D x ∉ arcInt C aStar := fun hxa ↦ by
        rcases eq_or_lt_of_le hx_le_c₀ with hxc_eq | hx_lt_c₀
        · exact hx_ne_v (eq_of_mem_inter_twice C (fun h ↦ ha_lt_x.ne (congrArg perm h))
            hxa hvx_arc hvStar_arc (perm.injective hxc_eq ▸ hc₀_arc))
        · exact no_triangle_ux hsort hInv haStar_act hx_act ha_lt_x hx_lt_c₀
            hc₀_arc hxa hx_ne_v
      have hx_pos_a := mem_hemi_true_of_lt_perm hsort hInv hx_act ha_lt_x hx_not_a
      have hang_da : C.angle d < C.angle aStar := by
        rcases lt_trichotomy (C.angle d) (C.angle aStar) with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hda_ne : d ≠ aStar := fun h ↦ hda.ne (congrArg perm h)
          have hda_lt : d < aStar := (lt_or_gt_of_ne hda_ne).elim id fun h ↦
            False.elim (lt_asymm hda (hInv.hpar h heq.symm))
          rcases (hsort d aStar).mp hda_lt with hlt | ⟨-, hsub⟩
          · exact hlt.ne heq
          · exact disjoint_left.mp (disjoint_hemi C aStar) hx_pos_a
              (parallel_arc_opp_hemi C true hda_ne heq hsub hd_arc)
        · exfalso
          have hcr_D : crossPt C aStar d ∈ D := by
            by_contra hnotD
            exact lt_asymm hda ((hInv.hcross ((hsort aStar d).mpr (Or.inl hgt)) hgt).mpr hnotD)
          have hcr_lt_x :=
            paramOf_lt_of_mem_D_notMem_D hInv hcr_D hvx_mem (crossPt_mem_right C hgt.ne) hd_arc
          exact disjoint_left.mp (disjoint_hemi C aStar) hx_pos_a
            ((crossing_side_paramOf C hgt).2.1 _ hd_arc hcr_lt_x)
      have hang_ac : C.angle aStar < C.angle c₀ :=
        angle_lt_of_perm_lt_of_notMem_D hsort hInv ha_lt_c₀
          (Finset.mem_sdiff.mp hvStar_mem).2 hvStar_arc hc₀_arc
      have hang_dc : C.angle d < C.angle c₀ := hang_da.trans hang_ac
      have hcr_da_notD : crossPt C d aStar ∉ D :=
        (hInv.hcross ((hsort d aStar).mpr (Or.inl hang_da)) hang_da).mp hda
      have hcr_da_lt_x : paramOf C d (crossPt C d aStar) < paramOf C d (minVert C D x) := by
        rcases lt_trichotomy (paramOf C d (crossPt C d aStar))
            (paramOf C d (minVert C D x)) with hlt | heq | hgt
        · exact hlt
        · exact False.elim (hx_not_a
            ((paramOf_eq_iff C (crossPt_mem_left C hang_da.ne) hd_arc).mp heq ▸
              crossPt_mem_right C hang_da.ne))
        · exact False.elim (disjoint_left.mp (disjoint_hemi C aStar) hx_pos_a
            ((crossing_side_paramOf C hang_da).2.2.1 _ hd_arc hgt))
      have hx_le_cr_dc : paramOf C d (minVert C D x) ≤ paramOf C d (crossPt C d c₀) := by
        by_cases hxc_arc : minVert C D x ∈ arcInt C c₀
        · rw [crossPt_eq_of_mem C hang_dc.ne hd_arc hxc_arc]
        · have hx_lt_c₀ : perm x < perm c₀ :=
            lt_of_le_of_ne hx_le_c₀ fun h ↦ hxc_arc (perm.injective h ▸ hvx_arc)
          have hx_neg_c := mem_hemi_false_of_perm_lt hsort hInv hx_act hx_lt_c₀ hxc_arc
          by_contra hgt; push Not at hgt
          exact disjoint_left.mp (disjoint_hemi C c₀)
            ((crossing_side_paramOf C hang_dc).2.2.2 _ hd_arc hgt) hx_neg_c
      have hcr_da_neg_c := (crossing_side_paramOf C hang_dc).2.2.1 _
        (crossPt_mem_left C hang_da.ne) (lt_of_lt_of_le hcr_da_lt_x hx_le_cr_dc)
      have hv_eq_cr_ac : vStar = crossPt C aStar c₀ :=
        crossPt_eq_of_mem C hang_ac.ne hvStar_arc hc₀_arc
      have hcr_da_mem : crossPt C d aStar ∈ Vaff C \ D :=
        Finset.mem_sdiff.mpr
          ⟨(mem_Vaff_iff C).mpr (crossPt_mem_affineVertices C hang_da.ne), hcr_da_notD⟩
      have hlt_a : paramOf C aStar (crossPt C aStar c₀) < paramOf C aStar (crossPt C d aStar) :=
        hv_eq_cr_ac ▸ lt_of_le_of_ne (hvStar_min _ hcr_da_mem (crossPt_mem_right C hang_da.ne))
          fun h ↦ by
            have heq : vStar = crossPt C d aStar :=
              (paramOf_eq_iff C hvStar_arc (crossPt_mem_right C hang_da.ne)).mp h
            exact hv_not_d (heq ▸ crossPt_mem_left C hang_da.ne)
      exact disjoint_left.mp (disjoint_hemi C c₀)
        ((crossing_side_paramOf C hang_ac).2.2.2 _ (crossPt_mem_right C hang_da.ne) hlt_a)
        hcr_da_neg_c
  -- Step B: Wires incident to `vStar` occupy a contiguous slot interval `[l, r]`.
  let S : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ vStar ∈ arcInt C w
  have hS_ne : S.Nonempty := ⟨aStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvStar_arc⟩⟩
  obtain ⟨bMax, hbMax_mem, hbMax_max⟩ := S.exists_max_image perm hS_ne
  have hbMax_arc : vStar ∈ arcInt C bMax := (Finset.mem_filter.mp hbMax_mem).2
  have ha_lt_b : perm aStar < perm bMax := by
    obtain ⟨i, j, hij, hvi, hvj⟩ :=
      C.mem_affineVertices_iff.mp ((mem_Vaff_iff C).mp (Finset.mem_sdiff.mp hvStar_mem).1)
    have hother : ∃ w ∈ S, w ≠ aStar :=
      if hi : i = aStar then ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩,
        fun hj ↦ hij (hi.trans hj.symm)⟩
      else ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, hi⟩
    obtain ⟨w, hwS, hwa⟩ := hother
    have hlt : perm aStar < perm w :=
      lt_of_le_of_ne (haStar_cand w (Finset.mem_filter.mp hwS).2) fun h ↦
        hwa (perm.injective h).symm
    exact lt_of_lt_of_le hlt (hbMax_max w hwS)
  let l : ℕ := (perm aStar).val
  let r : ℕ := (perm bMax).val
  have hr : r < n := (perm bMax).isLt
  have hContig : ∀ w : Fin n, vStar ∈ arcInt C w ↔ l ≤ (perm w).val ∧ (perm w).val ≤ r := by
    intro w
    refine ⟨fun hw ↦ ⟨haStar_cand w hw,
      hbMax_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩, fun ⟨hlw, hwr⟩ ↦ ?_⟩
    by_cases h1 : (perm w).val = l
    · exact (perm.injective (Fin.ext h1)).symm ▸ hvStar_arc
    · by_cases h2 : (perm w).val = r
      · exact (perm.injective (Fin.ext h2)).symm ▸ hbMax_arc
      · by_contra hnot
        have h1' := mem_hemi_false_of_perm_lt hsort hInv haStar_act
          (Fin.lt_def.mpr (lt_of_le_of_ne hlw (Ne.symm h1))) hnot
        obtain ⟨hb_act, hb_min⟩ := hReady bMax hbMax_arc
        have h2' := hb_min ▸ mem_hemi_true_of_lt_perm hsort hInv hb_act
          (Fin.lt_def.mpr (lt_of_le_of_ne hwr h2)) (hb_min.symm ▸ hnot)
        exact disjoint_left.mp (disjoint_hemi C w) h2' h1'
  -- Step C: Reversing `[l, r]` preserves `SweepInv`.
  refine ⟨vStar, l, r, hr, hvStar_mem, ha_lt_b, hContig,
    ⟨Finset.insert_subset (Finset.mem_sdiff.mp hvStar_mem).1 hInv.hsub, ?_, ?_, ?_⟩⟩
  · intro i v w hvV hwD hvi hwi hlt
    rcases Finset.mem_insert.mp hwD with rfl | hw_old
    · obtain ⟨hi_act, hi_min⟩ := hReady i hwi
      by_contra hnot
      have hv_sd : v ∈ Vaff C \ D :=
        Finset.mem_sdiff.mpr ⟨hvV, fun h ↦ hnot (Finset.mem_insert_of_mem h)⟩
      exact not_le_of_gt hlt (hi_min ▸ (minVert_spec C hi_act).2.2 v hv_sd hvi)
    · exact Finset.mem_insert_of_mem (hInv.hdown i v w hvV hw_old hvi hwi hlt)
  · intro i j hij hang
    simp only [Equiv.trans_apply]
    have hnot : ¬ ((l ≤ (perm i).val ∧ (perm i).val ≤ r) ∧
        (l ≤ (perm j).val ∧ (perm j).val ≤ r)) := fun ⟨hi, hj⟩ ↦
      disjoint_left.mp (C.disjoint_of_angle_eq hij.ne hang)
        ((hContig i).mpr hi) ((hContig j).mpr hj)
    exact (reverseIntervalPerm_lt_iff_of_not_both hr hnot).mpr (hInv.hpar hij hang)
  · intro i j hij hang
    simp only [Equiv.trans_apply]
    by_cases hcr : crossPt C i j = vStar
    · have hi_in := (hContig i).mp (hcr ▸ crossPt_mem_left C hang.ne)
      have hj_in := (hContig j).mp (hcr ▸ crossPt_mem_right C hang.ne)
      rw [reverseIntervalPerm_lt_iff_of_both hr hi_in hj_in]
      have hij_perm := (hInv.hcross hij hang).mpr (hcr.symm ▸ (Finset.mem_sdiff.mp hvStar_mem).2)
      simp only [hcr, Finset.mem_insert_self, not_true_eq_false, iff_false]
      exact not_lt_of_gt hij_perm
    · have hnot : ¬ ((l ≤ (perm i).val ∧ (perm i).val ≤ r) ∧
          (l ≤ (perm j).val ∧ (perm j).val ≤ r)) := fun ⟨hi, hj⟩ ↦
        hcr (crossPt_eq_of_mem C hang.ne ((hContig i).mpr hi) ((hContig j).mpr hj)).symm
      rw [reverseIntervalPerm_lt_iff_of_not_both hr hnot, hInv.hcross hij hang]
      simp [Finset.mem_insert, hcr]

private lemma trans_stepPermAux_shift {n k : ℕ} (perm : Equiv.Perm (Fin n))
    (leftIdx rightIdx : Fin k → ℕ) (rightIdx_lt : ∀ t : Fin k, rightIdx t < n)
    (leftIdx' rightIdx' : Fin (k + 1) → ℕ) (rightIdx_lt' : ∀ t : Fin (k + 1), rightIdx' t < n)
    (hl : ∀ t : Fin k, leftIdx' t.succ = leftIdx t)
    (hr : ∀ t : Fin k, rightIdx' t.succ = rightIdx t) :
    ∀ j ≤ k, perm.trans (stepPermAux leftIdx' rightIdx' rightIdx_lt' (j + 1)) =
      (perm.trans (reverseIntervalPerm (leftIdx' 0) (rightIdx' 0) (rightIdx_lt' 0))).trans
        (stepPermAux leftIdx rightIdx rightIdx_lt j) := by
  intro j; induction j with
  | zero =>
    intro _; rw [stepPermAux_succ_of_lt _ _ _ (Nat.zero_lt_succ k)]
    change perm.trans ((1 : Equiv.Perm (Fin n)).trans _) =
      (perm.trans _).trans (1 : Equiv.Perm (Fin n))
    ext x; simp
  | succ j ih =>
    intro hj; have hjk : j < k := by omega
    rw [stepPermAux_succ_of_lt _ _ _ (Nat.succ_lt_succ hjk),
      stepPermAux_succ_of_lt _ _ _ hjk, ← Equiv.trans_assoc, ih hjk.le, Equiv.trans_assoc]
    congr 1; congr 1; ext x
    have h1 : (⟨j + 1, Nat.succ_lt_succ hjk⟩ : Fin (k + 1)) = (⟨j, hjk⟩ : Fin k).succ := rfl
    simp only [h1, hl, hr]

private lemma sweep_induction {n : ℕ} {C : AntipodalCrosscut n}
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j) :
    ∀ (k : ℕ) (D : Finset ℂ) (perm : Equiv.Perm (Fin n)),
      SweepInv C D perm → (Vaff C \ D).card = k →
      ∃ (leftIdx rightIdx : Fin k → ℕ) (rightIdx_lt : ∀ t : Fin k, rightIdx t < n)
        (_ : ∀ t : Fin k, leftIdx t < rightIdx t) (evtVert : Fin k → ℂ),
        (∀ t : Fin k, evtVert t ∈ Vaff C \ D) ∧ Function.Injective evtVert ∧
        (∀ (t : Fin k) (i : Fin n), evtVert t ∈ arcInt C i ↔
          leftIdx t ≤ ((perm.trans (stepPermAux leftIdx rightIdx rightIdx_lt t.val)) i).val ∧
          ((perm.trans (stepPermAux leftIdx rightIdx rightIdx_lt t.val)) i).val ≤ rightIdx t) ∧
        (∀ (t₁ t₂ : Fin k) (i : Fin n), t₁ < t₂ → evtVert t₁ ∈ arcInt C i →
          evtVert t₂ ∈ arcInt C i → paramOf C i (evtVert t₁) < paramOf C i (evtVert t₂)) := by
  intro k; induction k with
  | zero =>
    intro _ _ _ _
    exact ⟨Fin.elim0, Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, Fin.elim0,
      fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | succ k ih =>
    intro D perm hInv hcard
    have hne : D ≠ Vaff C := fun h ↦ by
      rw [h, Finset.sdiff_self, Finset.card_empty] at hcard; omega
    obtain ⟨v₀, l₀, r₀, hr₀, hv₀_mem, hlt₀, hContig₀, hInv'⟩ := sweep_step hsort hInv hne
    have hcard' : (Vaff C \ insert v₀ D).card = k := by
      have h1 : Vaff C \ insert v₀ D = (Vaff C \ D).erase v₀ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      rw [h1, Finset.card_erase_of_mem hv₀_mem, hcard]; rfl
    obtain ⟨leftIdx, rightIdx, rightIdx_lt, lt_idx, evtVert, hevt_mem, hevt_inj, hevt_iff,
      hevt_param⟩ :=
      ih (insert v₀ D) (perm.trans (reverseIntervalPerm l₀ r₀ hr₀)) hInv' hcard'
    let leftIdx' : Fin (k + 1) → ℕ := Fin.cons l₀ leftIdx
    let rightIdx' : Fin (k + 1) → ℕ := Fin.cons r₀ rightIdx
    have rightIdx_lt' : ∀ t : Fin (k + 1), rightIdx' t < n := Fin.cases hr₀ rightIdx_lt
    let evtVert' : Fin (k + 1) → ℂ := Fin.cons v₀ evtVert
    have hsub_sd : Vaff C \ insert v₀ D ⊆ Vaff C \ D :=
      Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
    refine ⟨leftIdx', rightIdx', rightIdx_lt', Fin.cases hlt₀ lt_idx, evtVert',
      Fin.cases hv₀_mem (fun t ↦ hsub_sd (hevt_mem t)), ?_, ?_, ?_⟩
    · intro t₁ t₂
      refine Fin.cases ?_ (fun s₁ ↦ ?_) t₁ <;> refine Fin.cases ?_ (fun s₂ ↦ ?_) t₂
      · exact fun _ ↦ rfl
      · intro h'; change v₀ = evtVert s₂ at h'
        exact False.elim ((Finset.mem_sdiff.mp (h' ▸ hevt_mem s₂)).2 (Finset.mem_insert_self _ _))
      · intro h'; change evtVert s₁ = v₀ at h'
        exact False.elim ((Finset.mem_sdiff.mp (h' ▸ hevt_mem s₁)).2 (Finset.mem_insert_self _ _))
      · exact fun h' ↦ congrArg Fin.succ (hevt_inj h')
    · intro t i; refine Fin.cases ?_ (fun s ↦ ?_) t
      · have h0 : stepPermAux leftIdx' rightIdx' rightIdx_lt' 0 = 1 := rfl
        simpa [leftIdx', rightIdx', evtVert', h0] using hContig₀ i
      · have htr := trans_stepPermAux_shift perm leftIdx rightIdx rightIdx_lt
          leftIdx' rightIdx' rightIdx_lt' (fun _ ↦ rfl) (fun _ ↦ rfl) s.val s.isLt.le
        simpa [leftIdx', rightIdx', evtVert', htr] using hevt_iff s i
    · intro t₁ t₂ i
      refine Fin.cases ?_ (fun s₁ ↦ ?_) t₁ <;> refine Fin.cases ?_ (fun s₂ ↦ ?_) t₂
      · exact fun hlt _ _ ↦ False.elim (lt_irrefl _ hlt)
      · intro _ h₁ h₂
        exact paramOf_lt_of_mem_D_notMem_D hInv' (Finset.mem_insert_self v₀ D) (hevt_mem s₂) h₁ h₂
      · exact fun hlt _ _ ↦ False.elim (Fin.not_lt_zero _ hlt)
      · exact fun hlt h₁ h₂ ↦ hevt_param s₁ s₂ i (Fin.succ_lt_succ_iff.mp hlt) h₁ h₂

end InductiveSweep

/-! ### 4. Assembly of `WiringDiagram` and Combinatorial Isomorphism -/

section Assembly

/-- An ordered wiring-diagram sweep witness for an antipodal crosscut system
`C : AntipodalCrosscut n`, recording the wire-sorting equivalence `eSort`, the bijection from
crossing events to affine vertices, monotone boundary angles, exact incidence correspondence, and
strict arc-parameter monotonicity along each crosscut. -/
structure AntipodalCrosscut.SweepWitness {n : ℕ} (C : AntipodalCrosscut n) where
  /-- The combinatorial projective wiring diagram. -/
  W : WiringDiagram n
  /-- Wire-sorting bijection `eSort : Fin n ≃ Fin n` (wire `k` of `W` is `C.arc (eSort k)`). -/
  eSort : Fin n ≃ Fin n
  /-- Affine vertex corresponding to crossing event `t`. -/
  evtVert : Fin W.numEvents → ℂ
  /-- Every event vertex is an affine vertex of `C`. -/
  evtVert_mem : ∀ t, evtVert t ∈ C.affineVertices
  /-- Distinct events map to distinct affine vertices. -/
  evtVert_inj : Function.Injective evtVert
  /-- Every affine vertex of `C` is realized by some event. -/
  evtVert_surj : ∀ z ∈ C.affineVertices, ∃ t, evtVert t = z
  /-- Angles are monotonically nondecreasing in wire index `k`. -/
  angle_mono : Monotone (fun k ↦ C.angle (eSort k))
  /-- Equal slopes correspond to equal angles. -/
  slope_eq_iff : ∀ i j : Fin n, W.slope i = W.slope j ↔ C.angle (eSort i) = C.angle (eSort j)
  /-- Wire `k` participates in event `t` iff `evtVert t` lies on the interior of
  `C.arc (eSort k)`. -/
  inEvent_iff : ∀ (t : Fin W.numEvents) (k : Fin n),
    W.inEvent t k ↔ evtVert t ∈ C.arc (eSort k) '' Ioo (0 : I) 1
  /-- Events along each wire `k` occur in strictly increasing arc-parameter order. -/
  param_lt_of_lt : ∀ (k : Fin n) {t₁ t₂ : Fin W.numEvents}, t₁ < t₂ →
    W.inEvent t₁ k → W.inEvent t₂ k →
    ∀ {s₁ s₂ : I}, C.arc (eSort k) s₁ = evtVert t₁ → C.arc (eSort k) s₂ = evtVert t₂ → s₁ < s₂

private lemma filter_angle_card_lt {n : ℕ} (C : AntipodalCrosscut n) {i j : Fin n}
    (hlt : C.angle i < C.angle j) :
    (Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle i).card <
      (Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle j).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.trans hlt
  · have hi : i ∈ Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle i := by
      rw [heq]; simp [hlt]
    exact lt_irrefl _ (Finset.mem_filter.mp hi).2

private lemma exists_wiringDiagram_sorted {n : ℕ} (C : AntipodalCrosscut n)
    (hsort : ∀ i j : Fin n, i < j ↔ wireLt C i j) :
    ∃ (W : WiringDiagram n) (eV : C.VertexIndex ≃ W.VertexIndex) (evtVert : Fin W.numEvents → ℂ),
      (∀ t, evtVert t ∈ C.affineVertices) ∧ Function.Injective evtVert ∧
      (∀ z ∈ C.affineVertices, ∃ t, evtVert t = z) ∧
      Monotone C.angle ∧
      (∀ i j : Fin n, W.slope i = W.slope j ↔ C.angle i = C.angle j) ∧
      (∀ (t : Fin W.numEvents) (k : Fin n), W.inEvent t k ↔ evtVert t ∈ C.arc k '' Ioo (0 : I) 1) ∧
      (∀ (k : Fin n) {t₁ t₂ : Fin W.numEvents}, t₁ < t₂ → W.inEvent t₁ k → W.inEvent t₂ k →
        ∀ {s₁ s₂ : I}, C.arc k s₁ = evtVert t₁ → C.arc k s₂ = evtVert t₂ → s₁ < s₂) ∧
      (∀ (v : C.VertexIndex) (a : Fin (n + 1)),
        C.MemVertex v a ↔ (W.vertexEquiv (eV v)).val ∈ (W.lineEquiv a).val) := by
  classical
  obtain ⟨leftIdx, rightIdx, rightIdx_lt, lt_idx, evtVert, hevt_mem, hevt_inj, hevt_iff,
    hevt_param⟩ :=
    sweep_induction hsort (Vaff C).card ∅ 1 (sweepInv_empty C) (by simp)
  have hevt_mem' : ∀ t, evtVert t ∈ Vaff C := fun t ↦ by simpa using hevt_mem t
  have hevt_iff' : ∀ (t : Fin (Vaff C).card) (i : Fin n), evtVert t ∈ arcInt C i ↔
      leftIdx t ≤ ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ∧
      ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ≤ rightIdx t :=
    fun t i ↦ by simpa using hevt_iff t i
  let slope : Fin n → ℤ :=
    fun i ↦ -((Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle i).card : ℤ)
  have hangle_mono : Monotone C.angle := fun i j hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      ((hsort i j).mp hlt).elim le_of_lt (fun h ↦ h.1.le)
  have hslope_anti : Antitone slope := fun i j hij ↦
    Int.neg_le_neg (Int.ofNat_le.mpr (Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk (hangle_mono hij)))
  have hslope_eq_iff : ∀ i j : Fin n, slope i = slope j ↔ C.angle i = C.angle j := fun i j ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp only [slope, h]⟩
    have hc : (Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle i).card =
        (Finset.univ.filter fun k : Fin n ↦ C.angle k < C.angle j).card := by
      dsimp only [slope] at h; omega
    rcases lt_trichotomy (C.angle i) (C.angle j) with hlt | heq | hgt
    · exact False.elim ((filter_angle_card_lt C hlt).ne hc)
    · exact heq
    · exact False.elim ((filter_angle_card_lt C hgt).ne hc.symm)
  let evtFun : Fin (Vaff C).card → ↥(Vaff C) := fun t ↦ ⟨evtVert t, hevt_mem' t⟩
  have hevt_bij : Function.Bijective evtFun :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hevt_inj (congrArg Subtype.val h), by simp⟩
  let eAff : ↥C.affineVertices ≃ Fin (Vaff C).card :=
    (Equiv.subtypeEquivRight fun z ↦ (mem_Vaff_iff C).symm).trans
      (Equiv.ofBijective evtFun hevt_bij).symm
  have hevt_eAff : ∀ z : ↥C.affineVertices, evtVert (eAff z) = z.val := fun z ↦
    congrArg Subtype.val ((Equiv.ofBijective evtFun hevt_bij).apply_symm_apply
      ⟨z.val, (mem_Vaff_iff C).mpr z.property⟩)
  let W : WiringDiagram n :=
    { two_le := C.two_le, slope := slope, slope_antitone := hslope_anti,
      numEvents := (Vaff C).card, pos_numEvents := Finset.Nonempty.card_pos (Vaff_nonempty C),
      leftIdx := leftIdx, rightIdx := rightIdx, lt_idx := lt_idx, rightIdx_lt := rightIdx_lt,
      parallel_disjoint := fun t i j hsl hi hj ↦ by
        by_contra hne
        exact disjoint_left.mp (C.disjoint_of_angle_eq hne ((hslope_eq_iff i j).mp hsl))
          ((hevt_iff' t i).mpr hi) ((hevt_iff' t j).mpr hj)
      existsUnique_crossing := fun i j hsl ↦ by
        have hang : C.angle i ≠ C.angle j := fun h ↦ hsl ((hslope_eq_iff i j).mpr h)
        let z₀ : ↥C.affineVertices := ⟨crossPt C i j, crossPt_mem_affineVertices C hang⟩
        refine ⟨eAff z₀,
          ⟨(hevt_iff' (eAff z₀) i).mp (hevt_eAff z₀ ▸ crossPt_mem_left C hang),
           (hevt_iff' (eAff z₀) j).mp (hevt_eAff z₀ ▸ crossPt_mem_right C hang)⟩,
          fun t ⟨hi, hj⟩ ↦ hevt_inj <| (hevt_eAff z₀).symm ▸
            crossPt_eq_of_mem C hang ((hevt_iff' t i).mpr hi) ((hevt_iff' t j).mpr hj)⟩ }
  let eSlopeFun : ↥(Set.range C.angle) → ↥(Set.range W.slope) :=
    fun θ ↦ ⟨W.slope θ.property.choose, θ.property.choose, rfl⟩
  have heSlope_apply : ∀ (θ : ↥(Set.range C.angle)) (i : Fin n),
      C.angle i = θ.val → (eSlopeFun θ).val = W.slope i :=
    fun θ i hi ↦ (hslope_eq_iff θ.property.choose i).mpr (θ.property.choose_spec.trans hi.symm)
  let eSlope : ↥(Set.range C.angle) ≃ ↥(Set.range W.slope) :=
    Equiv.ofBijective eSlopeFun
      ⟨fun θ₁ θ₂ h ↦ Subtype.ext <| by
          rw [← θ₁.property.choose_spec, ← θ₂.property.choose_spec,
            (hslope_eq_iff _ _).mp (congrArg Subtype.val h)],
       fun s ↦ let ⟨i, hi⟩ := s.property
         ⟨⟨C.angle i, i, rfl⟩, Subtype.ext ((heSlope_apply ⟨C.angle i, i, rfl⟩ i rfl).trans hi)⟩⟩
  let eV : C.VertexIndex ≃ W.VertexIndex := eAff.sumCongr eSlope
  refine ⟨W, eV, evtVert, fun t ↦ (mem_Vaff_iff C).mp (hevt_mem' t), hevt_inj,
    fun z hz ↦ ⟨eAff ⟨z, hz⟩, hevt_eAff ⟨z, hz⟩⟩, hangle_mono, hslope_eq_iff,
    fun t k ↦ (hevt_iff' t k).symm, fun k t₁ t₂ hlt h₁ h₂ s₁ s₂ hs₁ hs₂ ↦ ?_, fun v a ↦ ?_⟩
  · have hm₁ : evtVert t₁ ∈ arcInt C k := (hevt_iff' t₁ k).mpr h₁
    have hm₂ : evtVert t₂ ∈ arcInt C k := (hevt_iff' t₂ k).mpr h₂
    have hp₁ : paramOf C k (evtVert t₁) = s₁ :=
      C.arc_injective k ((arc_paramOf C hm₁).trans hs₁.symm)
    have hp₂ : paramOf C k (evtVert t₂) = s₂ :=
      C.arc_injective k ((arc_paramOf C hm₂).trans hs₂.symm)
    rw [← hp₁, ← hp₂]
    exact hevt_param t₁ t₂ k hlt hm₁ hm₂
  · rw [W.mem_vertexEquiv_iff]
    rcases v with z | θ
    · rw [show eV (.inl z) = .inl (eAff z) from rfl]
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · simp only [AntipodalCrosscut.not_memVertex_inl_last, false_iff, not_exists, not_and]
        exact fun j hj _ ↦ (Fin.castSucc_lt_last j).ne hj.symm
      · rw [AntipodalCrosscut.memVertex_inl_castSucc]
        exact ⟨fun hz ↦ ⟨i, rfl, (hevt_iff' (eAff z) i).mp (hevt_eAff z ▸ hz)⟩,
          fun ⟨j, hj, hev⟩ ↦ Fin.castSucc_injective n hj ▸
            hevt_eAff z ▸ (hevt_iff' (eAff z) j).mpr hev⟩
    · rw [show eV (.inr θ) = .inr (eSlope θ) from rfl]
      refine Fin.lastCases (by simp) (fun i ↦ ?_) a
      rw [AntipodalCrosscut.memVertex_inr_castSucc]
      refine ⟨fun hi ↦ Or.inr ⟨i, rfl, (heSlope_apply θ i hi).symm⟩, ?_⟩
      rintro (hlast | ⟨j, hj, hsl⟩)
      · exact False.elim ((Fin.castSucc_lt_last i).ne hlast)
      · rw [Fin.castSucc_injective n hj]
        exact ((hslope_eq_iff j θ.property.choose).mp hsl).trans θ.property.choose_spec

/-- Every planar antipodal crosscut system `C : AntipodalCrosscut n` admits an ordered
wiring-diagram sweep witness `C.SweepWitness`. -/
theorem AntipodalCrosscut.exists_sweepWitness {n : ℕ} (C : AntipodalCrosscut n) :
    Nonempty (C.SweepWitness) := by
  obtain ⟨eSort, hsort⟩ := exists_sortEquiv C
  let C' : AntipodalCrosscut n := reindex C eSort
  obtain ⟨W, _, evtVert, hmem, hinj, hsurj, hmono, hsl, hinev, hparam, -⟩ :=
    exists_wiringDiagram_sorted C' hsort
  have hAff_eq : C.affineVertices = C'.affineVertices := by
    ext z; simp only [AntipodalCrosscut.mem_affineVertices_iff]
    exact ⟨fun ⟨i, j, hij, hzi, hzj⟩ ↦ ⟨eSort.symm i, eSort.symm j, eSort.symm.injective.ne hij,
        by change z ∈ C.arc (eSort (eSort.symm i)) '' Ioo (0 : I) 1
           rw [eSort.apply_symm_apply]; exact hzi,
        by change z ∈ C.arc (eSort (eSort.symm j)) '' Ioo (0 : I) 1
           rw [eSort.apply_symm_apply]; exact hzj⟩,
      fun ⟨i, j, hij, hzi, hzj⟩ ↦ ⟨eSort i, eSort j, eSort.injective.ne hij, hzi, hzj⟩⟩
  exact ⟨{
    W := W
    eSort := eSort
    evtVert := evtVert
    evtVert_mem := fun t ↦ hAff_eq.symm ▸ hmem t
    evtVert_inj := hinj
    evtVert_surj := fun z hz ↦ hsurj z (hAff_eq ▸ hz)
    angle_mono := hmono
    slope_eq_iff := hsl
    inEvent_iff := hinev
    param_lt_of_lt := hparam
  }⟩

/-- Every planar antipodal crosscut system `C : AntipodalCrosscut n` admits an
incidence-isomorphic projective wiring diagram `W : WiringDiagram n`. -/
theorem AntipodalCrosscut.exists_wiringDiagram {n : ℕ} (C : AntipodalCrosscut n) :
    ∃ (W : WiringDiagram n) (eL : Fin (n + 1) ≃ Fin (n + 1)) (eV : C.VertexIndex ≃ W.VertexIndex),
      ∀ (v : C.VertexIndex) (a : Fin (n + 1)),
        C.MemVertex v a ↔ (W.vertexEquiv (eV v)).val ∈ (W.lineEquiv (eL a)).val := by
  obtain ⟨eSort, hsort⟩ := exists_sortEquiv C
  let C' : AntipodalCrosscut n := reindex C eSort
  obtain ⟨W, eV', -, -, -, -, -, -, -, -, hinc'⟩ := exists_wiringDiagram_sorted C' hsort
  have harc_symm : ∀ i : Fin n,
      C'.arc (eSort.symm i) '' Ioo (0 : I) 1 = C.arc i '' Ioo (0 : I) 1 := fun i ↦ by
    change C.arc (eSort (eSort.symm i)) '' Ioo (0 : I) 1 = C.arc i '' Ioo (0 : I) 1
    rw [eSort.apply_symm_apply]
  have hAff_eq : C.affineVertices = C'.affineVertices := by
    ext z; simp only [AntipodalCrosscut.mem_affineVertices_iff]
    exact ⟨fun ⟨i, j, hij, hzi, hzj⟩ ↦ ⟨eSort.symm i, eSort.symm j, eSort.symm.injective.ne hij,
        (harc_symm i).symm ▸ hzi, (harc_symm j).symm ▸ hzj⟩,
      fun ⟨i, j, hij, hzi, hzj⟩ ↦ ⟨eSort i, eSort j, eSort.injective.ne hij, hzi, hzj⟩⟩
  have hRange_eq : Set.range C.angle = Set.range C'.angle := by
    ext θ; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eSort.symm i, by change C.angle (eSort (eSort.symm i)) = θ; simp [hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨eSort i, hi⟩⟩
  let eV0 : C.VertexIndex ≃ C'.VertexIndex :=
    (Set.equivOfEq hAff_eq).sumCongr (Set.equivOfEq hRange_eq)
  let eLFun : Fin (n + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) (fun i ↦ (eSort.symm i).castSucc)
  let eLInv : Fin (n + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) (fun i ↦ (eSort i).castSucc)
  let eL : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := eLFun, invFun := eLInv,
      left_inv := Fin.lastCases (by simp [eLFun, eLInv]) (fun i ↦ by simp [eLFun, eLInv]),
      right_inv := Fin.lastCases (by simp [eLFun, eLInv]) (fun i ↦ by simp [eLFun, eLInv]) }
  refine ⟨W, eL, eV0.trans eV', fun v a ↦ ?_⟩
  rw [Equiv.trans_apply, ← hinc' (eV0 v) (eL a)]
  rcases v with z | θ
  · rw [show eV0 (.inl z) = .inl ⟨z.val, hAff_eq ▸ z.property⟩ from rfl]
    refine Fin.lastCases (by simp [eL, eLFun]) (fun i ↦ ?_) a
    rw [show eL i.castSucc = (eSort.symm i).castSucc by simp [eL, eLFun],
      AntipodalCrosscut.memVertex_inl_castSucc,
      AntipodalCrosscut.memVertex_inl_castSucc, harc_symm i]
  · rw [show eV0 (.inr θ) = .inr ⟨θ.val, hRange_eq ▸ θ.property⟩ from rfl]
    refine Fin.lastCases (by simp [eL, eLFun]) (fun i ↦ ?_) a
    rw [show eL i.castSucc = (eSort.symm i).castSucc by simp [eL, eLFun],
      AntipodalCrosscut.memVertex_inr_castSucc,
      AntipodalCrosscut.memVertex_inr_castSucc]
    change C.angle i = θ.val ↔ C.angle (eSort (eSort.symm i)) = θ.val
    rw [eSort.apply_symm_apply]

/-- Every finite non-pencil topological line arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$
with at least two lines is combinatorially isomorphic to the realized arrangement `W.arrangement`
of a projective wiring diagram `W : WiringDiagram n`. -/
theorem exists_wiringDiagram_of_isTopologicalLineArrangement
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} (hfin : 𝒜.Finite)
    (harr : TopologicalSpace.IsTopologicalLineArrangement 𝒜)
    (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    ∃ (n : ℕ) (W : WiringDiagram n), IsCombIso 𝒜 W.arrangement := by
  obtain ⟨n, C, eL₁, eV₁, h₁⟩ :=
    exists_antipodalCrosscut_of_isTopologicalLineArrangement hfin harr hcard hnp
  obtain ⟨W, eL₂, eV₂, h₂⟩ := C.exists_wiringDiagram
  refine ⟨n, W, isCombIso_iff.mpr ⟨(eL₁.symm.trans eL₂).trans W.lineEquiv,
    (eV₁.symm.trans eV₂).trans W.vertexEquiv, fun p L ↦ ?_⟩⟩
  have h1 := h₁ (eV₁.symm p) (eL₁.symm L)
  have h2 := h₂ (eV₁.symm p) (eL₁.symm L)
  simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using h1.symm.trans h2

private theorem exists_wiringDiagram_coordinateTriangleArrangement :
    ∃ (n : ℕ) (W : WiringDiagram n), IsCombIso coordinateTriangleArrangement W.arrangement :=
  exists_wiringDiagram_of_isTopologicalLineArrangement
    finite_coordinateTriangleArrangement
    isTopologicalLineArrangement_coordinateTriangleArrangement
    (by rw [ncard_coordinateTriangleArrangement]; decide)
    not_isPencil_coordinateTriangleArrangement

end Assembly

end PaperLib.LineArrangement

end

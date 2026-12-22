module

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.QuasiArithmeticMean.WeightedMidpoint
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Kitagawa–Aczél Characterization of Weighted Quasi-Arithmetic Means

This module formalizes the Kitagawa–Aczél characterization of weighted quasi-arithmetic means on a
nondegenerate real interval `I ⊆ ℝ`:

1. **Weighted Quasi-Mean Families**: `MeasureTheory.IsWeightedQuasiMeanFamily I F` packages the
   axioms for a positive-weight binary operation family `{F a b}_{a, b > 0}` on `I`: closure in
   `I`, joint continuity on `I ×ˢ I`, strict coordinate monotonicity in each variable on `I`,
   idempotency (`F a b x x = x`), weighted symmetry (`F a b x y = F b a y x`), and grouping
   associativity (`F (a + b) c (F a b x y) z = F a (b + c) x (F b c y z)`).
2. **Representation Theorem**: `MeasureTheory.exists_generator_of_isWeightedQuasiMeanFamily` proves
   that every weighted quasi-arithmetic mean family on a nondegenerate convex set `I ⊆ ℝ` admits a
   continuous, strictly increasing generator `φ : ℝ → ℝ` on `I` satisfying
   `φ (F a b x y) = (a * φ x + b * φ y) / (a + b)` and
   `F a b x y = Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))` for all `a, b > 0` and
   `x, y ∈ I`.
3. **Affine Uniqueness and Converse**: `MeasureTheory.isWeightedQuasiMeanFamily_generator_unique`
   and `MeasureTheory.isWeightedQuasiMeanFamily_generator_iff` establish that two continuous,
   strictly monotone generators represent the same family on `I` if and only if they differ by a
   nondegenerate affine transformation `x ↦ α * φ₁ x + β` (`α ≠ 0`, with `0 < α` for same
   monotonicity and `α < 0` for opposite monotonicity), and
   `MeasureTheory.isWeightedQuasiMeanFamily_of_generator` proves the converse.

## Main declarations

* `MeasureTheory.IsWeightedQuasiMeanFamily`, `MeasureTheory.isWeightedQuasiMeanFamily_def`
* `MeasureTheory.exists_generator_of_isWeightedQuasiMeanFamily`
* `MeasureTheory.isWeightedQuasiMeanFamily_generator_unique`,
  `MeasureTheory.isWeightedQuasiMeanFamily_generator_iff`
* `MeasureTheory.isWeightedQuasiMeanFamily_of_generator`
* `MeasureTheory.weightedPowerMean`, `MeasureTheory.weightedPowerMean_def`,
  `MeasureTheory.weightedPowerMean_isWeightedQuasiMeanFamily_witness`

## References

* Daniel Lazarev, *A Structural Characterization of Entropy Functionals*, arXiv:2608.13917
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

private lemma wqm_weighted_avg_mem_image {I : Set ℝ} (hI : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (a * φ x + b * φ y) / (a + b) ∈ φ '' I := by
  have hab : 0 < a + b := add_pos ha hb
  have hconv : Convex ℝ (φ '' I) := (hI.isPreconnected.image φ hφ_cont).convex
  have havg : (a * φ x + b * φ y) / (a + b) =
      (a / (a + b)) • φ x + (b / (a + b)) • φ y := by
    simp only [smul_eq_mul]
    ring
  rw [havg]
  exact hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (div_pos ha hab).le (div_pos hb hab).le
    (by rw [← add_div, div_self hab.ne'])

/-- A family of binary operations `{F a b}_{a, b > 0}` on `I ⊆ ℝ` satisfies the Kitagawa–Aczél
axioms for a weighted quasi-arithmetic mean if for all `a, b, c > 0`, `F a b` maps `I × I` into
`I`, is continuous on `I ×ˢ I`, is strictly increasing in each variable on `I`, is idempotent
(`F a b x x = x`), satisfies weighted symmetry (`F a b x y = F b a y x`), and satisfies grouping
associativity (`F (a + b) c (F a b x y) z = F a (b + c) x (F b c y z)`). -/
def IsWeightedQuasiMeanFamily (I : Set ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I) ∧
  (∀ a b, 0 < a → 0 < b → ContinuousOn (fun p : ℝ × ℝ ↦ F a b p.1 p.2) (I ×ˢ I)) ∧
  (∀ a b, 0 < a → 0 < b → ∀ z ∈ I,
    StrictMonoOn (fun x ↦ F a b x z) I ∧ StrictMonoOn (fun y ↦ F a b z y) I) ∧
  (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, F a b x x = x) ∧
  (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y = F b a y x) ∧
  (∀ a b c, 0 < a → 0 < b → 0 < c → ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
    F (a + b) c (F a b x y) z = F a (b + c) x (F b c y z))

/-- Definitional expansion of `MeasureTheory.IsWeightedQuasiMeanFamily`. -/
theorem isWeightedQuasiMeanFamily_def (I : Set ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsWeightedQuasiMeanFamily I F ↔
      (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I) ∧
      (∀ a b, 0 < a → 0 < b → ContinuousOn (fun p : ℝ × ℝ ↦ F a b p.1 p.2) (I ×ˢ I)) ∧
      (∀ a b, 0 < a → 0 < b → ∀ z ∈ I,
        StrictMonoOn (fun x ↦ F a b x z) I ∧ StrictMonoOn (fun y ↦ F a b z y) I) ∧
      (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, F a b x x = x) ∧
      (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y = F b a y x) ∧
      (∀ a b c, 0 < a → 0 < b → 0 < c → ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I,
        F (a + b) c (F a b x y) z = F a (b + c) x (F b c y z)) :=
  Iff.rfl

/-- **Converse of the Kitagawa–Aczél characterization**: for any convex set `I ⊆ ℝ` and any
continuous, strictly monotone (or strictly antitone) function `φ : ℝ → ℝ` on `I`, the weighted
quasi-arithmetic mean family `F a b x y = Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))`
satisfies `IsWeightedQuasiMeanFamily I F`. -/
theorem isWeightedQuasiMeanFamily_of_generator
    {I : Set ℝ} (hI : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ I) (hφ_mono : StrictMonoOn φ I ∨ StrictAntiOn φ I) :
    IsWeightedQuasiMeanFamily I
      (fun a b x y ↦ Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))) := by
  let F : ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun a b x y ↦ Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))
  have hφ_inj : Set.InjOn φ I := hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have hinv_cont : ContinuousOn (Real.invOnSet φ I) (φ '' I) :=
    Real.continuousOn_invOnSet hI hφ_cont hφ_mono
  have hF_mem : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I :=
    fun a b ha hb x hx y hy ↦
      Real.invOnSet_mem_of_mem_image (wqm_weighted_avg_mem_image hI hφ_cont ha hb hx hy)
  have hφF : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ (F a b x y) = (a * φ x + b * φ y) / (a + b) :=
    fun a b ha hb x hx y hy ↦
      Real.apply_invOnSet_of_mem_image (wqm_weighted_avg_mem_image hI hφ_cont ha hb hx hy)
  refine ⟨hF_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ (a * φ p.1 + b * φ p.2) / (a + b)) (I ×ˢ I) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1) (I ×ˢ I) :=
        hφ_cont.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2) (I ×ˢ I) :=
        hφ_cont.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
      exact ((continuousOn_const.mul h1).add (continuousOn_const.mul h2)).div_const (a + b)
    exact hinv_cont.comp hnum (fun p hp ↦ wqm_weighted_avg_mem_image hI hφ_cont ha hb hp.1 hp.2)
  · intro a b ha hb z hz
    have hab : 0 < a + b := add_pos ha hb
    refine ⟨fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩
    · have hm₁ := wqm_weighted_avg_mem_image hI hφ_cont ha hb hx₁ hz
      have hm₂ := wqm_weighted_avg_mem_image hI hφ_cont ha hb hx₂ hz
      rcases hφ_mono with hφ | hφ
      · refine Real.strictMonoOn_invOnSet hφ hm₁ hm₂ ?_
        exact div_lt_div_of_pos_right
          (add_lt_add_left (mul_lt_mul_of_pos_left (hφ hx₁ hx₂ hx) ha) _) hab
      · refine Real.strictAntiOn_invOnSet hφ hm₂ hm₁ ?_
        exact div_lt_div_of_pos_right
          (add_lt_add_left (mul_lt_mul_of_pos_left (hφ hx₁ hx₂ hx) ha) _) hab
    · have hm₁ := wqm_weighted_avg_mem_image hI hφ_cont ha hb hz hy₁
      have hm₂ := wqm_weighted_avg_mem_image hI hφ_cont ha hb hz hy₂
      rcases hφ_mono with hφ | hφ
      · refine Real.strictMonoOn_invOnSet hφ hm₁ hm₂ ?_
        exact div_lt_div_of_pos_right
          (add_lt_add_right (mul_lt_mul_of_pos_left (hφ hy₁ hy₂ hy) hb) _) hab
      · refine Real.strictAntiOn_invOnSet hφ hm₂ hm₁ ?_
        exact div_lt_div_of_pos_right
          (add_lt_add_right (mul_lt_mul_of_pos_left (hφ hy₁ hy₂ hy) hb) _) hab
  · intro a b ha hb x hx
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have havg : (a * φ x + b * φ x) / (a + b) = φ x := by
      rw [div_eq_iff hab]
      ring
    change Real.invOnSet φ I ((a * φ x + b * φ x) / (a + b)) = x
    rw [havg, Real.invOnSet_apply_of_injOn hφ_inj hx]
  · intro a b _ _ x _ y _
    change Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b)) =
      Real.invOnSet φ I ((b * φ y + a * φ x) / (b + a))
    rw [add_comm a b, mul_comm a (φ x), mul_comm b (φ y), add_comm (φ x * a) (φ y * b)]
  · intro a b c ha hb hc x hx y hy z hz
    have hab : 0 < a + b := add_pos ha hb
    have hbc : 0 < b + c := add_pos hb hc
    have habc : 0 < a + b + c := add_pos hab hc
    have h1 : φ (F a b x y) = (a * φ x + b * φ y) / (a + b) := hφF a b ha hb x hx y hy
    have h2 : φ (F b c y z) = (b * φ y + c * φ z) / (b + c) := hφF b c hb hc y hy z hz
    have harg : ((a + b) * φ (F a b x y) + c * φ z) / ((a + b) + c) =
        (a * φ x + (b + c) * φ (F b c y z)) / (a + (b + c)) := by
      rw [h1, h2]
      field_simp [hab.ne', hbc.ne', habc.ne']
      ring
    change Real.invOnSet φ I (((a + b) * φ (F a b x y) + c * φ z) / ((a + b) + c)) =
      Real.invOnSet φ I ((a * φ x + (b + c) * φ (F b c y z)) / (a + (b + c)))
    rw [harg]

section GeneratorUniquenessHelpers

private lemma wqm_weighted_btwn_weights {u v w : ℝ}
    (h_btwn : (u < v ∧ v < w) ∨ (w < v ∧ v < u)) :
    0 < |w - v| ∧ 0 < |v - u| ∧ (|w - v| * u + |v - u| * w) / (|w - v| + |v - u|) = v := by
  have ha : 0 < |w - v| :=
    abs_pos.mpr (sub_ne_zero.mpr (h_btwn.elim (fun h ↦ h.2.ne') (fun h ↦ h.1.ne)))
  have hb : 0 < |v - u| :=
    abs_pos.mpr (sub_ne_zero.mpr (h_btwn.elim (fun h ↦ h.1.ne') (fun h ↦ h.2.ne)))
  refine ⟨ha, hb, ?_⟩
  have hab : |w - v| + |v - u| ≠ 0 := (add_pos ha hb).ne'
  rw [div_eq_iff hab]
  rcases h_btwn with ⟨huv, hvw⟩ | ⟨hwv, hvu⟩
  · rw [abs_of_pos (sub_pos.mpr hvw), abs_of_pos (sub_pos.mpr huv)]
    ring
  · rw [abs_of_neg (sub_neg.mpr hwv), abs_of_neg (sub_neg.mpr hvu)]
    ring

private lemma wqm_affine_of_between {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF_mem : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_inj : Set.InjOn φ₁ I)
    (hφ₁_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ₁ (F a b x y) = (a * φ₁ x + b * φ₁ y) / (a + b))
    (hφ₂_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ₂ (F a b x y) = (a * φ₂ x + b * φ₂ y) / (a + b))
    {u v w : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hw : w ∈ I)
    (h_btwn : (φ₁ u < φ₁ v ∧ φ₁ v < φ₁ w) ∨ (φ₁ w < φ₁ v ∧ φ₁ v < φ₁ u))
    {α β : ℝ} (h_u : φ₂ u = α * φ₁ u + β) (h_w : φ₂ w = α * φ₁ w + β) :
    φ₂ v = α * φ₁ v + β := by
  obtain ⟨ha, hb, havg⟩ := wqm_weighted_btwn_weights h_btwn
  set a : ℝ := |φ₁ w - φ₁ v|
  set b : ℝ := |φ₁ v - φ₁ u|
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hz_eq : F a b u w = v :=
    hφ₁_inj (hF_mem a b ha hb u hu w hw) hv ((hφ₁_rep a b ha hb u hu w hw).trans havg)
  calc φ₂ v = φ₂ (F a b u w) := by rw [hz_eq]
    _ = (a * φ₂ u + b * φ₂ w) / (a + b) := hφ₂_rep a b ha hb u hu w hw
    _ = (a * (α * φ₁ u + β) + b * (α * φ₁ w + β)) / (a + b) := by rw [h_u, h_w]
    _ = α * ((a * φ₁ u + b * φ₁ w) / (a + b)) + β := by
      field_simp [hab]
      ring
    _ = α * φ₁ v + β := by rw [havg]

end GeneratorUniquenessHelpers

/-- **Affine uniqueness of generators**: if `I ⊆ ℝ` is nontrivial, `F` maps `I × I` into `I` for
all positive weights, and `φ₁, φ₂ : ℝ → ℝ` are strictly monotone (or strictly antitone) on `I`
satisfying `φᵢ (F a b x y) = (a * φᵢ x + b * φᵢ y) / (a + b)`, then there exist `α ≠ 0` and
`β : ℝ` such that `φ₂ x = α * φ₁ x + β` for all `x ∈ I`, with `0 < α` when `φ₁, φ₂` have the same
monotonicity direction and `α < 0` when they have opposite monotonicity directions. -/
theorem isWeightedQuasiMeanFamily_generator_unique
    {I : Set ℝ} (hI_nontriv : I.Nontrivial) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF_mem : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I)
    {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_mono : StrictMonoOn φ₁ I ∨ StrictAntiOn φ₁ I)
    (hφ₁_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ₁ (F a b x y) = (a * φ₁ x + b * φ₁ y) / (a + b))
    (hφ₂_mono : StrictMonoOn φ₂ I ∨ StrictAntiOn φ₂ I)
    (hφ₂_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ₂ (F a b x y) = (a * φ₂ x + b * φ₂ y) / (a + b)) :
    ∃ α ≠ 0, ∃ β : ℝ,
      (∀ x ∈ I, φ₂ x = α * φ₁ x + β) ∧
      (((StrictMonoOn φ₁ I ∧ StrictMonoOn φ₂ I) ∨
        (StrictAntiOn φ₁ I ∧ StrictAntiOn φ₂ I)) → 0 < α) ∧
      (((StrictMonoOn φ₁ I ∧ StrictAntiOn φ₂ I) ∨
        (StrictAntiOn φ₁ I ∧ StrictMonoOn φ₂ I)) → α < 0) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hI_nontriv
  obtain ⟨x₀, hx₀, x₁, hx₁, hx₀₁⟩ : ∃ x₀ ∈ I, ∃ x₁ ∈ I, x₀ < x₁ := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨p, hp, q, hq, h⟩
    · exact ⟨q, hq, p, hp, h⟩
  have hφ₁_inj : Set.InjOn φ₁ I := hφ₁_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have h1_ne : φ₁ x₁ - φ₁ x₀ ≠ 0 :=
    sub_ne_zero.mpr (hφ₁_mono.elim (fun h ↦ (h hx₀ hx₁ hx₀₁).ne') (fun h ↦ (h hx₀ hx₁ hx₀₁).ne))
  have h2_ne : φ₂ x₁ - φ₂ x₀ ≠ 0 :=
    sub_ne_zero.mpr (hφ₂_mono.elim (fun h ↦ (h hx₀ hx₁ hx₀₁).ne') (fun h ↦ (h hx₀ hx₁ hx₀₁).ne))
  let α : ℝ := (φ₂ x₁ - φ₂ x₀) / (φ₁ x₁ - φ₁ x₀)
  let β : ℝ := φ₂ x₀ - α * φ₁ x₀
  have hα_ne : α ≠ 0 := div_ne_zero h2_ne h1_ne
  have hx₀_eq : φ₂ x₀ = α * φ₁ x₀ + β := by dsimp [β]; ring
  have hx₁_eq : φ₂ x₁ = α * φ₁ x₁ + β := by
    dsimp [α, β]
    field_simp [h1_ne]
    ring
  refine ⟨α, hα_ne, β, ?_, ?_, ?_⟩
  · intro x hx
    rcases lt_trichotomy x x₀ with hxx₀ | rfl | hx₀x
    · have h_btwn : (φ₁ x < φ₁ x₀ ∧ φ₁ x₀ < φ₁ x₁) ∨ (φ₁ x₁ < φ₁ x₀ ∧ φ₁ x₀ < φ₁ x) :=
        hφ₁_mono.elim (fun h ↦ Or.inl ⟨h hx hx₀ hxx₀, h hx₀ hx₁ hx₀₁⟩)
          (fun h ↦ Or.inr ⟨h hx₀ hx₁ hx₀₁, h hx hx₀ hxx₀⟩)
      obtain ⟨ha, hb, havg⟩ := wqm_weighted_btwn_weights h_btwn
      set a : ℝ := |φ₁ x₁ - φ₁ x₀|
      set b : ℝ := |φ₁ x₀ - φ₁ x|
      have hab : a + b ≠ 0 := (add_pos ha hb).ne'
      have havg' : (a * φ₁ x + b * φ₁ x₁) / (a + b) = φ₁ x₀ := havg
      have hz_eq : F a b x x₁ = x₀ :=
        hφ₁_inj (hF_mem a b ha hb x hx x₁ hx₁) hx₀ ((hφ₁_rep a b ha hb x hx x₁ hx₁).trans havg')
      have h_rel : φ₂ x₀ = (a * φ₂ x + b * φ₂ x₁) / (a + b) := by
        rw [← hz_eq]
        exact hφ₂_rep a b ha hb x hx x₁ hx₁
      have h_mul : a * φ₂ x + b * φ₂ x₁ = φ₂ x₀ * (a + b) := ((eq_div_iff hab).mp h_rel).symm
      have h_comb : φ₁ x₀ * (a + b) = a * φ₁ x + b * φ₁ x₁ := by
        rw [← havg', div_mul_cancel₀ _ hab]
      have h_solve : a * φ₂ x = a * (α * φ₁ x + β) := by
        calc a * φ₂ x = φ₂ x₀ * (a + b) - b * φ₂ x₁ := by linarith
          _ = (α * φ₁ x₀ + β) * (a + b) - b * (α * φ₁ x₁ + β) := by rw [hx₀_eq, hx₁_eq]
          _ = α * (φ₁ x₀ * (a + b) - b * φ₁ x₁) + a * β := by ring
          _ = α * (a * φ₁ x) + a * β := by rw [h_comb]; ring
          _ = a * (α * φ₁ x + β) := by ring
      exact mul_left_cancel₀ ha.ne' h_solve
    · exact hx₀_eq
    · rcases lt_trichotomy x x₁ with hxx₁ | rfl | hx₁x
      · have h_btwn : (φ₁ x₀ < φ₁ x ∧ φ₁ x < φ₁ x₁) ∨ (φ₁ x₁ < φ₁ x ∧ φ₁ x < φ₁ x₀) :=
          hφ₁_mono.elim (fun h ↦ Or.inl ⟨h hx₀ hx hx₀x, h hx hx₁ hxx₁⟩)
            (fun h ↦ Or.inr ⟨h hx hx₁ hxx₁, h hx₀ hx hx₀x⟩)
        exact wqm_affine_of_between hF_mem hφ₁_inj hφ₁_rep hφ₂_rep hx₀ hx hx₁ h_btwn
          hx₀_eq hx₁_eq
      · exact hx₁_eq
      · have h_btwn : (φ₁ x₀ < φ₁ x₁ ∧ φ₁ x₁ < φ₁ x) ∨ (φ₁ x < φ₁ x₁ ∧ φ₁ x₁ < φ₁ x₀) :=
          hφ₁_mono.elim (fun h ↦ Or.inl ⟨h hx₀ hx₁ hx₀₁, h hx₁ hx hx₁x⟩)
            (fun h ↦ Or.inr ⟨h hx₁ hx hx₁x, h hx₀ hx₁ hx₀₁⟩)
        obtain ⟨ha, hb, havg⟩ := wqm_weighted_btwn_weights h_btwn
        set a : ℝ := |φ₁ x - φ₁ x₁|
        set b : ℝ := |φ₁ x₁ - φ₁ x₀|
        have hab : a + b ≠ 0 := (add_pos ha hb).ne'
        have havg' : (a * φ₁ x₀ + b * φ₁ x) / (a + b) = φ₁ x₁ := havg
        have hz_eq : F a b x₀ x = x₁ :=
          hφ₁_inj (hF_mem a b ha hb x₀ hx₀ x hx) hx₁ ((hφ₁_rep a b ha hb x₀ hx₀ x hx).trans havg')
        have h_rel : φ₂ x₁ = (a * φ₂ x₀ + b * φ₂ x) / (a + b) := by
          rw [← hz_eq]
          exact hφ₂_rep a b ha hb x₀ hx₀ x hx
        have h_mul : a * φ₂ x₀ + b * φ₂ x = φ₂ x₁ * (a + b) := ((eq_div_iff hab).mp h_rel).symm
        have h_comb : φ₁ x₁ * (a + b) = a * φ₁ x₀ + b * φ₁ x := by
          rw [← havg', div_mul_cancel₀ _ hab]
        have h_solve : b * φ₂ x = b * (α * φ₁ x + β) := by
          calc b * φ₂ x = φ₂ x₁ * (a + b) - a * φ₂ x₀ := by linarith
            _ = (α * φ₁ x₁ + β) * (a + b) - a * (α * φ₁ x₀ + β) := by rw [hx₀_eq, hx₁_eq]
            _ = α * (φ₁ x₁ * (a + b) - a * φ₁ x₀) + b * β := by ring
            _ = α * (b * φ₁ x) + b * β := by rw [h_comb]; ring
            _ = b * (α * φ₁ x + β) := by ring
        exact mul_left_cancel₀ hb.ne' h_solve
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact div_pos (sub_pos.mpr (h2 hx₀ hx₁ hx₀₁)) (sub_pos.mpr (h1 hx₀ hx₁ hx₀₁))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (h2 hx₀ hx₁ hx₀₁)) (sub_neg.mpr (h1 hx₀ hx₁ hx₀₁))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact div_neg_of_neg_of_pos (sub_neg.mpr (h2 hx₀ hx₁ hx₀₁)) (sub_pos.mpr (h1 hx₀ hx₁ hx₀₁))
    · exact div_neg_of_pos_of_neg (sub_pos.mpr (h2 hx₀ hx₁ hx₀₁)) (sub_neg.mpr (h1 hx₀ hx₁ hx₀₁))

/-- **Characterization of equivalent generators**: on a nondegenerate convex set `I ⊆ ℝ`, a
continuous, strictly monotone (or strictly antitone) function `φ₂ : ℝ → ℝ` represents the same
weighted quasi-arithmetic mean family as `φ₁` if and only if there exist `α ≠ 0` and `β : ℝ` such
that `φ₂ x = α * φ₁ x + β` for all `x ∈ I` (with `0 < α` when both have the same monotonicity
direction and `α < 0` when they have opposite monotonicity directions). -/
theorem isWeightedQuasiMeanFamily_generator_iff
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_nontriv : I.Nontrivial)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {φ₁ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ I) (hφ₁_mono : StrictMonoOn φ₁ I ∨ StrictAntiOn φ₁ I)
    (hφ₁_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      F a b x y = Real.invOnSet φ₁ I ((a * φ₁ x + b * φ₁ y) / (a + b)))
    (φ₂ : ℝ → ℝ) :
    (ContinuousOn φ₂ I ∧ (StrictMonoOn φ₂ I ∨ StrictAntiOn φ₂ I) ∧
        ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
          F a b x y = Real.invOnSet φ₂ I ((a * φ₂ x + b * φ₂ y) / (a + b))) ↔
      ∃ α ≠ 0, ∃ β : ℝ,
        (∀ x ∈ I, φ₂ x = α * φ₁ x + β) ∧
        (((StrictMonoOn φ₁ I ∧ StrictMonoOn φ₂ I) ∨
          (StrictAntiOn φ₁ I ∧ StrictAntiOn φ₂ I)) → 0 < α) ∧
        (((StrictMonoOn φ₁ I ∧ StrictAntiOn φ₂ I) ∨
          (StrictAntiOn φ₁ I ∧ StrictMonoOn φ₂ I)) → α < 0) := by
  have hF_mem : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, F a b x y ∈ I := by
    intro a b ha hb x hx y hy
    rw [hφ₁_rep a b ha hb x hx y hy]
    exact Real.invOnSet_mem_of_mem_image (wqm_weighted_avg_mem_image hI_conv hφ₁_cont ha hb hx hy)
  have hφ₁_fwd : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ₁ (F a b x y) = (a * φ₁ x + b * φ₁ y) / (a + b) := by
    intro a b ha hb x hx y hy
    rw [hφ₁_rep a b ha hb x hx y hy]
    exact Real.apply_invOnSet_of_mem_image (wqm_weighted_avg_mem_image hI_conv hφ₁_cont ha hb hx hy)
  constructor
  · rintro ⟨hφ₂_cont, hφ₂_mono, hφ₂_rep⟩
    have hφ₂_fwd : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
        φ₂ (F a b x y) = (a * φ₂ x + b * φ₂ y) / (a + b) := by
      intro a b ha hb x hx y hy
      rw [hφ₂_rep a b ha hb x hx y hy]
      exact Real.apply_invOnSet_of_mem_image
        (wqm_weighted_avg_mem_image hI_conv hφ₂_cont ha hb hx hy)
    exact isWeightedQuasiMeanFamily_generator_unique hI_nontriv hF_mem hφ₁_mono hφ₁_fwd
      hφ₂_mono hφ₂_fwd
  · rintro ⟨α, hα, β, h_eq, _, _⟩
    have hφ₂_cont : ContinuousOn φ₂ I :=
      ((continuousOn_const.mul hφ₁_cont).add continuousOn_const).congr (fun x hx ↦ h_eq x hx)
    have hφ₂_mono : StrictMonoOn φ₂ I ∨ StrictAntiOn φ₂ I := by
      rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
      · rcases hφ₁_mono with h1 | h1
        · exact Or.inr fun x hx y hy hxy ↦ by
            rw [h_eq x hx, h_eq y hy]
            linarith [mul_lt_mul_of_neg_left (h1 hx hy hxy) hα_neg]
        · exact Or.inl fun x hx y hy hxy ↦ by
            rw [h_eq x hx, h_eq y hy]
            linarith [mul_lt_mul_of_neg_left (h1 hx hy hxy) hα_neg]
      · rcases hφ₁_mono with h1 | h1
        · exact Or.inl fun x hx y hy hxy ↦ by
            rw [h_eq x hx, h_eq y hy]
            linarith [mul_lt_mul_of_pos_left (h1 hx hy hxy) hα_pos]
        · exact Or.inr fun x hx y hy hxy ↦ by
            rw [h_eq x hx, h_eq y hy]
            linarith [mul_lt_mul_of_pos_left (h1 hx hy hxy) hα_pos]
    refine ⟨hφ₂_cont, hφ₂_mono, fun a b ha hb x hx y hy ↦ ?_⟩
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hz_mem : F a b x y ∈ I := hF_mem a b ha hb x hx y hy
    have hφ₂_z : φ₂ (F a b x y) = (a * φ₂ x + b * φ₂ y) / (a + b) := by
      rw [h_eq _ hz_mem, hφ₁_fwd a b ha hb x hx y hy, h_eq x hx, h_eq y hy]
      field_simp [hab]
      ring
    rw [← hφ₂_z, Real.invOnSet_apply_of_injOn
      (hφ₂_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) hz_mem]

section KitagawaAczelProof

/-! ### Step 1: Scale Invariance and Bisymmetry -/

private lemma wqm_scale_nat_succ {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) :
    ∀ n : ℕ, ∀ a b : ℝ, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      F (((n + 1 : ℕ) : ℝ) * a) (((n + 1 : ℕ) : ℝ) * b) x y = F a b x y
  | 0, a, b, _, _, x, _, y, _ => by simp
  | n + 1, a, b, ha, hb, x, hx, y, hy => by
    have ih := wqm_scale_nat_succ hF n a b ha hb x hx y hy
    set k : ℝ := ((n + 1 : ℕ) : ℝ)
    have hk : 0 < k := by positivity
    have hka : 0 < k * a := mul_pos hk ha
    have hkb : 0 < k * b := mul_pos hk hb
    have hab : 0 < a + b := add_pos ha hb
    have hkab : 0 < k * (a + b) := mul_pos hk hab
    have hk1b : 0 < (k + 1) * b := mul_pos (by positivity) hb
    set m : ℝ := F a b x y
    have hm : m ∈ I := hF.1 a b ha hb x hx y hy
    have h1 : F a ((k + 1) * b) x y = F (k * b) (a + b) y m := by
      calc F a ((k + 1) * b) x y
          = F ((k + 1) * b) a y x := hF.2.2.2.2.1 a ((k + 1) * b) ha hk1b x hx y hy
        _ = F (k * b + b) a (F (k * b) b y y) x := by
          rw [hF.2.2.2.1 (k * b) b hkb hb y hy, show (k + 1) * b = k * b + b by ring]
        _ = F (k * b) (b + a) y (F b a y x) :=
          hF.2.2.2.2.2 (k * b) b a hkb hb ha y hy y hy x hx
        _ = F (k * b) (a + b) y m := by
          rw [add_comm b a, hF.2.2.2.2.1 b a hb ha y hy x hx]
    calc F (((n + 1 + 1 : ℕ) : ℝ) * a) (((n + 1 + 1 : ℕ) : ℝ) * b) x y
        = F ((k + 1) * a) ((k + 1) * b) x y := by push_cast [k]; rfl
      _ = F (k * a + a) ((k + 1) * b) (F (k * a) a x x) y := by
        rw [hF.2.2.2.1 (k * a) a hka ha x hx, show (k + 1) * a = k * a + a by ring]
      _ = F (k * a) (a + (k + 1) * b) x (F a ((k + 1) * b) x y) :=
        hF.2.2.2.2.2 (k * a) a ((k + 1) * b) hka ha hk1b x hx x hx y hy
      _ = F (k * a) (k * b + (a + b)) x (F (k * b) (a + b) y m) := by
        rw [h1, show a + (k + 1) * b = k * b + (a + b) by ring]
      _ = F (k * a + k * b) (a + b) (F (k * a) (k * b) x y) m :=
        (hF.2.2.2.2.2 (k * a) (k * b) (a + b) hka hkb hab x hx y hy m hm).symm
      _ = F (k * (a + b)) (a + b) m m := by
        rw [ih, show k * a + k * b = k * (a + b) by ring]
      _ = m := hF.2.2.2.1 (k * (a + b)) (a + b) hkab hab m hm

private lemma wqm_scale_rat_div {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {m n d : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hd : 0 < d) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    F ((m : ℝ) / d) ((n : ℝ) / d) x y = F m n x y := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hd_pos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) / ((d' + 1 : ℕ) : ℝ) := div_pos (by positivity) hd_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) / ((d' + 1 : ℕ) : ℝ) := div_pos (by positivity) hd_pos
  have h := wqm_scale_nat_succ hF d' ((m : ℝ) / ((d' + 1 : ℕ) : ℝ))
    ((n : ℝ) / ((d' + 1 : ℕ) : ℝ)) hm_pos hn_pos x hx y hy
  rw [mul_div_cancel₀ _ hd_pos.ne', mul_div_cancel₀ _ hd_pos.ne'] at h
  simpa only [Nat.cast_succ] using h.symm

private lemma wqm_bisymmetry {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {x y u v : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hu : u ∈ I) (hv : v ∈ I) :
    F 1 1 (F 1 1 x y) (F 1 1 u v) = F 1 1 (F 1 1 x u) (F 1 1 y v) := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have h2 : (0 : ℝ) < 2 := two_pos
  have h_swap : ∀ a b c d : ℝ, a ∈ I → b ∈ I → c ∈ I → d ∈ I →
      F 1 1 (F 1 1 a b) (F 1 1 c d) = F 1 1 (F 1 1 a d) (F 1 1 b c) := by
    intro a b c d ha hb hc hd
    have hab : F 1 1 a b ∈ I := hF.1 1 1 h1 h1 a ha b hb
    have hcd : F 1 1 c d ∈ I := hF.1 1 1 h1 h1 c hc d hd
    have hbc : F 1 1 b c ∈ I := hF.1 1 1 h1 h1 b hb c hc
    have had : F 1 1 a d ∈ I := hF.1 1 1 h1 h1 a ha d hd
    have h22 : F 2 2 (F 1 1 a b) (F 1 1 c d) = F 1 1 (F 1 1 a b) (F 1 1 c d) := by
      simpa using wqm_scale_nat_succ hF 1 1 1 h1 h1 (F 1 1 a b) hab (F 1 1 c d) hcd
    have h22' : F 2 2 (F 1 1 a d) (F 1 1 b c) = F 1 1 (F 1 1 a d) (F 1 1 b c) := by
      simpa using wqm_scale_nat_succ hF 1 1 1 h1 h1 (F 1 1 a d) had (F 1 1 b c) hbc
    calc F 1 1 (F 1 1 a b) (F 1 1 c d)
        = F (1 + 1) 2 (F 1 1 a b) (F 1 1 c d) := by rw [← h22, one_add_one_eq_two]
      _ = F 1 (1 + 2) a (F 1 2 b (F 1 1 c d)) :=
        hF.2.2.2.2.2 1 1 2 h1 h1 h2 a ha b hb (F 1 1 c d) hcd
      _ = F 1 3 a (F (1 + 1) 1 (F 1 1 b c) d) := by
        rw [show (1 : ℝ) + 2 = 3 by norm_num,
          hF.2.2.2.2.2 1 1 1 h1 h1 h1 b hb c hc d hd]
        norm_num
      _ = F 1 3 a (F 1 2 d (F 1 1 b c)) := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num, hF.2.2.2.2.1 2 1 h2 h1 (F 1 1 b c) hbc d hd]
      _ = F (1 + 1) 2 (F 1 1 a d) (F 1 1 b c) := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num]
        exact (hF.2.2.2.2.2 1 1 2 h1 h1 h2 a ha d hd (F 1 1 b c) hbc).symm
      _ = F 1 1 (F 1 1 a d) (F 1 1 b c) := by rw [one_add_one_eq_two, h22']
  calc F 1 1 (F 1 1 x y) (F 1 1 u v)
      = F 1 1 (F 1 1 x y) (F 1 1 v u) := by rw [hF.2.2.2.2.1 1 1 h1 h1 u hu v hv]
    _ = F 1 1 (F 1 1 x u) (F 1 1 y v) := h_swap x y v u hx hy hv hu

/-! ### Step 2: Dyadic and Rational Weight Representation -/

private lemma wqm_rep_dyadic_nat {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {φ : ℝ → ℝ}
    (hφ_mid : ∀ x ∈ I, ∀ y ∈ I, φ (F 1 1 x y) = (φ x + φ y) / 2) :
    ∀ k : ℕ, ∀ j : ℕ, 1 ≤ j → j < 2 ^ (k + 1) → ∀ y ∈ I, ∀ z ∈ I,
      φ (F j ((2 ^ (k + 1) - j : ℕ) : ℝ) y z) =
        ((j : ℝ) * φ y + ((2 ^ (k + 1) - j : ℕ) : ℝ) * φ z) / (2 ^ (k + 1) : ℝ)
  | 0, j, hj1, hj2, y, hy, z, hz => by
    have hj : j = 1 := by omega
    subst hj
    have hsub : ((2 ^ (0 + 1) - 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [Nat.cast_one, hsub, show (2 ^ (0 + 1) : ℝ) = 2 by norm_num, one_mul, one_mul]
    exact hφ_mid y hy z hz
  | k + 1, j, hj1, hj2, y, hy, z, hz => by
    have ih := wqm_rep_dyadic_nat hF hφ_mid k
    set N : ℕ := 2 ^ (k + 1)
    have hN_pos : 0 < N := by positivity
    have hN_val : (N : ℝ) = (2 : ℝ) ^ (k + 1) := by dsimp [N]; norm_cast
    have h2N : 2 ^ (k + 1 + 1) = 2 * N := by rw [pow_succ']
    rw [h2N] at hj2 ⊢
    rcases lt_trichotomy j N with hjN | rfl | hNj
    · have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjN
      have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
      have hFyz : F j ((N - j : ℕ) : ℝ) y z ∈ I :=
        hF.1 j ((N - j : ℕ) : ℝ) hj_pos hNj_pos y hy z hz
      have h_id : F 1 1 (F j ((N - j : ℕ) : ℝ) y z) z = F j ((2 * N - j : ℕ) : ℝ) y z := by
        have h_scale := wqm_scale_nat_succ hF (N - 1) 1 1 one_pos one_pos
          (F j ((N - j : ℕ) : ℝ) y z) hFyz z hz
        have hN_cast : (((N - 1 + 1 : ℕ) : ℝ) * 1) = (N : ℝ) := by
          have : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
          rw [this, mul_one]
        rw [hN_cast] at h_scale
        have hj_add : (N : ℝ) = (j : ℝ) + ((N - j : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_cancel' hjN.le).symm
        have hj_rem : ((N - j : ℕ) : ℝ) + (N : ℝ) = ((2 * N - j : ℕ) : ℝ) := by
          exact_mod_cast (show (N - j) + N = 2 * N - j by omega)
        calc F 1 1 (F j ((N - j : ℕ) : ℝ) y z) z
            = F N N (F j ((N - j : ℕ) : ℝ) y z) z := h_scale.symm
          _ = F ((j : ℝ) + ((N - j : ℕ) : ℝ)) N (F j ((N - j : ℕ) : ℝ) y z) z := by
              rw [← hj_add]
          _ = F j (((N - j : ℕ) : ℝ) + N) y (F ((N - j : ℕ) : ℝ) N z z) :=
              hF.2.2.2.2.2 j ((N - j : ℕ) : ℝ) N hj_pos hNj_pos hN_real y hy z hz z hz
          _ = F j ((2 * N - j : ℕ) : ℝ) y z := by
              rw [hF.2.2.2.1 ((N - j : ℕ) : ℝ) N hNj_pos hN_real z hz, hj_rem]
      rw [← h_id, hφ_mid _ hFyz z hz, ih j hj1 hjN y hy z hz]
      have h_sub1 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hjN.le]
      have h_sub2 : ((2 * N - j : ℕ) : ℝ) = 2 * (N : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h_sub1, h_sub2, hN_val]
      field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity]
      ring
    · have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
      have h_scale := wqm_scale_nat_succ hF (N - 1) 1 1 one_pos one_pos y hy z hz
      have hN_cast : (((N - 1 + 1 : ℕ) : ℝ) * 1) = (N : ℝ) := by
        have : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
        rw [this, mul_one]
      rw [hN_cast] at h_scale
      have h_rem : 2 * N - N = N := by omega
      rw [h_rem, h_scale, hφ_mid y hy z hz, hN_val]
      field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity]
      ring
    · set j' : ℕ := 2 * N - j
      set r' : ℕ := N - j'
      have hj'1 : 1 ≤ j' := by omega
      have hj'N : j' < N := by omega
      have hj'_pos : (0 : ℝ) < (j' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hr'_pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
      have hFz_y : F j' r' z y ∈ I := hF.1 j' r' hj'_pos hr'_pos z hz y hy
      have h_id : F 1 1 (F j' r' z y) y = F j j' y z := by
        have h_scale := wqm_scale_nat_succ hF (N - 1) 1 1 one_pos one_pos
          (F j' r' z y) hFz_y y hy
        have hN_cast : (((N - 1 + 1 : ℕ) : ℝ) * 1) = (N : ℝ) := by
          have : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
          rw [this, mul_one]
        rw [hN_cast] at h_scale
        have hj'_add : (N : ℝ) = (j' : ℝ) + (r' : ℝ) := by
          exact_mod_cast (show N = j' + r' by omega)
        have hj'_rem : (r' : ℝ) + (N : ℝ) = (j : ℝ) := by
          exact_mod_cast (show r' + N = j by omega)
        calc F 1 1 (F j' r' z y) y
            = F N N (F j' r' z y) y := h_scale.symm
          _ = F ((j' : ℝ) + (r' : ℝ)) N (F j' r' z y) y := by rw [← hj'_add]
          _ = F j' ((r' : ℝ) + (N : ℝ)) z (F r' N y y) :=
            hF.2.2.2.2.2 j' r' N hj'_pos hr'_pos hN_real z hz y hy y hy
          _ = F j' j z y := by rw [hF.2.2.2.1 r' N hr'_pos hN_real y hy, hj'_rem]
          _ = F j j' y z := hF.2.2.2.2.1 j' j hj'_pos (by positivity) z hz y hy
      rw [← h_id, hφ_mid _ hFz_y y hy, ih j' hj'1 hj'N z hz y hy]
      have h_sub1 : ((N - j' : ℕ) : ℝ) = (N : ℝ) - (j' : ℝ) := by
        rw [Nat.cast_sub hj'N.le]
      have h_j' : (j' : ℝ) = 2 * (N : ℝ) - (j : ℝ) := by
        dsimp [j']
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [h_sub1, h_j', hN_val]
      field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity]
      ring

private lemma wqm_rep_pos_nat {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {φ : ℝ → ℝ}
    (hφ_mid : ∀ x ∈ I, ∀ y ∈ I, φ (F 1 1 x y) = (φ x + φ y) / 2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    φ (F m n x y) = ((m : ℝ) * φ x + (n : ℝ) * φ y) / ((m : ℝ) + (n : ℝ)) := by
  set k : ℕ := m + n
  have hk_lt : m + n < 2 ^ (k + 1) := by
    have h1 := Nat.lt_pow_self (n := k + 1) one_lt_two
    omega
  set r : ℕ := 2 ^ (k + 1) - (m + n)
  have hr_pos : 0 < r := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_real : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_real : (0 : ℝ) < (r : ℝ) := by positivity
  have hFxy : F m n x y ∈ I := hF.1 m n hm_real hn_real x hx y hy
  have h_eq : F ((m + n : ℕ) : ℝ) r (F m n x y) y = F m ((2 ^ (k + 1) - m : ℕ) : ℝ) x y := by
    have h1 : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := by push_cast; ring
    have h2 : (n : ℝ) + (r : ℝ) = ((2 ^ (k + 1) - m : ℕ) : ℝ) := by
      exact_mod_cast (show n + r = 2 ^ (k + 1) - m by omega)
    calc F ((m + n : ℕ) : ℝ) r (F m n x y) y
        = F ((m : ℝ) + (n : ℝ)) r (F m n x y) y := by rw [h1]
      _ = F m ((n : ℝ) + (r : ℝ)) x (F n r y y) :=
          hF.2.2.2.2.2 m n r hm_real hn_real hr_real x hx y hy y hy
      _ = F m ((2 ^ (k + 1) - m : ℕ) : ℝ) x y := by
          rw [hF.2.2.2.1 n r hn_real hr_real y hy, h2]
  have h_lhs := wqm_rep_dyadic_nat hF hφ_mid k (m + n) (by omega) hk_lt (F m n x y) hFxy y hy
  have h_rhs := wqm_rep_dyadic_nat hF hφ_mid k m hm (by omega) x hx y hy
  have hr_eq : 2 ^ (k + 1) - (m + n) = r := rfl
  rw [hr_eq, h_eq] at h_lhs
  have h_comb := h_lhs.symm.trans h_rhs
  have hpow_ne : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
  have hmn_ne : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hr_cast : (r : ℝ) = (2 ^ (k + 1) : ℝ) - ((m : ℝ) + (n : ℝ)) := by
    dsimp [r]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hm_cast : ((2 ^ (k + 1) - m : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hr_cast, hm_cast] at h_comb
  push_cast at h_comb
  have h_mul := (div_eq_div_iff hpow_ne hpow_ne).mp h_comb
  have h_solve : φ (F m n x y) * ((m : ℝ) + (n : ℝ)) = (m : ℝ) * φ x + (n : ℝ) * φ y := by
    apply mul_right_cancel₀ hpow_ne
    linear_combination h_mul
  exact (eq_div_iff hmn_ne).mpr h_solve

private lemma wqm_rep_pos_rat {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {φ : ℝ → ℝ}
    (hφ_mid : ∀ x ∈ I, ∀ y ∈ I, φ (F 1 1 x y) = (φ x + φ y) / 2)
    {p q : ℚ} (hp : 0 < p) (hq : 0 < q) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    φ (F p q x y) = ((p : ℝ) * φ x + (q : ℝ) * φ y) / ((p : ℝ) + (q : ℝ)) := by
  have hp_num : 0 < p.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hp).ne'
  have hq_num : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hp_den : 0 < p.den := Nat.pos_of_ne_zero p.den_nz
  have hq_den : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  set m : ℕ := p.num.natAbs * q.den
  set n : ℕ := q.num.natAbs * p.den
  set d : ℕ := p.den * q.den
  have hm : 0 < m := Nat.mul_pos hp_num hq_den
  have hn : 0 < n := Nat.mul_pos hq_num hp_den
  have hd : 0 < d := Nat.mul_pos hp_den hq_den
  have hp_eq : (p : ℝ) = (m : ℝ) / d := by
    have hp_real : (p : ℝ) = (p.num : ℝ) / (p.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den p).symm
    have hp_abs : (p.num.natAbs : ℝ) = (p.num : ℝ) := by
      rw [← Int.cast_natCast]
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_pos.mpr hp).le
    have hqd : (q.den : ℝ) ≠ 0 := by positivity
    rw [hp_real]
    push_cast [m, d]
    rw [hp_abs]
    field_simp [hqd]
  have hq_eq : (q : ℝ) = (n : ℝ) / d := by
    have hq_real : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den q).symm
    have hq_abs : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast]
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    have hpd : (p.den : ℝ) ≠ 0 := by positivity
    rw [hq_real]
    push_cast [n, d]
    rw [hq_abs]
    field_simp [hpd]
  rw [hp_eq, hq_eq, wqm_scale_rat_div hF hm hn hd hx hy, wqm_rep_pos_nat hF hφ_mid hm hn hx hy]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hmn_ne : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  field_simp [hd_ne, hmn_ne]

/-! ### Step 4: Weight Monotonicity and Real Weight Extension -/

private lemma wqm_strictAnti_left_weight {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    {a₁ a₂ b : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (hb : 0 < b) :
    F a₂ b x y < F a₁ b x y := by
  set δ : ℝ := a₂ - a₁
  have hδ : 0 < δ := sub_pos.mpr ha₁₂
  have hF1 : F a₁ b x y ∈ I := hF.1 a₁ b ha₁ hb x hx y hy
  have hx_lt : x < F a₁ b x y := by
    calc x = F a₁ b x x := (hF.2.2.2.1 a₁ b ha₁ hb x hx).symm
      _ < F a₁ b x y := (hF.2.2.1 a₁ b ha₁ hb x hx).2 hx hy hxy
  have h_eq : F a₂ b x y = F δ (a₁ + b) x (F a₁ b x y) := by
    calc F a₂ b x y = F (δ + a₁) b (F δ a₁ x x) y := by
          rw [hF.2.2.2.1 δ a₁ hδ ha₁ x hx, show δ + a₁ = a₂ by ring]
      _ = F δ (a₁ + b) x (F a₁ b x y) :=
        hF.2.2.2.2.2 δ a₁ b hδ ha₁ hb x hx x hx y hy
  rw [h_eq]
  calc F δ (a₁ + b) x (F a₁ b x y)
      < F δ (a₁ + b) (F a₁ b x y) (F a₁ b x y) :=
        (hF.2.2.1 δ (a₁ + b) hδ (add_pos ha₁ hb) (F a₁ b x y) hF1).1 hx hF1 hx_lt
    _ = F a₁ b x y := hF.2.2.2.1 δ (a₁ + b) hδ (add_pos ha₁ hb) (F a₁ b x y) hF1

private lemma wqm_strictMono_right_weight {I : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₁₂ : b₁ < b₂) :
    F a b₁ x y < F a b₂ x y := by
  set δ : ℝ := b₂ - b₁
  have hδ : 0 < δ := sub_pos.mpr hb₁₂
  have hF1 : F a b₁ x y ∈ I := hF.1 a b₁ ha hb₁ x hx y hy
  have h_lt_y : F a b₁ x y < y := by
    calc F a b₁ x y < F a b₁ y y := (hF.2.2.1 a b₁ ha hb₁ y hy).1 hx hy hxy
      _ = y := hF.2.2.2.1 a b₁ ha hb₁ y hy
  have h_eq : F a b₂ x y = F δ (b₁ + a) y (F a b₁ x y) := by
    calc F a b₂ x y = F b₂ a y x := hF.2.2.2.2.1 a b₂ ha (hb₁.trans hb₁₂) x hx y hy
      _ = F (δ + b₁) a (F δ b₁ y y) x := by
        rw [hF.2.2.2.1 δ b₁ hδ hb₁ y hy, show δ + b₁ = b₂ by ring]
      _ = F δ (b₁ + a) y (F b₁ a y x) :=
        hF.2.2.2.2.2 δ b₁ a hδ hb₁ ha y hy y hy x hx
      _ = F δ (b₁ + a) y (F a b₁ x y) := by
        rw [hF.2.2.2.2.1 b₁ a hb₁ ha y hy x hx]
  rw [h_eq]
  calc F a b₁ x y
      = F δ (b₁ + a) (F a b₁ x y) (F a b₁ x y) :=
        (hF.2.2.2.1 δ (b₁ + a) hδ (add_pos hb₁ ha) (F a b₁ x y) hF1).symm
    _ < F δ (b₁ + a) y (F a b₁ x y) :=
      (hF.2.2.1 δ (b₁ + a) hδ (add_pos hb₁ ha) (F a b₁ x y) hF1).1 hF1 hy h_lt_y

private lemma wqm_rep_real {I : Set ℝ} (hI : Convex ℝ I) {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : IsWeightedQuasiMeanFamily I F) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ I) (hφ_mono : StrictMonoOn φ I)
    (hφ_mid : ∀ x ∈ I, ∀ y ∈ I, φ (F 1 1 x y) = (φ x + φ y) / 2) :
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ (F a b x y) = (a * φ x + b * φ y) / (a + b) := by
  have h_lt : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I, x < y →
      φ (F a b x y) = (a * φ x + b * φ y) / (a + b) := by
    intro a b ha hb x hx y hy hxy
    let g : ℝ → ℝ := Real.invOnSet φ I
    have hg_cont : ContinuousOn g (φ '' I) :=
      Real.continuousOn_invOnSet hI hφ_cont (Or.inl hφ_mono)
    have hg_mono : StrictMonoOn g (φ '' I) := Real.strictMonoOn_invOnSet hφ_mono
    set w : ℝ := (a * φ x + b * φ y) / (a + b)
    have hw_mem : w ∈ φ '' I := wqm_weighted_avg_mem_image hI hφ_cont ha hb hx hy
    have hFab_mem : F a b x y ∈ I := hF.1 a b ha hb x hx y hy
    have hφxy : φ x < φ y := hφ_mono hx hy hxy
    have hab : 0 < a + b := add_pos ha hb
    have hwx : φ x < w := by
      have : w - φ x = b * (φ y - φ x) / (a + b) := by
        dsimp [w]; field_simp [hab.ne']; ring
      have hpos : 0 < b * (φ y - φ x) / (a + b) := div_pos (mul_pos hb (sub_pos.mpr hφxy)) hab
      linarith
    have hwy : w < φ y := by
      have : φ y - w = a * (φ y - φ x) / (a + b) := by
        dsimp [w]; field_simp [hab.ne']; ring
      have hpos : 0 < a * (φ y - φ x) / (a + b) := div_pos (mul_pos ha (sub_pos.mpr hφxy)) hab
      linarith
    have h_id_w : ∀ p q : ℝ, (p * φ x + q * φ y) - (p + q) * w =
        (p - a) * (φ x - w) + (q - b) * (φ y - w) := by
      intro p q
      have hw_mul : a * φ x + b * φ y = (a + b) * w := by
        dsimp [w]
        field_simp [hab.ne']
      linarith [show (p * φ x + q * φ y) - (p + q) * w - ((p - a) * (φ x - w) + (q - b) * (φ y - w))
        = (a * φ x + b * φ y) - (a + b) * w by ring]
    have h_id_t : ∀ p q t : ℝ, (p * φ x + q * φ y) - (p + q) * t =
        (a + b) * (w - t) + (p - a) * (φ x - t) + (q - b) * (φ y - t) := by
      intro p q t
      have hw_mul : a * φ x + b * φ y = (a + b) * w := by
        dsimp [w]
        field_simp [hab.ne']
      linarith [show (p * φ x + q * φ y) - (p + q) * t -
        ((a + b) * (w - t) + (p - a) * (φ x - t) + (q - b) * (φ y - t))
        = (a * φ x + b * φ y) - (a + b) * w by ring]
    suffices h_eq : F a b x y = g w by
      rw [h_eq]
      exact Real.apply_invOnSet_of_mem_image hw_mem
    rcases lt_trichotomy (F a b x y) (g w) with h1 | h_eq | h2
    · exfalso
      set ε : ℝ := g w - F a b x y
      have hε : 0 < ε := sub_pos.mpr h1
      obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousWithinAt_iff.mp (hg_cont w hw_mem)) ε hε
      set M₁ : ℝ := max 1 (max |φ x - (w - δ)| |φ y - (w - δ)|)
      have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
      have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge1
      have hx_le_M₁ : |φ x - (w - δ)| ≤ M₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hy_le_M₁ : |φ y - (w - δ)| ≤ M₁ :=
        (le_max_right _ _).trans (le_max_right _ _)
      set step : ℝ := (a + b) * δ / (3 * M₁)
      have hstep : 0 < step := by positivity
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (lt_add_of_pos_right a hstep)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hb (sub_lt_self b hstep))
      have hp_pos' : 0 < (p : ℝ) := ha.trans hp1
      have hq_pos' : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hq1
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp_pos'
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq_pos'
      have hp_sub : (p : ℝ) - a < step := sub_lt_iff_lt_add'.mpr hp2
      have hq_sub : b - (q : ℝ) < step := by
        have : b - step < (q : ℝ) := (le_max_right _ _).trans_lt hq1
        linarith
      set w' : ℝ := ((p : ℝ) * φ x + (q : ℝ) * φ y) / ((p : ℝ) + (q : ℝ))
      have hpq_pos : 0 < (p : ℝ) + (q : ℝ) := add_pos hp_pos' hq_pos'
      have hw'_mem : w' ∈ φ '' I := wqm_weighted_avg_mem_image hI hφ_cont hp_pos' hq_pos' hx hy
      have hw'_lt : w' < w := by
        rw [div_lt_iff₀ hpq_pos, mul_comm w]
        have h_term1 : ((p : ℝ) - a) * (φ x - w) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hp1) (sub_neg.mpr hwx)
        have h_term2 : ((q : ℝ) - b) * (φ y - w) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr hq2) (sub_pos.mpr hwy)
        linarith [h_id_w p q]
      have hw'_gt : w - δ < w' := by
        rw [lt_div_iff₀ hpq_pos, mul_comm (w - δ)]
        have habδ : 0 < (a + b) * δ := mul_pos hab hδ
        have hb1 : -((a + b) * δ / 3) < ((p : ℝ) - a) * (φ x - (w - δ)) := by
          have habs : |((p : ℝ) - a) * (φ x - (w - δ))| < (a + b) * δ / 3 := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hp1)]
            calc ((p : ℝ) - a) * |φ x - (w - δ)| ≤ ((p : ℝ) - a) * M₁ :=
                  mul_le_mul_of_nonneg_left hx_le_M₁ (sub_pos.mpr hp1).le
              _ < step * M₁ := mul_lt_mul_of_pos_right hp_sub hM₁_pos
              _ = (a + b) * δ / 3 := by dsimp [step]; field_simp [hM₁_pos.ne']
          linarith [neg_abs_le (((p : ℝ) - a) * (φ x - (w - δ)))]
        have hb2 : -((a + b) * δ / 3) < ((q : ℝ) - b) * (φ y - (w - δ)) := by
          have habs : |((q : ℝ) - b) * (φ y - (w - δ))| < (a + b) * δ / 3 := by
            rw [abs_mul, abs_of_neg (sub_neg.mpr hq2), neg_sub]
            calc (b - (q : ℝ)) * |φ y - (w - δ)| ≤ (b - (q : ℝ)) * M₁ :=
                  mul_le_mul_of_nonneg_left hy_le_M₁ (sub_pos.mpr hq2).le
              _ < step * M₁ := mul_lt_mul_of_pos_right hq_sub hM₁_pos
              _ = (a + b) * δ / 3 := by dsimp [step]; field_simp [hM₁_pos.ne']
          linarith [neg_abs_le (((q : ℝ) - b) * (φ y - (w - δ)))]
        have h_comb := h_id_t p q (w - δ)
        rw [show w - (w - δ) = δ by ring] at h_comb
        linarith
      have h_dist : dist w' w < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw'_lt), neg_sub]
        linarith
      have hg_dist : dist (g w') (g w) < ε := hδ_spec hw'_mem h_dist
      have hg_lt : g w' < g w := hg_mono hw'_mem hw_mem hw'_lt
      have hF_rep : F (p : ℝ) (q : ℝ) x y = g w' := by
        have h1 := wqm_rep_pos_rat hF hφ_mid hp_pos hq_pos hx hy
        change φ (F (p : ℝ) (q : ℝ) x y) = w' at h1
        rw [← h1]
        exact (Real.invOnSet_apply_of_injOn hφ_mono.injOn
          (hF.1 _ _ hp_pos' hq_pos' x hx y hy)).symm
      have hF_cmp1 : F (p : ℝ) (q : ℝ) x y < F (p : ℝ) b x y :=
        wqm_strictMono_right_weight hF hx hy hxy hp_pos' hq_pos' hq2
      have hF_cmp2 : F (p : ℝ) b x y < F a b x y :=
        wqm_strictAnti_left_weight hF hx hy hxy ha hp1 hb
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hg_lt), neg_sub] at hg_dist
      linarith
    · exact h_eq
    · exfalso
      set ε : ℝ := F a b x y - g w
      have hε : 0 < ε := sub_pos.mpr h2
      obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousWithinAt_iff.mp (hg_cont w hw_mem)) ε hε
      set M₂ : ℝ := max 1 (max |φ x - (w + δ)| |φ y - (w + δ)|)
      have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
      have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂_ge1
      have hx_le_M₂ : |φ x - (w + δ)| ≤ M₂ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hy_le_M₂ : |φ y - (w + δ)| ≤ M₂ :=
        (le_max_right _ _).trans (le_max_right _ _)
      set step : ℝ := (a + b) * δ / (3 * M₂)
      have hstep : 0 < step := by positivity
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (max_lt ha (sub_lt_self a hstep))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right b hstep)
      have hp_pos' : 0 < (p : ℝ) := (le_max_left _ _).trans_lt hp1
      have hq_pos' : 0 < (q : ℝ) := hb.trans hq1
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp_pos'
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq_pos'
      have hp_sub : a - (p : ℝ) < step := by
        have : a - step < (p : ℝ) := (le_max_right _ _).trans_lt hp1
        linarith
      have hq_sub : (q : ℝ) - b < step := sub_lt_iff_lt_add'.mpr hq2
      set w' : ℝ := ((p : ℝ) * φ x + (q : ℝ) * φ y) / ((p : ℝ) + (q : ℝ))
      have hpq_pos : 0 < (p : ℝ) + (q : ℝ) := add_pos hp_pos' hq_pos'
      have hw'_mem : w' ∈ φ '' I := wqm_weighted_avg_mem_image hI hφ_cont hp_pos' hq_pos' hx hy
      have hw'_gt : w < w' := by
        rw [lt_div_iff₀ hpq_pos, mul_comm w]
        have h_term1 : 0 < ((p : ℝ) - a) * (φ x - w) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hp2) (sub_neg.mpr hwx)
        have h_term2 : 0 < ((q : ℝ) - b) * (φ y - w) :=
          mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hwy)
        linarith [h_id_w p q]
      have hw'_lt : w' < w + δ := by
        rw [div_lt_iff₀ hpq_pos, mul_comm (w + δ)]
        have habδ : 0 < (a + b) * δ := mul_pos hab hδ
        have hb1 : ((p : ℝ) - a) * (φ x - (w + δ)) < (a + b) * δ / 3 := by
          have habs : |((p : ℝ) - a) * (φ x - (w + δ))| < (a + b) * δ / 3 := by
            rw [abs_mul, abs_of_neg (sub_neg.mpr hp2), neg_sub]
            calc (a - (p : ℝ)) * |φ x - (w + δ)| ≤ (a - (p : ℝ)) * M₂ :=
                  mul_le_mul_of_nonneg_left hx_le_M₂ (sub_pos.mpr hp2).le
              _ < step * M₂ := mul_lt_mul_of_pos_right hp_sub hM₂_pos
              _ = (a + b) * δ / 3 := by dsimp [step]; field_simp [hM₂_pos.ne']
          linarith [le_abs_self (((p : ℝ) - a) * (φ x - (w + δ)))]
        have hb2 : ((q : ℝ) - b) * (φ y - (w + δ)) < (a + b) * δ / 3 := by
          have habs : |((q : ℝ) - b) * (φ y - (w + δ))| < (a + b) * δ / 3 := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hq1)]
            calc ((q : ℝ) - b) * |φ y - (w + δ)| ≤ ((q : ℝ) - b) * M₂ :=
                  mul_le_mul_of_nonneg_left hy_le_M₂ (sub_pos.mpr hq1).le
              _ < step * M₂ := mul_lt_mul_of_pos_right hq_sub hM₂_pos
              _ = (a + b) * δ / 3 := by dsimp [step]; field_simp [hM₂_pos.ne']
          linarith [le_abs_self (((q : ℝ) - b) * (φ y - (w + δ)))]
        have h_comb := h_id_t p q (w + δ)
        rw [show w - (w + δ) = -δ by ring, mul_neg] at h_comb
        linarith
      have h_dist : dist w' w < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw'_gt)]
        linarith
      have hg_dist : dist (g w') (g w) < ε := hδ_spec hw'_mem h_dist
      have hg_gt : g w < g w' := hg_mono hw_mem hw'_mem hw'_gt
      have hF_rep : F (p : ℝ) (q : ℝ) x y = g w' := by
        have h1 := wqm_rep_pos_rat hF hφ_mid hp_pos hq_pos hx hy
        change φ (F (p : ℝ) (q : ℝ) x y) = w' at h1
        rw [← h1]
        exact (Real.invOnSet_apply_of_injOn hφ_mono.injOn
          (hF.1 _ _ hp_pos' hq_pos' x hx y hy)).symm
      have hF_cmp1 : F a b x y < F a (q : ℝ) x y :=
        wqm_strictMono_right_weight hF hx hy hxy ha hb hq1
      have hF_cmp2 : F a (q : ℝ) x y < F (p : ℝ) (q : ℝ) x y :=
        wqm_strictAnti_left_weight hF hx hy hxy hp_pos' hp2 hq_pos'
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hg_gt)] at hg_dist
      linarith
  intro a b ha hb x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact h_lt a b ha hb x hx y hy hxy
  · rw [hF.2.2.2.1 a b ha hb x hx]
    have hab : (a + b) ≠ 0 := (add_pos ha hb).ne'
    field_simp [hab]
  · rw [hF.2.2.2.2.1 a b ha hb x hx y hy, h_lt b a hb ha y hy x hx hyx]
    ring

end KitagawaAczelProof

/-- **Kitagawa–Aczél Representation Theorem**: for any nondegenerate convex set `I ⊆ ℝ` and any
weighted quasi-arithmetic mean family `F` on `I`, there exists a continuous, strictly increasing
function `φ : ℝ → ℝ` on `I` such that for all `a, b > 0` and `x, y ∈ I`,
`φ (F a b x y) = (a * φ x + b * φ y) / (a + b)` and
`F a b x y = Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))`. -/
theorem exists_generator_of_isWeightedQuasiMeanFamily
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_nontriv : I.Nontrivial)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} (hF : IsWeightedQuasiMeanFamily I F) :
    ∃ φ : ℝ → ℝ,
      ContinuousOn φ I ∧
      StrictMonoOn φ I ∧
      (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
        φ (F a b x y) = (a * φ x + b * φ y) / (a + b)) ∧
      (∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
        F a b x y = Real.invOnSet φ I ((a * φ x + b * φ y) / (a + b))) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hI_nontriv
  obtain ⟨x₀, hx₀, x₁, hx₁, hx01⟩ : ∃ x₀ ∈ I, ∃ x₁ ∈ I, x₀ < x₁ := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨p, hp, q, hq, h⟩
    · exact ⟨q, hq, p, hp, h⟩
  let M : ℝ → ℝ → ℝ := F 1 1
  have h1 : (0 : ℝ) < 1 := one_pos
  have hM_cont : ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2) (I ×ˢ I) := hF.2.1 1 1 h1 h1
  have hM_mono : ∀ z ∈ I, StrictMonoOn (fun x ↦ M x z) I ∧ StrictMonoOn (fun y ↦ M z y) I :=
    hF.2.2.1 1 1 h1 h1
  have hM_idem : ∀ x ∈ I, M x x = x := hF.2.2.2.1 1 1 h1 h1
  have hM_symm : ∀ x ∈ I, ∀ y ∈ I, M x y = M y x := hF.2.2.2.2.1 1 1 h1 h1
  have hM_bisymm : ∀ x ∈ I, ∀ y ∈ I, ∀ u ∈ I, ∀ v ∈ I,
      M (M x y) (M u v) = M (M x u) (M y v) :=
    fun x hx y hy u hu v hv ↦ wqm_bisymmetry hF hx hy hu hv
  let φ : ℝ → ℝ := wqmGlobalMidGen M x₀ x₁
  have hφ_cont : ContinuousOn φ I :=
    wqmGlobalMidGen_continuousOn hI_conv hM_cont hM_mono hM_idem hM_symm hM_bisymm hx₀ hx₁ hx01
  have hφ_mono : StrictMonoOn φ I :=
    wqmGlobalMidGen_strictMonoOn hI_conv hM_cont hM_mono hM_idem hM_symm hM_bisymm hx₀ hx₁ hx01
  have hφ_mid : ∀ x ∈ I, ∀ y ∈ I, φ (M x y) = (φ x + φ y) / 2 :=
    fun x hx y hy ↦
      wqmGlobalMidGen_mid hI_conv hM_cont hM_mono hM_idem hM_symm hM_bisymm hx₀ hx₁ hx01 hx hy
  have hφ_rep : ∀ a b, 0 < a → 0 < b → ∀ x ∈ I, ∀ y ∈ I,
      φ (F a b x y) = (a * φ x + b * φ y) / (a + b) :=
    wqm_rep_real hI_conv hF hφ_cont hφ_mono hφ_mid
  refine ⟨φ, hφ_cont, hφ_mono, hφ_rep, fun a b ha hb x hx y hy ↦ ?_⟩
  rw [← hφ_rep a b ha hb x hx y hy]
  exact (Real.invOnSet_apply_of_injOn hφ_mono.injOn (hF.1 a b ha hb x hx y hy)).symm

/-- Weighted power mean of order `p ≠ 0` on `(0, ∞)`:
`((a * x ^ p + b * y ^ p) / (a + b)) ^ (1 / p)`. -/
noncomputable def weightedPowerMean (p a b x y : ℝ) : ℝ :=
  ((a * x ^ p + b * y ^ p) / (a + b)) ^ (1 / p)

/-- Definitional expansion of `MeasureTheory.weightedPowerMean`. -/
theorem weightedPowerMean_def (p a b x y : ℝ) :
    weightedPowerMean p a b x y = ((a * x ^ p + b * y ^ p) / (a + b)) ^ (1 / p) :=
  rfl

/-- Benchmark witness: for every `p ≠ 0`, `weightedPowerMean p` defines a genuine weighted
quasi-arithmetic mean family on `(0, ∞)` generated by `x ↦ x ^ p`. -/
theorem weightedPowerMean_isWeightedQuasiMeanFamily_witness {p : ℝ} (hp : p ≠ 0) :
    IsWeightedQuasiMeanFamily (Set.Ioi (0 : ℝ)) (weightedPowerMean p) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ p
  have hφ_cont : ContinuousOn φ (Set.Ioi (0 : ℝ)) := fun x hx ↦
    (Real.continuousAt_rpow_const x p (Or.inl hx.ne')).continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Set.Ioi (0 : ℝ)) ∨ StrictAntiOn φ (Set.Ioi (0 : ℝ)) := by
    rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · exact Or.inr fun x hx y _ hxy ↦ Real.rpow_lt_rpow_of_neg hx hxy hp_neg
    · exact Or.inl fun x hx y _ hxy ↦ Real.rpow_lt_rpow hx.le hxy hp_pos
  have h_gen := isWeightedQuasiMeanFamily_of_generator (convex_Ioi (0 : ℝ)) hφ_cont hφ_mono
  have h_eq : ∀ a b : ℝ, 0 < a → 0 < b → ∀ u ∈ Set.Ioi (0 : ℝ), ∀ v ∈ Set.Ioi (0 : ℝ),
      weightedPowerMean p a b u v =
        Real.invOnSet φ (Set.Ioi (0 : ℝ)) ((a * φ u + b * φ v) / (a + b)) := by
    intro a b ha hb u hu v hv
    have h_pos : 0 < (a * u ^ p + b * v ^ p) / (a + b) :=
      div_pos (add_pos (mul_pos ha (Real.rpow_pos_of_pos hu p))
        (mul_pos hb (Real.rpow_pos_of_pos hv p))) (add_pos ha hb)
    have h_mem : weightedPowerMean p a b u v ∈ Set.Ioi (0 : ℝ) :=
      Real.rpow_pos_of_pos h_pos _
    have h_pow : φ (weightedPowerMean p a b u v) = (a * φ u + b * φ v) / (a + b) := by
      dsimp [φ, weightedPowerMean]
      rw [← Real.rpow_mul h_pos.le, one_div_mul_cancel hp, Real.rpow_one]
    rw [← h_pow]
    exact (Real.invOnSet_apply_of_injOn
      (hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) h_mem).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb x hx y hy
    dsimp [weightedPowerMean]
    exact Real.rpow_pos_of_pos
      (div_pos (add_pos (mul_pos ha (Real.rpow_pos_of_pos hx p))
        (mul_pos hb (Real.rpow_pos_of_pos hy p))) (add_pos ha hb)) _
  · intro a b ha hb
    exact (h_gen.2.1 a b ha hb).congr fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ h_eq a b ha hb x hx y hy
  · intro a b ha hb z hz
    refine ⟨fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩
    · dsimp only
      rw [h_eq a b ha hb x₁ hx₁ z hz, h_eq a b ha hb x₂ hx₂ z hz]
      exact (h_gen.2.2.1 a b ha hb z hz).1 hx₁ hx₂ hx
    · dsimp only
      rw [h_eq a b ha hb z hz y₁ hy₁, h_eq a b ha hb z hz y₂ hy₂]
      exact (h_gen.2.2.1 a b ha hb z hz).2 hy₁ hy₂ hy
  · intro a b ha hb x hx
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    dsimp [weightedPowerMean]
    have h1 : (a * x ^ p + b * x ^ p) / (a + b) = x ^ p := by
      rw [div_eq_iff hab]
      ring
    rw [h1, ← Real.rpow_mul hx.le, mul_one_div_cancel hp, Real.rpow_one]
  · intro a b _ _ x _ y _
    dsimp [weightedPowerMean]
    rw [add_comm a b, add_comm (a * x ^ p) (b * y ^ p)]
  · intro a b c ha hb hc x hx y hy z hz
    have hab : 0 < a + b := add_pos ha hb
    have hbc : 0 < b + c := add_pos hb hc
    have habc : 0 < a + b + c := add_pos hab hc
    have h_ab : 0 < (a * x ^ p + b * y ^ p) / (a + b) :=
      div_pos (add_pos (mul_pos ha (Real.rpow_pos_of_pos hx p))
        (mul_pos hb (Real.rpow_pos_of_pos hy p))) hab
    have h_bc : 0 < (b * y ^ p + c * z ^ p) / (b + c) :=
      div_pos (add_pos (mul_pos hb (Real.rpow_pos_of_pos hy p))
        (mul_pos hc (Real.rpow_pos_of_pos hz p))) hbc
    dsimp [weightedPowerMean]
    rw [← Real.rpow_mul h_ab.le, one_div_mul_cancel hp, Real.rpow_one,
      ← Real.rpow_mul h_bc.le, one_div_mul_cancel hp, Real.rpow_one]
    congr 1
    field_simp [hab.ne', hbc.ne', habc.ne']
    ring

end MeasureTheory

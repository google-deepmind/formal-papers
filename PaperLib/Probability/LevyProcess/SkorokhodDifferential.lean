module

public import PaperLib.Probability.LevyProcess.SkorokhodReflection

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pathwise Stability, Continuity, and Right-Differential Equations for Skorokhod Reflection

Pathwise algebraic identities, semigroup restart laws, initial-value and increment monotonicity,
sharp $(1, 2)$-Lipschitz sup-norm stability, path continuity and $K$-Lipschitz preservation,
forward and two-sided derivatives, and comparison and uniqueness for forward Skorokhod
right-differential equations on `ProbabilityTheory.skorokhodRegulator` and
`ProbabilityTheory.skorokhodReflect`.

## Main declarations

- Algebraic, monotonicity, and semigroup laws: `skorokhodReflect_eq_max_sub_sInf`,
  `skorokhodReflect_zero_eq_max`, `skorokhodReflect_nonneg_of_bddBelow`,
  `monotoneOn_skorokhodRegulator_Icc`, `skorokhodReflect_eq_max_sSup`,
  `skorokhodReflect_eq_max_skorokhodReflect_zero`, `skorokhodRegulator_eq_of_eqOn`,
  `skorokhodReflect_eq_of_eqOn`, `skorokhodRegulator_add_const`, `skorokhodReflect_add_const`,
  `skorokhodRegulator_const_mul`, `skorokhodReflect_const_mul`,
  `skorokhodRegulator_anti_init`, `skorokhodReflect_mono_init`, `skorokhodRegulator_le_of_le`,
  `skorokhodReflect_le_of_increment_le`, `skorokhodRegulator_add`, `skorokhodReflect_add`.
- Stability, continuity, and Lipschitz regularity: `abs_skorokhodRegulator_sub_le`,
  `abs_skorokhodReflect_sub_le`, `abs_skorokhodRegulator_sub_le_sSup`,
  `abs_skorokhodReflect_sub_le_sSup`, `skorokhodRegulator_sub_le_of_sub_le`,
  `continuousOn_skorokhodRegulator`, `continuousOn_skorokhodReflect`,
  `lipschitzOnWith_skorokhodRegulator`, `lipschitzOnWith_skorokhodReflect`.
- Forward and two-sided reflection derivatives: `skorokhodRegulator_eventuallyEq_Ici_of_pos`,
  `skorokhodRegulator_eventuallyEq_nhds_of_pos`, `hasDerivWithinAt_skorokhodRegulator_Ici_of_pos`,
  `hasDerivWithinAt_skorokhodReflect_Ici_of_pos`,
  `hasDerivWithinAt_skorokhodReflect_Ici_of_eq_zero`, `hasDerivWithinAt_skorokhodReflect_Ici`,
  `hasDerivWithinAt_skorokhodRegulator_Ici`, `hasDerivAt_skorokhodRegulator_of_pos`,
  `hasDerivAt_skorokhodReflect_of_pos`, `skorokhodRegulator_eq_of_pos_Ioo`,
  `skorokhodReflect_sub_eq_of_pos_Ioo`.
- Forward Skorokhod right-differential equations: `le_of_hasDerivWithinAt_skorokhod`,
  `eqOn_of_hasDerivWithinAt_skorokhod`, `eqOn_skorokhodReflect_of_hasDerivWithinAt`,
  `eq_skorokhodReflect_of_hasDerivWithinAt_Ici`,
  `exists_skorokhodReflect_piecewiseLinear_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace ProbabilityTheory

/-! ### Algebraic Identities, Monotonicity, Semigroup Property, and Sup-Norm Stability -/

section AlgebraicAndStability

private lemma sInf_image_Icc_union {y : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hbdd : BddBelow (y '' Icc a c)) :
    sInf (y '' Icc a c) = min (sInf (y '' Icc a b)) (sInf (y '' Icc b c)) := by
  rw [show Icc a c = Icc a b ∪ Icc b c from (Icc_union_Icc_eq_Icc hab hbc).symm, image_union]
  exact csInf_union (hbdd.mono (image_mono (Icc_subset_Icc_right hbc)))
    ((nonempty_Icc.mpr hab).image y) (hbdd.mono (image_mono (Icc_subset_Icc_left hab)))
    ((nonempty_Icc.mpr hbc).image y)

private lemma abs_max_sub_max_le (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha := abs_le.mp (le_rfl : |a₁ - a₂| ≤ |a₁ - a₂|)
  have hb := abs_le.mp (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₁ b₁, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [le_max_right a₁ b₁, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith
  · have : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₂ b₂, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [le_max_right a₂ b₂, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith

private lemma neg_min_add_eq_max (a b z : ℝ) : -(min a b + z) = max (-(a + z)) (-(b + z)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private lemma bddBelow_of_continuousOn_Icc {y : ℝ → ℝ} {T : ℝ} (hy : ContinuousOn y (Icc 0 T)) :
    BddBelow (y '' Icc 0 T) := (isCompact_Icc.image_of_continuousOn hy).bddBelow

private lemma bddBelow_shift {y : ℝ → ℝ} {a b c : ℝ} (hb : BddBelow (y '' Icc 0 b))
    (ha : 0 ≤ a) (hab : a + c ≤ b) : BddBelow ((fun u ↦ y (a + u) - y a) '' Icc 0 c) := by
  obtain ⟨m, hm⟩ := hb
  exact ⟨m - y a, fun _ ⟨u, hu, h⟩ ↦ h ▸ sub_le_sub_right
    (hm ⟨a + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩) (y a)⟩

/-- Explicit maximum representation of `skorokhodReflect z₀ y t` in terms of the running infimum. -/
theorem skorokhodReflect_eq_max_sub_sInf (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    skorokhodReflect z₀ y t = max (z₀ + y t) (y t - sInf (y '' Icc 0 t)) := by
  rw [skorokhodReflect_apply, skorokhodRegulator_apply, add_max, add_zero]; congr 1; ring

/-- Value of `skorokhodReflect z₀ y` at $t = 0$ for arbitrary initial level $z_0$ and path $y$. -/
theorem skorokhodReflect_zero_eq_max (z₀ : ℝ) (y : ℝ → ℝ) :
    skorokhodReflect z₀ y 0 = max (z₀ + y 0) 0 := by
  rw [skorokhodReflect_eq_max_sub_sInf, Icc_self, image_singleton, csInf_singleton, sub_self]

/-- Nonnegativity of `skorokhodReflect z₀ y t` whenever $t \ge 0$ and $y$ is bounded below on
$[0, t]$. -/
theorem skorokhodReflect_nonneg_of_bddBelow (z₀ : ℝ) {y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) : 0 ≤ skorokhodReflect z₀ y t := by
  rw [skorokhodReflect_eq_max_sub_sInf]
  exact (sub_nonneg.mpr (csInf_le hbdd ⟨t, right_mem_Icc.mpr ht, rfl⟩)).trans (le_max_right _ _)

/-- Monotonicity of `skorokhodRegulator z₀ y` on $[0, T]$ whenever $y$ is bounded below on
$[0, T]$. -/
theorem monotoneOn_skorokhodRegulator_Icc (z₀ : ℝ) {y : ℝ → ℝ} {T : ℝ}
    (hbdd : BddBelow (y '' Icc 0 T)) : MonotoneOn (skorokhodRegulator z₀ y) (Icc 0 T) := by
  intro s hs t ht hst; rw [skorokhodRegulator_apply, skorokhodRegulator_apply]
  have hle := csInf_le_csInf (hbdd.mono (image_mono (Icc_subset_Icc_right ht.2)))
    ((nonempty_Icc.mpr hs.1).image y) (image_mono (Icc_subset_Icc_right hst))
  exact max_le_max_left 0 (by linarith)

/-- Supremum-of-increments formula for `skorokhodReflect z₀ y t` when $y$ is bounded below on
$[0, t]$. -/
theorem skorokhodReflect_eq_max_sSup (z₀ : ℝ) {y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodReflect z₀ y t = max (z₀ + y t) (sSup ((fun s ↦ y t - y s) '' Icc 0 t)) := by
  rw [skorokhodReflect_eq_max_sub_sInf]; congr 1
  have hsup : BddAbove ((fun s ↦ y t - y s) '' Icc 0 t) :=
    ⟨y t - sInf (y '' Icc 0 t), fun _ ⟨s, hs, h⟩ ↦ h ▸ by linarith [csInf_le hbdd ⟨s, hs, rfl⟩]⟩
  have hinf : y t - sSup ((fun s ↦ y t - y s) '' Icc 0 t) ≤ sInf (y '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [le_csSup hsup ⟨s, hs, rfl⟩]
  exact le_antisymm (by linarith) (csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦
    h ▸ by linarith [csInf_le hbdd ⟨s, hs, rfl⟩])

/-- Decomposition of `skorokhodReflect z₀ y t` in terms of the zero-initial reflection when
$y(0) = 0$ and $y$ is bounded below on $[0, t]$. -/
theorem skorokhodReflect_eq_max_skorokhodReflect_zero (z₀ : ℝ) {y : ℝ → ℝ} (hy0 : y 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodReflect z₀ y t = max (z₀ + y t) (skorokhodReflect 0 y t) := by
  rw [skorokhodReflect_eq_max_sub_sInf, skorokhodReflect_eq_max_sub_sInf, zero_add]
  have hinf : sInf (y '' Icc 0 t) ≤ 0 := (csInf_le hbdd ⟨0, left_mem_Icc.mpr ht, rfl⟩).trans_eq hy0
  rw [max_eq_right (by linarith : y t ≤ y t - sInf (y '' Icc 0 t))]

/-- Agreement of `skorokhodRegulator` for paths agreeing on $[0, t]$. -/
theorem skorokhodRegulator_eq_of_eqOn (z₀ : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (heq : EqOn y₁ y₂ (Icc 0 t)) : skorokhodRegulator z₀ y₁ t = skorokhodRegulator z₀ y₂ t := by
  rw [skorokhodRegulator_apply, skorokhodRegulator_apply, heq.image_eq]

/-- Agreement of `skorokhodReflect` for paths agreeing on $[0, t]$ with $t \ge 0$. -/
theorem skorokhodReflect_eq_of_eqOn (z₀ : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (heq : EqOn y₁ y₂ (Icc 0 t)) : skorokhodReflect z₀ y₁ t = skorokhodReflect z₀ y₂ t := by
  rw [skorokhodReflect_apply, skorokhodReflect_apply, heq (right_mem_Icc.mpr ht),
    skorokhodRegulator_eq_of_eqOn z₀ heq]

/-- Translation covariance of `skorokhodRegulator` under adding a constant shift $c$ to $y$. -/
theorem skorokhodRegulator_add_const (z₀ c : ℝ) {y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodRegulator z₀ (fun s ↦ y s + c) t = skorokhodRegulator (z₀ + c) y t := by
  obtain ⟨m, hm⟩ := hbdd
  have hb' : BddBelow ((fun s ↦ y s + c) '' Icc 0 t) :=
    ⟨m + c, fun _ ⟨s, hs, h⟩ ↦ h ▸ by linarith [hm ⟨s, hs, rfl⟩]⟩
  have hle : sInf ((fun s ↦ y s + c) '' Icc 0 t) - c ≤ sInf (y '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [csInf_le hb' ⟨s, hs, rfl⟩]
  have hinf : sInf ((fun s ↦ y s + c) '' Icc 0 t) = sInf (y '' Icc 0 t) + c :=
    le_antisymm (by linarith) (le_csInf ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [csInf_le ⟨m, hm⟩ ⟨s, hs, rfl⟩])
  rw [skorokhodRegulator_apply, skorokhodRegulator_apply, hinf]; ring_nf

/-- Translation covariance of `skorokhodReflect` under adding a constant shift $c$ to $y$. -/
theorem skorokhodReflect_add_const (z₀ c : ℝ) {y : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodReflect z₀ (fun s ↦ y s + c) t = skorokhodReflect (z₀ + c) y t := by
  rw [skorokhodReflect_apply, skorokhodReflect_apply, skorokhodRegulator_add_const z₀ c ht hbdd]
  ring

/-- Positive homogeneity of `skorokhodRegulator` under scaling $(z_0, y)$ by $c \ge 0$. -/
theorem skorokhodRegulator_const_mul {c : ℝ} (hc : 0 ≤ c) (z₀ : ℝ) {y : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodRegulator (c * z₀) (fun s ↦ c * y s) t = c * skorokhodRegulator z₀ y t := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp [skorokhodRegulator_apply, (nonempty_Icc.mpr ht).image_const]
  · obtain ⟨m, hm⟩ := hbdd
    have hb' : BddBelow ((fun s ↦ c * y s) '' Icc 0 t) :=
      ⟨c * m, fun _ ⟨s, hs, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (hm ⟨s, hs, rfl⟩) hc⟩
    have hinf : sInf ((fun s ↦ c * y s) '' Icc 0 t) = c * sInf (y '' Icc 0 t) :=
      le_antisymm ((div_le_iff₀' hcp).mp <| le_csInf ((nonempty_Icc.mpr ht).image y)
        fun _ ⟨s, hs, h⟩ ↦ h ▸ (div_le_iff₀' hcp).mpr (csInf_le hb' ⟨s, hs, rfl⟩))
        (le_csInf ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦
          h ▸ mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ ⟨s, hs, rfl⟩) hc)
    rw [skorokhodRegulator_apply, skorokhodRegulator_apply, hinf, mul_max_of_nonneg _ _ hc,
      mul_zero]
    congr 1; ring

/-- Positive homogeneity of `skorokhodReflect` under scaling $(z_0, y)$ by $c \ge 0$. -/
theorem skorokhodReflect_const_mul {c : ℝ} (hc : 0 ≤ c) (z₀ : ℝ) {y : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hbdd : BddBelow (y '' Icc 0 t)) :
    skorokhodReflect (c * z₀) (fun s ↦ c * y s) t = c * skorokhodReflect z₀ y t := by
  rw [skorokhodReflect_apply, skorokhodReflect_apply, skorokhodRegulator_const_mul hc z₀ ht hbdd]
  ring

/-- Antitonicity of `skorokhodRegulator` in the initial level $z_0$. -/
theorem skorokhodRegulator_anti_init {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (y : ℝ → ℝ) (t : ℝ) :
    skorokhodRegulator z₂ y t ≤ skorokhodRegulator z₁ y t := by
  rw [skorokhodRegulator_apply, skorokhodRegulator_apply]; exact max_le_max_left 0 (by linarith)

/-- Monotonicity of `skorokhodReflect` in the initial level $z_0$. -/
theorem skorokhodReflect_mono_init {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (y : ℝ → ℝ) (t : ℝ) :
    skorokhodReflect z₁ y t ≤ skorokhodReflect z₂ y t := by
  rw [skorokhodReflect_eq_max_sub_sInf, skorokhodReflect_eq_max_sub_sInf]
  exact max_le_max_right _ (by linarith)

/-- Pointwise dominance $z_1 + y_1 \le z_2 + y_2$ on $[0, t]$ reverses the regulator ordering. -/
theorem skorokhodRegulator_le_of_le {z₁ z₂ t : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₁ : BddBelow (y₁ '' Icc 0 t)) (hle : ∀ s ∈ Icc 0 t, z₁ + y₁ s ≤ z₂ + y₂ s) :
    skorokhodRegulator z₂ y₂ t ≤ skorokhodRegulator z₁ y₁ t := by
  rw [skorokhodRegulator_apply, skorokhodRegulator_apply]
  have hinf : sInf (y₁ '' Icc 0 t) + z₁ - z₂ ≤ sInf (y₂ '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y₂) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [csInf_le hb₁ ⟨s, hs, rfl⟩, hle s hs]
  exact max_le_max_left 0 (by linarith)

/-- Increment monotonicity of `skorokhodReflect`: larger initial level and larger increments on
$[0, t]$ produce a larger reflected trajectory. -/
theorem skorokhodReflect_le_of_increment_le {z₁ z₂ t : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₂ : BddBelow (y₂ '' Icc 0 t)) (hinit : z₁ + y₁ 0 ≤ z₂ + y₂ 0)
    (hinc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → y₁ b - y₁ a ≤ y₂ b - y₂ a) :
    skorokhodReflect z₁ y₁ t ≤ skorokhodReflect z₂ y₂ t := by
  rw [skorokhodReflect_eq_max_sub_sInf, skorokhodReflect_eq_max_sub_sInf]
  have hinf : y₁ t - (y₂ t - sInf (y₂ '' Icc 0 t)) ≤ sInf (y₁ '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y₁) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [csInf_le hb₂ ⟨s, hs, rfl⟩, hinc s t hs.1 hs.2 le_rfl]
  exact max_le_max (by linarith [hinc 0 t le_rfl ht le_rfl]) (by linarith)

/-- Semigroup (restart) identity for `skorokhodRegulator` at $t_0 + s$ ($t_0, s \ge 0$). -/
theorem skorokhodRegulator_add (z₀ : ℝ) {y : ℝ → ℝ} {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (hbdd : BddBelow (y '' Icc 0 (t₀ + s))) :
    skorokhodRegulator z₀ y (t₀ + s) =
      skorokhodRegulator z₀ y t₀ +
        skorokhodRegulator (skorokhodReflect z₀ y t₀) (fun u ↦ y (t₀ + u) - y t₀) s := by
  have hle : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs
  have hbdd1 : BddBelow (y '' Icc t₀ (t₀ + s)) := hbdd.mono (image_mono (Icc_subset_Icc_left ht₀))
  have hinf_shift : sInf ((fun u ↦ y (t₀ + u) - y t₀) '' Icc 0 s) =
      sInf (y '' Icc t₀ (t₀ + s)) - y t₀ := by
    have hb' := bddBelow_shift hbdd ht₀ le_rfl
    have hlow : sInf ((fun u ↦ y (t₀ + u) - y t₀) '' Icc 0 s) + y t₀ ≤
        sInf (y '' Icc t₀ (t₀ + s)) :=
      le_csInf ((nonempty_Icc.mpr hle).image y) fun _ ⟨r, hr, h⟩ ↦ h ▸ by
        linarith [csInf_le hb' ⟨r - t₀, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          congrArg (fun x ↦ y x - y t₀) (add_sub_cancel t₀ r)⟩]
    exact le_antisymm (by linarith) (le_csInf ((nonempty_Icc.mpr hs).image _) fun _ ⟨u, hu, h⟩ ↦
      h ▸ sub_le_sub_right (csInf_le hbdd1 ⟨t₀ + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩)
        (y t₀))
  rw [skorokhodRegulator_apply z₀ y (t₀ + s), sInf_image_Icc_union ht₀ hle hbdd,
    neg_min_add_eq_max, ← max_assoc, ← skorokhodRegulator_apply z₀ y t₀,
    skorokhodRegulator_apply (skorokhodReflect z₀ y t₀), hinf_shift, skorokhodReflect_apply,
    add_max, add_zero]
  congr 1; ring

/-- Semigroup (restart) identity for `skorokhodReflect` at $t_0 + s$ ($t_0, s \ge 0$). -/
theorem skorokhodReflect_add (z₀ : ℝ) {y : ℝ → ℝ} {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (hbdd : BddBelow (y '' Icc 0 (t₀ + s))) :
    skorokhodReflect z₀ y (t₀ + s) =
      skorokhodReflect (skorokhodReflect z₀ y t₀) (fun u ↦ y (t₀ + u) - y t₀) s := by
  rw [skorokhodReflect_apply, skorokhodRegulator_add z₀ ht₀ hs hbdd, skorokhodReflect_apply,
    skorokhodReflect_apply]
  ring

private lemma abs_sInf_image_Icc_sub_le {y₁ y₂ : ℝ → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hb₁ : BddBelow (y₁ '' Icc 0 t)) (hb₂ : BddBelow (y₂ '' Icc 0 t))
    (hy : ∀ s ∈ Icc 0 t, |y₁ s - y₂ s| ≤ δ) :
    |sInf (y₁ '' Icc 0 t) - sInf (y₂ '' Icc 0 t)| ≤ δ := by
  have hm₁ : sInf (y₂ '' Icc 0 t) - δ ≤ sInf (y₁ '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y₁) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hy s hs)).1, csInf_le hb₂ ⟨s, hs, rfl⟩]
  have hm₂ : sInf (y₁ '' Icc 0 t) - δ ≤ sInf (y₂ '' Icc 0 t) :=
    le_csInf ((nonempty_Icc.mpr ht).image y₂) fun _ ⟨s, hs, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hy s hs)).2, csInf_le hb₁ ⟨s, hs, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_abs_sub_image_Icc {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hb₁ : Bornology.IsBounded (y₁ '' Icc 0 t)) (hb₂ : Bornology.IsBounded (y₂ '' Icc 0 t)) :
    BddAbove ((fun s ↦ |y₁ s - y₂ s|) '' Icc 0 t) := by
  obtain ⟨C₁, hC₁⟩ := hb₁.subset_closedBall 0; obtain ⟨C₂, hC₂⟩ := hb₂.subset_closedBall 0
  refine ⟨C₁ + C₂, fun _ ⟨s, hs, h⟩ ↦ h ▸ (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
  · simpa [Real.dist_eq] using hC₁ ⟨s, hs, rfl⟩
  · simpa [Real.dist_eq] using hC₂ ⟨s, hs, rfl⟩

/-- Sharp $(1, 1)$-Lipschitz stability of `skorokhodRegulator` in $(z_0, y)$ under uniform bounds on
$[0, t]$. -/
theorem abs_skorokhodRegulator_sub_le {z₁ z₂ t δ : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₁ : BddBelow (y₁ '' Icc 0 t)) (hb₂ : BddBelow (y₂ '' Icc 0 t))
    (hy : ∀ s ∈ Icc 0 t, |y₁ s - y₂ s| ≤ δ) :
    |skorokhodRegulator z₁ y₁ t - skorokhodRegulator z₂ y₂ t| ≤ |z₁ - z₂| + δ := by
  have hminf := abs_sInf_image_Icc_sub_le ht hb₁ hb₂ hy
  rw [skorokhodRegulator_apply, skorokhodRegulator_apply]
  refine (abs_max_sub_max_le 0 _ 0 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show -(sInf (y₁ '' Icc 0 t) + z₁) - -(sInf (y₂ '' Icc 0 t) + z₂) =
      (z₂ - z₁) + (sInf (y₂ '' Icc 0 t) - sInf (y₁ '' Icc 0 t)) by ring]
  have hle := abs_add_le (z₂ - z₁) (sInf (y₂ '' Icc 0 t) - sInf (y₁ '' Icc 0 t))
  rw [abs_sub_comm z₂ z₁, abs_sub_comm (sInf (y₂ '' Icc 0 t))] at hle; linarith

/-- Sharp $(1, 2)$-Lipschitz stability of `skorokhodReflect` in $(z_0, y)$ under uniform bounds on
$[0, t]$. -/
theorem abs_skorokhodReflect_sub_le {z₁ z₂ t δ : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₁ : BddBelow (y₁ '' Icc 0 t)) (hb₂ : BddBelow (y₂ '' Icc 0 t))
    (hy : ∀ s ∈ Icc 0 t, |y₁ s - y₂ s| ≤ δ) :
    |skorokhodReflect z₁ y₁ t - skorokhodReflect z₂ y₂ t| ≤ |z₁ - z₂| + 2 * δ := by
  have hminf := abs_sInf_image_Icc_sub_le ht hb₁ hb₂ hy
  have hyt : |y₁ t - y₂ t| ≤ δ := hy t (right_mem_Icc.mpr ht)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hyt
  rw [skorokhodReflect_eq_max_sub_sInf, skorokhodReflect_eq_max_sub_sInf]
  refine (abs_max_sub_max_le _ _ _ _).trans (max_le ?_ ?_)
  · rw [show z₁ + y₁ t - (z₂ + y₂ t) = (z₁ - z₂) + (y₁ t - y₂ t) by ring]
    linarith [abs_add_le (z₁ - z₂) (y₁ t - y₂ t)]
  · rw [show y₁ t - sInf (y₁ '' Icc 0 t) - (y₂ t - sInf (y₂ '' Icc 0 t)) =
      (y₁ t - y₂ t) + (sInf (y₂ '' Icc 0 t) - sInf (y₁ '' Icc 0 t)) by ring]
    have hle := abs_add_le (y₁ t - y₂ t) (sInf (y₂ '' Icc 0 t) - sInf (y₁ '' Icc 0 t))
    rw [abs_sub_comm (sInf (y₂ '' Icc 0 t))] at hle; linarith [abs_nonneg (z₁ - z₂)]

/-- Sup-norm stability of `skorokhodRegulator` for paths bounded on $[0, t]$. -/
theorem abs_skorokhodRegulator_sub_le_sSup {z₁ z₂ t : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₁ : Bornology.IsBounded (y₁ '' Icc 0 t)) (hb₂ : Bornology.IsBounded (y₂ '' Icc 0 t)) :
    |skorokhodRegulator z₁ y₁ t - skorokhodRegulator z₂ y₂ t| ≤
      |z₁ - z₂| + sSup ((fun s ↦ |y₁ s - y₂ s|) '' Icc 0 t) :=
  abs_skorokhodRegulator_sub_le ht hb₁.bddBelow hb₂.bddBelow fun s hs ↦
    le_csSup (bddAbove_abs_sub_image_Icc hb₁ hb₂) ⟨s, hs, rfl⟩

/-- Sup-norm stability of `skorokhodReflect` for paths bounded on $[0, t]$. -/
theorem abs_skorokhodReflect_sub_le_sSup {z₁ z₂ t : ℝ} {y₁ y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (hb₁ : Bornology.IsBounded (y₁ '' Icc 0 t)) (hb₂ : Bornology.IsBounded (y₂ '' Icc 0 t)) :
    |skorokhodReflect z₁ y₁ t - skorokhodReflect z₂ y₂ t| ≤
      |z₁ - z₂| + 2 * sSup ((fun s ↦ |y₁ s - y₂ s|) '' Icc 0 t) :=
  abs_skorokhodReflect_sub_le ht hb₁.bddBelow hb₂.bddBelow fun s hs ↦
    le_csSup (bddAbove_abs_sub_image_Icc hb₁ hb₂) ⟨s, hs, rfl⟩

end AlgebraicAndStability

/-! ### Path Continuity and Lipschitz Regularity -/

section ContinuityAndLipschitz

/-- Increment bound for `skorokhodRegulator`: the increase over $[s, t]$ is bounded by any
nonnegative upper bound on the downward excursions $y(s) - y(u)$ ($u \in [s, t]$). -/
theorem skorokhodRegulator_sub_le_of_sub_le (z₀ : ℝ) {y : ℝ → ℝ} {s t δ : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hbdd : BddBelow (y '' Icc 0 t)) (hδ : 0 ≤ δ)
    (hosc : ∀ u ∈ Icc s t, y s - y u ≤ δ) :
    skorokhodRegulator z₀ y t - skorokhodRegulator z₀ y s ≤ δ := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hadd := skorokhodRegulator_add z₀ hs hts (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hadd; rw [hadd, add_sub_cancel_left, skorokhodRegulator_apply]
  have hZs := skorokhodReflect_nonneg_of_bddBelow z₀ hs
    (hbdd.mono (image_mono (Icc_subset_Icc_right hst)))
  have hinf : -δ ≤ sInf ((fun u ↦ y (s + u) - y s) '' Icc 0 (t - s)) :=
    le_csInf ((nonempty_Icc.mpr hts).image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ by
      linarith [hosc (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  exact max_le hδ (by linarith)

/-- Continuity of `skorokhodRegulator z₀ y` on $[0, T]$ for continuous $y$ on $[0, T]$. -/
theorem continuousOn_skorokhodRegulator (z₀ : ℝ) {y : ℝ → ℝ} {T : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) : ContinuousOn (skorokhodRegulator z₀ y) (Icc 0 T) := by
  have hbdd := bddBelow_of_continuousOn_Icc hy
  have hmono := monotoneOn_skorokhodRegulator_Icc z₀ hbdd
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hy t₀ ht₀) (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₀ t with hle | hle
  · have hdiff := skorokhodRegulator_sub_le_of_sub_le (δ := ε / 2) z₀ ht₀.1 hle
      (hbdd.mono (image_mono (Icc_subset_Icc_right ht.2))) (by linarith) fun u hu ↦ by
        have hdy := hcont ⟨ht₀.1.trans hu.1, hu.2.trans ht.2⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hu.2])
        rw [Real.dist_eq] at hdy; linarith [(abs_lt.mp hdy).1]
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht₀ ht hle))]; linarith
  · have hdiff := skorokhodRegulator_sub_le_of_sub_le (δ := ε / 2) z₀ ht.1 hle
      (hbdd.mono (image_mono (Icc_subset_Icc_right ht₀.2))) (by linarith) fun u hu ↦ by
        have hdy_u := hcont ⟨ht.1.trans hu.1, hu.2.trans ht₀.2⟩ (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hu.1])
        have hdy_t := hcont ht (by rwa [Real.dist_eq])
        rw [Real.dist_eq] at hdy_u hdy_t; linarith [(abs_lt.mp hdy_u).1, (abs_lt.mp hdy_t).2]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono ht ht₀ hle))]; linarith

/-- Continuity of `skorokhodReflect z₀ y` on $[0, T]$ for continuous $y$ on $[0, T]$. -/
theorem continuousOn_skorokhodReflect (z₀ : ℝ) {y : ℝ → ℝ} {T : ℝ}
    (hy : ContinuousOn y (Icc 0 T)) : ContinuousOn (skorokhodReflect z₀ y) (Icc 0 T) := by
  rw [skorokhodReflect_def]
  exact (continuousOn_const.add hy).add (continuousOn_skorokhodRegulator z₀ hy)

/-- Exact $K$-Lipschitz preservation for `skorokhodRegulator z₀ y` on $[0, T]$. -/
theorem lipschitzOnWith_skorokhodRegulator (z₀ : ℝ) {y : ℝ → ℝ} {K : ℝ≥0} {T : ℝ}
    (hy : LipschitzOnWith K y (Icc 0 T)) :
    LipschitzOnWith K (skorokhodRegulator z₀ y) (Icc 0 T) := by
  have hbdd := bddBelow_of_continuousOn_Icc hy.continuousOn
  have hmono := monotoneOn_skorokhodRegulator_Icc z₀ hbdd
  rw [lipschitzOnWith_iff_dist_le_mul] at hy ⊢
  have hstep : ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      dist (skorokhodRegulator z₀ y s) (skorokhodRegulator z₀ y t) ≤ K * dist s t :=
    fun s t hs ht hst ↦ by
      have hdiff := skorokhodRegulator_sub_le_of_sub_le z₀ hs.1 hst
        (hbdd.mono (image_mono (Icc_subset_Icc_right ht.2)))
        (mul_nonneg K.val_nonneg (sub_nonneg.mpr hst)) fun u hu ↦ by
          have hdu := hy s hs u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s u,
            abs_of_nonneg (sub_nonneg.mpr hu.1)] at hdu
          exact (le_abs_self _).trans
            (hdu.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) K.val_nonneg))
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (skorokhodRegulator z₀ y s),
        abs_of_nonneg (sub_nonneg.mpr (hmono hs ht hst)), abs_sub_comm s t,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hdiff
  exact fun s hs t ht ↦ (le_total s t).elim (hstep hs ht) fun hts ↦ by
    rw [dist_comm, dist_comm s t]; exact hstep ht hs hts

/-- Exact $K$-Lipschitz preservation for `skorokhodReflect z₀ y` on $[0, T]$. -/
theorem lipschitzOnWith_skorokhodReflect (z₀ : ℝ) {y : ℝ → ℝ} {K : ℝ≥0} {T : ℝ}
    (hy : LipschitzOnWith K y (Icc 0 T)) :
    LipschitzOnWith K (skorokhodReflect z₀ y) (Icc 0 T) := by
  have hbdd := bddBelow_of_continuousOn_Icc hy.continuousOn
  have hmono := monotoneOn_skorokhodRegulator_Icc z₀ hbdd
  rw [lipschitzOnWith_iff_dist_le_mul] at hy ⊢
  have hstep : ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t →
      dist (skorokhodReflect z₀ y s) (skorokhodReflect z₀ y t) ≤ K * dist s t :=
    fun s t hs ht hst ↦ by
      have hts : 0 ≤ t - s := sub_nonneg.mpr hst
      have hZs := skorokhodReflect_nonneg_of_bddBelow z₀ hs.1
        (hbdd.mono (image_mono (Icc_subset_Icc_right hs.2)))
      have hdist_st : |y t - y s| ≤ (K : ℝ) * (t - s) := by
        have h := hy t ht s hs; rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg hts] at h
      have hlow : -((K : ℝ) * (t - s)) ≤ skorokhodReflect z₀ y t - skorokhodReflect z₀ y s := by
        rw [skorokhodReflect_apply, skorokhodReflect_apply]
        linarith [(abs_le.mp hdist_st).1, hmono hs ht hst]
      have hhigh : skorokhodReflect z₀ y t - skorokhodReflect z₀ y s ≤ (K : ℝ) * (t - s) := by
        have hadd := skorokhodReflect_add z₀ hs.1 hts
          (by rw [add_sub_cancel]; exact hbdd.mono (image_mono (Icc_subset_Icc_right ht.2)))
        rw [add_sub_cancel] at hadd
        rw [hadd, skorokhodReflect_eq_max_sub_sInf, add_sub_cancel, sub_le_iff_le_add']
        have hinf : (y t - y s) - (K : ℝ) * (t - s) ≤
            sInf ((fun u ↦ y (s + u) - y s) '' Icc 0 (t - s)) :=
          le_csInf ((nonempty_Icc.mpr hts).image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ by
            dsimp only
            have hdu := hy t ht (s + u) ⟨by linarith [hs.1, hu.1], by linarith [hu.2, ht.2]⟩
            rw [Real.dist_eq, Real.dist_eq,
              abs_of_nonneg (by linarith [hu.2] : 0 ≤ t - (s + u))] at hdu
            linarith [(le_abs_self _).trans
              (hdu.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1] : t - (s + u) ≤ t - s)
                K.val_nonneg))]
        exact max_le (by linarith [(abs_le.mp hdist_st).2]) (by linarith)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (skorokhodReflect z₀ y s),
        abs_sub_comm s t, abs_of_nonneg hts]
      exact abs_le.mpr ⟨hlow, hhigh⟩
  exact fun s hs t ht ↦ (le_total s t).elim (hstep hs ht) fun hts ↦ by
    rw [dist_comm, dist_comm s t]; exact hstep ht hs hts

end ContinuityAndLipschitz

/-! ### Forward and Two-Sided Derivatives of Skorokhod Reflection -/

section ReflectionDerivatives

private lemma bddBelow_union_Icc (m : ℝ) {y : ℝ → ℝ} {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hb : BddBelow (y '' Icc 0 t)) (hm : ∀ v ∈ Icc t u, m ≤ y v) : BddBelow (y '' Icc 0 u) := by
  rw [show Icc 0 u = Icc 0 t ∪ Icc t u from (Icc_union_Icc_eq_Icc ht htu).symm, image_union]
  exact hb.union ⟨m, fun _ ⟨v, hv, h⟩ ↦ h ▸ hm v hv⟩

/-- When $Z(t) > 0$ and $y$ is right-continuous at $t \ge 0$, `skorokhodRegulator z₀ y` is
eventually constant on $\mathcal{N}_+[t]$. -/
theorem skorokhodRegulator_eventuallyEq_Ici_of_pos {z₀ t : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hcont : ContinuousWithinAt y (Ici t) t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    skorokhodRegulator z₀ y =ᶠ[𝓝[Ici t] t] fun _ ↦ skorokhodRegulator z₀ y t := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hcont
    (skorokhodReflect z₀ y t / 2) (half_pos hpos)
  filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t hδ)] with u hu
  have hbdd_u := bddBelow_union_Icc (y t - skorokhodReflect z₀ y t / 2) ht hu.1 hbdd fun r hr ↦ by
    have hdr := hc hr.1 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2, hu.2])
    rw [Real.dist_eq] at hdr; linarith [(abs_lt.mp hdr).1]
  have hadd := skorokhodRegulator_add z₀ ht (sub_nonneg.mpr hu.1) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hadd; rw [hadd, skorokhodRegulator_apply (skorokhodReflect z₀ y t)]
  have hinf : -(skorokhodReflect z₀ y t / 2) ≤
      sInf ((fun w ↦ y (t + w) - y t) '' Icc 0 (u - t)) :=
    le_csInf ((nonempty_Icc.mpr (sub_nonneg.mpr hu.1)).image _) fun _ ⟨w, hw, h⟩ ↦ h ▸ by
      have hdw := hc (by linarith [hw.1] : t ≤ t + w) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hw.1]; linarith [hw.2, hu.2])
      rw [Real.dist_eq] at hdw; linarith [(abs_lt.mp hdw).1]
  rw [max_eq_left (by linarith), add_zero]

/-- When $Z(t) > 0$, $t > 0$, and $y$ is continuous at $t$, `skorokhodRegulator z₀ y` is locally
constant on a two-sided neighborhood of $t$. -/
theorem skorokhodRegulator_eventuallyEq_nhds_of_pos {z₀ t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hcont : ContinuousAt y t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    skorokhodRegulator z₀ y =ᶠ[𝓝 t] fun _ ↦ skorokhodRegulator z₀ y t := by
  obtain ⟨δ₀, hδ₀, hc⟩ := Metric.continuousAt_iff.mp hcont
    (skorokhodReflect z₀ y t / 2) (half_pos hpos)
  let δ : ℝ := min (δ₀ / 2) (t / 2); have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos ht)
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hta : 0 ≤ t - δ := by linarith [min_le_right (δ₀ / 2) (t / 2)]
  have hbdd_r := bddBelow_union_Icc (y t - skorokhodReflect z₀ y t / 2) ht.le
    (by linarith : t ≤ t + δ) hbdd fun r hr ↦ by
      have hdr := hc (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2])
      rw [Real.dist_eq] at hdr; linarith [(abs_lt.mp hdr).1]
  have hmono := monotoneOn_skorokhodRegulator_Icc z₀ hbdd_r
  have hleft : skorokhodRegulator z₀ y (t - δ) = skorokhodRegulator z₀ y t := by
    have hinf_seg : y t - skorokhodReflect z₀ y t / 2 ≤ sInf (y '' Icc (t - δ) t) :=
      le_csInf ((nonempty_Icc.mpr (by linarith)).image y) fun _ ⟨r, hr, h⟩ ↦ h ▸ by
        have hdr := hc (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith [hr.1])
        rw [Real.dist_eq] at hdr; linarith [(abs_lt.mp hdr).1]
    have hseg_lt : -(sInf (y '' Icc (t - δ) t) + z₀) < skorokhodRegulator z₀ y t := by
      rw [skorokhodReflect_apply] at hpos hinf_seg; linarith
    have heq : skorokhodRegulator z₀ y t =
        max (skorokhodRegulator z₀ y (t - δ)) (-(sInf (y '' Icc (t - δ) t) + z₀)) := by
      rw [skorokhodRegulator_apply z₀ y t, sInf_image_Icc_union hta (by linarith) hbdd,
        neg_min_add_eq_max, ← max_assoc, ← skorokhodRegulator_apply z₀ y (t - δ)]
    refine le_antisymm (hmono ⟨hta, by linarith⟩ ⟨ht.le, by linarith⟩ (by linarith)) ?_
    rcases le_total (skorokhodRegulator z₀ y (t - δ)) (-(sInf (y '' Icc (t - δ) t) + z₀)) with
      hle | hge
    · rw [max_eq_right hle] at heq; linarith
    · rw [max_eq_left hge] at heq; exact heq.le
  have hright : skorokhodRegulator z₀ y (t + δ) = skorokhodRegulator z₀ y t := by
    rw [skorokhodRegulator_add z₀ ht.le hδ.le hbdd_r,
      skorokhodRegulator_apply (skorokhodReflect z₀ y t)]
    have hinf : -(skorokhodReflect z₀ y t / 2) ≤ sInf ((fun w ↦ y (t + w) - y t) '' Icc 0 δ) :=
      le_csInf ((nonempty_Icc.mpr hδ.le).image _) fun _ ⟨w, hw, h⟩ ↦ h ▸ by
        have hdw := hc (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hw.1]; linarith [hw.2])
        rw [Real.dist_eq] at hdw; linarith [(abs_lt.mp hdw).1]
    rw [max_eq_left (by linarith), add_zero]
  filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with u hu
  exact le_antisymm ((hmono ⟨hta.trans hu.1.le, hu.2.le⟩ ⟨by linarith, le_rfl⟩ hu.2.le).trans_eq
    hright) (hleft.symm.trans_le (hmono ⟨hta, by linarith⟩ ⟨hta.trans hu.1.le, hu.2.le⟩ hu.1.le))

/-- Right derivative of `skorokhodRegulator z₀ y` is $0$ whenever $Z(t) > 0$. -/
theorem hasDerivWithinAt_skorokhodRegulator_Ici_of_pos {z₀ t : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hcont : ContinuousWithinAt y (Ici t) t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    HasDerivWithinAt (skorokhodRegulator z₀ y) 0 (Ici t) t :=
  (hasDerivWithinAt_const t (Ici t) (skorokhodRegulator z₀ y t)).congr_of_eventuallyEq
    (skorokhodRegulator_eventuallyEq_Ici_of_pos ht hbdd hcont hpos) rfl

/-- Right derivative of `skorokhodReflect z₀ y` equals $r$ whenever $Z(t) > 0$ and $y'_+(t) = r$. -/
theorem hasDerivWithinAt_skorokhodReflect_Ici_of_pos {z₀ t r : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hy : HasDerivWithinAt y r (Ici t) t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    HasDerivWithinAt (skorokhodReflect z₀ y) r (Ici t) t := by
  have h := ((hasDerivWithinAt_const t (Ici t) z₀).add hy).add
    (hasDerivWithinAt_skorokhodRegulator_Ici_of_pos ht hbdd hy.continuousWithinAt hpos)
  rw [zero_add, add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ skorokhodReflect_apply z₀ y u)
    (skorokhodReflect_apply z₀ y t)

/-- Right derivative of `skorokhodReflect z₀ y` equals $\max(r, 0)$ whenever $Z(t) = 0$ and
$y'_+(t) = r$. -/
theorem hasDerivWithinAt_skorokhodReflect_Ici_of_eq_zero {z₀ t r : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hy : HasDerivWithinAt y r (Ici t) t)
    (hzero : skorokhodReflect z₀ y t = 0) :
    HasDerivWithinAt (skorokhodReflect z₀ y) (max r 0) (Ici t) t := by
  have hdiff : Ici t \ {t} = Ioi t := by ext x; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff, Metric.tendsto_nhds] at hy ⊢; intro ε hε
  obtain ⟨δ, hδ, hslope⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hy (ε / 3) (by linarith)))
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with u hu
  have hut : 0 < u - t := sub_pos.mpr hu.1
  have hinc : ∀ v ∈ Icc t u,
      (r - ε / 3) * (v - t) ≤ y v - y t ∧ y v - y t ≤ (r + ε / 3) * (v - t) := fun v hv ↦ by
    rcases eq_or_lt_of_le hv.1 with rfl | hvt
    · simp
    · have hdv := hslope (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvt.le)]; linarith [hv.2, hu.2]) hvt
      rw [Real.dist_eq, slope_def_field] at hdv
      have hlt := abs_lt.mp hdv; have hvt_pos : 0 < v - t := sub_pos.mpr hvt
      exact ⟨((lt_div_iff₀ hvt_pos).mp (by linarith [hlt.1] : r - ε / 3 < _)).le,
        ((div_lt_iff₀ hvt_pos).mp (by linarith [hlt.2] : _ < r + ε / 3)).le⟩
  have hbdd_u := bddBelow_union_Icc (y t - (|r| + ε / 3) * (u - t)) ht hu.1.le hbdd fun v hv ↦ by
    have h1 := (hinc v hv).1
    have h2 : -(|r| + ε / 3) * (u - t) ≤ -(|r| + ε / 3) * (v - t) := by
      have hpos : 0 ≤ |r| + ε / 3 := by positivity
      have hvu : v - t ≤ u - t := sub_le_sub_right hv.2 t
      nlinarith
    linarith [mul_le_mul_of_nonneg_right (by linarith [neg_abs_le r] : -(|r| + ε / 3) ≤ r - ε / 3)
      (sub_nonneg.mpr hv.1)]
  have hZu_eq : skorokhodReflect z₀ y u =
      max (y u - y t) (sSup ((fun w ↦ y u - y (t + w)) '' Icc 0 (u - t))) := by
    have hadd := skorokhodReflect_add z₀ ht hut.le (by rwa [add_sub_cancel])
    rw [add_sub_cancel, hzero] at hadd
    rw [hadd, skorokhodReflect_eq_max_sSup 0 hut.le (bddBelow_shift hbdd_u ht (by linarith)),
      zero_add, add_sub_cancel]
    congr 2; ext x; constructor <;> (rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by ring⟩)
  have hZu_nn := skorokhodReflect_nonneg_of_bddBelow z₀ (ht.trans hu.1.le) hbdd_u
  have hZu_ge : (max r 0 - ε / 3) * (u - t) ≤ skorokhodReflect z₀ y u := by
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr]; nlinarith
    · rw [max_eq_left hr]
      linarith [show y u - y t ≤ skorokhodReflect z₀ y u from hZu_eq ▸ le_max_left _ _,
        (hinc u (right_mem_Icc.mpr hu.1.le)).1]
  have hZu_le : skorokhodReflect z₀ y u ≤ (max r 0 + 2 * (ε / 3)) * (u - t) := by
    rw [hZu_eq]
    refine max_le (by have := (hinc u (right_mem_Icc.mpr hu.1.le)).2; nlinarith [le_max_left r 0])
      (csSup_le ((nonempty_Icc.mpr hut.le).image _) fun _ ⟨w, hw, h⟩ ↦ h ▸ ?_)
    have := (hinc u (right_mem_Icc.mpr hu.1.le)).2
    have h2 := (hinc (t + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩).1
    rw [add_sub_cancel_left] at h2
    have h3 : r * (u - t - w) ≤ max r 0 * (u - t) :=
      (mul_le_mul_of_nonneg_right (le_max_left r 0) (by linarith [hw.2])).trans
        (mul_le_mul_of_nonneg_left (by linarith [hw.1]) (le_max_right r 0))
    nlinarith [hw.1, hw.2]
  rw [Real.dist_eq, slope_def_field, hzero, sub_zero]
  exact abs_lt.mpr ⟨by linarith [(le_div_iff₀ hut).mpr hZu_ge],
    by linarith [(div_le_iff₀ hut).mpr hZu_le]⟩

/-- Forward Skorokhod reflection ODE: if $y$ is bounded below on $[0, t]$ ($t \ge 0$) and has right
derivative $r$ at $t$, then `skorokhodReflect z₀ y` has right derivative
`if 0 < skorokhodReflect z₀ y t then r else max r 0` at $t$. -/
theorem hasDerivWithinAt_skorokhodReflect_Ici {z₀ t r : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hy : HasDerivWithinAt y r (Ici t) t) :
    HasDerivWithinAt (skorokhodReflect z₀ y)
      (if 0 < skorokhodReflect z₀ y t then r else max r 0) (Ici t) t := by
  by_cases hpos : 0 < skorokhodReflect z₀ y t
  · simp only [hpos, ↓reduceIte]; exact hasDerivWithinAt_skorokhodReflect_Ici_of_pos ht hbdd hy hpos
  · simp only [hpos, ↓reduceIte]
    exact hasDerivWithinAt_skorokhodReflect_Ici_of_eq_zero ht hbdd hy
      (le_antisymm (not_lt.mp hpos) (skorokhodReflect_nonneg_of_bddBelow z₀ ht hbdd))

/-- Forward right derivative of `skorokhodRegulator z₀ y`: $0$ when $Z(t) > 0$, and $\max(-r, 0)$
when $Z(t) = 0$. -/
theorem hasDerivWithinAt_skorokhodRegulator_Ici {z₀ t r : ℝ} {y : ℝ → ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hy : HasDerivWithinAt y r (Ici t) t) :
    HasDerivWithinAt (skorokhodRegulator z₀ y)
      (if 0 < skorokhodReflect z₀ y t then 0 else max (-r) 0) (Ici t) t := by
  have hsub := (hasDerivWithinAt_skorokhodReflect_Ici (z₀ := z₀) ht hbdd hy).sub
    ((hasDerivWithinAt_const t (Ici t) z₀).add hy)
  have hcongr : HasDerivWithinAt (skorokhodRegulator z₀ y)
      ((if 0 < skorokhodReflect z₀ y t then r else max r 0) - (0 + r)) (Ici t) t :=
    hsub.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, skorokhodReflect_apply]; ring)
      (by simp only [Pi.sub_apply, Pi.add_apply, skorokhodReflect_apply]; ring)
  convert hcongr using 1; split_ifs
  · ring
  · rcases le_total r 0 with hr | hr
    · rw [max_eq_left (by linarith), max_eq_right hr]; ring
    · rw [max_eq_right (by linarith), max_eq_left hr]; ring

/-- Two-sided derivative of `skorokhodRegulator z₀ y` is $0$ whenever $t > 0$, $Z(t) > 0$, and
$y$ is continuous at $t$. -/
theorem hasDerivAt_skorokhodRegulator_of_pos {z₀ t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hcont : ContinuousAt y t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    HasDerivAt (skorokhodRegulator z₀ y) 0 t :=
  (hasDerivAt_const t (skorokhodRegulator z₀ y t)).congr_of_eventuallyEq
    (skorokhodRegulator_eventuallyEq_nhds_of_pos ht hbdd hcont hpos)

/-- Two-sided derivative of `skorokhodReflect z₀ y` equals $r$ whenever $t > 0$, $Z(t) > 0$, and
$y$ has derivative $r$ at $t$. -/
theorem hasDerivAt_skorokhodReflect_of_pos {z₀ t r : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hbdd : BddBelow (y '' Icc 0 t)) (hy : HasDerivAt y r t)
    (hpos : 0 < skorokhodReflect z₀ y t) :
    HasDerivAt (skorokhodReflect z₀ y) r t := by
  have h := ((hasDerivAt_const t z₀).add hy).add
    (hasDerivAt_skorokhodRegulator_of_pos ht hbdd hy.continuousAt hpos)
  rw [zero_add, add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ skorokhodReflect_apply z₀ y u)

/-- Flat-off constancy on positive excursions: if $y$ is continuous on $[0, b]$ and $Z > 0$ on
$(a, b)$ ($0 \le a \le b$), then `skorokhodRegulator z₀ y` is constant on $[a, b]$. -/
theorem skorokhodRegulator_eq_of_pos_Ioo {z₀ a b : ℝ} {y : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc 0 b)) (hpos : ∀ s ∈ Ioo a b, 0 < skorokhodReflect z₀ y s) :
    skorokhodRegulator z₀ y b = skorokhodRegulator z₀ y a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hbdd := bddBelow_of_continuousOn_Icc hy
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (skorokhodRegulator z₀ y) (fun _ ↦ 0) hlt
      ((continuousOn_skorokhodRegulator z₀ hy).mono (Icc_subset_Icc_left ha)) fun s hs ↦
        hasDerivAt_skorokhodRegulator_of_pos (ha.trans_lt hs.1)
          (hbdd.mono (image_mono (Icc_subset_Icc_right hs.2.le)))
          (hy.continuousAt (Icc_mem_nhds (ha.trans_lt hs.1) hs.2)) (hpos s hs)
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

/-- Free increment identity on positive excursions: if $y$ is continuous on $[0, b]$ and $Z > 0$ on
$(a, b)$ ($0 \le a \le b$), then $Z(b) - Z(a) = y(b) - y(a)$. -/
theorem skorokhodReflect_sub_eq_of_pos_Ioo {z₀ a b : ℝ} {y : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc 0 b)) (hpos : ∀ s ∈ Ioo a b, 0 < skorokhodReflect z₀ y s) :
    skorokhodReflect z₀ y b - skorokhodReflect z₀ y a = y b - y a := by
  rw [skorokhodReflect_apply, skorokhodReflect_apply,
    skorokhodRegulator_eq_of_pos_Ioo ha hab hy hpos]
  ring

end ReflectionDerivatives

/-! ### Comparison and Uniqueness for Forward Skorokhod Right-Differential Equations -/

section ForwardSkorokhodRDE

/-- Comparison principle for continuous solutions of forward Skorokhod right-differential equations
on $[a, b]$ with arbitrary (not necessarily continuous) drift rates $r_1 \le r_2$. -/
theorem le_of_hasDerivWithinAt_skorokhod {x₁ x₂ r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₂_nn : ∀ t ∈ Ico a b, 0 ≤ x₂ t) (ha : x₁ a ≤ x₂ a)
    (hx₁_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt x₁ (if 0 < x₁ t then r₁ t else max (r₁ t) 0) (Ici t) t)
    (hx₂_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt x₂ (if 0 < x₂ t then r₂ t else max (r₂ t) 0) (Ici t) t)
    (hr : ∀ t ∈ Ico a b, r₁ t ≤ r₂ t) : ∀ ⦃t : ℝ⦄, t ∈ Icc a b → x₁ t ≤ x₂ t := by
  have hε_bound : ∀ ε > 0, ∀ t ∈ Icc a b, x₁ t ≤ x₂ t + ε * (t - a) := fun ε hε ↦ by
    let B : ℝ → ℝ := fun t ↦ x₂ t + ε * (t - a)
    refine image_le_of_deriv_right_lt_deriv_boundary' hx₁_cont hx₁_deriv (by simpa [B] using ha)
      (hx₂_cont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun t ht ↦ (hx₂_deriv t ht).add (by
        simpa using ((hasDerivWithinAt_id t (Ici t)).sub_const a).const_mul ε))
      fun t ht htie ↦ ?_
    rcases eq_or_lt_of_le ht.1 with hta | hat
    · have hxeq : x₁ t = x₂ t := by simpa [B, hta] using htie
      rw [hxeq]; split_ifs <;> linarith [hr t ht, max_le_max_right 0 (hr t ht)]
    · have hx₁_pos : 0 < x₁ t := by
        have : x₁ t = x₂ t + ε * (t - a) := htie
        linarith [hx₂_nn t ht, mul_pos hε (sub_pos.mpr hat)]
      simp only [hx₁_pos, ↓reduceIte]; split_ifs <;> linarith [le_max_left (r₂ t) 0, hr t ht]
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact ha
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h := hε_bound (δ / (t - a)) (div_pos hδ (sub_pos.mpr hat)) t ht
    rwa [div_mul_cancel₀ δ (sub_ne_zero.mpr hat.ne')] at h

/-- Uniqueness for nonnegative continuous solutions of forward Skorokhod right-differential
equations on $[a, b]$. -/
theorem eqOn_of_hasDerivWithinAt_skorokhod {x₁ x₂ r : ℝ → ℝ} {a b : ℝ}
    (hx₁_cont : ContinuousOn x₁ (Icc a b)) (hx₂_cont : ContinuousOn x₂ (Icc a b))
    (hx₁_nn : ∀ t ∈ Ico a b, 0 ≤ x₁ t) (hx₂_nn : ∀ t ∈ Ico a b, 0 ≤ x₂ t) (ha : x₁ a = x₂ a)
    (hx₁_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt x₁ (if 0 < x₁ t then r t else max (r t) 0) (Ici t) t)
    (hx₂_deriv : ∀ t ∈ Ico a b,
      HasDerivWithinAt x₂ (if 0 < x₂ t then r t else max (r t) 0) (Ici t) t) :
    EqOn x₁ x₂ (Icc a b) := fun _ ht ↦
  le_antisymm
    (le_of_hasDerivWithinAt_skorokhod hx₁_cont hx₂_cont hx₂_nn ha.le hx₁_deriv hx₂_deriv
      (fun _ _ ↦ le_rfl) ht)
    (le_of_hasDerivWithinAt_skorokhod hx₂_cont hx₁_cont hx₁_nn ha.ge hx₂_deriv hx₁_deriv
      (fun _ _ ↦ le_rfl) ht)

/-- Identification with `skorokhodReflect z₀ y` on $[0, T]$: every nonnegative continuous solution
of the forward Skorokhod right-differential equation driven by $y$ coincides with
`skorokhodReflect z₀ y` on $[0, T]$. -/
theorem eqOn_skorokhodReflect_of_hasDerivWithinAt {z₀ T : ℝ} {x y r : ℝ → ℝ} (hz₀ : 0 ≤ z₀)
    (hy0 : y 0 = 0) (hx0 : x 0 = z₀) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_nn : ∀ t ∈ Ico 0 T, 0 ≤ x t) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (r t) (Ici t) t)
    (hx_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt x (if 0 < x t then r t else max (r t) 0) (Ici t) t) :
    EqOn x (skorokhodReflect z₀ y) (Icc 0 T) := by
  have hbdd := bddBelow_of_continuousOn_Icc hy_cont
  exact eqOn_of_hasDerivWithinAt_skorokhod hx_cont (continuousOn_skorokhodReflect z₀ hy_cont)
    hx_nn (fun t ht ↦ skorokhodReflect_nonneg_of_bddBelow z₀ ht.1
      (hbdd.mono (image_mono (Icc_subset_Icc_right ht.2.le))))
    (hx0.trans (skorokhodReflect_zero hz₀ hy0).symm) hx_deriv
    (fun t ht ↦ hasDerivWithinAt_skorokhodReflect_Ici ht.1
      (hbdd.mono (image_mono (Icc_subset_Icc_right ht.2.le))) (hy_deriv t ht))

/-- Global half-line identification with `skorokhodReflect z₀ y` on $[0, \infty)$. -/
theorem eq_skorokhodReflect_of_hasDerivWithinAt_Ici {z₀ : ℝ} {x y r : ℝ → ℝ} (hz₀ : 0 ≤ z₀)
    (hy0 : y 0 = 0) (hx0 : x 0 = z₀) (hx_cont : ContinuousOn x (Ici 0))
    (hx_nn : ∀ t ≥ 0, 0 ≤ x t) (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (r t) (Ici t) t)
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x (if 0 < x t then r t else max (r t) 0) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) : x t = skorokhodReflect z₀ y t :=
  eqOn_skorokhodReflect_of_hasDerivWithinAt hz₀ hy0 hx0
    (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_nn s hs.1)
    (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1)
    (fun s hs ↦ hx_deriv s hs.1) (right_mem_Icc.mpr ht)

end ForwardSkorokhodRDE

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete piecewise-linear non-vacuity witness on $[0, 2]$ ($y(t) = -t$ on $[0, 1]$ and
$y(t) = t - 2$ on $[1, 2]$, $z_0 = 0$): `skorokhodReflect 0 y` vanishes on $[0, 1]$, equals
$t - 1$ on $[1, 2]$, has right derivative $0 = \max(-1, 0)$ at $t = 0$, right derivative
$1 = \max(1, 0)$ at $t = 1$, and two-sided derivative $1$ at $t = 3/2$. -/
theorem exists_skorokhodReflect_piecewiseLinear_witness :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 2) ∧ y 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, skorokhodReflect 0 y t = 0) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, skorokhodReflect 0 y t = t - 1) ∧
      HasDerivWithinAt (skorokhodReflect 0 y) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (skorokhodReflect 0 y) 1 (Ici 1) 1 ∧
      HasDerivAt (skorokhodReflect 0 y) 1 (3 / 2) := by
  let y : ℝ → ℝ := fun t ↦ if t ≤ 1 then -t else t - 2
  have hy_val : ∀ t, y t = |t - 1| - 1 := fun t ↦ by
    dsimp [y]; split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring
  have hy_cont : Continuous y :=
    (funext hy_val ▸ (continuous_id.sub continuous_const).abs.sub continuous_const)
  have hy_le1 : ∀ t ∈ Icc (0 : ℝ) 1, skorokhodReflect 0 y t = 0 := fun t ht ↦ by
    have hb : BddBelow (y '' Icc 0 t) :=
      ⟨-t, fun _ ⟨s, hs, h⟩ ↦ h ▸ by simp [y, hs.2.trans ht.2, hs.2]⟩
    have hinf : sInf (y '' Icc 0 t) = -t :=
      le_antisymm (csInf_le hb ⟨t, right_mem_Icc.mpr ht.1, by simp [y, ht.2]⟩)
        (le_csInf ((nonempty_Icc.mpr ht.1).image y) fun _ ⟨s, hs, h⟩ ↦ h ▸ by
          simp [y, hs.2.trans ht.2, hs.2])
    rw [skorokhodReflect_eq_max_sub_sInf, hinf, zero_add]; simp [y, ht.2, ht.1]
  have hy_ge1 : ∀ t ∈ Icc (1 : ℝ) 2, skorokhodReflect 0 y t = t - 1 := fun t ht ↦ by
    have hb : BddBelow (y '' Icc 0 t) :=
      ⟨-1, fun _ ⟨s, _, h⟩ ↦ h ▸ by rw [hy_val]; linarith [abs_nonneg (s - 1)]⟩
    have hinf : sInf (y '' Icc 0 t) = -1 :=
      le_antisymm (csInf_le hb ⟨1, ⟨zero_le_one, ht.1⟩, by simp [y]⟩)
        (le_csInf ((nonempty_Icc.mpr (zero_le_one.trans ht.1)).image y) fun _ ⟨s, _, h⟩ ↦ h ▸ by
          rw [hy_val]; linarith [abs_nonneg (s - 1)])
    have hyt : y t = t - 2 := by rw [hy_val, abs_of_nonneg (sub_nonneg.mpr ht.1)]; ring
    rw [skorokhodReflect_eq_max_sub_sInf, hinf, hyt, zero_add]
    exact (max_eq_right (by linarith)).trans (by ring)
  have hd0 : HasDerivWithinAt y (-1) (Ici 0) 0 :=
    ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).neg).congr_of_eventuallyEq
      (by filter_upwards [Ico_mem_nhdsGE zero_lt_one] with s hs; simp [y, hs.2.le]) (by simp [y])
  have hd1 : HasDerivWithinAt y 1 (Ici 1) 1 :=
    ((hasDerivWithinAt_id (1 : ℝ) (Ici 1)).sub_const 2).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : 1 ≤ s)
          dsimp only [id]; rw [hy_val, abs_of_nonneg (sub_nonneg.mpr hs)]; ring)
      (by simp [y]; norm_num)
  have hd32 : HasDerivAt y 1 (3 / 2) :=
    ((hasDerivAt_id ((3 : ℝ) / 2)).sub_const 2).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)] with s (hs : 1 < s)
          simp [y, not_le.mpr hs])
  have hZ0 : HasDerivWithinAt (skorokhodReflect 0 y) 0 (Ici 0) 0 := by
    have h := hasDerivWithinAt_skorokhodReflect_Ici (z₀ := 0) le_rfl
      (bddBelow_of_continuousOn_Icc hy_cont.continuousOn) hd0
    rw [hy_le1 0 ⟨le_rfl, zero_le_one⟩] at h; simpa using h
  have hZ1 : HasDerivWithinAt (skorokhodReflect 0 y) 1 (Ici 1) 1 := by
    have h := hasDerivWithinAt_skorokhodReflect_Ici (z₀ := 0) zero_le_one
      (bddBelow_of_continuousOn_Icc hy_cont.continuousOn) hd1
    rw [hy_le1 1 ⟨zero_le_one, le_rfl⟩] at h; simpa using h
  have hZ32 : HasDerivAt (skorokhodReflect 0 y) 1 (3 / 2) :=
    hasDerivAt_skorokhodReflect_of_pos (by norm_num)
      (bddBelow_of_continuousOn_Icc hy_cont.continuousOn) hd32
      (by rw [hy_ge1 (3 / 2) ⟨by norm_num, by norm_num⟩]; norm_num)
  exact ⟨y, hy_cont.continuousOn, by simp [y], hy_le1, hy_ge1, hZ0, hZ1, hZ32⟩

end NonVacuity

end ProbabilityTheory

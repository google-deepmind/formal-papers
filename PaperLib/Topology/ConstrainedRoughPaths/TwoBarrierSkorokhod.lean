module

public import PaperLib.Topology.ConstrainedRoughPaths.Skorokhod
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Two-Barrier Skorokhod Reflection on Compact Intervals and Half-Lines

This module develops the deterministic one-dimensional two-barrier Skorokhod reflection problem on
a non-degenerate compact state interval $[\alpha, \beta]$ ($\alpha < \beta$) over compact time
intervals $[a, b]$ ($a \le b$) and the non-negative half-line $\mathbb{R}_{\ge 0}$, together with
sharp $(1, 2)$-Lipschitz uniform stability bounds, full regulator uniqueness, global half-line
Stieltjes boundary-support integrals, and filtration adaptedness preservation.

## Main declarations

- `RoughPath.IsTwoBarrierSkorokhodOn`: predicate characterizing solutions $(z, \ell^+, \ell^-)$ to
  the two-barrier Skorokhod problem on $[\alpha, \beta]$ over $[a, b]$ with instantaneous initial
  projection $\ell^+_a = \max(0, \alpha - x_a)$ and $\ell^-_a = \max(0, x_a - \beta)$.
- `RoughPath.IsTwoBarrierSkorokhodOn.abs_net_regulator_sub_le`,
  `RoughPath.IsTwoBarrierSkorokhodOn.abs_reflect_sub_le`: sharp $1$-Lipschitz net-regulator bound
  and $2$-Lipschitz reflected-path bound in the uniform norm over $[a, t]$.
- `RoughPath.IsTwoBarrierSkorokhodOn.eq_of_continuousOn`: full uniqueness of continuous solutions
  $(z, \ell^+, \ell^-)$ on $[a, b]$ when $\alpha < \beta$.
- `RoughPath.twoBarrierReflectOn`, `RoughPath.twoBarrierRegPosOn`,
  `RoughPath.twoBarrierRegNegOn`: canonical two-barrier reflected path and lower/upper boundary
  regulators on $[a, b]$.
- `RoughPath.twoBarrierReflect`, `RoughPath.twoBarrierRegPos`, `RoughPath.twoBarrierRegNeg`,
  `RoughPath.twoBarrierStieltjesPos`, `RoughPath.twoBarrierStieltjesNeg`: global half-line
  reflection operators on $\mathbb{R}_{\ge 0}$ and bundled `StieltjesFunction ℝ≥0` regulators.
- `RoughPath.setIntegral_comp_twoBarrierReflect_pos`,
  `RoughPath.setIntegral_comp_twoBarrierReflect_neg`,
  `RoughPath.setIntegral_indicator_singleton_twoBarrierReflect_pos`,
  `RoughPath.setIntegral_indicator_singleton_twoBarrierReflect_neg`: exact Stieltjes
  boundary-support integral identities on $(0, T]$.
- `RoughPath.StronglyAdapted.twoBarrierReflect`,
  `RoughPath.StronglyAdapted.twoBarrierRegPos`,
  `RoughPath.StronglyAdapted.twoBarrierRegNeg`: preservation of `MeasureTheory.StronglyAdapted`
  for continuous processes indexed by $\mathbb{R}_{\ge 0}$.

## Source correspondence

- `RoughPath.IsTwoBarrierSkorokhodOn`,
  `RoughPath.twoBarrierReflectOn`, `RoughPath.twoBarrierReflect`,
  `RoughPath.twoBarrierStieltjesPos`, `RoughPath.setIntegral_comp_twoBarrierReflect_pos`,
  `RoughPath.StronglyAdapted.twoBarrierReflect`
- `RoughPath.IsTwoBarrierSkorokhodOn`,
  `RoughPath.isTwoBarrierSkorokhodOn_def`, `RoughPath.isTwoBarrierSkorokhodOn_iff`
-
  `RoughPath.IsTwoBarrierSkorokhodOn.abs_net_regulator_sub_le`,
  `RoughPath.IsTwoBarrierSkorokhodOn.abs_reflect_sub_le`,
  `RoughPath.IsTwoBarrierSkorokhodOn.abs_net_regulator_sub_le_sSup`,
  `RoughPath.IsTwoBarrierSkorokhodOn.abs_reflect_sub_le_sSup`,
  `RoughPath.IsTwoBarrierSkorokhodOn.eq_of_continuousOn`
-
  `RoughPath.exists_isTwoBarrierSkorokhodOn`, `RoughPath.twoBarrierRegPosOn`,
  `RoughPath.twoBarrierRegNegOn`, `RoughPath.twoBarrierReflectOn`,
  `RoughPath.twoBarrierReflectOn_def`, `RoughPath.continuousOn_twoBarrierRegPosOn`,
  `RoughPath.continuousOn_twoBarrierRegNegOn`, `RoughPath.continuousOn_twoBarrierReflectOn`,
  `RoughPath.isTwoBarrierSkorokhodOn_twoBarrierReflectOn`,
  `RoughPath.IsTwoBarrierSkorokhodOn.eq_twoBarrierReflectOn`,
  `RoughPath.IsTwoBarrierSkorokhodOn.eq_twoBarrierRegPosOn`,
  `RoughPath.IsTwoBarrierSkorokhodOn.eq_twoBarrierRegNegOn`,
  `RoughPath.twoBarrierReflectOn_eq_of_le`, `RoughPath.twoBarrierRegPosOn_eq_of_le`,
  `RoughPath.twoBarrierRegNegOn_eq_of_le`, `RoughPath.abs_twoBarrierNetRegOn_sub_le`,
  `RoughPath.abs_twoBarrierReflectOn_sub_le`, `RoughPath.twoBarrierReflectOn_eq_mirror`,
  `RoughPath.twoBarrierRegPosOn_eq_mirror`, `RoughPath.twoBarrierRegNegOn_eq_mirror`,
  `RoughPath.tendstoUniformlyOn_twoBarrierReflectOn`,
  `RoughPath.tendstoUniformlyOn_twoBarrierRegPosOn`,
  `RoughPath.tendstoUniformlyOn_twoBarrierRegNegOn`, `RoughPath.twoBarrierRegPos`,
  `RoughPath.twoBarrierRegNeg`, `RoughPath.twoBarrierReflect`,
  `RoughPath.twoBarrierReflect_eq_twoBarrierReflectOn`, `RoughPath.continuous_twoBarrierReflect`,
  `RoughPath.monotone_twoBarrierRegPos`, `RoughPath.monotone_twoBarrierRegNeg`,
  `RoughPath.twoBarrierReflect_mem_Icc`, `RoughPath.abs_twoBarrierNetReg_sub_le`,
  `RoughPath.abs_twoBarrierReflect_sub_le`, `RoughPath.exists_isTwoBarrierSkorokhodOn_both_pos`,
  `RoughPath.not_isTwoBarrierSkorokhodOn_of_lt`, `RoughPath.exists_not_isTwoBarrierSkorokhodOn`
-
  `RoughPath.twoBarrierStieltjesPos`, `RoughPath.twoBarrierStieltjesNeg`,
  `RoughPath.measure_singleton_twoBarrierStieltjesPos`,
  `RoughPath.measure_singleton_twoBarrierStieltjesNeg`,
  `RoughPath.ae_eq_alpha_twoBarrierStieltjesPos`, `RoughPath.ae_eq_beta_twoBarrierStieltjesNeg`,
  `RoughPath.integrableOn_comp_twoBarrierReflect_pos`,
  `RoughPath.integrableOn_comp_twoBarrierReflect_neg`,
  `RoughPath.setIntegral_comp_twoBarrierReflect_pos`,
  `RoughPath.setIntegral_comp_twoBarrierReflect_neg`,
  `RoughPath.setIntegral_indicator_singleton_twoBarrierReflect_pos`,
  `RoughPath.setIntegral_indicator_singleton_twoBarrierReflect_neg`,
  `RoughPath.StronglyAdapted.twoBarrierRegPos`, `RoughPath.StronglyAdapted.twoBarrierRegNeg`,
  `RoughPath.StronglyAdapted.twoBarrierReflect`

## References

* Justin Gwee, Mihail Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*,
  arXiv:2509.09835 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace RoughPath

/-! ### Solution Predicate, Elementary Pointwise API, Restriction, and Gluing -/

/-- Predicate asserting that $(z, \ell^+, \ell^-)$ solves the deterministic one-dimensional
two-barrier Skorokhod reflection problem on $[\alpha, \beta]$ driven by $x$ over $[a, b]$:
$z_t = x_t + \ell^+_t - \ell^-_t$ and $z_t \in [\alpha, \beta]$ for all $t \in [a, b]$,
$\ell^+_a = \max(0, \alpha - x_a)$ and $\ell^-_a = \max(0, x_a - \beta)$, both $\ell^+$ and
$\ell^-$ are monotone non-decreasing on $[a, b]$, $\ell^+$ is constant on every subinterval
$[s, t] \subseteq [a, b]$ where $z > \alpha$, and $\ell^-$ is constant on every subinterval
$[s, t] \subseteq [a, b]$ where $z < \beta$. -/
def IsTwoBarrierSkorokhodOn (x z ℓPos ℓNeg : ℝ → ℝ) (α β a b : ℝ) : Prop :=
  (∀ t ∈ Set.Icc a b, z t = x t + ℓPos t - ℓNeg t) ∧
    (∀ t ∈ Set.Icc a b, z t ∈ Set.Icc α β) ∧
    ℓPos a = max 0 (α - x a) ∧
    ℓNeg a = max 0 (x a - β) ∧
    MonotoneOn ℓPos (Set.Icc a b) ∧
    MonotoneOn ℓNeg (Set.Icc a b) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      (∀ u ∈ Set.Icc s t, α < z u) → ℓPos t = ℓPos s) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      (∀ u ∈ Set.Icc s t, z u < β) → ℓNeg t = ℓNeg s)

/-- Definitional equality unfolding `RoughPath.IsTwoBarrierSkorokhodOn`. -/
theorem isTwoBarrierSkorokhodOn_def (x z ℓPos ℓNeg : ℝ → ℝ) (α β a b : ℝ) :
    IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b =
      ((∀ t ∈ Set.Icc a b, z t = x t + ℓPos t - ℓNeg t) ∧
        (∀ t ∈ Set.Icc a b, z t ∈ Set.Icc α β) ∧
        ℓPos a = max 0 (α - x a) ∧ ℓNeg a = max 0 (x a - β) ∧
        MonotoneOn ℓPos (Set.Icc a b) ∧ MonotoneOn ℓNeg (Set.Icc a b) ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, α < z u) → ℓPos t = ℓPos s) ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, z u < β) → ℓNeg t = ℓNeg s)) := rfl

/-- Characterization of `RoughPath.IsTwoBarrierSkorokhodOn`. -/
@[simp, grind =]
theorem isTwoBarrierSkorokhodOn_iff (x z ℓPos ℓNeg : ℝ → ℝ) (α β a b : ℝ) :
    IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b ↔
      (∀ t ∈ Set.Icc a b, z t = x t + ℓPos t - ℓNeg t) ∧
        (∀ t ∈ Set.Icc a b, z t ∈ Set.Icc α β) ∧
        ℓPos a = max 0 (α - x a) ∧ ℓNeg a = max 0 (x a - β) ∧
        MonotoneOn ℓPos (Set.Icc a b) ∧ MonotoneOn ℓNeg (Set.Icc a b) ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, α < z u) → ℓPos t = ℓPos s) ∧
        (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
          (∀ u ∈ Set.Icc s t, z u < β) → ℓNeg t = ℓNeg s) := Iff.rfl

private lemma clamp_eq_add_max_sub_max {α β y : ℝ} (hαβ : α ≤ β) :
    y + max 0 (α - y) - max 0 (y - β) = min β (max α y) := by
  rcases lt_or_ge y α with hyα | hαy
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left hyα.le,
      min_eq_right hαβ]; ring
  · rcases le_or_gt y β with hyβ | hβy
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right hαy,
        min_eq_right hyβ]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right hαy,
        min_eq_left hβy.le]; ring

private lemma abs_initial_net_sub_le {α β y₁ y₂ : ℝ} (hαβ : α ≤ β) :
    |(max 0 (α - y₁) - max 0 (y₁ - β)) - (max 0 (α - y₂) - max 0 (y₂ - β))| ≤ |y₁ - y₂| := by
  have hclamp : ∀ u v : ℝ, u ≤ v → |(min β (max α u) - u) - (min β (max α v) - v)| ≤ |u - v| :=
    fun u v huv ↦ by
      have hmax := max_le_max_left α huv
      have hmin := min_le_min_left β hmax
      have hm1 : max α v - max α u ≤ v - u := by
        have h := max_sub_max_le_max α v α u
        rwa [sub_self, max_eq_right (sub_nonneg.mpr huv)] at h
      have hm2 : min β (max α v) - min β (max α u) ≤ max α v - max α u := by
        rcases le_total β (max α u) with hbu | hub
        · rw [min_eq_left hbu, min_eq_left (hbu.trans hmax)]; linarith
        · rcases le_total β (max α v) with hbv | hvb
          · rw [min_eq_right hub, min_eq_left hbv]; linarith
          · rw [min_eq_right hub, min_eq_right hvb]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  rw [show max 0 (α - y₁) - max 0 (y₁ - β) = min β (max α y₁) - y₁ by
      linarith [clamp_eq_add_max_sub_max (y := y₁) hαβ],
    show max 0 (α - y₂) - max 0 (y₂ - β) = min β (max α y₂) - y₂ by
      linarith [clamp_eq_add_max_sub_max (y := y₂) hαβ]]
  rcases le_total y₁ y₂ with h12 | h21
  · exact hclamp y₁ y₂ h12
  · rw [abs_sub_comm, abs_sub_comm y₁ y₂]; exact hclamp y₂ y₁ h21

/-- At the initial time `a`, any two-barrier Skorokhod solution on $[a, b]$ ($a \le b$,
$\alpha \le \beta$) equals the nearest-point projection $\min(\beta, \max(\alpha, x_a))$. -/
theorem IsTwoBarrierSkorokhodOn.z_left_eq {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b) (hαβ : α ≤ β) (hab : a ≤ b) :
    z a = min β (max α (x a)) := by
  rw [hsol.1 a ⟨le_rfl, hab⟩, hsol.2.2.1, hsol.2.2.2.1, clamp_eq_add_max_sub_max hαβ]

/-- Non-negativity of the lower regulator $\ell^+$ on $[a, b]$. -/
theorem IsTwoBarrierSkorokhodOn.nonneg_ℓPos {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b t : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b) (ht : t ∈ Set.Icc a b) :
    0 ≤ ℓPos t :=
  (le_max_left 0 _).trans (hsol.2.2.1 ▸ hsol.2.2.2.2.1 ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Non-negativity of the upper regulator $\ell^-$ on $[a, b]$. -/
theorem IsTwoBarrierSkorokhodOn.nonneg_ℓNeg {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b t : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b) (ht : t ∈ Set.Icc a b) :
    0 ≤ ℓNeg t :=
  (le_max_left 0 _).trans (hsol.2.2.2.1 ▸ hsol.2.2.2.2.2.1 ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- When $x_a \in [\alpha, \beta]$, both boundary regulators vanish at time $a$. -/
theorem IsTwoBarrierSkorokhodOn.ℓPos_left_eq_zero_and_ℓNeg_left_eq_zero
    {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b) (hxa : x a ∈ Set.Icc α β) :
    ℓPos a = 0 ∧ ℓNeg a = 0 := by
  rw [hsol.2.2.1, hsol.2.2.2.1]
  exact ⟨max_eq_left (by linarith [hxa.1]), max_eq_left (by linarith [hxa.2])⟩

/-- Restricting a two-barrier Skorokhod solution from $[a, c]$ to $[a, b]$ ($b \le c$). -/
theorem IsTwoBarrierSkorokhodOn.mono_right {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b c : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a c) (hbc : b ≤ c) :
    IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b := by
  have hsub : Set.Icc a b ⊆ Set.Icc a c := Set.Icc_subset_Icc_right hbc
  rcases hsol with ⟨heq, hmem, hpa, hna, hmp, hmn, hfp, hfn⟩
  exact ⟨fun t ht ↦ heq t (hsub ht), fun t ht ↦ hmem t (hsub ht), hpa, hna,
    hmp.mono hsub, hmn.mono hsub, fun s t hs ht hst hgt ↦ hfp (hsub hs) (hsub ht) hst hgt,
    fun s t hs ht hst hlt ↦ hfn (hsub hs) (hsub ht) hst hlt⟩

/-- Mirror reflection symmetry across the midpoint of $[\alpha, \beta]$. -/
theorem IsTwoBarrierSkorokhodOn.of_mirror {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b : ℝ}
    (hsol : IsTwoBarrierSkorokhodOn (fun t ↦ α + β - x t) z ℓPos ℓNeg α β a b) :
    IsTwoBarrierSkorokhodOn x (fun t ↦ α + β - z t) ℓNeg ℓPos α β a b := by
  rcases hsol with ⟨heq, hmem, hpa, hna, hmp, hmn, hfp, hfn⟩
  refine ⟨fun t ht ↦ by linarith [heq t ht], fun t ht ↦ ?_, ?_, ?_, hmn, hmp,
    fun s t hs ht hst hgt ↦ hfn hs ht hst fun u hu ↦ by linarith [hgt u hu],
    fun s t hs ht hst hlt ↦ hfp hs ht hst fun u hu ↦ by linarith [hlt u hu]⟩
  · obtain ⟨h1, h2⟩ := hmem t ht; exact ⟨by linarith, by linarith⟩
  · rw [hna]; congr 1; ring
  · rw [hpa]; congr 1; ring

private lemma monotoneOn_glue {a b c : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Set.Icc a b)) (hg : MonotoneOn g (Set.Icc b c))
    (hgnn : ∀ t ∈ Set.Icc b c, 0 ≤ g t) :
    MonotoneOn (fun t ↦ if t ≤ b then f t else f b + g t) (Set.Icc a c) := by
  intro s hs t ht hst; dsimp only
  by_cases hsb : s ≤ b <;> by_cases htb : t ≤ b
  · rw [ite_eq_left hsb, ite_eq_left htb]; exact hf ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩ hst
  · rw [ite_eq_left hsb, ite_eq_right htb]
    linarith [hf ⟨hs.1, hsb⟩ ⟨hab, le_rfl⟩ hsb, hgnn t ⟨le_of_not_ge htb, ht.2⟩]
  · exfalso; linarith
  · rw [ite_eq_right hsb, ite_eq_right htb]
    linarith [hg ⟨le_of_not_ge hsb, hs.2⟩ ⟨le_of_not_ge htb, ht.2⟩ hst]

private lemma flatOn_glue {a b c : ℝ} {f g : ℝ → ℝ} {P : ℝ → Prop}
    (hab : a ≤ b) (hbc : b ≤ c) (hgb : g b = 0)
    (hf : ∀ ⦃s t⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t → (∀ u ∈ Set.Icc s t, P u) → f t = f s)
    (hg : ∀ ⦃s t⦄, s ∈ Set.Icc b c → t ∈ Set.Icc b c → s ≤ t →
      (∀ u ∈ Set.Icc s t, P u) → g t = g s) :
    ∀ ⦃s t⦄, s ∈ Set.Icc a c → t ∈ Set.Icc a c → s ≤ t → (∀ u ∈ Set.Icc s t, P u) →
      (if t ≤ b then f t else f b + g t) = (if s ≤ b then f s else f b + g s) := by
  intro s t hs ht hst hP
  by_cases hsb : s ≤ b <;> by_cases htb : t ≤ b
  · rw [ite_eq_left htb, ite_eq_left hsb]
    exact hf ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩ hst hP
  · rw [ite_eq_right htb, ite_eq_left hsb]
    have h1 := hf ⟨hs.1, hsb⟩ ⟨hab, le_rfl⟩ hsb fun u hu ↦
      hP u ⟨hu.1, hu.2.trans (le_of_not_ge htb)⟩
    have h2 := hg ⟨le_rfl, hbc⟩ ⟨le_of_not_ge htb, ht.2⟩ (le_of_not_ge htb)
      fun u hu ↦ hP u ⟨hsb.trans hu.1, hu.2⟩
    linarith
  · exfalso; linarith
  · rw [ite_eq_right htb, ite_eq_right hsb]
    linarith [hg ⟨le_of_not_ge hsb, hs.2⟩ ⟨le_of_not_ge htb, ht.2⟩ hst hP]

/-- Piecewise gluing of two-barrier Skorokhod solutions across an intermediate time $b \in [a, c]$.
-/
theorem IsTwoBarrierSkorokhodOn.glue {x z ℓPos ℓNeg z' ℓPos' ℓNeg' : ℝ → ℝ} {α β a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hsol₁ : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn (fun t ↦ z b + (x t - x b)) z' ℓPos' ℓNeg' α β b c) :
    IsTwoBarrierSkorokhodOn x
      (fun t ↦ if t ≤ b then z t else z' t)
      (fun t ↦ if t ≤ b then ℓPos t else ℓPos b + ℓPos' t)
      (fun t ↦ if t ≤ b then ℓNeg t else ℓNeg b + ℓNeg' t) α β a c := by
  have hzb_mem := hsol₁.2.1 b ⟨hab, le_rfl⟩
  have hαβ : α ≤ β := hzb_mem.1.trans hzb_mem.2
  obtain ⟨hpos'b, hneg'b⟩ := hsol₂.ℓPos_left_eq_zero_and_ℓNeg_left_eq_zero (by simpa using hzb_mem)
  have hz'b : z' b = z b := by
    rw [hsol₂.z_left_eq hαβ hbc]; simp [max_eq_right hzb_mem.1, min_eq_right hzb_mem.2]
  have hz_eval : ∀ u ∈ Set.Icc b c, (if u ≤ b then z u else z' u) = z' u := fun u hu ↦ by
    by_cases hub : u ≤ b
    · rw [ite_eq_left hub, le_antisymm hub hu.1, hz'b]
    · rw [ite_eq_right hub]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, by simp [hab, hsol₁.2.2.1], by simp [hab, hsol₁.2.2.2.1],
    monotoneOn_glue hab hsol₁.2.2.2.2.1 hsol₂.2.2.2.2.1 (fun _ ht ↦ hsol₂.nonneg_ℓPos ht),
    monotoneOn_glue hab hsol₁.2.2.2.2.2.1 hsol₂.2.2.2.2.2.1 (fun _ ht ↦ hsol₂.nonneg_ℓNeg ht),
    fun s t hs ht hst hgt ↦ flatOn_glue hab hbc hpos'b
      (fun u v hu hv huv hP ↦ hsol₁.2.2.2.2.2.2.1 hu hv huv fun w hw ↦ by
        simpa [ite_eq_left (hw.2.trans hv.2)] using hP w hw)
      (fun u v hu hv huv hP ↦ hsol₂.2.2.2.2.2.2.1 hu hv huv fun w hw ↦ by
        rw [← hz_eval w ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩]; exact hP w hw) hs ht hst hgt,
    fun s t hs ht hst hlt ↦ flatOn_glue hab hbc hneg'b
      (fun u v hu hv huv hP ↦ hsol₁.2.2.2.2.2.2.2 hu hv huv fun w hw ↦ by
        simpa [ite_eq_left (hw.2.trans hv.2)] using hP w hw)
      (fun u v hu hv huv hP ↦ hsol₂.2.2.2.2.2.2.2 hu hv huv fun w hw ↦ by
        rw [← hz_eval w ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩]; exact hP w hw) hs ht hst hlt⟩
  · dsimp only; by_cases htb : t ≤ b
    · rw [ite_eq_left htb, ite_eq_left htb, ite_eq_left htb]; exact hsol₁.1 t ⟨ht.1, htb⟩
    · rw [ite_eq_right htb, ite_eq_right htb, ite_eq_right htb]
      linarith [hsol₁.1 b ⟨hab, le_rfl⟩, hsol₂.1 t ⟨le_of_not_ge htb, ht.2⟩]
  · dsimp only; by_cases htb : t ≤ b
    · rw [ite_eq_left htb]; exact hsol₁.2.1 t ⟨ht.1, htb⟩
    · rw [ite_eq_right htb]; exact hsol₂.2.1 t ⟨le_of_not_ge htb, ht.2⟩

/-- One-barrier specialization at the lower barrier $\alpha$. -/
theorem isTwoBarrierSkorokhodOn_of_skorokhodReflect_le {x : ℝ → ℝ} {α β a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b, α + skorokhodReflect a (fun s ↦ x s - α) t ≤ β) :
    IsTwoBarrierSkorokhodOn x (fun t ↦ α + skorokhodReflect a (fun s ↦ x s - α) t)
      (skorokhodRegulator a (fun s ↦ x s - α)) (fun _ ↦ 0) α β a b := by
  have hxα : ContinuousOn (fun s ↦ x s - α) (Set.Icc a b) := hx.sub continuousOn_const
  obtain ⟨heq, hnonneg, _, hmono, _, hflat⟩ := isSkorokhodSolutionOn_skorokhodReflect hxα
  refine ⟨fun t ht ↦ by linarith [heq t ht], fun t ht ↦ ⟨by linarith [hnonneg t ht], hle t ht⟩,
    by rw [skorokhodRegulator_self]; congr 1; ring, ?_, hmono, monotoneOn_const,
    fun s t hs ht hst hgt ↦ hflat hs ht hst fun u hu ↦ by linarith [hgt u hu],
    fun _ _ _ _ _ _ ↦ rfl⟩
  have hinit := hle a ⟨le_rfl, hab⟩
  rw [skorokhodReflect_self] at hinit
  exact (max_eq_left (by linarith [le_max_right 0 (x a - α)])).symm

/-! ### Sharp Uniform Lipschitz Bounds and Full Uniqueness -/

private lemma net_regulator_sub_le_of_continuousOn
    {x₁ z₁ ℓ₁Pos ℓ₁Neg x₂ z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t C : ℝ}
    (hsol₁ : IsTwoBarrierSkorokhodOn x₁ z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x₂ z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hC : ∀ s ∈ Set.Icc a t, |x₁ s - x₂ s| ≤ C) :
    (ℓ₁Pos t - ℓ₁Neg t) - (ℓ₂Pos t - ℓ₂Neg t) ≤ C := by
  by_contra hgt; push Not at hgt
  have hαβ : α ≤ β :=
    (hsol₁.2.1 a ⟨le_rfl, ht.1.trans ht.2⟩).1.trans (hsol₁.2.1 a ⟨le_rfl, ht.1.trans ht.2⟩).2
  let Δ : ℝ → ℝ := fun s ↦ (ℓ₁Pos s - ℓ₁Neg s) - (ℓ₂Pos s - ℓ₂Neg s)
  have hΔ_cont : ContinuousOn Δ (Set.Icc a b) := (hℓ₁Pos.sub hℓ₁Neg).sub (hℓ₂Pos.sub hℓ₂Neg)
  have hΔa_le : Δ a ≤ C := by
    have hinit : |Δ a| ≤ |x₁ a - x₂ a| := by
      dsimp [Δ]; rw [hsol₁.2.2.1, hsol₁.2.2.2.1, hsol₂.2.2.1, hsol₂.2.2.2.1]
      exact abs_initial_net_sub_le hαβ
    exact (le_abs_self _).trans (hinit.trans (hC a ⟨le_rfl, ht.1⟩))
  let S : Set ℝ := {s ∈ Set.Icc a t | Δ s ≤ C}
  have hclosed : IsClosed S :=
    (hΔ_cont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hbddS : BddAbove S := ⟨t, fun _ hu ↦ hu.1.2⟩
  have hs₀_mem := hclosed.csSup_mem ⟨a, ⟨⟨le_rfl, ht.1⟩, hΔa_le⟩⟩ hbddS
  set s₀ := sSup S
  have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ hgt.not_ge (heq ▸ hs₀_mem.2)
  obtain ⟨δ, hδ, hδΔ⟩ := Metric.continuousWithinAt_iff.mp
    (hΔ_cont s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht.2⟩) (Δ t - C) (by linarith)
  set s₁ := min t (s₀ + δ / 2)
  have hs₀_lt_s₁ : s₀ < s₁ := lt_min hs₀_lt_t (by linarith)
  have hs₁_ab : s₁ ∈ Set.Icc a b := ⟨hs₀_mem.1.1.trans hs₀_lt_s₁.le, (min_le_left _ _).trans ht.2⟩
  have hΔs₁_close := hδΔ hs₁_ab
    (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_right t (s₀ + δ / 2)])
  have hgt_on : ∀ u ∈ Set.Icc s₁ t, C < Δ u := fun u hu ↦ by
    by_contra hle_C; push Not at hle_C
    linarith [hu.1, le_csSup hbddS ⟨⟨hs₁_ab.1.trans hu.1, hu.2⟩, hle_C⟩]
  have hz_lt_on : ∀ u ∈ Set.Icc s₁ t, z₂ u < z₁ u := fun u hu ↦ by
    have hu_ab : u ∈ Set.Icc a b := ⟨hs₁_ab.1.trans hu.1, hu.2.trans ht.2⟩
    have hx_diff := (abs_le.mp (hC u ⟨hs₁_ab.1.trans hu.1, hu.2⟩)).1
    have hΔu := hgt_on u hu; dsimp [Δ] at hΔu
    linarith [hsol₁.1 u hu_ab, hsol₂.1 u hu_ab]
  have hpos₁_eq := hsol₁.2.2.2.2.2.2.1 hs₁_ab ht (min_le_left _ _) fun u hu ↦
    (hsol₂.2.1 u ⟨hs₁_ab.1.trans hu.1, hu.2.trans ht.2⟩).1.trans_lt (hz_lt_on u hu)
  have hneg₂_eq := hsol₂.2.2.2.2.2.2.2 hs₁_ab ht (min_le_left _ _) fun u hu ↦
    (hz_lt_on u hu).trans_le (hsol₁.2.1 u ⟨hs₁_ab.1.trans hu.1, hu.2.trans ht.2⟩).2
  have hneg₁_mono := hsol₁.2.2.2.2.2.1 hs₁_ab ht (min_le_left _ _)
  have hpos₂_mono := hsol₂.2.2.2.2.1 hs₁_ab ht (min_le_left _ _)
  rw [Real.dist_eq] at hΔs₁_close
  have h1 := (abs_lt.mp hΔs₁_close).2
  dsimp [Δ] at h1 hs₀_mem
  linarith [hs₀_mem.2]

/-- Sharp $1$-Lipschitz bound for the net boundary regulator $\ell^+ - \ell^-$ on $[a, t]$. -/
theorem IsTwoBarrierSkorokhodOn.abs_net_regulator_sub_le
    {x₁ z₁ ℓ₁Pos ℓ₁Neg x₂ z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t C : ℝ}
    (hsol₁ : IsTwoBarrierSkorokhodOn x₁ z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x₂ z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hC : ∀ s ∈ Set.Icc a t, |x₁ s - x₂ s| ≤ C) :
    |(ℓ₁Pos t - ℓ₁Neg t) - (ℓ₂Pos t - ℓ₂Neg t)| ≤ C :=
  abs_sub_le_iff.mpr
    ⟨net_regulator_sub_le_of_continuousOn hsol₁ hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg ht hC,
    net_regulator_sub_le_of_continuousOn hsol₂ hsol₁ hℓ₂Pos hℓ₂Neg hℓ₁Pos hℓ₁Neg ht
      fun s hs ↦ abs_sub_comm (x₂ s) (x₁ s) ▸ hC s hs⟩

/-- Sharp $2$-Lipschitz bound for the reflected path of continuous two-barrier Skorokhod solutions.
-/
theorem IsTwoBarrierSkorokhodOn.abs_reflect_sub_le
    {x₁ z₁ ℓ₁Pos ℓ₁Neg x₂ z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t C : ℝ}
    (hsol₁ : IsTwoBarrierSkorokhodOn x₁ z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x₂ z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hC : ∀ s ∈ Set.Icc a t, |x₁ s - x₂ s| ≤ C) :
    |z₁ t - z₂ t| ≤ 2 * C := by
  have hnet := hsol₁.abs_net_regulator_sub_le hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg ht hC
  have hxt := hC t ⟨ht.1, le_rfl⟩
  rw [show z₁ t - z₂ t = (x₁ t - x₂ t) + ((ℓ₁Pos t - ℓ₁Neg t) - (ℓ₂Pos t - ℓ₂Neg t)) by
    rw [hsol₁.1 t ht, hsol₂.1 t ht]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Supremum-form $1$-Lipschitz bound for the net boundary regulator on $[a, t]$. -/
theorem IsTwoBarrierSkorokhodOn.abs_net_regulator_sub_le_sSup
    {x₁ z₁ ℓ₁Pos ℓ₁Neg x₂ z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t : ℝ}
    (hsol₁ : IsTwoBarrierSkorokhodOn x₁ z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x₂ z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hx₁ : ContinuousOn x₁ (Set.Icc a b)) (hx₂ : ContinuousOn x₂ (Set.Icc a b))
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    |(ℓ₁Pos t - ℓ₁Neg t) - (ℓ₂Pos t - ℓ₂Neg t)| ≤ sSup ((fun s ↦ |x₁ s - x₂ s|) '' Set.Icc a t) :=
  hsol₁.abs_net_regulator_sub_le hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg ht fun s hs ↦
    le_csSup (isCompact_Icc.bddAbove_image ((hx₁.sub hx₂).mono (Set.Icc_subset_Icc_right ht.2)).abs)
      ⟨s, hs, rfl⟩

/-- Supremum-form $2$-Lipschitz bound for the reflected path on $[a, t]$. -/
theorem IsTwoBarrierSkorokhodOn.abs_reflect_sub_le_sSup
    {x₁ z₁ ℓ₁Pos ℓ₁Neg x₂ z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t : ℝ}
    (hsol₁ : IsTwoBarrierSkorokhodOn x₁ z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x₂ z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hx₁ : ContinuousOn x₁ (Set.Icc a b)) (hx₂ : ContinuousOn x₂ (Set.Icc a b))
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    |z₁ t - z₂ t| ≤ 2 * sSup ((fun s ↦ |x₁ s - x₂ s|) '' Set.Icc a t) :=
  hsol₁.abs_reflect_sub_le hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg ht fun s hs ↦
    le_csSup (isCompact_Icc.bddAbove_image ((hx₁.sub hx₂).mono (Set.Icc_subset_Icc_right ht.2)).abs)
      ⟨s, hs, rfl⟩

private lemma exists_uniform_grid {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    ∃ (N : ℕ) (grid : ℕ → ℝ), grid 0 = a ∧ grid (N + 1) = b ∧
      (∀ k ≤ N + 1, grid k ∈ Set.Icc a b) ∧
      (∀ k, grid k ≤ grid (k + 1)) ∧ (∀ k, grid (k + 1) - grid k < η) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let grid : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / ((N : ℝ) + 1)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨N, grid, by simp [grid],
    by dsimp [grid]; push_cast; rw [mul_div_cancel_left₀ _ hN_pos.ne']; ring,
    fun k hk ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
    have hdiv_nn : 0 ≤ (k : ℝ) * (b - a) / ((N : ℝ) + 1) := by positivity
    have hdiv_le : (k : ℝ) * (b - a) / ((N : ℝ) + 1) ≤ b - a := by
      rw [div_le_iff₀ hN_pos]; nlinarith
    exact ⟨by dsimp [grid]; linarith, by dsimp [grid]; linarith⟩
  · dsimp [grid]; push_cast
    linarith [div_le_div_of_nonneg_right
      (by nlinarith : (k : ℝ) * (b - a) ≤ ((k : ℝ) + 1) * (b - a)) hN_pos.le]
  · rw [show grid (k + 1) - grid k = (b - a) / ((N : ℝ) + 1) by dsimp [grid]; push_cast; ring,
      div_lt_iff₀ hN_pos]
    linarith [(div_lt_iff₀ hη).mp hN]

/-- Full uniqueness of continuous two-barrier Skorokhod solutions on $[\alpha, \beta]$ ($\alpha <
\beta$): any two continuous solutions driven by a continuous path $x$ on $[a, b]$ agree in all
three components $(z, \ell^+, \ell^-)$ at every $t \in [a, b]$. -/
theorem IsTwoBarrierSkorokhodOn.eq_of_continuousOn
    {x z₁ ℓ₁Pos ℓ₁Neg z₂ ℓ₂Pos ℓ₂Neg : ℝ → ℝ} {α β a b t : ℝ} (hαβ : α < β)
    (hx : ContinuousOn x (Set.Icc a b)) (hsol₁ : IsTwoBarrierSkorokhodOn x z₁ ℓ₁Pos ℓ₁Neg α β a b)
    (hsol₂ : IsTwoBarrierSkorokhodOn x z₂ ℓ₂Pos ℓ₂Neg α β a b)
    (hℓ₁Pos : ContinuousOn ℓ₁Pos (Set.Icc a b)) (hℓ₁Neg : ContinuousOn ℓ₁Neg (Set.Icc a b))
    (hℓ₂Pos : ContinuousOn ℓ₂Pos (Set.Icc a b)) (hℓ₂Neg : ContinuousOn ℓ₂Neg (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) :
    z₁ t = z₂ t ∧ ℓ₁Pos t = ℓ₂Pos t ∧ ℓ₁Neg t = ℓ₂Neg t := by
  have hz_eq : ∀ s ∈ Set.Icc a b, z₁ s = z₂ s := fun s hs ↦ by
    have h0 := hsol₁.abs_reflect_sub_le (C := 0) hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg hs
      fun _ _ ↦ by simp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  have hnet_eq : ∀ s ∈ Set.Icc a b, ℓ₁Pos s - ℓ₂Pos s = ℓ₁Neg s - ℓ₂Neg s := fun s hs ↦ by
    have h0 := hsol₁.abs_net_regulator_sub_le (C := 0) hsol₂ hℓ₁Pos hℓ₁Neg hℓ₂Pos hℓ₂Neg hs
      fun _ _ ↦ by simp
    linarith [sub_eq_zero.mp (abs_nonpos_iff.mp h0)]
  have hz₁_cont : ContinuousOn z₁ (Set.Icc a b) :=
    ((hx.add hℓ₁Pos).sub hℓ₁Neg).congr fun s hs ↦ hsol₁.1 s hs
  obtain ⟨η, hη, hηz⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hz₁_cont) ((β - α) / 2) (by linarith)
  obtain ⟨N, grid, hg0, hgN, hgrid_at, hgrid_step, hgrid_len⟩ := exists_uniform_grid ht.1 hη
  have hgrid_mem : ∀ k ≤ N + 1, grid k ∈ Set.Icc a b := fun k hk ↦
    ⟨(hgrid_at k hk).1, (hgrid_at k hk).2.trans ht.2⟩
  have hstep : ∀ k ≤ N, ℓ₁Pos (grid (k + 1)) - ℓ₂Pos (grid (k + 1)) =
      ℓ₁Pos (grid k) - ℓ₂Pos (grid k) := fun k hk ↦ by
    have hs_ab := hgrid_mem k (Nat.le_succ_of_le hk)
    have hr_ab := hgrid_mem (k + 1) (Nat.succ_le_succ hk)
    rcases le_or_gt (z₁ (grid k)) ((α + β) / 2) with hmid | hmid
    · have hlt_β : ∀ u ∈ Set.Icc (grid k) (grid (k + 1)), z₁ u < β := fun u hu ↦ by
        have hzu := hηz u ⟨hs_ab.1.trans hu.1, hu.2.trans hr_ab.2⟩ (grid k) hs_ab
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2, hgrid_len k])
        rw [Real.dist_eq] at hzu; linarith [(abs_lt.mp hzu).2]
      rw [hnet_eq (grid (k + 1)) hr_ab, hnet_eq (grid k) hs_ab,
        hsol₁.2.2.2.2.2.2.2 hs_ab hr_ab (hgrid_step k) hlt_β,
        hsol₂.2.2.2.2.2.2.2 hs_ab hr_ab (hgrid_step k) fun u hu ↦ by
          rw [← hz_eq u ⟨hs_ab.1.trans hu.1, hu.2.trans hr_ab.2⟩]; exact hlt_β u hu]
    · have hgt_α : ∀ u ∈ Set.Icc (grid k) (grid (k + 1)), α < z₁ u := fun u hu ↦ by
        have hzu := hηz u ⟨hs_ab.1.trans hu.1, hu.2.trans hr_ab.2⟩ (grid k) hs_ab
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2, hgrid_len k])
        rw [Real.dist_eq] at hzu; linarith [(abs_lt.mp hzu).1]
      rw [hsol₁.2.2.2.2.2.2.1 hs_ab hr_ab (hgrid_step k) hgt_α,
        hsol₂.2.2.2.2.2.2.1 hs_ab hr_ab (hgrid_step k) fun u hu ↦ by
          rw [← hz_eq u ⟨hs_ab.1.trans hu.1, hu.2.trans hr_ab.2⟩]; exact hgt_α u hu]
  have hind : ∀ k ≤ N + 1, ℓ₁Pos (grid k) - ℓ₂Pos (grid k) = 0 := fun k hk ↦ by
    induction k with
    | zero => rw [hg0, hsol₁.2.2.1, hsol₂.2.2.1, sub_self]
    | succ m ih => rw [hstep m (Nat.le_of_succ_le_succ hk), ih (Nat.le_of_succ_le hk)]
  have hpos_t : ℓ₁Pos t - ℓ₂Pos t = 0 := hgN ▸ hind (N + 1) le_rfl
  exact ⟨hz_eq t ht, sub_eq_zero.mp hpos_t, sub_eq_zero.mp (by rw [← hnet_eq t ht, hpos_t])⟩

/-! ### Existence and Canonical Two-Barrier Operators on Compact Intervals -/

private lemma exists_isTwoBarrierSkorokhodOn_of_osc_le
    {y : ℝ → ℝ} {α β t₀ t₁ : ℝ} (hαβ : α ≤ β) (ht₀₁ : t₀ ≤ t₁)
    (hy : ContinuousOn y (Set.Icc t₀ t₁))
    (hosc : ∀ u ∈ Set.Icc t₀ t₁, ∀ v ∈ Set.Icc t₀ t₁, |y u - y v| ≤ (β - α) / 2) :
    ∃ z ℓPos ℓNeg : ℝ → ℝ, ContinuousOn z (Set.Icc t₀ t₁) ∧
      ContinuousOn ℓPos (Set.Icc t₀ t₁) ∧ ContinuousOn ℓNeg (Set.Icc t₀ t₁) ∧
      IsTwoBarrierSkorokhodOn y z ℓPos ℓNeg α β t₀ t₁ := by
  have hlow : ∀ (w : ℝ → ℝ), ContinuousOn w (Set.Icc t₀ t₁) → w t₀ ≤ (α + β) / 2 →
      (∀ u ∈ Set.Icc t₀ t₁, ∀ v ∈ Set.Icc t₀ t₁, |w u - w v| ≤ (β - α) / 2) →
      ∃ z ℓPos ℓNeg : ℝ → ℝ, ContinuousOn z (Set.Icc t₀ t₁) ∧
        ContinuousOn ℓPos (Set.Icc t₀ t₁) ∧ ContinuousOn ℓNeg (Set.Icc t₀ t₁) ∧
        IsTwoBarrierSkorokhodOn w z ℓPos ℓNeg α β t₀ t₁ := fun w hw hw0 hw_osc ↦ by
    have hwα : ContinuousOn (fun s ↦ w s - α) (Set.Icc t₀ t₁) := hw.sub continuousOn_const
    refine ⟨fun t ↦ α + skorokhodReflect t₀ (fun s ↦ w s - α) t,
      skorokhodRegulator t₀ (fun s ↦ w s - α), fun _ ↦ 0,
      continuousOn_const.add (continuousOn_skorokhodReflect hwα),
      continuousOn_skorokhodRegulator hwα, continuousOn_const,
      isTwoBarrierSkorokhodOn_of_skorokhodReflect_le ht₀₁ hw fun u hu ↦ ?_⟩
    rw [skorokhodReflect_def, skorokhodRegulator_def]
    have hsup : sSup ((fun s ↦ max 0 (-(w s - α))) '' Set.Icc t₀ u) ≤ β - w u := by
      refine csSup_le (Set.Nonempty.image _ ⟨t₀, le_rfl, hu.1⟩) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hut₀ : w u - w t₀ ≤ (β - α) / 2 := (le_abs_self _).trans (hw_osc u hu t₀ ⟨le_rfl, ht₀₁⟩)
      have hus : w u - w s ≤ (β - α) / 2 :=
        (le_abs_self _).trans (hw_osc u hu s ⟨hs.1, hs.2.trans hu.2⟩)
      exact max_le (by linarith) (by linarith)
    linarith
  rcases le_or_gt (y t₀) ((α + β) / 2) with hstart | hstart
  · exact hlow y hy hstart hosc
  · obtain ⟨z', ℓPos', ℓNeg', hz', hℓPos', hℓNeg', hsol'⟩ :=
      hlow (fun s ↦ α + β - y s) (continuousOn_const.sub hy) (by linarith) fun u hu v hv ↦ by
        rw [show (α + β - y u) - (α + β - y v) = y v - y u by ring]; exact hosc v hv u hu
    exact ⟨fun t ↦ α + β - z' t, ℓNeg', ℓPos',
      continuousOn_const.sub hz', hℓNeg', hℓPos', hsol'.of_mirror⟩

private lemma continuousOn_if_le_Icc {a b c : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc b c)) (hfg : g b = f b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Set.Icc a c) := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousOn.union_of_isClosed (hf.congr fun t ht ↦ ite_eq_left ht.2)
    (hg.congr fun t ht ↦ ?_) isClosed_Icc isClosed_Icc
  by_cases htb : t ≤ b
  · rw [ite_eq_left htb, le_antisymm htb ht.1, hfg]
  · rw [ite_eq_right htb]

/-- Existence of a continuous solution to the two-barrier Skorokhod reflection problem on
$[\alpha, \beta]$ ($\alpha < \beta$) over any compact time interval $[a, b]$ ($a \le b$) for a
continuous driving path $x$. -/
theorem exists_isTwoBarrierSkorokhodOn {x : ℝ → ℝ} {α β a b : ℝ}
    (hαβ : α < β) (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b)) :
    ∃ z ℓPos ℓNeg : ℝ → ℝ, ContinuousOn z (Set.Icc a b) ∧ ContinuousOn ℓPos (Set.Icc a b) ∧
      ContinuousOn ℓNeg (Set.Icc a b) ∧ IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b := by
  obtain ⟨δ, hδ, hδx⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) ((β - α) / 2) (by linarith)
  obtain ⟨N, grid, hg0, hgN, hgrid_mem, hgrid_step, hgrid_len⟩ := exists_uniform_grid hab hδ
  have hind : ∀ k ≤ N + 1, ∃ z ℓPos ℓNeg : ℝ → ℝ, ContinuousOn z (Set.Icc a (grid k)) ∧
      ContinuousOn ℓPos (Set.Icc a (grid k)) ∧ ContinuousOn ℓNeg (Set.Icc a (grid k)) ∧
      IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a (grid k) := fun k hk ↦ by
    induction k with
    | zero =>
      rw [hg0]
      exact exists_isTwoBarrierSkorokhodOn_of_osc_le hαβ.le le_rfl
        (hx.mono (Set.Icc_subset_Icc_right hab)) fun u hu v hv ↦ by
          rw [le_antisymm hu.2 hu.1, le_antisymm hv.2 hv.1, sub_self, abs_zero]; linarith
    | succ m ih =>
      obtain ⟨z, ℓPos, ℓNeg, hz, hℓPos, hℓNeg, hsol₁⟩ := ih (Nat.le_of_succ_le hk)
      have hm_mem := hgrid_mem m (Nat.le_succ_of_le (Nat.le_of_succ_le_succ hk))
      have hm1_mem := hgrid_mem (m + 1) hk
      let y : ℝ → ℝ := fun t ↦ z (grid m) + (x t - x (grid m))
      have hy_cont : ContinuousOn y (Set.Icc (grid m) (grid (m + 1))) :=
        continuousOn_const.add
          ((hx.mono (Set.Icc_subset_Icc hm_mem.1 hm1_mem.2)).sub continuousOn_const)
      have hy_osc : ∀ u ∈ Set.Icc (grid m) (grid (m + 1)),
          ∀ v ∈ Set.Icc (grid m) (grid (m + 1)), |y u - y v| ≤ (β - α) / 2 := fun u hu v hv ↦ by
        have hduv : dist u v < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1, hv.2, hgrid_len m], by linarith [hu.2, hv.1, hgrid_len m]⟩
        have hxuv := hδx u ⟨hm_mem.1.trans hu.1, hu.2.trans hm1_mem.2⟩ v
          ⟨hm_mem.1.trans hv.1, hv.2.trans hm1_mem.2⟩ hduv
        rw [Real.dist_eq] at hxuv
        rw [show y u - y v = x u - x v by dsimp [y]; ring]; exact hxuv.le
      obtain ⟨z', ℓPos', ℓNeg', hz', hℓPos', hℓNeg', hsol₂⟩ :=
        exists_isTwoBarrierSkorokhodOn_of_osc_le hαβ.le (hgrid_step m) hy_cont hy_osc
      have hzm_mem := hsol₁.2.1 (grid m) ⟨hm_mem.1, le_rfl⟩
      obtain ⟨hpos'0, hneg'0⟩ :=
        hsol₂.ℓPos_left_eq_zero_and_ℓNeg_left_eq_zero (by simpa [y] using hzm_mem)
      have hz'0 : z' (grid m) = z (grid m) := by
        rw [hsol₂.z_left_eq hαβ.le (hgrid_step m)]
        simp [y, max_eq_right hzm_mem.1, min_eq_right hzm_mem.2]
      exact ⟨fun t ↦ if t ≤ grid m then z t else z' t,
        fun t ↦ if t ≤ grid m then ℓPos t else ℓPos (grid m) + ℓPos' t,
        fun t ↦ if t ≤ grid m then ℓNeg t else ℓNeg (grid m) + ℓNeg' t,
        continuousOn_if_le_Icc hm_mem.1 (hgrid_step m) hz hz' hz'0,
        continuousOn_if_le_Icc hm_mem.1 (hgrid_step m) hℓPos
          (continuousOn_const.add hℓPos') (by simp [hpos'0]),
        continuousOn_if_le_Icc hm_mem.1 (hgrid_step m) hℓNeg
          (continuousOn_const.add hℓNeg') (by simp [hneg'0]),
        hsol₁.glue hm_mem.1 (hgrid_step m) hsol₂⟩
  simpa only [hgN] using hind (N + 1) le_rfl

/-- Canonical lower-barrier Skorokhod regulator on $[a, b]$. -/
noncomputable def twoBarrierRegPosOn (α β a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : α < β ∧ a ≤ b ∧ ContinuousOn x (Set.Icc a b) then
    (exists_isTwoBarrierSkorokhodOn h.1 h.2.1 h.2.2).choose_spec.choose t
  else max 0 (α - x a)

/-- Canonical upper-barrier Skorokhod regulator on $[a, b]$. -/
noncomputable def twoBarrierRegNegOn (α β a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : α < β ∧ a ≤ b ∧ ContinuousOn x (Set.Icc a b) then
    (exists_isTwoBarrierSkorokhodOn h.1 h.2.1 h.2.2).choose_spec.choose_spec.choose t
  else max 0 (x a - β)

/-- Canonical two-barrier Skorokhod reflected path on $[a, b]$, defined by
$z_t = x_t + \ell^+_t - \ell^-_t$. -/
noncomputable def twoBarrierReflectOn (α β a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t + twoBarrierRegPosOn α β a b x t - twoBarrierRegNegOn α β a b x t

/-- Definitional additive decomposition of `RoughPath.twoBarrierReflectOn`. -/
theorem twoBarrierReflectOn_def (α β a b : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoBarrierReflectOn α β a b x t =
      x t + twoBarrierRegPosOn α β a b x t - twoBarrierRegNegOn α β a b x t := rfl

private lemma twoBarrierRegOn_spec {α β a b : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (twoBarrierRegPosOn α β a b x) (Set.Icc a b) ∧
      ContinuousOn (twoBarrierRegNegOn α β a b x) (Set.Icc a b) ∧
      IsTwoBarrierSkorokhodOn x (twoBarrierReflectOn α β a b x)
        (twoBarrierRegPosOn α β a b x) (twoBarrierRegNegOn α β a b x) α β a b := by
  classical
  have hcond : α < β ∧ a ≤ b ∧ ContinuousOn x (Set.Icc a b) := ⟨hαβ, hab, hx⟩
  have hpos_eq : ∀ t, (exists_isTwoBarrierSkorokhodOn hαβ hab hx).choose_spec.choose t =
      twoBarrierRegPosOn α β a b x t := fun t ↦ by simp [twoBarrierRegPosOn, hcond]
  have hneg_eq : ∀ t,
      (exists_isTwoBarrierSkorokhodOn hαβ hab hx).choose_spec.choose_spec.choose t =
      twoBarrierRegNegOn α β a b x t := fun t ↦ by simp [twoBarrierRegNegOn, hcond]
  obtain ⟨_, hpos_cont, hneg_cont, hsol⟩ :=
    (exists_isTwoBarrierSkorokhodOn hαβ hab hx).choose_spec.choose_spec.choose_spec
  rcases hsol with ⟨heq, hmem, hpa, hna, hmp, hmn, hfp, hfn⟩
  have hz_congr : ∀ u ∈ Set.Icc a b,
      (exists_isTwoBarrierSkorokhodOn hαβ hab hx).choose u = twoBarrierReflectOn α β a b x u :=
    fun u hu ↦ by rw [heq u hu, twoBarrierReflectOn_def, ← hpos_eq u, ← hneg_eq u]
  refine ⟨hpos_cont.congr fun t _ ↦ (hpos_eq t).symm, hneg_cont.congr fun t _ ↦ (hneg_eq t).symm,
    fun _ _ ↦ rfl, fun t ht ↦ hz_congr t ht ▸ hmem t ht, hpos_eq a ▸ hpa, hneg_eq a ▸ hna,
    hmp.congr fun t _ ↦ hpos_eq t, hmn.congr fun t _ ↦ hneg_eq t,
    fun s t hs ht hst hgt ↦ ?_, fun s t hs ht hst hlt ↦ ?_⟩
  · rw [← hpos_eq t, ← hpos_eq s]
    exact hfp hs ht hst fun u hu ↦ hz_congr u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ ▸ hgt u hu
  · rw [← hneg_eq t, ← hneg_eq s]
    exact hfn hs ht hst fun u hu ↦ hz_congr u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩ ▸ hlt u hu

/-- Initial value of `RoughPath.twoBarrierRegPosOn` at `a`. -/
@[simp, grind =]
theorem twoBarrierRegPosOn_left (α β a b : ℝ) (x : ℝ → ℝ) :
    twoBarrierRegPosOn α β a b x a = max 0 (α - x a) := by
  classical
  by_cases h : α < β ∧ a ≤ b ∧ ContinuousOn x (Set.Icc a b)
  · exact (twoBarrierRegOn_spec h.1 h.2.1 h.2.2).2.2.2.2.1
  · simp [twoBarrierRegPosOn, h]

/-- Initial value of `RoughPath.twoBarrierRegNegOn` at `a`. -/
@[simp, grind =]
theorem twoBarrierRegNegOn_left (α β a b : ℝ) (x : ℝ → ℝ) :
    twoBarrierRegNegOn α β a b x a = max 0 (x a - β) := by
  classical
  by_cases h : α < β ∧ a ≤ b ∧ ContinuousOn x (Set.Icc a b)
  · exact (twoBarrierRegOn_spec h.1 h.2.1 h.2.2).2.2.2.2.2.1
  · simp [twoBarrierRegNegOn, h]

/-- At the initial time `a`, `RoughPath.twoBarrierReflectOn` equals
$\min(\beta, \max(\alpha, x_a))$. -/
theorem twoBarrierReflectOn_left {α β : ℝ} (hαβ : α ≤ β) (a b : ℝ) (x : ℝ → ℝ) :
    twoBarrierReflectOn α β a b x a = min β (max α (x a)) := by
  rw [twoBarrierReflectOn_def, twoBarrierRegPosOn_left, twoBarrierRegNegOn_left,
    clamp_eq_add_max_sub_max hαβ]

/-- Continuity of `RoughPath.twoBarrierRegPosOn` on $[a, b]$ when $\alpha < \beta$. -/
theorem continuousOn_twoBarrierRegPosOn {α β a b : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (twoBarrierRegPosOn α β a b x) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact (twoBarrierRegOn_spec hαβ hab hx).1
  · rw [Set.Icc_eq_empty hba.not_ge]; exact continuousOn_empty _

/-- Continuity of `RoughPath.twoBarrierRegNegOn` on $[a, b]$ when $\alpha < \beta$. -/
theorem continuousOn_twoBarrierRegNegOn {α β a b : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (twoBarrierRegNegOn α β a b x) (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact (twoBarrierRegOn_spec hαβ hab hx).2.1
  · rw [Set.Icc_eq_empty hba.not_ge]; exact continuousOn_empty _

/-- Continuity of `RoughPath.twoBarrierReflectOn` on $[a, b]$ when $\alpha < \beta$. -/
theorem continuousOn_twoBarrierReflectOn {α β a b : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) :
    ContinuousOn (twoBarrierReflectOn α β a b x) (Set.Icc a b) :=
  (hx.add (continuousOn_twoBarrierRegPosOn hαβ hx)).sub (continuousOn_twoBarrierRegNegOn hαβ hx)

/-- The canonical triple solves `RoughPath.IsTwoBarrierSkorokhodOn` on $[a, b]$. -/
theorem isTwoBarrierSkorokhodOn_twoBarrierReflectOn {α β a b : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) :
    IsTwoBarrierSkorokhodOn x (twoBarrierReflectOn α β a b x)
      (twoBarrierRegPosOn α β a b x) (twoBarrierRegNegOn α β a b x) α β a b := by
  rcases le_or_gt a b with hab | hba
  · exact (twoBarrierRegOn_spec hαβ hab hx).2.2
  · refine ⟨fun _ ht ↦ False.elim (hba.not_ge (ht.1.trans ht.2)),
      fun _ ht ↦ False.elim (hba.not_ge (ht.1.trans ht.2)),
      twoBarrierRegPosOn_left α β a b x, twoBarrierRegNegOn_left α β a b x,
      fun _ hs _ _ _ ↦ False.elim (hba.not_ge (hs.1.trans hs.2)),
      fun _ hs _ _ _ ↦ False.elim (hba.not_ge (hs.1.trans hs.2)),
      fun _ _ hs _ _ _ ↦ False.elim (hba.not_ge (hs.1.trans hs.2)),
      fun _ _ hs _ _ _ ↦ False.elim (hba.not_ge (hs.1.trans hs.2))⟩

/-- Uniqueness identification for `RoughPath.twoBarrierReflectOn`. -/
theorem IsTwoBarrierSkorokhodOn.eq_twoBarrierReflectOn
    {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b t : ℝ} (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b)
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (hℓPos : ContinuousOn ℓPos (Set.Icc a b))
    (hℓNeg : ContinuousOn ℓNeg (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    z t = twoBarrierReflectOn α β a b x t :=
  (hsol.eq_of_continuousOn hαβ hx (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx) hℓPos hℓNeg
    (continuousOn_twoBarrierRegPosOn hαβ hx) (continuousOn_twoBarrierRegNegOn hαβ hx) ht).1

/-- Uniqueness identification for `RoughPath.twoBarrierRegPosOn`. -/
theorem IsTwoBarrierSkorokhodOn.eq_twoBarrierRegPosOn
    {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b t : ℝ} (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b)
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (hℓPos : ContinuousOn ℓPos (Set.Icc a b))
    (hℓNeg : ContinuousOn ℓNeg (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    ℓPos t = twoBarrierRegPosOn α β a b x t :=
  (hsol.eq_of_continuousOn hαβ hx (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx) hℓPos hℓNeg
    (continuousOn_twoBarrierRegPosOn hαβ hx) (continuousOn_twoBarrierRegNegOn hαβ hx) ht).2.1

/-- Uniqueness identification for `RoughPath.twoBarrierRegNegOn`. -/
theorem IsTwoBarrierSkorokhodOn.eq_twoBarrierRegNegOn
    {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b t : ℝ} (hsol : IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b)
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (hℓPos : ContinuousOn ℓPos (Set.Icc a b))
    (hℓNeg : ContinuousOn ℓNeg (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    ℓNeg t = twoBarrierRegNegOn α β a b x t :=
  (hsol.eq_of_continuousOn hαβ hx (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx) hℓPos hℓNeg
    (continuousOn_twoBarrierRegPosOn hαβ hx) (continuousOn_twoBarrierRegNegOn hαβ hx) ht).2.2

/-- Causal restriction consistency of `RoughPath.twoBarrierReflectOn` for $b \le c$. -/
theorem twoBarrierReflectOn_eq_of_le {α β a b c t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a c)) (hbc : b ≤ c) (ht : t ∈ Set.Icc a b) :
    twoBarrierReflectOn α β a c x t = twoBarrierReflectOn α β a b x t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx).mono_right hbc).eq_twoBarrierReflectOn hαβ
    (hx.mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegPosOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegNegOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc)) ht

/-- Causal restriction consistency of `RoughPath.twoBarrierRegPosOn` for $b \le c$. -/
theorem twoBarrierRegPosOn_eq_of_le {α β a b c t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a c)) (hbc : b ≤ c) (ht : t ∈ Set.Icc a b) :
    twoBarrierRegPosOn α β a c x t = twoBarrierRegPosOn α β a b x t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx).mono_right hbc).eq_twoBarrierRegPosOn hαβ
    (hx.mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegPosOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegNegOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc)) ht

/-- Causal restriction consistency of `RoughPath.twoBarrierRegNegOn` for $b \le c$. -/
theorem twoBarrierRegNegOn_eq_of_le {α β a b c t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a c)) (hbc : b ≤ c) (ht : t ∈ Set.Icc a b) :
    twoBarrierRegNegOn α β a c x t = twoBarrierRegNegOn α β a b x t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx).mono_right hbc).eq_twoBarrierRegNegOn hαβ
    (hx.mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegPosOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc))
    ((continuousOn_twoBarrierRegNegOn hαβ hx).mono (Set.Icc_subset_Icc_right hbc)) ht

/-- Uniform $1$-Lipschitz bound for the net canonical boundary regulator on $[a, t]$. -/
theorem abs_twoBarrierNetRegOn_sub_le {α β a b t C : ℝ} {x y : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hC : ∀ s ∈ Set.Icc a t, |x s - y s| ≤ C) :
    |(twoBarrierRegPosOn α β a b x t - twoBarrierRegNegOn α β a b x t) -
      (twoBarrierRegPosOn α β a b y t - twoBarrierRegNegOn α β a b y t)| ≤ C :=
  (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx).abs_net_regulator_sub_le
    (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hy)
    (continuousOn_twoBarrierRegPosOn hαβ hx) (continuousOn_twoBarrierRegNegOn hαβ hx)
    (continuousOn_twoBarrierRegPosOn hαβ hy) (continuousOn_twoBarrierRegNegOn hαβ hy) ht hC

/-- Uniform $2$-Lipschitz bound for `RoughPath.twoBarrierReflectOn` on $[a, t]$. -/
theorem abs_twoBarrierReflectOn_sub_le {α β a b t C : ℝ} {x y : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (hy : ContinuousOn y (Set.Icc a b))
    (ht : t ∈ Set.Icc a b) (hC : ∀ s ∈ Set.Icc a t, |x s - y s| ≤ C) :
    |twoBarrierReflectOn α β a b x t - twoBarrierReflectOn α β a b y t| ≤ 2 * C :=
  (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx).abs_reflect_sub_le
    (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hy)
    (continuousOn_twoBarrierRegPosOn hαβ hx) (continuousOn_twoBarrierRegNegOn hαβ hx)
    (continuousOn_twoBarrierRegPosOn hαβ hy) (continuousOn_twoBarrierRegNegOn hαβ hy) ht hC

/-- Midpoint mirror duality for `RoughPath.twoBarrierReflectOn` on $[a, b]$. -/
theorem twoBarrierReflectOn_eq_mirror {α β a b t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    twoBarrierReflectOn α β a b x t =
      α + β - twoBarrierReflectOn α β a b (fun s ↦ α + β - x s) t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (continuousOn_const.sub hx)).of_mirror.eq_twoBarrierReflectOn hαβ hx
    (continuousOn_twoBarrierRegNegOn hαβ (continuousOn_const.sub hx))
    (continuousOn_twoBarrierRegPosOn hαβ (continuousOn_const.sub hx)) ht).symm

/-- Midpoint mirror duality exchanging `twoBarrierRegPosOn` and `twoBarrierRegNegOn`. -/
theorem twoBarrierRegPosOn_eq_mirror {α β a b t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    twoBarrierRegPosOn α β a b x t =
      twoBarrierRegNegOn α β a b (fun s ↦ α + β - x s) t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (continuousOn_const.sub hx)).of_mirror.eq_twoBarrierRegPosOn hαβ hx
    (continuousOn_twoBarrierRegNegOn hαβ (continuousOn_const.sub hx))
    (continuousOn_twoBarrierRegPosOn hαβ (continuousOn_const.sub hx)) ht).symm

/-- Midpoint mirror duality expressing `twoBarrierRegNegOn` via `twoBarrierRegPosOn`. -/
theorem twoBarrierRegNegOn_eq_mirror {α β a b t : ℝ} {x : ℝ → ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    twoBarrierRegNegOn α β a b x t =
      twoBarrierRegPosOn α β a b (fun s ↦ α + β - x s) t :=
  ((isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (continuousOn_const.sub hx)).of_mirror.eq_twoBarrierRegNegOn hαβ hx
    (continuousOn_twoBarrierRegNegOn hαβ (continuousOn_const.sub hx))
    (continuousOn_twoBarrierRegPosOn hαβ (continuousOn_const.sub hx)) ht).symm

/-! ### Uniform Continuity of Individual Regulators on Compact Path Space -/

/-- Uniform convergence of `twoBarrierReflectOn` under uniform convergence on $[a, b]$. -/
theorem tendstoUniformlyOn_twoBarrierReflectOn
    {ι : Type*} {F : Filter ι} {xₙ : ι → ℝ → ℝ} {x : ℝ → ℝ} {α β a b : ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b))
    (hxₙ : ∀ᶠ n in F, ContinuousOn (xₙ n) (Set.Icc a b))
    (hunif : TendstoUniformlyOn xₙ x F (Set.Icc a b)) :
    TendstoUniformlyOn (fun n ↦ twoBarrierReflectOn α β a b (xₙ n))
      (twoBarrierReflectOn α β a b x) F (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  filter_upwards [hxₙ, hunif (ε / 3) (by positivity)] with n hn_cont hn_close t ht
  rw [Real.dist_eq, abs_sub_comm]
  have hbound := abs_twoBarrierReflectOn_sub_le hαβ hn_cont hx ht fun s hs ↦ by
    have hds := hn_close s ⟨hs.1, hs.2.trans ht.2⟩
    rw [Real.dist_eq, abs_sub_comm] at hds; exact hds.le
  linarith

/-- Uniform convergence of `twoBarrierRegPosOn` under uniform convergence on $[a, b]$. -/
theorem tendstoUniformlyOn_twoBarrierRegPosOn
    {ι : Type*} {F : Filter ι} {xₙ : ι → ℝ → ℝ} {x : ℝ → ℝ} {α β a b : ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b))
    (hxₙ : ∀ᶠ n in F, ContinuousOn (xₙ n) (Set.Icc a b))
    (hunif : TendstoUniformlyOn xₙ x F (Set.Icc a b)) :
    TendstoUniformlyOn (fun n ↦ twoBarrierRegPosOn α β a b (xₙ n))
      (twoBarrierRegPosOn α β a b x) F (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty hba.not_ge]; exact tendstoUniformlyOn_empty
  obtain ⟨η, hη, hηz⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_twoBarrierReflectOn hαβ hx)) ((β - α) / 4) (by linarith)
  obtain ⟨N, grid, hg0, hgN, hgrid_mem, _, hgrid_len⟩ := exists_uniform_grid hab hη
  have hsol := isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hx
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  let δ : ℝ := min ((β - α) / 9) (ε / (2 * ((N : ℝ) + 1) + 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  filter_upwards [hxₙ, hunif δ hδ_pos] with
    n hn_cont hn_close
  have hsol_n := isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ hn_cont
  have hx_le : ∀ s ∈ Set.Icc a b, |xₙ n s - x s| ≤ δ := fun s hs ↦ by
    have hds := hn_close s hs; rw [Real.dist_eq, abs_sub_comm] at hds; exact hds.le
  have hz_diff : ∀ s ∈ Set.Icc a b,
      |twoBarrierReflectOn α β a b (xₙ n) s - twoBarrierReflectOn α β a b x s| ≤ 2 * δ :=
    fun s hs ↦ abs_twoBarrierReflectOn_sub_le hαβ hn_cont hx hs fun u hu ↦
      hx_le u ⟨hu.1, hu.2.trans hs.2⟩
  have hnet_diff : ∀ s ∈ Set.Icc a b,
      |(twoBarrierRegPosOn α β a b (xₙ n) s - twoBarrierRegNegOn α β a b (xₙ n) s) -
        (twoBarrierRegPosOn α β a b x s - twoBarrierRegNegOn α β a b x s)| ≤ δ :=
    fun s hs ↦ abs_twoBarrierNetRegOn_sub_le hαβ hn_cont hx hs fun u hu ↦
      hx_le u ⟨hu.1, hu.2.trans hs.2⟩
  have hδ_gap : 2 * δ < (β - α) / 4 := by
    have := min_le_left ((β - α) / 9) (ε / (2 * ((N : ℝ) + 1) + 2)); linarith
  have hshort : ∀ ⦃s r : ℝ⦄, s ∈ Set.Icc a b → r ∈ Set.Icc a b → s ≤ r → r - s < η →
      |(twoBarrierRegPosOn α β a b (xₙ n) r - twoBarrierRegPosOn α β a b x r) -
        (twoBarrierRegPosOn α β a b (xₙ n) s - twoBarrierRegPosOn α β a b x s)| ≤ 2 * δ := by
    intro s r hs hr hsr _
    have hosc_z : ∀ u ∈ Set.Icc s r,
        |twoBarrierReflectOn α β a b x u - twoBarrierReflectOn α β a b x s| < (β - α) / 4 :=
      fun u hu ↦ by
        rw [← Real.dist_eq]; exact hηz u ⟨hs.1.trans hu.1, hu.2.trans hr.2⟩ s hs
          (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])
    rcases le_or_gt (twoBarrierReflectOn α β a b x s) ((α + β) / 2) with hmid | hmid
    · have hnx := hsol.2.2.2.2.2.2.2 hs hr hsr fun u hu ↦ by linarith [(abs_lt.mp (hosc_z u hu)).2]
      have hnn := hsol_n.2.2.2.2.2.2.2 hs hr hsr fun u hu ↦ by
        linarith [(abs_le.mp (hz_diff u ⟨hs.1.trans hu.1, hu.2.trans hr.2⟩)).2,
          (abs_lt.mp (hosc_z u hu)).2]
      rw [show (twoBarrierRegPosOn α β a b (xₙ n) r - twoBarrierRegPosOn α β a b x r) -
          (twoBarrierRegPosOn α β a b (xₙ n) s - twoBarrierRegPosOn α β a b x s) =
          ((twoBarrierRegPosOn α β a b (xₙ n) r - twoBarrierRegNegOn α β a b (xₙ n) r) -
            (twoBarrierRegPosOn α β a b x r - twoBarrierRegNegOn α β a b x r)) -
          ((twoBarrierRegPosOn α β a b (xₙ n) s - twoBarrierRegNegOn α β a b (xₙ n) s) -
            (twoBarrierRegPosOn α β a b x s - twoBarrierRegNegOn α β a b x s)) by
          linarith [hnx, hnn]]
      exact (abs_sub _ _).trans (by linarith [hnet_diff r hr, hnet_diff s hs])
    · have hpx := hsol.2.2.2.2.2.2.1 hs hr hsr fun u hu ↦ by linarith [(abs_lt.mp (hosc_z u hu)).1]
      have hpn := hsol_n.2.2.2.2.2.2.1 hs hr hsr fun u hu ↦ by
        linarith [(abs_le.mp (hz_diff u ⟨hs.1.trans hu.1, hu.2.trans hr.2⟩)).1,
          (abs_lt.mp (hosc_z u hu)).1]
      rw [show (twoBarrierRegPosOn α β a b (xₙ n) r - twoBarrierRegPosOn α β a b x r) -
          (twoBarrierRegPosOn α β a b (xₙ n) s - twoBarrierRegPosOn α β a b x s) = 0 by
          linarith [hpx, hpn], abs_zero]; positivity
  have hind : ∀ m ≤ N + 1, ∀ t ∈ Set.Icc a (grid m),
      |twoBarrierRegPosOn α β a b (xₙ n) t - twoBarrierRegPosOn α β a b x t| ≤
        (2 * (m : ℝ) + 1) * δ := fun m hm ↦ by
    induction m with
    | zero =>
      intro t ht; rw [hg0] at ht
      rw [le_antisymm ht.2 ht.1, twoBarrierRegPosOn_left, twoBarrierRegPosOn_left,
        max_comm 0 (α - xₙ n a), max_comm 0 (α - x a)]
      have hmax : |max (α - xₙ n a) 0 - max (α - x a) 0| ≤ |xₙ n a - x a| := by
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
          abs_max_sub_max_le_abs (α - xₙ n a) (α - x a) 0
      push_cast; linarith [hmax.trans (hx_le a ⟨le_rfl, hab⟩)]
    | succ k ih =>
      intro t ht; have hk_le : k ≤ N := Nat.le_of_succ_le_succ hm
      rcases le_or_gt t (grid k) with htk | hkt
      · have := ih (Nat.le_of_succ_le hm) t ⟨ht.1, htk⟩; push_cast; linarith
      · have hgk_ab := hgrid_mem k (Nat.le_succ_of_le hk_le)
        have hbase := ih (Nat.le_of_succ_le hm) (grid k) ⟨hgk_ab.1, le_rfl⟩
        have hinc := hshort hgk_ab ⟨ht.1, ht.2.trans (hgrid_mem (k + 1) hm).2⟩ hkt.le
          (by linarith [ht.2, hgrid_len k])
        have htri := abs_add_le
          (twoBarrierRegPosOn α β a b (xₙ n) (grid k) - twoBarrierRegPosOn α β a b x (grid k))
          ((twoBarrierRegPosOn α β a b (xₙ n) t - twoBarrierRegPosOn α β a b x t) -
            (twoBarrierRegPosOn α β a b (xₙ n) (grid k) - twoBarrierRegPosOn α β a b x (grid k)))
        rw [add_sub_cancel] at htri; push_cast; linarith
  intro t ht; rw [Real.dist_eq, abs_sub_comm]
  have hmain := hind (N + 1) le_rfl t (hgN.symm ▸ ht)
  have h1 : (2 * ((N : ℝ) + 1) + 2) * δ ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  push_cast at hmain; linarith

/-- Uniform convergence of `twoBarrierRegNegOn` under uniform convergence on $[a, b]$. -/
theorem tendstoUniformlyOn_twoBarrierRegNegOn
    {ι : Type*} {F : Filter ι} {xₙ : ι → ℝ → ℝ} {x : ℝ → ℝ} {α β a b : ℝ}
    (hαβ : α < β) (hx : ContinuousOn x (Set.Icc a b))
    (hxₙ : ∀ᶠ n in F, ContinuousOn (xₙ n) (Set.Icc a b))
    (hunif : TendstoUniformlyOn xₙ x F (Set.Icc a b)) :
    TendstoUniformlyOn (fun n ↦ twoBarrierRegNegOn α β a b (xₙ n))
      (twoBarrierRegNegOn α β a b x) F (Set.Icc a b) := by
  have hunif' : TendstoUniformlyOn (fun n s ↦ α + β - xₙ n s) (fun s ↦ α + β - x s)
      F (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
    filter_upwards [hunif ε hε] with n hn t ht
    have hnt := hn t ht; rw [Real.dist_eq] at hnt ⊢
    rw [show α + β - x t - (α + β - xₙ n t) = -(x t - xₙ n t) by ring, abs_neg]; exact hnt
  have hpos := tendstoUniformlyOn_twoBarrierRegPosOn hαβ (continuousOn_const.sub hx)
    (hxₙ.mono fun _ hn ↦ continuousOn_const.sub hn) hunif'
  rw [Metric.tendstoUniformlyOn_iff] at hpos ⊢; intro ε hε
  filter_upwards [hxₙ, hpos ε hε] with n hn_cont hn_close t ht
  rw [twoBarrierRegNegOn_eq_mirror hαβ hx ht, twoBarrierRegNegOn_eq_mirror hαβ hn_cont ht]
  exact hn_close t ht

/-! ### Global Half-Line Two-Barrier Reflection on `ℝ≥0` -/

/-- Global lower-barrier Skorokhod regulator on $\mathbb{R}_{\ge 0}$. -/
noncomputable def twoBarrierRegPos (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  twoBarrierRegPosOn α β 0 t (fun s ↦ x s.toNNReal) t

/-- Global upper-barrier Skorokhod regulator on $\mathbb{R}_{\ge 0}$. -/
noncomputable def twoBarrierRegNeg (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  twoBarrierRegNegOn α β 0 t (fun s ↦ x s.toNNReal) t

/-- Global two-barrier Skorokhod reflected path on $\mathbb{R}_{\ge 0}$. -/
noncomputable def twoBarrierReflect (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  twoBarrierReflectOn α β 0 t (fun s ↦ x s.toNNReal) t

/-- Definitional formula for `RoughPath.twoBarrierRegPos`. -/
theorem twoBarrierRegPos_def (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    twoBarrierRegPos α β x t = twoBarrierRegPosOn α β 0 t (fun s ↦ x s.toNNReal) t := rfl

/-- Definitional formula for `RoughPath.twoBarrierRegNeg`. -/
theorem twoBarrierRegNeg_def (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    twoBarrierRegNeg α β x t = twoBarrierRegNegOn α β 0 t (fun s ↦ x s.toNNReal) t := rfl

/-- Definitional formula for `RoughPath.twoBarrierReflect`. -/
theorem twoBarrierReflect_def (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    twoBarrierReflect α β x t = twoBarrierReflectOn α β 0 t (fun s ↦ x s.toNNReal) t := rfl

/-- Additive Skorokhod decomposition on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierReflect_eq_add_sub (α β : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    twoBarrierReflect α β x t = x t + twoBarrierRegPos α β x t - twoBarrierRegNeg α β x t := by
  rw [twoBarrierReflect_def, twoBarrierReflectOn_def, twoBarrierRegPos_def, twoBarrierRegNeg_def,
    Real.toNNReal_coe]

/-- Initial value of `RoughPath.twoBarrierRegPos` at `0`. -/
@[simp, grind =]
theorem twoBarrierRegPos_zero (α β : ℝ) (x : ℝ≥0 → ℝ) :
    twoBarrierRegPos α β x 0 = max 0 (α - x 0) := by simp [twoBarrierRegPos_def]

/-- Initial value of `RoughPath.twoBarrierRegNeg` at `0`. -/
@[simp, grind =]
theorem twoBarrierRegNeg_zero (α β : ℝ) (x : ℝ≥0 → ℝ) :
    twoBarrierRegNeg α β x 0 = max 0 (x 0 - β) := by simp [twoBarrierRegNeg_def]

/-- At $t = 0$, `RoughPath.twoBarrierReflect` equals $\min(\beta, \max(\alpha, x_0))$. -/
theorem twoBarrierReflect_zero {α β : ℝ} (hαβ : α ≤ β) (x : ℝ≥0 → ℝ) :
    twoBarrierReflect α β x 0 = min β (max α (x 0)) := by
  rw [twoBarrierReflect_eq_add_sub, twoBarrierRegPos_zero, twoBarrierRegNeg_zero,
    clamp_eq_add_max_sub_max hαβ]

/-- On $[0, T]$, `RoughPath.twoBarrierReflect` agrees at $t \le T$ with `twoBarrierReflectOn`. -/
theorem twoBarrierReflect_eq_twoBarrierReflectOn {α β : ℝ} {x : ℝ≥0 → ℝ} {t T : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (htT : t ≤ T) :
    twoBarrierReflect α β x t = twoBarrierReflectOn α β 0 T (fun s ↦ x s.toNNReal) t :=
  (twoBarrierReflectOn_eq_of_le hαβ (hx.comp continuous_real_toNNReal).continuousOn
    (by exact_mod_cast htT) ⟨t.coe_nonneg, le_rfl⟩).symm

/-- On $[0, T]$, `RoughPath.twoBarrierRegPos` agrees at $t \le T$ with `twoBarrierRegPosOn`. -/
theorem twoBarrierRegPos_eq_twoBarrierRegPosOn {α β : ℝ} {x : ℝ≥0 → ℝ} {t T : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (htT : t ≤ T) :
    twoBarrierRegPos α β x t = twoBarrierRegPosOn α β 0 T (fun s ↦ x s.toNNReal) t :=
  (twoBarrierRegPosOn_eq_of_le hαβ (hx.comp continuous_real_toNNReal).continuousOn
    (by exact_mod_cast htT) ⟨t.coe_nonneg, le_rfl⟩).symm

/-- On $[0, T]$, `RoughPath.twoBarrierRegNeg` agrees at $t \le T$ with `twoBarrierRegNegOn`. -/
theorem twoBarrierRegNeg_eq_twoBarrierRegNegOn {α β : ℝ} {x : ℝ≥0 → ℝ} {t T : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (htT : t ≤ T) :
    twoBarrierRegNeg α β x t = twoBarrierRegNegOn α β 0 T (fun s ↦ x s.toNNReal) t :=
  (twoBarrierRegNegOn_eq_of_le hαβ (hx.comp continuous_real_toNNReal).continuousOn
    (by exact_mod_cast htT) ⟨t.coe_nonneg, le_rfl⟩).symm

/-- Midpoint mirror duality for `RoughPath.twoBarrierReflect` on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierReflect_eq_mirror {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierReflect α β x t = α + β - twoBarrierReflect α β (fun s ↦ α + β - x s) t :=
  twoBarrierReflectOn_eq_mirror hαβ (hx.comp continuous_real_toNNReal).continuousOn
    ⟨t.coe_nonneg, le_rfl⟩

/-- Midpoint mirror duality for `RoughPath.twoBarrierRegPos` on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierRegPos_eq_mirror {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierRegPos α β x t = twoBarrierRegNeg α β (fun s ↦ α + β - x s) t :=
  twoBarrierRegPosOn_eq_mirror hαβ (hx.comp continuous_real_toNNReal).continuousOn
    ⟨t.coe_nonneg, le_rfl⟩

/-- Midpoint mirror duality for `RoughPath.twoBarrierRegNeg` on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierRegNeg_eq_mirror {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierRegNeg α β x t = twoBarrierRegPos α β (fun s ↦ α + β - x s) t :=
  twoBarrierRegNegOn_eq_mirror hαβ (hx.comp continuous_real_toNNReal).continuousOn
    ⟨t.coe_nonneg, le_rfl⟩

/-- Continuity of `RoughPath.twoBarrierRegPos` on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_twoBarrierRegPos {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) : Continuous (twoBarrierRegPos α β x) := by
  rw [continuous_iff_continuousAt]; intro t; let T : ℝ≥0 := t + 1
  have hcont_on : ContinuousOn
      (fun s : ℝ≥0 ↦ twoBarrierRegPosOn α β 0 T (fun u ↦ x u.toNNReal) s) (Set.Iic T) :=
    (continuousOn_twoBarrierRegPosOn hαβ (hx.comp continuous_real_toNNReal).continuousOn).comp
      NNReal.continuous_coe.continuousOn fun s hs ↦ ⟨s.coe_nonneg, by exact_mod_cast hs⟩
  exact (hcont_on.congr fun s hs ↦ twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hx hs).continuousAt
    (Iic_mem_nhds (lt_add_one t))

/-- Continuity of `RoughPath.twoBarrierRegNeg` on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_twoBarrierRegNeg {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) : Continuous (twoBarrierRegNeg α β x) := by
  rw [show twoBarrierRegNeg α β x = fun t ↦ twoBarrierRegPos α β (fun s ↦ α + β - x s) t from
    funext (twoBarrierRegNeg_eq_mirror hαβ hx)]
  exact continuous_twoBarrierRegPos hαβ (continuous_const.sub hx)

/-- Continuity of `RoughPath.twoBarrierReflect` on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_twoBarrierReflect {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) : Continuous (twoBarrierReflect α β x) := by
  rw [show twoBarrierReflect α β x =
      fun t ↦ x t + twoBarrierRegPos α β x t - twoBarrierRegNeg α β x t from
    funext (twoBarrierReflect_eq_add_sub α β x)]
  exact (hx.add (continuous_twoBarrierRegPos hαβ hx)).sub (continuous_twoBarrierRegNeg hαβ hx)

/-- Monotonicity of `RoughPath.twoBarrierRegPos` on $\mathbb{R}_{\ge 0}$. -/
theorem monotone_twoBarrierRegPos {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) : Monotone (twoBarrierRegPos α β x) := fun s t hst ↦ by
  rw [twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hx hst, twoBarrierRegPos_def]
  exact (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (hx.comp continuous_real_toNNReal).continuousOn).2.2.2.2.1
    ⟨s.coe_nonneg, by exact_mod_cast hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (by exact_mod_cast hst)

/-- Monotonicity of `RoughPath.twoBarrierRegNeg` on $\mathbb{R}_{\ge 0}$. -/
theorem monotone_twoBarrierRegNeg {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) : Monotone (twoBarrierRegNeg α β x) := fun s t hst ↦ by
  rw [twoBarrierRegNeg_eq_mirror hαβ hx s, twoBarrierRegNeg_eq_mirror hαβ hx t]
  exact monotone_twoBarrierRegPos hαβ (continuous_const.sub hx) hst

/-- Non-negativity of `RoughPath.twoBarrierRegPos` on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierRegPos_nonneg {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) : 0 ≤ twoBarrierRegPos α β x t :=
  (le_max_left 0 (α - x 0)).trans
    (twoBarrierRegPos_zero α β x ▸ monotone_twoBarrierRegPos hαβ hx (bot_le : 0 ≤ t))

/-- Non-negativity of `RoughPath.twoBarrierRegNeg` on $\mathbb{R}_{\ge 0}$. -/
theorem twoBarrierRegNeg_nonneg {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) : 0 ≤ twoBarrierRegNeg α β x t :=
  twoBarrierRegNeg_eq_mirror hαβ hx t ▸ twoBarrierRegPos_nonneg hαβ (continuous_const.sub hx) t

/-- State-space confinement of `RoughPath.twoBarrierReflect` to $[\alpha, \beta]$. -/
theorem twoBarrierReflect_mem_Icc {α β : ℝ} {x : ℝ≥0 → ℝ}
    (hαβ : α < β) (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierReflect α β x t ∈ Set.Icc α β :=
  (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (hx.comp continuous_real_toNNReal).continuousOn).2.1 t ⟨t.coe_nonneg, le_rfl⟩

/-- Off-boundary flatness of `RoughPath.twoBarrierRegPos` on $[s, t] \subseteq \mathbb{R}_{\ge 0}$.
-/
theorem twoBarrierRegPos_eq_of_gt {α β : ℝ} {x : ℝ≥0 → ℝ} {s t : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (hst : s ≤ t)
    (hgt : ∀ u ∈ Set.Icc s t, α < twoBarrierReflect α β x u) :
    twoBarrierRegPos α β x t = twoBarrierRegPos α β x s := by
  rw [twoBarrierRegPos_def, twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ hx hst]
  refine (isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ
    (hx.comp continuous_real_toNNReal).continuousOn).2.2.2.2.2.2.1
    ⟨s.coe_nonneg, by exact_mod_cast hst⟩ ⟨t.coe_nonneg, le_rfl⟩ (by exact_mod_cast hst)
    fun u hu ↦ ?_
  have hu_nn : 0 ≤ u := s.coe_nonneg.trans hu.1
  have hu_mem : u.toNNReal ∈ Set.Icc s t :=
    ⟨(Real.le_toNNReal_iff_coe_le hu_nn).mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
  have heq := twoBarrierReflect_eq_twoBarrierReflectOn hαβ hx hu_mem.2
  rw [Real.coe_toNNReal u hu_nn] at heq; exact heq ▸ hgt u.toNNReal hu_mem

/-- Off-boundary flatness of `RoughPath.twoBarrierRegNeg` on $[s, t] \subseteq \mathbb{R}_{\ge 0}$.
-/
theorem twoBarrierRegNeg_eq_of_lt {α β : ℝ} {x : ℝ≥0 → ℝ} {s t : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (hst : s ≤ t)
    (hlt : ∀ u ∈ Set.Icc s t, twoBarrierReflect α β x u < β) :
    twoBarrierRegNeg α β x t = twoBarrierRegNeg α β x s := by
  rw [twoBarrierRegNeg_eq_mirror hαβ hx t, twoBarrierRegNeg_eq_mirror hαβ hx s]
  exact twoBarrierRegPos_eq_of_gt hαβ (continuous_const.sub hx) hst fun u hu ↦ by
    have hmir := twoBarrierReflect_eq_mirror hαβ hx u; linarith [hlt u hu]

/-- Uniform $1$-Lipschitz bound on $[0, T] \subseteq \mathbb{R}_{\ge 0}$ for the global net
regulator. -/
theorem abs_twoBarrierNetReg_sub_le {α β C : ℝ} {x y : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (hy : Continuous y) (hC : ∀ s ≤ T, |x s - y s| ≤ C) :
    |(twoBarrierRegPos α β x T - twoBarrierRegNeg α β x T) -
      (twoBarrierRegPos α β y T - twoBarrierRegNeg α β y T)| ≤ C :=
  abs_twoBarrierNetRegOn_sub_le hαβ (hx.comp continuous_real_toNNReal).continuousOn
    (hy.comp continuous_real_toNNReal).continuousOn ⟨T.coe_nonneg, le_rfl⟩ fun u hu ↦
      hC u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)

/-- Uniform $2$-Lipschitz bound on $[0, T] \subseteq \mathbb{R}_{\ge 0}$ for
`RoughPath.twoBarrierReflect`. -/
theorem abs_twoBarrierReflect_sub_le {α β C : ℝ} {x y : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hαβ : α < β) (hx : Continuous x) (hy : Continuous y) (hC : ∀ s ≤ T, |x s - y s| ≤ C) :
    |twoBarrierReflect α β x T - twoBarrierReflect α β y T| ≤ 2 * C :=
  abs_twoBarrierReflectOn_sub_le hαβ (hx.comp continuous_real_toNNReal).continuousOn
    (hy.comp continuous_real_toNNReal).continuousOn ⟨T.coe_nonneg, le_rfl⟩ fun u hu ↦
      hC u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)

/-! ### Stieltjes Boundary-Support Integrals and Filtration Adaptedness -/

/-- The global lower-barrier Skorokhod regulator bundled as a `StieltjesFunction ℝ≥0`. -/
noncomputable def twoBarrierStieltjesPos (α β : ℝ) (hαβ : α < β)
    (x : ℝ≥0 → ℝ) (hx : Continuous x) : StieltjesFunction ℝ≥0 where
  toFun := twoBarrierRegPos α β x
  mono' := monotone_twoBarrierRegPos hαβ hx
  right_continuous' _ := (continuous_twoBarrierRegPos hαβ hx).continuousAt.continuousWithinAt

/-- The global upper-barrier Skorokhod regulator bundled as a `StieltjesFunction ℝ≥0`. -/
noncomputable def twoBarrierStieltjesNeg (α β : ℝ) (hαβ : α < β)
    (x : ℝ≥0 → ℝ) (hx : Continuous x) : StieltjesFunction ℝ≥0 where
  toFun := twoBarrierRegNeg α β x
  mono' := monotone_twoBarrierRegNeg hαβ hx
  right_continuous' _ := (continuous_twoBarrierRegNeg hαβ hx).continuousAt.continuousWithinAt

/-- Coercion of `RoughPath.twoBarrierStieltjesPos` to `ℝ≥0 → ℝ`. -/
theorem twoBarrierStieltjesPos_def (α β : ℝ) (hαβ : α < β) (x : ℝ≥0 → ℝ) (hx : Continuous x) :
    (twoBarrierStieltjesPos α β hαβ x hx : ℝ≥0 → ℝ) = twoBarrierRegPos α β x := rfl

/-- Coercion of `RoughPath.twoBarrierStieltjesNeg` to `ℝ≥0 → ℝ`. -/
theorem twoBarrierStieltjesNeg_def (α β : ℝ) (hαβ : α < β) (x : ℝ≥0 → ℝ) (hx : Continuous x) :
    (twoBarrierStieltjesNeg α β hαβ x hx : ℝ≥0 → ℝ) = twoBarrierRegNeg α β x := rfl

/-- Pointwise evaluation of `RoughPath.twoBarrierStieltjesPos`. -/
@[simp, grind =]
theorem twoBarrierStieltjesPos_apply (α β : ℝ) (hαβ : α < β) (x : ℝ≥0 → ℝ)
    (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierStieltjesPos α β hαβ x hx t = twoBarrierRegPos α β x t := rfl

/-- Pointwise evaluation of `RoughPath.twoBarrierStieltjesNeg`. -/
@[simp, grind =]
theorem twoBarrierStieltjesNeg_apply (α β : ℝ) (hαβ : α < β) (x : ℝ≥0 → ℝ)
    (hx : Continuous x) (t : ℝ≥0) :
    twoBarrierStieltjesNeg α β hαβ x hx t = twoBarrierRegNeg α β x t := rfl

/-- Mirror duality identifying `RoughPath.twoBarrierStieltjesNeg` with the mirrored
`RoughPath.twoBarrierStieltjesPos`. -/
theorem twoBarrierStieltjesNeg_eq_mirror (α β : ℝ) (hαβ : α < β)
    (x : ℝ≥0 → ℝ) (hx : Continuous x) :
    twoBarrierStieltjesNeg α β hαβ x hx =
      twoBarrierStieltjesPos α β hαβ (fun s ↦ α + β - x s) (continuous_const.sub hx) := by
  ext t; exact twoBarrierRegNeg_eq_mirror hαβ hx t

/-- Every singleton $\{t\} \subseteq \mathbb{R}_{\ge 0}$ has zero mass under
`RoughPath.twoBarrierStieltjesPos`. -/
theorem measure_singleton_twoBarrierStieltjesPos {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    (twoBarrierStieltjesPos α β hαβ x hx).measure {t} = 0 := by
  rw [StieltjesFunction.measure_singleton]
  have hlim : Function.leftLim (twoBarrierStieltjesPos α β hαβ x hx) t =
      twoBarrierStieltjesPos α β hαβ x hx t :=
    (continuous_twoBarrierRegPos hαβ hx).continuousAt.continuousWithinAt.leftLim_eq
  simp [hlim]

/-- Every singleton $\{t\} \subseteq \mathbb{R}_{\ge 0}$ has zero mass under
`RoughPath.twoBarrierStieltjesNeg`. -/
theorem measure_singleton_twoBarrierStieltjesNeg {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    (twoBarrierStieltjesNeg α β hαβ x hx).measure {t} = 0 := by
  rw [twoBarrierStieltjesNeg_eq_mirror]
  exact measure_singleton_twoBarrierStieltjesPos hαβ (continuous_const.sub hx) t

/-- Almost everywhere with respect to `(twoBarrierStieltjesPos α β hαβ x hx).measure`, the
reflected path lies on the lower barrier $\alpha$. -/
theorem ae_eq_alpha_twoBarrierStieltjesPos {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    ∀ᵐ s ∂(twoBarrierStieltjesPos α β hαβ x hx).measure, twoBarrierReflect α β x s = α := by
  classical
  rw [ae_iff]
  let μ := (twoBarrierStieltjesPos α β hαβ x hx).measure
  let A : ℚ × ℚ → Set ℝ≥0 := fun p ↦
    if ∀ u ∈ Set.Icc (Real.toNNReal p.1) (Real.toNNReal p.2), α < twoBarrierReflect α β x u then
      Set.Icc (Real.toNNReal p.1) (Real.toNNReal p.2) else ∅
  have hA_null : ∀ p : ℚ × ℚ, μ (A p) = 0 := fun p ↦ by
    dsimp [A]; split_ifs with hp
    · rcases le_or_gt (Real.toNNReal p.1) (Real.toNNReal p.2) with hle | hgt
      · have hlim : Function.leftLim (twoBarrierStieltjesPos α β hαβ x hx) (Real.toNNReal p.1) =
            twoBarrierRegPos α β x (Real.toNNReal p.1) :=
          (continuous_twoBarrierRegPos hαβ hx).continuousAt.continuousWithinAt.leftLim_eq
        simp [μ, StieltjesFunction.measure_Icc, hlim, twoBarrierRegPos_eq_of_gt hαβ hx hle hp]
      · simp [Set.Icc_eq_empty hgt.not_ge]
    · simp
  refine measure_mono_null (fun s hs ↦ ?_) (measure_iUnion_null hA_null)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const (continuous_twoBarrierReflect hαβ hx)).mem_nhds
      (lt_of_le_of_ne (twoBarrierReflect_mem_Icc hαβ hx s).1 (Ne.symm hs)))
  obtain ⟨q₂, hsq₂, hq₂ε⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + ε / 2 by linarith)
  have hq₂_nn : 0 ≤ (q₂ : ℝ) := s.coe_nonneg.trans hsq₂.le
  obtain ⟨q₁, hq₁lo, hq₁s, hq₁_nn⟩ : ∃ q₁ : ℚ, (s : ℝ) - ε / 2 < q₁ ∧ (q₁ : ℝ) ≤ s ∧
      0 ≤ (q₁ : ℝ) := by
    rcases lt_or_ge ((s : ℝ) - ε / 2) 0 with hs0 | hs_pos
    · exact ⟨0, by simp; linarith, by simp, by norm_num⟩
    · obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (show (s : ℝ) - ε / 2 < s by linarith)
      exact ⟨q₁, h1, h2.le, (hs_pos.trans_lt h1).le⟩
  have hsub : ∀ u ∈ Set.Icc (Real.toNNReal q₁) (Real.toNNReal q₂),
      α < twoBarrierReflect α β x u := fun u hu ↦ hball <| by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
    have hu1 : (q₁ : ℝ) ≤ u := Real.coe_toNNReal _ hq₁_nn ▸ by exact_mod_cast hu.1
    have hu2 : (u : ℝ) ≤ q₂ := Real.coe_toNNReal _ hq₂_nn ▸ by exact_mod_cast hu.2
    exact ⟨by linarith, by linarith⟩
  refine Set.mem_iUnion.mpr ⟨(q₁, q₂), ?_⟩
  rw [show A (q₁, q₂) = Set.Icc (Real.toNNReal q₁) (Real.toNNReal q₂) from ite_eq_left hsub]
  exact ⟨Real.toNNReal_le_iff_le_coe.mpr hq₁s, (Real.le_toNNReal_iff_coe_le hq₂_nn).mpr hsq₂.le⟩

/-- Almost everywhere with respect to `(twoBarrierStieltjesNeg α β hαβ x hx).measure`, the
reflected path lies on the upper barrier $\beta$. -/
theorem ae_eq_beta_twoBarrierStieltjesNeg {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    ∀ᵐ s ∂(twoBarrierStieltjesNeg α β hαβ x hx).measure, twoBarrierReflect α β x s = β := by
  rw [twoBarrierStieltjesNeg_eq_mirror]
  filter_upwards [ae_eq_alpha_twoBarrierStieltjesPos hαβ (continuous_const.sub hx)] with s hs
  change twoBarrierReflect α β (fun s ↦ α + β - x s) s = α at hs
  linarith [twoBarrierReflect_eq_mirror hαβ hx s]

/-- Bochner integrability of $s \mapsto g(z_s)$ on $(0, T]$ against $d\ell^+_s$. -/
theorem integrableOn_comp_twoBarrierReflect_pos {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (g : ℝ → ℝ) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ g (twoBarrierReflect α β x s)) (Set.Ioc 0 T)
      (twoBarrierStieltjesPos α β hαβ x hx).measure := by
  have hfin : (twoBarrierStieltjesPos α β hαβ x hx).measure (Set.Ioc 0 T) ≠ ⊤ := by
    simp [StieltjesFunction.measure_Ioc]
  exact (integrableOn_const (C := g α) hfin).congr_fun_ae
    (ae_restrict_of_ae ((ae_eq_alpha_twoBarrierStieltjesPos hαβ hx).mono fun s hs ↦ by
      change g α = g (twoBarrierReflect α β x s); rw [hs]))

/-- Bochner integrability of $s \mapsto g(z_s)$ on $(0, T]$ against $d\ell^-_s$. -/
theorem integrableOn_comp_twoBarrierReflect_neg {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (g : ℝ → ℝ) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ g (twoBarrierReflect α β x s)) (Set.Ioc 0 T)
      (twoBarrierStieltjesNeg α β hαβ x hx).measure := by
  rw [twoBarrierStieltjesNeg_eq_mirror]
  exact (integrableOn_comp_twoBarrierReflect_pos hαβ (x := fun s ↦ α + β - x s)
    (continuous_const.sub hx) (fun u ↦ g (α + β - u)) T).congr_fun
    (fun s _ ↦ by
      change g (α + β - twoBarrierReflect α β (fun s ↦ α + β - x s) s) =
        g (twoBarrierReflect α β x s)
      rw [← twoBarrierReflect_eq_mirror hαβ hx s]) measurableSet_Ioc

/-- Stieltjes boundary-support integral at the lower barrier $\alpha$:
$\int_{(0, T]} g(z_s)\,d\ell^+_s = g(\alpha)\,(\ell^+_T - \ell^+_0)$. -/
theorem setIntegral_comp_twoBarrierReflect_pos {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (g : ℝ → ℝ) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T, g (twoBarrierReflect α β x s)
      ∂(twoBarrierStieltjesPos α β hαβ x hx).measure =
      g α * (twoBarrierRegPos α β x T - twoBarrierRegPos α β x 0) := by
  rw [setIntegral_congr_ae measurableSet_Ioc
      ((ae_eq_alpha_twoBarrierStieltjesPos hαβ hx).mono fun s hs _ ↦ by rw [hs]),
    setIntegral_const, Measure.real, StieltjesFunction.measure_Ioc,
    twoBarrierStieltjesPos_apply, twoBarrierStieltjesPos_apply,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (monotone_twoBarrierRegPos hαβ hx (by exact bot_le : (0 : ℝ≥0) ≤ T))),
    smul_eq_mul, mul_comm]

/-- Stieltjes boundary-support integral at the upper barrier $\beta$:
$\int_{(0, T]} g(z_s)\,d\ell^-_s = g(\beta)\,(\ell^-_T - \ell^-_0)$. -/
theorem setIntegral_comp_twoBarrierReflect_neg {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (g : ℝ → ℝ) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T, g (twoBarrierReflect α β x s)
      ∂(twoBarrierStieltjesNeg α β hαβ x hx).measure =
      g β * (twoBarrierRegNeg α β x T - twoBarrierRegNeg α β x 0) := by
  rw [twoBarrierStieltjesNeg_eq_mirror]
  have hcongr : ∫ s in Set.Ioc (0 : ℝ≥0) T, g (twoBarrierReflect α β x s)
      ∂(twoBarrierStieltjesPos α β hαβ (fun s ↦ α + β - x s) (continuous_const.sub hx)).measure =
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (fun u ↦ g (α + β - u)) (twoBarrierReflect α β (fun s ↦ α + β - x s) s)
        ∂(twoBarrierStieltjesPos α β hαβ (fun s ↦ α + β - x s)
          (continuous_const.sub hx)).measure :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [twoBarrierReflect_eq_mirror hαβ hx s]
  rw [hcongr, setIntegral_comp_twoBarrierReflect_pos hαβ (x := fun s ↦ α + β - x s)
      (continuous_const.sub hx) (fun u ↦ g (α + β - u)) T,
    ← twoBarrierRegNeg_eq_mirror hαβ hx T, ← twoBarrierRegNeg_eq_mirror hαβ hx 0]
  ring_nf

/-- Boundary-indicator Stieltjes integral at the lower barrier $\alpha$:
$\int_{(0, T]} \mathbf{1}_{\{\alpha\}}(z_s)\,d\ell^+_s = \ell^+_T - \ell^+_0$. -/
theorem setIntegral_indicator_singleton_twoBarrierReflect_pos {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T,
      ({α} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (twoBarrierReflect α β x s)
      ∂(twoBarrierStieltjesPos α β hαβ x hx).measure =
      twoBarrierRegPos α β x T - twoBarrierRegPos α β x 0 := by
  rw [setIntegral_comp_twoBarrierReflect_pos hαβ hx]; simp

/-- Boundary-indicator Stieltjes integral at the upper barrier $\beta$:
$\int_{(0, T]} \mathbf{1}_{\{\beta\}}(z_s)\,d\ell^-_s = \ell^-_T - \ell^-_0$. -/
theorem setIntegral_indicator_singleton_twoBarrierReflect_neg {α β : ℝ} (hαβ : α < β)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) :
    ∫ s in Set.Ioc (0 : ℝ≥0) T,
      ({β} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (twoBarrierReflect α β x s)
      ∂(twoBarrierStieltjesNeg α β hαβ x hx).measure =
      twoBarrierRegNeg α β x T - twoBarrierRegNeg α β x 0 := by
  rw [setIntegral_comp_twoBarrierReflect_neg hαβ hx]; simp

/-- Preservation of `MeasureTheory.StronglyAdapted` by `RoughPath.twoBarrierRegPos` for processes
with continuous sample paths when $\alpha < \beta$. -/
theorem StronglyAdapted.twoBarrierRegPos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {α β : ℝ} (hαβ : α < β)
    (hX_ad : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) :
    StronglyAdapted ℱ (fun t ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ X s ω) t) := by
  intro t
  let clampT : ℝ → Set.Icc (0 : ℝ) t := fun u ↦
    ⟨min (t : ℝ) (max 0 u), le_min t.coe_nonneg (le_max_left 0 u), min_le_left _ _⟩
  let lift : C(Set.Icc (0 : ℝ) t, ℝ) → ℝ → ℝ := fun f u ↦ f (clampT u)
  have hlift_cont : ∀ f : C(Set.Icc (0 : ℝ) t, ℝ), ContinuousOn (lift f) (Set.Icc 0 t) := fun f ↦
    (f.continuous.comp
      ((continuous_const.min (continuous_const.max continuous_id)).subtype_mk _)).continuousOn
  have hΦ_cont : Continuous
      (fun f : C(Set.Icc (0 : ℝ) t, ℝ) ↦ twoBarrierRegPosOn α β 0 t (lift f) t) := by
    rw [continuous_iff_continuousAt]; intro f
    have hunif : TendstoUniformlyOn (fun g ↦ lift g) (lift f) (𝓝 f) (Set.Icc 0 t) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds f hε] with g hg u _
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by simpa [dist_comm] using hg)
    exact (tendstoUniformlyOn_twoBarrierRegPosOn hαβ (hlift_cont f)
      (Eventually.of_forall hlift_cont) hunif).tendsto_at ⟨t.coe_nonneg, le_rfl⟩
  let gPath : Ω → C(Set.Icc (0 : ℝ) t, ℝ) := fun ω ↦
    ⟨fun s ↦ X s.val.toNNReal ω,
      (hX_cont ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)⟩
  have hg_meas : Measurable[ℱ t] gPath := by
    rw [measurable_iff_comap_le, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
      MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s; rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    exact (hX_ad.stronglyMeasurable_le (Real.toNNReal_le_iff_le_coe.mpr s.property.2)).measurable
  have hΦg_eq : (fun ω ↦ twoBarrierRegPosOn α β 0 t (lift (gPath ω)) t) =
      fun ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ X s ω) t := by
    funext ω
    have hcongr : ∀ u ∈ Set.Icc (0 : ℝ) t, lift (gPath ω) u = X u.toNNReal ω := fun u hu ↦ by
      dsimp [lift, gPath, clampT]; rw [max_eq_right hu.1, min_eq_right hu.2]
    rcases isTwoBarrierSkorokhodOn_twoBarrierReflectOn hαβ (hlift_cont (gPath ω)) with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hsol_x : IsTwoBarrierSkorokhodOn (fun u ↦ X u.toNNReal ω)
        (twoBarrierReflectOn α β 0 t (lift (gPath ω)))
        (twoBarrierRegPosOn α β 0 t (lift (gPath ω)))
        (twoBarrierRegNegOn α β 0 t (lift (gPath ω))) α β 0 t :=
      ⟨fun u hu ↦ by rw [h1 u hu, hcongr u hu], h2,
        by rw [h3, hcongr 0 ⟨le_rfl, t.coe_nonneg⟩], by rw [h4, hcongr 0 ⟨le_rfl, t.coe_nonneg⟩],
        h5, h6, h7, h8⟩
    rw [twoBarrierRegPos_eq_twoBarrierRegPosOn hαβ (hX_cont ω) le_rfl]
    exact hsol_x.eq_twoBarrierRegPosOn hαβ ((hX_cont ω).comp continuous_real_toNNReal).continuousOn
      (continuousOn_twoBarrierRegPosOn hαβ (hlift_cont (gPath ω)))
      (continuousOn_twoBarrierRegNegOn hαβ (hlift_cont (gPath ω))) ⟨t.coe_nonneg, le_rfl⟩
  change StronglyMeasurable[ℱ t] (fun ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ X s ω) t)
  rw [← hΦg_eq]
  exact (hΦ_cont.measurable.comp hg_meas).stronglyMeasurable

/-- Preservation of `MeasureTheory.StronglyAdapted` by `RoughPath.twoBarrierRegNeg` for processes
with continuous sample paths when $\alpha < \beta$. -/
theorem StronglyAdapted.twoBarrierRegNeg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {α β : ℝ} (hαβ : α < β)
    (hX_ad : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) :
    StronglyAdapted ℱ (fun t ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ X s ω) t) := by
  have hpos := StronglyAdapted.twoBarrierRegPos hαβ
    ((stronglyAdapted_const ℱ (α + β)).sub hX_ad) fun ω ↦ continuous_const.sub (hX_cont ω)
  intro t; change StronglyMeasurable[ℱ t] (fun ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ X s ω) t)
  rw [show (fun ω ↦ RoughPath.twoBarrierRegNeg α β (fun s ↦ X s ω) t) =
      (fun ω ↦ RoughPath.twoBarrierRegPos α β (fun s ↦ α + β - X s ω) t) from
    funext fun ω ↦ twoBarrierRegNeg_eq_mirror hαβ (hX_cont ω) t]
  exact hpos t

/-- Preservation of `MeasureTheory.StronglyAdapted` by `RoughPath.twoBarrierReflect` for processes
with continuous sample paths when $\alpha < \beta$. -/
theorem StronglyAdapted.twoBarrierReflect
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} {α β : ℝ} (hαβ : α < β)
    (hX_ad : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) :
    StronglyAdapted ℱ (fun t ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ X s ω) t) := by
  have hcomb := (hX_ad.add (StronglyAdapted.twoBarrierRegPos hαβ hX_ad hX_cont)).sub
    (StronglyAdapted.twoBarrierRegNeg hαβ hX_ad hX_cont)
  intro t
  change StronglyMeasurable[ℱ t] (fun ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ X s ω) t)
  rw [show (fun ω ↦ RoughPath.twoBarrierReflect α β (fun s ↦ X s ω) t) =
      (fun ω ↦ X t ω + RoughPath.twoBarrierRegPos α β (fun s ↦ X s ω) t -
        RoughPath.twoBarrierRegNeg α β (fun s ↦ X s ω) t) from
    funext fun ω ↦ twoBarrierReflect_eq_add_sub α β (fun s ↦ X s ω) t]
  exact hcomb t

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Genuine two-sided reflection witness exhibiting zero initial regulators and strictly positive
terminal regulators on both barriers over $[0, 2]$. -/
theorem exists_isTwoBarrierSkorokhodOn_both_pos :
    ∃ x z ℓPos ℓNeg : ℝ → ℝ,
      ContinuousOn x (Set.Icc 0 2) ∧ ContinuousOn z (Set.Icc 0 2) ∧
      ContinuousOn ℓPos (Set.Icc 0 2) ∧ ContinuousOn ℓNeg (Set.Icc 0 2) ∧
      IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg 0 1 0 2 ∧
      ℓPos 0 = 0 ∧ ℓNeg 0 = 0 ∧ 0 < ℓPos 2 ∧ 0 < ℓNeg 2 := by
  let x : ℝ → ℝ := fun t ↦ 4 * t ^ 2 - 4 * t
  have hx : ContinuousOn x (Set.Icc 0 2) :=
    ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨z, ℓPos, ℓNeg, hz, hℓPos, hℓNeg, hsol⟩ :=
    exists_isTwoBarrierSkorokhodOn (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num) hx
  obtain ⟨hp0, hn0⟩ := hsol.ℓPos_left_eq_zero_and_ℓNeg_left_eq_zero (by dsimp [x]; norm_num)
  have hpos_half : 1 ≤ ℓPos (1 / 2) := by
    have heq := hsol.1 (1 / 2) (by norm_num)
    have hz_ge := (hsol.2.1 (1 / 2) (by norm_num)).1
    have hn_ge := hsol.nonneg_ℓNeg (show (1 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    have hx_val : x (1 / 2) = -1 := by dsimp [x]; norm_num
    linarith
  have hpos_2 : 1 ≤ ℓPos 2 :=
    hpos_half.trans (hsol.2.2.2.2.1 (by norm_num) (by norm_num) (by norm_num))
  have hneg_2 : 8 ≤ ℓNeg 2 := by
    have heq := hsol.1 2 (by norm_num)
    have hz_le := (hsol.2.1 2 (by norm_num)).2
    have hx_val : x 2 = 8 := by dsimp [x]; norm_num
    linarith
  exact ⟨x, z, ℓPos, ℓNeg, hx, hz, hℓPos, hℓNeg, hsol, hp0, hn0, by linarith, by linarith⟩

/-- Sharpness of the state-interval hypothesis $\alpha \le \beta$. -/
theorem not_isTwoBarrierSkorokhodOn_of_lt {x z ℓPos ℓNeg : ℝ → ℝ} {α β a b : ℝ}
    (hβα : β < α) (hab : a ≤ b) : ¬ IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg α β a b := by
  intro hsol; obtain ⟨h1, h2⟩ := hsol.2.1 a ⟨le_rfl, hab⟩; linarith

/-- Non-tautology witness on a valid state and time interval. -/
theorem exists_not_isTwoBarrierSkorokhodOn :
    ∃ x z ℓPos ℓNeg : ℝ → ℝ, ¬ IsTwoBarrierSkorokhodOn x z ℓPos ℓNeg 0 1 0 1 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, ?_⟩
  intro hsol; have hp0 := hsol.2.2.1; norm_num at hp0

end RoughPath

module

public import PaperLib.Statistics.Dependence.Copula.Basic

/-!
# The Ali–Mikhail–Haq Parametric Copula Family

This module constructs the Ali–Mikhail–Haq bivariate parametric copula family
`C^{AMH}_δ(u, v) = u v / (1 + δ(1 - u)(1 - v))` for `δ ∈ [-1, 1]` (with `C^{AMH}_{-1}(0, 0) = 0`),
proving copula validity uniformly across `[-1, 1]` via a multiaffine corner reduction of the
planar rectangle volume, together with symmetry, survival-copula algebra, concordance antitonicity
in `δ`, and quadrant dominance relative to `Copula.indep`.

## Main declarations

* `ProbabilityTheory.Copula.aliMikhailHaqDenom`,
  `ProbabilityTheory.Copula.aliMikhailHaqDenom_nonneg`,
  `ProbabilityTheory.Copula.aliMikhailHaqDenom_pos`: the denominator kernel
  `1 + δ(1 - u)(1 - v)` and its sharp nonnegativity and positivity bounds on `[0, 1]²`.
* `ProbabilityTheory.Copula.aliMikhailHaq`, `ProbabilityTheory.Copula.aliMikhailHaq_apply`,
  `ProbabilityTheory.Copula.aliMikhailHaq_eq_ite`: bundled Ali–Mikhail–Haq copulas on `[-1, 1]`.
* `ProbabilityTheory.Copula.aliMikhailHaq_zero`, `ProbabilityTheory.Copula.swap_aliMikhailHaq`,
  `ProbabilityTheory.Copula.mul_survival_aliMikhailHaq`,
  `ProbabilityTheory.Copula.survival_aliMikhailHaq_apply`: specialization to `Copula.indep`,
  symmetry, and explicit survival-copula identities.
* `ProbabilityTheory.Copula.aliMikhailHaq_anti`,
  `ProbabilityTheory.Copula.aliMikhailHaq_strictAnti`,
  `ProbabilityTheory.Copula.indep_le_aliMikhailHaq`,
  `ProbabilityTheory.Copula.aliMikhailHaq_le_indep`,
  `ProbabilityTheory.Copula.aliMikhailHaq_neg_half_ne_pos_half`: concordance antitonicity in `δ`,
  positive/negative quadrant dominance relative to `Copula.indep`, and distinctness at `δ = ±1/2`.

## References

* Enrique de Amo, David García-Fernández, José Juan Quesada-Molina, Manuel Úbeda-Flores,
  *Modeling directional monotonicity with copulas*, arXiv:2501.03350 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set

namespace ProbabilityTheory

namespace Copula

/-! ### Ali–Mikhail–Haq Denominator Kernel and Multiaffine Positivity -/

/-- Denominator kernel `1 + δ(1 - u)(1 - v)` of the Ali–Mikhail–Haq copula on
`unitInterval × unitInterval`. -/
def aliMikhailHaqDenom (δ : ℝ) (u v : unitInterval) : ℝ :=
  1 + δ * (1 - (u : ℝ)) * (1 - (v : ℝ))

/-- Definitional unfolding of `Copula.aliMikhailHaqDenom`. -/
theorem aliMikhailHaqDenom_def (δ : ℝ) (u v : unitInterval) :
    aliMikhailHaqDenom δ u v = 1 + δ * (1 - (u : ℝ)) * (1 - (v : ℝ)) := (rfl)

/-- Pointwise evaluation of `Copula.aliMikhailHaqDenom`. -/
@[simp, grind =] theorem aliMikhailHaqDenom_apply (δ : ℝ) (u v : unitInterval) :
    aliMikhailHaqDenom δ u v = 1 + δ * (1 - (u : ℝ)) * (1 - (v : ℝ)) := (rfl)

/-- Nonnegativity of `aliMikhailHaqDenom δ u v` for all `δ ∈ [-1, 1]` and
`u, v ∈ unitInterval`. -/
theorem aliMikhailHaqDenom_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    0 ≤ aliMikhailHaqDenom δ u v := by
  rw [aliMikhailHaqDenom_def]
  have hp0 : 0 ≤ (1 - (u : ℝ)) * (1 - (v : ℝ)) :=
    mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
  have hp1 : (1 - (u : ℝ)) * (1 - (v : ℝ)) ≤ 1 := by
    nlinarith [unitInterval.nonneg u, unitInterval.nonneg v,
      unitInterval.le_one u, unitInterval.le_one v]
  nlinarith [hδ.1]

/-- Strict positivity of `aliMikhailHaqDenom δ u v` for `δ ∈ [-1, 1]` whenever `u ≠ 0`, `v ≠ 0`,
or `-1 < δ`. -/
theorem aliMikhailHaqDenom_pos {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {u v : unitInterval}
    (h : u ≠ 0 ∨ v ≠ 0 ∨ -1 < δ) : 0 < aliMikhailHaqDenom δ u v := by
  rw [aliMikhailHaqDenom_def]
  have hu0 := unitInterval.nonneg u
  have hv0 := unitInterval.nonneg v
  have hu1 := unitInterval.one_sub_nonneg u
  have hv1 := unitInterval.one_sub_nonneg v
  have hp0 : 0 ≤ (1 - (u : ℝ)) * (1 - (v : ℝ)) := mul_nonneg hu1 hv1
  have hp1 : (1 - (u : ℝ)) * (1 - (v : ℝ)) ≤ 1 := by nlinarith
  rcases h with hu | hv | hδ'
  · have hup : 0 < (u : ℝ) := lt_of_le_of_ne hu0 fun h0 ↦ hu (Subtype.ext h0.symm)
    have hplt : (1 - (u : ℝ)) * (1 - (v : ℝ)) < 1 := by nlinarith
    nlinarith [hδ.1]
  · have hvp : 0 < (v : ℝ) := lt_of_le_of_ne hv0 fun h0 ↦ hv (Subtype.ext h0.symm)
    have hplt : (1 - (u : ℝ)) * (1 - (v : ℝ)) < 1 := by nlinarith
    nlinarith [hδ.1]
  · rcases eq_or_lt_of_le hp0 with hpz | hpp
    · rw [mul_assoc, ← hpz, mul_zero, add_zero]; exact zero_lt_one
    · nlinarith

private lemma affine_nonneg {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : 0 ≤ b) (h1 : 0 ≤ a + b) : 0 ≤ a * t + b := by
  have hlin : a * t + b = (1 - t) * b + t * (a + b) := by ring
  rw [hlin]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h0) (mul_nonneg ht.1 h1)

private lemma affine_nonneg_of_eq {f : ℝ → ℝ} (hf : ∀ t, f t = (f 1 - f 0) * t + f 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) : 0 ≤ f t := by
  rw [hf t]
  exact affine_nonneg ht h0 (by linarith)

private def amhPoly (δ x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  (1 - δ + δ * (y₁ + y₂)) + δ * (1 + δ * y₁ * y₂) * (x₁ + x₂) +
    δ ^ 2 * (y₁ + y₂ - y₁ * y₂ + δ * y₁ * y₂) * x₁ * x₂

private lemma amhPoly_corner {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1)
    (hy₁ : y₁ = 0 ∨ y₁ = 1) (hy₂ : y₂ = 0 ∨ y₂ = 1) :
    0 ≤ amhPoly δ x₁ x₂ y₁ y₂ := by
  have h1 : 0 ≤ 1 + δ := by linarith [hδ.1]
  have h2 : 0 ≤ 1 - δ := by linarith [hδ.2]
  have hsq1 : 0 ≤ (1 + δ) ^ 2 := sq_nonneg (1 + δ)
  have hsqd : 0 ≤ δ ^ 2 := sq_nonneg δ
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
    dsimp [amhPoly] <;> nlinarith

private lemma amhPoly_y₂ {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1)
    (hy₁ : y₁ = 0 ∨ y₁ = 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ amhPoly δ x₁ x₂ y₁ y₂ :=
  affine_nonneg_of_eq (f := fun t ↦ amhPoly δ x₁ x₂ y₁ t)
    (fun _ ↦ by dsimp [amhPoly]; ring) hy₂
    (amhPoly_corner hδ hx₁ hx₂ hy₁ (Or.inl rfl))
    (amhPoly_corner hδ hx₁ hx₂ hy₁ (Or.inr rfl))

private lemma amhPoly_y₁ {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ = 0 ∨ x₂ = 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ amhPoly δ x₁ x₂ y₁ y₂ :=
  affine_nonneg_of_eq (f := fun t ↦ amhPoly δ x₁ x₂ t y₂)
    (fun _ ↦ by dsimp [amhPoly]; ring) hy₁
    (amhPoly_y₂ hδ hx₁ hx₂ (Or.inl rfl) hy₂)
    (amhPoly_y₂ hδ hx₁ hx₂ (Or.inr rfl) hy₂)

private lemma amhPoly_x₂ {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ = 0 ∨ x₁ = 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ amhPoly δ x₁ x₂ y₁ y₂ :=
  affine_nonneg_of_eq (f := fun t ↦ amhPoly δ x₁ t y₁ y₂)
    (fun _ ↦ by dsimp [amhPoly]; ring) hx₂
    (amhPoly_y₁ hδ hx₁ (Or.inl rfl) hy₁ hy₂)
    (amhPoly_y₁ hδ hx₁ (Or.inr rfl) hy₁ hy₂)

private lemma amhPoly_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ amhPoly δ x₁ x₂ y₁ y₂ :=
  affine_nonneg_of_eq (f := fun t ↦ amhPoly δ t x₂ y₁ y₂)
    (fun _ ↦ by dsimp [amhPoly]; ring) hx₁
    (amhPoly_x₂ hδ (Or.inl rfl) hx₂ hy₁ hy₂)
    (amhPoly_x₂ hδ (Or.inr rfl) hx₂ hy₁ hy₂)

private lemma amh_edge_diff_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1)
    (u : unitInterval) {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) :
    0 ≤ ((u : ℝ) * v₂) / aliMikhailHaqDenom δ u v₂ -
      ((u : ℝ) * v₁) / aliMikhailHaqDenom δ u v₁ := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hd₁ : 0 < aliMikhailHaqDenom δ u v₁ := aliMikhailHaqDenom_pos hδ (Or.inl hu)
    have hd₂ : 0 < aliMikhailHaqDenom δ u v₂ := aliMikhailHaqDenom_pos hδ (Or.inl hu)
    have hid :
        ((u : ℝ) * v₂) / aliMikhailHaqDenom δ u v₂ -
          ((u : ℝ) * v₁) / aliMikhailHaqDenom δ u v₁ =
        ((u : ℝ) * ((v₂ : ℝ) - v₁) * (1 + δ * (1 - (u : ℝ)))) /
          (aliMikhailHaqDenom δ u v₂ * aliMikhailHaqDenom δ u v₁) := by
      rw [div_sub_div _ _ hd₂.ne' hd₁.ne']
      congr 1
      simp only [aliMikhailHaqDenom_def]
      ring
    rw [hid]
    have hfac : 0 ≤ 1 + δ * (1 - (u : ℝ)) := by
      nlinarith [hδ.1, unitInterval.nonneg u, unitInterval.one_sub_nonneg u]
    exact div_nonneg (mul_nonneg (mul_nonneg (unitInterval.nonneg u) (sub_nonneg.mpr hv)) hfac)
      (mul_pos hd₂ hd₁).le

private lemma amh_rectVol_nonneg {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1)
    {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ ((u₂ : ℝ) * v₂) / aliMikhailHaqDenom δ u₂ v₂ -
      ((u₂ : ℝ) * v₁) / aliMikhailHaqDenom δ u₂ v₁ -
      ((u₁ : ℝ) * v₂) / aliMikhailHaqDenom δ u₁ v₂ +
      ((u₁ : ℝ) * v₁) / aliMikhailHaqDenom δ u₁ v₁ := by
  by_cases hu₁ : u₁ = 0
  · subst hu₁
    simpa [aliMikhailHaqDenom_def] using amh_edge_diff_nonneg hδ u₂ hv
  · by_cases hv₁ : v₁ = 0
    · subst hv₁
      have hsymm (a b : unitInterval) :
          ((a : ℝ) * b) / aliMikhailHaqDenom δ a b =
            ((b : ℝ) * a) / aliMikhailHaqDenom δ b a := by
        simp only [aliMikhailHaqDenom_def]; ring
      rw [hsymm u₂ v₂, hsymm u₁ v₂]
      simpa using amh_edge_diff_nonneg hδ v₂ hu
    · have hu₂ : u₂ ≠ 0 :=
        fun h ↦ hu₁ (le_antisymm (hu.trans_eq h) (unitInterval.nonneg' (t := u₁)))
      have h22 : 0 < aliMikhailHaqDenom δ u₂ v₂ := aliMikhailHaqDenom_pos hδ (Or.inl hu₂)
      have h21 : 0 < aliMikhailHaqDenom δ u₂ v₁ := aliMikhailHaqDenom_pos hδ (Or.inl hu₂)
      have h12 : 0 < aliMikhailHaqDenom δ u₁ v₂ := aliMikhailHaqDenom_pos hδ (Or.inl hu₁)
      have h11 : 0 < aliMikhailHaqDenom δ u₁ v₁ := aliMikhailHaqDenom_pos hδ (Or.inl hu₁)
      have hid :
          ((u₂ : ℝ) * v₂) / aliMikhailHaqDenom δ u₂ v₂ -
            ((u₂ : ℝ) * v₁) / aliMikhailHaqDenom δ u₂ v₁ -
            ((u₁ : ℝ) * v₂) / aliMikhailHaqDenom δ u₁ v₂ +
            ((u₁ : ℝ) * v₁) / aliMikhailHaqDenom δ u₁ v₁ =
          ((u₂ : ℝ) - u₁) * ((v₂ : ℝ) - v₁) *
            amhPoly δ (1 - (u₁ : ℝ)) (1 - (u₂ : ℝ)) (1 - (v₁ : ℝ)) (1 - (v₂ : ℝ)) /
            (aliMikhailHaqDenom δ u₂ v₂ * aliMikhailHaqDenom δ u₂ v₁ *
              aliMikhailHaqDenom δ u₁ v₂ * aliMikhailHaqDenom δ u₁ v₁) := by
        rw [show ∀ a b c d : ℝ, a - b - c + d = (a - b) - (c - d) from fun _ _ _ _ ↦ by ring,
          div_sub_div _ _ h22.ne' h21.ne', div_sub_div _ _ h12.ne' h11.ne',
          div_sub_div _ _ (mul_ne_zero h22.ne' h21.ne') (mul_ne_zero h12.ne' h11.ne'),
          ← mul_assoc (aliMikhailHaqDenom δ u₂ v₂ * aliMikhailHaqDenom δ u₂ v₁)]
        congr 1
        simp only [aliMikhailHaqDenom_def, amhPoly]
        ring
      rw [hid]
      have one_sub_mem (t : unitInterval) : 1 - (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨unitInterval.one_sub_nonneg t, by linarith [unitInterval.nonneg t]⟩
      have hpoly := amhPoly_nonneg hδ (one_sub_mem u₁) (one_sub_mem u₂)
        (one_sub_mem v₁) (one_sub_mem v₂)
      have hden : 0 < aliMikhailHaqDenom δ u₂ v₂ * aliMikhailHaqDenom δ u₂ v₁ *
          aliMikhailHaqDenom δ u₁ v₂ * aliMikhailHaqDenom δ u₁ v₁ :=
        mul_pos (mul_pos (mul_pos h22 h21) h12) h11
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)) hpoly)
        hden.le

/-! ### Bundled Ali–Mikhail–Haq Copulas, Survival Formula, and Concordance Ordering -/

/-- The **Ali–Mikhail–Haq copula** `C^{AMH}_δ(u, v) = u v / (1 + δ(1 - u)(1 - v))` for
`δ ∈ [-1, 1]` (with `C^{AMH}_{-1}(0, 0) = 0`). -/
def aliMikhailHaq (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) : Copula where
  toFun u v := ((u : ℝ) * v) / (1 + δ * (1 - (u : ℝ)) * (1 - (v : ℝ)))
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp
  rectVol_nonneg' _ _ _ _ hu hv := amh_rectVol_nonneg hδ hu hv

/-- Definitional unfolding of `Copula.aliMikhailHaq`. -/
theorem aliMikhailHaq_def (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    aliMikhailHaq δ hδ u v = ((u : ℝ) * v) / aliMikhailHaqDenom δ u v := by
  rw [← toFun_eq_coe]; rfl

/-- Pointwise evaluation of `Copula.aliMikhailHaq`. -/
@[simp, grind =] theorem aliMikhailHaq_apply (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1)
    (u v : unitInterval) :
    aliMikhailHaq δ hδ u v = ((u : ℝ) * v) / (1 + δ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := by
  rw [← toFun_eq_coe]; rfl

/-- Guarded evaluation of `Copula.aliMikhailHaq` isolating the boundary axes `u = 0 ∨ v = 0`
so the denominator in the remaining branch is strictly positive on `δ ∈ [-1, 1]`. -/
theorem aliMikhailHaq_eq_ite (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    aliMikhailHaq δ hδ u v =
      if u = 0 ∨ v = 0 then 0 else ((u : ℝ) * v) / aliMikhailHaqDenom δ u v := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · exact aliMikhailHaq_def δ hδ u v

/-- At parameter `δ = 0`, the Ali–Mikhail–Haq copula reduces to the independence copula
`Copula.indep`. -/
@[simp] theorem aliMikhailHaq_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    aliMikhailHaq 0 h0 = indep := by
  ext u v; simp

/-- Every Ali–Mikhail–Haq copula is symmetric under coordinate transposition. -/
@[simp] theorem swap_aliMikhailHaq (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) :
    (aliMikhailHaq δ hδ).swap = aliMikhailHaq δ hδ := by
  ext u v; simp only [swap_apply, aliMikhailHaq_apply]; ring

/-- Cleared-denominator identity for the survival copula of `Copula.aliMikhailHaq δ hδ`, valid
unconditionally on `[-1, 1] × [0, 1]²` (including the singular point `(-1, 1, 1)` where both
sides vanish). -/
theorem mul_survival_aliMikhailHaq (δ : ℝ) (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    (1 + δ * (u : ℝ) * v) * (aliMikhailHaq δ hδ).survival u v =
      (u : ℝ) * v * (1 + δ * ((u : ℝ) + v - 1)) := by
  rw [survival_apply, aliMikhailHaq_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
  have hden : 1 + δ * (1 - (1 - (u : ℝ))) * (1 - (1 - (v : ℝ))) = 1 + δ * (u : ℝ) * v := by ring
  rw [hden]
  by_cases h0 : 1 + δ * (u : ℝ) * v = 0
  · have hu0 := unitInterval.nonneg u
    have hv0 := unitInterval.nonneg v
    have hu1 := unitInterval.le_one u
    have hv1 := unitInterval.le_one v
    have huv1 : (u : ℝ) * v ≤ 1 := by nlinarith
    have huv_eq : (u : ℝ) * v = 1 := by nlinarith [hδ.1, mul_nonneg hu0 hv0]
    have hu_eq : (u : ℝ) = 1 := by nlinarith
    have hv_eq : (v : ℝ) = 1 := by nlinarith
    have hδ_eq : δ = -1 := by nlinarith
    rw [h0, zero_mul, hu_eq, hv_eq, hδ_eq]; norm_num
  · field_simp [h0]
    ring

/-- Explicit survival-copula evaluation for `Copula.aliMikhailHaq δ hδ` whenever
`1 + δ u v > 0`. -/
theorem survival_aliMikhailHaq_apply {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) {u v : unitInterval}
    (hpos : 0 < 1 + δ * (u : ℝ) * v) :
    (aliMikhailHaq δ hδ).survival u v =
      ((u : ℝ) * v * (1 + δ * ((u : ℝ) + v - 1))) / (1 + δ * (u : ℝ) * v) :=
  (eq_div_of_mul_eq hpos.ne'
    (by rw [mul_comm]; exact mul_survival_aliMikhailHaq δ hδ u v))

/-- **Parameter antitonicity of the Ali–Mikhail–Haq family**: if `-1 ≤ δ₁ ≤ δ₂ ≤ 1`, then
`aliMikhailHaq δ₂ hδ₂ ≤ aliMikhailHaq δ₁ hδ₁` in the concordance order. -/
theorem aliMikhailHaq_anti {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hδ₂ : δ₂ ∈ Set.Icc (-1 : ℝ) 1) (h₁₂ : δ₁ ≤ δ₂) :
    aliMikhailHaq δ₂ hδ₂ ≤ aliMikhailHaq δ₁ hδ₁ := by
  rw [le_def]
  intro u v
  by_cases hu : u = 0
  · subst hu; simp
  · rw [aliMikhailHaq_def, aliMikhailHaq_def]
    have hpos₁ : 0 < aliMikhailHaqDenom δ₁ u v := aliMikhailHaqDenom_pos hδ₁ (Or.inl hu)
    have hp0 : 0 ≤ (1 - (u : ℝ)) * (1 - (v : ℝ)) :=
      mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
    have hden_le : aliMikhailHaqDenom δ₁ u v ≤ aliMikhailHaqDenom δ₂ u v := by
      simp only [aliMikhailHaqDenom_def]; nlinarith
    exact div_le_div_of_nonneg_left
      (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg v)) hpos₁ hden_le

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **Strict parameter antitonicity of the Ali–Mikhail–Haq family**: if `-1 ≤ δ₁ < δ₂ ≤ 1`, then
`aliMikhailHaq δ₂ hδ₂ < aliMikhailHaq δ₁ hδ₁`. -/
theorem aliMikhailHaq_strictAnti {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hδ₂ : δ₂ ∈ Set.Icc (-1 : ℝ) 1) (h₁₂ : δ₁ < δ₂) :
    aliMikhailHaq δ₂ hδ₂ < aliMikhailHaq δ₁ hδ₁ := by
  refine lt_of_le_of_ne (aliMikhailHaq_anti hδ₁ hδ₂ h₁₂.le) fun hEq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) hEq
  rw [aliMikhailHaq_apply, aliMikhailHaq_apply] at hval
  have h12 : (halfUnit : ℝ) = 1 / 2 := rfl
  rw [h12] at hval
  have hd₁ : 0 < 1 + δ₁ * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) := by nlinarith [hδ₁.1]
  have hd₂ : 0 < 1 + δ₂ * (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) := by nlinarith [hδ₂.1]
  have hlt : ((1 / 2 : ℝ) * (1 / 2)) / (1 + δ₂ * (1 - 1 / 2) * (1 - 1 / 2)) <
      ((1 / 2 : ℝ) * (1 / 2)) / (1 + δ₁ * (1 - 1 / 2) * (1 - 1 / 2)) :=
    div_lt_div_of_pos_left (by norm_num) hd₁ (by nlinarith)
  exact hlt.ne hval

/-- Positive quadrant dominance `Copula.indep ≤ Copula.aliMikhailHaq δ hδ` for `δ ∈ [-1, 0]`. -/
theorem indep_le_aliMikhailHaq {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (hδ₀ : δ ≤ 0) :
    indep ≤ aliMikhailHaq δ hδ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← aliMikhailHaq_zero h0]
  exact aliMikhailHaq_anti hδ h0 hδ₀

/-- Negative quadrant dominance `Copula.aliMikhailHaq δ hδ ≤ Copula.indep` for `δ ∈ [0, 1]`. -/
theorem aliMikhailHaq_le_indep {δ : ℝ} (hδ : δ ∈ Set.Icc (-1 : ℝ) 1) (hδ₀ : 0 ≤ δ) :
    aliMikhailHaq δ hδ ≤ indep := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [← aliMikhailHaq_zero h0]
  exact aliMikhailHaq_anti h0 hδ hδ₀

/-- The Ali–Mikhail–Haq copulas at `δ = -1 / 2` and `δ = 1 / 2` are distinct. -/
theorem aliMikhailHaq_neg_half_ne_pos_half :
    aliMikhailHaq (-1 / 2) ⟨by norm_num, by norm_num⟩ ≠
      aliMikhailHaq (1 / 2) ⟨by norm_num, by norm_num⟩ :=
  (aliMikhailHaq_strictAnti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).ne'

end Copula

end ProbabilityTheory

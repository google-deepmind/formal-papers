module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

/-!
# Non-Vertical Planar Lines and Planar Bands

This module develops non-vertical affine lines in $\mathbb{R}^2$, standard point-line duality,
crossing criteria on convex sets, and open/closed convex planar bands (`Convex.PlanarBand`).

## Main declarations

- `Convex.AffineLine2D`, `Convex.AffineLine2D.eval`, `Convex.AffineLine2D.carrier`,
  `Convex.AffineLine2D.dualLine`, `Convex.AffineLine2D.dualPoint`,
  `Convex.AffineLine2D.dualPoint_eval_sub_eq`, `Convex.AffineLine2D.dualPoint_mem_dualLine_iff`,
  `Convex.AffineLine2D.Crosses`, `Convex.AffineLine2D.crosses_of_mem_convex`,
  `Convex.AffineLine2D.interX`, `Convex.AffineLine2D.eval_interX_eq`.
- `Convex.PlanarBand`, `Convex.PlanarBand.closedSet`, `Convex.PlanarBand.openSet`,
  `Convex.PlanarBand.openSet_subset_closedSet`, `Convex.PlanarBand.convex_closedSet`,
  `Convex.PlanarBand.convex_openSet`.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Convex

/-! ### 1. Non-vertical 2D lines and point-line duality -/

/-- A non-vertical affine line $y = m x + b$ in $\mathbb{R}^2$, parameterized by its slope $m$
and $y$-intercept $b$. -/
@[ext]
structure AffineLine2D : Type where
  /-- Slope $m$ of the line $y = m x + b$. -/
  slope : ℝ
  /-- Vertical intercept $b$ of the line $y = m x + b$. -/
  intercept : ℝ

namespace AffineLine2D

/-- Evaluate a non-vertical line $y = m x + b$ at $x \in \mathbb{R}$. -/
def eval (L : AffineLine2D) (x : ℝ) : ℝ :=
  L.slope * x + L.intercept

/-- Unapplied definitional equation for `Convex.AffineLine2D.eval`. -/
theorem eval_def (L : AffineLine2D) :
    L.eval = fun x ↦ L.slope * x + L.intercept := by rfl

@[simp, grind =]
theorem eval_apply (L : AffineLine2D) (x : ℝ) :
    L.eval x = L.slope * x + L.intercept := by rfl

/-- The geometric carrier $\{p \in \mathbb{R}^2 \mid p_1 = L(p_0)\}$ of a non-vertical line. -/
def carrier (L : AffineLine2D) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = L.eval (p 0)}

/-- Definitional unfolding of `Convex.AffineLine2D.carrier`. -/
theorem carrier_def (L : AffineLine2D) :
    L.carrier = {p | p 1 = L.eval (p 0)} := by rfl

@[simp, grind =]
theorem mem_carrier_iff (L : AffineLine2D) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ L.carrier ↔ p 1 = L.eval (p 0) := by rfl

/-- Point-to-line dual of $p = (p_0, p_1) \in \mathbb{R}^2$, namely $y = p_0 x - p_1$. -/
def dualLine (p : EuclideanSpace ℝ (Fin 2)) : AffineLine2D :=
  ⟨p 0, -p 1⟩

/-- Definitional unfolding of `Convex.AffineLine2D.dualLine`. -/
theorem dualLine_def (p : EuclideanSpace ℝ (Fin 2)) :
    dualLine p = ⟨p 0, -p 1⟩ := by rfl

@[simp, grind =]
theorem dualLine_slope (p : EuclideanSpace ℝ (Fin 2)) :
    (dualLine p).slope = p 0 := by rfl

@[simp, grind =]
theorem dualLine_intercept (p : EuclideanSpace ℝ (Fin 2)) :
    (dualLine p).intercept = -p 1 := by rfl

/-- Line-to-point dual of $L : y = m x + b$, namely $(m, -b) \in \mathbb{R}^2$. -/
def dualPoint (L : AffineLine2D) : EuclideanSpace ℝ (Fin 2) :=
  !₂[L.slope, -L.intercept]

/-- Definitional unfolding of `Convex.AffineLine2D.dualPoint`. -/
theorem dualPoint_def (L : AffineLine2D) :
    dualPoint L = !₂[L.slope, -L.intercept] := by rfl

@[simp, grind =]
theorem dualPoint_zero (L : AffineLine2D) :
    dualPoint L 0 = L.slope := by rfl

@[simp, grind =]
theorem dualPoint_one (L : AffineLine2D) :
    dualPoint L 1 = -L.intercept := by rfl

/-- Evaluating the dual line $p^*$ at $x$ gives $p_0 x - p_1$. -/
theorem dualLine_eval_eq_sub (p : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    (dualLine p).eval x = p 0 * x - p 1 := by
  simp [eval_apply, dualLine_def, sub_eq_add_neg]

/-- Membership in the carrier of the dual line $p^*$. -/
theorem mem_carrier_dualLine_iff (p q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ (dualLine p).carrier ↔ q 1 = p 0 * q 0 - p 1 := by
  rw [mem_carrier_iff, dualLine_eval_eq_sub]

/-- Evaluating the dual line $p^*$ at the first coordinate of $L^*$. -/
theorem dualLine_eval_dualPoint_eq (p : EuclideanSpace ℝ (Fin 2)) (L : AffineLine2D) :
    (dualLine p).eval (dualPoint L 0) = p 0 * L.slope - p 1 := by
  rw [dualLine_eval_eq_sub, dualPoint_zero]

/-- Point-line duality preserves vertical separation: $L^*_1 - p^*(L^*_0) = p_1 - L(p_0)$. -/
theorem dualPoint_eval_sub_eq (p : EuclideanSpace ℝ (Fin 2)) (L : AffineLine2D) :
    dualPoint L 1 - (dualLine p).eval (dualPoint L 0) = p 1 - L.eval (p 0) := by
  rw [dualLine_eval_dualPoint_eq, dualPoint_one, eval_apply]
  ring

/-- Point-line incidence duality:
$L^* \in (p^*)_{\mathrm{carrier}} \iff p \in L_{\mathrm{carrier}}$. -/
theorem dualPoint_mem_dualLine_iff (p : EuclideanSpace ℝ (Fin 2)) (L : AffineLine2D) :
    dualPoint L ∈ (dualLine p).carrier ↔ p ∈ L.carrier := by
  simp only [mem_carrier_iff]
  have h := dualPoint_eval_sub_eq p L
  constructor <;> intro hp <;> linarith

/-- A non-vertical line $L$ crosses a set $U \subseteq \mathbb{R}^2$ when
$L \cap U \neq \emptyset$. -/
def Crosses (L : AffineLine2D) (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (L.carrier ∩ U).Nonempty

/-- Unapplied definitional unfolding of `Convex.AffineLine2D.Crosses`. -/
theorem crosses_def (L : AffineLine2D) :
    L.Crosses = fun U ↦ (L.carrier ∩ U).Nonempty := by rfl

@[simp, grind =]
theorem crosses_iff (L : AffineLine2D) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    L.Crosses U ↔ (L.carrier ∩ U).Nonempty := Iff.rfl

/-- If $p, q \in U$ in a convex set $U \subseteq \mathbb{R}^2$ lie strictly on opposite sides of
$L$, then $L$ crosses $U$. -/
theorem crosses_of_mem_convex {L : AffineLine2D} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : Convex ℝ U) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) (hq : q ∈ U)
    (hcross : (p 1 - L.eval (p 0)) * (q 1 - L.eval (q 0)) < 0) : L.Crosses U := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • p + t • q
  let f : ℝ → ℝ := fun t ↦ (g t) 1 - L.eval ((g t) 0)
  have hg_cont : Continuous g :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf_cont : Continuous f := by
    refine Continuous.sub ((EuclideanSpace.proj 1).continuous.comp hg_cont) ?_
    exact (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp hg_cont)).add
      continuous_const
  have hf0 : f 0 = p 1 - L.eval (p 0) := by simp [f, g]
  have hf1 : f 1 = q 1 - L.eval (q 0) := by simp [f, g]
  have hzero : (0 : ℝ) ∈ f '' Icc 0 1 := by
    rcases mul_neg_iff.mp hcross with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact intermediate_value_Icc' zero_le_one hf_cont.continuousOn ⟨hf1 ▸ hneg.le, hf0 ▸ hpos.le⟩
    · exact intermediate_value_Icc zero_le_one hf_cont.continuousOn ⟨hf0 ▸ hneg.le, hf1 ▸ hpos.le⟩
  obtain ⟨t, ht, hft⟩ := hzero
  refine ⟨g t, ?_, hU hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
  rw [mem_carrier_iff]
  exact sub_eq_zero.mp hft

/-- Horizontal $x$-coordinate of the intersection of two non-parallel lines. -/
noncomputable def interX (L₁ L₂ : AffineLine2D) : ℝ :=
  (L₂.intercept - L₁.intercept) / (L₁.slope - L₂.slope)

/-- Unapplied definitional unfolding of `Convex.AffineLine2D.interX`. -/
theorem interX_def (L₁ : AffineLine2D) :
    L₁.interX = fun L₂ ↦ (L₂.intercept - L₁.intercept) / (L₁.slope - L₂.slope) := by rfl

/-- Two lines with distinct slopes take the same value at `L₁.interX L₂`. -/
theorem eval_interX_eq {L₁ L₂ : AffineLine2D} (hs : L₁.slope ≠ L₂.slope) :
    L₁.eval (L₁.interX L₂) = L₂.eval (L₁.interX L₂) := by
  have hsub : L₁.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr hs
  simp only [eval_apply, interX]
  field_simp
  ring

/-- Symmetry of intersection $x$-coordinate for non-parallel lines. -/
theorem interX_symm {L₁ L₂ : AffineLine2D} (hs : L₁.slope ≠ L₂.slope) :
    L₁.interX L₂ = L₂.interX L₁ := by
  have hsub : L₁.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr hs
  have hsub' : L₂.slope - L₁.slope ≠ 0 := sub_ne_zero.mpr hs.symm
  simp only [interX]
  field_simp
  ring

/-- Distinct lines intersect at $x$ iff they have distinct slopes and
$x = L_1.\mathrm{interX}\ L_2$. -/
theorem eval_eq_eval_iff {L₁ L₂ : AffineLine2D} (hne : L₁ ≠ L₂) (x : ℝ) :
    L₁.eval x = L₂.eval x ↔ L₁.slope ≠ L₂.slope ∧ x = L₁.interX L₂ := by
  constructor
  · intro heq
    have hs : L₁.slope ≠ L₂.slope := by
      intro hs
      apply hne
      ext
      · exact hs
      · have h1 : L₁.slope * x + L₁.intercept = L₂.slope * x + L₂.intercept := heq
        rw [hs] at h1
        linarith
    refine ⟨hs, ?_⟩
    have hsub : L₁.slope - L₂.slope ≠ 0 := sub_ne_zero.mpr hs
    simp only [eval_apply] at heq
    simp only [interX]
    field_simp
    linarith
  · rintro ⟨hs, rfl⟩
    exact eval_interX_eq hs

end AffineLine2D

/-! ### 2. Planar bands -/

/-- A planar band bounded horizontally between `xLeft : WithBot ℝ` and `xRight : WithTop ℝ`,
and vertically between optional lower and upper non-vertical lines `bot` and `top`. -/
@[ext]
structure PlanarBand : Type where
  /-- Optional lower bounding line. -/
  bot : Option AffineLine2D
  /-- Optional upper bounding line. -/
  top : Option AffineLine2D
  /-- Left horizontal bound in `WithBot ℝ`. -/
  xLeft : WithBot ℝ
  /-- Right horizontal bound in `WithTop ℝ`. -/
  xRight : WithTop ℝ

namespace PlanarBand

/-- The closed convex region $\{p \in \mathbb{R}^2 \mid x_L \le p_0 \le x_R,\
\mathrm{bot}(p_0) \le p_1 \le \mathrm{top}(p_0)\}$. -/
def closedSet (B : PlanarBand) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | B.xLeft ≤ (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) ≤ B.xRight ∧
    (∀ L ∈ B.bot, L.eval (p 0) ≤ p 1) ∧ (∀ L ∈ B.top, p 1 ≤ L.eval (p 0))}

/-- Definitional unfolding of `Convex.PlanarBand.closedSet`. -/
theorem closedSet_def (B : PlanarBand) :
    B.closedSet = {p | B.xLeft ≤ (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) ≤ B.xRight ∧
      (∀ L ∈ B.bot, L.eval (p 0) ≤ p 1) ∧ (∀ L ∈ B.top, p 1 ≤ L.eval (p 0))} := by rfl

/-- Membership criterion for `Convex.PlanarBand.closedSet`. -/
@[simp, grind =]
theorem mem_closedSet_iff (B : PlanarBand) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ B.closedSet ↔ B.xLeft ≤ (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) ≤ B.xRight ∧
      (∀ L ∈ B.bot, L.eval (p 0) ≤ p 1) ∧ (∀ L ∈ B.top, p 1 ≤ L.eval (p 0)) := by rfl

/-- The open convex region $\{p \in \mathbb{R}^2 \mid x_L < p_0 < x_R,\
\mathrm{bot}(p_0) < p_1 < \mathrm{top}(p_0)\}$. -/
def openSet (B : PlanarBand) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | B.xLeft < (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) < B.xRight ∧
    (∀ L ∈ B.bot, L.eval (p 0) < p 1) ∧ (∀ L ∈ B.top, p 1 < L.eval (p 0))}

/-- Definitional unfolding of `Convex.PlanarBand.openSet`. -/
theorem openSet_def (B : PlanarBand) :
    B.openSet = {p | B.xLeft < (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) < B.xRight ∧
      (∀ L ∈ B.bot, L.eval (p 0) < p 1) ∧ (∀ L ∈ B.top, p 1 < L.eval (p 0))} := by rfl

/-- Membership criterion for `Convex.PlanarBand.openSet`. -/
@[simp, grind =]
theorem mem_openSet_iff (B : PlanarBand) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ B.openSet ↔ B.xLeft < (p 0 : WithBot ℝ) ∧ (p 0 : WithTop ℝ) < B.xRight ∧
      (∀ L ∈ B.bot, L.eval (p 0) < p 1) ∧ (∀ L ∈ B.top, p 1 < L.eval (p 0)) := by rfl

/-- The open region of a planar band is contained in its closed region. -/
theorem openSet_subset_closedSet (B : PlanarBand) : B.openSet ⊆ B.closedSet := by
  rintro p ⟨hL, hR, hB, hT⟩
  exact ⟨hL.le, hR.le, fun L h ↦ (hB L h).le, fun L h ↦ (hT L h).le⟩

private lemma convex_comb_le_comb {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) : a * x₁ + b * x₂ ≤ a * y₁ + b * y₂ :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma convex_comb_lt_comb {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
  have hdiff : 0 < a * (y₁ - x₁) + b * (y₂ - x₂) := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (sub_pos.mpr h₁))
        (mul_nonneg hb (sub_pos.mpr h₂).le)
    · have hb' : b = 1 := by linarith
      rw [hb']; linarith
  linarith

private lemma eval_convex_comb (L : AffineLine2D) {a b x y : ℝ} (hab : a + b = 1) :
    L.eval (a * x + b * y) = a * L.eval x + b * L.eval y := by
  simp only [AffineLine2D.eval_apply]
  linear_combination -L.intercept * hab

/-- The closed region of a planar band is convex over `ℝ`. -/
theorem convex_closedSet (B : PlanarBand) : Convex ℝ B.closedSet := by
  rintro p ⟨hpL, hpR, hpB, hpT⟩ q ⟨hqL, hqR, hqB, hqT⟩ a b ha hb hab
  have hxy : ∀ z : ℝ, a * z + b * z = z := fun z ↦ by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · cases hx : B.xLeft with
    | bot => exact bot_le
    | coe l =>
      rw [hx, WithBot.coe_le_coe] at hpL hqL; rw [WithBot.coe_le_coe]
      simpa [hxy l] using convex_comb_le_comb ha hb hpL hqL
  · cases hx : B.xRight with
    | top => exact le_top
    | coe u =>
      rw [hx, WithTop.coe_le_coe] at hpR hqR; rw [WithTop.coe_le_coe]
      simpa [hxy u] using convex_comb_le_comb ha hb hpR hqR
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_convex_comb L hab] using
      convex_comb_le_comb ha hb (hpB L hL) (hqB L hL)
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_convex_comb L hab] using
      convex_comb_le_comb ha hb (hpT L hL) (hqT L hL)

/-- The open region of a planar band is convex over `ℝ`. -/
theorem convex_openSet (B : PlanarBand) : Convex ℝ B.openSet := by
  rintro p ⟨hpL, hpR, hpB, hpT⟩ q ⟨hqL, hqR, hqB, hqT⟩ a b ha hb hab
  have hxy : ∀ z : ℝ, a * z + b * z = z := fun z ↦ by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, fun L hL ↦ ?_, fun L hL ↦ ?_⟩
  · cases hx : B.xLeft with
    | bot => exact WithBot.bot_lt_coe _
    | coe l =>
      rw [hx, WithBot.coe_lt_coe] at hpL hqL; rw [WithBot.coe_lt_coe]
      simpa [hxy l] using convex_comb_lt_comb ha hb hab hpL hqL
  · cases hx : B.xRight with
    | top => exact WithTop.coe_lt_top _
    | coe u =>
      rw [hx, WithTop.coe_lt_coe] at hpR hqR; rw [WithTop.coe_lt_coe]
      simpa [hxy u] using convex_comb_lt_comb ha hb hab hpR hqR
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_convex_comb L hab] using
      convex_comb_lt_comb ha hb hab (hpB L hL) (hqB L hL)
  · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_convex_comb L hab] using
      convex_comb_lt_comb ha hb hab (hpT L hL) (hqT L hL)

end PlanarBand

end Convex

end

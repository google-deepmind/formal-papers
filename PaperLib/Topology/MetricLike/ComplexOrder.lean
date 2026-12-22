module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic

/-!
# Coordinatewise Complex Partial Order and Complex Absolute Value

This module defines the Azam–Fisher–Khan coordinatewise partial order $\precsim$
(`ComplexMetric.le`), its strict partial order $\precnsim$ (`ComplexMetric.lt`), the strong
positivity relation $\prec$ (`ComplexMetric.strictLt`), the coordinatewise lattice join
(`ComplexMetric.sup`), and the coordinatewise complex absolute value $|\cdot|_c$
(`ComplexMetric.abs`) on $\mathbb{C}$.

1. **Order relations and join**: `ComplexMetric.le`, `ComplexMetric.lt`,
   `ComplexMetric.strictLt`, `ComplexMetric.IsPositive`, and `ComplexMetric.sup`, with complete
   `_def`, `_iff`, and lattice-join APIs (without installing a global `PartialOrder ℂ` instance).
2. **Order, scaling, and norm calculus**: reflexivity, antisymmetry, transitivity, four-case
   and three-case coordinate decompositions, additive and positive real-scalar monotonicity, and the
   norm strict-monotonicity inequality `ComplexMetric.norm_lt_norm_of_nonneg_of_lt`
   ($0 \precsim z_1 \precnsim z_2 \implies |z_1| < |z_2|$).
3. **Complex absolute value $|\cdot|_c$**: `ComplexMetric.abs`, nonnegativity (`0 \precsim |z|_c`),
   vanishing, triangle inequality, norm preservation `ComplexMetric.norm_abs_eq`, domination
   $|z|_c \precsim (1 + i)|z|$, and the positive diagonal-minorant lemma
   `ComplexMetric.exists_pos_one_add_I_strictLt`.
4. **Separation witnesses**: non-linearity of `ComplexMetric.le` and strict separation of
   `ComplexMetric.lt` from `ComplexMetric.strictLt`.

## Main declarations

- `ComplexMetric.le`, `ComplexMetric.lt`, `ComplexMetric.strictLt`, `ComplexMetric.IsPositive`,
  `ComplexMetric.sup`, `ComplexMetric.abs`.
- `ComplexMetric.le_iff_cases`, `ComplexMetric.lt_iff_cases`, `ComplexMetric.sup_le_iff`,
  `ComplexMetric.strictLt_of_le_of_strictLt`, `ComplexMetric.norm_lt_norm_of_nonneg_of_lt`.
- `ComplexMetric.abs_nonneg`, `ComplexMetric.abs_add_le`, `ComplexMetric.abs_sub_le`,
  `ComplexMetric.norm_abs_eq`, `ComplexMetric.abs_le_one_add_I_mul_norm`,
  `ComplexMetric.exists_pos_one_add_I_strictLt`.

## References

* A. Hosseini, M. Mohammadzadeh Karizaki, *On the complex valued metric-like spaces*,
  arXiv:2209.06551 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace ComplexMetric

/-! ### Coordinatewise Order Relations, Join, and Complex Absolute Value -/

section Definitions

/-- Coordinatewise partial order $z_1 \precsim z_2$ on $\mathbb{C}$:
$\mathrm{Re}(z_1) \le \mathrm{Re}(z_2)$ and $\mathrm{Im}(z_1) \le \mathrm{Im}(z_2)$. -/
def le (z₁ z₂ : ℂ) : Prop :=
  z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im

/-- Definitional unfolding of `ComplexMetric.le`. -/
lemma le_def (z₁ z₂ : ℂ) : le z₁ z₂ = (z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im) := rfl

/-- Coordinatewise characterization of `ComplexMetric.le`. -/
@[simp, grind =]
lemma le_iff {z₁ z₂ : ℂ} : le z₁ z₂ ↔ z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im := Iff.rfl

/-- Strict partial order $z_1 \precnsim z_2$ on $\mathbb{C}$:
$z_1 \precsim z_2$ and $z_1 \ne z_2$. -/
def lt (z₁ z₂ : ℂ) : Prop :=
  le z₁ z₂ ∧ z₁ ≠ z₂

/-- Definitional unfolding of `ComplexMetric.lt`. -/
lemma lt_def (z₁ z₂ : ℂ) : lt z₁ z₂ = (le z₁ z₂ ∧ z₁ ≠ z₂) := rfl

/-- Characterization of `ComplexMetric.lt`. -/
@[simp, grind =]
lemma lt_iff {z₁ z₂ : ℂ} : lt z₁ z₂ ↔ le z₁ z₂ ∧ z₁ ≠ z₂ := Iff.rfl

/-- Strong coordinatewise strict inequality $z_1 \prec z_2$ on $\mathbb{C}$:
$\mathrm{Re}(z_1) < \mathrm{Re}(z_2)$ and $\mathrm{Im}(z_1) < \mathrm{Im}(z_2)$. -/
def strictLt (z₁ z₂ : ℂ) : Prop :=
  z₁.re < z₂.re ∧ z₁.im < z₂.im

/-- Definitional unfolding of `ComplexMetric.strictLt`. -/
lemma strictLt_def (z₁ z₂ : ℂ) : strictLt z₁ z₂ = (z₁.re < z₂.re ∧ z₁.im < z₂.im) := rfl

/-- Coordinatewise characterization of `ComplexMetric.strictLt`. -/
@[simp, grind =]
lemma strictLt_iff {z₁ z₂ : ℂ} : strictLt z₁ z₂ ↔ z₁.re < z₂.re ∧ z₁.im < z₂.im := Iff.rfl

/-- A complex number $z$ is *positive* in the complex order if $0 \prec z$. -/
def IsPositive (z : ℂ) : Prop :=
  strictLt 0 z

/-- Definitional unfolding of `ComplexMetric.IsPositive`. -/
lemma isPositive_def (z : ℂ) : IsPositive z = strictLt 0 z := rfl

/-- Coordinatewise characterization of `ComplexMetric.IsPositive`. -/
@[simp, grind =]
lemma isPositive_iff {z : ℂ} : IsPositive z ↔ 0 < z.re ∧ 0 < z.im := Iff.rfl

/-- Coordinatewise lattice join $\max_{\precsim}(z_1, z_2)$ in $(\mathbb{C}, \precsim)$. -/
def sup (z₁ z₂ : ℂ) : ℂ :=
  ⟨max z₁.re z₂.re, max z₁.im z₂.im⟩

/-- Definitional unfolding of `ComplexMetric.sup`. -/
lemma sup_def (z₁ z₂ : ℂ) : sup z₁ z₂ = ⟨max z₁.re z₂.re, max z₁.im z₂.im⟩ := rfl

/-- Real part of `ComplexMetric.sup`. -/
@[simp, grind =]
lemma sup_re (z₁ z₂ : ℂ) : (sup z₁ z₂).re = max z₁.re z₂.re := rfl

/-- Imaginary part of `ComplexMetric.sup`. -/
@[simp, grind =]
lemma sup_im (z₁ z₂ : ℂ) : (sup z₁ z₂).im = max z₁.im z₂.im := rfl

/-- Coordinatewise complex absolute value $|z|_c = |\mathrm{Re}(z)| + i |\mathrm{Im}(z)|$. -/
def abs (z : ℂ) : ℂ :=
  ⟨|z.re|, |z.im|⟩

/-- Definitional unfolding of `ComplexMetric.abs`. -/
lemma abs_def (z : ℂ) : abs z = ⟨|z.re|, |z.im|⟩ := rfl

/-- Real part of `ComplexMetric.abs`. -/
@[simp, grind =]
lemma abs_re (z : ℂ) : (abs z).re = |z.re| := rfl

/-- Imaginary part of `ComplexMetric.abs`. -/
@[simp, grind =]
lemma abs_im (z : ℂ) : (abs z).im = |z.im| := rfl

/-- Complex absolute value of zero is zero. -/
@[simp]
lemma abs_zero : abs 0 = 0 := by
  apply Complex.ext <;> simp

/-- Complex absolute value is invariant under negation. -/
@[simp]
lemma abs_neg (z : ℂ) : abs (-z) = abs z := by
  apply Complex.ext <;> simp

end Definitions

/-! ### Order, Lattice, Norm, and Absolute-Value Calculus -/

section Calculus

/-- Reflexivity of `ComplexMetric.le`. -/
lemma le_refl (z : ℂ) : le z z := ⟨_root_.le_rfl, _root_.le_rfl⟩

/-- Transitivity of `ComplexMetric.le`. -/
lemma le_trans {z₁ z₂ z₃ : ℂ} (h₁₂ : le z₁ z₂) (h₂₃ : le z₂ z₃) : le z₁ z₃ :=
  ⟨_root_.le_trans h₁₂.1 h₂₃.1, _root_.le_trans h₁₂.2 h₂₃.2⟩

/-- Antisymmetry of `ComplexMetric.le`. -/
lemma le_antisymm {z₁ z₂ : ℂ} (h₁₂ : le z₁ z₂) (h₂₁ : le z₂ z₁) : z₁ = z₂ :=
  Complex.ext (_root_.le_antisymm h₁₂.1 h₂₁.1) (_root_.le_antisymm h₁₂.2 h₂₁.2)

/-- Four-case coordinate decomposition of $z_1 \precsim z_2$. -/
theorem le_iff_cases {z₁ z₂ : ℂ} :
    le z₁ z₂ ↔
      (z₁.re = z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im = z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re = z₂.re ∧ z₁.im = z₂.im) := by
  rw [le_iff, le_iff_lt_or_eq, le_iff_lt_or_eq]
  tauto

/-- Irreflexivity of `ComplexMetric.lt`. -/
lemma lt_irrefl (z : ℂ) : ¬ lt z z := fun h ↦ h.2 rfl

/-- Transitivity of `ComplexMetric.lt`. -/
lemma lt_trans {z₁ z₂ z₃ : ℂ} (h₁₂ : lt z₁ z₂) (h₂₃ : lt z₂ z₃) : lt z₁ z₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, fun h ↦ h₁₂.2 (le_antisymm h₁₂.1 (h ▸ h₂₃.1))⟩

/-- Three-case coordinate decomposition of $z_1 \precnsim z_2$. -/
theorem lt_iff_cases {z₁ z₂ : ℂ} :
    lt z₁ z₂ ↔
      (z₁.re = z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im = z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im < z₂.im) := by
  rw [lt_iff, le_iff_cases]
  constructor
  · rintro ⟨h | h | h | ⟨hre, him⟩, hne⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hne (Complex.ext hre him))
  · rintro (⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩)
    · exact ⟨Or.inl ⟨hre, him⟩, fun heq ↦ him.ne (congrArg Complex.im heq)⟩
    · exact ⟨Or.inr (Or.inl ⟨hre, him⟩), fun heq ↦ hre.ne (congrArg Complex.re heq)⟩
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨hre, him⟩)), fun heq ↦ hre.ne (congrArg Complex.re heq)⟩

/-- Irreflexivity of `ComplexMetric.strictLt`. -/
lemma strictLt_irrefl (z : ℂ) : ¬ strictLt z z := fun h ↦ h.1.false

/-- Transitivity of `ComplexMetric.strictLt`. -/
lemma strictLt_trans {z₁ z₂ z₃ : ℂ} (h₁₂ : strictLt z₁ z₂) (h₂₃ : strictLt z₂ z₃) :
    strictLt z₁ z₃ :=
  ⟨_root_.lt_trans h₁₂.1 h₂₃.1, _root_.lt_trans h₁₂.2 h₂₃.2⟩

/-- Weakening from `strictLt` to `le`. -/
lemma le_of_strictLt {z₁ z₂ : ℂ} (h : strictLt z₁ z₂) : le z₁ z₂ :=
  ⟨h.1.le, h.2.le⟩

/-- Weakening from `strictLt` to `lt`. -/
lemma lt_of_strictLt {z₁ z₂ : ℂ} (h : strictLt z₁ z₂) : lt z₁ z₂ :=
  ⟨le_of_strictLt h, fun heq ↦ h.1.ne (congrArg Complex.re heq)⟩

/-- Mixed transitivity: $z_1 \precsim z_2 \prec z_3 \implies z_1 \prec z_3$. -/
theorem strictLt_of_le_of_strictLt {z₁ z₂ z₃ : ℂ} (h₁₂ : le z₁ z₂) (h₂₃ : strictLt z₂ z₃) :
    strictLt z₁ z₃ :=
  ⟨lt_of_le_of_lt h₁₂.1 h₂₃.1, lt_of_le_of_lt h₁₂.2 h₂₃.2⟩

/-- Mixed transitivity: $z_1 \prec z_2 \precsim z_3 \implies z_1 \prec z_3$. -/
theorem strictLt_of_strictLt_of_le {z₁ z₂ z₃ : ℂ} (h₁₂ : strictLt z₁ z₂) (h₂₃ : le z₂ z₃) :
    strictLt z₁ z₃ :=
  ⟨lt_of_lt_of_le h₁₂.1 h₂₃.1, lt_of_lt_of_le h₁₂.2 h₂₃.2⟩

/-- Commutativity of `ComplexMetric.sup`. -/
lemma sup_comm (z₁ z₂ : ℂ) : sup z₁ z₂ = sup z₂ z₁ :=
  Complex.ext (max_comm _ _) (max_comm _ _)

/-- Left inclusion into `ComplexMetric.sup`. -/
lemma le_sup_left (z₁ z₂ : ℂ) : le z₁ (sup z₁ z₂) :=
  ⟨le_max_left _ _, le_max_left _ _⟩

/-- Right inclusion into `ComplexMetric.sup`. -/
lemma le_sup_right (z₁ z₂ : ℂ) : le z₂ (sup z₁ z₂) :=
  ⟨le_max_right _ _, le_max_right _ _⟩

/-- Universal property of `ComplexMetric.sup`:
$\max_{\precsim}(z_1, z_2) \precsim w \iff z_1 \precsim w \land z_2 \precsim w$. -/
theorem sup_le_iff {z₁ z₂ w : ℂ} : le (sup z₁ z₂) w ↔ le z₁ w ∧ le z₂ w := by
  simp only [le_iff, sup_re, sup_im, max_le_iff]
  tauto

/-- Additivity of `ComplexMetric.le`. -/
lemma add_le_add {a₁ b₁ a₂ b₂ : ℂ} (h₁ : le a₁ b₁) (h₂ : le a₂ b₂) :
    le (a₁ + a₂) (b₁ + b₂) :=
  ⟨_root_.add_le_add h₁.1 h₂.1, _root_.add_le_add h₁.2 h₂.2⟩

/-- Additivity of `ComplexMetric.strictLt`. -/
lemma add_strictLt_add {a₁ b₁ a₂ b₂ : ℂ} (h₁ : strictLt a₁ b₁) (h₂ : strictLt a₂ b₂) :
    strictLt (a₁ + a₂) (b₁ + b₂) :=
  ⟨_root_.add_lt_add h₁.1 h₂.1, _root_.add_lt_add h₁.2 h₂.2⟩

/-- Adding a nonnegative complex number on the left preserves `ComplexMetric.le`. -/
lemma le_add_of_nonneg_left {a b : ℂ} (ha : le 0 a) : le b (a + b) := by
  simpa using add_le_add ha (le_refl b)

/-- Adding a nonnegative complex number on the right preserves `ComplexMetric.le`. -/
lemma le_add_of_nonneg_right {a b : ℂ} (hb : le 0 b) : le a (a + b) := by
  simpa using add_le_add (le_refl a) hb

/-- Difference $b - a$ is positive whenever $a \prec b$. -/
lemma sub_isPositive_of_strictLt {a b : ℂ} (hab : strictLt a b) : IsPositive (b - a) := by
  rw [isPositive_iff]
  exact ⟨sub_pos.mpr hab.1, sub_pos.mpr hab.2⟩

/-- Nonnegative real scaling preserves `ComplexMetric.le`. -/
lemma mul_le_mul_of_nonneg_left_ofReal {c : ℝ} (hc : 0 ≤ c) {z₁ z₂ : ℂ} (h : le z₁ z₂) :
    le ((c : ℂ) * z₁) ((c : ℂ) * z₂) := by
  rw [le_iff]
  simpa [Complex.re_ofReal_mul, Complex.im_ofReal_mul] using
    ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

/-- Positive real scaling preserves `ComplexMetric.strictLt`. -/
lemma mul_strictLt_mul_of_pos_left_ofReal {c : ℝ} (hc : 0 < c) {z₁ z₂ : ℂ} (h : strictLt z₁ z₂) :
    strictLt ((c : ℂ) * z₁) ((c : ℂ) * z₂) := by
  rw [strictLt_iff]
  simpa [Complex.re_ofReal_mul, Complex.im_ofReal_mul] using
    ⟨mul_lt_mul_of_pos_left h.1 hc, mul_lt_mul_of_pos_left h.2 hc⟩

/-- Monotonicity of Euclidean modulus on $\mathbb{C}_{\succsim 0}$:
$0 \precsim z_1 \precsim z_2 \implies |z_1| \le |z_2|$. -/
theorem norm_le_norm_of_nonneg_of_le {z₁ z₂ : ℂ} (hz₁ : le 0 z₁) (h : le z₁ z₂) :
    ‖z₁‖ ≤ ‖z₂‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply]
  have h1 : z₁.re * z₁.re ≤ z₂.re * z₂.re :=
    mul_self_le_mul_self (by simpa using hz₁.1) h.1
  have h2 : z₁.im * z₁.im ≤ z₂.im * z₂.im :=
    mul_self_le_mul_self (by simpa using hz₁.2) h.2
  linarith

/-- Strict monotonicity of Euclidean modulus on $\mathbb{C}_{\succsim 0}$:
$0 \precsim z_1 \precnsim z_2 \implies |z_1| < |z_2|$. -/
theorem norm_lt_norm_of_nonneg_of_lt {z₁ z₂ : ℂ} (hz₁ : le 0 z₁) (h : lt z₁ z₂) :
    ‖z₁‖ < ‖z₂‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg z₁) ?_
  rw [Complex.normSq_apply, Complex.normSq_apply]
  have hz1_re : 0 ≤ z₁.re := by simpa using hz₁.1
  have hz1_im : 0 ≤ z₁.im := by simpa using hz₁.2
  rcases lt_iff_cases.mp h with ⟨hre, him⟩ | ⟨hre, him⟩ | ⟨hre, him⟩
  · have him2 : z₁.im * z₁.im < z₂.im * z₂.im := mul_self_lt_mul_self hz1_im him
    rw [hre]
    linarith
  · have hre2 : z₁.re * z₁.re < z₂.re * z₂.re := mul_self_lt_mul_self hz1_re hre
    rw [him]
    linarith
  · have hre2 : z₁.re * z₁.re < z₂.re * z₂.re := mul_self_lt_mul_self hz1_re hre
    have him2 : z₁.im * z₁.im < z₂.im * z₂.im := mul_self_lt_mul_self hz1_im him
    linarith

/-- Nonnegativity of `ComplexMetric.abs`: $0 \precsim |z|_c$ for all $z \in \mathbb{C}$. -/
theorem abs_nonneg (z : ℂ) : le 0 (abs z) := by
  simp [le_iff]

/-- Vanishing of `ComplexMetric.abs`. -/
@[simp]
theorem abs_eq_zero {z : ℂ} : abs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : |z.re| = 0 := congrArg Complex.re h
    have him : |z.im| = 0 := congrArg Complex.im h
    exact Complex.ext (_root_.abs_eq_zero.mp hre) (_root_.abs_eq_zero.mp him)
  · rintro rfl
    exact abs_zero

/-- For $0 \precsim z$, one has $|z|_c = z$. -/
theorem abs_eq_self_of_nonneg {z : ℂ} (hz : le 0 z) : abs z = z := by
  apply Complex.ext
  · exact abs_of_nonneg (by simpa using hz.1)
  · exact abs_of_nonneg (by simpa using hz.2)

/-- Triangle inequality for `ComplexMetric.abs`: $|z_1 + z_2|_c \precsim |z_1|_c + |z_2|_c$. -/
theorem abs_add_le (z₁ z₂ : ℂ) : le (abs (z₁ + z₂)) (abs z₁ + abs z₂) := by
  rw [le_iff]
  simpa using ⟨_root_.abs_add_le z₁.re z₂.re, _root_.abs_add_le z₁.im z₂.im⟩

/-- Difference triangle inequality for `ComplexMetric.abs`:
$|z_1 - z_2|_c \precsim |z_1|_c + |z_2|_c$. -/
theorem abs_sub_le (z₁ z₂ : ℂ) : le (abs (z₁ - z₂)) (abs z₁ + abs z₂) := by
  simpa [sub_eq_add_neg] using abs_add_le z₁ (-z₂)

/-- The Euclidean modulus of $|z|_c$ equals $|z|$: $\||z|_c\| = \|z\|$. -/
@[simp]
theorem norm_abs_eq (z : ℂ) : ‖abs z‖ = ‖z‖ := by
  have hsq : Complex.normSq (abs z) = Complex.normSq z := by
    simp [Complex.normSq_apply]
  rw [Complex.norm_def, Complex.norm_def, hsq]

/-- Comparison bound $|z|_c \precsim (1 + i)\|z\|$. -/
theorem abs_le_one_add_I_mul_norm (z : ℂ) :
    le (abs z) ((1 + Complex.I) * (‖z‖ : ℂ)) := by
  rw [le_iff]
  simp only [abs_re, abs_im, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, add_zero, one_mul]
  exact ⟨Complex.abs_re_le_norm z, Complex.abs_im_le_norm z⟩

/-- For any positive complex number $0 \prec r$, there exists a real $\alpha > 0$ such that
$(1 + i)\alpha \prec r$. -/
theorem exists_pos_one_add_I_strictLt {r : ℂ} (hr : strictLt 0 r) :
    ∃ α : ℝ, 0 < α ∧ strictLt ((1 + Complex.I) * (α : ℂ)) r := by
  refine ⟨min r.re r.im / 2, half_pos (lt_min hr.1 hr.2), ?_⟩
  rw [strictLt_iff]
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.ofReal_re, one_mul, Complex.add_im, Complex.one_im, Complex.I_im, zero_add,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, add_zero]
  exact ⟨(div_lt_self (lt_min hr.1 hr.2) one_lt_two).trans_le (min_le_left _ _),
    (div_lt_self (lt_min hr.1 hr.2) one_lt_two).trans_le (min_le_right _ _)⟩

/-- Separation witness: `ComplexMetric.le` is not a total order on $\mathbb{C}$. -/
theorem not_linear_le_one_I : ¬ le (1 : ℂ) Complex.I ∧ ¬ le Complex.I (1 : ℂ) := by
  norm_num [le_iff]

/-- Separation witness: `ComplexMetric.lt` ($0 \precnsim 1$) is strictly weaker than
`ComplexMetric.strictLt` ($0 \prec 1$). -/
theorem lt_not_strictLt_zero_one : lt 0 (1 : ℂ) ∧ ¬ strictLt 0 (1 : ℂ) := by
  norm_num [lt_iff, le_iff, strictLt_iff]

end Calculus

end ComplexMetric

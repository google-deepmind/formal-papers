module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Uniform Comparability of Heat Kernels and Hyperbolic Asymptotics

Pointwise uniform comparability and Gaussian sharpness predicates on arbitrary index domains,
together with algebraic closure properties and elementary rational, exponential, and hyperbolic
comparability and monotonicity estimates used in heat-kernel analysis on Euclidean cones and Weyl
chambers.

## Main declarations

* `WeylChamber.IsUniformlyComparableOn`, `WeylChamber.isUniformlyComparableOn_def`,
  `WeylChamber.isUniformlyComparableOn_iff`,
  `WeylChamber.isUniformlyComparableOn_iff_exists_pos`: uniform equivalence $X \simeq Y$ on an
  index domain $S \subseteq \alpha$ with strictly positive profile $Y$, unfolding equivalences, and
  two-constant positive-bound characterization.
* `WeylChamber.IsQualitativelySharpGaussianOn`,
  `WeylChamber.isQualitativelySharpGaussianOn_def`,
  `WeylChamber.isQualitativelySharpGaussianOn_iff`: qualitatively sharp two-sided Gaussian bounds
  $C^{-1} Y \exp(-c_1 Z) \le X \le C Y \exp(-c_2 Z)$ on $S$.
* `WeylChamber.IsGenuinelySharpGaussianOn`, `WeylChamber.isGenuinelySharpGaussianOn_def`,
  `WeylChamber.isGenuinelySharpGaussianOn_iff`,
  `WeylChamber.IsGenuinelySharpGaussianOn.isQualitativelySharpGaussianOn`,
  `WeylChamber.isGenuinelySharpGaussianOn_one_sub_exp_neg_mul_exp`,
  `WeylChamber.isQualitativelySharpGaussianOn_one_sub_exp_neg_mul_exp`,
  `WeylChamber.not_isQualitativelySharpGaussianOn_const_one`,
  `WeylChamber.not_isGenuinelySharpGaussianOn_const_one`: genuinely (quantitatively) sharp Gaussian
  bounds with matching exponential rate $c > 0$, bridge to qualitative sharpness when $Z \ge 0$ on
  $S$, and positive/negative witnesses on $(0, \infty)$.
* Algebraic closure in `WeylChamber.IsUniformlyComparableOn`:
  `WeylChamber.IsUniformlyComparableOn.pos_left`,
  `WeylChamber.IsUniformlyComparableOn.pos_right`,
  `WeylChamber.IsUniformlyComparableOn.refl`,
  `WeylChamber.IsUniformlyComparableOn.symm`,
  `WeylChamber.IsUniformlyComparableOn.trans`,
  `WeylChamber.IsUniformlyComparableOn.congr`,
  `WeylChamber.IsUniformlyComparableOn.mono_set`,
  `WeylChamber.IsUniformlyComparableOn.union_iff`,
  `WeylChamber.IsUniformlyComparableOn.comp_mapsTo`,
  `WeylChamber.IsUniformlyComparableOn.const_mul_left`,
  `WeylChamber.IsUniformlyComparableOn.const_mul_right`,
  `WeylChamber.IsUniformlyComparableOn.mul`,
  `WeylChamber.IsUniformlyComparableOn.inv`,
  `WeylChamber.IsUniformlyComparableOn.div`,
  `WeylChamber.IsUniformlyComparableOn.pow`,
  `WeylChamber.IsUniformlyComparableOn.finset_prod`.
* Rational, exponential, and Gaussian-absorption equivalences:
  `WeylChamber.isUniformlyComparableOn_one_sub_exp_neg`,
  `WeylChamber.isUniformlyComparableOn_sinh`,
  `WeylChamber.isUniformlyComparableOn_div_add_min`,
  `WeylChamber.isUniformlyComparableOn_div_add_const_mul`,
  `WeylChamber.isUniformlyComparableOn_div_add_of_comparable`,
  `WeylChamber.exists_add_one_mul_le_mul_add_one_exp`,
  `WeylChamber.not_isUniformlyComparableOn_add_one_mul_mul_add_one`.
* Hyperbolic monotonicity and supermultiplicativity lemmas:
  `WeylChamber.strictAntiOn_tanh_div_self`,
  `WeylChamber.strictAntiOn_sinh_mul_div_sinh`,
  `WeylChamber.strictMonoOn_sinh_div_self`,
  `WeylChamber.sinh_div_mul_sinh_div_lt`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace WeylChamber

/-! ### Uniform comparability and Gaussian sharpness predicates -/

section Definitions

/-- Two real-valued functions $X, Y$ on an index set $S \subseteq \alpha$ are **uniformly
comparable** (written $X \simeq Y$ on $S$) if $Y$ is strictly positive on $S$ and there exists a
constant $C \ge 1$ such that $C^{-1} Y(\omega) \le X(\omega) \le C Y(\omega)$ for all
$\omega \in S$. -/
def IsUniformlyComparableOn {α : Type*} (S : Set α) (X Y : α → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ ω ∈ S, 0 < Y ω ∧ C⁻¹ * Y ω ≤ X ω ∧ X ω ≤ C * Y ω

theorem isUniformlyComparableOn_def {α : Type*} (S : Set α) (X Y : α → ℝ) :
    IsUniformlyComparableOn S X Y ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ ω ∈ S, 0 < Y ω ∧ C⁻¹ * Y ω ≤ X ω ∧ X ω ≤ C * Y ω :=
  Iff.rfl

@[grind =]
theorem isUniformlyComparableOn_iff {α : Type*} {S : Set α} {X Y : α → ℝ} :
    IsUniformlyComparableOn S X Y ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∀ ω ∈ S, 0 < Y ω ∧ C⁻¹ * Y ω ≤ X ω ∧ X ω ≤ C * Y ω :=
  Iff.rfl

/-- Characterization of `IsUniformlyComparableOn` via two arbitrary positive comparison constants
$a, b > 0$ satisfying $a Y(\omega) \le X(\omega) \le b Y(\omega)$ for all $\omega \in S$. -/
theorem isUniformlyComparableOn_iff_exists_pos {α : Type*} {S : Set α} {X Y : α → ℝ} :
    IsUniformlyComparableOn S X Y ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ω ∈ S, 0 < Y ω ∧ a * Y ω ≤ X ω ∧ X ω ≤ b * Y ω := by
  constructor
  · rintro ⟨C, hC, h⟩
    have hCpos : 0 < C := zero_lt_one.trans_le hC
    exact ⟨C⁻¹, C, inv_pos.mpr hCpos, hCpos, h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨max 1 (max a⁻¹ b), le_max_left _ _, fun ω hω ↦ ?_⟩
    obtain ⟨hY, hlo, hhi⟩ := h ω hω
    have hCpos : 0 < max 1 (max a⁻¹ b) := zero_lt_one.trans_le (le_max_left _ _)
    have ha_le : (max 1 (max a⁻¹ b))⁻¹ ≤ a := by
      rw [inv_le_comm₀ hCpos ha]
      exact (le_max_left a⁻¹ b).trans (le_max_right 1 _)
    have hb_le : b ≤ max 1 (max a⁻¹ b) := (le_max_right a⁻¹ b).trans (le_max_right 1 _)
    exact ⟨hY, (mul_le_mul_of_nonneg_right ha_le hY.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hb_le hY.le)⟩

/-- A real-valued function $X$ satisfies a **qualitatively sharp Gaussian bound** with profile $Y$
and exponent $Z$ on $S \subseteq \alpha$ if $Y > 0$ and $Z \ge 0$ on $S$ and there exist constants
$C \ge 1$ and $c_1, c_2 > 0$ such that
$C^{-1} Y(\omega) \exp(-c_1 Z(\omega)) \le X(\omega) \le C Y(\omega) \exp(-c_2 Z(\omega))$ for all
$\omega \in S$. -/
def IsQualitativelySharpGaussianOn {α : Type*} (S : Set α) (X Y Z : α → ℝ) : Prop :=
  ∃ C c₁ c₂ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ ω ∈ S,
    0 < Y ω ∧ 0 ≤ Z ω ∧
    C⁻¹ * Y ω * Real.exp (-c₁ * Z ω) ≤ X ω ∧
    X ω ≤ C * Y ω * Real.exp (-c₂ * Z ω)

theorem isQualitativelySharpGaussianOn_def {α : Type*} (S : Set α) (X Y Z : α → ℝ) :
    IsQualitativelySharpGaussianOn S X Y Z ↔
      ∃ C c₁ c₂ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ ω ∈ S,
        0 < Y ω ∧ 0 ≤ Z ω ∧
        C⁻¹ * Y ω * Real.exp (-c₁ * Z ω) ≤ X ω ∧
        X ω ≤ C * Y ω * Real.exp (-c₂ * Z ω) :=
  Iff.rfl

@[simp, grind =]
theorem isQualitativelySharpGaussianOn_iff {α : Type*} {S : Set α} {X Y Z : α → ℝ} :
    IsQualitativelySharpGaussianOn S X Y Z ↔
      ∃ C c₁ c₂ : ℝ, 1 ≤ C ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ ω ∈ S,
        0 < Y ω ∧ 0 ≤ Z ω ∧
        C⁻¹ * Y ω * Real.exp (-c₁ * Z ω) ≤ X ω ∧
        X ω ≤ C * Y ω * Real.exp (-c₂ * Z ω) :=
  Iff.rfl

/-- A real-valued function $X$ satisfies a **genuinely sharp Gaussian bound** with rate $c$,
profile $Y$, and exponent $Z$ on $S \subseteq \alpha$ if $c > 0$ and $X$ is uniformly comparable
to $\omega \mapsto Y(\omega) \exp(-c Z(\omega))$ on $S$. -/
def IsGenuinelySharpGaussianOn {α : Type*} (S : Set α) (c : ℝ) (X Y Z : α → ℝ) : Prop :=
  0 < c ∧ IsUniformlyComparableOn S X (fun ω ↦ Y ω * Real.exp (-c * Z ω))

theorem isGenuinelySharpGaussianOn_def {α : Type*} (S : Set α) (c : ℝ) (X Y Z : α → ℝ) :
    IsGenuinelySharpGaussianOn S c X Y Z ↔
      0 < c ∧ IsUniformlyComparableOn S X (fun ω ↦ Y ω * Real.exp (-c * Z ω)) :=
  Iff.rfl

@[simp, grind =]
theorem isGenuinelySharpGaussianOn_iff {α : Type*} {S : Set α} {c : ℝ} {X Y Z : α → ℝ} :
    IsGenuinelySharpGaussianOn S c X Y Z ↔
      0 < c ∧ IsUniformlyComparableOn S X (fun ω ↦ Y ω * Real.exp (-c * Z ω)) :=
  Iff.rfl

end Definitions

/-! ### Algebraic closure of `IsUniformlyComparableOn` -/

namespace IsUniformlyComparableOn

section Closure

variable {α β : Type*} {S S₁ S₂ : Set α} {X X₁ X₂ Y Y₁ Y₂ Z : α → ℝ}

/-- If `IsUniformlyComparableOn S X Y`, then the right-hand profile $Y$ is strictly positive on
$S$. -/
theorem pos_right (h : IsUniformlyComparableOn S X Y) : ∀ ω ∈ S, 0 < Y ω := by
  obtain ⟨_, _, hω⟩ := h
  exact fun ω hm ↦ (hω ω hm).1

/-- If `IsUniformlyComparableOn S X Y`, then the left-hand function $X$ is strictly positive on
$S$. -/
theorem pos_left (h : IsUniformlyComparableOn S X Y) : ∀ ω ∈ S, 0 < X ω := by
  obtain ⟨C, hC, hω⟩ := h
  have hCpos : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hC)
  intro ω hm
  obtain ⟨hY, hlo, _⟩ := hω ω hm
  exact (mul_pos hCpos hY).trans_le hlo

/-- Reflexivity of `IsUniformlyComparableOn` for functions strictly positive on $S$. -/
theorem refl (hX : ∀ ω ∈ S, 0 < X ω) : IsUniformlyComparableOn S X X :=
  ⟨1, le_rfl, fun ω hω ↦ ⟨hX ω hω, by simp, by simp⟩⟩

/-- Symmetry of `IsUniformlyComparableOn`. -/
theorem symm (h : IsUniformlyComparableOn S X Y) : IsUniformlyComparableOn S Y X := by
  have hXpos := h.pos_left
  obtain ⟨C, hC, hω⟩ := h
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun ω hm ↦ ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hω ω hm
  refine ⟨hXpos ω hm, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hC0]
    exact hhi
  · have hmul : C * (C⁻¹ * Y ω) ≤ C * X ω := mul_le_mul_of_nonneg_left hlo hC0.le
    rwa [mul_inv_cancel_left₀ hC0.ne'] at hmul

/-- Transitivity of `IsUniformlyComparableOn`. -/
theorem trans (hXY : IsUniformlyComparableOn S X Y) (hYZ : IsUniformlyComparableOn S Y Z) :
    IsUniformlyComparableOn S X Z := by
  obtain ⟨C₁, hC₁, h₁⟩ := hXY
  obtain ⟨C₂, hC₂, h₂⟩ := hYZ
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun ω hm ↦ ?_⟩
  obtain ⟨_, hlo₁, hhi₁⟩ := h₁ ω hm
  obtain ⟨hZ, hlo₂, hhi₂⟩ := h₂ ω hm
  refine ⟨hZ, ?_, ?_⟩
  · rw [mul_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlo₂ (inv_nonneg.mpr hC₁0.le)).trans hlo₁
  · rw [mul_assoc]
    exact hhi₁.trans (mul_le_mul_of_nonneg_left hhi₂ hC₁0.le)

/-- Pointwise congruence of `IsUniformlyComparableOn` under equality on $S$. -/
theorem congr (hX : Set.EqOn X₁ X₂ S) (hY : Set.EqOn Y₁ Y₂ S) :
    IsUniformlyComparableOn S X₁ Y₁ ↔ IsUniformlyComparableOn S X₂ Y₂ := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun ω hm ↦ ?_⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun ω hm ↦ ?_⟩⟩
  · rw [← hX hm, ← hY hm]; exact h ω hm
  · rw [hX hm, hY hm]; exact h ω hm

/-- Monotonicity of `IsUniformlyComparableOn` under shrinking the index set. -/
theorem mono_set (hsub : S₁ ⊆ S₂) (h : IsUniformlyComparableOn S₂ X Y) :
    IsUniformlyComparableOn S₁ X Y := by
  obtain ⟨C, hC, hω⟩ := h
  exact ⟨C, hC, fun ω hm ↦ hω ω (hsub hm)⟩

/-- Uniform comparability on a binary union holds if and only if it holds on each piece. -/
@[simp, grind =]
theorem union_iff :
    IsUniformlyComparableOn (S₁ ∪ S₂) X Y ↔
      IsUniformlyComparableOn S₁ X Y ∧ IsUniformlyComparableOn S₂ X Y := by
  refine ⟨fun h ↦ ⟨h.mono_set Set.subset_union_left, h.mono_set Set.subset_union_right⟩, ?_⟩
  rintro ⟨⟨C₁, hC₁, h₁⟩, ⟨C₂, hC₂, h₂⟩⟩
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left C₁ C₂), fun ω hm ↦ ?_⟩
  rcases hm with hm₁ | hm₂
  · obtain ⟨hY, hlo, hhi⟩ := h₁ ω hm₁
    have hinv : (max C₁ C₂)⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁0 (le_max_left C₁ C₂)
    exact ⟨hY, (mul_le_mul_of_nonneg_right hinv hY.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hY.le)⟩
  · obtain ⟨hY, hlo, hhi⟩ := h₂ ω hm₂
    have hinv : (max C₁ C₂)⁻¹ ≤ C₂⁻¹ := inv_anti₀ hC₂0 (le_max_right C₁ C₂)
    exact ⟨hY, (mul_le_mul_of_nonneg_right hinv hY.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hY.le)⟩

/-- Pullback of `IsUniformlyComparableOn` along a map $f : \beta \to \alpha$ sending $T$ into
$S$. -/
theorem comp_mapsTo (h : IsUniformlyComparableOn S X Y) {f : β → α} {T : Set β}
    (hf : Set.MapsTo f T S) :
    IsUniformlyComparableOn T (fun x ↦ X (f x)) (fun x ↦ Y (f x)) := by
  obtain ⟨C, hC, hω⟩ := h
  exact ⟨C, hC, fun x hx ↦ hω (f x) (hf hx)⟩

/-- Multiplying the left-hand function by a positive constant preserves uniform comparability. -/
theorem const_mul_left (h : IsUniformlyComparableOn S X Y) {c : ℝ} (hc : 0 < c) :
    IsUniformlyComparableOn S (fun ω ↦ c * X ω) Y := by
  rw [isUniformlyComparableOn_iff_exists_pos] at h ⊢
  obtain ⟨a, b, ha, hb, hω⟩ := h
  refine ⟨c * a, c * b, mul_pos hc ha, mul_pos hc hb, fun ω hm ↦ ?_⟩
  obtain ⟨hY, hlo, hhi⟩ := hω ω hm
  refine ⟨hY, ?_, ?_⟩
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo hc.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi hc.le

/-- Multiplying the right-hand profile by a positive constant preserves uniform comparability. -/
theorem const_mul_right (h : IsUniformlyComparableOn S X Y) {c : ℝ} (hc : 0 < c) :
    IsUniformlyComparableOn S X (fun ω ↦ c * Y ω) :=
  (h.symm.const_mul_left hc).symm

/-- Pointwise multiplication preserves `IsUniformlyComparableOn`. -/
theorem mul (h₁ : IsUniformlyComparableOn S X₁ Y₁) (h₂ : IsUniformlyComparableOn S X₂ Y₂) :
    IsUniformlyComparableOn S (fun ω ↦ X₁ ω * X₂ ω) (fun ω ↦ Y₁ ω * Y₂ ω) := by
  have hX₁ := h₁.pos_left
  have hX₂ := h₂.pos_left
  obtain ⟨C₁, hC₁, hω₁⟩ := h₁
  obtain ⟨C₂, hC₂, hω₂⟩ := h₂
  have hC₁0 : 0 ≤ C₁⁻¹ := inv_nonneg.mpr (zero_le_one.trans hC₁)
  have hC₂0 : 0 ≤ C₂⁻¹ := inv_nonneg.mpr (zero_le_one.trans hC₂)
  refine ⟨C₁ * C₂, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun ω hm ↦ ?_⟩
  obtain ⟨hY₁, hlo₁, hhi₁⟩ := hω₁ ω hm
  obtain ⟨hY₂, hlo₂, hhi₂⟩ := hω₂ ω hm
  refine ⟨mul_pos hY₁ hY₂, ?_, ?_⟩
  · calc (C₁ * C₂)⁻¹ * (Y₁ ω * Y₂ ω)
        = (C₁⁻¹ * Y₁ ω) * (C₂⁻¹ * Y₂ ω) := by rw [mul_inv]; ring
      _ ≤ X₁ ω * X₂ ω := mul_le_mul hlo₁ hlo₂ (mul_nonneg hC₂0 hY₂.le) (hX₁ ω hm).le
  · calc X₁ ω * X₂ ω
        ≤ (C₁ * Y₁ ω) * (C₂ * Y₂ ω) :=
          mul_le_mul hhi₁ hhi₂ (hX₂ ω hm).le (mul_nonneg (zero_le_one.trans hC₁) hY₁.le)
      _ = (C₁ * C₂) * (Y₁ ω * Y₂ ω) := by ring

/-- Pointwise inversion preserves `IsUniformlyComparableOn`. -/
theorem inv (h : IsUniformlyComparableOn S X Y) :
    IsUniformlyComparableOn S (fun ω ↦ (X ω)⁻¹) (fun ω ↦ (Y ω)⁻¹) := by
  have hXpos := h.pos_left
  obtain ⟨C, hC, hω⟩ := h
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun ω hm ↦ ?_⟩
  obtain ⟨hY, hlo, hhi⟩ := hω ω hm
  have hX := hXpos ω hm
  refine ⟨inv_pos.mpr hY, ?_, ?_⟩
  · have hle : (C * Y ω)⁻¹ ≤ (X ω)⁻¹ := inv_anti₀ hX hhi
    rwa [mul_inv] at hle
  · have hle : (X ω)⁻¹ ≤ (C⁻¹ * Y ω)⁻¹ := inv_anti₀ (mul_pos (inv_pos.mpr hC0) hY) hlo
    rwa [mul_inv, inv_inv] at hle

/-- Pointwise division preserves `IsUniformlyComparableOn`. -/
theorem div (h₁ : IsUniformlyComparableOn S X₁ Y₁) (h₂ : IsUniformlyComparableOn S X₂ Y₂) :
    IsUniformlyComparableOn S (fun ω ↦ X₁ ω / X₂ ω) (fun ω ↦ Y₁ ω / Y₂ ω) := by
  simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- Natural-number powers preserve `IsUniformlyComparableOn`. -/
theorem pow (h : IsUniformlyComparableOn S X Y) (n : ℕ) :
    IsUniformlyComparableOn S (fun ω ↦ X ω ^ n) (fun ω ↦ Y ω ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using refl (fun _ _ ↦ zero_lt_one)
  | succ k ih => simpa only [pow_succ] using ih.mul h

/-- Finite products over `Finset` preserve `IsUniformlyComparableOn` (including the empty product
$1$). -/
theorem finset_prod {ι : Finset β} {X Y : β → α → ℝ}
    (h : ∀ i ∈ ι, IsUniformlyComparableOn S (X i) (Y i)) :
    IsUniformlyComparableOn S (fun ω ↦ ∏ i ∈ ι, X i ω) (fun ω ↦ ∏ i ∈ ι, Y i ω) := by
  classical
  induction ι using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using refl (fun _ _ ↦ zero_lt_one)
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Closure

end IsUniformlyComparableOn

/-- Every genuinely sharp Gaussian bound on $S$ is qualitatively sharp whenever the exponent $Z$
is nonnegative on $S$. -/
theorem IsGenuinelySharpGaussianOn.isQualitativelySharpGaussianOn
    {α : Type*} {S : Set α} {c : ℝ} {X Y Z : α → ℝ}
    (h : IsGenuinelySharpGaussianOn S c X Y Z) (hZ : ∀ ω ∈ S, 0 ≤ Z ω) :
    IsQualitativelySharpGaussianOn S X Y Z := by
  obtain ⟨hc, C, hC, hcomp⟩ := h
  refine ⟨C, c, c, hC, hc, hc, fun ω hm ↦ ?_⟩
  obtain ⟨hYexp, hlo, hhi⟩ := hcomp ω hm
  have hY : 0 < Y ω := pos_of_mul_pos_left hYexp (Real.exp_pos _).le
  exact ⟨hY, hZ ω hm, by simpa only [mul_assoc] using hlo, by simpa only [mul_assoc] using hhi⟩

/-! ### Canonical rational, exponential, and Gaussian-absorption comparability lemmas -/

/-- On $(0, \infty)$, the exponential profile $1 - e^{-u}$ is uniformly comparable to the rational
profile $u / (u + 1)$, satisfying $u / (u + 1) \le 1 - e^{-u} \le 2 u / (u + 1)$. -/
theorem isUniformlyComparableOn_one_sub_exp_neg :
    IsUniformlyComparableOn (Set.Ioi (0 : ℝ))
      (fun u ↦ 1 - Real.exp (-u)) (fun u ↦ u / (u + 1)) := by
  refine ⟨2, by norm_num, fun u (hu : 0 < u) ↦ ?_⟩
  have hu1 : 0 < u + 1 := by linarith
  have hpos : 0 < u / (u + 1) := div_pos hu hu1
  have hlo1 : u / (u + 1) ≤ 1 - Real.exp (-u) := by
    have hexp : (u + 1) * Real.exp (-u) ≤ 1 := by
      calc (u + 1) * Real.exp (-u)
          ≤ Real.exp u * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_le_iff₀ hu1]
    linarith
  have hhi : 1 - Real.exp (-u) ≤ 2 * (u / (u + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hu1]
    rcases le_total u 1 with hle | hge
    · have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have h2 : 0 ≤ 1 - Real.exp (-u) := hpos.le.trans hlo1
      nlinarith
    · have h1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
      nlinarith
  refine ⟨hpos, ?_, hhi⟩
  linarith

/-- On $(0, \infty)$, $\sinh u$ is uniformly comparable to $\frac{u}{u + 1} e^u$. -/
theorem isUniformlyComparableOn_sinh :
    IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) Real.sinh
      (fun u ↦ (u / (u + 1)) * Real.exp u) := by
  have hpull : IsUniformlyComparableOn (Set.Ioi (0 : ℝ))
      (fun u ↦ 1 - Real.exp (-(2 * u))) (fun u ↦ (2 * u) / (2 * u + 1)) :=
    isUniformlyComparableOn_one_sub_exp_neg.comp_mapsTo fun u (hu : 0 < u) ↦ by
      change 0 < 2 * u; linarith
  have hrat : IsUniformlyComparableOn (Set.Ioi (0 : ℝ))
      (fun u ↦ (2 * u) / (2 * u + 1)) (fun u ↦ u / (u + 1)) := by
    refine ⟨2, by norm_num, fun u (hu : 0 < u) ↦ ?_⟩
    have hu1 : 0 < u + 1 := by linarith
    have hu2 : 0 < 2 * u + 1 := by linarith
    refine ⟨div_pos hu hu1, ?_, ?_⟩
    · rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hu2]
      nlinarith
    · rw [mul_div_assoc', div_le_div_iff₀ hu2 hu1]
      nlinarith
  have hcomb := ((hpull.trans hrat).const_mul_left (c := 2⁻¹) (by norm_num)).mul
    (IsUniformlyComparableOn.refl (S := Set.Ioi (0 : ℝ)) (fun u _ ↦ Real.exp_pos u))
  refine (IsUniformlyComparableOn.congr (fun u _ ↦ ?_) (fun _ _ ↦ rfl)).mp hcomb
  rw [Real.sinh_eq]
  have hexp : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  linarith

/-- For $A > 0$ and $t > 0$, the rational saturation profile $A / (A + t)$ is uniformly comparable
to $\min(1, A / t)$, satisfying $\frac{1}{2}\min(1, A / t) \le A / (A + t) \le \min(1, A / t)$. -/
theorem isUniformlyComparableOn_div_add_min :
    IsUniformlyComparableOn {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
      (fun p ↦ p.1 / (p.1 + p.2)) (fun p ↦ min 1 (p.1 / p.2)) := by
  refine ⟨2, by norm_num, ?_⟩
  rintro ⟨A, t⟩ ⟨hA : 0 < A, ht : 0 < t⟩
  have hAt : 0 < A + t := add_pos hA ht
  have hmin_pos : 0 < min 1 (A / t) := lt_min zero_lt_one (div_pos hA ht)
  have hle_min : A / (A + t) ≤ min 1 (A / t) := by
    refine le_min ?_ ?_
    · rw [div_le_one hAt]; linarith
    · exact div_le_div_of_nonneg_left hA.le ht (by linarith)
  have hlo : 2⁻¹ * min 1 (A / t) ≤ A / (A + t) := by
    rcases le_total A t with hle | hge
    · calc 2⁻¹ * min 1 (A / t)
          ≤ 2⁻¹ * (A / t) :=
            mul_le_mul_of_nonneg_left (min_le_right 1 (A / t)) (by norm_num)
        _ = A / (2 * t) := by ring
        _ ≤ A / (A + t) := div_le_div_of_nonneg_left hA.le hAt (by linarith)
    · calc 2⁻¹ * min 1 (A / t)
          ≤ 2⁻¹ * 1 := mul_le_mul_of_nonneg_left (min_le_left 1 (A / t)) (by norm_num)
        _ = A / (2 * A) := by field_simp
        _ ≤ A / (A + t) := div_le_div_of_nonneg_left hA.le hAt (by linarith)
  exact ⟨hmin_pos, hlo, by linarith⟩

/-- Rescaling the denominator time parameter by any constant $c > 0$ preserves uniform
comparability of $A / (A + t)$ on $\{p \in \mathbb{R}^2 \mid p_1 > 0 \wedge p_2 > 0\}$. -/
theorem isUniformlyComparableOn_div_add_const_mul {c : ℝ} (hc : 0 < c) :
    IsUniformlyComparableOn {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
      (fun p ↦ p.1 / (p.1 + c * p.2)) (fun p ↦ p.1 / (p.1 + p.2)) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨(max 1 c)⁻¹, (min 1 c)⁻¹, inv_pos.mpr (zero_lt_one.trans_le (le_max_left 1 c)),
    inv_pos.mpr (lt_min zero_lt_one hc), ?_⟩
  rintro ⟨A, t⟩ ⟨hA : 0 < A, ht : 0 < t⟩
  have hAt : 0 < A + t := add_pos hA ht
  have hAct : 0 < A + c * t := add_pos hA (mul_pos hc ht)
  have hm : 0 < min 1 c := lt_min zero_lt_one hc
  have hM : 0 < max 1 c := zero_lt_one.trans_le (le_max_left 1 c)
  refine ⟨div_pos hA hAt, ?_, ?_⟩
  · rw [inv_mul_eq_div, div_div, mul_comm (A + t)]
    refine div_le_div_of_nonneg_left hA.le hAct ?_
    have h1 : 1 ≤ max 1 c := le_max_left 1 c
    have h2 : c ≤ max 1 c := le_max_right 1 c
    nlinarith
  · rw [inv_mul_eq_div, div_div, mul_comm (A + t)]
    refine div_le_div_of_nonneg_left hA.le (mul_pos hm hAt) ?_
    have h1 : min 1 c ≤ 1 := min_le_left 1 c
    have h2 : min 1 c ≤ c := min_le_right 1 c
    nlinarith

/-- If $A_1 \simeq A_2$ on $S$ and $T > 0$ on $S$, then
$A_1 / (A_1 + T) \simeq A_2 / (A_2 + T)$ on $S$. -/
theorem isUniformlyComparableOn_div_add_of_comparable {α : Type*} {S : Set α}
    {A₁ A₂ T : α → ℝ} (hA : IsUniformlyComparableOn S A₁ A₂) (hT : ∀ ω ∈ S, 0 < T ω) :
    IsUniformlyComparableOn S (fun ω ↦ A₁ ω / (A₁ ω + T ω)) (fun ω ↦ A₂ ω / (A₂ ω + T ω)) := by
  have hA₁pos := hA.pos_left
  obtain ⟨C, hC, hω⟩ := hA
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hCinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  refine ⟨C, hC, fun ω hm ↦ ?_⟩
  obtain ⟨hA₂, hlo, hhi⟩ := hω ω hm
  have hA₁ := hA₁pos ω hm
  have ht := hT ω hm
  have hd₁ : 0 < A₁ ω + T ω := add_pos hA₁ ht
  have hd₂ : 0 < A₂ ω + T ω := add_pos hA₂ ht
  refine ⟨div_pos hA₂ hd₂, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_div_iff₀ hd₂ hd₁]
    have h1 : C⁻¹ * (A₁ ω * A₂ ω) ≤ 1 * (A₁ ω * A₂ ω) :=
      mul_le_mul_of_nonneg_right hCinv (mul_pos hA₁ hA₂).le
    have h2 : C⁻¹ * A₂ ω * T ω ≤ A₁ ω * T ω := mul_le_mul_of_nonneg_right hlo ht.le
    linarith
  · rw [mul_div_assoc', div_le_div_iff₀ hd₁ hd₂]
    have h1 : 1 * (A₁ ω * A₂ ω) ≤ C * (A₁ ω * A₂ ω) :=
      mul_le_mul_of_nonneg_right hC (mul_pos hA₁ hA₂).le
    have h2 : A₁ ω * T ω ≤ C * A₂ ω * T ω := mul_le_mul_of_nonneg_right hhi ht.le
    linarith

/-- Gaussian absorption inequality: for every $\varepsilon > 0$, there exists $C > 0$ such that
$(a + 1)(b + 1) \le C (a b + 1) \exp(\varepsilon (a - b)^2)$ for all $a > 0$ and $b > 0$. -/
theorem exists_add_one_mul_le_mul_add_one_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ a > 0, ∀ b > 0,
      (a + 1) * (b + 1) ≤ C * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) := by
  let M : ℝ := max 1 (1 / ε)
  have hM1 : 1 ≤ M := le_max_left 1 (1 / ε)
  have hMε : 1 / ε ≤ M := le_max_right 1 (1 / ε)
  refine ⟨2 + M, by linarith, fun a ha b hb ↦ ?_⟩
  have hab_sum : a + b ≤ a * b + 1 + |a - b| := by
    rcases le_total b a with hba | hab
    · have hid : a * b + 1 + (a - b) - (a + b) = (a - b) * b + (b - 1) ^ 2 := by ring
      have hnn : 0 ≤ (a - b) * b + (b - 1) ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hba) hb.le) (sq_nonneg _)
      have habs : a - b ≤ |a - b| := le_abs_self (a - b)
      linarith
    · have hid : a * b + 1 + (b - a) - (a + b) = (b - a) * a + (a - 1) ^ 2 := by ring
      have hnn : 0 ≤ (b - a) * a + (a - 1) ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hab) ha.le) (sq_nonneg _)
      have habs : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self (b - a)
      linarith
  have hexp_ge_one : 1 ≤ Real.exp (ε * (a - b) ^ 2) :=
    Real.one_le_exp (mul_nonneg hε.le (sq_nonneg _))
  have hu_bound : |a - b| ≤ M * Real.exp (ε * (a - b) ^ 2) := by
    rcases le_or_gt |a - b| (1 / ε) with hsmall | hlarge
    · calc |a - b| ≤ 1 / ε := hsmall
        _ ≤ M := hMε
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * Real.exp (ε * (a - b) ^ 2) := mul_le_mul_of_nonneg_left hexp_ge_one (by linarith)
    · have h1 : 1 < ε * |a - b| := (div_lt_iff₀' hε).mp hlarge
      have h2 : |a - b| ≤ ε * (a - b) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (a - b)]
      calc |a - b| ≤ ε * (a - b) ^ 2 + 1 := by linarith
        _ ≤ Real.exp (ε * (a - b) ^ 2) := Real.add_one_le_exp _
        _ = 1 * Real.exp (ε * (a - b) ^ 2) := (one_mul _).symm
        _ ≤ M * Real.exp (ε * (a - b) ^ 2) :=
          mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le
  have hab1 : 1 ≤ a * b + 1 := by nlinarith
  calc (a + 1) * (b + 1)
      = a * b + 1 + (a + b) := by ring
    _ ≤ 2 * (a * b + 1) + |a - b| := by linarith
    _ ≤ 2 * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) +
          M * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) := by
        refine add_le_add ?_ ?_
        · exact le_mul_of_one_le_right (by positivity) hexp_ge_one
        · calc |a - b| ≤ M * Real.exp (ε * (a - b) ^ 2) := hu_bound
            _ = M * 1 * Real.exp (ε * (a - b) ^ 2) := by ring
            _ ≤ M * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hab1 (by linarith)) (Real.exp_pos _).le
    _ = (2 + M) * (a * b + 1) * Real.exp (ε * (a - b) ^ 2) := by ring

/-- Negative sharpness witness: without the Gaussian factor $\exp(\varepsilon (a - b)^2)$
($\varepsilon = 0$ in `exists_add_one_mul_le_mul_add_one_exp`), $(a + 1)(b + 1)$ is **not**
uniformly comparable to $a b + 1$ on $(0, \infty)^2$. -/
theorem not_isUniformlyComparableOn_add_one_mul_mul_add_one :
    ¬ IsUniformlyComparableOn {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
      (fun p ↦ (p.1 + 1) * (p.2 + 1)) (fun p ↦ p.1 * p.2 + 1) := by
  rintro ⟨C, hC, h⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h2C : 0 < 2 * C := by positivity
  obtain ⟨_, _, hhi⟩ := h (2 * C, (2 * C)⁻¹) ⟨h2C, inv_pos.mpr h2C⟩
  dsimp only at hhi
  rw [mul_inv_cancel₀ h2C.ne'] at hhi
  have hexpand : (2 * C + 1) * ((2 * C)⁻¹ + 1) = 2 * C + 2 + (2 * C)⁻¹ := by
    field_simp
    ring
  have hinv_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr h2C
  linarith

/-- Positive witness for `IsGenuinelySharpGaussianOn` on $(0, \infty)$:
$(1 - e^{-u}) e^{-u}$ satisfies a genuinely sharp Gaussian bound with rate $1$, profile
$u / (u + 1)$, and exponent $u$. -/
theorem isGenuinelySharpGaussianOn_one_sub_exp_neg_mul_exp :
    IsGenuinelySharpGaussianOn (Set.Ioi (0 : ℝ)) 1
      (fun u ↦ (1 - Real.exp (-u)) * Real.exp (-u)) (fun u ↦ u / (u + 1)) id :=
  ⟨zero_lt_one, by
    simpa only [neg_one_mul, id_eq] using
      isUniformlyComparableOn_one_sub_exp_neg.mul
        (IsUniformlyComparableOn.refl fun u _ ↦ Real.exp_pos (-u))⟩

/-- Positive witness for `IsQualitativelySharpGaussianOn` on $(0, \infty)$. -/
theorem isQualitativelySharpGaussianOn_one_sub_exp_neg_mul_exp :
    IsQualitativelySharpGaussianOn (Set.Ioi (0 : ℝ))
      (fun u ↦ (1 - Real.exp (-u)) * Real.exp (-u)) (fun u ↦ u / (u + 1)) id :=
  isGenuinelySharpGaussianOn_one_sub_exp_neg_mul_exp.isQualitativelySharpGaussianOn fun _ hu ↦ hu.le

/-- Negative witness for `IsQualitativelySharpGaussianOn` on $(0, \infty)$: the constant function
$1$ cannot satisfy a decaying Gaussian upper bound with profile $1$ and exponent $u$ on
$(0, \infty)$. -/
theorem not_isQualitativelySharpGaussianOn_const_one :
    ¬ IsQualitativelySharpGaussianOn (Set.Ioi (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) id := by
  rintro ⟨C, _, c₂, hC, _, hc₂, h⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨_, _, _, hhi⟩ := h (C / c₂) (div_pos hC0 hc₂)
  have hexp : -c₂ * id (C / c₂) = -C := by
    rw [id_eq]
    field_simp
  rw [mul_one, hexp] at hhi
  have hmul : 1 * Real.exp C ≤ C * Real.exp (-C) * Real.exp C :=
    mul_le_mul_of_nonneg_right hhi (Real.exp_pos C).le
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp C]

/-- Negative witness for `IsGenuinelySharpGaussianOn` on $(0, \infty)$ for every candidate rate
$c \in \mathbb{R}$. -/
theorem not_isGenuinelySharpGaussianOn_const_one (c : ℝ) :
    ¬ IsGenuinelySharpGaussianOn (Set.Ioi (0 : ℝ)) c (fun _ ↦ 1) (fun _ ↦ 1) id :=
  fun h ↦ not_isQualitativelySharpGaussianOn_const_one
    (h.isQualitativelySharpGaussianOn fun _ hu ↦ hu.le)

/-! ### Hyperbolic monotonicity and supermultiplicativity lemmas -/

section Hyperbolic

private lemma strictMonoOn_Ioi_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f' x) :
    StrictMonoOn f (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      have hx' : x ∈ Set.Ioi (0 : ℝ) := interior_subset hx
      rw [(hd x hx').deriv]
      exact hf' x hx'

private lemma strictAntiOn_Ioi_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioi (0 : ℝ), f' x < 0) :
    StrictAntiOn f (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      have hx' : x ∈ Set.Ioi (0 : ℝ) := interior_subset hx
      rw [(hd x hx').deriv]
      exact hf' x hx'

private lemma sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) : Real.sinh u < u * Real.cosh u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x := by
    intro x
    convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x) using 1
    ring
  have hmono : StrictMonoOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  simpa only [zero_mul, Real.sinh_zero, sub_zero, sub_pos] using hlt

/-- The function $u \mapsto \frac{\tanh u}{u}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_tanh_div_self :
    StrictAntiOn (fun u : ℝ ↦ Real.tanh u / u) (Set.Ioi 0) := by
  refine strictAntiOn_Ioi_of_hasDerivAt_neg
    (f' := fun u ↦ ((1 / Real.cosh u ^ 2) * u - Real.tanh u * 1) / u ^ 2)
    (fun u (hu : 0 < u) ↦ (Real.hasDerivAt_tanh u).div (hasDerivAt_id u) hu.ne')
    fun u (hu : 0 < u) ↦ ?_
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hnum : (1 / Real.cosh u ^ 2) * u - Real.tanh u * 1 < 0 := by
    have h2u : 2 * u < Real.sinh (2 * u) := Real.self_lt_sinh_iff.mpr (by positivity)
    rw [Real.sinh_two_mul] at h2u
    have hid : 2 * Real.cosh u ^ 2 * ((1 / Real.cosh u ^ 2) * u - Real.tanh u * 1) =
        2 * u - 2 * Real.sinh u * Real.cosh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
    have hprod_neg : 2 * Real.cosh u ^ 2 * ((1 / Real.cosh u ^ 2) * u - Real.tanh u * 1) < 0 := by
      linarith
    exact neg_of_mul_neg_right hprod_neg (by positivity)
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hu)

/-- For every $s \in (0, 1)$, the hyperbolic sine ratio $x \mapsto \frac{\sinh(s x)}{\sinh x}$ is
strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_sinh_mul_div_sinh {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun x : ℝ ↦ Real.sinh (s * x) / Real.sinh x) (Set.Ioi 0) := by
  obtain ⟨hs0, hs1⟩ := hs
  refine strictAntiOn_Ioi_of_hasDerivAt_neg
    (f' := fun x ↦
      (Real.cosh (s * x) * (s * 1) * Real.sinh x - Real.sinh (s * x) * Real.cosh x) /
        Real.sinh x ^ 2)
    (fun x (hx : 0 < x) ↦
      (((hasDerivAt_id x).const_mul s).sinh).div (Real.hasDerivAt_sinh x)
        (Real.sinh_pos_iff.mpr hx).ne')
    fun x (hx : 0 < x) ↦ ?_
  have hsx_pos : 0 < s * x := mul_pos hs0 hx
  have hsx_lt : s * x < x := by nlinarith
  have htanh : Real.tanh x / x < Real.tanh (s * x) / (s * x) :=
    strictAntiOn_tanh_div_self hsx_pos hx hsx_lt
  have hcsx : 0 < Real.cosh (s * x) := Real.cosh_pos (s * x)
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hmul := mul_lt_mul_of_pos_left htanh (show 0 < s * x * Real.cosh (s * x) * Real.cosh x by
    positivity)
  have hL : s * x * Real.cosh (s * x) * Real.cosh x * (Real.tanh x / x) =
      Real.cosh (s * x) * (s * 1) * Real.sinh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hR : s * x * Real.cosh (s * x) * Real.cosh x * (Real.tanh (s * x) / (s * x)) =
      Real.sinh (s * x) * Real.cosh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hL, hR] at hmul
  exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hx))

/-- The function $u \mapsto \frac{\sinh u}{u}$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_sinh_div_self :
    StrictMonoOn (fun u : ℝ ↦ Real.sinh u / u) (Set.Ioi 0) := by
  refine strictMonoOn_Ioi_of_hasDerivAt_pos
    (f' := fun u ↦ (Real.cosh u * u - Real.sinh u * 1) / u ^ 2)
    (fun u (hu : 0 < u) ↦ (Real.hasDerivAt_sinh u).div (hasDerivAt_id u) hu.ne')
    fun u (hu : 0 < u) ↦ ?_
  have hlt := sinh_lt_mul_cosh hu
  exact div_pos (by linarith) (sq_pos_of_pos hu)

/-- Strict supermultiplicativity of $u \mapsto \frac{\sinh u}{u}$ on $(0, \infty)$: for all
$a > 0$ and $b > 0$,
$\frac{\sinh a}{a} \cdot \frac{\sinh b}{b} < \frac{\sinh(a + b)}{a + b}$. -/
theorem sinh_div_mul_sinh_div_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sinh a / a) * (Real.sinh b / b) < Real.sinh (a + b) / (a + b) := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have ha' : Real.sinh a * (b * Real.sinh b) < (a * Real.cosh a) * (b * Real.sinh b) :=
    mul_lt_mul_of_pos_right (sinh_lt_mul_cosh ha) (mul_pos hb hsb)
  have hb' : Real.sinh b * (a * Real.sinh a) < (b * Real.cosh b) * (a * Real.sinh a) :=
    mul_lt_mul_of_pos_right (sinh_lt_mul_cosh hb) (mul_pos ha hsa)
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos ha hb) (add_pos ha hb), Real.sinh_add]
  linarith

end Hyperbolic

end WeylChamber

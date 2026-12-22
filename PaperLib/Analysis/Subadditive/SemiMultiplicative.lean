module

public import Mathlib.Analysis.Subadditive

/-!
# Semi-Multiplicative Functions, Almost Semi-Additive Transfers, and Conjugate Scale Transforms

In nonlinear elliptic differential inequalities, Orlicz–Sobolev theory, and asymptotic growth
analysis on $(0, \infty)$, nonlinearities frequently satisfy submultiplicativity up to a positive
factor ($c \, g(t_1 t_2) \le g(t_1) g(t_2)$ for $t_1, t_2 > 0$). Under the group isomorphism
$\exp : (\mathbb{R}, +) \xrightarrow{\sim} ((0, \infty), \cdot)$, semi-multiplicativity and almost
semi-multiplicativity correspond to subadditivity and almost semi-additivity on $\mathbb{R}$. When
an elliptic principal part is governed by an increasing bijection $\varphi$ of $(0, \infty)$ with
almost semi-multiplicative inverse $\varphi^{-1}$, the conjugate scale transform
$\eta(t) := t / \varphi^{-1}(1 / t)$ governs capacity and blow-up estimates via its inverse
$\eta^{-1}$ and a reciprocal scale-product inequality.

## Main declarations

* `Subadditive.IsSemiMultiplicativeOnPos`, `Subadditive.IsMultiplicativeOnPos`,
  `Subadditive.IsAlmostSemiMultiplicativeWith`, `Subadditive.IsAlmostSemiMultiplicative`,
  `Subadditive.IsAlmostSemiAdditiveWith`, `Subadditive.IsAlmostSemiAdditive`: positive
  multiplicative and additive subadditivity predicates.
* `Subadditive.isSemiMultiplicativeOnPos_iff_subadditive_log_comp_exp`,
  `Subadditive.isAlmostSemiMultiplicative_iff_isAlmostSemiAdditive_log_comp_exp`: exact transfers
  along $s \mapsto \log(g(\exp s))$.
* `Subadditive.IsAlmostSemiMultiplicative.mul`,
  `Subadditive.IsAlmostSemiMultiplicative.comp_of_monotoneOn`,
  `Subadditive.not_isAlmostSemiMultiplicative_inv_comp_one_add`: product and monotone superposition
  closure and sharpness of outer monotonicity.
* `Subadditive.IsAlmostSemiMultiplicativeWith.div_le_map_mul`,
  `Subadditive.IsAlmostSemiMultiplicative.exists_dilation_bounds`,
  `Subadditive.IsAlmostSemiMultiplicative.exists_le_of_div_mem_Icc`: quotient lower bounds,
  two-sided dilation bounds, and compact ratio estimates.
* `Subadditive.conjScaleTransform`, `Subadditive.conjScaleInv`,
  `Subadditive.bijOn_conjScaleTransform`, `Subadditive.continuousOn_conjScaleTransform`,
  `Subadditive.isAlmostSemiMultiplicative_conjScaleInv`,
  `Subadditive.exists_dilation_bounds_conjScaleTransform`,
  `Subadditive.exists_dilation_bounds_conjScaleInv`,
  `Subadditive.exists_mul_conjScaleTransform_div_conjScaleInv_le`: conjugate scale transform,
  canonical inverse, dilation bounds, and reciprocal scale-product inequality.
* `Subadditive.isMultiplicativeOnPos_rpow`,
  `Subadditive.isAlmostSemiMultiplicative_rpow_mul_log_rpow`,
  `Subadditive.not_isAlmostSemiMultiplicative_exp`: power, logarithmic-power, and exponential
  benchmark witnesses.

## References

* A. A. Kon'kov, *On blow-up conditions for solutions of differential inequalities with
  $\varphi$-Laplacian*, arXiv:2212.13493 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. Multiplicative, semi-multiplicative, and almost semi-additive predicates -/

section Predicates

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is positive and *semi-multiplicative* on
$(0, \infty)$ if $0 < g(t)$ for all $t > 0$ and $g(t_1 t_2) \le g(t_1) g(t_2)$ ($t_1, t_2 > 0$). -/
def IsSemiMultiplicativeOnPos (g : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) ≤ g t₁ * g t₂

/-- Definitional equality expanding `Subadditive.IsSemiMultiplicativeOnPos g`. -/
theorem isSemiMultiplicativeOnPos_def (g : ℝ → ℝ) :
    IsSemiMultiplicativeOnPos g =
      ((∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) ≤ g t₁ * g t₂) := rfl

/-- Unfolding characterization of `Subadditive.IsSemiMultiplicativeOnPos`. -/
@[simp, grind =] theorem isSemiMultiplicativeOnPos_iff {g : ℝ → ℝ} :
    IsSemiMultiplicativeOnPos g ↔
      (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) ≤ g t₁ * g t₂ := Iff.rfl

/-- Positivity projection for `Subadditive.IsSemiMultiplicativeOnPos`. -/
theorem IsSemiMultiplicativeOnPos.pos {g : ℝ → ℝ} (hg : IsSemiMultiplicativeOnPos g) {t : ℝ}
    (ht : 0 < t) : 0 < g t := hg.1 t ht

/-- Multiplicative subadditivity projection for `Subadditive.IsSemiMultiplicativeOnPos`. -/
theorem IsSemiMultiplicativeOnPos.map_mul_le {g : ℝ → ℝ} (hg : IsSemiMultiplicativeOnPos g)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : g (t₁ * t₂) ≤ g t₁ * g t₂ := hg.2 t₁ ht₁ t₂ ht₂

/-- Every semi-multiplicative positive function on $(0, \infty)$ satisfies $1 \le g(1)$. -/
theorem IsSemiMultiplicativeOnPos.one_le_map_one {g : ℝ → ℝ} (hg : IsSemiMultiplicativeOnPos g) :
    1 ≤ g 1 := by
  have h1 : 0 < g 1 := hg.pos zero_lt_one
  have hmul : g 1 ≤ g 1 * g 1 := by simpa only [mul_one] using hg.map_mul_le zero_lt_one zero_lt_one
  nlinarith

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is positive and *multiplicative* on $(0, \infty)$ if
$0 < g(t)$ for all $t > 0$ and $g(t_1 t_2) = g(t_1) g(t_2)$ for all $t_1, t_2 > 0$. -/
def IsMultiplicativeOnPos (g : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) = g t₁ * g t₂

/-- Definitional equality expanding `Subadditive.IsMultiplicativeOnPos g`. -/
theorem isMultiplicativeOnPos_def (g : ℝ → ℝ) :
    IsMultiplicativeOnPos g =
      ((∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) = g t₁ * g t₂) := rfl

/-- Unfolding characterization of `Subadditive.IsMultiplicativeOnPos`. -/
@[simp, grind =] theorem isMultiplicativeOnPos_iff {g : ℝ → ℝ} :
    IsMultiplicativeOnPos g ↔
      (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, g (t₁ * t₂) = g t₁ * g t₂ := Iff.rfl

/-- Positivity projection for `Subadditive.IsMultiplicativeOnPos`. -/
theorem IsMultiplicativeOnPos.pos {g : ℝ → ℝ} (hg : IsMultiplicativeOnPos g) {t : ℝ}
    (ht : 0 < t) : 0 < g t := hg.1 t ht

/-- Multiplicativity projection for `Subadditive.IsMultiplicativeOnPos`. -/
theorem IsMultiplicativeOnPos.map_mul {g : ℝ → ℝ} (hg : IsMultiplicativeOnPos g) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) : g (t₁ * t₂) = g t₁ * g t₂ := hg.2 t₁ ht₁ t₂ ht₂

/-- Every multiplicative positive function on $(0, \infty)$ satisfies $g(1) = 1$. -/
theorem IsMultiplicativeOnPos.map_one {g : ℝ → ℝ} (hg : IsMultiplicativeOnPos g) : g 1 = 1 := by
  have h1 : 0 < g 1 := hg.pos zero_lt_one
  have hmul : g 1 = g 1 * g 1 := by simpa only [mul_one] using hg.map_mul zero_lt_one zero_lt_one
  nlinarith

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is *almost semi-multiplicative* on $(0, \infty)$ with
constant $c$ if $0 < c$, $0 < g(t)$ for all $t > 0$, and $c \, g(t_1 t_2) \le g(t_1) g(t_2)$ for all
$t_1, t_2 > 0$. -/
def IsAlmostSemiMultiplicativeWith (c : ℝ) (g : ℝ → ℝ) : Prop :=
  0 < c ∧ (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, c * g (t₁ * t₂) ≤ g t₁ * g t₂

/-- Definitional equality expanding `Subadditive.IsAlmostSemiMultiplicativeWith c g`. -/
theorem isAlmostSemiMultiplicativeWith_def (c : ℝ) (g : ℝ → ℝ) :
    IsAlmostSemiMultiplicativeWith c g =
      (0 < c ∧ (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, c * g (t₁ * t₂) ≤ g t₁ * g t₂) := rfl

/-- Unfolding characterization of `Subadditive.IsAlmostSemiMultiplicativeWith`. -/
@[simp, grind =] theorem isAlmostSemiMultiplicativeWith_iff {c : ℝ} {g : ℝ → ℝ} :
    IsAlmostSemiMultiplicativeWith c g ↔
      0 < c ∧ (∀ t > 0, 0 < g t) ∧ ∀ t₁ > 0, ∀ t₂ > 0, c * g (t₁ * t₂) ≤ g t₁ * g t₂ := Iff.rfl

/-- Positivity of the constant $c$ in `Subadditive.IsAlmostSemiMultiplicativeWith c g`. -/
theorem IsAlmostSemiMultiplicativeWith.const_pos {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) : 0 < c := hg.1

/-- Positivity of $g(t)$ for $t > 0$ under `Subadditive.IsAlmostSemiMultiplicativeWith c g`. -/
theorem IsAlmostSemiMultiplicativeWith.pos {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {t : ℝ} (ht : 0 < t) : 0 < g t := hg.2.1 t ht

/-- Multiplicative bound $c \, g(t_1 t_2) \le g(t_1) g(t_2)$ for $t_1, t_2 > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.mul_map_mul_le {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    c * g (t₁ * t₂) ≤ g t₁ * g t₂ := hg.2.2 t₁ ht₁ t₂ ht₂

/-- Rearranged upper bound $g(t_1 t_2) \le c^{-1} g(t_1) g(t_2)$ for $t_1, t_2 > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.map_mul_le_inv_mul {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    g (t₁ * t₂) ≤ c⁻¹ * (g t₁ * g t₂) := by
  rw [inv_mul_eq_div, le_div_iff₀' hg.const_pos]
  exact hg.mul_map_mul_le ht₁ ht₂

/-- Decreasing the positive constant preserves `Subadditive.IsAlmostSemiMultiplicativeWith`. -/
theorem IsAlmostSemiMultiplicativeWith.mono_const {c c' : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) (hc' : 0 < c') (hle : c' ≤ c) :
    IsAlmostSemiMultiplicativeWith c' g :=
  ⟨hc', hg.2.1, fun _ ht₁ _ ht₂ ↦
    (mul_le_mul_of_nonneg_right hle (hg.pos (mul_pos ht₁ ht₂)).le).trans
      (hg.mul_map_mul_le ht₁ ht₂)⟩

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is *almost semi-multiplicative* on $(0, \infty)$ if
there exists $c > 0$ such that `Subadditive.IsAlmostSemiMultiplicativeWith c g` holds. -/
def IsAlmostSemiMultiplicative (g : ℝ → ℝ) : Prop :=
  ∃ c, IsAlmostSemiMultiplicativeWith c g

/-- Definitional equality expanding `Subadditive.IsAlmostSemiMultiplicative g`. -/
theorem isAlmostSemiMultiplicative_def (g : ℝ → ℝ) :
    IsAlmostSemiMultiplicative g = ∃ c, IsAlmostSemiMultiplicativeWith c g := rfl

/-- Unfolding characterization of `Subadditive.IsAlmostSemiMultiplicative`. -/
@[simp, grind =] theorem isAlmostSemiMultiplicative_iff {g : ℝ → ℝ} :
    IsAlmostSemiMultiplicative g ↔ ∃ c, IsAlmostSemiMultiplicativeWith c g := Iff.rfl

/-- Equivalence factoring positivity on $(0, \infty)$ out of the existential quantifier in
`Subadditive.IsAlmostSemiMultiplicative`. -/
theorem isAlmostSemiMultiplicative_iff_pos_and_exists {g : ℝ → ℝ} :
    IsAlmostSemiMultiplicative g ↔
      (∀ t > 0, 0 < g t) ∧ ∃ c > 0, ∀ t₁ > 0, ∀ t₂ > 0, c * g (t₁ * t₂) ≤ g t₁ * g t₂ :=
  ⟨fun ⟨c, hc, hpos, hmul⟩ ↦ ⟨hpos, c, hc, hmul⟩,
    fun ⟨hpos, c, hc, hmul⟩ ↦ ⟨c, hc, hpos, hmul⟩⟩

/-- Forgetting the explicit constant yields `Subadditive.IsAlmostSemiMultiplicative`. -/
theorem IsAlmostSemiMultiplicativeWith.isAlmostSemiMultiplicative {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) : IsAlmostSemiMultiplicative g := ⟨c, hg⟩

/-- Positivity of $g(t)$ for $t > 0$ under `Subadditive.IsAlmostSemiMultiplicative`. -/
theorem IsAlmostSemiMultiplicative.pos {g : ℝ → ℝ} (hg : IsAlmostSemiMultiplicative g) {t : ℝ}
    (ht : 0 < t) : 0 < g t :=
  let ⟨_, h⟩ := hg; h.pos ht

/-- A function $G : \mathbb{R} \to \mathbb{R}$ is *almost semi-additive* with constant $C$ if
$0 < C$ and $G(s_1 + s_2) - C \le G(s_1) + G(s_2)$ for all $s_1, s_2 \in \mathbb{R}$. -/
def IsAlmostSemiAdditiveWith (C : ℝ) (G : ℝ → ℝ) : Prop :=
  0 < C ∧ ∀ s₁ s₂ : ℝ, G (s₁ + s₂) - C ≤ G s₁ + G s₂

/-- Definitional equality expanding `Subadditive.IsAlmostSemiAdditiveWith C G`. -/
theorem isAlmostSemiAdditiveWith_def (C : ℝ) (G : ℝ → ℝ) :
    IsAlmostSemiAdditiveWith C G = (0 < C ∧ ∀ s₁ s₂ : ℝ, G (s₁ + s₂) - C ≤ G s₁ + G s₂) := rfl

/-- Unfolding characterization of `Subadditive.IsAlmostSemiAdditiveWith`. -/
@[simp, grind =] theorem isAlmostSemiAdditiveWith_iff {C : ℝ} {G : ℝ → ℝ} :
    IsAlmostSemiAdditiveWith C G ↔ 0 < C ∧ ∀ s₁ s₂ : ℝ, G (s₁ + s₂) - C ≤ G s₁ + G s₂ := Iff.rfl

/-- A function $G : \mathbb{R} \to \mathbb{R}$ is *almost semi-additive* if there exists $C > 0$
such that `Subadditive.IsAlmostSemiAdditiveWith C G` holds. -/
def IsAlmostSemiAdditive (G : ℝ → ℝ) : Prop :=
  ∃ C, IsAlmostSemiAdditiveWith C G

/-- Definitional equality expanding `Subadditive.IsAlmostSemiAdditive G`. -/
theorem isAlmostSemiAdditive_def (G : ℝ → ℝ) :
    IsAlmostSemiAdditive G = ∃ C, IsAlmostSemiAdditiveWith C G := rfl

/-- Unfolding characterization of `Subadditive.IsAlmostSemiAdditive`. -/
@[simp, grind =] theorem isAlmostSemiAdditive_iff {G : ℝ → ℝ} :
    IsAlmostSemiAdditive G ↔ ∃ C, IsAlmostSemiAdditiveWith C G := Iff.rfl

/-- Forgetting the explicit additive slack $C$ yields `Subadditive.IsAlmostSemiAdditive`. -/
theorem IsAlmostSemiAdditiveWith.isAlmostSemiAdditive {C : ℝ} {G : ℝ → ℝ}
    (hG : IsAlmostSemiAdditiveWith C G) : IsAlmostSemiAdditive G := ⟨C, hG⟩

/-- For $C > 0$, $G$ is almost semi-additive with constant $C$ if and only if $s \mapsto G(s) + C$
is globally subadditive on $\mathbb{R}$. -/
theorem isAlmostSemiAdditiveWith_iff_subadditive_add {C : ℝ} (hC : 0 < C) {G : ℝ → ℝ} :
    IsAlmostSemiAdditiveWith C G ↔ Subadditive (fun s ↦ G s + C) := by
  refine ⟨fun ⟨_, h⟩ s₁ s₂ ↦ by dsimp only; linarith [h s₁ s₂], fun h ↦ ⟨hC, fun s₁ s₂ ↦ ?_⟩⟩
  have hs := h s₁ s₂
  dsimp only at hs
  linarith

/-- Every subadditive function $G : \mathbb{R} \to \mathbb{R}$ is almost semi-additive. -/
theorem isAlmostSemiAdditive {G : ℝ → ℝ} (hG : Subadditive G) : IsAlmostSemiAdditive G :=
  ⟨1, zero_lt_one, fun s₁ s₂ ↦ by linarith [hG s₁ s₂]⟩

end Predicates

/-! ### 2. Logarithmic-exponential isomorphism equivalences -/

section LogExpIsomorphism

/-- For a function $g : \mathbb{R} \to \mathbb{R}$ positive on $(0, \infty)$, $g$ is
semi-multiplicative on $(0, \infty)$ if and only if $s \mapsto \log(g(\exp s))$ is subadditive on
$\mathbb{R}$. -/
theorem isSemiMultiplicativeOnPos_iff_subadditive_log_comp_exp {g : ℝ → ℝ}
    (hg_pos : ∀ t > 0, 0 < g t) :
    IsSemiMultiplicativeOnPos g ↔ Subadditive (fun s ↦ Real.log (g (Real.exp s))) := by
  refine ⟨fun hg s₁ s₂ ↦ ?_, fun hsub ↦ ⟨hg_pos, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩⟩
  · dsimp only
    have he₁ : 0 < Real.exp s₁ := Real.exp_pos s₁
    have he₂ : 0 < Real.exp s₂ := Real.exp_pos s₂
    rw [Real.exp_add, ← Real.log_mul (hg.pos he₁).ne' (hg.pos he₂).ne']
    exact Real.log_le_log (hg.pos (mul_pos he₁ he₂)) (hg.map_mul_le he₁ he₂)
  · have h := hsub (Real.log t₁) (Real.log t₂)
    dsimp only at h
    rw [Real.exp_add, Real.exp_log ht₁, Real.exp_log ht₂,
      ← Real.log_mul (hg_pos t₁ ht₁).ne' (hg_pos t₂ ht₂).ne'] at h
    exact (Real.log_le_log_iff (hg_pos (t₁ * t₂) (mul_pos ht₁ ht₂))
      (mul_pos (hg_pos t₁ ht₁) (hg_pos t₂ ht₂))).mp h

/-- For a function $g : \mathbb{R} \to \mathbb{R}$ positive on $(0, \infty)$, $g$ is almost
semi-multiplicative on $(0, \infty)$ if and only if $s \mapsto \log(g(\exp s))$ is almost
semi-additive on $\mathbb{R}$. -/
theorem isAlmostSemiMultiplicative_iff_isAlmostSemiAdditive_log_comp_exp {g : ℝ → ℝ}
    (hg_pos : ∀ t > 0, 0 < g t) :
    IsAlmostSemiMultiplicative g ↔ IsAlmostSemiAdditive (fun s ↦ Real.log (g (Real.exp s))) := by
  refine ⟨fun ⟨c, hg⟩ ↦ ?_, fun ⟨C, _, hadd⟩ ↦ ?_⟩
  · set c' : ℝ := min c (1 / 2)
    have hc'_pos : 0 < c' := lt_min hg.const_pos (by norm_num)
    have hc'_lt : c' < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
    have hg' : IsAlmostSemiMultiplicativeWith c' g :=
      hg.mono_const hc'_pos (min_le_left c (1 / 2))
    refine ⟨-Real.log c', neg_pos.mpr (Real.log_neg hc'_pos hc'_lt), fun s₁ s₂ ↦ ?_⟩
    dsimp only
    have he₁ : 0 < Real.exp s₁ := Real.exp_pos s₁
    have he₂ : 0 < Real.exp s₂ := Real.exp_pos s₂
    have hlog : Real.log (c' * g (Real.exp s₁ * Real.exp s₂)) ≤
        Real.log (g (Real.exp s₁) * g (Real.exp s₂)) :=
      Real.log_le_log (mul_pos hc'_pos (hg_pos _ (mul_pos he₁ he₂))) (hg'.mul_map_mul_le he₁ he₂)
    rw [Real.log_mul hc'_pos.ne' (hg_pos _ (mul_pos he₁ he₂)).ne',
      Real.log_mul (hg_pos _ he₁).ne' (hg_pos _ he₂).ne'] at hlog
    rw [Real.exp_add]
    linarith
  · refine ⟨Real.exp (-C), Real.exp_pos (-C), hg_pos, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have h := hadd (Real.log t₁) (Real.log t₂)
    dsimp only at h
    rw [Real.exp_add, Real.exp_log ht₁, Real.exp_log ht₂] at h
    have hexp := Real.exp_le_exp.mpr h
    rwa [sub_eq_neg_add, Real.exp_add, Real.exp_log (hg_pos (t₁ * t₂) (mul_pos ht₁ ht₂)),
      Real.exp_add, Real.exp_log (hg_pos t₁ ht₁), Real.exp_log (hg_pos t₂ ht₂)] at hexp

end LogExpIsomorphism

/-! ### 3. Algebraic closure, monotone superposition, and scaling bounds -/

section ClosureAndScaling

/-- Every multiplicative positive function on $(0, \infty)$ is semi-multiplicative. -/
theorem IsMultiplicativeOnPos.isSemiMultiplicativeOnPos {g : ℝ → ℝ}
    (hg : IsMultiplicativeOnPos g) : IsSemiMultiplicativeOnPos g :=
  ⟨hg.1, fun _ ht₁ _ ht₂ ↦ (hg.map_mul ht₁ ht₂).le⟩

/-- Every semi-multiplicative positive function on $(0, \infty)$ is almost semi-multiplicative with
constant $1$. -/
theorem IsSemiMultiplicativeOnPos.isAlmostSemiMultiplicativeWith_one {g : ℝ → ℝ}
    (hg : IsSemiMultiplicativeOnPos g) : IsAlmostSemiMultiplicativeWith 1 g :=
  ⟨zero_lt_one, hg.1, fun _ ht₁ _ ht₂ ↦ by simpa only [one_mul] using hg.map_mul_le ht₁ ht₂⟩

/-- Every semi-multiplicative positive function on $(0, \infty)$ is almost semi-multiplicative. -/
theorem IsSemiMultiplicativeOnPos.isAlmostSemiMultiplicative {g : ℝ → ℝ}
    (hg : IsSemiMultiplicativeOnPos g) : IsAlmostSemiMultiplicative g :=
  hg.isAlmostSemiMultiplicativeWith_one.isAlmostSemiMultiplicative

/-- Every multiplicative positive function on $(0, \infty)$ is almost semi-multiplicative. -/
theorem IsMultiplicativeOnPos.isAlmostSemiMultiplicative {g : ℝ → ℝ}
    (hg : IsMultiplicativeOnPos g) : IsAlmostSemiMultiplicative g :=
  hg.isSemiMultiplicativeOnPos.isAlmostSemiMultiplicative

/-- Pointwise product of two multiplicative positive functions on $(0, \infty)$ is
multiplicative. -/
theorem IsMultiplicativeOnPos.mul {g₁ g₂ : ℝ → ℝ} (hg₁ : IsMultiplicativeOnPos g₁)
    (hg₂ : IsMultiplicativeOnPos g₂) : IsMultiplicativeOnPos (fun t ↦ g₁ t * g₂ t) :=
  ⟨fun _ ht ↦ mul_pos (hg₁.pos ht) (hg₂.pos ht), fun _ ht₁ _ ht₂ ↦ by
    dsimp only; rw [hg₁.map_mul ht₁ ht₂, hg₂.map_mul ht₁ ht₂]; ring⟩

/-- Pointwise product of two semi-multiplicative positive functions on $(0, \infty)$ is
semi-multiplicative. -/
theorem IsSemiMultiplicativeOnPos.mul {g₁ g₂ : ℝ → ℝ} (hg₁ : IsSemiMultiplicativeOnPos g₁)
    (hg₂ : IsSemiMultiplicativeOnPos g₂) : IsSemiMultiplicativeOnPos (fun t ↦ g₁ t * g₂ t) :=
  ⟨fun _ ht ↦ mul_pos (hg₁.pos ht) (hg₂.pos ht), fun _ ht₁ _ ht₂ ↦ by
    dsimp only
    calc g₁ _ * g₂ _ ≤ (g₁ _ * g₁ _) * (g₂ _ * g₂ _) :=
          mul_le_mul (hg₁.map_mul_le ht₁ ht₂) (hg₂.map_mul_le ht₁ ht₂)
            (hg₂.pos (mul_pos ht₁ ht₂)).le (mul_pos (hg₁.pos ht₁) (hg₁.pos ht₂)).le
      _ = _ := by ring⟩

/-- Quantitative product closure for `Subadditive.IsAlmostSemiMultiplicativeWith`. -/
theorem IsAlmostSemiMultiplicativeWith.mul {c₁ c₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAlmostSemiMultiplicativeWith c₁ g₁) (hg₂ : IsAlmostSemiMultiplicativeWith c₂ g₂) :
    IsAlmostSemiMultiplicativeWith (c₁ * c₂) (fun t ↦ g₁ t * g₂ t) :=
  ⟨mul_pos hg₁.const_pos hg₂.const_pos, fun _ ht ↦ mul_pos (hg₁.pos ht) (hg₂.pos ht),
    fun t₁ ht₁ t₂ ht₂ ↦ by
      dsimp only
      calc (c₁ * c₂) * (g₁ (t₁ * t₂) * g₂ (t₁ * t₂))
          = (c₁ * g₁ (t₁ * t₂)) * (c₂ * g₂ (t₁ * t₂)) := by ring
        _ ≤ (g₁ t₁ * g₁ t₂) * (g₂ t₁ * g₂ t₂) :=
            mul_le_mul (hg₁.mul_map_mul_le ht₁ ht₂) (hg₂.mul_map_mul_le ht₁ ht₂)
              (mul_pos hg₂.const_pos (hg₂.pos (mul_pos ht₁ ht₂))).le
              (mul_pos (hg₁.pos ht₁) (hg₁.pos ht₂)).le
        _ = (g₁ t₁ * g₂ t₁) * (g₁ t₂ * g₂ t₂) := by ring⟩

/-- Pointwise product of two almost semi-multiplicative functions on $(0, \infty)$ is almost
semi-multiplicative. -/
theorem IsAlmostSemiMultiplicative.mul {g₁ g₂ : ℝ → ℝ} (hg₁ : IsAlmostSemiMultiplicative g₁)
    (hg₂ : IsAlmostSemiMultiplicative g₂) : IsAlmostSemiMultiplicative (fun t ↦ g₁ t * g₂ t) :=
  let ⟨_, h₁⟩ := hg₁; let ⟨_, h₂⟩ := hg₂; (h₁.mul h₂).isAlmostSemiMultiplicative

/-- Multiplying an almost semi-multiplicative function by a positive constant $a > 0$ preserves
`Subadditive.IsAlmostSemiMultiplicative`. -/
theorem IsAlmostSemiMultiplicative.const_mul {g : ℝ → ℝ} (hg : IsAlmostSemiMultiplicative g)
    {a : ℝ} (ha : 0 < a) : IsAlmostSemiMultiplicative (fun t ↦ a * g t) := by
  obtain ⟨c, h⟩ := hg
  refine ⟨a * c, mul_pos ha h.const_pos, fun _ ht ↦ mul_pos ha (h.pos ht), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only
  calc (a * c) * (a * g (t₁ * t₂)) = a ^ 2 * (c * g (t₁ * t₂)) := by ring
    _ ≤ a ^ 2 * (g t₁ * g t₂) :=
        mul_le_mul_of_nonneg_left (h.mul_map_mul_le ht₁ ht₂) (sq_nonneg a)
    _ = (a * g t₁) * (a * g t₂) := by ring

/-- Quantitative superposition closure: if $g_1$ is almost semi-multiplicative with constant $c_1$
and nondecreasing on $(0, \infty)$, and $g_2$ is almost semi-multiplicative with constant $c_2$,
then $g_1 \circ g_2$ is almost semi-multiplicative with constant $c_1^2 / g_1(c_2^{-1})$. -/
theorem IsAlmostSemiMultiplicativeWith.comp_of_monotoneOn {c₁ c₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAlmostSemiMultiplicativeWith c₁ g₁) (hmono : MonotoneOn g₁ (Ioi 0))
    (hg₂ : IsAlmostSemiMultiplicativeWith c₂ g₂) :
    IsAlmostSemiMultiplicativeWith (c₁ ^ 2 / g₁ c₂⁻¹) (g₁ ∘ g₂) := by
  have hc₁ : 0 < c₁ := hg₁.const_pos
  have hc₂_inv : 0 < c₂⁻¹ := inv_pos.mpr hg₂.const_pos
  have hg₁_c₂ : 0 < g₁ c₂⁻¹ := hg₁.pos hc₂_inv
  refine ⟨div_pos (sq_pos_of_pos hc₁) hg₁_c₂, fun _ ht ↦ hg₁.pos (hg₂.pos ht),
    fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  have hp₁ : 0 < g₂ t₁ := hg₂.pos ht₁
  have hp₂ : 0 < g₂ t₂ := hg₂.pos ht₂
  have hp₁₂ : 0 < g₂ (t₁ * t₂) := hg₂.pos (mul_pos ht₁ ht₂)
  have hstep1 : g₁ (g₂ (t₁ * t₂)) ≤ g₁ (c₂⁻¹ * (g₂ t₁ * g₂ t₂)) :=
    hmono hp₁₂ (mul_pos hc₂_inv (mul_pos hp₁ hp₂)) (hg₂.map_mul_le_inv_mul ht₁ ht₂)
  have hstep2 : c₁ * g₁ (c₂⁻¹ * (g₂ t₁ * g₂ t₂)) ≤ g₁ c₂⁻¹ * g₁ (g₂ t₁ * g₂ t₂) :=
    hg₁.mul_map_mul_le hc₂_inv (mul_pos hp₁ hp₂)
  have hstep3 : c₁ * g₁ (g₂ t₁ * g₂ t₂) ≤ g₁ (g₂ t₁) * g₁ (g₂ t₂) :=
    hg₁.mul_map_mul_le hp₁ hp₂
  rw [div_mul_eq_mul_div, div_le_iff₀ hg₁_c₂]
  calc c₁ ^ 2 * g₁ (g₂ (t₁ * t₂)) = c₁ * (c₁ * g₁ (g₂ (t₁ * t₂))) := by ring
    _ ≤ c₁ * (c₁ * g₁ (c₂⁻¹ * (g₂ t₁ * g₂ t₂))) := by gcongr
    _ ≤ c₁ * (g₁ c₂⁻¹ * g₁ (g₂ t₁ * g₂ t₂)) := by gcongr
    _ = (c₁ * g₁ (g₂ t₁ * g₂ t₂)) * g₁ c₂⁻¹ := by ring
    _ ≤ (g₁ (g₂ t₁) * g₁ (g₂ t₂)) * g₁ c₂⁻¹ := by gcongr

/-- Superposition closure under outer monotonicity: if $g_1$ and $g_2$ are almost
semi-multiplicative on $(0, \infty)$ and $g_1$ is nondecreasing on $(0, \infty)$, then
$g_1 \circ g_2$ is almost semi-multiplicative. -/
theorem IsAlmostSemiMultiplicative.comp_of_monotoneOn {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAlmostSemiMultiplicative g₁) (hmono : MonotoneOn g₁ (Ioi 0))
    (hg₂ : IsAlmostSemiMultiplicative g₂) : IsAlmostSemiMultiplicative (g₁ ∘ g₂) := by
  obtain ⟨_, h₁⟩ := hg₁; obtain ⟨_, h₂⟩ := hg₂
  exact (h₁.comp_of_monotoneOn hmono h₂).isAlmostSemiMultiplicative

/-- Precomposing an almost semi-multiplicative function with a multiplicative positive function
preserves `Subadditive.IsAlmostSemiMultiplicative` without any monotonicity hypothesis. -/
theorem IsAlmostSemiMultiplicative.comp_isMultiplicativeOnPos {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAlmostSemiMultiplicative g₁) (hg₂ : IsMultiplicativeOnPos g₂) :
    IsAlmostSemiMultiplicative (g₁ ∘ g₂) := by
  obtain ⟨c, h₁⟩ := hg₁
  refine ⟨c, h₁.const_pos, fun _ ht ↦ h₁.pos (hg₂.pos ht), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [hg₂.map_mul ht₁ ht₂]
  exact h₁.mul_map_mul_le (hg₂.pos ht₁) (hg₂.pos ht₂)

/-- The reciprocal map $t \mapsto t^{-1}$ is multiplicative on $(0, \infty)$. -/
theorem isMultiplicativeOnPos_inv : IsMultiplicativeOnPos (fun t : ℝ ↦ t⁻¹) :=
  ⟨fun _ ht ↦ inv_pos.mpr ht, fun _ _ _ _ ↦ mul_inv _ _⟩

/-- The affine profile $t \mapsto 1 + t$ is semi-multiplicative on $(0, \infty)$. -/
theorem isSemiMultiplicativeOnPos_one_add : IsSemiMultiplicativeOnPos (fun t : ℝ ↦ 1 + t) :=
  ⟨fun _ ht ↦ by linarith, fun _ ht₁ _ ht₂ ↦ by dsimp only; nlinarith⟩

/-- Sharpness of outer monotonicity in superposition closure: $g_1(t) = t^{-1}$ is multiplicative
and $g_2(t) = 1 + t$ is strictly increasing and semi-multiplicative on $(0, \infty)$, yet
$(g_1 \circ g_2)(t) = (1 + t)^{-1}$ is not almost semi-multiplicative. -/
theorem not_isAlmostSemiMultiplicative_inv_comp_one_add :
    ¬ IsAlmostSemiMultiplicative ((fun t : ℝ ↦ t⁻¹) ∘ (fun t : ℝ ↦ 1 + t)) := by
  rintro ⟨c, hc_pos, -, hmul⟩
  have h := hmul (2 / c) (div_pos zero_lt_two hc_pos) (c / 2) (div_pos hc_pos zero_lt_two)
  dsimp only [Function.comp_apply] at h
  have hprod : (2 / c) * (c / 2) = 1 := by field_simp [hc_pos.ne']
  rw [hprod] at h
  have hd₁ : 0 < 1 + 2 / c := by positivity
  have hd₂ : 0 < 1 + c / 2 := by positivity
  have h' := mul_le_mul_of_nonneg_right h (mul_pos zero_lt_two (mul_pos hd₁ hd₂)).le
  field_simp [hd₁.ne', hd₂.ne'] at h'
  nlinarith

/-- Witness pair demonstrating that `MonotoneOn g₁ (Set.Ioi 0)` cannot be omitted from
`Subadditive.IsAlmostSemiMultiplicative.comp_of_monotoneOn`, even when $g_1$ is multiplicative and
$g_2$ is strictly increasing and semi-multiplicative on $(0, \infty)$. -/
theorem exists_isAlmostSemiMultiplicative_not_comp :
    ∃ g₁ g₂ : ℝ → ℝ, IsMultiplicativeOnPos g₁ ∧ IsSemiMultiplicativeOnPos g₂ ∧
      StrictMonoOn g₂ (Ioi 0) ∧ ¬ IsAlmostSemiMultiplicative (g₁ ∘ g₂) :=
  ⟨fun t ↦ t⁻¹, fun t ↦ 1 + t, isMultiplicativeOnPos_inv, isSemiMultiplicativeOnPos_one_add,
    fun _ _ _ _ hlt ↦ add_lt_add_right hlt 1, not_isAlmostSemiMultiplicative_inv_comp_one_add⟩

/-- Quotient lower bound: if $g$ is almost semi-multiplicative with constant $c$, then
$c \, g(\tau_1) / g(1 / \tau_2) \le g(\tau_1 \tau_2)$ for all $\tau_1, \tau_2 > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.div_le_map_mul {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    c * g τ₁ / g (1 / τ₂) ≤ g (τ₁ * τ₂) := by
  rw [div_le_iff₀ (hg.pos (one_div_pos.mpr hτ₂))]
  have h := hg.mul_map_mul_le (mul_pos hτ₁ hτ₂) (one_div_pos.mpr hτ₂)
  rwa [mul_assoc, mul_one_div_cancel hτ₂.ne', mul_one] at h

/-- Ratio lower bound: if $g$ is almost semi-multiplicative with constant $c$, then
$c \, g(\tau) / g(\tau / t) \le g(t)$ for all $\tau, t > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.div_map_div_le {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    c * g τ / g (τ / t) ≤ g t := by
  have h := hg.div_le_map_mul hτ (div_pos ht hτ)
  rwa [one_div_div, mul_div_cancel₀ _ hτ.ne'] at h

/-- Quantitative two-sided dilation bounds: for $a > 0$, $(c / g(1 / a)) g(t) \le g(a t)$ and
$g(a t) \le (g(a) / c) g(t)$ for all $t > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.dilation_bounds {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (c / g (1 / a)) * g t ≤ g (a * t) ∧ g (a * t) ≤ (g a / c) * g t := by
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, mul_comm a t]
    exact hg.div_le_map_mul ht ha
  · rw [div_mul_eq_mul_div, le_div_iff₀' hg.const_pos]
    exact hg.mul_map_mul_le ha ht

/-- Two-sided positive dilation bounds: if $g$ is almost semi-multiplicative on $(0, \infty)$ and
$a > 0$, there exist $c_1, c_2 > 0$ such that $c_1 g(t) \le g(a t) \le c_2 g(t)$ for all $t > 0$. -/
theorem IsAlmostSemiMultiplicative.exists_dilation_bounds {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicative g) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t > 0, c₁ * g t ≤ g (a * t) ∧ g (a * t) ≤ c₂ * g t := by
  obtain ⟨c, h⟩ := hg
  exact ⟨c / g (1 / a), div_pos h.const_pos (h.pos (one_div_pos.mpr ha)),
    g a / c, div_pos (h.pos ha) h.const_pos, fun _ ht ↦ h.dilation_bounds ha ht⟩

/-- Quantitative compact ratio bound: if $g$ is almost semi-multiplicative with constant $c$,
$0 < a \le b$, and $g(u) \le M$ for all $u \in [a, b]$, then $M > 0$ and $(c / M) g(\tau) \le g(t)$
whenever $\tau, t > 0$ satisfy $\tau / t \in [a, b]$. -/
theorem IsAlmostSemiMultiplicativeWith.div_mul_le_of_div_mem_Icc {c : ℝ} {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicativeWith c g) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ u ∈ Icc a b, g u ≤ M) :
    0 < c / M ∧ ∀ τ > 0, ∀ t > 0, τ / t ∈ Icc a b → (c / M) * g τ ≤ g t := by
  have hM_pos : 0 < M := (hg.pos ha).trans_le (hM a ⟨le_rfl, hab⟩)
  refine ⟨div_pos hg.const_pos hM_pos, fun τ hτ t ht hmem ↦ ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left (mul_pos hg.const_pos (hg.pos hτ)).le
    (hg.pos (div_pos hτ ht)) (hM (τ / t) hmem)).trans (hg.div_map_div_le hτ ht)

/-- Compact ratio bound: if $g$ is almost semi-multiplicative, $0 < a \le b$, and $g$ is bounded
above by $M$ on $[a, b]$, there exists $c_0 > 0$ such that $c_0 g(\tau) \le g(t)$ for all
$\tau, t > 0$ with $\tau / t \in [a, b]$. -/
theorem IsAlmostSemiMultiplicative.exists_le_of_div_mem_Icc {g : ℝ → ℝ}
    (hg : IsAlmostSemiMultiplicative g) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ u ∈ Icc a b, g u ≤ M) :
    ∃ c₀ > 0, ∀ τ > 0, ∀ t > 0, τ / t ∈ Icc a b → c₀ * g τ ≤ g t := by
  obtain ⟨c, h⟩ := hg
  obtain ⟨hc₀, hle⟩ := h.div_mul_le_of_div_mem_Icc ha hab hM
  exact ⟨c / M, hc₀, hle⟩

end ClosureAndScaling

/-! ### 4. Conjugate scale transform on $(0, \infty)$ and reciprocal scale-product inequality -/

section ConjugateScaleTransform

/-- Conjugate scale transform $\eta(t) := t / \varphi^{-1}(1 / t)$ associated with an inverse
profile $\varphi^{-1} : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def conjScaleTransform (φInv : ℝ → ℝ) (t : ℝ) : ℝ :=
  t / φInv (1 / t)

/-- Definitional equality expanding `Subadditive.conjScaleTransform φInv t`. -/
@[grind =] theorem conjScaleTransform_def (φInv : ℝ → ℝ) (t : ℝ) :
    conjScaleTransform φInv t = t / φInv (1 / t) := rfl

/-- Canonical zero-extended inverse of `Subadditive.conjScaleTransform φInv`: equal to the unique
positive preimage on $(0, \infty)$ and to $0$ on $(-\infty, 0]$. -/
noncomputable def conjScaleInv (φInv : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 < y then Function.invFunOn (conjScaleTransform φInv) (Ioi 0) y else 0

/-- Definitional equality expanding `Subadditive.conjScaleInv φInv y`. -/
theorem conjScaleInv_def (φInv : ℝ → ℝ) (y : ℝ) :
    conjScaleInv φInv y =
      if 0 < y then Function.invFunOn (conjScaleTransform φInv) (Ioi 0) y else 0 := rfl

/-- On $(-\infty, 0]$, `Subadditive.conjScaleInv φInv` vanishes identically. -/
@[simp, grind =] theorem conjScaleInv_of_nonpos (φInv : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    conjScaleInv φInv y = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy)

/-- Any strictly increasing bijection of $(0, \infty)$ onto $(0, \infty)$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_Ioi_of_bijOn_of_strictMonoOn {f : ℝ → ℝ}
    (hbij : BijOn f (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn f (Ioi 0)) :
    ContinuousOn f (Ioi 0) := fun x hx ↦
  (hmono.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hx)
    (by rw [hbij.image_eq]; exact isOpen_Ioi.mem_nhds (hbij.mapsTo hx))).continuousWithinAt

/-- If $\varphi^{-1}$ maps $(0, \infty)$ into $(0, \infty)$, then `conjScaleTransform φInv` is
strictly positive on $(0, \infty)$. -/
theorem conjScaleTransform_pos {φInv : ℝ → ℝ} (hmaps : MapsTo φInv (Ioi 0) (Ioi 0)) {t : ℝ}
    (ht : 0 < t) : 0 < conjScaleTransform φInv t :=
  div_pos ht (hmaps (one_div_pos.mpr ht))

/-- If $\varphi^{-1}$ restricts to a strictly increasing bijection on $(0, \infty)$, then
`conjScaleTransform φInv` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_conjScaleTransform {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    StrictMonoOn (conjScaleTransform φInv) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [conjScaleTransform_def, conjScaleTransform_def]
  have hinv_lt : 1 / t₂ < 1 / t₁ := one_div_lt_one_div_of_lt ht₁ hlt
  have hφ₂ : 0 < φInv (1 / t₂) := hbij.mapsTo (one_div_pos.mpr ht₂)
  have hφ_lt : φInv (1 / t₂) < φInv (1 / t₁) :=
    hmono (one_div_pos.mpr ht₂) (one_div_pos.mpr ht₁) hinv_lt
  exact (div_lt_div_of_pos_left ht₁ hφ₂ hφ_lt).trans (div_lt_div_of_pos_right hlt hφ₂)

/-- If $\varphi^{-1}$ restricts to a strictly increasing bijection on $(0, \infty)$, then
`conjScaleTransform φInv` is continuous on $(0, \infty)$. -/
theorem continuousOn_conjScaleTransform {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    ContinuousOn (conjScaleTransform φInv) (Ioi 0) := by
  have hcont_φ : ContinuousOn φInv (Ioi 0) := continuousOn_Ioi_of_bijOn_of_strictMonoOn hbij hmono
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ 1 / t) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ ht ↦ ne_of_gt ht
  exact continuousOn_id.div (hcont_φ.comp hcont_inv fun _ ht ↦ one_div_pos.mpr ht)
    fun _ ht ↦ (hbij.mapsTo (one_div_pos.mpr ht)).ne'

/-- If $\varphi^{-1}$ restricts to a strictly increasing bijection on $(0, \infty)$, then
`conjScaleTransform φInv` restricts to a bijection of $(0, \infty)$ onto $(0, \infty)$. -/
theorem bijOn_conjScaleTransform {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    BijOn (conjScaleTransform φInv) (Ioi 0) (Ioi 0) := by
  refine ⟨fun _ ht ↦ conjScaleTransform_pos hbij.mapsTo ht,
    (strictMonoOn_conjScaleTransform hbij hmono).injOn, fun y hy ↦ ?_⟩
  obtain ⟨u₁, hu₁_pos, hu₁_eq⟩ := hbij.surjOn (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
  have hu₁_inv : 0 < 1 / u₁ := one_div_pos.mpr hu₁_pos
  set a : ℝ := min (1 / u₁) y
  set b : ℝ := max (1 / u₁) y
  have ha_pos : 0 < a := lt_min hu₁_inv hy
  have hb_pos : 0 < b := lt_max_of_lt_left hu₁_inv
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hη_a : conjScaleTransform φInv a ≤ y := by
    have hu_le : u₁ ≤ 1 / a := by
      simpa only [one_div_one_div] using one_div_le_one_div_of_le ha_pos (min_le_left _ _)
    have h1_le : 1 ≤ φInv (1 / a) :=
      hu₁_eq.symm.trans_le (hmono.monotoneOn hu₁_pos (one_div_pos.mpr ha_pos) hu_le)
    calc conjScaleTransform φInv a = a / φInv (1 / a) := rfl
      _ ≤ a / 1 := div_le_div_of_nonneg_left ha_pos.le zero_lt_one h1_le
      _ ≤ y := by simpa only [div_one] using min_le_right (1 / u₁) y
  have hη_b : y ≤ conjScaleTransform φInv b := by
    have hu_ge : 1 / b ≤ u₁ := by
      simpa only [one_div_one_div] using one_div_le_one_div_of_le hu₁_inv (le_max_left _ _)
    have hle_1 : φInv (1 / b) ≤ 1 :=
      (hmono.monotoneOn (one_div_pos.mpr hb_pos) hu₁_pos hu_ge).trans_eq hu₁_eq
    calc y ≤ b / 1 := by simpa only [div_one] using le_max_right (1 / u₁) y
      _ ≤ b / φInv (1 / b) :=
          div_le_div_of_nonneg_left hb_pos.le (hbij.mapsTo (one_div_pos.mpr hb_pos)) hle_1
      _ = conjScaleTransform φInv b := rfl
  have hcont_Icc : ContinuousOn (conjScaleTransform φInv) (Icc a b) :=
    (continuousOn_conjScaleTransform hbij hmono).mono fun _ hx ↦ ha_pos.trans_le hx.1
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hab hcont_Icc ⟨hη_a, hη_b⟩
  exact ⟨t, ha_pos.trans_le ht_Icc.1, ht_eq⟩

/-- For $y > 0$, `conjScaleInv φInv y` is strictly positive. -/
theorem conjScaleInv_pos {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    0 < conjScaleInv φInv y := by
  rw [conjScaleInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  exact (bijOn_conjScaleTransform hbij hmono).surjOn.mapsTo_invFunOn hy

/-- Right-inverse law on $(0, \infty)$: $\eta(\eta^{-1}(y)) = y$ for $y > 0$. -/
@[simp] theorem conjScaleTransform_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    conjScaleTransform φInv (conjScaleInv φInv y) = y := by
  rw [conjScaleInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  exact (bijOn_conjScaleTransform hbij hmono).surjOn.rightInvOn_invFunOn hy

/-- Left-inverse law on $(0, \infty)$: $\eta^{-1}(\eta(t)) = t$ for $t > 0$. -/
@[simp] theorem conjScaleInv_conjScaleTransform {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    conjScaleInv φInv (conjScaleTransform φInv t) = t := by
  have hη_pos : 0 < conjScaleTransform φInv t := conjScaleTransform_pos hbij.mapsTo ht
  rw [conjScaleInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hη_pos h]
  exact (bijOn_conjScaleTransform hbij hmono).injOn.leftInvOn_invFunOn ht

/-- `conjScaleInv φInv` and `conjScaleTransform φInv` are mutual inverses on $(0, \infty)$. -/
theorem invOn_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    InvOn (conjScaleInv φInv) (conjScaleTransform φInv) (Ioi 0) (Ioi 0) :=
  ⟨fun _ ht ↦ conjScaleInv_conjScaleTransform hbij hmono ht,
    fun _ hy ↦ conjScaleTransform_conjScaleInv hbij hmono hy⟩

/-- `conjScaleInv φInv` restricts to a bijection of $(0, \infty)$ onto $(0, \infty)$. -/
theorem bijOn_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    BijOn (conjScaleInv φInv) (Ioi 0) (Ioi 0) :=
  (invOn_conjScaleInv hbij hmono).symm.bijOn (fun _ hy ↦ conjScaleInv_pos hbij hmono hy)
    (bijOn_conjScaleTransform hbij hmono).mapsTo

/-- `conjScaleInv φInv` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    StrictMonoOn (conjScaleInv φInv) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hx₁ : 0 < conjScaleInv φInv y₁ := conjScaleInv_pos hbij hmono hy₁
  have hx₂ : 0 < conjScaleInv φInv y₂ := conjScaleInv_pos hbij hmono hy₂
  have hη_le := (strictMonoOn_conjScaleTransform hbij hmono).monotoneOn hx₂ hx₁ hle
  rw [conjScaleTransform_conjScaleInv hbij hmono hy₂,
    conjScaleTransform_conjScaleInv hbij hmono hy₁] at hη_le
  linarith

/-- `conjScaleInv φInv` is continuous on $(0, \infty)$. -/
theorem continuousOn_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0)) :
    ContinuousOn (conjScaleInv φInv) (Ioi 0) :=
  continuousOn_Ioi_of_bijOn_of_strictMonoOn (bijOn_conjScaleInv hbij hmono)
    (strictMonoOn_conjScaleInv hbij hmono)

/-- Almost super-multiplicativity of `conjScaleTransform`: if $\varphi^{-1}$ is almost
semi-multiplicative with constant $c$, then $c \, \eta(t_1) \eta(t_2) \le \eta(t_1 t_2)$ for all
$t_1, t_2 > 0$. -/
theorem mul_conjScaleTransform_le {c : ℝ} {φInv : ℝ → ℝ}
    (hφ : IsAlmostSemiMultiplicativeWith c φInv) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    c * (conjScaleTransform φInv t₁ * conjScaleTransform φInv t₂) ≤
      conjScaleTransform φInv (t₁ * t₂) := by
  rw [conjScaleTransform_def, conjScaleTransform_def, conjScaleTransform_def]
  have hφ₁₂ : 0 < φInv (1 / (t₁ * t₂)) := hφ.pos (one_div_pos.mpr (mul_pos ht₁ ht₂))
  have hmul : c * φInv (1 / (t₁ * t₂)) ≤ φInv (1 / t₁) * φInv (1 / t₂) := by
    simpa only [one_div_mul_one_div] using
      hφ.mul_map_mul_le (one_div_pos.mpr ht₁) (one_div_pos.mpr ht₂)
  calc c * (t₁ / φInv (1 / t₁) * (t₂ / φInv (1 / t₂)))
      = (c * (t₁ * t₂)) / (φInv (1 / t₁) * φInv (1 / t₂)) := by ring
    _ ≤ (c * (t₁ * t₂)) / (c * φInv (1 / (t₁ * t₂))) :=
        div_le_div_of_nonneg_left (mul_pos hφ.const_pos (mul_pos ht₁ ht₂)).le
          (mul_pos hφ.const_pos hφ₁₂) hmul
    _ = (t₁ * t₂) / φInv (1 / (t₁ * t₂)) :=
        mul_div_mul_left (t₁ * t₂) (φInv (1 / (t₁ * t₂))) hφ.const_pos.ne'

/-- Quantitative almost semi-multiplicativity of `conjScaleInv φInv`: when $\varphi^{-1}$ restricts
to a strictly increasing bijection on $(0, \infty)$ and is almost semi-multiplicative with constant
$c$, `conjScaleInv φInv` is almost semi-multiplicative with constant $1 / \eta^{-1}(c^{-2})$. -/
theorem isAlmostSemiMultiplicativeWith_conjScaleInv {c : ℝ} {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0))
    (hφ : IsAlmostSemiMultiplicativeWith c φInv) :
    IsAlmostSemiMultiplicativeWith (conjScaleInv φInv (c⁻¹ * c⁻¹))⁻¹ (conjScaleInv φInv) := by
  have hc : 0 < c := hφ.const_pos
  have hc2 : 0 < c⁻¹ * c⁻¹ := mul_pos (inv_pos.mpr hc) (inv_pos.mpr hc)
  have hM : 0 < conjScaleInv φInv (c⁻¹ * c⁻¹) := conjScaleInv_pos hbij hmono hc2
  have hkey : ∀ y₁ > 0, ∀ y₂ > 0,
      conjScaleInv φInv (c * (y₁ * y₂)) ≤ conjScaleInv φInv y₁ * conjScaleInv φInv y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hx₁ : 0 < conjScaleInv φInv y₁ := conjScaleInv_pos hbij hmono hy₁
    have hx₂ : 0 < conjScaleInv φInv y₂ := conjScaleInv_pos hbij hmono hy₂
    have hη_le : c * (y₁ * y₂) ≤
        conjScaleTransform φInv (conjScaleInv φInv y₁ * conjScaleInv φInv y₂) := by
      simpa only [conjScaleTransform_conjScaleInv hbij hmono hy₁,
        conjScaleTransform_conjScaleInv hbij hmono hy₂] using mul_conjScaleTransform_le hφ hx₁ hx₂
    have hmono_inv := (strictMonoOn_conjScaleInv hbij hmono).monotoneOn
      (mul_pos hc (mul_pos hy₁ hy₂))
      (conjScaleTransform_pos hbij.mapsTo (mul_pos hx₁ hx₂)) hη_le
    rwa [conjScaleInv_conjScaleTransform hbij hmono (mul_pos hx₁ hx₂)] at hmono_inv
  refine ⟨inv_pos.mpr hM, fun _ hy ↦ conjScaleInv_pos hbij hmono hy, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rw [inv_mul_le_iff₀' hM]
  have h1 : conjScaleInv φInv (c⁻¹ * u₁) ≤
      conjScaleInv φInv (c⁻¹ * c⁻¹) * conjScaleInv φInv u₁ := by
    have heq : c * ((c⁻¹ * c⁻¹) * u₁) = c⁻¹ * u₁ := by field_simp [hc.ne']
    simpa only [heq] using hkey (c⁻¹ * c⁻¹) hc2 u₁ hu₁
  have h2 : conjScaleInv φInv (u₁ * u₂) ≤
      conjScaleInv φInv (c⁻¹ * u₁) * conjScaleInv φInv u₂ := by
    have heq : c * ((c⁻¹ * u₁) * u₂) = u₁ * u₂ := by field_simp [hc.ne']
    simpa only [heq] using hkey (c⁻¹ * u₁) (mul_pos (inv_pos.mpr hc) hu₁) u₂ hu₂
  calc conjScaleInv φInv (u₁ * u₂)
      ≤ conjScaleInv φInv (c⁻¹ * u₁) * conjScaleInv φInv u₂ := h2
    _ ≤ (conjScaleInv φInv (c⁻¹ * c⁻¹) * conjScaleInv φInv u₁) * conjScaleInv φInv u₂ :=
        mul_le_mul_of_nonneg_right h1 (conjScaleInv_pos hbij hmono hu₂).le
    _ = conjScaleInv φInv u₁ * conjScaleInv φInv u₂ * conjScaleInv φInv (c⁻¹ * c⁻¹) := by ring

/-- When $\varphi^{-1}$ restricts to a strictly increasing bijection on $(0, \infty)$ and is almost
semi-multiplicative, `conjScaleInv φInv` is itself almost semi-multiplicative on $(0, \infty)$. -/
theorem isAlmostSemiMultiplicative_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0))
    (hφ : IsAlmostSemiMultiplicative φInv) :
    IsAlmostSemiMultiplicative (conjScaleInv φInv) := by
  obtain ⟨_, h⟩ := hφ
  exact (isAlmostSemiMultiplicativeWith_conjScaleInv hbij hmono h).isAlmostSemiMultiplicative

/-- Two-sided positive dilation bounds for `conjScaleTransform φInv` on $(0, \infty)$ when
$\varphi^{-1}$ is almost semi-multiplicative. -/
theorem exists_dilation_bounds_conjScaleTransform {φInv : ℝ → ℝ}
    (hφ : IsAlmostSemiMultiplicative φInv) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t > 0,
      c₁ * conjScaleTransform φInv t ≤ conjScaleTransform φInv (a * t) ∧
        conjScaleTransform φInv (a * t) ≤ c₂ * conjScaleTransform φInv t := by
  obtain ⟨d₁, hd₁, d₂, hd₂, hd⟩ := hφ.exists_dilation_bounds (one_div_pos.mpr ha)
  refine ⟨a / d₂, div_pos ha hd₂, a / d₁, div_pos ha hd₁, fun t ht ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hd (1 / t) (one_div_pos.mpr ht)
  rw [one_div_mul_one_div] at hlow hhigh
  have hφ_t : 0 < φInv (1 / t) := hφ.pos (one_div_pos.mpr ht)
  have hφ_at : 0 < φInv (1 / (a * t)) := hφ.pos (one_div_pos.mpr (mul_pos ha ht))
  rw [conjScaleTransform_def, conjScaleTransform_def]
  exact ⟨(by ring : (a / d₂) * (t / φInv (1 / t)) = (a * t) / (d₂ * φInv (1 / t))).trans_le
      (div_le_div_of_nonneg_left (mul_pos ha ht).le hφ_at hhigh),
    (div_le_div_of_nonneg_left (mul_pos ha ht).le (mul_pos hd₁ hφ_t) hlow).trans_eq (by ring)⟩

/-- Two-sided positive dilation bounds for `conjScaleInv φInv` on $(0, \infty)$ when $\varphi^{-1}$
restricts to a strictly increasing bijection on $(0, \infty)$ and is almost semi-multiplicative. -/
theorem exists_dilation_bounds_conjScaleInv {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0))
    (hφ : IsAlmostSemiMultiplicative φInv) {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t > 0,
      c₁ * conjScaleInv φInv t ≤ conjScaleInv φInv (a * t) ∧
        conjScaleInv φInv (a * t) ≤ c₂ * conjScaleInv φInv t :=
  (isAlmostSemiMultiplicative_conjScaleInv hbij hmono hφ).exists_dilation_bounds ha

/-- Quantitative reciprocal scale-product inequality: if $\varphi^{-1}$ restricts to a strictly
increasing bijection on $(0, \infty)$ and is almost semi-multiplicative with constant $c$, then
$c \, \eta(a / \eta^{-1}(1 / b)) \le \eta(a) b$ for all $a, b > 0$. -/
theorem IsAlmostSemiMultiplicativeWith.mul_conjScaleTransform_div_conjScaleInv_le
    {c : ℝ} {φInv : ℝ → ℝ} (hbij : BijOn φInv (Ioi 0) (Ioi 0))
    (hmono : StrictMonoOn φInv (Ioi 0)) (hφ : IsAlmostSemiMultiplicativeWith c φInv)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    c * conjScaleTransform φInv (a / conjScaleInv φInv (1 / b)) ≤
      conjScaleTransform φInv a * b := by
  set s : ℝ := conjScaleInv φInv (1 / b)
  have hs : 0 < s := conjScaleInv_pos hbij hmono (one_div_pos.mpr hb)
  have hη_s : conjScaleTransform φInv s = 1 / b :=
    conjScaleTransform_conjScaleInv hbij hmono (one_div_pos.mpr hb)
  rw [conjScaleTransform_def] at hη_s
  have hφ_s : 0 < φInv (1 / s) := hφ.pos (one_div_pos.mpr hs)
  have hsb : b = φInv (1 / s) / s := by
    refine eq_div_of_mul_eq hs.ne' ?_
    field_simp [hφ_s.ne', hb.ne'] at hη_s
    linarith
  have hφ_a : 0 < φInv (1 / a) := hφ.pos (one_div_pos.mpr ha)
  have hφ_sa : 0 < φInv (s / a) := hφ.pos (div_pos hs ha)
  have hprod : (1 / s) * (s / a) = 1 / a := by field_simp [hs.ne', ha.ne']
  have hkey : c * φInv (1 / a) ≤ φInv (1 / s) * φInv (s / a) := by
    simpa only [hprod] using hφ.mul_map_mul_le (one_div_pos.mpr hs) (div_pos hs ha)
  rw [conjScaleTransform_def, conjScaleTransform_def, one_div_div, hsb]
  calc c * ((a / s) / φInv (s / a))
      = (a / s) * (c * φInv (1 / a)) / (φInv (1 / a) * φInv (s / a)) := by
        field_simp [hφ_a.ne', hφ_sa.ne']
    _ ≤ (a / s) * (φInv (1 / s) * φInv (s / a)) / (φInv (1 / a) * φInv (s / a)) := by gcongr
    _ = a / φInv (1 / a) * (φInv (1 / s) / s) := by field_simp [hφ_a.ne', hφ_sa.ne', hs.ne']

/-- Reciprocal scale-product inequality: if $\varphi^{-1}$ restricts to a strictly increasing
bijection on $(0, \infty)$ and is almost semi-multiplicative, there exists $C > 0$ such that
$C \, \eta(a / \eta^{-1}(1 / b)) \le \eta(a) b$ for all $a, b > 0$. -/
theorem exists_mul_conjScaleTransform_div_conjScaleInv_le {φInv : ℝ → ℝ}
    (hbij : BijOn φInv (Ioi 0) (Ioi 0)) (hmono : StrictMonoOn φInv (Ioi 0))
    (hφ : IsAlmostSemiMultiplicative φInv) :
    ∃ C > 0, ∀ a > 0, ∀ b > 0,
      C * conjScaleTransform φInv (a / conjScaleInv φInv (1 / b)) ≤
        conjScaleTransform φInv a * b := by
  obtain ⟨c, h⟩ := hφ
  exact ⟨c, h.const_pos, fun _ ha _ hb ↦
    h.mul_conjScaleTransform_div_conjScaleInv_le hbij hmono ha hb⟩

end ConjugateScaleTransform

/-! ### 5. Canonical positive examples and negative separation witnesses -/

section ExamplesAndWitnesses

/-- Every real power function $t \mapsto t^r$ ($r \in \mathbb{R}$) is positive and multiplicative on
$(0, \infty)$. -/
theorem isMultiplicativeOnPos_rpow (r : ℝ) : IsMultiplicativeOnPos (fun t : ℝ ↦ t ^ r) :=
  ⟨fun _ ht ↦ Real.rpow_pos_of_pos ht r, fun _ ht₁ _ ht₂ ↦ Real.mul_rpow ht₁.le ht₂.le⟩

/-- Every real power function $t \mapsto t^r$ ($r \in \mathbb{R}$) is semi-multiplicative on
$(0, \infty)$. -/
theorem isSemiMultiplicativeOnPos_rpow (r : ℝ) : IsSemiMultiplicativeOnPos (fun t : ℝ ↦ t ^ r) :=
  (isMultiplicativeOnPos_rpow r).isSemiMultiplicativeOnPos

/-- Every real power function $t \mapsto t^r$ ($r \in \mathbb{R}$) is almost semi-multiplicative on
$(0, \infty)$. -/
theorem isAlmostSemiMultiplicative_rpow (r : ℝ) :
    IsAlmostSemiMultiplicative (fun t : ℝ ↦ t ^ r) :=
  (isMultiplicativeOnPos_rpow r).isAlmostSemiMultiplicative

/-- For $r > 0$, $t \mapsto t^r$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_Ioi_rpow {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun t : ℝ ↦ t ^ r) (Ioi 0) :=
  fun _ ht₁ _ _ hlt ↦ Real.rpow_lt_rpow ht₁.le hlt hr

/-- For $r > 0$, $t \mapsto t^r$ restricts to a bijection of $(0, \infty)$ onto $(0, \infty)$,
providing a canonical family of profiles jointly inhabiting all hypotheses of the conjugate scale
transform theory. -/
theorem bijOn_Ioi_rpow {r : ℝ} (hr : 0 < r) :
    BijOn (fun t : ℝ ↦ t ^ r) (Ioi 0) (Ioi 0) :=
  ⟨fun _ ht ↦ Real.rpow_pos_of_pos ht r, (strictMonoOn_Ioi_rpow hr).injOn, fun y hy ↦
    ⟨y ^ r⁻¹, Real.rpow_pos_of_pos hy r⁻¹, by
      dsimp only; rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]⟩⟩

/-- The shifted logarithmic profile $t \mapsto \log(2 + t)$ is almost semi-multiplicative on
$(0, \infty)$ with explicit constant $\frac{1}{2}\log 2$. -/
theorem isAlmostSemiMultiplicativeWith_log_two_add :
    IsAlmostSemiMultiplicativeWith (Real.log 2 / 2) (fun t : ℝ ↦ Real.log (2 + t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨half_pos hlog2, fun _ ht ↦ Real.log_pos (by linarith), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only
  have h1 : 0 < 2 + t₁ := by linarith
  have h2 : 0 < 2 + t₂ := by linarith
  have hlog_add : Real.log (2 + t₁ * t₂) ≤ Real.log (2 + t₁) + Real.log (2 + t₂) := by
    rw [← Real.log_mul h1.ne' h2.ne']
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have hx : Real.log 2 ≤ Real.log (2 + t₁) := Real.log_le_log zero_lt_two (by linarith)
  have hy : Real.log 2 ≤ Real.log (2 + t₂) := Real.log_le_log zero_lt_two (by linarith)
  nlinarith

/-- Logarithmic-power functions $t \mapsto t^r (\log(2 + t))^\nu$ ($r \in \mathbb{R}$, $\nu \ge 0$)
are almost semi-multiplicative on $(0, \infty)$. -/
theorem isAlmostSemiMultiplicative_rpow_mul_log_rpow (r : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    IsAlmostSemiMultiplicative (fun t : ℝ ↦ t ^ r * Real.log (2 + t) ^ ν) := by
  have hpow_mono : MonotoneOn (fun u : ℝ ↦ u ^ ν) (Ioi 0) :=
    fun _ hu₁ _ _ hle ↦ Real.rpow_le_rpow hu₁.le hle hν
  have hlog_pow : IsAlmostSemiMultiplicative (fun t : ℝ ↦ Real.log (2 + t) ^ ν) :=
    (isAlmostSemiMultiplicative_rpow ν).comp_of_monotoneOn hpow_mono
      isAlmostSemiMultiplicativeWith_log_two_add.isAlmostSemiMultiplicative
  exact (isAlmostSemiMultiplicative_rpow r).mul hlog_pow

/-- For $r \ge 0$ and $\nu \ge 0$, $t \mapsto t^r (\log(2 + t))^\nu$ is nondecreasing on
$(0, \infty)$. -/
theorem monotoneOn_Ioi_rpow_mul_log_rpow {r ν : ℝ} (hr : 0 ≤ r) (hν : 0 ≤ ν) :
    MonotoneOn (fun t : ℝ ↦ t ^ r * Real.log (2 + t) ^ ν) (Ioi 0) := by
  intro t₁ ht₁ t₂ _ hle
  have hlog₁ : 0 < Real.log (2 + t₁) := Real.log_pos (by linarith [ht₁.out])
  exact mul_le_mul (Real.rpow_le_rpow ht₁.out.le hle hr)
    (Real.rpow_le_rpow hlog₁.le (Real.log_le_log (by linarith [ht₁.out]) (by linarith)) hν)
    (Real.rpow_nonneg hlog₁.le ν) (Real.rpow_nonneg (ht₁.out.le.trans hle) r)

/-- Strict separation between multiplicative and semi-multiplicative functions: $t \mapsto 1 + t$ is
semi-multiplicative on $(0, \infty)$ but not multiplicative. -/
theorem not_isMultiplicativeOnPos_one_add : ¬ IsMultiplicativeOnPos (fun t : ℝ ↦ 1 + t) := by
  intro h; have h1 := h.map_one; norm_num at h1

/-- The rescaled linear profile $t \mapsto t / 2$ is almost semi-multiplicative with constant
$1 / 2$. -/
theorem isAlmostSemiMultiplicativeWith_half_mul :
    IsAlmostSemiMultiplicativeWith (1 / 2) (fun t : ℝ ↦ t / 2) :=
  ⟨by norm_num, fun _ ht ↦ half_pos ht, fun _ _ _ _ ↦ by dsimp only; linarith⟩

/-- Strict separation between semi-multiplicative and almost semi-multiplicative functions:
$t \mapsto t / 2$ is almost semi-multiplicative on $(0, \infty)$ but not semi-multiplicative. -/
theorem not_isSemiMultiplicativeOnPos_half_mul :
    ¬ IsSemiMultiplicativeOnPos (fun t : ℝ ↦ t / 2) := by
  intro h; have h1 := h.one_le_map_one; norm_num at h1

/-- The exponential function $\exp$ is not almost semi-multiplicative on $(0, \infty)$. -/
theorem not_isAlmostSemiMultiplicative_exp : ¬ IsAlmostSemiMultiplicative Real.exp := by
  rintro ⟨c, hc_pos, -, hmul⟩
  set s : ℝ := Real.exp 2 / c + 1
  have h := hmul 2 zero_lt_two s (by positivity)
  rw [two_mul, Real.exp_add] at h
  have hcs : c * Real.exp s ≤ Real.exp 2 := by nlinarith [Real.exp_pos s]
  have hslt : Real.exp 2 / c + 2 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hmul' := mul_le_mul_of_nonneg_left hslt hc_pos.le
  have hcancel : c * (Real.exp 2 / c + 2) = Real.exp 2 + 2 * c := by field_simp [hc_pos.ne']
  linarith

/-- The exponential function $\exp$ is not semi-multiplicative on $(0, \infty)$. -/
theorem not_isSemiMultiplicativeOnPos_exp : ¬ IsSemiMultiplicativeOnPos Real.exp :=
  fun h ↦ not_isAlmostSemiMultiplicative_exp h.isAlmostSemiMultiplicative

/-- The exponential function $\exp$ is not multiplicative on $(0, \infty)$. -/
theorem not_isMultiplicativeOnPos_exp : ¬ IsMultiplicativeOnPos Real.exp :=
  fun h ↦ not_isSemiMultiplicativeOnPos_exp h.isSemiMultiplicativeOnPos

/-- The exponential function $\exp$ is not almost semi-additive on $\mathbb{R}$. -/
theorem not_isAlmostSemiAdditive_exp : ¬ IsAlmostSemiAdditive Real.exp := by
  rintro ⟨C, hC_pos, hadd⟩
  have hden : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  set s : ℝ := (Real.exp 1 + C) / (Real.exp 1 - 1) + 1
  have h := hadd 1 s
  rw [Real.exp_add] at h
  have hupper : (Real.exp 1 - 1) * Real.exp s ≤ Real.exp 1 + C := by linarith
  have hslt : (Real.exp 1 + C) / (Real.exp 1 - 1) + 2 ≤ Real.exp s := by
    linarith [Real.add_one_le_exp s]
  have hmul' := mul_le_mul_of_nonneg_left hslt hden.le
  have hcancel :
      (Real.exp 1 - 1) * ((Real.exp 1 + C) / (Real.exp 1 - 1) + 2) =
        Real.exp 1 + C + 2 * (Real.exp 1 - 1) := by
    field_simp [hden.ne']
  linarith

end ExamplesAndWitnesses

end Subadditive

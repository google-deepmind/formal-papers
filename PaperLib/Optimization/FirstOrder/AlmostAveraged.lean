module

public import PaperLib.Geometry.Euclidean.LocalReach

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pointwise Almost Averaged Set-Valued Operators and Subregular Linear Convergence

Set-valued fixed-point iteration theory for pointwise almost averaged operators and metrically
subregular residuals in normed and real inner product spaces (`Optimization` namespace), following
Luke, Nguyen, and Tam (*Math. Oper. Res.* 43(4):1143--1176, 2018), Hesse and Luke (*SIAM J. Optim.*
23(4):2397--2419, 2013), Cegielski (*Iterative Methods for Fixed Point Problems in Hilbert Spaces*,
Springer, 2012), and Dontchev and Rockafellar (*Implicit Functions and Solution Mappings*, 2nd ed.,
Springer, 2014).

## Main declarations

- `Optimization.setValuedFix`, `Optimization.setValuedComp`, `Optimization.setValuedImage`,
  `Optimization.setValuedResidual`, `Optimization.IsLinearlyConvergentTo`: fixed-point locus,
  relational composition, set image, residual mapping $\mathrm{Id} - T$, and R-linear convergence.
- `Optimization.IsPointwiseAlmostAveragedAt`, `Optimization.IsAlmostAveragedOn`,
  `Optimization.IsSetValuedAveragedOn`: pointwise and setwise $(\varepsilon, \alpha)$-almost
  averaged set-valued operators, monotonicity laws, and single-valuedness at reference points.
- `Optimization.isSetValuedAveragedOn_metricProjSet_of_isClosed_convex`,
  `Optimization.exists_ball_isAlmostAveragedOn_metricProjSet_of_isLocallyProxRegularAt`: global
  convex and local prox-regular metric projection almost averagedness.
- `Optimization.IsPointwiseAlmostAveragedAt.comp`, `Optimization.IsAlmostAveragedOn.comp`,
  `Optimization.IsAlmostAveragedOn.comp_one_half`: composition closure with exact violation
  $\varepsilon_1 + \varepsilon_2 + \varepsilon_1 \varepsilon_2$ and averaging constant
  $2\max(\alpha_1, \alpha_2) / (1 + \max(\alpha_1, \alpha_2))$.
- `Optimization.IsMetricallySubregularOn`, `Optimization.IsMetricallySubregularAt`,
  `Optimization.linear_convergence_of_pointwiseAlmostAveraged_subregular`,
  `Optimization.linear_convergence_of_forall_fix_pointwiseAlmostAveraged`,
  `Optimization.exists_ball_linear_convergence_of_almostAveraged_subregular`: constrained metric
  subregularity and quantitative R-linear fixed-point convergence.
- `Optimization.planarHorizontalAxis`,
  `Optimization.isSetValuedAveragedOn_metricProjSet_planarHorizontalAxis`,
  `Optimization.exists_linear_convergence_planarHorizontalAxis`,
  `Optimization.not_isSetValuedAveragedOn_planarDoubleMap`: planar Euclidean benchmarks.

## References

* Nguyen Hieu Thao, Oleg Soloviev, Russell Luke, Michel Verhaegen, *Projection methods for high
  numerical aperture phase retrieval*, arXiv:2107.10062 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Set-valued operator primitives and R-linear convergence -/

section Primitives

/-- Fixed-point set $\mathrm{Fix}(T) = \{x \mid x \in T(x)\}$ of a set-valued operator $T$. -/
def setValuedFix {X : Type*} (T : X → Set X) : Set X := {x | x ∈ T x}

lemma setValuedFix_def {X : Type*} (T : X → Set X) : setValuedFix T = {x | x ∈ T x} := by rfl

@[simp, grind =] lemma mem_setValuedFix_iff {X : Type*} {T : X → Set X} {x : X} :
    x ∈ setValuedFix T ↔ x ∈ T x := by rfl

/-- Relational composition $(T_1 \circ T_2)(x) = \{z \mid \exists y \in T_2(x),\; z \in T_1(y)\}$
of set-valued maps. -/
def setValuedComp {X Y Z : Type*} (T₁ : Y → Set Z) (T₂ : X → Set Y) (x : X) : Set Z :=
  {z | ∃ y ∈ T₂ x, z ∈ T₁ y}

lemma setValuedComp_def {X Y Z : Type*} (T₁ : Y → Set Z) (T₂ : X → Set Y) (x : X) :
    setValuedComp T₁ T₂ x = {z | ∃ y ∈ T₂ x, z ∈ T₁ y} := by rfl

@[simp, grind =] lemma mem_setValuedComp_iff {X Y Z : Type*} {T₁ : Y → Set Z} {T₂ : X → Set Y}
    {x : X} {z : Z} : z ∈ setValuedComp T₁ T₂ x ↔ ∃ y ∈ T₂ x, z ∈ T₁ y := by rfl

/-- Image $T(S) = \bigcup_{x \in S} T(x)$ of a subset $S$ under a set-valued map $T$. -/
def setValuedImage {X Y : Type*} (T : X → Set Y) (S : Set X) : Set Y := ⋃ x ∈ S, T x

lemma setValuedImage_def {X Y : Type*} (T : X → Set Y) (S : Set X) :
    setValuedImage T S = ⋃ x ∈ S, T x := by rfl

@[simp, grind =] lemma mem_setValuedImage_iff {X Y : Type*} {T : X → Set Y} {S : Set X} {y : Y} :
    y ∈ setValuedImage T S ↔ ∃ x ∈ S, y ∈ T x := by simp [setValuedImage_def]

/-- Set-valued residual $(\mathrm{Id} - T)(x) = \{v \mid \exists y \in T(x),\; v = x - y\}$. -/
def setValuedResidual {G : Type*} [Sub G] (T : G → Set G) (x : G) : Set G :=
  {v | ∃ y ∈ T x, v = x - y}

lemma setValuedResidual_def {G : Type*} [Sub G] (T : G → Set G) (x : G) :
    setValuedResidual T x = {v | ∃ y ∈ T x, v = x - y} := by rfl

@[simp, grind =] lemma mem_setValuedResidual_iff {G : Type*} [Sub G] {T : G → Set G} {x v : G} :
    v ∈ setValuedResidual T x ↔ ∃ y ∈ T x, v = x - y := by rfl

/-- Zero belongs to the residual $(\mathrm{Id} - T)(x)$ if and only if $x \in \mathrm{Fix}(T)$. -/
@[grind =] lemma zero_mem_setValuedResidual_iff {G : Type*} [AddGroup G] {T : G → Set G} {x : G} :
    0 ∈ setValuedResidual T x ↔ x ∈ setValuedFix T := by
  rw [mem_setValuedResidual_iff, mem_setValuedFix_iff]
  refine ⟨fun ⟨y, hy, h0⟩ ↦ ?_, fun hx ↦ ⟨x, hx, (sub_self x).symm⟩⟩
  have hxy : y = x := (sub_eq_zero.mp h0.symm).symm
  subst hxy; exact hy

/-- The zero preimage $\{x \mid 0 \in (\mathrm{Id} - T)(x)\}$ equals $\mathrm{Fix}(T)$. -/
lemma setOf_zero_mem_setValuedResidual {G : Type*} [AddGroup G] (T : G → Set G) :
    {x | 0 ∈ setValuedResidual T x} = setValuedFix T := by
  ext x; exact zero_mem_setValuedResidual_iff

/-- R-linear convergence of $u \colon \mathbb{N} \to X$ to $\bar{x}$ with rate $c$. -/
def IsLinearlyConvergentTo {X : Type*} [SeminormedAddCommGroup X] (u : ℕ → X) (xBar : X)
    (c : ℝ) : Prop :=
  ∃ γ > 0, ∀ k : ℕ, ‖u k - xBar‖ ≤ γ * c ^ k

lemma isLinearlyConvergentTo_def {X : Type*} [SeminormedAddCommGroup X] (u : ℕ → X) (xBar : X)
    (c : ℝ) :
    IsLinearlyConvergentTo u xBar c = (∃ γ > 0, ∀ k : ℕ, ‖u k - xBar‖ ≤ γ * c ^ k) := by rfl

@[simp, grind =] lemma isLinearlyConvergentTo_iff {X : Type*} [SeminormedAddCommGroup X]
    {u : ℕ → X} {xBar : X} {c : ℝ} :
    IsLinearlyConvergentTo u xBar c ↔ ∃ γ > 0, ∀ k : ℕ, ‖u k - xBar‖ ≤ γ * c ^ k := by rfl

/-- Monotonicity of `IsLinearlyConvergentTo` in the nonnegative rate parameter. -/
theorem IsLinearlyConvergentTo.mono_rate {X : Type*} [SeminormedAddCommGroup X] {u : ℕ → X}
    {xBar : X} {c₁ c₂ : ℝ} (h : IsLinearlyConvergentTo u xBar c₁) (hc₁ : 0 ≤ c₁)
    (hle : c₁ ≤ c₂) : IsLinearlyConvergentTo u xBar c₂ := by
  obtain ⟨γ, hγ, hbound⟩ := h
  exact ⟨γ, hγ, fun k ↦ (hbound k).trans (by gcongr)⟩

/-- An R-linearly convergent sequence with rate $c \in [0, 1)$ converges to $\bar{x}$. -/
theorem IsLinearlyConvergentTo.tendsto {X : Type*} [SeminormedAddCommGroup X] {u : ℕ → X}
    {xBar : X} {c : ℝ} (h : IsLinearlyConvergentTo u xBar c) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    Tendsto u atTop (𝓝 xBar) := by
  obtain ⟨γ, _, hbound⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul γ)

end Primitives

/-! ### Pointwise almost averaged operators, monotonicity, and composition -/

section AlmostAveraged

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Pointwise $(\varepsilon, \alpha)$-almost averagedness of $T$ at $y$ on $S \subseteq H$
(Luke, Nguyen, and Tam, 2018, Definition 2.2). -/
def IsPointwiseAlmostAveragedAt (T : H → Set H) (y : H) (S : Set H) (ε α : ℝ) : Prop :=
  ∀ yPlus ∈ T y, ∀ z ∈ S, ∀ zPlus ∈ T z,
    ‖zPlus - yPlus‖ ^ 2 ≤
      (1 + ε) * ‖z - y‖ ^ 2 - ((1 - α) / α) * ‖(zPlus - z) - (yPlus - y)‖ ^ 2

lemma isPointwiseAlmostAveragedAt_def (T : H → Set H) (y : H) (S : Set H) (ε α : ℝ) :
    IsPointwiseAlmostAveragedAt T y S ε α =
      ∀ yPlus ∈ T y, ∀ z ∈ S, ∀ zPlus ∈ T z,
        ‖zPlus - yPlus‖ ^ 2 ≤
          (1 + ε) * ‖z - y‖ ^ 2 - ((1 - α) / α) * ‖(zPlus - z) - (yPlus - y)‖ ^ 2 := by rfl

@[simp, grind =] lemma isPointwiseAlmostAveragedAt_iff {T : H → Set H} {y : H} {S : Set H}
    {ε α : ℝ} :
    IsPointwiseAlmostAveragedAt T y S ε α ↔
      ∀ yPlus ∈ T y, ∀ z ∈ S, ∀ zPlus ∈ T z,
        ‖zPlus - yPlus‖ ^ 2 ≤
          (1 + ε) * ‖z - y‖ ^ 2 - ((1 - α) / α) * ‖(zPlus - z) - (yPlus - y)‖ ^ 2 := by rfl

/-- $(\varepsilon, \alpha)$-almost averagedness of $T$ on $S \subseteq H$. -/
def IsAlmostAveragedOn (T : H → Set H) (S : Set H) (ε α : ℝ) : Prop :=
  ∀ y ∈ S, IsPointwiseAlmostAveragedAt T y S ε α

lemma isAlmostAveragedOn_def (T : H → Set H) (S : Set H) (ε α : ℝ) :
    IsAlmostAveragedOn T S ε α = ∀ y ∈ S, IsPointwiseAlmostAveragedAt T y S ε α := by rfl

@[simp, grind =] lemma isAlmostAveragedOn_iff {T : H → Set H} {S : Set H} {ε α : ℝ} :
    IsAlmostAveragedOn T S ε α ↔ ∀ y ∈ S, IsPointwiseAlmostAveragedAt T y S ε α := by rfl

/-- $\alpha$-averagedness of $T$ on $S \subseteq H$, i.e.\ $(0, \alpha)$-almost averagedness. -/
def IsSetValuedAveragedOn (T : H → Set H) (S : Set H) (α : ℝ) : Prop :=
  IsAlmostAveragedOn T S 0 α

lemma isSetValuedAveragedOn_def (T : H → Set H) (S : Set H) (α : ℝ) :
    IsSetValuedAveragedOn T S α = IsAlmostAveragedOn T S 0 α := by rfl

@[simp, grind =] lemma isSetValuedAveragedOn_iff {T : H → Set H} {S : Set H} {α : ℝ} :
    IsSetValuedAveragedOn T S α ↔ IsAlmostAveragedOn T S 0 α := by rfl

/-- Subset monotonicity of `IsPointwiseAlmostAveragedAt`. -/
theorem IsPointwiseAlmostAveragedAt.mono_set {T : H → Set H} {y : H} {S₁ S₂ : Set H} {ε α : ℝ}
    (h : IsPointwiseAlmostAveragedAt T y S₂ ε α) (hsub : S₁ ⊆ S₂) :
    IsPointwiseAlmostAveragedAt T y S₁ ε α :=
  fun yPlus hyPlus z hz zPlus hzPlus ↦ h yPlus hyPlus z (hsub hz) zPlus hzPlus

/-- Subset monotonicity of `IsAlmostAveragedOn`. -/
theorem IsAlmostAveragedOn.mono_set {T : H → Set H} {S₁ S₂ : Set H} {ε α : ℝ}
    (h : IsAlmostAveragedOn T S₂ ε α) (hsub : S₁ ⊆ S₂) : IsAlmostAveragedOn T S₁ ε α :=
  fun y hy ↦ (h y (hsub hy)).mono_set hsub

/-- Subset monotonicity of `IsSetValuedAveragedOn`. -/
theorem IsSetValuedAveragedOn.mono_set {T : H → Set H} {S₁ S₂ : Set H} {α : ℝ}
    (h : IsSetValuedAveragedOn T S₂ α) (hsub : S₁ ⊆ S₂) : IsSetValuedAveragedOn T S₁ α :=
  IsAlmostAveragedOn.mono_set h hsub

/-- Monotonicity of `IsPointwiseAlmostAveragedAt` in the violation parameter $\varepsilon$. -/
theorem IsPointwiseAlmostAveragedAt.mono_violation {T : H → Set H} {y : H} {S : Set H}
    {ε₁ ε₂ α : ℝ} (h : IsPointwiseAlmostAveragedAt T y S ε₁ α) (hε : ε₁ ≤ ε₂) :
    IsPointwiseAlmostAveragedAt T y S ε₂ α := fun yPlus hyPlus z hz zPlus hzPlus ↦ by
  nlinarith [h yPlus hyPlus z hz zPlus hzPlus, sq_nonneg ‖z - y‖]

/-- Monotonicity of `IsAlmostAveragedOn` in the violation parameter $\varepsilon$. -/
theorem IsAlmostAveragedOn.mono_violation {T : H → Set H} {S : Set H} {ε₁ ε₂ α : ℝ}
    (h : IsAlmostAveragedOn T S ε₁ α) (hε : ε₁ ≤ ε₂) : IsAlmostAveragedOn T S ε₂ α :=
  fun y hy ↦ (h y hy).mono_violation hε

private lemma one_sub_div_antitone {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    (1 - α₂) / α₂ ≤ (1 - α₁) / α₁ := by
  rw [div_le_div_iff₀ (hα₁.trans_le hle) hα₁]; nlinarith

/-- Monotonicity of `IsPointwiseAlmostAveragedAt` in the averaging parameter $\alpha > 0$. -/
theorem IsPointwiseAlmostAveragedAt.mono_averaging {T : H → Set H} {y : H} {S : Set H}
    {ε α₁ α₂ : ℝ} (h : IsPointwiseAlmostAveragedAt T y S ε α₁) (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    IsPointwiseAlmostAveragedAt T y S ε α₂ := fun yPlus hyPlus z hz zPlus hzPlus ↦ by
  nlinarith [h yPlus hyPlus z hz zPlus hzPlus, one_sub_div_antitone hα₁ hle,
    sq_nonneg ‖(zPlus - z) - (yPlus - y)‖]

/-- Monotonicity of `IsAlmostAveragedOn` in the averaging parameter $\alpha > 0$. -/
theorem IsAlmostAveragedOn.mono_averaging {T : H → Set H} {S : Set H} {ε α₁ α₂ : ℝ}
    (h : IsAlmostAveragedOn T S ε α₁) (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    IsAlmostAveragedOn T S ε α₂ :=
  fun y hy ↦ (h y hy).mono_averaging hα₁ hle

/-- Positivity of the composed averaging constant $\frac{2\max(\alpha_1, \alpha_2)}
{1 + \max(\alpha_1, \alpha_2)}$. -/
lemma two_mul_max_div_one_add_max_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) :
    0 < (2 * max α₁ α₂) / (1 + max α₁ α₂) := by
  have hm : 0 < max α₁ α₂ := hα₁.trans_le (le_max_left α₁ α₂)
  exact div_pos (by positivity) (by linarith)

/-- Strict upper bound $\frac{2\max(\alpha_1, \alpha_2)}{1 + \max(\alpha_1, \alpha_2)} < 1$. -/
lemma two_mul_max_div_one_add_max_lt_one {α₁ α₂ : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1)
    (hα₂₁ : α₂ < 1) : (2 * max α₁ α₂) / (1 + max α₁ α₂) < 1 := by
  have hm₀ : 0 < max α₁ α₂ := hα₁₀.trans_le (le_max_left α₁ α₂)
  have hm₁ : max α₁ α₂ < 1 := max_lt hα₁₁ hα₂₁
  rw [div_lt_one (by linarith)]; linarith

/-- Pointwise composition theorem for almost averaged set-valued operators (Luke, Nguyen, and Tam,
2018, Proposition 2.4(ii)). -/
theorem IsPointwiseAlmostAveragedAt.comp {T₁ T₂ : H → Set H} {y : H} {U₁ U₂ : Set H}
    {ε₁ ε₂ α₁ α₂ : ℝ} (hT₁ : ∀ u ∈ T₂ y, IsPointwiseAlmostAveragedAt T₁ u U₁ ε₁ α₁)
    (hT₂ : IsPointwiseAlmostAveragedAt T₂ y U₂ ε₂ α₂) (himg : setValuedImage T₂ U₂ ⊆ U₁)
    (hε₁ : 0 ≤ ε₁) (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ ≤ 1) (hα₂₀ : 0 < α₂) (hα₂₁ : α₂ ≤ 1) :
    IsPointwiseAlmostAveragedAt (setValuedComp T₁ T₂) y U₂ (ε₁ + ε₂ + ε₁ * ε₂)
      ((2 * max α₁ α₂) / (1 + max α₁ α₂)) := by
  rintro w ⟨u, hu, hw⟩ z hz x ⟨v, hv, hx⟩
  have h1 := hT₁ u hu w hw v (himg (mem_setValuedImage_iff.mpr ⟨z, hz, hv⟩)) x hx
  have h2 := hT₂ u hu z hz v hv
  set m : ℝ := max α₁ α₂
  have hm₀ : 0 < m := hα₁₀.trans_le (le_max_left α₁ α₂)
  have hdiv_nonneg : 0 ≤ (1 - m) / m := div_nonneg (sub_nonneg.mpr (max_le hα₁₁ hα₂₁)) hm₀.le
  have hdiv₁ : (1 - m) / m ≤ (1 - α₁) / α₁ := one_sub_div_antitone hα₁₀ (le_max_left α₁ α₂)
  have hdiv₂ : (1 - m) / m ≤ (1 - α₂) / α₂ := one_sub_div_antitone hα₂₀ (le_max_right α₁ α₂)
  set αc : ℝ := (2 * m) / (1 + m)
  have hdiv_comp : (1 - αc) / αc = ((1 - m) / m) / 2 := by
    have h1m : 1 + m ≠ 0 := by linarith
    dsimp only [αc]; field_simp [h1m, hm₀.ne']; ring
  set A : H := (x - v) - (w - u)
  set B : H := (v - z) - (u - y)
  have htri_sq : ‖(x - z) - (w - y)‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    rw [show (x - z) - (w - y) = A + B by dsimp only [A, B]; abel]
    nlinarith [norm_add_le A B, norm_nonneg (A + B), sq_nonneg (‖A‖ - ‖B‖)]
  have hpen : ((1 - αc) / αc) * ‖(x - z) - (w - y)‖ ^ 2 ≤
      ((1 - α₁) / α₁) * ‖A‖ ^ 2 + (1 + ε₁) * ((1 - α₂) / α₂) * ‖B‖ ^ 2 := by
    have hB_le : ((1 - m) / m) * ‖B‖ ^ 2 ≤ (1 + ε₁) * ((1 - α₂) / α₂) * ‖B‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [le_trans hdiv_nonneg hdiv₂]) (sq_nonneg ‖B‖)
    have hstep1 : ((1 - αc) / αc) * ‖(x - z) - (w - y)‖ ^ 2 ≤
        ((1 - m) / m) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
      rw [hdiv_comp]
      nlinarith [mul_le_mul_of_nonneg_left htri_sq (div_nonneg hdiv_nonneg zero_le_two)]
    nlinarith [sq_nonneg ‖A‖]
  have hmul2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + ε₁)
  dsimp only [A, B] at hpen
  linarith [show (1 + ε₁) * ((1 + ε₂) * ‖z - y‖ ^ 2) =
    (1 + ε₁ + ε₂ + ε₁ * ε₂) * ‖z - y‖ ^ 2 by ring]

/-- Two-subset composition theorem for pointwise almost averaged operators on $(S_1, U_1)$ and
$(S_2, U_2)$ (Luke, Nguyen, and Tam, 2018, Proposition 2.4(ii)). -/
theorem isPointwiseAlmostAveragedAt_comp_of_subset {T₁ T₂ : H → Set H} {S₁ U₁ S₂ U₂ : Set H}
    {ε₁ ε₂ α₁ α₂ : ℝ} (hT₁ : ∀ u ∈ S₁, IsPointwiseAlmostAveragedAt T₁ u U₁ ε₁ α₁)
    (hT₂ : ∀ y ∈ S₂, IsPointwiseAlmostAveragedAt T₂ y U₂ ε₂ α₂)
    (hU : setValuedImage T₂ U₂ ⊆ U₁) (hS : setValuedImage T₂ S₂ ⊆ S₁)
    (hε₁ : 0 ≤ ε₁) (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ ≤ 1) (hα₂₀ : 0 < α₂) (hα₂₁ : α₂ ≤ 1) :
    ∀ y ∈ S₂, IsPointwiseAlmostAveragedAt (setValuedComp T₁ T₂) y U₂ (ε₁ + ε₂ + ε₁ * ε₂)
      ((2 * max α₁ α₂) / (1 + max α₁ α₂)) := fun y hy ↦
  IsPointwiseAlmostAveragedAt.comp
    (fun u hu ↦ hT₁ u (hS (mem_setValuedImage_iff.mpr ⟨y, hy, hu⟩)))
    (hT₂ y hy) hU hε₁ hα₁₀ hα₁₁ hα₂₀ hα₂₁

/-- Composition closure of `IsAlmostAveragedOn`. -/
theorem IsAlmostAveragedOn.comp {T₁ T₂ : H → Set H} {S₁ S₂ : Set H} {ε₁ ε₂ α₁ α₂ : ℝ}
    (hT₁ : IsAlmostAveragedOn T₁ S₁ ε₁ α₁) (hT₂ : IsAlmostAveragedOn T₂ S₂ ε₂ α₂)
    (himg : setValuedImage T₂ S₂ ⊆ S₁)
    (hε₁ : 0 ≤ ε₁) (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ ≤ 1) (hα₂₀ : 0 < α₂) (hα₂₁ : α₂ ≤ 1) :
    IsAlmostAveragedOn (setValuedComp T₁ T₂) S₂ (ε₁ + ε₂ + ε₁ * ε₂)
      ((2 * max α₁ α₂) / (1 + max α₁ α₂)) :=
  isPointwiseAlmostAveragedAt_comp_of_subset hT₁ hT₂ himg himg hε₁ hα₁₀ hα₁₁ hα₂₀ hα₂₁

/-- Specialization of `IsPointwiseAlmostAveragedAt.comp` to $\varepsilon_1 = 0$ and
$\alpha_1 = \alpha_2 = 1/2$, yielding violation $\varepsilon_2$ and averaging constant $2/3$. -/
theorem IsPointwiseAlmostAveragedAt.comp_one_half {T₁ T₂ : H → Set H} {y : H} {U₁ U₂ : Set H}
    {ε₂ : ℝ} (hT₁ : ∀ u ∈ T₂ y, IsPointwiseAlmostAveragedAt T₁ u U₁ 0 (1 / 2))
    (hT₂ : IsPointwiseAlmostAveragedAt T₂ y U₂ ε₂ (1 / 2)) (himg : setValuedImage T₂ U₂ ⊆ U₁) :
    IsPointwiseAlmostAveragedAt (setValuedComp T₁ T₂) y U₂ ε₂ (2 / 3) := by
  have h := IsPointwiseAlmostAveragedAt.comp hT₁ hT₂ himg le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

/-- Specialization of `IsAlmostAveragedOn.comp` to a $(1/2)$-averaged outer operator $T_1$ and an
$(\varepsilon_2, 1/2)$-almost averaged inner operator $T_2$. -/
theorem IsAlmostAveragedOn.comp_one_half {T₁ T₂ : H → Set H} {S₁ S₂ : Set H} {ε₂ : ℝ}
    (hT₁ : IsSetValuedAveragedOn T₁ S₁ (1 / 2)) (hT₂ : IsAlmostAveragedOn T₂ S₂ ε₂ (1 / 2))
    (himg : setValuedImage T₂ S₂ ⊆ S₁) :
    IsAlmostAveragedOn (setValuedComp T₁ T₂) S₂ ε₂ (2 / 3) :=
  fun y hy ↦ IsPointwiseAlmostAveragedAt.comp_one_half
    (fun u hu ↦ hT₁ u (himg (mem_setValuedImage_iff.mpr ⟨y, hy, hu⟩))) (hT₂ y hy) himg

end AlmostAveraged

section SingleValuedAndProjections

/-- At any point $y \in S$ where $T$ is pointwise $(\varepsilon, \alpha)$-almost averaged on $S$
with $\alpha > 0$, the image $T(y)$ is at most a singleton. -/
theorem subsingleton_of_isPointwiseAlmostAveragedAt {H : Type*} [NormedAddCommGroup H]
    {T : H → Set H} {y : H} {S : Set H} {ε α : ℝ}
    (h : IsPointwiseAlmostAveragedAt T y S ε α) (hy : y ∈ S) (hα : 0 < α) :
    (T y).Subsingleton := by
  intro y₁ hy₁ y₂ hy₂
  have hineq := h y₁ hy₁ y hy y₂ hy₂
  rw [sub_self, norm_zero, show (y₂ - y) - (y₁ - y) = y₂ - y₁ by abel] at hineq
  have hsum : (1 / α) * ‖y₂ - y₁‖ ^ 2 ≤ 0 := by
    have h1 : 1 + (1 - α) / α = 1 / α := by field_simp [hα.ne']; ring
    nlinarith
  have hsq : ‖y₂ - y₁‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsum (one_div_pos.mpr hα)) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

/-- Every $(\varepsilon, \alpha)$-almost averaged operator on $S$ with $\alpha > 0$ has
subsingleton values on $S$. -/
theorem IsAlmostAveragedOn.subsingleton {H : Type*} [NormedAddCommGroup H] {T : H → Set H}
    {S : Set H} {ε α : ℝ} (h : IsAlmostAveragedOn T S ε α) (hα : 0 < α) {y : H} (hy : y ∈ S) :
    (T y).Subsingleton :=
  subsingleton_of_isPointwiseAlmostAveragedAt (h y hy) hy hα

/-- In a complete real inner product space, `Metric.metricProjSet C` onto a closed convex set $C$
is $(0, 1/2)$-almost averaged on every subset $S$. -/
theorem isAlmostAveragedOn_metricProjSet_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (S : Set H) :
    IsAlmostAveragedOn (Metric.metricProjSet C) S 0 (1 / 2) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · intro y _ yPlus hyPlus; simp at hyPlus
  have hunp := Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv
  intro y _ yPlus hyPlus z _ zPlus hzPlus
  rw [Metric.eq_nearestPointProj_of_mem_unpSet (hunp ▸ mem_univ y) hyPlus,
    Metric.eq_nearestPointProj_of_mem_unpSet (hunp ▸ mem_univ z) hzPlus]
  linarith [Metric.norm_nearestPointProj_sub_sq_add_le_of_convex hC_closed hC_conv z y,
    show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num]

/-- In a complete real inner product space, `Metric.metricProjSet C` onto a closed convex set $C$
is $(1/2)$-averaged on every subset $S$. -/
theorem isSetValuedAveragedOn_metricProjSet_of_isClosed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (S : Set H) :
    IsSetValuedAveragedOn (Metric.metricProjSet C) S (1 / 2) :=
  isAlmostAveragedOn_metricProjSet_of_isClosed_convex hC_closed hC_conv S

/-- In a proper real inner product space, if $\Omega$ is closed and locally prox-regular at
$\hat{x}$, then for every $\varepsilon > 0$ there exists $\delta > 0$ with
$B(\hat{x}, \delta) \subseteq \mathrm{Unp}(\Omega)$ on which `Metric.metricProjSet Ω` is
$(\varepsilon, 1/2)$-almost averaged (Hesse and Luke, 2013; Luke, Nguyen, and Tam, 2018,
Theorem 3.1). -/
theorem exists_ball_isAlmostAveragedOn_metricProjSet_of_isLocallyProxRegularAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H] {Ω : Set H} {xHat : H}
    (hreg : Metric.IsLocallyProxRegularAt Ω xHat) (hΩ : IsClosed Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball xHat δ ⊆ Metric.unpSet Ω ∧
      IsAlmostAveragedOn (Metric.metricProjSet Ω) (Metric.ball xHat δ) ε (1 / 2) := by
  obtain ⟨δ, hδ, hball, hbound⟩ := hreg.exists_ball_norm_nearestPointProj_sub_sq_le hΩ hε
  refine ⟨δ, hδ, hball, fun y hy yPlus hyPlus z hz zPlus hzPlus ↦ ?_⟩
  rw [Metric.eq_nearestPointProj_of_mem_unpSet (hball hy) hyPlus,
    Metric.eq_nearestPointProj_of_mem_unpSet (hball hz) hzPlus]
  linarith [hbound z hz y hy, show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num]

end SingleValuedAndProjections

/-! ### Metric subregularity and quantitative R-linear convergence -/

section SubregularDefs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Metric subregularity of $\Theta \colon X \to \mathcal{P}(Y)$ on $U$ for $\hat{y}$ relative to
$\Lambda \subseteq X$ with modulus $\kappa$ (Dontchev and Rockafellar, 2014; Luke, Nguyen, and Tam,
2018, Definition 2.5). -/
def IsMetricallySubregularOn (Θ : X → Set Y) (U : Set X) (yHat : Y) (Λ : Set X) (κ : ℝ) : Prop :=
  ∀ x ∈ U ∩ Λ, κ * Metric.infDist x ({z | yHat ∈ Θ z} ∩ Λ) ≤ Metric.infDist yHat (Θ x)

lemma isMetricallySubregularOn_def (Θ : X → Set Y) (U : Set X) (yHat : Y) (Λ : Set X) (κ : ℝ) :
    IsMetricallySubregularOn Θ U yHat Λ κ =
      ∀ x ∈ U ∩ Λ, κ * Metric.infDist x ({z | yHat ∈ Θ z} ∩ Λ) ≤ Metric.infDist yHat (Θ x) := by
  rfl

@[simp, grind =] lemma isMetricallySubregularOn_iff {Θ : X → Set Y} {U : Set X} {yHat : Y}
    {Λ : Set X} {κ : ℝ} :
    IsMetricallySubregularOn Θ U yHat Λ κ ↔
      ∀ x ∈ U ∩ Λ, κ * Metric.infDist x ({z | yHat ∈ Θ z} ∩ Λ) ≤ Metric.infDist yHat (Θ x) := by
  rfl

/-- Subset monotonicity of `IsMetricallySubregularOn` in the neighborhood $U$. -/
theorem IsMetricallySubregularOn.mono_set {Θ : X → Set Y} {U₁ U₂ : Set X} {yHat : Y}
    {Λ : Set X} {κ : ℝ} (h : IsMetricallySubregularOn Θ U₂ yHat Λ κ) (hsub : U₁ ⊆ U₂) :
    IsMetricallySubregularOn Θ U₁ yHat Λ κ :=
  fun x hx ↦ h x ⟨hsub hx.1, hx.2⟩

/-- Pointwise metric subregularity of $\Theta$ at $(\hat{x}, \hat{y})$ relative to $\Lambda$ with
modulus $\kappa$. -/
def IsMetricallySubregularAt (Θ : X → Set Y) (xHat : X) (yHat : Y) (Λ : Set X) (κ : ℝ) : Prop :=
  yHat ∈ Θ xHat ∧ ∃ U ∈ 𝓝 xHat, IsMetricallySubregularOn Θ U yHat Λ κ

lemma isMetricallySubregularAt_def (Θ : X → Set Y) (xHat : X) (yHat : Y) (Λ : Set X) (κ : ℝ) :
    IsMetricallySubregularAt Θ xHat yHat Λ κ =
      (yHat ∈ Θ xHat ∧ ∃ U ∈ 𝓝 xHat, IsMetricallySubregularOn Θ U yHat Λ κ) := by rfl

@[simp, grind =] lemma isMetricallySubregularAt_iff {Θ : X → Set Y} {xHat : X} {yHat : Y}
    {Λ : Set X} {κ : ℝ} :
    IsMetricallySubregularAt Θ xHat yHat Λ κ ↔
      yHat ∈ Θ xHat ∧ ∃ U ∈ 𝓝 xHat, IsMetricallySubregularOn Θ U yHat Λ κ := by rfl

end SubregularDefs

section SubregularLinearConvergence

variable {H : Type*} [NormedAddCommGroup H]

private lemma subregular_rate_bounds {ε α κ : ℝ} (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hrate : Real.sqrt (ε * α / (1 - α)) < κ) :
    0 ≤ Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) ∧
      Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) < 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have harg_nonneg : 0 ≤ ε * α / (1 - α) := by positivity
  have hsq : ε * α / (1 - α) < κ ^ 2 := by
    have hlt := pow_lt_pow_left₀ hrate (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt harg_nonneg] at hlt
  have hε_lt : ε < κ ^ 2 * (1 - α) / α := by
    rw [div_lt_iff₀ h1α] at hsq; rw [lt_div_iff₀ hα₀]; linarith
  rcases le_or_gt 0 (1 + ε - κ ^ 2 * (1 - α) / α) with hnonneg | hneg
  · exact (Real.sqrt_lt_sqrt hnonneg (by linarith)).trans_eq Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; exact zero_lt_one

private lemma pointwiseAlmostAveraged_subregular_step {T : H → Set H} {U Λ S₀ : Set H}
    {ε α κ : ℝ} (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ)
    (hS₀_sub : S₀ ⊆ setValuedFix T ∩ Λ) (hS₀_ne : S₀.Nonempty)
    (haa : ∀ y ∈ S₀, IsPointwiseAlmostAveragedAt T y (Λ ∩ U) ε α)
    {x xPlus : H} (hx : x ∈ Λ ∩ U) (hxPlus : xPlus ∈ T x)
    (hdist_eq : Metric.infDist x (setValuedFix T ∩ Λ) = Metric.infDist x S₀) :
    Metric.infDist xPlus (setValuedFix T ∩ Λ) ≤
        Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α) * Metric.infDist x (setValuedFix T ∩ Λ) ∧
      ‖xPlus - x‖ ≤
        Real.sqrt ((1 + ε) * α / (1 - α)) * Metric.infDist x (setValuedFix T ∩ Λ) := by
  set S : Set H := setValuedFix T ∩ Λ
  set c : ℝ := Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)
  set μ : ℝ := Real.sqrt ((1 + ε) * α / (1 - α))
  have h1ε : 0 < 1 + ε := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hdiv_pos : 0 < (1 - α) / α := div_pos h1α hα₀
  have hμ_arg_pos : 0 < (1 + ε) * α / (1 - α) := by positivity
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ_arg_pos
  have hμ_sq : μ ^ 2 = (1 + ε) * α / (1 - α) := Real.sq_sqrt hμ_arg_pos.le
  have hsub_zero : {z | (0 : H) ∈ setValuedResidual T z} ∩ Λ = S := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, zero_mem_setValuedResidual_iff]; rfl
  have hsub_sq : κ ^ 2 * Metric.infDist x S ^ 2 ≤ ‖xPlus - x‖ ^ 2 := by
    have h1 := hsubreg x ⟨hx.2, hx.1⟩
    rw [hsub_zero] at h1
    have h2 : Metric.infDist 0 (setValuedResidual T x) ≤ ‖xPlus - x‖ := by
      have hmem : x - xPlus ∈ setValuedResidual T x := ⟨xPlus, hxPlus, rfl⟩
      calc Metric.infDist 0 (setValuedResidual T x)
          ≤ dist 0 (x - xPlus) := Metric.infDist_le_dist_of_mem hmem
        _ = ‖xPlus - x‖ := by rw [dist_zero_left, norm_sub_rev]
    have hle := h1.trans h2
    nlinarith [mul_nonneg hκ.le (Metric.infDist_nonneg (x := x) (s := S))]
  have hpt : ∀ y ∈ S₀,
      dist xPlus y ^ 2 + ((1 - α) / α) * ‖xPlus - x‖ ^ 2 ≤ (1 + ε) * dist x y ^ 2 := by
    intro y hy
    have hineq := haa y hy y (hS₀_sub hy).1 x hx xPlus hxPlus
    rw [sub_self, sub_zero, ← dist_eq_norm, ← dist_eq_norm] at hineq
    linarith
  have hstep : ‖xPlus - x‖ ≤ μ * Metric.infDist x S := by
    have hle_all : ∀ y ∈ S₀, ‖xPlus - x‖ / μ ≤ dist x y := by
      intro y hy
      have hmul : ((1 - α) / α) * ‖xPlus - x‖ ^ 2 ≤ (1 + ε) * dist x y ^ 2 := by
        nlinarith [hpt y hy, sq_nonneg (dist xPlus y)]
      have hsq : ‖xPlus - x‖ ^ 2 ≤ (μ * dist x y) ^ 2 := by
        rw [mul_pow, hμ_sq, div_mul_eq_mul_div, le_div_iff₀ h1α]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα₀] at hmul; linarith
      have hlin : ‖xPlus - x‖ ≤ μ * dist x y := by
        nlinarith [norm_nonneg (xPlus - x), mul_nonneg hμ_pos.le (dist_nonneg (x := x) (y := y))]
      rwa [div_le_iff₀ hμ_pos, mul_comm]
    have hinf := (Metric.le_infDist hS₀_ne).mpr hle_all
    rwa [← hdist_eq, div_le_iff₀ hμ_pos, mul_comm] at hinf
  set L : ℝ := Metric.infDist xPlus S ^ 2 + κ ^ 2 * ((1 - α) / α) * Metric.infDist x S ^ 2
  have hL_div_nonneg : 0 ≤ L / (1 + ε) := div_nonneg (by positivity) h1ε.le
  have hL_all : ∀ y ∈ S₀, Real.sqrt (L / (1 + ε)) ≤ dist x y := by
    intro y hy
    have hd_sq : Metric.infDist xPlus S ^ 2 ≤ dist xPlus y ^ 2 := by
      have hd_le := Metric.infDist_le_dist_of_mem (hS₀_sub hy) (x := xPlus)
      nlinarith [Metric.infDist_nonneg (x := xPlus) (s := S), dist_nonneg (x := xPlus) (y := y)]
    have hdiv_le : L / (1 + ε) ≤ dist x y ^ 2 :=
      (div_le_iff₀ h1ε).mpr (by dsimp only [L]; nlinarith [hpt y hy])
    exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq dist_nonneg)
  have hsqrt_inf : Real.sqrt (L / (1 + ε)) ≤ Metric.infDist x S := by
    rw [hdist_eq]; exact (Metric.le_infDist hS₀_ne).mpr hL_all
  have hL_inf : L ≤ (1 + ε) * Metric.infDist x S ^ 2 := by
    have hsq : L / (1 + ε) ≤ Metric.infDist x S ^ 2 := by
      simpa only [Real.sq_sqrt hL_div_nonneg] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_inf 2
    linarith [(div_le_iff₀ h1ε).mp hsq]
  have hrad_le_csq : 1 + ε - κ ^ 2 * (1 - α) / α ≤ c ^ 2 := by
    rcases le_or_gt 0 (1 + ε - κ ^ 2 * (1 - α) / α) with hnonneg | hneg
    · exact (Real.sq_sqrt hnonneg).symm.le
    · exact hneg.le.trans (sq_nonneg c)
  have hnext_sq : Metric.infDist xPlus S ^ 2 ≤ (c * Metric.infDist x S) ^ 2 := by
    have h1 : Metric.infDist xPlus S ^ 2 ≤
        (1 + ε - κ ^ 2 * (1 - α) / α) * Metric.infDist x S ^ 2 := by
      dsimp only [L] at hL_inf
      linarith [show κ ^ 2 * ((1 - α) / α) * Metric.infDist x S ^ 2 =
        (κ ^ 2 * (1 - α) / α) * Metric.infDist x S ^ 2 by ring]
    rw [mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right hrad_le_csq (sq_nonneg _))
  refine ⟨?_, hstep⟩
  nlinarith [hnext_sq, Metric.infDist_nonneg (x := xPlus) (s := S),
    mul_nonneg (show 0 ≤ c from Real.sqrt_nonneg _) (Metric.infDist_nonneg (x := x) (s := S))]

/-- Quantitative R-linear convergence of fixed-point iterations of a pointwise almost averaged
operator with metrically subregular residual (Luke, Nguyen, and Tam, 2018, Theorem 2.2). -/
theorem linear_convergence_of_pointwiseAlmostAveraged_subregular [CompleteSpace H]
    {T : H → Set H} {U Λ S₀ : Set H} {ε α κ : ℝ} (hFix : IsClosed (setValuedFix T))
    (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hrate : Real.sqrt (ε * α / (1 - α)) < κ)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ)
    (hS₀_sub : S₀ ⊆ setValuedFix T ∩ Λ) (hS₀_ne : S₀.Nonempty)
    (hS₀_dist : ∀ x ∈ Λ ∩ U, Metric.infDist x (setValuedFix T ∩ Λ) = Metric.infDist x S₀)
    (haa : ∀ y ∈ S₀, IsPointwiseAlmostAveragedAt T y (Λ ∩ U) ε α) :
    let c := Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)
    (0 ≤ c ∧ c < 1) ∧
      ∀ u : ℕ → H, (∀ k, u k ∈ Λ ∩ U) → (∀ k, u (k + 1) ∈ T (u k)) →
        ∃ xBar ∈ setValuedFix T, IsLinearlyConvergentTo u xBar c := by
  set c : ℝ := Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)
  set μ : ℝ := Real.sqrt ((1 + ε) * α / (1 - α))
  set S : Set H := setValuedFix T ∩ Λ
  have hc : 0 ≤ c ∧ c < 1 := subregular_rate_bounds hε hα₀ hα₁ hrate
  refine ⟨hc, fun u hu_mem hu_step ↦ ?_⟩
  have hstep_all : ∀ k, Metric.infDist (u (k + 1)) S ≤ c * Metric.infDist (u k) S ∧
      ‖u (k + 1) - u k‖ ≤ μ * Metric.infDist (u k) S := fun k ↦
    pointwiseAlmostAveraged_subregular_step hε hα₀ hα₁ hκ hsubreg hS₀_sub hS₀_ne haa
      (hu_mem k) (hu_step k) (hS₀_dist (u k) (hu_mem k))
  have hdist_pow : ∀ k, Metric.infDist (u k) S ≤ Metric.infDist (u 0) S * c ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc Metric.infDist (u (k + 1)) S ≤ c * Metric.infDist (u k) S := (hstep_all k).1
        _ ≤ c * (Metric.infDist (u 0) S * c ^ k) := mul_le_mul_of_nonneg_left ih hc.1
        _ = Metric.infDist (u 0) S * c ^ (k + 1) := by rw [pow_succ]; ring
  set C : ℝ := μ * Metric.infDist (u 0) S
  have hgeom : ∀ k, dist (u k) (u (k + 1)) ≤ C * c ^ k := fun k ↦ by
    rw [dist_comm, dist_eq_norm]
    exact ((hstep_all k).2).trans
      ((mul_le_mul_of_nonneg_left (hdist_pow k) (Real.sqrt_nonneg _)).trans_eq (by dsimp [C]; ring))
  obtain ⟨xBar, hxBar_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c C hc.2 hgeom)
  have hS_ne : S.Nonempty := hS₀_ne.mono hS₀_sub
  have hxBar_fix : xBar ∈ setValuedFix T := by
    have hlim1 : Tendsto (fun k ↦ Metric.infDist (u k) (setValuedFix T)) atTop
        (𝓝 (Metric.infDist xBar (setValuedFix T))) :=
      (Metric.continuous_infDist_pt (setValuedFix T)).continuousAt.tendsto.comp hxBar_lim
    have hpow0 : Tendsto (fun k ↦ Metric.infDist (u 0) S * c ^ k) atTop (𝓝 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2).const_mul (Metric.infDist (u 0) S))
    have hlim2 : Tendsto (fun k ↦ Metric.infDist (u k) (setValuedFix T)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
        (fun k ↦ (Metric.infDist_le_infDist_of_subset inter_subset_left hS_ne).trans (hdist_pow k))
        hpow0
    exact (hFix.mem_iff_infDist_zero (hS_ne.mono inter_subset_left)).mpr
      (tendsto_nhds_unique hlim1 hlim2)
  refine ⟨xBar, hxBar_fix, max 1 (C / (1 - c)), zero_lt_one.trans_le (le_max_left _ _), fun k ↦ ?_⟩
  rw [← dist_eq_norm]
  calc dist (u k) xBar
      ≤ C * c ^ k / (1 - c) := dist_le_of_le_geometric_of_tendsto c C hc.2 hgeom hxBar_lim k
    _ = (C / (1 - c)) * c ^ k := by ring
    _ ≤ max 1 (C / (1 - c)) * c ^ k :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hc.1 k)

/-- Global-domain corollary of `linear_convergence_of_pointwiseAlmostAveraged_subregular` when
$\Lambda \cap U$ is $T$-invariant and $T$ is pointwise almost averaged on $\Lambda \cap U$ at every
fixed point $y \in \mathrm{Fix}(T) \cap \Lambda$. -/
theorem linear_convergence_of_forall_fix_pointwiseAlmostAveraged [CompleteSpace H]
    {T : H → Set H} {U Λ : Set H} {xHat : H} {ε α κ : ℝ} (hFix : IsClosed (setValuedFix T))
    (hxHat : xHat ∈ Λ ∩ setValuedFix T) (hinv : setValuedImage T (Λ ∩ U) ⊆ Λ ∩ U)
    (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hrate : Real.sqrt (ε * α / (1 - α)) < κ)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ)
    (haa : ∀ y ∈ setValuedFix T ∩ Λ, IsPointwiseAlmostAveragedAt T y (Λ ∩ U) ε α) :
    let c := Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)
    (0 ≤ c ∧ c < 1) ∧
      ∀ u : ℕ → H, u 0 ∈ Λ ∩ U → (∀ k, u (k + 1) ∈ T (u k)) →
        (∀ k, u k ∈ Λ ∩ U) ∧ ∃ xBar ∈ setValuedFix T, IsLinearlyConvergentTo u xBar c := by
  have hmain := linear_convergence_of_pointwiseAlmostAveraged_subregular hFix hε hα₀ hα₁ hκ hrate
    hsubreg Subset.rfl ⟨xHat, hxHat.2, hxHat.1⟩ (fun _ _ ↦ rfl) haa
  refine ⟨hmain.1, fun u hu₀ hu_step ↦ ?_⟩
  have hu_mem : ∀ k, u k ∈ Λ ∩ U := fun k ↦ by
    induction k with
    | zero => exact hu₀
    | succ k ih => exact hinv (mem_setValuedImage_iff.mpr ⟨u k, ih, hu_step k⟩)
  exact ⟨hu_mem, hmain.2 u hu_mem hu_step⟩

private lemma dist_le_dist_zero_add_sum_norm_sub (u : ℕ → H) (xHat : H) (n : ℕ) :
    dist (u n) xHat ≤ dist (u 0) xHat + ∑ j ∈ Finset.range n, ‖u (j + 1) - u j‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← dist_eq_norm]
    linarith [dist_triangle (u (n + 1)) (u n) xHat]

/-- Local ball invariance and R-linear convergence around $\hat{x} \in \Lambda \cap \mathrm{Fix}(T)$
for an $(\varepsilon, \alpha)$-almost averaged operator on $U \in \mathcal{N}(\hat{x})$ with
$\kappa$-metrically subregular residual (Luke, Nguyen, and Tam, 2018, Corollary 2.3). -/
theorem exists_ball_linear_convergence_of_almostAveraged_subregular [CompleteSpace H]
    {T : H → Set H} {U Λ : Set H} {xHat : H} {ε α κ : ℝ} (hFix : IsClosed (setValuedFix T))
    (hxHat : xHat ∈ Λ ∩ setValuedFix T) (hU : U ∈ 𝓝 xHat)
    (hinv : setValuedImage T (U ∩ Λ) ⊆ Λ)
    (hε : 0 ≤ ε) (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hrate : Real.sqrt (ε * α / (1 - α)) < κ) (haa : IsAlmostAveragedOn T U ε α)
    (hsubreg : IsMetricallySubregularOn (setValuedResidual T) U 0 Λ κ) :
    ∃ δ > 0, Metric.ball xHat δ ⊆ U ∧ IsAlmostAveragedOn T (Metric.ball xHat δ) ε α ∧
      ∀ u : ℕ → H, u 0 ∈ Λ ∩ Metric.ball xHat δ → (∀ k, u (k + 1) ∈ T (u k)) →
        (∀ k, u k ∈ Λ ∩ U) ∧
          ∃ xBar ∈ setValuedFix T,
            IsLinearlyConvergentTo u xBar (Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)) := by
  obtain ⟨R, hR, hballR⟩ := Metric.mem_nhds_iff.mp hU
  set S : Set H := setValuedFix T ∩ Λ
  have hxHatS : xHat ∈ S := ⟨hxHat.2, hxHat.1⟩
  set S₀ : Set H := S ∩ Metric.ball xHat R
  have hxHatS₀ : xHat ∈ S₀ := ⟨hxHatS, Metric.mem_ball_self hR⟩
  have hS₀_ne : S₀.Nonempty := ⟨xHat, hxHatS₀⟩
  have hballR2_sub_U : Metric.ball xHat (R / 2) ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans hballR
  have hS₀_dist : ∀ x ∈ Λ ∩ Metric.ball xHat (R / 2),
      Metric.infDist x S = Metric.infDist x S₀ := by
    intro x hx
    refine le_antisymm (Metric.infDist_le_infDist_of_subset inter_subset_left hS₀_ne)
      ((Metric.le_infDist ⟨xHat, hxHatS⟩).mpr fun y hyS ↦ ?_)
    by_cases hyB : y ∈ Metric.ball xHat R
    · exact Metric.infDist_le_dist_of_mem ⟨hyS, hyB⟩
    · have hyR : R ≤ dist y xHat := not_lt.mp (by simpa [Metric.mem_ball] using hyB)
      have hxR2 : dist x xHat < R / 2 := Metric.mem_ball.mp hx.2
      have htri : dist y xHat ≤ dist x y + dist x xHat := by
        simpa [dist_comm] using dist_triangle y x xHat
      linarith [Metric.infDist_le_dist_of_mem hxHatS₀ (x := x)]
  have haa_S₀ : ∀ y ∈ S₀, IsPointwiseAlmostAveragedAt T y (Λ ∩ Metric.ball xHat (R / 2)) ε α :=
    fun y hy ↦ (haa y (hballR hy.2)).mono_set (inter_subset_right.trans hballR2_sub_U)
  have hsubreg_R2 := hsubreg.mono_set hballR2_sub_U
  set c : ℝ := Real.sqrt (1 + ε - κ ^ 2 * (1 - α) / α)
  set μ : ℝ := Real.sqrt ((1 + ε) * α / (1 - α))
  have hc : 0 ≤ c ∧ c < 1 := subregular_rate_bounds hε hα₀ hα₁ hrate
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have hμ_nonneg : 0 ≤ μ := Real.sqrt_nonneg _
  set M : ℝ := 1 + μ / (1 - c)
  have h1_le_M : 1 ≤ M := by dsimp [M]; linarith [div_nonneg hμ_nonneg h1c_pos.le]
  have hM_pos : 0 < M := zero_lt_one.trans_le h1_le_M
  set δ : ℝ := R / (2 * M)
  have hδ_pos : 0 < δ := div_pos hR (by positivity)
  have hballδ_sub_R2 : Metric.ball xHat δ ⊆ Metric.ball xHat (R / 2) :=
    Metric.ball_subset_ball (by dsimp [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
  have hballδ_sub_U : Metric.ball xHat δ ⊆ U := hballδ_sub_R2.trans hballR2_sub_U
  refine ⟨δ, hδ_pos, hballδ_sub_U, haa.mono_set hballδ_sub_U, fun u hu₀ hu_step ↦ ?_⟩
  have htrap : ∀ k : ℕ, u k ∈ Λ ∩ Metric.ball xHat (R / 2) ∧
      Metric.infDist (u k) S ≤ dist (u 0) xHat * c ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · exact ⟨⟨hu₀.1, hballδ_sub_R2 hu₀.2⟩, by simpa using Metric.infDist_le_dist_of_mem hxHatS⟩
      · have hm_ih := ih m (Nat.lt_succ_self m)
        have hm_step := pointwiseAlmostAveraged_subregular_step hε hα₀ hα₁ hκ hsubreg_R2
          inter_subset_left hS₀_ne haa_S₀ hm_ih.1 (hu_step m) (hS₀_dist (u m) hm_ih.1)
        have hum1_Λ : u (m + 1) ∈ Λ :=
          hinv (mem_setValuedImage_iff.mpr ⟨u m, ⟨hballR2_sub_U hm_ih.1.2, hm_ih.1.1⟩, hu_step m⟩)
        have hinf_m1 : Metric.infDist (u (m + 1)) S ≤ dist (u 0) xHat * c ^ (m + 1) :=
          (hm_step.1).trans ((mul_le_mul_of_nonneg_left hm_ih.2 hc.1).trans_eq
            (by rw [pow_succ]; ring))
        have hterm : ∀ j ∈ Finset.range (m + 1),
            ‖u (j + 1) - u j‖ ≤ (dist (u 0) xHat * μ) * c ^ j := by
          intro j hj
          have hj_ih := ih j (Finset.mem_range.mp hj)
          have hj_step := pointwiseAlmostAveraged_subregular_step hε hα₀ hα₁ hκ hsubreg_R2
            inter_subset_left hS₀_ne haa_S₀ hj_ih.1 (hu_step j) (hS₀_dist (u j) hj_ih.1)
          exact (hj_step.2).trans
            ((mul_le_mul_of_nonneg_left hj_ih.2 hμ_nonneg).trans_eq (by ring))
        have hgeom_sum : ∑ j ∈ Finset.range (m + 1), c ^ j ≤ 1 / (1 - c) := by
          rw [le_div_iff₀ h1c_pos]
          linarith [geom_sum_mul c (m + 1), pow_nonneg hc.1 (m + 1)]
        have hsum_step : ∑ j ∈ Finset.range (m + 1), ‖u (j + 1) - u j‖ ≤
            dist (u 0) xHat * (μ / (1 - c)) :=
          calc ∑ j ∈ Finset.range (m + 1), ‖u (j + 1) - u j‖
              ≤ (dist (u 0) xHat * μ) * ∑ j ∈ Finset.range (m + 1), c ^ j :=
                (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
            _ ≤ (dist (u 0) xHat * μ) * (1 / (1 - c)) :=
                mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg dist_nonneg hμ_nonneg)
            _ = dist (u 0) xHat * (μ / (1 - c)) := by ring
        have hum1_ball : u (m + 1) ∈ Metric.ball xHat (R / 2) := by
          rw [Metric.mem_ball]
          have hδM : δ * M = R / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
          calc dist (u (m + 1)) xHat
              ≤ dist (u 0) xHat + ∑ j ∈ Finset.range (m + 1), ‖u (j + 1) - u j‖ :=
                dist_le_dist_zero_add_sum_norm_sub u xHat (m + 1)
            _ ≤ dist (u 0) xHat * M := by dsimp [M]; linarith
            _ < δ * M := mul_lt_mul_of_pos_right (Metric.mem_ball.mp hu₀.2) hM_pos
            _ = R / 2 := hδM
        exact ⟨⟨hum1_Λ, hum1_ball⟩, hinf_m1⟩
  exact ⟨fun k ↦ ⟨(htrap k).1.1, hballR2_sub_U (htrap k).1.2⟩,
    (linear_convergence_of_pointwiseAlmostAveraged_subregular hFix hε hα₀ hα₁ hκ hrate hsubreg_R2
      inter_subset_left hS₀_ne hS₀_dist haa_S₀).2 u (fun k ↦ (htrap k).1) hu_step⟩

end SubregularLinearConvergence

/-! ### Planar Euclidean benchmarks -/

section PlanarBenchmarks

/-- The horizontal coordinate axis $\{(x_0, x_1) \in \mathbb{R}^2 \mid x_1 = 0\}$. -/
def planarHorizontalAxis : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}

lemma planarHorizontalAxis_def :
    planarHorizontalAxis = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by rfl

@[simp, grind =] lemma mem_planarHorizontalAxis_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHorizontalAxis ↔ x 1 = 0 := by rfl

private lemma isClosed_planarHorizontalAxis : IsClosed planarHorizontalAxis :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const

private lemma convex_planarHorizontalAxis : Convex ℝ planarHorizontalAxis := by
  intro x hx y hy a b _ _ _
  simp only [mem_planarHorizontalAxis_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]; ring

private lemma metricProjSet_planarHorizontalAxis (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.metricProjSet planarHorizontalAxis x = {!₂[x 0, 0]} := by
  set p : EuclideanSpace ℝ (Fin 2) := !₂[x 0, 0]
  have hp_mem : p ∈ planarHorizontalAxis := by simp [p]
  have hp_sq : dist x p ^ 2 = x 1 ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]; simp [p]
  ext q
  simp only [Metric.mem_metricProjSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hq_mem, hmin⟩
    have hq_sq : dist x q ^ 2 = (x 0 - q 0) ^ 2 + x 1 ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
      simp [mem_planarHorizontalAxis_iff.mp hq_mem, dist_eq_norm]
    have hle_sq : dist x q ^ 2 ≤ dist x p ^ 2 := by have := hmin p hp_mem; gcongr
    have hq0 : q 0 = x 0 :=
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - q 0)]))).symm
    ext i; fin_cases i
    · simpa [p] using hq0
    · simpa [p] using mem_planarHorizontalAxis_iff.mp hq_mem
  · rintro rfl
    refine ⟨hp_mem, fun q hq ↦ ?_⟩
    have hq_sq : dist x q ^ 2 = (x 0 - q 0) ^ 2 + x 1 ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
      simp [mem_planarHorizontalAxis_iff.mp hq, dist_eq_norm]
    nlinarith [sq_nonneg (x 0 - q 0), dist_nonneg (x := x) (y := p), dist_nonneg (x := x) (y := q)]

private lemma setValuedFix_metricProjSet_planarHorizontalAxis :
    setValuedFix (Metric.metricProjSet planarHorizontalAxis) = planarHorizontalAxis := by
  ext x
  rw [mem_setValuedFix_iff, metricProjSet_planarHorizontalAxis, mem_singleton_iff,
    mem_planarHorizontalAxis_iff]
  refine ⟨fun hx ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx,
    fun hx1 ↦ ?_⟩
  ext i; fin_cases i <;> simp [hx1]

/-- Metric projection onto the horizontal axis in $\mathbb{R}^2$ is globally $(1/2)$-averaged. -/
theorem isSetValuedAveragedOn_metricProjSet_planarHorizontalAxis :
    IsSetValuedAveragedOn (Metric.metricProjSet planarHorizontalAxis) Set.univ (1 / 2) :=
  isSetValuedAveragedOn_metricProjSet_of_isClosed_convex isClosed_planarHorizontalAxis
    convex_planarHorizontalAxis Set.univ

/-- The residual of metric projection onto `planarHorizontalAxis` is globally $1$-metrically
subregular for $0$ on $\mathbb{R}^2$. -/
theorem isMetricallySubregularOn_planarHorizontalAxis :
    IsMetricallySubregularOn (setValuedResidual (Metric.metricProjSet planarHorizontalAxis))
      Set.univ 0 Set.univ 1 := by
  intro x _
  rw [one_mul]
  have hzero : {z | (0 : EuclideanSpace ℝ (Fin 2)) ∈
      setValuedResidual (Metric.metricProjSet planarHorizontalAxis) z} ∩ Set.univ =
      planarHorizontalAxis := by
    ext z
    simp only [mem_inter_iff, mem_univ, and_true, mem_ofPred_eq, zero_mem_setValuedResidual_iff,
      setValuedFix_metricProjSet_planarHorizontalAxis]
  rw [hzero]
  set p : EuclideanSpace ℝ (Fin 2) := !₂[x 0, 0]
  have hp_mem : p ∈ planarHorizontalAxis := by simp [p]
  have hres : setValuedResidual (Metric.metricProjSet planarHorizontalAxis) x = {x - p} := by
    ext v; simp [mem_setValuedResidual_iff, metricProjSet_planarHorizontalAxis, p]
  rw [hres, Metric.infDist_singleton, dist_zero_left, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hp_mem

/-- Every sequence generated by metric projection onto `planarHorizontalAxis` converges R-linearly
to a point on `planarHorizontalAxis` with rate $\sqrt{1 - \kappa^2}$ for $\kappa \in (0, 1]$. -/
theorem exists_linear_convergence_planarHorizontalAxis {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (u : ℕ → EuclideanSpace ℝ (Fin 2))
    (hu : ∀ k, u (k + 1) ∈ Metric.metricProjSet planarHorizontalAxis (u k)) :
    ∃ xBar ∈ planarHorizontalAxis, IsLinearlyConvergentTo u xBar (Real.sqrt (1 - κ ^ 2)) := by
  have hsub : IsMetricallySubregularOn
      (setValuedResidual (Metric.metricProjSet planarHorizontalAxis)) Set.univ 0 Set.univ κ :=
    fun x hx ↦ (mul_le_mul_of_nonneg_right hκ₁ Metric.infDist_nonneg).trans
      (by simpa only [one_mul] using isMetricallySubregularOn_planarHorizontalAxis x hx)
  have hFix : IsClosed (setValuedFix (Metric.metricProjSet planarHorizontalAxis)) :=
    setValuedFix_metricProjSet_planarHorizontalAxis.symm ▸ isClosed_planarHorizontalAxis
  have hxHat : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Set.univ ∩ setValuedFix (Metric.metricProjSet planarHorizontalAxis) := by
    simp [setValuedFix_metricProjSet_planarHorizontalAxis]
  obtain ⟨_, xBar, hxBar_fix, hlin⟩ := (linear_convergence_of_forall_fix_pointwiseAlmostAveraged
    hFix hxHat (by simp) le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hκ₀ (by simpa using hκ₀) hsub (fun y _ ↦
      (isSetValuedAveragedOn_metricProjSet_planarHorizontalAxis y (mem_univ y)).mono_set
        (subset_univ _))).2 u (by simp) hu
  rw [setValuedFix_metricProjSet_planarHorizontalAxis] at hxBar_fix
  refine ⟨xBar, hxBar_fix, ?_⟩
  convert hlin using 2; norm_num

/-- Expansive scaling $x \mapsto \{2x\}$ on $\mathbb{R}^2$ is not $(1/2)$-averaged. -/
theorem not_isSetValuedAveragedOn_planarDoubleMap :
    ¬ IsSetValuedAveragedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ {(2 : ℝ) • x})
      Set.univ (1 / 2) := by
  intro h
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have hineq := h 0 (mem_univ 0) 0 (by simp) e₀ (mem_univ e₀) ((2 : ℝ) • e₀) (by simp)
  have h1 : ‖(2 : ℝ) • e₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg two_pos.le, mul_pow, he₀_sq]; norm_num
  have h2 : ‖e₀ - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rwa [sub_zero]
  have h3 : ‖((2 : ℝ) • e₀ - e₀) - ((0 : EuclideanSpace ℝ (Fin 2)) - 0)‖ ^ 2 = 1 := by
    rwa [sub_self, sub_zero, show (2 : ℝ) • e₀ - e₀ = e₀ by module]
  rw [h1, h2, h3] at hineq
  norm_num at hineq

end PlanarBenchmarks

end Optimization

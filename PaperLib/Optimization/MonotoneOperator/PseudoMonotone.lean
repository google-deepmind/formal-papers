module

public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.UniformConvexity

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Set-Valued Pseudo-Monotonicity, Weak Minty Regularity, and Pseudo-Convexity

Set-valued generalized monotonicity, weak Minty variational regularity, differentiable
pseudo-convexity, and domain-Lipschitz composite subdifferential calculus on real inner product and
Hilbert spaces:
1. **Generalized monotonicity & weak Minty**: `IsSetPseudoMonotone`, normal-cone sum bridges,
   `SatisfiesWeakMintyOn`, `IsPowerUniformlyMonotone`, `IsPowerUniformlyPseudoMonotone`, Zălinescu's
   subdifferential bridge, and `SatisfiesStarPowerMonotoneOn`.
2. **Differentiable pseudo-convexity**: `IsPseudoConvexWithGradOn`, Karamardian–Schaible gradient
   pseudo-monotonicity, and Borwein–Lewis fractional pseudo-convexity.
3. **Domain-Lipschitz composite subdifferentials & resolvent growth**: Pasch–Hausdorff extension
   `domainLipschitzExt`, interior-free sum rule $\partial(\iota_D + h_2 \circ L) = N_D + L^* \circ
   \partial h_2 \circ L$, maximal monotonicity, effective domain $D$, and linear stepsize growth
   $\|P_D(w) - J_{\gamma C}(P_D(w) - \gamma u)\| \le \gamma(\|u\| + L_h \|L\|)$.
4. **Separation witnesses**: `radialPseudoMonotoneMap` ($x \mapsto (2 / \|x\| - 1) x$) and its
   unit-ball normal-cone sum separate power-uniform and set-valued pseudo-monotonicity from
   monotonicity on every nontrivial real inner product space.

## Main declarations

- `IsSetPseudoMonotone`, `isSetPseudoMonotone_ofFun_iff`,
  `isSetPseudoMonotone_opAdd_convexNormalCone_of_isPseudoMonotoneOperatorOn`,
  `SatisfiesWeakMintyOn`, `IsPowerUniformlyMonotone`, `IsPowerUniformlyPseudoMonotone`,
  `isPowerUniformlyMonotone_two_iff_isSetStronglyMonotone`,
  `isPowerUniformlyMonotone_subdifferential_of_isUniformlyConvexWith_rpow`,
  `SatisfiesStarPowerMonotoneOn`, `IsPowerUniformlyPseudoMonotone.subsingleton_zeroSet`
- `IsPseudoConvexWithGradOn`, `IsPseudoConvexWithGradOn.isPseudoMonotoneOperatorOn`,
  `IsPseudoConvexWithGradOn.isSetPseudoMonotone_opAdd_convexNormalCone`,
  `isPseudoConvexWithGradOn_div_of_convexOn_concaveOn`,
  `isPseudoConvexWithGradOn_div_affine_of_convexOn`
- `domainLipschitzExt`, `indicatorEReal_add_comp_eq_domainLipschitzExt`,
  `subdifferential_indicatorEReal_add_comp_eq_opAdd`,
  `isMaximalMonotone_convexNormalCone_opAdd_adjoint_subdifferential`,
  `effectiveDomain_convexNormalCone_opAdd_adjoint_subdifferential`,
  `norm_nearestPointProj_sub_resolvent_indicator_add_comp_le`
- `radialPseudoMonotoneMap`, `norm_sub_sq_le_inner_radialPseudoMonotoneMap`,
  `exists_inner_radialPseudoMonotoneMap_sub_eq_neg_quarter`,
  `not_isMonotoneOperatorOn_radialPseudoMonotoneMap`,
  `isPowerUniformlyPseudoMonotone_opAdd_normalCone_radialPseudoMonotoneMap`,
  `not_isSetMonotone_opAdd_normalCone_radialPseudoMonotoneMap`

## References

* Flavia Chorobura, Ion Necoara, Jean-Christophe Pesquet, *An adaptive forward-backward-forward
  splitting algorithm for solving pseudo-monotone inclusions*, arXiv:2503.01070 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MonotoneOperator

/-! ### Set-Valued Pseudo-Monotonicity, Power-Uniform Monotonicity, and Weak Minty Regularity -/
section SetGeneralizedMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Karamardian set-valued pseudo-monotonicity: $\langle \hat{x}, y - x \rangle \ge 0$ for some
$\hat{x} \in T(x)$ implies $\langle \hat{y}, y - x \rangle \ge 0$ for all $\hat{y} \in T(y)$. -/
def IsSetPseudoMonotone (T : H → Set H) : Prop :=
  ∀ ⦃x y : H⦄, (∃ xHat ∈ T x, 0 ≤ ⟪xHat, y - x⟫_ℝ) → ∀ ⦃yHat : H⦄, yHat ∈ T y → 0 ≤ ⟪yHat, y - x⟫_ℝ

theorem isSetPseudoMonotone_def (T : H → Set H) :
    IsSetPseudoMonotone T ↔ ∀ ⦃x y : H⦄, (∃ xHat ∈ T x, 0 ≤ ⟪xHat, y - x⟫_ℝ) →
      ∀ ⦃yHat : H⦄, yHat ∈ T y → 0 ≤ ⟪yHat, y - x⟫_ℝ := Iff.rfl

@[simp, grind =] theorem isSetPseudoMonotone_iff {T : H → Set H} :
    IsSetPseudoMonotone T ↔ ∀ ⦃x y : H⦄, (∃ xHat ∈ T x, 0 ≤ ⟪xHat, y - x⟫_ℝ) →
      ∀ ⦃yHat : H⦄, yHat ∈ T y → 0 ≤ ⟪yHat, y - x⟫_ℝ := Iff.rfl

/-- Every set-valued monotone operator is set-valued pseudo-monotone. -/
theorem IsSetMonotone.isSetPseudoMonotone {T : H → Set H} (hT : IsSetMonotone T) :
    IsSetPseudoMonotone T := by
  rintro x y ⟨xHat, hxHat, hx_in⟩ yHat hyHat
  have hmono : 0 ≤ ⟪y - x, yHat - xHat⟫_ℝ := hT hyHat hxHat
  rw [inner_sub_right, real_inner_comm yHat (y - x), real_inner_comm xHat (y - x)] at hmono
  linarith

/-- Nonnegative scalar multiplication preserves set-valued pseudo-monotonicity. -/
theorem IsSetPseudoMonotone.opSmul {T : H → Set H} (hT : IsSetPseudoMonotone T) {c : ℝ}
    (hc : 0 ≤ c) : IsSetPseudoMonotone (MonotoneOperator.opSmul c T) := by
  rintro x y ⟨_, ⟨u, hu, rfl⟩, hx_in⟩ _ ⟨v, hv, rfl⟩
  rcases hc.eq_or_lt with rfl | hpos; · simp
  rw [real_inner_smul_left] at hx_in ⊢
  exact mul_nonneg hpos.le (hT ⟨u, hu, nonneg_of_mul_nonneg_right hx_in hpos⟩ hv)

/-- Argument shifting preserves set-valued pseudo-monotonicity. -/
theorem IsSetPseudoMonotone.shiftArgOp {T : H → Set H} (hT : IsSetPseudoMonotone T) (z : H) :
    IsSetPseudoMonotone (MonotoneOperator.shiftArgOp T z) := by
  rintro x y ⟨xHat, hxHat, hx_in⟩ yHat hyHat
  rw [mem_shiftArgOp_iff] at hxHat hyHat; rw [← add_sub_add_right_eq_sub y x z] at hx_in ⊢
  exact hT ⟨xHat, hxHat, hx_in⟩ hyHat

/-- `ofFun F` is set-valued pseudo-monotone iff $F$ is pseudo-monotone on `Set.univ`. -/
theorem isSetPseudoMonotone_ofFun_iff {F : H → H} :
    IsSetPseudoMonotone (ofFun F) ↔ GameTheory.IsPseudoMonotoneOperatorOn Set.univ F := by
  simp only [isSetPseudoMonotone_iff, mem_ofFun_iff, exists_eq_left, forall_eq,
    GameTheory.isPseudoMonotoneOperatorOn_iff, Set.mem_univ, forall_const]

/-- If $F : H \to H$ is pseudo-monotone on $D \subseteq H$, then $F + N_D$ is set-valued
pseudo-monotone on $H$. -/
theorem isSetPseudoMonotone_opAdd_convexNormalCone_of_isPseudoMonotoneOperatorOn {D : Set H}
    {F : H → H} (hF : GameTheory.IsPseudoMonotoneOperatorOn D F) :
    IsSetPseudoMonotone (opAdd (ofFun F) (VariationalAnalysis.convexNormalCone D)) := by
  rintro x y ⟨_, ⟨u, hu, nx, hnx, rfl⟩, hx_in⟩ _ ⟨v, hv, ny, hny, rfl⟩
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hnx hny
  have hFx_nn : 0 ≤ ⟪F x, y - x⟫_ℝ := by rw [inner_add_left] at hx_in; linarith [hnx.2 y hny.1]
  have hFy_nn := (GameTheory.isPseudoMonotoneOperatorOn_iff.mp hF) x hnx.1 y hny.1 hFx_nn
  have hny_nn : 0 ≤ ⟪ny, y - x⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]; linarith [hny.2 x hnx.1]
  rw [inner_add_left]; exact add_nonneg hFy_nn hny_nn

/-- The $\rho$-weak Minty inequality $-\rho \|\hat{w}\|^2 \le \langle \hat{w}, w - z \rangle$ on
$Z \subseteq H$ for $(w, \hat{w}) \in \mathrm{gra}(T)$. -/
def SatisfiesWeakMintyOn (ρ : ℝ) (Z : Set H) (T : H → Set H) : Prop :=
  ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → -ρ * ‖wHat‖ ^ 2 ≤ ⟪wHat, w - z⟫_ℝ

theorem satisfiesWeakMintyOn_def (ρ : ℝ) (Z : Set H) (T : H → Set H) :
    SatisfiesWeakMintyOn ρ Z T ↔
      ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → -ρ * ‖wHat‖ ^ 2 ≤ ⟪wHat, w - z⟫_ℝ := Iff.rfl

@[simp, grind =] theorem satisfiesWeakMintyOn_iff {ρ : ℝ} {Z : Set H} {T : H → Set H} :
    SatisfiesWeakMintyOn ρ Z T ↔
      ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → -ρ * ‖wHat‖ ^ 2 ≤ ⟪wHat, w - z⟫_ℝ := Iff.rfl

/-- Every set-valued pseudo-monotone operator satisfies $0$-weak Minty on $\mathrm{zer}(T)$. -/
theorem IsSetPseudoMonotone.satisfiesWeakMintyOn_zeroSet {T : H → Set H}
    (hT : IsSetPseudoMonotone T) : SatisfiesWeakMintyOn 0 (zeroSet T) T :=
  fun _ hz _ _ hwHat ↦ by simpa using hT ⟨0, mem_zeroSet_iff.mp hz, by simp⟩ hwHat

/-- Every set-valued monotone operator satisfies $0$-weak Minty on $\mathrm{zer}(T)$. -/
theorem IsSetMonotone.satisfiesWeakMintyOn_zeroSet {T : H → Set H} (hT : IsSetMonotone T) :
    SatisfiesWeakMintyOn 0 (zeroSet T) T := hT.isSetPseudoMonotone.satisfiesWeakMintyOn_zeroSet

/-- Monotonicity of `SatisfiesWeakMintyOn` in $\rho$. -/
theorem SatisfiesWeakMintyOn.mono_rho {ρ₁ ρ₂ : ℝ} {Z : Set H} {T : H → Set H}
    (h : SatisfiesWeakMintyOn ρ₁ Z T) (hρ : ρ₁ ≤ ρ₂) : SatisfiesWeakMintyOn ρ₂ Z T :=
  fun _ hz _ _ hwHat ↦
    (mul_le_mul_of_nonneg_right (neg_le_neg hρ) (sq_nonneg _)).trans (h hz hwHat)

/-- Restricting the reference set $Z$ preserves `SatisfiesWeakMintyOn`. -/
theorem SatisfiesWeakMintyOn.mono_set {ρ : ℝ} {Z₁ Z₂ : Set H} {T : H → Set H}
    (h : SatisfiesWeakMintyOn ρ Z₂ T) (hZ : Z₁ ⊆ Z₂) : SatisfiesWeakMintyOn ρ Z₁ T :=
  fun _ hz ↦ h (hZ hz)

/-- $(q, \nu)$-power-uniform monotonicity ($q \ge 1$, $\nu > 0$):
$(\nu / 2) \|x - y\|^q \le \langle \hat{x} - \hat{y}, x - y \rangle$ on $\mathrm{gra}(T)$. -/
def IsPowerUniformlyMonotone (q ν : ℝ) (T : H → Set H) : Prop :=
  1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄, xHat ∈ T x → yHat ∈ T y →
    (ν / 2) * ‖x - y‖ ^ q ≤ ⟪xHat - yHat, x - y⟫_ℝ

theorem isPowerUniformlyMonotone_def (q ν : ℝ) (T : H → Set H) :
    IsPowerUniformlyMonotone q ν T ↔ 1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄,
      xHat ∈ T x → yHat ∈ T y → (ν / 2) * ‖x - y‖ ^ q ≤ ⟪xHat - yHat, x - y⟫_ℝ := Iff.rfl

@[simp, grind =] theorem isPowerUniformlyMonotone_iff {q ν : ℝ} {T : H → Set H} :
    IsPowerUniformlyMonotone q ν T ↔ 1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄,
      xHat ∈ T x → yHat ∈ T y → (ν / 2) * ‖x - y‖ ^ q ≤ ⟪xHat - yHat, x - y⟫_ℝ := Iff.rfl

/-- $(q, \nu)$-power-uniform pseudo-monotonicity ($q \ge 1$, $\nu > 0$):
$\langle \hat{x}, y - x \rangle \ge 0 \implies (\nu / 2) \|x - y\|^q \le \langle \hat{y}, y - x
\rangle$ on $\mathrm{gra}(T)$. -/
def IsPowerUniformlyPseudoMonotone (q ν : ℝ) (T : H → Set H) : Prop :=
  1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄, xHat ∈ T x → yHat ∈ T y →
    0 ≤ ⟪xHat, y - x⟫_ℝ → (ν / 2) * ‖x - y‖ ^ q ≤ ⟪yHat, y - x⟫_ℝ

theorem isPowerUniformlyPseudoMonotone_def (q ν : ℝ) (T : H → Set H) :
    IsPowerUniformlyPseudoMonotone q ν T ↔ 1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄,
      xHat ∈ T x → yHat ∈ T y → 0 ≤ ⟪xHat, y - x⟫_ℝ → (ν / 2) * ‖x - y‖ ^ q ≤ ⟪yHat, y - x⟫_ℝ :=
  Iff.rfl

@[simp, grind =] theorem isPowerUniformlyPseudoMonotone_iff {q ν : ℝ} {T : H → Set H} :
    IsPowerUniformlyPseudoMonotone q ν T ↔ 1 ≤ q ∧ 0 < ν ∧ ∀ ⦃x y xHat yHat : H⦄,
      xHat ∈ T x → yHat ∈ T y → 0 ≤ ⟪xHat, y - x⟫_ℝ → (ν / 2) * ‖x - y‖ ^ q ≤ ⟪yHat, y - x⟫_ℝ :=
  Iff.rfl

/-- Every $(q, \nu)$-power-uniformly monotone operator is set-valued monotone. -/
theorem IsPowerUniformlyMonotone.isSetMonotone {q ν : ℝ} {T : H → Set H}
    (hT : IsPowerUniformlyMonotone q ν T) : IsSetMonotone T := fun _ _ _ _ hu hv ↦ by
  rw [real_inner_comm]
  exact (mul_nonneg (half_pos hT.2.1).le (Real.rpow_nonneg (norm_nonneg _) q)).trans (hT.2.2 hu hv)

/-- $(q, \nu)$-power-uniform monotonicity implies $(q, \nu)$-power-uniform pseudo-monotonicity. -/
theorem IsPowerUniformlyMonotone.isPowerUniformlyPseudoMonotone {q ν : ℝ} {T : H → Set H}
    (hT : IsPowerUniformlyMonotone q ν T) : IsPowerUniformlyPseudoMonotone q ν T := by
  refine ⟨hT.1, hT.2.1, fun x y xHat yHat hxHat hyHat hx_in ↦ ?_⟩
  have hmono := hT.2.2 hyHat hxHat; rw [norm_sub_rev, inner_sub_left] at hmono; linarith

/-- Every $(q, \nu)$-power-uniformly pseudo-monotone operator is set-valued pseudo-monotone. -/
theorem IsPowerUniformlyPseudoMonotone.isSetPseudoMonotone {q ν : ℝ} {T : H → Set H}
    (hT : IsPowerUniformlyPseudoMonotone q ν T) : IsSetPseudoMonotone T :=
  fun _ _ ⟨_, hxHat, hx_in⟩ _ hyHat ↦
    (mul_nonneg (half_pos hT.2.1).le (Real.rpow_nonneg (norm_nonneg _) q)).trans
      (hT.2.2 hxHat hyHat hx_in)

/-- For $\nu > 0$, $(2, \nu)$-power-uniform monotonicity coincides with $(\nu / 2)$-strong
monotonicity. -/
theorem isPowerUniformlyMonotone_two_iff_isSetStronglyMonotone {ν : ℝ} (hν : 0 < ν)
    {T : H → Set H} : IsPowerUniformlyMonotone 2 ν T ↔ IsSetStronglyMonotone (ν / 2) T := by
  simp only [isPowerUniformlyMonotone_iff, isSetStronglyMonotone_iff, hν, true_and,
    show (1 : ℝ) ≤ 2 by norm_num, Real.rpow_two]
  exact forall₄_congr fun _ _ _ _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
    rw [real_inner_comm]

/-- **Zălinescu's power-uniform subdifferential bridge** for modulus $t \mapsto (\nu / 4)|t|^q$. -/
theorem isPowerUniformlyMonotone_subdifferential_of_isUniformlyConvexWith_rpow {q ν : ℝ}
    (hq : 1 ≤ q) (hν : 0 < ν) {f : H → EReal}
    (huc : VariationalAnalysis.IsUniformlyConvexWith
      (fun t ↦ ENNReal.ofReal ((ν / 4) * |t| ^ q)) f) :
    IsPowerUniformlyMonotone q ν (TauCeti.subdifferential (innerₗ H) f) := by
  refine ⟨hq, hν, fun x y xHat yHat hxHat hyHat ↦ ?_⟩
  have hmod := VariationalAnalysis.isMonotoneWithModulus_subdifferential_of_isUniformlyConvexWith
    huc hxHat hyHat
  dsimp only at hmod
  have hnn := mul_nonneg (half_pos hν).le (Real.rpow_nonneg (norm_nonneg (x - y)) q)
  have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal ((ν / 4) * |‖x - y‖| ^ q) =
      ENNReal.ofReal ((ν / 2) * ‖x - y‖ ^ q) := by
    rw [abs_of_nonneg (norm_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two,
      show 2 * ((ν / 4) * ‖x - y‖ ^ q) = (ν / 2) * ‖x - y‖ ^ q by ring]
  rwa [h2eq, EReal.coe_ennreal_ofReal, max_eq_left hnn, EReal.coe_le_coe_iff,
    real_inner_comm] at hmod

/-- $(q, \nu)$-star-power monotonicity on $Z \subseteq H$:
$\nu \|w - z\|^q \le \langle \hat{w}, w - z \rangle$ for $z \in Z$ and $(w, \hat{w}) \in
\mathrm{gra}(T)$. -/
def SatisfiesStarPowerMonotoneOn (q ν : ℝ) (Z : Set H) (T : H → Set H) : Prop :=
  1 ≤ q ∧ 0 < ν ∧ ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → ν * ‖w - z‖ ^ q ≤ ⟪wHat, w - z⟫_ℝ

theorem satisfiesStarPowerMonotoneOn_def (q ν : ℝ) (Z : Set H) (T : H → Set H) :
    SatisfiesStarPowerMonotoneOn q ν Z T ↔ 1 ≤ q ∧ 0 < ν ∧
      ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → ν * ‖w - z‖ ^ q ≤ ⟪wHat, w - z⟫_ℝ := Iff.rfl

@[simp, grind =] theorem satisfiesStarPowerMonotoneOn_iff {q ν : ℝ} {Z : Set H} {T : H → Set H} :
    SatisfiesStarPowerMonotoneOn q ν Z T ↔ 1 ≤ q ∧ 0 < ν ∧
      ∀ ⦃z : H⦄, z ∈ Z → ∀ ⦃w wHat : H⦄, wHat ∈ T w → ν * ‖w - z‖ ^ q ≤ ⟪wHat, w - z⟫_ℝ := Iff.rfl

/-- Decreasing the positive modulus $\nu$ preserves `SatisfiesStarPowerMonotoneOn`. -/
theorem SatisfiesStarPowerMonotoneOn.mono_nu {q ν₁ ν₂ : ℝ} {Z : Set H} {T : H → Set H}
    (h : SatisfiesStarPowerMonotoneOn q ν₂ Z T) (hν₁ : 0 < ν₁) (hν : ν₁ ≤ ν₂) :
    SatisfiesStarPowerMonotoneOn q ν₁ Z T :=
  ⟨h.1, hν₁, fun _ hz _ _ hwHat ↦
    (mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg (norm_nonneg _) q)).trans (h.2.2 hz hwHat)⟩

/-- Restricting the anchor set $Z$ preserves `SatisfiesStarPowerMonotoneOn`. -/
theorem SatisfiesStarPowerMonotoneOn.mono_set {q ν : ℝ} {Z₁ Z₂ : Set H} {T : H → Set H}
    (h : SatisfiesStarPowerMonotoneOn q ν Z₂ T) (hZ : Z₁ ⊆ Z₂) :
    SatisfiesStarPowerMonotoneOn q ν Z₁ T := ⟨h.1, h.2.1, fun _ hz ↦ h.2.2 (hZ hz)⟩

/-- $(q, \nu)$-power-uniform pseudo-monotonicity implies $(q, \nu / 2)$-star-power monotonicity on
$\mathrm{zer}(T)$. -/
theorem IsPowerUniformlyPseudoMonotone.satisfiesStarPowerMonotoneOn_zeroSet {q ν : ℝ}
    {T : H → Set H} (hT : IsPowerUniformlyPseudoMonotone q ν T) :
    SatisfiesStarPowerMonotoneOn q (ν / 2) (zeroSet T) T :=
  ⟨hT.1, half_pos hT.2.1, fun _ hz _ _ hwHat ↦ by
    rw [norm_sub_rev]; exact hT.2.2 (mem_zeroSet_iff.mp hz) hwHat (by simp)⟩

/-- Star-power monotonicity on $Z$ implies $0$-weak Minty on $Z$. -/
theorem SatisfiesStarPowerMonotoneOn.satisfiesWeakMintyOn_zero {q ν : ℝ} {Z : Set H}
    {T : H → Set H} (h : SatisfiesStarPowerMonotoneOn q ν Z T) : SatisfiesWeakMintyOn 0 Z T :=
  fun _ hz _ _ hwHat ↦ by
    simpa using (mul_nonneg h.2.1.le (Real.rpow_nonneg (norm_nonneg _) q)).trans (h.2.2 hz hwHat)

/-- Star-power monotonicity on $\mathrm{zer}(T)$ forces $\mathrm{zer}(T)$ to be a subsingleton. -/
theorem SatisfiesStarPowerMonotoneOn.subsingleton_zeroSet {q ν : ℝ} {T : H → Set H}
    (h : SatisfiesStarPowerMonotoneOn q ν (zeroSet T) T) : (zeroSet T).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂; by_contra hne
  have hle : ν * ‖z₂ - z₁‖ ^ q ≤ 0 := by simpa using h.2.2 hz₁ (mem_zeroSet_iff.mp hz₂)
  linarith [mul_pos h.2.1 (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hne)) q)]

/-- Every $(q, \nu)$-power-uniformly pseudo-monotone operator has at most one zero. -/
theorem IsPowerUniformlyPseudoMonotone.subsingleton_zeroSet {q ν : ℝ} {T : H → Set H}
    (hT : IsPowerUniformlyPseudoMonotone q ν T) : (zeroSet T).Subsingleton :=
  hT.satisfiesStarPowerMonotoneOn_zeroSet.subsingleton_zeroSet
end SetGeneralizedMonotonicity

/-! ### Differentiable Pseudo-Convexity, Karamardian–Schaible, and Borwein–Lewis Ratios -/
section PseudoConvexity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $f : H \to \mathbb{R}$ is *pseudo-convex with gradient `grad`* on $Z \subseteq H$ if $f$ has
Fréchet derivative $\langle \mathrm{grad}(x), \cdot \rangle$ on $Z$ and
$\langle \mathrm{grad}(x), w - x \rangle \ge 0 \implies f(x) \le f(w)$ for all $x, w \in Z$. -/
def IsPseudoConvexWithGradOn (f : H → ℝ) (grad : H → H) (Z : Set H) : Prop :=
  (∀ x ∈ Z, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
    ∀ ⦃x : H⦄, x ∈ Z → ∀ ⦃w : H⦄, w ∈ Z → 0 ≤ ⟪grad x, w - x⟫_ℝ → f x ≤ f w

theorem isPseudoConvexWithGradOn_def (f : H → ℝ) (grad : H → H) (Z : Set H) :
    IsPseudoConvexWithGradOn f grad Z ↔ (∀ x ∈ Z, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
      ∀ ⦃x : H⦄, x ∈ Z → ∀ ⦃w : H⦄, w ∈ Z → 0 ≤ ⟪grad x, w - x⟫_ℝ → f x ≤ f w := Iff.rfl

@[simp, grind =] theorem isPseudoConvexWithGradOn_iff {f : H → ℝ} {grad : H → H} {Z : Set H} :
    IsPseudoConvexWithGradOn f grad Z ↔ (∀ x ∈ Z, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
      ∀ ⦃x : H⦄, x ∈ Z → ∀ ⦃w : H⦄, w ∈ Z → 0 ≤ ⟪grad x, w - x⟫_ℝ → f x ≤ f w := Iff.rfl

/-- Pseudo-convexity with gradient passes to subsets. -/
theorem IsPseudoConvexWithGradOn.subset {f : H → ℝ} {grad : H → H} {Z Z' : Set H}
    (hf : IsPseudoConvexWithGradOn f grad Z) (hsub : Z' ⊆ Z) : IsPseudoConvexWithGradOn f grad Z' :=
  ⟨fun x hx ↦ hf.1 x (hsub hx), fun _ hx _ hw ↦ hf.2 (hsub hx) (hsub hw)⟩

private lemma convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {f : E → ℝ} {L : E →L[ℝ] ℝ} {x w : E}
    (hf : ConvexOn ℝ Z f) (hx : x ∈ Z) (hw : w ∈ Z) (hderiv : HasFDerivAt f L x) :
    f x + L (w - x) ≤ f w := by
  have hseg : HasDerivAt (fun t : ℝ ↦ x + t • (w - x)) (w - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (w - x))) (L (w - x)) 0 := by
    simpa [Function.comp_def] using hderiv.comp_hasDerivAt_of_eq (0 : ℝ) hseg (by simp)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (w - x)) - f x)) (𝓝[>] 0) (𝓝 (L (w - x))) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left (nhdsGT_le_nhdsNE 0)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • (w - x)) - f x) ≤ f w - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcvx := hf.2 hx hw (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcvx
    rw [show x + t • (w - x) = (1 - t) • x + t • w by module, inv_mul_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto hlim hle]

/-- Every convex function on $Z$ with Fréchet gradient `grad` on $Z$ is pseudo-convex on $Z$. -/
theorem IsPseudoConvexWithGradOn.of_convexOn {f : H → ℝ} {grad : H → H} {Z : Set H}
    (hf : ConvexOn ℝ Z f) (hderiv : ∀ x ∈ Z, HasFDerivAt f (innerSL ℝ (grad x)) x) :
    IsPseudoConvexWithGradOn f grad Z := by
  refine ⟨hderiv, fun x hx w hw hpos ↦ ?_⟩
  have hsub := convexOn_add_fderiv_le hf hx hw (hderiv x hx)
  simp only [innerSL_apply_apply] at hsub; linarith

/-- Any variational-inequality solution $x \in Z$ globally minimizes a pseudo-convex $f$ on $Z$. -/
theorem IsPseudoConvexWithGradOn.isMinOn_of_variational_ineq {f : H → ℝ} {grad : H → H}
    {Z : Set H} (hf : IsPseudoConvexWithGradOn f grad Z) {x : H} (hx : x ∈ Z)
    (hvi : ∀ w ∈ Z, 0 ≤ ⟪grad x, w - x⟫_ℝ) : IsMinOn f Z x := fun w hw ↦ hf.2 hx hw (hvi w hw)

/-- Any stationary point $x \in Z$ ($\mathrm{grad}(x) = 0$) globally minimizes $f$ on $Z$. -/
theorem IsPseudoConvexWithGradOn.isMinOn_of_grad_eq_zero {f : H → ℝ} {grad : H → H}
    {Z : Set H} (hf : IsPseudoConvexWithGradOn f grad Z) {x : H} (hx : x ∈ Z)
    (h0 : grad x = 0) : IsMinOn f Z x := hf.isMinOn_of_variational_ineq hx fun _ _ ↦ by simp [h0]

/-- **Karamardian–Schaible theorem**: if $D \subseteq H$ is convex and $f$ is pseudo-convex with
gradient `grad` on $D$, then `grad` is pseudo-monotone on $D$. -/
theorem IsPseudoConvexWithGradOn.isPseudoMonotoneOperatorOn {f : H → ℝ} {grad : H → H}
    {D : Set H} (hD : Convex ℝ D) (hf : IsPseudoConvexWithGradOn f grad D) :
    GameTheory.IsPseudoMonotoneOperatorOn D grad := by
  rw [GameTheory.isPseudoMonotoneOperatorOn_iff]; intro x hx w hw hxw
  have hfxw : f x ≤ f w := hf.2 hx hw hxw
  by_contra! hlt
  let z : ℝ → H := fun t ↦ w + t • (x - w)
  let g : ℝ → ℝ := fun t ↦ f (z t)
  have hz_mem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ D := fun t ht ↦ by
    rw [show z t = (1 - t) • w + t • x by dsimp only [z]; module]
    exact hD hw hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g ⟪grad (z t), x - w⟫_ℝ t := fun t ht ↦ by
    have hz_d : HasDerivAt z (x - w) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (x - w)).const_add w
    simpa [g, Function.comp_def, innerSL_apply_apply] using
      (hf.1 (z t) (hz_mem t ht)).comp_hasDerivAt t hz_d
  have hg0_deriv : 0 < ⟪grad w, x - w⟫_ℝ := by
    rw [show x - w = -(w - x) by abel, inner_neg_right]; linarith
  have hg0_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 ⟪grad w, x - w⟫_ℝ) := by
    have hd0 : HasDerivAt g ⟪grad w, x - w⟫_ℝ 0 := by
      simpa [z] using hg_deriv 0 ⟨le_rfl, zero_le_one⟩
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsGT_le_nhdsNE 0)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 ∧ 0 < t⁻¹ * (g t - g 0) :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (hg0_slope.eventually (Ioi_mem_nhds hg0_deriv))
  obtain ⟨t₁, ht₁_Ioo, ht₁_pos⟩ := hev.exists
  have hg_t₁ : g 0 < g t₁ := by
    have hmul := mul_pos ht₁_Ioo.1 ht₁_pos
    rw [mul_inv_cancel_left₀ ht₁_Ioo.1.ne'] at hmul; linarith
  obtain ⟨tStar, htStar_Icc, htStar_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg0_lt_max : g 0 < g tStar := hg_t₁.trans_le (htStar_max ⟨ht₁_Ioo.1.le, ht₁_Ioo.2.le⟩)
  have hg1_le_g0 : g 1 ≤ g 0 := by simpa [g, z] using hfxw
  have htStar_Ioo : tStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne htStar_Icc.1 (by rintro rfl; exact lt_irrefl _ hg0_lt_max),
      lt_of_le_of_ne htStar_Icc.2 (by rintro rfl; exact not_lt_of_ge hg1_le_g0 hg0_lt_max)⟩
  have hloc : IsLocalMax g tStar :=
    (htStar_max.of_subset Ioo_subset_Icc_self).isLocalMax (Ioo_mem_nhds htStar_Ioo.1 htStar_Ioo.2)
  have hgrad_zero : ⟪grad (z tStar), x - w⟫_ℝ = 0 :=
    IsLocalMax.hasDerivAt_eq_zero hloc (hg_deriv tStar htStar_Icc)
  have hw_sub : ⟪grad (z tStar), w - z tStar⟫_ℝ = 0 := by
    rw [show w - z tStar = (-tStar) • (x - w) by dsimp only [z]; module,
      real_inner_smul_right, hgrad_zero, mul_zero]
  exact not_lt_of_ge (by simpa [g, z] using hf.2 (hz_mem tStar htStar_Icc) hw hw_sub.symm.le)
    hg0_lt_max

/-- **Karamardian–Schaible normal-cone corollary** for $\mathrm{grad} + N_D$ on convex $D$. -/
theorem IsPseudoConvexWithGradOn.isSetPseudoMonotone_opAdd_convexNormalCone {f : H → ℝ}
    {grad : H → H} {D : Set H} (hD : Convex ℝ D) (hf : IsPseudoConvexWithGradOn f grad D) :
    IsSetPseudoMonotone (opAdd (ofFun grad) (VariationalAnalysis.convexNormalCone D)) :=
  isSetPseudoMonotone_opAdd_convexNormalCone_of_isPseudoMonotoneOperatorOn
    (hf.isPseudoMonotoneOperatorOn hD)

/-- Global Karamardian–Schaible specialization on `Set.univ`. -/
theorem IsPseudoConvexWithGradOn.isSetPseudoMonotone_ofFun {f : H → ℝ} {grad : H → H}
    (hf : IsPseudoConvexWithGradOn f grad Set.univ) : IsSetPseudoMonotone (ofFun grad) :=
  isSetPseudoMonotone_ofFun_iff.mpr (hf.isPseudoMonotoneOperatorOn convex_univ)

private lemma hasFDerivAt_div_innerSL {g h : H → ℝ} {g' h' x : H}
    (hg : HasFDerivAt g (innerSL ℝ g') x) (hh : HasFDerivAt h (innerSL ℝ h') x) (hhx : h x ≠ 0) :
    HasFDerivAt (fun y ↦ g y / h y) (innerSL ℝ ((h x ^ 2)⁻¹ • (h x • g' - g x • h'))) x := by
  simp_rw [div_eq_mul_inv]
  refine (hg.mul ((hasDerivAt_inv hhx).comp_hasFDerivAt x hh)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, Function.comp_apply, innerSL_apply_apply,
    real_inner_smul_left, inner_sub_left, smul_eq_mul]; field_simp [hhx]; ring

/-- **Borwein–Lewis fractional pseudo-convexity (nonnegative convex over positive concave)**. -/
theorem isPseudoConvexWithGradOn_div_of_convexOn_concaveOn {X Z : Set H} {g h : H → ℝ}
    {gradG gradH : H → H} (hZX : Z ⊆ X) (hg : ConvexOn ℝ X g) (hh : ConcaveOn ℝ X h)
    (hg_nonneg : ∀ x ∈ X, 0 ≤ g x) (hh_pos : ∀ x ∈ X, 0 < h x)
    (hg_deriv : ∀ x ∈ X, HasFDerivAt g (innerSL ℝ (gradG x)) x)
    (hh_deriv : ∀ x ∈ X, HasFDerivAt h (innerSL ℝ (gradH x)) x) :
    IsPseudoConvexWithGradOn (fun x ↦ g x / h x)
      (fun x ↦ (h x ^ 2)⁻¹ • (h x • gradG x - g x • gradH x)) Z := by
  refine ⟨fun x hx ↦ hasFDerivAt_div_innerSL (hg_deriv x (hZX hx)) (hh_deriv x (hZX hx))
    (hh_pos x (hZX hx)).ne', fun x hx w hw hdir ↦ ?_⟩
  have hxX := hZX hx; have hwX := hZX hw; have hhx := hh_pos x hxX; have hhw := hh_pos w hwX
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hdir
  have hnum_nn := nonneg_of_mul_nonneg_right hdir (inv_pos.mpr (sq_pos_of_pos hhx))
  have hg_sub := convexOn_add_fderiv_le hg hxX hwX (hg_deriv x hxX)
  have hh_sup : h w ≤ h x + ⟪gradH x, w - x⟫_ℝ := by
    have hneg := convexOn_add_fderiv_le hh.neg hxX hwX (hh_deriv x hxX).neg
    simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply] at hneg; linarith
  simp only [innerSL_apply_apply] at hg_sub
  have hmul_g := mul_le_mul_of_nonneg_left (by linarith : ⟪gradG x, w - x⟫_ℝ ≤ g w - g x) hhx.le
  have hmul_h := mul_le_mul_of_nonneg_left (by linarith : h w - h x ≤ ⟪gradH x, w - x⟫_ℝ)
    (hg_nonneg x hxX)
  rw [div_le_div_iff₀ hhx hhw]; nlinarith

/-- **Borwein–Lewis fractional pseudo-convexity (sign-free convex over positive affine)**. -/
theorem isPseudoConvexWithGradOn_div_affine_of_convexOn {X Z : Set H} {g : H → ℝ} {gradG : H → H}
    {d : H} {d₀ : ℝ} (hZX : Z ⊆ X) (hg : ConvexOn ℝ X g) (hd_pos : ∀ x ∈ X, 0 < ⟪d, x⟫_ℝ + d₀)
    (hg_deriv : ∀ x ∈ X, HasFDerivAt g (innerSL ℝ (gradG x)) x) :
    IsPseudoConvexWithGradOn (fun x ↦ g x / (⟪d, x⟫_ℝ + d₀))
      (fun x ↦ ((⟪d, x⟫_ℝ + d₀) ^ 2)⁻¹ • ((⟪d, x⟫_ℝ + d₀) • gradG x - g x • d)) Z := by
  have haff_deriv : ∀ x : H, HasFDerivAt (fun y ↦ ⟪d, y⟫_ℝ + d₀) (innerSL ℝ d) x :=
    fun _ ↦ by simpa using (innerSL ℝ d).hasFDerivAt.add_const d₀
  refine ⟨fun x hx ↦ hasFDerivAt_div_innerSL (hg_deriv x (hZX hx)) (haff_deriv x)
    (hd_pos x (hZX hx)).ne', fun x hx w hw hdir ↦ ?_⟩
  have hxX := hZX hx; have hwX := hZX hw
  set hx_val : ℝ := ⟪d, x⟫_ℝ + d₀; set hw_val : ℝ := ⟪d, w⟫_ℝ + d₀
  have hhx : 0 < hx_val := hd_pos x hxX; have hhw : 0 < hw_val := hd_pos w hwX
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hdir
  have hnum_nn := nonneg_of_mul_nonneg_right hdir (inv_pos.mpr (sq_pos_of_pos hhx))
  have hg_sub := convexOn_add_fderiv_le hg hxX hwX (hg_deriv x hxX)
  simp only [innerSL_apply_apply] at hg_sub
  have haff_diff : hw_val - hx_val = ⟪d, w - x⟫_ℝ := by
    dsimp only [hw_val, hx_val]; rw [inner_sub_right]; ring
  have hmul_g := mul_le_mul_of_nonneg_left (by linarith : ⟪gradG x, w - x⟫_ℝ ≤ g w - g x) hhx.le
  rw [div_le_div_iff₀ hhx hhw]; nlinarith [congrArg (g x * ·) haff_diff]
end PseudoConvexity

/-! ### Domain-Lipschitz Composite Subdifferential and Resolvent-Projection Linear Growth -/
section DomainLipschitzExtension
section ExtensionDefs
variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Pasch–Hausdorff Lipschitz extension
$\tilde{r}(y) := \inf_{w \in \mathrm{dom}(h_2)} \bigl(\mathrm{toReal}(h_2(w)) + L_h \|y - w\|\bigr)$
of $h_2 : E \to \overline{\mathbb{R}}$. -/
noncomputable def domainLipschitzExt (Lh : ℝ) (h₂ : E → EReal) (y : E) : ℝ :=
  sInf ((fun w ↦ (h₂ w).toReal + Lh * ‖y - w‖) '' {w | h₂ w ≠ ⊤})

theorem domainLipschitzExt_def (Lh : ℝ) (h₂ : E → EReal) (y : E) :
    domainLipschitzExt Lh h₂ y =
      sInf ((fun w ↦ (h₂ w).toReal + Lh * ‖y - w‖) '' {w | h₂ w ≠ ⊤}) := rfl

@[simp, grind =] theorem domainLipschitzExt_apply (Lh : ℝ) (h₂ : E → EReal) (y : E) :
    domainLipschitzExt Lh h₂ y =
      sInf ((fun w ↦ (h₂ w).toReal + Lh * ‖y - w‖) '' {w | h₂ w ≠ ⊤}) := rfl

private lemma bddBelow_domainLipschitzExt_image {Lh : ℝ} {h₂ : E → EReal} (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    {w₀ : E} (hw₀ : h₂ w₀ ≠ ⊤) (y : E) :
    BddBelow ((fun w ↦ (h₂ w).toReal + Lh * ‖y - w‖) '' {w | h₂ w ≠ ⊤}) := by
  refine ⟨(h₂ w₀).toReal - Lh * ‖y - w₀‖, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  have hdiff := (le_abs_self _).trans (hlip w₀ w hw₀ hw)
  linarith [mul_le_mul_of_nonneg_left
    (by simpa [norm_sub_rev w₀ y] using norm_sub_le_norm_sub_add_norm_sub w₀ y w) hLh_nn]

/-- On every $y$ with $h_2(y) \neq \top$, `domainLipschitzExt Lh h₂ y = (h₂ y).toReal`. -/
theorem domainLipschitzExt_eq_toReal {Lh : ℝ} {h₂ : E → EReal} (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    {y : E} (hy : h₂ y ≠ ⊤) : domainLipschitzExt Lh h₂ y = (h₂ y).toReal := by
  rw [domainLipschitzExt_apply]; refine le_antisymm ?_ (le_csInf ⟨_, y, hy, rfl⟩ ?_)
  · simpa using csInf_le (bddBelow_domainLipschitzExt_image hLh_nn hlip hy y) ⟨y, hy, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩; linarith [(le_abs_self _).trans (hlip y w hy hw)]

/-- `domainLipschitzExt Lh h₂` is globally $L_h$-Lipschitz when $\mathrm{dom}(h_2) \neq \emptyset$
and $h_2$ is $L_h$-Lipschitz on $\mathrm{dom}(h_2)$. -/
theorem abs_domainLipschitzExt_sub_le {Lh : ℝ} {h₂ : E → EReal} (hne : ∃ w₀, h₂ w₀ ≠ ⊤)
    (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    (y₁ y₂ : E) : |domainLipschitzExt Lh h₂ y₁ - domainLipschitzExt Lh h₂ y₂| ≤ Lh * ‖y₁ - y₂‖ := by
  obtain ⟨w₀, hw₀⟩ := hne
  have hsub (u v : E) :
      domainLipschitzExt Lh h₂ u - domainLipschitzExt Lh h₂ v ≤ Lh * ‖u - v‖ := by
    suffices domainLipschitzExt Lh h₂ u - Lh * ‖u - v‖ ≤ domainLipschitzExt Lh h₂ v by linarith
    rw [domainLipschitzExt_apply Lh h₂ v]; refine le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have hu := csInf_le (bddBelow_domainLipschitzExt_image hLh_nn hlip hw₀ u) ⟨w, hw, rfl⟩
    rw [← domainLipschitzExt_apply] at hu
    linarith [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub u v w) hLh_nn]
  exact abs_sub_le_iff.mpr ⟨hsub y₁ y₂, by simpa [norm_sub_rev] using hsub y₂ y₁⟩

/-- `domainLipschitzExt Lh h₂` is convex on `Set.univ` when $\mathrm{dom}(h_2) \neq \emptyset$,
$h_2 \neq \bot$, $h_2$ has convex epigraph, and $h_2$ is $L_h$-Lipschitz on $\mathrm{dom}(h_2)$. -/
theorem convexOn_univ_domainLipschitzExt [NormedSpace ℝ E] {Lh : ℝ} {h₂ : E → EReal}
    (hne : ∃ w₀, h₂ w₀ ≠ ⊤) (hh₂_bot : ∀ y, h₂ y ≠ ⊥)
    (hh₂_conv : Convex ℝ {q : E × ℝ | h₂ q.1 ≤ q.2}) (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    ConvexOn ℝ Set.univ (domainLipschitzExt Lh h₂) := by
  obtain ⟨w₀, hw₀⟩ := hne; refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [add_zero] at hab; subst hab; simp
  have hcs_lin {c A B : ℝ} {y : E} (hc : 0 < c)
      (h : ∀ w, h₂ w ≠ ⊤ → A ≤ c * ((h₂ w).toReal + Lh * ‖y - w‖) + B) :
      A ≤ c * domainLipschitzExt Lh h₂ y + B := by
    suffices c⁻¹ * (A - B) ≤ domainLipschitzExt Lh h₂ y by
      have hm := mul_le_mul_of_nonneg_left this hc.le; rw [mul_inv_cancel_left₀ hc.ne'] at hm
      linarith
    rw [domainLipschitzExt_apply Lh h₂ y]; refine le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; rw [inv_mul_le_iff₀ hc]; linarith [h w hw]
  refine hcs_lin ha_pos fun w₁ hw₁ ↦ ?_
  rw [add_comm (a * _)]; refine hcs_lin hb_pos fun w₂ hw₂ ↦ ?_
  let w := a • w₁ + b • w₂
  have hm {u : E} (hu : h₂ u ≠ ⊤) : (u, (h₂ u).toReal) ∈ {q : E × ℝ | h₂ q.1 ≤ q.2} := by
    simp [EReal.coe_toReal hu (hh₂_bot u)]
  have hw_epi : h₂ w ≤ ((a * (h₂ w₁).toReal + b * (h₂ w₂).toReal : ℝ) : EReal) := by
    simpa [w, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using hh₂_conv (hm hw₁) (hm hw₂) ha hb hab
  have hw_ne_top : h₂ w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
  have hw_real : (h₂ w).toReal ≤ a * (h₂ w₁).toReal + b * (h₂ w₂).toReal := by
    rwa [← EReal.coe_toReal hw_ne_top (hh₂_bot w), EReal.coe_le_coe_iff] at hw_epi
  have hnorm : ‖(a • y₁ + b • y₂) - w‖ ≤ a * ‖y₁ - w₁‖ + b * ‖y₂ - w₂‖ := by
    rw [show (a • y₁ + b • y₂) - w = a • (y₁ - w₁) + b • (y₂ - w₂) by dsimp only [w]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hcs := csInf_le
    (bddBelow_domainLipschitzExt_image hLh_nn hlip hw₀ (a • y₁ + b • y₂)) ⟨w, hw_ne_top, rfl⟩
  rw [← domainLipschitzExt_apply] at hcs; change domainLipschitzExt Lh h₂ (a • y₁ + b • y₂) ≤ _
  linarith [mul_le_mul_of_nonneg_left hnorm hLh_nn]

/-- Pointwise composite objective identity $\iota_D + h_2 \circ L = \iota_D + \tilde{r} \circ L$
when $L(D) \subseteq \mathrm{dom}(h_2)$. -/
theorem indicatorEReal_add_comp_eq_domainLipschitzExt {α : Type*} (D : Set α) (L : α → E)
    {h₂ : E → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ}
    (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    (fun x ↦ indicatorEReal D x + h₂ (L x)) =
      (fun x ↦ indicatorEReal D x + (domainLipschitzExt Lh h₂ (L x) : EReal)) := by
  funext x; by_cases hx : x ∈ D
  · have hLx : h₂ (L x) ≠ ⊤ := hdom ⟨x, hx, rfl⟩
    rw [indicatorEReal_of_mem hx, domainLipschitzExt_eq_toReal hLh_nn hlip hLx,
      EReal.coe_toReal hLx (hh₂_bot (L x))]
  · rw [indicatorEReal_of_notMem hx, EReal.top_add_of_ne_bot (hh₂_bot (L x)),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
end ExtensionDefs

section CompositeSubdifferentialCalculus
private lemma convex_epigraph_indicatorEReal {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {D : Set H} (hD : Convex ℝ D) : Convex ℝ {p : H × ℝ | indicatorEReal D p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hmem {z : H} {r : ℝ} (hr : indicatorEReal D z ≤ r) : z ∈ D := by
    by_contra hnot; rw [indicatorEReal_of_notMem hnot] at hr
    exact EReal.coe_ne_top r (top_le_iff.mp hr)
  have hx₁ := hmem h₁; have hx₂ := hmem h₂
  rw [indicatorEReal_of_mem hx₁, EReal.coe_nonneg] at h₁
  rw [indicatorEReal_of_mem hx₂, EReal.coe_nonneg] at h₂
  rw [indicatorEReal_of_mem (hD hx₁ hx₂ ha hb hab), EReal.coe_nonneg]
  exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

private lemma indicatorEReal_ne_bot {α : Type*} (D : Set α) (x : α) :
    indicatorEReal D x ≠ ⊥ := by by_cases hx : x ∈ D <;> simp [hx]

private lemma convex_epigraph_coe_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r : E → ℝ} (hr : ConvexOn ℝ Set.univ r) : Convex ℝ {q : E × ℝ | (r q.1 : EReal) ≤ q.2} := by
  rintro ⟨y₁, s₁⟩ h₁ ⟨y₂, s₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff] at h₁ h₂ ⊢
  have hcvx := hr.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab; simp only [smul_eq_mul] at hcvx
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

private lemma continuous_domainLipschitzExt {E : Type*} [SeminormedAddCommGroup E] {Lh : ℝ}
    {h₂ : E → EReal} (hne : ∃ w₀, h₂ w₀ ≠ ⊤) (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    Continuous (domainLipschitzExt Lh h₂) := by
  refine (LipschitzWith.of_dist_le' (K := Lh) fun y₁ y₂ ↦ ?_).continuous
  simpa [Real.dist_eq, dist_eq_norm] using abs_domainLipschitzExt_sub_le hne hLh_nn hlip y₁ y₂

private lemma eventually_domainLipschitzExt_le_on_ball {E : Type*} [NormedAddCommGroup E] {Lh : ℝ}
    {h₂ : E → EReal} (hw₀ : ∃ w₀, h₂ w₀ ≠ ⊤) (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    (y₀ : E) : ∀ᶠ w in 𝓝 y₀,
      (domainLipschitzExt Lh h₂ w : EReal) ≤ ((domainLipschitzExt Lh h₂ y₀ + Lh : ℝ) : EReal) := by
  filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with w hw
  rw [EReal.coe_le_coe_iff]
  have habs := abs_domainLipschitzExt_sub_le hw₀ hLh_nn hlip w y₀
  have hdist : ‖w - y₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le
  linarith [(abs_le.mp habs).2, mul_le_mul_of_nonneg_left hdist hLh_nn]

private lemma subdifferential_domainLipschitzExt_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Lh : ℝ} {h₂ : H → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    {y : H} (hy : h₂ y ≠ ⊤) :
    TauCeti.subdifferential (innerₗ H) (fun w ↦ (domainLipschitzExt Lh h₂ w : EReal)) y ⊆
      TauCeti.subdifferential (innerₗ H) h₂ y := fun v hv ↦ by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hh₂_bot hy).mpr
    fun w hw ↦ ?_
  have h1 := hv w
  rwa [domainLipschitzExt_eq_toReal hLh_nn hlip hy,
    domainLipschitzExt_eq_toReal hLh_nn hlip hw] at h1

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Exact domain-Lipschitz Moreau–Rockafellar composite sum rule**:
$\partial(\iota_D + h_2 \circ L) = N_D + L^* \circ \partial h_2 \circ L$ without interiority. -/
theorem subdifferential_indicatorEReal_add_comp_eq_opAdd {D : Set H₁} (hD_ne : D.Nonempty)
    (hD_conv : Convex ℝ D) (L : H₁ →L[ℝ] H₂) {h₂ : H₂ → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥)
    (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2}) (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ}
    (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    TauCeti.subdifferential (innerₗ H₁) (fun x ↦ indicatorEReal D x + h₂ (L x)) =
      opAdd (VariationalAnalysis.convexNormalCone D)
        (fun x ↦ ContinuousLinearMap.adjoint L ''
          TauCeti.subdifferential (innerₗ H₂) h₂ (L x)) := by
  obtain ⟨x₀, hx₀⟩ := hD_ne
  have hw₀ : ∃ w₀, h₂ w₀ ≠ ⊤ := ⟨L x₀, hdom ⟨x₀, hx₀, rfl⟩⟩
  have hr_conv := convexOn_univ_domainLipschitzExt hw₀ hh₂_bot hh₂_conv hLh_nn hlip
  have hqual : ∃ z₀ : H₁, indicatorEReal D z₀ ≠ ⊤ ∧
      (domainLipschitzExt Lh h₂ (L z₀) : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (L z₀), (domainLipschitzExt Lh h₂ w : EReal) ≤ M :=
    ⟨x₀, by simp [hx₀], EReal.coe_ne_top _, _,
      eventually_domainLipschitzExt_le_on_ball hw₀ hLh_nn hlip (L x₀)⟩
  funext x; apply Set.Subset.antisymm
  · rw [indicatorEReal_add_comp_eq_domainLipschitzExt D L hh₂_bot hdom hLh_nn hlip,
      TauCeti.subdifferential_innerₗ_add_comp_eq L (convex_epigraph_indicatorEReal hD_conv)
        (convex_epigraph_coe_of_convexOn_univ hr_conv) (indicatorEReal_ne_bot D)
        (fun _ ↦ EReal.coe_ne_bot _) hqual x, subdifferential_indicatorEReal_eq_convexNormalCone]
    rintro _ ⟨n, hn, _, ⟨v, hv, rfl⟩, rfl⟩
    have hx := (VariationalAnalysis.mem_convexNormalCone_iff.mp hn).1
    exact ⟨n, hn, ContinuousLinearMap.adjoint L v,
      ⟨v, subdifferential_domainLipschitzExt_subset hh₂_bot hLh_nn hlip (hdom ⟨x, hx, rfl⟩) hv,
        rfl⟩, rfl⟩
  · rintro _ ⟨n, hn, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨hx, hn_in⟩ := VariationalAnalysis.mem_convexNormalCone_iff.mp hn
    have hLx : h₂ (L x) ≠ ⊤ := hdom ⟨x, hx, rfl⟩
    refine (TauCeti.mem_subdifferential_iff (innerₗ H₁)).mpr
      ⟨by rw [indicatorEReal_of_mem hx, zero_add]; exact hh₂_bot (L x),
        by rw [indicatorEReal_of_mem hx, zero_add]; exact hLx, fun z ↦ ?_⟩
    by_cases hz : z ∈ D
    · have hLz : h₂ (L z) ≠ ⊤ := hdom ⟨z, hz, rfl⟩
      rw [indicatorEReal_of_mem hx, indicatorEReal_of_mem hz, zero_add, zero_add,
        ← EReal.coe_toReal hLx (hh₂_bot (L x)), ← EReal.coe_toReal hLz (hh₂_bot (L z)),
        ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, map_sub]
      have hv_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hv hLz
      rw [innerₗ_apply_apply] at hv_le
      have hn_le : ⟪z - x, n⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hn_in z hz
      linarith
    · rw [indicatorEReal_of_notMem hz, EReal.top_add_of_ne_bot (hh₂_bot (L z))]; exact le_top

/-- Maximal monotonicity of $C = N_D + L^* \circ \partial h_2 \circ L$ for nonempty closed convex
$D$ and domain-Lipschitz $h_2$ with $L(D) \subseteq \mathrm{dom}(h_2)$. -/
theorem isMaximalMonotone_convexNormalCone_opAdd_adjoint_subdifferential {D : Set H₁}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (L : H₁ →L[ℝ] H₂)
    {h₂ : H₂ → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2})
    (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ} (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    IsMaximalMonotone (opAdd (VariationalAnalysis.convexNormalCone D)
      (fun x ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L x))) := by
  rw [← subdifferential_indicatorEReal_add_comp_eq_opAdd hD_ne hD_conv L hh₂_bot hh₂_conv
    hdom hLh_nn hlip, indicatorEReal_add_comp_eq_domainLipschitzExt D L hh₂_bot hdom hLh_nn hlip]
  obtain ⟨x₀, hx₀⟩ := hD_ne
  have hw₀ : ∃ w₀, h₂ w₀ ≠ ⊤ := ⟨L x₀, hdom ⟨x₀, hx₀, rfl⟩⟩
  let rTil := domainLipschitzExt Lh h₂
  let φ : H₁ → EReal := fun x ↦ indicatorEReal D x + (rTil (L x) : EReal)
  have hφ_prop : VariationalAnalysis.IsProperPotential φ := ⟨fun z ↦ by
    by_cases hz : z ∈ D <;> simp [φ, hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)],
    x₀, by simp [φ, hx₀]⟩
  have hφ_conv : Convex ℝ {q : H₁ × ℝ | φ q.1 ≤ q.2} := by
    have hr_conv := convexOn_univ_domainLipschitzExt hw₀ hh₂_bot hh₂_conv hLh_nn hlip
    rintro ⟨z₁, s₁⟩ h₁ ⟨z₂, s₂⟩ h₂' a b ha hb hab
    simp only [φ, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂' ⊢
    have hmem {z : H₁} {s : ℝ} (hs : indicatorEReal D z + (rTil (L z) : EReal) ≤ s) : z ∈ D := by
      by_contra hnot
      rw [indicatorEReal_of_notMem hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
      exact EReal.coe_ne_top s (top_le_iff.mp hs)
    have hz₁ := hmem h₁; have hz₂ := hmem h₂'
    rw [indicatorEReal_of_mem hz₁, zero_add, EReal.coe_le_coe_iff] at h₁
    rw [indicatorEReal_of_mem hz₂, zero_add, EReal.coe_le_coe_iff] at h₂'
    rw [indicatorEReal_of_mem (hD_conv hz₁ hz₂ ha hb hab), zero_add, EReal.coe_le_coe_iff,
      map_add, map_smul, map_smul]
    have hcvx := hr_conv.2 (Set.mem_univ (L z₁)) (Set.mem_univ (L z₂)) ha hb hab
    simp only [smul_eq_mul] at hcvx
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂' hb]
  have hφ_lsc : LowerSemicontinuous φ := by
    have hr_cont := (continuous_domainLipschitzExt hw₀ hLh_nn hlip).comp L.continuous
    intro x a ha; induction a with
    | bot => exact Eventually.of_forall fun z ↦ lt_of_le_of_ne bot_le (hφ_prop.ne_bot z).symm
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      by_cases hx : x ∈ D
      · have hr_lt : r < rTil (L x) := EReal.coe_lt_coe_iff.mp <| by
          change (r : EReal) < φ x at ha
          rwa [show φ x = (rTil (L x) : EReal) by simp [φ, hx]] at ha
        filter_upwards [hr_cont.continuousAt.eventually (Ioi_mem_nhds hr_lt)] with z hz
        change (r : EReal) < φ z; by_cases hzD : z ∈ D
        · rw [show φ z = (rTil (L z) : EReal) by simp [φ, hzD]]; exact EReal.coe_lt_coe_iff.mpr hz
        · simp [φ, hzD, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      · filter_upwards [hD_closed.isOpen_compl.mem_nhds hx] with z hzD
        simp [φ, show z ∉ D from hzD, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  exact isMaximalMonotone_subdifferential hφ_prop hφ_conv hφ_lsc

/-- The effective domain of $C = N_D + L^* \circ \partial h_2 \circ L$ equals $D$. -/
theorem effectiveDomain_convexNormalCone_opAdd_adjoint_subdifferential {D : Set H₁}
    (L : H₁ →L[ℝ] H₂) {h₂ : H₂ → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥)
    (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2}) (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ}
    (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖) :
    effectiveDomain (opAdd (VariationalAnalysis.convexNormalCone D)
      (fun x ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L x))) =
      D := by
  ext x; rw [effectiveDomain_opAdd, Set.mem_inter_iff, mem_effectiveDomain_iff,
    mem_effectiveDomain_iff]
  refine ⟨fun ⟨⟨_, hn⟩, _⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hn).1, fun hx ↦ ?_⟩
  refine ⟨⟨0, VariationalAnalysis.zero_mem_convexNormalCone hx⟩, ?_⟩
  have hLx : h₂ (L x) ≠ ⊤ := hdom ⟨x, hx, rfl⟩
  have hw₀ : ∃ w₀, h₂ w₀ ≠ ⊤ := ⟨L x, hLx⟩
  have hr_conv := convexOn_univ_domainLipschitzExt hw₀ hh₂_bot hh₂_conv hLh_nn hlip
  have hqual : ∃ y₀ : H₂, indicatorEReal ({L x} : Set H₂) y₀ ≠ ⊤ ∧
      (domainLipschitzExt Lh h₂ y₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 y₀, (domainLipschitzExt Lh h₂ w : EReal) ≤ M :=
    ⟨L x, by simp, EReal.coe_ne_top _, _,
      eventually_domainLipschitzExt_le_on_ball hw₀ hLh_nn hlip (L x)⟩
  have h0_mem : (0 : H₂) ∈ TauCeti.subdifferential (innerₗ H₂)
      (indicatorEReal ({L x} : Set H₂) + fun w ↦ (domainLipschitzExt Lh h₂ w : EReal)) (L x) := by
    refine (TauCeti.mem_subdifferential_iff (innerₗ H₂)).mpr ⟨by simp, by simp, fun w ↦ ?_⟩
    by_cases hw : w = L x
    · subst hw; simp
    · simp [Pi.add_apply, hw, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  rw [TauCeti.subdifferential_innerₗ_add_eq
    (convex_epigraph_indicatorEReal (convex_singleton (L x)))
    (convex_epigraph_coe_of_convexOn_univ hr_conv)
    (indicatorEReal_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual (L x)] at h0_mem
  obtain ⟨_, -, v, hv, -⟩ := Set.mem_add.mp h0_mem
  exact ⟨ContinuousLinearMap.adjoint L v, v,
    subdifferential_domainLipschitzExt_subset hh₂_bot hLh_nn hlip hLx hv, rfl⟩

/-- **Resolvent linear stepsize bound at any feasible point $q \in D$**:
$\|q - J_{\gamma C}(q - \gamma u)\| \le \gamma (\|u\| + L_h \|L\|)$. -/
theorem norm_sub_resolvent_indicator_add_comp_le_of_mem {D : Set H₁} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) (L : H₁ →L[ℝ] H₂) {h₂ : H₂ → EReal} (hh₂_bot : ∀ y, h₂ y ≠ ⊥)
    (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2}) (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ}
    (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    {q : H₁} (hq : q ∈ D) (u : H₁) {γ : ℝ} (hγ : 0 < γ) :
    ‖q - resolvent (opAdd (VariationalAnalysis.convexNormalCone D)
      (fun x ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L x)))
      γ (q - γ • u)‖ ≤ γ * (‖u‖ + Lh * ‖L‖) := by
  have hD_ne : D.Nonempty := ⟨q, hq⟩
  let C := opAdd (VariationalAnalysis.convexNormalCone D)
    (fun x ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L x))
  have hC_max := isMaximalMonotone_convexNormalCone_opAdd_adjoint_subdifferential hD_ne hD_closed
    hD_conv L hh₂_bot hh₂_conv hdom hLh_nn hlip
  set p := resolvent C γ (q - γ • u)
  have hp_mem : γ⁻¹ • ((q - γ • u) - p) ∈ C p := hC_max.sub_resolvent_mem hγ (q - γ • u)
  have hC_eq : C = TauCeti.subdifferential (innerₗ H₁)
      (fun x ↦ indicatorEReal D x + (domainLipschitzExt Lh h₂ (L x) : EReal)) := by
    rw [← indicatorEReal_add_comp_eq_domainLipschitzExt D L hh₂_bot hdom hLh_nn hlip,
      subdifferential_indicatorEReal_add_comp_eq_opAdd hD_ne hD_conv L hh₂_bot hh₂_conv hdom
        hLh_nn hlip]
  rw [hC_eq] at hp_mem
  have hp_D : p ∈ D := by
    by_contra hnot; refine TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hp_mem ?_
    rw [indicatorEReal_of_notMem hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hp_mem
    (by simp [hq] : indicatorEReal D q + (domainLipschitzExt Lh h₂ (L q) : EReal) ≠ ⊤)
  simp only [hp_D, hq, indicatorEReal_of_mem, zero_add, EReal.toReal_coe, innerₗ_apply_apply]
    at hsub
  have hinner : ⟪q - p, γ⁻¹ • ((q - γ • u) - p)⟫_ℝ = γ⁻¹ * ‖q - p‖ ^ 2 - ⟪q - p, u⟫_ℝ := by
    rw [show (q - γ • u) - p = (q - p) - γ • u by abel, smul_sub,
      inv_smul_smul₀ hγ.ne', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪q - p, u⟫_ℝ ≤ ‖u‖ * ‖q - p‖ := by
    linarith [real_inner_le_norm (q - p) u, mul_comm ‖q - p‖ ‖u‖]
  have hr_diff : domainLipschitzExt Lh h₂ (L q) - domainLipschitzExt Lh h₂ (L p) ≤
      (Lh * ‖L‖) * ‖q - p‖ := by
    have habs := abs_domainLipschitzExt_sub_le ⟨L q, hdom ⟨q, hq, rfl⟩⟩ hLh_nn hlip (L q) (L p)
    have hL_le : Lh * ‖L q - L p‖ ≤ Lh * (‖L‖ * ‖q - p‖) := by
      rw [← map_sub]; exact mul_le_mul_of_nonneg_left (L.le_opNorm (q - p)) hLh_nn
    linarith [(le_abs_self _).trans habs]
  have hmul : ‖q - p‖ ^ 2 ≤ (γ * (‖u‖ + Lh * ‖L‖)) * ‖q - p‖ := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : γ⁻¹ * ‖q - p‖ ^ 2 ≤ (‖u‖ + Lh * ‖L‖) * ‖q - p‖) hγ.le
    rwa [mul_inv_cancel_left₀ hγ.ne', ← mul_assoc] at hm
  rcases eq_or_lt_of_le (norm_nonneg (q - p)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rwa [sq] at hmul) hpos

/-- **Resolvent-projection linear growth bound**: for $q = P_D(w)$,
$\|q - J_{\gamma C}(q - \gamma u)\| \le \gamma (\|u\| + L_h \|L\|)$. -/
theorem norm_nearestPointProj_sub_resolvent_indicator_add_comp_le {D : Set H₁} (hD_ne : D.Nonempty)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (L : H₁ →L[ℝ] H₂) {h₂ : H₂ → EReal}
    (hh₂_bot : ∀ y, h₂ y ≠ ⊥) (hh₂_conv : Convex ℝ {q : H₂ × ℝ | h₂ q.1 ≤ q.2})
    (hdom : L '' D ⊆ {y | h₂ y ≠ ⊤}) {Lh : ℝ} (hLh_nn : 0 ≤ Lh)
    (hlip : ∀ y₁ y₂, h₂ y₁ ≠ ⊤ → h₂ y₂ ≠ ⊤ → |(h₂ y₁).toReal - (h₂ y₂).toReal| ≤ Lh * ‖y₁ - y₂‖)
    (u w : H₁) {γ : ℝ} (hγ : 0 < γ) :
    ‖Metric.nearestPointProj D w - resolvent (opAdd (VariationalAnalysis.convexNormalCone D)
      (fun x ↦ ContinuousLinearMap.adjoint L '' TauCeti.subdifferential (innerₗ H₂) h₂ (L x)))
      γ (Metric.nearestPointProj D w - γ • u)‖ ≤ γ * (‖u‖ + Lh * ‖L‖) :=
  norm_sub_resolvent_indicator_add_comp_le_of_mem hD_closed hD_conv L hh₂_bot hh₂_conv hdom
    hLh_nn hlip
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hD_ne hD_closed hD_conv w).1
    u hγ
end CompositeSubdifferentialCalculus
end DomainLipschitzExtension

/-! ### Non-Vacuity and Separation Witnesses -/
section RadialPseudoMonotoneWitness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The radial map $x \mapsto (2 / \|x\| - 1) x$ separating pseudo-monotonicity from monotonicity
on the punctured closed unit ball of any nontrivial real inner product space. -/
noncomputable def radialPseudoMonotoneMap (x : H) : H := (2 / ‖x‖ - 1) • x

theorem radialPseudoMonotoneMap_def (x : H) : radialPseudoMonotoneMap x = (2 / ‖x‖ - 1) • x := rfl

@[simp, grind =] theorem radialPseudoMonotoneMap_apply (x : H) :
    radialPseudoMonotoneMap x = (2 / ‖x‖ - 1) • x := rfl

private lemma norm_sub_sq_le_inner_radialPseudoMonotoneMap_closedBall
    {x y : H} (hx : x ∈ Metric.closedBall (0 : H) 1) (hy : y ∈ Metric.closedBall (0 : H) 1)
    (hpos : 0 ≤ ⟪radialPseudoMonotoneMap x, y - x⟫_ℝ) :
    ‖y - x‖ ^ 2 ≤ ⟪radialPseudoMonotoneMap y, y - x⟫_ℝ := by
  have hrx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hry_le : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_ne y 0 with rfl | hy0; · simp
    have hry : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [sub_zero, radialPseudoMonotoneMap_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show (2 / ‖y‖ - 1) * ‖y‖ ^ 2 = (2 - ‖y‖) * ‖y‖ by field_simp [hry.ne']]
    nlinarith
  · have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hcx_pos : 0 < 2 / ‖x‖ - 1 := by
      have h2 : 2 ≤ 2 / ‖x‖ := by rw [le_div_iff₀ hrx]; linarith
      linarith
    rw [radialPseudoMonotoneMap_apply, real_inner_smul_left] at hpos
    have hxy_nn := nonneg_of_mul_nonneg_right hpos hcx_pos
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hxy_nn
    have hs_lo : ‖x‖ ^ 2 ≤ ⟪x, y⟫_ℝ := by linarith
    have hs_hi : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hrx_le_ry : ‖x‖ ≤ ‖y‖ := le_of_mul_le_mul_left (by nlinarith) hrx
    have hry : 0 < ‖y‖ := hrx.trans_le hrx_le_ry
    set rx := ‖x‖; set ry := ‖y‖; set s := ⟪x, y⟫_ℝ
    have hexp : ry * (⟪radialPseudoMonotoneMap y, y - x⟫_ℝ - ‖y - x‖ ^ 2) =
        2 * ry ^ 2 - 2 * ry ^ 3 + (3 * ry - 2) * s - ry * rx ^ 2 := by
      rw [radialPseudoMonotoneMap_apply, real_inner_smul_left, inner_sub_right,
        real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm x y]
      change ry * ((2 / ry - 1) * (ry ^ 2 - s) - (ry ^ 2 - 2 * s + rx ^ 2)) = _
      field_simp [hry.ne']; ring
    have hend₁ : 0 ≤ 2 * ry ^ 2 - 2 * ry ^ 3 + (3 * ry - 2) * rx ^ 2 - ry * rx ^ 2 := by
      rw [show 2 * ry ^ 2 - 2 * ry ^ 3 + (3 * ry - 2) * rx ^ 2 - ry * rx ^ 2 =
        2 * (1 - ry) * (ry - rx) * (ry + rx) by ring]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hend₂ : 0 ≤ 2 * ry ^ 2 - 2 * ry ^ 3 + (3 * ry - 2) * (rx * ry) - ry * rx ^ 2 := by
      rw [show 2 * ry ^ 2 - 2 * ry ^ 3 + (3 * ry - 2) * (rx * ry) - ry * rx ^ 2 =
        ry * (ry - rx) * (2 - 2 * ry + rx) by ring]
      exact mul_nonneg (mul_nonneg hry.le (by linarith)) (by linarith)
    have hprod_nn : 0 ≤ ry * (⟪radialPseudoMonotoneMap y, y - x⟫_ℝ - ‖y - x‖ ^ 2) := by
      rw [hexp]
      rcases le_or_gt 0 (3 * ry - 2) with hpos_c | hneg_c
      · nlinarith [mul_le_mul_of_nonneg_left hs_lo hpos_c]
      · nlinarith [mul_le_mul_of_nonpos_left hs_hi hneg_c.le]
    linarith [nonneg_of_mul_nonneg_right hprod_nn hry]

/-- Strong pseudo-monotonicity of `radialPseudoMonotoneMap` on $B(0, 1) \setminus \{0\}$. -/
theorem norm_sub_sq_le_inner_radialPseudoMonotoneMap
    {x y : H} (hx : x ∈ Metric.closedBall (0 : H) 1 \ {0})
    (hy : y ∈ Metric.closedBall (0 : H) 1 \ {0})
    (hpos : 0 ≤ ⟪radialPseudoMonotoneMap x, y - x⟫_ℝ) :
    ‖y - x‖ ^ 2 ≤ ⟪radialPseudoMonotoneMap y, y - x⟫_ℝ :=
  norm_sub_sq_le_inner_radialPseudoMonotoneMap_closedBall hx.1 hy.1 hpos

/-- `radialPseudoMonotoneMap` is pseudo-monotone on $B(0, 1) \setminus \{0\}$. -/
theorem isPseudoMonotoneOperatorOn_radialPseudoMonotoneMap :
    GameTheory.IsPseudoMonotoneOperatorOn (Metric.closedBall (0 : H) 1 \ {0})
      radialPseudoMonotoneMap :=
  fun _ hx _ hy hpos ↦ (sq_nonneg _).trans (norm_sub_sq_le_inner_radialPseudoMonotoneMap hx hy hpos)

/-- On any nontrivial $H$, there exist $y, w \in B(0, 1) \setminus \{0\}$ with
$\langle F(y) - F(w), y - w \rangle = -1 / 4$. -/
theorem exists_inner_radialPseudoMonotoneMap_sub_eq_neg_quarter [Nontrivial H] :
    ∃ y ∈ Metric.closedBall (0 : H) 1 \ {0}, ∃ w ∈ Metric.closedBall (0 : H) 1 \ {0},
      ⟪radialPseudoMonotoneMap y - radialPseudoMonotoneMap w, y - w⟫_ℝ = -1 / 4 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : H := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have he_ne : e ≠ 0 := fun h ↦ by rw [h, norm_zero] at he_norm; norm_num at he_norm
  let w : H := (1 / 2 : ℝ) • e
  have hw_norm : ‖w‖ = 1 / 2 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he_norm, mul_one]
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  refine ⟨e, ⟨by simp [Metric.mem_closedBall, he_norm], he_ne⟩,
    w, ⟨by simp [Metric.mem_closedBall, hw_norm]; norm_num, hw_ne⟩, ?_⟩
  have hFe : radialPseudoMonotoneMap e = e := by
    rw [radialPseudoMonotoneMap_apply, he_norm]; norm_num
  have hFw : radialPseudoMonotoneMap w = (3 / 2 : ℝ) • e := by
    rw [radialPseudoMonotoneMap_apply, hw_norm]; dsimp only [w]; rw [smul_smul]; norm_num
  rw [hFe, hFw, show e - (3 / 2 : ℝ) • e = (-1 / 2 : ℝ) • e by module,
    show e - w = (1 / 2 : ℝ) • e by dsimp only [w]; module,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
  norm_num

/-- On any nontrivial $H$, `radialPseudoMonotoneMap` is not monotone on
$B(0, 1) \setminus \{0\}$. -/
theorem not_isMonotoneOperatorOn_radialPseudoMonotoneMap [Nontrivial H] :
    ¬ GameTheory.IsMonotoneOperatorOn (Metric.closedBall (0 : H) 1 \ {0})
        radialPseudoMonotoneMap := by
  intro hmono
  obtain ⟨y, hy, w, hw, heq⟩ := exists_inner_radialPseudoMonotoneMap_sub_eq_neg_quarter (H := H)
  linarith [(GameTheory.isMonotoneOperatorOn_iff.mp hmono) y hy w hw]

/-- `ofFun radialPseudoMonotoneMap + N_{B(0, 1)}` is $(2, 2)$-power-uniformly pseudo-monotone. -/
theorem isPowerUniformlyPseudoMonotone_opAdd_normalCone_radialPseudoMonotoneMap :
    IsPowerUniformlyPseudoMonotone 2 2
      (opAdd (ofFun radialPseudoMonotoneMap)
        (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : H) 1))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro x y _ _ ⟨u, hu, nx, hnx, rfl⟩ ⟨v, hv, ny, hny, rfl⟩ hx_in
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv
  rw [VariationalAnalysis.mem_convexNormalCone_iff] at hnx hny
  have hFx_nn : 0 ≤ ⟪radialPseudoMonotoneMap x, y - x⟫_ℝ := by
    rw [inner_add_left] at hx_in; linarith [hnx.2 y hny.1]
  have hFy_ge := norm_sub_sq_le_inner_radialPseudoMonotoneMap_closedBall hnx.1 hny.1 hFx_nn
  have hny_nn : 0 ≤ ⟪ny, y - x⟫_ℝ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right]; linarith [hny.2 x hnx.1]
  rw [Real.rpow_two, norm_sub_rev, inner_add_left]; linarith

/-- On any nontrivial $H$, `ofFun radialPseudoMonotoneMap + N_{B(0, 1)}` is not set-monotone. -/
theorem not_isSetMonotone_opAdd_normalCone_radialPseudoMonotoneMap [Nontrivial H] :
    ¬ IsSetMonotone
        (opAdd (ofFun radialPseudoMonotoneMap)
          (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : H) 1))) := by
  intro hmono
  obtain ⟨y, hy, w, hw, heq⟩ := exists_inner_radialPseudoMonotoneMap_sub_eq_neg_quarter (H := H)
  have hnn := hmono
    ⟨radialPseudoMonotoneMap y, rfl, 0, VariationalAnalysis.zero_mem_convexNormalCone hy.1,
      add_zero _⟩
    ⟨radialPseudoMonotoneMap w, rfl, 0, VariationalAnalysis.zero_mem_convexNormalCone hw.1,
      add_zero _⟩
  rw [real_inner_comm] at hnn; linarith
end RadialPseudoMonotoneWitness

end MonotoneOperator

module

public import PaperLib.Optimization.MonotoneOperator.DouglasRachford
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.QuasiFejer.Averaged

/-!
# Extended Averaged Operators and Davis–Yin Three-Operator Splitting

Extended averagedness on $(0, 1]$ (including nonexpansive operators at the boundary $\theta = 1$),
its equivalence with cocoercivity of $\mathrm{Id} - T$, and the Davis–Yin three-operator splitting
method together with its forward-backward, Douglas–Rachford, and resolvent specializations on real
Hilbert spaces:

1. **Extended averagedness on $(0, 1]$**: `MonotoneOperator.IsAveragedIoc` (defined as
   `Optimization.IsAveragedOn θ Set.univ`), bridging `IsAveraged` on $(0, 1)$, `LipschitzWith 1`
   at $\theta = 1$, and `IsFirmlyNonexpansive` at $\theta = 1/2$; the Bauschke–Combettes
   characterization `isAveragedIoc_iff_isCocoercive_id_sub` equating $\theta$-averagedness of $T$
   with $\frac{1}{2\theta}$-cocoercivity of $\mathrm{Id} - T$; quantitative contraction
   (`IsAveragedIoc.norm_sub_sq_add_div_le`), $1$-Lipschitzness, weak demiclosedness at zero,
   $(1-\theta)/\theta$-strong quasi-nonexpansiveness, $2\theta$-Lipschitz bound for
   $\mathrm{Id} - T$, and fixed-point inner-product lower bounds.
2. **Davis–Yin three-operator splitting and specializations**: `MonotoneOperator.davisYinOp`,
   `MonotoneOperator.forwardBackwardOp`, and `MonotoneOperator.douglasRachfordOp` (factored onto
   `MonotoneOperator.drOperator` at $\lambda = 1$), with algebraic reductions to forward-backward
   (`B = ofFun 0`), Douglas–Rachford (`C = 0`), and single-operator resolvent (`B = ofFun 0` and
   `C = 0`).
3. **Fixed-point characterization**: exact identification of `zeroSet (opAdd A (opAdd B (ofFun C)))`
   with `resolvent B γ '' Function.fixedPoints (davisYinOp A B C γ)` for maximally monotone
   $A, B$, arbitrary $C : H \to H$, and $\gamma > 0$, plus forward-backward and Douglas–Rachford
   specializations.
4. **Averagedness and firm nonexpansiveness of splitting operators**: for maximally monotone $A, B$,
   $\beta$-cocoercive $C$ ($\beta > 0$), and $0 < \gamma \le 2\beta$, `davisYinOp A B C γ` and
   `forwardBackwardOp A C γ` are `2 * β / (4 * β - γ)`-averaged in the extended sense
   `IsAveragedIoc` (and `IsAveraged` for $\gamma < 2\beta$), while `douglasRachfordOp A B γ` is
   firmly nonexpansive and $(1/2)$-averaged for all $\gamma > 0$.
5. **Non-vacuity and sharpness witnesses**: separation at $\theta = 1$ via $x \mapsto -x$,
   critical-stepsize sharpness of Davis–Yin at $\gamma = 2\beta$ and failure above $2\beta$, and a
   concrete set-valued normal-cone splitting witness where fixed points and zeros are distinct.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- `IsAveragedIoc`, `isAveragedIoc_def`, `isAveragedIoc_iff`, `isAveragedIoc_of_isAveraged`,
  `isAveragedIoc_one_iff`, `isAveragedIoc_iff_isAveraged_of_lt_one`,
  `isAveragedIoc_of_isFirmlyNonexpansive`, `isFirmlyNonexpansive_iff_isAveragedIoc_one_half`,
  `isAveragedIoc_iff_isCocoercive_id_sub`, `IsAveragedIoc.isCocoercive_id_sub`,
  `IsAveragedIoc.norm_sub_sq_add_div_le`, `IsAveragedIoc.lipschitzWith_one`,
  `IsAveragedIoc.isWeaklyDemiclosedAtZero`, `IsAveragedIoc.isStronglyQuasiNonexpansive`,
  `IsAveragedIoc.lipschitzWith_id_sub`, `IsAveragedIoc.inner_sub_fixedPt_ge`,
  `IsAveragedIoc.inner_sub_fixedPt_nonneg`
- `davisYinOp`, `davisYinOp_def`, `davisYinOp_apply`, `forwardBackwardOp`,
  `forwardBackwardOp_def`, `forwardBackwardOp_apply`, `douglasRachfordOp`,
  `douglasRachfordOp_def`, `douglasRachfordOp_apply`, `davisYinOp_zero_mid`,
  `davisYinOp_zero_right`, `davisYinOp_zero_mid_right`, `forwardBackwardOp_zero_right`,
  `douglasRachfordOp_zero_mid`
- `mem_zeroSet_opAdd_of_isFixedPt_davisYinOp`,
  `exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd`,
  `zeroSet_opAdd_eq_image_fixedPoints_davisYinOp`, `isFixedPt_forwardBackwardOp_iff`,
  `zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp`,
  `mem_zeroSet_opAdd_of_isFixedPt_douglasRachfordOp`,
  `exists_isFixedPt_douglasRachfordOp_of_mem_zeroSet_opAdd`,
  `zeroSet_opAdd_eq_image_fixedPoints_douglasRachfordOp`
- `isCocoercive_id_sub_davisYinOp`, `isAveragedIoc_davisYinOp`, `isAveraged_davisYinOp_of_lt`,
  `isAveragedIoc_forwardBackwardOp`, `isAveraged_forwardBackwardOp_of_lt`,
  `isFirmlyNonexpansive_douglasRachfordOp`, `isAveragedIoc_douglasRachfordOp`
- `isAveragedIoc_neg_id_one`, `not_isAveragedIoc_neg_id_of_lt_one`, `not_isAveraged_neg_id`,
  `davisYinOp_zero_zero_id_eq`, `davisYinOp_zero_zero_id_two_eq_neg`,
  `not_isAveragedIoc_davisYinOp_zero_zero_id_two_of_lt_one`,
  `not_isAveragedIoc_davisYinOp_zero_zero_id_three`

## References

* Radu Ioan Boț, Dang-Khoa Nguyen, *Fast Krasnosel'skii-Mann algorithm with a convergence rate
  of the fixed point iteration of $o\left(\frac{1}{k}\right)$*, arXiv:2206.09462 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Extended Averaged Operators on `(0, 1]` and Cocoercivity Equivalence -/

section AveragedIoc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Given $\theta \in \mathbb{R}$, a map $T : E \to E$ on a real inner product space is
*$\theta$-averaged on $(0, 1]$* (`IsAveragedIoc θ T`) if `Optimization.IsAveragedOn θ Set.univ T`,
i.e., $\theta \in (0, 1]$ and there exists a $1$-Lipschitz map $R : E \to E$ such that
$T(x) = (1 - \theta) x + \theta R(x)$ for all $x \in E$. At $\theta = 1$ this coincides with
$1$-Lipschitz continuity. -/
@[expose]
def IsAveragedIoc (θ : ℝ) (T : E → E) : Prop :=
  Optimization.IsAveragedOn θ Set.univ T

/-- Characterization of `MonotoneOperator.IsAveragedIoc` by $\theta \in (0, 1]$ and representation
as $(1 - \theta)\mathrm{Id} + \theta R$ with a $1$-Lipschitz operator $R$. -/
@[simp, grind =]
theorem isAveragedIoc_iff {θ : ℝ} {T : E → E} :
    IsAveragedIoc θ T ↔
      θ ∈ Set.Ioc 0 1 ∧ ∃ R : E → E, LipschitzWith 1 R ∧ ∀ x : E, T x = (1 - θ) • x + θ • R x := by
  rw [IsAveragedIoc, Optimization.isAveragedOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨R, hR, hTR⟩ ↦ ⟨R, LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_eq_norm] using hR (mem_univ x) (mem_univ y),
      fun x ↦ hTR (mem_univ x)⟩,
     fun ⟨R, hR, hTR⟩ ↦ ⟨R, fun x _ y _ ↦ by
        simpa [dist_eq_norm] using hR.dist_le_mul x y,
      fun x _ ↦ hTR x⟩⟩

/-- Definitional unfolding of `MonotoneOperator.IsAveragedIoc`. -/
theorem isAveragedIoc_def (θ : ℝ) (T : E → E) :
    IsAveragedIoc θ T =
      (θ ∈ Set.Ioc 0 1 ∧ ∃ R : E → E, LipschitzWith 1 R ∧ ∀ x : E, T x = (1 - θ) • x + θ • R x) :=
  propext isAveragedIoc_iff

/-- Every $\theta$-averaged operator in the open-interval sense `IsAveraged θ T`
($\theta \in (0, 1)$) satisfies `IsAveragedIoc θ T`. -/
theorem isAveragedIoc_of_isAveraged {θ : ℝ} {T : E → E} (hT : IsAveraged θ T) :
    IsAveragedIoc θ T :=
  Optimization.isAveragedOn_univ_of_isAveraged hT

/-- Extended averagedness at $\theta = 1$ coincides with $1$-Lipschitz continuity. -/
theorem isAveragedIoc_one_iff {T : E → E} :
    IsAveragedIoc 1 T ↔ LipschitzWith 1 T := by
  rw [IsAveragedIoc, Optimization.isAveragedOn_one_iff]
  exact ⟨fun hT ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm] using hT (mem_univ x) (mem_univ y),
    fun hT x _ y _ ↦ by simpa [dist_eq_norm] using hT.dist_le_mul x y⟩

/-- For $\theta < 1$, `IsAveragedIoc θ T` coincides with `IsAveraged θ T`. -/
theorem isAveragedIoc_iff_isAveraged_of_lt_one {θ : ℝ} {T : E → E} (hθ : θ < 1) :
    IsAveragedIoc θ T ↔ IsAveraged θ T :=
  Optimization.isAveragedOn_univ_iff_isAveraged hθ

/-- Every firmly nonexpansive operator satisfies `IsAveragedIoc (1 / 2) T`. -/
theorem isAveragedIoc_of_isFirmlyNonexpansive {T : E → E} (hT : IsFirmlyNonexpansive T) :
    IsAveragedIoc (1 / 2) T :=
  isAveragedIoc_of_isAveraged (isFirmlyNonexpansive_iff_isAveraged_one_half.mp hT)

/-- An operator $T : E \to E$ is firmly nonexpansive if and only if `IsAveragedIoc (1 / 2) T`. -/
theorem isFirmlyNonexpansive_iff_isAveragedIoc_one_half {T : E → E} :
    IsFirmlyNonexpansive T ↔ IsAveragedIoc (1 / 2) T := by
  rw [isAveragedIoc_iff_isAveraged_of_lt_one (by norm_num),
    isFirmlyNonexpansive_iff_isAveraged_one_half]

/-- **Bauschke–Combettes characterization of extended averagedness**: for $\theta \in (0, 1]$, an
operator $T : E \to E$ satisfies `IsAveragedIoc θ T` if and only if $\mathrm{Id} - T$ is
$(1 / (2\theta))$-cocoercive. -/
theorem isAveragedIoc_iff_isCocoercive_id_sub {θ : ℝ} {T : E → E}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsAveragedIoc θ T ↔ IsCocoercive (1 / (2 * θ)) (fun x ↦ x - T x) := by
  let R₀ : E → E := fun x ↦ (1 - θ⁻¹) • x + θ⁻¹ • T x
  have hT_R0 : ∀ x : E, T x = (1 - θ) • x + θ • R₀ x := fun x ↦ by
    dsimp only [R₀]
    rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ hθ0.ne',
      ← add_assoc, ← add_smul]
    norm_num
  have hR0_diff : ∀ x y : E,
      R₀ x - R₀ y = (x - y) - θ⁻¹ • ((x - T x) - (y - T y)) := fun x y ↦ by
    dsimp only [R₀]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hexp : ∀ x y : E,
      ‖R₀ x - R₀ y‖ ^ 2 - ‖x - y‖ ^ 2 =
        2 * θ⁻¹ * (1 / (2 * θ) * ‖(x - T x) - (y - T y)‖ ^ 2 -
          ⟪(x - T x) - (y - T y), x - y⟫_ℝ) := fun x y ↦ by
    rw [hR0_diff x y, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hθ0.le), mul_pow, real_inner_comm (x - y)]
    field_simp [hθ0.ne']
    ring
  rw [isAveragedIoc_iff, isCocoercive_iff]
  constructor
  · rintro ⟨-, R, hR, hTR⟩ x y
    have hRR0 : R = R₀ := funext fun z ↦ by
      have hz : θ⁻¹ • (T z - (1 - θ) • z) = θ⁻¹ • (((1 - θ) • z + θ • R z) - (1 - θ) • z) :=
        congrArg (fun u ↦ θ⁻¹ • (u - (1 - θ) • z)) (hTR z)
      rw [add_sub_cancel_left, inv_smul_smul₀ hθ0.ne'] at hz
      dsimp only [R₀]
      rw [← hz, smul_sub, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hθ0.ne']
      simp only [sub_smul, one_smul]
      abel
    have hR0_sq : ‖R₀ x - R₀ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hd : ‖R x - R y‖ ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        simpa using hR.dist_le_mul x y
      rw [← hRR0]
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hneg : 2 * θ⁻¹ * (1 / (2 * θ) * ‖(x - T x) - (y - T y)‖ ^ 2 -
        ⟪(x - T x) - (y - T y), x - y⟫_ℝ) ≤ 0 := by
      rw [← hexp x y]; linarith
    have hle := nonpos_of_mul_nonpos_right hneg (by positivity : 0 < 2 * θ⁻¹)
    linarith
  · intro hcoc
    refine ⟨⟨hθ0, hθ1⟩, R₀, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, hT_R0⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hle : 1 / (2 * θ) * ‖(x - T x) - (y - T y)‖ ^ 2 - ⟪(x - T x) - (y - T y), x - y⟫_ℝ ≤ 0 :=
      sub_nonpos.mpr (hcoc x y)
    have hmul : ‖R₀ x - R₀ y‖ ^ 2 - ‖x - y‖ ^ 2 ≤ 0 := by
      rw [hexp x y]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (sub_nonpos.mp hmul)

/-- If `IsAveragedIoc θ T`, then $\mathrm{Id} - T$ is $(1 / (2\theta))$-cocoercive. -/
theorem IsAveragedIoc.isCocoercive_id_sub {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T) :
    IsCocoercive (1 / (2 * θ)) (fun x ↦ x - T x) :=
  (isAveragedIoc_iff_isCocoercive_id_sub hT.1.1 hT.1.2).mp hT

/-- Quantitative contraction inequality for extended $\theta$-averaged operators
($\theta \in (0, 1]$):
$\|T(x) - T(y)\|^2 + \frac{1 - \theta}{\theta}\|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$. -/
theorem IsAveragedIoc.norm_sub_sq_add_div_le {θ : ℝ} {T : E → E}
    (hT : IsAveragedIoc θ T) (x y : E) :
    ‖T x - T y‖ ^ 2 + (1 - θ) / θ * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hcoc := hT.isCocoercive_id_sub x y
  dsimp only at hcoc
  have hθ0 : 0 < θ := hT.1.1
  have hsub : T x - T y = (x - y) - ((x - T x) - (y - T y)) := by abel
  rw [hsub, norm_sub_sq_real, real_inner_comm]
  have hle : 2 * ⟪(x - T x) - (y - T y), x - y⟫_ℝ ≥
      (1 / θ) * ‖(x - T x) - (y - T y)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcoc (by norm_num : (0 : ℝ) ≤ 2)
    have hid : 2 * (1 / (2 * θ)) = 1 / θ := by field_simp [hθ0.ne']
    rwa [← mul_assoc, hid] at hmul
  have hid2 : 1 + (1 - θ) / θ = 1 / θ := by field_simp [hθ0.ne']; ring
  nlinarith

/-- Every operator satisfying `IsAveragedIoc θ T` ($\theta \in (0, 1]$) is $1$-Lipschitz. -/
theorem IsAveragedIoc.lipschitzWith_one {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T) :
    LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm] using hT.isNonexpansiveOn (mem_univ x) (mem_univ y)

/-- Every operator satisfying `IsAveragedIoc θ T` is weakly demiclosed at zero. -/
theorem IsAveragedIoc.isWeaklyDemiclosedAtZero {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T) :
    IsWeaklyDemiclosedAtZero T :=
  hT.lipschitzWith_one.isWeaklyDemiclosedAtZero

/-- Every operator satisfying `IsAveragedIoc θ T` is
$\frac{1 - \theta}{\theta}$-strongly quasi-nonexpansive (including $0$-SQNE at $\theta = 1$). -/
theorem IsAveragedIoc.isStronglyQuasiNonexpansive {θ : ℝ} {T : E → E}
    (hT : IsAveragedIoc θ T) :
    IsStronglyQuasiNonexpansive ((1 - θ) / θ) T := by
  intro x y hy
  have h := hT.norm_sub_sq_add_div_le x y
  rwa [Function.mem_fixedPoints_iff.mp hy, sub_self, sub_zero] at h

/-- If `IsAveragedIoc θ T`, then $\mathrm{Id} - T$ is $(2\theta)$-Lipschitz. -/
theorem IsAveragedIoc.lipschitzWith_id_sub {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T) :
    LipschitzWith (Real.toNNReal (2 * θ)) (fun x ↦ x - T x) := by
  have hpos : 0 < 1 / (2 * θ) := by have := hT.1.1; positivity
  simpa [one_div] using hT.isCocoercive_id_sub.lipschitzWith hpos

/-- Inner-product lower bound for `IsAveragedIoc θ T` relative to any fixed point
$x^* \in \mathrm{Fix}(T)$: $\frac{1}{2\theta}\|x - T(x)\|^2 \le \langle x - x^*, x - T(x) \rangle$.
-/
theorem IsAveragedIoc.inner_sub_fixedPt_ge {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T)
    (x : E) {xStar : E} (hx : xStar ∈ Function.fixedPoints T) :
    (1 / (2 * θ)) * ‖x - T x‖ ^ 2 ≤ ⟪x - xStar, x - T x⟫_ℝ := by
  have hcoc := hT.isCocoercive_id_sub x xStar
  dsimp only at hcoc
  rw [Function.mem_fixedPoints_iff.mp hx, sub_self, sub_zero, real_inner_comm] at hcoc
  exact hcoc

/-- Nonnegativity of $\langle x - x^*, x - T(x) \rangle$ for any $x^* \in \mathrm{Fix}(T)$ and
any `IsAveragedIoc θ T` operator. -/
theorem IsAveragedIoc.inner_sub_fixedPt_nonneg {θ : ℝ} {T : E → E} (hT : IsAveragedIoc θ T)
    (x : E) {xStar : E} (hx : xStar ∈ Function.fixedPoints T) :
    0 ≤ ⟪x - xStar, x - T x⟫_ℝ :=
  (mul_nonneg (by have := hT.1.1; positivity) (sq_nonneg _)).trans
    (hT.inner_sub_fixedPt_ge x hx)

end AveragedIoc

/-! ### Davis–Yin, Forward-Backward, and Douglas–Rachford Splitting Operators -/

section SplittingDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The **Davis–Yin three-operator splitting** operator
$T_{\mathrm{DY}}(x) := J_{\gamma A}\bigl(2 J_{\gamma B}(x) - x - \gamma C(J_{\gamma B}(x))\bigr)
+ x - J_{\gamma B}(x)$ for operators $A, B : H \to \mathcal{P}(H)$, $C : H \to H$, and
stepsize $\gamma \in \mathbb{R}$. -/
@[expose]
noncomputable def davisYinOp (A B : H → Set H) (C : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • C (resolvent B γ x)) + x - resolvent B γ x

/-- Definitional unfolding of `MonotoneOperator.davisYinOp`. -/
theorem davisYinOp_def (A B : H → Set H) (C : H → H) (γ : ℝ) :
    davisYinOp A B C γ = fun x ↦
      resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • C (resolvent B γ x)) +
        x - resolvent B γ x :=
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.davisYinOp`. -/
@[simp, grind =]
theorem davisYinOp_apply (A B : H → Set H) (C : H → H) (γ : ℝ) (x : H) :
    davisYinOp A B C γ x =
      resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • C (resolvent B γ x)) +
        x - resolvent B γ x :=
  rfl

/-- The **forward-backward splitting** operator
$T_{\mathrm{FB}}(x) := J_{\gamma A}(x - \gamma C(x))$ for $A : H \to \mathcal{P}(H)$, $C : H \to H$,
and stepsize $\gamma \in \mathbb{R}$. -/
@[expose]
noncomputable def forwardBackwardOp (A : H → Set H) (C : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ (x - γ • C x)

/-- Definitional unfolding of `MonotoneOperator.forwardBackwardOp`. -/
theorem forwardBackwardOp_def (A : H → Set H) (C : H → H) (γ : ℝ) :
    forwardBackwardOp A C γ = fun x ↦ resolvent A γ (x - γ • C x) :=
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.forwardBackwardOp`. -/
@[simp, grind =]
theorem forwardBackwardOp_apply (A : H → Set H) (C : H → H) (γ : ℝ) (x : H) :
    forwardBackwardOp A C γ x = resolvent A γ (x - γ • C x) :=
  rfl

/-- The **Douglas–Rachford splitting** operator
$T_{\mathrm{DR}}(x) := J_{\gamma A}(2 J_{\gamma B}(x) - x) + x - J_{\gamma B}(x)$
for $A, B : H \to \mathcal{P}(H)$ and stepsize $\gamma \in \mathbb{R}$, factored onto
`MonotoneOperator.drOperator A B γ 1`. -/
@[expose]
noncomputable def douglasRachfordOp (A B : H → Set H) (γ : ℝ) (x : H) : H :=
  drOperator A B γ 1 x

/-- Definitional unfolding of `MonotoneOperator.douglasRachfordOp`. -/
theorem douglasRachfordOp_def (A B : H → Set H) (γ : ℝ) :
    douglasRachfordOp A B γ = fun x ↦
      resolvent A γ ((2 : ℝ) • resolvent B γ x - x) + x - resolvent B γ x :=
  funext fun x ↦ by
    change drOperator A B γ 1 x = _
    rw [drOperator_eq_add_smul_sub, one_smul]
    abel

/-- Pointwise evaluation formula for `MonotoneOperator.douglasRachfordOp`. -/
@[simp, grind =]
theorem douglasRachfordOp_apply (A B : H → Set H) (γ : ℝ) (x : H) :
    douglasRachfordOp A B γ x =
      resolvent A γ ((2 : ℝ) • resolvent B γ x - x) + x - resolvent B γ x :=
  congrFun (douglasRachfordOp_def A B γ) x

/-- Setting $B = \widehat{0}$ reduces Davis–Yin splitting to forward-backward splitting. -/
theorem davisYinOp_zero_mid (A : H → Set H) (C : H → H) (γ : ℝ) :
    davisYinOp A (ofFun (0 : H → H)) C γ = forwardBackwardOp A C γ := by
  funext x
  simp only [davisYinOp_apply, forwardBackwardOp_apply, resolvent_ofFun_zero, two_smul]
  rw [show x + x - x = x by abel, add_sub_cancel_right]

/-- Setting $C = 0$ reduces Davis–Yin splitting to Douglas–Rachford splitting. -/
theorem davisYinOp_zero_right (A B : H → Set H) (γ : ℝ) :
    davisYinOp A B (0 : H → H) γ = douglasRachfordOp A B γ := by
  funext x
  simp only [davisYinOp_apply, douglasRachfordOp_apply, Pi.zero_apply, smul_zero, sub_zero]

/-- Setting $B = \widehat{0}$ and $C = 0$ reduces Davis–Yin splitting to the resolvent
$J_{\gamma A}$. -/
theorem davisYinOp_zero_mid_right (A : H → Set H) (γ : ℝ) :
    davisYinOp A (ofFun (0 : H → H)) (0 : H → H) γ = resolvent A γ := by
  funext x
  simp only [davisYinOp_zero_mid, forwardBackwardOp_apply, Pi.zero_apply, smul_zero, sub_zero]

/-- Setting $C = 0$ reduces forward-backward splitting to the resolvent $J_{\gamma A}$. -/
theorem forwardBackwardOp_zero_right (A : H → Set H) (γ : ℝ) :
    forwardBackwardOp A (0 : H → H) γ = resolvent A γ := by
  funext x
  simp only [forwardBackwardOp_apply, Pi.zero_apply, smul_zero, sub_zero]

/-- Setting $B = \widehat{0}$ reduces Douglas–Rachford splitting to the resolvent $J_{\gamma A}$. -/
theorem douglasRachfordOp_zero_mid (A : H → Set H) (γ : ℝ) :
    douglasRachfordOp A (ofFun (0 : H → H)) γ = resolvent A γ := by
  rw [← davisYinOp_zero_right, davisYinOp_zero_mid_right]

end SplittingDefs

/-! ### Fixed-Point Characterization of Davis–Yin and Its Specializations -/

section SplittingFixedPoints

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every fixed point $x^*$ of `davisYinOp A B C γ` maps under $J_{\gamma B}$ to a zero of
$A + B + \widehat{C}$. -/
theorem mem_zeroSet_opAdd_of_isFixedPt_davisYinOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (C : H → H)
    {γ : ℝ} (hγ : 0 < γ) {xStar : H}
    (hx : xStar ∈ Function.fixedPoints (davisYinOp A B C γ)) :
    resolvent B γ xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) := by
  set z : H := resolvent B γ xStar
  have hfix : resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) + xStar - z = xStar :=
    Function.mem_fixedPoints_iff.mp hx
  have hresA : z = resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) := by
    have h1 : resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) - z = 0 := by
      calc resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) - z
          = (resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) + xStar - z) - xStar := by abel
        _ = xStar - xStar := by rw [hfix]
        _ = 0 := sub_self xStar
    exact (sub_eq_zero.mp h1).symm
  have hAz : γ⁻¹ • ((2 : ℝ) • z - xStar - γ • C z - z) ∈ A z :=
    (hA.eq_resolvent_iff_mem hγ).mp hresA
  have hAz' : -(γ⁻¹ • (xStar - z)) - C z ∈ A z := by
    rwa [show γ⁻¹ • ((2 : ℝ) • z - xStar - γ • C z - z) = -(γ⁻¹ • (xStar - z)) - C z by
      rw [two_smul, show z + z - xStar - γ • C z - z = -(xStar - z) - γ • C z by abel,
        smul_sub, smul_neg, inv_smul_smul₀ hγ.ne']] at hAz
  have hBz : γ⁻¹ • (xStar - z) ∈ B z := hB.sub_resolvent_mem hγ xStar
  refine mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨-(γ⁻¹ • (xStar - z)) - C z, hAz',
    γ⁻¹ • (xStar - z) + C z, mem_opAdd_iff.mpr ⟨γ⁻¹ • (xStar - z), hBz, C z, rfl, rfl⟩, by abel⟩)

/-- Every zero $z \in \mathrm{zer}(A + B + \widehat{C})$ is of the form $z = J_{\gamma B}(x^*)$ for
some fixed point $x^*$ of `davisYinOp A B C γ`. -/
theorem exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (C : H → H)
    {γ : ℝ} (hγ : 0 < γ) {z : H}
    (hz : z ∈ zeroSet (opAdd A (opAdd B (ofFun C)))) :
    ∃ xStar ∈ Function.fixedPoints (davisYinOp A B C γ), resolvent B γ xStar = z := by
  obtain ⟨u, hu, _, ⟨v, hv, _, hC, rfl⟩, hsum⟩ := mem_opAdd_iff.mp (mem_zeroSet_iff.mp hz)
  rw [mem_ofFun_iff] at hC
  subst hC
  let xStar : H := z + γ • v
  have hxB : resolvent B γ xStar = z := ((hB.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩).symm
  have hxA : resolvent A γ ((2 : ℝ) • z - xStar - γ • C z) = z := by
    symm
    refine (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, ?_⟩
    have hu_eq : u = -(v + C z) := eq_neg_of_add_eq_zero_left hsum
    rw [hu_eq, smul_neg, smul_add]
    dsimp only [xStar]
    rw [two_smul]
    abel
  refine ⟨xStar, ?_, hxB⟩
  rw [Function.mem_fixedPoints_iff, davisYinOp_apply, hxB, hxA]
  abel

/-- **Davis–Yin fixed-point characterization**: for maximally monotone $A, B$, arbitrary $C$, and
$\gamma > 0$, $\mathrm{zer}(A + B + \widehat{C}) = J_{\gamma B}(\mathrm{Fix}(T_{\mathrm{DY}}))$. -/
theorem zeroSet_opAdd_eq_image_fixedPoints_davisYinOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (C : H → H)
    {γ : ℝ} (hγ : 0 < γ) :
    zeroSet (opAdd A (opAdd B (ofFun C))) =
      resolvent B γ '' Function.fixedPoints (davisYinOp A B C γ) := by
  ext z
  exact ⟨fun hz ↦ exists_isFixedPt_davisYinOp_of_mem_zeroSet_opAdd hA hB C hγ hz,
    fun ⟨_, hx, hzx⟩ ↦ hzx ▸ mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ hx⟩

/-- Fixed-point characterization of forward-backward splitting: $x$ is a fixed point of
`forwardBackwardOp A C γ` ($\gamma > 0$) if and only if $0 \in (A + \widehat{C})(x)$. -/
theorem isFixedPt_forwardBackwardOp_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    (C : H → H) {γ : ℝ} (hγ : 0 < γ) {x : H} :
    x ∈ Function.fixedPoints (forwardBackwardOp A C γ) ↔ x ∈ zeroSet (opAdd A (ofFun C)) := by
  rw [Function.mem_fixedPoints_iff, forwardBackwardOp_apply, eq_comm,
    hA.eq_resolvent_iff_mem hγ, mem_zeroSet_iff, mem_opAdd_iff]
  rw [show γ⁻¹ • (x - γ • C x - x) = -C x by
    rw [show x - γ • C x - x = -(γ • C x) by abel, smul_neg, inv_smul_smul₀ hγ.ne']]
  constructor
  · intro hmem; exact ⟨-C x, hmem, C x, rfl, neg_add_cancel _⟩
  · rintro ⟨u, hu, _, hv, hsum⟩
    rw [mem_ofFun_iff] at hv
    subst hv
    rwa [show -C x = u from (eq_neg_of_add_eq_zero_left hsum).symm]

/-- Forward-backward fixed-point characterization:
$\mathrm{zer}(A + \widehat{C}) = \mathrm{Fix}(T_{\mathrm{FB}})$. -/
theorem zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp {A : H → Set H}
    (hA : IsMaximalMonotone A) (C : H → H) {γ : ℝ} (hγ : 0 < γ) :
    zeroSet (opAdd A (ofFun C)) = Function.fixedPoints (forwardBackwardOp A C γ) :=
  Set.ext fun _ ↦ (isFixedPt_forwardBackwardOp_iff hA C hγ).symm

/-- Every fixed point $x^*$ of `douglasRachfordOp A B γ` maps under $J_{\gamma B}$ to a zero of
$A + B$. -/
theorem mem_zeroSet_opAdd_of_isFixedPt_douglasRachfordOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {xStar : H}
    (hx : xStar ∈ Function.fixedPoints (douglasRachfordOp A B γ)) :
    resolvent B γ xStar ∈ zeroSet (opAdd A B) :=
  resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator hA hB hγ one_ne_zero hx

/-- Every zero $z \in \mathrm{zer}(A + B)$ is of the form $z = J_{\gamma B}(x^*)$ for some fixed
point $x^*$ of `douglasRachfordOp A B γ`. -/
theorem exists_isFixedPt_douglasRachfordOp_of_mem_zeroSet_opAdd {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {z : H}
    (hz : z ∈ zeroSet (opAdd A B)) :
    ∃ xStar ∈ Function.fixedPoints (douglasRachfordOp A B γ), resolvent B γ xStar = z := by
  obtain ⟨xStar, hxStar, rfl⟩ :=
    (mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator hA hB hγ one_ne_zero).mp hz
  exact ⟨xStar, hxStar, rfl⟩

/-- Douglas–Rachford fixed-point characterization:
$\mathrm{zer}(A + B) = J_{\gamma B}(\mathrm{Fix}(T_{\mathrm{DR}}))$. -/
theorem zeroSet_opAdd_eq_image_fixedPoints_douglasRachfordOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    zeroSet (opAdd A B) = resolvent B γ '' Function.fixedPoints (douglasRachfordOp A B γ) := by
  ext z
  exact ⟨fun hz ↦ exists_isFixedPt_douglasRachfordOp_of_mem_zeroSet_opAdd hA hB hγ hz,
    fun ⟨_, hx, hzx⟩ ↦ hzx ▸ mem_zeroSet_opAdd_of_isFixedPt_douglasRachfordOp hA hB hγ hx⟩

end SplittingFixedPoints

/-! ### Averagedness of Davis–Yin, Forward-Backward, and Douglas–Rachford -/

section SplittingAveragedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma davisYinOp_sub_pairing_ineq {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (C : H → H)
    {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    ‖(x - davisYinOp A B C γ x) - (y - davisYinOp A B C γ y)‖ ^ 2 +
        γ * ⟪resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • C (resolvent B γ x)) -
            resolvent A γ ((2 : ℝ) • resolvent B γ y - y - γ • C (resolvent B γ y)),
          C (resolvent B γ x) - C (resolvent B γ y)⟫_ℝ ≤
      ⟪(x - davisYinOp A B C γ x) - (y - davisYinOp A B C γ y), x - y⟫_ℝ := by
  set z₁ : H := resolvent B γ x
  set z₂ : H := resolvent B γ y
  set w₁ : H := resolvent A γ ((2 : ℝ) • z₁ - x - γ • C z₁)
  set w₂ : H := resolvent A γ ((2 : ℝ) • z₂ - y - γ • C z₂)
  have hB_mono := hB.isSetMonotone (hB.sub_resolvent_mem hγ x) (hB.sub_resolvent_mem hγ y)
  rw [show γ⁻¹ • (x - z₁) - γ⁻¹ • (y - z₂) = γ⁻¹ • ((x - y) - (z₁ - z₂)) by
      rw [← smul_sub]; congr 1; abel,
    real_inner_smul_right] at hB_mono
  have hB_nn := nonneg_of_mul_nonneg_right hB_mono (inv_pos.mpr hγ)
  have hA_mono := hA.isSetMonotone
    (hA.sub_resolvent_mem hγ ((2 : ℝ) • z₁ - x - γ • C z₁))
    (hA.sub_resolvent_mem hγ ((2 : ℝ) • z₂ - y - γ • C z₂))
  rw [show γ⁻¹ • ((2 : ℝ) • z₁ - x - γ • C z₁ - w₁) -
        γ⁻¹ • ((2 : ℝ) • z₂ - y - γ • C z₂ - w₂) =
      γ⁻¹ • ((2 : ℝ) • (z₁ - z₂) - (x - y) - γ • (C z₁ - C z₂) - (w₁ - w₂)) by
      rw [← smul_sub]; congr 1; rw [smul_sub, smul_sub]; abel,
    real_inner_smul_right] at hA_mono
  have hA_nn := nonneg_of_mul_nonneg_right hA_mono (inv_pos.mpr hγ)
  have hB_exp : 0 ≤ ⟪z₁ - z₂, x - y⟫_ℝ - ‖z₁ - z₂‖ ^ 2 := by
    rwa [inner_sub_right, real_inner_self_eq_norm_sq] at hB_nn
  have hA_exp : 0 ≤ 2 * ⟪w₁ - w₂, z₁ - z₂⟫_ℝ - ⟪w₁ - w₂, x - y⟫_ℝ -
      γ * ⟪w₁ - w₂, C z₁ - C z₂⟫_ℝ - ‖w₁ - w₂‖ ^ 2 := by
    rwa [inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hA_nn
  have hres_eq : (x - davisYinOp A B C γ x) - (y - davisYinOp A B C γ y) =
      (z₁ - z₂) - (w₁ - w₂) := by
    simp only [davisYinOp_apply]; change (x - (w₁ + x - z₁)) - (y - (w₂ + y - z₂)) = _; abel
  rw [hres_eq, norm_sub_sq_real, inner_sub_left (z₁ - z₂) (w₁ - w₂) (x - y),
    real_inner_comm (w₁ - w₂) (z₁ - z₂)]
  linarith

/-- For maximally monotone operators $A, B$ on a real Hilbert space, a $\beta$-cocoercive
operator $C$ ($\beta > 0$), and $\gamma > 0$, the displacement $\mathrm{Id} - T_{\mathrm{DY}}$ is
$(1 - \gamma / (4\beta))$-cocoercive. -/
theorem isCocoercive_id_sub_davisYinOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β γ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hγ : 0 < γ) :
    IsCocoercive (1 - γ / (4 * β)) (fun x ↦ x - davisYinOp A B C γ x) := by
  rw [isCocoercive_iff]
  intro x y
  set z₁ : H := resolvent B γ x
  set z₂ : H := resolvent B γ y
  set w₁ : H := resolvent A γ ((2 : ℝ) • z₁ - x - γ • C z₁)
  set w₂ : H := resolvent A γ ((2 : ℝ) • z₂ - y - γ • C z₂)
  set u : H := (x - davisYinOp A B C γ x) - (y - davisYinOp A B C γ y)
  set v : H := C z₁ - C z₂
  have hpair := davisYinOp_sub_pairing_ineq hA hB C hγ x y
  have hu_eq : u = (z₁ - z₂) - (w₁ - w₂) := by
    simp only [u, davisYinOp_apply]; change (x - (w₁ + x - z₁)) - (y - (w₂ + y - z₂)) = _; abel
  have hw_split : ⟪w₁ - w₂, v⟫_ℝ = ⟪z₁ - z₂, v⟫_ℝ - ⟪u, v⟫_ℝ := by
    rw [hu_eq, inner_sub_left (z₁ - z₂) (w₁ - w₂) v]; ring
  have hC_ineq : β * ‖v‖ ^ 2 ≤ ⟪z₁ - z₂, v⟫_ℝ := by
    rw [real_inner_comm]; exact hC z₁ z₂
  have hsq_nonneg : 0 ≤ ‖(1 / (2 * Real.sqrt β)) • u - Real.sqrt β • v‖ ^ 2 := sq_nonneg _
  have hsq_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsq_eq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg hsq_pos.le, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right] at hsq_nonneg
  have hc1 : (1 / (2 * Real.sqrt β)) ^ 2 = 1 / (4 * β) := by
    rw [div_pow, one_pow, mul_pow, hsq_eq]; norm_num
  have hc2 : 2 * ((1 / (2 * Real.sqrt β)) * Real.sqrt β) = 1 := by
    field_simp [hsq_pos.ne']
  rw [hc1, hsq_eq] at hsq_nonneg
  have hcross : -(1 / (4 * β) * ‖u‖ ^ 2) ≤ β * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ := by
    have hmul_assoc : 2 * ((1 / (2 * Real.sqrt β)) * (Real.sqrt β * ⟪u, v⟫_ℝ)) =
        (2 * ((1 / (2 * Real.sqrt β)) * Real.sqrt β)) * ⟪u, v⟫_ℝ := by ring
    rw [hmul_assoc, hc2, one_mul] at hsq_nonneg
    linarith
  have hw_lower : -(1 / (4 * β) * ‖u‖ ^ 2) ≤ ⟪w₁ - w₂, v⟫_ℝ := by linarith
  have hγ_lower : -(γ / (4 * β) * ‖u‖ ^ 2) ≤ γ * ⟪w₁ - w₂, v⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left hw_lower hγ.le
    linarith [show γ * -(1 / (4 * β) * ‖u‖ ^ 2) = -(γ / (4 * β) * ‖u‖ ^ 2) by ring]
  change (1 - γ / (4 * β)) * ‖u‖ ^ 2 ≤ ⟪u, x - y⟫_ℝ
  linarith

/-- **Davis–Yin averagedness theorem**: if $A, B$ are maximally monotone, $C$ is $\beta$-cocoercive
($\beta > 0$), and $0 < \gamma \le 2\beta$, then `davisYinOp A B C γ` is
$(2\beta / (4\beta - \gamma))$-averaged on $(0, 1]$ (`IsAveragedIoc`). -/
theorem isAveragedIoc_davisYinOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β γ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 2 * β) :
    IsAveragedIoc (2 * β / (4 * β - γ)) (davisYinOp A B C γ) := by
  have hden : 0 < 4 * β - γ := by linarith
  have hθ0 : 0 < 2 * β / (4 * β - γ) := by positivity
  have hθ1 : 2 * β / (4 * β - γ) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [isAveragedIoc_iff_isCocoercive_id_sub hθ0 hθ1]
  have heq : 1 / (2 * (2 * β / (4 * β - γ))) = 1 - γ / (4 * β) := by
    field_simp [hβ.ne', hden.ne']; ring
  rw [heq]
  exact isCocoercive_id_sub_davisYinOp hA hB hC hβ hγ0

/-- For strict stepsizes $0 < \gamma < 2\beta$, `davisYinOp A B C γ` is `IsAveraged` in the open
interval $(0, 1)$ with parameter $2\beta / (4\beta - \gamma)$. -/
theorem isAveraged_davisYinOp_of_lt {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {C : H → H} {β γ : ℝ}
    (hC : IsCocoercive β C) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 2 * β) :
    IsAveraged (2 * β / (4 * β - γ)) (davisYinOp A B C γ) :=
  (isAveragedIoc_iff_isAveraged_of_lt_one
    ((div_lt_one (by linarith)).mpr (by linarith))).mp
    (isAveragedIoc_davisYinOp hA hB hC hβ hγ0 hγ1.le)

/-- **Forward-backward averagedness theorem**: if $A$ is maximally monotone, $C$ is
$\beta$-cocoercive ($\beta > 0$), and $0 < \gamma \le 2\beta$, then `forwardBackwardOp A C γ`
satisfies `IsAveragedIoc (2 * β / (4 * β - γ))`. -/
theorem isAveragedIoc_forwardBackwardOp {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β γ : ℝ} (hC : IsCocoercive β C) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 2 * β) :
    IsAveragedIoc (2 * β / (4 * β - γ)) (forwardBackwardOp A C γ) := by
  rw [← davisYinOp_zero_mid A C γ]
  exact isAveragedIoc_davisYinOp hA isMaximalMonotone_zero hC hβ hγ0 hγ1

/-- For strict stepsizes $0 < \gamma < 2\beta$, `forwardBackwardOp A C γ` is `IsAveraged` in
$(0, 1)$ with parameter $2\beta / (4\beta - \gamma)$. -/
theorem isAveraged_forwardBackwardOp_of_lt {A : H → Set H} (hA : IsMaximalMonotone A)
    {C : H → H} {β γ : ℝ} (hC : IsCocoercive β C) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 2 * β) :
    IsAveraged (2 * β / (4 * β - γ)) (forwardBackwardOp A C γ) := by
  rw [← davisYinOp_zero_mid A C γ]
  exact isAveraged_davisYinOp_of_lt hA isMaximalMonotone_zero hC hβ hγ0 hγ1

/-- **Douglas–Rachford firm nonexpansiveness**: for maximally monotone operators $A, B$ on a real
Hilbert space and $\gamma > 0$, `douglasRachfordOp A B γ` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_douglasRachfordOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (douglasRachfordOp A B γ) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mpr
    (by simpa only [one_div] using isAveraged_drOperator hA hB hγ ⟨zero_lt_one, one_lt_two⟩ :
      IsAveraged (1 / 2) (drOperator A B γ 1))

/-- Every Douglas–Rachford splitting operator `douglasRachfordOp A B γ` ($\gamma > 0$) satisfies
`IsAveragedIoc (1 / 2)`. -/
theorem isAveragedIoc_douglasRachfordOp {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) :
    IsAveragedIoc (1 / 2) (douglasRachfordOp A B γ) :=
  isAveragedIoc_of_isFirmlyNonexpansive (isFirmlyNonexpansive_douglasRachfordOp hA hB hγ)

end SplittingAveragedness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The reflection $x \mapsto -x$ satisfies `IsAveragedIoc 1` on any real inner product space. -/
theorem isAveragedIoc_neg_id_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsAveragedIoc (1 : ℝ) (fun x : E ↦ -x) :=
  isAveragedIoc_one_iff.mpr lipschitzWith_one_neg_id

/-- On any nontrivial real inner product space, $x \mapsto -x$ fails `IsAveragedIoc θ` for every
$\theta < 1$, proving strict separation at the boundary $\theta = 1$. -/
theorem not_isAveragedIoc_neg_id_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {θ : ℝ} (hθ : θ < 1) :
    ¬ IsAveragedIoc θ (fun x : E ↦ -x) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hineq := h.norm_sub_sq_add_div_le v 0
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have htwo : v - -v = (2 : ℝ) • v := by rw [sub_neg_eq_add, ← two_smul ℝ v]
  simp only [neg_zero, sub_zero, norm_neg, htwo, norm_smul, Real.norm_ofNat, mul_pow] at hineq
  have hpos : 0 < (1 - θ) / θ * (2 ^ 2 * ‖v‖ ^ 2) :=
    mul_pos (div_pos (sub_pos.mpr hθ) h.1.1) (by positivity)
  linarith

/-- On any nontrivial real inner product space, $x \mapsto -x$ is not `IsAveraged θ` for any
$\theta \in \mathbb{R}$. -/
theorem not_isAveraged_neg_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (θ : ℝ) : ¬ IsAveraged θ (fun x : E ↦ -x) := fun h ↦
  not_isAveragedIoc_neg_id_of_lt_one h.1.2 (isAveragedIoc_of_isAveraged h)

/-- Explicit evaluation of Davis–Yin splitting for
$(A, B, C) = (\widehat{0}, \widehat{0}, \mathrm{Id})$: $T_{\mathrm{DY}}(x) = (1 - \gamma) x$. -/
theorem davisYinOp_zero_zero_id_eq {H : Type*} [AddCommGroup H] [Module ℝ H] (γ : ℝ) (x : H) :
    davisYinOp (ofFun (0 : H → H)) (ofFun (0 : H → H)) id γ x = (1 - γ) • x := by
  rw [davisYinOp_zero_mid, forwardBackwardOp_apply, resolvent_ofFun_zero, id_eq, sub_smul, one_smul]

/-- At the critical stepsize $\gamma = 2\beta$ ($\beta = 1$, $\gamma = 2$), Davis–Yin splitting for
$(\widehat{0}, \widehat{0}, \mathrm{Id})$ equals $x \mapsto -x$. -/
theorem davisYinOp_zero_zero_id_two_eq_neg {H : Type*} [AddCommGroup H] [Module ℝ H] :
    davisYinOp (ofFun (0 : H → H)) (ofFun (0 : H → H)) id 2 = fun x : H ↦ -x := by
  funext x
  rw [davisYinOp_zero_zero_id_eq]
  norm_num

/-- Sharpness of the averagedness parameter $\theta = 2\beta / (4\beta - \gamma) = 1$ at the
critical stepsize $\gamma = 2\beta$: for $(A, B, C) = (\widehat{0}, \widehat{0}, \mathrm{Id})$
($\beta = 1$) and $\gamma = 2$, Davis–Yin is `IsAveragedIoc 1` yet fails `IsAveragedIoc θ` for all
$\theta < 1$. -/
theorem not_isAveragedIoc_davisYinOp_zero_zero_id_two_of_lt_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] {θ : ℝ} (hθ : θ < 1) :
    ¬ IsAveragedIoc θ (davisYinOp (ofFun (0 : H → H)) (ofFun (0 : H → H)) id 2) := by
  rw [davisYinOp_zero_zero_id_two_eq_neg]
  exact not_isAveragedIoc_neg_id_of_lt_one hθ

/-- Sharpness of the stepsize threshold $\gamma \le 2\beta$: for
$(A, B, C) = (\widehat{0}, \widehat{0}, \mathrm{Id})$ ($\beta = 1$) and $\gamma = 3 > 2\beta$,
`davisYinOp (ofFun 0) (ofFun 0) id 3` fails `IsAveragedIoc θ` for every $\theta \in \mathbb{R}$. -/
theorem not_isAveragedIoc_davisYinOp_zero_zero_id_three {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] (θ : ℝ) :
    ¬ IsAveragedIoc θ (davisYinOp (ofFun (0 : H → H)) (ofFun (0 : H → H)) id 3) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hlip := h.lipschitzWith_one.dist_le_mul v 0
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, davisYinOp_zero_zero_id_eq,
    davisYinOp_zero_zero_id_eq, smul_zero, sub_zero, sub_zero] at hlip
  rw [show (1 - (3 : ℝ)) = -2 by norm_num, norm_smul, Real.norm_eq_abs, abs_neg] at hlip
  norm_num at hlip
  linarith [norm_pos_iff.mpr hv]

/-- Concrete set-valued nontrivial witness for Davis–Yin and Douglas–Rachford splitting on any
nontrivial real Hilbert space $H$: taking $A = N_{\{0\}}$ (convex normal cone),
$B = \widehat{x \mapsto x - v}$ ($v \neq 0$), $C = \mathrm{Id}$ ($1$-cocoercive), and $\gamma = 1$,
both splitting operators enjoy their averagedness/firm-nonexpansiveness guarantees and share the
nonzero fixed point $x^* = -v \neq 0$, which maps via $J_{\gamma B}(-v) = 0$ into
$\mathrm{zer}(A + B + \widehat{C})$ and $\mathrm{zer}(A + B)$. -/
private theorem exists_nontrivial_davisYinOp_and_douglasRachfordOp_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (C : H → H) (xStar : H),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsCocoercive 1 C ∧
      IsAveragedIoc (2 / 3) (davisYinOp A B C 1) ∧
      IsFirmlyNonexpansive (douglasRachfordOp A B 1) ∧
      xStar ∈ Function.fixedPoints (davisYinOp A B C 1) ∧
      xStar ∈ Function.fixedPoints (douglasRachfordOp A B 1) ∧
      xStar ≠ 0 ∧ resolvent B 1 xStar = 0 ∧
      (0 : H) ∈ zeroSet (opAdd A (opAdd B (ofFun C))) ∧
      (0 : H) ∈ zeroSet (opAdd A B) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  let B : H → Set H := ofFun (fun x : H ↦ x - v)
  let C : H → H := id
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ by
      rw [show (x - v) - (y - v) = x - y by abel, real_inner_self_eq_norm_sq]
      exact sq_nonneg _)
    (continuous_id.sub continuous_const)
  have hC : IsCocoercive 1 C := fun x y ↦ by
    simp only [C, id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hresA : ∀ y : H, resolvent A 1 y = 0 := fun y ↦ by
    symm
    rw [hA.eq_resolvent_iff_mem zero_lt_one]
    exact VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨rfl, fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw, sub_self, inner_zero_right]⟩
  have hresB : ∀ x : H, resolvent B 1 x = (1 / 2 : ℝ) • (x + v) := fun x ↦ by
    symm
    refine (hB.eq_resolvent_iff zero_lt_one).mpr ⟨(1 / 2 : ℝ) • (x + v) - v, rfl, ?_⟩
    rw [one_smul, smul_add]
    have hhalfx : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
      rw [← add_smul]; norm_num
    have hhalfv : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v = v := by
      rw [← add_smul]; norm_num
    calc (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v + ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • v - v)
        = ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x) + ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v) - v := by
            abel
      _ = x + v - v := by rw [hhalfx, hhalfv]
      _ = x := add_sub_cancel_right x v
  have hresB_neg : resolvent B 1 (-v) = 0 := by rw [hresB, neg_add_cancel, smul_zero]
  have hfixDY : -v ∈ Function.fixedPoints (davisYinOp A B C 1) := by
    rw [Function.mem_fixedPoints_iff, davisYinOp_apply, hresB_neg, hresA]
    simp
  have hfixDR : -v ∈ Function.fixedPoints (douglasRachfordOp A B 1) := by
    rw [Function.mem_fixedPoints_iff, douglasRachfordOp_apply, hresB_neg, hresA]
    simp
  have hzer3 : (0 : H) ∈ zeroSet (opAdd A (opAdd B (ofFun C))) := by
    simpa only [hresB_neg] using
      mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C zero_lt_one hfixDY
  have hzer2 : (0 : H) ∈ zeroSet (opAdd A B) := by
    simpa only [hresB_neg] using
      mem_zeroSet_opAdd_of_isFixedPt_douglasRachfordOp hA hB zero_lt_one hfixDR
  have hDY_avg : IsAveragedIoc (2 / 3) (davisYinOp A B C 1) := by
    have hθ : (2 * (1 : ℝ) / (4 * 1 - 1) : ℝ) = 2 / 3 := by norm_num
    rw [← hθ]
    exact isAveragedIoc_davisYinOp hA hB hC zero_lt_one zero_lt_one (by norm_num)
  exact ⟨A, B, C, -v, hA, hB, hC, hDY_avg, isFirmlyNonexpansive_douglasRachfordOp hA hB zero_lt_one,
    hfixDY, hfixDR, neg_ne_zero.mpr hv, hresB_neg, hzer3, hzer2⟩

end Witnesses

end MonotoneOperator

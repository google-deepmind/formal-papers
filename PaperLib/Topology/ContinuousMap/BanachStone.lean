module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import PaperLib.Topology.ContinuousMap.ExtremePoints
import PaperLib.Topology.ContinuousMap.Multiplier

/-!
# The Banach–Stone Theorem for $C_0$ and $C$

For $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, this module establishes the locally compact and
compact Banach–Stone theorems via the Arens–Kelley characterization of dual extreme points:

1. **Locally compact Banach–Stone theorem**: Every surjective $\mathbb{K}$-linear isometry
   $T \colon C_0(X, \mathbb{K}) \simeq_{\ell i} C_0(Y, \mathbb{K})$ between locally compact
   Hausdorff spaces is uniquely given by $(T f)(y) = u(y) f(\varphi(y))$ for a homeomorphism
   $\varphi \colon Y \simeq_{\mathrm{top}} X$ (`ZeroAtInftyContinuousMap.banachStoneHomeomorph`)
   and a continuous unimodular weight $u \in C(Y, \mathbb{K})$
   (`ZeroAtInftyContinuousMap.banachStoneWeight`) satisfying $\|u(y)\| = 1$ everywhere. In
   particular, $X$ and $Y$ are homeomorphic if and only if $C_0(X, \mathbb{K})$ and
   $C_0(Y, \mathbb{K})$ are $\mathbb{K}$-linearly isometric.
2. **Compact Banach–Stone theorem**: On compact Hausdorff spaces $X$ and $Y$, every surjective
   $\mathbb{K}$-linear isometry $T \colon C(X, \mathbb{K}) \simeq_{\ell i} C(Y, \mathbb{K})$ is
   uniquely given by $(T f)(y) = u(y) f(\varphi(y))$ with $u = T(1)$ and $\|u(y)\| = 1$
   everywhere, so $X$ and $Y$ are homeomorphic if and only if $C(X, \mathbb{K})$ and
   $C(Y, \mathbb{K})$ are $\mathbb{K}$-linearly isometric.
3. **Strictness over multiplicative algebra isomorphisms**: On any nonempty topological space $X$,
   negation $f \mapsto -f$ on $C_b(X, \mathbb{K})$ (and on $C(X, \mathbb{K})$ when $X$ is compact,
   such as $[0, 1]$) is a surjective $\mathbb{K}$-linear isometry with weight $-1$ that fails to
   preserve multiplication.

## Main declarations

- `ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv`,
  `ZeroAtInftyContinuousMap.banachStoneHomeomorph`,
  `ZeroAtInftyContinuousMap.banachStoneWeight`,
  `ZeroAtInftyContinuousMap.existsUnique_banachStone`,
  `ZeroAtInftyContinuousMap.nonempty_homeomorph_iff_nonempty_linearIsometryEquiv`
- `ContinuousMap.weightedCompLinearIsometryEquiv`,
  `ContinuousMap.banachStoneHomeomorph`,
  `ContinuousMap.banachStoneWeight`,
  `ContinuousMap.banachStoneWeight_eq_apply_one`,
  `ContinuousMap.existsUnique_banachStone`,
  `ContinuousMap.nonempty_homeomorph_iff_nonempty_linearIsometryEquiv`
- `BoundedContinuousFunction.not_map_mul_negLinearIsometryEquiv`,
  `ContinuousMap.not_map_mul_negLinearIsometryEquiv`,
  `ContinuousMap.exists_linearIsometryEquiv_not_map_mul_Icc`
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ZeroAtInfty BoundedContinuousFunction

/-! ### Banach–Stone theorem for $C_0$ and $C$ -/

namespace ZeroAtInftyContinuousMap

section WeightedComp

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedField 𝕜]

/-- Weighted composition `f ↦ (y ↦ u y * f (φ y))` along a homeomorphism `φ : Y ≃ₜ X` and a
continuous unimodular weight `u : C(Y, 𝕜)` (`∀ y, ‖u y‖ = 1`), bundled as a surjective `𝕜`-linear
isometry `C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)`. -/
noncomputable def weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜) where
  toFun f :=
    { toFun := fun y ↦ u y * f (φ y)
      continuous_toFun := u.continuous.mul ((map_continuous f).comp φ.continuous)
      zero_at_infty' := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have h := tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty (f.comp φ.toCocompactMap))
        exact h.congr fun y ↦ by change ‖f (φ y)‖ = ‖u y * f (φ y)‖; rw [norm_mul, hu y, one_mul] }
  invFun g :=
    { toFun := fun x ↦ (u (φ.symm x))⁻¹ * g (φ.symm x)
      continuous_toFun :=
        ((u.continuous.comp φ.symm.continuous).inv₀ fun x ↦
          norm_ne_zero_iff.mp (by rw [Function.comp_apply, hu (φ.symm x)]; exact one_ne_zero)).mul
          ((map_continuous g).comp φ.symm.continuous)
      zero_at_infty' := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have h :=
          tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty (g.comp φ.symm.toCocompactMap))
        exact h.congr fun x ↦ by
          change ‖g (φ.symm x)‖ = ‖(u (φ.symm x))⁻¹ * g (φ.symm x)‖
          rw [norm_mul, norm_inv, hu (φ.symm x), inv_one, one_mul] }
  left_inv f := by
    ext x
    have hux : u (φ.symm x) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    change (u (φ.symm x))⁻¹ * (u (φ.symm x) * f (φ (φ.symm x))) = f x
    rw [inv_mul_cancel_left₀ hux, φ.apply_symm_apply]
  right_inv g := by
    ext y
    have huy : u y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    change u y * ((u (φ.symm (φ y)))⁻¹ * g (φ.symm (φ y))) = g y
    rw [φ.symm_apply_apply, mul_inv_cancel_left₀ huy]
  map_add' f₁ f₂ := by ext y; exact mul_add (u y) (f₁ (φ y)) (f₂ (φ y))
  map_smul' c f := by ext y; exact mul_left_comm (u y) c (f (φ y))
  norm_map' f := by
    let F : C₀(Y, 𝕜) :=
      { toFun := fun y ↦ u y * f (φ y)
        continuous_toFun := u.continuous.mul ((map_continuous f).comp φ.continuous)
        zero_at_infty' := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have h := tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty (f.comp φ.toCocompactMap))
          exact h.congr fun y ↦ by
            change ‖f (φ y)‖ = ‖u y * f (φ y)‖; rw [norm_mul, hu y, one_mul] }
    change ‖F‖ = ‖f‖
    refine le_antisymm ((norm_le (norm_nonneg f)).mpr fun y ↦ ?_)
      ((norm_le (norm_nonneg F)).mpr fun x ↦ ?_)
    · change ‖u y * f (φ y)‖ ≤ ‖f‖
      rw [norm_mul, hu y, one_mul]
      exact norm_coe_le_norm f (φ y)
    · have hpt : ‖f x‖ = ‖F (φ.symm x)‖ := by
        change ‖f x‖ = ‖u (φ.symm x) * f (φ (φ.symm x))‖
        rw [norm_mul, hu (φ.symm x), one_mul, φ.apply_symm_apply]
      rw [hpt]
      exact norm_coe_le_norm F (φ.symm x)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv`. -/
theorem weightedCompLinearIsometryEquiv_def (φ : Y ≃ₜ X) (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1)
    (f : C₀(X, 𝕜)) :
    (weightedCompLinearIsometryEquiv φ u hu f : Y → 𝕜) = fun y ↦ u y * f (φ y) :=
  rfl

/-- Pointwise forward evaluation of `ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv`. -/
@[simp, grind =]
theorem weightedCompLinearIsometryEquiv_apply (φ : Y ≃ₜ X) (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1)
    (f : C₀(X, 𝕜)) (y : Y) :
    weightedCompLinearIsometryEquiv φ u hu f y = u y * f (φ y) :=
  rfl

/-- Pointwise inverse evaluation of `ZeroAtInftyContinuousMap.weightedCompLinearIsometryEquiv`. -/
@[simp, grind =]
theorem weightedCompLinearIsometryEquiv_symm_apply (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) (g : C₀(Y, 𝕜)) (x : X) :
    (weightedCompLinearIsometryEquiv φ u hu).symm g x = (u (φ.symm x))⁻¹ * g (φ.symm x) :=
  rfl

end WeightedComp

section BanachStone

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [RCLike 𝕜]

private lemma eq_and_eq_of_forall_mul_apply_eq {x₁ x₂ : X} {ζ₁ ζ₂ : 𝕜} (hζ₁ : ‖ζ₁‖ = 1)
    (h : ∀ f : C₀(X, 𝕜), ζ₁ * f x₁ = ζ₂ * f x₂) : x₁ = x₂ ∧ ζ₁ = ζ₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    obtain ⟨u, hux₁, hu_supp, -⟩ :=
      exists_apply_eq_one_of_isOpen (isOpen_compl_singleton (x := x₂)) hne
    have hval := h (ofRealLI X 𝕜 u)
    rw [ofRealLI_apply, hux₁, RCLike.ofReal_one, mul_one,
      ofRealLI_apply, hu_supp x₂ (not_notMem.mpr rfl), RCLike.ofReal_zero, mul_zero] at hval
    rw [hval, norm_zero] at hζ₁
    exact zero_ne_one hζ₁
  subst hx
  obtain ⟨V, u, -, hxV, huV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x₁
  have hval := h u
  rw [huV x₁ hxV, mul_one, mul_one] at hval
  exact ⟨rfl, hval⟩

private lemma exists_point_and_weight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (y : Y) :
    ∃ (x : X) (ζ : 𝕜), ‖ζ‖ = 1 ∧ ∀ f : C₀(X, 𝕜), T f y = ζ * f x := by
  have hY : Nonempty Y := ⟨y⟩
  have hX : Nonempty X := by
    by_contra hX_empty
    rw [not_nonempty_iff] at hX_empty
    obtain ⟨V, u, -, hyV, huV, -⟩ :=
      BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) y
    have hu0 : u = 0 := by rw [← T.apply_symm_apply u, eq_of_empty (T.symm u) 0, map_zero]
    have hy := huV y hyV
    rw [hu0] at hy
    exact one_ne_zero hy.symm
  have hev_ext : (evalCLM 𝕜 y : StrongDual 𝕜 C₀(Y, 𝕜)) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(Y, 𝕜)) 1) :=
    mem_extremePoints_dual_closedBall_one_iff.mpr ⟨y, 1, norm_one, (one_smul 𝕜 _).symm⟩
  have himg_ext : T.dualReal (evalCLM 𝕜 y) ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual 𝕜 C₀(X, 𝕜)) 1) :=
    T.dualReal.mem_extremePoints_closedBall_iff.mpr hev_ext
  obtain ⟨x, ζ, hζ, hTstar⟩ := mem_extremePoints_dual_closedBall_one_iff.mp himg_ext
  refine ⟨x, ζ, hζ, fun f ↦ ?_⟩
  have hf := DFunLike.congr_fun hTstar f
  change (evalCLM 𝕜 y) (T f) = (ζ • evalCLM 𝕜 x) f at hf
  simpa only [evalCLM_apply, _root_.smul_apply, smul_eq_mul] using hf

private noncomputable def rawBanachStonePoint (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (y : Y) : X :=
  (exists_point_and_weight T y).choose

private noncomputable def rawBanachStoneWeight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (y : Y) : 𝕜 :=
  (exists_point_and_weight T y).choose_spec.choose

private lemma norm_rawBanachStoneWeight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (y : Y) :
    ‖rawBanachStoneWeight T y‖ = 1 :=
  (exists_point_and_weight T y).choose_spec.choose_spec.1

private lemma apply_eq_rawBanachStone (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) (y : Y) :
    T f y = rawBanachStoneWeight T y * f (rawBanachStonePoint T y) :=
  (exists_point_and_weight T y).choose_spec.choose_spec.2 f

private lemma continuous_rawBanachStonePoint (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    Continuous (rawBanachStonePoint T) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  refine (nhds_basis_opens (rawBanachStonePoint T y₀)).tendsto_right_iff.mpr ?_
  rintro U ⟨hy₀U, hU_open⟩
  obtain ⟨h₀, hh₀_one, hh₀_supp, -⟩ := exists_apply_eq_one_of_isOpen hU_open hy₀U
  let h : C₀(X, 𝕜) := ofRealLI X 𝕜 h₀
  have hW_open : IsOpen {y : Y | T h y ≠ 0} := isOpen_ne_fun (map_continuous (T h)) continuous_const
  have hy₀W : y₀ ∈ {y : Y | T h y ≠ 0} := by
    change T h y₀ ≠ 0
    rw [apply_eq_rawBanachStone T h y₀, ofRealLI_apply, hh₀_one, RCLike.ofReal_one, mul_one]
    exact norm_ne_zero_iff.mp (by rw [norm_rawBanachStoneWeight]; exact one_ne_zero)
  filter_upwards [hW_open.mem_nhds hy₀W] with y hy
  change T h y ≠ 0 at hy
  rw [apply_eq_rawBanachStone T h y, ofRealLI_apply] at hy
  by_contra hnotU
  exact right_ne_zero_of_mul hy (by simp [hh₀_supp _ hnotU])

private lemma continuous_rawBanachStoneWeight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    Continuous (rawBanachStoneWeight T) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  obtain ⟨V, e, hV_open, hxV, heV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜)
      (rawBanachStonePoint T y₀)
  have hmem : rawBanachStonePoint T ⁻¹' V ∈ 𝓝 y₀ :=
    (continuous_rawBanachStonePoint T).continuousAt (hV_open.mem_nhds hxV)
  have hev : rawBanachStoneWeight T =ᶠ[𝓝 y₀] (T e : Y → 𝕜) := by
    filter_upwards [hmem] with y hy
    rw [apply_eq_rawBanachStone T e y, heV (rawBanachStonePoint T y) hy, mul_one]
  exact ((map_continuous (T e)).continuousAt).congr hev.symm

private lemma leftInv_rawBanachStonePoint (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    Function.LeftInverse (rawBanachStonePoint T.symm) (rawBanachStonePoint T) := by
  intro y
  have hid : ∀ g : C₀(Y, 𝕜),
      (1 : 𝕜) * g y =
        (rawBanachStoneWeight T y * rawBanachStoneWeight T.symm (rawBanachStonePoint T y)) *
          g (rawBanachStonePoint T.symm (rawBanachStonePoint T y)) := fun g ↦ by
    calc
      (1 : 𝕜) * g y = T (T.symm g) y := by rw [one_mul, T.apply_symm_apply]
      _ = rawBanachStoneWeight T y * (T.symm g) (rawBanachStonePoint T y) :=
          apply_eq_rawBanachStone T (T.symm g) y
      _ = (rawBanachStoneWeight T y * rawBanachStoneWeight T.symm (rawBanachStonePoint T y)) *
            g (rawBanachStonePoint T.symm (rawBanachStonePoint T y)) := by
          rw [apply_eq_rawBanachStone T.symm g (rawBanachStonePoint T y), mul_assoc]
  exact (eq_and_eq_of_forall_mul_apply_eq norm_one hid).1.symm

/-- The canonical homeomorphism `Y ≃ₜ X` associated to a surjective `𝕜`-linear isometry
`T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)` between locally compact Hausdorff spaces. -/
@[no_expose]
noncomputable def banachStoneHomeomorph (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) : Y ≃ₜ X where
  toFun := rawBanachStonePoint T
  invFun := rawBanachStonePoint T.symm
  left_inv := leftInv_rawBanachStonePoint T
  right_inv := leftInv_rawBanachStonePoint T.symm
  continuous_toFun := continuous_rawBanachStonePoint T
  continuous_invFun := continuous_rawBanachStonePoint T.symm

/-- The canonical continuous unimodular weight `u : C(Y, 𝕜)` associated to a surjective `𝕜`-linear
isometry `T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)` between locally compact Hausdorff spaces. -/
@[no_expose]
noncomputable def banachStoneWeight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) : C(Y, 𝕜) where
  toFun := rawBanachStoneWeight T
  continuous_toFun := continuous_rawBanachStoneWeight T

/-- The Banach–Stone weight of `T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)` has pointwise norm `1` everywhere. -/
@[simp, grind =]
theorem norm_banachStoneWeight (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (y : Y) :
    ‖banachStoneWeight T y‖ = 1 :=
  norm_rawBanachStoneWeight T y

/-- Every surjective `𝕜`-linear isometry `T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)` between locally compact
Hausdorff spaces acts by `(T f) y = banachStoneWeight T y * f (banachStoneHomeomorph T y)`. -/
theorem apply_eq_banachStoneWeight_mul (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (f : C₀(X, 𝕜)) (y : Y) :
    T f y = banachStoneWeight T y * f (banachStoneHomeomorph T y) :=
  apply_eq_rawBanachStone T f y

/-- Reassembling `banachStoneHomeomorph T` and `banachStoneWeight T` via
`weightedCompLinearIsometryEquiv` recovers `T`. -/
@[simp]
theorem weightedCompLinearIsometryEquiv_banachStone (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    weightedCompLinearIsometryEquiv (banachStoneHomeomorph T) (banachStoneWeight T)
      (norm_banachStoneWeight T) = T := by
  ext f y
  exact (apply_eq_banachStoneWeight_mul T f y).symm

private lemma eq_banachStone_of_forall_apply_eq (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜))
    {φ : Y ≃ₜ X} {u : C(Y, 𝕜)} (hu : ∀ y, ‖u y‖ = 1)
    (hp : ∀ (f : C₀(X, 𝕜)) (y : Y), T f y = u y * f (φ y)) :
    banachStoneHomeomorph T = φ ∧ banachStoneWeight T = u := by
  have hpt : ∀ y : Y,
      (φ y = banachStoneHomeomorph T y) ∧ (u y = banachStoneWeight T y) := fun y ↦
    eq_and_eq_of_forall_mul_apply_eq (hu y) fun f ↦
      (hp f y).symm.trans (apply_eq_banachStoneWeight_mul T f y)
  exact ⟨Homeomorph.ext fun y ↦ (hpt y).1.symm, ContinuousMap.ext fun y ↦ (hpt y).2.symm⟩

/-- **Locally compact Banach–Stone theorem.** Every surjective `𝕜`-linear isometry
`T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)` between locally compact Hausdorff spaces is uniquely represented by
a homeomorphism `φ : Y ≃ₜ X` and a continuous unimodular weight `u : C(Y, 𝕜)` (`∀ y, ‖u y‖ = 1`). -/
theorem existsUnique_banachStone (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    ∃! p : (Y ≃ₜ X) × {u : C(Y, 𝕜) // ∀ y, ‖u y‖ = 1},
      ∀ (f : C₀(X, 𝕜)) (y : Y), T f y = p.2.val y * f (p.1 y) := by
  refine ⟨(banachStoneHomeomorph T, ⟨banachStoneWeight T, norm_banachStoneWeight T⟩),
    apply_eq_banachStoneWeight_mul T, ?_⟩
  rintro ⟨φ, ⟨u, hu⟩⟩ hp
  obtain ⟨hφ, hu_eq⟩ := eq_banachStone_of_forall_apply_eq T hu hp
  exact Prod.ext hφ.symm (Subtype.ext hu_eq.symm)

/-- The Banach–Stone homeomorphism of a weighted composition operator recovers `φ`. -/
@[simp, grind =]
theorem banachStoneHomeomorph_weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    banachStoneHomeomorph (weightedCompLinearIsometryEquiv φ u hu) = φ :=
  (eq_banachStone_of_forall_apply_eq _ hu fun _ _ ↦ rfl).1

/-- The Banach–Stone weight of a weighted composition operator recovers `u`. -/
@[simp, grind =]
theorem banachStoneWeight_weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    banachStoneWeight (weightedCompLinearIsometryEquiv φ u hu) = u :=
  (eq_banachStone_of_forall_apply_eq _ hu fun _ _ ↦ rfl).2

/-- The Banach–Stone homeomorphism of the identity isometry on `C₀(X, 𝕜)` is `Homeomorph.refl X`.
-/
@[simp, grind =]
theorem banachStoneHomeomorph_refl :
    banachStoneHomeomorph (LinearIsometryEquiv.refl 𝕜 C₀(X, 𝕜)) = Homeomorph.refl X :=
  (eq_banachStone_of_forall_apply_eq _ (u := 1) (fun _ ↦ norm_one)
    fun f x ↦ (one_mul (f x)).symm).1

/-- The Banach–Stone weight of the identity isometry on `C₀(X, 𝕜)` is `1`. -/
@[simp, grind =]
theorem banachStoneWeight_refl :
    banachStoneWeight (LinearIsometryEquiv.refl 𝕜 C₀(X, 𝕜)) = 1 :=
  (eq_banachStone_of_forall_apply_eq _ (φ := Homeomorph.refl X) (fun _ ↦ norm_one)
    fun f x ↦ (one_mul (f x)).symm).2

private lemma banachStone_symm_eq (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    banachStoneHomeomorph T.symm = (banachStoneHomeomorph T).symm ∧
      ∀ x : X, banachStoneWeight T.symm x =
        (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹ := by
  let u_inv : C(X, 𝕜) :=
    ⟨fun x ↦ (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹,
      ((banachStoneWeight T).continuous.comp
        (banachStoneHomeomorph T).symm.continuous).inv₀ fun x ↦
        norm_ne_zero_iff.mp
          (by rw [Function.comp_apply, norm_banachStoneWeight]; exact one_ne_zero)⟩
  have hu_inv : ∀ x : X, ‖u_inv x‖ = 1 := fun x ↦ by
    change ‖(banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹‖ = 1
    rw [norm_inv, norm_banachStoneWeight, inv_one]
  have hp : ∀ (g : C₀(Y, 𝕜)) (x : X),
      T.symm g x = u_inv x * g ((banachStoneHomeomorph T).symm x) := fun g x ↦ by
    have hT := weightedCompLinearIsometryEquiv_banachStone T
    have h := DFunLike.congr_fun
      (congrArg (fun S : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜) ↦ S.symm g) hT.symm) x
    simpa only [weightedCompLinearIsometryEquiv_symm_apply, u_inv, ContinuousMap.coe_mk] using h
  obtain ⟨hφ, hu⟩ := eq_banachStone_of_forall_apply_eq T.symm hu_inv hp
  exact ⟨hφ, fun x ↦ DFunLike.congr_fun hu x⟩

/-- The Banach–Stone homeomorphism of `T.symm` is `(banachStoneHomeomorph T).symm`. -/
@[simp, grind =]
theorem banachStoneHomeomorph_symm (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :
    banachStoneHomeomorph T.symm = (banachStoneHomeomorph T).symm :=
  (banachStone_symm_eq T).1

/-- Pointwise formula for the Banach–Stone weight of `T.symm`. -/
@[simp, grind =]
theorem banachStoneWeight_symm_apply (T : C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) (x : X) :
    banachStoneWeight T.symm x = (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹ :=
  (banachStone_symm_eq T).2 x

/-- Two locally compact Hausdorff spaces `X` and `Y` are homeomorphic if and only if the Banach
spaces `C₀(X, 𝕜)` and `C₀(Y, 𝕜)` are `𝕜`-linearly isometric. -/
theorem nonempty_homeomorph_iff_nonempty_linearIsometryEquiv :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜)) :=
  ⟨fun ⟨e⟩ ↦ ⟨congrLeft 𝕜 𝕜 e⟩, fun ⟨T⟩ ↦ ⟨(banachStoneHomeomorph T).symm⟩⟩

end BanachStone

end ZeroAtInftyContinuousMap

namespace ContinuousMap

section WeightedComp

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormedField 𝕜]

/-- Weighted composition `f ↦ (y ↦ u y * f (φ y))` along a homeomorphism `φ : Y ≃ₜ X` and a
continuous unimodular weight `u : C(Y, 𝕜)` (`∀ y, ‖u y‖ = 1`), bundled as a surjective `𝕜`-linear
isometry `C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` between compact spaces. -/
noncomputable def weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜) where
  toFun f := ⟨fun y ↦ u y * f (φ y), u.continuous.mul (f.continuous.comp φ.continuous)⟩
  invFun g :=
    ⟨fun x ↦ (u (φ.symm x))⁻¹ * g (φ.symm x),
      ((u.continuous.comp φ.symm.continuous).inv₀ fun x ↦
        norm_ne_zero_iff.mp (by rw [Function.comp_apply, hu (φ.symm x)]; exact one_ne_zero)).mul
        (g.continuous.comp φ.symm.continuous)⟩
  left_inv f := by
    ext x
    have hux : u (φ.symm x) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    change (u (φ.symm x))⁻¹ * (u (φ.symm x) * f (φ (φ.symm x))) = f x
    rw [inv_mul_cancel_left₀ hux, φ.apply_symm_apply]
  right_inv g := by
    ext y
    have huy : u y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    change u y * ((u (φ.symm (φ y)))⁻¹ * g (φ.symm (φ y))) = g y
    rw [φ.symm_apply_apply, mul_inv_cancel_left₀ huy]
  map_add' f₁ f₂ := by ext y; exact mul_add (u y) (f₁ (φ y)) (f₂ (φ y))
  map_smul' c f := by ext y; exact mul_left_comm (u y) c (f (φ y))
  norm_map' f := by
    refine le_antisymm ((norm_le _ (norm_nonneg f)).mpr fun y ↦ ?_)
      ((norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
    · change ‖u y * f (φ y)‖ ≤ ‖f‖
      rw [norm_mul, hu y, one_mul]
      exact f.norm_coe_le_norm (φ y)
    · have hpt : ‖f x‖ = ‖u (φ.symm x) * f (φ (φ.symm x))‖ := by
        rw [norm_mul, hu (φ.symm x), one_mul, φ.apply_symm_apply]
      rw [hpt]
      exact norm_coe_le_norm ⟨fun y ↦ u y * f (φ y),
        u.continuous.mul (f.continuous.comp φ.continuous)⟩ (φ.symm x)

/-- Definitional unfolding of `ContinuousMap.weightedCompLinearIsometryEquiv`. -/
theorem weightedCompLinearIsometryEquiv_def (φ : Y ≃ₜ X) (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1)
    (f : C(X, 𝕜)) :
    (weightedCompLinearIsometryEquiv φ u hu f : Y → 𝕜) = fun y ↦ u y * f (φ y) :=
  rfl

/-- Pointwise forward evaluation of `ContinuousMap.weightedCompLinearIsometryEquiv`. -/
@[simp, grind =]
theorem weightedCompLinearIsometryEquiv_apply (φ : Y ≃ₜ X) (u : C(Y, 𝕜)) (hu : ∀ y, ‖u y‖ = 1)
    (f : C(X, 𝕜)) (y : Y) :
    weightedCompLinearIsometryEquiv φ u hu f y = u y * f (φ y) :=
  rfl

/-- Pointwise inverse evaluation of `ContinuousMap.weightedCompLinearIsometryEquiv`. -/
@[simp, grind =]
theorem weightedCompLinearIsometryEquiv_symm_apply (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) (g : C(Y, 𝕜)) (x : X) :
    (weightedCompLinearIsometryEquiv φ u hu).symm g x = (u (φ.symm x))⁻¹ * g (φ.symm x) :=
  rfl

end WeightedComp

section BanachStone

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [RCLike 𝕜]

private noncomputable def conjZeroAtInftyLIE (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    C₀(X, 𝕜) ≃ₗᵢ[𝕜] C₀(Y, 𝕜) :=
  (liftZeroAtInftyLinearIsometryEquiv X 𝕜 𝕜).symm.trans
    (T.trans (liftZeroAtInftyLinearIsometryEquiv Y 𝕜 𝕜))

/-- The canonical homeomorphism `Y ≃ₜ X` associated to a surjective `𝕜`-linear isometry
`T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` between compact Hausdorff spaces. -/
@[no_expose]
noncomputable def banachStoneHomeomorph (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) : Y ≃ₜ X :=
  ZeroAtInftyContinuousMap.banachStoneHomeomorph (conjZeroAtInftyLIE T)

/-- The canonical continuous unimodular weight `u : C(Y, 𝕜)` associated to a surjective `𝕜`-linear
isometry `T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` between compact Hausdorff spaces. -/
@[no_expose]
noncomputable def banachStoneWeight (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) : C(Y, 𝕜) :=
  ZeroAtInftyContinuousMap.banachStoneWeight (conjZeroAtInftyLIE T)

/-- Every surjective `𝕜`-linear isometry `T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` between compact Hausdorff
spaces acts by `(T f) y = banachStoneWeight T y * f (banachStoneHomeomorph T y)`. -/
theorem apply_eq_banachStoneWeight_mul (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) (f : C(X, 𝕜)) (y : Y) :
    T f y = banachStoneWeight T y * f (banachStoneHomeomorph T y) :=
  ZeroAtInftyContinuousMap.apply_eq_banachStoneWeight_mul (conjZeroAtInftyLIE T)
    (liftZeroAtInftyLinearIsometryEquiv X 𝕜 𝕜 f) y

/-- On compact Hausdorff spaces, the Banach–Stone weight of `T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` equals
`T 1`. -/
@[grind =]
theorem banachStoneWeight_eq_apply_one (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    banachStoneWeight T = T 1 := by
  ext y
  have h1 := apply_eq_banachStoneWeight_mul T 1 y
  simpa only [one_apply, mul_one] using h1.symm

/-- The Banach–Stone weight of `T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` has pointwise norm `1` everywhere. -/
@[simp, grind =]
theorem norm_banachStoneWeight (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) (y : Y) :
    ‖banachStoneWeight T y‖ = 1 :=
  ZeroAtInftyContinuousMap.norm_banachStoneWeight (conjZeroAtInftyLIE T) y

/-- Reassembling `banachStoneHomeomorph T` and `banachStoneWeight T` via
`ContinuousMap.weightedCompLinearIsometryEquiv` recovers `T`. -/
@[simp]
theorem weightedCompLinearIsometryEquiv_banachStone (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    weightedCompLinearIsometryEquiv (banachStoneHomeomorph T) (banachStoneWeight T)
      (norm_banachStoneWeight T) = T := by
  ext f y
  exact (apply_eq_banachStoneWeight_mul T f y).symm

private lemma eq_banachStone_of_forall_apply_eq (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜))
    {φ : Y ≃ₜ X} {u : C(Y, 𝕜)} (hu : ∀ y, ‖u y‖ = 1)
    (hp : ∀ (f : C(X, 𝕜)) (y : Y), T f y = u y * f (φ y)) :
    banachStoneHomeomorph T = φ ∧ banachStoneWeight T = u := by
  have hp₀ : ∀ (f : C₀(X, 𝕜)) (y : Y), conjZeroAtInftyLIE T f y = u y * f (φ y) :=
    fun f y ↦ hp f.toContinuousMap y
  exact ZeroAtInftyContinuousMap.eq_banachStone_of_forall_apply_eq (conjZeroAtInftyLIE T) hu hp₀

/-- **Compact Banach–Stone theorem.** Every surjective `𝕜`-linear isometry
`T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)` between compact Hausdorff spaces is uniquely represented by a
homeomorphism `φ : Y ≃ₜ X` and a continuous unimodular weight `u : C(Y, 𝕜)` (`∀ y, ‖u y‖ = 1`). -/
theorem existsUnique_banachStone (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    ∃! p : (Y ≃ₜ X) × {u : C(Y, 𝕜) // ∀ y, ‖u y‖ = 1},
      ∀ (f : C(X, 𝕜)) (y : Y), T f y = p.2.val y * f (p.1 y) := by
  refine ⟨(banachStoneHomeomorph T, ⟨banachStoneWeight T, norm_banachStoneWeight T⟩),
    apply_eq_banachStoneWeight_mul T, ?_⟩
  rintro ⟨φ, ⟨u, hu⟩⟩ hp
  obtain ⟨hφ, hu_eq⟩ := eq_banachStone_of_forall_apply_eq T hu hp
  exact Prod.ext hφ.symm (Subtype.ext hu_eq.symm)

/-- The Banach–Stone homeomorphism of a weighted composition operator on compact spaces recovers
`φ`. -/
@[simp, grind =]
theorem banachStoneHomeomorph_weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    banachStoneHomeomorph (weightedCompLinearIsometryEquiv φ u hu) = φ :=
  (eq_banachStone_of_forall_apply_eq _ hu fun _ _ ↦ rfl).1

/-- The Banach–Stone weight of a weighted composition operator on compact spaces recovers `u`. -/
@[simp, grind =]
theorem banachStoneWeight_weightedCompLinearIsometryEquiv (φ : Y ≃ₜ X) (u : C(Y, 𝕜))
    (hu : ∀ y, ‖u y‖ = 1) :
    banachStoneWeight (weightedCompLinearIsometryEquiv φ u hu) = u :=
  (eq_banachStone_of_forall_apply_eq _ hu fun _ _ ↦ rfl).2

/-- The Banach–Stone homeomorphism of the identity isometry on `C(X, 𝕜)` is `Homeomorph.refl X`.
-/
@[simp, grind =]
theorem banachStoneHomeomorph_refl :
    banachStoneHomeomorph (LinearIsometryEquiv.refl 𝕜 C(X, 𝕜)) = Homeomorph.refl X :=
  (eq_banachStone_of_forall_apply_eq _ (u := 1) (fun _ ↦ norm_one)
    fun f x ↦ (one_mul (f x)).symm).1

/-- The Banach–Stone weight of the identity isometry on `C(X, 𝕜)` is `1`. -/
@[simp, grind =]
theorem banachStoneWeight_refl :
    banachStoneWeight (LinearIsometryEquiv.refl 𝕜 C(X, 𝕜)) = 1 :=
  (eq_banachStone_of_forall_apply_eq _ (φ := Homeomorph.refl X) (fun _ ↦ norm_one)
    fun f x ↦ (one_mul (f x)).symm).2

private lemma banachStone_symm_eq (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    banachStoneHomeomorph T.symm = (banachStoneHomeomorph T).symm ∧
      ∀ x : X, banachStoneWeight T.symm x =
        (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹ := by
  let u_inv : C(X, 𝕜) :=
    ⟨fun x ↦ (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹,
      ((banachStoneWeight T).continuous.comp
        (banachStoneHomeomorph T).symm.continuous).inv₀ fun x ↦
        norm_ne_zero_iff.mp
          (by rw [Function.comp_apply, norm_banachStoneWeight]; exact one_ne_zero)⟩
  have hu_inv : ∀ x : X, ‖u_inv x‖ = 1 := fun x ↦ by
    change ‖(banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹‖ = 1
    rw [norm_inv, norm_banachStoneWeight, inv_one]
  have hp : ∀ (g : C(Y, 𝕜)) (x : X),
      T.symm g x = u_inv x * g ((banachStoneHomeomorph T).symm x) := fun g x ↦ by
    have hT := weightedCompLinearIsometryEquiv_banachStone T
    have h := DFunLike.congr_fun
      (congrArg (fun S : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜) ↦ S.symm g) hT.symm) x
    simpa only [weightedCompLinearIsometryEquiv_symm_apply, u_inv, ContinuousMap.coe_mk] using h
  obtain ⟨hφ, hu⟩ := eq_banachStone_of_forall_apply_eq T.symm hu_inv hp
  exact ⟨hφ, fun x ↦ DFunLike.congr_fun hu x⟩

/-- The Banach–Stone homeomorphism of `T.symm` on compact spaces is
`(banachStoneHomeomorph T).symm`. -/
@[simp, grind =]
theorem banachStoneHomeomorph_symm (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :
    banachStoneHomeomorph T.symm = (banachStoneHomeomorph T).symm :=
  (banachStone_symm_eq T).1

/-- Pointwise formula for the Banach–Stone weight of `T.symm` on compact spaces. -/
@[simp, grind =]
theorem banachStoneWeight_symm_apply (T : C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) (x : X) :
    banachStoneWeight T.symm x = (banachStoneWeight T ((banachStoneHomeomorph T).symm x))⁻¹ :=
  (banachStone_symm_eq T).2 x

/-- Two compact Hausdorff spaces `X` and `Y` are homeomorphic if and only if the Banach spaces
`C(X, 𝕜)` and `C(Y, 𝕜)` are `𝕜`-linearly isometric. -/
theorem nonempty_homeomorph_iff_nonempty_linearIsometryEquiv :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (C(X, 𝕜) ≃ₗᵢ[𝕜] C(Y, 𝕜)) :=
  ⟨fun ⟨e⟩ ↦ ⟨weightedCompLinearIsometryEquiv e.symm 1 fun _ ↦ norm_one⟩,
    fun ⟨T⟩ ↦ ⟨(banachStoneHomeomorph T).symm⟩⟩

end BanachStone

end ContinuousMap

/-! ### Strictness over multiplicative algebra isomorphisms -/

namespace BoundedContinuousFunction

/-- On any nonempty topological space `X`, negation `LinearIsometryEquiv.neg 𝕜` on `X →ᵇ 𝕜` is a
surjective `𝕜`-linear isometry that fails to preserve multiplication. -/
theorem not_map_mul_negLinearIsometryEquiv {X 𝕜 : Type*} [TopologicalSpace X] [Nonempty X]
    [RCLike 𝕜] :
    ¬ ∀ f g : X →ᵇ 𝕜,
      LinearIsometryEquiv.neg 𝕜 (f * g) =
        LinearIsometryEquiv.neg 𝕜 f * LinearIsometryEquiv.neg 𝕜 g := by
  intro hmul
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : (-1 : 𝕜) = 1 := by simpa using DFunLike.congr_fun (hmul 1 1) x₀
  have h2 : (2 : 𝕜) = 0 := by linear_combination -h1
  exact two_ne_zero h2

end BoundedContinuousFunction

namespace ContinuousMap

section NegWitness

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- On any nonempty compact space `X`, negation `LinearIsometryEquiv.neg 𝕜` on `C(X, 𝕜)` is a
surjective `𝕜`-linear isometry that fails to preserve multiplication. -/
theorem not_map_mul_negLinearIsometryEquiv [Nonempty X] :
    ¬ ∀ f g : C(X, 𝕜),
      LinearIsometryEquiv.neg 𝕜 (f * g) =
        LinearIsometryEquiv.neg 𝕜 f * LinearIsometryEquiv.neg 𝕜 g := by
  intro hmul
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : (-1 : 𝕜) = 1 := by simpa using DFunLike.congr_fun (hmul 1 1) x₀
  have h2 : (2 : 𝕜) = 0 := by linear_combination -h1
  exact two_ne_zero h2

/-- On a compact Hausdorff space `X`, the Banach–Stone homeomorphism of negation on `C(X, 𝕜)` is
`Homeomorph.refl X`. -/
@[simp, grind =]
theorem banachStoneHomeomorph_neg [T2Space X] :
    banachStoneHomeomorph (LinearIsometryEquiv.neg 𝕜 : C(X, 𝕜) ≃ₗᵢ[𝕜] C(X, 𝕜)) =
      Homeomorph.refl X :=
  (eq_banachStone_of_forall_apply_eq _ (u := -1) (fun _ ↦ by simp)
    fun f x ↦ by simp).1

/-- On a compact Hausdorff space `X`, the Banach–Stone weight of negation on `C(X, 𝕜)` is `-1`. -/
@[simp, grind =]
theorem banachStoneWeight_neg [T2Space X] :
    banachStoneWeight (LinearIsometryEquiv.neg 𝕜 : C(X, 𝕜) ≃ₗᵢ[𝕜] C(X, 𝕜)) = -1 := by
  rw [banachStoneWeight_eq_apply_one]
  rfl

end NegWitness

/-- Concrete witness on `[0, 1]`: there exists a surjective `ℝ`-linear isometry of `C([0, 1], ℝ)`
that fails to preserve multiplication. -/
theorem exists_linearIsometryEquiv_not_map_mul_Icc :
    ∃ T : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₗᵢ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ),
      ¬ ∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ), T (f * g) = T f * T g :=
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  ⟨LinearIsometryEquiv.neg ℝ, not_map_mul_negLinearIsometryEquiv⟩

end ContinuousMap

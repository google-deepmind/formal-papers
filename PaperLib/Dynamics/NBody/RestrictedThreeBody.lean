module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Synodic Planar Restricted Three-Body and Hill Systems

Planar circular restricted three-body problem (RTBP) and Hill's lunar problem on
`EuclideanSpace ℝ (Fin 2)` in rotating synodic coordinates: planar symmetries and curve
derivatives, synodic RTBP potential and Fréchet gradient, Jacobi conservation and Hill-region
confinement, synodic time-reversal symmetry, classification of the five Lagrange equilibria
(`Nat.card = 5`), Hill's lunar system with double reflection symmetry and two equilibria
(`Nat.card = 2`) at critical Jacobi constant $3^{4/3}$, and the $\mu \to 1^-$ blow-up limit.

## Main declarations

- `Dynamics.planarVec`, `Dynamics.norm_sq_eq_coords`, `Dynamics.planarJ`, `Dynamics.planarReflX`,
  `Dynamics.planarReflY`, `Dynamics.planarSwap`, `Dynamics.hasDerivWithinAt_planarVec_iff`,
  `Dynamics.hasDerivAt_planarVec_iff`: planar Euclidean operations and curve derivatives.
- `Dynamics.rtbpPrimary1`, `Dynamics.rtbpPrimary2`, `Dynamics.rtbpPotential`,
  `Dynamics.rtbpPotential_eq_barycentric`, `Dynamics.rtbpPotentialGrad`,
  `Dynamics.hasFDerivAt_rtbpPotential`, `Dynamics.rtbpJacobi`, `Dynamics.rtbpHillRegion`,
  `Dynamics.IsRTBPSolutionOn`, `Dynamics.rtbpJacobi_congr_on`,
  `Dynamics.IsRTBPSolutionOn.rtbpJacobi_derivWithin_congr`,
  `Dynamics.IsRTBPSolutionOn.rtbpJacobi_deriv_congr`,
  `Dynamics.IsRTBPSolutionOn.planarReflX_time_rev`: synodic RTBP calculus and conservation.
- `Dynamics.IsRTBPEquilibrium`, `Dynamics.rtbpTriangularL4`, `Dynamics.rtbpTriangularL5`,
  `Dynamics.existsUnique_rtbpCollinearL2`, `Dynamics.existsUnique_rtbpCollinearL1`,
  `Dynamics.existsUnique_rtbpCollinearL3`, `Dynamics.rtbpCollinearL1`, `Dynamics.rtbpCollinearL2`,
  `Dynamics.rtbpCollinearL3`, `Dynamics.natCard_rtbpEquilibrium`: the five Lagrange equilibria.
- `Dynamics.hillPotential`, `Dynamics.hillPotentialGrad`, `Dynamics.hasFDerivAt_hillPotential`,
  `Dynamics.hillJacobi`, `Dynamics.planarHillRegion`, `Dynamics.IsHillSolutionOn`,
  `Dynamics.IsHillSolutionOn.planarReflX_time_rev`,
  `Dynamics.IsHillSolutionOn.planarReflY_time_rev`, `Dynamics.IsHillEquilibrium`, `Dynamics.hillL1`,
  `Dynamics.hillL2`, `Dynamics.hillCriticalJacobi`, `Dynamics.isHillEquilibrium_iff`,
  `Dynamics.natCard_hillEquilibrium`, `Dynamics.tendsto_rtbpPotential_rescaled_hillPotential`:
  planar Hill system, symmetries, equilibria, and $\mu \to 1^-$ scaling limit.

## References

* Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler, *Generalised analytical results on
  $n$-ejection-collision orbits in the RTBP. Analysis of bifurcations*, arXiv:2203.02950 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Topology
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section PlanarEuclidean

/-- Planar Euclidean vector $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (x y : ℝ) : E₂ := !₂[x, y]

lemma planarVec_def (x y : ℝ) : planarVec x y = !₂[x, y] := by rfl

@[simp, grind =] lemma planarVec_zero_apply (x y : ℝ) : planarVec x y 0 = x := by rfl

@[simp, grind =] lemma planarVec_one_apply (x y : ℝ) : planarVec x y 1 = y := by rfl

lemma planarVec_ext {q₁ q₂ : E₂} (h0 : q₁ 0 = q₂ 0) (h1 : q₁ 1 = q₂ 1) : q₁ = q₂ := by
  ext i; fin_cases i <;> assumption

@[simp, grind =] lemma planarVec_zero_zero : planarVec 0 0 = 0 := by exact planarVec_ext rfl rfl

@[simp, grind =] lemma planarVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ + planarVec x₂ y₂ = planarVec (x₁ + x₂) (y₁ + y₂) := by
  exact planarVec_ext rfl rfl

@[simp, grind =] lemma planarVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ - planarVec x₂ y₂ = planarVec (x₁ - x₂) (y₁ - y₂) := by
  exact planarVec_ext rfl rfl

@[simp, grind =] lemma planarVec_neg (x y : ℝ) : -planarVec x y = planarVec (-x) (-y) := by
  exact planarVec_ext rfl rfl

@[simp, grind =] lemma planarVec_smul (c x y : ℝ) :
    c • planarVec x y = planarVec (c * x) (c * y) := by exact planarVec_ext rfl rfl

lemma planarVec_eta (q : E₂) : planarVec (q 0) (q 1) = q := by exact planarVec_ext rfl rfl

@[simp, grind =] lemma planarVec_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarVec x₁ y₁ = planarVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  exact ⟨fun h ↦ ⟨by simpa using congr_arg (· 0) h, by simpa using congr_arg (· 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp, grind =] lemma planarVec_eq_zero_iff {x y : ℝ} : planarVec x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← planarVec_zero_zero, planarVec_ext_iff]

/-- Squared Euclidean norm in terms of coordinates: $\|q\|^2 = q_0^2 + q_1^2$. -/
lemma norm_sq_eq_coords (q : E₂) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp, grind =] lemma norm_planarVec_sq (x y : ℝ) : ‖planarVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_coords, planarVec_zero_apply, planarVec_one_apply]

lemma norm_planarVec (x y : ℝ) : ‖planarVec x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_planarVec_sq]

private lemma inner_eq_coords (q v : E₂) : ⟪q, v⟫ = q 0 * v 0 + q 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp, grind =] lemma inner_planarVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarVec x₁ y₁, planarVec x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by rw [inner_eq_coords]; simp

/-- Standard $90^\circ$ counterclockwise rotation $J(v_0, v_1) = (-v_1, v_0)$ on $\mathbb{R}^2$. -/
def planarJ (v : E₂) : E₂ := planarVec (-v 1) (v 0)

/-- Reflection $R_x(v_0, v_1) = (v_0, -v_1)$ across the horizontal axis on $\mathbb{R}^2$. -/
def planarReflX (v : E₂) : E₂ := planarVec (v 0) (-v 1)

/-- Reflection $R_y(v_0, v_1) = (-v_0, v_1)$ across the vertical axis on $\mathbb{R}^2$. -/
def planarReflY (v : E₂) : E₂ := planarVec (-v 0) (v 1)

/-- Diagonal reflection $S(v_0, v_1) = (v_1, v_0)$ swapping planar coordinates on $\mathbb{R}^2$. -/
def planarSwap (v : E₂) : E₂ := planarVec (v 1) (v 0)

lemma planarJ_def (v : E₂) : planarJ v = planarVec (-v 1) (v 0) := by rfl

lemma planarReflX_def (v : E₂) : planarReflX v = planarVec (v 0) (-v 1) := by rfl

lemma planarReflY_def (v : E₂) : planarReflY v = planarVec (-v 0) (v 1) := by rfl

lemma planarSwap_def (v : E₂) : planarSwap v = planarVec (v 1) (v 0) := by rfl

@[simp, grind =] lemma planarJ_zero_apply (v : E₂) : planarJ v 0 = -v 1 := by rfl

@[simp, grind =] lemma planarJ_one_apply (v : E₂) : planarJ v 1 = v 0 := by rfl

@[simp, grind =] lemma planarReflX_zero_apply (v : E₂) : planarReflX v 0 = v 0 := by rfl

@[simp, grind =] lemma planarReflX_one_apply (v : E₂) : planarReflX v 1 = -v 1 := by rfl

@[simp, grind =] lemma planarReflY_zero_apply (v : E₂) : planarReflY v 0 = -v 0 := by rfl

@[simp, grind =] lemma planarReflY_one_apply (v : E₂) : planarReflY v 1 = v 1 := by rfl

@[simp, grind =] lemma planarSwap_zero_apply (v : E₂) : planarSwap v 0 = v 1 := by rfl

@[simp, grind =] lemma planarSwap_one_apply (v : E₂) : planarSwap v 1 = v 0 := by rfl

@[simp, grind =] lemma planarJ_planarVec (x y : ℝ) :
    planarJ (planarVec x y) = planarVec (-y) x := by rfl

@[simp, grind =] lemma planarReflX_planarVec (x y : ℝ) :
    planarReflX (planarVec x y) = planarVec x (-y) := by rfl

@[simp, grind =] lemma planarReflY_planarVec (x y : ℝ) :
    planarReflY (planarVec x y) = planarVec (-x) y := by rfl

@[simp, grind =] lemma planarSwap_planarVec (x y : ℝ) :
    planarSwap (planarVec x y) = planarVec y x := by rfl

@[simp, grind =] lemma planarJ_zero : planarJ 0 = 0 := by exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarReflX_zero : planarReflX 0 = 0 := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarReflY_zero : planarReflY 0 = 0 := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarJ_neg (v : E₂) : planarJ (-v) = -planarJ v := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarReflX_sub (u v : E₂) :
    planarReflX (u - v) = planarReflX u - planarReflX v := by
  exact planarVec_ext (by simp) (by simp; ring)

@[simp, grind =] lemma planarJ_planarJ (v : E₂) : planarJ (planarJ v) = -v := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarReflX_planarReflX (v : E₂) : planarReflX (planarReflX v) = v := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarReflY_planarReflY (v : E₂) : planarReflY (planarReflY v) = v := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma planarSwap_planarSwap (v : E₂) : planarSwap (planarSwap v) = v := by
  exact planarVec_ext (by simp) (by simp)

lemma planarJ_planarReflX (v : E₂) : planarJ (planarReflX v) = -planarReflX (planarJ v) := by
  exact planarVec_ext (by simp) (by simp)

lemma planarJ_planarReflY (v : E₂) : planarJ (planarReflY v) = -planarReflY (planarJ v) := by
  exact planarVec_ext (by simp) (by simp)

@[simp, grind =] lemma norm_planarJ (v : E₂) : ‖planarJ v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coords,
    norm_sq_eq_coords]; simp [add_comm]

@[simp, grind =] lemma norm_planarReflX (v : E₂) : ‖planarReflX v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coords,
    norm_sq_eq_coords]; simp

@[simp, grind =] lemma norm_planarReflY (v : E₂) : ‖planarReflY v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coords,
    norm_sq_eq_coords]; simp

@[simp, grind =] lemma norm_planarSwap (v : E₂) : ‖planarSwap v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_coords,
    norm_sq_eq_coords]; simp [add_comm]

@[simp, grind =] lemma planarReflX_eq_zero_iff {v : E₂} : planarReflX v = 0 ↔ v = 0 := by
  exact ⟨fun h ↦ by simpa using congr_arg planarReflX h, fun h ↦ by simp [h]⟩

@[simp, grind =] lemma planarReflY_eq_zero_iff {v : E₂} : planarReflY v = 0 ↔ v = 0 := by
  exact ⟨fun h ↦ by simpa using congr_arg planarReflY h, fun h ↦ by simp [h]⟩

/-- Pointwise orthogonality $\langle v, J v \rangle = 0$ on $\mathbb{R}^2$. -/
@[simp, grind =] lemma inner_self_planarJ (v : E₂) : ⟪v, planarJ v⟫ = 0 := by
  rw [inner_eq_coords]; simp; ring

/-- Pointwise orthogonality $\langle J v, v \rangle = 0$ on $\mathbb{R}^2$. -/
@[simp, grind =] lemma inner_planarJ_self (v : E₂) : ⟪planarJ v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_planarJ]

private lemma hasDerivWithinAt_coords_iff {q : ℝ → E₂} {v : E₂} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt q v S t ↔
      HasDerivWithinAt (fun s ↦ q s 0) (v 0) S t ∧ HasDerivWithinAt (fun s ↦ q s 1) (v 1) S t := by
  have hb : ∀ u : E₂, u 0 • planarVec 1 0 + u 1 • planarVec 0 1 = u :=
    fun u ↦ planarVec_ext (by simp) (by simp)
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have p0 := (innerSL ℝ (planarVec 1 0)).hasFDerivAt.comp_hasDerivWithinAt t h
    have p1 := (innerSL ℝ (planarVec 0 1)).hasFDerivAt.comp_hasDerivWithinAt t h
    refine ⟨p0.congr_of_eventuallyEq (.of_forall fun _ ↦ ?_) ?_ |>.congr_deriv ?_,
            p1.congr_of_eventuallyEq (.of_forall fun _ ↦ ?_) ?_ |>.congr_deriv ?_⟩ <;>
      simp [inner_eq_coords]
  · have hs := (h0.smul_const (planarVec 1 0)).add (h1.smul_const (planarVec 0 1))
    exact hs.congr_of_eventuallyEq (.of_forall fun s ↦ (hb (q s)).symm) (hb (q t)).symm
      |>.congr_deriv (hb v)

/-- Componentwise characterization of `HasDerivWithinAt` for `planarVec`-constructed curves. -/
@[simp] theorem hasDerivWithinAt_planarVec_iff {x y : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ planarVec (x s) (y s)) (planarVec a b) S t ↔
      HasDerivWithinAt x a S t ∧ HasDerivWithinAt y b S t := by exact hasDerivWithinAt_coords_iff

/-- Componentwise characterization of `HasDerivAt` for `planarVec`-constructed curves. -/
@[simp] theorem hasDerivAt_planarVec_iff {x y : ℝ → ℝ} {a b : ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ planarVec (x s) (y s)) (planarVec a b) t ↔
      HasDerivAt x a t ∧ HasDerivAt y b t := by
  simp_rw [← hasDerivWithinAt_univ]; exact hasDerivWithinAt_planarVec_iff

private noncomputable def planarCLM (a b c d : ℝ) : E₂ →L[ℝ] E₂ :=
  (innerSL ℝ (planarVec a b)).smulRight (planarVec 1 0) +
    (innerSL ℝ (planarVec c d)).smulRight (planarVec 0 1)

private lemma planarCLM_apply (a b c d : ℝ) (v : E₂) :
    planarCLM a b c d v = planarVec (a * v 0 + b * v 1) (c * v 0 + d * v 1) :=
  planarVec_ext (by simp [planarCLM, inner_eq_coords]) (by simp [planarCLM, inner_eq_coords])

private lemma hasFDerivAt_div_norm_sub (c : ℝ) (p : E₂) {q : E₂} (hq : q ≠ p) :
    HasFDerivAt (fun y ↦ c / ‖y - p‖) ((-(c / ‖q - p‖ ^ 3)) • innerSL ℝ (q - p)) q := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hq
  have hinv := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hsub)).comp_hasFDerivAt (q - p)
    (TauCeti.hasFDerivAt_norm_of_ne hsub)).comp q ((hasFDerivAt_id q).sub_const p)
  refine (hinv.const_mul c).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [div_eq_mul_inv]) |>.congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul]; field_simp

private lemma hasDerivWithinAt_synodicJacobi {V : E₂ → ℝ} {gradV : E₂ → E₂} {q q' : ℝ → E₂}
    {S : Set ℝ} {t : ℝ} (hV : HasFDerivAt V (innerSL ℝ (gradV (q t))) (q t))
    (hdq : HasDerivWithinAt q (q' t) S t)
    (hdv : HasDerivWithinAt q' (gradV (q t) - (2 : ℝ) • planarJ (q' t)) S t) :
    HasDerivWithinAt (fun s ↦ 2 * V (q s) - ‖q' s‖ ^ 2) 0 S t := by
  have hpot : HasDerivWithinAt (fun s ↦ V (q s)) (⟪gradV (q t), q' t⟫) S t := by
    simpa [Function.comp_def] using hV.comp_hasDerivWithinAt t hdq
  have hkin : HasDerivWithinAt (fun s ↦ ‖q' s‖ ^ 2)
      (2 * ⟪q' t, gradV (q t) - (2 : ℝ) • planarJ (q' t)⟫) S t :=
    ((hasStrictFDerivAt_norm_sq (q' t)).hasFDerivAt.comp_hasDerivWithinAt t hdv).congr_deriv
      (by simp [nsmul_eq_mul])
  refine ((hpot.const_mul 2).sub hkin).congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_right, inner_self_planarJ, mul_zero, sub_zero,
    real_inner_comm (q' t), sub_self]

private lemma const_of_hasDerivWithinAt_zero {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hf : ∀ u ∈ S, HasDerivWithinAt f 0 S u) {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) : f t = f s :=
  sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf (C := 0) (fun _ _ ↦ by simp) hs ht

private lemma synodic_refl_time_rev (L : E₂ →L[ℝ] E₂) (gradV : E₂ → E₂)
    (hgrad : ∀ x, gradV (L x) = L (gradV x)) (hJ : ∀ v, L (planarJ v) = -planarJ (L v))
    {S : Set ℝ} {q q' : ℝ → E₂} (hdq : ∀ t ∈ S, HasDerivWithinAt q (q' t) S t)
    (hdv : ∀ t ∈ S, HasDerivWithinAt q' (gradV (q t) - (2 : ℝ) • planarJ (q' t)) S t) (t₀ : ℝ) :
    ∃ w' : ℝ → E₂,
      (∀ t ∈ {s | t₀ - s ∈ S},
        HasDerivWithinAt (fun s ↦ L (q (t₀ - s))) (w' t) {s | t₀ - s ∈ S} t) ∧
      (∀ t ∈ {s | t₀ - s ∈ S}, HasDerivWithinAt w'
        (gradV (L (q (t₀ - t))) - (2 : ℝ) • planarJ (w' t)) {s | t₀ - s ∈ S} t) := by
  let S' : Set ℝ := {s | t₀ - s ∈ S}
  have hφ : ∀ t : ℝ, HasDerivWithinAt (fun s ↦ t₀ - s) (-1) S' t := fun t ↦
    (((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).congr_deriv (by ring)).hasDerivWithinAt
  refine ⟨fun t ↦ -L (q' (t₀ - t)), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (L.hasFDerivAt.comp_hasDerivWithinAt t ((hdq (t₀ - t) ht).scomp t (hφ t)
      (fun _ hs ↦ hs))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl |>.congr_deriv (by simp)
  · refine ((-L).hasFDerivAt.comp_hasDerivWithinAt t ((hdv (t₀ - t) ht).scomp t (hφ t)
      (fun _ hs ↦ hs))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl |>.congr_deriv ?_
    rw [neg_apply, neg_smul, one_smul, map_neg, neg_neg, map_sub, map_smul, hgrad, hJ,
      planarJ_neg, smul_neg]

private lemma eq_of_pow_three_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) :
    a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pow_lt_pow_left₀ hlt ha (by decide : 3 ≠ 0)]
  · linarith [pow_lt_pow_left₀ hgt hb (by decide : 3 ≠ 0)]

end PlanarEuclidean

section RTBP

/-- Position $P_1(\mu) = (\mu, 0)$ of the first primary (mass $1 - \mu$) in synodic coordinates. -/
def rtbpPrimary1 (μ : ℝ) : E₂ := planarVec μ 0

/-- Position $P_2(\mu) = (\mu - 1, 0)$ of the second primary (mass $\mu$) in synodic coordinates. -/
def rtbpPrimary2 (μ : ℝ) : E₂ := planarVec (μ - 1) 0

lemma rtbpPrimary1_def (μ : ℝ) : rtbpPrimary1 μ = planarVec μ 0 := by rfl

lemma rtbpPrimary2_def (μ : ℝ) : rtbpPrimary2 μ = planarVec (μ - 1) 0 := by rfl

@[simp, grind =] lemma rtbpPrimary1_zero_apply (μ : ℝ) : rtbpPrimary1 μ 0 = μ := by rfl

@[simp, grind =] lemma rtbpPrimary1_one_apply (μ : ℝ) : rtbpPrimary1 μ 1 = 0 := by rfl

@[simp, grind =] lemma rtbpPrimary2_zero_apply (μ : ℝ) : rtbpPrimary2 μ 0 = μ - 1 := by rfl

@[simp, grind =] lemma rtbpPrimary2_one_apply (μ : ℝ) : rtbpPrimary2 μ 1 = 0 := by rfl

@[simp, grind =] lemma planarReflX_rtbpPrimary1 (μ : ℝ) :
    planarReflX (rtbpPrimary1 μ) = rtbpPrimary1 μ := by exact planarVec_ext rfl (by simp)

@[simp, grind =] lemma planarReflX_rtbpPrimary2 (μ : ℝ) :
    planarReflX (rtbpPrimary2 μ) = rtbpPrimary2 μ := by exact planarVec_ext rfl (by simp)

/-- Synodic effective potential $\Omega_\mu(q)$ of the planar circular restricted three-body
problem. -/
noncomputable def rtbpPotential (μ : ℝ) (q : E₂) : ℝ :=
  (1 / 2) * (q 0 ^ 2 + q 1 ^ 2) + (1 - μ) / ‖q - rtbpPrimary1 μ‖ +
    μ / ‖q - rtbpPrimary2 μ‖ + (1 / 2) * μ * (1 - μ)

lemma rtbpPotential_def (μ : ℝ) (q : E₂) :
    rtbpPotential μ q = (1 / 2) * (q 0 ^ 2 + q 1 ^ 2) + (1 - μ) / ‖q - rtbpPrimary1 μ‖ +
      μ / ‖q - rtbpPrimary2 μ‖ + (1 / 2) * μ * (1 - μ) := by rfl

/-- Barycentric polar-moment identity for `Dynamics.rtbpPotential`. -/
theorem rtbpPotential_eq_barycentric (μ : ℝ) (q : E₂) :
    rtbpPotential μ q =
      (1 / 2) * ((1 - μ) * ‖q - rtbpPrimary1 μ‖ ^ 2 + μ * ‖q - rtbpPrimary2 μ‖ ^ 2) +
        (1 - μ) / ‖q - rtbpPrimary1 μ‖ + μ / ‖q - rtbpPrimary2 μ‖ := by
  rw [rtbpPotential_def, norm_sq_eq_coords, norm_sq_eq_coords]
  simp only [PiLp.sub_apply, rtbpPrimary1_zero_apply, rtbpPrimary1_one_apply,
    rtbpPrimary2_zero_apply, rtbpPrimary2_one_apply]; ring

private lemma norm_planarReflX_sub_primaries (μ : ℝ) (q : E₂) :
    ‖planarReflX q - rtbpPrimary1 μ‖ = ‖q - rtbpPrimary1 μ‖ ∧
      ‖planarReflX q - rtbpPrimary2 μ‖ = ‖q - rtbpPrimary2 μ‖ :=
  ⟨by conv_lhs => rw [← planarReflX_rtbpPrimary1 μ, ← planarReflX_sub, norm_planarReflX],
   by conv_lhs => rw [← planarReflX_rtbpPrimary2 μ, ← planarReflX_sub, norm_planarReflX]⟩

@[simp, grind =] lemma rtbpPotential_planarReflX (μ : ℝ) (q : E₂) :
    rtbpPotential μ (planarReflX q) = rtbpPotential μ q := by
  obtain ⟨h1, h2⟩ := norm_planarReflX_sub_primaries μ q; simp [rtbpPotential_def, h1, h2]

/-- Gradient vector field $\nabla \Omega_\mu(q)$ of `Dynamics.rtbpPotential`. -/
noncomputable def rtbpPotentialGrad (μ : ℝ) (q : E₂) : E₂ :=
  planarVec (q 0 - (1 - μ) * (q 0 - μ) / ‖q - rtbpPrimary1 μ‖ ^ 3 -
      μ * (q 0 - μ + 1) / ‖q - rtbpPrimary2 μ‖ ^ 3)
    (q 1 - (1 - μ) * q 1 / ‖q - rtbpPrimary1 μ‖ ^ 3 - μ * q 1 / ‖q - rtbpPrimary2 μ‖ ^ 3)

lemma rtbpPotentialGrad_def (μ : ℝ) (q : E₂) :
    rtbpPotentialGrad μ q =
      planarVec (q 0 - (1 - μ) * (q 0 - μ) / ‖q - rtbpPrimary1 μ‖ ^ 3 -
          μ * (q 0 - μ + 1) / ‖q - rtbpPrimary2 μ‖ ^ 3)
        (q 1 - (1 - μ) * q 1 / ‖q - rtbpPrimary1 μ‖ ^ 3 -
          μ * q 1 / ‖q - rtbpPrimary2 μ‖ ^ 3) := by rfl

@[simp, grind =] lemma rtbpPotentialGrad_zero_apply (μ : ℝ) (q : E₂) :
    rtbpPotentialGrad μ q 0 = q 0 - (1 - μ) * (q 0 - μ) / ‖q - rtbpPrimary1 μ‖ ^ 3 -
      μ * (q 0 - μ + 1) / ‖q - rtbpPrimary2 μ‖ ^ 3 := by rfl

@[simp, grind =] lemma rtbpPotentialGrad_one_apply (μ : ℝ) (q : E₂) :
    rtbpPotentialGrad μ q 1 = q 1 - (1 - μ) * q 1 / ‖q - rtbpPrimary1 μ‖ ^ 3 -
      μ * q 1 / ‖q - rtbpPrimary2 μ‖ ^ 3 := by rfl

@[simp, grind =] lemma rtbpPotentialGrad_planarReflX (μ : ℝ) (q : E₂) :
    rtbpPotentialGrad μ (planarReflX q) = planarReflX (rtbpPotentialGrad μ q) := by
  obtain ⟨h1, h2⟩ := norm_planarReflX_sub_primaries μ q
  exact planarVec_ext (by simp [h1, h2])
    (by simp only [rtbpPotentialGrad_one_apply, planarReflX_one_apply, h1, h2]; ring)

/-- Fréchet derivative of `Dynamics.rtbpPotential` away from $P_1(\mu)$ and $P_2(\mu)$. -/
theorem hasFDerivAt_rtbpPotential (μ : ℝ) {q : E₂}
    (hq₁ : q ≠ rtbpPrimary1 μ) (hq₂ : q ≠ rtbpPrimary2 μ) :
    HasFDerivAt (rtbpPotential μ) (innerSL ℝ (rtbpPotentialGrad μ q)) q := by
  have hcent : HasFDerivAt (fun y : E₂ ↦ (1 / 2) * (y 0 ^ 2 + y 1 ^ 2)) (innerSL ℝ q) q := by
    refine ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y ↦ by simp [norm_sq_eq_coords]) |>.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine (((hcent.add (hasFDerivAt_div_norm_sub (1 - μ) (rtbpPrimary1 μ) hq₁)).add
    (hasFDerivAt_div_norm_sub μ (rtbpPrimary2 μ) hq₂)).add_const
    ((1 / 2) * μ * (1 - μ))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_eq_coords,
    PiLp.sub_apply, rtbpPrimary1_zero_apply, rtbpPrimary1_one_apply, rtbpPrimary2_zero_apply,
    rtbpPrimary2_one_apply, rtbpPotentialGrad_zero_apply, rtbpPotentialGrad_one_apply, sub_zero]
  ring

/-- Chain rule for `Dynamics.rtbpPotential` along a curve with `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_rtbpPotential_comp (μ : ℝ) {q : ℝ → E₂} {q' : E₂} {S : Set ℝ} {t : ℝ}
    (hq₁ : q t ≠ rtbpPrimary1 μ) (hq₂ : q t ≠ rtbpPrimary2 μ) (hd : HasDerivWithinAt q q' S t) :
    HasDerivWithinAt (fun s ↦ rtbpPotential μ (q s)) (⟪rtbpPotentialGrad μ (q t), q'⟫) S t := by
  simpa [Function.comp_def] using (hasFDerivAt_rtbpPotential μ hq₁ hq₂).comp_hasDerivWithinAt t hd

/-- Jacobi integral $C_\mu(q, v) = 2\Omega_\mu(q) - \|v\|^2$ of the synodic RTBP. -/
noncomputable def rtbpJacobi (μ : ℝ) (q v : E₂) : ℝ := 2 * rtbpPotential μ q - ‖v‖ ^ 2

lemma rtbpJacobi_def (μ : ℝ) (q v : E₂) : rtbpJacobi μ q v = 2 * rtbpPotential μ q - ‖v‖ ^ 2 := by
  rfl

/-- Hill region $\mathcal{R}_\mu(C) = \{q \notin \{P_1, P_2\} \mid C \le 2\Omega_\mu(q)\}$. -/
def rtbpHillRegion (μ C : ℝ) : Set E₂ :=
  {q | q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ C ≤ 2 * rtbpPotential μ q}

lemma rtbpHillRegion_def (μ C : ℝ) : rtbpHillRegion μ C =
    {q | q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ C ≤ 2 * rtbpPotential μ q} := by rfl

@[simp, grind =] lemma mem_rtbpHillRegion_iff {μ C : ℝ} {q : E₂} :
    q ∈ rtbpHillRegion μ C ↔
      q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ C ≤ 2 * rtbpPotential μ q := by rfl

/-- Synodic planar circular restricted three-body solution predicate on $S \subset \mathbb{R}$. -/
def IsRTBPSolutionOn (μ : ℝ) (S : Set ℝ) (q : ℝ → E₂) : Prop :=
  (∀ t ∈ S, q t ≠ rtbpPrimary1 μ ∧ q t ≠ rtbpPrimary2 μ) ∧
    ∃ q' : ℝ → E₂, (∀ t ∈ S, HasDerivWithinAt q (q' t) S t) ∧
      (∀ t ∈ S, HasDerivWithinAt q' (rtbpPotentialGrad μ (q t) - (2 : ℝ) • planarJ (q' t)) S t)

lemma isRTBPSolutionOn_def (μ : ℝ) (S : Set ℝ) (q : ℝ → E₂) :
    IsRTBPSolutionOn μ S q = ((∀ t ∈ S, q t ≠ rtbpPrimary1 μ ∧ q t ≠ rtbpPrimary2 μ) ∧
      ∃ q', (∀ t ∈ S, HasDerivWithinAt q (q' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt q'
          (rtbpPotentialGrad μ (q t) - (2 : ℝ) • planarJ (q' t)) S t)) := by rfl

/-- The Jacobi integral has zero derivative within $S$ along any synodic RTBP trajectory. -/
theorem hasDerivWithinAt_rtbpJacobi (μ : ℝ) {q q' : ℝ → E₂} {S : Set ℝ} {t : ℝ}
    (hq₁ : q t ≠ rtbpPrimary1 μ) (hq₂ : q t ≠ rtbpPrimary2 μ) (hdq : HasDerivWithinAt q (q' t) S t)
    (hdv : HasDerivWithinAt q' (rtbpPotentialGrad μ (q t) - (2 : ℝ) • planarJ (q' t)) S t) :
    HasDerivWithinAt (fun s ↦ rtbpJacobi μ (q s) (q' s)) 0 S t :=
  hasDerivWithinAt_synodicJacobi (hasFDerivAt_rtbpPotential μ hq₁ hq₂) hdq hdv

/-- **Conservation of the Jacobi integral** on any convex time domain $S \subset \mathbb{R}$. -/
theorem rtbpJacobi_congr_on (μ : ℝ) {S : Set ℝ} (hS : Convex ℝ S) {q q' : ℝ → E₂}
    (hq : ∀ t ∈ S, q t ≠ rtbpPrimary1 μ ∧ q t ≠ rtbpPrimary2 μ)
    (hdq : ∀ t ∈ S, HasDerivWithinAt q (q' t) S t)
    (hdv : ∀ t ∈ S, HasDerivWithinAt q' (rtbpPotentialGrad μ (q t) - (2 : ℝ) • planarJ (q' t)) S t)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    rtbpJacobi μ (q t) (q' t) = rtbpJacobi μ (q s) (q' s) :=
  const_of_hasDerivWithinAt_zero hS
    (fun u hu ↦ hasDerivWithinAt_rtbpJacobi μ (hq u hu).1 (hq u hu).2 (hdq u hu) (hdv u hu)) ht hs

/-- **Jacobi conservation and Hill-region confinement (`UniqueDiffOn` form)**. -/
theorem IsRTBPSolutionOn.rtbpJacobi_derivWithin_congr {μ : ℝ} {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsRTBPSolutionOn μ S q) (hS : Convex ℝ S) (hud : UniqueDiffOn ℝ S)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    rtbpJacobi μ (q t) (derivWithin q S t) = rtbpJacobi μ (q s) (derivWithin q S s) ∧
      q t ∈ rtbpHillRegion μ (rtbpJacobi μ (q s) (derivWithin q S s)) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  rw [(hdq t ht).derivWithin (hud t ht), (hdq s hs).derivWithin (hud s hs)]
  have hC := rtbpJacobi_congr_on μ hS hq hdq hdv ht hs
  exact ⟨hC, (hq t ht).1, (hq t ht).2, by rw [← hC, rtbpJacobi_def]; linarith [sq_nonneg ‖q' t‖]⟩

/-- **Jacobi conservation and Hill-region confinement (`IsOpen` form)**. -/
theorem IsRTBPSolutionOn.rtbpJacobi_deriv_congr {μ : ℝ} {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsRTBPSolutionOn μ S q) (hS : Convex ℝ S) (hopen : IsOpen S)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    rtbpJacobi μ (q t) (deriv q t) = rtbpJacobi μ (q s) (deriv q s) ∧
      q t ∈ rtbpHillRegion μ (rtbpJacobi μ (q s) (deriv q s)) := by
  have h := hsol.rtbpJacobi_derivWithin_congr hS hopen.uniqueDiffOn ht hs
  rwa [derivWithin_of_isOpen hopen ht, derivWithin_of_isOpen hopen hs] at h

/-- **Synodic $x$-axis time-reversal reflection symmetry**: $t \mapsto R_x(q(t_0 - t))$ solves the
synodic RTBP on $\{t \mid t_0 - t \in S\}$. -/
theorem IsRTBPSolutionOn.planarReflX_time_rev {μ : ℝ} {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsRTBPSolutionOn μ S q) (t₀ : ℝ) :
    IsRTBPSolutionOn μ {t | t₀ - t ∈ S} (fun t ↦ planarReflX (q (t₀ - t))) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  have hL : ∀ v, planarCLM 1 0 0 (-1) v = planarReflX v := fun v ↦ by
    rw [planarCLM_apply]; exact planarVec_ext (by simp) (by simp)
  refine ⟨fun t ht ↦ ⟨fun h ↦ (hq _ ht).1 (by simpa using congr_arg planarReflX h),
      fun h ↦ (hq _ ht).2 (by simpa using congr_arg planarReflX h)⟩, ?_⟩
  simpa [hL] using synodic_refl_time_rev (planarCLM 1 0 0 (-1)) (rtbpPotentialGrad μ)
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflX]) hdq hdv t₀

end RTBP

section RTBPEquilibria

/-- Synodic equilibrium predicate: $q \notin \{P_1(\mu), P_2(\mu)\}$ and $\nabla \Omega_\mu(q) = 0$.
-/
def IsRTBPEquilibrium (μ : ℝ) (q : E₂) : Prop :=
  q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ rtbpPotentialGrad μ q = 0

lemma isRTBPEquilibrium_def (μ : ℝ) (q : E₂) : IsRTBPEquilibrium μ q =
    (q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ rtbpPotentialGrad μ q = 0) := by rfl

@[simp, grind =] lemma isRTBPEquilibrium_iff {μ : ℝ} {q : E₂} :
    IsRTBPEquilibrium μ q ↔
      q ≠ rtbpPrimary1 μ ∧ q ≠ rtbpPrimary2 μ ∧ rtbpPotentialGrad μ q = 0 := by rfl

/-- Constant trajectory at any RTBP equilibrium solves the synodic RTBP on every time domain $S$. -/
theorem IsRTBPEquilibrium.isRTBPSolutionOn_const {μ : ℝ} {q₀ : E₂}
    (hq₀ : IsRTBPEquilibrium μ q₀) (S : Set ℝ) : IsRTBPSolutionOn μ S (fun _ ↦ q₀) :=
  ⟨fun _ _ ↦ ⟨hq₀.1, hq₀.2.1⟩, fun _ ↦ 0, fun t _ ↦ hasDerivWithinAt_const t S q₀,
    fun t _ ↦ by simpa [hq₀.2.2] using hasDerivWithinAt_const t S (0 : E₂)⟩

/-- Equilateral triangular Lagrange equilibrium
$L_4(\mu) = (\mu - \frac{1}{2}, \frac{\sqrt{3}}{2})$. -/
noncomputable def rtbpTriangularL4 (μ : ℝ) : E₂ := planarVec (μ - 1 / 2) (√3 / 2)

/-- Equilateral triangular Lagrange equilibrium
$L_5(\mu) = (\mu - \frac{1}{2}, -\frac{\sqrt{3}}{2})$. -/
noncomputable def rtbpTriangularL5 (μ : ℝ) : E₂ := planarVec (μ - 1 / 2) (-√3 / 2)

lemma rtbpTriangularL4_def (μ : ℝ) : rtbpTriangularL4 μ = planarVec (μ - 1 / 2) (√3 / 2) := by rfl

lemma rtbpTriangularL5_def (μ : ℝ) : rtbpTriangularL5 μ = planarVec (μ - 1 / 2) (-√3 / 2) := by rfl

/-- $L_4(\mu)$ is a synodic equilibrium of the RTBP for every $\mu \in \mathbb{R}$. -/
theorem isRTBPEquilibrium_rtbpTriangularL4 (μ : ℝ) : IsRTBPEquilibrium μ (rtbpTriangularL4 μ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr1 : ‖rtbpTriangularL4 μ - rtbpPrimary1 μ‖ = 1 := by
    have hsq : ‖rtbpTriangularL4 μ - rtbpPrimary1 μ‖ ^ 2 = 1 := by
      rw [rtbpTriangularL4_def, rtbpPrimary1_def, planarVec_sub, norm_planarVec_sq]; nlinarith
    nlinarith [norm_nonneg (rtbpTriangularL4 μ - rtbpPrimary1 μ)]
  have hr2 : ‖rtbpTriangularL4 μ - rtbpPrimary2 μ‖ = 1 := by
    have hsq : ‖rtbpTriangularL4 μ - rtbpPrimary2 μ‖ ^ 2 = 1 := by
      rw [rtbpTriangularL4_def, rtbpPrimary2_def, planarVec_sub, norm_planarVec_sq]; nlinarith
    nlinarith [norm_nonneg (rtbpTriangularL4 μ - rtbpPrimary2 μ)]
  refine ⟨fun h ↦ by have h1 := congr_arg (· 1) h; simp [rtbpTriangularL4_def] at h1,
    fun h ↦ by have h1 := congr_arg (· 1) h; simp [rtbpTriangularL4_def] at h1,
    planarVec_ext ?_ ?_⟩
  · rw [rtbpPotentialGrad_zero_apply, hr1, hr2, rtbpTriangularL4_def]; simp; ring
  · rw [rtbpPotentialGrad_one_apply, hr1, hr2, rtbpTriangularL4_def]; simp; ring

/-- $L_5(\mu)$ is a synodic equilibrium of the RTBP for every $\mu \in \mathbb{R}$. -/
theorem isRTBPEquilibrium_rtbpTriangularL5 (μ : ℝ) : IsRTBPEquilibrium μ (rtbpTriangularL5 μ) := by
  have hL5 : rtbpTriangularL5 μ = planarReflX (rtbpTriangularL4 μ) :=
    planarVec_ext (by simp [rtbpTriangularL4_def, rtbpTriangularL5_def])
      (by simp [rtbpTriangularL4_def, rtbpTriangularL5_def]; ring)
  have hL4 := isRTBPEquilibrium_rtbpTriangularL4 μ
  rw [hL5, isRTBPEquilibrium_iff]
  exact ⟨fun h ↦ hL4.1 (by simpa using congr_arg planarReflX h),
    fun h ↦ hL4.2.1 (by simpa using congr_arg planarReflX h),
    by rw [rtbpPotentialGrad_planarReflX, hL4.2.2, planarReflX_zero]⟩

/-- Complete classification of off-axis ($q_1 \ne 0$) equilibria for $\mu \in (0, 1)$. -/
theorem isRTBPEquilibrium_off_axis_iff {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    {q : E₂} (hqy : q 1 ≠ 0) :
    IsRTBPEquilibrium μ q ↔ q = rtbpTriangularL4 μ ∨ q = rtbpTriangularL5 μ := by
  refine ⟨fun ⟨hq₁, hq₂, hgrad⟩ ↦ ?_, ?_⟩
  · have hr₁ : 0 < ‖q - rtbpPrimary1 μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₁)
    have hr₂ : 0 < ‖q - rtbpPrimary2 μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq₂)
    let A₁ := (1 - μ) * (1 - 1 / ‖q - rtbpPrimary1 μ‖ ^ 3)
    let A₂ := μ * (1 - 1 / ‖q - rtbpPrimary2 μ‖ ^ 3)
    have hg0 : A₁ * (q 0 - μ) + A₂ * (q 0 - μ + 1) = 0 := by
      have h0 := congr_arg (· 0) hgrad
      simp only [rtbpPotentialGrad_zero_apply, PiLp.zero_apply] at h0
      dsimp only [A₁, A₂]; linear_combination (norm := ring_nf) h0
    have hg1 : (A₁ + A₂) * q 1 = 0 := by
      have h1 := congr_arg (· 1) hgrad
      simp only [rtbpPotentialGrad_one_apply, PiLp.zero_apply] at h1
      dsimp only [A₁, A₂]; linear_combination (norm := ring_nf) h1
    have hA12 : A₁ + A₂ = 0 := (mul_eq_zero.mp hg1).resolve_right hqy
    have hA2 : A₂ = 0 := by linear_combination hg0 - (q 0 - μ) * hA12
    have hA1 : A₁ = 0 := by linarith
    have hr₁_eq : ‖q - rtbpPrimary1 μ‖ = 1 := eq_of_pow_three_eq hr₁.le zero_le_one <| by
      have hs : 1 - 1 / ‖q - rtbpPrimary1 μ‖ ^ 3 = 0 :=
        (mul_eq_zero.mp hA1).resolve_left (by linarith)
      simpa using ((div_eq_one_iff_eq (pow_pos hr₁ 3).ne').mp (sub_eq_zero.mp hs).symm).symm
    have hr₂_eq : ‖q - rtbpPrimary2 μ‖ = 1 := eq_of_pow_three_eq hr₂.le zero_le_one <| by
      have hs : 1 - 1 / ‖q - rtbpPrimary2 μ‖ ^ 3 = 0 := (mul_eq_zero.mp hA2).resolve_left hμ₀.ne'
      simpa using ((div_eq_one_iff_eq (pow_pos hr₂ 3).ne').mp (sub_eq_zero.mp hs).symm).symm
    have hsq₁ : (q 0 - μ) ^ 2 + q 1 ^ 2 = 1 := by
      simpa [hr₁_eq] using (norm_sq_eq_coords (q - rtbpPrimary1 μ)).symm
    have hsq₂ : (q 0 - (μ - 1)) ^ 2 + q 1 ^ 2 = 1 := by
      simpa [hr₂_eq] using (norm_sq_eq_coords (q - rtbpPrimary2 μ)).symm
    have hq0 : q 0 = μ - 1 / 2 := by nlinarith
    have hq1_sq : q 1 ^ 2 = (√3 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq1_sq with hq1 | hq1
    · left; exact planarVec_ext (by rw [rtbpTriangularL4_def]; exact hq0) hq1
    · right; exact planarVec_ext (by rw [rtbpTriangularL5_def]; exact hq0)
        (by rw [rtbpTriangularL5_def, planarVec_one_apply]; linarith)
  · rintro (rfl | rfl)
    · exact isRTBPEquilibrium_rtbpTriangularL4 μ
    · exact isRTBPEquilibrium_rtbpTriangularL5 μ

private noncomputable def rtbpCollinearFunc (μ x : ℝ) : ℝ :=
  x - (1 - μ) * (x - μ) / |x - μ| ^ 3 - μ * (x - μ + 1) / |x - μ + 1| ^ 3

private lemma rtbpCollinearFunc_one_sub_neg (μ x : ℝ) :
    rtbpCollinearFunc (1 - μ) (-x) = -rtbpCollinearFunc μ x := by
  unfold rtbpCollinearFunc
  have h1 : -x - (1 - μ) = -(x - μ + 1) := by ring
  have h2 : -(x - μ + 1) + 1 = -(x - μ) := by ring
  rw [h1, h2, abs_neg, abs_neg]; ring

private lemma isRTBPEquilibrium_collinear_iff (μ x : ℝ) :
    IsRTBPEquilibrium μ (planarVec x 0) ↔ x ≠ μ ∧ x ≠ μ - 1 ∧ rtbpCollinearFunc μ x = 0 := by
  have hn1 : ‖planarVec x 0 - rtbpPrimary1 μ‖ = |x - μ| := by
    rw [rtbpPrimary1_def, planarVec_sub, sub_zero, norm_planarVec]; simp [Real.sqrt_sq_eq_abs]
  have hn2 : ‖planarVec x 0 - rtbpPrimary2 μ‖ = |x - μ + 1| := by
    rw [rtbpPrimary2_def, planarVec_sub, sub_zero, norm_planarVec,
      show x - (μ - 1) = x - μ + 1 by ring]; simp [Real.sqrt_sq_eq_abs]
  rw [isRTBPEquilibrium_iff]
  exact ⟨fun ⟨h1, h2, hg⟩ ↦ ⟨fun hx ↦ h1 (by simp [hx, rtbpPrimary1_def]),
      fun hx ↦ h2 (by simp [hx, rtbpPrimary2_def]),
      by simpa [rtbpCollinearFunc, hn1, hn2] using congr_arg (· 0) hg⟩,
    fun ⟨hx1, hx2, hf⟩ ↦ ⟨fun h ↦ hx1 (by simpa using congr_arg (· 0) h),
      fun h ↦ hx2 (by simpa using congr_arg (· 0) h),
      planarVec_ext (by simpa [rtbpCollinearFunc, hn1, hn2] using hf) (by simp)⟩⟩

private lemma neg_div_abs_cube_lt {u₁ u₂ : ℝ} (hlt : u₁ < u₂)
    (hsame : (u₁ < 0 ∧ u₂ < 0) ∨ (0 < u₁ ∧ 0 < u₂)) :
    -u₁ / |u₁| ^ 3 < -u₂ / |u₂| ^ 3 := by
  rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg h1, abs_of_neg h2, show -u₁ / (-u₁) ^ 3 = 1 / (-u₁) ^ 2 by field_simp [h1.ne],
      show -u₂ / (-u₂) ^ 3 = 1 / (-u₂) ^ 2 by field_simp [h2.ne]]
    exact one_div_lt_one_div_of_lt (pow_pos (by linarith) 2)
      (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))
  · rw [abs_of_pos h1, abs_of_pos h2, show -u₁ / u₁ ^ 3 = -(1 / u₁ ^ 2) by field_simp [h1.ne'],
      show -u₂ / u₂ ^ 3 = -(1 / u₂ ^ 2) by field_simp [h2.ne'], neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (pow_pos h1 2) (pow_lt_pow_left₀ hlt h1.le (by decide))

private lemma existsUnique_collinear_on {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) {S : Set ℝ}
    (h1 : (∀ x ∈ S, x < μ) ∨ (∀ x ∈ S, μ < x))
    (h2 : (∀ x ∈ S, x < μ - 1) ∨ (∀ x ∈ S, μ - 1 < x))
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ S)
    (ha : rtbpCollinearFunc μ a ≤ 0) (hb : 0 ≤ rtbpCollinearFunc μ b) :
    ∃! x : ℝ, x ∈ S ∧ IsRTBPEquilibrium μ (planarVec x 0) := by
  have hne : ∀ x ∈ S, x ≠ μ ∧ x ≠ μ - 1 := fun x hx ↦
    ⟨by rcases h1 with h | h <;> linarith [h x hx], by rcases h2 with h | h <;> linarith [h x hx]⟩
  have heq : ∀ x, (x ∈ S ∧ IsRTBPEquilibrium μ (planarVec x 0)) ↔
      (x ∈ S ∧ rtbpCollinearFunc μ x = 0) := fun x ↦ by
    rw [isRTBPEquilibrium_collinear_iff]
    exact ⟨fun ⟨hx, _, _, hf⟩ ↦ ⟨hx, hf⟩, fun ⟨hx, hf⟩ ↦ ⟨hx, (hne x hx).1, (hne x hx).2, hf⟩⟩
  simp_rw [heq]
  have hmono : StrictMonoOn (rtbpCollinearFunc μ) S := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    have hg1 := neg_div_abs_cube_lt (u₁ := x₁ - μ) (u₂ := x₂ - μ) (by linarith) (h1.imp
      (fun h ↦ ⟨by linarith [h x₁ hx₁], by linarith [h x₂ hx₂]⟩)
      (fun h ↦ ⟨by linarith [h x₁ hx₁], by linarith [h x₂ hx₂]⟩))
    have hg2 := neg_div_abs_cube_lt (u₁ := x₁ - μ + 1) (u₂ := x₂ - μ + 1) (by linarith) (h2.imp
      (fun h ↦ ⟨by linarith [h x₁ hx₁], by linarith [h x₂ hx₂]⟩)
      (fun h ↦ ⟨by linarith [h x₁ hx₁], by linarith [h x₂ hx₂]⟩))
    have hm1 := mul_lt_mul_of_pos_left hg1 (show 0 < 1 - μ by linarith)
    have hm2 := mul_lt_mul_of_pos_left hg2 hμ₀
    have hf : ∀ x, rtbpCollinearFunc μ x =
        x + (1 - μ) * (-(x - μ) / |x - μ| ^ 3) + μ * (-(x - μ + 1) / |x - μ + 1| ^ 3) :=
      fun x ↦ by unfold rtbpCollinearFunc; ring
    rw [hf, hf]; linarith
  have hcont : ContinuousOn (rtbpCollinearFunc μ) (Set.Icc a b) := by
    unfold rtbpCollinearFunc
    exact ((continuousOn_id.sub ((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).div
      ((continuousOn_id.sub continuousOn_const).abs.pow 3) fun x hx ↦
      pow_ne_zero 3 (abs_ne_zero.mpr (sub_ne_zero.mpr (hne x (hsub hx)).1)))).sub
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
      continuousOn_const)).div (((continuousOn_id.sub continuousOn_const).add
      continuousOn_const).abs.pow 3) fun x hx ↦ pow_ne_zero 3 (abs_ne_zero.mpr
      (by have := (hne x (hsub hx)).2; intro h0; apply this; linarith))))
  obtain ⟨x₀, hx₀Icc, hx₀⟩ := intermediate_value_Icc hab hcont ⟨ha, hb⟩
  exact ⟨x₀, ⟨hsub hx₀Icc, hx₀⟩,
    fun y ⟨hyS, hy⟩ ↦ hmono.injOn hyS (hsub hx₀Icc) (hy.trans hx₀.symm)⟩

/-- **Unique collinear Euler equilibrium $L_2$** in $(-\infty, \mu - 1)$ for $\mu \in (0, 1)$. -/
theorem existsUnique_rtbpCollinearL2 {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! x : ℝ, x < μ - 1 ∧ IsRTBPEquilibrium μ (planarVec x 0) := by
  refine existsUnique_collinear_on hμ₀ hμ₁ (S := Set.Iio (μ - 1))
    (Or.inl fun x hx ↦ by simp only [Set.mem_Iio] at hx; linarith) (Or.inl fun _ hx ↦ hx)
    (a := μ - 2) (b := μ - 1 - μ / 2) (by linarith)
    (fun x hx ↦ show x < μ - 1 by linarith [hx.2]) ?_ ?_
  · unfold rtbpCollinearFunc; rw [show μ - 2 - μ = -2 by ring]; norm_num; linarith
  · unfold rtbpCollinearFunc
    have ht1 : (1 - μ) * (μ - 1 - μ / 2 - μ) / |μ - 1 - μ / 2 - μ| ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have ht2 : μ * (μ - 1 - μ / 2 - μ + 1) / |μ - 1 - μ / 2 - μ + 1| ^ 3 = -(4 / μ) := by
      rw [show μ - 1 - μ / 2 - μ + 1 = -(μ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      field_simp [hμ₀.ne']; ring
    rw [ht2]; have h4 : 4 < 4 / μ := by rw [lt_div_iff₀ hμ₀]; linarith
    linarith

private lemma rtbpCollinearFunc_L1_left {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    rtbpCollinearFunc μ (μ - 1 + μ / 3) ≤ 0 := by
  unfold rtbpCollinearFunc; have hp : 0 < 1 - μ / 3 := by linarith
  have ht1 : -(9 / 4) ≤ (1 - μ) * (μ - 1 + μ / 3 - μ) / |μ - 1 + μ / 3 - μ| ^ 3 := by
    rw [show μ - 1 + μ / 3 - μ = -(1 - μ / 3) by ring, abs_neg, abs_of_pos hp,
      show (1 - μ) * -(1 - μ / 3) / (1 - μ / 3) ^ 3 = -((1 - μ) / (1 - μ / 3) ^ 2) by
        field_simp [hp.ne'], neg_le_neg_iff, div_le_iff₀ (pow_pos hp 2)]; nlinarith
  have ht2 : μ * (μ - 1 + μ / 3 - μ + 1) / |μ - 1 + μ / 3 - μ + 1| ^ 3 = 9 / μ := by
    rw [show μ - 1 + μ / 3 - μ + 1 = μ / 3 by ring, abs_of_pos (by linarith)]
    field_simp [hμ₀.ne']; ring
  rw [ht2]; have h9 : 9 < 9 / μ := by rw [lt_div_iff₀ hμ₀]; linarith
  linarith

/-- **Unique collinear Euler equilibrium $L_1$** in $(\mu - 1, \mu)$ for $\mu \in (0, 1)$. -/
theorem existsUnique_rtbpCollinearL1 {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! x : ℝ, (μ - 1 < x ∧ x < μ) ∧ IsRTBPEquilibrium μ (planarVec x 0) := by
  refine existsUnique_collinear_on hμ₀ hμ₁ (S := Set.Ioo (μ - 1) μ)
    (Or.inl fun _ hx ↦ hx.2) (Or.inr fun _ hx ↦ hx.1)
    (a := μ - 1 + μ / 3) (b := μ - (1 - μ) / 3) (by linarith)
    (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (rtbpCollinearFunc_L1_left hμ₀ hμ₁) ?_
  have h := rtbpCollinearFunc_L1_left (μ := 1 - μ) (by linarith) (by linarith)
  rw [show 1 - μ - 1 + (1 - μ) / 3 = -(μ - (1 - μ) / 3) by ring, rtbpCollinearFunc_one_sub_neg] at h
  linarith

/-- **Unique collinear Euler equilibrium $L_3$** in $(\mu, \infty)$ for $\mu \in (0, 1)$. -/
theorem existsUnique_rtbpCollinearL3 {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ∃! x : ℝ, μ < x ∧ IsRTBPEquilibrium μ (planarVec x 0) := by
  obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ :=
    existsUnique_rtbpCollinearL2 (μ := 1 - μ) (by linarith) (by linarith)
  have hiff : ∀ x, (μ < x ∧ IsRTBPEquilibrium μ (planarVec x 0)) ↔
      (-x < 1 - μ - 1 ∧ IsRTBPEquilibrium (1 - μ) (planarVec (-x) 0)) := fun x ↦ by
    simp only [isRTBPEquilibrium_collinear_iff, rtbpCollinearFunc_one_sub_neg, neg_eq_zero]
    exact ⟨fun ⟨h, _, _, hf⟩ ↦ ⟨by linarith, by linarith, by linarith, hf⟩,
      fun ⟨h, _, _, hf⟩ ↦ ⟨by linarith, by linarith, by linarith, hf⟩⟩
  refine ⟨-y, (hiff (-y)).mpr ⟨by linarith, by simpa using hy2⟩, fun x hx ↦ ?_⟩
  linarith [hyu (-x) ((hiff x).mp hx)]

/-- Collinear Euler equilibrium $L_1(\mu) \in (\mu - 1, \mu) \times \{0\}$ for $\mu \in (0, 1)$. -/
noncomputable def rtbpCollinearL1 (μ : ℝ) : E₂ :=
  if h : 0 < μ ∧ μ < 1 then planarVec (existsUnique_rtbpCollinearL1 h.1 h.2).choose 0 else 0

/-- Collinear Euler equilibrium $L_2(\mu) \in (-\infty, \mu - 1) \times \{0\}$. -/
noncomputable def rtbpCollinearL2 (μ : ℝ) : E₂ :=
  if h : 0 < μ ∧ μ < 1 then planarVec (existsUnique_rtbpCollinearL2 h.1 h.2).choose 0 else 0

/-- Collinear Euler equilibrium $L_3(\mu) \in (\mu, \infty) \times \{0\}$ for $\mu \in (0, 1)$. -/
noncomputable def rtbpCollinearL3 (μ : ℝ) : E₂ :=
  if h : 0 < μ ∧ μ < 1 then planarVec (existsUnique_rtbpCollinearL3 h.1 h.2).choose 0 else 0

/-- Defining characterization of `Dynamics.rtbpCollinearL1` for $\mu \in (0, 1)$. -/
theorem rtbpCollinearL1_spec {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    rtbpCollinearL1 μ 1 = 0 ∧ (μ - 1 < rtbpCollinearL1 μ 0 ∧ rtbpCollinearL1 μ 0 < μ) ∧
      IsRTBPEquilibrium μ (rtbpCollinearL1 μ) := by
  simp only [rtbpCollinearL1, hμ₀, hμ₁, and_self, ↓reduceDIte, planarVec_zero_apply]
  exact ⟨rfl, (existsUnique_rtbpCollinearL1 hμ₀ hμ₁).choose_spec.1⟩

/-- Defining characterization of `Dynamics.rtbpCollinearL2` for $\mu \in (0, 1)$. -/
theorem rtbpCollinearL2_spec {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    rtbpCollinearL2 μ 1 = 0 ∧ rtbpCollinearL2 μ 0 < μ - 1 ∧
      IsRTBPEquilibrium μ (rtbpCollinearL2 μ) := by
  simp only [rtbpCollinearL2, hμ₀, hμ₁, and_self, ↓reduceDIte, planarVec_zero_apply]
  exact ⟨rfl, (existsUnique_rtbpCollinearL2 hμ₀ hμ₁).choose_spec.1⟩

/-- Defining characterization of `Dynamics.rtbpCollinearL3` for $\mu \in (0, 1)$. -/
theorem rtbpCollinearL3_spec {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    rtbpCollinearL3 μ 1 = 0 ∧ μ < rtbpCollinearL3 μ 0 ∧
      IsRTBPEquilibrium μ (rtbpCollinearL3 μ) := by
  simp only [rtbpCollinearL3, hμ₀, hμ₁, and_self, ↓reduceDIte, planarVec_zero_apply]
  exact ⟨rfl, (existsUnique_rtbpCollinearL3 hμ₀ hμ₁).choose_spec.1⟩

/-- **Exact count of the five Lagrange equilibria**: for every $\mu \in (0, 1)$, the planar
circular restricted three-body problem has exactly $5$ synodic equilibrium points. -/
theorem natCard_rtbpEquilibrium {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    Nat.card {q // IsRTBPEquilibrium μ q} = 5 := by
  classical
  let s : Finset E₂ := {rtbpCollinearL1 μ, rtbpCollinearL2 μ, rtbpCollinearL3 μ,
    rtbpTriangularL4 μ, rtbpTriangularL5 μ}
  have hL1 := rtbpCollinearL1_spec hμ₀ hμ₁
  have hL2 := rtbpCollinearL2_spec hμ₀ hμ₁
  have hL3 := rtbpCollinearL3_spec hμ₀ hμ₁
  have hmem : ∀ q, IsRTBPEquilibrium μ q ↔ q ∈ s := fun q ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · by_cases hqy : q 1 = 0
      · have hqp : q = planarVec (q 0) 0 := by rw [← hqy, planarVec_eta]
        have hq' : IsRTBPEquilibrium μ (planarVec (q 0) 0) := hqp ▸ hq
        have hne1 : q 0 ≠ μ := fun hx ↦ hq'.1 (by simp [hx, rtbpPrimary1_def])
        have hne2 : q 0 ≠ μ - 1 := fun hx ↦ hq'.2.1 (by simp [hx, rtbpPrimary2_def])
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · right; left; simp only [rtbpCollinearL2, hμ₀, hμ₁, and_self, ↓reduceDIte]
          rw [hqp, (existsUnique_rtbpCollinearL2 hμ₀ hμ₁).choose_spec.2 (q 0) ⟨hlt2, hq'⟩]
        · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
          · left; simp only [rtbpCollinearL1, hμ₀, hμ₁, and_self, ↓reduceDIte]
            rw [hqp, (existsUnique_rtbpCollinearL1 hμ₀ hμ₁).choose_spec.2 (q 0)
              ⟨⟨hgt2, hlt1⟩, hq'⟩]
          · right; right; left; simp only [rtbpCollinearL3, hμ₀, hμ₁, and_self, ↓reduceDIte]
            rw [hqp, (existsUnique_rtbpCollinearL3 hμ₀ hμ₁).choose_spec.2 (q 0) ⟨hgt1, hq'⟩]
      · rcases (isRTBPEquilibrium_off_axis_iff hμ₀ hμ₁ hqy).mp hq with rfl | rfl
        · right; right; right; left; rfl
        · right; right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact hL1.2.2
      · exact hL2.2.2
      · exact hL3.2.2
      · exact isRTBPEquilibrium_rtbpTriangularL4 μ
      · exact isRTBPEquilibrium_rtbpTriangularL5 μ
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hy4 : 0 < rtbpTriangularL4 μ 1 := by
    rw [rtbpTriangularL4_def, planarVec_one_apply]; linarith
  have hy5 : rtbpTriangularL5 μ 1 < 0 := by
    rw [rtbpTriangularL5_def, planarVec_one_apply]; linarith
  have hcard : s.card = 5 := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; intro h; linarith [congr_arg (· 1) h]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> linarith [congr_arg (· 1) h, hL3.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
      · linarith [congr_arg (· 0) h, hL2.2.1, hL3.2.1]
      · linarith [congr_arg (· 1) h, hL2.1]
      · linarith [congr_arg (· 1) h, hL2.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h)
      · linarith [congr_arg (· 0) h, hL1.2.1.1, hL2.2.1]
      · linarith [congr_arg (· 0) h, hL1.2.1.2, hL3.2.1]
      · linarith [congr_arg (· 1) h, hL1.1]
      · linarith [congr_arg (· 1) h, hL1.1]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ hmem q), Nat.card_eq_fintype_card,
    Fintype.card_coe, hcard]

end RTBPEquilibria

section Hill

/-- Planar Hill effective potential $\Psi(q) = \frac{3}{2} q_0^2 + \|q\|^{-1}$. -/
noncomputable def hillPotential (q : E₂) : ℝ := (3 / 2) * q 0 ^ 2 + ‖q‖⁻¹

lemma hillPotential_def (q : E₂) : hillPotential q = (3 / 2) * q 0 ^ 2 + ‖q‖⁻¹ := by rfl

/-- Gradient vector field $\nabla \Psi(q) = (3 q_0 - q_0 / \|q\|^3, -q_1 / \|q\|^3)$. -/
noncomputable def hillPotentialGrad (q : E₂) : E₂ :=
  planarVec (3 * q 0 - q 0 / ‖q‖ ^ 3) (-q 1 / ‖q‖ ^ 3)

lemma hillPotentialGrad_def (q : E₂) :
    hillPotentialGrad q = planarVec (3 * q 0 - q 0 / ‖q‖ ^ 3) (-q 1 / ‖q‖ ^ 3) := by rfl

@[simp, grind =] lemma hillPotentialGrad_zero_apply (q : E₂) :
    hillPotentialGrad q 0 = 3 * q 0 - q 0 / ‖q‖ ^ 3 := by rfl

@[simp, grind =] lemma hillPotentialGrad_one_apply (q : E₂) :
    hillPotentialGrad q 1 = -q 1 / ‖q‖ ^ 3 := by rfl

@[simp, grind =] lemma hillPotentialGrad_planarReflX (q : E₂) :
    hillPotentialGrad (planarReflX q) = planarReflX (hillPotentialGrad q) := by
  exact planarVec_ext (by simp) (by simp; ring)

@[simp, grind =] lemma hillPotentialGrad_planarReflY (q : E₂) :
    hillPotentialGrad (planarReflY q) = planarReflY (hillPotentialGrad q) := by
  exact planarVec_ext (by simp; ring) (by simp)

@[simp, grind =] lemma hillPotentialGrad_neg (q : E₂) :
    hillPotentialGrad (-q) = -hillPotentialGrad q := by
  exact planarVec_ext (by simp; ring) (by simp; ring)

/-- Fréchet derivative of `Dynamics.hillPotential` away from $0$. -/
theorem hasFDerivAt_hillPotential {q : E₂} (hq : q ≠ 0) :
    HasFDerivAt hillPotential (innerSL ℝ (hillPotentialGrad q)) q := by
  have hquad : HasFDerivAt (fun y : E₂ ↦ (3 / 2) * y 0 ^ 2)
      ((3 * q 0) • innerSL ℝ (planarVec 1 0)) q := by
    refine (((innerSL ℝ (planarVec 1 0)).hasFDerivAt (x := q).pow 2).const_mul
      (3 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [inner_eq_coords])
      |>.congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, inner_eq_coords, planarVec_zero_apply,
      planarVec_one_apply, one_mul, zero_mul, add_zero, smul_eq_mul]; ring
  refine (hquad.add (hasFDerivAt_div_norm_sub 1 0 hq)).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [hillPotential_def, one_div]) |>.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, innerSL_apply_apply, inner_eq_coords,
    planarVec_zero_apply, planarVec_one_apply, hillPotentialGrad_zero_apply,
    hillPotentialGrad_one_apply, sub_zero, smul_eq_mul]; ring

/-- Chain rule for `Dynamics.hillPotential` along a nonzero curve with `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_hillPotential_comp {q : ℝ → E₂} {q' : E₂} {S : Set ℝ} {t : ℝ}
    (hq : q t ≠ 0) (hd : HasDerivWithinAt q q' S t) :
    HasDerivWithinAt (fun s ↦ hillPotential (q s)) (⟪hillPotentialGrad (q t), q'⟫) S t := by
  simpa [Function.comp_def] using (hasFDerivAt_hillPotential hq).comp_hasDerivWithinAt t hd

/-- Hill Jacobi integral $K(q, v) = 2\Psi(q) - \|v\|^2$. -/
noncomputable def hillJacobi (q v : E₂) : ℝ := 2 * hillPotential q - ‖v‖ ^ 2

lemma hillJacobi_def (q v : E₂) : hillJacobi q v = 2 * hillPotential q - ‖v‖ ^ 2 := by rfl

@[simp, grind =] lemma hillJacobi_zero_vel (q : E₂) : hillJacobi q 0 = 2 * hillPotential q := by
  simp [hillJacobi_def]

@[simp, grind =] lemma hillJacobi_neg (q v : E₂) : hillJacobi (-q) (-v) = hillJacobi q v := by
  simp [hillJacobi_def, hillPotential_def]

/-- Planar Hill region $\mathcal{R}_{\mathrm{H}}(K) = \{q \ne 0 \mid K \le 2\Psi(q)\}$. -/
def planarHillRegion (K : ℝ) : Set E₂ := {q | q ≠ 0 ∧ K ≤ 2 * hillPotential q}

lemma planarHillRegion_def (K : ℝ) :
    planarHillRegion K = {q | q ≠ 0 ∧ K ≤ 2 * hillPotential q} := by rfl

@[simp, grind =] lemma mem_planarHillRegion_iff {K : ℝ} {q : E₂} :
    q ∈ planarHillRegion K ↔ q ≠ 0 ∧ K ≤ 2 * hillPotential q := by rfl

/-- Synodic planar Hill solution predicate on $S \subset \mathbb{R}$. -/
def IsHillSolutionOn (S : Set ℝ) (q : ℝ → E₂) : Prop :=
  (∀ t ∈ S, q t ≠ 0) ∧ ∃ q' : ℝ → E₂, (∀ t ∈ S, HasDerivWithinAt q (q' t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt q' (hillPotentialGrad (q t) - (2 : ℝ) • planarJ (q' t)) S t)

lemma isHillSolutionOn_def (S : Set ℝ) (q : ℝ → E₂) :
    IsHillSolutionOn S q = ((∀ t ∈ S, q t ≠ 0) ∧
      ∃ q', (∀ t ∈ S, HasDerivWithinAt q (q' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt q'
          (hillPotentialGrad (q t) - (2 : ℝ) • planarJ (q' t)) S t)) := by rfl

/-- Zero derivative of `Dynamics.hillJacobi` within $S$ along any planar Hill trajectory. -/
theorem hasDerivWithinAt_hillJacobi {q q' : ℝ → E₂} {S : Set ℝ} {t : ℝ} (hq : q t ≠ 0)
    (hdq : HasDerivWithinAt q (q' t) S t)
    (hdv : HasDerivWithinAt q' (hillPotentialGrad (q t) - (2 : ℝ) • planarJ (q' t)) S t) :
    HasDerivWithinAt (fun s ↦ hillJacobi (q s) (q' s)) 0 S t :=
  hasDerivWithinAt_synodicJacobi (hasFDerivAt_hillPotential hq) hdq hdv

/-- **Conservation of the Hill Jacobi integral** on any convex time domain $S \subset \mathbb{R}$.
-/
theorem hillJacobi_congr_on {S : Set ℝ} (hS : Convex ℝ S) {q q' : ℝ → E₂} (hq : ∀ t ∈ S, q t ≠ 0)
    (hdq : ∀ t ∈ S, HasDerivWithinAt q (q' t) S t)
    (hdv : ∀ t ∈ S, HasDerivWithinAt q' (hillPotentialGrad (q t) - (2 : ℝ) • planarJ (q' t)) S t)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) : hillJacobi (q t) (q' t) = hillJacobi (q s) (q' s) :=
  const_of_hasDerivWithinAt_zero hS
    (fun u hu ↦ hasDerivWithinAt_hillJacobi (hq u hu) (hdq u hu) (hdv u hu)) ht hs

/-- **Hill Jacobi conservation and Hill-region confinement (`UniqueDiffOn` form)**. -/
theorem IsHillSolutionOn.hillJacobi_derivWithin_congr {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsHillSolutionOn S q) (hS : Convex ℝ S) (hud : UniqueDiffOn ℝ S)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    hillJacobi (q t) (derivWithin q S t) = hillJacobi (q s) (derivWithin q S s) ∧
      q t ∈ planarHillRegion (hillJacobi (q s) (derivWithin q S s)) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  rw [(hdq t ht).derivWithin (hud t ht), (hdq s hs).derivWithin (hud s hs)]
  have hK := hillJacobi_congr_on hS hq hdq hdv ht hs
  exact ⟨hK, hq t ht, by rw [← hK, hillJacobi_def]; linarith [sq_nonneg ‖q' t‖]⟩

/-- **Hill Jacobi conservation and Hill-region confinement (`IsOpen` form)**. -/
theorem IsHillSolutionOn.hillJacobi_deriv_congr {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsHillSolutionOn S q) (hS : Convex ℝ S) (hopen : IsOpen S)
    {t s : ℝ} (ht : t ∈ S) (hs : s ∈ S) :
    hillJacobi (q t) (deriv q t) = hillJacobi (q s) (deriv q s) ∧
      q t ∈ planarHillRegion (hillJacobi (q s) (deriv q s)) := by
  have h := hsol.hillJacobi_derivWithin_congr hS hopen.uniqueDiffOn ht hs
  rwa [derivWithin_of_isOpen hopen ht, derivWithin_of_isOpen hopen hs] at h

/-- **Horizontal time-reversal reflection symmetry of Hill's equations**. -/
theorem IsHillSolutionOn.planarReflX_time_rev {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsHillSolutionOn S q) (t₀ : ℝ) :
    IsHillSolutionOn {t | t₀ - t ∈ S} (fun t ↦ planarReflX (q (t₀ - t))) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  have hL : ∀ v, planarCLM 1 0 0 (-1) v = planarReflX v := fun v ↦ by
    rw [planarCLM_apply]; exact planarVec_ext (by simp) (by simp)
  refine ⟨fun t ht ↦ planarReflX_eq_zero_iff.not.mpr (hq _ ht), ?_⟩
  simpa [hL] using synodic_refl_time_rev (planarCLM 1 0 0 (-1)) hillPotentialGrad
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflX]) hdq hdv t₀

/-- **Vertical time-reversal reflection symmetry of Hill's equations**. -/
theorem IsHillSolutionOn.planarReflY_time_rev {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsHillSolutionOn S q) (t₀ : ℝ) :
    IsHillSolutionOn {t | t₀ - t ∈ S} (fun t ↦ planarReflY (q (t₀ - t))) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  have hL : ∀ v, planarCLM (-1) 0 0 1 v = planarReflY v := fun v ↦ by
    rw [planarCLM_apply]; exact planarVec_ext (by simp) (by simp)
  refine ⟨fun t ht ↦ planarReflY_eq_zero_iff.not.mpr (hq _ ht), ?_⟩
  simpa [hL] using synodic_refl_time_rev (planarCLM (-1) 0 0 1) hillPotentialGrad
    (fun x ↦ by simp [hL]) (fun v ↦ by simp [hL, planarJ_planarReflY]) hdq hdv t₀

/-- **Central inversion symmetry of Hill's equations**: $-q$ solves Hill's equations on $S$. -/
theorem IsHillSolutionOn.neg {S : Set ℝ} {q : ℝ → E₂}
    (hsol : IsHillSolutionOn S q) : IsHillSolutionOn S (fun t ↦ -q t) := by
  rcases hsol with ⟨hq, q', hdq, hdv⟩
  refine ⟨fun t ht ↦ neg_ne_zero.mpr (hq t ht), fun t ↦ -q' t, fun t ht ↦ (hdq t ht).neg,
    fun t ht ↦ (hdv t ht).neg.congr_deriv ?_⟩
  rw [hillPotentialGrad_neg, planarJ_neg, smul_neg, sub_neg_eq_add, neg_sub, sub_eq_neg_add]

/-- Equilibrium predicate for the planar Hill problem: $q \ne 0$ and $\nabla \Psi(q) = 0$. -/
def IsHillEquilibrium (q : E₂) : Prop := q ≠ 0 ∧ hillPotentialGrad q = 0

lemma isHillEquilibrium_def (q : E₂) : IsHillEquilibrium q = (q ≠ 0 ∧ hillPotentialGrad q = 0) :=
  by rfl

/-- Positive Hill Lagrange point $L_{1,\mathrm{H}} = (3^{-1/3}, 0)$. -/
noncomputable def hillL1 : E₂ := planarVec ((3 : ℝ) ^ (-1 / 3 : ℝ)) 0

/-- Negative Hill Lagrange point $L_{2,\mathrm{H}} = (-3^{-1/3}, 0)$. -/
noncomputable def hillL2 : E₂ := planarVec (-(3 : ℝ) ^ (-1 / 3 : ℝ)) 0

/-- Critical Hill Jacobi constant $K_L = 3^{4/3}$ shared by `hillL1` and `hillL2`. -/
noncomputable def hillCriticalJacobi : ℝ := (3 : ℝ) ^ (4 / 3 : ℝ)

lemma hillL1_def : hillL1 = planarVec ((3 : ℝ) ^ (-1 / 3 : ℝ)) 0 := by rfl

lemma hillL2_def : hillL2 = planarVec (-(3 : ℝ) ^ (-1 / 3 : ℝ)) 0 := by rfl

lemma hillCriticalJacobi_def : hillCriticalJacobi = (3 : ℝ) ^ (4 / 3 : ℝ) := by rfl

private lemma three_rpow_neg_third_cubed : ((3 : ℝ) ^ (-1 / 3 : ℝ)) ^ 3 = 1 / 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Complete classification of Hill's equilibria: `IsHillEquilibrium q ↔ q = hillL1 ∨ q = hillL2`.
-/
@[simp, grind =] theorem isHillEquilibrium_iff {q : E₂} :
    IsHillEquilibrium q ↔ q = hillL1 ∨ q = hillL2 := by
  rw [isHillEquilibrium_def]
  let c := (3 : ℝ) ^ (-1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 1 / 3 := three_rpow_neg_third_cubed
  refine ⟨fun ⟨hq, hgrad⟩ ↦ ?_, ?_⟩
  · have hn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hg1 := congr_arg (· 1) hgrad
    simp only [hillPotentialGrad_one_apply, PiLp.zero_apply, div_eq_zero_iff, neg_eq_zero,
      (pow_pos hn_pos 3).ne', or_false] at hg1
    have hq0_ne : q 0 ≠ 0 := fun h0 ↦ hq (planarVec_ext h0 hg1)
    have hn_abs : ‖q‖ = |q 0| := by
      rw [planarVec_ext rfl hg1 (q₁ := q) (q₂ := planarVec (q 0) 0), norm_planarVec]
      simp [Real.sqrt_sq_eq_abs]
    have hg0 := congr_arg (· 0) hgrad
    simp only [hillPotentialGrad_zero_apply, PiLp.zero_apply, hn_abs] at hg0
    have habs_eq : |q 0| = c := eq_of_pow_three_eq (abs_nonneg _) hc_pos.le <| by
      have hmul : q 0 = 3 * q 0 * |q 0| ^ 3 :=
        (div_eq_iff (pow_pos (abs_pos.mpr hq0_ne) 3).ne').mp (by linarith)
      rw [show |q 0| ^ 3 = 1 / 3 from mul_left_cancel₀ hq0_ne (by linarith), hc3]
    rcases (abs_eq hc_pos.le).mp habs_eq with hq0 | hq0
    · left; exact planarVec_ext hq0 hg1
    · right; exact planarVec_ext hq0 hg1
  · have hL1 : hillL1 ≠ 0 ∧ hillPotentialGrad hillL1 = 0 := by
      have hn : ‖hillL1‖ = c := by
        rw [hillL1_def, norm_planarVec]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hc_pos, c]
      refine ⟨fun h ↦ hc_pos.ne' (by simpa [hillL1_def, c] using congr_arg (· 0) h),
        planarVec_ext ?_ (by rw [hillPotentialGrad_one_apply, hillL1_def]; simp)⟩
      rw [hillPotentialGrad_zero_apply, hn, hillL1_def, planarVec_zero_apply, PiLp.zero_apply]
      change 3 * c - c / c ^ 3 = 0; rw [hc3]; ring
    rintro (rfl | rfl)
    · exact hL1
    · rw [show hillL2 = -hillL1 from
        planarVec_ext (by simp [hillL1_def, hillL2_def]) (by simp [hillL1_def, hillL2_def])]
      exact ⟨neg_ne_zero.mpr hL1.1, by rw [hillPotentialGrad_neg, hL1.2, neg_zero]⟩

/-- Critical Jacobi value at `Dynamics.hillL1`: $K(L_{1,\mathrm{H}}, 0) = 3^{4/3}$. -/
theorem hillJacobi_hillL1_zero : hillJacobi hillL1 0 = hillCriticalJacobi := by
  let c := (3 : ℝ) ^ (-1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hn : ‖hillL1‖ = c := by
    rw [hillL1_def, norm_planarVec]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hc_pos, c]
  rw [hillJacobi_zero_vel, hillPotential_def, hn, hillL1_def, planarVec_zero_apply,
    hillCriticalJacobi_def]
  have hsq : c ^ 2 = (3 : ℝ) ^ (-2 / 3 : ℝ) := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hinv : c⁻¹ = (3 : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp [c]; rw [← Real.rpow_neg (by norm_num)]; norm_num
  have h3a : (3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) = (3 : ℝ) ^ (1 / 3 : ℝ) := by
    calc (3 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ)
        = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-2 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (3 : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add (by norm_num)]; norm_num
  have h3b : (3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = (3 : ℝ) ^ (4 / 3 : ℝ) := by
    calc (3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)
        = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (3 : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add (by norm_num)]; norm_num
  change 2 * (3 / 2 * c ^ 2 + c⁻¹) = (3 : ℝ) ^ (4 / 3 : ℝ); rw [hsq, hinv]; linarith

/-- Critical Jacobi value at `Dynamics.hillL2`: $K(L_{2,\mathrm{H}}, 0) = 3^{4/3}$. -/
theorem hillJacobi_hillL2_zero : hillJacobi hillL2 0 = hillCriticalJacobi := by
  rw [show hillL2 = -hillL1 from planarVec_ext (by simp [hillL1_def, hillL2_def])
    (by simp [hillL1_def, hillL2_def]), ← neg_zero, hillJacobi_neg, hillJacobi_hillL1_zero]

/-- **Exact count of Hill's equilibria**: the planar Hill problem has exactly $2$ equilibria. -/
theorem natCard_hillEquilibrium : Nat.card {q // IsHillEquilibrium q} = 2 := by
  classical
  let s : Finset E₂ := {hillL1, hillL2}
  have hne : hillL1 ≠ hillL2 := fun h ↦ by
    have hc : 0 < (3 : ℝ) ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h0 := congr_arg (· 0) h; simp [hillL1_def, hillL2_def] at h0; linarith
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ show IsHillEquilibrium q ↔ q ∈ s by simp [s]),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_pair hne]

/-- **Hill's scaling limit**: for every nonzero $q \in \mathbb{R}^2 \setminus \{0\}$,
$\lim_{\mu \to 1^-} (1 - \mu)^{-2/3}(\Omega_\mu(\mu + (1 - \mu)^{1/3} q_0, (1 - \mu)^{1/3} q_1)
- \frac{3}{2}) = \Psi(q)$. -/
theorem tendsto_rtbpPotential_rescaled_hillPotential {q : E₂} (hq : q ≠ 0) :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (-2 / 3 : ℝ) *
      (rtbpPotential μ (planarVec (μ + (1 - μ) ^ (1 / 3 : ℝ) * q 0)
        ((1 - μ) ^ (1 / 3 : ℝ) * q 1)) - 3 / 2)) (𝓝[<] 1) (𝓝 (hillPotential q)) := by
  have hn_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let ε : ℝ → ℝ := fun μ ↦ (1 - μ) ^ (1 / 3 : ℝ)
  let r₂ : ℝ → ℝ := fun μ ↦ √((1 + ε μ * q 0) ^ 2 + (ε μ * q 1) ^ 2)
  let G : ℝ → ℝ := fun μ ↦ (1 / 2) * ε μ ^ 3 * ‖q‖ ^ 2 + ‖q‖⁻¹ +
    (1 - ε μ ^ 3) * ((2 * q 0 + ε μ * ‖q‖ ^ 2) / (r₂ μ + 1)) ^ 2 * ((r₂ μ + 2) / (2 * r₂ μ)) -
    (3 / 2) * ε μ
  have hε_tend : Tendsto ε (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun μ : ℝ ↦ (1 : ℝ) - μ) := continuous_const.sub continuous_id
    have hsub : Tendsto (fun μ : ℝ ↦ 1 - μ) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hrp := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hsub
    rwa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at hrp
  have hr₂_tend : Tendsto r₂ (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hinner :
        Tendsto (fun μ ↦ (1 + ε μ * q 0) ^ 2 + (ε μ * q 1) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hε_tend.mul_const (q 0))).pow 2).add
        ((hε_tend.mul_const (q 1)).pow 2)
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hinner
    rwa [Function.comp_def, Real.sqrt_one] at hs
  have heq : (fun μ : ℝ ↦ (1 - μ) ^ (-2 / 3 : ℝ) *
      (rtbpPotential μ (planarVec (μ + ε μ * q 0) (ε μ * q 1)) - 3 / 2)) =ᶠ[𝓝[<] (1 : ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin,
      hr₂_tend.eventually (lt_mem_nhds zero_lt_one)] with μ hμ hr₂p
    have h1m : 0 < 1 - μ := sub_pos.mpr hμ
    have hεp : 0 < ε μ := Real.rpow_pos_of_pos h1m _
    have hε3 : ε μ ^ 3 = 1 - μ := by
      dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le]; norm_num
    have hm23 : (1 - μ) ^ (-2 / 3 : ℝ) = (ε μ ^ 2)⁻¹ := by
      dsimp [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1m.le, ← Real.rpow_neg h1m.le]; norm_num
    have hr₁_eq : ‖planarVec (μ + ε μ * q 0) (ε μ * q 1) - rtbpPrimary1 μ‖ = ε μ * ‖q‖ := by
      rw [show planarVec (μ + ε μ * q 0) (ε μ * q 1) - rtbpPrimary1 μ = ε μ • q from
        planarVec_ext (by simp [rtbpPrimary1_def]) (by simp [rtbpPrimary1_def]),
        norm_smul, Real.norm_of_nonneg hεp.le]
    have hr₂_eq : ‖planarVec (μ + ε μ * q 0) (ε μ * q 1) - rtbpPrimary2 μ‖ = r₂ μ := by
      rw [show planarVec (μ + ε μ * q 0) (ε μ * q 1) - rtbpPrimary2 μ =
        planarVec (1 + ε μ * q 0) (ε μ * q 1) from planarVec_ext
        (by simp [rtbpPrimary2_def]; ring) (by simp [rtbpPrimary2_def]), norm_planarVec]
    have hr₂_sq : r₂ μ ^ 2 - 1 = ε μ * (2 * q 0 + ε μ * ‖q‖ ^ 2) := by
      rw [Real.sq_sqrt (by positivity), norm_sq_eq_coords]; ring
    rw [rtbpPotential_eq_barycentric, hr₁_eq, hr₂_eq, hm23]
    dsimp only [G]; set e := ε μ; set R := r₂ μ
    have hR_id : 1 / 2 * R ^ 2 + 1 / R - 3 / 2 =
        ((R ^ 2 - 1) / (R + 1)) ^ 2 * ((R + 2) / (2 * R)) := by
      field_simp [hr₂p.ne', (by positivity : R + 1 ≠ 0)]; ring
    have hpot_id : 1 / 2 * (e ^ 3 * (e * ‖q‖) ^ 2 + (1 - e ^ 3) * R ^ 2) +
        e ^ 3 / (e * ‖q‖) + (1 - e ^ 3) / R - 3 / 2 =
        1 / 2 * e ^ 5 * ‖q‖ ^ 2 + e ^ 2 * ‖q‖⁻¹ +
          (1 - e ^ 3) * (1 / 2 * R ^ 2 + 1 / R - 3 / 2) - 3 / 2 * e ^ 3 := by
      field_simp [hεp.ne', hn_pos.ne', hr₂p.ne']; ring
    rw [hε3.symm, show μ = 1 - e ^ 3 by linarith, hpot_id, hR_id, hr₂_sq]
    field_simp [hεp.ne', hn_pos.ne', hr₂p.ne', (by positivity : R + 1 ≠ 0)]
  have hG_tend : Tendsto G (𝓝[<] (1 : ℝ))
      (𝓝 ((1 / 2) * (0 : ℝ) ^ 3 * ‖q‖ ^ 2 + ‖q‖⁻¹ +
        (1 - (0 : ℝ) ^ 3) * ((2 * q 0 + (0 : ℝ) * ‖q‖ ^ 2) / (1 + 1)) ^ 2 *
          ((1 + 2) / (2 * 1)) - (3 / 2) * 0)) :=
    (((hε_tend.pow 3).const_mul (1 / 2) |>.mul_const (‖q‖ ^ 2)).add tendsto_const_nhds
      |>.add (((tendsto_const_nhds.sub (hε_tend.pow 3)).mul
        (((tendsto_const_nhds.add (hε_tend.mul_const (‖q‖ ^ 2))).div
          (hr₂_tend.add tendsto_const_nhds) (by norm_num)).pow 2)).mul
        ((hr₂_tend.add tendsto_const_nhds).div (hr₂_tend.const_mul 2) (by norm_num)))).sub
      (hε_tend.const_mul (3 / 2))
  have hval : (1 / 2 : ℝ) * 0 ^ 3 * ‖q‖ ^ 2 + ‖q‖⁻¹ +
      (1 - 0 ^ 3) * ((2 * q 0 + 0 * ‖q‖ ^ 2) / (1 + 1)) ^ 2 * ((1 + 2) / (2 * 1)) -
      (3 / 2) * 0 = hillPotential q := by rw [hillPotential_def]; ring
  rw [hval] at hG_tend; exact hG_tend.congr' heq.symm

end Hill

section Benchmarks

private noncomputable def keplerOrbit (t : ℝ) : E₂ :=
  planarVec (4 * Real.cos ((7 / 8) * t)) (-4 * Real.sin ((7 / 8) * t))

/-- **Positive non-constant trajectory benchmark**: at $\mu = 0$, the synodic circular orbit
$q(t) = (4\cos(\frac{7}{8}t), -4\sin(\frac{7}{8}t))$ solves `IsRTBPSolutionOn 0 Set.univ`. -/
theorem isRTBPSolutionOn_zero_keplerCircle :
    ∃ q : ℝ → E₂, IsRTBPSolutionOn 0 Set.univ q ∧ q 0 ≠ q (8 * Real.pi / 7) := by
  let q' := fun t : ℝ ↦
    planarVec (-(7 / 2) * Real.sin ((7 / 8) * t)) (-(7 / 2) * Real.cos ((7 / 8) * t))
  have hnorm : ∀ t, ‖keplerOrbit t‖ = 4 := fun t ↦ by
    have hsq : ‖keplerOrbit t‖ ^ 2 = 4 ^ 2 := by
      rw [keplerOrbit, norm_planarVec_sq]
      linear_combination 16 * Real.cos_sq_add_sin_sq (7 / 8 * t)
    nlinarith [norm_nonneg (keplerOrbit t)]
  refine ⟨keplerOrbit, ⟨fun t _ ↦ ⟨?_, ?_⟩, q', fun t _ ↦ ?_, fun t _ ↦ ?_⟩, ?_⟩
  · intro h; have hn : ‖keplerOrbit t‖ = ‖rtbpPrimary1 0‖ := congr_arg norm h
    rw [hnorm t, rtbpPrimary1_def, planarVec_zero_zero, norm_zero] at hn; norm_num at hn
  · intro h
    have h0 : 4 ≤ ‖keplerOrbit t - rtbpPrimary2 0‖ + ‖rtbpPrimary2 0‖ := by
      simpa [hnorm t] using norm_add_le (keplerOrbit t - rtbpPrimary2 0) (rtbpPrimary2 0)
    rw [sub_eq_zero.mpr h, norm_zero, show ‖rtbpPrimary2 0‖ = 1 by
      simp [rtbpPrimary2_def, norm_planarVec]] at h0; linarith
  · rw [hasDerivWithinAt_univ]; unfold keplerOrbit; rw [hasDerivAt_planarVec_iff]
    exact ⟨(((Real.hasDerivAt_cos (7 / 8 * t)).comp t
        ((hasDerivAt_id t).const_mul (7 / 8))).const_mul 4).congr_deriv (by ring),
      (((Real.hasDerivAt_sin (7 / 8 * t)).comp t
        ((hasDerivAt_id t).const_mul (7 / 8))).const_mul (-4)).congr_deriv (by ring)⟩
  · rw [hasDerivWithinAt_univ]
    have htarget : rtbpPotentialGrad 0 (keplerOrbit t) - (2 : ℝ) • planarJ (q' t) =
        planarVec (-(49 / 16) * Real.cos (7 / 8 * t)) ((49 / 16) * Real.sin (7 / 8 * t)) := by
      have hn1 : ‖keplerOrbit t - rtbpPrimary1 0‖ = 4 := by
        rw [rtbpPrimary1_def, planarVec_zero_zero, sub_zero, hnorm t]
      refine planarVec_ext ?_ ?_ <;>
        { simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rtbpPotentialGrad_zero_apply,
            rtbpPotentialGrad_one_apply, planarJ_zero_apply, planarJ_one_apply,
            planarVec_zero_apply, planarVec_one_apply, q']
          rw [hn1]; dsimp [keplerOrbit]; simp; ring }
    rw [htarget, hasDerivAt_planarVec_iff]
    exact ⟨(((Real.hasDerivAt_sin (7 / 8 * t)).comp t
        ((hasDerivAt_id t).const_mul (7 / 8))).const_mul (-(7 / 2))).congr_deriv (by ring),
      (((Real.hasDerivAt_cos (7 / 8 * t)).comp t
        ((hasDerivAt_id t).const_mul (7 / 8))).const_mul (-(7 / 2))).congr_deriv (by ring)⟩
  · intro h; have h0 := congr_arg (· 0) h
    simp [keplerOrbit, show (7 / 8 : ℝ) * (8 * Real.pi / 7) = Real.pi by ring] at h0; linarith

/-- **Symmetry sharpness benchmark**: $0$ is an RTBP equilibrium at $\mu = 1 / 2$ but not at
$\mu = 1 / 3$, and `planarReflY` fails to preserve `IsRTBPSolutionOn (1 / 4)`. -/
theorem isRTBPEquilibrium_half_zero_and_not_third_zero :
    IsRTBPEquilibrium (1 / 2) 0 ∧ ¬ IsRTBPEquilibrium (1 / 3) 0 ∧
      (IsRTBPSolutionOn (1 / 4) Set.univ (fun _ ↦ rtbpTriangularL4 (1 / 4)) ∧
        ¬ IsRTBPSolutionOn (1 / 4) Set.univ
          (fun _ ↦ planarReflY (rtbpTriangularL4 (1 / 4)))) := by
  refine ⟨?_, ?_, (isRTBPEquilibrium_rtbpTriangularL4 (1 / 4)).isRTBPSolutionOn_const Set.univ, ?_⟩
  · rw [← planarVec_zero_zero, isRTBPEquilibrium_collinear_iff]
    exact ⟨by norm_num, by norm_num, by unfold rtbpCollinearFunc; norm_num⟩
  · rw [← planarVec_zero_zero, isRTBPEquilibrium_collinear_iff]
    rintro ⟨_, _, hf⟩; unfold rtbpCollinearFunc at hf; norm_num at hf
  · rintro ⟨_, q', hdq, hdv⟩
    have hq' : ∀ t, q' t = 0 := fun t ↦
      (hasDerivWithinAt_univ.mp (hdq t (Set.mem_univ t))).unique (hasDerivAt_const t _)
    have heq := (hasDerivWithinAt_univ.mp (hdv 0 (Set.mem_univ 0))).unique
      (by simpa [funext hq'] using hasDerivAt_const (0 : ℝ) (0 : E₂))
    simp only [hq' 0, planarJ_zero, smul_zero, sub_zero] at heq
    have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hqy : (planarReflY (rtbpTriangularL4 (1 / 4))) 1 ≠ 0 := by
      rw [planarReflY_one_apply, rtbpTriangularL4_def, planarVec_one_apply]; linarith
    have hequil : IsRTBPEquilibrium (1 / 4) (planarReflY (rtbpTriangularL4 (1 / 4))) :=
      ⟨fun h ↦ hqy (by simpa using congr_arg (· 1) h),
       fun h ↦ hqy (by simpa using congr_arg (· 1) h), heq⟩
    rcases (isRTBPEquilibrium_off_axis_iff (by norm_num) (by norm_num) hqy).mp hequil with h | h <;>
      { have h0 := congr_arg (· 0) h
        simp [rtbpTriangularL4_def, rtbpTriangularL5_def] at h0; norm_num at h0 }

/-- **Hill non-vacuity and non-tautology benchmark**: $(1, 0)$ is not a Hill equilibrium, while
$(\frac{1}{2}, 0) \in \mathcal{R}_{\mathrm{H}}(4)$ and $(1, 0) \notin \mathcal{R}_{\mathrm{H}}(6)$.
-/
theorem not_isHillEquilibrium_one_zero_and_planarHillRegion_witnesses :
    ¬ IsHillEquilibrium (planarVec 1 0) ∧
      planarVec (1 / 2) 0 ∈ planarHillRegion 4 ∧ planarVec 1 0 ∉ planarHillRegion 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHillEquilibrium_iff]; have hc3 := three_rpow_neg_third_cubed
    rintro (h | h) <;>
      { have h0 := congr_arg (fun v ↦ v 0 ^ 3) h
        simp only [hillL1_def, hillL2_def, planarVec_zero_apply] at h0; nlinarith }
  · rw [mem_planarHillRegion_iff, hillPotential_def, norm_planarVec]
    refine ⟨by simp, ?_⟩
    rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  · rw [mem_planarHillRegion_iff, hillPotential_def, norm_planarVec]
    rintro ⟨_, hle⟩; norm_num at hle

end Benchmarks

end Dynamics

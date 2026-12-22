module

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.Bendixson
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Liénard Oscillators, Energy Geometry, and Global Forward Flow

Foundational infrastructure for classical Liénard equations
$\ddot{x} + \mu h(x)\dot{x} + V'(x) = 0$ and externally forced Liénard equations
$\ddot{x} + \mu h(x)\dot{x} + V'(x) = F(t)$ on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar Euclidean coordinates and complex isometry**: `ODE.vec2`, inner-product and norm
   identities (`ODE.inner_vec2`, `ODE.norm_sq_eq_add_sq`), coordinatewise calculus bridges
   (`ODE.continuous_iff_coord`, `ODE.continuousOn_iff_coord`, `ODE.hasDerivAt_iff_coord`,
   `ODE.hasDerivWithinAt_iff_coord`, `ODE.contDiff_iff_coord`), and
   `ODE.eucl2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
2. **Damping primitive and `ODE.IsLienard`**: `ODE.lienardDampingPrim`, symmetry and regularity,
   canonical positive zero `ODE.lienardDampingZero`, and potential coercivity/monotonicity.
3. **Phase-space & Liénard-plane fields, conjugacy, energy, and flow**: `ODE.classicalLienardField`,
   `ODE.drivenLienardField`, `ODE.lienardPlaneField`, `ODE.toLienardPlane`, `ODE.ofLienardPlane`,
   `ODE.lienardPlaneHomeomorph`, explicit Fréchet derivative and Euclidean adjoint, compact energy
   sublevels `ODE.classicalLienardEnergy`, uniform Carathéodory trajectory bounds
   (`ODE.exists_norm_le_of_drivenLienard`), and the maximal / global-forward flow
   `ODE.lienardFlow` (`ODE.lienardMaxInterval`, semigroup law, odd symmetry, equilibrium invariance,
   and joint forward continuity).
4. **Van der Pol instantiation & positive-damping sharpness**: `ODE.vanDerPolDamping`,
   `ODE.vanDerPolPotential`, `ODE.isLienard_vanDerPol`, `ODE.lienardDampingZero_vanDerPol`,
   `ODE.not_isLienard_of_damping_nonneg`,
   `ODE.not_exists_nonconst_periodic_lienard_of_damping_pos`.

## Main declarations

* `ODE.vec2`, `ODE.inner_vec2`, `ODE.norm_sq_eq_add_sq`, `ODE.eucl2EquivComplex`,
  `ODE.continuous_iff_coord`, `ODE.continuousOn_iff_coord`, `ODE.hasDerivAt_iff_coord`,
  `ODE.hasDerivWithinAt_iff_coord`, `ODE.contDiff_iff_coord`.
* `ODE.lienardDampingPrim`, `ODE.IsLienard`, `ODE.lienardDampingZero`.
* `ODE.classicalLienardField`, `ODE.drivenLienardField`, `ODE.lienardPlaneField`,
  `ODE.toLienardPlane`,
  `ODE.ofLienardPlane`, `ODE.lienardPlaneHomeomorph`, `ODE.hasFDerivAt_lienardField`,
  `ODE.fderiv_drivenLienardField_state_eq`, `ODE.adjoint_fderiv_lienardField`.
* `ODE.classicalLienardEnergy`, `ODE.isCompact_sublevel_lienardEnergy`,
  `ODE.hasDerivAt_classicalLienardEnergy_along_plane`, `ODE.exists_norm_le_of_drivenLienard`.
* `ODE.lienardMaxInterval`, `ODE.lienardPlaneFlow`, `ODE.lienardFlow`,
  `ODE.Ici_subset_lienardMaxInterval`, `ODE.hasDerivAt_lienardFlow`,
  `ODE.eqOn_lienardFlow_of_hasDerivWithinAt`, `ODE.lienardFlow_add`,
  `ODE.lienardFlow_neg_state`, `ODE.lienardFlow_eq_zero_iff`, `ODE.continuousOn_lienardFlow`.
* `ODE.vanDerPolDamping`, `ODE.vanDerPolPotential`, `ODE.isLienard_vanDerPol`,
  `ODE.lienardDampingZero_vanDerPol`, `ODE.not_isLienard_of_damping_nonneg`,
  `ODE.not_exists_nonconst_periodic_lienard_of_damping_pos`.

## References

* C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados, *Time-optimal synchronisation to
  self-sustained oscillations under bounded control*, arXiv:2507.19560 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Planar `EuclideanSpace ℝ (Fin 2)` Coordinate & Complex Isometry API -/

section PlanarEuclidean

/-- Construct a planar Euclidean vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
@[expose] def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl
@[simp, grind =] theorem vec2_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := rfl
@[simp, grind =] theorem vec2_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := rfl
@[simp] theorem vec2_eta (x : EuclideanSpace ℝ (Fin 2)) : vec2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl

theorem vec2_ext_iff {x y : EuclideanSpace ℝ (Fin 2)} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h ↦ by ext i; fin_cases i <;> [exact h.1; exact h.2]⟩

@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by rw [vec2_ext_iff]; simp
@[simp] theorem vec2_add (a₁ a₂ b₁ b₂ : ℝ) :
    vec2 a₁ a₂ + vec2 b₁ b₂ = vec2 (a₁ + b₁) (a₂ + b₂) := by rw [vec2_ext_iff]; simp
@[simp] theorem vec2_sub (a₁ a₂ b₁ b₂ : ℝ) :
    vec2 a₁ a₂ - vec2 b₁ b₂ = vec2 (a₁ - b₁) (a₂ - b₂) := by rw [vec2_ext_iff]; simp
@[simp] theorem vec2_neg (a₁ a₂ : ℝ) : -vec2 a₁ a₂ = vec2 (-a₁) (-a₂) := by
  rw [vec2_ext_iff]; simp
@[simp] theorem vec2_smul (c a₁ a₂ : ℝ) : c • vec2 a₁ a₂ = vec2 (c * a₁) (c * a₂) := by
  rw [vec2_ext_iff]; simp

/-- Explicit inner product formula on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_vec2 (p q : EuclideanSpace ℝ (Fin 2)) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [← vec2_eta p, ← vec2_eta q]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` as the sum of squared coordinates. -/
theorem norm_sq_eq_add_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2, sq, sq]

/-- Continuous linear projection onto coordinate `0` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def proj0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2)

/-- Continuous linear projection onto coordinate `1` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def proj1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

/-- Continuous linear embedding along the first standard basis vector `vec2 1 0`. -/
@[expose] noncomputable def basisVec0CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 1 0)

/-- Continuous linear embedding along the second standard basis vector `vec2 0 1`. -/
@[expose] noncomputable def basisVec1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (vec2 0 1)

private lemma coord_decomp {α : Type*} (F : α → EuclideanSpace ℝ (Fin 2)) :
    F = fun x ↦ basisVec0CLM (F x 0) + basisVec1CLM (F x 1) := by
  funext x; rw [vec2_ext_iff]; simp [basisVec0CLM, basisVec1CLM]

theorem continuous_iff_coord {X : Type*} [TopologicalSpace X] {F : X → EuclideanSpace ℝ (Fin 2)} :
    Continuous F ↔ Continuous (fun x ↦ F x 0) ∧ Continuous (fun x ↦ F x 1) := by
  refine ⟨fun hF ↦ ⟨proj0CLM.continuous.comp hF, proj1CLM.continuous.comp hF⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [coord_decomp F]; exact (basisVec0CLM.continuous.comp h0).add (basisVec1CLM.continuous.comp h1)

theorem continuousOn_iff_coord {X : Type*} [TopologicalSpace X]
    {F : X → EuclideanSpace ℝ (Fin 2)} {s : Set X} :
    ContinuousOn F s ↔ ContinuousOn (fun x ↦ F x 0) s ∧ ContinuousOn (fun x ↦ F x 1) s := by
  refine ⟨fun hF ↦ ⟨proj0CLM.continuous.comp_continuousOn hF,
    proj1CLM.continuous.comp_continuousOn hF⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [coord_decomp F]
  exact (basisVec0CLM.continuous.comp_continuousOn h0).add
    (basisVec1CLM.continuous.comp_continuousOn h1)

theorem hasDerivAt_iff_coord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v₁ v₂ t : ℝ} :
    HasDerivAt γ (vec2 v₁ v₂) t ↔
      HasDerivAt (fun s ↦ γ s 0) v₁ t ∧ HasDerivAt (fun s ↦ γ s 1) v₂ t := by
  refine ⟨fun hγ ↦ ⟨proj0CLM.hasFDerivAt.comp_hasDerivAt t hγ,
    proj1CLM.hasFDerivAt.comp_hasDerivAt t hγ⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [coord_decomp γ, show vec2 v₁ v₂ = basisVec0CLM v₁ + basisVec1CLM v₂ by
    rw [vec2_ext_iff]; simp [basisVec0CLM, basisVec1CLM]]
  exact (basisVec0CLM.hasFDerivAt.comp_hasDerivAt t h0).add
    (basisVec1CLM.hasFDerivAt.comp_hasDerivAt t h1)

theorem hasDerivWithinAt_iff_coord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v₁ v₂ : ℝ} {s : Set ℝ}
    {t : ℝ} :
    HasDerivWithinAt γ (vec2 v₁ v₂) s t ↔
      HasDerivWithinAt (fun r ↦ γ r 0) v₁ s t ∧ HasDerivWithinAt (fun r ↦ γ r 1) v₂ s t := by
  refine ⟨fun hγ ↦ ⟨proj0CLM.hasFDerivAt.comp_hasDerivWithinAt t hγ,
    proj1CLM.hasFDerivAt.comp_hasDerivWithinAt t hγ⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [coord_decomp γ, show vec2 v₁ v₂ = basisVec0CLM v₁ + basisVec1CLM v₂ by
    rw [vec2_ext_iff]; simp [basisVec0CLM, basisVec1CLM]]
  exact (basisVec0CLM.hasFDerivAt.comp_hasDerivWithinAt t h0).add
    (basisVec1CLM.hasFDerivAt.comp_hasDerivWithinAt t h1)

theorem contDiff_iff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {F : E → EuclideanSpace ℝ (Fin 2)} :
    ContDiff ℝ n F ↔ ContDiff ℝ n (fun z ↦ F z 0) ∧ ContDiff ℝ n (fun z ↦ F z 1) := by
  refine ⟨fun hF ↦ ⟨proj0CLM.contDiff.comp hF, proj1CLM.contDiff.comp hF⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rw [coord_decomp F]; exact (basisVec0CLM.contDiff.comp h0).add (basisVec1CLM.contDiff.comp h1)

/-- Canonical `ℝ`-linear isometric equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
@[expose] noncomputable def eucl2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := vec2 z.re z.im
  left_inv x := vec2_eta x
  right_inv z := Complex.ext rfl rfl
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      norm_sq_eq_add_sq]
    change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2
    ring

@[simp] theorem eucl2EquivComplex_apply_re (x : EuclideanSpace ℝ (Fin 2)) :
    (eucl2EquivComplex x).re = x 0 := rfl
@[simp] theorem eucl2EquivComplex_apply_im (x : EuclideanSpace ℝ (Fin 2)) :
    (eucl2EquivComplex x).im = x 1 := rfl
@[simp] theorem eucl2EquivComplex_symm_apply (z : ℂ) :
    eucl2EquivComplex.symm z = vec2 z.re z.im := rfl
end PlanarEuclidean

/-! ### 2. Liénard Damping Primitive & `IsLienard` Class -/

section LienardClass

/-- The Liénard damping primitive `ξ(x) = ∫_0^x h(s) ds`. -/
@[expose] noncomputable def lienardDampingPrim (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, h s

theorem lienardDampingPrim_def (h : ℝ → ℝ) (x : ℝ) :
    lienardDampingPrim h x = ∫ s in (0 : ℝ)..x, h s := rfl
@[simp, grind =] theorem lienardDampingPrim_zero (h : ℝ → ℝ) : lienardDampingPrim h 0 = 0 :=
  intervalIntegral.integral_same
theorem hasDerivAt_lienardDampingPrim {h : ℝ → ℝ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (lienardDampingPrim h) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
    (hh.stronglyMeasurableAtFilter volume (𝓝 x)) hh.continuousAt

theorem deriv_lienardDampingPrim {h : ℝ → ℝ} (hh : Continuous h) :
    deriv (lienardDampingPrim h) = h :=
  funext fun x ↦ (hasDerivAt_lienardDampingPrim hh x).deriv
theorem contDiff_lienardDampingPrim {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (lienardDampingPrim h) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_lienardDampingPrim hh.continuous x).differentiableAt,
    fun htop ↦ by simp at htop, ?_⟩
  rw [deriv_lienardDampingPrim hh.continuous]; exact hh

theorem odd_lienardDampingPrim_of_even {h : ℝ → ℝ} (hh : Function.Even h) :
    Function.Odd (lienardDampingPrim h) := fun x ↦ by
  rw [lienardDampingPrim_def, lienardDampingPrim_def]
  have hsub := intervalIntegral.integral_comp_neg h (a := (0 : ℝ)) (b := x)
  rw [neg_zero, intervalIntegral.integral_congr fun s _ ↦ hh s,
    intervalIntegral.integral_symm 0 (-x)] at hsub
  linarith

/-- Classical Liénard oscillator hypotheses (Strogatz, *Nonlinear Dynamics and Chaos*, §7.1). -/
class IsLienard (μ : ℝ) (h V : ℝ → ℝ) : Prop where
  /-- Strictly positive damping coefficient `μ > 0`. -/
  mu_pos : 0 < μ
  /-- `C¹` regularity of the damping profile `h`. -/
  contDiff_h : ContDiff ℝ 1 h
  /-- Even symmetry `h(-x) = h(x)` of the damping profile. -/
  even_h : Function.Even h
  /-- `C²` regularity of the potential `V`. -/
  contDiff_V : ContDiff ℝ 2 V
  /-- Even symmetry `V(-x) = V(x)` of the potential. -/
  even_V : Function.Even V
  /-- Restoring force positivity `V'(x) > 0` for `x > 0` (unique minimum at `0`). -/
  deriv_V_pos : ∀ x : ℝ, 0 < x → 0 < deriv V x
  /-- Confining potential growth `V(x) → +∞` as `x → +∞`. -/
  tendsto_V_atTop : Filter.Tendsto V Filter.atTop Filter.atTop
  /-- Unique positive zero `a > 0` of `ξ(x) = ∫_0^x h(s) ds` with negative damping below `a` and
  monotone positive damping above `a`. -/
  exists_damping_zero : ∃ a : ℝ, 0 < a ∧
    (∀ x ∈ Set.Ioo 0 a, lienardDampingPrim h x < 0) ∧
    (∀ x : ℝ, a < x → 0 < lienardDampingPrim h x) ∧
    MonotoneOn (lienardDampingPrim h) (Set.Ioi a)
  /-- Unbounded positive damping primitive `ξ(x) → +∞` as `x → +∞`. -/
  tendsto_dampingPrim_atTop : Filter.Tendsto (lienardDampingPrim h) Filter.atTop Filter.atTop

section LienardAPI

variable (μ : ℝ) (h V : ℝ → ℝ) [IsLienard μ h V]

include μ h in
theorem contDiff_deriv_V : ContDiff ℝ 1 (deriv V) :=
  (contDiff_succ_iff_deriv.mp (IsLienard.contDiff_V (μ := μ) (h := h) (V := V))).2.2

include μ h in
theorem differentiable_V : Differentiable ℝ V :=
  (IsLienard.contDiff_V (μ := μ) (h := h) (V := V)).differentiable (by norm_num)

include μ h in
theorem odd_deriv_V : Function.Odd (deriv V) := fun x ↦ by
  have hcomp : HasDerivAt (fun s ↦ V (-s)) (-deriv V (-x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (differentiable_V μ h V (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)
  rw [show (fun s ↦ V (-s)) = V from funext (IsLienard.even_V (μ := μ) (h := h) (V := V))] at hcomp
  linarith [hcomp.deriv]

include μ h in
theorem deriv_V_zero : deriv V 0 = 0 := by
  have h0 := odd_deriv_V μ h V 0; rw [neg_zero] at h0; linarith

include μ h in
theorem deriv_V_neg_of_neg {x : ℝ} (hx : x < 0) : deriv V x < 0 := by
  have hp := IsLienard.deriv_V_pos (μ := μ) (h := h) (V := V) (-x) (neg_pos.mpr hx)
  rw [odd_deriv_V μ h V x] at hp; linarith

include μ h in
theorem deriv_V_eq_zero_iff {x : ℝ} : deriv V x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, by rintro rfl; exact deriv_V_zero μ h V⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact absurd hx (deriv_V_neg_of_neg μ h V hlt).ne
  · rfl
  · exact absurd hx (IsLienard.deriv_V_pos (μ := μ) (h := h) (V := V) x hgt).ne'

include μ h in
theorem mul_deriv_V_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < x * deriv V x :=
  (lt_or_gt_of_ne hx).elim (fun hlt ↦ mul_pos_of_neg_of_neg hlt (deriv_V_neg_of_neg μ h V hlt))
    fun hgt ↦ mul_pos hgt (IsLienard.deriv_V_pos (μ := μ) (h := h) (V := V) x hgt)

include μ h in
theorem strictMonoOn_V_Ici : StrictMonoOn V (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (differentiable_V μ h V).continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact IsLienard.deriv_V_pos (μ := μ) (h := h) (V := V) x hx

include μ h in
theorem V_zero_le (x : ℝ) : V 0 ≤ V x := by
  have heq : V x = V |x| := (le_total 0 x).elim (fun h1 ↦ by rw [abs_of_nonneg h1])
    (fun h1 ↦ by rw [abs_of_nonpos h1, IsLienard.even_V (μ := μ) (h := h) (V := V) x])
  rw [heq]; exact (eq_or_lt_of_le (abs_nonneg x)).elim (fun h0 ↦ by rw [← h0])
    fun hp ↦ (strictMonoOn_V_Ici μ h V self_mem_Ici (abs_nonneg x) hp).le

include μ h in
theorem V_zero_lt_of_ne_zero {x : ℝ} (hx : x ≠ 0) : V 0 < V x := by
  have heq : V x = V |x| := (le_total 0 x).elim (fun h1 ↦ by rw [abs_of_nonneg h1])
    (fun h1 ↦ by rw [abs_of_nonpos h1, IsLienard.even_V (μ := μ) (h := h) (V := V) x])
  rw [heq]; exact strictMonoOn_V_Ici μ h V self_mem_Ici (abs_nonneg x) (abs_pos.mpr hx)

/-- Canonical positive zero `a > 0` of the Liénard damping primitive `ξ(x) = ∫_0^x h(s) ds`. -/
noncomputable def lienardDampingZero : ℝ :=
  (IsLienard.exists_damping_zero (μ := μ) (h := h) (V := V)).choose

private lemma lienardDampingZero_spec :
    0 < lienardDampingZero μ h V ∧
    (∀ x ∈ Ioo 0 (lienardDampingZero μ h V), lienardDampingPrim h x < 0) ∧
    (∀ x : ℝ, lienardDampingZero μ h V < x → 0 < lienardDampingPrim h x) ∧
    MonotoneOn (lienardDampingPrim h) (Ioi (lienardDampingZero μ h V)) :=
  (IsLienard.exists_damping_zero (μ := μ) (h := h) (V := V)).choose_spec

include μ V in
theorem lienardDampingZero_pos : 0 < lienardDampingZero μ h V := (lienardDampingZero_spec μ h V).1
include μ V in
theorem lienardDampingPrim_neg_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Ioo 0 (lienardDampingZero μ h V)) : lienardDampingPrim h x < 0 :=
  (lienardDampingZero_spec μ h V).2.1 x hx
include μ V in
theorem lienardDampingPrim_pos_of_gt {x : ℝ} (hx : lienardDampingZero μ h V < x) :
    0 < lienardDampingPrim h x := (lienardDampingZero_spec μ h V).2.2.1 x hx

include μ V in
@[simp] theorem lienardDampingPrim_dampingZero :
    lienardDampingPrim h (lienardDampingZero μ h V) = 0 := by
  set a := lienardDampingZero μ h V
  have ha : 0 < a := lienardDampingZero_pos μ h V
  have hcont : Continuous (lienardDampingPrim h) :=
    (contDiff_lienardDampingPrim (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).continuous
  have hle : lienardDampingPrim h a ≤ 0 := le_of_tendsto (hcont.continuousWithinAt :
    Tendsto _ (𝓝[<] a) _) (by filter_upwards [Ioo_mem_nhdsLT ha] with x hx
                              exact (lienardDampingPrim_neg_of_mem_Ioo μ h V hx).le)
  have hge : 0 ≤ lienardDampingPrim h a := ge_of_tendsto (hcont.continuousWithinAt :
    Tendsto _ (𝓝[>] a) _) (by filter_upwards [self_mem_nhdsWithin] with x hx
                              exact (lienardDampingPrim_pos_of_gt μ h V hx).le)
  exact le_antisymm hle hge

include μ V in
theorem monotoneOn_lienardDampingPrim_Ici :
    MonotoneOn (lienardDampingPrim h) (Ici (lienardDampingZero μ h V)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · rcases eq_or_lt_of_le hy with rfl | hy_gt
    · exact le_rfl
    · rw [lienardDampingPrim_dampingZero μ h V]; exact (lienardDampingPrim_pos_of_gt μ h V hy_gt).le
  · exact (lienardDampingZero_spec μ h V).2.2.2 hx_gt (lt_of_lt_of_le hx_gt hxy) hxy

include μ V in
theorem lienardDampingPrim_eq_zero_iff_of_pos {x : ℝ} (hx : 0 < x) :
    lienardDampingPrim h x = 0 ↔ x = lienardDampingZero μ h V := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact lienardDampingPrim_dampingZero μ h V⟩
  rcases lt_trichotomy x (lienardDampingZero μ h V) with hlt | rfl | hgt
  · exact absurd h0 (lienardDampingPrim_neg_of_mem_Ioo μ h V ⟨hx, hlt⟩).ne
  · rfl
  · exact absurd h0 (lienardDampingPrim_pos_of_gt μ h V hgt).ne'

end LienardAPI

end LienardClass

/-! ### 3. Phase-Space & Liénard-Plane Fields, Diffeomorphism, Energy Bound, & Global Flow -/

section FieldsAndDiffeo

/-- Autonomous phase-space Liénard vector field. -/
@[expose] noncomputable def classicalLienardField (μ : ℝ) (h V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vec2 (x 1) (-μ * h (x 0) * x 1 - deriv V (x 0))

/-- Driven Liénard phase-space vector field. -/
@[expose] noncomputable def drivenLienardField (μ : ℝ) (h V : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (q.1 1) (-μ * h (q.1 0) * q.1 1 - deriv V (q.1 0) + q.2)

/-- Autonomous Liénard-plane vector field `(z₁, z₂) ↦ (z₂ - μ * ξ(z₁), -V'(z₁))`. -/
@[expose] noncomputable def lienardPlaneField (μ : ℝ) (h V : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (z 1 - μ * lienardDampingPrim h (z 0)) (-deriv V (z 0))

/-- Liénard-plane diffeomorphism `(x₁, x₂) ↦ (x₁, x₂ + μ * ξ(x₁))`. -/
@[expose] noncomputable def toLienardPlane (μ : ℝ) (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vec2 (x 0) (x 1 + μ * lienardDampingPrim h (x 0))

/-- Inverse Liénard-plane diffeomorphism `(z₁, z₂) ↦ (z₁, z₂ - μ * ξ(z₁))`. -/
@[expose] noncomputable def ofLienardPlane (μ : ℝ) (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := vec2 (z 0) (z 1 - μ * lienardDampingPrim h (z 0))

@[simp] theorem lienardField_zero_coord (μ : ℝ) (h V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    classicalLienardField μ h V x 0 = x 1 := rfl
@[simp] theorem lienardField_one_coord (μ : ℝ) (h V : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    classicalLienardField μ h V x 1 = -μ * h (x 0) * x 1 - deriv V (x 0) := rfl
@[simp] theorem drivenLienardField_zero_coord (μ : ℝ) (h V : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : drivenLienardField μ h V q 0 = q.1 1 := rfl
@[simp] theorem drivenLienardField_one_coord (μ : ℝ) (h V : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    drivenLienardField μ h V q 1 = -μ * h (q.1 0) * q.1 1 - deriv V (q.1 0) + q.2 := rfl
@[simp] theorem lienardPlaneField_zero_coord (μ : ℝ) (h V : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    lienardPlaneField μ h V z 0 = z 1 - μ * lienardDampingPrim h (z 0) := rfl
@[simp] theorem lienardPlaneField_one_coord (μ : ℝ) (h V : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : lienardPlaneField μ h V z 1 = -deriv V (z 0) := rfl
@[simp] theorem toLienardPlane_zero_coord (μ : ℝ) (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toLienardPlane μ h x 0 = x 0 := rfl
@[simp] theorem toLienardPlane_one_coord (μ : ℝ) (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toLienardPlane μ h x 1 = x 1 + μ * lienardDampingPrim h (x 0) := rfl
@[simp] theorem ofLienardPlane_zero_coord (μ : ℝ) (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ofLienardPlane μ h z 0 = z 0 := rfl
@[simp] theorem ofLienardPlane_one_coord (μ : ℝ) (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ofLienardPlane μ h z 1 = z 1 - μ * lienardDampingPrim h (z 0) := rfl
@[simp] theorem toLienardPlane_ofLienardPlane (μ : ℝ) (h : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : toLienardPlane μ h (ofLienardPlane μ h z) = z := by
  rw [vec2_ext_iff]; simp
@[simp] theorem ofLienardPlane_toLienardPlane (μ : ℝ) (h : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ofLienardPlane μ h (toLienardPlane μ h x) = x := by
  rw [vec2_ext_iff]; simp
@[simp] theorem toLienardPlane_zero (μ : ℝ) (h : ℝ → ℝ) : toLienardPlane μ h 0 = 0 := by
  rw [vec2_ext_iff]; simp
@[simp] theorem ofLienardPlane_zero (μ : ℝ) (h : ℝ → ℝ) : ofLienardPlane μ h 0 = 0 := by
  rw [vec2_ext_iff]; simp

theorem contDiff_toLienardPlane {μ : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (toLienardPlane μ h) := by
  rw [contDiff_iff_coord]
  exact ⟨proj0CLM.contDiff, proj1CLM.contDiff.add
    (contDiff_const.mul ((contDiff_lienardDampingPrim hh).comp proj0CLM.contDiff))⟩

theorem contDiff_ofLienardPlane {μ : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 2 (ofLienardPlane μ h) := by
  rw [contDiff_iff_coord]
  exact ⟨proj0CLM.contDiff, proj1CLM.contDiff.sub
    (contDiff_const.mul ((contDiff_lienardDampingPrim hh).comp proj0CLM.contDiff))⟩

/-- Bundled homeomorphism of `EuclideanSpace ℝ (Fin 2)` onto the Liénard plane. -/
@[expose] noncomputable def lienardPlaneHomeomorph (μ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := toLienardPlane μ h
  invFun := ofLienardPlane μ h
  left_inv := ofLienardPlane_toLienardPlane μ h
  right_inv := toLienardPlane_ofLienardPlane μ h
  continuous_toFun := by
    rw [continuous_iff_coord]
    have hprim : Continuous (lienardDampingPrim h) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_lienardDampingPrim hh x).continuousAt
    exact ⟨proj0CLM.continuous,
      proj1CLM.continuous.add (continuous_const.mul (hprim.comp proj0CLM.continuous))⟩
  continuous_invFun := by
    rw [continuous_iff_coord]
    have hprim : Continuous (lienardDampingPrim h) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_lienardDampingPrim hh x).continuousAt
    exact ⟨proj0CLM.continuous,
      proj1CLM.continuous.sub (continuous_const.mul (hprim.comp proj0CLM.continuous))⟩

section FieldProperties

variable (μ : ℝ) (h V : ℝ → ℝ) [IsLienard μ h V]

theorem lienardField_neg (x : EuclideanSpace ℝ (Fin 2)) :
    classicalLienardField μ h V (-x) = -classicalLienardField μ h V x := by
  rw [vec2_ext_iff]; refine ⟨by simp, ?_⟩
  simp only [lienardField_one_coord, PiLp.neg_apply]
  rw [IsLienard.even_h (μ := μ) (h := h) (V := V) (x 0), odd_deriv_V μ h V (x 0)]; ring

theorem drivenLienardField_neg (x : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    drivenLienardField μ h V (-x, -F) = -drivenLienardField μ h V (x, F) := by
  rw [vec2_ext_iff]; refine ⟨by simp, ?_⟩
  simp only [drivenLienardField_one_coord, PiLp.neg_apply]
  rw [IsLienard.even_h (μ := μ) (h := h) (V := V) (x 0), odd_deriv_V μ h V (x 0)]; ring

theorem lienardPlaneField_neg (z : EuclideanSpace ℝ (Fin 2)) :
    lienardPlaneField μ h V (-z) = -lienardPlaneField μ h V z := by
  rw [vec2_ext_iff]
  simp only [lienardPlaneField_zero_coord, lienardPlaneField_one_coord, PiLp.neg_apply]
  rw [odd_lienardDampingPrim_of_even (IsLienard.even_h (μ := μ) (h := h) (V := V)) (z 0),
    odd_deriv_V μ h V (z 0)]
  constructor <;> ring

@[simp] theorem lienardField_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    classicalLienardField μ h V x = 0 ↔ x = 0 := by
  rw [vec2_ext_iff, vec2_ext_iff]
  simp only [lienardField_zero_coord, lienardField_one_coord, PiLp.zero_apply]
  refine ⟨fun ⟨hx1, h2⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · rw [hx1, mul_zero, sub_eq_neg_self.mpr rfl] at h2
    rw [neg_eq_zero, deriv_V_eq_zero_iff μ h V] at h2
    exact ⟨h2, hx1⟩
  · rw [hx0, hx1, deriv_V_zero μ h V]; simp

@[simp] theorem lienardPlaneField_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    lienardPlaneField μ h V z = 0 ↔ z = 0 := by
  rw [vec2_ext_iff, vec2_ext_iff]
  simp only [lienardPlaneField_zero_coord, lienardPlaneField_one_coord, PiLp.zero_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hz0, hz1⟩ ↦ ?_⟩
  · rw [neg_eq_zero, deriv_V_eq_zero_iff μ h V] at h2
    rw [h2, lienardDampingPrim_zero, mul_zero, sub_zero] at h1; exact ⟨h2, h1⟩
  · rw [hz0, hz1, lienardDampingPrim_zero, deriv_V_zero μ h V]; norm_num

theorem contDiff_lienardField : ContDiff ℝ 1 (classicalLienardField μ h V) := by
  rw [contDiff_iff_coord]
  exact ⟨proj1CLM.contDiff, (((contDiff_const.mul ((IsLienard.contDiff_h (μ := μ) (h := h)
    (V := V)).comp proj0CLM.contDiff)).mul proj1CLM.contDiff).sub
    ((contDiff_deriv_V μ h V).comp proj0CLM.contDiff))⟩

theorem contDiff_lienardPlaneField : ContDiff ℝ 1 (lienardPlaneField μ h V) := by
  rw [contDiff_iff_coord]
  have hprim : ContDiff ℝ 1 (lienardDampingPrim h) :=
    (contDiff_lienardDampingPrim (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).of_le
      (by norm_num)
  exact ⟨proj1CLM.contDiff.sub (contDiff_const.mul (hprim.comp proj0CLM.contDiff)),
    ((contDiff_deriv_V μ h V).comp proj0CLM.contDiff).neg⟩

/-- Explicit Fréchet derivative continuous linear map of `ODE.classicalLienardField` at `x`. -/
@[expose] noncomputable def lienardFieldFDerivCLM (μ : ℝ) (h V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  basisVec0CLM.comp proj1CLM + basisVec1CLM.comp
    ((-(μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0))) • proj0CLM - (μ * h (x 0)) • proj1CLM)

omit [IsLienard μ h V] in
private lemma lienardFieldFDerivCLM_apply (x u : EuclideanSpace ℝ (Fin 2)) :
    lienardFieldFDerivCLM μ h V x u =
      vec2 (u 1) (-(μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)) * u 0 -
        μ * h (x 0) * u 1) := by
  rw [vec2_ext_iff]
  simp only [lienardFieldFDerivCLM, add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, vec2_zero, vec2_one, proj0CLM, proj1CLM,
    EuclideanSpace.coe_proj, basisVec0CLM, basisVec1CLM, PiLp.add_apply, PiLp.smul_apply]
  constructor <;> ring

/-- Explicit Fréchet derivative of `ODE.classicalLienardField` at `x`. -/
theorem hasFDerivAt_lienardField (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (classicalLienardField μ h V) (lienardFieldFDerivCLM μ h V x) x := by
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) proj0CLM x :=
    proj0CLM.hasFDerivAt
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) proj1CLM x :=
    proj1CLM.hasFDerivAt
  have hdh : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -μ * h (y 0))
      ((-μ * deriv h (x 0)) • proj0CLM) x := by
    have hh := ((IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).differentiable
      one_ne_zero (x 0)).hasDerivAt
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -μ * h (y 0))
        ((-μ * deriv h (x 0)) • proj0CLM) x := by
      simpa only [Function.comp_def, smul_smul] using (hh.const_mul (-μ)).comp_hasFDerivAt x hd0
    exact hcomp
  have hdv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv V (y 0))
      (deriv (deriv V) (x 0) • proj0CLM) x := by
    have hv := ((contDiff_deriv_V μ h V).differentiable one_ne_zero (x 0)).hasDerivAt
    simpa only [Function.comp_def] using hv.comp_hasFDerivAt x hd0
  have hd_snd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -μ * h (y 0) * y 1 - deriv V (y 0))
      ((-(μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0))) • proj0CLM -
        (μ * h (x 0)) • proj1CLM) x := by
    convert (hdh.mul hd1).sub hdv using 1; ext u
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, proj0CLM, proj1CLM,
      EuclideanSpace.coe_proj]
    ring
  have htot := (basisVec0CLM.hasFDerivAt.comp x hd1).add (basisVec1CLM.hasFDerivAt.comp x hd_snd)
  exact (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    rw [coord_decomp (classicalLienardField μ h V)]; rfl)).congr_fderiv rfl

@[simp] theorem fderiv_lienardField_apply (x u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (classicalLienardField μ h V) x u =
      vec2 (u 1) (-(μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)) * u 0 -
        μ * h (x 0) * u 1) := by
  rw [(hasFDerivAt_lienardField μ h V x).fderiv, lienardFieldFDerivCLM_apply]

@[simp] theorem fderiv_drivenLienardField_state_eq (x : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    fderiv ℝ (fun y ↦ drivenLienardField μ h V (y, F)) x =
      fderiv ℝ (classicalLienardField μ h V) x := by
  have heq : (fun y ↦ drivenLienardField μ h V (y, F)) =
      fun y ↦ classicalLienardField μ h V y + vec2 0 F := by
    funext y; rw [vec2_ext_iff]; simp [drivenLienardField, classicalLienardField]
  rw [heq]
  exact ((hasFDerivAt_lienardField μ h V x).add_const (vec2 0 F)).fderiv.trans
    (hasFDerivAt_lienardField μ h V x).fderiv.symm

@[simp] theorem adjoint_fderiv_lienardField (x p : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (classicalLienardField μ h V) x).adjoint p =
      vec2 (-p 1 * (μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)))
        (p 0 - μ * h (x 0) * p 1) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_lienardField_apply, inner_vec2, inner_vec2]
  simp only [vec2_zero, vec2_one]; ring

end FieldProperties

section Conjugacy

theorem hasDerivWithinAt_toLienardPlane_iff {μ : ℝ} {h V : ℝ → ℝ} (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ toLienardPlane μ h (x r))
        (lienardPlaneField μ h V (toLienardPlane μ h (x t))) s t ↔
      HasDerivWithinAt x (classicalLienardField μ h V (x t)) s t := by
  have h1 : lienardPlaneField μ h V (toLienardPlane μ h (x t)) =
      vec2 (x t 1) (-deriv V (x t 0)) := by rw [vec2_ext_iff]; simp
  have h2 : classicalLienardField μ h V (x t) =
      vec2 (x t 1) (-μ * h (x t 0) * x t 1 - deriv V (x t 0)) := by rw [vec2_ext_iff]; simp
  rw [h1, h2, hasDerivWithinAt_iff_coord, hasDerivWithinAt_iff_coord]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, ?_⟩⟩
  · have hc : HasDerivWithinAt (fun r ↦ μ * lienardDampingPrim h (x r 0))
        (μ * h (x t 0) * x t 1) s t := by
      simpa only [Function.comp_def, mul_assoc, toLienardPlane_zero_coord] using
        ((hasDerivAt_lienardDampingPrim hh (x t 0)).comp_hasDerivWithinAt t ha).const_mul μ
    exact (hb.sub hc).congr (fun r _ ↦ by simp) (by simp) |>.congr_deriv (by ring)
  · have hc : HasDerivWithinAt (fun r ↦ μ * lienardDampingPrim h (x r 0))
        (μ * h (x t 0) * x t 1) s t := by
      simpa only [Function.comp_def, mul_assoc] using
        ((hasDerivAt_lienardDampingPrim hh (x t 0)).comp_hasDerivWithinAt t ha).const_mul μ
    exact (hb.add hc).congr_deriv (by ring)

theorem hasDerivAt_toLienardPlane_iff {μ : ℝ} {h V : ℝ → ℝ} (hh : Continuous h)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    HasDerivAt (fun r ↦ toLienardPlane μ h (x r))
        (lienardPlaneField μ h V (toLienardPlane μ h (x t))) t ↔
      HasDerivAt x (classicalLienardField μ h V (x t)) t := by
  simpa only [hasDerivWithinAt_univ] using
    (hasDerivWithinAt_toLienardPlane_iff (μ := μ) (h := h) (V := V) hh (s := univ) (t := t))

end Conjugacy

section EnergyAndDrivenBound

/-- Liénard-plane energy `W(z₁, z₂) = (V(z₁) - V(0)) + z₂² / 2`. -/
@[expose] noncomputable def classicalLienardEnergy (V : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (V (z 0) - V 0) + z 1 ^ 2 / 2

theorem classicalLienardEnergy_def (V : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    classicalLienardEnergy V z = (V (z 0) - V 0) + z 1 ^ 2 / 2 := rfl
@[simp] theorem classicalLienardEnergy_zero (V : ℝ → ℝ) : classicalLienardEnergy V 0 = 0 := by
  simp [classicalLienardEnergy]
section WithLienard

variable (μ : ℝ) (h V : ℝ → ℝ) [IsLienard μ h V]

include μ h in
theorem classicalLienardEnergy_nonneg (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ classicalLienardEnergy V z := by
  have hv := sub_nonneg.mpr (V_zero_le μ h V (z 0))
  have hsq : 0 ≤ z 1 ^ 2 / 2 := by positivity
  rw [classicalLienardEnergy_def]; linarith

include μ h in
theorem classicalLienardEnergy_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    classicalLienardEnergy V z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; exact classicalLienardEnergy_zero V⟩
  have hv : 0 ≤ V (z 0) - V 0 := sub_nonneg.mpr (V_zero_le μ h V (z 0))
  have hsq : 0 ≤ z 1 ^ 2 / 2 := by positivity
  rw [classicalLienardEnergy_def] at hz
  have hz0 : z 0 = 0 := by
    by_contra hne; linarith [sub_pos.mpr (V_zero_lt_of_ne_zero μ h V hne)]
  exact vec2_ext_iff.mpr ⟨hz0, sq_eq_zero_iff.mp (by linarith)⟩

include μ h in
theorem continuous_lienardEnergy : Continuous (classicalLienardEnergy V) :=
  (((differentiable_V μ h V).continuous.comp proj0CLM.continuous).sub continuous_const).add
    ((proj1CLM.continuous.pow 2).div_const 2)

include μ h in
/-- Compactness of every sublevel set `{z | classicalLienardEnergy V z ≤ C}` of
`ODE.classicalLienardEnergy`. -/
theorem isCompact_sublevel_lienardEnergy (C : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) | classicalLienardEnergy V z ≤ C} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | classicalLienardEnergy V z ≤ C}
  have hclosed : IsClosed S := isClosed_le (continuous_lienardEnergy μ h V) continuous_const
  obtain ⟨B₁, hB₁⟩ := (Filter.tendsto_atTop.mp (IsLienard.tendsto_V_atTop (μ := μ) (h := h)
    (V := V)) (V 0 + max C 0 + 1)).exists_forall_of_atTop
  let B : ℝ := max (max B₁ 0) (Real.sqrt (2 * max C 0))
  have hB_nn : 0 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * B) := by
    intro z hz
    have hz_le : classicalLienardEnergy V z ≤ max C 0 := hz.trans (le_max_left _ _)
    have hv_nn : 0 ≤ V (z 0) - V 0 := sub_nonneg.mpr (V_zero_le μ h V (z 0))
    have hsq_nn : 0 ≤ z 1 ^ 2 / 2 := by positivity
    have hv_le : V (z 0) ≤ V 0 + max C 0 := by rw [classicalLienardEnergy_def] at hz_le; linarith
    have hz0_abs : |z 0| ≤ max B₁ 0 := by
      by_contra hgt; rw [not_le] at hgt
      have hv_ge := hB₁ |z 0| ((le_max_left B₁ 0).trans_lt hgt).le
      have hev : V |z 0| = V (z 0) := (le_total 0 (z 0)).elim
        (fun h1 ↦ by rw [abs_of_nonneg h1])
        (fun h1 ↦ by rw [abs_of_nonpos h1, IsLienard.even_V (μ := μ) (h := h) (V := V) (z 0)])
      rw [hev] at hv_ge; linarith
    have hz1_abs : |z 1| ≤ Real.sqrt (2 * max C 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [classicalLienardEnergy_def] at hz_le; linarith)
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg z) (by positivity), norm_sq_eq_add_sq]
    have ha : (z 0) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (z 0)]
      exact sq_le_sq' (by linarith [abs_nonneg (z 0)]) (hz0_abs.trans (le_max_left _ _))
    have hb : (z 1) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (z 1)]
      exact sq_le_sq' (by linarith [abs_nonneg (z 1)]) (hz1_abs.trans (le_max_right _ _))
    nlinarith
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * B)).of_isClosed_subset
    hclosed hsub

theorem hasDerivWithinAt_classicalLienardEnergy_along_plane {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : Set ℝ}
    {t : ℝ} (hz : HasDerivWithinAt z (lienardPlaneField μ h V (z t)) s t) :
    HasDerivWithinAt (fun r ↦ classicalLienardEnergy V (z r))
      (-μ * deriv V (z t 0) * lienardDampingPrim h (z t 0)) s t := by
  have hpl : lienardPlaneField μ h V (z t) =
      vec2 (z t 1 - μ * lienardDampingPrim h (z t 0)) (-deriv V (z t 0)) := by
    rw [vec2_ext_iff]; simp
  rw [hpl, hasDerivWithinAt_iff_coord] at hz
  have hV_d : HasDerivWithinAt (fun r ↦ V (z r 0) - V 0)
      (deriv V (z t 0) * (z t 1 - μ * lienardDampingPrim h (z t 0))) s t :=
    ((differentiable_V μ h V (z t 0)).hasDerivAt.comp_hasDerivWithinAt t hz.1).sub_const (V 0)
  have hz1_d : HasDerivWithinAt (fun r ↦ z r 1 ^ 2 / 2) (z t 1 * (-deriv V (z t 0))) s t := by
    simpa only [Pi.pow_apply] using ((hz.2.pow 2).div_const 2).congr_deriv (by ring)
  exact (hV_d.add hz1_d).congr_deriv (by ring)

theorem hasDerivAt_classicalLienardEnergy_along_plane {z : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hz : HasDerivAt z (lienardPlaneField μ h V (z t)) t) :
    HasDerivAt (fun r ↦ classicalLienardEnergy V (z r))
      (-μ * deriv V (z t 0) * lienardDampingPrim h (z t 0)) t := by
  simpa only [hasDerivWithinAt_univ] using
    hasDerivWithinAt_classicalLienardEnergy_along_plane μ h V (s := univ) hz.hasDerivWithinAt

private lemma exists_upper_bound_damping_power :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ u : ℝ, -μ * deriv V u * lienardDampingPrim h u ≤ M₀ := by
  let a := lienardDampingZero μ h V
  have ha : 0 < a := lienardDampingZero_pos μ h V
  let φ : ℝ → ℝ := fun u ↦ -μ * deriv V u * lienardDampingPrim h u
  have hcont_φ : Continuous φ :=
    (continuous_const.mul (contDiff_deriv_V μ h V).continuous).mul
      (contDiff_lienardDampingPrim (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    hcont_φ.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
  rcases le_or_gt |u| a with hle | hgt
  · exact (le_abs_self _).trans ((hB u (abs_le.mp hle)).trans (le_max_left _ _))
  · have hpos_abs : 0 ≤ deriv V |u| * lienardDampingPrim h |u| :=
      mul_nonneg (IsLienard.deriv_V_pos (μ := μ) (h := h) (V := V) |u| (ha.trans hgt)).le
        (lienardDampingPrim_pos_of_gt μ h V hgt).le
    have hpow_even : deriv V u * lienardDampingPrim h u =
        deriv V |u| * lienardDampingPrim h |u| := (le_total 0 u).elim
      (fun hu0 ↦ by rw [abs_of_nonneg hu0])
      (fun hu0 ↦ by rw [abs_of_nonpos hu0, odd_deriv_V μ h V u,
        odd_lienardDampingPrim_of_even (IsLienard.even_h (μ := μ) (h := h) (V := V)) u]; ring)
    have hnonpos : φ u ≤ 0 := by
      dsimp only [φ]; rw [mul_assoc, hpow_even]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (IsLienard.mu_pos (μ := μ) (h := h) (V := V)).le) hpos_abs
    exact hnonpos.trans (le_max_right _ _)

/-- **Uniform a priori `L^∞` trajectory bound for driven Liénard equations**. -/
theorem exists_norm_le_of_drivenLienard {T K : ℝ} (_hT : 0 ≤ T) (hK : 0 ≤ K)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ R : ℝ, 0 < R ∧ ∀ (s : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ),
      0 ≤ s → s ≤ T → ContinuousOn x (Icc 0 s) →
      AEStronglyMeasurable F (volume.restrict (Icc 0 s)) →
      (∀ᵐ t ∂volume.restrict (Icc 0 s), |F t| ≤ K) →
      (∀ t ∈ Icc 0 s, x t = x₀ + ∫ τ in (0 : ℝ)..t, drivenLienardField μ h V (x τ, F τ)) →
      ∀ t ∈ Icc 0 s, ‖x t‖ ≤ R := by
  obtain ⟨M₀, hM₀, hbound_M₀⟩ := exists_upper_bound_damping_power μ h V
  let C₀ : ℝ := M₀ + K ^ 2 / 2 + 1
  have hC₀ : 0 < C₀ := by positivity
  let E_max : ℝ := (classicalLienardEnergy V (toLienardPlane μ h x₀) + 1) * Real.exp (C₀ * T)
  let L_set : Set (EuclideanSpace ℝ (Fin 2)) := {z | classicalLienardEnergy V z ≤ E_max}
  have himg_comp : IsCompact (ofLienardPlane μ h '' L_set) :=
    (isCompact_sublevel_lienardEnergy μ h V E_max).image
      (contDiff_ofLienardPlane (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).continuous
  obtain ⟨R₀, hR₀⟩ := himg_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max R₀ 1, by positivity, fun s x F hs0 hsT hx_cont hF_meas hF_bd hx_int t ht ↦ ?_⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ drivenLienardField μ h V (x τ, F τ)
  have hg_int : IntegrableOn g (Icc 0 s) := by
    have hg_eq : g = fun τ ↦ classicalLienardField μ h V (x τ) + basisVec1CLM (F τ) := by
      funext τ; rw [vec2_ext_iff]; simp [g, drivenLienardField, classicalLienardField, basisVec1CLM]
    have hF_int : IntegrableOn F (Icc 0 s) := by
      refine (integrableOn_const (C := K) (hs := measure_Icc_lt_top.ne)).mono' hF_meas ?_
      filter_upwards [hF_bd] with τ hτ; simpa [Real.norm_eq_abs] using hτ
    rw [hg_eq]
    exact ((contDiff_lienardField μ h V).continuous.comp_continuousOn hx_cont).integrableOn_Icc.add
      (basisVec1CLM.integrable_comp hF_int)
  have hx0_eq : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_int 0 ⟨le_rfl, hs0⟩
  have hx_ac_ae := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hs0 hg_int (x := x)).mpr (fun r hr ↦ by rw [hx0_eq]; exact hx_int r hr)
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ toLienardPlane μ h (x τ)
  let w : ℝ → ℝ := fun τ ↦ classicalLienardEnergy V (z τ) + 1
  have hw_cont : ContinuousOn w (Icc 0 s) :=
    ((continuous_lienardEnergy μ h V).comp
      (lienardPlaneHomeomorph μ (IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).continuous
        ).continuous).add continuous_const |>.comp_continuousOn hx_cont
  have hw_ac : AbsolutelyContinuousOnInterval w 0 s := by
    have hcomp_z : AbsolutelyContinuousOnInterval z 0 s :=
      hx_ac_ae.1.comp_of_contDiffAt fun _ _ ↦
        ((contDiff_toLienardPlane (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).of_le
          (by norm_num)).contDiffAt
    have hE_cd : ContDiff ℝ 1 (classicalLienardEnergy V) := by
      have hV_cd : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦
          (V (q 0) - V 0) + q 1 ^ 2 / 2) :=
        ((((IsLienard.contDiff_V (μ := μ) (h := h) (V := V)).comp proj0CLM.contDiff).sub
          contDiff_const).add ((proj1CLM.contDiff.pow 2).div_const 2)).of_le (by norm_num)
      exact hV_cd
    have hcomp_E : AbsolutelyContinuousOnInterval (fun τ ↦ classicalLienardEnergy V (z τ)) 0 s :=
      hcomp_z.comp_of_contDiffAt fun _ _ ↦ hE_cd.contDiffAt
    exact hcomp_E.add (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
  have hw_deriv_le : ∀ᵐ τ ∂volume.restrict (Icc 0 s), deriv w τ ≤ C₀ * w τ := by
    filter_upwards [hx_ac_ae.2, hF_bd] with τ hτ_d hτ_F
    have hxd := hasDerivAt_iff_coord.mp (by simpa only [g, drivenLienardField, vec2_eta] using hτ_d)
    have hzd0 : HasDerivAt (fun r ↦ z r 0) (z τ 1 - μ * lienardDampingPrim h (z τ 0)) τ := by
      simpa only [z, toLienardPlane_zero_coord, toLienardPlane_one_coord, add_sub_cancel_right]
        using hxd.1
    have hzd1 : HasDerivAt (fun r ↦ z r 1) (-deriv V (z τ 0) + F τ) τ := by
      have hprim_d : HasDerivAt (fun r ↦ μ * lienardDampingPrim h (x r 0))
          (μ * h (x τ 0) * x τ 1) τ := by
        simpa only [Function.comp_def, mul_assoc] using ((hasDerivAt_lienardDampingPrim
          (IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).continuous (x τ 0)).comp τ hxd.1
          ).const_mul μ
      exact (hxd.2.add hprim_d).congr_deriv (by
        simp only [z, toLienardPlane_zero_coord]; ring)
    have hV_d : HasDerivAt (fun r ↦ V (z r 0) - V 0)
        (deriv V (z τ 0) * (z τ 1 - μ * lienardDampingPrim h (z τ 0))) τ :=
      ((differentiable_V μ h V (z τ 0)).hasDerivAt.comp τ hzd0).sub_const (V 0)
    have hz1_d : HasDerivAt (fun r ↦ z r 1 ^ 2 / 2) (z τ 1 * (-deriv V (z τ 0) + F τ)) τ := by
      simpa only [Pi.pow_apply] using ((hzd1.pow 2).div_const 2).congr_deriv (by ring)
    have hw_d : HasDerivAt w
        (-μ * deriv V (z τ 0) * lienardDampingPrim h (z τ 0) + z τ 1 * F τ) τ :=
      ((hV_d.add hz1_d).add_const 1).congr_deriv (by ring)
    rw [hw_d.deriv]
    have hcross : z τ 1 * F τ ≤ z τ 1 ^ 2 / 2 + K ^ 2 / 2 := by
      have hsq : 0 ≤ (z τ 1 - F τ) ^ 2 := sq_nonneg _
      have hFK : F τ ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (F τ)]; exact sq_le_sq' (by linarith [abs_nonneg (F τ)]) hτ_F
      nlinarith
    have hVnn : 0 ≤ V (z τ 0) - V 0 := sub_nonneg.mpr (V_zero_le μ h V (z τ 0))
    have hC₀_ge : 1 ≤ C₀ := by dsimp only [C₀]; linarith [sq_nonneg K]
    have hw_eq : w τ = (V (z τ 0) - V 0) + z τ 1 ^ 2 / 2 + 1 := rfl
    have hstep1 : -μ * deriv V (z τ 0) * lienardDampingPrim h (z τ 0) + z τ 1 * F τ ≤
        M₀ + (z τ 1 ^ 2 / 2 + K ^ 2 / 2) := add_le_add (hbound_M₀ (z τ 0)) hcross
    have hstep2 : M₀ + (z τ 1 ^ 2 / 2 + K ^ 2 / 2) ≤ C₀ * w τ := by
      rw [hw_eq]
      have h1 : M₀ + K ^ 2 / 2 + 1 = C₀ := rfl
      have h2 : z τ 1 ^ 2 / 2 ≤ C₀ * (z τ 1 ^ 2 / 2) :=
        le_mul_of_one_le_left (by positivity) hC₀_ge
      have h3 : 0 ≤ C₀ * (V (z τ 0) - V 0) := mul_nonneg (by positivity) hVnn
      nlinarith
    exact hstep1.trans hstep2
  have hw_le_int : ∀ r ∈ Icc 0 s, w r ≤ w 0 + ∫ τ in (0 : ℝ)..r, C₀ * w τ := fun r hr ↦ by
    have hr_sub : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc_right hr.2
    have hw_ac_r : AbsolutelyContinuousOnInterval w 0 r :=
      hw_ac.mono (by rw [uIcc_of_le hr.1, uIcc_of_le hs0]; exact hr_sub)
    have hmono : (∫ τ in (0 : ℝ)..r, deriv w τ) ≤ ∫ τ in (0 : ℝ)..r, C₀ * w τ :=
      intervalIntegral.integral_mono_ae_restrict hr.1 hw_ac_r.intervalIntegrable_deriv
        (ContinuousOn.intervalIntegrable_of_Icc hr.1 (continuousOn_const.mul (hw_cont.mono hr_sub)))
        (ae_restrict_of_ae_restrict_of_subset hr_sub hw_deriv_le)
    rw [hw_ac_r.integral_deriv_eq_sub] at hmono; linarith
  have hgron := le_mul_exp_integral_of_le_add_integral_mul_l1 hw_cont
    (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hC₀.le) hw_le_int t ht
  have hz_mem : z t ∈ L_set := by
    have hexp_eq : (∫ τ in (0 : ℝ)..t, C₀) = C₀ * t := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hw0_eq : w 0 = classicalLienardEnergy V (toLienardPlane μ h x₀) + 1 := by
      simp [w, z, hx0_eq]
    have hlt_E : classicalLienardEnergy V (z t) + 1 ≤ E_max := by
      calc classicalLienardEnergy V (z t) + 1 = w t := rfl
        _ ≤ w 0 * Real.exp (C₀ * t) := by rwa [hexp_eq] at hgron
        _ ≤ (classicalLienardEnergy V (toLienardPlane μ h x₀) + 1) * Real.exp (C₀ * T) := by
            rw [hw0_eq]; gcongr
            · exact (classicalLienardEnergy_nonneg μ h V _).trans (by linarith)
            · exact ht.2.trans hsT
    exact (le_add_of_nonneg_right zero_le_one).trans hlt_E
  have hball := hR₀ ⟨z t, hz_mem, ofLienardPlane_toLienardPlane μ h (x t)⟩
  rw [mem_closedBall_zero_iff] at hball; exact hball.trans (le_max_left _ _)

end WithLienard

end EnergyAndDrivenBound

section GlobalFlow

variable (μ : ℝ) (h V : ℝ → ℝ) [IsLienard μ h V]

theorem exists_lienardMaximalSpec (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, γ t ∈ univ ∧ HasDerivAt γ (classicalLienardField μ h V (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)),
        IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, δ t ∈ univ ∧ HasDerivAt δ (classicalLienardField μ h V (δ t)) t) →
        I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T,
          δ t ∈ univ ∧ HasDerivWithinAt δ (classicalLienardField μ h V (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ univ →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) :=
  exists_maximalSolutionOn_open isOpen_univ (contDiff_lienardField μ h V).contDiffOn
    (mem_univ x₀)

/-- Maximal open interval of existence (containing `[0, ∞)`) of `ODE.lienardFlow`. -/
@[expose] noncomputable def lienardMaxInterval (x₀ : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  (exists_lienardMaximalSpec μ h V x₀).choose

/-- Canonical autonomous flow of `ODE.classicalLienardField μ h V`. -/
@[expose] noncomputable def lienardFlow (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose t

/-- Conjugate autonomous flow on the Liénard plane. -/
@[expose] noncomputable def lienardPlaneFlow (t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toLienardPlane μ h (lienardFlow μ h V t (ofLienardPlane μ h z₀))

theorem lienardFlow_def (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    lienardFlow μ h V t x₀ = (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose t := rfl
theorem lienardPlaneFlow_def (t : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    lienardPlaneFlow μ h V t z₀ =
      toLienardPlane μ h (lienardFlow μ h V t (ofLienardPlane μ h z₀)) := rfl
include μ h V in
theorem isOpen_lienardMaxInterval (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (lienardMaxInterval μ h V x₀) :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.1

include μ h V in
theorem ordConnected_lienardMaxInterval (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (lienardMaxInterval μ h V x₀).OrdConnected :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.1

include μ h V in
theorem zero_mem_lienardMaxInterval (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (0 : ℝ) ∈ lienardMaxInterval μ h V x₀ :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.2.1

@[simp] theorem lienardFlow_zero (x₀ : EuclideanSpace ℝ (Fin 2)) :
    lienardFlow μ h V 0 x₀ = x₀ :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.2.2.1
@[simp] theorem lienardPlaneFlow_zero (z₀ : EuclideanSpace ℝ (Fin 2)) :
    lienardPlaneFlow μ h V 0 z₀ = z₀ := by
  rw [lienardPlaneFlow_def, lienardFlow_zero, toLienardPlane_ofLienardPlane]

theorem hasDerivAt_lienardFlow {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ lienardMaxInterval μ h V x₀) :
    HasDerivAt (fun s ↦ lienardFlow μ h V s x₀)
      (classicalLienardField μ h V (lienardFlow μ h V t x₀)) t :=
  ((exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.2.2.2.1 t ht).2

theorem hasDerivAt_lienardPlaneFlow {z₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ lienardMaxInterval μ h V (ofLienardPlane μ h z₀)) :
    HasDerivAt (fun s ↦ lienardPlaneFlow μ h V s z₀)
      (lienardPlaneField μ h V (lienardPlaneFlow μ h V t z₀)) t := by
  simpa only [lienardPlaneFlow_def] using
    (hasDerivAt_toLienardPlane_iff (V := V)
      (IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).continuous).mpr
      (hasDerivAt_lienardFlow μ h V ht)

theorem subset_and_eqOn_lienardFlow_of_isOpen {I : Set ℝ} {δ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hδ0 : δ 0 = x₀)
    (hδ : ∀ t ∈ I, HasDerivAt δ (classicalLienardField μ h V (δ t)) t) :
    I ⊆ lienardMaxInterval μ h V x₀ ∧ EqOn δ (fun t ↦ lienardFlow μ h V t x₀) I :=
  (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.2.2.2.2.1 I δ hI_open hI_ord
    h0I hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩

private lemma energy_bound_along_solution {T : ℝ} (_hT : 0 ≤ T)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {M₀ : ℝ}
    (hbound : ∀ u : ℝ, -μ * deriv V u * lienardDampingPrim h u ≤ M₀)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (classicalLienardField μ h V (γ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, classicalLienardEnergy V (toLienardPlane μ h (γ t)) ≤
      classicalLienardEnergy V (toLienardPlane μ h (γ 0)) + M₀ * t := by
  intro t ht
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ toLienardPlane μ h (γ s)
  have hz_d : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ classicalLienardEnergy V (z s) - M₀ * s)
      (-μ * deriv V (z r 0) * lienardDampingPrim h (z r 0) - M₀) (Icc 0 t) r := fun r hr ↦ by
    have hr_T : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hz_r : HasDerivWithinAt z (lienardPlaneField μ h V (z r)) (Icc 0 t) r :=
      ((hasDerivWithinAt_toLienardPlane_iff
        (IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).continuous).mpr
        (hγ r hr_T)).mono (Icc_subset_Icc_right ht.2)
    exact (hasDerivWithinAt_classicalLienardEnergy_along_plane μ h V hz_r).sub
      (((hasDerivAt_id r).const_mul M₀).hasDerivWithinAt.congr_deriv (by simp))
  have hanti : AntitoneOn (fun s ↦ classicalLienardEnergy V (z s) - M₀ * s) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun r hr ↦ (hz_d r hr).continuousWithinAt)
      (fun r hr ↦ (hz_d r (interior_subset hr)).mono interior_subset)
      (fun r _ ↦ sub_nonpos.mpr (hbound (z r 0)))
  have hle := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [mul_zero, sub_zero] at hle
  change classicalLienardEnergy V (z t) ≤ classicalLienardEnergy V (z 0) + M₀ * t; linarith

/-- Forward global existence: `[0, ∞)` is always contained in `ODE.lienardMaxInterval`. -/
theorem Ici_subset_lienardMaxInterval (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Ici (0 : ℝ) ⊆ lienardMaxInterval μ h V x₀ := by
  let J := lienardMaxInterval μ h V x₀
  have hJ_open := isOpen_lienardMaxInterval μ h V x₀
  have hJ_ord := ordConnected_lienardMaxInterval μ h V x₀
  have h0J := zero_mem_lienardMaxInterval μ h V x₀
  have hescape := (exists_lienardMaximalSpec μ h V x₀).choose_spec.choose_spec.2.2.2.2.2.2.2
  have hunb : ¬ BddAbove J := fun hbdd ↦ by
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε)
      (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    obtain ⟨M₀, hM₀, hbound⟩ := exists_upper_bound_damping_power μ h V
    let C_top : ℝ := classicalLienardEnergy V (toLienardPlane μ h x₀) + M₀ * sSup J
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      ofLienardPlane μ h '' {w | classicalLienardEnergy V w ≤ C_top}
    have hK : IsCompact K := (isCompact_sublevel_lienardEnergy μ h V C_top).image
      (contDiff_ofLienardPlane (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).continuous
    have htrap : ∀ t ∈ Ico 0 (sSup J), lienardFlow μ h V t x₀ ∈ K := fun t ht ↦ by
      have hE_le := energy_bound_along_solution μ h V ht.1 hbound (fun r hr ↦
        (hasDerivAt_lienardFlow μ h V (hIco_sub ⟨hr.1, hr.2.trans_lt ht.2⟩)).hasDerivWithinAt)
        t ⟨ht.1, le_rfl⟩
      rw [lienardFlow_zero] at hE_le
      have hE_top : classicalLienardEnergy V (toLienardPlane μ h (lienardFlow μ h V t x₀)) ≤
          C_top := by
        have htM : M₀ * t ≤ M₀ * sSup J := mul_le_mul_of_nonneg_left ht.2.le hM₀; linarith
      exact ⟨toLienardPlane μ h (lienardFlow μ h V t x₀), hE_top,
        ofLienardPlane_toLienardPlane _ _ _⟩
    obtain ⟨t, ht_Ioo, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) (hescape hbdd K hK (subset_univ _))).exists
    exact ht_notK (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
  exact hJ_ord.out h0J hs ⟨ht, hts.le⟩

theorem mem_lienardMaxInterval_of_nonneg {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t) :
    t ∈ lienardMaxInterval μ h V x₀ := Ici_subset_lienardMaxInterval μ h V x₀ ht

theorem hasDerivAt_lienardFlow_of_nonneg {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ lienardFlow μ h V s x₀)
      (classicalLienardField μ h V (lienardFlow μ h V t x₀)) t :=
  hasDerivAt_lienardFlow μ h V (mem_lienardMaxInterval_of_nonneg μ h V ht)

theorem eqOn_of_hasDerivWithinAt_lienardField_left {a b : ℝ} (hab : a ≤ b)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (classicalLienardField μ h V (γ₁ t)) (Icc a b) t)
    (hγ₂ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (classicalLienardField μ h V (γ₂ t)) (Icc a b) t)
    (ha : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Icc a b) := by
  have hv_lip : LocallyLipschitzOn (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (classicalLienardField μ h V) :=
    (contDiff_lienardField μ h V).locallyLipschitz.locallyLipschitzOn
  have hmaps : MapsTo (fun s : ℝ ↦ s + a) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsol (γ : ℝ → EuclideanSpace ℝ (Fin 2))
      (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (classicalLienardField μ h V (γ t)) (Icc a b) t) :
      IsLocalForwardODESol (classicalLienardField μ h V) univ (γ a) (b - a) (fun s ↦ γ (s + a)) :=
    ⟨sub_nonneg.mpr hab, by simp, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [one_smul, Function.comp_def] using
        (hγ (s + a) (hmaps hs)).scomp s ((hasDerivAt_id' s).add_const a).hasDerivWithinAt hmaps⟩
  have hsol₂ := hsol γ₂ hγ₂; rw [← ha] at hsol₂
  have heq := eqOn_Icc_of_locallyLipschitzOn hv_lip (hsol γ₁ hγ₁) hsol₂
  intro t ht; simpa only [sub_add_cancel] using heq ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩

theorem eqOn_of_hasDerivWithinAt_lienardField_right {a b : ℝ} (hab : a ≤ b)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (classicalLienardField μ h V (γ₁ t)) (Icc a b) t)
    (hγ₂ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (classicalLienardField μ h V (γ₂ t)) (Icc a b) t)
    (hb : γ₁ b = γ₂ b) : EqOn γ₁ γ₂ (Icc a b) := by
  have hv_lip : LocallyLipschitzOn (univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ -classicalLienardField μ h V y) :=
    (contDiff_lienardField μ h V).neg.locallyLipschitz.locallyLipschitzOn
  have hmaps : MapsTo (fun s : ℝ ↦ b - s) (Icc 0 (b - a)) (Icc a b) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsol (γ : ℝ → EuclideanSpace ℝ (Fin 2))
      (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (classicalLienardField μ h V (γ t)) (Icc a b) t) :
      IsLocalForwardODESol (fun y ↦ -classicalLienardField μ h V y) univ (γ b) (b - a)
        (fun s ↦ γ (b - s)) :=
    ⟨sub_nonneg.mpr hab, by simp, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      simpa only [Function.comp_def, neg_one_smul] using
        (hγ (b - s) (hmaps hs)).scomp s ((hasDerivAt_id' s).const_sub b).hasDerivWithinAt hmaps⟩
  have hsol₂ := hsol γ₂ hγ₂; rw [← hb] at hsol₂
  have heq := eqOn_Icc_of_locallyLipschitzOn hv_lip (hsol γ₁ hγ₁) hsol₂
  intro t ht; simpa only [sub_sub_cancel] using heq ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩

theorem eqOn_lienardFlow_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (classicalLienardField μ h V (γ t)) (Icc 0 T) t) :
    EqOn γ (fun t ↦ lienardFlow μ h V t x₀) (Icc 0 T) :=
  eqOn_of_hasDerivWithinAt_lienardField_left μ h V hT hγ
    (fun _ ht ↦ (hasDerivAt_lienardFlow_of_nonneg μ h V ht.1).hasDerivWithinAt)
    (hγ0.trans (lienardFlow_zero μ h V x₀).symm)

theorem lienardFlow_add_of_mem {x₀ : EuclideanSpace ℝ (Fin 2)} {t s : ℝ}
    (hs : s ∈ lienardMaxInterval μ h V x₀)
    (ht : t ∈ lienardMaxInterval μ h V (lienardFlow μ h V s x₀)) :
    t + s ∈ lienardMaxInterval μ h V x₀ ∧
      lienardFlow μ h V (t + s) x₀ = lienardFlow μ h V t (lienardFlow μ h V s x₀) := by
  classical
  let y := lienardFlow μ h V s x₀
  let Jx := lienardMaxInterval μ h V x₀
  let Jy := lienardMaxInterval μ h V y
  let I : Set ℝ := (fun r ↦ r - s) ⁻¹' Jy
  have hI_open : IsOpen I :=
    (isOpen_lienardMaxInterval μ h V y).preimage (continuous_id.sub continuous_const)
  have hI_ord : I.OrdConnected := ⟨fun _ hu _ hv _ hw ↦
    (ordConnected_lienardMaxInterval μ h V y).out hu hv
      ⟨sub_le_sub_right hw.1 s, sub_le_sub_right hw.2 s⟩⟩
  have hs_I : s ∈ I := by
    simpa only [I, mem_preimage, sub_self] using zero_mem_lienardMaxInterval μ h V y
  let U : Set ℝ := Jx ∪ I
  have hU_open : IsOpen U := (isOpen_lienardMaxInterval μ h V x₀).union hI_open
  have hU_ord : U.OrdConnected := by
    rw [ordConnected_iff]
    intro a ha b hb _
    rcases ha with haJ | haI <;> rcases hb with hbJ | hbI
    · exact subset_union_left.trans' ((ordConnected_lienardMaxInterval μ h V x₀).out haJ hbJ)
    · exact fun z hz ↦ (le_total z s).elim
        (fun hzs ↦ Or.inl ((ordConnected_lienardMaxInterval μ h V x₀).out haJ hs ⟨hz.1, hzs⟩))
        (fun hsz ↦ Or.inr (hI_ord.out hs_I hbI ⟨hsz, hz.2⟩))
    · exact fun z hz ↦ (le_total z s).elim
        (fun hzs ↦ Or.inr (hI_ord.out haI hs_I ⟨hz.1, hzs⟩))
        (fun hsz ↦ Or.inl ((ordConnected_lienardMaxInterval μ h V x₀).out hs hbJ ⟨hsz, hz.2⟩))
    · exact subset_union_right.trans' (hI_ord.out haI hbI)
  have h0U : (0 : ℝ) ∈ U := Or.inl (zero_mem_lienardMaxInterval μ h V x₀)
  have hshift : ∀ τ ∈ I, HasDerivAt (fun u ↦ lienardFlow μ h V (u - s) y)
      (classicalLienardField μ h V (lienardFlow μ h V (τ - s) y)) τ := fun τ hτ ↦ by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hasDerivAt_lienardFlow μ h V hτ).scomp τ ((hasDerivAt_id τ).sub_const s)
  have hoverlap : EqOn (fun r ↦ lienardFlow μ h V r x₀)
      (fun r ↦ lienardFlow μ h V (r - s) y) (Jx ∩ I) := fun r hr ↦ by
    rcases le_total s r with hsr | hrs
    · have hsub : Icc s r ⊆ Jx ∩ I := fun _ hτ ↦
        ⟨(ordConnected_lienardMaxInterval μ h V x₀).out hs hr.1 hτ, hI_ord.out hs_I hr.2 hτ⟩
      exact eqOn_of_hasDerivWithinAt_lienardField_left μ h V hsr
        (fun τ hτ ↦ (hasDerivAt_lienardFlow μ h V (hsub hτ).1).hasDerivWithinAt)
        (fun τ hτ ↦ (hshift τ (hsub hτ).2).hasDerivWithinAt) (by simp [y]) ⟨hsr, le_rfl⟩
    · have hsub : Icc r s ⊆ Jx ∩ I := fun _ hτ ↦
        ⟨(ordConnected_lienardMaxInterval μ h V x₀).out hr.1 hs hτ, hI_ord.out hr.2 hs_I hτ⟩
      exact eqOn_of_hasDerivWithinAt_lienardField_right μ h V hrs
        (fun τ hτ ↦ (hasDerivAt_lienardFlow μ h V (hsub hτ).1).hasDerivWithinAt)
        (fun τ hτ ↦ (hshift τ (hsub hτ).2).hasDerivWithinAt) (by simp [y]) ⟨le_rfl, hrs⟩
  let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦
    if r ∈ Jx then lienardFlow μ h V r x₀ else lienardFlow μ h V (r - s) y
  have hδ_in (r : ℝ) (hr : r ∈ Jx) : δ r = lienardFlow μ h V r x₀ := by
    dsimp only [δ]; split_ifs; rfl
  have hδ_out (r : ℝ) (hr : r ∉ Jx) : δ r = lienardFlow μ h V (r - s) y := by
    dsimp only [δ]; split_ifs; rfl
  have hδ0 : δ 0 = x₀ := by
    rw [hδ_in 0 (zero_mem_lienardMaxInterval μ h V x₀), lienardFlow_zero]
  have hδ_deriv : ∀ r ∈ U, HasDerivAt δ (classicalLienardField μ h V (δ r)) r := fun r hr ↦ by
    rcases hr with hrJ | hrI
    · have hev : δ =ᶠ[𝓝 r] (fun u ↦ lienardFlow μ h V u x₀) := by
        filter_upwards [(isOpen_lienardMaxInterval μ h V x₀).mem_nhds hrJ] with u hu
        exact hδ_in u hu
      rw [hδ_in r hrJ]; exact (hasDerivAt_lienardFlow μ h V hrJ).congr_of_eventuallyEq hev
    · have hev : δ =ᶠ[𝓝 r] (fun u ↦ lienardFlow μ h V (u - s) y) := by
        filter_upwards [hI_open.mem_nhds hrI] with u hu
        by_cases huJ : u ∈ Jx
        · exact (hδ_in u huJ).trans (hoverlap ⟨huJ, hu⟩)
        · exact hδ_out u huJ
      have hδr : δ r = lienardFlow μ h V (r - s) y := by
        by_cases hrJ : r ∈ Jx
        · exact (hδ_in r hrJ).trans (hoverlap ⟨hrJ, hrI⟩)
        · exact hδ_out r hrJ
      rw [hδr]; exact (hshift r hrI).congr_of_eventuallyEq hev
  obtain ⟨hU_sub, hU_eq⟩ := subset_and_eqOn_lienardFlow_of_isOpen μ h V hU_open hU_ord h0U hδ0
    hδ_deriv
  have hts_I : t + s ∈ I := by simpa only [I, mem_preimage, add_sub_cancel_right] using ht
  have hmem_J : t + s ∈ Jx := hU_sub (Or.inr hts_I)
  refine ⟨hmem_J, ?_⟩
  have heq : δ (t + s) = lienardFlow μ h V (t + s) x₀ := hU_eq (Or.inr hts_I)
  have hδts : δ (t + s) = lienardFlow μ h V t y := by
    rw [hδ_in (t + s) hmem_J]
    simpa only [add_sub_cancel_right] using hoverlap ⟨hmem_J, hts_I⟩
  exact heq.symm.trans hδts

theorem lienardFlow_add (x₀ : EuclideanSpace ℝ (Fin 2)) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    lienardFlow μ h V (t + s) x₀ = lienardFlow μ h V t (lienardFlow μ h V s x₀) :=
  (lienardFlow_add_of_mem μ h V (mem_lienardMaxInterval_of_nonneg μ h V hs)
    (mem_lienardMaxInterval_of_nonneg μ h V ht)).2

theorem lienardMaxInterval_neg_state (x₀ : EuclideanSpace ℝ (Fin 2)) :
    lienardMaxInterval μ h V (-x₀) = lienardMaxInterval μ h V x₀ := by
  have hsub : ∀ y : EuclideanSpace ℝ (Fin 2),
      lienardMaxInterval μ h V y ⊆ lienardMaxInterval μ h V (-y) := fun y ↦
    (subset_and_eqOn_lienardFlow_of_isOpen μ h V
      (isOpen_lienardMaxInterval μ h V y) (ordConnected_lienardMaxInterval μ h V y)
      (zero_mem_lienardMaxInterval μ h V y) (by simp)
      fun t ht ↦ hasDerivAt_neg_of_odd_field (lienardField_neg μ h V)
        (hasDerivAt_lienardFlow μ h V ht)).1
  exact Subset.antisymm (by simpa only [neg_neg] using hsub (-x₀)) (hsub x₀)

theorem lienardFlow_neg_state {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ lienardMaxInterval μ h V x₀) :
    lienardFlow μ h V t (-x₀) = -lienardFlow μ h V t x₀ :=
  ((subset_and_eqOn_lienardFlow_of_isOpen μ h V
    (isOpen_lienardMaxInterval μ h V x₀) (ordConnected_lienardMaxInterval μ h V x₀)
    (zero_mem_lienardMaxInterval μ h V x₀) (by simp)
    fun s hs ↦ hasDerivAt_neg_of_odd_field (lienardField_neg μ h V)
      (hasDerivAt_lienardFlow μ h V hs)).2 ht).symm

@[simp] theorem lienardFlow_zero_state (t : ℝ) : lienardFlow μ h V t 0 = 0 := by
  have hsub_eq := subset_and_eqOn_lienardFlow_of_isOpen μ h V isOpen_univ ordConnected_univ
    (mem_univ (0 : ℝ)) rfl (fun s _ ↦
      (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).congr_deriv
        ((lienardField_eq_zero_iff μ h V).mpr rfl).symm)
  exact (hsub_eq.2 (mem_univ t)).symm

@[simp] theorem lienardFlow_eq_zero_iff {x₀ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : t ∈ lienardMaxInterval μ h V x₀) :
    lienardFlow μ h V t x₀ = 0 ↔ x₀ = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact lienardFlow_zero_state μ h V t⟩
  rcases le_total 0 t with h0t | ht0
  · have hsub : Icc 0 t ⊆ lienardMaxInterval μ h V x₀ :=
      (ordConnected_lienardMaxInterval μ h V x₀).out (zero_mem_lienardMaxInterval μ h V x₀) ht
    have heq := eqOn_of_hasDerivWithinAt_lienardField_right μ h V h0t
      (fun s hs ↦ (hasDerivAt_lienardFlow μ h V (hsub hs)).hasDerivWithinAt)
      (fun s _ ↦ (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt.congr_deriv
        ((lienardField_eq_zero_iff μ h V).mpr rfl).symm)
      h0 ⟨le_rfl, h0t⟩
    simpa only [lienardFlow_zero] using heq
  · have hsub : Icc t 0 ⊆ lienardMaxInterval μ h V x₀ :=
      (ordConnected_lienardMaxInterval μ h V x₀).out ht (zero_mem_lienardMaxInterval μ h V x₀)
    have heq := eqOn_of_hasDerivWithinAt_lienardField_left μ h V ht0
      (fun s hs ↦ (hasDerivAt_lienardFlow μ h V (hsub hs)).hasDerivWithinAt)
      (fun s _ ↦ (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt.congr_deriv
        ((lienardField_eq_zero_iff μ h V).mpr rfl).symm)
      h0 ⟨ht0, le_rfl⟩
    simpa only [lienardFlow_zero] using heq

/-- **Joint continuity of the forward Liénard semiflow** on
`Ici (0 : ℝ) × EuclideanSpace ℝ (Fin 2)`. -/
theorem continuousOn_lienardFlow :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ lienardFlow μ h V p.1 p.2)
      (Ici 0 ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ hp₀
  have ht₀ : 0 ≤ t₀ := hp₀.1
  let T : ℝ := t₀ + 1
  have hT : 0 < T := by positivity
  let φ := fun s x ↦ lienardFlow μ h V s x
  obtain ⟨M₀, hM₀, hbound⟩ := exists_upper_bound_damping_power μ h V
  have hE₀_cont : Continuous (fun x ↦ classicalLienardEnergy V (toLienardPlane μ h x)) :=
    (continuous_lienardEnergy μ h V).comp
      (lienardPlaneHomeomorph μ (IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).continuous
        ).continuous
  obtain ⟨E_init, hE_init⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    hE₀_cont.continuousOn
  let C_trap : ℝ := max E_init 0 + M₀ * T
  let K_trap : Set (EuclideanSpace ℝ (Fin 2)) :=
    ofLienardPlane μ h '' {z | classicalLienardEnergy V z ≤ C_trap}
  have hK_comp : IsCompact K_trap := (isCompact_sublevel_lienardEnergy μ h V C_trap).image
    (contDiff_ofLienardPlane (IsLienard.contDiff_h (μ := μ) (h := h) (V := V))).continuous
  obtain ⟨L, hL⟩ := ((contDiff_lienardField μ h V).locallyLipschitz.locallyLipschitzOn.mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn
    (contDiff_lienardField μ h V).continuous.continuousOn
  have htrap_ball : ∀ x ∈ Metric.closedBall x₀ 1, ∀ s ∈ Icc 0 T, φ s x ∈ K_trap :=
    fun x hx s hs ↦ by
      have hE := energy_bound_along_solution μ h V hT.le hbound (γ := fun r ↦ φ r x)
        (fun r hr ↦ (hasDerivAt_lienardFlow_of_nonneg μ h V hr.1).hasDerivWithinAt) s hs
      rw [show φ 0 x = x from lienardFlow_zero μ h V x] at hE
      have hE0 : classicalLienardEnergy V (toLienardPlane μ h x) ≤ max E_init 0 :=
        (le_abs_self _).trans ((hE_init x hx).trans (le_max_left _ _))
      have hEs : classicalLienardEnergy V (toLienardPlane μ h (φ s x)) ≤ C_trap :=
        hE.trans (add_le_add hE0 (mul_le_mul_of_nonneg_left hs.2 hM₀))
      exact ⟨toLienardPlane μ h (φ s x), hEs, ofLienardPlane_toLienardPlane _ _ _⟩
  have hx₀_K : x₀ ∈ K_trap := by
    have h0 := htrap_ball x₀ (Metric.mem_closedBall_self zero_le_one) 0 ⟨le_rfl, hT.le⟩
    rwa [show φ 0 x₀ = x₀ from lienardFlow_zero μ h V x₀] at h0
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hM_f x₀ hx₀_K)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η₁ : ℝ := ε / (2 * Real.exp ((L : ℝ) * T))
  let η₂ : ℝ := ε / (2 * (M_f + 1))
  let δ : ℝ := min 1 (min η₁ η₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨t, x⟩ ⟨ht0, _⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| < δ := by
    simpa only [Real.dist_eq] using (le_max_left (dist t t₀) (dist x x₀)).trans_lt hdist
  have hdx : dist x x₀ < δ := (le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist
  have ht_Icc : t ∈ Icc 0 T :=
    ⟨ht0, by dsimp [T]; linarith [(abs_lt.mp (hdt.trans_le (min_le_left _ _))).2]⟩
  have hx_ball : x ∈ Metric.closedBall x₀ 1 :=
    (hdx.trans_le (min_le_left _ _)).le
  have hcont_x : ContinuousOn (fun s ↦ φ s x) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_lienardFlow_of_nonneg μ h V hs.1).continuousAt.continuousWithinAt
  have hcont_x₀ : ContinuousOn (fun s ↦ φ s x₀) (Icc 0 T) := fun s hs ↦
    (hasDerivAt_lienardFlow_of_nonneg μ h V hs.1).continuousAt.continuousWithinAt
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ classicalLienardField μ h V) (s := fun _ ↦ K_trap) (K := L)
    (a := 0) (b := T) (f := fun s ↦ φ s x) (g := fun s ↦ φ s x₀) (δ := dist x x₀)
    (fun _ _ ↦ hL) hcont_x
    (fun s hs ↦ (hasDerivAt_lienardFlow_of_nonneg μ h V hs.1).hasDerivWithinAt)
    (fun s hs ↦ htrap_ball x hx_ball s (Ico_subset_Icc_self hs)) hcont_x₀
    (fun s hs ↦ (hasDerivAt_lienardFlow_of_nonneg μ h V hs.1).hasDerivWithinAt)
    (fun s hs ↦ htrap_ball x₀ (Metric.mem_closedBall_self zero_le_one) s
      (Ico_subset_Icc_self hs))
    (by simp [φ]) t ht_Icc
  simp only [sub_zero] at hgron
  have hpart1 : dist (φ t x) (φ t x₀) < ε / 2 := by
    have hdx_η₁ : dist x x₀ < η₁ := hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_Icc.2 L.coe_nonneg)
    calc dist (φ t x) (φ t x₀)
      _ ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := hgron
      _ ≤ dist x x₀ * Real.exp ((L : ℝ) * T) := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < η₁ * Real.exp ((L : ℝ) * T) := mul_lt_mul_of_pos_right hdx_η₁ (Real.exp_pos _)
      _ = ε / 2 := by dsimp [η₁]; field_simp
  have hpart2 : dist (φ t x₀) (φ t₀ x₀) < ε / 2 := by
    have hdt_η₂ : |t - t₀| < η₂ := hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ φ s x₀) (f' := fun s ↦ classicalLienardField μ h V (φ s x₀))
      (s := Icc 0 T) (C := M_f)
      (fun s hs ↦ (hasDerivAt_lienardFlow_of_nonneg μ h V hs.1).hasDerivWithinAt)
      (fun s hs ↦ hM_f (φ s x₀)
        (htrap_ball x₀ (Metric.mem_closedBall_self zero_le_one) s hs))
      (convex_Icc 0 T) ⟨ht₀, by dsimp [T]; linarith⟩ ht_Icc
    rw [← dist_eq_norm, Real.norm_eq_abs] at hmv
    calc dist (φ t x₀) (φ t₀ x₀)
      _ ≤ M_f * |t - t₀| := hmv
      _ ≤ (M_f + 1) * |t - t₀| := by gcongr; linarith
      _ < (M_f + 1) * η₂ := mul_lt_mul_of_pos_left hdt_η₂ (by linarith)
      _ = ε / 2 := by dsimp [η₂]; field_simp
  calc dist (φ t x) (φ t₀ x₀)
    _ ≤ dist (φ t x) (φ t x₀) + dist (φ t x₀) (φ t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

end GlobalFlow

end FieldsAndDiffeo

/-! ### 4. Van der Pol Instantiation & Positive-Damping Sharpness Counterexample -/

section Benchmarks

/-- Van der Pol damping profile `h(x) = x ^ 2 - 1`. -/
@[expose] def vanDerPolDamping (x : ℝ) : ℝ := x ^ 2 - 1

/-- Van der Pol harmonic potential `V(x) = x ^ 2 / 2`. -/
@[expose] noncomputable def vanDerPolPotential (x : ℝ) : ℝ := x ^ 2 / 2

theorem vanDerPolDamping_def (x : ℝ) : vanDerPolDamping x = x ^ 2 - 1 := rfl
theorem vanDerPolPotential_def (x : ℝ) : vanDerPolPotential x = x ^ 2 / 2 := rfl
@[simp, grind =] theorem vanDerPolDamping_apply (x : ℝ) : vanDerPolDamping x = x ^ 2 - 1 := rfl
@[simp, grind =] theorem vanDerPolPotential_apply (x : ℝ) : vanDerPolPotential x = x ^ 2 / 2 := rfl

@[simp] theorem deriv_vanDerPolPotential (x : ℝ) : deriv vanDerPolPotential x = x := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  exact hd.deriv

@[simp] theorem lienardDampingPrim_vanDerPol (x : ℝ) :
    lienardDampingPrim vanDerPolDamping x = x ^ 3 / 3 - x := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3 - r) (vanDerPolDamping s) s := fun s _ ↦
    (((hasDerivAt_pow 3 s).div_const 3).sub (hasDerivAt_id s)).congr_deriv
      (by rw [vanDerPolDamping_apply]; ring)
  have hcont : Continuous vanDerPolDamping := (continuous_id.pow 2).sub continuous_const
  simpa [lienardDampingPrim_def] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 x)

/-- For every `μ > 0`, the van der Pol oscillator satisfies `ODE.IsLienard`. -/
theorem isLienard_vanDerPol {μ : ℝ} (hμ : 0 < μ) :
    IsLienard μ vanDerPolDamping vanDerPolPotential where
  mu_pos := hμ
  contDiff_h := (contDiff_id.pow 2).sub contDiff_const
  even_h := fun x ↦ by simp [vanDerPolDamping]
  contDiff_V := (contDiff_id.pow 2).div_const 2
  even_V := fun x ↦ by simp [vanDerPolPotential]
  deriv_V_pos := fun x hx ↦ by simpa using hx
  tendsto_V_atTop := by
    change Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  exists_damping_zero := by
    refine ⟨Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num), ?_, ?_, ?_⟩
    · intro x hx; rw [lienardDampingPrim_vanDerPol]
      have hx3 : x ^ 2 < 3 := by
        rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact sq_lt_sq' (by linarith [hx.1, Real.sqrt_nonneg 3]) hx.2
      nlinarith [hx.1]
    · intro x hx; rw [lienardDampingPrim_vanDerPol]
      have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by norm_num)).trans hx
      have h3x : 3 < x ^ 2 := by
        rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg 3, hx]) hx
      nlinarith
    · intro x hx y hy hxy
      rw [lienardDampingPrim_vanDerPol, lienardDampingPrim_vanDerPol]
      have hx_pos : 0 < x := (Real.sqrt_pos.mpr (by norm_num)).trans hx
      have hy_pos : 0 < y := hx_pos.trans_le hxy
      have h3x : 3 < x ^ 2 := by
        rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg 3, hx]) hx
      have hdiff : y ^ 3 / 3 - y - (x ^ 3 / 3 - x) =
          (y - x) * ((y ^ 2 + y * x + x ^ 2) / 3 - 1) := by ring
      have hfac : 0 < (y ^ 2 + y * x + x ^ 2) / 3 - 1 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr hxy) hfac.le]
  tendsto_dampingPrim_atTop := by
    have heq : lienardDampingPrim vanDerPolDamping = fun x : ℝ ↦ x * (x ^ 2 / 3 - 1) := by
      funext x; rw [lienardDampingPrim_vanDerPol]; ring
    rw [heq]
    exact tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)))

instance instIsLienardVanDerPol {μ : ℝ} [Fact (0 < μ)] :
    IsLienard μ vanDerPolDamping vanDerPolPotential :=
  isLienard_vanDerPol Fact.out

@[simp] theorem lienardDampingZero_vanDerPol {μ : ℝ} (hμ : 0 < μ) :
    @lienardDampingZero μ vanDerPolDamping vanDerPolPotential (isLienard_vanDerPol hμ) =
      Real.sqrt 3 := by
  let _ : IsLienard μ vanDerPolDamping vanDerPolPotential := isLienard_vanDerPol hμ
  symm
  rw [← lienardDampingPrim_eq_zero_iff_of_pos μ vanDerPolDamping vanDerPolPotential
    (Real.sqrt_pos.mpr (by norm_num)), lienardDampingPrim_vanDerPol]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 3 ^ 3 / 3 - Real.sqrt 3 = Real.sqrt 3 * (Real.sqrt 3 ^ 2 / 3 - 1) := by ring
    _ = 0 := by rw [hsq]; norm_num

/-- **Sharpness counterexample (nonnegative damping)**: `IsLienard μ h V` fails whenever
`∀ x, 0 ≤ h x`. -/
theorem not_isLienard_of_damping_nonneg {μ : ℝ} {h V : ℝ → ℝ} (hh_nn : ∀ x, 0 ≤ h x) :
    ¬ IsLienard μ h V := by
  intro hL
  obtain ⟨a, ha, hneg, -, -⟩ := hL.exists_damping_zero
  have hlt := hneg (a / 2) ⟨half_pos ha, half_lt_self ha⟩
  have hge : 0 ≤ lienardDampingPrim h (a / 2) := by
    rw [lienardDampingPrim_def]
    exact intervalIntegral.integral_nonneg (half_pos ha).le fun s _ ↦ hh_nn s
  linarith

/-- **Positive-damping periodic-orbit obstruction**: strictly positive damping excludes all
nonconstant periodic orbits. -/
theorem not_exists_nonconst_periodic_lienard_of_damping_pos {μ : ℝ} {h V : ℝ → ℝ}
    (hμ : 0 < μ) (hh : ∀ x, 0 < h x) (hV_cd : ContDiff ℝ 1 V)
    (hV_pos : ∀ x ≠ 0, 0 < x * deriv V x) {x : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 < T) (hx : ∀ t, HasDerivAt x (classicalLienardField μ h V (x t)) t)
    (hper : Function.Periodic x T) : ∀ t, x t = 0 := by
  let E : ℝ → ℝ := fun t ↦ V (x t 0) + (x t 1) ^ 2 / 2
  have hE_deriv : ∀ t, HasDerivAt E (-μ * h (x t 0) * (x t 1) ^ 2) t := fun t ↦ by
    have hxd := hasDerivAt_iff_coord.mp (hx t)
    have hVd : HasDerivAt (fun s ↦ V (x s 0)) (deriv V (x t 0) * x t 1) t :=
      (hV_cd.differentiable one_ne_zero (x t 0)).hasDerivAt.comp t hxd.1
    have hx1d : HasDerivAt (fun s ↦ (x s 1) ^ 2 / 2)
        (x t 1 * (-μ * h (x t 0) * x t 1 - deriv V (x t 0))) t := by
      simpa only [Pi.pow_apply] using ((hxd.2.pow 2).div_const 2).congr_deriv (by ring)
    exact (hVd.add hx1d).congr_deriv (by ring)
  have hE_anti : Antitone E := antitone_of_deriv_nonpos (fun t ↦ (hE_deriv t).differentiableAt)
    fun t ↦ by
      rw [(hE_deriv t).deriv]
      have hp : 0 ≤ μ * h (x t 0) * (x t 1) ^ 2 :=
        mul_nonneg (mul_nonneg hμ.le (hh (x t 0)).le) (sq_nonneg _)
      linarith
  have hE_per : Function.Periodic E T := fun t ↦ by simp [E, hper t]
  have hE_const : ∀ t, E t = E 0 := fun t ↦ by
    obtain ⟨n, hn_mem⟩ : ∃ n : ℤ, t - n • T ∈ Icc 0 T := by
      let n : ℤ := ⌊t / T⌋
      refine ⟨n, ?_, ?_⟩
      · have h1 := Int.floor_le (t / T); rw [le_div_iff₀ hT] at h1; rw [zsmul_eq_mul]; linarith
      · have h2 := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at h2
        rw [zsmul_eq_mul]; linarith
    have hle1 : E (t - n • T) ≤ E 0 := hE_anti hn_mem.1
    have hle2 : E T ≤ E (t - n • T) := hE_anti hn_mem.2
    have hET : E T = E 0 := by simpa using hE_per 0
    have hshift : E (t - n • T) = E t := by
      have hp := hE_per.zsmul n (t - n • T)
      simpa only [sub_add_cancel] using hp.symm
    linarith
  have hx1_zero : ∀ t, x t 1 = 0 := fun t ↦ by
    have hd0 : HasDerivAt E 0 t :=
      (hasDerivAt_const t (E 0)).congr_of_eventuallyEq (Eventually.of_forall hE_const)
    have hval := (hE_deriv t).unique hd0
    have hh_pos : 0 < μ * h (x t 0) := mul_pos hμ (hh (x t 0))
    exact sq_eq_zero_iff.mp (by nlinarith)
  have hx0_zero : ∀ t, x t 0 = 0 := fun t ↦ by
    have hxd := (hasDerivAt_iff_coord.mp (hx t)).2
    have hd0 : HasDerivAt (fun s ↦ x s 1) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hx1_zero)
    have hval := hxd.unique hd0
    change -μ * h (x t 0) * x t 1 - deriv V (x t 0) = 0 at hval
    rw [hx1_zero t, mul_zero, sub_eq_neg_self.mpr rfl, neg_eq_zero] at hval
    by_contra hne
    have hp := hV_pos (x t 0) hne
    rw [hval, mul_zero] at hp
    exact lt_irrefl 0 hp
  exact fun t ↦ vec2_ext_iff.mpr ⟨hx0_zero t, hx1_zero t⟩

end Benchmarks

end ODE

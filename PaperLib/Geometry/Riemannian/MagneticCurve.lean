module

public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.TwoForm.Closed

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Magnetic Fields, the Lorentz Force, and Killing Magnetic Curves

Intrinsic Riemannian theory of magnetic fields, the Lorentz force operator, magnetic curves,
magnetic vector fields along curves, and Killing magnetic two-forms on oriented 3D manifolds.

## Main declarations

- `IsMagneticField`, `lorentzForce`, `inner_lorentzForce`, `inner_lorentzForce_skew`,
  `lorentzForce_unique`, `trace_lorentzForce_eq_zero`
- `IsMagneticCurveOn`, `IsMagneticCurve`, `IsMagneticCurveOn.inner_curveVelocityWithin_self_eq`,
  `IsMagneticCurveOn.norm_curveVelocityWithin_eq`, `IsMagneticCurve.norm_curveVelocity_eq`,
  `IsMagneticCurve.kineticEnergy_eq`, `IsNormalMagneticCurveOn`, `IsNormalMagneticCurve`,
  `isNormalMagneticCurveOn_iff_exists_norm_eq_one`, `isNormalMagneticCurve_iff_norm_eq_one`,
  `isMagneticCurveOn_zero_iff_isGeodesicCurveOn`, `isMagneticCurve_zero_iff_isGeodesicCurve`,
  `IsMagneticVectorFieldAlongOn`, `IsMagneticVectorFieldAlong`
- `riemannianCross`, `musicalFlat`, `killingMagneticForm`,
  `lorentzForce_eq_riemannianCross_of_eval₂`, `hodgeStar_musicalFlat_eq_killingMagneticForm`,
  `wedge_killingMagneticForm_musicalFlat`, `eq_killingMagneticForm_iff_wedge_and_curryLeft_eq_zero`
- `not_forall_wedge_killingMagneticForm_musicalFlat_eq_volumeForm`,
  `not_forall_eq_killingMagneticForm_of_wedge_eq_volumeForm`
-/

public section
noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### 1. Magnetic fields and the Lorentz force -/

section MagneticField
variable [IsManifold I ∞ M]

variable (I) in
/-- A **magnetic field** on a smooth manifold is a closed smooth real two-form `F`. -/
def IsMagneticField (F : SmoothTwoForm I M) : Prop := F.IsClosed

theorem isMagneticField_def (F : SmoothTwoForm I M) : IsMagneticField I F ↔ F.IsClosed := (Iff.rfl)

@[simp, grind =] theorem isMagneticField_iff (F : SmoothTwoForm I M) :
    IsMagneticField I F ↔ mextDeriv F.val = 0 := SmoothForm.isClosed_def F

/-- The zero two-form is a magnetic field. -/
theorem isMagneticField_zero : IsMagneticField I (0 : SmoothTwoForm I M) := SmoothForm.isClosed_zero

/-- The sum of two magnetic fields is a magnetic field. -/
theorem IsMagneticField.add {F G : SmoothTwoForm I M} (hF : IsMagneticField I F)
    (hG : IsMagneticField I G) : IsMagneticField I (F + G) := SmoothForm.IsClosed.add hF hG

/-- The negative of a magnetic field is a magnetic field. -/
theorem IsMagneticField.neg {F : SmoothTwoForm I M} (hF : IsMagneticField I F) :
    IsMagneticField I (-F) := SmoothForm.IsClosed.neg hF

/-- A real scalar multiple of a magnetic field is a magnetic field. -/
theorem IsMagneticField.smul {F : SmoothTwoForm I M} (c : ℝ) (hF : IsMagneticField I F) :
    IsMagneticField I (c • F) := SmoothForm.IsClosed.smul c hF

end MagneticField

section LorentzForce
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Lorentz force** of a smooth two-form `F` at `x ∈ M`: the unique continuous linear
endomorphism `Φ_x : T_x M →L[ℝ] T_x M` satisfying `⟪Φ_x u, v⟫ = F_x(u, v)`. -/
def lorentzForce (F : SmoothTwoForm I M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ((Riemannian.Tensor.rieszDual (I := I) x).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
    (F.val x).curryLeft

theorem lorentzForce_def (F : SmoothTwoForm I M) (x : M) (u : TangentSpace I x) :
    lorentzForce I F x u = Riemannian.Tensor.rieszDual (I := I) x
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
        (0 : Fin 1)).symm ((F.val x).curryLeft u)) := by rfl

/-- The defining Riesz identity `⟪lorentzForce I F x u, v⟫ = F_x(u, v)`. -/
@[simp, grind =] theorem inner_lorentzForce (F : SmoothTwoForm I M) (x : M)
    (u v : TangentSpace I x) : ⟪lorentzForce I F x u, v⟫ = SmoothBundleForm.eval₂ F x u v := by
  rw [lorentzForce_def, Riemannian.Tensor.inner_rieszDual, SmoothBundleForm.eval₂_apply]
  change ((F.val x).curryLeft u) (fun _ ↦ v) = (F.val x) ![u, v]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- The Lorentz force is everywhere orthogonal to its input: `⟪Φ_x u, u⟫ = 0`. -/
theorem inner_lorentzForce_self (F : SmoothTwoForm I M) (x : M) (u : TangentSpace I x) :
    ⟪lorentzForce I F x u, u⟫ = 0 := by rw [inner_lorentzForce, SmoothBundleForm.eval₂_self]

/-- The Lorentz force is skew-adjoint: `⟪Φ_x u, v⟫ = -⟪u, Φ_x v⟫`. -/
theorem inner_lorentzForce_skew (F : SmoothTwoForm I M) (x : M) (u v : TangentSpace I x) :
    ⟪lorentzForce I F x u, v⟫ = -⟪u, lorentzForce I F x v⟫ := by
  rw [inner_lorentzForce, real_inner_comm, inner_lorentzForce, SmoothBundleForm.eval₂_swap]

/-- Uniqueness of the Lorentz force vector from its inner products against all tangent vectors. -/
theorem lorentzForce_unique (F : SmoothTwoForm I M) (x : M) {u w : TangentSpace I x}
    (hw : ∀ v : TangentSpace I x, ⟪w, v⟫ = SmoothBundleForm.eval₂ F x u v) :
    w = lorentzForce I F x u :=
  ext_inner_right ℝ fun v ↦ (hw v).trans (inner_lorentzForce F x u v).symm

@[simp] theorem lorentzForce_zero (x : M) : lorentzForce I (0 : SmoothTwoForm I M) x = 0 := by
  ext u; exact (lorentzForce_unique 0 x fun v ↦ by simp [SmoothBundleForm.eval₂_apply]).symm

@[simp] theorem lorentzForce_add (F G : SmoothTwoForm I M) (x : M) :
    lorentzForce I (F + G) x = lorentzForce I F x + lorentzForce I G x := by
  ext u; exact (lorentzForce_unique (F + G) x fun v ↦ by
    rw [add_apply, inner_add_left, inner_lorentzForce, inner_lorentzForce,
      SmoothBundleForm.eval₂_add]).symm

@[simp] theorem lorentzForce_smul (c : ℝ) (F : SmoothTwoForm I M) (x : M) :
    lorentzForce I (c • F) x = c • lorentzForce I F x := by
  ext u; exact (lorentzForce_unique (c • F) x fun v ↦ by
    rw [smul_apply, real_inner_smul_left, inner_lorentzForce, SmoothForm.eval₂_smul,
      smul_eq_mul]).symm

/-- Every skew-adjoint Lorentz force endomorphism has trace zero. -/
theorem trace_lorentzForce_eq_zero (F : SmoothTwoForm I M) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x) (lorentzForce I F x).toLinearMap = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_lorentzForce_self]

end LorentzForce

/-! ### 2. Magnetic curves, conservation of speed and energy, and magnetic vector fields -/

section MagneticCurve
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : SmoothTwoForm I M} {γ : ℝ → M} {s : Set ℝ}

variable (I F γ s) in
/-- A **magnetic curve on a parameter set `s`**: a `C²` curve whose Levi-Civita covariant
acceleration within `s` equals the Lorentz force of `F` applied to its velocity within `s`. -/
structure IsMagneticCurveOn : Prop where
  /-- The parameter set has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- The curve is `C²` on `s`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- **The Lorentz equation**: `D_t γ' = Φ(γ')` at every parameter of `s`. -/
  accelerationWithin_eq_lorentzForce :
    ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r =
      lorentzForce I F (γ r) (curveVelocityWithin I γ s r)

theorem isMagneticCurveOn_iff : IsMagneticCurveOn I F γ s ↔
    UniqueDiffOn ℝ s ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧ ∀ r ∈ s,
      accelerationWithin (leviCivitaConnection I M) γ s r =
        lorentzForce I F (γ r) (curveVelocityWithin I γ s r) :=
  ⟨fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn, h.accelerationWithin_eq_lorentzForce⟩, fun ⟨hu, hc,
    ha⟩ ↦ ⟨hu, hc, ha⟩⟩

/-- Every constant curve is a magnetic curve on any parameter set with unique derivatives. -/
theorem isMagneticCurveOn_const (hs : UniqueDiffOn ℝ s) (x : M) :
    IsMagneticCurveOn I F (fun _ : ℝ ↦ x) s :=
  ⟨hs, contMDiffOn_const, fun _ _ ↦ by rw [accelerationWithin_const, curveVelocityWithin_const,
    map_zero]⟩

variable (I F γ) in
/-- An **all-time magnetic curve**: the `s = Set.univ` case of `IsMagneticCurveOn`. -/
def IsMagneticCurve : Prop := IsMagneticCurveOn I F γ univ

theorem isMagneticCurveOn_univ : IsMagneticCurveOn I F γ univ ↔ IsMagneticCurve I F γ := (Iff.rfl)

/-- The all-time magnetic curve equation, stated with unrestricted acceleration and velocity. -/
theorem isMagneticCurve_iff : IsMagneticCurve I F γ ↔ ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧
    ∀ t : ℝ, acceleration (leviCivitaConnection I M) γ t =
      lorentzForce I F (γ t) (curveVelocity I γ t) :=
  ⟨fun h ↦ ⟨contMDiffOn_univ.mp h.contMDiffOn, fun t ↦ by
      simpa [accelerationWithin_univ,
        curveVelocityWithin_univ] using h.accelerationWithin_eq_lorentzForce t (mem_univ t)⟩,
    fun ⟨hc, ha⟩ ↦ ⟨uniqueDiffOn_univ, contMDiffOn_univ.mpr hc, fun t _ ↦ by
      simpa [accelerationWithin_univ, curveVelocityWithin_univ] using ha t⟩⟩

/-- Every constant curve is an all-time magnetic curve. -/
theorem isMagneticCurve_const (x : M) : IsMagneticCurve I F (fun _ : ℝ ↦ x) :=
  isMagneticCurveOn_const uniqueDiffOn_univ x

/-- **Conservation of squared speed along a magnetic curve** on a preconnected parameter set. -/
theorem IsMagneticCurveOn.inner_curveVelocityWithin_self_eq (h : IsMagneticCurveOn I F γ s)
    (hconn : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ⟪curveVelocityWithin I γ s a, curveVelocityWithin I γ s a⟫ =
      ⟪curveVelocityWithin I γ s b, curveVelocityWithin I γ s b⟫ := by
  have hmetric := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hmdiff := h.contMDiffOn.mdifferentiableOn (by norm_num)
  have hcoord {t} (ht : t ∈ s) := differentiableWithinAt_sectionCoord_curveVelocityWithin γ
    h.uniqueDiffOn h.contMDiffOn ht
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  apply hconn.ordConnected.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t : ℝ ↦ ⟪curveVelocityWithin I γ s t, curveVelocityWithin I γ s t⟫)
    (fun t ht ↦ hmetric.differentiableWithinAt_inner (hmdiff t ht) (hcoord ht) (hcoord ht)) _ ha hb
  intro t ht
  have hderiv : HasDerivWithinAt (fun r ↦
      ⟪curveVelocityWithin I γ s r, curveVelocityWithin I γ s r⟫) 0 s t :=
    (hmetric.hasDerivWithinAt_inner_alongCurveWithin (hmdiff t ht) (hcoord ht)
      (hcoord ht)).congr_deriv (by
      rw [← accelerationWithin_def, h.accelerationWithin_eq_lorentzForce t ht,
        inner_lorentzForce_self, real_inner_comm, inner_lorentzForce_self, add_zero])
  simpa using hderiv.hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn t ht)

/-- **Conservation of speed along a magnetic curve** on a preconnected parameter set. -/
theorem IsMagneticCurveOn.norm_curveVelocityWithin_eq (h : IsMagneticCurveOn I F γ s)
    (hconn : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖curveVelocityWithin I γ s a‖ = ‖curveVelocityWithin I γ s b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    h.inner_curveVelocityWithin_self_eq hconn ha hb]

/-- An all-time magnetic curve has constant speed. -/
theorem IsMagneticCurve.norm_curveVelocity_eq (h : IsMagneticCurve I F γ) (a b : ℝ) :
    ‖curveVelocity I γ a‖ = ‖curveVelocity I γ b‖ := by
  simpa only [curveVelocityWithin_univ] using IsMagneticCurveOn.norm_curveVelocityWithin_eq
    ((isMagneticCurveOn_univ (I := I) (F := F) (γ := γ)).mpr h) isPreconnected_univ
    (mem_univ a) (mem_univ b)

/-- **Conservation of kinetic energy** along an all-time magnetic curve. -/
theorem IsMagneticCurve.kineticEnergy_eq (h : IsMagneticCurve I F γ) (a b : ℝ) :
    (1 / 2 : ℝ) * ‖curveVelocity I γ a‖ ^ 2 = (1 / 2 : ℝ) * ‖curveVelocity I γ b‖ ^ 2 := by
  rw [h.norm_curveVelocity_eq a b]

/-- The integrated Riemannian energy of an all-time magnetic curve between `a` and `b`. -/
theorem IsMagneticCurve.energy_eq (h : IsMagneticCurve I F γ) (a b : ℝ) :
    energy I γ a b = (b - a) * ‖curveVelocity I γ a‖ ^ 2 / 2 := by
  rw [energy_def, intervalIntegral.integral_congr (g := fun _ ↦ ‖curveVelocity I γ a‖ ^ 2)
    fun t _ ↦ by dsimp only; rw [h.norm_curveVelocity_eq t a],
    intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]

variable (I F γ s) in
/-- A **normal magnetic curve on `s`**: a magnetic curve parametrized by arc length on `s`. -/
def IsNormalMagneticCurveOn : Prop :=
  IsMagneticCurveOn I F γ s ∧ ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = 1

@[simp, grind =] theorem isNormalMagneticCurveOn_iff : IsNormalMagneticCurveOn I F γ s ↔
    IsMagneticCurveOn I F γ s ∧ ∀ t ∈ s, ‖curveVelocityWithin I γ s t‖ = 1 := (Iff.rfl)

variable (I F γ) in
/-- An **all-time normal magnetic curve**: a magnetic curve on `ℝ` parametrized by arc length. -/
def IsNormalMagneticCurve : Prop := IsMagneticCurve I F γ ∧ ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1

@[simp, grind =] theorem isNormalMagneticCurve_iff : IsNormalMagneticCurve I F γ ↔
    IsMagneticCurve I F γ ∧ ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := (Iff.rfl)

/-- On a nonempty preconnected parameter set `s`, a curve is a normal magnetic curve iff it is a
magnetic curve attaining unit speed at some parameter `t₀ ∈ s`. -/
theorem isNormalMagneticCurveOn_iff_exists_norm_eq_one (hconn : IsPreconnected s)
    (hne : s.Nonempty) : IsNormalMagneticCurveOn I F γ s ↔
      IsMagneticCurveOn I F γ s ∧ ∃ t₀ ∈ s, ‖curveVelocityWithin I γ s t₀‖ = 1 :=
  ⟨fun ⟨hm, hu⟩ ↦ let ⟨t₀, ht₀⟩ := hne; ⟨hm, t₀, ht₀, hu t₀ ht₀⟩,
    fun ⟨hm, _, ht₀, hu⟩ ↦ ⟨hm, fun _ ht ↦ (hm.norm_curveVelocityWithin_eq hconn ht ht₀).trans hu⟩⟩

/-- An all-time curve is a normal magnetic curve iff it is a magnetic curve attaining unit speed
at a single prescribed parameter `t₀`. -/
theorem isNormalMagneticCurve_iff_norm_eq_one (t₀ : ℝ) :
    IsNormalMagneticCurve I F γ ↔ IsMagneticCurve I F γ ∧ ‖curveVelocity I γ t₀‖ = 1 :=
  ⟨fun ⟨hm, hu⟩ ↦ ⟨hm, hu t₀⟩,
    fun ⟨hm, hu⟩ ↦ ⟨hm, fun t ↦ (hm.norm_curveVelocity_eq t t₀).trans hu⟩⟩

/-- Magnetic curves for the zero magnetic field on `s` are precisely the geodesics on `s`. -/
theorem isMagneticCurveOn_zero_iff_isGeodesicCurveOn :
    IsMagneticCurveOn I (0 : SmoothTwoForm I M) γ s ↔ IsGeodesicCurveOn I γ s :=
  ⟨fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn,
    fun r hr ↦ by simpa [lorentzForce_zero] using h.accelerationWithin_eq_lorentzForce r hr⟩,
    fun h ↦ ⟨h.uniqueDiffOn, h.contMDiffOn,
      fun r hr ↦ by simpa [lorentzForce_zero] using h.accelerationWithin_eq_zero r hr⟩⟩

/-- All-time magnetic curves for the zero magnetic field are precisely the all-time geodesics. -/
theorem isMagneticCurve_zero_iff_isGeodesicCurve :
    IsMagneticCurve I (0 : SmoothTwoForm I M) γ ↔ IsGeodesicCurve I γ :=
  (isMagneticCurveOn_univ.symm.trans isMagneticCurveOn_zero_iff_isGeodesicCurveOn).trans
    isGeodesicCurveOn_univ

variable (I F γ) in
/-- A **magnetic vector field along `γ` on `s`**: a section `W` solving `D_t W = Φ(W)` on `s`. -/
def IsMagneticVectorFieldAlongOn (W : ∀ t : ℝ, TangentSpace I (γ t)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, alongCurveWithin (leviCivitaConnection I M) γ W s t = lorentzForce I F (γ t) (W t)

@[simp, grind =] theorem isMagneticVectorFieldAlongOn_iff (W : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsMagneticVectorFieldAlongOn I F γ W s ↔ ∀ t ∈ s,
      alongCurveWithin (leviCivitaConnection I M) γ W s t = lorentzForce I F (γ t) (W t) := Iff.rfl

variable (I F γ) in
/-- An **all-time magnetic vector field along `γ`**: the `s = Set.univ` case of
`IsMagneticVectorFieldAlongOn`. -/
def IsMagneticVectorFieldAlong (W : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsMagneticVectorFieldAlongOn I F γ W univ

@[simp, grind =] theorem isMagneticVectorFieldAlong_iff (W : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsMagneticVectorFieldAlong I F γ W ↔
      ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ W t = lorentzForce I F (γ t) (W t) := by
  simp [IsMagneticVectorFieldAlong]

/-- The velocity field of an all-time magnetic curve is an all-time magnetic vector field. -/
theorem IsMagneticCurve.isMagneticVectorFieldAlong_curveVelocity (h : IsMagneticCurve I F γ) :
    IsMagneticVectorFieldAlong I F γ (curveVelocity I γ) :=
  (isMagneticVectorFieldAlong_iff _).mpr fun t ↦ by
    rw [← acceleration_def]; exact (isMagneticCurve_iff.mp h).2 t

end MagneticCurve

/-! ### 3. Oriented three-dimensional Riemannian manifolds and Killing magnetic forms -/

section MusicalFlat
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **musical flat one-form** `V^♭` of a vector field `V`: `V^♭_x(u) = ⟪V x, u 0⟫`. -/
def musicalFlat (V : (x : M) → TangentSpace I x) : RoughForm I M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
    (innerSL ℝ (V x))

theorem musicalFlat_def (V : (x : M) → TangentSpace I x) (x : M) :
    musicalFlat I V x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ
      (0 : Fin 1) (innerSL ℝ (V x)) := by rfl

@[simp, grind =] theorem musicalFlat_apply (V : (x : M) → TangentSpace I x) (x : M)
    (u : Fin 1 → TangentSpace I x) : musicalFlat I V x u = ⟪V x, u 0⟫ := by rfl

end MusicalFlat

section OrientedThreeManifold
variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The fibrewise **Riemannian cross product** on an oriented 3D Riemannian manifold, uniquely
determined by `⟪u × v, w⟫ = dv_g(u, v, w)`. -/
def riemannianCross (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  Riemannian.Tensor.rieszDual (I := I) x
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
      (0 : Fin 1)).symm (((riemannianVolumeForm o x).curryLeft u).curryLeft v))

theorem riemannianCross_def (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v : TangentSpace I x) :
    riemannianCross I o x u v = Riemannian.Tensor.rieszDual (I := I) x
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
        (0 : Fin 1)).symm (((riemannianVolumeForm o x).curryLeft u).curryLeft v)) := by rfl

/-- The defining triple-product identity `⟪u × v, w⟫ = dv_g(u, v, w)`. -/
@[simp, grind =] theorem inner_riemannianCross (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v w : TangentSpace I x) :
    ⟪riemannianCross I o x u v, w⟫ = riemannianVolumeForm o x ![u, v, w] := by
  rw [riemannianCross_def, Riemannian.Tensor.inner_rieszDual]
  change (((riemannianVolumeForm o x).curryLeft u).curryLeft v) (fun _ ↦ w) = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]; congr 1; ext i; fin_cases i <;> rfl

/-- The Riemannian cross product is anticommutative: `u × v = -(v × u)`. -/
theorem riemannianCross_skew (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v : TangentSpace I x) : riemannianCross I o x u v = -riemannianCross I o x v u := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_riemannianCross, inner_neg_left, inner_riemannianCross]
  have hs : riemannianVolumeForm o x (![v, u, w] ∘ Equiv.swap (0 : Fin 3) 1) =
      -riemannianVolumeForm o x ![v, u, w] :=
    (riemannianVolumeForm o x).map_swap _ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  rw [← hs]; congr 1; ext i; fin_cases i <;> rfl

@[simp] theorem riemannianCross_self (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u : TangentSpace I x) : riemannianCross I o x u u = 0 :=
  ext_inner_right ℝ fun w ↦ by
    rw [inner_riemannianCross, inner_zero_left]
    exact (riemannianVolumeForm o x).map_eq_zero_of_eq _ (by simp) (show (0 : Fin 3) ≠ 1 by decide)

/-- The 3D Riemannian cross product is orthogonal to its first argument. -/
theorem inner_riemannianCross_left (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v : TangentSpace I x) : ⟪riemannianCross I o x u v, u⟫ = 0 := by
  rw [inner_riemannianCross]
  exact (riemannianVolumeForm o x).map_eq_zero_of_eq _ (by simp) (show (0 : Fin 3) ≠ 2 by decide)

/-- The 3D Riemannian cross product is orthogonal to its second argument. -/
theorem inner_riemannianCross_right (o : Manifold.Orientation I M (Fin 3)) (x : M)
    (u v : TangentSpace I x) : ⟪riemannianCross I o x u v, v⟫ = 0 := by
  rw [inner_riemannianCross]
  exact (riemannianVolumeForm o x).map_eq_zero_of_eq _ (by simp) (show (1 : Fin 3) ≠ 2 by decide)

variable (I) in
/-- The **Killing magnetic two-form** `F_V = ι_V dv_g` on an oriented 3D Riemannian manifold. -/
def killingMagneticForm (o : Manifold.Orientation I M (Fin 3))
    (V : (x : M) → TangentSpace I x) : RoughForm I M ℝ 2 :=
  bundleInterior V (riemannianVolumeForm o)

theorem killingMagneticForm_def (o : Manifold.Orientation I M (Fin 3))
    (V : (x : M) → TangentSpace I x) :
    killingMagneticForm I o V = bundleInterior V (riemannianVolumeForm o) := by rfl

@[simp, grind =] theorem killingMagneticForm_apply (o : Manifold.Orientation I M (Fin 3))
    (V : (x : M) → TangentSpace I x) (x : M) (v : Fin 2 → TangentSpace I x) :
    killingMagneticForm I o V x v = riemannianVolumeForm o x (Matrix.vecCons (V x) v) := by
  rw [killingMagneticForm_def, bundleInterior_apply]

/-- If a smooth two-form `F` agrees pointwise with `F_V = ι_V dv_g` at `x`, then its Lorentz force
is given by the Riemannian cross product `Φ_x u = V(x) × u`. -/
theorem lorentzForce_eq_riemannianCross_of_eval₂ [IsManifold I ∞ M]
    (o : Manifold.Orientation I M (Fin 3)) (V : (x : M) → TangentSpace I x)
    (F : SmoothTwoForm I M) (x : M) (u : TangentSpace I x)
    (hF : ∀ w : TangentSpace I x,
      SmoothBundleForm.eval₂ F x u w = killingMagneticForm I o V x ![u, w]) :
    lorentzForce I F x u = riemannianCross I o x (V x) u :=
  ext_inner_right ℝ fun w ↦ by
    rw [inner_lorentzForce, hF w, killingMagneticForm_apply, inner_riemannianCross]

private theorem musicalFlat_eq_alternatingFormEquiv (V : (x : M) → TangentSpace I x) (x : M) :
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    musicalFlat I V x =
      alternatingFormEquiv (TangentSpace I x) 1 (exteriorPower.ιMulti ℝ 1 ![V x]) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  ext v; rw [musicalFlat_apply, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique,
    Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero]

/-- On any oriented three-dimensional Riemannian manifold, `⋆(V^♭) = F_V = ι_V dv_g`. -/
theorem hodgeStar_musicalFlat_eq_killingMagneticForm (o : Manifold.Orientation I M (Fin 3))
    (V : (x : M) → TangentSpace I x) (x : M) :
    RoughForm.hodgeStar o (by norm_num : 1 + 2 = 3) (musicalFlat I V) x =
      killingMagneticForm I o V x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := o.fact_finrank_tangentSpace x
  ext w; rw [RoughForm.hodgeStar_apply, musicalFlat_eq_alternatingFormEquiv V x,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, killingMagneticForm_apply,
    riemannianVolumeForm_apply, Fin.append_left_eq_cons]
  simp only [Function.comp_def, Fin.cast_eq_self, Matrix.cons_val_zero]; rfl

/-- **Universal wedge-volume identity in dimension 3**: for every vector field `V` at every point
`x` of an oriented three-dimensional Riemannian manifold, `(F_V ∧ V^♭)(v) = ‖V x‖² dv_g(v)`. -/
theorem wedge_killingMagneticForm_musicalFlat (o : Manifold.Orientation I M (Fin 3))
    (V : (x : M) → TangentSpace I x) (x : M) (v : Fin 3 → TangentSpace I x) :
    (killingMagneticForm I o V x).wedge (musicalFlat I V x) v =
      ‖V x‖ ^ 2 * riemannianVolumeForm o x v := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [ContinuousAlternatingMap.wedge_comm, ← hodgeStar_musicalFlat_eq_killingMagneticForm o V x,
    RoughForm.wedge_hodgeStar_apply o (by norm_num : 1 + 2 = 3),
    show alternatingFormInner (TangentSpace I x) 1 (musicalFlat I V x) (musicalFlat I V x) =
      ‖V x‖ ^ 2 from by
      rw [musicalFlat_eq_alternatingFormEquiv V x, alternatingFormInner_alternatingFormEquiv,
        exteriorPower.inner_ιMulti_ιMulti, Matrix.det_unique, Matrix.of_apply,
        Fin.default_eq_zero, Matrix.cons_val_zero, real_inner_self_eq_norm_sq],
    show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul]; congr 2

/-- **Unit-norm specialization**: whenever `‖V x‖ = 1`, `(F_V ∧ V^♭)(v) = dv_g(v)`. -/
theorem wedge_killingMagneticForm_musicalFlat_of_norm_eq_one
    (o : Manifold.Orientation I M (Fin 3)) (V : (x : M) → TangentSpace I x) (x : M)
    (hV : ‖V x‖ = 1) (v : Fin 3 → TangentSpace I x) :
    (killingMagneticForm I o V x).wedge (musicalFlat I V x) v = riemannianVolumeForm o x v := by
  rw [wedge_killingMagneticForm_musicalFlat, hV, one_pow, one_mul]

private theorem eq_zero_of_inner_eq_zero_of_volumeForm_eq_zero
    (o : Manifold.Orientation I M (Fin 3)) (x : M) {v u : TangentSpace I x}
    (hv : ‖v‖ = 1) (hvu : ⟪v, u⟫ = 0) (hvol : ∀ w, riemannianVolumeForm o x ![u, v, w] = 0) :
    u = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  by_contra hu_ne
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let f : Fin 3 → TangentSpace I x := ![v, ‖u‖⁻¹ • u, 0]
  have horth : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict f) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [f, hv]
    · simp [f, real_inner_smul_right, hvu]
    · simp [f, real_inner_smul_left, real_inner_comm v u, hvu]
    · simp only [Set.domRestrict_apply, f, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using o.finrank_tangentSpace_eq x)
  have hb0 : b 0 = v := hb 0 (by simp)
  have hu_smul : u = ‖u‖ • b 1 := by
    rw [hb 1 (by simp)]; dsimp [f]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hval0 : riemannianVolumeForm o x (Matrix.vecCons (‖u‖ • b 1) ![v, b 2]) = 0 := by
    have h := hvol (b 2); rwa [hu_smul] at h
  have hswap : riemannianVolumeForm o x ![b 1, v, b 2] = -riemannianVolumeForm o x b := by
    have hs : riemannianVolumeForm o x (![v, b 1, b 2] ∘ Equiv.swap (0 : Fin 3) 1) =
        -riemannianVolumeForm o x ![v, b 1, b 2] :=
      (riemannianVolumeForm o x).map_swap _ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
    rwa [show (![v, b 1, b 2] ∘ Equiv.swap (0 : Fin 3) 1) = ![b 1, v, b 2] from by
          ext i; fin_cases i <;> rfl,
      show (![v, b 1, b 2] : Fin 3 → TangentSpace I x) = b from by
          ext i; fin_cases i <;> simp [hb0]] at hs
  have hsmul : riemannianVolumeForm o x (Matrix.vecCons (‖u‖ • b 1) ![v, b 2]) =
      ‖u‖ • riemannianVolumeForm o x ![b 1, v, b 2] :=
    (riemannianVolumeForm o x).toAlternatingMap.map_vecCons_smul ![v, b 2] ‖u‖ (b 1)
  rw [hsmul, hswap, smul_eq_mul, mul_neg, ← neg_mul] at hval0
  have habs := abs_riemannianVolumeForm_apply_orthonormal o x b
  exact mul_ne_zero (neg_ne_zero.mpr hpos.ne')
    (fun hv0 ↦ by rw [hv0, abs_zero] at habs; norm_num at habs) hval0

/-- **Sharp characterization of `F_V` at unit-norm points**: when `‖V x‖ = 1`, an alternating
two-form `α` on `T_x M` equals `F_V(x)` if and only if `α ∧ V^♭ = dv_g` and `ι_V α = 0`. -/
theorem eq_killingMagneticForm_iff_wedge_and_curryLeft_eq_zero
    (o : Manifold.Orientation I M (Fin 3)) (V : (x : M) → TangentSpace I x) (x : M)
    (hV : ‖V x‖ = 1) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    α = killingMagneticForm I o V x ↔
      α.wedge (musicalFlat I V x) = riemannianVolumeForm o x ∧ α.curryLeft (V x) = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := o.fact_finrank_tangentSpace x
  have hrank : Module.finrank ℝ (TangentSpace I x) = 3 := by simpa using o.finrank_tangentSpace_eq x
  have hFV_wedge : (killingMagneticForm I o V x).wedge (musicalFlat I V x) =
      riemannianVolumeForm o x := by
    ext v; exact wedge_killingMagneticForm_musicalFlat_of_norm_eq_one o V x hV v
  have hFV_curry : (killingMagneticForm I o V x).curryLeft (V x) = 0 := by
    ext u; rw [ContinuousAlternatingMap.curryLeft_apply_apply, killingMagneticForm_apply]
    exact (riemannianVolumeForm o x).map_eq_zero_of_eq _ (by simp) (show (0 : Fin 3) ≠ 1 by decide)
  refine ⟨by rintro rfl; exact ⟨hFV_wedge, hFV_curry⟩, fun ⟨hwedge, hcurry⟩ ↦ ?_⟩
  set η : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := α - killingMagneticForm I o V x
  have hη_wedge : η.wedge (musicalFlat I V x) = 0 := by
    rw [show η = α + (-1 : ℝ) • killingMagneticForm I o V x by simp [η, sub_eq_add_neg],
      ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
      hwedge, hFV_wedge, neg_one_smul, add_neg_cancel]
  have hη_curry : η.curryLeft (V x) = 0 := by
    ext u
    have h1 := congrArg (fun g : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ g u) hcurry
    have h2 := congrArg (fun g : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ g u) hFV_curry
    change α (Matrix.vecCons (V x) u) - killingMagneticForm I o V x (Matrix.vecCons (V x) u) = 0
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply] at h1 h2
    rw [h1, h2]; exact sub_self 0
  let starη := (o.orientationAt x).formHodgeStar (by omega : 2 + 1 = _) η
  let u := Riemannian.Tensor.rieszDual (I := I) x
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
      (0 : Fin 1)).symm starη)
  have hstarη_eq : starη =
      alternatingFormEquiv (TangentSpace I x) 1 (exteriorPower.ιMulti ℝ 1 ![u]) := by
    ext v; rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply,
      Fin.default_eq_zero, Matrix.cons_val_zero,
      show ⟪u, v 0⟫ = starη (fun _ ↦ v 0) from Riemannian.Tensor.inner_rieszDual _ (v 0)]
    congr 1; ext i; fin_cases i; rfl
  have hη_eq_star : η = (o.orientationAt x).formHodgeStar (by omega) starη := by
    have hsq := (o.orientationAt x).formHodgeStar_formHodgeStar
      (k := 2) (l := 1) (by omega) (by omega) η
    rw [show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul] at hsq; exact hsq.symm
  have hinner_Vu : ⟪V x, u⟫ = 0 := by
    let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hrank)
    have h0 : (η.wedge (musicalFlat I V x)) b = 0 := by rw [hη_wedge]; rfl
    rw [ContinuousAlternatingMap.wedge_comm, hη_eq_star, Orientation.wedge_formHodgeStar_apply,
      show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul, musicalFlat_eq_alternatingFormEquiv V x,
      hstarη_eq, alternatingFormInner_alternatingFormEquiv, exteriorPower.inner_ιMulti_ιMulti,
      Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero] at h0
    have habs := abs_riemannianVolumeForm_apply_orthonormal o x b
    refine (mul_eq_zero.mp h0).resolve_right fun hv0 ↦ ?_
    have heq : (o.orientationAt x).volumeForm
        ((b ∘ Fin.cast (Nat.add_comm 1 2)) ∘ finCongr (by omega)) =
        riemannianVolumeForm o x b := by rw [riemannianVolumeForm_apply]; congr 1
    rw [heq] at hv0; rw [hv0, abs_zero] at habs; norm_num at habs
  have hu_zero : u = 0 := eq_zero_of_inner_eq_zero_of_volumeForm_eq_zero o x hV hinner_Vu fun w ↦ by
    have hval0 : η ![V x, w] = 0 := by
      simpa [ContinuousAlternatingMap.curryLeft_apply_apply] using
        congrArg (fun g : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ g ![w]) hη_curry
    rw [← hval0, hη_eq_star, hstarη_eq,
      Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, riemannianVolumeForm_apply]
    congr 1; ext i; fin_cases i <;> rfl
  exact sub_eq_zero.mp (hη_eq_star.trans (by
    rw [show starη = 0 from by
      rw [hstarη_eq, hu_zero]; ext v; rw [alternatingFormEquiv_ιMulti_apply, Matrix.det_unique,
        Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero, inner_zero_left]; rfl,
      map_zero]))

end OrientedThreeManifold

/-! ### 4. Concrete Euclidean `E³` witnesses and sharpness counterexamples -/

section EuclideanWitnesses

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

private def e3 (i : Fin 3) : E3 := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i

private theorem norm_tangentSpace_E3 (x : E3) (u : TangentSpace I3 x) :
    ‖u‖ = ‖NormedSpace.fromTangentSpace x u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl

private def constVerticalBilin : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ u 0 * v 1 - u 1 * v 0
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }

private def constVerticalMagneticForm : SmoothTwoForm I3 E3 :=
  SmoothTwoForm.const constVerticalBilin

private theorem lorentzForce_constVerticalMagneticForm (x : E3) (u : TangentSpace I3 x) :
    lorentzForce I3 constVerticalMagneticForm x u = (NormedSpace.fromTangentSpace x).symm
      ((-(NormedSpace.fromTangentSpace x u) 1) • e3 0 +
        ((NormedSpace.fromTangentSpace x u) 0) • e3 1) := by
  refine (lorentzForce_unique constVerticalMagneticForm x fun v ↦ ?_).symm
  change _ = SmoothBundleForm.eval₂ (SmoothTwoForm.const constVerticalBilin) x u v
  rw [SmoothTwoForm.const_apply constVerticalBilin (fun w ↦ by
    change w 0 * w 1 - w 1 * w 0 = 0; ring) x u v]
  let u' := NormedSpace.fromTangentSpace x u; let v' := NormedSpace.fromTangentSpace x v
  change inner ℝ ((-u' 1) • e3 0 + (u' 0) • e3 1) v' = u' 0 * v' 1 - u' 1 * v' 0
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp [e3, EuclideanSpace.inner_single_left]; ring

private theorem alongCurve_leviCivita_E3 (γ : ℝ → E3) (W : ∀ t : ℝ, TangentSpace I3 (γ t))
    (t : ℝ) : alongCurve (leviCivitaConnection I3 E3) γ W t =
      (NormedSpace.fromTangentSpace (γ t)).symm
        (deriv (fun r : ℝ ↦ NormedSpace.fromTangentSpace (γ r) (W r)) t) := by
  rw [← alongCurveWithin_univ, alongCurveWithin_apply, alongCurveInChartWithin_apply]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    derivWithin_univ, christoffelMap_leviCivita_model_space, zero_apply, add_zero]
  have hsymm (v : E3) : (trivializationAt E3 (TangentSpace I3) (γ t)).symmL ℝ (γ t) v =
      (NormedSpace.fromTangentSpace (γ t)).symm v := by rw [TangentBundle.symmL_model_space]; rfl
  rw [hsymm]; congr 2; funext r
  rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl

private theorem acceleration_leviCivita_E3 (γ : ℝ → E3) (t : ℝ) :
    acceleration (leviCivitaConnection I3 E3) γ t =
      (NormedSpace.fromTangentSpace (γ t)).symm (deriv (deriv γ) t) := by
  rw [acceleration_def, alongCurve_leviCivita_E3]; congr 2; funext r; exact curveVelocity_eq_deriv

/-- Positive witness for `IsMagneticField`: `dx₀ ∧ dx₁` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isMagneticField_euclideanThree :
    ∃ F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsMagneticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F :=
  ⟨constVerticalMagneticForm, SmoothTwoForm.isClosed_const constVerticalBilin⟩

/-- Negative witness for `IsMagneticField`: `x₂ (dx₀ ∧ dx₁)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_not_isMagneticField_euclideanThree :
    ∃ F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ¬ IsMagneticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F := by
  let p₂ : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let φ : RoughForm I3 E3 ℝ 2 := fun x ↦ p₂ x • constVerticalMagneticForm.val x
  refine ⟨⟨φ, (constVerticalMagneticForm.isSmoothForm.fun_smul
    (contMDiff_iff_contDiff.mpr p₂.contDiff)).mem_smoothBundleForms⟩, fun hclosed ↦ ?_⟩
  rw [isMagneticField_iff] at hclosed
  have hval : mextDeriv φ (0 : E3) ![e3 0, e3 1, e3 2] = 0 := by rw [hclosed]; rfl
  rw [mextDeriv_eq_extDeriv] at hval
  let α₀ : E3 [⋀^Fin 2]→L[ℝ] ℝ :=
    (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ E3 ℝ constVerticalBilin
  have hval' : extDeriv (fun x : E3 ↦ p₂ x • α₀) 0 ![e3 0, e3 1, e3 2] = 0 := by
    change extDeriv (fun x : E3 ↦ (φ x : E3 [⋀^Fin 2]→L[ℝ] ℝ)) 0 ![e3 0, e3 1, e3 2] = 0 at hval
    rwa [show (fun x : E3 ↦ (φ x : E3 [⋀^Fin 2]→L[ℝ] ℝ)) = fun x ↦ p₂ x • α₀ from by
      funext x; ext v; change p₂ x * (constVerticalMagneticForm.val x) v = p₂ x * α₀ v
      rw [constVerticalMagneticForm, SmoothTwoForm.const_eq, SmoothForm.const_apply]; rfl] at hval
  have hterm (i : Fin 3) : fderiv ℝ (fun x : E3 ↦ (p₂ x • α₀) (i.removeNth ![e3 0, e3 1, e3 2]))
      0 (![e3 0, e3 1, e3 2] i) =
      α₀ (i.removeNth ![e3 0, e3 1, e3 2]) * p₂ (![e3 0, e3 1, e3 2] i) := by
    rw [show (fun x : E3 ↦ (p₂ x • α₀) (i.removeNth ![e3 0, e3 1, e3 2])) =
      fun x : E3 ↦ α₀ (i.removeNth ![e3 0, e3 1, e3 2]) * p₂ x from by funext x; simp [mul_comm],
      ((p₂.hasFDerivAt (x := (0 : E3))).const_mul _).fderiv, smul_apply, smul_eq_mul]
  have h1 : extDeriv (fun x : E3 ↦ p₂ x • α₀) 0 ![e3 0, e3 1, e3 2] = 1 := by
    rw [extDeriv_apply (p₂.differentiableAt.smul_const α₀), Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, Fin.val_two,
      hterm]
    rw [show p₂ (![e3 0, e3 1, e3 2] 0) = 0 from by simp [p₂, e3],
      show p₂ (![e3 0, e3 1, e3 2] 1) = 0 from by simp [p₂, e3],
      show p₂ (![e3 0, e3 1, e3 2] 2) = 1 from by simp [p₂, e3],
      show Fin.removeNth (2 : Fin 3) ![e3 0, e3 1, e3 2] = ![e3 0, e3 1] from by
        ext i; fin_cases i <;> rfl,
      show α₀ ![e3 0, e3 1] = 1 from by
        simp only [α₀, smul_apply,
          ContinuousAlternatingMap.alternatizeBilinCLM_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change (2⁻¹ : ℝ) * ((e3 0 0 * e3 1 1 - e3 0 1 * e3 1 0) -
          (e3 1 0 * e3 0 1 - e3 1 1 * e3 0 0)) = 1
        simp [e3]; norm_num]; norm_num
  linarith

private def larmorCircle (t : ℝ) : E3 := Real.cos t • e3 0 + Real.sin t • e3 1

private theorem isNormalMagneticCurve_larmorCircle :
    IsNormalMagneticCurve I3 constVerticalMagneticForm larmorCircle := by
  have hderiv : deriv larmorCircle = fun r : ℝ ↦ (-Real.sin r) • e3 0 + Real.cos r • e3 1 :=
    funext fun r ↦ (((Real.hasDerivAt_cos r).smul_const (e3 0)).add
      ((Real.hasDerivAt_sin r).smul_const (e3 1))).deriv
  have hderiv2 (t : ℝ) :
      deriv (deriv larmorCircle) t = (-Real.cos t) • e3 0 + (-Real.sin t) • e3 1 := by
    rw [hderiv]; exact ((((Real.hasDerivAt_sin t).neg).smul_const (e3 0)).add
      ((Real.hasDerivAt_cos t).smul_const (e3 1))).deriv
  have hvel (t : ℝ) : NormedSpace.fromTangentSpace (larmorCircle t)
      (curveVelocity I3 larmorCircle t) = (-Real.sin t) • e3 0 + Real.cos t • e3 1 := by
    change curveVelocity I3 larmorCircle t = _; rw [curveVelocity_eq_deriv, hderiv]
  refine ⟨isMagneticCurve_iff.mpr ⟨contMDiff_iff_contDiff.mpr
      ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)),
      fun t ↦ by rw [acceleration_leviCivita_E3, hderiv2 t,
        lorentzForce_constVerticalMagneticForm, hvel t]; congr 1; simp [e3]⟩, fun t ↦ ?_⟩
  rw [norm_tangentSpace_E3, hvel t]
  exact (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, e3, Real.sin_sq_add_cos_sq])
    ).resolve_right (by linarith [norm_nonneg ((-Real.sin t) • e3 0 + Real.cos t • e3 1)])

/-- Positive witness for `IsMagneticCurve`: the Larmor circle in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_isMagneticCurve_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsMagneticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F ∧
        IsMagneticCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ :=
  ⟨constVerticalMagneticForm, larmorCircle, SmoothTwoForm.isClosed_const constVerticalBilin,
    isNormalMagneticCurve_larmorCircle.1⟩

/-- Negative witness for `IsMagneticCurve`: `t ↦ t • e₀` fails the Lorentz equation. -/
theorem exists_not_isMagneticCurve_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsMagneticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F ∧
        ¬ IsMagneticCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ := by
  refine ⟨constVerticalMagneticForm, fun t : ℝ ↦ t • e3 0,
    SmoothTwoForm.isClosed_const constVerticalBilin, fun hmag ↦ ?_⟩
  have heq := (isMagneticCurve_iff.mp hmag).2 0
  have hderiv : deriv (fun t : ℝ ↦ t • e3 0) = fun _ : ℝ ↦ e3 0 :=
    funext fun t ↦ by simpa using ((hasDerivAt_id t).smul_const (e3 0)).deriv
  rw [acceleration_leviCivita_E3, hderiv, deriv_const', lorentzForce_constVerticalMagneticForm,
    show NormedSpace.fromTangentSpace ((0 : ℝ) • e3 0)
        (curveVelocity I3 (fun t : ℝ ↦ t • e3 0) 0) = e3 0 from by
      change curveVelocity I3 (fun t : ℝ ↦ t • e3 0) 0 = _; rw [curveVelocity_eq_deriv, hderiv]]
    at heq
  have h1 := congrArg (fun v : TangentSpace I3 ((0 : ℝ) • e3 0) ↦
    (NormedSpace.fromTangentSpace ((0 : ℝ) • e3 0) v) 1) heq
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1; simp [e3] at h1

/-- Positive witness for `IsNormalMagneticCurve`: the unit Larmor circle in `E³`. -/
theorem exists_isNormalMagneticCurve_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsMagneticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F ∧
        IsNormalMagneticCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ :=
  ⟨constVerticalMagneticForm, larmorCircle, SmoothTwoForm.isClosed_const constVerticalBilin,
    isNormalMagneticCurve_larmorCircle⟩

/-- Negative witness for `IsNormalMagneticCurve`: the constant curve `0` has speed `0 ≠ 1`. -/
theorem exists_not_isNormalMagneticCurve_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsMagneticCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ ∧
        ¬ IsNormalMagneticCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ := by
  refine ⟨constVerticalMagneticForm, fun _ : ℝ ↦ (0 : E3), isMagneticCurve_const 0, fun h ↦ ?_⟩
  have h0 := h.2 0; rw [curveVelocity_const, norm_zero] at h0; norm_num at h0

/-- Positive witness for `IsMagneticVectorFieldAlong`: the velocity field of the Larmor circle. -/
theorem exists_isMagneticVectorFieldAlong_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (W : ∀ t : ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ t)),
      IsMagneticVectorFieldAlong 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ W :=
  ⟨constVerticalMagneticForm, larmorCircle, curveVelocity I3 larmorCircle,
    isNormalMagneticCurve_larmorCircle.1.isMagneticVectorFieldAlong_curveVelocity⟩

/-- Negative witness for `IsMagneticVectorFieldAlong`: `W ≡ e₀` along the constant curve `0`. -/
theorem exists_not_isMagneticVectorFieldAlong_euclideanThree :
    ∃ (F : SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (W : ∀ t : ℝ, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ t)),
      ¬ IsMagneticVectorFieldAlong 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F γ W := by
  let W : ∀ t : ℝ, TangentSpace I3 ((fun _ : ℝ ↦ (0 : E3)) t) :=
    fun _ ↦ (NormedSpace.fromTangentSpace (0 : E3)).symm (e3 0)
  refine ⟨constVerticalMagneticForm, fun _ : ℝ ↦ (0 : E3), W, fun hmag ↦ ?_⟩
  have heq := (isMagneticVectorFieldAlong_iff W).mp hmag 0
  rw [alongCurve_leviCivita_E3, lorentzForce_constVerticalMagneticForm,
    show (fun r : ℝ ↦ NormedSpace.fromTangentSpace ((fun _ : ℝ ↦ (0 : E3)) r) (W r)) =
      fun _ : ℝ ↦ e3 0 from by funext r; simp [W], deriv_const'] at heq
  have h1 := congrArg (fun v : TangentSpace I3 (0 : E3) ↦
    (NormedSpace.fromTangentSpace (0 : E3) v) 1) heq
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1; simp [W, e3] at h1

private theorem isKillingField_const_E3 (v : E3) :
    IsKillingField I3 (fun x : E3 ↦ (NormedSpace.fromTangentSpace x).symm v) := by
  let X : (x : E3) → TangentSpace I3 x := fun x ↦ (NormedSpace.fromTangentSpace x).symm v
  change IsKillingField I3 X
  rw [(isMetricCompatible_leviCivitaConnection (I := I3) (M := E3)).isKillingField_iff
    (isLeviCivitaConnection_leviCivitaConnection (I := I3) (M := E3)).torsion]
  refine ⟨(contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : E3 ↦ v)).mpr contDiff_const,
    fun x u w ↦ by
      have h0 (z : TangentSpace I3 x) : leviCivitaConnection I3 E3 X x z = 0 := by
        change leviCivitaConnection I3 E3 (fun _ : E3 ↦ v) x z = 0
        simp [leviCivitaConnection_const_model_space]
      rw [h0 u, h0 w, inner_zero_left, inner_zero_right, neg_zero]⟩

/-- **Sharpness counterexample for the unit-norm hypothesis**: for any orientation `o` on
`EuclideanSpace ℝ (Fin 3)`, `F_V ∧ V^♭ = dv_g` fails for `V ≡ 2 • e₀` (`4 ≠ 1`). -/
theorem not_forall_wedge_killingMagneticForm_musicalFlat_eq_volumeForm
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Fin 3)) :
    ¬ ∀ V : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
      IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) V → ∀ x : EuclideanSpace ℝ (Fin 3),
        (killingMagneticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) o V x).wedge
          (musicalFlat 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) V x) = riemannianVolumeForm o x := by
  intro hall
  let V : (x : E3) → TangentSpace I3 x :=
    fun x ↦ (NormedSpace.fromTangentSpace x).symm ((2 : ℝ) • e3 0)
  let _ : FiniteDimensional ℝ (TangentSpace I3 (0 : E3)) :=
    VectorBundle.finiteDimensional ℝ E3 (TangentSpace I3) (0 : E3)
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I3 (0 : E3)) :=
    (stdOrthonormalBasis ℝ (TangentSpace I3 (0 : E3))).reindex
      (finCongr (by simp [o.finrank_tangentSpace_eq 0]))
  have hval := congrArg (fun η : TangentSpace I3 (0 : E3) [⋀^Fin 3]→L[ℝ] ℝ ↦ η b)
    (hall V (isKillingField_const_E3 ((2 : ℝ) • e3 0)) 0)
  rw [wedge_killingMagneticForm_musicalFlat,
    show ‖V (0 : E3)‖ = 2 from by
      rw [norm_tangentSpace_E3]; simp only [V, ContinuousLinearEquiv.apply_symm_apply]
      rw [norm_smul, Real.norm_ofNat, norm_e3 0, mul_one]] at hval
  have habs := abs_riemannianVolumeForm_apply_orthonormal o 0 b
  have hvol_ne : riemannianVolumeForm o (0 : E3) b ≠ 0 := fun hv0 ↦ by
    rw [hv0, abs_zero] at habs; norm_num at habs
  exact mul_ne_zero (by norm_num : (2 : ℝ) ^ 2 - 1 ≠ 0) hvol_ne (by linarith)

/-- **Sharpness counterexample for the kernel condition `ι_V α = 0`**: for any orientation `o` on
`EuclideanSpace ℝ (Fin 3)` and `V ≡ e₀`, `α ∧ V^♭ = dv_g` alone does not force `α = F_V`. -/
theorem not_forall_eq_killingMagneticForm_of_wedge_eq_volumeForm
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Fin 3)) :
    ¬ ∀ (V : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
        (x : EuclideanSpace ℝ (Fin 3))
        (α : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x [⋀^Fin 2]→L[ℝ] ℝ),
      ‖V x‖ = 1 →
        α.wedge (musicalFlat 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) V x) = riemannianVolumeForm o x →
        α = killingMagneticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) o V x := by
  intro hall
  let v₀ : TangentSpace I3 (0 : E3) := (NormedSpace.fromTangentSpace (0 : E3)).symm (e3 0)
  let v₁ : TangentSpace I3 (0 : E3) := (NormedSpace.fromTangentSpace (0 : E3)).symm (e3 1)
  let V : (x : E3) → TangentSpace I3 x := fun x ↦ (NormedSpace.fromTangentSpace x).symm (e3 0)
  let α₀ := musicalFlat I3 V 0
  let α₁ := musicalFlat I3 (fun x : E3 ↦ (NormedSpace.fromTangentSpace x).symm (e3 1)) 0
  let α := killingMagneticForm I3 o V 0 + α₀.wedge α₁
  have hVnorm : ‖V (0 : E3)‖ = 1 := by rw [norm_tangentSpace_E3]; simpa [V] using norm_e3 0
  have hwedge : α.wedge (musicalFlat I3 V 0) = riemannianVolumeForm o 0 := by
    change (killingMagneticForm I3 o V 0 + α₀.wedge α₁).wedge α₀ = _
    have hself : α₀.wedge α₀ = 0 := by
      ext u; rw [show u = ![u 0, u 1] from by ext i; fin_cases i <;> rfl,
        ContinuousAlternatingMap.wedge_apply_one_one]; change _ = 0; ring
    have hwedge_extra : (α₀.wedge α₁).wedge α₀ = 0 := by
      ext v; rw [ContinuousAlternatingMap.wedge_assoc,
        show α₁.wedge α₀ = (-1 : ℝ) • (α₀.wedge α₁) from by
          ext u; rw [ContinuousAlternatingMap.wedge_comm]; simp,
        ContinuousAlternatingMap.wedge_smul_right, smul_apply,
        (ContinuousAlternatingMap.wedge_assoc α₀ α₀ α₁ v).symm, hself]
      simp [ContinuousAlternatingMap.wedge_def]
    rw [ContinuousAlternatingMap.wedge_add_left, hwedge_extra, add_zero]
    ext v; exact wedge_killingMagneticForm_musicalFlat_of_norm_eq_one o V 0 hVnorm v
  have hval := congrArg
    (fun η : TangentSpace I3 (0 : E3) [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![v₀, v₁]) (hall V 0 α hVnorm hwedge)
  have hFV0 : killingMagneticForm I3 o V 0 ![v₀, v₁] = 0 := by
    rw [killingMagneticForm_apply]
    exact (riemannianVolumeForm o 0).map_eq_zero_of_eq _ (by rfl) (show (0 : Fin 3) ≠ 1 by decide)
  have hextra1 : (α₀.wedge α₁) ![v₀, v₁] = 1 := by
    rw [ContinuousAlternatingMap.wedge_apply_one_one]
    simp only [α₀, α₁, musicalFlat_apply, Matrix.cons_val_zero]
    change inner ℝ (e3 0) (e3 0) * inner ℝ (e3 1) (e3 1) -
      inner ℝ (e3 0) (e3 1) * inner ℝ (e3 1) (e3 0) = 1
    simp [e3, EuclideanSpace.inner_single_left]
  simp only [α, add_apply, hFV0, hextra1, zero_add] at hval
  norm_num at hval
end EuclideanWitnesses
end TauCeti.Manifold

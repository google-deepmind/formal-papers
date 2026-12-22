module

public import PaperLib.Dynamics.Circle.PiecewiseAffineGroup
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import TauCeti.Geometry.Diffeomorphism.Group

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Smooth Circle Diffeomorphisms and Bump-Function Rounding of Piecewise-Linear Lifts

This module constructs smooth rigid rotations `Dynamics.circleRotDiffeo`, the subgroup
`Dynamics.orientationPreservingDiffSubgroup` of orientation-preserving $C^\infty$ circle
diffeomorphisms inside `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`, a general smooth-lift constructor
`Dynamics.diffeomorphOfSmoothLift` via the smooth inverse function theorem, symmetric bump-function
mollification `Dynamics.mollifyCircleLift`, and smooth rounding
`Dynamics.smoothPiecewiseLinearCircleDiffeomorph` of piecewise-linear circle homeomorphisms.

## Main declarations

- `Dynamics.circleRotDiffeo`, `Dynamics.circleRotDiffeo_def`, `Dynamics.circleRotDiffeo_apply`,
  `Dynamics.circleRotDiffeo_symm_apply`, `Dynamics.toHomeomorph_circleRotDiffeo`,
  `Dynamics.circleRotDiffeo_zero`, `Dynamics.circleRotDiffeo_add`, `Dynamics.circleRotDiffeo_neg`,
  `Dynamics.circleRotDiffeo_nsmul`, `Dynamics.circleRotDiffeo_zsmul`,
  `Dynamics.circleRotDiffeo_injective`: smooth rigid circle rotations and their group-homomorphism
  laws.
- `Dynamics.orientationPreservingDiffSubgroup`, `Dynamics.orientationPreservingDiffSubgroup_def`,
  `Dynamics.mem_orientationPreservingDiffSubgroup_iff`,
  `Dynamics.mem_orientationPreservingDiffSubgroup_iff_exists_lift`,
  `Dynamics.circleRotDiffeo_mem_orientationPreservingDiffSubgroup`,
  `Dynamics.negDiffeo`, `Dynamics.negDiffeo_notMem_orientationPreservingDiffSubgroup`: the subgroup
  $\mathrm{Diff}_+^\infty(\mathbb{S}^1)$, its $C^\infty$ degree-$+1$ lift characterization, and
  separation witnesses.
- `Dynamics.diffeomorphOfSmoothLift`, `Dynamics.diffeomorphOfSmoothLift_coe`,
  `Dynamics.diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup`: construction of
  orientation-preserving $C^\infty$ circle diffeomorphisms from $1$-equivariant strictly increasing
  $C^\infty$ real lifts.
- `Dynamics.mollifyCircleLift`, `Dynamics.mollifyCircleLift_def`,
  `Dynamics.mollifyCircleLift_apply`, `Dynamics.contDiff_mollifyCircleLift`,
  `Dynamics.mollifyCircleLift_add_one`, `Dynamics.mollifyCircleLift_eq_of_affine_on_Ioo`,
  `Dynamics.le_deriv_mollifyCircleLift`: symmetric bump mollification on $\mathbb{R}$ preserving
  $1$-equivariance, exact affine pieces, and uniform secant slope lower bounds.
- `Dynamics.deriv_mollify_plCircleLift_pos`,
  `Dynamics.smoothPiecewiseLinearCircleDiffeomorph`,
  `Dynamics.smoothPiecewiseLinearCircleDiffeomorph_def`,
  `Dynamics.smoothPiecewiseLinearCircleDiffeomorph_coe`,
  `Dynamics.smoothPiecewiseLinearCircleDiffeomorph_mem_orientationPreservingDiffSubgroup`,
  `Dynamics.smoothPiecewiseLinearCircleDiffeomorph_eq_on_subinterval`,
  `Dynamics.exists_smooth_circleDiffeo_notMem_paffPosCircleSubgroup`: smooth rounding of
  `Dynamics.piecewiseLinearCircleHomeomorph` agreeing with the PL map away from $\varepsilon$-nears
  of the nodes, together with a $C^\infty$ non-PL circle diffeomorphism witness.

## References

* Juliusz Banecki, Tomasz Szarek, *Distortion in the group of circle homeomorphisms*,
  arXiv:2104.11973 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Manifold Topology

namespace Dynamics

section SmoothRotationsAndGroup

/-- Smooth rigid circle rotation diffeomorphism $x \mapsto x + \alpha$ on `UnitAddCircle`. -/
noncomputable def circleRotDiffeo (α : UnitAddCircle) :
    TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ where
  toEquiv := Equiv.addRight α
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.add contMDiff_const

/-- Definitional equality for `Dynamics.circleRotDiffeo`. -/
lemma circleRotDiffeo_def (α : UnitAddCircle) :
    ⇑(circleRotDiffeo α) = fun x ↦ x + α := rfl

/-- Pointwise evaluation of `Dynamics.circleRotDiffeo`. -/
@[simp, grind =] lemma circleRotDiffeo_apply (α x : UnitAddCircle) :
    circleRotDiffeo α x = x + α := rfl

/-- Pointwise evaluation of the inverse of `Dynamics.circleRotDiffeo`. -/
@[simp, grind =] lemma circleRotDiffeo_symm_apply (α x : UnitAddCircle) :
    (circleRotDiffeo α).symm x = x + -α := rfl

/-- The underlying homeomorphism of `Dynamics.circleRotDiffeo α` is
`Dynamics.circleRotHomeo α`. -/
@[simp, grind =] lemma toHomeomorph_circleRotDiffeo (α : UnitAddCircle) :
    (circleRotDiffeo α).toHomeomorph = circleRotHomeo α := by
  ext x; rfl

/-- Zero rotation equals the identity diffeomorphism `1`. -/
@[simp] theorem circleRotDiffeo_zero : circleRotDiffeo 0 = 1 := by
  ext x; simp

/-- Composition law `circleRotDiffeo (α + β) = circleRotDiffeo α * circleRotDiffeo β`. -/
theorem circleRotDiffeo_add (α β : UnitAddCircle) :
    circleRotDiffeo (α + β) = circleRotDiffeo α * circleRotDiffeo β := by
  ext x; simp [add_comm α β, add_assoc]

/-- Negating the rotation angle inverts `circleRotDiffeo α`. -/
theorem circleRotDiffeo_neg (α : UnitAddCircle) :
    circleRotDiffeo (-α) = (circleRotDiffeo α)⁻¹ := by
  ext x; simp

/-- Natural-number scalar multiples of the rotation angle correspond to powers of
`circleRotDiffeo α`. -/
theorem circleRotDiffeo_nsmul (n : ℕ) (α : UnitAddCircle) :
    circleRotDiffeo (n • α) = circleRotDiffeo α ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [add_nsmul, one_nsmul, circleRotDiffeo_add, ih, pow_succ]

/-- Integer scalar multiples of the rotation angle correspond to integer powers of
`circleRotDiffeo α`. -/
theorem circleRotDiffeo_zsmul (k : ℤ) (α : UnitAddCircle) :
    circleRotDiffeo (k • α) = circleRotDiffeo α ^ k := by
  cases k with
  | ofNat n => simpa using circleRotDiffeo_nsmul n α
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, circleRotDiffeo_neg, zpow_neg]
    have hpow : circleRotDiffeo α ^ ((n : ℤ) + 1) = circleRotDiffeo α ^ (n + 1 : ℕ) := by
      norm_cast
    have hcast : ((n : ℤ) + 1) • α = (n + 1 : ℕ) • α := by
      norm_cast
    rw [hpow, hcast, circleRotDiffeo_nsmul]

/-- The smooth rotation embedding `α ↦ circleRotDiffeo α` is injective on `UnitAddCircle`. -/
theorem circleRotDiffeo_injective : Function.Injective circleRotDiffeo := by
  intro α β h
  have h0 := congr_arg (fun f : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ ↦ f 0) h
  simpa only [circleRotDiffeo_apply, zero_add] using h0

/-- The subgroup $\mathrm{Diff}_+^\infty(\mathbb{S}^1)$ of orientation-preserving $C^\infty$
diffeomorphisms of `UnitAddCircle`. -/
def orientationPreservingDiffSubgroup : Subgroup (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞) where
  carrier := {φ | HasDegPosOneLift φ.toHomeomorph}
  one_mem' := hasDegPosOneLift_refl
  mul_mem' hφ hψ := hasDegPosOneLift_trans hψ hφ
  inv_mem' hφ := hasDegPosOneLift_symm hφ

/-- Definitional equality for `Dynamics.orientationPreservingDiffSubgroup`. -/
lemma orientationPreservingDiffSubgroup_def :
    (orientationPreservingDiffSubgroup : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)) =
      {φ | HasDegPosOneLift φ.toHomeomorph} := rfl

/-- Membership characterization for `Dynamics.orientationPreservingDiffSubgroup`. -/
@[simp, grind =] lemma mem_orientationPreservingDiffSubgroup_iff
    {φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    φ ∈ orientationPreservingDiffSubgroup ↔ HasDegPosOneLift φ.toHomeomorph := Iff.rfl

private lemma surjective_of_continuous_strictMono_add_one {F : ℝ → ℝ} (hFc : Continuous F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : Surjective F := by
  have hdeg : circleLiftDegree F = 1 :=
    (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simpa using hper x).symm
  let φ₀ : UnitAddCircle → UnitAddCircle :=
    Function.Periodic.lift (f := fun x : ℝ ↦ (F x : UnitAddCircle)) fun x ↦ by
      dsimp; rw [hper, AddCircle.coe_add_period]
  have hL : IsCircleMapLift F φ₀ := ⟨hFc, fun _ ↦ rfl⟩
  exact hL.surjective_of_degree_eq_one hdeg

/-- A $C^\infty$ circle diffeomorphism $\varphi \in \mathrm{Diff}^\infty(\mathbb{S}^1)$ belongs to
$\mathrm{Diff}_+^\infty(\mathbb{S}^1)$ if and only if it lifts to a $C^\infty$ map
$F : \mathbb{R} \to \mathbb{R}$ satisfying $F(x + 1) = F(x) + 1$ and $F'(x) > 0$ everywhere. -/
theorem mem_orientationPreservingDiffSubgroup_iff_exists_lift
    {φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞} :
    φ ∈ orientationPreservingDiffSubgroup ↔
      ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x : ℝ, φ (x : UnitAddCircle) = (F x : UnitAddCircle)) ∧
        (∀ x : ℝ, F (x + 1) = F x + 1) ∧ ∀ x : ℝ, 0 < deriv F x := by
  rw [mem_orientationPreservingDiffSubgroup_iff]
  constructor
  · intro hφ
    have hne : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
    obtain ⟨F, hFs, hφF, hcases⟩ := Diffeomorph.exists_addCircle_lift φ hne
    rcases hcases with ⟨hper, hpos⟩ | ⟨hper, hneg⟩
    · exact ⟨F, hFs, hφF, hper, hpos⟩
    · exfalso
      obtain ⟨H, hHL, -, hHper⟩ := hφ
      have hFL : IsCircleMapLift F φ.toHomeomorph := ⟨hFs.continuous, fun x ↦ (hφF x).symm⟩
      have hdeg_eq : circleLiftDegree F = circleLiftDegree H :=
        hFL.circleLiftDegree_eq_of_isCircleMapLift hHL
      have hdeg_F : circleLiftDegree F = -1 :=
        (eq_circleLiftDegree_of_map_add_one (d := -1) fun x ↦ by
          simpa [sub_eq_add_neg] using hper x).symm
      have hdeg_H : circleLiftDegree H = 1 :=
        (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simpa using hHper x).symm
      omega
  · rintro ⟨F, hFs, hφF, hper, hpos⟩
    have hsm : StrictMono F := strictMono_of_deriv_pos hpos
    have hsurj : Surjective F := surjective_of_continuous_strictMono_add_one hFs.continuous hper
    let H : ℝ ≃ₜ ℝ := (hsm.orderIsoOfSurjective F hsurj).toHomeomorph
    refine ⟨H, ⟨H.continuous, fun x ↦ ?_⟩, hsm, hper⟩
    have hHx : H x = F x := rfl
    rw [hHx]
    exact (hφF x).symm

/-- Every smooth rigid rotation `circleRotDiffeo α` belongs to
`orientationPreservingDiffSubgroup`. -/
theorem circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle) :
    circleRotDiffeo α ∈ orientationPreservingDiffSubgroup := by
  rw [mem_orientationPreservingDiffSubgroup_iff, toHomeomorph_circleRotDiffeo]
  exact hasDegPosOneLift_circleRotHomeo α

/-- Reflection `x ↦ -x` on `UnitAddCircle` as a smooth diffeomorphism. -/
noncomputable def negDiffeo : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ where
  toEquiv := Equiv.neg UnitAddCircle
  contMDiff_toFun := contMDiff_neg 𝓘(ℝ) ∞
  contMDiff_invFun := contMDiff_neg 𝓘(ℝ) ∞

/-- Negative witness: reflection `negDiffeo` is not in `orientationPreservingDiffSubgroup`. -/
theorem negDiffeo_notMem_orientationPreservingDiffSubgroup :
    negDiffeo ∉ orientationPreservingDiffSubgroup := by
  rw [mem_orientationPreservingDiffSubgroup_iff]
  have hto : negDiffeo.toHomeomorph = Homeomorph.neg UnitAddCircle := by ext x; rfl
  rw [hto]
  exact not_hasDegPosOneLift_neg

end SmoothRotationsAndGroup

section SmoothLiftConstructor

/-- Construct an orientation-preserving $C^\infty$ circle diffeomorphism in
`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞` from a $C^\infty$ real lift $F : \mathbb{R} \to \mathbb{R}$
satisfying $F(x + 1) = F(x) + 1$ and $F'(x) > 0$ for all $x \in \mathbb{R}$. -/
noncomputable def diffeomorphOfSmoothLift (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) :
    TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ :=
  let hne : (∞ : ℕ∞ω) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  let hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  let φ₀ : UnitAddCircle → UnitAddCircle :=
    Function.Periodic.lift (f := fun x : ℝ ↦ (F x : UnitAddCircle)) fun x ↦ by
      dsimp; rw [hper, AddCircle.coe_add_period]
  let φ : UnitAddCircle ≃ₜ UnitAddCircle :=
    AddCircle.homeomorphOfLift φ₀ one_ne_zero hsm.injective hF.continuous hper fun _ ↦ rfl
  have hφ_coe : ∀ x : ℝ, φ (x : UnitAddCircle) = (F x : UnitAddCircle) := fun x ↦
    congrFun (AddCircle.coe_homeomorphOfLift (φ := φ₀) one_ne_zero hsm.injective hF.continuous
      hper fun _ ↦ rfl) x
  have hcont_symm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ φ.symm := by
    have hsurj : Surjective F := surjective_of_continuous_strictMono_add_one hF.continuous hper
    let H : ℝ ≃ₜ ℝ := (hsm.orderIsoOfSurjective F hsurj).toHomeomorph
    let G : ℝ → ℝ := ⇑H.symm
    have hFG : ∀ y : ℝ, F (G y) = y := fun y ↦ H.apply_symm_apply y
    have hψ_coe : ∀ y : ℝ, φ.symm (y : UnitAddCircle) = (G y : UnitAddCircle) := fun y ↦ by
      apply φ.injective
      rw [φ.apply_symm_apply, hφ_coe (G y), hFG y]
    have hG_smooth : ContDiff ℝ ∞ G := by
      rw [contDiff_iff_contDiffAt]
      intro y
      set a := G y
      have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt
      have hda : HasDerivAt F (deriv F a) a := ((hF.differentiable hne) a).hasDerivAt
      have hF' : HasFDerivAt F
          (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv F a) (hderiv a).ne') :
            ℝ →L[ℝ] ℝ) a :=
        hda.hasFDerivAt_equiv (hderiv a).ne'
      have hloc : ContDiffAt ℝ ∞ (hFa.localInverse hF' hne) (F a) := hFa.to_localInverse hF' hne
      have hev_right : ∀ᶠ z in 𝓝 (F a), F (hFa.localInverse hF' hne z) = z :=
        (hFa.hasStrictFDerivAt hF' hne).eventually_right_inverse
      have hev_eq : hFa.localInverse hF' hne =ᶠ[𝓝 (F a)] G := by
        filter_upwards [hev_right] with z hz
        exact hsm.injective (hz.trans (hFG z).symm)
      rw [← hFG y]
      exact hloc.congr_of_eventuallyEq hev_eq.symm
    exact AddCircle.contMDiff_of_comp_coe_eq (funext hψ_coe) hG_smooth
  { toEquiv := φ.toEquiv
    contMDiff_toFun := AddCircle.contMDiff_of_comp_coe_eq (funext hφ_coe) hF
    contMDiff_invFun := hcont_symm }

/-- Pointwise action of `Dynamics.diffeomorphOfSmoothLift` on `(u : UnitAddCircle)`. -/
@[simp, grind =] lemma diffeomorphOfSmoothLift_coe (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) (u : ℝ) :
    diffeomorphOfSmoothLift F hF hper hderiv (u : UnitAddCircle) = (F u : UnitAddCircle) := by
  dsimp only [diffeomorphOfSmoothLift]
  exact congrFun
    (AddCircle.coe_homeomorphOfLift one_ne_zero (strictMono_of_deriv_pos hderiv).injective
      hF.continuous hper fun _ ↦ rfl) u

/-- Every circle diffeomorphism built by `Dynamics.diffeomorphOfSmoothLift` lies in
`Dynamics.orientationPreservingDiffSubgroup`. -/
theorem diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hper : ∀ x : ℝ, F (x + 1) = F x + 1)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) :
    diffeomorphOfSmoothLift F hF hper hderiv ∈ orientationPreservingDiffSubgroup :=
  mem_orientationPreservingDiffSubgroup_iff_exists_lift.mpr
    ⟨F, hF, fun u ↦ diffeomorphOfSmoothLift_coe F hF hper hderiv u, hper, hderiv⟩

end SmoothLiftConstructor

section BumpMollification

/-- Symmetric $C^\infty$ mollification of $F : \mathbb{R} \to \mathbb{R}$ at radius
$\varepsilon > 0$ by convolution with a normalized radial smooth bump function supported in
$(-\varepsilon, \varepsilon)$. -/
noncomputable def mollifyCircleLift (ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ) : ℝ → ℝ :=
  (({ rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε } : ContDiffBump (0 : ℝ)).normed volume)
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

/-- Definitional equality for `Dynamics.mollifyCircleLift`. -/
lemma mollifyCircleLift_def (ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ) :
    mollifyCircleLift ε hε F =
      (({ rIn := ε / 2
          rOut := ε
          rIn_pos := half_pos hε
          rIn_lt_rOut := half_lt_self hε } : ContDiffBump (0 : ℝ)).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F := rfl

/-- Explicit integral formula for `Dynamics.mollifyCircleLift`. -/
lemma mollifyCircleLift_apply (ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ) (u : ℝ) :
    mollifyCircleLift ε hε F u =
      ∫ t : ℝ,
        ({ rIn := ε / 2
           rOut := ε
           rIn_pos := half_pos hε
           rIn_lt_rOut := half_lt_self hε } : ContDiffBump (0 : ℝ)).normed volume t *
          F (u - t) := rfl

/-- Mollification of any continuous function $F : \mathbb{R} \to \mathbb{R}$ is $C^\infty$. -/
theorem contDiff_mollifyCircleLift (ε : ℝ) (hε : 0 < ε) {F : ℝ → ℝ} (hF : Continuous F) :
    ContDiff ℝ ∞ (mollifyCircleLift ε hε F) := by
  let η : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F)
  exact η.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (η.contDiff_normed (n := (⊤ : ℕ∞))) hF.locallyIntegrable

/-- Mollification preserves unit translation equivariance $F(u + 1) = F(u) + 1$ for continuous
$F$. -/
theorem mollifyCircleLift_add_one (ε : ℝ) (hε : 0 < ε) {F : ℝ → ℝ} (hF : Continuous F)
    (hper : ∀ u : ℝ, F (u + 1) = F u + 1) (u : ℝ) :
    mollifyCircleLift ε hε F (u + 1) = mollifyCircleLift ε hε F u + 1 := by
  let η : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hint_F : Integrable (fun t : ℝ ↦ η.normed volume t * F (u - t)) volume :=
    (η.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.continuous_normed hF.locallyIntegrable u).integrable
  have hint_η : Integrable (η.normed volume) volume := η.integrable_normed
  rw [mollifyCircleLift_apply, mollifyCircleLift_apply]
  change (∫ t : ℝ, η.normed volume t * F (u + 1 - t)) =
    (∫ t : ℝ, η.normed volume t * F (u - t)) + 1
  have heq : (fun t : ℝ ↦ η.normed volume t * F (u + 1 - t)) =
      fun t : ℝ ↦ η.normed volume t * F (u - t) + η.normed volume t := by
    ext t
    rw [show u + 1 - t = (u - t) + 1 by ring, hper (u - t)]
    ring
  rw [heq, integral_add hint_F hint_η, η.integral_normed]

private lemma integral_mul_normed_bump_eq_zero (η : ContDiffBump (0 : ℝ)) :
    ∫ t : ℝ, t * η.normed volume t = 0 := by
  let g : ℝ → ℝ := fun t ↦ t * η.normed volume t
  have hneg : ∀ t : ℝ, g (-t) = -g t := fun t ↦ by
    dsimp only [g]
    rw [η.normed_neg t]
    ring
  have heq : ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t := integral_neg_eq_self g volume
  have hneg_int : ∫ t : ℝ, g (-t) = -(∫ t : ℝ, g t) := by
    simp_rw [hneg, integral_neg]
  change ∫ t : ℝ, g t = 0
  linarith

/-- Mollification reproduces affine maps exactly at points whose $\varepsilon$-neighborhood lies in
an affine interval of $F$. -/
theorem mollifyCircleLift_eq_of_affine_on_Ioo (ε : ℝ) (hε : 0 < ε) {F : ℝ → ℝ} {u a b : ℝ}
    (haff : ∀ v ∈ Set.Ioo (u - ε) (u + ε), F v = a * v + b) :
    mollifyCircleLift ε hε F u = F u := by
  let η : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  rw [mollifyCircleLift_apply]
  change (∫ t : ℝ, η.normed volume t * F (u - t)) = F u
  have hsupp : Function.support (η.normed volume) = Metric.ball (0 : ℝ) ε := η.support_normed_eq
  have heq : (fun t : ℝ ↦ η.normed volume t * F (u - t)) =
      fun t : ℝ ↦ (a * u + b) * η.normed volume t - a * (t * η.normed volume t) := by
    ext t
    by_cases ht : t ∈ Function.support (η.normed volume)
    · rw [hsupp, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      have huv : u - t ∈ Set.Ioo (u - ε) (u + ε) := ⟨by linarith, by linarith⟩
      rw [haff (u - t) huv]
      ring
    · rw [Function.notMem_support.mp ht]
      ring
  have hint1 : Integrable (fun t : ℝ ↦ (a * u + b) * η.normed volume t) volume :=
    η.integrable_normed.const_mul _
  have hint2 : Integrable (fun t : ℝ ↦ a * (t * η.normed volume t)) volume :=
    ((continuous_id.mul η.continuous_normed).integrable_of_hasCompactSupport
      (η.hasCompactSupport_normed.mul_left)).const_mul a
  rw [heq, integral_sub hint1 hint2, integral_const_mul, integral_const_mul, η.integral_normed,
    integral_mul_normed_bump_eq_zero η, haff u ⟨by linarith, by linarith⟩]
  ring

/-- Uniform secant lower bounds $m (v - u) \le F(v) - F(u)$ ($u \le v$) pass to the derivative of
the mollification: $m \le (\mathrm{mollifyCircleLift}\,\varepsilon\,F)'(u)$ everywhere. -/
theorem le_deriv_mollifyCircleLift (ε : ℝ) (hε : 0 < ε) {F : ℝ → ℝ} (hF : Continuous F) {m : ℝ}
    (hm : ∀ u v : ℝ, u ≤ v → m * (v - u) ≤ F v - F u) (u : ℝ) :
    m ≤ deriv (mollifyCircleLift ε hε F) u := by
  let η : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hsec : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ mollifyCircleLift ε hε F y - mollifyCircleLift ε hε F x := by
    intro x y hxy
    have hint_y : Integrable (fun t : ℝ ↦ η.normed volume t * F (y - t)) volume :=
      (η.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        η.continuous_normed hF.locallyIntegrable y).integrable
    have hint_x : Integrable (fun t : ℝ ↦ η.normed volume t * F (x - t)) volume :=
      (η.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        η.continuous_normed hF.locallyIntegrable x).integrable
    have hint_lhs : Integrable (fun t : ℝ ↦ η.normed volume t * (m * (y - x))) volume :=
      η.integrable_normed.mul_const _
    have hpt : ∀ t : ℝ, η.normed volume t * (m * (y - x)) ≤
        η.normed volume t * F (y - t) - η.normed volume t * F (x - t) := fun t ↦ by
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (η.nonneg_normed t)
      have h := hm (x - t) (y - t) (by linarith)
      rwa [show (y - t) - (x - t) = y - x by ring] at h
    have hmono := integral_mono hint_lhs (hint_y.sub hint_x) hpt
    rw [integral_mul_const, η.integral_normed, one_mul] at hmono
    change m * (y - x) ≤ ∫ t : ℝ, η.normed volume t * F (y - t) - η.normed volume t * F (x - t)
      at hmono
    rw [integral_sub hint_y hint_x] at hmono
    exact hmono
  have hdiff : DifferentiableAt ℝ (mollifyCircleLift ε hε F) u :=
    (contDiff_mollifyCircleLift ε hε hF).differentiable
      (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) u
  have htend := hdiff.hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_eq_mul, inv_mul_eq_div]
  exact (le_div_iff₀ ht).mpr (by simpa [add_sub_cancel_left] using hsec u (u + t) (by linarith))

end BumpMollification

section SmoothRoundingPL

private lemma monotoneOn_Icc_of_adjacent {g : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : MonotoneOn g (Set.Icc a c)) (h2 : MonotoneOn g (Set.Icc c b)) :
    MonotoneOn g (Set.Icc a b) := by
  intro u hu v hv huv
  rcases le_total u c with huc | hcu
  · rcases le_total v c with hvc | hcv
    · exact h1 ⟨hu.1, huc⟩ ⟨hv.1, hvc⟩ huv
    · exact (h1 ⟨hu.1, huc⟩ ⟨hac, le_rfl⟩ huc).trans (h2 ⟨le_rfl, hcb⟩ ⟨hcv, hv.2⟩ hcv)
  · exact h2 ⟨hcu, huv.trans hv.2⟩ ⟨hcu.trans huv, hv.2⟩ huv

private noncomputable def plLiftMinSlope {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
    (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
      (extCircleNodes x k.succ - extCircleNodes x k.castSucc)

private lemma plLiftMinSlope_pos {n : ℕ} [NeZero n] {x y : Fin n → ℝ}
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1) :
    0 < plLiftMinSlope x y := by
  rw [plLiftMinSlope, Finset.lt_inf'_iff]
  intro k _
  exact div_pos (extCircleNodes_step_pos hy hy_span k) (extCircleNodes_step_pos hx hx_span k)

private lemma plCircleLift_secant_lower_bound {n : ℕ} [NeZero n] {x y : Fin n → ℝ}
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    {u v : ℝ} (huv : u ≤ v) :
    plLiftMinSlope x y * (v - u) ≤ plCircleLift x y v - plCircleLift x y u := by
  let m : ℝ := plLiftMinSlope x y
  let g : ℝ → ℝ := fun t ↦ plCircleLift x y t - m * t
  have hpiece : ∀ k : Fin n, MonotoneOn g
      (Set.Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) := by
    intro k a ha b hb hab
    have hsm := extCircleNodes_step_pos hx hx_span k
    have hslope_ge : m ≤ (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
        (extCircleNodes x k.succ - extCircleNodes x k.castSucc) :=
      Finset.inf'_le _ (Finset.mem_univ k)
    have ha0 : a ∈ Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) := by
      have hsmX := strictMono_extCircleNodes hx hx_span
      exact ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans ha.1,
        by rw [← extCircleNodes_last x]; exact ha.2.trans (hsmX.monotone (Fin.le_last _))⟩
    have hb0 : b ∈ Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) := by
      have hsmX := strictMono_extCircleNodes hx hx_span
      exact ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hb.1,
        by rw [← extCircleNodes_last x]; exact hb.2.trans (hsmX.monotone (Fin.le_last _))⟩
    dsimp only [g]
    rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span ha0,
      plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hb0,
      plCircleBase_eq_affine_of_mem_Icc y hx hx_span k ha,
      plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hb]
    have hdiff : (extCircleNodes y k.castSucc +
        (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
          ((b - extCircleNodes x k.castSucc) /
            (extCircleNodes x k.succ - extCircleNodes x k.castSucc))) -
        (extCircleNodes y k.castSucc +
          (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
            ((a - extCircleNodes x k.castSucc) /
              (extCircleNodes x k.succ - extCircleNodes x k.castSucc))) =
        ((extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc)) * (b - a) := by
      field_simp [hsm.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hslope_ge (sub_nonneg.mpr hab)]
  have hprefix : ∀ j ≤ n, (hj : j ≤ n) → MonotoneOn g
      (Set.Icc (x ⟨0, NeZero.pos n⟩) (extCircleNodes x ⟨j, Nat.lt_succ_of_le hj⟩)) := by
    intro j _ hj
    induction j with
    | zero =>
      rw [show (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) = 0 from rfl, extCircleNodes_zero]
      intro a ha b hb _
      have hae : a = x ⟨0, NeZero.pos n⟩ := le_antisymm ha.2 ha.1
      have hbe : b = x ⟨0, NeZero.pos n⟩ := le_antisymm hb.2 hb.1
      rw [hae, hbe]
    | succ j ih =>
      have hj_lt : j < n := Nat.lt_of_succ_le hj
      have hj_le : j ≤ n := hj_lt.le
      let k : Fin n := ⟨j, hj_lt⟩
      have h1 := ih hj_le hj_le
      have h2 := hpiece k
      have hsmX := strictMono_extCircleNodes hx hx_span
      have hac : x ⟨0, NeZero.pos n⟩ ≤ extCircleNodes x k.castSucc := by
        rw [← extCircleNodes_zero x]; exact hsmX.monotone (Fin.zero_le _)
      have hcb : extCircleNodes x k.castSucc ≤ extCircleNodes x k.succ :=
        (hsmX k.castSucc_lt_succ).le
      exact monotoneOn_Icc_of_adjacent hac hcb h1 h2
  have hIcc : MonotoneOn g (Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) := by
    have hlast : extCircleNodes x ⟨n, Nat.lt_succ_of_le le_rfl⟩ = x ⟨0, NeZero.pos n⟩ + 1 :=
      extCircleNodes_last x
    simpa [hlast] using hprefix n le_rfl le_rfl
  have hm_le_one : m ≤ 1 := by
    have h01 := hIcc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only [g] at h01
    rw [plCircleLift_add_one] at h01
    linarith
  have hg_int : ∀ (w : ℝ) (k : ℤ), g (w + k) = g w + k * (1 - m) := fun w k ↦ by
    dsimp only [g]
    rw [plCircleLift_add_int]
    ring
  let x₀ := x ⟨0, NeZero.pos n⟩
  have hIcc_int : ∀ k : ℤ, MonotoneOn g (Set.Icc (x₀ + k) (x₀ + k + 1)) := by
    intro k a ha b hb hab
    have ha0 : a - k ∈ Set.Icc x₀ (x₀ + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb0 : b - k ∈ Set.Icc x₀ (x₀ + 1) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hsub := hIcc ha0 hb0 (by linarith)
    have ha_eq := hg_int (a - k) k
    have hb_eq := hg_int (b - k) k
    rw [sub_add_cancel] at ha_eq hb_eq
    linarith
  let ku : ℤ := ⌊u - x₀⌋
  let kv : ℤ := ⌊v - x₀⌋
  have hku_le : ku ≤ kv := Int.floor_mono (sub_le_sub_right huv x₀)
  have hu_mem : u ∈ Set.Icc (x₀ + ku) (x₀ + ku + 1) :=
    ⟨by linarith [Int.floor_le (u - x₀)], by linarith [Int.lt_floor_add_one (u - x₀)]⟩
  have hv_mem : v ∈ Set.Icc (x₀ + kv) (x₀ + kv + 1) :=
    ⟨by linarith [Int.floor_le (v - x₀)], by linarith [Int.lt_floor_add_one (v - x₀)]⟩
  have hmono_chain : ∀ d : ℕ, ∀ a b : ℝ, ∀ k : ℤ,
      a ∈ Set.Icc (x₀ + k) (x₀ + k + 1) →
      b ∈ Set.Icc (x₀ + (k + d : ℤ)) (x₀ + (k + d : ℤ) + 1) →
      a ≤ b → g a ≤ g b := by
    intro d
    induction d with
    | zero =>
      intro a b k ha hb hab
      have hb' : b ∈ Set.Icc (x₀ + k) (x₀ + k + 1) := by simpa using hb
      exact hIcc_int k ha hb' hab
    | succ d ih =>
      intro a b k ha hb hab
      let mid : ℝ := x₀ + (k + d : ℤ) + 1
      have hmid_mem : mid ∈ Set.Icc (x₀ + (k + d : ℤ)) (x₀ + (k + d : ℤ) + 1) :=
        ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      have ha_mid_le : a ≤ mid := by
        dsimp [mid]
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        push_cast
        linarith [ha.2]
      have ha_mid : g a ≤ g mid := ih a mid k ha hmid_mem ha_mid_le
      have hmid_mem' : mid ∈ Set.Icc (x₀ + (k + (d + 1 : ℕ) : ℤ))
          (x₀ + (k + (d + 1 : ℕ) : ℤ) + 1) := by
        dsimp [mid]
        constructor <;> · push_cast; linarith
      have hmid_le_b : mid ≤ b := by
        dsimp [mid]
        push_cast at hb ⊢
        linarith [hb.1]
      exact ha_mid.trans (hIcc_int (k + (d + 1 : ℕ)) hmid_mem' hb hmid_le_b)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hku_le)
  have hkv_eq : kv = ku + (d : ℤ) := by omega
  have hv_mem' : v ∈ Set.Icc (x₀ + (ku + d : ℤ)) (x₀ + (ku + d : ℤ) + 1) := by
    rwa [← hkv_eq]
  have hguv : g u ≤ g v := hmono_chain d u v ku hu_mem hv_mem' huv
  dsimp only [g] at hguv
  linarith

/-- The mollified piecewise-linear circle lift `mollifyCircleLift ε hε (plCircleLift x y)` has
strictly positive derivative everywhere on $\mathbb{R}$. -/
theorem deriv_mollify_plCircleLift_pos {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    0 < deriv (mollifyCircleLift ε hε (plCircleLift x y)) u :=
  (plLiftMinSlope_pos hx hx_span hy hy_span).trans_le
    (le_deriv_mollifyCircleLift ε hε (continuous_plCircleLift y hx hx_span)
      (fun _ _ hab ↦ plCircleLift_secant_lower_bound hx hx_span hab) u)

/-- Smooth rounding of `Dynamics.piecewiseLinearCircleHomeomorph x y` at mollification radius
$\varepsilon > 0$ in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
noncomputable def smoothPiecewiseLinearCircleDiffeomorph {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞ :=
  diffeomorphOfSmoothLift (mollifyCircleLift ε hε (plCircleLift x y))
    (contDiff_mollifyCircleLift ε hε (continuous_plCircleLift y hx hx_span))
    (mollifyCircleLift_add_one ε hε (continuous_plCircleLift y hx hx_span)
      (plCircleLift_add_one x y))
    (deriv_mollify_plCircleLift_pos x y hx hx_span hy hy_span ε hε)

/-- Definitional equality for `Dynamics.smoothPiecewiseLinearCircleDiffeomorph`. -/
lemma smoothPiecewiseLinearCircleDiffeomorph_def {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) :
    smoothPiecewiseLinearCircleDiffeomorph x y hx hx_span hy hy_span ε hε =
      diffeomorphOfSmoothLift (mollifyCircleLift ε hε (plCircleLift x y))
        (contDiff_mollifyCircleLift ε hε (continuous_plCircleLift y hx hx_span))
        (mollifyCircleLift_add_one ε hε (continuous_plCircleLift y hx hx_span)
          (plCircleLift_add_one x y))
        (deriv_mollify_plCircleLift_pos x y hx hx_span hy hy_span ε hε) := rfl

/-- Evaluation of `Dynamics.smoothPiecewiseLinearCircleDiffeomorph` on `(u : UnitAddCircle)`. -/
@[simp, grind =] lemma smoothPiecewiseLinearCircleDiffeomorph_coe {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) (u : ℝ) :
    smoothPiecewiseLinearCircleDiffeomorph x y hx hx_span hy hy_span ε hε (u : UnitAddCircle) =
      (mollifyCircleLift ε hε (plCircleLift x y) u : UnitAddCircle) := by
  rw [smoothPiecewiseLinearCircleDiffeomorph_def, diffeomorphOfSmoothLift_coe]

/-- Every `Dynamics.smoothPiecewiseLinearCircleDiffeomorph` lies in
`Dynamics.orientationPreservingDiffSubgroup`. -/
theorem smoothPiecewiseLinearCircleDiffeomorph_mem_orientationPreservingDiffSubgroup
    {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) :
    smoothPiecewiseLinearCircleDiffeomorph x y hx hx_span hy hy_span ε hε ∈
      orientationPreservingDiffSubgroup := by
  rw [smoothPiecewiseLinearCircleDiffeomorph_def]
  exact diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup _ _ _ _

/-- Outside the $\varepsilon$-neighborhoods of the nodes $\hat{x}_k$, the smooth rounding
`Dynamics.smoothPiecewiseLinearCircleDiffeomorph` agrees identically with
`Dynamics.piecewiseLinearCircleHomeomorph`. -/
theorem smoothPiecewiseLinearCircleDiffeomorph_eq_on_subinterval {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1)
    (ε : ℝ) (hε : 0 < ε) (k : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc (extCircleNodes x k.castSucc + ε) (extCircleNodes x k.succ - ε)) :
    smoothPiecewiseLinearCircleDiffeomorph x y hx hx_span hy hy_span ε hε (u : UnitAddCircle) =
      piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span (u : UnitAddCircle) := by
  rw [smoothPiecewiseLinearCircleDiffeomorph_coe, piecewiseLinearCircleHomeomorph_coe]
  let a : ℝ := (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
    (extCircleNodes x k.succ - extCircleNodes x k.castSucc)
  let b : ℝ := extCircleNodes y k.castSucc - a * extCircleNodes x k.castSucc
  have haff : ∀ v ∈ Set.Ioo (u - ε) (u + ε), plCircleLift x y v = a * v + b := by
    intro v hv
    have hv_sub : v ∈ Set.Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) :=
      ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    have hsmX := strictMono_extCircleNodes hx hx_span
    have hv_Icc : v ∈ Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
      ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hv_sub.1,
        by rw [← extCircleNodes_last x]; exact hv_sub.2.trans (hsmX.monotone (Fin.le_last _))⟩
    rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hv_Icc,
      plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hv_sub]
    dsimp only [a, b]
    field_simp [(extCircleNodes_step_pos hx hx_span k).ne']
    ring
  rw [mollifyCircleLift_eq_of_affine_on_Ioo ε hε haff]

/-- Smooth non-PL witness: there exists an orientation-preserving $C^\infty$ circle diffeomorphism
whose underlying homeomorphism does not lie in `Dynamics.paffPosCircleSubgroup`. -/
theorem exists_smooth_circleDiffeo_notMem_paffPosCircleSubgroup :
    ∃ φ ∈ orientationPreservingDiffSubgroup, φ.toHomeomorph ∉ paffPosCircleSubgroup := by
  let F : ℝ → ℝ := fun u ↦ u + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * u)
  have hF_smooth : ContDiff ℝ ∞ F :=
    contDiff_id.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hF_per : ∀ u : ℝ, F (u + 1) = F u + 1 := fun u ↦ by
    dsimp only [F]
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
    ring
  have hF_deriv : ∀ u : ℝ, 0 < deriv F u := fun u ↦ by
    have hd : HasDerivAt F (1 + (1 / 2) * Real.cos (2 * Real.pi * u)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t))
          (Real.cos (2 * Real.pi * u) * (2 * Real.pi)) u := by
        have hc := (Real.hasDerivAt_sin (2 * Real.pi * u)).comp u
          ((hasDerivAt_id u).const_mul (2 * Real.pi))
        simpa [Function.comp_def] using hc
      have h3 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t))
          ((1 / (4 * Real.pi)) * (Real.cos (2 * Real.pi * u) * (2 * Real.pi))) u :=
        h2.const_mul (1 / (4 * Real.pi))
      convert h1.add h3 using 1
      field_simp [Real.pi_ne_zero]
      ring
    rw [hd.deriv]
    linarith [Real.neg_one_le_cos (2 * Real.pi * u)]
  let φ := diffeomorphOfSmoothLift F hF_smooth hF_per hF_deriv
  refine ⟨φ, diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup F hF_smooth hF_per
    hF_deriv, fun hmem ↦ ?_⟩
  have hpl_map : TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ.toHomeomorph :=
    (mem_paffPosCircleSubgroup_iff.mp hmem).2
  have hF_pl : TauCeti.IsPLOn F Set.univ :=
    (AddCircle.isPLMap_iff_isPLOn_univ_of_lift (p := (1 : ℝ)) (q := (1 : ℝ)) hF_smooth.continuous
      fun u ↦ by simp [φ]).mp hpl_map
  obtain ⟨δ, hδ_pos, -, B, -, hB_eq⟩ := hF_pl.exists_eqOn_Icc (t := 0) (Filter.univ_mem)
  let t : ℝ := min (δ / 2) (1 / 8)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_le_half : 2 * t ≤ δ := by linarith [min_le_left (δ / 2) (1 / 8)]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (0 + δ) := ⟨le_rfl, by linarith⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (0 + δ) := ⟨ht_pos.le, by linarith⟩
  have h2t_mem : 2 * t ∈ Set.Icc (0 : ℝ) (0 + δ) := ⟨by linarith, by linarith⟩
  have hlin : F (2 * t) - 2 * F t + F 0 = B (2 * t) - 2 * B t + B 0 := by
    rw [hB_eq h2t_mem, hB_eq ht_mem, hB_eq h0_mem]
  have hB_zero : B (2 * t) - 2 * B t + B 0 = 0 := by
    have hmid := B.toAffineMap.map_midpoint (0 : ℝ) (2 * t)
    simp only [ContinuousAffineMap.coe_toAffineMap, midpoint_eq_smul_add, smul_eq_mul,
      invOf_eq_inv] at hmid
    have hmid_pt : (2 : ℝ)⁻¹ * (0 + 2 * t) = t := by ring
    rw [hmid_pt] at hmid
    linarith
  have hF_zero : F (2 * t) - 2 * F t + F 0 = 0 := hlin.trans hB_zero
  have hsin_eq : 2 * Real.sin (2 * Real.pi * t) * (Real.cos (2 * Real.pi * t) - 1) = 0 := by
    have hsin2 : Real.sin (2 * Real.pi * (2 * t)) =
        2 * Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (2 * t) = 2 * (2 * Real.pi * t) by ring]
      exact Real.sin_two_mul _
    dsimp only [F] at hF_zero
    rw [mul_zero, Real.sin_zero, mul_zero, add_zero, hsin2] at hF_zero
    have hdiv : (1 / (4 * Real.pi)) *
        (2 * Real.sin (2 * Real.pi * t) * (Real.cos (2 * Real.pi * t) - 1)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiv with hpi | hrest
    · exfalso
      have hne0 : (1 : ℝ) / (4 * Real.pi) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      exact hne0 hpi
    · exact hrest
  have harg_pos : 0 < 2 * Real.pi * t := by positivity
  have harg_lt : 2 * Real.pi * t < Real.pi := by
    have ht_le : t ≤ 1 / 8 := min_le_right _ _
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (2 * Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hcos_lt : Real.cos (2 * Real.pi * t) < 1 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_lt.le⟩ harg_pos |>.trans_eq
      Real.cos_zero
  have hneg_prod : 2 * Real.sin (2 * Real.pi * t) * (Real.cos (2 * Real.pi * t) - 1) < 0 := by
    nlinarith
  linarith

end SmoothRoundingPL

end Dynamics

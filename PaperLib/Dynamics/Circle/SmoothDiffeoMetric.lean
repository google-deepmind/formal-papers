module

public import PaperLib.Dynamics.Circle.SmoothRounding
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Polish Fréchet Metric and Conjugacy Norm Bounds on Smooth Circle Diffeomorphisms
This module equips the group `Dynamics.SmoothCircleDiff` of orientation-preserving $C^\infty$
diffeomorphisms of the additive unit circle $\mathbb{S} = \mathbb{R}/\mathbb{Z}$ with:
- canonical normalized lifts `Dynamics.SmoothCircleDiff.normalizedLift` and well-defined
  higher-order circle derivatives `Dynamics.circleIteratedDeriv` for $i \ge 1$;
- the $C^0$ distance `Dynamics.c0Dist`, $C^k$ difference seminorms `Dynamics.ckDiffSeminorm`,
  $C^k$ norms `Dynamics.ckNorm`, symmetric $C^k$ norms `Dynamics.symmCkNorm`, symmetric $C^k$
  distances `Dynamics.ckDist`, and the Fréchet $C^\infty$ metric `Dynamics.cInftyDist`,
  making `Dynamics.SmoothCircleDiff` a `MetricSpace` and a `PolishSpace`;
- the $C^k$ composition estimate `Dynamics.exists_ckNorm_comp_le` and the Fayad--Saprykina
  conjugacy perturbation bound `Dynamics.exists_ckDist_conj_rot_le`.

## Main declarations

- `Dynamics.SmoothCircleDiff`, `Dynamics.SmoothCircleDiff.toHomeomorph`,
  `Dynamics.SmoothCircleDiff.isOrientationPreserving`, `Dynamics.SmoothCircleDiff.rot`,
  `Dynamics.SmoothCircleDiff.ofSmoothLift`, `Dynamics.SmoothCircleDiff.exists_smooth_lift`,
  `Dynamics.SmoothCircleDiff.normalizedLift`, `Dynamics.circleIteratedDeriv`: orientation-preserving
  $C^\infty$ circle diffeomorphisms, group operations, normalized real lifts, and well-defined
  circle derivatives.
- `Dynamics.c0Dist`, `Dynamics.ckDiffSeminorm`, `Dynamics.ckNorm`, `Dynamics.symmCkNorm`,
  `Dynamics.ckDist`, `Dynamics.cInftyDist`, `Dynamics.tendsto_iff_forall_ckDist_tendsto`:
  $C^k$ seminorms/metrics, the Fréchet $C^\infty$ metric, and `MetricSpace` / `PolishSpace`
  instances.
- `Dynamics.exists_ckNorm_comp_le`, `Dynamics.exists_ckDist_conj_rot_le`: quantitative $C^k$
  composition bound and $C^k$ distance estimate for $h R_\alpha h^{-1}$ versus $h R_\beta h^{-1}$.

## References

* Philipp Kunde, *There is no complete numerical invariant for smooth conjugacy of circle
  diffeomorphisms*, arXiv:2209.02137 (2022) (CC BY 4.0). -/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace Dynamics

section CarrierAndLifts

/-- Orientation-preserving $C^\infty$ diffeomorphism of the additive unit circle
$\mathbb{S} = \mathbb{R}/\mathbb{Z}$. -/
@[ext]
structure SmoothCircleDiff where
  /-- The underlying $C^\infty$ circle diffeomorphism. -/
  toDiff : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞
  /-- Membership in the orientation-preserving diffeomorphism subgroup. -/
  mem_orientationPreserving : toDiff ∈ orientationPreservingDiffSubgroup

namespace SmoothCircleDiff

/-- `SmoothCircleDiff.toDiff` is injective. -/
theorem toDiff_injective : Injective toDiff := fun _ _ h ↦ SmoothCircleDiff.ext h

instance instCoeFun : CoeFun SmoothCircleDiff (fun _ ↦ UnitAddCircle → UnitAddCircle) where
  coe f := ⇑f.toDiff

/-- Unfolding equality for evaluating a `SmoothCircleDiff` via `toDiff`. -/
lemma toDiff_apply (f : SmoothCircleDiff) (x : UnitAddCircle) : f.toDiff x = f x := rfl

noncomputable instance instOne : One SmoothCircleDiff :=
  ⟨⟨1, orientationPreservingDiffSubgroup.one_mem⟩⟩

noncomputable instance instMul : Mul SmoothCircleDiff :=
  ⟨fun f g ↦ ⟨f.toDiff * g.toDiff, orientationPreservingDiffSubgroup.mul_mem
      f.mem_orientationPreserving g.mem_orientationPreserving⟩⟩

noncomputable instance instInv : Inv SmoothCircleDiff :=
  ⟨fun f ↦ ⟨f.toDiff⁻¹, orientationPreservingDiffSubgroup.inv_mem f.mem_orientationPreserving⟩⟩

noncomputable instance instDiv : Div SmoothCircleDiff :=
  ⟨fun f g ↦ ⟨f.toDiff / g.toDiff, orientationPreservingDiffSubgroup.div_mem
      f.mem_orientationPreserving g.mem_orientationPreserving⟩⟩

noncomputable instance instPowNat : Pow SmoothCircleDiff ℕ :=
  ⟨fun f n ↦ ⟨f.toDiff ^ n, orientationPreservingDiffSubgroup.pow_mem f.mem_orientationPreserving
      n⟩⟩

noncomputable instance instPowInt : Pow SmoothCircleDiff ℤ :=
  ⟨fun f n ↦ ⟨f.toDiff ^ n, orientationPreservingDiffSubgroup.zpow_mem f.mem_orientationPreserving
      n⟩⟩

noncomputable instance instGroup : Group SmoothCircleDiff :=
  toDiff_injective.group toDiff rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coercion of `1 : SmoothCircleDiff` to `toDiff`. -/
@[simp, grind =] lemma toDiff_one : (1 : SmoothCircleDiff).toDiff = 1 := rfl

/-- Coercion of `f * g` to `toDiff`. -/
@[simp, grind =] lemma toDiff_mul (f g : SmoothCircleDiff) :
    (f * g).toDiff = f.toDiff * g.toDiff := rfl

/-- Coercion of `f⁻¹` to `toDiff`. -/
@[simp, grind =] lemma toDiff_inv (f : SmoothCircleDiff) : f⁻¹.toDiff = f.toDiff⁻¹ := rfl

/-- Pointwise evaluation of `1 : SmoothCircleDiff`. -/
@[simp, grind =] lemma one_apply (x : UnitAddCircle) : (1 : SmoothCircleDiff) x = x := rfl

/-- Pointwise evaluation of composition `f * g`. -/
@[simp, grind =] lemma mul_apply (f g : SmoothCircleDiff) (x : UnitAddCircle) :
    (f * g) x = f (g x) := rfl

/-- Pointwise evaluation of inverse `f⁻¹`. -/
@[simp, grind =] lemma inv_apply (f : SmoothCircleDiff) (x : UnitAddCircle) :
    f⁻¹ x = f.toDiff.symm x := rfl

/-- `SmoothCircleDiff` acts surjectively on `UnitAddCircle`. -/
theorem surjective (f : SmoothCircleDiff) : Surjective f := f.toDiff.surjective

/-- `SmoothCircleDiff` acts injectively on `UnitAddCircle`. -/
theorem injective (f : SmoothCircleDiff) : Injective f := f.toDiff.injective

/-- Underlying circle homeomorphism of `f : SmoothCircleDiff`. -/
@[expose] noncomputable def toHomeomorph (f : SmoothCircleDiff) : UnitAddCircle ≃ₜ UnitAddCircle :=
  f.toDiff.toHomeomorph

/-- Definitional equality for `SmoothCircleDiff.toHomeomorph`. -/
lemma toHomeomorph_def (f : SmoothCircleDiff) : f.toHomeomorph = f.toDiff.toHomeomorph := rfl

/-- Coercion of `f.toHomeomorph` to a function agrees with `f`. -/
@[simp, grind =] lemma coe_toHomeomorph (f : SmoothCircleDiff) : ⇑f.toHomeomorph = f := rfl

/-- Evaluation of `f.toHomeomorph.symm` agrees with `f⁻¹`. -/
@[simp, grind =] lemma toHomeomorph_symm_apply (f : SmoothCircleDiff) (x : UnitAddCircle) :
    f.toHomeomorph.symm x = f⁻¹ x := rfl

/-- Every `f : SmoothCircleDiff` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreserving (f : SmoothCircleDiff) :
    IsOrientationPreservingCircleHomeo f := by
  obtain ⟨F, hFL, hFsm, hFper⟩ :=
    mem_orientationPreservingDiffSubgroup_iff.mp f.mem_orientationPreserving
  let F' : CircleDeg1Lift := ⟨⟨F, hFsm.monotone⟩, fun x ↦ by simpa using hFper x⟩
  have heq : F'.toCircle = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x => exact hFL.semiconj x
  rw [← heq]
  exact F'.isOrientationPreservingCircleHomeo_toCircle F.bijective

/-- Rigid circle rotation by angle `α : ℝ` as a `SmoothCircleDiff`. -/
@[expose] noncomputable def rot (α : ℝ) : SmoothCircleDiff :=
  ⟨circleRotDiffeo (α : UnitAddCircle),
    circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle)⟩

/-- Definitional equality for `SmoothCircleDiff.rot`. -/
lemma rot_def (α : ℝ) : rot α = ⟨circleRotDiffeo (α : UnitAddCircle),
    circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle)⟩ := rfl

/-- Evaluation of `rot α` on a real representative `(x : UnitAddCircle)`. -/
@[simp, grind =] lemma rot_coe (α x : ℝ) :
    rot α (x : UnitAddCircle) = ((x + α : ℝ) : UnitAddCircle) := rfl

/-- Zero rotation is the identity element `1`. -/
@[simp] theorem rot_zero : rot 0 = 1 := by ext x; simp [rot_def]

/-- Addition of angles corresponds to multiplication in `SmoothCircleDiff`. -/
theorem rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  ext x; simp [rot_def, circleRotDiffeo_add]

/-- Negating the angle inverts `rot α`. -/
theorem rot_neg (α : ℝ) : rot (-α) = (rot α)⁻¹ := by ext x; simp [rot_def, circleRotDiffeo_neg]

/-- Construct a `SmoothCircleDiff` from a $1$-equivariant strictly increasing $C^\infty$ real
lift. -/
@[expose] noncomputable def ofSmoothLift (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) :
    SmoothCircleDiff :=
  ⟨diffeomorphOfSmoothLift F hF hper hderiv,
    diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup F hF hper hderiv⟩

/-- Definitional equality for `SmoothCircleDiff.ofSmoothLift`. -/
lemma ofSmoothLift_def (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) :
    ofSmoothLift F hF hper hderiv = ⟨diffeomorphOfSmoothLift F hF hper hderiv,
      diffeomorphOfSmoothLift_mem_orientationPreservingDiffSubgroup F hF hper hderiv⟩ := rfl

/-- Evaluation of `SmoothCircleDiff.ofSmoothLift` on `(u : UnitAddCircle)`. -/
@[simp, grind =] lemma ofSmoothLift_coe (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) (hderiv : ∀ x : ℝ, 0 < deriv F x) (u : ℝ) :
    ofSmoothLift F hF hper hderiv (u : UnitAddCircle) = (F u : UnitAddCircle) :=
  diffeomorphOfSmoothLift_coe F hF hper hderiv u

/-- Every `f : SmoothCircleDiff` admits a $C^\infty$ real lift $F : \mathbb{R} \to \mathbb{R}$
with $F(x + 1) = F(x) + 1$ and $F'(x) > 0$ everywhere. -/
theorem exists_smooth_lift (f : SmoothCircleDiff) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x : ℝ, f (x : UnitAddCircle) = (F x : UnitAddCircle)) ∧
      (∀ x : ℝ, F (x + 1) = F x + 1) ∧ ∀ x : ℝ, 0 < deriv F x :=
  mem_orientationPreservingDiffSubgroup_iff_exists_lift.mp f.mem_orientationPreserving

/-- Existence of the unique normalized $C^\infty$ real lift $F_0$ with $F_0(0) \in [0, 1)$. -/
theorem exists_normalized_smooth_lift (f : SmoothCircleDiff) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x : ℝ, f (x : UnitAddCircle) = (F x : UnitAddCircle)) ∧
      (∀ x : ℝ, F (x + 1) = F x + 1) ∧ (∀ x : ℝ, 0 < deriv F x) ∧ F 0 ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨F, hFs, hFlift, hFper, hFpos⟩ := f.exists_smooth_lift
  let k : ℤ := ⌊F 0⌋
  refine ⟨fun x ↦ F x - k, hFs.sub contDiff_const, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hk : ((k : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by ring⟩
    rw [hFlift x, AddCircle.coe_sub, hk, sub_zero]
  · dsimp only; rw [hFper x]; ring
  · rw [deriv_sub_const]; exact hFpos x
  · exact ⟨sub_nonneg.mpr (Int.floor_le (F 0)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (F 0))⟩

/-- Canonical normalized $C^\infty$ real lift $F_0$ of `f : SmoothCircleDiff` satisfying
$F_0(0) \in [0, 1)$. -/
@[expose] noncomputable def normalizedLift (f : SmoothCircleDiff) : ℝ → ℝ :=
  Classical.choose (exists_normalized_smooth_lift f)

/-- Definitional equality for `SmoothCircleDiff.normalizedLift`. -/
lemma normalizedLift_def (f : SmoothCircleDiff) :
    normalizedLift f = Classical.choose (exists_normalized_smooth_lift f) := rfl

/-- `f.normalizedLift` is $C^\infty$. -/
theorem contDiff_normalizedLift (f : SmoothCircleDiff) : ContDiff ℝ ∞ f.normalizedLift :=
  (Classical.choose_spec (exists_normalized_smooth_lift f)).1

/-- `f.normalizedLift` lifts `f` along $\mathbb{R} \to \mathbb{S}$. -/
@[simp, grind =] theorem coe_normalizedLift (f : SmoothCircleDiff) (x : ℝ) :
    (f.normalizedLift x : UnitAddCircle) = f (x : UnitAddCircle) :=
  ((Classical.choose_spec (exists_normalized_smooth_lift f)).2.1 x).symm

/-- `f.normalizedLift` satisfies $F_0(x + 1) = F_0(x) + 1$. -/
theorem normalizedLift_add_one (f : SmoothCircleDiff) (x : ℝ) :
    f.normalizedLift (x + 1) = f.normalizedLift x + 1 :=
  (Classical.choose_spec (exists_normalized_smooth_lift f)).2.2.1 x

/-- `f.normalizedLift` has strictly positive derivative everywhere. -/
theorem deriv_normalizedLift_pos (f : SmoothCircleDiff) (x : ℝ) :
    0 < deriv f.normalizedLift x :=
  (Classical.choose_spec (exists_normalized_smooth_lift f)).2.2.2.1 x

/-- `f.normalizedLift 0` lies in `[0, 1)`. -/
theorem normalizedLift_zero_mem_Ico (f : SmoothCircleDiff) :
    f.normalizedLift 0 ∈ Ico (0 : ℝ) 1 :=
  (Classical.choose_spec (exists_normalized_smooth_lift f)).2.2.2.2

/-- `f.normalizedLift` is a degree-one continuous lift of `f`. -/
theorem isCircleDeg1MapLift_normalizedLift (f : SmoothCircleDiff) :
    IsCircleDeg1MapLift f.normalizedLift f :=
  ⟨⟨f.contDiff_normalizedLift.continuous, fun x ↦ f.coe_normalizedLift x⟩,
    f.normalizedLift_add_one⟩

end SmoothCircleDiff

private lemma iteratedDeriv_add_const_of_pos (F : ℝ → ℝ) (c : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    iteratedDeriv i (fun t ↦ F t + c) = iteratedDeriv i F := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  induction j with
  | zero => ext t; rw [iteratedDeriv_one, iteratedDeriv_one]; exact deriv_add_const c
  | succ j ih => rw [iteratedDeriv_succ (n := j + 1), ih (Nat.succ_pos j), ← iteratedDeriv_succ]

/-- Periodicity of `iteratedDeriv i F` for $i \ge 1$ when $F(x + 1) = F(x) + c$. -/
theorem periodic_iteratedDeriv_of_add_const {F : ℝ → ℝ} {c : ℝ}
    (hper : ∀ x : ℝ, F (x + 1) = F x + c) {i : ℕ} (hi : 1 ≤ i) :
    Periodic (iteratedDeriv i F) 1 := by
  intro x
  have h1 : iteratedDeriv i (fun t ↦ F (t + 1)) x = iteratedDeriv i F (x + 1) := by
    simpa using congrFun (iteratedDeriv_comp_add_const (n := i) (f := F) (s := (1 : ℝ))) x
  have h2 : (fun t ↦ F (t + 1)) = fun t ↦ F t + c := funext hper
  rw [← h1, h2, iteratedDeriv_add_const_of_pos F c hi]

/-- Well-defined $i$-th circle derivative of `f : SmoothCircleDiff` for $i \ge 1$ (and $0$ for
$i = 0$), obtained by descending `iteratedDeriv i f.normalizedLift` from $\mathbb{R}$ to
`UnitAddCircle`. -/
@[expose] noncomputable def circleIteratedDeriv (i : ℕ) (f : SmoothCircleDiff)
    (z : UnitAddCircle) : ℝ :=
  if hi : 1 ≤ i then
    (periodic_iteratedDeriv_of_add_const f.normalizedLift_add_one hi).lift z
  else 0

/-- At `i = 0`, `circleIteratedDeriv 0 f z = 0`. -/
@[simp, grind =] lemma circleIteratedDeriv_zero (f : SmoothCircleDiff) (z : UnitAddCircle) :
    circleIteratedDeriv 0 f z = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- For `1 ≤ i`, `circleIteratedDeriv i f (x : UnitAddCircle) = iteratedDeriv i f.normalizedLift x`.
-/
@[simp, grind =] lemma circleIteratedDeriv_coe {i : ℕ} (hi : 1 ≤ i) (f : SmoothCircleDiff)
    (x : ℝ) : circleIteratedDeriv i f (x : UnitAddCircle) = iteratedDeriv i f.normalizedLift x := by
  simp [circleIteratedDeriv, hi]

/-- For any `1 ≤ i` and any continuous lift `F : ℝ → ℝ` of `f : SmoothCircleDiff`,
`circleIteratedDeriv i f (x : UnitAddCircle) = iteratedDeriv i F x`. -/
theorem circleIteratedDeriv_coe_eq_of_lift {i : ℕ} (hi : 1 ≤ i) {f : SmoothCircleDiff}
    {F : ℝ → ℝ} (hFc : Continuous F)
    (hFlift : ∀ x : ℝ, f (x : UnitAddCircle) = (F x : UnitAddCircle)) (x : ℝ) :
    circleIteratedDeriv i f (x : UnitAddCircle) = iteratedDeriv i F x := by
  have h1 : IsCircleMapLift F f := ⟨hFc, fun t ↦ (hFlift t).symm⟩
  obtain ⟨k, hk⟩ := h1.exists_int_sub_eq_of_isCircleMapLift f.isCircleDeg1MapLift_normalizedLift.1
  have hFun : F = fun t ↦ f.normalizedLift t + (k : ℝ) := funext hk
  rw [circleIteratedDeriv_coe hi, hFun, iteratedDeriv_add_const_of_pos _ _ hi]

/-- `circleIteratedDeriv i f` is continuous on `UnitAddCircle` for every `i : ℕ`. -/
theorem continuous_circleIteratedDeriv (i : ℕ) (f : SmoothCircleDiff) :
    Continuous (circleIteratedDeriv i f) := by
  by_cases hi : 1 ≤ i
  · exact isQuotientMap_quotient_mk'.continuous_iff.mpr
      ((f.contDiff_normalizedLift.continuous_iteratedDeriv i
        (WithTop.coe_le_coe.mpr le_top)).congr fun x ↦ (circleIteratedDeriv_coe hi f x).symm)
  · have hi0 : i = 0 := by omega
    subst hi0
    have heq : circleIteratedDeriv 0 f = fun _ ↦ 0 := funext fun z ↦ circleIteratedDeriv_zero f z
    rw [heq]; exact continuous_const

end CarrierAndLifts

section CkNormsAndFrechetMetric

private lemma apply_le_sSup_unitAddCircle {g : UnitAddCircle → ℝ} (hg : Continuous g)
    (x : UnitAddCircle) : g x ≤ sSup (Set.range g) :=
  le_csSup (isCompact_range hg).bddAbove ⟨x, rfl⟩

private lemma sSup_unitAddCircle_le_iff {g : UnitAddCircle → ℝ} (hg : Continuous g) {r : ℝ} :
    sSup (Set.range g) ≤ r ↔ ∀ x : UnitAddCircle, g x ≤ r := by
  rw [csSup_le_iff (isCompact_range hg).bddAbove ⟨g 0, 0, rfl⟩]; simp

/-- Uniform $C^0$ distance $\sup_{x \in \mathbb{S}} d_{\mathbb{S}}(f(x), g(x))$ on
`SmoothCircleDiff`. -/
@[expose] noncomputable def c0Dist (f g : SmoothCircleDiff) : ℝ :=
  sSup (Set.range fun x : UnitAddCircle ↦ dist (f x) (g x))

/-- Definitional equality for `Dynamics.c0Dist`. -/
lemma c0Dist_def (f g : SmoothCircleDiff) :
    c0Dist f g = sSup (Set.range fun x : UnitAddCircle ↦ dist (f x) (g x)) := rfl

/-- Pointwise circle distance is bounded by `c0Dist f g`. -/
theorem dist_le_c0Dist (f g : SmoothCircleDiff) (x : UnitAddCircle) :
    dist (f x) (g x) ≤ c0Dist f g :=
  apply_le_sSup_unitAddCircle (f.toHomeomorph.continuous.dist g.toHomeomorph.continuous) x

/-- `c0Dist f g ≤ r` iff `dist (f x) (g x) ≤ r` for all `x : UnitAddCircle`. -/
theorem c0Dist_le_iff {f g : SmoothCircleDiff} {r : ℝ} :
    c0Dist f g ≤ r ↔ ∀ x : UnitAddCircle, dist (f x) (g x) ≤ r :=
  sSup_unitAddCircle_le_iff (f.toHomeomorph.continuous.dist g.toHomeomorph.continuous)

/-- `c0Dist` is nonnegative. -/
theorem c0Dist_nonneg (f g : SmoothCircleDiff) : 0 ≤ c0Dist f g :=
  dist_nonneg.trans (dist_le_c0Dist f g 0)

/-- `c0Dist` is bounded above by `1 / 2`. -/
theorem c0Dist_le_half (f g : SmoothCircleDiff) : c0Dist f g ≤ 1 / 2 :=
  c0Dist_le_iff.mpr fun x ↦ by
    rw [dist_eq_norm]
    have h : ‖f x - g x‖ ≤ |1| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
    norm_num at h; exact h

/-- `c0Dist f f = 0`. -/
@[simp] theorem c0Dist_self (f : SmoothCircleDiff) : c0Dist f f = 0 :=
  le_antisymm (c0Dist_le_iff.mpr fun x ↦ by simp) (c0Dist_nonneg f f)

/-- `c0Dist` is symmetric. -/
theorem c0Dist_comm (f g : SmoothCircleDiff) : c0Dist f g = c0Dist g f := by
  simp only [c0Dist_def, dist_comm]

/-- `c0Dist` satisfies the triangle inequality. -/
theorem c0Dist_triangle (f g h : SmoothCircleDiff) : c0Dist f h ≤ c0Dist f g + c0Dist g h :=
  c0Dist_le_iff.mpr fun x ↦ (dist_triangle (f x) (g x) (h x)).trans
    (add_le_add (dist_le_c0Dist f g x) (dist_le_c0Dist g h x))

/-- `c0Dist f g = 0` iff `f = g`. -/
theorem c0Dist_eq_zero_iff (f g : SmoothCircleDiff) : c0Dist f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ c0Dist_self f⟩
  ext x; exact dist_le_zero.mp (h ▸ dist_le_c0Dist f g x)

/-- Supremum distance $\sup_{x \in \mathbb{S}} |f^{(i)}(x) - g^{(i)}(x)|$ of the $i$-th circle
derivatives. -/
@[expose] noncomputable def circleDerivDist (i : ℕ) (f g : SmoothCircleDiff) : ℝ :=
  sSup (Set.range fun x : UnitAddCircle ↦ |circleIteratedDeriv i f x - circleIteratedDeriv i g x|)

private lemma cont_derivDiff (i : ℕ) (f g : SmoothCircleDiff) :
    Continuous fun x : UnitAddCircle ↦ |circleIteratedDeriv i f x - circleIteratedDeriv i g x| :=
  ((continuous_circleIteratedDeriv i f).sub (continuous_circleIteratedDeriv i g)).abs

/-- Directional $C^k$ difference seminorm $\max\{d_{C^0}(f, g), \max_{1 \le i \le k}
\sup_{x \in \mathbb{S}} |f^{(i)}(x) - g^{(i)}(x)|\}$ on `SmoothCircleDiff`. -/
@[expose] noncomputable def ckDiffSeminorm (k : ℕ) (f g : SmoothCircleDiff) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun i ↦
    if i = 0 then c0Dist f g else circleDerivDist i f g

/-- Definitional equality for `Dynamics.ckDiffSeminorm`. -/
lemma ckDiffSeminorm_def (k : ℕ) (f g : SmoothCircleDiff) :
    ckDiffSeminorm k f g =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun i ↦
        if i = 0 then c0Dist f g else circleDerivDist i f g := rfl

/-- `ckDiffSeminorm 0 f g = c0Dist f g`. -/
@[simp] theorem ckDiffSeminorm_zero (f g : SmoothCircleDiff) :
    ckDiffSeminorm 0 f g = c0Dist f g := by simp [ckDiffSeminorm_def]

/-- `ckDiffSeminorm k f g ≤ r` iff `c0Dist f g ≤ r` and pointwise `i`-th derivative differences
are bounded by `r` for all `1 ≤ i ≤ k`. -/
theorem ckDiffSeminorm_le_iff {k : ℕ} {f g : SmoothCircleDiff} {r : ℝ} :
    ckDiffSeminorm k f g ≤ r ↔
      c0Dist f g ≤ r ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ∀ x : UnitAddCircle, |circleIteratedDeriv i f x - circleIteratedDeriv i g x| ≤ r := by
  rw [ckDiffSeminorm_def, Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Finset.mem_range.mpr (Nat.succ_pos k)), fun i hi1 hik ↦ ?_⟩
    have hi0 : i ≠ 0 := by omega
    have hi := h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    simp only [hi0, ↓reduceIte] at hi
    exact (sSup_unitAddCircle_le_iff (cont_derivDiff i f g)).mp hi
  · rintro ⟨h0, hd⟩ i hi
    by_cases hi0 : i = 0
    · simpa [hi0] using h0
    · simp only [hi0, ↓reduceIte]
      exact (sSup_unitAddCircle_le_iff (cont_derivDiff i f g)).mpr
        (hd i (Nat.pos_of_ne_zero hi0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- `c0Dist f g ≤ ckDiffSeminorm k f g`. -/
theorem c0Dist_le_ckDiffSeminorm (k : ℕ) (f g : SmoothCircleDiff) :
    c0Dist f g ≤ ckDiffSeminorm k f g := (ckDiffSeminorm_le_iff.mp le_rfl).1

/-- Pointwise `i`-th derivative difference is bounded by `ckDiffSeminorm k f g` for `1 ≤ i ≤ k`. -/
theorem abs_circleIteratedDeriv_sub_le_ckDiffSeminorm {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (f g : SmoothCircleDiff) (x : UnitAddCircle) :
    |circleIteratedDeriv i f x - circleIteratedDeriv i g x| ≤ ckDiffSeminorm k f g :=
  (ckDiffSeminorm_le_iff.mp le_rfl).2 i hi1 hik x

/-- `ckDiffSeminorm` is nonnegative. -/
theorem ckDiffSeminorm_nonneg (k : ℕ) (f g : SmoothCircleDiff) : 0 ≤ ckDiffSeminorm k f g :=
  (c0Dist_nonneg f g).trans (c0Dist_le_ckDiffSeminorm k f g)

/-- `ckDiffSeminorm k f f = 0`. -/
@[simp] theorem ckDiffSeminorm_self (k : ℕ) (f : SmoothCircleDiff) : ckDiffSeminorm k f f = 0 :=
  le_antisymm (ckDiffSeminorm_le_iff.mpr ⟨by simp, fun _ _ _ _ ↦ by simp⟩)
    (ckDiffSeminorm_nonneg k f f)

/-- `ckDiffSeminorm` is symmetric. -/
theorem ckDiffSeminorm_comm (k : ℕ) (f g : SmoothCircleDiff) :
    ckDiffSeminorm k f g = ckDiffSeminorm k g f := by
  have hcomm : ∀ i : ℕ, circleDerivDist i f g = circleDerivDist i g f := fun i ↦ by
    simp only [circleDerivDist, abs_sub_comm]
  simp only [ckDiffSeminorm_def, c0Dist_comm, hcomm]

/-- `ckDiffSeminorm` satisfies the triangle inequality. -/
theorem ckDiffSeminorm_triangle (k : ℕ) (f g h : SmoothCircleDiff) :
    ckDiffSeminorm k f h ≤ ckDiffSeminorm k f g + ckDiffSeminorm k g h :=
  ckDiffSeminorm_le_iff.mpr ⟨(c0Dist_triangle f g h).trans
      (add_le_add (c0Dist_le_ckDiffSeminorm k f g) (c0Dist_le_ckDiffSeminorm k g h)),
    fun i hi1 hik x ↦ (abs_sub_le _ (circleIteratedDeriv i g x) _).trans (add_le_add
      (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm hi1 hik f g x)
      (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm hi1 hik g h x))⟩

/-- Supremum norm $\sup_{x \in \mathbb{S}} |f^{(i)}(x)|$ of the $i$-th circle derivative. -/
@[expose] noncomputable def circleDerivNorm (i : ℕ) (f : SmoothCircleDiff) : ℝ :=
  sSup (Set.range fun x : UnitAddCircle ↦ |circleIteratedDeriv i f x|)

/-- The $C^k$ norm $\|f\|_k = \max\{\sup_{x \in \mathbb{S}} \|f(x)\|_{\mathbb{S}},
\max_{1 \le i \le k} \sup_{x \in \mathbb{S}} |f^{(i)}(x)|\}$ on `SmoothCircleDiff`. -/
@[expose] noncomputable def ckNorm (k : ℕ) (f : SmoothCircleDiff) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun i ↦
    if i = 0 then sSup (Set.range fun x : UnitAddCircle ↦ ‖f x‖) else circleDerivNorm i f

/-- Definitional equality for `Dynamics.ckNorm`. -/
lemma ckNorm_def (k : ℕ) (f : SmoothCircleDiff) :
    ckNorm k f =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one fun i ↦
        if i = 0 then sSup (Set.range fun x : UnitAddCircle ↦ ‖f x‖) else circleDerivNorm i f :=
  rfl

private lemma sSup_norm_eq_half (f : SmoothCircleDiff) :
    sSup (Set.range fun x : UnitAddCircle ↦ ‖f x‖) = 1 / 2 := by
  have hc : Continuous fun x : UnitAddCircle ↦ ‖f x‖ := f.toHomeomorph.continuous.norm
  refine le_antisymm ?_ ?_
  · refine (sSup_unitAddCircle_le_iff hc).mpr fun x ↦ ?_
    have h : ‖f x‖ ≤ |1| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
    norm_num at h; exact h
  · obtain ⟨x, hx⟩ := f.surjective ((1 / 2 : ℝ) : UnitAddCircle)
    have hnorm : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 :=
      ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)).trans (by norm_num)
    calc (1 / 2 : ℝ) = ‖f x‖ := by rw [hx, hnorm]
      _ ≤ sSup (Set.range fun y : UnitAddCircle ↦ ‖f y‖) := apply_le_sSup_unitAddCircle hc x

/-- `ckNorm 0 f = 1 / 2`. -/
@[simp] theorem ckNorm_zero (f : SmoothCircleDiff) : ckNorm 0 f = 1 / 2 := by
  simp [ckNorm_def, sSup_norm_eq_half]

/-- `ckNorm k f ≤ r` iff `1 / 2 ≤ r` and `|circleIteratedDeriv i f x| ≤ r` for all
`1 ≤ i ≤ k` and `x : UnitAddCircle`. -/
theorem ckNorm_le_iff {k : ℕ} {f : SmoothCircleDiff} {r : ℝ} :
    ckNorm k f ≤ r ↔ 1 / 2 ≤ r ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ∀ x : UnitAddCircle, |circleIteratedDeriv i f x| ≤ r := by
  rw [ckNorm_def, Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨by simpa [sSup_norm_eq_half] using h 0 (Finset.mem_range.mpr (Nat.succ_pos k)),
      fun i hi1 hik ↦ ?_⟩
    have hi0 : i ≠ 0 := by omega
    have hi := h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    simp only [hi0, ↓reduceIte] at hi
    exact (sSup_unitAddCircle_le_iff (continuous_circleIteratedDeriv i f).abs).mp hi
  · rintro ⟨h0, hd⟩ i hi
    by_cases hi0 : i = 0
    · simpa [hi0, sSup_norm_eq_half] using h0
    · simp only [hi0, ↓reduceIte]
      exact (sSup_unitAddCircle_le_iff (continuous_circleIteratedDeriv i f).abs).mpr
        (hd i (Nat.pos_of_ne_zero hi0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- `1 / 2 ≤ ckNorm k f` for every `k : ℕ`. -/
theorem half_le_ckNorm (k : ℕ) (f : SmoothCircleDiff) : 1 / 2 ≤ ckNorm k f :=
  (ckNorm_le_iff.mp le_rfl).1

/-- `ckNorm k f` is strictly positive for every `k : ℕ`. -/
theorem ckNorm_pos (k : ℕ) (f : SmoothCircleDiff) : 0 < ckNorm k f :=
  lt_of_lt_of_le (by norm_num) (half_le_ckNorm k f)

/-- Pointwise `i`-th derivative magnitude is bounded by `ckNorm k f` for `1 ≤ i ≤ k`. -/
theorem abs_circleIteratedDeriv_le_ckNorm {i k : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (f : SmoothCircleDiff) (x : UnitAddCircle) :
    |circleIteratedDeriv i f x| ≤ ckNorm k f := (ckNorm_le_iff.mp le_rfl).2 i hi1 hik x

/-- For `1 ≤ k`, `1 ≤ ckNorm k f` by the Mean Value Theorem on $F_0(1) - F_0(0) = 1$. -/
theorem one_le_ckNorm {k : ℕ} (hk : 1 ≤ k) (f : SmoothCircleDiff) : 1 ≤ ckNorm k f := by
  have hdiff : Differentiable ℝ f.normalizedLift :=
    f.contDiff_normalizedLift.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope f.normalizedLift zero_lt_one
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hF1 : f.normalizedLift 1 - f.normalizedLift 0 = 1 := by
    simpa using sub_eq_iff_eq_add'.mpr (f.normalizedLift_add_one 0)
  rw [hF1, sub_zero, div_one] at hc
  have h1 : (1 : ℝ) = |circleIteratedDeriv 1 f (c : UnitAddCircle)| := by
    rw [circleIteratedDeriv_coe le_rfl, iteratedDeriv_one, hc, abs_one]
  exact h1.trans_le (abs_circleIteratedDeriv_le_ckNorm le_rfl hk f (c : UnitAddCircle))

/-- `ckNorm` is monotone in `k`. -/
theorem ckNorm_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : SmoothCircleDiff) :
    ckNorm k₁ f ≤ ckNorm k₂ f :=
  ckNorm_le_iff.mpr ⟨half_le_ckNorm k₂ f,
    fun _ hi1 hik x ↦ abs_circleIteratedDeriv_le_ckNorm hi1 (hik.trans hk) f x⟩

/-- Symmetric $C^k$ norm $\vertiii{f}_k = \max(\|f\|_k, \|f^{-1}\|_k)$ on `SmoothCircleDiff`. -/
@[expose] noncomputable def symmCkNorm (k : ℕ) (f : SmoothCircleDiff) : ℝ :=
  max (ckNorm k f) (ckNorm k f⁻¹)

/-- Definitional equality for `Dynamics.symmCkNorm`. -/
lemma symmCkNorm_def (k : ℕ) (f : SmoothCircleDiff) :
    symmCkNorm k f = max (ckNorm k f) (ckNorm k f⁻¹) := rfl

/-- `ckNorm k f ≤ symmCkNorm k f`. -/
theorem ckNorm_le_symmCkNorm (k : ℕ) (f : SmoothCircleDiff) : ckNorm k f ≤ symmCkNorm k f :=
  le_max_left _ _

/-- `ckNorm k f⁻¹ ≤ symmCkNorm k f`. -/
theorem ckNorm_inv_le_symmCkNorm (k : ℕ) (f : SmoothCircleDiff) : ckNorm k f⁻¹ ≤ symmCkNorm k f :=
  le_max_right _ _

/-- `symmCkNorm` is invariant under inversion. -/
@[simp] theorem symmCkNorm_inv (k : ℕ) (f : SmoothCircleDiff) :
    symmCkNorm k f⁻¹ = symmCkNorm k f := by simp only [symmCkNorm_def, inv_inv, max_comm]

/-- `1 ≤ symmCkNorm k f` for `1 ≤ k`. -/
theorem one_le_symmCkNorm {k : ℕ} (hk : 1 ≤ k) (f : SmoothCircleDiff) : 1 ≤ symmCkNorm k f :=
  (one_le_ckNorm hk f).trans (ckNorm_le_symmCkNorm k f)

/-- Symmetric $C^k$ metric $d_k(f, g) = \max(\|f, g\|_{C^k}, \|f^{-1}, g^{-1}\|_{C^k})$ on
`SmoothCircleDiff`. -/
@[expose] noncomputable def ckDist (k : ℕ) (f g : SmoothCircleDiff) : ℝ :=
  max (ckDiffSeminorm k f g) (ckDiffSeminorm k f⁻¹ g⁻¹)

/-- Definitional equality for `Dynamics.ckDist`. -/
lemma ckDist_def (k : ℕ) (f g : SmoothCircleDiff) :
    ckDist k f g = max (ckDiffSeminorm k f g) (ckDiffSeminorm k f⁻¹ g⁻¹) := rfl

/-- `ckDiffSeminorm k f g ≤ ckDist k f g`. -/
theorem ckDiffSeminorm_le_ckDist (k : ℕ) (f g : SmoothCircleDiff) :
    ckDiffSeminorm k f g ≤ ckDist k f g := le_max_left _ _

/-- `ckDiffSeminorm k f⁻¹ g⁻¹ ≤ ckDist k f g`. -/
theorem ckDiffSeminorm_inv_le_ckDist (k : ℕ) (f g : SmoothCircleDiff) :
    ckDiffSeminorm k f⁻¹ g⁻¹ ≤ ckDist k f g := le_max_right _ _

/-- `ckDist` is invariant under inversion. -/
@[simp] theorem ckDist_inv (k : ℕ) (f g : SmoothCircleDiff) :
    ckDist k f⁻¹ g⁻¹ = ckDist k f g := by simp only [ckDist_def, inv_inv, max_comm]

/-- `ckDist` is nonnegative. -/
theorem ckDist_nonneg (k : ℕ) (f g : SmoothCircleDiff) : 0 ≤ ckDist k f g :=
  (ckDiffSeminorm_nonneg k f g).trans (ckDiffSeminorm_le_ckDist k f g)

/-- `ckDist k f f = 0`. -/
@[simp] theorem ckDist_self (k : ℕ) (f : SmoothCircleDiff) : ckDist k f f = 0 := by
  simp [ckDist_def]

/-- `ckDist` is symmetric. -/
theorem ckDist_comm (k : ℕ) (f g : SmoothCircleDiff) : ckDist k f g = ckDist k g f := by
  simp only [ckDist_def, ckDiffSeminorm_comm]

/-- `ckDist` satisfies the triangle inequality. -/
theorem ckDist_triangle (k : ℕ) (f g h : SmoothCircleDiff) :
    ckDist k f h ≤ ckDist k f g + ckDist k g h :=
  max_le ((ckDiffSeminorm_triangle k f g h).trans
      (add_le_add (ckDiffSeminorm_le_ckDist k f g) (ckDiffSeminorm_le_ckDist k g h)))
    ((ckDiffSeminorm_triangle k f⁻¹ g⁻¹ h⁻¹).trans
      (add_le_add (ckDiffSeminorm_inv_le_ckDist k f g) (ckDiffSeminorm_inv_le_ckDist k g h)))

/-- `ckDist k f g = 0` iff `f = g`. -/
theorem ckDist_eq_zero_iff (k : ℕ) (f g : SmoothCircleDiff) : ckDist k f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ckDist_self k f⟩
  have h0 : c0Dist f g ≤ 0 :=
    (c0Dist_le_ckDiffSeminorm k f g).trans ((ckDiffSeminorm_le_ckDist k f g).trans h.le)
  exact (c0Dist_eq_zero_iff f g).mp (le_antisymm h0 (c0Dist_nonneg f g))

/-- `ckDist` is monotone in `k`. -/
theorem ckDist_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f g : SmoothCircleDiff) :
    ckDist k₁ f g ≤ ckDist k₂ f g := by
  have hsub : ∀ a b : SmoothCircleDiff, ckDiffSeminorm k₁ a b ≤ ckDiffSeminorm k₂ a b :=
    fun a b ↦ ckDiffSeminorm_le_iff.mpr ⟨c0Dist_le_ckDiffSeminorm k₂ a b,
      fun _ hi1 hik x ↦ abs_circleIteratedDeriv_sub_le_ckDiffSeminorm hi1 (hik.trans hk) a b x⟩
  exact max_le_max (hsub f g) (hsub f⁻¹ g⁻¹)

/-- Fréchet $C^\infty$ metric $d_\infty(f, g) = \sum_{k=0}^\infty \frac{d_{k+1}(f, g)}{2^{k+1}(1 +
d_{k+1}(f, g))}$ on `SmoothCircleDiff` (Herman 1979, Ch. I.2). -/
@[expose] noncomputable def cInftyDist (f g : SmoothCircleDiff) : ℝ :=
  ∑' k : ℕ, ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))

/-- Definitional equality for `Dynamics.cInftyDist`. -/
lemma cInftyDist_def (f g : SmoothCircleDiff) :
    cInftyDist f g =
      ∑' k : ℕ, ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g)) := rfl

private noncomputable def frechetTerm (k : ℕ) (f g : SmoothCircleDiff) : ℝ :=
  ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))

private lemma frechetTerm_nonneg (k : ℕ) (f g : SmoothCircleDiff) : 0 ≤ frechetTerm k f g := by
  dsimp only [frechetTerm]; have hd := ckDist_nonneg (k + 1) f g; positivity

private lemma frechetTerm_le_half_pow (k : ℕ) (f g : SmoothCircleDiff) :
    frechetTerm k f g ≤ ((1 / 2 : ℝ)) ^ (k + 1) := by
  dsimp only [frechetTerm]
  have hd := ckDist_nonneg (k + 1) f g
  have h1 : ckDist (k + 1) f g / (1 + ckDist (k + 1) f g) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  calc ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))
      = (ckDist (k + 1) f g / (1 + ckDist (k + 1) f g)) * ((1 / 2 : ℝ)) ^ (k + 1) := by
        rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
    _ ≤ 1 * ((1 / 2 : ℝ)) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((1 / 2 : ℝ)) ^ (k + 1) := one_mul _

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ (k + 1)) :=
  ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ)).congr fun _ ↦ by ring

private lemma summable_frechetTerm (f g : SmoothCircleDiff) :
    Summable (fun k : ℕ ↦ frechetTerm k f g) :=
  Summable.of_nonneg_of_le (fun k ↦ frechetTerm_nonneg k f g)
    (fun k ↦ frechetTerm_le_half_pow k f g) summable_half_pow_succ

private lemma frechetTerm_triangle (k : ℕ) (f g h : SmoothCircleDiff) :
    frechetTerm k f h ≤ frechetTerm k f g + frechetTerm k g h := by
  dsimp only [frechetTerm]
  set a := ckDist (k + 1) f h; set b := ckDist (k + 1) f g; set c := ckDist (k + 1) g h
  have ha : 0 ≤ a := ckDist_nonneg (k + 1) f h
  have hb : 0 ≤ b := ckDist_nonneg (k + 1) f g
  have hc : 0 ≤ c := ckDist_nonneg (k + 1) g h
  have htri : a ≤ b + c := ckDist_triangle (k + 1) f g h
  have h1 : a / (1 + a) ≤ (b + c) / (1 + (b + c)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have h2 : (b + c) / (1 + (b + c)) ≤ b / (1 + b) + c / (1 + c) := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
      (div_le_div_of_nonneg_left hc (by linarith) (by linarith))
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  calc a / ((2 : ℝ) ^ (k + 1) * (1 + a))
      = (a / (1 + a)) / (2 : ℝ) ^ (k + 1) := by rw [div_div, mul_comm]
    _ ≤ (b / (1 + b) + c / (1 + c)) / (2 : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right (h1.trans h2) hpow.le
    _ = b / ((2 : ℝ) ^ (k + 1) * (1 + b)) + c / ((2 : ℝ) ^ (k + 1) * (1 + c)) := by
        rw [add_div, div_div, div_div]; ring

/-- `cInftyDist f f = 0`. -/
@[simp] theorem cInftyDist_self (f : SmoothCircleDiff) : cInftyDist f f = 0 := by
  simp [cInftyDist_def]

/-- `cInftyDist` is symmetric. -/
theorem cInftyDist_comm (f g : SmoothCircleDiff) : cInftyDist f g = cInftyDist g f := by
  simp only [cInftyDist_def, ckDist_comm]

/-- `cInftyDist` satisfies the triangle inequality. -/
theorem cInftyDist_triangle (f g h : SmoothCircleDiff) :
    cInftyDist f h ≤ cInftyDist f g + cInftyDist g h := by
  change ∑' k : ℕ, frechetTerm k f h ≤
    (∑' k : ℕ, frechetTerm k f g) + ∑' k : ℕ, frechetTerm k g h
  rw [← (summable_frechetTerm f g).tsum_add (summable_frechetTerm g h)]
  exact (summable_frechetTerm f h).tsum_le_tsum (fun k ↦ frechetTerm_triangle k f g h)
    ((summable_frechetTerm f g).add (summable_frechetTerm g h))

/-- `cInftyDist f g = 0` iff `f = g`. -/
theorem cInftyDist_eq_zero_iff (f g : SmoothCircleDiff) : cInftyDist f g = 0 ↔ f = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cInftyDist_self f⟩
  have h0 : frechetTerm 0 f g = 0 :=
    le_antisymm (h ▸ (summable_frechetTerm f g).le_tsum 0 fun j _ ↦ frechetTerm_nonneg j f g)
      (frechetTerm_nonneg 0 f g)
  dsimp only [frechetTerm] at h0
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (0 + 1) * (1 + ckDist (0 + 1) f g) := by
    have := ckDist_nonneg 1 f g; positivity
  exact (ckDist_eq_zero_iff 1 f g).mp ((div_eq_zero_iff.mp h0).resolve_right hpos.ne')

/-- `cInftyDist` is invariant under inversion. -/
@[simp] theorem cInftyDist_inv (f g : SmoothCircleDiff) : cInftyDist f⁻¹ g⁻¹ = cInftyDist f g := by
  simp only [cInftyDist_def]; congr 1 with k; rw [ckDist_inv]

/-- Fréchet $C^\infty$ `MetricSpace` structure on `SmoothCircleDiff`. -/
noncomputable instance SmoothCircleDiff.instMetricSpace : MetricSpace SmoothCircleDiff where
  dist := cInftyDist
  dist_self := cInftyDist_self
  dist_comm := cInftyDist_comm
  dist_triangle := cInftyDist_triangle
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h := (cInftyDist_eq_zero_iff _ _).mp h

/-- Pointwise evaluation of `dist` on `SmoothCircleDiff` is `cInftyDist`. -/
@[simp, grind =] theorem dist_eq_cInftyDist (f g : SmoothCircleDiff) :
    dist f g = cInftyDist f g := rfl

private lemma frechetTerm_le_cInftyDist (k : ℕ) (f g : SmoothCircleDiff) :
    frechetTerm k f g ≤ cInftyDist f g :=
  (summable_frechetTerm f g).le_tsum k fun j _ ↦ frechetTerm_nonneg j f g

private lemma ckDist_succ_lt_of_cInftyDist_lt {k : ℕ} {f g : SmoothCircleDiff} {ε : ℝ}
    (hε : 0 < ε)
    (hdist : cInftyDist f g < min (ε / (1 + ε)) (1 / 2) / (2 : ℝ) ^ (k + 1)) :
    ckDist (k + 1) f g < ε := by
  have hterm := (frechetTerm_le_cInftyDist k f g).trans_lt hdist
  dsimp only [frechetTerm] at hterm
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  rw [mul_comm ((2 : ℝ) ^ (k + 1)), ← div_div] at hterm
  have hlt1 := ((div_lt_div_iff_of_pos_right hpow).mp hterm).trans_le (min_le_left _ _)
  have hd := ckDist_nonneg (k + 1) f g
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hlt1; nlinarith

private lemma exists_half_pow_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∑' k : ℕ, ((1 / 2 : ℝ)) ^ (k + M + 1) < ε := by
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ((1 / 2 : ℝ)) ^ (k + N + 1)) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ((1 / 2 : ℝ)) ^ (k + 1))).sub
      summable_half_pow_succ.tendsto_sum_tsum_nat
    rw [sub_self] at hsub
    exact hsub.congr fun N ↦ by linarith [summable_half_pow_succ.sum_add_tsum_nat_add N]
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail ε hε
  have h1 := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h1
  exact ⟨M, h1⟩

private lemma cInftyDist_lt_of_prefix_lt {g f : SmoothCircleDiff} {ε : ℝ} (hε : 0 < ε)
    {M : ℕ} (hM : ∑' k : ℕ, ((1 / 2 : ℝ)) ^ (k + M + 1) < ε / 2)
    (hpref : ∀ k < M, ckDist (k + 1) g f < ε / (2 * ((M : ℝ) + 1))) :
    cInftyDist g f < ε := by
  change ∑' k : ℕ, frechetTerm k g f < ε
  rw [← (summable_frechetTerm g f).sum_add_tsum_nat_add M]
  have hhead_lt : ∑ k ∈ Finset.range M, frechetTerm k g f < ε / 2 := by
    calc ∑ k ∈ Finset.range M, frechetTerm k g f
        ≤ ∑ _k ∈ Finset.range M, ε / (2 * ((M : ℝ) + 1)) := Finset.sum_le_sum fun k hk ↦ by
          dsimp only [frechetTerm]
          have hd := ckDist_nonneg (k + 1) g f
          have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          exact ((div_le_self hd (by nlinarith)).trans_lt (hpref k (Finset.mem_range.mp hk))).le
      _ = ((M : ℝ) / ((M : ℝ) + 1)) * (ε / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
          ((div_lt_one (by positivity)).mpr (lt_add_one _)) (half_pos hε)
      _ = ε / 2 := one_mul _
  have htail_le : ∑' k : ℕ, frechetTerm (k + M) g f ≤
      ∑' k : ℕ, ((1 / 2 : ℝ)) ^ (k + M + 1) :=
    ((summable_frechetTerm g f).comp_injective (add_left_injective M)).tsum_le_tsum
      (fun k ↦ frechetTerm_le_half_pow (k + M) g f)
      (summable_half_pow_succ.comp_injective (add_left_injective M))
  linarith

/-- Sequential convergence in `SmoothCircleDiff` is equivalent to convergence in `ckDist k` for
every $k \in \mathbb{N}$. -/
theorem tendsto_iff_forall_ckDist_tendsto {u : ℕ → SmoothCircleDiff} {f : SmoothCircleDiff} :
    Tendsto u atTop (𝓝 f) ↔ ∀ k : ℕ, Tendsto (fun n ↦ ckDist k (u n) f) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h k
    have hsucc : Tendsto (fun n ↦ ckDist (k + 1) (u n) f) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at h ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h (min (ε / (1 + ε)) (1 / 2) / (2 : ℝ) ^ (k + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ckDist_nonneg (k + 1) (u n) f)]
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_cInftyDist] at h1
      exact ckDist_succ_lt_of_cInftyDist_lt hε h1
    exact squeeze_zero (fun n ↦ ckDist_nonneg k (u n) f)
      (fun n ↦ ckDist_mono (Nat.le_succ k) (u n) f) hsucc
  · intro hk
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM_bound⟩ := exists_half_pow_tail_lt (half_pos hε)
    have hfin : ∀ j : ℕ, ∃ N_j : ℕ,
        j < M → ∀ n ≥ N_j, ckDist (j + 1) (u n) f < ε / (2 * ((M : ℝ) + 1)) := by
      intro j
      obtain ⟨N_j, hNj⟩ := Metric.tendsto_atTop.mp (hk (j + 1))
        (ε / (2 * ((M : ℝ) + 1))) (by positivity)
      refine ⟨N_j, fun _ n hn ↦ ?_⟩
      have h1 := hNj n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ckDist_nonneg (j + 1) (u n) f)] at h1
    choose N_fn hN_fn using hfin
    refine ⟨(Finset.range M).sup N_fn, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_cInftyDist]
    exact cInftyDist_lt_of_prefix_lt hε hM_bound fun j hj ↦
      hN_fn j hj n ((Finset.le_sup (Finset.mem_range.mpr hj)).trans hn)

end CkNormsAndFrechetMetric

section PolishStructure

private lemma ckDiffSeminorm_succ_le (k : ℕ) (f g : SmoothCircleDiff) :
    ckDiffSeminorm (k + 1) f g ≤ ckDiffSeminorm k f g + circleDerivDist (k + 1) f g := by
  have hnn : 0 ≤ circleDerivDist (k + 1) f g := (abs_nonneg _).trans
    (le_csSup (isCompact_range (cont_derivDiff (k + 1) f g)).bddAbove ⟨0, rfl⟩)
  rw [ckDiffSeminorm_le_iff]
  refine ⟨(c0Dist_le_ckDiffSeminorm k f g).trans (le_add_of_nonneg_right hnn),
    fun i hi1 hik z ↦ ?_⟩
  rcases Nat.of_le_succ hik with hik' | rfl
  · exact (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm hi1 hik' f g z).trans
      (le_add_of_nonneg_right hnn)
  · exact (le_csSup (isCompact_range (cont_derivDiff (k + 1) f g)).bddAbove ⟨z, rfl⟩).trans
      (le_add_of_nonneg_left (ckDiffSeminorm_nonneg k f g))

private noncomputable def liftJetComponent (k : ℕ) (f : SmoothCircleDiff) :
    C(Icc (0 : ℝ) 1, ℝ) :=
  match k with
  | 0 => ⟨fun t ↦ f.normalizedLift t - f.normalizedLift 0,
      (f.contDiff_normalizedLift.continuous.sub continuous_const).comp continuous_subtypeVal⟩
  | k + 1 => ⟨fun t ↦ circleIteratedDeriv (k + 1) f (t : UnitAddCircle),
      (continuous_circleIteratedDeriv (k + 1) f).comp
        (continuous_quotient_mk'.comp continuous_subtypeVal)⟩

private noncomputable def polishEmbed (f : SmoothCircleDiff) :
    UnitAddCircle × UnitAddCircle × (ℕ → C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :=
  (f 0, f⁻¹ 0, fun k ↦ (liftJetComponent k f, liftJetComponent k f⁻¹))

private lemma dist_liftJetComponent_zero_le (f g : SmoothCircleDiff) :
    dist (liftJetComponent 0 f) (liftJetComponent 0 g) ≤ ckDist 1 f g := by
  rw [ContinuousMap.dist_le (ckDist_nonneg 1 f g)]
  rintro ⟨t, ht0, ht1⟩
  dsimp only [liftJetComponent, ContinuousMap.coe_mk]
  have hf_diff : Differentiable ℝ f.normalizedLift :=
    f.contDiff_normalizedLift.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hg_diff : Differentiable ℝ g.normalizedLift :=
    g.contDiff_normalizedLift.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
  have hbound : ∀ x ∈ Icc (0 : ℝ) t,
      ‖deriv (f.normalizedLift - g.normalizedLift) x‖ ≤ ckDist 1 f g := fun x _ ↦ by
    rw [Real.norm_eq_abs, deriv_sub (hf_diff x) (hg_diff x), ← iteratedDeriv_one,
      ← iteratedDeriv_one, ← circleIteratedDeriv_coe le_rfl f x,
      ← circleIteratedDeriv_coe le_rfl g x]
    exact (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm le_rfl le_rfl f g
      (x : UnitAddCircle)).trans (ckDiffSeminorm_le_ckDist 1 f g)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hf_diff x).sub (hg_diff x)) hbound (convex_Icc 0 t)
    (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0)
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
  have hrew : (f.normalizedLift t - f.normalizedLift 0) -
      (g.normalizedLift t - g.normalizedLift 0) =
      f.normalizedLift t - g.normalizedLift t - (f.normalizedLift 0 - g.normalizedLift 0) := by
    ring
  rw [Real.dist_eq, hrew]
  calc |f.normalizedLift t - g.normalizedLift t - (f.normalizedLift 0 - g.normalizedLift 0)|
      ≤ ckDist 1 f g * |t| := hmvt
    _ ≤ ckDist 1 f g * 1 := by
        rw [abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left ht1 (ckDist_nonneg 1 f g)
    _ = ckDist 1 f g := mul_one _

private lemma dist_liftJetComponent_succ_le (k : ℕ) (f g : SmoothCircleDiff) :
    dist (liftJetComponent (k + 1) f) (liftJetComponent (k + 1) g) ≤ ckDist (k + 1) f g := by
  rw [ContinuousMap.dist_le (ckDist_nonneg (k + 1) f g)]
  intro t; dsimp only [liftJetComponent, ContinuousMap.coe_mk]; rw [Real.dist_eq]
  exact (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm (Nat.succ_pos k) le_rfl f g
    (t : UnitAddCircle)).trans (ckDiffSeminorm_le_ckDist (k + 1) f g)

private lemma ckDiffSeminorm_le_sum_jet (k : ℕ) (g f : SmoothCircleDiff) :
    ckDiffSeminorm k g f ≤ dist (g 0) (f 0) +
      ∑ j ∈ Finset.range (k + 1), dist (liftJetComponent j g) (liftJetComponent j f) := by
  induction k with
  | zero =>
    rw [ckDiffSeminorm_zero, Finset.range_one, Finset.sum_singleton, c0Dist_le_iff]
    intro z
    have h := (AddCircle.equivIco (1 : ℝ) 0 z).property
    let t : Icc (0 : ℝ) 1 := ⟨(AddCircle.equivIco (1 : ℝ) 0 z : ℝ), ⟨h.1, by linarith [h.2]⟩⟩
    rw [← (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z))]
    have hrew : ∀ h : SmoothCircleDiff, h (t.val : UnitAddCircle) =
        h 0 + ((liftJetComponent 0 h t : ℝ) : UnitAddCircle) := fun h ↦ by
      dsimp only [liftJetComponent, ContinuousMap.coe_mk]
      rw [AddCircle.coe_sub, h.coe_normalizedLift t.val, h.coe_normalizedLift 0, AddCircle.coe_zero]
      abel
    rw [hrew g, hrew f]
    refine (dist_add_add_le _ _ _ _).trans (add_le_add_right ?_ _)
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (UnitAddCircle.norm_coe_le_abs_add_int _ 0).trans (by
      simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist
        (f := liftJetComponent 0 g) (g := liftJetComponent 0 f) t)
  | succ k ih =>
    have hdk1 : circleDerivDist (k + 1) g f ≤
        dist (liftJetComponent (k + 1) g) (liftJetComponent (k + 1) f) := by
      rw [circleDerivDist, sSup_unitAddCircle_le_iff (cont_derivDiff (k + 1) g f)]
      intro z
      have h := (AddCircle.equivIco (1 : ℝ) 0 z).property
      let t : Icc (0 : ℝ) 1 := ⟨(AddCircle.equivIco (1 : ℝ) 0 z : ℝ), ⟨h.1, by linarith [h.2]⟩⟩
      rw [← (AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z))]
      change |circleIteratedDeriv (k + 1) g (t.val : UnitAddCircle) -
        circleIteratedDeriv (k + 1) f (t.val : UnitAddCircle)| ≤ _
      simpa [liftJetComponent, Real.dist_eq] using ContinuousMap.dist_apply_le_dist
        (f := liftJetComponent (k + 1) g) (g := liftJetComponent (k + 1) f) t
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (ckDiffSeminorm_succ_le k g f).trans (add_le_add ih hdk1)

private lemma isInducing_polishEmbed : IsInducing polishEmbed := by
  have hcont : Continuous polishEmbed := by
    rw [continuous_iff_seqContinuous]
    intro u f hu
    rw [tendsto_iff_forall_ckDist_tendsto] at hu
    have h0 : Tendsto (fun n ↦ u n 0) atTop (𝓝 (f 0)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
        (dist_le_c0Dist (u n) f 0).trans
          ((c0Dist_le_ckDiffSeminorm 1 (u n) f).trans (ckDiffSeminorm_le_ckDist 1 (u n) f)))
        (hu 1))
    have h0_inv : Tendsto (fun n ↦ (u n)⁻¹ 0) atTop (𝓝 (f⁻¹ 0)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦
        (dist_le_c0Dist (u n)⁻¹ f⁻¹ 0).trans
          ((c0Dist_le_ckDiffSeminorm 1 (u n)⁻¹ f⁻¹).trans (ckDiffSeminorm_inv_le_ckDist 1 (u n) f)))
        (hu 1))
    have hjet : ∀ k : ℕ, Tendsto
        (fun n ↦ (liftJetComponent k (u n), liftJetComponent k (u n)⁻¹)) atTop
        (𝓝 (liftJetComponent k f, liftJetComponent k f⁻¹)) := fun k ↦ by
      refine Tendsto.prodMk_nhds ?_ ?_
      · rw [tendsto_iff_dist_tendsto_zero]
        cases k with
        | zero =>
          exact squeeze_zero (fun _ ↦ dist_nonneg)
            (fun n ↦ dist_liftJetComponent_zero_le (u n) f) (hu 1)
        | succ k =>
          exact squeeze_zero (fun _ ↦ dist_nonneg)
            (fun n ↦ dist_liftJetComponent_succ_le k (u n) f) (hu (k + 1))
      · rw [tendsto_iff_dist_tendsto_zero]
        cases k with
        | zero =>
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (hu 1)
          simpa [ckDist_inv] using dist_liftJetComponent_zero_le (u n)⁻¹ f⁻¹
        | succ k =>
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (hu (k + 1))
          simpa [ckDist_inv] using dist_liftJetComponent_succ_le k (u n)⁻¹ f⁻¹
    exact h0.prodMk_nhds (h0_inv.prodMk_nhds (tendsto_pi_nhds.mpr hjet))
  rw [isInducing_iff_nhds]
  intro f
  refine le_antisymm (Filter.tendsto_iff_comap.mp (hcont.continuousAt (x := f)))
    ((Metric.nhds_basis_ball (x := f)).ge_iff.mpr ?_)
  rintro ε hε
  obtain ⟨M, hM_bound⟩ := exists_half_pow_tail_lt (half_pos hε)
  let δ : ℝ := ε / (2 * ((M : ℝ) + 1) * ((M : ℝ) + 3))
  have hδ : 0 < δ := by positivity
  let U : Set (UnitAddCircle × UnitAddCircle ×
      (ℕ → C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ))) :=
    {y | dist y.1 (f 0) < δ} ∩ ({y | dist y.2.1 (f⁻¹ 0) < δ} ∩
      ⋂ j ∈ Finset.range (M + 2),
        {y | dist (y.2.2 j).1 (liftJetComponent j f) < δ} ∩
          {y | dist (y.2.2 j).2 (liftJetComponent j f⁻¹) < δ})
  have hU_open : IsOpen U := by
    refine (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_const)
        continuous_const).inter (isOpen_biInter_finset fun j _ ↦ ?_))
    have hproj : Continuous fun y : UnitAddCircle × UnitAddCircle ×
        (ℕ → C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) ↦ y.2.2 j :=
      (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    exact (isOpen_lt ((continuous_fst.comp hproj).dist continuous_const) continuous_const).inter
      (isOpen_lt ((continuous_snd.comp hproj).dist continuous_const) continuous_const)
  refine ⟨U, hU_open.mem_nhds (by simp [U, polishEmbed, hδ]), fun g hg ↦ ?_⟩
  simp only [U, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq, polishEmbed] at hg
  rcases hg with ⟨hg0, hg0_inv, hgj⟩
  rw [Metric.mem_ball, dist_eq_cInftyDist]
  refine cInftyDist_lt_of_prefix_lt hε hM_bound fun k hkM ↦ ?_
  have hsub : Finset.range (k + 2) ⊆ Finset.range (M + 2) := Finset.range_mono (by omega)
  have hsem : ∀ a b : SmoothCircleDiff,
      (∀ j ∈ Finset.range (M + 2), dist (liftJetComponent j a) (liftJetComponent j b) < δ) →
      dist (a 0) (b 0) < δ → ckDiffSeminorm (k + 1) a b < ε / (2 * ((M : ℝ) + 1)) := by
    intro a b hja ha0
    have hsum_le : ∑ j ∈ Finset.range (k + 2),
        dist (liftJetComponent j a) (liftJetComponent j b) ≤ ∑ _j ∈ Finset.range (k + 2), δ :=
      Finset.sum_le_sum fun j hj ↦ (hja j (hsub hj)).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
      at hsum_le
    have hk_le : (k : ℝ) ≤ M := Nat.cast_le.mpr hkM.le
    have hsum_lt : dist (a 0) (b 0) +
        ∑ j ∈ Finset.range (k + 2), dist (liftJetComponent j a) (liftJetComponent j b) <
        ((M : ℝ) + 3) * δ := by nlinarith
    have heq : ((M : ℝ) + 3) * δ = ε / (2 * ((M : ℝ) + 1)) := by
      have : (M : ℝ) + 3 ≠ 0 := by positivity
      dsimp only [δ]; field_simp
    linarith [ckDiffSeminorm_le_sum_jet (k + 1) a b]
  rw [ckDist_def]
  exact max_lt (hsem g f (fun j hj ↦ (hgj j hj).1) hg0)
    (hsem g⁻¹ f⁻¹ (fun j hj ↦ (hgj j hj).2) hg0_inv)

/-- `SmoothCircleDiff` has a second-countable topology via its $C^\infty$ jet embedding into
$\mathbb{S}^2 \times \prod_{k \in \mathbb{N}} C([0, 1], \mathbb{R})^2$. -/
instance SmoothCircleDiff.instSecondCountableTopology :
    SecondCountableTopology SmoothCircleDiff :=
  isInducing_polishEmbed.secondCountableTopology

private lemma cauchySeq_ckDist_of_cauchySeq {u : ℕ → SmoothCircleDiff} (hu : CauchySeq u)
    (k : ℕ) : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ckDist k (u m) (u n) < ε := by
  intro ε hε; rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (min (ε / (1 + ε)) (1 / 2) / (2 : ℝ) ^ (k + 1)) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := hN m hm n hn; rw [dist_eq_cInftyDist] at h1
  exact (ckDist_mono (Nat.le_succ k) (u m) (u n)).trans_lt (ckDist_succ_lt_of_cInftyDist_lt hε h1)

private noncomputable def trackedLift (u : ℕ → SmoothCircleDiff) (N₀ n : ℕ) (x : ℝ) : ℝ :=
  (u n).normalizedLift x +
    (circleNearestLift ((u N₀).normalizedLift 0) (u n 0) - (u n).normalizedLift 0)

private lemma trackedLift_props (u : ℕ → SmoothCircleDiff) (N₀ n : ℕ) :
    ContDiff ℝ ∞ (trackedLift u N₀ n) ∧
      (∀ x : ℝ, u n (x : UnitAddCircle) = (trackedLift u N₀ n x : UnitAddCircle)) ∧
      (∀ x : ℝ, trackedLift u N₀ n (x + 1) = trackedLift u N₀ n x + 1) := by
  have hcoe : ((circleNearestLift ((u N₀).normalizedLift 0) (u n 0) -
      (u n).normalizedLift 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_circleNearestLift, (u n).coe_normalizedLift 0, AddCircle.coe_zero,
      sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  have heq : trackedLift u N₀ n = fun x ↦ (u n).normalizedLift x + (k : ℝ) := by
    ext x; dsimp only [trackedLift]
    have hk' : (k : ℝ) = circleNearestLift ((u N₀).normalizedLift 0) (u n 0) -
        (u n).normalizedLift 0 := by simpa using hk
    linarith
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [heq]; exact (u n).contDiff_normalizedLift.add contDiff_const
  · have hk0 : ((k : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by ring⟩
    rw [heq, AddCircle.coe_add, (u n).coe_normalizedLift x, hk0, add_zero]
  · rw [heq]; dsimp only; rw [(u n).normalizedLift_add_one x]; ring

private lemma abs_trackedLift_sub_le_c0Dist {u : ℕ → SmoothCircleDiff} {N₀ m n : ℕ}
    (hm : c0Dist (u m) (u N₀) < 1 / 4) (hn : c0Dist (u n) (u N₀) < 1 / 4)
    (hmn : c0Dist (u m) (u n) < 1 / 4) (x : ℝ) :
    |trackedLift u N₀ m x - trackedLift u N₀ n x| ≤ c0Dist (u m) (u n) := by
  let d : ℝ → ℝ := fun t ↦ trackedLift u N₀ m t - trackedLift u N₀ n t
  have hd0 : |d 0| < 1 / 4 := by
    have hm0 : dist (u m 0) (((u N₀).normalizedLift 0 : ℝ) : UnitAddCircle) < 1 / 4 := by
      rw [(u N₀).coe_normalizedLift 0]; exact (dist_le_c0Dist (u m) (u N₀) 0).trans_lt hm
    have hn0 : dist (u n 0) (((u N₀).normalizedLift 0 : ℝ) : UnitAddCircle) < 1 / 4 := by
      rw [(u N₀).coe_normalizedLift 0]; exact (dist_le_c0Dist (u n) (u N₀) 0).trans_lt hn
    have hrew : d 0 = circleNearestLift ((u N₀).normalizedLift 0) (u m 0) -
        circleNearestLift ((u N₀).normalizedLift 0) (u n 0) := by dsimp only [d, trackedLift]; ring
    rw [hrew, ← Real.dist_eq, dist_circleNearestLift_eq_dist hm0 hn0]
    exact (dist_le_c0Dist (u m) (u n) 0).trans_lt hmn
  have hd_coe : ∀ t : ℝ, (d t : UnitAddCircle) =
      u m (t : UnitAddCircle) - u n (t : UnitAddCircle) := fun t ↦ by
    dsimp only [d]
    rw [AddCircle.coe_sub, ← (trackedLift_props u N₀ m).2.1 t, ← (trackedLift_props u N₀ n).2.1 t]
  have hd_norm : ∀ t : ℝ, ‖(d t : UnitAddCircle)‖ < 1 / 4 := fun t ↦ by
    rw [hd_coe t, ← dist_eq_norm]
    exact (dist_le_c0Dist (u m) (u n) (t : UnitAddCircle)).trans_lt hmn
  have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 :=
    ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)).trans (by norm_num)
  have hd_lt_half : |d x| ≤ 1 / 2 := by
    by_contra! hgt
    have hcont : Continuous d :=
      (trackedLift_props u N₀ m).1.continuous.sub (trackedLift_props u N₀ n).1.continuous
    rcases lt_trichotomy (d x) 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg] at hgt
      have hx_le : d x ≤ -(1 / 2) := by linarith
      have h0_ge : -(1 / 2) ≤ d 0 := by linarith [(abs_lt.mp hd0).1]
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn (a := x) (b := 0)
        (by rw [uIcc_of_le (hx_le.trans h0_ge)]; exact ⟨hx_le, h0_ge⟩)
      have hnt := hd_norm t; rw [ht, AddCircle.coe_neg, norm_neg, hhalf] at hnt; linarith
    · rw [hzero, abs_zero] at hgt; linarith
    · rw [abs_of_pos hpos] at hgt
      have h0_le : d 0 ≤ 1 / 2 := by linarith [(abs_lt.mp hd0).2]
      have hx_ge : 1 / 2 ≤ d x := by linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn (a := 0) (b := x)
        (by rw [uIcc_of_le (h0_le.trans hx_ge)]; exact ⟨h0_le, hx_ge⟩)
      have hnt := hd_norm t; rw [ht, hhalf] at hnt; linarith
  calc |d x| = dist (d x) 0 := by rw [Real.dist_eq, sub_zero]
    _ = dist ((d x : UnitAddCircle)) ((0 : ℝ) : UnitAddCircle) :=
        (UnitAddCircle.dist_coe_eq_dist_of_le_half (by simpa [Real.dist_eq] using hd_lt_half)).symm
    _ = dist (u m (x : UnitAddCircle)) (u n (x : UnitAddCircle)) := by
        rw [hd_coe x, AddCircle.coe_zero, dist_zero_right, dist_eq_norm]
    _ ≤ c0Dist (u m) (u n) := dist_le_c0Dist (u m) (u n) (x : UnitAddCircle)

private lemma exists_limit_lift {u : ℕ → SmoothCircleDiff} (hu : CauchySeq u) :
    ∃ (N₀ : ℕ) (F : ℝ → ℝ), ContDiff ℝ ∞ F ∧ (∀ x : ℝ, F (x + 1) = F x + 1) ∧
      TendstoUniformly (trackedLift u N₀) F atTop ∧
      ∀ i : ℕ, 1 ≤ i → TendstoUniformly (fun n ↦ iteratedDeriv i (trackedLift u N₀ n))
        (iteratedDeriv i F) atTop := by
  obtain ⟨N₀, hN₀⟩ := cauchySeq_ckDist_of_cauchySeq hu 0 (1 / 4) (by norm_num)
  let Fseq : ℕ → ℝ → ℝ := trackedLift u N₀
  have h_unif_cauchy : ∀ i : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ,
      dist (iteratedDeriv i (Fseq m) x) (iteratedDeriv i (Fseq n) x) < ε := by
    intro i ε hε
    cases i with
    | zero =>
      obtain ⟨N₁, hN₁⟩ := cauchySeq_ckDist_of_cauchySeq hu 0 ε hε
      refine ⟨max N₀ N₁, fun m hm n hn x ↦ ?_⟩
      rw [iteratedDeriv_zero, iteratedDeriv_zero, Real.dist_eq]
      have h0_lt : ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → c0Dist (u a) (u b) < 1 / 4 := fun a b ha hb ↦
        (c0Dist_le_ckDiffSeminorm 0 (u a) (u b)).trans_lt
          ((ckDiffSeminorm_le_ckDist 0 (u a) (u b)).trans_lt (hN₀ a ha b hb))
      exact (abs_trackedLift_sub_le_c0Dist (h0_lt m N₀ (le_of_max_le_left hm) le_rfl)
        (h0_lt n N₀ (le_of_max_le_left hn) le_rfl)
        (h0_lt m n (le_of_max_le_left hm) (le_of_max_le_left hn)) x).trans_lt
        ((c0Dist_le_ckDiffSeminorm 0 (u m) (u n)).trans_lt
          ((ckDiffSeminorm_le_ckDist 0 (u m) (u n)).trans_lt
            (hN₁ m (le_of_max_le_right hm) n (le_of_max_le_right hn))))
    | succ i =>
      obtain ⟨N₁, hN₁⟩ := cauchySeq_ckDist_of_cauchySeq hu (i + 1) ε hε
      refine ⟨N₁, fun m hm n hn x ↦ ?_⟩
      rw [Real.dist_eq,
        ← circleIteratedDeriv_coe_eq_of_lift (Nat.succ_pos i)
          (trackedLift_props u N₀ m).1.continuous (trackedLift_props u N₀ m).2.1 x,
        ← circleIteratedDeriv_coe_eq_of_lift (Nat.succ_pos i)
          (trackedLift_props u N₀ n).1.continuous (trackedLift_props u N₀ n).2.1 x]
      exact (abs_circleIteratedDeriv_sub_le_ckDiffSeminorm (Nat.succ_pos i) le_rfl (u m) (u n)
          (x : UnitAddCircle)).trans_lt
        ((ckDiffSeminorm_le_ckDist (i + 1) (u m) (u n)).trans_lt (hN₁ m hm n hn))
  let g : ℕ → ℝ → ℝ := fun i x ↦ limUnder atTop (fun n ↦ iteratedDeriv i (Fseq n) x)
  have hg_unif : ∀ i : ℕ, TendstoUniformly (fun n ↦ iteratedDeriv i (Fseq n)) (g i) atTop := by
    intro i; rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := h_unif_cauchy i (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have hpt_lim : Tendsto (fun m ↦ iteratedDeriv i (Fseq m) x) atTop (𝓝 (g i x)) :=
      (Metric.cauchySeq_iff.mpr fun δ hδ ↦ let ⟨M, hM⟩ := h_unif_cauchy i δ hδ
        ⟨M, fun a ha b hb ↦ hM a ha b hb x⟩).tendsto_limUnder
    have hle : dist (g i x) (iteratedDeriv i (Fseq n) x) ≤ ε / 2 :=
      le_of_tendsto (hpt_lim.dist tendsto_const_nhds)
        (eventually_ge_atTop N |>.mono fun m hm ↦ (hN m hm n hn x).le)
    linarith [half_lt_self hε]
  have hg_deriv : ∀ i : ℕ, ∀ x : ℝ, HasDerivAt (g i) (g (i + 1) x) x := fun i x ↦
    hasDerivAt_of_tendstoUniformly (hg_unif (i + 1)) (Eventually.of_forall fun n y ↦ by
      rw [iteratedDeriv_succ]
      exact (((trackedLift_props u N₀ n).1.differentiable_iteratedDeriv i
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top i))) y).hasDerivAt)
      (fun y ↦ (hg_unif i).tendsto_at y) x
  have hg_iter : ∀ i : ℕ, iteratedDeriv i (g 0) = g i := fun i ↦ by
    induction i with
    | zero => exact iteratedDeriv_zero
    | succ i ih => rw [iteratedDeriv_succ, ih]; ext x; exact (hg_deriv i x).deriv
  have hg_smooth : ContDiff ℝ ∞ (g 0) := by
    rw [contDiff_infty]
    intro k
    have hk : ∀ i : ℕ, ContDiff ℝ k (g i) := by
      induction k with
      | zero =>
        intro i; rw [Nat.cast_zero, contDiff_zero]
        exact continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv i x).differentiableAt.continuousAt
      | succ k ih =>
        intro i; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hg_deriv i x).differentiableAt, by simp, ?_⟩
        rw [show deriv (g i) = g (i + 1) from funext fun x ↦ (hg_deriv i x).deriv]
        exact ih (i + 1)
    exact hk 0
  have hg_per : ∀ x : ℝ, g 0 (x + 1) = g 0 x + 1 := fun x ↦ by
    have h1 : Tendsto (fun n ↦ Fseq n (x + 1)) atTop (𝓝 (g 0 (x + 1))) := by
      simpa using (hg_unif 0).tendsto_at (x + 1)
    have h2 : Tendsto (fun n ↦ Fseq n x + 1) atTop (𝓝 (g 0 x + 1)) := by
      simpa using ((hg_unif 0).tendsto_at x).add_const (1 : ℝ)
    rw [show (fun n ↦ Fseq n (x + 1)) = (fun n ↦ Fseq n x + 1) from
      funext fun n ↦ (trackedLift_props u N₀ n).2.2 x] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨N₀, g 0, hg_smooth, hg_per, by simpa using hg_unif 0, fun i _ ↦ ?_⟩
  rw [hg_iter i]; exact hg_unif i

private lemma tendsto_ckDiffSeminorm_of_limit_lift {v : ℕ → SmoothCircleDiff}
    {g : SmoothCircleDiff} {N₀ : ℕ} {F : ℝ → ℝ} (hFs : ContDiff ℝ ∞ F)
    (hFlift : ∀ x : ℝ, g (x : UnitAddCircle) = (F x : UnitAddCircle))
    (hF0 : TendstoUniformly (trackedLift v N₀) F atTop)
    (hFi : ∀ i : ℕ, 1 ≤ i → TendstoUniformly (fun n ↦ iteratedDeriv i (trackedLift v N₀ n))
      (iteratedDeriv i F) atTop) (k : ℕ) :
    Tendsto (fun n ↦ ckDiffSeminorm k (v n) g) atTop (𝓝 0) := by
  have hc0 : Tendsto (fun n ↦ c0Dist (v n) g) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hF0 (ε / 2) (half_pos hε))
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (c0Dist_nonneg (v n) g)]
    refine (c0Dist_le_iff.mpr fun z ↦ ?_).trans_lt (half_lt_self hε)
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [(trackedLift_props v N₀ n).2.1 x, hFlift x, dist_eq_norm, ← AddCircle.coe_sub]
    refine (UnitAddCircle.norm_coe_le_abs_add_int _ 0).trans ?_
    rw [Int.cast_zero, add_zero, abs_sub_comm]; simpa [Real.dist_eq] using (hM n hn x).le
  induction k with
  | zero => simpa using hc0
  | succ k ih =>
    have hdk1 : Tendsto (fun n ↦ circleDerivDist (k + 1) (v n) g) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp (hFi (k + 1) (Nat.succ_pos k)) (ε / 2) (half_pos hε))
      refine ⟨M, fun n hn ↦ ?_⟩
      have hnn : 0 ≤ circleDerivDist (k + 1) (v n) g := (abs_nonneg _).trans
        (le_csSup (isCompact_range (cont_derivDiff (k + 1) (v n) g)).bddAbove ⟨0, rfl⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      refine ((sSup_unitAddCircle_le_iff (cont_derivDiff (k + 1) (v n) g)).mpr fun z ↦ ?_).trans_lt
        (half_lt_self hε)
      induction z using QuotientAddGroup.induction_on with | H x =>
      rw [circleIteratedDeriv_coe_eq_of_lift (Nat.succ_pos k)
            (trackedLift_props v N₀ n).1.continuous (trackedLift_props v N₀ n).2.1 x,
          circleIteratedDeriv_coe_eq_of_lift (Nat.succ_pos k) hFs.continuous hFlift x, abs_sub_comm]
      simpa [Real.dist_eq] using (hM n hn x).le
    exact squeeze_zero (fun n ↦ ckDiffSeminorm_nonneg (k + 1) (v n) g)
      (fun n ↦ ckDiffSeminorm_succ_le k (v n) g) (by simpa only [add_zero] using ih.add hdk1)

private lemma limit_comp_coe {a b : ℕ → SmoothCircleDiff} {N₁ N₂ : ℕ} {F G : ℝ → ℝ}
    (hFs : ContDiff ℝ ∞ F) (hF0 : TendstoUniformly (trackedLift a N₁) F atTop)
    (hG0 : TendstoUniformly (trackedLift b N₂) G atTop)
    (hab : ∀ n : ℕ, ∀ x : UnitAddCircle, a n (b n x) = x) (y : ℝ) :
    ((F (G y) : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
  have h1 : Tendsto (fun n ↦ ((trackedLift a N₁ n (trackedLift b N₂ n y) : ℝ) : UnitAddCircle))
      atTop (𝓝 ((F (G y) : ℝ) : UnitAddCircle)) :=
    (continuous_quotient_mk'.tendsto _).comp
      (hF0.tendsto_comp hFs.continuous.continuousAt (hG0.tendsto_at y))
  have heq : (fun n ↦ ((trackedLift a N₁ n (trackedLift b N₂ n y) : ℝ) : UnitAddCircle)) =
      fun _ ↦ (y : UnitAddCircle) := funext fun n ↦ by
    rw [← (trackedLift_props a N₁ n).2.1, ← (trackedLift_props b N₂ n).2.1]
    exact hab n (y : UnitAddCircle)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- `SmoothCircleDiff` is complete under the Fréchet $C^\infty$ metric `cInftyDist`. -/
instance SmoothCircleDiff.instCompleteSpace : CompleteSpace SmoothCircleDiff :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu_inv : CauchySeq (fun n ↦ (u n)⁻¹) := by
      rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by simpa [dist_eq_cInftyDist] using hN m hm n hn⟩
    obtain ⟨N₁, F, hFs, hFper, hF0, hFi⟩ := exists_limit_lift hu
    obtain ⟨N₂, G, hGs, _, hG0, hGi⟩ := exists_limit_lift hu_inv
    have hFG_coe : ∀ y : ℝ, ((F (G y) : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
      limit_comp_coe hFs hF0 hG0 fun n x ↦ (u n).toHomeomorph.apply_symm_apply x
    have hGF_coe : ∀ x : ℝ, ((G (F x) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
      limit_comp_coe hGs hG0 hF0 fun n x ↦ (u n).toHomeomorph.symm_apply_apply x
    obtain ⟨m₂, hm₂⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
      ((hGs.comp hFs).continuous.sub continuous_id) fun x ↦ by
        change ((G (F x) - x : ℝ) : UnitAddCircle) = 0
        rw [AddCircle.coe_sub, sub_eq_zero]; exact hGF_coe x
    have hFdiff : Differentiable ℝ F :=
      hFs.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hGdiff : Differentiable ℝ G :=
      hGs.differentiable (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    have hderiv_ne : ∀ x : ℝ, deriv F x ≠ 0 := fun x h0 ↦ by
      have hd1 : deriv (G ∘ F) x = 1 := by
        have heq : G ∘ F = fun t ↦ t + (m₂ : ℝ) := funext fun t ↦ by
          have ht := hm₂ t; dsimp [Pi.sub_apply, Function.comp_apply, id_eq] at ht ⊢; linarith
        rw [heq, deriv_add_const, deriv_id'']
      have hd2 : deriv (G ∘ F) x = deriv G (F x) * deriv F x :=
        deriv_comp x (hGdiff (F x)) (hFdiff x)
      rw [hd2, h0, mul_zero] at hd1; exact zero_ne_one hd1
    have hFpos : ∀ x : ℝ, 0 < deriv F x := by
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope F zero_lt_one
        hFs.continuous.continuousOn hFdiff.differentiableOn
      have hF1 : F 1 - F 0 = 1 := by simpa using sub_eq_iff_eq_add'.mpr (hFper 0)
      rw [hF1, sub_zero, div_one] at hc
      intro x; by_contra! hle
      have hlt : deriv F x < 0 := lt_of_le_of_ne hle (hderiv_ne x)
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc
        (hFs.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).continuousOn
        (a := x) (b := c) (by rw [uIcc_of_le (by linarith)]; exact ⟨hlt.le, by linarith⟩)
      exact hderiv_ne t ht
    let f : SmoothCircleDiff := SmoothCircleDiff.ofSmoothLift F hFs hFper hFpos
    have hflift : ∀ x : ℝ, f (x : UnitAddCircle) = (F x : UnitAddCircle) :=
      fun x ↦ SmoothCircleDiff.ofSmoothLift_coe F hFs hFper hFpos x
    have hfinvlift : ∀ y : ℝ, f⁻¹ (y : UnitAddCircle) = (G y : UnitAddCircle) := fun y ↦ by
      apply f.injective
      change (f * f⁻¹) (y : UnitAddCircle) = f (G y : UnitAddCircle)
      rw [mul_inv_cancel, SmoothCircleDiff.one_apply, hflift (G y), hFG_coe y]
    refine ⟨f, tendsto_iff_forall_ckDist_tendsto.mpr fun k ↦ ?_⟩
    simpa [ckDist_def] using (tendsto_ckDiffSeminorm_of_limit_lift hFs hflift hF0 hFi k).max
      (tendsto_ckDiffSeminorm_of_limit_lift hGs hfinvlift hG0 hGi k)

/-- `SmoothCircleDiff` is a Polish space under its Fréchet $C^\infty$ metric. -/
instance SmoothCircleDiff.instPolishSpace : PolishSpace SmoothCircleDiff := ⟨⟩

end PolishStructure

section ChainRuleAndConjugacyBounds

private lemma abs_iteratedDeriv_comp_le {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {i : ℕ} (hi : 1 ≤ i) {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg1 : 1 ≤ Mg)
    (hFb : ∀ m : ℕ, 1 ≤ m → m ≤ i → ∀ y : ℝ, |iteratedDeriv m F y| ≤ Mf)
    (hGb : ∀ j : ℕ, 1 ≤ j → j ≤ i → ∀ x : ℝ, |iteratedDeriv j G x| ≤ Mg) (x : ℝ) :
    |iteratedDeriv i (F ∘ G) x| ≤
      (Fintype.card (OrderedFinpartition i) : ℝ) * Mf * Mg ^ i := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hF.contDiffAt hG.contDiffAt
    (WithTop.coe_le_coe.mpr le_top)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : OrderedFinpartition i,
          |iteratedDeriv c.length F (G x) * ∏ j : Fin c.length, iteratedDeriv (c.partSize j) G x|
      ≤ ∑ _c : OrderedFinpartition i, Mf * Mg ^ i := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have h1 : |iteratedDeriv c.length F (G x)| ≤ Mf :=
          hFb c.length (c.length_pos hi) c.length_le (G x)
        have h2 : ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) G x| ≤ Mg ^ i := by
          calc ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) G x|
              ≤ ∏ _j : Fin c.length, Mg :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
                  hGb (c.partSize j) (c.partSize_pos j) (c.partSize_le j) x
            _ = Mg ^ c.length := by simp
            _ ≤ Mg ^ i := pow_le_pow_right₀ hMg1 c.length_le
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMf
    _ = (Fintype.card (OrderedFinpartition i) : ℝ) * Mf * Mg ^ i := by simp [mul_assoc]

/-- Quantitative $C^k$ composition bound $\|f \circ g\|_k \le C_k \|f\|_k \|g\|_k^k$ for
orientation-preserving $C^\infty$ circle diffeomorphisms. -/
theorem exists_ckNorm_comp_le (k : ℕ) :
    ∃ C > 0, ∀ f g : SmoothCircleDiff, ckNorm k (f * g) ≤ C * ckNorm k f * (ckNorm k g) ^ k := by
  cases k with
  | zero => exact ⟨1, zero_lt_one, fun f g ↦ by simp⟩
  | succ k =>
    let C : ℝ := 1 + ∑ i ∈ Finset.Icc 1 (k + 1), (Fintype.card (OrderedFinpartition i) : ℝ)
    have hC_ge_one : 1 ≤ C := by
      dsimp only [C]
      linarith [Finset.sum_nonneg (s := Finset.Icc 1 (k + 1))
        (f := fun i ↦ (Fintype.card (OrderedFinpartition i) : ℝ)) fun _ _ ↦ Nat.cast_nonneg _]
    refine ⟨C, zero_lt_one.trans_le hC_ge_one, fun f g ↦ ?_⟩
    have hMf1 : 1 ≤ ckNorm (k + 1) f := one_le_ckNorm (Nat.succ_pos k) f
    have hMg1 : 1 ≤ ckNorm (k + 1) g := one_le_ckNorm (Nat.succ_pos k) g
    have hfg_lift : ∀ x : ℝ, (f * g) (x : UnitAddCircle) =
        ((f.normalizedLift ∘ g.normalizedLift) x : UnitAddCircle) := fun x ↦ by
      rw [SmoothCircleDiff.mul_apply, Function.comp_apply, ← g.coe_normalizedLift x,
        ← f.coe_normalizedLift (g.normalizedLift x)]
    rw [ckNorm_le_iff]
    refine ⟨?_, fun i hi1 hik z ↦ ?_⟩
    · have h1 : (1 / 2 : ℝ) ≤ 1 * 1 * 1 ^ (k + 1) := by norm_num
      exact h1.trans (mul_le_mul
        (mul_le_mul hC_ge_one hMf1 zero_le_one (zero_le_one.trans hC_ge_one))
        (pow_le_pow_left₀ zero_le_one hMg1 _) (by positivity) (by positivity))
    · induction z using QuotientAddGroup.induction_on with | H x =>
      rw [circleIteratedDeriv_coe_eq_of_lift hi1
        (f.contDiff_normalizedLift.comp g.contDiff_normalizedLift).continuous hfg_lift x]
      have hb := abs_iteratedDeriv_comp_le f.contDiff_normalizedLift g.contDiff_normalizedLift hi1
        (zero_le_one.trans hMf1) hMg1
        (fun m hm1 hmi y ↦ by
          rw [← circleIteratedDeriv_coe hm1 f y]
          exact abs_circleIteratedDeriv_le_ckNorm hm1 (hmi.trans hik) f (y : UnitAddCircle))
        (fun j hj1 hji y ↦ by
          rw [← circleIteratedDeriv_coe hj1 g y]
          exact abs_circleIteratedDeriv_le_ckNorm hj1 (hji.trans hik) g (y : UnitAddCircle)) x
      have hcard : (Fintype.card (OrderedFinpartition i) : ℝ) ≤ C := by
        dsimp only [C]
        linarith [Finset.single_le_sum (s := Finset.Icc 1 (k + 1))
          (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hi1, hik⟩)]
      exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hMf1))
        (pow_le_pow_right₀ hMg1 hik) (by positivity) (by positivity))

private lemma abs_iteratedDeriv_sub_shift_le {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (m : ℕ)
    {M : ℝ} (hMb : ∀ y : ℝ, |iteratedDeriv (m + 1) H y| ≤ M) (u α β : ℝ) :
    |iteratedDeriv m H (u + α) - iteratedDeriv m H (u + β)| ≤ M * |α - β| := by
  have hdiff : Differentiable ℝ (iteratedDeriv m H) :=
    hH.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
  have hbound : ∀ y ∈ uIcc (u + β) (u + α), ‖deriv (iteratedDeriv m H) y‖ ≤ M := fun y _ ↦ by
    rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hMb y
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hdiff y) hbound (convex_uIcc (u + β) (u + α)) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (iteratedDeriv m H (u + β)),
    abs_sub_comm (u + β), show (u + α) - (u + β) = α - β by ring] at hmvt
  exact hmvt

private lemma ckDiffSeminorm_conj_rot_le {k : ℕ} {C : ℝ} (hC1 : 1 ≤ C)
    (hCcard : ∀ i : ℕ, 1 ≤ i → i ≤ k → (Fintype.card (OrderedFinpartition i) : ℝ) ≤ C)
    (h : SmoothCircleDiff) (α β : ℝ) :
    ckDiffSeminorm k (h * SmoothCircleDiff.rot α * h⁻¹) (h * SmoothCircleDiff.rot β * h⁻¹) ≤
      C * (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by
  let H : ℝ → ℝ := h.normalizedLift; let G : ℝ → ℝ := h⁻¹.normalizedLift
  have hH : ContDiff ℝ ∞ H := h.contDiff_normalizedLift
  have hG : ContDiff ℝ ∞ G := h⁻¹.contDiff_normalizedLift
  have hS1 : 1 ≤ symmCkNorm (k + 1) h := one_le_symmCkNorm (Nat.succ_pos k) h
  have hconj_lift : ∀ γ : ℝ, ∀ x : ℝ,
      (h * SmoothCircleDiff.rot γ * h⁻¹) (x : UnitAddCircle) =
        ((H ∘ fun t ↦ G t + γ) x : UnitAddCircle) := fun γ x ↦ by
    rw [SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply, Function.comp_apply,
      ← h⁻¹.coe_normalizedLift x, SmoothCircleDiff.rot_coe, ← h.coe_normalizedLift (G x + γ)]
  rw [ckDiffSeminorm_le_iff]
  refine ⟨?_, fun i hi1 hik z ↦ ?_⟩
  · rw [c0Dist_le_iff]; intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [hconj_lift α x, hconj_lift β x, dist_eq_norm, ← AddCircle.coe_sub]
    have h0 := abs_iteratedDeriv_sub_shift_le hH 0 (fun y ↦ by
      rw [← circleIteratedDeriv_coe le_rfl h y]
      exact (abs_circleIteratedDeriv_le_ckNorm le_rfl (Nat.succ_pos k) h (y : UnitAddCircle)).trans
        (ckNorm_le_symmCkNorm (k + 1) h)) (G x) α β
    simp only [iteratedDeriv_zero] at h0
    have hpow1 : symmCkNorm (k + 1) h ≤ symmCkNorm (k + 1) h ^ (k + 1) :=
      le_self_pow₀ hS1 (Nat.succ_ne_zero k)
    calc ‖(((H ∘ fun t ↦ G t + α) x - (H ∘ fun t ↦ G t + β) x : ℝ) : UnitAddCircle)‖
        ≤ |H (G x + α) - H (G x + β)| := by
          simpa [Function.comp_apply] using
            UnitAddCircle.norm_coe_le_abs_add_int (H (G x + α) - H (G x + β)) 0
      _ ≤ symmCkNorm (k + 1) h * |α - β| := h0
      _ ≤ C * (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC1 hpow1 (zero_le_one.trans hS1)
            (zero_le_one.trans hC1) |>.trans_eq' (one_mul _)) (abs_nonneg _)
  · induction z using QuotientAddGroup.induction_on with | H x =>
    rw [circleIteratedDeriv_coe_eq_of_lift hi1
          (hH.comp (hG.add contDiff_const)).continuous (hconj_lift α) x,
        circleIteratedDeriv_coe_eq_of_lift hi1
          (hH.comp (hG.add contDiff_const)).continuous (hconj_lift β) x,
        iteratedDeriv_comp_eq_sum_orderedFinpartition hH.contDiffAt
          (hG.add contDiff_const).contDiffAt (WithTop.coe_le_coe.mpr le_top),
        iteratedDeriv_comp_eq_sum_orderedFinpartition hH.contDiffAt
          (hG.add contDiff_const).contDiffAt (WithTop.coe_le_coe.mpr le_top),
        ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c : OrderedFinpartition i,
            |iteratedDeriv c.length H (G x + α) *
                ∏ j : Fin c.length, iteratedDeriv (c.partSize j) (fun t ↦ G t + α) x -
              iteratedDeriv c.length H (G x + β) *
                ∏ j : Fin c.length, iteratedDeriv (c.partSize j) (fun t ↦ G t + β) x|
        ≤ ∑ _c : OrderedFinpartition i, (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hprod_eq : ∀ γ : ℝ,
              (∏ j : Fin c.length, iteratedDeriv (c.partSize j) (fun t ↦ G t + γ) x) =
                ∏ j : Fin c.length, iteratedDeriv (c.partSize j) G x := fun γ ↦
            Finset.prod_congr rfl fun j _ ↦
              congrFun (iteratedDeriv_add_const_of_pos G γ (c.partSize_pos j)) x
          rw [hprod_eq α, hprod_eq β, ← sub_mul, abs_mul, Finset.abs_prod]
          have hmvt := abs_iteratedDeriv_sub_shift_le hH c.length (fun y ↦ by
            rw [← circleIteratedDeriv_coe (Nat.succ_pos c.length) h y]
            exact (abs_circleIteratedDeriv_le_ckNorm (Nat.succ_pos c.length)
              (Nat.succ_le_succ (c.length_le.trans hik)) h (y : UnitAddCircle)).trans
              (ckNorm_le_symmCkNorm (k + 1) h)) (G x) α β
          have hprod_le : ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) G x| ≤
              symmCkNorm (k + 1) h ^ k := by
            calc ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) G x|
                ≤ ∏ _j : Fin c.length, symmCkNorm (k + 1) h :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                    rw [← circleIteratedDeriv_coe (c.partSize_pos j) h⁻¹ x]
                    exact (abs_circleIteratedDeriv_le_ckNorm (c.partSize_pos j)
                      ((c.partSize_le j).trans (hik.trans (Nat.le_succ k))) h⁻¹
                      (x : UnitAddCircle)).trans (ckNorm_inv_le_symmCkNorm (k + 1) h)
              _ = symmCkNorm (k + 1) h ^ c.length := by simp
              _ ≤ symmCkNorm (k + 1) h ^ k := pow_le_pow_right₀ hS1 (c.length_le.trans hik)
          calc |iteratedDeriv c.length H (G x + α) - iteratedDeriv c.length H (G x + β)| *
                  ∏ j : Fin c.length, |iteratedDeriv (c.partSize j) G x|
              ≤ (symmCkNorm (k + 1) h * |α - β|) * symmCkNorm (k + 1) h ^ k :=
                mul_le_mul hmvt hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            _ = (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by rw [pow_succ']; ring
      _ = (Fintype.card (OrderedFinpartition i) : ℝ) *
            ((symmCkNorm (k + 1) h) ^ (k + 1) * |α - β|) := by simp
      _ ≤ C * (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by
          rw [mul_assoc C]
          exact mul_le_mul_of_nonneg_right (hCcard i hi1 hik) (by positivity)

/-- Fayad--Saprykina conjugacy rotation perturbation bound (Fayad--Saprykina 2005, Lemma 5.6):
for every $k \in \mathbb{N}$ there exists $C_k > 0$ (with $C_0 = 1$) such that for every
$h \in \mathrm{Diff}_+^\infty(\mathbb{S})$ and $\alpha, \beta \in \mathbb{R}$,
$d_k(h R_\alpha h^{-1}, h R_\beta h^{-1}) \le C_k \vertiii{h}_{k+1}^{k+1} |\alpha - \beta|$. -/
theorem exists_ckDist_conj_rot_le (k : ℕ) :
    ∃ C > 0, (k = 0 → C = 1) ∧ ∀ (h : SmoothCircleDiff) (α β : ℝ),
      ckDist k (h * SmoothCircleDiff.rot α * h⁻¹) (h * SmoothCircleDiff.rot β * h⁻¹) ≤
        C * (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by
  let C : ℝ := if k = 0 then 1 else
    1 + ∑ i ∈ Finset.Icc 1 k, (Fintype.card (OrderedFinpartition i) : ℝ)
  have hC1 : 1 ≤ C := by
    dsimp only [C]; split_ifs
    · exact le_rfl
    · linarith [Finset.sum_nonneg (s := Finset.Icc 1 k)
        (f := fun i ↦ (Fintype.card (OrderedFinpartition i) : ℝ)) fun _ _ ↦ Nat.cast_nonneg _]
  have hCcard : ∀ i : ℕ, 1 ≤ i → i ≤ k → (Fintype.card (OrderedFinpartition i) : ℝ) ≤ C := by
    intro i hi1 hik; have hk0 : k ≠ 0 := by omega
    dsimp only [C]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    linarith [Finset.single_le_sum (s := Finset.Icc 1 k)
      (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hi1, hik⟩)]
  refine ⟨C, zero_lt_one.trans_le hC1, fun hk0 ↦ by simp [C, hk0], fun h α β ↦ ?_⟩
  have hfwd := ckDiffSeminorm_conj_rot_le hC1 hCcard h α β
  have hbwd_raw := ckDiffSeminorm_conj_rot_le hC1 hCcard h (-α) (-β)
  have hinv_eq : ∀ γ : ℝ, (h * SmoothCircleDiff.rot γ * h⁻¹)⁻¹ =
      h * SmoothCircleDiff.rot (-γ) * h⁻¹ := fun γ ↦ by
    rw [SmoothCircleDiff.rot_neg, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have habs : |-α - -β| = |α - β| := by rw [neg_sub_neg, abs_sub_comm]
  rw [← hinv_eq α, ← hinv_eq β, habs] at hbwd_raw
  exact max_le hfwd hbwd_raw

end ChainRuleAndConjugacyBounds

end Dynamics

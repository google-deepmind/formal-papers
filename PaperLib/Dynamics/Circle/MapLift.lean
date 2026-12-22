module

public import PaperLib.Dynamics.Circle.OrderCocycle
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

import TauCeti.Topology.Instances.AddCircle.Coe
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Circle Map Lifts, Topological Degree, and Rotation Number Rationality

Continuous lifts, topological degree, rigid rotations, and Poincaré rotation numbers for maps of
the additive unit circle $\mathbb{S} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`):
- Quotient-norm and small-diameter distance characterizations on `UnitAddCircle`, centered nearest
  lifts (`Dynamics.circleNearestLift`), and circle maps induced by monotone degree-one lifts
  (`CircleDeg1Lift.toCircle`, `CircleDeg1Lift.toHomeomorphOfBijective`).
- Continuous lifts (`Dynamics.IsCircleMapLift`, `Dynamics.circleMapLift`), degree-one lifts
  (`Dynamics.IsCircleDeg1MapLift`), and integer lift/map degrees (`Dynamics.circleLiftDegree`,
  `Dynamics.circleMapDegree`) with uniqueness, integer equivariance, and multiplicativity under
  composition and iteration.
- Rigid rotations (`Dynamics.circleRotation`), rationality of `CircleDeg1Lift.translationNumber`
  versus periodic points, degree-one forcing for periodic-point-free circle maps, bijective
  degree-one lifts (`Dynamics.IsOrientationPreservingCircleHomeo.lift`), and Poincaré rotation
  numbers $\rho(f) \in [0, 1)$ (`Dynamics.circleRotationNumber`).

## Main declarations
- `Dynamics.circleNearestLift`, `CircleDeg1Lift.toCircle`,
  `CircleDeg1Lift.toHomeomorphOfBijective`: centered nearest lifts and induced circle maps.
- `Dynamics.IsCircleMapLift`, `Dynamics.circleMapLift`, `Dynamics.IsCircleDeg1MapLift`,
  `Dynamics.circleLiftDegree`, `Dynamics.circleMapDegree`: continuous lifts and topological degree.
- `Dynamics.circleRotation`,
  `CircleDeg1Lift.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber`,
  `CircleDeg1Lift.irrational_translationNumber_of_periodicPts_eq_empty`,
  `Dynamics.circleMapDegree_eq_one_of_periodicPts_eq_empty`: rigid rotations, rational translation
  numbers, and periodic-point-free degree forcing.
- `CircleDeg1Lift.isOrientationPreservingCircleHomeo_toCircle`,
  `Dynamics.IsOrientationPreservingCircleHomeo.lift`,
  `Dynamics.isOrientationPreservingCircleHomeo_iff_exists_bijective`,
  `Dynamics.circleRotationNumber`: bijective degree-one lifts and Poincaré rotation numbers.
-/

@[expose] public section

namespace UnitAddCircle

/-- For every $x \in \mathbb{R}$ and $k \in \mathbb{Z}$, $\|(x : \mathbb{S})\| \le |x + k|$. -/
theorem norm_coe_le_abs_add_int (x : ℝ) (k : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x + k| := by
  rw [UnitAddCircle.norm_eq]
  simpa [sub_neg_eq_add] using round_le x (-k)

/-- On `UnitAddCircle`, $\|(x : \mathbb{S})\| < \varepsilon$ iff $\exists k \in \mathbb{Z}$ with
$|x + k| < \varepsilon$. -/
theorem norm_coe_lt_iff (x ε : ℝ) : ‖(x : UnitAddCircle)‖ < ε ↔ ∃ k : ℤ, |x + k| < ε := by
  refine ⟨fun h ↦ ⟨-round x, ?_⟩, fun ⟨k, hk⟩ ↦ (norm_coe_le_abs_add_int x k).trans_lt hk⟩
  rw [UnitAddCircle.norm_eq] at h
  simpa [sub_eq_add_neg] using h

/-- On `UnitAddCircle`, $d(e(x), e(y)) < \varepsilon$ iff $\exists k \in \mathbb{Z}$ with
$|x + k - y| < \varepsilon$. -/
theorem dist_coe_lt_iff (x y ε : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) < ε ↔ ∃ k : ℤ, |x + k - y| < ε := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, norm_coe_lt_iff]
  simp only [sub_add_eq_add_sub]

/-- When $\mathrm{dist}(x, y) \le 1/2$, $d(e(x), e(y)) = \mathrm{dist}(x, y)$ on `UnitAddCircle`. -/
theorem dist_coe_eq_dist_of_le_half {x y : ℝ} (h : dist x y ≤ 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = dist x y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa [Real.dist_eq] using h)

end UnitAddCircle

namespace CircleDeg1Lift

open Function Set

/-- Quotient projection $x \mapsto e(f(x))$ of a `CircleDeg1Lift` is $1$-periodic. -/
theorem periodic_coe_toCircle (f : CircleDeg1Lift) :
    Periodic (fun x : ℝ ↦ (f x : UnitAddCircle)) 1 := fun x ↦ by
  dsimp; rw [f.map_add_one, AddCircle.coe_add_period]

/-- Circle map on `UnitAddCircle` induced by a monotone degree-one lift $f : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def toCircle (f : CircleDeg1Lift) : UnitAddCircle → UnitAddCircle :=
  f.periodic_coe_toCircle.lift

/-- Unfolding equation for `CircleDeg1Lift.toCircle`. -/
lemma toCircle_def (f : CircleDeg1Lift) : f.toCircle = f.periodic_coe_toCircle.lift := rfl

/-- Evaluation of `CircleDeg1Lift.toCircle` on a real representative. -/
@[simp, grind =] lemma toCircle_coe (f : CircleDeg1Lift) (x : ℝ) :
    f.toCircle (x : UnitAddCircle) = (f x : UnitAddCircle) := rfl

/-- `(1 : CircleDeg1Lift)` induces the identity map on `UnitAddCircle`. -/
@[simp, grind =] lemma toCircle_one : (1 : CircleDeg1Lift).toCircle = id := by
  ext z; induction z using QuotientAddGroup.induction_on; rfl

/-- Composition compatibility `(f * g).toCircle = f.toCircle ∘ g.toCircle`. -/
@[simp, grind =] lemma toCircle_mul (f g : CircleDeg1Lift) :
    (f * g).toCircle = f.toCircle ∘ g.toCircle := by
  ext z; induction z using QuotientAddGroup.induction_on; rfl

/-- Iterates of `F.toCircle` commute with the canonical projection $\mathbb{R} \to \mathbb{S}$. -/
@[simp, grind =] lemma toCircle_iterate_coe (F : CircleDeg1Lift) (n : ℕ) (x : ℝ) :
    F.toCircle^[n] (x : UnitAddCircle) = ((F^[n] x : ℝ) : UnitAddCircle) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, F.toCircle_coe]

/-- If $f$ (`CircleDeg1Lift`) is continuous on $\mathbb{R}$, then `f.toCircle` is continuous on
`UnitAddCircle`. -/
theorem continuous_toCircle {f : CircleDeg1Lift} (hf : Continuous f) : Continuous f.toCircle :=
  AddCircle.continuous_of_lift hf fun _ ↦ rfl

/-- A continuous map $\varphi : \mathbb{R} \to \mathbb{R}$ projecting identically to $0$ in
`UnitAddCircle` is equal to a constant integer. -/
theorem exists_int_of_continuous_of_forall_mem_zmultiples {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hz : ∀ x : ℝ, (φ x : UnitAddCircle) = 0) : ∃ k : ℤ, ∀ x : ℝ, φ x = k := by
  obtain ⟨k, hk⟩ := AddCircle.exists_int_forall_eq_add_mul_of_lift (T := 1) hφ continuous_zero
    fun x ↦ by simpa using hz x
  exact ⟨k, fun x ↦ by simpa using hk x⟩

/-- For a continuous `CircleDeg1Lift`, `F.toCircle` has a periodic point iff `F.translationNumber`
is rational. -/
theorem periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber {F : CircleDeg1Lift}
    (hF : Continuous F) :
    (periodicPts F.toCircle).Nonempty ↔
      ∃ (m : ℤ) (n : ℕ), 0 < n ∧ F.translationNumber = (m : ℝ) / (n : ℝ) := by
  constructor
  · rintro ⟨z, n, hn, hz⟩
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [IsPeriodicPt, IsFixedPt, F.toCircle_iterate_coe] at hz
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (F^[n] x) x).mp hz
    exact ⟨m, n, hn, (F.translationNumber_eq_rat_iff hF hn).mpr ⟨x, by rw [F.coe_pow]; linarith⟩⟩
  · rintro ⟨m, n, hn, hrat⟩
    obtain ⟨x, hx⟩ := (F.translationNumber_eq_rat_iff hF hn).mp hrat
    refine ⟨(x : UnitAddCircle), n, hn, ?_⟩
    rw [IsPeriodicPt, IsFixedPt, F.toCircle_iterate_coe, ← F.coe_pow, hx]; simp

/-- If a continuous `CircleDeg1Lift` has no periodic points on `UnitAddCircle`, then
`F.translationNumber` is irrational. -/
theorem irrational_translationNumber_of_periodicPts_eq_empty {F : CircleDeg1Lift}
    (hF : Continuous F) (hper : periodicPts F.toCircle = ∅) :
    Irrational F.translationNumber := by
  rw [irrational_iff_ne_rational]; intro m n hn hrat
  have hne : (periodicPts F.toCircle).Nonempty := by
    rw [F.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber hF]
    rcases n with (_ | k) | k
    · exact absurd rfl hn
    · refine ⟨m, k + 1, Nat.succ_pos k, ?_⟩
      simpa using hrat
    · refine ⟨-m, k + 1, Nat.succ_pos k, ?_⟩
      rw [hrat, Int.cast_negSucc, Int.cast_neg, div_neg, neg_div]
  exact hper.subset hne.some_mem

/-- If $F$ (`CircleDeg1Lift`) is continuous on $\mathbb{R}$, then `F.toCircle` is surjective on
`UnitAddCircle`. -/
theorem surjective_toCircle_of_continuous {F : CircleDeg1Lift} (hF : Continuous F) :
    Surjective F.toCircle := fun z ↦
  QuotientAddGroup.induction_on z fun y ↦
    let ⟨x, hx⟩ := F.continuous_iff_surjective.mp hF y
    ⟨(x : UnitAddCircle), by rw [F.toCircle_coe, hx]⟩

/-- If $F$ (`CircleDeg1Lift`) is injective on $\mathbb{R}$, then `F.toCircle` is injective on
`UnitAddCircle`. -/
theorem injective_toCircle_of_injective {F : CircleDeg1Lift} (hinj : Injective F) :
    Injective F.toCircle := by
  intro z₁ z₂ h12
  induction z₁ using QuotientAddGroup.induction_on with | H x₁ =>
  induction z₂ using QuotientAddGroup.induction_on with | H x₂ =>
  rw [F.toCircle_coe, F.toCircle_coe] at h12
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (F x₁) (F x₂)).mp h12
  have hx : x₁ = x₂ + k := hinj (by rw [F.map_add_int]; linarith)
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x₁ x₂).mpr ⟨k, by linarith⟩

/-- Homeomorphism of `UnitAddCircle` induced by a bijective `CircleDeg1Lift`. -/
noncomputable def toHomeomorphOfBijective {F : CircleDeg1Lift} (hbij : Bijective F) :
    UnitAddCircle ≃ₜ UnitAddCircle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F.toCircle ⟨F.injective_toCircle_of_injective hbij.1,
      F.surjective_toCircle_of_continuous (F.continuous_iff_surjective.mpr hbij.2)⟩)
    (F.continuous_toCircle (F.continuous_iff_surjective.mpr hbij.2))

/-- Unfolding equation for `CircleDeg1Lift.toHomeomorphOfBijective`. -/
lemma toHomeomorphOfBijective_def {F : CircleDeg1Lift} (hbij : Bijective F) :
    F.toHomeomorphOfBijective hbij = Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective F.toCircle ⟨F.injective_toCircle_of_injective hbij.1,
        F.surjective_toCircle_of_continuous (F.continuous_iff_surjective.mpr hbij.2)⟩)
      (F.continuous_toCircle (F.continuous_iff_surjective.mpr hbij.2)) := rfl

/-- Coercion of `F.toHomeomorphOfBijective hbij` to a function is `F.toCircle`. -/
@[simp, grind =] lemma coe_toHomeomorphOfBijective {F : CircleDeg1Lift} (hbij : Bijective F) :
    ⇑(F.toHomeomorphOfBijective hbij) = F.toCircle := rfl

/-- Every bijective `CircleDeg1Lift` induces an orientation-preserving circle homeomorphism on
`UnitAddCircle`. -/
theorem isOrientationPreservingCircleHomeo_toCircle {F : CircleDeg1Lift} (hbij : Bijective F) :
    Dynamics.IsOrientationPreservingCircleHomeo F.toCircle := by
  have hcont : Continuous F := F.continuous_iff_surjective.mpr hbij.2
  have hmono : StrictMono F := F.monotone.strictMono_of_injective hbij.1
  rw [Dynamics.isOrientationPreservingCircleHomeo_iff]
  refine ⟨F.continuous_toCircle hcont,
    ⟨F.injective_toCircle_of_injective hbij.1, F.surjective_toCircle_of_continuous hcont⟩,
    fun x₁ x₂ x₃ h ↦ ?_⟩
  rcases (Dynamics.isPositivelyOrientedTriple_iff x₁ x₂ x₃).mp h with
    ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
  refine (Dynamics.isPositivelyOrientedTriple_iff _ _ _).mpr
    ⟨F a, F b, F c, ?_, ?_, ?_, hmono hab, hmono hbc, ?_⟩
  · rw [← ha, F.toCircle_coe]
  · rw [← hb, F.toCircle_coe]
  · rw [← hc, F.toCircle_coe]
  · rw [← F.map_add_one]; exact hmono hca

end CircleDeg1Lift

namespace Dynamics

open Function Set

/-- Nearest lift $\nu(y, z) \in [y - 1/2, y + 1/2)$ of $z \in \mathbb{S}$ around $y \in \mathbb{R}$,
given by `AddCircle.equivIco 1 (y - 1/2) z`. -/
noncomputable def circleNearestLift (y : ℝ) (z : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (y - 1 / 2) z : ℝ)

/-- Evaluation of `Dynamics.circleNearestLift` via `AddCircle.equivIco`. -/
@[simp, grind =] lemma circleNearestLift_apply (y : ℝ) (z : UnitAddCircle) :
    circleNearestLift y z = (AddCircle.equivIco (1 : ℝ) (y - 1 / 2) z : ℝ) := rfl

/-- The quotient projection of `circleNearestLift y z` equals $z$. -/
theorem coe_circleNearestLift (y : ℝ) (z : UnitAddCircle) :
    (circleNearestLift y z : UnitAddCircle) = z := AddCircle.coe_equivIco

/-- `circleNearestLift y z` belongs to the centered half-open interval $[y - 1/2, y + 1/2)$. -/
theorem circleNearestLift_mem_Ico (y : ℝ) (z : UnitAddCircle) :
    circleNearestLift y z ∈ Ico (y - 1 / 2) (y + 1 / 2) := by
  have h := (AddCircle.equivIco (1 : ℝ) (y - 1 / 2) z).property
  rw [circleNearestLift_apply]; exact ⟨h.1, by linarith [h.2]⟩

/-- Uniqueness of `circleNearestLift`: if $x \in [y - 1/2, y + 1/2)$ lifts $z$, then
$x = \nu(y, z)$. -/
theorem eq_circleNearestLift_of_mem_Ico {x y : ℝ} {z : UnitAddCircle}
    (hx : x ∈ Ico (y - 1 / 2) (y + 1 / 2)) (hz : (x : UnitAddCircle) = z) :
    x = circleNearestLift y z := by
  rw [circleNearestLift_apply]
  exact UnitAddCircle.eq_equivIco_iff.mpr ⟨⟨hx.1, by linarith [hx.2]⟩, hz⟩

/-- Characterization of `circleNearestLift y z` as the unique representative in $[y - 1/2, y + 1/2)$
lifting $z$. -/
theorem eq_circleNearestLift_iff {x y : ℝ} {z : UnitAddCircle} :
    x = circleNearestLift y z ↔ x ∈ Ico (y - 1 / 2) (y + 1 / 2) ∧ (x : UnitAddCircle) = z :=
  ⟨fun h ↦ h ▸ ⟨circleNearestLift_mem_Ico y z, coe_circleNearestLift y z⟩,
    fun ⟨hx, hz⟩ ↦ eq_circleNearestLift_of_mem_Ico hx hz⟩

/-- For every $y \in \mathbb{R}$, the nearest lift of $e(y)$ around $y$ is $y$. -/
theorem circleNearestLift_self (y : ℝ) : circleNearestLift y (y : UnitAddCircle) = y :=
  (eq_circleNearestLift_of_mem_Ico ⟨by linarith, by linarith⟩ rfl).symm

/-- For every $y \in \mathbb{R}$ and $z \in \mathbb{S}$, $|\nu(y, z) - y| \le 1/2$. -/
theorem abs_circleNearestLift_sub_le_half (y : ℝ) (z : UnitAddCircle) :
    |circleNearestLift y z - y| ≤ 1 / 2 := by
  have h := circleNearestLift_mem_Ico y z; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Distance from `circleNearestLift y z` to $y$ equals $d(z, e(y))$ on `UnitAddCircle`. -/
theorem dist_circleNearestLift_self (y : ℝ) (z : UnitAddCircle) :
    dist (circleNearestLift y z) y = dist z (y : UnitAddCircle) := by
  have hle : dist (circleNearestLift y z) y ≤ 1 / 2 := by
    rw [Real.dist_eq]; exact abs_circleNearestLift_sub_le_half y z
  rw [← UnitAddCircle.dist_coe_eq_dist_of_le_half hle, coe_circleNearestLift]

/-- On the open ball of radius $1/4$ around $e(y)$ in `UnitAddCircle`, `circleNearestLift y` is an
isometry into $\mathbb{R}$. -/
theorem dist_circleNearestLift_eq_dist {y : ℝ} {z₁ z₂ : UnitAddCircle}
    (hz₁ : dist z₁ (y : UnitAddCircle) < 1 / 4) (hz₂ : dist z₂ (y : UnitAddCircle) < 1 / 4) :
    dist (circleNearestLift y z₁) (circleNearestLift y z₂) = dist z₁ z₂ := by
  have hle : dist (circleNearestLift y z₁) (circleNearestLift y z₂) ≤ 1 / 2 := by
    have h1 : dist (circleNearestLift y z₁) y < 1 / 4 := by rwa [dist_circleNearestLift_self]
    have h2 : dist (circleNearestLift y z₂) y < 1 / 4 := by rwa [dist_circleNearestLift_self]
    linarith [dist_triangle_right (circleNearestLift y z₁) (circleNearestLift y z₂) y]
  rw [← UnitAddCircle.dist_coe_eq_dist_of_le_half hle, coe_circleNearestLift, coe_circleNearestLift]

/-- `circleNearestLift y` is continuous at every $z \in \mathbb{S}$ with $d(z, e(y)) < 1/4$. -/
theorem continuousAt_circleNearestLift {y : ℝ} {z : UnitAddCircle}
    (hz : dist z (y : UnitAddCircle) < 1 / 4) : ContinuousAt (circleNearestLift y) z := by
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min ε (1 / 4 - dist z (y : UnitAddCircle)), lt_min hε (by linarith), fun z' hz' ↦ ?_⟩
  have hz'_lt : dist z' (y : UnitAddCircle) < 1 / 4 := by
    have hlt : dist z' z < 1 / 4 - dist z (y : UnitAddCircle) :=
      lt_of_lt_of_le hz' (min_le_right _ _)
    linarith [dist_triangle z' z (y : UnitAddCircle)]
  rw [dist_circleNearestLift_eq_dist hz'_lt hz]; exact lt_of_lt_of_le hz' (min_le_left _ _)

/-- $F : \mathbb{R} \to \mathbb{R}$ is a continuous lift of $f : \mathbb{S} \to \mathbb{S}$ if $F$
is continuous and $e(F(x)) = f(e(x))$ for all $x \in \mathbb{R}$. -/
def IsCircleMapLift (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  Continuous F ∧ Semiconj ((↑) : ℝ → UnitAddCircle) F f

/-- Unfolding equation for `Dynamics.IsCircleMapLift`. -/
lemma isCircleMapLift_def (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleMapLift F f = (Continuous F ∧ Semiconj ((↑) : ℝ → UnitAddCircle) F f) := rfl

/-- Equivalence characterization of `Dynamics.IsCircleMapLift`. -/
@[simp, grind =] lemma isCircleMapLift_iff (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleMapLift F f ↔ Continuous F ∧ Semiconj ((↑) : ℝ → UnitAddCircle) F f := Iff.rfl

/-- Continuity of a continuous lift $F : \mathbb{R} \to \mathbb{R}$. -/
theorem IsCircleMapLift.continuous_lift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : Continuous F := hF.1

/-- Quotient-projection semiconjugacy of a continuous lift $F$ of $f$. -/
theorem IsCircleMapLift.semiconj {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : Semiconj ((↑) : ℝ → UnitAddCircle) F f := hF.2

/-- Any map $f : \mathbb{S} \to \mathbb{S}$ admitting a continuous lift is continuous. -/
theorem IsCircleMapLift.continuous_circleMap {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : Continuous f :=
  AddCircle.continuous_of_lift hF.continuous_lift fun x ↦ (hF.semiconj x).symm

/-- Every continuous circle map $f : \mathbb{S} \to \mathbb{S}$ admits a continuous lift
$F : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_isCircleMapLift_of_continuous {f : UnitAddCircle → UnitAddCircle}
    (hf : Continuous f) : ∃ F : ℝ → ℝ, IsCircleMapLift F f := by
  obtain ⟨F, hF, hproj⟩ := AddCircle.exists_continuous_lift hf
  exact ⟨F, hF, fun x ↦ (hproj x).symm⟩

/-- Canonical choice of a continuous lift $\mathbb{R} \to \mathbb{R}$ for $f : \mathbb{S} \to
\mathbb{S}$ (equal to $0$ if no continuous lift exists). -/
noncomputable def circleMapLift (f : UnitAddCircle → UnitAddCircle) : ℝ → ℝ :=
  @dite _ (∃ F : ℝ → ℝ, IsCircleMapLift F f) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolding equation for `Dynamics.circleMapLift`. -/
lemma circleMapLift_def (f : UnitAddCircle → UnitAddCircle) :
    circleMapLift f = @dite _ (∃ F : ℝ → ℝ, IsCircleMapLift F f) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- For every continuous $f : \mathbb{S} \to \mathbb{S}$, `circleMapLift f` is a continuous lift of
$f$. -/
theorem isCircleMapLift_circleMapLift {f : UnitAddCircle → UnitAddCircle} (hf : Continuous f) :
    IsCircleMapLift (circleMapLift f) f := by
  classical
  have hex := exists_isCircleMapLift_of_continuous hf
  rw [circleMapLift_def]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- For any continuous lift $F$ of $f$, there exists $d \in \mathbb{Z}$ such that
$F(x + 1) = F(x) + d$ for all $x \in \mathbb{R}$. -/
theorem IsCircleMapLift.exists_int_add_one {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : ∃ d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d := by
  obtain ⟨d, hd⟩ := AddCircle.exists_int_forall_add_period_eq_of_lift (p := 1) (q := 1)
    hF.continuous_lift fun x ↦ (hF.semiconj x).symm
  exact ⟨d, fun x ↦ by simpa using hd x⟩

/-- Lift degree $\deg(F) = \lfloor F(1) - F(0) \rfloor \in \mathbb{Z}$ of $F : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def circleLiftDegree (F : ℝ → ℝ) : ℤ := ⌊F 1 - F 0⌋

/-- Evaluation of `Dynamics.circleLiftDegree` as $\lfloor F(1) - F(0) \rfloor$. -/
@[simp, grind =] lemma circleLiftDegree_apply (F : ℝ → ℝ) : circleLiftDegree F = ⌊F 1 - F 0⌋ := rfl

/-- If $F(x + 1) = F(x) + d$ for all $x \in \mathbb{R}$, then $d = \mathrm{circleLiftDegree}(F)$. -/
theorem eq_circleLiftDegree_of_map_add_one {F : ℝ → ℝ} {d : ℤ}
    (hd : ∀ x : ℝ, F (x + 1) = F x + d) : d = circleLiftDegree F := by
  have h0 := hd 0; rw [zero_add] at h0
  have hsub : F 1 - F 0 = (d : ℝ) := by linarith
  rw [circleLiftDegree_apply, hsub, Int.floor_intCast]

/-- For any continuous lift $F$ of $f$, $F(1) - F(0) = \mathrm{circleLiftDegree}(F)$. -/
theorem IsCircleMapLift.sub_zero_eq_circleLiftDegree {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) :
    F 1 - F 0 = circleLiftDegree F := by
  obtain ⟨d, hd⟩ := hF.exists_int_add_one; have h0 := hd 0; rw [zero_add] at h0
  rw [← eq_circleLiftDegree_of_map_add_one hd]; linarith

/-- For any continuous lift $F$ of $f$, $F(x + 1) = F(x) + \mathrm{circleLiftDegree}(F)$. -/
theorem IsCircleMapLift.map_add_one_eq_add_degree {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (x : ℝ) : F (x + 1) = F x + circleLiftDegree F := by
  obtain ⟨d, hd⟩ := hF.exists_int_add_one; rw [← eq_circleLiftDegree_of_map_add_one hd, hd x]

/-- For a continuous lift $F$ of $f$, $\mathrm{circleLiftDegree}(F) = d$ iff
$\forall x \in \mathbb{R},\ F(x + 1) = F(x) + d$. -/
theorem IsCircleMapLift.circleLiftDegree_eq_iff {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) {d : ℤ} :
    circleLiftDegree F = d ↔ ∀ x : ℝ, F (x + 1) = F x + d :=
  ⟨fun h x ↦ h ▸ hF.map_add_one_eq_add_degree x,
    fun hd ↦ (eq_circleLiftDegree_of_map_add_one hd).symm⟩

/-- For any continuous lift $F$ of $f$, there exists a unique $d \in \mathbb{Z}$ with
$F(x + 1) = F(x) + d$ for all $x \in \mathbb{R}$. -/
theorem IsCircleMapLift.existsUnique_int_add_one {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : ∃! d : ℤ, ∀ x : ℝ, F (x + 1) = F x + d :=
  ⟨circleLiftDegree F, hF.map_add_one_eq_add_degree,
    fun _ hd ↦ eq_circleLiftDegree_of_map_add_one hd⟩

/-- Integer equivariance of a continuous lift $F$: $F(x + k) = F(x) + k \cdot \deg(F)$. -/
theorem IsCircleMapLift.map_add_int_eq_add_mul_degree {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (x : ℝ) (k : ℤ) :
    F (x + k) = F x + k * (circleLiftDegree F : ℝ) := by
  simpa using AddCircle.lift_add_int_mul (T := 1) hF.map_add_one_eq_add_degree x k

/-- Any two continuous lifts $F_1, F_2$ of the same circle map $f$ differ by an integer constant. -/
theorem IsCircleMapLift.exists_int_sub_eq_of_isCircleMapLift {F₁ F₂ : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (h₁ : IsCircleMapLift F₁ f) (h₂ : IsCircleMapLift F₂ f) :
    ∃ k : ℤ, ∀ x : ℝ, F₁ x = F₂ x + k := by
  have hz : ∀ x : ℝ, ((F₁ x - F₂ x : ℝ) : UnitAddCircle) = 0 := fun x ↦ by
    rw [AddCircle.coe_sub, sub_eq_zero, h₁.semiconj x, h₂.semiconj x]
  obtain ⟨k, hk⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
    (φ := fun x ↦ F₁ x - F₂ x) (h₁.continuous_lift.sub h₂.continuous_lift) hz
  exact ⟨k, fun x ↦ by linarith [hk x]⟩

/-- Any two continuous lifts $F_1, F_2$ of the same circle map $f$ have equal lift degree. -/
theorem IsCircleMapLift.circleLiftDegree_eq_of_isCircleMapLift {F₁ F₂ : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (h₁ : IsCircleMapLift F₁ f) (h₂ : IsCircleMapLift F₂ f) :
    circleLiftDegree F₁ = circleLiftDegree F₂ := by
  obtain ⟨k, hk⟩ := h₁.exists_int_sub_eq_of_isCircleMapLift h₂
  have hdiff : F₁ 1 - F₁ 0 = F₂ 1 - F₂ 0 := by linarith [hk 1, hk 0]
  simp [hdiff]

/-- Topological degree $\deg(f) \in \mathbb{Z}$ of $f : \mathbb{S} \to \mathbb{S}$, equal to
`circleLiftDegree F` for any continuous lift $F$ of $f$ (and $0$ if none exists). -/
noncomputable def circleMapDegree (f : UnitAddCircle → UnitAddCircle) : ℤ :=
  @dite _ (∃ F : ℝ → ℝ, IsCircleMapLift F f) (Classical.propDecidable _)
    (fun h ↦ circleLiftDegree (Classical.choose h)) (fun _ ↦ 0)

/-- Unfolding equation for `Dynamics.circleMapDegree`. -/
lemma circleMapDegree_def (f : UnitAddCircle → UnitAddCircle) :
    circleMapDegree f = @dite _ (∃ F : ℝ → ℝ, IsCircleMapLift F f) (Classical.propDecidable _)
      (fun h ↦ circleLiftDegree (Classical.choose h)) (fun _ ↦ 0) := rfl

/-- For any continuous lift $F$ of $f$, `circleMapDegree f` equals `circleLiftDegree F`. -/
theorem IsCircleMapLift.circleMapDegree_eq {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) : circleMapDegree f = circleLiftDegree F := by
  classical
  have hex : ∃ G : ℝ → ℝ, IsCircleMapLift G f := ⟨F, hF⟩
  rw [circleMapDegree_def]
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).circleLiftDegree_eq_of_isCircleMapLift hF

/-- Continuous lifts compose: if $F$ lifts $f$ and $G$ lifts $g$, then $F \circ G$ lifts
$f \circ g$. -/
theorem IsCircleMapLift.comp {F G : ℝ → ℝ} {f g : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (hG : IsCircleMapLift G g) : IsCircleMapLift (F ∘ G) (f ∘ g) :=
  ⟨hF.continuous_lift.comp hG.continuous_lift, hF.semiconj.comp_right hG.semiconj⟩

/-- Multiplicativity of lift degree under composition: $\deg(F \circ G) = \deg(F)\deg(G)$. -/
theorem IsCircleMapLift.circleLiftDegree_comp {F G : ℝ → ℝ} {f g : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (hG : IsCircleMapLift G g) :
    circleLiftDegree (F ∘ G) = circleLiftDegree F * circleLiftDegree G := by
  have hG1 := hG.map_add_one_eq_add_degree 0; rw [zero_add] at hG1
  have hFG1 : F (G 1) = F (G 0) + circleLiftDegree G * (circleLiftDegree F : ℝ) := by
    rw [hG1]; exact hF.map_add_int_eq_add_mul_degree (G 0) (circleLiftDegree G)
  have hdiff : F (G 1) - F (G 0) = ((circleLiftDegree F * circleLiftDegree G : ℤ) : ℝ) := by
    push_cast; linarith [hFG1]
  rw [circleLiftDegree_apply, comp_apply, comp_apply, hdiff, Int.floor_intCast]

/-- Multiplicativity of `circleMapDegree` under composition of continuous circle maps:
$\deg(f \circ g) = \deg(f)\deg(g)$. -/
theorem circleMapDegree_comp {f g : UnitAddCircle → UnitAddCircle} (hf : Continuous f)
    (hg : Continuous g) : circleMapDegree (f ∘ g) = circleMapDegree f * circleMapDegree g := by
  have hF := isCircleMapLift_circleMapLift hf; have hG := isCircleMapLift_circleMapLift hg
  rw [(hF.comp hG).circleMapDegree_eq, hF.circleMapDegree_eq, hG.circleMapDegree_eq,
    hF.circleLiftDegree_comp hG]

/-- If $F$ is a continuous lift of $f$, then $F^{[n]}$ is a continuous lift of $f^{[n]}$. -/
theorem IsCircleMapLift.iterate {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (n : ℕ) : IsCircleMapLift (F^[n]) (f^[n]) :=
  ⟨hF.continuous_lift.iterate n, hF.semiconj.iterate_right n⟩

/-- Lift degree of iterates: $\deg(F^{[n]}) = \deg(F)^n$. -/
theorem IsCircleMapLift.circleLiftDegree_iterate {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (n : ℕ) :
    circleLiftDegree (F^[n]) = (circleLiftDegree F) ^ n := by
  induction n with
  | zero => simp [circleLiftDegree_apply]
  | succ m ih => rw [iterate_succ', hF.circleLiftDegree_comp (hF.iterate m), ih, pow_succ']

/-- Topological degree of iterates of a continuous circle map: $\deg(f^{[n]}) = \deg(f)^n$. -/
theorem circleMapDegree_iterate {f : UnitAddCircle → UnitAddCircle} (hf : Continuous f) (n : ℕ) :
    circleMapDegree (f^[n]) = (circleMapDegree f) ^ n := by
  have hF := isCircleMapLift_circleMapLift hf
  rw [(hF.iterate n).circleMapDegree_eq, hF.circleMapDegree_eq, hF.circleLiftDegree_iterate n]

/-- $F : \mathbb{R} \to \mathbb{R}$ is a degree-one continuous lift of $f : \mathbb{S} \to
\mathbb{S}$ if $F$ lifts $f$ continuously and $F(x + 1) = F(x) + 1$ for all $x \in \mathbb{R}$. -/
def IsCircleDeg1MapLift (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) : Prop :=
  IsCircleMapLift F f ∧ ∀ x : ℝ, F (x + 1) = F x + 1

/-- Unfolding equation for `Dynamics.IsCircleDeg1MapLift`. -/
lemma isCircleDeg1MapLift_def (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleDeg1MapLift F f = (IsCircleMapLift F f ∧ ∀ x : ℝ, F (x + 1) = F x + 1) := rfl

/-- Equivalence characterization of `Dynamics.IsCircleDeg1MapLift`. -/
@[simp, grind =] lemma isCircleDeg1MapLift_iff (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    IsCircleDeg1MapLift F f ↔ IsCircleMapLift F f ∧ ∀ x : ℝ, F (x + 1) = F x + 1 := Iff.rfl

/-- Underlying continuous lift of a degree-one continuous lift. -/
theorem IsCircleDeg1MapLift.toIsCircleMapLift {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleDeg1MapLift F f) : IsCircleMapLift F f := hF.1

/-- Period-$1$ translation equivariance $F(x + 1) = F(x) + 1$ of a degree-one lift. -/
theorem IsCircleDeg1MapLift.map_add_one {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleDeg1MapLift F f) (x : ℝ) : F (x + 1) = F x + 1 := hF.2 x

/-- Every degree-one lift $F$ satisfies `circleLiftDegree F = 1`. -/
theorem IsCircleDeg1MapLift.circleLiftDegree_eq_one {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleDeg1MapLift F f) :
    circleLiftDegree F = 1 :=
  (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by simpa using hF.map_add_one x).symm

/-- Every continuous `CircleDeg1Lift` is a degree-one continuous lift of `F.toCircle`. -/
theorem _root_.CircleDeg1Lift.isCircleDeg1MapLift {F : CircleDeg1Lift} (hF : Continuous F) :
    IsCircleDeg1MapLift F F.toCircle :=
  ⟨⟨hF, fun _ ↦ rfl⟩, F.map_add_one⟩

/-- Positive witness: `id` on $\mathbb{R}$ is a degree-one lift of `id` on `UnitAddCircle`. -/
theorem isCircleDeg1MapLift_id : IsCircleDeg1MapLift id id :=
  ⟨⟨continuous_id, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Positive witness: `id` on $\mathbb{R}$ is a continuous lift of `id` on `UnitAddCircle`. -/
theorem isCircleMapLift_id : IsCircleMapLift id id :=
  isCircleDeg1MapLift_id.toIsCircleMapLift

/-- Positive witness: $x \mapsto 2 x$ is a continuous lift of $z \mapsto 2 z$ on `UnitAddCircle`. -/
theorem isCircleMapLift_two_mul :
    IsCircleMapLift (fun x : ℝ ↦ 2 * x) (fun z : UnitAddCircle ↦ 2 • z) :=
  ⟨by fun_prop, fun x ↦ by simp [two_mul, two_nsmul]⟩

/-- Non-affine positive witness: $x \mapsto x + \|e(x)\|$ is a degree-one continuous lift of
$z \mapsto z + e(\|z\|)$ on `UnitAddCircle`. -/
theorem isCircleDeg1MapLift_add_norm_coe :
    IsCircleDeg1MapLift (fun x : ℝ ↦ x + ‖(x : UnitAddCircle)‖)
      (fun z : UnitAddCircle ↦ z + (‖z‖ : UnitAddCircle)) := by
  refine ⟨⟨by fun_prop, fun x ↦ by simp⟩, fun x ↦ ?_⟩
  dsimp only; rw [AddCircle.coe_add_period]; ring

/-- Negative witness: $x \mapsto x / 2$ does not lift `id` on `UnitAddCircle`. -/
theorem not_isCircleMapLift_half_id : ¬ IsCircleMapLift (fun x : ℝ ↦ x / 2) id := by
  intro h; have h1 := h.semiconj 1; rw [id_eq] at h1
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (1 / 2) 1).mp h1
  have hlt1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hk] : (-1 : ℝ) < (k : ℝ))
  have hlt2 : k < (0 : ℤ) := by exact_mod_cast (by linarith [hk] : (k : ℝ) < (0 : ℝ))
  omega

/-- Negative witness: $x \mapsto 2 x$ is not a degree-one lift of $z \mapsto 2 z$. -/
theorem not_isCircleDeg1MapLift_two_mul :
    ¬ IsCircleDeg1MapLift (fun x : ℝ ↦ 2 * x) (fun z : UnitAddCircle ↦ 2 • z) := by
  intro h; have h0 := h.map_add_one 0; norm_num at h0

/-- Rigid rotation $R_\alpha : \mathbb{S} \to \mathbb{S}$ of `UnitAddCircle` by angle
$\alpha \in \mathbb{R}$, induced by $x \mapsto \alpha + x$. -/
noncomputable def circleRotation (α : ℝ) : UnitAddCircle → UnitAddCircle :=
  (CircleDeg1Lift.translate (Multiplicative.ofAdd α) : CircleDeg1Lift).toCircle

/-- Unfolding equation for `Dynamics.circleRotation`. -/
lemma circleRotation_def (α : ℝ) :
    circleRotation α =
      (CircleDeg1Lift.translate (Multiplicative.ofAdd α) : CircleDeg1Lift).toCircle := rfl

/-- On real representatives, `circleRotation α` sends $e(x)$ to $e(\alpha + x)$. -/
@[simp, grind =] lemma circleRotation_coe (α x : ℝ) :
    circleRotation α (x : UnitAddCircle) = ((α + x : ℝ) : UnitAddCircle) := rfl

/-- On quotient representatives, `(circleRotation α)^[n]` maps $e(x)$ to $e(n\alpha + x)$. -/
theorem circleRotation_iterate_coe (α : ℝ) (n : ℕ) (x : ℝ) :
    (circleRotation α)^[n] (x : UnitAddCircle) = (((n : ℝ) * α + x : ℝ) : UnitAddCircle) := by
  rw [circleRotation_def, CircleDeg1Lift.toCircle_iterate_coe,
    CircleDeg1Lift.translate_iterate, CircleDeg1Lift.translate_apply]

/-- For every $\alpha \in \mathbb{R}$, $x \mapsto \alpha + x$ is a degree-one continuous lift of
`circleRotation α`. -/
theorem isCircleDeg1MapLift_circleRotation (α : ℝ) :
    IsCircleDeg1MapLift (fun x : ℝ ↦ α + x) (circleRotation α) :=
  ⟨⟨by fun_prop, fun _ ↦ rfl⟩, fun x ↦ by ring⟩

private lemma IsCircleMapLift.floor_sub_eq_of_periodicPts_eq_empty {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (hper : periodicPts f = ∅)
    (x : ℝ) : ⌊F x - x⌋ = ⌊F 0⌋ := by
  set g : ℝ → ℝ := fun t ↦ F t - t
  have hg_cont : Continuous g := hF.continuous_lift.sub continuous_id
  have hg_ne (t : ℝ) (k : ℤ) : g t ≠ k := fun hk ↦ by
    have hproj : (F t : UnitAddCircle) = (t : UnitAddCircle) :=
      (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (F t) t).mpr ⟨k, hk⟩
    rw [hF.semiconj t] at hproj
    exact hper.subset (⟨1, zero_lt_one, hproj⟩ : (t : UnitAddCircle) ∈ periodicPts f)
  have h_no_int (a b : ℝ) (k : ℤ) : ¬ (g a ≤ k ∧ (k : ℝ) ≤ g b) := fun ⟨h1, h2⟩ ↦ by
    obtain ⟨t, -, ht⟩ := ((isPreconnected_univ.image g hg_cont.continuousOn).Icc_subset
      ⟨a, trivial, rfl⟩ ⟨b, trivial, rfl⟩) ⟨h1, h2⟩
    exact hg_ne t k ht
  have hg0 : g 0 = F 0 := by simp [g]
  rcases lt_trichotomy ⌊g x⌋ ⌊g 0⌋ with hlt | heq | hgt
  · exfalso
    have hle1 : (⌊g x⌋ : ℝ) + 1 ≤ (⌊g 0⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact h_no_int x 0 ⌊g 0⌋ ⟨(Int.lt_floor_add_one (g x)).le.trans hle1, Int.floor_le (g 0)⟩
  · simpa [hg0] using heq
  · exfalso
    have hle1 : (⌊g 0⌋ : ℝ) + 1 ≤ (⌊g x⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    exact h_no_int 0 x ⌊g x⌋ ⟨(Int.lt_floor_add_one (g 0)).le.trans hle1, Int.floor_le (g x)⟩

/-- If $f : \mathbb{S} \to \mathbb{S}$ has no periodic points and $F$ is a continuous lift of $f$,
then `circleLiftDegree F = 1`. -/
theorem IsCircleMapLift.circleLiftDegree_eq_one_of_periodicPts_eq_empty {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (hper : periodicPts f = ∅) :
    circleLiftDegree F = 1 := by
  have h1 := hF.floor_sub_eq_of_periodicPts_eq_empty hper 1
  have hF1 := hF.map_add_one_eq_add_degree 0; rw [zero_add] at hF1
  have hrew : F 1 - 1 = F 0 + ((circleLiftDegree F - 1 : ℤ) : ℝ) := by push_cast; linarith [hF1]
  rw [hrew, Int.floor_add_intCast] at h1; omega

/-- Every continuous circle map $f : \mathbb{S} \to \mathbb{S}$ without periodic points has
`circleMapDegree f = 1`. -/
theorem circleMapDegree_eq_one_of_periodicPts_eq_empty {f : UnitAddCircle → UnitAddCircle}
    (hf : Continuous f) (hper : periodicPts f = ∅) : circleMapDegree f = 1 := by
  have hF := isCircleMapLift_circleMapLift hf
  rw [hF.circleMapDegree_eq, hF.circleLiftDegree_eq_one_of_periodicPts_eq_empty hper]

/-- Any continuous lift $F$ of $f$ with `circleLiftDegree F = 1` is surjective on $\mathbb{R}$. -/
theorem IsCircleMapLift.surjective_of_degree_eq_one {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleMapLift F f) (hdeg : circleLiftDegree F = 1) : Surjective F := by
  intro y; set M : ℤ := ⌈|y - F 0|⌉ + 1
  have hM : |y - F 0| ≤ M := by
    have h1 : |y - F 0| ≤ ⌈|y - F 0|⌉ := Int.le_ceil _; push_cast [M]; linarith
  have hle : ((-M : ℤ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith [abs_nonneg (y - F 0)]
  have hlow : F ((-M : ℤ) : ℝ) ≤ y := by
    have h := hF.map_add_int_eq_add_mul_degree 0 (-M)
    rw [zero_add, hdeg, Int.cast_one, mul_one, Int.cast_neg] at h
    rw [Int.cast_neg, h]; linarith [(abs_le.mp hM).1]
  have hhigh : y ≤ F (M : ℝ) := by
    have h := hF.map_add_int_eq_add_mul_degree 0 M
    rw [zero_add, hdeg, Int.cast_one, mul_one] at h; linarith [(abs_le.mp hM).2]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hF.continuous_lift.continuousOn ⟨hlow, hhigh⟩
  exact ⟨x, hx⟩

private lemma IsCircleMapLift.exists_int_of_sub_eq_intCast {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (hinj : Injective f)
    {x y : ℝ} {m : ℤ} (hm : F x - F y = m) :
    ∃ k : ℤ, x - y = k ∧ m = k * circleLiftDegree F := by
  have hcoe : (F x : UnitAddCircle) = (F y : UnitAddCircle) :=
    (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (F x) (F y)).mpr ⟨m, hm⟩
  rw [hF.semiconj x, hF.semiconj y] at hcoe
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp (hinj hcoe)
  refine ⟨k, hk, ?_⟩
  have hxy : x = y + k := by linarith
  have hFk := hF.map_add_int_eq_add_mul_degree y k; rw [← hxy] at hFk
  exact Int.cast_injective (α := ℝ) (by push_cast; linarith)

/-- Any continuous lift $F$ of an injective circle map $f$ with `circleLiftDegree F = 1` is strictly
monotone on $\mathbb{R}$. -/
theorem IsCircleMapLift.strictMono_of_injective_of_degree_eq_one {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (hinj : Injective f)
    (hdeg : circleLiftDegree F = 1) : StrictMono F := by
  intro x y hxy; by_contra! hle
  set N : ℤ := ⌈y - x⌉ + 1
  have hN_pos : (0 : ℤ) < N := by
    have h1 : (0 : ℤ) ≤ ⌈y - x⌉ := Int.ceil_nonneg (sub_nonneg.mpr hxy.le); omega
  have hy_le : y ≤ x + N := by
    have h1 : y - x ≤ ⌈y - x⌉ := Int.le_ceil (y - x); push_cast [N]; linarith
  have hFx_le : F x ≤ F (x + N) := by
    rw [hF.map_add_int_eq_add_mul_degree x N, hdeg, Int.cast_one, mul_one]
    have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
    linarith
  obtain ⟨z, hz_mem, hFz⟩ := intermediate_value_Icc hy_le hF.continuous_lift.continuousOn
    ⟨hle, hFx_le⟩
  obtain ⟨k, hzx, hk⟩ := hF.exists_int_of_sub_eq_intCast hinj (x := z) (y := x) (m := 0)
    (by rw [Int.cast_zero, sub_eq_zero, hFz])
  rw [hdeg, mul_one] at hk; rw [← hk, Int.cast_zero] at hzx; linarith [hz_mem.1]

/-- Any continuous lift $F$ of an injective circle map $f$ has `circleLiftDegree F` equal to $1$ or
$-1$. -/
theorem IsCircleMapLift.circleLiftDegree_eq_one_or_neg_one_of_injective {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f) (hinj : Injective f) :
    circleLiftDegree F = 1 ∨ circleLiftDegree F = -1 := by
  set d := circleLiftDegree F
  have hF1_eq : F 1 = F 0 + d := by simpa [d] using hF.map_add_one_eq_add_degree 0
  have hd_ne_zero : d ≠ 0 := fun hd0 ↦ by
    let g : ℝ → ℝ := fun t ↦ F (t + 1 / 2) - F t
    have hg : Continuous g :=
      (hF.continuous_lift.comp (continuous_id.add continuous_const)).sub hF.continuous_lift
    have hsum : g 0 + g (1 / 2) = 0 := by
      dsimp [g]; rw [hd0, Int.cast_zero, add_zero] at hF1_eq; norm_num; linarith
    have h0_mem : (0 : ℝ) ∈ Icc (min (g 0) (g (1 / 2))) (max (g 0) (g (1 / 2))) :=
      ⟨by rcases min_cases (g 0) (g (1 / 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith,
       by rcases max_cases (g 0) (g (1 / 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hg.continuousOn (a := 0) (b := 1 / 2)
      (by simpa [uIcc] using h0_mem)
    obtain ⟨k, htk, -⟩ := hF.exists_int_of_sub_eq_intCast hinj (x := t + 1 / 2) (y := t) (m := 0)
      (by rw [Int.cast_zero]; exact ht)
    have h2 : 2 * k = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  have hd_le_one : d ≤ 1 := by
    by_contra! hd2; have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one' ℝ) hF.continuous_lift.continuousOn
      (⟨by linarith, by linarith⟩ : F 0 + 1 ∈ Icc (F 0) (F 1))
    obtain ⟨k, -, hk⟩ := hF.exists_int_of_sub_eq_intCast hinj (x := x) (y := 0) (m := 1)
      (by rw [Int.cast_one]; linarith)
    rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith
  have hd_ge_neg_one : -1 ≤ d := by
    by_contra! hd2; have h2 : (d : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hd2
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hF.continuous_lift.continuousOn
      (⟨by linarith, by linarith⟩ : F 0 - 1 ∈ Icc (F 1) (F 0))
    obtain ⟨k, -, hk⟩ := hF.exists_int_of_sub_eq_intCast hinj (x := x) (y := 0) (m := -1)
      (by push_cast; linarith)
    rcases le_or_gt k 0 with hk0 | hk0
    · rcases (by omega : k ≤ -1 ∨ k = 0) with hk1 | rfl <;> nlinarith
    · nlinarith
  omega

/-- Every continuous lift $F$ of an orientation-preserving circle homeomorphism $f$ is strictly
monotone of degree $1$. -/
private lemma IsCircleMapLift.strictMono_and_add_one_of_homeo {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f)
    (hf : IsOrientationPreservingCircleHomeo f) : StrictMono F ∧ ∀ x : ℝ, F (x + 1) = F x + 1 := by
  have h_or := AddCircle.strictMono_or_strictAnti_of_lift (T := 1) (φ := hf.toHomeomorph)
    hF.continuous_lift fun x ↦ by rw [hf.coe_toHomeomorph, hF.semiconj x]
  rcases h_or with hmono | ⟨hanti, hper⟩
  · exact hmono
  · exfalso
    rcases (isOrientationPreservingCircleHomeo_iff f).mp hf with ⟨_, _, horient⟩
    have hp := horient _ _ _ isPositivelyOrientedTriple_zero_quarter_half
    rcases (isPositivelyOrientedTriple_iff _ _ _).mp hp with ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
    rw [← hF.semiconj 0] at ha; rw [← hF.semiconj (1 / 4)] at hb; rw [← hF.semiconj (1 / 2)] at hc
    obtain ⟨ka, hka⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub a (F 0)).mp ha
    obtain ⟨kb, hkb⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub b (F (1 / 4))).mp hb
    obtain ⟨kc, hkc⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub c (F (1 / 2))).mp hc
    have hF1 : F 1 = F 0 - 1 := by simpa using hper 0
    have hF0_gt : F (1 / 4) < F 0 := hanti (by norm_num)
    have hF14_gt : F (1 / 2) < F (1 / 4) := hanti (by norm_num)
    have hF12_gt : F 1 < F (1 / 2) := hanti (by norm_num)
    have hkb_eq : kb = ka + 1 := by
      have hi1 : ka < kb := by exact_mod_cast (by linarith : (ka : ℝ) < kb)
      have hi2 : kb < ka + 2 := by exact_mod_cast (by linarith : (kb : ℝ) < (ka : ℝ) + 2)
      omega
    have hkc_eq : kc = ka + 1 := by
      have hi1 : ka < kc := by exact_mod_cast (by linarith : (ka : ℝ) < kc)
      have hi2 : kc < ka + 2 := by exact_mod_cast (by linarith : (kc : ℝ) < (ka : ℝ) + 2)
      omega
    have hkbc : (kb : ℝ) = (kc : ℝ) := by exact_mod_cast hkb_eq.trans hkc_eq.symm
    linarith

/-- Every continuous lift $F$ of an orientation-preserving circle homeomorphism $f$ has
`circleLiftDegree F = 1`. -/
theorem IsCircleMapLift.circleLiftDegree_eq_one_of_homeo {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f)
    (hf : IsOrientationPreservingCircleHomeo f) : circleLiftDegree F = 1 :=
  (eq_circleLiftDegree_of_map_add_one (d := 1) fun x ↦ by
    simpa using (hF.strictMono_and_add_one_of_homeo hf).2 x).symm

/-- For an orientation-preserving circle homeomorphism $f$, `circleMapLift f` is monotone on
$\mathbb{R}$. -/
theorem IsOrientationPreservingCircleHomeo.monotone_circleMapLift
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f) :
    Monotone (circleMapLift f) :=
  ((isCircleMapLift_circleMapLift
    ((isOrientationPreservingCircleHomeo_iff f).mp hf).1).strictMono_and_add_one_of_homeo
    hf).1.monotone

/-- For an orientation-preserving circle homeomorphism $f$, `circleMapLift f (x + 1) =
circleMapLift f x + 1`. -/
theorem IsOrientationPreservingCircleHomeo.circleMapLift_add_one
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f) (x : ℝ) :
    circleMapLift f (x + 1) = circleMapLift f x + 1 :=
  ((isCircleMapLift_circleMapLift
    ((isOrientationPreservingCircleHomeo_iff f).mp hf).1).strictMono_and_add_one_of_homeo hf).2 x

/-- Canonical bijective monotone degree-one lift (`CircleDeg1Lift`) of an orientation-preserving
circle homeomorphism $f : \mathbb{S} \to \mathbb{S}$. -/
noncomputable def IsOrientationPreservingCircleHomeo.lift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) : CircleDeg1Lift where
  toFun := circleMapLift f
  monotone' := hf.monotone_circleMapLift
  map_add_one' := hf.circleMapLift_add_one

/-- Unfolding equation for `Dynamics.IsOrientationPreservingCircleHomeo.lift`. -/
lemma IsOrientationPreservingCircleHomeo.lift_def {f : UnitAddCircle → UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) :
    hf.lift =
      { toFun := circleMapLift f
        monotone' := hf.monotone_circleMapLift
        map_add_one' := hf.circleMapLift_add_one } := rfl

/-- Pointwise evaluation of `hf.lift` as `circleMapLift f`. -/
@[simp, grind =] lemma IsOrientationPreservingCircleHomeo.lift_apply
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f) (x : ℝ) :
    hf.lift x = circleMapLift f x := rfl

/-- The canonical lift `hf.lift` of an orientation-preserving circle homeomorphism is bijective on
$\mathbb{R}$. -/
theorem IsOrientationPreservingCircleHomeo.bijective_lift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsOrientationPreservingCircleHomeo f) : Bijective hf.lift := by
  have hF := isCircleMapLift_circleMapLift ((isOrientationPreservingCircleHomeo_iff f).mp hf).1
  exact ⟨(hF.strictMono_and_add_one_of_homeo hf).1.injective,
    hF.surjective_of_degree_eq_one (hF.circleLiftDegree_eq_one_of_homeo hf)⟩

/-- The circle map induced by `hf.lift` equals $f$. -/
@[simp, grind =] lemma IsOrientationPreservingCircleHomeo.toCircle_lift
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f) :
    hf.lift.toCircle = f := by
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [CircleDeg1Lift.toCircle_coe, hf.lift_apply]
  exact (isCircleMapLift_circleMapLift
    ((isOrientationPreservingCircleHomeo_iff f).mp hf).1).semiconj x

/-- A circle map $f : \mathbb{S} \to \mathbb{S}$ is an orientation-preserving circle homeomorphism
iff $f = \bar{F}$ for some bijective `CircleDeg1Lift` $F$. -/
theorem isOrientationPreservingCircleHomeo_iff_exists_bijective
    (f : UnitAddCircle → UnitAddCircle) :
    IsOrientationPreservingCircleHomeo f ↔ ∃ F : CircleDeg1Lift, Bijective F ∧ F.toCircle = f :=
  ⟨fun hf ↦ ⟨hf.lift, hf.bijective_lift, hf.toCircle_lift⟩,
    fun ⟨F, hbij, heq⟩ ↦ heq ▸ F.isOrientationPreservingCircleHomeo_toCircle hbij⟩

private lemma bijective_translate (α : ℝ) :
    Bijective (CircleDeg1Lift.translate (Multiplicative.ofAdd α) : CircleDeg1Lift) :=
  ⟨fun x y h ↦ by
    have h' : α + x = α + y := by simpa using h
    linarith, fun y ↦ ⟨y - α, by simp⟩⟩

/-- Every rigid rotation `circleRotation α` is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_circleRotation (α : ℝ) :
    IsOrientationPreservingCircleHomeo (circleRotation α) :=
  CircleDeg1Lift.isOrientationPreservingCircleHomeo_toCircle (bijective_translate α)

/-- Poincaré rotation number $\rho(f) = \{\tau(F)\} \in [0, 1)$ of an orientation-preserving circle
homeomorphism $f : \mathbb{S} \to \mathbb{S}$ (and $0$ otherwise). -/
noncomputable def circleRotationNumber (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  @dite _ (IsOrientationPreservingCircleHomeo f) (Classical.propDecidable _)
    (fun hf ↦ Int.fract hf.lift.translationNumber) (fun _ ↦ 0)

/-- Unfolding equation for `Dynamics.circleRotationNumber`. -/
lemma circleRotationNumber_def (f : UnitAddCircle → UnitAddCircle) :
    circleRotationNumber f = @dite _ (IsOrientationPreservingCircleHomeo f)
      (Classical.propDecidable _) (fun hf ↦ Int.fract hf.lift.translationNumber) (fun _ ↦ 0) :=
  rfl

/-- For every $f : \mathbb{S} \to \mathbb{S}$, $0 \le \mathrm{circleRotationNumber}(f)$. -/
theorem circleRotationNumber_nonneg (f : UnitAddCircle → UnitAddCircle) :
    0 ≤ circleRotationNumber f := by
  classical rw [circleRotationNumber_def]; split_ifs with hf
  · exact Int.fract_nonneg _
  · exact le_rfl

/-- For every $f : \mathbb{S} \to \mathbb{S}$, $\mathrm{circleRotationNumber}(f) < 1$. -/
theorem circleRotationNumber_lt_one (f : UnitAddCircle → UnitAddCircle) :
    circleRotationNumber f < 1 := by
  classical rw [circleRotationNumber_def]; split_ifs with hf
  · exact Int.fract_lt_one _
  · exact zero_lt_one

/-- For every $f : \mathbb{S} \to \mathbb{S}$, $\mathrm{circleRotationNumber}(f) \in [0, 1)$. -/
theorem circleRotationNumber_mem_Ico (f : UnitAddCircle → UnitAddCircle) :
    circleRotationNumber f ∈ Ico (0 : ℝ) 1 :=
  ⟨circleRotationNumber_nonneg f, circleRotationNumber_lt_one f⟩

/-- Any two continuous `CircleDeg1Lift`s inducing the same circle map have equal fractional parts of
their translation numbers: $\{\tau(F)\} = \{\tau(G)\}$. -/
theorem _root_.CircleDeg1Lift.int_fract_translationNumber_eq_of_toCircle_eq {F G : CircleDeg1Lift}
    (hF : Continuous F) (hG : Continuous G) (heq : F.toCircle = G.toCircle) :
    Int.fract F.translationNumber = Int.fract G.translationNumber := by
  have hFG : IsCircleMapLift F G.toCircle := ⟨hF, fun x ↦ by rw [← F.toCircle_coe, heq]⟩
  have hGG : IsCircleMapLift G G.toCircle := ⟨hG, fun _ ↦ rfl⟩
  obtain ⟨k, hk⟩ := hFG.exists_int_sub_eq_of_isCircleMapLift hGG
  set T : CircleDeg1Lift := ↑(CircleDeg1Lift.translate (Multiplicative.ofAdd (k : ℝ)))
  have hmul : F = T * G := by ext x; simp [T, hk x, add_comm]
  have hcomm : Commute T G := by ext x; simp [T, CircleDeg1Lift.mul_apply, G.map_add_int, add_comm]
  have htau : F.translationNumber = G.translationNumber + (k : ℤ) := by
    rw [hmul, CircleDeg1Lift.translationNumber_mul_of_commute hcomm,
      CircleDeg1Lift.translationNumber_translate, add_comm]
  rw [htau, Int.fract_add_intCast]

/-- For any bijective `CircleDeg1Lift`, `circleRotationNumber F.toCircle` equals
`Int.fract F.translationNumber`. -/
theorem _root_.CircleDeg1Lift.circleRotationNumber_toCircle {F : CircleDeg1Lift}
    (hbij : Bijective F) :
    circleRotationNumber F.toCircle = Int.fract F.translationNumber := by
  classical
  have hf := F.isOrientationPreservingCircleHomeo_toCircle hbij
  rw [circleRotationNumber_def]
  simp only [hf, ↓reduceDIte]
  exact CircleDeg1Lift.int_fract_translationNumber_eq_of_toCircle_eq
    (hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2)
    (F.continuous_iff_surjective.mpr hbij.2) hf.toCircle_lift

/-- For any bijective `CircleDeg1Lift`, $R_{\rho(\bar{F})} = R_{\tau(F)}$. -/
theorem _root_.CircleDeg1Lift.circleRotation_circleRotationNumber_toCircle {F : CircleDeg1Lift}
    (hbij : Bijective F) :
    circleRotation (circleRotationNumber F.toCircle) = circleRotation F.translationNumber := by
  rw [F.circleRotationNumber_toCircle hbij]
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_coe, circleRotation_coe]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr
    ⟨-⌊F.translationNumber⌋, by rw [Int.fract]; push_cast; ring⟩

/-- The Poincaré rotation number of `circleRotation α` is $\{\alpha\}$. -/
@[simp, grind =] theorem circleRotationNumber_circleRotation (α : ℝ) :
    circleRotationNumber (circleRotation α) = Int.fract α := by
  rw [circleRotation_def, CircleDeg1Lift.circleRotationNumber_toCircle (bijective_translate α),
    CircleDeg1Lift.translationNumber_translate]

/-- Every periodic-point-free orientation-preserving circle homeomorphism has irrational
`circleRotationNumber`. -/
theorem irrational_circleRotationNumber_of_periodicPts_eq_empty
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) : Irrational (circleRotationNumber f) := by
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hirr := hf.lift.irrational_translationNumber_of_periodicPts_eq_empty
    (hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2) hper'
  have hrot : circleRotationNumber f = Int.fract hf.lift.translationNumber := by
    nth_rw 1 [← hf.toCircle_lift]
    exact hf.lift.circleRotationNumber_toCircle hf.bijective_lift
  rw [hrot, Int.fract]; exact hirr.sub_intCast _

end Dynamics

module

public import PaperLib.Dynamics.Complex.Multiplier.Basin
public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.FixedPoint
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Finite Blaschke Products and Unit-Disc Contraction

This module develops finite Blaschke products on the complex plane and the open unit disc
`Metric.ball (0 : ℂ) 1`, bridging scalar Blaschke factors and degree-one products to `TauCeti`'s
bundled unit-disc Möbius transformations and standard disc automorphisms, establishing holomorphy
on an open neighborhood of the closed unit disc, unit-circle boundary isometry, open-disc forward
invariance, Schwarz circle-reflection symmetry, open-disc zero-locus characterization, and proving
Schwarz–Pick interior fixed-point uniqueness, strict multiplier contraction, and
Vitali–Denjoy–Wolff locally uniform global disc attraction for Blaschke products of degree at
least `2`.

## Main declarations

- `Complex.blaschkeFactor`, `Complex.blaschkeProduct`, `Complex.IsUnitDiscBlaschkeZeros`:
  scalar Blaschke factor `(z - a) / (1 - conj a * z)`, finite Blaschke product
  `u * ∏_{a ∈ A} b_a(z)`, and the open unit-disc zero condition `∀ a ∈ A, ‖a‖ < 1`.
- `Complex.analyticOnNhd_blaschkeProduct`, `Complex.differentiableOn_blaschkeProduct_closedBall`,
  `Complex.norm_blaschkeProduct_eq_one`, `Complex.norm_blaschkeProduct_lt_one`,
  `Complex.mapsTo_blaschkeProduct_ball`, `Complex.blaschkeProduct_inv_conj`,
  `Complex.blaschkeProduct_eq_zero_iff`: holomorphy, boundary isometry, disc invariance, Schwarz
  circle reflection, exterior expansion, and open-disc zero locus.
- `Complex.not_exists_differentiableOn_leftInvOn_blaschkeProduct`,
  `Complex.not_eqOn_unitDiscStandardAutomorphismEquiv_blaschkeProduct`,
  `Complex.eq_of_mem_ball_of_isFixedPt_blaschkeProduct`,
  `Complex.norm_deriv_blaschkeProduct_lt_one`, `Complex.isAttractingFixedPt_blaschkeProduct`,
  `Complex.isSuperattractingFixedPt_blaschkeProduct_zero`,
  `Complex.tendstoLocallyUniformlyOn_iterate_blaschkeProduct`,
  `Complex.ball_subset_attractingBasin_blaschkeProduct`: Schwarz–Pick fixed-point uniqueness,
  strict multiplier contraction, superattracting multiplicity-`≥ 2` origin, and locally uniform
  convergence of iterates to the interior fixed point on `Metric.ball (0 : ℂ) 1`.

## References

* S. R. Garcia, J. Mashreghi, W. T. Ross, *Finite Blaschke Products and Their Connections*,
  Springer (2018).
* J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Springer (2007).
* L. Carleson, T. W. Gamelin, *Complex Dynamics*, Springer (1993).
* J. Milnor, *Dynamics in One Complex Variable*, 2nd ed., Vieweg+Teubner (2000).
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate Topology

namespace Complex

/-! ### Blaschke factors, finite Blaschke products, and unit-disc zero multisets -/

section BlaschkeFactorAndProduct

/-- The scalar Blaschke factor $b_a(z) := (z - a) / (1 - \overline{a} z)$ centered at
$a \in \mathbb{C}$. -/
@[expose] noncomputable def blaschkeFactor (a z : ℂ) : ℂ :=
  (z - a) / (1 - starRingEnd ℂ a * z)

/-- Definitional unfolding of `Complex.blaschkeFactor`. -/
theorem blaschkeFactor_def (a z : ℂ) :
    blaschkeFactor a z = (z - a) / (1 - starRingEnd ℂ a * z) := rfl

/-- The Blaschke factor centered at $0$ is the identity map $b_0(z) = z$. -/
@[simp, grind =]
theorem blaschkeFactor_zero (z : ℂ) : blaschkeFactor 0 z = z := by
  simp [blaschkeFactor]

/-- Every Blaschke factor $b_a$ vanishes at its center $a$. -/
@[simp]
theorem blaschkeFactor_self (a : ℂ) : blaschkeFactor a a = 0 := by
  simp [blaschkeFactor]

/-- Evaluating the Blaschke factor $b_a$ at $0$ yields $-a$. -/
@[simp, grind =]
theorem blaschkeFactor_apply_zero (a : ℂ) : blaschkeFactor a 0 = -a := by
  simp [blaschkeFactor]

/-- The norm of `Complex.blaschkeFactor a z` coincides with `TauCeti.pseudoHyperbolicExpr z a`. -/
theorem norm_blaschkeFactor_eq_pseudoHyperbolicExpr (a z : ℂ) :
    ‖blaschkeFactor a z‖ = TauCeti.pseudoHyperbolicExpr z a :=
  (TauCeti.pseudoHyperbolicExpr_def z a).symm

/-- Coercing `TauCeti.unitDiscMoebius` to $\mathbb{C}$ recovers `Complex.blaschkeFactor`. -/
theorem coe_unitDiscMoebius_eq_blaschkeFactor (a z : Complex.UnitDisc) :
    (TauCeti.unitDiscMoebius a z : ℂ) = blaschkeFactor (a : ℂ) (z : ℂ) :=
  TauCeti.coe_unitDiscMoebius a z

/-- The finite Blaschke product $B_{u, A}(z) := u \prod_{a \in A} b_a(z)$ associated to a
unimodular phase $u \in S^1$ and a finite multiset $A$ of complex parameters. -/
@[expose] noncomputable def blaschkeProduct (u : Circle) (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (u : ℂ) * (A.map fun a ↦ blaschkeFactor a z).prod

/-- Definitional unfolding of `Complex.blaschkeProduct`. -/
theorem blaschkeProduct_def (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u A z = (u : ℂ) * (A.map fun a ↦ blaschkeFactor a z).prod := rfl

/-- The empty Blaschke product is the constant map with value $(u : \mathbb{C})$. -/
@[simp, grind =]
theorem blaschkeProduct_zero (u : Circle) (z : ℂ) :
    blaschkeProduct u 0 z = (u : ℂ) := by
  simp [blaschkeProduct]

/-- Inserting a parameter $a$ into $A$ multiplies `Complex.blaschkeProduct u A z` by $b_a(z)$. -/
@[simp, grind =]
theorem blaschkeProduct_cons (u : Circle) (a : ℂ) (A : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u (a ::ₘ A) z = blaschkeFactor a z * blaschkeProduct u A z := by
  simp only [blaschkeProduct, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- A single-factor Blaschke product applies `Complex.blaschkeFactor` rotated by `u`. -/
theorem blaschkeProduct_singleton (u : Circle) (a z : ℂ) :
    blaschkeProduct u {a} z = (u : ℂ) * blaschkeFactor a z := by
  simp [blaschkeProduct]

/-- Pointwise product of two finite Blaschke products multiplies phases and adds zero multisets. -/
theorem blaschkeProduct_mul_blaschkeProduct (u v : Circle) (A B : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u A z * blaschkeProduct v B z = blaschkeProduct (u * v) (A + B) z := by
  simp only [blaschkeProduct, Multiset.map_add, Multiset.prod_add, Circle.coe_mul]
  ring

/-- Splitting a finite Blaschke product across multiset addition $A + B$. -/
theorem blaschkeProduct_add (u : Circle) (A B : Multiset ℂ) (z : ℂ) :
    blaschkeProduct u (A + B) z = blaschkeProduct u A z * blaschkeProduct 1 B z := by
  rw [blaschkeProduct_mul_blaschkeProduct, mul_one]

/-- A finite Blaschke product with a single zero $a$ repeated $d$ times equals $u \, b_a(z)^d$. -/
theorem blaschkeProduct_replicate (u : Circle) (d : ℕ) (a z : ℂ) :
    blaschkeProduct u (Multiset.replicate d a) z = (u : ℂ) * blaschkeFactor a z ^ d := by
  simp [blaschkeProduct]

/-- Coercing `TauCeti.unitDiscStandardAutomorphismEquiv u a` to $\mathbb{C}$ recovers the
degree-one Blaschke product `Complex.blaschkeProduct u {a}`. -/
theorem coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct
    (u : Circle) (a z : Complex.UnitDisc) :
    (TauCeti.unitDiscStandardAutomorphismEquiv u a z : ℂ) =
      blaschkeProduct u {(a : ℂ)} (z : ℂ) := by
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, blaschkeProduct_singleton,
    blaschkeFactor_def]

/-- Predicate asserting that every element of $A$ lies in the open unit disc ($\lVert a \rVert < 1$
for all $a \in A$). -/
@[expose] def IsUnitDiscBlaschkeZeros (A : Multiset ℂ) : Prop :=
  ∀ a ∈ A, ‖a‖ < 1

/-- Definitional unfolding of `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_def (A : Multiset ℂ) :
    IsUnitDiscBlaschkeZeros A = (∀ a ∈ A, ‖a‖ < 1) := rfl

/-- Characterization of `Complex.IsUnitDiscBlaschkeZeros`. -/
@[simp, grind =]
theorem isUnitDiscBlaschkeZeros_iff {A : Multiset ℂ} :
    IsUnitDiscBlaschkeZeros A ↔ ∀ a ∈ A, ‖a‖ < 1 := Iff.rfl

/-- The empty multiset satisfies `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_zero : IsUnitDiscBlaschkeZeros 0 := by
  simp

/-- Cons-characterization of `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_cons {a : ℂ} {A : Multiset ℂ} :
    IsUnitDiscBlaschkeZeros (a ::ₘ A) ↔ ‖a‖ < 1 ∧ IsUnitDiscBlaschkeZeros A := by
  simp

/-- Singleton characterization of `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_singleton {a : ℂ} :
    IsUnitDiscBlaschkeZeros {a} ↔ ‖a‖ < 1 := by
  simp

/-- Multiset addition characterization of `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_add {A B : Multiset ℂ} :
    IsUnitDiscBlaschkeZeros (A + B) ↔
      IsUnitDiscBlaschkeZeros A ∧ IsUnitDiscBlaschkeZeros B := by
  simp only [isUnitDiscBlaschkeZeros_iff, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun b hb ↦ h b (Or.inr hb)⟩,
    fun ⟨hA, hB⟩ a ha ↦ ha.elim (hA a) (hB a)⟩

/-- Replicating a unit-disc point preserves `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_replicate {a : ℂ} (d : ℕ) (ha : ‖a‖ < 1) :
    IsUnitDiscBlaschkeZeros (Multiset.replicate d a) := by
  intro b hb
  rw [Multiset.eq_of_mem_replicate hb]
  exact ha

end BlaschkeFactorAndProduct

/-! ### Holomorphy, boundary isometry, disc invariance, reflection, and zero locus -/

section HolomorphyInvarianceReflectionAndZeros

/-- For $\lVert a \rVert < 1$ and $z \in \overline{B}(0, 1)$, the denominator
$1 - \overline{a} z$ lies in `Complex.slitPlane`. -/
theorem one_sub_conj_mul_mem_slitPlane {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ a * z ∈ slitPlane := by
  refine Or.inl ?_
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hmul : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  have hre : (starRingEnd ℂ a * z).re ≤ ‖starRingEnd ℂ a * z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- For $\lVert a \rVert < 1$ and $z \in \overline{B}(0, 1)$, $1 - \overline{a} z \ne 0$. -/
theorem one_sub_conj_mul_ne_zero_of_mem_closedBall {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ a * z ≠ 0 :=
  slitPlane_ne_zero (one_sub_conj_mul_mem_slitPlane ha hz)

/-- For unit-disc Blaschke zeros $a \in A$ and $z \in \overline{B}(0, 1)$, the denominator
$1 - \overline{a} z$ does not vanish. -/
theorem one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {a : ℂ} (ha : a ∈ A) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ a * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_mem_closedBall (hA a ha) hz

/-- When $A$ consists of unit-disc Blaschke zeros, $\overline{B}(0, 1)$ is contained in the pole
complement $\{z \in \mathbb{C} \mid \forall a \in A,\; \overline{a} z \ne 1\}$. -/
theorem closedBall_subset_setOf_conj_mul_ne_one {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  intro z hz a ha hmul
  exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha hz (by rw [hmul, sub_self])

/-- For any finite multiset $A$, $\{z \in \mathbb{C} \mid \forall a \in A,\; \overline{a} z \ne 1\}$
is open in $\mathbb{C}$. -/
theorem isOpen_setOf_conj_mul_ne_one (A : Multiset ℂ) :
    IsOpen {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  induction A using Multiset.induction_on with
  | empty =>
    have hset : {z : ℂ | ∀ a ∈ (0 : Multiset ℂ), starRingEnd ℂ a * z ≠ 1} = univ := by
      ext z
      simp
    rw [hset]
    exact isOpen_univ
  | cons a s ih =>
    have hset : {z : ℂ | ∀ b ∈ a ::ₘ s, starRingEnd ℂ b * z ≠ 1} =
        {z : ℂ | starRingEnd ℂ a * z ≠ 1} ∩ {z : ℂ | ∀ b ∈ s, starRingEnd ℂ b * z ≠ 1} := by
      ext z
      simp
    rw [hset]
    exact (isClosed_eq (continuous_const.mul continuous_id) continuous_const).isOpen_compl.inter ih

/-- Each Blaschke factor $b_a$ is analytic on neighborhoods on
$\{z \in \mathbb{C} \mid \overline{a} z \ne 1\}$. -/
theorem analyticOnNhd_blaschkeFactor (a : ℂ) :
    AnalyticOnNhd ℂ (blaschkeFactor a) {z : ℂ | starRingEnd ℂ a * z ≠ 1} := by
  intro z hz
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  exact (analyticAt_id.sub analyticAt_const).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hden

/-- For $\lVert a \rVert < 1$, `Complex.blaschkeFactor a` is analytic on neighborhoods of every
point of $\overline{B}(0, 1)$. -/
theorem analyticOnNhd_blaschkeFactor_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (blaschkeFactor a) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_blaschkeFactor a).mono fun _ hz ↦
    (sub_ne_zero.mp (one_sub_conj_mul_ne_zero_of_mem_closedBall ha hz)).symm

/-- For $\lVert a \rVert < 1$, `Complex.blaschkeFactor a` is continuous on $\overline{B}(0, 1)$. -/
theorem continuousOn_blaschkeFactor_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    ContinuousOn (blaschkeFactor a) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_blaschkeFactor_closedBall ha).continuousOn

/-- For $\lVert a \rVert < 1$, `Complex.blaschkeFactor a` is complex differentiable on
$B(0, 1)$. -/
theorem differentiableOn_blaschkeFactor_ball {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) 1) :=
  ((analyticOnNhd_blaschkeFactor_closedBall ha).mono ball_subset_closedBall).differentiableOn

/-- Complex derivative of `Complex.blaschkeFactor a` away from its pole
$1 - \overline{a} z = 0$. -/
theorem hasDerivAt_blaschkeFactor_of_ne_zero {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (blaschkeFactor a)
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  refine (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden).congr_deriv ?_
  have ha2 : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [ha2, Complex.ofReal_sub, Complex.ofReal_one]

/-- Every finite Blaschke product $B_{u, A}$ is analytic on neighborhoods on the open set
$\{z \in \mathbb{C} \mid \forall a \in A,\; \overline{a} z \ne 1\}$. -/
theorem analyticOnNhd_blaschkeProduct (u : Circle) (A : Multiset ℂ) :
    AnalyticOnNhd ℂ (blaschkeProduct u A) {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  induction A using Multiset.induction_on with
  | empty =>
    have heq : blaschkeProduct u 0 = fun _ : ℂ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    rw [heq]
    exact fun _ _ ↦ analyticAt_const
  | cons a s ih =>
    intro z hz
    have ha : starRingEnd ℂ a * z ≠ 1 := hz a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, starRingEnd ℂ b * z ≠ 1 := fun b hb ↦ hz b (Multiset.mem_cons_of_mem hb)
    have heq : blaschkeProduct u (a ::ₘ s) =
        fun w ↦ blaschkeFactor a w * blaschkeProduct u s w :=
      funext (blaschkeProduct_cons u a s)
    rw [heq]
    exact (analyticOnNhd_blaschkeFactor a z ha).mul (ih z hs)

/-- Under `Complex.IsUnitDiscBlaschkeZeros A`, `Complex.blaschkeProduct u A` is analytic on
neighborhoods of every point of $\overline{B}(0, 1)$. -/
theorem analyticOnNhd_blaschkeProduct_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    AnalyticOnNhd ℂ (blaschkeProduct u A) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_blaschkeProduct u A).mono (closedBall_subset_setOf_conj_mul_ne_one hA)

/-- Under `Complex.IsUnitDiscBlaschkeZeros A`, `Complex.blaschkeProduct u A` is complex
differentiable on $\overline{B}(0, 1)$. -/
theorem differentiableOn_blaschkeProduct_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    DifferentiableOn ℂ (blaschkeProduct u A) (closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_blaschkeProduct_closedBall u hA).differentiableOn

/-- Under `Complex.IsUnitDiscBlaschkeZeros A`, `Complex.blaschkeProduct u A` is holomorphic on the
open unit disc $B(0, 1)$. -/
theorem differentiableOn_blaschkeProduct_ball (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) 1) :=
  (differentiableOn_blaschkeProduct_closedBall u hA).mono ball_subset_closedBall

/-- Under `Complex.IsUnitDiscBlaschkeZeros A`, `Complex.blaschkeProduct u A` is complex
differentiable at every $z \in \overline{B}(0, 1)$. -/
theorem differentiableAt_blaschkeProduct_of_mem_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    DifferentiableAt ℂ (blaschkeProduct u A) z :=
  (analyticOnNhd_blaschkeProduct_closedBall u hA z hz).differentiableAt

/-- Fundamental algebraic norm identity
$\lVert 1 - \overline{a} z \rVert^2 - \lVert z - a \rVert^2 =
(1 - \lVert a \rVert^2)(1 - \lVert z \rVert^2)$ for Blaschke factors. -/
theorem norm_one_sub_conj_mul_sq_sub_norm_sub_sq (a z : ℂ) :
    ‖1 - starRingEnd ℂ a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
  (TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z a).trans (mul_comm _ _)

/-- Pseudohyperbolic identity
$1 - \lVert b_a(z) \rVert^2 = (1 - \lVert a \rVert^2)(1 - \lVert z \rVert^2) /
\lVert 1 - \overline{a} z \rVert^2$ away from the pole $1 - \overline{a} z = 0$. -/
theorem one_sub_norm_blaschkeFactor_sq {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    1 - ‖blaschkeFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have hnorm_ne : ‖1 - starRingEnd ℂ a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  rw [blaschkeFactor_def, norm_div, div_pow, one_sub_div hnorm_ne,
    norm_one_sub_conj_mul_sq_sub_norm_sub_sq]

/-- A Blaschke factor with $\lVert a \rVert < 1$ has unit modulus at every point of the unit circle
$S^1 = \mathrm{sphere}(0, 1)$. -/
theorem norm_blaschkeFactor_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hden : 0 < ‖1 - starRingEnd ℂ a * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1.le ha
  have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq a z
  rw [hz1, one_pow, sub_self, mul_zero, sub_eq_zero] at hid
  have hnorm : ‖z - a‖ = ‖1 - starRingEnd ℂ a * z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm
  rw [blaschkeFactor_def, norm_div, hnorm, div_self hden.ne']

/-- A Blaschke factor with $\lVert a \rVert < 1$ maps every point of $B(0, 1)$ strictly inside
$B(0, 1)$. -/
theorem norm_blaschkeFactor_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeFactor a z‖ < 1 := by
  rw [norm_blaschkeFactor_eq_pseudoHyperbolicExpr]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.mp hz) ha

/-- A Blaschke factor with $\lVert a \rVert < 1$ maps every point of $\overline{B}(0, 1)$ into
$\overline{B}(0, 1)$. -/
theorem norm_blaschkeFactor_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  have hden := one_sub_conj_mul_ne_zero_of_mem_closedBall ha hz
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_closedBall_zero_iff.mp hz]
  have hsub : 0 ≤ 1 - ‖blaschkeFactor a z‖ ^ 2 := by
    rw [one_sub_norm_blaschkeFactor_sq hden]
    exact div_nonneg (mul_nonneg ha1 hz1) hden_pos.le
  nlinarith [norm_nonneg (blaschkeFactor a z)]

/-- A Blaschke factor with $\lVert a \rVert < 1$ maps $B(0, 1)$ into itself. -/
theorem mapsTo_ball_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (blaschkeFactor a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (norm_blaschkeFactor_lt_one ha hz)

/-- A Blaschke factor with $\lVert a \rVert < 1$ maps $\overline{B}(0, 1)$ into itself. -/
theorem mapsTo_closedBall_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (blaschkeFactor a) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
  fun _ hz ↦ mem_closedBall_zero_iff.mpr (norm_blaschkeFactor_le_one ha hz)

/-- A Blaschke factor with $\lVert a \rVert < 1$ maps $S^1 = \mathrm{sphere}(0, 1)$ into
itself. -/
theorem mapsTo_sphere_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (blaschkeFactor a) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  fun _ hz ↦ mem_sphere_zero_iff_norm.mpr (norm_blaschkeFactor_eq_one ha hz)

/-- Left-inverse identity $b_{-a}(b_a(z)) = z$ for $\lVert a \rVert < 1$ and
$z \in \overline{B}(0, 1)$. -/
theorem blaschkeFactor_neg_comp {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    blaschkeFactor (-a) (blaschkeFactor a z) = z := by
  have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := one_sub_conj_mul_ne_zero_of_mem_closedBall ha hz
  have ha2 : 1 - starRingEnd ℂ a * a ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_mem_closedBall ha (mem_closedBall_zero_iff.mpr ha.le)
  rw [blaschkeFactor_def, blaschkeFactor_def, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
  have hnum : (z - a) / (1 - starRingEnd ℂ a * z) + a =
      z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [div_add' _ _ _ h1]
    congr 1
    ring
  have hden : 1 + starRingEnd ℂ a * ((z - a) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [mul_div_assoc', one_add_div h1]
    congr 1
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ z ha2]

/-- Right-inverse identity $b_a(b_{-a}(z)) = z$ for $\lVert a \rVert < 1$ and
$z \in \overline{B}(0, 1)$. -/
theorem blaschkeFactor_comp_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    blaschkeFactor a (blaschkeFactor (-a) z) = z := by
  simpa using blaschkeFactor_neg_comp (a := -a) (by simpa using ha) hz

/-- Involution identity $-b_a(-b_a(z)) = z$ for $\lVert a \rVert < 1$ and
$z \in \overline{B}(0, 1)$. -/
theorem neg_blaschkeFactor_neg_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    -blaschkeFactor a (-blaschkeFactor a z) = z := by
  have h1 : 1 - starRingEnd ℂ a * z ≠ 0 := one_sub_conj_mul_ne_zero_of_mem_closedBall ha hz
  have ha2 : 1 - starRingEnd ℂ a * a ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_mem_closedBall ha (mem_closedBall_zero_iff.mpr ha.le)
  rw [blaschkeFactor_def, blaschkeFactor_def]
  have hnum : -((z - a) / (1 - starRingEnd ℂ a * z)) - a =
      -(z * (1 - starRingEnd ℂ a * a)) / (1 - starRingEnd ℂ a * z) := by
    rw [← neg_div, neg_sub, div_sub' h1]
    congr 1
    ring
  have hden : 1 - starRingEnd ℂ a * -((z - a) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [mul_neg, sub_neg_eq_add, mul_div_assoc', one_add_div h1]
    congr 1
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1, neg_div, neg_neg, mul_div_cancel_right₀ z ha2]

/-- Outside $\overline{B}(0, 1)$ away from its pole, a Blaschke factor with $\lVert a \rVert < 1$
has norm strictly greater than $1$. -/
theorem one_lt_norm_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : 1 < ‖z‖)
    (hden : starRingEnd ℂ a * z ≠ 1) :
    1 < ‖blaschkeFactor a z‖ := by
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hden.symm)
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hz_neg : 1 - ‖z‖ ^ 2 < 0 := sub_neg.mpr (by nlinarith)
  have hid := norm_one_sub_conj_mul_sq_sub_norm_sub_sq a z
  have hsq : ‖1 - starRingEnd ℂ a * z‖ ^ 2 < ‖z - a‖ ^ 2 := by
    nlinarith [mul_neg_of_pos_of_neg ha_pos hz_neg]
  have hlt : ‖1 - starRingEnd ℂ a * z‖ < ‖z - a‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [blaschkeFactor_def, norm_div, one_lt_div hden_pos]
  exact hlt

/-- Boundary isometry: for unit-disc Blaschke zeros $A$, $\lVert B_{u, A}(z) \rVert = 1$ for every
$z \in S^1$. -/
theorem norm_blaschkeProduct_eq_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeProduct u A z‖ = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    rw [blaschkeProduct_cons, norm_mul, norm_blaschkeFactor_eq_one hA.1 hz, ih hA.2, one_mul]

/-- Under `Complex.IsUnitDiscBlaschkeZeros A`, `Complex.blaschkeProduct u A` maps the unit circle
`Metric.sphere (0 : ℂ) 1` into itself. -/
theorem mapsTo_blaschkeProduct_sphere (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    MapsTo (blaschkeProduct u A) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  fun _ hz ↦ mem_sphere_zero_iff_norm.mpr (norm_blaschkeProduct_eq_one u hA hz)

/-- On the open unit disc $B(0, 1)$, every finite Blaschke product with unit-disc zeros satisfies
$\lVert B_{u, A}(z) \rVert \le 1$. -/
theorem norm_blaschkeProduct_le_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeProduct u A z‖ ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    rw [blaschkeProduct_cons, norm_mul]
    calc ‖blaschkeFactor a z‖ * ‖blaschkeProduct u s z‖
        ≤ ‖blaschkeFactor a z‖ * 1 :=
          mul_le_mul_of_nonneg_left (ih hA.2) (norm_nonneg _)
      _ = ‖blaschkeFactor a z‖ := mul_one _
      _ ≤ 1 := (norm_blaschkeFactor_lt_one hA.1 hz).le

/-- Nonconstant unit-disc contraction: when $A$ is nonempty and satisfies
`Complex.IsUnitDiscBlaschkeZeros A`, $\lVert B_{u, A}(z) \rVert < 1$ for every $z \in B(0, 1)$. -/
theorem norm_blaschkeProduct_lt_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeProduct u A z‖ < 1 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [isUnitDiscBlaschkeZeros_cons] at hA
  rw [blaschkeProduct_cons, norm_mul]
  calc ‖blaschkeFactor a z‖ * ‖blaschkeProduct u s z‖
      ≤ ‖blaschkeFactor a z‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_blaschkeProduct_le_one u hA.2 hz) (norm_nonneg _)
    _ = ‖blaschkeFactor a z‖ := mul_one _
    _ < 1 := norm_blaschkeFactor_lt_one hA.1 hz

/-- Nonempty unit-disc Blaschke products map the open unit disc `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem mapsTo_blaschkeProduct_ball (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) :
    MapsTo (blaschkeProduct u A) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ mem_ball_zero_iff.mpr (norm_blaschkeProduct_lt_one u hA hne hz)

/-- Schwarz circle-reflection identity $b_a(1 / \overline{z}) = 1 / \overline{b_a(z)}$ for a
single Blaschke factor at every nonzero $z \in \mathbb{C}$. -/
theorem blaschkeFactor_inv_conj (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    blaschkeFactor a (starRingEnd ℂ z)⁻¹ = (starRingEnd ℂ (blaschkeFactor a z))⁻¹ := by
  have hcz : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hnum : (starRingEnd ℂ z)⁻¹ - a = (1 - a * starRingEnd ℂ z) / starRingEnd ℂ z := by
    field_simp [hcz]
  have hden : 1 - starRingEnd ℂ a * (starRingEnd ℂ z)⁻¹ =
      (starRingEnd ℂ z - starRingEnd ℂ a) / starRingEnd ℂ z := by
    field_simp [hcz]
  rw [blaschkeFactor_def, blaschkeFactor_def, hnum, hden, div_div_div_cancel_right₀ hcz,
    map_div₀, map_sub, map_sub, map_one, map_mul, starRingEnd_self_apply, inv_div]

/-- Schwarz circle-reflection symmetry $B_{u, A}(1 / \overline{z}) = 1 / \overline{B_{u, A}(z)}$
at every nonzero $z \in \mathbb{C}$. -/
theorem blaschkeProduct_inv_conj (u : Circle) (A : Multiset ℂ) {z : ℂ} (hz : z ≠ 0) :
    blaschkeProduct u A (starRingEnd ℂ z)⁻¹ = (starRingEnd ℂ (blaschkeProduct u A z))⁻¹ := by
  have hu : (starRingEnd ℂ (u : ℂ))⁻¹ = (u : ℂ) :=
    inv_eq_of_mul_eq_one_right (by simp [Complex.conj_mul'])
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero, hu]
  | cons a s ih =>
    rw [blaschkeProduct_cons, blaschkeProduct_cons, map_mul, mul_inv,
      blaschkeFactor_inv_conj a hz, ih]

private lemma one_le_norm_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : 1 < ‖z‖)
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    1 ≤ ‖blaschkeProduct u A z‖ := by
  induction A using Multiset.induction_on with
  | empty => simp [blaschkeProduct_zero, Circle.norm_coe]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    rw [blaschkeProduct_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le
      (one_lt_norm_blaschkeFactor hA.1 hz (hden a (Multiset.mem_cons_self a s))).le
      (ih hA.2 fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb))

/-- Exterior expansion: when $A$ is nonempty and consists of unit-disc Blaschke zeros,
$1 < \lVert B_{u, A}(z) \rVert$ for every $z$ with $1 < \lVert z \rVert$ and
$\overline{a} z \ne 1$ ($a \in A$). -/
theorem one_lt_norm_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {z : ℂ} (hz : 1 < ‖z‖)
    (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    1 < ‖blaschkeProduct u A z‖ := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [isUnitDiscBlaschkeZeros_cons] at hA
  rw [blaschkeProduct_cons, norm_mul]
  exact one_lt_mul_of_lt_of_le
    (one_lt_norm_blaschkeFactor hA.1 hz (hden a (Multiset.mem_cons_self a s)))
    (one_le_norm_blaschkeProduct u hA.2 hz fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb))

/-- Open-disc zero locus: for unit-disc Blaschke zeros $A$ and $z \in B(0, 1)$,
$B_{u, A}(z) = 0$ if and only if $z \in A$. -/
theorem blaschkeProduct_eq_zero_iff (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blaschkeProduct u A z = 0 ↔ z ∈ A := by
  rw [blaschkeProduct_def, mul_eq_zero, or_iff_right (Circle.coe_ne_zero u),
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, hfac⟩
    have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha (ball_subset_closedBall hz)
    rw [blaschkeFactor_def, div_eq_zero_iff, or_iff_left hden, sub_eq_zero] at hfac
    exact hfac ▸ ha
  · intro hzA
    exact ⟨z, hzA, blaschkeFactor_self z⟩

/-- Monomial specialization: $B_{1, \mathrm{replicate}(d, 0)}(z) = z^d$. -/
@[simp, grind =]
theorem blaschkeProduct_one_replicate_zero (d : ℕ) (z : ℂ) :
    blaschkeProduct 1 (Multiset.replicate d 0) z = z ^ d := by
  simp [blaschkeProduct_replicate]

end HolomorphyInvarianceReflectionAndZeros

/-! ### Schwarz–Pick uniqueness and Vitali–Denjoy–Wolff global disc attraction -/

section InteriorFixedPointContraction

/-- At any zero $a$ of multiplicity at least $2$ in a unit-disc Blaschke multiset $A$,
`Complex.blaschkeProduct u A` has complex derivative $0$. -/
theorem hasDerivAt_blaschkeProduct_zero_of_two_le_count (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {a : ℂ} (hcount : 2 ≤ A.count a) :
    HasDerivAt (blaschkeProduct u A) 0 a := by
  classical
  have ha₁ : a ∈ A := Multiset.count_pos.mp (by omega)
  obtain ⟨A₁, rfl⟩ := Multiset.exists_cons_of_mem ha₁
  rw [Multiset.count_cons_self] at hcount
  have ha₂ : a ∈ A₁ := Multiset.count_pos.mp (by omega)
  obtain ⟨A₂, rfl⟩ := Multiset.exists_cons_of_mem ha₂
  have ha_lt : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a _)
  have ha_closed : a ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr ha_lt.le
  have hA' : IsUnitDiscBlaschkeZeros (a ::ₘ A₂) :=
    fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
  have hne_one : starRingEnd ℂ a * a ≠ 1 :=
    closedBall_subset_setOf_conj_mul_ne_one (isUnitDiscBlaschkeZeros_singleton.mpr ha_lt)
      ha_closed a (Multiset.mem_singleton_self a)
  have hd_fac : DifferentiableAt ℂ (blaschkeFactor a) a :=
    (analyticOnNhd_blaschkeFactor a a hne_one).differentiableAt
  have hd_rest : DifferentiableAt ℂ (blaschkeProduct u (a ::ₘ A₂)) a :=
    differentiableAt_blaschkeProduct_of_mem_closedBall u hA' ha_closed
  have hprod := hd_fac.hasDerivAt.mul hd_rest.hasDerivAt
  have hzero : deriv (blaschkeFactor a) a * blaschkeProduct u (a ::ₘ A₂) a +
      blaschkeFactor a a * deriv (blaschkeProduct u (a ::ₘ A₂)) a = 0 := by
    simp [blaschkeProduct_cons]
  rw [hzero] at hprod
  exact hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ blaschkeProduct_cons u a (a ::ₘ A₂) z)

/-- A finite Blaschke product of degree $\lvert A \rvert \ge 2$ with unit-disc zeros admits no
holomorphic left inverse on $B(0, 1)$. -/
theorem not_exists_differentiableOn_leftInvOn_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) :
    ¬ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      LeftInvOn g (blaschkeProduct u A) (ball (0 : ℂ) 1) := by
  classical
  rintro ⟨g, hg_diff, hleft⟩
  have hne₀ : A ≠ 0 := by rintro rfl; simp at hcard
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne₀
  obtain ⟨A₁, hA₁⟩ := Multiset.exists_cons_of_mem ha
  have hcard₁ : 1 ≤ A₁.card := by
    rw [hA₁, Multiset.card_cons] at hcard
    omega
  have hne₁ : A₁ ≠ 0 := by rintro rfl; simp at hcard₁
  obtain ⟨b, hb₁⟩ := Multiset.exists_mem_of_ne_zero hne₁
  have hb : b ∈ A := hA₁ ▸ Multiset.mem_cons_of_mem hb₁
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA a ha)
  have hb_ball : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA b hb)
  by_cases hab : b = a
  · subst hab
    obtain ⟨A₂, hA₂⟩ := Multiset.exists_cons_of_mem hb₁
    have hcount : 2 ≤ A.count b := by
      rw [hA₁, hA₂, Multiset.count_cons_self, Multiset.count_cons_self]
      omega
    have hd₀ : HasDerivAt (blaschkeProduct u A) 0 b :=
      hasDerivAt_blaschkeProduct_zero_of_two_le_count u hA hcount
    have hBb_ball : blaschkeProduct u A b ∈ ball (0 : ℂ) 1 :=
      mapsTo_blaschkeProduct_ball u hA hne₀ hb_ball
    have hg_at : HasDerivAt g (deriv g (blaschkeProduct u A b)) (blaschkeProduct u A b) :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hBb_ball)).hasDerivAt
    have hcomp : HasDerivAt (g ∘ blaschkeProduct u A) (deriv g (blaschkeProduct u A b) * 0) b :=
      hg_at.comp b hd₀
    have hev : g ∘ blaschkeProduct u A =ᶠ[𝓝 b] id :=
      eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hb_ball,
        fun z hz ↦ hleft hz⟩
    have hone : deriv g (blaschkeProduct u A b) * 0 = 1 :=
      hcomp.unique ((hasDerivAt_id b).congr_of_eventuallyEq hev)
    simp at hone
  · have hBa : blaschkeProduct u A a = 0 := (blaschkeProduct_eq_zero_iff u hA ha_ball).mpr ha
    have hBb : blaschkeProduct u A b = 0 := (blaschkeProduct_eq_zero_iff u hA hb_ball).mpr hb
    exact hab (hleft.injOn hb_ball ha_ball (hBb.trans hBa.symm))

/-- A finite Blaschke product of degree $\lvert A \rvert \ge 2$ with unit-disc zeros cannot agree
on `Complex.UnitDisc` with any standard disc automorphism
`TauCeti.unitDiscStandardAutomorphismEquiv v b`. -/
theorem not_eqOn_unitDiscStandardAutomorphismEquiv_blaschkeProduct (u v : Circle)
    {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card)
    (b : Complex.UnitDisc) :
    ¬ ∀ z : Complex.UnitDisc,
      blaschkeProduct u A (z : ℂ) = (TauCeti.unitDiscStandardAutomorphismEquiv v b z : ℂ) := by
  intro heq
  apply not_exists_differentiableOn_leftInvOn_blaschkeProduct u hA hcard
  have hnegb : ‖(-(b : ℂ))‖ < 1 := by simpa using b.norm_lt_one
  have hrot_maps : MapsTo (fun w : ℂ ↦ ((v⁻¹ : Circle) : ℂ) * w) (ball (0 : ℂ) 1)
      (ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp hw
  have hmoeb_diff : DifferentiableOn ℂ (blaschkeFactor (-(b : ℂ))) (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegb
  refine ⟨blaschkeFactor (-(b : ℂ)) ∘ fun w : ℂ ↦ ((v⁻¹ : Circle) : ℂ) * w,
    hmoeb_diff.comp (differentiableOn_id.const_mul _) hrot_maps, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hval := heq (Complex.UnitDisc.mk z hz_lt)
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at hval
  simp only [Function.comp_apply, hval, Circle.coe_inv, inv_mul_cancel_left₀ (Circle.coe_ne_zero v),
    blaschkeFactor_def]
  exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one b.norm_lt_one hz

/-- A finite Blaschke product of degree $\lvert A \rvert \ge 2$ with unit-disc zeros does not agree
with the identity on $B(0, 1)$. -/
theorem not_eqOn_id_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) :
    ¬ EqOn (blaschkeProduct u A) id (ball (0 : ℂ) 1) :=
  fun hid ↦ not_exists_differentiableOn_leftInvOn_blaschkeProduct u hA hcard
    ⟨id, differentiableOn_id, fun _ hz ↦ hid hz⟩

/-- Uniqueness of interior fixed points: if $\lvert A \rvert \ge 2$ and $A$ consists of unit-disc
zeros, `Complex.blaschkeProduct u A` fixes at most one point in $B(0, 1)$. -/
theorem eq_of_mem_ball_of_isFixedPt_blaschkeProduct {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) {p q : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hfp : IsFixedPt (blaschkeProduct u A) p)
    (hq : q ∈ ball (0 : ℂ) 1) (hfq : IsFixedPt (blaschkeProduct u A) q) :
    q = p := by
  by_contra hne
  have hne₀ : A ≠ 0 := by rintro rfl; simp at hcard
  exact not_eqOn_id_blaschkeProduct u hA hcard
    (TauCeti.eqOn_id_of_isFixedPt_of_isFixedPt (differentiableOn_blaschkeProduct_ball u hA)
      (mapsTo_blaschkeProduct_ball u hA hne₀) hq hp hne hfq hfp)

/-- Strict multiplier contraction: at any interior fixed point $p \in B(0, 1)$ of a finite Blaschke
product $B_{u, A}$ of degree $\lvert A \rvert \ge 2$ with unit-disc zeros,
$\lVert B_{u, A}'(p) \rVert < 1$. -/
theorem norm_deriv_blaschkeProduct_lt_one {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hfp : IsFixedPt (blaschkeProduct u A) p) :
    ‖deriv (blaschkeProduct u A) p‖ < 1 := by
  set B := blaschkeProduct u A
  have hne₀ : A ≠ 0 := by rintro rfl; simp at hcard
  have hdiff : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u hA
  have hmaps : MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_blaschkeProduct_ball u hA hne₀
  have hp_norm : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  obtain ⟨hG_diff, hG_maps, hG_zero⟩ :=
    TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hdiff hmaps
      hp_norm
  have hp_den : (1 : ℂ) - starRingEnd ℂ p * p ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hp_norm.le hp_norm
  have hp_outer : (1 : ℂ) - starRingEnd ℂ (B p) * B p ≠ 0 := by
    rwa [hfp.eq]
  have hB_at : HasDerivAt B (deriv B p) p :=
    (differentiableAt_blaschkeProduct_of_mem_closedBall u hA (ball_subset_closedBall hp)).hasDerivAt
  have hG_deriv : deriv (TauCeti.schwarzPickConjugate B p) 0 = deriv B p := by
    have hd := (TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hB_at).deriv
    rw [hfp.eq, mul_div_cancel_right₀ _ hp_den] at hd
    exact hd
  have hG_closed : MapsTo (TauCeti.schwarzPickConjugate B p) (ball (0 : ℂ) 1)
      (closedBall (TauCeti.schwarzPickConjugate B p 0) 1) := by
    rw [hG_zero]
    exact fun w hw ↦ ball_subset_closedBall (hG_maps hw)
  have hle : ‖deriv B p‖ ≤ 1 :=
    hG_deriv ▸ Complex.norm_deriv_le_one_of_mapsTo_ball hG_diff hG_closed zero_lt_one
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  set η : ℂ := deriv B p
  have hη₀ : η ≠ 0 := norm_ne_zero_iff.mp (heq ▸ one_ne_zero)
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hG_diff hG_closed
    (mem_ball_self zero_lt_one) (by rw [dslope_same, hG_deriv, div_one]; exact heq)
  have hrot : ∀ ξ ∈ ball (0 : ℂ) 1, TauCeti.schwarzPickConjugate B p ξ = η * ξ := by
    intro ξ hξ
    have h := haff hξ
    simp only [hG_zero, zero_add, sub_zero, dslope_same, hG_deriv, smul_eq_mul] at h
    exact h.trans (mul_comm _ _)
  have hnegp : ‖(-p : ℂ)‖ < 1 := by simpa using hp_norm
  have hT_diff : DifferentiableOn ℂ (blaschkeFactor p) (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hp_norm
  have hT_maps : MapsTo (blaschkeFactor p) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hp_norm
  have hS_diff : DifferentiableOn ℂ (blaschkeFactor (-p)) (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegp
  have hR_maps : MapsTo (fun w : ℂ ↦ η⁻¹ * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, norm_inv, heq, inv_one, one_mul]
    exact mem_ball_zero_iff.mp hw
  apply not_exists_differentiableOn_leftInvOn_blaschkeProduct u hA hcard
  refine ⟨blaschkeFactor (-p) ∘ (fun w : ℂ ↦ η⁻¹ * w) ∘ blaschkeFactor p,
    hS_diff.comp ((differentiableOn_id.const_mul _).comp hT_diff hT_maps) (hR_maps.comp hT_maps),
    fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hconj : blaschkeFactor p (B z) = η * blaschkeFactor p z := by
    have hval := TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := B) hp_norm hz_norm
    rw [hfp.eq] at hval
    exact (blaschkeFactor_def p (B z)).trans
      (hval.symm.trans (hrot (blaschkeFactor p z) (hT_maps hz)))
  change blaschkeFactor (-p) (η⁻¹ * blaschkeFactor p (B z)) = z
  rw [hconj, inv_mul_cancel_left₀ hη₀, blaschkeFactor_def, blaschkeFactor_def]
  exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp_norm hz

/-- Every interior fixed point $p \in B(0, 1)$ of a finite Blaschke product of degree
$\lvert A \rvert \ge 2$ with unit-disc zeros is an attracting fixed point. -/
theorem isAttractingFixedPt_blaschkeProduct {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hfp : IsFixedPt (blaschkeProduct u A) p) :
    Dynamics.IsAttractingFixedPt (blaschkeProduct u A) p :=
  Dynamics.isAttractingFixedPt_iff.mpr
    ⟨hfp, differentiableAt_blaschkeProduct_of_mem_closedBall u hA (ball_subset_closedBall hp),
      norm_deriv_blaschkeProduct_lt_one hA hcard hp hfp⟩

/-- When $0$ occurs in a unit-disc Blaschke multiset $A$ with multiplicity at least $2$, $0$ is a
superattracting fixed point of `Complex.blaschkeProduct u A`. -/
theorem isSuperattractingFixedPt_blaschkeProduct_zero (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcount : 2 ≤ A.count 0) :
    Dynamics.IsSuperattractingFixedPt (blaschkeProduct u A) 0 := by
  have h0 : (0 : ℂ) ∈ A := Multiset.count_pos.mp (by omega)
  have hfix : IsFixedPt (blaschkeProduct u A) 0 :=
    (blaschkeProduct_eq_zero_iff u hA (mem_ball_self zero_lt_one)).mpr h0
  exact HasDerivAt.isSuperattractingFixedPt hfix
    (hasDerivAt_blaschkeProduct_zero_of_two_le_count u hA hcount)

/-- Vitali–Denjoy–Wolff interior attraction: if $B = B_{u, A}$ has unit-disc zeros with
$\lvert A \rvert \ge 2$ and fixes $p \in B(0, 1)$, then the iterates $B^{[n]}$ converge locally
uniformly on $B(0, 1)$ to the constant map $z \mapsto p$. -/
theorem tendstoLocallyUniformlyOn_iterate_blaschkeProduct {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hfp : IsFixedPt (blaschkeProduct u A) p) :
    TendstoLocallyUniformlyOn (fun n z ↦ (blaschkeProduct u A)^[n] z) (fun _ ↦ p)
      atTop (ball (0 : ℂ) 1) := by
  set B := blaschkeProduct u A
  have hne₀ : A ≠ 0 := by rintro rfl; simp at hcard
  have hdiff : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u hA
  have hmaps : MapsTo B (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_blaschkeProduct_ball u hA hne₀
  have hiter_diff : ∀ n : ℕ, DifferentiableOn ℂ (B^[n]) (ball (0 : ℂ) 1) := fun n ↦ by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hdiff.comp ih (hmaps.iterate n)
  have hbnd : TauCeti.IsLocallyBoundedOn (fun n z ↦ B^[n] z) (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun n z hz ↦
      (mem_ball_zero_iff.mp (hmaps.iterate n hz)).le
  have hattr : Dynamics.IsAttractingFixedPt B p :=
    isAttractingFixedPt_blaschkeProduct hA hcard hp hfp
  have hlt := hattr.norm_deriv_lt_one
  obtain ⟨r, hr, _, _, _, hbasin⟩ :=
    hattr.exists_ball_mapsTo_and_norm_iterate_le (ρ := (‖deriv B p‖ + 1) / 2)
      (by linarith) (by linarith)
  have hp_norm : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  set δ : ℝ := min r (1 - ‖p‖)
  have hδ : 0 < δ := lt_min hr (sub_pos.mpr hp_norm)
  have hδ_ball : ball p δ ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have htri : ‖z‖ ≤ ‖p‖ + ‖z - p‖ := norm_le_insert' z p
    linarith [min_le_right r (1 - ‖p‖)]
  have hacc : AccPt p (𝓟 (ball p δ)) :=
    (uniqueDiffWithinAt_iff_accPt (𝕜 := ℂ)).mp
      (isOpen_ball.uniqueDiffOn p (mem_ball_self hδ))
  have hpoint : ∀ z ∈ ball p δ, Tendsto (fun n ↦ B^[n] z) atTop (𝓝 p) := fun z hz ↦
    Dynamics.mem_attractingBasin_iff.mp
      (hbasin (ball_subset_ball (min_le_left r (1 - ‖p‖)) hz))
  obtain ⟨q, hq_diff, hq_eq, hq_conv⟩ :=
    TauCeti.vitali_of_tendsto isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hiter_diff hbnd
      hδ_ball hp hacc hpoint
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) 1) := hq_diff.analyticOnNhd isOpen_ball
  have hconst_an : AnalyticOnNhd ℂ (fun _ : ℂ ↦ p) (ball (0 : ℂ) 1) :=
    fun _ _ ↦ analyticAt_const
  have hev : q =ᶠ[𝓝 p] fun _ : ℂ ↦ p :=
    eventuallyEq_iff_exists_mem.mpr ⟨ball p δ, ball_mem_nhds p hδ, fun z hz ↦ hq_eq hz⟩
  have hq_const : EqOn q (fun _ : ℂ ↦ p) (ball (0 : ℂ) 1) :=
    hq_an.eqOn_of_preconnected_of_eventuallyEq hconst_an (convex_ball (0 : ℂ) 1).isPreconnected
      hp hev
  exact hq_conv.congr_right hq_const

/-- Global unit-disc basin inclusion: if $B = B_{u, A}$ has unit-disc zeros with
$\lvert A \rvert \ge 2$ and fixes $p \in B(0, 1)$, then
$B(0, 1) \subseteq \mathcal{A}(B, p)$. -/
theorem ball_subset_attractingBasin_blaschkeProduct {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hcard : 2 ≤ A.card) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hfp : IsFixedPt (blaschkeProduct u A) p) :
    ball (0 : ℂ) 1 ⊆ Dynamics.attractingBasin (blaschkeProduct u A) p :=
  fun _ hz ↦ Dynamics.mem_attractingBasin_iff.mpr
    ((tendstoLocallyUniformlyOn_iterate_blaschkeProduct hA hcard hp hfp).tendsto_at hz)

end InteriorFixedPointContraction

/-! ### Non-vacuity and degree-sharpness witnesses -/

section Witnesses

/-- Positive witness: `{0, 1 / 2}` satisfies `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem isUnitDiscBlaschkeZeros_zero_pair_half :
    IsUnitDiscBlaschkeZeros ({0, (1 / 2 : ℂ)} : Multiset ℂ) := by
  rw [Multiset.insert_eq_cons, isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
  norm_num

/-- Negative witness: `{2}` fails `Complex.IsUnitDiscBlaschkeZeros`. -/
theorem not_isUnitDiscBlaschkeZeros_singleton_two :
    ¬ IsUnitDiscBlaschkeZeros ({(2 : ℂ)} : Multiset ℂ) := by
  rw [isUnitDiscBlaschkeZeros_singleton]
  norm_num

/-- Active degree-$2$ Blaschke witness: $B_{1, \{0, 1/2\}}(z) = z (z - 1/2) / (1 - z/2)$ has a
geometrically attracting (non-superattracting) fixed point at $0$ whose attracting basin contains
all of $B(0, 1)$. -/
theorem isAttractingFixedPt_blaschkeProduct_zero_half :
    Dynamics.IsAttractingFixedPt (blaschkeProduct 1 ({0, (1 / 2 : ℂ)} : Multiset ℂ)) 0 ∧
      ¬ Dynamics.IsSuperattractingFixedPt (blaschkeProduct 1 ({0, (1 / 2 : ℂ)} : Multiset ℂ)) 0 ∧
      ball (0 : ℂ) 1 ⊆
        Dynamics.attractingBasin (blaschkeProduct 1 ({0, (1 / 2 : ℂ)} : Multiset ℂ)) 0 := by
  set A : Multiset ℂ := {0, (1 / 2 : ℂ)}
  have hA : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_zero_pair_half
  have hcard : 2 ≤ A.card := by simp [A]
  have hp : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hfix : IsFixedPt (blaschkeProduct 1 A) 0 :=
    (blaschkeProduct_eq_zero_iff 1 hA hp).mpr (by simp [A])
  refine ⟨isAttractingFixedPt_blaschkeProduct hA hcard hp hfix, ?_,
    ball_subset_attractingBasin_blaschkeProduct hA hcard hp hfix⟩
  intro hsup
  have hfun : blaschkeProduct 1 A = fun z : ℂ ↦ z * blaschkeFactor (1 / 2 : ℂ) z := by
    ext z
    simp [A, blaschkeProduct_cons, blaschkeProduct_singleton]
  have hd_fac : DifferentiableAt ℂ (blaschkeFactor (1 / 2 : ℂ)) 0 :=
    (analyticOnNhd_blaschkeFactor (1 / 2 : ℂ) 0 (by simp)).differentiableAt
  have hd_prod : HasDerivAt (fun z : ℂ ↦ z * blaschkeFactor (1 / 2 : ℂ) z)
      (1 * blaschkeFactor (1 / 2 : ℂ) 0 +
        (0 : ℂ) * deriv (blaschkeFactor (1 / 2 : ℂ)) 0) 0 :=
    (hasDerivAt_id (0 : ℂ)).mul hd_fac.hasDerivAt
  have hderiv : deriv (blaschkeProduct 1 A) 0 = (-1 / 2 : ℂ) := by
    rw [hfun, hd_prod.deriv, blaschkeFactor_apply_zero]
    ring
  have hzero := hsup.deriv_eq_zero
  rw [hderiv] at hzero
  norm_num at hzero

/-- Superattracting degree-$2$ witness: $B_{1, \{0, 0\}}(z) = z^2$ has a superattracting fixed
point at $0$. -/
theorem isSuperattractingFixedPt_blaschkeProduct_pair_zero :
    Dynamics.IsSuperattractingFixedPt (blaschkeProduct 1 ({0, 0} : Multiset ℂ)) 0 := by
  have hA : IsUnitDiscBlaschkeZeros ({0, 0} : Multiset ℂ) := by
    rw [Multiset.insert_eq_cons, isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
    norm_num
  have hcount : 2 ≤ ({0, 0} : Multiset ℂ).count 0 := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton_self]
  exact isSuperattractingFixedPt_blaschkeProduct_zero 1 hA hcount

/-- Degree-$1$ sharpness witness: $B_{-1, \{0\}}(z) = -z$ has unit-disc Blaschke zeros and fixes
$0 \in B(0, 1)$, yet $0$ is indifferent rather than attracting and $1 / 2 \in B(0, 1)$ does not
converge to $0$ under iteration. -/
theorem isIndifferentFixedPt_blaschkeProduct_neg_one_singleton_zero :
    IsUnitDiscBlaschkeZeros ({(0 : ℂ)} : Multiset ℂ) ∧
      Dynamics.IsIndifferentFixedPt (blaschkeProduct (-1) ({(0 : ℂ)} : Multiset ℂ)) 0 ∧
      ¬ ball (0 : ℂ) 1 ⊆
        Dynamics.attractingBasin (blaschkeProduct (-1) ({(0 : ℂ)} : Multiset ℂ)) 0 := by
  have hA : IsUnitDiscBlaschkeZeros ({(0 : ℂ)} : Multiset ℂ) := by simp
  have hfun : blaschkeProduct (-1) ({(0 : ℂ)} : Multiset ℂ) = fun z : ℂ ↦ -z := by
    ext z
    simp [blaschkeProduct_singleton]
  have hd : HasDerivAt (fun z : ℂ ↦ -z) (-1 : ℂ) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have hind : Dynamics.IsIndifferentFixedPt (blaschkeProduct (-1) ({(0 : ℂ)} : Multiset ℂ)) 0 := by
    rw [hfun, Dynamics.isIndifferentFixedPt_iff]
    exact ⟨by simp [IsFixedPt], hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  refine ⟨hA, hind, fun hsub ↦ ?_⟩
  have hmem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have htend := Dynamics.mem_attractingBasin_iff.mp (hsub hmem)
  rw [hfun] at htend
  have heven : ∀ k : ℕ, ((fun z : ℂ ↦ -z)^[2 * k]) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : 2 * (k + 1) = 2 + 2 * k := by ring
      rw [hstep, Function.iterate_add_apply, ih]
      simp
  have hmul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id
  have hsubseq : Tendsto (fun k : ℕ ↦ ((fun z : ℂ ↦ -z)^[2 * k]) (1 / 2 : ℂ)) atTop (𝓝 0) :=
    htend.comp hmul
  have hconst : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℂ)) atTop (𝓝 (1 / 2 : ℂ)) := tendsto_const_nhds
  have heq : (1 / 2 : ℂ) = 0 := tendsto_nhds_unique (hconst.congr fun k ↦ (heven k).symm) hsubseq
  norm_num at heq

end Witnesses

end Complex

end

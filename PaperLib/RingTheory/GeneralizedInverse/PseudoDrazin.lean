module

public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.RingTheory.Jacobson.SqrtJacobson

import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
import PaperLib.RingTheory.LocalRing.Noncommutative

/-!
# Pseudo Drazin Inverses and Pseudo-Polar Rings

This module develops Wang and Chen's ring-theoretic theory of pseudo Drazin inverses
(`Ring.IsPseudoDrazinInverseOf`, `Ring.IsPseudoDrazinInvertible`, `Ring.pseudoDrazinInverse`) and
pseudo-polar elements and rings (`Ring.IsPseudoPolarElem`, `Ring.IsPseudoPolarRing`) over
arbitrary associative unital rings, proved under standard Lean axioms.

## Main declarations

* `Ring.commute_of_mem_bicommutant`, `Ring.mem_bicommutant_ringInverse`,
  `Ring.aeval_mem_bicommutant`: double-commutant closure helpers for `Set.centralizer`.
* `Ring.IsPseudoDrazinInverseOf`, `Ring.isPseudoDrazinInverseOf_def`,
  `Ring.isPseudoDrazinInverseOf_iff`, `Ring.IsPseudoDrazinInvertible`,
  `Ring.isPseudoDrazinInvertible_def`, `Ring.isPseudoDrazinInvertible_iff`,
  `Ring.pseudoDrazinInverse`, `Ring.pseudoDrazinInverse_def`, `Ring.IsPseudoPolarElem`,
  `Ring.isPseudoPolarElem_def`, `Ring.isPseudoPolarElem_iff`, `Ring.IsPseudoPolarRing`,
  `Ring.isPseudoPolarRing_iff`: core predicates, canonical totalized inverse, and ring class.
* `Ring.isPseudoDrazinInverseOf_iff_exists_pow_sub_pow_succ_mul_mem_jacobson`,
  `Ring.IsPseudoDrazinInverseOf.unique`,
  `Ring.IsPseudoDrazinInvertible.isPseudoDrazinInverseOf_pseudoDrazinInverse`,
  `Ring.IsPseudoDrazinInverseOf.eq_pseudoDrazinInverse`,
  `Ring.pseudoDrazinInverse_eq_zero_of_not_isPseudoDrazinInvertible`,
  `Ring.IsPseudoDrazinInverseOf.neg`, `Ring.isPseudoDrazinInverseOf_zero_of_mem_sqrtJacobson`,
  `Ring.pseudoDrazinInverse_of_mem_sqrtJacobson`,
  `Ring.IsPseudoDrazinInverseOf.isPseudoPolarElem_one_sub`,
  `Ring.isPseudoDrazinInverseOf_of_isPseudoPolar_witness`,
  `Ring.eq_one_sub_mul_pseudoDrazinInverse_of_isPseudoPolar_witness`,
  `Ring.isPseudoDrazinInvertible_iff_isPseudoPolarElem`,
  `Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible`: power-defect criterion,
  uniqueness, and Wang--Chen equivalence with pseudo-polarity.
* `IsDrazinInvertible.isPseudoDrazinInvertible`,
  `IsDrazinInvertible.pseudoDrazinInverse_eq_drazinInverse`,
  `IsStronglyPiRegular.toIsPseudoPolarRing`, `Ring.IsPseudoPolarElem.isStronglyCleanElem`,
  `Ring.IsPseudoPolarRing.toIsStronglyCleanRing`, `IsLocalRing.instIsPseudoPolarRing`,
  `IsIdempotentElem.isPseudoDrazinInvertible_corner`,
  `IsIdempotentElem.isPseudoDrazinInvertible_corner_iff`,
  `IsIdempotentElem.isPseudoPolarRing_corner`, `RingEquiv.isPseudoDrazinInverseOf_iff`,
  `RingEquiv.isPseudoDrazinInvertible_iff`, `RingEquiv.map_pseudoDrazinInverse`,
  `RingEquiv.isPseudoPolarRing_iff`, `Ring.isPseudoDrazinInverseOf_op_iff`,
  `Ring.isPseudoDrazinInvertible_op_iff`, `Ring.isPseudoPolarRing_op_iff`: subsumption, strong
  cleanness, local rings, corner hereditariness, isomorphism invariance, and opposite symmetry.
* `Matrix.isPseudoPolarRing_upperTriangularSubring_of_commLocalRing`: pseudo-polarity of
  upper-triangular matrix rings over commutative local rings.
* `Int.not_isPseudoDrazinInvertible_two`, `Int.not_isPseudoPolarRing`, `Rat.isPseudoPolarRing`,
  `ZMod.isPseudoPolarRing_four`: concrete positive and negative witnesses.

## References

* Jian Cui, Peter Danchev, Yuedi Zeng, *Some New Results on Pseudo n-Strong Drazin Inverses in
  Rings*, arXiv:2312.02347 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### Double-Commutant Helpers, Pseudo Drazin Inverses, and Pseudo-Polar Rings -/

namespace Ring

section Bicommutant

/-- Every element $x$ in the double commutant $\mathrm{comm}^2(a)$ commutes with $a$. -/
theorem commute_of_mem_bicommutant {R : Type*} [Mul R] {a x : R}
    (hx : x ∈ Set.centralizer (Set.centralizer ({a} : Set R))) : Commute a x :=
  hx a (fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm])

private lemma commute_of_mem_bicommutant_of_mem_bicommutant {R : Type*} [Mul R] {a x y : R}
    (hx : x ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hy : y ∈ Set.centralizer (Set.centralizer ({a} : Set R))) : Commute x y :=
  Set.centralizer_centralizer_comm_of_comm (Set.pairwise_singleton a Commute) x hx y hy

/-- If a unit $u$ lies in the double commutant $\mathrm{comm}^2(a)$, then its ring inverse
`Ring.inverse u` also lies in $\mathrm{comm}^2(a)$. -/
theorem mem_bicommutant_ringInverse {R : Type*} [MonoidWithZero R] {a u : R} (hu : IsUnit u)
    (hbic : u ∈ Set.centralizer (Set.centralizer ({a} : Set R))) :
    Ring.inverse u ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
  obtain ⟨v, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact fun c hc ↦ (Commute.units_inv_right (hbic c hc)).eq

/-- For any commutative semiring $R$, $R$-algebra $A$, $a \in A$, and polynomial $p \in R[X]$,
the evaluation `Polynomial.aeval a p` lies in the double commutant $\mathrm{comm}^2(a)$. -/
theorem aeval_mem_bicommutant {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) (p : R[X]) :
    Polynomial.aeval a p ∈ Set.centralizer (Set.centralizer ({a} : Set A)) := by
  intro c hc
  have hca : Commute a c := hc a (Set.mem_singleton a)
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, mul_add, add_mul, ihp, ihq]
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    exact ((Commute.symm (Algebra.commutes r c)).mul_right (hca.symm.pow_right n)).eq

end Bicommutant

section PseudoDrazinDefs
variable {R : Type*} [Ring R]

/-- An element $x \in R$ is a *pseudo Drazin inverse* ($p$-Drazin inverse) of $a \in R$ if
$x \in \mathrm{comm}^2(a)$, $x a x = x$, and $a - a^2 x \in \sqrt{J(R)}$. -/
def IsPseudoDrazinInverseOf (a x : R) : Prop :=
  x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
    x * a * x = x ∧ a - a ^ 2 * x ∈ Ring.sqrtJacobson R

/-- Definitional unfolding of `Ring.IsPseudoDrazinInverseOf`. -/
theorem isPseudoDrazinInverseOf_def (a x : R) :
    IsPseudoDrazinInverseOf a x =
      (x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ a - a ^ 2 * x ∈ Ring.sqrtJacobson R) := by rfl

/-- Characterization of `Ring.IsPseudoDrazinInverseOf`. -/
@[simp, grind =] theorem isPseudoDrazinInverseOf_iff {a x : R} :
    IsPseudoDrazinInverseOf a x ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ a - a ^ 2 * x ∈ Ring.sqrtJacobson R := by rfl

/-- Any pseudo Drazin inverse $x$ of $a$ lies in the double commutant $\mathrm{comm}^2(a)$. -/
theorem IsPseudoDrazinInverseOf.mem_bicommutant {a x : R} (h : IsPseudoDrazinInverseOf a x) :
    x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := h.1

/-- Any pseudo Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsPseudoDrazinInverseOf.commute {a x : R} (h : IsPseudoDrazinInverseOf a x) :
    Commute a x := commute_of_mem_bicommutant h.1

/-- Any pseudo Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsPseudoDrazinInverseOf.mul_self {a x : R} (h : IsPseudoDrazinInverseOf a x) :
    x * a * x = x := h.2.1

/-- Any pseudo Drazin inverse $x$ of $a$ satisfies $a - a^2 x \in \sqrt{J(R)}$. -/
theorem IsPseudoDrazinInverseOf.sub_sq_mul_mem_sqrtJacobson {a x : R}
    (h : IsPseudoDrazinInverseOf a x) : a - a ^ 2 * x ∈ Ring.sqrtJacobson R := h.2.2

/-- Wang--Chen power-defect characterization of pseudo Drazin inverses: $x$ is a pseudo Drazin
inverse of $a$ iff $x \in \mathrm{comm}^2(a)$, $x a x = x$, and $a^k - a^{k + 1} x \in J(R)$ for
some $k \ge 1$. -/
theorem isPseudoDrazinInverseOf_iff_exists_pow_sub_pow_succ_mul_mem_jacobson {a x : R} :
    IsPseudoDrazinInverseOf a x ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        x * a * x = x ∧ ∃ k : ℕ, 1 ≤ k ∧ a ^ k - a ^ (k + 1) * x ∈ Ring.jacobson R := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, ?_⟩,
    fun ⟨hbic, hxax, k, hk, hmem⟩ ↦ ⟨hbic, hxax, mem_sqrtJacobson_iff.mpr ⟨k, hk, ?_⟩⟩⟩
  · obtain ⟨k, hk, hmem⟩ := mem_sqrtJacobson_iff.mp h.2.2
    rw [sub_sq_mul_pow_eq_of_commute_of_mul_self h.commute h.2.1 hk, mul_assoc, h.commute.symm.eq,
      ← mul_assoc, ← pow_succ] at hmem
    exact ⟨k, hk, hmem⟩
  · have hc : Commute a x := commute_of_mem_bicommutant hbic
    rw [sub_sq_mul_pow_eq_of_commute_of_mul_self hc hxax hk, mul_assoc, hc.symm.eq,
      ← mul_assoc, ← pow_succ]
    exact hmem

/-- An element $a \in R$ is *pseudo Drazin invertible* if it admits a pseudo Drazin inverse. -/
def IsPseudoDrazinInvertible (a : R) : Prop :=
  ∃ x : R, IsPseudoDrazinInverseOf a x

/-- Definitional unfolding of `Ring.IsPseudoDrazinInvertible`. -/
theorem isPseudoDrazinInvertible_def (a : R) :
    IsPseudoDrazinInvertible a = (∃ x : R, IsPseudoDrazinInverseOf a x) := by rfl

/-- Characterization of `Ring.IsPseudoDrazinInvertible`. -/
theorem isPseudoDrazinInvertible_iff {a : R} :
    IsPseudoDrazinInvertible a ↔ ∃ x : R, IsPseudoDrazinInverseOf a x := by rfl

/-- **Uniqueness of the pseudo Drazin inverse**: any two pseudo Drazin inverses of $a \in R$ are
equal. -/
theorem IsPseudoDrazinInverseOf.unique {a x y : R} (hx : IsPseudoDrazinInverseOf a x)
    (hy : IsPseudoDrazinInverseOf a y) : x = y := by
  have hkill {u v : R} (hu : IsPseudoDrazinInverseOf a u) (hv : IsPseudoDrazinInverseOf a v) :
      a * u * (1 - a * v) = 0 := by
    have huv : Commute u v := commute_of_mem_bicommutant_of_mem_bicommutant hu.1 hv.1
    have hcomm : Commute (a * u) (1 - a * v) :=
      (Commute.one_right _).sub_right
        (((Commute.refl a).mul_left hu.commute.symm).mul_right (hv.commute.mul_left huv))
    have hidem : IsIdempotentElem (a * u * (1 - a * v)) :=
      (isIdempotentElem_mul_of_mul_self hu.2.1).mul_of_commute hcomm
        (isIdempotentElem_mul_of_mul_self hv.2.1).one_sub
    have heq : a * u * (1 - a * v) = u * (a - a ^ 2 * v) := by
      rw [mul_sub, mul_one, mul_sub, hu.commute.eq, sq]; simp only [mul_assoc]
    have hcu : Commute u (a - a ^ 2 * v) :=
      hu.commute.symm.sub_right ((hu.commute.symm.pow_right 2).mul_right huv)
    exact hidem.eq_zero_of_mem_sqrtJacobson (heq ▸ hcu.mul_mem_sqrtJacobson_right hv.2.2)
  have hxy : Commute x y := commute_of_mem_bicommutant_of_mem_bicommutant hx.1 hy.1
  have hcomm_ax_ay : Commute (a * x) (a * y) :=
    ((Commute.refl a).mul_left hx.commute.symm).mul_right (hy.commute.mul_left hxy)
  have hax_eq : a * x = a * y := by
    have h1 : a * x = a * x * (a * y) :=
      sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hkill hx hy)
    have h2 : a * y = a * y * (a * x) :=
      sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hkill hy hx)
    rw [h1, hcomm_ax_ay.eq, ← h2]
  calc x = x * (a * x) := by rw [← mul_assoc, hx.2.1]
    _ = (x * a) * y := by rw [hax_eq, mul_assoc]
    _ = (a * y) * y := by rw [hx.commute.symm.eq, hax_eq]
    _ = y := by rw [hy.commute.eq, hy.2.1]

/-- The canonical *pseudo Drazin inverse* of $a \in R$: the unique pseudo Drazin inverse when $a$
is pseudo Drazin invertible, and $0$ otherwise. -/
noncomputable def pseudoDrazinInverse (a : R) : R := by
  classical exact if h : IsPseudoDrazinInvertible a then
    Classical.choose (isPseudoDrazinInvertible_iff.mp h) else 0

/-- Definitional unfolding of `Ring.pseudoDrazinInverse`. -/
theorem pseudoDrazinInverse_def (a : R) :
    pseudoDrazinInverse a =
      (by classical exact if h : IsPseudoDrazinInvertible a then
        Classical.choose (isPseudoDrazinInvertible_iff.mp h) else 0) := by
  rfl

/-- When $a \in R$ is pseudo Drazin invertible, `pseudoDrazinInverse a` is a pseudo Drazin
inverse of $a$. -/
theorem IsPseudoDrazinInvertible.isPseudoDrazinInverseOf_pseudoDrazinInverse {a : R}
    (ha : IsPseudoDrazinInvertible a) : IsPseudoDrazinInverseOf a (pseudoDrazinInverse a) := by
  classical
  simp only [pseudoDrazinInverse, ha, ↓reduceDIte]
  exact Classical.choose_spec (isPseudoDrazinInvertible_iff.mp ha)

/-- Any pseudo Drazin inverse $x$ of $a \in R$ equals `pseudoDrazinInverse a`. -/
theorem IsPseudoDrazinInverseOf.eq_pseudoDrazinInverse {a x : R}
    (h : IsPseudoDrazinInverseOf a x) : x = pseudoDrazinInverse a :=
  h.unique (IsPseudoDrazinInvertible.isPseudoDrazinInverseOf_pseudoDrazinInverse ⟨x, h⟩)

/-- When $a \in R$ is not pseudo Drazin invertible, `pseudoDrazinInverse a = 0`. -/
theorem pseudoDrazinInverse_eq_zero_of_not_isPseudoDrazinInvertible {a : R}
    (ha : ¬ IsPseudoDrazinInvertible a) : pseudoDrazinInverse a = 0 := by
  classical simp only [pseudoDrazinInverse, ha, ↓reduceDIte]

/-- Negation preserves `Ring.IsPseudoDrazinInverseOf`. -/
theorem IsPseudoDrazinInverseOf.neg {a x : R} (h : IsPseudoDrazinInverseOf a x) :
    IsPseudoDrazinInverseOf (-a) (-x) := by
  refine ⟨fun c hc ↦ ?_, by simp only [neg_mul, mul_neg, neg_neg, h.2.1], ?_⟩
  · have hca : c ∈ Set.centralizer ({a} : Set R) := fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      simpa only [neg_mul, mul_neg, neg_inj] using hc (-a) (Set.mem_singleton (-a))
    rw [mul_neg, neg_mul, h.1 c hca]
  · have heq : -a - (-a) ^ 2 * (-x) = -(a - a ^ 2 * x) := by
      rw [neg_sq, mul_neg, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
    exact heq ▸ neg_mem_sqrtJacobson_iff.mpr h.2.2

/-- Every element of `Ring.sqrtJacobson R` has pseudo Drazin inverse $0$. -/
theorem isPseudoDrazinInverseOf_zero_of_mem_sqrtJacobson {a : R}
    (ha : a ∈ Ring.sqrtJacobson R) : IsPseudoDrazinInverseOf a 0 :=
  ⟨Set.zero_mem_centralizer, by simp, by simpa only [mul_zero, sub_zero] using ha⟩

/-- Every element of `Ring.sqrtJacobson R` has `pseudoDrazinInverse a = 0`. -/
theorem pseudoDrazinInverse_of_mem_sqrtJacobson {a : R} (ha : a ∈ Ring.sqrtJacobson R) :
    pseudoDrazinInverse a = 0 :=
  (isPseudoDrazinInverseOf_zero_of_mem_sqrtJacobson ha).eq_pseudoDrazinInverse.symm

/-- An element $a \in R$ is *pseudo-polar* if there exists an idempotent
$p \in \mathrm{comm}^2(a)$ such that $a + p \in R^\times$ and $a p \in \sqrt{J(R)}$. -/
def IsPseudoPolarElem (a : R) : Prop :=
  ∃ p : R, IsIdempotentElem p ∧ p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
    IsUnit (a + p) ∧ a * p ∈ Ring.sqrtJacobson R

/-- Definitional unfolding of `Ring.IsPseudoPolarElem`. -/
theorem isPseudoPolarElem_def (a : R) :
    IsPseudoPolarElem a =
      (∃ p : R, IsIdempotentElem p ∧ p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        IsUnit (a + p) ∧ a * p ∈ Ring.sqrtJacobson R) := by rfl

/-- Characterization of `Ring.IsPseudoPolarElem`. -/
theorem isPseudoPolarElem_iff {a : R} :
    IsPseudoPolarElem a ↔
      ∃ p : R, IsIdempotentElem p ∧ p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        IsUnit (a + p) ∧ a * p ∈ Ring.sqrtJacobson R := by rfl

variable (R) in
/-- A ring $R$ is *pseudo-polar* (Wang--Chen) if every element of $R$ is pseudo-polar. -/
class IsPseudoPolarRing : Prop where
  /-- Every element of $R$ is pseudo-polar. -/
  isPseudoPolarElem : ∀ a : R, IsPseudoPolarElem a

/-- Characterization of `Ring.IsPseudoPolarRing`. -/
theorem isPseudoPolarRing_iff :
    IsPseudoPolarRing R ↔ ∀ a : R, IsPseudoPolarElem a :=
  ⟨fun h ↦ h.isPseudoPolarElem, fun h ↦ ⟨h⟩⟩

/-! ### Equivalence of Pseudo Drazin Invertibility and Pseudo-Polarity -/

private lemma mul_ringInverse_add_mul_one_sub {a p : R} (hp : IsIdempotentElem p)
    (hbic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R))) (hu : IsUnit (a + p)) :
    a * (Ring.inverse (a + p) * (1 - p)) = 1 - p := by
  have ha_bic : a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
    Set.subset_centralizer_centralizer (Set.mem_singleton a)
  have hca : Commute a (Ring.inverse (a + p)) :=
    commute_of_mem_bicommutant
      (mem_bicommutant_ringInverse hu (Set.add_mem_centralizer ha_bic hbic))
  calc a * (Ring.inverse (a + p) * (1 - p))
    _ = Ring.inverse (a + p) * (a * (1 - p)) := by rw [← mul_assoc, hca.eq, mul_assoc]
    _ = Ring.inverse (a + p) * ((a + p) * (1 - p)) := by
        rw [add_mul, hp.mul_one_sub_self, add_zero]
    _ = 1 - p := Ring.inverse_mul_cancel_left (a + p) (1 - p) hu

/-- If $x$ is the pseudo Drazin inverse of $a \in R$, then $p = 1 - a x$ witnesses that $a$ is
pseudo-polar (`p^2 = p`, `p ∈ comm²(a)`, `IsUnit (a + p)`, `a * p ∈ sqrtJacobson R`). -/
theorem IsPseudoDrazinInverseOf.isPseudoPolarElem_one_sub {a x : R}
    (h : IsPseudoDrazinInverseOf a x) :
    IsIdempotentElem (1 - a * x) ∧
      (1 - a * x) ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
      IsUnit (a + (1 - a * x)) ∧
      a * (1 - a * x) ∈ Ring.sqrtJacobson R := by
  have hp : IsIdempotentElem (1 - a * x) := (isIdempotentElem_mul_of_mul_self h.2.1).one_sub
  have ha_bic : a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
    Set.subset_centralizer_centralizer (Set.mem_singleton a)
  have hp_bic : 1 - a * x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    rw [sub_eq_add_neg]
    exact Set.add_mem_centralizer Set.one_mem_centralizer
      (Set.neg_mem_centralizer (Set.mul_mem_centralizer ha_bic h.1))
  have hap : a * (1 - a * x) ∈ Ring.sqrtJacobson R :=
    (show a * (1 - a * x) = a - a ^ 2 * x by rw [mul_sub, mul_one, sq, mul_assoc]) ▸ h.2.2
  have hpx : (1 - a * x) * x = 0 := by rw [sub_mul, one_mul, h.commute.eq, h.2.1, sub_self]
  have hxp : x * (1 - a * x) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h.2.1, sub_self]
  have hu : IsUnit (a + (1 - a * x)) :=
    ⟨hp.addUnitOfMulEqOneSub (commute_of_mem_bicommutant hp_bic) (sub_sub_cancel 1 (a * x)).symm
      (h.commute.symm.eq.trans (sub_sub_cancel 1 (a * x)).symm) hpx hxp
      (isUnit_one_add_of_mem_sqrtJacobson hap), rfl⟩
  exact ⟨hp, hp_bic, hu, hap⟩

/-- Explicit construction of the pseudo Drazin inverse from a pseudo-polar witness: if $p^2 = p$,
$p \in \mathrm{comm}^2(a)$, $a + p \in R^\times$, and $a p \in \sqrt{J(R)}$, then
$\mathrm{Ring.inverse}(a + p) (1 - p)$ is the pseudo Drazin inverse of $a$. -/
theorem isPseudoDrazinInverseOf_of_isPseudoPolar_witness {a p : R} (hp : IsIdempotentElem p)
    (hbic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hu : IsUnit (a + p)) (hap : a * p ∈ Ring.sqrtJacobson R) :
    IsPseudoDrazinInverseOf a (Ring.inverse (a + p) * (1 - p)) := by
  have ha_bic : a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
    Set.subset_centralizer_centralizer (Set.mem_singleton a)
  have hinv_bic := mem_bicommutant_ringInverse hu (Set.add_mem_centralizer ha_bic hbic)
  have h1p_bic : 1 - p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    rw [sub_eq_add_neg]
    exact Set.add_mem_centralizer Set.one_mem_centralizer (Set.neg_mem_centralizer hbic)
  have hax := mul_ringInverse_add_mul_one_sub hp hbic hu
  refine ⟨Set.mul_mem_centralizer hinv_bic h1p_bic, ?_, ?_⟩
  · rw [mul_assoc (Ring.inverse (a + p) * (1 - p)) a, hax, mul_assoc, hp.one_sub.eq]
  · have hdef : a - a ^ 2 * (Ring.inverse (a + p) * (1 - p)) = a * p := by
      rw [sq, mul_assoc, hax, mul_sub, mul_one, sub_sub_cancel]
    exact hdef ▸ hap

/-- Uniqueness of the pseudo-polar spectral idempotent: any pseudo-polar witness $p$ for
$a \in R$ equals $1 - a a^{\mathrm{pd}}$. -/
theorem eq_one_sub_mul_pseudoDrazinInverse_of_isPseudoPolar_witness {a p : R}
    (hp : IsIdempotentElem p) (hbic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hu : IsUnit (a + p)) (hap : a * p ∈ Ring.sqrtJacobson R) :
    p = 1 - a * pseudoDrazinInverse a := by
  rw [← (isPseudoDrazinInverseOf_of_isPseudoPolar_witness hp hbic hu hap).eq_pseudoDrazinInverse,
    mul_ringInverse_add_mul_one_sub hp hbic hu, sub_sub_cancel]

/-- **Wang--Chen equivalence**: an element $a \in R$ is pseudo Drazin invertible if and only if
it is pseudo-polar. -/
theorem isPseudoDrazinInvertible_iff_isPseudoPolarElem {a : R} :
    IsPseudoDrazinInvertible a ↔ IsPseudoPolarElem a :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨1 - a * x, hx.isPseudoPolarElem_one_sub⟩, fun ⟨_, hp, hbic, hu, hap⟩ ↦
    ⟨_, isPseudoDrazinInverseOf_of_isPseudoPolar_witness hp hbic hu hap⟩⟩

/-- A ring $R$ is pseudo-polar if and only if every element of $R$ is pseudo Drazin
invertible. -/
theorem isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible :
    IsPseudoPolarRing R ↔ ∀ a : R, IsPseudoDrazinInvertible a := by
  simp only [isPseudoPolarRing_iff, isPseudoDrazinInvertible_iff_isPseudoPolarElem]

/-! ### Strong Cleanness and Opposite Symmetry -/

/-- Every pseudo-polar element $a \in R$ is strongly clean ($a = p + (a - p)$ with commuting
idempotent $p$ and unit $a - p$). -/
theorem IsPseudoPolarElem.isStronglyCleanElem {a : R} (ha : IsPseudoPolarElem a) :
    IsStronglyCleanElem a := by
  obtain ⟨x, hx⟩ := isPseudoDrazinInvertible_iff_isPseudoPolarElem.mpr ha
  obtain ⟨hp, hp_bic, -, -⟩ := hx.isPseudoPolarElem_one_sub
  obtain ⟨-, -, hneg_u, -⟩ := hx.neg.isPseudoPolarElem_one_sub
  rw [neg_mul_neg] at hneg_u
  have hu : IsUnit (a - (1 - a * x)) :=
    (show -(-a + (1 - a * x)) = a - (1 - a * x) by abel) ▸ hneg_u.neg
  have hcomm : Commute (1 - a * x) (a - (1 - a * x)) :=
    (commute_of_mem_bicommutant hp_bic).symm.sub_right (Commute.refl _)
  exact ⟨1 - a * x, a - (1 - a * x), hp, hu, hcomm, (add_sub_cancel (1 - a * x) a).symm⟩

/-- Every pseudo-polar ring is strongly clean. -/
instance (priority := 100) IsPseudoPolarRing.toIsStronglyCleanRing [IsPseudoPolarRing R] :
    IsStronglyCleanRing R :=
  ⟨fun a ↦ (IsPseudoPolarRing.isPseudoPolarElem a).isStronglyCleanElem⟩

/-- Left--right symmetry of `Ring.IsPseudoDrazinInverseOf`. -/
@[grind =] theorem isPseudoDrazinInverseOf_op_iff {a x : R} :
    IsPseudoDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) ↔
      IsPseudoDrazinInverseOf a x := by
  have hbic_iff : MulOpposite.op x ∈
        Set.centralizer (Set.centralizer ({MulOpposite.op a} : Set Rᵐᵒᵖ)) ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
    · have hcop : MulOpposite.op c ∈ Set.centralizer ({MulOpposite.op a} : Set Rᵐᵒᵖ) :=
        fun m hm ↦ by
          rw [Set.mem_singleton_iff.mp hm, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
            (hc a (Set.mem_singleton a)).symm]
      have hcomm := h (MulOpposite.op c) hcop
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul] at hcomm
      exact (MulOpposite.op_injective hcomm).symm
    · induction c using MulOpposite.rec' with
      | _ c =>
        have hc' : c ∈ Set.centralizer ({a} : Set R) := fun m hm ↦ by
          rw [Set.mem_singleton_iff.mp hm]
          have hcomm := hc (MulOpposite.op a) (Set.mem_singleton _)
          rw [← MulOpposite.op_mul, ← MulOpposite.op_mul] at hcomm
          exact (MulOpposite.op_injective hcomm).symm
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, (h c hc').symm]
  simp only [isPseudoDrazinInverseOf_iff, hbic_iff]
  refine and_congr_right fun hbic ↦ and_congr ?_ ?_
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, MulOpposite.op_injective.eq_iff, mul_assoc]
  · rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_sub,
      mem_sqrtJacobson_op_iff, ((commute_of_mem_bicommutant hbic).pow_left 2).eq]

/-- Left--right symmetry of `Ring.IsPseudoDrazinInvertible`. -/
@[grind =] theorem isPseudoDrazinInvertible_op_iff {a : R} :
    IsPseudoDrazinInvertible (MulOpposite.op a) ↔ IsPseudoDrazinInvertible a :=
  ⟨fun ⟨y, hy⟩ ↦
      ⟨MulOpposite.unop y, isPseudoDrazinInverseOf_op_iff.mp (by rwa [MulOpposite.op_unop])⟩,
    fun ⟨x, hx⟩ ↦ ⟨MulOpposite.op x, isPseudoDrazinInverseOf_op_iff.mpr hx⟩⟩

/-- Left--right symmetry of `Ring.IsPseudoPolarRing`. -/
theorem isPseudoPolarRing_op_iff : IsPseudoPolarRing Rᵐᵒᵖ ↔ IsPseudoPolarRing R := by
  rw [isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible,
    isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible, MulOpposite.op_surjective.forall]
  simp only [isPseudoDrazinInvertible_op_iff]

end PseudoDrazinDefs

end Ring

/-! ### Bridges: Drazin, Strong $\pi$-Regular, Local Rings, Corners, and Ring Equivalences -/

section Bridges

/-- Every Drazin-invertible element of a ring $R$ is pseudo Drazin invertible, witnessed by its
Drazin inverse (Wang--Chen). -/
theorem IsDrazinInvertible.isPseudoDrazinInvertible {R : Type*} [Ring R] {a : R}
    (ha : IsDrazinInvertible a) : Ring.IsPseudoDrazinInvertible a := by
  obtain ⟨x, _, hx⟩ := ha
  exact ⟨x, fun y hy ↦ (hx.commute_of_commute (hy a (Set.mem_singleton a))).symm.eq,
    hx.mul_self, hx.isNilpotent_sub_sq_mul.mem_sqrtJacobson⟩

/-- When $a \in R$ is Drazin invertible, its pseudo Drazin inverse equals `drazinInverse a`. -/
theorem IsDrazinInvertible.pseudoDrazinInverse_eq_drazinInverse {R : Type*} [Ring R] {a : R}
    (ha : IsDrazinInvertible a) : Ring.pseudoDrazinInverse a = drazinInverse a := by
  have hx := ha.isDrazinInverseOf_drazinInverse
  have hp : Ring.IsPseudoDrazinInverseOf a (drazinInverse a) :=
    ⟨fun y hy ↦ (hx.commute_of_commute (hy a (Set.mem_singleton a))).symm.eq,
      hx.mul_self, hx.isNilpotent_sub_sq_mul.mem_sqrtJacobson⟩
  exact hp.eq_pseudoDrazinInverse.symm

/-- Every strongly $\pi$-regular ring is pseudo-polar (Wang--Chen). -/
instance (priority := 100) IsStronglyPiRegular.toIsPseudoPolarRing {R : Type*} [Ring R]
    [IsStronglyPiRegular R] : Ring.IsPseudoPolarRing R :=
  Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible.mpr fun a ↦ by
    obtain ⟨_, _, c, hac, ha⟩ := IsStronglyPiRegular.exists_commute_pow_eq_pow_succ_mul a
    exact (hac.isDrazinInvertible_of_pow_succ_mul_eq ha.symm).isPseudoDrazinInvertible

/-- Every (possibly noncommutative) local ring is pseudo-polar. -/
instance (priority := 100) IsLocalRing.instIsPseudoPolarRing {R : Type*} [Ring R]
    [IsLocalRing R] : Ring.IsPseudoPolarRing R where
  isPseudoPolarElem a := by
    by_cases hu : IsUnit a
    · exact ⟨0, IsIdempotentElem.zero, Set.zero_mem_centralizer, by simpa using hu,
        by simpa only [mul_zero] using Ring.zero_mem_sqrtJacobson⟩
    · have hJ : a ∈ Ring.jacobson R := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hu
      have h1a : IsUnit (a + 1) := by
        simpa [add_comm] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ 1
      exact ⟨1, IsIdempotentElem.one, Set.one_mem_centralizer, h1a,
        by simpa only [mul_one] using Ring.mem_sqrtJacobson_of_mem_jacobson hJ⟩

/-- For an idempotent $e \in R$ and $a \in e R e$, if $a$ is pseudo Drazin invertible in $R$,
then $a$ is pseudo Drazin invertible in the corner ring $e R e$ (Wang--Chen). -/
theorem IsIdempotentElem.isPseudoDrazinInvertible_corner {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) {a : he.Corner} (ha : Ring.IsPseudoDrazinInvertible a.val) :
    Ring.IsPseudoDrazinInvertible a := by
  obtain ⟨x, hx⟩ := ha
  have hec : e ∈ Set.centralizer ({a.val} : Set R) := fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm, he.corner_val_mul, he.mul_corner_val]
  have hex_comm : e * x = x * e := hx.1 e hec
  have hex : e * x = x := by
    calc e * x = e * (x * a.val * x) := by rw [hx.2.1]
      _ = (e * x) * a.val * x := by simp only [mul_assoc]
      _ = x * (e * a.val) * x := by rw [hex_comm, mul_assoc x e a.val]
      _ = x := by rw [he.mul_corner_val, hx.2.1]
  let x' : he.Corner := ⟨x, (Subsemigroup.mem_corner_iff he).mpr ⟨hex, hex_comm.symm.trans hex⟩⟩
  refine ⟨x', fun y hy ↦ Subtype.ext ?_, Subtype.ext hx.2.1, ?_⟩
  · exact hx.1 y.val fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      exact congrArg Subtype.val (hy a (Set.mem_singleton a))
  · rw [he.mem_sqrtJacobson_corner_iff, IsIdempotentElem.Corner.val_sub,
      IsIdempotentElem.Corner.val_mul,
      show (a ^ 2).val = a.val ^ 2 by rw [sq, IsIdempotentElem.Corner.val_mul, ← sq]]
    exact hx.2.2

/-- An element $a$ of a corner ring $e R e$ is pseudo Drazin invertible in $e R e$ if and only if
its ambient element $a \in R$ is pseudo Drazin invertible in $R$. -/
theorem IsIdempotentElem.isPseudoDrazinInvertible_corner_iff {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) {a : he.Corner} :
    Ring.IsPseudoDrazinInvertible a ↔ Ring.IsPseudoDrazinInvertible a.val := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, fun y hy ↦ ?_, congrArg Subtype.val hx.2.1, ?_⟩,
    he.isPseudoDrazinInvertible_corner⟩
  · have hya : a.val * y = y * a.val := hy a.val (Set.mem_singleton a.val)
    have hcomp : he.compress y ∈ Set.centralizer ({a} : Set he.Corner) := fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      apply Subtype.ext
      rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mul,
        IsIdempotentElem.val_compress]
      calc a.val * (e * y * e) = (a.val * e) * y * e := by simp only [mul_assoc]
        _ = (a.val * y) * e := by rw [he.corner_val_mul]
        _ = y * (a.val * e) := by rw [hya, mul_assoc]
        _ = y * a.val := by rw [he.corner_val_mul]
        _ = e * (a.val * y) := by rw [← hya, ← mul_assoc, he.mul_corner_val]
        _ = (e * y) * (e * a.val) := by rw [hya, he.mul_corner_val, mul_assoc]
        _ = (e * y * e) * a.val := by simp only [mul_assoc]
    have hcx : e * y * e * x.val = x.val * (e * y * e) := by
      simpa only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress] using
        congrArg Subtype.val (hx.1 (he.compress y) hcomp)
    have hax_eq : a.val * x.val = x.val * a.val := by
      simpa only [IsIdempotentElem.Corner.val_mul] using congrArg Subtype.val hx.commute.eq
    have hxax : x.val * a.val * x.val = x.val := by
      simpa only [IsIdempotentElem.Corner.val_mul] using congrArg Subtype.val hx.2.1
    have hx_right : x.val = a.val * x.val * x.val := by rw [hax_eq]; exact hxax.symm
    have hx_left : x.val = x.val * x.val * a.val := by
      rw [mul_assoc, ← hax_eq, ← mul_assoc]; exact hxax.symm
    have hyx_eq : y * x.val = x.val * y * e := by
      calc y * x.val = y * (a.val * x.val * x.val) := by rw [← hx_right]
        _ = (a.val * y) * (e * x.val) * x.val := by
            rw [he.mul_corner_val, hya]; simp only [mul_assoc]
        _ = a.val * ((e * y * e) * x.val) * x.val := by
            nth_rw 1 [← he.corner_val_mul a]; simp only [mul_assoc]
        _ = a.val * (x.val * (e * y * e)) * x.val := by rw [hcx]
        _ = a.val * x.val * ((e * y * e) * x.val) := by simp only [mul_assoc]
        _ = (a.val * x.val * x.val) * (e * y * e) := by rw [hcx]; simp only [mul_assoc]
        _ = x.val * y * e := by rw [← hx_right, ← mul_assoc, ← mul_assoc, he.corner_val_mul]
    have hxy_eq : x.val * y = e * y * x.val := by
      calc x.val * y = (x.val * x.val * a.val) * y := by rw [← hx_left]
        _ = x.val * (x.val * e) * (y * a.val) := by
            rw [he.corner_val_mul, ← hya]; simp only [mul_assoc]
        _ = x.val * (x.val * (e * y * e)) * a.val := by
            nth_rw 1 [← he.mul_corner_val a]; simp only [mul_assoc]
        _ = x.val * ((e * y * e) * x.val) * a.val := by rw [← hcx]
        _ = (e * y * e) * (x.val * x.val * a.val) := by
            rw [← mul_assoc x.val (e * y * e) x.val, ← hcx]; simp only [mul_assoc]
        _ = e * y * x.val := by rw [← hx_left, mul_assoc (e * y) e x.val, he.mul_corner_val]
    calc y * x.val = (e * y * x.val) * e := hyx_eq.trans (by rw [hxy_eq])
      _ = e * y * x.val := by rw [mul_assoc (e * y) x.val e, he.corner_val_mul]
      _ = x.val * y := hxy_eq.symm
  · have hmem := he.mem_sqrtJacobson_corner_iff.mp hx.2.2
    rw [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_mul,
      show (a ^ 2).val = a.val ^ 2 by rw [sq, IsIdempotentElem.Corner.val_mul, ← sq]] at hmem
    exact hmem

/-- **Corner hereditariness of pseudo-polar rings** (Wang--Chen): if $R$ is pseudo-polar and
$e \in R$ is idempotent, then the corner ring $e R e$ is pseudo-polar. -/
theorem IsIdempotentElem.isPseudoPolarRing_corner {R : Type*} [Ring R] [Ring.IsPseudoPolarRing R]
    {e : R} (he : IsIdempotentElem e) : Ring.IsPseudoPolarRing he.Corner :=
  Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible.mpr fun a ↦
    he.isPseudoDrazinInvertible_corner
      (Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible.mp inferInstance a.val)

/-- Ring isomorphisms preserve and reflect `Ring.IsPseudoDrazinInverseOf`. -/
@[grind =] theorem RingEquiv.isPseudoDrazinInverseOf_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) {a x : R} :
    Ring.IsPseudoDrazinInverseOf (e a) (e x) ↔ Ring.IsPseudoDrazinInverseOf a x := by
  have hbic_iff : e x ∈ Set.centralizer (Set.centralizer ({e a} : Set S)) ↔
      x ∈ Set.centralizer (Set.centralizer ({a} : Set R)) := by
    refine ⟨fun h c hc ↦ e.injective ?_, fun h c hc ↦ ?_⟩
    · rw [map_mul, map_mul]
      exact h (e c) fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm, ← map_mul, ← map_mul, hc a (Set.mem_singleton a)]
    · obtain ⟨c', rfl⟩ := e.surjective c
      rw [← map_mul, ← map_mul]
      exact congrArg e (h c' fun m hm ↦ e.injective <| by
        rw [Set.mem_singleton_iff.mp hm, map_mul, map_mul]
        exact hc (e a) (Set.mem_singleton (e a)))
  simp only [Ring.isPseudoDrazinInverseOf_iff, hbic_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← map_mul, ← map_mul, e.injective.eq_iff]
  · rw [← map_pow, ← map_mul, ← map_sub, e.mem_sqrtJacobson_iff]

/-- Ring isomorphisms preserve and reflect `Ring.IsPseudoDrazinInvertible`. -/
@[grind =] theorem RingEquiv.isPseudoDrazinInvertible_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) {a : R} :
    Ring.IsPseudoDrazinInvertible (e a) ↔ Ring.IsPseudoDrazinInvertible a :=
  ⟨fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := e.surjective y
      ⟨x, e.isPseudoDrazinInverseOf_iff.mp (hx ▸ hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, e.isPseudoDrazinInverseOf_iff.mpr hx⟩⟩

/-- Ring isomorphisms commute with `Ring.pseudoDrazinInverse`. -/
@[simp, grind =] theorem RingEquiv.map_pseudoDrazinInverse {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a : R) : e (Ring.pseudoDrazinInverse a) = Ring.pseudoDrazinInverse (e a) := by
  by_cases ha : Ring.IsPseudoDrazinInvertible a
  · exact (e.isPseudoDrazinInverseOf_iff.mpr
      ha.isPseudoDrazinInverseOf_pseudoDrazinInverse).eq_pseudoDrazinInverse
  · rw [Ring.pseudoDrazinInverse_eq_zero_of_not_isPseudoDrazinInvertible ha, map_zero,
      Ring.pseudoDrazinInverse_eq_zero_of_not_isPseudoDrazinInvertible
        (mt e.isPseudoDrazinInvertible_iff.mp ha)]

/-- Ring isomorphisms preserve and reflect `Ring.IsPseudoPolarRing`. -/
theorem RingEquiv.isPseudoPolarRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsPseudoPolarRing R ↔ Ring.IsPseudoPolarRing S := by
  rw [Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible,
    Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible, e.surjective.forall]
  simp only [e.isPseudoDrazinInvertible_iff]

end Bridges

/-! ### Upper-Triangular Matrices Over Commutative Local Rings -/

namespace Matrix

section UpperTriangularCommLocal

private def upperTriangularScalarHom (n : ℕ) (R : Type*) [CommRing R] :
    R →+* upperTriangularSubring (Fin n) R where
  toFun r := ⟨scalar (Fin n) r,
    diagonalSubring_le_upperTriangularSubring (diagonal_mem_diagonalSubring _)⟩
  map_one' := Subtype.ext (map_one (scalar (Fin n)))
  map_mul' r s := Subtype.ext (map_mul (scalar (Fin n)) r s)
  map_zero' := Subtype.ext (map_zero (scalar (Fin n)))
  map_add' r s := Subtype.ext (map_add (scalar (Fin n)) r s)

@[instance_reducible]
private def upperTriangularAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    Algebra R (upperTriangularSubring (Fin n) R) where
  smul r M := upperTriangularScalarHom n R r * M
  algebraMap := upperTriangularScalarHom n R
  commutes' r M := Subtype.ext (Algebra.commutes r M.val)
  smul_def' _ _ := rfl

private lemma aeval_upperTriangular_diag {n : ℕ} {R : Type*} [CommRing R]
    (A : upperTriangularSubring (Fin n) R) (p : R[X]) (i : Fin n) :
    let _ : Algebra R (upperTriangularSubring (Fin n) R) := upperTriangularAlgebra n R
    (Polynomial.aeval A p).val i i = Polynomial.eval (A.val i i) p := by
  let _ : Algebra R (upperTriangularSubring (Fin n) R) := upperTriangularAlgebra n R
  let diagHom : upperTriangularSubring (Fin n) R →ₐ[R] R :=
    { toFun M := M.val i i
      map_one' := Matrix.one_apply_eq i
      map_mul' M N := Matrix.mul_apply_diag_of_isUpperTriangular
        (mem_upperTriangularSubring.mp M.property) (mem_upperTriangularSubring.mp N.property) i
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' r := by change (scalar (Fin n) r) i i = r; simp [Matrix.scalar_apply] }
  change diagHom (Polynomial.aeval A p) = Polynomial.eval (A.val i i) p
  rw [← Polynomial.aeval_algHom_apply]
  rfl

private lemma aeval_prod_X_sub_diag_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : upperTriangularSubring (Fin n) R) :
    let _ : Algebra R (upperTriangularSubring (Fin n) R) := upperTriangularAlgebra n R
    Polynomial.aeval A (∏ i : Fin n, (Polynomial.X - Polynomial.C (A.val i i))) = 0 := by
  let _ : Algebra R (upperTriangularSubring (Fin n) R) := upperTriangularAlgebra n R
  have hstep : ∀ k ≤ n, ∀ r j : Fin n, j.val < k →
      (Polynomial.aeval A (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        (Polynomial.X - Polynomial.C (A.val i i)))).val r j = 0 := by
    intro k hk
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      let fk : Fin n := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
          insert fk (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, fk]; omega
      have hnotmem : fk ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by simp [fk]
      rw [hfilt, Finset.prod_insert hnotmem, mul_comm, map_mul]
      intro r j hj
      change ((Polynomial.aeval A (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
          (Polynomial.X - Polynomial.C (A.val i i)))).val *
        (Polynomial.aeval A (Polynomial.X - Polynomial.C (A.val fk fk))).val) r j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlk : l.val < k
      · rw [ih (Nat.le_of_succ_le hk) r l hlk, zero_mul]
      · have hB : (Polynomial.aeval A (Polynomial.X - Polynomial.C (A.val fk fk))).val l j = 0 := by
          have hBeq : (Polynomial.aeval A (Polynomial.X - Polynomial.C (A.val fk fk))).val =
              A.val - scalar (Fin n) (A.val fk fk) := by
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
          rw [hBeq, Matrix.sub_apply]
          by_cases hlj : j < l
          · rw [(mem_upperTriangularSubring.mp A.property) hlj, Matrix.scalar_apply,
              Matrix.diagonal_apply_ne _ (ne_of_gt hlj), sub_zero]
          · have heq_j : j = fk := Fin.ext (by
              have : l.val ≤ j.val := not_lt.mp hlj; dsimp [fk]; omega)
            have heq_l : l = fk := Fin.ext (by
              have : l.val ≤ j.val := not_lt.mp hlj; dsimp [fk]; omega)
            subst heq_j; subst heq_l; simp [Matrix.scalar_apply]
        rw [hB, mul_zero]
  apply Subtype.ext; ext r j
  have hall : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by ext i; simp
  rw [← hall]; exact hstep n le_rfl r j j.isLt

/-- **Wang--Chen upper-triangular pseudo-polarity theorem**: over any commutative local ring $R$
and any $n \in \mathbb{N}$, the ring `Matrix.upperTriangularSubring (Fin n) R` of $n \times n$
upper-triangular matrices over $R$ is pseudo-polar. -/
theorem isPseudoPolarRing_upperTriangularSubring_of_commLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] (n : ℕ) :
    Ring.IsPseudoPolarRing (upperTriangularSubring (Fin n) R) := by
  classical
  let _ : Algebra R (upperTriangularSubring (Fin n) R) := upperTriangularAlgebra n R
  refine ⟨fun A ↦ ?_⟩
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ IsUnit (A.val i i)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i ↦ IsUnit (A.val i i)
  let f : R[X] := ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (A.val i i))
  let g : R[X] := ∏ i ∈ S₁, (Polynomial.X - Polynomial.C (A.val i i))
  have hfg : f * g = ∏ i : Fin n, (Polynomial.X - Polynomial.C (A.val i i)) := by
    have hS₁ : S₁ = Finset.univ.filter fun i : Fin n ↦ ¬ ¬ IsUnit (A.val i i) := by
      ext i; simp [S₁]
    dsimp only [f, g]; rw [hS₁]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ ¬ IsUnit (A.val i i)) _
  have hcop : IsCoprime f g := by
    refine IsCoprime.prod_left fun i hi ↦ IsCoprime.prod_right fun j hj ↦ ?_
    have hi' : ¬ IsUnit (A.val i i) := (Finset.mem_filter.mp hi).2
    have hj' : IsUnit (A.val j j) := (Finset.mem_filter.mp hj).2
    have hba : IsUnit (A.val j j - A.val i i) := by
      by_contra hnu
      have hsum : ¬ IsUnit ((A.val j j - A.val i i) + A.val i i) := IsLocalRing.nonunits_add hnu hi'
      rw [sub_add_cancel] at hsum; exact hsum hj'
    obtain ⟨w, hw⟩ := hba
    refine ⟨Polynomial.C (↑w⁻¹ : R), -Polynomial.C (↑w⁻¹ : R), ?_⟩
    calc Polynomial.C (↑w⁻¹ : R) * (Polynomial.X - Polynomial.C (A.val i i)) +
          -Polynomial.C (↑w⁻¹ : R) * (Polynomial.X - Polynomial.C (A.val j j))
      _ = Polynomial.C (↑w⁻¹ : R) * Polynomial.C (A.val j j - A.val i i) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, ← hw, Units.inv_mul, map_one]
  obtain ⟨u, v, huv⟩ := hcop
  let P : upperTriangularSubring (Fin n) R := Polynomial.aeval A (v * g)
  have hdiagP (i : Fin n) : P.val i i = Polynomial.eval (A.val i i) (v * g) :=
    aeval_upperTriangular_diag A (v * g) i
  have hP_S₁ (i : Fin n) (hi : IsUnit (A.val i i)) : P.val i i = 0 := by
    rw [hdiagP i, Polynomial.eval_mul, show Polynomial.eval (A.val i i) g = 0 from by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (by simp),
      mul_zero]
  have hP_S₀ (i : Fin n) (hi : ¬ IsUnit (A.val i i)) : P.val i i = 1 := by
    have hf0 : Polynomial.eval (A.val i i) f = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (by simp)
    have h1 := congrArg (Polynomial.eval (A.val i i)) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hf0, mul_zero,
      zero_add] at h1
    rw [hdiagP i, Polynomial.eval_mul]; exact h1
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem, ← sub_eq_zero]
    have hsub : P * P - P = Polynomial.aeval A (-(u * v) * (f * g)) := by
      have hpoly : (v * g) * (v * g) - v * g = -(u * v) * (f * g) := by
        have hvg : v * g - 1 = -(u * f) := eq_neg_of_add_eq_zero_left (by linear_combination huv)
        calc (v * g) * (v * g) - v * g = (v * g) * (v * g - 1) := by ring
          _ = (v * g) * (-(u * f)) := by rw [hvg]
          _ = -(u * v) * (f * g) := by ring
      simpa only [P, ← map_mul, ← map_sub] using congrArg (Polynomial.aeval A) hpoly
    rw [hsub, map_mul, hfg, aeval_prod_X_sub_diag_eq_zero A, mul_zero]
  have hAP_unit : IsUnit (A + P) := by
    rw [PaperLib.Matrix.isUnit_upperTriangularSubring_iff_forall_diag]
    intro i; change IsUnit (A.val i i + P.val i i)
    by_cases hi : IsUnit (A.val i i)
    · rw [hP_S₁ i hi, add_zero]; exact hi
    · rw [hP_S₀ i hi]
      have hJ : A.val i i ∈ Ring.jacobson R :=
        TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hi
      simpa [add_comm] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ 1
  have hAP_rad : A * P ∈ Ring.sqrtJacobson (upperTriangularSubring (Fin n) R) := by
    refine Ring.mem_sqrtJacobson_of_mem_jacobson
      (PaperLib.Ring.mem_jacobson_upperTriangularSubring_iff_forall_diag.mpr fun i ↦ ?_)
    change (A.val * P.val) i i ∈ Ring.jacobson R
    rw [Matrix.mul_apply_diag_of_isUpperTriangular (mem_upperTriangularSubring.mp A.property)
      (mem_upperTriangularSubring.mp P.property)]
    by_cases hi : IsUnit (A.val i i)
    · rw [hP_S₁ i hi, mul_zero]; exact zero_mem _
    · rw [hP_S₀ i hi, mul_one]; exact TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hi
  exact ⟨P, hP_idem, Ring.aeval_mem_bicommutant A (v * g), hAP_unit, hAP_rad⟩

end UpperTriangularCommLocal

end Matrix

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma int_mem_sqrtJacobson_iff {a : ℤ} : a ∈ Ring.sqrtJacobson ℤ ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ Ring.zero_mem_sqrtJacobson⟩
  obtain ⟨k, _, hk⟩ := Ring.mem_sqrtJacobson_iff.mp ha
  have h3 := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hk 3
  rw [Int.isUnit_iff] at h3
  exact eq_zero_of_pow_eq_zero (by omega : a ^ k = 0)

/-- In $\mathbb{Z}$, the element $2$ is not pseudo Drazin invertible. -/
theorem Int.not_isPseudoDrazinInvertible_two : ¬ Ring.IsPseudoDrazinInvertible (2 : ℤ) := by
  rintro ⟨x, hx⟩
  have h0 : (2 : ℤ) - 2 ^ 2 * x = 0 := int_mem_sqrtJacobson_iff.mp hx.2.2
  omega

/-- The ring of integers $\mathbb{Z}$ is not pseudo-polar. -/
theorem Int.not_isPseudoPolarRing : ¬ Ring.IsPseudoPolarRing ℤ := fun h ↦
  Int.not_isPseudoDrazinInvertible_two
    (Ring.isPseudoDrazinInvertible_iff_isPseudoPolarElem.mpr (h.isPseudoPolarElem 2))

/-- The field of rational numbers $\mathbb{Q}$ is pseudo-polar. -/
theorem Rat.isPseudoPolarRing : Ring.IsPseudoPolarRing ℚ := inferInstance

/-- The finite local ring $\mathbb{Z} \mathbin{/} 4\mathbb{Z}$ is pseudo-polar. -/
theorem ZMod.isPseudoPolarRing_four : Ring.IsPseudoPolarRing (ZMod 4) := inferInstance

end Witnesses

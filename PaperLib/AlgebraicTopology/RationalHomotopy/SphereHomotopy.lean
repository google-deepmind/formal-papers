module

public import PaperLib.AlgebraicTopology.RationalHomotopy.EllipticSpace
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Geometry.Sphere.Circle

import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Basic
import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.Hurewicz
import PaperLib.AlgebraicTopology.RationalHomotopy.WhiteheadSerre
import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering

/-!
# Rational Homology and Homotopy Invariants of Spheres, Tori, and $\mathbb{RP}^2$

This module develops reusable rational homotopy invariants for Euclidean unit spheres
$S^n = \mathrm{sphere}(0, 1) \subseteq \mathbb{R}^{n+1}$, the complex circle $S^1$, finite tori
$(S^1)^r$, the real projective plane $\mathbb{RP}^2$, and topological spaces realizing rational
odd-sphere and even-sphere profiles:

1. **Euclidean sphere rational homology**: degreewise finite-dimensionality, Poincaré polynomials
   $P_{S^n}(t) = t^n + 1$ ($n \ge 1$) and $P_{S^0}(t) = 2$, total rational Betti number
   $\sum b_i(S^n; \mathbb{Q}) = 2$, and rational Euler characteristics $\chi(S^{2k+1}) = 0$ and
   $\chi(S^{2k}) = 2$.
2. **Complete rational homotopy of $S^1$ and finite tori**: unconditional computation of all
   homotopical Betti numbers, rational ellipticity, Poincaré and homotopical Poincaré polynomials,
   Euler characteristics, and strict Hilali inequalities on `Circle`, `S¹`, and `Fin r → Circle`.
3. **Low-degree and Hopf rational homotopy of higher spheres**: vanishing of
   `homotopicalBettiNumber S^n i` for $i < n$ ($n \ge 2$), unit rank in degree $n$, unit rank in
   degree $3$ for $S^2$, and the Hopf isomorphism $\beta^\pi_{m+3}(S^2) = \beta^\pi_{m+3}(S^3)$.
4. **Abelian fundamental groups and $\mathbb{RP}^2$ covering transfer**: direct rationalization
   formula for abelian $\pi_1(X, x)$, commutativity of $\pi_1(\mathbb{RP}^2, x)$, rational
   homology invariants of $\mathbb{RP}^2$, covering agreement
   $\beta^\pi_{m+2}(\mathbb{RP}^2) = \beta^\pi_{m+2}(S^2)$ (hence $\beta^\pi_3(\mathbb{RP}^2) = 1$),
   and equivalence of finite rational homotopy between $\mathbb{RP}^2$ and $S^2$.
5. **Rational odd and even sphere profiles**: intrinsic `Prop` predicates `IsRationalOddSphere` and
   `IsRationalEvenSphere`, complete polynomial/Betti/Euler/Hilali evaluations, homotopy invariance,
   unconditional `[Nontrivial]` positive and negative witnesses, and minimal higher-vanishing
   bridges to Euclidean spheres.

## Main definitions

* `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalOddSphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalEvenSphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalSphere`: rational odd-sphere, even-sphere,
  and general sphere profiles.

## Main results

* `PaperLib.AlgebraicTopology.RationalHomotopy.hasFiniteRationalHomology_sphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly_sphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly_sphere_zero`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.totalRationalBetti_sphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar_sphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar_oddSphere`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.rationalEulerChar_evenSphere`: rational homology
  invariants of Euclidean spheres.
* `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationallyElliptic_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalPoincarePoly_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.strictHilaliConjectureFor_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationallyElliptic_sphere_one`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.strictHilaliConjectureFor_sphere_one`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationallyElliptic_fin_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.strictHilaliConjectureFor_fin_circle`: complete
  rational invariants of circles and tori.
* `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_sphere_of_lt`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_sphere_self`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_sphere_two_three`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_sphere_two_eq_sphere_three`:
  low-degree and Hopf sphere homotopy.
* `PaperLib.AlgebraicTopology.RationalHomotopy.homotopicalBettiNumber_one_eq_finrank_of_comm`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.fundamentalGroup_realProjectiveSpace_two_comm`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.hasFiniteRationalHomology_realProjectiveSpace_two`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.poincarePoly_realProjectiveSpace_two`:
  abelian $\pi_1$ formula, $\mathbb{RP}^2$ rational homology, and $S^2 \to \mathbb{RP}^2$
  covering transfer ($\beta^\pi_3(\mathbb{RP}^2) = 1$,
  `2 ≤ totalHomotopicalBetti (RealProjectiveSpace 2)`, and finite rational homotopy equivalence
  with $S^2$).
* `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalOddSphere_circle`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalOddSphere_sphere_one`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.not_isRationalOddSphere_real`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.not_isRationalEvenSphere_real`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalOddSphere_sphere_of_vanish`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalEvenSphere_sphere_of_serre`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalEvenSphere_sphere_two_of_vanish`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalOddSphere_sphere_iff_vanish`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.isRationalEvenSphere_sphere_iff_serre`:
  rational sphere profile invariants, witnesses, and unconditional Euclidean sphere
  characterizations.

## References

* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Graduate Texts in
  Mathematics, vol. 205, Springer-Verlag, New York, 2001, `DOI: 10.1007/978-1-4613-0105-9`.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. (2) **54**
  (1951), 425–505, `DOI: 10.2307/1969485`.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, `DOI: 10.2307/1969789`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  `ISBN: 0-521-79540-0`.

## Tags

rational homotopy, sphere, torus, real projective plane, Serre finiteness, rational sphere
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Metric
open scoped TensorProduct Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.RationalHomotopy
open TauCeti

section PrivateHelpers

private lemma pathConnectedSpace_sphere_euclidean (n : ℕ) (hn : 1 ≤ n) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_cast
  omega

private lemma bettiNumber_rat_sphere_euclidean (n q : ℕ) :
    bettiNumber ℚ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) q =
      (if q = n then 1 else 0) + if q = 0 then 1 else 0 := by
  rw [bettiNumber_def, ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (M := ModuleCat.of ℚ ℚ) (d := n) (by simp) q, Module.finrank_self]

private lemma finite_singularHomology_sphere_euclidean (n q : ℕ) :
    Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) := by
  let h : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ TopCat.sphere.{0} n :=
    (sphereHomeomorphOfFinrankEq
      ((finrank_euclideanSpace_fin (n := n + 1)).trans
        (finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)).trans
      (diskBoundaryHomeomorph (n + 1)).symm
  exact Module.Finite.equiv
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).mapIso
      (TopCat.isoOfHomeo h)).symm.toLinearEquiv

private def abelianizationMulEquivOfComm {G : Type*} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) : Group.Abelianization G ≃* G :=
  let _ : CommGroup G := ⟨hcomm⟩
  { toFun := Group.Abelianization.lift (MonoidHom.id G)
    invFun := Group.Abelianization.of
    left_inv := fun x ↦ by
      obtain ⟨g, hg⟩ := Group.Abelianization.exists_eq_ofMul_of (Additive.ofMul x)
      have hxg : x = Group.Abelianization.of g := congrArg Additive.toMul hg
      rw [hxg]
      simp
    right_inv := fun g ↦ by simp
    map_mul' := map_mul _ }

private def additiveMultiplicativeAddEquiv (A : Type*) [AddCommGroup A] :
    Additive (Multiplicative A) ≃+ A where
  toFun a := Multiplicative.toAdd a.toMul
  invFun a := Additive.ofMul (Multiplicative.ofAdd a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piOneCircleRatTensorEquiv (z : Circle) :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup Circle z))) ≃ₗ[ℚ] ℚ :=
  let e1 : FundamentalGroup Circle z ≃* Multiplicative ℤ := Circle.fundamentalGroupMulEquiv z
  have hcomm : ∀ a b : FundamentalGroup Circle z, a * b = b * a := fun a b ↦
    e1.injective (by rw [map_mul, map_mul, mul_comm])
  let e2 : Additive (Group.Abelianization (FundamentalGroup Circle z)) ≃+ ℤ :=
    ((abelianizationMulEquivOfComm hcomm).trans e1).toAdditive.trans
      (additiveMultiplicativeAddEquiv ℤ)
  e2.ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv

end PrivateHelpers

/-! ### Part 1: Rational Homology and Poincaré Invariants of Euclidean Spheres -/

section EuclideanSphereHomology

/-- Every Euclidean unit sphere $S^n \subseteq \mathbb{R}^{n+1}$ ($n \ge 0$) has finite rational
homology. -/
theorem hasFiniteRationalHomology_sphere (n : ℕ) :
    HasFiniteRationalHomology (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨fun q ↦ finite_singularHomology_sphere_euclidean n q, n, fun q hq ↦ ?_⟩
  rw [bettiNumber_rat_sphere_euclidean]
  have h1 : q ≠ n := by omega
  have h2 : q ≠ 0 := by omega
  simp [h1, h2]

/-- The rational Poincaré polynomial of $S^n$ for $n \ge 1$ is $t^n + 1$. -/
theorem poincarePoly_sphere {n : ℕ} (hn : 1 ≤ n) :
    poincarePoly (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = Polynomial.X ^ n + 1 := by
  ext q
  rw [coeff_poincarePoly (hasFiniteRationalHomology_sphere n), bettiNumber_rat_sphere_euclidean,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hqn : q = n <;> by_cases hq0 : q = 0 <;> simp_all [show n ≠ 0 by omega]

/-- The rational Poincaré polynomial of the $0$-sphere $S^0$ is the constant polynomial $2$. -/
@[simp]
theorem poincarePoly_sphere_zero :
    poincarePoly (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  ext q
  rw [coeff_poincarePoly (hasFiniteRationalHomology_sphere 0), bettiNumber_rat_sphere_euclidean]
  cases q with
  | zero => simp
  | succ m =>
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_succ]
    simp

/-- The total rational Betti number of every Euclidean sphere $S^n$ ($n \ge 0$) equals $2$. -/
@[simp]
theorem totalRationalBetti_sphere (n : ℕ) :
    totalRationalBetti (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = 2 := by
  have h := eval_one_poincarePoly (hasFiniteRationalHomology_sphere n)
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [poincarePoly_sphere_zero, Polynomial.eval_ofNat] at h
    exact_mod_cast h.symm
  · rw [poincarePoly_sphere (Nat.pos_of_ne_zero hn0), Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, one_pow] at h
    exact_mod_cast h.symm

/-- The rational Euler characteristic of $S^n$ equals $1 + (-1)^n$. -/
theorem rationalEulerChar_sphere (n : ℕ) :
    rationalEulerChar (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = 1 + (-1 : ℤ) ^ n := by
  rw [rationalEulerChar_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [poincarePoly_sphere_zero]; norm_num
  · rw [poincarePoly_sphere (Nat.pos_of_ne_zero hn0)]
    simp [add_comm]

/-- Every odd-dimensional Euclidean sphere $S^{2k+1}$ has rational Euler characteristic $0$. -/
@[simp]
theorem rationalEulerChar_oddSphere (k : ℕ) :
    rationalEulerChar (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) = 0 := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, rationalEulerChar_sphere,
    Odd.neg_one_pow ⟨k, rfl⟩]
  ring

/-- Every even-dimensional Euclidean sphere $S^{2k}$ ($k \ge 0$) has rational Euler
characteristic $2$. -/
@[simp]
theorem rationalEulerChar_evenSphere (k : ℕ) :
    rationalEulerChar (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 1))) 1) = 2 := by
  rw [rationalEulerChar_sphere, Even.neg_one_pow ⟨k, by omega⟩]
  ring

end EuclideanSphereHomology

/-! ### Part 2: Complete Rational Homotopy of Circles and Finite Tori -/

section CircleAndTorus

/-- The rational Betti numbers of `Circle` are $1$ in degrees $0$ and $1$ and $0$ otherwise. -/
@[simp]
theorem bettiNumber_rat_circle (n : ℕ) :
    bettiNumber ℚ Circle n = if n = 0 ∨ n = 1 then 1 else 0 := by
  have he := TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv
  rw [← he.bettiNumber_eq ℚ n, bettiNumber_rat_sphere_euclidean 1 n]
  rcases n with _ | _ | n <;> simp

/-- `Circle` has finite rational homology. -/
theorem hasFiniteRationalHomology_circle : HasFiniteRationalHomology Circle :=
  (hasFiniteRationalHomology_iff_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv).mp
    (hasFiniteRationalHomology_sphere 1)

/-- The homotopical Betti numbers of `Circle` are $1$ in degree $1$ and $0$ in all other degrees. -/
@[simp]
theorem homotopicalBettiNumber_circle (n : ℕ) :
    homotopicalBettiNumber Circle n = if n = 1 then 1 else 0 := by
  match n with
  | 0 => simp
  | 1 =>
    rw [homotopicalBettiNumber_one_eq_finrank (1 : Circle),
      (piOneCircleRatTensorEquiv 1).finrank_eq, Module.finrank_self]
    simp
  | m + 2 =>
    rw [homotopicalBettiNumber_add_two_eq_finrank (1 : Circle) m]
    have : Subsingleton (Additive (π_ (m + 2) Circle (1 : Circle))) :=
      Additive.toMul.subsingleton_congr.mpr inferInstance
    simp [Module.finrank_zero_of_subsingleton]

/-- `Circle` has finite rational homotopy. -/
theorem hasFiniteRationalHomotopy_circle : HasFiniteRationalHomotopy Circle := by
  rw [hasFiniteRationalHomotopy_iff_at (1 : Circle)]
  refine ⟨Module.Finite.equiv (piOneCircleRatTensorEquiv 1).symm, fun m ↦ ?_,
    1, fun n hn ↦ by simp [show n ≠ 1 by omega]⟩
  have : Subsingleton (Additive (π_ (m + 2) Circle (1 : Circle))) :=
    Additive.toMul.subsingleton_congr.mpr inferInstance
  infer_instance

/-- `Circle` is rationally elliptic. -/
theorem isRationallyElliptic_circle : IsRationallyElliptic Circle :=
  ⟨inferInstance, IsTopologicalGroup.isHomotopySimple,
    hasFiniteRationalHomology_circle, hasFiniteRationalHomotopy_circle⟩

/-- The rational Poincaré polynomial of `Circle` is $t + 1$. -/
@[simp]
theorem poincarePoly_circle : poincarePoly Circle = Polynomial.X + 1 := by
  rw [← poincarePoly_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv,
    poincarePoly_sphere (n := 1) le_rfl, pow_one]

/-- The homotopical Poincaré polynomial of `Circle` is $t$. -/
@[simp]
theorem homotopicalPoincarePoly_circle : homotopicalPoincarePoly Circle = Polynomial.X := by
  ext n
  rw [coeff_homotopicalPoincarePoly hasFiniteRationalHomotopy_circle, homotopicalBettiNumber_circle,
    Polynomial.coeff_X]
  by_cases h : n = 1 <;> simp [h]

/-- The total rational Betti number of `Circle` is $2$. -/
@[simp]
theorem totalRationalBetti_circle : totalRationalBetti Circle = 2 := by
  rw [← totalRationalBetti_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv,
    totalRationalBetti_sphere 1]

/-- The total homotopical Betti number of `Circle` is $1$. -/
@[simp]
theorem totalHomotopicalBetti_circle : totalHomotopicalBetti Circle = 1 := by
  have h := eval_one_homotopicalPoincarePoly hasFiniteRationalHomotopy_circle
  rw [homotopicalPoincarePoly_circle, Polynomial.eval_X] at h
  exact_mod_cast h.symm

/-- The rational Euler characteristic of `Circle` is $0$. -/
@[simp]
theorem rationalEulerChar_circle : rationalEulerChar Circle = 0 := by
  rw [rationalEulerChar_def, poincarePoly_circle]; simp

/-- The homotopical Euler characteristic of `Circle` is $-1$. -/
@[simp]
theorem homotopicalEulerChar_circle : homotopicalEulerChar Circle = -1 := by
  rw [homotopicalEulerChar_def, homotopicalPoincarePoly_circle]; simp

/-- `Circle` satisfies the strict Hilali inequality ($1 < 2$). -/
theorem strictHilaliConjectureFor_circle : StrictHilaliConjectureFor Circle := by
  rw [strictHilaliConjectureFor_iff, totalHomotopicalBetti_circle, totalRationalBetti_circle]
  omega

/-- The homotopical Betti numbers of the Euclidean unit circle $S^1 \subseteq \mathbb{R}^2$. -/
@[simp]
theorem homotopicalBettiNumber_sphere_one (n : ℕ) :
    homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) n =
      if n = 1 then 1 else 0 := by
  have := pathConnectedSpace_sphere_euclidean 1 le_rfl
  rw [homotopicalBettiNumber_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv n,
    homotopicalBettiNumber_circle]

/-- The Euclidean unit circle $S^1 \subseteq \mathbb{R}^2$ has finite rational homotopy. -/
theorem hasFiniteRationalHomotopy_sphere_one :
    HasFiniteRationalHomotopy (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have := pathConnectedSpace_sphere_euclidean 1 le_rfl
  let he := TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv
  exact (hasFiniteRationalHomotopy_iff_of_homotopyEquiv he).mpr
    hasFiniteRationalHomotopy_circle

/-- The Euclidean unit circle $S^1 \subseteq \mathbb{R}^2$ is rationally elliptic. -/
theorem isRationallyElliptic_sphere_one :
    IsRationallyElliptic (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (isRationallyElliptic_iff_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv).mpr
    isRationallyElliptic_circle

/-- The homotopical Poincaré polynomial of $S^1 \subseteq \mathbb{R}^2$ is $t$. -/
@[simp]
theorem homotopicalPoincarePoly_sphere_one :
    homotopicalPoincarePoly (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = Polynomial.X := by
  have := pathConnectedSpace_sphere_euclidean 1 le_rfl
  rw [homotopicalPoincarePoly_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv,
    homotopicalPoincarePoly_circle]

/-- The total homotopical Betti number of $S^1 \subseteq \mathbb{R}^2$ is $1$. -/
@[simp]
theorem totalHomotopicalBetti_sphere_one :
    totalHomotopicalBetti (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
  have := pathConnectedSpace_sphere_euclidean 1 le_rfl
  rw [totalHomotopicalBetti_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv,
    totalHomotopicalBetti_circle]

/-- The homotopical Euler characteristic of $S^1 \subseteq \mathbb{R}^2$ is $-1$. -/
@[simp]
theorem homotopicalEulerChar_sphere_one :
    homotopicalEulerChar (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = -1 := by
  have := pathConnectedSpace_sphere_euclidean 1 le_rfl
  rw [homotopicalEulerChar_eq_of_homotopyEquiv
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv,
    homotopicalEulerChar_circle]

/-- The Euclidean unit circle $S^1$ satisfies the strict Hilali inequality. -/
theorem strictHilaliConjectureFor_sphere_one :
    StrictHilaliConjectureFor (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [strictHilaliConjectureFor_iff, totalHomotopicalBetti_sphere_one, totalRationalBetti_sphere]
  omega

/-- Every finite torus `Fin r → Circle` is rationally elliptic. -/
theorem isRationallyElliptic_fin_circle (r : ℕ) : IsRationallyElliptic (Fin r → Circle) :=
  isRationallyElliptic_circle.fin_fun r

/-- The rational Poincaré polynomial of the $r$-torus `Fin r → Circle` is $(t + 1)^r$. -/
@[simp]
theorem poincarePoly_fin_circle (r : ℕ) :
    poincarePoly (Fin r → Circle) = (Polynomial.X + 1) ^ r := by
  rw [poincarePoly_fin_fun hasFiniteRationalHomology_circle, poincarePoly_circle]

/-- The homotopical Poincaré polynomial of the $r$-torus `Fin r → Circle` is $r \cdot t$. -/
@[simp]
theorem homotopicalPoincarePoly_fin_circle (r : ℕ) :
    homotopicalPoincarePoly (Fin r → Circle) = (r : Polynomial ℤ) * Polynomial.X := by
  rw [homotopicalPoincarePoly_fin_fun hasFiniteRationalHomotopy_circle,
    homotopicalPoincarePoly_circle]

/-- The total rational Betti number of the $r$-torus `Fin r → Circle` is $2^r$. -/
@[simp]
theorem totalRationalBetti_fin_circle (r : ℕ) : totalRationalBetti (Fin r → Circle) = 2 ^ r := by
  rw [totalRationalBetti_fin_fun hasFiniteRationalHomology_circle, totalRationalBetti_circle]

/-- The total homotopical Betti number of the $r$-torus `Fin r → Circle` is $r$. -/
@[simp]
theorem totalHomotopicalBetti_fin_circle (r : ℕ) : totalHomotopicalBetti (Fin r → Circle) = r := by
  rw [totalHomotopicalBetti_fin_fun hasFiniteRationalHomotopy_circle, totalHomotopicalBetti_circle,
    mul_one]

/-- Every finite torus `Fin r → Circle` satisfies the strict Hilali inequality ($r < 2^r$). -/
theorem strictHilaliConjectureFor_fin_circle (r : ℕ) :
    StrictHilaliConjectureFor (Fin r → Circle) := by
  rw [strictHilaliConjectureFor_iff, totalHomotopicalBetti_fin_circle,
    totalRationalBetti_fin_circle]
  exact Nat.lt_two_pow_self

end CircleAndTorus

/-! ### Part 3: Low-Degree and Hopf Rational Homotopy of Higher Spheres -/

section HigherSpheres

/-- For $n \ge 2$ and $i < n$, the $i$-th homotopical Betti number of $S^n$ vanishes. -/
theorem homotopicalBettiNumber_sphere_of_lt {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) i = 0 := by
  have := simplyConnectedSpace_sphere_euclideanSpace hn
  match i with
  | 0 => exact homotopicalBettiNumber_zero _
  | 1 => exact homotopicalBettiNumber_one_eq_zero_of_simplyConnectedSpace _
  | m + 2 =>
    obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    rw [homotopicalBettiNumber_add_two_eq_finrank x m]
    have hsub : Subsingleton (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using hi) x
    have : Subsingleton (Additive
        (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x)) :=
      Additive.toMul.subsingleton_congr.mpr hsub
    exact Module.finrank_zero_of_subsingleton

/-- For every $n \ge 1$, the $n$-th homotopical Betti number of $S^n$ equals $1$. -/
theorem homotopicalBettiNumber_sphere_self {n : ℕ} (hn : 1 ≤ n) :
    homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n = 1 := by
  match n with
  | 1 => simp
  | m + 2 =>
    have := pathConnectedSpace_sphere_euclidean (m + 2) (by omega)
    obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1))
    rw [homotopicalBettiNumber_add_two_eq_finrank x m]
    let e : (ℚ ⊗[ℤ] Additive (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1) x)) ≃ₗ[ℚ]
        ℚ :=
      (homotopyGroupSphereAddEquiv (n := m) (EuclideanSpace.basisFun (Fin (m + 3)) ℝ)
        x).ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv
    exact e.finrank_eq.trans (Module.finrank_self ℚ)

/-- The third homotopical Betti number of $S^2$ equals $1$ (from $\pi_3(S^2) \simeq^+ \mathbb{Z}$
via the complex Hopf fibration). -/
@[simp]
theorem homotopicalBettiNumber_sphere_two_three :
    homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 = 1 := by
  have := pathConnectedSpace_sphere_euclidean 2 (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  rw [homotopicalBettiNumber_add_two_eq_finrank x 1]
  let e : (ℚ ⊗[ℤ] Additive (π_ 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x)) ≃ₗ[ℚ] ℚ :=
    (piThreeSphereTwoAddEquiv x).ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv
  exact e.finrank_eq.trans (Module.finrank_self ℚ)

/-- In all degrees $m + 3 \ge 3$, $S^2$ and $S^3$ have identical homotopical Betti numbers (via
the complex Hopf fibration $S^1 \to S^3 \to S^2$). -/
theorem homotopicalBettiNumber_sphere_two_eq_sphere_three (m : ℕ) :
    homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (m + 3) =
      homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 3) := by
  have := pathConnectedSpace_sphere_euclidean 2 (by omega)
  have := pathConnectedSpace_sphere_euclidean 3 (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  rw [homotopicalBettiNumber_add_two_eq_finrank (euclideanHopfMap x) (m + 1),
    homotopicalBettiNumber_add_two_eq_finrank x (m + 1)]
  exact (sphere3ToSphere2PiMulEquiv m x).symm.toAdditive.finrank_ratTensor_eq

end HigherSpheres

/-! ### Part 4: Abelian Fundamental Groups and $\mathbb{RP}^2$ Covering Transfer -/

section AbelianPiOneAndRP2

/-- On a path-connected space with abelian fundamental group at $x$, the first homotopical Betti
number equals $\dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \pi_1(X, x))$ directly without
passing to the abelianization. -/
theorem homotopicalBettiNumber_one_eq_finrank_of_comm {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (hcomm : ∀ a b : FundamentalGroup X x, a * b = b * a) :
    let _ : CommGroup (FundamentalGroup X x) := ⟨hcomm⟩
    homotopicalBettiNumber X 1 = Module.finrank ℚ (ℚ ⊗[ℤ] Additive (FundamentalGroup X x)) := by
  let _ : CommGroup (FundamentalGroup X x) := ⟨hcomm⟩
  rw [homotopicalBettiNumber_one_eq_finrank x]
  exact (abelianizationMulEquivOfComm hcomm).toAdditive.finrank_ratTensor_eq

/-- The fundamental group of $\mathbb{RP}^2$ at every basepoint is abelian (isomorphic to
$\mathbb{Z}^\times$). -/
theorem fundamentalGroup_realProjectiveSpace_two_comm (x : RealProjectiveSpace 2)
    (a b : FundamentalGroup (RealProjectiveSpace 2) x) : a * b = b * a :=
  (RealProjectiveSpace.fundamentalGroupMulEquivAt 2 le_rfl x).injective
    (by rw [map_mul, map_mul, mul_comm])

/-- $\mathbb{RP}^2$ has finite rational homology. -/
theorem hasFiniteRationalHomology_realProjectiveSpace_two :
    HasFiniteRationalHomology (RealProjectiveSpace 2) := by
  refine ⟨fun n ↦ ?_, 0, fun n hn ↦ by simp [show n ≠ 0 by omega]⟩
  match n with
  | 0 =>
    exact Module.Finite.equiv
      (asIso ((TopCat.of (RealProjectiveSpace 2)).singularHomology₀ε
        (ModuleCat.of ℚ ℚ))).symm.toLinearEquiv
  | k + 1 =>
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (RealProjectiveSpace 2))) :=
      ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_rat_realProjectiveSpace_two k)
    infer_instance

/-- The rational Poincaré polynomial of $\mathbb{RP}^2$ is $1$. -/
@[simp]
theorem poincarePoly_realProjectiveSpace_two : poincarePoly (RealProjectiveSpace 2) = 1 := by
  ext n
  rw [coeff_poincarePoly hasFiniteRationalHomology_realProjectiveSpace_two,
    bettiNumber_rat_realProjectiveSpace_two, Polynomial.coeff_one]
  split_ifs <;> simp

/-- The first homotopical Betti number of $\mathbb{RP}^2$ vanishes (since $\pi_1(\mathbb{RP}^2)
\simeq^* \mathbb{Z}^\times$ is finite torsion). -/
@[simp]
theorem homotopicalBettiNumber_one_realProjectiveSpace_two :
    homotopicalBettiNumber (RealProjectiveSpace 2) 1 = 0 := by
  rw [homotopicalBettiNumber_one_eq_bettiNumber, bettiNumber_rat_realProjectiveSpace_two]
  simp

/-- Covering-space agreement: in every degree $m + 2 \ge 2$, $\mathbb{RP}^2$ and $S^2$ have the
same homotopical Betti numbers. -/
theorem homotopicalBettiNumber_realProjectiveSpace_two_add_two (m : ℕ) :
    homotopicalBettiNumber (RealProjectiveSpace 2) (m + 2) =
      homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (m + 2) := by
  have := pathConnectedSpace_sphere_euclidean 2 (by omega)
  obtain ⟨v⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  rw [homotopicalBettiNumber_add_two_eq_finrank (RealProjectiveSpace.mk 2 v) m,
    homotopicalBettiNumber_add_two_eq_finrank v m]
  exact ((RealProjectiveSpace.isCoveringMap_mk 2).homotopyGroupPiMulEquiv v m).symm.toAdditive
    |>.finrank_ratTensor_eq

/-- The third homotopical Betti number of $\mathbb{RP}^2$ equals $1$. -/
@[simp]
theorem homotopicalBettiNumber_three_realProjectiveSpace_two :
    homotopicalBettiNumber (RealProjectiveSpace 2) 3 = 1 := by
  rw [homotopicalBettiNumber_realProjectiveSpace_two_add_two 1,
    homotopicalBettiNumber_sphere_two_three]

/-- $\mathbb{RP}^2$ has finite rational homotopy if and only if its universal cover $S^2$ does. -/
theorem hasFiniteRationalHomotopy_realProjectiveSpace_two_iff_sphere_two :
    HasFiniteRationalHomotopy (RealProjectiveSpace 2) ↔
      HasFiniteRationalHomotopy (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  obtain ⟨v⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  rw [hasFiniteRationalHomotopy_iff_at (RealProjectiveSpace.mk 2 v),
    hasFiniteRationalHomotopy_iff_at v]
  have h1_rp2 : Module.Finite ℚ
      (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup (RealProjectiveSpace 2)
        (RealProjectiveSpace.mk 2 v)))) := by
    have hfin := hasFiniteRationalHomology_realProjectiveSpace_two.finite 1
    exact Module.Finite.equiv (HurewiczOne.rationalHurewiczOneEquiv (RealProjectiveSpace 2)
      (RealProjectiveSpace.mk 2 v)).symm
  have h1_s2 : Module.Finite ℚ
      (ℚ ⊗[ℤ] Additive (Group.Abelianization
        (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v))) := by
    have hfin := (hasFiniteRationalHomology_sphere 2).finite 1
    exact Module.Finite.equiv (HurewiczOne.rationalHurewiczOneEquiv
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v).symm
  have hfin_iff : (∀ m : ℕ, Module.Finite ℚ
        (ℚ ⊗[ℤ] Additive (π_ (m + 2) (RealProjectiveSpace 2) (RealProjectiveSpace.mk 2 v)))) ↔
      (∀ m : ℕ, Module.Finite ℚ
        (ℚ ⊗[ℤ] Additive (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) v))) :=
    forall_congr' fun m ↦
      ((RealProjectiveSpace.isCoveringMap_mk 2).homotopyGroupPiMulEquiv v
        m).symm.toAdditive.finite_ratTensor_iff
  have hbd_iff : (∃ N : ℕ, ∀ n > N, homotopicalBettiNumber (RealProjectiveSpace 2) n = 0) ↔
      (∃ N : ℕ, ∀ n > N,
        homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) n = 0) := by
    constructor <;> rintro ⟨N, hN⟩ <;> refine ⟨max N 1, fun n hn ↦ ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [← homotopicalBettiNumber_realProjectiveSpace_two_add_two]
      exact hN (m + 2) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [homotopicalBettiNumber_realProjectiveSpace_two_add_two]
      exact hN (m + 2) (by omega)
  simp only [h1_rp2, h1_s2, true_and, hfin_iff, hbd_iff]

/-- Whenever $\mathbb{RP}^2$ has finite rational homotopy, its total homotopical Betti number is
at least $2$ (from $\beta^\pi_2(\mathbb{RP}^2) = 1$ and $\beta^\pi_3(\mathbb{RP}^2) = 1$). -/
theorem two_le_totalHomotopicalBetti_realProjectiveSpace_two
    (hRP2 : HasFiniteRationalHomotopy (RealProjectiveSpace 2)) :
    2 ≤ totalHomotopicalBetti (RealProjectiveSpace 2) := by
  have hfin : (Function.support (homotopicalBettiNumber (RealProjectiveSpace 2))).Finite :=
    hRP2.finite_support_homotopicalBettiNumber
  have h2 : homotopicalBettiNumber (RealProjectiveSpace 2) 2 = 1 :=
    homotopicalBettiNumber_two_realProjectiveSpace_two
  have h3 : homotopicalBettiNumber (RealProjectiveSpace 2) 3 = 1 :=
    homotopicalBettiNumber_three_realProjectiveSpace_two
  have hsub : ({2, 3} : Finset ℕ) ⊆ hfin.toFinset := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rcases hi with rfl | rfl <;> omega
  have hle : ∑ i ∈ ({2, 3} : Finset ℕ), homotopicalBettiNumber (RealProjectiveSpace 2) i ≤
      ∑ i ∈ hfin.toFinset, homotopicalBettiNumber (RealProjectiveSpace 2) i :=
    Finset.sum_le_sum_of_subset hsub
  have hsum_eq :
      ∑ i ∈ ({2, 3} : Finset ℕ), homotopicalBettiNumber (RealProjectiveSpace 2) i = 2 := by
    simp [h2, h3]
  rw [totalHomotopicalBetti_def, finsum_eq_sum _ hfin]
  omega

end AbelianPiOneAndRP2

/-! ### Part 5: Rational Odd and Even Sphere Profiles and Real-Sphere Bridges -/

section RationalSphereProfiles

/-- A topological space $X$ has the *rational odd $(2k+1)$-sphere profile* if it is rationally
elliptic with rational Betti numbers concentrated in degrees $0$ and $2k+1$ (each of rank $1$) and
homotopical Betti numbers concentrated in degree $2k+1$ (of rank $1$). -/
@[expose] def IsRationalOddSphere (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  IsRationallyElliptic X ∧
    (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k + 1 then 1 else 0) ∧
    (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k + 1 then 1 else 0)

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalOddSphere`. -/
theorem isRationalOddSphere_def (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsRationalOddSphere X k =
      (IsRationallyElliptic X ∧
        (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k + 1 then 1 else 0) ∧
        (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k + 1 then 1 else 0)) := rfl

/-- Characterization of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalOddSphere`. -/
@[grind =]
theorem isRationalOddSphere_iff (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsRationalOddSphere X k ↔
      IsRationallyElliptic X ∧
        (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k + 1 then 1 else 0) ∧
        (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k + 1 then 1 else 0) := Iff.rfl

/-- A topological space $X$ has the *rational even $(2k)$-sphere profile* ($k \ge 1$) if it is
rationally elliptic with rational Betti numbers concentrated in degrees $0$ and $2k$ (each of
rank $1$) and homotopical Betti numbers concentrated in degrees $2k$ and $4k - 1$ (each of
rank $1$). -/
@[expose] def IsRationalEvenSphere (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  1 ≤ k ∧ IsRationallyElliptic X ∧
    (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k then 1 else 0) ∧
    (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k ∨ i = 4 * k - 1 then 1 else 0)

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalEvenSphere`. -/
theorem isRationalEvenSphere_def (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsRationalEvenSphere X k =
      (1 ≤ k ∧ IsRationallyElliptic X ∧
        (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k then 1 else 0) ∧
        (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k ∨ i = 4 * k - 1 then 1 else 0)) := rfl

/-- Characterization of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalEvenSphere`. -/
@[grind =]
theorem isRationalEvenSphere_iff (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsRationalEvenSphere X k ↔
      1 ≤ k ∧ IsRationallyElliptic X ∧
        (∀ i : ℕ, bettiNumber ℚ X i = if i = 0 ∨ i = 2 * k then 1 else 0) ∧
        (∀ i : ℕ, homotopicalBettiNumber X i = if i = 2 * k ∨ i = 4 * k - 1 then 1 else 0) :=
  Iff.rfl

section OddSphereAPI

variable {X : Type} [TopologicalSpace X] {k : ℕ} (hX : IsRationalOddSphere X k)

include hX in
/-- A rational odd $(2k+1)$-sphere is rationally elliptic. -/
theorem IsRationalOddSphere.isRationallyElliptic : IsRationallyElliptic X := hX.1

include hX in
/-- The rational Poincaré polynomial of a rational odd $(2k+1)$-sphere is $t^{2k+1} + 1$. -/
theorem IsRationalOddSphere.poincarePoly_eq : poincarePoly X = Polynomial.X ^ (2 * k + 1) + 1 := by
  ext n
  rw [coeff_poincarePoly hX.1.hasFiniteRationalHomology, hX.2.1 n, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases h0 : n = 0 <;> by_cases h1 : n = 2 * k + 1 <;> simp_all

include hX in
/-- The homotopical Poincaré polynomial of a rational odd $(2k+1)$-sphere is $t^{2k+1}$. -/
theorem IsRationalOddSphere.homotopicalPoincarePoly_eq :
    homotopicalPoincarePoly X = Polynomial.X ^ (2 * k + 1) := by
  ext n
  rw [coeff_homotopicalPoincarePoly hX.1.hasFiniteRationalHomotopy, hX.2.2 n,
    Polynomial.coeff_X_pow]
  split_ifs <;> simp

include hX in
/-- The total rational Betti number of a rational odd $(2k+1)$-sphere equals $2$. -/
theorem IsRationalOddSphere.totalRationalBetti_eq : totalRationalBetti X = 2 := by
  have h := eval_one_poincarePoly hX.1.hasFiniteRationalHomology
  rw [hX.poincarePoly_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow] at h
  exact_mod_cast h.symm

include hX in
/-- The total homotopical Betti number of a rational odd $(2k+1)$-sphere equals $1$. -/
theorem IsRationalOddSphere.totalHomotopicalBetti_eq : totalHomotopicalBetti X = 1 := by
  have h := eval_one_homotopicalPoincarePoly hX.1.hasFiniteRationalHomotopy
  rw [hX.homotopicalPoincarePoly_eq, Polynomial.eval_pow, Polynomial.eval_X, one_pow] at h
  exact_mod_cast h.symm

include hX in
/-- The rational Euler characteristic of a rational odd $(2k+1)$-sphere equals $0$. -/
theorem IsRationalOddSphere.rationalEulerChar_eq : rationalEulerChar X = 0 := by
  rw [rationalEulerChar_def, hX.poincarePoly_eq, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Odd.neg_one_pow ⟨k, rfl⟩]
  ring

include hX in
/-- The homotopical Euler characteristic of a rational odd $(2k+1)$-sphere equals $-1$. -/
theorem IsRationalOddSphere.homotopicalEulerChar_eq : homotopicalEulerChar X = -1 := by
  rw [homotopicalEulerChar_def, hX.homotopicalPoincarePoly_eq, Polynomial.eval_pow,
    Polynomial.eval_X, Odd.neg_one_pow ⟨k, rfl⟩]

include hX in
/-- Every rational odd $(2k+1)$-sphere satisfies the strict Hilali inequality. -/
theorem IsRationalOddSphere.strictHilaliConjectureFor : StrictHilaliConjectureFor X := by
  rw [strictHilaliConjectureFor_iff, hX.totalHomotopicalBetti_eq, hX.totalRationalBetti_eq]
  omega

end OddSphereAPI

section EvenSphereAPI

variable {X : Type} [TopologicalSpace X] {k : ℕ} (hX : IsRationalEvenSphere X k)

include hX in
/-- A rational even $(2k)$-sphere is rationally elliptic. -/
theorem IsRationalEvenSphere.isRationallyElliptic : IsRationallyElliptic X := hX.2.1

include hX in
/-- The rational Poincaré polynomial of a rational even $(2k)$-sphere is $t^{2k} + 1$. -/
theorem IsRationalEvenSphere.poincarePoly_eq : poincarePoly X = Polynomial.X ^ (2 * k) + 1 := by
  have hk : 1 ≤ k := hX.1
  ext n
  rw [coeff_poincarePoly hX.2.1.hasFiniteRationalHomology, hX.2.2.1 n, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases h0 : n = 0 <;> by_cases h1 : n = 2 * k <;> simp_all [show 2 * k ≠ 0 by omega]

include hX in
/-- The homotopical Poincaré polynomial of a rational even $(2k)$-sphere is
$t^{4k-1} + t^{2k}$. -/
theorem IsRationalEvenSphere.homotopicalPoincarePoly_eq :
    homotopicalPoincarePoly X = Polynomial.X ^ (4 * k - 1) + Polynomial.X ^ (2 * k) := by
  have hk : 1 ≤ k := hX.1
  have hne : 2 * k ≠ 4 * k - 1 := by omega
  ext n
  rw [coeff_homotopicalPoincarePoly hX.2.1.hasFiniteRationalHomotopy, hX.2.2.2 n,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  by_cases h1 : n = 2 * k <;> by_cases h2 : n = 4 * k - 1 <;> simp_all

include hX in
/-- The total rational Betti number of a rational even $(2k)$-sphere equals $2$. -/
theorem IsRationalEvenSphere.totalRationalBetti_eq : totalRationalBetti X = 2 := by
  have h := eval_one_poincarePoly hX.2.1.hasFiniteRationalHomology
  rw [hX.poincarePoly_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow] at h
  exact_mod_cast h.symm

include hX in
/-- The total homotopical Betti number of a rational even $(2k)$-sphere equals $2$. -/
theorem IsRationalEvenSphere.totalHomotopicalBetti_eq : totalHomotopicalBetti X = 2 := by
  have h := eval_one_homotopicalPoincarePoly hX.2.1.hasFiniteRationalHomotopy
  rw [hX.homotopicalPoincarePoly_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, one_pow] at h
  exact_mod_cast h.symm

include hX in
/-- The rational Euler characteristic of a rational even $(2k)$-sphere equals $2$. -/
theorem IsRationalEvenSphere.rationalEulerChar_eq : rationalEulerChar X = 2 := by
  rw [rationalEulerChar_def, hX.poincarePoly_eq, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Even.neg_one_pow ⟨k, by omega⟩]
  ring

include hX in
/-- The homotopical Euler characteristic of a rational even $(2k)$-sphere equals $0$. -/
theorem IsRationalEvenSphere.homotopicalEulerChar_eq : homotopicalEulerChar X = 0 := by
  have hk : 1 ≤ k := hX.1
  rw [homotopicalEulerChar_def, hX.homotopicalPoincarePoly_eq, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
    Odd.neg_one_pow ⟨2 * k - 1, by omega⟩, Even.neg_one_pow ⟨k, by omega⟩]
  ring

include hX in
/-- Every rational even $(2k)$-sphere satisfies the Hilali inequality ($2 \le 2$). -/
theorem IsRationalEvenSphere.hilaliConjectureFor : HilaliConjectureFor X := by
  rw [hilaliConjectureFor_iff, hX.totalHomotopicalBetti_eq, hX.totalRationalBetti_eq]

end EvenSphereAPI

/-- Homotopy invariance of `IsRationalOddSphere`. -/
theorem isRationalOddSphere_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    IsRationalOddSphere X k ↔ IsRationalOddSphere Y k := by
  constructor <;> intro h
  · have := h.1.1; have := e.pathConnectedSpace
    exact ⟨(isRationallyElliptic_iff_of_homotopyEquiv e).mp h.1,
      fun i ↦ by rw [← e.bettiNumber_eq ℚ i]; exact h.2.1 i,
      fun i ↦ by
        rw [← homotopicalBettiNumber_eq_of_homotopyEquiv e i]
        exact h.2.2 i⟩
  · have := h.1.1; have := e.symm.pathConnectedSpace
    exact ⟨(isRationallyElliptic_iff_of_homotopyEquiv e).mpr h.1,
      fun i ↦ by rw [e.bettiNumber_eq ℚ i]; exact h.2.1 i,
      fun i ↦ by
        rw [homotopicalBettiNumber_eq_of_homotopyEquiv e i]
        exact h.2.2 i⟩

/-- Homotopy invariance of `IsRationalEvenSphere`. -/
theorem isRationalEvenSphere_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    IsRationalEvenSphere X k ↔ IsRationalEvenSphere Y k := by
  constructor <;> intro h
  · have := h.2.1.1; have := e.pathConnectedSpace
    exact ⟨h.1, (isRationallyElliptic_iff_of_homotopyEquiv e).mp h.2.1,
      fun i ↦ by rw [← e.bettiNumber_eq ℚ i]; exact h.2.2.1 i,
      fun i ↦ by
        rw [← homotopicalBettiNumber_eq_of_homotopyEquiv e i]
        exact h.2.2.2 i⟩
  · have := h.2.1.1; have := e.symm.pathConnectedSpace
    exact ⟨h.1, (isRationallyElliptic_iff_of_homotopyEquiv e).mpr h.2.1,
      fun i ↦ by rw [e.bettiNumber_eq ℚ i]; exact h.2.2.1 i,
      fun i ↦ by
        rw [homotopicalBettiNumber_eq_of_homotopyEquiv e i]
        exact h.2.2.2 i⟩

/-- Positive `[Nontrivial]` witness: `Circle` is a rational odd $1$-sphere. -/
theorem isRationalOddSphere_circle : IsRationalOddSphere Circle 0 :=
  ⟨isRationallyElliptic_circle, fun i ↦ by simp, fun i ↦ by simp⟩

/-- Positive `[Nontrivial]` witness: the Euclidean circle $S^1 \subseteq \mathbb{R}^2$ is a
rational odd $1$-sphere. -/
theorem isRationalOddSphere_sphere_one :
    IsRationalOddSphere (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 :=
  (isRationalOddSphere_iff_of_homotopyEquiv
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv 0).mpr isRationalOddSphere_circle

/-- Negative `[Nontrivial]` witness: `ℝ` is not a rational odd $(2k+1)$-sphere for any $k$. -/
theorem not_isRationalOddSphere_real (k : ℕ) : ¬IsRationalOddSphere ℝ k := by
  intro h
  have h0 := h.2.1 (2 * k + 1)
  simp at h0

/-- Negative `[Nontrivial]` witness: `ℝ` is not a rational even $(2k)$-sphere for any $k$. -/
theorem not_isRationalEvenSphere_real (k : ℕ) : ¬IsRationalEvenSphere ℝ k := by
  intro h
  have hk := h.1
  have h0 := h.2.2.1 (2 * k)
  simp [show 2 * k ≠ 0 by omega] at h0

/-- Negative `[Nontrivial]` witness: `Circle` is not a rational even $(2k)$-sphere for any $k$. -/
theorem not_isRationalEvenSphere_circle (k : ℕ) : ¬IsRationalEvenSphere Circle k := by
  intro h
  have h1 := h.2.2.1 1
  simp [show (1 : ℕ) ≠ 2 * k by omega] at h1

/-- Bridge to Euclidean odd spheres: an odd sphere $S^{2k+1}$ whose rationalized homotopy groups
vanish above degree $2k+1$ (Serre's finiteness input) has the rational odd $(2k+1)$-sphere profile.
For $k = 0$, see `isRationalOddSphere_sphere_one` unconditionally. -/
theorem isRationalOddSphere_sphere_of_vanish {k : ℕ}
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1)
    (hvan : ∀ m : ℕ, 2 * k + 1 < m + 2 →
      Subsingleton (ℚ ⊗[ℤ] Additive
        (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀))) :
    IsRationalOddSphere (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact isRationalOddSphere_sphere_one
  · have hge2 : 2 ≤ 2 * k + 1 := by omega
    have := simplyConnectedSpace_sphere_euclideanSpace hge2
    have hpc : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) :=
      pathConnectedSpace_sphere_euclidean (2 * k + 1) (by omega)
    have hsimp :
        _root_.TopologicalSpace.IsHomotopySimple
          (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) :=
      _root_.TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace
    have hH : HasFiniteRationalHomology (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) :=
      hasFiniteRationalHomology_sphere (2 * k + 1)
    have hbetti : ∀ i : ℕ,
        bettiNumber ℚ (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) i =
          if i = 0 ∨ i = 2 * k + 1 then 1 else 0 := fun i ↦ by
      rw [bettiNumber_rat_sphere_euclidean (2 * k + 1) i]
      by_cases h0 : i = 0 <;> by_cases h1 : i = 2 * k + 1 <;> simp_all
    have hpiBetti : ∀ i : ℕ,
        homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) i =
          if i = 2 * k + 1 then 1 else 0 := fun i ↦ by
      rcases lt_trichotomy i (2 * k + 1) with hlt | rfl | hgt
      · rw [homotopicalBettiNumber_sphere_of_lt (n := 2 * k + 1) hge2 hlt]
        simp [hlt.ne]
      · rw [homotopicalBettiNumber_sphere_self (n := 2 * k + 1) (by omega)]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        rw [homotopicalBettiNumber_add_two_eq_finrank x₀ m]
        have := hvan m hgt
        simp [Module.finrank_zero_of_subsingleton, hgt.ne']
    have hpiFin :
        HasFiniteRationalHomotopy (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) := by
      rw [hasFiniteRationalHomotopy_iff_at x₀]
      refine ⟨?_, fun m ↦ ?_, 2 * k + 1,
        fun n hn ↦ by rw [hpiBetti]; simp [show n ≠ 2 * k + 1 by omega]⟩
      · have := hH.finite 1
        exact Module.Finite.equiv (HurewiczOne.rationalHurewiczOneEquiv _ x₀).symm
      · rcases lt_trichotomy (m + 2) (2 * k + 1) with hlt | heq | hgt
        · have hsub : Subsingleton (π_ (m + 2)
              (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀) :=
            subsingleton_homotopyGroup_sphere_of_lt (n := 2 * k + 1) (by simp)
              (by simpa using hlt) x₀
          have : Subsingleton (Additive (π_ (m + 2)
              (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀)) :=
            Additive.toMul.subsingleton_congr.mpr hsub
          infer_instance
        · obtain rfl : m = 2 * k - 1 := by omega
          let b := (EuclideanSpace.basisFun (Fin (2 * k + 2)) ℝ).reindex
            (finCongr (by omega : 2 * k + 2 = (2 * k - 1) + 3))
          let e : (ℚ ⊗[ℤ] Additive (π_ (2 * k - 1 + 2)
              (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀)) ≃ₗ[ℚ] ℚ :=
            (homotopyGroupSphereAddEquiv (n := 2 * k - 1) b x₀).ratTensorEquiv.trans
              TensorProduct.ratTensorIntEquiv
          exact Module.Finite.equiv e.symm
        · have := hvan m hgt; infer_instance
    exact ⟨⟨hpc, hsimp, hH, hpiFin⟩, hbetti, hpiBetti⟩

/-- Bridge to Euclidean even spheres: an even sphere $S^{2(k+1)}$ ($k \ge 0$) with
$\pi_{4k+3}(S^{2(k+1)}) \otimes \mathbb{Q} \simeq_{\mathbb{Q}} \mathbb{Q}$ and vanishing
rationalized homotopy in all other degrees above $2(k+1)$ (Serre's finiteness input) has the
rational even $2(k+1)$-sphere profile. -/
theorem isRationalEvenSphere_sphere_of_serre (k : ℕ)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1)
    (htop : Nonempty ((ℚ ⊗[ℤ] Additive
      (π_ (4 * k + 3) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) ≃ₗ[ℚ] ℚ))
    (hvan : ∀ m : ℕ, 2 * (k + 1) < m + 2 → m ≠ 4 * k + 1 →
      Subsingleton (ℚ ⊗[ℤ] Additive
        (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀))) :
    IsRationalEvenSphere (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) (k + 1) := by
  have hge2 : 2 ≤ 2 * (k + 1) := by omega
  have := simplyConnectedSpace_sphere_euclideanSpace hge2
  have hpc : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
    pathConnectedSpace_sphere_euclidean (2 * (k + 1)) (by omega)
  have hsimp :
      _root_.TopologicalSpace.IsHomotopySimple
        (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
    _root_.TopologicalSpace.isHomotopySimple_of_simplyConnectedSpace
  have hH : HasFiniteRationalHomology (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
    hasFiniteRationalHomology_sphere (2 * (k + 1))
  have hbetti : ∀ i : ℕ,
      bettiNumber ℚ (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) i =
        if i = 0 ∨ i = 2 * (k + 1) then 1 else 0 := fun i ↦ by
    rw [bettiNumber_rat_sphere_euclidean (2 * (k + 1)) i]
    by_cases h0 : i = 0 <;> by_cases h1 : i = 2 * (k + 1) <;>
      simp_all [show 2 * (k + 1) ≠ 0 by omega]
  obtain ⟨eTop⟩ := htop
  have h4k : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hpiBetti : ∀ i : ℕ,
      homotopicalBettiNumber (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) i =
        if i = 2 * (k + 1) ∨ i = 4 * (k + 1) - 1 then 1 else 0 := fun i ↦ by
    rw [h4k]
    rcases lt_trichotomy i (2 * (k + 1)) with hlt | rfl | hgt
    · rw [homotopicalBettiNumber_sphere_of_lt (n := 2 * (k + 1)) hge2 hlt]
      simp [show i ≠ 2 * (k + 1) by omega, show i ≠ 4 * k + 3 by omega]
    · rw [homotopicalBettiNumber_sphere_self (n := 2 * (k + 1)) (by omega)]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      by_cases hm : m = 4 * k + 1
      · subst hm
        have hfr : Module.finrank ℚ (ℚ ⊗[ℤ] Additive
            (π_ (4 * k + 3) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) = 1 :=
          eTop.finrank_eq.trans (Module.finrank_self ℚ)
        rw [homotopicalBettiNumber_add_two_eq_finrank x₀ (4 * k + 1)]
        exact hfr.trans (by simp [show 4 * k + 1 + 2 = 4 * k + 3 by omega])
      · rw [homotopicalBettiNumber_add_two_eq_finrank x₀ m]
        have := hvan m hgt hm
        simp [Module.finrank_zero_of_subsingleton, hgt.ne', hm]
  have hpiFin :
      HasFiniteRationalHomotopy (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) := by
    rw [hasFiniteRationalHomotopy_iff_at x₀]
    refine ⟨?_, fun m ↦ ?_, 4 * k + 3, fun n hn ↦ by
      rw [hpiBetti]; simp [show n ≠ 2 * (k + 1) by omega, show n ≠ 4 * (k + 1) - 1 by omega]⟩
    · have := hH.finite 1
      exact Module.Finite.equiv (HurewiczOne.rationalHurewiczOneEquiv _ x₀).symm
    · rcases lt_trichotomy (m + 2) (2 * (k + 1)) with hlt | heq | hgt
      · have hsub : Subsingleton (π_ (m + 2)
            (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀) :=
          subsingleton_homotopyGroup_sphere_of_lt (n := 2 * (k + 1)) (by simp)
            (by simpa using hlt) x₀
        have : Subsingleton (Additive (π_ (m + 2)
            (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) :=
          Additive.toMul.subsingleton_congr.mpr hsub
        infer_instance
      · obtain rfl : m = 2 * k := by omega
        let b := (EuclideanSpace.basisFun (Fin (2 * (k + 1) + 1)) ℝ).reindex
          (finCongr (by omega : 2 * (k + 1) + 1 = 2 * k + 3))
        let e : (ℚ ⊗[ℤ] Additive (π_ (2 * k + 2)
            (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) ≃ₗ[ℚ] ℚ :=
          (homotopyGroupSphereAddEquiv (n := 2 * k) b x₀).ratTensorEquiv.trans
            TensorProduct.ratTensorIntEquiv
        exact Module.Finite.equiv e.symm
      · by_cases hm : m = 4 * k + 1
        · subst hm
          exact Module.Finite.equiv eTop.symm
        · have := hvan m hgt hm; infer_instance
  exact ⟨Nat.succ_pos k, ⟨hpc, hsimp, hH, hpiFin⟩, hbetti, hpiBetti⟩

/-- Specialized bridge for $S^2$: since $\pi_3(S^2) \simeq^+ \mathbb{Z}$ is already proved via the
complex Hopf fibration, vanishing of $\pi_{m+4}(S^2) \otimes \mathbb{Q}$ for all $m \ge 0$ suffices
for `IsRationalEvenSphere S^2 1`. -/
theorem isRationalEvenSphere_sphere_two_of_vanish
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hvan : ∀ m : ℕ, Subsingleton (ℚ ⊗[ℤ] Additive
      (π_ (m + 4) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀))) :
    IsRationalEvenSphere (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 := by
  refine isRationalEvenSphere_sphere_of_serre 0 x₀
    ⟨(piThreeSphereTwoAddEquiv x₀).ratTensorEquiv.trans TensorProduct.ratTensorIntEquiv⟩
    fun m hgt hne ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  exact hvan r

/-- A topological space $X$ is a *rational sphere* if it realizes either a rational odd sphere
profile $S^{2k+1}$ or a rational even sphere profile $S^{2k}$ ($k \ge 1$). -/
@[expose] def IsRationalSphere (X : Type) [TopologicalSpace X] : Prop :=
  (∃ k : ℕ, IsRationalOddSphere X k) ∨ (∃ k : ℕ, IsRationalEvenSphere X k)

/-- Definitional expansion of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalSphere`. -/
theorem isRationalSphere_def (X : Type) [TopologicalSpace X] :
    IsRationalSphere X =
      ((∃ k : ℕ, IsRationalOddSphere X k) ∨ (∃ k : ℕ, IsRationalEvenSphere X k)) := rfl

/-- Characterization of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalSphere`. -/
@[grind =]
theorem isRationalSphere_iff (X : Type) [TopologicalSpace X] :
    IsRationalSphere X ↔
      (∃ k : ℕ, IsRationalOddSphere X k) ∨ (∃ k : ℕ, IsRationalEvenSphere X k) := Iff.rfl

/-- Every rational sphere is rationally elliptic. -/
theorem IsRationalSphere.isRationallyElliptic {X : Type} [TopologicalSpace X]
    (hX : IsRationalSphere X) : IsRationallyElliptic X := by
  rcases hX with ⟨_, hodd⟩ | ⟨_, heven⟩
  · exact hodd.isRationallyElliptic
  · exact heven.isRationallyElliptic

/-- Every rational sphere has total rational Betti number $2$. -/
theorem IsRationalSphere.totalRationalBetti_eq {X : Type} [TopologicalSpace X]
    (hX : IsRationalSphere X) : totalRationalBetti X = 2 := by
  rcases hX with ⟨_, hodd⟩ | ⟨_, heven⟩
  · exact hodd.totalRationalBetti_eq
  · exact heven.totalRationalBetti_eq

/-- Every rational sphere satisfies the Hilali inequality (`1 ≤ 2` or `2 ≤ 2`). -/
theorem IsRationalSphere.hilaliConjectureFor {X : Type} [TopologicalSpace X]
    (hX : IsRationalSphere X) : HilaliConjectureFor X := by
  rcases hX with ⟨_, hodd⟩ | ⟨_, heven⟩
  · exact hodd.strictHilaliConjectureFor.hilaliConjectureFor
  · exact heven.hilaliConjectureFor

/-- Homotopy invariance of
`PaperLib.AlgebraicTopology.RationalHomotopy.IsRationalSphere`. -/
theorem isRationalSphere_iff_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    IsRationalSphere X ↔ IsRationalSphere Y := by
  simp only [isRationalSphere_iff]
  exact or_congr
    (exists_congr fun k ↦ isRationalOddSphere_iff_of_homotopyEquiv e k)
    (exists_congr fun k ↦ isRationalEvenSphere_iff_of_homotopyEquiv e k)

/-- Positive witness: `Circle` is a rational sphere. -/
theorem isRationalSphere_circle : IsRationalSphere Circle :=
  Or.inl ⟨0, isRationalOddSphere_circle⟩

/-- Positive witness: the Euclidean unit circle $S^1 \subseteq \mathbb{R}^2$ is a rational
sphere. -/
theorem isRationalSphere_sphere_one :
    IsRationalSphere (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Or.inl ⟨0, isRationalOddSphere_sphere_one⟩

/-- Negative witness: `ℝ` is not a rational sphere. -/
theorem not_isRationalSphere_real : ¬IsRationalSphere ℝ := by
  rintro (⟨k, h⟩ | ⟨k, h⟩)
  · exact not_isRationalOddSphere_real k h
  · exact not_isRationalEvenSphere_real k h

/-- Every rational odd $(2k+1)$-sphere is a rational sphere. -/
theorem IsRationalOddSphere.isRationalSphere {X : Type} [TopologicalSpace X] {k : ℕ}
    (hX : IsRationalOddSphere X k) : IsRationalSphere X :=
  Or.inl ⟨k, hX⟩

/-- Every rational even $(2k)$-sphere is a rational sphere. -/
theorem IsRationalEvenSphere.isRationalSphere {X : Type} [TopologicalSpace X] {k : ℕ}
    (hX : IsRationalEvenSphere X k) : IsRationalSphere X :=
  Or.inr ⟨k, hX⟩

/-- Equivalence between `IsRationalOddSphere S^{2k+1} k` and vanishing of all rationalized
higher homotopy groups above degree $2k+1$. -/
theorem isRationalOddSphere_sphere_iff_vanish (k : ℕ) :
    IsRationalOddSphere (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) k ↔
      ∀ (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) (m : ℕ),
        2 * k + 1 < m + 2 →
        Subsingleton (ℚ ⊗[ℤ] Additive
          (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀)) := by
  refine ⟨fun hodd x₀ m hgt ↦ ?_, fun hvan ↦ ?_⟩
  · have hpi := hodd.2.2 (m + 2)
    have hfin := hodd.1.hasFiniteRationalHomotopy.finite_pi x₀ m
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) :=
      hodd.1.1
    rw [homotopicalBettiNumber_add_two_eq_finrank x₀ m] at hpi
    have hzero : Module.finrank ℚ (ℚ ⊗[ℤ] Additive
        (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) x₀)) = 0 := by
      rw [hpi]; split_ifs <;> omega
    exact Module.finrank_zero_iff.mp hzero
  · have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1) :=
      pathConnectedSpace_sphere_euclidean (2 * k + 1) (by omega)
    obtain ⟨x₀⟩ :=
      (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (2 * k + 2))) 1))
    exact isRationalOddSphere_sphere_of_vanish x₀ (hvan x₀)

/-- Equivalence between `IsRationalEvenSphere S^{2(k+1)} (k + 1)` and Serre's rational
homotopy rank conditions on $S^{2(k+1)}$. -/
theorem isRationalEvenSphere_sphere_iff_serre (k : ℕ) :
    IsRationalEvenSphere (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) (k + 1) ↔
      ∀ (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1),
        Nonempty ((ℚ ⊗[ℤ] Additive
          (π_ (4 * k + 3)
            (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) ≃ₗ[ℚ] ℚ) ∧
        ∀ m : ℕ, 2 * (k + 1) < m + 2 → m ≠ 4 * k + 1 →
          Subsingleton (ℚ ⊗[ℤ] Additive
            (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) := by
  refine ⟨fun heven x₀ ↦ ⟨?_, fun m hgt hne ↦ ?_⟩, fun hSerre ↦ ?_⟩
  · have hpi := heven.2.2.2 (4 * k + 3)
    have hfin : Module.Finite ℚ (ℚ ⊗[ℤ] Additive
        (π_ (4 * k + 1 + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) :=
      heven.2.1.hasFiniteRationalHomotopy.finite_pi x₀ (4 * k + 1)
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
      heven.2.1.1
    have heq : 4 * k + 1 + 2 = 4 * k + 3 := by omega
    let eCast : (ℚ ⊗[ℤ] Additive
        (π_ (4 * k + 1 + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) ≃ₗ[ℚ]
        (ℚ ⊗[ℤ] Additive
          (π_ (4 * k + 3) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) :=
      (HomotopyGroup.congrMulEquiv (finCongr heq)).toAdditive.ratTensorEquiv
    have : Module.Finite ℚ (ℚ ⊗[ℤ] Additive
        (π_ (4 * k + 3) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) :=
      Module.Finite.equiv eCast
    have hfr : Module.finrank ℚ (ℚ ⊗[ℤ] Additive
        (π_ (4 * k + 3) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) = 1 := by
      have h1 : Module.finrank ℚ (ℚ ⊗[ℤ] Additive
          (π_ (4 * k + 1 + 2)
            (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) = 1 := by
        rw [← homotopicalBettiNumber_add_two_eq_finrank x₀ (4 * k + 1), heq, hpi]
        split_ifs <;> omega
      exact eCast.symm.finrank_eq.trans h1
    exact ⟨LinearEquiv.ofFinrankEq _ _ (hfr.trans (Module.finrank_self ℚ).symm)⟩
  · have hpi := heven.2.2.2 (m + 2)
    have hfin := heven.2.1.hasFiniteRationalHomotopy.finite_pi x₀ m
    have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
      heven.2.1.1
    rw [homotopicalBettiNumber_add_two_eq_finrank x₀ m] at hpi
    have hzero : Module.finrank ℚ (ℚ ⊗[ℤ] Additive
        (π_ (m + 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) x₀)) = 0 := by
      rw [hpi]; split_ifs <;> omega
    exact Module.finrank_zero_iff.mp hzero
  · have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1) :=
      pathConnectedSpace_sphere_euclidean (2 * (k + 1)) (by omega)
    obtain ⟨x₀⟩ :=
      (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (2 * (k + 1) + 1))) 1))
    exact isRationalEvenSphere_sphere_of_serre k x₀ (hSerre x₀).1 (hSerre x₀).2

end RationalSphereProfiles

end PaperLib.AlgebraicTopology.RationalHomotopy

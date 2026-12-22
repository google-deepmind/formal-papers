module

public import PaperLib.InformationTheory.Coding.ReedMullerDistance
public import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
public import TauCeti.Algebra.MvPolynomial.AffineMap
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delsarte–Goethals–MacWilliams Polynomials, Minimum Weight, and Support Uniqueness

This module develops the forward theory of Delsarte–Goethals–MacWilliams (1970) minimum-weight
polynomials for generalized $q$-ary Reed–Muller codes `TauCeti.reedMullerCode F (ν : ℤ) m` over an
arbitrary finite field $F$ of cardinality $q = \lvert F\rvert$, together with support uniqueness for
minimum-weight codewords of general linear codes and affine polynomial pullbacks.

## Main declarations

* `ReedMuller.linearPart`, `ReedMuller.linearPart_def`, `ReedMuller.linearPart_apply`,
  `ReedMuller.linearPart_apply_eq_eval_homogeneousComponent`, `ReedMuller.affinePoly`,
  `ReedMuller.affinePoly_def`, `ReedMuller.eval_affinePoly`, `ReedMuller.totalDegree_affinePoly_le`,
  `ReedMuller.linearPart_affinePoly`, `ReedMuller.coeff_zero_affinePoly`,
  `ReedMuller.eq_affinePoly_of_totalDegree_le_one`, `ReedMuller.eval_eq_linearPart_add_coeff_zero`,
  `ReedMuller.linearIndependent_linearPart_iff_cons_one`,
  `ReedMuller.linearIndependent_linearPart_iff_finCons_one`,
  `ReedMuller.linearIndependent_of_linearIndependent_linearPart`,
  `ReedMuller.totalDegree_eq_one_of_linearIndependent_linearPart`.
* `ReedMuller.dgmPoly`, `ReedMuller.dgmPoly_def`, `ReedMuller.dgmPoly_zero_right`,
  `ReedMuller.eval_dgmPoly`, `ReedMuller.IsDgmMinWeightPoly`, `ReedMuller.isDgmMinWeightPoly_def`,
  `ReedMuller.isDgmMinWeightPoly_iff`, `ReedMuller.isDgmMinWeightPoly_zero_iff`,
  `ReedMuller.isDgmMinWeightPoly_pos_iff`, `ReedMuller.isDgmMinWeightPoly_C_mul`.
* `ReedMuller.le_of_isDgmMinWeightPoly`, `ReedMuller.lt_of_isDgmMinWeightPoly_pos`,
  `ReedMuller.totalDegree_of_isDgmMinWeightPoly`,
  `ReedMuller.eval_mem_reedMullerCode_of_isDgmMinWeightPoly`,
  `ReedMuller.hammingNorm_evalFuncLinearMap_of_isDgmMinWeightPoly`,
  `ReedMuller.evalFuncLinearMap_ne_zero_of_isDgmMinWeightPoly`.
* `ReedMuller.exists_smul_eq_of_hammingNorm_eq_hammingMinDist`.
* `ReedMuller.totalDegree_compMvPolynomial_le`,
  `ReedMuller.isHomogeneous_compMvPolynomial_toAffineMap`,
  `ReedMuller.linearPart_compMvPolynomial`, `ReedMuller.isDgmMinWeightPoly_compAffine`,
  `ReedMuller.comp_affine_mem_and_hammingNorm`, `ReedMuller.exists_dgm_pullback_affine`.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ReedMuller

open Finset MvPolynomial TauCeti
open scoped BigOperators

/-! ### 1. Affine linear polynomials and Delsarte–Goethals–MacWilliams polynomials -/

section AffineAndDgm

/-- The homogeneous degree-1 linear part of a multivariate polynomial `ℓ : MvPolynomial (Fin m) F`,
viewed as an $F$-linear functional on `Fin m → F`. -/
def linearPart {F : Type*} [CommSemiring F] {m : ℕ} (ℓ : MvPolynomial (Fin m) F) :
    Module.Dual F (Fin m → F) :=
  ∑ j : Fin m, ℓ.coeff (Finsupp.single j 1) • LinearMap.proj j

/-- Definitional formula for `ReedMuller.linearPart`. -/
theorem linearPart_def {F : Type*} [CommSemiring F] {m : ℕ} (ℓ : MvPolynomial (Fin m) F) :
    linearPart ℓ = ∑ j : Fin m, ℓ.coeff (Finsupp.single j 1) • LinearMap.proj j :=
  (rfl)

@[simp]
theorem linearPart_apply {F : Type*} [CommSemiring F] {m : ℕ} (ℓ : MvPolynomial (Fin m) F)
    (x : Fin m → F) :
    linearPart ℓ x = ∑ j : Fin m, ℓ.coeff (Finsupp.single j 1) * x j := by
  simp [linearPart_def, smul_eq_mul]

private def linearPartLinearMap (F : Type*) [CommSemiring F] (m : ℕ) :
    MvPolynomial (Fin m) F →ₗ[F] Module.Dual F (Fin m → F) where
  toFun := linearPart
  map_add' f g := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem linearPart_zero {F : Type*} [CommSemiring F] {m : ℕ} :
    linearPart (0 : MvPolynomial (Fin m) F) = 0 :=
  map_zero (linearPartLinearMap F m)

@[simp]
theorem linearPart_add {F : Type*} [CommSemiring F] {m : ℕ} (f g : MvPolynomial (Fin m) F) :
    linearPart (f + g) = linearPart f + linearPart g :=
  map_add (linearPartLinearMap F m) f g

@[simp]
theorem linearPart_smul {F : Type*} [CommSemiring F] {m : ℕ} (c : F)
    (f : MvPolynomial (Fin m) F) :
    linearPart (c • f) = c • linearPart f :=
  map_smul (linearPartLinearMap F m) c f

@[simp]
theorem linearPart_neg {F : Type*} [CommRing F] {m : ℕ} (f : MvPolynomial (Fin m) F) :
    linearPart (-f) = -linearPart f :=
  map_neg (linearPartLinearMap F m) f

@[simp]
theorem linearPart_sub {F : Type*} [CommRing F] {m : ℕ} (f g : MvPolynomial (Fin m) F) :
    linearPart (f - g) = linearPart f - linearPart g :=
  map_sub (linearPartLinearMap F m) f g

@[simp]
theorem linearPart_sum {F ι : Type*} [CommSemiring F] {m : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m) F) :
    linearPart (∑ i ∈ s, f i) = ∑ i ∈ s, linearPart (f i) :=
  map_sum (linearPartLinearMap F m) f s

@[simp]
theorem linearPart_C {F : Type*} [CommSemiring F] {m : ℕ} (c : F) :
    linearPart (MvPolynomial.C c : MvPolynomial (Fin m) F) = 0 := by
  refine LinearMap.ext fun x ↦ (linearPart_apply _ x).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
  have hne : Finsupp.single j 1 ≠ (0 : Fin m →₀ ℕ) :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]

@[simp]
theorem linearPart_one {F : Type*} [CommSemiring F] {m : ℕ} :
    linearPart (1 : MvPolynomial (Fin m) F) = 0 :=
  linearPart_C 1

@[simp]
theorem linearPart_X {F : Type*} [CommSemiring F] {m : ℕ} (j : Fin m) :
    linearPart (MvPolynomial.X j : MvPolynomial (Fin m) F) = LinearMap.proj j := by
  classical
  refine LinearMap.ext fun x ↦ ?_
  rw [linearPart_apply, LinearMap.proj_apply]
  have hterm : ∀ k : Fin m,
      (MvPolynomial.X j : MvPolynomial (Fin m) F).coeff (Finsupp.single k 1) * x k =
        if k = j then x j else 0 := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : Finsupp.single k 1 ≠ Finsupp.single j 1 := fun h ↦
        hkj ((Finsupp.single_left_inj one_ne_zero).mp h)
      rw [MvPolynomial.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp

private lemma eq_single_of_ne_zero_of_sum_le_one {m : ℕ} {d : Fin m →₀ ℕ} (hd0 : d ≠ 0)
    (hd1 : (d.sum fun _ e ↦ e) ≤ 1) : ∃ j : Fin m, d = Finsupp.single j 1 := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hdj_pos : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hsum : (d.sum fun _ e ↦ e) = ∑ k : Fin m, d k :=
    Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)
  have hdj_le := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (f := d)
  refine ⟨j, Finsupp.ext fun k ↦ ?_⟩
  by_cases hkj : k = j
  · subst hkj; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkj]
    by_contra hdk
    have hpair : d j + d k ≤ ∑ i : Fin m, d i :=
      Finset.sum_pair (Ne.symm hkj) (f := d) ▸
        Finset.sum_le_sum_of_subset (fun _ _ ↦ Finset.mem_univ _)
    have := Nat.pos_of_ne_zero hdk
    omega

/-- Evaluating `ReedMuller.linearPart ℓ` at `x` agrees with evaluating the degree-1 homogeneous
component `MvPolynomial.homogeneousComponent 1 ℓ` at `x`. -/
theorem linearPart_apply_eq_eval_homogeneousComponent {F : Type*} [CommSemiring F] {m : ℕ}
    (ℓ : MvPolynomial (Fin m) F) (x : Fin m → F) :
    linearPart ℓ x = MvPolynomial.eval x (MvPolynomial.homogeneousComponent 1 ℓ) := by
  classical
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, linearPart_apply]
  have hsub : (ℓ.support.filter fun d : Fin m →₀ ℕ ↦ d.degree = 1) ⊆
      Finset.univ.image (fun j : Fin m ↦ Finsupp.single j 1) := by
    intro d hd
    have h1 := (Finset.mem_filter.mp hd).2
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] at h1
    have hdeg : (d.sum fun _ e ↦ e) = 1 := by simpa using h1
    obtain ⟨j, rfl⟩ := eq_single_of_ne_zero_of_sum_le_one
      (fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hdeg; exact zero_ne_one hdeg) (le_of_eq hdeg)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Finsupp.single_left_inj one_ne_zero).mp h)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.eval_monomial]
  · intro d hd_img hd_not
    have hcoeff : ℓ.coeff d = 0 := by
      by_contra hne
      rcases Finset.mem_image.mp hd_img with ⟨j, -, rfl⟩
      exact hd_not (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_single_index (by simp)]; rfl⟩)
    simp [hcoeff]

/-- The affine degree-1 multivariate polynomial `∑ j, C (φ (Pi.single j 1)) * X j + C c` associated
to a linear functional `φ : Module.Dual F (Fin m → F)` and constant term `c : F`. -/
def affinePoly {F : Type*} [CommSemiring F] {m : ℕ} (φ : Module.Dual F (Fin m → F)) (c : F) :
    MvPolynomial (Fin m) F :=
  (∑ j : Fin m, MvPolynomial.C (φ (Pi.single j 1)) * MvPolynomial.X j) + MvPolynomial.C c

/-- Definitional formula for `ReedMuller.affinePoly`. -/
theorem affinePoly_def {F : Type*} [CommSemiring F] {m : ℕ} (φ : Module.Dual F (Fin m → F))
    (c : F) :
    affinePoly φ c =
      (∑ j : Fin m, MvPolynomial.C (φ (Pi.single j 1)) * MvPolynomial.X j) + MvPolynomial.C c :=
  (rfl)

@[simp]
theorem eval_affinePoly {F : Type*} [CommSemiring F] {m : ℕ} (φ : Module.Dual F (Fin m → F))
    (c : F) (x : Fin m → F) :
    MvPolynomial.eval x (affinePoly φ c) = φ x + c := by
  rw [affinePoly_def, map_add, map_sum, MvPolynomial.eval_C]
  congr 1
  conv_rhs => rw [show x = ∑ j : Fin m, x j • Pi.single j (1 : F) from
    funext fun _ ↦ by simp [Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-- Every `ReedMuller.affinePoly φ c` has total degree at most `1`. -/
theorem totalDegree_affinePoly_le {F : Type*} [CommSemiring F] {m : ℕ}
    (φ : Module.Dual F (Fin m → F)) (c : F) :
    (affinePoly φ c).totalDegree ≤ 1 := by
  rw [affinePoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le
    (totalDegree_finset_sum_le Finset.univ _ 1 fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_) (by simp))
  rw [MvPolynomial.totalDegree_C, zero_add]
  by_cases hF : Nontrivial F
  · simp
  · rw [not_nontrivial_iff_subsingleton] at hF
    rw [Subsingleton.elim (MvPolynomial.X j : MvPolynomial (Fin m) F) 0]; simp

@[simp]
theorem linearPart_affinePoly {F : Type*} [CommSemiring F] {m : ℕ}
    (φ : Module.Dual F (Fin m → F)) (c : F) :
    linearPart (affinePoly φ c) = φ := by
  refine LinearMap.ext fun x ↦ ?_
  rw [affinePoly_def, linearPart_add, linearPart_C, add_zero, linearPart_sum, LinearMap.sum_apply]
  conv_rhs => rw [show x = ∑ j : Fin m, x j • Pi.single j (1 : F) from
    funext fun _ ↦ by simp [Pi.single_apply], map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show MvPolynomial.C (φ (Pi.single j 1)) * (MvPolynomial.X j : MvPolynomial (Fin m) F) =
      φ (Pi.single j 1) • MvPolynomial.X j by rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
    linearPart_smul, linearPart_X, LinearMap.smul_apply, LinearMap.proj_apply, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma coeff_add_eq {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R)
    (d : σ →₀ ℕ) : (p + q).coeff d = p.coeff d + q.coeff d := by simp

@[simp]
theorem coeff_zero_affinePoly {F : Type*} [CommSemiring F] {m : ℕ}
    (φ : Module.Dual F (Fin m → F)) (c : F) :
    (affinePoly φ c).coeff 0 = c := by
  classical
  rw [affinePoly_def, coeff_add_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  suffices ∑ j : Fin m, (MvPolynomial.C (φ (Pi.single j 1)) *
      (MvPolynomial.X j : MvPolynomial (Fin m) F)).coeff 0 = 0 by rw [this, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (0 : Fin m →₀ ℕ) ≠ Finsupp.single j 1 :=
    Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- Any polynomial `ℓ : MvPolynomial (Fin m) F` of total degree at most `1` is reconstructed from
its linear part and constant term via `ℓ = affinePoly (linearPart ℓ) (ℓ.coeff 0)`. -/
theorem eq_affinePoly_of_totalDegree_le_one {F : Type*} [CommSemiring F] {m : ℕ}
    {ℓ : MvPolynomial (Fin m) F} (hℓ : ℓ.totalDegree ≤ 1) :
    ℓ = affinePoly (linearPart ℓ) (ℓ.coeff 0) := by
  classical
  ext d
  by_cases hd0 : d = 0
  · subst hd0; rw [coeff_zero_affinePoly]
  · by_cases hd1 : (d.sum fun _ e ↦ e) ≤ 1
    · obtain ⟨j₀, rfl⟩ := eq_single_of_ne_zero_of_sum_le_one hd0 hd1
      have h0_ne : Finsupp.single j₀ 1 ≠ (0 : Fin m →₀ ℕ) :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      rw [affinePoly_def, coeff_add_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne), add_zero]
      have hterm : ∀ j : Fin m,
          (MvPolynomial.C (linearPart ℓ (Pi.single j 1)) *
              (MvPolynomial.X j : MvPolynomial (Fin m) F)).coeff (Finsupp.single j₀ 1) =
            if j = j₀ then ℓ.coeff (Finsupp.single j₀ 1) else 0 := fun j ↦ by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simp [linearPart_apply, Pi.single_apply]
        · have hne_s : Finsupp.single j₀ 1 ≠ Finsupp.single j 1 := fun h ↦
            hjj₀ ((Finsupp.single_left_inj one_ne_zero).mp h.symm)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_s,
            ite_eq_right_iff.mpr fun h ↦ absurd h hjj₀, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
    · have hzero : ∀ p : MvPolynomial (Fin m) F, p.totalDegree ≤ 1 → p.coeff d = 0 :=
        fun p hp ↦ by
          by_contra hne
          exact hd1 ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hp)
      rw [hzero ℓ hℓ, hzero _ (totalDegree_affinePoly_le _ _)]

/-- Evaluating a polynomial `ℓ` of total degree at most `1` decomposes as
`eval x ℓ = linearPart ℓ x + ℓ.coeff 0`. -/
theorem eval_eq_linearPart_add_coeff_zero {F : Type*} [CommSemiring F] {m : ℕ}
    {ℓ : MvPolynomial (Fin m) F} (hℓ : ℓ.totalDegree ≤ 1) (x : Fin m → F) :
    MvPolynomial.eval x ℓ = linearPart ℓ x + ℓ.coeff 0 := by
  conv_lhs => rw [eq_affinePoly_of_totalDegree_le_one hℓ]
  exact eval_affinePoly _ _ x

/-- For a family `ℓ : ι → MvPolynomial (Fin m) F` of polynomials of total degree at most `1` over
a commutative ring `F`, linear independence of their homogeneous linear parts
`fun i ↦ linearPart (ℓ i)` is equivalent to linear independence of the augmented family
`Option.elim · 1 ℓ` including the constant polynomial `1`. -/
theorem linearIndependent_linearPart_iff_cons_one {F ι : Type*} [CommRing F]
    {m : ℕ} {ℓ : ι → MvPolynomial (Fin m) F} (hdeg : ∀ i, (ℓ i).totalDegree ≤ 1) :
    LinearIndependent F (fun i ↦ linearPart (ℓ i)) ↔
      LinearIndependent F (fun o : Option ι ↦ Option.elim o 1 ℓ) := by
  classical
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro hlin s g hsum o ho
    let s' : Finset ι := s.preimage Option.some (Option.some_injective ι).injOn
    let s_aug : Finset (Option ι) := insert none (s'.map ⟨Option.some, Option.some_injective ι⟩)
    have hs_sub : s ⊆ s_aug := by
      rintro (_ | i) hx
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hx, rfl⟩)
    have hrewrite : ∑ x ∈ s, g x • Option.elim x 1 ℓ =
        (if none ∈ s then g none else 0) • (1 : MvPolynomial (Fin m) F) +
          ∑ i ∈ s', g (some i) • ℓ i := by
      have h1 : ∑ x ∈ s, g x • Option.elim x 1 ℓ =
          ∑ x ∈ s_aug, (if x ∈ s then g x else 0) • Option.elim x 1 ℓ :=
        (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).trans
          (Finset.sum_subset hs_sub fun x _ hx_not ↦ by simp [hx_not])
      rw [h1, Finset.sum_insert (by simp), Option.elim_none, Finset.sum_map]
      exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_preimage.mp hi])
    have hlin_zero : ∑ i ∈ s', g (some i) • linearPart (ℓ i) = 0 := by
      have happ := congrArg (linearPart (F := F) (m := m)) hsum
      rw [hrewrite, linearPart_add, linearPart_smul, linearPart_one, smul_zero, zero_add,
        linearPart_sum, linearPart_zero] at happ
      simpa using happ
    have hgi : ∀ i ∈ s', g (some i) = 0 := hlin s' (fun i ↦ g (some i)) hlin_zero
    cases o with
    | some i => exact hgi i (Finset.mem_preimage.mpr ho)
    | none =>
      rw [hrewrite, ite_eq_left_iff.mpr (fun h ↦ absurd ho h),
        Finset.sum_eq_zero (fun i hi ↦ by simp [hgi i hi]), add_zero] at hsum
      simpa [AddMonoidAlgebra.coeff_smul, MvPolynomial.coeff_one] using
        congrArg (fun p : MvPolynomial (Fin m) F ↦ p.coeff 0) hsum
  · intro hcons s' c hsum' i hi
    let s : Finset (Option ι) := insert none (s'.map ⟨Option.some, Option.some_injective ι⟩)
    let g : Option ι → F := fun o ↦
      Option.elim o (-(∑ j ∈ s', c j * (ℓ j).coeff 0)) (fun j ↦ if j ∈ s' then c j else 0)
    have hcomb : ∑ o ∈ s, g o • Option.elim o 1 ℓ = 0 := by
      rw [Finset.sum_insert (by simp), Finset.sum_map]
      let P := -(∑ j ∈ s', c j * (ℓ j).coeff 0) • (1 : MvPolynomial (Fin m) F) +
        ∑ j ∈ s', c j • ℓ j
      change g none • (1 : MvPolynomial (Fin m) F) + ∑ x ∈ s', g (some x) • ℓ x = 0
      rw [show g none • (1 : MvPolynomial (Fin m) F) + ∑ x ∈ s', g (some x) • ℓ x = P from
        congrArg _ (Finset.sum_congr rfl fun j hj ↦ by simp [g, hj])]
      have hP_deg : P.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans <| max_le
        ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp))
        (totalDegree_finset_sum_le s' _ 1 fun j _ ↦
          (MvPolynomial.totalDegree_smul_le _ _).trans (hdeg j))
      have hP_lin : linearPart P = 0 := by simpa [P] using hsum'
      have hP_c0 : P.coeff 0 = 0 := by simp [P, smul_eq_mul]
      rw [eq_affinePoly_of_totalDegree_le_one hP_deg, hP_lin, hP_c0, affinePoly_def]; simp
    simpa [g, hi] using
      hcons s g hcomb (some i) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))

/-- Fin-tuple specialization of `ReedMuller.linearIndependent_linearPart_iff_cons_one`: for
`ℓ : Fin t → MvPolynomial (Fin m) F` of total degree at most `1`, `linearPart ∘ ℓ` is linearly
independent if and only if `Fin.cons 1 ℓ` is linearly independent. -/
theorem linearIndependent_linearPart_iff_finCons_one {F : Type*} [CommRing F]
    {m t : ℕ} {ℓ : Fin t → MvPolynomial (Fin m) F} (hdeg : ∀ i, (ℓ i).totalDegree ≤ 1) :
    LinearIndependent F (fun i ↦ linearPart (ℓ i)) ↔
      LinearIndependent F (Fin.cons (1 : MvPolynomial (Fin m) F) ℓ) := by
  rw [linearIndependent_linearPart_iff_cons_one hdeg]
  let e : Option (Fin t) ≃ Fin (t + 1) :=
    { toFun := fun o ↦ Option.elim o 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
  rw [show (fun o : Option (Fin t) ↦ Option.elim o 1 ℓ) = Fin.cons 1 ℓ ∘ e from
    funext fun o ↦ by cases o <;> simp [e]]
  exact linearIndependent_equiv e

/-- Polynomials with linearly independent homogeneous linear parts are themselves linearly
independent over `F`. -/
theorem linearIndependent_of_linearIndependent_linearPart {F ι : Type*} [CommRing F]
    {m : ℕ} {ℓ : ι → MvPolynomial (Fin m) F}
    (hlin : LinearIndependent F (fun i ↦ linearPart (ℓ i))) :
    LinearIndependent F ℓ :=
  LinearIndependent.of_comp (linearPartLinearMap F m) hlin

/-- If `ℓ : ι → MvPolynomial (Fin m) F` satisfies `∀ i, (ℓ i).totalDegree ≤ 1` and its linear parts
are linearly independent over a nontrivial commutative ring `F`, then every `ℓ i` has exact total
degree `1`. -/
theorem totalDegree_eq_one_of_linearIndependent_linearPart {F ι : Type*} [CommRing F]
    [Nontrivial F] {m : ℕ} {ℓ : ι → MvPolynomial (Fin m) F}
    (hdeg : ∀ i, (ℓ i).totalDegree ≤ 1)
    (hlin : LinearIndependent F (fun i ↦ linearPart (ℓ i))) (i : ι) :
    (ℓ i).totalDegree = 1 := by
  have hne : linearPart (ℓ i) ≠ 0 := hlin.ne_zero i
  have hnot_zero : (ℓ i).totalDegree ≠ 0 := fun h0 ↦
    hne (by rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, linearPart_C])
  have := hdeg i
  omega

/-- The **Delsarte–Goethals–MacWilliams polynomial**
`C ω₀ * (∏ i : Fin t, (1 - ℓ i ^ (q - 1))) * (∏ j : Fin s, (ℓ_extra - C (ω j)))`.
When `s = 0`, the second product over `Fin 0` equals `1`, unifying both `s = 0` and `0 < s`. -/
def dgmPoly {F : Type*} [CommRing F] (q : ℕ) {m t s : ℕ} (ω₀ : F)
    (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
    (ω : Fin s → F) : MvPolynomial (Fin m) F :=
  MvPolynomial.C ω₀ * (∏ i : Fin t, (1 - ℓ i ^ (q - 1))) *
    (∏ j : Fin s, (ℓ_extra - MvPolynomial.C (ω j)))

/-- Definitional formula for `ReedMuller.dgmPoly`. -/
theorem dgmPoly_def {F : Type*} [CommRing F] (q : ℕ) {m t s : ℕ} (ω₀ : F)
    (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
    (ω : Fin s → F) :
    dgmPoly q ω₀ ℓ ℓ_extra ω =
      MvPolynomial.C ω₀ * (∏ i : Fin t, (1 - ℓ i ^ (q - 1))) *
        (∏ j : Fin s, (ℓ_extra - MvPolynomial.C (ω j))) :=
  (rfl)

@[simp]
theorem dgmPoly_zero_right {F : Type*} [CommRing F] (q : ℕ) {m t : ℕ} (ω₀ : F)
    (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
    (ω : Fin 0 → F) :
    dgmPoly q ω₀ ℓ ℓ_extra ω = MvPolynomial.C ω₀ * ∏ i : Fin t, (1 - ℓ i ^ (q - 1)) := by
  simp [dgmPoly_def]

@[simp]
theorem eval_dgmPoly {F : Type*} [CommRing F] (q : ℕ) {m t s : ℕ} (ω₀ : F)
    (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
    (ω : Fin s → F) (x : Fin m → F) :
    MvPolynomial.eval x (dgmPoly q ω₀ ℓ ℓ_extra ω) =
      ω₀ * (∏ i : Fin t, (1 - MvPolynomial.eval x (ℓ i) ^ (q - 1))) *
        (∏ j : Fin s, (MvPolynomial.eval x ℓ_extra - ω j)) := by
  simp [dgmPoly_def]

/-- Predicate characterizing **Delsarte–Goethals–MacWilliams minimum-weight polynomials** in `m`
variables over a finite field `F` ($q = \lvert F\rvert$) with parameters `(t, s)`:
`f = dgmPoly q ω₀ ℓ ℓ_extra ω` for a nonzero scalar `ω₀ ≠ 0`, an injection `ω : Fin s → F`, and
degree-at-most-1 polynomials whose homogeneous linear parts (`ℓ_0, ..., ℓ_{t - 1}` when `s = 0`, or
`ℓ_0, ..., ℓ_{t - 1}, ℓ_extra` when `0 < s`) are $F$-linearly independent. -/
def IsDgmMinWeightPoly (F : Type*) [Field F] [Fintype F] (m t s : ℕ)
    (f : MvPolynomial (Fin m) F) : Prop :=
  ∃ (ω₀ : F) (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
    (ω : Fin s → F),
    ω₀ ≠ 0 ∧ (∀ i, (ℓ i).totalDegree ≤ 1) ∧ Function.Injective ω ∧
      (if s = 0 then LinearIndependent F (fun i ↦ linearPart (ℓ i))
       else ℓ_extra.totalDegree ≤ 1 ∧
         LinearIndependent F (Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra))) ∧
      f = dgmPoly (Fintype.card F) ω₀ ℓ ℓ_extra ω

/-- Definitional formula for `ReedMuller.IsDgmMinWeightPoly`. -/
theorem isDgmMinWeightPoly_def (F : Type*) [Field F] [Fintype F] (m t s : ℕ)
    (f : MvPolynomial (Fin m) F) :
    IsDgmMinWeightPoly F m t s f =
      ∃ (ω₀ : F) (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
        (ω : Fin s → F),
        ω₀ ≠ 0 ∧ (∀ i, (ℓ i).totalDegree ≤ 1) ∧ Function.Injective ω ∧
          (if s = 0 then LinearIndependent F (fun i ↦ linearPart (ℓ i))
           else ℓ_extra.totalDegree ≤ 1 ∧
             LinearIndependent F (Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra))) ∧
          f = dgmPoly (Fintype.card F) ω₀ ℓ ℓ_extra ω :=
  (rfl)

@[simp]
theorem isDgmMinWeightPoly_iff {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    {f : MvPolynomial (Fin m) F} :
    IsDgmMinWeightPoly F m t s f ↔
      ∃ (ω₀ : F) (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
        (ω : Fin s → F),
        ω₀ ≠ 0 ∧ (∀ i, (ℓ i).totalDegree ≤ 1) ∧ Function.Injective ω ∧
          (if s = 0 then LinearIndependent F (fun i ↦ linearPart (ℓ i))
           else ℓ_extra.totalDegree ≤ 1 ∧
             LinearIndependent F (Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra))) ∧
          f = dgmPoly (Fintype.card F) ω₀ ℓ ℓ_extra ω :=
  Iff.rfl

/-- Characterization of `ReedMuller.IsDgmMinWeightPoly F m t 0 f` when `s = 0`. -/
theorem isDgmMinWeightPoly_zero_iff {F : Type*} [Field F] [Fintype F] {m t : ℕ}
    {f : MvPolynomial (Fin m) F} :
    IsDgmMinWeightPoly F m t 0 f ↔
      ∃ (ω₀ : F) (ℓ : Fin t → MvPolynomial (Fin m) F),
        ω₀ ≠ 0 ∧ (∀ i, (ℓ i).totalDegree ≤ 1) ∧
          LinearIndependent F (fun i ↦ linearPart (ℓ i)) ∧
          f = MvPolynomial.C ω₀ * ∏ i : Fin t, (1 - ℓ i ^ (Fintype.card F - 1)) := by
  rw [isDgmMinWeightPoly_iff]
  constructor
  · rintro ⟨ω₀, ℓ, _, _, hω₀, hdeg, -, hlin, rfl⟩
    simp only [↓reduceIte] at hlin
    exact ⟨ω₀, ℓ, hω₀, hdeg, hlin, dgmPoly_zero_right _ _ _ _ _⟩
  · rintro ⟨ω₀, ℓ, hω₀, hdeg, hlin, rfl⟩
    exact ⟨ω₀, ℓ, 0, Fin.elim0, hω₀, hdeg, fun i ↦ Fin.elim0 i, by simp [hlin], by simp⟩

/-- Characterization of `ReedMuller.IsDgmMinWeightPoly F m t s f` when `0 < s`. -/
theorem isDgmMinWeightPoly_pos_iff {F : Type*} [Field F] [Fintype F] {m t s : ℕ} (hs : 0 < s)
    {f : MvPolynomial (Fin m) F} :
    IsDgmMinWeightPoly F m t s f ↔
      ∃ (ω₀ : F) (ℓ : Fin t → MvPolynomial (Fin m) F) (ℓ_extra : MvPolynomial (Fin m) F)
        (ω : Fin s → F),
        ω₀ ≠ 0 ∧ (∀ i, (ℓ i).totalDegree ≤ 1) ∧ ℓ_extra.totalDegree ≤ 1 ∧
          Function.Injective ω ∧
          LinearIndependent F (Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra)) ∧
          f = dgmPoly (Fintype.card F) ω₀ ℓ ℓ_extra ω := by
  rw [isDgmMinWeightPoly_iff]
  simp only [Nat.ne_of_gt hs, ↓reduceIte]
  exact ⟨fun ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hinj, ⟨hdeg_ex, hlin⟩, hf⟩ ↦
      ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hdeg_ex, hinj, hlin, hf⟩,
    fun ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hdeg_ex, hinj, hlin, hf⟩ ↦
      ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hinj, ⟨hdeg_ex, hlin⟩, hf⟩⟩

/-- Scaling a Delsarte–Goethals–MacWilliams polynomial by a nonzero constant `a ≠ 0` preserves
`ReedMuller.IsDgmMinWeightPoly`. -/
theorem isDgmMinWeightPoly_C_mul {F : Type*} [Field F] [Fintype F] {m t s : ℕ} {a : F}
    (ha : a ≠ 0) {f : MvPolynomial (Fin m) F} (hf : IsDgmMinWeightPoly F m t s f) :
    IsDgmMinWeightPoly F m t s (MvPolynomial.C a * f) := by
  rcases hf with ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hinj, hlin, rfl⟩
  exact ⟨a * ω₀, ℓ, ℓ_extra, ω, mul_ne_zero ha hω₀, hdeg, hinj, hlin,
    by simp [dgmPoly_def, map_mul, mul_assoc]⟩

end AffineAndDgm

/-! ### 2. Forward direction: degree bound and exact minimum Hamming weight -/

section ForwardDirection

private lemma totalDegree_finset_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Every polynomial satisfying `ReedMuller.IsDgmMinWeightPoly F m t s f` satisfies `t ≤ m`. -/
theorem le_of_isDgmMinWeightPoly {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : IsDgmMinWeightPoly F m t s f) :
    t ≤ m := by
  rcases hf with ⟨_, ℓ, ℓ_extra, _, -, -, -, hlin, -⟩
  have hfin : Module.finrank F (Module.Dual F (Fin m → F)) = m := by
    rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]
  by_cases hs : s = 0
  · subst hs; simp only [↓reduceIte] at hlin
    have hle := hlin.fintype_card_le_finrank
    rwa [Fintype.card_fin, hfin] at hle
  · simp only [hs, ↓reduceIte] at hlin
    have hle := hlin.2.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at hle; omega

/-- When `0 < s`, every polynomial satisfying `ReedMuller.IsDgmMinWeightPoly F m t s f` satisfies
`t < m`. -/
theorem lt_of_isDgmMinWeightPoly_pos {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    (hs : 0 < s) {f : MvPolynomial (Fin m) F} (hf : IsDgmMinWeightPoly F m t s f) :
    t < m := by
  rcases (isDgmMinWeightPoly_pos_iff hs).mp hf with ⟨_, _, _, _, -, -, -, -, hlin, -⟩
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin] at hle
  omega

/-- Every polynomial satisfying `ReedMuller.IsDgmMinWeightPoly F m t s f` has total degree at most
`t * (Fintype.card F - 1) + s`. -/
theorem totalDegree_of_isDgmMinWeightPoly {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    {f : MvPolynomial (Fin m) F} (hf : IsDgmMinWeightPoly F m t s f) :
    f.totalDegree ≤ t * (Fintype.card F - 1) + s := by
  rcases hf with ⟨ω₀, ℓ, ℓ_extra, ω, -, hdeg, -, hlin, rfl⟩
  rw [dgmPoly_def]
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hterm : ∀ i : Fin t, (1 - ℓ i ^ (Fintype.card F - 1)).totalDegree ≤ Fintype.card F - 1 :=
      fun i ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_pow _ _).trans
          (by have := Nat.mul_le_mul_left (Fintype.card F - 1) (hdeg i); omega)))
    exact (totalDegree_finset_prod_le Finset.univ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp))
  · by_cases hs : s = 0
    · subst hs; simp
    · simp only [hs, ↓reduceIte] at hlin
      exact (totalDegree_finset_prod_le Finset.univ _).trans
        ((Finset.sum_le_sum fun j _ ↦ (MvPolynomial.totalDegree_sub _ _).trans
          (max_le hlin.1 (by simp))).trans (by simp))

/-- Evaluating a `ReedMuller.IsDgmMinWeightPoly F m t s f` produces a codeword in
`TauCeti.reedMullerCode F (ν : ℤ) m` whenever `ν = t * (Fintype.card F - 1) + s`. -/
theorem eval_mem_reedMullerCode_of_isDgmMinWeightPoly {F : Type*} [Field F] [Fintype F]
    {m ν t s : ℕ} (hν_eq : ν = t * (Fintype.card F - 1) + s) {f : MvPolynomial (Fin m) F}
    (hf : IsDgmMinWeightPoly F m t s f) :
    evalFuncLinearMap F m f ∈ reedMullerCode F (ν : ℤ) m :=
  eval_mem_reedMullerCode_of_totalDegree_le F
    ((totalDegree_of_isDgmMinWeightPoly hf).trans (le_of_eq hν_eq.symm))

private lemma surjective_pi_of_linearIndependent_dual {F : Type*} [Field F] {m r : ℕ}
    {ψ : Fin r → Module.Dual F (Fin m → F)} (hlin : LinearIndependent F ψ) :
    Function.Surjective (LinearMap.pi ψ) := by
  let L := LinearMap.pi ψ
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨α, hα_zero, hα_v⟩ :=
    LinearMap.exists_extend_of_notMem (0 : LinearMap.range L →ₗ[F] F) hv (1 : F)
  have hcomb : ∑ i : Fin r, α (Pi.single i 1) • ψ i = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have h0 : α (L x) = 0 := by simpa using LinearMap.congr_fun hα_zero ⟨L x, L.mem_range_self x⟩
    rw [show L x = ∑ i : Fin r, ψ i x • Pi.single i (1 : F) from
      funext fun _ ↦ by simp [L, Pi.single_apply], map_sum] at h0
    simpa [LinearMap.smul_apply, smul_eq_mul, mul_comm] using h0
  have hα_single := fun i ↦ linearIndependent_iff'.mp hlin Finset.univ
    (fun i ↦ α (Pi.single i 1)) hcomb i (Finset.mem_univ i)
  rw [show v = ∑ i : Fin r, v i • Pi.single i (1 : F) from
    funext fun _ ↦ by simp [Pi.single_apply], map_sum] at hα_v
  simp [hα_single] at hα_v

private lemma finrank_ker_pi_of_linearIndependent_dual {F : Type*} [Field F] {m r : ℕ}
    {ψ : Fin r → Module.Dual F (Fin m → F)} (hlin : LinearIndependent F ψ) :
    Module.finrank F (LinearMap.ker (LinearMap.pi ψ)) = m - r := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ψ)
  rw [LinearMap.range_eq_top.mpr (surjective_pi_of_linearIndependent_dual hlin), finrank_top,
    Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hrk
  omega

private lemma card_filter_mem_of_surjective {F V Q : Type*} [Semiring F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup Q] [Module F Q] [DecidableEq Q] (π : V →ₗ[F] Q)
    (hπ : Function.Surjective π) (S : Finset Q) :
    #(Finset.univ.filter fun x : V ↦ π x ∈ S) =
      #S * #(Finset.univ.filter fun x : V ↦ π x = 0) := by
  classical
  rw [show (Finset.univ.filter fun x : V ↦ π x ∈ S) =
      S.biUnion (fun z ↦ Finset.univ.filter fun x : V ↦ π x = z) by ext; simp, Finset.card_biUnion]
  · have hfiber : ∀ z ∈ S, #(Finset.univ.filter fun x : V ↦ π x = z) =
        #(Finset.univ.filter fun x : V ↦ π x = 0) := fun z _ ↦ by
      obtain ⟨x₀, rfl⟩ := hπ z
      exact Finset.card_bij (fun x _ ↦ x - x₀)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [map_sub, (Finset.mem_filter.mp hx).2, sub_self]⟩)
        (fun _ _ _ _ h ↦ sub_left_injective h)
        (fun w hw ↦ ⟨w + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [map_add, (Finset.mem_filter.mp hw).2, zero_add]⟩, add_sub_cancel_right w x₀⟩)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

private lemma card_ker_linearMap_eq_pow_finrank (F : Type*) [Field F] [Fintype F]
    {V W : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [DecidableEq W] (L : V →ₗ[F] W) :
    #(Finset.univ.filter fun x : V ↦ L x = 0) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
  classical
  have hcoe : #(Finset.univ.filter fun x : V ↦ L x = 0) = Nat.card (LinearMap.ker L) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcoe, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

private lemma one_sub_pow_card_sub_one_ne_zero_iff {F : Type*} [Field F] [Fintype F] (x : F) :
    1 - x ^ (Fintype.card F - 1) ≠ 0 ↔ x = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), sub_zero]; exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩
  · rw [FiniteField.pow_card_sub_one_eq_one x hx, sub_self]
    exact ⟨fun h ↦ absurd rfl h, fun h0 ↦ absurd h0 hx⟩

/-- **Exact Hamming weight of Delsarte–Goethals–MacWilliams polynomials**: every polynomial `f`
satisfying `ReedMuller.IsDgmMinWeightPoly F m t s f` evaluates to a word of exact Hamming weight
`ReedMuller.minDistFormula (Fintype.card F) m t s`. -/
theorem hammingNorm_evalFuncLinearMap_of_isDgmMinWeightPoly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m t s : ℕ} {f : MvPolynomial (Fin m) F}
    (hf : IsDgmMinWeightPoly F m t s f) :
    hammingNorm (evalFuncLinearMap F m f) = minDistFormula (Fintype.card F) m t s := by
  classical
  rw [show hammingNorm (evalFuncLinearMap F m f) =
    #(Finset.univ.filter fun x : Fin m → F ↦ MvPolynomial.eval x f ≠ 0) by
    simp only [hammingNorm, evalFuncLinearMap_apply]]
  by_cases hs : s = 0
  · subst hs
    have htm_le : t ≤ m := le_of_isDgmMinWeightPoly hf
    rcases isDgmMinWeightPoly_zero_iff.mp hf with ⟨ω₀, ℓ, hω₀, hdeg, hlin, rfl⟩
    let L := LinearMap.pi (fun i : Fin t ↦ linearPart (ℓ i))
    let y₀ : Fin t → F := fun i ↦ -(ℓ i).coeff 0
    have hsupp : (Finset.univ.filter fun x : Fin m → F ↦
        MvPolynomial.eval x (MvPolynomial.C ω₀ *
          ∏ i : Fin t, (1 - ℓ i ^ (Fintype.card F - 1))) ≠ 0) =
        Finset.univ.filter (fun x : Fin m → F ↦ L x ∈ ({y₀} : Finset (Fin t → F))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, MvPolynomial.eval_C,
        mul_ne_zero_iff, ne_eq, hω₀, not_false_eq_true, MvPolynomial.eval_prod,
        Finset.prod_ne_zero_iff, map_sub, map_one, map_pow, one_sub_pow_card_sub_one_ne_zero_iff,
        forall_true_left, Finset.mem_singleton, funext_iff, L, LinearMap.pi_apply, y₀]
      exact forall_congr' fun i ↦ by
        rw [eval_eq_linearPart_add_coeff_zero (hdeg i), add_eq_zero_iff_eq_neg]
    rw [hsupp, card_filter_mem_of_surjective L (surjective_pi_of_linearIndependent_dual hlin),
      Finset.card_singleton, one_mul, card_ker_linearMap_eq_pow_finrank F L,
      finrank_ker_pi_of_linearIndependent_dual hlin]
    rcases eq_or_lt_of_le htm_le with rfl | htm_lt
    · simp [minDistFormula_of_le]
    · rw [minDistFormula_of_lt htm_lt, Nat.sub_zero]
      conv_lhs => rw [show m - t = (m - t - 1) + 1 by omega, pow_succ']
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    have htm_lt : t < m := lt_of_isDgmMinWeightPoly_pos hs_pos hf
    rcases (isDgmMinWeightPoly_pos_iff hs_pos).mp hf with
      ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hdeg_ex, hinj, hlin, rfl⟩
    let ψ : Fin (t + 1) → Module.Dual F (Fin m → F) :=
      Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra)
    let L := LinearMap.pi ψ
    let A : Finset F := Finset.univ.image ω
    let fS : F → (Fin (t + 1) → F) :=
      fun v ↦ Fin.snoc (fun i : Fin t ↦ -(ℓ i).coeff 0) (v - ℓ_extra.coeff 0)
    have hfS_inj : Function.Injective fS := fun u₁ u₂ h ↦ by
      simpa [fS] using congrFun h (Fin.last t)
    let S : Finset (Fin (t + 1) → F) := Aᶜ.image fS
    have hS_card : #S = Fintype.card F - s := by
      rw [Finset.card_image_of_injective _ hfS_inj, Finset.card_compl,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsupp : (Finset.univ.filter fun x : Fin m → F ↦
        MvPolynomial.eval x (dgmPoly (Fintype.card F) ω₀ ℓ ℓ_extra ω) ≠ 0) =
        Finset.univ.filter (fun x : Fin m → F ↦ L x ∈ S) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_dgmPoly, mul_ne_zero_iff,
        ne_eq, hω₀, not_false_eq_true, Finset.prod_ne_zero_iff,
        one_sub_pow_card_sub_one_ne_zero_iff, forall_true_left, S, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨MvPolynomial.eval x ℓ_extra, ?_, ?_⟩
        · rw [Finset.mem_compl, Finset.mem_image]
          rintro ⟨j, -, hj⟩; exact h2 j (sub_eq_zero.mpr hj.symm)
        · ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simp [fS, L, ψ, eval_eq_linearPart_add_coeff_zero hdeg_ex]
          · have hi := h1 i
            rw [eval_eq_linearPart_add_coeff_zero (hdeg i), add_eq_zero_iff_eq_neg] at hi
            simp [fS, L, ψ, hi]
      · rintro ⟨v, hvA, hLx⟩
        refine ⟨fun i ↦ ?_, fun j hj0 ↦ ?_⟩
        · have hi : L x i.castSucc = -(ℓ i).coeff 0 := by rw [← hLx]; simp [fS]
          rw [eval_eq_linearPart_add_coeff_zero (hdeg i),
            show linearPart (ℓ i) x = L x i.castSucc by simp [L, ψ], hi, neg_add_cancel]
        · have hlast : L x (Fin.last t) = v - ℓ_extra.coeff 0 := by rw [← hLx]; simp [fS]
          rw [eval_eq_linearPart_add_coeff_zero hdeg_ex,
            show linearPart ℓ_extra x = L x (Fin.last t) by simp [L, ψ], hlast, sub_add_cancel,
            sub_eq_zero] at hj0
          exact Finset.mem_compl.mp hvA (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj0.symm⟩)
    rw [hsupp, card_filter_mem_of_surjective L (surjective_pi_of_linearIndependent_dual hlin),
      hS_card, minDistFormula_of_lt htm_lt, card_ker_linearMap_eq_pow_finrank F L,
      finrank_ker_pi_of_linearIndependent_dual hlin, Nat.sub_sub]

/-- Whenever `s < Fintype.card F` (in particular for `s < Fintype.card F - 1`), any polynomial
satisfying `ReedMuller.IsDgmMinWeightPoly F m t s f` evaluates to a nonzero word. -/
theorem evalFuncLinearMap_ne_zero_of_isDgmMinWeightPoly {F : Type*} [Field F] [Fintype F]
    {m t s : ℕ} (hs : s < Fintype.card F) {f : MvPolynomial (Fin m) F}
    (hf : IsDgmMinWeightPoly F m t s f) :
    evalFuncLinearMap F m f ≠ 0 := by
  classical
  rw [← hammingNorm_pos_iff, hammingNorm_evalFuncLinearMap_of_isDgmMinWeightPoly hf]
  exact minDistFormula_pos hs

end ForwardDirection

/-! ### 3. Support uniqueness for minimum-weight codewords -/

section SupportUniqueness

/-- **Support uniqueness for minimum-weight codewords of a linear code**: if `c₁, c₂ ∈ C` are
nonzero codewords in `C : LinearCode F ι` such that `c₁` achieves `Set.hammingMinDist` and the
support of `c₂` is contained in the support of `c₁`, then `c₁ = ω₀ • c₂` for a nonzero scalar
`ω₀ : F`. -/
theorem exists_smul_eq_of_hammingNorm_eq_hammingMinDist {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : LinearCode F ι} {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hc₁_wt : hammingNorm c₁ = (C : Set (ι → F)).hammingMinDist) (hc₂_ne : c₂ ≠ 0)
    (hsupp : ∀ x : ι, c₂ x ≠ 0 → c₁ x ≠ 0) :
    ∃ ω₀ : F, ω₀ ≠ 0 ∧ c₁ = ω₀ • c₂ := by
  have hx₀_ex : ∃ x₀ : ι, c₂ x₀ ≠ 0 := Function.ne_iff.mp hc₂_ne
  rcases hx₀_ex with ⟨x₀, hx₀⟩
  have hc₁_x₀ : c₁ x₀ ≠ 0 := hsupp x₀ hx₀
  let ω₀ : F := c₁ x₀ * (c₂ x₀)⁻¹
  have hω₀_ne : ω₀ ≠ 0 := mul_ne_zero hc₁_x₀ (inv_ne_zero hx₀)
  refine ⟨ω₀, hω₀_ne, ?_⟩
  let d : ι → F := c₁ - ω₀ • c₂
  have hd_mem : d ∈ C := C.sub_mem hc₁ (C.smul_mem ω₀ hc₂)
  have hd_x₀ : d x₀ = 0 := by
    simp [d, ω₀, mul_assoc, inv_mul_cancel₀ hx₀]
  have hd_ssub : (Finset.univ.filter fun x : ι ↦ d x ≠ 0) ⊂
      Finset.univ.filter (fun x : ι ↦ c₁ x ≠ 0) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · have hdx : d x ≠ 0 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc₁_zero ↦ hdx ?_⟩
      have hc₂_zero : c₂ x = 0 := by
        by_contra hc₂_nz
        exact hsupp x hc₂_nz hc₁_zero
      simp [d, hc₁_zero, hc₂_zero]
    · have hx₀_in : x₀ ∈ Finset.univ.filter (fun x : ι ↦ c₁ x ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁_x₀⟩
      rw [← heq] at hx₀_in
      exact (Finset.mem_filter.mp hx₀_in).2 hd_x₀
  have hd_lt : hammingNorm d < (C : Set (ι → F)).hammingMinDist := by
    rw [← hc₁_wt]
    exact Finset.card_lt_card hd_ssub
  have hd_zero : d = 0 := by
    by_contra hd_ne
    exact not_le_of_gt hd_lt (Set.hammingMinDist_le_hammingNorm C.zero_mem hd_mem hd_ne)
  exact sub_eq_zero.mp hd_zero

end SupportUniqueness

/-! ### 4. Affine and linear polynomial substitutions -/

section AffinePullback

/-- Affine pullback `AffineMap.compMvPolynomial g` never increases total degree. -/
theorem totalDegree_compMvPolynomial_le {F σ τ : Type*} [CommRing F]
    [Fintype σ] [DecidableEq σ] (g : (σ → F) →ᵃ[F] (τ → F)) (f : MvPolynomial τ F) :
    (g.compMvPolynomial f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine totalDegree_finset_sum_le (R := F) f.support _ f.totalDegree fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  simp_rw [map_pow, AffineMap.compMvPolynomial_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finset_prod_le d.support _).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_).trans
    (MvPolynomial.le_totalDegree hd)
  simpa using Nat.mul_le_mul_left (d j)
    (AffineMap.totalDegree_toMvPolynomial_le ((AffineMap.proj j).comp g))

/-- Purely homogeneous linear pullback `L.toAffineMap.compMvPolynomial` preserves homogeneity of
any given degree `d`. -/
theorem isHomogeneous_compMvPolynomial_toAffineMap {F σ τ : Type*} [CommRing F]
    [Fintype σ] [DecidableEq σ] {d : ℕ} (L : (σ → F) →ₗ[F] (τ → F))
    {f : MvPolynomial τ F} (hf : f.IsHomogeneous d) :
    (L.toAffineMap.compMvPolynomial f).IsHomogeneous d := by
  classical
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum f.support _ d fun e he ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  simp_rw [map_pow, AffineMap.compMvPolynomial_X]
  have he_deg : (e.sum fun _ r ↦ r) = d := by
    have hdeg := hf (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hdeg
  have hprod : (e.prod fun j k ↦
      ((AffineMap.proj j).comp L.toAffineMap).toMvPolynomial ^ k).IsHomogeneous
      (∑ j ∈ e.support, 1 * e j) := by
    rw [Finsupp.prod]
    refine MvPolynomial.IsHomogeneous.prod e.support _ _ fun j _ ↦ ?_
    have haff : ((AffineMap.proj j).comp L.toAffineMap).toMvPolynomial.IsHomogeneous 1 := by
      rw [AffineMap.toMvPolynomial_eq_sum]
      simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap, map_zero,
        AffineMap.proj_apply, Pi.zero_apply, add_zero]
      exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun k _ ↦
        MvPolynomial.isHomogeneous_C_mul_X _ k
    exact haff.pow (e j)
  have hsum_eq : ∑ j ∈ e.support, 1 * e j = d := by
    simp_rw [one_mul]
    exact he_deg
  rw [hsum_eq] at hprod
  exact hprod.C_mul (f.coeff e)

/-- The homogeneous linear part of `g.compMvPolynomial ℓ` is `(linearPart ℓ).comp g.linear`
whenever `ℓ.totalDegree ≤ 1`. -/
theorem linearPart_compMvPolynomial {F : Type*} [CommRing F] {n m : ℕ}
    (g : (Fin n → F) →ᵃ[F] (Fin m → F)) {ℓ : MvPolynomial (Fin m) F}
    (hℓ : ℓ.totalDegree ≤ 1) :
    linearPart (g.compMvPolynomial ℓ) = (linearPart ℓ).comp g.linear := by
  obtain ⟨a, rfl⟩ := AffineMap.exists_toMvPolynomial_eq_of_totalDegree_le_one hℓ
  have hlin : ∀ {k : ℕ} (φ : (Fin k → F) →ᵃ[F] F), linearPart φ.toMvPolynomial = φ.linear :=
    fun φ ↦ by
      rw [AffineMap.toMvPolynomial_eq_sum]
      exact linearPart_affinePoly φ.linear (φ 0)
  rw [AffineMap.compMvPolynomial_toMvPolynomial, hlin, hlin]
  rfl

/-- Invertible affine changes of coordinates preserve `ReedMuller.IsDgmMinWeightPoly`. -/
theorem isDgmMinWeightPoly_compAffine {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    (e : (Fin m → F) ≃ᵃ[F] (Fin m → F)) {f : MvPolynomial (Fin m) F}
    (hf : IsDgmMinWeightPoly F m t s f) :
    IsDgmMinWeightPoly F m t s (e.toAffineMap.compMvPolynomial f) := by
  rcases hf with ⟨ω₀, ℓ, ℓ_extra, ω, hω₀, hdeg, hinj, hlin, rfl⟩
  let dualEquiv : Module.Dual F (Fin m → F) ≃ₗ[F] Module.Dual F (Fin m → F) :=
    { toFun := fun φ ↦ φ.comp e.toAffineMap.linear
      invFun := fun φ ↦ φ.comp e.symm.toAffineMap.linear
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      left_inv := fun φ ↦ LinearMap.ext fun x ↦ by simp
      right_inv := fun φ ↦ LinearMap.ext fun x ↦ by simp }
  refine ⟨ω₀, fun i ↦ e.toAffineMap.compMvPolynomial (ℓ i),
    e.toAffineMap.compMvPolynomial ℓ_extra, ω, hω₀,
    fun i ↦ (totalDegree_compMvPolynomial_le e.toAffineMap (ℓ i)).trans (hdeg i), hinj, ?_, ?_⟩
  · by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte] at hlin ⊢
      have hfn : (fun i ↦ linearPart (e.toAffineMap.compMvPolynomial (ℓ i))) =
          dualEquiv ∘ fun i ↦ linearPart (ℓ i) :=
        funext fun i ↦ linearPart_compMvPolynomial e.toAffineMap (hdeg i)
      rw [hfn]
      exact hlin.map' dualEquiv.toLinearMap (LinearEquiv.ker dualEquiv)
    · simp only [hs, ↓reduceIte] at hlin ⊢
      refine ⟨(totalDegree_compMvPolynomial_le e.toAffineMap ℓ_extra).trans hlin.1, ?_⟩
      have hfn : Fin.snoc (fun i ↦ linearPart (e.toAffineMap.compMvPolynomial (ℓ i)))
            (linearPart (e.toAffineMap.compMvPolynomial ℓ_extra)) =
          dualEquiv ∘ Fin.snoc (fun i ↦ linearPart (ℓ i)) (linearPart ℓ_extra) := by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [dualEquiv, linearPart_compMvPolynomial e.toAffineMap hlin.1]
        · simp [dualEquiv, linearPart_compMvPolynomial e.toAffineMap (hdeg i)]
      rw [hfn]
      exact hlin.2.map' dualEquiv.toLinearMap (LinearEquiv.ker dualEquiv)
  · simp [dgmPoly_def]

/-- Affine coordinate changes preserve membership in `TauCeti.reedMullerCode` and Hamming weight. -/
theorem comp_affine_mem_and_hammingNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m ν : ℕ} (A : (Fin m → F) ≃ₗ[F] (Fin m → F)) (b : Fin m → F) {c : (Fin m → F) → F}
    (hc : c ∈ reedMullerCode F (ν : ℤ) m) :
    (fun x ↦ c (A x + b)) ∈ reedMullerCode F (ν : ℤ) m ∧
      hammingNorm (fun x ↦ c (A x + b)) = hammingNorm c := by
  let f₀ := ((reducedMvPolyEvalEquiv F m).symm c).val
  have hf₀_deg : f₀.totalDegree ≤ ν := mem_reedMullerCode_iff_totalDegree_le.mp hc
  let eAff : (Fin m → F) ≃ᵃ[F] (Fin m → F) :=
    A.toAffineEquiv.trans (AffineEquiv.constVAdd F (Fin m → F) b)
  have heAff : ∀ x : Fin m → F, eAff x = A x + b := fun x ↦ by
    simp [eAff, add_comm]
  have heval : evalFuncLinearMap F m (eAff.toAffineMap.compMvPolynomial f₀) =
      fun x ↦ c (A x + b) := by
    ext x
    rw [evalFuncLinearMap_apply, AffineMap.eval_compMvPolynomial, AffineEquiv.coe_toAffineMap,
      heAff, ← evalFuncLinearMap_apply, evalFuncLinearMap_reducedMvPolyEvalEquiv_symm]
  refine ⟨heval ▸ eval_mem_reedMullerCode_of_totalDegree_le F
    ((totalDegree_compMvPolynomial_le eAff.toAffineMap f₀).trans hf₀_deg), ?_⟩
  let e : (Fin m → F) ≃ (Fin m → F) := A.toEquiv.trans (Equiv.addRight b)
  exact Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [e] using (Finset.mem_filter.mp hy).2⟩, e.apply_symm_apply y⟩)

/-- Pulling back a `ReedMuller.IsDgmMinWeightPoly` witness along an affine automorphism
`x ↦ A x + b` yields a `ReedMuller.IsDgmMinWeightPoly` polynomial evaluating to `c`. -/
theorem exists_dgm_pullback_affine {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    (A : (Fin m → F) ≃ₗ[F] (Fin m → F)) (b : Fin m → F) {c : (Fin m → F) → F}
    {g : MvPolynomial (Fin m) F} (hg : IsDgmMinWeightPoly F m t s g)
    (heval : evalFuncLinearMap F m g = fun x ↦ c (A x + b)) :
    ∃ f : MvPolynomial (Fin m) F, IsDgmMinWeightPoly F m t s f ∧ evalFuncLinearMap F m f = c := by
  let eAff : (Fin m → F) ≃ᵃ[F] (Fin m → F) :=
    A.toAffineEquiv.trans (AffineEquiv.constVAdd F (Fin m → F) b)
  have heAff : ∀ y : Fin m → F, eAff y = A y + b := fun y ↦ by
    simp [eAff, add_comm]
  refine ⟨eAff.symm.toAffineMap.compMvPolynomial g,
    isDgmMinWeightPoly_compAffine eAff.symm hg, ?_⟩
  ext x
  have hx := congrFun heval (eAff.symm x)
  rw [evalFuncLinearMap_apply] at hx ⊢
  rw [AffineMap.eval_compMvPolynomial, AffineEquiv.coe_toAffineMap, hx, ← heAff,
    eAff.apply_symm_apply]

end AffinePullback

end ReedMuller

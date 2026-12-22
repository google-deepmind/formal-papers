module

public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic

/-!
# Hasse Derivatives, Divided-Power Euler Identities, and Hasse–Schmidt Jet Homomorphisms

This module extends `TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic`,
`TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor`,
`TauCeti.RingTheory.MvPolynomial.OrderAt`, and
`TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic` with commutation, disjoint-support
additivity, total-degree and variable-support bounds, homogeneous divided-power Euler identities,
and universal and pointwise Hasse–Schmidt jet homomorphisms valued in `MvPowerSeries`:

1. **Commutation, disjoint multiplicativity, degree/support bounds, and Euler identity
   (`MvPolynomial.hasseDeriv_comm`, `MvPolynomial.hasseDeriv_comp_of_disjoint`,
   `MvPolynomial.totalDegree_hasseDeriv_le`,
   `MvPolynomial.IsHomogeneous.sum_X_mul_hasseDeriv_single_one`)**: pairwise commutativity of all
   Hasse derivative operators `hasseDeriv a` and `hasseDeriv b`, exact composition
   `(hasseDeriv a).comp (hasseDeriv b) = hasseDeriv (a + b)` for disjointly supported multi-indices,
   first-order specialization `hasseDeriv (Finsupp.single i 1) P = pderiv i P`, `totalDegree`,
   `vars`, and `supported` preservation, and the homogeneous divided-power Euler identity over any
   finite superset of `P.vars`.
2. **Universal and pointwise Hasse–Taylor jet homomorphisms (`MvPolynomial.hasseJetHom`,
   `MvPolynomial.hasseJetAtHom`)**: the `R`-algebra homomorphisms assembling all Hasse derivatives
   `P ↦ (fun d ↦ hasseDeriv d P)` in `MvPowerSeries σ (MvPolynomial σ R)` and their basepoint
   evaluations `P ↦ (fun d ↦ eval a (hasseDeriv d P))` in `MvPowerSeries σ R`.
3. **Differential equivariance and evaluation specialization
   (`MvPolynomial.map_eval_hasseJetHom`, `MvPolynomial.hasseJetAtHom_eq_coe_taylor`,
   `MvPolynomial.hasseJetAtHom_taylor`, `MvPolynomial.hasseDeriv_hasseJetHom`,
   `MvPolynomial.hasseDeriv_hasseJetAtHom`)**: specialization of `hasseJetHom` along
   `MvPowerSeries.map (eval a)`, identification of `hasseJetAtHom a P` with the formal power series
   coercion of `taylor a P`, translation compatibility `hasseJetAtHom a (taylor b P) =
   hasseJetAtHom (a + b) P`, and Hasse–Schmidt equivariance intertwining `MvPowerSeries.hasseDeriv`
   with `MvPolynomial.hasseDeriv`.
4. **Counit splitting, characteristic-free faithfulness, vanishing order, and characteristic-`2`
   witnesses (`MvPolynomial.constantCoeff_hasseJetHom`, `MvPolynomial.hasseJetHom_injective`,
   `MvPolynomial.hasseJetAtHom_injective`, `MvPolynomial.le_orderAt_iff_hasseJetAtHom`,
   `MvPolynomial.orderAt_eq_top_iff_hasseJetAtHom_eq_zero`)**: constant-term splitting, injectivity
   of `hasseJetHom` over every commutative semiring and of `hasseJetAtHom a` over every commutative
   ring, vanishing-order characterization via `hasseJetAtHom`, and characteristic-`2` witnesses on
   `X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)` separating Hasse–Taylor jets from iterated ordinary
   partial derivatives.

## Main declarations

* `MvPolynomial.hasseDeriv_comm`, `MvPolynomial.hasseDeriv_hasseDeriv_comm`,
  `MvPolynomial.hasseDeriv_comp_of_disjoint`, `MvPolynomial.hasseDeriv_apply_of_disjoint`:
  commutation and disjoint-support composition of Hasse derivatives.
* `MvPolynomial.hasseDeriv_single_one`, `MvPolynomial.totalDegree_hasseDeriv_le`,
  `MvPolynomial.vars_hasseDeriv_subset`, `MvPolynomial.hasseDeriv_eq_zero_of_totalDegree_lt`,
  `MvPolynomial.hasseDeriv_eq_zero_of_not_support_subset_vars`,
  `MvPolynomial.hasseDeriv_mem_supported`,
  `MvPolynomial.IsHomogeneous.sum_X_mul_hasseDeriv_single_one`: first-order specialization,
  degree/variable bounds, subalgebra stability, and homogeneous Euler identity.
* `MvPolynomial.hasseJetHom`, `MvPolynomial.hasseJetAtHom`,
  `MvPolynomial.coeff_hasseJetHom`, `MvPolynomial.coeff_hasseJetAtHom`,
  `MvPolynomial.coeff_hasseJetAtHom_eq_coeff_taylor`: universal and pointwise Hasse–Taylor jet
  `R`-algebra homomorphisms into `MvPowerSeries` and their coefficient formulas.
* `MvPolynomial.map_eval_hasseJetHom`, `MvPolynomial.hasseJetAtHom_eq_coe_taylor`,
  `MvPolynomial.hasseJetAtHom_zero`, `MvPolynomial.hasseJetAtHom_taylor`,
  `MvPolynomial.hasseDeriv_hasseJetHom`, `MvPolynomial.hasseDeriv_hasseJetAtHom`: evaluation
  specialization, Taylor shift identification, and Hasse–Schmidt differential equivariance.
* `MvPolynomial.constantCoeff_hasseJetHom`, `MvPolynomial.constantCoeff_hasseJetAtHom`,
  `MvPolynomial.hasseJetHom_injective`, `MvPolynomial.hasseJetAtHom_injective`,
  `MvPolynomial.hasseJetAtHom_eq_iff`, `MvPolynomial.le_orderAt_iff_hasseJetAtHom`,
  `MvPolynomial.orderAt_eq_top_iff_hasseJetAtHom_eq_zero`: constant-term counit identities,
  characteristic-free faithfulness, and vanishing-order characterizations.
* `MvPolynomial.iterate_pderiv_X_sq_zmod_two`, `MvPolynomial.eval_zero_X_sq_zmod_two`,
  `MvPolynomial.coeff_two_hasseJetAtHom_zero_X_sq_zmod_two`,
  `MvPolynomial.hasseJetAtHom_zero_X_sq_zmod_two_ne_zero`,
  `MvPolynomial.orderAt_zero_X_sq_zmod_two`: characteristic-`2` witnesses separating Hasse–Taylor
  jets from ordinary iterated partial derivatives.

## References

* Manik Dhar, Zeev Dvir, *Proof of the Kakeya set conjecture over rings of integers modulo
  square-free $N$*, arXiv:2011.11225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

open Finsupp

section HasseDeriv

variable {σ R : Type*} [CommSemiring R]

/-- All Hasse derivative operators `hasseDeriv a` and `hasseDeriv b` commute as `R`-linear
endomorphisms of `MvPolynomial σ R`. -/
theorem hasseDeriv_comm (a b : σ →₀ ℕ) :
    (hasseDeriv a).comp (hasseDeriv b) =
      (hasseDeriv b : MvPolynomial σ R →ₗ[R] _).comp (hasseDeriv a) := by
  rw [hasseDeriv_comp, hasseDeriv_comp, prod_choose_add_comm, add_comm]

/-- Pointwise commutativity of Hasse derivatives: `∂^a (∂^b P) = ∂^b (∂^a P)`. -/
theorem hasseDeriv_hasseDeriv_comm (a b : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv a (hasseDeriv b P) = hasseDeriv b (hasseDeriv a P) :=
  congr($(hasseDeriv_comm (R := R) a b) P)

/-- When `a` and `b` have disjoint variable supports, `hasseDeriv a` and `hasseDeriv b` compose to
`hasseDeriv (a + b)` with unit binomial prefactor. -/
theorem hasseDeriv_comp_of_disjoint {a b : σ →₀ ℕ} (h : Disjoint a.support b.support) :
    (hasseDeriv a).comp (hasseDeriv b) = (hasseDeriv (a + b) : MvPolynomial σ R →ₗ[R] _) := by
  rw [hasseDeriv_comp]
  have h1 : (a.prod fun j k ↦ (k + b j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hbj : b j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp [hbj]
  rw [h1, one_smul]

/-- Pointwise disjoint-support composition rule: `∂^a (∂^b P) = ∂^(a + b) P` when
`Disjoint a.support b.support`. -/
theorem hasseDeriv_apply_of_disjoint {a b : σ →₀ ℕ} (h : Disjoint a.support b.support)
    (P : MvPolynomial σ R) :
    hasseDeriv a (hasseDeriv b P) = hasseDeriv (a + b) P :=
  congr($(hasseDeriv_comp_of_disjoint (R := R) h) P)

/-- The first-order Hasse derivative along `Finsupp.single i 1` coincides with the ordinary partial
derivative `pderiv i`. -/
@[simp]
theorem hasseDeriv_single_one (i : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single i 1) P = pderiv i P := by
  simpa using factorial_smul_hasseDeriv_single i 1 P

/-- The `d`-th Hasse derivative lowers total degree by at least `d.degree`:
`(hasseDeriv d P).totalDegree ≤ P.totalDegree - d.degree`. -/
theorem totalDegree_hasseDeriv_le (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).totalDegree ≤ P.totalDegree - d.degree := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  have hmd : m + d ∈ P.support := mem_support_iff.mpr (right_ne_zero_of_mul hm)
  have hle : (m + d).degree ≤ P.totalDegree := le_totalDegree hmd
  rw [map_add] at hle
  change m.degree ≤ _
  omega

/-- Taking any Hasse derivative `hasseDeriv d P` does not introduce new variables:
`(hasseDeriv d P).vars ⊆ P.vars`. -/
theorem vars_hasseDeriv_subset (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv d P).vars ⊆ P.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨m, hm, hmi⟩ := hi
  rw [mem_support_iff, hasseDeriv_coeff] at hm
  refine ⟨m + d, mem_support_iff.mpr (right_ne_zero_of_mul hm), ?_⟩
  rw [Finsupp.mem_support_iff, add_apply]
  have := Finsupp.mem_support_iff.mp hmi
  omega

/-- Every Hasse derivative of total order `d.degree` strictly greater than `P.totalDegree`
annihilates `P`. -/
theorem hasseDeriv_eq_zero_of_totalDegree_lt {d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < d.degree) : hasseDeriv d P = 0 := by
  ext m
  have hlt : P.totalDegree < ∑ i ∈ (m + d).support, (m + d) i := by
    rw [← Finsupp.degree_apply, map_add]
    omega
  simp [hasseDeriv_coeff, coeff_eq_zero_of_totalDegree_lt hlt]

/-- If `d` differentiates with respect to at least one variable outside `P.vars`
(`¬ d.support ⊆ P.vars`), then `hasseDeriv d P = 0`. -/
theorem hasseDeriv_eq_zero_of_not_support_subset_vars {d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : ¬ d.support ⊆ P.vars) : hasseDeriv d P = 0 := by
  classical
  obtain ⟨i, hid, hiP⟩ := Finset.not_subset.mp h
  rw [mem_vars_iff_degreeOf_ne_zero, not_not] at hiP
  have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hid)
  exact hasseDeriv_eq_zero_of_degreeOf_lt (i := i) (by omega)

/-- For every subset `s : Set σ`, the subalgebra `supported R s` of polynomials in variables from
`s` is stable under every Hasse derivative `hasseDeriv d`. -/
theorem hasseDeriv_mem_supported (d : σ →₀ ℕ) {s : Set σ} {P : MvPolynomial σ R}
    (hP : P ∈ supported R s) : hasseDeriv d P ∈ supported R s := by
  rw [mem_supported] at hP ⊢
  exact (Finset.coe_subset.mpr (vars_hasseDeriv_subset d P)).trans hP

/-- **Homogeneous Euler identity for first-order Hasse derivatives**: if `P` is homogeneous of
degree `n` and `s : Finset σ` contains `P.vars`, then
`∑ i ∈ s, X i * hasseDeriv (Finsupp.single i 1) P = n • P`. -/
theorem IsHomogeneous.sum_X_mul_hasseDeriv_single_one {n : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous n) {s : Finset σ} (hs : P.vars ⊆ s) :
    ∑ i ∈ s, X i * hasseDeriv (Finsupp.single i 1) P = n • P := by
  classical
  simp only [hasseDeriv_single_one]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  have hsum : ∑ i ∈ s, X i * pderiv i P =
      ∑ m ∈ P.support, ∑ i ∈ s, X i * pderiv i (monomial m (P.coeff m)) := by
    conv_lhs =>
      arg 2
      ext i
      rw [P.as_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmsub : m.support ⊆ s :=
    fun i hi ↦ hs ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
  simp_rw [X_mul_pderiv_monomial, ← Finset.sum_smul]
  congr 1
  rw [← Finset.sum_subset hmsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
  simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hm)

end HasseDeriv

section JetHom

variable {σ R : Type*} [CommSemiring R]

variable (σ R) in
/-- The universal Hasse–Taylor jet `R`-algebra homomorphism
`j_{σ, R} : MvPolynomial σ R →ₐ[R] MvPowerSeries σ (MvPolynomial σ R)` sending `P` to the formal
power series whose `d`-th coefficient is `hasseDeriv d P`. -/
noncomputable def hasseJetHom :
    MvPolynomial σ R →ₐ[R] MvPowerSeries σ (MvPolynomial σ R) where
  toRingHom :=
    (coeToMvPowerSeries.ringHom (σ := σ) (R := MvPolynomial σ R)).comp
      ((taylor (X : σ → MvPolynomial σ R)).toRingHom.comp (map C))
  commutes' r := by
    simp [MvPowerSeries.algebraMap_apply, algebraMap_eq]

/-- Explicit formal power series formula for `MvPolynomial.hasseJetHom`. -/
theorem hasseJetHom_def (P : MvPolynomial σ R) :
    hasseJetHom σ R P =
      (taylor (X : σ → MvPolynomial σ R) (map C P) : MvPowerSeries σ (MvPolynomial σ R)) :=
  rfl

/-- The `d`-th formal power series coefficient of `hasseJetHom σ R P` is `hasseDeriv d P`. -/
@[simp, grind =]
theorem coeff_hasseJetHom (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (hasseJetHom σ R P) = hasseDeriv d P := by
  rw [hasseJetHom_def, coeff_coe, coeff_taylor_X_map_C]

/-- The Hasse–Taylor jet `R`-algebra homomorphism at a basepoint `a : σ → R`, sending `P` to the
formal power series whose `d`-th coefficient is `eval a (hasseDeriv d P)`. -/
noncomputable def hasseJetAtHom (a : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPowerSeries σ R :=
  (coeToMvPowerSeries.algHom R).comp (taylor a)

/-- Explicit formal power series formula for `MvPolynomial.hasseJetAtHom`. -/
theorem hasseJetAtHom_def (a : σ → R) (P : MvPolynomial σ R) :
    hasseJetAtHom a P = (coeToMvPowerSeries.algHom R).comp (taylor a) P :=
  rfl

/-- Each coefficient `MvPowerSeries.coeff d (hasseJetAtHom a P)` coincides with the `d`-th Taylor
coefficient `(taylor a P).coeff d`. -/
theorem coeff_hasseJetAtHom_eq_coeff_taylor (a : σ → R) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (hasseJetAtHom a P) = (taylor a P).coeff d := by
  simp [hasseJetAtHom_def]

/-- The `d`-th formal power series coefficient of `hasseJetAtHom a P` is
`eval a (hasseDeriv d P)`. -/
@[simp, grind =]
theorem coeff_hasseJetAtHom (a : σ → R) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (hasseJetAtHom a P) = eval a (hasseDeriv d P) := by
  rw [coeff_hasseJetAtHom_eq_coeff_taylor, coeff_taylor]

/-- Applying coefficientwise polynomial evaluation `MvPowerSeries.map (eval a)` specializes the
universal Hasse–Taylor jet `hasseJetHom σ R P` to the pointwise jet `hasseJetAtHom a P`. -/
@[simp]
theorem map_eval_hasseJetHom (a : σ → R) (P : MvPolynomial σ R) :
    MvPowerSeries.map (eval a) (hasseJetHom σ R P) = hasseJetAtHom a P := by
  refine MvPowerSeries.ext fun d ↦ ?_
  simp

/-- At any basepoint `a : σ → R`, the pointwise Hasse–Taylor jet `hasseJetAtHom a P` coincides with
the formal power series coercion of the Taylor-shifted polynomial `taylor a P`. -/
theorem hasseJetAtHom_eq_coe_taylor (a : σ → R) (P : MvPolynomial σ R) :
    hasseJetAtHom a P = (taylor a P : MvPowerSeries σ R) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [coeff_hasseJetAtHom_eq_coeff_taylor, coeff_coe]

/-- At the origin `0`, the Hasse–Taylor jet `hasseJetAtHom 0 P` is the canonical formal power
series coercion of `P`. -/
@[simp]
theorem hasseJetAtHom_zero (P : MvPolynomial σ R) :
    hasseJetAtHom 0 P = (P : MvPowerSeries σ R) := by
  rw [hasseJetAtHom_eq_coe_taylor, taylor_zero]

/-- Taking the Hasse–Taylor jet at `a` after Taylor-shifting by `b` equals taking the Hasse–Taylor
jet at `a + b`. -/
@[simp]
theorem hasseJetAtHom_taylor (a b : σ → R) (P : MvPolynomial σ R) :
    hasseJetAtHom a (taylor b P) = hasseJetAtHom (a + b) P := by
  rw [hasseJetAtHom_eq_coe_taylor, hasseJetAtHom_eq_coe_taylor, taylor_taylor]

/-- **Universal Hasse–Schmidt differential equivariance**: the `e`-th formal power series Hasse
derivative of `hasseJetHom σ R P` equals `hasseJetHom σ R (hasseDeriv e P)`. -/
@[simp]
theorem hasseDeriv_hasseJetHom (e : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPowerSeries.hasseDeriv e (hasseJetHom σ R P) = hasseJetHom σ R (hasseDeriv e P) := by
  refine MvPowerSeries.ext fun d ↦ ?_
  have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) d e) P
  rw [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul] at hcomp
  rw [MvPowerSeries.coeff_hasseDeriv, coeff_hasseJetHom, coeff_hasseJetHom, hcomp]
  congr 2
  calc
    (e.prod fun j k ↦ (d j + k).choose k)
      = e.prod fun j k ↦ (k + d j).choose k :=
        Finsupp.prod_congr fun j _ ↦ by rw [add_comm]
    _ = d.prod fun j k ↦ (k + e j).choose k := prod_choose_add_comm e d

/-- **Pointwise Hasse–Schmidt differential equivariance**: the `e`-th formal power series Hasse
derivative of `hasseJetAtHom a P` equals `hasseJetAtHom a (hasseDeriv e P)`. -/
@[simp]
theorem hasseDeriv_hasseJetAtHom (a : σ → R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPowerSeries.hasseDeriv e (hasseJetAtHom a P) = hasseJetAtHom a (hasseDeriv e P) := by
  rw [← map_eval_hasseJetHom, MvPowerSeries.hasseDeriv_map, hasseDeriv_hasseJetHom,
    map_eval_hasseJetHom]

/-- Taking the constant term of `hasseJetHom σ R P` recovers `P`. -/
@[simp, grind =]
theorem constantCoeff_hasseJetHom (P : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (hasseJetHom σ R P) = P := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hasseJetHom, hasseDeriv_zero,
    LinearMap.id_apply]

/-- Taking the constant term of `hasseJetAtHom a P` yields `eval a P`. -/
@[simp, grind =]
theorem constantCoeff_hasseJetAtHom (a : σ → R) (P : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (hasseJetAtHom a P) = eval a P := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hasseJetAtHom, hasseDeriv_zero,
    LinearMap.id_apply]

/-- The universal Hasse–Taylor jet homomorphism `hasseJetHom σ R` is injective over every
commutative semiring `R`. -/
theorem hasseJetHom_injective : Function.Injective (hasseJetHom σ R) :=
  Function.LeftInverse.injective constantCoeff_hasseJetHom

/-- Two polynomials have equal universal Hasse–Taylor jets if and only if they are equal. -/
@[simp, grind =]
theorem hasseJetHom_eq_iff {P Q : MvPolynomial σ R} :
    hasseJetHom σ R P = hasseJetHom σ R Q ↔ P = Q :=
  hasseJetHom_injective.eq_iff

/-- **Vanishing-order characterization via Hasse–Taylor jets**: `P` has vanishing order at least `n`
at `a` if and only if `MvPowerSeries.coeff d (hasseJetAtHom a P) = 0` for all multi-indices `d`
with `d.degree < n`. -/
theorem le_orderAt_iff_hasseJetAtHom (P : MvPolynomial σ R) (a : σ → R) (n : ℕ) :
    (n : ℕ∞) ≤ P.orderAt a ↔
      ∀ d : σ →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (hasseJetAtHom a P) = 0 := by
  simp [le_orderAt_iff, coeff_taylor]

/-- A polynomial `P` has infinite vanishing order at `a` (`P.orderAt a = ⊤`) if and only if its
Hasse–Taylor jet `hasseJetAtHom a P` vanishes identically. -/
theorem orderAt_eq_top_iff_hasseJetAtHom_eq_zero (P : MvPolynomial σ R) (a : σ → R) :
    P.orderAt a = ⊤ ↔ hasseJetAtHom a P = 0 := by
  rw [orderAt_def, MvPowerSeries.order_eq_top_iff, hasseJetAtHom_eq_coe_taylor]

end JetHom

section JetAtInjective

variable {σ R : Type*} [CommRing R]

/-- Over any commutative ring `R` (regardless of characteristic), the pointwise Hasse–Taylor jet
homomorphism `hasseJetAtHom a` is injective at every basepoint `a : σ → R`. -/
theorem hasseJetAtHom_injective (a : σ → R) :
    Function.Injective (hasseJetAtHom a) := by
  intro P Q hPQ
  apply taylor_injective a
  exact coe_injective σ R ((hasseJetAtHom_eq_coe_taylor a P).symm.trans
    (hPQ.trans (hasseJetAtHom_eq_coe_taylor a Q)))

/-- Over any commutative ring `R`, two polynomials have equal Hasse–Taylor jets at `a` if and only
if they are equal. -/
@[simp, grind =]
theorem hasseJetAtHom_eq_iff (a : σ → R) {P Q : MvPolynomial σ R} :
    hasseJetAtHom a P = hasseJetAtHom a Q ↔ P = Q :=
  (hasseJetAtHom_injective a).eq_iff

end JetAtInjective

section CharTwoWitnesses

/-- In characteristic `2`, all positive iterates `(pderiv 0)^[k]` (`1 ≤ k`) annihilate
`X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)`. -/
theorem iterate_pderiv_X_sq_zmod_two {k : ℕ} (hk : 1 ≤ k) :
    (pderiv 0)^[k] (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Function.iterate_add_apply, Function.iterate_one]
  have hp1 : pderiv 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    rw [X_pow_eq_monomial, pderiv_monomial]
    simp [show (2 : ZMod 2) = 0 from rfl]
  rw [hp1]
  have hz : ∀ n, (pderiv (R := ZMod 2) (σ := Fin 1) 0)^[n] 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  exact hz m

/-- `X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)` vanishes at the origin `0`. -/
theorem eval_zero_X_sq_zmod_two :
    eval 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
  simp

/-- Unlike ordinary partial derivatives, the degree-`2` Hasse–Taylor jet coefficient of
`X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)` at `0` equals `1`. -/
theorem coeff_two_hasseJetAtHom_zero_X_sq_zmod_two :
    MvPowerSeries.coeff (Finsupp.single 0 2)
      (hasseJetAtHom 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2))) = 1 := by
  rw [coeff_hasseJetAtHom]
  simp [X_pow_eq_monomial]

/-- The Hasse–Taylor jet `hasseJetAtHom 0 (X 0 ^ 2)` over `ZMod 2` is nonzero, witnessing
characteristic-`2` faithfulness of `hasseJetAtHom`. -/
theorem hasseJetAtHom_zero_X_sq_zmod_two_ne_zero :
    hasseJetAtHom 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 2)) h
  rw [coeff_two_hasseJetAtHom_zero_X_sq_zmod_two, map_zero] at hc
  exact one_ne_zero hc

/-- Over `ZMod 2`, the polynomial `X 0 ^ 2` has exact vanishing order `2` at `0`. -/
theorem orderAt_zero_X_sq_zmod_two :
    (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).orderAt 0 = 2 := by
  refine orderAt_eq_coe_iff.mpr ⟨⟨Finsupp.single 0 2, ?_, by simp⟩, fun d hd ↦ ?_⟩
  · rw [taylor_zero, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
    exact one_ne_zero
  · rw [taylor_zero, X_pow_eq_monomial, coeff_monomial, ite_eq_right]
    rintro rfl
    simp at hd

end CharTwoWitnesses

end MvPolynomial

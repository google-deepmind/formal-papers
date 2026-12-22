module

public import Mathlib.Algebra.MvPolynomial.Comap
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Taylor Shift Automorphisms, Directional Forward Differences, and Polarization

This module develops the automorphism-group representation of multivariate Taylor shifts, the
directional and multi-increment forward difference operators on `MvPolynomial σ R`, their discrete
Leibniz and degree-reduction calculus, and coordinate Stirling and factorial polarization formulas
building on `TauCeti.RingTheory.MvPolynomial.OrderAt`,
`TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor`, and `TauCeti.Algebra.Group.ForwardDiff`:

1. **Taylor shift automorphisms and affine contravariant action (`MvPolynomial.taylorEquiv`,
   `MvPolynomial.taylorAutHom`, `MvPolynomial.comap_taylor`)**: over a commutative ring `R`, the
   Taylor shift automorphisms `MvPolynomial.taylorEquiv a` from
   `TauCeti.RingTheory.MvPolynomial.OrderAt` assemble into an injective group homomorphism
   `taylorAutHom R σ : Multiplicative (σ → R) →* (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)`. Under
   `MvPolynomial.comap`, `taylor a` acts on affine points `σ → R` by translation `x ↦ x + a` over
   every commutative semiring `R`.
2. **Directional and multi-increment forward differences (`MvPolynomial.fwdDiff`,
   `MvPolynomial.fwdDiffList`)**: the `R`-linear endomorphisms `Δ_h(p) = taylor h p - p` and their
   iterated list compositions commute pairwise, satisfy the discrete Leibniz identities
   `Δ_h(p * q) = taylor h p * Δ_h(q) + Δ_h(p) * q = p * Δ_h(q) + Δ_h(p) * q + Δ_h(p) * Δ_h(q)`,
   intertwine polynomial evaluation with functional forward differences `_root_.fwdDiff`, preserve
   top-degree coefficients in `taylor h p`, and strictly drop
   `totalDegree` by at least `1` at each step so `(fwdDiff h)^[k] p = 0` whenever
   `p.totalDegree < k`.
3. **Coordinate annihilation, Stirling power differences, and factorial polarization
   (`MvPolynomial.taylor_piSingle_of_notMem_vars`, `MvPolynomial.eval_zero_iterate_fwdDiff_X_pow`,
   `MvPolynomial.iterate_fwdDiff_X_pow_self`)**: coordinate shifts along `Pi.single i a` fix
   polynomials independent of `X i`, intertwine univariate polynomials `g.toMvPolynomial i` with
   univariate forward differences, evaluate `k`-th coordinate differences of `X i ^ m` at `0` to
   `k! * S(m, k)`, and polarize `(fwdDiff (Pi.single i 1))^[m] (X i ^ m)` to the constant
   polynomial `m!`.

## Main declarations

* `MvPolynomial.taylor_injective_center`, `MvPolynomial.taylor_eq_taylor_iff`,
  `MvPolynomial.comap_taylor`: faithfulness and affine translation pullback of `MvPolynomial.taylor`
  over commutative semirings.
* `MvPolynomial.taylorEquiv_zero`, `MvPolynomial.taylorEquiv_add`, `MvPolynomial.taylorEquiv_neg`,
  `MvPolynomial.taylorEquiv_eq_iff`, `MvPolynomial.comapEquiv_taylorEquiv`,
  `MvPolynomial.taylorAutHom`, `MvPolynomial.taylorAutHom_injective`: group-law lemmas and faithful
  translation representation for `MvPolynomial.taylorEquiv` over commutative rings.
* `MvPolynomial.fwdDiff`, `MvPolynomial.fwdDiffList`, `MvPolynomial.fwdDiff_comm`,
  `MvPolynomial.fwdDiff_mul`, `MvPolynomial.fwdDiff_mul_eq_add_mul`,
  `MvPolynomial.eval_iterate_fwdDiff`: directional and multi-increment forward difference operators,
  commutation, discrete Leibniz rules, and evaluation intertwining.
* `MvPolynomial.coeff_taylor_eq_coeff_of_totalDegree_le`,
  `MvPolynomial.coeff_fwdDiff_eq_zero_of_totalDegree_le`, `MvPolynomial.totalDegree_fwdDiff_le`,
  `MvPolynomial.totalDegree_iterate_fwdDiff_le`,
  `MvPolynomial.iterate_fwdDiff_eq_zero_of_totalDegree_lt`: top-degree Taylor invariance and degree
  reduction of forward differences.
* `MvPolynomial.taylor_piSingle_of_notMem_vars`, `MvPolynomial.fwdDiff_piSingle_of_notMem_vars`,
  `MvPolynomial.eval_zero_iterate_fwdDiff_toMvPolynomial`,
  `MvPolynomial.eval_zero_iterate_fwdDiff_aeval_X`,
  `MvPolynomial.eval_zero_iterate_fwdDiff_X_pow`, `MvPolynomial.iterate_fwdDiff_X_pow_self`:
  coordinate annihilation, Stirling power formula, and exact factorial polarization.
* `MvPolynomial.fwdDiff_X_zero_sq_mul_X_one`,
  `MvPolynomial.iterate_two_fwdDiff_X_zero_sq_mul_X_one`,
  `MvPolynomial.fwdDiff_one_iterate_two_fwdDiff_X_zero_sq_mul_X_one`: concrete forward-difference
  witnesses in `MvPolynomial (Fin 2) ℤ`.
-/

@[expose] public section

namespace MvPolynomial

open Finsupp

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Over any commutative semiring `R`, the Taylor shift endomorphism `a ↦ taylor a` is injective in
the shift center `a : σ → R`. -/
theorem taylor_injective_center :
    Function.Injective (taylor : (σ → R) → MvPolynomial σ R →ₐ[R] MvPolynomial σ R) := by
  intro a b hab
  funext i
  have h :=
    congrArg (fun f : MvPolynomial σ R →ₐ[R] MvPolynomial σ R ↦ constantCoeff (f (X i))) hab
  simpa using h

/-- Two Taylor shift algebra endomorphisms coincide if and only if their shift centers coincide. -/
@[simp, grind =]
theorem taylor_eq_taylor_iff {a b : σ → R} : taylor a = taylor b ↔ a = b :=
  taylor_injective_center.eq_iff

/-- Contravariant pullback along `taylor a` translates affine points `x : σ → R` to `x + a`. -/
@[simp]
theorem comap_taylor (a x : σ → R) : comap (taylor a) x = x + a := by
  funext i
  simp [comap_apply]

/-- For every multi-index `m` with `p.totalDegree ≤ m.degree`, the `m`-th coefficient of the Taylor
shift `taylor h p` equals `p.coeff m`. -/
theorem coeff_taylor_eq_coeff_of_totalDegree_le (h : σ → R) {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : p.totalDegree ≤ m.degree) :
    (taylor h p).coeff m = p.coeff m := by
  classical
  rw [coeff_taylor]
  have hd : hasseDeriv m p = C (p.coeff m) := by
    ext k
    rw [hasseDeriv_coeff, coeff_C]
    by_cases hk : k = 0
    · subst hk
      simp [Finsupp.prod]
    · rw [ite_eq_right hk]
      have hkpos : 0 < k.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff k).mp hk)
      have hdeg : p.totalDegree < ∑ i ∈ (k + m).support, (k + m) i := by
        rw [← Finsupp.degree_apply, map_add]
        omega
      rw [coeff_eq_zero_of_totalDegree_lt hdeg, mul_zero]
  rw [hd, eval_C]

/-- Shifting only the `i`-th coordinate by `a` leaves every polynomial `p` with `i ∉ p.vars`
unchanged. -/
theorem taylor_piSingle_of_notMem_vars [DecidableEq σ] {i : σ} (a : R) {p : MvPolynomial σ R}
    (hi : i ∉ p.vars) : taylor (Pi.single i a) p = p := by
  have hp : p ∈ supported R {j : σ | j ≠ i} := by
    rw [mem_supported]
    intro j hj
    exact ne_of_mem_of_not_mem hj hi
  rw [supported_eq_range_rename, AlgHom.mem_range] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [taylor_rename]
  have h0 : Pi.single i a ∘ ((↑) : {j : σ | j ≠ i} → σ) = 0 := by
    funext j
    exact Pi.single_eq_of_ne (M := fun _ ↦ R) j.property a
  rw [h0, taylor_zero]

end CommSemiring

section TaylorAut

variable {R σ : Type*} [CommRing R]

@[simp]
theorem taylorEquiv_toAlgHom (a : σ → R) :
    (taylorEquiv a : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) = taylor a :=
  AlgHom.ext fun p ↦ congrFun (coe_taylorEquiv a) p

/-- The Taylor shift automorphism at `0` is the identity automorphism `1`. -/
@[simp]
theorem taylorEquiv_zero : taylorEquiv (0 : σ → R) = 1 := by
  ext p
  simp [AlgEquiv.one_apply]

/-- Taylor shift automorphisms convert addition of centers into automorphism composition (`*`). -/
theorem taylorEquiv_add (a b : σ → R) :
    taylorEquiv (a + b) = taylorEquiv a * taylorEquiv b := by
  ext p
  simp [AlgEquiv.mul_apply, taylor_taylor]

/-- Negating the shift center inverts the Taylor shift automorphism in the automorphism group. -/
theorem taylorEquiv_neg (a : σ → R) :
    taylorEquiv (-a) = (taylorEquiv a)⁻¹ :=
  (taylorEquiv_symm a).symm

/-- Two Taylor shift automorphisms are equal if and only if their shift centers are equal. -/
@[simp, grind =]
theorem taylorEquiv_eq_iff {a b : σ → R} :
    taylorEquiv a = taylorEquiv b ↔ a = b := by
  refine ⟨fun h ↦ taylor_injective_center (AlgHom.ext fun p ↦ ?_), fun h ↦ h ▸ rfl⟩
  simpa using congr($h p)

/-- The contravariant bijection `comapEquiv (taylorEquiv a)` on affine space `σ → R` is
translation by `a`. -/
@[simp]
theorem comapEquiv_taylorEquiv (a x : σ → R) :
    comapEquiv (taylorEquiv a) x = x + a := by
  change comap (taylorEquiv a : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) x = x + a
  rw [taylorEquiv_toAlgHom, comap_taylor]

variable (R σ) in
/-- The Taylor translation representation sending each additive shift `a : σ → R` to the `R`-algebra
automorphism `taylorEquiv a` of `MvPolynomial σ R`. -/
noncomputable def taylorAutHom :
    Multiplicative (σ → R) →* (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  toFun a := taylorEquiv a.toAdd
  map_one' := by simp [toAdd_one]
  map_mul' a b := by simp [toAdd_mul, taylorEquiv_add]

/-- Explicit formula for `MvPolynomial.taylorAutHom` on elements of `Multiplicative (σ → R)`. -/
theorem taylorAutHom_def (a : Multiplicative (σ → R)) :
    taylorAutHom R σ a = taylorEquiv a.toAdd :=
  rfl

@[simp, grind =]
theorem taylorAutHom_ofAdd (a : σ → R) :
    taylorAutHom R σ (Multiplicative.ofAdd a) = taylorEquiv a :=
  rfl

/-- The Taylor translation representation `taylorAutHom R σ` is faithful (injective). -/
theorem taylorAutHom_injective : Function.Injective (taylorAutHom R σ) := by
  intro a b hab
  exact Multiplicative.toAdd.injective (taylorEquiv_eq_iff.mp hab)

end TaylorAut

section FwdDiff

variable {σ R : Type*} [CommRing R]

/-- The directional forward difference operator `Δ_h(p) = taylor h p - p` along `h : σ → R` as an
`R`-linear endomorphism of `MvPolynomial σ R`. -/
noncomputable def fwdDiff (h : σ → R) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (taylor h).toLinearMap - LinearMap.id

/-- Explicit linear-map definition of `MvPolynomial.fwdDiff`. -/
theorem fwdDiff_def (h : σ → R) :
    fwdDiff h = (taylor h).toLinearMap - LinearMap.id :=
  rfl

/-- Pointwise formula `fwdDiff h p = taylor h p - p`. -/
@[grind =]
theorem fwdDiff_apply (h : σ → R) (p : MvPolynomial σ R) :
    fwdDiff h p = taylor h p - p :=
  rfl

/-- The multi-increment directional forward difference operator along a list of shift vectors
`hs : List (σ → R)`, defined as the right fold of `fwdDiff` compositions. -/
noncomputable def fwdDiffList (hs : List (σ → R)) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  hs.foldr (fun h acc ↦ (fwdDiff h).comp acc) LinearMap.id

/-- Explicit right-fold definition of `MvPolynomial.fwdDiffList`. -/
theorem fwdDiffList_def (hs : List (σ → R)) :
    fwdDiffList hs = hs.foldr (fun h acc ↦ (fwdDiff h).comp acc) LinearMap.id :=
  rfl

@[simp, grind =]
theorem fwdDiffList_nil :
    fwdDiffList ([] : List (σ → R)) = LinearMap.id :=
  rfl

@[simp, grind =]
theorem fwdDiffList_cons (h : σ → R) (hs : List (σ → R)) :
    fwdDiffList (h :: hs) = (fwdDiff h).comp (fwdDiffList hs) :=
  rfl

/-- Applying `fwdDiffList (h :: hs)` to `p` equals `fwdDiff h (fwdDiffList hs p)`. -/
theorem fwdDiffList_cons_apply (h : σ → R) (hs : List (σ → R)) (p : MvPolynomial σ R) :
    fwdDiffList (h :: hs) p = fwdDiff h (fwdDiffList hs p) :=
  rfl

/-- Multi-increment forward differences convert list concatenation into endomorphism composition. -/
theorem fwdDiffList_append (hs₁ hs₂ : List (σ → R)) :
    fwdDiffList (hs₁ ++ hs₂) = (fwdDiffList hs₁).comp (fwdDiffList hs₂) := by
  induction hs₁ with
  | nil => simp
  | cons h hs₁ ih =>
    rw [List.cons_append, fwdDiffList_cons, ih, fwdDiffList_cons, LinearMap.comp_assoc]

/-- Applying `fwdDiffList` along `List.replicate n h` coincides with the `n`-th iterate
`(fwdDiff h)^[n]`. -/
theorem fwdDiffList_replicate_apply (n : ℕ) (h : σ → R) (p : MvPolynomial σ R) :
    fwdDiffList (List.replicate n h) p = (fwdDiff h)^[n] p := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, fwdDiffList_cons_apply, ih, Function.iterate_succ_apply']

/-- The directional forward difference along the zero vector is the zero linear map. -/
@[simp]
theorem fwdDiff_zero_left : fwdDiff (0 : σ → R) = 0 := by
  ext p
  simp [fwdDiff_apply]

/-- Directional forward differences annihilate scalar constant polynomials `C r`. -/
@[simp]
theorem fwdDiff_C (h : σ → R) (r : R) : fwdDiff h (C r) = 0 := by
  simp [fwdDiff_apply]

/-- Directional forward differences annihilate `1`. -/
@[simp]
theorem fwdDiff_one (h : σ → R) : fwdDiff h (1 : MvPolynomial σ R) = 0 := by
  simp [fwdDiff_apply]

/-- Applying `fwdDiff h` to a coordinate variable `X i` yields the constant polynomial `C (h i)`. -/
@[simp]
theorem fwdDiff_X (h : σ → R) (i : σ) : fwdDiff h (X i) = C (h i) := by
  simp [fwdDiff_apply]

/-- Directional forward difference operators along any two increments commute pointwise. -/
theorem fwdDiff_comm (h₁ h₂ : σ → R) (p : MvPolynomial σ R) :
    fwdDiff h₁ (fwdDiff h₂ p) = fwdDiff h₂ (fwdDiff h₁ p) := by
  simp only [fwdDiff_apply, map_sub, taylor_taylor, add_comm h₁ h₂]
  abel

/-- Directional forward difference operators commute as `R`-linear endomorphisms. -/
theorem fwdDiff_comp_comm (h₁ h₂ : σ → R) :
    (fwdDiff h₁).comp (fwdDiff h₂) = (fwdDiff h₂).comp (fwdDiff h₁) :=
  LinearMap.ext (fwdDiff_comm h₁ h₂)

/-- Shifted discrete Leibniz rule: `Δ_h(p * q) = τ_h(p) * Δ_h(q) + Δ_h(p) * q`. -/
theorem fwdDiff_mul (h : σ → R) (p q : MvPolynomial σ R) :
    fwdDiff h (p * q) = taylor h p * fwdDiff h q + fwdDiff h p * q := by
  simp only [fwdDiff_apply, map_mul]
  ring

/-- Unshifted discrete Leibniz rule:
`Δ_h(p * q) = p * Δ_h(q) + Δ_h(p) * q + Δ_h(p) * Δ_h(q)`. -/
theorem fwdDiff_mul_eq_add_mul (h : σ → R) (p q : MvPolynomial σ R) :
    fwdDiff h (p * q) = p * fwdDiff h q + fwdDiff h p * q + fwdDiff h p * fwdDiff h q := by
  simp only [fwdDiff_apply, map_mul]
  ring

/-- Polynomial evaluation intertwines `fwdDiff h` with the functional forward difference operator
`_root_.fwdDiff h` on `σ → R`. -/
theorem eval_fwdDiff (h : σ → R) (p : MvPolynomial σ R) (x : σ → R) :
    eval x (fwdDiff h p) = _root_.fwdDiff h (fun y ↦ eval y p) x := by
  simp [fwdDiff_apply, _root_.fwdDiff]

/-- Polynomial evaluation intertwines all iterates `(fwdDiff h)^[n]` with the `n`-th functional
forward difference `(_root_.fwdDiff h)^[n]` on `σ → R`. -/
theorem eval_iterate_fwdDiff (h : σ → R) (n : ℕ) (p : MvPolynomial σ R) (x : σ → R) :
    eval x ((fwdDiff h)^[n] p) = (_root_.fwdDiff h)^[n] (fun y ↦ eval y p) x := by
  induction n generalizing p x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have hstep : (fun y ↦ eval y (fwdDiff h p)) = _root_.fwdDiff h (fun y ↦ eval y p) := by
      funext y
      exact eval_fwdDiff h p y
    rw [hstep]

/-- Every coefficient of `fwdDiff h p` of total degree at least `p.totalDegree` vanishes. -/
theorem coeff_fwdDiff_eq_zero_of_totalDegree_le (h : σ → R) {p : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : p.totalDegree ≤ m.degree) :
    (fwdDiff h p).coeff m = 0 := by
  simp [fwdDiff_apply, coeff_taylor_eq_coeff_of_totalDegree_le h hm]

/-- Applying `fwdDiff h` lowers the total degree of any multivariate polynomial by at least `1`
(clamped at `0` for constants). -/
theorem totalDegree_fwdDiff_le (h : σ → R) (p : MvPolynomial σ R) :
    (fwdDiff h p).totalDegree ≤ p.totalDegree - 1 := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  by_cases hp : p.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hp, fwdDiff_C] at hm
    simp at hm
  · rw [mem_support_iff] at hm
    have hlt : m.degree < p.totalDegree := by
      by_contra hge
      exact hm (coeff_fwdDiff_eq_zero_of_totalDegree_le h (not_lt.mp hge))
    rw [Finsupp.degree_apply] at hlt
    exact Nat.le_sub_one_of_lt hlt

/-- Iterating `fwdDiff h` `k` times bounds total degree by `p.totalDegree - k`. -/
theorem totalDegree_iterate_fwdDiff_le (h : σ → R) (k : ℕ) (p : MvPolynomial σ R) :
    ((fwdDiff h)^[k] p).totalDegree ≤ p.totalDegree - k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (fwdDiff h p)).trans ((Nat.sub_le_sub_right (totalDegree_fwdDiff_le h p) k).trans
      (by omega))

/-- Iterating `fwdDiff h` strictly beyond `p.totalDegree` annihilates `p`. -/
theorem iterate_fwdDiff_eq_zero_of_totalDegree_lt (h : σ → R) {k : ℕ} {p : MvPolynomial σ R}
    (hk : p.totalDegree < k) : (fwdDiff h)^[k] p = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h0 : ((fwdDiff h)^[p.totalDegree] p).totalDegree = 0 := by
    have := totalDegree_iterate_fwdDiff_le h p.totalDegree p
    omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [show p.totalDegree + r + 1 = r + (1 + p.totalDegree) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hc, fwdDiff_C]
  have hz : ∀ n, (fwdDiff h)^[n] (0 : MvPolynomial σ R) = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  exact hz r

/-- Multi-increment forward differences along `hs` bound total degree by
`p.totalDegree - hs.length`. -/
theorem totalDegree_fwdDiffList_le (hs : List (σ → R)) (p : MvPolynomial σ R) :
    (fwdDiffList hs p).totalDegree ≤ p.totalDegree - hs.length := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    rw [fwdDiffList_cons_apply, List.length_cons]
    exact (totalDegree_fwdDiff_le h _).trans ((Nat.sub_le_sub_right ih 1).trans (by omega))

/-- Multi-increment forward differences along a list of length strictly exceeding `p.totalDegree`
annihilate `p`. -/
theorem fwdDiffList_eq_zero_of_totalDegree_lt {hs : List (σ → R)} {p : MvPolynomial σ R}
    (hdeg : p.totalDegree < hs.length) : fwdDiffList hs p = 0 := by
  cases hs with
  | nil => simp at hdeg
  | cons h hs =>
    rw [List.length_cons] at hdeg
    have h0 : (fwdDiffList hs p).totalDegree = 0 := by
      have := totalDegree_fwdDiffList_le hs p
      omega
    rw [fwdDiffList_cons_apply, totalDegree_eq_zero_iff_eq_C.mp h0, fwdDiff_C]

end FwdDiff

section Polarization

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- Differencing in a coordinate `i ∉ p.vars` annihilates `p`. -/
theorem fwdDiff_piSingle_of_notMem_vars {i : σ} (a : R) {p : MvPolynomial σ R}
    (hi : i ∉ p.vars) : fwdDiff (Pi.single i a) p = 0 := by
  rw [fwdDiff_apply, taylor_piSingle_of_notMem_vars a hi, sub_self]

/-- Evaluating the `k`-th unit coordinate difference of a univariate polynomial `g.toMvPolynomial i`
at `0` coincides with the `k`-th univariate forward difference of `g.eval` at `0`. -/
theorem eval_zero_iterate_fwdDiff_toMvPolynomial (i : σ) (g : Polynomial R) (k : ℕ) :
    eval 0 ((fwdDiff (Pi.single i (1 : R)))^[k] (g.toMvPolynomial i)) =
      (_root_.fwdDiff (1 : R))^[k] (fun t ↦ g.eval t) 0 := by
  rw [eval_iterate_fwdDiff]
  have hcomp : ∀ n (x : σ → R),
      (_root_.fwdDiff (Pi.single i (1 : R)))^[n] (fun y ↦ eval y (g.toMvPolynomial i)) x =
        (_root_.fwdDiff (1 : R))^[n] (fun t ↦ g.eval t) (x i) := by
    intro n
    induction n with
    | zero => intro x; simp [eval_toMvPolynomial]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [_root_.fwdDiff, ih, Pi.add_apply, Pi.single_eq_same]
  simpa using hcomp k 0

/-- Evaluating the `k`-th unit coordinate difference of `Polynomial.aeval (X i) g` at `0` coincides
with the `k`-th univariate forward difference of `g.eval` at `0`. -/
theorem eval_zero_iterate_fwdDiff_aeval_X (i : σ) (g : Polynomial R) (k : ℕ) :
    eval 0 ((fwdDiff (Pi.single i (1 : R)))^[k] (Polynomial.aeval (X i : MvPolynomial σ R) g)) =
      (_root_.fwdDiff (1 : R))^[k] (fun t ↦ g.eval t) 0 :=
  eval_zero_iterate_fwdDiff_toMvPolynomial i g k

/-- **Stirling power difference formula**: the `k`-th unit coordinate forward difference of
`X i ^ m` evaluated at `0` equals `k! * S(m, k)` in `R`. -/
theorem eval_zero_iterate_fwdDiff_X_pow (i : σ) (k m : ℕ) :
    eval 0 ((fwdDiff (Pi.single i (1 : R)))^[k] (X i ^ m : MvPolynomial σ R)) =
      (k.factorial : R) * (m.stirlingSecond k : R) := by
  have hX : (X i ^ m : MvPolynomial σ R) = (Polynomial.X ^ m : Polynomial R).toMvPolynomial i := by
    simp [map_pow, Polynomial.toMvPolynomial_X]
  rw [hX, eval_zero_iterate_fwdDiff_toMvPolynomial]
  simpa [Polynomial.eval_pow, Polynomial.eval_X] using
    TauCeti.fwdDiff_iter_pow_apply_zero (R := R) k m

/-- **Factorial polarization identity**: applying the unit `i`-th coordinate forward difference `m`
times to `X i ^ m` yields the constant polynomial `m!`. -/
theorem iterate_fwdDiff_X_pow_self (i : σ) (m : ℕ) :
    (fwdDiff (Pi.single i (1 : R)))^[m] (X i ^ m : MvPolynomial σ R) =
      (m.factorial : MvPolynomial σ R) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hdeg : (X i ^ m : MvPolynomial σ R).totalDegree = m := totalDegree_X_pow i m
  have h0 :
      (((fwdDiff (Pi.single i (1 : R)))^[m] (X i ^ m : MvPolynomial σ R))).totalDegree = 0 := by
    have := totalDegree_iterate_fwdDiff_le (Pi.single i (1 : R)) m (X i ^ m)
    omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp h0
  have heval := congrArg (eval (0 : σ → R)) hc
  rw [eval_C, eval_zero_iterate_fwdDiff_X_pow, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
    at heval
  rw [hc, ← heval, map_natCast]

end Polarization

section Witnesses

/-- Concrete witness in `ℤ[X₀, X₁]`: `Δ_{e₀}(X₀² X₁) = (2 X₀ + 1) X₁`. -/
theorem fwdDiff_X_zero_sq_mul_X_one :
    fwdDiff (Pi.single 0 1) (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) =
      (2 * X 0 + 1) * X 1 := by
  simp only [fwdDiff_apply, map_mul, map_pow, taylor_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_one, map_zero]
  ring

/-- Concrete witness in `ℤ[X₀, X₁]`: `Δ_{e₀}²(X₀² X₁) = 2 X₁`. -/
theorem iterate_two_fwdDiff_X_zero_sq_mul_X_one :
    (fwdDiff (Pi.single 0 1))^[2] (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) =
      2 * X 1 := by
  rw [Function.iterate_succ_apply, Function.iterate_one, fwdDiff_X_zero_sq_mul_X_one]
  simp only [fwdDiff_apply, map_mul, map_add, map_ofNat, map_one, taylor_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
  ring

/-- Concrete witness in `ℤ[X₀, X₁]`: `Δ_{e₁}(Δ_{e₀}²(X₀² X₁)) = 2`. -/
theorem fwdDiff_one_iterate_two_fwdDiff_X_zero_sq_mul_X_one :
    fwdDiff (Pi.single 1 1)
      ((fwdDiff (Pi.single 0 1))^[2] (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ)) = 2 := by
  rw [iterate_two_fwdDiff_X_zero_sq_mul_X_one]
  simp only [fwdDiff_apply, map_mul, map_ofNat, taylor_X, Pi.single_eq_same, map_one]
  ring

end Witnesses

end MvPolynomial

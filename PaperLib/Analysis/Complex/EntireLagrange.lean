module

public import PaperLib.Analysis.Complex.HermiteRationalIntegral
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial Lagrange Extrapolation and Entire Convergence

This module develops the algebraic and complex-analytic theory of polynomial Lagrange
extrapolation, transposed Vandermonde determinants, Cramer's rule for power-moment systems, and
Walsh's locally-uniform convergence theorem for entire functions:

1. **Cramer extrapolation weights and Lagrange basis polynomials** (`namespace Lagrange`):
   `Lagrange.cramerWeight h a j` ($\prod_{k \neq j} (h_k - a) / (h_k - h_j)$), its sign-reversed
   product identity, identification with `(Lagrange.basis Finset.univ h j).eval a`, functoriality
   along field homomorphisms (`Lagrange.map_cramerWeight`, `Complex.ofReal_cramerWeight`), and
   exact reproduction of polynomials of degree `< m` and power moments $h_j^p \mapsto a^p$.
2. **Transposed Vandermonde matrices, Cramer's rule, and sharp moment solvability**
   (`namespace Lagrange`):
   `Lagrange.vandermondeTranspose` and `Lagrange.vandermondeColUpdate`, determinant and
   nonvanishing characterizations, Cramer's determinant-ratio formula
   `Lagrange.cramerWeight_eq_det_vandermondeColUpdate_div_det`, unique moment solvability
   `Lagrange.existsUnique_sum_mul_pow_eq`, and the sharp off-node converse
   `Lagrange.exists_sum_mul_pow_eq_iff_injective`.
3. **Hermite circle error formula, Walsh's disk bound, and entire convergence**
   (`namespace Complex`):
   circular Hermite integral representation `Complex.sub_sum_cramerWeight_eq_circleIntegral`,
   Walsh's quantitative disk error bound `Complex.norm_sub_sum_cramerWeight_le_of_sphere_le`,
   Walsh's theorem `Complex.tendstoUniformlyOn_sum_cramerWeight_of_entire` on compact subsets of
   $\mathbb{C}$ for uniformly bounded distinct node arrays, and parametric scaled entire
   convergence on complex and real compacta.
4. **Concrete witness and sharpness of entireness** (`namespace Complex`):
   a quadratic ($n = 2$) exterior extrapolation witness `Complex.cramerWeight_extrapolation_witness`
   and the simple-pole counterexample `Complex.not_tendsto_sum_cramerWeight_inv_sub_three_halves`
   proving geometric divergence at rate $(5 / 3)^{n + 1}$ outside the disk of holomorphicity.

## Main declarations

* `Lagrange.cramerWeight`, `Lagrange.cramerWeight_eq_prod_sub_div`,
  `Lagrange.cramerWeight_eq_eval_basis`, `Lagrange.map_cramerWeight`,
  `Lagrange.sum_cramerWeight_mul_eq_eval_interpolate`,
  `Lagrange.sum_cramerWeight_mul_eval_eq`, `Lagrange.sum_cramerWeight_mul_pow_eq`: Cramer
  extrapolation weights, Lagrange basis and interpolant identities, and exact polynomial and
  moment reproduction.
* `Lagrange.vandermondeTranspose`, `Lagrange.det_vandermondeTranspose`,
  `Lagrange.det_vandermondeTranspose_ne_zero_iff`, `Lagrange.vandermondeColUpdate`,
  `Lagrange.det_vandermondeColUpdate`,
  `Lagrange.cramerWeight_eq_det_vandermondeColUpdate_div_det`: transposed and column-updated
  Vandermonde matrices and Cramer's determinant-ratio identity.
* `Lagrange.sum_mul_eval_eq_of_forall_sum_mul_pow_eq`,
  `Lagrange.forall_sum_mul_pow_eq_iff_eq_cramerWeight`,
  `Lagrange.existsUnique_sum_mul_pow_eq`,
  `Lagrange.exists_sum_mul_pow_eq_iff_injective`: existence, uniqueness, and sharp off-node
  injectivity converse for discrete power-moment systems.
* `Complex.ofReal_cramerWeight`, `Complex.sub_eval_interpolate_eq_circleIntegral`,
  `Complex.sub_sum_cramerWeight_eq_circleIntegral`,
  `Complex.norm_sub_sum_cramerWeight_le_of_sphere_le`: Hermite circle representation and Walsh's
  quantitative disk error estimate.
* `Complex.tendstoUniformlyOn_sum_cramerWeight_of_entire`,
  `Complex.tendstoUniformlyOn_sum_cramerWeight_mul_entire_complex`,
  `Complex.tendstoUniformlyOn_sum_cramerWeight_mul_entire_real`,
  `Complex.tendsto_sum_cramerWeight_mul_entire_real`: Walsh's entire convergence theorem and
  parametric scaled entire convergence.
* `Complex.cramerWeight_extrapolation_witness`,
  `Complex.mul_sub_sum_cramerWeight_inv_sub_eq_div_nodalPolyComplex`,
  `Complex.norm_sub_sum_cramerWeight_inv_sub_three_halves_ge`,
  `Complex.not_tendsto_sum_cramerWeight_inv_sub_three_halves`: concrete quadratic witness and
  sharpness counterexample for non-entire holomorphic functions.

## References

* Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, et al., *A new method to
  generate superoscillating functions and supershifts*, arXiv:2101.06416 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Lagrange

/-! ### 1. Cramer Extrapolation Weights and Lagrange Basis Polynomials -/

section CramerWeights

open Finset Polynomial

/-- The `j`-th **Cramer extrapolation weight** $\prod_{k \neq j} (h_k - a) / (h_k - h_j)$
associated with a node tuple `h : Fin m → F` and evaluation point `a : F` over a field `F`. -/
noncomputable def cramerWeight {F : Type*} [Field F] {m : ℕ} (h : Fin m → F) (a : F)
    (j : Fin m) : F :=
  ∏ k ∈ Finset.univ.erase j, ((h k - a) / (h k - h j))

/-- Unapplied definitional equation for `Lagrange.cramerWeight`. -/
theorem cramerWeight_def {F : Type*} [Field F] {m : ℕ} :
    cramerWeight (F := F) (m := m) =
      fun h a j ↦ ∏ k ∈ Finset.univ.erase j, ((h k - a) / (h k - h j)) :=
  rfl

/-- Evaluates `Lagrange.cramerWeight` as `∏ k ∈ Finset.univ.erase j, ((h k - a) / (h k - h j))`. -/
@[simp, grind =]
theorem cramerWeight_apply {F : Type*} [Field F] {m : ℕ} (h : Fin m → F) (a : F) (j : Fin m) :
    cramerWeight h a j = ∏ k ∈ Finset.univ.erase j, ((h k - a) / (h k - h j)) :=
  rfl

/-- Sign-reversed product representation of `Lagrange.cramerWeight` in standard Lagrange form
`∏ k ∈ Finset.univ.erase j, ((a - h k) / (h j - h k))`. -/
theorem cramerWeight_eq_prod_sub_div {F : Type*} [Field F] {m : ℕ} (h : Fin m → F) (a : F)
    (j : Fin m) :
    cramerWeight h a j = ∏ k ∈ Finset.univ.erase j, ((a - h k) / (h j - h k)) := by
  rw [cramerWeight_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show h k - a = -(a - h k) by ring, show h k - h j = -(h j - h k) by ring, neg_div_neg_eq]

/-- `Lagrange.cramerWeight h a j` agrees with the `j`-th Lagrange basis polynomial
`Lagrange.basis Finset.univ h j` evaluated at `a`. -/
theorem cramerWeight_eq_eval_basis {F : Type*} [Field F] {m : ℕ} (h : Fin m → F) (a : F)
    (j : Fin m) :
    cramerWeight h a j = (Lagrange.basis Finset.univ h j).eval a := by
  rw [cramerWeight_eq_prod_sub_div, Lagrange.basis, eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, div_eq_inv_mul]

/-- Functoriality of `Lagrange.cramerWeight` under any ring homomorphism `φ : F →+* K` between
fields. -/
theorem map_cramerWeight {F K : Type*} [Field F] [Field K] (φ : F →+* K) {m : ℕ}
    (h : Fin m → F) (a : F) (j : Fin m) :
    φ (cramerWeight h a j) = cramerWeight (φ ∘ h) (φ a) j := by
  simp only [cramerWeight_apply, map_prod, map_div₀, map_sub, Function.comp_apply]

/-- Weighted sum identity identifying `∑ j, cramerWeight h a j * f (h j)` with the Lagrange
interpolant `Lagrange.interpolate Finset.univ h (f ∘ h)` evaluated at `a`. -/
theorem sum_cramerWeight_mul_eq_eval_interpolate {F : Type*} [Field F] {m : ℕ}
    (h : Fin m → F) (a : F) (f : F → F) :
    ∑ j : Fin m, cramerWeight h a j * f (h j) =
      (Lagrange.interpolate Finset.univ h (f ∘ h)).eval a := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cramerWeight_eq_eval_basis, eval_mul, eval_C, Function.comp_apply, mul_comm]

/-- **Exact polynomial reproduction.** When `h : Fin m → F` is injective, the Cramer weights at
`a` reproduce `P.eval a` for every polynomial `P : F[X]` of degree strictly less than `m`. -/
theorem sum_cramerWeight_mul_eval_eq {F : Type*} [Field F] {m : ℕ} {h : Fin m → F}
    (hh : Function.Injective h) (a : F) {P : Polynomial F} (hP : P.degree < m) :
    ∑ j : Fin m, cramerWeight h a j * P.eval (h j) = P.eval a := by
  rw [sum_cramerWeight_mul_eq_eval_interpolate h a (fun x ↦ P.eval x)]
  have hdeg : P.degree < #(Finset.univ : Finset (Fin m)) := by simpa using hP
  exact congrArg (eval a) (Lagrange.eq_interpolate hh.injOn hdeg).symm

/-- **Exact power-moment reproduction.** When `h : Fin m → F` is injective, the Cramer weights at
`a` satisfy `∑ j, cramerWeight h a j * h j ^ p = a ^ p` for every `p : Fin m`. -/
theorem sum_cramerWeight_mul_pow_eq {F : Type*} [Field F] {m : ℕ} {h : Fin m → F}
    (hh : Function.Injective h) (a : F) (p : Fin m) :
    ∑ j : Fin m, cramerWeight h a j * h j ^ (p : ℕ) = a ^ (p : ℕ) := by
  have hdeg : (X ^ (p : ℕ) : Polynomial F).degree < m := by
    simp [p.isLt]
  simpa only [eval_pow, eval_X] using sum_cramerWeight_mul_eval_eq hh a hdeg

end CramerWeights

/-! ### 2. Transposed Vandermonde Determinants and Cramer's Rule -/

section VandermondeCramer

open Finset Matrix

/-- The **transposed Vandermonde matrix** `(Matrix.vandermonde h)ᵀ` with `(p, j)`-entry
`h j ^ (p : ℕ)`. -/
def vandermondeTranspose {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  (Matrix.vandermonde h)ᵀ

/-- Unapplied definitional equation for `Lagrange.vandermondeTranspose`. -/
theorem vandermondeTranspose_def {R : Type*} [CommRing R] {m : ℕ} :
    vandermondeTranspose (R := R) (m := m) = fun h ↦ (Matrix.vandermonde h)ᵀ :=
  rfl

/-- Entrywise evaluation of `Lagrange.vandermondeTranspose`. -/
@[simp, grind =]
theorem vandermondeTranspose_apply {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R)
    (p j : Fin m) :
    vandermondeTranspose h p j = h j ^ (p : ℕ) :=
  rfl

/-- Matrix-vector product of `Lagrange.vandermondeTranspose h` with `X : Fin m → R` as the `p`-th
discrete power moment `∑ j, X j * h j ^ (p : ℕ)`. -/
theorem vandermondeTranspose_mulVec {R : Type*} [CommRing R] {m : ℕ} (h X : Fin m → R)
    (p : Fin m) :
    (vandermondeTranspose h).mulVec X p = ∑ j : Fin m, X j * h j ^ (p : ℕ) := by
  simp only [mulVec, dotProduct, vandermondeTranspose_apply, mul_comm]

/-- Determinant formula for `Lagrange.vandermondeTranspose`:
`(vandermondeTranspose h).det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (h j - h i)`. -/
theorem det_vandermondeTranspose {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) :
    (vandermondeTranspose h).det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (h j - h i) := by
  rw [vandermondeTranspose_def, det_transpose, det_vandermonde]

/-- Over an integral domain `R`, `(vandermondeTranspose h).det ≠ 0` if and only if `h` is
injective. -/
theorem det_vandermondeTranspose_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    {h : Fin m → R} :
    (vandermondeTranspose h).det ≠ 0 ↔ Function.Injective h := by
  rw [vandermondeTranspose_def, det_transpose, det_vandermonde_ne_zero_iff]

/-- The **column-updated transposed Vandermonde matrix** obtained by replacing the `j`-th node of
`h` with the target point `a`. -/
def vandermondeColUpdate {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) (a : R) (j : Fin m) :
    Matrix (Fin m) (Fin m) R :=
  vandermondeTranspose (Function.update h j a)

/-- Unapplied definitional equation for `Lagrange.vandermondeColUpdate`. -/
theorem vandermondeColUpdate_def {R : Type*} [CommRing R] {m : ℕ} :
    vandermondeColUpdate (R := R) (m := m) =
      fun h a j ↦ vandermondeTranspose (Function.update h j a) :=
  rfl

/-- Entrywise evaluation of `Lagrange.vandermondeColUpdate`. -/
@[simp, grind =]
theorem vandermondeColUpdate_apply {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) (a : R)
    (j p k : Fin m) :
    vandermondeColUpdate h a j p k = if k = j then a ^ (p : ℕ) else h k ^ (p : ℕ) := by
  dsimp only [vandermondeColUpdate, vandermondeTranspose]
  by_cases hkj : k = j <;> simp [hkj]

/-- `Lagrange.vandermondeColUpdate h a j` agrees with replacing column `j` of
`Lagrange.vandermondeTranspose h` by the target moment vector `fun p ↦ a ^ (p : ℕ)`. -/
theorem vandermondeColUpdate_eq_updateCol {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R)
    (a : R) (j : Fin m) :
    vandermondeColUpdate h a j =
      (vandermondeTranspose h).updateCol j (fun p ↦ a ^ (p : ℕ)) := by
  ext p k
  by_cases hkj : k = j <;> simp [hkj]

/-- Determinant formula for `Lagrange.vandermondeColUpdate`. -/
theorem det_vandermondeColUpdate {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R) (a : R)
    (j : Fin m) :
    (vandermondeColUpdate h a j).det =
      ∏ r : Fin m, ∏ s ∈ Finset.Ioi r,
        (Function.update h j a s - Function.update h j a r) := by
  rw [vandermondeColUpdate_def, det_vandermondeTranspose]

/-- **Cramer's rule for Lagrange extrapolation weights.** When `h : Fin m → F` is injective over a
field `F`, the `j`-th Cramer weight equals the determinant ratio
`(vandermondeColUpdate h a j).det / (vandermondeTranspose h).det`. -/
theorem cramerWeight_eq_det_vandermondeColUpdate_div_det {F : Type*} [Field F] {m : ℕ}
    {h : Fin m → F} (hh : Function.Injective h) (a : F) (j : Fin m) :
    cramerWeight h a j =
      (vandermondeColUpdate h a j).det / (vandermondeTranspose h).det := by
  let h' : Fin m → F := Function.update h j a
  have hdet_eq : ∀ v : Fin m → F, (vandermondeTranspose v).det = vandermondeProd v := fun v ↦ by
    rw [vandermondeTranspose_def, det_transpose, vandermondeProd_eq_det_vandermonde]
  have hcof_eq : vandermondeCofactor h' j = vandermondeCofactor h j := by
    rw [vandermondeCofactor_apply, vandermondeCofactor_apply]
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun s hs ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
    simp only [h', Function.update_of_ne hsj, Function.update_of_ne hrj]
  have hdet_ne : (vandermondeTranspose h).det ≠ 0 :=
    det_vandermondeTranspose_ne_zero_iff.mpr hh
  have hfac_h : (vandermondeTranspose h).det =
      vandermondeCofactor h j * ∏ k ∈ Finset.univ.erase j, (h j - h k) := by
    rw [hdet_eq, vandermondeProd_eq_vandermondeCofactor_mul h j]
  have hcof_ne : vandermondeCofactor h j ≠ 0 :=
    left_ne_zero_of_mul (hfac_h ▸ hdet_ne)
  have hfac_h' : (vandermondeColUpdate h a j).det =
      vandermondeCofactor h j * ∏ k ∈ Finset.univ.erase j, (a - h k) := by
    rw [vandermondeColUpdate_def, hdet_eq, vandermondeProd_eq_vandermondeCofactor_mul h' j,
      hcof_eq]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [h', Function.update_self, Function.update_of_ne hkj]
  rw [hfac_h', hfac_h, mul_div_mul_left _ _ hcof_ne, ← Finset.prod_div_distrib,
    cramerWeight_eq_prod_sub_div]

end VandermondeCramer

/-! ### 3. Solvability and Sharp Injectivity Converse for the Moment System -/

section MomentSystem

open Finset Polynomial

/-- **Polynomial pairing for discrete moment solutions.** Any solution `X : Fin m → F` to the
power-moment equations `∑ j, X j * h j ^ p = a ^ p` (`p : Fin m`) integrates every polynomial
`Q : F[X]` of degree `< m` to `Q.eval a` without assuming injectivity of `h`. -/
theorem sum_mul_eval_eq_of_forall_sum_mul_pow_eq {F : Type*} [Field F] {m : ℕ}
    {h X : Fin m → F} {a : F}
    (hX : ∀ p : Fin m, ∑ j : Fin m, X j * h j ^ (p : ℕ) = a ^ (p : ℕ))
    {Q : Polynomial F} (hQ : Q.degree < m) :
    ∑ j : Fin m, X j * Q.eval (h j) = Q.eval a := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · have hnat : Q.natDegree < m := by
      rw [degree_eq_natDegree hQ0, Nat.cast_lt] at hQ
      exact hQ
    simp only [eval_eq_sum, sum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : p < m := (le_natDegree_of_mem_supp p hp).trans_lt hnat
    have hpow := hX ⟨p, hp_lt⟩
    calc
      ∑ j : Fin m, X j * (Q.coeff p * h j ^ p)
          = Q.coeff p * ∑ j : Fin m, X j * h j ^ p := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = Q.coeff p * a ^ p := by rw [hpow]

/-- **Characterization of moment solutions.** When `h : Fin m → F` is injective, a vector
`X : Fin m → F` solves `∀ p : Fin m, ∑ j, X j * h j ^ p = a ^ p` if and only if
`X = cramerWeight h a`. -/
theorem forall_sum_mul_pow_eq_iff_eq_cramerWeight {F : Type*} [Field F] {m : ℕ}
    {h : Fin m → F} (hh : Function.Injective h) (a : F) (X : Fin m → F) :
    (∀ p : Fin m, ∑ j : Fin m, X j * h j ^ (p : ℕ) = a ^ (p : ℕ)) ↔ X = cramerWeight h a := by
  refine ⟨fun hX ↦ ?_, fun hEq ↦ hEq ▸ sum_cramerWeight_mul_pow_eq hh a⟩
  have hdiff : ∀ p : Fin m, ∑ j : Fin m, (X j - cramerWeight h a j) * h j ^ (p : ℕ) = 0 := by
    intro p
    simp only [sub_mul, Finset.sum_sub_distrib, hX p, sum_cramerWeight_mul_pow_eq hh a p, sub_self]
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hh hdiff
  ext j
  exact sub_eq_zero.mp (congrFun hzero j)

/-- **Unique solvability of the Vandermonde moment system.** When `h : Fin m → F` is injective,
there exists a unique vector `X : Fin m → F` satisfying `∑ j, X j * h j ^ p = a ^ p` for every
`p : Fin m`. -/
theorem existsUnique_sum_mul_pow_eq {F : Type*} [Field F] {m : ℕ} {h : Fin m → F}
    (hh : Function.Injective h) (a : F) :
    ∃! X : Fin m → F, ∀ p : Fin m, ∑ j : Fin m, X j * h j ^ (p : ℕ) = a ^ (p : ℕ) :=
  ⟨cramerWeight h a, sum_cramerWeight_mul_pow_eq hh a,
    fun X hX ↦ (forall_sum_mul_pow_eq_iff_eq_cramerWeight hh a X).mp hX⟩

/-- **Sharp off-node injectivity converse for the moment system.** For any target `a : F` outside
the range of `h : Fin m → F`, the moment system `∀ p : Fin m, ∑ j, X j * h j ^ p = a ^ p` is
solvable if and only if `h` is injective. -/
theorem exists_sum_mul_pow_eq_iff_injective {F : Type*} [Field F] {m : ℕ} {h : Fin m → F}
    {a : F} (ha : a ∉ Set.range h) :
    (∃ X : Fin m → F, ∀ p : Fin m, ∑ j : Fin m, X j * h j ^ (p : ℕ) = a ^ (p : ℕ)) ↔
      Function.Injective h := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hh ↦ ⟨cramerWeight h a, sum_cramerWeight_mul_pow_eq hh a⟩⟩
  classical
  by_contra hnot_inj
  have hnot_injOn : ¬ Set.InjOn h (Finset.univ : Finset (Fin m)) := by
    rwa [Finset.coe_univ, Set.injOn_univ]
  let S : Finset F := Finset.univ.image h
  have hcard_lt : #S < m := by
    have hlt : #S < #(Finset.univ : Finset (Fin m)) :=
      Finset.card_image_le.lt_of_ne fun heq ↦
        hnot_injOn (Finset.injOn_of_card_image_eq heq)
    simpa using hlt
  let Q : Polynomial F := Lagrange.nodal S id
  have hQ_deg : Q.degree < m := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast hcard_lt
  have hQa_zero : Q.eval a = 0 := by
    rw [← sum_mul_eval_eq_of_forall_sum_mul_pow_eq hX hQ_deg]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmem : h j ∈ S := Finset.mem_image_of_mem h (Finset.mem_univ j)
    have hj0 : Q.eval (h j) = 0 := Lagrange.eval_nodal_at_node (v := id) hmem
    rw [hj0, mul_zero]
  have hQa_ne : Q.eval a ≠ 0 := by
    refine Lagrange.eval_nodal_not_at_node fun s hs h_eq ↦ ?_
    rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
    exact ha ⟨j, h_eq.symm⟩
  exact hQa_ne hQa_zero

end MomentSystem

end Lagrange

/-! ### 4. Hermite Circle Error Formula and Walsh's Quantitative Disk Bound -/

namespace Complex

open Bornology Filter MeasureTheory Metric Polynomial Set Topology

/-- Compatibility of `Lagrange.cramerWeight` with the canonical embedding `ℝ → ℂ`. -/
theorem ofReal_cramerWeight {m : ℕ} (h : Fin m → ℝ) (a : ℝ) (j : Fin m) :
    ((Lagrange.cramerWeight h a j : ℝ) : ℂ) =
      Lagrange.cramerWeight (fun k ↦ (h k : ℂ)) (a : ℂ) j :=
  Lagrange.map_cramerWeight Complex.ofRealHom h a j

section CircleFormulaAndWalshBound

/-- **Hermite circle integral formula for `Lagrange.interpolate`.** If `f` is holomorphic on an
open neighborhood `U` of `closedBall c R` (`0 < R`), `ζ : Fin (n + 1) → ℂ` is injective inside
`ball c R`, and `z ∈ ball c R`, then `f z - (Lagrange.interpolate Finset.univ ζ (f ∘ ζ)).eval z`
equals the `(2πi)⁻¹`-normalized circle integral of
`((nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w) * (f w / (w - z))` over `C(c, R)`. -/
theorem sub_eval_interpolate_eq_circleIntegral {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ U) {n : ℕ} {ζ : Fin (n + 1) → ℂ}
    (hζ_inj : Function.Injective ζ) (hζ_ball : ∀ k, ζ k ∈ ball c R)
    {z : ℂ} (hz_ball : z ∈ ball c R) :
    f z - (Lagrange.interpolate Finset.univ ζ (f ∘ ζ)).eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(c, R),
          ((nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w) * (f w / (w - z)) := by
  let p : ℂ[X] := Lagrange.interpolate Finset.univ ζ (f ∘ ζ)
  have hp_deg : p.natDegree ≤ n := by
    have hle := Lagrange.degree_interpolate_le (s := Finset.univ) (f ∘ ζ) hζ_inj.injOn
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hle
    exact natDegree_le_of_degree_le hle
  have hg_diff : DifferentiableOn ℂ (fun w ↦ f w * (1 : ℂ[X]).eval w - p.eval w) U :=
    (hf.mul (1 : ℂ[X]).differentiable.differentiableOn).sub p.differentiable.differentiableOn
  have hg_zero : ∀ k : Fin (n + 1), f (ζ k) * (1 : ℂ[X]).eval (ζ k) - p.eval (ζ k) = 0 := by
    intro k
    rw [eval_one, mul_one, Lagrange.eval_interpolate_at_node (s := Finset.univ) (f ∘ ζ)
      hζ_inj.injOn (Finset.mem_univ k), Function.comp_apply, sub_self]
  have hfactor := exists_differentiableOn_eq_mul_nodalPolyComplex_of_eval_eq hU hg_diff hζ_inj
    (fun k ↦ hsub (ball_subset_closedBall (hζ_ball k))) hg_zero
  have hcirc := sub_rational_eq_circleIntegral_hermiteWeight hU hR hsub hζ_ball
    (p := p) (q := 1) (q₂ := 1) (by simpa using hp_deg) hfactor hz_ball
    (by simp) (by simp)
  simpa only [eval_one, div_one, hermiteWeight_one_right] using hcirc

/-- **Hermite circle integral formula for Cramer extrapolation.** Under the hypotheses of
`sub_eval_interpolate_eq_circleIntegral`, the Cramer extrapolation error
`f z - ∑ j, Lagrange.cramerWeight ζ z j * f (ζ j)` equals the circular Hermite integral over
`C(c, R)`. -/
theorem sub_sum_cramerWeight_eq_circleIntegral {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ U) {n : ℕ} {ζ : Fin (n + 1) → ℂ}
    (hζ_inj : Function.Injective ζ) (hζ_ball : ∀ k, ζ k ∈ ball c R)
    {z : ℂ} (hz_ball : z ∈ ball c R) :
    f z - ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ z j * f (ζ j) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(c, R),
          ((nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w) * (f w / (w - z)) := by
  rw [Lagrange.sum_cramerWeight_mul_eq_eval_interpolate]
  exact sub_eval_interpolate_eq_circleIntegral hU hf hR hsub hζ_inj hζ_ball hz_ball

/-- **Walsh's quantitative disk error bound.** If `f` is holomorphic on an open neighborhood `U` of
`closedBall c R`, the distinct nodes `ζ : Fin (n + 1) → ℂ` satisfy `‖ζ k - c‖ ≤ r` (`r < R`), the
target `z` satisfies `‖z - c‖ ≤ ρ` (`ρ < R`), and `‖f w‖ ≤ M` (`0 ≤ M`) on `sphere c R`, then
`‖f z - ∑ j, Lagrange.cramerWeight ζ z j * f (ζ j)‖` is bounded above by
`(R / (R - ρ)) * M * ((ρ + r) / (R - r)) ^ (n + 1)`. -/
theorem norm_sub_sum_cramerWeight_le_of_sphere_le {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} {r ρ R M : ℝ}
    (hr : r < R) (hρ : ρ < R) (hM0 : 0 ≤ M) (hsub : closedBall c R ⊆ U)
    {n : ℕ} {ζ : Fin (n + 1) → ℂ} (hζ_inj : Function.Injective ζ)
    (hζ : ∀ k, ‖ζ k - c‖ ≤ r) {z : ℂ} (hz : ‖z - c‖ ≤ ρ)
    (hf_le : ∀ w ∈ sphere c R, ‖f w‖ ≤ M) :
    ‖f z - ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ z j * f (ζ j)‖ ≤
      (R / (R - ρ)) * M * ((ρ + r) / (R - r)) ^ (n + 1) := by
  have hr0 : 0 ≤ r := (norm_nonneg (ζ 0 - c)).trans (hζ 0)
  have hρ0 : 0 ≤ ρ := (norm_nonneg (z - c)).trans hz
  have hR : 0 < R := hr0.trans_lt hr
  have hζ_ball : ∀ k, ζ k ∈ ball c R := fun k ↦
    mem_ball_iff_norm.mpr ((hζ k).trans_lt hr)
  have hz_ball : z ∈ ball c R := mem_ball_iff_norm.mpr (hz.trans_lt hρ)
  rw [sub_sum_cramerWeight_eq_circleIntegral hU hf hR hsub hζ_inj hζ_ball hz_ball, ← smul_eq_mul]
  have hRr_pos : 0 < R - r := sub_pos.mpr hr
  have hRρ_pos : 0 < R - ρ := sub_pos.mpr hρ
  have hρr_nonneg : 0 ≤ ρ + r := add_nonneg hρ0 hr0
  have hint_le : ∀ w ∈ sphere c R,
      ‖((nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w) * (f w / (w - z))‖ ≤
        ((ρ + r) / (R - r)) ^ (n + 1) * (M / (R - ρ)) := by
    intro w hw
    have hwR : ‖w - c‖ = R := mem_sphere_iff_norm.mp hw
    have hnodal_le :
        ‖(nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w‖ ≤
          ((ρ + r) / (R - r)) ^ (n + 1) := by
      rw [nodalPolyComplex_eval, nodalPolyComplex_eval, ← Finset.prod_div_distrib, norm_prod]
      calc
        ∏ k : Fin (n + 1), ‖(z - ζ k) / (w - ζ k)‖
            ≤ ∏ _k : Fin (n + 1), ((ρ + r) / (R - r)) := by
              gcongr with k _
              rw [norm_div]
              have hnum : ‖z - ζ k‖ ≤ ρ + r := by
                calc
                  ‖z - ζ k‖ = ‖(z - c) - (ζ k - c)‖ := by ring_nf
                  _ ≤ ‖z - c‖ + ‖ζ k - c‖ := norm_sub_le _ _
                  _ ≤ ρ + r := add_le_add hz (hζ k)
              have hden : R - r ≤ ‖w - ζ k‖ := by
                have htri : R ≤ ‖w - ζ k‖ + r := by
                  calc
                    R = ‖(w - ζ k) + (ζ k - c)‖ := by rw [← hwR]; ring_nf
                    _ ≤ ‖w - ζ k‖ + ‖ζ k - c‖ := norm_add_le _ _
                    _ ≤ ‖w - ζ k‖ + r := add_le_add_right (hζ k) _
                linarith
              exact div_le_div₀ hρr_nonneg hnum hRr_pos hden
        _ = ((ρ + r) / (R - r)) ^ (n + 1) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfw_le : ‖f w / (w - z)‖ ≤ M / (R - ρ) := by
      rw [norm_div]
      have hden : R - ρ ≤ ‖w - z‖ := by
        have htri : R ≤ ‖w - z‖ + ρ := by
          calc
            R = ‖(w - z) + (z - c)‖ := by rw [← hwR]; ring_nf
            _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
            _ ≤ ‖w - z‖ + ρ := add_le_add_right hz _
        linarith
      exact div_le_div₀ hM0 (hf_le w hw) hRρ_pos hden
    rw [norm_mul]
    exact mul_le_mul hnodal_le hfw_le (norm_nonneg _)
      (pow_nonneg (div_nonneg hρr_nonneg hRr_pos.le) _)
  have hmain :=
    circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hint_le
  calc
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ w in C(c, R),
          ((nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w) * (f w / (w - z))‖
        ≤ R * (((ρ + r) / (R - r)) ^ (n + 1) * (M / (R - ρ))) := hmain
    _ = (R / (R - ρ)) * M * ((ρ + r) / (R - r)) ^ (n + 1) := by ring

end CircleFormulaAndWalshBound

/-! ### 5. Walsh's Entire Convergence Theorem and Parametric Scaled Families -/

section EntireConvergence

private lemma walsh_radius_spec {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hB0 : 0 ≤ B) :
    B < 2 * ρ + 3 * B + 1 ∧
      ρ < 2 * ρ + 3 * B + 1 ∧
      0 ≤ (ρ + B) / ((2 * ρ + 3 * B + 1) - B) ∧
      (ρ + B) / ((2 * ρ + 3 * B + 1) - B) ≤ 1 / 2 := by
  have hBR : B < 2 * ρ + 3 * B + 1 := by linarith
  refine ⟨hBR, by linarith, div_nonneg (add_nonneg hρ0 hB0) (sub_pos.mpr hBR).le, ?_⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hBR) (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma tendsto_const_mul_half_pow_succ (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).const_mul C

/-- **Walsh's theorem for entire functions.** If `f : ℂ → ℂ` is entire and
`ζ : ∀ n : ℕ, Fin (n + 1) → ℂ` is a uniformly bounded sequence of injective node tuples
(`∀ n k, ‖ζ n k‖ ≤ B`), then the Lagrange extrapolants
`fun z ↦ ∑ j, Lagrange.cramerWeight (ζ n) z j * f (ζ n j)` converge uniformly to `f` on every
compact subset `K ⊆ ℂ`. -/
theorem tendstoUniformlyOn_sum_cramerWeight_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ζ : ∀ n : ℕ, Fin (n + 1) → ℂ} (hζ_inj : ∀ n, Function.Injective (ζ n))
    {B : ℝ} (hζ_bdd : ∀ n k, ‖ζ n k‖ ≤ B) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ ∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) z j * f (ζ n j))
      f Filter.atTop K := by
  obtain ⟨ρ₀, hρ₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let ρ : ℝ := max ρ₀ 0
  have hK_le : ∀ z ∈ K, ‖z - 0‖ ≤ ρ := fun z hz ↦ by
    simpa only [sub_zero] using (hρ₀ z hz).trans (le_max_left ρ₀ 0)
  have hB0 : 0 ≤ B := (norm_nonneg (ζ 0 0)).trans (hζ_bdd 0 0)
  let R : ℝ := 2 * ρ + 3 * B + 1
  obtain ⟨hBR, hρR, hratio_nonneg, hratio_le⟩ := walsh_radius_spec (le_max_right ρ₀ 0) hB0
  obtain ⟨M₀, hM₀⟩ :=
    isBounded_iff_forall_norm_le.mp ((isCompact_sphere (0 : ℂ) R).image hf.continuous).isBounded
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hf_sphere : ∀ w ∈ sphere (0 : ℂ) R, ‖f w‖ ≤ M := fun w hw ↦
    (hM₀ (f w) ⟨w, hw, rfl⟩).trans (le_max_left M₀ 0)
  let C : ℝ := (R / (R - ρ)) * M
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (div_nonneg (hB0.trans hBR.le) (sub_pos.mpr hρR).le) hM0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp (tendsto_const_mul_half_pow_succ C)).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  have herr := norm_sub_sum_cramerWeight_le_of_sphere_le isOpen_univ hf.differentiableOn
    hBR hρR hM0 (subset_univ _) (hζ_inj n)
    (fun k ↦ by simpa only [sub_zero] using hζ_bdd n k) (hK_le z hz) hf_sphere
  have hstep : (R / (R - ρ)) * M * ((ρ + B) / (R - B)) ^ (n + 1) ≤ C * (1 / 2 : ℝ) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nonneg hratio_le (n + 1)) hC_nonneg
  exact (herr.trans hstep).trans_lt hn

/-- **Parametric scaled entire convergence (complex nodes and compacta).** If `G : ℂ → ℂ` is entire
and `ζ : ∀ n : ℕ, Fin (n + 1) → ℂ` is a uniformly bounded sequence of injective node tuples, then
for any `a : ℂ` and compact set `K ⊆ ℂ`,
`∑ j, Lagrange.cramerWeight (ζ n) a j * G (ζ n j * z)` converges uniformly on `K` to `G (a * z)`. -/
theorem tendstoUniformlyOn_sum_cramerWeight_mul_entire_complex {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {ζ : ∀ n : ℕ, Fin (n + 1) → ℂ}
    (hζ_inj : ∀ n, Function.Injective (ζ n)) {B : ℝ} (hζ_bdd : ∀ n k, ‖ζ n k‖ ≤ B)
    (a : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ ∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) a j * G (ζ n j * z))
      (fun z ↦ G (a * z)) Filter.atTop K := by
  obtain ⟨ρ₀, hρ₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let ρK : ℝ := max ρ₀ 0
  have hK_le : ∀ z ∈ K, ‖z‖ ≤ ρK := fun z hz ↦ (hρ₀ z hz).trans (le_max_left ρ₀ 0)
  have hB0 : 0 ≤ B := (norm_nonneg (ζ 0 0)).trans (hζ_bdd 0 0)
  let ρ : ℝ := ‖a‖
  let R : ℝ := 2 * ρ + 3 * B + 1
  obtain ⟨hBR, hρR, hratio_nonneg, hratio_le⟩ := walsh_radius_spec (norm_nonneg a) hB0
  have hR0 : 0 ≤ R := hB0.trans hBR.le
  obtain ⟨M₀, hM₀⟩ :=
    isBounded_iff_forall_norm_le.mp
      ((isCompact_closedBall (0 : ℂ) (R * ρK)).image hG.continuous).isBounded
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hG_ball : ∀ u ∈ closedBall (0 : ℂ) (R * ρK), ‖G u‖ ≤ M := fun u hu ↦
    (hM₀ (G u) ⟨u, hu, rfl⟩).trans (le_max_left M₀ 0)
  let C : ℝ := (R / (R - ρ)) * M
  have hC_nonneg : 0 ≤ C := mul_nonneg (div_nonneg hR0 (sub_pos.mpr hρR).le) hM0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp (tendsto_const_mul_half_pow_succ C)).2 ε hε] with n hn z hz
  rw [dist_eq_norm]
  have hfz_diff : DifferentiableOn ℂ (fun w : ℂ ↦ G (w * z)) univ :=
    (hG.comp (differentiable_id.mul_const z)).differentiableOn
  have hfz_sphere : ∀ w ∈ sphere (0 : ℂ) R, ‖G (w * z)‖ ≤ M := by
    intro w hw
    apply hG_ball
    rw [mem_closedBall, dist_zero_right, norm_mul]
    have hwR : ‖w‖ = R := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hw
    rw [hwR]
    exact mul_le_mul_of_nonneg_left (hK_le z hz) hR0
  have ha_le : ‖a - (0 : ℂ)‖ ≤ ρ := by simp [ρ]
  have herr := norm_sub_sum_cramerWeight_le_of_sphere_le isOpen_univ hfz_diff
    hBR hρR hM0 (subset_univ _) (hζ_inj n)
    (fun k ↦ by simpa only [sub_zero] using hζ_bdd n k) ha_le hfz_sphere
  have hstep : (R / (R - ρ)) * M * ((ρ + B) / (R - B)) ^ (n + 1) ≤ C * (1 / 2 : ℝ) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_nonneg hratio_le (n + 1)) hC_nonneg
  exact (herr.trans hstep).trans_lt hn

/-- **Parametric scaled entire convergence (real nodes and compacta).** If `G : ℂ → ℂ` is entire
and `h : ∀ n : ℕ, Fin (n + 1) → ℝ` is a uniformly bounded sequence of injective real node tuples,
then for any `a : ℝ` and compact set `K ⊆ ℝ`,
`∑ j, ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ) * G ((h n j : ℂ) * (x : ℂ))` converges uniformly
on `K` to `G ((a : ℂ) * (x : ℂ))`. -/
theorem tendstoUniformlyOn_sum_cramerWeight_mul_entire_real {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ n, Function.Injective (h n)) {B : ℝ} (hh_bdd : ∀ n k, |h n k| ≤ B)
    (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦
        ∑ j : Fin (n + 1),
          ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ) * G ((h n j : ℂ) * (x : ℂ)))
      (fun x : ℝ ↦ G ((a : ℂ) * (x : ℂ))) Filter.atTop K := by
  let ζ : ∀ n : ℕ, Fin (n + 1) → ℂ := fun n k ↦ (h n k : ℂ)
  have hζ_inj : ∀ n, Function.Injective (ζ n) :=
    fun n ↦ Complex.ofReal_injective.comp (hh_inj n)
  have hζ_bdd : ∀ n k, ‖ζ n k‖ ≤ B := fun n k ↦ by
    simpa only [ζ, Complex.norm_real, Real.norm_eq_abs] using hh_bdd n k
  have hK_C : IsCompact ((fun x : ℝ ↦ (x : ℂ)) '' K) :=
    hK.image Complex.continuous_ofReal
  have hcomp := ((tendstoUniformlyOn_sum_cramerWeight_mul_entire_complex hG hζ_inj hζ_bdd
    (a : ℂ) hK_C).comp (fun x : ℝ ↦ (x : ℂ))).mono
    (subset_preimage_image (fun x : ℝ ↦ (x : ℂ)) K)
  simpa only [Function.comp_def, ← ofReal_cramerWeight, ζ] using hcomp

/-- **Pointwise real-node scaled entire convergence.** Under the hypotheses of
`tendstoUniformlyOn_sum_cramerWeight_mul_entire_real`, the scaled Cramer sum converges to
`G ((a : ℂ) * (x : ℂ))` at every real point `x : ℝ`. -/
theorem tendsto_sum_cramerWeight_mul_entire_real {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ n, Function.Injective (h n)) {B : ℝ} (hh_bdd : ∀ n k, |h n k| ≤ B)
    (a x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∑ j : Fin (n + 1),
          ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ) * G ((h n j : ℂ) * (x : ℂ)))
      Filter.atTop (nhds (G ((a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_sum_cramerWeight_mul_entire_real hG hh_inj hh_bdd a
    isCompact_singleton).tendsto_at (mem_singleton x)

end EntireConvergence

/-! ### 6. Concrete Extrapolation Witness and Sharpness of Entireness -/

section WitnessAndSharpness

open scoped Finset

/-- **Quadratic ($n = 2$) exterior extrapolation witness.** On the distinct node tuple
`ζ = ![0, 1, -1]` at the exterior target `a = 2`, the Cramer weights are `![-3, 3, 1]`, the
transposed Vandermonde determinant is `2`, and for `f z = (z - 3)⁻¹` on `ball 0 3` (which contains
`closedBall 0 (5 / 2)`), the quadratic extrapolation error at `a = 2` is `-1 / 4 ≠ 0` and equals
the Hermite circle integral over `C(0, 5 / 2)`. -/
theorem cramerWeight_extrapolation_witness :
    let ζ : Fin 3 → ℂ := ![0, 1, -1]
    let a : ℂ := 2
    let f : ℂ → ℂ := fun z ↦ (z - 3)⁻¹
    Lagrange.cramerWeight ζ a = ![-3, 3, 1] ∧
      (Lagrange.vandermondeTranspose ζ).det = 2 ∧
      (∀ p : Fin 3, ∑ j : Fin 3, Lagrange.cramerWeight ζ a j * ζ j ^ (p : ℕ) = a ^ (p : ℕ)) ∧
      f a - ∑ j : Fin 3, Lagrange.cramerWeight ζ a j * f (ζ j) = -1 / 4 ∧
      (-1 / 4 : ℂ) ≠ 0 ∧
      f a - ∑ j : Fin 3, Lagrange.cramerWeight ζ a j * f (ζ j) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, (5 / 2 : ℝ)),
            ((nodalPolyComplex ζ).eval a / (nodalPolyComplex ζ).eval w) * (f w / (w - a)) := by
  intro ζ a f
  have hζ_inj : Function.Injective ζ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ζ] at hij ⊢ <;> norm_num at hij
  have hcramer : Lagrange.cramerWeight ζ a = ![-3, 3, 1] := by
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    ext j
    fin_cases j <;> simp [Lagrange.cramerWeight_apply, he0, he1, he2, ζ, a] <;> norm_num
  have hdet : (Lagrange.vandermondeTranspose ζ).det = 2 := by
    rw [Lagrange.det_vandermondeTranspose, Fin.prod_univ_three]
    have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext k; fin_cases k <;> decide
    have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext k; fin_cases k <;> decide
    have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext k; fin_cases k <;> decide
    rw [h0, h1, h2]
    simp [ζ]
    norm_num
  have hsub : closedBall (0 : ℂ) (5 / 2) ⊆ ball (0 : ℂ) 3 :=
    closedBall_subset_ball (by norm_num)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 3) := by
    intro w hw
    have hne : w - 3 ≠ 0 := by
      refine sub_ne_zero.mpr fun h ↦ ?_
      have hnorm : ‖w‖ < 3 := by simpa using hw
      rw [h] at hnorm
      norm_num at hnorm
    exact ((differentiableAt_id.sub_const (3 : ℂ)).inv hne).differentiableWithinAt
  have hζ_ball : ∀ k : Fin 3, ζ k ∈ ball (0 : ℂ) (5 / 2) := by
    intro k
    fin_cases k <;> simp [ζ] <;> norm_num
  have ha_ball : a ∈ ball (0 : ℂ) (5 / 2) := by
    simp only [mem_ball, dist_zero_right, a]
    norm_num
  have herr : f a - ∑ j : Fin 3, Lagrange.cramerWeight ζ a j * f (ζ j) = -1 / 4 := by
    rw [hcramer, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f, ζ, a]
    norm_num
  refine ⟨hcramer, hdet, Lagrange.sum_cramerWeight_mul_pow_eq hζ_inj a, herr, by norm_num, ?_⟩
  exact sub_sum_cramerWeight_eq_circleIntegral isOpen_ball hf_diff (by norm_num : (0 : ℝ) < 5 / 2)
    hsub hζ_inj hζ_ball ha_ball

/-- **Exact nodal-ratio error identity for simple poles.** For pairwise distinct nodes
`ζ : Fin (n + 1) → ℂ` avoiding a pole `w₀ : ℂ` and `f z = (z - w₀)⁻¹`, every point `z ≠ w₀`
satisfies `(z - w₀) * (f z - ∑ j, Lagrange.cramerWeight ζ z j * f (ζ j))` equal to
`(nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w₀`. -/
theorem mul_sub_sum_cramerWeight_inv_sub_eq_div_nodalPolyComplex {n : ℕ}
    {ζ : Fin (n + 1) → ℂ} (hζ_inj : Function.Injective ζ) {w₀ : ℂ} (hw₀ : ∀ k, ζ k ≠ w₀)
    {z : ℂ} (hz : z ≠ w₀) :
    (z - w₀) * ((z - w₀)⁻¹ -
        ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ z j * (ζ j - w₀)⁻¹) =
      (nodalPolyComplex ζ).eval z / (nodalPolyComplex ζ).eval w₀ := by
  let f : ℂ → ℂ := fun u ↦ (u - w₀)⁻¹
  let L : ℂ[X] := Lagrange.interpolate Finset.univ ζ (f ∘ ζ)
  let P₁ : ℂ[X] := C ((nodalPolyComplex ζ).eval w₀) * (1 - (X - C w₀) * L)
  let P₂ : ℂ[X] := nodalPolyComplex ζ
  let v : Fin (n + 2) → ℂ := Fin.snoc ζ w₀
  have hv_inj : Function.Injective v := by
    intro i j
    refine i.lastCases ?_ (fun i' ↦ ?_)
    · refine j.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_)
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact False.elim (hw₀ j' hij.symm)
    · refine j.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_)
      · simp only [v, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hw₀ i' hij)
      · simp only [v, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hζ_inj hij)
  have hL_deg : L.natDegree ≤ n := by
    have hle := Lagrange.degree_interpolate_le (s := Finset.univ) (f ∘ ζ) hζ_inj.injOn
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hle
    exact natDegree_le_of_degree_le hle
  have hP₁_nat : P₁.natDegree ≤ n + 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C]
    omega
  have hP₁_deg : P₁.degree < #(Finset.univ : Finset (Fin (n + 2))) := by
    refine degree_le_natDegree.trans_lt ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    omega
  have hP₂_deg : P₂.degree < #(Finset.univ : Finset (Fin (n + 2))) := by
    refine degree_le_natDegree.trans_lt ?_
    simp only [P₂, natDegree_nodalPolyComplex, Finset.card_univ, Fintype.card_fin, Nat.cast_lt]
    omega
  have hP_eval : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))), P₁.eval (v i) = P₂.eval (v i) := by
    intro i _
    refine i.lastCases ?_ (fun k ↦ ?_)
    · simp only [v, Fin.snoc_last, P₁, P₂, eval_mul, eval_C, eval_sub, eval_one, eval_X,
        sub_self, zero_mul, sub_zero, mul_one]
    · simp only [v, Fin.snoc_castSucc]
      have hLk : L.eval (ζ k) = (ζ k - w₀)⁻¹ := by
        simpa only [L, f, Function.comp_apply] using
          Lagrange.eval_interpolate_at_node (s := Finset.univ) (f ∘ ζ) hζ_inj.injOn
            (Finset.mem_univ k)
      have hne_k : ζ k - w₀ ≠ 0 := sub_ne_zero.mpr (hw₀ k)
      have hP₂_zero : P₂.eval (ζ k) = 0 :=
        (nodalPolyComplex_eval_eq_zero_iff ζ (ζ k)).mpr ⟨k, rfl⟩
      simp only [P₁, eval_mul, eval_C, eval_sub, eval_one, eval_X, hLk,
        mul_inv_cancel₀ hne_k, sub_self, mul_zero, hP₂_zero]
  have hP_eq : P₁ = P₂ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hv_inj.injOn hP₁_deg hP₂_deg hP_eval
  have heval_z := congrArg (eval z) hP_eq
  simp only [P₁, P₂, eval_mul, eval_C, eval_sub, eval_one, eval_X] at heval_z
  have hω_ne : (nodalPolyComplex ζ).eval w₀ ≠ 0 :=
    nodalPolyComplex_eval_ne_zero fun k ↦ (hw₀ k).symm
  have hz_ne : z - w₀ ≠ 0 := sub_ne_zero.mpr hz
  have hsum : ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ z j * (ζ j - w₀)⁻¹ = L.eval z :=
    Lagrange.sum_cramerWeight_mul_eq_eval_interpolate ζ z f
  rw [hsum]
  have hlin : (z - w₀) * ((z - w₀)⁻¹ - L.eval z) = 1 - (z - w₀) * L.eval z := by
    rw [mul_sub, mul_inv_cancel₀ hz_ne]
  rw [hlin, eq_div_iff hω_ne, mul_comm, heval_z]

private lemma halfGridNode_eq (n : ℕ) (k : Fin (n + 1)) :
    (((k : ℝ) / (2 * (n + 1 : ℝ)) : ℂ)) =
      Complex.ofReal (((k : ℕ) : ℝ) / (2 * (n + 1 : ℝ))) := by
  push_cast
  rfl

private lemma halfGridNode_injective (n : ℕ) :
    Function.Injective (fun k : Fin (n + 1) ↦ (((k : ℝ) / (2 * (n + 1 : ℝ)) : ℂ))) := by
  intro i j hij
  dsimp only at hij
  have hden_pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
  rw [halfGridNode_eq n i, halfGridNode_eq n j] at hij
  exact Fin.ext
    (Nat.cast_injective ((div_left_inj₀ hden_pos.ne').mp (Complex.ofReal_injective hij)))

/-- **Quantitative geometric blow-up for `f z = (z - 3 / 2)⁻¹` at `z = 3`.** For the nodes
`ζ k = k / (2 * (n + 1))` inside `closedBall 0 1`, the extrapolation error at `z = 3` satisfies
`(3 - 3 / 2) * (f 3 - ∑ j, Lagrange.cramerWeight ζ 3 j * f (ζ j))` equal to
`(nodalPolyComplex ζ).eval 3 / (nodalPolyComplex ζ).eval (3 / 2)` and
`‖f 3 - ∑ j, Lagrange.cramerWeight ζ 3 j * f (ζ j)‖ ≥ (2 / 3) * (5 / 3) ^ (n + 1)`. -/
theorem norm_sub_sum_cramerWeight_inv_sub_three_halves_ge (n : ℕ) :
    let f : ℂ → ℂ := fun z ↦ (z - 3 / 2)⁻¹
    let ζ : Fin (n + 1) → ℂ := fun k ↦ ((k : ℝ) / (2 * (n + 1 : ℝ)) : ℂ)
    (3 - 3 / 2 : ℂ) *
        (f 3 - ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ 3 j * f (ζ j)) =
      (nodalPolyComplex ζ).eval 3 / (nodalPolyComplex ζ).eval (3 / 2) ∧
      (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ (n + 1) ≤
        ‖f 3 - ∑ j : Fin (n + 1), Lagrange.cramerWeight ζ 3 j * f (ζ j)‖ := by
  intro f ζ
  have hden_pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
  have htk_le : ∀ k : Fin (n + 1), ((k : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1 / 2 := by
    intro k
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have hk : ((k : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast k.isLt.le
    linarith
  have hw₀ : ∀ k : Fin (n + 1), ζ k ≠ (3 / 2 : ℂ) := by
    intro k hk
    dsimp only [ζ] at hk
    have h32 : Complex.ofReal (3 / 2 : ℝ) = (3 / 2 : ℂ) := by norm_num
    rw [halfGridNode_eq n k, ← h32] at hk
    linarith [Complex.ofReal_injective hk, htk_le k]
  have hid := mul_sub_sum_cramerWeight_inv_sub_eq_div_nodalPolyComplex
    (halfGridNode_injective n) hw₀ (by norm_num : (3 : ℂ) ≠ 3 / 2)
  refine ⟨hid, ?_⟩
  have hnorm_id := congrArg norm hid
  have hnorm_32 : ‖(3 - 3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 - 3 / 2 : ℂ) = Complex.ofReal (3 / 2 : ℝ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [norm_mul, hnorm_32] at hnorm_id
  have hprod_ge :
      (5 / 3 : ℝ) ^ (n + 1) ≤
        ‖(nodalPolyComplex ζ).eval 3 / (nodalPolyComplex ζ).eval (3 / 2)‖ := by
    rw [nodalPolyComplex_eval, nodalPolyComplex_eval, ← Finset.prod_div_distrib, norm_prod]
    calc
      (5 / 3 : ℝ) ^ (n + 1)
          = ∏ _k : Fin (n + 1), (5 / 3 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k : Fin (n + 1), ‖(3 - ζ k) / (3 / 2 - ζ k)‖ := by
        gcongr with k _
        let tk : ℝ := ((k : ℕ) : ℝ) / (2 * (n + 1 : ℝ))
        have htk0 : 0 ≤ tk := div_nonneg (Nat.cast_nonneg _) hden_pos.le
        have htk_half : tk ≤ 1 / 2 := htk_le k
        have hcast : (3 - ζ k) / (3 / 2 - ζ k) = Complex.ofReal ((3 - tk) / (3 / 2 - tk)) := by
          dsimp [ζ, tk]
          push_cast
          rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (by linarith) (by linarith))]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < 3 / 2 - tk)]
        linarith
  linarith

/-- **Sharpness of entireness in Walsh's theorem.** The function `f z = (z - 3 / 2)⁻¹` is
holomorphic on `ball 0 (3 / 2)` (an open neighborhood of `closedBall 0 1`), and the node array
`ζ n k = k / (2 * (n + 1))` is levelwise injective and contained in `closedBall 0 1`
(`‖ζ n k‖ ≤ 1`), yet at `z = 3` the Lagrange extrapolation error grows at least as
`(2 / 3) * (5 / 3) ^ (n + 1)` and fails to converge to `f 3`. -/
theorem not_tendsto_sum_cramerWeight_inv_sub_three_halves :
    let f : ℂ → ℂ := fun z ↦ (z - 3 / 2)⁻¹
    let ζ : ∀ n : ℕ, Fin (n + 1) → ℂ :=
      fun n k ↦ ((k : ℝ) / (2 * (n + 1 : ℝ)) : ℂ)
    closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (3 / 2) ∧
      DifferentiableOn ℂ f (ball (0 : ℂ) (3 / 2)) ∧
      (∀ n, Function.Injective (ζ n)) ∧
      (∀ n k, ‖ζ n k‖ ≤ 1) ∧
      (∀ n, (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ (n + 1) ≤
        ‖f 3 - ∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) 3 j * f (ζ n j)‖) ∧
      ¬ Tendsto
        (fun n : ℕ ↦ ∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) 3 j * f (ζ n j))
        Filter.atTop (nhds (f 3)) := by
  intro f ζ
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (3 / 2) :=
    closedBall_subset_ball (by norm_num)
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) (3 / 2)) := by
    intro w hw
    have hne : w - 3 / 2 ≠ 0 := by
      refine sub_ne_zero.mpr fun h ↦ ?_
      have hnorm : ‖w‖ < 3 / 2 := by simpa using hw
      rw [h, show (3 / 2 : ℂ) = Complex.ofReal (3 / 2 : ℝ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)] at hnorm
      linarith
    exact ((differentiableAt_id.sub_const (3 / 2 : ℂ)).inv hne).differentiableWithinAt
  have hζ_bdd : ∀ n k, ‖ζ n k‖ ≤ 1 := by
    intro n k
    dsimp only [ζ]
    have hden_pos : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hnonneg : 0 ≤ ((k : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hden_pos.le
    rw [halfGridNode_eq n k, Complex.norm_real, Real.norm_of_nonneg hnonneg, div_le_one hden_pos]
    have hk : ((k : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast k.isLt.le
    linarith
  have hge : ∀ n, (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ (n + 1) ≤
      ‖f 3 - ∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) 3 j * f (ζ n j)‖ :=
    fun n ↦ (norm_sub_sum_cramerWeight_inv_sub_three_halves_ge n).2
  refine ⟨hsub, hf_diff, halfGridNode_injective, hζ_bdd, hge, fun htend ↦ ?_⟩
  have hzero : Tendsto
      (fun n : ℕ ↦ ‖(∑ j : Fin (n + 1), Lagrange.cramerWeight (ζ n) 3 j * f (ζ n j)) - f 3‖)
      atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (1 / 3 : ℝ) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_norm, norm_sub_rev] at hlt
  have hpow_ge_one : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ (N + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 3)
  linarith [hge N]

end WitnessAndSharpness

end Complex

end

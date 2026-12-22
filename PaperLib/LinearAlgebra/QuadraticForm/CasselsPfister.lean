module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Representation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.LinearAlgebra.QuadraticForm.BaseChange

/-!
# Rational-to-Polynomial Descent and the Cassels–Pfister Representation Theorem

Given a quadratic form `Q : QuadraticForm K V` over a field `K` with `Invertible (2 : K)` on an
arbitrary (possibly degenerate and infinite-dimensional) `K`-vector space `V`, scalar extension
produces both the polynomial quadratic form `Q.baseChange K[X]` on `K[X] ⊗[K] V` and the
rational-function quadratic form `Q.baseChange (RatFunc K)` on `RatFunc K ⊗[K] V`.

This module develops polynomial-vector specialization, establishes persistence of anisotropy across
the transcendental extensions `K[X]` and `RatFunc K`, proves the algebraic reflection Euclidean
descent step for radical-free forms, deduces the *Cassels–Pfister representation theorem* at full
generality via radical splitting (`IsometryEquiv.prodRadicalLift`), specializes to *Cassels'
weighted and unweighted polynomial sum-of-squares theorems*, and formalizes *Motzkin's bivariate
counterexample* showing that univariate rational-to-polynomial descent fails in two variables.

## Main declarations

* `QuadraticForm.polyEvalVec`: the `R`-linear evaluation map `R[X] ⊗[R] M →ₗ[R] M` sending
  `f ⊗ₜ m ↦ f.eval t₀ • m`.
* `QuadraticForm.apply_polyEvalVec`, `QuadraticMap.Represents.eval_of_baseChange_polynomial`:
  compatibility `Q (polyEvalVec t₀ x) = (Q.baseChange R[X] x).eval t₀` and specialization of
  represented polynomials at any `t₀`.
* `QuadraticForm.anisotropic_baseChange_polynomial_iff`,
  `QuadraticForm.anisotropic_baseChange_ratFunc_iff`: persistence of anisotropy of `Q` under base
  change to `K[X]` and `RatFunc K` for arbitrary `K`-vector spaces `V`.
* `QuadraticForm.exists_natDegree_lt_sq_mul_of_baseChange_polynomial_eq`: the algebraic reflection
  and Euclidean-division descent step lowering `f.natDegree` in `Q.baseChange K[X] x = f ^ 2 * p`
  when `Q.radical = ⊥` and `1 ≤ f.natDegree`.
* `QuadraticForm.represents_baseChange_ratFunc_iff`: the *Cassels–Pfister representation theorem*
  identifying rational representation of `p : K[X]` by `Q.baseChange (RatFunc K)` with polynomial
  representation by `Q.baseChange K[X]` for arbitrary `(V, Q)`.
* `QuadraticForm.exists_weightedSum_sq_ratFunc_iff`,
  `QuadraticForm.exists_sum_sq_ratFunc_iff`: *Cassels' polynomial sum-of-squares theorem* in
  weighted (`∑ i, w i * r i ^ 2`) and unweighted `d`-squares (`Fin d → RatFunc K`) forms.
* `QuadraticForm.motzkinPoly`, `QuadraticForm.motzkinNum`,
  `QuadraticForm.one_add_X_sq_sq_mul_motzkinPoly`,
  `QuadraticForm.exists_sum_four_sq_fractionRing_motzkinPoly`,
  `QuadraticForm.not_exists_sum_sq_eq_motzkinPoly`: Motzkin's bivariate polynomial
  `X₀⁴ X₁² + X₀² X₁⁴ - 3 X₀² X₁² + 1`, its universal four-square rational identity with
  denominator `1 + X₀²`, and its non-representability as any finite sum of polynomial squares over
  any linearly ordered commutative ring (`[IsStrictOrderedRing R]`).
-/

noncomputable section

open scoped Polynomial TensorProduct

/-! ### Polynomial-vector evaluation and specialization -/

section PolyEvalVec

namespace QuadraticForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The `R`-linear polynomial-vector evaluation map `R[X] ⊗[R] M →ₗ[R] M` at a scalar `t₀ : R`,
sending a pure tensor `f ⊗ₜ m` to `f.eval t₀ • m`. -/
@[expose] public def polyEvalVec (t₀ : R) : R[X] ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (Polynomial.aeval t₀).toLinearMap.rTensor M

/-- Explicit composite definition of `QuadraticForm.polyEvalVec`. -/
public theorem polyEvalVec_def (t₀ : R) :
    (polyEvalVec t₀ : R[X] ⊗[R] M →ₗ[R] M) =
      (TensorProduct.lid R M).toLinearMap ∘ₗ (Polynomial.aeval t₀).toLinearMap.rTensor M :=
  rfl

/-- Evaluating `polyEvalVec t₀` on a pure tensor `f ⊗ₜ[R] m` yields `f.eval t₀ • m`. -/
@[simp, grind =]
public theorem polyEvalVec_tmul (t₀ : R) (f : R[X]) (m : M) :
    polyEvalVec t₀ (f ⊗ₜ[R] m) = f.eval t₀ • m := by
  simp [polyEvalVec]

/-- Evaluating `1 ⊗ₜ m` at any scalar `t₀` recovers `m`. -/
public theorem polyEvalVec_one_tmul (t₀ : R) (m : M) :
    polyEvalVec t₀ ((1 : R[X]) ⊗ₜ[R] m) = m := by
  simp

end QuadraticForm

end PolyEvalVec

section BaseChangeNaturality

variable {R A B M : Type*} [CommRing R] [Invertible (2 : R)]
  [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [AddCommGroup M] [Module R M]

private theorem polar_baseChange_rTensor (φ : A →ₐ[R] B) (Q : QuadraticForm R M)
    (x y : A ⊗[R] M) :
    QuadraticMap.polar (Q.baseChange B) (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor M y) =
      φ (QuadraticMap.polar (Q.baseChange A) x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ m₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ m₂ =>
      simp [QuadraticForm.polar_baseChange_tmul, Algebra.smul_def]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [map_add, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, map_add, ihy₁, ihy₂]
  | add x₁ x₂ ihx₁ ihx₂ =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, map_add, ihx₁, ihx₂]

private theorem map_baseChange_rTensor (φ : A →ₐ[R] B) (Q : QuadraticForm R M) (x : A ⊗[R] M) :
    Q.baseChange B (φ.toLinearMap.rTensor M x) = φ (Q.baseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    simp [QuadraticForm.baseChange_tmul, Algebra.smul_def]
  | add x y hx hy =>
    rw [map_add, QuadraticMap.map_add (Q.baseChange B), QuadraticMap.map_add (Q.baseChange A),
      map_add, map_add, hx, hy, polar_baseChange_rTensor]

namespace QuadraticForm

/-- Evaluating `Q` on the specialized vector `polyEvalVec t₀ x` agrees with evaluating the
polynomial `Q.baseChange R[X] x` at `t₀`. -/
@[simp, grind =]
public theorem apply_polyEvalVec (Q : QuadraticForm R M) (t₀ : R) (x : R[X] ⊗[R] M) :
    Q (polyEvalVec t₀ x) = (Q.baseChange R[X] x).eval t₀ := by
  have hlid : Q.comp (TensorProduct.lid R M).toLinearMap = Q.baseChange R := by
    apply baseChange_ext
    intro m
    simp
  have hlid_app := DFunLike.congr_fun hlid ((Polynomial.aeval t₀).toLinearMap.rTensor M x)
  simp only [QuadraticMap.comp_apply] at hlid_app
  rw [polyEvalVec, LinearMap.comp_apply, hlid_app, map_baseChange_rTensor,
    Polynomial.coe_aeval_eq_eval]

end QuadraticForm

namespace QuadraticMap

/-- If a polynomial `p : R[X]` is represented by `Q.baseChange R[X]`, then every scalar value
`p.eval t₀` is represented by `Q`. -/
public theorem Represents.eval_of_baseChange_polynomial {Q : QuadraticForm R M} {p : R[X]}
    (hp : QuadraticMap.Represents (Q.baseChange R[X]) p) (t₀ : R) :
    QuadraticMap.Represents Q (p.eval t₀) := by
  rw [QuadraticMap.represents_iff, Set.mem_range] at hp ⊢
  obtain ⟨x, hx⟩ := hp
  exact ⟨QuadraticForm.polyEvalVec t₀ x, by rw [QuadraticForm.apply_polyEvalVec, hx]⟩

end QuadraticMap

end BaseChangeNaturality

/-! ### Persistence of anisotropy over `K[X]` and `RatFunc K` -/

section PolynomialAnisotropy

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def polyToRatFuncTensor : K[X] ⊗[K] V →ₗ[K] RatFunc K ⊗[K] V :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).toLinearMap.rTensor V

private theorem polyToRatFuncTensor_smul (f : K[X]) (x : K[X] ⊗[K] V) :
    polyToRatFuncTensor (f • x) =
      algebraMap K[X] (RatFunc K) f • polyToRatFuncTensor x := by
  induction x using TensorProduct.inductionOn with
  | tmul p v =>
    simp [polyToRatFuncTensor, TensorProduct.smul_tmul', Algebra.smul_def]
  | add x₁ x₂ ih₁ ih₂ => simp [smul_add, ih₁, ih₂]

private theorem exists_ratFunc_clear_denom (w : RatFunc K ⊗[K] V) :
    ∃ (f : K[X]) (x : K[X] ⊗[K] V), f ≠ 0 ∧
      polyToRatFuncTensor x = algebraMap K[X] (RatFunc K) f • w := by
  induction w using TensorProduct.inductionOn with
  | tmul r v =>
    refine ⟨r.denom, r.num ⊗ₜ[K] v, r.denom_ne_zero, ?_⟩
    simp only [polyToRatFuncTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', TensorProduct.smul_tmul']
    congr 1
    rw [smul_eq_mul, mul_comm]
    have hdiv := RatFunc.num_div_denom r
    have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero r.denom_ne_zero
    exact (div_eq_iff hden).mp hdiv
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨f₁, x₁, hf₁, hx₁⟩ := ih₁
    obtain ⟨f₂, x₂, hf₂, hx₂⟩ := ih₂
    refine ⟨f₁ * f₂, f₂ • x₁ + f₁ • x₂, mul_ne_zero hf₁ hf₂, ?_⟩
    rw [map_add, polyToRatFuncTensor_smul, polyToRatFuncTensor_smul, hx₁, hx₂,
      smul_add, map_mul, ← mul_smul, ← mul_smul,
      mul_comm (algebraMap K[X] (RatFunc K) f₂)]

variable [Invertible (2 : K)]

private theorem baseChange_ratFunc_polyToRatFuncTensor (Q : QuadraticForm K V)
    (x : K[X] ⊗[K] V) :
    Q.baseChange (RatFunc K) (polyToRatFuncTensor x) =
      algebraMap K[X] (RatFunc K) (Q.baseChange K[X] x) :=
  map_baseChange_rTensor (IsScalarTower.toAlgHom K K[X] (RatFunc K)) Q x

namespace QuadraticForm

private theorem anisotropic_baseChange_polynomial_of_anisotropic
    {Q : QuadraticForm K V} (hQ : Q.Anisotropic) :
    (Q.baseChange K[X]).Anisotropic := by
  intro z hz
  by_contra hz0
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) (Polynomial.basisMonomials K)
  let c : ℕ →₀ V := e z
  have hc_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro hc0
    exact hz0 (e.injective (hc0.trans (map_zero e).symm)))
  let m : ℕ := c.support.max' hc_ne
  have hm_mem : m ∈ c.support := Finset.max'_mem c.support hc_ne
  have hQcm : Q (c m) ≠ 0 := fun h0 ↦ Finsupp.mem_support_iff.mp hm_mem (hQ (c m) h0)
  have hz_eq : z = ∑ n ∈ c.support, (Polynomial.X ^ n : K[X]) ⊗ₜ[K] c n := by
    have hsymm := e.symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hsymm
    simpa [c, Finsupp.sum, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      using hsymm.symm
  rw [hz_eq, QuadraticMap.map_sum] at hz
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (2 * m)) hz
  simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hcoeff
  have hdiag :
      (∑ x ∈ c.support, (Q.baseChange K[X] ((Polynomial.X ^ x : K[X]) ⊗ₜ[K] c x)).coeff (2 * m)) =
        Q (c m) := by
    rw [Finset.sum_eq_single m]
    · rw [QuadraticForm.baseChange_tmul, ← pow_add, ← two_mul, Algebra.smul_def,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro n _ hnm
      have hne : 2 * m ≠ 2 * n := by omega
      rw [QuadraticForm.baseChange_tmul, ← pow_add, ← two_mul, Algebra.smul_def,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · exact fun hm_not ↦ absurd hm_mem hm_not
  have hoff :
      (∑ ij ∈ c.support.sym2 with ¬ij.IsDiag,
        (QuadraticMap.polarSym2 (Q.baseChange K[X])
          (Sym2.map (fun n ↦ (Polynomial.X ^ n : K[X]) ⊗ₜ[K] c n) ij)).coeff (2 * m)) = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_filter, Finset.mem_sym2_iff] at hij
    rcases ij with ⟨i, j⟩
    have hij_ne : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hij.2
    have hi_le : i ≤ m := Finset.le_max' c.support i (hij.1 i (Sym2.mem_mk_left i j))
    have hj_le : j ≤ m := Finset.le_max' c.support j (hij.1 j (Sym2.mem_mk_right i j))
    have hsum_ne : 2 * m ≠ i + j := by omega
    rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticForm.polar_baseChange_tmul,
      ← pow_add, Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hsum_ne), mul_zero]
  rw [hdiag, hoff, add_zero] at hcoeff
  exact hQcm hcoeff

/-- Over a field `K` with `Invertible (2 : K)`, the polynomial base change `Q.baseChange K[X]` of a
quadratic form `Q` on an arbitrary `K`-vector space `V` is anisotropic if and only if `Q` is
anisotropic. -/
@[simp, grind =]
public theorem anisotropic_baseChange_polynomial_iff (Q : QuadraticForm K V) :
    (Q.baseChange K[X]).Anisotropic ↔ Q.Anisotropic :=
  ⟨fun h ↦ by_contra fun hQ ↦ not_anisotropic_baseChange hQ h,
    anisotropic_baseChange_polynomial_of_anisotropic⟩

/-- Over a field `K` with `Invertible (2 : K)`, the rational-function base change
`Q.baseChange (RatFunc K)` of a quadratic form `Q` on an arbitrary `K`-vector space `V` is
anisotropic if and only if `Q` is anisotropic. -/
@[simp, grind =]
public theorem anisotropic_baseChange_ratFunc_iff (Q : QuadraticForm K V) :
    (Q.baseChange (RatFunc K)).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun h ↦ by_contra fun hQ ↦ not_anisotropic_baseChange hQ h, fun hQ w hw ↦ ?_⟩
  obtain ⟨f, x, hf, hfx⟩ := exists_ratFunc_clear_denom w
  have hQx : Q.baseChange K[X] x = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [map_zero, ← baseChange_ratFunc_polyToRatFuncTensor, hfx, QuadraticMap.map_smul, hw,
      smul_zero]
  have hx0 : x = 0 := anisotropic_baseChange_polynomial_of_anisotropic hQ x hQx
  rw [hx0, map_zero] at hfx
  exact (smul_eq_zero.mp hfx.symm).resolve_left (RatFunc.algebraMap_ne_zero hf)

/-! ### Algebraic reflection Euclidean descent step -/

private theorem exists_div_mod_tensor (Q : QuadraticForm K V) {f : K[X]} (hf : 1 ≤ f.natDegree)
    (x : K[X] ⊗[K] V) :
    ∃ q z : K[X] ⊗[K] V, x = f • q + z ∧
      (Q.baseChange K[X] z = 0 ∨ (Q.baseChange K[X] z).natDegree < 2 * f.natDegree) := by
  have hf0 : f.natDegree ≠ 0 := by omega
  obtain ⟨k, a, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  refine ⟨∑ j : Fin k, (a j / f) ⊗ₜ[K] v j, ∑ j : Fin k, (a j % f) ⊗ₜ[K] v j, ?_, ?_⟩
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.add_tmul,
      EuclideanDomain.div_add_mod]
  · by_cases hz0 : Q.baseChange K[X] (∑ j : Fin k, (a j % f) ⊗ₜ[K] v j) = 0
    · exact Or.inl hz0
    · right
      have hcoeff : ∀ n : ℕ, 2 * f.natDegree ≤ n →
          (Q.baseChange K[X] (∑ j : Fin k, (a j % f) ⊗ₜ[K] v j)).coeff n = 0 := by
        intro n hn
        rw [QuadraticMap.map_sum, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          Polynomial.finsetSum_coeff]
        have h1 : ∑ j : Fin k, (Q.baseChange K[X] ((a j % f) ⊗ₜ[K] v j)).coeff n = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [QuadraticForm.baseChange_tmul, Algebra.smul_def, Polynomial.algebraMap_eq,
            Polynomial.coeff_C_mul]
          have hj : (a j % f).natDegree < f.natDegree := Polynomial.natDegree_mod_lt (a j) hf0
          have hdeg : ((a j % f) * (a j % f)).natDegree < n :=
            lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        have h2 : ∑ ij ∈ (Finset.univ : Finset (Fin k)).sym2 with ¬ij.IsDiag,
            (QuadraticMap.polarSym2 (Q.baseChange K[X])
              (Sym2.map (fun j ↦ (a j % f) ⊗ₜ[K] v j) ij)).coeff n = 0 := by
          refine Finset.sum_eq_zero fun ij _ ↦ ?_
          rcases ij with ⟨i, j⟩
          rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticForm.polar_baseChange_tmul,
            Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
          have hi : (a i % f).natDegree < f.natDegree := Polynomial.natDegree_mod_lt (a i) hf0
          have hj : (a j % f).natDegree < f.natDegree := Polynomial.natDegree_mod_lt (a j) hf0
          have hdeg : ((a i % f) * (a j % f)).natDegree < n :=
            lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
        rw [h1, h2, add_zero]
      by_contra! hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hz0 (hcoeff _ hge)

/-- **Algebraic reflection descent step.** Let `Q : QuadraticForm K V` have trivial radical
`Q.radical = ⊥` over a field `K` with `Invertible (2 : K)`. If `f : K[X]` satisfies
`1 ≤ f.natDegree` and `x : K[X] ⊗[K] V` satisfies `Q.baseChange K[X] x = f ^ 2 * p`, then there
exist a nonzero polynomial `g : K[X]` with `g.natDegree < f.natDegree` and a vector
`y : K[X] ⊗[K] V` such that `Q.baseChange K[X] y = g ^ 2 * p`. -/
public theorem exists_natDegree_lt_sq_mul_of_baseChange_polynomial_eq
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) {p f : K[X]} (hf : 1 ≤ f.natDegree)
    {x : K[X] ⊗[K] V} (hx : Q.baseChange K[X] x = f ^ 2 * p) :
    ∃ (g : K[X]) (y : K[X] ⊗[K] V),
      g ≠ 0 ∧ g.natDegree < f.natDegree ∧ Q.baseChange K[X] y = g ^ 2 * p := by
  have hf_ne : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hf_pos : (1 : K[X]).natDegree < f.natDegree := by
    rw [Polynomial.natDegree_one]
    omega
  obtain ⟨q, z, hxz, hzdeg⟩ := exists_div_mod_tensor Q hf x
  have hzx : z = x + (-f) • q := by
    rw [neg_smul f q, ← sub_eq_add_neg, hxz, add_sub_cancel_left]
  let g : K[X] := f * p - QuadraticMap.polar (Q.baseChange K[X]) x q + f * Q.baseChange K[X] q
  have hQz : Q.baseChange K[X] z = f * g := by
    rw [hzx, QuadraticMap.map_add (Q.baseChange K[X]), QuadraticMap.map_smul,
      QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, hx]
    dsimp [g]
    ring
  by_cases hg0 : g = 0
  · have hQz0 : Q.baseChange K[X] z = 0 := by rw [hQz, hg0, mul_zero]
    by_cases hz0 : z = 0
    · have hxfq : x = f • q := by rw [hxz, hz0, add_zero]
      have hQq : Q.baseChange K[X] q = p := by
        have h1 : f ^ 2 * Q.baseChange K[X] q = f ^ 2 * p := by
          calc f ^ 2 * Q.baseChange K[X] q = (f * f) • Q.baseChange K[X] q := by
                rw [sq, smul_eq_mul]
            _ = Q.baseChange K[X] (f • q) := (QuadraticMap.map_smul (Q.baseChange K[X]) f q).symm
            _ = f ^ 2 * p := hxfq ▸ hx
        exact mul_left_cancel₀ (pow_ne_zero 2 hf_ne) h1
      exact ⟨1, q, one_ne_zero, hf_pos, by rw [hQq, one_pow, one_mul]⟩
    · have hiso_poly : ¬(Q.baseChange K[X]).Anisotropic :=
        (QuadraticMap.not_anisotropic_iff_exists _).mpr ⟨z, hz0, hQz0⟩
      have hiso : ¬Q.Anisotropic :=
        fun han ↦ hiso_poly ((anisotropic_baseChange_polynomial_iff Q).mpr han)
      obtain ⟨u, w, -, huQ, hwQ, huw⟩ :=
        QuadraticMap.exists_isotropic_pair_of_radical_eq_bot hQ hiso
      refine ⟨1, (1 : K[X]) ⊗ₜ[K] u + p ⊗ₜ[K] w, one_ne_zero, hf_pos, ?_⟩
      rw [QuadraticMap.map_add (Q.baseChange K[X]), QuadraticForm.baseChange_tmul,
        QuadraticForm.baseChange_tmul, QuadraticForm.polar_baseChange_tmul,
        huQ, hwQ, huw, zero_smul, zero_smul, one_smul, zero_add, zero_add, one_mul, one_pow,
        one_mul]
  · have hQz_ne : Q.baseChange K[X] z ≠ 0 := by
      rw [hQz]
      exact mul_ne_zero hf_ne hg0
    have hdeg_lt : (Q.baseChange K[X] z).natDegree < 2 * f.natDegree :=
      hzdeg.resolve_left hQz_ne
    rw [hQz, Polynomial.natDegree_mul hf_ne hg0] at hdeg_lt
    have hg_deg : g.natDegree < f.natDegree := by omega
    let h : K[X] := 2 * f * p - QuadraticMap.polar (Q.baseChange K[X]) x q
    have hh_eq : h = g + f * (p - Q.baseChange K[X] q) := by
      dsimp [h, g]; ring
    let y : K[X] ⊗[K] V := g • q - (p - Q.baseChange K[X] q) • z
    have hpol_xz : QuadraticMap.polar (Q.baseChange K[X]) x z = f * h := by
      rw [hzx, QuadraticMap.polar_add_right, QuadraticMap.polar_self,
        QuadraticMap.polar_smul_right, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, hx]
      dsimp [h]; ring
    have hfy : f • y = g • x + (-h) • z := by
      have hfg : f • (g • q) = g • (f • q) := smul_comm f g q
      have hfp : f • ((p - Q.baseChange K[X] q) • z) = (f * (p - Q.baseChange K[X] q)) • z :=
        (mul_smul f (p - Q.baseChange K[X] q) z).symm
      have hnh : (-h) • z = -(g • z) + -((f * (p - Q.baseChange K[X] q)) • z) := by
        rw [hh_eq, neg_add_rev, add_smul, neg_smul, neg_smul, add_comm]
      dsimp [y]
      rw [smul_sub, hfg, hfp, hxz, smul_add, hnh]
      abel
    have hf2y : f ^ 2 * Q.baseChange K[X] y = f ^ 2 * (g ^ 2 * p) := by
      calc f ^ 2 * Q.baseChange K[X] y
          = (f * f) • Q.baseChange K[X] y := by rw [sq, smul_eq_mul]
        _ = Q.baseChange K[X] (f • y) := (QuadraticMap.map_smul (Q.baseChange K[X]) f y).symm
        _ = Q.baseChange K[X] (g • x + (-h) • z) := by rw [hfy]
        _ = (g * g) • Q.baseChange K[X] x + (-h * -h) • Q.baseChange K[X] z +
              QuadraticMap.polar (Q.baseChange K[X]) (g • x) ((-h) • z) := by
            rw [QuadraticMap.map_add (Q.baseChange K[X]), QuadraticMap.map_smul,
              QuadraticMap.map_smul]
        _ = g ^ 2 * (f ^ 2 * p) + h ^ 2 * (f * g) + g * (-h) * (f * h) := by
            rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
              hx, hQz, hpol_xz]
            simp only [smul_eq_mul]
            ring
        _ = f ^ 2 * (g ^ 2 * p) := by ring
    exact ⟨g, y, hg0, hg_deg, mul_left_cancel₀ (pow_ne_zero 2 hf_ne) hf2y⟩

/-! ### The Cassels–Pfister representation theorem and Cassels' sum-of-squares theorem -/

private theorem represents_baseChange_polynomial_of_sq_mul_of_radical_eq_bot
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) {p : K[X]} :
    ∀ n : ℕ, ∀ {f : K[X]} {x : K[X] ⊗[K] V}, f ≠ 0 → f.natDegree = n →
      Q.baseChange K[X] x = f ^ 2 * p → QuadraticMap.Represents (Q.baseChange K[X]) p := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f x hf hdeg hx
    by_cases hn0 : n = 0
    · have hf0 : f.natDegree = 0 := hdeg.trans hn0
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
      have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf (hfC.trans (by rw [hc, map_zero]))
      rw [QuadraticMap.represents_iff, Set.mem_range]
      refine ⟨Polynomial.C (f.coeff 0)⁻¹ • x, ?_⟩
      have hC_inv : Polynomial.C (f.coeff 0)⁻¹ * Polynomial.C (f.coeff 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [QuadraticMap.map_smul, hx, smul_eq_mul, ← sq, ← mul_assoc, ← mul_pow]
      nth_rw 2 [hfC]
      rw [hC_inv, one_pow, one_mul]
    · have hf1 : 1 ≤ f.natDegree := by omega
      obtain ⟨g, y, hg, hg_lt, hy⟩ :=
        exists_natDegree_lt_sq_mul_of_baseChange_polynomial_eq hQ hf1 hx
      exact ih g.natDegree (hdeg ▸ hg_lt) hg rfl hy

private theorem represents_baseChange_ratFunc_iff_of_radical_eq_bot
    {Q : QuadraticForm K V} (hQ : Q.radical = ⊥) (p : K[X]) :
    QuadraticMap.Represents (Q.baseChange (RatFunc K)) (algebraMap K[X] (RatFunc K) p) ↔
      QuadraticMap.Represents (Q.baseChange K[X]) p := by
  rw [QuadraticMap.represents_iff, QuadraticMap.represents_iff, Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨f, x, hf, hfx⟩ := exists_ratFunc_clear_denom w
    have hx : Q.baseChange K[X] x = f ^ 2 * p := by
      apply RatFunc.algebraMap_injective K
      rw [← baseChange_ratFunc_polyToRatFuncTensor, hfx, QuadraticMap.map_smul, hw, smul_eq_mul,
        map_mul, map_pow, sq]
    rw [← Set.mem_range, ← QuadraticMap.represents_iff]
    exact represents_baseChange_polynomial_of_sq_mul_of_radical_eq_bot hQ f.natDegree hf rfl hx
  · rintro ⟨x, hx⟩
    exact ⟨polyToRatFuncTensor x, by rw [baseChange_ratFunc_polyToRatFuncTensor, hx]⟩

private theorem represents_baseChange_iff_lift_radical (Q : QuadraticForm K V)
    {A : Type*} [CommRing A] [Algebra K A] (a : A) :
    QuadraticMap.Represents (Q.baseChange A) a ↔
      QuadraticMap.Represents (QuadraticForm.baseChange A (Q.lift Q.radical le_rfl)) a := by
  let Qreg : QuadraticForm K (V ⧸ Q.radical) := Q.lift Q.radical le_rfl
  let e : ((0 : QuadraticForm K Q.radical).prod Qreg).IsometryEquiv Q :=
    QuadraticMap.IsometryEquiv.prodRadicalLift Q
  rw [(e.symm.baseChangeProd A).represents_iff, QuadraticForm.baseChange_zero,
    QuadraticMap.represents_iff, QuadraticMap.represents_iff, Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨⟨_, y⟩, hy⟩
    exact ⟨y, by simpa [QuadraticMap.prod_apply] using hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨(0, y), by simpa [QuadraticMap.prod_apply] using hy⟩

/-- **Cassels–Pfister representation theorem.** Let `K` be a field with `Invertible (2 : K)`, let
`V` be an arbitrary `K`-vector space (neither finite-dimensionality nor regularity of `Q` is
required), and let `Q : QuadraticForm K V`. A polynomial `p : K[X]` is represented by
`Q.baseChange (RatFunc K)` over `RatFunc K ⊗[K] V` if and only if `p` is represented by
`Q.baseChange K[X]` over `K[X] ⊗[K] V`. -/
public theorem represents_baseChange_ratFunc_iff (Q : QuadraticForm K V) (p : K[X]) :
    QuadraticMap.Represents (Q.baseChange (RatFunc K)) (algebraMap K[X] (RatFunc K) p) ↔
      QuadraticMap.Represents (Q.baseChange K[X]) p := by
  rw [represents_baseChange_iff_lift_radical Q (algebraMap K[X] (RatFunc K) p),
    represents_baseChange_iff_lift_radical Q p]
  exact represents_baseChange_ratFunc_iff_of_radical_eq_bot (QuadraticMap.radical_lift_radical Q) p

private theorem represents_baseChange_weightedSumSquares_iff {ι : Type*} [Fintype ι] (w : ι → K)
    {A : Type*} [CommRing A] [Algebra K A] (a : A) :
    QuadraticMap.Represents (QuadraticForm.baseChange A (QuadraticMap.weightedSumSquares K w)) a ↔
      ∃ u : ι → A, ∑ i, algebraMap K A (w i) * u i ^ 2 = a := by
  rw [(baseChangeWeightedSumSquares (A := A) w).represents_iff,
    QuadraticMap.represents_iff, Set.mem_range]
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq]

/-- **Cassels' weighted polynomial sum-of-squares theorem.** Over a field `K` with
`Invertible (2 : K)`, for any finite index type `ι`, weights `w : ι → K`, and polynomial `p : K[X]`,
`p` is expressible as `∑ i, w i * r i ^ 2` with rational functions `r : ι → RatFunc K` if and only
if `p` is expressible as `∑ i, w i * q i ^ 2` with polynomials `q : ι → K[X]`. -/
public theorem exists_weightedSum_sq_ratFunc_iff {ι : Type*} [Fintype ι] (w : ι → K) (p : K[X]) :
    (∃ r : ι → RatFunc K,
      ∑ i, algebraMap K (RatFunc K) (w i) * r i ^ 2 = algebraMap K[X] (RatFunc K) p) ↔
      ∃ q : ι → K[X], ∑ i, Polynomial.C (w i) * q i ^ 2 = p := by
  have hRat := represents_baseChange_weightedSumSquares_iff w (algebraMap K[X] (RatFunc K) p)
  have hPoly := represents_baseChange_weightedSumSquares_iff w p
  simp only [Polynomial.algebraMap_eq] at hPoly
  exact hRat.symm.trans
    ((represents_baseChange_ratFunc_iff (QuadraticMap.weightedSumSquares K w) p).trans hPoly)

/-- **Cassels' polynomial sum-of-`d`-squares theorem.** Over a field `K` with `Invertible (2 : K)`,
a polynomial `p : K[X]` is a sum of `d` squares in `RatFunc K` if and only if `p` is a sum of `d`
squares in `K[X]`. -/
public theorem exists_sum_sq_ratFunc_iff (d : ℕ) (p : K[X]) :
    (∃ r : Fin d → RatFunc K, ∑ i, r i ^ 2 = algebraMap K[X] (RatFunc K) p) ↔
      ∃ q : Fin d → K[X], ∑ i, q i ^ 2 = p := by
  simpa using exists_weightedSum_sq_ratFunc_iff (fun _ : Fin d ↦ (1 : K)) p

end QuadraticForm

end PolynomialAnisotropy

/-! ### Motzkin's bivariate counterexample -/

section MotzkinCounterexample

namespace QuadraticForm

open MvPolynomial

/-- **Motzkin's polynomial** `X₀⁴ X₁² + X₀² X₁⁴ - 3 X₀² X₁² + 1` in `MvPolynomial (Fin 2) R`, the
first explicit nonnegative polynomial that is a sum of squares of rational functions in two
variables but not a sum of squares of polynomials. -/
@[expose] public def motzkinPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

/-- Explicit polynomial definition of `QuadraticForm.motzkinPoly`. -/
public theorem motzkinPoly_def (R : Type*) [CommRing R] :
    motzkinPoly R = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1 :=
  rfl

/-- The four bivariate polynomial numerators whose squares sum to `(1 + X₀²)² * motzkinPoly R`. -/
@[expose] public def motzkinNum (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 2) R
  | 0 => X 0 ^ 3 * X 1 - X 0 ^ 3 * X 1 ^ 2 - X 0 * X 1 + X 0
  | 1 => X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 * X 1 - 1
  | 2 => X 0 * (X 1 ^ 2 - 1)
  | 3 => X 0 ^ 2 * (X 1 ^ 2 - 1)

/-- Explicit indexing formula for `QuadraticForm.motzkinNum`. -/
public theorem motzkinNum_def (R : Type*) [CommRing R] (j : Fin 4) :
    motzkinNum R j =
      match j with
      | 0 => X 0 ^ 3 * X 1 - X 0 ^ 3 * X 1 ^ 2 - X 0 * X 1 + X 0
      | 1 => X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 * X 1 - 1
      | 2 => X 0 * (X 1 ^ 2 - 1)
      | 3 => X 0 ^ 2 * (X 1 ^ 2 - 1) :=
  rfl

/-- Formula for the `0`-th Motzkin rational-square numerator `motzkinNum R 0`. -/
@[simp, grind =]
public theorem motzkinNum_zero (R : Type*) [CommRing R] :
    motzkinNum R 0 = X 0 ^ 3 * X 1 - X 0 ^ 3 * X 1 ^ 2 - X 0 * X 1 + X 0 :=
  rfl

/-- Formula for the `1`-st Motzkin rational-square numerator `motzkinNum R 1`. -/
@[simp, grind =]
public theorem motzkinNum_one (R : Type*) [CommRing R] :
    motzkinNum R 1 = X 0 ^ 4 * X 1 + X 0 ^ 2 * X 1 ^ 2 - X 0 ^ 2 * X 1 - 1 :=
  rfl

/-- Formula for the `2`-nd Motzkin rational-square numerator `motzkinNum R 2`. -/
@[simp, grind =]
public theorem motzkinNum_two (R : Type*) [CommRing R] :
    motzkinNum R 2 = X 0 * (X 1 ^ 2 - 1) :=
  rfl

/-- Formula for the `3`-rd Motzkin rational-square numerator `motzkinNum R 3`. -/
@[simp, grind =]
public theorem motzkinNum_three (R : Type*) [CommRing R] :
    motzkinNum R 3 = X 0 ^ 2 * (X 1 ^ 2 - 1) :=
  rfl

/-- Universal polynomial identity `(1 + X₀²)² * motzkinPoly R = ∑ j : Fin 4, (motzkinNum R j)²`
over any commutative ring `R`. -/
public theorem one_add_X_sq_sq_mul_motzkinPoly (R : Type*) [CommRing R] :
    (1 + X 0 ^ 2 : MvPolynomial (Fin 2) R) ^ 2 * motzkinPoly R =
      ∑ j : Fin 4, motzkinNum R j ^ 2 := by
  rw [Fin.sum_univ_four]
  simp only [motzkinPoly, motzkinNum_zero, motzkinNum_one, motzkinNum_two, motzkinNum_three]
  ring

private theorem one_add_X_zero_sq_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (1 + X 0 ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.coeffAddMonoidHom 0) h
  have hs0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 2 :=
    (Finsupp.single_ne_zero.mpr (by decide)).symm
  simp only [map_add, map_zero, coeffAddMonoidHom_apply, coeff_one, X_pow_eq_monomial,
    coeff_monomial, ↓reduceIte, ite_eq_right hs0, add_zero] at hc
  exact one_ne_zero hc

/-- Over any integral domain `R` (and in particular over any field `K`), Motzkin's polynomial
`motzkinPoly R` is a sum of four squares in the bivariate rational function field
`FractionRing (MvPolynomial (Fin 2) R)`. -/
public theorem exists_sum_four_sq_fractionRing_motzkinPoly (R : Type*) [CommRing R] [IsDomain R] :
    ∃ r : Fin 4 → FractionRing (MvPolynomial (Fin 2) R),
      ∑ j : Fin 4, r j ^ 2 =
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
          (motzkinPoly R) := by
  let D := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    (1 + X 0 ^ 2)
  have hD : D ≠ 0 := by
    intro h0
    apply one_add_X_zero_sq_ne_zero R
    exact IsFractionRing.injective (MvPolynomial (Fin 2) R)
      (FractionRing (MvPolynomial (Fin 2) R)) (h0.trans (map_zero _).symm)
  refine ⟨fun j ↦ algebraMap _ _ (motzkinNum R j) / D, ?_⟩
  have hid := congrArg (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)))
    (one_add_X_sq_sq_mul_motzkinPoly R)
  rw [map_mul, map_pow, map_sum] at hid
  simp only [map_pow] at hid
  have hdiv : ∀ j : Fin 4,
      (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
        (motzkinNum R j) / D) ^ 2 =
        (algebraMap _ _ (motzkinNum R j)) ^ 2 / D ^ 2 := fun j ↦ div_pow _ _ 2
  simp_rw [hdiv, ← Finset.sum_div, ← hid]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hD)

private def bideg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem bideg_apply_zero (a b : ℕ) : bideg a b 0 = a := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [bideg, Finsupp.single_eq_of_ne h01]

private theorem bideg_apply_one (a b : ℕ) : bideg a b 1 = b := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [bideg, Finsupp.single_eq_of_ne h10]

private theorem eq_bideg (m : Fin 2 →₀ ℕ) : m = bideg (m 0) (m 1) := by
  ext i
  fin_cases i
  · exact (bideg_apply_zero _ _).symm
  · exact (bideg_apply_one _ _).symm

private theorem bideg_add (a₁ b₁ a₂ b₂ : ℕ) :
    bideg a₁ b₁ + bideg a₂ b₂ = bideg (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp [bideg_apply_zero, bideg_apply_one]

private theorem bideg_inj {a₁ b₁ a₂ b₂ : ℕ} :
    bideg a₁ b₁ = bideg a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa [bideg_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
      by simpa [bideg_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem coeff_motzkinPoly_bideg {R : Type*} [CommRing R] (a b : ℕ) :
    (motzkinPoly R).coeff (bideg a b) =
      (if a = 4 ∧ b = 2 then 1 else 0) +
      (if a = 2 ∧ b = 4 then 1 else 0) -
      (if a = 2 ∧ b = 2 then 3 else 0) +
      (if a = 0 ∧ b = 0 then 1 else 0) := by
  have hmon : ∀ c d : ℕ, (X 0 ^ c * X 1 ^ d : MvPolynomial (Fin 2) R) = monomial (bideg c d) 1 := by
    intro c d
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, bideg]
  have h1 : (1 : MvPolynomial (Fin 2) R) = monomial (bideg 0 0) 1 := by simp [bideg]
  have h3 : (3 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) R) = monomial (bideg 2 2) 3 := by
    have hC3 : (3 : MvPolynomial (Fin 2) R) = C 3 := (map_ofNat C 3).symm
    rw [mul_assoc, hmon 2 2, hC3, C_mul_monomial, mul_one]
  change coeffAddMonoidHom (bideg a b) (motzkinPoly R) = _
  rw [motzkinPoly, hmon 4 2, hmon 2 4, h3, h1]
  simp only [map_add, map_sub, coeffAddMonoidHom_apply, coeff_monomial, bideg_inj]

private theorem coeff_sq_eq_sq_of_vanish {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R)
    (a b : ℕ)
    (hvan : ∀ m₁ m₂ : Fin 2 →₀ ℕ, m₁ + m₂ = bideg (2 * a) (2 * b) →
      m₁ ≠ bideg a b → p.coeff m₁ * p.coeff m₂ = 0) :
    (p ^ 2).coeff (bideg (2 * a) (2 * b)) = (p.coeff (bideg a b)) ^ 2 := by
  rw [sq, coeff_mul, sq]
  rw [Finset.sum_eq_single (bideg a b, bideg a b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    refine hvan x.1 x.2 hx fun h1 ↦ hne ?_
    ext1
    · exact h1
    · dsimp
      have h2 : bideg a b + x.2 = bideg a b + bideg a b := by
        calc bideg a b + x.2 = x.1 + x.2 := by rw [h1]
          _ = bideg (2 * a) (2 * b) := hx
          _ = bideg a b + bideg a b := by rw [bideg_add, ← two_mul, ← two_mul]
      exact add_left_cancel h2
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal, bideg_add, two_mul, two_mul]

private theorem coeff_eq_zero_of_two_lt_coord {R ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] {s : ι → MvPolynomial (Fin 2) R}
    {P : MvPolynomial (Fin 2) R}
    (hs : ∑ i, s i ^ 2 = P) (k : Fin 2)
    (hP : ∀ m : Fin 2 →₀ ℕ, 4 < m k → P.coeff m = 0)
    (i : ι) (m : Fin 2 →₀ ℕ) (hm : 2 < m k) : (s i).coeff m = 0 := by
  by_contra hne₀
  let U : Finset (Fin 2 →₀ ℕ) := Finset.univ.biUnion fun j ↦ (s j).support
  have hm₀ : m ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, mem_support_iff.mpr hne₀⟩
  let S_k : Finset ℕ := U.image (fun d ↦ d k)
  have hk_mem : m k ∈ S_k := Finset.mem_image.mpr ⟨m, hm₀, rfl⟩
  let A := S_k.max' ⟨m k, hk_mem⟩
  have hA_gt : 2 < A := lt_of_lt_of_le hm (Finset.le_max' S_k (m k) hk_mem)
  obtain ⟨mA, hmA, hmAk⟩ := Finset.mem_image.mp (Finset.max'_mem S_k ⟨m k, hk_mem⟩)
  let k' : Fin 2 := 1 - k
  let S_k' : Finset ℕ := (U.filter (fun d ↦ d k = A)).image (fun d ↦ d k')
  have hmA_filt : mA ∈ U.filter (fun d ↦ d k = A) := Finset.mem_filter.mpr ⟨hmA, hmAk⟩
  have hk'_mem : mA k' ∈ S_k' := Finset.mem_image.mpr ⟨mA, hmA_filt, rfl⟩
  let B := S_k'.max' ⟨mA k', hk'_mem⟩
  obtain ⟨mB, hmB_filt, hmBk'⟩ := Finset.mem_image.mp (Finset.max'_mem S_k' ⟨mA k', hk'_mem⟩)
  obtain ⟨hmB_supp, hmBk⟩ := Finset.mem_filter.mp hmB_filt
  obtain ⟨i₁, -, hi₁⟩ := Finset.mem_biUnion.mp hmB_supp
  have hext : ∀ d₁ d₂ : Fin 2 →₀ ℕ, d₁ k = d₂ k → d₁ k' = d₂ k' → d₁ = d₂ := by
    intro d₁ d₂ h1 h2
    ext j
    fin_cases k <;> fin_cases j <;> simpa [k'] using ‹_›
  have hsq_coeff : ∀ j : ι, ((s j) ^ 2).coeff (mB + mB) = ((s j).coeff mB) ^ 2 := by
    intro j
    rw [sq, coeff_mul, sq, Finset.sum_eq_single (mB, mB)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_contra hmul
      have hx1_in : x.1 ∈ U := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, mem_support_iff.mpr (left_ne_zero_of_mul hmul)⟩
      have hx2_in : x.2 ∈ U := Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, mem_support_iff.mpr (right_ne_zero_of_mul hmul)⟩
      have hx1_k : x.1 k ≤ A := Finset.le_max' S_k (x.1 k) (Finset.mem_image.mpr ⟨x.1, hx1_in, rfl⟩)
      have hx2_k : x.2 k ≤ A := Finset.le_max' S_k (x.2 k) (Finset.mem_image.mpr ⟨x.2, hx2_in, rfl⟩)
      have hksum : x.1 k + x.2 k = 2 * A := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f k) hx
        simp only [add_apply] at this
        omega
      have hx1_keq : x.1 k = A := by omega
      have hx2_keq : x.2 k = A := by omega
      have hx1_k' : x.1 k' ≤ B := Finset.le_max' S_k' (x.1 k')
        (Finset.mem_image.mpr ⟨x.1, Finset.mem_filter.mpr ⟨hx1_in, hx1_keq⟩, rfl⟩)
      have hx2_k' : x.2 k' ≤ B := Finset.le_max' S_k' (x.2 k')
        (Finset.mem_image.mpr ⟨x.2, Finset.mem_filter.mpr ⟨hx2_in, hx2_keq⟩, rfl⟩)
      have hk'sum : x.1 k' + x.2 k' = 2 * B := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f k') hx
        simp only [add_apply] at this
        have hB : mB k' = B := hmBk'
        omega
      have hx1_eq : x.1 = mB := hext x.1 mB (hx1_keq.trans hmBk.symm) (by omega)
      have hx2_eq : x.2 = mB := add_left_cancel (hx1_eq ▸ hx)
      exact hne (Prod.ext hx1_eq hx2_eq)
    · intro hnot
      have hmem : (mB, mB) ∈ Finset.antidiagonal (mB + mB) := Finset.mem_antidiagonal.mpr rfl
      exact False.elim (hnot hmem)
  have hsum0 : ∑ j, ((s j).coeff mB) ^ 2 = 0 := by
    have hP0 : P.coeff (mB + mB) = 0 := hP (mB + mB) (by
      rw [add_apply]
      omega)
    have hcsum : P.coeff (mB + mB) = ∑ j, ((s j) ^ 2).coeff (mB + mB) := by
      rw [← hs]
      simp [← coeffAddMonoidHom_apply]
    rw [← Finset.sum_congr rfl fun j _ ↦ hsq_coeff j, ← hcsum, hP0]
  exact mem_support_iff.mp hi₁
    ((Finset.sum_sq_eq_zero_iff Finset.univ _).mp hsum0 i₁ (Finset.mem_univ _))

/-- **Motzkin's non-representability theorem.** Over any nontrivial linearly ordered commutative
ring `R` (`[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`, e.g. `ℤ`, `ℚ`, or `ℝ`), Motzkin's
polynomial `motzkinPoly R` is not a finite sum of squares in `MvPolynomial (Fin 2) R`. -/
public theorem not_exists_sum_sq_eq_motzkinPoly {R ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] :
    ¬∃ s : ι → MvPolynomial (Fin 2) R, ∑ i, s i ^ 2 = motzkinPoly R := by
  rintro ⟨s, hs⟩
  have hsum_coeff : ∀ a b : ℕ,
      (∀ i m₁ m₂, m₁ + m₂ = bideg (2 * a) (2 * b) → m₁ ≠ bideg a b →
        (s i).coeff m₁ * (s i).coeff m₂ = 0) →
      ∑ i, ((s i).coeff (bideg a b)) ^ 2 = (motzkinPoly R).coeff (bideg (2 * a) (2 * b)) := by
    intro a b hvan
    have hcsum : (motzkinPoly R).coeff (bideg (2 * a) (2 * b)) =
        ∑ i, (s i ^ 2).coeff (bideg (2 * a) (2 * b)) := by
      rw [← hs]
      simp [← coeffAddMonoidHom_apply]
    rw [hcsum]
    exact Finset.sum_congr rfl fun i _ ↦ (coeff_sq_eq_sq_of_vanish (s i) a b (hvan i)).symm
  have ha_gt : ∀ i a b, 2 < a → (s i).coeff (bideg a b) = 0 := by
    intro i a b ha
    refine coeff_eq_zero_of_two_lt_coord hs 0 (fun m hm ↦ ?_) i (bideg a b)
      (by rwa [bideg_apply_zero])
    rw [eq_bideg m, coeff_motzkinPoly_bideg]
    have h4 : m 0 ≠ 4 := by omega
    have h2 : m 0 ≠ 2 := by omega
    have h0 : m 0 ≠ 0 := by omega
    simp [h4, h2, h0]
  have hb_gt : ∀ i a b, 2 < b → (s i).coeff (bideg a b) = 0 := by
    intro i a b hb
    refine coeff_eq_zero_of_two_lt_coord hs 1 (fun m hm ↦ ?_) i (bideg a b)
      (by rwa [bideg_apply_one])
    rw [eq_bideg m, coeff_motzkinPoly_bideg]
    have h4 : m 1 ≠ 4 := by omega
    have h2 : m 1 ≠ 2 := by omega
    have h0 : m 1 ≠ 0 := by omega
    simp [h4, h2, h0]
  have hvan_zero : ∀ a b : ℕ, (motzkinPoly R).coeff (bideg (2 * a) (2 * b)) = 0 →
      (∀ i m₁ m₂, m₁ + m₂ = bideg (2 * a) (2 * b) → m₁ ≠ bideg a b →
        (s i).coeff m₁ * (s i).coeff m₂ = 0) →
      ∀ i, (s i).coeff (bideg a b) = 0 := by
    intro a b hM hvan i
    have h0 : ∑ j, ((s j).coeff (bideg a b)) ^ 2 = 0 := (hsum_coeff a b hvan).trans hM
    exact (Finset.sum_sq_eq_zero_iff Finset.univ _).mp h0 i (Finset.mem_univ _)
  have hc22 : ∀ i, (s i).coeff (bideg 2 2) = 0 :=
    hvan_zero 2 2 (by rw [coeff_motzkinPoly_bideg]; norm_num) fun i m₁ m₂ hadd hne ↦ by
      have h0s : m₁ 0 + m₂ 0 = 4 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
      have h1s : m₁ 1 + m₂ 1 = 4 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
      by_cases hgt : 2 < m₁ 0 ∨ 2 < m₂ 0 ∨ 2 < m₁ 1 ∨ 2 < m₂ 1
      · rcases hgt with h | h | h | h
        · rw [eq_bideg m₁, ha_gt i _ _ h, zero_mul]
        · rw [eq_bideg m₂, ha_gt i _ _ h, mul_zero]
        · rw [eq_bideg m₁, hb_gt i _ _ h, zero_mul]
        · rw [eq_bideg m₂, hb_gt i _ _ h, mul_zero]
      · push Not at hgt
        exact absurd (by rw [eq_bideg m₁]; congr <;> omega) hne
  have hc20 : ∀ i, (s i).coeff (bideg 2 0) = 0 :=
    hvan_zero 2 0 (by rw [coeff_motzkinPoly_bideg]; norm_num) fun i m₁ m₂ hadd hne ↦ by
      have h0s : m₁ 0 + m₂ 0 = 4 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
      have h1s : m₁ 1 + m₂ 1 = 0 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
      by_cases hgt : 2 < m₁ 0 ∨ 2 < m₂ 0
      · rcases hgt with h | h
        · rw [eq_bideg m₁, ha_gt i _ _ h, zero_mul]
        · rw [eq_bideg m₂, ha_gt i _ _ h, mul_zero]
      · push Not at hgt
        exact absurd (by rw [eq_bideg m₁]; congr <;> omega) hne
  have hc10 : ∀ i, (s i).coeff (bideg 1 0) = 0 :=
    hvan_zero 1 0 (by rw [coeff_motzkinPoly_bideg]; norm_num) fun i m₁ m₂ hadd hne ↦ by
      have h0s : m₁ 0 + m₂ 0 = 2 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
      have h1s : m₁ 1 + m₂ 1 = 0 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
      have hm11 : m₁ 1 = 0 := by omega
      have hm21 : m₂ 1 = 0 := by omega
      have hm10_ne : m₁ 0 ≠ 1 := fun h1 ↦ hne (by rw [eq_bideg m₁, h1, hm11])
      rcases (by omega : m₁ 0 = 2 ∨ m₂ 0 = 2) with h2 | h2
      · rw [eq_bideg m₁, h2, hm11, hc20 i, zero_mul]
      · rw [eq_bideg m₂, h2, hm21, hc20 i, mul_zero]
  have hc02 : ∀ i, (s i).coeff (bideg 0 2) = 0 :=
    hvan_zero 0 2 (by rw [coeff_motzkinPoly_bideg]; norm_num) fun i m₁ m₂ hadd hne ↦ by
      have h0s : m₁ 0 + m₂ 0 = 0 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
      have h1s : m₁ 1 + m₂ 1 = 4 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
      by_cases hgt : 2 < m₁ 1 ∨ 2 < m₂ 1
      · rcases hgt with h | h
        · rw [eq_bideg m₁, hb_gt i _ _ h, zero_mul]
        · rw [eq_bideg m₂, hb_gt i _ _ h, mul_zero]
      · push Not at hgt
        exact absurd (by rw [eq_bideg m₁]; congr <;> omega) hne
  have hc01 : ∀ i, (s i).coeff (bideg 0 1) = 0 :=
    hvan_zero 0 1 (by rw [coeff_motzkinPoly_bideg]; norm_num) fun i m₁ m₂ hadd hne ↦ by
      have h0s : m₁ 0 + m₂ 0 = 0 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
      have h1s : m₁ 1 + m₂ 1 = 2 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
      have hm10 : m₁ 0 = 0 := by omega
      have hm20 : m₂ 0 = 0 := by omega
      have hm11_ne : m₁ 1 ≠ 1 := fun h1 ↦ hne (by rw [eq_bideg m₁, hm10, h1])
      rcases (by omega : m₁ 1 = 2 ∨ m₂ 1 = 2) with h2 | h2
      · rw [eq_bideg m₁, hm10, h2, hc02 i, zero_mul]
      · rw [eq_bideg m₂, hm20, h2, hc02 i, mul_zero]
  have h11 : ∑ i, ((s i).coeff (bideg 1 1)) ^ 2 = -3 := by
    rw [hsum_coeff 1 1, coeff_motzkinPoly_bideg]
    · norm_num
    intro i m₁ m₂ hadd hne
    have h0s : m₁ 0 + m₂ 0 = 2 := by simpa [bideg_apply_zero] using congrArg (· 0) hadd
    have h1s : m₁ 1 + m₂ 1 = 2 := by simpa [bideg_apply_one] using congrArg (· 1) hadd
    have hnot11 : ¬(m₁ 0 = 1 ∧ m₁ 1 = 1) := by
      rintro ⟨h0, h1⟩
      exact hne (by rw [eq_bideg m₁, h0, h1])
    have hcases :
        (m₁ 0 = 2 ∧ m₁ 1 = 2) ∨ (m₂ 0 = 2 ∧ m₂ 1 = 2) ∨
        (m₁ 0 = 2 ∧ m₁ 1 = 0) ∨ (m₂ 0 = 2 ∧ m₂ 1 = 0) ∨
        (m₁ 0 = 1 ∧ m₁ 1 = 0) ∨ (m₂ 0 = 1 ∧ m₂ 1 = 0) ∨
        (m₁ 0 = 0 ∧ m₁ 1 = 2) ∨ (m₂ 0 = 0 ∧ m₂ 1 = 2) ∨
        (m₁ 0 = 0 ∧ m₁ 1 = 1) ∨ (m₂ 0 = 0 ∧ m₂ 1 = 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [eq_bideg m₁, ha, hb, hc22 i, zero_mul]
    · rw [eq_bideg m₂, ha, hb, hc22 i, mul_zero]
    · rw [eq_bideg m₁, ha, hb, hc20 i, zero_mul]
    · rw [eq_bideg m₂, ha, hb, hc20 i, mul_zero]
    · rw [eq_bideg m₁, ha, hb, hc10 i, zero_mul]
    · rw [eq_bideg m₂, ha, hb, hc10 i, mul_zero]
    · rw [eq_bideg m₁, ha, hb, hc02 i, zero_mul]
    · rw [eq_bideg m₂, ha, hb, hc02 i, mul_zero]
    · rw [eq_bideg m₁, ha, hb, hc01 i, zero_mul]
    · rw [eq_bideg m₂, ha, hb, hc01 i, mul_zero]
  have hnonneg : (0 : R) ≤ ∑ i, ((s i).coeff (bideg 1 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [h11] at hnonneg
  have hneg3 : (-3 : R) < 0 := by norm_num
  exact not_lt_of_ge hnonneg hneg3

/-- **Bivariate sharpness over `ℚ`.** Motzkin's polynomial `motzkinPoly ℚ` is a sum of four
squares in `FractionRing (MvPolynomial (Fin 2) ℚ)` yet is not a sum of four (or any finite number
of) squares in `MvPolynomial (Fin 2) ℚ`, showing that univariate Cassels–Pfister descent fails for
bivariate polynomials. -/
theorem motzkinPoly_rat_counterexample :
    (∃ r : Fin 4 → FractionRing (MvPolynomial (Fin 2) ℚ),
      ∑ j : Fin 4, r j ^ 2 =
        algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
          (motzkinPoly ℚ)) ∧
      ¬∃ s : Fin 4 → MvPolynomial (Fin 2) ℚ, ∑ j : Fin 4, s j ^ 2 = motzkinPoly ℚ :=
  ⟨exists_sum_four_sq_fractionRing_motzkinPoly ℚ, not_exists_sum_sq_eq_motzkinPoly⟩

/-- **Bivariate sharpness over `ℝ`.** Motzkin's polynomial `motzkinPoly ℝ` is a sum of four
squares in `FractionRing (MvPolynomial (Fin 2) ℝ)` yet is not a sum of four (or any finite number
of) squares in `MvPolynomial (Fin 2) ℝ`. -/
theorem motzkinPoly_real_counterexample :
    (∃ r : Fin 4 → FractionRing (MvPolynomial (Fin 2) ℝ),
      ∑ j : Fin 4, r j ^ 2 =
        algebraMap (MvPolynomial (Fin 2) ℝ) (FractionRing (MvPolynomial (Fin 2) ℝ))
          (motzkinPoly ℝ)) ∧
      ¬∃ s : Fin 4 → MvPolynomial (Fin 2) ℝ, ∑ j : Fin 4, s j ^ 2 = motzkinPoly ℝ :=
  ⟨exists_sum_four_sq_fractionRing_motzkinPoly ℝ, not_exists_sum_sq_eq_motzkinPoly⟩

/-- Over `ℤ`, Motzkin's polynomial `motzkinPoly ℤ` is a sum of four squares in
`FractionRing (MvPolynomial (Fin 2) ℤ)` yet is not a finite sum of squares in
`MvPolynomial (Fin 2) ℤ`. -/
theorem motzkinPoly_int_not_sum_sq {ι : Type*} [Fintype ι] :
    (∃ r : Fin 4 → FractionRing (MvPolynomial (Fin 2) ℤ),
      ∑ j : Fin 4, r j ^ 2 =
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (motzkinPoly ℤ)) ∧
      ¬∃ s : ι → MvPolynomial (Fin 2) ℤ, ∑ i, s i ^ 2 = motzkinPoly ℤ :=
  ⟨exists_sum_four_sq_fractionRing_motzkinPoly ℤ, not_exists_sum_sq_eq_motzkinPoly⟩

end QuadraticForm

end MotzkinCounterexample

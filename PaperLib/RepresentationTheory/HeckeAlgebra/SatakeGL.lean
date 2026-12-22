module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Defs
public import PaperLib.RepresentationTheory.HeckeAlgebra.AffineGL
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Bernstein Center, Satake Isomorphism, and Hall–Littlewood Polynomials for $\mathrm{GL}_n$

For a commutative ring `R`, a unit `t : Rˣ`, and `n : ℕ`, this module develops the spherical and
central structure of `HeckeAlgebra.AffineGL R t n` in the $t$-convention, and identifies its
spherical Hall–Littlewood basis elements over every `(R, t)` with `TauCeti.hallLittlewoodP`.

## Main declarations

* `HeckeAlgebra.demazureLusztigOp`, `HeckeAlgebra.symmetricLaurent`,
  `HeckeAlgebra.AffineGL.polyProj`, `HeckeAlgebra.AffineGL.polySubmodule`,
  `HeckeAlgebra.AffineGL.mulOneZeroEquiv`.
* `HeckeAlgebra.AffineGL.mem_center_iff`, `HeckeAlgebra.AffineGL.centerAlgEquiv`: Bernstein center.
* `HeckeAlgebra.AffineGL.oneZero_mul_mul_oneZero_mem_symmetric`,
  `HeckeAlgebra.AffineGL.isIdempotentElem_satakeIdempotent`,
  `HeckeAlgebra.AffineGL.satakeAlgEquiv`.
* `HeckeAlgebra.FiniteGL.poincarePoly_levelParabolicSet_eq_hlMultiplicity`,
  `HeckeAlgebra.mvToLaurent`, `HeckeAlgebra.AffineGL.hallLittlewoodLaurent`,
  `HeckeAlgebra.AffineGL.poincarePoly_smul_hallLittlewoodLaurent_mul_oneZero`,
  `HeckeAlgebra.AffineGL.hallLittlewoodLaurent_mem_symmetric`,
  `HeckeAlgebra.AffineGL.hallLittlewoodLaurent_eq_mvPoly_hallLittlewoodP`,
  `HeckeAlgebra.AffineGL.hallLittlewoodLaurent_rowLen_eq_mvPoly_hallLittlewoodP`.

## References

* J. Bernstein, *Le «centre» de Bernstein* (redacted by P. Deligne), Hermann (1984), 1–32.
* G. Lusztig, *Singularities, character formulas, and a $q$-analog of weight multiplicities*,
  Astérisque 101–102 (1983), 208–229.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., OUP (1995), Chapter III.
* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, CUP (2003), Chapters 4–5.
* Aritra Bhattacharya, *The monomial expansion formula for Hall-Littlewood $P$-polynomials*,
  arXiv:2407.14652 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace HeckeAlgebra

open CoxeterSystem TauCeti TauCeti.BraidGroup

/-! ### 1. Demazure–Lusztig Operators, Symmetric Laurent Polynomials, and $H \mathbf{1}_0$ -/

section DemazureSymmetric
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Over any commutative ring `R`, left multiplication by `1 - c • single α 1` is injective on
`AddMonoidAlgebra R (Fin n → ℤ)` for every nonzero weight `α` and every scalar `c : R`. -/
theorem mul_left_cancel_one_sub_smul_single {α : Fin n → ℤ} (hα : α ≠ 0) (c : R)
    {f g : AddMonoidAlgebra R (Fin n → ℤ)}
    (h : (1 - c • single α (1 : R)) * f = (1 - c • single α (1 : R)) * g) : f = g := by
  suffices ∀ x : AddMonoidAlgebra R (Fin n → ℤ), (1 - c • single α (1 : R)) * x = 0 → x = 0 from
    sub_eq_zero.mp (this (f - g) (by rw [mul_sub, h, sub_self]))
  intro x hx; by_contra hx0
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℤ, x.coeff μ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx0 (AddMonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have hstep (ν : Fin n → ℤ) : x.coeff ν = c * x.coeff (ν - α) := by
    have hc := congrArg (fun z : AddMonoidAlgebra R (Fin n → ℤ) ↦ z.coeff (α + (ν - α))) hx
    have hc' : x.coeff ν - c * x.coeff (-α + ν) = 0 := by
      simpa [AddMonoidAlgebra.smul_single, sub_mul, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_single_mul_add] using hc
    rw [show -α + ν = ν - α by abel] at hc'; exact sub_eq_zero.mp hc'
  have hnz (k : ℕ) : x.coeff (μ - (k : ℤ) • α) ≠ 0 := by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
      exact fun hz ↦ ih <| by
        rw [hstep, show μ - (k : ℤ) • α - α = μ - ((k + 1 : ℕ) : ℤ) • α by
          ext; simp [add_mul]; ring, hz, mul_zero]
  obtain ⟨r, hr⟩ : ∃ r : Fin n, α r ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  have hinj : Function.Injective (fun k : ℕ ↦ μ - (k : ℤ) • α) := fun k₁ k₂ hk ↦ by
    have hkr := congrFun hk r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_right_inj] at hkr
    exact Int.ofNat.inj (mul_right_cancel₀ hr hkr)
  refine (Set.infinite_range_of_injective hinj) ((Finset.finite_toSet x.coeff.support).subset ?_)
  rintro _ ⟨k, rfl⟩; exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (hnz k))

/-- The **Demazure–Lusztig polynomial operator**
$\mathcal{T}_i(f) = t s_i(f) + (t - 1) \Delta_i(f)$ on `AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def demazureLusztigOp (t : Rˣ) (i : Fin (n - 1)) :
    AddMonoidAlgebra R (Fin n → ℤ) →ₗ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  (t : R) • (permActLaurent R (transposition i)).toLinearMap + ((t : R) - 1) • lusztigDiff R i
/-- Explicit formula for `demazureLusztigOp t i f`. -/
theorem demazureLusztigOp_apply (t : Rˣ) (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    demazureLusztigOp t i f =
      (t : R) • permActLaurent R (transposition i) f + ((t : R) - 1) • lusztigDiff R i f := (rfl)
@[simp, grind =] theorem demazureLusztigOp_one (t : Rˣ) (i : Fin (n - 1)) :
    demazureLusztigOp t i (1 : AddMonoidAlgebra R (Fin n → ℤ)) = (t : R) • 1 := by
  simp [demazureLusztigOp_apply]
/-- Cleared-denominator formula for $(1 - X^{\alpha_i})\mathcal{T}_i(f)$. -/
theorem one_sub_simpleRoot_mul_demazureLusztigOp (t : Rˣ) (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    (1 - single (simpleRoot i) (1 : R)) * demazureLusztigOp t i f =
      ((t : R) - 1) • f +
        (1 - (t : R) • single (simpleRoot i) (1 : R)) * permActLaurent R (transposition i) f := by
  rw [demazureLusztigOp_apply, mul_add, mul_smul_comm, mul_smul_comm,
    one_sub_simpleRoot_mul_lusztigDiff]
  simp only [Algebra.smul_def, map_sub, map_one]; ring
/-- Cleared-denominator formula for $s_i(\mathcal{T}_i(f))$. -/
theorem one_sub_simpleRoot_mul_permAct_demazureLusztigOp (t : Rˣ) (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    (1 - single (simpleRoot i) (1 : R)) *
        permActLaurent R (transposition i) (demazureLusztigOp t i f) =
      (algebraMap R _ (t : R) - single (simpleRoot i) (1 : R)) * f -
        (((t : R) - 1) • single (simpleRoot i) (1 : R)) *
          permActLaurent R (transposition i) f := by
  rw [demazureLusztigOp_apply, map_add, map_smul, map_smul,
    permActLaurent_transposition_transposition, permAct_lusztigDiff, mul_add, mul_smul_comm,
    mul_smul_comm, mul_left_comm (1 - single (simpleRoot i) (1 : R)),
    one_sub_simpleRoot_mul_lusztigDiff]
  simp only [Algebra.smul_def, map_sub, map_one]; ring
/-- Over every `(R, t)`, `demazureLusztigOp t i f = t • f` if and only if $s_i(f) = f$. -/
theorem demazureLusztigOp_eq_smul_iff (t : Rˣ) (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    demazureLusztigOp t i f = (t : R) • f ↔ permActLaurent R (transposition i) f = f := by
  have key : (1 - single (simpleRoot i) (1 : R)) * (demazureLusztigOp t i f - (t : R) • f) =
      -(1 - (t : R) • single (simpleRoot i) (1 : R)) *
        (f - permActLaurent R (transposition i) f) := by
    rw [mul_sub, one_sub_simpleRoot_mul_demazureLusztigOp]
    simp only [Algebra.smul_def, map_sub, map_one]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ sub_eq_zero.mp <|
    mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) (by rw [key, h, sub_self]; simp)⟩
  rw [h, sub_self, mul_zero, neg_mul, eq_comm, neg_eq_zero] at key
  exact (sub_eq_zero.mp (mul_left_cancel_one_sub_smul_single (simpleRoot_ne_zero i) (t : R)
    (by rw [key, mul_zero]))).symm

variable (R n) in
/-- The subalgebra $R[\mathbb{Z}^n]^{S_n}$ of $S_n$-invariant Laurent polynomials. -/
def symmetricLaurent : Subalgebra R (AddMonoidAlgebra R (Fin n → ℤ)) where
  carrier := {f | ∀ w : Equiv.Perm (Fin n), permActLaurent R w f = f}
  mul_mem' hf hg w := by rw [map_mul, hf w, hg w]
  one_mem' w := map_one _
  add_mem' hf hg w := by rw [map_add, hf w, hg w]
  algebraMap_mem' r w := (permActLaurent R w).commutes r
@[simp, grind =] theorem mem_symmetricLaurent_iff {f : AddMonoidAlgebra R (Fin n → ℤ)} :
    f ∈ symmetricLaurent R n ↔ ∀ w : Equiv.Perm (Fin n), permActLaurent R w f = f := Iff.rfl
/-- A Laurent polynomial is $S_n$-invariant iff it is invariant under every $s_i$. -/
theorem mem_symmetricLaurent_iff_simple {f : AddMonoidAlgebra R (Fin n → ℤ)} :
    f ∈ symmetricLaurent R n ↔
      ∀ i : Fin (n - 1), permActLaurent R (transposition i) f = f := by
  refine ⟨fun hf i ↦ hf (transposition i), fun hf w ↦ ?_⟩
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem n).wordProd_surjective w
  induction ω with
  | nil => simp
  | cons i ω ih => rw [wordProd_cons, permCoxeterSystem_simple, permActLaurent_mul, ih, hf i]
/-- Every $S_n$-invariant Laurent polynomial is annihilated by `lusztigDiff R i`. -/
theorem lusztigDiff_eq_zero_of_mem_symmetric {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : f ∈ symmetricLaurent R n) (i : Fin (n - 1)) : lusztigDiff R i f = 0 :=
  mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) <| by
    rw [one_sub_simpleRoot_mul_lusztigDiff, hf (transposition i), sub_self, mul_zero]
/-- $R[\mathbb{Z}^n]^{S_n}$ is the joint $t$-eigenspace of `demazureLusztigOp t i`. -/
theorem mem_symmetricLaurent_iff_demazureLusztigOp (t : Rˣ) {f : AddMonoidAlgebra R (Fin n → ℤ)} :
    f ∈ symmetricLaurent R n ↔ ∀ i : Fin (n - 1), demazureLusztigOp t i f = (t : R) • f := by
  simp_rw [mem_symmetricLaurent_iff_simple, demazureLusztigOp_eq_smul_iff]

end DemazureSymmetric

namespace AffineGL
section PolyModule
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

private theorem Tw_mul_T_of_not_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬(permCoxeterSystem n).IsRightDescent w i) :
    Tw (R := R) t w * T t i = Tw t (w * (permCoxeterSystem n).simple i) := by
  rw [← ofFinite_Tw, ← ofFinite_T, ← map_mul, FiniteGL.Tw_mul_T_of_not_isRightDescent h,
    ofFinite_Tw]
private theorem Tw_mul_T_of_isRightDescent {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (h : (permCoxeterSystem n).IsRightDescent w i) :
    Tw (R := R) t w * T t i =
      ((t : R) - 1) • Tw t w + (t : R) • Tw t (w * (permCoxeterSystem n).simple i) := by
  rw [← ofFinite_Tw, ← ofFinite_T, ← map_mul, FiniteGL.Tw_mul_T_of_isRightDescent h, map_add,
    map_smul, map_smul, ofFinite_Tw, ofFinite_Tw]
/-- Left multiplication of `oneZero t n` by `T t i` scales by `t`. -/
theorem T_mul_oneZero (i : Fin (n - 1)) : T (R := R) t i * oneZero t n = (t : R) • oneZero t n := by
  rw [oneZero_def, ← ofFinite_T, ← map_mul, FiniteGL.T_mul_oneZero, map_smul]
/-- Right multiplication of `oneZero t n` by `T t i` scales by `t`. -/
theorem oneZero_mul_T (i : Fin (n - 1)) : oneZero (R := R) t n * T t i = (t : R) • oneZero t n := by
  rw [oneZero_def, ← ofFinite_T, ← map_mul, FiniteGL.oneZero_mul_T, map_smul]
/-- Left multiplication of `oneZero t n` by `Tw t w` scales by $t^{\ell(w)}$. -/
theorem Tw_mul_oneZero (w : Equiv.Perm (Fin n)) :
    Tw (R := R) t w * oneZero t n = (t : R) ^ (permCoxeterSystem n).length w • oneZero t n := by
  rw [oneZero_def, ← ofFinite_Tw, ← map_mul, FiniteGL.Tw_mul_oneZero, map_smul]
/-- Right multiplication of `oneZero t n` by `Tw t w` scales by $t^{\ell(w)}$. -/
theorem oneZero_mul_Tw (w : Equiv.Perm (Fin n)) :
    oneZero (R := R) t n * Tw t w = (t : R) ^ (permCoxeterSystem n).length w • oneZero t n := by
  rw [oneZero_def, ← ofFinite_Tw, ← map_mul, FiniteGL.oneZero_mul_Tw, map_smul]
/-- Quasi-idempotence of `oneZero t n` inside `AffineGL R t n`. -/
theorem oneZero_mul_oneZero :
    oneZero (R := R) t n * oneZero t n = FiniteGL.poincarePolyUniv t n • oneZero t n := by
  rw [oneZero_def, ← map_mul, FiniteGL.oneZero_mul_oneZero, map_smul]
/-- Left multiplication of `oneZero t n` by `parabolicSymm t J` scales by `poincarePoly t J`. -/
theorem parabolicSymm_mul_oneZero (J : Set (Fin (n - 1))) :
    parabolicSymm (R := R) t J * oneZero t n = FiniteGL.poincarePoly t J • oneZero t n := by
  rw [parabolicSymm_def, oneZero_def, ← map_mul, FiniteGL.parabolicSymm_mul_oneZero, map_smul]
/-- Parabolic coset factorization of `oneZero t n` inside `AffineGL R t n`. -/
theorem oneZero_eq_sum_mul_parabolicSymm (J : Set (Fin (n - 1)))
    [Fintype {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}] :
    oneZero (R := R) t n =
      (∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
        Tw t u.val) * parabolicSymm t J := by
  rw [oneZero_def, parabolicSymm_def, FiniteGL.oneZero_eq_sum_mul_parabolicSymm J, map_mul, map_sum]
  simp only [ofFinite_Tw]
/-- Expansion of `oneZero t n` as $\sum_{w \in S_n} T_w$. -/
theorem oneZero_eq_sum : oneZero (R := R) t n = ∑ w : Equiv.Perm (Fin n), Tw t w := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [oneZero_def, FiniteGL.oneZero_eq_parabolicSymm_univ, FiniteGL.parabolicSymm_eq_sum, map_sum]
  simp only [ofFinite_Tw]; exact (permCoxeterSystem n).sum_parabolic_univ (Tw t)
/-- Expansion of `parabolicSymm t J` as $\sum_{w \in W_J} T_w$. -/
theorem parabolicSymm_eq_sum (J : Set (Fin (n - 1))) [Fintype ((permCoxeterSystem n).parabolic J)] :
    parabolicSymm (R := R) t J = ∑ w : (permCoxeterSystem n).parabolic J, Tw t w.val := by
  rw [parabolicSymm_def, FiniteGL.parabolicSymm_eq_sum, map_sum]; simp only [ofFinite_Tw]

variable (t) in
/-- The **polynomial projection** sending each PBW vector $X^\mu T_w$ to $t^{\ell(w)} X^\mu$. -/
noncomputable def polyProj : AffineGL R t n →ₗ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  (basisXpowTw t).constr R fun p ↦ (t : R) ^ (permCoxeterSystem n).length p.2 • single p.1 (1 : R)

@[simp, grind =] theorem polyProj_Xpow_mul_Tw (μ : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    polyProj (R := R) t (Xpow t μ * Tw t w) =
      (t : R) ^ (permCoxeterSystem n).length w • single μ (1 : R) := by
  simpa only [polyProj, coe_basisXpowTw] using (basisXpowTw t).constr_basis R _ (μ, w)
@[simp, grind =] theorem polyProj_Xpow (μ : Fin n → ℤ) :
    polyProj (R := R) t (Xpow t μ) = single μ (1 : R) := by
  simpa using polyProj_Xpow_mul_Tw (R := R) (t := t) μ 1
@[simp, grind =] theorem polyProj_ofLaurent (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    polyProj (R := R) t (ofLaurent t f) = f := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ r g _ _ ih =>
    rw [map_add, map_add, ih, ofLaurent_single, map_smul, polyProj_Xpow,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- `polyProj t` is left-linear over `AddMonoidAlgebra R (Fin n → ℤ)` via `ofLaurent t`. -/
theorem polyProj_ofLaurent_mul (f : AddMonoidAlgebra R (Fin n → ℤ)) (h : AffineGL R t n) :
    polyProj t (ofLaurent t f * h) = f * polyProj t h := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add ν r g _ _ ih =>
    have key : polyProj (R := R) t (Xpow t ν * h) = single ν (1 : R) * polyProj t h :=
      LinearMap.congr_fun ((basisXpowTw t).ext
        (f₁ := (polyProj t).comp (LinearMap.mulLeft R (Xpow t ν)))
        (f₂ := (LinearMap.mulLeft R (single ν (1 : R))).comp (polyProj t)) fun ⟨μ, w⟩ ↦ by
        simp [← mul_assoc, Xpow_mul_Xpow, AddMonoidAlgebra.single_mul_single]) h
    rw [map_add, add_mul, map_add, add_mul, ih, ofLaurent_single, smul_mul_assoc, map_smul, key,
      ← smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp, grind =] theorem polyProj_oneZero :
    polyProj (R := R) t (oneZero t n) = FiniteGL.poincarePolyUniv t n • 1 := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [oneZero_eq_sum, map_sum, FiniteGL.poincarePolyUniv_eq_poincarePoly_univ,
    FiniteGL.poincarePoly_eq_sum,
    (permCoxeterSystem n).sum_parabolic_univ (fun w ↦ (t : R) ^ (permCoxeterSystem n).length w),
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simpa [AddMonoidAlgebra.one_def] using polyProj_Xpow_mul_Tw (R := R) (t := t) 0 w

/-- Every element of $\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n)\mathbf{1}_0$ equals
`ofLaurent t (polyProj t h) * oneZero t n`. -/
theorem mul_oneZero_eq_ofLaurent_mul_oneZero (h : AffineGL R t n) :
    h * oneZero t n = ofLaurent t (polyProj t h) * oneZero t n :=
  LinearMap.congr_fun ((basisXpowTw t).ext
    (f₁ := LinearMap.mulRight R (oneZero t n))
    (f₂ := LinearMap.mulRight R (oneZero t n) ∘ₗ (ofLaurent t).toLinearMap ∘ₗ polyProj t)
    fun ⟨μ, w⟩ ↦ by simp [mul_assoc, Tw_mul_oneZero]) h

private theorem laurentCoord_ofLaurent_mul_ofFinite (μ : Fin n → ℤ)
    (f : AddMonoidAlgebra R (Fin n → ℤ)) (x : FiniteGL R t n) :
    laurentCoord t μ (ofLaurent t f * ofFinite t x) = f.coeff μ • x := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add ν r g _ _ ih =>
    rw [map_add, add_mul, map_add, ih, AddMonoidAlgebra.coeff_add, add_apply, add_smul,
      ofLaurent_single, smul_mul_assoc, map_smul, laurentCoord_Xpow_mul_ofFinite,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Right multiplication of `ofLaurent t f` by `oneZero t n` is injective over any `CommRing R`. -/
theorem ofLaurent_mul_oneZero_injective :
    Function.Injective (fun f : AddMonoidAlgebra R (Fin n → ℤ) ↦ ofLaurent t f * oneZero t n) := by
  intro f g h; refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ ?_)
  have hc := congrArg (fun z ↦ (FiniteGL.basisTw t).repr (laurentCoord t μ z) 1) h
  have hone : (FiniteGL.basisTw (R := R) t).repr (FiniteGL.oneZero t n) 1 = 1 :=
    FiniteGL.oneZero_eq_parabolicSymm_univ (t := t) ▸
      FiniteGL.basisTw_repr_parabolicSymm_of_mem (one_mem _)
  simpa only [oneZero_def, laurentCoord_ofLaurent_mul_ofFinite, LinearEquiv.map_smul,
    smul_apply, hone, smul_eq_mul, mul_one] using hc

@[simp, grind =] theorem ofLaurent_mul_oneZero_eq_iff {f g : AddMonoidAlgebra R (Fin n → ℤ)} :
    ofLaurent t f * oneZero t n = ofLaurent t g * oneZero t n ↔ f = g :=
  ofLaurent_mul_oneZero_injective.eq_iff

/-- Left multiplication by `T t i` on `ofLaurent t f * oneZero t n` acts via `demazureLusztigOp`. -/
theorem T_mul_ofLaurent_mul_oneZero (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    T t i * (ofLaurent t f * oneZero t n) =
      ofLaurent t (demazureLusztigOp t i f) * oneZero t n := by
  have hcomm := sub_eq_iff_eq_add.mp (T_mul_ofLaurent_sub (R := R) (t := t) i f)
  rw [← mul_assoc, hcomm, add_mul, mul_assoc, T_mul_oneZero, mul_smul_comm,
    demazureLusztigOp_apply, map_add, map_smul, map_smul, add_mul, smul_mul_assoc,
    smul_mul_assoc, add_comm]

/-- `polyProj t` intertwines left multiplication by `T t i` with `demazureLusztigOp t i`. -/
@[simp, grind =] theorem polyProj_T_mul (i : Fin (n - 1)) (h : AffineGL R t n) :
    polyProj t (T t i * h) = demazureLusztigOp t i (polyProj t h) :=
  ofLaurent_mul_oneZero_injective (t := t) <| by
    dsimp only; rw [← mul_oneZero_eq_ofLaurent_mul_oneZero, mul_assoc,
      mul_oneZero_eq_ofLaurent_mul_oneZero, T_mul_ofLaurent_mul_oneZero]

variable (t n) in
/-- The polynomial submodule $\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n) \mathbf{1}_0$. -/
noncomputable def polySubmodule : Submodule R (AffineGL R t n) :=
  LinearMap.range (LinearMap.mulRight R (oneZero t n))

/-- Every `h * oneZero t n` belongs to `polySubmodule t n`. -/
theorem mul_oneZero_mem_polySubmodule (h : AffineGL R t n) : h * oneZero t n ∈ polySubmodule t n :=
  LinearMap.mem_range.mpr ⟨h, rfl⟩

/-- Membership in `polySubmodule t n` as existence of a Laurent polynomial factor. -/
theorem mem_polySubmodule_iff {x : AffineGL R t n} :
    x ∈ polySubmodule t n ↔
      ∃ f : AddMonoidAlgebra R (Fin n → ℤ), ofLaurent t f * oneZero t n = x :=
  ⟨fun hx ↦ let ⟨h, hh⟩ := LinearMap.mem_range.mp hx
    ⟨polyProj t h, (mul_oneZero_eq_ofLaurent_mul_oneZero h).symm.trans hh⟩,
   fun ⟨f, hf⟩ ↦ hf ▸ mul_oneZero_mem_polySubmodule (ofLaurent t f)⟩

variable (t n) in
/-- `R`-linear isomorphism $\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n)\mathbf{1}_0 \simeq_R
R[\mathbb{Z}^n]$ inverse to $f \mapsto f \mathbf{1}_0$. -/
noncomputable def mulOneZeroEquiv :
    polySubmodule (R := R) t n ≃ₗ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  let φ := LinearMap.mulRight R (oneZero (R := R) t n) ∘ₗ (ofLaurent t).toLinearMap
  ((LinearEquiv.ofInjective φ ofLaurent_mul_oneZero_injective).trans
    (LinearEquiv.ofEq _ _ (by ext x; simp [φ, mem_polySubmodule_iff]))).symm

@[simp, grind =] theorem mulOneZeroEquiv_symm_apply (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    ((mulOneZeroEquiv t n).symm f : AffineGL R t n) = ofLaurent t f * oneZero t n := (rfl)
@[simp, grind =] theorem mulOneZeroEquiv_mul_oneZero (h : AffineGL R t n) :
    mulOneZeroEquiv t n ⟨h * oneZero t n, mul_oneZero_mem_polySubmodule h⟩ = polyProj t h :=
  (mulOneZeroEquiv t n).symm.injective <| Subtype.ext <| by
    rw [LinearEquiv.symm_apply_apply, mulOneZeroEquiv_symm_apply,
      ← mul_oneZero_eq_ofLaurent_mul_oneZero]

/-- `mulOneZeroEquiv t n` sends `ofLaurent t f * oneZero t n` back to `f`. -/
theorem mulOneZeroEquiv_ofLaurent_mul_oneZero (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    mulOneZeroEquiv t n ⟨ofLaurent t f * oneZero t n,
      mul_oneZero_mem_polySubmodule (ofLaurent t f)⟩ = f := by simp

end PolyModule

/-! ### 2. Bernstein's Center Theorem: $Z(\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n)) \cong
R[\mathbb{Z}^n]^{S_n}$ -/

section BernsteinCenter
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

private noncomputable def twLaurentCoeff (t : Rˣ) (w : Equiv.Perm (Fin n)) :
    AffineGL R t n →ₗ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  (basisXpowTw t).constr R fun p : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦
    if p.2 = w then (single p.1 (1 : R) : AddMonoidAlgebra R (Fin n → ℤ)) else 0
private theorem twLaurentCoeff_Xpow_mul_Tw (w v : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    twLaurentCoeff (R := R) t w (Xpow t μ * Tw t v) =
      if v = w then single μ (1 : R) else 0 := by
  simpa only [twLaurentCoeff, coe_basisXpowTw] using (basisXpowTw t).constr_basis R _ (μ, v)
private theorem twLaurentCoeff_ofLaurent_mul (w : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) (x : AffineGL R t n) :
    twLaurentCoeff t w (ofLaurent t f * x) = f * twLaurentCoeff t w x := by
  induction f using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add ν r g _ _ ih =>
    have key : twLaurentCoeff (R := R) t w (Xpow t ν * x) =
        single ν (1 : R) * twLaurentCoeff t w x :=
      LinearMap.congr_fun ((basisXpowTw t).ext
        (f₁ := (twLaurentCoeff t w).comp (LinearMap.mulLeft R (Xpow t ν)))
        (f₂ := (LinearMap.mulLeft R (single ν (1 : R))).comp (twLaurentCoeff t w))
        fun ⟨μ, v⟩ ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_basisXpowTw, ← mul_assoc,
            Xpow_mul_Xpow, twLaurentCoeff_Xpow_mul_Tw]
          split_ifs <;> simp [AddMonoidAlgebra.single_mul_single]) x
    rw [map_add, add_mul, map_add, add_mul, ih, ofLaurent_single, smul_mul_assoc, map_smul, key,
      ← smul_mul_assoc, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
private theorem twLaurentCoeff_ofLaurent_mul_Tw (w v : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    twLaurentCoeff t w (ofLaurent t f * Tw t v) = if v = w then f else 0 := by
  rw [twLaurentCoeff_ofLaurent_mul, show Tw (R := R) t v = Xpow t 0 * Tw t v by simp,
    twLaurentCoeff_Xpow_mul_Tw]
  split_ifs <;> simp [← AddMonoidAlgebra.one_def]
private theorem sum_ofLaurent_twLaurentCoeff_mul_Tw (x : AffineGL R t n) :
    (∑ w : Equiv.Perm (Fin n), ofLaurent t (twLaurentCoeff t w x) * Tw t w) = x := by
  let φ : AffineGL R t n →ₗ[R] AffineGL R t n :=
    ∑ w : Equiv.Perm (Fin n),
      LinearMap.mulRight R (Tw t w) ∘ₗ (ofLaurent t).toLinearMap ∘ₗ twLaurentCoeff t w
  have key : φ = LinearMap.id := (basisXpowTw t).ext fun ⟨μ, v⟩ ↦ by
    simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulRight_apply, coe_basisXpowTw, twLaurentCoeff_Xpow_mul_Tw, LinearMap.id_apply]
    rw [Finset.sum_eq_single v] <;> simp +contextual [eq_comm]
  simpa [φ] using LinearMap.congr_fun key x
private theorem mul_simple_eq_iff (i : Fin (n - 1)) (y u : Equiv.Perm (Fin n)) :
    y * (permCoxeterSystem n).simple i = u ↔ y = u * (permCoxeterSystem n).simple i :=
  ⟨fun h ↦ by rw [← h, simple_mul_simple_cancel_right],
   fun h ↦ by rw [h, simple_mul_simple_cancel_right]⟩
private theorem twLaurentCoeff_mul_T_of_isRightDescent {i : Fin (n - 1)} {u : Equiv.Perm (Fin n)}
    (hu : (permCoxeterSystem n).IsRightDescent u i) (x : AffineGL R t n) :
    twLaurentCoeff t u (x * T t i) =
      ((t : R) - 1) • twLaurentCoeff t u x +
        twLaurentCoeff t (u * (permCoxeterSystem n).simple i) x := by
  refine LinearMap.congr_fun ((basisXpowTw t).ext
    (f₁ := (twLaurentCoeff t u).comp (LinearMap.mulRight R (T t i)))
    (f₂ := ((t : R) - 1) • twLaurentCoeff t u +
      twLaurentCoeff t (u * (permCoxeterSystem n).simple i)) fun ⟨ν, y⟩ ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
    LinearMap.smul_apply, coe_basisXpowTw, mul_assoc]
  by_cases hy : (permCoxeterSystem n).IsRightDescent y i
  · rw [Tw_mul_T_of_isRightDescent hy, mul_add, mul_smul_comm, mul_smul_comm, map_add,
      map_smul, map_smul, twLaurentCoeff_Xpow_mul_Tw, twLaurentCoeff_Xpow_mul_Tw,
      twLaurentCoeff_Xpow_mul_Tw]
    by_cases hyu : y = u
    · subst hyu
      have hne : y * (permCoxeterSystem n).simple i ≠ y := fun h ↦ by
        have := (permCoxeterSystem n).isRightDescent_iff.mp hy; rw [h] at this; omega
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_right hne.symm, smul_zero, add_zero]
    · have hne2 : y * (permCoxeterSystem n).simple i ≠ u := fun h ↦
        ((permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp hy) (h ▸ hu)
      rw [ite_eq_right hyu, ite_eq_right hne2, ite_eq_right ((mul_simple_eq_iff i y u).not.mp hne2),
        smul_zero, smul_zero, add_zero]
  · rw [Tw_mul_T_of_not_isRightDescent hy, twLaurentCoeff_Xpow_mul_Tw,
      twLaurentCoeff_Xpow_mul_Tw, twLaurentCoeff_Xpow_mul_Tw,
      ite_eq_right (fun h : y = u ↦ hy (h ▸ hu)), smul_zero, zero_add]
    simp only [mul_simple_eq_iff]
private theorem twLaurentCoeff_mul_T_of_not_isRightDescent {i : Fin (n - 1)}
    {u : Equiv.Perm (Fin n)} (hu : ¬(permCoxeterSystem n).IsRightDescent u i)
    (x : AffineGL R t n) :
    twLaurentCoeff t u (x * T t i) =
      (t : R) • twLaurentCoeff t (u * (permCoxeterSystem n).simple i) x := by
  refine LinearMap.congr_fun ((basisXpowTw t).ext
    (f₁ := (twLaurentCoeff t u).comp (LinearMap.mulRight R (T t i)))
    (f₂ := (t : R) • twLaurentCoeff t (u * (permCoxeterSystem n).simple i))
    fun ⟨ν, y⟩ ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    coe_basisXpowTw, mul_assoc]
  by_cases hy : (permCoxeterSystem n).IsRightDescent y i
  · rw [Tw_mul_T_of_isRightDescent hy, mul_add, mul_smul_comm, mul_smul_comm, map_add,
      map_smul, map_smul, twLaurentCoeff_Xpow_mul_Tw, twLaurentCoeff_Xpow_mul_Tw,
      twLaurentCoeff_Xpow_mul_Tw, ite_eq_right (fun h : y = u ↦ hu (h ▸ hy)), smul_zero, zero_add]
    simp only [mul_simple_eq_iff]
  · rw [Tw_mul_T_of_not_isRightDescent hy, twLaurentCoeff_Xpow_mul_Tw, twLaurentCoeff_Xpow_mul_Tw]
    have hne1 : y * (permCoxeterSystem n).simple i ≠ u := fun h ↦
      hy <| (permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mpr (h ▸ hu)
    rw [ite_eq_right hne1, ite_eq_right ((mul_simple_eq_iff i y u).not.mp hne1), smul_zero]
private theorem twLaurentCoeff_Tw_mul_Xpow_of_length_le {v u : Equiv.Perm (Fin n)}
    (hlen : (permCoxeterSystem n).length v ≤ (permCoxeterSystem n).length u) (μ : Fin n → ℤ) :
    twLaurentCoeff (R := R) t u (Tw t v * Xpow t μ) =
      if v = u then single (permActWeight v μ) (1 : R) else 0 := by
  induction hk : (permCoxeterSystem n).length v generalizing v u μ with
  | zero =>
    have hv1 : v = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hk; subst hv1
    simpa [Xpow_zero] using twLaurentCoeff_Xpow_mul_Tw (R := R) (t := t) u 1 μ
  | succ k ih =>
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one fun h1 : v = 1 ↦ by
      rw [h1, length_one] at hk; exact Nat.succ_ne_zero k hk.symm
    let v' := v * (permCoxeterSystem n).simple i
    have hv'_len : (permCoxeterSystem n).length v' = k := by
      have hdesc := (permCoxeterSystem n).isRightDescent_iff.mp hi
      change (permCoxeterSystem n).length v' + 1 = (permCoxeterSystem n).length v at hdesc; omega
    have hTv : Tw (R := R) t v = Tw t v' * T t i := by
      have hmul := Tw_mul_T_of_not_isRightDescent (R := R) (t := t)
        ((permCoxeterSystem n).isRightDescent_iff_not_isRightDescent_mul.mp hi)
      rwa [show v * (permCoxeterSystem n).simple i = v' from rfl,
        simple_mul_simple_cancel_right, eq_comm] at hmul
    have hku : k < (permCoxeterSystem n).length u := by omega
    have hlow (g : AddMonoidAlgebra R (Fin n → ℤ)) :
        twLaurentCoeff t u (Tw t v' * ofLaurent t g) = 0 := by
      induction g using AddMonoidAlgebra.induction with
      | zero => simp
      | single_add ν r g' _ _ ihg =>
        rw [map_add, mul_add, map_add, ihg, add_zero, ofLaurent_single, mul_smul_comm, map_smul,
          ih (hv'_len.symm ▸ hku.le) ν hv'_len,
          ite_eq_right (fun heq ↦ by rw [heq] at hv'_len; omega), smul_zero]
    rw [hTv, mul_assoc, sub_eq_iff_eq_add.mp (T_mul_Xpow_sub (R := R) (t := t) i μ), mul_add,
      mul_smul_comm, ← mul_assoc, map_add, map_smul, hlow, smul_zero, zero_add]
    by_cases hui : (permCoxeterSystem n).IsRightDescent u i
    · have hu'_len : k ≤ (permCoxeterSystem n).length (u * (permCoxeterSystem n).simple i) := by
        have := (permCoxeterSystem n).isRightDescent_iff.mp hui; omega
      rw [twLaurentCoeff_mul_T_of_isRightDescent hui, ih (hv'_len.symm ▸ hku.le) _ hv'_len,
        ite_eq_right (fun heq ↦ by rw [heq] at hv'_len; omega), smul_zero, zero_add,
        ih (hv'_len.symm ▸ hu'_len) _ hv'_len]
      have hv'u : (v' = u * (permCoxeterSystem n).simple i) ↔ (v = u) := by
        rw [← mul_simple_eq_iff i v' u, show v' * (permCoxeterSystem n).simple i = v from
          (permCoxeterSystem n).simple_mul_simple_cancel_right i]
      simp only [hv'u]
      split_ifs with hvu
      · rw [← permActWeight_mul, ← permCoxeterSystem_simple,
          show v' * (permCoxeterSystem n).simple i = v by simp [v'], hvu]
      · rfl
    · have hu'_len : k < (permCoxeterSystem n).length (u * (permCoxeterSystem n).simple i) := by
        have := (permCoxeterSystem n).not_isRightDescent_iff.mp hui; omega
      rw [twLaurentCoeff_mul_T_of_not_isRightDescent hui,
        ite_eq_right (fun h : v = u ↦ hui (h ▸ hi)), ih (hv'_len.symm ▸ hu'_len.le) _ hv'_len,
        ite_eq_right (fun heq ↦ by rw [heq] at hv'_len; omega), smul_zero]

/-- Any $S_n$-invariant Laurent polynomial maps under `ofLaurent t` into the center. -/
theorem ofLaurent_mem_center_of_mem_symmetric {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : f ∈ symmetricLaurent R n) : ofLaurent t f ∈ Subring.center (AffineGL R t n) := by
  rw [Subring.mem_center_iff]
  have hT (i : Fin (n - 1)) : Commute (T t i) (ofLaurent t f) := by
    rw [commute_iff_eq, ← sub_eq_zero]
    simpa [hf (transposition i), lusztigDiff_eq_zero_of_mem_symmetric hf i] using
      T_mul_ofLaurent_sub (R := R) (t := t) i f
  have hTw (w : Equiv.Perm (Fin n)) : Commute (Tw t w) (ofLaurent t f) := by
    obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
    rw [Tw_wordProd hω]; refine Commute.list_prod_left _ _ fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hT i
  have hX (μ : Fin n → ℤ) : Commute (Xpow t μ) (ofLaurent t f) := by
    rw [commute_iff_eq, ← ofLaurent_single_one, ← map_mul, ← map_mul, mul_comm]
  exact fun y ↦ LinearMap.congr_fun ((basisXpowTw t).ext
    (f₁ := LinearMap.mulRight R (ofLaurent t f))
    (f₂ := LinearMap.mulLeft R (ofLaurent t f)) fun ⟨μ, w⟩ ↦ by
    dsimp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rw [coe_basisXpowTw]; exact ((hX μ).mul_left (hTw w)).eq) y

/-- **Bernstein's center theorem**: `z ∈ Subring.center (AffineGL R t n)` iff `z` is the image of
an $S_n$-invariant Laurent polynomial under `ofLaurent t`. -/
theorem mem_center_iff {z : AffineGL R t n} :
    z ∈ Subring.center (AffineGL R t n) ↔
      ∃ f ∈ symmetricLaurent R n, z = ofLaurent t f := by
  refine ⟨fun hz ↦ ?_, fun ⟨f, hf, hzf⟩ ↦ hzf ▸ ofLaurent_mem_center_of_mem_symmetric hf⟩
  rw [Subring.mem_center_iff] at hz
  have hvanish : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → twLaurentCoeff t w z = 0 := by
    by_contra hne; push Not at hne; obtain ⟨w₀, hw₀1, hw₀z⟩ := hne; classical
    let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun v ↦ twLaurentCoeff t v z ≠ 0
    have hw₀S : w₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀z⟩
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun v ↦ (permCoxeterSystem n).length v) ⟨w₀, hw₀S⟩
    have hm_ne_one : m ≠ 1 := fun hm1 ↦ hw₀1 <|
      (permCoxeterSystem n).length_eq_zero_iff.mp <| Nat.eq_zero_of_le_zero <| by
        simpa [hm1] using hmax w₀ hw₀S
    obtain ⟨k, hk⟩ : ∃ k : Fin n, m k ≠ k := by
      by_contra hall; push Not at hall; exact hm_ne_one (Equiv.Perm.ext hall)
    let μ : Fin n → ℤ := Pi.single k 1
    have hL : twLaurentCoeff t m (z * Xpow t μ) =
        twLaurentCoeff t m z * single (permActWeight m μ) (1 : R) := by
      conv_lhs => rw [← sum_ofLaurent_twLaurentCoeff_mul_Tw z]
      rw [Finset.sum_mul, map_sum]; simp_rw [mul_assoc, twLaurentCoeff_ofLaurent_mul]
      rw [Finset.sum_eq_single m]
      · rw [twLaurentCoeff_Tw_mul_Xpow_of_length_le le_rfl, ite_eq_left rfl]
      · intro v _ hvm
        by_cases hv0 : twLaurentCoeff t v z = 0
        · rw [hv0, zero_mul]
        · rw [twLaurentCoeff_Tw_mul_Xpow_of_length_le
            (hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)), ite_eq_right hvm, mul_zero]
      · simp
    have hR : twLaurentCoeff t m (Xpow t μ * z) = single μ (1 : R) * twLaurentCoeff t m z := by
      rw [← ofLaurent_single_one, twLaurentCoeff_ofLaurent_mul]
    have heq : (single (permActWeight m μ) (1 : R) - single μ (1 : R)) *
        twLaurentCoeff t m z = 0 := by
      rw [sub_mul, mul_comm _ (twLaurentCoeff t m z), ← hL, ← hR, hz (Xpow t μ), sub_self]
    have hα : permActWeight m μ - μ ≠ 0 := fun h0 ↦ by
      have hk0 := congrFun h0 k
      simp only [μ, permActWeight_single, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hk.symm] at hk0; omega
    have hfac : (1 - single (permActWeight m μ - μ) (1 : R)) * twLaurentCoeff t m z = 0 := by
      have hmul := congrArg (fun y ↦ -single (-μ) (1 : R) * y) heq
      have h1 : -single (-μ) (1 : R) * (single (permActWeight m μ) (1 : R) - single μ (1 : R)) =
          1 - single (permActWeight m μ - μ) (1 : R) := by
        rw [neg_mul, mul_sub, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel,
          ← AddMonoidAlgebra.one_def, neg_sub]; congr 2; abel
      rwa [mul_zero, ← mul_assoc, h1] at hmul
    exact (Finset.mem_filter.mp hmS).2
      (mul_left_cancel_one_sub_single hα (by rw [hfac, mul_zero]))
  let f := twLaurentCoeff t 1 z
  have hzf : z = ofLaurent t f := by
    conv_lhs => rw [← sum_ofLaurent_twLaurentCoeff_mul_Tw z]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))
      (fun w _ hw1 ↦ by rw [hvanish w hw1, map_zero, zero_mul]) (by simp), Tw_one, mul_one]
  refine ⟨f, mem_symmetricLaurent_iff_simple.mpr fun i ↦ ?_, hzf⟩
  have hcomm := T_mul_ofLaurent_sub (R := R) (t := t) i f
  rw [← hzf, hz (T t i), hzf] at hcomm
  have hc := congrArg (twLaurentCoeff t ((permCoxeterSystem n).simple i)) hcomm
  rw [map_sub, map_smul, ← Tw_simple, twLaurentCoeff_ofLaurent_mul_Tw,
    twLaurentCoeff_ofLaurent_mul_Tw,
    show ofLaurent t (lusztigDiff R i f) = ofLaurent t (lusztigDiff R i f) * Tw t 1 by simp,
    twLaurentCoeff_ofLaurent_mul_Tw, ite_eq_left rfl, ite_eq_left rfl,
    ite_eq_right ((permCoxeterSystem n).simple_ne_one i).symm, smul_zero] at hc
  exact (sub_eq_zero.mp hc).symm

/-- Subalgebra formulation of Bernstein's center theorem for `Subalgebra.center R`. -/
theorem mem_subalgebraCenter_iff {z : AffineGL R t n} :
    z ∈ Subalgebra.center R (AffineGL R t n) ↔
      ∃ f ∈ symmetricLaurent R n, z = ofLaurent t f := by
  rw [Subalgebra.mem_center_iff, ← Subring.mem_center_iff, mem_center_iff]

private noncomputable def symmetricToCenter (t : Rˣ) (n : ℕ) :
    symmetricLaurent R n →ₐ[R] Subalgebra.center R (AffineGL R t n) :=
  ((ofLaurent t).comp (symmetricLaurent R n).val).codRestrict
    (Subalgebra.center R
        (AffineGL R t n)) fun f ↦ mem_subalgebraCenter_iff.mpr ⟨f.val, f.property, rfl⟩

variable (t n) in
/-- **Bernstein center algebra isomorphism**:
$Z(\mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n)) \simeq_{R\text{-}\mathrm{alg}}
R[\mathbb{Z}^n]^{S_n}$. -/
noncomputable def centerAlgEquiv :
    Subalgebra.center R (AffineGL R t n) ≃ₐ[R] symmetricLaurent R n :=
  (AlgEquiv.ofBijective (symmetricToCenter (R := R) t n)
    ⟨fun _ _ h ↦ Subtype.ext (ofLaurent_injective (congrArg Subtype.val h)),
     fun z ↦ let ⟨f, hf, hzf⟩ := mem_subalgebraCenter_iff.mp z.property
       ⟨⟨f, hf⟩, Subtype.ext hzf.symm⟩⟩).symm

@[simp, grind =] theorem centerAlgEquiv_symm_apply (f : symmetricLaurent R n) :
    ((centerAlgEquiv t n).symm f : AffineGL R t n) = ofLaurent t f.val := (rfl)
@[simp, grind =] theorem ofLaurent_centerAlgEquiv_apply
    (z : Subalgebra.center R (AffineGL R t n)) :
    ofLaurent t (centerAlgEquiv t n z).val = z.val :=
  congrArg Subtype.val ((centerAlgEquiv t n).symm_apply_apply z)

end BernsteinCenter

/-! ### 3. Satake Isomorphism (Integral Inclusion and Invertible-$P_{S_n}(t)$ Isomorphism) -/

section Satake
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

/-- For every `h : AffineGL R t n` over any `(R, t)`, `polyProj t (oneZero t n * h)` lies in
`symmetricLaurent R n`. -/
theorem polyProj_oneZero_mul_mem_symmetric (h : AffineGL R t n) :
    polyProj t (oneZero t n * h) ∈ symmetricLaurent R n :=
  (mem_symmetricLaurent_iff_demazureLusztigOp t).mpr fun i ↦ by
    rw [← polyProj_T_mul, ← mul_assoc, T_mul_oneZero, smul_mul_assoc, map_smul]

/-- **Unconditional integral Satake inclusion**: for every `h : AffineGL R t n` over an arbitrary
commutative ring `R` and unit `t : Rˣ`, there exists a unique $f \in R[\mathbb{Z}^n]^{S_n}$ such
that $\mathbf{1}_0 h \mathbf{1}_0 = f \mathbf{1}_0$. -/
theorem oneZero_mul_mul_oneZero_mem_symmetric (h : AffineGL R t n) :
    ∃! f : AddMonoidAlgebra R (Fin n → ℤ),
      f ∈ symmetricLaurent R n ∧
        oneZero t n * h * oneZero t n = ofLaurent t f * oneZero t n :=
  ⟨polyProj t (oneZero t n * h),
   ⟨polyProj_oneZero_mul_mem_symmetric h, mul_oneZero_eq_ofLaurent_mul_oneZero (oneZero t n * h)⟩,
   fun _ ⟨_, hg⟩ ↦ ofLaurent_mul_oneZero_injective
     (hg.symm.trans (mul_oneZero_eq_ofLaurent_mul_oneZero (oneZero t n * h)))⟩

/-- Two-sided symmetrization of $f \in R[\mathbb{Z}^n]^{S_n}$ yields
$P_{S_n}(t) \cdot f\mathbf{1}_0$. -/
theorem oneZero_mul_ofLaurent_mul_oneZero_of_mem_symmetric {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : f ∈ symmetricLaurent R n) :
    oneZero t n * ofLaurent t f * oneZero t n =
      FiniteGL.poincarePolyUniv t n • (ofLaurent t f * oneZero t n) := by
  rw [Subring.mem_center_iff.mp (ofLaurent_mem_center_of_mem_symmetric (t := t) hf) (oneZero t n),
    mul_assoc, oneZero_mul_oneZero, mul_smul_comm]

/-- **Satake surjectivity when $P_{S_n}(t) \in R^\times$**: every $f \mathbf{1}_0$ with
$f \in R[\mathbb{Z}^n]^{S_n}$ lies in $\mathbf{1}_0 \mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n)
\mathbf{1}_0$. -/
theorem exists_oneZero_mul_mul_oneZero_of_isUnit
    (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) {f : AddMonoidAlgebra R (Fin n → ℤ)}
    (hf : f ∈ symmetricLaurent R n) :
    ofLaurent t f * oneZero t n =
      oneZero t n * ((↑hu.unit⁻¹ : R) • ofLaurent t f) * oneZero t n := by
  rw [mul_smul_comm, smul_mul_assoc, oneZero_mul_ofLaurent_mul_oneZero_of_mem_symmetric hf,
    smul_smul, show (↑hu.unit⁻¹ : R) * FiniteGL.poincarePolyUniv t n = 1 by simp, one_smul]

variable (t n) in
/-- Normalized spherical idempotent $e_0 = P_{S_n}(t)^{-1} \mathbf{1}_0$ when $P_{S_n}(t)$ is a
unit in `R`. -/
noncomputable def satakeIdempotent (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    AffineGL R t n := (↑hu.unit⁻¹ : R) • oneZero t n

/-- Definitional formula for `satakeIdempotent`. -/
theorem satakeIdempotent_def (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    satakeIdempotent t n hu = (↑hu.unit⁻¹ : R) • oneZero t n := (rfl)

/-- `satakeIdempotent t n hu` is an idempotent element of `AffineGL R t n`. -/
@[simp, grind =] theorem satakeIdempotent_mul_self
    (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    satakeIdempotent t n hu * satakeIdempotent t n hu = satakeIdempotent t n hu := by
  rw [satakeIdempotent_def, smul_mul_smul_comm, oneZero_mul_oneZero, smul_smul, mul_assoc,
    show (↑hu.unit⁻¹ : R) * FiniteGL.poincarePolyUniv t n = 1 by simp, mul_one]

@[simp, grind =] theorem polyProj_satakeIdempotent (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    polyProj t (satakeIdempotent t n hu) = 1 := by
  rw [satakeIdempotent_def, map_smul, polyProj_oneZero, smul_smul,
    show (↑hu.unit⁻¹ : R) * FiniteGL.poincarePolyUniv t n = 1 by simp, one_smul]

/-- `satakeIdempotent t n hu` is an idempotent element in the sense of `IsIdempotentElem`. -/
theorem isIdempotentElem_satakeIdempotent (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    IsIdempotentElem (satakeIdempotent t n hu) :=
  satakeIdempotent_mul_self hu

private noncomputable def symmetricToSpherical (t : Rˣ) (n : ℕ)
    (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    symmetricLaurent R n →ₐ[R]
      (isIdempotentElem_satakeIdempotent (R := R) (t := t) (n := n) hu).Corner where
  toFun f := ⟨ofLaurent t f.val * satakeIdempotent t n hu,
    (Subsemigroup.mem_corner_iff (isIdempotentElem_satakeIdempotent hu)).mpr ⟨by
      have hc := Subring.mem_center_iff.mp
        (ofLaurent_mem_center_of_mem_symmetric (t := t) f.property) (satakeIdempotent t n hu)
      rw [← mul_assoc, hc, mul_assoc, satakeIdempotent_mul_self],
      by rw [mul_assoc, satakeIdempotent_mul_self]⟩⟩
  map_one' := Subtype.ext (by simp [IsIdempotentElem.Corner.val_one])
  map_mul' f g := Subtype.ext <| by
    have hc := Subring.mem_center_iff.mp (ofLaurent_mem_center_of_mem_symmetric (t := t) g.property)
      (satakeIdempotent t n hu)
    simp only [Subalgebra.coe_mul, map_mul]
    calc (ofLaurent t f.val * ofLaurent t g.val) * satakeIdempotent t n hu
        = ofLaurent t f.val * ((ofLaurent t g.val * satakeIdempotent t n hu) *
            satakeIdempotent t n hu) := by rw [mul_assoc, mul_assoc, satakeIdempotent_mul_self]
      _ = (ofLaurent t f.val * satakeIdempotent t n hu) *
            (ofLaurent t g.val * satakeIdempotent t n hu) := by
          nth_rw 1 [← hc]; simp only [mul_assoc]
  map_zero' := Subtype.ext (by simp [IsIdempotentElem.Corner.val_zero])
  map_add' _ _ := Subtype.ext (by change _ = _ + _; simp [add_mul])
  commutes' _ := Subtype.ext (by
    simp [IsIdempotentElem.Corner.val_algebraMap, Algebra.smul_def])

variable (t n) in
/-- **The Satake isomorphism** for $\mathrm{GL}_n$: when $P_{S_n}(t) \in R^\times$,
$e_0 \mathcal{H}_t^{\mathrm{aff}}(\mathrm{GL}_n) e_0 \simeq_{R\text{-}\mathrm{alg}}
R[\mathbb{Z}^n]^{S_n}$. -/
noncomputable def satakeAlgEquiv (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) :
    (isIdempotentElem_satakeIdempotent (R := R) (t := t) (n := n) hu).Corner ≃ₐ[R]
      symmetricLaurent R n :=
  (AlgEquiv.ofBijective (symmetricToSpherical t n hu)
    ⟨fun f g h ↦ Subtype.ext <| by
       have hval : ofLaurent t f.val * satakeIdempotent t n hu =
           ofLaurent t g.val * satakeIdempotent t n hu := congrArg Subtype.val h
       simpa [polyProj_ofLaurent_mul] using congrArg (polyProj t) hval,
     fun x ↦ by
       set y : AffineGL R t n := x.val
       have hx_mem : polyProj t y ∈ symmetricLaurent R n := by
         have hmul : satakeIdempotent t n hu * y = y :=
           (isIdempotentElem_satakeIdempotent hu).mul_corner_val x
         rw [← hmul, satakeIdempotent_def, smul_mul_assoc, map_smul]
         exact Subalgebra.smul_mem _ (polyProj_oneZero_mul_mem_symmetric y) _
       refine ⟨⟨polyProj t y, hx_mem⟩, Subtype.ext ?_⟩
       change ofLaurent t (polyProj t y) * satakeIdempotent t n hu = y
       have hmul : y * satakeIdempotent t n hu = y :=
         (isIdempotentElem_satakeIdempotent hu).corner_val_mul x
       rw [satakeIdempotent_def, mul_smul_comm, ← mul_oneZero_eq_ofLaurent_mul_oneZero,
         ← mul_smul_comm, ← satakeIdempotent_def, hmul]⟩).symm

@[simp, grind =] theorem satakeAlgEquiv_symm_apply
    (hu : IsUnit (FiniteGL.poincarePolyUniv t n)) (f : symmetricLaurent R n) :
    ((satakeAlgEquiv t n hu).symm f).val =
      ofLaurent t f.val * satakeIdempotent t n hu := (rfl)
@[simp, grind =] theorem coe_satakeAlgEquiv_apply
    (hu : IsUnit (FiniteGL.poincarePolyUniv t n))
    (x : (isIdempotentElem_satakeIdempotent (R := R) (t := t) (n := n) hu).Corner) :
    (satakeAlgEquiv t n hu x : AddMonoidAlgebra R (Fin n → ℤ)) = polyProj t x.val := by
  have hx := congrArg (fun y : (isIdempotentElem_satakeIdempotent hu).Corner ↦ polyProj t y.val)
    ((satakeAlgEquiv t n hu).symm_apply_apply x)
  rwa [satakeAlgEquiv_symm_apply, polyProj_ofLaurent_mul, polyProj_satakeIdempotent, mul_one] at hx

/-- The spherical Hecke algebra `(isIdempotentElem_satakeIdempotent hu).Corner` is commutative. -/
noncomputable instance instCommRingSatakeCorner
    {hu : IsUnit (FiniteGL.poincarePolyUniv t n)} :
    CommRing (isIdempotentElem_satakeIdempotent (R := R) (t := t) (n := n) hu).Corner :=
  { instRingCorner (satakeIdempotent t n hu) (isIdempotentElem_satakeIdempotent hu) with
    mul_comm := fun x y ↦ (satakeAlgEquiv t n hu).injective (by simp [mul_comm]) }

end Satake

end AffineGL

/-! ### 4. Affine-Hecke Hall–Littlewood Polynomials and Exact Bridge to `TauCeti.hallLittlewoodP` -/

section StabilizerAndPoincare
variable {R : Type*} [CommRing R]

/-- `TauCeti.levelParabolicSet μ` coincides with the set of simple roots orthogonal to `μ`. -/
theorem levelParabolicSet_eq_setOf_weightDot {n : ℕ} (μ : Fin n → ℤ) :
    levelParabolicSet μ = {i | weightDot μ (simpleRoot i) = 0} := by
  ext i; simp [mem_levelParabolicSet, sub_eq_zero]

/-- For antitone `μ : Fin n → ℤ`, `(permCoxeterSystem n).parabolic (levelParabolicSet μ)` is the
stabilizer of `μ` in $S_n$. -/
theorem mem_parabolic_levelParabolicSet_iff {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ)
    {w : Equiv.Perm (Fin n)} :
    w ∈ (permCoxeterSystem n).parabolic (levelParabolicSet μ) ↔ permActWeight w μ = μ := by
  rw [levelParabolicSet_eq_setOf_weightDot,
    ← permActWeight_eq_self_iff_mem_parabolic_of_antitone hμ]

namespace FiniteGL

private theorem sum_pow_permCoxeterSystem_length (q : R) (n : ℕ) :
    (∑ w : Equiv.Perm (Fin n), q ^ (permCoxeterSystem n).length w) =
      QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp [QAnalogue.qFactorial_zero]
  | succ n ih =>
    cases n with
    | zero => simp [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, QAnalogue.qInt_def]
    | succ n =>
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
      have hsymm (i : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
          Equiv.Perm.decomposeFin'.symm (i, σ) = Equiv.Perm.decomposeFin'Symm i σ := rfl
      simp_rw [hsymm, Equiv.Perm.permCoxeterSystem_length_decomposeFin'Symm, pow_add,
        ← Finset.mul_sum, ih, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ q ^ k) (n + 2),
        QAnalogue.qFactorial_succ, QAnalogue.qInt_def, mul_comm]

/-- `FiniteGL.poincarePolyUniv t n` equals `QAnalogue.qFactorial (t : R) n`. -/
theorem poincarePolyUniv_eq_qFactorial (t : Rˣ) (n : ℕ) :
    poincarePolyUniv t n = QAnalogue.qFactorial (t : R) n := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [poincarePolyUniv_eq_poincarePoly_univ, poincarePoly_eq_sum,
    (permCoxeterSystem n).sum_parabolic_univ (fun w ↦ (t : R) ^ (permCoxeterSystem n).length w),
    sum_pow_permCoxeterSystem_length]

private def fiberPermApply {n M : ℕ} {lam : Fin n → ℕ} (hM : ∀ i, lam i < M)
    (f : ∀ k : Fin M, Equiv.Perm {i : Fin n // lam i = k}) (i : Fin n) : Fin n :=
  (f ⟨lam i, hM i⟩ ⟨i, rfl⟩).val
private theorem fiberPermApply_eq {n M : ℕ} {lam : Fin n → ℕ} (hM : ∀ i, lam i < M)
    (f : ∀ k : Fin M, Equiv.Perm {i : Fin n // lam i = k}) (k : Fin M)
    (x : {i : Fin n // lam i = k}) : fiberPermApply hM f x.val = (f k x).val := by
  rcases x with ⟨i, hi⟩; cases (Fin.ext hi : (⟨lam i, hM i⟩ : Fin M) = k); rfl
private noncomputable def stabParabolicEquiv {n M : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam)
    (hM : ∀ i, lam i < M) :
    (permCoxeterSystem n).parabolic (levelParabolicSet (fun i ↦ (lam i : ℤ))) ≃
      ∀ k : Fin M, Equiv.Perm {i : Fin n // lam i = k} where
  toFun u k :=
    have hinv (i : Fin n) : lam (u.val⁻¹ i) = lam i := Int.ofNat.inj <| by
      simpa [permActWeight_apply] using congrFun
        ((mem_parabolic_levelParabolicSet_iff (fun _ _ h ↦ Int.ofNat_le.mpr
            (hlam h))).mp u.property) i
    have hu (i : Fin n) : lam (u.val i) = lam i := by simpa using (hinv (u.val i)).symm
    { toFun := fun i ↦ ⟨u.val i.val, (hu i.val).trans i.property⟩
      invFun := fun i ↦ ⟨u.val⁻¹ i.val, (hinv i.val).trans i.property⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  invFun f :=
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fiberPermApply hM f
        invFun := fiberPermApply hM (fun k ↦ (f k).symm)
        left_inv := fun i ↦ by
          change fiberPermApply hM (fun k ↦ (f k).symm) (f ⟨lam i, hM i⟩ ⟨i, rfl⟩).val = i
          rw [fiberPermApply_eq]; simp
        right_inv := fun i ↦ by
          change fiberPermApply hM f ((f ⟨lam i, hM i⟩).symm ⟨i, rfl⟩).val = i
          rw [fiberPermApply_eq]; simp }
    ⟨σ, (mem_parabolic_levelParabolicSet_iff (fun _ _ h ↦ Int.ofNat_le.mpr (hlam h))).mpr <| by
      ext i; simp [permActWeight_apply, show σ⁻¹ i = ((f ⟨lam i, hM i⟩).symm ⟨i, rfl⟩).val from rfl,
        ((f ⟨lam i, hM i⟩).symm ⟨i, rfl⟩).property]⟩
  left_inv _ := Subtype.ext (Equiv.Perm.ext fun _ ↦ rfl)
  right_inv f := funext fun k ↦ Equiv.Perm.ext fun x ↦ Subtype.ext (fiberPermApply_eq hM f k x)
private theorem length_stabParabolicEquiv_symm {n M : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam)
    (hM : ∀ i, lam i < M) (f : ∀ k : Fin M, Equiv.Perm {i : Fin n // lam i = k}) :
    (permCoxeterSystem n).length ((stabParabolicEquiv lam hlam hM).symm f).val =
      ∑ k : Fin M, (Finset.univ.filter fun p : {i : Fin n // lam i = k} ×
        {i : Fin n // lam i = k} ↦ p.1 < p.2 ∧ f k p.2 < f k p.1).card := by
  set σ := ((stabParabolicEquiv lam hlam hM).symm f).val
  have hσ_eq (i : Fin n) : σ i = fiberPermApply hM f i := rfl
  have hσ_lam (i : Fin n) : lam (σ i) = lam i := (f ⟨lam i, hM i⟩ ⟨i, rfl⟩).property
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin n × Fin n ↦ (⟨lam p.1, hM p.1⟩ : Fin M)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2_eq {a b : Fin n} (h12 : a < b) (h21 : σ b < σ a) (h1 : lam a = k) : lam b = k := by
    have := hlam h12.le; have := hσ_lam a ▸ hσ_lam b ▸ hlam h21.le; omega
  refine Finset.card_bij
    (fun p hp ↦
      have hp' := Finset.mem_filter.mp hp; have hp1 := (Finset.mem_filter.mp hp'.1).2
      (⟨p.1, congrArg Fin.val hp'.2⟩, ⟨p.2, h2_eq hp1.1 hp1.2 (congrArg Fin.val hp'.2)⟩))
    (fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp; have hp1 := (Finset.mem_filter.mp hp'.1).2
      have h1 : lam p.1 = k := congrArg Fin.val hp'.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.1, ?_⟩
      rw [← Subtype.coe_lt_coe, ← fiberPermApply_eq hM f k ⟨p.2, h2_eq hp1.1 hp1.2 h1⟩,
        ← fiberPermApply_eq hM f k ⟨p.1, h1⟩, ← hσ_eq, ← hσ_eq]; exact hp1.2)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)))
    (fun q hq ↦ by
      have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨(q.1.val, q.2.val), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hq'.1, ?_⟩, Fin.ext q.1.property⟩,
        Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
      rw [hσ_eq, hσ_eq, fiberPermApply_eq hM f k q.2, fiberPermApply_eq hM f k q.1]; exact hq'.2)

/-- For antitone `lam : Fin n → ℕ`, `poincarePoly t (levelParabolicSet ↑lam)` equals
`TauCeti.hlMultiplicity` of `YoungDiagram.ofRowLensFin lam hlam`. -/
theorem poincarePoly_levelParabolicSet_eq_hlMultiplicity (t : Rˣ) {n : ℕ}
    (lam : Fin n → ℕ) (hlam : Antitone lam) :
    poincarePoly t (levelParabolicSet (fun i ↦ (lam i : ℤ))) =
      TauCeti.hlMultiplicity R n (YoungDiagram.ofRowLensFin lam hlam) (t : R) := by
  classical
  let μ := YoungDiagram.ofRowLensFin lam hlam; let M := μ.rowLen 0 + 1
  have hM (i : Fin n) : lam i < M := Nat.lt_succ_of_le
    (YoungDiagram.rowLen_ofRowLensFin lam hlam i ▸ μ.rowLen_anti 0 i (Nat.zero_le _))
  let _ := Fintype.ofFinite
    ((permCoxeterSystem n).parabolic (levelParabolicSet (fun i ↦ (lam i : ℤ))))
  rw [poincarePoly_eq_sum, ← Equiv.sum_comp (stabParabolicEquiv lam hlam hM).symm]
  simp_rw [length_stabParabolicEquiv_symm, ← Finset.prod_pow_eq_pow_sum]
  have hps := (Finset.prod_univ_sum
    (t := fun k : Fin M ↦ (Finset.univ : Finset (Equiv.Perm {i : Fin n // lam i = k})))
    (f := fun k g ↦ (t : R) ^ (Finset.univ.filter fun p : {i : Fin n // lam i = k} ×
      {i : Fin n // lam i = k} ↦ p.1 < p.2 ∧ g p.2 < g p.1).card)).symm
  rw [Fintype.piFinset_univ] at hps; rw [hps]
  have hblock (k : Fin M) :
      (∑ g : Equiv.Perm {i : Fin n // lam i = k}, (t : R) ^ (Finset.univ.filter fun p :
        {i : Fin n // lam i = k} × {i : Fin n // lam i = k} ↦ p.1 < p.2 ∧ g p.2 < g p.1).card) =
      QAnalogue.qFactorial (t : R) (TauCeti.hlPartMult n μ k) := by
    have hcard : (Finset.univ.filter fun i : Fin n ↦ lam i = k).card =
        TauCeti.hlPartMult n μ k := by rw [TauCeti.hlPartMult_def]; congr 1; ext i; simp [μ]
    let m := TauCeti.hlPartMult n μ k
    let e : Fin m ≃o {i : Fin n // lam i = k} :=
      Fintype.orderIsoFinOfCardEq _ ((Fintype.card_subtype _).trans hcard)
    let _ := Fintype.ofFinite ((permCoxeterSystem m).parabolic Set.univ)
    rw [← poincarePolyUniv_eq_qFactorial t m, poincarePolyUniv_eq_poincarePoly_univ,
      poincarePoly_eq_sum,
      (permCoxeterSystem m).sum_parabolic_univ (fun w ↦ (t : R) ^ (permCoxeterSystem m).length w)]
    refine Fintype.sum_equiv (Equiv.permCongr e.toEquiv).symm _ _ fun g ↦ congrArg ((t : R) ^ ·) ?_
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
    refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm.strictMono
        (Finset.mem_filter.mp hp).2.1, by
          simpa [Equiv.permCongr_symm_apply] using e.symm.strictMono (Finset.mem_filter.mp hp).2.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (e.symm.injective (congrArg Prod.fst h))
        (e.symm.injective (congrArg Prod.snd h)))
      (fun q hq ↦ ⟨(e q.1, e q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        e.strictMono (Finset.mem_filter.mp hq).2.1, by
          have h1 : (Equiv.permCongr e.toEquiv).symm g q.2 <
              (Equiv.permCongr e.toEquiv).symm g q.1 := (Finset.mem_filter.mp hq).2.2
          simpa [Equiv.permCongr_symm_apply] using e.strictMono h1⟩, by simp⟩)
  simp_rw [hblock]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ QAnalogue.qFactorial (t : R) (TauCeti.hlPartMult n μ k))
      M, ← TauCeti.hlMultiplicity_def]

end FiniteGL
end StabilizerAndPoincare

section HallLittlewoodBridge
open AddMonoidAlgebra (single)
open Finset

/-- Canonical `R`-algebra embedding of `MvPolynomial (Fin n) R` into
`AddMonoidAlgebra R (Fin n → ℤ)`. -/
noncomputable def mvToLaurent (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] AddMonoidAlgebra R (Fin n → ℤ) :=
  MvPolynomial.aeval fun i : Fin n ↦ single (Pi.single i 1) (1 : R)
@[simp, grind =] theorem mvToLaurent_X {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    mvToLaurent R n (MvPolynomial.X i) = single (Pi.single i 1) (1 : R) := MvPolynomial.aeval_X _ i

/-- `mvToLaurent` maps constant polynomials via `algebraMap`. -/
theorem mvToLaurent_C {R : Type*} [CommRing R] {n : ℕ} (r : R) :
    mvToLaurent R n (MvPolynomial.C r) = algebraMap R (AddMonoidAlgebra R (Fin n → ℤ)) r :=
  MvPolynomial.aeval_C _ r

/-- `mvToLaurent` commutes with `AddMonoidAlgebra.mapRingHom` and `MvPolynomial.map`. -/
theorem mapRingHom_mvToLaurent {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (p : MvPolynomial (Fin n) R) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (mvToLaurent R n p) =
      mvToLaurent S n (MvPolynomial.map φ p) := by
  have h : (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ).comp (mvToLaurent R n).toRingHom =
      (mvToLaurent S n).toRingHom.comp (MvPolynomial.map φ) :=
    MvPolynomial.ringHom_ext (fun r ↦ by
      simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single])
      (fun i ↦ by simp)
  exact RingHom.congr_fun h p
/-- `mvToLaurent` intertwines `MvPolynomial.rename w` with `permActLaurent R w`. -/
theorem permActLaurent_mvToLaurent {R : Type*} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    permActLaurent R w (mvToLaurent R n p) = mvToLaurent R n (MvPolynomial.rename w p) := by
  have h : AlgHom.comp (permActLaurent R w) (mvToLaurent R n) =
      AlgHom.comp (mvToLaurent R n) (MvPolynomial.rename w) := by ext i; simp
  exact AlgHom.congr_fun h p
private theorem mvToLaurent_prod_X_pow {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    mvToLaurent R n (∏ i : Fin n, (MvPolynomial.X i) ^ α i) =
      single (fun i ↦ (α i : ℤ)) (1 : R) := by
  have h1 (i : Fin n) (m : ℕ) : (single (Pi.single i 1 : Fin n → ℤ) (1 : R)) ^ m =
      single (Pi.single i (m : ℤ)) 1 := by
    induction m <;> simp [pow_succ, *, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single,
      ← Pi.single_add]
  have h2 (s : Finset (Fin n)) : (∏ i ∈ s, single (Pi.single i (α i : ℤ)) (1 : R)) =
      single (∑ i ∈ s, Pi.single i (α i : ℤ)) 1 := by
    induction s using Finset.cons_induction <;>
      simp [*, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single]
  simp_rw [map_prod, map_pow, mvToLaurent_X, h1, h2]; congr 1; ext k
  simp [Finset.sum_apply, Pi.single_apply]
private theorem mul_left_cancel_mvToLaurent_alternant {R : Type*} [CommRing R] {n : ℕ}
    {f g : AddMonoidAlgebra R (Fin n → ℤ)}
    (h : mvToLaurent R n (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) * f =
      mvToLaurent R n (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) * g) :
    f = g := by
  rw [TauCeti.alternant_staircase_eq_prod, map_prod] at h
  have hfac {i j : Fin n} (hij : i < j) {x y : AddMonoidAlgebra R (Fin n → ℤ)}
      (hxy : mvToLaurent R n (MvPolynomial.X i - MvPolynomial.X j) * x =
        mvToLaurent R n (MvPolynomial.X i - MvPolynomial.X j) * y) : x = y := by
    let ei : Fin n → ℤ := Pi.single i 1; let ej : Fin n → ℤ := Pi.single j 1
    have hsub : mvToLaurent R n (MvPolynomial.X i - MvPolynomial.X j) =
        single ei (1 : R) * (1 - single (ej - ei) (1 : R)) := by
      rw [map_sub, mvToLaurent_X, mvToLaurent_X, mul_sub, mul_one,
        AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel]
    rw [hsub, mul_assoc, mul_assoc] at hxy
    have hxy' := congrArg (fun z ↦ single (-ei) (1 : R) * z) hxy
    have hu : single (-ei) (1 : R) * single ei (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel, AddMonoidAlgebra.one_def]
    change single (-ei) (1 : R) * (single ei (1 : R) * ((1 - single (ej - ei) (1 : R)) * x)) =
      single (-ei) (1 : R) * (single ei (1 : R) * ((1 - single (ej - ei) (1 : R)) * y)) at hxy'
    rw [← mul_assoc, hu, one_mul, ← mul_assoc, hu, one_mul] at hxy'
    exact mul_left_cancel_one_sub_single
      (fun h0 ↦ by have hj := congrFun h0 j; simp [ei, ej, Pi.single_eq_of_ne hij.ne.symm] at hj)
      hxy'
  have hprod_cancel {ι : Type} (s : Finset ι) (F : ι → AddMonoidAlgebra R (Fin n → ℤ))
      (hF : ∀ a ∈ s, ∀ {x y : AddMonoidAlgebra R (Fin n → ℤ)}, F a * x = F a * y → x = y) :
      ∀ {x y : AddMonoidAlgebra R (Fin n → ℤ)}, (∏ a ∈ s, F a) * x = (∏ a ∈ s, F a) * y → x = y :=
    by
      induction s using Finset.cons_induction with
      | empty => intro x y hxy; simpa using hxy
      | cons a s _ ih =>
        intro x y hxy; rw [Finset.prod_cons, mul_assoc, mul_assoc] at hxy
        exact ih (fun b hb ↦ hF b (Finset.mem_cons_of_mem hb))
          (hF a (Finset.mem_cons_self a s) hxy)
  refine hprod_cancel Finset.univ _ (fun i _ {x y} hxy ↦ ?_) h
  rw [map_prod] at hxy; exact hprod_cancel (Ioi i) _ (fun j hj ↦ hfac (mem_Ioi.mp hj)) hxy

namespace AffineGL
section HLDefs
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}
variable (t) in
/-- **Affine-Hecke Hall–Littlewood Laurent polynomial** $P_\mu(X; t) \in R[\mathbb{Z}^n]$ attached
to $\mu \in \mathbb{Z}^n$, defined via the minimal parabolic coset sum. -/
noncomputable def hallLittlewoodLaurent (μ : Fin n → ℤ) : AddMonoidAlgebra R (Fin n → ℤ) :=
  let _ := Fintype.ofFinite
    {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) u}
  polyProj t ((∑ u : {u : Equiv.Perm (Fin n) //
    (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) u}, Tw t u.val) * Xpow t μ)
/-- Expansion of `hallLittlewoodLaurent` over any `Fintype` instance on minimal coset reps. -/
theorem hallLittlewoodLaurent_eq_polyProj (μ : Fin n → ℤ)
    [Fintype {u : Equiv.Perm (Fin n) //
      (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) u}] :
    hallLittlewoodLaurent (R := R) t μ =
      polyProj t ((∑ u : {u : Equiv.Perm (Fin n) //
        (permCoxeterSystem n).IsMinimalCosetRep
            (levelParabolicSet μ) u}, Tw t u.val) * Xpow t μ) := by
  rw [hallLittlewoodLaurent, Subsingleton.elim (Fintype.ofFinite _) (inferInstance : Fintype _)]
/-- **Defining Satake identity**: for antitone $\mu \in \mathbb{Z}^n$,
$P_{W_\mu}(t) \cdot P_\mu(X; t) \mathbf{1}_0 = \mathbf{1}_0 X^\mu \mathbf{1}_0$. -/
theorem poincarePoly_smul_hallLittlewoodLaurent_mul_oneZero (μ : Fin n → ℤ) (hμ : Antitone μ) :
    FiniteGL.poincarePoly t (levelParabolicSet μ) •
        (ofLaurent t (hallLittlewoodLaurent t μ) * oneZero t n) =
      oneZero t n * Xpow t μ * oneZero t n := by
  let J := levelParabolicSet μ
  let _ := Fintype.ofFinite {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u}
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  have hcomm : parabolicSymm (R := R) t J * Xpow t μ = Xpow t μ * parabolicSymm t J := by
    rw [parabolicSymm_eq_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦
      Tw_mul_Xpow_of_antitone hμ ((mem_parabolic_levelParabolicSet_iff hμ).mp w.property)
  set S := ∑ u : {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep J u},
    Tw (R := R) t u.val
  calc FiniteGL.poincarePoly t J • (ofLaurent t (hallLittlewoodLaurent t μ) * oneZero t n)
      = (S * Xpow t μ) * (parabolicSymm t J * oneZero t n) := by
          rw [hallLittlewoodLaurent_eq_polyProj, ← mul_oneZero_eq_ofLaurent_mul_oneZero,
            parabolicSymm_mul_oneZero, mul_smul_comm]
    _ = (S * parabolicSymm t J) * Xpow t μ * oneZero t n := by
          rw [mul_assoc S, ← mul_assoc (Xpow t μ), ← hcomm]; simp only [mul_assoc]
    _ = oneZero t n * Xpow t μ * oneZero t n := by rw [← oneZero_eq_sum_mul_parabolicSymm J]
/-- Equivalent polynomial-projection form of the Satake identity for `hallLittlewoodLaurent`. -/
theorem poincarePoly_smul_hallLittlewoodLaurent_eq_polyProj (μ : Fin n → ℤ) (hμ : Antitone μ) :
    FiniteGL.poincarePoly t (levelParabolicSet μ) • hallLittlewoodLaurent t μ =
      polyProj t (oneZero t n * Xpow t μ) :=
  ofLaurent_mul_oneZero_injective (t := t) <| by
    dsimp only; rw [map_smul, smul_mul_assoc,
      poincarePoly_smul_hallLittlewoodLaurent_mul_oneZero μ hμ,
      ← mul_oneZero_eq_ofLaurent_mul_oneZero]
/-- **Determinant shift property** of `hallLittlewoodLaurent`. -/
theorem hallLittlewoodLaurent_add_const (μ : Fin n → ℤ) (k : ℤ) :
    hallLittlewoodLaurent t (fun i ↦ μ i + k) =
      single (fun _ ↦ k) (1 : R) * hallLittlewoodLaurent t μ := by
  have hstab : levelParabolicSet (fun i ↦ μ i + k) = levelParabolicSet μ := by
    ext i; simp [mem_levelParabolicSet]
  let _ := Fintype.ofFinite
    {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) u}
  have hc_symm : single (fun _ : Fin n ↦ k) (1 : R) ∈ symmetricLaurent R n := fun w ↦ by
    simp [show permActWeight w (fun _ : Fin n ↦ k) = fun _ ↦ k by ext; simp]
  have hc_cent := Subring.mem_center_iff.mp (ofLaurent_mem_center_of_mem_symmetric (t := t) hc_symm)
  have hX : Xpow (R := R) t (fun i ↦ μ i + k) = Xpow t μ * ofLaurent t (single (fun _ ↦ k) 1) := by
    rw [ofLaurent_single_one, ← Xpow_add]; rfl
  let _ : Fintype {u : Equiv.Perm (Fin n) //
      (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet (fun i ↦ μ i + k)) u} :=
    hstab ▸ inferInstance
  rw [hallLittlewoodLaurent_eq_polyProj, hallLittlewoodLaurent_eq_polyProj, hX, ← mul_assoc,
    hc_cent, ← polyProj_ofLaurent_mul]
  congr 3
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun u ↦ by rw [hstab]) _ _ (fun _ ↦ rfl)

private theorem mapRingHom_permActLaurent {S : Type*} [CommRing S] (φ : R →+* S)
    (w : Equiv.Perm (Fin n)) (g : AddMonoidAlgebra R (Fin n → ℤ)) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (permActLaurent R w g) =
      permActLaurent S w (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ g) := by
  induction g using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add ν r g' _ _ ih => simp [ih]
private theorem mapRingHom_lusztigDiff {S : Type*} [CommRing S] (φ : R →+* S)
    (i : Fin (n - 1)) (g : AddMonoidAlgebra R (Fin n → ℤ)) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (lusztigDiff R i g) =
      lusztigDiff S i (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ g) := by
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have h1 := congrArg (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ)
    (one_sub_simpleRoot_mul_lusztigDiff (R := R) i g)
  rw [map_mul, map_sub, map_one, AddMonoidAlgebra.mapRingHom_single, map_one, map_sub,
    mapRingHom_permActLaurent] at h1
  exact h1.trans (one_sub_simpleRoot_mul_lusztigDiff (R := S) i _).symm
private theorem mapRingHom_demazureLusztigOp {S : Type*} [CommRing S] (φ : R →+* S)
    {t' : Sˣ} (ht : φ (t : R) = (t' : S)) (i : Fin (n - 1)) (g : AddMonoidAlgebra R (Fin n → ℤ)) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (demazureLusztigOp t i g) =
      demazureLusztigOp t' i (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ g) := by
  have hsmul (r : R) (x : AddMonoidAlgebra R (Fin n → ℤ)) :
      AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (r • x) =
        φ r • AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ x := by
    induction x using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add ν a x' _ _ ih => simp [smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul, ih]
  rw [demazureLusztigOp_apply, demazureLusztigOp_apply, map_add, hsmul, hsmul, map_sub, map_one,
    ht, mapRingHom_permActLaurent, mapRingHom_lusztigDiff]
private theorem mapRingHom_polyProj_Tw_mul_Xpow {S : Type*} [CommRing S] (φ : R →+* S)
    {t' : Sˣ} (ht : φ (t : R) = (t' : S)) (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (polyProj t (Tw t w * Xpow t μ)) =
      polyProj t' (Tw t' w * Xpow t' μ) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [Tw_wordProd hω, Tw_wordProd hω]; clear hω
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, polyProj_T_mul,
      mapRingHom_demazureLusztigOp φ ht, ih]

/-- Ring homomorphisms mapping `t ↦ t'` commute with `hallLittlewoodLaurent`. -/
theorem map_hallLittlewoodLaurent {S : Type*} [CommRing S] (φ : R →+* S) {t' : Sˣ}
    (ht : φ (t : R) = (t' : S)) (μ : Fin n → ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n → ℤ) φ (hallLittlewoodLaurent t μ) =
      hallLittlewoodLaurent t' μ := by
  let _ := Fintype.ofFinite
    {u : Equiv.Perm (Fin n) // (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet μ) u}
  rw [hallLittlewoodLaurent_eq_polyProj, hallLittlewoodLaurent_eq_polyProj, Finset.sum_mul,
    Finset.sum_mul, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ mapRingHom_polyProj_Tw_mul_Xpow φ ht u.val μ

end HLDefs

section SkewSymmBridge
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R] {t : Rˣ} {n : ℕ}

private noncomputable def hlLaurentSkewSymm (t : Rˣ)
    (f : AddMonoidAlgebra R (Fin n → ℤ)) : AddMonoidAlgebra R (Fin n → ℤ) :=
  ∑ w : Equiv.Perm (Fin n),
    Equiv.Perm.sign w • permActLaurent R w (f * mvToLaurent R n (TauCeti.hlKernel n (t : R)))
private theorem hlLaurentSkewSymm_mul_of_mem_symmetric {g : AddMonoidAlgebra R (Fin n → ℤ)}
    (hg : g ∈ symmetricLaurent R n) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    hlLaurentSkewSymm t (g * f) = g * hlLaurentSkewSymm t f := by
  simp only [hlLaurentSkewSymm, mul_assoc, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [hg w, Units.smul_def, Units.smul_def, mul_smul_comm]
private theorem hlLaurentSkewSymm_mvToLaurent (p : MvPolynomial (Fin n) R) :
    hlLaurentSkewSymm t (mvToLaurent R n p) =
      mvToLaurent R n (TauCeti.skewSymmetrize (p * TauCeti.hlKernel n (t : R))) := by
  rw [hlLaurentSkewSymm, TauCeti.skewSymmetrize_def, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [← map_mul, permActLaurent_mvToLaurent, Units.smul_def, Units.smul_def, map_zsmul]
private theorem hlLaurentSkewSymm_one :
    hlLaurentSkewSymm (R := R) t 1 = FiniteGL.poincarePolyUniv t n •
      mvToLaurent R n (TauCeti.alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) := by
  rw [← map_one (mvToLaurent R n), hlLaurentSkewSymm_mvToLaurent, one_mul,
    TauCeti.skewSymmetrize_hlKernel, map_mul, mvToLaurent_C, ← Algebra.smul_def,
    FiniteGL.poincarePolyUniv_eq_qFactorial]
private noncomputable def hlKernelCompl (i : Fin (n - 1)) (c : R) : MvPolynomial (Fin n) R :=
  ∏ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).erase
      (strand i, strandSucc i), (MvPolynomial.X p.1 - MvPolynomial.C c * MvPolynomial.X p.2)
private theorem hlKernel_eq_mul_compl (i : Fin (n - 1)) (c : R) :
    TauCeti.hlKernel n c =
      (MvPolynomial.X (strand i) - MvPolynomial.C c * MvPolynomial.X (strandSucc i)) *
        hlKernelCompl i c := by
  have hmem : (strand i, strandSucc i) ∈
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩
  have hmul := Finset.mul_prod_erase
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2))
    (fun p : Fin n × Fin n ↦ MvPolynomial.X p.1 - MvPolynomial.C c * MvPolynomial.X p.2) hmem
  rw [TauCeti.hlKernel_def]; refine Eq.trans ?_ hmul.symm
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [← Finset.prod_filter]; congr 1; ext b; simp
private theorem rename_transposition_hlKernelCompl (i : Fin (n - 1)) (c : R) :
    MvPolynomial.rename (transposition i) (hlKernelCompl i c) = hlKernelCompl i c := by
  let S := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).erase
    (strand i, strandSucc i)
  have hmap (p : Fin n × Fin n) (hp : p ∈ S) :
      (transposition i p.1, transposition i p.2) ∈ S := by
    obtain ⟨hp_ne, hp_f⟩ := Finset.mem_erase.mp hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_f).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · have h1 : p.1 = strandSucc i := by
        simpa [transposition_eq_swap] using congrArg (transposition i) (congrArg Prod.fst h)
      have h2 : p.2 = strand i := by
        simpa [transposition_eq_swap] using congrArg (transposition i) (congrArg Prod.snd h)
      exact absurd (h1 ▸ h2 ▸ hp_lt) (not_lt.mpr (Fin.le_def.mpr (by simp)))
    · by_contra hge
      obtain ⟨h1, h2⟩ := eq_strand_of_transposition_lt hp_lt
        (lt_of_le_of_ne (not_lt.mp hge) fun heq ↦ hp_lt.ne ((transposition i).injective heq).symm)
      exact hp_ne (Prod.ext h1 h2)
  rw [hlKernelCompl, map_prod]
  exact Finset.prod_bij (fun p _ ↦ (transposition i p.1, transposition i p.2)) hmap
    (fun _ _ _ _ h ↦ Prod.ext ((transposition i).injective (congrArg Prod.fst h))
      ((transposition i).injective (congrArg Prod.snd h)))
    (fun p hp ↦ ⟨(transposition i p.1, transposition i p.2), hmap p hp, by
      ext <;> simp [transposition_eq_swap]⟩) (fun _ _ ↦ by simp)
private theorem demazure_factor_antisymm (i : Fin (n - 1)) (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    let Xa := single (Pi.single (strand i) 1 : Fin n → ℤ) (1 : R)
    let Xb := single (Pi.single (strandSucc i) 1 : Fin n → ℤ) (1 : R)
    let g := demazureLusztigOp t i f
    (Xa - (t : R) • Xb) * g - (Xb - (t : R) • Xa) * permActLaurent R (transposition i) g =
      (t : R) • ((Xa - (t : R) • Xb) * f -
        (Xb - (t : R) • Xa) * permActLaurent R (transposition i) f) := by
  intro Xa Xb g; set u := single (simpleRoot i) (1 : R)
  have huXb : u * Xb = Xa := by
    dsimp only [u, Xa, Xb]
    rw [AddMonoidAlgebra.single_mul_single, one_mul, simpleRoot_def, sub_add_cancel]
  refine mul_left_cancel_one_sub_single (simpleRoot_ne_zero i) ?_
  have h1 : (1 - u) * g = _ := one_sub_simpleRoot_mul_demazureLusztigOp t i f
  have h2 : (1 - u) * permActLaurent R (transposition i) g = _ :=
    one_sub_simpleRoot_mul_permAct_demazureLusztigOp t i f
  rw [show (1 - u) * ((Xa - (t : R) • Xb) * g -
        (Xb - (t : R) • Xa) * permActLaurent R (transposition i) g) =
      (Xa - (t : R) • Xb) * ((1 - u) * g) -
        (Xb - (t : R) • Xa) * ((1 - u) * permActLaurent R (transposition i) g) by
      simp only [Algebra.smul_def]; ring, h1, h2, ← huXb]
  simp only [Algebra.smul_def, map_sub, map_one]; ring
private theorem hlLaurentSkewSymm_demazureLusztigOp (i : Fin (n - 1))
    (f : AddMonoidAlgebra R (Fin n → ℤ)) :
    hlLaurentSkewSymm t (demazureLusztigOp t i f) = (t : R) • hlLaurentSkewSymm t f := by
  classical
  let s := transposition i
  have hsign_s : Equiv.Perm.sign s = -1 := by
    rw [show s = _ from transposition_eq_swap i, Equiv.Perm.sign_swap (strand_ne_strandSucc i)]
  let evenSet : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun w ↦ Equiv.Perm.sign w = 1
  have hodd {w : Equiv.Perm (Fin n)} (hw : w ∈ evenSetᶜ) : Equiv.Perm.sign w = -1 := by
    simp only [evenSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact (Int.units_eq_one_or (Equiv.Perm.sign w)).resolve_left hw
  have hpair (g : AddMonoidAlgebra R (Fin n → ℤ)) : hlLaurentSkewSymm t g =
      ∑ w ∈ evenSet, permActLaurent R w
        (g * mvToLaurent R n (TauCeti.hlKernel n (t : R)) -
          permActLaurent R s (g * mvToLaurent R n (TauCeti.hlKernel n (t : R)))) := by
    set K := mvToLaurent R n (TauCeti.hlKernel n (t : R))
    rw [hlLaurentSkewSymm, ← Finset.sum_add_sum_compl evenSet]
    have h1 : (∑ w ∈ evenSet, Equiv.Perm.sign w • permActLaurent R w (g * K)) =
        ∑ w ∈ evenSet, permActLaurent R w (g * K) :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2, one_smul]
    have h2 : (∑ w ∈ evenSetᶜ, Equiv.Perm.sign w • permActLaurent R w (g * K)) =
        -∑ w ∈ evenSet, permActLaurent R w (permActLaurent R s (g * K)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_bij (fun w _ ↦ w * s)
        (fun w hw ↦ by simp [evenSet, Equiv.Perm.sign_mul, hodd hw, hsign_s])
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        (fun w hw ↦ ⟨w * s, by
          simp only [evenSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and] at hw ⊢
          rw [Equiv.Perm.sign_mul, hw, hsign_s]; decide, by simp [s, mul_assoc]⟩)
        (fun w hw ↦ by
          rw [hodd hw, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, neg_inj,
            ← permActLaurent_mul, mul_assoc, transposition_mul_self i, mul_one])
    rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ (map_sub (permActLaurent R w) _ _).symm
  rw [hpair, hpair, Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← map_smul]; congr 1
  set Xa := single (Pi.single (strand i) 1 : Fin n → ℤ) (1 : R)
  set Xb := single (Pi.single (strandSucc i) 1 : Fin n → ℤ) (1 : R)
  set Kc := mvToLaurent R n (hlKernelCompl i (t : R))
  have hK : mvToLaurent R n (TauCeti.hlKernel n (t : R)) = (Xa - (t : R) • Xb) * Kc := by
    rw [hlKernel_eq_mul_compl i (t : R), map_mul, map_sub, map_mul, mvToLaurent_C,
      ← Algebra.smul_def, mvToLaurent_X, mvToLaurent_X]
  have hsKc : permActLaurent R s Kc = Kc := by
    dsimp only [Kc, s]; rw [permActLaurent_mvToLaurent, rename_transposition_hlKernelCompl]
  have hker_diff (g : AddMonoidAlgebra R (Fin n → ℤ)) :
      g * mvToLaurent R n (TauCeti.hlKernel n (t : R)) -
        permActLaurent R s (g * mvToLaurent R n (TauCeti.hlKernel n (t : R))) =
      ((Xa - (t : R) • Xb) * g - (Xb - (t : R) • Xa) * permActLaurent R s g) * Kc := by
    rw [hK, map_mul, map_mul, map_sub, map_smul,
      show permActLaurent R s Xa = Xb by simp [s, Xa, Xb],
      show permActLaurent R s Xb = Xa by simp [s, Xa, Xb], hsKc]; ring
  rw [hker_diff, hker_diff, demazure_factor_antisymm, smul_mul_assoc]
private theorem hlLaurentSkewSymm_polyProj_oneZero_mul (h : AffineGL R t n) :
    hlLaurentSkewSymm t (polyProj t (oneZero t n * h)) =
      FiniteGL.poincarePolyUniv t n • hlLaurentSkewSymm t (polyProj t h) := by
  have hTw (w : Equiv.Perm (Fin n)) : hlLaurentSkewSymm t (polyProj t (Tw t w * h)) =
      (t : R) ^ (permCoxeterSystem n).length w • hlLaurentSkewSymm t (polyProj t h) := by
    obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
    rw [Tw_wordProd hω, hω.eq]; clear hω
    induction ω with
    | nil => simp
    | cons i ω ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc, polyProj_T_mul,
        hlLaurentSkewSymm_demazureLusztigOp, ih, smul_smul, pow_succ']
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [oneZero_eq_sum, Finset.sum_mul, map_sum, FiniteGL.poincarePolyUniv_eq_poincarePoly_univ,
    FiniteGL.poincarePoly_eq_sum,
    (permCoxeterSystem n).sum_parabolic_univ (fun w ↦ (t : R) ^ (permCoxeterSystem n).length w),
    Finset.sum_smul]
  have hsum (s : Finset (Equiv.Perm (Fin n))) :
      hlLaurentSkewSymm t (∑ w ∈ s, polyProj t (Tw t w * h)) =
        ∑ w ∈ s, hlLaurentSkewSymm t (polyProj t (Tw t w * h)) := by
    simp only [hlLaurentSkewSymm, Finset.sum_mul, map_sum, Finset.smul_sum]; exact Finset.sum_comm
  rw [hsum]; exact Finset.sum_congr rfl fun w _ ↦ hTw w
private theorem poincarePoly_univLaurent_ne_zero (J : Set (Fin (n - 1))) :
    FiniteGL.poincarePoly (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit J ≠ 0 := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic J)
  intro h0; have hev := congrArg (TauCeti.laurentEval (R := ℤ) (1 : ℤˣ)) h0
  rw [FiniteGL.poincarePoly_eq_sum, map_sum] at hev
  simp only [map_pow, IsUnit.unit_spec, TauCeti.laurentEval_T, one_zpow, Units.val_one, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, map_zero, Int.natCast_eq_zero] at hev
  exact (@Fintype.card_pos _ _ ⟨(⟨1, one_mem _⟩ : (permCoxeterSystem n).parabolic J)⟩).ne' hev
private theorem smul_cancel_of_isDomain {D : Type*} [CommRing D] [IsDomain D] {c : D}
    (hc : c ≠ 0) {f g : AddMonoidAlgebra D (Fin n → ℤ)} (h : c • f = c • g) : f = g :=
  AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun μ ↦
    mul_left_cancel₀ hc (by simpa using congrArg (fun z : AddMonoidAlgebra D _ ↦ z.coeff μ) h)

/-- **Symmetry of `hallLittlewoodLaurent`**: for every `(R, t)` and antitone `μ : Fin n → ℤ`,
`hallLittlewoodLaurent t μ ∈ symmetricLaurent R n`. -/
theorem hallLittlewoodLaurent_mem_symmetric {μ : Fin n → ℤ} (hμ : Antitone μ) :
    hallLittlewoodLaurent t μ ∈ symmetricLaurent R n := by
  let t₀ : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  suffices huniv : hallLittlewoodLaurent t₀ μ ∈
      symmetricLaurent (LaurentPolynomial ℤ) n from fun w ↦ by
    have ht : (TauCeti.laurentEval (R := ℤ) t).toRingHom (t₀ : LaurentPolynomial ℤ) = (t : R) := by
      simp [t₀, TauCeti.laurentEval_T]
    rw [← map_hallLittlewoodLaurent (TauCeti.laurentEval (R := ℤ) t).toRingHom ht μ,
      ← mapRingHom_permActLaurent, huniv w]
  refine fun w ↦ smul_cancel_of_isDomain
    (poincarePoly_univLaurent_ne_zero (levelParabolicSet μ)) ?_
  rw [← map_smul, poincarePoly_smul_hallLittlewoodLaurent_eq_polyProj μ hμ,
    polyProj_oneZero_mul_mem_symmetric (Xpow t₀ μ) w]

/-- **Exact identification with `TauCeti.hallLittlewoodP`**: for every `(R, t)` and antitone
`lam : Fin n → ℕ`, `hallLittlewoodLaurent t (fun i ↦ (lam i : ℤ))` equals the image under
`mvToLaurent R n` of `TauCeti.hallLittlewoodP`. -/
theorem hallLittlewoodLaurent_eq_mvPoly_hallLittlewoodP (lam : Fin n → ℕ) (hlam : Antitone lam) :
    hallLittlewoodLaurent t (fun i ↦ (lam i : ℤ)) =
      mvToLaurent R n
        (TauCeti.hallLittlewoodP R n (YoungDiagram.ofRowLensFin lam hlam) (t : R)) := by
  let μ := YoungDiagram.ofRowLensFin lam hlam
  have hμ_le : μ.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le lam hlam
  have hlam_int : Antitone (fun i : Fin n ↦ (lam i : ℤ)) := fun _ _ h ↦ Int.ofNat_le.mpr (hlam h)
  let R₀ := LaurentPolynomial ℤ
  let t₀ : R₀ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  suffices huniv : hallLittlewoodLaurent t₀ (fun i ↦ (lam i : ℤ)) =
      mvToLaurent R₀ n (TauCeti.hallLittlewoodP R₀ n μ (t₀ : R₀)) by
    have ht : (TauCeti.laurentEval (R := ℤ) t).toRingHom (t₀ : R₀) = (t : R) := by
      simp [t₀, TauCeti.laurentEval_T]
    have hmap := congrArg
      (AddMonoidAlgebra.mapRingHom (Fin n → ℤ) (TauCeti.laurentEval (R := ℤ) t).toRingHom) huniv
    rwa [map_hallLittlewoodLaurent (TauCeti.laurentEval (R := ℤ) t).toRingHom ht,
      mapRingHom_mvToLaurent, TauCeti.map_hallLittlewoodP, ht] at hmap
  set aδ := mvToLaurent R₀ n (TauCeti.alternant (Fin n) R₀ (fun j : Fin n ↦ n - 1 - (j : ℕ)))
  set g := polyProj t₀ (oneZero t₀ n * Xpow t₀ (fun i ↦ (lam i : ℤ)))
  have hskew1 : hlLaurentSkewSymm t₀ g = FiniteGL.poincarePolyUniv t₀ n • (aδ * g) := by
    have h1 := hlLaurentSkewSymm_mul_of_mem_symmetric (t := t₀)
      (polyProj_oneZero_mul_mem_symmetric (Xpow t₀ (fun i ↦ (lam i : ℤ)))) 1
    rw [mul_one, hlLaurentSkewSymm_one, mul_smul_comm, mul_comm] at h1; exact h1
  have hskew2 : hlLaurentSkewSymm t₀ g = FiniteGL.poincarePolyUniv t₀ n •
      mvToLaurent R₀ n (TauCeti.hlSymmetrizer R₀ n μ (t₀ : R₀)) := by
    rw [hlLaurentSkewSymm_polyProj_oneZero_mul, polyProj_Xpow]; congr 1
    rw [show single (fun i : Fin n ↦ (lam i : ℤ)) (1 : R₀) =
        mvToLaurent R₀ n (∏ i : Fin n, (MvPolynomial.X i) ^ μ.rowLen i) by
      rw [mvToLaurent_prod_X_pow]; congr 1; ext i; simp [μ],
      hlLaurentSkewSymm_mvToLaurent, ← TauCeti.hlSymmetrizer_def]
  have hP0_ne : FiniteGL.poincarePolyUniv t₀ n ≠ 0 :=
    FiniteGL.poincarePolyUniv_eq_poincarePoly_univ (t := t₀) ▸ poincarePoly_univLaurent_ne_zero _
  have hlhs_eq : FiniteGL.poincarePoly t₀ (levelParabolicSet (fun i ↦ (lam i : ℤ))) •
      (aδ * hallLittlewoodLaurent t₀ (fun i ↦ (lam i : ℤ))) =
      mvToLaurent R₀ n (TauCeti.hlSymmetrizer R₀ n μ (t₀ : R₀)) := by
    rw [← mul_smul_comm, poincarePoly_smul_hallLittlewoodLaurent_eq_polyProj _ hlam_int,
      smul_cancel_of_isDomain hP0_ne (hskew1.symm.trans hskew2)]
  have hrhs_eq : FiniteGL.poincarePoly t₀ (levelParabolicSet (fun i ↦ (lam i : ℤ))) •
      (aδ * mvToLaurent R₀ n (TauCeti.hallLittlewoodP R₀ n μ (t₀ : R₀))) =
      mvToLaurent R₀ n (TauCeti.hlSymmetrizer R₀ n μ (t₀ : R₀)) := by
    have hdef := congrArg (mvToLaurent R₀ n)
      (TauCeti.hlMultiplicity_mul_alternant_mul_hallLittlewoodP R₀ hμ_le (t₀ : R₀))
    rwa [map_mul, map_mul, mvToLaurent_C, ← Algebra.smul_def, smul_mul_assoc,
      ← FiniteGL.poincarePoly_levelParabolicSet_eq_hlMultiplicity t₀ lam hlam] at hdef
  exact mul_left_cancel_mvToLaurent_alternant <|
    smul_cancel_of_isDomain (poincarePoly_univLaurent_ne_zero _) (hlhs_eq.trans hrhs_eq.symm)

/-- Young-diagram formulation of `hallLittlewoodLaurent_eq_mvPoly_hallLittlewoodP`. -/
theorem hallLittlewoodLaurent_rowLen_eq_mvPoly_hallLittlewoodP {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    hallLittlewoodLaurent t (fun i : Fin n ↦ (μ.rowLen i : ℤ)) =
      mvToLaurent R n (TauCeti.hallLittlewoodP R n μ (t : R)) := by
  rw [hallLittlewoodLaurent_eq_mvPoly_hallLittlewoodP (fun i : Fin n ↦ μ.rowLen i)
    (fun _ _ h ↦ μ.rowLen_anti _ _ h), YoungDiagram.ofRowLensFin_rowLen μ hμ]

end SkewSymmBridge
end AffineGL
end HallLittlewoodBridge
end HeckeAlgebra

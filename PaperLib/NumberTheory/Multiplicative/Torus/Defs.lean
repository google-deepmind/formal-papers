/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity

/-!
# Multiplicative Torus Torsion Points, Laurent Binomials, and Base/Sharpness Witnesses

Foundational definitions and unconditional results (under standard Lean axioms) for torsion points
of the algebraic torus `(ℂˣ)^σ`, Laurent monomial evaluation, cleared polynomial binomials,
multiplicative cosets, and the unconditional base case (`n = 1`) and hypothesis-sharpness
counterexamples for Laurent's multiplicative Manin–Mumford theorem.

## Main definitions

- `PaperLib.MultiplicativeTorus.IsRootOfUnity`: complex roots of unity.
- `PaperLib.MultiplicativeTorus.laurentEval`, `PaperLib.MultiplicativeTorus.clearedBinomial`:
  Laurent monomials and cleared polynomial binomials.
- `PaperLib.MultiplicativeTorus.torusCoset`: torsion-free/torsion multiplicative cosets cut out
  in `(ℂˣ)^σ` by binomial equations.
- `PaperLib.MultiplicativeTorus.mvPolyToLaurent`,
  `PaperLib.MultiplicativeTorus.laurentEvalAlgHom`: canonical embedding of `MvPolynomial σ ℂ` into
  the Laurent polynomial ring `AddMonoidAlgebra ℂ (σ → ℤ)` and its evaluation homomorphism.

## Main results

- `PaperLib.MultiplicativeTorus.isRootOfUnity_def`,
  `PaperLib.MultiplicativeTorus.isRootOfUnity_iff`,
  `PaperLib.MultiplicativeTorus.isRootOfUnity_iff_isOfFinOrder`: characterization of complex roots
  of unity and closure under multiplication, inversion, integer powers, and conjugation.
- `PaperLib.MultiplicativeTorus.eval_clearedBinomial_eq_zero_iff`,
  `PaperLib.MultiplicativeTorus.mem_torusCoset_iff`: evaluation and membership characterizations.
- `PaperLib.MultiplicativeTorus.laurent_maninMumford_finOne`,
  `PaperLib.MultiplicativeTorus.infinite_torsion_solutions_clearedBinomial`,
  `PaperLib.MultiplicativeTorus.not_torusCoset_cross_shifted`,
  `PaperLib.MultiplicativeTorus.not_torusCoset_hyperbola_plane`: unconditional `n = 1`
  Manin–Mumford base case, infinite torsion solutions on `1`-dimensional binomials, and sharpness
  counterexamples for irreducibility and Zariski density.

## References

* M. Laurent, *Équations diophantiennes exponentielles*, Invent. Math. **78**(2) (1984),
  299–327.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge Univ. Press, 2006.
* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex MvPolynomial Set

namespace PaperLib.MultiplicativeTorus

/-! ### Complex Roots of Unity -/

/-- A complex number `z` is a root of unity if `z ^ n = 1` for some positive natural `n`. -/
@[expose]
def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ z ^ n = 1

/-- Definitional equation for `IsRootOfUnity`. -/
theorem isRootOfUnity_def (z : ℂ) :
    IsRootOfUnity z = (∃ n : ℕ, 0 < n ∧ z ^ n = 1) := by rfl

/-- Characterization of `IsRootOfUnity`. -/
@[grind =]
theorem isRootOfUnity_iff (z : ℂ) :
    IsRootOfUnity z ↔ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by rfl

/-- A complex number is a root of unity iff it is nonzero and has finite multiplicative order as a
unit. -/
theorem isRootOfUnity_iff_isOfFinOrder {z : ℂ} :
    IsRootOfUnity z ↔ ∃ hz : z ≠ 0, IsOfFinOrder (Units.mk0 z hz) := by
  constructor
  · rintro ⟨n, hn, hzn⟩
    have hz : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hzn
      exact zero_ne_one hzn
    refine ⟨hz, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩⟩
    ext
    simpa using hzn
  · rintro ⟨hz, hfin⟩
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact ⟨n, hn, by simpa [Units.ext_iff] using hpow⟩

/-- Every root of unity is nonzero. -/
theorem IsRootOfUnity.ne_zero {z : ℂ} (hz : IsRootOfUnity z) : z ≠ 0 :=
  (isRootOfUnity_iff_isOfFinOrder.mp hz).1

/-- Every root of unity has norm `1`. -/
theorem IsRootOfUnity.norm_eq_one {z : ℂ} (hz : IsRootOfUnity z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hzn⟩ := hz
  have hpow : ‖z‖ ^ n = 1 ^ n := by
    rw [← norm_pow, hzn, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').1 hpow

/-- `1` is a root of unity. -/
@[simp]
theorem isRootOfUnity_one : IsRootOfUnity (1 : ℂ) := ⟨1, Nat.one_pos, pow_one 1⟩

/-- `-1` is a root of unity. -/
@[simp]
theorem isRootOfUnity_neg_one : IsRootOfUnity (-1 : ℂ) := ⟨2, by decide, by norm_num⟩

/-- `I` is a root of unity. -/
@[simp]
theorem isRootOfUnity_I : IsRootOfUnity Complex.I := ⟨4, by decide, by simp⟩

/-- Products of roots of unity are roots of unity. -/
theorem IsRootOfUnity.mul {z w : ℂ} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z * w) := by
  obtain ⟨m, hm, hzm⟩ := hz
  obtain ⟨n, hn, hwn⟩ := hw
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, hzm, one_pow, mul_comm m n, pow_mul, hwn, one_pow, one_mul]

/-- Inverses of roots of unity are roots of unity. -/
theorem IsRootOfUnity.inv {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity z⁻¹ := by
  obtain ⟨n, hn, hzn⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, hzn, inv_one]⟩

/-- Integer powers of roots of unity are roots of unity. -/
theorem IsRootOfUnity.zpow {z : ℂ} (hz : IsRootOfUnity z) (k : ℤ) : IsRootOfUnity (z ^ k) := by
  obtain ⟨n, hn, hzn⟩ := hz
  refine ⟨n, hn, ?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm k (n : ℤ), zpow_mul, zpow_natCast, hzn, one_zpow]

/-- Complex conjugation preserves roots of unity, and `star z = z⁻¹`. -/
theorem IsRootOfUnity.star_eq_inv {z : ℂ} (hz : IsRootOfUnity z) : star z = z⁻¹ := by
  have h1 : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz.norm_eq_one, one_pow]
  have h1c : ((Complex.normSq z : ℝ) : ℂ) = 1 := by exact_mod_cast h1
  rw [Complex.normSq_eq_conj_mul_self] at h1c
  exact eq_inv_of_mul_eq_one_left h1c

/-- Conjugates of roots of unity are roots of unity. -/
theorem IsRootOfUnity.star {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity (star z) := by
  rw [hz.star_eq_inv]
  exact hz.inv

/-- Primitive `n`-th roots of unity `exp (2 * π * I * k / n)` are roots of unity for `0 < n`. -/
theorem isRootOfUnity_exp_two_pi_I_div (k : ℤ) {n : ℕ} (hn : 0 < n) :
    IsRootOfUnity (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
  refine ⟨n, hn, ?_⟩
  rw [← exp_natCast_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
      (k : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- The set of complex roots of unity is infinite. -/
theorem infinite_isRootOfUnity : {z : ℂ | IsRootOfUnity z}.Infinite := by
  let f : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
  have hf_mem : ∀ n : ℕ, IsRootOfUnity (f n) := fun n ↦ by
    simpa [f] using isRootOfUnity_exp_two_pi_I_div 1 (Nat.succ_pos n)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hdiv_im (j : ℕ) :
        (2 * Real.pi * Complex.I / ((j + 1 : ℕ) : ℂ)).im =
          2 * Real.pi / ((j + 1 : ℕ) : ℝ) := by
      have hre : 2 * Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      have hcast : ((j + 1 : ℕ) : ℂ) = (((j + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hre, hcast, Complex.div_ofReal_im]
      simp
    have him :
        (2 * Real.pi * Complex.I / ((m + 1 : ℕ) : ℂ)).im =
          (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)).im := by
      have harg := Complex.exp_eq_exp_iff_exists_int.mp hmn
      obtain ⟨k, hk⟩ := harg
      have him_eq := congrArg Complex.im hk
      have hk_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im]
      rw [Complex.add_im, hdiv_im m, hdiv_im n, hk_im] at him_eq
      have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hpi : 0 < 2 * Real.pi := by positivity
      have hdiff : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = k := by
        have h1 : 2 * Real.pi * (1 / ((m + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
            (k : ℝ) * (2 * Real.pi) := by
          ring_nf at him_eq ⊢
          linarith
        nlinarith
      have hlt1 : |1 / ((m + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)| < 1 := by
        have ha : 0 < 1 / ((m + 1 : ℕ) : ℝ) := one_div_pos.mpr hmpos
        have hb : 0 < 1 / ((n + 1 : ℕ) : ℝ) := one_div_pos.mpr hnpos
        have h1le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) hmpos.le
        have h2le : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) hnpos.le
        rw [abs_lt]
        constructor <;> linarith
      have hk0 : k = 0 := by
        rw [hdiff] at hlt1
        have hkabs : |(k : ℤ)| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at hkabs
        omega
      subst hk0
      rw [hdiv_im m, hdiv_im n]
      simp only [Int.cast_zero, zero_mul, add_zero] at him_eq
      exact him_eq
    have hmpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [hdiv_im m, hdiv_im n] at him
    have hcast : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi, hmpos.ne', hnpos.ne'] at him
      linarith
    have hnat : m + 1 = n + 1 := Nat.cast_injective hcast
    omega
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-! ### Laurent Monomials, Cleared Binomials, and Torus Cosets -/

section Laurent

variable {σ : Type*} [Fintype σ]

/-- Evaluation of the Laurent monomial `∏ k, (z k) ^ (a k)` at `z : σ → ℂ` for exponent tuple
`a : σ → ℤ`. -/
noncomputable def laurentEval (z : σ → ℂ) (a : σ → ℤ) : ℂ :=
  ∏ k : σ, z k ^ a k

/-- Definitional equation for `laurentEval`. -/
theorem laurentEval_def (z : σ → ℂ) (a : σ → ℤ) :
    laurentEval z a = ∏ k : σ, z k ^ a k := by rfl

@[simp, grind =]
theorem laurentEval_zero (z : σ → ℂ) : laurentEval z 0 = 1 := by
  simp [laurentEval]

theorem laurentEval_ne_zero {z : σ → ℂ} (hz : ∀ k, z k ≠ 0) (a : σ → ℤ) :
    laurentEval z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero (a k) (hz k)

theorem laurentEval_add {z : σ → ℂ} (hz : ∀ k, z k ≠ 0) (a b : σ → ℤ) :
    laurentEval z (a + b) = laurentEval z a * laurentEval z b := by
  simp only [laurentEval, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ zpow_add₀ (hz k) (a k) (b k)

theorem laurentEval_neg (z : σ → ℂ) (a : σ → ℤ) :
    laurentEval z (-a) = (laurentEval z a)⁻¹ := by
  simp only [laurentEval, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem laurentEval_mul {z w : σ → ℂ} (a : σ → ℤ) :
    laurentEval (fun k ↦ z k * w k) a = laurentEval z a * laurentEval w a := by
  simp only [laurentEval, mul_zpow, Finset.prod_mul_distrib]

theorem laurentEval_inv (z : σ → ℂ) (a : σ → ℤ) :
    laurentEval (fun k ↦ (z k)⁻¹) a = (laurentEval z a)⁻¹ := by
  simp only [laurentEval, inv_zpow, Finset.prod_inv_distrib]

theorem laurentEval_star (z : σ → ℂ) (a : σ → ℤ) :
    laurentEval (fun k ↦ star (z k)) a = star (laurentEval z a) := by
  simp [laurentEval]

theorem norm_laurentEval_eq_one {z : σ → ℂ} (hz : ∀ k, ‖z k‖ = 1) (a : σ → ℤ) :
    ‖laurentEval z a‖ = 1 := by
  simp only [laurentEval, norm_prod, norm_zpow, hz, one_zpow, Finset.prod_const_one]

/-- The cleared multivariate polynomial corresponding to the Laurent binomial equation
`∏ k, z k ^ (a k) = ζ`. -/
noncomputable def clearedBinomial (a : σ → ℤ) (ζ : ℂ) : MvPolynomial σ ℂ :=
  (∏ k : σ, if 0 < a k then MvPolynomial.X k ^ (a k).toNat else 1) -
    MvPolynomial.C ζ * (∏ k : σ, if a k < 0 then MvPolynomial.X k ^ (-a k).toNat else 1)

/-- Definitional equation for `clearedBinomial`. -/
theorem clearedBinomial_def (a : σ → ℤ) (ζ : ℂ) :
    clearedBinomial a ζ =
      (∏ k : σ, if 0 < a k then MvPolynomial.X k ^ (a k).toNat else 1) -
        MvPolynomial.C ζ * (∏ k : σ, if a k < 0 then MvPolynomial.X k ^ (-a k).toNat else 1) := by
  rfl

/-- On `(ℂˣ)^σ`, vanishing of `clearedBinomial a ζ` is equivalent to `laurentEval z a = ζ`. -/
@[simp]
theorem eval_clearedBinomial_eq_zero_iff {z : σ → ℂ} (hz : ∀ k, z k ≠ 0) (a : σ → ℤ) (ζ : ℂ) :
    MvPolynomial.eval z (clearedBinomial a ζ) = 0 ↔ laurentEval z a = ζ := by
  let posProd : ℂ := ∏ k : σ, if 0 < a k then z k ^ (a k).toNat else 1
  let negProd : ℂ := ∏ k : σ, if a k < 0 then z k ^ (-a k).toNat else 1
  have hneg_ne : negProd ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    split_ifs
    · exact pow_ne_zero _ (hz k)
    · exact one_ne_zero
  have heval : MvPolynomial.eval z (clearedBinomial a ζ) = posProd - ζ * negProd := by
    simp only [clearedBinomial, map_sub, map_mul, map_prod, eval_C, posProd, negProd]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
    · congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  have hratio : laurentEval z a * negProd = posProd := by
    rw [laurentEval_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hpos : 0 < a k
    · have hnotneg : ¬ a k < 0 := not_lt.mpr hpos.le
      simp only [hpos, ↓reduceIte, hnotneg, mul_one]
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
    · have hle : a k ≤ 0 := not_lt.mp hpos
      rcases lt_or_eq_of_le hle with hneg | h0
      · simp only [hpos, ↓reduceIte, hneg]
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -a k), ← zpow_add₀ (hz k)]
        simp
      · simp [h0]
  rw [heval, sub_eq_zero]
  constructor
  · intro h
    apply mul_right_cancel₀ hneg_ne
    rw [hratio, h]
  · intro h
    rw [← hratio, h]

end Laurent

section TorusCoset

/-- Multiplicative coset in `(ℂˣ)^σ` cut out by finitely many Laurent binomial equations
`laurentEval z (a i) = ζ i`. -/
@[expose]
def torusCoset (σ : Type*) [Fintype σ] {r : ℕ} (a : Fin r → (σ → ℤ)) (ζ : Fin r → ℂ) :
    Set (σ → ℂ) :=
  {z | (∀ k, z k ≠ 0) ∧ ∀ i, laurentEval z (a i) = ζ i}

/-- Definitional equation for `torusCoset`. -/
theorem torusCoset_def (σ : Type*) [Fintype σ] {r : ℕ} (a : Fin r → (σ → ℤ)) (ζ : Fin r → ℂ) :
    torusCoset σ a ζ = {z | (∀ k, z k ≠ 0) ∧ ∀ i, laurentEval z (a i) = ζ i} := by rfl

/-- Membership characterization for `torusCoset`. -/
@[grind =]
theorem mem_torusCoset_iff {σ : Type*} [Fintype σ] {r : ℕ} (a : Fin r → (σ → ℤ)) (ζ : Fin r → ℂ)
    (z : σ → ℂ) :
    z ∈ torusCoset σ a ζ ↔ (∀ k, z k ≠ 0) ∧ ∀ i, laurentEval z (a i) = ζ i := by rfl

/-- Canonical `ℂ`-algebra embedding of `MvPolynomial σ ℂ` into the Laurent polynomial ring
`AddMonoidAlgebra ℂ (σ → ℤ)`. -/
noncomputable def mvPolyToLaurent (σ : Type*) [DecidableEq σ] :
    MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (σ → ℤ) :=
  MvPolynomial.aeval fun k : σ ↦ AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) (1 : ℂ)

/-- Definitional formula for `mvPolyToLaurent`. -/
theorem mvPolyToLaurent_def (σ : Type*) [DecidableEq σ] :
    mvPolyToLaurent σ =
      MvPolynomial.aeval fun k : σ ↦ AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) (1 : ℂ) := by
  rfl

/-- `mvPolyToLaurent` maps each variable `X k` to the standard basis Laurent monomial `e_k`. -/
@[simp]
theorem mvPolyToLaurent_X {σ : Type*} [DecidableEq σ] (k : σ) :
    mvPolyToLaurent σ (MvPolynomial.X k) =
      AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) (1 : ℂ) := by
  simp [mvPolyToLaurent]

end TorusCoset

section Laurent

variable {σ : Type*} [Fintype σ]

/-- Evaluation `ℂ`-algebra homomorphism on `AddMonoidAlgebra ℂ (σ → ℤ)` at a point `z ∈ (ℂˣ)^σ`. -/
noncomputable def laurentEvalAlgHom {z : σ → ℂ} (hz : ∀ k, z k ≠ 0) :
    AddMonoidAlgebra ℂ (σ → ℤ) →ₐ[ℂ] ℂ :=
  let φ : AddMonoidAlgebra ℂ (σ → ℤ) →+* ℂ :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
      { toFun := fun a ↦ laurentEval z a.toAdd
        map_one' := laurentEval_zero z
        map_mul' := fun a b ↦ laurentEval_add hz a.toAdd b.toAdd }
      (fun _ _ ↦ Commute.all _ _)
  { φ with commutes' := fun c ↦ by simp [φ] }

/-- Evaluating a single Laurent monomial `c • z^a` via `laurentEvalAlgHom`. -/
@[simp]
theorem laurentEvalAlgHom_single {z : σ → ℂ} (hz : ∀ k, z k ≠ 0) (a : σ → ℤ) (c : ℂ) :
    laurentEvalAlgHom hz (AddMonoidAlgebra.single a c) = c * laurentEval z a :=
  AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ)
    { toFun := fun b ↦ laurentEval z b.toAdd
      map_one' := laurentEval_zero z
      map_mul' := fun b₁ b₂ ↦ laurentEval_add hz b₁.toAdd b₂.toAdd }
    (fun _ _ ↦ Commute.all _ _) a c

/-- `laurentEvalAlgHom` composed with `mvPolyToLaurent` coincides with `MvPolynomial.eval`. -/
@[simp]
theorem laurentEvalAlgHom_mvPolyToLaurent [DecidableEq σ] {z : σ → ℂ} (hz : ∀ k, z k ≠ 0)
    (p : MvPolynomial σ ℂ) :
    laurentEvalAlgHom hz (mvPolyToLaurent σ p) = MvPolynomial.eval z p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [mvPolyToLaurent]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    have hsing : laurentEvalAlgHom hz (AddMonoidAlgebra.single (Pi.single k (1 : ℤ)) (1 : ℂ)) =
        z k := by
      rw [laurentEvalAlgHom_single, one_mul, laurentEval_def]
      refine (Finset.prod_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim))
        |>.trans (by simp)
      simp [Pi.single_eq_of_ne hjk]
    rw [map_mul, map_mul, hp, mvPolyToLaurent, MvPolynomial.aeval_X, hsing,
      ← MvPolynomial.eval_X (R := ℂ) (f := z) k, ← map_mul (MvPolynomial.eval z)]

end Laurent

/-! ### Unconditional Base Cases and Sharpness Counterexamples -/

section BaseAndSharpness

/-- **Unconditional `n = 1` Manin–Mumford theorem** (proved under standard Lean axioms):
every irreducible Zariski-closed subset `V ⊆ ℂ` (`Fin 1 → ℂ`) containing a Zariski-dense subset
of roots of unity is either a singleton root of unity `{fun _ ↦ ζ}` or all of `ℂ`. -/
theorem laurent_maninMumford_finOne {V : Set (Fin 1 → ℂ)}
    (hV_closed : @IsClosed (Fin 1 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) V)
    (hV_irred : @IsIrreducible (Fin 1 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) V)
    (hV_dense : V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)})) :
    ∃ (r : ℕ) (a : Fin r → (Fin 1 → ℤ)) (ζ : Fin r → ℂ),
      (∀ i, IsRootOfUnity (ζ i)) ∧
        V ∩ {z | ∀ k, z k ≠ 0} = torusCoset (Fin 1) a ζ ∧
        V = MvPolynomial.zariskiClosure ℂ (torusCoset (Fin 1) a ζ) ∧
        V = MvPolynomial.zeroLocus ℂ
          (Ideal.span (Set.range fun i ↦ clearedBinomial (a i) (ζ i))) := by
  let S : Set (Fin 1 → ℂ) := V ∩ {z | ∀ k, IsRootOfUnity (z k)}
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := (@IsIrreducible.nonempty _
      (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)) _ hV_irred)
    have hcl : x ∈ MvPolynomial.zariskiClosure ℂ S := hV_dense hx
    by_contra hbot
    rw [Set.not_nonempty_iff_eq_empty] at hbot
    rw [hbot, MvPolynomial.zariskiClosure_empty] at hcl
    exact hcl
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have he_eval (p : MvPolynomial (Fin 1) ℂ) (z : Fin 1 → ℂ) :
      MvPolynomial.eval z p = (e p).eval (z 0) := by
    change MvPolynomial.eval₂ (RingHom.id ℂ) z p =
      (e p).eval₂ (RingHom.id ℂ) (z (default : Fin 1))
    rw [MvPolynomial.eval₂_uniqueAlgEquiv]
  let I : Ideal (MvPolynomial (Fin 1) ℂ) := MvPolynomial.vanishingIdeal ℂ V
  by_cases hI_bot : I = ⊥
  · have hV_univ : V = Set.univ := by
      have hcl := AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp hV_closed
      rw [← hcl, MvPolynomial.zariskiClosure_apply]
      change MvPolynomial.zeroLocus ℂ I = Set.univ
      rw [hI_bot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_, ?_, ?_⟩
    · ext z; simp [hV_univ, mem_torusCoset_iff]
    · rw [hV_univ]; symm
      rw [← AlgebraicGeometry.dense_affineZariski_iff_zariskiClosure_eq_univ,
        AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot]
      refine eq_bot_iff.mpr fun p hp ↦ Ideal.mem_bot.mpr ?_
      have hinf : {x : ℂ | (e p).eval x = 0}.Infinite :=
        (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun x hx ↦ by
          have hx0 : x ≠ 0 := fun h0 ↦ hx.2 (Set.mem_singleton_iff.mpr h0)
          have hxmem : (fun _ : Fin 1 ↦ x) ∈ torusCoset (Fin 1) (Fin.elim0 : Fin 0 → Fin 1 → ℤ)
              Fin.elim0 := ⟨fun _ ↦ hx0, fun i ↦ i.elim0⟩
          have hpx := hp _ hxmem
          change MvPolynomial.eval (fun _ : Fin 1 ↦ x) p = 0 at hpx
          simpa [he_eval] using hpx
      have hep0 : e p = 0 := Polynomial.eq_zero_of_infinite_isRoot (e p) hinf
      exact e.injective (by simpa using hep0)
    · have hzero : Ideal.span (Set.range fun i : Fin 0 ↦
          clearedBinomial ((Fin.elim0 : Fin 0 → Fin 1 → ℤ) i)
            ((Fin.elim0 : Fin 0 → ℂ) i)) = ⊥ := by
        simp
      change V = MvPolynomial.zeroLocus ℂ (Ideal.span _)
      rw [hzero, MvPolynomial.zeroLocus_bot, Set.top_eq_univ, hV_univ]
  · obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
    have hep0 : e p ≠ 0 := fun h ↦ hp0 (e.injective (by simpa using h))
    obtain ⟨z₀, hz₀⟩ := hS_ne
    have hz₀_root : IsRootOfUnity (z₀ 0) := hz₀.2 0
    have hV_sub_roots : ∀ z ∈ V, (e p).eval (z 0) = 0 := fun z hz ↦ by
      rw [← he_eval p z]
      exact hpI z hz
    have hV_sing : V = {z₀} := by
      refine subset_antisymm ?_ (Set.singleton_subset_iff.mpr hz₀.1)
      intro z hz
      have hfin : (↑(e p).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hV_sub_img : V ⊆ (fun w : ℂ ↦ fun _ : Fin 1 ↦ w) '' ↑(e p).roots.toFinset := by
        intro y hy
        refine ⟨y 0, ?_, funext fun k ↦ by rw [Subsingleton.elim k 0]⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hep0,
          Polynomial.IsRoot.def]
        exact hV_sub_roots y hy
      have hV_fin : V.Finite := (hfin.image _).subset hV_sub_img
      by_contra hne
      have hsplit : V ⊆ {z₀} ∪ (V \ {z₀}) := fun w hw ↦
        (eq_or_ne w z₀).imp id fun hwne ↦ ⟨hw, hwne⟩
      let _ : TopologicalSpace (Fin 1 → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)
      have _ : T1Space (Fin 1 → ℂ) := AlgebraicGeometry.t1Space_affineZariski
      have hclosed1 : IsClosed ({z₀} : Set (Fin 1 → ℂ)) := isClosed_singleton
      have hclosed2 : IsClosed (V \ {z₀}) := (hV_fin.subset Set.sdiff_subset).isClosed
      rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hV_irred.isPreirreducible)
        _ _ hclosed1 hclosed2 hsplit with hsub1 | hsub2
      · exact hne (hsub1 hz)
      · exact (hsub2 hz₀.1).2 rfl
    refine ⟨1, fun _ _ ↦ 1, fun _ ↦ z₀ 0, fun _ ↦ hz₀_root, ?_, ?_, ?_⟩
    · ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_torusCoset_iff, hV_sing, mem_singleton_iff]
      constructor
      · rintro ⟨rfl, _⟩
        refine ⟨fun k ↦ by rw [Subsingleton.elim k 0]; exact hz₀_root.ne_zero, fun _ ↦ ?_⟩
        simp [laurentEval]
      · rintro ⟨_, h1⟩
        have hz_eq : z 0 = z₀ 0 := by simpa [laurentEval] using h1 0
        refine ⟨funext fun k ↦ by rw [Subsingleton.elim k 0]; exact hz_eq, fun k ↦ ?_⟩
        rw [Subsingleton.elim k 0, hz_eq]
        exact hz₀_root.ne_zero
    · have hcoset : torusCoset (Fin 1) (r := 1) (fun _ _ ↦ (1 : ℤ)) (fun _ ↦ z₀ 0) = {z₀} := by
        ext z
        simp only [mem_torusCoset_iff, mem_singleton_iff, laurentEval, Finset.univ_unique,
          Fin.default_eq_zero, Finset.prod_singleton, zpow_one]
        constructor
        · rintro ⟨_, h1⟩; exact funext fun k ↦ by rw [Subsingleton.elim k 0]; exact h1 0
        · rintro rfl; exact ⟨fun k ↦ by rw [Subsingleton.elim k 0]; exact hz₀_root.ne_zero,
            fun _ ↦ rfl⟩
      rw [hcoset, hV_sing]
      exact (AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mp
        (@isClosed_singleton _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1))
          AlgebraicGeometry.t1Space_affineZariski z₀)).symm
    · ext z
      have hcb : clearedBinomial (fun _ : Fin 1 ↦ (1 : ℤ)) (z₀ 0) =
          MvPolynomial.X 0 - MvPolynomial.C (z₀ 0) := by
        simp [clearedBinomial, Finset.univ_unique, Fin.default_eq_zero]
      have hspan : Ideal.span (Set.range fun _ : Fin 1 ↦
          clearedBinomial (fun _ : Fin 1 ↦ (1 : ℤ)) (z₀ 0)) =
          Ideal.span {MvPolynomial.X 0 - MvPolynomial.C (z₀ 0)} := by
        congr 1
        ext q
        simp [hcb]
      change z ∈ V ↔ z ∈ MvPolynomial.zeroLocus ℂ (Ideal.span _)
      rw [hspan, MvPolynomial.zeroLocus_span]
      simp only [hV_sing, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro hxz
        rw [hxz]
        intro q hq
        change MvPolynomial.eval z₀ q = 0
        rw [hq]
        simp
      · intro h
        have h0 : z 0 - z₀ 0 = 0 := by
          have := h _ rfl
          change MvPolynomial.eval z (MvPolynomial.X 0 - MvPolynomial.C (z₀ 0)) = 0 at this
          simpa using this
        exact funext fun k ↦ by rw [Subsingleton.elim k 0]; exact sub_eq_zero.mp h0

private lemma exists_rootOfUnity_zpow_eq {ζ : ℂ} (hζ : IsRootOfUnity ζ) {m : ℤ} (hm : m ≠ 0) :
    ∃ ξ : ℂ, IsRootOfUnity ξ ∧ ξ ^ m = ζ := by
  obtain ⟨N, hN, hζN⟩ := hζ
  have hζne : ζ ≠ 0 := IsRootOfUnity.ne_zero ⟨N, hN, hζN⟩
  let mAbs : ℕ := m.natAbs
  have hmAbs_pos : 0 < mAbs := Int.natAbs_pos.mpr hm
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ζ = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
    have hpow : Complex.exp ((N : ℂ) * Complex.log ζ) = 1 := by
      rw [exp_natCast_mul, Complex.exp_log hζne, hζN]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hpow
    refine ⟨k, ?_⟩
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hlog : Complex.log ζ = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by
      calc Complex.log ζ = ((N : ℂ) * Complex.log ζ) / (N : ℂ) := by field_simp [hN0]
        _ = (k * (2 * Real.pi * Complex.I)) / (N : ℂ) := by rw [hk]
        _ = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
    rw [← Complex.exp_log hζne, hlog]
  let sgn : ℤ := if 0 < m then 1 else -1
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((sgn * k : ℤ) : ℂ) /
    ((N * mAbs : ℕ) : ℂ))
  refine ⟨ξ, isRootOfUnity_exp_two_pi_I_div (sgn * k) (Nat.mul_pos hN hmAbs_pos), ?_⟩
  rw [hk, ← exp_intCast_mul]
  congr 1
  have hm_sgn : m = sgn * (mAbs : ℤ) := by
    by_cases hpos : 0 < m
    · simp only [sgn, hpos, ↓reduceIte, one_mul, mAbs]
      exact (Int.natAbs_of_nonneg hpos.le).symm
    · simp only [sgn, hpos, ↓reduceIte, neg_one_mul, mAbs]
      have hle : m ≤ 0 := not_lt.mp hpos
      rw [Int.ofNat_natAbs_of_nonpos hle, neg_neg]
  have hm_sgn_c : (m : ℂ) = (sgn : ℂ) * (mAbs : ℂ) := by exact_mod_cast hm_sgn
  have hsgn_sq : (sgn : ℂ) * (sgn : ℂ) = 1 := by
    by_cases hpos : 0 < m <;> simp [sgn, hpos]
  push_cast
  rw [hm_sgn_c]
  have hmAbs0 : (mAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmAbs_pos.ne'
  calc (sgn : ℂ) * (mAbs : ℂ) *
        (2 * Real.pi * Complex.I * ((sgn : ℂ) * (k : ℂ)) / ((N : ℂ) * (mAbs : ℂ)))
      = ((sgn : ℂ) * (sgn : ℂ)) * ((mAbs : ℂ) / (mAbs : ℂ)) *
          (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by ring
    _ = 1 * 1 * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
        rw [hsgn_sq, div_self hmAbs0]
    _ = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring

/-- Unconditional base case (under standard Lean axioms): every nondegenerate binomial
`clearedBinomial ![m, n] ζ` with `IsRootOfUnity ζ` and `(m, n) ≠ (0, 0)` admits infinitely many
solutions in `μ_∞²`. -/
theorem infinite_torsion_solutions_clearedBinomial {m n : ℤ} {ζ : ℂ} (hζ : IsRootOfUnity ζ)
    (hmn : m ≠ 0 ∨ n ≠ 0) :
    {p : Fin 2 → ℂ | (∀ k, IsRootOfUnity (p k)) ∧
      MvPolynomial.eval p (clearedBinomial ![m, n] ζ) = 0}.Infinite := by
  have hlaurent (p : Fin 2 → ℂ) (hp : ∀ k, p k ≠ 0) :
      MvPolynomial.eval p (clearedBinomial ![m, n] ζ) = 0 ↔
        (p 0) ^ m * (p 1) ^ n = ζ := by
    rw [eval_clearedBinomial_eq_zero_iff hp, laurentEval, Fin.prod_univ_two]
    rfl
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm0 : m ≠ 0 := hmn.resolve_right (not_not.mpr rfl)
    obtain ⟨ξ, hξ_root, hξm⟩ := exists_rootOfUnity_zpow_eq hζ hm0
    refine (infinite_isRootOfUnity.image (f := fun w : ℂ ↦ ![ξ, w]) fun w₁ _ w₂ _ hw ↦
      by simpa using congrFun hw 1).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    have hpne : ∀ i : Fin 2, (![ξ, w] : Fin 2 → ℂ) i ≠ 0 := fun i ↦ by
      fin_cases i <;> [exact hξ_root.ne_zero; exact hw.ne_zero]
    refine ⟨fun i ↦ by fin_cases i <;> [exact hξ_root; exact hw], ?_⟩
    rw [hlaurent _ hpne]
    simp [hξm]
  · obtain ⟨η, hη_root, hηn⟩ := exists_rootOfUnity_zpow_eq hζ hn0
    let nAbs : ℕ := n.natAbs
    have hnAbs_pos : 0 < nAbs := Int.natAbs_pos.mpr hn0
    let sgn : ℤ := if 0 < n then 1 else -1
    let t : ℕ → ℂ := fun k ↦
      Complex.exp (2 * Real.pi * Complex.I * (sgn : ℂ) / (((k + 1) * nAbs : ℕ) : ℂ))
    have ht_root (k : ℕ) : IsRootOfUnity (t k) :=
      isRootOfUnity_exp_two_pi_I_div sgn (Nat.mul_pos (Nat.succ_pos k) hnAbs_pos)
    have ht_pow (k : ℕ) :
        (t k) ^ n = Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ)) := by
      dsimp only [t]
      rw [← exp_intCast_mul]
      congr 1
      have hn_sgn : n = sgn * (nAbs : ℤ) := by
        by_cases hpos : 0 < n
        · simp only [sgn, hpos, ↓reduceIte, one_mul, nAbs]
          exact (Int.natAbs_of_nonneg hpos.le).symm
        · simp only [sgn, hpos, ↓reduceIte, neg_one_mul, nAbs]
          have hle : n ≤ 0 := not_lt.mp hpos
          rw [Int.ofNat_natAbs_of_nonpos hle, neg_neg]
      have hn_sgn_c : (n : ℂ) = (sgn : ℂ) * (nAbs : ℂ) := by exact_mod_cast hn_sgn
      have hsgn_sq : (sgn : ℂ) * (sgn : ℂ) = 1 := by
        by_cases hpos : 0 < n <;> simp [sgn, hpos]
      have hk0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hnAbs0 : (nAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnAbs_pos.ne'
      push_cast
      rw [hn_sgn_c]
      calc (sgn : ℂ) * (nAbs : ℂ) *
            (2 * Real.pi * Complex.I * (sgn : ℂ) / (((k : ℂ) + 1) * (nAbs : ℂ)))
          = ((sgn : ℂ) * (sgn : ℂ)) * (2 * Real.pi * Complex.I / ((k : ℂ) + 1)) := by
              field_simp [hk0, hnAbs0]
        _ = 2 * Real.pi * Complex.I / ((k : ℂ) + 1) := by rw [hsgn_sq, one_mul]
    let g : ℕ → Fin 2 → ℂ := fun k ↦ ![(t k) ^ n, η * (t k) ^ (-m)]
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ h12
      have h0 : (t k₁) ^ n = (t k₂) ^ n := by simpa [g] using congrFun h12 0
      rw [ht_pow k₁, ht_pow k₂] at h0
      obtain ⟨m₀, hm₀⟩ := Complex.exp_eq_exp_iff_exists_int.mp h0
      have him := congrArg Complex.im hm₀
      have h1pos : (0 : ℝ) < (k₁ + 1 : ℕ) := by positivity
      have h2pos : (0 : ℝ) < (k₂ + 1 : ℕ) := by positivity
      have hpi : 0 < 2 * Real.pi := by positivity
      have hdiv_im (k : ℕ) :
          (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ)).im =
            2 * Real.pi / ((k + 1 : ℕ) : ℝ) := by
        have hre : 2 * Real.pi * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; rfl
        have hcast : ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [hre, hcast, Complex.div_ofReal_im]
        simp
      have hm0_im : ((m₀ : ℂ) * (2 * Real.pi * Complex.I)).im = (m₀ : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im]
      rw [Complex.add_im, hdiv_im k₁, hdiv_im k₂, hm0_im] at him
      have hdiff : 1 / ((k₁ + 1 : ℕ) : ℝ) - 1 / ((k₂ + 1 : ℕ) : ℝ) = m₀ := by
        have h1 : 2 * Real.pi * (1 / ((k₁ + 1 : ℕ) : ℝ) - 1 / ((k₂ + 1 : ℕ) : ℝ)) =
            (m₀ : ℝ) * (2 * Real.pi) := by
          ring_nf at him ⊢
          linarith
        nlinarith
      have hlt1 : |1 / ((k₁ + 1 : ℕ) : ℝ) - 1 / ((k₂ + 1 : ℕ) : ℝ)| < 1 := by
        have ha : 0 < 1 / ((k₁ + 1 : ℕ) : ℝ) := one_div_pos.mpr h1pos
        have hb : 0 < 1 / ((k₂ + 1 : ℕ) : ℝ) := one_div_pos.mpr h2pos
        have ha1 : 1 / ((k₁ + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) h1pos.le
        have hb1 : 1 / ((k₂ + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) h2pos.le
        rw [abs_lt]; constructor <;> linarith
      have hm₀0 : m₀ = 0 := by
        rw [hdiff] at hlt1
        have hlt_int : |(m₀ : ℤ)| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at hlt_int
        omega
      subst hm₀0
      have heq1 : 1 / ((k₁ + 1 : ℕ) : ℝ) = 1 / ((k₂ + 1 : ℕ) : ℝ) :=
        sub_eq_zero.mp (by simpa using hdiff)
      have hcast : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
        simpa [one_div] using congrArg Inv.inv heq1
      have hnat : k₁ + 1 = k₂ + 1 := Nat.cast_injective hcast
      omega
    refine Set.infinite_of_injective_forall_mem hg_inj fun k ↦ ?_
    have h0r : IsRootOfUnity ((t k) ^ n) := (ht_root k).zpow n
    have h1r : IsRootOfUnity (η * (t k) ^ (-m)) := hη_root.mul ((ht_root k).zpow (-m))
    have hpne : ∀ i : Fin 2, g k i ≠ 0 := fun i ↦ by
      fin_cases i <;> [exact h0r.ne_zero; exact h1r.ne_zero]
    refine ⟨fun i ↦ by fin_cases i <;> [exact h0r; exact h1r], ?_⟩
    rw [hlaurent _ hpne]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_zpow, hηn, ← zpow_mul, ← zpow_mul, mul_comm n m, mul_left_comm,
      ← zpow_add₀ (ht_root k).ne_zero]
    have hexp : m * n + -m * n = 0 := by ring
    rw [hexp, zpow_zero, mul_one]

/-- Unconditional sharpness counterexample (under standard Lean axioms, necessity of
`IsIrreducible`): the reducible cross `V = {(z₀, z₁) ∈ ℂ² | (z₀ - 1)(z₁ - 1) = 0}` is
Zariski-closed and contains a Zariski-dense subset of torsion points, yet `V ∩ (ℂˣ)²` is not a
single `torusCoset`. -/
theorem not_torusCoset_cross_shifted :
    let V : Set (Fin 2 → ℂ) :=
      MvPolynomial.zeroLocus ℂ
        (Ideal.span {(MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1)} :
          Ideal (MvPolynomial (Fin 2) ℂ))
    @IsClosed (Fin 2 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2)) V ∧
      V ⊆ MvPolynomial.zariskiClosure ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)}) ∧
      ¬ ∃ (r : ℕ) (a : Fin r → (Fin 2 → ℤ)) (ζ : Fin r → ℂ),
          V ∩ {z | ∀ k, z k ≠ 0} = torusCoset (Fin 2) a ζ := by
  intro V
  have hmemV (z : Fin 2 → ℂ) : z ∈ V ↔ z 0 = 1 ∨ z 1 = 1 := by
    simp [V, MvPolynomial.zeroLocus_span, sub_eq_zero]
  have hvan : ∀ p ∈ MvPolynomial.vanishingIdeal ℂ (V ∩ {z | ∀ k, IsRootOfUnity (z k)}),
      ∀ x : Fin 2 → ℂ, (x 0 = 1 ∨ x 1 = 1) → MvPolynomial.eval x p = 0 := by
    intro p hp
    let φ₀ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![1, Polynomial.X]
    have hp₀ : ∀ w : ℂ, (φ₀ p).eval w = MvPolynomial.eval ![1, w] p := by
      intro w
      change Polynomial.eval₂ (RingHom.id ℂ) w (φ₀ p) = MvPolynomial.eval ![1, w] p
      have hind : ∀ q : MvPolynomial (Fin 2) ℂ,
          (φ₀ q).eval w = MvPolynomial.eval ![1, w] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [φ₀]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a k ha =>
          fin_cases k <;> simp [φ₀, ha]
      exact hind p
    have hp₀_zero : φ₀ p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine infinite_isRootOfUnity.mono fun w hw ↦ ?_
      change (φ₀ p).eval w = 0
      rw [hp₀]
      exact hp ![1, w] ⟨(hmemV ![1, w]).mpr (Or.inl rfl),
        fun i ↦ by fin_cases i <;> [exact isRootOfUnity_one; exact hw]⟩
    let φ₁ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X, 1]
    have hp₁ : ∀ w : ℂ, (φ₁ p).eval w = MvPolynomial.eval ![w, 1] p := by
      intro w
      have hind : ∀ q : MvPolynomial (Fin 2) ℂ,
          (φ₁ q).eval w = MvPolynomial.eval ![w, 1] q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [φ₁]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a k ha =>
          fin_cases k <;> simp [φ₁, ha]
      exact hind p
    have hp₁_zero : φ₁ p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine infinite_isRootOfUnity.mono fun w hw ↦ ?_
      change (φ₁ p).eval w = 0
      rw [hp₁]
      exact hp ![w, 1] ⟨(hmemV ![w, 1]).mpr (Or.inr rfl),
        fun i ↦ by fin_cases i <;> [exact hw; exact isRootOfUnity_one]⟩
    intro x hx
    rcases hx with hx0 | hx1
    · have heq : x = ![1, x 1] := funext fun i ↦ by fin_cases i <;> [exact hx0; rfl]
      rw [heq, ← hp₀ (x 1), hp₀_zero, Polynomial.eval_zero]
    · have heq : x = ![x 0, 1] := funext fun i ↦ by fin_cases i <;> [rfl; exact hx1]
      rw [heq, ← hp₁ (x 0), hp₁_zero, Polynomial.eval_zero]
  refine ⟨AlgebraicGeometry.isClosed_affineZariski_zeroLocus _, ?_, ?_⟩
  · intro z hz
    rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    change MvPolynomial.eval z p = 0
    exact hvan p hp z ((hmemV z).mp hz)
  · rintro ⟨r, a, ζ, hcos⟩
    have h11 : (![1, 1] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
      rw [← hcos]; exact ⟨(hmemV _).mpr (Or.inl rfl), fun i ↦ by fin_cases i <;> norm_num⟩
    have h12 : (![1, 2] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
      rw [← hcos]; exact ⟨(hmemV _).mpr (Or.inl rfl), fun i ↦ by fin_cases i <;> norm_num⟩
    have h21 : (![2, 1] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
      rw [← hcos]; exact ⟨(hmemV _).mpr (Or.inr rfl), fun i ↦ by fin_cases i <;> norm_num⟩
    have h22 : (![2, 2] : Fin 2 → ℂ) ∈ torusCoset (Fin 2) a ζ := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
      have h11_eq : (![1, 1] : Fin 2 → ℂ) = 1 := by ext j; fin_cases j <;> rfl
      have hζ1 : ζ i = 1 := by
        have h := (h11.2 i).symm
        rwa [h11_eq, show laurentEval (1 : Fin 2 → ℂ) (a i) = 1 from by simp [laurentEval]] at h
      have heq : (![2, 2] : Fin 2 → ℂ) =
          fun k ↦ (![1, 2] : Fin 2 → ℂ) k * (![2, 1] : Fin 2 → ℂ) k := by
        ext k; fin_cases k <;> norm_num
      rw [heq, laurentEval_mul, h12.2 i, h21.2 i, hζ1, mul_one]
    rw [← hcos] at h22
    rcases (hmemV ![2, 2]).mp h22.1 with h | h <;> norm_num at h

/-- Unconditional sharpness counterexample (under standard Lean axioms, necessity of Zariski
density vs merely infinite torsion intersection): the irreducible surface `V = {z₀ z₁ + z₂ = 2} ⊆
ℂ³` contains infinitely many torsion points `(ζ, ζ⁻¹, 1)` yet `V ∩ (ℂˣ)³` is not a `torusCoset`. -/
theorem not_torusCoset_hyperbola_plane :
    let V : Set (Fin 3 → ℂ) :=
      MvPolynomial.zeroLocus ℂ
        (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 - 2} :
          Ideal (MvPolynomial (Fin 3) ℂ))
    @IsClosed (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) V ∧
      @IsIrreducible (Fin 3 → ℂ) (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 3)) V ∧
      (V ∩ {z | ∀ k, IsRootOfUnity (z k)}).Infinite ∧
      ¬ ∃ (r : ℕ) (a : Fin r → (Fin 3 → ℤ)) (ζ : Fin r → ℂ),
          V ∩ {z | ∀ k, z k ≠ 0} = torusCoset (Fin 3) a ζ := by
  intro V
  have hmemV (z : Fin 3 → ℂ) : z ∈ V ↔ z 0 * z 1 + z 2 = 2 := by
    simp [V, MvPolynomial.zeroLocus_span, sub_eq_zero]
  refine ⟨AlgebraicGeometry.isClosed_affineZariski_zeroLocus _, ?_, ?_, ?_⟩
  · rw [AlgebraicGeometry.isIrreducible_affineZariski_iff_isPrime_vanishingIdeal]
    let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1, 2 - MvPolynomial.X 0 * MvPolynomial.X 1]
    have hφ_eval (p : MvPolynomial (Fin 3) ℂ) (t : Fin 2 → ℂ) :
        MvPolynomial.eval t (φ p) = MvPolynomial.eval ![t 0, t 1, 2 - t 0 * t 1] p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        fin_cases k <;> simp [φ, hp, MvPolynomial.aeval_X]
    have hker : MvPolynomial.vanishingIdeal ℂ V = RingHom.ker φ.toRingHom := by
      ext p
      rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      constructor
      · intro hp
        have hvan2 : φ p ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 2 → ℂ)) := by
          intro t _
          change MvPolynomial.eval t (φ p) = 0
          rw [hφ_eval]
          refine hp ![t 0, t 1, 2 - t 0 * t 1] ?_
          rw [hmemV]
          change t 0 * t 1 + (2 - t 0 * t 1) = 2
          ring
        rw [MvPolynomial.vanishingIdeal_univ] at hvan2
        exact Ideal.mem_bot.mp hvan2
      · intro hp z hz
        have hz2 : z 2 = 2 - z 0 * z 1 := by linear_combination (hmemV z).mp hz
        have hz_eq : z = ![z 0, z 1, 2 - z 0 * z 1] := by
          ext j; fin_cases j <;> simp [hz2]
        have heval_t : MvPolynomial.eval ![z 0, z 1, 2 - z 0 * z 1] p =
            MvPolynomial.eval ![z 0, z 1] (φ p) := (hφ_eval p ![z 0, z 1]).symm
        change MvPolynomial.eval z p = 0
        rw [hz_eq, heval_t, hp, map_zero]
    rw [hker]
    exact RingHom.ker_isPrime φ.toRingHom
  · refine (infinite_isRootOfUnity.image (f := fun ζ : ℂ ↦ ![ζ, ζ⁻¹, 1]) fun ζ₁ _ ζ₂ _ h ↦
      by simpa using congrFun h 0).mono ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨?_, fun j ↦ by fin_cases j <;> [exact hζ; exact hζ.inv; exact isRootOfUnity_one]⟩
    rw [hmemV]
    change ζ * ζ⁻¹ + 1 = 2
    rw [mul_inv_cancel₀ hζ.ne_zero]
    norm_num
  · rintro ⟨r, a, ζ, hcos⟩
    have hnorm_two_zpow : ∀ {k : ℤ}, (2 : ℝ) ^ k = 1 → k = 0 := by
      intro k hk
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have hlt1 : (2 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
        linarith
      · have hgt1 : 1 < (2 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hgt
        linarith
    have hnorm_three_zpow : ∀ {k : ℤ}, (3 : ℝ) ^ k = 1 → k = 0 := by
      intro k hk
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have hlt1 : (3 : ℝ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
        linarith
      · have hgt1 : 1 < (3 : ℝ) ^ k := one_lt_zpow₀ (by norm_num) hgt
        linarith
    have hp0 : (![1, 1, 1] : Fin 3 → ℂ) ∈ torusCoset (Fin 3) a ζ := by
      rw [← hcos]; refine ⟨(hmemV _).mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
    have hp1 : (![2, (2 : ℂ)⁻¹, 1] : Fin 3 → ℂ) ∈ torusCoset (Fin 3) a ζ := by
      rw [← hcos]; refine ⟨(hmemV _).mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
    have hp2 : (![2, 2, -2] : Fin 3 → ℂ) ∈ torusCoset (Fin 3) a ζ := by
      rw [← hcos]; refine ⟨(hmemV _).mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
    have hp3 : (![3, 1, -1] : Fin 3 → ℂ) ∈ torusCoset (Fin 3) a ζ := by
      rw [← hcos]; refine ⟨(hmemV _).mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
    have hζ_one : ∀ i : Fin r, ζ i = 1 := fun i ↦ by
      have hp0_eq : (![1, 1, 1] : Fin 3 → ℂ) = 1 := by ext j; fin_cases j <;> rfl
      have h := (hp0.2 i).symm
      rwa [hp0_eq, show laurentEval (1 : Fin 3 → ℂ) (a i) = 1 from by simp [laurentEval]] at h
    have ha_zero : ∀ i : Fin r, a i = 0 := fun i ↦ by
      have h1 : ‖laurentEval ![2, (2 : ℂ)⁻¹, 1] (a i)‖ = 1 := by
        rw [hp1.2 i, hζ_one i, norm_one]
      have h1' : (2 : ℝ) ^ (a i 0 - a i 1) = 1 := by
        have hmul : (2 : ℝ) ^ (a i 0) * ((2 : ℝ) ^ (a i 1))⁻¹ = 1 := by
          simpa [laurentEval, Fin.prod_univ_three, norm_zpow] using h1
        rwa [← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg] at hmul
      have ha01 : a i 0 = a i 1 := sub_eq_zero.mp (hnorm_two_zpow h1')
      have h2 : ‖laurentEval ![2, 2, -2] (a i)‖ = 1 := by
        rw [hp2.2 i, hζ_one i, norm_one]
      have h2' : (2 : ℝ) ^ (a i 0 + a i 1 + a i 2) = 1 := by
        have hmul : (2 : ℝ) ^ (a i 0) * (2 : ℝ) ^ (a i 1) * (2 : ℝ) ^ (a i 2) = 1 := by
          simpa [laurentEval, Fin.prod_univ_three, norm_zpow] using h2
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul
        exact hmul
      have ha012 : a i 0 + a i 1 + a i 2 = 0 := hnorm_two_zpow h2'
      have h3 : ‖laurentEval ![3, 1, -1] (a i)‖ = 1 := by
        rw [hp3.2 i, hζ_one i, norm_one]
      have h3' : (3 : ℝ) ^ (a i 0) = 1 := by
        simpa [laurentEval, Fin.prod_univ_three, norm_zpow] using h3
      have ha0 : a i 0 = 0 := hnorm_three_zpow h3'
      have ha1 : a i 1 = 0 := ha01.symm.trans ha0
      have ha2 : a i 2 = 0 := by omega
      ext j
      fin_cases j
      · exact ha0
      · exact ha1
      · exact ha2
    have hp222 : (![2, 2, 2] : Fin 3 → ℂ) ∈ torusCoset (Fin 3) a ζ := by
      refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun i ↦ ?_⟩
      rw [ha_zero i, laurentEval_zero, hζ_one i]
    rw [← hcos] at hp222
    have hmem := (hmemV ![2, 2, 2]).mp hp222.1
    norm_num at hmem

end BaseAndSharpness

end PaperLib.MultiplicativeTorus

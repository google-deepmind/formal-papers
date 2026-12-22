module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic

import Mathlib.RingTheory.MvPowerSeries.Equiv
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Faber Polynomials for Laurent Series and the Modular $j$-Invariant

Associated to `c : ℕ → R` over a commutative ring $R$ are $\mathfrak{f}_c(q) = q^{-1} +
\sum_{k=0}^\infty c_k q^k$ and the monic formal Faber polynomials $\Phi_{c, m}(X) \in R[X]$
annihilating all nonpositive powers of $q$ in $\Phi_{c, m}(\mathfrak{f}_c(q))$ except $q^{-m}$,
with Grunsky symmetry $n\,b_{c, m, n} = m\,b_{c, n, m}$. Specializing $c$ to the integer Laurent
$q$-coefficients of $j = E_4^3 / \Delta$ gives $\Phi_m \in \mathbb{Z}[X]$, Ramanujan's formula
$D j = -E_4^2 E_6 / \Delta$, the Faber expansion of weakly holomorphic modular functions, and the
Asai--Kaneko--Ninomiya generating identity.

## Main declarations

* `LaurentSeries.simplePoleLaurent`, `Polynomial.faberPoly`, `Polynomial.basisFaberPoly`,
  `Polynomial.faberPoly_generating_series`, `Polynomial.grunskyCoeff`,
  `Polynomial.mul_grunskyCoeff_comm`: universal formal Faber polynomials and Grunsky symmetry.
* `ModularForm.jLaurentIntCoeff`, `ModularForm.jFaberPoly`, `ModularForm.eq_map_jFaberPoly_iff`,
  `ModularForm.tendsto_aeval_j_jFaberPoly_sub_exp_atImInfty`: modular Faber polynomials of $j$.
* `ModularForm.normalizedDerivOfComplex_discriminant_faber_polynomial`,
  `ModularForm.normalizedDerivOfComplex_j`,
  `ModularForm.eq_sum_laurentQExpansion_coeff_jFaberPoly`,
  `ModularForm.jFaberPoly_generating_series_mul`: Ramanujan derivative, Faber expansion, and
  Asai--Kaneko--Ninomiya identity.

## References

* John McKay, Yang-Hui He, *Kashiwa Lectures on "New Approaches to the Monster"*,
  arXiv:2106.01162 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Topology UpperHalfPlane
open scoped LaurentSeries Manifold MatrixGroups ModularForm PowerSeries

namespace LaurentSeries
variable {R : Type*} [CommRing R]

/-- The normalized simple-pole formal Laurent series $\mathfrak{f}_c(q)$ over a commutative ring. -/
noncomputable def simplePoleLaurent (c : ℕ → R) : R⸨X⸩ :=
  HahnSeries.single (-1) 1 + (PowerSeries.mk c : R⸨X⸩)

/-- Explicit definition of `LaurentSeries.simplePoleLaurent`. -/
theorem simplePoleLaurent_def (c : ℕ → R) :
    simplePoleLaurent c = HahnSeries.single (-1) 1 + (PowerSeries.mk c : R⸨X⸩) := by
  rw [simplePoleLaurent]

/-- The $q^{-1}$-coefficient of `LaurentSeries.simplePoleLaurent c` equals $1$. -/
@[simp, grind =] theorem coeff_simplePoleLaurent_neg_one (c : ℕ → R) :
    (simplePoleLaurent c).coeff (-1) = 1 := by simp [simplePoleLaurent, PowerSeries.coeff_coe]

/-- The $q^n$-coefficient ($n \in \mathbb{N}$) of `LaurentSeries.simplePoleLaurent c` is `c n`. -/
@[simp, grind =] theorem coeff_simplePoleLaurent_natCast (c : ℕ → R) (n : ℕ) :
    (simplePoleLaurent c).coeff (n : ℤ) = c n := by
  rw [simplePoleLaurent, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), zero_add,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

/-- The constant term of `LaurentSeries.simplePoleLaurent c` is `c 0`. -/
@[simp, grind =] theorem coeff_simplePoleLaurent_zero (c : ℕ → R) :
    (simplePoleLaurent c).coeff 0 = c 0 := by exact_mod_cast coeff_simplePoleLaurent_natCast c 0

/-- Every coefficient of `LaurentSeries.simplePoleLaurent c` of degree strictly below $-1$
vanishes. -/
@[simp, grind =] theorem coeff_simplePoleLaurent_of_lt_neg_one (c : ℕ → R) {m : ℤ} (hm : m < -1) :
    (simplePoleLaurent c).coeff m = 0 := by
  rw [simplePoleLaurent, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hm.ne, zero_add,
    PowerSeries.coeff_coe, ite_eq_left (by omega)]
end LaurentSeries

namespace Polynomial
section UniversalFaber
variable {R : Type*} [CommRing R]

/-- The $m$-th universal formal Faber polynomial $\Phi_{c, m}(X) \in R[X]$ of `c : ℕ → R`. -/
noncomputable def faberPoly (c : ℕ → R) : ℕ → R[X]
  | 0 => 1 | 1 => X - C (c 0)
  | m + 2 => (X - C (c 0)) * faberPoly c (m + 1) -
      ∑ k ∈ Finset.Icc 1 m, C (c k) * faberPoly c (m + 1 - k) - C (((m + 2 : ℕ) : R) * c (m + 1))

/-- The $0$-th universal formal Faber polynomial is $1$. -/
@[simp, grind =] theorem faberPoly_zero (c : ℕ → R) : faberPoly c 0 = 1 := by rw [faberPoly]

/-- The $1$-st universal formal Faber polynomial is $X - c_0$. -/
@[simp, grind =] theorem faberPoly_one (c : ℕ → R) : faberPoly c 1 = X - C (c 0) := by
  rw [faberPoly]

/-- Recursive step for `Polynomial.faberPoly` at index `m + 2`. -/
theorem faberPoly_succ_succ (c : ℕ → R) (m : ℕ) : faberPoly c (m + 2) =
    (X - C (c 0)) * faberPoly c (m + 1) - ∑ k ∈ Finset.Icc 1 m, C (c k) * faberPoly c (m + 1 - k) -
      C (((m + 2 : ℕ) : R) * c (m + 1)) := by rw [faberPoly]

/-- Ring-homomorphism functoriality of formal Faber polynomials between commutative rings. -/
theorem map_faberPoly {S : Type*} [CommRing S] (f : R →+* S) (c : ℕ → R) (m : ℕ) :
    (faberPoly c m).map f = faberPoly (f ∘ c) m := by
  induction m using Nat.strong_induction_on with | ind m ih => match m with
  | 0 | 1 => simp
  | m + 2 =>
    rw [faberPoly_succ_succ, faberPoly_succ_succ]; simp only [Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_sum,
      Polynomial.map_natCast, Function.comp_apply, map_mul, map_natCast, ih (m + 1) (by omega)]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [ih (m + 1 - k) (by omega)]

private lemma coeff_faberPoly_aux (c : ℕ → R) (m : ℕ) :
    (faberPoly c m).coeff m = 1 ∧ ∀ i > m, (faberPoly c m).coeff i = 0 := by
  induction m using Nat.strong_induction_on with | ind m ih => match m with
  | 0 => exact ⟨by simp, fun i hi ↦ by rw [faberPoly_zero, coeff_one, ite_eq_right hi.ne']⟩
  | 1 => exact ⟨by simp, fun i hi ↦ by rw [faberPoly_one, coeff_sub,
      coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), sub_zero]⟩
  | m + 2 =>
    have hm1 := ih (m + 1) (by omega)
    have hsum {i : ℕ} (hi : m + 2 ≤ i) :
        (∑ k ∈ Finset.Icc 1 m, C (c k) * faberPoly c (m + 1 - k)).coeff i = 0 := by
      rw [finsetSum_coeff]; exact Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [coeff_C_mul, (ih (m + 1 - k) (by omega)).2 i (by omega), mul_zero]
    refine ⟨by rw [faberPoly_succ_succ, coeff_sub, coeff_sub, sub_mul, coeff_sub, mul_comm X,
      coeff_mul_X, coeff_C_mul, hm1.1, hm1.2 (m + 2) (by omega), hsum le_rfl,
      coeff_C_of_ne_zero (by omega)]; ring, fun i hi ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
    rw [faberPoly_succ_succ, coeff_sub, coeff_sub, sub_mul, coeff_sub, mul_comm X, coeff_mul_X,
      coeff_C_mul, hm1.2 j (by omega), hm1.2 (j + 1) (by omega), hsum hi.le,
      coeff_C_of_ne_zero (by omega)]; ring

/-- The $X^m$-coefficient of `Polynomial.faberPoly c m` equals $1$ over any commutative ring. -/
@[simp] theorem coeff_faberPoly_self (c : ℕ → R) (m : ℕ) : (faberPoly c m).coeff m = 1 :=
  (coeff_faberPoly_aux c m).1

/-- Every coefficient of `Polynomial.faberPoly c m` strictly above degree $m$ vanishes. -/
theorem coeff_faberPoly_of_lt (c : ℕ → R) {m i : ℕ} (hi : m < i) :
    (faberPoly c m).coeff i = 0 := (coeff_faberPoly_aux c m).2 i hi

/-- `Polynomial.faberPoly c m` has `natDegree` at most $m$ over any commutative ring. -/
theorem natDegree_faberPoly_le (c : ℕ → R) (m : ℕ) : (faberPoly c m).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦ coeff_faberPoly_of_lt c hi

/-- Every formal Faber polynomial $\Phi_{c, m}(X) \in R[X]$ is monic. -/
theorem monic_faberPoly (c : ℕ → R) (m : ℕ) : (faberPoly c m).Monic := by
  nontriviality R; rw [Monic, leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_faberPoly_le c m) (by simp), coeff_faberPoly_self]

/-- Over a nontrivial commutative ring, $\Phi_{c, m}(X)$ has `natDegree` equal to $m$. -/
@[simp] theorem natDegree_faberPoly [Nontrivial R] (c : ℕ → R) (m : ℕ) :
    (faberPoly c m).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_faberPoly_le c m) (by simp)

/-- Over a nontrivial commutative ring, $\Phi_{c, m}(X)$ has `degree` equal to $m$. -/
@[simp] theorem degree_faberPoly [Nontrivial R] (c : ℕ → R) (m : ℕ) :
    (faberPoly c m).degree = m := by
  rw [degree_eq_natDegree (monic_faberPoly c m).ne_zero, natDegree_faberPoly]

/-- Over any commutative ring, $(\Phi_{c, m})_{m \in \mathbb{N}}$ spans $R[X]$ as an $R$-module. -/
theorem span_range_faberPoly (c : ℕ → R) : Submodule.span R (Set.range (faberPoly c)) = ⊤ := by
  rw [eq_top_iff]; suffices ∀ d : ℕ, ∀ P : R[X], P.natDegree ≤ d →
      P ∈ Submodule.span R (Set.range (faberPoly c)) from fun P _ ↦ this P.natDegree P le_rfl
  intro d; induction d with
  | zero =>
    intro P hP; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),
      ← mul_one (C (P.coeff 0)), ← faberPoly_zero c, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | succ d ih =>
    intro P hP; set Q := P - P.coeff (d + 1) • faberPoly c (d + 1)
    have hQ : Q.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
      · rw [coeff_faberPoly_self, mul_one, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt), coeff_faberPoly_of_lt c hgt,
          mul_zero, sub_zero]
    rw [show P = Q + P.coeff (d + 1) • faberPoly c (d + 1) by simp [Q]]
    exact add_mem (ih Q hQ) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨d + 1, rfl⟩))

/-- Over any commutative ring, `Polynomial.faberPoly c` is $R$-linearly independent. -/
theorem linearIndependent_faberPoly (c : ℕ → R) :
    LinearIndependent R (faberPoly c) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_; by_contra hgi
  have hne : (s.filter fun j ↦ g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  set M := (s.filter fun j ↦ g j ≠ 0).max' hne
  obtain ⟨hMs, hgM⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  have hcoeff := congrArg (fun P : R[X] ↦ P.coeff M) hg
  rw [coeff_zero, finsetSum_coeff, Finset.sum_eq_single M] at hcoeff
  · rw [smul_eq_C_mul, coeff_C_mul, coeff_faberPoly_self, mul_one] at hcoeff; exact hgM hcoeff
  · intro j hjs hjM; rw [smul_eq_C_mul, coeff_C_mul]; by_cases hgj : g j = 0; · rw [hgj, zero_mul]
    exact (coeff_faberPoly_of_lt c (lt_of_le_of_ne
      (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨hjs, hgj⟩)) hjM)).symm ▸ mul_zero (g j)
  · exact absurd hMs

/-- Over any commutative ring, `Polynomial.faberPoly c` forms an $R$-basis of $R[X]$. -/
noncomputable def basisFaberPoly (c : ℕ → R) : Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_faberPoly c) (by rw [span_range_faberPoly])

/-- Evaluation of the basis `Polynomial.basisFaberPoly c` recovers `Polynomial.faberPoly c`. -/
@[simp] theorem coe_basisFaberPoly (c : ℕ → R) :
    ⇑(basisFaberPoly c) = faberPoly c := Module.Basis.coe_mk _ _

private noncomputable def shiftTwoPS {A : Type*} [Zero A] (f : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => f k

@[simp] private lemma constantCoeff_shiftTwoPS {A : Type*} [Semiring A] (f : ℕ → A) :
    PowerSeries.constantCoeff (shiftTwoPS f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, shiftTwoPS, PowerSeries.coeff_mk]

@[simp] private lemma coeff_one_shiftTwoPS {A : Type*} [Semiring A] (f : ℕ → A) :
    PowerSeries.coeff 1 (shiftTwoPS f) = 0 := by rw [shiftTwoPS, PowerSeries.coeff_mk]

@[simp] private lemma coeff_add_two_shiftTwoPS {A : Type*} [Semiring A] (f : ℕ → A) (k : ℕ) :
    PowerSeries.coeff (k + 2) (shiftTwoPS f) = f k := by rw [shiftTwoPS, PowerSeries.coeff_mk]

private lemma coeff_add_two_one_add_C_mul_X_add_shiftTwoPS {A : Type*} [Semiring A] (a : A)
    (f : ℕ → A) (k : ℕ) :
    PowerSeries.coeff (k + 2) (1 + PowerSeries.C a * PowerSeries.X + shiftTwoPS f) = f k := by
  rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (k + 1)),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero,
    coeff_add_two_shiftTwoPS, zero_add, zero_add]

/-- Formal generating series identity in `(R[X])⟦X⟧` for the universal Faber polynomials. -/
theorem faberPoly_generating_series (c : ℕ → R) :
    PowerSeries.mk (faberPoly c) * (1 + PowerSeries.C (C (c 0) - X) * PowerSeries.X +
      PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => C (c (k + 1))) =
      1 - PowerSeries.mk fun n ↦ match n with
        | 0 | 1 => 0 | k + 2 => C (((k + 1 : ℕ) : R) * c (k + 1)) := by
  let B := 1 + PowerSeries.C (C (c 0) - X) * PowerSeries.X + shiftTwoPS fun k ↦ C (c (k + 1))
  change PowerSeries.mk (faberPoly c) * B =
    1 - shiftTwoPS fun k ↦ C (((k + 1 : ℕ) : R) * c (k + 1))
  have hB2 := coeff_add_two_one_add_C_mul_X_add_shiftTwoPS (C (c 0) - X) fun k ↦ C (c (k + 1))
  refine PowerSeries.ext fun n ↦ ?_; rcases n with _ | _ | m
  · simp [PowerSeries.coeff_mul, B]
  · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, B]
  · rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Finset.sum_range_succ', map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero (m + 1)), zero_sub, show m + 1 + 1 = m + 2 from rfl,
      coeff_add_two_shiftTwoPS]
    simp only [Nat.sub_zero, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff,
      show PowerSeries.constantCoeff B = 1 by simp [B],
      show PowerSeries.coeff 1 B = C (c 0) - X by simp [B], one_mul,
      show m + 2 - 1 = m + 1 by omega]
    rw [Finset.sum_range_succ, Nat.sub_self, faberPoly_zero, mul_one, hB2,
      show (∑ x ∈ Finset.range m,
          PowerSeries.coeff (x + 1 + 1) B * faberPoly c (m + 2 - (x + 1 + 1))) =
        ∑ k ∈ Finset.Icc 1 m, C (c k) * faberPoly c (m + 1 - k) from
        Finset.sum_bij (fun x _ ↦ x + 1)
          (fun x hx ↦ by rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun x _ ↦ by rw [show x + 1 + 1 = x + 2 from rfl, hB2,
            show m + 2 - (x + 2) = m + 1 - (x + 1) by omega]), faberPoly_succ_succ]
    simp only [C_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_ofNat, map_one]; ring

private lemma map_faberPoly_generating_series {A : Type*} [CommRing A] (c : ℕ → R)
    (φ : R[X] →+* A) : (PowerSeries.mk fun m ↦ φ (faberPoly c m)) *
      (1 + PowerSeries.C (φ (C (c 0) - X)) * PowerSeries.X +
        shiftTwoPS fun k ↦ φ (C (c (k + 1)))) =
      1 - shiftTwoPS fun k ↦ φ (C (((k + 1 : ℕ) : R) * c (k + 1))) := by
  set F_in := 1 + PowerSeries.C (C (c 0) - X) * PowerSeries.X + shiftTwoPS fun k ↦ C (c (k + 1))
  set R_in := (1 : PowerSeries R[X]) - shiftTwoPS fun k ↦ C (((k + 1 : ℕ) : R) * c (k + 1))
  have h : PowerSeries.map φ (PowerSeries.mk (faberPoly c) * F_in) = PowerSeries.map φ R_in :=
    congrArg (PowerSeries.map φ) (faberPoly_generating_series c)
  rw [RingHom.map_mul, show PowerSeries.map φ (PowerSeries.mk (faberPoly c)) =
      PowerSeries.mk fun m ↦ φ (faberPoly c m) by ext; simp] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map]; rcases n with _ | _ | k <;> [simp [F_in]; simp [F_in]; skip]
    change _ = φ (PowerSeries.coeff (k + 2) F_in)
    rw [coeff_add_two_one_add_C_mul_X_add_shiftTwoPS, coeff_add_two_one_add_C_mul_X_add_shiftTwoPS]
  · refine PowerSeries.ext fun n ↦ ?_; rw [PowerSeries.coeff_map]
    rcases n with _ | _ | k <;> simp [R_in, shiftTwoPS, PowerSeries.coeff_one]

/-- The Grunsky coefficient $b_{c, m, n} \in R$ of $\Phi_{c, m}(\mathfrak{f}_c(q))$. -/
noncomputable def grunskyCoeff (c : ℕ → R) (m n : ℕ) : R :=
  ((faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff (n : ℤ)

/-- Explicit definition of `Polynomial.grunskyCoeff`. -/
theorem grunskyCoeff_def (c : ℕ → R) (m n : ℕ) : grunskyCoeff c m n =
    ((faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff (n : ℤ) := by
  rw [grunskyCoeff]

private noncomputable def bivarIdx (m n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 n

@[simp] private lemma bivarIdx_zero_apply (m n : ℕ) : bivarIdx m n 0 = m := by simp [bivarIdx]

@[simp] private lemma bivarIdx_one_apply (m n : ℕ) : bivarIdx m n 1 = n := by simp [bivarIdx]

private noncomputable def psiMv (c : ℕ → R) : MvPowerSeries (Fin 2) R := fun d ↦
  if d 0 = 0 ∧ d 1 = 0 then 1 else if 1 ≤ d 0 ∧ 1 ≤ d 1 then -c (d 0 + d 1 - 1) else 0

private lemma coeff_psiMv (c : ℕ → R) (d : Fin 2 →₀ ℕ) : MvPowerSeries.coeff d (psiMv c) =
    if d 0 = 0 ∧ d 1 = 0 then 1 else if 1 ≤ d 0 ∧ 1 ≤ d 1 then -c (d 0 + d 1 - 1) else 0 := rfl

private lemma constantCoeff_psiMv (c : ℕ → R) : MvPowerSeries.constantCoeff (psiMv c) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psiMv]; simp

private noncomputable def psiMvUnit (c : ℕ → R) : (MvPowerSeries (Fin 2) R)ˣ :=
  ⟨psiMv c, MvPowerSeries.invOfUnit (psiMv c) 1,
    MvPowerSeries.mul_invOfUnit (psiMv c) 1 (constantCoeff_psiMv c),
    MvPowerSeries.invOfUnit_mul (psiMv c) 1 (constantCoeff_psiMv c)⟩

private noncomputable def bMv (c : ℕ → R) : MvPowerSeries (Fin 2) R :=
  -MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 (psiMv c) * ((psiMvUnit c)⁻¹).val

private noncomputable def mvToLaurentPS : MvPowerSeries (Fin 2) R →+* PowerSeries R⸨X⸩ :=
  (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)).comp
    ((PowerSeries.map (MvPowerSeries.renameEquiv R (Equiv.equivPUnit (Fin 1))).toRingHom).comp
      (MvPowerSeries.finSuccEquiv R 1).toRingHom)

private lemma coeff_coeff_mvToLaurentPS (F : MvPowerSeries (Fin 2) R) (m : ℕ) (n : ℤ) :
    (PowerSeries.coeff m (mvToLaurentPS F)).coeff n =
      if n < 0 then 0 else MvPowerSeries.coeff (bivarIdx m n.natAbs) F := by
  simp only [mvToLaurentPS, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_coe]
  split_ifs with hn; · rfl
  rw [← PowerSeries.coeff_coeToMvPowerSeries]
  have h1 : Finsupp.single () n.natAbs =
      Finsupp.embDomain (Equiv.equivPUnit (Fin 1)).toEmbedding (Finsupp.single 0 n.natAbs) := by
    ext; simp [Finsupp.embDomain_eq_mapDomain]
  have hcons : Finsupp.cons m (Finsupp.single (0 : Fin 1) n.natAbs) = bivarIdx m n.natAbs := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl; · simp [bivarIdx]
    exact (Finsupp.cons_succ (0 : Fin 1) m (Finsupp.single (0 : Fin 1) n.natAbs)).trans
      (by simp [bivarIdx])
  change (MvPowerSeries.coeff (Finsupp.single () n.natAbs))
    (MvPowerSeries.rename (Equiv.equivPUnit (Fin 1)).toEmbedding
      ((PowerSeries.coeff m) (MvPowerSeries.finSuccEquiv R 1 F))) = _
  rw [h1, MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_coeff_finSuccEquiv, hcons]

@[simp] private lemma constantCoeff_mvToLaurentPS_coeff (F : MvPowerSeries (Fin 2) R) (n : ℤ) :
    (PowerSeries.constantCoeff (mvToLaurentPS F)).coeff n =
      if n < 0 then 0 else MvPowerSeries.coeff (bivarIdx 0 n.natAbs) F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeff_mvToLaurentPS]

private lemma one_sub_inv_q_mul_mvToLaurentPS_psiMv (c : ℕ → R) :
    (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R)) * PowerSeries.X) *
        mvToLaurentPS (psiMv c) =
      1 + PowerSeries.C (HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c) * PowerSeries.X +
        shiftTwoPS fun k ↦ HahnSeries.C (c (k + 1)) := by
  refine PowerSeries.ext fun m ↦ ?_; ext n; rcases m with _ | _ | k
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_add,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, constantCoeff_shiftTwoPS,
      mul_zero, sub_zero, one_mul, add_zero, constantCoeff_mvToLaurentPS_coeff,
      HahnSeries.coeff_one]
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp [coeff_psiMv]
    · simp [show ¬(n < 0) by omega, hgt.ne', coeff_psiMv, show n.natAbs ≠ 0 by omega]
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
      coeff_coeff_mvToLaurentPS, coeff_coeff_mvToLaurentPS, show PowerSeries.coeff (0 + 1)
        (1 + PowerSeries.C (HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c) *
          PowerSeries.X + shiftTwoPS fun k ↦ HahnSeries.C (c (k + 1))) =
        HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c by simp,
      HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
    rcases lt_trichotomy n (-1) with hlt | rfl | hgt
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one c hlt]; ring
    · simp [coeff_psiMv]
    · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ n by omega) with rfl | hpos; · simp [coeff_psiMv]
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      rw [ite_eq_right (by omega), show ((j + 1 : ℕ) : ℤ) - (-1) = ((j + 2 : ℕ) : ℤ) by omega,
        ite_eq_right (by omega), ite_eq_right (by omega),
        LaurentSeries.coeff_simplePoleLaurent_natCast]
      simp only [Int.natAbs_natCast, coeff_psiMv, bivarIdx_zero_apply, bivarIdx_one_apply]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
      coeff_coeff_mvToLaurentPS, coeff_coeff_mvToLaurentPS, show k + 1 + 1 = k + 2 from rfl,
      coeff_add_two_one_add_C_mul_X_add_shiftTwoPS, HahnSeries.C_apply, HahnSeries.coeff_single]
    rcases lt_or_ge n 0 with hlt | hge
    · rw [ite_eq_left hlt]; rcases eq_or_lt_of_le (show n - (-1) ≤ 0 by omega) with heq | hlt1
      · obtain rfl : n = -1 := by omega
        simp [coeff_psiMv]
      · rw [ite_eq_left hlt1, ite_eq_right hlt.ne]; simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j := ⟨n.toNat, by omega⟩; rcases j with _ | j
      · simp [coeff_psiMv]
      · rw [ite_eq_right (by omega), show ((j + 1 : ℕ) : ℤ) - (-1) = ((j + 2 : ℕ) : ℤ) by omega,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [Int.natAbs_natCast, coeff_psiMv, bivarIdx_zero_apply, bivarIdx_one_apply]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), one_mul,
          show k + 2 + (j + 1) - 1 = k + 1 + (j + 2) - 1 by omega, sub_self]

private lemma mk_eval₂_faberPoly_eq (c : ℕ → R) :
    (PowerSeries.mk fun m ↦
        (faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)) =
      (PowerSeries.mk fun m ↦ HahnSeries.single (-(m : ℤ)) (1 : R)) + mvToLaurentPS (bMv c) := by
  set U : PowerSeries R⸨X⸩ :=
    1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R)) * PowerSeries.X
  set V : PowerSeries R⸨X⸩ := mvToLaurentPS (psiMv c)
  have hU_unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U])
  refine (hU_unit.mul ((psiMvUnit c).isUnit.map mvToLaurentPS)).mul_right_cancel ?_
  have hgen := map_faberPoly_generating_series c
    (eval₂RingHom HahnSeries.C (LaurentSeries.simplePoleLaurent c))
  simp only [coe_eval₂RingHom, eval₂_sub, eval₂_C, eval₂_X] at hgen
  rw [← one_sub_inv_q_mul_mvToLaurentPS_psiMv c] at hgen
  have hgeom : (PowerSeries.mk fun m ↦ HahnSeries.single (-(m : ℤ)) (1 : R)) * U = 1 :=
    PowerSeries.ext fun m ↦ by
      rcases m with _ | m; · simp [U]
      rw [show U = 1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R)) * PowerSeries.X
          from rfl, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), mul_comm _ (PowerSeries.C _ * PowerSeries.X),
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        HahnSeries.single_mul_single, one_mul,
        show (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, sub_self]
  have hdV : d⁄dX V = mvToLaurentPS (MvPowerSeries.pderiv 0 (psiMv c)) :=
    PowerSeries.ext fun m ↦ by
      ext n; rw [PowerSeries.coeff_derivative, mul_comm,
        show ((m : R⸨X⸩) + 1) = algebraMap R R⸨X⸩ (m + 1) by simp,
        TauCeti.LaurentSeries.coeff_algebraMap_mul, coeff_coeff_mvToLaurentPS,
        coeff_coeff_mvToLaurentPS]
      split_ifs with hn; · simp
      rw [MvPowerSeries.coeff_pderiv, show bivarIdx m n.natAbs + Finsupp.single 0 1 =
        bivarIdx (m + 1) n.natAbs by ext i; fin_cases i <;> simp [bivarIdx]]; simp [mul_comm]
  have hbMv : mvToLaurentPS (bMv c) * V = -(PowerSeries.X * d⁄dX V) := by
    have hinv : ((psiMvUnit c)⁻¹).val * psiMv c = 1 := (psiMvUnit c).inv_val
    have hmap := congrArg mvToLaurentPS (calc bMv c * psiMv c
      _ = -MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 (psiMv c) *
          (((psiMvUnit c)⁻¹).val * psiMv c) := by rw [bMv]; ring
      _ = -(MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 (psiMv c)) := by rw [hinv]; ring)
    rwa [map_mul, map_neg, map_mul, show mvToLaurentPS (MvPowerSeries.X 0) = PowerSeries.X by
      simp [mvToLaurentPS], ← hdV] at hmap
  have hleib : U * V - PowerSeries.X * d⁄dX (U * V) = V - U * (PowerSeries.X * d⁄dX V) := by
    have h1 := (PowerSeries.derivative : Derivation R⸨X⸩ R⸨X⸩⟦X⟧ R⸨X⸩⟦X⟧).leibniz U V
    have h2 := (PowerSeries.derivative : Derivation R⸨X⸩ R⸨X⸩⟦X⟧ R⸨X⸩⟦X⟧).leibniz
      (PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : R))) PowerSeries.X
    simp only [U, smul_eq_mul, map_sub, PowerSeries.derivative_one, zero_sub,
      PowerSeries.derivative_C, PowerSeries.derivative_X, mul_one, mul_zero, add_zero] at h1 h2
    rw [h1, h2]; ring
  have hrhs_deriv : (U * V) - PowerSeries.X * d⁄dX (U * V) = (1 : PowerSeries R⸨X⸩) -
        shiftTwoPS fun k ↦ HahnSeries.C (((k + 1 : ℕ) : R) * c (k + 1)) := by
    set A := 1 + PowerSeries.C (HahnSeries.C (c 0) - LaurentSeries.simplePoleLaurent c) *
      PowerSeries.X + shiftTwoPS fun k ↦ HahnSeries.C (c (k + 1))
    rw [show U * V = A from one_sub_inv_q_mul_mvToLaurentPS_psiMv c]
    refine PowerSeries.ext fun m ↦ ?_; rcases m with _ | _ | k <;> [simp [A]; skip; skip]
    · rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        Nat.zero_add]; simp [A]
    · rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show k + 1 + 1 = k + 2 from rfl, coeff_add_two_one_add_C_mul_X_add_shiftTwoPS,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (k + 1)), zero_sub,
        coeff_add_two_shiftTwoPS]; ext n
      rw [show ((k + 1 : ℕ) : R⸨X⸩) + 1 = HahnSeries.C ((k + 2 : ℕ) : R) by
          rw [← Nat.cast_add_one, ← map_natCast HahnSeries.C], ← map_mul, ← map_sub]
      simp only [HahnSeries.coeff_neg, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs <;> [push_cast; skip] <;> ring
  change _ * (U * V) = _ * (U * V)
  calc (PowerSeries.mk fun m ↦
        (faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)) * (U * V)
      = V - U * (PowerSeries.X * d⁄dX V) := (hgen.trans hrhs_deriv.symm).trans hleib
    _ = ((PowerSeries.mk fun m ↦ HahnSeries.single (-(m : ℤ)) (1 : R)) * U) * V +
          U * (mvToLaurentPS (bMv c) * V) := by rw [hgeom, hbMv]; ring
    _ = _ := by ring

/-- Principal-part annihilation: for $n \le 0$, the $q^n$-coefficient of
$\Phi_{c, m}(\mathfrak{f}_c(q))$ equals $\delta_{n, -m}$. -/
theorem coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos (c : ℕ → R) (m : ℕ) {n : ℤ} (hn : n ≤ 0) :
    ((faberPoly c m).eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff n =
      if n = -(m : ℤ) then 1 else 0 := by
  have hb0 : MvPowerSeries.coeff (bivarIdx m 0) (bMv c) = 0 := by
    have hp (k : ℕ) : MvPowerSeries.coeff (bivarIdx k 0)
        (-MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 (psiMv c)) = 0 := by
      rw [neg_mul, map_neg, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle; swap; · simp
      have hk1 : 1 ≤ k := by simpa [bivarIdx] using hle 0
      rw [one_mul, show bivarIdx k 0 - Finsupp.single 0 1 = bivarIdx (k - 1) 0 by
          ext i; fin_cases i <;> simp [bivarIdx], MvPowerSeries.coeff_pderiv,
        show bivarIdx (k - 1) 0 + Finsupp.single 0 1 = bivarIdx k 0 by
          ext i; fin_cases i <;> simp [bivarIdx]; omega, coeff_psiMv,
        bivarIdx_zero_apply, bivarIdx_one_apply, ite_eq_right (by omega), ite_eq_right (by omega),
        zero_mul, neg_zero]
    classical
    rw [bMv, MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x.1 1 = 0 := by
      have h1 := congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      simp [bivarIdx] at h1; omega
    rw [show x.1 = bivarIdx (x.1 0) 0 by ext i; fin_cases i <;> simp [bivarIdx, hx1], hp, zero_mul]
  have heq := congrArg (PowerSeries.coeff m) (mk_eval₂_faberPoly_eq c)
  simp only [PowerSeries.coeff_mk, map_add] at heq
  rw [heq, HahnSeries.coeff_add, HahnSeries.coeff_single, coeff_coeff_mvToLaurentPS]
  rcases lt_or_eq_of_le hn with hlt | rfl
  · rw [ite_eq_left hlt, add_zero]; split_ifs <;> rfl
  · simp [hb0]

private lemma rename_swap_coeff (F : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) F) =
      MvPowerSeries.coeff (bivarIdx (d 1) (d 0)) F := by
  have hd : d =
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding (bivarIdx (d 1) (d 0)) := by
    ext i; fin_cases i <;> simp [bivarIdx, Finsupp.embDomain_eq_mapDomain]
  change MvPowerSeries.coeff d (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1).toEmbedding F) = _
  conv_lhs => rw [hd]; rw [MvPowerSeries.coeff_embDomain_rename]

private lemma psiMv_sq_mul_q_pderiv_bMv (c : ℕ → R) :
    psiMv c ^ 2 * (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (bMv c)) =
      -(MvPowerSeries.X 0 * MvPowerSeries.X 1) *
        (psiMv c * MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 (psiMv c)) -
          MvPowerSeries.pderiv 0 (psiMv c) * MvPowerSeries.pderiv 1 (psiMv c)) := by
  have hinv : psiMv c * ((psiMvUnit c)⁻¹).val = 1 := (psiMvUnit c).val_inv
  have h1 := (MvPowerSeries.pderiv (1 : Fin 2)).leibniz
    (-MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 (psiMv c)) ((psiMvUnit c)⁻¹).val
  have h2 := (MvPowerSeries.pderiv (1 : Fin 2)).leibniz
    (-MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) (MvPowerSeries.pderiv 0 (psiMv c))
  have h3 : MvPowerSeries.pderiv (1 : Fin 2) ((psiMvUnit c)⁻¹).val =
      -((psiMvUnit c)⁻¹).val ^ 2 * MvPowerSeries.pderiv 1 (psiMv c) :=
    MvPowerSeries.pderiv_inv (psiMvUnit c)
  simp only [smul_eq_mul, map_neg,
    MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h1 h2
  have hderiv : MvPowerSeries.pderiv 1 (bMv c) = -MvPowerSeries.X 0 *
      (MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 (psiMv c)) * ((psiMvUnit c)⁻¹).val +
        MvPowerSeries.pderiv 0 (psiMv c) *
          (-((psiMvUnit c)⁻¹).val ^ 2 * MvPowerSeries.pderiv 1 (psiMv c))) := by
    rw [bMv, h1, h2, h3]; ring
  rw [hderiv]
  calc psiMv c ^ 2 * (MvPowerSeries.X 1 * (-MvPowerSeries.X 0 *
        (MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 (psiMv c)) * ((psiMvUnit c)⁻¹).val +
          MvPowerSeries.pderiv 0 (psiMv c) *
            (-((psiMvUnit c)⁻¹).val ^ 2 * MvPowerSeries.pderiv 1 (psiMv c)))))
      = -(MvPowerSeries.X 0 * MvPowerSeries.X 1) * (psiMv c * (psiMv c * ((psiMvUnit c)⁻¹).val) *
              MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 (psiMv c)) -
            (psiMv c * ((psiMvUnit c)⁻¹).val) ^ 2 *
              (MvPowerSeries.pderiv 0 (psiMv c) * MvPowerSeries.pderiv 1 (psiMv c))) := by ring
    _ = _ := by rw [hinv]; ring

/-- Grunsky's symmetry theorem: $n\,b_{c, m, n} = m\,b_{c, n, m}$ for $1 \le m$ and $1 \le n$. -/
theorem mul_grunskyCoeff_comm (c : ℕ → R) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (n : R) * grunskyCoeff c m n = (m : R) * grunskyCoeff c n m := by
  have hg (a b : ℕ) (hb : 1 ≤ b) :
      grunskyCoeff c a b = MvPowerSeries.coeff (bivarIdx a b) (bMv c) := by
    have heq := congrArg (PowerSeries.coeff a) (mk_eval₂_faberPoly_eq c)
    simp only [PowerSeries.coeff_mk, map_add] at heq
    rw [grunskyCoeff_def, heq, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega),
      zero_add, coeff_coeff_mvToLaurentPS, ite_eq_right (by omega), Int.natAbs_natCast]
  have hcoeff (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
      MvPowerSeries.coeff (bivarIdx a b) (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F) =
        (b : R) * MvPowerSeries.coeff (bivarIdx a b) F := by
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]; rcases b with _ | b
    · rw [ite_eq_right (fun hle ↦ by have := hle 1; simp at this)]; simp
    · rw [ite_eq_left (show Finsupp.single (1 : Fin 2) 1 ≤ bivarIdx a (b + 1) from fun i ↦ by
          fin_cases i <;> simp [bivarIdx]), one_mul,
        show bivarIdx a (b + 1) - Finsupp.single 1 1 = bivarIdx a b by
          ext i; fin_cases i <;> simp [bivarIdx], MvPowerSeries.coeff_pderiv,
        show bivarIdx a b + Finsupp.single 1 1 = bivarIdx a (b + 1) by
          ext i; fin_cases i <;> simp [bivarIdx]]; simp [mul_comm]
  let σ := Equiv.swap (0 : Fin 2) 1
  have hswap_psi : MvPowerSeries.rename σ (psiMv c) = psiMv c := by
    ext d; rw [rename_swap_coeff, coeff_psiMv, coeff_psiMv]; simp [and_comm, add_comm]
  have hswap_pd (i : Fin 2) (F : MvPowerSeries (Fin 2) R) :
      MvPowerSeries.rename σ (MvPowerSeries.pderiv i F) =
        MvPowerSeries.pderiv (σ i) (MvPowerSeries.rename σ F) := by
    ext d; rw [rename_swap_coeff, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      rename_swap_coeff, show bivarIdx ((d + Finsupp.single (σ i) 1 : Fin 2 →₀ ℕ) 1)
        ((d + Finsupp.single (σ i) 1 : Fin 2 →₀ ℕ) 0) = bivarIdx (d 1) (d 0) + Finsupp.single i 1 by
        fin_cases i <;> (ext j; fin_cases j <;> simp [σ, bivarIdx])]
    fin_cases i <;> simp [σ]
  have hpcomm (F : MvPowerSeries (Fin 2) R) :
      MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 F) =
        MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 F) := by
    ext d; simp only [MvPowerSeries.coeff_pderiv, add_assoc,
      add_comm (Finsupp.single (0 : Fin 2) 1) (Finsupp.single 1 1), add_apply,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]; ring
  have hsymm : MvPowerSeries.rename σ (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (bMv c)) =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (bMv c) := by
    refine ((psiMvUnit c).isUnit.pow 2).mul_left_cancel ?_
    have hswap := congrArg (MvPowerSeries.rename (R := R) σ) (psiMv_sq_mul_q_pderiv_bMv c)
    rw [map_mul, map_pow, hswap_psi] at hswap; change psiMv c ^ 2 * _ = psiMv c ^ 2 * _
    rw [hswap, psiMv_sq_mul_q_pderiv_bMv]
    simp only [map_mul, map_neg, map_sub, MvPowerSeries.rename_X, hswap_pd, σ,
      Equiv.swap_apply_left, Equiv.swap_apply_right, hswap_psi, ← hpcomm]; ring
  rw [hg m n hn, hg n m hm, ← hcoeff, ← hcoeff]
  have h := congrArg (MvPowerSeries.coeff (bivarIdx m n)) hsymm
  rw [rename_swap_coeff, bivarIdx_one_apply, bivarIdx_zero_apply] at h; exact h.symm
end UniversalFaber
end Polynomial

namespace ModularForm
open Derivative EisensteinSeries Polynomial
local notation "𝕢" => Function.Periodic.qParam
local notation "j" => TauCeti.ModularForm.j
local notation "lqExp" => TauCeti.UpperHalfPlane.laurentQExpansion 1

/-- The integer Laurent $q$-coefficients $c_j(k) \in \mathbb{Z}$ ($k \in \mathbb{N}$) of $j$. -/
noncomputable def jLaurentIntCoeff (k : ℕ) : ℤ :=
  Classical.choose (TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast (k : ℤ))

/-- Explicit definition of `ModularForm.jLaurentIntCoeff`. -/
theorem jLaurentIntCoeff_def (k : ℕ) : jLaurentIntCoeff k =
    Classical.choose (TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast (k : ℤ)) :=
  congrArg _ rfl

/-- Cast bridge from `ModularForm.jLaurentIntCoeff` to the complex Laurent $q$-expansion of `j`. -/
@[simp, grind =] theorem cast_jLaurentIntCoeff (k : ℕ) :
    (jLaurentIntCoeff k : ℂ) = (lqExp j).coeff (k : ℤ) :=
  (Classical.choose_spec
    (TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast (k : ℤ))).symm

/-- The constant term of the $q$-expansion of $j$ is $744$. -/
@[simp, grind =] theorem jLaurentIntCoeff_zero : jLaurentIntCoeff 0 = 744 :=
  Int.cast_injective (α := ℂ) (by simp)

/-- The $q^1$-coefficient of the $q$-expansion of $j$ is $196884$. -/
@[simp, grind =] theorem jLaurentIntCoeff_one : jLaurentIntCoeff 1 = 196884 :=
  Int.cast_injective (α := ℂ) (by simp)

private lemma qExpansion_qParam_mul_j_coeff_succ (k : ℕ) :
    (qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ)).coeff (k + 1) = (jLaurentIntCoeff k : ℂ) := by
  rw [← TauCeti.ModularForm.laurentQExpansion_j_coeff_natCast_sub_one, cast_jLaurentIntCoeff]
  congr 1; push_cast; ring

/-- The Laurent $q$-expansion of `j` as `LaurentSeries.simplePoleLaurent` of `jLaurentIntCoeff`. -/
theorem laurentQExpansion_j_eq_simplePoleLaurent :
    lqExp j = LaurentSeries.simplePoleLaurent ((Int.castRingHom ℂ) ∘ jLaurentIntCoeff) := by
  ext n; rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
      (by rw [TauCeti.ModularForm.orderTop_laurentQExpansion_j]; exact WithTop.coe_lt_coe.mpr hlt),
      LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩; simp

/-- The $m$-th modular Faber polynomial $\Phi_m(X) \in \mathbb{Z}[X]$ of $j$. -/
noncomputable def jFaberPoly (m : ℕ) : ℤ[X] := Polynomial.faberPoly jLaurentIntCoeff m

/-- Explicit definition of `ModularForm.jFaberPoly`. -/
theorem jFaberPoly_def (m : ℕ) : jFaberPoly m = Polynomial.faberPoly jLaurentIntCoeff m := by
  rw [jFaberPoly]

/-- Explicit closed form $\Phi_0(X) = 1$ in $\mathbb{Z}[X]$. -/
@[simp, grind =] theorem jFaberPoly_zero : jFaberPoly 0 = 1 := by
  rw [jFaberPoly_def, faberPoly_zero]

/-- Explicit closed form $\Phi_1(X) = X - 744$ in $\mathbb{Z}[X]$. -/
@[simp, grind =] theorem jFaberPoly_one : jFaberPoly 1 = X - 744 := by
  rw [jFaberPoly_def, faberPoly_one, jLaurentIntCoeff_zero]; rfl

/-- Explicit closed form $\Phi_2(X) = X^2 - 1488 X + 159768$ in $\mathbb{Z}[X]$. -/
theorem jFaberPoly_two : jFaberPoly 2 = X ^ 2 - 1488 * X + 159768 := by
  rw [jFaberPoly_def, faberPoly_succ_succ, Finset.Icc_eq_empty (by decide), Finset.sum_empty,
    sub_zero, faberPoly_one, jLaurentIntCoeff_zero, jLaurentIntCoeff_one]
  change (X - C (744 : ℤ)) * (X - C (744 : ℤ)) - C ((2 : ℤ) * 196884) = _
  simp only [map_mul, map_ofNat]; ring

/-- For $n \le 0$, the $q^n$-coefficient of $\Phi_m(j)$ is $\delta_{n, -m}$. -/
theorem laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos (m : ℕ) {n : ℤ} (hn : n ≤ 0) :
    (lqExp (fun τ ↦ aeval (j τ) (jFaberPoly m))).coeff n = if n = -(m : ℤ) then 1 else 0 := by
  rw [Polynomial.laurentQExpansion_aeval_j, laurentQExpansion_j_eq_simplePoleLaurent,
    ← eval₂_map, jFaberPoly_def, map_faberPoly]
  exact coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos
    ((algebraMap ℤ ℂ) ∘ jLaurentIntCoeff) m hn

private lemma tendsto_zero_atImInfty_of_nonpos_coeff_zero {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (h0 : ∀ n : ℤ, n ≤ 0 → (lqExp f).coeff n = 0) : Tendsto f atImInfty (𝓝 0) := by
  have hord : (0 : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer,
      HahnSeries.le_orderTop_iff_forall]; exact fun n hn ↦ h0 n (WithTop.coe_lt_coe.mp hn).le
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
    simpa using TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer
      (k := 0) (by simpa using hord)
  have hc0 : cuspFunction 1 f 0 = 0 :=
    (TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt han) ▸ h0 0 le_rfl
  exact (hc0 ▸ han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    fun τ ↦ eq_cuspFunction τ one_ne_zero hfper

private lemma eq_zero_of_nonpos_coeff_zero {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (h0 : ∀ n : ℤ, n ≤ 0 → (lqExp f).coeff n = 0) (τ : ℍ) : f τ = 0 :=
  TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty hf hinv
    (tendsto_zero_atImInfty_of_nonpos_coeff_zero
      (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by rw [← modular_T_smul]; exact hinv _ z)
      hmer h0) τ

/-- Uniqueness characterization of modular Faber polynomials over any commutative `ℂ`-algebra $S$
(`Algebra S ℂ`) with `Function.Injective (algebraMap S ℂ)`. -/
theorem eq_map_jFaberPoly_iff {S : Type*} [CommRing S] [Algebra S ℂ]
    (hS : Function.Injective (algebraMap S ℂ)) (m : ℕ) (P : S[X]) :
    P = (jFaberPoly m).map (Int.castRingHom S) ↔ ∀ n : ℤ, n ≤ 0 →
      (lqExp (fun τ ↦ aeval (j τ) P)).coeff n = if n = -(m : ℤ) then 1 else 0 := by
  have haeval (τ : ℍ) : aeval (j τ) ((jFaberPoly m).map (Int.castRingHom S)) =
      aeval (j τ) (jFaberPoly m) := by
    rw [aeval_def, eval₂_map, show (algebraMap S ℂ).comp (Int.castRingHom S) = algebraMap ℤ ℂ
      from RingHom.ext fun z ↦ map_intCast (algebraMap S ℂ) z]; rfl
  refine ⟨fun h n hn ↦ ?_, fun hP ↦ TauCeti.ModularForm.aeval_j_injective hS (funext fun τ ↦ ?_)⟩
  · subst h; rw [show (fun τ ↦ aeval (j τ) ((jFaberPoly m).map (Int.castRingHom S))) =
      fun τ ↦ aeval (j τ) (jFaberPoly m) from funext haeval]
    exact laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos m hn
  · dsimp only; rw [haeval]
    refine sub_eq_zero.mp <| eq_zero_of_nonpos_coeff_zero
      ((Polynomial.mdifferentiable_aeval_j P).sub
        (Polynomial.mdifferentiable_aeval_j (jFaberPoly m)))
      (fun γ z ↦ by simp only [Pi.sub_apply, TauCeti.ModularForm.j_smul_SL2Z])
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub
        (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
        (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly m))) (fun n hn ↦ ?_) τ
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub
      (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
      (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly m)), HahnSeries.coeff_sub,
      hP n hn, laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos m hn, sub_self]

/-- Integer specialization of `ModularForm.eq_map_jFaberPoly_iff`. -/
theorem eq_jFaberPoly_iff (m : ℕ) (P : ℤ[X]) : P = jFaberPoly m ↔ ∀ n : ℤ, n ≤ 0 →
    (lqExp (fun τ ↦ aeval (j τ) P)).coeff n = if n = -(m : ℤ) then 1 else 0 := by
  simpa using eq_map_jFaberPoly_iff (S := ℤ) Int.cast_injective m P

/-- Ramanujan's formula for the normalized derivative of $\Delta$: $D \Delta = E_2 \Delta$. -/
theorem normalizedDerivOfComplex_discriminant_faber_polynomial :
    D ModularForm.discriminant = EisensteinSeries.E2 * ModularForm.discriminant := by
  ext z
  have hev : ModularForm.discriminant ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ ModularForm.eta w ^ 24 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    simp [ModularForm.discriminant, ofComplex_apply_of_im_pos hw]
  have hlog := ModularForm.logDeriv_eta_eq_E2 z
  rw [logDeriv_apply, div_eq_iff (ModularForm.eta_ne_zero z.coe_im_pos)] at hlog
  simp only [normalizedDerivOfComplex, Pi.mul_apply, hev.deriv_eq, ModularForm.discriminant]
  rw [deriv_fun_pow (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet z.coe_im_pos) 24,
    hlog]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]; ring

/-- Ramanujan's derivative of the modular $j$-invariant: $D j = -E_4^2 E_6 / \Delta$. -/
theorem normalizedDerivOfComplex_j :
    D j = fun τ ↦ -(E₄ τ ^ 2 * E₆ τ) / ModularForm.discriminant τ := by
  have hΔhol : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  have hj : j * ModularForm.discriminant = ⇑E₄ ^ 3 := by
    ext τ; simp [TauCeti.ModularForm.j_apply,
      div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero τ)]
  have hD := congrArg D hj
  rw [normalizedDerivOfComplex_mul _ _ TauCeti.ModularForm.j_mdifferentiable hΔhol,
    normalizedDerivOfComplex_pow (⇑E₄) 3 (ModularFormClass.holo E₄),
    normalizedDerivOfComplex_discriminant_faber_polynomial, normalizedDerivOfComplex_E₄] at hD
  ext τ; have hτ := congrFun hD τ
  have h3 : ((3 : ℕ) : ℍ → ℂ) τ = 3 := rfl
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.sub_apply, h3,
    smul_eq_mul, TauCeti.ModularForm.j_apply] at hτ
  have hΔ := ModularForm.discriminant_ne_zero τ; field_simp [hΔ] at hτ ⊢; linear_combination hτ

/-- Weight-$2$ $\mathrm{SL}_2(\mathbb{Z})$-slash invariance of $D j$. -/
theorem normalizedDerivOfComplex_j_slash (γ : SL(2, ℤ)) : (D j) ∣[(2 : ℤ)] γ = D j := by
  have hinv : j ∣[(0 : ℤ)] γ = j := by
    ext τ; rw [ModularForm.SL_slash_apply, TauCeti.ModularForm.j_smul_SL2Z, neg_zero, zpow_zero,
      mul_one]
  have hD := normalizedDerivOfComplex_SL_slash (k := 0) TauCeti.ModularForm.j_mdifferentiable
    (γ := γ)
  rw [hinv] at hD; ext τ; simpa using (congrFun hD τ).symm

/-- Zero-locus characterization of $D j$: $D j(\tau) = 0 \iff j(\tau) = 0 \lor j(\tau) = 1728$. -/
theorem normalizedDerivOfComplex_j_eq_zero_iff (τ : ℍ) :
    D j τ = 0 ↔ j τ = 0 ∨ j τ = 1728 := by
  rw [normalizedDerivOfComplex_j, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, sq_eq_zero_iff,
    or_iff_left (ModularForm.discriminant_ne_zero τ),
    TauCeti.ModularForm.j_eq_zero_iff, TauCeti.ModularForm.j_eq_1728_iff]

/-- Positive vanishing witness for $D j$: $D j(i) = 0$. -/
theorem normalizedDerivOfComplex_j_I : D j UpperHalfPlane.I = 0 :=
  (normalizedDerivOfComplex_j_eq_zero_iff _).mpr (Or.inr TauCeti.ModularForm.j_I)

/-- Negative vanishing witness for $D j$: $D j(2i) \neq 0$. -/
theorem normalizedDerivOfComplex_j_two_mul_I_ne_zero : D j ⟨2 * Complex.I, by simp⟩ ≠ 0 := by
  have him_le (γ : SL(2, ℤ)) :
      (γ • UpperHalfPlane.ρ).im ≤ Real.sqrt 3 / 2 ∧ (γ • UpperHalfPlane.I).im ≤ 1 := by
    have hcd : ¬(γ 1 0 = 0 ∧ γ 1 1 = 0) := by
      rintro ⟨hc0, hd0⟩; have hd := Matrix.SpecialLinearGroup.det_coe γ
      rw [Matrix.det_fin_two, hc0, hd0] at hd; omega
    refine ⟨?_, ?_⟩
    · rw [ModularGroup.im_smul_eq_div_normSq, show (UpperHalfPlane.ρ : ℍ).im = Real.sqrt 3 / 2
        from rfl]
      refine div_le_self (by positivity) ?_; rw [ModularGroup.denom_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.mul_im, coe_re, coe_im, zero_mul, sub_zero, add_zero,
        UpperHalfPlane.re_ρ, show (UpperHalfPlane.ρ : ℍ).im = Real.sqrt 3 / 2 from rfl]
      have hpos : (2 : ℝ) ≤ (((γ 1 0 - γ 1 1) ^ 2 + γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) :=
        mod_cast show (2 : ℤ) ≤ (γ 1 0 - γ 1 1) ^ 2 + γ 1 0 ^ 2 + γ 1 1 ^ 2 by
          by_contra! hlt; exact hcd ⟨by nlinarith, by nlinarith⟩
      push_cast at hpos; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · rw [ModularGroup.im_smul_eq_div_normSq, UpperHalfPlane.I_im]
      refine div_le_self zero_le_one ?_; rw [ModularGroup.denom_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.mul_im, coe_I, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, zero_add, add_zero]
      have hpos : (1 : ℝ) ≤ ((γ 1 0 ^ 2 + γ 1 1 ^ 2 : ℤ) : ℝ) :=
        mod_cast show (1 : ℤ) ≤ γ 1 0 ^ 2 + γ 1 1 ^ 2 by
          by_contra! hlt; exact hcd ⟨by nlinarith, by nlinarith⟩
      push_cast at hpos; nlinarith
  set τ₀ : ℍ := ⟨2 * Complex.I, by simp⟩
  rw [ne_eq, normalizedDerivOfComplex_j_eq_zero_iff]; rintro (hj0 | hj1728)
  · obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp (TauCeti.ModularForm.j_ρ.trans hj0.symm)
    have hτ₀ : (γ • UpperHalfPlane.ρ).im = 2 := by rw [hγ]; simp [τ₀]
    nlinarith [(him_le γ).1, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  · obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp (TauCeti.ModularForm.j_I.trans hj1728.symm)
    have hτ₀ : (γ • UpperHalfPlane.I).im = 2 := by rw [hγ]; simp [τ₀]
    linarith [(him_le γ).2]

/-- Canonical Faber expansion $f(\tau) = \sum_{m=0}^N a(-m)\,\Phi_m(j(\tau))$ of weakly holomorphic
level-one modular functions with pole order at most $N$ at $i\infty$. -/
theorem eq_sum_laurentQExpansion_coeff_jFaberPoly {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0) (τ : ℍ) :
    f τ = ∑ m ∈ Finset.range (N + 1),
      (lqExp f).coeff (-(m : ℤ)) * aeval (j τ) (jFaberPoly m) := by
  set P : ℂ[X] := ∑ m ∈ Finset.range (N + 1),
    C ((lqExp f).coeff (-(m : ℤ))) * (jFaberPoly m).map (Int.castRingHom ℂ)
  have hP_eval (z : ℍ) : aeval (j z) P = ∑ m ∈ Finset.range (N + 1),
      (lqExp f).coeff (-(m : ℤ)) * aeval (j z) (jFaberPoly m) := by
    simp only [P, map_sum, map_mul, aeval_C]
    exact Finset.sum_congr rfl fun m _ ↦ by congr 1; rw [aeval_def, eval₂_map]; rfl
  rw [← hP_eval τ]
  refine sub_eq_zero.mp <| eq_zero_of_nonpos_coeff_zero
    (hf.sub (Polynomial.mdifferentiable_aeval_j P))
    (fun γ z ↦ by simp only [Pi.sub_apply, hinv, TauCeti.ModularForm.j_smul_SL2Z])
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hmer
      (Polynomial.meromorphicAt_cuspFunction_aeval_j P)) (fun n hn ↦ ?_) τ
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub hmer
    (Polynomial.meromorphicAt_cuspFunction_aeval_j P), HahnSeries.coeff_sub,
    Polynomial.laurentQExpansion_aeval_j]
  let evJ := eval₂RingHom (HahnSeries.C.comp (algebraMap ℂ ℂ)) (lqExp j)
  have hP_coeff : (evJ P).coeff n = ∑ m ∈ Finset.range (N + 1),
      (lqExp f).coeff (-(m : ℤ)) * (if n = -(m : ℤ) then 1 else 0) := by
    rw [show P = _ from rfl, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [evJ, map_mul, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      smul_eq_mul, eval₂_map]; congr 1
    rw [show eval₂ ((HahnSeries.C.comp (RingHom.id ℂ)).comp (Int.castRingHom ℂ)) (lqExp j)
        (jFaberPoly m) = lqExp (fun z ↦ aeval (j z) (jFaberPoly m)) by
        rw [Polynomial.laurentQExpansion_aeval_j, RingHom.comp_id]; rfl,
      laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos m hn]
  change _ - (evJ P).coeff n = 0; rw [hP_coeff]
  rcases lt_or_ge n (-(N : ℤ)) with hlt | hge
  · rw [TauCeti.UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg hN hlt,
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega), mul_zero], sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by rw [ite_eq_right (by omega), mul_zero])
      (absurd hk)]; simp

/-- As $\mathrm{Im}\,\tau \to \infty$, $\Phi_m(j(\tau)) - e^{-2\pi i m \tau} \to 0$ ($m \ge 1$). -/
theorem tendsto_aeval_j_jFaberPoly_sub_exp_atImInfty {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun τ : ℍ ↦ aeval (j τ) (jFaberPoly m) -
      Complex.exp (-2 * Real.pi * Complex.I * m * τ)) atImInfty (𝓝 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  set qInvPow : ℍ → ℂ := fun τ ↦ (𝕢 1 τ ^ (d + 1))⁻¹
  have hq_eq (τ : ℍ) : qInvPow τ = Complex.exp (-2 * Real.pi * Complex.I * (d + 1 : ℕ) * τ) := by
    simp only [qInvPow, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ← Complex.exp_natCast_mul, ← Complex.exp_neg]; congr 1; ring
  have h1 := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow 1 (d + 1)
  have hq_mer : MeromorphicAt (cuspFunction 1 qInvPow) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv h1.meromorphicAt
  have hq_laurent : lqExp qInvPow = HahnSeries.single (-((d + 1 : ℕ) : ℤ)) 1 := by
    rw [show qInvPow = (fun τ : ℍ ↦ 𝕢 1 τ ^ (d + 1))⁻¹ from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_inv h1.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt h1,
      TauCeti.UpperHalfPlane.qExpansion_qParam_pow one_pos (d + 1),
      HahnSeries.ofPowerSeries_X_pow]
    exact inv_eq_of_mul_eq_one_right (by simp [HahnSeries.single_mul_single])
  have hfper : Function.Periodic
      (((fun τ : ℍ ↦ aeval (j τ) (jFaberPoly (d + 1))) - qInvPow) ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      have hj_per : j ((1 : ℝ) +ᵥ τ) = j τ := by
        rw [← modular_T_smul]; exact TauCeti.ModularForm.j_smul_SL2Z _ τ
      have hq_per : 𝕢 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = 𝕢 1 (τ : ℂ) := by
        simp only [coe_vadd, Complex.ofReal_one, Function.Periodic.qParam, div_one, mul_add,
          mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      simp only [Pi.sub_apply, qInvPow, hj_per, hq_per]
  exact (tendsto_zero_atImInfty_of_nonpos_coeff_zero hfper
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub
      (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly (d + 1))) hq_mer)
    fun n hn ↦ by
      rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub
        (Polynomial.meromorphicAt_cuspFunction_aeval_j (jFaberPoly (d + 1))) hq_mer,
        HahnSeries.coeff_sub, laurentQExpansion_aeval_j_jFaberPoly_coeff_of_nonpos (d + 1) hn,
        hq_laurent, HahnSeries.coeff_single]
      split_ifs <;> ring).congr fun τ ↦ by rw [Pi.sub_apply, hq_eq]

private theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (D f) = PowerSeries.X * d⁄dX (qExpansion 1 f) := by
  have hanF := analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hdiff := differentiableOn_cuspFunction_ball one_pos hfper hfhol hfbdd
  have hcusp : cuspFunction 1 (D f) =ᶠ[𝓝[≠] 0] fun q ↦ q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (mem_ball_zero_iff.mp hqb) hq
    set τ : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqτ : 𝕢 1 (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq
    rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    have hev : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] (cuspFunction 1 f) ∘ (𝕢 1) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw,
        ← eq_cuspFunction ⟨w, hw⟩ one_ne_zero hfper]
    have hd1 : DifferentiableAt ℂ (cuspFunction 1 f) (𝕢 1 (τ : ℂ)) :=
      hqτ ▸ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hqb)
    have hd2 : HasDerivAt (𝕢 1) (2 * Real.pi * Complex.I * 𝕢 1 (τ : ℂ)) (τ : ℂ) := by
      simpa [mul_comm, Complex.ofReal_one, div_one] using
        TauCeti.Periodic.hasDerivAt_qParam 1 (τ : ℂ)
    rw [normalizedDerivOfComplex, hev.deriv_eq, (hd1.hasDerivAt.comp (τ : ℂ) hd2).deriv, hqτ]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcusp0 := TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hcusp
    (continuousAt_id.mul hanF.deriv.continuousAt)
  ext m; rcases m with _ | m; · simp [UpperHalfPlane.qExpansion_coeff, hcusp0.eq_of_nhds]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, UpperHalfPlane.qExpansion_coeff,
    UpperHalfPlane.qExpansion_coeff, hcusp0.iteratedDeriv_eq,
    iteratedDeriv_fun_mul (f := fun q ↦ q) contDiffAt_id hanF.deriv.contDiffAt,
    Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, iteratedDeriv_fun_id_zero,
      ite_true, mul_one, Nat.add_sub_cancel, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    have hfac : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : (m : ℂ) + 1 ≠ 0 := mod_cast m.succ_ne_zero; field_simp [hfac, hm1]
  · intro i _ hi; rw [iteratedDeriv_fun_id_zero, ite_eq_right hi, mul_zero, zero_mul]
  · exact absurd (Finset.mem_range.mpr (by omega))

/-- Laurent $q$-expansion of $D j$ at $i\infty$: $-q^{-1} + \sum_{k=1}^\infty k\,c_j(k)\,q^k$. -/
theorem laurentQExpansion_normalizedDerivOfComplex_j :
    lqExp (D j) = HahnSeries.single (-1) (-1 : ℂ) +
      (PowerSeries.mk (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else (k : ℂ) * jLaurentIntCoeff k) :
        LaurentSeries ℂ) := by
  have hDq : D (fun τ : ℍ ↦ 𝕢 1 τ) = fun τ : ℍ ↦ 𝕢 1 τ := by
    ext τ
    have heq : (fun τ : ℍ ↦ 𝕢 1 τ) ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] 𝕢 1 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp [ofComplex_apply_of_im_pos hw]
    rw [normalizedDerivOfComplex, heq.deriv_eq, TauCeti.Periodic.deriv_qParam, Complex.ofReal_one,
      div_one]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hprod : (fun τ : ℍ ↦ 𝕢 1 τ ^ 1 * D j τ) =
      D (fun τ : ℍ ↦ 𝕢 1 τ * j τ) - fun τ : ℍ ↦ 𝕢 1 τ * j τ := by
    have hmul := normalizedDerivOfComplex_mul (fun τ : ℍ ↦ 𝕢 1 τ) j
      (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe)
      TauCeti.ModularForm.j_mdifferentiable
    rw [hDq] at hmul; ext τ; have hτ := congrFun hmul τ
    simp only [pow_one, Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at hτ ⊢; linear_combination -hτ
  have han_qj := TauCeti.ModularForm.analyticAt_cuspFunction_qParam_mul_j
  have hDFper : Function.Periodic ((D fun τ : ℍ ↦ 𝕢 1 τ * j τ) ∘ ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp only [normalizedDerivOfComplex, coe_vadd, Complex.ofReal_one]; congr 1
      have hd := congrArg (fun g ↦ deriv g (τ : ℂ))
        (funext TauCeti.ModularForm.periodic_qParam_mul_j_comp_ofComplex)
      rwa [deriv_comp_add_const, add_comm] at hd
  have han_Dqj := analyticAt_cuspFunction_zero one_pos hDFper
    (normalizedDerivOfComplex_mdifferentiable TauCeti.ModularForm.mdifferentiable_qParam_mul_j)
    (isBoundedAtImInfty_normalizedDerivOfComplex TauCeti.ModularForm.mdifferentiable_qParam_mul_j
      TauCeti.ModularForm.isBoundedAtImInfty_qParam_mul_j)
  have han_prod : AnalyticAt ℂ (cuspFunction 1 fun τ : ℍ ↦ 𝕢 1 τ ^ 1 * D j τ) 0 := by
    rw [hprod]; exact (han_Dqj.sub han_qj).congr
      (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
        (TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· - ·) _ _)
        (han_Dqj.sub han_qj).continuousAt).symm
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul one_pos han_prod,
    hprod, UpperHalfPlane.qExpansion_sub han_Dqj han_qj,
    qExpansion_normalizedDerivOfComplex TauCeti.ModularForm.periodic_qParam_mul_j_comp_ofComplex
      TauCeti.ModularForm.mdifferentiable_qParam_mul_j
      TauCeti.ModularForm.isBoundedAtImInfty_qParam_mul_j]
  ext n; rw [Nat.cast_one, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    PowerSeries.coeff_coe, HahnSeries.coeff_add, HahnSeries.coeff_single, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · simp [show n + 1 < 0 by omega, show n < 0 by omega, hlt.ne]
  · have h0 := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0; simp [h0]
  · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ n by omega) with rfl | hpos
    · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        qExpansion_qParam_mul_j_coeff_succ 0]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
        show (((k + 1 : ℕ) : ℤ) + 1).natAbs = k + 2 by omega,
        show ((k + 1 : ℕ) : ℤ).natAbs = k + 1 by omega, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, qExpansion_qParam_mul_j_coeff_succ (k + 1),
        PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero k)]; push_cast; ring

/-- The shifted $j$-series $\widetilde{\mathfrak{j}}(p) = 1 + \sum_{k=0}^\infty c_j(k) p^{k+1}$. -/
noncomputable def shiftedJPowerSeries : PowerSeries ℂ :=
  1 + PowerSeries.mk fun n ↦ match n with | 0 => 0 | k + 1 => (jLaurentIntCoeff k : ℂ)

/-- Explicit definition of `ModularForm.shiftedJPowerSeries`. -/
theorem shiftedJPowerSeries_def : shiftedJPowerSeries =
    1 + PowerSeries.mk fun n ↦ match n with | 0 => 0 | k + 1 => (jLaurentIntCoeff k : ℂ) :=
  congrArg _ rfl

/-- As a formal Laurent series, `ModularForm.shiftedJPowerSeries` equals $p\,\mathfrak{j}(p)$. -/
theorem coe_shiftedJPowerSeries :
    (shiftedJPowerSeries : LaurentSeries ℂ) = HahnSeries.single 1 1 * lqExp j := by
  have hq : shiftedJPowerSeries = qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * j τ) := by
    refine PowerSeries.ext fun n ↦ ?_; rcases n with _ | k
    · have h0 := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0; simp [shiftedJPowerSeries, h0]
    · rw [shiftedJPowerSeries, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
        zero_add, PowerSeries.coeff_mk, qExpansion_qParam_mul_j_coeff_succ]
  rw [hq, TauCeti.ModularForm.laurentQExpansion_j, ← mul_assoc, HahnSeries.single_mul_single]; simp

/-- The shifted numerator series $\widetilde{N}(p) = 1 - \sum_{k=1}^\infty k\,c_j(k)\,p^{k+1}$. -/
noncomputable def shiftedNegDerivJPowerSeries : PowerSeries ℂ :=
  1 - PowerSeries.mk fun n ↦ match n with
    | 0 | 1 => 0 | k + 2 => ((k + 1 : ℕ) : ℂ) * (jLaurentIntCoeff (k + 1) : ℂ)

/-- Explicit definition of `ModularForm.shiftedNegDerivJPowerSeries`. -/
theorem shiftedNegDerivJPowerSeries_def : shiftedNegDerivJPowerSeries =
    1 - PowerSeries.mk fun n ↦ match n with
      | 0 | 1 => 0 | k + 2 => ((k + 1 : ℕ) : ℂ) * (jLaurentIntCoeff (k + 1) : ℂ) :=
  congrArg _ rfl

/-- As a formal Laurent series, `shiftedNegDerivJPowerSeries` equals $p\,(-D\mathfrak{j}(p))$. -/
theorem coe_shiftedNegDerivJPowerSeries :
    (shiftedNegDerivJPowerSeries : LaurentSeries ℂ) = HahnSeries.single 1 1 * (-lqExp (D j)) := by
  rw [laurentQExpansion_normalizedDerivOfComplex_j, neg_add, mul_add]; ext n
  rw [PowerSeries.coeff_coe, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul,
    HahnSeries.coeff_neg, HahnSeries.coeff_single, HahnSeries.coeff_single_mul, one_mul,
    HahnSeries.coeff_neg, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with hlt | hge
  · simp [hlt, show n - 1 < 0 by omega, show n - 1 ≠ -1 by omega]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rcases m with _ | _ | k <;> [simp [shiftedNegDerivJPowerSeries];
      simp [shiftedNegDerivJPowerSeries]; skip]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), neg_zero, zero_add,
      ite_eq_right (by omega), show ((k + 2 : ℕ) : ℤ).natAbs = k + 1 + 1 from rfl,
      show (((k + 2 : ℕ) : ℤ) - 1).natAbs = k + 1 by omega, shiftedNegDerivJPowerSeries, map_sub,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (k + 1)), zero_sub,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero k)]

/-- Asai--Kaneko--Ninomiya identity: for every $z \in \mathbb{H}$,
$\bigl(\sum_{m=0}^\infty \Phi_m(j(z))\,p^m\bigr)\bigl(\widetilde{\mathfrak{j}}(p) - j(z)\,p\bigr)
 = \widetilde{N}(p)$. -/
theorem jFaberPoly_generating_series_mul (z : ℍ) :
    (PowerSeries.mk fun m ↦ aeval (j z) (jFaberPoly m)) *
        (shiftedJPowerSeries - PowerSeries.C (j z) * PowerSeries.X) =
      shiftedNegDerivJPowerSeries := by
  let evz : ℤ[X] →+* ℂ := (aeval (j z)).toRingHom
  have h := map_faberPoly_generating_series jLaurentIntCoeff evz
  rw [show (PowerSeries.mk fun m ↦ evz (faberPoly jLaurentIntCoeff m)) =
      PowerSeries.mk fun m ↦ aeval (j z) (jFaberPoly m) by ext; simp [evz, jFaberPoly_def]] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; refine PowerSeries.ext fun n ↦ ?_; rcases n with _ | _ | k
    · simp [shiftedJPowerSeries]
    · have hevz : evz (C (jLaurentIntCoeff 0) - X) = (jLaurentIntCoeff 0 : ℂ) - j z := by
        rw [map_sub]; change aeval (j z) (C (jLaurentIntCoeff 0)) - aeval (j z) X = _
        rw [aeval_C, aeval_X, eq_intCast]
      rw [hevz]; simp [shiftedJPowerSeries]
    · change PowerSeries.coeff (k + 2) _ = PowerSeries.coeff (k + 2) _
      rw [map_sub, shiftedJPowerSeries, map_add, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (k + 1)), zero_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, sub_zero,
        coeff_add_two_one_add_C_mul_X_add_shiftTwoPS]
      change _ = aeval (j z) (C (jLaurentIntCoeff (k + 1))); rw [aeval_C, eq_intCast]
  · refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | k <;> simp [shiftedNegDerivJPowerSeries, shiftTwoPS,
      PowerSeries.coeff_one, evz]
end ModularForm
end

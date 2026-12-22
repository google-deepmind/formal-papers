module

public import Mathlib.RingTheory.PowerSeries.Exp
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

/-!
# Umbral Calculus: Linear Functionals, Umbral Operators, and Polynomial Antiderivatives

This module develops the foundations of formal umbral calculus over commutative `ℚ`-algebras `K`
under standard Lean axioms: the umbral pairing between formal power series `K⟦X⟧` and polynomials
`K[X]`, the linear isomorphism `K⟦X⟧ ≃ₗ[K] Module.Dual K K[X]`, the power-series and polynomial
expansion theorems, the umbral operator algebra action `K⟦X⟧ →ₐ[K] Module.End K K[X]` with the
Pincherle derivative identity, and formal polynomial antiderivatives paired with `(e^{yX} - 1)/X`.

## Main declarations

* `PaperLib.PowerSeries.umbralPair`, `PaperLib.PowerSeries.umbralPair_def`,
  `PaperLib.PowerSeries.umbralPairBilin`, `PaperLib.PowerSeries.umbralPair_ext`,
  `PaperLib.PowerSeries.umbralDualEquiv`, `PaperLib.PowerSeries.eq_coeff_umbralPair_div_factorial`,
  `PaperLib.PowerSeries.hasSum_umbralPair_div_factorial`,
  `PaperLib.Polynomial.eq_sum_umbralPair_X_pow`,
  `PaperLib.PowerSeries.umbralPair_X_pow_eq_eval_zero_iterate_derivative`.
* `PaperLib.PowerSeries.umbralAct`, `PaperLib.PowerSeries.umbralAct_def`,
  `PaperLib.PowerSeries.umbralOp`, `PaperLib.PowerSeries.umbralAct_eq_sum_of_le`,
  `PaperLib.PowerSeries.umbralAct_mul`, `PaperLib.PowerSeries.umbralAct_rescale_exp`,
  `PaperLib.PowerSeries.umbralPair_mul_left`, `PaperLib.PowerSeries.umbralPair_derivative_left`,
  `PaperLib.PowerSeries.umbralAct_X_mul`, `PaperLib.PowerSeries.natDegree_umbralAct_le`,
  `PaperLib.PowerSeries.degree_umbralAct_of_constantCoeff_isUnit`,
  `PaperLib.PowerSeries.natDegree_umbralAct_of_constantCoeff_isUnit`.
* `PaperLib.Polynomial.antideriv`, `PaperLib.Polynomial.antideriv_def`,
  `PaperLib.Polynomial.antiderivLinearMap`, `PaperLib.Polynomial.derivative_antideriv`,
  `PaperLib.Polynomial.eval_zero_antideriv`, `PaperLib.Polynomial.antideriv_unique`,
  `PaperLib.Polynomial.antideriv_derivative`, `PaperLib.PowerSeries.expSubOneDivX`,
  `PaperLib.PowerSeries.expSubOneDivX_def`, `PaperLib.PowerSeries.X_mul_expSubOneDivX`,
  `PaperLib.PowerSeries.umbralPair_rescale_exp_sub_one`,
  `PaperLib.PowerSeries.umbralPair_expSubOneDivX`, `PaperLib.PowerSeries.umbralAct_expSubOneDivX`.

## References

* G.-C. Rota, D. Kahaner, and A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. **42** (1973), 684–760.
  `doi:10.1016/0022-247X(73)90172-8`
* S. Roman, *The theory of the umbral calculus. I*, J. Math. Anal. Appl. **87** (1982), 58–115.
  `doi:10.1016/0022-247X(82)90154-8`
* S. Roman, *The Umbral Calculus*, Pure and Applied Mathematics **111**, Academic Press, 1984.
  ISBN `0-12-594380-6`
* F. A. Costabile, *Modern Umbral Calculus*, De Gruyter, 2019.
  `doi:10.1515/9783110652925`
* Serkan Araci, Xiangxing Kong, Mehmet Acikgoz, Erdoğan Şen, *A New Approach to Multivariate
  q-Euler polynomials by using Umbral calculus*, arXiv:1211.4062 (2012) (source licensed under
  CC BY 3.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open scoped Nat Polynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### 1. Umbral Pairing and Dual Isomorphism -/

section UmbralPairSemiring
variable {K : Type*} [Semiring K]

/-- The umbral pairing `⟨f | p⟩` of a formal power series `f ∈ K⟦X⟧` and a polynomial
`p ∈ K[X]`, defined as the moment functional with moments `n ! * coeff n f`. -/
def umbralPair (f : K⟦X⟧) (p : K[X]) : K :=
  _root_.PaperLib.Polynomial.momentFunctional (fun n ↦ (n ! : K) * coeff n f) p

theorem umbralPair_def (f : K⟦X⟧) (p : K[X]) :
    umbralPair f p = momentFunctional (fun n ↦ (n ! : K) * coeff n f) p := by
  rfl

theorem umbralPair_X_pow_right (f : K⟦X⟧) (n : ℕ) :
    umbralPair f (_root_.Polynomial.X ^ n : K[X]) = (n ! : K) * coeff n f :=
  _root_.PaperLib.Polynomial.momentFunctional_X_pow _ n

@[simp, grind =] theorem umbralPair_zero_right (f : K⟦X⟧) : umbralPair f 0 = 0 :=
  (_root_.PaperLib.Polynomial.momentFunctional _).map_zero

@[simp, grind =] theorem umbralPair_add_right (f : K⟦X⟧) (p q : K[X]) :
    umbralPair f (p + q) = umbralPair f p + umbralPair f q :=
  (_root_.PaperLib.Polynomial.momentFunctional _).map_add p q

@[simp, grind =] theorem umbralPair_smul_right (c : K) (f : K⟦X⟧) (p : K[X]) :
    umbralPair f (c • p) = c * umbralPair f p := by simp [umbralPair_def, smul_eq_mul]

@[simp, grind =] theorem umbralPair_zero_left (p : K[X]) : umbralPair (0 : K⟦X⟧) p = 0 := by
  simp [umbralPair_def, _root_.PaperLib.Polynomial.momentFunctional_apply]

@[simp, grind =] theorem umbralPair_add_left (f g : K⟦X⟧) (p : K[X]) :
    umbralPair (f + g) p = umbralPair f p + umbralPair g p := by
  simp only [umbralPair_def, _root_.PaperLib.Polynomial.momentFunctional_apply, map_add, mul_add,
    Finset.sum_add_distrib]

@[simp, grind =] theorem umbralPair_X_pow_X_pow (n k : ℕ) :
    umbralPair (X ^ n : K⟦X⟧) (_root_.Polynomial.X ^ k : K[X]) =
      (n ! : K) * if n = k then 1 else 0 := by
  rw [umbralPair_X_pow_right, coeff_X_pow]
  by_cases h : n = k
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

@[grind =] theorem umbralPair_one_X_pow (n : ℕ) :
    umbralPair (1 : K⟦X⟧) (_root_.Polynomial.X ^ n : K[X]) = if n = 0 then 1 else 0 := by
  rw [umbralPair_X_pow_right, coeff_one]
  split_ifs with h <;> simp [h]

@[simp, grind =] theorem umbralPair_one (p : K[X]) : umbralPair (1 : K⟦X⟧) p = p.eval 0 := by
  rw [umbralPair_def, _root_.PaperLib.Polynomial.momentFunctional_apply,
    ← _root_.Polynomial.coeff_zero_eq_eval_zero]
  by_cases hp0 : 0 ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd hp0 h
  · rw [_root_.Polynomial.notMem_support_iff.mp hp0]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ hp0 (h ▸ hk)
    simp [hk0]

/-- Evaluation of `⟨X ^ k | p⟩` via the `k`-th iterated polynomial derivative at `0`. -/
theorem umbralPair_X_pow_eq_eval_zero_iterate_derivative (k : ℕ) (p : K[X]) :
    umbralPair (X ^ k : K⟦X⟧) p = (_root_.Polynomial.derivative^[k] p).eval 0 := by
  rw [umbralPair_def, _root_.PaperLib.Polynomial.momentFunctional_apply,
    ← _root_.Polynomial.coeff_zero_eq_eval_zero, _root_.Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [coeff_X_pow, ite_true, mul_one]
      exact (Nat.cast_commute (k !) (p.coeff k)).eq.symm
    · intro i _ hik; simp [hik]
    · intro h; exact absurd hk h
  · rw [_root_.Polynomial.notMem_support_iff.mp hk, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
    simp [hik]

/-- Evaluation of `⟨X ^ k | p⟩` as `⟨1 | derivative^[k] p⟩`. -/
theorem umbralPair_X_pow_eq_umbralPair_one_iterate_derivative (k : ℕ) (p : K[X]) :
    umbralPair (X ^ k : K⟦X⟧) p = umbralPair (1 : K⟦X⟧) (_root_.Polynomial.derivative^[k] p) := by
  rw [umbralPair_X_pow_eq_eval_zero_iterate_derivative, umbralPair_one]

end UmbralPairSemiring

section UmbralPairCommSemiring
variable {K : Type*} [CommSemiring K]

@[simp, grind =] theorem umbralPair_smul_left (c : K) (f : K⟦X⟧) (p : K[X]) :
    umbralPair (c • f) p = c * umbralPair f p := by
  simp only [umbralPair_def, momentFunctional_apply, coeff_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp, grind =] theorem umbralPair_C_left (c : K) (p : K[X]) :
    umbralPair (C c) p = c * p.eval 0 := by
  rw [← mul_one (C c), ← smul_eq_C_mul, umbralPair_smul_left, umbralPair_one]

/-- The umbral pairing `K⟦X⟧ →ₗ[K] K[X] →ₗ[K] K` as a `K`-bilinear map. -/
def umbralPairBilin : K⟦X⟧ →ₗ[K] K[X] →ₗ[K] K where
  toFun f :=
    { toFun := umbralPair f
      map_add' := umbralPair_add_right f
      map_smul' := fun c p ↦ by simp }
  map_add' f g := LinearMap.ext fun p ↦ umbralPair_add_left f g p
  map_smul' c f := LinearMap.ext fun p ↦ by simp

@[simp, grind =] theorem umbralPairBilin_apply (f : K⟦X⟧) (p : K[X]) :
    umbralPairBilin f p = umbralPair f p := by rfl

end UmbralPairCommSemiring

section UmbralPairCommRing
variable {K : Type*} [CommRing K]

@[simp, grind =] theorem umbralPair_neg_left (f : K⟦X⟧) (p : K[X]) :
    umbralPair (-f) p = -umbralPair f p := DFunLike.congr_fun (umbralPairBilin.map_neg f) p

@[simp, grind =] theorem umbralPair_neg_right (f : K⟦X⟧) (p : K[X]) :
    umbralPair f (-p) = -umbralPair f p := (umbralPairBilin f).map_neg p

@[simp, grind =] theorem umbralPair_sub_left (f g : K⟦X⟧) (p : K[X]) :
    umbralPair (f - g) p = umbralPair f p - umbralPair g p :=
  DFunLike.congr_fun (umbralPairBilin.map_sub f g) p

@[simp, grind =] theorem umbralPair_sub_right (f : K⟦X⟧) (p q : K[X]) :
    umbralPair f (p - q) = umbralPair f p - umbralPair f q := (umbralPairBilin f).map_sub p q

end UmbralPairCommRing

private lemma algebraMap_inv_factorial_mul {K : Type*} [CommSemiring K] [Algebra ℚ K] (n : ℕ) :
    algebraMap ℚ K (1 / n !) * (n ! : K) = 1 := by
  have hcast : (n ! : K) = algebraMap ℚ K (n ! : ℚ) := (map_natCast (algebraMap ℚ K) (n !)).symm
  rw [hcast, ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one]

private lemma mul_algebraMap_inv_factorial {K : Type*} [CommSemiring K] [Algebra ℚ K] (n : ℕ) :
    (n ! : K) * algebraMap ℚ K (1 / n !) = 1 := by
  rw [mul_comm, algebraMap_inv_factorial_mul]

section UmbralPairAlgebra
variable {K : Type*} [CommRing K] [Algebra ℚ K]

@[simp, grind =] theorem umbralPair_rescale_exp (y : K) (p : K[X]) :
    umbralPair (rescale y (exp K)) p = p.eval y := by
  change umbralPairBilin (rescale y (exp K)) p = _root_.Polynomial.leval y p
  suffices h : umbralPairBilin (rescale y (exp K)) = _root_.Polynomial.leval y from
    DFunLike.congr_fun h p
  rw [_root_.PaperLib.Polynomial.linearMap_ext_X_pow]
  intro n
  rw [umbralPairBilin_apply, umbralPair_X_pow_right, coeff_rescale, coeff_exp,
    _root_.Polynomial.leval_apply, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    mul_left_comm, mul_algebraMap_inv_factorial, mul_one]

/-- Two power series with identical umbral pairings on all monomials `X ^ n` are equal. -/
theorem umbralPair_ext {f g : K⟦X⟧}
    (h : ∀ n : ℕ,
      umbralPair f (_root_.Polynomial.X ^ n : K[X]) =
        umbralPair g (_root_.Polynomial.X ^ n : K[X])) :
    f = g := by
  ext n
  have hn := congrArg (algebraMap ℚ K (1 / n !) * ·) (h n)
  simpa only [umbralPair_X_pow_right, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul] using hn

/-- The canonical `K`-linear isomorphism identifying formal power series `K⟦X⟧` with the
algebraic dual `Module.Dual K K[X]` via `f ↦ (p ↦ umbralPair f p)`. -/
def umbralDualEquiv : K⟦X⟧ ≃ₗ[K] Module.Dual K K[X] where
  toFun f := umbralPairBilin f
  map_add' f g := umbralPairBilin.map_add f g
  map_smul' c f := umbralPairBilin.map_smul c f
  invFun L := mk fun n ↦ algebraMap ℚ K (1 / n !) * L (_root_.Polynomial.X ^ n)
  left_inv f := by
    ext n
    dsimp only
    rw [coeff_mk, umbralPairBilin_apply, umbralPair_X_pow_right, ← mul_assoc,
      algebraMap_inv_factorial_mul, one_mul]
  right_inv L := by
    rw [_root_.PaperLib.Polynomial.linearMap_ext_X_pow]
    intro n
    dsimp only
    rw [umbralPairBilin_apply, umbralPair_X_pow_right, coeff_mk, ← mul_assoc,
      mul_algebraMap_inv_factorial, one_mul]

@[simp, grind =] theorem umbralDualEquiv_apply (f : K⟦X⟧) (p : K[X]) :
    umbralDualEquiv f p = umbralPair f p := by rfl

@[simp, grind =] theorem umbralDualEquiv_symm_apply (L : Module.Dual K K[X]) (n : ℕ) :
    coeff n (umbralDualEquiv.symm L) =
      algebraMap ℚ K (1 / n !) * L (_root_.Polynomial.X ^ n) := by
  dsimp [umbralDualEquiv]; exact coeff_mk n _

/-- **Power-Series Coefficient Expansion**: every coefficient `coeff n f` equals
`(1 / n !) * ⟨f | X ^ n⟩`. -/
theorem eq_coeff_umbralPair_div_factorial (f : K⟦X⟧) (n : ℕ) :
    coeff n f = algebraMap ℚ K (1 / n !) * umbralPair f (_root_.Polynomial.X ^ n : K[X]) := by
  rw [umbralPair_X_pow_right, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul]

section Topology
open scoped _root_.PowerSeries.WithPiTopology
/-- **Topological Power-Series Expansion**: in the coefficientwise product topology on `K⟦X⟧`,
every `f` is the infinite sum of `monomial k ((1 / k !) * ⟨f | X ^ k⟩)`. -/
theorem hasSum_umbralPair_div_factorial [TopologicalSpace K] (f : K⟦X⟧) :
    HasSum
      (fun k ↦
        monomial k (algebraMap ℚ K (1 / k !) * umbralPair f (_root_.Polynomial.X ^ k))) f := by
  simpa only [← eq_coeff_umbralPair_div_factorial] using hasSum_of_monomials_self f
end Topology

end UmbralPairAlgebra
end PaperLib.PowerSeries

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- **Polynomial Umbral Expansion**: every polynomial `p ∈ K[X]` expands as
`∑ k ≤ p.natDegree, ((1 / k !) * ⟨X ^ k | p⟩) • X ^ k`. -/
theorem eq_sum_umbralPair_X_pow {K : Type*} [CommRing K] [Algebra ℚ K] (p : K[X]) :
    p = ∑ k ∈ Finset.range (p.natDegree + 1),
      (algebraMap ℚ K (1 / k !) *
        PaperLib.PowerSeries.umbralPair (_root_.PowerSeries.X ^ k) p) • X ^ k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PaperLib.PowerSeries.umbralPair_X_pow_eq_eval_zero_iterate_derivative,
    ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, ← mul_assoc, PaperLib.PowerSeries.algebraMap_inv_factorial_mul, one_mul,
    smul_eq_C_mul]
end PaperLib.Polynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### 2. Umbral Operator Action and Pincherle Derivative -/

section UmbralActSemiring
variable {K : Type*} [Semiring K]

/-- The umbral operator action `f(D) p = ∑_{k=0}^{\deg p} coeff k f • derivative^[k] p` of a
formal power series `f ∈ K⟦X⟧` on a polynomial `p ∈ K[X]`. -/
def umbralAct (f : K⟦X⟧) (p : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), coeff k f • _root_.Polynomial.derivative^[k] p

theorem umbralAct_def (f : K⟦X⟧) (p : K[X]) :
    umbralAct f p =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        coeff k f • _root_.Polynomial.derivative^[k] p := by rfl

/-- The sum defining `umbralAct f p` is independent of any cutoff `N ≥ p.natDegree + 1`. -/
theorem umbralAct_eq_sum_of_le (f : K⟦X⟧) (p : K[X]) {N : ℕ} (hN : p.natDegree + 1 ≤ N) :
    umbralAct f p = ∑ k ∈ Finset.range N, coeff k f • _root_.Polynomial.derivative^[k] p := by
  rw [umbralAct_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _hk hkn ↦ ?_
  simp only [Finset.mem_range, not_lt] at hkn
  rw [_root_.Polynomial.iterate_derivative_eq_zero (Nat.lt_of_succ_le hkn), smul_zero]

@[simp, grind =] theorem umbralAct_zero_left (p : K[X]) : umbralAct (0 : K⟦X⟧) p = 0 := by
  simp [umbralAct_def]

@[simp, grind =] theorem umbralAct_zero_right (f : K⟦X⟧) : umbralAct f (0 : K[X]) = 0 := by
  simp [umbralAct_def]

@[simp, grind =] theorem umbralAct_one (p : K[X]) : umbralAct (1 : K⟦X⟧) p = p := by
  rw [umbralAct_def, Finset.sum_eq_single 0] <;> simp +contextual

@[simp, grind =] theorem umbralAct_C (c : K) (p : K[X]) : umbralAct (C c) p = c • p := by
  rw [umbralAct_def, Finset.sum_eq_single 0] <;> simp +contextual [coeff_C]

@[simp, grind =] theorem umbralAct_X (p : K[X]) :
    umbralAct (X : K⟦X⟧) p = _root_.Polynomial.derivative p := by
  rw [umbralAct_eq_sum_of_le _ _ (by omega : p.natDegree + 1 ≤ max p.natDegree 1 + 1),
    Finset.sum_eq_single 1]
  · simp
  · intro k _ hk; simp [coeff_X, hk]
  · intro h; simp only [Finset.mem_range, not_lt] at h; omega

@[simp, grind =] theorem umbralAct_X_pow (k : ℕ) (p : K[X]) :
    umbralAct (X ^ k : K⟦X⟧) p = _root_.Polynomial.derivative^[k] p := by
  by_cases hk : k ≤ p.natDegree
  · rw [umbralAct_def, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; rw [coeff_X_pow, ite_eq_right hik, zero_smul]
    · intro h; simp only [Finset.mem_range, not_lt] at h; omega
  · have hlt : p.natDegree < k := lt_of_not_ge hk
    rw [_root_.Polynomial.iterate_derivative_eq_zero hlt, umbralAct_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≠ k := ((Finset.mem_range.mp hi).trans_le (Nat.succ_le_of_lt hlt)).ne
    simp [hin]

@[simp, grind =] theorem umbralAct_add_left (f g : K⟦X⟧) (p : K[X]) :
    umbralAct (f + g) p = umbralAct f p + umbralAct g p := by
  simp only [umbralAct_def, map_add, add_smul, Finset.sum_add_distrib]

private lemma iterate_derivative_add (k : ℕ) (p q : K[X]) :
    _root_.Polynomial.derivative^[k] (p + q) =
      _root_.Polynomial.derivative^[k] p + _root_.Polynomial.derivative^[k] q := by
  induction k generalizing p q <;> simp [Function.iterate_succ_apply', *]

@[simp, grind =] theorem umbralAct_add_right (f : K⟦X⟧) (p q : K[X]) :
    umbralAct f (p + q) = umbralAct f p + umbralAct f q := by
  have hpq : (p + q).natDegree + 1 ≤ max p.natDegree q.natDegree + 1 :=
    Nat.succ_le_succ (_root_.Polynomial.natDegree_add_le p q)
  rw [umbralAct_eq_sum_of_le f (p + q) hpq,
    umbralAct_eq_sum_of_le f p (Nat.succ_le_succ (le_max_left _ _)),
    umbralAct_eq_sum_of_le f q (Nat.succ_le_succ (le_max_right _ _)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, smul_add]

/-- The umbral operator action does not increase `natDegree`:
`(umbralAct f p).natDegree ≤ p.natDegree`. -/
theorem natDegree_umbralAct_le (f : K⟦X⟧) (p : K[X]) : (umbralAct f p).natDegree ≤ p.natDegree := by
  rw [umbralAct_def]
  exact _root_.Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (_root_.Polynomial.natDegree_smul_le _ _).trans
      ((_root_.Polynomial.natDegree_iterate_derivative p k).trans (Nat.sub_le _ _))

private lemma degree_iterate_derivative_le (p : K[X]) (k : ℕ) :
    (_root_.Polynomial.derivative^[k] p).degree ≤ p.degree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact _root_.Polynomial.degree_derivative_le.trans ih

/-- The umbral operator action does not increase `degree`: `(umbralAct f p).degree ≤ p.degree`. -/
theorem degree_umbralAct_le (f : K⟦X⟧) (p : K[X]) : (umbralAct f p).degree ≤ p.degree := by
  rw [umbralAct_def]
  exact (_root_.Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
    (_root_.Polynomial.degree_smul_le _ _).trans (degree_iterate_derivative_le p k))

/-- If `constantCoeff f` is a unit, the umbral operator preserves polynomial `degree`. -/
theorem degree_umbralAct_of_constantCoeff_isUnit {f : K⟦X⟧} (hf : IsUnit (constantCoeff f))
    (p : K[X]) : (umbralAct f p).degree = p.degree := by
  by_cases hp : p = 0
  · subst hp; simp
  rw [umbralAct_def, Finset.sum_range_succ']
  simp only [Function.iterate_zero_apply, coeff_zero_eq_constantCoeff_apply]
  have hlead : (constantCoeff f • p).degree = p.degree := by
    rw [_root_.Polynomial.smul_eq_C_mul]
    exact _root_.Polynomial.degree_C_mul_of_isUnit hf p
  have htail : (∑ k ∈ Finset.range p.natDegree,
      coeff (k + 1) f • _root_.Polynomial.derivative^[k + 1] p).degree < p.degree := by
    refine (_root_.Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr
      (mt _root_.Polynomial.degree_eq_bot.mp hp))).mpr ?_
    intro k _
    refine (_root_.Polynomial.degree_smul_le _ _).trans_lt ?_
    rw [Function.iterate_succ_apply]
    exact (degree_iterate_derivative_le p.derivative k).trans_lt
      (_root_.Polynomial.degree_derivative_lt hp)
  rw [add_comm, _root_.Polynomial.degree_add_eq_left_of_degree_lt (htail.trans_eq hlead.symm),
    hlead]

/-- If `constantCoeff f` is a unit, the umbral operator preserves polynomial `natDegree`. -/
theorem natDegree_umbralAct_of_constantCoeff_isUnit {f : K⟦X⟧} (hf : IsUnit (constantCoeff f))
    (p : K[X]) : (umbralAct f p).natDegree = p.natDegree :=
  _root_.Polynomial.natDegree_eq_of_degree_eq (degree_umbralAct_of_constantCoeff_isUnit hf p)

end UmbralActSemiring

section UmbralActCommSemiring
variable {K : Type*} [CommSemiring K]

@[simp, grind =] theorem umbralAct_smul_left (c : K) (f : K⟦X⟧) (p : K[X]) :
    umbralAct (c • f) p = c • umbralAct f p := by
  simp only [umbralAct_def, coeff_smul, smul_eq_mul, Finset.smul_sum, mul_smul]

@[simp, grind =] theorem umbralAct_smul_right (c : K) (f : K⟦X⟧) (p : K[X]) :
    umbralAct f (c • p) = c • umbralAct f p := by
  rw [umbralAct_eq_sum_of_le f (c • p)
      (Nat.succ_le_succ (_root_.Polynomial.natDegree_smul_le c p)),
    umbralAct_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.Polynomial.iterate_derivative_smul, smul_comm]

/-- Multiplicativity of the umbral operator action:
`umbralAct (f * g) p = umbralAct f (umbralAct g p)`. -/
theorem umbralAct_mul (f g : K⟦X⟧) (p : K[X]) :
    umbralAct (f * g) p = umbralAct f (umbralAct g p) := by
  classical
  let N := p.natDegree + 1
  have hgN : (umbralAct g p).natDegree + 1 ≤ N := Nat.succ_le_succ (natDegree_umbralAct_le g p)
  rw [umbralAct_eq_sum_of_le (f * g) p le_rfl, umbralAct_eq_sum_of_le f (umbralAct g p) hgN,
    umbralAct_eq_sum_of_le g p le_rfl]
  simp_rw [_root_.Polynomial.iterate_derivative_sum, _root_.Polynomial.iterate_derivative_smul,
    Finset.smul_sum, ← Function.iterate_add_apply, smul_smul]
  have hzero : ∀ ij ∈ Finset.range N ×ˢ Finset.range N, N ≤ ij.1 + ij.2 →
      (coeff ij.1 f * coeff ij.2 g) • _root_.Polynomial.derivative^[ij.1 + ij.2] p = 0 := by
    intro ij _ hij
    rw [_root_.Polynomial.iterate_derivative_eq_zero (Nat.lt_of_succ_le hij), smul_zero]
  rw [← Finset.sum_product']
  have hmem : ∀ {n : ℕ} {ij : ℕ × ℕ}, ij ∈ Finset.HasAntidiagonal.antidiagonal n →
      ij.1 + ij.2 = n := fun h ↦ by simpa [Finset.mem_antidiagonal] using h
  calc
    ∑ n ∈ Finset.range N, coeff n (f * g) • _root_.Polynomial.derivative^[n] p
        = ∑ n ∈ Finset.range N, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (coeff ij.1 f * coeff ij.2 g) • _root_.Polynomial.derivative^[ij.1 + ij.2] p := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [coeff_mul, Finset.sum_smul]
          exact Finset.sum_congr rfl fun ij hij ↦ by rw [hmem hij]
    _ = ∑ ij ∈ Finset.range N ×ˢ Finset.range N with ij.1 + ij.2 < N,
            (coeff ij.1 f * coeff ij.2 g) • _root_.Polynomial.derivative^[ij.1 + ij.2] p := by
          symm
          refine (Finset.sum_fiberwise_of_maps_to
            (g := fun ij : ℕ × ℕ ↦ ij.1 + ij.2) (t := Finset.range N)
            (fun ij hij ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hij).2) _).symm.trans ?_
          refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨fun ⟨_, h⟩ ↦ by simpa [Finset.mem_antidiagonal] using h, fun h ↦
            ⟨⟨⟨by have := hmem h; have := Finset.mem_range.mp hn; omega,
              by have := hmem h; have := Finset.mem_range.mp hn; omega⟩,
              by have := hmem h; have := Finset.mem_range.mp hn; omega⟩,
              by simpa [Finset.mem_antidiagonal] using h⟩⟩
    _ = ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
            (coeff ij.1 f * coeff ij.2 g) • _root_.Polynomial.derivative^[ij.1 + ij.2] p :=
          Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦
            hzero ij hij (by simpa [Finset.mem_filter, hij] using hnot)

/-- The `K`-algebra homomorphism `K⟦X⟧ →ₐ[K] Module.End K K[X]` sending `f` to `umbralAct f`. -/
def umbralOp : K⟦X⟧ →ₐ[K] Module.End K K[X] where
  toFun f :=
    { toFun := umbralAct f
      map_add' := umbralAct_add_right f
      map_smul' := fun c p ↦ umbralAct_smul_right c f p }
  map_one' := LinearMap.ext umbralAct_one
  map_mul' f g := LinearMap.ext fun p ↦ umbralAct_mul f g p
  map_zero' := LinearMap.ext umbralAct_zero_left
  map_add' f g := LinearMap.ext fun p ↦ umbralAct_add_left f g p
  commutes' c := LinearMap.ext fun p ↦ by
    change umbralAct (C c) p = c • p
    exact umbralAct_C c p

@[simp, grind =] theorem umbralOp_apply (f : K⟦X⟧) (p : K[X]) :
    umbralOp f p = umbralAct f p := by rfl

/-- Adjointness of power-series multiplication and umbral action under the umbral pairing:
`⟨f * g | p⟩ = ⟨f | umbralAct g p⟩`. -/
theorem umbralPair_mul_left (f g : K⟦X⟧) (p : K[X]) :
    umbralPair (f * g) p = umbralPair f (umbralAct g p) := by
  let L₁ : K[X] →ₗ[K] K := umbralPairBilin (f * g)
  let L₂ : K[X] →ₗ[K] K := (umbralPairBilin f).comp (umbralOp g)
  change L₁ p = L₂ p
  suffices h : L₁ = L₂ from DFunLike.congr_fun h p
  rw [_root_.PaperLib.Polynomial.linearMap_ext_X_pow]
  intro n
  simp only [L₁, L₂, LinearMap.comp_apply, umbralOp_apply, umbralPairBilin_apply]
  rw [umbralPair_X_pow_right, coeff_mul,
    umbralAct_eq_sum_of_le g (_root_.Polynomial.X ^ n : K[X])
      (Nat.succ_le_succ (_root_.Polynomial.natDegree_X_pow_le n)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
  have hpair_sum : ∀ s : Finset ℕ, ∀ h : ℕ → K[X],
      umbralPair f (∑ k ∈ s, h k) = ∑ k ∈ s, umbralPair f (h k) := fun s h ↦
    map_sum (umbralPairBilin f) h s
  rw [hpair_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← _root_.Polynomial.monomial_one_right_eq_X_pow,
    ← _root_.Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    _root_.Polynomial.hasseDeriv_monomial, mul_one, _root_.Polynomial.smul_monomial,
    _root_.Polynomial.smul_monomial, nsmul_eq_mul, smul_eq_mul, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose,
    ← _root_.Polynomial.C_mul_X_pow_eq_monomial, ← _root_.Polynomial.smul_eq_C_mul,
    umbralPair_smul_right, umbralPair_X_pow_right]
  have hfac : ((n - k)! : K) * (n.descFactorial k : K) = (n ! : K) := by
    rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial hkn]
  rw [Nat.succ_sub_one, Nat.sub_sub_self hkn, ← hfac]
  ring

/-- Adjointness of power-series differentiation and multiplication by `X`:
`⟨d⁄dX f | p⟩ = ⟨f | X * p⟩`. -/
theorem umbralPair_derivative_left (f : K⟦X⟧) (p : K[X]) :
    umbralPair (d⁄dX f) p = umbralPair f (_root_.Polynomial.X * p) := by
  let L₁ : K[X] →ₗ[K] K := umbralPairBilin (d⁄dX f)
  let L₂ : K[X] →ₗ[K] K := (umbralPairBilin f).comp (LinearMap.mulLeft K _root_.Polynomial.X)
  change L₁ p = L₂ p
  suffices h : L₁ = L₂ from DFunLike.congr_fun h p
  rw [_root_.PaperLib.Polynomial.linearMap_ext_X_pow]
  intro n
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, umbralPairBilin_apply,
    ← pow_succ', umbralPair_X_pow_right, coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add_one]
  ring

private lemma iterate_derivative_succ_X_mul (k : ℕ) (p : K[X]) :
    _root_.Polynomial.derivative^[k + 1] (_root_.Polynomial.X * p) =
      _root_.Polynomial.X * _root_.Polynomial.derivative^[k + 1] p +
        (k + 1 : K) • _root_.Polynomial.derivative^[k] p := by
  induction k with
  | zero =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_X, one_mul, Nat.cast_zero,
      zero_add, one_smul]
    rw [add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply' _root_.Polynomial.derivative (k + 1)
        (_root_.Polynomial.X * p), ih,
      _root_.Polynomial.derivative_add, _root_.Polynomial.derivative_mul,
      _root_.Polynomial.derivative_X, one_mul, _root_.Polynomial.derivative_smul,
      ← Function.iterate_succ_apply' _root_.Polynomial.derivative (k + 1) p,
      ← Function.iterate_succ_apply' _root_.Polynomial.derivative k p]
    simp only [Nat.succ_eq_add_one, _root_.Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one,
      map_add, map_one]
    ring

/-- **Pincherle Derivative Identity**:
`umbralAct f (X * p) = X * umbralAct f p + umbralAct (d⁄dX f) p`. -/
theorem umbralAct_X_mul (f : K⟦X⟧) (p : K[X]) :
    umbralAct f (_root_.Polynomial.X * p) =
      _root_.Polynomial.X * umbralAct f p + umbralAct (d⁄dX f) p := by
  have hXp : (_root_.Polynomial.X * p).natDegree + 1 ≤ p.natDegree + 2 := by
    have := _root_.Polynomial.natDegree_mul_le (p := (_root_.Polynomial.X : K[X])) (q := p)
    have hX := _root_.Polynomial.natDegree_X_le (R := K)
    omega
  rw [umbralAct_eq_sum_of_le f (_root_.Polynomial.X * p) hXp,
    umbralAct_eq_sum_of_le f p (by omega : p.natDegree + 1 ≤ p.natDegree + 2),
    umbralAct_eq_sum_of_le (d⁄dX f) p le_rfl, Finset.sum_range_succ' _ (p.natDegree + 1)]
  simp only [Function.iterate_zero_apply, iterate_derivative_succ_X_mul, smul_add,
    Finset.sum_add_distrib]
  have hhead : (∑ k ∈ Finset.range (p.natDegree + 1),
      coeff (k + 1) f • (_root_.Polynomial.X * _root_.Polynomial.derivative^[k + 1] p)) +
      coeff 0 f • (_root_.Polynomial.X * p) =
        _root_.Polynomial.X * ∑ k ∈ Finset.range (p.natDegree + 2),
          coeff k f • _root_.Polynomial.derivative^[k] p := by
    rw [Finset.sum_range_succ' _ (p.natDegree + 1), mul_add, Finset.mul_sum]
    simp only [Function.iterate_zero_apply, _root_.Polynomial.smul_eq_C_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  have htail : (∑ k ∈ Finset.range (p.natDegree + 1),
      coeff (k + 1) f • ((k + 1 : K) • _root_.Polynomial.derivative^[k] p)) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        coeff k (d⁄dX f) • _root_.Polynomial.derivative^[k] p :=
    Finset.sum_congr rfl fun k _ ↦ by rw [coeff_derivative, smul_smul]
  rw [← hhead, ← htail]; abel

end UmbralActCommSemiring

section UmbralActCommRing
variable {K : Type*} [CommRing K]

@[simp, grind =] theorem umbralAct_neg_left (f : K⟦X⟧) (p : K[X]) :
    umbralAct (-f) p = -umbralAct f p := DFunLike.congr_fun (umbralOp.map_neg f) p

@[simp, grind =] theorem umbralAct_neg_right (f : K⟦X⟧) (p : K[X]) :
    umbralAct f (-p) = -umbralAct f p := (umbralOp f).map_neg p

@[simp, grind =] theorem umbralAct_sub_left (f g : K⟦X⟧) (p : K[X]) :
    umbralAct (f - g) p = umbralAct f p - umbralAct g p :=
  DFunLike.congr_fun (umbralOp.map_sub f g) p

@[simp, grind =] theorem umbralAct_sub_right (f : K⟦X⟧) (p q : K[X]) :
    umbralAct f (p - q) = umbralAct f p - umbralAct f q := (umbralOp f).map_sub p q

end UmbralActCommRing

section UmbralActExp
variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Action of `e^{yX}` on polynomials is Taylor translation `p(X + y)`. -/
theorem umbralAct_rescale_exp (y : K) (p : K[X]) :
    umbralAct (rescale y (exp K)) p = _root_.Polynomial.taylor y p := by
  let L₁ : K[X] →ₗ[K] K[X] := umbralOp (rescale y (exp K))
  let L₂ : K[X] →ₗ[K] K[X] := _root_.Polynomial.taylor y
  change L₁ p = L₂ p
  suffices h : L₁ = L₂ from DFunLike.congr_fun h p
  refine _root_.Polynomial.lhom_ext' fun n ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, L₁, L₂]
  rw [← _root_.Polynomial.C_mul_X_pow_eq_monomial, ← _root_.Polynomial.smul_eq_C_mul,
    map_smul, map_smul, umbralOp_apply]
  congr 1
  rw [umbralAct_eq_sum_of_le _ _ (Nat.succ_le_succ (_root_.Polynomial.natDegree_X_pow_le n)),
    _root_.Polynomial.taylor_X_pow, add_comm _root_.Polynomial.X (_root_.Polynomial.C y),
    add_pow (_root_.Polynomial.C y) _root_.Polynomial.X n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_rescale, coeff_exp, ← _root_.Polynomial.factorial_smul_hasseDeriv,
    LinearMap.smul_apply, ← _root_.Polynomial.monomial_one_right_eq_X_pow,
    _root_.Polynomial.hasseDeriv_monomial, mul_one, _root_.Polynomial.smul_monomial,
    _root_.Polynomial.smul_monomial, nsmul_eq_mul, smul_eq_mul,
    show y ^ k * algebraMap ℚ K (1 / k !) * (k ! * (n.choose k : K)) =
        y ^ k * (algebraMap ℚ K (1 / k !) * (k ! : K)) * (n.choose k : K) by ring,
    algebraMap_inv_factorial_mul, mul_one,
    ← _root_.Polynomial.C_mul_X_pow_eq_monomial, _root_.Polynomial.C_mul,
    _root_.Polynomial.C_pow, _root_.Polynomial.C_eq_natCast]
  ring

end UmbralActExp

end PaperLib.PowerSeries

/-! ### 3. Polynomial Antiderivatives and Exponential Difference Quotient -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section Antideriv
variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma algebraMap_inv_add_one_mul (k : ℕ) :
    algebraMap ℚ K (1 / (k + 1 : ℕ)) * (k + 1 : K) = 1 := by
  have hcast : (k + 1 : K) = algebraMap ℚ K (k + 1 : ℚ) := by simp
  rw [hcast, show (1 / (k + 1 : ℕ) : ℚ) = (1 / (k + 1 : ℚ)) by push_cast; rfl, ← map_mul,
    one_div_mul_cancel (by positivity), map_one]

/-- Formal polynomial antiderivative with constant term `0`:
`antideriv p = ∑ k ∈ p.support, monomial (k + 1) (algebraMap ℚ K (1 / (k + 1 : ℕ)) * p.coeff k)`. -/
def antideriv (p : K[X]) : K[X] :=
  ∑ k ∈ p.support, monomial (k + 1) (algebraMap ℚ K (1 / (k + 1 : ℕ)) * p.coeff k)

theorem antideriv_def (p : K[X]) :
    antideriv p =
      ∑ k ∈ p.support,
        monomial (k + 1) (algebraMap ℚ K (1 / (k + 1 : ℕ)) * p.coeff k) := by rfl

@[simp, grind =] theorem coeff_antideriv_zero (p : K[X]) : (antideriv p).coeff 0 = 0 := by
  rw [antideriv_def, finsetSum_coeff]
  simp [coeff_monomial]

@[simp, grind =] theorem coeff_antideriv_succ (p : K[X]) (k : ℕ) :
    (antideriv p).coeff (k + 1) = algebraMap ℚ K (1 / (k + 1 : ℕ)) * p.coeff k := by
  rw [antideriv_def, finsetSum_coeff]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk; simp [coeff_monomial, hnk]
    · intro h; exact absurd hk h
  · rw [notMem_support_iff.mp hk, mul_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
    simp [coeff_monomial, hnk]

@[simp, grind =] theorem antideriv_zero : antideriv (0 : K[X]) = 0 := by simp [antideriv_def]

@[simp, grind =] theorem antideriv_add (p q : K[X]) :
    antideriv (p + q) = antideriv p + antideriv q := by
  ext k; cases k <;> simp [mul_add]

@[simp, grind =] theorem antideriv_smul (c : K) (p : K[X]) :
    antideriv (c • p) = c • antideriv p := by
  ext k; cases k <;> simp [mul_left_comm]

@[simp, grind =] theorem antideriv_monomial (n : ℕ) (c : K) :
    antideriv (monomial n c) = monomial (n + 1) (algebraMap ℚ K (1 / (n + 1 : ℕ)) * c) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    simp only [coeff_antideriv_succ, coeff_monomial, Finsupp.single_apply, Nat.succ.injEq]
    split_ifs with h <;> [subst h; skip] <;> simp

@[simp, grind =] theorem antideriv_C (c : K) : antideriv (C c) = C c * X := by
  ext k; rcases k with _ | _ | k <;> simp

@[simp, grind =] theorem antideriv_X_pow (n : ℕ) :
    antideriv (X ^ n : K[X]) = algebraMap ℚ K (1 / (n + 1 : ℕ)) • (X ^ (n + 1) : K[X]) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    simp only [coeff_antideriv_succ, coeff_X_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Nat.succ.injEq]
    split_ifs with h <;> [subst h; skip] <;> simp

/-- `PaperLib.Polynomial.antideriv` packaged as a `K`-linear map `K[X] →ₗ[K] K[X]`. -/
def antiderivLinearMap : K[X] →ₗ[K] K[X] where
  toFun := antideriv
  map_add' := antideriv_add
  map_smul' := antideriv_smul

@[simp, grind =] theorem antiderivLinearMap_apply (p : K[X]) :
    antiderivLinearMap p = antideriv p := by rfl

/-- Differentiation inverts `PaperLib.Polynomial.antideriv`: `(antideriv p).derivative = p`. -/
@[simp, grind =] theorem derivative_antideriv (p : K[X]) : (antideriv p).derivative = p := by
  ext k
  rw [coeff_derivative, coeff_antideriv_succ, mul_right_comm, algebraMap_inv_add_one_mul, one_mul]

/-- Constant-term normalization of `PaperLib.Polynomial.antideriv`:
`(antideriv p).eval 0 = 0`. -/
@[simp, grind =] theorem eval_zero_antideriv (p : K[X]) : (antideriv p).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_antideriv_zero]

/-- **Second Fundamental Theorem of Calculus for Polynomials**:
`antideriv p.derivative = p - C (p.eval 0)`. -/
@[simp, grind =] theorem antideriv_derivative (p : K[X]) :
    antideriv p.derivative = p - C (p.eval 0) := by
  ext k
  cases k with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ k =>
    rw [coeff_antideriv_succ, coeff_derivative, mul_comm (p.coeff (k + 1)), ← mul_assoc,
      algebraMap_inv_add_one_mul, one_mul, coeff_sub, coeff_C_succ, sub_zero]

/-- Uniqueness of polynomial antiderivatives vanishing at `0`. -/
theorem antideriv_unique {p q : K[X]} (hderiv : q.derivative = p) (h0 : q.eval 0 = 0) :
    q = antideriv p := by
  have h := congrArg antideriv hderiv; simpa [antideriv_derivative, h0] using h

end Antideriv
end PaperLib.Polynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section ExpSubOneDivX
variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The formal exponential difference quotient `(e^{yX} - 1)/X = ∑_{k ≥ 0} y^{k+1}/(k+1)! X^k`. -/
def expSubOneDivX (y : K) : K⟦X⟧ := mk fun k ↦ algebraMap ℚ K (1 / (k + 1)!) * y ^ (k + 1)

theorem expSubOneDivX_def (y : K) :
    expSubOneDivX y = mk fun k ↦ algebraMap ℚ K (1 / (k + 1)!) * y ^ (k + 1) := by rfl

@[simp, grind =] theorem coeff_expSubOneDivX (y : K) (k : ℕ) :
    coeff k (expSubOneDivX y) = algebraMap ℚ K (1 / (k + 1)!) * y ^ (k + 1) := coeff_mk k _

/-- Multiplying `(e^{yX} - 1) / X` by `X` recovers `e^{yX} - 1`. -/
theorem X_mul_expSubOneDivX (y : K) : X * expSubOneDivX y = rescale y (exp K) - 1 := by
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_rescale, pow_zero, one_mul, coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, coeff_one]
    simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_expSubOneDivX, map_sub, coeff_rescale, coeff_exp,
      coeff_one, ite_eq_right k.succ_ne_zero, sub_zero, mul_comm]

/-- Pairing `e^{yX} - 1` with `p` computes the definite evaluation difference `p(y) - p(0)`. -/
theorem umbralPair_rescale_exp_sub_one (y : K) (p : K[X]) :
    umbralPair (rescale y (exp K) - 1) p = p.eval y - p.eval 0 := by
  rw [umbralPair_sub_left, umbralPair_rescale_exp, umbralPair_one]

/-- Pairing `(e^{yX} - 1) / X` with `p` evaluates the normalized antiderivative at `y`. -/
theorem umbralPair_expSubOneDivX (y : K) (p : K[X]) :
    umbralPair (expSubOneDivX y) p = (PaperLib.Polynomial.antideriv p).eval y := by
  have h := umbralPair_mul_left (expSubOneDivX y) X (PaperLib.Polynomial.antideriv p)
  rw [umbralAct_X, PaperLib.Polynomial.derivative_antideriv, mul_comm, X_mul_expSubOneDivX,
    umbralPair_rescale_exp_sub_one, PaperLib.Polynomial.eval_zero_antideriv, sub_zero] at h
  exact h.symm

/-- Acting on `p` by `(e^{yX} - 1) / X` yields the finite-difference antiderivative
`antideriv p (X + y) - antideriv p (X)`. -/
theorem umbralAct_expSubOneDivX (y : K) (p : K[X]) :
    umbralAct (expSubOneDivX y) p =
      (PaperLib.Polynomial.antideriv p).comp (_root_.Polynomial.X + _root_.Polynomial.C y) -
        PaperLib.Polynomial.antideriv p := by
  have h := umbralAct_mul (expSubOneDivX y) X (PaperLib.Polynomial.antideriv p)
  rw [umbralAct_X, PaperLib.Polynomial.derivative_antideriv, mul_comm, X_mul_expSubOneDivX,
    umbralAct_sub_left, umbralAct_rescale_exp, umbralAct_one, _root_.Polynomial.taylor_apply] at h
  exact h.symm

end ExpSubOneDivX
end PaperLib.PowerSeries
end

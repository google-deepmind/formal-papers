module

public import PaperLib.NumberTheory.ExponentialSum.KamkeDomain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Carlitz–Uchiyama Bound and Karatsuba's Diagonal Congruence Theorem

This module proves two classical results in analytic number theory over finite fields under
standard Lean axioms:

1. **Carlitz–Uchiyama bound** (`Polynomial.norm_sum_addChar_eval_le`, Carlitz–Uchiyama 1957):
   over any finite field $k$ of prime characteristic $p$, for every univariate polynomial
   $f \in k[X]$ of degree $d \ge 1$ with $p \nmid d$ and every nontrivial additive character
   $\psi : k \to \mathbb{C}^\times$,
   $$
     \left\| \sum_{a \in k} \psi(f(a)) \right\| \le (d - 1)\sqrt{|k|}.
   $$
   The proof specializes the Bombieri–Weil exponential sum bound for global function fields to the
   rational function field $k(X)$ with a single pole at $\infty$.
2. **Karatsuba's diagonal congruence theorem** (`ZMod.exists_pow_sum_eq`,
   `ZMod.exists_newtonPowerSumMap_eq`, Karatsuba 1976): for any integer $k \ge 1$, prime
   $p \ge 9k^2$, integer $m > 4k \log k$, and target tuple $b \in (\mathbb{Z}/p\mathbb{Z})^k$,
   there exists $x \in (\mathbb{Z}/p\mathbb{Z})^m$ solving the simultaneous power-sum system
   $$
     \sum_{j = 1}^m x_j^i = b_i \qquad (1 \le i \le k).
   $$
   The proof expands the indicator of the solution set by additive character orthogonality,
   isolates the trivial character main term $p^m$, and bounds the $p^k - 1$ nontrivial character
   terms using the Carlitz–Uchiyama bound.

## Main declarations

- `Polynomial.norm_sum_addChar_eval_le`: Carlitz–Uchiyama bound for polynomial additive character
  sums over an arbitrary finite field.
- `ZMod.exists_pow_sum_eq`: solvability of simultaneous diagonal power-sum congruences modulo a
  prime $p \ge 9k^2$ in $m > 4k \log k$ variables.
- `ZMod.exists_newtonPowerSumMap_eq`: equivalent formulation in terms of `Pi.newtonPowerSumMap`.
- `ZMod.exists_newtonPowerSumMap_eq_37_two`: concrete sharp-threshold solvability witness at the
  smallest admissible prime $p = 37$ for $k = 2$ and $m = 6$.

## References

- L. Carlitz and S. Uchiyama, *Bounds for exponential sums*, Duke Math. J. 24 (1957), 37–41.
- A. A. Karatsuba, *On systems of congruences*, Izv. Akad. Nauk SSSR Ser. Mat. 29 (1965),
  935–944; and *Systems of congruences and equations of Waring type*, Dokl. Akad. Nauk SSSR 227
  (1976), 289–291.
* Saveliy V. Skresanov, *On a polynomial bound for the orbital diameter of primitive affine
  groups*, arXiv:2305.03460 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Polynomial

/-! ### 1. Carlitz–Uchiyama polynomial additive character sum bound -/

namespace Polynomial

section CarlitzUchiyama

private lemma residue_algebraMap_adicOfIrreducible_X_sub_C {k : Type*} [Field k] (f : k[X])
    (a : k)
    (hx : algebraMap k[X] (RatFunc k) f ∈
      (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers) :
    IsLocalRing.residue
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).integers
        ⟨algebraMap k[X] (RatFunc k) f, hx⟩ =
      algebraMap k
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ResidueField
        (f.eval a) := by
  set P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    TauCeti.Place.residue_adicOfIrreducible_eq_zero_iff]
  have hsub : ((⟨algebraMap k[X] (RatFunc k) f, hx⟩ -
      algebraMap k P.integers (f.eval a) : P.integers) : RatFunc k) =
      algebraMap k[X] (RatFunc k) (f - Polynomial.C (f.eval a)) := by
    change algebraMap k[X] (RatFunc k) f - algebraMap k (RatFunc k) (f.eval a) = _
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
  rw [hsub, RatFunc.num_algebraMap]
  exact Polynomial.dvd_iff_isRoot.mpr (by simp)

/-- **Carlitz–Uchiyama bound for polynomial additive character sums**: over a finite field $k$ of
prime characteristic $p$, for every polynomial $f \in k[X]$ of degree $d \ge 1$ with $p \nmid d$
and every nontrivial additive character $\psi : \mathrm{AddChar}\,k\,\mathbb{C}$,
$\left\|\sum_{a \in k} \psi(f(a))\right\| \le (d - 1)\sqrt{|k|}$. -/
theorem norm_sum_addChar_eval_le
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [CharP k p]
    {f : k[X]} (hf : 1 ≤ f.natDegree) (hp_ndvd : ¬ p ∣ f.natDegree)
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) :
    ‖∑ a : k, (ψ (f.eval a) : ℂ)‖ ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k) := by
  classical
  have hK : TauCeti.IsFunctionField k (RatFunc k) := TauCeti.IsFunctionField.ratFunc k
  set Pinf : TauCeti.Place k (RatFunc k) := TauCeti.Place.infty k
  set S : Finset (TauCeti.Place k (RatFunc k)) := {Pinf}
  set x : RatFunc k := algebraMap k[X] (RatFunc k) f
  have hreg : ∀ P : TauCeti.Place k (RatFunc k), P ∉ S → x ∈ P.integers := by
    intro P hPS
    by_contra hnot
    exact hPS (Finset.mem_singleton.mpr
      (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨f, hnot⟩))
  have hbw := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
    TauCeti.isIntegrallyClosedIn_ratFunc S (fun _ ↦ f.natDegree)
    (Finset.singleton_nonempty Pinf)
    (fun P hP ↦ by
      rw [Finset.mem_singleton.mp hP, TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial])
    (fun _ _ ↦ hp_ndvd) hreg hψ
  let Pa : k → TauCeti.Place k (RatFunc k) :=
    fun a ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hU_eq : (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S) =
      Finset.univ.image Pa := by
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdeg, hne⟩ ↦ ?_, ?_⟩
    · rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with
        rfl | ⟨a, rfl⟩
      · exact (hne rfl).elim
      · exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C a,
        TauCeti.Place.adicOfIrreducible_ne_infty _⟩
  have hsum_eq : ∑ P ∈ (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S),
        (ψ (ExponentialSum.placeFieldTraceEval P x) : ℂ) =
      ∑ a : k, (ψ (f.eval a) : ℂ) := by
    rw [hU_eq, Finset.sum_image (fun a₁ _ a₂ _ hEq ↦
      TauCeti.Place.adicOfIrreducible_X_sub_C_injective hEq)]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun z ↦ (ψ z : ℂ)) ?_
    have hmem : x ∈ (Pa a).integers :=
      hreg (Pa a) (Finset.mem_singleton.not.mpr (TauCeti.Place.adicOfIrreducible_ne_infty _))
    exact ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
      (TauCeti.Place.degree_adicOfIrreducible_X_sub_C a) hmem (f.eval a)
      (residue_algebraMap_adicOfIrreducible_X_sub_C f a hmem)
  rw [hsum_eq, TauCeti.genus_ratFunc, Nat.cast_zero, Finset.sum_singleton,
    TauCeti.Place.degree_infty, Nat.card_eq_fintype_card] at hbw
  have hdeg_eq : ((2 * (0 : ℤ) - 2 + ((f.natDegree : ℤ) + 1) * ((1 : ℕ) : ℤ) : ℤ) : ℝ) =
      ((f.natDegree - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hf]
    push_cast
    ring
  rwa [hdeg_eq] at hbw

end CarlitzUchiyama

end Polynomial

/-! ### 2. Karatsuba's diagonal congruence system -/

namespace ZMod

section DiagonalSystem

private lemma map_sum_addChar {ι R : Type*} [AddCommMonoid R] (ψ : AddChar R ℂ)
    (s : Finset ι) (g : ι → R) :
    (ψ (∑ i ∈ s, g i) : ℂ) = ∏ i ∈ s, (ψ (g i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, Finset.prod_insert hi, ih]

private noncomputable def diagCharPoly {p k : ℕ} (a : Fin k → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin k, Polynomial.monomial (i.val + 1) (a i)

private lemma eval_diagCharPoly {p k : ℕ} (a : Fin k → ZMod p) (t : ZMod p) :
    (diagCharPoly a).eval t = ∑ i : Fin k, a i * t ^ (i.val + 1) := by
  change Polynomial.evalRingHom t (diagCharPoly a) = _
  rw [diagCharPoly, map_sum]
  simp

private lemma coeff_diagCharPoly_succ {p k : ℕ} (a : Fin k → ZMod p) (i₀ : Fin k) :
    (diagCharPoly a).coeff (i₀.val + 1) = a i₀ := by
  simp only [diagCharPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne
    have hval : i.val + 1 ≠ i₀.val + 1 := fun h ↦ hne (Fin.ext (Nat.succ.inj h))
    exact Finsupp.single_eq_of_ne' hval
  · intro h
    exact (h (Finset.mem_univ i₀)).elim

private lemma natDegree_diagCharPoly_le {p k : ℕ} (a : Fin k → ZMod p) :
    (diagCharPoly a).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  simp only [diagCharPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : i.val + 1 ≠ n := by omega
  exact Finsupp.single_eq_of_ne' hne

private lemma one_le_natDegree_diagCharPoly {p k : ℕ} {a : Fin k → ZMod p} (ha : a ≠ 0) :
    1 ≤ (diagCharPoly a).natDegree := by
  have hex : ∃ i₀ : Fin k, a i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : i₀.val + 1 ≤ (diagCharPoly a).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rwa [coeff_diagCharPoly_succ]
  omega

private lemma norm_sum_traceAddChar_diagCharPoly_le {p k : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) (hpk : 9 * k ^ 2 ≤ p) {a : Fin k → ZMod p} (ha : a ≠ 0) :
    ‖∑ t : ZMod p, (FiniteField.traceAddChar p (ZMod p) ((diagCharPoly a).eval t) : ℂ)‖ ≤
      ((k - 1 : ℕ) : ℝ) * Real.sqrt p := by
  have hd_ge : 1 ≤ (diagCharPoly a).natDegree := one_le_natDegree_diagCharPoly ha
  have hd_le : (diagCharPoly a).natDegree ≤ k := natDegree_diagCharPoly_le a
  have hd_lt_p : (diagCharPoly a).natDegree < p := by nlinarith
  have hp_ndvd : ¬ p ∣ (diagCharPoly a).natDegree := fun hdvd ↦
    not_le_of_gt hd_lt_p (Nat.le_of_dvd (by omega) hdvd)
  have hcu := Polynomial.norm_sum_addChar_eval_le hd_ge hp_ndvd
    (FiniteField.traceAddChar_ne_one p (ZMod p))
  rw [ZMod.card p] at hcu
  refine hcu.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact_mod_cast Nat.sub_le_sub_right hd_le 1

private lemma karatsuba_real_bound {p k m : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) (hpk : 9 * k ^ 2 ≤ p)
    (hm : 4 * (k : ℝ) * Real.log k < (m : ℝ)) :
    (p : ℝ) ^ k * (((k - 1 : ℕ) : ℝ) * Real.sqrt p) ^ m ≤ (p : ℝ) ^ m := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  set L : ℝ := (p : ℝ) ^ k * (((k - 1 : ℕ) : ℝ) * Real.sqrt p) ^ m
  set R : ℝ := (p : ℝ) ^ m
  have hL_nonneg : 0 ≤ L := by positivity
  suffices hsq : L ^ 2 ≤ R ^ 2 by
    by_contra! hgt
    have hlt : R ^ 2 < L ^ 2 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hL_sq : L ^ 2 = (p : ℝ) ^ (2 * k) * ((k - 1 : ℕ) : ℝ) ^ (2 * m) * (p : ℝ) ^ m := by
    dsimp only [L]
    have h1 : ((p : ℝ) ^ k) ^ 2 = (p : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
    have h2 : (((k - 1 : ℕ) : ℝ) ^ m) ^ 2 = ((k - 1 : ℕ) : ℝ) ^ (2 * m) := by
      rw [← pow_mul, mul_comm m 2]
    have h3 : ((Real.sqrt p) ^ m) ^ 2 = (p : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [mul_pow, mul_pow, mul_pow, h1, h2, h3, mul_assoc]
  have hR_sq : R ^ 2 = (p : ℝ) ^ (2 * m) := by
    dsimp only [R]
    rw [← pow_mul, mul_comm m 2]
  rw [hL_sq, hR_sq]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hm_gt : (5 : ℝ) < (m : ℝ) := by
      push_cast at hm
      linarith
    have hm6 : 6 ≤ m := by
      have : 5 < m := by exact_mod_cast hm_gt
      omega
    norm_num
    rw [← pow_add]
    exact pow_le_pow_right₀ hp_one (by omega)
  · have hk_ge3 : 3 ≤ k := hk3
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog3_gt1 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
    have hlogk_ge : Real.log 3 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk_ge3)
    have hlogk_gt1 : 1 < Real.log k := lt_of_lt_of_le hlog3_gt1 hlogk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k_lt : 2 * (k : ℝ) + 2 * (k : ℝ) * Real.log k < (m : ℝ) := by nlinarith
    have hm_gt_2kR : ((2 * k : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      nlinarith
    have hm_gt_2k : 2 * k < m := by exact_mod_cast hm_gt_2kR
    have hsub_pos : (0 : ℝ) < ((m - 2 * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hm_gt_2k
    have hlog_ineq : ((2 * k : ℕ) : ℝ) * Real.log k ≤ ((m - 2 * k : ℕ) : ℝ) * Real.log 3 := by
      have h1 : 2 * (k : ℝ) * Real.log k < (m : ℝ) - 2 * (k : ℝ) := by linarith
      have h2 : (m : ℝ) - 2 * (k : ℝ) = ((m - 2 * k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm_gt_2k.le]
        push_cast
        ring
      have h3 : ((m - 2 * k : ℕ) : ℝ) < ((m - 2 * k : ℕ) : ℝ) * Real.log 3 := by nlinarith
      push_cast
      linarith
    have hexp_ineq : (k : ℝ) ^ (2 * k) ≤ (3 : ℝ) ^ (m - 2 * k) := by
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rwa [Real.exp_natCast_mul, Real.exp_log hk_pos, Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    have hk4_le : (k : ℝ) ^ (4 * k) ≤ (9 : ℝ) ^ (m - 2 * k) := by
      have hsq_exp : ((k : ℝ) ^ (2 * k)) ^ 2 ≤ ((3 : ℝ) ^ (m - 2 * k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_ineq 2
      have hl : ((k : ℝ) ^ (2 * k)) ^ 2 = (k : ℝ) ^ (4 * k) := by
        rw [← pow_mul]
        ring_nf
      have hr : ((3 : ℝ) ^ (m - 2 * k)) ^ 2 = (9 : ℝ) ^ (m - 2 * k) := by
        rw [← pow_mul, mul_comm _ 2, pow_mul]
        norm_num
      rwa [hl, hr] at hsq_exp
    have hpkR : 9 * (k : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hpk
    have hk1_le : ((k - 1 : ℕ) : ℝ) ^ (2 * m) ≤ (p : ℝ) ^ (m - 2 * k) := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      calc
        ((k - 1 : ℕ) : ℝ) ^ (2 * m) ≤ (k : ℝ) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) hkm1 (2 * m)
        _ = (k : ℝ) ^ (4 * k + 2 * (m - 2 * k)) := by
          congr 1
          omega
        _ = (k : ℝ) ^ (4 * k) * ((k : ℝ) ^ 2) ^ (m - 2 * k) := by
          rw [pow_add, pow_mul (k : ℝ) 2 (m - 2 * k)]
        _ ≤ (9 : ℝ) ^ (m - 2 * k) * ((k : ℝ) ^ 2) ^ (m - 2 * k) :=
          mul_le_mul_of_nonneg_right hk4_le (by positivity)
        _ = (9 * (k : ℝ) ^ 2) ^ (m - 2 * k) := by rw [← mul_pow]
        _ ≤ (p : ℝ) ^ (m - 2 * k) :=
          pow_le_pow_left₀ (by positivity) hpkR (m - 2 * k)
    calc
      (p : ℝ) ^ (2 * k) * ((k - 1 : ℕ) : ℝ) ^ (2 * m) * (p : ℝ) ^ m
        ≤ (p : ℝ) ^ (2 * k) * (p : ℝ) ^ (m - 2 * k) * (p : ℝ) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hk1_le (by positivity)
      _ = (p : ℝ) ^ (2 * k + (m - 2 * k) + m) := by rw [← pow_add, ← pow_add]
      _ = (p : ℝ) ^ (2 * m) := by
          congr 1
          omega

/-- **Karatsuba's diagonal congruence theorem**: for any integer $k \ge 1$, prime $p \ge 9k^2$,
integer $m > 4k \log k$, and target values $b_0, \dots, b_{k-1} \in \mathbb{Z}/p\mathbb{Z}$, there
exists $x : \mathrm{Fin}\,m \to \mathbb{Z}/p\mathbb{Z}$ such that
$\sum_{j \in \mathrm{Fin}\,m} x_j^{i + 1} = b_i$ for every $i \in \mathrm{Fin}\,k$. -/
theorem exists_pow_sum_eq
    {p k m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hpk : 9 * k ^ 2 ≤ p)
    (hm : 4 * (k : ℝ) * Real.log k < (m : ℝ)) (b : Fin k → ZMod p) :
    ∃ x : Fin m → ZMod p, ∀ i : Fin k, ∑ j : Fin m, x j ^ (i.val + 1) = b i := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.cast_one, Real.log_one, mul_zero] at hm
    have hm_pos : 0 < m := by exact_mod_cast hm
    refine ⟨fun j ↦ if j.val = 0 then b ⟨0, hk⟩ else 0, fun i ↦ ?_⟩
    have hi0 : i.val = 0 := by omega
    have hi_eq : i = ⟨0, hk⟩ := Fin.ext hi0
    rw [hi0, zero_add, Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
    · simp [hi_eq]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hk_ge2 : 2 ≤ k := hk2
    set ψ : AddChar (ZMod p) ℂ := FiniteField.traceAddChar p (ZMod p)
    let Sol : Finset (Fin m → ZMod p) :=
      Finset.univ.filter fun x ↦ ∀ i : Fin k, ∑ j : Fin m, x j ^ (i.val + 1) = b i
    have horth : ∀ x : Fin m → ZMod p,
        (∏ i : Fin k, ∑ c : ZMod p, (ψ (((∑ j : Fin m, x j ^ (i.val + 1)) - b i) * c) : ℂ)) =
          if x ∈ Sol then (p : ℂ) ^ k else 0 := fun x ↦ by
      have hfac : ∀ i : Fin k,
          (∑ c : ZMod p, (ψ (((∑ j : Fin m, x j ^ (i.val + 1)) - b i) * c) : ℂ)) =
            if ∑ j : Fin m, x j ^ (i.val + 1) = b i then (p : ℂ) else 0 := fun i ↦ by
        rw [FiniteField.sum_traceAddChar_mul p, ZMod.card p]
        simp only [sub_eq_zero]
      simp_rw [hfac]
      by_cases hx : x ∈ Sol
      · simp only [hx, ↓reduceIte]
        have hall : ∀ i : Fin k, ∑ j : Fin m, x j ^ (i.val + 1) = b i :=
          (Finset.mem_filter.mp hx).2
        rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      · simp only [hx, ↓reduceIte]
        have hnot : ¬ ∀ i : Fin k, ∑ j : Fin m, x j ^ (i.val + 1) = b i := fun h ↦
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    have hcount_lhs : (∑ x : Fin m → ZMod p,
        ∏ i : Fin k, ∑ c : ZMod p, (ψ (((∑ j : Fin m, x j ^ (i.val + 1)) - b i) * c) : ℂ)) =
        (Sol.card : ℂ) * (p : ℂ) ^ k := by
      simp_rw [horth]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hcount_rhs : (∑ x : Fin m → ZMod p,
        ∏ i : Fin k, ∑ c : ZMod p, (ψ (((∑ j : Fin m, x j ^ (i.val + 1)) - b i) * c) : ℂ)) =
        ∑ a : Fin k → ZMod p,
          (ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
            (∑ t : ZMod p, (ψ ((diagCharPoly a).eval t) : ℂ)) ^ m := by
      have hexp : ∀ x : Fin m → ZMod p,
          (∏ i : Fin k, ∑ c : ZMod p, (ψ (((∑ j : Fin m, x j ^ (i.val + 1)) - b i) * c) : ℂ)) =
            ∑ a : Fin k → ZMod p,
              (ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
                ∏ j : Fin m, (ψ ((diagCharPoly a).eval (x j)) : ℂ) := fun x ↦ by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← map_sum_addChar ψ Finset.univ, ← map_sum_addChar ψ Finset.univ,
          ← AddChar.map_add_eq_mul]
        congr 1
        simp only [eval_diagCharPoly, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hmul : (∑ j : Fin m, ∑ i : Fin k, x j ^ (i.val + 1) * a i) =
            ∑ j : Fin m, ∑ i : Fin k, a i * x j ^ (i.val + 1) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hmul_b : (∑ i : Fin k, b i * a i) = ∑ i : Fin k, a i * b i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hmul, hmul_b, sub_eq_neg_add]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (_ : Fin m) (t : ZMod p) ↦ (ψ ((diagCharPoly a).eval t) : ℂ)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have heq_main : (Sol.card : ℂ) * (p : ℂ) ^ k =
        (p : ℂ) ^ m + ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p),
          (ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
            (∑ t : ZMod p, (ψ ((diagCharPoly a).eval t) : ℂ)) ^ m := by
      rw [← hcount_lhs, hcount_rhs,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod p))]
      congr 1
      have h0_poly : diagCharPoly (0 : Fin k → ZMod p) = 0 := by
        simp [diagCharPoly]
      simp [h0_poly, ψ, AddChar.map_zero_eq_one, ZMod.card p]
    have hdiff_eq : (Sol.card : ℂ) * (p : ℂ) ^ k - (p : ℂ) ^ m =
        ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p),
          (ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
            (∑ t : ZMod p, (ψ ((diagCharPoly a).eval t) : ℂ)) ^ m := by
      linear_combination heq_main
    set B : ℝ := ((k - 1 : ℕ) : ℝ) * Real.sqrt p
    have hnorm_le : ‖(Sol.card : ℂ) * (p : ℂ) ^ k - (p : ℂ) ^ m‖ ≤
        ((p ^ k - 1 : ℕ) : ℝ) * B ^ m := by
      rw [hdiff_eq]
      calc
        ‖∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p),
            (ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
              (∑ t : ZMod p, (ψ ((diagCharPoly a).eval t) : ℂ)) ^ m‖
          ≤ ∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod p),
              ‖(ψ (- ∑ i : Fin k, a i * b i) : ℂ) *
                (∑ t : ZMod p, (ψ ((diagCharPoly a).eval t) : ℂ)) ^ m‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ Finset.univ.erase (0 : Fin k → ZMod p), B ^ m := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rw [norm_mul, FiniteField.norm_traceAddChar, one_mul, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_sum_traceAddChar_diagCharPoly_le hk_ge2 hpk (Finset.mem_erase.mp ha).1) m
        _ = ((Finset.univ.erase (0 : Fin k → ZMod p)).card : ℝ) * B ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p ^ k - 1 : ℕ) : ℝ) * B ^ m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card p]
    have hp_prime : p.Prime := Fact.out
    have hB_pos : 0 < B := by
      dsimp only [B]
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < k - 1)
      have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp_prime.pos)
      exact mul_pos hk1_pos hsqrt_pos
    have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
    have hstrict : ((p ^ k - 1 : ℕ) : ℝ) * B ^ m < (p : ℝ) ^ k * B ^ m := by
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hB_pos m)
      rw [Nat.cast_sub hpk_ge1, Nat.cast_pow, Nat.cast_one]
      linarith
    have hlt_pm : ‖(Sol.card : ℂ) * (p : ℂ) ^ k - (p : ℂ) ^ m‖ < (p : ℝ) ^ m :=
      (hnorm_le.trans_lt hstrict).trans_le (karatsuba_real_bound hp_prime.two_le hk_ge2 hpk hm)
    have hSol_ne : Sol.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub, norm_neg, norm_pow,
        Complex.norm_natCast] at hlt_pm
      exact lt_irrefl _ hlt_pm
    obtain ⟨x, hx⟩ := hSol_ne
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Reformulation of `ZMod.exists_pow_sum_eq` in terms of `Pi.newtonPowerSumMap`: for $k \ge 1$,
prime $p \ge 9k^2$, $m > 4k \log k$, and $b : \mathrm{Fin}\,k \to \mathbb{Z}/p\mathbb{Z}$, the
simultaneous Newton power-sum map `Pi.newtonPowerSumMap k` hits $b$ on $(\mathbb{Z}/p\mathbb{Z})^m$.
-/
theorem exists_newtonPowerSumMap_eq
    {p k m : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hpk : 9 * k ^ 2 ≤ p)
    (hm : 4 * (k : ℝ) * Real.log k < (m : ℝ)) (b : Fin k → ZMod p) :
    ∃ x : Fin m → ZMod p, Pi.newtonPowerSumMap k x = b := by
  obtain ⟨x, hx⟩ := exists_pow_sum_eq hk hpk hm b
  exact ⟨x, funext fun i ↦ by rw [Pi.newtonPowerSumMap_apply]; exact hx i⟩

end DiagonalSystem

/-! ### 3. Concrete sharp-threshold benchmark witness -/

section Benchmarks

private lemma prime_37 : Nat.Prime 37 := by decide

/-- Concrete sharp-threshold solvability witness for `ZMod.exists_newtonPowerSumMap_eq` at the
smallest admissible prime $p = 37$ for $k = 2$ ($9 \cdot 2^2 = 36 \le 37$) and $m = 6$
($4 \cdot 2 \log 2 < 6$). -/
theorem exists_newtonPowerSumMap_eq_37_two (b : Fin 2 → ZMod 37) :
    ∃ x : Fin 6 → ZMod 37, Pi.newtonPowerSumMap 2 x = b := by
  have _ : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have hlog : 4 * ((2 : ℕ) : ℝ) * Real.log (2 : ℕ) < ((6 : ℕ) : ℝ) := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  exact exists_newtonPowerSumMap_eq (by decide) (by decide) hlog b

end Benchmarks

end ZMod

end

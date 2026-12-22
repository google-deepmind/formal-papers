module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Prime Polynomial Asymptotics, Zeta Function, and Function-Field von Mangoldt Function

Analytic and arithmetic foundations for prime polynomials in `F[X]` over a finite field `F` of
cardinality `q = Nat.card F`: degree-bounded monic and prime polynomial finsets, the real and
complex polynomial zeta functions $\zeta_q(s) = (1 - q^{1-s})^{-1}$, the function-field von
Mangoldt function $\Lambda_q$, the Prime Polynomial Theorem with explicit $O(q^{n/2}/n)$ error
bound, weighted prime-polynomial sum asymptotics for $s < 1$ (specializing at $s = 0$ to
$\Pi_q(n)$), the Mertens-type harmonic prime bound, and the convergent tail bound for $s > 1$,
together with concrete witnesses over `ZMod 3`.

## Main declarations

* `Polynomial.monicPolysLeNatDegree`, `Polynomial.monicIrreduciblesLeFinset`,
  `Polynomial.monicIrreducibleCountLe`, `Polynomial.polyZeta`, `Polynomial.polyZetaComplex`,
  `Polynomial.hasSum_degreeSlice_inv_polyNorm_rpow`.
* `Polynomial.polyVonMangoldt`, `Polynomial.sum_monicDivisors_polyVonMangoldt`,
  `Polynomial.sum_monicPolysOfNatDegree_polyVonMangoldt`.
* `Polynomial.monicIrreducibleCount_le_div`, `Polynomial.abs_monicIrreducibleCount_sub_div_le`,
  `Polynomial.monicIrreducibleCount_sub_div_isBigO`,
  `Polynomial.sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp`,
  `Polynomial.sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_isBigO`,
  `Polynomial.monicIrreducibleCountLe_asymp`, `Polynomial.monicIrreducibleCountLe_isBigO`,
  `Polynomial.sum_monicIrreduciblesLeFinset_inv_polyNorm_sub_log_bound`,
  `Polynomial.sum_monicIrreducibles_gt_inv_polyNorm_rpow_le`.

## References

* Ahammad Mostafa Hossain, *Extreme Values of Quadratic Dirichlet $L$-functions over Monic
  Irreducible Polynomials in $\mathbb{F}_q[t]$*, arXiv:2609.18452 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction.Moebius

namespace Polynomial

/-! ### 1. Degree-Bounded Monic and Irreducible Polynomial Finsets -/

section MonicLeFinset

/-- Monic polynomial degree slices for distinct degrees are pairwise disjoint. -/
theorem disjoint_monicPolysOfNatDegree {F : Type*} [Field F] [Finite F] {k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) :
    Disjoint (monicPolysOfNatDegree F k₁) (monicPolysOfNatDegree F k₂) :=
  Finset.disjoint_left.mpr fun _ hf₁ hf₂ ↦
    hne (((mem_monicPolysOfNatDegree k₁).mp hf₁).2.symm.trans
      ((mem_monicPolysOfNatDegree k₂).mp hf₂).2)

/-- Finite set of all monic polynomials in `F[X]` of natural degree at most `n`. -/
noncomputable def monicPolysLeNatDegree (F : Type*) [Field F] [Finite F] (n : ℕ) : Finset F[X] := by
  classical exact (Finset.range (n + 1)).biUnion (monicPolysOfNatDegree F)

variable {F : Type*} [Field F] [Finite F]

/-- Unfolding of `monicPolysLeNatDegree` as a `Finset.biUnion` of exact-degree slices. -/
theorem monicPolysLeNatDegree_def [DecidableEq F[X]] (n : ℕ) :
    monicPolysLeNatDegree F n = (Finset.range (n + 1)).biUnion (monicPolysOfNatDegree F) := by
  classical ext f; simp [monicPolysLeNatDegree]

/-- Membership in `monicPolysLeNatDegree F n`: monic polynomials of `natDegree ≤ n`. -/
@[simp, grind =] theorem mem_monicPolysLeNatDegree (n : ℕ) {f : F[X]} :
    f ∈ monicPolysLeNatDegree F n ↔ f.Monic ∧ f.natDegree ≤ n := by
  classical
  simp only [monicPolysLeNatDegree_def, Finset.mem_biUnion, Finset.mem_range,
    mem_monicPolysOfNatDegree]
  exact ⟨fun ⟨_, hk, hfm, hdeg⟩ ↦ ⟨hfm, by omega⟩,
    fun ⟨hfm, hle⟩ ↦ ⟨f.natDegree, by omega, hfm, rfl⟩⟩

/-- The only monic polynomial of degree at most `0` over a finite field is `1`. -/
@[simp, grind =] theorem monicPolysLeNatDegree_zero : monicPolysLeNatDegree F 0 = {1} := by
  ext f; simp only [mem_monicPolysLeNatDegree, Finset.mem_singleton, Nat.le_zero]
  refine ⟨fun ⟨hfm, hdeg⟩ ↦ ?_, fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [eq_C_of_natDegree_eq_zero hdeg, ← hdeg, ← leadingCoeff, hfm.leadingCoeff, map_one]

/-- Cardinality of `monicPolysLeNatDegree F n` as the geometric sum `∑ k ≤ n, |F| ^ k`. -/
theorem card_monicPolysLeNatDegree (n : ℕ) :
    (monicPolysLeNatDegree F n).card = ∑ k ∈ Finset.range (n + 1), Nat.card F ^ k := by
  classical
  rw [monicPolysLeNatDegree_def, Finset.card_biUnion fun _ _ _ _ hne ↦
    disjoint_monicPolysOfNatDegree hne]
  exact Finset.sum_congr rfl fun k _ ↦ card_monicPolysOfNatDegree k

/-- Splitting a sum over `monicPolysLeNatDegree F n` by exact degree `k ∈ Finset.range (n + 1)`. -/
theorem sum_monicPolysLeNatDegree {M : Type*} [AddCommMonoid M] (n : ℕ) (g : F[X] → M) :
    ∑ f ∈ monicPolysLeNatDegree F n, g f =
      ∑ k ∈ Finset.range (n + 1), ∑ f ∈ monicPolysOfNatDegree F k, g f := by
  classical
  rw [monicPolysLeNatDegree_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
    disjoint_monicPolysOfNatDegree hne]

end MonicLeFinset

section IrreduciblesLeFinset

/-- Finite set of all monic irreducible polynomials in `F[X]` of natural degree at most `n`. -/
noncomputable def monicIrreduciblesLeFinset (F : Type*) [Semiring F] [Finite F] (n : ℕ) :
    Finset F[X] := by
  classical exact (Finset.Icc 1 n).biUnion (monicIrreduciblesFinset F)

/-- Cumulative prime-polynomial count `Π_q(n)`: number of monic irreducible polynomials in `F[X]`
of degree at most `n`. -/
noncomputable def monicIrreducibleCountLe (F : Type*) [Semiring F] [Finite F] (n : ℕ) : ℕ :=
  (monicIrreduciblesLeFinset F n).card

variable {F : Type*} [Semiring F] [Finite F]

/-- Unfolding of `monicIrreduciblesLeFinset` as a `Finset.biUnion` over degrees `1 ≤ k ≤ n`. -/
theorem monicIrreduciblesLeFinset_def [DecidableEq F[X]] (n : ℕ) :
    monicIrreduciblesLeFinset F n = (Finset.Icc 1 n).biUnion (monicIrreduciblesFinset F) := by
  classical ext f; simp [monicIrreduciblesLeFinset]

/-- Membership in `monicIrreduciblesLeFinset F n`: monic irreducibles of `natDegree ≤ n`. -/
@[simp, grind =] theorem mem_monicIrreduciblesLeFinset (n : ℕ) {f : F[X]} :
    f ∈ monicIrreduciblesLeFinset F n ↔ f.Monic ∧ Irreducible f ∧ f.natDegree ≤ n := by
  classical
  simp only [monicIrreduciblesLeFinset_def, Finset.mem_biUnion, Finset.mem_Icc,
    mem_monicIrreduciblesFinset]
  refine ⟨fun ⟨_, hk, hfm, hfi, hdeg⟩ ↦ ⟨hfm, hfi, hdeg ▸ hk.2⟩, fun ⟨hfm, hfi, hle⟩ ↦ ?_⟩
  have hpos : 1 ≤ f.natDegree := by
    by_contra h0
    have hmem : f ∈ monicIrreduciblesFinset F 0 :=
      mem_monicIrreduciblesFinset.mpr ⟨hfm, hfi, by omega⟩
    simp at hmem
  exact ⟨f.natDegree, ⟨hpos, hle⟩, hfm, hfi, rfl⟩

/-- There are no monic irreducible polynomials of degree at most `0`. -/
@[simp, grind =] theorem monicIrreduciblesLeFinset_zero : monicIrreduciblesLeFinset F 0 = ∅ := by
  classical ext f; simp [monicIrreduciblesLeFinset_def]

/-- Splitting a sum over `monicIrreduciblesLeFinset F n` by exact degree `k ∈ Finset.Icc 1 n`. -/
theorem sum_monicIrreduciblesLeFinset {M : Type*} [AddCommMonoid M] (n : ℕ) (g : F[X] → M) :
    ∑ P ∈ monicIrreduciblesLeFinset F n, g P =
      ∑ k ∈ Finset.Icc 1 n, ∑ P ∈ monicIrreduciblesFinset F k, g P := by
  classical
  rw [monicIrreduciblesLeFinset_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
    disjoint_monicIrreduciblesFinset hne]

/-- Definitional unfolding of `monicIrreducibleCountLe`. -/
theorem monicIrreducibleCountLe_def (n : ℕ) :
    monicIrreducibleCountLe F n = (monicIrreduciblesLeFinset F n).card := rfl

/-- Degree-slice decomposition `Π_q(n) = ∑ k ∈ Finset.Icc 1 n, π_q(k)`. -/
theorem monicIrreducibleCountLe_eq_sum (n : ℕ) :
    monicIrreducibleCountLe F n = ∑ k ∈ Finset.Icc 1 n, monicIrreducibleCount F k := by
  classical
  rw [monicIrreducibleCountLe_def, monicIrreduciblesLeFinset_def,
    Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_monicIrreduciblesFinset hne]
  exact Finset.sum_congr rfl fun k _ ↦ card_monicIrreduciblesFinset F k

/-- `Π_q(0) = 0`. -/
@[simp, grind =] theorem monicIrreducibleCountLe_zero : monicIrreducibleCountLe F 0 = 0 := by
  simp [monicIrreducibleCountLe_def]

end IrreduciblesLeFinset

/-- Over a finite field `F`, `Π_q(1) = |F|`. -/
@[simp, grind =] theorem monicIrreducibleCountLe_one {F : Type*} [Field F] [Finite F] :
    monicIrreducibleCountLe F 1 = Nat.card F := by
  rw [monicIrreducibleCountLe_eq_sum, Finset.Icc_self, Finset.sum_singleton,
    monicIrreducibleCount_one]

/-! ### 2. Polynomial Zeta Function -/

section PolyZeta

/-- Real zeta function of the polynomial ring `F[X]`: `ζ_q(s) = (1 - |F| ^ (1 - s))⁻¹`. -/
noncomputable def polyZeta (F : Type*) (s : ℝ) : ℝ := (1 - (Nat.card F : ℝ) ^ (1 - s))⁻¹

/-- Definitional unfolding of `polyZeta`. -/
theorem polyZeta_def {F : Type*} (s : ℝ) :
    polyZeta F s = (1 - (Nat.card F : ℝ) ^ (1 - s))⁻¹ := rfl

/-- Complex zeta function of the polynomial ring `F[X]`: `ζ_q(s) = (1 - |F| ^ (1 - s))⁻¹`. -/
noncomputable def polyZetaComplex (F : Type*) (s : ℂ) : ℂ := (1 - (Nat.card F : ℂ) ^ (1 - s))⁻¹

/-- Definitional unfolding of `polyZetaComplex`. -/
theorem polyZetaComplex_def {F : Type*} (s : ℂ) :
    polyZetaComplex F s = (1 - (Nat.card F : ℂ) ^ (1 - s))⁻¹ := rfl

/-- For any finite nontrivial `F` and real `s > 1`, `polyZeta F s > 0`. -/
theorem polyZeta_pos {F : Type*} [Finite F] [Nontrivial F] {s : ℝ} (hs : 1 < s) :
    0 < polyZeta F s := by
  rw [polyZeta_def, inv_pos, sub_pos]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Finite.one_lt_card (α := F))) (by linarith)

/-- Exact evaluation at `s = 2`: `ζ_q(2) = q / (q - 1)`. -/
theorem polyZeta_two {F : Type*} [Finite F] [Nontrivial F] :
    polyZeta F 2 = (Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  rw [polyZeta_def, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  field_simp [show (Nat.card F : ℝ) ≠ 0 by linarith, show (Nat.card F : ℝ) - 1 ≠ 0 by linarith]

/-- Degree-slice Dirichlet series representation of `polyZeta F s` for `s > 1`:
`∑' n, ∑ f ∈ monicPolysOfNatDegree F n, |f| ^ (-s) = ζ_q(s)`. -/
theorem hasSum_degreeSlice_inv_polyNorm_rpow {F : Type*} [Field F] [Finite F] {s : ℝ}
    (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ ∑ f ∈ monicPolysOfNatDegree F n, ((polyNorm f : ℝ) ^ s)⁻¹)
      (polyZeta F s) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hterm : ∀ n : ℕ, ∑ f ∈ monicPolysOfNatDegree F n, ((polyNorm f : ℝ) ^ s)⁻¹ =
      ((Nat.card F : ℝ) ^ (1 - s)) ^ n := fun n ↦ by
    have hc : ∑ f ∈ monicPolysOfNatDegree F n, ((polyNorm f : ℝ) ^ s)⁻¹ =
        ∑ _f ∈ monicPolysOfNatDegree F n, (((Nat.card F : ℝ) ^ n) ^ s)⁻¹ :=
      Finset.sum_congr rfl fun f hf ↦ by
        obtain ⟨hfm, hdeg⟩ := (mem_monicPolysOfNatDegree n).mp hf
        rw [hfm.polyNorm, hdeg]; push_cast; rfl
    rw [hc, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul, Nat.cast_pow,
      ← Real.rpow_natCast (Nat.card F : ℝ) n, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  simp_rw [hterm]
  exact hasSum_geometric_of_lt_one (Real.rpow_nonneg hq_pos.le _)
    (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))

end PolyZeta

/-! ### 3. Function-Field von Mangoldt Function -/

section VonMangoldt

variable {F : Type*} [Field F]

private lemma eq_of_monic_irreducible_pow_eq {P₁ P₂ : F[X]} {k₁ k₂ : ℕ}
    (hP₁m : P₁.Monic) (hP₁i : Irreducible P₁) (hk₁ : 1 ≤ k₁)
    (hP₂m : P₂.Monic) (hP₂i : Irreducible P₂) (heq : P₁ ^ k₁ = P₂ ^ k₂) :
    P₁ = P₂ ∧ k₁ = k₂ := by
  obtain ⟨c, hc⟩ := hP₁i.prime.dvd_of_dvd_pow (heq ▸ dvd_pow_self P₁ (by omega))
  have hassoc : Associated P₁ P₂ :=
    (hP₂i.isUnit_or_isUnit hc).elim (fun h ↦ (hP₁i.not_isUnit h).elim) fun h ↦ ⟨h.unit, hc.symm⟩
  obtain rfl : P₁ = P₂ := eq_of_monic_of_associated hP₁m hP₂m hassoc
  have hdeg := congrArg natDegree heq
  rw [hP₁m.natDegree_pow, hP₁m.natDegree_pow] at hdeg
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hP₁i.natDegree_pos hdeg⟩

/-- Function-field von Mangoldt function `Λ_q(f)`: equals `P.natDegree` when `f = P ^ k` for a
monic irreducible polynomial `P` and `k ≥ 1`, and `0` otherwise. -/
noncomputable def polyVonMangoldt (f : F[X]) : ℕ := by
  classical
  exact if h : ∃ P : F[X], ∃ k ≥ 1, P.Monic ∧ Irreducible P ∧ f = P ^ k then
    h.choose.natDegree
  else 0

/-- `polyVonMangoldt 0 = 0`. -/
@[simp, grind =] theorem polyVonMangoldt_zero : polyVonMangoldt (0 : F[X]) = 0 := by
  classical unfold polyVonMangoldt; split_ifs with h
  · obtain ⟨P, k, _, hPm, _, h0⟩ := h; exact (pow_ne_zero k hPm.ne_zero h0.symm).elim
  · rfl

/-- `polyVonMangoldt 1 = 0`. -/
@[simp, grind =] theorem polyVonMangoldt_one : polyVonMangoldt (1 : F[X]) = 0 := by
  classical unfold polyVonMangoldt; split_ifs with h
  · obtain ⟨P, k, hk, _, hPi, h1⟩ := h
    exact (hPi.not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_pow_self P (by omega)))).elim
  · rfl

/-- Evaluation of `polyVonMangoldt` on a monic prime power: `Λ_q(P ^ k) = deg P` for `k ≥ 1`. -/
theorem polyVonMangoldt_prime_pow {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {k : ℕ}
    (hk : 1 ≤ k) : polyVonMangoldt (P ^ k) = P.natDegree := by
  classical unfold polyVonMangoldt; split_ifs with h
  · obtain ⟨m, hm, hQm, hQi, heq⟩ := h.choose_spec
    exact congrArg natDegree (eq_of_monic_irreducible_pow_eq hQm hQi hm hPm hPi heq.symm).1
  · exact (h ⟨P, k, hk, hPm, hPi, rfl⟩).elim

/-- Evaluation of `polyVonMangoldt` on a monic irreducible polynomial: `Λ_q(P) = deg P`. -/
theorem polyVonMangoldt_irreducible {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) :
    polyVonMangoldt P = P.natDegree := by
  simpa using polyVonMangoldt_prime_pow hPm hPi le_rfl

/-- `polyVonMangoldt f = 0` whenever `f` is not a positive power of a monic irreducible. -/
theorem polyVonMangoldt_eq_zero_of_not_prime_pow {f : F[X]}
    (hf : ¬ ∃ P : F[X], ∃ k ≥ 1, P.Monic ∧ Irreducible P ∧ f = P ^ k) :
    polyVonMangoldt f = 0 := by
  classical unfold polyVonMangoldt; simp [hf]

private lemma natDegree_multiset_prod_of_ne_zero (s : Multiset F[X]) (hs : ∀ P ∈ s, P ≠ 0) :
    s.prod.natDegree = (s.map natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ht : ∀ P ∈ t, P ≠ 0 := fun P hP ↦ hs P (Multiset.mem_cons_of_mem hP)
    rw [Multiset.prod_cons, Polynomial.natDegree_mul (hs a (Multiset.mem_cons_self a t))
      (Multiset.prod_ne_zero fun h0 ↦ ht 0 h0 rfl), Multiset.map_cons, Multiset.sum_cons, ih ht]

/-- Divisor-sum identity for `polyVonMangoldt` on arbitrary nonzero polynomials:
`∑ g ∈ monicDivisors f, polyVonMangoldt g = f.natDegree`. -/
theorem sum_monicDivisors_polyVonMangoldt_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    ∑ g ∈ monicDivisors f, polyVonMangoldt g = f.natDegree := by
  classical
  set s := UniqueFactorizationMonoid.normalizedFactors f
  let T : Finset (Σ _ : F[X], ℕ) := s.toFinset.sigma (fun P ↦ Finset.Icc 1 (s.count P))
  have hbij : ∑ x ∈ T, x.1.natDegree =
      ∑ g ∈ (monicDivisors f).filter (fun g ↦ polyVonMangoldt g ≠ 0), polyVonMangoldt g := by
    refine Finset.sum_bij (fun x _ ↦ x.1 ^ x.2) ?_ ?_ ?_ ?_
    · rintro ⟨P, j⟩ hx
      simp only [T, Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx
      obtain ⟨hPi, hPm, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hx.1
      have hrep : Multiset.replicate j P ≤ s := Multiset.le_iff_count.mpr fun Q ↦ by
        by_cases hQP : Q = P
        · subst hQP; simpa using hx.2.2
        · simp [Multiset.count_replicate, Ne.symm hQP]
      have hdvd : P ^ j ∣ f :=
        (UniqueFactorizationMonoid.prod_normalizedFactors hf).dvd_iff_dvd_right.mp
          (by simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hrep)
      rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf,
        polyVonMangoldt_prime_pow hPm hPi hx.2.1]
      exact ⟨⟨hPm.pow j, hdvd⟩, hPi.natDegree_pos.ne'⟩
    · rintro ⟨P₁, j₁⟩ hx₁ ⟨P₂, j₂⟩ hx₂ (heq : P₁ ^ j₁ = P₂ ^ j₂)
      simp only [T, Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx₁ hx₂
      obtain ⟨hP₁i, hP₁m, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hx₁.1
      obtain ⟨hP₂i, hP₂m, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hx₂.1
      obtain ⟨rfl, rfl⟩ := eq_of_monic_irreducible_pow_eq hP₁m hP₁i hx₁.2.1 hP₂m hP₂i heq; rfl
    · intro g hg; rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf] at hg
      have hex : ∃ P : F[X], ∃ j ≥ 1, P.Monic ∧ Irreducible P ∧ g = P ^ j := by
        by_contra hno; exact hg.2 (polyVonMangoldt_eq_zero_of_not_prime_pow hno)
      obtain ⟨P, j, hj1, hPm, hPi, rfl⟩ := hex
      have hle : UniqueFactorizationMonoid.normalizedFactors (P ^ j) ≤ s :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero j hPm.ne_zero) hf).mp hg.1.2
      rw [Irreducible.normalizedFactors_pow hPi j,
        (Polynomial.normalize_eq_self_iff_monic hPm.ne_zero).mpr hPm] at hle
      have hcnt : j ≤ s.count P := by
        simpa [Multiset.count_replicate] using Multiset.le_iff_count.mp hle P
      exact ⟨⟨P, j⟩, Finset.mem_sigma.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp (lt_of_lt_of_le (by omega) hcnt)),
        Finset.mem_Icc.mpr ⟨hj1, hcnt⟩⟩, rfl⟩
    · rintro ⟨P, j⟩ hx
      simp only [T, Finset.mem_sigma, Multiset.mem_toFinset, Finset.mem_Icc] at hx
      obtain ⟨hPi, hPm, _⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hx.1
      exact (polyVonMangoldt_prime_pow hPm hPi hx.2.1).symm
  rw [← Finset.sum_filter_ne_zero, ← hbij, Finset.sum_sigma]
  calc ∑ P ∈ s.toFinset, ∑ _j ∈ Finset.Icc 1 (s.count P), P.natDegree
    _ = ∑ P ∈ s.toFinset, s.count P • P.natDegree :=
        Finset.sum_congr rfl fun P _ ↦ by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    _ = (s.map natDegree).sum := (Finset.sum_multiset_map_count s natDegree).symm
    _ = s.prod.natDegree := (natDegree_multiset_prod_of_ne_zero s fun P hP ↦
        ((Polynomial.mem_normalizedFactors_iff hf).mp hP).1.ne_zero).symm
    _ = f.natDegree := natDegree_eq_of_degree_eq
        (degree_eq_degree_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hf))

/-- Divisor-sum identity for `polyVonMangoldt` on monic polynomials. -/
theorem sum_monicDivisors_polyVonMangoldt {f : F[X]} (hf : f.Monic) :
    ∑ g ∈ monicDivisors f, polyVonMangoldt g = f.natDegree :=
  sum_monicDivisors_polyVonMangoldt_of_ne_zero hf.ne_zero

/-- Degree-slice sum of `polyVonMangoldt`: for `0 < n`,
`∑ f ∈ monicPolysOfNatDegree F n, polyVonMangoldt f = Nat.card F ^ n`. -/
theorem sum_monicPolysOfNatDegree_polyVonMangoldt [Finite F] {n : ℕ} (hn : 0 < n) :
    ∑ f ∈ monicPolysOfNatDegree F n, polyVonMangoldt f = Nat.card F ^ n := by
  classical
  let T : Finset (Σ _ : ℕ, F[X]) := n.divisors.sigma (monicIrreduciblesFinset F)
  have hbij : ∑ x ∈ T, x.1 =
      ∑ f ∈ (monicPolysOfNatDegree F n).filter (fun f ↦ polyVonMangoldt f ≠ 0),
        polyVonMangoldt f := by
    refine Finset.sum_bij (fun x _ ↦ x.2 ^ (n / x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨d, P⟩ hx
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx
      obtain ⟨⟨hdvd, _⟩, hPm, hPi, hdeg⟩ := hx
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      rw [Finset.mem_filter, mem_monicPolysOfNatDegree,
        polyVonMangoldt_prime_pow hPm hPi (Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos),
        hdeg, hPm.natDegree_pow, hdeg, Nat.div_mul_cancel hdvd]
      exact ⟨⟨hPm.pow _, rfl⟩, hdpos.ne'⟩
    · rintro ⟨d₁, P₁⟩ hx₁ ⟨d₂, P₂⟩ hx₂ (heq : P₁ ^ (n / d₁) = P₂ ^ (n / d₂))
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx₁ hx₂
      obtain ⟨rfl, _⟩ := eq_of_monic_irreducible_pow_eq hx₁.2.1 hx₁.2.2.1
        (Nat.div_pos (Nat.le_of_dvd hn hx₁.1.1) (Nat.pos_of_dvd_of_pos hx₁.1.1 hn))
        hx₂.2.1 hx₂.2.2.1 heq
      obtain rfl : d₁ = d₂ := hx₁.2.2.2.symm.trans hx₂.2.2.2; rfl
    · intro f hf; rw [Finset.mem_filter, mem_monicPolysOfNatDegree] at hf
      have hex : ∃ P : F[X], ∃ k ≥ 1, P.Monic ∧ Irreducible P ∧ f = P ^ k := by
        by_contra hno; exact hf.2 (polyVonMangoldt_eq_zero_of_not_prime_pow hno)
      obtain ⟨P, k, _, hPm, hPi, rfl⟩ := hex
      have hdeg_eq : k * P.natDegree = n := by rw [← hPm.natDegree_pow, hf.1.2]
      exact ⟨⟨P.natDegree, P⟩, Finset.mem_sigma.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨k, by rw [mul_comm, hdeg_eq]⟩, hn.ne'⟩,
          mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩⟩,
        by rw [← hdeg_eq, Nat.mul_div_cancel _ hPi.natDegree_pos]⟩
    · rintro ⟨d, P⟩ hx
      simp only [T, Finset.mem_sigma, Nat.mem_divisors, mem_monicIrreduciblesFinset] at hx
      rw [polyVonMangoldt_prime_pow hx.2.1 hx.2.2.1
        (Nat.div_pos (Nat.le_of_dvd hn hx.1.1) (Nat.pos_of_dvd_of_pos hx.1.1 hn)), hx.2.2.2]
  rw [← Finset.sum_filter_ne_zero, ← hbij, Finset.sum_sigma]
  calc ∑ d ∈ n.divisors, ∑ _P ∈ monicIrreduciblesFinset F d, d
    _ = ∑ d ∈ n.divisors, d * monicIrreducibleCount F d := Finset.sum_congr rfl fun d _ ↦ by
        rw [Finset.sum_const, card_monicIrreduciblesFinset, smul_eq_mul, mul_comm]
    _ = Nat.card F ^ n := sum_divisors_mul_monicIrreducibleCount F hn

end VonMangoldt

/-! ### 4. Prime Polynomial Theorem (Rosen, Theorem 2.2) -/

section PrimePolynomialTheorem

variable {F : Type*} [Field F] [Finite F]

private lemma sum_Icc_pow_le_two_mul {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have : 2 * q ^ k ≤ q ^ (k + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hq (pow_nonneg (by linarith) k)
    linarith

/-- Upper bound from the Prime Polynomial Theorem: for `1 ≤ n`, `π_q(n) ≤ q ^ n / n`. -/
theorem monicIrreducibleCount_le_div {n : ℕ} (hn : 1 ≤ n) :
    (monicIrreducibleCount F n : ℝ) ≤ (Nat.card F : ℝ) ^ n / n := by
  have hnat : (n : ℝ) * (monicIrreducibleCount F n : ℝ) ≤ (Nat.card F : ℝ) ^ n := by
    exact_mod_cast mul_monicIrreducibleCount_le_natCard_pow F (by omega)
  exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n))).mpr (by linarith)

/-- **Prime Polynomial Theorem (Explicit Error Bound)**: for every finite field `F` of cardinality
`q = Nat.card F` and every `1 ≤ n`,
`|(monicIrreducibleCount F n : ℝ) - q ^ n / n| ≤ 2 * q ^ (n / 2) / n`. -/
theorem abs_monicIrreducibleCount_sub_div_le {n : ℕ} (hn : 1 ≤ n) :
    |(monicIrreducibleCount F n : ℝ) - (Nat.card F : ℝ) ^ n / n| ≤
      2 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n := by
  have hq2_nat : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq2_nat
  set q : ℝ := (Nat.card F : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmoeb : (n : ℝ) * (monicIrreducibleCount F n : ℝ) - q ^ n =
      ∑ d ∈ n.properDivisors, (μ (n / d) : ℝ) * q ^ d := by
    have hz := mul_monicIrreducibleCount_eq_sum_moebius_divisors F (by omega : 0 < n)
    rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons,
      Nat.div_self (by omega : 0 < n), ArithmeticFunction.moebius_apply_one, one_mul] at hz
    have hreal := congrArg (Int.cast : ℤ → ℝ) hz; push_cast at hreal; linarith
  have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := fun d hd ↦ by
    rw [Nat.mem_properDivisors] at hd
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), ?_⟩
    obtain ⟨k, hk⟩ := hd.1
    have hk2 : 2 ≤ k := by
      by_contra hlt; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> omega
    exact (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have habs_mul : |(n : ℝ) * (monicIrreducibleCount F n : ℝ) - q ^ n| ≤ 2 * q ^ ((n : ℝ) / 2) := by
    rw [hmoeb]
    calc |∑ d ∈ n.properDivisors, (μ (n / d) : ℝ) * q ^ d|
      _ ≤ ∑ d ∈ n.properDivisors, |(μ (n / d) : ℝ) * q ^ d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.properDivisors, q ^ d := Finset.sum_le_sum fun d _ ↦ by
          have hqd : (0 : ℝ) ≤ q ^ d := pow_nonneg (by linarith) d
          have hmu : |(μ (n / d) : ℝ)| ≤ 1 := by
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n / d))
          rw [abs_mul, abs_of_nonneg hqd]; nlinarith
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), q ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (by linarith) _
      _ ≤ 2 * q ^ (n / 2) := sum_Icc_pow_le_two_mul hq2 (n / 2)
      _ ≤ 2 * q ^ ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left (by
          rw [← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have hdiv : ((2 * (n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
          push_cast at hdiv; linarith) (by norm_num)
  rw [show (monicIrreducibleCount F n : ℝ) - q ^ n / n =
      ((n : ℝ) * (monicIrreducibleCount F n : ℝ) - q ^ n) / n by field_simp,
    abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right habs_mul hn_pos.le

/-- **Prime Polynomial Theorem (Asymptotic `IsBigO` Form)**:
`π_q(n) - q ^ n / n = O(q ^ (n / 2) / n)` as `n → ∞`. -/
theorem monicIrreducibleCount_sub_div_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (monicIrreducibleCount F n : ℝ) - (Nat.card F : ℝ) ^ n / n)
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg n)),
    ← mul_div_assoc]
  exact abs_monicIrreducibleCount_sub_div_le hn

end PrimePolynomialTheorem

/-! ### 5. Weighted Prime Polynomial Sums, `Π_q(n)` Asymptotics, Harmonic Sum, and Tail Bound -/

section WeightedPrimeSums

private lemma exists_nat_mul_pow_le_div_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M > 0, ∀ n : ℕ, 1 ≤ n → (n : ℝ) * r ^ n ≤ M / (n : ℝ) ^ 2 := by
  have ha : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hlog : 0 < Real.log r⁻¹ := Real.log_pos ha
  refine ⟨6 / (Real.log r⁻¹) ^ 3, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp := Real.pow_div_factorial_le_exp (Real.log r⁻¹ * (n : ℝ))
    (mul_nonneg hlog.le hn_pos.le) 3
  have ha_eq : Real.exp (Real.log r⁻¹ * (n : ℝ)) = (r ^ n)⁻¹ := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (by linarith), inv_pow]
  rw [ha_eq, mul_pow, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num,
    div_le_iff₀ (by norm_num)] at hexp
  have hrnp : 0 < r ^ n := pow_pos hr0 n
  have h3 : (n : ℝ) ^ 3 * r ^ n ≤ 6 / (Real.log r⁻¹) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hexp hrnp.le
    rw [mul_comm ((r ^ n)⁻¹) 6, mul_assoc 6, inv_mul_cancel₀ hrnp.ne', mul_one, mul_assoc] at hmul
    exact (le_div_iff₀' (pow_pos hlog 3)).mpr hmul
  rw [le_div_iff₀ (pow_pos hn_pos 2), mul_comm ((n : ℝ) * _), ← mul_assoc,
    show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring]
  exact h3

private lemma sum_range_pow_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1r.le

private lemma sum_range_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ ((1 - r) ^ 2)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hid : ∀ m : ℕ, (1 - r) * (∑ j ∈ Finset.range (m + 1), (j : ℝ) * r ^ j) +
      (m : ℝ) * r ^ (m + 1) = ∑ j ∈ Finset.range m, r ^ (j + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun j ↦ (j : ℝ) * r ^ j), mul_add,
        Finset.sum_range_succ (f := fun j ↦ r ^ (j + 1))]
      push_cast; linarith [show (1 - r) * (((k : ℝ) + 1) * r ^ (k + 1)) +
        ((k : ℝ) + 1) * r ^ (k + 1 + 1) - (k : ℝ) * r ^ (k + 1) = r ^ (k + 1) by ring]
  have hgeom : ∑ j ∈ Finset.range n, r ^ (j + 1) ≤ (1 - r)⁻¹ := by
    calc _ = r * ∑ j ∈ Finset.range n, r ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      _ ≤ 1 * (1 - r)⁻¹ := mul_le_mul hr1.le (sum_range_pow_le_inv_sub hr0 hr1 n)
          (Finset.sum_nonneg fun j _ ↦ pow_nonneg hr0 j) zero_le_one
      _ = (1 - r)⁻¹ := one_mul _
  have hmul : (1 - r) * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * r ^ j ≤ (1 - r)⁻¹ := by
    have : 0 ≤ (n : ℝ) * r ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
    linarith [hid n]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun j _ _ ↦
    mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hr0 j)).trans (by
      rw [sq, mul_inv]; exact (le_div_iff₀' h1r).mpr (by simpa [div_eq_mul_inv] using hmul))

private lemma sum_monicIrreduciblesFinset_inv_polyNorm_rpow {F : Type*} [Field F] [Finite F]
    (s : ℝ) (k : ℕ) :
    ∑ P ∈ monicIrreduciblesFinset F k, ((polyNorm P : ℝ) ^ s)⁻¹ =
      (monicIrreducibleCount F k : ℝ) * ((Nat.card F : ℝ) ^ ((k : ℝ) * s))⁻¹ := by
  have hc : ∑ P ∈ monicIrreduciblesFinset F k, ((polyNorm P : ℝ) ^ s)⁻¹ =
      ∑ _P ∈ monicIrreduciblesFinset F k, ((Nat.card F : ℝ) ^ ((k : ℝ) * s))⁻¹ :=
    Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨hPm, _, hdeg⟩ := mem_monicIrreduciblesFinset.mp hP
      rw [hPm.polyNorm, hdeg, Nat.cast_pow, ← Real.rpow_natCast (Nat.card F : ℝ) k,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [hc, Finset.sum_const, card_monicIrreduciblesFinset, nsmul_eq_mul]

private lemma harmonic_sub_log_abs_le_one {n : ℕ} (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ - Real.log n| ≤ 1 := by
  have hind : ∀ m ≥ 1, Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ ∧
      ∑ k ∈ Finset.Icc 1 m, ((k : ℝ))⁻¹ ≤ Real.log m + 1 := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, Real.log_one,
        zero_add, le_refl, and_true]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢; linarith
    | succ k hk ih =>
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hup : Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
          (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← Real.log_div (by positivity) hk1_pos.ne']
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) /
          ((k + 1 : ℕ) : ℝ) by positivity)
        have : ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      have hlo : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
        have : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp; ring
        linarith
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hmono : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)
  exact abs_le.mpr ⟨by linarith [(hind n hn).1], by linarith [(hind n hn).2]⟩

private lemma prime_slice_diff_bound {F : Type*} [Field F] [Finite F] {s : ℝ} (hs : s < 1) :
    ∃ C₁ > 0, ∀ n ≥ 1,
      |∑ k ∈ Finset.Icc 1 n,
          (monicIrreducibleCount F k : ℝ) * ((Nat.card F : ℝ) ^ ((k : ℝ) * s))⁻¹ -
        ∑ k ∈ Finset.Icc 1 n, (Nat.card F : ℝ) ^ ((k : ℝ) * (1 - s)) / k| ≤
      C₁ * ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / (n : ℝ) ^ 2) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := by linarith
  set δ : ℝ := 1 - s
  set α : ℝ := min δ (1 / 2)
  have hα : 0 < α := lt_min (by linarith) (by norm_num)
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_nat_mul_pow_le_div_sq
    (Real.rpow_pos_of_pos hq_pos (-α)) (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  refine ⟨2 * M₁, by positivity, fun n hn ↦ ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.Icc 1 n,
        ((monicIrreducibleCount F k : ℝ) * (q ^ ((k : ℝ) * s))⁻¹ - q ^ ((k : ℝ) * δ) / k)|
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
        |(monicIrreducibleCount F k : ℝ) * (q ^ ((k : ℝ) * s))⁻¹ - q ^ ((k : ℝ) * δ) / k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, 2 * q ^ ((n : ℝ) * δ - (n : ℝ) * α) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hqks : 0 < q ^ ((k : ℝ) * s) := Real.rpow_pos_of_pos hq_pos _
          have hrew : q ^ ((k : ℝ) * δ) / k = (q ^ k / k) * (q ^ ((k : ℝ) * s))⁻¹ := by
            rw [← Real.rpow_natCast q k, div_mul_eq_mul_div, ← Real.rpow_neg hq_pos.le,
              ← Real.rpow_add hq_pos, show (k : ℝ) + -((k : ℝ) * s) = (k : ℝ) * δ by
                simp only [δ]; ring]
          rw [hrew, ← sub_mul, abs_mul, abs_of_pos (inv_pos.mpr hqks)]
          have hbound : |(monicIrreducibleCount F k : ℝ) - q ^ k / k| ≤ 2 * q ^ ((k : ℝ) / 2) / k :=
            abs_monicIrreducibleCount_sub_div_le hk.1
          have h1 : |(monicIrreducibleCount F k : ℝ) - q ^ k / k| * (q ^ ((k : ℝ) * s))⁻¹ ≤
              2 * q ^ ((k : ℝ) * (1 / 2 - s)) / k :=
            (mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hqks.le)).trans_eq (by
              rw [← Real.rpow_neg hq_pos.le, show (2 * q ^ ((k : ℝ) / 2) / k) *
                  q ^ (-((k : ℝ) * s)) = 2 * (q ^ ((k : ℝ) / 2) * q ^ (-((k : ℝ) * s))) / k by
                ring, ← Real.rpow_add hq_pos,
                show (k : ℝ) / 2 + -((k : ℝ) * s) = (k : ℝ) * (1 / 2 - s) by ring])
          have hexp : (k : ℝ) * (1 / 2 - s) ≤ (n : ℝ) * δ - (n : ℝ) * α := by
            by_cases hs_half : 1 / 2 - s ≤ 0
            · have : (k : ℝ) * (1 / 2 - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hs_half
              have : α ≤ δ := min_le_left _ _; nlinarith
            · push Not at hs_half
              have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
              have : α ≤ 1 / 2 := min_le_right _ _
              have : (k : ℝ) * (1 / 2 - s) ≤ (n : ℝ) * (1 / 2 - s) :=
                mul_le_mul_of_nonneg_right hkn hs_half.le
              have : (n : ℝ) * (1 / 2 - s) = (n : ℝ) * δ - (n : ℝ) * (1 / 2) := by
                simp only [δ]; ring
              nlinarith
          exact (h1.trans (div_le_self (by positivity) (by exact_mod_cast hk.1))).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (by norm_num))
    _ = 2 * ((n : ℝ) * (q ^ (-α)) ^ n) * q ^ ((n : ℝ) * δ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← Real.rpow_natCast (q ^ (-α)) n, ← Real.rpow_mul hq_pos.le,
          show 2 * ((n : ℝ) * q ^ (-α * (n : ℝ))) * q ^ ((n : ℝ) * δ) =
            (n : ℝ) * (2 * (q ^ ((n : ℝ) * δ) * q ^ (-α * (n : ℝ)))) by ring,
          ← Real.rpow_add hq_pos, show (n : ℝ) * δ + -α * (n : ℝ) = (n : ℝ) * δ - (n : ℝ) * α by
            ring]
    _ ≤ 2 * (M₁ / (n : ℝ) ^ 2) * q ^ ((n : ℝ) * δ) := by
        have := hM₁ n hn; gcongr
    _ = 2 * M₁ * (q ^ ((n : ℝ) * δ) / (n : ℝ) ^ 2) := by ring

private lemma geom_harmonic_asymp_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ C₂ > 0, ∀ n ≥ 1,
      |∑ j ∈ Finset.range n, r ^ j / (n - j : ℝ) - (1 - r)⁻¹ / n| ≤ C₂ / (n : ℝ) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_nat_mul_pow_le_div_sq hr0 hr1
  have hr_half_pos : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr0 _
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := exists_nat_mul_pow_le_div_sq hr_half_pos
    (Real.rpow_lt_one hr0.le hr1 (by norm_num))
  refine ⟨2 * ((1 - r) ^ 2)⁻¹ + M₃ + M₂ / (1 - r), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgeom_id : (1 - r)⁻¹ / n =
      (∑ j ∈ Finset.range n, r ^ j / n) + r ^ n / (n * (1 - r)) := by
    have hsum : ∑ j ∈ Finset.range n, r ^ j = (1 - r ^ n) / (1 - r) := by
      rw [geom_sum_eq hr1.ne]; field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum]; field_simp [hn_pos.ne', h1r.ne']; ring
  have hdiff : ∑ j ∈ Finset.range n, r ^ j / (n - j : ℝ) - (1 - r)⁻¹ / n =
      (∑ j ∈ Finset.range n, r ^ j * (j / ((n : ℝ) * (n - j : ℝ)))) - r ^ n / (n * (1 - r)) := by
    rw [hgeom_id, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    field_simp [hn_pos.ne', show (n : ℝ) - (j : ℝ) ≠ 0 by linarith]; ring
  have hlow : ∑ j ∈ (Finset.range n).filter (fun j ↦ 2 * j ≤ n),
        r ^ j * (j / ((n : ℝ) * (n - j : ℝ))) ≤ 2 * ((1 - r) ^ 2)⁻¹ / (n : ℝ) ^ 2 := by
    calc _ ≤ ∑ j ∈ (Finset.range n).filter (fun j ↦ 2 * j ≤ n),
          (2 / (n : ℝ) ^ 2) * ((j : ℝ) * r ^ j) := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hj
          have h2j : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
          have hfr : (j : ℝ) / ((n : ℝ) * ((n : ℝ) - j)) ≤ (j : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
          exact (mul_le_mul_of_nonneg_left hfr (pow_nonneg hr0.le j)).trans_eq
            (by field_simp [hn_pos.ne'])
      _ ≤ (2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
      _ ≤ (2 / (n : ℝ) ^ 2) * ((1 - r) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_mul_pow_le hr0.le hr1 n) (by positivity)
      _ = 2 * ((1 - r) ^ 2)⁻¹ / (n : ℝ) ^ 2 := by ring
  have hhigh : ∑ j ∈ (Finset.range n).filter (fun j ↦ ¬ 2 * j ≤ n),
        r ^ j * (j / ((n : ℝ) * (n - j : ℝ))) ≤ M₃ / (n : ℝ) ^ 2 := by
    have hrn_eq : r ^ ((n : ℝ) / 2) = (r ^ (1 / 2 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hr0.le]; congr 1; ring
    calc _ ≤ ∑ _j ∈ (Finset.range n).filter (fun j ↦ ¬ 2 * j ≤ n), r ^ ((n : ℝ) / 2) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hj
            have hnj1 : (1 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
              have : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.1
              push_cast at this; linarith
            have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.1.le
            have hfr : (j : ℝ) / ((n : ℝ) * ((n : ℝ) - j)) ≤ 1 := by
              rw [div_le_one (by nlinarith)]; nlinarith
            have h2j_ge : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * j)
            refine (mul_le_of_le_one_right (pow_nonneg hr0.le j) hfr).trans ?_
            rw [← Real.rpow_natCast r j]
            exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
      _ ≤ (n : ℝ) * (r ^ (1 / 2 : ℝ)) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul, hrn_eq]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n))
            (pow_nonneg hr_half_pos.le n)
      _ ≤ M₃ / (n : ℝ) ^ 2 := hM₃ n hn
  have htail : r ^ n / (n * (1 - r)) ≤ (M₂ / (1 - r)) / (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrn_le : r ^ n / n ≤ (n : ℝ) * r ^ n := by
      calc r ^ n / n ≤ r ^ n := div_le_self (pow_nonneg hr0.le n) hn1
        _ ≤ (n : ℝ) * r ^ n := le_mul_of_one_le_left (pow_nonneg hr0.le n) hn1
    calc r ^ n / (n * (1 - r)) = (r ^ n / n) / (1 - r) := (div_div _ _ _).symm
      _ ≤ (M₂ / (n : ℝ) ^ 2) / (1 - r) :=
          div_le_div_of_nonneg_right (hrn_le.trans (hM₂ n hn)) h1r.le
      _ = (M₂ / (1 - r)) / (n : ℝ) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, r ^ j * (j / ((n : ℝ) * (n - j : ℝ))) :=
    Finset.sum_nonneg fun j hj ↦ by
      have : (j : ℝ) < (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      exact mul_nonneg (pow_nonneg hr0.le j) (div_nonneg (Nat.cast_nonneg j) (by nlinarith))
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j ↦ 2 * j ≤ n)
    (fun j ↦ r ^ j * (j / ((n : ℝ) * (n - j : ℝ))))).symm
  rw [hdiff]
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ = _ + _ := by rw [abs_of_nonneg hsum_nn, abs_of_nonneg (by positivity)]
    _ ≤ (2 * ((1 - r) ^ 2)⁻¹ / (n : ℝ) ^ 2 + M₃ / (n : ℝ) ^ 2) + (M₂ / (1 - r)) / (n : ℝ) ^ 2 := by
        rw [hpart]; linarith
    _ = (2 * ((1 - r) ^ 2)⁻¹ + M₃ + M₂ / (1 - r)) / (n : ℝ) ^ 2 := by ring

variable {F : Type*} [Field F] [Finite F]

/-- **Weighted Prime-Polynomial Sum Asymptotics (Explicit Bound)**: for every finite field `F` of
cardinality `q = Nat.card F` and every real `s < 1`, there exists `C > 0` such that for all `n ≥ 1`,
`|∑_{deg P ≤ n} |P|^{-s} - ζ_q(2 - s) * (q^{n(1-s)} / n)| ≤ C * (q^{n(1-s)} / n^2)`. -/
theorem sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp {s : ℝ} (hs : s < 1) :
    ∃ C > 0, ∀ n ≥ 1,
      |∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹ -
          polyZeta F (2 - s) * ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n)| ≤
        C * ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / (n : ℝ) ^ 2) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := by linarith
  set δ : ℝ := 1 - s
  set r : ℝ := q ^ (-δ)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := prime_slice_diff_bound (F := F) hs
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := geom_harmonic_asymp_bound
    (Real.rpow_pos_of_pos hq_pos (-δ)) (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  refine ⟨C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  have hqn_pos : 0 < q ^ ((n : ℝ) * δ) := Real.rpow_pos_of_pos hq_pos _
  have hzeta : polyZeta F (2 - s) = (1 - r)⁻¹ := by
    rw [polyZeta_def]; congr 2; simp only [r, δ]; congr 1; ring
  let mainSum : ℝ := ∑ k ∈ Finset.Icc 1 n, q ^ ((k : ℝ) * δ) / k
  have hrev : mainSum = q ^ ((n : ℝ) * δ) * ∑ j ∈ Finset.range n, r ^ j / (n - j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub hk.2, show (n : ℝ) - ((n : ℝ) - (k : ℝ)) = (k : ℝ) by ring,
          ← mul_div_assoc]
        congr 1; rw [← Real.rpow_natCast r (n - k), ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos, Nat.cast_sub hk.2]; congr 1; ring)
  have hE₂ : |mainSum - (1 - r)⁻¹ * (q ^ ((n : ℝ) * δ) / n)| ≤
      C₂ * (q ^ ((n : ℝ) * δ) / (n : ℝ) ^ 2) := by
    rw [hrev, show (1 - r)⁻¹ * (q ^ ((n : ℝ) * δ) / n) = q ^ ((n : ℝ) * δ) * ((1 - r)⁻¹ / n) by
      ring, ← mul_sub, abs_mul, abs_of_pos hqn_pos]
    exact (mul_le_mul_of_nonneg_left (hC₂ n hn) hqn_pos.le).trans_eq (by ring)
  rw [sum_monicIrreduciblesLeFinset, Finset.sum_congr rfl fun k _ ↦
    sum_monicIrreduciblesFinset_inv_polyNorm_rpow s k, hzeta]
  have htri := abs_add_le
    (∑ k ∈ Finset.Icc 1 n, (monicIrreducibleCount F k : ℝ) * (q ^ ((k : ℝ) * s))⁻¹ - mainSum)
    (mainSum - (1 - r)⁻¹ * (q ^ ((n : ℝ) * δ) / n))
  rw [sub_add_sub_cancel] at htri
  linarith [hC₁ n hn]

/-- **Weighted Prime-Polynomial Sum Asymptotics (`IsBigO` Form)**: for real `s < 1`,
`∑_{deg P ≤ n} |P|^{-s} - ζ_q(2 - s) * (q^{n(1-s)} / n) = O(q^{n(1-s)} / n^2)`. -/
theorem sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_isBigO {s : ℝ} (hs : s < 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹ -
        polyZeta F (2 - s) * ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n))
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / (n : ℝ) ^ 2) := by
  obtain ⟨C, _, hC⟩ := sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp (F := F) hs
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))]
  exact hC n hn

/-- Normalized relative-error `O(1 / n)` form of the weighted prime-polynomial sum asymptotics
for real `s < 1`. -/
theorem sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_rel_isBigO {s : ℝ} (hs : s < 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹) /
          ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n) - polyZeta F (2 - s))
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  obtain ⟨C, _, hC⟩ := sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp (F := F) hs
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Nat.card_pos (α := F))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden : 0 < (Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n :=
    div_pos (Real.rpow_pos_of_pos hq_pos _) hn_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos),
    show (∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹) /
        ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n) - polyZeta F (2 - s) =
      (∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹ -
        polyZeta F (2 - s) * ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n)) /
        ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n) by field_simp [hden.ne'],
    abs_div, abs_of_pos hden]
  exact (div_le_div_of_nonneg_right (hC n hn) hden.le).trans_eq (by
    field_simp [(Real.rpow_pos_of_pos hq_pos _).ne', hn_pos.ne'])

/-- Normalized relative-error `O(Real.log n / n)` form of the weighted prime-polynomial sum
asymptotics for real `s < 1`. -/
theorem sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_rel_isBigO_log {s : ℝ} (hs : s < 1) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ) ^ s)⁻¹) /
          ((Nat.card F : ℝ) ^ ((n : ℝ) * (1 - s)) / n) - polyZeta F (2 - s))
      (fun n : ℕ ↦ Real.log n / n) := by
  refine (sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_rel_isBigO hs).trans
    (Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hn3)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos),
    abs_of_nonneg (div_nonneg (by linarith) hn_pos.le), one_mul]
  exact div_le_div_of_nonneg_right hlog1 hn_pos.le

/-- **Cumulative Prime-Polynomial Asymptotics (Explicit Bound)**: for every finite field `F` of
cardinality `q = Nat.card F`, there exists `C > 0` such that for all `n ≥ 1`,
`|Π_q(n) - (q / (q - 1)) * (q^n / n)| ≤ C * (q^n / n^2)`. -/
theorem monicIrreducibleCountLe_asymp :
    ∃ C > 0, ∀ n ≥ 1,
      |(monicIrreducibleCountLe F n : ℝ) -
          ((Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1)) * ((Nat.card F : ℝ) ^ n / n)| ≤
        C * ((Nat.card F : ℝ) ^ n / (n : ℝ) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_monicIrreduciblesLeFinset_inv_polyNorm_rpow_asymp (F := F) one_pos
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have h := hC n hn
  simp only [Real.rpow_zero, inv_one, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero,
    Real.rpow_natCast] at h
  rwa [← monicIrreducibleCountLe_def, polyZeta_two] at h

/-- **Cumulative Prime-Polynomial Asymptotics (`IsBigO` Form)**:
`Π_q(n) - (q / (q - 1)) * (q ^ n / n) = O(q ^ n / n ^ 2)` as `n → ∞`. -/
theorem monicIrreducibleCountLe_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (monicIrreducibleCountLe F n : ℝ) -
        ((Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1)) * ((Nat.card F : ℝ) ^ n / n))
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ n / (n : ℝ) ^ 2) := by
  obtain ⟨C, _, hC⟩ := monicIrreducibleCountLe_asymp (F := F)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnn : 0 ≤ (Nat.card F : ℝ) ^ n / (n : ℝ) ^ 2 :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (sq_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hC n hn

/-- **Mertens-Type Harmonic Prime Sum Bound**: over any finite field `F`, there exists `C > 0`
such that for all `n ≥ 1`, `|∑_{deg P ≤ n} |P|⁻¹ - Real.log n| ≤ C`. -/
theorem sum_monicIrreduciblesLeFinset_inv_polyNorm_sub_log_bound :
    ∃ C > 0, ∀ n ≥ 1,
      |∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ))⁻¹ - Real.log n| ≤ C := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := by linarith
  set ρ : ℝ := q ^ (-(1 / 2 : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨2 * (1 - ρ)⁻¹ + 1, by positivity, fun n hn ↦ ?_⟩
  have hsum_eq : ∑ P ∈ monicIrreduciblesLeFinset F n, ((polyNorm P : ℝ))⁻¹ =
      ∑ k ∈ Finset.Icc 1 n, (monicIrreducibleCount F k : ℝ) * (q ^ k)⁻¹ := by
    rw [sum_monicIrreduciblesLeFinset]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa [Real.rpow_one, Real.rpow_natCast] using
        sum_monicIrreduciblesFinset_inv_polyNorm_rpow (F := F) 1 k
  have hsplit : ∑ k ∈ Finset.Icc 1 n, (monicIrreducibleCount F k : ℝ) * (q ^ k)⁻¹ - Real.log n =
      (∑ k ∈ Finset.Icc 1 n, ((monicIrreducibleCount F k : ℝ) - q ^ k / k) * (q ^ k)⁻¹) +
        (∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ - Real.log n) := by
    rw [← add_sub_assoc, ← Finset.sum_add_distrib]
    exact congrArg (· - Real.log n) (Finset.sum_congr rfl fun k _ ↦ by
      field_simp [(pow_pos hq_pos k).ne']; ring)
  have herr : |∑ k ∈ Finset.Icc 1 n,
        ((monicIrreducibleCount F k : ℝ) - q ^ k / k) * (q ^ k)⁻¹| ≤ 2 * (1 - ρ)⁻¹ := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n,
          |((monicIrreducibleCount F k : ℝ) - q ^ k / k) * (q ^ k)⁻¹| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * ρ ^ k := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have hqk : 0 < q ^ k := pow_pos hq_pos k
          rw [abs_mul, abs_of_pos (inv_pos.mpr hqk)]
          have hbound : |(monicIrreducibleCount F k : ℝ) - q ^ k / k| ≤ 2 * q ^ ((k : ℝ) / 2) / k :=
            abs_monicIrreducibleCount_sub_div_le hk.1
          have hle := (mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hqk.le)).trans
            (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by exact_mod_cast hk.1))
              (inv_nonneg.mpr hqk.le))
          exact hle.trans_eq (by
            rw [mul_assoc, ← Real.rpow_natCast q k, ← Real.rpow_neg hq_pos.le,
              ← Real.rpow_add hq_pos, ← Real.rpow_natCast ρ k, ← Real.rpow_mul hq_pos.le]
            congr 2; ring)
      _ ≤ 2 * ∑ k ∈ Finset.range (n + 1), ρ ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
            fun _ _ _ ↦ by positivity
      _ ≤ 2 * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left
          (sum_range_pow_le_inv_sub hρ_pos.le hρ_lt (n + 1)) (by norm_num)
  rw [hsum_eq, hsplit]
  exact (abs_add_le _ _).trans (add_le_add herr (harmonic_sub_log_abs_le_one hn))

/-- **Convergent Prime-Polynomial Tail Bound**: for every finite field `F`, real `s > 1`, and
integers `a, b : ℕ`,
`∑_{a < k ≤ b} ∑_{deg P = k} |P|^{-s} ≤ (q^{-a(s - 1)} / (a + 1)) * (q^{s - 1} - 1)⁻¹`. -/
theorem sum_monicIrreducibles_gt_inv_polyNorm_rpow_le {s : ℝ} (hs : 1 < s) (a b : ℕ) :
    ∑ k ∈ Finset.Ioc a b, ∑ P ∈ monicIrreduciblesFinset F k, ((polyNorm P : ℝ) ^ s)⁻¹ ≤
      ((Nat.card F : ℝ) ^ (-(a : ℝ) * (s - 1)) / (a + 1)) *
        ((Nat.card F : ℝ) ^ (s - 1) - 1)⁻¹ := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set q : ℝ := (Nat.card F : ℝ)
  have hq_pos : (0 : ℝ) < q := by linarith
  set t : ℝ := s - 1
  have hqt : 1 < q ^ t := Real.one_lt_rpow hq1 (by linarith)
  set r : ℝ := q ^ (-t)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have h1r : 0 < 1 - r := by linarith [Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith : -t < 0)]
  have hioc_geom : ∑ k ∈ Finset.Ioc a b, r ^ k ≤ r ^ (a + 1) * (1 - r)⁻¹ := by
    by_cases hab : a ≤ b
    · have hid : (1 - r) * ∑ k ∈ Finset.Ioc a b, r ^ k = r ^ (a + 1) - r ^ (b + 1) := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hins : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
      exact (le_div_iff₀' h1r).mpr (by
        simpa [div_eq_mul_inv] using (show (1 - r) * ∑ k ∈ Finset.Ioc a b, r ^ k ≤ r ^ (a + 1) by
          linarith [pow_nonneg hr_pos.le (b + 1)]))
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hslice : ∀ k ∈ Finset.Ioc a b,
      ∑ P ∈ monicIrreduciblesFinset F k, ((polyNorm P : ℝ) ^ s)⁻¹ ≤ r ^ k / ((a : ℝ) + 1) := by
    intro k hk; rw [Finset.mem_Ioc] at hk; rw [sum_monicIrreduciblesFinset_inv_polyNorm_rpow]
    have hqks : 0 < q ^ ((k : ℝ) * s) := Real.rpow_pos_of_pos hq_pos _
    calc _ ≤ (q ^ k / k) * (q ^ ((k : ℝ) * s))⁻¹ := mul_le_mul_of_nonneg_right
          (monicIrreducibleCount_le_div (by omega)) (inv_nonneg.mpr hqks.le)
      _ = r ^ k / k := by
          rw [div_mul_eq_mul_div, ← Real.rpow_natCast q k, ← Real.rpow_neg hq_pos.le,
            ← Real.rpow_add hq_pos, ← Real.rpow_natCast r k, ← Real.rpow_mul hq_pos.le]
          congr 2; simp only [t]; ring
      _ ≤ r ^ k / ((a : ℝ) + 1) := div_le_div_of_nonneg_left (pow_nonneg hr_pos.le k)
          (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ k))
  have hr_ratio : r / (1 - r) = (q ^ t - 1)⁻¹ := by
    rw [show r = (q ^ t)⁻¹ from Real.rpow_neg hq_pos.le t]
    field_simp [(Real.rpow_pos_of_pos hq_pos t).ne', show q ^ t - 1 ≠ 0 by linarith]
  calc ∑ k ∈ Finset.Ioc a b, ∑ P ∈ monicIrreduciblesFinset F k, ((polyNorm P : ℝ) ^ s)⁻¹
    _ ≤ (∑ k ∈ Finset.Ioc a b, r ^ k) / ((a : ℝ) + 1) := by
        simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]; exact Finset.sum_le_sum hslice
    _ ≤ (r ^ (a + 1) * (1 - r)⁻¹) / ((a : ℝ) + 1) :=
        div_le_div_of_nonneg_right hioc_geom (by positivity)
    _ = (q ^ (-(a : ℝ) * t) / ((a : ℝ) + 1)) * (q ^ t - 1)⁻¹ := by
        rw [pow_succ, ← hr_ratio, ← Real.rpow_natCast r a, ← Real.rpow_mul hq_pos.le,
          show -t * (a : ℝ) = -(a : ℝ) * t by ring]; ring

end WeightedPrimeSums

/-! ### 6. Concrete Non-Vacuity Witnesses over `ZMod 3` -/

section Witnesses

/-- Over `ZMod 3`, `polyZeta (ZMod 3) 2 = 3 / 2`. -/
theorem polyZeta_two_zmod_three : polyZeta (ZMod 3) 2 = 3 / 2 := by
  rw [polyZeta_two, Nat.card_zmod]; norm_num

/-- Over `ZMod 3`, `monicIrreducibleCountLe (ZMod 3) 1 = 3`. -/
theorem monicIrreducibleCountLe_one_zmod_three : monicIrreducibleCountLe (ZMod 3) 1 = 3 := by
  rw [monicIrreducibleCountLe_one, Nat.card_zmod]

/-- Over `ZMod 3`, `polyVonMangoldt (X ^ 2) = 1`. -/
theorem polyVonMangoldt_X_sq_zmod_three : polyVonMangoldt (X ^ 2 : (ZMod 3)[X]) = 1 := by
  rw [polyVonMangoldt_prime_pow monic_X irreducible_X (by decide), natDegree_X]

end Witnesses

end Polynomial

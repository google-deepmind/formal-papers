module

public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.Harmonic.EulerConstant
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Polynomial Prime Counting, Cumulative Prime Sums, Mertens Estimate, and Squarefree Monics

This module develops prime-polynomial counting and analytic Mertens estimates over a finite
field $F$ ($q = |F|$), together with exact enumeration of squarefree monic polynomials:

1. **Monic irreducible polynomial counting (`Polynomial.monicIrredPolysOfNatDegree`,
   `Polynomial.piPoly`, `Polynomial.PiPoly`)**:
   * Defines `monicIrredPolysOfNatDegree F n`, `piPoly F n`, and `PiPoly F M`.
   * Bridges `piPoly F n` to `TauCeti.closedPointCount F (RatFunc F) n` (accounting for the
     unique degree-$1$ place at infinity `TauCeti.Place.infty F`).
   * Proves the exact Witt/Gauss divisor-sum identity
     $\sum_{k \mid m} k \, \pi_q(k) = q^m$ (`sum_divisors_mul_piPoly`) and the explicit
     Polynomial Prime Number Theorem $|\pi_q(n) - q^n / n| \le \frac{q}{q-1} \frac{q^{n/2}}{n}$
     (`abs_piPoly_sub_pow_div_le_sharp`, `abs_piPoly_sub_pow_div_le`).
2. **Cumulative prime sum (`Polynomial.zetaPolyAtTwo`, `Polynomial.PiPoly`)**:
   * Defines `zetaPolyAtTwo F = (1 - q⁻¹)⁻¹ = q / (q - 1)` and proves effective $O(1 / M)$ and
     $O(\log M / M)$ relative asymptotics for
     $\Pi_q(M) = \zeta_q(2) \frac{q^M}{M} (1 + O(\log M / M))$.
3. **Refined harmonic asymptotic and Mertens estimate**:
   * Proves $H_M = \log M + \gamma + \frac{1}{2M} + O(M^{-2})$ with explicit error $\le 1/(8M^2)$.
   * Proves the refined polynomial Mertens estimate
     $-\sum_{\deg P \le M} \log(1 - |P|^{-1}) = \log M + \gamma + \frac{1}{2M} + O(M^{-2})$
     with explicit error $\le 8 / M^2$ for all $M \ge 1$.
4. **Squarefree monic polynomials (`Polynomial.squarefreeMonicPolysOfNatDegree`)**:
   * Proves the unique square-times-squarefree factorization convolution identity
     $\sum_{k=0}^{\lfloor n/2 \rfloor} q^k |\mathcal{H}_{n-2k}| = q^n$ and the exact counts
     $|\mathcal{H}_0| = 1$, $|\mathcal{H}_1| = q$, and $|\mathcal{H}_n| = q^{n-1}(q - 1)$ for
     $n \ge 2$.

## References

* Allysa Lumley, *Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function
  Fields with Applications to Class Numbers*, arXiv:1804.09847 (2018) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Asymptotics
open scoped BigOperators Topology

namespace Polynomial

/-! ### 1. Monic Irreducible Polynomials, Closed-Point Bridge, Witt/Gauss Identity, and PNT -/

section PrimePolynomials

variable (F : Type*) [Field F] [Finite F]

/-- The finite set of monic irreducible polynomials of degree `n` over a finite field `F`. -/
noncomputable def monicIrredPolysOfNatDegree (n : ℕ) : Finset F[X] := by
  classical exact (monicPolysOfNatDegree F n).filter Irreducible

/-- The number `π_q(n)` of monic irreducible polynomials of degree `n` over `F`. -/
noncomputable def piPoly (n : ℕ) : ℕ :=
  (monicIrredPolysOfNatDegree F n).card

/-- The cumulative count `Π_q(M) = ∑_{1 ≤ n ≤ M} π_q(n)` of monic irreducible polynomials of
positive degree at most `M` over `F`. -/
noncomputable def PiPoly (M : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 M, piPoly F n

end PrimePolynomials

section PrimePolynomialAPI

variable {F : Type*} [Field F] [Finite F]

/-- Definitional unfolding of `monicIrredPolysOfNatDegree`. -/
theorem monicIrredPolysOfNatDegree_def (n : ℕ)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    monicIrredPolysOfNatDegree F n = (monicPolysOfNatDegree F n).filter Irreducible := by
  unfold monicIrredPolysOfNatDegree
  congr 1

/-- Membership in `monicIrredPolysOfNatDegree F n`. -/
@[simp, grind =]
theorem mem_monicIrredPolysOfNatDegree (n : ℕ) {f : F[X]} :
    f ∈ monicIrredPolysOfNatDegree F n ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = n := by
  classical
  rw [monicIrredPolysOfNatDegree_def, Finset.mem_filter, mem_monicPolysOfNatDegree]
  tauto

/-- Definitional unfolding of `piPoly`. -/
theorem piPoly_def (n : ℕ) : piPoly F n = (monicIrredPolysOfNatDegree F n).card := by
  unfold piPoly; rfl

/-- Definitional unfolding of `PiPoly`. -/
theorem PiPoly_def (M : ℕ) : PiPoly F M = ∑ n ∈ Finset.Icc 1 M, piPoly F n := by
  unfold PiPoly; rfl

/-- No constant polynomial is irreducible, so `monicIrredPolysOfNatDegree F 0 = ∅`. -/
@[simp, grind =]
theorem monicIrredPolysOfNatDegree_zero : monicIrredPolysOfNatDegree F 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨-, hirr, hdeg⟩ := (mem_monicIrredPolysOfNatDegree 0).mp hf
  have hpos := Irreducible.natDegree_pos hirr
  omega

/-- Over `F`, `π_q(0) = 0`. -/
@[simp, grind =]
theorem piPoly_zero : piPoly F 0 = 0 := by simp [piPoly_def]

/-- Over `F`, `π_q(1) = |F|`, corresponding to `{X - C a | a ∈ F}`. -/
@[simp, grind =]
theorem piPoly_one : piPoly F 1 = Nat.card F := by
  rw [piPoly_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let f : F → {g : F[X] // g ∈ monicIrredPolysOfNatDegree F 1} := fun a ↦
    ⟨X - C a, (mem_monicIrredPolysOfNatDegree 1).mpr
      ⟨monic_X_sub_C a, irreducible_X_sub_C a, natDegree_X_sub_C a⟩⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩)).symm
  · simpa [f] using congrArg (fun p : F[X] ↦ p.coeff 0) (congrArg Subtype.val hab)
  · obtain ⟨hmon, -, hdeg⟩ := (mem_monicIrredPolysOfNatDegree 1).mp g.property
    refine ⟨-g.val.coeff 0, Subtype.ext ?_⟩
    simpa [f, C_neg, sub_neg_eq_add] using (hmon.eq_X_add_C hdeg).symm

/-- `PiPoly F 0 = 0`. -/
@[simp, grind =]
theorem PiPoly_zero : PiPoly F 0 = 0 := by simp [PiPoly_def]

/-- `PiPoly F 1 = |F|`. -/
@[simp, grind =]
theorem PiPoly_one : PiPoly F 1 = Nat.card F := by simp [PiPoly_def]

/-- Step relation `PiPoly F (M + 1) = PiPoly F M + piPoly F (M + 1)`. -/
theorem PiPoly_succ (M : ℕ) : PiPoly F (M + 1) = PiPoly F M + piPoly F (M + 1) := by
  rw [PiPoly_def, PiPoly_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]

/-- Monic irreducible sets of distinct degrees are pairwise disjoint. -/
theorem pairwiseDisjoint_monicIrredPolysOfNatDegree :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (monicIrredPolysOfNatDegree F) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro f hf₁ hf₂
  exact hne (((mem_monicIrredPolysOfNatDegree d₁).mp hf₁).2.2.symm.trans
    ((mem_monicIrredPolysOfNatDegree d₂).mp hf₂).2.2)

/-- `PiPoly F M` equals the cardinality of the union of `monicIrredPolysOfNatDegree F n` over
`1 ≤ n ≤ M`. -/
theorem PiPoly_eq_card_biUnion [DecidableEq F] (M : ℕ) :
    PiPoly F M = ((Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F)).card := by
  rw [PiPoly_def, Finset.card_biUnion fun _ _ _ _ hxy ↦
    pairwiseDisjoint_monicIrredPolysOfNatDegree trivial trivial hxy]
  simp [piPoly_def]

/-! ### Closed-point bridge for `RatFunc F` -/

/-- Degree-$1$ bridge: `piPoly F 1 + 1 = TauCeti.closedPointCount F (RatFunc F) 1` (the extra
closed point is `TauCeti.Place.infty F`). -/
theorem piPoly_one_add_one_eq_closedPointCount :
    piPoly F 1 + 1 = TauCeti.closedPointCount F (RatFunc F) 1 := by
  let _ := Fintype.ofFinite F
  rw [piPoly_one, TauCeti.closedPointCount_def,
    ← Nat.card_congr (TauCeti.Place.ratFuncDegreeOneEquiv F),
    Nat.card_eq_fintype_card (α := Option F), Fintype.card_option, ← Nat.card_eq_fintype_card]

/-- Higher-degree bridge: for `2 ≤ n`, `piPoly F n = TauCeti.closedPointCount F (RatFunc F) n`. -/
theorem piPoly_eq_closedPointCount {n : ℕ} (hn : 2 ≤ n) :
    piPoly F n = TauCeti.closedPointCount F (RatFunc F) n := by
  rw [piPoly_def, TauCeti.closedPointCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let f : {q : F[X] // q ∈ monicIrredPolysOfNatDegree F n} →
      {P : TauCeti.Place F (RatFunc F) // P.degree = n} := fun q ↦
    ⟨TauCeti.Place.adicOfIrreducible ((mem_monicIrredPolysOfNatDegree n).mp q.property).2.1, by
      rw [TauCeti.Place.degree_adicOfIrreducible]
      exact ((mem_monicIrredPolysOfNatDegree n).mp q.property).2.2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun P ↦ ?_⟩)
  · have h₁ := (mem_monicIrredPolysOfNatDegree n).mp q₁.property
    have h₂ := (mem_monicIrredPolysOfNatDegree n).mp q₂.property
    have hassoc : Associated q₁.val q₂.val :=
      (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff h₁.2.1 h₂.2.1).mp
        (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_monic_of_associated h₁.1 h₂.1 hassoc)
  · rcases hopt : (TauCeti.Place.ratFuncEquivMonicIrreducible F).symm P.val with _ | q
    · exfalso
      have hinf : TauCeti.Place.infty F = P.val := by
        simpa using (congrArg (TauCeti.Place.ratFuncEquivMonicIrreducible F) hopt).symm
      have hdeg := P.property
      rw [← hinf, TauCeti.Place.degree_infty] at hdeg
      omega
    · have hP : TauCeti.Place.adicOfIrreducible q.property.2 = P.val := by
        simpa using (congrArg (TauCeti.Place.ratFuncEquivMonicIrreducible F) hopt).symm
      have hdeg : q.val.natDegree = n := by
        rw [← TauCeti.Place.degree_adicOfIrreducible q.property.2, hP, P.property]
      exact ⟨⟨q.val, (mem_monicIrredPolysOfNatDegree n).mpr ⟨q.property.1, q.property.2, hdeg⟩⟩,
        Subtype.ext hP⟩

/-- Unified closed-point formula on `RatFunc F` for all `n ≥ 1`. -/
theorem closedPointCount_ratFunc_eq_piPoly {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.closedPointCount F (RatFunc F) n = piPoly F n + if n = 1 then 1 else 0 := by
  rcases eq_or_ne n 1 with rfl | hne
  · rw [ite_eq_left rfl, ← piPoly_one_add_one_eq_closedPointCount (F := F)]
  · have hn2 : 2 ≤ n := by omega
    rw [ite_eq_right hne, add_zero, piPoly_eq_closedPointCount hn2]

/-! ### Witt/Gauss identity and Polynomial Prime Number Theorem -/

private lemma separable_X_pow_card_pow_sub_X {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Nat.card F ^ m) - X : F[X]).Separable := by
  let _ := Fintype.ofFinite F
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' F
  have hcast : ((Nat.card F ^ m : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero F p,
      zero_pow (Nat.mul_ne_zero k.pos.ne' (by omega))]
  have hderiv : derivative (X ^ (Nat.card F ^ m) - X : F[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

/-- **Witt/Gauss Prime Polynomial Identity**: for every finite field $F$ ($q = |F|$) and every
integer $m \ge 1$,
$$\sum_{k \mid m} k \, \pi_q(k) = q^m.$$ -/
theorem sum_divisors_mul_piPoly {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors, k * piPoly F k = Nat.card F ^ m := by
  classical
  have hqm : 1 < Nat.card F ^ m := Nat.one_lt_pow (by omega) Finite.one_lt_card
  let f : F[X] := X ^ (Nat.card F ^ m) - X
  have hf_monic : f.Monic := (monic_X_pow (Nat.card F ^ m)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqm)
  have hf_deg : f.natDegree = Nat.card F ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqm), natDegree_X_pow]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf_ne).mp
      (separable_X_pow_card_pow_sub_X (F := F) hm).squarefree
  let S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hmem_monic : ∀ g ∈ S, g.Monic := fun g hg ↦ by
    have hmem := Multiset.mem_toFinset.mp hg
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem)).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor g hmem)
  have hprod_eq : ∏ g ∈ S, g = f := by
    refine eq_of_monic_of_associated (monic_prod_of_monic S _ hmem_monic) hf_monic ?_
    change Associated (S.val.map fun g ↦ g).prod f
    rw [Multiset.map_id', show S.val = UniqueFactorizationMonoid.normalizedFactors f from
      hnodup.dedup]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hf_ne
  have hS_eq : S = m.divisors.biUnion (monicIrredPolysOfNatDegree F) := by
    ext g
    simp only [S, Multiset.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors,
      mem_monicIrredPolysOfNatDegree]
    constructor
    · intro hg
      have hgi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
      exact ⟨g.natDegree, ⟨hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd, by omega⟩,
        hmem_monic g (Multiset.mem_toFinset.mpr hg), hgi, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, hgm, hgi, rfl⟩
      rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf_ne]
      exact ⟨hgi, hgm.normalize_eq_self, hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hk⟩
  rw [← hf_deg, ← hprod_eq, natDegree_prod_of_monic S _ hmem_monic, hS_eq,
    Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
      pairwiseDisjoint_monicIrredPolysOfNatDegree trivial trivial hne)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ ((mem_monicIrredPolysOfNatDegree k).mp hg).2.2,
    Finset.sum_const, smul_eq_mul, mul_comm, piPoly_def]

/-- Upper bound `n * π_q(n) ≤ q^n` for all `n ≥ 1`. -/
theorem nat_mul_piPoly_le {n : ℕ} (hn : 1 ≤ n) : n * piPoly F n ≤ Nat.card F ^ n := by
  rw [← sum_divisors_mul_piPoly (F := F) hn]
  exact Finset.single_le_sum (f := fun k ↦ k * piPoly F k) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)

/-- Real upper bound `π_q(n) ≤ q^n / n` for all `n ≥ 1`. -/
theorem piPoly_le_pow_div {n : ℕ} (hn : 1 ≤ n) :
    (piPoly F n : ℝ) ≤ (Nat.card F : ℝ) ^ n / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hn_pos, mul_comm]
  exact_mod_cast nat_mul_piPoly_le (F := F) hn

private lemma sum_Icc_pow_mul_sub_one_le {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, q ^ d) * (q - 1) ≤ q * q ^ m := by
  induction m with
  | zero => simp; linarith
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_mul, pow_succ]
    linarith

end PrimePolynomialAPI

section ZetaPolyAtTwo

/-- **The value `ζ_q(2) = (1 - q⁻¹)⁻¹ = q / (q - 1)`** of the polynomial zeta function at $2$. -/
noncomputable def zetaPolyAtTwo (F : Type*) : ℝ :=
  (1 - (Nat.card F : ℝ)⁻¹)⁻¹

/-- Definitional unfolding of `zetaPolyAtTwo`. -/
lemma zetaPolyAtTwo_def (F : Type*) :
    zetaPolyAtTwo F = (1 - (Nat.card F : ℝ)⁻¹)⁻¹ := by
  unfold zetaPolyAtTwo; rfl

/-- Closed rational form `zetaPolyAtTwo F = |F| / (|F| - 1)` for a finite field `F`. -/
theorem zetaPolyAtTwo_eq_div (F : Type*) [Field F] [Finite F] :
    zetaPolyAtTwo F = (Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq0 : (Nat.card F : ℝ) ≠ 0 := by linarith
  have hq1 : (Nat.card F : ℝ) - 1 ≠ 0 := by linarith
  rw [zetaPolyAtTwo_def]
  field_simp [hq0, hq1]

/-- Over a finite field `F`, `1 < zetaPolyAtTwo F`. -/
theorem one_lt_zetaPolyAtTwo (F : Type*) [Field F] [Finite F] : 1 < zetaPolyAtTwo F := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  rw [zetaPolyAtTwo_eq_div, one_lt_div (by linarith)]
  linarith

/-- Over a finite field `F`, `zetaPolyAtTwo F ≤ 2`. -/
theorem zetaPolyAtTwo_le_two (F : Type*) [Field F] [Finite F] : zetaPolyAtTwo F ≤ 2 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := F) : 2 ≤ Nat.card F)
  rw [zetaPolyAtTwo_eq_div, div_le_iff₀ (by linarith)]
  linarith

end ZetaPolyAtTwo

section PrimePolynomialPNT

variable {F : Type*} [Field F] [Finite F]

/-- **Explicit Polynomial Prime Number Theorem (natural-exponent form)**: for `n ≥ 1`,
`|(π_q(n) : ℝ) - q^n / n| ≤ ζ_q(2) * q^(n / 2) / n`. -/
theorem abs_piPoly_sub_pow_div_le_nat {n : ℕ} (hn : 1 ≤ n) :
    |(piPoly F n : ℝ) - (Nat.card F : ℝ) ^ n / (n : ℝ)| ≤
      zetaPolyAtTwo F * ((Nat.card F : ℝ) ^ (n / 2) / (n : ℝ)) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hq1_pos : (0 : ℝ) < (Nat.card F : ℝ) - 1 := sub_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit : n * piPoly F n + ∑ d ∈ n.properDivisors, d * piPoly F d = Nat.card F ^ n := by
    rw [← sum_divisors_mul_piPoly (F := F) hn,
      ← Nat.insert_self_properDivisors (by omega : n ≠ 0),
      Finset.sum_insert Nat.self_notMem_properDivisors]
  have hproper_le : ∑ d ∈ n.properDivisors, d * piPoly F d ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Nat.card F ^ d := by
    calc ∑ d ∈ n.properDivisors, d * piPoly F d
        ≤ ∑ d ∈ n.properDivisors, Nat.card F ^ d := Finset.sum_le_sum fun d hd ↦
          nat_mul_piPoly_le (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega))
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), Nat.card F ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
            obtain ⟨⟨k, hk⟩, hlt⟩ := Nat.mem_properDivisors.mp hd
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
            have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
            have h2d : 2 * d ≤ n := by nlinarith
            exact Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩) (fun _ _ _ ↦ Nat.zero_le _)
  have hgeom : ∑ d ∈ Finset.Icc 1 (n / 2), (Nat.card F : ℝ) ^ d ≤
      zetaPolyAtTwo F * (Nat.card F : ℝ) ^ (n / 2) := by
    rw [zetaPolyAtTwo_eq_div, div_mul_eq_mul_div, le_div_iff₀ hq1_pos]
    exact sum_Icc_pow_mul_sub_one_le hq (n / 2)
  have hsplit_r : (n : ℝ) * (piPoly F n : ℝ) +
      (∑ d ∈ n.properDivisors, ((d * piPoly F d : ℕ) : ℝ)) = (Nat.card F : ℝ) ^ n := by
    exact_mod_cast hsplit
  have hprop_r : (∑ d ∈ n.properDivisors, ((d * piPoly F d : ℕ) : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), (Nat.card F : ℝ) ^ d := by exact_mod_cast hproper_le
  have hler : (n : ℝ) * (piPoly F n : ℝ) ≤ (Nat.card F : ℝ) ^ n := by
    exact_mod_cast nat_mul_piPoly_le (F := F) hn
  have habs_eq : |(piPoly F n : ℝ) - (Nat.card F : ℝ) ^ n / (n : ℝ)| =
      ((Nat.card F : ℝ) ^ n - (n : ℝ) * (piPoly F n : ℝ)) / (n : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ hn_pos]; linarith)]
    field_simp [hn_pos.ne']
  rw [habs_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- **Explicit Polynomial Prime Number Theorem (sharp `ζ_q(2)` form)**: for all `n ≥ 1`,
`|(π_q(n) : ℝ) - q^n / n| ≤ ζ_q(2) * (q^(n/2 : ℝ) / n)`. -/
theorem abs_piPoly_sub_pow_div_le_sharp {n : ℕ} (hn : 1 ≤ n) :
    |(piPoly F n : ℝ) - (Nat.card F : ℝ) ^ n / (n : ℝ)| ≤
      zetaPolyAtTwo F * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ)) := by
  have hq : (1 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast Finite.card_pos (α := F)
  have hnat := abs_piPoly_sub_pow_div_le_nat (F := F) hn
  have hle : (Nat.card F : ℝ) ^ (n / 2) ≤ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have h2 : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  exact hnat.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n))
    (zero_le_one.trans (one_lt_zetaPolyAtTwo F).le))

/-- **Explicit Polynomial Prime Number Theorem (`C = 2` form)**: for all `n ≥ 1`,
`|(π_q(n) : ℝ) - q^n / n| ≤ 2 * q^(n/2 : ℝ) / n`. -/
theorem abs_piPoly_sub_pow_div_le {n : ℕ} (hn : 1 ≤ n) :
    |(piPoly F n : ℝ) - (Nat.card F : ℝ) ^ n / (n : ℝ)| ≤
      2 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ) := by
  rw [mul_div_assoc]
  exact (abs_piPoly_sub_pow_div_le_sharp (F := F) hn).trans
    (mul_le_mul_of_nonneg_right (zetaPolyAtTwo_le_two F) (by positivity))

/-- Asymptotic Polynomial Prime Number Theorem:
`π_q(n) - q^n / n = O(q^(n/2) / n)` as `n → ∞`. -/
theorem isBigO_piPoly_sub_pow_div :
    (fun n : ℕ ↦ (piPoly F n : ℝ) - (Nat.card F : ℝ) ^ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / (n : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  exact abs_piPoly_sub_pow_div_le hn

end PrimePolynomialPNT

/-! ### 2. Cumulative Prime Sum `PiPoly` (`\eqref{NumberPrimes}`) -/

section CumulativePrimeSum

variable {F : Type*} [Field F] [Finite F]

private lemma nat_sq_le_seven_mul_two_pow_half (M : ℕ) :
    (M : ℝ) ^ 2 ≤ 7 * (2 : ℝ) ^ (M / 2) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases lt_or_ge M 8 with hlt | hge
    · interval_cases M <;> norm_num
    · have ih2 := ih (M - 2) (by omega)
      have hdiv : M / 2 = (M - 2) / 2 + 1 := by omega
      have hM_eq : (M : ℝ) = ((M - 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : M = (M - 2) + 2)
      have hM_ge8 : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hge
      have hstep : (M : ℝ) ^ 2 ≤ 2 * ((M - 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      rw [hdiv, pow_succ (2 : ℝ)]
      nlinarith

private lemma sum_range_nat_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hexact : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j =
      2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [hexact m]
    have hnn : 0 ≤ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by positivity
    linarith

private lemma sqrt_mul_pow_sum_le {q : ℝ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (q ^ ((n : ℝ) / 2) / (n : ℝ)) ≤
      (2 * (q / (q - 1))) * q ^ ((M : ℝ) / 2) := by
  have hr1 : 1 < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hr0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hr_eq : ∀ n : ℕ, q ^ ((n : ℝ) / 2) = (Real.sqrt q) ^ n := fun n ↦ by
    rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul (by linarith),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have h1 : ∑ n ∈ Finset.Icc 1 M, (q ^ ((n : ℝ) / 2) / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 M, (Real.sqrt q) ^ n := Finset.sum_le_sum fun n hn ↦ by
    rw [hr_eq]
    exact div_le_self (pow_nonneg hr0 n) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have h2 : ∑ n ∈ Finset.Icc 1 M, (Real.sqrt q) ^ n ≤
      (Real.sqrt q / (Real.sqrt q - 1)) * (Real.sqrt q) ^ M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hr1)]
    exact sum_Icc_pow_mul_sub_one_le hr1 M
  have hr_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt (by linarith)
  have hr_le : Real.sqrt q ≤ q := by
    have : (Real.sqrt q) ^ 2 ≤ q ^ 2 := by rw [hr_sq]; nlinarith
    nlinarith [hr0]
  have hr_sub : Real.sqrt q / (Real.sqrt q - 1) = (q + Real.sqrt q) / (q - 1) := by
    have hr1_ne : Real.sqrt q - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hq1_ne : q - 1 ≠ 0 := by linarith
    field_simp [hr1_ne, hq1_ne]
    nlinarith [hr_sq]
  have hr_bound : Real.sqrt q / (Real.sqrt q - 1) ≤ 2 * (q / (q - 1)) := by
    rw [hr_sub, show 2 * (q / (q - 1)) = (2 * q) / (q - 1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine h1.trans (h2.trans ?_)
  rw [hr_eq M]
  exact mul_le_mul_of_nonneg_right hr_bound (pow_nonneg hr0 M)

private lemma sum_Icc_pow_div_sub_main_le {q : ℝ} (hq : 2 ≤ q) {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.Icc 1 M, q ^ n / (n : ℝ)) - (q / (q - 1)) * (q ^ M / (M : ℝ))| ≤
      (q / (q - 1)) * q ^ (M / 2) +
        (4 * (q ^ M / (M : ℝ) ^ 2) + (q / (q - 1)) * q ^ (M / 2) / (M : ℝ)) := by
  set K : ℕ := M / 2
  have hq0 : q ≠ 0 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hK_lt : K < M := by omega
  have hsplit : ∑ n ∈ Finset.Icc 1 M, q ^ n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 K, q ^ n / (n : ℝ)) +
        ∑ n ∈ Finset.Icc (K + 1) M, q ^ n / (n : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hlow_tail : 0 ≤ ∑ n ∈ Finset.Icc 1 K, q ^ n / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hlow_tail_le : ∑ n ∈ Finset.Icc 1 K, q ^ n / (n : ℝ) ≤ (q / (q - 1)) * q ^ K := by
    calc ∑ n ∈ Finset.Icc 1 K, q ^ n / (n : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 K, q ^ n := Finset.sum_le_sum fun n hn ↦
          div_le_self (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      _ ≤ (q / (q - 1)) * q ^ K := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hq1_pos]
          exact sum_Icc_pow_mul_sub_one_le (by linarith : 1 < q) K
  have hreindex : ∑ n ∈ Finset.Icc (K + 1) M, q ^ n / (n : ℝ) =
      (q ^ M / (M : ℝ)) *
        ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ ↦ M - n)
      (fun n hn ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hn; omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun j hj ↦ ⟨M - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega,
        by omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
      fun n hn ↦ ?_
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hpow : q ^ M * (q⁻¹) ^ (M - n) = q ^ n := by
      rw [inv_pow, ← pow_sub₀ _ hq0 (by omega : M - n ≤ M), Nat.sub_sub_self hn.2]
    rw [show M - (M - n) = n by omega]
    calc q ^ n / (n : ℝ) = (q ^ M * (q⁻¹) ^ (M - n)) / (n : ℝ) := by rw [hpow]
      _ = q ^ M / (M : ℝ) * ((q⁻¹) ^ (M - n) * ((M : ℝ) / (n : ℝ))) := by
          field_simp [hn_pos, hM_pos.ne']
  have hgeom_eq : ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j =
      (q / (q - 1)) * (1 - (q⁻¹) ^ (M - K)) := by
    rw [geom_sum_eq (inv_lt_one_of_one_lt₀ (by linarith)).ne]
    have h1q : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp [hq0, hq1_pos.ne', h1q]; ring
  have hpieceA : (q ^ M / (M : ℝ)) * ((q / (q - 1)) * (q⁻¹) ^ (M - K)) =
      (q / (q - 1)) * q ^ K / (M : ℝ) := by
    have hpow : q ^ M * (q⁻¹) ^ (M - K) = q ^ K := by
      rw [inv_pow, ← pow_sub₀ _ hq0 (by omega : M - K ≤ M), Nat.sub_sub_self hK_lt.le]
    calc (q ^ M / (M : ℝ)) * ((q / (q - 1)) * (q⁻¹) ^ (M - K))
        = (q / (q - 1)) * (q ^ M * (q⁻¹) ^ (M - K)) / (M : ℝ) := by ring
      _ = (q / (q - 1)) * q ^ K / (M : ℝ) := by rw [hpow]
  have hpieceB_nn : 0 ≤ ∑ j ∈ Finset.range (M - K),
      (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (by positivity) <| by
      have hj_lt := Finset.mem_range.mp hj
      have hMj_pos : (0 : ℝ) < ((M - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - j)
      rw [sub_nonneg, le_div_iff₀ hMj_pos, one_mul]
      exact_mod_cast (by omega : M - j ≤ M)
  have hpieceB_le : ∑ j ∈ Finset.range (M - K),
      (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1) ≤ 4 / (M : ℝ) := by
    calc ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1)
        ≤ ∑ j ∈ Finset.range (M - K), (2 / (M : ℝ)) * ((j : ℝ) * (1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_lt := Finset.mem_range.mp hj
            have hMj_pos : (0 : ℝ) < ((M - j : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < M - j)
            have hdiff : (M : ℝ) / ((M - j : ℕ) : ℝ) - 1 = (j : ℝ) / ((M - j : ℕ) : ℝ) := by
              have hcast : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := by
                exact_mod_cast Nat.cast_sub (by omega : j ≤ M)
              rw [div_sub_one hMj_pos.ne', hcast]; ring
            have hfrac : (j : ℝ) / ((M - j : ℕ) : ℝ) ≤ (2 / (M : ℝ)) * (j : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hMj_pos hM_pos]
              have hMj_r : (M : ℝ) ≤ 2 * ((M - j : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M ≤ 2 * (M - j))
              nlinarith [Nat.cast_nonneg (α := ℝ) j]
            have hpow_le : (q⁻¹) ^ j ≤ (1 / 2 : ℝ) ^ j :=
              pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hq) j
            calc (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1)
                = (q⁻¹) ^ j * ((j : ℝ) / ((M - j : ℕ) : ℝ)) := by rw [hdiff]
              _ ≤ (1 / 2 : ℝ) ^ j * ((2 / (M : ℝ)) * (j : ℝ)) :=
                  mul_le_mul hpow_le hfrac (by positivity) (by positivity)
              _ = (2 / (M : ℝ)) * ((j : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
      _ = (2 / (M : ℝ)) * ∑ j ∈ Finset.range (M - K), (j : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / (M : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_nat_mul_half_pow_le (M - K)) (by positivity)
      _ = 4 / (M : ℝ) := by ring
  have hhi_diff :
      ∑ n ∈ Finset.Icc (K + 1) M, q ^ n / (n : ℝ) - (q / (q - 1)) * (q ^ M / (M : ℝ)) =
        (q ^ M / (M : ℝ)) *
            (∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1)) -
          (q / (q - 1)) * q ^ K / (M : ℝ) := by
    rw [hreindex, ← hpieceA]
    have hsplitB :
        ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ)) =
          (∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1)) +
            ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplitB, hgeom_eq]
    ring
  have hhi_abs :
      |∑ n ∈ Finset.Icc (K + 1) M, q ^ n / (n : ℝ) - (q / (q - 1)) * (q ^ M / (M : ℝ))| ≤
        4 * (q ^ M / (M : ℝ) ^ 2) + (q / (q - 1)) * q ^ K / (M : ℝ) := by
    rw [hhi_diff]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg (by positivity) hpieceB_nn)]
      calc (q ^ M / (M : ℝ)) *
              ∑ j ∈ Finset.range (M - K), (q⁻¹) ^ j * ((M : ℝ) / ((M - j : ℕ) : ℝ) - 1)
          ≤ (q ^ M / (M : ℝ)) * (4 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hpieceB_le (by positivity)
        _ = 4 * (q ^ M / (M : ℝ) ^ 2) := by ring
    · rw [abs_of_nonneg (by positivity)]
  rw [hsplit, add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ hhi_abs)
  rw [abs_of_nonneg hlow_tail]
  exact hlow_tail_le

/-- **Effective cumulative prime sum bound (`1 / M` relative form)**: for every finite field $F$
and every integer $M \ge 2$,
$$\left|\Pi_q(M) - \zeta_q(2)\frac{q^M}{M}\right| \le 43\,\zeta_q(2)\frac{q^M}{M^2}.$$ -/
theorem abs_PiPoly_sub_zetaPolyAtTwo_mul_pow_div_le {M : ℕ} (hM : 2 ≤ M) :
    |(PiPoly F M : ℝ) - zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)| ≤
      43 * (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ) ^ 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (show 2 ≤ Nat.card F from Finite.one_lt_card)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hζ1 : 1 < zetaPolyAtTwo F := one_lt_zetaPolyAtTwo F
  have hζ2 : zetaPolyAtTwo F ≤ 2 := zetaPolyAtTwo_le_two F
  have hpi_err :
      |(PiPoly F M : ℝ) - ∑ n ∈ Finset.Icc 1 M, q ^ n / (n : ℝ)| ≤
        4 * zetaPolyAtTwo F * q ^ ((M : ℝ) / 2) := by
    rw [PiPoly_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 M, |(piPoly F n : ℝ) - q ^ n / (n : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 M, zetaPolyAtTwo F * (q ^ ((n : ℝ) / 2) / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn ↦
            abs_piPoly_sub_pow_div_le_sharp (Finset.mem_Icc.mp hn).1
      _ = zetaPolyAtTwo F * ∑ n ∈ Finset.Icc 1 M, (q ^ ((n : ℝ) / 2) / (n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ zetaPolyAtTwo F * ((2 * (q / (q - 1))) * q ^ ((M : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (sqrt_mul_pow_sum_le hq2 M) (by linarith)
      _ ≤ 4 * zetaPolyAtTwo F * q ^ ((M : ℝ) / 2) := by
          rw [← zetaPolyAtTwo_eq_div F]
          nlinarith [show 0 ≤ zetaPolyAtTwo F * q ^ ((M : ℝ) / 2) by positivity]
  have hmain_err := sum_Icc_pow_div_sub_main_le hq2 hM
  rw [← zetaPolyAtTwo_eq_div F] at hmain_err
  have hM_sq_half : (M : ℝ) ^ 2 ≤ 7 * q ^ (M / 2) :=
    (nat_sq_le_seven_mul_two_pow_half M).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq2 (M / 2)) (by norm_num))
  have hnat_le_rpow : q ^ (M / 2) ≤ q ^ ((M : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    have h2 : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M 2
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hrpow_half : q ^ ((M : ℝ) / 2) ≤ 7 * q ^ M / (M : ℝ) ^ 2 := by
    have hM_sq_rpow : (M : ℝ) ^ 2 ≤ 7 * q ^ ((M : ℝ) / 2) :=
      hM_sq_half.trans (mul_le_mul_of_nonneg_left hnat_le_rpow (by norm_num))
    have hmul : q ^ ((M : ℝ) / 2) * q ^ ((M : ℝ) / 2) = q ^ M := by
      rw [← Real.rpow_add (by linarith), add_halves, Real.rpow_natCast]
    rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
    calc q ^ ((M : ℝ) / 2) * (M : ℝ) ^ 2
        ≤ q ^ ((M : ℝ) / 2) * (7 * q ^ ((M : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hM_sq_rpow (by positivity)
      _ = 7 * q ^ M := by rw [← hmul]; ring
  have hnat_half : q ^ (M / 2) ≤ 7 * q ^ M / (M : ℝ) ^ 2 := hnat_le_rpow.trans hrpow_half
  have htri : |(PiPoly F M : ℝ) - zetaPolyAtTwo F * q ^ M / (M : ℝ)| ≤
      4 * zetaPolyAtTwo F * q ^ ((M : ℝ) / 2) +
        (zetaPolyAtTwo F * q ^ (M / 2) +
          (4 * (q ^ M / (M : ℝ) ^ 2) + zetaPolyAtTwo F * q ^ (M / 2) / (M : ℝ))) := by
    have hsub : (PiPoly F M : ℝ) - zetaPolyAtTwo F * q ^ M / (M : ℝ) =
        ((PiPoly F M : ℝ) - ∑ n ∈ Finset.Icc 1 M, q ^ n / (n : ℝ)) +
          ((∑ n ∈ Finset.Icc 1 M, q ^ n / (n : ℝ)) - zetaPolyAtTwo F * (q ^ M / (M : ℝ))) := by
      ring
    rw [hsub]
    exact (abs_add_le _ _).trans (add_le_add hpi_err hmain_err)
  have h1 : 4 * zetaPolyAtTwo F * q ^ ((M : ℝ) / 2) ≤
      28 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by
    calc 4 * zetaPolyAtTwo F * q ^ ((M : ℝ) / 2)
        ≤ 4 * zetaPolyAtTwo F * (7 * q ^ M / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hrpow_half (by linarith)
      _ = 28 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by ring
  have h2 : zetaPolyAtTwo F * q ^ (M / 2) ≤ 7 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by
    calc zetaPolyAtTwo F * q ^ (M / 2)
        ≤ zetaPolyAtTwo F * (7 * q ^ M / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnat_half (by linarith)
      _ = 7 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by ring
  have h3 : zetaPolyAtTwo F * q ^ (M / 2) / (M : ℝ) ≤
      (7 / 2) * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by
    calc zetaPolyAtTwo F * q ^ (M / 2) / (M : ℝ)
        ≤ (7 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2)) / 2 :=
          div_le_div₀ (by positivity) h2 (by norm_num) hM2
      _ = (7 / 2) * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by ring
  have h4 : 4 * (q ^ M / (M : ℝ) ^ 2) ≤ 4 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by
    have hnn : 0 ≤ q ^ M / (M : ℝ) ^ 2 := by positivity
    calc 4 * (q ^ M / (M : ℝ) ^ 2) = 4 * (1 * (q ^ M / (M : ℝ) ^ 2)) := by ring
      _ ≤ 4 * (zetaPolyAtTwo F * (q ^ M / (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hζ1.le hnn) (by norm_num)
      _ = 4 * (zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2) := by ring
  have hX : 0 ≤ zetaPolyAtTwo F * q ^ M / (M : ℝ) ^ 2 := by positivity
  linarith

/-- **Effective relative `1 / M` bound for `PiPoly F M`**: for all `M ≥ 2`,
`|(PiPoly F M : ℝ) / (ζ_q(2) * q^M / M) - 1| ≤ 43 / M`. -/
theorem abs_PiPoly_div_main_sub_one_le {M : ℕ} (hM : 2 ≤ M) :
    |(PiPoly F M : ℝ) / (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1| ≤
      43 / (M : ℝ) := by
  set main : ℝ := zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Finite.card_pos
  have hζ_pos : 0 < zetaPolyAtTwo F := zero_lt_one.trans (one_lt_zetaPolyAtTwo F)
  have hmain_pos : 0 < main := by dsimp [main]; positivity
  rw [show (PiPoly F M : ℝ) / main - 1 = ((PiPoly F M : ℝ) - main) / main by
    field_simp [hmain_pos.ne'], abs_div, abs_of_pos hmain_pos, div_le_iff₀ hmain_pos]
  calc |(PiPoly F M : ℝ) - main|
      ≤ 43 * (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ) ^ 2) :=
        abs_PiPoly_sub_zetaPolyAtTwo_mul_pow_div_le hM
    _ = 43 / (M : ℝ) * main := by dsimp [main]; ring

/-- **Effective relative `log M / M` bound for `PiPoly F M`**: for all `M ≥ 2`,
`|(PiPoly F M : ℝ) / (ζ_q(2) * q^M / M) - 1| ≤ 86 * (log M / M)`. -/
theorem abs_PiPoly_div_main_sub_one_le_log {M : ℕ} (hM : 2 ≤ M) :
    |(PiPoly F M : ℝ) / (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1| ≤
      86 * (Real.log (M : ℝ) / (M : ℝ)) := by
  have h1 := abs_PiPoly_div_main_sub_one_le (F := F) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog2 : 1 ≤ 2 * Real.log (M : ℝ) := by
    have hle := Real.log_le_log (by norm_num) (by exact_mod_cast hM : (2 : ℝ) ≤ (M : ℝ))
    linarith [Real.log_two_gt_d9]
  calc |(PiPoly F M : ℝ) / (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1|
      ≤ 43 / (M : ℝ) := h1
    _ ≤ 43 * (2 * Real.log (M : ℝ)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hM_pos.le
    _ = 86 * (Real.log (M : ℝ) / (M : ℝ)) := by ring

/-- Additive asymptotic for `PiPoly F M`:
`PiPoly F M - ζ_q(2) * q^M / M = O(q^M / M^2)` as `M → ∞`. -/
theorem isBigO_PiPoly_sub_main :
    (fun M : ℕ ↦ (PiPoly F M : ℝ) - zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) =O[atTop]
      (fun M : ℕ ↦ (Nat.card F : ℝ) ^ M / (M : ℝ) ^ 2) := by
  refine IsBigO.of_bound (43 * zetaPolyAtTwo F) ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hζ_nn : 0 ≤ zetaPolyAtTwo F := zero_le_one.trans (one_lt_zetaPolyAtTwo F).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |(PiPoly F M : ℝ) - zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)|
      ≤ 43 * (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ) ^ 2) :=
        abs_PiPoly_sub_zetaPolyAtTwo_mul_pow_div_le hM
    _ = 43 * zetaPolyAtTwo F * ((Nat.card F : ℝ) ^ M / (M : ℝ) ^ 2) := by ring

/-- Multiplicative `O(1 / M)` error bound for `PiPoly F M`. -/
theorem isBigO_PiPoly_div_main_sub_one_inv :
    (fun M : ℕ ↦ (PiPoly F M : ℝ) /
        (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1) =O[atTop]
      (fun M : ℕ ↦ (M : ℝ)⁻¹) := by
  refine IsBigO.of_bound 43 ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact abs_PiPoly_div_main_sub_one_le hM

/-- Multiplicative `O(log M / M)` error bound for `PiPoly F M`. -/
theorem isBigO_PiPoly_div_main_sub_one :
    (fun M : ℕ ↦ (PiPoly F M : ℝ) /
        (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1) =O[atTop]
      (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) := by
  refine IsBigO.of_bound 86 ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hlog_nn : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hlog_nn (Nat.cast_nonneg M))]
  exact abs_PiPoly_div_main_sub_one_le_log hM

end CumulativePrimeSum

/-- **`PiPoly F M = ζ_q(2) * (q^M / M) * (1 + O(log M / M))`** (`\eqref{NumberPrimes}`). -/
theorem PiPoly_asymptotic (F : Type*) [Field F] [Finite F] :
    ∃ r : ℕ → ℝ, r =O[atTop] (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) ∧
      ∀ {M : ℕ}, 1 ≤ M →
        (PiPoly F M : ℝ) = zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ) * (1 + r M) := by
  refine ⟨fun M ↦ (PiPoly F M : ℝ) /
      (zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ)) - 1,
    isBigO_PiPoly_div_main_sub_one, fun {M} hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Finite.card_pos
  have hζ_pos : 0 < zetaPolyAtTwo F := zero_lt_one.trans (one_lt_zetaPolyAtTwo F)
  have hmain_ne : zetaPolyAtTwo F * (Nat.card F : ℝ) ^ M / (M : ℝ) ≠ 0 := by positivity
  field_simp [hmain_ne]; ring

/-! ### 3. Refined Harmonic Expansion and Mertens Estimate -/

section RefinedHarmonic

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 := (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add 1)
    have h2 := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp [h1t]; ring
  have hmono : MonotoneOn g (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦
        div_nonneg (sq_nonneg t) (by linarith [(interior_subset ht).1])
  have h0x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [g] at h0x
  norm_num at h0x; linarith

/-- Sharp Euler--Maclaurin sandwich for shifted harmonic numbers: for every integer `M ≥ 1`,
`γ ≤ H_M - log (M + 1 / 2) ≤ γ + 1 / (12 * M^2)`. -/
theorem harmonic_sub_log_add_half_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.eulerMascheroniConstant ≤ (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) ∧
      (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) ≤
        Real.eulerMascheroniConstant + 1 / (12 * (M : ℝ) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by linarith
  have hlog_half : Real.log ((M : ℝ) + 1 / 2) = Real.log (2 * (M : ℝ) + 1) - Real.log 2 := by
    rw [show (M : ℝ) + 1 / 2 = (2 * (M : ℝ) + 1) / 2 by ring,
      Real.log_div h2M1_pos.ne' (by norm_num)]
  have htail (B : ℕ) (hB : M + 1 ≤ B) :
      (harmonic B : ℝ) - Real.log (B : ℝ) - Real.log (1 + 1 / (2 * (B : ℝ))) <
          (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) ∧
        (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) <
          (harmonic B : ℝ) - Real.log (B : ℝ) - Real.log (1 + 1 / (2 * (B : ℝ))) +
            1 / (12 * (M : ℝ) ^ 2) := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have h2B1_pos : (0 : ℝ) < 2 * (B : ℝ) + 1 := by linarith
    have hup := Real.sum_Icc_one_div_lt_log_two_mul_add_one_div (by omega : 1 ≤ M + 1) hB
    have hlo := Real.log_two_mul_add_one_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div
      (by omega : 2 ≤ M + 1) hB
    have hsum_diff :
        ∑ n ∈ Finset.Icc (M + 1) B, (1 : ℝ) / (n : ℝ) = (harmonic B : ℝ) - (harmonic M : ℝ) := by
      have hunion : Finset.Icc 1 B = Finset.Icc 1 M ∪ Finset.Icc (M + 1) B := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) B) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hB_eq : ∑ n ∈ Finset.Icc 1 B, (1 : ℝ) / (n : ℝ) = (harmonic B : ℝ) := by
        simp [one_div]
      have hM_eq : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) = (harmonic M : ℝ) := by
        simp [one_div]
      rw [← hB_eq, ← hM_eq, hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have hlog_eq : Real.log ((2 * (B : ℝ) + 1) / (2 * ((M + 1 : ℕ) : ℝ) - 1)) =
        Real.log (B : ℝ) + Real.log (1 + 1 / (2 * (B : ℝ))) - Real.log ((M : ℝ) + 1 / 2) := by
      have hden : 2 * ((M + 1 : ℕ) : ℝ) - 1 = 2 * (M : ℝ) + 1 := by push_cast; ring
      have hnum : 2 * (B : ℝ) + 1 = 2 * (B : ℝ) * (1 + 1 / (2 * (B : ℝ))) := by
        field_simp [hB_pos.ne']
      rw [hden, Real.log_div h2B1_pos.ne' h2M1_pos.ne', hnum,
        Real.log_mul (by linarith) (by positivity),
        Real.log_mul (by norm_num) hB_pos.ne', hlog_half]; ring
    have hMcast : (((M + 1 : ℕ) : ℝ) - 1) ^ 2 = (M : ℝ) ^ 2 := by push_cast; ring
    rw [hsum_diff, hlog_eq] at hup hlo
    rw [hMcast] at hlo
    exact ⟨by linarith, by linarith⟩
  have htend_harm : Tendsto (fun B : ℕ ↦ (harmonic B : ℝ) - Real.log (B : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have htend_corr : Tendsto (fun B : ℕ ↦ Real.log (1 + 1 / (2 * (B : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun B : ℕ ↦ (1 : ℝ) + 1 / (2 * (B : ℝ))) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h2B : Tendsto (fun B : ℕ ↦ 2 * (B : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      exact (tendsto_inv_atTop_zero.comp h2B).congr fun B ↦ by simp [one_div]
    rw [add_zero] at hlim
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  have htend_lim := htend_harm.sub htend_corr
  rw [sub_zero] at htend_lim
  refine ⟨le_of_tendsto htend_lim ?_,
    ge_of_tendsto (htend_lim.add_const (1 / (12 * (M : ℝ) ^ 2))) ?_⟩
  · filter_upwards [eventually_ge_atTop (M + 1)] with B hB; exact (htail B hB).1.le
  · filter_upwards [eventually_ge_atTop (M + 1)] with B hB; exact (htail B hB).2.le

/-- **Explicit refined harmonic expansion**: for every `M ≥ 1`,
`|(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant - 1 / (2 * M)| ≤ 1 / (8 * M^2)`. -/
theorem abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le {M : ℕ} (hM : 1 ≤ M) :
    |(harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant - 1 / (2 * (M : ℝ))| ≤
      1 / (8 * (M : ℝ) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨hlo, hhi⟩ := harmonic_sub_log_add_half_bounds hM
  have hlog_split :
      Real.log ((M : ℝ) + 1 / 2) - Real.log (M : ℝ) = Real.log (1 + 1 / (2 * (M : ℝ))) := by
    rw [← Real.log_div (by linarith) hM_pos.ne']
    congr 1; field_simp [hM_pos.ne']
  have hlog_up : Real.log (1 + 1 / (2 * (M : ℝ))) ≤ 1 / (2 * (M : ℝ)) := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * (M : ℝ)))
  have hlog_lo : 1 / (2 * (M : ℝ)) - 1 / (8 * (M : ℝ) ^ 2) ≤
      Real.log (1 + 1 / (2 * (M : ℝ))) := by
    have h := sub_sq_div_two_le_log_one_add (by positivity : 0 ≤ 1 / (2 * (M : ℝ)))
    convert h using 2; ring
  have h12_le_8 : 1 / (12 * (M : ℝ) ^ 2) ≤ 1 / (8 * (M : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Refined harmonic asymptotic**:
`H_M - log M - γ - 1 / (2 * M) = O(1 / M^2)` as `M → ∞`. -/
theorem isBigO_harmonic_sub_log_sub_eulerMascheroni_sub_half_div :
    (fun M : ℕ ↦ (harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant -
        1 / (2 * (M : ℝ))) =O[atTop]
      (fun M : ℕ ↦ 1 / (M : ℝ) ^ 2) := by
  refine IsBigO.of_bound (1 / 8) ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |(harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant - 1 / (2 * (M : ℝ))|
      ≤ 1 / (8 * (M : ℝ) ^ 2) := abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le hM
    _ = 1 / 8 * (1 / (M : ℝ) ^ 2) := by ring

end RefinedHarmonic

section RefinedMertens

variable {F : Type*} [Field F] [Finite F]

private lemma div_mul_add_one_ge_half_add_one {M d : ℕ} (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    M / 2 + 1 ≤ (M / d) * d := by
  have hmod : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hmul : (M / d) * d = d * (M / d) := Nat.mul_comm _ _
  have hlt : M % d < d := Nat.mod_lt M hd1
  rcases le_or_gt d (M / 2) with hle | hgt
  · omega
  · have hdiv1 : M / d = 1 := by
      have h1 : 1 ≤ M / d := Nat.div_pos hdM hd1
      have h2 : M / d < 2 := (Nat.div_lt_iff_lt_mul hd1).mpr (by omega)
      omega
    rw [hdiv1, one_mul]
    omega

private lemma neg_sum_log_biUnion_eq [DecidableEq F] (M : ℕ) :
    -∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
        Real.log (1 - (polyNorm P : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 M,
        (piPoly F d : ℝ) * (-Real.log (1 - ((Nat.card F : ℝ) ^ d)⁻¹)) := by
  rw [Finset.sum_biUnion (fun d₁ _ d₂ _ hne ↦
      pairwiseDisjoint_monicIrredPolysOfNatDegree trivial trivial hne),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hterm : ∀ P ∈ monicIrredPolysOfNatDegree F d,
      -Real.log (1 - (polyNorm P : ℝ)⁻¹) = -Real.log (1 - ((Nat.card F : ℝ) ^ d)⁻¹) := by
    intro P hP
    obtain ⟨hmon, -, hdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP
    rw [polyNorm_of_ne_zero hmon.ne_zero, hdeg, Nat.cast_pow]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    piPoly_def]

private lemma neg_sum_log_eq_harmonic_add_tail [DecidableEq F] (M : ℕ) :
    -∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
        Real.log (1 - (polyNorm P : ℝ)⁻¹) =
      (harmonic M : ℝ) + ∑ d ∈ Finset.Icc 1 M, (piPoly F d : ℝ) *
        ∑' j : ℕ, (((Nat.card F : ℝ) ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (show 2 ≤ Nat.card F from Finite.one_lt_card)
  have hq0 : q ≠ 0 := by linarith
  have hlog (d : ℕ) (hd : 1 ≤ d) :
      -Real.log (1 - (q ^ d)⁻¹) =
        (∑ k ∈ Finset.range (M / d), ((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) := by
    have hqd : (2 : ℝ) ≤ q ^ d := (hq2.trans_eq (pow_one q).symm).trans
      (pow_le_pow_right₀ (by linarith) hd)
    have hx_lt : |(q ^ d)⁻¹| < 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx_lt
    rw [← hs.tsum_eq, (hs.summable.sum_add_tsum_nat_add (M / d)).symm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    · exact tsum_congr fun j ↦ by rw [show j + M / d + 1 = j + (M / d) + 1 by omega]; push_cast; rfl
  rw [neg_sum_log_biUnion_eq]
  have hsplit_sum :
      ∑ d ∈ Finset.Icc 1 M, (piPoly F d : ℝ) * (-Real.log (1 - (q ^ d)⁻¹)) =
        (∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (M / d),
          (piPoly F d : ℝ) * (((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
          ∑ d ∈ Finset.Icc 1 M, (piPoly F d : ℝ) *
            ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [hlog d (Finset.mem_Icc.mp hd).1, mul_add, Finset.mul_sum]
  rw [hsplit_sum]
  congr 1
  have hbij :
      ∑ p ∈ (Finset.Icc 1 M).sigma (fun d ↦ Finset.range (M / d)),
          (piPoly F p.1 : ℝ) * (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)) =
        ∑ r ∈ (Finset.Icc 1 M).sigma Nat.divisors,
          ((r.2 * piPoly F r.2 : ℕ) : ℝ) * (q ^ r.1)⁻¹ / (r.1 : ℝ) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * (p.2 + 1), p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      have hmul_le : d * (k + 1) ≤ M := mul_comm (k + 1) d ▸ (Nat.le_div_iff_mul_le hp.1.1).mp hp.2
      exact ⟨⟨by nlinarith [hp.1.1], hmul_le⟩,
        Nat.mem_divisors.mpr ⟨⟨k + 1, rfl⟩, by nlinarith [hp.1.1]⟩⟩
    · rintro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
      have hk : k₁ + 1 = k₂ + 1 := mul_left_cancel₀ (by omega : d₁ ≠ 0) hmul
      obtain rfl : k₁ = k₂ := by omega
      rfl
    · rintro ⟨m, d⟩ hr
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hr
      obtain ⟨⟨hm1, hmM⟩, ⟨⟨k, hmk⟩, _⟩⟩ := hr
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hmk⟩ (by omega)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hmk; omega)
      refine ⟨⟨d, k - 1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, ?_⟩,
        Finset.mem_range.mpr ?_⟩, ?_⟩
      · dsimp only; have : d ≤ d * k := Nat.le_mul_of_pos_right d hk1; omega
      · dsimp only
        have hle : k ≤ M / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, ← hmk]; exact hmM)
        omega
      · ext <;> simp [Nat.sub_add_cancel hk1, hmk]
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← inv_pow, ← pow_mul]
      push_cast
      field_simp [hd0, hk0]
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hq0, one_pow, mul_one]
  have hsig1 :
      ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range (M / d),
          (piPoly F d : ℝ) * (((q ^ d)⁻¹) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun d ↦ Finset.range (M / d)),
          (piPoly F p.1 : ℝ) * (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ)) :=
    (Finset.sum_sigma (Finset.Icc 1 M) (fun d ↦ Finset.range (M / d))
      fun p ↦ (piPoly F p.1 : ℝ) * (((q ^ p.1)⁻¹) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ))).symm
  rw [hsig1, hbij, Finset.sum_sigma]
  have hinner : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors,
      ((d * piPoly F d : ℕ) : ℝ) * (q ^ m)⁻¹ / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsum_witt : ∑ d ∈ m.divisors, ((d * piPoly F d : ℕ) : ℝ) = q ^ m := by
      simpa [q] using congrArg (Nat.cast : ℕ → ℝ)
        (sum_divisors_mul_piPoly (F := F) (Finset.mem_Icc.mp hm).1)
    simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul, hsum_witt]
    field_simp [pow_ne_zero m hq0]
  rw [hinner]
  simp [one_div]

/-- Lower bound for the refined Mertens sum: for every `M : ℕ`,
`harmonic M ≤ -∑ P, log (1 - (polyNorm P)⁻¹)`. -/
theorem harmonic_le_neg_sum_log_monicIrred [DecidableEq F] (M : ℕ) :
    (harmonic M : ℝ) ≤
      -∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
        Real.log (1 - (polyNorm P : ℝ)⁻¹) := by
  rw [neg_sum_log_eq_harmonic_add_tail]
  have htail_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, (piPoly F d : ℝ) *
      ∑' j : ℕ, (((Nat.card F : ℝ) ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  linarith

/-- Exponentially small tail bound for the refined Mertens sum: for every `M ≥ 1`,
`(-∑ P, log (1 - (polyNorm P)⁻¹)) - harmonic M ≤ (2 ^ (M / 2))⁻¹`. -/
theorem neg_sum_log_monicIrred_sub_harmonic_le [DecidableEq F] {M : ℕ} (hM : 1 ≤ M) :
    (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
        Real.log (1 - (polyNorm P : ℝ)⁻¹)) - (harmonic M : ℝ) ≤
      ((2 : ℝ) ^ (M / 2))⁻¹ := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Nat.card F : ℝ)
    exact_mod_cast (show 2 ≤ Nat.card F from Finite.one_lt_card)
  rw [neg_sum_log_eq_harmonic_add_tail, add_sub_cancel_left]
  have hterm (d : ℕ) (hd : d ∈ Finset.Icc 1 M) :
      (piPoly F d : ℝ) *
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1) := by
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    set r : ℝ := (q ^ d)⁻¹
    have hr0 : 0 ≤ r := by positivity
    have hqd2 : (2 : ℝ) ≤ q ^ d := (hq2.trans_eq (pow_one q).symm).trans
      (pow_le_pow_right₀ (by linarith) hd1)
    have hr_half : r ≤ 1 / 2 := by simpa [r, one_div] using inv_anti₀ (by norm_num) hqd2
    have hr1 : r < 1 := by linarith
    have hgeom : ∑' j : ℕ, r ^ j = (1 - r)⁻¹ := by
      simpa using (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq
    have hs_geom : Summable (fun j : ℕ ↦ r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have hle_j : ∀ j : ℕ, r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) * r ^ j := fun j ↦ by
      have hpow : r ^ (j + M / d + 1) = r ^ (M / d + 1) * r ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (by omega : M / d + 1 ≤ j + M / d + 1))
    have htsum_le : ∑' j : ℕ, r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ) ≤
        2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ)) := by
      have hs_lhs : Summable (fun j : ℕ ↦ r ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_j hs_geom
      have h1 := hs_lhs.tsum_le_tsum hle_j hs_geom
      rw [tsum_mul_left, hgeom] at h1
      have hinv1r : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hnn : 0 ≤ r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ) := by positivity
      exact h1.trans (by nlinarith)
    have hpi := piPoly_le_pow_div (F := F) hd1
    have hmul_le : (piPoly F d : ℝ) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) ≤
        2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := by
      have hqd_pos : 0 < q ^ d := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hM1_pos : (0 : ℝ) < ((M / d + 1 : ℕ) : ℝ) := by positivity
      calc (piPoly F d : ℝ) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ)))
          ≤ (q ^ d / (d : ℝ)) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = 2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := by
            dsimp [r]; rw [pow_succ]; field_simp [hqd_pos.ne', hd_pos.ne', hM1_pos.ne']
    have hden_ge : (M : ℝ) + 1 ≤ ((M / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hnat : M + 1 ≤ (M / d + 1) * d := by
        rw [add_mul, one_mul]
        have hdm := Nat.div_add_mod M d
        have hmc : d * (M / d) = (M / d) * d := Nat.mul_comm _ _
        have hlt := Nat.mod_lt M hd1
        omega
      exact_mod_cast hnat
    have hpow_le : ((q ^ d)⁻¹) ^ (M / d) ≤ ((2 : ℝ) ^ (M / 2 + 1))⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm d (M / d)]
      exact inv_anti₀ (by positivity)
        ((pow_le_pow_right₀ (by norm_num) (div_mul_add_one_ge_half_add_one hd1 hdM)).trans
          (pow_le_pow_left₀ (by norm_num) hq2 ((M / d) * d)))
    calc (piPoly F d : ℝ) *
            ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)
        ≤ (piPoly F d : ℝ) * (2 * (r ^ (M / d + 1) / ((M / d + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg _)
      _ ≤ 2 * ((q ^ d)⁻¹) ^ (M / d) / (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := hmul_le
      _ ≤ 2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
            (by positivity) hden_ge
  calc ∑ d ∈ Finset.Icc 1 M, (piPoly F d : ℝ) *
          ∑' j : ℕ, ((q ^ d)⁻¹) ^ (j + M / d + 1) / ((j + M / d + 1 : ℕ) : ℝ)
      ≤ ∑ _d ∈ Finset.Icc 1 M, (2 * ((2 : ℝ) ^ (M / 2 + 1))⁻¹ / ((M : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = ((M : ℝ) / ((M : ℝ) + 1)) * ((2 : ℝ) ^ (M / 2))⁻¹ := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        rw [pow_succ]; field_simp
    _ ≤ 1 * ((2 : ℝ) ^ (M / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    _ = ((2 : ℝ) ^ (M / 2))⁻¹ := one_mul _

/-- **Explicit Refined Polynomial Mertens Estimate (`Lemma \ref{Mertens}`)**: for every finite
field $F$ and every integer $M \ge 1$,
$$\left|-\sum_{\substack{P \text{ monic irred.} \\ 1 \le \deg P \le M}} \log(1 - |P|^{-1}) -
  \left(\log M + \gamma + \frac{1}{2M}\right)\right| \le \frac{8}{M^2}.$$ -/
theorem abs_neg_sum_log_sub_mertens_le [DecidableEq F] {M : ℕ} (hM : 1 ≤ M) :
    |(-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
          Real.log (1 - (polyNorm P : ℝ)⁻¹)) -
        (Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ)))| ≤
      8 / (M : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have htail_nn : 0 ≤ (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
      Real.log (1 - (polyNorm P : ℝ)⁻¹)) - (harmonic M : ℝ) :=
    sub_nonneg.mpr (harmonic_le_neg_sum_log_monicIrred (F := F) M)
  have htail_le :
      |(-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
            Real.log (1 - (polyNorm P : ℝ)⁻¹)) - (harmonic M : ℝ)| ≤
        7 / (M : ℝ) ^ 2 := by
    rw [abs_of_nonneg htail_nn]
    refine (neg_sum_log_monicIrred_sub_harmonic_le (F := F) hM).trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hM_pos), one_mul]
    exact nat_sq_le_seven_mul_two_pow_half M
  have hharm := abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le hM
  have hsub :
      (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
            Real.log (1 - (polyNorm P : ℝ)⁻¹)) -
          (Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ))) =
        ((-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
              Real.log (1 - (polyNorm P : ℝ)⁻¹)) - (harmonic M : ℝ)) +
          ((harmonic M : ℝ) - Real.log (M : ℝ) - Real.eulerMascheroniConstant -
            1 / (2 * (M : ℝ))) := by ring
  rw [hsub]
  refine (abs_add_le _ _).trans ((add_le_add htail_le hharm).trans ?_)
  have hnn : 0 ≤ 1 / (M : ℝ) ^ 2 := by positivity
  linarith [show 7 / (M : ℝ) ^ 2 = 7 * (1 / (M : ℝ) ^ 2) by ring,
    show 1 / (8 * (M : ℝ) ^ 2) = (1 / 8) * (1 / (M : ℝ) ^ 2) by ring,
    show 8 / (M : ℝ) ^ 2 = 8 * (1 / (M : ℝ) ^ 2) by ring]

/-- **Refined Polynomial Mertens Estimate (`O(1 / M^2)` asymptotic)**:
$$-\sum_{\substack{P \text{ monic irred.} \\ 1 \le \deg P \le M}} \log(1 - |P|^{-1}) -
  \left(\log M + \gamma + \frac{1}{2M}\right) = O\left(\frac{1}{M^2}\right)$$
as $M \to \infty$. -/
theorem isBigO_neg_sum_log_sub_mertens [DecidableEq F] :
    (fun M : ℕ ↦ (-∑ P ∈ (Finset.Icc 1 M).biUnion (monicIrredPolysOfNatDegree F),
        Real.log (1 - (polyNorm P : ℝ)⁻¹)) -
      (Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (M : ℝ)))) =O[atTop]
      (fun M : ℕ ↦ 1 / (M : ℝ) ^ 2) := by
  refine IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa only [mul_one_div] using abs_neg_sum_log_sub_mertens_le (F := F) hM

end RefinedMertens

/-! ### 4. Squarefree Monic Polynomials -/

section SquarefreeMonic

variable (F : Type*) [Field F] [Finite F]

/-- The finite set $\mathcal{H}_n$ of squarefree monic polynomials of degree `n` over `F`. -/
noncomputable def squarefreeMonicPolysOfNatDegree (n : ℕ) : Finset F[X] := by
  classical exact (monicPolysOfNatDegree F n).filter Squarefree

end SquarefreeMonic

section SquarefreeMonicHelpers

variable {F : Type*} [Field F]

private lemma monic_prod_normalizedFactors_pow [DecidableEq F] {f : F[X]} (e : F[X] → ℕ) :
    (∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, P ^ e P).Monic := by
  refine monic_prod_of_monic _ _ fun P hP ↦ ?_
  have hm := Multiset.mem_toFinset.mp hP
  have hPm : P.Monic := (normalize_eq_self_iff_monic
    (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm)).mp
    (UniqueFactorizationMonoid.normalize_normalized_factor P hm)
  exact hPm.pow (e P)

private lemma squarefree_prod_monic_irreducibles (T : Finset F[X])
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) : Squarefree (∏ P ∈ T, P) := by
  classical
  have hprod_ne : (∏ P ∈ T, P) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hT P hP).1.ne_zero
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hprod_ne]
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih =>
    have hPm := (hT P (Finset.mem_insert_self P s)).1
    have hPi := (hT P (Finset.mem_insert_self P s)).2
    have hs_ne : (∏ Q ∈ s, Q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun Q hQ ↦ (hT Q (Finset.mem_insert_of_mem hQ)).1.ne_zero
    have ihs := ih (fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)) hs_ne
    rw [Finset.prod_insert hPs,
      UniqueFactorizationMonoid.normalizedFactors_mul hPm.ne_zero hs_ne,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self]
    refine Multiset.nodup_add.mpr ⟨Multiset.nodup_singleton P, ihs,
      Multiset.disjoint_left.mpr fun {Q} hQP hQs ↦ ?_⟩
    rw [Multiset.mem_singleton] at hQP
    rw [hQP] at hQs
    have hdvd : P ∣ ∏ R ∈ s, R := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQs
    obtain ⟨R, hRs, hPR⟩ := (Prime.dvd_finsetProd_iff (Irreducible.prime hPi) id).mp hdvd
    have hRm := (hT R (Finset.mem_insert_of_mem hRs)).1
    have hRi := (hT R (Finset.mem_insert_of_mem hRs)).2
    obtain ⟨u, hu⟩ := hPR
    have hu_unit : IsUnit u := (hRi.isUnit_or_isUnit hu).resolve_left hPi.not_isUnit
    exact hPs (eq_of_monic_of_associated hPm hRm ⟨hu_unit.unit, hu.symm⟩ ▸ hRs)

private lemma monic_sq_mul_squarefree_unique {A₁ A₂ D₁ D₂ : F[X]}
    (hA₁ : A₁.Monic) (hA₂ : A₂.Monic) (hD₁ : D₁.Monic) (hD₂ : D₂.Monic)
    (hs₁ : Squarefree D₁) (hs₂ : Squarefree D₂) (heq : A₁ ^ 2 * D₁ = A₂ ^ 2 * D₂) :
    A₁ = A₂ ∧ D₁ = D₂ := by
  classical
  have hfac := congrArg UniqueFactorizationMonoid.normalizedFactors heq
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hA₁.ne_zero) hD₁.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero 2 hA₂.ne_zero) hD₂.ne_zero,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at hfac
  have hnodup₁ : (UniqueFactorizationMonoid.normalizedFactors D₁).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hD₁.ne_zero).mp hs₁
  have hnodup₂ : (UniqueFactorizationMonoid.normalizedFactors D₂).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hD₂.ne_zero).mp hs₂
  have hS : UniqueFactorizationMonoid.normalizedFactors A₁ =
      UniqueFactorizationMonoid.normalizedFactors A₂ := by
    ext P
    have hc := congrArg (Multiset.count P) hfac
    simp only [Multiset.count_add, Multiset.count_nsmul] at hc
    have hc₁ := Multiset.nodup_iff_count_le_one.mp hnodup₁ P
    have hc₂ := Multiset.nodup_iff_count_le_one.mp hnodup₂ P
    omega
  have hT : UniqueFactorizationMonoid.normalizedFactors D₁ =
      UniqueFactorizationMonoid.normalizedFactors D₂ := by
    ext P
    have hc := congrArg (Multiset.count P) hfac
    simp only [Multiset.count_add, Multiset.count_nsmul, hS] at hc
    omega
  have hA_assoc : Associated A₁ A₂ :=
    (UniqueFactorizationMonoid.prod_normalizedFactors hA₁.ne_zero).symm.trans
      (hS ▸ UniqueFactorizationMonoid.prod_normalizedFactors hA₂.ne_zero)
  have hD_assoc : Associated D₁ D₂ :=
    (UniqueFactorizationMonoid.prod_normalizedFactors hD₁.ne_zero).symm.trans
      (hT ▸ UniqueFactorizationMonoid.prod_normalizedFactors hD₂.ne_zero)
  exact ⟨eq_of_monic_of_associated hA₁ hA₂ hA_assoc, eq_of_monic_of_associated hD₁ hD₂ hD_assoc⟩

private lemma exists_monic_sq_mul_squarefree_of_monic {f : F[X]} (hf : f.Monic) :
    ∃ A D : F[X], A.Monic ∧ D.Monic ∧ Squarefree D ∧ A ^ 2 * D = f := by
  classical
  set M := UniqueFactorizationMonoid.normalizedFactors f
  let A : F[X] := ∏ P ∈ M.toFinset, P ^ (M.count P / 2)
  let T : Finset F[X] := M.toFinset.filter (fun P ↦ M.count P % 2 = 1)
  let D : F[X] := ∏ P ∈ T, P
  have hP_prop : ∀ P ∈ M.toFinset, P.Monic ∧ Irreducible P := fun P hP ↦ by
    have hm := Multiset.mem_toFinset.mp hP
    exact ⟨(normalize_eq_self_iff_monic
        (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm)).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor P hm),
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hm⟩
  have hAm : A.Monic := monic_prod_normalizedFactors_pow (f := f) _
  have hDm : D.Monic :=
    monic_prod_of_monic T _ fun P hP ↦ (hP_prop P (Finset.mem_filter.mp hP).1).1
  have hDs : Squarefree D :=
    squarefree_prod_monic_irreducibles T fun P hP ↦ hP_prop P (Finset.mem_filter.mp hP).1
  have hD_eq : D = ∏ P ∈ M.toFinset, P ^ (M.count P % 2) := by
    rw [show D = ∏ P ∈ T, P ^ 1 from Finset.prod_congr rfl fun P _ ↦ (pow_one P).symm,
      ← Finset.prod_filter_mul_prod_filter_not M.toFinset (fun P ↦ M.count P % 2 = 1)
        (fun P ↦ P ^ (M.count P % 2))]
    have hT_eq : ∏ P ∈ T, P ^ (M.count P % 2) = ∏ P ∈ T, P ^ 1 :=
      Finset.prod_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    have hnot_eq : ∏ P ∈ M.toFinset.filter (fun P ↦ ¬ M.count P % 2 = 1), P ^ (M.count P % 2) =
        1 := Finset.prod_eq_one fun P hP ↦ by
      have hne := (Finset.mem_filter.mp hP).2
      rw [show M.count P % 2 = 0 by omega, pow_zero]
    rw [hT_eq, hnot_eq, mul_one]
  have heq_f : A ^ 2 * D = f := by
    have hA_sq : A ^ 2 = ∏ P ∈ M.toFinset, P ^ (2 * (M.count P / 2)) := by
      dsimp only [A]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun P _ ↦ by rw [← pow_mul, mul_comm]
    have hprod_eq : A ^ 2 * D = M.prod := by
      rw [hA_sq, hD_eq, ← Finset.prod_mul_distrib]
      refine (Finset.prod_congr rfl fun P _ ↦ ?_).trans (Finset.prod_multiset_count M).symm
      rw [← pow_add, show 2 * (M.count P / 2) + M.count P % 2 = M.count P by omega]
    have hassoc : Associated (A ^ 2 * D) f := by
      rw [hprod_eq]; exact UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
    exact eq_of_monic_of_associated ((hAm.pow 2).mul hDm) hf hassoc
  exact ⟨A, D, hAm, hDm, hDs, heq_f⟩

end SquarefreeMonicHelpers

section SquarefreeMonicAPI

variable {F : Type*} [Field F] [Finite F]

/-- Definitional unfolding of `squarefreeMonicPolysOfNatDegree`. -/
theorem squarefreeMonicPolysOfNatDegree_def (n : ℕ) [DecidablePred (Squarefree : F[X] → Prop)] :
    squarefreeMonicPolysOfNatDegree F n = (monicPolysOfNatDegree F n).filter Squarefree := by
  unfold squarefreeMonicPolysOfNatDegree
  congr 1

/-- Membership in `squarefreeMonicPolysOfNatDegree F n`. -/
@[simp, grind =]
theorem mem_squarefreeMonicPolysOfNatDegree (n : ℕ) {f : F[X]} :
    f ∈ squarefreeMonicPolysOfNatDegree F n ↔ f.Monic ∧ Squarefree f ∧ f.natDegree = n := by
  classical
  rw [squarefreeMonicPolysOfNatDegree_def, Finset.mem_filter, mem_monicPolysOfNatDegree]
  tauto

/-- In degree `0`, the unique squarefree monic polynomial is `1`. -/
@[simp, grind =]
theorem squarefreeMonicPolysOfNatDegree_zero :
    squarefreeMonicPolysOfNatDegree F 0 = {1} := by
  ext f
  rw [mem_squarefreeMonicPolysOfNatDegree, Finset.mem_singleton]
  refine ⟨fun ⟨hmon, _, hdeg⟩ ↦ hmon.natDegree_eq_zero.mp hdeg, ?_⟩
  rintro rfl; exact ⟨monic_one, squarefree_one, natDegree_one⟩

/-- `|ℋ_0| = 1`. -/
@[grind =]
theorem card_squarefreeMonicPolysOfNatDegree_zero :
    (squarefreeMonicPolysOfNatDegree F 0).card = 1 := by simp

/-- Every monic polynomial of degree `1` is irreducible and hence squarefree. -/
theorem squarefreeMonicPolysOfNatDegree_one :
    squarefreeMonicPolysOfNatDegree F 1 = monicPolysOfNatDegree F 1 := by
  ext f
  rw [mem_squarefreeMonicPolysOfNatDegree, mem_monicPolysOfNatDegree]
  refine ⟨fun ⟨hmon, _, hdeg⟩ ↦ ⟨hmon, hdeg⟩, fun ⟨hmon, hdeg⟩ ↦ ⟨hmon, ?_, hdeg⟩⟩
  exact (irreducible_of_degree_eq_one
    (by rw [degree_eq_natDegree hmon.ne_zero, hdeg, Nat.cast_one])).squarefree

/-- `|ℋ_1| = |F|`. -/
@[simp, grind =]
theorem card_squarefreeMonicPolysOfNatDegree_one :
    (squarefreeMonicPolysOfNatDegree F 1).card = Nat.card F := by
  rw [squarefreeMonicPolysOfNatDegree_one, card_monicPolysOfNatDegree, pow_one]

/-- **Unique square-times-squarefree convolution identity**:
$$\sum_{k = 0}^{\lfloor n / 2 \rfloor} q^k \, |\mathcal{H}_{n - 2k}| = q^n$$
for every $n \in \mathbb{N}$ (equivalent to $\sum_{n \ge 0} |\mathcal{H}_n| u^n =
(1 - q u^2) / (1 - q u)$). -/
theorem sum_pow_mul_card_squarefreeMonicPolysOfNatDegree (n : ℕ) :
    ∑ k ∈ Finset.range (n / 2 + 1),
        Nat.card F ^ k * (squarefreeMonicPolysOfNatDegree F (n - 2 * k)).card =
      Nat.card F ^ n := by
  classical
  let S := (Finset.range (n / 2 + 1)).sigma fun k ↦
    (monicPolysOfNatDegree F k) ×ˢ (squarefreeMonicPolysOfNatDegree F (n - 2 * k))
  have hS_card : S.card = ∑ k ∈ Finset.range (n / 2 + 1),
      Nat.card F ^ k * (squarefreeMonicPolysOfNatDegree F (n - 2 * k)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, card_monicPolysOfNatDegree]
  rw [← hS_card, ← card_monicPolysOfNatDegree (F := F) n]
  refine Finset.card_bij (fun p _ ↦ p.2.1 ^ 2 * p.2.2) ?_ ?_ ?_
  · rintro ⟨k, A, D⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicPolysOfNatDegree, mem_squarefreeMonicPolysOfNatDegree] at hp ⊢
    obtain ⟨hk, ⟨hAm, hAdeg⟩, ⟨hDm, -, hDdeg⟩⟩ := hp
    refine ⟨(hAm.pow 2).mul hDm, ?_⟩
    rw [(hAm.pow 2).natDegree_mul hDm, hAm.natDegree_pow, hAdeg, hDdeg]
    omega
  · rintro ⟨k₁, A₁, D₁⟩ hp₁ ⟨k₂, A₂, D₂⟩ hp₂ h
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicPolysOfNatDegree, mem_squarefreeMonicPolysOfNatDegree] at hp₁ hp₂
    obtain ⟨_, ⟨hAm₁, hAdeg₁⟩, ⟨hDm₁, hDs₁, -⟩⟩ := hp₁
    obtain ⟨_, ⟨hAm₂, hAdeg₂⟩, ⟨hDm₂, hDs₂, -⟩⟩ := hp₂
    obtain ⟨rfl, rfl⟩ := monic_sq_mul_squarefree_unique hAm₁ hAm₂ hDm₁ hDm₂ hDs₁ hDs₂ h
    obtain rfl : k₁ = k₂ := hAdeg₁.symm.trans hAdeg₂
    rfl
  · intro f hf
    obtain ⟨hfm, hfdeg⟩ := (mem_monicPolysOfNatDegree n).mp hf
    obtain ⟨A, D, hAm, hDm, hDs, heq⟩ := exists_monic_sq_mul_squarefree_of_monic hfm
    have hdeg_eq : 2 * A.natDegree + D.natDegree = n := by
      rw [← hAm.natDegree_pow, ← (hAm.pow 2).natDegree_mul hDm, heq, hfdeg]
    refine ⟨⟨A.natDegree, A, D⟩, ?_, heq⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicPolysOfNatDegree, mem_squarefreeMonicPolysOfNatDegree]
    exact ⟨by omega, ⟨hAm, trivial⟩, ⟨hDm, hDs, by omega⟩⟩

/-- Exact number of squarefree monic polynomials of degree `n + 2`:
`|(squarefreeMonicPolysOfNatDegree F (n + 2))| = |F| ^ (n + 1) * (|F| - 1)`. -/
@[simp, grind =]
theorem card_squarefreeMonicPolysOfNatDegree_add_two (n : ℕ) :
    (squarefreeMonicPolysOfNatDegree F (n + 2)).card =
      Nat.card F ^ (n + 1) * (Nat.card F - 1) := by
  have h1 := sum_pow_mul_card_squarefreeMonicPolysOfNatDegree (F := F) (n + 2)
  have h2 := sum_pow_mul_card_squarefreeMonicPolysOfNatDegree (F := F) n
  have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero] at h1
  have hshift :
      ∑ x ∈ Finset.range (n / 2 + 1),
          Nat.card F ^ (x + 1) * (squarefreeMonicPolysOfNatDegree F (n + 2 - 2 * (x + 1))).card =
        Nat.card F * Nat.card F ^ n := by
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [show n + 2 - 2 * (x + 1) = n - 2 * x by omega, pow_succ', mul_assoc]
  rw [hshift, ← pow_succ'] at h1
  have hq : 1 ≤ Nat.card F := Finite.card_pos
  have hmul : Nat.card F ^ (n + 2) - Nat.card F ^ (n + 1) =
      Nat.card F ^ (n + 1) * (Nat.card F - 1) := by
    rw [Nat.mul_sub_one, ← pow_succ]
  omega

/-- Exact number of squarefree monic polynomials of degree `n ≥ 2`:
`|(squarefreeMonicPolysOfNatDegree F n)| = |F| ^ (n - 1) * (|F| - 1)`. -/
theorem card_squarefreeMonicPolysOfNatDegree_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (squarefreeMonicPolysOfNatDegree F n).card = Nat.card F ^ (n - 1) * (Nat.card F - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp

end SquarefreeMonicAPI

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 2` -/

section Witnesses

/-- Over `ZMod 2`, `π_2(1) = 2`. -/
theorem piPoly_zmod_two_one : piPoly (ZMod 2) 1 = 2 := by
  rw [piPoly_one, Nat.card_zmod]

/-- Over `ZMod 2`, `π_2(2) = 1`. -/
theorem piPoly_zmod_two_two : piPoly (ZMod 2) 2 = 1 := by
  rw [piPoly_eq_closedPointCount (by decide : 2 ≤ 2),
    TauCeti.closedPointCount_ratFunc_zmod_two_two]

/-- Over `ZMod 2`, `π_2(3) = 2`. -/
theorem piPoly_zmod_two_three : piPoly (ZMod 2) 3 = 2 := by
  rw [piPoly_eq_closedPointCount (by decide : 2 ≤ 3),
    TauCeti.closedPointCount_ratFunc_zmod_two_three]

/-- Over `ZMod 2`, `Π_2(3) = 5`. -/
theorem PiPoly_zmod_two_three : PiPoly (ZMod 2) 3 = 5 := by
  rw [PiPoly_succ, PiPoly_succ, PiPoly_one, Nat.card_zmod, piPoly_zmod_two_two,
    piPoly_zmod_two_three]

/-- Over `ZMod 2`, `ζ_2(2) = 2`. -/
theorem zetaPolyAtTwo_zmod_two : zetaPolyAtTwo (ZMod 2) = 2 := by
  rw [zetaPolyAtTwo_eq_div, Nat.card_zmod]; norm_num

/-- Over `ZMod 2`, `|ℋ_2| = 2`. -/
theorem card_squarefreeMonicPolysOfNatDegree_zmod_two_two :
    (squarefreeMonicPolysOfNatDegree (ZMod 2) 2).card = 2 := by
  rw [card_squarefreeMonicPolysOfNatDegree_of_two_le (by decide : 2 ≤ 2), Nat.card_zmod]; decide

/-- Over `ZMod 2`, `|ℋ_3| = 4`. -/
theorem card_squarefreeMonicPolysOfNatDegree_zmod_two_three :
    (squarefreeMonicPolysOfNatDegree (ZMod 2) 3).card = 4 := by
  rw [card_squarefreeMonicPolysOfNatDegree_of_two_le (by decide : 2 ≤ 3), Nat.card_zmod]; decide

end Witnesses

end Polynomial
